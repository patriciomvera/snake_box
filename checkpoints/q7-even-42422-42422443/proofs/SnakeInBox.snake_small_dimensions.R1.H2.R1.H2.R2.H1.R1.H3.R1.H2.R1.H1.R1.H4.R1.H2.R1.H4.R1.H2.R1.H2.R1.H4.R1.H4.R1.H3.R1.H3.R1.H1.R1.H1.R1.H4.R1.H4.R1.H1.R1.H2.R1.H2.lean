import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H1_R1_H1_R1_H4_R1_H4_R1_H1_R1_H2_R1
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
private def s30711 : Store4 := (node (node (node (node (node (node (lf 155659) (lf 3506533) (lf 155659) (lf 155659)) (node (lf 12684976269) (lf 1008905279020367902) (lf 12684976269) (lf 12684976269)) (node (lf 51132458639373) (lf 8412724216084984234060) (lf 51132458639373) (lf 51132458639373)) (node (lf 7584194637) (lf 8117261029244364079126) (lf 7584194637) (lf 7584194637))) (node (node (lf 13624270987) (lf 138547391594526) (lf 13624270987) (lf 13624270987)) (node (lf 3959840803) (lf 810743596075876398) (lf 3959840803) (lf 3959840803)) (node (lf 132505178579145) (lf 9372026976508780085344) (lf 132505178579145) (lf 132505178579145)) (node (lf 811059) (lf 972878685319921720) (lf 811059) (lf 811059))) (node (node (lf 47830836387863) (lf 138547525812278) (lf 47830836387863) (lf 47830836387863)) (node (lf 105015911276715) (lf 918833285667848244) (lf 105015911276715) (lf 105015911276715)) (node (lf 1810635) (lf 15235317828) (lf 1810635) (lf 1810635)) (node (lf 139104597410012) (lf 7969849220534656024624) (lf 139104597410012) (lf 139104597410012))) (node (node (lf 2617548835) (lf 138547391594580) (lf 2617548835) (lf 2617548835)) (node (lf 13624713411) (lf 1135032458745249846) (lf 13624713411) (lf 13624713411)) (node (lf 107598678076771388835266596) (lf 7010510423617259749390) (lf 107598678076771388835266596) (lf 107598678076771388835266596)) (lf 3473719))) (node (node (node (lf 1335443) (lf 3539313) (lf 1335443) (lf 1335443)) (node (lf 1062952877964951692) (lf 927843783054671902) (lf 1062952877964951692) (lf 1062952877964951692)) (node (lf 121509793800333) (lf 1080977167783460942) (lf 121509793800333) (lf 121509793800333)) (node (lf 8523751535) (lf 96767089967126) (lf 8523751535) (lf 8523751535))) (node (node (lf 927820697673220230) (lf 1026916381478387758) (lf 927820697673220230) (lf 927820697673220230)) (node (lf 93091568007182266614972436) (lf 8486340039101441851438) (lf 93091568007182266614972436) (lf 93091568007182266614972436)) (node (lf 1728707) (lf 1022421578547707918) (lf 1728707) (lf 1728707)) (node (lf 8389566549) (lf 990899680899203140) (lf 8389566549) (lf 8389566549))) (node (node (lf 5972893717) (lf 1135009369739460666) (lf 5972893717) (lf 5972893717)) (node (lf 8389107765) (lf 9298167918430513791028) (lf 8389107765) (lf 8389107765)) (node (lf 6241820749) (lf 84671790792716) (lf 6241820749) (lf 6241820749)) (node (lf 3514795) (lf 8560280143281303289912) (lf 3514795) (lf 3514795))) (node (node (lf 56628003266595) (lf 1035951068658057312) (lf 56628003266595) (lf 56628003266595)) (node (lf 1630279) (lf 7896134307331279798330) (lf 1630279) (lf 1630279)) (node (lf 135805324288167) (lf 8117504219226196017166) (lf 135805324288167) (lf 135805324288167)) (lf 3522881))) (node (node (node (lf 319495) (lf 3506557) (lf 319495) (lf 319495)) (node (lf 131403519221927) (lf 113255335444510) (lf 131403519221927) (lf 131403519221927)) (node (lf 114912858300615) (lf 9372081009808703979598) (lf 114912858300615) (lf 114912858300615)) (node (lf 17114718415) (lf 882793498230161434) (lf 17114718415) (lf 17114718415))) (node (node (lf 11879456909) (lf 98961684070405) (lf 11879456909) (lf 11879456909)) (node (lf 9002857885867424759956) (lf 9298086850338686091310) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 48934106587207) (lf 124806919094328) (lf 48934106587207) (lf 48934106587207)) (node (lf 7986798647) (lf 91270471270436) (lf 7986798647) (lf 7986798647))) (node (node (lf 12550627475) (lf 1135019265209892940) (lf 12550627475) (lf 12550627475)) (node (lf 4228243487) (lf 927853678659469366) (lf 4228243487) (lf 4228243487)) (node (lf 2089167) (lf 101164465455116) (lf 2089167) (lf 2089167)) (node (lf 3326229) (lf 120959030493246) (lf 3326229) (lf 3326229))) (node (node (lf 3288670245) (lf 1135033558861054054) (lf 3288670245) (lf 3288670245)) (node (lf 7047028807) (lf 8486511182484352008250) (lf 7047028807) (lf 7047028807)) (node (lf 132506789404873) (lf 936836693356052500) (lf 132506789404873) (lf 132506789404873)) (lf 3539279))) (node (node (node (lf 1646725) (lf 98965106622494) (lf 1646725) (lf 1646725)) (node (lf 3288719377) (lf 1135024762163740702) (lf 3288719377) (lf 3288719377)) (node (lf 1712209) (lf 1144052852273938516) (lf 1712209) (lf 1712209)) (node (lf 132507057660081) (lf 108861986488346) (lf 132507057660081) (lf 132507057660081))) (node (node (lf 14161207443) (lf 112159112134710) (lf 14161207443) (lf 14161207443)) (node (lf 31339772813353) (lf 9298185929530488422446) (lf 31339772813353) (lf 31339772813353)) (node (lf 14430036119) (lf 1022424878693253158) (lf 14430036119) (lf 14430036119)) (node (lf 135256306679992) (lf 8560118003799113007142) (lf 135256306679992) (lf 135256306679992))) (node (node (lf 1279072875734843404) (lf 1144027564110495822) (lf 1279072875734843404) (lf 1279072875734843404)) (node (lf 17047216314) (lf 125351037141046) (lf 17047216314) (lf 17047216314)) (node (lf 15101206689) (lf 7010438366023221690382) (lf 15101206689) (lf 15101206689)) (node (lf 3178789) (lf 127557308317776) (lf 3178789) (lf 3178789))) (node (node (lf 1400875) (lf 837765192095219742) (lf 1400875) (lf 1400875)) (node (lf 8560262142083443769540) (lf 8855365009061525962828) (lf 8560262142083443769540) (lf 8560262142083443769540)) (node (lf 614443) (lf 7305766418486741418004) (lf 614443) (lf 614443)) (lf 3211609)))) (node (node (node (node (lf 77978150488493595035746308) (lf 3506535) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 12685025421) (lf 102258474139678) (lf 12685025421) (lf 12685025421)) (node (lf 100344827939107644646129676) (lf 8486529206778466173004) (lf 100344827939107644646129676) (lf 100344827939107644646129676)) (node (lf 16175177957) (lf 846764700942696470) (lf 16175177957) (lf 16175177957))) (node (node (lf 9887797105876965343236) (lf 810743599364210734) (lf 9887797105876965343236) (lf 9887797105876965343236)) (node (lf 12148170899) (lf 95663149203502) (lf 12148170899) (lf 12148170899)) (node (lf 132506252353737) (lf 9371981942711529554020) (lf 132506252353737) (lf 132506252353737)) (node (lf 2007267) (lf 936852087324147772) (lf 2007267) (lf 2007267))) (node (node (lf 84023517438318590189256710) (lf 918836587625283642) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (node (lf 855787295844221082) (lf 9298077846437966217268) (lf 855787295844221082) (lf 855787295844221082)) (node (lf 1728715) (lf 14764761180) (lf 1728715) (lf 1728715)) (node (lf 1139544861982818492) (lf 108863462883376) (lf 1139544861982818492) (lf 1139544861982818492))) (node (node (lf 12013854883) (lf 1008923973335646294) (lf 12013854883) (lf 12013854883)) (node (lf 8338874188302428700867) (lf 1135039055815114806) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 9003074085041039229124) (lf 8117360104038119899150) (lf 9003074085041039229124) (lf 9003074085041039229124)) (lf 3309881))) (node (node (node (lf 1089541) (lf 3473779) (lf 1089541) (lf 1089541)) (node (lf 26941189316623) (lf 1026922976333217822) (lf 26941189316623) (lf 26941189316623)) (node (lf 8707800064226900869260) (lf 8486466157483194499150) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 7449927759) (lf 103364159832086) (lf 7449927759) (lf 7449927759))) (node (node (lf 1187857) (lf 1080959577006932014) (lf 1187857) (lf 1187857)) (node (lf 101716973740181) (lf 7600977388355065577518) (lf 101716973740181) (lf 101716973740181)) (node (lf 46734814781461) (lf 1022420479438716948) (lf 46734814781461) (lf 46734814781461)) (node (lf 7852433461) (lf 990900780410830918) (lf 7852433461) (lf 7852433461))) (node (node (lf 12416393367) (lf 112155823800325) (lf 12416393367) (lf 12416393367)) (node (lf 139100906021045) (lf 9298239976024551850036) (lf 139100906021045) (lf 139100906021045)) (node (lf 16980386013) (lf 891800696545394700) (lf 16980386013) (lf 16980386013)) (node (lf 3211529) (lf 107764756545596) (lf 3211529) (lf 3211529))) (node (node (lf 127005338443943) (lf 1135030260460388448) (lf 127005338443943) (lf 127005338443943)) (node (lf 98530627489893313900199942) (lf 9298086856935755857978) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 9076870068535266394310) (lf 120955809267726) (lf 9076870068535266394310) (lf 9076870068535266394310)) (lf 3342661))) (node (node (node (lf 1368199) (lf 3408255) (lf 1368199) (lf 1368199)) (node (lf 105015105904783) (lf 1080977167783411742) (lf 105015105904783) (lf 105015105904783)) (node (lf 131405666967751) (lf 1026943867054456916) (lf 131405666967751) (lf 131405666967751)) (node (lf 1974385) (lf 10738679834) (lf 1974385) (lf 1974385))) (node (node (lf 14027202705) (lf 1026919677798285319) (lf 14027202705) (lf 14027202705)) (node (lf 34638441930791) (lf 1035923578652622894) (lf 34638441930791) (lf 34638441930791)) (node (lf 12618104419557713788998) (lf 124807858618438) (lf 12618104419557713788998) (lf 12618104419557713788998)) (node (lf 2023639) (lf 101166076067876) (lf 2023639) (lf 2023639))) (node (node (lf 4093861909) (lf 113255335444485) (lf 4093861909) (lf 4093861909)) (node (lf 34638576148511) (lf 1026932871938015286) (lf 34638576148511) (lf 34638576148511)) (node (lf 53332555800657) (lf 107761535320076) (lf 53332555800657) (lf 53332555800657)) (node (lf 3277079) (lf 8117504248913009967172) (lf 3277079) (lf 3277079))) (node (node (lf 7046832169) (lf 1144040758250029158) (lf 7046832169) (lf 7046832169)) (node (lf 5973352521) (lf 8486529196882861523002) (lf 5973352521) (lf 5973352521)) (node (lf 15638241481) (lf 6789140490831622602772) (lf 15638241481) (lf 15638241481)) (lf 3375445))) (node (node (node (lf 1384601) (lf 112159246352414) (lf 1384601) (lf 1384601)) (node (lf 11216124826914795094032) (lf 1080987063388209182) (lf 11216124826914795094032) (lf 11216124826914795094032)) (node (lf 53331750412305) (lf 9298194958719975735382) (lf 53331750412305) (lf 53331750412305)) (node (lf 8892402629997261095088) (lf 120956614574106) (lf 8892402629997261095088) (lf 8892402629997261095088))) (node (node (lf 1220629) (lf 5637586949) (lf 1220629) (lf 1220629)) (node (lf 12416622745) (lf 9372080992216517935150) (lf 12416622745) (lf 12416622745)) (node (lf 1777753) (lf 1022421580829409328) (lf 1777753) (lf 1777753)) (node (lf 134155989614776) (lf 7674701309857208188966) (lf 134155989614776) (lf 134155989614776))) (node (node (lf 34636696870927) (lf 123154228576340) (lf 34636696870927) (lf 34636696870927)) (node (lf 4228358201) (lf 1026938369496236086) (lf 4228358201) (lf 4228358201)) (node (lf 123709622460577) (lf 720660612304289806) (lf 123709622460577) (lf 123709622460577)) (lf 3227943)) (node (node (lf 1532075) (lf 963865983540641822) (lf 1532075) (lf 1532075)) (node (lf 5167996939) (lf 1008918473160163404) (lf 5167996939) (lf 5167996939)) (node (lf 1941707) (lf 8117450179329202356244) (lf 1941707) (lf 1941707)) (lf 3318163)))) (node (node (node (node (lf 1597573) (lf 3457387) (lf 1597573) (lf 1597573)) (node (lf 15906349221) (lf 117653515976734) (lf 15906349221) (lf 15906349221)) (node (lf 114912724082829) (lf 9298194953222417596492) (lf 114912724082829) (lf 114912724082829)) (node (lf 16980484325) (lf 936836693490270230) (lf 16980484325) (lf 16980484325))) (node (node (lf 1171471) (lf 837765197262700590) (lf 1171471) (lf 1171471)) (node (lf 1482805) (lf 1135002771930923054) (lf 1482805) (lf 1482805)) (node (lf 8855378520966094717072) (lf 9298240003512342544486) (lf 8855378520966094717072) (lf 8855378520966094717072)) (node (lf 2023635) (lf 882809991307231294) (lf 2023635) (lf 2023635))) (node (node (lf 963853893275631750) (lf 963872583899070522) (lf 963853893275631750) (lf 963853893275631750)) (node (lf 1548349) (lf 9298086853637220974644) (lf 1548349) (lf 1548349)) (node (lf 1810525) (lf 8117206980551277395980) (lf 1810525) (lf 1810525)) (node (lf 1720444884832141374) (lf 127555160834096) (lf 1720444884832141374) (lf 1720444884832141374))) (node (node (lf 10773348921001831055364) (lf 1135024762163740677) (lf 10773348921001831055364) (lf 10773348921001831055364)) (node (lf 97926090784102505085681668) (lf 918836584202731578) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 9003074083391570215076) (lf 101164599672846) (lf 9003074083391570215076) (lf 9003074083391570215076)) (lf 3473723))) (node (node (node (lf 565253) (lf 3449251) (lf 565253) (lf 565253)) (node (lf 91277957943850287122169894) (lf 1144016568389681182) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (node (lf 1695823) (lf 8486511193479468286030) (lf 1695823) (lf 1695823)) (node (lf 7449731119) (lf 8117459187627968741398) (lf 7449731119) (lf 7449731119))) (node (node (lf 3288473613) (lf 1144009971790233646) (lf 3288473613) (lf 3288473613)) (node (lf 103916265447573) (lf 8855355985369596788782) (lf 103916265447573) (lf 103916265447573)) (node (lf 51132995510293) (lf 1022408384944848918) (lf 51132995510293) (lf 51132995510293)) (node (lf 16980549861) (lf 13959954512) (lf 16980549861) (lf 16980549861))) (node (node (lf 14563877013) (lf 1008918475777507404) (lf 14563877013) (lf 14563877013)) (node (lf 1564735) (lf 927843783054671926) (lf 1564735) (lf 1564735)) (node (lf 1843415) (lf 10738565132) (lf 1843415) (lf 1843415)) (node (lf 3326217) (lf 118759872987196) (lf 3326217) (lf 3326217))) (node (node (lf 1035920284480454790) (lf 1035953267547095140) (lf 1035920284480454790) (lf 1035920284480454790)) (node (lf 8486430125394151096454) (lf 1035930175722389562) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 9076870067985174806694) (lf 720660612706942996) (lf 9076870067985174806694) (lf 9076870067985174806694)) (lf 3440973))) (node (node (node (lf 1106053) (lf 3539327) (lf 1106053) (lf 1106053)) (node (lf 7010555477762724118670) (lf 123151745450014) (lf 7010555477762724118670) (lf 7010555477762724118670)) (node (lf 13893198023) (lf 1144037459110920276) (lf 13893198023) (lf 13893198023)) (node (lf 13577312605488510795824) (lf 96767358402586) (lf 13577312605488510795824) (lf 13577312605488510795824))) (node (node (lf 1812111379) (lf 1080962875541815348) (lf 1812111379) (lf 1812111379)) (node (lf 30239992635415) (lf 8265105211006091182126) (lf 30239992635415) (lf 30239992635415)) (node (lf 14564384979) (lf 127558583844968) (lf 14564384979) (lf 14564384979)) (node (lf 16577798361) (lf 120957285662756) (lf 16577798361) (lf 16577798361))) (node (node (lf 6241624091) (lf 1008919575289135182) (lf 6241624091) (lf 6241624091)) (node (lf 69823216705567) (lf 113255335444534) (lf 69823216705567) (lf 69823216705567)) (node (lf 193520556802128) (lf 120955675049996) (lf 193520556802128) (lf 193520556802128)) (node (lf 3473693) (lf 127556503011396) (lf 3473693) (lf 3473693))) (node (node (lf 12416524455) (lf 1135039056553410672) (lf 12416524455) (lf 12416524455)) (node (lf 14564270279) (lf 9298194943326812946490) (lf 14564270279) (lf 14564270279)) (node (lf 909421) (lf 8117315071340380995604) (lf 909421) (lf 909421)) (lf 3490133))) (node (node (node (lf 1006739467) (lf 117656804573214) (lf 1006739467) (lf 1006739467)) (node (lf 132503030849681) (lf 1144039658134208542) (lf 132503030849681) (lf 132503030849681)) (node (lf 62128917192721) (lf 8486529217773582450784) (lf 62128917192721) (lf 62128917192721)) (node (lf 974965) (lf 828753601639153702) (lf 974965) (lf 974965))) (node (node (lf 83418980840614172431630340) (lf 123154362794038) (lf 83418980840614172431630340) (lf 83418980840614172431630340)) (node (lf 94905178124558541550665754) (lf 7527109350565335220276) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 12691792317210304249880) (lf 1022424879901212728) (lf 12691792317210304249880) (lf 12691792317210304249880)) (node (lf 2072701) (lf 108862791794726) (lf 2072701) (lf 2072701))) (node (node (lf 1288063580368977934) (lf 125351037140999) (lf 1288063580368977934) (lf 1288063580368977934)) (node (lf 1441185969646010416) (lf 1144031961552699446) (lf 1441185969646010416) (lf 1441185969646010416)) (node (lf 1876195) (lf 846764700405825550) (lf 1876195) (lf 1876195)) (lf 3506479)) (node (node (lf 11745452171) (lf 1080959575597105182) (lf 11745452171) (lf 11745452171)) (node (lf 13758980235) (lf 1135019264605585484) (lf 13758980235) (lf 13758980235)) (node (lf 1958059) (lf 108861583835156) (lf 1958059) (lf 1958059)) (lf 3473761)))) (node (node (node (node (lf 1597575) (lf 3441009) (lf 1597575) (lf 1597575)) (node (lf 1062952877965000868) (lf 131948911968286) (lf 1062952877965000868) (lf 1062952877965000868)) (node (lf 130306155323589) (lf 9372081008709192351820) (lf 130306155323589) (lf 130306155323589)) (node (lf 2072813) (lf 10738647062) (lf 2072813) (lf 2072813))) (node (node (lf 81604190059559036492267526) (lf 95663149137925) (lf 81604190059559036492267526) (lf 81604190059559036492267526)) (node (lf 31339638464533) (lf 837765193840148526) (lf 31339638464533) (lf 31339638464533)) (node (lf 5839167571) (lf 124805308317708) (lf 5839167571) (lf 5839167571)) (node (lf 1728691) (lf 990896382364319806) (lf 1728691) (lf 1728691))) (node (node (lf 1677910037) (lf 1035930177937129530) (lf 1677910037) (lf 1677910037)) (node (lf 4094124085) (lf 1144013269855010868) (lf 4094124085) (lf 4094124085)) (node (lf 68725987057741) (lf 81373255860236) (lf 68725987057741) (lf 68725987057741)) (node (lf 17114718399) (lf 104465953177656) (lf 17114718399) (lf 17114718399))) (node (node (lf 15369412773) (lf 1144031962157006934) (lf 15369412773) (lf 15369412773)) (node (lf 8412634141899923931268) (lf 8486421110491804434490) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 108203214782563847118798886) (lf 8117450176030667472910) (lf 108203214782563847118798886) (lf 108203214782563847118798886)) (lf 3375425))) (node (node (node (lf 1613957) (lf 3391869) (lf 1613957) (lf 1613957)) (node (lf 105015240155307) (lf 1008918473160097822) (lf 105015240155307) (lf 105015240155307)) (node (lf 12322920481182758551622) (lf 8855473096552094679118) (lf 12322920481182758551622) (lf 12322920481182758551622)) (node (lf 16175194287) (lf 118757322850326) (lf 16175194287) (lf 16175194287))) (node (node (lf 10805715087) (lf 918833288956182580) (lf 10805715087) (lf 10805715087)) (node (lf 103915996881045) (lf 8265069182209072152622) (lf 103915996881045) (lf 103915996881045)) (node (lf 102762974708232082422267924) (lf 15234940950) (lf 102762974708232082422267924) (lf 102762974708232082422267924)) (node (lf 8523800679) (lf 15570567272) (lf 8523800679) (lf 8523800679))) (node (node (lf 7969822190145161576596) (lf 1035940073541779532) (lf 7969822190145161576596) (lf 7969822190145161576596)) (node (lf 8523341883) (lf 1035930175722176566) (lf 8523341883) (lf 8523341883)) (node (lf 17114603735) (lf 8117315066942334484492) (lf 17114603735) (lf 17114603735)) (node (lf 3244303) (lf 7969885257028256448574) (lf 3244303) (lf 3244303))) (node (node (lf 2751782949) (lf 1144039658604183652) (lf 2751782949) (lf 2751782949)) (node (lf 1646665) (lf 8265105217603160948794) (lf 1646665) (lf 1646665)) (node (lf 62129454227529) (lf 846764700808478740) (lf 62129454227529) (lf 62129454227529)) (lf 3359055))) (node (node (node (lf 1646727) (lf 139647037456389) (lf 1646727) (lf 1646727)) (node (lf 8781505959783715618958) (lf 138546787287070) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 13893165199) (lf 1135033558256894036) (lf 13893165199) (lf 13893165199)) (node (lf 132507192074417) (lf 104463939911706) (lf 132507192074417) (lf 132507192074417))) (node (node (lf 12013707411) (lf 1135006071204577332) (lf 12013707411) (lf 12013707411)) (node (lf 93696104730989123407757334) (lf 8486511175887282241582) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 14564384919) (lf 1022413883576811558) (lf 14564384919) (lf 14564384919)) (node (lf 16443580601) (lf 7010591501604692099110) (lf 16443580601) (lf 16443580601))) (node (node (lf 6241624077) (lf 1135020364117164037) (lf 6241624077) (lf 6241624077)) (node (lf 69823216607263) (lf 1080977167783411766) (lf 69823216607263) (lf 69823216607263)) (node (lf 15101305041) (lf 7674512145478718750734) (lf 15101305041) (lf 15101305041)) (node (lf 3440927) (lf 120959567364166) (lf 3440927) (lf 3440927))) (node (node (lf 15637749925) (lf 1144052852743716988) (lf 15637749925) (lf 15637749925)) (node (lf 15638012101) (lf 9372080998813587701818) (lf 15638012101) (lf 15638012101)) (node (lf 892971) (lf 7231952420594004721684) (lf 892971) (lf 892971)) (lf 3473751))) (node (node (node (lf 11476770955) (lf 126452897726494) (lf 11476770955) (lf 11476770955)) (node (lf 1466419) (lf 1144046255204073502) (lf 1466419) (lf 1466419)) (node (lf 132505178595529) (lf 8855473106447699329120) (lf 132505178595529) (lf 132505178595529)) (node (lf 974947) (lf 936845490254381104) (lf 974947) (lf 974947))) (node (node (lf 810731505810817156) (lf 131950321729590) (lf 810731505810817156) (lf 810731505810817156)) (node (lf 105016045559963) (lf 8855274923874838855732) (lf 105016045559963) (lf 105016045559963)) (node (lf 15101272265) (lf 1022435875286089788) (lf 15101272265) (lf 15101272265)) (node (lf 14020088513050138345532) (lf 120957419880486) (lf 14020088513050138345532) (lf 14020088513050138345532))) (node (node (lf 15033704600) (lf 131948912214021) (lf 15033704600) (lf 15033704600)) (node (lf 175926021652528) (lf 1135030259721961526) (lf 175926021652528) (lf 175926021652528)) (node (lf 1876069) (lf 990879888481943566) (lf 1876069) (lf 1876069)) (lf 3424565)) (node (node (lf 12685025451) (lf 837768490630152222) (lf 12685025451) (lf 12685025451)) (node (lf 1679437) (lf 8486466156383682871372) (lf 1679437) (lf 1679437)) (node (lf 1071986468854513834) (lf 8560280123490093989908) (lf 1071986468854513834) (lf 1071986468854513834)) (lf 3375461))))) (node (node (node (node (node (lf 286731) (lf 3408231) (lf 286731) (lf 286731)) (node (lf 12685025445) (lf 1080962874132037662) (lf 12685025445) (lf 12685025445)) (node (lf 100344827939109294114947140) (lf 8855446073854818779212) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 8389501029) (lf 84672461881366) (lf 8389501029) (lf 8389501029))) (node (node (lf 11476885643) (lf 138547525812254) (lf 11476885643) (lf 11476885643)) (node (lf 3959840787) (lf 9371756733043346669614) (lf 3959840787) (lf 3959840787)) (node (lf 132506252353741) (lf 9372081019704308629600) (lf 132506252353741) (lf 132506252353741)) (node (lf 679987) (lf 12349341752) (lf 679987) (lf 679987))) (node (node (lf 47830836371475) (lf 139646903238710) (lf 47830836371475) (lf 47830836371475)) (node (lf 105015911276699) (lf 7896125296833490157620) (lf 105015911276699) (lf 105015911276699)) (node (lf 1810587) (lf 15235334214) (lf 1810587) (lf 1810587)) (node (lf 139104597409980) (lf 8117423173124600873008) (lf 139104597409980) (lf 139104597409980))) (node (node (lf 11208532131) (lf 138547525812308) (lf 11208532131) (lf 11208532131)) (node (lf 14161584323) (lf 1144039658134208566) (lf 14161584323) (lf 14161584323)) (node (lf 130307766132933) (lf 8117315068041846112270) (lf 130307766132933) (lf 130307766132933)) (lf 3506487))) (node (node (node (lf 1597587) (lf 3359091) (lf 1597587) (lf 1597587)) (node (lf 1433647) (lf 102260219002910) (lf 1433647) (lf 1433647)) (node (lf 130306960629901) (lf 1135020364117213262) (lf 130306960629901) (lf 130306960629901)) (node (lf 7584211023) (lf 7674674279463350894614) (lf 7584211023) (lf 7584211023))) (node (node (lf 7600842263877932630150) (lf 1035923578652311557) (lf 7600842263877932630150) (lf 7600842263877932630150)) (node (lf 93091568025196665124454420) (lf 8855274920576303972398) (lf 93091568025196665124454420) (lf 93091568025196665124454420)) (node (lf 1728659) (lf 15234875406) (lf 1728659) (lf 1728659)) (node (lf 8389566517) (lf 13154648132) (lf 8389566517) (lf 8389566517))) (node (node (lf 5973155865) (lf 1144016568860000314) (lf 5973155865) (lf 5973155865)) (node (lf 1024061) (lf 9371954894725486215220) (lf 1024061) (lf 1024061)) (node (lf 8389369941) (lf 792721504743063564) (lf 8389369941) (lf 8389369941)) (node (lf 3547567) (lf 120958627840056) (lf 3547567) (lf 3547567))) (node (node (lf 56628540203047) (lf 1080987064797626464) (lf 56628540203047) (lf 56628540203047)) (node (lf 56630687899719) (lf 8265069188806141919290) (lf 56630687899719) (lf 56630687899719)) (node (lf 128108608413863) (lf 114358739402766) (lf 128108608413863) (lf 128108608413863)) (lf 3547567))) (node (node (node (lf 581639) (lf 3539325) (lf 581639) (lf 581639)) (node (lf 105015240155279) (lf 963883575726948382) (lf 105015240155279) (lf 105015240155279)) (node (lf 14027448523) (lf 1008923970718318676) (lf 14027448523) (lf 14027448523)) (node (lf 17114718383) (lf 936836693758705690) (lf 17114718383) (lf 17114718383))) (node (node (lf 14026940557) (lf 98964972666932) (lf 14026940557) (lf 14026940557)) (node (lf 9002839869819446395028) (lf 9371873826633658515502) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 48934106587159) (lf 124807187529788) (lf 48934106587159) (lf 48934106587159)) (node (lf 7986667575) (lf 8117360116132747804708) (lf 7986667575) (lf 7986667575))) (node (node (lf 12550627467) (lf 1135019265344110668) (lf 12550627467) (lf 12550627467)) (node (lf 8523341871) (lf 112155823800374) (lf 8523341871) (lf 8523341871)) (node (lf 17114521807) (lf 103363488743436) (lf 17114521807) (lf 17114521807)) (node (lf 3162391) (lf 127556100358206) (lf 3162391) (lf 3162391))) (node (node (lf 3825541157) (lf 1135033558995271782) (lf 3825541157) (lf 3825541157)) (node (lf 5436416069) (lf 8855446063959214129210) (lf 5436416069) (lf 5436416069)) (node (lf 15638257865) (lf 972865490375082004) (lf 15638257865) (lf 15638257865)) (lf 3178833))) (node (node (node (lf 1253521) (lf 9060139038) (lf 1253521) (lf 1253521)) (node (lf 7583703087) (lf 1144031961552699422) (lf 7583703087) (lf 7583703087)) (node (lf 53331750412365) (lf 8855446079352376918102) (lf 53331750412365) (lf 53331750412365)) (node (lf 132506789224625) (lf 8117504225823265783834) (lf 132506789224625) (lf 132506789224625))) (node (node (lf 12013756563) (lf 112159246352438) (lf 12013756563) (lf 12013756563)) (node (lf 3825655833) (lf 9371972905825460846638) (lf 3825655833) (lf 3825655833)) (node (lf 16577650839) (lf 1022425978204897318) (lf 16577650839) (lf 16577650839)) (node (lf 135256306548920) (lf 101166210285606) (lf 135256306548920) (lf 135256306548920))) (node (node (lf 1279072875734794252) (lf 117653516222469) (lf 1279072875734794252) (lf 1279072875734794252)) (node (lf 139650796044462) (lf 131948912214070) (lf 139650796044462) (lf 139650796044462)) (node (lf 123709890961617) (lf 7305586271203111387150) (lf 123709890961617) (lf 123709890961617)) (node (lf 3195173) (lf 120960775323736) (lf 3195173) (lf 3195173))) (node (node (lf 3959808043) (lf 918829986595848222) (lf 3959808043) (lf 3959808043)) (node (lf 1663051) (lf 9298086866831360507980) (lf 1663051) (lf 1663051)) (node (lf 109412288176133264657432618) (lf 7674701299961603538964) (lf 109412288176133264657432618) (lf 109412288176133264657432618)) (lf 3227993)))) (node (node (node (node (lf 1138821) (lf 3539303) (lf 1138821) (lf 1138821)) (node (lf 15906349233) (lf 112155286749214) (lf 15906349233) (lf 15906349233)) (node (lf 100344827939109294114897932) (lf 8855464088253328293964) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (node (lf 16980517101) (lf 855771900197453846) (lf 16980517101) (lf 16980517101))) (node (node (lf 13758472331) (lf 810743599498428462) (lf 13758472331) (lf 13758472331)) (node (lf 12550824099) (lf 1008901980485500974) (lf 12550824099) (lf 12550824099)) (node (lf 132506252353681) (lf 9298240002412830916708) (lf 132506252353681) (lf 132506252353681)) (node (lf 2007251) (lf 990895282852692028) (lf 2007251) (lf 2007251))) (node (node (lf 84023517546404981246148614) (lf 927843786880041018) (lf 84023517546404981246148614) (lf 84023517546404981246148614)) (node (lf 855787295844155546) (lf 927840484922605620) (lf 855787295844155546) (lf 855787295844155546)) (node (lf 1728667) (lf 15235514460) (lf 1728667) (lf 1728667)) (node (lf 2089087) (lf 114361021104176) (lf 2089087) (lf 2089087))) (node (node (lf 8338730055520019054755) (lf 1035945568885194757) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 1613893) (lf 1144046255204073526) (lf 1613893) (lf 1613893)) (node (lf 9003074085041039229092) (lf 96766553096206) (lf 9003074085041039229092) (lf 9003074085041039229092)) (lf 3359035))) (node (node (node (lf 106501) (lf 3506547) (lf 106501) (lf 106501)) (node (lf 34637904994319) (lf 1035930175722176542) (lf 34637904994319) (lf 34637904994319)) (node (lf 8707854109071898132620) (lf 8855401038958056620110) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 7449927727) (lf 7674701301061115166742) (lf 7449927727) (lf 7449927727))) (node (node (lf 1140973581) (lf 1080959577141149742) (lf 1140973581) (lf 1140973581)) (node (lf 103915996995749) (lf 918829987132964910) (lf 103915996995749) (lf 103915996995749)) (node (lf 51133264076869) (lf 1022424877485293588) (lf 51133264076869) (lf 51133264076869)) (node (lf 2072821) (lf 13288865862) (lf 2072821) (lf 2072821))) (node (node (lf 14563877015) (lf 112159112200268) (lf 14563877015) (lf 14563877015)) (node (lf 16980091067) (lf 9372026952319524274228) (lf 16980091067) (lf 16980091067)) (node (lf 16980353229) (lf 936836692819181580) (lf 16980353229) (lf 16980353229)) (node (lf 3227913) (lf 8117459208518689669180) (lf 3227913) (lf 3227913))) (node (node (lf 127005338427555) (lf 1144037459580928096) (lf 127005338427555) (lf 127005338427555)) (node (lf 98531217785703672605851654) (lf 9371873833230728282170) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 9076870068535266394278) (lf 127552879132686) (lf 9076870068535266394278) (lf 9076870068535266394278)) (lf 3260743))) (node (node (node (lf 1630343) (lf 3441023) (lf 1630343) (lf 1630343)) (node (lf 105015105872015) (lf 1135020364117164062) (lf 105015105872015) (lf 105015105872015)) (node (lf 114912858267791) (lf 1035951066443415636) (lf 114912858267791) (lf 114912858267791)) (node (lf 62129454063665) (lf 90170288537626) (lf 62129454063665) (lf 62129454063665))) (node (node (lf 7674638256168252850316) (lf 1035926877187244037) (lf 7674638256168252850316) (lf 7674638256168252850316)) (node (lf 34638441930775) (lf 1080959575597416494) (lf 34638441930775) (lf 34638441930775)) (node (lf 12618104419557713788950) (lf 124808529707088) (lf 12618104419557713788950) (lf 12618104419557713788950)) (node (lf 17114783975) (lf 103365099356196) (lf 17114783975) (lf 17114783975))) (node (node (lf 6241345557) (lf 113258758045774) (lf 6241345557) (lf 6241345557)) (node (lf 69823216705591) (lf 1080976068271767606) (lf 69823216705591) (lf 69823216705591)) (node (lf 1585320401323098192) (lf 8117459182130410602508) (lf 1585320401323098192) (lf 1585320401323098192)) (node (lf 3293463) (lf 114362363281476) (lf 3293463) (lf 3293463))) (node (node (lf 7046897705) (lf 1135039055815114757) (lf 7046897705) (lf 7046897705)) (node (lf 7047159881) (lf 9298185936127558189114) (lf 7047159881) (lf 7047159881)) (node (lf 16175145161) (lf 7305649324896429572116) (lf 16175145161) (lf 16175145161)) (lf 3391829))) (node (node (node (lf 1646745) (lf 113258757996574) (lf 1646745) (lf 1646745)) (node (lf 11879702697) (lf 1135030259721961502) (lf 11879702697) (lf 11879702697)) (node (lf 62128917192781) (lf 9298239994716249522262) (lf 62128917192781) (lf 62128917192781)) (node (lf 1085498367919390896) (lf 127553684439066) (lf 1085498367919390896) (lf 1085498367919390896))) (node (node (lf 5704458261) (lf 8926167094) (lf 5704458261) (lf 5704458261)) (node (lf 101716906541208) (lf 98961684086836) (lf 101716906541208) (lf 101716906541208)) (node (lf 53332287348821) (lf 15235153968) (lf 53332287348821) (lf 53332287348821)) (node (lf 1024123) (lf 8117423167627042734118) (lf 1024123) (lf 1024123))) (node (node (lf 34636696838159) (lf 123154362794068) (lf 34636696838159) (lf 34636696838159)) (node (lf 4228358193) (lf 1035945568885194806) (lf 4228358193) (lf 4228358193)) (node (lf 1013430876934635680) (lf 8117261024846317568014) (lf 1013430876934635680) (lf 1013430876934635680)) (lf 3260711)) (node (node (lf 1400971) (lf 1008901980485435422) (lf 1400971) (lf 1400971)) (node (lf 13893214411) (lf 1026932871938080844) (lf 13893214411) (lf 13893214411)) (node (lf 1941675) (lf 8560172037099036901396) (lf 1941675) (lf 1941675)) (lf 3375457)))) (node (node (node (node (lf 1138823) (lf 3285391) (lf 1138823) (lf 1138823)) (node (lf 15906152589) (lf 123151745204254) (lf 15906152589) (lf 15906152589)) (node (lf 112713566560397) (lf 9371981929517390020684) (lf 112713566560397) (lf 112713566560397)) (node (lf 15906676941) (lf 972865490509299734) (lf 15906676941) (lf 15906676941))) (node (node (lf 25840603766799) (lf 918829990421299246) (lf 25840603766799) (lf 25840603766799)) (node (lf 31339638579237) (lf 1144009971319881774) (lf 31339638579237) (lf 31339638579237)) (node (lf 8855446076609906966672) (lf 9372026979807314968678) (lf 8855446076609906966672) (lf 8855446076609906966672)) (node (lf 2023603) (lf 891817190561988670) (lf 2023603) (lf 2023603))) (node (node (lf 117657945956486) (lf 1008908580172857402) (lf 117657945956486) (lf 117657945956486)) (node (lf 4094124085) (lf 1008905279020630068) (lf 4094124085) (lf 4094124085)) (node (lf 53332555767885) (lf 78074720927756) (lf 53332555767885) (lf 53332555767885)) (node (lf 1720444884832075838) (lf 103366441533496) (lf 1720444884832075838) (lf 1720444884832075838))) (node (node (lf 10773348927599102173188) (lf 1135024762768031830) (lf 10773348927599102173188) (lf 10773348927599102173188)) (node (lf 97926681115943860034904068) (lf 7896125300132025040954) (lf 97926681115943860034904068) (lf 97926681115943860034904068)) (node (lf 1892455) (lf 103363622961166) (lf 1892455) (lf 1892455)) (lf 3506491))) (node (node (node (lf 1155205) (lf 3187075) (lf 1155205) (lf 1155205)) (node (lf 91277957943850287122169870) (lf 927853678659469342) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 44535523139599) (lf 8855446074954330406990) (lf 44535523139599) (lf 44535523139599)) (node (lf 16175194343) (lf 108861718052886) (lf 16175194343) (lf 16175194343))) (node (node (lf 5435957261) (lf 1144009971924451374) (lf 5435957261) (lf 5435957261)) (node (lf 101716973625493) (lf 9371864819434403758126) (lf 101716973625493) (lf 101716973625493)) (node (lf 102762974726248130400632900) (lf 1022418280549646358) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 16980549813) (lf 990910676015480920) (lf 16980549813) (lf 16980549813))) (node (node (lf 12416458905) (lf 1026932874152804428) (lf 12416458905) (lf 12416458905)) (node (lf 4228341815) (lf 102260219002934) (lf 4228341815) (lf 4228341815)) (node (lf 1843407) (lf 7231862344203410636812) (lf 1843407) (lf 1843407)) (node (lf 3195149) (lf 120958896275516) (lf 3195149) (lf 3195149))) (node (node (lf 1035923583082487942) (lf 1080989263820882020) (lf 1035923583082487942) (lf 1035923583082487942)) (node (lf 8486466154191170060422) (lf 1080966172667183162) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 1908841) (lf 84672327663636) (lf 1908841) (lf 1908841)) (lf 3457357))) (node (node (node (lf 1187975) (lf 98964972404743) (lf 1187975) (lf 1187975)) (node (lf 8781505959783715651750) (lf 125351037141022) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 113813078204559) (lf 1080989262411497556) (lf 113813078204559) (lf 113813078204559)) (node (lf 13577312605488242360368) (lf 101165404979226) (lf 13577312605488242360368) (lf 13577312605488242360368))) (node (node (lf 1812127763) (lf 1080962875676033076) (lf 1812127763) (lf 1812127763)) (node (lf 34638307581975) (lf 8855401021365870575662) (lf 34638307581975) (lf 34638307581975)) (node (lf 119311441748167) (lf 1859744) (lf 119311441748167) (lf 119311441748167)) (node (lf 16577798329) (lf 8117360117232259432486) (lf 16577798329) (lf 16577798329))) (node (node (lf 4093812749) (lf 1026933973798649934) (lf 4093812749) (lf 4093812749)) (node (lf 34638307647519) (lf 963883575726948406) (lf 34638307647519) (lf 34638307647519)) (node (lf 193520556769360) (lf 127552744914956) (lf 193520556769360) (lf 193520556769360)) (node (lf 3490077) (lf 8117504250012521594950) (lf 3490077) (lf 3490077))) (node (node (lf 15637749927) (lf 1144046255673950320) (lf 15637749927) (lf 15637749927)) (node (lf 15638012103) (lf 9371981919621785370682) (lf 15638012103) (lf 15638012103)) (node (lf 893027) (lf 7010555462912068419604) (lf 893027) (lf 893027)) (lf 3359063))) (node (node (node (lf 1812062219) (lf 123154362794014) (lf 1812062219) (lf 1812062219)) (node (lf 16174686377) (lf 1080990361923141662) (lf 16174686377) (lf 16174686377)) (node (lf 101553310987325458780586000) (lf 8855464099248444571744) (lf 101553310987325458780586000) (lf 101553310987325458780586000)) (node (lf 958563) (lf 855775199403425830) (lf 958563) (lf 958563))) (node (node (lf 99516071190675) (lf 125353251864630) (lf 99516071190675) (lf 99516071190675)) (node (lf 94905178124558541550600218) (lf 7600896326860307644468) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 15101272279) (lf 1022431476971077688) (lf 15101272279) (lf 15101272279)) (node (lf 14020088513050675347548) (lf 8117504232420335550502) (lf 14020088513050675347548) (lf 14020088513050675347548))) (node (node (lf 10551816850382935736334) (lf 126450682986501) (lf 10551816850382935736334) (lf 10551816850382935736334)) (node (lf 1441185969646010416) (lf 1026943867054456886) (lf 1441185969646010416) (lf 1441185969646010416)) (node (lf 1892579) (lf 855771899660582926) (lf 1892579) (lf 1892579)) (lf 3522863)) (node (node (lf 12550758563) (lf 1135002771930857502) (lf 12550758563) (lf 12550758563)) (node (lf 1695947) (lf 1144026463994544204) (lf 1695947) (lf 1695947)) (node (lf 1859787) (lf 8117504222524730900500) (lf 1859787) (lf 1859787)) (lf 3490145)))) (node (node (node (node (lf 1204363) (lf 3457393) (lf 1204363) (lf 1204363)) (node (lf 1062946280492531852) (lf 138546787041310) (lf 1062946280492531852) (lf 1062946280492531852)) (node (lf 114912724033677) (lf 1008919572671791182) (lf 114912724033677) (lf 114912724033677)) (node (lf 1941709) (lf 7674593214670058078230) (lf 1941709) (lf 1941709))) (node (node (lf 81605370651179753903570950) (lf 95666437783598) (lf 81605370651179753903570950) (lf 81605370651179753903570950)) (node (lf 33538661720085) (lf 7896044228741662457902) (lf 33538661720085) (lf 33538661720085)) (node (lf 1761491) (lf 1022418279878557708) (lf 1761491) (lf 1761491)) (node (lf 1108019663920054450) (lf 1044939577892864062) (lf 1108019663920054450) (lf 1108019663920054450))) (node (node (lf 3825410071) (lf 1080966174076698682) (lf 3825410071) (lf 3825410071)) (node (lf 68723570860085) (lf 8855401024664405458996) (lf 68723570860085) (lf 68723570860085)) (node (lf 6510321741) (lf 720658413146783756) (lf 6510321741) (lf 6510321741)) (node (lf 140204243271870) (lf 8117450199120411656248) (lf 140204243271870) (lf 140204243271870))) (node (node (lf 8412526037914533249156) (lf 1026943869269082208) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 1026930679425286276) (lf 8855355991966666555450) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 108203214782563297027211302) (lf 107761669537806) (lf 108203214782563297027211302) (lf 108203214782563297027211302)) (lf 3408193))) (node (node (node (lf 1105927) (lf 3416479) (lf 1105927) (lf 1105927)) (node (lf 97318524510351) (lf 1080976068271767582) (lf 97318524510351) (lf 97318524510351)) (node (lf 12322920481182758551566) (lf 9298194954321929224270) (lf 12322920481182758551566) (lf 12322920481182758551566)) (node (lf 17114718439) (lf 120956346138646) (lf 17114718439) (lf 17114718439))) (node (node (lf 11879456911) (lf 918833289090400308) (lf 11879456911) (lf 11879456911)) (node (lf 134702322458773) (lf 8412643134799017001006) (lf 134702322458773) (lf 134702322458773)) (node (lf 102762974726246480931749908) (lf 124805308432410) (lf 102762974726246480931749908) (lf 102762974726246480931749908)) (node (lf 8523800663) (lf 6789149506826970382372) (lf 8523800663) (lf 8523800663))) (node (node (lf 1269787) (lf 1080976069681348684) (lf 1269787) (lf 1269787)) (node (lf 4228309039) (lf 1080966172666970166) (lf 4228309039) (lf 4228309039)) (node (lf 17114603727) (lf 8117360102938608271372) (lf 17114603727) (lf 17114603727)) (node (lf 3260687) (lf 108864402407486) (lf 3260687) (lf 3260687))) (node (node (lf 3288670247) (lf 1144039658738401380) (lf 3288670247) (lf 3288670247)) (node (lf 4899528773) (lf 8486466146488078221370) (lf 4899528773) (lf 4899528773)) (node (lf 132506789404901) (lf 855771900063236116) (lf 132506789404901) (lf 132506789404901)) (lf 3440975))) (node (node (node (lf 1187973) (lf 95666437472286) (lf 1187973) (lf 1187973)) (node (lf 8781505959233624260750) (lf 139646433132574) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 131405532684431) (lf 1144040757645852756) (lf 131405532684431) (lf 131405532684431)) (node (lf 132507191877809) (lf 8117450182627737239578) (lf 132507191877809) (lf 132507191877809))) (node (node (lf 14161191059) (lf 1144013270325116980) (lf 14161191059) (lf 14161191059)) (node (lf 93696104730988573316399126) (lf 8855446057362144362542) (lf 93696104730988573316399126) (lf 93696104730988573316399126)) (node (lf 135804250415255) (lf 1022418281623388198) (lf 135804250415255) (lf 135804250415255)) (node (lf 16443449529) (lf 7231952430489609371686) (lf 16443449529) (lf 16443449529))) (node (node (lf 1279055281267048460) (lf 1135020364721520718) (lf 1279055281267048460) (lf 1279055281267048460)) (node (lf 140200551866543) (lf 1135020364117164086) (lf 140200551866543) (lf 140200551866543)) (node (lf 15101304993) (lf 8117234003248553295886) (lf 15101304993) (lf 15101304993)) (node (lf 3473695) (lf 127556637229126) (lf 3473695) (lf 3473695))) (node (node (lf 12416589993) (lf 1144052852877934716) (lf 12416589993) (lf 12416589993)) (node (lf 14564335817) (lf 927853679062138956) (lf 14564335817) (lf 14564335817)) (node (lf 909411) (lf 8560117993903508357140) (lf 909411) (lf 909411)) (lf 3490135))) (node (node (node (lf 13624254603) (lf 131950321729566) (lf 13624254603) (lf 13624254603)) (node (lf 3691421747) (lf 1144052852273938462) (lf 3691421747) (lf 3691421747)) (node (lf 132506252353743) (lf 9298194964217533874272) (lf 132506252353743) (lf 132506252353743)) (node (lf 974931) (lf 972874287273410608) (lf 974931) (lf 974931))) (node (node (lf 98966046916740) (lf 131950455947318) (lf 98966046916740) (lf 98966046916740)) (node (lf 103916399648939) (lf 9297996781644673400884) (lf 103916399648939) (lf 103916399648939)) (node (lf 15101272217) (lf 15235252284) (lf 15101272217) (lf 15101272217)) (node (lf 114852565098911132447113276) (lf 127554489745446) (lf 114852565098911132447113276) (lf 114852565098911132447113276))) (node (node (lf 15033704592) (lf 131950321729620) (lf 15033704592) (lf 15033704592)) (node (lf 1597507) (lf 1144037459110920246) (lf 1597507) (lf 1597507)) (node (lf 57731139018789) (lf 10738581518) (lf 57731139018789) (lf 57731139018789)) (lf 3473717)) (node (node (lf 11879669901) (lf 918833285130780702) (lf 11879669901) (lf 11879669901)) (node (lf 51132727140421) (lf 8855401037858544992332) (lf 51132727140421) (lf 51132727140421)) (node (lf 1941613) (lf 120956211920916) (lf 1941613) (lf 1941613)) (lf 3391845))))) (node (node (node (node (node (lf 548875) (lf 3424615) (lf 548875) (lf 548875)) (node (lf 11879620749) (lf 1135006070465789982) (lf 11879620749) (lf 11879620749)) (node (lf 100344237589254090412032012) (lf 9298167931624653324364) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (node (lf 7315693645) (lf 738678309885607958) (lf 7315693645) (lf 7315693645))) (node (node (lf 13624369291) (lf 139646903238686) (lf 13624369291) (lf 13624369291)) (node (lf 12550840499) (lf 837765192095285294) (lf 12550840499) (lf 12550840499)) (node (lf 123709085556881) (lf 8855473108646722584676) (lf 123709085556881) (lf 123709085556881)) (node (lf 111830139851395718072385586) (lf 855787294031331388) (lf 111830139851395718072385586) (lf 111830139851395718072385586))) (node (node (lf 47832447049751) (lf 139647037456438) (lf 47832447049751) (lf 47832447049751)) (node (lf 105015911211163) (lf 8265060178308352278580) (lf 105015911211163) (lf 105015911211163)) (node (lf 14832787659) (lf 15235416144) (lf 14832787659) (lf 14832787659)) (node (lf 139104597278908) (lf 104465416306736) (lf 139104597278908) (lf 139104597278908))) (node (node (lf 12013838499) (lf 139646433132549) (lf 12013838499) (lf 12013838499)) (node (lf 13624729795) (lf 1080990361923141686) (lf 13624729795) (lf 13624729795)) (node (lf 134705812644005) (lf 91268994875406) (lf 134705812644005) (lf 134705812644005)) (lf 3522871))) (node (node (node (lf 1597603) (lf 3391859) (lf 1597603) (lf 1597603)) (node (lf 34637904994347) (lf 963872580610506782) (lf 34637904994347) (lf 34637904994347)) (node (lf 8707854109071898132676) (lf 1144027563506171982) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 7584210991) (lf 8117396137233185439766) (lf 7584210991) (lf 7584210991))) (node (node (lf 927837190414786694) (lf 1035923580733145134) (lf 927837190414786694) (lf 927837190414786694)) (node (lf 103916265447603) (lf 9297996778346138517550) (lf 103916265447603) (lf 103916265447603)) (node (lf 51132995625029) (lf 124805308383252) (lf 51132995625029) (lf 51132995625029)) (node (lf 7852564565) (lf 936857584882286662) (lf 7852564565) (lf 7852564565))) (node (node (lf 10268893333) (lf 1144016568994218042) (lf 10268893333) (lf 10268893333)) (node (lf 8389107765) (lf 8855464075059188760628) (lf 8389107765) (lf 8389107765)) (node (lf 8389369933) (lf 846764700271607820) (lf 8389369933) (lf 8389369933)) (node (lf 3383707) (lf 127555697705016) (lf 3383707) (lf 3383707))) (node (node (lf 88858040197222780681601030) (lf 1080987064931844192) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 56630687883331) (lf 8486430117691059191866) (lf 56630687883331) (lf 56630687883331)) (node (lf 131407143297191) (lf 8117540248023215046670) (lf 131407143297191) (lf 131407143297191)) (lf 3227973))) (node (node (node (lf 1171591) (lf 3359103) (lf 1171591) (lf 1171591)) (node (lf 131404458762415) (lf 1008919572671741982) (lf 131404458762415) (lf 131404458762415)) (node (lf 114912858300559) (lf 1080981565829988436) (lf 114912858300559) (lf 114912858300559)) (node (lf 16040714415) (lf 972865490777735194) (lf 16040714415) (lf 16040714415))) (node (node (lf 11879587985) (lf 1008905281637974068) (lf 11879587985) (lf 11879587985)) (node (lf 9002857884217955877012) (lf 1008901980485746734) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 48934106488855) (lf 124807321747518) (lf 48934106488855) (lf 48934106488855)) (node (lf 2089207) (lf 96768029491236) (lf 2089207) (lf 2089207))) (node (node (lf 102264984453258) (lf 1144026464464650316) (lf 102264984453258) (lf 102264984453258)) (node (lf 8523341855) (lf 963882476215304246) (lf 8523341855) (lf 8523341855)) (node (lf 139653010866382) (lf 104463000387596) (lf 139653010866382) (lf 139653010866382)) (node (lf 3211543) (lf 7674737355146901635140) (lf 3211543) (lf 3211543))) (node (node (lf 7046766629) (lf 1144040757645852677) (lf 7046766629) (lf 7046766629)) (node (lf 5973286981) (lf 9298167921729048674362) (lf 5973286981) (lf 5973286981)) (node (lf 15638257833) (lf 990879888884596756) (lf 15638257833) (lf 15638257833)) (lf 3211601))) (node (node (node (lf 1384593) (lf 102263507337246) (lf 1384593) (lf 1384593)) (node (lf 7583703081) (lf 1026943867054456862) (lf 7583703081) (lf 7583703081)) (node (lf 62127843434573) (lf 9298167937122211463254) (lf 62127843434573) (lf 62127843434573)) (node (lf 1085498367919587536) (lf 114359544709146) (lf 1085498367919587536) (lf 1085498367919587536))) (node (node (lf 14161240211) (lf 113258623778870) (lf 14161240211) (lf 14161240211)) (node (lf 11511025036863824265240) (lf 9298194936729743179822) (lf 11511025036863824265240) (lf 11511025036863824265240)) (node (lf 135804116066455) (lf 1022435873809694758) (lf 135804116066455) (lf 135804116066455)) (node (lf 1108019664322756792) (lf 103365233573926) (lf 1108019664322756792) (lf 1108019664322756792))) (node (node (lf 17044242358287) (lf 117656670355540) (lf 17044242358287) (lf 17044242358287)) (node (lf 17047216302) (lf 138546787287094) (lf 17047216302) (lf 17047216302)) (node (lf 123709890961569) (lf 8117243010447808053262) (lf 123709890961569) (lf 123709890961569)) (node (lf 3309861) (lf 127558113624156) (lf 3309861) (lf 3309861))) (node (node (lf 1433771) (lf 927837185984806942) (lf 1433771) (lf 1433771)) (node (lf 5302231115) (lf 9371873843126332932172) (lf 5302231115) (lf 5302231115)) (node (lf 1958125) (lf 104463537258516) (lf 1958125) (lf 1958125)) (lf 3277145)))) (node (node (node (node (lf 1204357) (lf 3359083) (lf 1204357) (lf 1204357)) (node (lf 15906250893) (lf 113254932594718) (lf 15906250893) (lf 15906250893)) (node (lf 114912724082885) (lf 9298185946023162839116) (lf 114912724082885) (lf 114912724082885)) (node (lf 16175177933) (lf 882793497961725974) (lf 16175177933) (lf 16175177933))) (node (node (lf 13758505101) (lf 95666437537838) (lf 13758505101) (lf 13758505101)) (node (lf 12550824083) (lf 1026916379263418414) (lf 12550824083) (lf 12550824083)) (node (lf 8855446076609906966728) (lf 9372026978707803340900) (lf 8855446076609906966728) (lf 8855446076609906966728)) (node (lf 2007219) (lf 1044938478381236284) (lf 2007219) (lf 2007219))) (node (node (lf 83573018345606) (lf 102263507550266) (lf 83573018345606) (lf 83573018345606)) (node (lf 846779546229620890) (lf 8265069185507607035956) (lf 846779546229620890) (lf 846779546229620890)) (node (lf 1663131) (lf 15571116136) (lf 1663131) (lf 1663131)) (node (lf 1720444884832141422) (lf 118759067680816) (lf 1720444884832141422) (lf 1720444884832141422))) (node (node (lf 1351717) (lf 1035945571099918422) (lf 1351717) (lf 1351717)) (node (lf 46734412161093) (lf 1144052852273938486) (lf 46734412161093) (lf 46734412161093)) (node (lf 8707908163813707907236) (lf 7010591488410552565774) (lf 8707908163813707907236) (lf 8707908163813707907236)) (lf 3391803))) (node (node (node (lf 172037) (lf 3539315) (lf 172037) (lf 172037)) (node (lf 25841409253391) (lf 1080966172666970142) (lf 25841409253391) (lf 25841409253391)) (node (lf 8707854107422429315212) (lf 9298122896727891165262) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 8523735119) (lf 8117423158830949711894) (lf 8523735119) (lf 8523735119))) (node (node (lf 3288473615) (lf 1135002771930857477) (lf 3288473615) (lf 3288473615)) (node (lf 103915996995733) (lf 7896125293534955274286) (lf 103915996995733) (lf 103915996995733)) (node (lf 51133264076821) (lf 15234924564) (lf 51133264076821) (lf 51133264076821)) (node (lf 2007269) (lf 972891879459455056) (lf 2007269) (lf 2007269))) (node (node (lf 10805780629) (lf 112159246417996) (lf 10805780629) (lf 10805780629)) (node (lf 16980091061) (lf 9372080995515052818484) (lf 16980091061) (lf 16980091061)) (node (lf 139103322218701) (lf 972865489838211084) (lf 139103322218701) (lf 139103322218701)) (node (lf 3260681) (lf 108864268189756) (lf 3260681) (lf 3260681))) (node (node (lf 783718705347707014) (lf 1144037459715145824) (lf 783718705347707014) (lf 783718705347707014)) (node (lf 127008023109831) (lf 1008908577555513402) (lf 127008023109831) (lf 127008023109831)) (node (lf 8781695141208057757862) (lf 720658413683654676) (lf 8781695141208057757862) (lf 8781695141208057757862)) (lf 3342663))) (node (node (node (lf 598057) (lf 3473791) (lf 598057) (lf 598057)) (node (lf 131403384938639) (lf 1144027563506122782) (lf 131403384938639) (lf 131403384938639)) (node (lf 16040730831) (lf 1080987063388209236) (lf 16040730831) (lf 16040730831)) (node (lf 13577312605488510992464) (lf 8117315074638915878938) (lf 13577312605488510992464) (lf 13577312605488510992464))) (node (node (lf 1204243) (lf 1035926879268028468) (lf 1204243) (lf 1204243)) (node (lf 31339772698647) (lf 1135002771931168814) (lf 31339772698647) (lf 31339772698647)) (node (lf 12618104419557713690646) (lf 124809066578008) (lf 12618104419557713690646) (lf 12618104419557713690646)) (node (lf 17114783959) (lf 104464611000356) (lf 17114783959) (lf 17114783959))) (node (node (lf 4093861901) (lf 963883579015348302) (lf 4093861901) (lf 4093861901)) (node (lf 34638576082975) (lf 1135019264605519926) (lf 34638576082975) (lf 34638576082975)) (node (lf 1585320401323098192) (lf 8117504218126684389388) (lf 1585320401323098192) (lf 1585320401323098192)) (node (lf 3375389) (lf 118760409858116) (lf 3375389) (lf 3375389))) (node (node (lf 11342766245) (lf 1135039056419192944) (lf 11342766245) (lf 11342766245)) (node (lf 13490512069) (lf 9371972912422530613306) (lf 13490512069) (lf 13490512069)) (node (lf 16175145129) (lf 8560027921910960783380) (lf 16175145129) (lf 16175145129)) (lf 3424597))) (node (node (node (lf 1646761) (lf 8926167070) (lf 1646761) (lf 1646761)) (node (lf 11879702673) (lf 1144037459110920222) (lf 11879702673) (lf 11879702673)) (node (lf 53331750395921) (lf 9372026971011221946454) (lf 53331750395921) (lf 53331750395921)) (node (lf 1085498367650955440) (lf 855774099891798052) (lf 1085498367650955440) (lf 1085498367650955440))) (node (node (lf 46732801155093) (lf 9060384822) (lf 46732801155093) (lf 46732801155093)) (node (lf 1531963) (lf 1026919677798301748) (lf 1531963) (lf 1531963)) (node (lf 103971162662587912732344344) (lf 1022420481854636088) (lf 103971162662587912732344344) (lf 103971162662587912732344344)) (node (lf 1040507) (lf 104464745218086) (lf 1040507) (lf 1040507))) (node (node (lf 1288063580369010710) (lf 125351037140997) (lf 1288063580369010710) (lf 1288063580369010710)) (node (lf 4228325425) (lf 1080981565829988406) (lf 4228325425) (lf 4228325425)) (node (lf 827491) (lf 84671925010446) (lf 827491) (lf 827491)) (lf 3440943)) (node (node (lf 11745452195) (lf 1026916379263352862) (lf 11745452195) (lf 11745452195)) (node (lf 13758980291) (lf 1035940071327039564) (lf 13758980291) (lf 13758980291)) (node (lf 1958115) (lf 107762072190996) (lf 1958115) (lf 1958115)) (lf 3408225)))) (node (node (node (node (lf 1204359) (lf 3375473) (lf 1204359) (lf 1204359)) (node (lf 15906349197) (lf 125351036895262) (lf 15906349197) (lf 15906349197)) (node (lf 121509793849485) (lf 9298239989218691383372) (lf 121509793849485) (lf 121509793849485)) (node (lf 1941733) (lf 990879889018814486) (lf 1941733) (lf 1941733))) (node (node (lf 25840603750411) (lf 918829990555516974) (lf 25840603750411) (lf 25840603750411)) (node (lf 29140480991253) (lf 7527109347266800336942) (lf 29140480991253) (lf 29140480991253)) (node (lf 8855446076609906933904) (lf 9372081023002843512934) (lf 8855446076609906933904) (lf 8855446076609906933904)) (node (lf 1859795) (lf 936853186835775550) (lf 1859795) (lf 1859795))) (node (node (lf 117657878806662) (lf 1026922978682372154) (lf 117657878806662) (lf 117657878806662)) (node (lf 499771) (lf 1026919677798547508) (lf 499771) (lf 499771)) (node (lf 68725987057749) (lf 720657313635139596) (lf 68725987057749) (lf 68725987057749)) (node (lf 14093884496544902529086) (lf 7674701319752812838968) (lf 14093884496544902529086) (lf 14093884496544902529086))) (node (node (lf 12148056227) (lf 1135024762902249558) (lf 12148056227) (lf 12148056227)) (node (lf 125907571876035) (lf 8265060181606887161914) (lf 125907571876035) (lf 125907571876035)) (node (lf 57731273252903) (lf 8117423154432903200782) (lf 57731273252903) (lf 57731273252903)) (lf 3522875))) (node (node (node (lf 1220741) (lf 3219847) (lf 1220741) (lf 1220741)) (node (lf 91277957943849737030778894) (lf 112155823800350) (lf 91277957943849737030778894) (lf 91277957943849737030778894)) (node (lf 44535523106831) (lf 9298167932724164952142) (lf 44535523106831) (lf 44535523106831)) (node (lf 17114734831) (lf 8117504223624242528278) (lf 17114734831) (lf 17114734831))) (node (node (lf 5436219409) (lf 98964972421172) (lf 5436219409) (lf 5436219409)) (node (lf 134702591025317) (lf 927837186387722286) (lf 134702591025317) (lf 134702591025317)) (node (lf 102762089264516544363790356) (lf 1022420479572934678) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (node (lf 16443547829) (lf 14496825432) (lf 16443547829) (lf 16443547829))) (node (node (lf 14563942553) (lf 1035940071326973957) (lf 14563942553) (lf 14563942553)) (node (lf 4228341807) (lf 1008908577555300406) (lf 4228341807) (lf 4228341807)) (node (lf 2089185) (lf 7674584201973245181964) (lf 2089185) (lf 2089185)) (node (lf 3326221) (lf 127555966140476) (lf 3326221) (lf 3326221))) (node (node (lf 1035923583015338118) (lf 1135032458745249797) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 8486466157489772093574) (lf 1135009369000935482) (lf 8486466157489772093574) (lf 8486466157489772093574)) (node (lf 62129454243941) (lf 792721505279934484) (lf 62129454243941) (lf 62129454243941)) (lf 3490125))) (node (node (node (lf 1253511) (lf 9060139013) (lf 1253511) (lf 1253511)) (node (lf 8781442908838841073806) (lf 126450682986526) (lf 8781442908838841073806) (lf 8781442908838841073806)) (node (lf 13893197967) (lf 1144039658134208596) (lf 13893197967) (lf 13893197967)) (node (lf 13577312604388730732592) (lf 103364428267546) (lf 13577312604388730732592) (lf 13577312604388730732592))) (node (node (lf 10134659219) (lf 1135006070465789957) (lf 10134659219) (lf 10134659219)) (node (lf 93696104730989123407855654) (lf 9298122879135705120814) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 14564384967) (lf 1022420480512458788) (lf 14564384967) (lf 14564384967)) (node (lf 16577667257) (lf 8560081975002093977638) (lf 16577667257) (lf 16577667257))) (node (node (lf 6241296397) (lf 1035941170838618117) (lf 6241296397) (lf 6241296397)) (node (lf 69823216672815) (lf 1008919572671742006) (lf 69823216672815) (lf 69823216672815)) (node (lf 1585320401323098192) (lf 720657313769357326) (lf 1585320401323098192) (lf 1585320401323098192)) (node (lf 3522845) (lf 114362497499206) (lf 3522845) (lf 3522845))) (node (node (lf 11879653541) (lf 1144046255808168048) (lf 11879653541) (lf 11879653541)) (node (lf 14027399365) (lf 9298239979323086733370) (lf 14027399365) (lf 14027399365)) (node (lf 1007725) (lf 8117360107336654782484) (lf 1007725) (lf 1007725)) (lf 3408215))) (node (node (node (lf 9597722763) (lf 125353386082334) (lf 9597722763) (lf 9597722763)) (node (lf 16174686353) (lf 1135033558256893982) (lf 16174686353) (lf 16174686353)) (node (lf 101553901350691461298454544) (lf 9298185957018279116896) (lf 101553901350691461298454544) (lf 101553901350691461298454544)) (node (lf 958547) (lf 990883188224786470) (lf 958547) (lf 958547))) (node (node (lf 810731505810817156) (lf 126450682740741) (lf 810731505810817156) (lf 810731505810817156)) (node (lf 105016045559987) (lf 8264979113515059462196) (lf 105016045559987) (lf 105016045559987)) (node (lf 14564384969) (lf 1022421581634715708) (lf 14564384969) (lf 14564384969)) (node (lf 14020088513050675347516) (lf 114360350015526) (lf 14020088513050675347516) (lf 14020088513050675347516))) (node (node (lf 10805772432) (lf 126452763508820) (lf 10805772432) (lf 10805772432)) (node (lf 175926021685304) (lf 1035951066443415606) (lf 175926021685304) (lf 175926021685304)) (node (lf 1859779) (lf 882793497424855054) (lf 1859779) (lf 1859779)) (lf 3309873)) (node (node (lf 12550758539) (lf 1144009971319816222) (lf 12550758539) (lf 12550758539)) (node (lf 1663171) (lf 8265105227498765598796) (lf 1663171) (lf 1663171)) (node (lf 1859755) (lf 114359142055956) (lf 1859755) (lf 1859755)) (lf 3514795)))) (node (node (node (node (lf 1335435) (lf 3482023) (lf 1335435) (lf 1335435)) (node (lf 1062952877965000844) (lf 139646432886814) (lf 1062952877965000844) (lf 1062952877965000844)) (node (lf 121510062301325) (lf 1026933971449708622) (lf 121510062301325) (lf 121510062301325)) (node (lf 1957999) (lf 8117315072439892623382) (lf 1957999) (lf 1957999))) (node (node (lf 81605370723237347941498886) (lf 95666572001326) (lf 81605370723237347941498886) (lf 81605370723237347941498886)) (node (lf 93091568025198314593337380) (lf 8264979110216524578862) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 14430134467) (lf 15234859020) (lf 14430134467) (lf 14430134467)) (node (lf 2007157) (lf 12751994942) (lf 2007157) (lf 2007157))) (node (node (lf 5972893719) (lf 1080966174210916410) (lf 5972893719) (lf 5972893719)) (node (lf 8389107771) (lf 8486511179185817124916) (lf 8389107771) (lf 8389107771)) (node (lf 8389402717) (lf 82472767504396) (lf 8389402717) (lf 8389402717)) (node (lf 3162371) (lf 8560172056890246201400) (lf 3162371) (lf 3162371))) (node (node (lf 1368103) (lf 1026943869403299936) (lf 1368103) (lf 1368103)) (node (lf 1026932878448541828) (lf 9298077849736501100602) (lf 1026932878448541828) (lf 1026932878448541828)) (node (lf 131407277777095) (lf 8117459183229922230286) (lf 131407277777095) (lf 131407277777095)) (lf 3440961))) (node (node (node (lf 122887) (lf 3441021) (lf 122887) (lf 122887)) (node (lf 105015240155303) (lf 1135019264605519902) (lf 105015240155303) (lf 105015240155303)) (node (lf 12322920481182758518798) (lf 9298239990318203011150) (lf 12322920481182758518798) (lf 12322920481182758518798)) (node (lf 16040911055) (lf 846764701211131930) (lf 16040911055) (lf 16040911055))) (node (node (lf 14026940559) (lf 927840488210939956) (lf 14026940559) (lf 14026940559)) (node (lf 6936804533563976614036) (lf 8486430111093989425198) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 102762974726248130400518164) (lf 124805576917028) (lf 102762974726248130400518164) (lf 102762974726248130400518164)) (node (lf 8523800631) (lf 7010510435711887654948) (lf 8523800631) (lf 8523800631))) (node (node (lf 2080595979) (lf 1080976069815566412) (lf 2080595979) (lf 2080595979)) (node (lf 4228309023) (lf 1135009369000722486) (lf 4228309023) (lf 4228309023)) (node (lf 1761487) (lf 96766418878476) (lf 1761487) (lf 1761487)) (node (lf 3195157) (lf 114361960628286) (lf 3195157) (lf 3195157))) (node (node (lf 3825541159) (lf 1080990361923141637) (lf 3825541159) (lf 3825541159)) (node (lf 5436416071) (lf 9298122885732774887482) (lf 5436416071) (lf 5436416071)) (node (lf 15638257893) (lf 882793497827508244) (lf 15638257893) (lf 15638257893)) (lf 3457359))) (node (node (node (lf 1253509) (lf 95666571690014) (lf 1253509) (lf 1253509)) (node (lf 1450033) (lf 1008923970718318622) (lf 1450033) (lf 1450033)) (node (lf 16040714383) (lf 1135039055815114836) (lf 16040714383) (lf 16040714383)) (node (lf 132507057856721) (lf 107762474844186) (lf 132507057856721) (lf 132507057856721))) (node (node (lf 10403111059) (lf 102263507337270) (lf 10403111059) (lf 10403111059)) (node (lf 1515577) (lf 9298167915131978907694) (lf 1515577) (lf 1515577)) (node (lf 14430134423) (lf 1022420480646676518) (lf 14430134423) (lf 14430134423)) (node (lf 15638143161) (lf 7674674288259443916838) (lf 15638143161) (lf 15638143161))) (node (node (lf 1279072873453092876) (lf 1135020364855738446) (lf 1279072873453092876) (lf 1279072873453092876)) (node (lf 12819316910) (lf 1144027563506122806) (lf 12819316910) (lf 12819316910)) (node (lf 15101272273) (lf 81373390077966) (lf 15101272273) (lf 15101272273)) (node (lf 3490079) (lf 8117540284307098763344) (lf 3490079) (lf 3490079))) (node (node (lf 15637815465) (lf 810743593928343582) (lf 15637815465) (lf 15637815465)) (node (lf 15638077641) (lf 7896134317226884448332) (lf 15638077641) (lf 15638077641)) (node (lf 909355) (lf 101165002326036) (lf 909355) (lf 909355)) (lf 3539287))) (node (node (node (lf 10403045515) (lf 131950455947294) (lf 10403045515) (lf 10403045515)) (node (lf 3959857203) (lf 6862999539014284247086) (lf 3959857203) (lf 3959857203)) (node (lf 132505178595473) (lf 9371981940512506298464) (lf 132505178595473) (lf 132505178595473)) (node (lf 974899) (lf 990888685782925360) (lf 974899) (lf 974899))) (node (node (lf 98966248267908) (lf 138546787041285) (lf 98966248267908) (lf 98966248267908)) (node (lf 103916399648923) (lf 9371783757939645825076) (lf 103916399648923) (lf 103916399648923)) (node (lf 1008925627905540248) (lf 1044959920871243838) (lf 1008925627905540248) (lf 1008925627905540248)) (node (lf 14020088509751603462204) (lf 101166881374256) (lf 14020088509751603462204) (lf 14020088509751603462204))) (node (node (lf 123156108083344) (lf 131950455947348) (lf 123156108083344) (lf 123156108083344)) (node (lf 4765294659) (lf 1035953265466703926) (lf 4765294659) (lf 4765294659)) (node (lf 107598678076773038304280644) (lf 7674584203072756809742) (lf 107598678076773038304280644) (lf 107598678076773038304280644)) (lf 3408183)) (node (node (lf 12684976293) (lf 98961684070430) (lf 12684976293) (lf 12684976293)) (node (lf 44535388872717) (lf 9298122895628379537484) (lf 44535388872717) (lf 44535388872717)) (node (lf 7584194661) (lf 127553281785876) (lf 7584194661) (lf 7584194661)) (lf 3424613))))) (node (node (node (node (node (lf 286739) (lf 3457383) (lf 286739) (lf 286739)) (node (lf 15906250917) (lf 1144013269854748702) (lf 15906250917) (lf 15906250917)) (node (lf 100344827939109294114947084) (lf 9371954907919625748556) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 8389501005) (lf 828750302433181718) (lf 8389501005) (lf 8389501005))) (node (node (lf 1155085) (lf 139647037456414) (lf 1155085) (lf 1155085)) (node (lf 12148170915) (lf 927837185984872494) (lf 12148170915) (lf 12148170915)) (node (lf 132505178579089) (lf 9298194966416557129828) (lf 132505178579089) (lf 132505178579089)) (node (lf 2023669) (lf 891816091050360892) (lf 2023669) (lf 2023669))) (node (node (lf 84022336846697872777953286) (lf 918836587491065914) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 855787295844221098) (lf 8855355988668131672116) (lf 855787295844221098) (lf 855787295844221098)) (node (lf 14832722075) (lf 15235481688) (lf 14832722075) (lf 14832722075)) (node (lf 139104060407996) (lf 107763951239216) (lf 139104060407996) (lf 139104060407996))) (node (node (lf 11476983971) (lf 139646903238740) (lf 11476983971) (lf 11476983971)) (node (lf 14161600707) (lf 1135033558256894006) (lf 14161600707) (lf 14161600707)) (node (lf 128108474179749) (lf 7674638246268285353998) (lf 128108474179749) (lf 128108474179749)) (lf 3277113))) (node (node (node (lf 7158066364012550996100) (lf 3424627) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 34637904994343) (lf 1008908577555300382) (lf 34637904994343) (lf 34637904994343)) (node (lf 8117504253868195217548) (lf 8265105228598277226574) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 8523735143) (lf 101165136543766) (lf 8523735143) (lf 8523735143))) (node (node (lf 927837190347636870) (lf 1035923580867362862) (lf 927837190347636870) (lf 927837190347636870)) (node (lf 101716973740197) (lf 9371783754641110941742) (lf 101716973740197) (lf 101716973740197)) (node (lf 51132995624981) (lf 1022408384810631188) (lf 51132995624981) (lf 51132995624981)) (node (lf 7852564533) (lf 972886381901316166) (lf 7852564533) (lf 7852564533))) (node (node (lf 10805780631) (lf 927853682484691020) (lf 10805780631) (lf 10805780631)) (node (lf 12685107381) (lf 8855473082258443518004) (lf 12685107381) (lf 12685107381)) (node (lf 15101305037) (lf 855771899526365196) (lf 15101305037) (lf 15101305037)) (node (lf 3178761) (lf 104466221613116) (lf 3178761) (lf 3178761))) (node (node (lf 88859811084653856798556166) (lf 1135030260326170720) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 56630687948871) (lf 8855364999165921312826) (lf 56630687948871) (lf 56630687948871)) (node (lf 135805189808295) (lf 118756785979406) (lf 135805189808295) (lf 135805189808295)) (lf 3260741))) (node (node (node (lf 1237127) (lf 3383707) (lf 1237127) (lf 1237127)) (node (lf 131403519221903) (lf 1026933971449659422) (lf 131403519221903) (lf 131403519221903)) (node (lf 14027448519) (lf 1135024762163740756) (lf 14027448519) (lf 14027448519)) (node (lf 9372026984762097385646) (lf 990879889287249946) (lf 9372026984762097385646) (lf 9372026984762097385646))) (node (node (lf 14027071633) (lf 1026919680013271092) (lf 14027071633) (lf 14027071633)) (node (lf 9002857885867424645268) (lf 1026916379263664174) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 47834326425623) (lf 124807724400708) (lf 47834326425623) (lf 47834326425623)) (node (lf 2023655) (lf 7231952429390097743908) (lf 2023655) (lf 2023655))) (node (node (lf 1812111373) (lf 1144026464598868044) (lf 1812111373) (lf 1812111373)) (node (lf 34638576148527) (lf 1008918473160097846) (lf 34638576148527) (lf 34638576148527)) (node (lf 1843297) (lf 8117450174931155845132) (lf 1843297) (lf 1843297)) (node (lf 3227927) (lf 8117459212916736180292) (lf 3227927) (lf 3227927))) (node (node (lf 3825606697) (lf 1144040758115811430) (lf 3825606697) (lf 3825606697)) (node (lf 7047028805) (lf 9371954898024021098554) (lf 7047028805) (lf 7047028805)) (node (lf 16175145189) (lf 10738630676) (lf 16175145189) (lf 16175145189)) (lf 3244369))) (node (node (node (lf 1646737) (lf 102263641554974) (lf 1646737) (lf 1646737)) (node (lf 7583703057) (lf 1035951066443415582) (lf 7583703057) (lf 7583703057)) (node (lf 62128917192783) (lf 8855473100950141190230) (lf 62128917192783) (lf 62128917192783)) (node (lf 1085498367919587504) (lf 118757591285786) (lf 1085498367919587504) (lf 1085498367919587504))) (node (node (lf 7748434236364146507923) (lf 113258757996598) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 12416622761) (lf 9298239972726016966702) (lf 12416622761) (lf 12416622761)) (node (lf 9076770979996205891734) (lf 15235072038) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 135255501242552) (lf 7231979452087373643814) (lf 135255501242552) (lf 135255501242552))) (node (node (lf 34636696870935) (lf 117656804573268) (lf 34636696870935) (lf 34636696870935)) (node (lf 139650796044462) (lf 139646433132598) (lf 139650796044462) (lf 139650796044462)) (node (lf 123709890896033) (lf 82472901722126) (lf 123709890896033) (lf 123709890896033)) (lf 3162407)) (node (node (lf 1400995) (lf 95663149137950) (lf 1400995) (lf 1400995)) (node (lf 5167996995) (lf 963882476215369804) (lf 5167996995) (lf 5167996995)) (node (lf 1941731) (lf 7305793440084505690132) (lf 1941731) (lf 1941731)) (lf 3342681)))) (node (node (node (node (lf 1335429) (lf 3391851) (lf 1335429) (lf 1335429)) (node (lf 12684927117) (lf 5637586974) (lf 12684927117) (lf 12684927117)) (node (lf 121510062301387) (lf 9371972922318135263308) (lf 121510062301387) (lf 121510062301387)) (node (lf 1974509) (lf 891800697216483350) (lf 1974509) (lf 1974509))) (node (node (lf 918813498284261508) (lf 837765197128482862) (lf 918813498284261508) (lf 918813498284261508)) (node (lf 837768498751226002) (lf 1080959575597170734) (lf 837768498751226002) (lf 837768498751226002)) (node (lf 8265082710607389065360) (lf 9372081021903331885156) (lf 8265082710607389065360) (lf 8265082710607389065360)) (node (lf 2023651) (lf 12617777212) (lf 2023651) (lf 2023651))) (node (node (lf 963853893275631750) (lf 102263641767994) (lf 963853893275631750) (lf 963853893275631750)) (node (lf 855786745484361882) (lf 8855364995867386429492) (lf 855786745484361882) (lf 855786745484361882)) (node (lf 120960373571738) (lf 720654015100207116) (lf 120960373571738) (lf 120960373571738)) (node (lf 14093884496544902529086) (lf 120958090969136) (lf 14093884496544902529086) (lf 14093884496544902529086))) (node (node (lf 10773132748219717271556) (lf 1080981567373705302) (lf 10773132748219717271556) (lf 10773132748219717271556)) (node (lf 55531042086981) (lf 7600977394952135344186) (lf 55531042086981) (lf 55531042086981)) (node (lf 9003056068993060733092) (lf 7674674275065304383502) (lf 9003056068993060733092) (lf 9003056068993060733092)) (lf 3440955))) (node (node (node (lf 303109) (lf 3252619) (lf 303109) (lf 303109)) (node (lf 34637770711055) (lf 1135009369000722462) (lf 34637770711055) (lf 34637770711055)) (node (lf 8707854109071898083468) (lf 8412724217184495861838) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 8523735087) (lf 104463671476246) (lf 8523735087) (lf 8523735087))) (node (node (lf 5435957263) (lf 1135002772535476270) (lf 5435957263) (lf 5435957263)) (node (lf 103916265447589) (lf 8265060175009817395246) (lf 103916265447589) (lf 103916265447589)) (node (lf 48933972254741) (lf 124805308399638) (lf 48933972254741) (lf 48933972254741)) (node (lf 2007221) (lf 990906277968969808) (lf 2007221) (lf 2007221))) (node (node (lf 12416393365) (lf 963882479503720524) (lf 12416393365) (lf 12416393365)) (node (lf 138551150198964) (lf 918836583665713206) (lf 138551150198964) (lf 138551150198964)) (node (lf 138553499295948) (lf 990879888347725836) (lf 138553499295948) (lf 138553499295948)) (node (lf 3293449) (lf 114361826410556) (lf 3293449) (lf 3293449))) (node (node (lf 8486285992611741450374) (lf 1035953265466703877) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 7896134315035445444742) (lf 1026922976333430842) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 9076843046387410583718) (lf 82473304375316) (lf 9076843046387410583718) (lf 9076843046387410583718)) (lf 3375437))) (node (node (node (lf 79791760605869320014184452) (lf 3506559) (lf 79791760605869320014184452) (lf 79791760605869320014184452)) (node (lf 131404458745999) (lf 117653516222494) (lf 131404458745999) (lf 131404458745999)) (node (lf 14027448463) (lf 1135030259721961556) (lf 14027448463) (lf 14027448463)) (node (lf 13577312605488510992432) (lf 8117360110635189665818) (lf 13577312605488510992432) (lf 13577312605488510992432))) (node (node (lf 1543675923) (lf 1035926879402246196) (lf 1543675923) (lf 1543675923)) (node (lf 34638307680279) (lf 1144009971320127534) (lf 34638307680279) (lf 34638307680279)) (node (lf 12618104419007622332438) (lf 124809335013468) (lf 12618104419007622332438) (lf 12618104419007622332438)) (node (lf 16577781975) (lf 8117459195324550135844) (lf 16577781975) (lf 16577781975))) (node (node (lf 6241345549) (lf 1008919575154917454) (lf 6241345549) (lf 6241345549)) (node (lf 69823216705583) (lf 1144026463994478646) (lf 69823216705583) (lf 69823216705583)) (node (lf 193520556802136) (lf 114358605185036) (lf 193520556802136) (lf 193520556802136)) (node (lf 3391773) (lf 120959433146436) (lf 3391773) (lf 3391773))) (node (node (lf 11879653543) (lf 1135039055815114759) (lf 11879653543) (lf 11879653543)) (node (lf 14027399367) (lf 8855473085556978401338) (lf 14027399367) (lf 14027399367)) (node (lf 8855486620552901755048) (lf 90169885884436) (lf 8855486620552901755048) (lf 8855486620552901755048)) (lf 3473749))) (node (node (node (lf 7379454317793767374980) (lf 9060384798) (lf 7379454317793767374980) (lf 7379454317793767374980)) (node (lf 16174686383) (lf 1135032458745249822) (lf 16174686383) (lf 16174686383)) (node (lf 62128917192777) (lf 9372081014206750490710) (lf 62128917192777) (lf 62128917192777)) (node (lf 1085497268139327664) (lf 11007164452) (lf 1085497268139327664) (lf 1085497268139327664))) (node (node (lf 5704687637) (lf 117656670355510) (lf 5704687637) (lf 5704687637)) (node (lf 94905178124558541550665770) (lf 1080962874132054068) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (node (lf 12691792317210438467608) (lf 1022421581366280248) (lf 12691792317210438467608) (lf 12691792317210438467608)) (node (lf 1007675) (lf 107763280150566) (lf 1007675) (lf 1007675))) (node (node (lf 1288063580369010702) (lf 125353251864660) (lf 1288063580369010702) (lf 1288063580369010702)) (node (lf 4094107697) (lf 1135024762163740726) (lf 4094107697) (lf 4094107697)) (node (lf 843875) (lf 792721504877281294) (lf 843875) (lf 843875)) (lf 3457327)) (node (node (lf 12550791339) (lf 1035923578652311582) (lf 12550791339) (lf 12550791339)) (node (lf 1679563) (lf 1080976068271833164) (lf 1679563) (lf 1679563)) (node (lf 1958091) (lf 8117459186528457113620) (lf 1958091) (lf 1958091)) (lf 3440993)))) (node (node (node (node (lf 1335431) (lf 3408241) (lf 1335431) (lf 1335431)) (node (lf 846773498378748044) (lf 126450682740766) (lf 846773498378748044) (lf 846773498378748044)) (node (lf 121510062301381) (lf 9372026965513663807564) (lf 121510062301381) (lf 121510062301381)) (node (lf 16980484301) (lf 1044923084547358742) (lf 16980484301) (lf 16980484301))) (node (node (lf 43433863667727) (lf 927837189676056622) (lf 43433863667727) (lf 43433863667727)) (node (lf 33538930286613) (lf 7600896323561772761134) (lf 33538930286613) (lf 33538930286613)) (node (lf 8855446076609772716176) (lf 9372081028500401651824) (lf 8855446076609772716176) (lf 8855446076609772716176)) (node (lf 1859763) (lf 972881983854805054) (lf 1859763) (lf 1859763))) (node (node (lf 1253401) (lf 1035930177802911802) (lf 1253401) (lf 1253401)) (node (lf 8389107771) (lf 1080962874132299828) (lf 8389107771) (lf 8389107771)) (node (lf 6510321749) (lf 7674512144379207122956) (lf 6510321749) (lf 6510321749)) (node (lf 17114783935) (lf 8117423177522647384120) (lf 17114783935) (lf 17114783935))) (node (node (lf 125906229436579) (lf 1144031962022789206) (lf 125906229436579) (lf 125906229436579)) (node (lf 918844288368394372) (lf 8412634134196832010298) (lf 918844288368394372) (lf 918844288368394372)) (node (lf 108203214782563847118798918) (lf 104463134605326) (lf 108203214782563847118798918) (lf 108203214782563847118798918)) (lf 3350935))) (node (node (node (lf 1351813) (lf 3375485) (lf 1351813) (lf 1351813)) (node (lf 97318524510375) (lf 963882476215304222) (lf 97318524510375) (lf 97318524510375)) (node (lf 43435743043599) (lf 9371954909019137376334) (lf 43435743043599) (lf 43435743043599)) (node (lf 16175194319) (lf 114359276273686) (lf 16175194319) (lf 16175194319))) (node (node (lf 9731956877) (lf 837768495663366196) (lf 9731956877) (lf 9731956877)) (node (lf 134702591025301) (lf 7896134300734210031662) (lf 134702591025301) (lf 134702591025301)) (node (lf 102762974726248130400632852) (lf 1022421579084578838) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 2023543) (lf 14765260892) (lf 2023543) (lf 2023543))) (node (node (lf 14564139161) (lf 1035940073407561804) (lf 14564139161) (lf 14564139161)) (node (lf 4228341791) (lf 1026922976333217846) (lf 4228341791) (lf 4228341791)) (node (lf 15101255887) (lf 90169349013516) (lf 15101255887) (lf 15101255887)) (node (lf 3162383) (lf 107764890763326) (lf 3162383) (lf 3162383))) (node (node (lf 1384489) (lf 1135032459349426276) (lf 1384489) (lf 1384489)) (node (lf 8486466157489704943750) (lf 1144016568389894202) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 62129454243913) (lf 828750302298963988) (lf 62129454243913) (lf 62129454243913)) (lf 3539277))) (node (node (node (lf 1384583) (lf 138547525812229) (lf 1384583) (lf 1384583)) (node (lf 8781505959783715651726) (lf 131948912214046) (lf 8781505959783715651726) (lf 8781505959783715651726)) (node (lf 16040714439) (lf 1080990361923141716) (lf 16040714439) (lf 16040714439)) (node (lf 132507192074449) (lf 8117423161029972967450) (lf 132507192074449) (lf 132507192074449))) (node (node (lf 10403094675) (lf 1135006071070359604) (lf 10403094675) (lf 10403094675)) (node (lf 93696104730989123407855638) (lf 8412724199592309817390) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 16577667287) (lf 15235055652) (lf 16577667287) (lf 16577667287)) (node (lf 16443580633) (lf 96768163708966) (lf 16443580633) (lf 16443580633))) (node (node (lf 6241624085) (lf 1080977169192976462) (lf 6241624085) (lf 6241624085)) (node (lf 69823216672799) (lf 1026933971449659446) (lf 69823216672799) (lf 69823216672799)) (node (lf 15101305049) (lf 7010429358823966933006) (lf 15101305049) (lf 15101305049)) (node (lf 3408159) (lf 118760544075846) (lf 3408159) (lf 3408159))) (node (node (lf 12416524453) (lf 1144052852273938437) (lf 12416524453) (lf 12416524453)) (node (lf 14564270277) (lf 9372026955618059157562) (lf 14564270277) (lf 14564270277)) (node (lf 893003) (lf 96766955749396) (lf 893003) (lf 893003)) (lf 3424599))) (node (node (node (lf 10403029131) (lf 126450682544133) (lf 10403029131) (lf 10403029131)) (node (lf 1080961229026295952) (lf 1135039055815114782) (lf 1080961229026295952) (lf 1080961229026295952)) (node (lf 132505178595533) (lf 9371972933313251541088) (lf 132505178595533) (lf 132505178595533)) (node (lf 958515) (lf 11141382182) (lf 958515) (lf 958515))) (node (node (lf 83572884127876) (lf 126452763508790) (lf 83572884127876) (lf 83572884127876)) (node (lf 105016045559979) (lf 8486340042399976734772) (lf 105016045559979) (lf 105016045559979)) (node (lf 14564384921) (lf 1022425979681292348) (lf 14564384921) (lf 14564384921)) (node (lf 14020088513050675216444) (lf 118758396592166) (lf 14020088513050675216444) (lf 14020088513050675216444))) (node (node (lf 123156108083344) (lf 126452897726548) (lf 123156108083344) (lf 123156108083344)) (node (lf 175926021685296) (lf 1080987063388209206) (lf 175926021685296) (lf 175926021685296)) (node (lf 1859747) (lf 936836692953399310) (lf 1859747) (lf 1859747)) (lf 3375413)) (node (node (lf 11879669925) (lf 98959670804510) (lf 11879669925) (lf 11879669925)) (node (lf 1663115) (lf 8412679180088710447180) (lf 1663115) (lf 1663115)) (node (lf 1663147) (lf 118757188632596) (lf 1663147) (lf 1663147)) (lf 3539297)))) (node (node (node (node (lf 1597579) (lf 3506545) (lf 1597579) (lf 1597579)) (node (lf 1062952877562298508) (lf 918836583665713182) (lf 1062952877562298508) (lf 1062952877562298508)) (node (lf 130306155323533) (lf 1035941170838667342) (lf 130306155323533) (lf 130306155323533)) (node (lf 7584211047) (lf 91269531746326) (lf 7584211047) (lf 7584211047))) (node (node (lf 783705509597364358) (lf 1008901983103090734) (lf 783705509597364358) (lf 783705509597364358)) (node (lf 93091568025198314593337364) (lf 8412553062806469427246) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 14430134419) (lf 124805308334094) (lf 14430134419) (lf 14430134419)) (node (lf 8389566565) (lf 936856485370658884) (lf 8389566565) (lf 8389566565))) (node (node (lf 3825410069) (lf 1135009369605242938) (lf 3825410069) (lf 3825410069)) (node (lf 499765) (lf 8855446060660679245876) (lf 499765) (lf 499765)) (node (lf 68725718556749) (lf 720660612170072076) (lf 68725718556749) (lf 68725718556749)) (node (lf 3416479) (lf 107764488110136) (lf 3416479) (lf 3416479))) (node (node (lf 56628003282983) (lf 1035951066443415557) (lf 56628003282983) (lf 56628003282983)) (node (lf 1026932878649892996) (lf 9371864826031473524794) (lf 1026932878649892996) (lf 1026932878649892996)) (node (lf 131407277777063) (lf 108861181181966) (lf 131407277777063) (lf 131407277777063)) (lf 3473729))) (node (node (node (lf 188423) (lf 3473789) (lf 188423) (lf 188423)) (node (lf 97318524477583) (lf 1144026463994478622) (lf 97318524477583) (lf 97318524477583)) (node (lf 12322920480632667160590) (lf 9372026966613175435342) (lf 12322920480632667160590) (lf 12322920480632667160590)) (node (lf 16040911023) (lf 855771900465889306) (lf 16040911023) (lf 16040911023))) (node (node (lf 10805715085) (lf 927840488345157684) (lf 10805715085) (lf 10805715085)) (node (lf 9002857885867424759972) (lf 8855364992568851546158) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 1761367) (lf 124805711134758) (lf 1761367) (lf 1761367)) (node (lf 7986798679) (lf 7674593222366639472676) (lf 7986798679) (lf 7986798679))) (node (node (lf 3959676955) (lf 1135019264605519877) (lf 3959676955) (lf 3959676955)) (node (lf 8523341879) (lf 1144016568389681206) (lf 8523341879) (lf 8523341879)) (node (lf 2089175) (lf 7231952416195958210572) (lf 2089175) (lf 2089175)) (node (lf 3277077) (lf 118760007204926) (lf 3277077) (lf 3277077))) (node (node (lf 7046766631) (lf 1135033558256893957) (lf 7046766631) (lf 7046766631)) (node (lf 5973286983) (lf 8412724206189379584058) (lf 5973286983) (lf 5973286983)) (node (lf 16175145191) (lf 891800697082265620) (lf 16175145191) (lf 16175145191)) (lf 3490127))) (node (node (node (lf 1384581) (lf 98964972404766) (lf 1384581) (lf 1384581)) (node (lf 3288719401) (lf 1080981565829988382) (lf 3288719401) (lf 3288719401)) (node (lf 8781587041621250719886) (lf 1144046255204073556) (lf 8781587041621250719886) (lf 8781587041621250719886)) (node (lf 132507057856689) (lf 8117459189826991996954) (lf 132507057856689) (lf 132507057856689))) (node (node (lf 12013723795) (lf 102263641554998) (lf 12013723795) (lf 12013723795)) (node (lf 3825655861) (lf 9371954891426951331886) (lf 3825655861) (lf 3825655861)) (node (lf 118211661586583) (lf 1022421580158320678) (lf 118211661586583) (lf 118211661586583)) (node (lf 135256306680024) (lf 8117396146029278461990) (lf 135256306680024) (lf 135256306680024))) (node (node (lf 1279072875734843412) (lf 1144027563976278094) (lf 1279072875734843412) (lf 1279072875734843412)) (node (lf 139650796044462) (lf 123151745450038) (lf 139650796044462) (lf 139650796044462)) (node (lf 15101272225) (lf 720658413281001486) (lf 15101272225) (lf 15101272225)) (node (lf 3522847) (lf 120960238452816) (lf 3522847) (lf 3522847))) (node (node (lf 15637881001) (lf 95661135872030) (lf 15637881001) (lf 15637881001)) (node (lf 15638143177) (lf 8412643151291691417676) (lf 15638143177) (lf 15638143177)) (node (lf 811051) (lf 103364025614356) (lf 811051) (lf 811051)) (lf 3178841))) (node (node (node (lf 11476787339) (lf 138546786844677) (lf 11476787339) (lf 11476787339)) (node (lf 3959873587) (lf 7600869301964008489006) (lf 3959873587) (lf 3959873587)) (node (lf 123709085556937) (lf 9298240000213807661152) (lf 123709085556937) (lf 123709085556937)) (node (lf 811091) (lf 11812470832) (lf 811091) (lf 811091))) (node (node (lf 1237015) (lf 138547391594550) (lf 1237015) (lf 1237015)) (node (lf 103916399583387) (lf 7600977391653600460852) (lf 103916399583387) (lf 103916399583387)) (node (lf 1810643) (lf 15235268670) (lf 1810643) (lf 1810643)) (node (lf 139104127525053) (lf 103365904662576) (lf 139104127525053) (lf 139104127525053))) (node (node (lf 123156108083344) (lf 138546787287045) (lf 123156108083344) (lf 123156108083344)) (node (lf 13356277955) (lf 1080989262411497526) (lf 13356277955) (lf 13356277955)) (node (lf 107598678076773038304280612) (lf 90169483231246) (lf 107598678076773038304280612) (lf 107598678076773038304280612)) (lf 3424567)) (node (node (lf 11476967565) (lf 963869282075574302) (lf 11476967565) (lf 11476967565)) (node (lf 51132727140365) (lf 9371909871923351961676) (lf 51132727140365) (lf 51132727140365)) (node (lf 8389533805) (lf 720660612841160726) (lf 8389533805) (lf 8389533805)) (lf 3457381))))))
set_option maxRecDepth 524288 in
private def p30711 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x42e685d90b90dc5434e3ef874390661d0a868c4fb00dd42e609990b8904b20ec4128684906b10d4262894c8e7b20d439e50cf8e661ca2866c0cf0211432e095810ca19313ec863c48b00dd43161998b8c8eff20c43bf50c38d4e209e41888270d091f8e41787e28e6f20cc39b50c186720cfc59e50bf8d72189c27383a10e2a408c2cb50bda1221e42801c6bf0992400c2cb4733906a1cca85dc13521730314037499b9336267403750b7809e06443b1c7630e511cb6278804f0e5a1f9285ac2b1065d42c6858872aa1671f8c858c82f0f8d26ee4dc89bb00dd42be05e806ea15b3dcc1b950ab826e01ba854c26f214f18e412b50a589360e1c1d744a3a0f2143c2fc84a3094207ac0f38026a147031c0be806b092942861918e8aa05f190c817509f8d9618ec38d42db8d860b6a833d0670e35427641887d6a1371fd43df5099826e076c84bc0c900dd42563d18794a1271e04848c81d100d3ffe377834b1ffd423e1d685a88f1721143c5908d8dda1c3c33e82eea117124c41b50898dde0ccc7ff5087874e340a842d0210bf1420e0bc8cd2a10320ec3f65051a0a220e283fc7eb0aa11ee642387b8a00b15bc802507d868a417a83dc6b90c4e1c3283cc5f30d2a143a83bc25d06ed0b6e08282daa0eb0e9c2cb507382f23ada838c1791d1d41be2da864ea0db18bc82b4f6d87b201ba1f8c17b061a3db414583f0a0d71cb4027417b8bee07cc0fa817a8f131fa43c450698c1a1992833c693060d2046310870c8bc720442f150658c1e418e1f9903ca0c3041404b8170a0bf1bac35d87108e3f1c7c41c505d88ca1942392c69f0e4a20dc37a505b83de17e281dd03b0fad41663cc8376a0af1bb4389505583ea050c186505380ce01ac0bb50518e3e1fb42a8504f8c5a1c4a826c377209720e441d879aa09318dc7ef47f38d7a1c42390c7210fe5411e06e8114a08b1884821c6bd0e19410627584caa07f18bc37686bd06aa1c3a81ec6370bf140ee418884aa0731bb437990378ee640d637686b90c4e1c3a819c56f0b3540c61f590148dfb181c35086fca05f0d6c38d502d83a607342c5502b8ae615dc0d7480d8e4a20342f143f1851a0fdc1f85029810a05041f8c3f5004d0fb61f883ed004d409e1958619043140962da8598a047402442550218aea15dc013501f8d761c3280ec83f0f6720743d947078a5a185c383501b8c9e406641c883b102d405e7b88814a02b186c7ef50138c424046376870ea01f15c435886110b1540362b886151fbd1dce7fc88448e471c8c3b9500b8eda40264188804a00f078c118480f901e178a802c3a70b35400e403881d0fb1400606082769fff09fc1774ffd89321322386c6ed0e193fee0f1826304613fe642388368edf20743b74ff78ede2074426410f814e029400d8063021d3fd602481ad0c7e3ee2396c8130e59167e1bf83b0848301242cf8241035d0b1e01b81cd0306066a15ec2bd0d1a0b1a7f9c0c502fd3fc606d80d90d353fbe14283069fdb00d435780fc9d5b15843354ea79fda3a9c1de8eac9fdb0efc1e48ea49fd700d4097806e9f9f168c1e98fce9fd315cc2d285f89fcf1abc1604fe580960e141f583ae88a311441c283ae9fc33f847f183b50766111c1bf84249fc70f341e784249fc311447b44fdf83d217e27e5c1e51f953f3e0248fce9fbb01240e8806e81eb035c07a4fdb86ba190c1b04fd9828a0c147ebc50d0bf13f560478fd383ca186c7e8c3ef0bf13f3e0d8802507653f3609981749f9718fc12a4fc980960f4c0374eb99d72192c7584fc78ae61b2c34d4fc58d5e0b127e1c2af05d53f060478fbf8c3608627dec0bf02e91d8e41a87629f7307347dc4fbb826605f27dcc049030606c27dbc47f00dd1d5e3c6883b0ead3ed61a68fb3812e05ba7d8c1e9043e086418680770182023a7d7c6110d621c0a7d6c6ed0d7a0d5c38a4fab87ba01ba7d4c6a10dda1aec24c8fa78ba61bec7d2c8370e4a1e2c41182ef0bbe1a122e9c5d30bb21a141778fa3904e20c43c74fa181aa03ea7cfc06309f92c9e1fa83b08927211c3c5448d891a019c2494a73964e29ca7cec51b1f37118c2a84f9985be0dd27cbc28505893e56275854a9f2715c42c44f9187de143a7c7c61707de1c247c6c68b0a1d3e2e42883770f431c8c3d04f8387ae1b7a649c6190e112f3e7b887ea964f324c5938bcf19223dde35586190e05319e082816c98731be42ec82ee979f1bb47bb8bcf106e1c944228c38979f1bb428e83230dee1a8462b4b2799263ddc64986ed18ce2f3c7c187250f3220dc7c58c910a3a0c4437b86a3064e2c9a7c5c31106522c9c1ba82df17093e0e4228f831925319e1888c671f1232427bfc6ed1efe1c9441b8f790f1a1c7c42487110e2619c42e886f49ef30bc433b8f789f131bb409f851d1efe1c9441b86f70ce219dc38882f11f0f21247c2c83b0f193dfe376878b108a0bc433e871098cf1bb47bf878d0e3e319a7c1c6ed18713e0613e82ee9eff04fc18882f104fa0cb45934f7d8a263dee231854a9ef30bcc2ec86f49eef0d5c5c247c38e6e20cc3e1480f9076203a7bac37f079a1ab41cd4f738f323dc642388449edf1c844274f6d8a1e1a641864c678dda212461cc7110e261aec3168c670a7a30e27b5c513096505ee28784a10946009a0bcc17900c605ea7b4c385076d3d9e1f283a70871) (ReplayFast.packedGroup 6 0x13e486850818d261a34720c6df0dc204dc1754de39b82355421a8dbe9bc3349c6dd81551d31355e6ab8de3086a3782706ce931ae610d474a4d759aea38340b28e409cb7391c70a81651af1351e6f48e5b028e351a815c63708ee19aa773c63708fa19aa75ec56f0c561b0475e4ee18a4623aa66ac6030d3e078c1a78cd49073420441c4ebd8346166266ac62f0f171bac3c54ca9920e147c48649c78d3e180c37ac6eb0de9264e2b98992934f1b1470240518eda01423ebc33f067223723c2c6eb0c061a7c37a883910761e6c1ba47258d8a40ba387c345206d166e7658ddf05323c4a028c59b0072437438780510d1e15cc1ae8e05138e436c67f40518e1e1a3c2fa85730b3600e486e803500661c943eb90f31c0a3b843c2805111123b9c17c895b994a3264422c14719751e1601980370622087a028c05100be40ac2b990f50f0a339c0d1832711991e162b98cdd1dce068c46647258e1e15cc2cd803921ba43bc344868f00ba0a4402f82eb0dc600e486e85730f0a3814422832121d21c92422c05d00b6157c0be4725806a00dc6548cd5053233b2387c59b007243744ad89a7217a1c2c028800f00be436c0d6835f13263bb438788a1111e2294301869f062e40da387c70f062e245c0d188dc8e1f18bc3758ebd0d7a068c38789b1108a180c39250bd934e00e486e8051001e017c0d689930faf1f5c19f834311191f5e028805f001e06b43eb88a1114a2224301869f1dce0c4481b47d78fae2334403c3271dcd1f5e3178035006e1ae481a8845109a211c40e8799100e1f5c35782851dce0b0c18882dd06e91f5e46388b503461f5a773c035006e1abc7cb4ebd91e61a7c87349a7934e014402f800f035a264c01c90dd21da271e028805f001e06b401b8039120622c44dc89c706be248c19d856d0c561b040d18ee71d7a0c5c0f1857b211242f42cc49a780ba016c87889a721e543c687986c51c0a00d401b90f111121abc14290e9058943c6028805f001e06b44c98035006e43d487888cd034639da87ac035006e43c445a50f3806a00dc46d90f18d5e0a1419382c492b7166c01c90dd00a2003c02f81ad1326256c877c6a3064243bc19086a30dd60d0c31790e70d7a0b7c3878f739ee60dd2877c8a1111a2294301833f206d439e47988f70c0640da4adc05100be003c0d689930072437402e805b12b61e144d3c53502f91e1602e829100be0bac028800f035a240c45889b9138e0cec13d82df0ada18ac36081a3134e0b542d987850b321e8c405495b80a2017c00781ad1326017414882eb21ce43b4481835f1162271c19d895aa1db1b141ae8e04a1d7078c84446f78dd61bda7c0c1e31f01439e028805f001e06b44c9805d05220bac019803703d2087c87386c51c0a43a617c80350066438a873c05100be003c0d689031162271c16f81a31ce1264e2df86c7132543960fc85f8a1c7371c69881471c91438631b847b0cd53fe62df86330ccd1e2e37a8ff90f151ef640e87bca1b70d0c19c888ea1b334940a38e3ca19f210c3d08372a06f1bac81b86f49dc3017402d81749db30a3c34d4e17850a0c4413c891f0dde078c1a382ee92b7068c16f8ed8900b424c7d1459b8eda166a3c6c6c506c10dc64ad83708edb00cc01b826f03ca086a2cdc59b0b7e2704457862b0b6600e486e89b70ada385c47f86c1034616644018805100e20ec418881d0f1a1db43c08fa311ae3b844578033006e097411881e103c6087c193891e9f4709ec16f82d49e4b17c43354f1f8ede1e42777cfa30d09385e1a18e170d8a2762770c033006e086c11081e103d20c4448f908911fd166e2cd803719ae166c01c90dd136e34042bd8d0c9db7433c0274ec98c6e11ec3324e1786620d0c4ec8e058c6a1c6a389c033006e199c2f8821a8b3723fc2cd803921ba1c4c4db49a7806e00e475d8ee10af63b6a4c9c6330b551c4e35788d700ba00dc01c805f05be0bac7928ec90af63c7a2cdc03921ba26dc02e805b001a01442cd89d90d8a18d436f86650aba22040be88ff021a1c4c082853f1325256e24987988e2700dc01c8e171c1a15ec702459b8b36256c31b866508c211ec23b89a712821c4c35b86c70d9227044c986270e1a211442387eb13023b062898f948faf15b401b80391d8216642bd8eee8e27166c4ad86370cca11ec36f853d00ba018427e459b8e26269c31686ed007243744db856d21b218cc31c89c1115e1ae41a18715109a212c40e8831100e1f5c2cd86df09e6436c872459ba1c623fc0d1859aa1b31c4c4d3862d0dda1994230848312820f9487084390f761efc41887f50fae213c87286df0d6e436438a50e589d213cc4c989810d763ff2870c3a121c61b7c2d484f321c1438e36386c921c3270486dc3a713251c4e218854721b618e43898664a1b718b421886ed115e23fc35e83550e2a21144238799115e0d542a387130cca19bc2f890da8e27016c0308713091d43762b890dca1bf201441887ba8e27269c23b895b08c20fbc38950dd8d5a171c2c450db806600dc12e821f06220dda86cc33f11fd1c4e31686ed006600e421690d920f61c4c38689c106861adc2b985bf0c6616ac4578667046e17e286cc51120ff2114423907e8fff20743ff50b18c4e165a395c82f0e56013a23ac4752162013a3b1c04f0ec6063a86bc7fd106220f286ac23d035d)) (q (ReplayFast.packedGroup 6 0x14fc5b68b850a822d641da83a702f23aaa894c1db05d507b612b825903da06c2893c12f01f144960f78306a24301f405350c98c0a432288ac199057d3df688a85331ef9447e71784c51e7d3df65c291151efa13ec03486e70b9e1ab437186c51716189c2d990cd16da1afc2b78a1916b2211c804884b068a404288ad11516da2ddc5c2911f171641ec427872122422e24355900322061c045a5861116fe2d8c1cf851322470e3c7a75121970a2d8c86ad07b109e1c8486a511f8a8244545b68b771efa2e145ac83b5074e2d8c2758eab026a3d5a7b5c38f09d612643528f6aa22b43347be51098d623e4a866c6c900d213dc37390cd0dc5441e288852722121bca7becf7d170a14c429a853316da2e2c5ac907b074e441c88a511d8a521c0288dc6170e01446603e80a0a22b1afc426884b212242743fe84c9214316cc27486e69efb44545b68f7d16ee2e1488c8b890d5615048818b8b169641ec427872120061c042fd861121422dfa88cc54117162e1483d884f0e42445e5b68b7716c6435627590d4a22b14f47be50a196da2ddc5b184fd09d6126428986e70b660e3c352857d09661f444004f7d96ee2e145ac90a11716151483d8849109e1c7c3908f7ca2271464888c6070de53df63648b6322222e2435586e3220613a47be8b4aa2231a8428a86f30c062dfc35686e3221f13a42a751038c2e14ac38050a18a7e2e145ac8b6d074e0ed431486c51d56440c0be85b300ca4282417c463105d443605e80a4a217031c0bb50ff8e42152a7cac5151f2943ce35586e0a1e307742e750d58a2a153a866c6ad0b9d43261c7857ca17f180c37d50b18f76427426450a1a21a173a830c0bb0149024e04990609def3bdc2ca8f56a0eb0dfc1d9506180121c9a801c51116c63fde275854e9fc31bb485f4475808611d27eac33d20c13e9e3758fa698731bac61c4d1b808a346a7e1c26d21fd3f062b890f09f1315bc8014f81891243227bcc0331fa917560198fc08ba717542e94f6f8dd63de27b3c3531fed16262b88588908f1afc83a483b8a3a4282419c04b1fc120c618e8f88905f18a47b3482d8dda442a415c40f1edd1efe2b787be903b1bb4879481b8dde3e02409c03f21991ff62b790b08ff7012486a410f808e043a3f9c6ed0fe51fd60eb8fc285e71bbc179457d8ada15f22cbc56f0b2d06460178190831f00bc0c7439180620e42044c02b0111042e01f810a821300fc0844107807e041a078c02d01e1026601e8098813b00f404e409b807a026a0d3c041034d069602081a4872700c41c94193805e064a1d5c04307550ea602183a88e231bb438845998ade16623a7c83b0e9d1f2e41d87ca8fa720ec3fd4731908e1cc23d5c8470fa51e9e40987a68ed7204c3b5473b90261cea3d2c8130f551e8e41787a48ed320bc3b44747905e1d1a3afc7a30ebd1d563d187548fb71fd43ed47d18fea1f423dac7f50f691d763fa875c8ea71fd43a945e3903a178a3f4c81d10351de641887788f9b20c43e647a990621ff23cbc7970f511f9e3cb87e68f5b1e5c3d647758fd21dd23b2c7e90ec9002641980088ecf20cc3b34685905a1a12414c82b0d09208e41486848e63208c342404f8e62013a397c72f009d1ca6394804e8e4f1c9c02747958f2a1e8c4289010a04b187c2b79024a09f1bb482742ef8dde0bba178c6ef05e11bce37586f28df71bac37d46f98dd61be22bfc56d0afd16062b68580964f012c59350fb808a43ea874c60f21d143462ba90d0a197011c865502b8c1a40aa852c04b214942a60f290a88483073c1204ff5839a3fd2816c5712059167e025859ea04f07a48135047808e411a80fc62d203d114602584509f9f074c7e740f5806a03d20d6c049035906be02481ae836301240d841b5809206d21d9c04b07650ede02583b68763012c1d843af80960eba1dac04b07693da60258f68836701240d94f8f8a563e3a047c033011d062e2bb818a871315d41c440fb806a03ea07bc03501ed028e02280a2814f011405345b18ae616c27d0c0351f4104460238110822b011c08a4113808e044a052c0450149027e022809e8143011405040f9806a03e2086c047021903f601a80fc8b1715c42c5458f8ae2163a2d7c5730b5d16b62b985ac8b5715cc2d545a98ae616a20cdc03703350e6601c8398872f00e41cb439d80720e721cdc03907350e7e01c839e8b1b15c42c645918ae21642222c0450889437630490dc8edb183c3b64f7580723dd2886c56f0d5a1b8c27491072005442e1ac90f2a213181c5a5471d87e6117a004c71d001111d605a8474a20f12645b151058a6a13f2881c6e70abe13f223ac3bd08e94406569810513e1346e04f807f010302042fc449f9a3636b40a38dfe893b17d40fa81f30d36127424f80269edf110c2ac848e8f7f189c2cc47158dda18b421d87151ede1efa222c0bd088a43ea87fc1e5017a030c12a8fb904352c9e2208b26a1fb1a2434786dea1f7020405050f9808a012412a50f78d5a15c42c586e103ae39027fbc62f012e3eb47fb8234a1eb1ab42e386dea11f1b2431b85730b7e423a879c62b0d721c52878c5770bea066c10d4c878ada15bc64350ef87ca118c21d50e984ea3b9a634c6b90d7631a2374cd9704523bb22c4c6ad1f061622373c6e70d0e1ba2873d0bd0ad5436e09a817ea1a30f441eb8388a17b) (ReplayFast.packedGroup 6 0x1aa459251e9a3ca1ee2592cb25162d479e0c6857e875b18f436783ad0b512c963528b24a3cb0d5c3f951e386b21c428f0c35920d9477e18d881aa3bb1a8437b51db8d661c0a8ecc6ab0dc5475e0f2821ca3ab079412b51d383ca17e28e8c38f0b01473e0cc82c4a39b17ec30386031276302c0cc8fb0a20305bc0b681052202025c61551cb960e118c58751c986423e628e3c2fd0d3547161918e8ea387068c16d51c18d42181c8df51158d6a44528dfc6f30ee61c423e5c7cb1091127624e830ca37b1b3c34d51bb8d5a28623eac4b70f961f528dcc6c70b6146de35186a1162d435635190d4957f3eb48da862f157d46b613d86a3235946d63168faca36704141d384cea36306642c551afa0463af2849d09305a946b62b786c1104d46ae1a48bd6a35317ec2fc51a78b6616aa8d0c25d2341469619291a38d461bda8d0c0970c6208ca398c731106d467e13f82daa33b068c77650ef812e18c4877519b820a1b0c820c499208146662fb821ca32f09fc17851958256044a8c9c1d10365419e32181ef20cd42160a18141060a42128c8c06702f9463e0318496a31b04fc178518b850a0b02108c2110bf14626093810ca30f1cf439451858332460e30a8590a303184c1cd517f86521c228bec32322f71a8429186f6a2f319142fc5177893212ca8bac6bb09d645ce3889171979e153a8b7c2f906c120c61a88830a2cf07a41835161850a1a6a88bc6a109d6457c37b50f783de0d9281dc8490e3e1bca5c5c6030d3e1bca03fc07f014d2e160f48fee96db065410c4a198d8e2862547c8410ea605823f6c6a10d7613ac3f647cf868a413a3dcc7b90a661f3c5478b770f721f3c34e86ad16c62dfc28a86030de62104390853d1fee2db23e7c7b90a662e143dc863d0a7a15043e78b8a8fdb1fb42a74b4ba076132a3e7cb6316ee2db427586bb0d8e445c5c491031696144c3e78b7f0c223ebc2de858b21e60abc87b511796da1aec5b18b770d42145488b87ed8fda1fac38f8f710de61744386508182f23a723e7c38f0c0a1a9424c84b30f9e1f243ff87ab0afa1324577c5b3074216a250cc5bd20591ee65ac908117161ee450c8a8f8d562e2250cca19151e2ddc2988aee96770c9437a4aef94322a3c5bb8b6d203e212438f8b630d3a1a2c35786ad16fe180c379851f22ce2d2a547cb630c5a145434e868d0d5e1ab45778b7f0c061bcc41b88411ee21d4c82b833106a20d6459d8a8f03de0c1c1878311027644de077815ea05b16a42d785e50c7e40b48b081ac8f731ee489b913b171144de5ac908117161ee42988b6d203e212438f8b85226e16f45bf913f8c061a7c19186f4a26f2d648408b8b0f7214c45b6901f10a21e845c286c7143244dc37047b9970a1b1c5ac9081171618b42b98a1916ee151424d869b227e2dfc8b78b8922062d2c3dc8b62a2df2dfc50c86030d3e0d14191904f22db1dcc37a513f8d8e16f436f84d50b5216bc2f2863f205a44fa3dcc60508c60f9428986a5071e100c3d887af0f521ee42be90ef087216cc04b83a1151e18fc2d4516b81de0c9425d86fb22d31f44420516795de2d8c1f785270a1e04ec29180ef064a1bec420875302bd45860c1858aa10314fc5b6853516ee420434e86ab0d5a2d8c5c48b7f09d614543019160a2cb0dfc1d750ff8a32444c23190ff1081420629a853f2101458e37a915da1160bc2840cb8521022dfc5ac8b6d16ee45745c4869f0c062d8c275851522c31bcc8afc8410e42153a8aed1031696118c1f28b6322b7181427586a50932144c1c784b308061ecc3e745c38d96170c8ad50818d9616f4840915ba2b21b7a296c52d2235456631d86cb07a20f7c2d450818c761b2c2de86e10b5216ac0e883af070e0dfc7e3858f054e42028abc2f506c145567588eab086a35ea8a9c1d3035944fe0c481aca20f3fc415480f8a1ab0c9437d500387221e5c0274b85970a435489f4f7d8c221ac43804b85a2a62ddc5c2910716da43545c48f7d00d6019c355854122062e2c5a5907b109e1c84801817d0a363ada8a9d10716da43545c48f7d170a2d642a283a716b22ddc35586c522062d2c24684631eaa0f441e986dea20f14c429e90d517123df45ac8b770d921aac27a8b630dbe0f742e483d916fe440c5a58463071e3d2a86ad0d50a662e148a98b6d21aa2d641d38b63170a14d45c5907b10921c7c35091070a461bcc7ac85fb0c0e20cc5a551538a62435686a8b62a2a31464303914d86461be28a5ceb51d56131470c50d5a2962e145bb914d16da150486a8b8aa2972e145bb914d16da1afc7be8b590a8a0e9c362914b16c613ac28a86a109321324379914f8e3e1f528a6cf7d170a1b245b186a12296145437988371ee214fc83d8b8aa29717ec3018b7f0b1317242c45149904a2122884c6112211451e03e809ea28b1aac87983df0dc5450e06e91418252043289ac023076144ae23084389efb44ac7be8b850a6a2e2c83d88510f4244d489fcb89227b1aac89dc52922731864380513597160b7489a8a18a263077c2e7512b9efa0b745c28a1916ee44ac5c5907b109e214439087a122622db489b8b890d56400c3828311068a0dd289bc2dd226b0d14899c32306e944c65c2907b10a21e84427872116ee0b7429e8b59068a0dd4188832317121aac38291030a223e6c5a5512f850a44b60f4830ca257))) (q (q (ReplayFast.packedGroup 6 0x19c419c901110923e147b7813f13cd2a0637c86f3063a1a8454c489d8bfe227418886f90dea148c3518327150149de1a28f8b202122762ff914d0a22148c19186f50d3a1a8c5408ac7113a226c1f8814103320a1493b416d8eba05b293bcf97057e04bc07b514d8bfe453293ac1990c2a0862939c7d3102d442e09a910aa4e33dc4808526f8a3a4992936c5b50af949ae351831b0de949a680b870ca4cf0fbc2125265862e1be2931c49b0d3546c630a91b0a4c3145492fc6a10de529ce5398c78a4bb1734028806ea4b71b5c368869aa4b3044492bc0e101be1a6a92ac075016e023c905809f24a70fac322923ca37312bc06780f0885f17942f78428884f46e42e74423885e17a42134415884610542fc5251850e0baa927c28b03e60c32926c12d01ed492e30a858a8833160c20c83988eeb197432b85f88ecf1ccc04445b9856603e22dbc6b50b2109a6397877504d1069e1a1833506762cfa0c8c041005e06042db81a70ece1d8439385b9032149261ee83db00da01ac17586af0dbd491e20e8496a48b030c24a51fd80d247f2003c107000e0692921c27703b60774373524187a60ed291fc5e50bde10aa91ec61b23a542de249879906e916de01785b70b6a42da91dc0dd219548e605f90daa03717fc80d52378192125491ac06d04ed48ce8e4904b246317fc3518b3aa45f1fa43cf522d8c321acc384441f8822107c2fc522b838600bc01f811b20d548a61f7842aa44f48741cd5225a122208a911c0e30d350aee0ec80211fe20aec910c5850335487e0e681aca43b1ab42c5521b81ae03da90cc5870735485e03b808ea42b0dfc7ea85bd073548361bf8396813b01c404e520b80ea02dc050508d9ee2124c84652078f361e647c28f712119481637791f92407178c3c8884d211947e633c868123d340448e6cf8705dd46de03c80c3011d406e80d86f2853b09ec16f829ca3531a8428a86f6a32303147dd4f6d80723db28bac587073d45ae35d87109ddf3bbc40d512fa1ae15f2896c67d05dd44060568e78a1ef01cc04d4d6f815e35ba83ac7650e5d417e351916aa0831ae481a90230ff93f561e690749f6b06040c74d738736109261fc34d03c63ed43ab82f2982f41fc82b4be1850a2afe18690f706112ac63b991a4827b04f42818729865607a439491fa943304c407e49cf83d20c2a3acc135232213f2394c68d061904f628187590a2204f42ac855b0a4e14cc2988abf0e52305461e92050c5a1d743da909b0fb60f946358c5d09321ee455889cf0c0a10e464583a1074e1ab450c8c9096371dcc37c47298a221ee41ab86bd0e520c4458d8be1109a212c424884f0f66427438f875d0dee19d43508c2117de181c5584be186ae417a58dcc4523822fea394c7b90e5207bc1868285051a045407d83231c1236e4082920695971a848df4abf8a22325c62f8c17187e31b48fc84990c0e1d743da87db15630f943dc86c3067a04144e7817102da133c2038e1101220e840a38113024a378a4e7c6c3067a04140b88435099d1ca63dc8abf109e1d74424871f06ae14448808729139e46dc37d85d90c0e2ac45f78be1160e03bc6b949cf8a220a148e690550df6029c3508d711596025c61047298f720c940a4912d050a0a3458d811501f604146d6413d8a061d6428881791faa41044e789cb18fe0d148f4920510a21d4c3908e490f4215442a7813d079244bc188837706ea02d416e81c702461ca439991a918d645d462e51a9862214442a784e90aa214f461e846318ba1b2437186af165203bc0448162a25f3a3c18f912f165141060bc84ff0a021d642889041240615141888cd30f720d5c8f28e9d10920d9417b871f0c8a46a437c52038622334c3dc835723ca3a7442482f50e3e1bdc34e86c90d35419e146830ca08305e48e24fd582f21d642888c97190247e419187530e4215442a78e8f20823f54636911718bd3f56274846119a613fc28085110a7a30fc2318c170d923f5434d504185ea1ee419e8e9c9fab1b2462f8c9706461abc59580ef0c36058c6e380871f4210a47ba84e69ecf1dcc37b4d73812e0d648da827b1ece212c42787790eba0a7c1668170896f13ac0778499096d318e09381128fbb02e405247d58c5e40423acd20d0a5214ac28185010a8214fc3ac47c182ca35ca3acc7b9067a05e428887dd0eb2190c1ad81ef20ce331437f85f88eb312343e08c63189a480c58f8759063e48523e0d20b020a1b0c3e08c210faa2c3a3eec6b306520a1438185eb06191f063618105067a1f745f78acb21de3f543af87c08fbb13ac82087dd213a1d7c3f781710a9a025c2318ab0a417482c75852158ef2484e354921185be09ec907c0ef053d483629a920ca3e30cf48f8520d8f720cf40bc85011d3a1c640bc8cd3202a14ba905cc2b2413118c5fd47d589d6126482086a901de1f52903cc4501de2c6a8f9c4eb23e64102902c84f23f247a68f48c96a3f3210428891f9064648142938c5f0dfa305a902c32302f2469474783271655480e6198fd515b5474630291d0a4030d8471f51ff867a1ee28fec06304ed44de62f9137165547c608286c323e1419e1ad9066a3f718641958702a3f30d148f751f78c0e1be28fac0dd022147ce2a787ab0fd547c616f827b05ad47be427884120ae1c442e886710de547b65d38463173547ae18b8f6e964b) (ReplayFast.packedGroup 6 0x18d4997539385ba1b1435686e10b6616f475e8c4aa157076c855538f825e4e3a26fc54909bd4e461e7844707694e3e98182b4a71b01d49058645013d4e2e36785ae8e5700fc08e872a849b07c41268080a71302f42279118a70f191422f517587b245d29c2c58703354e0e30786688f871f0c23953818186107490b537f80320e6a9bec2490bf13eae2f285f1043102160ee8faa8107021404185f88893167422483b0a683030c9a04287850e009a90fc183243d4dee22780bd091d4de631b83eb0c1a17e226fc3c309560fec26f8390a6ef08ec9bac0bb1a3545de28f9176a6e70f942015371a03219429b7c2630c9d4db6355852ca6d71a2c34886e284b304b40ba425184b217c412842338c4a08ca382c6ab0e091b6e30886daa6d3143c24d85448ebf2a043af88511f594d9e30d8424a6cb427c2e75363907e1ffc2c05359a6b205ba936c5fd24d94d864088bcf979e154a9afc0b922314d7607091f50a1d4d6e8f28a8126b31d744275357825a03dc90d80db0a1d4d5600f80230942051428753538a4a148c5f453519ee2407a9a7d06b0fca13ba911c55f1d1d03960729222a69b07fc2fc534b80d201940ba5349883e023a9a3c3d100dd4d1622c920aa68704cc17553418836023a99fc55b02f141d606190748443157c0bc4217842e17ac11044df89be13b299ec5a303614cee1ec839aa67310840475337817e023a2c2c6af0b094cd61bf83cd072d4cce0ef806ea66304d405c817ca65f171c3048666a65b01d405b808ea657221c442806ea653035c9855327801a005403753258016004c03742b59fe203da153c2b5054e1a6a865d25721954c8e07c8fed1fe14c86021837d20050ade153819a855303e415482b70d35449e158912680f301e403d85f8a63f161c1cc521987b2486298ec1650452026298dc16521ed4c6603883fd0111232630788c8a62f00cc05f806e90370c4c19a881aa15b1af419f82df215a4042916c32d2459116e3048ec888a7114c22d85f8847708ec12385f8a62b1314084531380c601ac24a860d091d4c462ad81768b0b1614163530f80ce01941cd80250335038626e80e102214c361da83b700ce007c051530b826203da984c459075d3e7e0338f9ea60f15141f9850e9f5703247d5423f847e06bc00e80a2a60b01cc04c5303856e0e4a980c219043e030404752ff80fa40823cbc6190d121e5c38152fd9ee21c4297dc0b700ea027a97cc0370066087a97ac5710aea4bd206ac12501aa03da97bc12d017e05fa83ac41d011d1d8e83a8192830306043b152f588420e72655c02d006232aa979c0bb048609da978c01300a6023a977c2b319e54bb603a80a2a56f0f4495b52eb8cc644c23cbc79722771a2489d52e9825a03f2973c2f102be1d4c3c952e58212434c27652e381ae03ea95cc3d525ad33ce2b88577257133c62498776993733cc67883fd19354b8600d808e8897112c1d84cc78af6331a96fc68f0d2a15cc2ba84e7088e0ec296ec5710aee07640cd52db83b2086a96ccd01095e341a464c2750cd51e5e196861911921e5a96bc5710aea0e6a464c05b1192334a3cbc619065a1e5a95bc5730aea13541d9479799a61e5c95b52d585ba0dca402c6c106763af40d18804a5a705fc66952d184e6077c33352cf859a32ba3cbc05b00ba05fa1c9c12f01f9013e027879707254b361a28a2298ab15c42b98c5518be16d462d52cb90923e1417852c98ae215cc02c80570b9d4b1e8d886e4a58b15c42ba92c387ae0e6a923c0c3248d4b060d18cdea56f1a3c34492b7257f436c37152bd8186123a95dc5cb0cc94ae60eb819aa56f23247dd52b5867e2cd2959c26f0ccd11d621a8474a557077c17551b18ae215cc4b8c06b00d2173a464c065018a02fc7e047a78192125236dc6b10e11169e35a91b0825700fc0958d6684af17942f582568b4b0a64272c0f91ab913861bf839a8257010c6cf84e10255137e3d387e48257137c0208d850086367c7e78dab0256369c2d2806b00da044401080d509ca06c22d2c12b1b4e010c6cf80411b0a3f3c6d5811509be010c6cf8023004203541d984e59aba010c6cf80411b0a169434386af1eea1ab49558d9b1afe12bc2bd89708257010c6cf80411b0a3f3c6d584df0256044406a86af1eea1b6c3568d5d1b3636441638d7f053215ec46444df9af6049c0208d850086367c65184df0b4e495c08644df808236140218d9f19464624011802101be06c426f806d0765137e26f84e50d354ac60e881b0a55f03540928110a55b168c2d386dea557066c16381d90b55454e2d891530b514aa6235846715514a9e30d821ea54b183424380bf0855451e05c9146a547198432d85f8a543031486d529f8d7a404294ec32123514a6e35591faa53318cc2df8664a52f0c844e352958c160ca48ed466fa2da1c32336c66f0bca19b2423c56f108d4a4e0b58d70a5231a6427f850b02f60c3a0c8c1c503214a3e3559102a51b04a4089528b907e1fa432652898a160fc2943c6170a561c22942c1791c314a0e1b28306904740442ee82ee9003178c41147b58f6a20027c1c39f07b23e0a940c3d9073d49fe30485c70b160acc373527d85ba13a43714f89874e3e2293dc6210c0211ac32652798b6609743274f6f87ea0e6244ed13f11392a061ab8c66913b17fc310889d1502148c54c831d0dea)) (q (ReplayFast.packedGroup 6 0x347a2aac7ef0aa944961ad9124a88f18ec2d451d38c321e5c8e953cd84c64f32a22c3d7073d505e19a94171041510e13186250ca1510601c80370b2150fe19e8378a7a307949e8543d867a0dd28bdc31722f550ee2ba933a8b6f120c3068527245103a60cc85b701d21ad2a1cc63906c93e9609f81608ba70c5c375833304fe1b0c2e98fa50de9507613f86a1283950de143869aa86b04fc41454338bbe1a04177541d89325072a18d42d1d3150be0a38d2ea85b0be4745542b88ca50a61c79372a84f03bc46d5211a422240aa12c6c70b51508e16f8372a8430d945c2541f87ca178aa0ec6c31f4d505e3d09416a837012402585b0a83317dc10d476ba82622820d2c1a50ed61d22a0bc26306ed44ce19e9132a82b04ec82e54138c2a1632a08c02d006212eaa07c6130b19503603192e0a8173fc407d4ed98046009476c540988ca4dcaa03c33503c60bcaa02c4af1d6520a619991968fa312cc3e88828a80718a440653f183c60cd49f853ff8c464ffaa00c64507e617e2074c38b01d212ea9ffc4650c994ff60cc93ed003e4c02805c231201616628d3c76f0fd208c4327819d234d4fee31d86cb0b554fe61eb8396a7ef17a42fb821ea7eb0e0c9f64fb383ca4f4430d81e50ae245940cc8fb2a7a315c430a916527a24fb285bd0b7232d4fce01b8033042d4fc609f93e90f363e1417953ef803e008c0a253eb87064faa9f6d1650b4e4fae1ec8396a39f0fac21546b58d6a473a7e8c60d1fa14fa61a08376832b4f540ca902921094f9e1f28408a7cb0d04693ce3f1b76051c69353e382a6055474553e194ee098c4f953df9f6e485a9eec12f24354f6e18f8a04a0bb07a4142832706192e161938b849c9f188c82e4dd594ea286c0d189f29a77375472781471a751e763ce8374a7b314a491653d780f2023a9ead30100ee087a9e9c4b11bb54f461c085f8a79f0d9418753cd8c4a193a9e5c5bd27931b1c2d553c781de36e22c5c381072d0f3635685bd2376162c2c783cd06fe184c1cb4f0180ce01ac0ba4dd39e06374c2568f00a78b07440d753c388c2108a9e0c0c502e94efe0778b2a8d331a6417e850ea77b007c05053bb93ea0cec50e53b9a7720cec19e89f2a773286c1a08a90a067424481953b78c1e19aa5b6c76f0f01079e0f38b6ca76b04a408852cda59a0ce41998b66a59b4b345db53b38b66193a092d28d0226049416053b18d7a3dc424990110bba42229d7c3ef0c1a42129d6c28520aa050424d902122c14a2631292889f6f0fbc80a4485890a3eda9d5c60f03d208629d4c31703c6271c8459088a74f1b1438d53a5862e1bd441b849306721af484485dd22d925a641b85dd12d14e7e0f2860f0bf141be131906ea73b1bd49cdc77323c9412630783f320914d66317809726b240429c9c62f04c63e2c82b538d8c0a17f45f7516da2da4042863c489218d477e935908b23bd4dbe2da8ebca64309f418c918ca4bb172c92e4fe18ade3f8281dc5ff207547ee2ff91faa63b0eec99042a9825e0aa288bc515222d1e5635e8794a2ef1a848bb52898bfe4dba039c073263949fe357927ea3f313fc94445db8bb647e2866c06b21993f062f38fc0a53f188494f40898162022298ac11d26294c660579318a6ab0fd49aa423f817608fa968c60f25a146e608e91b8a42b0f6490a538583b24e1220cc3dd083111261e98448a443076491042b783ae0ada98fc3d9263d4cf60e9933c9f6b06e47da45b9825e16e2423c629108d0276055809ca20302bc8804d6f816a35ba3dfc6b90f7d204e08c88128ffb1ae43fe47fb839e1fea99cc0b727194bb6096921a825700f409544e1879a13828c2c0b725d9459635a91849fff0f348b24b27879e2c9a7fac1831fe9167e1e6859e8f2b0d2c3ca8ffe86e30c4c1318370a19f0c8413190cf246140ee81d929e850f0a2414351fba2da4a7a359c6b3189a17fc627860117d214ac3598c4d0bfe313c2fe8f7d18913ece91e841304350dc619a837110353ec613791d692d3124c17746b39f62314431a8fb30d6647ec62746b39f62314431a85fb12d625a499c86b1189218145f4852b0d6604ec1f784a28d674ce43588c491f662eb47d88c510d6618d43028be90f2e0fbc2a0923d1836294461f8ac4a6734ce4624860527394ce67d88c510bf61c0c31a933904064cba99cc5fb1f623144380879727262c4c31a85910b1616cc2dd8c4b16be2014562826f03ca19ac10d85f9018601ec99c53938bf64e4c6279399865a476a9c9cfb31f62314431a91fb8c06181c6248be90ae20fbc91e8ac527262d7a7d9cfb118a218d494d8c4f0c06181c6248be907de4032359c31506460c7c5d68c4f16261acc8fd4fb19f660c4418a8323063e2eb46278b13273e0a142fd896917d23ec4302819918913ece7d98bad27320ce49cd53a38b8e437431993350b513ece7d98be90c0e4e8694d8c4e9f6707a438585d12536313c3018c490ae24de460d85c70b4e2c4c35183ef201a18e43198ac518960d0c35c90111092213c38f875d0dee3ecc28893689f670d0c09d8fb314a14e7e295922ca73b440c5f4539ba72e1af45af539984fe2d7a9cbc5d10bb247a29cac2350bc210fa9c9cbad062e078c19a9089212a21449c98c510c5e4a7a9c9cbad03c60c5c84484930f324254421879121220cd44e38c4927260dcc12e8263189a) (ReplayFast.packedGroup 6 0xd0c836512da0ae1c442ee912ca9ef148c379546189325182a77c84d23c1532e3078fab0cd5518627584b2a4071bb431683e524051f663ec84ce8cfb0c7409f916d0cfa458a899c5fd0a3e0e3c8999110a82f04ec7c853f18c42415a9d7d26122e720e47fb50518c061474828515b8b6a211a7cac46724c220e47ca5133a03a5022891c51f056e435c37d511d8b6a532a87ac6bd28c93b0631c8fd09a1320dc7b8881097a717fc9304195860a065232fc65f0bf12f46a0b92889793148ca30904b22652f06306905a9777457c8d44bb1a75e14ba5d2c0b9013d2e6618a93f0967320fc3f492888b131ab42c44aa18b8e19b2515c46307ca456a2c4c6350d8a162248bc6ab223903a65508b991456245c5e080e917a22ec429493551efa2f241ce91229543245c5e080e926da2f42515c917178203a45e88bb10a424db45cc491781d22f443559103122d24661a29172922f2e6448b8bd314562ce45d8891909d62eec289884f0e423e6c68449199762144c48b8bd31456153c3f58f711671245e29a8bc10a7e2eec0748bd1176228ac48b89190d564a3c3628b990a822e9476083e508c61fc48ad87bd179243bc550864302f2162484cc48d1d61342629e8ba481d32ec40748bc10a2a1a84a308d09177620dc7b88a2b0a7e14f45d287cf17a534260748bc117622bde191911681d314d45e9853117762ec435d8533174a407c424871f10961f3484c8b990a4e126435086eb0a464694a778d0917162bdc188861b104e2f2413c80e89673479459c5099976244444208721106e3dc4515832321322e943e78bd30a7e43d2727c2631c9d43d65e98bb117763b0429a8bc0a13342642998bc0a1332ec429e91171775162630485c7265e43d42c4866521321b82828c69f20a21bcaa7ac6070a4a1be2999c3dd26653b062318ec0a9e71aec408539386864e4aa78c4670bfe152c41c86f2a9df1bdc2918bb0a9db09ec3548824a9d716cc15b476985be433a11bc1cf030e08dc0d641b98f7a10fa0c0c1b90301001e3a38769000d0436089810d0d92495aa74c6ab0e01539e7868dd7095e3c1a8c3cea31d6a12bc6e340d1824203448c3473f8e7e03c2907c31f241d539600d806301f145e60f79178a92318e40f2826f29220952a6cc60d29b151a618b8f850e3e42242ec86f4a5a309cc9684073815a01caa25c6092895512635d9468a3a31a948e851118d424442864c60d28910ade35290c8830b061415b54e38c1a199aa70cad515ca0e9c56054df8c0a5342a6ec3db091d536e2f28702a88f1b2ca2354d9890619aaa6bc5230a422ff2308c611288153461c794d0a9ab12ac6f654d380c6123aa68c46326e5533e3f494cd8c46119c32654cb8c3e19323b8d09b0ee144261c585b3221153260f182ee9c9f1804727515d862e457437b538384de4e0aa63c3f323794ace30786392565531623586010ca1530e310864ca98315cc31f8fd2a97f119c60a544b8c66512a972c11d25c949e62d3927924e94c060cc9300a83f181ca0f45e38dde18bc0f185e2a97b11ac28d8550a977145c2a74bdf88ce11ac5ef4aff88d62bfa9ccc619273152e60f2863904de094aa5bc63904a9461e8c380f09ef301e47bc54b58c5a2c3aa56c62f2959519613f834b28c952ce0f28254a96317a42f78666840f07dc10385f8a95f053469854ad8c5a2b02a55c4830cd952a631985ac8fa315b41c787d0a94f4e5c8b654a58a1a42128dec64523a51b3e2b991bc8b5318cc36785bb0b51526e00a949a81bf037c08a54a38c1e199aa50c5ef04a9527e28f903aa3f718848fd549d8bfe1bcaa4dc05501f152660ed8fea8e6315b43988b8aa92f1444287502d9f264cd481651bd893646f2968c1d71f564b42a4ac3cf091d2bbe1f2864d15de10e2819d25702291f6681987d8a927148c81d5491a65a086aa47c523291b0c74a0e41ed84a2074c0f6503b8c4240ea406c1e31019522e1f9939ea913079493a4309a5c603ec1468308a90f074c0d9533780ee4cdaa42c62d290133c667882a2a3d30d3c31781e323d1520e0418144a90304fc1a892cb202151fe048825a901b18c41f2880c843b17c410e547d8c1e086a411cf710926208aa3dc60f0439500e2b79402a8f30d3c3ea545b84fa1cc4935423f839e08fa9e3c31f278d2c16a2d8b04a223147c888547786723dfaa03c13f280d516e58f846516191b36366869a984f0d8474e47618c161c02342d45b0d0a2f1a155c2ab0d350a0e01b803505890a062328c26831f0d0c3ea400985060a040048761031d51d6940839f07aa1992a39c323062a2f12a38cdfb1ec612bc7a7546f817e3eeaa36c84b0fe551ae7dd8cd2a8d318b480854678c6e11dc33445db8dda176aa32d397274942de18a8333027e42daa26c6ef1f0a5132a2ec62f28b9518e31085ff22d949c69388836a8c30c8c37b545f81de371a95ac6391fa51a16a2d92b48bbf1e3c2ef45db8bb61a1441390950bbf212c41145db8bbe176aa2ec62d1571516e19c833714d93d9e317834306463d9c808505b8c72416aa2ccf311e5212bc6ef539f8c724e7aa2bc64320b54fa63d093e8a8ab050c0a09020a46b019c91a54538c863f4a61fc13f187d51460f4830ea89f140c667544da8662092a25c5bb0cd1174e24c85d285e70cdc17951cf8c1a11dc8e7544988ee0fac21447ef82a6)))) (q (q (q (ReplayFast.packedGroup 6 0x68c5b342618dba15c42ba933b25b1097e2e589250a8e1b742b9857703be06c42f685710bce15d433594d921c2122c1cc83b125ba32c47f5825f04c2329c0d19534994f15c42ba85cb124a17b4a6c839903be179c335848b0ae615dc0d886dd21c20ec496e8cb11fd64b6462d42618ae215d42e589250bda53641cc81df0bce19ac24585730aee06c436e90e107624b746588feb2a6d097e6558ce519b233846718ca7078a010c09084af159e13c412f82610fc932c62b98047120a272445992df034626646728cb1098a338a96ec9250bda077c2f3866b0bea43e496e876d218d4b7649285ed29b2077c2b9857703620ba496e85e729214b062b8857307ba4baa492c9250bea17b42b9857703be06c4960946b0cc6095405e85cb0dba450496f844f0a8945060949327228151ae9608cd3232254c2960d52d28d5331e1138cea95672a4c19e89f4924b0d942b9857703be06c44928c7d15be2dec19d92c0924b54e45598cd30bda15c42f385732a7a44c4492866b018e3eea492c5710ae644c417485e7018a1e5c6638b8524ba24144ed93a91249069e0d38cfe956754e417488b1159e22cc5598cd32a7654f60338fbaaa77077c34785710ae61a2489890b92a612ace45988b10ae22b8c0ef85b30bce15cc04283dd226201bc773848715861ed4559553983be0bac0998cd2aa6f4b645675535a5b22d9aa99c30d2a2954c62f685e70cd532762f985e70852341464e8d0125b254c2891c60322454b6696c8cacaa630ff45f9552f818e19aa422c8451949331e1398275137532f66638cbcaa5b15c42b994f180ce01942e743b18ae615d41d854df8c9633aaa67c68f0d121b82a54c0b902e94efe2b28178a5ff17cc2b885e70aea0f54215839ca4cf1b8c1ef90f0a1ff037497f50af8dc6403e1ef85ce9c630f6c24a4915a77e317a488cb2d01de3182487c5eb0be2199a485ce49029e34c2448c8911b8d24261ed90ae91230554698480f8686098c78245af85620baa2a5c82f21be211a21bc5cb0b9a01ba213c3a71eb108b6116890b084e015402c853d09f908b61168921086e1a84487422d845a109c489805500b213a427e890f0b5e145c2a587eb1ee214fc49287cf10cd16be2308467123a171c807866d04063eba21bc22d084e244c02a804b0092016427485af29e224742e394a909fa03a421b87d38fd6153a21bcf71086d16be4898515121d10de83d853f124908b61168e31124108b62d7843100a6109c02c822d092a24540248993086e03a22d7c053084e0154025952b01d214fc48883a702fa3aaa116c9151c6224841168049132603a421b869f084e244c27490ff121241a430685b30b5e200c423853f122116be301869f0fa61c7c2be8b8b071614449334437884e244c49294fb20f508b648a8e311242180c375856d084e244c0258049008a2474311846729be2494a6780e90d8e16bc2d885b30c7e53346d18f551dea224440b8437045a203aa67c60320f616d4a67884ca9bf109c489891d08ce245402b80592a5603a42e785b51ec138c648a8427122613a43559103121e2424289846329be1ecc3f8854c884f15742ab8e310a66242c2988911121e109c29189208b5b1b1c2de85ae884f243c02580490032015c02c86ab22063df43808909072e24542f2860b071e247421384650b5a3d141d380e8aa5718ec365941aa2371aac88d4e319c6214cc4854e3190ce15742ab8e310a62244408288deaa533aa421a8eae9c63012c02280471c6238d421a8d64888718dc2f484430cc948be131922f2885549e2df9424aa4b1af419f8fa2aa470cfc81a4f678d423d9aa90d3cb0c2a16f490f921caa3f03bc6aa551d8476346a9acc35926b1546e047860f00f14d1e025934681c3396c070850ea8ff04f475b54378a26537a3e8c6a50a261f425b6c2db16da08d28cfc4630a323d7a8bdc19d28fd08c631582308f1718bc3c5508b8692467a2aac7cd0aa93e9e81a90230f7d1a0635f90048cff422c8bd46798d5e17cc1fb94368ce7126435d85da881719fc33986790d023e9a202c40b0bae1012a8cd11121ae47428e6c69f27491e2e3c595190cee4732a8cd0110ce21e2a990c34b253d3c7e19b9320868f17fc37a4231868e43ac0d18f1f046107ce14581f3061d40163149004a7d31aec337506781f64b8c833523384c64fa442151c9867a48ca86ac5250c0e435288ac33d2391433e19d90ce8d6b0c9c82e82850d6a4f7488a551780ee009a0cac3270329529e0c691d092d31a0c33d8675062e0ce49cb94a712d21bd2a8ac31506462f62162c6af006e00d416142838d5e0afc9c782c4832b1abc142828303294e562358601288548be91783769fef145c7fb4fbf83d20c9c7df41818c62025c9ca404180820602834c63520d106560ca905c8f0b0c8c3c243b187a60ec2a89c62b0b2d1ed630282b70a261ed27d8c60f1f612036377880ca82f153c0b78511282d544630684832a1f0fbc2938424aa0f541c15b4195832a2e12a86c6650cce0324247550b9e0e15ec762543d8f4250f2a84c34f13e545de1c7911122d245daa83d0d7222154161aa903aaa0714445c5426184c241aaa80c8371ee21fca8dfc33f237d53fe0f19202a9fb18cc31f8ae6a9f7212438f851d17151fce19f87f2a9a31dcc82b52618c0649823dac7b529a153e62ad850ea0db) (ReplayFast.packedGroup 6 0x1b9262dc7e318b532b668694df1a09326e02a817e98b74cfc83c4c298ad2442a492c12723e91f8e68092b90fc520d66528ccf02aa32623f1cd010ae620d43f1859f1faa14dc0bc47e38fc6249482992d6924b156c96b805925fe316c06e8cb88fc717cc2f6809108be1a3c34a85710aea03fc96b839d258a019c03583b920a60fe427393110a8e32b46818d05015e10d423987c70fc6341c08e84c51a1613b42918c2c906b340496280911a0217b42f98571106a138422f48359996333441a8d010d1e1a542b986890b3e332421a8c9b18b603742738caf098a30a46598cab124a1b92659c5712875326e64d8ca519320554a274c9b9a02035c65948359996333404885ed0be6011c0258c9b195e117c41a8cc899674b5c03580f699371a3c34a80470096139a646c41d0a5d316e2bb85750066545a559c13322512a4e05f8fcc950704cc9e042c18aba13f20dacf8b2069069e54982c1066217b42fa8c5b1566096c6468a83036a069c34b833d04be2214503830f05be43fc65982d319b532362f685f519130114024825a98b706d419d82c0950706d4160833b15062acc1604a83834e1a5c16282c1066217b42fa857318b63ee4129825b04de09ac1368205008a2e1465e91b1010a3db42f985e7085206d416081a706662a0c5cf83691935316e0d38697036a0b0419885ed0bea1a2415f8311170a0ccc54182531527316c65e4a838ae22f346468bd90d3e180c2b980e904ba09bc5eb85b50c3e193c80c834684bf0cf41998a30836b06d45418cd9152506d616083310ae615dc64481b504be2a4a644c1a705820cc434785ed0bea1a241298c5b0dc12a0e160834114390b060d3868f0bda179c3448cdd1506334c160913b197a1b8c86d952f2a592416063825885830b0466e8a83197a069c66989050d1e1a243718135191254b40ba4cdd8582179c34483110e060c8c5c64a8385822a0c3cb8b8c950715c41608b8304ba2a0a668c52316cd32262f685e70cd6031c92e42c1858232346448cd1034e1a3c2f386890dc201440ee85cb19b222cc85c8cd299b309bc6684cd78be6179c104842899a3069c571c68f0ae215cc34492670dc12a0e82689c685832a0c6688ae306c20b045418cd115c60be484185f30d2a53e46694cd18b6632f2663c2c511b5330605c8258997f32ec6578165193d32f60d394ce996f0be41974ae38bda17d41298c5b19f92a0e5718c890582069c1938a8305be0d946774ae399123234574857115c6180c34f82c106222a9c13f9163027e27d2650c1350aca3fca646cc8d0bce1a243804c8d834e1a3c34486e3277e334a62dc5730aee2cb60e981b085830b0467a81a719da0d8416f81a718b61a5c2fa830d19da2cb42f685f30bce236c8424c5b8d2e33b42b9868919192cb60238049198d0b06160879706460c7c59642c185821e5c62d42c18d2e32242fa82c1061a3284378951499431a5c2fa8c8905820c3418a879717b132561b0825285830c5434b85f505824a0c55342c1834e1a5c16286890582035c810807d0ae60afc7dc85ed0bea095413680d504b233049678cbe991b0afc1608fb901aa331a644c5730aee088c0da8c8d06be337c0d18c890f2e3252644c5730aee088c0da8c8d06be337c2b881a319124ea465e4c8d8ae615dc11181b5191a328411181a706ca33bc1668cc5196e049c9e04ca18446334466b8365198a33a48a382291941335e11185f50d2e4f3a668c5730aee088c0da8c8c998f32d41668cdc997b03a40d18aa684bf339c6638cfe834f069c12f868f0d124b1436f4cb180d601b41754cad8ae215d4344852d073932ae6648cbf0b2a334264ec06b25ad32361b28cde9377180c34f9363171524962b98577256116be2d78c510a46320a2d7c51d0a2e318212fcc8d0b5e097c0d3868f0bda15c42f386650cce49240ed80c90406249464e8137197a26ea653c4c5269d32360d3868f0d12323436f4c9d834e43f2646c1370b5e097c0d3868f0bda179c2b985770aea1a2433286670e0649240ed80c903624c9c9928051004e4d1c4e48ce70b2a340a62dc32313b5315648289c9034622ca492cfbb0ad243f212fd0830b5e097c67982b318aa340496c8cad0962155c68545af834e3432225c2b107250ec66868d010af6335a12fc25f0ae615dc0ed81b1034e15c46868d0119ae339c2bd90fd1912165495b8d0284bf069c34785ed0bea15c42f385730aea34346808cd719d615ec4dc8c8d1912192c13190fd1a0a2b8c09b92491f863f7467382550b2a112c68141a78bea1a5c2f3868904be1c0c0d383b127ba54ca1d8c25f19f5069e34485e704be1c0c0ef81a723624b24a968f6d0dba4b64630832319f5097e0ef81a723620bac2b8857322620f74964952d1eda1b74158825f04123272157c6a52245097e0d392c92a5a077c8d88f6d05d60ac415782910ae215cc89883dd07721b742bb81b119ae34146758cab016a341c6738cad024201020d3c6dd04be4b040d3868f0bda17cc34a8573008e011402589c908be139c4b090871331069e2b9857703be06c40d38ce684c30ccc49141a7834e097c13782610dba15c42ba933b2a6d098612f92c10b96077c2f688c91fd5069e0ef85f50d2e088c1308063076216bc1b28307034d0ec636e85730ae215d499d92d9076109862b985cb03be3fac13083b198b6)) (q (ReplayFast.packedGroup 6 0x1a84a4948e58ee603b4449889b222220dc7b8904511191f5e3b980ed11ca224c44d888f222220dc7b887d691cb1dcc472890d19522374350950491cb1dcc2ff88c3863a1e2a45ac773116a230c350949e8f170d3c3c547d7a64222323d4c6332a4d1dce3b9860f0de201423c5c1e30f151dce4bd87a90ee61a84076888d0686017c00781ad007243744c988f311ee180c77090388f5323e43b9c0ed0f521dcc45447a98ee61a84076805f001e06b44c988a5007243744508603067e064481b888f062207a430792f88ee740fc3b6c8490e3e45f2339c1a32a4915f6190916c89a700e486e8993136112a613d8cea875b1dcca4e429f828a4da214ac4931ee20d4489642618d7633b2076c261006a00dc076876d100e0a543eb829f11fe273448f9045109221447c287a1075a4fcc15e825d05ba0de21d6c311286a220214fc0ed100e1db4357892304c21a84672829f12364e9447c429f8eda03b43578ce504c2201c3eb803922ca0794491829f107e20dc3d98f71208a404c81a88f30d7623dc4778ee1298214f4470942b11c90a7e3508033006e0d1c8888311062e4a9c483429581da0cb466f4293806e00e4309859083231af418b946481db0794149892319ce1a94130805d006600dc02f82eb075a0a54426884b109221443ff87e90ef21dfc3d080ed11fe18646718cdf04362374188825d06720dda076cf8501da235c6718cdf116e0c44a1a885e81db098435e85fd0c42248c352856d0dda088c0198037007209ec16f952529da0a7c25480ed1d8e15f469f8191053602c4856429f8bfa00d401b80391b92376414f857b0622342c12e93f2875b1db4491803511a223e416f80ef1bb90a560f2892304c200d4019800d001e00dc310904511fe22d435587970c32338c66f821b051e237418880ef067209f46f29035202219cc122823d11ee1adc47785b10d36134c3714293852614444918ce70d4a09843018b8b106e3dc43b687a9208a22d414a907b11ed0a5614a94c111c10a565c5883d0f9a248c352856d04c21bb41c795192a0e44cc2d988e5075a23bc35d849909760a5441347a984c223e435e91be85271db41498033007234343d48d029a1b0a4c6738923006a00e41c7851f1bd23434696c0ef11a134364918293222220dc7b880350072339c1c7851f1bd25464130805d00be411417588b505323c6a681c2611a0624ec91888371ee241144704d0b8c42193a681c033007222e43d4c61b0bb70fbc21642938526129446b429385261db467384a5139a23fc363863f1246098435e833f2026213442587ff0efe54940ce94c10b5653ac4a042938eda339c2bc805f00c2173c14989c1094b1864a74429384c200cc01b829311ae079430c8ce319be086c45b831104ba0ce40da4293863e342c13086b90eda248c67386a5006a0a4c4e6891f0bfa16d419c827d0bb6177c3d4857d095212946fc429384c2189c35c892319ce1a942b6805d006600dc02f82eb052616d447c81e50c32340c10d4293924609843768035006e00e46868df91b9a37ac6ed84a505be0a4c41388dd0672177a686c0ef1245342e3b68ce71246017402f82eb19c600d401c89cd11fe16d416f8f2127a63c72683c60b29d133fe7b8877699cf339c67088c699cf0984019803719c2339c0f2862119fe26dc66f86190622086c12e90ad11e533fe1308cff2461260678383fd1a79248e4c080370072248c4b74d018d8e16fc36f498191d634044c08d0712192606671880713024a5c4614d0784c200cc01b81e50eda25ec31085fd239a260466f8619065a0c4410d88c31a0709748564d01906e3dc413087f311d533fe41b8f71208a23ca67ed0ad11fd33d630b803300720fbc295842c99e700cc01c8d531ea20ff47b04cef88d64a2a676c62d0cdd33ae2b690c299d30cf46334ce78eda26ca672c5fb0c0617fca2089b292cb370c69681471c8921b62ff86f88f8338fc3e08e0a84c321b413045d38d42174a442c4fd1cf521b6362800d001621b4817814490db221402e805b02ea21b402e80350066003429f8965022223ac082849e998f17fc7ca4bc99b8a50bc72349979d4250146e2488580ba016c29a817700c214fc27e80350072461a130c98704c21db430c94e90c2226e402e805b0a5214ac0bf888492471ab48c1426184c2240e4c389d90a46236c19291dd107a1de43549210910b274c4d5805b007201844a28497071e11ac74f42619206261c442939913b21a8467089b90c06201c491826104fe0c5c8b18523006a00cc4afcdfb028e3542442c88527322762442c5111206261c0d3805b006600e40308ce113722214142892304c20c5ca0e876d132e274c29e895f226625141f78527247a1254217488592060a4466382dd0d422f244424ce38656337a670c6ad0c2a5102308c6b10c21337e0f2861925f133763b991dc84b7012402285f70bde096a66dc345066e2a9a66cca190d5e0ad2666c56102f132e60969310834b0f7465c4107834a041a1e0c3c120d532f61e48473216613b264ec14f19751f8e3f18c9d19a5328e0ef8fea993b34046518c9d295132e62b885730cc643c225dc499097532ce32485ce98b702fc12c4845817e04d40ba47e39a0217cc34a87e318b6211497a850e995f180c34f9036908b32ec34785710aea1a2464c8845029a4b14661844b2676) (ReplayFast.packedGroup 6 0x25bc3128712806f004441b884309261e84177837304f20b741624029900e0042007c83f0df1002600880290072459400480511399002601480ed115e098c32480ed00b6017c13b8029136e17f400485b3005223fc07688af279a205c4108f850f42003c16e943f1101003e01480ed115e004401a8037057a385c1624009805223fc02f80ed001e06b4457800913b24fec4e085b503463b52008c09f0b66004401b803904620a6ca098932853700441188051127603b44498263013e016c02f8277006e00e4a85409f80a2004404f82311275027e14d8011013e00a41518941046303b402d805f00a209dc01488b504610a8e59c9230853703b402880110546027c01488af1152225c44986a30c4622d4197877280c301846d540a38bca1c6a030cf43045e3bea008c05101da016c019803900be0a6c00882771301004615180a300a2255c14d846b129e016c03083f909221b2c02f864b19e600443b5429b8546028c028895701da225c131805b00a203b402f82770546014402d806107f2124478540a381da014405188a908ca188c01488af0c0e0f9402d806105460fe424886cb013e003c01b805f0de60a6c41f87bd0fd210e432683a10b661b94a2381af114a165475f476b99c2173a379c0391e950a6e30386a30dea1bcc200829a8dcb03b401b80390b6615ec3b540a38d96014437280a308c614d44d140a380a21b9404f805b00c20a8c1fc8491001603b4051805d006a017c3cf87971ab20a641758d8e8f2f1b9402887968f3f014402d806105460fe4248800b01da028c01b8d7d0f2f025c43d46e580b6018402882a307f21244232805101da016c02f827704c63c2a14dc035006600dc68b829b1a691b2e004802912051846351949c85471504004805113a600a44ec80ed1162027c918883f0fd24a242ff9443054614cc4d542a38b6600244e980ed1162098c02d805f04ee00dc01c846b128a542c3eb89b8813f014446880ed1112098c02d805f04ee002c04f885f054622f404b8d8a8547002446d853b01da016c02888d11112098c02f827700ba05f473f401181da003c0088061054508c619793f280a30144014c0ed00b6017c118827700521662118d3f300530cb4014417f83c608c2014d29b00521b14355861101da017c0308e4106ba269c9b240298012261c0048611137233d40149399227a017402d8035007205fca138dbc8cf7182c48b43e783461a02151c63b0d9614e41d79152852715643354029801225141c78986801303b402d805f001209dc44d862f06860a8c131802903c64fcc18883e68053002414988c311360a8c13180ed00b6017c0048277052618bc01b93f3204e0c44014889b0546098c076805b00be002413b8035006622dc6eb8d3d0f2e203a151c0ed00b6017c0048277052600dc151902712350a8e1498611001226cc355889b0f3e2344353881b062609f43c8878f0e061ffc3e687790cf61adc4bd8d2d241e0a8c16e86e5056e33d449d479f8526002446142938f3e0024076805b006e017c14982771d890a4e1498009139a098c44d479f852600244e6889b04c60a4c00489cd113603b402d8035006e00e402f82770686375c3fc88d705360a641b98ce10f3e26dc3f485fd2a16342a3fcc03301da016c02f800904ee34f401a8dd711360a4c4e6880f0e1600dc357835f1f2e1e5e17c81471ca11c4e01b80392882163c2fd93b28e0709f48f4400980121664028c60f00a1166630584d38d561c0a004c89b0c5e0a4c18880090c1e134c0f1879511fd134e44d83110c5e0a4c0198037123e07a4403821b11ae097467e43e981de37121f3d20706ed0026195832d0c160c4444d80610d5653a4220800901d222dc1f385b3100a23721f3c89b0c1618bc389825d005342b446e400980c2182c35594e908820cb43088311006600dc3cb821b121e16cc67a889b069e18bc0f1908d0ff2003c02f80ed035e238400486b909a624dc15b89748013226c1a7862f03c6481484687f900521f548f4884d0cee09f484888b910a6231c46683e907ce15fc2cc819f00111e5e44d81e3069e018430586ab29d211043cb8611062218bc019803903f2239431b90c90bf223841f1920491cb097444d81e3069e182c308862f19ea238490283e30bf2196447291e904fa22e41f288bc91cb226c1a7862f03c6481c35b92d521e52386007805f01da06bc44d88e104fa47a435c84d30c0a24da470c8b90c0a231a220c6330b7e3fe436389932a4e4a640fc86df1fd2158c220840f2a19226e14980ed115e226c470832d0c16476a470c89b01da0a4c45788c381da016c02f832d04ee4fca44dc0ed113603b44448293115e18444508035007203bc6f6838f19ea224a372c5b30af61b9427484b88faf00dc01c940e8ee7186c2ff8033006e00e410b93f704ba10b4214851108c24dc4a4e429391ca1f5c149877301da230c44d888f111a0d2ca4948c391ca1dcc2ff88e111862372470c7d7052623843b948e58fae1dcc32488b491c3098c47042938d3a1a8434f829312dd23863eb87730bfe18840198039207e0d54426903b0fd214449e18650916b03b402d8033006e017c30d81e904ee086a3ebc8e506861f5c40388e10a4a238445a86a30ee617fc01b949d207240ec41b88f711d63dc41e6901311e619ec1c7905e91c31dcc49588e111df))) (q (q (ReplayFast.packedGroup 6 0x48b436d88c506221c0c1958912833f4dbc478417d81c20a7c01d8101009601141f98399003201640cf907b1092213c38f872103420e8c212817d132a3fdc4c143a3807604040cf907b109e1c84a5e892f1fee24b20cfc03b01c20a7c080804b008a0fcc22f863d131a53cc424871f033e270c0d0c51d2939067e01d829f0096011408083f308be18f44c694f3109a1fa49c388a70732006402c9395127210940bec17d0d620e6a070c29f0076012c02283f308be18f434e867101c226844088849109e1c7c390819f138605f4a5e8938833f2f4c4bb40e18cee0a7c01d81010096011408183f3270e03844c4889f105a0d64425877f238623c2070c67100760404408884f0e4203840cf94bd125d067e338803b1022212438f869d020205f44ca8bd312cd0386338804b008a0a7c01d8811109e1c841f993870732015402980e102ee067ca5e869d112a250c38483112725067e02580470a3a067a070c671053e00ec408884f0e421a74080810307e605f402a805302ee038409d804b008e4d6c0cf851d1201067e7548e15098a153a070c055008a3fdc070851d130505f614f804b008a04041f9803b02064e1c02a8053002a004c0239287065605dc0a283630ed61f02081c04b008a0fcc22f8637270e21cc438885d10fa1aeca79884d10921fa438f939510d2040c441817d0d3a19dc943831123d20cac433417d809601141f9845f0c6e21f4a79884d270e21743f4939510d20e64212838b10961f34437851728c1040e5e9886e820314f414f40958d561c22049ce3b02ca36a201dc29f0a7a26b401d89db0a3a0a7c25386450c7a0154029804902ee315473a403b808a129c2f7803b128e221c02a8053012616a40be80e0812726b40498549053e129c31b89d50c8a22cc02a805300ae01640be827704c62212049c4a7053e18dc4ea864511660154029805702fa09dc1318e7880770a7c253863d139218dc4ea86451166216444389ad08d614f44cc851b0096012401d8045008e38d47798f531b42040408181a1033e0e8c1d280950125129e022804b0e3a0a7a1ccc5e50bd2117a14fc29f094e0e644a344a7853e0fbc9b485a913b61b2c25345a9802a004c3558617250e16a491446cb8a3a26b2253c29f12c201143798da88733258439389ac853f0a7c1cc83ef0e750e661cc86cb094e0154029804502ee24b428b86f31af11dce0b58e108e77006402c839b26cd0e6636584a7053e006402c83f90732118c39d83f900aa014c9788773080205f474f477380aa014c0be8d2a8e77011439d44a7853e1b2c00c805910d6254c253895d0ee60e64493805500a605dc978851b1a5e3abc1fe8ea08ee7006402c83ef0c2e35ca2d4c209041e409c0a244a7a9f61dca14fc6cb094e0a7c2d4886b117e1dcc424871f253a252a3b9d1e511cd16a625386cb0a3a1e443b986cb053e129c02285450e76126c2b8804b08ce1e5c45d88d31f2216a409d88cf0d724ad49ac888a8f2f119c025879f127a16a43cb89388f3f126c30992291f22021c09d8325151e46923c8c6cb053e129c02a804b002a218407c886f0a2a15143c8846710fa16a443c8797956241ea3c8c86101de37ca3b9c6cb094e011428c84630e773684379c05500a6012c379429f8d96129c14f873b233e21aa379c17d2a510a7e379801500261cec43483ef053d1cee36586f3094e147439d476b86ae0d4446f473b80aa014c00a8013008a011c0bb81451cb51bce14285710a8a1abc3649262894f129c35a86f28e4f118c02a805302ee146c75746f3894e48b4441892106a2257402a8053009601140be83611c19129e36586f30ae21c9c36d86ad094e2744233873b26c2012c02486bb0d7226544e185bd27151cee27485450e27012c0238712894f2364376805500a6012c0248015008a011c4c989c302fa15bc35c907b1092213c390854509361b24273869b01f2260c27482791bc61aa42a784a710491c9e36586f300aa014c7be872713a2119c0be8eb08e4f171c00682030cd91c4e24d86e48de73df44ae46cb92a21b2c4b546e58d92139a365c05500a6006402b80590dca4a3c49883971efa266c1c785210d951b9602a8053009601144d4852302ee54a46bc46cb809601147a48d99086a3d1a33acfb90b7e4aca161c6af0585170626c91948b2f04a40864237a136207a005c60d0f52264c2b98ff92532002c11b8fe525450ea6004933281371cec3d2809b000a0ea225ec5fd0bfe2e0225ac02b01561c9a162c08f041a01e2151c59721be10e214dd07f27e108c60988cd883d70024a2a92628213188c3f487bd08ca2bba076c3e50c4610e204fc22b04523baa042cd891b06089c6ca405f9d3a0db4741405d878a0e4202dc61b03d6022c10d405194da284c1a58a2680730474084403788d611945d140358d5616cc2da86df0d8e03a2019c4bd0cea12d2014c00900de42ac0ee86e080230024064808521561b82006c6090b8e4872005c60d0c6612042e08664801300440768039001600248b288a0801300a4076800b111e223400483170d3e01444548347106e124ca1a885a80170144076805b0052017401a8033001a002c1ae803710ca05d40a293e4806f017c131803680bf0024008803911f245949d489b2806f0cd4004831703c600443578ce5006e271c37a86770d4253243c887e912f6) (ReplayFast.packedGroup 6 0x213442587ff0f9a206c25c89b50d5223542d381990da208c46e7417d82b605f43bd895882fb056c27989910d7e25fc27c84fb09d210c41d383b5056a05f43e487ab1ff90ad64bf80310fc61a7435286a9136a23542d386d1056a1d42150c5330541206e352926c8ef723f429d952313ad0a860ad895910ee206c298899111fa21fc4da85b5139625fc455877b109a0a8445188d513ae1abc45448ab8d7e00bc3ff909123a2401449f81a3295609bc456487f92fe1ab443f88a313ae22a636286de91470cfca24487f89320e9c35f884b213a133c082887e854300bc01682df04f61aa415048778b66206e40d88fc903b211c811901e903725640ad887f067a14d44eb9041074e14c44c847f78c4e3e223dbc10516963eb23a8c02f006200b46e585871bcd116e2e3845a8e9b0d5440e44a78a62258a0bec031005a13a427984b9093226420aec31d280d056e0ad89bf02ba44f44cf415d82ba145c4b9415d82b626fc3a689350a5605f44aa815d0eaa1fdc68389bd08ce15420aec15d1316129c4b9415d82b626fc3a689350a5600ac016849b02ba3e42253c17d12aa129c4e28031005a13ac01993510f9105f60ad89bf0e9a24d425389c5006200b429e898b0d7625cc27580330f923dc4408817d1379057609d815c8e9b129c4e2815b137e1edc3a8884d0e9a0c442cc89bd208a23d23dbc15b137e00ac01780310ffe1ecc202846108d6118c4de89550c1618dc33289730b8e47444d7474d805600b40b144a782b626fc0158031005a14d44cf84a706224a3c49a85410a36255423184050f6e1d540b144a782b626fc29a899f251e3ebc49a8541135e255429f89731456262a0adc15b133e00ac01683230a3a058c3aa8843235225ca0adc32302b603a42c089af0d6a232c3518531131625cc8be8523093245a4a08415b862e16044d7815b11461d3446585a70b66066430a833503c622a44aa8631005600bc43b9433103620fc41b87e9094e42349448935138a26f424186350cd63b2c1048d3690ef4254421881ba2fa25ca3a6c317005e00b4351881b04fa33c20adc8ab01d2056c43b45818c06271c86b858082b70cdc18b802b005a04fc0ad874d0eaa124c42191ea915722a44aa802b005a22ac4658327050a41748928877027627143e788490e9e0c8c0ad48ab805e1a8c19088ab107a1de414e88f491570c8435180310fc61bd41a38607137a4ad449a4881805600c49f341dda5760774440400f8f66003a454c323115626f401887e307e614cc4cf88af106e124c824939f01d222a445148af915e454449a48af806200b445789730d4222cc458878e916722ac4de863700621f8c7e988a3209203a419188a891631f3425d853d131522be29189728b0300bc018869f0b0122ae45788ab126a17fc01580310a4a1be441f87b3080a11ac299899e915f22ac49a802f00620c4418e80e903d20c9429288cb13760a144d790550c2a4c02455c8ab01d20c7401887e3115603a42ff925311461e2c2a089c4915700c43f188ab24a6228a455c8ab109a0fac01887e3202a19044e2903f11e922ae45587ff07d617fc01887e3005e16044d7861322f2228c7ef86b50c82232c4e2832511ea0d548fd48ab8d4225ca454d0eb11e9229e190831715e100260048908886f002421b4679801219e2452c009268d16260048588914300245d8489b80125292242c0090909225e00493ac912b0024863428780120a1a449c0092155223e0049290911b00248fc449d80121272445c0091f81222600490e6910b002485e4881801242e243dc009217521960048f8082f700240bd44a38012128a1f8c00907e1217e004902887db00241f6485b8012408242cc0091f91009e004802680df0024037478da5da1e3417c817910a714d41b0478d8f1a02fc4168fb106c920b629a81788f1b1abc3c6882d10a61b1437086df0abe3eea429c78d06c23f34384478d8d5e3f3417c817902ea13ec3c686e2905b0024357881f086e0ba409a8fe710431a4c371481f80aa05d240ec1a30ff101061dd8040901f18d4a1c48078d3e42fa3fcc681204651223f6c1b32326074c37347d78ada1a9c13d88248f4b1a54348868b20651e7ea688346835f190c31d81ae8f2f00241ed90968f2335ec0b58e188ed704742628435197919d633a921e808300bc020473b8c0a50a2358c69f0d6112de2fe84b681c3145c07040ed88ca03b2398c6032399097e19f825e8e4f049c988471d862a501a384c6af23151bce3579160857f1abc15f46db8d5e4882365c12f02621b9a041c0831fb11ac637587308b5318549fe44b78c3e41ba092c6af0249129e375941e874b0c547d243a3867e4ec21ccc03126390a7e28a87ec83431804a04419f80120f7c0ee90ba82fb18dc23b860d07de14ac29e91cf084a0e2c3f1925508be3f54270944b04121b6a081c71f1f0a09f493585d905dd040618e943481c31aa425b40958012515483c403b808a012c14f8399007604041f9845f270e18dc31e810301c22694455898f14e60d6440e884b10921f343bf8f850e3e05f44e880950622501c195891c82fb0d6428e817d0cee470c3dc417da22624f4212838b28c225f2070c29f00760404025804502060fcc22f863d270e03840be889f134220b4424871f033e26a4a4e852312d5067e4c4882d109a424435d819f133a)) (q (ReplayFast.packedGroup 6 0x224475b409f9c2235dc0b28e42810b027c04287371e0526e66f98d4d028e398a4dbceb91cfd26d670a816b1af126ce74a8e1102ce390a4d8c6132451262e08d898a935f4b144cf49ab9426286c5068a11198e283a4d1c8c30496032a4d0cfb903120b0a4cfc5e70be61092216c5e70be610b24cdc1f5004d1cde1178ed28d2b1a5c34a8736933305247234991850e3f9a4c6d32d0969255e02c805509f90af67f382bd0d2e255a4a5c93712961194522498b859a00024c4c5411c61247e01f891e835f0f5c2c54043808600fc7074183830606ba47fc20b21c91fbe28085f8829b23fc0a687ef1b61261e18a8323145d26162f285f10bda0aac10d49818d3607f402d828691170cbc4459014813f027c0424735a56e1cd24bfc2b9043525f607a9451065d087e2f385f5043d25ee0fd820d0bf125e65ef8c2f17be11946004977a6ce023a4bac5e9233108762f2821c87a30f444ba8d1502b237124bac15727c634ba1e8cd2527c636e2108c3d1076907f60fe821092e7051c69543ab8fc632ac64f8ccb19920eac64c404fa7f6511c0278fe892df186c215496d81964c924b1c25f14120ce450e49618c8609524accb7908ce2d6a4abc213269925562f4941892a7098c460494f8bfe4a2c3518346923f010c48f493f927e36b408d8db6929724dc51c49498c922c142338afe926b24d405a80b11a552516181869a92430fac22f48fd9b5a36ec0b58d5490b7216c78a8e2b059a3ba242dc85b1c460b2470d485b85960b4c76e47c185960b4c76f473781ce216a2bac5751db119560b38e3c896b1f0447e8d6902d637fa1e3c655016a2482027c385075d00be017857b078e013a04ec4b50e6e02724a0c03f128122de45b8e6c9287362c72881651c411e463c88e9c927724ec6d84941807a357a49fc11f0232381a466c045119924f6024806e927736b40b28d5492730b3417249359a4602cc73c4933926a24ca49bc46b08ce28ca3b9c7731aed24d605980af1a1d24ce69580ab1aed24c67248d7b02ca38623b9c7731d2924ae02280b700dd19568808d6f1b0d194e32a85d10ca5233e46790109253271c34f912e9247248c74749278c7e506a491c36f1d0502060f8808104a9230632492a911822aba490c0ad1aed106e20d931e923f00f46b1491d819e042a48dc1210232384a1e0c0430781244e30a890d8d5a3e4a484c0312005241e65d8ca50292330a481c5e70be610a23d2c4dd0f491ede35d87b6829b05240a68d1491ff43646dc48fd8f8205a40b38d5e800308a400048f99f764afa200c40111f235441fd8d4891f30ff41ff8f4e88033d2c6a784011ebd23de6c584351e1123d60e181c71d8923ce6158263156d06e60d183a7037123aea6d871a91d32064a6648e59d6e056469848e19d6e052c6e344038c021fa43d9840322121932008c6c70021237e1958706875304cc06383a891bb07942b886150bf10aae35782aa91b718fc8e94631a35e40fa0dcc0970c620b6c5b687810bc206e2004c0450011236608d80cf052e03c23d6c121024636da39ac5f30bda117a1f6c0b9261211649de43d380960f4c65143ab87760df421a931907561eb439a42418306090402483d90b0e081c1f68f6e91af03749da48d5826a13f2469c6eb28b52346357917e8317074c0c5428f89321b0c8d9401d803a0a3a0c4c1890361233e35e86b90d762daa463c27d118d13c61e484f0919b02ec03748cb8c4252d2147c01b051d1f4e14a87d2918f09ec59a48c38092074c03748c195b6119455c457f8d4a15fa081c4c5020522fe01b91ed178500de01b8b9508ce2e3a45ece511cca192c73548bb8bd6179464448b9806200bc0158d3285ab1af416a48b79d3615ec748406980da01a427e48b58c5a4044a2490350d7a2daa459c249088a17e2458c31f215922be7c281008d9b126c36648ad84fa0c4c177467987ea19e2455c55110721be2454d27122f90bae03182ea91330cfc35e831704fe22061d19397106e499243fc6c51c0a427c85786e089df01ac8c7438387b20e0c1cd407980f24d2218dc02b016241aa083c11d077e13142774103823a13bc869803881330cfc7b987f2800f0c6c08140038ae21ab434d40018376001c39c80990002000c0834877862a43aa0eac1d5057d2196a76884890af1b1c2de86ad0dc1004635585bf1ff24a64a0d90f30dbe0f6c09b80108fef2dbc8478b5a8f9319dc1a347ab8b423ee22c0c5ff04c6413437c44b98bfe2c6ca7944a78b8e199222dc6c50dc50a862e385a682fb01dc0a2415b862e0ce480888491f0a1c7c37b86771871003e0be832302fa003c15085230a4a24a40ad85351309056e2c0896d02b614c44b180310fc6207480f85b310921c7c22d88990b4e4ad4460923112f1116e3a688e88543148c299894882c7407437d400f82fa0a840b1897908b6252400789290a4e0fbc241860d2a2210ac253815b005e12fc1d38fd51d9e083c795400f8c0e003c440445b805e00c422d89bb12d9058e015802d0bfe1be4420875302c50a86015802d02c61d54421917c82fb44f4150817d1396056c42b84b90ea22214139877b8aba19b23a8c48b04ea19b225cc85709f60ad44ac897f09e6264424c84e90b66173421b87f710ca232431a89d6856b183c87484371d9105f64bf84f313221264274815b00621f8c017802d02fa) (ReplayFast.packedGroup 6 0x432586dd085a19242978c890dfe14f44c28eb11cfe24c44a9850100be093c9be4001885a140c32480010c960f7c21692471269000632586d709ee1b241ef807d117a192c36b84f7021a25b4325864907be01f42e786c90dae1b7427b80011cfe24c426a892b00be1b3c29e853f09a216c4217863f2676007c053400180fa192c1ef84f7126a24ac1e386c904621b7449f8001011a230a49ac6c90462438a268c2f513460d9a03ec64b0dae327c32586c90dae08c403e84d115fe24c403e86c90c9608c436e893f03a62bfc1e3800080fb10b449a807d0a0624c249ac9350d92192c11886dd127e074c000807d8d92192c36b823121c601f440948bd902601dc45e496d8c961b5c4b68613085a10842c8c20f0b2125b6216896d139b140c871496d8d9208c245ec81300fa25b2409c0e5028a0bf4931464b994630a465188bd2472192a04dc81301361d2245ec42d0d9227444e681470a0622f2651cca30a0610b2651c42d0d92274427a8649136e491c87149d193a228620bfc26302fd2c6e24d8f9093973d0471d816b1b510a6e1a2829a8f3f18843cf49298c0624a2008c60b002126be2ff94cc93030c7c909491d817e2c6a3fdc0e30ff5225e08c891c839b1a441184183839a060a422c625234d19f61a8867c81a300b406842a38c520a8a34cc6af112d10b6364842d2652272a268c49b130110b634c8845085a1b2426884d90a7a482c65189af242e01941268caa935f21144d78cab93021b5c4db4ca39f2224c44c2c94b1d61260634d80e50ff51a660bc87368bb70cec19a8a08885b13d43248ca3195610b4357832f03d21ab427a86490a7a1254246861b04364c3c2ed442d89ea192465186490a7a123421686c909ea192424a80531302498c1f78698930326ac24d83ef26aa26144c04cab8c92446c6444ca9868a3312652c34119b5328e29e9244993f13dc0864c898a7a1232216d2c5085931566f78e5f028e352a61cc0c7092930067828e2105963bf25efce7f1af602b400042c985960b2470e4bc99bca052c72c4989931228f42908a58939327244e681550c95266690592fb265a0fac8de43aba026405c685426d8bca17ac12940cb81960eaa135c26d04d601ba34acbc90d2a37140a88db08d2b2f2434a8998979336e434a8e8a93af275c7574bb186060d825b6cbc916da347c0aa8db096db053c0a58d1496d749a43284b4b9ab634440a38d6a9217242c75b4b1ba5c24932571c9c90c96053c45e49bf865e083c161487f90fe371a05ac0af016a362a4d5d139065d262629285231469257e4af8e6892e7390c4b98dc087574b6c037408187564ca404049458e2e25121d5c535075521fe0ab8e8e875719241d58f9f13110eae4d580810d8a0eac36b864907be13f48d880e51f3e01a443f871927be05f243fc50300ee1b5c36e86c50e3621fc285850d0bca17c4321800320021fec10c858712ed26ae04083ab07be23542818736800339fc6bd888b1c32000473b49578516009a2bbca5114d6147c51c41b986a606e21d5c0810a063e7c034857707de02041d5807702f21b144d7850b12ae1ab44d587191f6e01dc4bb93ef258526ae324871b0c862c6a4abc06912ae1b840728ae3026e009c86884fc8ff701dc17e81448aef02044d583ab82f202045b58b4b010205e428585411f3e44641d586ab0d5e32da1d5cf9f00d21b14370813709fa22948ac89bf0aee32b43fd83aa96d7140c1e84b4b82f21b14324871b0c8601a47cf8b1b84ee26da571c6e10d3604dc92849ab9f3e485a481cb55012e2a2a445ce831c320b3473b469582ae052c71e40818a6a19247cf898901010f5e04586950367186c10085f881030204947808103663e7c03486c50c861c6c1eb8b1b07de465439290db1116082491e8cbf130e33ea1ebc9ab026e13f41eb81b30102240ca2949ab8c9202040d9888b15c6514a445c1b300d20204126945283673e7c86d80690c9209dc0d986dd136d06ce040928f111601a43248f9f04ee093404081b30e3226ac20a81e906b926ae04083ef12ae186c25141b39116150497d8f9f21b6427c0349195036612d44d58a8f156239c41658eec9117020494786c500d219247cf8277049a08c404083ef16961c645b584ff1f3e01a43248277049a436c1ae86f3111605325b5cf91084648a425083d723012d2e7cf864900d209dc86d8b3980be39fa58dd25525f6090c12648e191c2392257fc04524aa01d434a4aef828e05246a14ab79ebe37d40a58e6495630b4c1668f18951f38bc70f82c91c4d26ee02b8276810314d404089bb1eee14ba4ddc6c520f208c42a089ba94e7368c73281651c6d024e0498e6893b3090c8304923924639fa4ebcd2b02b23a22014c0c1005127567248e1902ce3a72325cd3d1aa6192c6a749cd939a375a4e9c4552a3927366fe864b1be9020604086c5139a04c42ab844b09fa451429749d18d5e0ac437049cd81021b144e5d079046127267af89c59e1e192c7b240818a6a02024e0cf0f1bae12c478340818a823e7c034864913761404040852f04ee190c8e949bf8d361b841528e40937b098c119424d8c9215cc2b8900f195902067cf89bb0eb214bc37f80810c924262040d195137a482c05280a112b6190c1268080937b24c44a549bb8eb24654324848d1d62252c39b920b1261224605d80288e6f))))) (q (q (q (q (ReplayFast.packedGroup 6 0xc4402f805b0c163fe436486ab24c609e4019822509ee0d840048a2714ce24ac4f5422589ee017c02d860b06c200240198a6d194a4202019c6c900be016c30586ab24c6126c27b8033044a471c17a800907d20d1439a43e9a1020cfc1a189de844b00cc02d8361044a08d61a29080844b13dc02f860b06c2002484081af86720d0c4f040099ff218e4333866b0b9a00240f6403380b614f4195805f00b60d8427a84f70c161b2435591031a0e14440d7926309d2420419b8ca5175618e49978032835f05e444381af0c72199c49a8224835f28c44fa8335035d08965268a3f2a1a4cbc2d987b514e106be1b18e9c80b7126c02f86c90a9a016c29e81af0de6089411a83e9068a45f441e88370efe3dc43e79035161a30c44c9819d2a4a2d521f4c2250d92153402d81af09361bcc11a86a107d20cfc50943e99472181c29e8a450c5a0c448b686bd142508d66028b210a5e05e4118852107d108960d7805b0a7a153402f8311190630dc60386eb0d42135c30383e50df620fc41b87b309b213543d48c7d28064e7c297817915be4da473e8225286106be02d853d0a9a126c02f83110816154c1a281af0d4222a449f8ba2835f1b2427a8c05178a30d411a8add0ee231ec81a884d0ffe183c9cf81e5035e2bf486e92bd18ea529c10d477189aa1ea211ac3e50c5a078c04b823518f615bc81a9203109218147c28c750fd6532211ac9930f5206741d082350ee210fa2a9ca2714d615dc44c8a128817016c29e854d00be0c446418a6d186e301c5e386a109ae181c19b840b0df620fc41b87b3101a2b7c9cf84d9980e06bc57e90dd08c21cec63b405b8a9a126c02f86c907de40ac2a9805b178208c4a2e8fb70c6613641a287b10fee22a63b687ce8fef30c435c88a88f6305e43798c3516422b740778afe89b329ac53389eb0d720aae2918f6680b7154c02f902b0a9a126c364831109b213543d487b102f20cbc35782ab256a0d8402d47b1944e29ac533833912d21a842b78caf0f6229943f5c2790005154e02f902b07de153424d86c914da30dc2a986f317822c8c0bc823115be03bc58345538a9a017c8158c37178e29b418892b5187e2b7a2a6c05f09d212fc2a6853d0aa6261446187eb1ee247943e7907b0fee30ea461c4e92975154e2a9853d0a9a017c364831109d2230c51e8a4b0a263dec3f887eb0f663dc4a1b907b14de4e8c53a45538a9a126c02f84e907de18348158953068a26142a98bc1295a244482b4553868a0c4457c8552930b0d144c2455387de0c4427487990fd60dd42a7855305ba14442308f9108564ca43fd89be95f33dc414a87cf1751254e1888af91f6e18cc4618a750a2e254a57cc31115f246a441b8f710926258c3f9912d14112be65178a4b0672413c488c84f0e4252ea2a6c54d0b5e14bc839454d80be153457c86c909360c4427483ef205616bc0bc8bc1177608c43798c4112222ba4583c34115ff025c6dd8d5505ea443492d866c95f31b2424d86f314f6281c94e883d0ef21b2424d86f313a3281c4c08a1c8a9b017c18884e913a22be429e88c30a992bf62f485ef0cd515362748c191882144c231854d0fe21ecc3de873b21de323c574800d21ba18e40d781fc95f3274402f849b09ee1b24815832f02f21abc15592b506c2043402dc05b014e204c25a49d1862229ec28a91dd10821c8488749a3871643724c2c51512f3153c39091ee92db1a8c5894839907246923d8c6ed0d72452483d4033973e2f34a1b838f0f6a1ec42d987cd21e600cc15280ef15f9254e8b8907a881f103c335493f83222d5249acee7086d2456306946691230cd4a64475385ce01ba02fc6c900022244355875324c6017c17a81790f720cfc74e405f8d922244355926304f2440c3a9823100020c44274817900be2f0c6268a6918060ce409f852125ce03bc1968b1e80bf371c73f87d3054a0d8402f47d3862226ac288891501de295c3e98bb2922b2be458383390a7a2452495c6b923d1245658788cb08c6305a04cc2df01311d4e364889104621aac0008c8102f229e4931827905e22f5c19482f5122a1ee419e8dba85e3317c28b8311066e04fc1788793065a1d4c89b489189ee1b24000831109d2126c118817911221bcc45e8c5d189a295c28e947e917b05e445e945f163d22f66e388bd118714545dd48bd81de2ca2448c6c9065e1abc93183610f720434152805f18011e9e00084e91902325c62f85af22be45f239ac4f70d92498c08682f500fa4cc474e46ff9f0e51e2374c87301de24ea325cbb317762f0a2e7ca3b08c6292226bc51f0a2a301a1d8c5c726fe10da123cbd506a229da000c5cf048e1f8c1c580010406335c68287e307161a3c2b885730d12192427a84f70d9e43c439a83b112f1091e29e853f09ae08c412380012542082439b42478c96135c1188001194213642e7852b0a061404104832b11fe091c37484b5129625ca374c24506c508ee87d823a8d9f0114448464b8002082495085cf09ae08c4325852f0e6d192e104820b139a48a2123c24720c108e611c82450bf1173e324800107b614f43d344d18bfe4dc44364001800213446568c2919a513460008649236254b4969442d8dd2089c1158d84800305e4000407d80fa10b40b381691acd10b66b6816b1c0501f66cb8e2f02ca3962000c42d0a06192c36b84f7021a) (ReplayFast.packedGroup 6 0x23a22aac0e109d615525a0c4671681301e6038bdd08d630aa603c467241100463198010980b3d4c2628e3498073bd49c88ef09803118ca5f44a78c12129a5e7c387076d2f1e27c889289531b0c254442b890618342154bbb874e1ef4848843f22f61a025dac32329e92ebe137863929b12eae31f942489df1aec19c944909de21224bcc6ab12f12e6686090c4960f1abc5834b199aa23ccc0a98dfa962b35147a081551bc9171635f9512835306a42e293c8937b078c19a89bc961f45dc85082ae960f192c3714aff8dde09f43548eee95f31ab436f49539fc60ed22f1c5bd12a646ea219c38b0b66244a119c3390fd21dbc0f182632886178c21982328edb1db480f4adf83320f324e7c6a129ed26d6350869f175d269640c93cc91cb239458f499d8d86068c19d90930d01266e16f90ce8b030cd42c0498b8c7a4f224c2ccb10dcd1f0e05787c321ed249e5a3846516a9236e67f89808a0b48b436388db124e141433c41098c020422277c49909dd0a8e1d382a292fb16cc40e497993561c124b6c4992449234e35188d292d31a844b649539ffe244a4a8d3290fa513be35484ee927f1b0c13f8826926f18e413793b6926b0cac4e7409d8a460272495c3392596415a490c71f10d9027635d8f66807b00f404e4911815a262a476c5e90bde1992472c27b16ed233634986e0918b25fc4be48c39236370a45ec86d23ba295a454c6af2065176e2ed89e10666277a2e7c341066e0cf4542458b911e143a123c06b00c612520b3c1671b2a38b40b28e5682cf091c6b581671ac90f5649b85ce83eb0f542c540e7a49e0c040fa80e7004d227e6528962910f23b4082896690ff1b64369869a907339246bd81691d3904a60949258902726d474c480d8dce1b8c35692808fef4d4c6028521189d1fbe2588df6824704740918e068fd73d8c71d84c51eb11f4e43f8eb68e6b1c3c39a47b587de0fcc24647b18c8a23723d3c51d0a2e2b323b8c51d0a2e31723a9c0c3242d1cd63dc91ab14f11c3e3dc834b06ae28b237fc6a10d3e1a8c58a46cf98462b346238b650e9a3162337c66f145e0d64552466f86a25422179ccd305e513d670a8ea9098a3aca277c27d06265132179c70505e613bc1f8813b238a31946418a6b26b62de2277c2f3238a2f1418a8e8e85e70bcc21784f507e21514223844d1f6e13ba2a9c8e51d1d13be21784ef23ea3adc41d914b0a9b146c5fe44f589ea3ada217c42f1d6d0bce2a982f28a93180c33742f38c1e1b3c2a485450a9a0fcc31b840b273e128c0f0813b05e61bfc5e38a27068a3a1237fc60f07e618dc251813b28ee29b4374cca51d090bce6328bc5190629ac56e86bb0dfe0bca367c54928e5192e174875289030ba41738480890f10dc36f4481890e120403745af80d6534a2a4c5490aa741242a2454989ea1524745454d8a8a522c1b1454989ea15141f9939f06c63a64652898689eb3a3c28b84f489ef035ca4144f58a3a0c545da44d988ee4de48e784418be207ec9db442f9d6a1524758441fa3fa44a21d8c5cb0761102e307903c85f7107c33542f181ce07cc4cd830e84d718d49db424782d205ac700422d8c7207b433341b587b64dea02fc3df07b619b2004d08309ee1b2427a800900be08b43558231036a341c3678ca11a0e0cb4112804712d6231428186e8836b08b419581b4845b126c02f800909ee1b2427a82470a7e08b437992a104e609bc8248225119a227c118887312d623144a880972a3d08b627a84f70012017c123831104de080c112889f001a26a411689ad19aa2672123c49b00be1b24000831109d231340da86f3046222f20dac05f000229a44d2800904ba13dc27a8bc304d62e6456d405f801213dc364805f036a091c35583290c16341c931912905f61b8432c87ee848f06d402f800909ee13d424d822500a614fc123853d0076123c32d8f9105fe3f42123c4f509ee00240da805f044a082400c852f07de07e41018fb725460034961842e836b017c195805f00121b24000831109d2126c379820904624a8445e8a57027a1cda02fc53f0012097427b86c909ea0c4402f82470d56182c68386cf194209cc1378275044a11041b19325008e204c25a888710ba21e41a181b4852b18dc490424780be002412e84f709ea0c4412392a104e609bc13a8203044a23344528363001a011c11687a906720a547bf813b096a217466a8874852b06d44e1424780be002427b84f5254209cc1378275044a2334992932706c64cac023814509690896139827500dd017e004805f25421b2411886ab000213a49318225048e327c1528e1906c21ee474182cb1d39091e88187d31b8d089613c8bd705e229e202fc00904ba0004188822518be2ecc52b834500bd089618880010012097411284e90a2a1a843d3864b21ea1ee2112cc9717aa29dc123805f852a416202dc337066a27c2004c53f00120cac02d40098012126c02f86c9062213a402d86f3044a314462786b314a22c4c35186f50e1e20dc6258f71211e0fa63e78c1a844b1b2424d86f32092102c1f48345044a14744bc44d78a3a4692112c345184608943e792b5109e2b34390875d012e505a1f4ca5913fa14741f4440b98c22c642d783e99072153a112cc2317e21f3c2318bce80b700240bc8361259a3a72019c6070a32118c455400980b60cac1b08225046a)) (q (ReplayFast.packedGroup 6 0x20dc7b8881129e61af45084111904226da050c3e10222028432a43e187c20284088870b0b2a24ca39ac73527360c8c8be91f717dd1cd635e8a5714760cfc8e045958d5e14c428185330dce1b2c36f844b05ce0acc07b86c717c2163c0118021076e06c41b087350b29195649980d50a62140c29a86e708962f84a8a83610caa24e650e8a3114c6296c2e98a7a87c3028408889330d5e14c428185330dce1b7c365844b05ce1b1c07b8023076e0f847f58cbd018226da499c6cb01f904460508110920f295c50189810f7122e643688371ee21a2241ad0451419044629a85310221208649889d913a9044601485030dce0444357859720ba0d8441087350fc60362410c9b71946082487147e3931a349a088ccad005214042818ca321c60c4410489b712262b3c09e8a7714ae28ec592861d14f2297c30393e88143028408842bb86c22752105c0290da64e3a050c5030a6a028406a836113aa258c74e40d994be1ee453b8a57291e28b2050c5330a6a140c298854720ba03f407d806b00c6008c00d83af014203f403180fb0036023c06c81170726140428180d5157e51441b282bb0052082c11c42bb805224c4499891f0fc60aec3d58bde8fc722e47418eb511ea25d48a5934e83a7074c4d047d9a0324ffa3b5cbfd08ca30b234bca3f08ca29322f3d0e3265a179a088c11113991a3e525846514791a261a293f08beb09f47d445ed8d1a2082088c5ed022117ce19193da8bdb140c65180290bca17a45674581949629844f98a1b0e9a29d2157cbcd055e2eda2b9ca3f0ae6296a088c501022216022f3c9310b23044ca0681148b03140c65141118a6a14c4299853702221ab42c8457394e20abc53d457194a6201c52c41118412140c99681110d8e18fc2ce8029078e22a419785390dc61a341b294508a7300a436c8596878f0f1c29c4111a65a0f1c4b894f1011e007c00d83b7022214e64988cd48a6f00a456744e3866220e2269cf6912a5049606f8124881b158461c43d7999633220f6c11b03d9069e31281a6836b15740da41a98c7e06a20fac40d03e90f4e18b8580849b1afc3ec421f815e1daa0f6c1bd1271069e19a8ffa834b2fac6578bec820703241ed8892801313cc00440cd801213f204ac1d9057d00a6669817909c6087c01487e3071603342ab855d0129033606690790ab217d40148697061a1a2434786e30dbe17b42b885e70ae60824335913120ba32c2066c4e30a06069204ac99f25e20252014c689049a1a3c2ab86e30dbe077c2ac8029106a138c2a385ed0bce07b412b80d5025e03dc977844b0036033426983d7018252641e984870772040c65f92f3274e32a40d34103930e33e465a810319ed0f5e2f685f50bce19aca9685d483db00a441a84e3120e082401484e3120e256c3478689049a155c36f85ed0ab2179c33592c9236200a441a84e30be60f5c08985390a6e482c0f6495b849a155c41a84e3265a14d40f6c68f0d121b7c2f6857306c207b444f8cc4849b41e4014c8350a0605f400a87e3071614d403b84e30d1e17b42f98689034a13ec27c855d005225dc9db8065049a0d8439a8cc4834b1a3c2f685710ae61a2436f856b0dc60f740d2875329b244c241ac4e3043f20d464c855712b61a2434786e325de112c10f4c9999323274667483589c6140c41a868f0d124ca44a5d3dd0dc5138e2af90fd0d121a3c3718561026617b42f393c102ea19aca96445580b2014c24b4257802a015407b422d84ae08b2227c4550c6e113c9bb866a89bb138c26e86f287ab0f544a5465f8cb2197a547ca8f0596330a1a6c353069a2cd263bc0a50969103e306840f0bf125d61e48c7689ef17c42f584f685f718d417d421d963615120cdc21d042e25d4806819a99e705e44984cf1a0c61512676c44f221915de2bb851b0a3a28f232ace850caa3822675c1691c79339e307863527ae030c4644ab19dda2ac47174cd5a2963352672c5030fa5328e7478ca31b8d338e7c6870099c33e442d74cdf883a1232053c0a729ca029261cc44d1871336e3069228916f272c45b4cd99d5236fc0aa8d289297252c5344cd78002020265eccbd1d1d33567538dc71af638648aa809b1d5532b61978cac99971b2427991d899931b2435584d300121b8a661c2d31dc532f6a578e4899773c8c6ee81551a812c6658c8cbd02b2055c68c4c9f9976327c0a881571b6532f66a181551bbd32ee72a8ddf02963cca656cafb1d1d32ae9c08ca0994705247244ca19d1e34c40a98dc6993f37ec73481491e6531f612b8c7c993710b47828ed7045e362a647c6c926d6139a488c5eb1e4922de71d8ef91e463c3c4888da88f83030445b93d6805f071401742c98f820b247124079818601e2644c1c1038e06ec75d4c85863e2522567c201042a17e2566cac9159a2b3c6578ac698fb079463e821a923738fc0a58dba9187246c461811d1b592c165828e8898fb47547fa82508f5b1eb463e4c8187921cb263ece81023e370a63bc3bf078a3d12632c6a3207530ee1c980fd14324b1ca054b059c8605246e04afb863e2bea4a4cb050a8e25248e548b783f610522aac5170aa906ce20881b285d701941754137826e13f22cace9b116e3a4c7398595190900ce191803295f70c541918afa986f147428b8b648a9b14742a64c2b80a6326a4cec27b05be2672474d0090bae) (ReplayFast.packedGroup 6 0x2c0c19091152096271a3e4c60f0d5e4174072808286270c4c3e48bfc91231ad45fb42e384460b8c4d3431384460c4a3e4cbfb17ea28dc378854d0b210c4e5568b45067620b474e82e3a5360d72133cf850e3e1f244484041968a099c189831716062ff4020922c84cf1af41a5827f272e0e8c41b826724de2ff2133c3a30f320d2c020922d1f322c0a020c51117ce0104581831307461ddc4c04041852222645fe86bd069609fc196859917f64114426884910a21ffc8488f850f4221dc18a8aad06ee0dd49cb81e50a0a099c17185a917f201045fb496d8ade1afc4b68846993b0ddc3cd87991f0a3dc48964c99885a3c12643c84b23c931de2888f9113110aae1558a4c98d3244412a4c39866652321d6c6a1075930b62ab89e4983f08e43354c1d8c1e17d2607c5ed1fcd2f9649b8bcd8ed611148544bc18d5a16f430a902c976f165c37149e58a522792592c27d01de4b9a567ccab19450286050832e93cb156402142a38d7e0a8a3a6ca0f149e29543a689e68557290415589e49167093c4594acb8d921abc37182a51289113e1c78a5a805300a422744dd805213723bac0290ee9197e014865e80f300a403c440f8052103a17dc02905f52afe0148ce6947700a467844f7805213da3e0c0290f8104a6014812890ff00a443f48a9805222a2501c0291d81136601484d892f700a44bd49e380524192205c029081508e6014823893b300a48e348ff805223fa4e9c02913a506ce01481b283fb00a40fe49b580523f5a459c02911651b3601486cc848300a412045978052165a162c029058926860149178933f00a45e042078052081a0e6c029039908c6014823092ff00a47bc49718052546a4a2c02924c50a0e0148282821b00a40864939805240c2467c02928152316014905a916b00a495a48218052515a40dc02928a51ff601493748fcb00a492947e3805250023e5c0291fa11dae014939e8e6b00a4824470f80523eda37fc029271d1bce01486f28dfb00a499146fb8052432a072c02901c9114e0148452854f00a415342a980520aa2354c02924ad1a6e0149254882b00a420a46978052496a347c0291a3519a60148ff08bf300a480a45f580523f7a041c0290105179e01485f88b2b00a434d40438a4e010a2c8c32324664532225c50b0cd10f1e0778d56808340942da881b0ffa01042bf42bb8c1a4a62088c029170a494c1b24107827a29da06cc349291d02762f585f10cc9010e29a804280c718e49c14043813a010c281806301b224dc4c38363020e32b449b82a10bb64a046938e85041219b2083c11124fe0e7494080230d9603da06cc5110a6214cc4c383611272036408390c10d1e3cf206cc70f01b1018e014850320ba010c031860f126e4a6429885330a020f1c7ef4063a0ba144429885330be63ac403181070d1e29da083c5950df5018e34b8a788087010c04e81070a0614c42998063126e0d8c6528d270b221f8a031c0d50222183c49b8363096a4cb4354807f014a418415680631189044607d80fd00461bf2083c5330a06010c49b905d0be9010e04e80430222140c0838bd5192e0ce409f92008223010c04e813d020f4cd429885331d62041c3b580d52295010e02181078a62140c2f34043813a035428182bb0a66140c99a8ea701aa010c1918547027a3ad47478eab1c322084088844b023a041c73f928110ae1f941338265001e41aa33ec31d0cfa19c433b94808dfb01ac1cb46fb8e6a1ee2374c357253d027629a809c8d071a0c126466f9b1a36041668d608cd300a44a242af8c1e0aba304c93706c912ee3048668855f2e144078194831f0d8c6528e9c8143183c0f2826f12fe3ec204ec5310052028486e809d031e140c29985010c1e4e7c94c8c87055e29ec5258987147a29bc51789f30cde1814a7f42af89762bec15744bb994a0d8c30784bb265a01fc83086a904360ae469344bb86c612ec2c884b48d534cb403f906128f512ee1b18ca5096a4abc693418f8052027405090dd0a2214042b8860f273e4a643748a5914f6281451e8a6f14c227cc63486a901de0e3c0c787cb09751ba601485030a024e7c2b885330beb00a41b294510d1a17b42cb82eb18ed16062c08a7a8ae3140c82e409d8052028428885030a6614044ec809d273e2bec2b882af147e278c4fd8a1f146a28dc1a785f48ae3181c307929921ba1bfc37d883d106e1f347b882af13420cbc1b18f2720f625c2157c32f06c61ba204ec02921ba1abc68082af273e0c8c44f809d133e28fa04ec09d034a337445a42af80521abc68090dd273e227c19182af136a233c424871f0dfa15c2467c8cf206a18bc4f749b594b6287451885d314c50abe44f83670c0e3a1450186e3055e1adc56589b49407112c94687e2855f1b9c2d982af027e38fa4dac9b5106e3dc481a88b5183d26d637d88070cee26d4a428c1c93b300a428085330a064174307939f1fbe4a641e3409d97b62aa404e8bdc9343281c52d8a7114c603bc1c784ba878f00a41b294510d1a1a4c2f6940b0dbe4a3417592410cb202941e3499f97ca2ffc6098b4f181e2fcc147914f100d2636014860f20ba020c5c249758c425344436497193de0d3c074495b81aa029c4984953805204bc883887e8477418401480bb047524ce82e841e91730be43c84811a086284232ad16f0f21165643688b907c3))) (q (q (ReplayFast.packedGroup 6 0x2fc2e385b3001e4db4324854707624d5c99d8117026600949aa83650dc61b6c9d5831104d210ac5488929151910ae1a08c9884d3247c42d833d0cde32640578acd1ba63224134847507923ce21c1c5b704e6171c241860d09f61b741f7950f0a4e0e0c1d892a50a1e1a5c06087fb1245109602389308087010c2b54273898252ac24188ed0a4e10ac0608425040a130c139888515661b9a261c483295623b4293842b0182109435784c70d26082426144c78dbe2f1c37044c38982120ca5588ed0a4e10ac0608fcd057d1096a55848311da149c215860d084a016400c8205244d1306a55848311da149c215860d084a15ac26080192586081400644c1a956120c293856b09f613e4112446f8c861c6a1f4c62b0346402a17dcd85059a359a16bc4f30101083610687c083bb077447c80c52a5d0776756856103ba1992141c4c7098238e2132cf57098638ca0f5c6a90229079e18a918c824b04945d6929b026f04dc5628125175a313c0f38b85162607ac6268a51064248cc91841eb83d631444d381e783d6314409b8ac504ca09741318c4d0c6a528c0928bad03d631444b5813704ca09745628263189a079c5898b5f0b6620142df8c4a83cf18d40f4860f0bce0c9c82e81e710bd09960f58c5116be0cc46278265107e210c3d08283189a18d430782d716260c84a1142d7824a2eb44b5889b20b90a0e3f4909103d631443628125175a2d7c1988c4f026e2b143b49289162616cc14283270d6a31249b78c4b27f6487c1414265989e04945d682650d6a44fc62441eb83d62942132c6b3162625a459d41eb83d609949478c4e84cb04dc5628359024a2eb435983230bf6212438f86f5138e25a435a8c4883d704945d681eb0e6a31343858137158a04945d69393063e508458941eb97d204dc562862f1836025c1f281eb189a119421d87bd29dd07ae3858125175a07ac58986af050a1c742a241eb983604dc562809706b204945d693a117d20f9409b8ac50c5e435441f88370f7a3dc421f903507421ea46254137826e2c4c0f58c5114a2099462782d717d2435441b8f7107d204dc5898265189e0b5c5f490d5106e3dc452881eb18a214f483e8c4285af0994627813714a207ac6288b13024a2eb40f78a03189a48c441b8f710dd22d7a132c125175a0cac09b8a5103d631445898b5f05be0c7c2cc8c4d04ca41120f5c1250e4a2eb209bc125175a2d7c1428327224a3144528905d02761abc4b5935b18861b240f5412596be04dc6288125189a41144248f8505ae21dc56242d796be04dc6288125189a411442687e90c4211bc58986af0d66079417d8c4f065a0b5c93c86450c7e312460d8c4b0b6a4ffc9438be885f704dc2a68c5085af2d7c09b8c51024a313482281e5109a1fa4848862108de2c4c359832d23a649e462482d718860fcc2828c1b22b6312a16bc46f162625ac364849b0cf104de5af8a51069209fc0928c4d08de2c4c35781370a7e310c04086c3020a116c16e82d70efa3e14a1a413788de2c4c18b878e824b1f3c628853f16be310c52887c9062e04dc2378b13020a04947144137826e16cc18887c90f9e314441d86b312d62d7c2c48c490dea4ea441f8ac50ffe479c17d483b92d61a7c2c48c48826f1f3c628863508de2c4c35786c50dbe1b8400481372492017c47688fe8f9f1f242a6c54d14a11f262378b130f1f4e64627474f80122b2a237c74f18a20ce45288f1f212a21442fd42fb8c1e09bc0f292b3126e11bc10d85cb05f64af23a7ca511e3e1e3c3bf8b5f23e214fc621471d8d9225122fdd04f183614f48b58c428a9b0d442a688370bf6425442887cf20fa306c29e8c428bf704fc8f5454d862e0e8c5af446f862e1acc528854118a21e2c562853d07e6310c83e88490e3e271c3d88c48874b18049ff43138d920a144a2411f86ca0c2a020c11f17fa01049cc8b028083047c5fe804125362e4a020c2ed023e2ff414880410a5225e208fc11f17fe05be29a8040823f2d1408f8b9304fe1af451b8041063a52142998bdc823f047c5fd8a37168a0d5c020816f062620dc7b887cf206a2f745fc847b0b7e19b2189d17d17cd0b8e1ab86bd0d460c8416f939b0dea17448088265a87a21420b7c11f17f605bc1378aac82df09745a2870b044618bc1b28b8516060c84856411f946e2d1437488490e3e047c9188b02823f28dc5a286e910921c7c08f8b930646271c448411f946e2d1437488af109101065fa804117fe0b8c5568a3702de047c3928b92823f2c0c32186c505da3c7c84a884304ca1aac4bc871b0a22047a132cbfd0a9a46920b7ca370c861abc9d3811f0a2248b42a6411f86b62e4c5a28315286a1e4c39086c5216e49f42a7404197ea047c0b78041172505be307870b02bf07a451d411f82f20c4c2888a37068a2fd43858bfb27e20a6c4248c070e3e45345fe8619007a2e4c0f4811f063e2c0c5c287e306c9047e9c98aad0a02268201ec34527e221443d0884f0eba21243a78f850536119c2378315027e1c741d28c9d06ea05bc0af8265023e00f2189ca37068a0c4c3558d0717f64fc44248f85245a324c581832b1e3e2e4a189ca37068a2fd43858bfd0a9a0c8c418883b12ea3a645c98bfb05ee28ec5f385fb0d424e745a242e386261f241718bfc8f930c4c51b89a704460d745a2892f0b122fdc36286350f92) (ReplayFast.packedGroup 6 0x234321804f0a822914311864910360f544a780a114d50236509804f14da1884821884b0ef206445368a130222289c0e785450d92013c310904310923e1418a833f232e126c09d827f0d7a21cc33c93690a222264535832d1f1e023409241cf8222284c0278a6d0c42410c4248f85144e0c5484481e110ee27ac3f183f30f621864532873114d50446509804f14da1884821884b0ef204440c8ca0113020492088c19113d6284c0278a6d0c42410c424871f0d5e0a1482e871d0a1a15148de811114d615dc8a64191809e29b43108a130446098c1b288b103d9057e29f8080814318648e9850129d10236027901310923e144268a390a4218643108649104647a43d789eb03ca1f8c1778a4507aa178439d840314c9014629183d2809f05e4534860f00a229b431a88730b1229942b6815f14ba1504522804f14ce1afc314808d14d6341c94d9399251e14045138a01024a28e42f386ef0d4e09f424c83e50c0a0784400408d80a229b453489a70c1e18d40508abf011a25fc387835c81430c8c0af8a5d00a229b45348541148a05e40278a6710e61624532860f0c6a028433285b3108e200c0c8871f19b6087c40340a186461bc40af8a5d00a229b43628a690a8229140bc804f14ce0e9c4d3863527223a1c0c88cd901421c3c19385af0df90286050835c8323269c30786350a0217d43b5835c809f150430787a90b7e264c7fc9299039e09d41e7893d009e1b2c0fc81fb1941057e028853f14d90146534860f0e160b040af805114d6289c0c88a01054229943988a128583014453586c909360b0415086f314ca284c3988a26858301445358a01024a45f441e87791302284a0c8ca2714d61a8c0c88a1280a3183c38586ab0b32004494d805106220cb45338a27140215bc35c81250582297436483d70012126c2cb86df0b663f82160c49909de2bfc52294c713d50a5e0f78a02843f1444683857683db2e1450040b1816236440298fcd1af502c602a805304ae357416080b104ae35740238d6703da012417d88971b0a1d2c3b28fb51afe083c102821e852b0dbc002421f800a0dbc6c940b180aa0054148821f1afe02c41078d93052e1392058c291002e087c6bf81ed0092011c17d8d85037a359c08d804b1b3e04ac689802b052a357444b82970e92364c101800501620c6c1e083bb1b564e146cd42ad80a6016424b803a843f0a4410f41ed83da015402982ad1aba0a6414b8d7f1b26083c160cd1302aa36a49888d7a855b07b414ac291293507b60238d670092361415682950f0e07b214ac04b1b3e368c1de8049008e0bec42a8d67098a369c6c281bd023604ac8358d7b0abe23c4234847108da239c47d829511c50ab60238d670096367c2628da7097e015402c82c0843f015400a85a481ff09dc00240dd8d3632f2002c0051cfd02d62ce8457248100be1568594800b05e40028e21085600bc787814b1ca239fc002809b1c4100be01780051c42011c274855b13c9026e06e9188800b001473f402f8aae3c32002c55b0a8e15840028f0f0abe3c3404d8dd7005e03fc7838f0b1ca214c410f8041016a104c9ab421f87f20ffc48e8d3c81ff3c2c1e4811d1ca2034c07f84ab09be4b941be89431e124d1405a402f9e16394401780b5829e34f2017c4c51e12394407f80bf268a362c05a8943005e0fe41fd93351e0d00be2628f09097e0f2408e812d007e1f0c2188fff1e0e12ac10f88591e2200bc762839103963bf415992e8872300fc08e803119010e1600f838512ed087e03681b7075e0dec484409b800a39440a58f0e800b026c2ad8f0f000a13046eb40058a66156c787809b1b160e440028f070ac23c2c2a393291e1a316c69e83ff043e3c242988ffe813702e434d8d3d04b2026c6eb4391a5da375c2ad8f0f095a157c786400587164bb400294e70aca2702002d2ed1bae001434d8d3d013705542ad8f0e800b158478592ed1bae130c24183c30a8e02d423987c70f8a1e8c1c880050ece026a261c43126be156c78784c182aa026e69e809b1f79120e1fc83fd266e34f2223c4471ffd11d690c8025270910ae06a8dd68137026c2b08f0a813701ac2a381271c4204d4786812d1bae04cc08b8d8b016a0f242158f0911ee131404d89430ab64cdc78783f9076110ae7868dd7085612b4a738f0f08424832215c3c9016a3bf471083c71d8a10ac46c820f1dfd10ae3a087e709e10f1e067922b05321cfa1d8c4ad043d0e0e30588c48577122c46442aba85a396a139cc61206a3162134c78d05d50586139848307061b440b085270ad505862db82730a6a0e0c34886c90da21b4c35b86930b8e120c15d800f26da02fc1d88437022e04b4631869b010e120c30686490a8e0fbca8785330a4e53e42cf933b027600949aa893709822cb41b291670622083c0b0858104d210ac548416182c2148c1b283c705561d3452d43c784d210ac544416186ca02140b087551086201c4f6826915190ec62db80bf103d0e0e298852709b2183424185350706543c1f785b70d360aec419856b017e09cc2e585c7126e521c1d8935726760154099802526aa130458383650dc61b6c9d5847506220f1c26189dd013227d2261c33b19310f1e50e8a0d141e277c4fb8343078d130632c897a88eb120c15d8273070615ac2db8937290e183429a950f07160fbc34d883318c6)) (q (ReplayFast.packedGroup 6 0x5c00a80b110dd0066024855f0aae00540298013003201642638f7d04ae14341cd89770e6d0126024850300aa014c0ba80150ad5012600b805500a6015c02c80490a6a4caa024c017009203de299886a8093005c0238871084e21f4437804926da220ca7984db0759012600b886f04ae011c438842710fa00540298013011e21a429084650906156c4b940478a62005c027842710fa095c61580150a7e1c4c01d80010a7a140c4358467160901166728ca2802b01540298175002a004c0248145008e03dc022855d0a661392024c0f7008a109c02980590a6612441f7861708d9011e07b8529008b03dc29a80f70a62005c07f885d008e0124022842d01f103fe0238049008a094412e80f70a6a14c407cc01700aa015c0298059265621c435d80f9110617fc230846881f3005c213887c81ef109c0298059092a115400b887d0fca03fa028cacf0fa5011e213805100a6016424a8047002a004c0a2830508aa11341e040518806011c02a80150026051417c855901ee1f4a023c0470ac230ac023c0510ab2004c028907501f2066c00b842700a6012400a8045008e015c02c849508aa438c65e930b216a3ad43f2812304ee2f7a028c25716da096c104819b01f2080400b8427009201141b0896110fa219c441886f00a2217207cc0f900aa005491680f7055503e60cd8055002a03e412d861905562db41008fdb00f10aae009907521c5096e0a68695083a4bc20cdc19b0662005c02a805300ae01649958017084e21f49f888490e3e417443092310e52220a0cdc017084e096c43e80ff81fe217200bc05500a60aac0bb8045008e10942778931055a1c5c38c84c100a6004c00b80570a160be438786f3011e066a277c05500a60aac0bb8045008e1e42212c4c1055a096c029842713750ab626080530556109c02c84250a0600ec1568495089a1c3a260c05500a60aac0bb80150026011402384c089cb109c02980590ad6237c24844c78aae095c5b6936d25e10aae20180150026011402382ab0983051449842ab8556155c2018045008e13044a889308983100c022804711721096201842485570aac201804b008e452a155c403008a011c49884c10806109c0298015002601140238059028a140c298853310260be41558995098e1c1c24842ab802a004c0a28403098201140238503055513062608531132a148c4b344c18a221304263936d0806015402980150026023c07b8b6c898f100c2138053002a004c0228047028a14c4299894d131e4db4047892f08ca1dcc17c89d6898314442138053002a004c02c85330922130446f81448983109c0298059092214b43458f908907012c0238c051eb902c602580450a463d7c0588f58884f100c213443b84623f9a213c43b00aa014c00a8013008a011c28184c10a6614c40a2848302c2023c213881305f203dc650442780961ea44358871084e21e2155c81306460aaa241c4830a4a148c26081611259130624184c10a3a130e2918124898310ec24fc5031d6d10ee260848300aa014c022804700ae0164263843b265626b4261849f128d130e260843b098e05844d6449f8a4a127c72d443b808a011c21d84c30969127e02380450a62014c009801900b2155c2938257072e023c49d8d7512ca12bc443849e8877120c431843b09b7148c437443b890610ec42e903f10921c7c8d284da89bf417443044c78986131c241851d098201540298045008e015c02c84b5265641ec424871f09ae136e5c58861054221d2263c04b008a011c26184b50f5221e2261c4c108760d92260c05500a601140238535098205dc4988635002a004c2868c1d028913064d3853518560cc424180550092011c43191c51cee386444582cd0fea1e140068874892f150443544838906012c24b87a913861304261850d0a06240426384d98c6a3072263c883067a26a44ed803b0c4e118460b85171305130e0228483092e220c0238c2b126113062418883092e30ac00a8013008a011c0a284b508760d7224bc05500a605d424184970276220c299895d0a6214d44ca89db0c5a1d7c48044978906109444144839a0e004c02985290a5630ac0478257139911ce31a85e688db14a467144698c422daa141c5fd22390996141826488770794137863921f108e611c836484b70d6c12d4425808a109212dc25b11762082215c63918d10ca631c8328816310d4058440380aa014c0ba40ff8c92014c02b822304c603fa1f4c6c523b1038e0718957028908de04b823687af4fd48b243c187d60f021e9c6af050e16521e0c61b0bcd0ef628e8323209a45321ddc6c104c63af41f490090bb226921c8c6350f9508de72782370c460f94232843a86fb07941378fb12416429a1b8c21124821b7a194c60f126e4acc3b5826f1ff23f0c1ee882a86370e9c79d42fb8ab630b2177c1c70396193a160c345167d0ac619b88be843f0cf41998a2c8147028c38041ed84f21c720e7c315027e50d43ab8ce883232234379411186522f82046c6fb09b64652027c87302f20234027853f01020444513819114021b14509902f13d6266c94d8a6a83231b1435786f3111a142c27f88e10562116a088c1112732023429f8a13039e2972088c08d0a7e297450981110b66064435581cf824a174c5354191811a1b1402780810dbd0446500804f14260b7c1b889eb062a) (ReplayFast.packedGroup 6 0x164c0f583711c6e3d541d383e88143190c05043e99442041459841af8b6616fc2a580e8831f1bc45798afb0df220f43bf91f1166100d64f083e9154e06bc1b1843d152e110c01a8179031d00d61f48aa726da2a5433d8aa327e21194300884d1e7a1fa42ac855d27fe3df401a8a9e88870fa4553843d152e06bc552904f10921c7c226844302c22a548888a9888872a5c82788490e3e110a226c43d152e0fa455381af13c2413c424871f06c62a742268aa308ce063c8518f3c889b2a9454c929d24c229f41508a9e88872274551443d93c20fa4553853d15361aec0d78533153a1c44425909d1532466c54243e986ba14d454e853f15360fa44d38aa3010220b474b84eb153110de5e9851522e50fa62e789e087cf0c7c18a89f887af035411880fd01f6139c035913487033a5c2568dba8643246c74c43199c7e05246dd41af994a06ba119c0e502f907b600383d71721001e1908bf306322aac1a1806904c6001c5f886210c9208cc22a864f271a07b45f585bd17da0eec5a14319800e2fc4034832117e619241f383810bb24e345f581e507ae2e4419c81ed0b7a2fb481a88491f0a22b418c8b0087cf01a4190845517e50e061c083d7800e4a6c5f8438186422fcc0038bf100d22e4411994c30c32079489e812508ce1f8c5ed400780d20c845f98621000e2c0491888371ee2410c5a1400796860c845f98007172201a4822884f0eba28d41c08be7282a2a021c1c2850d5e1c72190c0690a7e02041908bf107d220b45f38a35251a2d0c196c1051c310c8619085470de205e42978014864314d40924275905a3ac20d2c3f10ad5060604b862b074e211c21e843f0b6611842f091a10cd901a60348bed168609d455581a506422f6c0c0816f8a7e05ba0c0c33b03460f9c1d388091016426c391818114690c862a081a580d22fb413a8aab0c562fcc35c83432022212c3bf832d00d209d45558bf306422fc40038b9106861ad419181a4865b2c043398b4286432fbc13a8aab17e601a45f686b90b320c841968b0086431664188870306562e4213ac27517e22fbc13ec639014109d65f7863904ea2f9c13e8b0116860c845c8806917da07944f1876b17b60f8c3148a3523e20b8c3c08bf306b62eea190c2df064210dc51a427d946a09f45c882751686073c5f3427d97de09f41eb8bf10c1623441c1850702210f5e5f7827d17e609d45f38a35068a01a45f686270d7e18e41919277034a0974997427d86b6269a13acbef04ea09f45f883818d5e14fc38e8bf3050a001c5c8427d8e9e166213ac27516022fbc51a8b4305c62fc494d870b06c22f92034c06917dd09d629f8bf280d309f45f9853504fa2fcc4d3833100222fc43d4933521ba2fac2df8275172201a4580860323be4acc55540698f521b1c2df86af1a021b8426a80691f3e0ba445242758f5216fc319860f183a528c94c844304ea525213ec01117e218cc3d4827d17222d0c19f86bd266a43745f586030d3e183c39a819517b62c04316857c84fb00445f88007800e2fbc226846917d503fe3a880ff2945001e003884904f9001e18b83391f0a1c7c00391eb138e2c0409d8beb07ae4fb4150916507022fbca4b886c88ab20547b8827da08a2d0a0f6c619122e2fbc310823303da2f9c35d831504fa0cb40bc8e8c83db2fbc3558a35062a188409f81ed125508ce2d9823317da1ae4313845517de16d45f585a704f911561198bed0c4e1ae4226845517e21664196827c88ab0ce418b81a4846711545f5823317de0044236423388aa2fac119846d97e211a63988b42846711545f585fd0ada1b1c2d9833904662aac31f85ab1686067435e932110961dfc7d18505160108ce363833903c6098c5a19321109a2114119863d17b511563638bc0889b11344248339206a2fb436393a2889b0ce47c2844d17e2001c1508b00889b4e645808f1f14690c6619685a884fb2c0413e8319290228d221bc33706ea001c3cd4267862e0cd413182670f360dda133c31704cd10b648883a9121d109e1b28934884b098c00240e38a6a013a009c01301c50f4e00983d285f7004c17d41dd80260772021c01300850abe00982ae8807004c4f243f1802630b2081c01302050eb60098b068753004c1d440e78026039a1cdc0130b150c96009848085e7004c24342f18026192a15ac01305e50ab600982f0844b004c11240cb8026032a155c01313210a1e00982b484ef004c3cb419f8026067a12dc013086d095e0098678832b004c0ca419b802616220c8c013114105ee009848482ef004c34c414580262252091c013050d03fe009889281f3004c98b40f78026223a058c013093901be009888880b3004c43d4057802605ea02ac0130945014e00983f0804f004c0134047802601ba00cc0470c1a18d44d382f70031012e35786cc8093004c446404780261b140c8403b866a0ccc543401987de179a00bc4671155005628e8eb68027005c02a8053003205dc00a8013009600ec281852b04ae023c8714017802e220c0258049008e005c00c804f0a3a21c4213887d00aa014c02b8059265612e4281831d064a137c433404b808e005c00c804f084e21f402a805302ee21c400a804b2a5621e42a0886b08ce0e9c7524049808e005c00c804f0a3a109c43e8871002a00ec040848308ce125a00cc0170092155c00c888301ee)))) (q (q (q (ReplayFast.packedGroup 6 0x89699b840082a3058414340cb82a2032c103c4f909f60892065c20702a2032c49186dd0ef5081e2af815083af12b4a6a41518a66075c2888d0702c214c4a6b89890a6a12642918521169a30345f18c190d7a04142b686a50c5a228c103875f10962c240a8909d0d5e133c6808260840f1bb435e88651f59075e0b082870a22341c0fa86392772075a0fac00d21ba4cbc25381f5040d075e2e382bb0dce203c0eb85a71961075e2e382bb0dce003486e8161072e008c2dc81d702660e020ebc00d0b8e1b9c0eb8145034a4f0455042bb89f613e42ae8225154109860b0853100820e9c6088c090c0614d41308c12850f149429181ec819713e427d8287044a183c15d838d2242157c2ae850b0cda244434b87fb01950e362af855709f613e411288e10462073436894b10a1d0e1607b86f2857718e495982bb04b50dfe11294a284d713ec27c82250aba09aa1bdc5b507550d2e1a5827f0d7a2202190c499099213a425684ab1be209046f643198d8a2be2172c38f071a1d8a170c36306410b36217856b009d0b262988040858b1a1484042bd814a18dc34742598712009a125c4a10711079e34688cc80d71abc03541c78dde24fa0e1c33b0775046e08d83c6837b0c6474241b789023a620d6c2ed1731039e17b80e6829311740a4419f80ba2d2a0c3c33703cd054e2b1824a81cf0c1407341498176274a0a3c537057904665478ab0821717b43468693033e1b82033c2c900cd03c650d8523141d036e6688b8c81a72a442918a88819f39640a48de4816735140a98de480bb1a6c02e40ab86fe0e12039c8b319d9019e77582c91c5a0b3478b405d92be3304485404d8d92002437140459a72051c6e8403f85d605d201cce8f007202a401f8d93015e02ac0568f2f1a863bfc2b0804d008a414c2064045808a0b12026c65b12e20116208897a807f1a6c01c8d430166333479740398072151c8384039809a00e402e8f31008a38a42628f2d097e0f241e280728073013402e80451d1e3cc471480670072377c08c802d007e033c78983c71d964cfc58c8205000a071c39640cf80722a4c99f8b18809b017479880451c5200e46ef80cf0232013406980db036e042c27687e10e7a03c414893431d1d042e0698e8f00ba3cc401c8ddf095a3ccc2ad946f0a06070a06dc04d00ba3cc40228e290072377c08c802d007e4d3a069c04d00ba3cc40228e290072377c08c802d007e4d3c789805d1e62011471480391bbe04640de8f2928b213b43ef87e10e861cf444b82e12371013602e8f31008a38a401c8ddf019e046402683c9078a0f2c1df84871e5e3ca479a8f2d00a20ea478980d302161d2c3c480db0b360b9206dd31f0836105c58c40d3808a38a416681871dc901ce2238f2e80cf017479880451c52131479684bf00720904a2c405da44641c201cce8f00722414797403981b63a3c24a8e5504b202a406280b9017e00146c98d430056112479883c9092e10c421a8f2d1ffe3ca401c87450e664c6201cc0db092a395412c80a91d1e031400280b91b2602fc6a1802b08923cc41e484970862019c21a8f2d075e00940228e2902ca0194069803900ba4c140398223035a3b9202ece8f04b202fc6a180db092a395405480c5000a02e46c9802b08923cc41e48497086210d47968fff1e520ff403383af06f6011471481650e721e8c02e849109d6013a24bc0451c520594069931b0e721d1c3959315039206ec7968f351f9e3b92224ce8f04b2019c06d844884b309647474495a5da3a3a06dce8f249a008c00d80db25d21b241e944918ab6053c7994447888e3ca2120cfff1faa3dd490a92ad1315070e5778e54808b070c04d80448387011406a8ddf1caa327c57780bf0e4d06f678981c3037a3b2a022c0d50089072e06a8ca2837b3c4c0de81c703963b9477f82411e69121e1df83c51e5a0dfc794448580120f6c2b488d484834864011824089070acc1c944498abe235220cc0c3008d061e1bf844908324cf42d18187164e179a240cdbb02ae3a12236c119005a00fc1df8ca688d3035497b84b488ab1aac5db444d868a110e19e8b7a887b142c37943e98de60d820dcc1b9020a0e9c34143cf8c021f6488843ad8d921b82066c1350abe0332179c6411271065638781948193100c064856a8287050c01342a7847a4f22125c567080506be13781e528f906a650c92e90085028665880a0831f0fac4d041378b8e12ea050c2eb25561244099856a80d70eb403582f280671504362803301d206a429f80a10d5a215c2de91bb0b8639047ff90a5054e163a050c53502f204dc32185350a7e00cc07486c50e3602844c985bf0f5208f412586670cda4c4c1e78113075e4fbc49840a187f2028209bc535006603a41fc804f144228a4231817920a202840088a2e814322fc84c4033826e14fc5d0803301422ef2019c53f0a6a00cc5dc41378d7e063c0d786af0d561ab429a8af5178a04dc5df88c70a3e126435841af897e164c36281eb06e206bc1d38e330a6a013c0828b34835f14d45d1418f897e1b142a38443031e1abc0f581af07d24a120d7c6af0a8e12fc1fc8463035e10f437086df0b5e492427e418f888602840c781af2565110e1fc854701421b1445f848d087a1abc221818f975228843038519031d110e25f85930a960e9c2d98f55076a08444c2443d897e) (ReplayFast.packedGroup 6 0x2760658b691f360272065cb610262032c57b8b80819700f45bf8d07142a14ac5a4813100222df435f851116c213ac065891916ae15045c1413196e6040e50a803d16fe011c29a8b82807b00f45c186490a6a15045b98b5708ce040c3559103091a09d2081c03d170614d45b9853f16d22e0421b8b60816314fc5b4403d807a2e0405886a116c100f601e913d16e502c608180b1106d040e918949d15da14745b9853116d24f645c084bd29e6212438f89cf16c100f601e80b19ee21a2450a409d8a7a2d5a01ec09d106e45345c08a15007a4a6c59b409d8a2e2d82024c53f17060d140bc86c90d56126c38e8e9d0d560d8417a83e90b322bb461d93c716c1011e33d8b81008e14cc5ab40478c1e05845a485250a622da430380492892011c42480871f0a1c7c86a8aed013a2a3431c876b126e09bc0d7844529663fe47dc409d82ba0abc59b404986620d645f28a8c808f0f943079449109a1ecc3b787bd2122101c230893725322a340c08b7c8087011c02182850cda012436886dd087501261c18047008624447f78285061a0694357844b0205010e0248285008e010c186809d03ee082c15f4043809202c494a80470d5e4ca4021921b27ba1b2c22d81e90cb20ad40c88fee81630a1435786c90b2a02c40e6894a8093012409881451fde1abc2254145860a269a098c28502623f12024c2851f8a0124098c1f7061901261428fc5009207dc7f74049809204c4364836504e201aa098c049050a3f9c357849b028901261428fe702621abc02481458daa1652098c047034a040e2818179056902f622280bd118a0af2079c0490b29011e02382e90e121b2c02382e90e1203cc32b898c808f011c2e6810305ce1b9a023c2850d5e1c740a282850d5e054402384790261054614286af08fa04c602485950d8a1512081c2850d5e04c47f381030daa1b742ca890f0a160c32098c285026205440c2409583be02520a8c15104ed061611882850daa0afc33a86d10d8a2e14487880f06ca538c0da825482a3076c0ea40dd81ba24c2086c25b0cd903fe34d893081f3035447040e18c7207d201fc133007d034e41e87cd01c1032e24c882f074e13ac85840c7801e1b9a05cc14f02963462022c82d01fa3c049a580f902f2011417d8b18808b4f0401f8f0102f24d2c0ba80f901720884065832f03d21b9c9b5933f008a034c08686e30d8e53c430a821b0f5603fc1b280c681ff0cbc0f480b902f231f412a8cb70bde53e2069c179008a4dac37380b90d5a53c40698c7d1f9632dc07f40d386ca001465d836d1629031e64d811901a622da022c0c721d2011207fc58512aa53e2065c6ab0dc61b9c36385290d561d847be94f08153094499c8252810b2c2c5a88c211846319461240838c1a10a2033c1d728e101162ad8d07001e011437186af035201bc0b0936b101a019c2878afd07ee0314047895e80cf4cdca388065880207b2022c00f0dce14c43628c630d0e16fc2e3936b0bda156c683806f02c20194041804515fa4d5c28781d30f1a4d7c2158067010a2a22041c1ed2502156c0548225010502a657d89ab0071019600786e70b8e0584940855b1a0e01bc03281a928e1020e304945080cb003c37385c702c24a04037855b008a2bf49ab9470808b003c9e0812d0bda3f9c10182c2801f14cc007403187924d3a007c2fb001e032c03781610a62151c01880650916031405f866d0b7e01140c4887f0a16257a022c0c5154219b436c86d31f0616fc9208911017202fc21580450106142c43f818528f9020e4dc819f18aa351c21a8ab515520e3c55d40458a7202e405f80c5015202141348d3b010601147264083837608a46d28d9d1ab611b46b240319f9a003e065806f02c214c40d2848b091211ec201800f0b7e173436c86d30cba195c3319241228225c4018938901ca020c1168813290e02147598cd91c2a13144f44031834a122c007865702c225c420180cb16d9003e0d2848b09120bc4065800f00620694245865b02c225c433080ff03d226d207fc4031a0e0cbc1e84031819606942458403001e196c0b0897116d9003e0d28403001e4e24037805c801f032c201800f02a203fa007c06f02c200b4018800f1bd24cd43d441518a624a3207fc40300de3d94201806f01fe07240e281bf1d8619d476940ff80de100c0b0854711863acc4a08e7d1af20f2c056934f0e5a13d499a89968197032c0d2848b09120bc41c940cb825e0e4c10582e7028a0e02037c161050e05443d483a10b7e032c2888d070a6a3184037866d08f6308c316826080df05444c9820703a2032c2888d070a6a31843d483a101fe14cc611862d04c20694062813300dd03fe0a882070c6616fc27c80fe840f054431985bf0dce13ec27c837e82a3032c2888d0702a2081c29a8c60840f14cc2888d070196054462c8531188e308c4be8273057619b410386e684e70aec2888d070a62032c0a88c4718b21afc0b081ed08c211ec61183e5074e18a429a82a3087216cc3dd87bd0dce4274804884d09d21a0413984cd05a62d92037c51100de096c1c0d3c10cd90aee0a880cb0a22341c29a8c610a66308c62c86270a62311c1d3826102c207b41f28b650d9e0cfc45187f9109a06743de843f012210ac13881db1f9a01ba130c161019607b41f285111a0e14c4623846108721ef45b2884d1145)) (q (ReplayFast.packedGroup 6 0xe742bc819280bf23846fd8c9f0092083c7688291041200140e0932d1b5202b401680bf011e007c095821527f23d3c06683db00be0f7c55b89c51eca16342bd8c53181603ac17240cd91c2033464f429987720e5c7a783c507861152148c291053200fc79144559ebe12147b140498092257a20ccfab042e532c96894a307ba106203fc1ef00fd112e06a8e5a84b7019c092410d821a096c89486e688930d844cf8364888f145c0f642578a12095a0a2c6eb2359001e0038144810b001c04240db800e036a21dc00718ed10e60038572886b001c2f94107800e041a218c007130d10ae0038c8c8853001c61b4427800e300220dc00715f506b600381ac882f001c3b8440d800e1fda203c0070f4d100e00389888803001c4df43fd800e25621f4c0072a290f9600394fc87ab001ca7043cb800e4f821e3c00721810f060038c74877f001c5c343bb800e2cf21d4c00716dd0e6e0038ae48727001c530438f800e2b521c6c00714950e060038b1086ff001c4f9437b800e286a1a1c00718fd0cbe0038bbc8657001c594430d800e3182184c00714b10b4e0038b78858b001c59042c1800e31ea15ec00719050aee0038a7a856b001c54842b1800e2d6a14bc00717190a360038bc48507001c517427d800e29d213bc007186909d60038adc84e7001c53b4271800e2b02134c00715d109860038c6e84bf001c5ec4255800e31aa129c007171109460038c8a847f001c61e4233800e2b9a116c007188108a60038c18844b001c64b421f800e2f52105c0071921081e0038a0483eb001c29741f3800e2f8a0f8c007182907ae0038a3c83bf001c5a641db800e2e720ebc00714dd07560038ae083a7001c5e541d1800e2d920ddc00718b906d61758cb1091d06a6003832e8307001c5118a2f145a28846638a2481e3001c078405780ae07cc1cd830f07ea0fdc0c0c28d004d05de34a823307a105966cb80af1e790196033806481a7034c8d44155800e3752088c05d1cb503ee9c4935f0ad5039e11183651e820d0c0dd40b9800e06a492686af0cd1024e02e8092814734740b28d20813f052c62d809d9b5e05946ae4049817236cc0aa8d20803b19041e04013813a1a52008c2a50bd9001e008913d02f24e6408880a3036a1aac0098545251e039c362848d03d64a6c0c18979119e1444281809f129222fc024800708c611ac6104013a27a4e6435581790222028c38e86c901f60074004801308aa0bf40bb401d8d5606d489e92870b320602009c0fb27321b24355871d09360444051800908aa15d400e801302ef1b24355913d02f212d446789991a4d03ee29f8361227a4e64355871d002205e408881b505ea0c0c14692870b32014c07d848d027a2c144a4846b278e07b2008d13d02ee04949cc80e70022166468386ab02f2028c0da854509fe1c74364800907ae115436f85b303a203bc8ab8dba83a32c8c7f08b1c82ef44f40da81770a8a07440bb913d036a4a3c24686ab02f24e6408886c503d60494467809f129203bc49d899921c507460e881770d564e640da81d30d8a142c28189d912f107460e88177227a06d4947848d0d5605e49cc8111024a151436281eb119e075c04f4177a27a06d4947848d0d5605e49cc80a30d9205dc0c081d5119e049458281d7a78e25220eac6ab0e3a14fc5d84181891a3a146428e9482ef44f4355871d014605dc17a908082ef44f429f8361058904460da913d02221aac362882d251e14fc0bb922d0a02060430586350336004494a947508e60dc427f90ed03e2092c1e94181891a0f5475841778222039c89e928f036a05da073c53f0d561b140f5928f036a182c4d3863503360044683947506e2140446784ff049606040738472822306d40ea8111227a05e402786ab0b324a1c51f848d07aa146c7448eaf062a0c7c5188571140d0756088913d02f2028c0da86ab0b324a1c24683d51d123a5418f913d036a0f5402780a30a8a126c36483e9119627ec28d8c168223044489e8179014606d474e82f503a61aac38e41d3a27a1512088d13d02f2309c051c111037e14fc0888331036a1aac362882d134e4a3c0f580a30a06074c89e848d066207544d941d3a27a0cc44d38177891a0f5413a411186560cc40da913d03a61abc0eb8545037e0444364817683af1b1447541d5a27a0ac20e9c1b503a23e3c89e8599091a05e40e98b05029a0f544a48999063e33ac6b841d38d560cc446783090d8a06fa0e8c5030e09073610f87b8836b1294281913d02f215041f991bd084e06d20e4c6930daa3f9a0e3d1b700f1071624c86a5038d06fe12f8963066e0b020ddc341277506d61b1889f1d3900ee01d803506762cc2034c5190a2a01a20b6c793020a04fc0b6419f8f2244844ea41918a3a1be20c4c6b906f506162da82b724e60a0a0c1c3111eed027e4b98999013d06064d3827d06b9019e03394710fde3d320aec639183d05462e38557018d051602785170a3a296209cc033006904c62f88183047e086a081d0470271032e0a98cde805f1abc01740b18d5e0a942ca409d829a10745824049827e2c92023c0b1170600f45bf8a15008e02745c080cb00922da204eca15013a2cdc0818b73016220c45c140b1819602c204ec323142a040c5b980cb16d200f45bf8b610a2a46a441b88411ee21c8429f8b8323c2027454682971691) (ReplayFast.packedGroup 6 0x8cc02d89f1006a04f402b91210a3a3adc49289ca80b71b1423789a70a6a016c84040cf8b2e0132062d10d224226ca059ce9d016605440628135025a04cc0938f3f1bca033c78c8e2f02ae4cdc34d82051e82107421081651d9a3cf479b83c9095e046a062d3c102a102ce0a88d450166056474e8f41018a32e20a8c31102a23a7409981a1008a02cc159821683433a745498151852a3c620a4c1490475039e3c8923b1071038e5bd8b6716e210dc14b40e184521484186406b8d5e01ac37083db05e1034600382ba803b17dca50400f82c214c429a853301d6003c02081ed0eda28fa007c53301d614d4191806f0a622ed441b8f71003a298c52d800f14e203840a880e713e9003e8bb8b0f09d2003a00ec5310c5a407c4084019864600e2005c84701d5001e29a80d10d5a1b1400580190796001c3f4827306fe189402794c503d6184c00e80eb08ce194c2d9921d0b4e081c1848179187603bc9e382031b69007600580190796001c3f4827306fe1894a6281eb01a242443b7864107d60bcc00e8283034e26f40ce8091279609f407185b30ca6118422f8543074217141c940e38c2648742d381f703fa0f9c77f40d1801600641e580070fd21dbc139837f0c4a075c2fe84b70c9e194413e85b327f606740d382830a6a013ca62846703d60bcc075400781c6002c139800708ce0682003c7f10aa2151c0034019801600641ad854101a100661bd82830a7e1b14184827f0dde206c0f58643001609cc1c980810d86126429a804f09d61f440eb86ad0dbe16cc2de827d0a9603ac1f988dc801707bc29a804f0a7e066c2a087250726075c075837f06f60c2451581eb0032002c103899d04f907be87688b503d614d4027853f07260c242a080eb1456066c0eb41a18a8203aa0b1c5ff02c60682075c1ef01d629320f7c38d053a013c0f78a4117a620dc7b8883481d714fc1c6829d009e0c8c07541ef871a07bc14882a083df292414e8545053a013c1c68a410a2a290c0f78323053220f43e6819b134e291c01c8f6b05ee0e4451941ef83de29341c6829d009e290428a8a21141a30e429f8a42854314fc52641ef94420ce41c68323053a013c52081ef2352290c41b86bb25f90a765208a0d071a0c8c14e8a490d420d1c41b8f71208a14d4526429d948214c45218161146601bc1c686a12222126441e87cd053a031c27491770966268c523429d871a16cc2e39507148d0a4629881ef852214f402780070532210439088371ee241ec3f9906d0aa2285c4ef8a0d08ce118c0f7863f0f721f2c5054299864646a44e38a53234622f415089fc8523013c191829110923e1438f91a914460ce48f5813b093610ec1a58a0e85231c2c4b18323209e0a44350853d144243d450642918a7a29020aec9a70c1a0fbc0ae41e389ae412c88a41db8b920e5448641c5a24e4c0c33441b98a36111a0c9c56d0389048618b862f0242056c41b86710ded060e0bc8e8a80b3003c36e82e709f230a402c866c82d733bc889412183c60d3c317908c802f17fc00b40d18a7e14d4003804f0d8a03441c2843501d6048445e827306120e4c10384670aa9048641e88410ef21c842a88467120d03ae1c68a41222e290a068c535000e013c2188183024203440758333071a2904a0e8a4282431ee41398a5714be0734a0e40eb886214d40bc8007009e034423383331d0a3adc75881a90a0613fc215802f1a4d03465078a0d1422331c1bd409f84aa1ee41398233047e027c10540cd9e3236440b58e26815b20e4631807c80ff01fc890830e80f318e430781e5126e01e40d740698b661b7a006cb2f03b60c8c0348b9f03b600345cb9501138d00360348b9f03b602b457886a3114e0cfc8fd8b9b001a063414e87770ef23dc441e80cc815b2b7c0568069173e1af40ed80e901a2169c15085b3173617fc3188fa7075600d40ce825d0c8a079464a40d180d20cfc5cf40cd8dea174482140ad83b60c8c0348b9f171e02b407480cd173603445ca85310082407c425909d00d22e7c35e8b8f015a03a40668b9b01a22e542988041074e207450f85b3020a133427480c681a301a45cf81db0a3a41ec424871f234a201c57882a1172d03360348b9f0d7a34240ed85ff01d502b65c78069173e076c0568b9b01a22e54822851d1092033449040d183b617fc06888490e3e03ae4e781ec81a301a45cf901f059102b60ed832300d22e7c5c7862d0d7a076c05685bb172e1a7c2a440ad80d22e7c05686bd00d22e7c5c7862d0f520e84386884d0f7a1dac03183e3225502b60348b9f006a0d540568b9b00d22e7c0ed88ef03d9033619181da815b01a45cf803506aa2e3c31686bd03b618cc0568b952022212438f81ed24c254845cb40ad80d22e7c01a835506be16fc03780c70aae3d0204fc1a30c5606e2034c535172a14fc02081db00d22e6c21b81ec80d314fc02081db0c92066c5cb860303da01a49d7407b818a490a02fc05d08962db200dc04911c202fc047807b003e327c107805f0a1e02b400d851700ce157c206401b8092238464f820f017e023c00f807b00be143c056801b23120a1c99681ed0a361034184856114e6027c1fd8e5c815b1a2c1ce93eb2495017e02488e1017e023c00f932d0256327c1078209000a39a46fd8da91da200b405681c105220a6402f8f630242034439794710eca))) (q (q (ReplayFast.packedGroup 6 0x1504112405b80c2087c643909d00b5018612a81050d8601840dd8343082e47ca030d1e504aa06ec24c81050d86212c84e84cf0a661c2c12a823f00c20e9c1054061847e08948da884b213a06ec3638255020a08fc361849900da133c1d091bb0b6209442b686a500c101b6036825104aa09cc3dc81050376126411f819d015a178c105406d84e61ee419e8255037608fc352856d04e61ee40828499033a02b410586c300da0b6c3be8783104a1f6c376919b044a14d41a140ad874e18a4126406d8f7209ec19586af04f201b41128fc70a164172036c7b904f60cac357819d04e6095411f81bb0932041436191b50c5a212c3db877f09d20b6436382dd0dc5018613984990f72041436185f10c7e18ec1f2822523c60d6404b86ed1092213c412875d04f205cc09d93ce80b709cc3dc81bb04aa466c1a18533047e1dfc845819d213a04143618499051e064c267820b04a20e842d6403d84e609543dc81cf043d00ee14282be8007000c29f86c50e36190430e846f134e14d401e800523fa48dc02d807b0076018429a806d033e47d441c406d809e0e4c07582cd08ce0c8c28884d080c311bc5698e9d0682297a02dc6c508de269c01e800523fa48d429f9104807b000c29f86c50e36190423789a711e6000c4d3853f0d8a11bc38d8641007a2b4c52f8341012e3a743ee8d96807b000c29f86c508de14d41318ad108ce14fc00186c508de0e3c19185ff0a6a2b4428e88aa807702ec921400380c2016c01d86c50e361904237909f0fda00f41d3800303463bb41a980ea8007016c01e83a70d8a1c6c32082b107420184237909f0fda0314001803b0c3a2d4413184eb0a2a1a8477b901a807b0184362846f213e1fb4062805b000600ec29f871b0c8200f40368ef11eae068c2758b5080db1b14237803b0a7e1c6c32089a700d900f623380ad0b6616d418c803d0346300a062c0610d8a11bc84f87ed00b6000c01d853f0e3619044d3806d018a0e9c7ab8ef109d6068c5b1406da13e4c341db83b5004a01b491a81b1193503165ac833b2339018629a853f0d8a427c38d86410422016c03080c501d60e9c3ac8eaa818b14d429f86c501ee020438d86410bde11bc4d3813d0a1e44843ac80e680c3427c29f86c50e361904108808100b600ec4d38061018a03ac19a831a818b00ec29a8341210101865d38a2d074e0d0479d405ba13e269c29f805b0102000c1058323222e315a02dc061000600ec362846f134e427c02d8005246a01ec74e90f1066a1ab407486e3170a107a030c00300761b1423789a7213e1b7c37386af00b6107c002405b84c6082c62b805b09d63cfa02dc36b222d000e29f86c50e3619042f289a7213e14d400182c118f21bac03083b7076a49041b881db00b61a743578c71024a144458e8499293a20f42548b7480c314d484f80030076013c06280611e75031629f8535213e269c0018c7901021b1438d8641186200ec237804f012e018479f8d97098a043c717406186a62dd2001c03b0a7e1b1438d86410c3a11bc4d3909f0a6a000c1a1827701020e9c0308f3b01da16cc42388092012426c40c81270c9e175c21f822f0189049e32085e5044e08ac7788d9f25f604c2076cf5b063216d41e040618a7e269c29a834301021b1438d86410bca11bc84f930d076e0ed4920802503b61b9c9e283c10b6a0182001c5350986000a062d4871de1016e1db8211179e3f5401186e70552096a001c03b0a7e1b1438d86410c3a17c423789a7213e14d40018f4100b616cc06283a71eb24c341db82111b520094373822f278a3be202dcf6524823d641d38c330bfe016c40190090e3e20645c586f90c22193c6178311161a097493a40038a7e1b1438d864108de269c84f8535024a126400185b3018a0e9c076812704223e7c79d8503009e1d6405284e2824f1afc36289a70a6a0c6436f8c730d5e239435840ed8a6a1b1438d853f024a000c2d9803b0be2020436f868d0a06013c187834d210103162d98c33010216d418c8c2e80071a8401d86c50e3619044d38535000630cca4e883f2122016e75e8b5480071a84375884710061c7c5c5896d293a09e463984ff000500ee29f86c50e361904237909f0a6a016c040803b04ea2b6455c85ff018a211c401871f01da497c09240ed8a7e016c04086c50a6a00ec237871b0bca09d484f8ad90c822ae4062884710061c7c1d38809213603b4557861d0bfe402440c864d08c2049c9208f3b0fb61afc3758511247e04948c284990d4225b46cf84cf059e240c027412784ea0c647ad8ad72a0620ca062c5b30b6a0c6456b403b8a7e016c04086c508de427c01d80c5015a16cc2da831903aa331c56340c58736331c56440ad88ce0a8c474884680771b1423780ad006a14fc02d80810e36190484f8abd018a29fc35783710dc600ec094811ba23e3cea062c6bf0ade09c42ff88d309322ad2056c05b0a7e1b1438d86410be211bc84f80c5000e0f541388467015a140c203811a815b0c3c06f80ac818b016c362871b0c8211bc28e80c508ce10dc55a40c580b617fc36283850a7e020438d86410bde17c423789a7213e14d4062850306160c3c188868d01be1be41b88265015a20f44ee89ef028a277a062cf5f048e4e449ae87ea815b02b43ee80c482373d649c88f5e80b714fc362871b0c8211bc4d3853515b6) (ReplayFast.packedGroup 6 0x190c40d93d0811f0c8c41b84932112176429288430f4220dc249883f0f660ccc84481e10bc210240439077043501d600386a114b5018e176822304ce08ba003c08f03ae0c241bd80630ada001c3528075072602a424c80910452081a054c49901a20cfc35e86ed01da02a4426884b212242744138161009e13ac7fe84cb07420b440cd827d0ff21efc07585b3020a03241f5818f034e1ff422f407580c60e0c03a837a8123034435e86ed0fae212407780a8800f0c241bd80d10d7a0cfc809800711b6081a003c0d106f61af419f9013109a1ffc04781d70bfa018c1848091021e09f400385b301c9043e2fe85b501cb15fc15b818d1f7e07aa003c00700c6039482e400780c6001ca1040e58d8e1abc07282850b2a18fc5d593c9070e06ac0a1409180c6001c068837b0d7a0cfc04781d70bfa097404883ab04fa16cc5c28365048a0a9a05bc7e301d502a6068833f0d7a410c3ea862d06fe03ac1f98172811f018c1bd86b500eb081c16f831f00ea1de44c0830880eb034419f879c80c7001c1bd80d1067e1af41b0806320262134848808f04ba05b40f280b700ea075c30a81a90b4e2b7c0cc85b304fa086c3df819d015101d6003806306f60a0c06886bd067e404c425836121020dec2988074816f00e4047800701a20dec35e833f00c6404c141884b0efe09fc1b0831106de055416a408f86f6018c141843101a21af419f901310a21e84425862104fe4e5c1b990ad07560b7410385b30d5e169c1d681d700eb0e4c0c9830880c70dec14180d1067e04c41d1879906ee03441bd86bd050609fc003813123d20dfc19f85df20120d8412e806304fa189c3ca81e101de0604094819d1f721efc10d85b3016e01d490581a7011d018e06886bd04fe47a41bf810f044e018a098c37b050609fc003836101a20cfc188813106de055416a877f28d904c60778311000e0d8409881e5030204a413780d904323ee4229819a82630a0c1bd80d1067e1af41bf862f28f221343b79007033a04c20aac19d04ba09b40b6813182620552136c1e504da02a48eb42738352006201ed4b7007901ee324807a82bb057401e406b80d600f2007c00f00790436086803c84e3106401e426f86fa00f203cc079007909ae224803c84cb136401e405980b200f2031c0630079096e220803c84ab0a4c01e4253885a00f2128c26b007901be037803c849b0e4401e424b88e600f2041c0830079010e021803c818f031c01e40bd817a00f2042c6490109091e2db803c826f04dc01e40a18c9202820d7c1af007908fe60e803c84670ca401e416182c200f20eec1dd007908be876803c84572f9401e4229855e00f2113cbcd0079089649b803c805300a401e421f8eea00f2106c65f0079082e207803c840b2afc01e4203947600f2065c649019507c6488803c83df192460341e3975e00f20edcafd00790756192803c839b278c01e41bb881600f20dcd02b0079069e48a803c83472a8401e41a18cea00f20cfc99f0079066e3d4803c831341a401e4183833600f20c0d4b9007905ce462803c82e3473c01e416d8c920f2a0a8c7cb007905163b5803c827f1cd401e413da53200f209ac649219904ce4d3803c8263264c01e4129a15200f2093cead0079043e2df803c820f18e401e41058c6e00f2080c635007903de319803c81df183c01e40ed8c1a00f2073c6490c8d0366137803c819311dc01e40c58cd600f2060c665007902ee336803c813f0a2c0c0407b8a6a1504001807b06b6027c01e848d118205e4758409f8e1e1c6400140978372103203dc223007a025c16b8263000a01ec0649242812f00f4111809704c600148fe8ff30a7e24cc8fe803d0102490c22d80c11fda438a04bc6c5087a088c01e842500060be438c86c523fa3fcc37e8ca1041a1f4a048c5fd0311015e36c805680db0fd412540578da6254a029c34900d900f63dc80570122014c19e803d012e04940bc81e3238a3a7458b82f920b9025e029803d0646025c04f8b16812f014c01e82e30a6a317a048c05314ad015e0298bb30f72073402b8053007a311452b806d82da040202bc7b900a6295c29f803d00a60c8c62f82e300721d3c58b4053807a0c8c02b803d00a6145445e8837012229e429f911714bd015e01e80530a2a151c02b806d20e604f41b0406d80a6151c0bc803d06463a3c029854700ae00f428a81791d6e1a8419186f710821c842a788430f420cc41ba82dd09d2116c357813d0351015e029854723fe4202029c05300ae025c01e40538a6a014a02bc05700da00f4056c323013f0c9c01c406d965603bc01e8523013e014c17d806d25d237ea02bc09f00ae31b401e8bd701b21ee204fc0530a6a00f453c8097a2fa20dc048cf710fe61ee202bc53100a7013c01e8053063a2ddc33f943480a7014c5e1817900ae0c9c58f80ef027a01b66e292e31f42044202bc03d064604f40c140538a4600f601e80530a0614c41a1841720e5014e01e853d047e14c41a1806d044a09cc04b810700ae4da40298b1b06620f8c3da8311084e1ee435e87150122026453984dd0655025e036822504e6087c1a8809706c2396204bc273027e087a036c53f0079018618a8c3e80b70bec39b403d84a609cc12a805b044a14d41a18105007a1c94119835300c208fc04f80970c7605c43ad87bd21de1c3c0f8406180b6)) (q (ReplayFast.packedGroup 6 0xd142998179013d011e00b853300c2005c29e80e2802f01840238067064602945ae8b7b0a3a005a052c019064605e40038345013f42048b789750a2201aa033c061000e0a5c16983fd08520a6a023c061000e14c4023829705620ea41a2904f0d76213442587b30fd242740e8809f00ce077c3008465074a4dcc39d80a4813f07441d482b10a2214840ef83ef2982186c1df84d3074e3aac9ab8320808f001c191809f068a1e7c34f86a30d42011c31085ff000e19f457586b51665027e191853100c22d745b8809f107e1fa45b380db0d42019c5a783a502c644cc052c5b30716244c02340678a62149c1f78eb70abe318c9ab87eb1ffe019a04fc0db2299018602f807b00c200ca031cb41168d018602f815f0d8a1abc36f85b30a82017c0308535064601ec00380630852027c00b827916a2251457b8b5280c70c8c03d8b3500c62f4440d8a8a813f0c8c2ff851d0322005c41b8b310926061a031cb55024a0f3c5a340618a6a017c03d83bb00be150400382b107fa0b4c031881b00c20ad2031c1d10d8a077c30082370a260ad47cd86430fe21ecc3f4810926e65334219806280db1f940ef406b81f203fc485405f8a6a05e4036805f0a06142c03580330d5e116c36280b127ba05da036c05f0a1a099202fc09f000e04040bc80a500da1c3c102840d03ea017a052c0b7047d027e04f806b00661abc22d409f813e14fc946854100d6030482e81b505d604347dd8725025e029405e40c18d8a1504099835d0182095c0a240c1836a089205ec09f000e24ec0368183024a040482e8cb1073e35d42588e5b0a0208fa04fc10107de08fc099835d02ba0754019406d800e24c42a0853f00d61e94089806d19c210ba036c6c500d62edc35781f5049a07a4019406b8a7e3e7c362806d049a027c0c481e900d600ca04fc06d049a1b1409986d7013e0bdc18080f2813f01b440d822e80db14fc2a08f9f29ba027c112806c813f03bc09e406d8a7e3e7c2a094dd03065114108806d020203bc06080bd006608fc1fb8509013e1a5a05ec0ef0202065411740b78bd2052422281da81671fec2ca40ad8012151203fc2f905fa0c9c07781e9017a1a6c03f85ef015a073489040ad81b206bc0c08137058d026e6c88f19019a05a4729809b1d0502760a5809c80ff07a40dd814500fd02a691d865480eb00e405983691d0501a603683d280c7011c1df81df030a0742026c15711f9012e9498e08806b26dc05d40338352106c01c400f850e0382005c69516da06cc10a81c6800f00d403480070066012a003c06900c600d4003800f009e002c4fe829f13fd00ce01a803307de067c003800f009e135c41b8f7100d21c3c07b907b20da27ba019c007006a003c02784d710821c840318033009a3e7409f80ea80d3018c019800b006a001c007804f0646281c52d80d314c5018e0038323006a003c02780330522296c8d4883d0ef2002c4e840338066001c1918035007204cc080800f05ee054420182650a0241ca01ac007001600cc03d8035140e48c441e8779143a260452d4035800e002c1918291006a0f841a34035800e1a8c35089fc8067001c139800b800e0c8c0058063006a28a44e3883f0fd201a451880330bfe01d49e6808e80eb002c031806914621b1435785b30dbe00cc005806300d2057c51840358016018c5048069146214d401a85b30b4d00d6027800b00c600d456f80e8806b002c0318069146200cc003861f038600d43218a230d42145480d825d1f6501a6385803300c6002c0038323141206fc8fd86a1144500ce0058063006628c4025c04b106e3dc400587f31411012e003800f009e002c19191a9144500ce031804b0d5e002c00381010a6a013c09986c506ba00cc00680ed03ba0052026c007147e010414f81ec80971abc034831300d21abc0038323007201d402582a5009901d603a809186c206fc84040758a6201a617d800b00c601a404780750446013c00382630bb60ef2047c139006a206c0064075826608cc1ae40698016018c512804f000e28c414f8a2280c702b4003400b80160bb41398006801701a403a800b0a7e2842005c08f009e001c191800b00d201d407886f7107a1f345079461071645940238f6b1416206c03189de811f14d403ac06900160bb40038323037e28741488a110d76518c07780f1000e04840ad89df0c5a079405b40698666001c005832321ea0bb4034836114b6523c5318531210101a600580690c36001ca34881705da206c29a804f01a2150411785b3135e03aa034c007064643d4143806903da28fc61c816e80d3001c19182870dee20fc3ff833304fe457409d90f5012201a403a8a5b01ca474461c818d14c6023c298853d0bd207d49b44069800e0c8c37b883709264224a3488170d5e14fc06486c501de020403480a8819303242d980d081cb113c03a40d18d5e14fc36286df0102094408080c11f3e01aa064c00706461bdc41b8493211251a440b90f50872078436280a904ae092a054c5dd0bb2001c1d2816b01d614ec02740918c2a45940cc838b011d01d60038323008e43d4538400b800e1a8435189fd000e024403a86770ce20c8c17681bf272e177c804878b000e1a8434f8a530522279c30a85a715be293c0f287e30b66002c52a4091800e1a84351869f0646283c52989fd03062b7c52a817f13ce) (q (ReplayFast.packedGroup 6 0xbec003806b1e0214c463180930abe151c0958a730032380c7338d6d023a0f240018c9f0092005405f845101560ecc1d7863d0a6d000e057812d18b64f040228d21000a00ac0ac807107fe00e415c8e4b0382000a00cc007013a053c62d8066802b001c049801b156e01241fc869b013a380c6d98e671cc20ec46b640138abe0c1417c807700962a4c99b82130dce1c2423a950e801b00342b08000801b001c0008153004201aa001cedb011100060008007000605e4035400182f20034001801501aa13fc013801909fe1b2400086e5000e1bcc0e289310dfa004c09a94c103e9009e001801509fe0354003801900f624c42a2845d127207d200cc00d006600bc3628090802b000c003800d21c61a6c49885c10f4a005403d86c500a200ca00ac003000e438c34d8839001a0d841b281e9042a1f8c0658eb1004e07d2001c00d00061c2c8b780348007005429f8002802b003400c8041000e05e400a84428083011c006401980aa011a001c00d00060064020825f009e01560398006809f0be484040418006006414b82610276003418881ad10521e4c3ae8c67000d0066001904702f2001c03d806100320cb41974019800e003403d806119ae00cc35790b705ba116a001c0030a3a006200ac5030029000e006804f0082000c023d16f2101000e2ff813b001a0c4403d800300c248bc047827f22c61a840924041888601ec1a68337011d00d611a8006803305e424f401388b2029a006c0130082003409793dd20ba03f2006c0390082004c24182dd02f2006418a828d006a0c547378019077600cc1f483c7208a3a74426885106be1ecc3f487a103ca0de412e9489042e08640e980870c36003428d846b24f615ec20240418026010406a81791c323a0c023888b05963a741b2823d1245011e023836500e90106009807b00661abc362823108b500d636286fe802705e4672869503ea1a540138012805301740b34027804e13fc281817907de000c2308035006628640038055008200a441c405583d2186c0cf82030012047a020c04121c60bd41048697136d00d62818003006a41741b040358a064174001846102f2009c01a850300aa015c06a805b93aa001a02bc6d50d26072420090e280ab1abc27f850307de08c42ca90e319460a940f384210116051c00080b500d100d6357850307de00d40768007011a052402a403581da13fc28181b90176031434b86d1020e0a14118889f06be02b40de40298d36438a013c179004e13fc281800707de000c230803501aa00a402ac26b096900d62308003008203b400383ef21c61a6c12d89310406033c3a7868d006609aca28402981aa03b434d80290476020c01a85450346138402b8c8e804f140c0bc80270083072c02040278006140c0bc802720ba014e0df8c26804f0c44001800709fe140c0bc83ef0a2200cc0f485f90c3601542388467004e17fc436883f106e1fa47b880530a8a1b2402d94c107ae438c210869b230e138c042405b800e256c871805b0d36138c9f8405b8b222b0a029c61d000e140c29e845d12624abc94687ad1d060bbc02940278066016c0038365004e3a7202dc9a1056208b404c838080ab001c2268055057a0b1404c82d280ab001c4ba8b2323922dea029c3f921c6108420a91871d46115c1cc8eaa809b1b4c10480ba806f17b437382c303ee0832001c53f006e013427f850b00061c641f7861b00a9014635780110b29013602f8081006e01ec23080330d5e1b1436f85950512013428193ef02fa108c4d8933a809b017c03d80330d8a22a43578595010200440bc804181ba001a01bc541009a017c03d8037000e14fc49381cf0081013602f853f03de001c235846703e601ec01b805300c501061408040809702fc2ea403b80960134409402780da09a41a98296804b0c3c06f84b48043009c01080270aba158417d802500761b2c37380f505ce05ec3a98552807715742b08027004a1434028805b07ba01941818079012a035c28685310a66142c82a80570de600ec36383b51966065c2c3825880f31584013802500a2419a032c853004d016e10f80c680a30c1427b40278ac2009c02885612712016c0034027800e4e242b0802700b703543c840278a624e242ae856100b61d4c0d980772682104406187fb08fe17c42858065028201f437380b50712009c03c810302f501f600388d70f21019601982f10801016e2b0805a804b0144010c2f910a50076994856a802f003c17d806f1d6d003e00e933725da003c2ad855f0ac2005c3738a831391005e2b0855f0ab6007499b92ed00ca0084286850b0a622494299800f0a6a45d494083d9079a160c1cb8025165a005c43f82850141005e0f485f527aa039c17c8119002d01e60ec818a80433c042b0855f0ab6007499b92ed00ca4d541cb401d801e156c2b080070a6214d49a58c63003604b448e924d01724d5c66093c1004201f41b2801d03621684571400f801e15842ad801b025a4d5c9e081da801f156c007933725da2c62007c5330a6a14c42b0855b266e2494976935f000e01e44e58b15068a003a03cc2f9044a0d8a039c345067a0a5a036c35906ae0ad2033c0a31a2500f607781e500f20364112822b00e6068401e4047802e14cc003804700c20a5c1a2801705a64fc44278721297a01b2023c01700c2001c1918019008e) (ReplayFast.packedGroup 5 0x14000805f000500160bc800102c2003a001c0530002002c0048003000a001c91d91430bda459c0018005000e48ec8a186e70a1a000417f820d1671001e00380030002003403f8790801b001c1e881b70d3600ea002c00525c6000a002c0090006000402182ff050a1abc38e8001000a080c07680971d6d00262818002800b0fc4001800500420072002c003000200140378531000e411c0048813001700f41b240098006000434d807f07a1001601986af00060d840df8021036e3784285802b002a02ca001c009000203bc0068003020e03640f182550035000e00180090002001482e805f05f6004a002c00320ba0004004805f001a14c417d8561000e318c1128367113e2f2401440038002002402f801100660bec298806f00ba000c00583650009000e0008009006614c4001805f001a088401f8c63007a17b49b583650559000e01180030012001c29882fb022a005c0884003803e00040048561044a2e94001400982f20022009c00d113e0b82004c001001603bc008800d0026002482e889f06be06f43a7820280130004009800b01de0044019811f04060d9400486c900322edc02d400b8002003408382330016089200ac0010099004600885f70be2000411f8145002a080402f800d06be227c6934015800217dc2f8823f00660044006814d03f607fc0a382e904e1004600685f70be217ac000823f0066005400880252322042c7f34025800207c41298c29181d004600085f70be208fc01981fd03f207c41298c2900220b0a00ac001024e01642af8036801b005417d800c80331a343579451006500560bc80d5000e27540068001002600541b28243049e092410581f4802b001c06a8cf2801b005462d800c802b000400a800701aa01bc0884017800201ba00ac017001a004c00a92af0002001c9838469022214241358096802f1a6c0064015800e03540888b1b012d004e000805e801b000400681710026000412340138002017c10e400d801a025c00680d5000e05e4088400d8002005a002c025000d0006000800d05f6001c00a8535000a069400987d30e6e1a6c05440138002003400281a526520052002c00525da0052002c0190002157c2988015208e001c0068547004e02fc99b861b02ea3f3408b802b00f607a4a8785ed0482004c183809b0412083c47a800506da3794016812b1e7e3cf40b2811b0061004e99b861b2a1e104c05f8fcd005608e4009402b80ee00cc9f7812308020aaa013c001002a0bec006850d12de003a00cc0010abe005417d853301f50056000800705f614c4006854700d6157c6318f01000633041f680148007)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok30711 : (runProg 6 (evenMask 217) (s30711,get4 s30711 0) p30711).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit112466.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H1_R1_H1_R1_H4_R1_H4_R1_H1_R1_H2_R1.H2 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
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
  have Z251 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z264 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z270 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z276 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z281 := (m.sepC 6 (by decide))
  have Z289 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z295 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z301 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z302 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z303 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z304 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z328 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z329 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z330 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z332 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z333 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z334 := (m.sepC 7 (by decide))
  have Z335 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z341 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z346 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z347 := (m.upC 7 0 [5, 3, 39] (by decide))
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
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z464 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z469 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z500 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z506 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z512 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z543 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z554 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z555 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z560 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z561 := (m.upC 11 0 [9, 3, 43] (by decide))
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
  have Z601 := (m.upC 12 0 [13, 14, 4] (by decide))
  have Z602 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z658 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z659 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z660 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z661 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z662 := (m.upC 13 0 [12, 29, 45] (by decide))
  have Z669 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z670 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z671 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z672 := (m.upC 13 0 [5, 29, 45] (by decide))
  have Z673 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z674 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z716 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z717 := (m.upC 14 0 [12, 10, 30] (by decide))
  have Z719 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z722 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z728 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z729 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z730 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z731 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z805 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z807 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z851 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z890 := (m.lowC 17 0 [19, 21, 25, 1, 49] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z930 := (m.upC 18 0 [16, 22, 50] (by decide))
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
  have Z1131 := (m.upC 22 0 [23, 20, 30] (by decide))
  have Z1134 := (m.upC 22 0 [23, 18, 30] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1157 := (m.upC 22 1 [23, 20, 30] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1160 := (m.upC 22 1 [23, 18, 30] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1162 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1163 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1164 := (m.upC 22 1 [23, 30, 54] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1172 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1178 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1211 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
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
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1300 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1315 := (m.upC 25 1 [24, 27, 29] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1320 := (m.upC 25 1 [24, 29, 9] (by decide))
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
  have Z1346 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1347 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1353 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1396 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1474 := (m.upC 28 1 [29, 30, 24] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1561 := (m.upC 30 0 [31, 22, 14] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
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
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1607 := (m.upC 31 0 [30, 29, 27] (by decide))
  have Z1608 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1611 := (m.upC 31 0 [30, 27, 23] (by decide))
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1694 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1700 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1738 := (m.lowC 33 0 [35, 37, 41, 49, 1] (by decide))
  have Z1741 := (m.upC 33 1 [32, 35, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1779 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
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
  have Z1877 := (m.upC 36 0 [37, 32, 52] (by decide))
  have Z1881 := (m.upC 36 0 [37, 52, 4] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1907 := (m.upC 36 1 [37, 52, 4] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1914 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1917 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1935 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1939 := (m.upC 37 0 [39, 45, 5] (by decide))
  have Z1942 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1952 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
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
  have Z1981 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2003 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2005 := (m.upC 38 1 [39, 36, 46] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2008 := (m.upC 38 1 [39, 34, 46] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2011 := (m.upC 38 1 [39, 46, 54] (by decide))
  have Z2012 := (m.upC 38 1 [39, 46, 6] (by decide))
  have Z2014 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2018 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2020 := (m.upC 38 1 [34, 46, 54] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2023 := (m.upC 38 1 [46, 54, 6] (by decide))
  have Z2026 := (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2033 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2039 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2045 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2062 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2066 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2123 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2141 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2143 := (m.upC 41 0 [40, 45, 9] (by decide))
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
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2193 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2216 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2221 := (m.upC 42 1 [43, 46, 58] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2228 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2234 := (m.upC 42 1 [46, 58, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2322 := (m.upC 44 1 [45, 46, 40] (by decide))
  have Z2323 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2325 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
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
  have Z2376 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2377 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2382 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2388 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2400 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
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
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2465 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2476 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2482 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2484 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2491 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2493 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2495 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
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
  have Z2601 := (m.upC 49 1 [51, 57, 17] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2609 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2610 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2639 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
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
  have Z2672 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2678 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2693 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2697 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2698 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2700 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2701 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2703 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2706 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2709 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2710 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2715 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2719 := (m.pinC 52 0 (by decide))
  have Z2720 := (m.pinC 52 1 (by decide))
  have Z2721 := (m.upC 52 0 [53, 54] (by decide))
  have Z2722 := (m.upC 52 0 [53, 48] (by decide))
  have Z2723 := (m.upC 52 0 [53, 60] (by decide))
  have Z2724 := (m.upC 52 0 [53, 36] (by decide))
  have Z2725 := (m.upC 52 0 [53, 20] (by decide))
  have Z2726 := (m.upC 52 0 [54, 48] (by decide))
  have Z2729 := (m.upC 52 0 [54, 20] (by decide))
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
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2759 := (m.upC 53 0 [52, 49, 37] (by decide))
  have Z2761 := (m.upC 53 0 [52, 61, 37] (by decide))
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
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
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
  have Z3086 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3088 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3092 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3093 := (m.upC 59 1 [57, 51, 27] (by decide))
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
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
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
  have Z3256 := (m.upC 62 1 [58, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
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
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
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
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3679 := (m.bitC 37 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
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
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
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
  have Z3911 := (m.poolC true [25] [1, 2] 1 0 (by decide))
  have Z3914 := (m.poolC true [26] [1, 2] 0 1 (by decide))
  have Z3966 := (m.poolC true [61] [1, 2] 0 1 (by decide))
  have Z3970 := (m.poolC true [62] [1, 2] 0 1 (by decide))
  have Z4054 := (m.poolC true [14, 22] [1] 1 0 (by decide))
  have Z4056 := (m.poolC true [14, 22] [2] 0 1 (by decide))
  have Z4058 := (m.poolC true [14, 25] [1] 1 0 (by decide))
  have Z4060 := (m.poolC true [14, 25] [2] 0 1 (by decide))
  have Z4064 := (m.poolC true [14, 26] [2] 0 1 (by decide))
  have Z4066 := (m.poolC true [14, 28] [1] 1 0 (by decide))
  have Z4068 := (m.poolC true [14, 28] [2] 0 1 (by decide))
  have Z4076 := (m.poolC true [14, 37] [2] 0 1 (by decide))
  have Z4080 := (m.poolC true [14, 38] [2] 0 1 (by decide))
  have Z4082 := (m.poolC true [14, 41] [1] 1 0 (by decide))
  have Z4084 := (m.poolC true [14, 41] [2] 0 1 (by decide))
  have Z4088 := (m.poolC true [14, 42] [2] 0 1 (by decide))
  have Z4096 := (m.poolC true [14, 47] [2] 0 1 (by decide))
  have Z4100 := (m.poolC true [14, 49] [2] 0 1 (by decide))
  have Z4101 := (m.poolC true [14, 50] [1] 0 0 (by decide))
  have Z4104 := (m.poolC true [14, 50] [2] 0 1 (by decide))
  have Z4106 := (m.poolC true [14, 55] [1] 1 0 (by decide))
  have Z4108 := (m.poolC true [14, 55] [2] 0 1 (by decide))
  have Z4113 := (m.poolC true [14, 61] [1] 0 0 (by decide))
  have Z4114 := (m.poolC true [14, 61] [1] 1 0 (by decide))
  have Z4116 := (m.poolC true [14, 61] [2] 0 1 (by decide))
  have Z4118 := (m.poolC true [14, 62] [1] 1 0 (by decide))
  have Z4120 := (m.poolC true [14, 62] [2] 0 1 (by decide))
  have Z4190 := (m.poolC true [22, 25] [1] 1 0 (by decide))
  have Z4192 := (m.poolC true [22, 25] [2] 0 1 (by decide))
  have Z4194 := (m.poolC true [22, 26] [1] 1 0 (by decide))
  have Z4198 := (m.poolC true [22, 28] [1] 1 0 (by decide))
  have Z4200 := (m.poolC true [22, 28] [2] 0 1 (by decide))
  have Z4206 := (m.poolC true [22, 37] [1] 1 0 (by decide))
  have Z4208 := (m.poolC true [22, 37] [2] 0 1 (by decide))
  have Z4210 := (m.poolC true [22, 38] [1] 1 0 (by decide))
  have Z4213 := (m.poolC true [22, 41] [1] 0 0 (by decide))
  have Z4214 := (m.poolC true [22, 41] [1] 1 0 (by decide))
  have Z4216 := (m.poolC true [22, 41] [2] 0 1 (by decide))
  have Z4228 := (m.poolC true [22, 47] [2] 0 1 (by decide))
  have Z4230 := (m.poolC true [22, 49] [1] 1 0 (by decide))
  have Z4233 := (m.poolC true [22, 50] [1] 0 0 (by decide))
  have Z4234 := (m.poolC true [22, 50] [1] 1 0 (by decide))
  have Z4236 := (m.poolC true [22, 50] [2] 0 1 (by decide))
  have Z4238 := (m.poolC true [22, 55] [1] 1 0 (by decide))
  have Z4240 := (m.poolC true [22, 55] [2] 0 1 (by decide))
  have Z4245 := (m.poolC true [22, 61] [1] 0 0 (by decide))
  have Z4246 := (m.poolC true [22, 61] [1] 1 0 (by decide))
  have Z4250 := (m.poolC true [22, 62] [1] 1 0 (by decide))
  have Z4252 := (m.poolC true [22, 62] [2] 0 1 (by decide))
  have Z4254 := (m.poolC true [25, 26] [1] 1 0 (by decide))
  have Z4258 := (m.poolC true [25, 28] [1] 1 0 (by decide))
  have Z4266 := (m.poolC true [25, 37] [1] 1 0 (by decide))
  have Z4268 := (m.poolC true [25, 37] [2] 0 1 (by decide))
  have Z4270 := (m.poolC true [25, 38] [1] 1 0 (by decide))
  have Z4272 := (m.poolC true [25, 38] [2] 0 1 (by decide))
  have Z4273 := (m.poolC true [25, 41] [1] 0 0 (by decide))
  have Z4274 := (m.poolC true [25, 41] [1] 1 0 (by decide))
  have Z4288 := (m.poolC true [25, 47] [2] 0 1 (by decide))
  have Z4290 := (m.poolC true [25, 49] [1] 1 0 (by decide))
  have Z4291 := (m.poolC true [25, 49] [2] 0 0 (by decide))
  have Z4293 := (m.poolC true [25, 50] [1] 0 0 (by decide))
  have Z4294 := (m.poolC true [25, 50] [1] 1 0 (by decide))
  have Z4296 := (m.poolC true [25, 50] [2] 0 1 (by decide))
  have Z4298 := (m.poolC true [25, 55] [1] 1 0 (by decide))
  have Z4300 := (m.poolC true [25, 55] [2] 0 1 (by decide))
  have Z4305 := (m.poolC true [25, 61] [1] 0 0 (by decide))
  have Z4306 := (m.poolC true [25, 61] [1] 1 0 (by decide))
  have Z4308 := (m.poolC true [25, 61] [2] 0 1 (by decide))
  have Z4310 := (m.poolC true [25, 62] [1] 1 0 (by decide))
  have Z4314 := (m.poolC true [26, 28] [1] 1 0 (by decide))
  have Z4316 := (m.poolC true [26, 28] [2] 0 1 (by decide))
  have Z4322 := (m.poolC true [26, 37] [1] 1 0 (by decide))
  have Z4324 := (m.poolC true [26, 37] [2] 0 1 (by decide))
  have Z4326 := (m.poolC true [26, 38] [1] 1 0 (by decide))
  have Z4328 := (m.poolC true [26, 38] [2] 0 1 (by decide))
  have Z4329 := (m.poolC true [26, 41] [1] 0 0 (by decide))
  have Z4330 := (m.poolC true [26, 41] [1] 1 0 (by decide))
  have Z4332 := (m.poolC true [26, 41] [2] 0 1 (by decide))
  have Z4334 := (m.poolC true [26, 42] [1] 1 0 (by decide))
  have Z4344 := (m.poolC true [26, 47] [2] 0 1 (by decide))
  have Z4346 := (m.poolC true [26, 49] [1] 1 0 (by decide))
  have Z4349 := (m.poolC true [26, 50] [1] 0 0 (by decide))
  have Z4350 := (m.poolC true [26, 50] [1] 1 0 (by decide))
  have Z4354 := (m.poolC true [26, 55] [1] 1 0 (by decide))
  have Z4356 := (m.poolC true [26, 55] [2] 0 1 (by decide))
  have Z4361 := (m.poolC true [26, 61] [1] 0 0 (by decide))
  have Z4362 := (m.poolC true [26, 61] [1] 1 0 (by decide))
  have Z4364 := (m.poolC true [26, 61] [2] 0 1 (by decide))
  have Z4366 := (m.poolC true [26, 62] [1] 1 0 (by decide))
  have Z4368 := (m.poolC true [26, 62] [2] 0 1 (by decide))
  have Z4374 := (m.poolC true [28, 37] [1] 1 0 (by decide))
  have Z4376 := (m.poolC true [28, 37] [2] 0 1 (by decide))
  have Z4380 := (m.poolC true [28, 38] [2] 0 1 (by decide))
  have Z4382 := (m.poolC true [28, 41] [1] 1 0 (by decide))
  have Z4384 := (m.poolC true [28, 41] [2] 0 1 (by decide))
  have Z4388 := (m.poolC true [28, 42] [2] 0 1 (by decide))
  have Z4396 := (m.poolC true [28, 47] [2] 0 1 (by decide))
  have Z4400 := (m.poolC true [28, 49] [2] 0 1 (by decide))
  have Z4402 := (m.poolC true [28, 50] [1] 1 0 (by decide))
  have Z4404 := (m.poolC true [28, 50] [2] 0 1 (by decide))
  have Z4406 := (m.poolC true [28, 55] [1] 1 0 (by decide))
  have Z4408 := (m.poolC true [28, 55] [2] 0 1 (by decide))
  have Z4414 := (m.poolC true [28, 61] [1] 1 0 (by decide))
  have Z4416 := (m.poolC true [28, 61] [2] 0 1 (by decide))
  have Z4418 := (m.poolC true [28, 62] [1] 1 0 (by decide))
  have Z4420 := (m.poolC true [28, 62] [2] 0 1 (by decide))
  have Z4472 := (m.poolC true [37, 38] [2] 0 1 (by decide))
  have Z4473 := (m.poolC true [37, 41] [1] 0 0 (by decide))
  have Z4474 := (m.poolC true [37, 41] [1] 1 0 (by decide))
  have Z4476 := (m.poolC true [37, 41] [2] 0 1 (by decide))
  have Z4480 := (m.poolC true [37, 42] [2] 0 1 (by decide))
  have Z4488 := (m.poolC true [37, 47] [2] 0 1 (by decide))
  have Z4490 := (m.poolC true [37, 49] [1] 1 0 (by decide))
  have Z4493 := (m.poolC true [37, 50] [1] 0 0 (by decide))
  have Z4494 := (m.poolC true [37, 50] [1] 1 0 (by decide))
  have Z4496 := (m.poolC true [37, 50] [2] 0 1 (by decide))
  have Z4498 := (m.poolC true [37, 55] [1] 1 0 (by decide))
  have Z4500 := (m.poolC true [37, 55] [2] 0 1 (by decide))
  have Z4505 := (m.poolC true [37, 61] [1] 0 0 (by decide))
  have Z4506 := (m.poolC true [37, 61] [1] 1 0 (by decide))
  have Z4508 := (m.poolC true [37, 61] [2] 0 1 (by decide))
  have Z4510 := (m.poolC true [37, 62] [1] 1 0 (by decide))
  have Z4512 := (m.poolC true [37, 62] [2] 0 1 (by decide))
  have Z4513 := (m.poolC true [38, 41] [1] 0 0 (by decide))
  have Z4516 := (m.poolC true [38, 41] [2] 0 1 (by decide))
  have Z4520 := (m.poolC true [38, 42] [2] 0 1 (by decide))
  have Z4526 := (m.poolC true [38, 47] [1] 1 0 (by decide))
  have Z4528 := (m.poolC true [38, 47] [2] 0 1 (by decide))
  have Z4532 := (m.poolC true [38, 49] [2] 0 1 (by decide))
  have Z4533 := (m.poolC true [38, 50] [1] 0 0 (by decide))
  have Z4538 := (m.poolC true [38, 55] [1] 1 0 (by decide))
  have Z4545 := (m.poolC true [38, 61] [1] 0 0 (by decide))
  have Z4546 := (m.poolC true [38, 61] [1] 1 0 (by decide))
  have Z4548 := (m.poolC true [38, 61] [2] 0 1 (by decide))
  have Z4550 := (m.poolC true [38, 62] [1] 1 0 (by decide))
  have Z4552 := (m.poolC true [38, 62] [2] 0 1 (by decide))
  have Z4553 := (m.poolC true [41, 42] [1] 0 0 (by decide))
  have Z4554 := (m.poolC true [41, 42] [1] 1 0 (by decide))
  have Z4556 := (m.poolC true [41, 42] [2] 0 1 (by decide))
  have Z4562 := (m.poolC true [41, 47] [1] 1 0 (by decide))
  have Z4564 := (m.poolC true [41, 47] [2] 0 1 (by decide))
  have Z4565 := (m.poolC true [41, 49] [1] 0 0 (by decide))
  have Z4566 := (m.poolC true [41, 49] [1] 1 0 (by decide))
  have Z4567 := (m.poolC true [41, 49] [2] 0 0 (by decide))
  have Z4569 := (m.poolC true [41, 50] [1] 0 0 (by decide))
  have Z4570 := (m.poolC true [41, 50] [1] 1 0 (by decide))
  have Z4572 := (m.poolC true [41, 50] [2] 0 1 (by decide))
  have Z4573 := (m.poolC true [41, 55] [1] 0 0 (by decide))
  have Z4574 := (m.poolC true [41, 55] [1] 1 0 (by decide))
  have Z4576 := (m.poolC true [41, 55] [2] 0 1 (by decide))
  have Z4581 := (m.poolC true [41, 61] [1] 0 0 (by decide))
  have Z4582 := (m.poolC true [41, 61] [1] 1 0 (by decide))
  have Z4584 := (m.poolC true [41, 61] [2] 0 1 (by decide))
  have Z4585 := (m.poolC true [41, 62] [1] 0 0 (by decide))
  have Z4586 := (m.poolC true [41, 62] [1] 1 0 (by decide))
  have Z4596 := (m.poolC true [42, 47] [2] 0 1 (by decide))
  have Z4601 := (m.poolC true [42, 50] [1] 0 0 (by decide))
  have Z4604 := (m.poolC true [42, 50] [2] 0 1 (by decide))
  have Z4608 := (m.poolC true [42, 55] [2] 0 1 (by decide))
  have Z4613 := (m.poolC true [42, 61] [1] 0 0 (by decide))
  have Z4614 := (m.poolC true [42, 61] [1] 1 0 (by decide))
  have Z4616 := (m.poolC true [42, 61] [2] 0 1 (by decide))
  have Z4618 := (m.poolC true [42, 62] [1] 1 0 (by decide))
  have Z4620 := (m.poolC true [42, 62] [2] 0 1 (by decide))
  have Z4650 := (m.poolC true [47, 49] [1] 1 0 (by decide))
  have Z4652 := (m.poolC true [47, 49] [2] 0 1 (by decide))
  have Z4653 := (m.poolC true [47, 50] [1] 0 0 (by decide))
  have Z4656 := (m.poolC true [47, 50] [2] 0 1 (by decide))
  have Z4658 := (m.poolC true [47, 55] [1] 1 0 (by decide))
  have Z4660 := (m.poolC true [47, 55] [2] 0 1 (by decide))
  have Z4666 := (m.poolC true [47, 61] [1] 1 0 (by decide))
  have Z4668 := (m.poolC true [47, 61] [2] 0 1 (by decide))
  have Z4670 := (m.poolC true [47, 62] [1] 1 0 (by decide))
  have Z4672 := (m.poolC true [47, 62] [2] 0 1 (by decide))
  have Z4673 := (m.poolC true [49, 50] [1] 0 0 (by decide))
  have Z4674 := (m.poolC true [49, 50] [1] 1 0 (by decide))
  have Z4678 := (m.poolC true [49, 55] [1] 1 0 (by decide))
  have Z4685 := (m.poolC true [49, 61] [1] 0 0 (by decide))
  have Z4686 := (m.poolC true [49, 61] [1] 1 0 (by decide))
  have Z4690 := (m.poolC true [49, 62] [1] 1 0 (by decide))
  have Z4692 := (m.poolC true [49, 62] [2] 0 1 (by decide))
  have Z4693 := (m.poolC true [50, 55] [1] 0 0 (by decide))
  have Z4701 := (m.poolC true [50, 61] [1] 0 0 (by decide))
  have Z4702 := (m.poolC true [50, 61] [1] 1 0 (by decide))
  have Z4704 := (m.poolC true [50, 61] [2] 0 1 (by decide))
  have Z4705 := (m.poolC true [50, 62] [1] 0 0 (by decide))
  have Z4706 := (m.poolC true [50, 62] [1] 1 0 (by decide))
  have Z4708 := (m.poolC true [50, 62] [2] 0 1 (by decide))
  have Z4713 := (m.poolC true [55, 61] [1] 0 0 (by decide))
  have Z4714 := (m.poolC true [55, 61] [1] 1 0 (by decide))
  have Z4715 := (m.poolC true [55, 61] [2] 0 0 (by decide))
  have Z4716 := (m.poolC true [55, 61] [2] 0 1 (by decide))
  have Z4718 := (m.poolC true [55, 62] [1] 1 0 (by decide))
  have Z4720 := (m.poolC true [55, 62] [2] 0 1 (by decide))
  have Z4729 := (m.poolC true [61, 62] [1] 0 0 (by decide))
  have Z4730 := (m.poolC true [61, 62] [1] 1 0 (by decide))
  have Z4732 := (m.poolC true [61, 62] [2] 0 1 (by decide))
  have Z4921 := (m.poolC true [14, 22, 25] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [14, 22, 26] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [14, 22, 28] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [14, 22, 37] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [14, 22, 38] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [14, 22, 41] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [14, 22, 42] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [14, 22, 49] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [14, 22, 50] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [14, 25, 26] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [14, 25, 28] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [14, 25, 37] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [14, 25, 41] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [14, 25, 42] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [14, 25, 55] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [14, 25, 61] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [14, 25, 62] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [14, 26, 28] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [14, 26, 37] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [14, 26, 38] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [14, 26, 41] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [14, 26, 42] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [14, 26, 49] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [14, 26, 50] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [14, 26, 55] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [14, 26, 61] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [14, 28, 37] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [14, 28, 38] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [14, 28, 41] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [14, 28, 42] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [14, 28, 47] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [14, 28, 49] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [14, 28, 50] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [14, 28, 55] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [14, 28, 61] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [14, 28, 62] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [14, 37, 38] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [14, 37, 41] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [14, 37, 42] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [14, 37, 47] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [14, 37, 55] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [14, 38, 41] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [14, 38, 42] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [14, 38, 47] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [14, 38, 49] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [14, 38, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [14, 38, 61] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [14, 38, 62] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [14, 41, 42] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [14, 41, 47] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [14, 41, 49] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [14, 41, 50] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [14, 41, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [14, 41, 62] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [14, 42, 47] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [14, 42, 55] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [14, 42, 61] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [14, 42, 62] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [14, 47, 49] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [14, 47, 50] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [14, 47, 55] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [14, 49, 61] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [14, 49, 62] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [14, 50, 55] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [14, 50, 61] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [22, 25, 28] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [22, 25, 38] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [22, 25, 41] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [22, 25, 62] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [22, 26, 28] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [22, 26, 38] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [22, 26, 49] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [22, 28, 37] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [22, 28, 38] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [22, 28, 41] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [22, 28, 42] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [22, 28, 47] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [22, 28, 49] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [22, 28, 50] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [22, 28, 55] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [22, 28, 62] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [22, 37, 38] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [22, 37, 41] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [22, 37, 42] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [22, 37, 55] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [22, 37, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [22, 38, 41] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [22, 38, 42] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [22, 38, 49] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [22, 38, 50] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [22, 38, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [22, 38, 62] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [22, 41, 49] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [22, 41, 50] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [22, 41, 62] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [22, 42, 61] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [22, 47, 49] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [22, 47, 50] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [22, 49, 61] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [22, 49, 62] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [22, 50, 61] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [25, 28, 38] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [25, 28, 50] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [25, 37, 38] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [25, 38, 41] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [25, 38, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 38, 61] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [25, 47, 50] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [25, 49, 55] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [25, 50, 55] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [26, 28, 38] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [26, 28, 50] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 61] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [26, 37, 38] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [26, 37, 49] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [26, 38, 41] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [26, 38, 42] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [26, 38, 47] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [26, 38, 49] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [26, 38, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 38, 61] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [26, 38, 62] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 61] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [26, 42, 49] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 61] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [26, 47, 50] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [26, 49, 55] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 61] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [26, 50, 55] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 61] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 55, 61] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [28, 37, 38] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [28, 37, 42] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [28, 37, 49] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [28, 37, 50] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [28, 38, 42] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [28, 38, 47] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [28, 38, 50] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 38, 55] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 38, 61] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [28, 38, 62] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [28, 41, 50] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 61] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [28, 42, 50] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 61] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [28, 47, 50] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [28, 49, 50] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 61] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [28, 50, 55] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 61] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [28, 50, 62] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 61, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [37, 38, 41] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [37, 38, 42] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [37, 38, 49] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [37, 38, 62] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [37, 41, 49] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [37, 41, 50] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [37, 42, 49] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [37, 42, 50] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [37, 42, 61] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [37, 49, 55] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [37, 49, 61] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [37, 49, 62] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [37, 50, 61] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [37, 50, 62] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [38, 41, 47] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [38, 41, 49] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [38, 41, 50] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [38, 41, 61] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [38, 41, 62] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [38, 42, 50] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [38, 42, 55] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [38, 47, 49] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [38, 47, 50] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [38, 47, 62] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [38, 50, 55] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [38, 50, 61] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [38, 55, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 61] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [41, 49, 55] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [41, 49, 62] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [41, 50, 55] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 61] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [41, 50, 62] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [42, 50, 55] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 61] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 61] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 61] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 61] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 55, 61] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 55, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 61, 62] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 55, 61] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [50, 55, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 61, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5970 := (m.poolC false [5, 15] [48] 1 0 (by decide))
  have Z5986 := (m.poolC false [5, 27] [48] 1 0 (by decide))
  have Z6026 := (m.poolC false [5, 63] [48] 1 0 (by decide))
  have Z6042 := (m.poolC false [6, 15] [48] 1 0 (by decide))
  have Z6066 := (m.poolC false [6, 30] [48] 1 0 (by decide))
  have Z6098 := (m.poolC false [6, 63] [48] 1 0 (by decide))
  have Z6110 := (m.poolC false [9, 15] [48] 1 0 (by decide))
  have Z6118 := (m.poolC false [9, 18] [48] 1 0 (by decide))
  have Z6130 := (m.poolC false [9, 29] [48] 1 0 (by decide))
  have Z6138 := (m.poolC false [9, 33] [48] 1 0 (by decide))
  have Z6166 := (m.poolC false [9, 63] [48] 1 0 (by decide))
  have Z6174 := (m.poolC false [10, 15] [48] 1 0 (by decide))
  have Z6182 := (m.poolC false [10, 18] [48] 1 0 (by decide))
  have Z6190 := (m.poolC false [10, 27] [48] 1 0 (by decide))
  have Z6194 := (m.poolC false [10, 29] [48] 1 0 (by decide))
  have Z6198 := (m.poolC false [10, 30] [48] 1 0 (by decide))
  have Z6230 := (m.poolC false [10, 63] [48] 1 0 (by decide))
  have Z6234 := (m.poolC false [12, 15] [48] 1 0 (by decide))
  have Z6294 := (m.poolC false [15, 17] [48] 1 0 (by decide))
  have Z6298 := (m.poolC false [15, 18] [48] 1 0 (by decide))
  have Z6306 := (m.poolC false [15, 27] [48] 1 0 (by decide))
  have Z6310 := (m.poolC false [15, 29] [48] 1 0 (by decide))
  have Z6314 := (m.poolC false [15, 30] [48] 1 0 (by decide))
  have Z6318 := (m.poolC false [15, 33] [48] 1 0 (by decide))
  have Z6322 := (m.poolC false [15, 34] [48] 1 0 (by decide))
  have Z6326 := (m.poolC false [15, 39] [48] 1 0 (by decide))
  have Z6330 := (m.poolC false [15, 43] [48] 1 0 (by decide))
  have Z6334 := (m.poolC false [15, 45] [48] 1 0 (by decide))
  have Z6342 := (m.poolC false [15, 51] [48] 1 0 (by decide))
  have Z6346 := (m.poolC false [15, 63] [48] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 29] [48] 1 0 (by decide))
  have Z6398 := (m.poolC false [17, 63] [48] 1 0 (by decide))
  have Z6402 := (m.poolC false [18, 23] [48] 1 0 (by decide))
  have Z6406 := (m.poolC false [18, 27] [48] 1 0 (by decide))
  have Z6410 := (m.poolC false [18, 29] [48] 1 0 (by decide))
  have Z6414 := (m.poolC false [18, 30] [48] 1 0 (by decide))
  have Z6418 := (m.poolC false [18, 33] [48] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 34] [48] 1 0 (by decide))
  have Z6430 := (m.poolC false [18, 43] [48] 1 0 (by decide))
  have Z6446 := (m.poolC false [18, 63] [48] 1 0 (by decide))
  have Z6458 := (m.poolC false [23, 30] [48] 1 0 (by decide))
  have Z6490 := (m.poolC false [23, 63] [48] 1 0 (by decide))
  have Z6494 := (m.poolC false [27, 29] [48] 1 0 (by decide))
  have Z6498 := (m.poolC false [27, 30] [48] 1 0 (by decide))
  have Z6502 := (m.poolC false [27, 33] [48] 1 0 (by decide))
  have Z6510 := (m.poolC false [27, 39] [48] 1 0 (by decide))
  have Z6534 := (m.poolC false [29, 30] [48] 1 0 (by decide))
  have Z6542 := (m.poolC false [29, 34] [48] 1 0 (by decide))
  have Z6550 := (m.poolC false [29, 43] [48] 1 0 (by decide))
  have Z6566 := (m.poolC false [29, 63] [48] 1 0 (by decide))
  have Z6594 := (m.poolC false [30, 51] [48] 1 0 (by decide))
  have Z6598 := (m.poolC false [30, 63] [48] 1 0 (by decide))
  have Z6626 := (m.poolC false [33, 63] [48] 1 0 (by decide))
  have Z6650 := (m.poolC false [34, 63] [48] 1 0 (by decide))
  have Z6670 := (m.poolC false [39, 63] [48] 1 0 (by decide))
  have Z6686 := (m.poolC false [43, 63] [48] 1 0 (by decide))
  have Z6697 := (m.poolC false [45, 63] [48] 0 0 (by decide))
  have Z6698 := (m.poolC false [45, 63] [48] 1 0 (by decide))
  have Z6710 := (m.poolC false [51, 63] [48] 1 0 (by decide))
  have Z6716 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [5, 6, 45] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [5, 6, 63] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [5, 9, 63] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [5, 10, 15] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [5, 10, 63] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [5, 12, 15] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [5, 12, 63] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [5, 15, 29] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [5, 15, 45] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [5, 18, 45] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [5, 27, 63] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [5, 29, 63] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [5, 30, 63] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [5, 34, 45] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [5, 39, 45] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [5, 45, 63] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [6, 9, 15] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [6, 9, 30] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [6, 9, 39] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [6, 9, 45] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [6, 9, 63] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [6, 10, 15] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [6, 10, 30] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [6, 10, 34] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [6, 10, 45] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [6, 10, 63] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [6, 12, 15] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [6, 12, 45] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [6, 12, 63] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [6, 15, 29] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [6, 15, 30] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [6, 15, 33] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [6, 15, 45] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [6, 18, 30] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [6, 18, 45] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [6, 18, 63] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [6, 23, 45] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [6, 27, 30] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [6, 27, 39] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [6, 27, 63] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [6, 29, 63] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [6, 30, 45] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [6, 30, 63] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [6, 33, 45] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [6, 33, 63] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [6, 34, 45] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [6, 34, 63] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [6, 39, 45] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [6, 43, 45] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [6, 43, 63] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [6, 45, 63] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [6, 51, 63] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 10, 63] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [9, 12, 15] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 12, 63] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 29] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 45] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [9, 17, 63] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [9, 18, 45] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [9, 23, 30] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 23, 45] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 27, 63] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 29, 63] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [9, 30, 34] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [9, 30, 39] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 30, 63] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [9, 33, 63] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 34, 45] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [9, 34, 63] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 39, 45] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 43, 63] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 45, 51] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 45, 63] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 51, 63] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [10, 12, 15] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [10, 12, 45] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [10, 12, 63] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [10, 15, 17] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 29] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [10, 15, 30] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [10, 15, 33] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 45] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [10, 15, 63] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [10, 18, 39] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [10, 18, 45] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [10, 18, 63] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [10, 23, 63] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 27, 45] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [10, 27, 63] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 29, 63] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [10, 30, 39] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 45] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [10, 30, 63] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 45] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [10, 34, 63] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [10, 39, 45] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [10, 39, 63] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [10, 43, 63] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [10, 45, 63] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 29] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [12, 15, 33] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 45] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [12, 15, 63] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [12, 17, 63] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [12, 18, 45] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [12, 23, 45] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [12, 23, 63] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [12, 27, 63] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [12, 29, 63] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [12, 30, 45] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [12, 30, 63] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [12, 33, 45] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [12, 33, 63] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [12, 34, 45] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [12, 34, 63] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [12, 39, 45] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [12, 39, 63] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [12, 43, 63] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [12, 45, 63] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [12, 51, 63] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [15, 17, 30] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [15, 18, 30] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 18, 45] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [15, 18, 63] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [15, 23, 45] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [15, 23, 63] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 27, 63] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 29, 30] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 29, 34] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 29, 39] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 29, 45] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 29, 51] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 29, 63] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [15, 30, 33] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [15, 30, 34] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 30, 43] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 45] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 30, 51] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [15, 30, 63] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 33, 45] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [15, 33, 63] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 34, 45] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [15, 34, 63] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 39, 45] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 43, 45] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 43, 63] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 45, 63] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 51, 63] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 30] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 23, 45] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 29, 63] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 30, 63] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 34, 45] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 45, 63] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [18, 23, 45] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 27, 45] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 29, 63] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [18, 30, 33] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 30, 39] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 30, 45] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 30, 63] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [18, 33, 63] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 34, 63] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [18, 39, 45] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 39, 63] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [18, 43, 63] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 45, 63] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [18, 51, 63] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 29, 63] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 30, 43] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 30, 45] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 30, 63] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 34, 63] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 43, 63] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 45, 63] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [27, 29, 63] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [27, 30, 45] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [27, 30, 63] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [27, 33, 45] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [27, 33, 63] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [27, 45, 51] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [27, 45, 63] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [27, 51, 63] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [29, 30, 63] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [29, 33, 63] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [29, 34, 45] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [29, 34, 63] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [29, 39, 63] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [29, 43, 63] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [29, 45, 63] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [29, 51, 63] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [30, 33, 63] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [30, 34, 43] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [30, 34, 63] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [30, 39, 63] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [30, 43, 63] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [30, 45, 63] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [30, 51, 63] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 45] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [33, 39, 45] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [33, 43, 63] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [33, 45, 63] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [34, 39, 45] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [34, 43, 63] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [34, 45, 63] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [34, 51, 63] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [39, 43, 45] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [39, 45, 63] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [43, 45, 63] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [45, 51, 63] [] 0 0 (by decide))
  intro h14 h16 h32 h64 h78 h79 h86 h91 h96 h106 h109 h111 h124 h128
  have u14 := posOk (f:=f) (i:=14) ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mpr h14)
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u86 := posOk (f:=f) (i:=86) ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mpr h86)
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u109 := posOk (f:=f) (i:=109) ((cell (p:=z) (x:=44) (s:=1) (by decide) (by decide)).mpr h109)
  have u111 := posOk (f:=f) (i:=111) ((cell (p:=z) (x:=46) (s:=1) (by decide) (by decide)).mpr h111)
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u4 := Z141
  have u68 := Z142
  have u22 := (R u86 Z1076 86)
  have u47 := (R u111 Z2401 111)
  have u53 := Z2719
  have u117 := Z2720
  have u57 := Z2912
  have u121 := Z2913
  have u60 := (R u124 Z3052 124)
  have u125 := (R u121 (R u117 (R u109 Z3148 109) 117) 121)
  have good : Claims4 f s30711 := ⟨⟨⟨⟨⟨⟨(R u1 Z12 1),Z3782,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R u86 Z1110 86),(R Z4945 u79 79),(R u86 Z1110 86),(R u86 Z1110 86)⟩,⟨Z1942,Z5687,Z1942,Z1942⟩,⟨(R u53 Z2756 53),Z7184,(R u53 Z2756 53),(R u53 Z2756 53)⟩⟩,⟨⟨(R u65 Z214 65),(R Z4114 u79 79),(R u65 Z214 65),(R u65 Z214 65)⟩,⟨(R u57 Z1253 57),(R Z5198 u106 106),(R u57 Z1253 57),(R u57 Z1253 57)⟩,⟨Z2068,Z5849,Z2068,Z2068⟩,⟨(R u57 Z2927 57),(R Z7439 u16 16),(R u57 Z2927 57),(R u57 Z2927 57)⟩⟩,⟨⟨Z500,(R Z4364 u91 91),Z500,Z500⟩,⟨Z1484,(R Z5353 u106 106),Z1484,Z1484⟩,⟨(R u111 (R u109 Z2323 109) 111),(R (R Z6626 u64 64) u128 128),(R u111 (R u109 Z2323 109) 111),(R u111 (R u109 Z2323 109) 111)⟩,⟨(R (R Z3205 u125 125) u128 128),Z7655,(R (R Z3205 u125 125) u128 128),(R (R Z3205 u125 125) u128 128)⟩⟩,⟨⟨(R u1 Z814 1),(R Z4582 u106 106),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R u65 Z1692 65),(R Z5497 u91 91),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨Z2585,Z6962,Z2585,Z2585⟩,Z3577⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3832,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u86 Z1128 86),(R Z4968 u79 79),(R u86 Z1128 86),(R u86 Z1128 86)⟩,⟨Z1968,(R Z5713 u106 106),Z1968,Z1968⟩,⟨(R u53 Z2808 53),(R (R Z7237 u64 64) u128 128),(R u53 Z2808 53),(R u53 Z2808 53)⟩⟩,⟨⟨(R Z329 u79 79),Z4230,(R Z329 u79 79),(R Z329 u79 79)⟩,⟨Z1312,Z5230,Z1312,Z1312⟩,⟨(R u121 (R u109 Z2126 109) 121),Z6066,(R u121 (R u109 Z2126 109) 121),(R u121 (R u109 Z2126 109) 121)⟩,⟨(R u57 Z2952 57),(R Z7464 u16 16),(R u57 Z2952 57),(R u57 Z2952 57)⟩⟩,⟨⟨(R u4 Z561 4),Z4416,(R u4 Z561 4),(R u4 Z561 4)⟩,⟨(R u32 Z1513 32),Z5401,(R u32 Z1513 32),(R u32 Z1513 32)⟩,⟨(R u14 Z2366 14),(R (R Z6778 u64 64) u128 128),(R u14 Z2366 14),(R u14 Z2366 14)⟩,⟨Z3337,Z7728,Z3337,Z3337⟩⟩,⟨⟨Z930,Z4656,Z930,Z930⟩,⟨Z1765,Z5533,Z1765,Z1765⟩,⟨Z2648,Z7023,Z2648,Z2648⟩,Z3619⟩⟩,⟨⟨⟨(R u4 (R u1 Z91 1) 4),Z3878,(R u4 (R u1 Z91 1) 4),(R u4 (R u1 Z91 1) 4)⟩,⟨Z1162,(R (R Z5002 u79 79) u106 106),Z1162,Z1162⟩,⟨Z2004,Z5752,Z2004,Z2004⟩,⟨(R u117 Z2846 117),(R Z7299 u16 16),(R u117 Z2846 117),(R u117 Z2846 117)⟩⟩,⟨⟨(R u68 Z372 68),(R Z4273 u106 106),(R u68 Z372 68),(R u68 Z372 68)⟩,⟨Z1337,Z5266,Z1337,Z1337⟩,⟨Z2191,(R Z6306 u16 16),Z2191,Z2191⟩,⟨(R u57 Z3014 57),(R (R Z7500 u64 64) u128 128),(R u57 Z3014 57),(R u57 Z3014 57)⟩⟩,⟨⟨(R u109 Z644 109),Z4506,(R u109 Z644 109),(R u109 Z644 109)⟩,⟨(R u32 Z1561 32),(R Z5443 u91 91),(R u32 Z1561 32),(R u32 Z1561 32)⟩,⟨(R u111 (R u109 Z2441 109) 111),(R (R Z6838 u64 64) u128 128),(R u111 (R u109 Z2441 109) 111),(R u111 (R u109 Z2441 109) 111)⟩,⟨Z3420,(R (R Z7793 u64 64) u128 128),Z3420,Z3420⟩⟩,⟨⟨(R u4 Z982 4),Z4702,(R u4 Z982 4),(R u4 Z982 4)⟩,⟨(R u4 Z1828 4),Z5567,(R u4 Z1828 4),(R u4 Z1828 4)⟩,⟨Z2698,(R Z7076 u16 16),Z2698,Z2698⟩,Z3688⟩⟩,⟨⟨⟨(R u68 Z167 68),(R Z4060 u79 79),(R u68 Z167 68),(R u68 Z167 68)⟩,⟨(R u32 Z1190 32),(R Z5027 u79 79),(R u32 Z1190 32),(R u32 Z1190 32)⟩,⟨Z2030,(R Z5788 u106 106),Z2030,Z2030⟩,⟨Z2901,(R (R Z7382 u64 64) u128 128),Z2901,Z2901⟩⟩,⟨⟨(R u65 Z428 65),(R Z4322 u91 91),(R u65 Z428 65),(R u65 Z428 65)⟩,⟨Z1396,Z5301,Z1396,Z1396⟩,⟨(R u111 Z2233 111),Z6418,(R u111 Z2233 111),(R u111 Z2233 111)⟩,⟨(R (R u124 Z3100 124) u128 128),Z7586,(R (R u124 Z3100 124) u128 128),(R (R u124 Z3100 124) u128 128)⟩⟩,⟨⟨(R (R u14 Z676 14) u16 16),Z4552,(R (R u14 Z676 14) u16 16),(R (R u14 Z676 14) u16 16)⟩,⟨(R (R (R Z1602 u79 79) u91 91) u96 96),(R (R Z5467 u91 91) u106 106),(R (R (R Z1602 u79 79) u91 91) u96 96),(R (R (R Z1602 u79 79) u91 91) u96 96)⟩,⟨(R u111 Z2489 111),Z6908,(R u111 Z2489 111),(R u111 Z2489 111)⟩,⟨Z3488,(R (R Z7842 u64 64) u128 128),Z3488,Z3488⟩⟩,⟨⟨Z1023,(R Z4923 u79 79),Z1023,Z1023⟩,⟨Z1865,Z5659,Z1865,Z1865⟩,⟨(R u53 Z2735 53),Z7138,(R u53 Z2735 53),(R u53 Z2735 53)⟩,Z3726⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3791,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R u86 Z1116 86),(R (R Z4952 u79 79) u91 91),(R u86 Z1116 86),(R u86 Z1116 86)⟩,⟨Z1949,Z5693,Z1949,Z1949⟩,⟨(R u117 Z2780 117),(R Z7192 u16 16),(R u117 Z2780 117),(R u117 Z2780 117)⟩⟩,⟨⟨(R Z251 u22 22),Z4190,(R Z251 u22 22),(R Z251 u22 22)⟩,⟨(R u121 Z1271 121),(R (R Z5212 u91 91) u106 106),(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨Z2073,Z5856,Z2073,Z2073⟩,⟨(R u121 Z2932 121),(R Z7447 u16 16),(R u121 Z2932 121),(R u121 Z2932 121)⟩⟩,⟨⟨Z515,Z4376,Z515,Z515⟩,⟨(R Z1496 u125 125),Z5361,(R Z1496 u125 125),(R Z1496 u125 125)⟩,⟨(R u111 (R u109 Z2332 109) 111),(R (R Z6697 u64 64) u128 128),(R u111 (R u109 Z2332 109) 111),(R u111 (R u109 Z2332 109) 111)⟩,⟨(R Z3209 u125 125),(R (R Z7672 u64 64) u128 128),(R Z3209 u125 125),(R Z3209 u125 125)⟩⟩,⟨⟨(R u65 Z851 65),Z4596,(R u65 Z851 65),(R u65 Z851 65)⟩,⟨Z1706,(R Z5504 u91 91),Z1706,Z1706⟩,⟨Z2607,Z6978,Z2607,Z2607⟩,Z3586⟩⟩,⟨⟨⟨Z35,Z3839,Z35,Z35⟩,⟨Z1135,(R Z4973 u79 79),Z1135,Z1135⟩,⟨Z1973,Z5720,Z1973,Z1973⟩,⟨(R u53 Z2818 53),(R (R Z7256 u64 64) u128 128),(R u53 Z2818 53),(R u53 Z2818 53)⟩⟩,⟨⟨Z334,Z4238,Z334,Z334⟩,⟨Z1317,Z5247,Z1317,Z1317⟩,⟨Z2145,Z6130,Z2145,Z2145⟩,⟨(R u57 Z2956 57),(R Z7470 u16 16),(R u57 Z2956 57),(R u57 Z2956 57)⟩⟩,⟨⟨(R u68 Z580 68),(R Z4473 u106 106),(R u68 Z580 68),(R u68 Z580 68)⟩,⟨Z1533,Z5413,Z1533,Z1533⟩,⟨(R u109 Z2377 109),(R Z6786 u16 16),(R u109 Z2377 109),(R u109 Z2377 109)⟩,⟨Z3352,(R (R Z7747 u64 64) u128 128),Z3352,Z3352⟩⟩,⟨⟨Z950,Z4668,Z950,Z950⟩,⟨Z1787,Z5540,Z1787,Z1787⟩,⟨Z2660,(R (R Z7033 u64 64) u128 128),Z2660,Z2660⟩,Z3641⟩⟩,⟨⟨⟨(R u68 (R u65 Z117 65) 68),Z3882,(R u68 (R u65 Z117 65) 68),(R u68 (R u65 Z117 65) 68)⟩,⟨Z1169,(R Z5008 u79 79),Z1169,Z1169⟩,⟨Z2009,(R Z5768 u106 106),Z2009,Z2009⟩,⟨Z2859,(R (R (R Z7306 u16 16) u64 64) u128 128),Z2859,Z2859⟩⟩,⟨⟨(R u68 Z379 68),Z4291,(R u68 Z379 68),(R u68 Z379 68)⟩,⟨Z1346,(R Z5272 u106 106),Z1346,Z1346⟩,⟨(R Z2210 u47 47),(R Z6322 u16 16),(R Z2210 u47 47),(R Z2210 u47 47)⟩,⟨(R u124 (R u121 Z3028 121) 124),(R (R Z7521 u64 64) u128 128),(R u124 (R u121 Z3028 121) 124),(R u124 (R u121 Z3028 121) 124)⟩⟩,⟨⟨(R u14 Z658 14),(R Z4513 u106 106),(R u14 Z658 14),(R u14 Z658 14)⟩,⟨Z1565,(R Z5448 u91 91),Z1565,Z1565⟩,⟨Z2465,(R (R Z6862 u64 64) u128 128),Z2465,Z2465⟩,⟨Z3427,Z7804,Z3427,Z3427⟩⟩,⟨⟨(R u4 Z989 4),Z4708,(R u4 Z989 4),(R u4 Z989 4)⟩,⟨(R u4 Z1836 4),Z5572,(R u4 Z1836 4),(R u4 Z1836 4)⟩,⟨(R u124 Z2706 124),Z7084,(R u124 Z2706 124),(R u124 Z2706 124)⟩,Z3707⟩⟩,⟨⟨⟨(R u68 Z171 68),(R Z4076 u79 79),(R u68 Z171 68),(R u68 Z171 68)⟩,⟨(R Z1205 u22 22),(R Z5038 u79 79),(R Z1205 u22 22),(R Z1205 u22 22)⟩,⟨Z2039,Z5809,Z2039,Z2039⟩,⟨Z2908,(R (R Z7394 u64 64) u128 128),Z2908,Z2908⟩⟩,⟨⟨Z440,(R (R Z4329 u91 91) u106 106),Z440,Z440⟩,⟨(R u124 Z1436 124),Z5312,(R u124 Z1436 124),(R u124 Z1436 124)⟩,⟨Z2242,Z6458,Z2242,Z2242⟩,⟨(R (R u124 Z3104 124) u128 128),Z7599,(R (R u124 Z3104 124) u128 128),(R (R u124 Z3104 124) u128 128)⟩⟩,⟨⟨Z719,(R Z4562 u106 106),Z719,Z719⟩,⟨(R u32 Z1607 32),(R Z5475 u91 91),(R u32 Z1607 32),(R u32 Z1607 32)⟩,⟨Z2498,(R Z6917 u16 16),Z2498,Z2498⟩,Z3501⟩,⟨⟨(R u117 (R u86 Z1058 86) 117),(R Z4928 u79 79),(R u117 (R u86 Z1058 86) 117),(R u117 (R u86 Z1058 86) 117)⟩,⟨(R u53 Z1881 53),(R Z5665 u106 106),(R u53 Z1881 53),(R u53 Z1881 53)⟩,⟨(R u117 Z2740 117),Z7148,(R u117 Z2740 117),(R u117 Z2740 117)⟩,Z3756⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3806,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u86 Z1120 86),(R (R Z4957 u79 79) u91 91),(R u86 Z1120 86),(R u86 Z1120 86)⟩,⟨Z1954,Z5700,Z1954,Z1954⟩,⟨(R u117 Z2784 117),(R Z7196 u16 16),(R u117 Z2784 117),(R u117 Z2784 117)⟩⟩,⟨⟨Z281,Z4200,Z281,Z281⟩,⟨Z1288,(R Z5220 u91 91),Z1288,Z1288⟩,⟨Z2079,Z5864,Z2079,Z2079⟩,⟨(R u121 Z2937 121),(R Z7453 u16 16),(R u121 Z2937 121),(R u121 Z2937 121)⟩⟩,⟨⟨(R Z543 u91 91),Z4388,(R Z543 u91 91),(R Z543 u91 91)⟩,⟨Z1500,Z5371,Z1500,Z1500⟩,⟨Z2348,Z6727,Z2348,Z2348⟩,⟨(R (R Z3234 u47 47) u64 64),(R (R Z7687 u64 64) u128 128),(R (R Z3234 u47 47) u64 64),(R (R Z3234 u47 47) u64 64)⟩⟩,⟨⟨(R Z887 u22 22),Z4613,(R Z887 u22 22),(R Z887 u22 22)⟩,⟨Z1734,(R Z5522 u106 106),Z1734,Z1734⟩,⟨Z2611,(R (R Z6991 u64 64) u128 128),Z2611,Z2611⟩,Z3594⟩⟩,⟨⟨⟨(R u4 (R u1 Z39 1) 4),Z3861,(R u4 (R u1 Z39 1) 4),(R u4 (R u1 Z39 1) 4)⟩,⟨Z1151,(R Z4978 u79 79),Z1151,Z1151⟩,⟨Z1977,Z5733,Z1977,Z1977⟩,⟨(R u53 Z2822 53),Z7274,(R u53 Z2822 53),(R u53 Z2822 53)⟩⟩,⟨⟨(R u4 Z346 4),Z4250,(R u4 Z346 4),(R u4 Z346 4)⟩,⟨Z1326,Z5254,Z1326,Z1326⟩,⟨Z2154,Z6182,Z2154,Z2154⟩,⟨(R u121 Z2977 121),(R (R (R Z7478 u16 16) u64 64) u128 128),(R u121 Z2977 121),(R u121 Z2977 121)⟩⟩,⟨⟨(R u68 Z587 68),Z4488,(R u68 Z587 68),(R u68 Z587 68)⟩,⟨Z1553,(R Z5420 u91 91),Z1553,Z1553⟩,⟨(R u111 (R u109 Z2428 109) 111),(R (R (R Z6792 u16 16) u64 64) u128 128),(R u111 (R u109 Z2428 109) 111),(R u111 (R u109 Z2428 109) 111)⟩,⟨Z3359,(R (R Z7762 u64 64) u128 128),Z3359,Z3359⟩⟩,⟨⟨(R Z967 u91 91),Z4674,(R Z967 u91 91),(R Z967 u91 91)⟩,⟨Z1814,(R Z5546 u106 106),Z1814,Z1814⟩,⟨Z2665,(R Z7053 u16 16),Z2665,Z2665⟩,Z3674⟩⟩,⟨⟨⟨(R u68 Z159 68),Z3886,(R u68 Z159 68),(R u68 Z159 68)⟩,⟨Z1176,(R (R Z5014 u79 79) u106 106),Z1176,Z1176⟩,⟨(R u111 Z2014 111),(R Z5773 u106 106),(R u111 Z2014 111),(R u111 Z2014 111)⟩,⟨(R Z2883 u64 64),(R (R Z7342 u64 64) u128 128),(R Z2883 u64 64),(R Z2883 u64 64)⟩⟩,⟨⟨(R u1 Z392 1),Z4298,(R u1 Z392 1),(R u1 Z392 1)⟩,⟨Z1355,Z5278,Z1355,Z1355⟩,⟨(R u111 Z2216 111),(R Z6342 u16 16),(R u111 Z2216 111),(R u111 Z2216 111)⟩,⟨(R u124 Z3086 124),(R (R Z7563 u64 64) u128 128),(R u124 Z3086 124),(R u124 Z3086 124)⟩⟩,⟨⟨(R u14 Z662 14),Z4528,(R u14 Z662 14),(R u14 Z662 14)⟩,⟨Z1569,(R (R Z5454 u91 91) u106 106),Z1569,Z1569⟩,⟨(R (R (R Z2478 u16 16) u47 47) u64 64),(R (R Z6880 u64 64) u128 128),(R (R (R Z2478 u16 16) u47 47) u64 64),(R (R (R Z2478 u16 16) u47 47) u64 64)⟩,⟨Z3455,(R (R Z7817 u64 64) u128 128),Z3455,Z3455⟩⟩,⟨⟨(R u68 Z1004 68),Z4716,(R u68 Z1004 68),(R u68 Z1004 68)⟩,⟨(R u68 Z1853 68),Z5579,(R u68 Z1853 68),(R u68 Z1853 68)⟩,⟨(R u53 Z2721 53),Z7103,(R u53 Z2721 53),(R u53 Z2721 53)⟩,Z3713⟩⟩,⟨⟨⟨(R u1 Z176 1),(R Z4088 u79 79),(R u1 Z176 1),(R u1 Z176 1)⟩,⟨Z1218,(R Z5046 u79 79),Z1218,Z1218⟩,⟨Z2050,Z5838,Z2050,Z2050⟩,⟨(R u57 Z2914 57),(R Z7412 u16 16),(R u57 Z2914 57),(R u57 Z2914 57)⟩⟩,⟨⟨Z464,(R Z4344 u91 91),Z464,Z464⟩,⟨Z1470,Z5328,Z1470,Z1470⟩,⟨(R Z2268 u60 60),Z6502,(R Z2268 u60 60),(R Z2268 u60 60)⟩,⟨Z3158,(R (R Z7617 u64 64) u128 128),Z3158,Z3158⟩⟩,⟨⟨(R (R Z730 u16 16) u47 47),(R Z4567 u106 106),(R (R Z730 u16 16) u47 47),(R (R Z730 u16 16) u47 47)⟩,⟨(R u32 (R Z1627 u16 16) 32),(R Z5480 u91 91),(R u32 (R Z1627 u16 16) 32),(R u32 (R Z1627 u16 16) 32)⟩,⟨(R u121 (R u117 Z2538 117) 121),(R Z6936 u16 16),(R u121 (R u117 Z2538 117) 121),(R u121 (R u117 Z2538 117) 121)⟩,Z3542⟩,⟨⟨(R u117 Z1065 117),(R Z4933 u79 79),(R u117 Z1065 117),(R u117 Z1065 117)⟩,⟨(R u117 Z1907 117),(R Z5670 u106 106),(R u117 Z1907 117),(R u117 Z1907 117)⟩,⟨(R u117 Z2745 117),(R (R Z7157 u64 64) u128 128),(R u117 Z2745 117),(R u117 Z2745 117)⟩,Z3761⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3828,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R u86 Z1124 86),(R (R Z4962 u79 79) u91 91),(R u86 Z1124 86),(R u86 Z1124 86)⟩,⟨Z1962,Z5707,Z1962,Z1962⟩,⟨(R u117 (R u86 Z2788 86) 117),(R (R (R Z7201 u16 16) u64 64) u128 128),(R u117 (R u86 Z2788 86) 117),(R u117 (R u86 Z2788 86) 117)⟩⟩,⟨⟨Z302,(R Z4213 u106 106),Z302,Z302⟩,⟨Z1302,(R Z5225 u106 106),Z1302,Z1302⟩,⟨(R u57 Z2086 57),(R Z5970 u16 16),(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨(R u121 Z2944 121),(R Z7457 u16 16),(R u121 Z2944 121),(R u121 Z2944 121)⟩⟩,⟨⟨(R u4 Z548 4),Z4404,(R u4 Z548 4),(R u4 Z548 4)⟩,⟨(R u14 Z1506 14),(R Z5381 u106 106),(R u14 Z1506 14),(R u14 Z1506 14)⟩,⟨Z2362,(R (R Z6747 u64 64) u128 128),Z2362,Z2362⟩,⟨(R u111 Z3257 111),(R (R Z7704 u64 64) u128 128),(R u111 Z3257 111),(R u111 Z3257 111)⟩⟩,⟨⟨(R u86 Z908 86),Z4620,(R u86 Z908 86),(R u86 Z908 86)⟩,⟨Z1761,Z5527,Z1761,Z1761⟩,⟨Z2635,Z7012,Z2635,Z2635⟩,Z3614⟩⟩,⟨⟨⟨(R u68 (R u65 Z65 65) 68),Z3874,(R u68 (R u65 Z65 65) 68),(R u68 (R u65 Z65 65) 68)⟩,⟨Z1157,(R Z4995 u79 79),Z1157,Z1157⟩,⟨(R Z1998 u47 47),Z5743,(R Z1998 u47 47),(R Z1998 u47 47)⟩,⟨(R u117 Z2836 117),(R (R Z7286 u64 64) u128 128),(R u117 Z2836 117),(R u117 Z2836 117)⟩⟩,⟨⟨(R u68 Z365 68),Z4266,(R u68 Z365 68),(R u68 Z365 68)⟩,⟨Z1331,Z5261,Z1331,Z1331⟩,⟨Z2160,(R (R Z6230 u64 64) u128 128),Z2160,Z2160⟩,⟨(R u57 Z3010 57),(R (R (R Z7488 u16 16) u64 64) u128 128),(R u57 Z3010 57),(R u57 Z3010 57)⟩⟩,⟨⟨Z595,Z4496,Z595,Z595⟩,⟨(R u32 Z1557 32),(R Z5426 u91 91),(R u32 Z1557 32),(R u32 Z1557 32)⟩,⟨(R u111 Z2433 111),Z6814,(R u111 Z2433 111),(R u111 Z2433 111)⟩,⟨Z3385,Z7777,Z3385,Z3385⟩⟩,⟨⟨(R u4 Z973 4),Z4690,(R u4 Z973 4),(R u4 Z973 4)⟩,⟨Z1818,Z5552,Z1818,Z1818⟩,⟨Z2678,(R Z7072 u16 16),Z2678,Z2678⟩,Z3680⟩⟩,⟨⟨⟨(R u68 Z163 68),Z3970,(R u68 Z163 68),(R u68 Z163 68)⟩,⟨Z1180,(R (R Z5019 u79 79) u106 106),Z1180,Z1180⟩,⟨(R u111 Z2021 111),(R Z5781 u106 106),(R u111 Z2021 111),(R u111 Z2021 111)⟩,⟨Z2892,(R (R Z7369 u64 64) u128 128),Z2892,Z2892⟩⟩,⟨⟨(R u65 Z421 65),Z4308,(R u65 Z421 65),(R u65 Z421 65)⟩,⟨Z1366,Z5293,Z1366,Z1366⟩,⟨(R u111 Z2222 111),Z6402,(R u111 Z2222 111),(R u111 Z2222 111)⟩,⟨(R u124 Z3093 124),Z7579,(R u124 Z3093 124),(R u124 Z3093 124)⟩⟩,⟨⟨(R u14 Z672 14),Z4545,(R u14 Z672 14),(R u14 Z672 14)⟩,⟨Z1573,(R Z5460 u91 91),Z1573,Z1573⟩,⟨(R u111 Z2482 111),Z6895,(R u111 Z2482 111),(R u111 Z2482 111)⟩,⟨Z3463,(R (R Z7829 u64 64) u128 128),Z3463,Z3463⟩⟩,⟨⟨(R u68 Z1012 68),Z4730,(R u68 Z1012 68),(R u68 Z1012 68)⟩,⟨(R u68 Z1860 68),Z5586,(R u68 Z1860 68),(R u68 Z1860 68)⟩,⟨(R u53 Z2725 53),Z7120,(R u53 Z2725 53),(R u53 Z2725 53)⟩,Z3721⟩⟩,⟨⟨⟨(R u65 Z207 65),(R Z4104 u79 79),(R u65 Z207 65),(R u65 Z207 65)⟩,⟨Z1235,(R Z5053 u79 79),Z1235,Z1235⟩,⟨Z2062,Z5843,Z2062,Z2062⟩,⟨(R u57 Z2920 57),(R Z7428 u16 16),(R u57 Z2920 57),(R u57 Z2920 57)⟩⟩,⟨⟨(R Z490 u106 106),(R Z4354 u91 91),(R Z490 u106 106),(R Z490 u106 106)⟩,⟨Z1476,Z5336,Z1476,Z1476⟩,⟨(R u124 Z2285 124),Z6550,(R u124 Z2285 124),(R u124 Z2285 124)⟩,⟨(R Z3182 u64 64),(R (R Z7629 u64 64) u128 128),(R Z3182 u64 64),(R Z3182 u64 64)⟩⟩,⟨⟨(R (R (R Z807 u78 78) u79 79) u96 96),(R Z4573 u106 106),(R (R (R Z807 u78 78) u79 79) u96 96),(R (R (R Z807 u78 78) u79 79) u96 96)⟩,⟨(R (R u32 (R Z1631 u16 16) 32) u64 64),(R Z5492 u91 91),(R (R u32 (R Z1631 u16 16) 32) u64 64),(R (R u32 (R Z1631 u16 16) 32) u64 64)⟩,⟨Z2560,(R Z6942 u16 16),Z2560,Z2560⟩,Z3566⟩,⟨⟨(R u86 Z1104 86),(R Z4938 u79 79),(R u86 Z1104 86),(R u86 Z1104 86)⟩,⟨Z1924,Z5675,Z1924,Z1924⟩,⟨(R (R u117 Z2752 117) u125 125),Z7168,(R (R u117 Z2752 117) u125 125),(R (R u117 Z2752 117) u125 125)⟩,Z3775⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z13 1),Z3786,(R u1 Z13 1),(R u1 Z13 1)⟩,⟨(R u86 Z1113 86),(R Z4948 u79 79),(R u86 Z1113 86),(R u86 Z1113 86)⟩,⟨Z1945,Z5689,Z1945,Z1945⟩,⟨(R u53 Z2758 53),(R (R Z7187 u64 64) u128 128),(R u53 Z2758 53),(R u53 Z2758 53)⟩⟩,⟨⟨(R u65 Z218 65),(R Z4116 u79 79),(R u65 Z218 65),(R u65 Z218 65)⟩,⟨(R u57 Z1254 57),Z5207,(R u57 Z1254 57),(R u57 Z1254 57)⟩,⟨Z2070,Z5852,Z2070,Z2070⟩,⟨(R u57 Z2928 57),(R (R (R Z7443 u16 16) u64 64) u128 128),(R u57 Z2928 57),(R u57 Z2928 57)⟩⟩,⟨⟨Z506,(R Z4366 u91 91),Z506,Z506⟩,⟨Z1485,Z5354,Z1485,Z1485⟩,⟨(R u111 (R u109 Z2325 109) 111),(R (R Z6650 u64 64) u128 128),(R u111 (R u109 Z2325 109) 111),(R u111 (R u109 Z2325 109) 111)⟩,⟨(R (R Z3206 u125 125) u128 128),Z7656,(R (R Z3206 u125 125) u128 128),(R (R Z3206 u125 125) u128 128)⟩⟩,⟨⟨(R u65 Z840 65),(R Z4584 u106 106),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R u65 Z1694 65),(R Z5498 u91 91),(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨Z2598,Z6967,Z2598,Z2598⟩,Z3578⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3833,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z1129,(R (R Z4969 u79 79) u106 106),Z1129,Z1129⟩,⟨Z1970,(R Z5715 u106 106),Z1970,Z1970⟩,⟨(R u53 Z2809 53),Z7242,(R u53 Z2809 53),(R u53 Z2809 53)⟩⟩,⟨⟨Z330,Z4233,Z330,Z330⟩,⟨Z1313,Z5231,Z1313,Z1313⟩,⟨(R u121 (R u109 Z2128 109) 121),(R (R Z6098 u64 64) u128 128),(R u121 (R u109 Z2128 109) 121),(R u121 (R u109 Z2128 109) 121)⟩,⟨(R u57 Z2953 57),(R (R (R Z7467 u16 16) u64 64) u128 128),(R u57 Z2953 57),(R u57 Z2953 57)⟩⟩,⟨⟨(R u4 Z566 4),Z4418,(R u4 Z566 4),(R u4 Z566 4)⟩,⟨(R u32 (R u14 Z1516 14) 32),Z5402,(R u32 (R u14 Z1516 14) 32),(R u32 (R u14 Z1516 14) 32)⟩,⟨(R u14 Z2367 14),(R Z6781 u16 16),(R u14 Z2367 14),(R u14 Z2367 14)⟩,⟨Z3339,(R (R Z7729 u64 64) u128 128),Z3339,Z3339⟩⟩,⟨⟨Z935,Z4658,Z935,Z935⟩,⟨Z1773,Z5535,Z1773,Z1773⟩,⟨Z2649,(R (R Z7026 u64 64) u128 128),Z2649,Z2649⟩,Z3620⟩⟩,⟨⟨⟨(R u4 (R u1 Z92 1) 4),Z3879,(R u4 (R u1 Z92 1) 4),(R u4 (R u1 Z92 1) 4)⟩,⟨Z1163,(R Z5003 u79 79),Z1163,Z1163⟩,⟨(R u111 Z2005 111),(R Z5754 u106 106),(R u111 Z2005 111),(R u111 Z2005 111)⟩,⟨(R u117 Z2847 117),(R Z7301 u16 16),(R u117 Z2847 117),(R u117 Z2847 117)⟩⟩,⟨⟨(R u68 Z373 68),(R Z4274 u106 106),(R u68 Z373 68),(R u68 Z373 68)⟩,⟨Z1338,Z5267,Z1338,Z1338⟩,⟨Z2193,(R Z6310 u16 16),Z2193,Z2193⟩,⟨(R u57 Z3015 57),Z7508,(R u57 Z3015 57),(R u57 Z3015 57)⟩⟩,⟨⟨(R u109 Z645 109),Z4508,(R u109 Z645 109),(R u109 Z645 109)⟩,⟨(R u32 Z1562 32),(R (R Z5444 u91 91) u106 106),(R u32 Z1562 32),(R u32 Z1562 32)⟩,⟨(R u111 Z2444 111),(R (R Z6847 u64 64) u128 128),(R u111 Z2444 111),(R u111 Z2444 111)⟩,⟨Z3422,(R (R Z7796 u64 64) u128 128),Z3422,Z3422⟩⟩,⟨⟨(R u4 Z984 4),Z4704,(R u4 Z984 4),(R u4 Z984 4)⟩,⟨(R u4 Z1831 4),Z5568,(R u4 Z1831 4),(R u4 Z1831 4)⟩,⟨(R u124 Z2700 124),(R Z7077 u16 16),(R u124 Z2700 124),(R u124 Z2700 124)⟩,Z3689⟩⟩,⟨⟨⟨(R u68 Z168 68),(R (R Z4064 u79 79) u91 91),(R u68 Z168 68),(R u68 Z168 68)⟩,⟨(R u32 Z1191 32),(R Z5028 u79 79),(R u32 Z1191 32),(R u32 Z1191 32)⟩,⟨Z2032,Z5798,Z2032,Z2032⟩,⟨Z2904,Z7384,Z2904,Z2904⟩⟩,⟨⟨(R u65 Z430 65),(R Z4324 u91 91),(R u65 Z430 65),(R u65 Z430 65)⟩,⟨(R u32 Z1400 32),Z5302,(R u32 Z1400 32),(R u32 Z1400 32)⟩,⟨(R u111 Z2234 111),Z6422,(R u111 Z2234 111),(R u111 Z2234 111)⟩,⟨(R (R u124 Z3101 124) u128 128),(R (R Z7587 u64 64) u128 128),(R (R u124 Z3101 124) u128 128),(R (R u124 Z3101 124) u128 128)⟩⟩,⟨⟨(R (R u14 Z678 14) u16 16),(R Z4553 u106 106),(R (R u14 Z678 14) u16 16),(R (R u14 Z678 14) u16 16)⟩,⟨(R (R Z1603 u79 79) u96 96),(R (R Z5469 u91 91) u106 106),(R (R Z1603 u79 79) u96 96),(R (R Z1603 u79 79) u96 96)⟩,⟨Z2491,Z6910,Z2491,Z2491⟩,⟨Z3489,(R (R Z7845 u64 64) u128 128),Z3489,Z3489⟩⟩,⟨⟨(R u53 Z1038 53),(R Z4925 u79 79),(R u53 Z1038 53),(R u53 Z1038 53)⟩,⟨Z1871,Z5661,Z1871,Z1871⟩,⟨(R u53 Z2736 53),Z7139,(R u53 Z2736 53),(R u53 Z2736 53)⟩,Z3727⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3792,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R u86 Z1117 86),(R (R Z4954 u79 79) u91 91),(R u86 Z1117 86),(R u86 Z1117 86)⟩,⟨Z1950,Z5694,Z1950,Z1950⟩,⟨(R u117 Z2781 117),(R Z7193 u16 16),(R u117 Z2781 117),(R u117 Z2781 117)⟩⟩,⟨⟨(R u86 Z264 86),Z4192,(R u86 Z264 86),(R u86 Z264 86)⟩,⟨(R u121 Z1279 121),(R Z5215 u91 91),(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨Z2076,Z5858,Z2076,Z2076⟩,⟨(R u121 Z2933 121),(R Z7449 u16 16),(R u121 Z2933 121),(R u121 Z2933 121)⟩⟩,⟨⟨Z517,Z4380,Z517,Z517⟩,⟨(R Z1497 u125 125),(R Z5363 u106 106),(R Z1497 u125 125),(R Z1497 u125 125)⟩,⟨(R u111 (R u109 Z2334 109) 111),(R (R Z6698 u64 64) u128 128),(R u111 (R u109 Z2334 109) 111),(R u111 (R u109 Z2334 109) 111)⟩,⟨Z3211,(R (R Z7677 u64 64) u128 128),Z3211,Z3211⟩⟩,⟨⟨Z859,Z4601,Z859,Z859⟩,⟨Z1712,(R Z5505 u91 91),Z1712,Z1712⟩,⟨Z2608,(R (R Z6981 u64 64) u128 128),Z2608,Z2608⟩,Z3589⟩⟩,⟨⟨⟨(R u4 (R u1 Z36 1) 4),Z3840,(R u4 (R u1 Z36 1) 4),(R u4 (R u1 Z36 1) 4)⟩,⟨Z1137,(R Z4974 u79 79),Z1137,Z1137⟩,⟨Z1974,Z5721,Z1974,Z1974⟩,⟨(R u53 Z2819 53),Z7259,(R u53 Z2819 53),(R u53 Z2819 53)⟩⟩,⟨⟨(R u4 Z335 4),Z4240,(R u4 Z335 4),(R u4 Z335 4)⟩,⟨Z1319,(R Z5248 u106 106),Z1319,Z1319⟩,⟨Z2147,Z6138,Z2147,Z2147⟩,⟨(R u124 (R u121 Z2973 121) 124),(R (R (R Z7473 u16 16) u64 64) u128 128),(R u124 (R u121 Z2973 121) 124),(R u124 (R u121 Z2973 121) 124)⟩⟩,⟨⟨(R u68 Z581 68),(R Z4474 u106 106),(R u68 Z581 68),(R u68 Z581 68)⟩,⟨(R u86 Z1535 86),Z5414,(R u86 Z1535 86),(R u86 Z1535 86)⟩,⟨(R u109 Z2382 109),(R Z6787 u16 16),(R u109 Z2382 109),(R u109 Z2382 109)⟩,⟨Z3353,Z7750,Z3353,Z3353⟩⟩,⟨⟨Z956,Z4670,Z956,Z956⟩,⟨Z1788,Z5541,Z1788,Z1788⟩,⟨Z2661,(R (R Z7036 u64 64) u128 128),Z2661,Z2661⟩,Z3647⟩⟩,⟨⟨⟨(R u68 (R u65 Z118 65) 68),Z3883,(R u68 (R u65 Z118 65) 68),(R u68 (R u65 Z118 65) 68)⟩,⟨Z1172,(R Z5010 u79 79),Z1172,Z1172⟩,⟨Z2010,(R Z5769 u106 106),Z2010,Z2010⟩,⟨Z2878,(R (R Z7319 u64 64) u128 128),Z2878,Z2878⟩⟩,⟨⟨Z384,Z4293,Z384,Z384⟩,⟨Z1347,(R Z5273 u106 106),Z1347,Z1347⟩,⟨(R Z2212 u47 47),(R Z6326 u16 16),(R Z2212 u47 47),(R Z2212 u47 47)⟩,⟨(R u121 Z3036 121),(R (R Z7530 u64 64) u128 128),(R u121 Z3036 121),(R u121 Z3036 121)⟩⟩,⟨⟨(R u14 Z659 14),(R Z4516 u106 106),(R u14 Z659 14),(R u14 Z659 14)⟩,⟨Z1566,(R Z5450 u91 91),Z1566,Z1566⟩,⟨(R (R Z2475 u47 47) u64 64),Z6865,(R (R Z2475 u47 47) u64 64),(R (R Z2475 u47 47) u64 64)⟩,⟨Z3428,(R (R Z7807 u64 64) u128 128),Z3428,Z3428⟩⟩,⟨⟨(R u4 Z990 4),Z4713,(R u4 Z990 4),(R u4 Z990 4)⟩,⟨(R u4 Z1838 4),Z5575,(R u4 Z1838 4),(R u4 Z1838 4)⟩,⟨(R u124 Z2709 124),Z7088,(R u124 Z2709 124),(R u124 Z2709 124)⟩,Z3708⟩⟩,⟨⟨⟨(R u68 Z172 68),(R Z4080 u79 79),(R u68 Z172 68),(R u68 Z172 68)⟩,⟨(R u86 Z1209 86),(R Z5040 u79 79),(R u86 Z1209 86),(R u86 Z1209 86)⟩,⟨Z2044,Z5812,Z2044,Z2044⟩,⟨(R Z2909 u128 128),(R (R Z7397 u64 64) u128 128),(R Z2909 u128 128),(R Z2909 u128 128)⟩⟩,⟨⟨(R u14 Z453 14),(R (R Z4330 u91 91) u106 106),(R u14 Z453 14),(R u14 Z453 14)⟩,⟨(R (R Z1441 u91 91) u96 96),(R (R Z5317 u91 91) u106 106),(R (R Z1441 u91 91) u96 96),(R (R Z1441 u91 91) u96 96)⟩,⟨Z2243,(R (R Z6490 u64 64) u128 128),Z2243,Z2243⟩,⟨(R u57 (R u53 Z3110 53) 57),Z7601,(R u57 (R u53 Z3110 53) 57),(R u57 (R u53 Z3110 53) 57)⟩⟩,⟨⟨Z722,(R Z4564 u106 106),Z722,Z722⟩,⟨(R u32 Z1608 32),(R Z5476 u91 91),(R u32 Z1608 32),(R u32 Z1608 32)⟩,⟨(R Z2506 u128 128),Z6928,(R Z2506 u128 128),(R Z2506 u128 128)⟩,Z3503⟩,⟨⟨(R u117 (R u86 Z1059 86) 117),(R Z4930 u79 79),(R u117 (R u86 Z1059 86) 117),(R u117 (R u86 Z1059 86) 117)⟩,⟨(R u117 Z1900 117),(R Z5666 u106 106),(R u117 Z1900 117),(R u117 Z1900 117)⟩,⟨(R u117 Z2741 117),Z7150,(R u117 Z2741 117),(R u117 Z2741 117)⟩,Z3758⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3823,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R u86 Z1121 86),(R (R Z4959 u79 79) u91 91),(R u86 Z1121 86),(R u86 Z1121 86)⟩,⟨Z1957,Z5701,Z1957,Z1957⟩,⟨(R u117 Z2785 117),(R Z7197 u16 16),(R u117 Z2785 117),(R u117 Z2785 117)⟩⟩,⟨⟨Z289,Z4206,Z289,Z289⟩,⟨Z1290,(R Z5221 u91 91),Z1290,Z1290⟩,⟨Z2080,Z5865,Z2080,Z2080⟩,⟨(R u121 Z2938 121),(R Z7454 u16 16),(R u121 Z2938 121),(R u121 Z2938 121)⟩⟩,⟨⟨(R (R Z544 u79 79) u91 91),Z4396,(R (R Z544 u79 79) u91 91),(R (R Z544 u79 79) u91 91)⟩,⟨(R u32 Z1501 32),(R Z5375 u106 106),(R u32 Z1501 32),(R u32 Z1501 32)⟩,⟨Z2359,(R (R Z6730 u64 64) u128 128),Z2359,Z2359⟩,⟨(R (R Z3235 u47 47) u64 64),(R (R Z7696 u64 64) u128 128),(R (R Z3235 u47 47) u64 64),(R (R Z3235 u47 47) u64 64)⟩⟩,⟨⟨(R Z890 u22 22),Z4614,(R Z890 u22 22),(R Z890 u22 22)⟩,⟨Z1738,Z5523,Z1738,Z1738⟩,⟨Z2613,(R (R Z7000 u64 64) u128 128),Z2613,Z2613⟩,Z3595⟩⟩,⟨⟨⟨(R u68 (R u65 Z62 65) 68),Z3866,(R u68 (R u65 Z62 65) 68),(R u68 (R u65 Z62 65) 68)⟩,⟨Z1153,(R Z4991 u79 79),Z1153,Z1153⟩,⟨Z1981,Z5734,Z1981,Z1981⟩,⟨(R u117 Z2833 117),(R (R Z7277 u64 64) u128 128),(R u117 Z2833 117),(R u117 Z2833 117)⟩⟩,⟨⟨(R u4 Z347 4),Z4252,(R u4 Z347 4),(R u4 Z347 4)⟩,⟨Z1328,Z5257,Z1328,Z1328⟩,⟨Z2157,Z6190,Z2157,Z2157⟩,⟨(R u121 Z2979 121),(R Z7479 u16 16),(R u121 Z2979 121),(R u121 Z2979 121)⟩⟩,⟨⟨(R u68 Z589 68),Z4490,(R u68 Z589 68),(R u68 Z589 68)⟩,⟨(R u32 Z1554 32),(R (R Z5421 u91 91) u106 106),(R u32 Z1554 32),(R u32 Z1554 32)⟩,⟨(R u111 (R u109 Z2429 109) 111),Z6798,(R u111 (R u109 Z2429 109) 111),(R u111 (R u109 Z2429 109) 111)⟩,⟨Z3373,(R (R Z7765 u64 64) u128 128),Z3373,Z3373⟩⟩,⟨⟨(R Z968 u91 91),Z4678,(R Z968 u91 91),(R Z968 u91 91)⟩,⟨Z1815,(R Z5547 u106 106),Z1815,Z1815⟩,⟨Z2666,(R (R Z7067 u64 64) u128 128),Z2666,Z2666⟩,Z3675⟩⟩,⟨⟨⟨(R u68 Z160 68),Z3911,(R u68 Z160 68),(R u68 Z160 68)⟩,⟨Z1177,(R (R Z5015 u79 79) u106 106),Z1177,Z1177⟩,⟨Z2016,(R Z5775 u106 106),Z2016,Z2016⟩,⟨(R Z2884 u64 64),(R (R Z7352 u64 64) u128 128),(R Z2884 u64 64),(R Z2884 u64 64)⟩⟩,⟨⟨(R u1 Z398 1),Z4300,(R u1 Z398 1),(R u1 Z398 1)⟩,⟨Z1358,Z5281,Z1358,Z1358⟩,⟨Z2217,(R (R (R Z6346 u16 16) u64 64) u128 128),Z2217,Z2217⟩,⟨(R u124 Z3087 124),Z7574,(R u124 Z3087 124),(R u124 Z3087 124)⟩⟩,⟨⟨(R u14 Z669 14),Z4532,(R u14 Z669 14),(R u14 Z669 14)⟩,⟨Z1570,(R Z5455 u91 91),Z1570,Z1570⟩,⟨(R (R (R Z2479 u16 16) u47 47) u64 64),(R (R Z6883 u64 64) u128 128),(R (R (R Z2479 u16 16) u47 47) u64 64),(R (R (R Z2479 u16 16) u47 47) u64 64)⟩,⟨Z3456,Z7819,Z3456,Z3456⟩⟩,⟨⟨(R u68 Z1006 68),Z4718,(R u68 Z1006 68),(R u68 Z1006 68)⟩,⟨(R u68 Z1854 68),Z5580,(R u68 Z1854 68),(R u68 Z1854 68)⟩,⟨(R u53 Z2722 53),Z7109,(R u53 Z2722 53),(R u53 Z2722 53)⟩,Z3716⟩⟩,⟨⟨⟨(R u1 Z186 1),(R Z4096 u79 79),(R u1 Z186 1),(R u1 Z186 1)⟩,⟨(R u86 Z1221 86),(R Z5047 u79 79),(R u86 Z1221 86),(R u86 Z1221 86)⟩,⟨Z2052,Z5839,Z2052,Z2052⟩,⟨(R u57 Z2916 57),(R Z7414 u16 16),(R u57 Z2916 57),(R u57 Z2916 57)⟩⟩,⟨⟨Z469,(R Z4346 u91 91),Z469,Z469⟩,⟨Z1471,Z5329,Z1471,Z1471⟩,⟨(R u124 Z2274 124),Z6510,(R u124 Z2274 124),(R u124 Z2274 124)⟩,⟨(R Z3179 u64 64),Z7619,(R Z3179 u64 64),(R Z3179 u64 64)⟩⟩,⟨⟨(R Z731 u47 47),(R Z4569 u106 106),(R Z731 u47 47),(R Z731 u47 47)⟩,⟨(R (R u32 Z1628 32) u64 64),(R Z5488 u91 91),(R (R u32 Z1628 32) u64 64),(R (R u32 Z1628 32) u64 64)⟩,⟨(R u121 (R u117 Z2544 117) 121),(R Z6937 u16 16),(R u121 (R u117 Z2544 117) 121),(R u121 (R u117 Z2544 117) 121)⟩,Z3543⟩,⟨⟨(R u117 Z1067 117),(R Z4935 u79 79),(R u117 Z1067 117),(R u117 Z1067 117)⟩,⟨(R u117 (R u109 Z1911 109) 117),(R Z5671 u106 106),(R u117 (R u109 Z1911 109) 117),(R u117 (R u109 Z1911 109) 117)⟩,⟨(R u117 Z2747 117),Z7159,(R u117 Z2747 117),(R u117 Z2747 117)⟩,Z3762⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3829,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u86 Z1125 86),(R (R Z4964 u79 79) u91 91),(R u86 Z1125 86),(R u86 Z1125 86)⟩,⟨Z1963,(R Z5710 u106 106),Z1963,Z1963⟩,⟨(R u117 (R u86 Z2789 86) 117),Z7221,(R u117 (R u86 Z2789 86) 117),(R u117 (R u86 Z2789 86) 117)⟩⟩,⟨⟨Z303,(R Z4214 u106 106),Z303,Z303⟩,⟨Z1305,Z5226,Z1305,Z1305⟩,⟨(R u121 (R u109 Z2121 109) 121),Z5986,(R u121 (R u109 Z2121 109) 121),(R u121 (R u109 Z2121 109) 121)⟩,⟨(R (R u121 Z2945 121) u125 125),(R Z7459 u16 16),(R (R u121 Z2945 121) u125 125),(R (R u121 Z2945 121) u125 125)⟩⟩,⟨⟨(R u4 Z554 4),Z4406,(R u4 Z554 4),(R u4 Z554 4)⟩,⟨Z1507,Z5386,Z1507,Z1507⟩,⟨(R u14 Z2363 14),(R Z6749 u16 16),(R u14 Z2363 14),(R u14 Z2363 14)⟩,⟨(R (R Z3259 u125 125) u128 128),Z7708,(R (R Z3259 u125 125) u128 128),(R (R Z3259 u125 125) u128 128)⟩⟩,⟨⟨Z914,Z4650,Z914,Z914⟩,⟨(R Z1762 u106 106),Z5528,(R Z1762 u106 106),(R Z1762 u106 106)⟩,⟨Z2639,(R (R Z7015 u64 64) u128 128),Z2639,Z2639⟩,Z3615⟩⟩,⟨⟨⟨Z88,Z3875,Z88,Z88⟩,⟨Z1158,(R Z4998 u79 79),Z1158,Z1158⟩,⟨(R Z2001 u47 47),Z5745,(R Z2001 u47 47),(R Z2001 u47 47)⟩,⟨(R u117 Z2843 117),(R (R Z7289 u64 64) u128 128),(R u117 Z2843 117),(R u117 Z2843 117)⟩⟩,⟨⟨(R u68 Z366 68),Z4268,(R u68 Z366 68),(R u68 Z366 68)⟩,⟨Z1334,Z5262,Z1334,Z1334⟩,⟨Z2161,(R Z6234 u16 16),Z2161,Z2161⟩,⟨(R u57 Z3011 57),Z7490,(R u57 Z3011 57),(R u57 Z3011 57)⟩⟩,⟨⟨Z599,Z4498,Z599,Z599⟩,⟨(R u32 Z1558 32),(R Z5427 u91 91),(R u32 Z1558 32),(R u32 Z1558 32)⟩,⟨(R u111 Z2435 111),Z6825,(R u111 Z2435 111),(R u111 Z2435 111)⟩,⟨Z3386,(R (R Z7781 u64 64) u128 128),Z3386,Z3386⟩⟩,⟨⟨(R u4 Z976 4),Z4692,(R u4 Z976 4),(R u4 Z976 4)⟩,⟨(R u4 Z1822 4),Z5554,(R u4 Z1822 4),(R u4 Z1822 4)⟩,⟨Z2693,(R Z7073 u16 16),Z2693,Z2693⟩,Z3683⟩⟩,⟨⟨⟨(R u68 Z164 68),(R Z4054 u79 79),(R u68 Z164 68),(R u68 Z164 68)⟩,⟨Z1181,(R (R Z5020 u79 79) u106 106),Z1181,Z1181⟩,⟨Z2022,(R Z5782 u106 106),Z2022,Z2022⟩,⟨Z2895,Z7373,Z2895,Z2895⟩⟩,⟨⟨(R u65 Z422 65),Z4310,(R u65 Z422 65),(R u65 Z422 65)⟩,⟨Z1367,Z5294,Z1367,Z1367⟩,⟨Z2225,Z6406,Z2225,Z2225⟩,⟨(R u124 Z3094 124),Z7580,(R u124 Z3094 124),(R u124 Z3094 124)⟩⟩,⟨⟨(R (R u14 Z673 14) u16 16),Z4546,(R (R u14 Z673 14) u16 16),(R (R u14 Z673 14) u16 16)⟩,⟨Z1594,(R Z5462 u91 91),Z1594,Z1594⟩,⟨(R u111 Z2484 111),Z6897,(R u111 Z2484 111),(R u111 Z2484 111)⟩,⟨Z3464,(R (R Z7832 u64 64) u128 128),Z3464,Z3464⟩⟩,⟨⟨(R u68 Z1013 68),Z4732,(R u68 Z1013 68),(R u68 Z1013 68)⟩,⟨(R u68 Z1862 68),(R Z5653 u106 106),(R u68 Z1862 68),(R u68 Z1862 68)⟩,⟨(R u53 Z2726 53),Z7126,(R u53 Z2726 53),(R u53 Z2726 53)⟩,Z3722⟩⟩,⟨⟨⟨(R u65 Z208 65),(R Z4106 u79 79),(R u65 Z208 65),(R u65 Z208 65)⟩,⟨(R u57 Z1239 57),(R Z5056 u79 79),(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨Z2064,Z5845,Z2064,Z2064⟩,⟨(R u57 Z2921 57),(R Z7429 u16 16),(R u57 Z2921 57),(R u57 Z2921 57)⟩⟩,⟨⟨(R (R Z491 u78 78) u106 106),(R Z4356 u91 91),(R (R Z491 u78 78) u106 106),(R (R Z491 u78 78) u106 106)⟩,⟨Z1478,Z5338,Z1478,Z1478⟩,⟨(R u124 Z2287 124),(R (R Z6566 u64 64) u128 128),(R u124 Z2287 124),(R u124 Z2287 124)⟩,⟨Z3183,(R (R Z7632 u64 64) u128 128),Z3183,Z3183⟩⟩,⟨⟨(R (R (R Z808 u78 78) u79 79) u96 96),(R Z4574 u106 106),(R (R (R Z808 u78 78) u79 79) u96 96),(R (R (R Z808 u78 78) u79 79) u96 96)⟩,⟨Z1659,(R Z5493 u91 91),Z1659,Z1659⟩,⟨Z2576,(R (R (R Z6945 u16 16) u64 64) u128 128),Z2576,Z2576⟩,Z3568⟩,⟨⟨(R u86 Z1105 86),(R Z4940 u79 79),(R u86 Z1105 86),(R u86 Z1105 86)⟩,⟨Z1935,Z5676,Z1935,Z1935⟩,⟨Z2753,(R (R Z7169 u64 64) u128 128),Z2753,Z2753⟩,Z3776⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z14 1),Z3787,(R u1 Z14 1),(R u1 Z14 1)⟩,⟨(R u86 Z1114 86),(R Z4950 u79 79),(R u86 Z1114 86),(R u86 Z1114 86)⟩,⟨Z1946,Z5691,Z1946,Z1946⟩,⟨(R u53 Z2759 53),(R Z7188 u16 16),(R u53 Z2759 53),(R u53 Z2759 53)⟩⟩,⟨⟨(R u65 Z219 65),(R Z4118 u79 79),(R u65 Z219 65),(R u65 Z219 65)⟩,⟨(R u121 Z1268 121),(R Z5208 u91 91),(R u121 Z1268 121),(R u121 Z1268 121)⟩,⟨Z2071,Z5853,Z2071,Z2071⟩,⟨(R u57 Z2929 57),(R Z7444 u16 16),(R u57 Z2929 57),(R u57 Z2929 57)⟩⟩,⟨⟨Z512,(R Z4368 u91 91),Z512,Z512⟩,⟨Z1487,Z5356,Z1487,Z1487⟩,⟨(R u109 Z2326 109),(R (R Z6670 u64 64) u128 128),(R u109 Z2326 109),(R u109 Z2326 109)⟩,⟨(R (R Z3207 u125 125) u128 128),(R (R Z7659 u64 64) u128 128),(R (R Z3207 u125 125) u128 128),(R (R Z3207 u125 125) u128 128)⟩⟩,⟨⟨(R u65 Z845 65),(R Z4585 u106 106),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨(R u65 Z1698 65),(R Z5499 u91 91),(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨Z2601,(R (R Z6970 u64 64) u128 128),Z2601,Z2601⟩,Z3579⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3835,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z1131,(R Z4970 u79 79),Z1131,Z1131⟩,⟨Z1971,(R Z5716 u106 106),Z1971,Z1971⟩,⟨(R u53 Z2810 53),Z7244,(R u53 Z2810 53),(R u53 Z2810 53)⟩⟩,⟨⟨(R Z332 u79 79),Z4234,(R Z332 u79 79),(R Z332 u79 79)⟩,⟨Z1315,Z5233,Z1315,Z1315⟩,⟨Z2141,(R Z6110 u16 16),Z2141,Z2141⟩,⟨(R u57 Z2954 57),(R Z7468 u16 16),(R u57 Z2954 57),(R u57 Z2954 57)⟩⟩,⟨⟨(R u68 Z574 68),Z4420,(R u68 Z574 68),(R u68 Z574 68)⟩,⟨(R u14 Z1519 14),Z5404,(R u14 Z1519 14),(R u14 Z1519 14)⟩,⟨(R u14 Z2368 14),(R Z6783 u16 16),(R u14 Z2368 14),(R u14 Z2368 14)⟩,⟨Z3341,(R (R Z7732 u64 64) u128 128),Z3341,Z3341⟩⟩,⟨⟨Z938,Z4660,Z938,Z938⟩,⟨Z1779,Z5537,Z1779,Z1779⟩,⟨Z2658,Z7027,Z2658,Z2658⟩,Z3635⟩⟩,⟨⟨⟨(R u68 (R u65 Z115 65) 68),Z3880,(R u68 (R u65 Z115 65) 68),(R u68 (R u65 Z115 65) 68)⟩,⟨Z1164,(R Z5005 u79 79),Z1164,Z1164⟩,⟨Z2007,(R Z5757 u106 106),Z2007,Z2007⟩,⟨(R u117 Z2848 117),(R Z7302 u16 16),(R u117 Z2848 117),(R u117 Z2848 117)⟩⟩,⟨⟨(R u68 Z377 68),Z4288,(R u68 Z377 68),(R u68 Z377 68)⟩,⟨Z1339,(R Z5270 u106 106),Z1339,Z1339⟩,⟨Z2198,(R Z6314 u16 16),Z2198,Z2198⟩,⟨(R u124 (R u121 Z3026 121) 124),(R (R Z7511 u64 64) u128 128),(R u124 (R u121 Z3026 121) 124),(R u124 (R u121 Z3026 121) 124)⟩⟩,⟨⟨(R (R Z646 u78 78) u79 79),Z4510,(R (R Z646 u78 78) u79 79),(R (R Z646 u78 78) u79 79)⟩,⟨(R u32 Z1563 32),(R Z5445 u91 91),(R u32 Z1563 32),(R u32 Z1563 32)⟩,⟨(R u111 (R Z2452 u79 79) 111),(R (R Z6855 u64 64) u128 128),(R u111 (R Z2452 u79 79) 111),(R u111 (R Z2452 u79 79) 111)⟩,⟨Z3424,Z7797,Z3424,Z3424⟩⟩,⟨⟨(R u4 Z986 4),Z4705,(R u4 Z986 4),(R u4 Z986 4)⟩,⟨(R u4 Z1833 4),Z5570,(R u4 Z1833 4),(R u4 Z1833 4)⟩,⟨(R u124 Z2701 124),(R Z7078 u16 16),(R u124 Z2701 124),(R u124 Z2701 124)⟩,Z3690⟩⟩,⟨⟨⟨(R u68 Z169 68),(R Z4066 u79 79),(R u68 Z169 68),(R u68 Z169 68)⟩,⟨(R u32 Z1200 32),(R Z5036 u79 79),(R u32 Z1200 32),(R u32 Z1200 32)⟩,⟨Z2033,Z5800,Z2033,Z2033⟩,⟨(R Z2906 u128 128),(R (R Z7387 u64 64) u128 128),(R Z2906 u128 128),(R Z2906 u128 128)⟩⟩,⟨⟨(R u65 Z431 65),(R Z4326 u91 91),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨(R Z1418 u60 60),Z5305,(R Z1418 u60 60),(R Z1418 u60 60)⟩,⟨Z2235,Z6430,Z2235,Z2235⟩,⟨(R u124 Z3102 124),(R (R Z7596 u64 64) u128 128),(R u124 Z3102 124),(R u124 Z3102 124)⟩⟩,⟨⟨Z716,(R Z4554 u106 106),Z716,Z716⟩,⟨(R (R (R Z1604 u79 79) u91 91) u96 96),(R (R Z5471 u91 91) u106 106),(R (R (R Z1604 u79 79) u91 91) u96 96),(R (R (R Z1604 u79 79) u91 91) u96 96)⟩,⟨Z2493,Z6913,Z2493,Z2493⟩,⟨Z3495,(R (R Z7851 u64 64) u128 128),Z3495,Z3495⟩⟩,⟨⟨(R u117 (R u86 Z1053 86) 117),(R Z4926 u79 79),(R u117 (R u86 Z1053 86) 117),(R u117 (R u86 Z1053 86) 117)⟩,⟨(R u53 Z1874 53),Z5662,(R u53 Z1874 53),(R u53 Z1874 53)⟩,⟨(R u117 Z2737 117),(R (R Z7144 u64 64) u128 128),(R u117 Z2737 117),(R u117 Z2737 117)⟩,Z3729⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3801,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u86 Z1118 86),(R (R Z4955 u79 79) u91 91),(R u86 Z1118 86),(R u86 Z1118 86)⟩,⟨Z1951,Z5696,Z1951,Z1951⟩,⟨(R u117 Z2782 117),(R Z7194 u16 16),(R u117 Z2782 117),(R u117 Z2782 117)⟩⟩,⟨⟨(R u86 Z270 86),(R Z4194 u91 91),(R u86 Z270 86),(R u86 Z270 86)⟩,⟨(R u121 Z1280 121),(R Z5216 u91 91),(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨Z2077,Z5859,Z2077,Z2077⟩,⟨(R u121 Z2934 121),(R Z7451 u16 16),(R u121 Z2934 121),(R u121 Z2934 121)⟩⟩,⟨⟨(R (R Z540 u79 79) u91 91),(R Z4382 u106 106),(R (R Z540 u79 79) u91 91),(R (R Z540 u79 79) u91 91)⟩,⟨(R Z1498 u125 125),Z5366,(R Z1498 u125 125),(R Z1498 u125 125)⟩,⟨(R u111 (R u109 Z2336 109) 111),(R (R Z6710 u64 64) u128 128),(R u111 (R u109 Z2336 109) 111),(R u111 (R u109 Z2336 109) 111)⟩,⟨(R (R Z3232 u47 47) u64 64),(R (R Z7681 u64 64) u128 128),(R (R Z3232 u47 47) u64 64),(R (R Z3232 u47 47) u64 64)⟩⟩,⟨⟨Z864,Z4604,Z864,Z864⟩,⟨Z1723,(R Z5508 u91 91),Z1723,Z1723⟩,⟨Z2609,Z6983,Z2609,Z2609⟩,Z3591⟩⟩,⟨⟨⟨(R u4 (R u1 Z37 1) 4),Z3841,(R u4 (R u1 Z37 1) 4),(R u4 (R u1 Z37 1) 4)⟩,⟨Z1141,(R Z4975 u79 79),Z1141,Z1141⟩,⟨Z1975,Z5723,Z1975,Z1975⟩,⟨(R u53 Z2820 53),Z7261,(R u53 Z2820 53),(R u53 Z2820 53)⟩⟩,⟨⟨(R u4 Z340 4),Z4245,(R u4 Z340 4),(R u4 Z340 4)⟩,⟨Z1320,Z5249,Z1320,Z1320⟩,⟨Z2149,(R (R Z6166 u64 64) u128 128),Z2149,Z2149⟩,⟨(R u124 (R u121 Z2974 121) 124),(R Z7474 u16 16),(R u124 (R u121 Z2974 121) 124),(R u124 (R u121 Z2974 121) 124)⟩⟩,⟨⟨(R u68 Z583 68),(R Z4476 u106 106),(R u68 Z583 68),(R u68 Z583 68)⟩,⟨(R u86 Z1544 86),Z5417,(R u86 Z1544 86),(R u86 Z1544 86)⟩,⟨Z2388,(R Z6788 u16 16),Z2388,Z2388⟩,⟨Z3355,(R (R Z7753 u64 64) u128 128),Z3355,Z3355⟩⟩,⟨⟨(R Z964 u91 91),Z4672,(R Z964 u91 91),(R Z964 u91 91)⟩,⟨Z1808,(R Z5544 u106 106),Z1808,Z1808⟩,⟨Z2662,(R Z7038 u16 16),Z2662,Z2662⟩,Z3651⟩⟩,⟨⟨⟨(R u4 Z157 4),Z3884,(R u4 Z157 4),(R u4 Z157 4)⟩,⟨Z1174,(R Z5011 u79 79),Z1174,Z1174⟩,⟨(R u111 Z2011 111),(R Z5770 u106 106),(R u111 Z2011 111),(R u111 Z2011 111)⟩,⟨(R Z2880 u64 64),Z7328,(R Z2880 u64 64),(R Z2880 u64 64)⟩⟩,⟨⟨Z387,Z4294,Z387,Z387⟩,⟨Z1349,(R Z5275 u106 106),Z1349,Z1349⟩,⟨(R Z2214 u47 47),(R Z6330 u16 16),(R Z2214 u47 47),(R Z2214 u47 47)⟩,⟨(R u121 Z3037 121),(R (R Z7538 u64 64) u128 128),(R u121 Z3037 121),(R u121 Z3037 121)⟩⟩,⟨⟨(R u14 Z660 14),Z4520,(R u14 Z660 14),(R u14 Z660 14)⟩,⟨Z1567,(R Z5452 u91 91),Z1567,Z1567⟩,⟨(R (R Z2476 u16 16) u47 47),Z6870,(R (R Z2476 u16 16) u47 47),(R (R Z2476 u16 16) u47 47)⟩,⟨Z3451,(R (R Z7811 u64 64) u128 128),Z3451,Z3451⟩⟩,⟨⟨(R u68 Z999 68),Z4714,(R u68 Z999 68),(R u68 Z999 68)⟩,⟨(R u68 Z1848 68),Z5576,(R u68 Z1848 68),(R u68 Z1848 68)⟩,⟨(R u124 Z2710 124),Z7093,(R u124 Z2710 124),(R u124 Z2710 124)⟩,Z3710⟩⟩,⟨⟨⟨(R u68 Z173 68),(R (R Z4082 u79 79) u106 106),(R u68 Z173 68),(R u68 Z173 68)⟩,⟨(R u86 Z1211 86),(R Z5041 u79 79),(R u86 Z1211 86),(R u86 Z1211 86)⟩,⟨Z2045,Z5813,Z2045,Z2045⟩,⟨(R Z2910 u128 128),(R Z7402 u16 16),(R Z2910 u128 128),(R Z2910 u128 128)⟩⟩,⟨⟨Z456,(R (R Z4332 u91 91) u106 106),Z456,Z456⟩,⟨Z1447,(R Z5321 u91 91),Z1447,Z1447⟩,⟨Z2264,Z6494,Z2264,Z2264⟩,⟨(R u57 (R u53 Z3116 53) 57),(R (R Z7604 u64 64) u128 128),(R u57 (R u53 Z3116 53) 57),(R u57 (R u53 Z3116 53) 57)⟩⟩,⟨⟨(R (R Z728 u16 16) u47 47),(R Z4565 u106 106),(R (R Z728 u16 16) u47 47),(R (R Z728 u16 16) u47 47)⟩,⟨(R u32 Z1611 32),(R Z5477 u91 91),(R u32 Z1611 32),(R u32 Z1611 32)⟩,⟨(R u57 (R u53 Z2512 53) 57),(R (R Z6931 u64 64) u128 128),(R u57 (R u53 Z2512 53) 57),(R u57 (R u53 Z2512 53) 57)⟩,Z3539⟩,⟨⟨(R u117 Z1062 117),(R Z4931 u79 79),(R u117 Z1062 117),(R u117 Z1062 117)⟩,⟨(R u117 Z1903 117),(R Z5667 u106 106),(R u117 Z1903 117),(R u117 Z1903 117)⟩,⟨(R u117 Z2742 117),(R (R Z7151 u64 64) u128 128),(R u117 Z2742 117),(R u117 Z2742 117)⟩,Z3759⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3826,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u86 Z1122 86),(R (R Z4960 u79 79) u91 91),(R u86 Z1122 86),(R u86 Z1122 86)⟩,⟨Z1959,Z5703,Z1959,Z1959⟩,⟨(R u117 (R u86 Z2786 86) 117),(R Z7198 u16 16),(R u117 (R u86 Z2786 86) 117),(R u117 (R u86 Z2786 86) 117)⟩⟩,⟨⟨Z295,Z4208,Z295,Z295⟩,⟨Z1296,Z5223,Z1296,Z1296⟩,⟨Z2081,Z5868,Z2081,Z2081⟩,⟨(R u121 Z2942 121),(R Z7455 u16 16),(R u121 Z2942 121),(R u121 Z2942 121)⟩⟩,⟨⟨(R (R Z545 u79 79) u91 91),Z4400,(R (R Z545 u79 79) u91 91),(R (R Z545 u79 79) u91 91)⟩,⟨(R u32 (R u14 Z1503 14) 32),(R Z5376 u106 106),(R u32 (R u14 Z1503 14) 32),(R u32 (R u14 Z1503 14) 32)⟩,⟨Z2360,(R Z6733 u16 16),Z2360,Z2360⟩,⟨(R Z3237 u47 47),Z7699,(R Z3237 u47 47),(R Z3237 u47 47)⟩⟩,⟨⟨(R u86 Z895 86),Z4616,(R u86 Z895 86),(R u86 Z895 86)⟩,⟨Z1741,Z5525,Z1741,Z1741⟩,⟨Z2623,Z7005,Z2623,Z2623⟩,Z3596⟩⟩,⟨⟨⟨(R u68 (R u65 Z63 65) 68),Z3868,(R u68 (R u65 Z63 65) 68),(R u68 (R u65 Z63 65) 68)⟩,⟨Z1155,(R (R Z4992 u79 79) u106 106),Z1155,Z1155⟩,⟨Z1984,Z5736,Z1984,Z1984⟩,⟨(R u117 Z2834 117),Z7279,(R u117 Z2834 117),(R u117 Z2834 117)⟩⟩,⟨⟨(R u4 Z353 4),(R Z4254 u91 91),(R u4 Z353 4),(R u4 Z353 4)⟩,⟨Z1329,(R Z5258 u106 106),Z1329,Z1329⟩,⟨Z2158,Z6194,Z2158,Z2158⟩,⟨(R u121 Z2981 121),(R (R (R Z7482 u16 16) u64 64) u128 128),(R u121 Z2981 121),(R u121 Z2981 121)⟩⟩,⟨⟨(R u68 Z590 68),Z4493,(R u68 Z590 68),(R u68 Z590 68)⟩,⟨(R u32 Z1555 32),(R Z5424 u91 91),(R u32 Z1555 32),(R u32 Z1555 32)⟩,⟨(R u111 (R u109 Z2430 109) 111),Z6800,(R u111 (R u109 Z2430 109) 111),(R u111 (R u109 Z2430 109) 111)⟩,⟨Z3380,(R (R Z7768 u64 64) u128 128),Z3380,Z3380⟩⟩,⟨⟨(R Z969 u91 91),Z4685,(R Z969 u91 91),(R Z969 u91 91)⟩,⟨Z1816,(R Z5549 u106 106),Z1816,Z1816⟩,⟨Z2667,(R Z7070 u16 16),Z2667,Z2667⟩,Z3677⟩⟩,⟨⟨⟨(R u68 Z161 68),(R Z3914 u91 91),(R u68 Z161 68),(R u68 Z161 68)⟩,⟨Z1178,(R (R Z5016 u79 79) u106 106),Z1178,Z1178⟩,⟨(R u111 Z2018 111),(R Z5778 u106 106),(R u111 Z2018 111),(R u111 Z2018 111)⟩,⟨(R Z2885 u64 64),(R (R Z7361 u64 64) u128 128),(R Z2885 u64 64),(R Z2885 u64 64)⟩⟩,⟨⟨(R u65 Z415 65),Z4305,(R u65 Z415 65),(R u65 Z415 65)⟩,⟨Z1363,Z5283,Z1363,Z1363⟩,⟨(R u111 Z2220 111),Z6362,(R u111 Z2220 111),(R u111 Z2220 111)⟩,⟨(R u124 Z3088 124),Z7576,(R u124 Z3088 124),(R u124 Z3088 124)⟩⟩,⟨⟨(R u14 Z670 14),Z4533,(R u14 Z670 14),(R u14 Z670 14)⟩,⟨Z1571,(R Z5457 u91 91),Z1571,Z1571⟩,⟨(R (R Z2480 u16 16) u64 64),(R Z6886 u16 16),(R (R Z2480 u16 16) u64 64),(R (R Z2480 u16 16) u64 64)⟩,⟨Z3458,(R (R Z7822 u64 64) u128 128),Z3458,Z3458⟩⟩,⟨⟨(R u68 Z1008 68),Z4720,(R u68 Z1008 68),(R u68 Z1008 68)⟩,⟨(R u68 Z1857 68),Z5582,(R u68 Z1857 68),(R u68 Z1857 68)⟩,⟨(R u53 Z2723 53),Z7114,(R u53 Z2723 53),(R u53 Z2723 53)⟩,Z3718⟩⟩,⟨⟨⟨(R u65 Z202 65),(R Z4100 u79 79),(R u65 Z202 65),(R u65 Z202 65)⟩,⟨(R u86 Z1224 86),(R Z5049 u79 79),(R u86 Z1224 86),(R u86 Z1224 86)⟩,⟨Z2055,Z5841,Z2055,Z2055⟩,⟨(R u57 Z2917 57),(R Z7419 u16 16),(R u57 Z2917 57),(R u57 Z2917 57)⟩⟩,⟨⟨(R Z487 u78 78),(R Z4349 u91 91),(R Z487 u78 78),(R Z487 u78 78)⟩,⟨Z1474,Z5333,Z1474,Z1474⟩,⟨(R u124 Z2276 124),Z6534,(R u124 Z2276 124),(R u124 Z2276 124)⟩,⟨(R Z3180 u64 64),(R (R Z7622 u64 64) u128 128),(R Z3180 u64 64),(R Z3180 u64 64)⟩⟩,⟨⟨(R (R (R Z805 u78 78) u79 79) u96 96),(R Z4570 u106 106),(R (R (R Z805 u78 78) u79 79) u96 96),(R (R (R Z805 u78 78) u79 79) u96 96)⟩,⟨(R (R u32 (R Z1629 u16 16) 32) u64 64),(R Z5489 u91 91),(R (R u32 (R Z1629 u16 16) 32) u64 64),(R (R u32 (R Z1629 u16 16) 32) u64 64)⟩,⟨(R u121 (R u117 Z2550 117) 121),(R Z6938 u16 16),(R u121 (R u117 Z2550 117) 121),(R u121 (R u117 Z2550 117) 121)⟩,Z3550⟩,⟨⟨(R u117 Z1069 117),(R Z4936 u79 79),(R u117 Z1069 117),(R u117 Z1069 117)⟩,⟨(R u117 (R u109 Z1914 109) 117),Z5673,(R u117 (R u109 Z1914 109) 117),(R u117 (R u109 Z1914 109) 117)⟩,⟨(R u117 Z2748 117),(R (R Z7162 u64 64) u128 128),(R u117 Z2748 117),(R u117 Z2748 117)⟩,Z3763⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z3830,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R u86 Z1126 86),(R (R Z4965 u79 79) u91 91),(R u86 Z1126 86),(R u86 Z1126 86)⟩,⟨Z1965,(R Z5711 u106 106),Z1965,Z1965⟩,⟨Z2806,Z7223,Z2806,Z2806⟩⟩,⟨⟨Z304,(R Z4216 u106 106),Z304,Z304⟩,⟨Z1310,Z5228,Z1310,Z1310⟩,⟨(R u121 Z2123 121),(R (R Z6026 u64 64) u128 128),(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨Z2946,(R (R (R Z7460 u16 16) u64 64) u128 128),Z2946,Z2946⟩⟩,⟨⟨(R u4 Z555 4),Z4408,(R u4 Z555 4),(R u4 Z555 4)⟩,⟨(R u14 Z1510 14),Z5398,(R u14 Z1510 14),(R u14 Z1510 14)⟩,⟨(R u14 Z2364 14),(R (R Z6763 u64 64) u128 128),(R u14 Z2364 14),(R u14 Z2364 14)⟩,⟨Z3317,Z7710,Z3317,Z3317⟩⟩,⟨⟨Z917,Z4652,Z917,Z917⟩,⟨(R Z1763 u106 106),Z5530,(R Z1763 u106 106),(R Z1763 u106 106)⟩,⟨Z2645,Z7018,Z2645,Z2645⟩,Z3616⟩⟩,⟨⟨⟨(R u4 (R u1 Z89 1) 4),Z3876,(R u4 (R u1 Z89 1) 4),(R u4 (R u1 Z89 1) 4)⟩,⟨Z1160,(R Z5000 u79 79),Z1160,Z1160⟩,⟨(R Z2002 u47 47),Z5748,(R Z2002 u47 47),(R Z2002 u47 47)⟩,⟨(R u117 Z2844 117),(R Z7297 u16 16),(R u117 Z2844 117),(R u117 Z2844 117)⟩⟩,⟨⟨(R u68 Z367 68),Z4270,(R u68 Z367 68),(R u68 Z367 68)⟩,⟨Z1335,Z5263,Z1335,Z1335⟩,⟨Z2162,(R Z6294 u16 16),Z2162,Z2162⟩,⟨(R u57 Z3012 57),Z7492,(R u57 Z3012 57),(R u57 Z3012 57)⟩⟩,⟨⟨(R u14 Z601 14),Z4500,(R u14 Z601 14),(R u14 Z601 14)⟩,⟨(R u32 Z1559 32),(R Z5429 u91 91),(R u32 Z1559 32),(R u32 Z1559 32)⟩,⟨(R u111 (R u109 Z2438 109) 111),(R (R Z6828 u64 64) u128 128),(R u111 (R u109 Z2438 109) 111),(R u111 (R u109 Z2438 109) 111)⟩,⟨Z3413,(R (R Z7786 u64 64) u128 128),Z3413,Z3413⟩⟩,⟨⟨(R u4 Z978 4),Z4693,(R u4 Z978 4),(R u4 Z978 4)⟩,⟨(R u4 Z1825 4),Z5557,(R u4 Z1825 4),(R u4 Z1825 4)⟩,⟨(R u124 Z2694 124),(R Z7074 u16 16),(R u124 Z2694 124),(R u124 Z2694 124)⟩,Z3684⟩⟩,⟨⟨⟨(R u68 Z165 68),(R Z4056 u79 79),(R u68 Z165 68),(R u68 Z165 68)⟩,⟨Z1182,(R Z5022 u79 79),Z1182,Z1182⟩,⟨(R u111 Z2023 111),(R Z5784 u106 106),(R u111 Z2023 111),(R u111 Z2023 111)⟩,⟨Z2897,(R (R Z7376 u64 64) u128 128),Z2897,Z2897⟩⟩,⟨⟨(R u65 Z424 65),(R Z4314 u91 91),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨Z1394,Z5296,Z1394,Z1394⟩,⟨(R u111 Z2228 111),Z6410,(R u111 Z2228 111),(R u111 Z2228 111)⟩,⟨(R u124 Z3098 124),Z7582,(R u124 Z3098 124),(R u124 Z3098 124)⟩⟩,⟨⟨(R (R u14 Z674 14) u16 16),Z4548,(R (R u14 Z674 14) u16 16),(R (R u14 Z674 14) u16 16)⟩,⟨(R (R (R Z1600 u79 79) u91 91) u96 96),(R Z5463 u91 91),(R (R (R Z1600 u79 79) u91 91) u96 96),(R (R (R Z1600 u79 79) u91 91) u96 96)⟩,⟨(R u111 Z2485 111),(R (R Z6900 u64 64) u128 128),(R u111 Z2485 111),(R u111 Z2485 111)⟩,⟨Z3465,Z7833,Z3465,Z3465⟩⟩,⟨⟨(R u68 Z1015 68),(R Z4921 u79 79),(R u68 Z1015 68),(R u68 Z1015 68)⟩,⟨(R u68 Z1863 68),Z5654,(R u68 Z1863 68),(R u68 Z1863 68)⟩,⟨(R u53 Z2729 53),(R (R Z7127 u64 64) u128 128),(R u53 Z2729 53),(R u53 Z2729 53)⟩,Z3724⟩⟩,⟨⟨⟨(R u65 Z212 65),(R Z4108 u79 79),(R u65 Z212 65),(R u65 Z212 65)⟩,⟨(R u57 Z1242 57),Z5194,(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨Z2066,Z5846,Z2066,Z2066⟩,⟨(R u57 Z2922 57),(R Z7430 u16 16),(R u57 Z2922 57),(R u57 Z2922 57)⟩⟩,⟨⟨(R (R Z492 u78 78) u106 106),(R Z4361 u91 91),(R (R Z492 u78 78) u106 106),(R (R Z492 u78 78) u106 106)⟩,⟨Z1479,Z5339,Z1479,Z1479⟩,⟨(R Z2290 u106 106),Z6594,(R Z2290 u106 106),(R Z2290 u106 106)⟩,⟨(R Z3184 u64 64),(R (R Z7642 u64 64) u128 128),(R Z3184 u64 64),(R Z3184 u64 64)⟩⟩,⟨⟨(R (R Z809 u79 79) u96 96),(R Z4576 u106 106),(R (R Z809 u79 79) u96 96),(R (R Z809 u79 79) u96 96)⟩,⟨(R u1 Z1663 1),(R Z5494 u91 91),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨Z2581,Z6953,Z2581,Z2581⟩,Z3574⟩,⟨⟨(R u86 Z1107 86),(R (R Z4942 u79 79) u106 106),(R u86 Z1107 86),(R u86 Z1107 86)⟩,⟨Z1937,Z5678,Z1937,Z1937⟩,⟨(R u53 Z2754 53),(R (R Z7172 u64 64) u128 128),(R u53 Z2754 53),(R u53 Z2754 53)⟩,Z3778⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z15 1),Z3789,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R u86 Z1115 86),(R Z4951 u79 79),(R u86 Z1115 86),(R u86 Z1115 86)⟩,⟨Z1948,Z5692,Z1948,Z1948⟩,⟨(R u53 Z2761 53),(R Z7191 u16 16),(R u53 Z2761 53),(R u53 Z2761 53)⟩⟩,⟨⟨Z228,(R Z4120 u79 79),Z228,Z228⟩,⟨(R u121 Z1270 121),(R Z5211 u91 91),(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨Z2072,Z5855,Z2072,Z2072⟩,⟨(R u121 Z2930 121),(R Z7446 u16 16),(R u121 Z2930 121),(R u121 Z2930 121)⟩⟩,⟨⟨Z514,Z4374,Z514,Z514⟩,⟨(R Z1495 u125 125),Z5359,(R Z1495 u125 125),(R Z1495 u125 125)⟩,⟨(R u109 Z2330 109),(R (R Z6686 u64 64) u128 128),(R u109 Z2330 109),(R u109 Z2330 109)⟩,⟨(R (R Z3208 u125 125) u128 128),(R (R Z7666 u64 64) u128 128),(R (R Z3208 u125 125) u128 128),(R (R Z3208 u125 125) u128 128)⟩⟩,⟨⟨(R u65 Z849 65),(R Z4586 u106 106),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R u65 Z1700 65),(R Z5501 u91 91),(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨Z2602,Z6976,Z2602,Z2602⟩,Z3585⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3837,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z1134,(R Z4972 u79 79),Z1134,Z1134⟩,⟨Z1972,Z5718,Z1972,Z1972⟩,⟨(R u53 Z2817 53),(R (R Z7247 u64 64) u128 128),(R u53 Z2817 53),(R u53 Z2817 53)⟩⟩,⟨⟨(R Z333 u79 79),Z4236,(R Z333 u79 79),(R Z333 u79 79)⟩,⟨Z1316,Z5234,Z1316,Z1316⟩,⟨Z2143,Z6118,Z2143,Z2143⟩,⟨(R u57 Z2955 57),(R Z7469 u16 16),(R u57 Z2955 57),(R u57 Z2955 57)⟩⟩,⟨⟨(R u68 Z577 68),Z4472,(R u68 Z577 68),(R u68 Z577 68)⟩,⟨(R u86 Z1531 86),Z5408,(R u86 Z1531 86),(R u86 Z1531 86)⟩,⟨(R u109 Z2376 109),(R Z6784 u16 16),(R u109 Z2376 109),(R u109 Z2376 109)⟩,⟨Z3351,(R (R Z7740 u64 64) u128 128),Z3351,Z3351⟩⟩,⟨⟨Z940,Z4666,Z940,Z940⟩,⟨Z1782,Z5538,Z1782,Z1782⟩,⟨Z2659,(R (R Z7030 u64 64) u128 128),Z2659,Z2659⟩,Z3637⟩⟩,⟨⟨⟨(R u68 (R u65 Z116 65) 68),Z3881,(R u68 (R u65 Z116 65) 68),(R u68 (R u65 Z116 65) 68)⟩,⟨Z1165,(R Z5006 u79 79),Z1165,Z1165⟩,⟨(R u111 Z2008 111),(R Z5759 u106 106),(R u111 Z2008 111),(R u111 Z2008 111)⟩,⟨Z2857,(R Z7303 u16 16),Z2857,Z2857⟩⟩,⟨⟨(R u68 Z378 68),Z4290,(R u68 Z378 68),(R u68 Z378 68)⟩,⟨Z1340,(R Z5271 u106 106),Z1340,Z1340⟩,⟨Z2204,(R Z6318 u16 16),Z2204,Z2204⟩,⟨(R u124 (R u121 Z3027 121) 124),Z7514,(R u124 (R u121 Z3027 121) 124),(R u124 (R u121 Z3027 121) 124)⟩⟩,⟨⟨(R u14 Z657 14),Z4512,(R u14 Z657 14),(R u14 Z657 14)⟩,⟨Z1564,(R Z5447 u91 91),Z1564,Z1564⟩,⟨Z2454,Z6859,Z2454,Z2454⟩,⟨Z3425,Z7799,Z3425,Z3425⟩⟩,⟨⟨(R u4 Z987 4),Z4706,(R u4 Z987 4),(R u4 Z987 4)⟩,⟨(R u4 Z1834 4),Z5571,(R u4 Z1834 4),(R u4 Z1834 4)⟩,⟨(R u124 Z2703 124),(R (R (R Z7081 u16 16) u64 64) u128 128),(R u124 Z2703 124),(R u124 Z2703 124)⟩,Z3691⟩⟩,⟨⟨⟨(R u68 Z170 68),(R Z4068 u79 79),(R u68 Z170 68),(R u68 Z170 68)⟩,⟨(R u32 Z1202 32),(R Z5037 u79 79),(R u32 Z1202 32),(R u32 Z1202 32)⟩,⟨Z2038,Z5807,Z2038,Z2038⟩,⟨(R Z2907 u128 128),(R (R Z7391 u64 64) u128 128),(R Z2907 u128 128),(R Z2907 u128 128)⟩⟩,⟨⟨Z436,(R Z4328 u91 91),Z436,Z436⟩,⟨(R u124 Z1435 124),Z5308,(R u124 Z1435 124),(R u124 Z1435 124)⟩,⟨Z2239,(R (R Z6446 u64 64) u128 128),Z2239,Z2239⟩,⟨(R (R u124 Z3103 124) u128 128),Z7597,(R (R u124 Z3103 124) u128 128),(R (R u124 Z3103 124) u128 128)⟩⟩,⟨⟨Z717,(R Z4556 u106 106),Z717,Z717⟩,⟨(R (R Z1605 u79 79) u91 91),(R (R Z5472 u91 91) u106 106),(R (R Z1605 u79 79) u91 91),(R (R Z1605 u79 79) u91 91)⟩,⟨Z2495,(R (R Z6916 u64 64) u128 128),Z2495,Z2495⟩,Z3498⟩,⟨⟨(R u117 (R u86 Z1056 86) 117),(R (R Z4927 u79 79) u106 106),(R u117 (R u86 Z1056 86) 117),(R u117 (R u86 Z1056 86) 117)⟩,⟨(R u53 Z1877 53),(R Z5663 u106 106),(R u53 Z1877 53),(R u53 Z1877 53)⟩,⟨(R u117 Z2738 117),Z7145,(R u117 Z2738 117),(R u117 Z2738 117)⟩,Z3732⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3803,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u86 Z1119 86),(R (R (R Z4956 u79 79) u91 91) u106 106),(R u86 Z1119 86),(R u86 Z1119 86)⟩,⟨Z1952,Z5697,Z1952,Z1952⟩,⟨(R u117 (R u86 Z2783 86) 117),(R Z7195 u16 16),(R u117 (R u86 Z2783 86) 117),(R u117 (R u86 Z2783 86) 117)⟩⟩,⟨⟨(R Z276 u78 78),Z4198,(R Z276 u78 78),(R Z276 u78 78)⟩,⟨(R Z1282 u91 91),(R Z5218 u91 91),(R Z1282 u91 91),(R Z1282 u91 91)⟩,⟨Z2078,Z5862,Z2078,Z2078⟩,⟨(R u121 Z2936 121),(R (R (R Z7452 u16 16) u64 64) u128 128),(R u121 Z2936 121),(R u121 Z2936 121)⟩⟩,⟨⟨(R Z541 u79 79),(R Z4384 u106 106),(R Z541 u79 79),(R Z541 u79 79)⟩,⟨(R Z1499 u125 125),Z5369,(R Z1499 u125 125),(R Z1499 u125 125)⟩,⟨(R (R u109 Z2346 109) u125 125),(R Z6716 u16 16),(R (R u109 Z2346 109) u125 125),(R (R u109 Z2346 109) u125 125)⟩,⟨(R Z3233 u64 64),(R (R Z7684 u64 64) u128 128),(R Z3233 u64 64),(R Z3233 u64 64)⟩⟩,⟨⟨(R Z885 u22 22),Z4608,(R Z885 u22 22),(R Z885 u22 22)⟩,⟨Z1729,Z5521,Z1729,Z1729⟩,⟨Z2610,Z6986,Z2610,Z2610⟩,Z3593⟩⟩,⟨⟨⟨(R u4 (R u1 Z38 1) 4),Z3854,(R u4 (R u1 Z38 1) 4),(R u4 (R u1 Z38 1) 4)⟩,⟨Z1146,(R Z4977 u79 79),Z1146,Z1146⟩,⟨Z1976,Z5732,Z1976,Z1976⟩,⟨(R u53 Z2821 53),(R (R Z7264 u64 64) u128 128),(R u53 Z2821 53),(R u53 Z2821 53)⟩⟩,⟨⟨(R u4 Z341 4),Z4246,(R u4 Z341 4),(R u4 Z341 4)⟩,⟨Z1325,Z5251,Z1325,Z1325⟩,⟨Z2151,(R Z6174 u16 16),Z2151,Z2151⟩,⟨(R u124 (R u121 Z2976 121) 124),(R Z7475 u16 16),(R u124 (R u121 Z2976 121) 124),(R u124 (R u121 Z2976 121) 124)⟩⟩,⟨⟨(R u68 Z586 68),Z4480,(R u68 Z586 68),(R u68 Z586 68)⟩,⟨(R (R Z1549 u78 78) u96 96),(R Z5419 u91 91),(R (R Z1549 u78 78) u96 96),(R (R Z1549 u78 78) u96 96)⟩,⟨(R (R Z2400 u78 78) u106 106),(R Z6789 u16 16),(R (R Z2400 u78 78) u106 106),(R (R Z2400 u78 78) u106 106)⟩,⟨Z3357,(R (R Z7758 u64 64) u128 128),Z3357,Z3357⟩⟩,⟨⟨Z966,Z4673,Z966,Z966⟩,⟨Z1813,(R Z5545 u106 106),Z1813,Z1813⟩,⟨Z2663,(R (R Z7052 u64 64) u128 128),Z2663,Z2663⟩,Z3671⟩⟩,⟨⟨⟨(R u4 Z158 4),Z3885,(R u4 Z158 4),(R u4 Z158 4)⟩,⟨Z1175,(R (R Z5012 u79 79) u106 106),Z1175,Z1175⟩,⟨(R u111 Z2012 111),(R Z5772 u106 106),(R u111 Z2012 111),(R u111 Z2012 111)⟩,⟨(R Z2881 u64 64),Z7339,(R Z2881 u64 64),(R Z2881 u64 64)⟩⟩,⟨⟨(R u1 Z389 1),Z4296,(R u1 Z389 1),(R u1 Z389 1)⟩,⟨Z1353,(R Z5276 u106 106),Z1353,Z1353⟩,⟨(R Z2215 u47 47),(R Z6334 u16 16),(R Z2215 u47 47),(R Z2215 u47 47)⟩,⟨(R u121 Z3039 121),Z7548,(R u121 Z3039 121),(R u121 Z3039 121)⟩⟩,⟨⟨(R u14 Z661 14),Z4526,(R u14 Z661 14),(R u14 Z661 14)⟩,⟨Z1568,(R Z5453 u91 91),Z1568,Z1568⟩,⟨(R (R (R Z2477 u16 16) u47 47) u64 64),(R (R Z6873 u64 64) u128 128),(R (R (R Z2477 u16 16) u47 47) u64 64),(R (R (R Z2477 u16 16) u47 47) u64 64)⟩,⟨Z3452,(R (R Z7814 u64 64) u128 128),Z3452,Z3452⟩⟩,⟨⟨(R u68 Z1002 68),Z4715,(R u68 Z1002 68),(R u68 Z1002 68)⟩,⟨(R u68 Z1851 68),Z5577,(R u68 Z1851 68),(R u68 Z1851 68)⟩,⟨Z2715,(R (R Z7094 u64 64) u128 128),Z2715,Z2715⟩,Z3712⟩⟩,⟨⟨⟨(R u68 Z174 68),(R (R Z4084 u79 79) u106 106),(R u68 Z174 68),(R u68 Z174 68)⟩,⟨(R u86 Z1212 86),(R Z5045 u79 79),(R u86 Z1212 86),(R u86 Z1212 86)⟩,⟨Z2047,Z5816,Z2047,Z2047⟩,⟨(R Z2911 u128 128),(R (R (R Z7410 u16 16) u64 64) u128 128),(R Z2911 u128 128),(R Z2911 u128 128)⟩⟩,⟨⟨(R u14 Z459 14),(R Z4334 u91 91),(R u14 Z459 14),(R u14 Z459 14)⟩,⟨Z1469,(R Z5323 u91 91),Z1469,Z1469⟩,⟨(R Z2267 u60 60),Z6498,(R Z2267 u60 60),(R Z2267 u60 60)⟩,⟨(R u57 (R u53 Z3123 53) 57),(R (R Z7611 u64 64) u128 128),(R u57 (R u53 Z3123 53) 57),(R u57 (R u53 Z3123 53) 57)⟩⟩,⟨⟨(R (R Z729 u16 16) u47 47),(R Z4566 u106 106),(R (R Z729 u16 16) u47 47),(R (R Z729 u16 16) u47 47)⟩,⟨(R u32 Z1617 32),(R Z5479 u91 91),(R u32 Z1617 32),(R u32 Z1617 32)⟩,⟨(R u57 (R u53 Z2518 53) 57),(R Z6934 u16 16),(R u57 (R u53 Z2518 53) 57),(R u57 (R u53 Z2518 53) 57)⟩,Z3540⟩,⟨⟨(R u117 Z1064 117),(R Z4932 u79 79),(R u117 Z1064 117),(R u117 Z1064 117)⟩,⟨(R u117 (R u109 Z1905 109) 117),(R Z5668 u106 106),(R u117 (R u109 Z1905 109) 117),(R u117 (R u109 Z1905 109) 117)⟩,⟨(R u117 Z2744 117),Z7154,(R u117 Z2744 117),(R u117 Z2744 117)⟩,Z3760⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3827,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R u86 Z1123 86),(R (R Z4961 u79 79) u91 91),(R u86 Z1123 86),(R u86 Z1123 86)⟩,⟨Z1961,Z5704,Z1961,Z1961⟩,⟨(R u117 Z2787 117),(R Z7200 u16 16),(R u117 Z2787 117),(R u117 Z2787 117)⟩⟩,⟨⟨Z301,Z4210,Z301,Z301⟩,⟨Z1300,Z5224,Z1300,Z1300⟩,⟨Z2082,Z5871,Z2082,Z2082⟩,⟨(R u121 Z2943 121),(R Z7456 u16 16),(R u121 Z2943 121),(R u121 Z2943 121)⟩⟩,⟨⟨Z546,Z4402,Z546,Z546⟩,⟨(R u32 Z1504 32),(R Z5378 u106 106),(R u32 Z1504 32),(R u32 Z1504 32)⟩,⟨(R u14 Z2361 14),Z6742,(R u14 Z2361 14),(R u14 Z2361 14)⟩,⟨(R u111 Z3256 111),Z7701,(R u111 Z3256 111),(R u111 Z3256 111)⟩⟩,⟨⟨Z899,Z4618,Z899,Z899⟩,⟨(R Z1760 u106 106),Z5526,(R Z1760 u106 106),(R Z1760 u106 106)⟩,⟨Z2634,(R (R Z7008 u64 64) u128 128),Z2634,Z2634⟩,Z3613⟩⟩,⟨⟨⟨(R u68 (R u65 Z64 65) 68),Z3873,(R u68 (R u65 Z64 65) 68),(R u68 (R u65 Z64 65) 68)⟩,⟨Z1156,(R Z4993 u79 79),Z1156,Z1156⟩,⟨Z1990,Z5737,Z1990,Z1990⟩,⟨(R u117 Z2835 117),(R (R Z7282 u64 64) u128 128),(R u117 Z2835 117),(R u117 Z2835 117)⟩⟩,⟨⟨(R u68 Z361 68),Z4258,(R u68 Z361 68),(R u68 Z361 68)⟩,⟨Z1330,Z5259,Z1330,Z1330⟩,⟨Z2159,Z6198,Z2159,Z2159⟩,⟨Z2999,(R (R (R Z7485 u16 16) u64 64) u128 128),Z2999,Z2999⟩⟩,⟨⟨(R u68 Z592 68),Z4494,(R u68 Z592 68),(R u68 Z592 68)⟩,⟨(R u32 Z1556 32),(R Z5425 u91 91),(R u32 Z1556 32),(R u32 Z1556 32)⟩,⟨(R u111 Z2432 111),(R (R Z6805 u64 64) u128 128),(R u111 Z2432 111),(R u111 Z2432 111)⟩,⟨Z3382,(R (R Z7775 u64 64) u128 128),Z3382,Z3382⟩⟩,⟨⟨Z970,Z4686,Z970,Z970⟩,⟨Z1817,(R Z5550 u106 106),Z1817,Z1817⟩,⟨Z2672,(R Z7071 u16 16),Z2672,Z2672⟩,Z3679⟩⟩,⟨⟨⟨(R u68 Z162 68),Z3966,(R u68 Z162 68),(R u68 Z162 68)⟩,⟨Z1179,(R (R Z5017 u79 79) u106 106),Z1179,Z1179⟩,⟨(R u111 Z2020 111),(R Z5779 u106 106),(R u111 Z2020 111),(R u111 Z2020 111)⟩,⟨Z2891,Z7366,Z2891,Z2891⟩⟩,⟨⟨(R u65 Z418 65),Z4306,(R u65 Z418 65),(R u65 Z418 65)⟩,⟨Z1364,Z5292,Z1364,Z1364⟩,⟨(R u111 Z2221 111),(R (R Z6398 u64 64) u128 128),(R u111 Z2221 111),(R u111 Z2221 111)⟩,⟨(R u124 Z3092 124),(R (R Z7577 u64 64) u128 128),(R u124 Z3092 124),(R u124 Z3092 124)⟩⟩,⟨⟨(R u14 Z671 14),Z4538,(R u14 Z671 14),(R u14 Z671 14)⟩,⟨Z1572,(R Z5458 u91 91),Z1572,Z1572⟩,⟨(R u111 Z2481 111),Z6892,(R u111 Z2481 111),(R u111 Z2481 111)⟩,⟨Z3462,(R (R Z7826 u64 64) u128 128),Z3462,Z3462⟩⟩,⟨⟨(R u68 Z1010 68),Z4729,(R u68 Z1010 68),(R u68 Z1010 68)⟩,⟨(R u68 Z1859 68),Z5583,(R u68 Z1859 68),(R u68 Z1859 68)⟩,⟨(R u53 Z2724 53),(R (R Z7117 u64 64) u128 128),(R u53 Z2724 53),(R u53 Z2724 53)⟩,Z3719⟩⟩,⟨⟨⟨(R u65 Z206 65),(R Z4101 u79 79),(R u65 Z206 65),(R u65 Z206 65)⟩,⟨(R Z1233 u96 96),(R Z5052 u79 79),(R Z1233 u96 96),(R Z1233 u96 96)⟩,⟨Z2059,Z5842,Z2059,Z2059⟩,⟨(R u57 Z2918 57),(R (R (R Z7422 u16 16) u64 64) u128 128),(R u57 Z2918 57),(R u57 Z2918 57)⟩⟩,⟨⟨(R (R Z488 u78 78) u106 106),(R Z4350 u91 91),(R (R Z488 u78 78) u106 106),(R (R Z488 u78 78) u106 106)⟩,⟨Z1475,Z5335,Z1475,Z1475⟩,⟨(R u124 Z2278 124),Z6542,(R u124 Z2278 124),(R u124 Z2278 124)⟩,⟨(R Z3181 u64 64),(R (R Z7626 u64 64) u128 128),(R Z3181 u64 64),(R Z3181 u64 64)⟩⟩,⟨⟨(R (R Z806 u78 78) u79 79),(R Z4572 u106 106),(R (R Z806 u78 78) u79 79),(R (R Z806 u78 78) u79 79)⟩,⟨(R (R u32 (R Z1630 u16 16) 32) u64 64),(R Z5490 u91 91),(R (R u32 (R Z1630 u16 16) 32) u64 64),(R (R u32 (R Z1630 u16 16) 32) u64 64)⟩,⟨(R u121 (R u117 Z2551 117) 121),(R Z6940 u16 16),(R u121 (R u117 Z2551 117) 121),(R u121 (R u117 Z2551 117) 121)⟩,Z3563⟩,⟨⟨(R u86 Z1103 86),(R (R Z4937 u79 79) u91 91),(R u86 Z1103 86),(R u86 Z1103 86)⟩,⟨(R u117 (R u109 Z1917 109) 117),Z5674,(R u117 (R u109 Z1917 109) 117),(R u117 (R u109 Z1917 109) 117)⟩,⟨(R u117 Z2751 117),(R (R Z7166 u64 64) u128 128),(R u117 Z2751 117),(R u117 Z2751 117)⟩,Z3764⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z3831,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R u86 Z1127 86),(R Z4967 u79 79),(R u86 Z1127 86),(R u86 Z1127 86)⟩,⟨Z1966,(R Z5712 u106 106),Z1966,Z1966⟩,⟨(R u53 Z2807 53),(R (R Z7226 u64 64) u128 128),(R u53 Z2807 53),(R u53 Z2807 53)⟩⟩,⟨⟨(R Z328 u79 79),Z4228,(R Z328 u79 79),(R Z328 u79 79)⟩,⟨Z1311,Z5229,Z1311,Z1311⟩,⟨(R u121 Z2125 121),(R Z6042 u16 16),(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨(R u57 Z2951 57),(R Z7462 u16 16),(R u57 Z2951 57),(R u57 Z2951 57)⟩⟩,⟨⟨(R u4 Z560 4),Z4414,(R u4 Z560 4),(R u4 Z560 4)⟩,⟨(R u32 (R u14 Z1512 14) 32),Z5399,(R u32 (R u14 Z1512 14) 32),(R u32 (R u14 Z1512 14) 32)⟩,⟨Z2365,(R Z6764 u16 16),Z2365,Z2365⟩,⟨Z3331,(R (R Z7711 u64 64) u128 128),Z3331,Z3331⟩⟩,⟨⟨Z924,Z4653,Z924,Z924⟩,⟨(R Z1764 u106 106),Z5531,(R Z1764 u106 106),(R Z1764 u106 106)⟩,⟨Z2646,(R (R Z7021 u64 64) u128 128),Z2646,Z2646⟩,Z3617⟩⟩,⟨⟨⟨(R u4 (R u1 Z90 1) 4),Z3877,(R u4 (R u1 Z90 1) 4),(R u4 (R u1 Z90 1) 4)⟩,⟨Z1161,(R Z5001 u79 79),Z1161,Z1161⟩,⟨(R Z2003 u47 47),Z5749,(R Z2003 u47 47),(R Z2003 u47 47)⟩,⟨(R u117 Z2845 117),(R Z7298 u16 16),(R u117 Z2845 117),(R u117 Z2845 117)⟩⟩,⟨⟨(R u68 Z371 68),Z4272,(R u68 Z371 68),(R u68 Z371 68)⟩,⟨Z1336,Z5264,Z1336,Z1336⟩,⟨Z2189,(R Z6298 u16 16),Z2189,Z2189⟩,⟨(R u57 Z3013 57),Z7495,(R u57 Z3013 57),(R u57 Z3013 57)⟩⟩,⟨⟨(R u14 Z602 14),Z4505,(R u14 Z602 14),(R u14 Z602 14)⟩,⟨(R u32 Z1560 32),(R Z5430 u91 91),(R u32 Z1560 32),(R u32 Z1560 32)⟩,⟨(R u111 (R u109 Z2439 109) 111),Z6831,(R u111 (R u109 Z2439 109) 111),(R u111 (R u109 Z2439 109) 111)⟩,⟨Z3417,(R (R Z7790 u64 64) u128 128),Z3417,Z3417⟩⟩,⟨⟨(R u4 Z980 4),Z4701,(R u4 Z980 4),(R u4 Z980 4)⟩,⟨(R u4 Z1827 4),Z5566,(R u4 Z1827 4),(R u4 Z1827 4)⟩,⟨(R u124 Z2697 124),(R Z7075 u16 16),(R u124 Z2697 124),(R u124 Z2697 124)⟩,Z3686⟩⟩,⟨⟨⟨(R u68 Z166 68),(R Z4058 u79 79),(R u68 Z166 68),(R u68 Z166 68)⟩,⟨(R u32 Z1187 32),(R Z5025 u79 79),(R u32 Z1187 32),(R u32 Z1187 32)⟩,⟨Z2026,(R Z5785 u106 106),Z2026,Z2026⟩,⟨Z2898,Z7379,Z2898,Z2898⟩⟩,⟨⟨(R u65 Z427 65),(R Z4316 u91 91),(R u65 Z427 65),(R u65 Z427 65)⟩,⟨(R u32 Z1395 32),Z5297,(R u32 Z1395 32),(R u32 Z1395 32)⟩,⟨Z2230,Z6414,Z2230,Z2230⟩,⟨(R (R u124 Z3099 124) u128 128),Z7584,(R (R u124 Z3099 124) u128 128),(R (R u124 Z3099 124) u128 128)⟩⟩,⟨⟨(R (R u14 Z675 14) u16 16),Z4550,(R (R u14 Z675 14) u16 16),(R (R u14 Z675 14) u16 16)⟩,⟨(R (R Z1601 u91 91) u96 96),(R (R Z5466 u91 91) u106 106),(R (R Z1601 u91 91) u96 96),(R (R Z1601 u91 91) u96 96)⟩,⟨(R u111 Z2487 111),(R Z6902 u16 16),(R u111 Z2487 111),(R u111 Z2487 111)⟩,⟨Z3467,(R (R Z7839 u64 64) u128 128),Z3467,Z3467⟩⟩,⟨⟨(R u68 Z1016 68),(R (R Z4922 u79 79) u91 91),(R u68 Z1016 68),(R u68 Z1016 68)⟩,⟨(R u68 Z1864 68),Z5657,(R u68 Z1864 68),(R u68 Z1864 68)⟩,⟨(R u53 Z2732 53),(R (R Z7136 u64 64) u128 128),(R u53 Z2732 53),(R u53 Z2732 53)⟩,Z3725⟩⟩,⟨⟨⟨(R u65 Z213 65),(R Z4113 u79 79),(R u65 Z213 65),(R u65 Z213 65)⟩,⟨(R u57 Z1248 57),Z5197,(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨Z2067,Z5848,Z2067,Z2067⟩,⟨(R u57 Z2926 57),(R (R (R Z7433 u16 16) u64 64) u128 128),(R u57 Z2926 57),(R u57 Z2926 57)⟩⟩,⟨⟨Z493,(R Z4362 u91 91),Z493,Z493⟩,⟨Z1481,Z5352,Z1481,Z1481⟩,⟨(R u111 (R u109 Z2322 109) 111),(R (R Z6598 u64 64) u128 128),(R u111 (R u109 Z2322 109) 111),(R u111 (R u109 Z2322 109) 111)⟩,⟨Z3204,(R (R Z7651 u64 64) u128 128),Z3204,Z3204⟩⟩,⟨⟨(R (R Z810 u78 78) u96 96),(R Z4581 u106 106),(R (R Z810 u78 78) u96 96),(R (R Z810 u78 78) u96 96)⟩,⟨(R u65 Z1689 65),(R Z5495 u91 91),(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨Z2582,(R (R Z6958 u64 64) u128 128),Z2582,Z2582⟩,Z3575⟩,⟨⟨(R u86 Z1108 86),(R Z4943 u79 79),(R u86 Z1108 86),(R u86 Z1108 86)⟩,⟨Z1939,Z5679,Z1939,Z1939⟩,⟨(R u53 Z2755 53),(R Z7173 u16 16),(R u53 Z2755 53),(R u53 Z2755 53)⟩,Z3780⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p30711 ok30711)
