import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H4_R1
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
private def s30322 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 1294341) (lf 90117) (lf 90117)) (node (lf 12550791339) (lf 15301738596) (lf 12550791339) (lf 12550791339)) (node (lf 14027415695) (lf 882809987213590590) (lf 14027415695) (lf 14027415695)) (node (lf 974899) (lf 8560118002699601379364) (lf 974899) (lf 974899))) (node (node (lf 9887652990688889487364) (lf 981884784928833590) (lf 9887652990688889487364) (lf 9887652990688889487364)) (node (lf 11216124826914795094032) (lf 138001326563388) (lf 11216124826914795094032) (lf 11216124826914795094032)) (node (lf 1108004270018969750) (lf 7231862344203410636812) (lf 1108004270018969750) (lf 1108004270018969750)) (node (lf 9445872513900345131196) (lf 7674701319752812838968) (lf 9445872513900345131196) (lf 9445872513900345131196))) (node (node (lf 1269787) (lf 139649520484396) (lf 1269787) (lf 1269787)) (node (lf 1531963) (lf 1022405086409916438) (lf 1531963) (lf 1531963)) (node (lf 140752589619360) (lf 6936669408524805292054) (lf 140752589619360) (lf 140752589619360)) (lf 3178789)) (node (node (lf 55528894341157) (lf 123157516910646) (lf 55528894341157) (lf 55528894341157)) (node (lf 15369609413) (lf 828752498033885220) (lf 15369609413) (lf 15369609413)) (node (lf 893027) (lf 1153022670011826202) (lf 893027) (lf 893027)) (lf 3293529))) (node (node (node (lf 1597603) (lf 12482723845) (lf 1597603) (lf 1597603)) (node (lf 103915460059301) (lf 8412697194487219961932) (lf 103915460059301) (lf 103915460059301)) (node (lf 62128917192777) (lf 140750642503748) (lf 62128917192777) (lf 62128917192777)) (node (lf 1859795) (lf 1153018272770555942) (lf 1859795) (lf 1859795))) (node (node (lf 87420906365067) (lf 16912728188) (lf 87420906365067) (lf 87420906365067)) (node (lf 102266796662946) (lf 1022408384273760268) (lf 102266796662946) (lf 102266796662946)) (node (lf 15101272265) (lf 1153022669072302092) (lf 15101272265) (lf 15101272265)) (node (lf 1148555360443678910) (lf 1153030368875036732) (lf 1148555360443678910) (lf 1148555360443678910))) (node (node (lf 981886983952621706) (lf 117659421818926) (lf 981886983952621706) (lf 981886983952621706)) (node (lf 33539064504365) (lf 124804636852246) (lf 33539064504365) (lf 33539064504365)) (node (lf 130307766132933) (lf 1153011674626949142) (lf 130307766132933) (lf 130307766132933)) (lf 3408175)) (node (node (lf 88859811120682653817520134) (lf 1035927977907241014) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 5436416071) (lf 828753597545512998) (lf 5436416071) (lf 5436416071)) (node (lf 2056431) (lf 1153011675298037792) (lf 2056431) (lf 2056431)) (lf 3457381))) (node (node (node (lf 204805) (lf 15436144742) (lf 204805) (lf 204805)) (node (lf 8707709974640019669132) (lf 9371954913417183887446) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 14698602707) (lf 140753059471464) (lf 14698602707) (lf 14698602707)) (node (lf 8121147479) (lf 7010591507102250238000) (lf 8121147479) (lf 8121147479))) (node (node (lf 5435957261) (lf 1026943870946803808) (lf 5435957261) (lf 5435957261)) (node (lf 105015777091763) (lf 76972458491916) (lf 105015777091763) (lf 105015777091763)) (node (lf 8389402715) (lf 6936651389728249266190) (lf 8389402715) (lf 8389402715)) (node (lf 3178761) (lf 140750776680518) (lf 3178761) (lf 3178761))) (node (node (lf 105014166282391) (lf 13690830900) (lf 105014166282391) (lf 105014166282391)) (node (lf 105015911309471) (lf 1022431474957811738) (lf 105015911309471) (lf 105015911309471)) (node (lf 135805324288167) (lf 828744801116946454) (lf 135805324288167) (lf 135805324288167)) (lf 3227961)) (node (node (lf 1384489) (lf 9371954898024021098554) (lf 1384489) (lf 1384489)) (node (lf 14564335817) (lf 882802290632196144) (lf 14564335817) (lf 14564335817)) (node (lf 8389501005) (lf 828750298675085344) (lf 8389501005) (lf 8389501005)) (lf 3285391))) (node (node (node (lf 109962438246534) (lf 1035951068658057312) (lf 109962438246534) (lf 109962438246534)) (node (lf 105015240155279) (lf 8486529217773582450784) (lf 105015240155279) (lf 105015240155279)) (node (lf 52232641470535) (lf 6493947545257412608012) (lf 52232641470535) (lf 52232641470535)) (node (lf 13872496543863466164280) (lf 882802290296651824) (lf 13872496543863466164280) (lf 13872496543863466164280))) (node (node (lf 1237015) (lf 100067101294636) (lf 1237015) (lf 1237015)) (node (lf 9076626847213796245654) (lf 1022413881966198798) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 6510338137) (lf 6789194530728616263694) (lf 6510338137) (lf 6510338137)) (lf 3293455)) (node (node (lf 1297089471455625232) (lf 1135026961187029044) (lf 1297089471455625232) (lf 1297089471455625232)) (node (lf 13356277955) (lf 1022424878290599968) (lf 13356277955) (lf 13356277955)) (node (lf 62129454227529) (lf 6493974574551758274586) (lf 62129454227529) (lf 62129454227529)) (lf 3211591)) (node (node (lf 12416524453) (lf 138552827412566) (lf 12416524453) (lf 12416524453)) (node (lf 5436448837) (lf 101161714303032) (lf 5436448837) (lf 5436448837)) (node (lf 17114718439) (lf 1153035864554209312) (lf 17114718439) (lf 17114718439)) (lf 3473785)))) (node (node (node (node (lf 548871) (lf 11543830572) (lf 548871) (lf 548871)) (node (lf 6862972516324592599178) (lf 15435956326) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 13624729743) (lf 1022435875420307518) (lf 13624729743) (lf 13624729743)) (node (lf 2023669) (lf 846766896207855652) (lf 2023669) (lf 2023669))) (node (node (lf 9887797121270329483268) (lf 1135007172259708982) (lf 9887797121270329483268) (lf 9887797121270329483268)) (node (lf 97318457409704) (lf 138004279394403) (lf 97318457409704) (lf 97318457409704)) (node (lf 66526963769431) (lf 7674593209172499939340) (lf 66526963769431) (lf 66526963769431)) (node (lf 2089087) (lf 7674737348549831868472) (lf 2089087) (lf 2089087))) (node (node (lf 1270064574753816586) (lf 9298077842039919706156) (lf 1270064574753816586) (lf 1270064574753816586)) (node (lf 94905178115550791936065562) (lf 1022413882503069718) (lf 94905178115550791936065562) (lf 94905178115550791936065562)) (node (lf 843875) (lf 6493974572352735019030) (lf 843875) (lf 843875)) (lf 3326245)) (node (node (lf 95119098552483) (lf 12214796342) (lf 95119098552483) (lf 95119098552483)) (node (lf 12027664485213765386246) (lf 882795693562429476) (lf 12027664485213765386246) (lf 12027664485213765386246)) (node (lf 909387) (lf 7674728324857902694426) (lf 909387) (lf 909387)) (lf 3178845))) (node (node (node (lf 565253) (lf 13691314252) (lf 565253) (lf 565253)) (node (lf 97318390243469) (lf 8486529206778466173004) (lf 97318390243469) (lf 97318390243469)) (node (lf 14027432137) (lf 1044959921408114758) (lf 14027432137) (lf 14027432137)) (node (lf 8389599349) (lf 7231970444888118886438) (lf 8389599349) (lf 8389599349))) (node (node (lf 96217938911371) (lf 1035940075085283404) (lf 96217938911371) (lf 96217938911371)) (node (lf 93091568025198314593337380) (lf 828739303894351884) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 6376087579) (lf 7674728317161321299980) (lf 6376087579) (lf 6376087579)) (node (lf 141304291885280) (lf 1153040264479834172) (lf 141304291885280) (lf 141304291885280))) (node (node (lf 1269901) (lf 126455514972206) (lf 1269901) (lf 1269901)) (node (lf 12685107373) (lf 1022405086678351898) (lf 12685107373) (lf 12685107373)) (node (lf 130307497435301) (lf 7305658333195195957270) (lf 130307497435301) (lf 130307497435301)) (lf 3211569)) (node (node (lf 127004935774371) (lf 119859250413626) (lf 127004935774371) (lf 127004935774371)) (node (lf 5973286981) (lf 891803992328814630) (lf 5973286981) (lf 5973286981)) (node (lf 1859755) (lf 6789194540624220913696) (lf 1859755) (lf 1859755)) (lf 3457383))) (node (node (node (lf 335889) (lf 16912449543) (lf 335889) (lf 335889)) (node (lf 26941189316623) (lf 1035945569556414550) (lf 26941189316623) (lf 26941189316623)) (node (lf 1777875) (lf 7674485122781442850828) (lf 1777875) (lf 1777875)) (node (lf 8523800631) (lf 7969822198936891752496) (lf 8523800631) (lf 8523800631))) (node (node (lf 9731956877) (lf 1035953269224816740) (lf 9731956877) (lf 9731956877)) (node (lf 135802505339063) (lf 140752723214348) (lf 135802505339063) (lf 135802505339063)) (node (lf 191323345518682) (lf 8559982882616152113166) (lf 191323345518682) (lf 191323345518682)) (node (lf 3293449) (lf 140751447769168) (lf 3293449) (lf 3293449))) (node (node (lf 105014032031887) (lf 15301640244) (lf 105014032031887) (lf 105014032031887)) (node (lf 140200551866527) (lf 140747823931418) (lf 140200551866527) (lf 140200551866527)) (node (lf 9076870068535266394278) (lf 7305757412386998288406) (lf 9076870068535266394278) (lf 9076870068535266394278)) (lf 3440955)) (node (node (lf 7046766631) (lf 125358016593996) (lf 7046766631) (lf 7046766631)) (node (lf 6107537483) (lf 124806381682736) (lf 6107537483) (lf 6107537483)) (node (lf 15906676941) (lf 7969840204539308245024) (lf 15906676941) (lf 15906676941)) (lf 3457393))) (node (node (node (lf 1812062219) (lf 819749700785061932) (lf 1812062219) (lf 1812062219)) (node (lf 7010555477762724118670) (lf 9298194964217533874272) (lf 7010555477762724118670) (lf 7010555477762724118670)) (node (lf 103367511432038939215151174) (lf 6051252709085342334988) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 1040507) (lf 7969930285327948841008) (lf 1040507) (lf 1040507))) (node (node (lf 10256777044238889312262) (lf 8486322023603420708908) (lf 10256777044238889312262) (lf 10256777044238889312262)) (node (lf 66524279136309) (lf 882783598934523918) (lf 66524279136309) (lf 66524279136309)) (node (lf 53332690018337) (lf 8560081961807954444302) (lf 53332690018337) (lf 53332690018337)) (lf 3227927)) (node (node (lf 15100813457) (lf 125352379449396) (lf 15100813457) (lf 15100813457)) (node (lf 55530505183301) (lf 972865487086747680) (lf 55530505183301) (lf 55530505183301)) (node (lf 66528037642281) (lf 7674566195271317061658) (lf 66528037642281) (lf 66528037642281)) (lf 3342663)) (node (node (lf 15637881001) (lf 126458467762266) (lf 15637881001) (lf 15637881001)) (node (lf 5167947789) (lf 855787289937690684) (lf 5167947789) (lf 5167947789)) (node (lf 17114718383) (lf 140748226543648) (lf 17114718383) (lf 17114718383)) (lf 3375485)))) (node (node (node (node (lf 286739) (lf 425989) (lf 286739) (lf 286739)) (node (lf 33538393350157) (lf 983152) (lf 33538393350157) (lf 33538393350157)) (node (lf 1071971074081079438) (lf 1022425980218163268) (lf 1071971074081079438) (lf 1071971074081079438)) (node (lf 2007219) (lf 8560172045895129923620) (lf 2007219) (lf 2007219))) (node (node (lf 13758505101) (lf 13691502668) (lf 13758505101) (lf 13758505101)) (node (lf 1466419) (lf 1022399588180606988) (lf 1466419) (lf 1466419)) (node (lf 66526963769369) (lf 7969786150348663422988) (lf 66526963769369) (lf 66526963769369)) (node (lf 14093884496544365527102) (lf 1153040264211398712) (lf 14093884496544365527102) (lf 14093884496544365527102))) (node (node (lf 12550660251) (lf 1035922479812231212) (lf 12550660251) (lf 12550660251)) (node (lf 103916399648923) (lf 1130506870629826582) (lf 103916399648923) (lf 103916399648923)) (node (lf 1892579) (lf 7305631311597431685142) (lf 1892579) (lf 1892579)) (lf 3260711)) (node (node (lf 1026915284316102818) (lf 8486421108292781178934) (lf 1026915284316102818) (lf 1026915284316102818)) (node (lf 14430052551) (lf 972867686110003236) (lf 14430052551) (lf 14430052551)) (node (lf 614443) (lf 8560226083593100328986) (lf 614443) (lf 614443)) (lf 3162463))) (node (node (node (lf 319495) (lf 14630469637) (lf 319495) (lf 319495)) (node (lf 103915460010125) (lf 1035940072535146572) (lf 103915460010125) (lf 103915460010125)) (node (lf 15101206673) (lf 140752723771472) (lf 15101206673) (lf 15101206673)) (node (lf 8389566517) (lf 7674701309857208188966) (lf 8389566517) (lf 8389566517))) (node (node (lf 6420178585566483398790) (lf 1008923974879150166) (lf 6420178585566483398790) (lf 6420178585566483398790)) (node (lf 1499191) (lf 1022421578413490188) (lf 1499191) (lf 1499191)) (node (lf 50033349713947) (lf 1153035863212032012) (lf 50033349713947) (lf 50033349713947)) (node (lf 3162371) (lf 8560181070686570725444) (lf 3162371) (lf 3162371))) (node (node (lf 1548449) (lf 139649654702126) (lf 1548449) (lf 1548449)) (node (lf 138551150198956) (lf 792718203456716826) (lf 138551150198956) (lf 138551150198956)) (node (lf 9003056068993060733092) (lf 7231916392896497319958) (lf 9003056068993060733092) (lf 9003056068993060733092)) (lf 3375413)) (node (node (lf 127005338427555) (lf 12483166266) (lf 127005338427555) (lf 127005338427555)) (node (lf 7047159881) (lf 1022435873809694758) (lf 7047159881) (lf 7047159881)) (node (lf 9224444023323630321834) (lf 7969786161343779700768) (lf 9224444023323630321834) (lf 9224444023323630321834)) (lf 3228009))) (node (node (node (lf 598057) (lf 17046757502) (lf 598057) (lf 598057)) (node (lf 91277957943850287122169894) (lf 8412724223781565628506) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (node (lf 2007257) (lf 6124994649384040972300) (lf 2007257) (lf 2007257)) (node (lf 17114783975) (lf 7231970450385677025328) (lf 17114783975) (lf 17114783975))) (node (node (lf 11879456909) (lf 95669054717996) (lf 11879456909) (lf 11879456909)) (node (lf 105015642841239) (lf 1022401787338113038) (lf 105015642841239) (lf 105015642841239)) (node (lf 69825498701911) (lf 7231844330904412749838) (lf 69825498701911) (lf 69825498701911)) (lf 3244301)) (node (node (lf 855771900802187406) (lf 16912449588) (lf 855771900802187406) (lf 855771900802187406)) (node (lf 140200551768223) (lf 1022408385615937568) (lf 140200551768223) (lf 140200551768223)) (node (lf 1908841) (lf 8560136009401529499670) (lf 1908841) (lf 1908841)) (lf 3350935)) (node (node (lf 3825606697) (lf 138552156323916) (lf 3825606697) (lf 3825606697)) (node (lf 13758980235) (lf 140754334122032) (lf 13758980235) (lf 13758980235)) (node (lf 15906480301) (lf 882793494203629600) (lf 15906480301) (lf 15906480301)) (lf 3424627))) (node (node (node (lf 13624254603) (lf 11678236718) (lf 13624254603) (lf 13624254603)) (node (lf 8781505959783715618958) (lf 1135033558257041510) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 119311441649815) (lf 7231844329804901122060) (lf 119311441649815) (lf 119311441649815)) (node (lf 2089211) (lf 972874282844225584) (lf 2089211) (lf 2089211))) (node (node (lf 117658348609670) (lf 117659287601196) (lf 117658348609670) (lf 117658348609670)) (node (lf 66524279119897) (lf 972855591482097678) (lf 66524279119897) (lf 66524279119897)) (node (lf 6510223393) (lf 1153029266276384782) (lf 6510223393) (lf 6510223393)) (lf 3195163)) (node (node (lf 11208532131) (lf 8053981236) (lf 11208532131) (lf 11208532131)) (node (lf 11953940561512599404548) (lf 1044923081460310048) (lf 11953940561512599404548) (lf 11953940561512599404548)) (node (lf 128108608659625) (lf 1153011674895384602) (lf 128108608659625) (lf 128108608659625)) (lf 3293521)) (node (node (lf 3959791659) (lf 139652607492186) (lf 3959791659) (lf 3959791659)) (node (lf 114912724033677) (lf 936852083230507068) (lf 114912724033677) (lf 114912724033677)) (node (lf 13577312605488510992432) (lf 6789194542823244169252) (lf 13577312605488510992432) (lf 13577312605488510992432)) (lf 3473789)))) (node (node (node (node (lf 1335431) (lf 963870384875814966) (lf 1335431) (lf 1335431)) (node (lf 90673421238059478307651596) (lf 17046683768) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 1712209) (lf 107758784069700) (lf 1712209) (lf 1712209)) (node (lf 2023603) (lf 1153035864822644772) (lf 2023603) (lf 2023603))) (node (node (lf 1215980696489771014) (lf 15302115428) (lf 1215980696489771014) (lf 1215980696489771014)) (node (lf 3959873587) (lf 1022405085738827788) (lf 3959873587) (lf 3959873587)) (node (lf 103972048137830297584074776) (lf 7231952416195958210572) (lf 103972048137830297584074776) (lf 103972048137830297584074776)) (node (lf 1153061709118619886) (lf 1153025970828460092) (lf 1153061709118619886) (lf 1153061709118619886))) (node (node (lf 14698373275) (lf 8264961095818015064110) (lf 14698373275) (lf 14698373275)) (node (lf 9224227824150619963546) (lf 1022425977131155478) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 57731139018789) (lf 6789140491931134230550) (lf 57731139018789) (lf 57731139018789)) (lf 3440941)) (node (node (lf 1368103) (lf 8486484158687564480566) (lf 1368103) (lf 1368103)) (node (lf 15503909063) (lf 1044959919126413348) (lf 15503909063) (lf 15503909063)) (node (lf 2056429) (lf 6789140497428692369440) (lf 2056429) (lf 2056429)) (lf 3342687))) (node (node (node (lf 1368199) (lf 15033171975) (lf 1368199) (lf 1368199)) (node (lf 6936768500368374268044) (lf 8412724221582542372950) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 5839151171) (lf 1044959922616074328) (lf 5839151171) (lf 5839151171)) (node (lf 2007269) (lf 1153040263003439142) (lf 2007269) (lf 2007269))) (node (node (lf 3288473615) (lf 1035947771666677850) (lf 3288473615) (lf 3288473615)) (node (lf 34638307581975) (lf 1022425976460066828) (lf 34638307581975) (lf 34638307581975)) (node (lf 137453651968154) (lf 5903633721598635327502) (lf 137453651968154) (lf 137453651968154)) (node (lf 3293443) (lf 140750642462788) (lf 3293443) (lf 3293443))) (node (node (lf 88521357615255) (lf 1035923579323858990) (lf 88521357615255) (lf 88521357615255)) (node (lf 69823216705583) (lf 855768598240018458) (lf 69823216705583) (lf 69823216705583)) (node (lf 108203214782563847118798918) (lf 6936804516513626652694) (lf 108203214782563847118798918) (lf 108203214782563847118798918)) (lf 3522869)) (node (node (lf 8486285992611741450374) (lf 9298077849736501100602) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 15638012103) (lf 828759095103651888) (lf 15638012103) (lf 15638012103)) (node (lf 7584194637) (lf 6936804522011184791584) (lf 7584194637) (lf 7584194637)) (lf 3359083))) (node (node (node (lf 1646727) (lf 1135019265344110668) (lf 1646727) (lf 1646727)) (node (lf 105015240155307) (lf 9298185953719744233562) (lf 105015240155307) (lf 105015240155307)) (node (lf 48934106587207) (lf 7231799293808627335180) (lf 48934106587207) (lf 48934106587207)) (node (lf 16577781943) (lf 7969849220534656024624) (lf 16577781943) (lf 16577781943))) (node (node (lf 14027202705) (lf 11543150636) (lf 14027202705) (lf 14027202705)) (node (lf 135801968320663) (lf 1022407284896333838) (lf 135801968320663) (lf 135801968320663)) (node (lf 1576329145255452762) (lf 738668410522861582) (lf 1576329145255452762) (lf 1576329145255452762)) (lf 3162383)) (node (node (lf 158331889188880) (lf 1135019264605519924) (lf 158331889188880) (lf 158331889188880)) (node (lf 1144019321196232862) (lf 1022418281220735008) (lf 1144019321196232862) (lf 1144019321196232862)) (node (lf 62129454243913) (lf 936831192174034966) (lf 62129454243913) (lf 62129454243913)) (lf 3227973)) (node (node (lf 11879653543) (lf 125358687682646) (lf 11879653543) (lf 11879653543)) (node (lf 14698504387) (lf 891813887933464632) (lf 14698504387) (lf 14698504387)) (node (lf 7584210991) (lf 8560181050895361425440) (lf 7584210991) (lf 7584210991)) (lf 3375481))) (node (node (node (lf 11476885643) (lf 123155906297908) (lf 11476885643) (lf 11476885643)) (node (lf 62125695688721) (lf 137999447515168) (lf 62125695688721) (lf 62125695688721)) (node (lf 1108004270019068102) (lf 8560009903114404757516) (lf 1108004270019068102) (lf 1108004270019068102)) (node (lf 14020088513050675347516) (lf 1153049059767681072) (lf 14020088513050675347516) (lf 14020088513050675347516))) (node (node (lf 5972893719) (lf 126455380754476) (lf 5972893719) (lf 5972893719)) (node (lf 1515702) (lf 1044959917650018318) (lf 1515702) (lf 1515702)) (node (lf 141302345441441) (lf 140747018584078) (lf 141302345441441) (lf 141302345441441)) (lf 3211553)) (node (node (lf 12013854883) (lf 837769594302578742) (lf 12013854883) (lf 12013854883)) (node (lf 15369543875) (lf 747687704741068836) (lf 15369543875) (lf 15369543875)) (node (lf 1049465172316979368) (lf 7674638252865355120666) (lf 1049465172316979368) (lf 1049465172316979368)) (lf 3178841)) (node (node (lf 11611234467) (lf 15033368672) (lf 11611234467) (lf 11611234467)) (node (lf 1062963875027697804) (lf 124807186989116) (lf 1062963875027697804) (lf 1062963875027697804)) (node (lf 974965) (lf 8560081973902582349860) (lf 974965) (lf 974965)) (lf 3408255))))) (node (node (node (node (node (lf 155653) (lf 1294343) (lf 155653) (lf 155653)) (node (lf 11745452171) (lf 15301804132) (lf 11745452171) (lf 11745452171)) (node (lf 16040730823) (lf 891817186468347966) (lf 16040730823) (lf 16040730823)) (node (lf 811091) (lf 1153022670682914852) (lf 811091) (lf 811091))) (node (node (lf 9887797105876965343236) (lf 1008906382693105718) (lf 9887797105876965343236) (lf 9887797105876965343236)) (node (lf 97318524526761) (lf 138001460781118) (lf 97318524526761) (lf 97318524526761)) (node (lf 1108003719927611542) (lf 7674584201973245181964) (lf 1108003719927611542) (lf 1108003719927611542)) (node (lf 1153060609606975676) (lf 7674728341350577111096) (lf 1153060609606975676) (lf 1153060609606975676))) (node (node (lf 50031738707987) (lf 8043699245025388494892) (lf 50031738707987) (lf 50031738707987)) (node (lf 34638710399003) (lf 738672808904917014) (lf 34638710399003) (lf 34638710399003)) (node (lf 140752589553824) (lf 7674539171474529533974) (lf 140752589553824) (lf 140752589553824)) (lf 3195173)) (node (node (lf 88253503491431971867082756) (lf 125356540198966) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 1026932878649893058) (lf 846766896543399972) (lf 1026932878649893058) (lf 1026932878649893058)) (node (lf 1007725) (lf 7231970438291049119770) (lf 1007725) (lf 1007725)) (lf 3342681))) (node (node (node (lf 106663500660870) (lf 12482723847) (lf 106663500660870) (lf 106663500660870)) (node (lf 95119232770189) (lf 981896877006602316) (lf 95119232770189) (lf 95119232770189)) (node (lf 12396644407632368042000) (lf 140752723673156) (lf 12396644407632368042000) (lf 12396644407632368042000)) (node (lf 1859763) (lf 7674674288259443916838) (lf 1859763) (lf 1859763))) (node (node (lf 96216999387275) (lf 17046945918) (lf 96216999387275) (lf 96216999387275)) (node (lf 33538930286643) (lf 792710506875322380) (lf 33538930286643) (lf 33538930286643)) (node (lf 123159866687688) (lf 7674692288364302270476) (lf 123159866687688) (lf 123159866687688)) (node (lf 141304359002337) (lf 7969930291925018607676) (lf 141304359002337) (lf 141304359002337))) (node (node (lf 1319067) (lf 119858445107246) (lf 1319067) (lf 1319067)) (node (lf 68723570860085) (lf 1044917583902171158) (lf 68723570860085) (lf 68723570860085)) (node (lf 130307766132901) (lf 6789149499130388987926) (lf 130307766132901) (lf 130307766132901)) (lf 3457327)) (node (node (lf 88859811120685952352403462) (lf 1135007169977974838) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 5973286983) (lf 846767996055027750) (lf 5973286983) (lf 5973286983)) (node (lf 1958091) (lf 7305658338692754096160) (lf 1958091) (lf 1958091)) (lf 3359079))) (node (node (node (lf 335877) (lf 1106032) (lf 335877) (lf 335877)) (node (lf 8707709976289488437388) (lf 8486529212276024311894) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 14430134467) (lf 140754334580840) (lf 14430134467) (lf 14430134467)) (node (lf 8121147447) (lf 7231952435987167510576) (lf 8121147447) (lf 8121147447))) (node (node (lf 3288604689) (lf 1035951070201561184) (lf 3288604689) (lf 3288604689)) (node (lf 101717107957927) (lf 124803965763596) (lf 101717107957927) (lf 101717107957927)) (node (lf 8389353549) (lf 7231799294908138962958) (lf 8389353549) (lf 8389353549)) (node (lf 3211529) (lf 1153049061244076102) (lf 3211529) (lf 3211529))) (node (node (lf 105014166282383) (lf 14362001460) (lf 105014166282383) (lf 105014166282383)) (node (lf 140200551866551) (lf 972862188551864346) (lf 140200551866551) (lf 140200551866551)) (node (lf 128108608413863) (lf 8560117995003019984918) (lf 128108608413863) (lf 128108608413863)) (lf 3277113)) (node (node (lf 2751782949) (lf 117661435084876) (lf 2751782949) (lf 2751782949)) (node (lf 15638077641) (lf 1022425978875985968) (lf 15638077641) (lf 15638077641)) (node (lf 8389500973) (lf 8560118000500578123808) (lf 8389500973) (lf 8389500973)) (lf 3375473))) (node (node (node (lf 1138699) (lf 1135030260460388448) (lf 1138699) (lf 1138699)) (node (lf 131404458762415) (lf 1026943867859796064) (lf 131404458762415) (lf 131404458762415)) (node (lf 52232641470487) (lf 7674539165976971395084) (lf 52232641470487) (lf 52232641470487)) (node (lf 13872496543863466033208) (lf 8560172052492199690288) (lf 13872496543863466033208) (lf 13872496543863466033208))) (node (node (lf 10256632912558071889926) (lf 7896026213243641315372) (lf 10256632912558071889926) (lf 10256632912558071889926)) (node (lf 9076653869361651826838) (lf 828740403405979662) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 6510338129) (lf 7674638246268285353998) (lf 6510338129) (lf 6510338129)) (lf 3326223)) (node (node (lf 1297089471455625232) (lf 123152819290164) (lf 1297089471455625232) (lf 1297089471455625232)) (node (lf 14161600707) (lf 891800693793931296) (lf 14161600707) (lf 14161600707)) (node (lf 62129454227497) (lf 6789122479731647971354) (lf 62129454227497) (lf 62129454227497)) (lf 3227975)) (node (node (lf 15637749925) (lf 139652339056726) (lf 15637749925) (lf 15637749925)) (node (lf 44535388872717) (lf 1044936275599843384) (lf 44535388872717) (lf 44535388872717)) (node (lf 1958119) (lf 972865486751203360) (lf 1958119) (lf 1958119)) (lf 3539321)))) (node (node (node (node (lf 155659) (lf 11677319173) (lf 155659) (lf 155659)) (node (lf 1417261) (lf 15436021862) (lf 1417261) (lf 1417261)) (node (lf 16040648847) (lf 1044939574134726718) (lf 16040648847) (lf 16040648847)) (node (lf 2056437) (lf 1153024869706203172) (lf 2056437) (lf 2056437))) (node (node (lf 11610988683) (lf 12483543098) (lf 11610988683) (lf 11610988683)) (node (lf 97318457409680) (lf 639588119544446988) (lf 97318457409680) (lf 97318457409680)) (node (lf 66526426882121) (lf 6789194529629104635916) (lf 66526426882121) (lf 66526426882121)) (node (lf 14093884496544902529118) (lf 7969930289725995352120) (lf 14093884496544902529118) (lf 14093884496544902529118))) (node (node (lf 1270064576834265106) (lf 8265123224305089069100) (lf 1270064576834265106) (lf 1270064576834265106)) (node (lf 94905178124557991190806554) (lf 828744801452490774) (lf 94905178124557991190806554) (lf 94905178124557991190806554)) (node (lf 811075) (lf 6789122477532624715798) (lf 811075) (lf 811075)) (lf 3162407)) (node (node (lf 125905692565667) (lf 138550679928886) (lf 125905692565667) (lf 125905692565667)) (node (lf 12027736542807803314182) (lf 1022424878559035428) (lf 12027736542807803314182) (lf 12027736542807803314182)) (node (lf 909355) (lf 8560172040397571784730) (lf 909355) (lf 909355)) (lf 3195229))) (node (node (node (lf 1105927) (lf 14362001413) (lf 1105927) (lf 1105927)) (node (lf 103915728511117) (lf 1026932872743518284) (lf 103915728511117) (lf 103915728511117)) (node (lf 15101206733) (lf 1022435876628267088) (lf 15101206733) (lf 15101206733)) (node (lf 8121131109) (lf 7674692302657953431590) (lf 8121131109) (lf 8121131109))) (node (node (lf 10671480971) (lf 112160790216780) (lf 10671480971) (lf 10671480971)) (node (lf 11363716799950966136882) (lf 846753702403866636) (lf 11363716799950966136882) (lf 11363716799950966136882)) (node (lf 6107586587) (lf 8560172032700990390284) (lf 6107586587) (lf 6107586587)) (node (lf 141304291885280) (lf 140750105591868) (lf 141304291885280) (lf 141304291885280))) (node (node (lf 1548443) (lf 11677859886) (lf 1548443) (lf 1548443)) (node (lf 139100906021037) (lf 738675007928172570) (lf 139100906021037) (lf 139100906021037)) (node (lf 9003074085041039229124) (lf 7674593214670058078230) (lf 9003074085041039229124) (lf 9003074085041039229124)) (lf 3244337)) (node (node (lf 100617059377319) (lf 123157785346106) (lf 100617059377319) (lf 100617059377319)) (node (lf 7047028805) (lf 1022425978204897318) (lf 7047028805) (lf 7047028805)) (node (lf 2056395) (lf 6936768493214165762080) (lf 2056395) (lf 2056395)) (lf 3539303))) (node (node (node (lf 598033) (lf 16912539772) (lf 598033) (lf 598033)) (node (lf 34637904994319) (lf 1035945570093285462) (lf 34637904994319) (lf 34637904994319)) (node (lf 1728709) (lf 1152999579327774732) (lf 1728709) (lf 1728709)) (node (lf 7986798679) (lf 828759094768107568) (lf 7986798679) (lf 7986798679))) (node (node (lf 10805715087) (lf 125354929750116) (lf 10805715087) (lf 10805715087)) (node (lf 101717107859607) (lf 675618016075104270) (lf 101717107859607) (lf 101717107859607)) (node (lf 191323345518668) (lf 1153006176531857422) (lf 191323345518668) (lf 191323345518668)) (node (lf 3326217) (lf 140751984640088) (lf 3326217) (lf 3326217))) (node (node (lf 105014031999119) (lf 15435874356) (lf 105014031999119) (lf 105014031999119)) (node (lf 105015642808479) (lf 738678306463055904) (lf 105015642808479) (lf 105015642808479)) (node (lf 8781695141208057757862) (lf 7674692293861860409366) (lf 8781695141208057757862) (lf 8781695141208057757862)) (lf 3473723)) (node (node (lf 3288670245) (lf 126457528238156) (lf 3288670245) (lf 3288670245)) (node (lf 1679563) (lf 1044931877553332272) (lf 1679563) (lf 1679563)) (node (lf 15906676909) (lf 846764697184600096) (lf 15906676909) (lf 15906676909)) (lf 3482023))) (node (node (node (lf 9597722763) (lf 11544018988) (lf 9597722763) (lf 9597722763)) (node (lf 8781505959783715651750) (lf 1035953266674679908) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 103367511432038939215151126) (lf 6125039685380314759180) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 1007707) (lf 936845485825196080) (lf 1007707) (lf 1007707))) (node (node (lf 10256777044238822162438) (lf 102266124582956) (lf 10256777044238822162438) (lf 10256777044238822162438)) (node (lf 66524279136297) (lf 1022424877082640398) (lf 66524279136297) (lf 66524279136297)) (node (lf 53332689952801) (lf 1153018271159943182) (lf 53332689952801) (lf 53332689952801)) (lf 3277079)) (node (node (lf 123156108132496) (lf 1135032458745249844) (lf 123156108132496) (lf 123156108132496)) (node (lf 11953832472922519257092) (lf 1022435873407041568) (lf 11953832472922519257092) (lf 11953832472922519257092)) (node (lf 108807456308923179341512744) (lf 8560009910810986151962) (lf 108807456308923179341512744) (lf 108807456308923179341512744)) (lf 3211601)) (node (node (lf 8560118009301034123428) (lf 14630649946) (lf 8560118009301034123428) (lf 8560118009301034123428)) (node (lf 114912724082885) (lf 882808887701962812) (lf 114912724082885) (lf 114912724082885)) (node (lf 1958063) (lf 1153049058693939232) (lf 1958063) (lf 1958063)) (lf 3391869)))) (node (node (node (node (lf 548883) (lf 425991) (lf 548883) (lf 548883)) (node (lf 33538124849165) (lf 16912449648) (lf 33538124849165) (lf 33538124849165)) (node (lf 130855844003982) (lf 1022431477776384068) (lf 130855844003982) (lf 130855844003982)) (node (lf 2056439) (lf 1153030367264423972) (lf 2056439) (lf 2056439))) (node (node (lf 13758734477) (lf 14362591318) (lf 13758734477) (lf 13758734477)) (node (lf 3691421747) (lf 693631315072991244) (lf 3691421747) (lf 3691421747)) (node (lf 12691900407449987498056) (lf 792710506539778060) (lf 12691900407449987498056) (lf 12691900407449987498056)) (node (lf 115457101795695841518534718) (lf 140749837156408) (lf 115457101795695841518534718) (lf 115457101795695841518534718))) (node (node (lf 14698143899) (lf 1144008871808729132) (lf 14698143899) (lf 14698143899)) (node (lf 105015911276699) (lf 882787996981035030) (lf 105015911276699) (lf 105015911276699)) (node (lf 1859779) (lf 7674566193072293806102) (lf 1859779) (lf 1859779)) (lf 3309863)) (node (node (lf 125355601207458) (lf 9298077847537477845046) (lf 125355601207458) (lf 125355601207458)) (node (lf 14430036163) (lf 1022435873675477028) (lf 14430036163) (lf 14430036163)) (node (lf 109412288176133264657432618) (lf 1153035864151556122) (lf 109412288176133264657432618) (lf 109412288176133264657432618)) (lf 3244383))) (node (node (node (lf 581639) (lf 14630469639) (lf 581639) (lf 581639)) (node (lf 130304812884133) (lf 9298194953222417596492) (lf 130304812884133) (lf 130304812884133)) (node (lf 1008921229187940496) (lf 118753900347480) (lf 1008921229187940496) (lf 1008921229187940496)) (node (lf 7852564533) (lf 7969849215037097885734) (lf 7852564533) (lf 7852564533))) (node (node (lf 1187857) (lf 1144031963700510806) (lf 1187857) (lf 1187857)) (node (lf 34638441930791) (lf 882782499422896140) (lf 34638441930791) (lf 34638441930791)) (node (lf 104576584825607806998102042) (lf 1044912086343991308) (lf 104576584825607806998102042) (lf 104576584825607806998102042)) (node (lf 3195139) (lf 936856480941473860) (lf 3195139) (lf 3195139))) (node (node (lf 12684894349) (lf 8265105211006091182126) (lf 12684894349) (lf 12684894349)) (node (lf 1564735) (lf 828747000475746330) (lf 1564735) (lf 1564735)) (node (lf 9003074083391570215076) (lf 7674638250666331865110) (lf 9003074083391570215076) (lf 9003074083391570215076)) (lf 3391797)) (node (node (lf 127005875298467) (lf 12483231802) (lf 127005875298467) (lf 127005875298467)) (node (lf 13490512069) (lf 1044926379995193382) (lf 13490512069) (lf 13490512069)) (node (lf 1941613) (lf 792721501656055840) (lf 1941613) (lf 1941613)) (lf 3260777))) (node (node (node (lf 79791760605869320014184452) (lf 981896878013235276) (lf 79791760605869320014184452) (lf 79791760605869320014184452)) (node (lf 91277957943850287122169870) (lf 8486511200076538052698) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 2007237) (lf 6493929530858903093260) (lf 2007237) (lf 2007237)) (node (lf 17114783959) (lf 7674692308155511570480) (lf 17114783959) (lf 17114783959))) (node (node (lf 14026940557) (lf 783720900679024684) (lf 14026940557) (lf 14026940557)) (node (lf 100617327796375) (lf 720654012348891150) (lf 100617327796375) (lf 100617327796375)) (node (lf 69825364451415) (lf 7674566188674247294990) (lf 69825364451415) (lf 69825364451415)) (lf 3260685)) (node (node (lf 855771900802154638) (lf 17046683700) (lf 855771900802154638) (lf 855771900802154638)) (node (lf 860289795624386718) (lf 792721501991600160) (lf 860289795624386718) (lf 860289795624386718)) (node (lf 62129454243941) (lf 1153024868766679062) (lf 62129454243941) (lf 62129454243941)) (lf 3547567)) (node (node (lf 7046832169) (lf 139651667968076) (lf 7046832169) (lf 7046832169)) (node (lf 1663171) (lf 846777891659677752) (lf 1663171) (lf 1663171)) (node (lf 1135037413527748780) (lf 8560172043696106668064) (lf 1135037413527748780) (lf 1135037413527748780)) (lf 3473779))) (node (node (node (lf 10403045515) (lf 100066161770548) (lf 10403045515) (lf 10403045515)) (node (lf 8781505959233624260750) (lf 1144040757646000230) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 135804250415255) (lf 7305631306099873546252) (lf 135804250415255) (lf 135804250415255)) (node (lf 2056411) (lf 1153040263674527792) (lf 2056411) (lf 2056411))) (node (node (lf 117659959222406) (lf 119858310889516) (lf 117659959222406) (lf 117659959222406)) (node (lf 11511025036863824265240) (lf 1022435872199081998) (lf 11511025036863824265240) (lf 11511025036863824265240)) (node (lf 53332287299617) (lf 1153030365788028942) (lf 53332287299617) (lf 53332287299617)) (lf 3244315)) (node (node (lf 11476967587) (lf 102266795671606) (lf 11476967587) (lf 11476967587)) (node (lf 11953940561512800755716) (lf 1044959918857977888) (lf 11953940561512800755716) (lf 11953940561512800755716)) (node (lf 128108541542600) (lf 7674593216869081333786) (lf 128108541542600) (lf 128108541542600)) (lf 3342673)) (node (node (lf 3020251147) (lf 125359358771296) (lf 3020251147) (lf 3020251147)) (node (lf 130306155323533) (lf 1022431477239513148) (lf 130306155323533) (lf 130306155323533)) (node (lf 13577312605488510795824) (lf 7231916400593078714404) (lf 13577312605488510795824) (lf 13577312605488510795824)) (lf 3539325)))) (node (node (node (node (lf 1597575) (lf 981884783385329718) (lf 1597575) (lf 1597575)) (node (lf 90673421238057828838834188) (lf 139654889193596) (lf 90673421238057828838834188) (lf 90673421238057828838834188)) (node (lf 62127843418185) (lf 124807723860036) (lf 62127843418185) (lf 62127843418185)) (node (lf 2056419) (lf 1153040262869221412) (lf 2056419) (lf 2056419))) (node (node (lf 9961448974183116652550) (lf 15436333158) (lf 9961448974183116652550) (lf 9961448974183116652550)) (node (lf 12550856883) (lf 738667311346778124) (lf 12550856883) (lf 12550856883)) (node (lf 12691900407449987383320) (lf 7674674273965792755724) (lf 12691900407449987383320) (lf 12691900407449987383320)) (node (lf 9445881521099734106302) (lf 7674728343549600366652) (lf 9445881521099734106302) (lf 9445881521099734106302))) (node (node (lf 102815008776331) (lf 102266258800686) (lf 102815008776331) (lf 102815008776331)) (node (lf 9224218816401005428890) (lf 1022431474689376278) (lf 9224218816401005428890) (lf 9224218816401005428890)) (node (lf 107598678076773038304280644) (lf 6936714444521079078934) (lf 107598678076773038304280644) (lf 107598678076773038304280644)) (lf 3457325)) (node (node (lf 56628540203047) (lf 8486511180285328752694) (lf 56628540203047) (lf 56628540203047)) (node (lf 8486466154191170060422) (lf 140752723410980) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 1941707) (lf 7231862355198526914592) (lf 1941707) (lf 1941707)) (lf 3375461))) (node (node (node (lf 1630343) (lf 15033491552) (lf 1630343) (lf 1630343)) (node (lf 8707709976289488486564) (lf 8486511197877514797142) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 1761491) (lf 140752723837016) (lf 1761491) (lf 1761491)) (node (lf 2023543) (lf 1044926379995152422) (lf 2023543) (lf 2023543))) (node (node (lf 5435957263) (lf 119857371611226) (lf 5435957263) (lf 5435957263)) (node (lf 93696104730989123407855654) (lf 1022431474018287628) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 1126020317460381850) (lf 6124994650483552600078) (lf 1126020317460381850) (lf 1126020317460381850)) (node (lf 3416479) (lf 1153049061109858372) (lf 3416479) (lf 3416479))) (node (node (lf 88521357615247) (lf 12214255668) (lf 88521357615247) (lf 88521357615247)) (node (lf 69823216672815) (lf 882790196004290586) (lf 69823216672815) (lf 69823216672815)) (node (lf 108203214782563847118798886) (lf 7231952421693516349462) (lf 108203214782563847118798886) (lf 108203214782563847118798886)) (lf 3424567)) (node (node (lf 8486322021408760414342) (lf 8265105217603160948794) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 14027399365) (lf 846773493613166640) (lf 14027399365) (lf 14027399365)) (node (lf 7584194605) (lf 7231952427191074488352) (lf 7584194605) (lf 7584194605)) (lf 3391851))) (node (node (node (lf 1384593) (lf 1008926172358901850) (lf 1384593) (lf 1384593)) (node (lf 97318524510351) (lf 9298194960918998990938) (lf 97318524510351) (lf 97318524510351)) (node (lf 52232775721031) (lf 7674521151578461880332) (lf 52232775721031) (lf 52232775721031)) (node (lf 16577650871) (lf 855780692532379696) (lf 16577650871) (lf 16577650871))) (node (node (lf 7674638256168252850316) (lf 981879282806980652) (lf 7674638256168252850316) (lf 7674638256168252850316)) (node (lf 7010591510958326464662) (lf 747675610113163278) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 1576329145255452758) (lf 1153011674090078222) (lf 1576329145255452758) (lf 1576329145255452758)) (lf 3211535)) (node (node (lf 1297089471455625232) (lf 117655261069364) (lf 1297089471455625232) (lf 1297089471455625232)) (node (lf 1597507) (lf 846764697520144416) (lf 1597507) (lf 1597507)) (node (lf 62129454243881) (lf 8560226081394077073430) (lf 62129454243881) (lf 62129454243881)) (lf 3293509)) (node (node (lf 12416524455) (lf 126458199326806) (lf 12416524455) (lf 12416524455)) (node (lf 14698504331) (lf 1022431476971077688) (lf 14698504331) (lf 14698504331)) (node (lf 8523735143) (lf 7969930276531855818784) (lf 8523735143) (lf 8523735143)) (lf 3408249))) (node (node (node (lf 13624369291) (lf 837769596852715574) (lf 13624369291) (lf 13624369291)) (node (lf 62125695672361) (lf 137999715950628) (lf 62125695672361) (lf 62125695672361)) (node (lf 972895731106496662) (lf 1153009474932572172) (lf 972895731106496662) (lf 972895731106496662)) (node (lf 141304224719085) (lf 7231970454783723536440) (lf 141304224719085) (lf 141304224719085))) (node (node (lf 3825475609) (lf 11543642156) (lf 3825475609) (lf 3825475609)) (node (lf 12416630952) (lf 140752723230734) (lf 12416630952) (lf 12416630952)) (node (lf 141302345375905) (lf 1153049057485979662) (lf 141302345375905) (lf 141302345375905)) (lf 3244321)) (node (node (lf 12013887651) (lf 112162400469046) (lf 12013887651) (lf 12013887651)) (node (lf 13758963909) (lf 1022408385884373028) (lf 13758963909) (lf 13758963909)) (node (lf 128108541313192) (lf 1153018271965249562) (lf 128108541313192) (lf 128108541313192)) (lf 3211609)) (node (node (lf 12550774955) (lf 138553498501216) (lf 12550774955) (lf 12550774955)) (node (lf 1062962225558880396) (lf 1044938474623098940) (lf 1062962225558880396) (lf 1062962225558880396)) (node (lf 958563) (lf 1153018272636338212) (lf 958563) (lf 958563)) (lf 3441023))))) (node (node (node (node (node (lf 548869) (lf 1294471) (lf 548869) (lf 548869)) (node (lf 12550758563) (lf 138553766936676) (lf 12550758563) (lf 12550758563)) (node (lf 14027382927) (lf 1022431477373730878) (lf 14027382927) (lf 14027382927)) (node (lf 811059) (lf 7231970443788607258660) (lf 811059) (lf 811059))) (node (node (lf 81000834017446539126980612) (lf 1026920781202620470) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 97318524526737) (lf 138001863434308) (lf 97318524526737) (lf 97318524526737)) (node (lf 1777753) (lf 738667311011233804) (lf 1777753) (lf 1777753)) (node (lf 1153060609606910140) (lf 882806688343162936) (lf 1153060609606910140) (lf 1153060609606910140))) (node (node (lf 50031738707979) (lf 8265060173910305767468) (lf 50031738707979) (lf 50031738707979)) (node (lf 94905178124558541550665770) (lf 747680008159674390) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (node (lf 1153045214162190496) (lf 6051252714582900473878) (lf 1153045214162190496) (lf 1153045214162190496)) (lf 3227941)) (node (node (lf 88255274378863047984037892) (lf 126456051843126) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 1630279) (lf 1022420480512458788) (lf 1630279) (lf 1630279)) (node (lf 892971) (lf 7674692296060883664922) (lf 892971) (lf 892971)) (lf 3359067))) (node (node (node (lf 106501) (lf 12483354682) (lf 106501) (lf 106501)) (node (lf 103915460059277) (lf 8412724216084984234060) (lf 103915460059277) (lf 103915460059277)) (node (lf 12396716473473078722576) (lf 1022435875957178438) (lf 12396716473473078722576) (lf 12396716473473078722576)) (node (lf 1728691) (lf 8560118003799113007142) (lf 1728691) (lf 1728691))) (node (node (lf 96217938927759) (lf 981896879556739148) (lf 96217938927759) (lf 96217938927759)) (node (lf 31339638579237) (lf 1022413881831981068) (lf 31339638579237) (lf 31339638579237)) (node (lf 1794139) (lf 846753702068322316) (lf 1794139) (lf 1794139)) (node (lf 141304291885280) (lf 936852082894962748) (lf 141304291885280) (lf 141304291885280))) (node (node (lf 10805797005) (lf 123156980039726) (lf 10805797005) (lf 10805797005)) (node (lf 68723570860077) (lf 1044959918186889238) (lf 68723570860077) (lf 68723570860077)) (node (lf 134705812644005) (lf 6936723451720333836310) (lf 134705812644005) (lf 134705812644005)) (lf 3522863)) (node (node (lf 96218610196643) (lf 112162668904506) (lf 96218610196643) (lf 96218610196643)) (node (lf 7047028807) (lf 855775195309785126) (lf 7047028807) (lf 7047028807)) (node (lf 1958059) (lf 7674593220167616217120) (lf 1958059) (lf 1958059)) (lf 3408231))) (node (node (node (lf 598021) (lf 1106040) (lf 598021) (lf 598021)) (node (lf 1433647) (lf 1026938370838528086) (lf 1433647) (lf 1433647)) (node (lf 14698569923) (lf 5903597691702104670220) (lf 14698569923) (lf 14698569923)) (node (lf 8523800679) (lf 7305739412282139934768) (lf 8523800679) (lf 8523800679))) (node (node (lf 5436088337) (lf 1135030262003892320) (lf 5436088337) (lf 5436088337)) (node (lf 101717107957911) (lf 1044912086344032268) (lf 101717107957911) (lf 101717107957911)) (node (lf 8389402701) (lf 8559964868217642598414) (lf 8389402701) (lf 8389402701)) (node (lf 3227913) (lf 972891875030270032) (lf 3227913) (lf 3227913))) (node (node (lf 87421577519247) (lf 14630469684) (lf 87421577519247) (lf 87421577519247)) (node (lf 105015911243935) (lf 1044919782925426714) (lf 105015911243935) (lf 105015911243935)) (node (lf 131407143297191) (lf 1153022669743390742) (lf 131407143297191) (lf 131407143297191)) (lf 3359035)) (node (node (lf 3288670247) (lf 119860458373196) (lf 3288670247) (lf 3288670247)) (node (lf 15638143177) (lf 1022431476434206768) (lf 15638143177) (lf 15638143177)) (node (lf 7315497005) (lf 7231970441589584003104) (lf 7315497005) (lf 7315497005)) (lf 3408241))) (node (node (node (lf 1006739467) (lf 1035953267681312868) (lf 1006739467) (lf 1006739467)) (node (lf 131403519221903) (lf 9298185957018279116896) (lf 131403519221903) (lf 131403519221903)) (node (lf 52232641372183) (lf 8559982881516640485388) (lf 52232641372183) (lf 52232641372183)) (node (lf 113643491687329514818043960) (lf 1153029268558086192) (lf 113643491687329514818043960) (lf 113643491687329514818043960))) (node (node (lf 10256777027746147745798) (lf 8043600165833586163756) (lf 10256777027746147745798) (lf 10256777027746147745798)) (node (lf 9076653868811560468630) (lf 1022418280012775438) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 6510338081) (lf 7969786151448175050766) (lf 6510338081) (lf 6510338081)) (lf 3162391)) (node (node (lf 10805829777) (lf 1035953265466703924) (lf 10805829777) (lf 10805829777)) (node (lf 8338874188302428700867) (lf 1022425977802244128) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 66527500738601) (lf 6936696432321592819738) (lf 66527500738601) (lf 66527500738601)) (lf 3260743)) (node (node (lf 12416589993) (lf 123159932829786) (lf 12416589993) (lf 12416589993)) (node (lf 5436448781) (lf 1044959920468590648) (lf 5436448781) (lf 5436448781)) (node (lf 16040911023) (lf 1153040262600785952) (lf 16040911023) (lf 16040911023)) (lf 3187075)))) (node (node (node (node (lf 286731) (lf 11677319175) (lf 286731) (lf 286731)) (node (lf 33538393350181) (lf 138553901154406) (lf 33538393350181) (lf 33538393350181)) (node (lf 130855844004038) (lf 140752723623998) (lf 130855844004038) (lf 130855844004038)) (node (lf 2007267) (lf 7231979450987862016036) (lf 2007267) (lf 2007267))) (node (node (lf 13758472331) (lf 981886983952089146) (lf 13758472331) (lf 13758472331)) (node (lf 97318457376912) (lf 1022395190134030348) (lf 97318457376912) (lf 97318457376912)) (node (lf 66526426882073) (lf 7231916387398939181068) (lf 66526426882073) (lf 66526426882073)) (node (lf 14093884496544902529086) (lf 936849883871707192) (lf 14093884496544902529086) (lf 14093884496544902529086))) (node (node (lf 1270064576834265098) (lf 8486484153190006341676) (lf 1270064576834265098) (lf 1270064576834265098)) (node (lf 105016045559987) (lf 846759199962005526) (lf 105016045559987) (lf 105016045559987)) (node (lf 811043) (lf 6936696430122569564182) (lf 811043) (lf 811043)) (lf 3211559)) (node (node (lf 125905692598437) (lf 139650191573046) (lf 125905692598437) (lf 125905692598437)) (node (lf 98531217821732469624815622) (lf 891802892817186852) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 811083) (lf 7674737332057157451802) (lf 811083) (lf 811083)) (lf 3244381))) (node (node (node (lf 122887) (lf 14362001415) (lf 122887) (lf 122887)) (node (lf 130304812916909) (lf 9298185946023162839116) (lf 130304812916909) (lf 130304812916909)) (node (lf 14027432081) (lf 124808529166416) (lf 14027432081) (lf 14027432081)) (node (lf 8121131061) (lf 8560136018197622521894) (lf 8121131061) (lf 8121131061))) (node (node (lf 11745222795) (lf 1135019266887614540) (lf 11745222795) (lf 11745222795)) (node (lf 11363716797751741530148) (lf 1022420478901846028) (lf 11363716797751741530148) (lf 11363716797751741530148)) (node (lf 6107521051) (lf 1153029266142167052) (lf 6107521051) (lf 6107521051)) (node (lf 17249059040) (lf 1153049060572987452) (lf 17249059040) (lf 17249059040))) (node (node (lf 12684845197) (lf 11677925422) (lf 12684845197) (lf 12684845197)) (node (lf 16980091067) (lf 1022407285701640218) (lf 16980091067) (lf 16980091067)) (node (lf 9003074085041039229092) (lf 6789194535126662774806) (lf 9003074085041039229092) (lf 9003074085041039229092)) (lf 3260721)) (node (node (lf 127005338443943) (lf 125356808634426) (lf 127005338443943) (lf 127005338443943)) (node (lf 5973352521) (lf 1022431475763118118) (lf 5973352521) (lf 5973352521)) (node (lf 2056363) (lf 7231916398394055458848) (lf 2056363) (lf 2056363)) (lf 3178857))) (node (node (node (lf 335897) (lf 17046683653) (lf 335897) (lf 335897)) (node (lf 34637770711055) (lf 117655798153302) (lf 34637770711055) (lf 34637770711055)) (node (lf 16443449541) (lf 5903633720499123699724) (lf 16443449541) (lf 16443449541)) (node (lf 7986798647) (lf 8560118009296671146032) (lf 7986798647) (lf 7986798647))) (node (node (lf 11879456911) (lf 126454441377894) (lf 11879456911) (lf 11879456911)) (node (lf 135802102669463) (lf 1022399588314824718) (lf 135802102669463) (lf 135802102669463)) (node (lf 53332690034775) (lf 6493974567954688507918) (lf 53332690034775) (lf 53332690034775)) (node (lf 3178765) (lf 1153049062452035672) (lf 3178765) (lf 3178765))) (node (node (lf 720663361889681550) (lf 917556) (lf 720663361889681550) (lf 720663361889681550)) (node (lf 140200551833775) (lf 1022407286104293408) (lf 140200551833775) (lf 140200551833775)) (node (lf 9076843046387410583718) (lf 7969840199041750106134) (lf 9076843046387410583718) (lf 9076843046387410583718)) (lf 3522875)) (node (node (lf 3825541157) (lf 13691125836) (lf 3825541157) (lf 3825541157)) (node (lf 13758980291) (lf 1044959919931719728) (lf 13758980291) (lf 13758980291)) (node (lf 16980484301) (lf 1153024869437767712) (lf 16980484301) (lf 16980484301)) (lf 3359091))) (node (node (node (lf 10403029131) (lf 981879287370694700) (lf 10403029131) (lf 10403029131)) (node (lf 8781442908838841073806) (lf 9298194966416557129828) (lf 8781442908838841073806) (lf 8781442908838841073806)) (node (lf 119311441748119) (lf 6493974566855176880140) (lf 119311441748119) (lf 119311441748119)) (node (lf 1007675) (lf 8560226095687728234544) (lf 1007675) (lf 1007675))) (node (node (lf 118209782210711) (lf 8043618180232095678508) (lf 118209782210711) (lf 118209782210711)) (node (lf 66524279136281) (lf 1022425976594284558) (lf 66524279136281) (lf 66524279136281)) (node (lf 6510288977) (lf 1153022669206519822) (lf 6510288977) (lf 6510288977)) (lf 3326231)) (node (node (lf 1335331) (lf 126451354222644) (lf 1335331) (lf 1335331)) (node (lf 97926681079912863791333380) (lf 87967574769696) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 108807751456828358694338600) (lf 7231862351899992031258) (lf 108807751456828358694338600) (lf 108807751456828358694338600)) (lf 3244369)) (node (node (lf 1400875) (lf 14630715482) (lf 1400875) (lf 1400875)) (node (lf 114912724082829) (lf 1022424880169648188) (lf 114912724082829) (lf 114912724082829)) (node (lf 62129454063665) (lf 7231871364596804927524) (lf 62129454063665) (lf 62129454063665)) (lf 3416479)))) (node (node (node (node (lf 77978150488493595035746308) (lf 1105972) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 90673421238059478307651620) (lf 17046683760) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (node (lf 130855843971214) (lf 972885278296047684) (lf 130855843971214) (lf 130855843971214)) (node (lf 2023651) (lf 936838888755429412) (lf 2023651) (lf 2023651))) (node (node (lf 918828891648401546) (lf 14631026778) (lf 918828891648401546) (lf 918828891648401546)) (node (lf 3959857203) (lf 1022401787203895308) (lf 3959857203) (lf 3959857203)) (node (lf 12691792317210438467608) (lf 8560081960708442816524) (lf 12691792317210438467608) (lf 12691792317210438467608)) (node (lf 141304358953151) (lf 1153049060304551992) (lf 141304358953151) (lf 141304358953151))) (node (node (lf 12550627467) (lf 11677368366) (lf 12550627467) (lf 12550627467)) (node (lf 9224227824150620029098) (lf 1022424877619511318) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 1859747) (lf 720658410059857942) (lf 1859747) (lf 1859747)) (lf 3326247)) (node (node (lf 125355869642914) (lf 963870383869182006) (lf 125355869642914) (lf 125355869642914)) (node (lf 15503777987) (lf 124805576376356) (lf 15503777987) (lf 15503777987)) (node (lf 1958125) (lf 1153049058291286042) (lf 1958125) (lf 1958125)) (lf 3277151))) (node (node (node (lf 1171591) (lf 14630838362) (lf 1171591) (lf 1171591)) (node (lf 130303739076749) (lf 1135019264605880396) (lf 130303739076749) (lf 130303739076749)) (node (lf 1728595) (lf 124809066037336) (lf 1728595) (lf 1728595)) (node (lf 16980549861) (lf 8560181054193896308774) (lf 16980549861) (lf 16980549861))) (node (node (lf 1140973581) (lf 1008926173902405722) (lf 1140973581) (lf 1140973581)) (node (lf 34638441930775) (lf 1022424876948422668) (lf 34638441930775) (lf 34638441930775)) (node (lf 137453652033738) (lf 140746884366348) (lf 137453652033738) (lf 137453652033738)) (node (lf 3227907) (lf 8560226106682844512324) (lf 3227907) (lf 3227907))) (node (node (lf 1548429) (lf 8265123225404600696878) (lf 1548429) (lf 1548429)) (node (lf 34638576148527) (lf 1022418280818081818) (lf 34638576148527) (lf 34638576148527)) (node (lf 1892455) (lf 8560081966206000955414) (lf 1892455) (lf 1892455)) (lf 3424565)) (node (node (lf 127005875364007) (lf 138550948364346) (lf 127005875364007) (lf 127005875364007)) (node (lf 14027399367) (lf 1044959919260631078) (lf 14027399367) (lf 14027399367)) (node (lf 7584194661) (lf 8560081971703559094304) (lf 7584194661) (lf 7584194661)) (lf 3309929))) (node (node (node (lf 1187975) (lf 1008918475777507404) (lf 1187975) (lf 1187975)) (node (lf 91277957943850287122137102) (lf 9298167939321234718810) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (node (lf 134154915823812) (lf 6789077436038792790028) (lf 134154915823812) (lf 134154915823812)) (node (lf 17114783927) (lf 846773493277622320) (lf 17114783927) (lf 17114783927))) (node (node (lf 11879587985) (lf 783720901215895596) (lf 11879587985) (lf 11879587985)) (node (lf 105015642742935) (lf 1022405085873045518) (lf 105015642742935) (lf 105015642742935)) (node (lf 1576312652513886294) (lf 8560009904213916385294) (lf 1576312652513886294) (lf 1576312652513886294)) (lf 3293453)) (node (node (lf 855771350710796430) (lf 981896874993221684) (lf 855771350710796430) (lf 855771350710796430)) (node (lf 1144019321196298414) (lf 1022413883174158368) (lf 1144019321196298414) (lf 1144019321196298414)) (node (lf 66527500755045) (lf 7674701301061115166742) (lf 66527500755045) (lf 66527500755045)) (lf 3178821)) (node (node (lf 7046897705) (lf 119861129461846) (lf 7046897705) (lf 7046897705)) (node (lf 1794251) (lf 882806688678707256) (lf 1794251) (lf 1794251)) (node (lf 7584211047) (lf 1153029267484344352) (lf 7584211047) (lf 7584211047)) (lf 3539315))) (node (node (node (lf 11476787339) (lf 1294388) (lf 11476787339) (lf 11476787339)) (node (lf 1450033) (lf 137998105337868) (lf 1450033) (lf 1450033)) (node (lf 118211661586583) (lf 7674566187574735667212) (lf 118211661586583) (lf 118211661586583)) (node (lf 2056379) (lf 1044931877553291312) (lf 2056379) (lf 2056379))) (node (node (lf 2214797335) (lf 123156845821996) (lf 2214797335) (lf 2214797335)) (node (lf 11511308765289750265880) (lf 124804099981326) (lf 11511308765289750265880) (lf 11511308765289750265880)) (node (lf 141302345441489) (lf 8560226076996030562318) (lf 141302345441489) (lf 141302345441489)) (lf 3277083)) (node (node (lf 12013838499) (lf 8043618185729653817398) (lf 12013838499) (lf 12013838499)) (node (lf 13758931139) (lf 140748226584608) (lf 13758931139) (lf 13758931139)) (node (lf 128108541542568) (lf 6789194537325686030362) (lf 128108541542568) (lf 128108541542568)) (lf 3359063)) (node (node (lf 3959808043) (lf 126458870415456) (lf 3959808043) (lf 3959808043)) (node (lf 1062963875027697860) (lf 972880880249536572) (lf 1062963875027697860) (lf 1062963875027697860)) (node (lf 13577312605488242360368) (lf 7674638258362913259556) (lf 13577312605488242360368) (lf 13577312605488242360368)) (lf 3359103)))) (node (node (node (node (lf 1335435) (lf 1035927978913873974) (lf 1335435) (lf 1335435)) (node (lf 103915728511147) (lf 8486466156383682871372) (lf 103915728511147) (lf 103915728511147)) (node (lf 62128917192781) (lf 1044942872669610052) (lf 62128917192781) (lf 62128917192781)) (node (lf 2056403) (lf 6789194543922755797030) (lf 2056403) (lf 2056403))) (node (node (lf 1215997189231337478) (lf 1294448) (lf 1215997189231337478) (lf 1215997189231337478)) (node (lf 12282388643) (lf 1022407284762116108) (lf 12282388643) (lf 12282388643)) (node (lf 15101272279) (lf 828739303558807564) (lf 15101272279) (lf 15101272279)) (node (lf 1153061709118619838) (lf 8560172059089269456956) (lf 1153061709118619838) (lf 1153061709118619838))) (node (node (lf 120407194820747) (lf 8264979110216524578862) (lf 120407194820747) (lf 120407194820747)) (node (lf 9224227823600260169882) (lf 972859989528608790) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 107598678076773038304280612) (lf 7231862349700968775702) (lf 107598678076773038304280612) (lf 107598678076773038304280612)) (lf 3522861)) (node (node (lf 88858040197222780681601030) (lf 9371954895824997842998) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 1646665) (lf 792724800526483494) (lf 1646665) (lf 1646665)) (node (lf 1941675) (lf 7674584212968361459744) (lf 1941675) (lf 1941675)) (lf 3391845))) (node (node (node (lf 204807) (lf 15301640199) (lf 204807) (lf 204807)) (node (lf 8707655931444491223180) (lf 1008923971792142422) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 1794259) (lf 127558583386206) (lf 1794259) (lf 1794259)) (node (lf 8523817079) (lf 140748629196838) (lf 8523817079) (lf 8523817079))) (node (node (lf 2214731789) (lf 1135026963469008986) (lf 2214731789) (lf 2214731789)) (node (lf 93696104730989123407855638) (lf 972854491970469900) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 1126020317460381850) (lf 6493929531958414721038) (lf 1126020317460381850) (lf 1126020317460381850)) (node (lf 3547567) (lf 936857580453101638) (lf 3547567) (lf 3547567))) (node (node (lf 105014166282395) (lf 12482723892) (lf 105014166282395) (lf 105014166282395)) (node (lf 1432179320012849198) (lf 1022424877887946778) (lf 1432179320012849198) (lf 1432179320012849198)) (node (lf 108203214782563297027211302) (lf 7305739397988488773654) (lf 108203214782563297027211302) (lf 108203214782563297027211302)) (lf 3522871)) (node (node (lf 8486322024707362447494) (lf 8265123232001670463546) (lf 8486322024707362447494) (lf 8486322024707362447494)) (node (lf 14564270277) (lf 1022420481317765168) (lf 14564270277) (lf 14564270277)) (node (lf 8389501029) (lf 7305739403486046912544) (lf 8389501029) (lf 8389501029)) (lf 3441003))) (node (node (node (lf 1646737) (lf 1035947770123173978) (lf 1646737) (lf 1646737)) (node (lf 105015240155303) (lf 1135026961187274842) (lf 105015240155303) (lf 105015240155303)) (node (lf 52232775720983) (lf 8559964867118130970636) (lf 52232775720983) (lf 52232775720983)) (node (lf 66527500640313) (lf 1153025970023153712) (lf 66527500640313) (lf 66527500640313))) (node (node (lf 1812127763) (lf 1144008871808237612) (lf 1812127763) (lf 1812127763)) (node (lf 9076653869361651925158) (lf 1022408384407977998) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 1576329145188302934) (lf 7305658328797149446158) (lf 1576329145188302934) (lf 1576329145188302934)) (lf 3244303)) (node (node (lf 158336117121048) (lf 1008926169741606964) (lf 158336117121048) (lf 158336117121048)) (node (lf 4765294659) (lf 1022420480244023328) (lf 4765294659) (lf 4765294659)) (node (lf 66527500754985) (lf 8560262110191096102934) (lf 66527500754985) (lf 66527500754985)) (lf 3342661)) (node (node (lf 15637749927) (lf 14362214486) (lf 15637749927) (lf 15637749927)) (node (lf 1679437) (lf 972878681226281016) (lf 1679437) (lf 1679437)) (node (lf 7449927727) (lf 936836689732173856) (lf 7449927727) (lf 7449927727)) (lf 3424633))) (node (node (node (lf 7453250302387237781643) (lf 12215107638) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 62125695672337) (lf 137999850168358) (lf 62125695672337) (lf 62125695672337)) (node (lf 1108004270019068054) (lf 6493992581253686394892) (lf 1108004270019068054) (lf 1108004270019068054)) (node (lf 141304224653501) (lf 7674692312553558081592) (lf 141304224653501) (lf 141304224653501))) (node (node (lf 5972959257) (lf 11543707692) (lf 5972959257) (lf 5972959257)) (node (lf 12416630952) (lf 693636812631130134) (lf 12416630952) (lf 12416630952)) (node (lf 140752589619408) (lf 5903651740395191353366) (lf 140752589619408) (lf 140752589619408)) (lf 3277089)) (node (node (lf 8338730055520019054755) (lf 117659958689846) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 125907840344261) (lf 792723701014855716) (lf 125907840344261) (lf 125907840344261)) (node (lf 128108407095464) (lf 7231952423892539605018) (lf 128108407095464) (lf 128108407095464)) (lf 3227993)) (node (node (lf 11611234443) (lf 139653010145376) (lf 11611234443) (lf 11611234443)) (node (lf 1062963875027648652) (lf 1044959920737026108) (lf 1062963875027648652) (lf 1062963875027648652)) (node (lf 958515) (lf 7231952429390097743908) (lf 958515) (lf 958515)) (lf 3473791))))) (node (node (node (node (node (lf 90119) (lf 11543085063) (lf 90119) (lf 90119)) (node (lf 12550758539) (lf 139653278580836) (lf 12550758539) (lf 12550758539)) (node (lf 16040730767) (lf 972881979761164350) (lf 16040730767) (lf 16040730767)) (node (lf 111830139851395718072385586) (lf 7674692301558441803812) (lf 111830139851395718072385586) (lf 111830139851395718072385586))) (node (node (lf 9887797121270128132100) (lf 1035927980457377846) (lf 9887797121270128132100) (lf 9887797121270128132100)) (node (lf 797232803100295312) (lf 138003205611608) (lf 797232803100295312) (lf 797232803100295312)) (node (lf 53332287348809) (lf 1153011673955860492) (lf 53332287348809) (lf 53332287348809)) (node (lf 1139548161054703804) (lf 8560172056890246201400) (lf 1139548161054703804) (lf 1139548161054703804))) (node (node (lf 1270046982567772170) (lf 918828889500385324) (lf 1270046982567772170) (lf 1270046982567772170)) (node (lf 94905178124558541550600218) (lf 792716004433461270) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 827491) (lf 6125039690877872898070) (lf 827491) (lf 827491)) (lf 3309861)) (node (node (lf 88255274414891845003001860) (lf 12214730806) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 56630687883331) (lf 855774095798157348) (lf 56630687883331) (lf 56630687883331)) (node (lf 909411) (lf 1153024869035114522) (lf 909411) (lf 909411)) (lf 3391835))) (node (node (node (lf 303109) (lf 13690830855) (lf 303109) (lf 303109)) (node (lf 103915728511141) (lf 8486511192379956658252) (lf 103915728511141) (lf 103915728511141)) (node (lf 101553901350691461164236816) (lf 124807858077766) (lf 101553901350691461164236816) (lf 101553901350691461164236816)) (node (lf 9224480056518695862450) (lf 1153022670817132582) (lf 9224480056518695862450) (lf 9224480056518695862450))) (node (node (lf 10671497359) (lf 1008918477321011276) (lf 10671497359) (lf 10671497359)) (node (lf 33538930286629) (lf 792710508485935116) (lf 33538930286629) (lf 33538930286629)) (node (lf 6376087627) (lf 1153024868095590412) (lf 6376087627) (lf 6376087627)) (node (lf 17249059068) (lf 1153035866433257532) (lf 17249059068) (lf 17249059068))) (node (node (lf 12684894363) (lf 125356003328046) (lf 12684894363) (lf 12684894363)) (node (lf 68723570810925) (lf 720660609418657818) (lf 68723570810925) (lf 68723570810925)) (node (lf 128108474179749) (lf 7231871356900223533078) (lf 128108474179749) (lf 128108474179749)) (lf 3178801)) (node (node (lf 100616656707747) (lf 117660227125306) (lf 100616656707747) (lf 100616656707747)) (node (lf 5436416069) (lf 882796793074057254) (lf 5436416069) (lf 5436416069)) (node (lf 1859787) (lf 8560036935707285307424) (lf 1859787) (lf 1859787)) (lf 3424615))) (node (node (node (lf 204817) (lf 16912449541) (lf 204817) (lf 204817)) (node (lf 34637904994343) (lf 9298185951520720978006) (lf 34637904994343) (lf 34637904994343)) (node (lf 14564352197) (lf 6493893502061884063756) (lf 14564352197) (lf 14564352197)) (node (lf 8523800663) (lf 7674674293757002055728) (lf 8523800663) (lf 8523800663))) (node (node (lf 5436219409) (lf 1144037461258649696) (lf 5436219409) (lf 5436219409)) (node (lf 105015777091735) (lf 1044959917515800588) (lf 105015777091735) (lf 105015777091735)) (node (lf 191321466421324) (lf 1153003977508569102) (lf 191321466421324) (lf 191321466421324)) (node (lf 3260681) (lf 1044949469739335760) (lf 3260681) (lf 3260681))) (node (node (lf 105014032031895) (lf 15033172020) (lf 105014032031895) (lf 105014032031895)) (node (lf 140200551866543) (lf 1044959918455324698) (lf 140200551866543) (lf 140200551866543)) (node (lf 9076870068535266394310) (lf 7231970436092025864214) (lf 9076870068535266394310) (lf 9076870068535266394310)) (lf 3391803)) (node (node (lf 3825541159) (lf 123158993305676) (lf 3825541159) (lf 3825541159)) (node (lf 1663051) (lf 972874283179769904) (lf 1663051) (lf 1663051)) (node (lf 16980484325) (lf 7674692299359418548256) (lf 16980484325) (lf 16980484325)) (lf 3441009))) (node (node (node (lf 1812045835) (lf 1135033558995271782) (lf 1812045835) (lf 1812045835)) (node (lf 105015105872015) (lf 1035951067114553440) (lf 105015105872015) (lf 105015105872015)) (node (lf 65427317907479) (lf 1153006176397639692) (lf 65427317907479) (lf 65427317907479)) (node (lf 1024123) (lf 1153030368069730352) (lf 1024123) (lf 1024123))) (node (node (lf 84023517546404981246148614) (lf 8264961094718503436332) (lf 84023517546404981246148614) (lf 84023517546404981246148614)) (node (lf 1515577) (lf 846754801915494414) (lf 1515577) (lf 1515577)) (node (lf 53332690018385) (lf 792711606051405838) (lf 53332690018385) (lf 53332690018385)) (lf 3211543)) (node (node (lf 15100813471) (lf 125351842578484) (lf 15100813471) (lf 15100813471)) (node (lf 1613893) (lf 1022431475360464928) (lf 1613893) (lf 1613893)) (node (lf 66528037642313) (lf 7231844337501482516506) (lf 66528037642313) (lf 66528037642313)) (lf 3293511)) (node (node (lf 15637815465) (lf 125358956118106) (lf 15637815465) (lf 15637815465)) (node (lf 7315497029) (lf 140752723574840) (lf 7315497029) (lf 7315497029)) (node (lf 2089199) (lf 1044923081460269088) (lf 2089199) (lf 2089199)) (lf 3219847)))) (node (node (node (node (lf 548875) (lf 11678048302) (lf 548875) (lf 548875)) (node (lf 26941055082509) (lf 139653412798566) (lf 26941055082509) (lf 26941055082509)) (node (lf 114362766901390) (lf 891820485003231300) (lf 114362766901390) (lf 114362766901390)) (node (lf 2007251) (lf 7674728330355460833316) (lf 2007251) (lf 2007251))) (node (node (lf 112711552835723) (lf 1008908581716361274) (lf 112711552835723) (lf 112711552835723)) (node (lf 97318323159184) (lf 675616916563476492) (lf 97318323159184) (lf 97318323159184)) (node (lf 66526963769417) (lf 7674638245168773726220) (lf 66526963769417) (lf 66526963769417)) (node (lf 14093884496544902398014) (lf 8560226100085774745656) (lf 14093884496544902398014) (lf 14093884496544902398014))) (node (node (lf 10671579275) (lf 9298140892434703007788) (lf 10671579275) (lf 10671579275)) (node (lf 105016045559963) (lf 1022420479572934678) (lf 105016045559963) (lf 105016045559963)) (node (lf 1876195) (lf 7231844335302459260950) (lf 1876195) (lf 1876195)) (lf 3227943)) (node (node (lf 94569275629730) (lf 8043699250522946633782) (lf 94569275629730) (lf 94569275629730)) (node (lf 12027736550504451858438) (lf 1022431475628900388) (lf 12027736550504451858438) (lf 12027736550504451858438)) (node (lf 811051) (lf 936833391197290522) (lf 811051) (lf 811051)) (lf 3277149))) (node (node (node (lf 188423) (lf 14362402902) (lf 188423) (lf 188423)) (node (lf 130304007577741) (lf 1035940071998275660) (lf 130304007577741) (lf 130304007577741)) (node (lf 15101206729) (lf 1044959922079203408) (lf 15101206729) (lf 15101206729)) (node (lf 8389566565) (lf 1153024869840420902) (lf 8389566565) (lf 8389566565))) (node (node (lf 11745353871) (lf 981902377114878038) (lf 11745353871) (lf 11745353871)) (node (lf 11363716799950764785700) (lf 855760901658624012) (lf 11363716799950764785700) (lf 11363716799950764785700)) (node (lf 52232909905947) (lf 8560226075896518934540) (lf 52232909905947) (lf 52232909905947)) (node (lf 17249042656) (lf 1153049060707205182) (lf 17249042656) (lf 17249042656))) (node (node (lf 1319053) (lf 138550143057966) (lf 1319053) (lf 1319053)) (node (lf 16980091053) (lf 747682207182929946) (lf 16980091053) (lf 16980091053)) (node (lf 8707908163813707907236) (lf 6936768487716607623190) (lf 8707908163813707907236) (lf 8707908163813707907236)) (lf 3309873)) (node (node (lf 100617059360931) (lf 126456320278586) (lf 100617059360931) (lf 100617059360931)) (node (lf 7047094345) (lf 972868785621631014) (lf 7047094345) (lf 7047094345)) (node (lf 1663147) (lf 7674638256163890004000) (lf 1663147) (lf 1663147)) (lf 3211625))) (node (node (node (lf 598041) (lf 17046683655) (lf 598041) (lf 598041)) (node (lf 91276186993368266130636814) (lf 1135024762164019286) (lf 91276186993368266130636814) (lf 91276186993368266130636814)) (node (lf 1777861) (lf 6051207673089068548108) (lf 1777861) (lf 1777861)) (node (lf 7986667575) (lf 1153022671488221232) (lf 7986667575) (lf 7986667575))) (node (node (lf 14026940559) (lf 139648580960376) (lf 14026940559) (lf 14026940559)) (node (lf 105015642841255) (lf 693632414584619022) (lf 105015642841255) (lf 105015642841255)) (node (lf 69825498701915) (lf 6789122473134578204686) (lf 69825498701915) (lf 69825498701915)) (node (lf 3195149) (lf 140753058463838) (lf 3195149) (lf 3195149))) (node (node (lf 855771900802187414) (lf 983092) (lf 855771900802187414) (lf 855771900802187414)) (node (lf 140200551833759) (lf 747685505717813280) (lf 140200551833759) (lf 140200551833759)) (node (lf 9076870067985174806694) (lf 846759199626461206) (lf 9076870067985174806694) (lf 9076870067985174806694)) (lf 3309887)) (node (node (lf 7046766629) (lf 13691191372) (lf 7046766629) (lf 7046766629)) (node (lf 14698520779) (lf 140752723509296) (lf 14698520779) (lf 14698520779)) (node (lf 16980484269) (lf 7674728328156437577760) (lf 16980484269) (lf 16980484269)) (lf 3391859))) (node (node (node (lf 11476770955) (lf 1008900885134966828) (lf 11476770955) (lf 11476770955)) (node (lf 8781505959783715651726) (lf 1135032458745413732) (lf 8781505959783715651726) (lf 8781505959783715651726)) (node (lf 135804250415303) (lf 6789122472035066576908) (lf 135804250415303) (lf 135804250415303)) (node (lf 2072827) (lf 1153035865627951152) (lf 2072827) (lf 2072827))) (node (node (lf 100066162565254) (lf 112161729380396) (lf 100066162565254) (lf 100066162565254)) (node (lf 66524279119913) (lf 1022431474152505358) (lf 66524279119913) (lf 66524279119913)) (node (lf 6510288929) (lf 1153024868229808142) (lf 6510288929) (lf 6510288929)) (lf 3162395)) (node (node (lf 2617548835) (lf 126451891093556) (lf 2617548835) (lf 2617548835)) (node (lf 11953940559313576148996) (lf 124805307940896) (lf 11953940559313576148996) (lf 11953940559313576148996)) (node (lf 128108608659657) (lf 7674584209669826576410) (lf 128108608659657) (lf 128108608659657)) (lf 3260753)) (node (node (lf 3154485291) (lf 138553095848026) (lf 3154485291) (lf 3154485291)) (node (lf 130306155323589) (lf 891816086956720188) (lf 130306155323589) (lf 130306155323589)) (node (lf 13577312605488510992464) (lf 1153012775078117412) (lf 13577312605488510992464) (lf 13577312605488510992464)) (lf 3441021)))) (node (node (node (node (lf 1138823) (lf 12214919222) (lf 1138823) (lf 1138823)) (node (lf 90673421184014633310388236) (lf 16912449656) (lf 90673421184014633310388236) (lf 90673421184014633310388236)) (node (lf 130855441318030) (lf 1022435875822960708) (lf 130855441318030) (lf 130855441318030)) (node (lf 2023635) (lf 8560226089090658467876) (lf 2023635) (lf 2023635))) (node (node (lf 1171471) (lf 15033679968) (lf 1171471) (lf 1171471)) (node (lf 3557187619) (lf 720652912837263372) (lf 3557187619) (lf 3557187619)) (node (lf 12691900407449987498008) (lf 1153018271025725452) (lf 12691900407449987498008) (lf 12691900407449987498008)) (node (lf 141304358887615) (lf 7674701321951836094524) (lf 141304358887615) (lf 141304358887615))) (node (node (lf 14698111115) (lf 100067235512366) (lf 14698111115) (lf 14698111115)) (node (lf 9224227824150620029082) (lf 891795196235792406) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 1876069) (lf 8560009908611962896406) (lf 1876069) (lf 1876069)) (lf 3375405)) (node (node (lf 125355869667493) (lf 8265123229802647207990) (lf 125355869667493) (lf 125355869667493)) (node (lf 127008023044291) (lf 1044925280483565604) (lf 127008023044291) (lf 127008023044291)) (node (lf 1941731) (lf 6493992592248802672672) (lf 1941731) (lf 1941731)) (lf 3318163))) (node (node (node (lf 1237127) (lf 15033171973) (lf 1237127) (lf 1237127)) (node (lf 130304812884109) (lf 981902374564741206) (lf 130304812884109) (lf 130304812884109)) (node (lf 6107619411) (lf 1044953867785887832) (lf 6107619411) (lf 6107619411)) (node (lf 2072821) (lf 936839988267057190) (lf 2072821) (lf 2072821))) (node (node (lf 2214731791) (lf 1026940572411920474) (lf 2214731791) (lf 2214731791)) (node (lf 31339772698647) (lf 891789698677653516) (lf 31339772698647) (lf 31339772698647)) (node (lf 137453652033690) (lf 1153049057351761932) (lf 137453652033690) (lf 137453652033690)) (node (lf 3260675) (lf 1153035866970128452) (lf 3260675) (lf 3260675))) (node (node (lf 103364831690892) (lf 9371954891426951331886) (lf 103364831690892) (lf 103364831690892)) (node (lf 69823216705591) (lf 846761398985261082) (lf 69823216705591) (lf 69823216705591)) (node (lf 57731273252903) (lf 1153018271696814102) (lf 57731273252903) (lf 57731273252903)) (lf 3473717)) (node (node (lf 6715398561535624495238) (lf 139650460008506) (lf 6715398561535624495238) (lf 6715398561535624495238)) (node (lf 14564270279) (lf 140752723427366) (lf 14564270279) (lf 14564270279)) (node (lf 8389533805) (lf 1153018272367902752) (lf 8389533805) (lf 8389533805)) (lf 3342697))) (node (node (node (lf 1384583) (lf 1035940073541779532) (lf 1384583) (lf 1384583)) (node (lf 91277957943849737030778894) (lf 9371954915616207143002) (lf 91277957943849737030778894) (lf 91277957943849737030778894)) (node (lf 1761367) (lf 6936651388628737638412) (lf 1761367) (lf 1761367)) (node (lf 16577781975) (lf 1153024870511509552) (lf 16577781975) (lf 16577781975))) (node (node (lf 14027071633) (lf 819749693805723692) (lf 14027071633) (lf 14027071633)) (node (lf 135802505322647) (lf 738668410858405902) (lf 135802505322647) (lf 135802505322647)) (node (lf 12913288357932669026390) (lf 1153009475066789902) (lf 12913288357932669026390) (lf 12913288357932669026390)) (lf 3326221)) (node (node (lf 1318945) (lf 1008918473160097844) (lf 1318945) (lf 1318945)) (node (lf 1144019321196298398) (lf 828750299010629664) (lf 1144019321196298398) (lf 1144019321196298398)) (node (lf 66528037642343) (lf 8560172038198548529174) (lf 66528037642343) (lf 66528037642343)) (lf 3195205)) (node (node (lf 11342766245) (lf 123159664394326) (lf 11342766245) (lf 11342766245)) (node (lf 1663115) (lf 1022424879901212728) (lf 1663115) (lf 1663115)) (node (lf 8523751535) (lf 7674737335355692335136) (lf 8523751535) (lf 8523751535)) (lf 3252619))) (node (node (node (lf 13624270987) (lf 119857371365428) (lf 13624270987) (lf 13624270987)) (node (lf 62125695688749) (lf 137998239555598) (lf 62125695688749) (lf 62125695688749)) (node (lf 135804116066455) (lf 720652912501719052) (lf 135804116066455) (lf 135804116066455)) (node (lf 2072701) (lf 140749300285488) (lf 2072701) (lf 2072701))) (node (node (lf 3825410071) (lf 125355869110316) (lf 3825410071) (lf 3825410071)) (node (lf 12416630952) (lf 1044913185855660046) (lf 12416630952) (lf 12416630952)) (node (lf 123709622460577) (lf 1044913185855619086) (lf 123709622460577) (lf 123709622460577)) (lf 3178785)) (node (node (lf 11476983971) (lf 8264979114614571089974) (lf 11476983971) (lf 11476983971)) (node (lf 125907840311491) (lf 140752723378208) (lf 125907840311491) (lf 125907840311491)) (node (lf 1049465172316979368) (lf 7231916395095520575514) (lf 1049465172316979368) (lf 1049465172316979368)) (lf 3424599)) (node (node (lf 11745468587) (lf 15033303136) (lf 11745468587) (lf 11745468587)) (node (lf 936861435992506508) (lf 103360737558588) (lf 936861435992506508) (lf 936861435992506508)) (node (lf 13577312604388730732592) (lf 792723700679311396) (lf 13577312604388730732592) (lf 13577312604388730732592)) (lf 3383707)))) (node (node (node (node (lf 1597579) (lf 100064618741814) (lf 1597579) (lf 1597579)) (node (lf 97318390292621) (lf 8265123241897275113548) (lf 97318390292621) (lf 97318390292621)) (node (lf 62127843418129) (lf 1044959921273897028) (lf 62127843418129) (lf 62127843418129)) (node (lf 2056371) (lf 8560081975002093977638) (lf 2056371) (lf 2056371))) (node (node (lf 1215997189164187654) (lf 1294456) (lf 1215997189164187654) (lf 1215997189164187654)) (node (lf 12550824099) (lf 747674510601535500) (lf 12550824099) (lf 12550824099)) (node (lf 14564384969) (lf 8560117989505461846028) (lf 14564384969) (lf 14564384969)) (node (lf 1153061709118554302) (lf 1153029269363392572) (lf 1153061709118554302) (lf 1153061709118554302))) (node (node (lf 120409073901723) (lf 112161863598126) (lf 120409073901723) (lf 120409073901723)) (node (lf 1548349) (lf 1022435872735952918) (lf 1548349) (lf 1548349)) (node (lf 107598678076771388835266596) (lf 7674584207470803320854) (lf 107598678076771388835266596) (lf 107598678076771388835266596)) (lf 3359023)) (node (node (lf 88859811084653856798556166) (lf 8486529194683838267446) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 4899528773) (lf 1022413883576811558) (lf 4899528773) (lf 4899528773)) (node (lf 1958115) (lf 8560027928508030550048) (lf 1958115) (lf 1958115)) (lf 3424613))) (node (node (node (lf 139269) (lf 15301927012) (lf 139269) (lf 139269)) (node (lf 8707709976289488486540) (lf 9298167937122211463254) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 1728707) (lf 17181728862) (lf 1728707) (lf 1728707)) (node (lf 8121147495) (lf 1153049059096592422) (lf 8121147495) (lf 8121147495))) (node (node (lf 3288473613) (lf 1144034162723766362) (lf 3288473613) (lf 3288473613)) (node (lf 93696104730988573316399126) (lf 1022435872064864268) (lf 93696104730988573316399126) (lf 93696104730988573316399126)) (node (lf 6510305357) (lf 6789077437138304417806) (lf 6510305357) (lf 6510305357)) (node (lf 3383707) (lf 8560226107782356140102) (lf 3383707) (lf 3383707))) (node (node (lf 88521357582479) (lf 981886979388424244) (lf 88521357582479) (lf 88521357582479)) (node (lf 105015911309487) (lf 1022425977399590938) (lf 105015911309487) (lf 105015911309487)) (node (lf 135805324288199) (lf 7674674279463350894614) (lf 135805324288199) (lf 135805324288199)) (lf 3178809)) (node (node (lf 8486322024707295297670) (lf 9298140900131284402234) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 15638012101) (lf 855780692867924016) (lf 15638012101) (lf 15638012101)) (node (lf 7315693613) (lf 7674674284960909033504) (lf 7315693613) (lf 7315693613)) (lf 3457387))) (node (node (node (lf 1646761) (lf 1135026961925505114) (lf 1646761) (lf 1646761)) (node (lf 97318524477583) (lf 9372081016405773746266) (lf 97318524477583) (lf 97318524477583)) (node (lf 48934106488855) (lf 5903651734897633214476) (lf 48934106488855) (lf 48934106488855)) (node (lf 13872496543863466164312) (lf 7674728336952530599984) (lf 13872496543863466164312) (lf 13872496543863466164312))) (node (node (lf 3422773267) (lf 6863008545114027376684) (lf 3422773267) (lf 3422773267)) (node (lf 9076653869361651925142) (lf 792711606386950158) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 1843297) (lf 1153012773601722382) (lf 1843297) (lf 1843297)) (lf 3260687)) (node (node (lf 158336117121040) (lf 119854284357684) (lf 158336117121040) (lf 158336117121040)) (node (lf 5570601027) (lf 882793494539173920) (lf 5570601027) (lf 5570601027)) (node (lf 66528037642341) (lf 1153049058022850582) (lf 66528037642341) (lf 66528037642341)) (lf 3162439)) (node (node (lf 11879653541) (lf 14362280022) (lf 11879653541) (lf 11879653541)) (node (lf 44535388921869) (lf 1022435875017654328) (lf 44535388921869) (lf 44535388921869)) (node (lf 8523735087) (lf 8560226086891635212320) (lf 8523735087) (lf 8523735087)) (lf 3449251))) (node (node (node (lf 1155085) (lf 918834390145531958) (lf 1155085) (lf 1155085)) (node (lf 11215841098488869093392) (lf 138000521257008) (lf 11215841098488869093392) (lf 11215841098488869093392)) (node (lf 9076770979996205891734) (lf 6789140486433576091660) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 1153060609606975724) (lf 1153024871048380472) (lf 1153060609606975724) (lf 1153060609606975724))) (node (node (lf 5973155865) (lf 138550008840236) (lf 5973155865) (lf 5973155865)) (node (lf 1515688) (lf 720658410395402262) (lf 1515688) (lf 1515688)) (node (lf 123709555343520) (lf 6789095455934860443670) (lf 123709555343520) (lf 123709555343520)) (lf 3326241)) (node (node (lf 1351717) (lf 119858981978166) (lf 1351717) (lf 1351717)) (node (lf 15369576645) (lf 1022413883442593828) (lf 15369576645) (lf 15369576645)) (node (lf 909421) (lf 7674674281662374150170) (lf 909421) (lf 909421)) (lf 3277145)) (node (node (lf 11745452195) (lf 126459138850916) (lf 11745452195) (lf 11745452195)) (node (lf 14027415751) (lf 140754334220348) (lf 14027415751) (lf 14027415751)) (node (lf 974947) (lf 7674674287159932289060) (lf 974947) (lf 974947)) (lf 3539327))))))
set_option maxRecDepth 524288 in
private def p30322 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x199c52f4f038ce63c0a7d0c6731f413d7e01c8f5e990f08441068c868d631ac400a4075816201d403b85b0a05739e4739865d1c9d40a6509892f04ee23fa1b1c39b0a260d8c31350278b52081c1028627204b110c01150238b52169c03e8f5aa043176c29d501f8cd619b44df501d8b7e060410a501b85360d042404a5f8cd619a452f5019807611ea7eec01f07ae3f7280bc3d7015601f280ac0570032064a809c03700720b923fac5090bba19340cd853a8e8b199c3fa46bf8d7e1d12808c731055d403e31785bd0cf3199c33c471b8f961c6a774c1f51dd13ce610e85b09e6f075479b47f58cf23ce43fa500d89a61a2a805c2a10c4d402633681f5066a0c123d0c2a90e6f1e843e58736a00f1e7c3ef8718a00b1c8c3a547d18fbe10d43e85003875a3f8a38fc7f70e3d40060e18bb49fc73f8c0294fff84b6098418e4ffd80a63f8c0444ffb8f961e8236cc02d0fca1b6404c4ff98ce219d413083589fef176c29c46c58fae1b1402946ff8ee6056c3a886fe9feb21c419c888a9fe71e7c3ef87ee9fe31b643f28fef8dee3cc27f6c25d03713fae3bc86e58fca1b923e7c7ed0f9e181a7f4cfe911d60c8c46c4fe9864a0c9c49e4fe782b63f467e886e89fcb0ea424d4fe39f961b0a7f0c6fb02c53f7e26184c110a91b3e4fe89e509a6275a086c10d0d9d3f761cd84168e771f7c39d4fdb8c663f663ef87d18fa2181a399c7ed0e651df63eb877c9faf1bdc7eac7e50db13f4e3be8fd18fae1bea7e7c7a90e953f363b58fcb8fce1b3a7e4c0d500c13f1e06b80609f8b014c0c287030d851b1e02986c70efd3f0e3be87d70ed93f0636e87058fae1c127dfc0cf00c13b5e3378ed69f7b07f40fc80229f770d8c1b084549f730444772c3291dc91a6e33885e90d353ede33683371ed93cee3378f3a9f6b03540b547778fbe1dda7d9c43d09693ec62eb84d30c8e1eea7d7c0d900c11d363a9874c8f531f2c3d44f418cda0cdc7a047f58fea1d14346c6690d1a18041824fad9e0e1fa27d5c5f104ea09aa7d4c5990b2a0d3c2ba4fa781b210cc7d2c05f051d3e8e32285db0d153e862d3862109753e7e0f282fe9f3b0f2c1fa4f91877e0182781c3cf087a12ea76ac6751f220c6c76a829f1e053e6e19686750c6e1ab43414f99820e1bdc377c7e50ddd3e5e0ad83a31f2b1bf47c9c6c700a53e4633a85af040a081c76947418df61f5c3a04f8f83c615ea235c43708d53de624e8f789f1b19d41a3869e9f17150c2bc471782ee16c235fc6bf0e2d3e262eb868a8f7f1efc2c94f878ca61a623f5c6750fd612da7c2c675023212e425b85af0fd7189418e46bb8d761faa7c1c2010b613e0633a8201068e17a4350861906393dfe05784129efb0e041fa4f7b82223da27bcc43b08f93dde33a8201068e17a418a86190d413dce2e88f729eeb07ec1948f73812608fa348c6690d213dc61cc8ed09edf18dc3414ef78cea3bda7b6c6490d1d3dae19482889ed319d414d8341062d3d9e21f8022851719d41a486a085130a2c02d82888903196c07682e488f7120430b847a9ecb0f5c1e980229ec719a432285db0d1914f6284853c9ec314442f183990cae153a791c3cb1e451a6e1a3869a9ebf144428a81b88f773b8434547b98d7e1ee42c947218b2609443dd87ed0e413c0e1ed83d900450f361e883cd00451e1e78187869ebb1e9c3fd4f5b8a2614540114f598ffa1a2a7abc5cd0d093d563f587ed0f893d4e76c87c29e8b16ec7a285f10e3e1fdc3e14f238ba23c8a7a8c5d71e9f19a43464f4d8a1e18d42e3852c9e97143c2e58f229e93196c07682de9e8f3ce43fa47258c4a120a35ec6bd0e491e9e3ef87a69e8b07bc13b82509dbf3b7c2c94f43812609027a0c29906093cfe0fa829906151a2e334868a9e7b10642f74f3b8c6e19fa3c2c7851e731fdc3f447238f961c8a79bc2f50e87014c3a186c78f821b1a79ac1d702e2064a799c2c705ed04363f386f882170434005810a9e6302f40ac4f2f81de196c0784ed18cb23b42796c6190c4a11e2795cf2b1b5207546da4f2b83a2074c6e14f1d8a860ee478e45458a2215142d84f2982e20642793c50f0a260e0a792cf251ba60e9c6ef4f25875e0eac6e74f238cea07ec2d84f21846a0fcc04a4f1d80723c7278fc03903b601821abc3530bd20d5a78ec1bb00420e6a78dc03b0772018278ccdeb0bda378278bc5110ce219443134f15878615ea381c7e70e053c4e0eb803902e206ea3afc7e50ebd3c460b385008d0319bc2e386350d013c3e1e180609e1b16042c28607060a1f443ef87489e1710f4778c6731de13c262f58416823b04740114f078fee1d12782c669053219241858eeb0d193c0e35d87f89e0303b40aa4eff8726008a77ec6690672177c0fa86911dd60c1a28fc5070c6616fc28f4efb81da11f277cc14f04c20532295c50f0a553bde18b83190c2216743434ef58dd21f5c36e4ef38cb6189a220c67308823bc61ea84b4897b19cc25e4eef8a1e0e042994eed8c62170c19386789dd71fe43a3c7ed0e8d3ba614a83048a3f060428f4ee7877e15ea772c1fb063112f61ea844109793b8e33485df03de1a34770c5930ff23b7e3f687ba9dbb18a42e086789db70a641844ed98fee1fd276bc6370d0d3b5625d862506353b4e25d844500453b4628885e5036a153a2bac6550d4115ce2b9805f0ae9) (ReplayFast.packedGroup 6 0x12a444050cb8192432a880c175032543fe2928192a1fb149c2be50fb8562068287cc2cd058a189a87bc18521eb1c1c36a50f38e0a1b4404050f18dbe1e52877c04b00a20924032819f010a3f2c38650ed8952437a875c00b010543a615b816f0341437603290dca1cf3f2c36d50e5812a172c2d882230a59438e4fe89d3098a286a870c0650135437604c90dd0db5437e06e810901ca1ba437950dd9f96020a86dc0670102436608486ef0d99435e311861505c11a3633685ff0f7a1d2c3fe868c8bff17fc30290d59e9e434e7758304a1a3077c0c950a39eca428a867c0f5217a037436e86e901c943367f4895111fe0c844da50cb80d60252864c3cb20ad431e3cf866088d3190424484cd08d1431636487d8a1873fcc28d50c181ba038a85fc0b9016e36ba85ec069013142ee06280bb199942e637480e2a16f0eb461750b5984a2ec429b8c38a16703341308ff900e942c63a886eca15f409423e47d38c8a3d8c7ae87d29dd30ecc77450ad8f3e1fea855c16f030542a6114819086fb14ac1be8ee8a14f19d414d8ef2a1330a6c84c50a58bc606cc2a750a38bc616c2349c5df0d25428639a82aaa13f167418d509d85360b7a84dc1cf1f251a6e1a382010d36186418e5099867e425e100831ca12b18f43475027a04e0c52849c1b505c9424606084271f9a0212847c2930579423614d8626a117178c32b83990a8d42261e2857ca10f0604319851ca10b0c8c3ea50838c7e3f62840c0bd011141fe1888626a0b7178c82d507d80d6008a49cc5df127141ee1038318a0f315442a450778f3e198a83ac6c90fd141ce0628f959f2a0562838c5af047d41be2a8852ca0db01740b5506b8b0e1a2a834c37508a940ee194903aa0cf08cc2d850658b9614ca831c1191da941862e7905f865e1a1a77bc32d1ded41761038f66a0b70e6420650598ca2178434c50578ba2024c1fc50559ff6146a829c4850cbd3d1e7a38678a0a305d40c7504f8bc219442a7854703ba15f2826c43b08a9028e10180a304dd412e1c18454a09307740db504786d61d7402950458c56146a821c7a30fb10df62e4837d0a5541063e787f89ffb171c7fe503f80e602c281ec62b0aaa198281dc1fb063540e60f282f6a06f09bc13881ff037540d60e486c4a067080418a472f8e5e0a02818c42b0a0540be1c08454a0430cb41a94fff8c7214aa7fec6350a553fde1c0843b093a18e422a4fed88563df61e585c91ef93f7614a830a9f63172431c83810a553db62e38f3a9e8b179c7c34f4389123b2a79fc5cd0cfd3c36244865e9e0b079c2bd4efb8bce1a623bbc77708d1103e2d1840e9dd30d841cd4edb804a3ff2769c6691f6101d601a80748fef005c7ee47ed84ee3d123f3c6731da5160e2c18f0c8fcb0cdc78247df8a1240823eec65b1df51f5e33a8ffe8fab19b477447d38a123fda3e6c0391fd91f2e0f28fc88f9317447a147c1866a3cfa3dfc6691ed90c1e33683068a37141c28d45398a1214e20c2c0270309061e01381868307009c0c1437180520dc21b6c02906d90dae014836a86df00a41b74085804a0212043c025010d02060128080810700940414089804a0222073c02f01cd039601780e481d700bc07540e9805e03a2071c02f01c5026e016809a813300b404c409f805a027a04ec02d0139067e018819e834300c40d0419d806206720d1c03103450dce01483728f6719b476d438b80660e2a1c6c03307190e260198388871f00cc1c7468f8cd21a3a29dc5090a751e763f6879c8d931fdc36447a38fee1e8a3bac7f70ee900563e080148e231f0438846d38f821b4a3d8c7c10f651cb63e0872c8dbf1f0436f476f8f821dba3b2c7c10ec91ad63eb86b48ec71f5c3d847598fae1d62387c7d70e1d1ba63eb86e88ea71f5c3b1473d8ea61cf239cc7530e711c763a9871c8f7b1f2c3df47b78f961f223cfc7df0fb91cd63ef87348f331f7c3cf47518ea21e623aec7510eb91ed63a887b68f071d443c147738ea21dca3b4c7510ed11e5e3cb87b48e9f1e5c3a7472f8f2e1cba389c7970e251c1e3cb87068d671f9c359478b8fce1e2a3abc7e70ead1bc63f386f08d631f9435847918fca1e42385c7e50e15181e3ea86068d971f4c30346c98f9a181a2c9c7bd0b25014e36580528d871b2402946c18d86014a35bc6c100a5005635b80148d731ae400a46b58d6a0052359c6b300290c163368304861719b418543098cda0c2276ec6671db91a4e3348692896719ac259451d8a0e14727bac5d11ee93b9633a8ee49f7319d47dc4f8d8bd23e327c3c6711f0d3cbe01b8f2e9edf19bc7b74f578cde3d5a794c1d71e513c760ee8f1c9e43034c790502d83d23c520dbc039036d06e601c81b8837700e40dd41bf807206fa1cdc03b07351a76338869c8d3f19c434f46998ce21a62350c6710d4115d63388574837b00e40de44b98ce612e225bc673096d0c7633a831c896b19cc25a44bb8ce612ea7d9c6731f651a0e337868282fb14540be43658a260d922a7c5110a9d03c601b80f081e700dc07940b1806a02c2077c03701dd14b6287852c8a63143c298454d8a2215322a5c5110a95152628885488a8f14442a343158cea0c5218bc675062d0c6633a8318863719d418d4eed8cce3bb2297c50f0a5d14ce28785328d0f19bc34346858cde1a1233fc66f0cfd407e333901e94bf)) (q (ReplayFast.packedGroup 6 0x4a261dc839aa50f063c8da8192a3cb47940ac50f18176138c254809921e21362942c0c107c6020a941c3e52503019c041527f87c24892927c65324451dae3b6876b0ea63f2c927927d87420e2293dc4a9116949e607a8fe701c949de0f48060a4eb02d41f490dca4e702d486e527183b60bda937c59b082d49b605a83e321b949ae09c80f0a4d3019405a8098a4cf1be40ac526589522792931c3c10945498616882d70c4d497e0a280f0a4bb0d7423283888593052c07842c185920b04313525b83c63c6a928cfcb0eae494292cc6550d3910f621e84b6a4af179c34f525583d20bfa929c3c109ee128a928c3e906d6493e0078082a21b00cc886524d82ea0a82925c01700c149261d084228027004c00583e92242020a923c3e90105491602e843b0945490e0178f94a48300cc1ae9046a47f289452884c314c948f6774923b8bc6152291cc06f00e216c291bc527070548d6126809aa35b075c8d652338df60562918c35d0a6e0e2a917c149207d48b61168288a45710ec24152298802101c2d85227878213d42195225873e0d741c4836b0ec31d5c3b052238bce1a828ffc40f0796103488985eb23fd102e31486788813102420585b084cb096c13285b0a443117c072521f80420e540dc50fd877e43f27e9c15b1fa61252292c5251e69487601883a50a6e1b0c38981a0a437009c07c802f0762426a90cc0f501ba3f9c071506da0da128a90bc1c302de061a002c7651f2600141c452158186462a787c0d91e1d484e01483a91f254846034809aa41f27cc2a989f4a41b01cc7ad50cf816e433a8fdc5a923f5482e451888b066e21f2904c3371301481e01b8f5b021e03ba902c0b715dd47ee1208a4d047d417e2f68b66a003173c306905e92d318543118143027e0b924b3c55713fd2596287851112ca25a42ab8966983f47ec60f83a7185d2dee5bd90011731480e16581baa40303248ffc06b016147f605e910f80ce0202526c50f0a2a4342522c50f0a2229348878a4492e325c44b74b7b839e07245bd51fb875e0eac60951f9817a031455d51f7806200b456e5173a2e617c25cfcb9f179a07145da4b9f83a607245cf51e9817a019c8f451f58f7a1d2c18451f380b60bfa525c05f05fd292628785111486292c2af8a48a28716d48a14feb81ca3fac24a51f18aa6282a4b8c55312e147be2aa896ca3db02d47c951eb9faa026a8f4c08123cf04340ad51e58a421bda533c50f0a2a30d2531ca6314c2157c5334a638aaa155c53151e39e0e1cc28f0c51916c1477e07a80e4a3bb00cc0178b18a3b71854310847c97cf310461d865d17cd476627884ef1855475e287851503c6064a793d1ab1e4d47563cb86c2a3a73f2c04051d1897627b28e7c0530eba0dca8e6c3bb01a60fc421951cb8a1e144402c80570aed472609f82dea38f01840f281e1047930d60f081929643309c61a845f164147160f482f6a38701b47ad51c18c6a1a1a08bc117004546fe2f38574a37b175c31e8f4e9f170ee47c546c78d8e12528ddc7650efd46e60bc82a0a36f3cd48d691b58b9614aa8d9c47101e53e2e0ee8f8aa3630f54209447588ea11dc31351af8efa12528d6c171031d46ae31b8f3ea35307640f3854c88d310dc23451a783263cd40f18548a34b0a7c1028314a093153c8248546a2a314cc0f1852a9cab17441204e098c564542652cca51c12083c72a51a3819640fa8d0c037006a05528cfc6491e9d46760f08196a3371b7c37a51999e8e1a2a8cbc5e70515465629c865f070a121423c51938732464607784829f8b073c7e2518f8fe21edc2f7518d8732195c23c500d8c8e40328c5c6c51fc146262e5823ea30f157c32f5185854e1472846c6752119460e3fd879f0cbd46063a687ff1e9d3bbe31c8eeea2ff453c28e517d81da11ea8bdc0bf04fe02047e58728a2f3453c32f50438cbe410c29c51779e9e162c18251758cc245ce3cf87c6a2e30a6c18a516f8f7a1b2a8b6d0ad1e9d45ae0f18196a2d30a4c3645167877e0e0a8b2c5d70b7210742f7516383e20c128b0c5511f61457e1e48ed2a2bb1a8c79d515b82e206da8a1c5d70c7a157c8a18f4ea0bb189489b905d063545662158f9ca29345243fe51578f3a1f12863d0c70ff545562af851d22a7453c33051518abe146a8a7c79d0fb5415682a87e0a29b035c0b5514b8aa6146a8a4c7b70be1451e31883230cf1451608c8f02a2873d4c2f7473d8fea066c3d5873d057d4506078834f01e544fe21980cf082d44f6126819ca2770e2489cc7690dc50ff623880f087ef0ff42cd83f68dff031437f8422a26f0a7c102831aa26b1c1c3ad5133831644c62e5852ca25f03143b68422a25b001c041512b83b60b2c17d45218dca038a1f7c52107de0e0a894c53f08de0e6a893c59d0b5e0fe2892c3c3086510563b486ec881f103c20a51238bc21a827e2c031004e05bc7e2819f0e161c0435b8561030944861b5911f8eba1b5a88ec0d90865004607180110339446e21e9119822612da88bc3cf1f6544562f483510d3d444e2ca85a307f1444625490daa21f154c5254fc5804e15642a98fc48db301a436c510d874a1b12885c05f05191c9632d80ed0e4a1202884c6590bca06d42a4423b8b3616bc11d510787da0fcc2d842e3839a009c01780f71f250b6e171861905b5111e223844d0c4d44161e583f8a207) (ReplayFast.packedGroup 6 0x4bee2999151031d42660889098a5f30a6c1a0831c9eff17ac7bf52f784020d1418e52f59ff61edc28e820d0be14bce0da865922120b742a882e70cc1029e053840e87b707fc0d7817c87b30f6408b84b907b6008a222c1b302f90f6622283d909694bc62e883faa5af008c01d92d6a5df18842d852ed8b6a157c7fd87b71c120f842f752eb8abe47d686391bca2eb19b48fa51498bae16d48de855f22913eae2f29109036a15447d550c988564322868c6330abe4b9a72ac5d11caa434411f514fa2ea17c23f9c5bf0c66157c973914f210d1c7619381ef04ee3bb480e871d0fe53d1e7a38f4ea5d316dc318863d237a157c3fe87fb0ff23fec3cf86bb0a3a19841538678a10b451c7d69084a2c70a541909162a5cf0ba43218660a147144485150278cea409a968c66925a11dae060876aa4830e7c920521d83924872002c03300090d8e01d8362a30319248c04d49874e352293cc0dd24f143c603490f0a57718f495d529381764a4a928c0bd24a14b9607a815aa5c70f14251473d8c9a1cf21bec5c906f917fe2c385fe8fdb17643f652d985324b6296bc5e125ad467e2eb919e9a370e8c68d46e387621b8a7e3c0371f8d4b8605d90bca51b02ec04c5231875648c2910c0f9244140f631f903c8453034411447d383c61f4a1f7c3c307dd43fe0f190fea1fb078c87e5237877e48da8fdc1dd251942ae0e190aa9c1316d470451eb8b2e47ea852c659214942fe05a90e0a153077c85450bb817642fa3efc0c721751f3632287de8f8307643e647278cda1f02140c0b9050247ac393515b83ae456a96fc34f237d448e3289122a5bb173476b52db8bd602bc1395181866e46047a052d983e20cdc18252d78ca24122968c5091dc23d8a957c32f0d094a260b28060a4cb15fc2c290d4a37719642a7512983ca0182114c1df04520a3a24bc47301e5124e249804f092d447e1d680c70d6d439631c85309a9f17343434771a51214d421181a10e261dc26a6c7b10efd352606083e31a910bee16682fa9a930dcc88f80889a5f112c22986269a4b46ec24a4d1b88b60e22680c02f01f21b12660c05f00ba0a3a62bc1c90a3205bc0c24b118b36104a3e9c52703251d4607f86c48dc703fc32e849a801300a43ac86c500120daa29fc0cd207d14a62d285af082d04360868f3089bb14a46a383a91a9a0e9c6a58b110a52351c1cf8d4900760ea46a683ab1aa20e9c6a5804b073a137462b84a307d214fc69786e300c207742028d251982092403292a321ce026a371c5291a8e353c26e8c5707d20e9c6a5804f0096035c0678d0d198213948f392a28a7f0e6478244dd89ba04a468044dda1ca14a46a383a71a960eac6a8839f1a920ea46a691291a9e3c6c0f18d1b03ba34940b781e71a5e07a469c805124a6115c25484050a7e330436e86e304921c3c3a8819f033a137415987d2a1cb43946a781011a1a10f42729264a25314a46a383a71a96035c0698101026d439626f804b0a52351c1d48d4d074e352c27b8d0d009e056c37b8fd50a7f14a46a3839f1a920e9c6a5804b080a14fc0348cc09e1f413c2b94b1189ea354a294c5291a920e8c894472d8e5a1bf2587c1e30af914a68728f0f003a0e741b092d107de100c5888b0f07fe16c40fc92af0a52315a957c0d3255d3c3e1ce836125a20fbc201803b16222c3c2948c572472008a29fc40501323302294c53f1a02019c96885291a3600ec02584051982026436d8fcb0102083c697871783ce3c3a29fd2d106c200ec1ce8b11161e04a462b844f1a9a0ec46a8840307de14fc2258717004601ee03d80790b611c5e1b0839d0706145c31c92d11a9a0ec46a883ef080614a468d8b11161e1c5c313817b1f830ffc2d8471782da100c5888b0f1f820ffc38b8d248a7f0e741b092d1161e2c442278d4d076235441f7840300760fac2d88079004605ec1c084530896189c29f8572a5ab035c2194fc1809601441ce853f1e0a10146978cc1041e09240c28fc121c14b466a583ad2253113c6a651138492484286ec1e70af914a61b0803b073a2c44587852921ba352c1d683af1a9a354491b852703c644a422381752226449c0c883cd0ba216c286ed2d107ba14a462b804b080a437466052d186c20e7491b90e5889e4b42294c361073a2c4458792d51a96034c1f88383246e18e4294840307fe48e487252d586c200ec1ce8b11161e0eb41d78d4d1aa248dc29381e32252111c0ba8191011e008a969c02103214b466a683b11aa14b3e08a8f5aa59b0994965c0cd00e93f8605b8fe0a5933f543728099258f002c071427180ba128a134c2710b4a09a2962c5090baa1ee28e0c5c723814b0e2ce86868d231ffc34852c1831605f295fc29b2065452e2da914aa57b16dc8a352bb8c52466295cc1fd00f91f960fa87e4a56f165435052b5827a12e292ec3a724b91dae3b59248a5670b1c07744998efe1262958cfcb25014abe1f88094a55b14644a452aba4760e6a954c3e52547019495152a78ae63bbe2e48eeea54b101424152a3816a020a950c2230b614a7e271929d8952135294dc029074e3e4a36cc15b0db21bda94cd1e701054a5e1db8060a52b0094062924381ea490a949c3e521b94a463b4805284871bf40ad42398472167412140e781ce10541c6528f8dd61d941c44761871a1d841b7528d8a8606ea945c35d0711))) (q (q (ReplayFast.packedGroup 6 0x13b48c3478f81f23faa15fc031005e0afa175c629237a1fec3cf87fd1ff6175c321914925d6450c704918725da031c17682eb24261e3c26353f3866e46f43fd879f0ffa3fec32182990cda141c315914925d6450c70491871fb2031c17682eb075210dc36353f182e21f4a3e8c79f0fa14f9e2d183fa87bf18ac14c82e90302458c19083df0e911f46283862b0fa24f9a9f7c62d25cd4d0e07c9342a7db19b40f885bb0f794fae20d841f0d8d4f9e704918706ce121422a51878c56461a97ac62b25e94f96865932b07ae104a8c0c16f27d5256e1d886c48bff0c7c4af895b0bfe25424b6c49d0a01257e32186291e81256e31693e68fff115c86f45ff8ffe17fc31693ee8fff17fc316831f03e24b648c0874d0bae1ffc7db895b099e3c2c4af495b863e4b643a687ff1f6e07c48c085db0bae17fc316895a92c728244fb89eb09a64f5c4ee495b92da258c785895f09a6256c9ebc43b27e117fe18f83370532190c2ff873527ca4fbc18f8643066e0a642c781f127da46042eb85db27ae10d450489eb086e27749f8c49d23194fbe19788d8a7db0c7c96c874d0ffe3edc9f68947099e25129f6c31f27af190c19b829927ae163a9f5c7130e0e067c81e8184a7d310748a153e7863e190c19b82990bfe1cd49f2c2e905554f8e7b68a00a7af10d477852658732120a7a0c299066e499433c8f4127ad4f860fb826c8d7f195c2f2854884331afc10c47e58bbe1f929bfc38526fe17ca9efc08d021e04da9eec08d07a20fe28c4c1fb2311423e174908ea7b70cb435753d9896a4d0630b86988ce719cc9a053d7a4ca3d1a7a0c7e90b163c1c7a047ed8aae066c3f6460f8c1e19fa9eac2990615230e2ab88c296eb1bdc0ae415f82be2dd299cc55f26714cb62f0865126594bd62af92f487bf1cd41544319863216949c442178b7209dc1ef8216a7a70e4c1b2415f820604140af53b1a76246f2307c60f09694f460f89180a79f066c3a4873b05754f362ab86430f4e1e7c9a882b30cc1029602d80a5206d057e00a86fd02bb0574023815ea23f1ac488f47f58aae1c9e3938fcf0fe94f2e2af91791c114f261969320a61308041969308a78f07740de53c583364d429e1c5570a714f0631e8f888f0f1e1c80653bf8bae40329deceeb2379407628885731881401e803901ca6d319649b447378302421c39b82aea3c70a540f881810612478c15750d58672177c0fa90d4854b14741528660a7771ab49ce86850c1e166c25a53b98b7616e448253b7815e17ac9dacf7f0b5e09ba9d9cf070f354ec63fc874722c53f467e880e88eef1ddc3fd423f8b4a08fa29ec5db0a7922c626988b0a75f1abc7a25075852a41d48a351138172444a9d6c1750c4d4eae14e8022a753044c25e53a79d523ab432e8e7ea74b18d429650b1a16213529d1c6530c4d0d5e34e83571f0d4c8608c9320a7430e6432b85e320914b462ed92d0a73f0c7430c86a08e4314242ee819b0e414e763568682a737049c0a94f0186963c029ccc0af04d1163e334858e9ef70cb47bd538b8cda1d1c9c553978bbe3d3a9caced923794e4e2eb85b71e8d45de7ae853c8bff1d242ff458f8b1e181c7ec874d0bff1fec8bb458f8b1e17fa12bc09704ad4e4603280b501094e3e0ec82869f0719c42f48f828d3b194c34e510b80ba442a9c6c4b50c2e1a829c5d3670f9d4e26329828aa70f0d3c2ba538582fe18d48375383865a0cfa8b4c64322d14e062f08546a6ff10642075343a68603929bec65326e14dee31a93798b8e14ca9bbc5d90be54dd63298478a6e70d247dc53718bd20d4435050838a12420a9b7c1d323154db621584fea6d70d2c7d553698bc6151a9b3c58f0c0a0c121b6c51906d94d961d786c4a6c717ac209531788564c5a9b0c20126bf0d1418c535d868a4bf29adc70f03411c4638886fca6b315448845357807200ec2a753558b5e08f2993c5d5264d4d4e37881069f9b3f3421150638652418a9a8c5d50aae18fc29d534f8b9614ba9a6cfd702b54a6603380bd25314d2e2ab863f0cc145c61a19170a6930ccc89151738a1245ca9a3c7130d710f6e14e83daa017008480550938696424a9a2c0a501b54d0e00a86ea86ef00841bb92faa47b46b432c923d0a994bbe2f583d507b207fc97753418bd60f542d8533f8bd6103299ecc9b07c2326299dc36708320fd2300c5bb0302157c8aa851d0c021e8299cce0922af455c2f7533782263c0a99ac58d1fb145ce3258fd8a1a316d42af917321a141e639187b704a217c40cc9078a66717843288548a663022c09b532f8b3616bc120434d8bd20d342ba532d833215221efc3df0be528b62dc85b5145944162159104a657034404a532980b60bf2993c5570be14c966ba84a91c954c8e1008318a64312dc25c86250b5e0c6a98fc55f14e14c763db85f2a2ab16d48aa531b8b6a157c70491570be14c66364879aa62f0f2c7bf53158b2a168c1fa53138b9a4562961d2c306354afe2ec85f08e671f6c39982aa867f0cfc95f501b8aa205fc2964f4980760e5c01141b985363d2480d81db03714c463d187c2a127196484952efa5de12d2987c3b926154c3608f87eb8fd616bc25c530ba2a215ec295530982220c62983c111062d45c68b885a50ae94c161e683f88ed70f943b553038a5a3b9c299530184e6033414752ff82224be297ec0af02a1) (ReplayFast.packedGroup 6 0x2fc10a53f5a62e248a9ecd3d909ea13dc6f453d99d9213e46ee4fe781ea3f9c07453b5924211044914505890a1064282474181f6058c3a082f2a74b3bc44e253858c7a4f048569186a6bf0e6482d90a51ec909be13a826e919b154c46652ef8ae63b3a7a0c6491e812c3e1dc8b0e8a7b066429e50c78c7a431c9e052e793da157c4f347858f0a12ca95ec5570aa629ba932c5e7081949661db839aa2fb10f47d9812b05d5454e2e692dd229304d41fd511986ce1152871c07b024142be1e19276a10f0f549fd505589a240f63238f889e030d3c92c46738c7214b2240c3bb227d0e460ff8672835f03b432d85eb015e0d2c7808153207a12040d781ab20aa42bc8be847d00f20e44312826f0f960b7a82ac0610e4b0edc1e0840e89030d2c392848125b60e4c10193aaa07b02bc2f580d701aa4ed23eec49d08761f72374c6a31e7d0046374870f002140be11391ac9c8302dc9728fd72421258e1948200909b40f42aa905486570cac46e47b381a20a3a39cc32d25b91cce08892f68233046450d82ab136e190c19691c1140e18aca0389131202285493291548e33005437a810684030804088935e8c0f17440fd83290f92024c1c0818b079a0fea08cc2ab136e1ccc08c89f10986274c86482ab136e04644f884c313a6240430387190b92281c39c8ca112a51ce63cc87ef1dda254a38cca15055626dc399811913e2130c4e9860708560f2c1fa83670702281c7048ffb0fc21c62399c67713fa438c260914513e1046608c843c8e334fbc4a946078aa23ec44af45838f1e000c36342ab855a0aac3038931066a0ab431482990c86421c4a99009210a1d242de85830b821e7c503843520a6274a303c2ad1436244c48082ab12620cd4158830106aa2854144827705f2501c72043eb87921ef2155c2ad05320aac3149407210e254c50a92bd21421fba155c3eb055a0a64336864305620be4a038963205e24044a98a1b140e2854190862d0c6e171c7b686ad055610d430b86070a12283c2f287190aa21ccc33047199e9a46b42a446078c5a181c3e787390fb6454a155c5c70cde0ab442889e3055610dc97789f08557137c31681f106420ab4427884d053219b432182ab0fb61d1c3e787b31146059c88c93f513e10aae8e0862d0b7607c419082990cda190c3318661091612342a885691e9a04c40bf82ab22921cc438c9169042a48545ab502f855a501c321862b205e455448092658302254a4b1c2ad1226286a1f5c2ad06020ac41f586770d4e0be4a0390871cfe258c19882ad210e501c31482990c86254c5038a15257a18e42e587ef0e6a1e7c8a9c2a9203619824b1c2ad210e501c31486430a2e403c3f7879f12c5421e191895287d70fac31682ad12a54076287901c86db0eac1b643778b920dda29ec6450a7928b62db8a2c888b0a742224ca18b7e421a307c6a30c1d30d60ba8c348fc7059c4b646bf80b610ca1f5c2ad07d6286c15682b10d7e3dbc7b6940705f21f8c8a98a068fc70fa409a8ca08d7f244c21d8637055a0a64356849d280e11541b39153142a49944a98a070642171c15587390fc64b9c9a5855128161afc8d693a4a4cb0ab44805153855a501c321902f0abe454c704502f855a28523d0c05b0af918062df908703021e821f5c3eb280a46ac93243eb8c020ab41f589d292270cbc46ec5cf1dad0fae1568a1b0b9a19bc32b85e50a220c0415886ad0876127496e86370c4e1154150817b026216c41f584fe8c03501435386ad270a4f643008635205d1806a0582ad280e0a6446e8a1512a6180450348dd92262374399934aa8170ab450753d98b9a0cbc76b502f887612748175385863e4b72332c7350f3e0aa49c286649f9f40247e793c4a79f0a649e790088c1f4f6433f860f0c12168c34c53d98b2a166c9ec54098b2a3e1aa03c2e912a5501615689d2a55f173c95753818ca24e02a01c581228d50060bb81bea7ff1a8c50953fd8b1617ba9fdc0af1e114fe603490dea7ef247c13b88eea0130a6480453f58a1a142c082810309524fce3588b7516d949961568a1aa3031ab47b64feb8a0e43148c34fb782024bf24b1c66112bf281c2af8a149023044c0a647d183ea0c1215fc65724c90ab615f8f0b066e0ab47db91bd13ee133c4f545ff8c6e4e72175c59b1dad0afe26f8337055a3d8c7db91bd1e16258a156c2bf055a1fe43a387fd1ff61fec2ff83370c860a6431b866d1dae171c17587d111f6458c4a642eb91ee458c4a442bf855a173c2ff8ed6855b0c04156895f1fd20ab417582990c860cdc8c0895f06461fec39d82bf1292204426093f312990bae156918112be0c8c14c8643066e1fec39d82bf129225347f582eaa303257c19186290ff61e7c32185cb102a460426189411dde0e04049905303160fec1e88f66a303257c19187e59e1625123c0c36107050af631c91b4855b0ac417c82ad27ea1fec32182990cda27844a8843709a60ba43168be11fb10ab622b93f527ee25443fc87470ff61e7c39d8735066e190c14c82e90c5a458c97382bd0576198c1d881c901f212543c087790dca0ab48c087e5020603929fbc68909be1aa49fa84cf05620be44a882e91d254fd678589eea5d710742dc85f2a427175c2f751498e6a0ab2481c4c1098a240a8a1c72d02b1414e31c8fb10702154482984549fd746f43fd879f2286)) (q (ReplayFast.packedGroup 6 0x4ce62da9338850301941404c17a8b205aa55ac0a10a1e144c60b943116ca0ecc1c183dd156a2c849398a98a86b169c2cb83f8a86302842878513156a0eec590838307ba50c49398ab8a8632c8404b8123184700ec8114ab5812e2ad25b0c12f16c1306e0a092b28dc31c4c3704c17812e3042609c4a908ca437a608c38517db167c2d384168ea30e8c3a84b618b4e143c2cb851307f20e0c02c942c967b3104a1a8c309643143c28983bb28612c666188c3f09ce30ea58acb21162a116c22e8b18962b30942328b1e9213439c04040a1971602845f68909156b169c2cf84129213306c6118c13156a03144844ab5956a2c5460b8035241a2cf405084df24f224264848b60956b308c60980351716028426f8f5b00c601ac55a943f0182020c36b87732492304486dc3b7285d308e5c580a117db13d46114bd78dca2dd25c5c60d0c421152484c5a70c42165c097812309760fec59e8909287e306c25489c492135194050447f806e00ec23f49059212240c48244b5896a27e242ec85d10c213044334aeb80be128a50fc6e51819242e25f8108896b143c2888a628143306c5758b3d0952169c31084b50a1e165c28a860d01424004343819502622e2c5b084e5121502862d3859728ea0fec55a8c1b15d62cf42548621096a143c28a80a1032a2e2c48584e516c204c45f682131206243a485ca5112ba060448540a18c1a188422a8aeb167a51d455a85a70b2e0fec60d84a9096a16a410591eb02622d8405e84e523d2436c42d88b5143e03eca2d8f5b287e2f5c05083c1238d51d660d8aeb167a12a42d38621096a04bc5b084e513c92bae575812915692baea398aeb1836048c5b084e524d23f545ba52e589ca4b92a39c03524194f3e2888513279d51c60ec825f1ebd47be2af91eea8df083ca36c067017e0202a35c26d06a551a63ed865ea8cf0194040546589f6308a917c261245d518e1f28088a8c304fc0b5545f818a056a60bc4570a22144c22e8465182e49646084011813a004436e545d84560a22a2dcb3d01ba2c5401b9022a8b3043c7ad545793ce0604479514381f6030c8a1827ea8ab2f945cc82a717f9514e05b80c315c151462aa85531421513e01a803904e53d562f88f5528295136288851503b206eaa25c0b72893026ca22cfd5181b1bdc0ac4bcf976e2f3c606543ba8762852848cbfd170a2ef45568bf307ca083c2f69090a16f51145b24c2ba16e0ec41d78c2aa16f42dc61c5447874a0e8c61c544596a214dc5b942f385e60462a21c3e91db5046608c8a18a59f16a431192cea883050c0b54bcf848e2f3a9d9cca12766458a2bcc1e70af150fe55a83e5182550f65568bed07c62fcaa1cca9916aa083c5a654338b52165ca19543187e20e0aa17c5110a2611c41cd52cfa59e0c6a3e0c6150c46144428a82df0f82435a8f0d1e1169950b60978123204550ae0a59022a853009c0e6918a8bfb169c2cb85fca2331454289943e94e7165c306867e85e728541798a73200250b2539c95314ce50f42878a070a2224040c085731731213e28785110ae50bce28785110ae60bca3a1cb9b179e083c5644741828205aa179ca1528562854a18942f05621884288860d0e8250e45398be5173230e488c8bcd08aa0d9c07f81cd004e16d4507884f120228642ea827d03024ce417983ad0e85446613a8511142a1d04a1c86210c1a283c50c85d522324c6a3a0c6ad09be50bca188a150562167c2d384f909ea1d04a1484128e83144482f943914e62f945cc8c2f179a0744062890103021d02a1fc1171f4150f6287851114e6281aa1dc93104ee24028e4c6150c4605ac0a191c8a873143c5035429a8520a22a1bc12b026a408a539c55f0aa629caa1ac5ed179d50ce09a823ca86314542878195285f400450a942d8d4e50ae2878511140e283c2a9901ca8531854311826104be0b72a13c6150c4213e423c54258a1e145411381df0321417e5b9905f16a9508e2f1839923755086287843b0c72429a7dfc3c11f7d507e491827711e550764a388f513ee27ec492871d13e54bde7378e19041e32c21a0c43b0c6e429a0dcc3410cb60a6c809811125ee06e2779d3ab1de549be2ca926ea837179c1e584168bc317843289356a5f30edc1e0840c840f3dfc9e793fa837303b41a092f9040a081c0dc9025057d464601b803b0905290630c9190947f10ac1fb4a3d8cb60a743134a399472290451f8a3d0b7a175c99c4fc188063f02a0cc2b703414a5e01d9296919f0f2c1ba93d2917722ec26788cea82f173c34350058ff61cd414a83210c66162e0c082ae84ab03ec8c5424f84aa162c12745dd8bba40129b1c32503e20ce42fcc5df0bf14c261a293089ebb0f2c9b147cd9ec63d743e653cf876a0e6a326c64d279d434e28886570732178c15f86270a9e03b48dc474587ae02ac20b45fd811a0fea2bcc5110a1e15e22fcc7450bf217f486945f99e9e17e43a2519f866e467aa0ac5b70cf1504e2e386aea56b244c3575005866a40240cd900504a141be0f18190840b0a7c102831c931b19f483785f0879f0f3c95a411982322632794c5c90af92c3e794854f161e1522a08cfad0fa1503e2af855514114bbe82c92ee9e1b1904786540d82e608228cac63f2329502e73285191bf54e3e066825f271d3cf679e8f7ea80f0ce419d8972a087155482154058436) (ReplayFast.packedGroup 6 0x6aea398af915e62a3457291f70762009432e8f36814702840c983bb0c1a144c28a8287006e008c03191190a1e0e0c1ee8b21010e055c2cb8097016e50dc811868723d64f7c903819501e2115c0518411009e10b4882806103564acc16a81eb05121abc1a68be7117627e20d5c5150a1e47ac0ca924f0e86076c0d586a5283a2f9c45dc8bb187d1d0e30a859f0b52188c16e827303ca1a943a18bb7179e31045cd8fc511a5104651780b7005a104495186d10d9a1b147ea80fd146e4acc1658c09246a2ec2051c0370b3e07045bd896f00c20b5406c80a2882328bc5638abf153a03f42778a46850f02840c983bb0a1e144c1c18b210b52145414380970822065480a94371ca9104604380b70a2202848ed8ee9097610448ee8b21145e25c45638abf15222ae454e84ef08be291e0e786c692e302845908a2f010e02dc287851307760e0c1ee806525461b4436686c51faa25bc122809a850f1444050819323b63ba459080870a1e14544b8947302560a1c51cd1eb032925c604380a1164214448ed8ee9097628e42878971050e40548114971810e02f4012851101420eec8ed8ee923ba143c289838307ba2c8428a8035019e008c0308063038225c251cca8d157e2a4455c947309de117c2138a949463030c05e8aa492e310442bbd18b0d823f2c04184ef157d12eea238c25076230a2208c0fd01ea2c7a143ca2f23ba2be45798ad9151a2b3457683b101fa13bc0e780bd08be1b1a0c9c087014247646158a39032615dc4888a31050e2bcc56c84bb08210a1e04380a10aee167c2d3897101fa03d458f8037050d25c604380a11472064c2bb8911185647642cf85a712e2291c5bd8039050d291e0508a390326291c016808723b2462a523c027145e04a45964a31810e15dc48880a11472064c61591d915f230e45cc802d01fa009c0ad86f70df63f54362896f048a0272208c0fd004e28c2143c411050d29160198031175525967f489fa8aef15dc050803514960a1a426c62b109915de0508a39032615dc4b24a3980be015c14341938a1e14540c94965810e244451b8c2b23b202844b28af915ca2b640ea8027231612ee019802b09762bb24b2c08712ca28de07e80fb17bd2596043891118564764050859f0b4e143c2cb851312e2259409483f9070610461d984109463073c8c54a2f804e009454e49718db2021a4b7c1c11ebe2dea4b2c02d168e2cd459681d5004e462a488c0c5240915de0508577121b167c2d3840c8f1f143c3c7945113911e3e2878511145e28c42af8a28850f143c2cb8513050d15de01a84bb8a1e165c28983b3050f0e0c9ee8f5a810f028451b8087109e12ec2bb82870766101452745778aee292c5274577806a04bca3980cb0b52145428984fb0f1e05aa143c2870a2a00d40658131025e47ac28781950a22144c2bb8a4f00c213ec0f5802302d6472405481be8aef0a1c28a8035089e04c409791eb0a1e065430692cf0b2e1a1c289839d077615dc357945509be509c011946500c62c548488a4514923fa42aa8a46850f04c430685970d0e24341438a4e921b13ec3574287826200d4065812f23d61454289805f050e217605680228aef30ac2bb8c3917ca2ff46148c2f179a2b1c07f81d10066031c10883e51db51e3e80b80228aef14444b291ef12e112ee4278087146e2ad405085970c1a2d8409881231f4204bc27d8687285a308c42e442781ba1e3a1bdc13125b9021e55a80a115aa143c2898087077e0e0c01a85a70b2e14541bd907d07f10dee289850f010e113c5b583bf07060f742888b21080a40b42bc8a990aee2d945ac8b551472070401983a301fe2c62043c03506f60eec06784272252113c5b58511080a109ca3890b718762d345b9850f16b219740438a6b030225ba213cb210b52165c61d823d28722dcc28884050776033c2d38621089e51cc0438b2909762d6478f90b7121a12a45b7437b96e630ec5a681cf004e00d42d485970a2214545b383af089e2dac1bd8b5520be3c9c06384271a022c047ad806b287208f44888b5103b6480a5a8c50f0b2e144c85b83b327ba0e0a213c0c7089e2dac01a876d09da109c7ad83e500d62a621bdc0350a2614545b3837b01822d421bdcc3b28e2033401a85150a260dec5a8d07d15310dee5a88031089e2dac5b98b67075e2d340e7802706f63e4c3bf906f16b213b4371506f96e62d345a8802706f605bc0f2806107662d9490e82b105ed0dee2278b6b01fe2d640f28061076642dc1bd851107ca272a793cb5916e619747934c3b94ce2d645b98c3b0a1e1454227947316d6197479390a9284a04da793d05f142130ee533850f0a2a30ec105819498772d642278086963302fc76d40878a1e144c1dd838307ba2c8454c8b6b28e62ca403380870da21df437184e116dd28de55a8a3716ed2bee369877e9473143c28a820b20de50e251bc0a1089e213c51b8a3892e314444b88964949f169c28785970a2650fa51cc4fd18822c6425a4a378142143c2cb851307762c841c191050c2a188457d840508f214440508ee907763c9c28785130706167c2d38417222e519458a8a39146e27e42608a4e947318542cf869901420eec79384190a1e28e461d84e1187d519609f80f090bb144401a803915da2be456e853710b9516e30a862102d604fc241543f870604bc1fc54318bb2)))) (q (q (q (ReplayFast.packedGroup 6 0x1aec3a38295228e16141824b938c5228425c5c32d23812dee2768ddc96df0aac44f4b6b85a2189a5b0d1f302d52d6607e84ef02b52d561d4800896a3119493c4b47819a40fc1e5826485bb009416e4b418dbe1d9404c800f07112cfe01280c10d852cd61d38029018a03ec3604b2d80ba016c2bd41b18bd6195c1cc854f27f606c47b24b2987824472590c0bd25012c7e1d383af1d610aee3cf873b0c860ba49f782bb0aa24cb258dc0730fed2c662dd81ef04ee085211ec0f501f632fa047c5d103fa023c11e4b15828e4aca584c02721352c0607c80e495f7080c056807c813f04a40978d64801b093489e800d013d2bd601b806095e702ec04e421983e208648044aef80520f8c1d390468b4b16542d2824095db3eb476e4ae599f63abc1268e3e95c316dc56ec33521092b6672b8c97042637ea34cc5950d3117760fa85dc95ab0f9472f4ad1852a4352566c3230bf30ce40fa85f8957f0a4c5464ab98bae17c255ac5d70b6e4662558c4f51d652ab675d83e9196d0aa6174829305512a8626793c095230f2c1fd4a8d8a0e3f6a533c2111bed293e31585d52085292624486410cc5291e1f192a2948736746ef85191b9d28c6057852925b5242603280b512124382384cca10642401a1b6c039006a16bc2d18272810b02fc1078c570e121c143ae86d106da003c042478187661e0212fc25f0519060e1538182943b009401691ec92d3092413f474381ea4792311c44908a2189a30dc6551df515e62af85d70b7a18f47c487fd2576431c7fd918485cb0b241728579025e2c022bcc2e5059204bc30d8b67017615e230dc2c905ca04bc0948b290e6e2b54034861b0592011c9e7845721da2dba30dc2e5025e0b240948b290e6e2b54034804716ca304c5b745798e6e2b52172c2e5145d0bce098868685cb28743a180bf016a030416480b30c2a188c2bc8b6715de2f14a3882f303ca510417282fc85e71854311860d12d2186c28883b706c6115c3a180c10af230b405f8bc5016a2bbca388bad163628745ed87c1056e03041648b67016a2bbc02380b30c2a05ac0a1813b01d230149118b410dce0bcc06e806721be1bc42679209020d25a64868579810e15e43a180bf016a2b842028bc316122f24232862187d248922bcc743016a02cc50e86210af2101401d93cf15ea2b3422b8047182e2b4440ec06721d915e61e0881d148607942bc803900c115e62bc89691461290e40e85790f8251345238a3195f22bb429b8adc903b15e41e08a3114862074523c3c128b6128a40ec7c1010e143c2888acd15f22b7457282b7103a267c28c8fc903be2b62521c16b03ca169c9fd828c92d305ac0f2896905f918863a180bf016a0b2456a8b55080a0b242bc9471216e2dcc5b280351602021c1b386150c42143c2888b6f0906119452191e103be3efa50ec743017e02d406082c9010e0d9c2d385970a2228bc5248a4709ee4f3c5808ad516aa2d945b7857928e211941f490b707f62872523c0c10592291a524ca470c2a188427b92a515a9291e5b384f9186129162d3859707f528be043836717151ffe22e84268e871d0c55c803b15220b2454c8047010e0d9c31085110a2618340918a9508aa0edc7ad8ac30736018c25487fe92230d744b84743952228bc608808706ba2a44a398a9501ba25c2164c04b010e02f405b8743122247e4546857928e22b1c550840515720d7429b82c9152251cc54a80dd148a0e3420a91de948b101455c8a2f88ca2b0a164c0bd122202dc5468035241a244405e8743016e2a34a388aa123f215e45638405157214dc01a80870c2a18842d486230a1e144454a8a2f155a0c6c4d783031562052c16484791f7e077c4648519153928be48880bd0e8602dc5469471154247e42bc8ac7080a2ae429b80870a1e1444a128a9d0a3227fa488ca2f0e6e244251bc45d01c901260b7804b00921c4c38387970342485c174856c945f1cdc5178bec946300e4a2691290f8125c6023804b12e128be04387430af202dc39b8af90a2a143c8548ad90a3202cc1da803b010e0d9c310860d145e50bc22a4a2f82ae143c56691290f822b94a268add056e22148e1814c8af30f0c2bc4971a51e039245dc4e50952119485880e48e8728c4a298737806a01ac7ad40a18186058a043c0a1089e021a396c3a11f251a962728c2c8aef1be40ae44bb8a1e14545cf90a916f51046066922e85bb4ac4360428783d23e420d5c6330e6d064e1d684231f861252043c84f010d028e0b1872d04fd021e04380a10c2a1884311819307762c84143803701461a940d580b3018602f40308a8d154a1014a3881e508220b720d5c0a103262c841dd82870d4a0ac405185130a2a00dc01180630a1e0e0c1ee80870356013407e8a3715e62afc53382cb080a020c5c98bb1216a1b440b7935a835702840c98b2107760a1c35280a30a26145401b802300c6143c1c183dd010e06ac25d947328b22be45798a8d01e20ec4277808308ae2bec24a44bb8a26145405080370046018c28783bb07060f7459080872046033c20280610976070428787431e6a28bc2bb8033184a2cfc55c84ef25311d0e30a862305ba299c5178a450aed1a962898515006e008c90380ef0156408a0d5c03701422c840d59207285603ba0d5c03701422c8430a862105620b1c16a81ab20461014208c4790591) (ReplayFast.packedGroup 6 0x3112659c4e5196547be1258908a3db23dc13b8926a3cb511404c51e39082155c42251db828e03ba8ecc8f504ee249264ec4e51939472606790c6a387034c21951a38d5e1ab495b8ed6a3330374888519382ce46162548894a2f70edc23884a2a2d300a482351558296103a712d2e12272302270fc2491211368e01980311b45387670f8e1d03a607147124e1d9c3e38740e48e4c9c3f071c0ea81d11c3d452e71381c51c9d452616380f2a20f441c04a512181f650a2882c1d526c924462328910a0f741ec01150ed8c6a171c9878ffc9d6f14242ab8c40802309240084b6b88da2daa65fc1310d0532b665f83e507c232b265fceb707d232c2643c3a715dd2b6656c8c87197d43861ba8022a18f0eec2194aed95da0c2285ac557232942c606b90aea153170c9b14fbf806a3efa84dc1df044e0a3a3c4c4c70f1a1e243ac86ef06d6003c084509182e6063a841c3ad084d1896308862508a941f644988a309a6225283ac52725a648da837c02f2592026400086b69fa703f47e9505b8a4e30d421d86268ed3033c01a90ae8daf1da436b504f817a4a64590804f1f99410e3339074a05b0f2c8a450178c4e401e6b285b08c97141c14a866d0c964c6474b4fe3803a0a820ddc17903753f1643c888f10de4ecc46048c786c63f141cd40a5a06e029402f84329163033403048af915e22c44634e078a4e45aa6c9c03700720b6a6b2c17b0541329601c81dd00c12eae07d8baa990305d40ca4a6783e24f52459cd6511652706218842f00c122c645888b4841b32944e0820d0426324a4e0ca6719092676109851911ed22fe6bd8d930bda3652459ce07041e328a457c8af117e133445948af89a2133c45749378b3a1654a27491d8052009c0128c80923324644e0899d066a24da48cc919123a0cec4bb491986720cdc48c4fdb8aa64eca7e2c02105413f0e0b384fe9e8318c41918f409f5f07448c54fad83ea0ce41834e978aa6328222cc6410f4e1e7c841853908b2197a715ce7d1d2e0acc715493f85d2190c33148db91b60c9449f4f9989a2134c52a4693836a1a4a49cc20d054e2362426c5db0bae24e23dcc1f925811e7632d86591dd11b2e123917a8d3f037407a83031f320562307c20f23f9041e03381068be302f43a1449183ca078411c4469816a443a214c0f90746117c24a435f8c7a133c345430586460c12185c30b0a2e0d7c49886a30c1e1a7c491435f8616137c2af862b0c7a175c78589230c6e0d7c48f931306ce2f9c99c8e092636031c3cd8ffb1db21f84806866101fe064a1afc5d70c7a0c2c26f85b5101a202c7c48921087612749eb845512520d9c4268be726724c6c07f81d127d50c2e234842906be24943dc84cd0d5a21c449085e709224b7c9c4924f123e245c48d83330b9a0f2c321829909c22f9c99d830a8923249478584bf12450c2e335855f0b6a18ac8c38feb0fc21f6c25787b70e8e4ff418544699e16248a214c35f124a1abc2148f451df6248430b84cd1de2248a214c931099e13449da435f8abe18ac28b835f125e1abc97789310af224521afc9250abe16d431585170a0e203440586371e16248c33587b90d5a10a424284910912123c490843b231a4dd44948573070a18fc2ea8c3d0a7230ec3d287a70f520a443ce87c70d96452c28e85ef0be20d7c063841d0396411a214c9251f5a1abc2af85b50c56145c7d789210c8212fc7868be7123e1f843ec83670b9a0f2c3db877507ea11a420c8429070a17bc82785d512513ebe4928fad0d5e157c9278333097e247c96e89131f5d3eb63dc84c1125d1ee628b87b92356247a3dcc9270abe16d433585070792130c49789131ede0cb448a88d1123632840f8879b0f724b142eb892920b224c234fc5e70c3641647a2869f122e24a47d689209f5f0cb446889152766246a7d6c92b0baa10dc320866b124e157c315850725de21c41a4891b05323fac3e7845b0f4a14e27c4c5d7201a4bb43fe4f5fa80e245c19b891a9e6f4a141f191209e5303740844f13939a09dc48f4011838a004277ac2b501d128de06e8a368d27178c8dd8395015e0d2c139820303fe008a30ec3390d25120e9a986da836703a477a926880eb19642f1935728460e6484581b303ba120c3a2861d204a0f5c82d84170786033c03a8f2922491d16845942303ba06cc1cc86590bc64d5c9af84791eca3efc20b448381da1d1481284828a8315047894f2784ee4afa1f5c66b07d53b7615b87429d67078417b4eb1934a0c8c4a04df7849630126eec0bf038a3f8ca364ad59bba0fa456a4ddd991e0f846464d65842208346414cbf994e083c7054c41a7de2f3e5e787d8987719c49d1431982220d2418c4c398a0e18cc14987ce985b0f047d74c2b81ee038a612c5bf25e91cb6019872c984703ec7984c17a8e210224b4c0b912d11d0e06e8742982302f4972475180661d42520c625148106ae2df81aa8e1307c43844a3d8a2a28f2326c3350c992f7e1908bde98130e7c9454afb87ae2bea602c0b72421110e22193d2919f110c46745918276468a10bc591042d2fb632b91928c0318cc3004be78c564f2a5efc63323c52f3e3169168979318ac8aa4bc38c7a47d25dbc02924812ec61e281e71f912eae0e8921495df0f8c00486d10106001c0078aee973714942a183628e5b03143964b999142222c192886a860b)) (q (ReplayFast.packedGroup 6 0x27e6e2809f1b961c9606e84a90f1101c63928070a84b46b415e8f3480e304a40385209874e371263fc02f18fd1ece2f38413081e0f4c995859b0b5e5092038c14d241213d424e87b30bce104c20783d32656166c2d78071284b00ec89185e70ce211442248f1721464eac14f817928d5508e6c585ed1b115076891932aa7cb05e4011537988760afa99ec57b0ae6078c9bc5209a41204d425186532345482635791c30d2e04d4588cb111dad1ece06892272412448c3d989130d5e1274995c5e70826490620783d307351ece3d98289265607642f4806f04e5482606892270d2e1a5492089130d5e12749ee8d112412104a396c0c502b61bec37e86c50e5a2c7a95dc029018a4cf265dc02f197548261e99208a4831a5c068922727c939b606180c51cd91f7e06187dea06f448c2f4834d206d09961328288a3ff02448ff5047a08e1f7a917c03b081d0f6618983d905420d3c09040a38186028a871d0291fd2438a7e8c0f51fa205628e9c6a3066244b63388695061a189a823c0c7248134460f3922e86e7345c1b9836b0a320d6c1ae8d051a223cd49554c73801244b46404c69805200bc07b8bb7208e0024360835b001e1b443ab808306e631e4639851925563cd46344e0183a6072c0e891b71c013cc60328f3128921be413b91d2995332ac2f68ca89db717b464f4e5f8bda3a1a667cf2b1cbe03dc9188dbf244e033c93a8cce9cbf00bc640c0290d8a1b441f49247001e411a109c087191a34c4313802f283a3b6c095820b1ca232041098df2997b4aec4fd4c5381f6397c6298d31197a0094928802d0d81397e0178e5f005203ec7ca4e5f805e03ec64680251f2933a693a8ce89aef32346bb91991cc134d66298d3124ea32f2694cc6d1b5a34246da93a3199a009407b83ab1a51158e647802f000e314c6998d350ac634c2647d3d51cbd108607d8ad5283a00a400490470da2003c2108083191d10860148420a83b323416e8d76a6b731b46d68d091e4a4d6c6d7512d8da244b26fcd1b71bf14ff67788120a7bf32040ca85150c4d384670889391d3931667088c591aad46de0e091b71c394f561d383af1cc537e60e681d51bf14cf61d3918aa55b366c49c8dc4989f377c6e78d9d21ca313a921c0291f2948c66d485ed1b8539f669f8e7d1d1e3a0c6ff8c9b005e03d410983ab039e02f4a2151cf9a7e3a3c7418dff193635fc01780f50756073c05e83e905b93a265ed820b043e08bc62b870108121d7c9188e88a25f3f8c0904c639eca16c2290c0fb1952318c6448c5701ba0adc2908700a20b0a9c4a58553129141ce1538fe912a138a601385190756473a694c6c500ca1b449234cbb806600c46944c7f806200b465d4c59804e490a627c2a725592c261d380c507c200241d384f107c244ba12ac41907ee439412a8b091a86315469d8d1907ca14642788a24961324740628419005e03d458483a715de014c63f8c9f0eba146499e8372961303d401780c51d0e37f41d78b0927a9095648e841907ee031487280fb04aa31641d38aef18ba313c28c84f119870f845124c59998631646ab802d1c51108607d907284ab00bc20c83f7018a108427882549c53441436892a89bdb37b476e8d6c9b0703147148d8309e20adc90c53d3989a2bbc68753b598d2366c0608aee98d72bbc1f08c6b06e631e42a990e8a50731c49418d66a26b10647928d171a1644d26cfc1cd03aa367a526ca4d03be4eb49434cd1a76a335466853a3805e4e8a9dac4191e4a31bc6e193d31b3236ec1f286d10a324ed266ac41907ee03dc6268d171a0a343c1f285191391334648e8419188a3c9402986c50eba1b4466a8cd127be2bbc63453dfa7be334663892a919a14f7e28c83e106e54f7601c81d900c144d66828d071a1e05bc28c83e1030e44d41b953d58dfa13c40ad53d398de4aa46674cd599aa4aa463c4d0b9a0a342c1538d0ca797032ca304c61a4d242f46304ff19fe249a22b1c3e3250a2bbc3688563276b1d641b953a3805a32e29b2c073029204829b1c24d12114a36032928ca6b703dc57745698ad2158c2ad8a6a9a9314646a448b1806a22c272fce6d0756397a9a9ce7708ba34da99dd33b017a0314647533b98da03046d74cd399d649cc64b4c499eca3c222fbc5f7199a02d46364c459892334c06080bb1889334e63a80b519a5312605e80c5016e3122996c4a9098d4c6e3538695029d39d62728e74a6334a4c626530f86a2054a97ac4f109ca39aa85dc3e108ca4892671c035019201823efd0bb0fbe338a623c88b066e228a2fbc0bd016e311a2fac89f0abe22620b4c16900c115fe2fb857f0be94bbe7b08572a5db13c473752e59ebe04627aac5b70c523d52969ccad11214b0695d92bf898a13044e252bb938e130c4f24a91952210ca861c5990b560fe2807d00f0c5e430a95bcf1311dd4ac613b892ca54b203c13b8808a51717949ab50e38ce20404871938725162bb4475829911c14a2e13b928b122e0a6448d528fa5162bb647588ef11a223f40fa8aeca51709dc789891b125a07c457652418172334a917c57b0bc2018290bc3f1246d483601d83b300c1108620d8421138d35460638d5118ba08449064ec989ca3b22906d46318b94826955840ea40f3644657860f1c2d481606180c71bbd480e16580f2a3f3145c3c051f7816605628fac0b9017e) (ReplayFast.packedGroup 6 0xc4c0808291225e4dc4144886f15aa21ce8148fe9251d21be48f89d112f62694570894090d318e422787b3a82614ca3c4d41f0f1209dc25f88ee8f1312fc48f45679a264c6465c44dd89ba232c2ab88c88ac30e8458f45598ac2159c2ac8a6a8e3b21cc443887b10d222142a987088dff10dc75b469f8d3e3a046aa82b71c611a7e34f8d3f056634aa34fc2b50572388a1efc8a707be22d226ec55f11990f7e26188c484f31a9431382a102f213946ac8e8d1b1e3b7471b426793f221e4447888310de0f7c4604243897e131445e423b8476340a115d24d0c4e475c82f41a98ae6367c2b48dc2831303d407d8d3e830701a48f2409f8a26402a048cdbf189e371a038c071149647cc78f82f924aa4ccc04886af093a13d404f932a82db157c8f8409f869a4b7c90040918caa19c431b86a3094610ec09a8ed72346165c1604071825201c488b808d0122024c1ee844f0ce21a240c4816d09be127427a84a10d46338c0e085e707963fb48ac840d0b3a04d4228809f04ce4c5c96f814f26360a241a488c704560e5496b81a9161e090c0c18d331a063564254941e84870a241218fe9205209e411484dd1a5909e66f990731c85099e35185e719c6070427a84df0d1248041a68f8104f208ac9008f8119c6070435184f509be1a245cc8267194a46b434f86ff09ba34e237fc0f504521bfc1d78e9c84cf3e041a681c109ea137c34482670486078c34fc1831a9509e6900938f04c209e226ec0fb09ba41cc7f48d1d10924aea26ecb091a8d09e65cc82431c5636148818ea48487090c69c84dd01f61bfa121c2291b0639ea04fc071089e06240b686a30bce04d422891590b660f2c27a840d1fda128467181c1093a137c88b808d01260f743388689048609e404f931725be053c98d8349118e0e5496b81a9161e4aac2a8869f1b7e36746e389391b5d1a7e38e902923da3fa48078db90d3e343238ecdad1b52342434fc3a705c5027e227818902da13d403883dd0126137c351813524023e0404f42678ce209ac9998695118d027e5cc809f2412371a121c1e705123c947c08ef90662027e5cc809f1a190626038808d012605340b6849d09ea12840c487b282db05b40384229818a00bc07a929b0485088e44c81ad90d621d4450871d10e106267ae828882db1abc31b81351a9d01c6094822300e2032491390cb089e08a40b6868912261abc26f822b0bce10f42508ce30382032403580350ce204d42288f5b031241940c18d031a7e347c6a587891ab1060e26f802f01ea056c37b86fb0f22060c01486c5075606b465285730a6a099c6bf8d9b1d19099e07a815b0dee1e44385823b1dba366c71b423b9ae643a46b741ad9b22366c763418389be36246cd8ab082db01c406492272196244c35782230452128424e844f090a114486589130bce19c435784df19c60704344822b026a00d40358f5b031208ec2069065087a082c13381ad03d615cc1ca802302da060c67f8d3b1a8212a41f089c4830703ec0ad86f90e062c2468e81831a8d06b62f38671006a01ac7ad81890476103434f834d1f023dfc0d6901f118e18ec43a88991142224c44f889510fa18c414984371fd5099e2f38671006a338c0358f5b031208ec206906503821abc26f820b01921a2401780f502b61bdc37c86fd0f221c0c94d8267194a15cc1ca802302da2dd47428d9b1af92dd66c181831bd9099e0e086af09be19c401a85e700d63d6c0c4820b03d6099c34f4a299cbe390a34fc06b0ce248049b992df2636231c1ca81a925ad099e07a802f02b61bf494d86fb048a099c5148027000238146b6869f1c1928a636280a3191d08ae06180c51af239ac25484d90f222dd2114c0712196244c11186af0942338c0e0849d09be0324913844f0ce208a468893dd04560a0c8729333240211449b992df2636231c65d8d0b1452358407d877300523e541d5839f1d7d28a665d8d8d1b461cb407d8d231a32350c69d8d3d0a6e14641f08a289b4700a40138d1c9b1b03d43968029004e37b46fe4d0ba66608ac11481c10ce21a240628d611a16347c6ad91051a9535866ff8e831c463a247474d0b818a057437b870b0f22342c71b8e151d8e3af429b90e89a17136426d84a908ca36323b9ceb51d364414707422382521dcc03890cb12261abc2508ce309be0324913806b006a113c338843d0bce114422481351eb609e40c482231b3a36fc9ec8d691b8e1e2615384a91289088e2f390cb0ce200d4671806b1eb6062411d840d20ca070463180350d12088c2b983951e2e008c14f878898c7343c68583e112811e263c48dbb1b82358c1d383e10e491e2617183a708361e246e242239e4a48c41718910831308d4111818918c5244668485ed1a2d0b8e01782e284f3137c4888daf27b235a413c84a9124602bc44a49118096031c20f8dad1a1236cc3928d608ee704a403890cb12261abc2508ce30506179c90092df26e6032468893dd2666113c9138f25045608a40e0849d09be00d4338868926361144463840d1eca05b448887731b9e344c6df8ddf1bae369401480f7056e48723b9cda3226a0b8c6dd8dc1217636f2171c0f705c61e546e5802900a61dcc1f084229b9737446b38d9b89521362171c0f725360b8c6cd49119e4a137c6e58dcf1a264f646b48dd701ba24426e5d135083e027c3c4ceb113a1))) (q (q (ReplayFast.packedGroup 6 0x1c2c11d8c9b23d235fa11dc23b23d2316c64190e919110b3e55282cf009e03d407d8c551a8233fc5848a22859f2a941fb8827074e106c16780a3814626944a0908513a1209e552882714462bbc1148c54944734ec94a8c9892df390c5778c8a904f2a941fb877115aa209c21042cf9aee34c20ddcaa50376473c0c4815b0df23f2c1b182cf069244b428884dd185d0b3e1fb8a2d123a0ccc19888c104160b3c3e043639c0237e2167cc8f0ab2481a0ddcaa50d2a19c446681bb068e44b41868511010e307c4b7836315de0f848ee8ac71c522a720ddc8cd07ee28b448e8695066619c419888c1041650cc3138939118e070470e82cf037524e664783a708360b8c8279422919b03d407d8d2d0bda350a463caa50f8228a45778edb19151f06552872d0ee3028c8c5882310264214424472d954a158c21042e39952323213cc20d00e2027c27a844f07ee112422886950d2e1a8c250831d0ce20bb431382e302560c4c11c85d300f60dcc2be8f0f1f16015c1ec817b1e16102413690e304f10dce11c8a6b07ee231479283730a6714cc6ef43739e5608e463192310bda00bc66a92ad190231e2171c31d013e13d410682ed089e112422884a1093a01c421e8137225a0b8a176c5110ae6417a171c4f514d60fdc34a86a309be1a24198820b0a420dcc2be85731e1e3e2c0e083950e4a0e9c17182ed18de37045848d6285db03dc6268d1519fa341c68283e5095205bc3b882ed14450b8e1d38aef05c631ba392cd6718e237448cc8d0e85c70b8c9e9437394d63c941b94521a7b235a463a91991a250dce795891d2462244466a802f06e50836038809f09ea113c22484510d2a1a8c250849d09be0c7486e820d11821c9449c8520847b03d407d823d1a7649b462a4521a1ba247434a86970ce204dc198820b045a1cb48e78189265603343e093dd069e231c65d8521017a47a40ad8d91119a1bea290cc5b19061484657472d8e5a0704587c8b126551cb606290dd0d2a1a5c338932b019a4f743e0834f118e158465d872d01ea03ec69d8c551a8233fc584c01322211f0613092cb0f820d4a106c671068e0a24194813723d60832392c44f063a027c25090dd09ea3c94224845100e223040d48725082231145108c751b7e344c6e780f714870fa46394a21a7463342392c45108920c7404f84a121ba230403884f5089e0fdc351849d09be10f409b833104161c949ec8d6918ea373c52184a907d22882392c1a921ba3c9448e86950e4a4cac06693dd156233541b98031005e341a558cdbb1b8636646a48c6e86e71b047e5875725060f84577837318d231ba392c41f018231c46268c770e4a317a552c0c3267529ae99d80c7017e31d249cc411265523362b485590d89027e18e809f04e21abc0958ed7234616542cd865325f2128a434d20f0bda4bd238ec01f024114ce6e38dcf18ea26746ce427184e2493c931427180e2113c0a791230ae60fdc357891304e21c742b984dd04aa225a138c2890bd21a8432982711f4a128a12ac4f109ca3b1a04fc31d00e219c434a86af04aa027c2b9937925c509e656a8c6d24e6333212ac637065a3b5c09b8597089208361898626813f1abc48986370d2a0c7403886710892113c8be891d1182027c09592dd1dae165c31382551652489c02d80b3019e14cc9b8834f037a387463f827910d2507c8ec84e5097e083447748699a6a03d443488cb9cc633a464a4869a41e156462986c11c86494464e4533866644bc1a682cf1c3a09e4299856790e209dc435453389ba39d47e242798a66099ea0f91d9097e4ada12ac6710d2a11243578637013e04ac76b85970c4e4b74038844f123a244c18e826702924dc41a78c4505120a8406d801902f238740f58c7f00c20e7413c825510d109e6144856684cf1abc04f812b1dae166c8be8697024201cc209409f889e112435789130c6e1a5418e8071026e19f404f8267029a4dc41a78279019e22d213cc67107ee159c46491d909e2030c13c48c987ee2b5497a89c68acf159c46285ed148647b2462cf2b26764d6c6d4426780e20c7434a86af0c6e244c224844f026e19f404f88c122fa1a5c338826724c622d48c8922b0166033c81183ff0c4e16c40bd82a105620d341678e1d118a1374464874318ba355c93a8cc49193319466492751b15231629984dd283e35ac2548de691834ccc78b88bd82f20b3c150426780e2113c35783f7063a1a5431b8913089204dc33e809f066619c438e84dd112e39b427882671b2232bc6ad82b10be11c7626e85679e4a36d46e98c791a2e4814667426784ce13c413c409f866619c413a828904c20d3477c825d013e4ccc2b383c101b22a422b3c56709ba099c20783b72556115c2788d911ab6433c67a45678ace137438e8dc3056e369a45ac3c11521229e20783b7265521e60438239154a2ef45e6899d16fd21a60c48f948a6734a46d4431d80e218e47778869224621e427a84a10d46113c872853320ca3c142bd85950b3616742d981dd0aea1a847d9826b0c32221c18e831582560c52443c88315aa40a4442c4c3283d220e48f89d112f6269456e894090f705f47b2487990d2493c35792e31e9921a677786390a1e01c433886970d2a21a427a86a30892113c313853320ca0a442cd91d31f6604dc080831310f20d349c3828910e721cc56a889090f3) (ReplayFast.packedGroup 6 0x8ac10980a309be00242f681630df23f2c6a8802f25760b8c74e821107ca4202004d123284a3874115821301460fdc35184df27aa2b544e880db0222056c75886fb0012394206dd12301b63c2c2f3932b16360484299903e81b7016c06d928700e646949fe422b814623147928233045600bc689409189ea38741fb86a309be0b6c0a7843d04e2024413c869f11022224261887e84f3084c49c880310024852138c14f0146387416d88c51e4a08ac9ec869f220635a2115c911005e08aa11dd12303be2c3a0d6c3f70a5646d42ca859b0b3a16cc350938d0c3206b41358887062a4e7a0d6c1df26020a220cbc175000e06b4138812b0d5e468c489865315d6065a0d6c44f000e05d489181a91ffa1aba0d4c3c51f1d06267fe83c5267905d6227800700e219c434b869508a211240c484df093a13d425081a91e6a40549ef820b035a04dc8f5862702ea44041ec91a70382077c0f1801f00c601cc1cd80a318fe027c119821302c61be437d8fcb0d8a020401482e28467028c462822b0112377a115d231122217b407b8c791902374a0d6c671000e1a54228844900e2113c0c484f5094206a49ef820b07ee1a8c51690151e6a137c34b83330256089c1108233065206b486b82e10b6205d47b241ad8ce208ac9268627010e475c60f8b9f0052084c3e088c717b506a635186950d2e19c4287862702ea06a409b8313249a0d341a781ad0a46078c2bd807b0bc20f620d6c6710d2a143c313831302020a441fb8a4d236a21ca0d4c6710d2a143c3138175225a0cc411082332616178485141898d2a19c40b692b527bd05b634a86710a1e189c0ba86af1226171c97d40a3954a29aa04fc5590ac23afc1cf8eb48123084c5528563191e10840488e46811305b44b38a02800f001c04491bf05f102260388007089e19c417c8f9f24aa0d341a790e5011208e404f859710f23b5c0d691ec8113001c92a8a4b23e63c7c9998071089e439417c8343069a3e7c33880890d460cc4a19809f88a211241604089a4aa3e7c17c91f314961abc2518637122619f421d82c1116a417c46491d904aa21a4352400780e20c7404f84df09ea028c8918573000e113c1fb8189011208e41b991a522e23ddc11e8451037e08340d48e7d0d3e106c3b983e912f5022604f80a303123e1403884f5089e001c18e91230d46137c1948089025601c41fb91230ae6053c7c08451041a08ec26e8891195e0fa475a423b8ae624e42b3809081130ca41fb8573118a022409582771f0224bc442891e831301c404f84f5089e0fdc48e8007063a028c89185730d46137c0c4823906e608f42288aa5041a06a473e87710ee622cc0b188f7100e23bc37e83691f2508362b982ce83532a9448e81a9041a28a46438c9e841b2a940ad86f91f9608e448e823b1aa208a470841a9954a17b411d4189889e001c18e80a3224615cc04f86a309ea137c03883310416022410981890256053c26e8d9123d232ba0c4c12b00e20c7404f84f50146448c003844f0d460cc410580890ae6137c0a7893908a20b3c1098aa5012217b462c8803257502461098aa50e5a25ba044c57314d606a44628f2502561c9429085ed246231e466a8a42800f01c418e809f093a13d425086a30146113c1068091224615cc26f8279041604ac00381891cfa1dcc20d80bd02b61be47e583e90111106e6518c83220a32ba003d32f041624748918573283a033445893dd038249941cd835b000e03d407d8c551a3234ec6a48d42800f03142b9815b0df21bec7e580070ab20e9c20d80891955001e3628031005e001c6288f371a4d09e6038831d013e127427a84a10d46028c22783f70ce20a242e985e90d42185430c8279283908f607a80fb18aa346469d8d43133a34e2106d123029e04dc11e820c8123027c27a80a32246128424e8091047a0444299853f265514ce0958f76847b3b947c082888123113c18e80a3224615cc04f84f51e4a06a403883f70d46128426f823d025614cc2d285750122082c516891d14422ac406688b119aa4f7414193b5226a00bc2b486c50d821b0c3b687570e26108c63583e518e115a620f88828a67448c2b983f70ce20a242e985e90d42186430a85330ae60a240d48a2104f300d49c7826504b621ea11ed1230d46128427a849d00e2053c09b820d86624cac03bc0cd11620a0c058801f00ee0e6c93241bb9eca1032051c09f0d46128427a849d09be0c7403886710d2e1a542288449089e24741fb8a2d041a09e455281bb020204ac11c85d3014615f42b98f0f1f16015c0e085111e2e01ec148831307b205ec14e840918fe09b4409823d02c61bec2b486c4902708e43b888b320523fa457647719ca637d48398e468ad3106c44140a3825608e4080867101460d1c18981150c4e3d6c95288788147084c19986711182028c167ce010ad20d8c7264213919a0622051c239154a0fdc516891d042639f43b9823b11661dc4051836911ed08ee64785632315084e55283f7145a084c11d82cf191e106c05142cf84722a941fb8a2d123a1dc456a88ee842728a41d38aef0426327a11dc2390476323c2ac83a71c2108ee552891d2316204c41e8bdf1045084e2f68ad50ac6084c7148aef18f906ee55286a307ee28b448e833309be04dc0dd857d0ae63c3c7c581c10a2214d48e9912d04160b3c0c4815b0dee)) (q (ReplayFast.packedGroup 6 0x10c420880770d36137c15e903b10b20d4a218c7df026e001c77d865505f20254785844f0c32182492b869920b2229c93184df086209147c6833104160af410684dd1cf23a548a18dea88630d4c81d8431080a22b42b383150d3d10c62b3885e862b216c7324255947e204a04ac7df089e001c77d861524ae1a6482c8671222a02543fb83150512140c15e843110aa04a4117821f04a9215609b81491102022465b92751d7510c6095922d043a0956914814c812b001c92b8349222a113c77d86550c12179c82c8255078a215459681a90ae64cf41b9809510de0cc44528ad910f1095600387df0d32416412a926309be10c47b68f6f025622d2218c255000e498c218842b09be0f0492b8efb0caa0d2488a87df089e179c34c90591156025409482bd116b05340448405115b37ac73c8ecf1abe365476180c316a122ae17c844f115a052409b8331057a022445548b398f60fa46ea48ad829a04ac43788a5155a022415e90cc84ab001c77d87df1e16113c30485e720b2140c2b484a325f2166c1e5867f1ffe0224960825513f522ae6f58cb7155a36543e792988fbf113c003925720b2494c3ef812f07ee4b4a41ec4dd107a36542548ece9153077c80a8c2c8d3303c478080f28d0b1a0c34286090d31229e2818242914b329c1f48e9e911b3db40444889878a4c2c2b9488781ea3cc2442cc6d1b2e36b46d5899d1b69220e49184c3125d1fde1e28f04812b432c3fb809480ef498c03b4859848a137442c4077a0b201dc92b4881811233ea43fc0bd010521ee774941a8823104413090b306a648b484f4077914e0984144910b00ed0bb605f80c11cdd08fe11f8239069e06347a58fb305d91f7e9298143114d17de3ef85f690f33fa447f4877a12216c2439c365066121b604485d290d33ffc26e4863816e02f4625485f9cca334c42dc3e9192d08ee11d89d08237046c14f802290b333ec6ca8deb1c82357a42ac3c50af6078c953483d90da21dc44688b71fb622e20dbc177036d209e37b86f91faa3f2c85e8b2118951f063e08e789027498c403c44f07ed1f7e06191f48f9f03d407d8d448f83388429b8e668f6716549f347738fbe411a3b8c1c71c591cb646189f88e4b23d419389468d8b1a8442c84bf10bd1a9625f890e8d43215443184c310b505ee45e82a102f609b234fc8ab0aae22a234dc2890d360cc22f6c5ed195a2c822f6cc97196e17b4658462189e2462a2e9c941139226949d988ee8b5349cc67545a5a81639e22bac3c108650f7e6658f3118cd090e1ef8243115a130445245699e3236da2b1cc8b24e633821fcd1d920521304a0f43d1879617341fc401181ee0042036c06d012901f61e8807c8ac3139490745598b2e169c1fa409f879a438404f4533a34a41ea008c2b70021148e12e828c8a4309847844421916a0fda20dc22d1e710d8e1b18e011be2073c72643d981f62eda1b9c5cb26150da60f388b086cb0f2c97842418b2e16a4120434f8b3641c211fc595047d0c7631687cf28d10c661a48152844308848334315a216128a189c5d107f10c2e0f8917482db05b447e42798b6a18ac8bf918683130c2c493416d91c20aac475416ba56223f2003c00709f205ac52582f916c2128c1a7924e82d706240b6800709f209e434b816b0d5e035c0658b1084f3493c13c42eda4960482171c63922610b3e2f4826c84f3001c27c816d20d908ee25f89ee846b25644aa84c112ad08ce1a1909c84570f3482b421192760c9c47041bf846a4a820d6c59b26a9065e2db85b5140905b6003816509f21abc0b6849f032e32940c491c125dd065e00384f90d5e244c0b6937d051210ec3299191093e4a2431b86710312470476b831927be165c7d481eb237230ea0c4c131000d05b600384f90d5e128c0988ed70b2a166c97c40859c9635d48788ce08013292c04282f8800f002400382f90caa0b1c911409f80463d9c1b240098012001c338809f089e05b4a12933308a211240c4914082db0f140f1857d0c72450421d849d02d9027e00480070ce2448c2288449089e062404f80f08313127423986af122606249ef409f832e001a042c0ed09450026003844f035a00241e284512282127423887b31e1d00260d680072282127c115917b2702113c87286950d2e19c435789130422021407791db02960d441a4823325ba3b5c09b85972386188c04f81bf1fc6002404a80b301123b1c7478e171bbe13948904233800e08ac8bd9381089e43943578913035a1a5c34a8211010a03bc1a88289029645f48a08457026a022411988cb23b2507c659823b04e312fc939423b89ca33da119cdd318f218846ec40859226450424f84510ce20b541a68b6b0512165c2d380871dae454c09a913f15762eb45e28b8f185e0fa40424211a2f61064108915501dd084620c8913228211448bd93810ce20d345b582890b2e0bb476b8869026a0842115c1ad000e12748a041ada49e06b20dfc2d302f206fa108c8c904aa47620d6c00701e2065e96f80f282eb16dc8c7807081b74af498f8a6c8123274420e89fa80e318c4a0a4009806600c40168cdc800f001c00481e105fd007600e81208013001c0388485089e05d489181a9284a0b6c2288449032e127427a84a10d4606b411d80910256002434f808912fa26144c489831d8e356c3208465149d002689194251c3a) (q (ReplayFast.packedGroup 6 0x178c20b4265811e0f04121817b223a0f2c2188405080e02bc132828888634e6c0aa43739abe37ac30a8d9484cb48ac309841a84871abc04783c1223a03642918f6102f6090c3fb8fb1003a09847fc8407245a4b2a00ec135089e0072121c131011e0f0406c85231ec244741ee87f71f62090c130922d28ba113c5484243829a04b41b984310ac2090a0bdc08f078244741e5847102f619bc2e6832f051209947844441865e0a220bdc08f078211c4239846d223a0f2c25a817b05123c2422083310b321a6c3eb44418c161844311417b896a453404783c1223a110492786ab006e30b40ef847308e246a406c93dd0e2e0f74105822d01260874226922902f610c41b984e50e5912d604783c1223a0f2c220924f0d5600dc61681df08e611c48d480d927ba1c5c9fd82890416024c25a813f02f63bbc04444b5811e0f0488e83cb08e24fec144821d045a110492786ab006e30b40ef847323521c5c226922902560542226c60b188614b4044444188e2023c1e0911d0796148414484410ce23d1434b841a88831484144832908820d62221c33105060d62220c0ed27f60d567b583548843033c2ba43df9eca4cfa18ac75f0719090e1ef8cb684571bdc37c86e51f9643ac07242239f962c82110c0dd23bd04861e59264813f187c803408f8d3e023c288850f013e15cc59e409f811e021c1b3869f0782027c0998a4525a9027e5bb901d096a139461f408f826a023c04f8314814732b44e3409f8242023c8bd869f0146027c05191fe813f46ac239846d006e0fdc861844d088e16640778a3d04560cc2047c12122f6023c2ba80cf0b421a7c1e091c30486028c095846d006e113c22180ef08a2429c77982230661023e09a81210d3e45ec12180a308da00dc22788270f6603bc22890a7147a0cc404f83cd0442023a121d1ab0c6e17b42ba41218486048409a83158d3e028c22792d28487048409a880682431a7c05183c1229a04848e18575016649140678243057e2cb2121c441211618d4446824282430f0409a843b089e114441381210bee1724777842107f64c2c02a83cd0cae4eb2090c135089e114421d812b10261a7c0518fb121160d9419890a705f2048426e8405062a3b3a31acd5f1bd639e465b888719f518568678cfa8bef15cc84481dd1ec117b633f80cf24dd0b7e9d582de8ba702dc0ad45cf8182321a2d6c74517d9148e0ec85228b330a6c520458981fa28da2c1c0f51de915e62dd8f268ad307144b441c3838643a2119c6550465154e0f1907488870f4c22143d98bb241e216ec5c70cc90b0631a898c854303e42c142178b12085a136c0bd05b9084e3168578841b319c1078d7083d74d8c72e417b99f632dc5728908824317dc42f81210aa5028e0518135026204ac17f8a4b001249548f982f900ae06e421d869f089e11440bd8b3d03d60b040a741eb8cde16642d691c7066105ee2ba871d10e5028e09a844f02f604ac136869f014612f465692c113a105e6272932c814704c4095817b04da1a7c2288f6d089e127c21d832d195a028c32b846f08e64cf4106823f062a0f62051ccad0cfe16542e78a731eda19bc31393df01461544844857303ba153c238814f0666174a051c4bd0ad2028c01b80ed054205e40f58061268a099c46440a3814615a445f85ed1f961be4109815884db201c0bdc12b078205ec96a857500aa033c0a8814d01da11cc2368471204611442d086270d3e0c341368f4506a916862d085ab082d0c566f584e5115905ee22787b30256204c3578f8707ba12f422b813102f610147df80af06ca07041ec86151cca4894733417b8256204c22787b30d5e04c44138f87148a054441b80ed08e6188c186817b062920de09581310299209e2cc85ab07f5204e34f91aa8fbf103c238814c8f9f20dc41c918a8e3b0f0421985cd15211bfe72e8d37056a393a1b1d1b706c51a7e00386ac8d3719d483f41ad8ba206b41fd4615a3b250ec267941e8acf01a479443dfa4e633ea090c7cf0ace04840c183de8acf0f7c41381588aa722cc218ccd724e631ea208c4f128bd0f666f48e931cee3ae476080c307b10dce67c927319690d4e8ab851c86373d447a98ab8850b1e042b88ee884d716542ce826a831b06341714283850a0a0c030426d8bd614a4624817904d90c560a8814d05a20d5212ac327064226e211fc9c90aa6272a111c3d72571025601d923b072a4f9203bc5b50b7623da00bc00724ae3bec30c86551e16025403b8017026a04a4227860920b2095411f90591f1a0c6c2ce88891ffe088a12ac00724ae3bec30c86551e16025403b80170252416481d823fa03e227c44d889310fa225437f887480ef0ccc82c92af1eda3dbc095832d0ae620f200bc077002d06a60bf8b18824333c41f48c4a80ef113c12a4017800e025482c80770256005c1e28b2d035215cc3fb823f15b221aa00bc0071e16025403b80171df6195422786150c32179c92b9059062a104414482bd003b137465b8ebb24ea33ea00bd25720b23e349b2871d0242007492c801718910c560038efb0caa01dc0958095089e1a6482c831505f20af411c80891e6a38fc74a8aad1abe0adc4bd4077800e3bec04a87df089e182482c813700ee0f142b987f706e60cc47c683158ace0c5444840778fbe04dc04a844f000e3bec32a86150c32179c92b869920b2) (ReplayFast.packedGroup 6 0x5ac5084881875a1ffa426c84d1ec619148bb48798c8a2682150c02f054121de2a18b2c90e7083c0c240758a2201d2437c4f3210521a6174898090bf26cc174897290bb273c174897a90b70eb43634859a2d6078c2e4887690ab0ed496a483d8d5e495a3e8c6df24d10c3e02b82ff1b250bae319830e823f047c175467382fe19ca12fc33904be1f4241cc101078e12e241bcbe12189209e266874c902718b449f47bb8cd2177c0f787ba8fef507c4f547e787023bbc118836486a716d41a94481886e12023efd3c113da4efc9e089de8faf05ac70491ec8fab021472347b39e26241a34fc5570d3d1e864f093ff12a2262c4f78a0d142e10dc2ab866b0a1231023c3d3bf12411d364a2897f05d227b2355c6470d55193e3278abe837727040dd46ab8c921aaa3a2c18912551cb613b892083130624496471d83e207d446942798abe09e20bec50902f91a360fa83390d19054e0798152823b04743f346cf89a64e12355c63d13291a4e32c86928d5318fc29cc5d50aae4d4429c8199070a28c2349d28b0d251a9619b897e863b0a5418e42a58f3e18b42da855f054a2a3215dc29305751a7e9e293110af11a5e2e486968873142c21c8fd88d374c442f7443f887e41a234bc3810c724bea348c55f194119967548d5308ba3aaa31ac5571ea9187e19c93bd1f59187631890428c2b0a4c8504613a3b227da047c339011e1f52305d2411efd004605c80108b3f167c9e784168bef26ac4fe8339124906960d282688bdb246474c45ab94c627e216fcd9305bd127e270849e8b33071c0e88e208b170224500940f142115d63c0818d241915ce43588a1064e21d22b3c06700d2312a03ec20300f915861df8ca48a7f0364892452d816a14862b3919b2179137615a8c2a896b21d44508323111512ce964906f0d6e1b7400190b8893f39c42778db2890746b484892da88df03d40ac444392061a94482434f8c2e11520fec5d1069e3dcc1fd81fd03f24382175c2eb0971017602e87a0883702dc8f2433f8b6248e4a064137945e04dc221841b08de470476b92dd11ba16cc4eb89e513fa27cc47a89c713ee191c33584370a0e0f242eb8ed3201a07bc3fc8925067e260461c894688df470476b92dd11ba16cc23744818bae1e1c259446f93ae27944d589fd13e623d44e389f70792141c0f88ed2889b1e042404447823e3b52221c6ad07e9106e9dd8137826e446c20d889687f3110c1fc43df87be13bc2788ea287f30fe45bd8de28887138427284e31bb50fe627784f11d89060e05b81828503037424141378502106c2218cbd0d5604dc1fc8201115e3aaa1fcc2891cae0fe44fb444388360a0435584430e4a32f409bc3dd0cea082c7ba80930ba204dc08888af168e37a47658cb510c603f48f39080888727ec20dc6a907eb106c1fa4441928a0c9c47943f59bd213bc76543df9b9213b46e3428187be0a041fa44318a0e16d4769441b89c213946f243f593c2286c7cc86a91e86285a140c3df05021aa426089ed13aa1224754832312890f7e35483930d9e3aaa1c9c9fb13560c8c4a3437393020aac4d543599422261c174894c86ab21f45b7888a865f04644d4897f055a27b2189c08707d20f8455d4311810e0d9c0498a4485b703b41a582da861f1fec186c7350b150b8e8b18eeb21290b86069910685073b0476785371c7908ee95f823a850326d426089a884cb021c1d5839f185109864d882ab130d097e3a6869084bb00d4917425b868a0a2212cd16311e505f6334864520823e8a056c9b1067224aa051c24b0501023e775861c803b00742cb808f0d3e3cea047c01d0b4e165c047808706ce0fd49d7850f0a221aac61883552039023e04780d90782007404383670b2e04d4548401fa81219fa00ec08f003e0cbc14480a3015e3ed434f801d02f6225a051c01f0d3e18dc33f859b0b2a00742094073a546439c85f401f84ba493c355808f04ca3ed400e849f04be00d406688b127ba077c00f80730a7e096c1418331062205f477f83de803f023c24f8fb5249e1aac12f88b103be0da484580cd27ba00d47cf801f05b6028c056828306621f5c1028eff0b31028e7da828906520b8c12c401f811e3ed492786ab04be00d424f8471003e0a0c1ac401f811e127c7da924f0d56097c45881df06d20334144920101620b8c170801f070605ec051425f811e115c207847107321fdc12f812b06e5097e0bd872c84bb023c1328fb5003a115c24f86af1e8a097c2f5826104ba103c2098f61007611c4237859b0b561fdc221830f061a0dcc223886885c30f2c18942658256023c20d80af019a0a340ec8f6105120ca40f3801d04ca493c357818d02620b821aad20f083a08fa170c14f01da09660bd825884cb023c20d80af019a0a340f281d9015600d40a581430d5e3d141aa826505c248ac1c993aa883704ac00e81310fbd0d6619885990fad0c3e187844284cb196c239814f1df20d5212fc28906520d6212cc919241e3aba0bdc17b1d9237820bdc4e309e237a200ec08f078244741e5801d0b9a05ec92782438c6e1ab479f417b8cde110412c82630b61007604783c1223a0994121817b0796036400e8035080a101c12f87f71f62233c91593dd1152184c30c92cd08361674144817d10b9097e32b8f612352097a00ed24f0d560f2c04784310fee3ec400e44318732)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x13d431b90610942127424285fb127a23ac316865f0fc21f643db8ed90af219fc9e045fb88d618f42eb863720c2121434187fd0ff61e7c32f85fb0c5a250446c884f03e20fac3f2468388d618f42ce86a309ea128424e8f5127820ce433fcf0b20fa182c3c3892288d71674351863720c212742428a151202278c50c81190c82254c316867f0cbe1f847fd8691140e2e2c23589b68cff285433f895e88d716743518953143218b424e89e30c82121432f846b114519fe2e385510aae3d34295923d141d11ae31b859d0d46254c14a906112020c840f88a19093a278c32084f9090a1f6c3ec87470eea458c1848333020210f40a789f101c212a423546598c8e403426984370eed18ce32c923a8b3b3c2c31b8683065a46ac7b69061093a22f400b859d134a26a44d689b3134e3e244db459d893a18dc83091ab0d060cb445e80170cfe16cc7b6866d0b3a286447e894f139e277c4f68a030bae07c414a83c90c8e10dc28386328b3b127431b906123561a0c19688bd002e3db42ce894312a625044a28f891291167624e863720c21a0c19688bd002e0aac336867f0b66167418f8f6d090a22fc4f38a0713b2260c31e85d715a210dc9df874506d61ff444c88b713fd22fe24e863720c246ac341832d117a005c45f88ef11e624047c488f0917f127431b90610d060cb445e855f052a0c7c0d548bd8d060c7c508894d13624f8c47d89eb13ba0a54316866d0a0e060421b864111731b2480848b78f6e4daa459c18104f118ce319916e915f3bb47f986908737448c927839a910b02ec5a0460b8d2602bc3054867817a3f4a432c11126b9218635289a890b30ce449148578c86423a427c5b90b8a23ea3c7cf51272e24aa396c43b26e91b2e44d887d033621c2350d3950f8500ae01590168d1b00ac42c422580560892325c02b24c10e460158390867f00ac19f42e180560b8204fc02b013d06fe01581be8c4f00ac82d4623805643e2306c02b187517f601586228b6300ac7e045a780563bca1a0c02b0681167e0158f2280f700ac03d459780563e0a2acc02b1a5d14560159238881300ac2044513805648a223ac02b08e91446015908c8a1f00ac2d844f18056189a25dc19b1c6512ce1ae838c84a709dc129449f92460cec4bf44998f621262240c6310c5e2522221c63f0baa4f0a1b5c5090aae0c7218ad109135d0c4e39688f08623134c24042fd8bbe1a3212fc5df04bd0bce242849e85cb036486342dd89ee4532161c2c324e10b2611c888484cb18b416e4255804a3772120c6330c9508fe0e286ca83230ee45cd4095873a0daa043c1d12285018e30c8094805718342cb85a7010e0d9c01580630b3e04c4091812f0d0e3e841fd86a080c700ac2cb860d03220bcc0314191805628bc2cf808706ce165c06b83c1025e2a42031d119109e167c015808706ce143c28a8559026204bc8f592cf062624140ca823504aa08fa015c08706ce143c28885150b3e018c02b80390076472c01590b716e6218443291e10322400443384c50622215a015c0630a1e14444578063239600dc592803515f203d401c8bb500760994172802b00ae021c93a8ac7097612cc15882b705fa2f92055c3150d6d018e043836700c617f47ad40638a1e14540318551088602ac1648a3904810b26043844301562a641f48a2f0b3e13c49318457286e10149128b64815702ac221808709ca0b241f48ac2859302ac272844309e2167c0318551145e143c28a82c923d6065445b42c9a4c6115c0439437080a489461340ab8886167c03191190aa2021c45e83e901564b3c8f582c8815714542898023223250dc09580ab152a49ec56144438b3e018c28a8513004644642a885970c1a04d40458687259e0b2422188b3046a1e3c12a84e516b922ce2878511098a12fc52e88b914b51e3e30685970d0e08d412a8bf889e3018c27883130f1d13c628a85130b3e018c01191190aa2021c2cb860d026a022c34392cf0592110c2788b6716ba0f8412a823489e318342cb868709e243345f942c98a2a143c0ca860d0b2e1a1c4b288b3247d018e517859f010e1454289884f16e60b240118063117e2b1c1f480830da23f2c3ac86f91186230416481629187021c02780f506d62c941ae90db185122fe28a8513004622fc460c4e5187922fe2cb860d026a022c3438bfd259e259245ec9f90a1e14445128555144d22e62aa8a5890a7115c7e9473788b63f4a2cfca2f10a6021c1b3859722b213d42d38087093a22e41f48ac90e6e167a45cc78f2039214e51785110a26243424e92588d7f017c35f46c581b20f04894423fa86a021c1b3850f0a2250f44598bfd047e28aa350c6a10d8a3f7c2628852916f2fe4043850f187a2b0c4ce8b949167021c5c2851917f908ee11d8cbc84830904043850f116522d641288150646212a459cb4d16ba2a644ce8b729163016402a8432867f06fc19f48af907e21142aa8840915b0ec468048ab87620ea474345998b32452a454c875113e0ba443e48a7a35618dc7b6904a914b18f48b6866290f321e408c488d90ba2502444ca1712a20ba44c547d189b61f443ca472b911239ba2b4c1c5049215a40cf870f0e5522267338ceb1cca38946bd477183aa1dc2051c1d1014521a64fc8869128d21e631e8649131108de31e864910f1046e08d9026844b089411b85b082d7) (ReplayFast.packedGroup 6 0x14866db80f5005e137c73b85010a0614844678ceb019e113c7328029025204ac7df8c97038202f460883e923161be41d5839f1f9639e4733908124b62b62106c20d1cf1233e07a8607119b1bdc7ea812924d2325a290cdb71af639dc26f84a9119a2d442908e67080a33aa466c0dd01ea02dc67584051cce1194609800f12e1232e1768067118b0f9486c8082885304a473984ef01fa325c05e815b0dee3f54462842924d233aa214c6fb0efa051469b84291193101473348c59ce603f427780bd02b61be47e58e6f075a4aa47e98ceb028a4d4a3b4c769017a1f223b4c7691a6e2c540a28e5d1cee33ac272815d0dee3f548958e21049a02723b4c0f50252113c64b8e6524ce0fa47e5925125460eac67587691cf122fe73984ef028a33ac05b8fd290cf031405b8e6f1f7e33aa41cc0210fa51f260948c968e0f2f4407e80fb01ea39cc7278d3708db03bc07882cd058a114423684f08c0f13942e9420d87ba079c0f48e4f03c637ec0ee8e21041a39941f48c970b461c1c3818576841b079c1ee8607089e39cc27781e703d2393c07d81e31bf6009c0ee8e21006207043838c97017a3e5c10691f91ccd1c1e86581350416395c15390aa8c0f1c1c22781e703d2393c07d81e31bf6009c0ee8e210062070402d81571ce614048928e6f075a0314361420d83ce078c6fd81dd1c4205bc0e0805b02ae061410590cb041a325a2d1c4e51ced0a1e5ac86f71faa3182106c20d041e15841df807f006a0da4030828715b236dc7108e4f025600c407d8d7b017a070403f8025089e39cc2778f971cce101497b83ad07ca09b2106c56100fe00946d08def017a168c0188ad91bf604ac106860719b600d41438e0301f6113c70d84ef1f5e0eb41d18e19080a384a303c5a31bf602f42b08def049230147ea86f716b2113c70d45a383ce3e4490680371c2634842278e1b0746117c2778866851b0a342cfc45d1fa50a3627584e91d15098e2cf85a30652181c8d290571eea098c19481fb0f92077c06c828c8c0f07ec19480930c0e395230fc8392236251430f84c312a120e64a088390c3e059c35390308d3717642ab869b278920e688d894502ce20e44a6800709fe187c4a8842b0986250241cc1671e2225b400b894c8a0b1ff43fd87b70f3e17bc282865e8c3f059c0448913129a23642dd88c712a619a42eb894f09fe106441c91c11716187c18f893d129607c49e885090aae24ec90987dd0f8a1f0c4a18edf1db20f1c9df8fb3128920e6044816709fe253c4a6842b117d187e4a7894d0112231c4a985d7122623642dd91c117160c7c49e93d112761a4c48a88c50c3e0bf441c8944918f1a8c78848c5863e253446c85bb122a187c25682fc917f25044a48f0b0c6e02244a288c312a63e2445f8943083210ec82684ff0f02103c23d8479027e3cba461c0890c6e1a8c460ccbf0a0122fe4a089490bae3e244a18949209a0d9c99c41998332066c7b08a70917b0f9494c48b78f261e443be88b38dee1254025815a90c3119422d8d5c906f037415c80e28fe7092ca2547db9ab23a3415b8e368f0f337c15b8cc68eef179c9a08ef08e8b3d1400b85008d9f0ed49c046838d06236c193832311d91a0e4df890f0642258233fd19d23824332327c0372031183621d86370c19103620b91c90819182e1908ad08bf70bc442d45c3a32e0d2430c832d260d16768e0941711ed163e35191148a57224488d89c48907120c4e186470d12273c31b852b138e4e74268831f065a25044d2862d052a023c448891f0b1e1a4c4e5458f82fa10d421b93a48a57120c2958f7b112114ae4e68941139e244c47789a527620ccc19c891f112212844e491c102ce13e609592fc89430a54190855f0355120e4bd8689139e0aac4d2832d1226470447789c9139a1fcc4a0446b890646b40ef939886d718a431e9392852710ec27842658c7e0daa0cec249033a085e37090be8403170c33c4089894212742ce84f50d4611ac0448a110c7a08048e08b8b063e25344d8826115a224ac305889c840311ac0448637093a277483088fb0b3a1a8c242917d13d6253421b8a11140218ac2df85070c7a19a410089b104c20a54190858f063a02b42a891090b150806269832d25ba27341e487bb1256080444e408988d618dc830849d090a09948be808911e623c447e86cf11ed0226132917d0c6e418403b846b0cd21274044894f13be280c4f686470a0e06049df843709a61ff43fd90050e361edc32789b313120cb49c192dd125a273c10b87ba81131674132917d08d619a4351849d090a18f4044852b05f213e42fd894913b2279c31682e910260a4c21b84d3106d17ee31e938504f206044a184d3128914ae31e852b270a09e40c0907d1ef624f2295c9ad1ef62262044c46b0c7a09942ce86a3090a0aac27c86830ff61e7c8c38949276218b432f85510112442419c874489f3260c459893a84cb11ac2eb859d0d4613e431b9061093a12148e08b8b063e14ac43c816d0bf619fc13247759e1625fa132c5d7127a269c4b9885f0c5a0a4c13288a50ff64efc78588608cff0aac49d93b106664b941aa8153815e054a2fdc9b327a22622295d1c1063e2e2c235859d09ea128424e852b129e277c4d982950c8e4354496860b113d14ae2ce84f51efa171c5c586370bf61544227852a8bf711ac31e859d0d46)) (q (ReplayFast.packedGroup 6 0x3f5c97041eb802603ec01981c1248504ee21e806d81d2016c11281130276325c03681b3a55e08ea09dc01305ce399c1f98d3701ee04ec6db842903d60fa40b7413b9a6e049409d813d192e33ac37f8e7708ca06ca248c0131a6e0b9c37f8fd087e705140748225022608ec9378f3a81d3399c00981c107ba03a411c8db701f60fcc6bd814519d639dc05b84e524e60fb464b840f07e239921f9c2391b6e004c07d83dd03820ebc2d182391b6e4a640ad8c970dfa1dbc1f68e650572492473743ed806600a41cf918a875f040411c8db7044a031405e8e6f192e39dc1f684e5095212e44f240e987ba399c0098d3701ee03a46db81eb1af6037445d8e7683d734dc73b8db7002603dc272846503d633ac0a48e5d17ae160a0f5c0b70c0e08ac3e440e9802634dc07b8e6705ce07ac67583af1af604f437f8e7708ca03a437586df24d2234a1d7c1eb1cce0b466758069002634dc07b84d883d7004c69b80f71cce0b9c0a1813b1cee1bfc6bd846501ba03a437386f10aea041e6bd806705a1004e0e0805b00be393c78f81e103d2041c6db801303d60fcc1d784910f8239bc0628dfb004e3884018822525da462c07e8e73089e11442d293150a62152c53044919cde03140f481eb03c237ec013805b00be3c7c710803103820894976918b01fa39cc22784511cca16942988cc2875f393c0838db707e639bc06281e9002607ac0f08dfb004e016c02f8f1f1c4200c40e08621044a03d407e83ae87e7393c0f480130572078402f805b044a041c6db843307e614bc2d28e7709ca4cdc52884a908d304a46bd43af9a6e45ec73942b9844a47320f5ce79044a0ebc1d58e6f239a3992009ce771c9e041c6db8c97017a07846fd802700b6017c78f8e21006207a473c81c1092239cc00983ab02df113c73240138382393c0f4805b00be3c7c710803103c237ec01381071b6e325c05e80131f2a36dc02780f501fa34dc7398b15058e113c6bd80f32366399422b8e670f8211a436b838e8027041c6db8c97017a07846fd802700b6017c78f8e2102de00c40f48e79038239740f58ceb057234dc0a28e771af6019c2488e730a22113c73284690d9a1bbc00982d08a230ebc1d288c91cdd124607e83b109d2462a15cc05b00be3c7c0f481e11bf638840838db7192e397405e8e7901ea0ae42488e7324361bac07484fd88ba39da248c0f51cba325c05e81e91cf2016c02f8f1f1c4207840e08dfb004e00c42278e6507563e4c36086eb0e0620dc62b8d7b02562b62234cc9700ce02f492341eb817a38840188e7900ca093491a86dd0e1e44f40cf82b105721f0469b91b31ce6049e07e895a820f016c02f8f1f1c420784083813b024a04f40938ceb192e2b640f541078262395c6bd84d703c237ec013805b00be3c7c710816f0062015c0978c9709222b640338f6f219a0c0408387190dea0d6c369853308d2050c67544d9982639da26bc2391a6e0374264c1231af50b466bd8e770952042211cc225024635ec11c93cb19d604c472b82d11cba0c0c26482d305363884134824d1235132611c82d11cba048c6bd8225279633ac07780f30d3a132473b42d182820b4407742398472393c5e884d7028203bc797812f0bfa0b5464b8e731c42166407f8031004a05041128741229a02cc0658e6f19d6400c95444d79cba048c6bd8037044a04bc0988e57062e3dbc1818393219a26d40fe84c51d6108e65e881231af6089460d8e5d047203bc2368131058a39cc72b8317060639dc270888e8473306c72e81231af604fc6758e77047203b434e84c9825e04c49d48c971cae12a405a830302161bd436f9211048a127e24f89f0847304fc6758c1b1cba048c07992031c4209340978131192e395c7b48909041619fc56c42258a4234dc11284d71ce603f46db84c909ae089473982391af639dc25480fd1b6e059c11c84bd1129135e24e822509ae36dc07d8e4f0a4234dc2288bd101e6112431142398472048c6db42398472115c2908d37044a013c383849d117d08e62908d37044a49ac0788db70a02140c07d87691c9d08962908d3709be08e473984fd1b6e08946bd84d919d623342e944d9893a497a112c4fd1b6e148469b84df0202144473b84a90d0633ac352814b1cba10f4057822502b61bdc37787910216216426c42259b6e02f464b85211a6e052c72e810117a210f42158401080e232c7dc82251cae0c0c4d446a5847239cc2908d37093a03c2341c0b70db1144628184fd847239cc26bc49d0a42132469b42398a4234dc46782390993059c07842398a4234dc4678123090a115c6bd8e77095213f426f84c9092a0e741d883a907463f1c73c8e651cce078c225845308ee0d8445381670a4234dc09184bd01de04bc098851104721a0c72b44c98a4234dc5e88123097a35ec73b84a909be1de43bd878b098e132433b84d701de3cbc0978131192e395c1f48e650ab20a6c25a44d78f221bbc22b84a90a4234dc26f814101da042c26b86a51cb9236e1e18ca4919f121428048cb817a02dc64b90cb19d51486465852085db39bc1d68d7b025e325c176806707ca3f3404148cb824635ec06e88cf1cde39dc25488cb0aeb04bc64b4285850a15d2469c125192d233e46784051cee13dc739845d01f233ac0918d7b09524fe2467c1231cee137c27b8e731cce0e8c22e84271af5) (ReplayFast.packedGroup 6 0x155c29c87a50f4e3b7c3e383c71e79048619282770bb216ec31486351eaa08042a8855f0fe21fa43db8f0725d617cc80489910832267c1be812084af005c30b86090bce19c426084c51de2263c40d88e50796174421f8fbd0a1d055614c833503ea17643fa8557278a066c080873d0f56038435e825702a90a168cb861906920a140888131062d0a161a485e727124b7c08880f3029d08e64a1897d05d2277a118d11b096908a63f28225844a0e4c30f84b4844b13044a8422381260e041b2420d8f521e7c8ca41eb863e17fa0d9d2dd23820e0a00fc43b0c6e19bc329801f000e11f4077864b249d065628a8afa82df0cb4961408da82219e203acf7100e901f6046807c82770f24188410d8c120d3a083c10719da015c17f4107902a041c01c80370f0e006402b810d19b640540c7813b046233bc340816e8277312c01b8cc701ee00ec679813b19ae048c66581b319f104ee02b8019021a336c0c78913202a041c01c80370f0e218c09d8cef02df22d440b9421105d04ee01c8cdf006e331c0958edd199504360838037198e03dc1538cef026204d40958cd71896218c665856724f2088486f86e7097e088a083c037198e00ec679846519f103a61d680ff0d85032e0189034802708940658db70026041c0658db7024603a4739841909da0bb2074c0cb1b6e048c6bd80e9044a004c0658db7025e325c0918d7b00ce135c08486f5089e1b4c7329285020f453473740cb802608942d18896812b44ec85e406d8dda1b943c188b28027032c6db801300da10a46bd406d820e33ac0868e6f019636dc0368c97017a004c73980951a6e03d406e84051cce287c910410d802639cc1d680cb1b6e13cc0368c97017a025469b859f1ced01b6086813b0dda1e0c0098e73019636dc04a8d3701ea01b46bd886f1cde0ae473283a909de1252036c01300d904ee04a8d37019636dc1108468821b025469b801309fa39ca009c0130196168c6db4013820e33ac009810d1f7e39ba086ce77083208940868d7b0252325c1f28807138d04360658db7012a34dc07a810d192e4a641f1816e821b025469b810719d6032c6db80130192338c94b83bd1cce3994232925d082a088204ac10719d6032c6db80131cee04344338fbf1cde13ac09d80c919c64a5c1ce83bd1cce39941ae83e108461db43ac80948277041c6758e77028a35ec065810d1b6e004c7df8e6f09d6325c1f28b211f9615da086c10719d639dc0a28d7b019636dc73980fd09d204ec737810d117a325a086ce73027639bc1d6810d1cee032c6db84e9044a3f4c22b8699026a04da09dc10d020e33ac73b80cb1b6e13a401a8013019e01841ce83b50e6e399a086c10719d639dc0658db709d203f40a28d7b006a004c05980c500c239bc1da8e6708b612a445b84d4820f041c6bd810d019636dc05b8e7709ca057437c8fcb0252113c64b8e6500ca491a086c1071af601b6065806c820f032c6db81071a6e03d40c14107821a040404b80cb1b6e004c01b813b01fa03ec7398e4f058e452422b81072652018209dc0cb1b6e39dc2728682821b032c080809702a103ae15b80e581ea4302065ce77047234dc00980e51ce6048c6bd80eb19d600d40658fbf252e01847378e67077a1194732925d0ea61e4c94f40eb81ca39cc11c8d37002603ac2328e6700760edc94440eb812e048c0728e7301d6041e1e083bd076e1caa075c0132512048c11c8d371af60374009803b1cce041c37580eb02760ac417b8e4e820f1b7c3b2926925c2302464b8e6f05723992072c1231af608e469b845d01f204bc40e8c96802706540728d7b002601b62148db6802703946bd87c900da004c08384711a6e065407b810c832b0394264410d80da041c238845701ca35ec6db80bd092205247f88cea820f089457540e580da07ac1ee80e5020e36dc0978c97089e0fdc20285a8820f07ac1ee801301f6041c0868c96820f07ac0808013044a024c09a8e571eae3c0c86691370d2e06546fd82a7128e2544260894481cb07ac1ee80130382089473980ff01ca34dc11c8db7041a325c1d7810709de1bec5aa8e65057239bc1d687ce841b08e46db810d821a2c82083c2391b6e0ebc5ac40e5802639cc0728db7020e1b9437b84ef02b9041e0098e7301ca36dc06e82e7044a30ac15b8e2103ba40ac27789f881cb037407f81070dce13f407241eb80da004c0f58db701f6083464b8e770452101473784eb117908a66db8067083633aa106c01303d636dc07d82251cee083469b84e50d0633ac865814b015e3ee472e92570bed083673b81eb1b6e040403681c100b603840a68405219639bc06284eb24f208a422b82851cc907ae009823909ae34dc0f58ceb0286397426e86e7020f1bc42ba84d70202041a0f5c12f192e39dc11c8d37095214b2074c4a91ced01b6733806d1af603a46db8013047234dc06e813b03d6325c37386f11cee12a416881431cba04cc08583031cad07ae0098e6701d236dc0368d7b047234dc07b8e770367019c609413b847234dc07b80e508ca39da074c06d002603ec6bd80e900b6017c112813b19d60fcc2198e6e827704ec64b80bd004a01b400980fb1af6399c01981c11cee13947ca9299074a083209dc0e9044a04ec0f58ceb0366432a0f5c01301f601b46bd8e67016e0fcc73782b91cca0e7c0f543f38822))) (q (q (ReplayFast.packedGroup 6 0x53e144911b04ce0bcc0de410d8866449436740a580de023496f85e7021a0d44057858f029e3e9c052414f815e0d449db8cc12655043600b806f011a179c463814f02aa05cc209810d040e0fe2086c1730bce01bc0468017118e053c0aa810d0312488a0b9c5e700de023400b88c7029e05542e1828900564b7c104861313f203cc17c88691c9639247218d2d075205ca104c08d002e231c88d806f04ce446c144801700de4b7c0f685e700de023400b88c7029e055414482f310aa105c103c143021a488a0f6c2f91ce239243a684bf099a270a0a7c08d002e231c88d806f25be179c33886890b3616bc1eb814f05c20ffc20081ed05f20a2430988691c9639246708c8b1c8a116c3e841ed8512099c0de82f302ca431c2708c9319ce49d473041bd85f239246728c9104e21d320a7c08d25be0be400b88c70b86446c144806f0056053c199818907f2050c0a0932b081e017c1d990ed037a07b43ed826709c239a20f6c41d10d9062604692df05f2005c46385c3051200ac344861313f221a47258e471c920eb40428d2d02e711743ff8a3b12661fd44dd40858296051c042414f811a4b7c9118609029e1a1a0aacee9081901be04681730ca6194400b806f0c120f2c086843f0702081c0c4414f81e604c40a7406f8056023403781730ca207b40aa83350b8623ac34f89ae83db182434a8f3e82ab4b7c015808d0bce01bc0b982450b9a19c41e5850f0ca2500432980170c121ba40f685c3135605544fa41ed848a0a240f68e5b09c239620f6c245062609dc24484bb11f105ce04693710bce19c40b98229031105ce0b985bb011a4dc414492230666179c145802b00de190c2e686710796143c96f85d90fda09dc88d81ed00fe0cfc28a820902ee0864174862d21a2453c2a885491e9a27fa10cc93d25ba0c7c10c41ed85f209dc2ec85bb03da0f7489384190be61f143e1871f04a6025c9398563154e324c551874d094e3b7a0b9d223066602349b885e7051601bc01588d111d64b7418f8fcf201223e43a482bb11b101be47e808d02e64dc40b592230666179c145806f0b9a19c41e5850f03da16ec50589b3125a0f643a59163129d05ce0378651141501be47e808d129e170c88d802b13da26cc190817306a201ba0b9c94f0bce19c492789df086e09041148a0280df24b40b585dc805700ac037808d26e2194431d860906a24b7c2f3911b0b8641840b9897912ea237c335825682e701bc0b9802b26fa4dc4328863b06a24b7c2f389890cda446c12b88e311ca23a4244843704ca235a12bc5bb06f905ce015806f011a163c9b886510c760d4496f85e70b8625dc4fc899b0cda244c10085bb11cd00ae96f8987011a4b7c0b986a3130200ac96f897b223612fc4bf4173a5be3d1400b8257131225f488d83248267044477b406fa5be261a015d2df130e02348d585cd22ba4b74785806f00564b7c2f3867127b6244c114897312fa26144bf88e11276260c21b824080df179c04685cd0ce20f2c28792df224617841a4813312260824037930507f610641c083828267023482c86a30ca200ac2f385cd0ce20f2c28792df02ee05cc2a4854f07724b74777857d15d603cc1c9812d0266053420283f913010e4e2e683cb07a20fec20c838386ce0e0a015c08d0bce4e2432985cd07964b7c338843b0c6e00aa1c1c9871312245ca18898286cb155c22193110afd0c9617c84891d22209c765426f8cee02320a9c3b126dd0236090828525be26c44c38a1305320d94495833502a6280431785bd011a0c9447d8f0b13d6130426189f7219227320a9c26f20b204841b28a1325be0a145c989b1130e24ac19a82990d5e26c45098fed139a17040a9426f850a04844d892df06ca24ac5098a09130e25341ac826e86cb44549be83650d5d053e095814e84530f2c111822886cb059c96f80af01e64c3a1a7c62d0c5625aa18bc09306c90a9e01a803b04ba506c45842299f621a347774153a10a08a40464121854e0a1409083170532054c41e89fb13f20ccc1a885b70c5224941c9808c82a7059c18b82a70cda4b7c3a28153142e3c2c003861f13de13fc9b682f9111210644e885b907920d3c328912326e20ccc49782bb0bb207d43a485931fba12a45f0434fa5be3c2c50b87a1141a4df434d892e82a7059c3a2800702ce0c5c153936d069e059c96f835126fa054a1a7c34f123e3c2c441434f8b6e2b7430f431782420a9c96f898b0b6e0c5c9be924f069e245a18bd2df1302005c0b3936d062e25ea1bec20113090c5e96f8316869f0ccc842893a862f130c3ba4257a5be26040b3874482430a9c96f84df107a1abc1a890591df63d1430483171316245c4c4812104ad0c5e26f86af1e8a005c82c883d06a24b7c18b892f142e2784506819b0aae122471c93c71d990c5e26f86af1e8a005c77d86170c12416441e84c1098a1ddc1fa89c5028621ec22a430382d60bb61448012854f0a9c14289b509820b4678589a885730a144da42a7850a26d414282a7135e416435792df050a448c19989730c3e26cc15d87ef00e23fa411890c91352130c4d242a7850a4b7c2f382b91f0e1abc4b989b3127a155c2ea849d054d0ae696f8973002e17544d98557127a0a9e2db93ef0fc21edc2f784191f8626aa137c3230c99080629c87a70f8e02bc100932703da09ba100c5090baa) (ReplayFast.packedGroup 6 0x8de037918c82670d9c28f409f80ee0cb47b481330692046203bc32d26c23da403b809f12564b744c389cd13d62e2c48986490792213c500826711f501de03b809f866604ca03bcf6926c244dc04f86890c6e2e2c96186190bfe3b5c2ca891300ee4b7431b808908aa0d9c3c09049046e3d443fe8ffb0f6e1f5c2c58ab884cf141c771426583022f241a9827901fe0bbc9f54263899e225a12ec913000d095e3188629129d069e21b84d302f9062e0c587b9088a069c98142538c3e21d2120cff5114508f61ff850e8453446c49142198bbe0ce41af89b28413120c4e9420781da424a0fec245033d07b62688f0d215a3e8a015c02b00df0e6403741bb86f2008a00cc01904c506de00c8fbc8367006436241b1803242c208dc0190235047600c811c835f0064223419b803207f20c7c0190a6505a600c8168831300646164173803206c20aac0191761053e00c90ae829b006493b41438032169a09ec019035d04b600c93aa822f00648314107803244a2053c019022d029600c8716813f006482e406180323e4202cc0192145015e00c902480ab00647e4403b80321f2a01cc0191ec900de00c83cc8047006401140358032018200dc3cb0bce19c47d88eef0fce1a3200cc01b0076006409e80350602212c42185b70bae055440a88b51e8200dc40b882f0cb6127405340378c8e3d1c19991a1100900d600d813d0d12015401c803500ae1a9c4258845108618a42db863d0bae0bfc40a8037051e05cc0098f47254a0ccc1344037827a175c412801904ba106481d8ee505360ccc40b91bd05d21ff498e8035020e00e401b8d811a8a389c034809e803700ec00c80890036209401d89130032022400d814f061e0ccc09e8845102a20249d88842803718dc00d8059065a4b0c0d98624807700ec0a1825d00aa016421980a525b900ee01d812d027900ee4028189108220ec00c8035006e053412e8189027a015402c830f08660f3c344803b0072015c02c86ad0af620d42678282831300ec01c85e32375050e4258143100904b60968816829f04f440b8825025b0ab4422409f8502444a00cc09f1076053c425813d0202006401a805712262054404818f1e1620d425f84cf10524b7434b831f065a04b441f882503023bf4642807319b1053e26084c5106a445c414409f84ba027c4258f0b106a130c0a7409f820204f412e803b006e022423d882f1086027c41a83110792053e2158828827b214409e825d006a00dc15384fb029e4c3c402409f813e20120a7c13d029e0974153803709f6178401a88050bce4e1c0db414f829e0a9a0b9c3271011053e09e825d006a00dc27d8319100904f60b9885100ae06240a7813d0bc200ec01c803700b2203c4208843102e066c7a2857b23c620bc00b8e3510c238ea0a7c347029d06260c481bb063e0cc430d85e1007200d442588411086209440b88150baa2b8440785e927c209d431a88448377186c0dd8357031222d402b82f7006e07b440f8819002e19920f6c039006e354c0dece2f056e39fa0ddc5e1006a00dc0b39115036f053408088251082210c407881723c61c9a0c4d2af00aa015c14792af007600e401a92570a52186c0038685059e40820b9c2a710a105563188814827b19541a1813c829f0db449b85968293059c2814143907613042628835266e20a209ec29b2025029e21d847e814b0cb4412409f806a00dc0b38810810b18f48c191bc80df4f5c84583c51ec2077432b85e326ae10ec030806f014e16b2037c43b057e422c32b85e326ae0f147b081dd00c201bc2168fbf211244fc2d0863907a60f5c07784f100460a7c869406fa1163d840ee86570bc64d5c85281bb00e900ae8458f6103ba193c4e0935e800f001c96f8359050a01bc04685cd22ba3c2c2f392df000e28441e5802b05f2027c4d889f713d625344ee866d0109027e04f860c810b1224266843710262f845e7406f84de01bc15c806f000e170c4d8406f9e160234003806f0b1e27dc4f584bf139901be046806f000e27344f5866d000e00ac1e4892b109e1c7419a87211412416435184bf13ed01be003808d00de44543d98f0b0fee12fc461861280df023413a86a300de0d4405790370d7e4eda037c08d1e161a8c00387b30c2612fc3fb4007a5be179c338808d00de02947a2924f0ca64e24042863708761834003847908fa11546b287810b8e143c0a083ff07f104360038154810b02340528f450d464df414485e727124ea492792df0ce2184c31b843b21a61a8c4fc843b0ca61a24003847d08f20be44348147010a0e14992836514a502962f3810d028646c404680a522460d4414490590d46005c03792df0d12052409e814f0f1207b427684e11cd5053e17c82890c2621a43ea4149a5be0be41a882890d121dcc1fc861310d2392c7238e491b5202141d6828d1a59050e086808d014a448c1a8828920b21a8c00b92df0286052c0a483f90c260be44348e4b1c8e392469688811ae9043604680a520b21a8c037810d019e053a0aac2f31ce213946d8414f80de029404690590d46043406b92df029e0174079814d0b8e04ac76b414f811a4b7c03780a520b21a8c086932901a6035c059805b22460d441448651002e179c33885492702456c0db83ff0a8a3d3433e867b089a03cc1b1814f0c2621a41648e491c86322c11e88ab1485)) (q (ReplayFast.packedGroup 6 0x13c01e844f013201040a2814716b62b9c5f483df04964d34579409997ee00045f8844f17ea0eb402a8bbb009e00f42738099028204fc5f48ae70496063c5794099966e02e45f7800117e2113c5fa84e7075a01545dd80c7009e00f427f817102962b9c0348099031f03cc36e8457235d05c61b083b317d2063c9db839b123102e60008bf1089e2fd427383ad007a142c68d845b1a490006000809b889e2fd2000c3bb009e0b1c04d800101dd02ae2858509074602aa04dc0251556034c01a400180022fec1d880551776074c05c8b5b01860b3c5f78bf709d200f42028ae7005a462a000c0b916b601545dd804f1502026c0008ba3047a2fbc16482cf03a2072c5e98b8302e243fc2a0862701e50b2601382c910722e0a167c0330186013c01e850b0a121adc3af838d08ae03ca164c027004a2e0c90b8aaa847b0d8420183ef047900060e28000813701545dd80b916b6030c027803d150201441d18bef06c2100c1f78bf709d208f45d1809b059108f68fd817704790b26286850905910b1e02a8bbb01722d6c061803d0a1a142402d81c1049a0b1c5fd88db17462fdc27481610dee1c2c164c19f048e09245f4814b15cd0b1e0e080c3007a0ec40008ba303b62f4c140c2b90ec648ca000c0c3007a1434284800115ce052c5fb8be909d2091c0cf809b8e220582000c0310a1a1424124819f0e161c3c35b86dd0002026a126c04f01dd02e61dd804f1f8e035c077804f00822cdc0e08055177614342848141027e2fa457380b90496484436e870f0ec6067c5d181db0ac22f4c15c8bfa80ab013c286850900aa0eec06c82a717a60a045ad8fc7014a4f740e08bfb174609345fa82b90f5a1c2c0d082b317d20504077424d849a494a140c04f050203ca15fc40515cd0a0602a82a717a60eec1268bf509de0a02126c0d9031202949ee81c103be2fec5d1824d17050a9e0f280e8850301541dd81a388ae036401e8107014a00d49ee8bd317f607040ef8ba3170609345fa865d0762126415c40d585723534371405580aa03540d1845716b62fc45fa84f303cf0eb40628fd28347013c07940d580aa2d6c0d18bd317e2013c1de80d517f6079c1b4806115ce034455580f30a16115c2388bef251a44e493e40d5818a013c0ea82811706077c01a80d11556009406a428183aa013c01380d5854e03ca02ac1a317a6013c06a8bf5077a055402a81d917f61dc40ef8ba3170603cc126c0270a12141c14082a700921d9a06ac0d503462f4c5f8803d0a1a14241d6824d27ba00d45d181c103ce077c0188bfb17060ae401387ad0f6a1e5c029870b167e02ec0cf8aab15ce0914035813f0161093628583bf07662fec5f782b90f5a1d7c68d8bf68347013c81c419187162fba074c3bb01b22bd2027c04f17d603a416682c515021562027c0e9058e2fa40c88ba3009e2fd4158850d0a16142428383a9059207240e28bfb17760dbc3ad87550e261d7c0d1824d15ce0da41dc82be81d3013c5fa8bd30562143428481911746071c0d087150f6a0ae45fd870b0dee1c347e582c917d60efc1678b5b024604bc59b8aab004a03a40f381e3177651bc5c140e98562143428481911746071c0d087130062013c5fa80351f8e02cc0748bf0859f00f427780a102c62eec05981e700c10b26158850d0a1206445d181a10e1a1d5c0278bf50a16141c15dc3a906dd06460278bf51502142c284850705960b4c16c8bd30ab22fac1d4836f0eb61d543cb875f05722fec15d852509e210ec0c882bf97de0e3422d8bf68577013c5fa82cb17a6141c28582d305b22a042ac8beb07520dbc3ad879705722fec3ab86f9007a2e0c0e682bb16b647dc0ee8f1b11b62fbc5f8803316690aee01e812f1556290c2e780b311b62fc215cc5090a0e19740ea83b10ad907660ec8054854f11c45f78033007a0a041d29290851f03140618bf1177607640c442818a16142422b847117de0e941c6404f85622a04286850b0a12141c027828f16b60a04097844f17462aac5f581a107d21c343ab8370809f013c5e98a81038e0a045d1428f856200f4540850d0a161424283844f17d60a045d181a10e1a1c2c3ab86f706de012c0ac404f950209ca01eca81007a2d6c07e80fb01ea2fd45e98b0d009e09ce16282cd0bf9013e01e8b5b01ea2c3407e8bf5009e142c284850701e646cc22b844f17de1d845f5403d824600f2020c13901dd00f61398047009e142c59b803d17a603fc07b8bf5161a03bc079813f08ae11c4573809517dd00f659b8273008e010401e850d0a1604bc5558067054e2c3407c80dd051e2fd2153c12f155603bc60d813f17d22b9c81c8eb317762e0c10791ee84e7011c026850d0a120ac41398bf501f203fc5868bd302460b1416582cd166e2e8c0d0870d1f962a040978aab00ce491c2ac8bea84e709cc5868047008200f4286850b024604bc59b8aab01ba019c147c6b10d9a491c2278bea851b019c145c12f15550a0e0918b3684e70ac4023804d0a1a14241398139028204fc59b8be915ce01a41418ba303421b8491a428395020a0616982d90bf909ce158804f009a2a04286850b0a1203c41fe8f2f08ae2fbc1c687670e2606845d182d30bf9081e44b8895098222820dac5e5036a3b441038273072e02a40964271818a0012137c06701822312134c18106a5099e2ed8ee11f45) (ReplayFast.packedGroup 6 0x70c60382b30345070e0a5864b01dd033607d850d0a1230dc5e584ef02c61bdc38581a1033e0ac4159824901de302c0a58af6815703ec01882e7004a07940c88067178e2bc4124944a81332dc45b480ff0321014e2868509178e2e44578820f0ad100fe01f8053089e3072029c03f0262014c0558098816b019c05a40ab815600fc0c481df03820f0406c93dd019a142405e844f17aa303c5c48ba7039e2c4c0e1870b0dee304460c41cf81f6143428491b30562068e0d0870b181902d6018850d0a1614240e180dd268d014e055803f026206240668053089e2f52029c0530133113c5af4053874a00cc01281c1017a03ec02987b5013213d42278c20815700fc2278ab2807f033401f80ab016a2aa455e810701fe0ae432e83b10f621dfc277849a816b04c414180d9016a137c84d812b039e093432e8bd516ae2ccc1dd818f27ba068c5d041cf83aa073c5c0424d87621424283856d0ec61bec06a8b57017a2d6205ac2830762009413680ff0516064405e80b5049a2d8a145c0d900620a2c6078ba907764f72145c02d006203641da840527ba2b6a136c0d921362f545ec8b5717020eec1728405031e073c1ee812b009209b4599428381b230545ee83bb03aa4f745d78c3302622da40c784e502562d0c0d1c0bd034509362028ad2842f139461941fd880a2b2a0f2cb33168606461d88134815703345628c1d17c6064409880aa81d7056c37b804f02562d12027c02f004a1434285804e815730dc5b884ef01d603fc1dd80d90a1a14249ee8bb3025602ac5a241a38a1a1424055c15b23d21bdc105870b03fa0a2201fc0cd01b200fc5628c1d186e2f8c01283bb01fe03ac0558191817a04c45b840eb839a071c5cb902f176502ae1d180330a1a142436180ab01761c4c22b8b2301e64f7415881a1176500fe06680d90a1a142c28483a501a20eec075803f15522af40ea82b90f5a1d7c385838d00a2115c54780f327ba0ac40d08a9e807f063c1d2803301b2009405e803f026a06440e481cf174240bc5c0419180660e9409a850d015602ec22b8b0b01e64f74158921d174100fe05e8025031e0e940198bdd03aa00fc35b418f81f603f45ee417182622d5a09ac1d523aa0ae2083c131152d03ae075813116d103ae1d2850b0a1204c45ab82b90f5a1d7c1c6845b16d903461d2850b0a122f5460a82b90f5a1d7c1c6845b1831033606c850d0256041c0d981e505ee0eec1da8c1505622acc60e8b3b181e00940988b5f09de02f407e9219243a2c4c1658ba6817700bc22f80aa817313bc050409b8492067a01fc75f007d026628485070ad600749314095826a000202ad0fb174d0126018802d15c63c7c56d404583960612021c40515d100fe1d280b880231bdc237400180222fac227800117e900f606c810680030264024801117d60004586803d150214240228aab007e2d6c27780bd00863f4c7f3815b17de0ec415886f704560d845fd823d0e160f7491b8ba31706070c8e28bd2807f01145558283013200fc0008b0d005e143428580dd00ce4d0a022c09900022c340948b37008a04bc5ad404589de49e4025842680870e8c6928050807f00445f58001161a00940218045007e2aac0978b5b089e2fd42778095054101260088beb013601245ad8001161a015406e828280ab01245ad809900aa048c1468b3681330004586809588ba2fda02ac001161a00bc286850b16021b9c3598025051501260248bf080a3142c284845f0719012627980c5075a0004586859f17ed00460088bf50a0e142c02482ba80230124285850700222fec1d5836e80230124285850706de01441d3839f17e22fbc15f80a517760f140008b0d00aa05346528bd300222e8a02ac50d0a12034c55588771746092410b819e80931d6c3aa87131faa01241ce8051074e0eac5f88bfb00aa033c0698ae724d22aaa02ac001161a1434284814d194a2f4ca0c8ba2809301545ad87550dca0004586809517ea012406180c5051e02645dd8bf117462cdc0d980eb17a50126014875d00022c34017803d00a607040248bbb03a20bfc5e9404980022c34017803d0eba00a402981c1012a2fd43aa875f0a1614240c48bf100922b9c06692970321012604a8bf50eb21b443aa875f005202e45f7804901a2291c55540b98a1614241c54099817a04a455540958eaa01545ad8095166e01545ad87590f1a1d5c3bd86f900022c3401e858d0b02180c0948aab09de0fa460884cb098e3f943c2840a812b1b940008b0d0b122fda024c75d0eb60004586802f007a142428383b7252e070402980bb018e2b9c5dd836927ba041c0ef8bfb17462f4c0248b8280ab1d540148001161a00bc286850b025e048c5558b37009f019c06e86b0800300f42858507009e00045f58bf701e6115c02a8bef23662fd41d4836f0eae1dec270849480ab015402780ef027e2b9c079845700822cdc0008beb0a160e7c04a80b5051501565fb805509ca2d6a02ac00117d601545fa83a9009e142c284850701e6115c04c876117dd026602780f316b6026406180c517762fc41da81a28133013c079845700022fac02a8bf507523f4c5ad4055809e03cc0008beb0a12115c2388bf717de0e7c25987530f26015494e8b3680ab00045f5839f0a1212cc3a9824d16b600f40a28fe115cd000602780ef00aa2eec0008bf1018e)))) (q (q (q (ReplayFast.packedGroup 6 0x1540c48b908087010c0d193f1089e02f42868507172202942b08bc7019e083c578818500ca43ca021c50d0a12114c225844f163a02945e3812b1686019c02181e31c0e018410580cf0ad22bc2021cbc7150e014c5c881c3041e08fc6034003807e010c00180490096015c02881a280af07340e88b79173a089c703405181ee016c0958b2e809700fc00180490096015c27780f727e2014402a805700b602f40ad86f90e0604ac286850701aa2cc202dc0bd004a00bc286850b00ce013c06e86f70d6e1acc0ad86e7090e088202bc0e103ad014606c852280974fc40018049017a02942b08055019e015c0258b8715ae221c051404b817a009407b802f01c20b9c2868507041e061438087030dca013c37c87290d8209fc03c805100b62a0c025407980f2092c2278af080f304ac59c405b805e03dc38186c10df21c0437280bb00a2300a02bcbbf056a17c404c4055839a07445be404b80962ce2028c0f700aa160a024c043000604c45a793f116960734024404b86c2100c11e83ef00f61e7416f4049a7e22d2c2868507014a2d4c10781850e02013c068400380860f0c54f81dd00062a5c06b80348007016c0ab8043153e4fc454d81cd004e29d407b8057154603642918aaf056a000c02580b715164e3c116821d0092305c3808ab70ebe014202bca7501ee030c05d8003156e0ac411e4003890a142c2848057156e0e8c05d845f0006039a02bca7501c20d842a18403047a0fbc77483ff0f3a1d0c287847d152601e40bb8056808703dc01781c7056e010c385873f0dee02ac0658131152e030c17a844f157a43f454d8027016a1ada065c0430e26032c06680d081ab21cc59540d1825604c459340cd804a00bc286850b00ce037435c40cb804a010c38581c701ee00bc05f86b70dee1cfc15b82f5089e04ac07b80e102c602d624780a08157029415b8aa3016a2d4c055844f178d02d601283c301ae00d40f18b7d024602d459840ab817a13bc90c809982562cc202ac48702c101262868507041608b410e8227030a2a6c5a58a7b004a02f405d85b1171900fe559803f014a2f02021c1c7009100fe01f8042809314342849418807f032c01f8bd518461bdc37c870b1f9600fc5ea81d1017e0f0c28685090c1e443c5c4820b03c646b401a8ba7019e067c1248ae8807f0f0c095814d036207a459d80a50166033c5af8bc115d200fc58982fb00923f546fb8f331801012654286f70d9a2d64307910f182a2e2410590510bf900fe07a804f1fdd00b600080950a1a142c01f804915662f0401280bf005a30540988b5f00aa04ac59d806701322c4c01780f50155026659d8a850a12114460c843d089213942548623092e46cc07984f1093a0b0c2a68a5280ab30745e0813116be2f5404c8b1300aa032e0958b3a80ab03ec0e980bf004a14342848c230dee1be437d870b1f964434307910f181e2e2410591b3235a015204ccbc102622d7c5ea80fb017e04ac59d804f181900b6016804382622d7a016cc1d07622acc07e802d17aa04ac59d91f305fe292c78f81e1174e2e24018820f04a900b607e83b1090a2acc05f802505ce04d4068802d0086303a024c001012a00fc0248ac5154602640658aa902622a5c06180cc81972a8c098812b152629d454b80c309de035454784530896032a06ad27908ba2b0204cc09500b7113c55e40498002025401f809901aa012402d844f17b9016e229844b089e2a1c0654049890a04c4024812b08a6112c02d8a8917962dc40ef8b450c4603f405086f91f96183c7598b9680b7112c22983b100b629fc5a98623017a13bc42980f280b7112c229805b01fa29e4065c62305f1016e02d84ef09c22db202dc1d3017e0ec42258453004a016c53c862301e6115c363803300622d8c5a782c308e9016e0e980bf0762009489580a10df61bf488680cb143a2ea42028ada809312141dd813117722f8c5ab83b103a6063c0248035019e2b8c50e86fd01d501265ab80bf03a612140c780250776016c07586fb024e443402440eb96ae13bc242818f01410126024840517b1035606a8131004a04ac0f280bf01d62c8c57f8afd0762074c07e84ef23d2462c105820f00622c0c8d68b0481d702fc012802f01f203ac5938b4509de054a075c0f9005e02fc012850d0a16019c02780dd0dee1acc5ac80eb16e107965a98b31160e02f45ac804f0ded03ae1d881d30d810356098844f004a14342858bc7163a2da405f802f01ea04ac5a180670157013c06e86b50dee1b34379815b12162c8204cc001012a00fc05580d503ca1214098802516a602fc57f802f0131035600080bd03ca03fc27780d501d62c8a10bc6531ef107960c881d78256113c0b1c0bd163a2d0c008c04f002102ae0b180ab032304c42278b68815702ac01283bb01fe04ac0988b2716e22d4c15c80bf0f5e06447e5802d221e2b4c10780cf1696075c01a41cf80660e8c5d54163815604ac22781cf02c613bc10b41df89de30da0b1c0fb017a058c37c86fb1f961d8c0f282b9168a183c8f481df172d07965a1860f23d22e440efc20b2359073e0ab82e7178e2f2c277865d03aa0932055c0ab173a2ecc05f8131169e03340d1c44f175d033607d828081570b9c70e8025006204ac09884530896113c0558b53017e0262055c031004a143428480bd01f603340c880ab150e) (ReplayFast.packedGroup 6 0x2dc0128e57194e33bc03780a5005a3ab400885aa8013010c0108dcd17fe03ec73f800908d900f60108dcd1d5613942388ea10086115c01e8896808700844b6403f818602f405b8e57194e33bc215802c807b00846e68eab02b61bdc37e8fd50f2213542548d87028e051474c8cef168202741d2824b1d5a029472b403995b223d201ac021004a3732010c1231b0e008475480351d4e0eb475584e7025e329c1f280c11f9a4a0201ac039229a00f46c38eab0952008475484e1006a12f401c80ed0282265c74c869d14ae0cdc19d89bd264624d201ec0390272453201cc0390077048c6c34039806a040425e91931d5500d60788141027e33bc93580211d523aac34c80f31ed23a642708167025e059465385f725260914753807307ba0fa48638e9e804300840b380f10042059c755802109be13dc753845708e23a8401a81251b0e12f48c240358ed6329a010c03d07823f1c06b803b0082361c01a847308e23aac077813f02821a7425e84a900423a647508e7f007205549ee91a91d5a38bc1598537133100e624f8f09034a00e201ec03b0082361c01a84711d42115c7558ea7074200f409f8cef110a1e5494f403d81de00ee01a80ed1d56225c27182dd1d4d00d6078813f19de113c74f812f24ea329a018ccef1b9a39fc032807f002603ec061815928961be41248fcb1c5e020410591ad15b100860f08020804f04bc0168013219603240358031080e2ffc20081bf1c16072c01384051d4200cc75580b11b9a030c01d8e9f073e00f426f842f07da2eac07a8e7f006a354c0ed814f029638bc756934f1d3214641238926807b108475484e907461cda01dc0c90076431a018c0c90062431c097803b889e1402018ce9f006204bc6e64031806200b4009806b1e42382c0e590cb0416032475580af080a3a841228013010e39fc01d8897084213a4754403b8026030c26f842f07da03d478f8d53256609aa018d0cb03ee2ffc289402da1962ffc10f822f0a2500962728eaa8043382c0ed8e2f03d23ab402f803b0026009c0e08123025e361c6538ad9017e51b4368870518ae3a7c22980211aa6113c4568ea880432ffc60d844b1d32188c12380ef121204fc677401587460ea475083611d3d00462e48639070245447d88f151f39000e04a8001005a00fc0018011014a00545dc8a7f03d20bec2ac82c5238900560088015155205c40108ae3019e01840f18b810062014a010c021017e1434284806501021b44382870f004a2e049f8804b17410096286850700890086105820f1c0e2e0200ac3c3025605340d881e90166033c22780151e66008459c8a93159e2d0c03280fd0fe50086012804d0396071401081590dee3f546fb8ad727e22b6a010c1e91e6600845d240258896114c89591c50a1a0ac43118a7714ea067453e40218596471200ac44b08a629e431191c480230f0c286850b0a0e010c0178011002a0084095814d03622c9c0678a9700ce013c06e8ad3004a1ad438086dd22262d3c9f88b4b039621ca010c0150a1a14242838aa916ae035c46d8061174207040f18b81041e0614380870b009e067c5998245049216445714015804206c40528b528023010c1e18011007a005409580a516622df4024820b1c0d00f6551803d15510056013802f078614342858021025605340528b3100ce037400a86eb01ca0ac49944021814a2ee2008c50d0a0e030c0088027039600841078031030a1c14368805100a704ac5994051878604ac0a680cf00a5008601783c30a1a142c554812b029a2a4c06780dd151601a435986db0dce444c0728a9f056249c2008c3c300222aa454d814d0a4e0172008c0c30256008410580111c0e2caa010c12b078601245998b2b00a2053429387d30e1a033c0108fcb159e459c1ee939080a30f0c286850916662cac0a693f1019e2cbc567804b838a026a024c04f0d9a47f2021c3c316162a3c095814d03622bf405280cf15fe2c1c565803116064fc47038b050416387a018c50d0a0e072c10790f70c1d000e01f800300860294018813116a500c6286850703a2041c098819101a203fc0188049041e061487a946c80630f0c286850903c6149c3e993f11c0e00d40108b4f0416033c8b3803104aa2b4c1ee90ee809304c45a5404381f6010c54780a51546012c0248a9f0ac2033c545812b03062a4a025c70b0dee113c05c8abc8093074428685090342067c15882b3049203bc557814b1515010e07d850d0a12141c05e80430092012c0528051173a071c277812b1662056c8f492990dee1be437d820b07ba1c2c381877d0aa606845be82b1030e03cc17484570925014607d84ef01421bdc37c870b1f961c0c028812b165e47a43078b2104162de41ee855280a3074428685090a0e06840cf82b1056609240778055210206141ee8051107248da02ac20b041e381c028cb8702962b5a025c043160a029458381c7004a03ec286850909de02840e786f7162e1c2c0cf824903f9012602193f10092012c02880a5160d01469f88b0300921434283820f030a1c1436891fd02562bf2025c0bd0a1a141c0528561019e012c0958051041e061438286d123fa014ea338ace80a30a1c56f404b8ac2033c05293f116fa2b5c0328a7b017a009407d8c230fe61bec5c3875105aa08f45c64049814a0152021c043038207340e3805727e2)) (q (ReplayFast.packedGroup 6 0x225401a8089112e007400b84bf0486224200ec033006a022444b8f0b112a007496e8038806b00cc785803500761274103403b802e41f201ac8a100663c2c44a84c3040e224424e8fed002e227c44c88750426228a019c89f006a3c2c1038041111600d401f87e900763c1c3f788a10c523c2c44a866b10ea12d414a8033112610dc32091730d92226c9a49366806701044458035007e1fa401d87ef0e761fc43d488a10b6e085c39680e1070a110c44d91230666421442b803310e1010601a88a11e16225402084c31121010643a8035007e1fa401d87ef0e6a1fc47fd801910d615cc34888990c720e047778ff70b9245440bf80f105fe009c119887c807f22843148f0b112a130ca0a8891096a00642b9403b914618f42eb80350d4e3c2c44a8ed90f4646f49e0833304c641f421d93d71136155c29d8443070a11e423d8f2d0cb60d5428086cb0082425a01acf0b112a00d444b803f00760f24448837b26d900fe44f8035112e230c451863d0bae21d4316891310d616ec31b8f0b112a200c400879b0f861f6434888991716222c1aa93b1052a0ccc120803d11363eac76892f304063eec096403d8c7a18b42dd8557034e4c9c9a592130cbe09f413d85fa8077227c01a88971186228c489886b0b763c2c44a866b1db21e8c8de93c1066641f421d823711364b1422181ef03e20e14438888b1e5a0cb481940359e16225401a8039897e224201ac4df122621ac43a866f23564b749ed831f11160a5400888990bea06aa019c34d10f900c60f89405042a00c439786d480635014041821a80230f2c7d88eef0fce1a342f18010805f0cc48668004805b0fd4931817a80530c4c4ee400980be0022013c62d055100961a581b4804301ec0ca401582ce2192007c79905490036336831c801714d442640098c720dfc94390e4800b002401d80051aa60374007800d00163a7a006c0051aa6113c75486651601002e004812f194e019c00780051aa6037400586cd0dde0032005c3e900163a9c0028d53248e4a8c02380bf19de038c72b80151d524884016401580163a9c00480051aa60f040d981d90379003e37386f1000a354c06e8009025e329c033800d821212a4755400b800a354c0058d8701ba002475584a9025e09bc653400b824600266e68eab09ca00342278e9f1ede11240048eab1b9a00146a9800b08ae119423384631d42005406280b7001d00560028d5301ea056c37b86f90dca3f2c00a8129194e49449238021258d005637c878b0dee1bbc75580011b0e12dc254817912ba295408583e70c39002e6e680051aa6005493c800b0252361a00ac0c5017a02dc7538ca719de009c1ee8405244a3a82007c0311d4d002e0028d531b9a03d46538c1107d208aa004cdcd001200340028d5301ea056c37b86f90dca3f2c00792190016038a007c00d002a115c75580051aa61194750800f1b9a03d4004815b0df200bc010918b03824a5c2278e9f0a0649440698ca6801f00a40074021856200146a9844f1d3e0eac7568f1d238a06f200ac0051aa6373407a800902b61be47e586f70dca003493c91df0017361c0058129194e491c007c44f1d3d003628080050cca3aa46e68eab000a354c07a81e700da3a9c58082210016361c0948ca7182202f437c822b1fa63f2c1ee83e9076200540408e9f1d5a48dc29f8ad8800b0084002800d0d3204dc00680210a01003600280f3006a00140108dcd0562003c2518009004a0b5c16c82cd1d3238bc73f81c701f6057437b8fd50e1600342278cef1d3e140c1f6802d880a3a82012c0211b9a001400784a300120ac401a8bff005a056c37b8fd50e16009473f844f08a211242fe8e9f0a06192c1698e991c5e071c1f6800d1d4200c62028cee804b2ffc012402d804237345ff80fb1cfe009616285fc801f00d40108dcd17fe0e741de83b707820f1474f8ea11d4e3ab40148033018a003c8c580fb04e639fa007c1d5039239fc1658e2e8013031401f8ea6800b003c74f80051d4e3aac0108dcd00123aa427480fd018a115c1f08192800b002475480211b9a03f422b8eab09d2003c74f83a9092a1df437d80051d4210142e98cee801f001475084771d5600846e680091d5213a4021845717fe003c1ee80251d4e0fc465383810ab200b41538c35033600e2016c9f9274e02942028030804b03f40628192801f00147508361004237340048ea901fa3aac274845717fe1e0431c80251d4e03141d68193092a1de4007802d219606dc2e58408805b0f946534025800a3a841b087810c7200846e680091d5203f475584e9080a33bc00786f70ba5003e0218eab004237340048ea909d2225c0768cef016e0014750847708ae3f543c890bd013a136c6c382450d12051c08d85ec800b00846e680091d5203f475584e90086115c1d184950ef21dec3af8fcb18120e2474f800f004a3a9c016800513f100b66e683dd07e221fc6534005804a3a9c22b80091d520e8c0108dcd01fa3aac27484950ef21d7c1c4835b18123a7c1c7877f007a001406180bd016e395c653802d19dd00f60e0855d01d23ab400992370396382a012c45700123aa41d180211b9a03f475584e9092a1de43af838f0a6a302474f877f0ede031413884250382156c7738eac8013115c2388ea100123a9c227927f1d3d002602180211b9a002401e80c3017a) (ReplayFast.packedGroup 6 0x1ac21d831f05220bac4d69053097e2692001c04f122601a4785862d00020dcc197816d099e17fc18f800325ca425417187fb10be18544b940038002013c1b980691e160cbc26785ff025604c400b802700064252013c031090a0004027837300d23c2c19786370912019c8268367087617fc18f891302da18f431687fd0ff63fec3cf851f00aa171c8298027097e25ea018c001009e0dcc0348f0b065e133c2ff831f122605b431e80170c5a01bc19994071ebe01d417782e910be0a540f880730ffa1fec3fc879f0e8e197c1848551020a01dc38d8ffb03e2244c00b846b1e9a260c28381810d2216fc1f5803080ef19a42c385db1fb2261421b8173047101ce000804f00d20dcc7858073065d01d60008069009e0dcc785832f0c7a18b433187d91db201ce550826080df18f4316909505c61fec42f907680db196c2ed8fa30ffa08343fd406b8cb60a4a034c0011e1627c44fe8069097e274a034c0010485019e4d382ab12f901961ba915280c300048c0405f934e3c3425f85511f620822027c0011f35007631691791941003e00789a9003a005a007c05f0416279c00780610e9a0d3402787f70e1101864f38321052a1804027d2e713d5003e4f68321052a0c0419789f1009e06ac2a88555001d017e48988f280bb3a4c2548d80800318dc04480011181015e2eb86a10bdd013e31e8321052a4354491404785121fdc0094041821e00fe054807c807b04f44784035827a269a007d10913d1000e19992fc80033c2c02b8035008e00041a0832b00062864480800f1716281a007c9e30c8227c421b866b12a6157c00787c70af24e0c4984003800200d41a0805709be000c4ef803d0e72270a01ec63d065623c4415882d1286175c01e8b8b13b100f6316855f04c9000e02b85d700023c2c195803506020ac43238003128a27b4419883111e618b401e89c517164b9c4f394570d2209e45e483530f361e64246848b05de107c76c87c70d863d442bc874f067900f639c8000800700d400080030202015c2eb832b201a1ff47fd813b007e00f44e788fd1fda4c4c0998a02807f1ce44a0403d80ae00d40008003020204ec2eb900d0ff610dc32386690c6e003c19691c11a9e2722001c637053605ba000cf0b00ae00d402384df00be00044db89b3135224f44d288231042175c2dc891311d6005c3ee89a7201a3e243fe87fb135a1c6c3db879f23820c7c001803d135e1a4c48d827700b9000e2eb900d0ff61e7c3fe87b70f5204ec26983c90b7218f430280df052e1eec1f5891b03e61a4c4d7862d0c7a155c2219351264e4d2c909865f070e0714178911e8003011c01a80571e16017c48980030b8e010400089ed139e23f450183c903e210c401f89de8003094c02380571226000c33e85c7008216cc01a8f0b00be18dc00088f30b3a23bc7c4803f11e100060f88321094200044e489e71132457c3ee89d8808328644a989010942281a001c913008e00d402b8f0b00be022476b831f008228644a989d313e218b414a85b9002e059c3ee89e30c8210dc27f800308320ccc1a5938b287624c43e2937680071f744f18437143219040b389d3079224040f8831f0cda13fc095815121964bf42dc8289287624c42ec916f15460fa40014041802e3b5c18f89131e16015c01a804702ce1f7410485b9008227b402789df0792457c17e850900ca24b2020c5b90c3e19b431e8ad100c2248c1a58693008227a2030c61f0c7a2b4431685b9052a1f7426f83c900c2019c032c69300c9019e1e485b90bae19b426f8921101a202c468900d086e134c09d81f10ff6040c082916f087214349f940659252276c1a58fb70275018631682950bae19b428481a7105a20ac47881f127da4b143f087c30079017e00b808902ce4db202ec1a90581015e48988fb00ae26c40238a15142218f401a894d052a0c8431690d512563c2c4f58017027a27740d386931411015e01a8f7b002d011600b93c9022201da013c79f0e6a4fbc80d8026806b005c022832d022200d2022c0170cde011c02b85c723820c7c02d8261122605b42dd805d008a1fec3cf87350c3e4fbc01385510ce5011608c82ad278246f419992e5188e046433488790bd608044d7804502e60cbc26989a680bb24ec023805723820c7c02d8261122625cc0b681192762482c0b392e5066613e202dc1191366262450885d727a2017a02bc0470232015c4d989891406284419b919f0a0e175c3fe87f90e8e016c02e805f922623f202ec43527da299c1e384b10202474202dc0470232015c4d98a111312467c3fd8a03053219a443c8a8d129d015e00b80471226098402380550abe18ac08c85d7011205b40b384ff0c3e10641344055935a0aac4c140538d4e011c357405183de07d4475404f922623f40f781f1125a4c244d9404d83f20a740c540298052004a025c2950c5a3f62024c111002d011e351808d002d01162f183d50722421c01083950239010e1e481f1052a141c316863d0cd20c2c8b787bd095e3d62020c5eb040100fe3ee8016807724c401589170c921e3a015c03b1ec624a401584df09a201d4490402b802e249401d802b1242134c114402b9ec600ac494403ba12a24b201cc747060a458c497891311a100d608f809e80670de40458022804b009476881ff04063d2200ec111013d005e44e80331e16))) (q (q (ReplayFast.packedGroup 6 0x8e402a86ab00f101c6040874d00e201f2040d11b115101e62698ab500690156454807d00aa187c038c4c110d1015602a807d00e20064261888c80e301f419388fd05d2022202ac07d01020c8c42f403b80e200ec98689228077022c498803500aa245408880711dca234477687e91db200ec3f78631040a4efc49081b9122e4e8449493cd012101c604580350666015401d87f90d7624540388eed063e234400c81af00f2247a048c09111a9008e14f8022803b18c400e400f8c32003a026c5cb0099020e0418098800318a4000400b8bae3d8c3fe87b70e4609442c2824f012e09149bf800a813b009c3f14035804e027400b8167206200d404f84c3139902764fb809d013f3c2c4f5409d898200d204dc01702260082004c5cb1ffe0634004837902d2008c08a933080e701cc26184c512b902660408944810b16dc333863f0aae175431691bd0f9a0c6c02b8bc3010a1fec0e284ed018e0bc4151845910b5023600f808d065209d47ba8095939e130c99089ec8123082c046408f8e4a0092046c0270605022e14280168023009c00840898422016a036c06d05d90006000834e810f00040904083800208c2040c001044901fe000819880fb0004444407b800208ea03cc001110501de00080da80eb00040cb4073800208d2037c001012101b6000902880d7000452f406980022992033c00114090196000884680c7000447f40618002274202fc0011091016e000898a80ab00044974053800229ba028c0011469013e0008a5c808b00045064043800229a2020c00114e100f600089a2807300044da40378002286a01ac001142500c60008950805f00044c9402d80022562015c001146500a60008a58804f00040294025800227ea010c00113dd007e0008a16803b0a5433387fb0ff23f6435d940280370004017400d80022782003c1152075000e046800180060004006801b128601a44898007003d006e489801d1429000600680010cde1a240128003008a18dc2ff831f0036250c49e894f099e005c155893b00d60a4412f813d1229006e7858003128900461448028801b00940018f0b128a18dc001800d00d2253400885cd1a9e253c010801b12910086244864117ce0d9c8164011800612fc4a0400d8c8e133431b800308ae244c3378021097e120c6a78011063e0cb446c8949127a1a3c2df81f1001a1fe449d80170e8e0c1c25682fd25a22454349894a8043000c010891506720cec49e80171ef624ea010c68908ae008425f8208804317ac33785cd0796008428781ff00ca008a012c0010006251a00ec007002d003e03185468007005c001800104ba04c42ff400d866e4b6477587be8007244c0018017001a0004001801d1416003c4ef8913002e446c4f688fd0d12176c027900d136640148c08a02801f0004001801d1416244c4fc8017223627b400788fd04ba013c50c85ff136619142ed831f011e4f44496813d131100760008003122627e400b911b13da003c00e804f143217fc4d9831f052a097c496800113f21ab402d80250059007600089f91226194482c8a1126e20a240b5810c801f133c006c0071431000e001825d002d000e48980690c7a3c2c00b862d009e000c013802b001a23ac4d484cf0062003c4d68693135e3e8c3fd879f0cbe198c02f855105ce3d348d682da801f003c00e4031891200d2007c5510aaa0c52006c0690056009c00189130c7a3c2c00b862d052a003c47984cf006223dc283803711e2122421b81a7001a4d6447c40378876009447c855500d900c60008913001e3c2c47985ff063e0a5400b8003004e145c01c84370079003e01580170006009c1a5891300d23c2c3168031001e1a4c4f48037027a275201bc1ed0aa211ac7a6403186420a54034802b002e000c013834b122600c401c84350c0610dc028804108d60f6c9bd89c9006e454a020c0410085014626781f10cd20f242e2813d0d26099c4ed40418c6e19bc1c0837513b201040a14043827a120a01cc02b00d2133c01380030c7a005c316817d097e00e439880510086272c012848280870e040214051802e000c013862d055e05fc9bd80438d2627fa01cc6691db241ac364403186420a5431e86690c5a141c0c088b9064207c414a862d061a1d2425583088057013c48980691e16000447a89e513560c8435689f723563db42eb93b9138e010c4f94027809e244c034863d0002009c47a89ab0c162492013c0270006013c034863d1e1600ac01889a90432246a015d397005500c60138069009e3c2c42c8aa10159009e02789130ff21d1c013800111ea26ac2fb9162804f013c0348f0b004e00c442c89a88063009c034891300620a5419c88d10642244c46882eb00c2249a018c0690006013c48980010cde23ac48d85df00a218dc2ff831f006201ac14882eb00c226b2018c001009e17fc18f891311d6208c03487fb0f3e1ff438d8ffb0c7a18b44d3805f0912196425f8f0d135a198c1d28054804f01a43fc87470ff61e7c3fe871b1ff6013c489863d1e1618b40008039004e00c441188eb1236269c02f85df00a2122432c84bf1e1a17fc4d68663074a0c7c02ac1810b7e159428f82f1280a0d748b44031800200c201cc2591351009e03487f90c7a00040138031807207ac5684027800201a43fd879f0006013c489863d0c5a19bc47586370bfe) (ReplayFast.packedGroup 5 0x3c2c010813b020200ac00d806d002a005a015c437004a007c31e866900ca017c002818d057a00e41bf804b02d20072009c00d003e00c431680370c7a009c24484d120aa4e143fd80670f3e18e4524802b1e1a015400585510aae02240268013008a10f40c680a70c66442490f9368807b2a84010809b097900ee80680339e160082017d08b001900b6018851b19420d9c18b8062805700c431693850cbe4584033401d8a1a142c0af8b48802712fc010400b806a01f44e980350016007400b400b8016005c0028027002a0a24009401d80161a24356807b02221fac08b834504b6004e9fb8012801700d400e89a500c216dc003800a803b0074785802f1386134c4e2401d802e14ac015802d134a018409e8035138640f43238437003a094a017c017027a00aa016c9c700c21304295402b92f6269415689ce8053253c193801e801717e448f40078646020a002c0350092022c002903b05360462002c007003200141948094801310dc99a8310800b024c002863d0bae00ac194800704ae16dc1b592e9237a130c2629321004e2794419883113ce021400489e90aa215c42b781690a09001619493210009001e0fd8007005a00a408b802b005e013c01e80330aa2010c269801713be3ee44b1803b00fe422c199808d00160102021c5510c92045c02785d7011601ac34587fb0012014c03b8abf086e4f5c4ef4033805e00f40168649003201442dc80171f72258c199808d063500be001802d005618b42eb8029002e3ee40b38333004e233c4524029805200b60458036805300640308019022e00b42dc802901220ccc017806f00ad00be0fd86750aa2157c2ab80690086172c31c913300b100a6048841d0b720ca400c8117005a18f42eb83331e9e4fa402b87fd0aa21edc9758275097e00a431c82bd231244cc019402d809e014425f89f8805700c4129801906524c8403940098c720ca48998008800b006400286290c5a00b2002c1fb000a001e97f8016800b000c00280970abe154400c89c90c7200ac15e9133000e06ea015c5cb000a00640fd867505360a7c04c802d005e0ba404b855700b200aa04cc0050032250414d801910ba00644e2829f00320ca426080970aa200244e340979786024e19980919f72005a002c08b0032274a000c22312920064000802701060012000c5b5129e157c111800101260c7c04b90450a3a0d9c0bf83f7035a106413a857f0f8a1aec0484097863e16d43cc87ef012319e4018408980da006c84c80168103009c0a4407d810e005a03cc64709a618c455a407193e226a47a0897e8007015400188a880ab22a408c80810e9a01f412b8071013a)) (q (ReplayFast.packedGroup 4 0x23c03c8946802b022c00689fd00164324045890100123fb44a98a07115e2862009c6bb0012002c8648fed0026236447b821311f9004e004864700163fb42408ab50bae3bb44a48c250051003626080088003002c00b8001000f10ac0404001802e021c18086ad0036005c043800b07960c0400485b70982415c4fe8001044610642eb80071e822b340ba8981124a1a4c907400b80fa005c004800d1e16002c00984c3004e006c00a804680273c2c03d400d9e16002c004800d098627c2006c0051e1600242db800d128a26a40388acd124607dc00b80090b6e451c3f48ed90fde1e7c3f887b70f522b3449186310bae0d2c9b589e90a1219147d1861d086a004c32d90b513d9004e4ea84610a7a4b6a006c0090986002a004c017010e009c00f8037006218b4004801d007a1ff47fd87b70026022400691650016088c0338075005900360048457003e15442ab800c8027007c01b8009003a00f43fd879f08ae00c43168012803b002401380250fc6005a009c05b00064fbc9a58551001b00bc0224009803e00c431680370c7a175c013806500be0034009802500761fec3cf80210cc201540448005007200cc14a862d0c7a19a421b80090096005c0808167003900862a8801f0abe019c7d8800b006e175c0068013004a00ec3fd8031004e) (q (ReplayFast.packedGroup 3 0x11044a286311dda3d1c3f8849f1ff600fc399861100460ddc4f38e97194227a42a885e5001d001e0018001000a005c84c8006800b0014001cf0b00fa000c000800b001227c400686ad219223cc85493f5002d003603e800113e2175c00180090b6e27b4197801106462b348a3801b06d6248c3f88017066607dc3d487b726d60032008c0011289003635489e8800f009c023400385a20006005800d0002000c4d58007002d000e0088027002e04440dc800305f20172008c08b094a002c00483cb002a006400e842b002623c44a18eed0fd23b643ef907d1efe0042009c5d7201a134c3fe80130ff10076004800d13ae) (ReplayFast.packedGroup 1 0x1a800b000645140018005002e04440458001001600242db89f111e6175c003897f0c92)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok30322 : (runProg 6 (evenMask 217) (s30322,get4 s30322 0) p30322).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit112466.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H4_R1.H2 := by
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
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z13 := (m.upC 0 0 [4, 16] (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
  have Z33 := (m.upC 0 1 [16, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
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
  have Z148 := (m.upC 3 0 [1, 7] (by decide))
  have Z149 := (m.upC 3 0 [1, 11] (by decide))
  have Z150 := (m.upC 3 0 [1, 19] (by decide))
  have Z151 := (m.upC 3 0 [1, 35] (by decide))
  have Z152 := (m.upC 3 0 [7, 11] (by decide))
  have Z153 := (m.upC 3 0 [7, 19] (by decide))
  have Z154 := (m.upC 3 0 [7, 35] (by decide))
  have Z155 := (m.upC 3 0 [11, 19] (by decide))
  have Z156 := (m.upC 3 0 [11, 35] (by decide))
  have Z157 := (m.upC 3 0 [19, 35] (by decide))
  have Z158 := (m.lowC 3 0 [2, 1, 7, 11, 19, 35] (by decide))
  have Z160 := (m.upC 3 1 [2, 7] (by decide))
  have Z162 := (m.upC 3 1 [2, 19] (by decide))
  have Z163 := (m.upC 3 1 [2, 35] (by decide))
  have Z169 := (m.upC 3 1 [7, 19] (by decide))
  have Z170 := (m.upC 3 1 [7, 35] (by decide))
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
  have Z249 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z250 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z251 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z253 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z254 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z262 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z263 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z264 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z269 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z274 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z277 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z281 := (m.sepC 6 (by decide))
  have Z303 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z304 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z306 := (m.lowC 6 0 [7, 2, 14, 22, 38] (by decide))
  have Z307 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z309 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z310 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z315 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z316 := (m.upC 6 1 [7, 14, 38] (by decide))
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
  have Z372 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z373 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z377 := (m.upC 7 1 [3, 15, 23] (by decide))
  have Z378 := (m.upC 7 1 [3, 15, 39] (by decide))
  have Z379 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z384 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z404 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z485 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z543 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z551 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z554 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z555 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z563 := (m.upC 11 0 [15, 3, 27] (by decide))
  have Z564 := (m.upC 11 0 [15, 3, 43] (by decide))
  have Z566 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z618 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z619 := (m.upC 12 0 [4, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z622 := (m.lowC 12 0 [13, 14, 8, 28, 44] (by decide))
  have Z623 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z627 := (m.upC 12 1 [13, 14, 4] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z633 := (m.upC 12 1 [13, 4, 28] (by decide))
  have Z634 := (m.upC 12 1 [13, 4, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z639 := (m.upC 12 1 [14, 4, 28] (by decide))
  have Z640 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z641 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z681 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z684 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z686 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z690 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z692 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z695 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z732 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z733 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z734 := (m.upC 14 1 [15, 12, 30] (by decide))
  have Z736 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z737 := (m.upC 14 1 [15, 10, 30] (by decide))
  have Z739 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z742 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z743 := (m.upC 14 1 [12, 10, 30] (by decide))
  have Z745 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z748 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z753 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z754 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z755 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z756 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z757 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z781 := (m.lowC 15 0 [14, 13, 11, 31, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z784 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z786 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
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
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z891 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z903 := (m.upC 17 1 [19, 21, 49] (by decide))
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
  have Z944 := (m.upC 18 1 [19, 16, 22] (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z947 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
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
  have Z1033 := (m.upC 20 0 [21, 4, 52] (by decide))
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
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1090 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1093 := (m.upC 21 0 [17, 29, 5] (by decide))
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
  have Z1150 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1157 := (m.upC 22 1 [23, 20, 30] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1160 := (m.upC 22 1 [23, 18, 30] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1163 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1164 := (m.upC 22 1 [23, 30, 54] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1172 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1178 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1211 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1289 := (m.upC 25 0 [24, 27, 29] (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1346 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1347 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1368 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1374 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1377 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1386 := (m.upC 26 1 [30, 10, 58] (by decide))
  have Z1387 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1409 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1410 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1419 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1450 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1474 := (m.upC 28 1 [29, 30, 24] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1505 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1593 := (m.upC 30 1 [28, 22, 14] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1596 := (m.upC 30 1 [26, 22, 14] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1668 := (m.upC 32 0 [33, 40, 0] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1700 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1738 := (m.lowC 33 0 [35, 37, 41, 49, 1] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1779 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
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
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1935 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1939 := (m.upC 37 0 [39, 45, 5] (by decide))
  have Z1941 := (m.upC 37 0 [33, 45, 53] (by decide))
  have Z1942 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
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
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2060 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2065 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2097 := (m.upC 40 0 [42, 32, 56] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2123 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2176 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2178 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2182 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2200 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2202 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2208 := (m.upC 42 0 [46, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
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
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2263 := (m.lowC 43 0 [42, 41, 47, 35, 59] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2265 := (m.lowC 43 0 [42, 41, 47, 59, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2297 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2299 := (m.upC 44 0 [45, 46, 12] (by decide))
  have Z2302 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2304 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2308 := (m.upC 44 0 [46, 40, 12] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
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
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2424 := (m.lowC 46 0 [47, 44, 42, 62, 14] (by decide))
  have Z2425 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2426 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2427 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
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
  have Z2497 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2499 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2500 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2502 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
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
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2598 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2599 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2601 := (m.upC 49 1 [51, 57, 17] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2605 := (m.upC 49 1 [53, 33, 17] (by decide))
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
  have Z2647 := (m.upC 50 1 [51, 58, 34] (by decide))
  have Z2648 := (m.upC 50 1 [51, 58, 18] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2662 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2667 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2668 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2671 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2672 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2673 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2675 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2677 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2678 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2679 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2681 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2683 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2684 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2689 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2690 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2695 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2696 := (m.upC 51 1 [50, 49, 19] (by decide))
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
  have Z2723 := (m.upC 52 0 [53, 60] (by decide))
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
  have Z2760 := (m.upC 53 0 [52, 49, 21] (by decide))
  have Z2761 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2763 := (m.upC 53 0 [52, 37, 21] (by decide))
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
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2844 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2845 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2846 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2848 := (m.upC 54 1 [52, 38, 22] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2914 := (m.upC 56 0 [57, 58] (by decide))
  have Z2916 := (m.upC 56 0 [57, 48] (by decide))
  have Z2918 := (m.upC 56 0 [57, 24] (by decide))
  have Z2920 := (m.upC 56 0 [58, 48] (by decide))
  have Z2922 := (m.upC 56 0 [58, 24] (by decide))
  have Z2926 := (m.upC 56 0 [48, 40] (by decide))
  have Z2927 := (m.upC 56 0 [48, 24] (by decide))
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
  have Z2947 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2948 := (m.upC 57 0 [56, 59, 49] (by decide))
  have Z2950 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2951 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2955 := (m.upC 57 0 [56, 49, 25] (by decide))
  have Z2977 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2980 := (m.upC 57 1 [56, 49, 41] (by decide))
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
  have Z3072 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3110 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3116 := (m.upC 60 0 [62, 56, 52] (by decide))
  have Z3122 := (m.upC 60 0 [56, 52, 44] (by decide))
  have Z3123 := (m.upC 60 0 [56, 52, 28] (by decide))
  have Z3136 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3142 := (m.upC 60 1 [62, 56, 52] (by decide))
  have Z3148 := (m.upC 60 1 [56, 52, 44] (by decide))
  have Z3149 := (m.upC 60 1 [56, 52, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3195 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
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
  have Z3244 := (m.upC 62 1 [63, 58, 30] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3331 := (m.conC 7 (by decide))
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
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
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
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3583 := (m.bitC 27 2 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3730 := (m.bitC 43 4 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3743 := (m.bitC 45 1 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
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
  have Z3839 := (m.bitC 56 3 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z4069 := (m.poolC true [14, 31] [1] 0 0 (by decide))
  have Z4071 := (m.poolC true [14, 31] [2] 0 0 (by decide))
  have Z4072 := (m.poolC true [14, 31] [2] 0 1 (by decide))
  have Z4139 := (m.poolC true [21, 31] [2] 0 0 (by decide))
  have Z4140 := (m.poolC true [21, 31] [2] 0 1 (by decide))
  have Z4201 := (m.poolC true [22, 31] [1] 0 0 (by decide))
  have Z4203 := (m.poolC true [22, 31] [2] 0 0 (by decide))
  have Z4204 := (m.poolC true [22, 31] [2] 0 1 (by decide))
  have Z4261 := (m.poolC true [25, 31] [1] 0 0 (by decide))
  have Z4263 := (m.poolC true [25, 31] [2] 0 0 (by decide))
  have Z4264 := (m.poolC true [25, 31] [2] 0 1 (by decide))
  have Z4320 := (m.poolC true [26, 31] [2] 0 1 (by decide))
  have Z4336 := (m.poolC true [26, 42] [2] 0 1 (by decide))
  have Z4340 := (m.poolC true [26, 44] [2] 0 1 (by decide))
  have Z4352 := (m.poolC true [26, 50] [2] 0 1 (by decide))
  have Z4356 := (m.poolC true [26, 55] [2] 0 1 (by decide))
  have Z4369 := (m.poolC true [28, 31] [1] 0 0 (by decide))
  have Z4371 := (m.poolC true [28, 31] [2] 0 0 (by decide))
  have Z4372 := (m.poolC true [28, 31] [2] 0 1 (by decide))
  have Z4423 := (m.poolC true [31, 37] [2] 0 0 (by decide))
  have Z4424 := (m.poolC true [31, 37] [2] 0 1 (by decide))
  have Z4433 := (m.poolC true [31, 42] [1] 0 0 (by decide))
  have Z4435 := (m.poolC true [31, 42] [2] 0 0 (by decide))
  have Z4436 := (m.poolC true [31, 42] [2] 0 1 (by decide))
  have Z4437 := (m.poolC true [31, 44] [1] 0 0 (by decide))
  have Z4439 := (m.poolC true [31, 44] [2] 0 0 (by decide))
  have Z4440 := (m.poolC true [31, 44] [2] 0 1 (by decide))
  have Z4441 := (m.poolC true [31, 47] [1] 0 0 (by decide))
  have Z4443 := (m.poolC true [31, 47] [2] 0 0 (by decide))
  have Z4444 := (m.poolC true [31, 47] [2] 0 1 (by decide))
  have Z4447 := (m.poolC true [31, 49] [2] 0 0 (by decide))
  have Z4448 := (m.poolC true [31, 49] [2] 0 1 (by decide))
  have Z4452 := (m.poolC true [31, 50] [2] 0 1 (by decide))
  have Z4456 := (m.poolC true [31, 55] [2] 0 1 (by decide))
  have Z4460 := (m.poolC true [31, 59] [2] 0 1 (by decide))
  have Z4461 := (m.poolC true [31, 61] [1] 0 0 (by decide))
  have Z4463 := (m.poolC true [31, 61] [2] 0 0 (by decide))
  have Z4464 := (m.poolC true [31, 61] [2] 0 1 (by decide))
  have Z4465 := (m.poolC true [31, 62] [1] 0 0 (by decide))
  have Z4467 := (m.poolC true [31, 62] [2] 0 0 (by decide))
  have Z4468 := (m.poolC true [31, 62] [2] 0 1 (by decide))
  have Z4484 := (m.poolC true [37, 44] [2] 0 1 (by decide))
  have Z4488 := (m.poolC true [37, 47] [2] 0 1 (by decide))
  have Z4496 := (m.poolC true [37, 50] [2] 0 1 (by decide))
  have Z4508 := (m.poolC true [37, 61] [2] 0 1 (by decide))
  have Z4624 := (m.poolC true [44, 47] [2] 0 1 (by decide))
  have Z4632 := (m.poolC true [44, 50] [2] 0 1 (by decide))
  have Z4644 := (m.poolC true [44, 61] [2] 0 1 (by decide))
  have Z4656 := (m.poolC true [47, 50] [2] 0 1 (by decide))
  have Z4668 := (m.poolC true [47, 61] [2] 0 1 (by decide))
  have Z4676 := (m.poolC true [49, 50] [2] 0 1 (by decide))
  have Z4704 := (m.poolC true [50, 61] [2] 0 1 (by decide))
  have Z4906 := (m.poolC true [14, 21, 26] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [14, 21, 44] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [14, 22, 31] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [14, 25, 26] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [14, 25, 31] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [14, 25, 44] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [14, 26, 28] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [14, 26, 37] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [14, 26, 44] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [14, 26, 49] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [14, 26, 50] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [14, 26, 61] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [14, 28, 31] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [14, 28, 44] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [14, 28, 47] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [14, 31, 42] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [14, 31, 44] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [14, 31, 49] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [14, 31, 50] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [14, 31, 55] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [14, 31, 59] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [14, 31, 61] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [14, 31, 62] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [14, 37, 44] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [14, 37, 47] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [14, 37, 50] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [14, 37, 59] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [14, 42, 44] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [14, 42, 47] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [14, 42, 62] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [14, 44, 47] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [14, 44, 49] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [14, 44, 50] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [14, 44, 59] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [14, 44, 61] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [14, 44, 62] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [14, 47, 49] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [14, 47, 50] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [14, 49, 50] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [14, 49, 59] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [14, 50, 59] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [14, 59, 62] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [21, 22, 59] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [21, 26, 50] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [21, 31, 50] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [21, 44, 50] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [21, 44, 61] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [21, 50, 55] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [22, 28, 31] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [22, 28, 47] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [22, 31, 44] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [22, 31, 49] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [22, 31, 50] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [22, 31, 62] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [22, 44, 47] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [22, 50, 55] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [25, 31, 50] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 61] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [25, 49, 50] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [25, 49, 55] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 61] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [25, 50, 55] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [26, 31, 50] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [26, 37, 44] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [26, 37, 50] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [26, 44, 50] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [26, 47, 50] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [28, 31, 42] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [28, 31, 49] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [28, 31, 50] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 61] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [31, 37, 49] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [31, 37, 50] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [31, 42, 49] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [31, 42, 50] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [31, 42, 61] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [31, 44, 50] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [31, 44, 55] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 61] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [31, 44, 62] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [31, 47, 50] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [31, 49, 50] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [31, 49, 55] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [31, 49, 59] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [31, 49, 61] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [31, 49, 62] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [31, 50, 55] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [31, 50, 59] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [31, 50, 61] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [31, 50, 62] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [31, 61, 62] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [37, 42, 50] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [37, 44, 49] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [37, 47, 50] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [37, 49, 55] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [37, 49, 61] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [37, 50, 55] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [37, 50, 61] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [42, 47, 50] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 61] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [42, 50, 55] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 59, 61] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 61] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 61] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 61] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [44, 59, 61] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 61, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 61] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 61] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 61] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 59, 61] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 59, 61] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5874 := (m.poolC false [5] [48, 60] 0 1 (by decide))
  have Z5878 := (m.poolC false [6] [48, 60] 0 1 (by decide))
  have Z5894 := (m.poolC false [15] [48, 60] 0 1 (by decide))
  have Z5898 := (m.poolC false [17] [48, 60] 0 1 (by decide))
  have Z5902 := (m.poolC false [18] [48, 60] 0 1 (by decide))
  have Z5906 := (m.poolC false [23] [48, 60] 0 1 (by decide))
  have Z5914 := (m.poolC false [29] [48, 60] 0 1 (by decide))
  have Z5918 := (m.poolC false [30] [48, 60] 0 1 (by decide))
  have Z5922 := (m.poolC false [33] [48, 60] 0 1 (by decide))
  have Z5934 := (m.poolC false [43] [48, 60] 0 1 (by decide))
  have Z5946 := (m.poolC false [51] [48, 60] 0 1 (by decide))
  have Z5953 := (m.poolC false [5, 6] [48] 0 0 (by decide))
  have Z5954 := (m.poolC false [5, 6] [48] 1 0 (by decide))
  have Z5961 := (m.poolC false [5, 10] [48] 0 0 (by decide))
  have Z5962 := (m.poolC false [5, 10] [48] 1 0 (by decide))
  have Z5965 := (m.poolC false [5, 12] [48] 0 0 (by decide))
  have Z5966 := (m.poolC false [5, 12] [48] 1 0 (by decide))
  have Z5969 := (m.poolC false [5, 15] [48] 0 0 (by decide))
  have Z5970 := (m.poolC false [5, 15] [48] 1 0 (by decide))
  have Z5973 := (m.poolC false [5, 17] [48] 0 0 (by decide))
  have Z5974 := (m.poolC false [5, 17] [48] 1 0 (by decide))
  have Z5977 := (m.poolC false [5, 18] [48] 0 0 (by decide))
  have Z5978 := (m.poolC false [5, 18] [48] 1 0 (by decide))
  have Z5981 := (m.poolC false [5, 23] [48] 0 0 (by decide))
  have Z5982 := (m.poolC false [5, 23] [48] 1 0 (by decide))
  have Z5983 := (m.poolC false [5, 23] [60] 0 0 (by decide))
  have Z5985 := (m.poolC false [5, 27] [48] 0 0 (by decide))
  have Z5989 := (m.poolC false [5, 29] [48] 0 0 (by decide))
  have Z5990 := (m.poolC false [5, 29] [48] 1 0 (by decide))
  have Z5993 := (m.poolC false [5, 30] [48] 0 0 (by decide))
  have Z5994 := (m.poolC false [5, 30] [48] 1 0 (by decide))
  have Z5997 := (m.poolC false [5, 33] [48] 0 0 (by decide))
  have Z5998 := (m.poolC false [5, 33] [48] 1 0 (by decide))
  have Z6001 := (m.poolC false [5, 34] [48] 0 0 (by decide))
  have Z6002 := (m.poolC false [5, 34] [48] 1 0 (by decide))
  have Z6006 := (m.poolC false [5, 39] [48] 1 0 (by decide))
  have Z6009 := (m.poolC false [5, 43] [48] 0 0 (by decide))
  have Z6010 := (m.poolC false [5, 43] [48] 1 0 (by decide))
  have Z6017 := (m.poolC false [5, 46] [48] 0 0 (by decide))
  have Z6018 := (m.poolC false [5, 46] [48] 1 0 (by decide))
  have Z6021 := (m.poolC false [5, 51] [48] 0 0 (by decide))
  have Z6022 := (m.poolC false [5, 51] [48] 1 0 (by decide))
  have Z6026 := (m.poolC false [5, 63] [48] 1 0 (by decide))
  have Z6033 := (m.poolC false [6, 10] [48] 0 0 (by decide))
  have Z6034 := (m.poolC false [6, 10] [48] 1 0 (by decide))
  have Z6037 := (m.poolC false [6, 12] [48] 0 0 (by decide))
  have Z6038 := (m.poolC false [6, 12] [48] 1 0 (by decide))
  have Z6041 := (m.poolC false [6, 15] [48] 0 0 (by decide))
  have Z6042 := (m.poolC false [6, 15] [48] 1 0 (by decide))
  have Z6045 := (m.poolC false [6, 17] [48] 0 0 (by decide))
  have Z6046 := (m.poolC false [6, 17] [48] 1 0 (by decide))
  have Z6049 := (m.poolC false [6, 18] [48] 0 0 (by decide))
  have Z6050 := (m.poolC false [6, 18] [48] 1 0 (by decide))
  have Z6053 := (m.poolC false [6, 23] [48] 0 0 (by decide))
  have Z6054 := (m.poolC false [6, 23] [48] 1 0 (by decide))
  have Z6057 := (m.poolC false [6, 27] [48] 0 0 (by decide))
  have Z6058 := (m.poolC false [6, 27] [48] 1 0 (by decide))
  have Z6061 := (m.poolC false [6, 29] [48] 0 0 (by decide))
  have Z6069 := (m.poolC false [6, 33] [48] 0 0 (by decide))
  have Z6070 := (m.poolC false [6, 33] [48] 1 0 (by decide))
  have Z6074 := (m.poolC false [6, 34] [48] 1 0 (by decide))
  have Z6078 := (m.poolC false [6, 39] [48] 1 0 (by decide))
  have Z6081 := (m.poolC false [6, 43] [48] 0 0 (by decide))
  have Z6082 := (m.poolC false [6, 43] [48] 1 0 (by decide))
  have Z6090 := (m.poolC false [6, 46] [48] 1 0 (by decide))
  have Z6093 := (m.poolC false [6, 51] [48] 0 0 (by decide))
  have Z6094 := (m.poolC false [6, 51] [48] 1 0 (by decide))
  have Z6098 := (m.poolC false [6, 63] [48] 1 0 (by decide))
  have Z6169 := (m.poolC false [10, 12] [48] 0 0 (by decide))
  have Z6173 := (m.poolC false [10, 15] [48] 0 0 (by decide))
  have Z6174 := (m.poolC false [10, 15] [48] 1 0 (by decide))
  have Z6177 := (m.poolC false [10, 17] [48] 0 0 (by decide))
  have Z6181 := (m.poolC false [10, 18] [48] 0 0 (by decide))
  have Z6185 := (m.poolC false [10, 23] [48] 0 0 (by decide))
  have Z6186 := (m.poolC false [10, 23] [48] 1 0 (by decide))
  have Z6189 := (m.poolC false [10, 27] [48] 0 0 (by decide))
  have Z6193 := (m.poolC false [10, 29] [48] 0 0 (by decide))
  have Z6194 := (m.poolC false [10, 29] [48] 1 0 (by decide))
  have Z6196 := (m.poolC false [10, 29] [60] 0 1 (by decide))
  have Z6201 := (m.poolC false [10, 33] [48] 0 0 (by decide))
  have Z6202 := (m.poolC false [10, 33] [48] 1 0 (by decide))
  have Z6205 := (m.poolC false [10, 34] [48] 0 0 (by decide))
  have Z6206 := (m.poolC false [10, 34] [48] 1 0 (by decide))
  have Z6210 := (m.poolC false [10, 39] [48] 1 0 (by decide))
  have Z6213 := (m.poolC false [10, 43] [48] 0 0 (by decide))
  have Z6214 := (m.poolC false [10, 43] [48] 1 0 (by decide))
  have Z6222 := (m.poolC false [10, 46] [48] 1 0 (by decide))
  have Z6225 := (m.poolC false [10, 51] [48] 0 0 (by decide))
  have Z6226 := (m.poolC false [10, 51] [48] 1 0 (by decide))
  have Z6233 := (m.poolC false [12, 15] [48] 0 0 (by decide))
  have Z6234 := (m.poolC false [12, 15] [48] 1 0 (by decide))
  have Z6237 := (m.poolC false [12, 17] [48] 0 0 (by decide))
  have Z6238 := (m.poolC false [12, 17] [48] 1 0 (by decide))
  have Z6241 := (m.poolC false [12, 18] [48] 0 0 (by decide))
  have Z6245 := (m.poolC false [12, 23] [48] 0 0 (by decide))
  have Z6249 := (m.poolC false [12, 27] [48] 0 0 (by decide))
  have Z6250 := (m.poolC false [12, 27] [48] 1 0 (by decide))
  have Z6253 := (m.poolC false [12, 29] [48] 0 0 (by decide))
  have Z6257 := (m.poolC false [12, 30] [48] 0 0 (by decide))
  have Z6261 := (m.poolC false [12, 33] [48] 0 0 (by decide))
  have Z6262 := (m.poolC false [12, 33] [48] 1 0 (by decide))
  have Z6266 := (m.poolC false [12, 34] [48] 1 0 (by decide))
  have Z6270 := (m.poolC false [12, 39] [48] 1 0 (by decide))
  have Z6273 := (m.poolC false [12, 43] [48] 0 0 (by decide))
  have Z6285 := (m.poolC false [12, 51] [48] 0 0 (by decide))
  have Z6286 := (m.poolC false [12, 51] [48] 1 0 (by decide))
  have Z6289 := (m.poolC false [12, 63] [48] 0 0 (by decide))
  have Z6293 := (m.poolC false [15, 17] [48] 0 0 (by decide))
  have Z6294 := (m.poolC false [15, 17] [48] 1 0 (by decide))
  have Z6297 := (m.poolC false [15, 18] [48] 0 0 (by decide))
  have Z6298 := (m.poolC false [15, 18] [48] 1 0 (by decide))
  have Z6301 := (m.poolC false [15, 23] [48] 0 0 (by decide))
  have Z6302 := (m.poolC false [15, 23] [48] 1 0 (by decide))
  have Z6305 := (m.poolC false [15, 27] [48] 0 0 (by decide))
  have Z6306 := (m.poolC false [15, 27] [48] 1 0 (by decide))
  have Z6309 := (m.poolC false [15, 29] [48] 0 0 (by decide))
  have Z6310 := (m.poolC false [15, 29] [48] 1 0 (by decide))
  have Z6317 := (m.poolC false [15, 33] [48] 0 0 (by decide))
  have Z6318 := (m.poolC false [15, 33] [48] 1 0 (by decide))
  have Z6321 := (m.poolC false [15, 34] [48] 0 0 (by decide))
  have Z6322 := (m.poolC false [15, 34] [48] 1 0 (by decide))
  have Z6326 := (m.poolC false [15, 39] [48] 1 0 (by decide))
  have Z6329 := (m.poolC false [15, 43] [48] 0 0 (by decide))
  have Z6330 := (m.poolC false [15, 43] [48] 1 0 (by decide))
  have Z6337 := (m.poolC false [15, 46] [48] 0 0 (by decide))
  have Z6338 := (m.poolC false [15, 46] [48] 1 0 (by decide))
  have Z6341 := (m.poolC false [15, 51] [48] 0 0 (by decide))
  have Z6342 := (m.poolC false [15, 51] [48] 1 0 (by decide))
  have Z6345 := (m.poolC false [15, 63] [48] 0 0 (by decide))
  have Z6346 := (m.poolC false [15, 63] [48] 1 0 (by decide))
  have Z6349 := (m.poolC false [17, 18] [48] 0 0 (by decide))
  have Z6350 := (m.poolC false [17, 18] [48] 1 0 (by decide))
  have Z6353 := (m.poolC false [17, 23] [48] 0 0 (by decide))
  have Z6354 := (m.poolC false [17, 23] [48] 1 0 (by decide))
  have Z6357 := (m.poolC false [17, 27] [48] 0 0 (by decide))
  have Z6361 := (m.poolC false [17, 29] [48] 0 0 (by decide))
  have Z6362 := (m.poolC false [17, 29] [48] 1 0 (by decide))
  have Z6365 := (m.poolC false [17, 30] [48] 0 0 (by decide))
  have Z6369 := (m.poolC false [17, 33] [48] 0 0 (by decide))
  have Z6370 := (m.poolC false [17, 33] [48] 1 0 (by decide))
  have Z6373 := (m.poolC false [17, 34] [48] 0 0 (by decide))
  have Z6378 := (m.poolC false [17, 39] [48] 1 0 (by decide))
  have Z6381 := (m.poolC false [17, 43] [48] 0 0 (by decide))
  have Z6382 := (m.poolC false [17, 43] [48] 1 0 (by decide))
  have Z6390 := (m.poolC false [17, 46] [48] 1 0 (by decide))
  have Z6393 := (m.poolC false [17, 51] [48] 0 0 (by decide))
  have Z6394 := (m.poolC false [17, 51] [48] 1 0 (by decide))
  have Z6398 := (m.poolC false [17, 63] [48] 1 0 (by decide))
  have Z6401 := (m.poolC false [18, 23] [48] 0 0 (by decide))
  have Z6402 := (m.poolC false [18, 23] [48] 1 0 (by decide))
  have Z6405 := (m.poolC false [18, 27] [48] 0 0 (by decide))
  have Z6409 := (m.poolC false [18, 29] [48] 0 0 (by decide))
  have Z6413 := (m.poolC false [18, 30] [48] 0 0 (by decide))
  have Z6417 := (m.poolC false [18, 33] [48] 0 0 (by decide))
  have Z6421 := (m.poolC false [18, 34] [48] 0 0 (by decide))
  have Z6422 := (m.poolC false [18, 34] [48] 1 0 (by decide))
  have Z6426 := (m.poolC false [18, 39] [48] 1 0 (by decide))
  have Z6429 := (m.poolC false [18, 43] [48] 0 0 (by decide))
  have Z6430 := (m.poolC false [18, 43] [48] 1 0 (by decide))
  have Z6441 := (m.poolC false [18, 51] [48] 0 0 (by decide))
  have Z6442 := (m.poolC false [18, 51] [48] 1 0 (by decide))
  have Z6446 := (m.poolC false [18, 63] [48] 1 0 (by decide))
  have Z6449 := (m.poolC false [23, 27] [48] 0 0 (by decide))
  have Z6453 := (m.poolC false [23, 29] [48] 0 0 (by decide))
  have Z6454 := (m.poolC false [23, 29] [48] 1 0 (by decide))
  have Z6457 := (m.poolC false [23, 30] [48] 0 0 (by decide))
  have Z6461 := (m.poolC false [23, 33] [48] 0 0 (by decide))
  have Z6466 := (m.poolC false [23, 34] [48] 1 0 (by decide))
  have Z6470 := (m.poolC false [23, 39] [48] 1 0 (by decide))
  have Z6473 := (m.poolC false [23, 43] [48] 0 0 (by decide))
  have Z6482 := (m.poolC false [23, 46] [48] 1 0 (by decide))
  have Z6485 := (m.poolC false [23, 51] [48] 0 0 (by decide))
  have Z6486 := (m.poolC false [23, 51] [48] 1 0 (by decide))
  have Z6490 := (m.poolC false [23, 63] [48] 1 0 (by decide))
  have Z6492 := (m.poolC false [23, 63] [60] 0 1 (by decide))
  have Z6493 := (m.poolC false [27, 29] [48] 0 0 (by decide))
  have Z6501 := (m.poolC false [27, 33] [48] 0 0 (by decide))
  have Z6502 := (m.poolC false [27, 33] [48] 1 0 (by decide))
  have Z6505 := (m.poolC false [27, 34] [48] 0 0 (by decide))
  have Z6510 := (m.poolC false [27, 39] [48] 1 0 (by decide))
  have Z6513 := (m.poolC false [27, 43] [48] 0 0 (by decide))
  have Z6514 := (m.poolC false [27, 43] [48] 1 0 (by decide))
  have Z6521 := (m.poolC false [27, 46] [48] 0 0 (by decide))
  have Z6525 := (m.poolC false [27, 51] [48] 0 0 (by decide))
  have Z6526 := (m.poolC false [27, 51] [48] 1 0 (by decide))
  have Z6530 := (m.poolC false [27, 63] [48] 1 0 (by decide))
  have Z6533 := (m.poolC false [29, 30] [48] 0 0 (by decide))
  have Z6537 := (m.poolC false [29, 33] [48] 0 0 (by decide))
  have Z6538 := (m.poolC false [29, 33] [48] 1 0 (by decide))
  have Z6541 := (m.poolC false [29, 34] [48] 0 0 (by decide))
  have Z6545 := (m.poolC false [29, 39] [48] 0 0 (by decide))
  have Z6546 := (m.poolC false [29, 39] [48] 1 0 (by decide))
  have Z6549 := (m.poolC false [29, 43] [48] 0 0 (by decide))
  have Z6557 := (m.poolC false [29, 46] [48] 0 0 (by decide))
  have Z6558 := (m.poolC false [29, 46] [48] 1 0 (by decide))
  have Z6561 := (m.poolC false [29, 51] [48] 0 0 (by decide))
  have Z6562 := (m.poolC false [29, 51] [48] 1 0 (by decide))
  have Z6568 := (m.poolC false [29, 63] [60] 0 1 (by decide))
  have Z6569 := (m.poolC false [30, 33] [48] 0 0 (by decide))
  have Z6573 := (m.poolC false [30, 34] [48] 0 0 (by decide))
  have Z6578 := (m.poolC false [30, 39] [48] 1 0 (by decide))
  have Z6581 := (m.poolC false [30, 43] [48] 0 0 (by decide))
  have Z6582 := (m.poolC false [30, 43] [48] 1 0 (by decide))
  have Z6593 := (m.poolC false [30, 51] [48] 0 0 (by decide))
  have Z6598 := (m.poolC false [30, 63] [48] 1 0 (by decide))
  have Z6601 := (m.poolC false [33, 34] [48] 0 0 (by decide))
  have Z6602 := (m.poolC false [33, 34] [48] 1 0 (by decide))
  have Z6606 := (m.poolC false [33, 39] [48] 1 0 (by decide))
  have Z6609 := (m.poolC false [33, 43] [48] 0 0 (by decide))
  have Z6610 := (m.poolC false [33, 43] [48] 1 0 (by decide))
  have Z6617 := (m.poolC false [33, 46] [48] 0 0 (by decide))
  have Z6618 := (m.poolC false [33, 46] [48] 1 0 (by decide))
  have Z6621 := (m.poolC false [33, 51] [48] 0 0 (by decide))
  have Z6622 := (m.poolC false [33, 51] [48] 1 0 (by decide))
  have Z6625 := (m.poolC false [33, 63] [48] 0 0 (by decide))
  have Z6626 := (m.poolC false [33, 63] [48] 1 0 (by decide))
  have Z6634 := (m.poolC false [34, 43] [48] 1 0 (by decide))
  have Z6642 := (m.poolC false [34, 46] [48] 1 0 (by decide))
  have Z6646 := (m.poolC false [34, 51] [48] 1 0 (by decide))
  have Z6654 := (m.poolC false [39, 43] [48] 1 0 (by decide))
  have Z6662 := (m.poolC false [39, 46] [48] 1 0 (by decide))
  have Z6666 := (m.poolC false [39, 51] [48] 1 0 (by decide))
  have Z6670 := (m.poolC false [39, 63] [48] 1 0 (by decide))
  have Z6677 := (m.poolC false [43, 46] [48] 0 0 (by decide))
  have Z6678 := (m.poolC false [43, 46] [48] 1 0 (by decide))
  have Z6681 := (m.poolC false [43, 51] [48] 0 0 (by decide))
  have Z6682 := (m.poolC false [43, 51] [48] 1 0 (by decide))
  have Z6686 := (m.poolC false [43, 63] [48] 1 0 (by decide))
  have Z6702 := (m.poolC false [46, 51] [48] 1 0 (by decide))
  have Z6706 := (m.poolC false [46, 63] [48] 1 0 (by decide))
  have Z6710 := (m.poolC false [51, 63] [48] 1 0 (by decide))
  have Z6712 := (m.poolC false [51, 63] [60] 0 1 (by decide))
  have Z6716 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [5, 6, 63] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [5, 10, 15] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [5, 10, 18] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [5, 10, 23] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [5, 10, 27] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [5, 10, 29] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [5, 10, 33] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [5, 10, 51] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [5, 12, 15] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [5, 12, 23] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [5, 12, 51] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [5, 12, 63] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [5, 15, 46] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [5, 17, 46] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [5, 18, 39] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [5, 23, 46] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [5, 27, 46] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [5, 27, 63] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [5, 29, 46] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [5, 29, 63] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [5, 46, 51] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [5, 46, 63] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [6, 10, 15] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [6, 10, 18] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [6, 10, 23] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [6, 10, 27] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [6, 10, 29] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [6, 10, 33] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [6, 10, 51] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [6, 10, 63] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [6, 12, 51] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [6, 12, 63] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [6, 15, 27] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [6, 15, 33] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [6, 15, 51] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [6, 17, 46] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [6, 18, 34] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [6, 18, 63] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [6, 23, 27] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [6, 23, 43] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [6, 23, 46] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [6, 23, 51] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [6, 27, 63] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [6, 29, 63] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [6, 33, 63] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [6, 34, 63] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [6, 39, 51] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [6, 46, 51] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [6, 46, 63] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [6, 51, 63] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [10, 12, 15] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [10, 12, 27] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [10, 12, 29] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [10, 12, 39] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [10, 15, 17] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [10, 15, 18] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 29] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [10, 15, 33] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [10, 15, 46] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [10, 17, 29] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [10, 17, 33] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [10, 17, 39] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [10, 17, 63] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 29] [] 0 0 (by decide))
  have Z7219 := (m.poolC false [10, 18, 33] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [10, 18, 39] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [10, 23, 29] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [10, 23, 33] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [10, 23, 51] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [10, 23, 63] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [10, 27, 29] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [10, 27, 33] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [10, 27, 63] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [10, 29, 33] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 29, 34] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [10, 29, 39] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 29, 43] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 29, 46] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [10, 29, 51] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 29, 63] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [10, 30, 39] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [10, 39, 46] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [10, 51, 63] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 23] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 29] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [12, 15, 33] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [12, 15, 51] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [12, 17, 33] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [12, 17, 39] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [12, 17, 63] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [12, 18, 39] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [12, 23, 27] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [12, 23, 33] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 23, 39] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [12, 23, 63] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [12, 27, 33] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [12, 27, 39] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [12, 27, 63] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [12, 29, 33] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 29, 39] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [12, 29, 63] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [12, 33, 39] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [12, 33, 51] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [12, 34, 39] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [12, 39, 46] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [12, 39, 51] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [12, 39, 63] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [12, 51, 63] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [15, 17, 33] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 18, 34] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 23, 29] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [15, 23, 46] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [15, 23, 63] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 27, 29] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 29, 33] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 29, 39] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 29, 43] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 29, 46] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 29, 63] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [15, 33, 46] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [15, 33, 63] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 39, 46] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [15, 43, 46] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 43, 63] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 46, 51] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [15, 46, 63] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 51, 63] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 23, 46] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 29, 46] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 29, 63] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 30, 33] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 34, 63] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [17, 39, 46] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [17, 43, 63] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 29, 33] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 29, 39] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 29, 51] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 29, 63] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 30, 39] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [18, 30, 43] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [18, 39, 46] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [18, 43, 63] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [18, 46, 51] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 46, 63] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [18, 51, 63] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [23, 27, 46] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 29, 39] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [23, 29, 46] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 29, 63] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 30, 43] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 30, 46] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 30, 63] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [23, 33, 46] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 34, 63] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 39, 46] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [23, 43, 46] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 43, 63] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [23, 46, 51] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 46, 63] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [27, 29, 33] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [27, 29, 39] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [27, 29, 63] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [27, 33, 46] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [27, 39, 46] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [27, 43, 63] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [27, 46, 63] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [27, 51, 63] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [29, 30, 39] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [29, 30, 63] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [29, 33, 39] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [29, 33, 63] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [29, 34, 63] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [29, 39, 43] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [29, 39, 46] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [29, 39, 63] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [29, 43, 63] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [29, 46, 63] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [29, 51, 63] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [30, 51, 63] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [33, 46, 63] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [34, 46, 63] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [34, 51, 63] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [39, 43, 46] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [39, 46, 51] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [39, 46, 63] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [43, 46, 63] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [43, 51, 63] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [46, 51, 63] [] 0 0 (by decide))
  intro h15 h32 h46 h64 h74 h78 h96 h103 h106 h110 h111 h120 h124
  have u15 := negOk (f:=f) (i:=15) (fun eq => h15 ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mp eq))
  have u32 := negOk (f:=f) (i:=32) (fun eq => h32 ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mp eq))
  have u46 := posOk (f:=f) (i:=46) ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mpr h46)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u74 := posOk (f:=f) (i:=74) ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mpr h74)
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := posOk (f:=f) (i:=103) ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mpr h103)
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u110 := negOk (f:=f) (i:=110) (fun eq => h110 ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mp eq))
  have u111 := negOk (f:=f) (i:=111) (fun eq => h111 ((cell (p:=z) (x:=46) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u4 := Z141
  have u68 := Z142
  have u10 := (R u74 Z440 74)
  have u73 := (R u106 (R u78 (R u74 Z473 74) 78) 106)
  have u76 := (R u106 (R u78 (R u74 Z479 74) 78) 106)
  have u90 := (R u106 (R u78 (R u74 Z485 74) 78) 106)
  have u14 := (R u78 Z652 78)
  have u39 := (R u103 Z1977 103)
  have u42 := (R u106 Z2136 106)
  have u53 := Z2719
  have u117 := Z2720
  have u57 := Z2912
  have u121 := Z2913
  have u66 := (R u74 (R u68 (R u65 Z63 65) 68) 74)
  have good : Claims4 f s30322 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),(R (R (R Z4069 u15 15) u32 32) u96 96),(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R u117 Z1064 117),(R (R (R Z5639 u32 32) u96 96) u120 120),(R u117 Z1064 117),(R u117 Z1064 117)⟩,⟨(R u103 Z2007 103),Z6569,(R u103 Z2007 103),(R u103 Z2007 103)⟩,⟨(R u57 Z2922 57),Z7520,(R u57 Z2922 57),(R u57 Z2922 57)⟩⟩,⟨⟨(R Z249 u14 14),(R Z4958 u15 15),(R Z249 u14 14),(R Z249 u14 14)⟩,⟨(R Z1207 u32 32),Z5914,(R Z1207 u32 32),(R Z1207 u32 32)⟩,⟨(R Z2240 u111 111),Z6798,(R Z2240 u111 111),(R Z2240 u111 111)⟩,⟨Z3206,Z7699,Z3206,Z3206⟩⟩,⟨⟨Z599,(R (R Z5126 u32 32) u96 96),Z599,Z599⟩,⟨Z1447,Z6174,Z1447,Z1447⟩,⟨(R (R Z2503 u110 110) u111 111),Z7178,(R (R Z2503 u110 110) u111 111),(R (R Z2503 u110 110) u111 111)⟩,Z3488⟩,⟨⟨Z882,(R (R Z5436 u32 32) u96 96),Z882,Z882⟩,⟨(R u106 Z1755 106),Z6357,(R u106 Z1755 106),(R u106 Z1755 106)⟩,⟨(R u53 Z2722 53),(R Z7352 u64 64),(R u53 Z2722 53),(R u53 Z2722 53)⟩,Z3730⟩⟩,⟨⟨⟨(R u65 Z33 65),(R (R Z4369 u32 32) u96 96),(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z1107,Z5681,Z1107,Z1107⟩,⟨Z2047,(R Z6625 u64 64),Z2047,Z2047⟩,⟨(R u121 Z2942 121),(R Z7577 u64 64),(R u121 Z2942 121),(R u121 Z2942 121)⟩⟩,⟨⟨Z309,(R (R (R Z4989 u15 15) u32 32) u96 96),Z309,Z309⟩,⟨(R (R Z1282 u73 73) u90 90),Z5978,(R (R Z1282 u73 73) u90 90),(R (R Z1282 u73 73) u90 90)⟩,⟨(R u106 Z2279 106),(R Z6838 u64 64),(R u106 Z2279 106),(R u106 Z2279 106)⟩,⟨(R Z3263 u111 111),(R Z7753 u64 64),(R Z3263 u111 111),(R Z3263 u111 111)⟩⟩,⟨⟨(R Z651 u73 73),(R (R Z5238 u32 32) u96 96),(R Z651 u73 73),(R Z651 u73 73)⟩,⟨Z1505,(R Z6222 u111 111),Z1505,Z1505⟩,⟨Z2598,(R Z7214 u64 64),Z2598,Z2598⟩,Z3538⟩,⟨⟨Z941,(R Z5500 u124 124),Z941,Z941⟩,⟨(R u4 Z1825 4),Z6405,(R u4 Z1825 4),(R u4 Z1825 4)⟩,⟨(R u117 Z2743 117),(R Z7410 u64 64),(R u117 Z2743 117),(R u117 Z2743 117)⟩,Z3780⟩⟩,⟨⟨⟨(R u4 Z149 4),(R (R Z4452 u32 32) u96 96),(R u4 Z149 4),(R u4 Z149 4)⟩,⟨Z1127,Z5801,Z1127,Z1127⟩,⟨(R u121 Z2121 121),(R Z6710 u64 64),(R u121 Z2121 121),(R u121 Z2121 121)⟩,⟨(R u57 Z3002 57),Z7634,(R u57 Z3002 57),(R u57 Z3002 57)⟩⟩,⟨⟨(R u4 Z347 4),(R Z5036 u15 15),(R u4 Z347 4),(R u4 Z347 4)⟩,⟨Z1368,(R Z6017 u111 111),Z1368,Z1368⟩,⟨(R u46 Z2351 46),Z6907,(R u46 Z2351 46),(R u46 Z2351 46)⟩,⟨Z3351,(R (R Z7831 u64 64) u111 111),Z3351,Z3351⟩⟩,⟨⟨Z737,(R (R (R Z5340 u32 32) u90 90) u96 96),Z737,Z737⟩,⟨Z1591,Z6270,Z1591,Z1591⟩,⟨Z2648,(R Z7245 u111 111),Z2648,Z2648⟩,Z3583⟩,⟨⟨Z970,Z5571,Z970,Z970⟩,⟨(R u68 Z1862 68),Z6461,(R u68 Z1862 68),(R u68 Z1862 68)⟩,⟨(R u53 Z2761 53),(R Z7441 u111 111),(R u53 Z2761 53),(R u53 Z2761 53)⟩,Z3823⟩⟩,⟨⟨⟨(R (R u68 (R Z174 u66 66) 68) u76 76),Z4656,(R (R u68 (R Z174 u66 66) 68) u76 76),(R (R u68 (R Z174 u66 66) 68) u76 76)⟩,⟨Z1163,Z5838,Z1163,Z1163⟩,⟨Z2200,Z6767,Z2200,Z2200⟩,⟨(R Z3074 u64 64),(R Z7664 u111 111),(R Z3074 u64 64),(R Z3074 u64 64)⟩⟩,⟨⟨Z493,(R (R Z5089 u32 32) u96 96),Z493,Z493⟩,⟨Z1391,Z6054,Z1391,Z1391⟩,⟨(R u46 Z2455 46),Z6971,(R u46 Z2455 46),(R u46 Z2455 46)⟩,Z3388⟩,⟨⟨(R (R Z783 u15 15) u32 32),(R Z5395 u90 90),(R (R Z783 u15 15) u32 32),(R (R Z783 u15 15) u32 32)⟩,⟨(R u65 Z1689 65),Z6318,(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨Z2678,Z7295,Z2678,Z2678⟩,Z3644⟩,⟨⟨(R u68 Z1010 68),(R (R Z5623 u32 32) u96 96),(R u68 Z1010 68),(R u68 Z1010 68)⟩,⟨(R u46 Z1935 46),(R Z6521 u111 111),(R u46 Z1935 46),(R u46 Z1935 46)⟩,⟨(R u117 Z2843 117),(R Z7478 u64 64),(R u117 Z2843 117),(R u117 Z2843 117)⟩,Z3862⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),(R (R Z4140 u32 32) u96 96),(R u1 Z11 1),(R u1 Z11 1)⟩,⟨Z1070,(R (R (R Z5643 u32 32) u96 96) u120 120),Z1070,Z1070⟩,⟨(R u103 Z2016 103),Z6582,(R u103 Z2016 103),(R u103 Z2016 103)⟩,⟨(R u121 Z2930 121),(R Z7528 u111 111),(R u121 Z2930 121),(R u121 Z2930 121)⟩⟩,⟨⟨(R Z254 u14 14),(R Z4964 u15 15),(R Z254 u14 14),(R Z254 u14 14)⟩,⟨(R (R Z1230 u96 96) u120 120),Z5946,(R (R Z1230 u96 96) u120 120),(R (R Z1230 u96 96) u120 120)⟩,⟨Z2248,Z6812,Z2248,Z2248⟩,⟨Z3211,Z7712,Z3211,Z3211⟩⟩,⟨⟨(R (R Z621 u14 14) u15 15),Z5136,(R (R Z621 u14 14) u15 15),(R (R Z621 u14 14) u15 15)⟩,⟨Z1472,Z6186,Z1472,Z1472⟩,⟨(R u57 (R u53 Z2518 53) 57),Z7190,(R u57 (R u53 Z2518 53) 57),(R u57 (R u53 Z2518 53) 57)⟩,Z3496⟩,⟨⟨Z891,(R (R (R Z5440 u32 32) u96 96) u124 124),Z891,Z891⟩,⟨(R Z1787 u39 39),Z6369,(R Z1787 u39 39),(R Z1787 u39 39)⟩,⟨(R u53 Z2728 53),Z7371,(R u53 Z2728 53),(R u53 Z2728 53)⟩,Z3742⟩⟩,⟨⟨⟨(R u4 (R u1 Z39 1) 4),(R (R Z4424 u32 32) u96 96),(R u4 (R u1 Z39 1) 4),(R u4 (R u1 Z39 1) 4)⟩,⟨Z1114,Z5693,Z1114,Z1114⟩,⟨(R u103 Z2057 103),Z6646,(R u103 Z2057 103),(R u103 Z2057 103)⟩,⟨(R u57 Z2947 57),Z7589,(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨Z321,(R Z4997 u15 15),Z321,Z321⟩,⟨Z1310,Z5985,Z1310,Z1310⟩,⟨(R u46 Z2299 46),Z6857,(R u46 Z2299 46),(R u46 Z2299 46)⟩,⟨(R (R Z3313 u96 96) u124 124),(R Z7762 u64 64),(R (R Z3313 u96 96) u124 124),(R (R Z3313 u96 96) u124 124)⟩⟩,⟨⟨(R u78 (R u74 Z683 74) 78),(R (R Z5242 u32 32) u96 96),(R u78 (R u74 Z683 74) 78),(R u78 (R u74 Z683 74) 78)⟩,⟨(R u78 Z1534 78),Z6234,(R u78 Z1534 78),(R u78 Z1534 78)⟩,⟨Z2605,Z7220,Z2605,Z2605⟩,Z3546⟩,⟨⟨Z947,(R (R Z5513 u32 32) u96 96),Z947,Z947⟩,⟨(R u4 Z1833 4),Z6421,(R u4 Z1833 4),(R u4 Z1833 4)⟩,⟨(R u117 Z2748 117),Z7423,(R u117 Z2748 117),(R u117 Z2748 117)⟩,Z3789⟩⟩,⟨⟨⟨(R u4 Z153 4),(R (R Z4463 u32 32) u96 96),(R u4 Z153 4),(R u4 Z153 4)⟩,⟨Z1135,(R Z5807 u120 120),Z1135,Z1135⟩,⟨(R u106 (R u74 Z2166 74) 106),Z6725,(R u106 (R u74 Z2166 74) 106),(R u106 (R u74 Z2166 74) 106)⟩,⟨(R u57 Z3012 57),Z7638,(R u57 Z3012 57),(R u57 Z3012 57)⟩⟩,⟨⟨(R u68 Z361 68),(R Z5042 u15 15),(R u68 Z361 68),(R u68 Z361 68)⟩,⟨Z1374,(R Z6026 u64 64),Z1374,Z1374⟩,⟨(R u46 (R (R Z2371 u14 14) u42 42) 46),Z6930,(R u46 (R (R Z2371 u14 14) u42 42) 46),(R u46 (R (R Z2371 u14 14) u42 42) 46)⟩,⟨Z3357,(R (R Z7841 u64 64) u111 111),Z3357,Z3357⟩⟩,⟨⟨Z745,(R (R (R Z5346 u32 32) u90 90) u96 96),Z745,Z745⟩,⟨Z1595,(R Z6289 u64 64),Z1595,Z1595⟩,⟨Z2661,Z7250,Z2661,Z2661⟩,Z3593⟩,⟨⟨(R u4 Z980 4),(R (R Z5592 u32 32) u96 96),(R u4 Z980 4),(R u4 Z980 4)⟩,⟨(R u53 Z1879 53),(R Z6482 u111 111),(R u53 Z1879 53),(R u53 Z1879 53)⟩,⟨(R u117 Z2785 117),Z7448,(R u117 Z2785 117),(R u117 Z2785 117)⟩,Z3829⟩⟩,⟨⟨⟨(R u1 Z186 1),(R Z4906 u15 15),(R u1 Z186 1),(R u1 Z186 1)⟩,⟨Z1176,Z5845,Z1176,Z1176⟩,⟨Z2210,Z6779,Z2210,Z2210⟩,⟨(R u57 (R u53 Z3116 53) 57),Z7673,(R u57 (R u53 Z3116 53) 57),(R u57 (R u53 Z3116 53) 57)⟩⟩,⟨⟨(R Z518 u15 15),Z5097,(R Z518 u15 15),(R Z518 u15 15)⟩,⟨Z1398,Z6069,Z1398,Z1398⟩,⟨Z2461,Z6980,Z2461,Z2461⟩,Z3425⟩,⟨⟨(R u78 Z799 78),(R (R Z5405 u90 90) u124 124),(R u78 Z799 78),(R u78 Z799 78)⟩,⟨Z1724,Z6329,Z1724,Z1724⟩,⟨Z2684,Z7301,Z2684,Z2684⟩,Z3651⟩,⟨⟨(R u68 Z1016 68),(R (R Z5627 u32 32) u96 96),(R u68 Z1016 68),(R u68 Z1016 68)⟩,⟨(R u46 Z1942 46),Z6533,(R u46 Z1942 46),(R u46 Z1942 46)⟩,⟨(R u117 Z2847 117),(R (R Z7487 u64 64) u111 111),(R u117 Z2847 117),(R u117 Z2847 117)⟩,Z3873⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),(R (R (R Z4261 u32 32) u90 90) u96 96),(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z1090,(R (R (R (R Z5647 u32 32) u96 96) u120 120) u124 124),Z1090,Z1090⟩,⟨(R u103 Z2026 103),Z6602,(R u103 Z2026 103),(R u103 Z2026 103)⟩,⟨(R u121 Z2934 121),Z7544,(R u121 Z2934 121),(R u121 Z2934 121)⟩⟩,⟨⟨(R u78 Z269 78),(R (R (R Z4979 u15 15) u32 32) u96 96),(R u78 Z269 78),(R u78 Z269 78)⟩,⟨Z1235,Z5962,Z1235,Z1235⟩,⟨Z2261,Z6824,Z2261,Z2261⟩,⟨(R Z3235 u64 64),(R Z7726 u64 64),(R Z3235 u64 64),(R Z3235 u64 64)⟩⟩,⟨⟨(R u78 Z628 78),(R Z5183 u120 120),(R u78 Z628 78),(R u78 Z628 78)⟩,⟨Z1479,Z6196,Z1479,Z1479⟩,⟨(R u121 (R u117 Z2544 117) 121),Z7195,(R u121 (R u117 Z2544 117) 121),(R u121 (R u117 Z2544 117) 121)⟩,Z3503⟩,⟨⟨(R Z913 u66 66),Z5449,(R Z913 u66 66),(R Z913 u66 66)⟩,⟨(R u103 Z1796 103),Z6381,(R u103 Z1796 103),(R u103 Z1796 103)⟩,⟨(R u53 Z2735 53),Z7386,(R u53 Z2735 53),(R u53 Z2735 53)⟩,Z3750⟩⟩,⟨⟨⟨(R u4 (R u1 Z91 1) 4),(R (R Z4437 u32 32) u96 96),(R u4 (R u1 Z91 1) 4),(R u4 (R u1 Z91 1) 4)⟩,⟨Z1119,(R Z5699 u124 124),Z1119,Z1119⟩,⟨(R u103 Z2065 103),(R Z6670 u64 64),(R u103 Z2065 103),(R u103 Z2065 103)⟩,⟨(R u57 Z2953 57),Z7599,(R u57 Z2953 57),(R u57 Z2953 57)⟩⟩,⟨⟨Z328,(R Z5022 u15 15),Z328,Z328⟩,⟨Z1341,Z5994,Z1341,Z1341⟩,⟨Z2313,(R Z6873 u64 64),Z2313,Z2313⟩,⟨Z3317,Z7801,Z3317,Z3317⟩⟩,⟨⟨(R u78 (R u74 Z690 74) 78),(R (R Z5246 u32 32) u96 96),(R u78 (R u74 Z690 74) 78),(R u78 (R u74 Z690 74) 78)⟩,⟨(R (R Z1548 u90 90) u96 96),Z6245,(R (R Z1548 u90 90) u96 96),(R (R Z1548 u90 90) u96 96)⟩,⟨Z2610,Z7230,Z2610,Z2610⟩,Z3563⟩,⟨⟨Z956,(R (R (R Z5517 u32 32) u96 96) u120 120),Z956,Z956⟩,⟨(R u4 Z1838 4),Z6430,(R u4 Z1838 4),(R u4 Z1838 4)⟩,⟨(R u117 Z2752 117),Z7429,(R u117 Z2752 117),(R u117 Z2752 117)⟩,Z3795⟩⟩,⟨⟨⟨(R u4 Z157 4),(R (R Z4468 u32 32) u96 96),(R u4 Z157 4),(R u4 Z157 4)⟩,⟨Z1151,Z5817,Z1151,Z1151⟩,⟨(R u106 (R u74 Z2178 74) 106),Z6751,(R u106 (R u74 Z2178 74) 106),(R u106 (R u74 Z2178 74) 106)⟩,⟨(R u121 Z3036 121),Z7644,(R u121 Z3036 121),(R u121 Z3036 121)⟩⟩,⟨⟨(R u68 Z372 68),(R (R Z5060 u32 32) u96 96),(R u68 Z372 68),(R u68 Z372 68)⟩,⟨Z1379,Z6038,Z1379,Z1379⟩,⟨Z2407,Z6938,Z2407,Z2407⟩,Z3375⟩,⟨⟨(R Z755 u111 111),(R (R (R Z5350 u32 32) u90 90) u96 96),(R Z755 u111 111),(R Z755 u111 111)⟩,⟨Z1599,Z6298,Z1599,Z1599⟩,⟨Z2666,Z7255,Z2666,Z2666⟩,Z3613⟩,⟨⟨(R u4 Z987 4),(R (R Z5596 u32 32) u96 96),(R u4 Z987 4),(R u4 Z987 4)⟩,⟨(R u117 Z1907 117),(R Z6492 u64 64),(R u117 Z1907 117),(R u117 Z1907 117)⟩,⟨(R u117 Z2789 117),(R Z7465 u111 111),(R u117 Z2789 117),(R u117 Z2789 117)⟩,Z3837⟩⟩,⟨⟨⟨(R u65 Z208 65),(R (R (R Z4924 u15 15) u32 32) u96 96),(R u65 Z208 65),(R u65 Z208 65)⟩,⟨Z1180,(R Z5866 u124 124),Z1180,Z1180⟩,⟨Z2224,Z6785,Z2224,Z2224⟩,⟨(R u121 (R u117 Z3142 117) 121),(R Z7679 u111 111),(R u121 (R u117 Z3142 117) 121),(R u121 (R u117 Z3142 117) 121)⟩⟩,⟨⟨(R (R Z541 u73 73) u76 76),(R (R Z5118 u32 32) u96 96),(R (R Z541 u73 73) u76 76),(R (R Z541 u73 73) u76 76)⟩,⟨Z1410,Z6081,Z1410,Z1410⟩,⟨(R u46 Z2469 46),(R Z7015 u64 64),(R u46 Z2469 46),(R u46 Z2469 46)⟩,Z3443⟩,⟨⟨(R u65 Z840 65),(R (R (R Z5412 u90 90) u120 120) u124 124),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R Z1737 u42 42),Z6341,(R Z1737 u42 42),(R Z1737 u42 42)⟩,⟨Z2696,(R Z7319 u64 64),Z2696,Z2696⟩,Z3694⟩,⟨⟨(R u53 Z1032 53),(R (R Z5631 u32 32) u96 96),(R u53 Z1032 53),(R u53 Z1032 53)⟩,⟨Z1963,Z6545,Z1963,Z1963⟩,⟨(R Z2881 u64 64),Z7501,(R Z2881 u64 64),(R Z2881 u64 64)⟩,Z3877⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z4336,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z1100,(R (R (R Z5651 u32 32) u96 96) u124 124),Z1100,Z1100⟩,⟨Z2030,(R Z6617 u111 111),Z2030,Z2030⟩,⟨(R u121 Z2938 121),(R Z7556 u64 64),(R u121 Z2938 121),(R u121 Z2938 121)⟩⟩,⟨⟨(R (R Z303 u15 15) u39 39),(R (R (R Z4985 u15 15) u32 32) u96 96),(R (R Z303 u15 15) u39 39),(R (R Z303 u15 15) u39 39)⟩,⟨(R u57 Z1248 57),Z5970,(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨Z2267,Z6831,Z2267,Z2267⟩,⟨(R Z3258 u111 111),(R Z7740 u64 64),(R Z3258 u111 111),(R Z3258 u111 111)⟩⟩,⟨⟨(R u78 Z635 78),Z5215,(R u78 Z635 78),(R u78 Z635 78)⟩,⟨Z1497,Z6206,Z1497,Z1497⟩,⟨Z2576,Z7204,Z2576,Z2576⟩,Z3530⟩,⟨⟨Z917,Z5483,Z917,Z917⟩,⟨(R u103 Z1808 103),Z6394,(R u103 Z1808 103),(R u103 Z1808 103)⟩,⟨(R u117 Z2739 117),Z7400,(R u117 Z2739 117),(R u117 Z2739 117)⟩,Z3757⟩⟩,⟨⟨⟨(R u68 (R u65 Z117 65) 68),(R (R Z4443 u32 32) u96 96),(R u68 (R u65 Z117 65) 68),(R u68 (R u65 Z117 65) 68)⟩,⟨Z1123,Z5796,Z1123,Z1123⟩,⟨(R u57 Z2097 57),Z6682,(R u57 Z2097 57),(R u57 Z2097 57)⟩,⟨(R u121 (R u106 Z2980 106) 121),(R Z7626 u64 64),(R u121 (R u106 Z2980 106) 121),(R u121 (R u106 Z2980 106) 121)⟩⟩,⟨⟨(R u4 Z340 4),(R Z5031 u15 15),(R u4 Z340 4),(R u4 Z340 4)⟩,⟨Z1358,Z6002,Z1358,Z1358⟩,⟨(R (R Z2345 u110 110) u111 111),Z6902,(R (R Z2345 u110 110) u111 111),(R (R Z2345 u110 110) u111 111)⟩,⟨Z3325,(R (R Z7816 u64 64) u111 111),Z3325,Z3325⟩⟩,⟨⟨Z732,(R Z5303 u120 120),Z732,Z732⟩,⟨Z1568,Z6257,Z1568,Z1568⟩,⟨Z2634,Z7238,Z2634,Z2634⟩,Z3570⟩,⟨⟨Z966,Z5530,Z966,Z966⟩,⟨(R u68 Z1854 68),Z6449,(R u68 Z1854 68),(R u68 Z1854 68)⟩,⟨(R u53 Z2756 53),Z7434,(R u53 Z2756 53),(R u53 Z2756 53)⟩,Z3801⟩⟩,⟨⟨⟨(R u68 Z163 68),Z4508,(R u68 Z163 68),(R u68 Z163 68)⟩,⟨Z1157,Z5826,Z1157,Z1157⟩,⟨Z2191,Z6756,Z2191,Z2191⟩,⟨(R u121 Z3040 121),Z7655,(R u121 Z3040 121),(R u121 Z3040 121)⟩⟩,⟨⟨(R u68 Z379 68),(R (R (R Z5075 u32 32) u90 90) u96 96),(R u68 Z379 68),(R u68 Z379 68)⟩,⟨Z1387,Z6046,Z1387,Z1387⟩,⟨(R (R Z2425 u15 15) u39 39),(R Z6956 u111 111),(R (R Z2425 u15 15) u39 39),(R (R Z2425 u15 15) u39 39)⟩,Z3382⟩,⟨⟨(R (R (R Z779 u14 14) u15 15) u32 32),(R Z5361 u90 90),(R (R (R Z779 u14 14) u15 15) u32 32),(R (R (R Z779 u14 14) u15 15) u32 32)⟩,⟨(R Z1603 u96 96),Z6306,(R Z1603 u96 96),(R Z1603 u96 96)⟩,⟨Z2672,(R Z7280 u111 111),Z2672,Z2672⟩,Z3635⟩,⟨⟨(R u68 Z1002 68),(R (R Z5619 u32 32) u96 96),(R u68 Z1002 68),(R u68 Z1002 68)⟩,⟨(R u117 Z1914 117),Z6505,(R u117 Z1914 117),(R u117 Z1914 117)⟩,⟨(R u53 Z2810 53),Z7472,(R u53 Z2810 53),(R u53 Z2810 53)⟩,Z3858⟩⟩,⟨⟨⟨(R u65 Z218 65),(R (R Z4945 u15 15) u90 90),(R u65 Z218 65),(R u65 Z218 65)⟩,⟨Z1192,Z5894,Z1192,Z1192⟩,⟨(R Z2236 u111 111),Z6791,(R Z2236 u111 111),(R Z2236 u111 111)⟩,⟨(R Z3180 u64 64),(R Z7687 u64 64),(R Z3180 u64 64),(R Z3180 u64 64)⟩⟩,⟨⟨(R u4 Z555 4),(R (R Z5122 u32 32) u96 96),(R u4 Z555 4),(R u4 Z555 4)⟩,⟨(R (R (R (R Z1443 u76 76) u90 90) u96 96) u124 124),Z6094,(R (R (R (R Z1443 u76 76) u90 90) u96 96) u124 124),(R (R (R (R Z1443 u76 76) u90 90) u96 96) u124 124)⟩,⟨Z2499,(R (R Z7035 u64 64) u111 111),Z2499,Z2499⟩,Z3470⟩,⟨⟨(R u65 Z851 65),(R Z5428 u124 124),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨(R u106 Z1746 106),Z6349,(R u106 Z1746 106),(R u106 Z1746 106)⟩,⟨(R Z2716 u124 124),Z7337,(R Z2716 u124 124),(R Z2716 u124 124)⟩,Z3725⟩,⟨⟨(R u117 Z1056 117),(R (R (R Z5635 u32 32) u96 96) u124 124),(R u117 Z1056 117),(R u117 Z1056 117)⟩,⟨(R Z1974 u110 110),(R Z6558 u111 111),(R Z1974 u110 110),(R Z1974 u110 110)⟩,⟨(R u57 Z2914 57),Z7510,(R u57 Z2914 57),(R u57 Z2914 57)⟩,Z3882⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),(R (R (R Z4071 u15 15) u32 32) u96 96),(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R u117 Z1065 117),(R (R (R Z5640 u32 32) u96 96) u124 124),(R u117 Z1065 117),(R u117 Z1065 117)⟩,⟨(R u103 Z2009 103),Z6573,(R u103 Z2009 103),(R u103 Z2009 103)⟩,⟨(R u57 Z2926 57),(R Z7521 u64 64),(R u57 Z2926 57),(R u57 Z2926 57)⟩⟩,⟨⟨(R Z250 u14 14),(R Z4959 u15 15),(R Z250 u14 14),(R Z250 u14 14)⟩,⟨Z1209,Z5918,Z1209,Z1209⟩,⟨(R Z2241 u111 111),Z6800,(R Z2241 u111 111),(R Z2241 u111 111)⟩,⟨(R Z3207 u110 110),Z7706,(R Z3207 u110 110),(R Z3207 u110 110)⟩⟩,⟨⟨Z618,Z5130,Z618,Z618⟩,⟨Z1450,Z6177,Z1450,Z1450⟩,⟨(R (R Z2504 u110 110) u111 111),Z7182,(R (R Z2504 u110 110) u111 111),(R (R Z2504 u110 110) u111 111)⟩,Z3489⟩,⟨⟨Z885,(R (R Z5437 u32 32) u96 96),Z885,Z885⟩,⟨(R Z1761 u66 66),Z6361,(R Z1761 u66 66),(R Z1761 u66 66)⟩,⟨(R u53 Z2723 53),Z7354,(R u53 Z2723 53),(R u53 Z2723 53)⟩,Z3732⟩⟩,⟨⟨⟨(R (R (R u65 Z34 65) u66 66) u73 73),(R (R Z4371 u32 32) u96 96),(R (R (R u65 Z34 65) u66 66) u73 73),(R (R (R u65 Z34 65) u66 66) u73 73)⟩,⟨Z1108,(R Z5684 u124 124),Z1108,Z1108⟩,⟨(R Z2052 u39 39),(R Z6626 u64 64),(R Z2052 u39 39),(R Z2052 u39 39)⟩,⟨(R u121 Z2943 121),Z7582,(R u121 Z2943 121),(R u121 Z2943 121)⟩⟩,⟨⟨Z310,(R (R (R Z4990 u15 15) u32 32) u96 96),Z310,Z310⟩,⟨Z1289,Z5981,Z1289,Z1289⟩,⟨(R (R Z2293 u76 76) u124 124),Z6842,(R (R Z2293 u76 76) u124 124),(R (R Z2293 u76 76) u124 124)⟩,⟨Z3293,Z7754,Z3293,Z3293⟩⟩,⟨⟨(R u78 (R u74 Z679 74) 78),(R (R Z5239 u32 32) u96 96),(R u78 (R u74 Z679 74) 78),(R u78 (R u74 Z679 74) 78)⟩,⟨Z1507,Z6225,Z1507,Z1507⟩,⟨Z2599,Z7216,Z2599,Z2599⟩,Z3540⟩,⟨⟨Z943,(R Z5506 u124 124),Z943,Z943⟩,⟨(R u4 Z1827 4),Z6409,(R u4 Z1827 4),(R u4 Z1827 4)⟩,⟨(R u117 Z2744 117),Z7416,(R u117 Z2744 117),(R u117 Z2744 117)⟩,Z3784⟩⟩,⟨⟨⟨(R u4 Z150 4),(R (R (R Z4456 u32 32) u96 96) u120 120),(R u4 Z150 4),(R u4 Z150 4)⟩,⟨Z1128,Z5802,Z1128,Z1128⟩,⟨(R u121 Z2123 121),(R Z6712 u64 64),(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨(R u57 Z3003 57),Z7635,(R u57 Z3003 57),(R u57 Z3003 57)⟩⟩,⟨⟨(R u4 Z351 4),(R Z5037 u15 15),(R u4 Z351 4),(R u4 Z351 4)⟩,⟨Z1369,(R Z6018 u111 111),Z1369,Z1369⟩,⟨(R u46 Z2356 46),Z6909,(R u46 Z2356 46),(R u46 Z2356 46)⟩,⟨Z3352,(R Z7832 u64 64),Z3352,Z3352⟩⟩,⟨⟨Z739,(R (R (R Z5343 u32 32) u90 90) u96 96),Z739,Z739⟩,⟨Z1592,Z6273,Z1592,Z1592⟩,⟨Z2649,Z7246,Z2649,Z2649⟩,Z3585⟩,⟨⟨(R u4 Z973 4),(R (R Z5589 u32 32) u96 96),(R u4 Z973 4),(R u4 Z973 4)⟩,⟨(R u68 Z1863 68),Z6466,(R u68 Z1863 68),(R u68 Z1863 68)⟩,⟨(R u53 Z2762 53),Z7442,(R u53 Z2762 53),(R u53 Z2762 53)⟩,Z3826⟩⟩,⟨⟨⟨Z175,Z4668,Z175,Z175⟩,⟨Z1164,(R Z5839 u120 120),Z1164,Z1164⟩,⟨Z2202,Z6773,Z2202,Z2202⟩,⟨(R Z3075 u64 64),Z7665,(R Z3075 u64 64),(R Z3075 u64 64)⟩⟩,⟨⟨(R Z514 u15 15),Z5093,(R Z514 u15 15),(R Z514 u15 15)⟩,⟨Z1392,Z6057,Z1392,Z1392⟩,⟨(R u46 Z2456 46),Z6976,(R u46 Z2456 46),(R u46 Z2456 46)⟩,Z3390⟩,⟨⟨(R (R Z784 u14 14) u32 32),(R (R Z5399 u90 90) u120 120),(R (R Z784 u14 14) u32 32),(R (R Z784 u14 14) u32 32)⟩,⟨(R u65 Z1700 65),Z6321,(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨Z2679,Z7296,Z2679,Z2679⟩,Z3645⟩,⟨⟨(R u68 Z1012 68),(R (R Z5624 u32 32) u96 96),(R u68 Z1012 68),(R u68 Z1012 68)⟩,⟨Z1937,Z6525,Z1937,Z1937⟩,⟨(R u117 (R u103 Z2844 103) 117),(R Z7480 u111 111),(R u117 (R u103 Z2844 103) 117),(R u117 (R u103 Z2844 103) 117)⟩,Z3864⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),(R (R Z4201 u32 32) u96 96),(R u1 Z12 1),(R u1 Z12 1)⟩,⟨Z1076,(R (R (R Z5644 u32 32) u96 96) u124 124),Z1076,Z1076⟩,⟨(R u103 Z2022 103),Z6593,(R u103 Z2022 103),(R u103 Z2022 103)⟩,⟨(R u121 Z2931 121),(R Z7530 u64 64),(R u121 Z2931 121),(R u121 Z2931 121)⟩⟩,⟨⟨(R u78 Z262 78),(R (R (R Z4966 u15 15) u32 32) u96 96),(R u78 Z262 78),(R u78 Z262 78)⟩,⟨(R (R Z1232 u96 96) u120 120),Z5953,(R (R Z1232 u96 96) u120 120),(R (R Z1232 u96 96) u120 120)⟩,⟨Z2250,Z6818,Z2250,Z2250⟩,⟨(R Z3232 u64 64),Z7718,(R Z3232 u64 64),(R Z3232 u64 64)⟩⟩,⟨⟨(R (R Z622 u14 14) u15 15),Z5165,(R (R Z622 u14 14) u15 15),(R (R Z622 u14 14) u15 15)⟩,⟨Z1473,Z6189,Z1473,Z1473⟩,⟨(R u57 (R u53 Z2524 53) 57),Z7191,(R u57 (R u53 Z2524 53) 57),(R u57 (R u53 Z2524 53) 57)⟩,Z3498⟩,⟨⟨Z897,(R (R Z5441 u32 32) u96 96),Z897,Z897⟩,⟨(R Z1788 u39 39),Z6370,(R Z1788 u39 39),(R Z1788 u39 39)⟩,⟨(R u53 Z2729 53),Z7375,(R u53 Z2729 53),(R u53 Z2729 53)⟩,Z3743⟩⟩,⟨⟨⟨Z88,(R (R Z4433 u32 32) u96 96),Z88,Z88⟩,⟨Z1116,(R Z5694 u120 120),Z1116,Z1116⟩,⟨(R u103 Z2058 103),Z6654,(R u103 Z2058 103),(R u103 Z2058 103)⟩,⟨(R u57 Z2948 57),Z7591,(R u57 Z2948 57),(R u57 Z2948 57)⟩⟩,⟨⟨(R u103 Z322 103),(R (R Z4999 u15 15) u124 124),(R u103 Z322 103),(R u103 Z322 103)⟩,⟨(R Z1311 u10 10),Z5989,(R Z1311 u10 10),(R Z1311 u10 10)⟩,⟨(R u46 Z2302 46),Z6861,(R u46 Z2302 46),(R u46 Z2302 46)⟩,⟨(R (R Z3314 u96 96) u120 120),(R (R Z7767 u64 64) u111 111),(R (R Z3314 u96 96) u120 120),(R (R Z3314 u96 96) u120 120)⟩⟩,⟨⟨(R u78 (R u74 Z684 74) 78),(R (R (R Z5243 u32 32) u96 96) u120 120),(R u78 (R u74 Z684 74) 78),(R u78 (R u74 Z684 74) 78)⟩,⟨Z1535,Z6237,Z1535,Z1535⟩,⟨Z2607,Z7221,Z2607,Z2607⟩,Z3547⟩,⟨⟨Z948,(R (R Z5514 u32 32) u96 96),Z948,Z948⟩,⟨(R u4 Z1834 4),Z6422,(R u4 Z1834 4),(R u4 Z1834 4)⟩,⟨(R u117 Z2749 117),Z7424,(R u117 Z2749 117),(R u117 Z2749 117)⟩,Z3792⟩⟩,⟨⟨⟨(R u4 Z154 4),(R (R Z4464 u32 32) u96 96),(R u4 Z154 4),(R u4 Z154 4)⟩,⟨Z1137,(R Z5808 u124 124),Z1137,Z1137⟩,⟨(R u106 (R u74 Z2171 74) 106),(R Z6730 u64 64),(R u106 (R u74 Z2171 74) 106),(R u106 (R u74 Z2171 74) 106)⟩,⟨(R u57 Z3013 57),(R Z7640 u111 111),(R u57 Z3013 57),(R u57 Z3013 57)⟩⟩,⟨⟨(R u68 Z365 68),(R (R Z5044 u15 15) u124 124),(R u68 Z365 68),(R u68 Z365 68)⟩,⟨Z1375,Z6033,Z1375,Z1375⟩,⟨(R u46 (R (R Z2374 u14 14) u42 42) 46),(R Z6931 u64 64),(R u46 (R (R Z2374 u14 14) u42 42) 46),(R u46 (R (R Z2374 u14 14) u42 42) 46)⟩,⟨Z3359,(R (R Z7847 u64 64) u111 111),Z3359,Z3359⟩⟩,⟨⟨Z748,(R (R (R Z5347 u32 32) u90 90) u96 96),Z748,Z748⟩,⟨Z1596,Z6293,Z1596,Z1596⟩,⟨Z2662,Z7251,Z2662,Z2662⟩,Z3594⟩,⟨⟨(R u4 Z982 4),(R (R Z5593 u32 32) u96 96),(R u4 Z982 4),(R u4 Z982 4)⟩,⟨(R u117 (R u103 Z1900 103) 117),Z6485,(R u117 (R u103 Z1900 103) 117),(R u117 (R u103 Z1900 103) 117)⟩,⟨(R u117 Z2786 117),(R Z7450 u111 111),(R u117 Z2786 117),(R u117 Z2786 117)⟩,Z3830⟩⟩,⟨⟨⟨(R u65 Z202 65),(R (R (R Z4908 u15 15) u32 32) u96 96),(R u65 Z202 65),(R u65 Z202 65)⟩,⟨Z1177,(R Z5854 u124 124),Z1177,Z1177⟩,⟨Z2212,Z6780,Z2212,Z2212⟩,⟨(R u57 (R u53 Z3122 53) 57),(R Z7675 u111 111),(R u57 (R u53 Z3122 53) 57),(R u57 (R u53 Z3122 53) 57)⟩⟩,⟨⟨(R Z519 u15 15),(R (R Z5102 u32 32) u96 96),(R Z519 u15 15),(R Z519 u15 15)⟩,⟨Z1403,Z6070,Z1403,Z1403⟩,⟨Z2463,(R Z6981 u64 64),Z2463,Z2463⟩,Z3427⟩,⟨⟨(R (R Z809 u76 76) u96 96),(R Z5406 u90 90),(R (R Z809 u76 76) u96 96),(R (R Z809 u76 76) u96 96)⟩,⟨(R Z1734 u42 42),Z6330,(R Z1734 u42 42),(R Z1734 u42 42)⟩,⟨Z2689,Z7305,Z2689,Z2689⟩,Z3690⟩,⟨⟨Z1018,(R (R (R Z5628 u32 32) u96 96) u120 120),Z1018,Z1018⟩,⟨Z1951,Z6537,Z1951,Z1951⟩,⟨(R u117 (R u103 Z2848 103) 117),(R Z7488 u64 64),(R u117 (R u103 Z2848 103) 117),(R u117 (R u103 Z2848 103) 117)⟩,Z3874⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),(R (R (R Z4263 u32 32) u90 90) u96 96),(R u1 Z16 1),(R u1 Z16 1)⟩,⟨Z1093,(R (R (R Z5648 u32 32) u96 96) u120 120),Z1093,Z1093⟩,⟨(R (R u103 Z2027 103) u111 111),Z6606,(R (R u103 Z2027 103) u111 111),(R (R u103 Z2027 103) u111 111)⟩,⟨(R u121 Z2935 121),(R Z7551 u64 64),(R u121 Z2935 121),(R u121 Z2935 121)⟩⟩,⟨⟨(R u78 Z274 78),(R (R (R Z4982 u15 15) u32 32) u96 96),(R u78 Z274 78),(R u78 Z274 78)⟩,⟨(R u57 Z1239 57),Z5965,(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨(R Z2263 u42 42),(R Z6826 u111 111),(R Z2263 u42 42),(R Z2263 u42 42)⟩,⟨Z3237,(R (R Z7731 u64 64) u111 111),Z3237,Z3237⟩⟩,⟨⟨(R u78 Z629 78),(R Z5189 u120 120),(R u78 Z629 78),(R u78 Z629 78)⟩,⟨Z1485,Z6201,Z1485,Z1485⟩,⟨(R u121 (R u117 Z2550 117) 121),Z7196,(R u121 (R u117 Z2550 117) 121),(R u121 (R u117 Z2550 117) 121)⟩,Z3505⟩,⟨⟨(R (R Z914 u66 66) u90 90),Z5452,(R (R Z914 u66 66) u90 90),(R (R Z914 u66 66) u90 90)⟩,⟨(R u103 Z1802 103),Z6382,(R u103 Z1802 103),(R u103 Z1802 103)⟩,⟨(R u53 Z2736 53),(R Z7387 u64 64),(R u53 Z2736 53),(R u53 Z2736 53)⟩,Z3753⟩⟩,⟨⟨⟨(R u4 (R u1 Z92 1) 4),(R (R Z4439 u32 32) u96 96),(R u4 (R u1 Z92 1) 4),(R u4 (R u1 Z92 1) 4)⟩,⟨Z1120,Z5700,Z1120,Z1120⟩,⟨(R Z2082 u120 120),(R Z6677 u111 111),(R Z2082 u120 120),(R Z2082 u120 120)⟩,⟨(R u57 Z2955 57),Z7600,(R u57 Z2955 57),(R u57 Z2955 57)⟩⟩,⟨⟨Z334,(R Z5028 u15 15),Z334,Z334⟩,⟨Z1346,Z5997,Z1346,Z1346⟩,⟨Z2321,(R Z6881 u111 111),Z2321,Z2321⟩,⟨Z3319,(R Z7805 u111 111),Z3319,Z3319⟩⟩,⟨⟨(R u78 Z692 78),Z5278,(R u78 Z692 78),(R u78 Z692 78)⟩,⟨Z1553,Z6249,Z1553,Z1553⟩,⟨Z2611,Z7232,Z2611,Z2611⟩,Z3564⟩,⟨⟨Z958,(R (R (R Z5518 u32 32) u96 96) u124 124),Z958,Z958⟩,⟨(R u68 Z1848 68),Z6441,(R u68 Z1848 68),(R u68 Z1848 68)⟩,⟨Z2753,(R Z7431 u111 111),Z2753,Z2753⟩,Z3797⟩⟩,⟨⟨⟨(R u4 Z158 4),Z4484,(R u4 Z158 4),(R u4 Z158 4)⟩,⟨Z1153,Z5818,Z1153,Z1153⟩,⟨(R u106 (R u74 Z2182 74) 106),Z6752,(R u106 (R u74 Z2182 74) 106),(R u106 (R u74 Z2182 74) 106)⟩,⟨(R u121 Z3037 121),Z7646,(R u121 Z3037 121),(R u121 Z3037 121)⟩⟩,⟨⟨(R u68 Z373 68),(R Z5069 u120 120),(R u68 Z373 68),(R u68 Z373 68)⟩,⟨Z1381,Z6041,Z1381,Z1381⟩,⟨Z2413,Z6940,Z2413,Z2413⟩,Z3376⟩,⟨⟨(R Z756 u111 111),(R (R (R Z5351 u32 32) u90 90) u96 96),(R Z756 u111 111),(R Z756 u111 111)⟩,⟨(R Z1600 u96 96),Z6301,(R Z1600 u96 96),(R Z1600 u96 96)⟩,⟨Z2667,(R Z7256 u64 64),Z2667,Z2667⟩,Z3620⟩,⟨⟨(R u4 Z989 4),(R (R Z5597 u32 32) u96 96),(R u4 Z989 4),(R u4 Z989 4)⟩,⟨(R u117 (R u103 Z1909 103) 117),Z6493,(R u117 (R u103 Z1909 103) 117),(R u117 (R u103 Z1909 103) 117)⟩,⟨(R Z2805 u120 120),Z7466,(R Z2805 u120 120),(R Z2805 u120 120)⟩,Z3839⟩⟩,⟨⟨⟨(R u65 Z212 65),(R (R Z4937 u15 15) u90 90),(R u65 Z212 65),(R u65 Z212 65)⟩,⟨Z1181,(R Z5867 u124 124),Z1181,Z1181⟩,⟨Z2225,Z6786,Z2225,Z2225⟩,⟨(R u121 (R u117 Z3148 117) 121),(R Z7681 u64 64),(R u121 (R u117 Z3148 117) 121),(R u121 (R u117 Z3148 117) 121)⟩⟩,⟨⟨(R (R Z543 u73 73) u76 76),(R (R Z5119 u32 32) u96 96),(R (R Z543 u73 73) u76 76),(R (R Z543 u73 73) u76 76)⟩,⟨(R Z1415 u32 32),Z6082,(R Z1415 u32 32),(R Z1415 u32 32)⟩,⟨Z2472,(R Z7021 u64 64),Z2472,Z2472⟩,Z3445⟩,⟨⟨(R u65 Z843 65),(R (R Z5418 u32 32) u96 96),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R Z1738 u42 42),Z6342,(R Z1738 u42 42),(R Z1738 u42 42)⟩,⟨(R (R Z2713 u120 120) u124 124),Z7326,(R (R Z2713 u120 120) u124 124),(R (R Z2713 u120 120) u124 124)⟩,Z3696⟩,⟨⟨(R u53 Z1033 53),(R (R Z5632 u32 32) u96 96),(R u53 Z1033 53),(R u53 Z1033 53)⟩,⟨Z1966,Z6546,Z1966,Z1966⟩,⟨(R Z2883 u64 64),Z7504,(R Z2883 u64 64),(R Z2883 u64 64)⟩,Z3879⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z4340,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z1101,(R (R Z5652 u32 32) u96 96),Z1101,Z1101⟩,⟨Z2042,(R Z6618 u111 111),Z2042,Z2042⟩,⟨(R u121 Z2939 121),(R Z7560 u64 64),(R u121 Z2939 121),(R u121 Z2939 121)⟩⟩,⟨⟨(R Z304 u39 39),(R (R (R Z4986 u15 15) u32 32) u96 96),(R Z304 u39 39),(R Z304 u39 39)⟩,⟨(R u121 Z1274 121),Z5973,(R u121 Z1274 121),(R u121 Z1274 121)⟩,⟨(R Z2268 u42 42),Z6833,(R Z2268 u42 42),(R Z2268 u42 42)⟩,⟨Z3259,Z7742,Z3259,Z3259⟩⟩,⟨⟨Z639,(R (R Z5222 u32 32) u96 96),Z639,Z639⟩,⟨Z1498,Z6210,Z1498,Z1498⟩,⟨Z2581,Z7205,Z2581,Z2581⟩,Z3531⟩,⟨⟨Z935,Z5489,Z935,Z935⟩,⟨Z1815,(R Z6398 u64 64),Z1815,Z1815⟩,⟨(R u117 Z2740 117),Z7403,(R u117 Z2740 117),(R u117 Z2740 117)⟩,Z3775⟩⟩,⟨⟨⟨(R u68 (R u65 Z118 65) 68),(R (R Z4444 u32 32) u96 96),(R u68 (R u65 Z118 65) 68),(R u68 (R u65 Z118 65) 68)⟩,⟨Z1124,Z5797,Z1124,Z1124⟩,⟨(R u121 (R u106 Z2112 106) 121),(R Z6686 u64 64),(R u121 (R u106 Z2112 106) 121),(R u121 (R u106 Z2112 106) 121)⟩,⟨Z2999,(R Z7630 u111 111),Z2999,Z2999⟩⟩,⟨⟨(R u4 Z341 4),(R (R Z5033 u15 15) u124 124),(R u4 Z341 4),(R u4 Z341 4)⟩,⟨Z1363,Z6006,Z1363,Z1363⟩,⟨(R Z2346 u110 110),Z6904,(R Z2346 u110 110),(R Z2346 u110 110)⟩,⟨Z3331,(R Z7817 u64 64),Z3331,Z3331⟩⟩,⟨⟨Z733,(R (R (R Z5314 u32 32) u90 90) u96 96),Z733,Z733⟩,⟨Z1571,Z6261,Z1571,Z1571⟩,⟨Z2635,Z7240,Z2635,Z2635⟩,Z3575⟩,⟨⟨Z967,Z5552,Z967,Z967⟩,⟨(R u68 Z1857 68),Z6453,(R u68 Z1857 68),(R u68 Z1857 68)⟩,⟨(R u53 Z2757 53),Z7436,(R u53 Z2757 53),(R u53 Z2757 53)⟩,Z3803⟩⟩,⟨⟨⟨(R u68 Z169 68),Z4624,(R u68 Z169 68),(R u68 Z169 68)⟩,⟨Z1158,Z5830,Z1158,Z1158⟩,⟨Z2194,Z6758,Z2194,Z2194⟩,⟨(R u121 Z3041 121),(R Z7657 u111 111),(R u121 Z3041 121),(R u121 Z3041 121)⟩⟩,⟨⟨Z384,(R Z5080 u90 90),Z384,Z384⟩,⟨Z1388,Z6049,Z1388,Z1388⟩,⟨(R (R Z2426 u15 15) u39 39),(R Z6958 u64 64),(R (R Z2426 u15 15) u39 39),(R (R Z2426 u15 15) u39 39)⟩,Z3384⟩,⟨⟨(R (R Z780 u14 14) u15 15),(R (R Z5386 u90 90) u120 120),(R (R Z780 u14 14) u15 15),(R (R Z780 u14 14) u15 15)⟩,⟨Z1659,Z6309,Z1659,Z1659⟩,⟨Z2673,Z7281,Z2673,Z2673⟩,Z3639⟩,⟨⟨(R u68 Z1004 68),(R (R Z5620 u32 32) u96 96),(R u68 Z1004 68),(R u68 Z1004 68)⟩,⟨(R u117 Z1917 117),Z6510,(R u117 Z1917 117),(R u117 Z1917 117)⟩,⟨(R u53 Z2817 53),Z7474,(R u53 Z2817 53),(R u53 Z2817 53)⟩,Z3859⟩⟩,⟨⟨⟨(R u65 Z219 65),(R Z4952 u15 15),(R u65 Z219 65),(R u65 Z219 65)⟩,⟨Z1195,Z5898,Z1195,Z1195⟩,⟨(R Z2237 u111 111),(R Z6792 u64 64),(R Z2237 u111 111),(R Z2237 u111 111)⟩,⟨Z3195,Z7689,Z3195,Z3195⟩⟩,⟨⟨(R u4 Z563 4),(R (R (R Z5123 u32 32) u96 96) u120 120),(R u4 Z563 4),(R u4 Z563 4)⟩,⟨(R (R (R Z1444 u76 76) u90 90) u124 124),(R Z6098 u64 64),(R (R (R Z1444 u76 76) u90 90) u124 124),(R (R (R Z1444 u76 76) u90 90) u124 124)⟩,⟨Z2500,(R Z7036 u64 64),Z2500,Z2500⟩,Z3471⟩,⟨⟨(R u65 Z854 65),(R (R Z5431 u32 32) u96 96),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨(R u106 Z1749 106),Z6350,(R u106 Z1749 106),(R u106 Z1749 106)⟩,⟨(R (R Z2717 u120 120) u124 124),(R Z7342 u64 64),(R (R Z2717 u120 120) u124 124),(R (R Z2717 u120 120) u124 124)⟩,Z3726⟩,⟨⟨(R u117 Z1058 117),(R (R Z5636 u32 32) u96 96),(R u117 Z1058 117),(R u117 Z1058 117)⟩,⟨(R Z1975 u110 110),Z6561,(R Z1975 u110 110),(R Z1975 u110 110)⟩,⟨(R u57 Z2916 57),(R Z7511 u64 64),(R u57 Z2916 57),(R u57 Z2916 57)⟩,Z3883⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),(R (R (R Z4072 u15 15) u32 32) u96 96),(R u1 Z7 1),(R u1 Z7 1)⟩,⟨(R u117 Z1067 117),(R (R Z5641 u32 32) u96 96),(R u117 Z1067 117),(R u117 Z1067 117)⟩,⟨(R u103 Z2010 103),Z6578,(R u103 Z2010 103),(R u103 Z2010 103)⟩,⟨(R u57 Z2927 57),Z7523,(R u57 Z2927 57),(R u57 Z2927 57)⟩⟩,⟨⟨Z251,(R Z4960 u15 15),Z251,Z251⟩,⟨Z1211,Z5922,Z1211,Z1211⟩,⟨Z2242,(R Z6803 u111 111),Z2242,Z2242⟩,⟨(R Z3208 u110 110),(R Z7709 u111 111),(R Z3208 u110 110),(R Z3208 u110 110)⟩⟩,⟨⟨Z619,Z5131,Z619,Z619⟩,⟨Z1469,Z6181,Z1469,Z1469⟩,⟨(R Z2506 u110 110),Z7188,(R Z2506 u110 110),(R Z2506 u110 110)⟩,Z3491⟩,⟨⟨Z887,(R (R Z5438 u32 32) u96 96),Z887,Z887⟩,⟨Z1765,Z6362,Z1765,Z1765⟩,⟨(R u53 Z2725 53),Z7356,(R u53 Z2725 53),(R u53 Z2725 53)⟩,Z3733⟩⟩,⟨⟨⟨(R u4 (R u1 Z36 1) 4),(R (R Z4372 u32 32) u96 96),(R u4 (R u1 Z36 1) 4),(R u4 (R u1 Z36 1) 4)⟩,⟨Z1110,Z5687,Z1110,Z1110⟩,⟨(R Z2055 u39 39),Z6634,(R Z2055 u39 39),(R Z2055 u39 39)⟩,⟨(R u121 Z2944 121),Z7586,(R u121 Z2944 121),(R u121 Z2944 121)⟩⟩,⟨⟨Z315,(R Z4994 u15 15),Z315,Z315⟩,⟨Z1290,Z5982,Z1290,Z1290⟩,⟨Z2295,(R Z6845 u111 111),Z2295,Z2295⟩,⟨(R (R Z3311 u120 120) u124 124),(R Z7756 u111 111),(R (R Z3311 u120 120) u124 124),(R (R Z3311 u120 120) u124 124)⟩⟩,⟨⟨(R u78 Z680 78),(R (R Z5240 u32 32) u96 96),(R u78 Z680 78),(R u78 Z680 78)⟩,⟨Z1509,Z6226,Z1509,Z1509⟩,⟨Z2601,Z7217,Z2601,Z2601⟩,Z3543⟩,⟨⟨Z944,(R (R Z5509 u32 32) u96 96),Z944,Z944⟩,⟨(R u4 Z1828 4),Z6413,(R u4 Z1828 4),(R u4 Z1828 4)⟩,⟨(R u117 Z2745 117),Z7417,(R u117 Z2745 117),(R u117 Z2745 117)⟩,Z3786⟩⟩,⟨⟨⟨(R u4 Z151 4),(R (R (R Z4460 u32 32) u96 96) u124 124),(R u4 Z151 4),(R u4 Z151 4)⟩,⟨Z1129,(R Z5804 u124 124),Z1129,Z1129⟩,⟨(R u121 Z2126 121),Z6716,(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨(R u57 Z3010 57),Z7636,(R u57 Z3010 57),(R u57 Z3010 57)⟩⟩,⟨⟨(R u4 Z352 4),(R Z5040 u15 15),(R u4 Z352 4),(R u4 Z352 4)⟩,⟨Z1370,Z6021,Z1370,Z1370⟩,⟨(R u46 Z2362 46),Z6915,(R u46 Z2362 46),(R u46 Z2362 46)⟩,⟨Z3353,(R Z7834 u111 111),Z3353,Z3353⟩⟩,⟨⟨Z742,(R (R (R Z5344 u32 32) u90 90) u96 96),Z742,Z742⟩,⟨Z1593,Z6285,Z1593,Z1593⟩,⟨Z2658,(R Z7247 u64 64),Z2658,Z2658⟩,Z3589⟩,⟨⟨(R u4 Z976 4),(R (R Z5590 u32 32) u96 96),(R u4 Z976 4),(R u4 Z976 4)⟩,⟨(R u68 Z1864 68),Z6470,(R u68 Z1864 68),(R u68 Z1864 68)⟩,⟨(R u53 Z2763 53),Z7445,(R u53 Z2763 53),(R u53 Z2763 53)⟩,Z3827⟩⟩,⟨⟨⟨(R u1 Z176 1),Z4676,(R u1 Z176 1),(R u1 Z176 1)⟩,⟨Z1165,Z5841,Z1165,Z1165⟩,⟨Z2207,Z6777,Z2207,Z2207⟩,⟨Z3076,(R Z7666 u64 64),Z3076,Z3076⟩⟩,⟨⟨(R Z515 u15 15),Z5094,(R Z515 u15 15),(R Z515 u15 15)⟩,⟨Z1393,Z6058,Z1393,Z1393⟩,⟨(R u46 Z2458 46),Z6977,(R u46 Z2458 46),(R u46 Z2458 46)⟩,Z3422⟩,⟨⟨(R u78 Z786 78),(R Z5403 u90 90),(R u78 Z786 78),(R u78 Z786 78)⟩,⟨Z1706,Z6322,Z1706,Z1706⟩,⟨Z2681,Z7297,Z2681,Z2681⟩,Z3647⟩,⟨⟨(R u68 Z1013 68),(R (R Z5625 u32 32) u96 96),(R u68 Z1013 68),(R u68 Z1013 68)⟩,⟨(R u46 Z1939 46),Z6526,(R u46 Z1939 46),(R u46 Z1939 46)⟩,⟨(R u117 Z2845 117),(R Z7482 u64 64),(R u117 Z2845 117),(R u117 Z2845 117)⟩,Z3866⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),(R (R Z4203 u32 32) u96 96),(R u1 Z13 1),(R u1 Z13 1)⟩,⟨Z1087,(R (R Z5645 u32 32) u96 96),Z1087,Z1087⟩,⟨(R (R u103 Z2024 103) u111 111),(R Z6598 u64 64),(R (R u103 Z2024 103) u111 111),(R (R u103 Z2024 103) u111 111)⟩,⟨(R u121 Z2932 121),Z7531,(R u121 Z2932 121),(R u121 Z2932 121)⟩⟩,⟨⟨(R u78 Z263 78),(R Z4971 u15 15),(R u78 Z263 78),(R u78 Z263 78)⟩,⟨(R (R Z1233 u96 96) u120 120),Z5954,(R (R Z1233 u96 96) u120 120),(R (R Z1233 u96 96) u120 120)⟩,⟨Z2252,Z6821,Z2252,Z2252⟩,⟨(R Z3233 u64 64),(R Z7720 u111 111),(R Z3233 u64 64),(R Z3233 u64 64)⟩⟩,⟨⟨(R (R Z623 u14 14) u15 15),Z5167,(R (R Z623 u14 14) u15 15),(R (R Z623 u14 14) u15 15)⟩,⟨Z1474,Z6193,Z1474,Z1474⟩,⟨(R u57 (R u53 Z2525 53) 57),Z7192,(R u57 (R u53 Z2525 53) 57),(R u57 (R u53 Z2525 53) 57)⟩,Z3500⟩,⟨⟨Z903,(R (R Z5442 u32 32) u96 96),Z903,Z903⟩,⟨Z1789,Z6373,Z1789,Z1789⟩,⟨(R u53 Z2731 53),Z7377,(R u53 Z2731 53),(R u53 Z2731 53)⟩,Z3745⟩⟩,⟨⟨⟨(R u4 (R u1 Z89 1) 4),(R (R Z4435 u32 32) u96 96),(R u4 (R u1 Z89 1) 4),(R u4 (R u1 Z89 1) 4)⟩,⟨Z1117,Z5696,Z1117,Z1117⟩,⟨(R u103 Z2060 103),(R Z6662 u111 111),(R u103 Z2060 103),(R u103 Z2060 103)⟩,⟨(R u57 Z2950 57),Z7595,(R u57 Z2950 57),(R u57 Z2950 57)⟩⟩,⟨⟨(R u103 Z323 103),(R Z5000 u15 15),(R u103 Z323 103),(R u103 Z323 103)⟩,⟨(R Z1312 u10 10),Z5990,(R Z1312 u10 10),(R Z1312 u10 10)⟩,⟨(R u46 Z2304 46),(R Z6862 u64 64),(R u46 Z2304 46),(R u46 Z2304 46)⟩,⟨(R (R (R Z3315 u96 96) u120 120) u124 124),(R Z7768 u64 64),(R (R (R Z3315 u96 96) u120 120) u124 124),(R (R (R Z3315 u96 96) u120 120) u124 124)⟩⟩,⟨⟨(R u78 Z686 78),(R (R (R Z5244 u32 32) u96 96) u124 124),(R u78 Z686 78),(R u78 Z686 78)⟩,⟨(R u78 Z1536 78),Z6238,(R u78 Z1536 78),(R u78 Z1536 78)⟩,⟨Z2608,Z7227,Z2608,Z2608⟩,Z3548⟩,⟨⟨Z950,(R (R Z5515 u32 32) u96 96),Z950,Z950⟩,⟨(R u4 Z1836 4),Z6426,(R u4 Z1836 4),(R u4 Z1836 4)⟩,⟨(R u117 Z2750 117),Z7426,(R u117 Z2750 117),(R u117 Z2750 117)⟩,Z3793⟩⟩,⟨⟨⟨(R u4 Z155 4),(R (R Z4465 u32 32) u96 96),(R u4 Z155 4),(R u4 Z155 4)⟩,⟨Z1146,(R (R Z5811 u120 120) u124 124),Z1146,Z1146⟩,⟨(R u106 Z2176 106),Z6749,(R u106 Z2176 106),(R u106 Z2176 106)⟩,⟨(R u57 Z3014 57),Z7641,(R u57 Z3014 57),(R u57 Z3014 57)⟩⟩,⟨⟨(R u68 Z366 68),(R (R Z5048 u15 15) u124 124),(R u68 Z366 68),(R u68 Z366 68)⟩,⟨Z1377,Z6034,Z1377,Z1377⟩,⟨Z2402,Z6934,Z2402,Z2402⟩,⟨Z3372,(R Z7848 u64 64),Z3372,Z3372⟩⟩,⟨⟨(R Z753 u111 111),(R (R (R (R Z5348 u32 32) u90 90) u96 96) u120 120),(R Z753 u111 111),(R Z753 u111 111)⟩,⟨Z1597,Z6294,Z1597,Z1597⟩,⟨Z2663,Z7252,Z2663,Z2663⟩,Z3596⟩,⟨⟨(R u4 Z984 4),(R (R (R Z5594 u32 32) u96 96) u120 120),(R u4 Z984 4),(R u4 Z984 4)⟩,⟨(R u117 Z1903 117),Z6486,(R u117 Z1903 117),(R u117 Z1903 117)⟩,⟨(R u117 Z2787 117),(R Z7452 u64 64),(R u117 Z2787 117),(R u117 Z2787 117)⟩,Z3833⟩⟩,⟨⟨⟨(R u65 Z206 65),(R Z4913 u15 15),(R u65 Z206 65),(R u65 Z206 65)⟩,⟨Z1178,Z5855,Z1178,Z1178⟩,⟨Z2219,Z6781,Z2219,Z2219⟩,⟨(R u57 (R u53 Z3123 53) 57),Z7676,(R u57 (R u53 Z3123 53) 57),(R u57 (R u53 Z3123 53) 57)⟩⟩,⟨⟨Z538,Z5107,Z538,Z538⟩,⟨Z1404,Z6074,Z1404,Z1404⟩,⟨(R u46 Z2465 46),(R Z6991 u64 64),(R u46 Z2465 46),(R u46 Z2465 46)⟩,Z3430⟩,⟨⟨Z811,(R (R Z5408 u90 90) u120 120),Z811,Z811⟩,⟨Z1735,(R Z6337 u111 111),Z1735,Z1735⟩,⟨Z2690,Z7312,Z2690,Z2690⟩,Z3691⟩,⟨⟨Z1023,(R (R (R Z5629 u32 32) u96 96) u124 124),Z1023,Z1023⟩,⟨Z1954,Z6538,Z1954,Z1954⟩,⟨Z2878,Z7493,Z2878,Z2878⟩,Z3875⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R (R (R Z4264 u32 32) u90 90) u96 96),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z1098,(R (R (R Z5649 u32 32) u96 96) u120 120),Z1098,Z1098⟩,⟨(R (R u103 Z2028 103) u111 111),Z6609,(R (R u103 Z2028 103) u111 111),(R (R u103 Z2028 103) u111 111)⟩,⟨(R u121 Z2936 121),(R Z7554 u111 111),(R u121 Z2936 121),(R u121 Z2936 121)⟩⟩,⟨⟨(R Z277 u66 66),(R (R (R Z4983 u15 15) u32 32) u96 96),(R Z277 u66 66),(R Z277 u66 66)⟩,⟨(R u57 Z1242 57),Z5966,(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨(R Z2264 u42 42),Z6827,(R Z2264 u42 42),(R Z2264 u42 42)⟩,⟨Z3244,(R Z7732 u64 64),Z3244,Z3244⟩⟩,⟨⟨(R u78 Z633 78),(R (R (R Z5195 u32 32) u90 90) u96 96),(R u78 Z633 78),(R u78 Z633 78)⟩,⟨Z1495,Z6202,Z1495,Z1495⟩,⟨(R u121 (R u117 Z2551 117) 121),(R Z7199 u111 111),(R u121 (R u117 Z2551 117) 121),(R u121 (R u117 Z2551 117) 121)⟩,Z3506⟩,⟨⟨(R (R Z915 u66 66) u90 90),(R Z5478 u124 124),(R (R Z915 u66 66) u90 90),(R (R Z915 u66 66) u90 90)⟩,⟨(R u103 Z1803 103),(R Z6390 u111 111),(R u103 Z1803 103),(R u103 Z1803 103)⟩,⟨(R u117 Z2737 117),(R Z7397 u64 64),(R u117 Z2737 117),(R u117 Z2737 117)⟩,Z3754⟩⟩,⟨⟨⟨(R u68 (R u65 Z115 65) 68),(R (R Z4440 u32 32) u96 96),(R u68 (R u65 Z115 65) 68),(R u68 (R u65 Z115 65) 68)⟩,⟨Z1121,(R Z5705 u124 124),Z1121,Z1121⟩,⟨Z2083,(R Z6678 u111 111),Z2083,Z2083⟩,⟨(R u121 Z2977 121),Z7616,(R u121 Z2977 121),(R u121 Z2977 121)⟩⟩,⟨⟨(R u4 Z335 4),(R Z5029 u15 15),(R u4 Z335 4),(R u4 Z335 4)⟩,⟨Z1347,Z5998,Z1347,Z1347⟩,⟨(R (R Z2342 u110 110) u111 111),(R (R Z6882 u64 64) u111 111),(R (R Z2342 u110 110) u111 111),(R (R Z2342 u110 110) u111 111)⟩,⟨Z3321,Z7806,Z3321,Z3321⟩⟩,⟨⟨(R u78 (R u74 Z695 74) 78),Z5285,(R u78 (R u74 Z695 74) 78),(R u78 (R u74 Z695 74) 78)⟩,⟨Z1564,Z6250,Z1564,Z1564⟩,⟨Z2613,Z7236,Z2613,Z2613⟩,Z3566⟩,⟨⟨Z961,(R (R Z5519 u32 32) u96 96),Z961,Z961⟩,⟨(R u68 Z1851 68),Z6442,(R u68 Z1851 68),(R u68 Z1851 68)⟩,⟨(R u53 Z2754 53),Z7432,(R u53 Z2754 53),(R u53 Z2754 53)⟩,Z3799⟩⟩,⟨⟨⟨(R u68 Z160 68),Z4488,(R u68 Z160 68),(R u68 Z160 68)⟩,⟨Z1154,Z5821,Z1154,Z1154⟩,⟨(R (R u106 Z2183 106) u110 110),Z6753,(R (R u106 Z2183 106) u110 110),(R (R u106 Z2183 106) u110 110)⟩,⟨(R u121 Z3038 121),(R Z7649 u111 111),(R u121 Z3038 121),(R u121 Z3038 121)⟩⟩,⟨⟨(R u68 Z377 68),(R Z5070 u124 124),(R u68 Z377 68),(R u68 Z377 68)⟩,⟨Z1384,Z6042,Z1384,Z1384⟩,⟨(R (R Z2423 u15 15) u39 39),Z6944,(R (R Z2423 u15 15) u39 39),(R (R Z2423 u15 15) u39 39)⟩,Z3378⟩,⟨⟨(R Z757 u111 111),(R Z5355 u90 90),(R Z757 u111 111),(R Z757 u111 111)⟩,⟨(R Z1601 u96 96),Z6302,(R Z1601 u96 96),(R Z1601 u96 96)⟩,⟨Z2668,Z7259,Z2668,Z2668⟩,Z3632⟩,⟨⟨(R u4 Z990 4),(R (R Z5617 u32 32) u96 96),(R u4 Z990 4),(R u4 Z990 4)⟩,⟨(R u117 (R u103 Z1911 103) 117),Z6501,(R u117 (R u103 Z1911 103) 117),(R u117 (R u103 Z1911 103) 117)⟩,⟨(R u53 Z2807 53),(R Z7467 u64 64),(R u53 Z2807 53),(R u53 Z2807 53)⟩,Z3841⟩⟩,⟨⟨⟨(R u65 Z213 65),(R (R (R (R Z4939 u15 15) u32 32) u90 90) u96 96),(R u65 Z213 65),(R u65 Z213 65)⟩,⟨Z1182,Z5874,Z1182,Z1182⟩,⟨Z2230,Z6787,Z2230,Z2230⟩,⟨(R u121 (R u117 Z3149 117) 121),(R Z7685 u111 111),(R u121 (R u117 Z3149 117) 121),(R u121 (R u117 Z3149 117) 121)⟩⟩,⟨⟨(R u4 Z551 4),(R (R Z5120 u32 32) u96 96),(R u4 Z551 4),(R u4 Z551 4)⟩,⟨(R Z1419 u32 32),(R Z6090 u111 111),(R Z1419 u32 32),(R Z1419 u32 32)⟩,⟨Z2497,Z7025,Z2497,Z2497⟩,Z3446⟩,⟨⟨(R u65 Z845 65),Z5423,(R u65 Z845 65),(R u65 Z845 65)⟩,⟨(R u106 Z1743 106),(R Z6345 u64 64),(R u106 Z1743 106),(R u106 Z1743 106)⟩,⟨(R (R Z2714 u120 120) u124 124),Z7332,(R (R Z2714 u120 120) u124 124),(R (R Z2714 u120 120) u124 124)⟩,Z3716⟩,⟨⟨(R u53 Z1038 53),(R (R Z5633 u32 32) u96 96),(R u53 Z1038 53),(R u53 Z1038 53)⟩,⟨(R Z1971 u110 110),Z6549,(R Z1971 u110 110),(R Z1971 u110 110)⟩,⟨(R Z2884 u64 64),Z7506,(R Z2884 u64 64),(R Z2884 u64 64)⟩,Z3880⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z4352,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z1104,Z5675,Z1104,Z1104⟩,⟨Z2044,Z6621,Z2044,Z2044⟩,⟨(R u121 Z2940 121),Z7567,(R u121 Z2940 121),(R u121 Z2940 121)⟩⟩,⟨⟨(R (R Z306 u15 15) u39 39),(R (R (R (R Z4987 u15 15) u32 32) u96 96) u120 120),(R (R Z306 u15 15) u39 39),(R (R Z306 u15 15) u39 39)⟩,⟨(R u121 Z1276 121),Z5974,(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨(R u106 Z2269 106),(R Z6836 u111 111),(R u106 Z2269 106),(R u106 Z2269 106)⟩,⟨(R Z3260 u111 111),Z7746,(R Z3260 u111 111),(R Z3260 u111 111)⟩⟩,⟨⟨Z640,Z5228,Z640,Z640⟩,⟨Z1499,Z6213,Z1499,Z1499⟩,⟨Z2582,Z7207,Z2582,Z2582⟩,Z3534⟩,⟨⟨Z938,Z5493,Z938,Z938⟩,⟨Z1818,Z6401,Z1818,Z1818⟩,⟨(R u117 Z2741 117),Z7405,(R u117 Z2741 117),(R u117 Z2741 117)⟩,Z3776⟩⟩,⟨⟨⟨(R u4 Z145 4),(R (R Z4447 u32 32) u96 96),(R u4 Z145 4),(R u4 Z145 4)⟩,⟨Z1125,(R Z5798 u120 120),Z1125,Z1125⟩,⟨(R u121 (R u106 Z2115 106) 121),(R Z6702 u111 111),(R u121 (R u106 Z2115 106) 121),(R u121 (R u106 Z2115 106) 121)⟩,⟨(R u57 Z3000 57),(R (R Z7631 u64 64) u111 111),(R u57 Z3000 57),(R u57 Z3000 57)⟩⟩,⟨⟨(R u4 Z345 4),(R Z5034 u15 15),(R u4 Z345 4),(R u4 Z345 4)⟩,⟨Z1364,Z6009,Z1364,Z1364⟩,⟨(R Z2347 u111 111),Z6905,(R Z2347 u111 111),(R Z2347 u111 111)⟩,⟨Z3339,(R Z7820 u111 111),Z3339,Z3339⟩⟩,⟨⟨Z734,(R (R (R Z5327 u32 32) u90 90) u96 96),Z734,Z734⟩,⟨(R (R Z1574 u15 15) u32 32),Z6262,(R (R Z1574 u15 15) u32 32),(R (R Z1574 u15 15) u32 32)⟩,⟨Z2639,Z7241,Z2639,Z2639⟩,Z3579⟩,⟨⟨Z968,Z5559,Z968,Z968⟩,⟨(R u68 Z1859 68),Z6454,(R u68 Z1859 68),(R u68 Z1859 68)⟩,⟨(R u53 Z2758 53),Z7437,(R u53 Z2758 53),(R u53 Z2758 53)⟩,Z3805⟩⟩,⟨⟨⟨(R u68 Z170 68),Z4632,(R u68 Z170 68),(R u68 Z170 68)⟩,⟨Z1160,(R Z5835 u124 124),Z1160,Z1160⟩,⟨Z2196,Z6762,Z2196,Z2196⟩,⟨Z3072,(R Z7659 u64 64),Z3072,Z3072⟩⟩,⟨⟨(R u1 Z398 1),(R Z5087 u90 90),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨Z1389,Z6050,Z1389,Z1389⟩,⟨(R (R Z2427 u15 15) u39 39),Z6964,(R (R Z2427 u15 15) u39 39),(R (R Z2427 u15 15) u39 39)⟩,Z3385⟩,⟨⟨(R (R (R Z781 u14 14) u15 15) u32 32),(R Z5390 u90 90),(R (R (R Z781 u14 14) u15 15) u32 32),(R (R (R Z781 u14 14) u15 15) u32 32)⟩,⟨(R u1 Z1663 1),Z6310,(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨Z2675,Z7285,Z2675,Z2675⟩,Z3641⟩,⟨⟨(R u68 Z1006 68),(R (R (R Z5621 u32 32) u96 96) u120 120),(R u68 Z1006 68),(R u68 Z1006 68)⟩,⟨Z1924,Z6513,Z1924,Z1924⟩,⟨(R u53 Z2819 53),(R Z7476 u111 111),(R u53 Z2819 53),(R u53 Z2819 53)⟩,Z3860⟩⟩,⟨⟨⟨Z225,(R (R (R Z4953 u15 15) u32 32) u96 96),Z225,Z225⟩,⟨Z1198,Z5902,Z1198,Z1198⟩,⟨(R Z2238 u111 111),Z6794,(R Z2238 u111 111),(R Z2238 u111 111)⟩,⟨Z3199,Z7691,Z3199,Z3199⟩⟩,⟨⟨(R u4 Z564 4),(R (R (R Z5124 u32 32) u96 96) u124 124),(R u4 Z564 4),(R u4 Z564 4)⟩,⟨(R (R (R Z1445 u76 76) u96 96) u124 124),Z6169,(R (R (R Z1445 u76 76) u96 96) u124 124),(R (R (R Z1445 u76 76) u96 96) u124 124)⟩,⟨(R (R Z2501 u110 110) u111 111),Z7173,(R (R Z2501 u110 110) u111 111),(R (R Z2501 u110 110) u111 111)⟩,Z3472⟩,⟨⟨Z859,(R (R Z5434 u32 32) u96 96),Z859,Z859⟩,⟨Z1750,Z6353,Z1750,Z1750⟩,⟨(R (R Z2718 u120 120) u124 124),Z7345,(R (R Z2718 u120 120) u124 124),(R (R Z2718 u120 120) u124 124)⟩,Z3727⟩,⟨⟨(R u117 Z1059 117),(R (R Z5637 u32 32) u96 96),(R u117 Z1059 117),(R u117 Z1059 117)⟩,⟨(R Z1976 u110 110),Z6562,(R Z1976 u110 110),(R Z1976 u110 110)⟩,⟨(R u57 Z2918 57),Z7514,(R u57 Z2918 57),(R u57 Z2918 57)⟩,Z3884⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),(R (R Z4139 u32 32) u96 96),(R u1 Z8 1),(R u1 Z8 1)⟩,⟨(R u117 Z1069 117),(R (R Z5642 u32 32) u96 96),(R u117 Z1069 117),(R u117 Z1069 117)⟩,⟨(R u103 Z2013 103),Z6581,(R u103 Z2013 103),(R u103 Z2013 103)⟩,⟨(R u57 Z2929 57),Z7525,(R u57 Z2929 57),(R u57 Z2929 57)⟩⟩,⟨⟨(R Z253 u14 14),(R Z4961 u15 15),(R Z253 u14 14),(R Z253 u14 14)⟩,⟨(R Z1229 u96 96),Z5934,(R Z1229 u96 96),(R Z1229 u96 96)⟩,⟨Z2247,(R Z6805 u64 64),Z2247,Z2247⟩,⟨(R Z3209 u110 110),Z7710,(R Z3209 u110 110),(R Z3209 u110 110)⟩⟩,⟨⟨(R (R Z620 u14 14) u15 15),(R Z5134 u120 120),(R (R Z620 u14 14) u15 15),(R (R Z620 u14 14) u15 15)⟩,⟨Z1471,Z6185,Z1471,Z1471⟩,⟨(R u57 (R u53 Z2512 53) 57),Z7189,(R u57 (R u53 Z2512 53) 57),(R u57 (R u53 Z2512 53) 57)⟩,Z3495⟩,⟨⟨Z888,(R (R (R Z5439 u32 32) u96 96) u120 120),Z888,Z888⟩,⟨Z1779,Z6365,Z1779,Z1779⟩,⟨(R u53 Z2726 53),(R Z7361 u64 64),(R u53 Z2726 53),(R u53 Z2726 53)⟩,Z3735⟩⟩,⟨⟨⟨(R u4 (R u1 Z38 1) 4),(R (R Z4423 u32 32) u96 96),(R u4 (R u1 Z38 1) 4),(R u4 (R u1 Z38 1) 4)⟩,⟨Z1113,Z5688,Z1113,Z1113⟩,⟨Z2056,(R Z6642 u111 111),Z2056,Z2056⟩,⟨(R u121 Z2945 121),(R Z7587 u64 64),(R u121 Z2945 121),(R u121 Z2945 121)⟩⟩,⟨⟨(R u103 Z316 103),(R Z4995 u15 15),(R u103 Z316 103),(R u103 Z316 103)⟩,⟨Z1299,Z5983,Z1299,Z1299⟩,⟨(R u46 Z2297 46),(R Z6847 u64 64),(R u46 Z2297 46),(R u46 Z2297 46)⟩,⟨(R (R (R Z3312 u96 96) u120 120) u124 124),(R Z7758 u64 64),(R (R (R Z3312 u96 96) u120 120) u124 124),(R (R (R Z3312 u96 96) u120 120) u124 124)⟩⟩,⟨⟨(R u78 Z681 78),(R (R Z5241 u32 32) u96 96),(R u78 Z681 78),(R u78 Z681 78)⟩,⟨Z1518,Z6233,Z1518,Z1518⟩,⟨Z2602,Z7219,Z2602,Z2602⟩,Z3545⟩,⟨⟨Z945,(R (R Z5512 u32 32) u96 96),Z945,Z945⟩,⟨(R u4 Z1831 4),Z6417,(R u4 Z1831 4),(R u4 Z1831 4)⟩,⟨(R u117 Z2747 117),Z7421,(R u117 Z2747 117),(R u117 Z2747 117)⟩,Z3787⟩⟩,⟨⟨⟨(R u4 Z152 4),(R (R Z4461 u32 32) u96 96),(R u4 Z152 4),(R u4 Z152 4)⟩,⟨Z1134,Z5805,Z1134,Z1134⟩,⟨(R u106 Z2164 106),Z6719,(R u106 Z2164 106),(R u106 Z2164 106)⟩,⟨(R u57 Z3011 57),Z7637,(R u57 Z3011 57),(R u57 Z3011 57)⟩⟩,⟨⟨(R u4 Z353 4),(R Z5041 u15 15),(R u4 Z353 4),(R u4 Z353 4)⟩,⟨Z1373,Z6022,Z1373,Z1373⟩,⟨(R u46 (R (R Z2370 u14 14) u42 42) 46),(R Z6916 u64 64),(R u46 (R (R Z2370 u14 14) u42 42) 46),(R u46 (R (R Z2370 u14 14) u42 42) 46)⟩,⟨Z3355,(R Z7840 u111 111),Z3355,Z3355⟩⟩,⟨⟨Z743,(R (R (R Z5345 u32 32) u90 90) u96 96),Z743,Z743⟩,⟨Z1594,Z6286,Z1594,Z1594⟩,⟨Z2660,Z7249,Z2660,Z2660⟩,Z3591⟩,⟨⟨(R u4 Z978 4),(R (R Z5591 u32 32) u96 96),(R u4 Z978 4),(R u4 Z978 4)⟩,⟨Z1871,Z6473,Z1871,Z1871⟩,⟨(R u117 Z2784 117),Z7447,(R u117 Z2784 117),(R u117 Z2784 117)⟩,Z3828⟩⟩,⟨⟨⟨(R u1 Z180 1),Z4704,(R u1 Z180 1),(R u1 Z180 1)⟩,⟨Z1172,(R Z5843 u120 120),Z1172,Z1172⟩,⟨Z2208,(R Z6778 u64 64),Z2208,Z2208⟩,⟨(R u57 (R u53 Z3110 53) 57),(R Z7672 u64 64),(R u57 (R u53 Z3110 53) 57),(R u57 (R u53 Z3110 53) 57)⟩⟩,⟨⟨Z517,Z5095,Z517,Z517⟩,⟨Z1394,Z6061,Z1394,Z1394⟩,⟨Z2459,(R Z6979 u111 111),Z2459,Z2459⟩,Z3424⟩,⟨⟨(R u78 Z788 78),(R (R Z5404 u90 90) u120 120),(R u78 Z788 78),(R u78 Z788 78)⟩,⟨Z1712,Z6326,Z1712,Z1712⟩,⟨Z2683,Z7299,Z2683,Z2683⟩,Z3649⟩,⟨⟨(R u68 Z1015 68),(R (R Z5626 u32 32) u96 96),(R u68 Z1015 68),(R u68 Z1015 68)⟩,⟨(R u46 Z1941 46),(R Z6530 u64 64),(R u46 Z1941 46),(R u46 Z1941 46)⟩,⟨(R u117 (R u103 Z2846 103) 117),(R Z7486 u111 111),(R u117 (R u103 Z2846 103) 117),(R u117 (R u103 Z2846 103) 117)⟩,Z3868⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),(R (R Z4204 u32 32) u96 96),(R u1 Z14 1),(R u1 Z14 1)⟩,⟨Z1088,(R (R Z5646 u32 32) u96 96),Z1088,Z1088⟩,⟨(R (R u103 Z2025 103) u111 111),Z6601,(R (R u103 Z2025 103) u111 111),(R (R u103 Z2025 103) u111 111)⟩,⟨(R u121 Z2933 121),Z7540,(R u121 Z2933 121),(R u121 Z2933 121)⟩⟩,⟨⟨Z264,(R Z4972 u15 15),Z264,Z264⟩,⟨(R (R Z1234 u96 96) u120 120),Z5961,(R (R Z1234 u96 96) u120 120),(R (R Z1234 u96 96) u120 120)⟩,⟨Z2259,Z6823,Z2259,Z2259⟩,⟨(R Z3234 u64 64),Z7721,(R Z3234 u64 64),(R Z3234 u64 64)⟩⟩,⟨⟨(R u78 Z627 78),Z5170,(R u78 Z627 78),(R u78 Z627 78)⟩,⟨Z1476,Z6194,Z1476,Z1476⟩,⟨(R u121 (R u117 Z2538 117) 121),Z7194,(R u121 (R u117 Z2538 117) 121),(R u121 (R u117 Z2538 117) 121)⟩,Z3501⟩,⟨⟨(R (R Z911 u66 66) u90 90),Z5446,(R (R Z911 u66 66) u90 90),(R (R Z911 u66 66) u90 90)⟩,⟨(R Z1790 u39 39),Z6378,(R Z1790 u39 39),(R Z1790 u39 39)⟩,⟨(R u53 Z2732 53),(R Z7385 u111 111),(R u53 Z2732 53),(R u53 Z2732 53)⟩,Z3746⟩⟩,⟨⟨⟨(R u4 (R u1 Z90 1) 4),(R (R Z4436 u32 32) u96 96),(R u4 (R u1 Z90 1) 4),(R u4 (R u1 Z90 1) 4)⟩,⟨Z1118,(R Z5698 u120 120),Z1118,Z1118⟩,⟨(R u103 Z2061 103),Z6666,(R u103 Z2061 103),(R u103 Z2061 103)⟩,⟨(R u57 Z2951 57),(R Z7596 u64 64),(R u57 Z2951 57),(R u57 Z2951 57)⟩⟩,⟨⟨(R u103 Z327 103),(R Z5021 u15 15),(R u103 Z327 103),(R u103 Z327 103)⟩,⟨(R Z1313 u10 10),Z5993,(R Z1313 u10 10),(R Z1313 u10 10)⟩,⟨Z2308,Z6872,Z2308,Z2308⟩,⟨(R (R (R Z3316 u96 96) u120 120) u124 124),(R Z7796 u64 64),(R (R (R Z3316 u96 96) u120 120) u124 124),(R (R (R Z3316 u96 96) u120 120) u124 124)⟩⟩,⟨⟨(R u78 (R u74 Z689 74) 78),(R (R Z5245 u32 32) u96 96),(R u78 (R u74 Z689 74) 78),(R u78 (R u74 Z689 74) 78)⟩,⟨(R u78 Z1546 78),Z6241,(R u78 Z1546 78),(R u78 Z1546 78)⟩,⟨Z2609,Z7228,Z2609,Z2609⟩,Z3550⟩,⟨⟨Z954,(R (R Z5516 u32 32) u96 96),Z954,Z954⟩,⟨(R u4 Z1837 4),Z6429,(R u4 Z1837 4),(R u4 Z1837 4)⟩,⟨(R u117 Z2751 117),Z7428,(R u117 Z2751 117),(R u117 Z2751 117)⟩,Z3794⟩⟩,⟨⟨⟨(R u4 Z156 4),(R (R Z4467 u32 32) u96 96),(R u4 Z156 4),(R u4 Z156 4)⟩,⟨Z1150,(R Z5814 u124 124),Z1150,Z1150⟩,⟨(R u106 (R u74 Z2177 74) 106),Z6750,(R u106 (R u74 Z2177 74) 106),(R u106 (R u74 Z2177 74) 106)⟩,⟨(R u57 Z3015 57),(R Z7642 u64 64),(R u57 Z3015 57),(R u57 Z3015 57)⟩⟩,⟨⟨(R u68 Z367 68),(R (R Z5055 u15 15) u124 124),(R u68 Z367 68),(R u68 Z367 68)⟩,⟨Z1378,Z6037,Z1378,Z1378⟩,⟨Z2404,Z6935,Z2404,Z2404⟩,⟨Z3373,(R (R Z7852 u64 64) u111 111),Z3373,Z3373⟩⟩,⟨⟨(R Z754 u111 111),(R (R (R (R Z5349 u32 32) u90 90) u96 96) u124 124),(R Z754 u111 111),(R Z754 u111 111)⟩,⟨Z1598,Z6297,Z1598,Z1598⟩,⟨Z2665,(R Z7254 u111 111),Z2665,Z2665⟩,Z3611⟩,⟨⟨(R u4 Z986 4),(R (R (R Z5595 u32 32) u96 96) u124 124),(R u4 Z986 4),(R u4 Z986 4)⟩,⟨(R u117 Z1905 117),(R Z6490 u64 64),(R u117 Z1905 117),(R u117 Z1905 117)⟩,⟨(R u117 Z2788 117),Z7462,(R u117 Z2788 117),(R u117 Z2788 117)⟩,Z3835⟩⟩,⟨⟨⟨(R u65 Z207 65),(R Z4914 u15 15),(R u65 Z207 65),(R u65 Z207 65)⟩,⟨Z1179,(R Z5860 u124 124),Z1179,Z1179⟩,⟨Z2223,Z6782,Z2223,Z2223⟩,⟨(R u121 (R u117 Z3136 117) 121),(R Z7677 u64 64),(R u121 (R u117 Z3136 117) 121),(R u121 (R u117 Z3136 117) 121)⟩⟩,⟨⟨(R (R Z540 u73 73) u76 76),(R (R Z5115 u32 32) u96 96),(R (R Z540 u73 73) u76 76),(R (R Z540 u73 73) u76 76)⟩,⟨Z1409,Z6078,Z1409,Z1409⟩,⟨(R u46 Z2467 46),(R Z7000 u64 64),(R u46 Z2467 46),(R u46 Z2467 46)⟩,Z3441⟩,⟨⟨(R u1 Z814 1),(R (R Z5409 u90 90) u124 124),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R Z1736 u42 42),(R Z6338 u111 111),(R Z1736 u42 42),(R Z1736 u42 42)⟩,⟨Z2695,Z7314,Z2695,Z2695⟩,Z3692⟩,⟨⟨(R u53 Z1027 53),(R (R Z5630 u32 32) u96 96),(R u53 Z1027 53),(R u53 Z1027 53)⟩,⟨Z1962,Z6541,Z1962,Z1962⟩,⟨(R Z2880 u64 64),(R Z7500 u64 64),(R Z2880 u64 64),(R Z2880 u64 64)⟩,Z3876⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R (R Z4320 u32 32) u96 96),(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z1099,(R (R (R Z5650 u32 32) u96 96) u124 124),Z1099,Z1099⟩,⟨(R (R u103 Z2029 103) u111 111),Z6610,(R (R u103 Z2029 103) u111 111),(R (R u103 Z2029 103) u111 111)⟩,⟨(R u121 Z2937 121),Z7555,(R u121 Z2937 121),(R u121 Z2937 121)⟩⟩,⟨⟨Z281,(R (R (R Z4984 u15 15) u32 32) u96 96),Z281,Z281⟩,⟨(R u57 Z1244 57),Z5969,(R u57 Z1244 57),(R u57 Z1244 57)⟩,⟨(R Z2265 u42 42),(R Z6828 u64 64),(R Z2265 u42 42),(R Z2265 u42 42)⟩,⟨Z3246,Z7735,Z3246,Z3246⟩⟩,⟨⟨(R u78 Z634 78),(R (R Z5209 u32 32) u96 96),(R u78 Z634 78),(R u78 Z634 78)⟩,⟨Z1496,Z6205,Z1496,Z1496⟩,⟨Z2560,Z7200,Z2560,Z2560⟩,Z3527⟩,⟨⟨(R (R Z916 u66 66) u90 90),Z5481,(R (R Z916 u66 66) u90 90),(R (R Z916 u66 66) u90 90)⟩,⟨Z1805,Z6393,Z1805,Z1805⟩,⟨(R u117 Z2738 117),Z7399,(R u117 Z2738 117),(R u117 Z2738 117)⟩,Z3756⟩⟩,⟨⟨⟨(R u68 (R u65 Z116 65) 68),(R (R Z4441 u32 32) u96 96),(R u68 (R u65 Z116 65) 68),(R u68 (R u65 Z116 65) 68)⟩,⟨Z1122,(R Z5793 u124 124),Z1122,Z1122⟩,⟨(R u57 Z2095 57),Z6681,(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨(R u121 (R u106 Z2978 106) 121),(R Z7620 u111 111),(R u121 (R u106 Z2978 106) 121),(R u121 (R u106 Z2978 106) 121)⟩⟩,⟨⟨(R u4 Z339 4),(R Z5030 u15 15),(R u4 Z339 4),(R u4 Z339 4)⟩,⟨Z1349,Z6001,Z1349,Z1349⟩,⟨(R (R Z2344 u110 110) u111 111),(R Z6883 u64 64),(R (R Z2344 u110 110) u111 111),(R (R Z2344 u110 110) u111 111)⟩,⟨Z3323,(R Z7807 u64 64),Z3323,Z3323⟩⟩,⟨⟨(R (R u78 Z702 78) u110 110),Z5297,(R (R u78 Z702 78) u110 110),(R (R u78 Z702 78) u110 110)⟩,⟨Z1566,Z6253,Z1566,Z1566⟩,⟨Z2623,(R Z7237 u64 64),Z2623,Z2623⟩,Z3568⟩,⟨⟨Z964,(R (R Z5520 u32 32) u96 96),Z964,Z964⟩,⟨(R u68 Z1853 68),(R Z6446 u64 64),(R u68 Z1853 68),(R u68 Z1853 68)⟩,⟨(R u53 Z2755 53),(R Z7433 u64 64),(R u53 Z2755 53),(R u53 Z2755 53)⟩,Z3800⟩⟩,⟨⟨⟨(R u68 Z162 68),Z4496,(R u68 Z162 68),(R u68 Z162 68)⟩,⟨Z1155,Z5822,Z1155,Z1155⟩,⟨Z2189,Z6754,Z2189,Z2189⟩,⟨(R u121 Z3039 121),(R Z7651 u64 64),(R u121 Z3039 121),(R u121 Z3039 121)⟩⟩,⟨⟨(R u68 Z378 68),(R Z5073 u90 90),(R u68 Z378 68),(R u68 Z378 68)⟩,⟨Z1386,Z6045,Z1386,Z1386⟩,⟨(R Z2424 u15 15),(R Z6945 u64 64),(R Z2424 u15 15),(R Z2424 u15 15)⟩,Z3380⟩,⟨⟨Z758,(R Z5356 u90 90),Z758,Z758⟩,⟨(R Z1602 u96 96),Z6305,(R Z1602 u96 96),(R Z1602 u96 96)⟩,⟨Z2671,Z7270,Z2671,Z2671⟩,Z3633⟩,⟨⟨(R u68 Z999 68),(R (R Z5618 u32 32) u96 96),(R u68 Z999 68),(R u68 Z999 68)⟩,⟨(R u117 (R u103 Z1913 103) 117),Z6502,(R u117 (R u103 Z1913 103) 117),(R u117 (R u103 Z1913 103) 117)⟩,⟨(R u53 Z2808 53),Z7468,(R u53 Z2808 53),(R u53 Z2808 53)⟩,Z3854⟩⟩,⟨⟨⟨(R u65 Z214 65),(R (R Z4944 u15 15) u90 90),(R u65 Z214 65),(R u65 Z214 65)⟩,⟨Z1186,Z5878,Z1186,Z1186⟩,⟨Z2235,(R Z6790 u111 111),Z2235,Z2235⟩,⟨Z3158,(R (R Z7686 u64 64) u111 111),Z3158,Z3158⟩⟩,⟨⟨(R u4 Z554 4),(R (R Z5121 u32 32) u96 96),(R u4 Z554 4),(R u4 Z554 4)⟩,⟨(R (R (R Z1441 u76 76) u90 90) u96 96),Z6093,(R (R (R Z1441 u76 76) u90 90) u96 96),(R (R (R Z1441 u76 76) u90 90) u96 96)⟩,⟨Z2498,(R Z7034 u111 111),Z2498,Z2498⟩,Z3469⟩,⟨⟨(R u65 Z849 65),Z5424,(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1744,(R Z6346 u64 64),Z1744,Z1744⟩,⟨(R Z2715 u120 120),Z7335,(R Z2715 u120 120),(R Z2715 u120 120)⟩,Z3719⟩,⟨⟨(R u117 Z1053 117),(R (R (R Z5634 u32 32) u96 96) u120 120),(R u117 Z1053 117),(R u117 Z1053 117)⟩,⟨(R Z1972 u110 110),(R Z6557 u111 111),(R Z1972 u110 110),(R Z1972 u110 110)⟩,⟨(R Z2885 u64 64),(R Z7509 u111 111),(R Z2885 u64 64),(R Z2885 u64 64)⟩,Z3881⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),(R Z4356 u120 120),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z1105,Z5680,Z1105,Z1105⟩,⟨Z2046,Z6622,Z2046,Z2046⟩,⟨(R u121 Z2941 121),Z7576,(R u121 Z2941 121),(R u121 Z2941 121)⟩⟩,⟨⟨(R (R Z307 u15 15) u39 39),(R (R (R (R Z4988 u15 15) u32 32) u96 96) u124 124),(R (R Z307 u15 15) u39 39),(R (R Z307 u15 15) u39 39)⟩,⟨(R u121 Z1279 121),Z5977,(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨(R u106 Z2270 106),Z6837,(R u106 Z2270 106),(R u106 Z2270 106)⟩,⟨(R Z3261 u111 111),(R Z7747 u64 64),(R Z3261 u111 111),(R Z3261 u111 111)⟩⟩,⟨⟨Z641,(R (R Z5235 u32 32) u96 96),Z641,Z641⟩,⟨Z1500,Z6214,Z1500,Z1500⟩,⟨Z2585,Z7209,Z2585,Z2585⟩,Z3536⟩,⟨⟨Z940,Z5494,Z940,Z940⟩,⟨(R u4 Z1822 4),Z6402,(R u4 Z1822 4),(R u4 Z1822 4)⟩,⟨(R u117 Z2742 117),Z7409,(R u117 Z2742 117),(R u117 Z2742 117)⟩,Z3778⟩⟩,⟨⟨⟨(R u4 Z148 4),(R (R Z4448 u32 32) u96 96),(R u4 Z148 4),(R u4 Z148 4)⟩,⟨Z1126,Z5800,Z1126,Z1126⟩,⟨(R u121 (R u106 Z2117 106) 121),(R (R Z6706 u64 64) u111 111),(R u121 (R u106 Z2117 106) 121),(R u121 (R u106 Z2117 106) 121)⟩,⟨(R u57 Z3001 57),(R Z7632 u64 64),(R u57 Z3001 57),(R u57 Z3001 57)⟩⟩,⟨⟨(R u4 Z346 4),(R Z5035 u15 15),(R u4 Z346 4),(R u4 Z346 4)⟩,⟨Z1367,Z6010,Z1367,Z1367⟩,⟨(R u46 Z2350 46),Z6906,(R u46 Z2350 46),(R u46 Z2350 46)⟩,⟨Z3341,Z7821,Z3341,Z3341⟩⟩,⟨⟨Z736,(R Z5332 u90 90),Z736,Z736⟩,⟨Z1590,Z6266,Z1590,Z1590⟩,⟨Z2647,Z7242,Z2647,Z2647⟩,Z3581⟩,⟨⟨Z969,Z5564,Z969,Z969⟩,⟨(R u68 Z1860 68),Z6457,(R u68 Z1860 68),(R u68 Z1860 68)⟩,⟨(R u53 Z2760 53),Z7438,(R u53 Z2760 53),(R u53 Z2760 53)⟩,Z3806⟩⟩,⟨⟨⟨(R u68 Z173 68),Z4644,(R u68 Z173 68),(R u68 Z173 68)⟩,⟨Z1161,Z5837,Z1161,Z1161⟩,⟨Z2198,Z6764,Z2198,Z2198⟩,⟨(R Z3073 u64 64),Z7661,(R Z3073 u64 64),(R Z3073 u64 64)⟩⟩,⟨⟨(R u1 Z404 1),Z5088,(R u1 Z404 1),(R u1 Z404 1)⟩,⟨Z1390,Z6053,Z1390,Z1390⟩,⟨Z2454,(R Z6970 u64 64),Z2454,Z2454⟩,Z3386⟩,⟨⟨(R (R (R Z782 u14 14) u15 15) u32 32),(R (R Z5393 u90 90) u120 120),(R (R (R Z782 u14 14) u15 15) u32 32),(R (R (R Z782 u14 14) u15 15) u32 32)⟩,⟨(R u1 Z1668 1),Z6317,(R u1 Z1668 1),(R u1 Z1668 1)⟩,⟨Z2677,(R Z7292 u64 64),Z2677,Z2677⟩,Z3642⟩,⟨⟨(R u68 Z1008 68),(R (R (R Z5622 u32 32) u96 96) u124 124),(R u68 Z1008 68),(R u68 Z1008 68)⟩,⟨Z1928,Z6514,Z1928,Z1928⟩,⟨(R u53 Z2821 53),Z7477,(R u53 Z2821 53),(R u53 Z2821 53)⟩,Z3861⟩⟩,⟨⟨⟨Z228,(R Z4954 u15 15),Z228,Z228⟩,⟨(R Z1203 u32 32),Z5906,(R Z1203 u32 32),(R Z1203 u32 32)⟩,⟨Z2239,Z6795,Z2239,Z2239⟩,⟨(R Z3205 u110 110),(R Z7696 u64 64),(R Z3205 u110 110),(R Z3205 u110 110)⟩⟩,⟨⟨(R u4 Z566 4),(R (R Z5125 u32 32) u96 96),(R u4 Z566 4),(R u4 Z566 4)⟩,⟨(R (R (R (R Z1446 u76 76) u90 90) u96 96) u124 124),Z6173,(R (R (R (R Z1446 u76 76) u90 90) u96 96) u124 124),(R (R (R (R Z1446 u76 76) u90 90) u96 96) u124 124)⟩,⟨(R (R Z2502 u110 110) u111 111),Z7177,(R (R Z2502 u110 110) u111 111),(R (R Z2502 u110 110) u111 111)⟩,Z3475⟩,⟨⟨Z864,(R (R Z5435 u32 32) u96 96),Z864,Z864⟩,⟨(R u106 Z1752 106),Z6354,(R u106 Z1752 106),(R u106 Z1752 106)⟩,⟨(R u53 Z2721 53),Z7347,(R u53 Z2721 53),(R u53 Z2721 53)⟩,Z3729⟩,⟨⟨(R u117 Z1062 117),(R (R Z5638 u32 32) u96 96),(R u117 Z1062 117),(R u117 Z1062 117)⟩,⟨(R u103 Z2004 103),(R Z6568 u64 64),(R u103 Z2004 103),(R u103 Z2004 103)⟩,⟨(R u57 Z2920 57),Z7516,(R u57 Z2920 57),(R u57 Z2920 57)⟩,Z3886⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p30322 ok30322)
