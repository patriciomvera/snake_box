import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H2_R1_H1_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1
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
private def s28195 : Store4 := (node (node (node (node (node (node (lf 90119) (lf 116557292929068) (lf 90119) (lf 90119)) (node (lf 127005338427555) (lf 8412697199984778100822) (lf 127005338427555) (lf 127005338427555)) (node (lf 15638143177) (lf 6789194530728616263694) (lf 15638143177) (lf 15638143177)) (node (lf 2056395) (lf 122056528871456) (lf 2056395) (lf 2056395))) (node (node (lf 1138699) (lf 15033171975) (lf 1138699) (lf 1138699)) (node (lf 96218744414351) (lf 1022435873004388378) (lf 96218744414351) (lf 96218744414351)) (node (lf 5839167571) (lf 6494001592850987663380) (lf 5839167571) (lf 5839167571)) (node (lf 17181769944) (lf 127555160834096) (lf 17181769944) (lf 17181769944))) (node (node (lf 7748434236364146507923) (lf 1135032459483644004) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 101717107957911) (lf 1044959921408114758) (lf 101717107957911) (lf 101717107957911)) (node (lf 14564368585) (lf 1153011674626949142) (lf 14564368585) (lf 14564368585)) (node (lf 3293461) (lf 122059750096976) (lf 3293461) (lf 3293461))) (node (node (lf 10805747853) (lf 126456320278586) (lf 10805747853) (lf 10805747853)) (node (lf 140200551833775) (lf 1153018271025725452) (lf 140200551833775) (lf 140200551833775)) (node (lf 843875) (lf 1153022670011826202) (lf 843875) (lf 843875)) (lf 3211609))) (node (node (node (lf 1204363) (lf 1026916381478387758) (lf 1204363) (lf 1204363)) (node (lf 3825606697) (lf 1022408384273760268) (lf 3825606697) (lf 3825606697)) (node (lf 44535388872717) (lf 107761669537806) (lf 44535388872717) (lf 44535388872717)) (node (lf 15906676941) (lf 7969930278730879074340) (lf 15906676941) (lf 15906676941))) (node (node (lf 9887797121270128132100) (lf 17046683653) (lf 9887797121270128132100) (lf 9887797121270128132100)) (node (lf 91882494582086001678942224) (lf 1044959918857977888) (lf 91882494582086001678942224) (lf 91882494582086001678942224)) (node (lf 12544308436063486623812) (lf 8191201126827155750932) (lf 12544308436063486623812) (lf 12544308436063486623812)) (node (lf 1711436586065690684) (lf 7231979464182001549372) (lf 1711436586065690684) (lf 1711436586065690684))) (node (node (lf 5838921751) (lf 16912449580) (lf 5838921751) (lf 5838921751)) (node (lf 171527639466008) (lf 2097403) (lf 171527639466008) (lf 171527639466008)) (node (lf 1126020317460381850) (lf 7969849206241004863510) (lf 1126020317460381850) (lf 1126020317460381850)) (lf 3375405)) (node (node (lf 4228128783) (lf 138552156323916) (lf 4228128783) (lf 4228128783)) (node (lf 55531042054213) (lf 127552744914956) (lf 55531042054213) (lf 55531042054213)) (node (lf 1062977070778040484) (lf 1153049058291286042) (lf 1062977070778040484) (lf 1062977070778040484)) (lf 3375461))) (node (node (node (lf 122887) (lf 1026920779524898870) (lf 122887) (lf 122887)) (node (lf 3959791659) (lf 1022425976594284558) (lf 3959791659) (lf 3959791659)) (node (lf 1062962225558880396) (lf 5682272796012252938260) (lf 1062962225558880396) (lf 1062962225558880396)) (node (lf 62129454063665) (lf 104464745218086) (lf 62129454063665) (lf 62129454063665))) (node (node (lf 2214731791) (lf 1026937272199315540) (lf 2214731791) (lf 2214731791)) (node (lf 1466531) (lf 1044959919260631078) (lf 1466531) (lf 1466531)) (node (lf 103367511432038939215151174) (lf 8560226080294565445652) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 140203773386943) (lf 7969930293024530235454) (lf 140203773386943) (lf 140203773386943))) (node (node (lf 3825475609) (lf 117659421818926) (lf 3825475609) (lf 3825475609)) (node (lf 105016045559979) (lf 7305577262904345001996) (lf 105016045559979) (lf 105016045559979)) (node (lf 15101321431) (lf 1153035863883120662) (lf 15101321431) (lf 15101321431)) (lf 3391803)) (node (node (lf 6509830161) (lf 139652339056726) (lf 6509830161) (lf 6509830161)) (node (lf 56630687899719) (lf 6789077437138304417806) (lf 56630687899719) (lf 56630687899719)) (node (lf 57731273498697) (lf 8560081971703559094304) (lf 57731273498697) (lf 57731273498697)) (lf 3408241))) (node (node (node (lf 79791760605869320014184452) (lf 13690830853) (lf 79791760605869320014184452) (lf 79791760605869320014184452)) (node (lf 90673421238059478307651596) (lf 1022405086409916438) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 1071978771065159822) (lf 8191048004439824875540) (lf 1071978771065159822) (lf 1071978771065159822)) (node (lf 1859795) (lf 7969849220534656024624) (lf 1859795) (lf 1859795))) (node (node (lf 11879587985) (lf 1008926172224684122) (lf 11879587985) (lf 11879587985)) (node (lf 103366442500260) (lf 1044959920468590648) (lf 103366442500260) (lf 103366442500260)) (node (lf 999917328870719638) (lf 84672461881366) (lf 999917328870719638) (lf 999917328870719638)) (node (lf 3211529) (lf 17181474884) (lf 3211529) (lf 3211529))) (node (node (lf 3959644171) (lf 116560447045686) (lf 3959644171) (lf 3959644171)) (node (lf 16980091067) (lf 87970325725196) (lf 16980091067) (lf 16980091067)) (node (lf 123710025179345) (lf 8560009910810986151962) (lf 123710025179345) (lf 123710025179345)) (lf 3244363)) (node (node (lf 10773348923200854310916) (lf 15435956326) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 7047028807) (lf 1153006176531857422) (lf 7047028807) (lf 7047028807)) (node (lf 909355) (lf 7674728328156437577760) (lf 909355) (lf 909355)) (lf 3506557)))) (node (node (node (node (lf 286731) (lf 125353386082348) (lf 286731) (lf 286731)) (node (lf 8486285992611741450374) (lf 8412724221582542372950) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 6107521035) (lf 7969786151448175050766) (lf 6107521035) (lf 6107521035)) (node (lf 1941613) (lf 1153043561135718432) (lf 1941613) (lf 1941613))) (node (node (lf 10403029131) (lf 15301640199) (lf 10403029131) (lf 10403029131)) (node (lf 131404458745999) (lf 1022407286104293408) (lf 131404458745999) (lf 131404458745999)) (node (lf 14698586323) (lf 7305703368091958116372) (lf 14698586323) (lf 14698586323)) (node (lf 1024123) (lf 7674701319752812838968) (lf 1024123) (lf 1024123))) (node (node (lf 1243039678052057092) (lf 12214255660) (lf 1243039678052057092) (lf 1243039678052057092)) (node (lf 105015642841255) (lf 1022439175163199568) (lf 105015642841255) (lf 105015642841255)) (node (lf 8265118743802991411352) (lf 7010555464011580047382) (lf 8265118743802991411352) (lf 8265118743802991411352)) (node (lf 3490079) (lf 1153043564356943952) (lf 3490079) (lf 3490079))) (node (node (lf 87971266199692) (lf 8412679170193105797178) (lf 87971266199692) (lf 87971266199692)) (node (lf 139650796044462) (lf 104463000387596) (lf 139650796044462) (lf 139650796044462)) (node (lf 1859747) (lf 1153025968546758682) (lf 1859747) (lf 1859747)) (lf 3359067))) (node (node (node (lf 1597587) (lf 95665028186117) (lf 1597587) (lf 1597587)) (node (lf 11879653543) (lf 1022431474018287628) (lf 11879653543) (lf 11879653543)) (node (lf 12249124496039062568972) (lf 114358739402766) (lf 12249124496039062568972) (lf 12249124496039062568972)) (node (lf 7584211047) (lf 122056797306916) (lf 7584211047) (lf 7584211047))) (node (node (lf 13758505101) (lf 954875280114745420) (lf 13758505101) (lf 13758505101)) (node (lf 11879694504) (lf 1022418281489170468) (lf 11879694504) (lf 11879694504)) (node (lf 119311307530389) (lf 1153025968144105492) (lf 119311307530389) (lf 119311307530389)) (node (lf 1153060609606910140) (lf 7969930291925018607676) (lf 1153060609606910140) (lf 1153060609606910140))) (node (node (lf 963853893275631750) (lf 1135024762163740716) (lf 963853893275631750) (lf 963853893275631750)) (node (lf 12416639145) (lf 5903597691702104670220) (lf 12416639145) (lf 12416639145)) (node (lf 69825498701915) (lf 1153025968278323222) (lf 69825498701915) (lf 69825498701915)) (lf 3211569)) (node (node (lf 4228079639) (lf 123159530176596) (lf 4228079639) (lf 4228079639)) (node (lf 97926681115941660810297348) (lf 5682263785514463297550) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 57731273252903) (lf 7674584212968361459744) (lf 57731273252903) (lf 57731273252903)) (lf 3506533))) (node (node (node (lf 1171591) (lf 12483338298) (lf 1171591) (lf 1171591)) (node (lf 12550791339) (lf 1022439170734014478) (lf 12550791339) (lf 12550791339)) (node (lf 14027415695) (lf 7010438369321756573716) (lf 14027415695) (lf 14027415695)) (node (lf 974965) (lf 8191291208715307974694) (lf 974965) (lf 974965))) (node (node (lf 3288473613) (lf 116557293158484) (lf 3288473613) (lf 3288473613)) (node (lf 12282388627) (lf 1022431476434206768) (lf 12282388627) (lf 12282388627)) (node (lf 119311441748167) (lf 8560262109091584475156) (lf 119311441748167) (lf 119311441748167)) (node (lf 1148555359906676926) (lf 118760007204926) (lf 1148555359906676926) (lf 1148555359906676926))) (node (node (lf 10805780631) (lf 11677859886) (lf 10805780631) (lf 10805780631)) (node (lf 105015911276699) (lf 5903633720499123699724) (lf 105015911276699) (lf 105015911276699)) (node (lf 140202699612375) (lf 122055857782806) (lf 140202699612375) (lf 140202699612375)) (lf 3522875)) (node (node (lf 123156108083344) (lf 14630649946) (lf 123156108083344) (lf 123156108083344)) (node (lf 98531217821732469624815622) (lf 7674521152677973508110) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 13282128667113555558440) (lf 7969822190140798730272) (lf 13282128667113555558440) (lf 13282128667113555558440)) (lf 3539313))) (node (node (node (lf 1646727) (lf 14227767301) (lf 1646727) (lf 1646727)) (node (lf 26941189316623) (lf 1022431474689376278) (lf 26941189316623) (lf 26941189316623)) (node (lf 62127843418185) (lf 6789122476433113088020) (lf 62127843418185) (lf 62127843418185)) (node (lf 8389566565) (lf 107763951239216) (lf 8389566565) (lf 8389566565))) (node (node (lf 1204243) (lf 1035947770123173978) (lf 1204243) (lf 1204243)) (node (lf 103366442385556) (lf 15235268670) (lf 103366442385556) (lf 103366442385556)) (node (lf 53332287348761) (lf 6493974572352735019030) (lf 53332287348761) (lf 53332287348761)) (node (lf 3326217) (lf 8191291226307494019142) (lf 3326217) (lf 3326217))) (node (node (lf 12550627467) (lf 125356540198966) (lf 12550627467) (lf 12550627467)) (node (lf 4228341815) (lf 7010501415318493364236) (lf 4228341815) (lf 4228341815)) (node (lf 123710025113761) (lf 1153011674895384602) (lf 123710025113761) (lf 123710025113761)) (lf 3178833)) (node (node (lf 15369314469) (lf 17046683760) (lf 15369314469) (lf 15369314469)) (node (lf 5973352521) (lf 7010483402019495477262) (lf 5973352521) (lf 5973352521)) (node (lf 109412288176133264657432618) (lf 7969885240535582031904) (lf 109412288176133264657432618) (lf 109412288176133264657432618)) (lf 3408255)))) (node (node (node (node (lf 77978150488493595035746308) (lf 11678031918) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 1384489) (lf 1144031961552912470) (lf 1384489) (lf 1384489)) (node (lf 14698520779) (lf 1153018271159943182) (lf 14698520779) (lf 14698520779)) (node (lf 7584194605) (lf 1153018272636338212) (lf 7584194605) (lf 7584194605))) (node (node (lf 11476787339) (lf 15436144742) (lf 11476787339) (lf 11476787339)) (node (lf 8781505959783715651726) (lf 1022420480244023328) (lf 8781505959783715651726) (lf 8781505959783715651726)) (node (lf 14430134467) (lf 8191147083631627206676) (lf 14430134467) (lf 14430134467)) (node (lf 2072827) (lf 8191291218610912624696) (lf 2072827) (lf 2072827))) (node (node (lf 1253525) (lf 13690830892) (lf 1253525) (lf 1253525)) (node (lf 855785096552530070) (lf 15235481688) (lf 855785096552530070) (lf 855785096552530070)) (node (lf 12765696389844702937114) (lf 1153018271696814102) (lf 12765696389844702937114) (lf 12765696389844702937114)) (node (lf 3260709) (lf 17181687902) (lf 3260709) (lf 3260709))) (node (node (lf 103364831641740) (lf 1144016568390123578) (lf 103364831641740) (lf 103364831641740)) (node (lf 5033746499) (lf 1153030365653811212) (lf 5033746499) (lf 5033746499)) (node (lf 107598678076773038304280612) (lf 8191291202118238208026) (lf 107598678076773038304280612) (lf 107598678076773038304280612)) (lf 3490139))) (node (node (node (lf 172037) (lf 837769595174993974) (lf 172037) (lf 172037)) (node (lf 12416524453) (lf 1044959917515800588) (lf 12416524453) (lf 12416524453)) (node (lf 130306155323589) (lf 8191327224318187470862) (lf 130306155323589) (lf 130306155323589)) (node (lf 7449927727) (lf 6789194543922755797030) (lf 7449927727) (lf 7449927727))) (node (node (lf 3154239499) (lf 1008918475643289676) (lf 3154239499) (lf 3154239499)) (node (lf 11879645328) (lf 140752723410980) (lf 11879645328) (lf 11879645328)) (node (lf 972894631594852500) (lf 7969885233938512265236) (lf 972894631594852500) (lf 972894631594852500)) (node (lf 14093884496544902529118) (lf 8191327249606954909756) (lf 14093884496544902529118) (lf 14093884496544902529118))) (node (node (lf 1253401) (lf 1135030259721961516) (lf 1253401) (lf 1253401)) (node (lf 1531963) (lf 8190993956846249820172) (lf 1531963) (lf 1531963)) (node (lf 8523620447) (lf 1153029266813255702) (lf 8523620447) (lf 8523620447)) (lf 3424567)) (node (node (lf 4228046863) (lf 138552693194836) (lf 4228046863) (lf 4228046863)) (node (lf 117111747322053) (lf 7674512145478718750734) (lf 117111747322053) (lf 117111747322053)) (node (lf 128108608413863) (lf 7674593220167616217120) (lf 128108608413863) (lf 128108608413863)) (lf 3457383))) (node (node (node (lf 139271) (lf 954865384510095418) (lf 139271) (lf 139271)) (node (lf 837765199679471754) (lf 1022407285298987028) (lf 837765199679471754) (lf 837765199679471754)) (node (lf 16040845521) (lf 8191029990041315360788) (lf 16040845521) (lf 16040845521)) (node (lf 974899) (lf 127554489745446) (lf 974899) (lf 974899))) (node (node (lf 5436219409) (lf 1008923973201428566) (lf 5436219409) (lf 5436219409)) (node (lf 12416606357) (lf 140754334122032) (lf 12416606357) (lf 12416606357)) (node (lf 119311441649815) (lf 8560289130689348747284) (lf 119311441649815) (lf 119311441649815)) (node (lf 141304291885280) (lf 17181425726) (lf 141304291885280) (lf 141304291885280))) (node (node (lf 12416393365) (lf 954858786031042606) (lf 12416393365) (lf 12416393365)) (node (lf 9224227824150619963546) (lf 8191029985643268849676) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 1843297) (lf 1153043560464629782) (lf 1843297) (lf 1843297)) (lf 3227973)) (node (node (lf 11476967587) (lf 126458870415456) (lf 11476967587) (lf 11476967587)) (node (lf 15503777987) (lf 8559964868217642598414) (lf 15503777987) (lf 15503777987)) (node (lf 15638241481) (lf 1153022670414479392) (lf 15638241481) (lf 15638241481)) (lf 3449251))) (node (node (node (lf 1646725) (lf 14362001413) (lf 1646725) (lf 1646725)) (node (lf 91277957943850287122169870) (lf 1022439171270885398) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 15101206733) (lf 87970862596116) (lf 15101206733) (lf 15101206733)) (node (lf 8523800663) (lf 1153030368069730352) (lf 8523800663) (lf 8523800663))) (node (node (lf 10403094675) (lf 1026943869403299936) (lf 10403094675) (lf 10403094675)) (node (lf 31339772698647) (lf 1022431477776384068) (lf 31339772698647) (lf 31339772698647)) (node (lf 12691792317210304249880) (lf 7674566193072293806102) (lf 12691792317210304249880) (lf 12691792317210304249880)) (node (lf 3260685) (lf 1153040265150922822) (lf 3260685) (lf 3260685))) (node (node (lf 120409073868939) (lf 139650191573046) (lf 120409073868939) (lf 120409073868939)) (node (lf 8523341883) (lf 7010555458514021908492) (lf 8523341883) (lf 8523341883)) (node (lf 141302345441441) (lf 7010555466210603302938) (lf 141302345441441) (lf 141302345441441)) (lf 3391829)) (node (node (lf 56628003266595) (lf 9371927886321861476428) (lf 56628003266595) (lf 56628003266595)) (node (lf 14027399367) (lf 8191075022739054264334) (lf 14027399367) (lf 14027399367)) (node (lf 1941707) (lf 7969930276531855818784) (lf 1941707) (lf 1941707)) (lf 3539327)))) (node (node (node (node (lf 1138823) (lf 954858787440328750) (lf 1138823) (lf 1138823)) (node (lf 7046766631) (lf 1144039658134306916) (lf 7046766631) (lf 7046766631)) (node (lf 1663115) (lf 7969849201842958352398) (lf 1663115) (lf 1663115)) (node (lf 8389501005) (lf 7674728330355460833316) (lf 8389501005) (lf 8389501005))) (node (node (lf 7453250302387237781643) (lf 16912449541) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 62125695688749) (lf 1022431475360464928) (lf 62125695688749) (lf 62125695688749)) (node (lf 8043744303020015894674) (lf 101165002326036) (lf 8043744303020015894674) (lf 8043744303020015894674)) (node (lf 2072701) (lf 127555697705016) (lf 2072701) (lf 2072701))) (node (node (lf 3691192343) (lf 15033172012) (lf 3691192343) (lf 3691192343)) (node (lf 1515577) (lf 15235530846) (lf 1515577) (lf 1515577)) (node (lf 122610245001371) (lf 7010609507207108591638) (lf 122610245001371) (lf 122610245001371)) (lf 3227943)) (node (node (lf 6375612443) (lf 123158993305676) (lf 6375612443) (lf 6375612443)) (node (lf 14161600707) (lf 1153035863212032012) (lf 14161600707) (lf 14161600707)) (node (lf 130307766132901) (lf 122056126218266) (lf 130307766132901) (lf 130307766132901)) (lf 3408225))) (node (node (node (lf 1220741) (lf 963870384741597238) (lf 1220741) (lf 1220741)) (node (lf 15637881001) (lf 1022405085873045518) (lf 15637881001) (lf 15637881001)) (node (lf 1062963875027697860) (lf 17181032462) (lf 1062963875027697860) (lf 1062963875027697860)) (node (lf 16040911023) (lf 1153018272770555942) (lf 16040911023) (lf 16040911023))) (node (node (lf 11745222795) (lf 1135019265344110668) (lf 11745222795) (lf 11745222795)) (node (lf 3959840803) (lf 1022421580158320678) (lf 3959840803) (lf 3959840803)) (node (lf 52232775721031) (lf 1153030366190682132) (lf 52232775721031) (lf 52232775721031)) (node (lf 115457101795695841518534718) (lf 8560289152679581302844) (lf 115457101795695841518534718) (lf 115457101795695841518534718))) (node (node (lf 5972893719) (lf 102266258800686) (lf 5972893719) (lf 5972893719)) (node (lf 94905178124558541550600218) (lf 6051198665889813790732) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 8523604055) (lf 7969930271034297679894) (lf 8523604055) (lf 8523604055)) (lf 3227961)) (node (node (lf 10551960982613844475918) (lf 125358687682646) (lf 10551960982613844475918) (lf 10551960982613844475918)) (node (lf 8412634141899923931268) (lf 1153002877996924942) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 1044962122311188646) (lf 7674638256163890004000) (lf 1044962122311188646) (lf 1044962122311188646)) (lf 3391851))) (node (node (node (lf 598033) (lf 1035930177937129530) (lf 598033) (lf 598033)) (node (lf 33538393350157) (lf 15234924564) (lf 33538393350157) (lf 33538393350157)) (node (lf 16040845455) (lf 6493947549655459119124) (lf 16040845455) (lf 16040845455)) (node (lf 111830139851395718072385586) (lf 8560118009296671146032) (lf 111830139851395718072385586) (lf 111830139851395718072385586))) (node (node (lf 14026940559) (lf 1035945570965700694) (lf 14026940559) (lf 14026940559)) (node (lf 12685090981) (lf 1022431476971077688) (lf 12685090981) (lf 12685090981)) (node (lf 999917878962176198) (lf 6493947550754970746902) (lf 999917878962176198) (lf 999917878962176198)) (node (lf 3416479) (lf 108864805060676) (lf 3416479) (lf 3416479))) (node (node (lf 14564139161) (lf 1144009971320356910) (lf 14564139161) (lf 14564139161)) (node (lf 68723570860077) (lf 6493974566855176880140) (lf 68723570860077) (lf 68723570860077)) (node (lf 53332287299617) (lf 7674566195271317061658) (lf 53332287299617) (lf 53332287299617)) (lf 3211591)) (node (node (lf 1351717) (lf 126459138850916) (lf 1351717) (lf 1351717)) (node (lf 1646665) (lf 7010456380421731205134) (lf 1646665) (lf 1646665)) (node (lf 893003) (lf 104464342564896) (lf 893003) (lf 893003)) (lf 3391869))) (node (node (node (lf 1384601) (lf 14630821978) (lf 1384601) (lf 1384601)) (node (lf 97318524477583) (lf 1022408385213284378) (lf 97318524477583) (lf 97318524477583)) (node (lf 123709085556937) (lf 7231862348601457147924) (lf 123709085556937) (lf 123709085556937)) (node (lf 17248887001) (lf 1153035865627951152) (lf 17248887001) (lf 17248887001))) (node (node (lf 12013723795) (lf 1135030260460388448) (lf 12013723795) (lf 12013723795)) (node (lf 93696104730989123407855638) (lf 1022431477910601798) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 14564384969) (lf 8560009908611962896406) (lf 14564384969) (lf 14564384969)) (node (lf 3178773) (lf 1153043563685855302) (lf 3178773) (lf 3178773))) (node (node (lf 12684894363) (lf 117660227125306) (lf 12684894363) (lf 12684894363)) (node (lf 8523341871) (lf 7969786150348663422988) (lf 8523341871) (lf 8523341871)) (node (lf 1153045214564909216) (lf 8191147086930162090010) (lf 1153045214564909216) (lf 1153045214564909216)) (lf 3408215)) (node (node (lf 88859811120682653817520134) (lf 963886876006727764) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 14564270277) (lf 7010501416418004992014) (lf 14564270277) (lf 14564270277)) (node (lf 1958091) (lf 1153035864554209312) (lf 1958091) (lf 1958091)) (lf 360453))))) (node (node (node (node (node (lf 155655) (lf 117656670355500) (lf 155655) (lf 155655)) (node (lf 127005875298467) (lf 981902374027870294) (lf 127005875298467) (lf 127005875298467)) (node (lf 1663051) (lf 7010555459613533536270) (lf 1663051) (lf 1663051)) (node (lf 2056363) (lf 127554087092256) (lf 2056363) (lf 2056363))) (node (node (lf 1006739467) (lf 15033491552) (lf 1006739467) (lf 1006739467)) (node (lf 105015105904783) (lf 15234973722) (lf 105015105904783) (lf 105015105904783)) (node (lf 6107603027) (lf 7674593213570546450452) (lf 6107603027) (lf 6107603027)) (node (lf 17181769912) (lf 17181311024) (lf 17181769912) (lf 17181769912))) (node (node (lf 1220629) (lf 1135033558995271782) (lf 1220629) (lf 1220629)) (node (lf 105015777091751) (lf 140752723689542) (lf 105015777091751) (lf 105015777091751)) (node (lf 14564368537) (lf 7010510428015306260502) (lf 14564368537) (lf 14564368537)) (node (lf 3326229) (lf 127557308317776) (lf 3326229) (lf 3326229))) (node (node (lf 12684894357) (lf 12483166266) (lf 12684894357) (lf 12684894357)) (node (lf 105015844192430) (lf 101164465455116) (lf 105015844192430) (lf 105015844192430)) (node (lf 1876195) (lf 7969849208440028119066) (lf 1876195) (lf 1876195)) (lf 3277145))) (node (node (node (lf 1335435) (lf 1026916381612605486) (lf 1335435) (lf 1335435)) (node (lf 7046832169) (lf 1022413881831981068) (lf 7046832169) (lf 7046832169)) (node (lf 12249124497688531386436) (lf 1153029266276384782) (lf 12249124497688531386436) (lf 12249124497688531386436)) (node (lf 16980484301) (lf 114360215797796) (lf 16980484301) (lf 16980484301))) (node (node (lf 9887797121270329483268) (lf 17046741118) (lf 9887797121270329483268) (lf 9887797121270329483268)) (node (lf 11216124826914795094032) (lf 140752723378208) (lf 11216124826914795094032) (lf 11216124826914795094032)) (node (lf 12544308436063486623764) (lf 7674701299961603538964) (lf 12544308436063486623764) (lf 12544308436063486623764)) (node (lf 14020088513050675347516) (lf 7674701321951836094524) (lf 14020088513050675347516) (lf 14020088513050675347516))) (node (node (lf 118209782161559) (lf 17046683692) (lf 118209782161559) (lf 118209782161559)) (node (lf 12416639145) (lf 140753059471464) (lf 12416639145) (lf 12416639145)) (node (lf 9224371956382669815962) (lf 104463671476246) (lf 9224371956382669815962) (lf 9224371956382669815962)) (lf 3457325)) (node (node (lf 6375612431) (lf 139651667968076) (lf 6375612431) (lf 6375612431)) (node (lf 55531042086981) (lf 17181016076) (lf 55531042086981) (lf 55531042086981)) (node (lf 1044961022799544484) (lf 6125057710773940551712) (lf 1044961022799544484) (lf 1044961022799544484)) (lf 3391845))) (node (node (node (lf 188423) (lf 100064484524086) (lf 188423) (lf 188423)) (node (lf 3959808043) (lf 1022431474152505358) (lf 3959808043) (lf 3959808043)) (node (lf 1062963875027648652) (lf 5903633724897170210836) (lf 1062963875027648652) (lf 1062963875027648652)) (node (lf 13577312605488510992464) (lf 8191210143922015158310) (lf 13577312605488510992464) (lf 13577312605488510992464))) (node (node (lf 3288473615) (lf 1026937269984591879) (lf 3288473615) (lf 3288473615)) (node (lf 1466515) (lf 140752723427366) (lf 1466515) (lf 1466515)) (node (lf 103367511432038939215151126) (lf 1153035863748902932) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 1153061709118554334) (lf 114361960628286) (lf 1153061709118554334) (lf 1153061709118554334))) (node (node (lf 5972959257) (lf 119858445107246) (lf 5972959257) (lf 5972959257)) (node (lf 105016045559963) (lf 7674512144379207122956) (lf 105016045559963) (lf 105016045559963)) (node (lf 140202833862871) (lf 8191327228716233981974) (lf 140202833862871) (lf 140202833862871)) (lf 3440955)) (node (node (lf 1297089471455625232) (lf 123159932829786) (lf 1297089471455625232) (lf 1297089471455625232)) (node (lf 56630687883331) (lf 6936651389728249266190) (lf 56630687883331) (lf 56630687883331)) (node (lf 62129454243881) (lf 1153018272367902752) (lf 62129454243881) (lf 62129454243881)) (lf 3441009))) (node (node (node (lf 1187975) (lf 13691297868) (lf 1187975) (lf 1187975)) (node (lf 90673421238057828838834188) (lf 1022408384944848918) (lf 90673421238057828838834188) (lf 90673421238057828838834188)) (node (lf 1071978771065127054) (lf 1153006176934510612) (lf 1071978771065127054) (lf 1071978771065127054)) (node (lf 1859763) (lf 104465416306736) (lf 1859763) (lf 1859763))) (node (node (lf 14027071633) (lf 1008926172358901850) (lf 14027071633) (lf 14027071633)) (node (lf 103366442500244) (lf 140754334187576) (lf 103366442500244) (lf 103366442500244)) (node (lf 1777753) (lf 8559982887014198624278) (lf 1777753) (lf 1777753)) (node (lf 3227913) (lf 1153043563551637572) (lf 3227913) (lf 3227913))) (node (node (lf 6107389979) (lf 117659958689846) (lf 6107389979) (lf 6107389979)) (node (lf 2072765) (lf 8191075021639542636556) (lf 2072765) (lf 2072765)) (node (lf 141302345490649) (lf 1153009475872096282) (lf 141302345490649) (lf 141302345490649)) (lf 3375437)) (node (node (lf 10773348923201055662084) (lf 138553901154406) (lf 10773348923201055662084) (lf 10773348923201055662084)) (node (lf 5436416069) (lf 6051252710184853962766) (lf 5436416069) (lf 5436416069)) (node (lf 811083) (lf 107762877497376) (lf 811083) (lf 811083)) (lf 3539325)))) (node (node (node (node (lf 548875) (lf 7516553223) (lf 548875) (lf 548875)) (node (lf 8486322021408760414342) (lf 1008923971792142422) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 12175256454401242972170) (lf 96766553096206) (lf 12175256454401242972170) (lf 12175256454401242972170)) (node (lf 7584194661) (lf 1153049058693939232) (lf 7584194661) (lf 7584194661))) (node (node (lf 11476770955) (lf 15301927012) (lf 11476770955) (lf 11476770955)) (node (lf 7010555477762724118670) (lf 1022408385615937568) (lf 7010555477762724118670) (lf 7010555477762724118670)) (node (lf 14295916739) (lf 7674638249566820237332) (lf 14295916739) (lf 14295916739)) (node (lf 1040507) (lf 8191210153817619808312) (lf 1040507) (lf 1040507))) (node (node (lf 1243039678253408260) (lf 1135007169977434156) (lf 1243039678253408260) (lf 1243039678253408260)) (node (lf 105015642841239) (lf 1044959922079203408) (lf 105015642841239) (lf 105015642841239)) (node (lf 1794139) (lf 7969786155846221561878) (lf 1794139) (lf 1794139)) (node (lf 3211553) (lf 122060286967896) (lf 3211553) (lf 3211553))) (node (node (lf 103364831690900) (lf 963872582355566650) (lf 103364831690900) (lf 103364831690900)) (node (lf 139650796011694) (lf 1153025967607234572) (lf 139650796011694) (lf 139650796011694)) (node (lf 1876069) (lf 107762474844186) (lf 1876069) (lf 1876069)) (lf 3391835))) (node (node (node (lf 1597603) (lf 95665028186119) (lf 1597603) (lf 1597603)) (node (lf 12416524455) (lf 1022435872064864268) (lf 12416524455) (lf 12416524455)) (node (lf 12249124497688531337228) (lf 8560226076996030562318) (lf 12249124497688531337228) (lf 12249124497688531337228)) (node (lf 8523751535) (lf 127554355527716) (lf 8523751535) (lf 8523751535))) (node (node (lf 918813498284261508) (lf 954875280248963148) (lf 918813498284261508) (lf 918813498284261508)) (node (lf 97318457376912) (lf 1022431475628900388) (lf 97318457376912) (lf 97318457376912)) (node (lf 119311307415701) (lf 8560172037099036901396) (lf 119311307415701) (lf 119311307415701)) (node (lf 140754468946108) (lf 8560226102284798001212) (lf 140754468946108) (lf 140754468946108))) (node (node (lf 7896026202252887867526) (lf 1144031961552699436) (lf 7896026202252887867526) (lf 7896026202252887867526)) (node (lf 12416639129) (lf 6493893502061884063756) (lf 12416639129) (lf 12416639129)) (node (lf 6510338139) (lf 7674728322658879438870) (lf 6510338139) (lf 6510338139)) (lf 3244337)) (node (node (lf 6375563287) (lf 125358553464916) (lf 6375563287) (lf 6375563287)) (node (lf 117111747289283) (lf 5903624714399380570126) (lf 117111747289283) (lf 117111747289283)) (node (lf 108203214782563847118798918) (lf 7969732118148251156512) (lf 108203214782563847118798918) (lf 108203214782563847118798918)) (lf 3539301))) (node (node (node (lf 1237127) (lf 12482723847) (lf 1237127) (lf 1237127)) (node (lf 11745452171) (lf 1044959917650018318) (lf 11745452171) (lf 11745452171)) (node (lf 14966988999) (lf 7674521155976508391444) (lf 14966988999) (lf 14966988999)) (node (lf 958547) (lf 8560226090190170095654) (lf 958547) (lf 958547))) (node (node (lf 5435957261) (lf 1135023663390621780) (lf 5435957261) (lf 5435957261)) (node (lf 12550824099) (lf 15235153968) (lf 12550824099) (lf 12550824099)) (node (lf 119311441748119) (lf 1153040261795479572) (lf 119311441748119) (lf 119311441748119)) (node (lf 17249067261) (lf 8560262132181328658494) (lf 17249067261) (lf 17249067261))) (node (node (lf 12416393367) (lf 138550143057966) (lf 12416393367) (lf 12416393367)) (node (lf 105015911211163) (lf 6493929530858903093260) (lf 105015911211163) (lf 105015911211163)) (node (lf 17114587355) (lf 127553416003606) (lf 17114587355) (lf 17114587355)) (lf 3309885)) (node (node (lf 1335331) (lf 138553095848026) (lf 1335331) (lf 1335331)) (node (lf 12027736550504451858438) (lf 7969669057857863204878) (lf 12027736550504451858438) (lf 12027736550504451858438)) (node (lf 13282160193960348811304) (lf 101165807632416) (lf 13282160193960348811304) (lf 13282160193960348811304)) (lf 3424627))) (node (node (node (lf 1187973) (lf 14228168788) (lf 1187973) (lf 1187973)) (node (lf 34637904994319) (lf 972859989528608790) (lf 34637904994319) (lf 34637904994319)) (node (lf 62128917192781) (lf 7305631310497920057364) (lf 62128917192781) (lf 62128917192781)) (node (lf 8389566549) (lf 1153029268558086192) (lf 8389566549) (lf 8389566549))) (node (node (lf 1543675923) (lf 119855828041818) (lf 1543675923) (lf 1543675923)) (node (lf 1499191) (lf 1022439173955239998) (lf 1499191) (lf 1499191)) (node (lf 103971162662587912732344344) (lf 6789122477532624715798) (lf 103971162662587912732344344) (lf 103971162662587912732344344)) (node (lf 3178765) (lf 8560226107782356140102) (lf 3178765) (lf 3178765))) (node (node (lf 14698111115) (lf 126456051843126) (lf 14698111115) (lf 14698111115)) (node (lf 69823216705591) (lf 8560027917512914272268) (lf 69823216705591) (lf 69823216705591)) (node (lf 141302345490593) (lf 6494001596149522546714) (lf 141302345490593) (lf 141302345490593)) (lf 3244369)) (node (node (lf 1026913085091496068) (lf 139654889193596) (lf 1026913085091496068) (lf 1026913085091496068)) (node (lf 7047094345) (lf 7674566188674247294990) (lf 7047094345) (lf 7047094345)) (node (lf 1958125) (lf 108862389141536) (lf 1958125) (lf 1958125)) (lf 3441023)))) (node (node (node (node (lf 1138821) (lf 11678048302) (lf 1138821) (lf 1138821)) (node (lf 2751782949) (lf 8412724223781565628506) (lf 2751782949) (lf 2751782949)) (node (lf 13758980235) (lf 8191183109130111352846) (lf 13758980235) (lf 13758980235)) (node (lf 8389501029) (lf 101166076067876) (lf 8389501029) (lf 8389501029))) (node (node (lf 13624270987) (lf 917509) (lf 13624270987) (lf 13624270987)) (node (lf 8781505959783715618958) (lf 1022421579755667488) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 14430134419) (lf 8560081965106489327636) (lf 14430134419) (lf 14430134419)) (node (lf 2089211) (lf 1153035866164822072) (lf 2089211) (lf 2089211))) (node (node (lf 14295441557) (lf 14227767340) (lf 14295441557) (lf 14295441557)) (node (lf 828762948696850582) (lf 1022439175700070488) (lf 828762948696850582) (lf 828762948696850582)) (node (lf 12765696388194831515674) (lf 7674674279463350894614) (lf 12765696388194831515674) (lf 12765696388194831515674)) (node (lf 3309861) (lf 17181769832) (lf 3309861) (lf 3309861))) (node (node (lf 2214813719) (lf 116561923440716) (lf 2214813719) (lf 2214813719)) (node (lf 13356277955) (lf 7969930265536739541004) (lf 13356277955) (lf 13356277955)) (node (lf 107598382910851810972958756) (lf 8560226083593100328986) (lf 107598382910851810972958756) (lf 107598382910851810972958756)) (lf 3539291))) (node (node (node (lf 303109) (lf 12214902838) (lf 303109) (lf 303109)) (node (lf 15637749925) (lf 140752723214348) (lf 15637749925) (lf 15637749925)) (node (lf 114912724033677) (lf 8560262105793049591822) (lf 114912724033677) (lf 114912724033677)) (node (lf 8523735087) (lf 7674638259462424887334) (lf 8523735087) (lf 8523735087))) (node (node (lf 9961448974183116652550) (lf 1008918475777507404) (lf 9961448974183116652550) (lf 9961448974183116652550)) (node (lf 1466419) (lf 1022413883576811558) (lf 1466419) (lf 1466419)) (node (lf 117112082825364) (lf 108861583835156) (lf 117112082825364) (lf 117112082825364)) (node (lf 14093884496544902529086) (lf 8560262131081817030716) (lf 14093884496544902529086) (lf 14093884496544902529086))) (node (node (lf 1677910037) (lf 125351842578476) (lf 1677910037) (lf 1677910037)) (node (lf 34638710399003) (lf 1152999579327774732) (lf 34638710399003) (lf 34638710399003)) (node (lf 69825364451415) (lf 7674737329858134196246) (lf 69825364451415) (lf 69825364451415)) (lf 3473719)) (node (node (lf 6375530511) (lf 139652204838996) (lf 6375530511) (lf 6375530511)) (node (lf 125908377215173) (lf 7969660050658608447502) (lf 125908377215173) (lf 125908377215173)) (node (lf 131407143297191) (lf 8560036935707285307424) (lf 131407143297191) (lf 131407143297191)) (lf 3260777))) (node (node (node (lf 335879) (lf 954865384644313146) (lf 335879) (lf 335879)) (node (lf 26941055131661) (lf 1022425976996937748) (lf 26941055131661) (lf 26941055131661)) (node (lf 14966988943) (lf 8559964871516177481748) (lf 14966988943) (lf 14966988943)) (node (lf 811091) (lf 1153049059096592422) (lf 811091) (lf 811091))) (node (node (lf 9731956877) (lf 1008923973335646294) (lf 9731956877) (lf 9731956877)) (node (lf 12685041829) (lf 1022420481854636088) (lf 12685041829) (lf 12685041829)) (node (lf 122609976631447) (lf 1153043560330412052) (lf 122609976631447) (lf 122609976631447)) (node (lf 3162371) (lf 8560289153779092930622) (lf 3162371) (lf 3162371))) (node (node (lf 14563877013) (lf 963865985285799982) (lf 14563877013) (lf 14563877013)) (node (lf 9224218816401005428890) (lf 8559964867118130970636) (lf 9224218816401005428890) (lf 9224218816401005428890)) (node (lf 53332690018385) (lf 1153049058022850582) (lf 53332690018385) (lf 53332690018385)) (lf 3260741)) (node (node (lf 11476983971) (lf 15033303136) (lf 11476983971) (lf 11476983971)) (node (lf 127008023044291) (lf 1153003977508569102) (lf 127008023044291) (lf 127008023044291)) (node (lf 15638241449) (lf 103364830920736) (lf 15638241449) (lf 15638241449)) (lf 3187075))) (node (node (node (lf 1253521) (lf 14362386518) (lf 1253521) (lf 1253521)) (node (lf 105015240155307) (lf 1044959918186889238) (lf 105015240155307) (lf 105015240155307)) (node (lf 14027432081) (lf 8560009907512451268628) (lf 14027432081) (lf 14027432081)) (node (lf 8523800631) (lf 7969930285327948841008) (lf 8523800631) (lf 8523800631))) (node (node (lf 12013707411) (lf 1035951068523839584) (lf 12013707411) (lf 12013707411)) (node (lf 30239992635415) (lf 15235317828) (lf 30239992635415) (lf 30239992635415)) (node (lf 123709622509781) (lf 7969714098252183502870) (lf 123709622509781) (lf 123709622509781)) (node (lf 3293453) (lf 122059079008326) (lf 3293453) (lf 3293453))) (node (node (lf 981886983751221386) (lf 8412724203990356328502) (lf 981886983751221386) (lf 981886983751221386)) (node (lf 4228309039) (lf 7231916387398939181068) (lf 4228309039) (lf 4228309039)) (node (lf 141302345375905) (lf 7674638252865355120666) (lf 141302345375905) (lf 141302345375905)) (lf 3424597)) (node (node (lf 56628540203047) (lf 1144026463994773580) (lf 56628540203047) (lf 56628540203047)) (node (lf 14564270279) (lf 8560009904213916385294) (lf 14564270279) (lf 14564270279)) (node (lf 1941675) (lf 114359947362336) (lf 1941675) (lf 1941675)) (lf 1105925)))) (node (node (node (node (lf 1204359) (lf 954858787574546478) (lf 1204359) (lf 1204359)) (node (lf 3288670245) (lf 1022395190134030348) (lf 3288670245) (lf 3288670245)) (node (lf 14698504387) (lf 104463134605326) (lf 14698504387) (lf 14698504387)) (node (lf 8389500973) (lf 1153029267752779812) (lf 8389500973) (lf 8389500973))) (node (node (lf 1155085) (lf 16912523388) (lf 1155085) (lf 1155085)) (node (lf 62125695672361) (lf 1022435873407041568) (lf 62125695672361) (lf 62125695672361)) (node (lf 1744981) (lf 1153022669609173012) (lf 1744981) (lf 1744981)) (node (lf 1711436586065756268) (lf 17181376568) (lf 1711436586065756268) (lf 1711436586065756268))) (node (node (lf 5838675991) (lf 15301640236) (lf 5838675991) (lf 5838675991)) (node (lf 1405154423445192728) (lf 15571116136) (lf 1405154423445192728) (lf 1405154423445192728)) (node (lf 1126021967331868874) (lf 7674692293861860409366) (lf 1126021967331868874) (lf 1126021967331868874)) (lf 3260711)) (node (node (lf 2214780943) (lf 125358016593996) (lf 2214780943) (lf 2214780943)) (node (lf 14161633475) (lf 118756651761676) (lf 14161633475) (lf 14161633475)) (node (lf 128108474179749) (lf 17181130778) (lf 128108474179749) (lf 128108474179749)) (lf 3473761))) (node (node (node (lf 1351813) (lf 981884783251111990) (lf 1351813) (lf 1351813)) (node (lf 8560118009301034123428) (lf 1022407284896333838) (lf 8560118009301034123428) (lf 8560118009301034123428)) (node (lf 936861435992506508) (lf 8560289127390813863950) (lf 936861435992506508) (lf 936861435992506508)) (node (lf 2089199) (lf 7674674288259443916838) (lf 2089199) (lf 2089199))) (node (node (lf 783705509597364358) (lf 963886877550231636) (lf 783705509597364358) (lf 783705509597364358)) (node (lf 3959840787) (lf 1022425978204897318) (lf 3959840787) (lf 3959840787)) (node (lf 52232775720983) (lf 7969930269934786052116) (lf 52232775720983) (lf 52232775720983)) (node (lf 141304358887647) (lf 1153049060572987452) (lf 141304358887647) (lf 141304358887647))) (node (node (lf 2214797333) (lf 837765195719196718) (lf 2214797333) (lf 2214797333)) (node (lf 94905178115550791936065562) (lf 6493920523659648335884) (lf 94905178115550791936065562) (lf 94905178115550791936065562)) (node (lf 123710025195735) (lf 114359276273686) (lf 123710025195735) (lf 123710025195735)) (lf 3277113)) (node (node (lf 10551960982613441822734) (lf 126458199326806) (lf 10551960982613441822734) (lf 10551960982613441822734)) (node (lf 8412670170696942895236) (lf 5682272792713718054926) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 1071983720075411622) (lf 7969786161343779700768) (lf 1071983720075411622) (lf 1071983720075411622)) (lf 3457387))) (node (node (node (lf 335897) (lf 102263641997370) (lf 335897) (lf 335897)) (node (lf 33538124849165) (lf 140752723279892) (lf 33538124849165) (lf 33538124849165)) (node (lf 1071978771065159878) (lf 6789095454835348815892) (lf 1071978771065159878) (lf 1071978771065159878)) (node (lf 2056419) (lf 1153022671488221232) (lf 2056419) (lf 2056419))) (node (node (lf 10805715085) (lf 117656804786262) (lf 10805715085) (lf 10805715085)) (node (lf 12685090965) (lf 1130517868027969592) (lf 12685090965) (lf 12685090965)) (node (lf 999917878962176150) (lf 7010456384819777716246) (lf 999917878962176150) (lf 999917878962176150)) (node (lf 3514795) (lf 1153030369411907652) (lf 3514795) (lf 3514795))) (node (node (lf 7969822190145161576596) (lf 102266795671606) (lf 7969822190145161576596) (lf 7969822190145161576596)) (node (lf 173726931304492) (lf 6789122472035066576908) (lf 173726931304492) (lf 173726931304492)) (node (lf 1585320401457315920) (lf 7969714100451206758426) (lf 1585320401457315920) (lf 1585320401457315920)) (lf 3227975)) (node (node (lf 10773096719422698307588) (lf 15301738596) (lf 10773096719422698307588) (lf 10773096719422698307588)) (node (lf 4899528773) (lf 7674539167076483022862) (lf 4899528773) (lf 4899528773)) (node (lf 892971) (lf 8560145022098342395936) (lf 892971) (lf 892971)) (lf 3416479))) (node (node (node (lf 1646745) (lf 14630838362) (lf 1646745) (lf 1646745)) (node (lf 105015240155279) (lf 1022421579353014298) (lf 105015240155279) (lf 105015240155279)) (node (lf 123709085556881) (lf 7674584206371291693076) (lf 123709085556881) (lf 123709085556881)) (node (lf 17248886969) (lf 118759067680816) (lf 17248886969) (lf 17248886969))) (node (node (lf 14161207443) (lf 1035953267681312868) (lf 14161207443) (lf 14161207443)) (node (lf 93696104730989123407757334) (lf 1022435875957178438) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 14564384921) (lf 1153009475603660822) (lf 14564384921) (lf 14564384921)) (node (lf 3195157) (lf 118761215164496) (lf 3195157) (lf 3195157))) (node (node (lf 10403094669) (lf 119859250413626) (lf 10403094669) (lf 10403094669)) (node (lf 105015911309487) (lf 96766418878476) (lf 105015911309487) (lf 105015911309487)) (node (lf 1153045214564843680) (lf 8560081968405024210970) (lf 1153045214564843680) (lf 1153045214564843680)) (lf 3424599)) (node (node (lf 88859811120685952419553286) (lf 9371972926716181774420) (lf 88859811120685952419553286) (lf 88859811120685952419553286)) (node (lf 15638012101) (lf 1153011674090078222) (lf 15638012101) (lf 15638012101)) (node (lf 1958059) (lf 118757993938976) (lf 1958059) (lf 1958059)) (lf 1089580))))) (node (node (node (node (node (lf 548871) (lf 119855693643820) (lf 548871) (lf 548871)) (node (lf 127005875364007) (lf 9298140915524447191126) (lf 127005875364007) (lf 127005875364007)) (node (lf 6107537483) (lf 7231916388498450808846) (lf 6107537483) (lf 6107537483)) (node (lf 1663147) (lf 17181179936) (lf 1663147) (lf 1663147))) (node (node (lf 1812045835) (lf 15301640197) (lf 1812045835) (lf 1812045835)) (node (lf 105015105872015) (lf 1022439171539320858) (lf 105015105872015) (lf 105015105872015)) (node (lf 6107619411) (lf 91269397528596) (lf 6107619411) (lf 6107619411)) (node (lf 17181638840) (lf 1153043562209460272) (lf 17181638840) (lf 17181638840))) (node (node (lf 1243006692703223812) (lf 138547525812336) (lf 1243006692703223812) (lf 1243006692703223812)) (node (lf 105015777091735) (lf 1022435876628267088) (lf 105015777091735) (lf 105015777091735)) (node (lf 15101272265) (lf 7674593214670058078230) (lf 15101272265) (lf 15101272265)) (node (lf 3359007) (lf 17181573200) (lf 3359007) (lf 3359007))) (node (node (lf 12684894349) (lf 138550948364346) (lf 12684894349) (lf 12684894349)) (node (lf 1144019321196298414) (lf 7010609501709550452748) (lf 1144019321196298414) (lf 1144019321196298414)) (node (lf 1892579) (lf 104463939911706) (lf 1892579) (lf 1892579)) (lf 3293529))) (node (node (node (lf 1597579) (lf 1035923580733145134) (lf 1597579) (lf 1597579)) (node (lf 7046897705) (lf 1130500272888872972) (lf 7046897705) (lf 7046897705)) (node (lf 12248998395249496195084) (lf 1153030365788028942) (lf 12248998395249496195084) (lf 12248998395249496195084)) (node (lf 138554371768524) (lf 8560226089090658467876) (lf 138554371768524) (lf 138554371768524))) (node (node (lf 9731940491) (lf 17046683655) (lf 9731940491) (lf 9731940491)) (node (lf 11216124826914660876304) (lf 1022408385884373028) (lf 11216124826914660876304) (lf 11216124826914660876304)) (node (lf 12544308434414017740820) (lf 104463537258516) (lf 12544308434414017740820) (lf 12544308434414017740820)) (node (lf 141304224653501) (lf 104466221613116) (lf 141304224653501) (lf 141304224653501))) (node (node (lf 118209782145171) (lf 1144026463994478636) (lf 118209782145171) (lf 118209782145171)) (node (lf 12416639129) (lf 5460875833932270125068) (lf 12416639129) (lf 12416639129)) (node (lf 1826911) (lf 8191210135125922136086) (lf 1826911) (lf 1826911)) (lf 3522861)) (node (node (lf 6375858209) (lf 117661971955796) (lf 6375858209) (lf 6375858209)) (node (lf 97926090784102505085681668) (lf 1153049057351761932) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 1062975421309026468) (lf 6493992592248802672672) (lf 1062975421309026468) (lf 1062975421309026468)) (lf 3424613))) (node (node (node (lf 319495) (lf 1135007170581987382) (lf 319495) (lf 319495)) (node (lf 3959775243) (lf 1022435872199081998) (lf 3959775243) (lf 3959775243)) (node (lf 14027415751) (lf 6493929535256949604372) (lf 14027415751) (lf 14027415751)) (node (lf 13577312605488510992432) (lf 1153025969352065062) (lf 13577312605488510992432) (lf 13577312605488510992432))) (node (node (lf 5435957263) (lf 1035944471454072916) (lf 5435957263) (lf 5435957263)) (node (lf 12550856883) (lf 1022418282294476848) (lf 12550856883) (lf 12550856883)) (node (lf 103367511432038389123694614) (lf 118757188632596) (lf 103367511432038389123694614) (lf 103367511432038389123694614)) (node (lf 1153061709118554302) (lf 8191291221909447508030) (lf 1153061709118554302) (lf 1153061709118554302))) (node (node (lf 5973155865) (lf 123156980039726) (lf 5973155865) (lf 5973155865)) (node (lf 103916399648923) (lf 8559955859918876213260) (lf 103916399648923) (lf 103916399648923)) (node (lf 17114603743) (lf 8560262110191096102934) (lf 17114603743) (lf 17114603743)) (lf 3473723)) (node (node (lf 15100813465) (lf 125358956118106) (lf 15100813465) (lf 15100813465)) (node (lf 12027664485213765386246) (lf 7010438366023221690382) (lf 12027664485213765386246) (lf 12027664485213765386246)) (node (lf 62129454227529) (lf 7231952427191074488352) (lf 62129454227529) (lf 62129454227529)) (lf 3457393))) (node (node (node (lf 1253511) (lf 13690830855) (lf 1253511) (lf 1253511)) (node (lf 1433647) (lf 1022420479572934678) (lf 1433647) (lf 1433647)) (node (lf 1071978770662473870) (lf 6051252713483388846100) (lf 1071978770662473870) (lf 1071978770662473870)) (node (lf 1728691) (lf 8191210149419573297200) (lf 1728691) (lf 1728691))) (node (node (lf 14027202705) (lf 1026940570734198874) (lf 14027202705) (lf 14027202705)) (node (lf 101167016476820) (lf 15235252284) (lf 101167016476820) (lf 101167016476820)) (node (lf 53332287348821) (lf 1153006177068728342) (lf 53332287348821) (lf 53332287348821)) (node (lf 3260681) (lf 7969930297422576746566) (lf 3260681) (lf 3260681))) (node (node (lf 12550627475) (lf 119858981978166) (lf 12550627475) (lf 12550627475)) (node (lf 1564735) (lf 8560009903114404757516) (lf 1564735) (lf 1564735)) (node (lf 123710025179297) (lf 6493992588950267789338) (lf 123710025179297) (lf 123710025179297)) (lf 3457357)) (node (node (lf 11342749859) (lf 139653412798566) (lf 11342749859) (lf 11342749859)) (node (lf 5973286981) (lf 6493974567954688507918) (lf 5973286981) (lf 5973286981)) (node (lf 811051) (lf 8560172043696106668064) (lf 811051) (lf 811051)) (lf 3359103)))) (node (node (node (node (lf 286739) (lf 138547525812268) (lf 286739) (lf 286739)) (node (lf 8486322024707362447494) (lf 9298167937122211463254) (lf 8486322024707362447494) (lf 8486322024707362447494)) (node (lf 1679563) (lf 8191147080333092323342) (lf 1679563) (lf 1679563)) (node (lf 8389533805) (lf 7010555471708161441828) (lf 8389533805) (lf 8389533805))) (node (node (lf 13624254603) (lf 15435874309) (lf 13624254603) (lf 13624254603)) (node (lf 8781505959783715651750) (lf 1022413883174158368) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 14295916691) (lf 7969786154746709934100) (lf 14295916691) (lf 14295916691)) (node (lf 1007707) (lf 107764488110136) (lf 1007707) (lf 1007707))) (node (node (lf 1220755) (lf 12482723884) (lf 1220755) (lf 1220755)) (node (lf 105015642742935) (lf 140752723771472) (lf 105015642742935) (lf 105015642742935)) (node (lf 12765696389844703002698) (lf 96767089967126) (lf 12765696389844703002698) (lf 12765696389844703002698)) (node (lf 3244321) (lf 127557845188696) (lf 3244321) (lf 3244321))) (node (node (lf 103364831690892) (lf 8412697184591615311930) (lf 103364831690892) (lf 103364831690892)) (node (lf 1597507) (lf 8191237151226128269324) (lf 1597507) (lf 1597507)) (node (lf 57731139018789) (lf 1153030366593335322) (lf 57731139018789) (lf 57731139018789)) (lf 3440987))) (node (node (node (lf 7158066364012550996100) (lf 95666572230702) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 15637749927) (lf 15234859020) (lf 15637749927) (lf 15637749927)) (node (lf 114912724082829) (lf 1153035863346249742) (lf 114912724082829) (lf 114912724082829)) (node (lf 7584210991) (lf 1153043561404153892) (lf 7584210991) (lf 7584210991))) (node (node (lf 1171471) (lf 963882479369502796) (lf 1171471) (lf 1171471)) (node (lf 11879694480) (lf 15235055652) (lf 11879694480) (lf 11879694480)) (node (lf 118761551708356) (lf 1153029266679037972) (lf 118761551708356) (lf 118761551708356)) (node (lf 139105000063164) (lf 1153035866433257532) (lf 139105000063164) (lf 139105000063164))) (node (node (lf 963870386017198214) (lf 1135026961187029036) (lf 963870386017198214) (lf 963870386017198214)) (node (lf 1515689) (lf 7010402336126691033100) (lf 1515689) (lf 1515689)) (node (lf 69825498701911) (lf 7969876227838769135638) (lf 69825498701911) (lf 69825498701911)) (lf 3309873)) (node (node (lf 4228079631) (lf 126458065109076) (lf 4228079631) (lf 4228079631)) (node (lf 125907840311491) (lf 6493920524759159963662) (lf 125907840311491) (lf 125907840311491)) (node (lf 108203214782563847118798886) (lf 8560027928508030550048) (lf 108203214782563847118798886) (lf 108203214782563847118798886)) (lf 3408231))) (node (node (node (lf 1368199) (lf 12483354682) (lf 1368199) (lf 1368199)) (node (lf 12550758563) (lf 140752723230734) (lf 12550758563) (lf 12550758563)) (node (lf 16040730823) (lf 7969669061156398088212) (lf 16040730823) (lf 16040730823)) (node (lf 958515) (lf 1153035864956862502) (lf 958515) (lf 958515))) (node (node (lf 3288604689) (lf 981902375437156438) (lf 3288604689) (lf 3288604689)) (node (lf 12550824083) (lf 1044959919931719728) (lf 12550824083) (lf 12550824083)) (node (lf 122610110881991) (lf 127553281785876) (lf 122610110881991) (lf 122610110881991)) (node (lf 17249067233) (lf 1153040264614051902) (lf 17249067233) (lf 17249067233))) (node (node (lf 14563877015) (lf 139649654702126) (lf 14563877015) (lf 14563877015)) (node (lf 9224227824150620029098) (lf 7674521151578461880332) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 17114587351) (lf 17181098006) (lf 17114587351) (lf 17114587351)) (lf 3350935)) (node (node (lf 2617548835) (lf 139652607492186) (lf 2617548835) (lf 2617548835)) (node (lf 14430052551) (lf 82472901722126) (lf 14430052551) (lf 14430052551)) (node (lf 15638257893) (lf 8191183119025716002848) (lf 15638257893) (lf 15638257893)) (lf 3506547))) (node (node (node (lf 1253509) (lf 14227767303) (lf 1253509) (lf 1253509)) (node (lf 34637770711055) (lf 1022435872735952918) (lf 34637770711055) (lf 34637770711055)) (node (lf 62128917192777) (lf 7674566191972782178324) (lf 62128917192777) (lf 62128917192777)) (node (lf 7852564565) (lf 7674737344151785357360) (lf 7852564565) (lf 7852564565))) (node (node (lf 1812111379) (lf 1135026961791287386) (lf 1812111379) (lf 1812111379)) (node (lf 34638441930791) (lf 1044959920871243838) (lf 34638441930791) (lf 34638441930791)) (node (lf 12691760790363645214744) (lf 7010483406417541988374) (lf 12691760790363645214744) (lf 12691760790363645214744)) (node (lf 3195149) (lf 1153035867104346182) (lf 3195149) (lf 3195149))) (node (node (lf 14698373275) (lf 12214730806) (lf 14698373275) (lf 14698373275)) (node (lf 4228341807) (lf 6789149493632830849036) (lf 4228341807) (lf 4228341807)) (node (lf 141302345441489) (lf 6789149501329412243482) (lf 141302345441489) (lf 141302345441489)) (lf 3260753)) (node (node (lf 1368103) (lf 8412670172889455689804) (lf 1368103) (lf 1368103)) (node (lf 7047159881) (lf 7969714093854136991758) (lf 7047159881) (lf 7047159881)) (node (lf 1941731) (lf 8560181050895361425440) (lf 1941731) (lf 1941731)) (lf 3473791)))) (node (node (node (node (lf 1204357) (lf 918829990421299246) (lf 1204357) (lf 1204357)) (node (lf 3288670247) (lf 1144034160576168026) (lf 3288670247) (lf 3288670247)) (node (lf 1663171) (lf 1153022669206519822) (lf 1663171) (lf 1663171)) (node (lf 7315693645) (lf 7010609514903689986084) (lf 7315693645) (lf 7315693645))) (node (node (lf 11476885643) (lf 1089648) (lf 11476885643) (lf 11476885643)) (node (lf 8781505959233624260750) (lf 1022424878290599968) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 14698569923) (lf 1153018271562596372) (lf 14698569923) (lf 14698569923)) (node (lf 2056411) (lf 1153040264211398712) (lf 2056411) (lf 2056411))) (node (node (lf 1745045) (lf 14362001452) (lf 1745045) (lf 1745045)) (node (lf 855785096552431766) (lf 1044959922616074328) (lf 855785096552431766) (lf 855785096552431766)) (node (lf 104576584825607806998102042) (lf 8191183113528157863958) (lf 104576584825607806998102042) (lf 104576584825607806998102042)) (node (lf 3162407) (lf 1153049062854688862) (lf 3162407) (lf 3162407))) (node (node (lf 2214813711) (lf 117661435084876) (lf 2214813711) (lf 2214813711)) (node (lf 13624713411) (lf 114358605185036) (lf 13624713411) (lf 13624713411)) (node (lf 107598678076771388835266596) (lf 1153035864151556122) (lf 107598678076771388835266596) (lf 107598678076771388835266596)) (lf 3318163))) (node (node (node (lf 565253) (lf 12214919222) (lf 565253) (lf 565253)) (node (lf 12416589993) (lf 1022399588314824718) (lf 12416589993) (lf 12416589993)) (node (lf 130306155323533) (lf 1153040261392826382) (lf 130306155323533) (lf 130306155323533)) (node (lf 17114718439) (lf 96768163708966) (lf 17114718439) (lf 17114718439))) (node (node (lf 96216999387275) (lf 1035940073541779532) (lf 96216999387275) (lf 96216999387275)) (node (lf 3959873587) (lf 1022418281623388198) (lf 3959873587) (lf 3959873587)) (node (lf 118761551593620) (lf 8191246162823429537812) (lf 118761551593620) (lf 118761551593620)) (node (lf 14093884496544902398014) (lf 122058407919676) (lf 14093884496544902398014) (lf 14093884496544902398014))) (node (node (lf 2214797335) (lf 100067235512366) (lf 2214797335) (lf 2214797335)) (node (lf 94905178124558541550665770) (lf 5534689831825006821388) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (node (lf 6376087639) (lf 7969885235038023893014) (lf 6376087639) (lf 6376087639)) (lf 3178809)) (node (node (lf 6375858199) (lf 119861129461846) (lf 6375858199) (lf 6375858199)) (node (lf 125908377247941) (lf 8191020979543525720078) (lf 125908377247941) (lf 125908377247941)) (node (lf 1071984270166999238) (lf 6789194540624220913696) (lf 1071984270166999238) (lf 1071984270166999238)) (lf 3309929))) (node (node (node (lf 204817) (lf 1008908580172857402) (lf 204817) (lf 204817)) (node (lf 33538393350181) (lf 1022431474555158548) (lf 33538393350181) (lf 33538393350181)) (node (lf 14966939791) (lf 1153003977911222292) (lf 14966939791) (lf 14966939791)) (node (lf 811059) (lf 101166881374256) (lf 811059) (lf 811059))) (node (node (lf 10805715087) (lf 1026938371710943318) (lf 10805715087) (lf 10805715087)) (node (lf 12685041813) (lf 1022424879901212728) (lf 12685041813) (lf 12685041813)) (node (lf 118211661586583) (lf 1153049057888632852) (lf 118211661586583) (lf 118211661586583)) (node (lf 3227907) (lf 1153043563148984382) (lf 3227907) (lf 3227907))) (node (node (lf 12416458905) (lf 1026916380069101614) (lf 12416458905) (lf 12416458905)) (node (lf 9224227823600260169882) (lf 1153003977374351372) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 53332690018337) (lf 6493974574551758274586) (lf 53332690018337) (lf 53332690018337)) (lf 3342661)) (node (node (lf 12013854883) (lf 138553498501216) (lf 12013854883) (lf 12013854883)) (node (lf 15503909063) (lf 5903651735997144842254) (lf 15503909063) (lf 15503909063)) (node (lf 1049465172316979368) (lf 7674701306558673305632) (lf 1049465172316979368) (lf 1049465172316979368)) (lf 3219847))) (node (node (node (lf 1384593) (lf 14362402902) (lf 1384593) (lf 1384593)) (node (lf 97318524510351) (lf 1022405086678351898) (lf 97318524510351) (lf 97318524510351)) (node (lf 15101206729) (lf 1153009475469443092) (lf 15101206729) (lf 15101206729)) (node (lf 7986798647) (lf 114361021104176) (lf 7986798647) (lf 7986798647))) (node (node (lf 14161191059) (lf 1035951068658057312) (lf 14161191059) (lf 14161191059)) (node (lf 34638307581975) (lf 1044959921273897028) (lf 34638307581975) (lf 34638307581975)) (node (lf 14564384981) (lf 87970996813846) (lf 14564384981) (lf 14564384981)) (node (lf 3326221) (lf 17181491270) (lf 3326221) (lf 3326221))) (node (node (lf 10805797013) (lf 112162668904506) (lf 10805797013) (lf 10805797013)) (node (lf 69823216672815) (lf 7305703363693911605260) (lf 69823216672815) (lf 69823216672815)) (node (lf 1153045214564909264) (lf 7969786158045244817434) (lf 1153045214564909264) (lf 1153045214564909264)) (lf 3473749)) (node (node (lf 88858040197222780681601030) (lf 8412679184486756958292) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 15638012103) (lf 1153009475066789902) (lf 15638012103) (lf 15638012103)) (node (lf 1958115) (lf 8191291205416773091360) (lf 1958115) (lf 1958115)) (lf 138547525812229)))) (node (node (node (node (lf 1335431) (lf 963865986695086126) (lf 1335431) (lf 1335431)) (node (lf 3825541157) (lf 1022405085738827788) (lf 3825541157) (lf 3825541157)) (node (lf 14698504331) (lf 8560145012202737745934) (lf 14698504331) (lf 14698504331)) (node (lf 7315497005) (lf 7674737337554715590692) (lf 7315497005) (lf 7315497005))) (node (node (lf 9887652990688889487364) (lf 16912449543) (lf 9887652990688889487364) (lf 9887652990688889487364)) (node (lf 62125695672337) (lf 15235022880) (lf 62125695672337) (lf 62125695672337)) (node (lf 48933972254741) (lf 7674692292762348781588) (lf 48933972254741) (lf 48933972254741)) (node (lf 14020088513050675347516) (lf 8560289150480558047288) (lf 14020088513050675347516) (lf 14020088513050675347516))) (node (node (lf 3691175955) (lf 15435874348) (lf 3691175955) (lf 3691175955)) (node (lf 1405154423445192728) (lf 2097251) (lf 1405154423445192728) (lf 1405154423445192728)) (node (lf 1126021967331868826) (lf 8191201127926667378710) (lf 1126021967331868826) (lf 1126021967331868826)) (lf 3309863)) (node (node (lf 4228128791) (lf 126457528238156) (lf 4228128791) (lf 4228128791)) (node (lf 8338874188302428700867) (lf 8560262104693537964044) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 130307497435301) (lf 8560289133987883630618) (lf 130307497435301) (lf 130307497435301)) (lf 3490145))) (node (node (node (lf 1613957) (lf 1008906381015384118) (lf 1613957) (lf 1613957)) (node (lf 1400875) (lf 1022408384407977998) (lf 1400875) (lf 1400875)) (node (lf 8707800064226900869260) (lf 1153043559927758862) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 17114718383) (lf 8560118003799113007142) (lf 17114718383) (lf 17114718383))) (node (node (lf 1187857) (lf 981901275925528660) (lf 1187857) (lf 1187857)) (node (lf 1499315) (lf 1022431475763118118) (lf 1499315) (lf 1499315)) (node (lf 48934106488855) (lf 114359142055956) (lf 48934106488855) (lf 48934106488855)) (node (lf 141304358887615) (lf 107764890763326) (lf 141304358887615) (lf 141304358887615))) (node (node (lf 3825410069) (lf 112161863598126) (lf 3825410069) (lf 3825410069)) (node (lf 94905178124557991190806554) (lf 6789068428839538032652) (lf 94905178124557991190806554) (lf 94905178124557991190806554)) (node (lf 15101321435) (lf 8191291199919214952470) (lf 15101321435) (lf 15101321435)) (lf 3309881)) (node (node (lf 1318945) (lf 14362214486) (lf 1318945) (lf 1318945)) (node (lf 8412670172895966150788) (lf 5903633721598635327502) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 1908841) (lf 96767761055776) (lf 1908841) (lf 1908841)) (lf 3285391))) (node (node (node (lf 598041) (lf 1135009369605242938) (lf 598041) (lf 598041)) (node (lf 90673421238059478307651620) (lf 140754333892628) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (node (lf 999913480043151502) (lf 7010456383720266088468) (lf 999913480043151502) (lf 999913480043151502)) (node (lf 2056403) (lf 7010609521500759752752) (lf 2056403) (lf 2056403))) (node (node (lf 11879456909) (lf 1135024762768031830) (lf 11879456909) (lf 11879456909)) (node (lf 12416491669) (lf 1022435875017654328) (lf 12416491669) (lf 12416491669)) (node (lf 972895731106496662) (lf 7231817313704694988822) (lf 972895731106496662) (lf 972895731106496662)) (node (lf 3383707) (lf 8191291225207982391364) (lf 3383707) (lf 3383707))) (node (node (lf 1269787) (lf 837769593765707830) (lf 1269787) (lf 1269787)) (node (lf 1548475) (lf 7674566187574735667212) (lf 1548475) (lf 1548475)) (node (lf 1585320401457315872) (lf 87971265249306) (lf 1585320401457315872) (lf 1585320401457315872)) (lf 3293511)) (node (node (lf 88255274378863047984037892) (lf 138553766936676) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 5436416071) (lf 7969687072256372719630) (lf 5436416071) (lf 5436416071)) (node (lf 909411) (lf 1153025968949411872) (lf 909411) (lf 909411)) (lf 3441021))) (node (node (node (lf 1646761) (lf 15033171973) (lf 1646761) (lf 1646761)) (node (lf 131403519221903) (lf 1022425977399590938) (lf 131403519221903) (lf 131403519221903)) (node (lf 1008921229187940496) (lf 8560027921910960783380) (lf 1008921229187940496) (lf 1008921229187940496)) (node (lf 17248755897) (lf 8191327243009885143088) (lf 17248755897) (lf 17248755897))) (node (node (lf 12013756563) (lf 125353251962980) (lf 12013756563) (lf 12013756563)) (node (lf 93696104730988573316399126) (lf 15235334214) (lf 93696104730988573316399126) (lf 93696104730988573316399126)) (node (lf 123709622493385) (lf 7674584207470803320854) (lf 123709622493385) (lf 123709622493385)) (node (lf 3227925) (lf 8191327260602071187536) (lf 3227925) (lf 3227925))) (node (node (lf 12684845205) (lf 123157785346106) (lf 12684845205) (lf 12684845205)) (node (lf 140200551866551) (lf 8191147079233580695564) (lf 140200551866551) (lf 140200551866551)) (node (lf 1153045214162190496) (lf 1153018271965249562) (lf 1153045214162190496) (lf 1153045214162190496)) (lf 3490135)) (node (node (lf 127005338443943) (lf 1144030862041284692) (lf 127005338443943) (lf 127005338443943)) (node (lf 14564335817) (lf 91268994875406) (lf 14564335817) (lf 14564335817)) (node (lf 1859787) (lf 8560262115688654241824) (lf 1859787) (lf 1859787)) (lf 1105964))))) (node (node (node (node (node (lf 155659) (lf 125353251864620) (lf 155659) (lf 155659)) (node (lf 6715398561535624495238) (lf 9371927891819419615318) (lf 6715398561535624495238) (lf 6715398561535624495238)) (node (lf 6107521091) (lf 7674638246268285353998) (lf 6107521091) (lf 6107521091)) (node (lf 9224444023323630321834) (lf 8560289137286418513952) (lf 9224444023323630321834) (lf 9224444023323630321834))) (node (node (lf 9597722763) (lf 15301910628) (lf 9597722763) (lf 9597722763)) (node (lf 131403384938639) (lf 1044959918455324698) (lf 131403384938639) (lf 131403384938639)) (node (lf 14430150867) (lf 6789194534027151147028) (lf 14430150867) (lf 14430150867)) (node (lf 15571026104) (lf 1153049059767681072) (lf 15571026104) (lf 15571026104))) (node (node (lf 10182981044251920580612) (lf 1135002771930857516) (lf 10182981044251920580612) (lf 10182981044251920580612)) (node (lf 101717107859607) (lf 15235416144) (lf 101717107859607) (lf 101717107859607)) (node (lf 15101272217) (lf 6789194535126662774806) (lf 15101272217) (lf 15101272217)) (node (lf 3408159) (lf 8560289163674697580624) (lf 3408159) (lf 3408159))) (node (node (lf 12684796045) (lf 139650460008506) (lf 12684796045) (lf 12684796045)) (node (lf 139650796044470) (lf 7674692288364302270476) (lf 139650796044470) (lf 139650796044470)) (node (lf 1859779) (lf 8560145018799807512602) (lf 1859779) (lf 1859779)) (lf 3342681))) (node (node (node (lf 1335443) (lf 1035923580867362862) (lf 1335443) (lf 1335443)) (node (lf 11342766245) (lf 1022425976460066828) (lf 11342766245) (lf 11342766245)) (node (lf 12249124497688531386380) (lf 7969930266636251168782) (lf 12249124497688531386380) (lf 12249124497688531386380)) (node (lf 1957999) (lf 1153035864822644772) (lf 1957999) (lf 1957999))) (node (node (lf 13758472331) (lf 17046757502) (lf 13758472331) (lf 13758472331)) (node (lf 97318457376912) (lf 1022413883442593828) (lf 97318457376912) (lf 97318457376912)) (node (lf 119311307530437) (lf 8191210134026410508308) (lf 119311307530437) (lf 119311307530437)) (node (lf 140754468946156) (lf 107764756545596) (lf 140754468946156) (lf 140754468946156))) (node (node (lf 819738705199775878) (lf 981902372551442476) (lf 819738705199775878) (lf 819738705199775878)) (node (lf 1515703) (lf 5534662810227242549260) (lf 1515703) (lf 1515703)) (node (lf 53332690034775) (lf 8560145016600784257046) (lf 53332690034775) (lf 53332690034775)) (lf 3457327)) (node (node (lf 1812127759) (lf 119860995244116) (lf 1812127759) (lf 1812127759)) (node (lf 97926681079912863791333380) (lf 5534689832924518449166) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 1892455) (lf 6789140497428692369440) (lf 1892455) (lf 1892455)) (lf 3457381))) (node (node (node (lf 581639) (lf 12482723845) (lf 581639) (lf 581639)) (node (lf 11745452195) (lf 15234875406) (lf 11745452195) (lf 11745452195)) (node (lf 14966989003) (lf 6789077440436839301140) (lf 14966989003) (lf 14966989003)) (node (lf 13577312605488510795824) (lf 114360350015526) (lf 13577312605488510795824) (lf 13577312605488510795824))) (node (node (lf 2214731789) (lf 1035944471588290644) (lf 2214731789) (lf 2214731789)) (node (lf 12282388643) (lf 1022424879364341808) (lf 12282388643) (lf 12282388643)) (node (lf 122610110882003) (lf 8191327227616722354196) (lf 122610110882003) (lf 122610110882003)) (node (lf 1153061709118423230) (lf 1153035866567475262) (lf 1153061709118423230) (lf 1153061709118423230))) (node (node (lf 10268893333) (lf 125356003328046) (lf 10268893333) (lf 10268893333)) (node (lf 103916399583387) (lf 1153002877862707212) (lf 103916399583387) (lf 103916399583387)) (node (lf 14967070935) (lf 1153040261929697302) (lf 14967070935) (lf 14967070935)) (lf 3506491)) (node (node (lf 15100813457) (lf 126458467762266) (lf 15100813457) (lf 15100813457)) (node (lf 12027736542807803314182) (lf 7305586271203111387150) (lf 12027736542807803314182) (lf 12027736542807803314182)) (node (lf 62129454227497) (lf 7674674284960909033504) (lf 62129454227497) (lf 62129454227497)) (lf 3482023))) (node (node (node (lf 1384583) (lf 13691314252) (lf 1384583) (lf 1384583)) (node (lf 34637904994343) (lf 1022425977131155478) (lf 34637904994343) (lf 34637904994343)) (node (lf 1712209) (lf 6493974571253223391252) (lf 1712209) (lf 1712209)) (node (lf 137454121795762) (lf 1153025970023153712) (lf 137454121795762) (lf 137454121795762))) (node (node (lf 7674638256168252850316) (lf 1035947769988956250) (lf 7674638256168252850316) (lf 7674638256168252850316)) (node (lf 103366039732372) (lf 1022431477373730878) (lf 103366039732372) (lf 103366039732372)) (node (lf 53332287348809) (lf 6051252714582900473878) (lf 53332287348809) (lf 53332287348809)) (node (lf 3293449) (lf 114362497499206) (lf 3293449) (lf 3293449))) (node (node (lf 14698111123) (lf 123157516910646) (lf 14698111123) (lf 14698111123)) (node (lf 34638576148527) (lf 1153009474932572172) (lf 34638576148527) (lf 34638576148527)) (node (lf 141302345490641) (lf 8560027925209495666714) (lf 141302345490641) (lf 141302345490641)) (lf 3490125)) (node (node (lf 15369281699) (lf 16912449648) (lf 15369281699) (lf 15369281699)) (node (lf 7047028805) (lf 6789122473134578204686) (lf 7047028805) (lf 7047028805)) (node (lf 614443) (lf 7674737335355692335136) (lf 614443) (lf 614443)) (lf 3383707)))) (node (node (node (node (lf 548883) (lf 837765197262700590) (lf 548883) (lf 548883)) (node (lf 8486322024707295297670) (lf 8486529212276024311894) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 13758980291) (lf 8560081961807954444302) (lf 13758980291) (lf 13758980291)) (node (lf 7584194637) (lf 96768029491236) (lf 7584194637) (lf 7584194637))) (node (node (lf 10403045515) (lf 15436128358) (lf 10403045515) (lf 10403045515)) (node (lf 8781442908838841073806) (lf 1022418281220735008) (lf 8781442908838841073806) (lf 8781442908838841073806)) (node (lf 14698602707) (lf 96766955749396) (lf 14698602707) (lf 14698602707)) (node (lf 1007675) (lf 114361557975096) (lf 1007675) (lf 1007675))) (node (node (lf 14295408787) (lf 1135009369000722476) (lf 14295408787) (lf 14295408787)) (node (lf 855785096552530086) (lf 140754334384208) (lf 855785096552530086) (lf 855785096552530086)) (node (lf 12765696389844703002650) (lf 8191147084731138834454) (lf 12765696389844703002650) (lf 12765696389844703002650)) (node (lf 3227941) (lf 17181638744) (lf 3227941) (lf 3227941))) (node (node (lf 103364428988556) (lf 8412724206189379584058) (lf 103364428988556) (lf 103364428988556)) (node (lf 4765294659) (lf 1153029266142167052) (lf 4765294659) (lf 4765294659)) (node (lf 107598678076773038304280644) (lf 114359544709146) (lf 107598678076773038304280644) (lf 107598678076773038304280644)) (lf 3473755))) (node (node (node (lf 106501) (lf 1135002772669693998) (lf 106501) (lf 106501)) (node (lf 11879653541) (lf 1022439170599796748) (lf 11879653541) (lf 11879653541)) (node (lf 112713566560397) (lf 118756785979406) (lf 112713566560397) (lf 112713566560397)) (node (lf 8523735143) (lf 1153049058962374692) (lf 8523735143) (lf 8523735143))) (node (node (lf 3154255887) (lf 963882479503720524) (lf 3154255887) (lf 3154255887)) (node (lf 97318457376912) (lf 1044959919126413348) (lf 97318457376912) (lf 97318457376912)) (node (lf 118761551708308) (lf 7674737328758622568468) (lf 118761551708308) (lf 118761551708308)) (node (lf 2089087) (lf 118759872987196) (lf 2089087) (lf 2089087))) (node (node (lf 963870385950048390) (lf 1144034160575987756) (lf 963870385950048390) (lf 963870385950048390)) (node (lf 1515673) (lf 7674485122781442850828) (lf 1515673) (lf 1515673)) (node (lf 6510338135) (lf 107762206408726) (lf 6510338135) (lf 6510338135)) (lf 3408183)) (node (node (lf 6375563279) (lf 14227996756) (lf 6375563279) (lf 6375563279)) (node (lf 125908377182403) (lf 7010429358823966933006) (lf 125908377182403) (lf 125908377182403)) (node (lf 108203214782563297027211302) (lf 1153011675298037792) (lf 108203214782563297027211302) (lf 108203214782563297027211302)) (lf 3424615))) (node (node (node (lf 1630343) (lf 918836587625283642) (lf 1630343) (lf 1630343)) (node (lf 12550758539) (lf 1022405086275698708) (lf 12550758539) (lf 12550758539)) (node (lf 14027382927) (lf 82473304375316) (lf 14027382927) (lf 14027382927)) (node (lf 974931) (lf 8560262118987189125158) (lf 974931) (lf 974931))) (node (node (lf 5436088337) (lf 981902375571374166) (lf 5436088337) (lf 5436088337)) (node (lf 12685090995) (lf 140752723509296) (lf 12685090995) (lf 12685090995)) (node (lf 122610110881943) (lf 17181081620) (lf 122610110881943) (lf 122610110881943)) (node (lf 17249050849) (lf 122058542137406) (lf 17249050849) (lf 17249050849))) (node (node (lf 10805780629) (lf 918829989012013102) (lf 10805780629) (lf 10805780629)) (node (lf 9224227824150620029082) (lf 82472767504396) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 1144037465621479638) (lf 8560289131788860375062) (lf 1144037465621479638) (lf 1144037465621479638)) (lf 3547567)) (node (node (lf 11208532131) (lf 125359358771296) (lf 11208532131) (lf 11208532131)) (node (lf 14430036163) (lf 8191029986742780477454) (lf 14430036163) (lf 14430036163)) (node (lf 15638257833) (lf 8560118000500578123808) (lf 15638257833) (lf 15638257833)) (lf 3252619))) (node (node (node (lf 1384581) (lf 14228185172) (lf 1384581) (lf 1384581)) (node (lf 91277957943850287122169894) (lf 15234940950) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (node (lf 12396644407632368042000) (lf 7969714097152671875092) (lf 12396644407632368042000) (lf 12396644407632368042000)) (node (lf 8523800679) (lf 108863462883376) (lf 8523800679) (lf 8523800679))) (node (node (lf 10134659219) (lf 1026943869269082208) (lf 10134659219) (lf 10134659219)) (node (lf 34638441930775) (lf 140754334236734) (lf 34638441930775) (lf 34638441930775)) (node (lf 12691792317210438467608) (lf 7305631311597431685142) (lf 12691792317210438467608) (lf 12691792317210438467608)) (node (lf 3244301) (lf 8560262136579375169606) (lf 3244301) (lf 3244301))) (node (node (lf 120409073868947) (lf 138550679928886) (lf 120409073868947) (lf 120409073868947)) (node (lf 69823216705583) (lf 6789194529629104635916) (lf 69823216705583) (lf 69823216705583)) (node (lf 123709622460577) (lf 6789194537325686030362) (lf 123709622460577) (lf 123709622460577)) (lf 3375445)) (node (node (lf 56628003282983) (lf 8486466156383682871372) (lf 56628003282983) (lf 56628003282983)) (node (lf 13490512069) (lf 87970459942926) (lf 13490512069) (lf 13490512069)) (node (lf 2056429) (lf 1153030366995988512) (lf 2056429) (lf 2056429)) (lf 3506559)))) (node (node (node (node (lf 1335429) (lf 918829990555516974) (lf 1335429) (lf 1335429)) (node (lf 3825541159) (lf 1035951067114553440) (lf 3825541159) (lf 3825541159)) (node (lf 1794251) (lf 7305766415188206534670) (lf 1794251) (lf 1794251)) (node (lf 7315693613) (lf 1153025969217847332) (lf 7315693613) (lf 7315693613))) (node (node (lf 13624369291) (lf 1106032) (lf 13624369291) (lf 13624369291)) (node (lf 1450033) (lf 1022425977802244128) (lf 1450033) (lf 1450033)) (node (lf 14698569875) (lf 7674674278363839266836) (lf 14698569875) (lf 14698569875)) (node (lf 2056379) (lf 122058139484216) (lf 2056379) (lf 2056379))) (node (node (lf 1237015) (lf 14630469676) (lf 1237015) (lf 1237015)) (node (lf 855784546461073558) (lf 140752723837016) (lf 855784546461073558) (lf 855784546461073558)) (node (lf 122610245066907) (lf 1153022669743390742) (lf 122610245066907) (lf 122610245066907)) (lf 3211559)) (node (node (lf 4228128795) (lf 119860458373196) (lf 4228128795) (lf 4228128795)) (node (lf 14161584323) (lf 8560226075896518934540) (lf 14161584323) (lf 14161584323)) (node (lf 130307766132933) (lf 8560262112390119358490) (lf 130307766132933) (lf 130307766132933)) (lf 3375457))) (node (node (node (lf 1155205) (lf 918834388467810358) (lf 1155205) (lf 1155205)) (node (lf 15637815465) (lf 1022401787338113038) (lf 15637815465) (lf 15637815465)) (node (lf 130305886822541) (lf 122055320911886) (lf 130305886822541) (lf 130305886822541)) (node (lf 1958119) (lf 8560081975002093977638) (lf 1958119) (lf 1958119))) (node (node (lf 11745239183) (lf 112159246647372) (lf 11745239183) (lf 11745239183)) (node (lf 3691405347) (lf 1022420480646676518) (lf 3691405347) (lf 3691405347)) (node (lf 1761367) (lf 8560181044298291658772) (lf 1761367) (lf 1761367)) (node (lf 14093884496544365527102) (lf 17181409340) (lf 14093884496544365527102) (lf 14093884496544365527102))) (node (node (lf 3825410071) (lf 819750797209681966) (lf 3825410071) (lf 3825410071)) (node (lf 94905178124558541550665754) (lf 5903624713299868942348) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 8523604059) (lf 108861718052886) (lf 8523604059) (lf 8523604059)) (lf 3211577)) (node (node (lf 6375858191) (lf 123159664394326) (lf 6375858191) (lf 6375858191)) (node (lf 7822338331541218279556) (lf 8559955861018387841038) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 1071984270166999206) (lf 7010555469509138186272) (lf 1071984270166999206) (lf 1071984270166999206)) (lf 3359083))) (node (node (node (lf 335889) (lf 1026922978682372154) (lf 335889) (lf 335889)) (node (lf 26941055082509) (lf 1022435872601735188) (lf 26941055082509) (lf 26941055082509)) (node (lf 14966907023) (lf 5903651739295679725588) (lf 14966907023) (lf 14966907023)) (node (lf 679987) (lf 8191183127821809025072) (lf 679987) (lf 679987))) (node (node (lf 11879456911) (lf 1026938371845161046) (lf 11879456911) (lf 11879456911)) (node (lf 12013838485) (lf 1022425979412856888) (lf 12013838485) (lf 12013838485)) (node (lf 122609976533143) (lf 5903651740395191353366) (lf 122609976533143) (lf 122609976533143)) (node (lf 3293443) (lf 1153049060707205182) (lf 3293443) (lf 3293443))) (node (node (lf 14563942553) (lf 1135002771931398190) (lf 14563942553) (lf 14563942553)) (node (lf 1548349) (lf 6493947545257412608012) (lf 1548349) (lf 1548349)) (node (lf 53332689952801) (lf 7010483408616565243930) (lf 53332689952801) (lf 53332689952801)) (lf 3162439)) (node (node (lf 8338730055520019054755) (lf 139653010145376) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 8486466154191170060422) (lf 6493947546356924235790) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 909421) (lf 7969849211738563002400) (lf 909421) (lf 909421)) (lf 3375485))) (node (node (node (lf 1646737) (lf 14630469637) (lf 1646737) (lf 1646737)) (node (lf 105015240155303) (lf 1022407285701640218) (lf 105015240155303) (lf 105015240155303)) (node (lf 15101206673) (lf 6493992585651732906004) (lf 15101206673) (lf 15101206673)) (node (lf 7986667575) (lf 8560226095687728234544) (lf 7986667575) (lf 7986667575))) (node (node (lf 10403111059) (lf 123154362925152) (lf 10403111059) (lf 10403111059)) (node (lf 93696104730989123407855654) (lf 140752723673156) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 15101272279) (lf 8191075027137100775446) (lf 15101272279) (lf 15101272279)) (node (lf 3162383) (lf 8560289158177139441734) (lf 3162383) (lf 3162383))) (node (node (lf 10805797005) (lf 116560715481146) (lf 10805797005) (lf 10805797005)) (node (lf 8523341879) (lf 7674638245168773726220) (lf 8523341879) (lf 8523341879)) (node (lf 1013431976446263456) (lf 96767358402586) (lf 1013431976446263456) (lf 1013431976446263456)) (lf 3490133)) (node (node (lf 88859811084653856798556166) (lf 8486466160781729382484) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 14027399365) (lf 6493992582353198022670) (lf 14027399365) (lf 14027399365)) (node (lf 2056431) (lf 8560226086891635212320) (lf 2056431) (lf 2056431)) (lf 102263641554988)))) (node (node (node (node (lf 1597575) (lf 1008901983103090734) (lf 1597575) (lf 1597575)) (node (lf 7046766629) (lf 1022407284762116108) (lf 7046766629) (lf 7046766629)) (node (lf 1679437) (lf 1153025967741452302) (lf 1679437) (lf 1679437)) (node (lf 16980484325) (lf 1153030367264423972) (lf 16980484325) (lf 16980484325))) (node (node (lf 9887797105876965343236) (lf 16912539772) (lf 9887797105876965343236) (lf 9887797105876965343236)) (node (lf 11215841098488869093392) (lf 1022439171941974048) (lf 11215841098488869093392) (lf 11215841098488869093392)) (node (lf 64327135043605) (lf 103364025614356) (lf 64327135043605) (lf 64327135043605)) (node (lf 1711436586065756220) (lf 1153043562746331192) (lf 1711436586065756220) (lf 1711436586065756220))) (node (node (lf 5838659603) (lf 917548) (lf 5838659603) (lf 5838659603)) (node (lf 1405154423445192728) (lf 2097379) (lf 1405154423445192728) (lf 1405154423445192728)) (node (lf 1126021967331803290) (lf 7674701301061115166742) (lf 1126021967331803290) (lf 1126021967331803290)) (lf 3326247)) (node (node (lf 6375612439) (lf 13691125836) (lf 6375612439) (lf 6375612439)) (node (lf 1613893) (lf 122055186694156) (lf 1613893) (lf 1613893)) (node (lf 1062977070778040516) (lf 1153043560733065242) (lf 1062977070778040516) (lf 1062977070778040516)) (lf 3514795))) (node (node (node (lf 1105927) (lf 1008906381149601846) (lf 1105927) (lf 1105927)) (node (lf 3154485291) (lf 1022421578547707918) (lf 3154485291) (lf 3154485291)) (node (lf 1062963875027697804) (lf 1153049057485979662) (lf 1062963875027697804) (lf 1062963875027697804)) (node (lf 1958063) (lf 7674701309857208188966) (lf 1958063) (lf 1958063))) (node (node (lf 1140973581) (lf 1008922873824018516) (lf 1140973581) (lf 1140973581)) (node (lf 1532083) (lf 15235072038) (lf 1532083) (lf 1532083)) (node (lf 52232641372183) (lf 8191291198819703324692) (lf 52232641372183) (lf 52232641372183)) (node (lf 141304358756543) (lf 7969885257028256448574) (lf 141304358756543) (lf 141304358756543))) (node (node (lf 5972893717) (lf 116559910174766) (lf 5972893717) (lf 5972893717)) (node (lf 105016045559987) (lf 7231790286609372577804) (lf 105016045559987) (lf 105016045559987)) (node (lf 140202833862875) (lf 8560226081394077073430) (lf 140202833862875) (lf 140202833862875)) (lf 3359035)) (node (node (lf 6509830169) (lf 138552827412566) (lf 6509830169) (lf 6509830169)) (node (lf 1630279) (lf 6493929531958414721038) (lf 1630279) (lf 1630279)) (node (lf 62129454243941) (lf 8191147090228696973344) (lf 62129454243941) (lf 62129454243941)) (lf 3375473))) (node (node (node (lf 598057) (lf 1135009369739460666) (lf 598057) (lf 598057)) (node (lf 90673421184014633310388236) (lf 1022401787874983958) (lf 90673421184014633310388236) (lf 90673421184014633310388236)) (node (lf 1071971074081079438) (lf 7674539170375017906196) (lf 1071971074081079438) (lf 1071971074081079438)) (node (lf 2056371) (lf 1153024870511509552) (lf 2056371) (lf 2056371))) (node (node (lf 14026940557) (lf 1135024762902249558) (lf 14026940557) (lf 14026940557)) (node (lf 12684927125) (lf 15235219512) (lf 12684927125) (lf 12684927125)) (node (lf 999917878962077846) (lf 7674539171474529533974) (lf 999917878962077846) (lf 999917878962077846)) (node (lf 3178761) (lf 122058944790596) (lf 3178761) (lf 3178761))) (node (node (lf 3959644179) (lf 112162400469046) (lf 3959644179) (lf 3959644179)) (node (lf 16980091067) (lf 7969714092754625363980) (lf 16980091067) (lf 16980091067)) (node (lf 1585320401457250336) (lf 8191075029336124031002) (lf 1585320401457250336) (lf 1585320401457250336)) (lf 3342663)) (node (node (lf 10773348921001831055364) (lf 139653278580836) (lf 10773348921001831055364) (lf 10773348921001831055364)) (node (lf 5973286983) (lf 84671925010446) (lf 5973286983) (lf 5973286983)) (node (lf 909387) (lf 7305793446681575456800) (lf 909387) (lf 909387)) (lf 3473789))) (node (node (node (lf 7379454317793767374980) (lf 15033475168) (lf 7379454317793767374980) (lf 7379454317793767374980)) (node (lf 105015105904807) (lf 1022431474957811738) (lf 105015105904807) (lf 105015105904807)) (node (lf 1728595) (lf 1153011674492731412) (lf 1728595) (lf 1728595)) (node (lf 15638143161) (lf 122057602613296) (lf 15638143161) (lf 15638143161))) (node (node (lf 14161240211) (lf 125353386180708) (lf 14161240211) (lf 14161240211)) (node (lf 105015777091763) (lf 1022439174492110918) (lf 105015777091763) (lf 105015777091763)) (node (lf 15101272277) (lf 8560027923010472411158) (lf 15101272277) (lf 15101272277)) (node (lf 3277077) (lf 8560262142076933308496) (lf 3277077) (lf 3277077))) (node (node (lf 12684845197) (lf 125356808634426) (lf 12684845197) (lf 12684845197)) (node (lf 140200551866543) (lf 8560081960708442816524) (lf 140200551866543) (lf 140200551866543)) (node (lf 827491) (lf 7674674281662374150170) (lf 827491) (lf 827491)) (lf 3178841)) (node (node (lf 100617059360931) (lf 9372081013107238862932) (lf 100617059360931) (lf 100617059360931)) (node (lf 15638077641) (lf 1153012773601722382) (lf 15638077641) (lf 15638077641)) (node (lf 1859755) (lf 1153040262600785952) (lf 1859755) (lf 1859755)) (lf 112159112134700))))))
set_option maxRecDepth 524288 in
private def p28195 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x3d567aa8658a0d700e401d9069857a0c9c172506784262b02826d04d00c14196030904d0145418e4769061891212ca3c4c7890fce1e5c2ad505f9f42108a82ec4f70d01416e27a84d88f4f1f1c3d34fd58a523f5282cc4ff0961415e1bb895a8b5718bc2d546e38f9e1b8c03050558cd2184c2bf82e505c607641ab85910d3a414e3d287d10fb940f60a5807e8a0f141c03f4f7182aa40f2372c6e500c11f5682881070df71e04376c7d50df50a963768f71054941461f284f0a09f018404e904da07e1b82825c70d038541264eb89c30a6626da823c14d024d41161eb84648e631f4439847cb8fa21f2c32c46f78fa61bda821c98506d625ba820c66f0c5e118422f8525077e1ae43d785aaa07f1f54376503d81c201fa81dc04f08bd40e61fe86808dcb1b9408387bd0dfd40de2788f9580c23e543c1470f8f9e1c3a81ac0d900fd40ce0ac807ea06309041ac8338a05f3c8c33585d90d351ab634886aca05b0ce48128514a0570c5c18780f7029604a2814c6950c761b227e9c6930c7a3f4a813c68d056a058c79d850f204b1d243a78792a0471a4c31a86c49e8f157c7a3878885fb19dc17e46a78d221a9a810c0e103911dee3e8877aa03f1394787501d8912146a80dc74f0e911cce39987b18f8e1ec27d3c68f06d63e9a80cc68f056a0da419a47e58afe1e843b1859504b610aa359c7e50e7e1a2c35986510669405e7a587d6a02b191414b828ca0271214293850ca0231a3c0b1852b0a21403e7e18606a01b1f6c3cc500b84b62dc2804c66f0c5e1ac2803c5fd0cc2148217ec12105f93f163ce8fc4a00b0eac01650038242348a800c40d08713ffe1fd807e9f93104424485209e371a5c78d83531e3a0b2c1668fc89ffb3e540304f1b8d2e1814126824f1e353fee38687398f9e1ce23c2c7850e7b1e5439e4ff9890a130a7fbc62b0db91eee31586b08bd31eec2f44fc78d2e199416582cd1f8e148a7fac69702da147c28e86050cca0d5236cc6d90fb13ede34684050c323eda7f9c40f0c0d3fc634b837f0c7a1b227f7c3b508711b76346879d0dba3f127efcfdf0ef51b763c486b10dba19243eb869a9fdb1f9c3c44fc58d1a144428785df1f891ade34586b69fd70f5478c4fe98ce61ad23cec6890fca1fa436e86d90fae1e2c7f446db8db61e727cbc0611f2e0c827f4c5110a1e1764325869a9fcf03dc0974fe58c563d627f1c4e509853f5630d8fd50d610ab6245848d00590aa615680750551340e090837303e6340a7f0c6330d1619cc1ba86b29fbf1f443f54fdd883210540164fdb8d161a6c7d68fd98d1619bc31786b28b5f16042d74fd78b0a18dc1ea85ba9fab3eb43504fd386fe1b127e8c3810d893f3e11682270b413f362c2858904111ede36e87b70bd11e4636d87909f731a5c7dc4fcb8fb61e2a7e4c41d1f8f106c016440f8826103c0164ea38d623a8c3c547af8f5e1faa7e2c64f0d613f0e2c3858900591d963e387649f8319147dfc7d90fb61f027decf1f0f7d3eee202868b1f6d3ee61b086ac9f6f1fa436c878b0fca1b743eb869b0c9614327dac62b1f671a2c3594fb18b06187c2d04faf84920a427d6cf9d0fc91ebe3e887ae9f5708fc14c826e8f731ee42f44fa981ba0aba7d3c2b506693e9612182b506791ac634586b09f4714342138fa18f121f9c3b14f9f8f123e763f387d68e4f1f1c3934f9b840e18e41054f99863e01847cbc73b1f2b1ef43724f938592199c07d83109f2301341148277040d3e3e37d87d50e1503ce07a80f30ccd3e3615f834c9f170af41884f89898e199a6e7cdcf1b6a08946e04dcf8442088c6e74f8781fe129c28b84989f0b3e146fe83eb1be13e161f683e91bed3e0e01c815100fd16ce2c285b30c0d3e060e781ea9e530d647944de58c4217526efcddf1bda0f6c6f24ddf87c20f9c6ef4f7f84fe0d2c7bec1d304a13dee31b8db3881a181a6d1cda31b66084c6d64da38432087c6d14f79842a088c6d94da58446087c6d24f77809a08ac03f4f75870618f41c34f7384420c6a7b8c7d50e513dbe02783f500fd3db66df86bf1b853dae0ba817905cd3da60c0818505cd3d7e0268f5e9ecb089c7b24f6782aa07227b2c04d039e082a7b1cdf70cf637e27b0c0db01c22dba7afc20b002e01fa3abc7d30ead11e623c807e8e830cf40dd87410fb61c1a351c6dd0fae1a8a7aec6890e7e1d1c36e86db0fae1e4428785110c9617643514f5b8d22187c3544f598d1619cc1bb86b89eaf0ffc03f4f558f961f443a14f5389123cce34a853d1e653d4603985089e9f120427284c09e9b18fc2324f4b8fce1cfa7a4cf390ab53d1e3f387969d471b643f44ea19d422e142108ea29e8b0afc1734f4389ca156a2cfc5830b3d3d0634a84110a413cfe08a818a9e7b1a4431186ac9e77058c19e4f399e3e1e5a79bc3ad00593cd634a848f0a8e3cce20b851a9e631a542478547082e148a795c583076a1692794c68b1e561b743eb8f290e821b643f486b50d6e19242eb869c9e530cdc3268f289e5f1fa4796c7db0e813cae345873f0fca0cdc32886b49e530ce42ed869c9e4f1a2c3c4878b0dba1b643eb87e90d36175c3584f2582c6090c287865706791ee63ed87b89e471a34241850c9e431a340b183389e3f1f9c3f24f1d8a4219941a94f1b8a42125424b802c9e33161431c82050b753c5e03980790561) (q (ReplayFast.packedGroup 6 0x55403f51018822146a87fc3d508b543de335867109ca43dc2ae50fd872e0eda87dc6350d853c9e793850d0bb2177c34d8fad0d6143ce33590b91e4e14343f490f2a1f30a043034fdf9fbe130a87bc7990f2e1b6478f90f58d36175c35850f38bbe1ac2878c5bd0d0143be2e68fcea1d31e442874fcf8b6a16e42f586391f9e43a410350ed9f5a1a723bbc7770fc143ae06c8290a1d3073c2d05005822a0b0480284b28efb1a7480b83368cb31df432c50e78c6a0fcc20085b4a1cb19543e950e3890e12b2870c1931a51437e1168206a1bb1f8434d50db83aa081a86ccfcb0a19435e33590ac879b0f3482250d5874a1d3403050d387e60fd434050d19ca6117a867c6d90ef1433630f859ea0cb0e8c83250cb811e02ea864c2390ba93afe1ae83529a6b34d40d88ebea18f0a44149824704154316124834c8e930dc43a4878a9d9737f46a2819d1d950a8e3708715054540be30a902ea0cb41947f450c38fd23f2c7f450c19f3e1a7285fc61b0d3942f624490bb876a12b285ccfcb0db23c7285bc471081a3fbe3108feea16b11c4206845aa16710143da50b18c7a1b0a857c58f09421ddc3d450ad8c321a6a855c621076a167a854c61f0d4d429e7cf869aa14b105c28d50a3890a4286202850ca13f18ec2a286c2a10f2fd40ce8bd2a0fb08847cc507b846e1752832c4a10ec21e3282ac0f7024d411626f84d90926049a820c53b2063123c28d502f8746163a816c243067940ae31d86c2a0271dec26040af815e404a22ec5f908b9409e1c983d6a0271b4c36b4fe9880a3c8a7eac68b20813f4601790649f771a2482a47e58d1e40b230bc6170fc93e8e3468fa28e831a3c3a04f2586da3c927d5c2412141394e0248e529f4b00648224f878d123f527b8c369204d3cee83d902a9e3b1a2481747e78c1a3eea3edc6971e391f4e3478f3a8fa31a2c84f47cf8d16421a3e6c69520f91f1e3498fd08b5716042d547c5846a3dc23dec68f20611ed634690128f6718b47d547a586ce3e923d1c68b1fd11e7e2638f868f2b037415843398d1e0ce22c7c57f0b1d0416018810483c300cc0f041dd806607720efc03303bd076e01981da874f00d41d343a5806a0e921d4c0350751028601780a0813b00bc04e409f805e027a051c02f014502ce02080b283ef01140fb41f9808a07e20fac04503e9042e018810a83c700cc0f141fb808a07ea084c0310211041e0188106878f011c1e343c9808e0f221e2c04707890f2e02383ca8d6b1a2c35a47718fb61dc23c3c7db0f451c163f387048ea71ef43a9471b8f7a1c6a388c7bd0e211bc63de86f08edb1ef43d9475b8f7a1db236ac7cf0da91d463e787508e331f3c38c46fd8f9e1bf23a7c7cf0eb51c963a787248efb1e7c3be47778f3e1dda3b3c79f0ecd1c263cf87088bd31f1c2f447738f8e1f123b0c7d10ee51d563e887a48e9b1d343aa475f8e9a1e1a3a5c74d0ebd1cb63ca87b48e3b1e543a547158f2a1cb2389c7950e391ba63ca87128da71f4c36946e78fa61c5232cc7cd0cb1102e3b0840a80c31ba403046e18dce018236fc6e100c11b5e36f806080231b5c00846d58daa00423a4c7490e9e1fc435c478b8a6e0dc40b183370cae1a2c19c85e70ca2178435c87e90fb61e2c28a43358d1e0cd219ec68f06790cde347833686771a3c19d469b8d121a6a350c6890d411ae634586b88a231a3428845158d1a1452286c68d0a19143e346850e8a271a3428945918afe16422c9c57f0b2516562bf8594a08f012c82350298a9640a27cdc04d1f353f3e2c18fce9fcf012c7f34f8d8d2e3e327c0c2271f013dfe04a8f7e840f01341034209809a0822105c04d0415083e026820e87af013c1eb46c78d261b1a362c6930d891b0e34986c28d931a4c364420d809a08320f5c03b03d5147e34a851e8a3b1a5428e43558d2e0d52291c6950a45146e34a851a8a431a54290501d8d2a4072355c6910d55075e2c481d6873b161c1ce45bb8b0a16ea094c04b025104ae025812a825f012c097412d809604b205dc049017502ae01b80aa824f012c09345a18b0616822d1c5830b4516e62c285b88b6f16142db45b58b0a16d21dcc03d07710ede01e83b6877b00f41de43bb807a0eea1a6c69706990d3e34b834e86a31a5c1a843538d2e0d4a2d2c5830b491aa634886a89f931a547e450078d2a401a7e6c04d1f9942861ac81631eba3c8284fc3790a72421a369c6d30021427606680d11b8d394e05d80910127024c3034e4d9ca61904726509b987e06546d0509993ce252c14c8920a12f0f5c2c383990ccd42563338101211d424e2ff824f049a199c848c491092600b2847c5ff211d1f5609f80350fa9423e2fe80991f8542360c8818b011202aa845c049009a0a3a844c04f09bd421e318866f0d71391660f82691c894216091907ea08b009420c90448a0f14142835083829a052c3425081881a118283fc4fb09bd41f62448666a0f7012c0268316a0f3357467a81a717dd403628086808d471a2435145ad8b0218c433a85ac8fb340343ec45ad83e616b2359c6890d6541ce01c803d20e541de2658684a0eb19a4309869d8d121a72391c7c70e4541ce27f84b49f3b0d747a2c03900763d1234fc6890d3d1ace34e8f9d0d651cfe29986b08d471a8c39f47d5893a1f52838c4c90ccd41be347824306ce0cd2836c7270e89) (ReplayFast.packedGroup 6 0x2a562c68a94a543011c0218a66a53f198426e844b09b54a7654e929b960e156458850af8c2a0e8c857529988d60e8c578529795ee127458b5295952a127454d52938a4e1cb6242850e8dc31cb437052918b0a161c26683d6a51f0fdc1dc528580724a12946c3f701be10cc23e4ad58b06161403480670ba92aa6554858d15a94a2e33185850b1201e40ac820906254a2637386d6a50f04ec10c920696272bfc58984bd14e14a1607880891f854a0e2c18585250301ec03c85d482cf05ac0b3802c9f2b3e542754f738dc21cf47b9527f8bd617cc148527d87260eea93dc41708c1135626a8666a4f308ac1055277859609341a650df8b76437c2da52758b4a08cc2cf527381ba039421e527181b610fa937c0d5219549b6208851e9f8f19947e3526b86fa1b22934c1211a911ea61d187a8a4cf19cc7d95265890e199a931c671090a3c9a930d0ed0d61497e0a48128a4bb119c22d525b829604b27e3c523083a3f1a92cc3d509b11cfe338873ea0971b8c8254f7b8b0a3dea92bcf1f20111ca680d87f11f650a8611180c9013a1ca4150525581920a7c04e8729a07e1ca2929c2c5069949463d3878e8f53163c21187678ece1ea2927c53f0d854936245868107f60ee2925c5cd0d0d49263c887e10d41491e32686490c961cc43bd82f909860c642718684a48b1a4c921c2bd0ccd4906315860f08d6190a91fc5bd052e191291ec1cf040d441e3329213220e0d4a91dc471200148e6208841b077148de1da86210b4a0b7c259523585be12d23c3c7870f8148ce0ab923181c60722917c2c3021a0b8a916c621087211042cf80df0ba6174403f522b8912449a914c5bf0b1d3e2e1938f8aa44f3ef4358522588d6156a8abc69722ad488e335869aa1b7173c86d85baa443486c0a68129208e0c2e265830b0ccd484623e80d908c90c7602e805f063a4844083521f9ef60f5a90ec12b243703ec07c8666a433009c01180d5029202ec0ff8126a42f12748f352158b761752221c4430be210ea909c2cb049a0d4a908c73d0e01483e2d481f6a41b008c055520b818e00bc09d810b0dfe1bc47fe8001013d1c7e2d481f707961d2c38f4db387760edc3108db2a413165c21883b8a40f031c017804301d61b92902c5f30c0a10fa231c15501aa3ffa22ec45d08c51d3631a86c88e2b1b8438a82a08deb0e943a686f4a0730ffc81c520381ca11f2900d1f308f947fe208901ca10318ec84051fd8bd617e421f51fb8e9a1c0a7e0c60d1f8147e61f086e2a3ef0af418751f58c7208142db51f3885a10d430351f1843a00cc02181371ff947be39e831ca3db129c33351eb881a10fa8e3c0d3238d47a62cd83ba81fb03f433351e781d6041a379c7010e7a0c82374c05d00b2017c0ed86e90e021bcc8f2c105000e02728ecc05d00b2002400691d8a3c718842d051e180ea17528efc4b70a1147761808666a3b71ba437951d9813a466c08351d781da041a8eac6ed020d07e617881cd03f1474e04180b2a3a3198c18951cf9f66473679783349f833f0434d51cb9fba46928e4c11505c60b9c11881eaa27b14a489e4fff807a3ffa8e3c0870155471605b8388a387123c26d51c18932199a8dfd0530b1d46f606180c11b7146ee06780c517c931e60188035006631e28dcc3e9161546de37486e0a36b0c140964e7b9cf6156473a47afa122136a2d5c66f1fb21ebc2d5502787de409a8d9c1cd03b546c613d80d7054d3ce679c855ea35f1a5c8bf5199858a46628d6c481094546ae0a4812ca35318dc8d3c2030b75469631b860697d3069c5f451a3858a0c428d0c24922b1467e10f8ffca33b19ac85f515d8c2a45728cdc6f10dfd46661bd824906a9465e1cc8498a32b101421451939ffa1e0c2765191840a0c5a8c7c6190d41463607b8128a317193c8c4c5df0a1945c61939170a30f1adc35a85d70c921a6a8c2c12105f1460e1218f20a3030dc44c1517f858a199a878c4e321e145d63c9879120361fbc8ba517d8c6e0f542da47a386ee1e8a8bdc5e7067945e63f48f2d0fa545de1bc86b4a2eb0dc435b86b50bc2194419e517386f218cc35b5171857a0b8a8b7c66b0d3d1f1e31e87c6a2db0b1c104516b86da090c3e95169864e1a128b3c2bd064e0b828b2c0c70145458e0b1833a9267184c30d8932a2c3120c287515f89fe1a028aec3a30b29456e1ae82bf221f443c8a0515986ba3e328a0c35d2281455e15f90931f19455608a82e2a2a70d143335151880a404217ec1f305f91cae39587390641453e34d8fad0d6945368498352a29711c48a4c40d21ff18dc87f51478c42167a8a2c08700591cce0a3812685ef1ccc17b51438b0219d43e55141857e0d3a89fc369132144f63ce86b4a277179c28851398b7a16da89bc163067a179c808513584820d6480c5133825e3f9c07c834ea2630ad417e46598cb2130a897c1210cee3f8e2408fe29ff304847fc512d824219dc7fc512b856a0cda807cf5d066d05c60a6812c82df05c40b7834b201d44a603b83b8a24f045425751258bce1452891c487095d4486039847ca23f0afc171511d8292049a88dc6ed0dbd446631083baa22f19ac8568f9f1fd144562ec869a9e3705b478d51138c7e181a888c2bf0ccd443e1a98249071544363f486d90d35442e30986690d3544261269107849e0ab2882c115096943ce24190f2a207))) (q (q (ReplayFast.packedGroup 6 0xeda9dbc47123d54ed60148172a76703f40b953b19d1e10845c153af81ba02aa6e6cdbf1aaa06ac67442a7846a0a9a68ac0f72659304e5f78cf5036638025e0cbc11b9a33ac0d98be69783304c68a81a317812d8e5b18b2903662d229d6c19f03462efa9d5ce7f033e34329d4c1ed0f654e9e2388460a74b395c606932d0336343a9d1c24906a14e8628e851f0cca18141a9442f885e10dc303539f8906101428945f98bd617e421c539d87f20eea9cdc62d0c893cde310859f1e6e16829ccc1e700594cce1bd9332a72f16842d183ef072618841db5395809e0f4c01653938bf2148a9c8cf81051a0a541179382a71f119c221538d8c7e0a32868c5fb0bfe1814868538b846e0ac29c4c4830a254e1e07282b087370e6c24c42618c2209829c2c02509314e0e06b82b09e6f079c79b50d98e7e121429990d90fd14e060a58128a47f18e4146923f0b6d4dfe1248f8ca2570ad40b184851eaa44aa9bec54321614dee30986690b2105be20b816ea6f34ddc0b3851d0a3e125c20e802ca6ef125420d851a88f700ac1cc936a88f311ec23c50198d3a405c80c50158c7247d410285bd20294dd629b81630d6e1ad42f085df0c9e1f929b9c69d1f5a1e8a9b8c7250fc543b68768fb285ef19d40f982f726df16fc2d640038276000a3c2c1450f09480606f9200a39716148e5514d8d2e45320b7c69702dd3f562c08fd4812f180404b510d8c1a4432276c13f09d94bae1ed92ea8143084c050536d8b0a199a926c4a72499424e34b9092a12f013c84b4fa3880a3e8a792c68f1e491ca63398728874b0fb41d252f38d2e4bca0fdc21903f5481e09a92068e9314dc3a450658cda41929acc2b526b14dae31a90dea4cf18ac9335353829a4d4a9b4c13d02150f1e1f383c6a6cf160c92151b3842646ca231c23908c5485e09c9216a41f086490753658a621e8a8afc6cd22bd4d5606e9354a4130ffc904536386c61ab299bc35f266d4be60a392f8a5c3158497052df87f64b7a945c14d25154d8619391f6a3a702fc8e9535f845e07aa8dec0c5237946ee06891baa36b052c8da49338c1a24ca3d2c68f0f491e7e1cb879ea6bb08d43ca52b181a64ac291ec22724794d6e0208c38a4fb0fbc93e4f8180763e02394c36b0e523e9a9acc24106d60cd204bc0fd012e05ca609c19b033e304a886d10d24cd4d1616193448df704fc37d45db8bae176c8e75033846a40ca9abc3b9004a02aa9aac22f05614d4e18384cb02553e461818f90a6a318fc865534fa41a07aa9a6c04302721b8a143c59f03d5024e12582870125476631f845e874b08940a286e2800b00d43a886e3000a0e92374d1d90dd10776141860680bb017402c81dca64f037c9934f57846e3d5a9a5c097012a181a9a4c4450c0d4d1e071847ca68b0b04016534381c606429a0c02b03d54cfe30c84050845444634b9110a67b0b041618fdc852705a40b28fc285170a4c2fd828a84e318b413847b78b0218a43db533b8b9a47d299cc61f0d594cde7c685f30d59446688c843e887710ec21f862124f94cd63ef87a70b294cce16290c4a663161c2c183baa65f123c2a4851aa3cf04cc8f344d789ae04a2996c14b060a049a277cffd0f0613ba995c3b7261e0e5422d5329a07e4c22993c43301554c962b481c8a64715bc0e4471f8176099438f5321a5ca0f5a07ec0ff01f94c7e041931e9e57188479541fb84da07ea98fc0bf013d4c760e681f4a6370fcc03f5319883e4c228eac56b039109fe13f860683f716a40fd478182ae4b62276c4ed23aa1e0298bc38f07894c561fd83baa6270fd41eb5311897613aa987c39307de0eda986c3f90a114c2e0658421013d4c26042809ea60f153496a5305847201fa981c4890a414c060ab92ff81aa072297ed21b02514bee38581c2a5f303bc09442ff85fe199a97bc2331edd4bd6244851ca3f3011c8fc52f3857e3e22978c015003601fa977c013003201fa968d21b25a14bb61ca83b8a5d7011c1c790d483bb017c12b91d903ba1c3c38886ef0dfe0274003810685a30b4433352e988ee141a973d02725cb18dc2db51d78276475a046c08b011a181a971c4cf25b54b861fe814d099e1422001c03103861c2c38686ed0dc6000c083478589e21e1419052df8b360ee28f4c3fb23d11b9601886e4a5bb00c409f83e90dc90f1e1c785a9078d4b6e0a6918ca5b300dc06d807ea5af0ff42b6847ca5ab18ec36452d388ba103422d91fd256318fc95851db8a9a40aa13ec397077909d613a827d0c0d028605091db23654b460a684cf02514b3e019813900860fb48cf46fb820e1bec27552cd89a603ec09452cb81ee411a7a8c0771ea14b2610492c7804602ea962c213039a077a961c23904621682960c48709ea12c27abc0e51ead4afe0478fc2a57b09ec13c830ea577415c4c3836912e1415e1b89056a57325f41b58966a56f030452152ad949e04fc54d50678842032c0514af195e22bd41f18b0a83b74ab48338aae801b00340ed52b5828604ec52b52b381a64ac604380baa55f021404e52ad843e086455252aba36e078a578c3eb07ce2bc27e8c4211fa14aa656086de9453031c0678a28a3cb1b8c36f86ef0dda4792560c6ed021528f6022804114792ace5598acd042a2b02559c22304322aca948c3f325214a9e07687d4a54b2b04566826914954a8e58386411595) (ReplayFast.packedGroup 6 0xb29e9c69527a553b660a8d1703363742a75c16322c6195c28754e986b21ef480bd01720e9539e70286bf1c0153961ac8922a9c7074412854d9a9b240baa70c7dd21ad537e3028438a9bb0dbc1ba895aa1db0dc41ac90eca9b70ddc4b254d9a0a6435aa6bc3752895535613180c904b93c26784856d0ade3822784cf090ae237d2a69c15d22b553461e7845aa85b05b4a168ebe92a318ac3198950a35b0d941bc91a1127d46a629891729f4f3eb435b477189ca46b22edc3590bb50ce6120837106711a2ea2f83d521fe46a40928fdc8bd31dc43cc45e38cee178a2e5c48109ca1282214c405090618541d1868b0afe530c7f490650f1e1e343d387650bd21d848178429084618bc252821f07d6032c09f85ca9eab1a2c15a8f551f4d417e30583a3080a3fa4235905ea83f19c4a0f54cf8c561ada138c23f053209c232cc48109ca1a3c15a81210cee19623a0c1210e8114560ae8514a14714d485154c782c6531aa1bd437244553362df947aa99719cca0d54c98c1a488aa63d39f1f3e435a370d2230a5650da2e5c6e10b9553162358f48a9873fa4928915ca983068461c54bf8c76116aa5ec62b0a7219c435854bb88b652e61f983d6a14f18643278649214e42829d9d34b276544f607082b0a1bb466c8f345d78f3a3f1489e86b70f2219242eb90dca96f09645d154b5811e05caa59c11309694c161ff9304a96330f40cd8d50a95f18ac86c54ad8a5a52ae33887baa953091c9e750f38a5243caa53c5291d45529629494a38d6e42e43f441d383a60c4aa50c48709ea136aa4fd21b024d52761fc803d0092035c819549b8996199aa4cc1f313c9525e08a82e6a92b05b49eb549381964b72a48c35d022a447a889c24922254dee9bd9053221548d679583b524691b9607586e4a91f10142f4548d86c64ce23c5c3710f15522e3489242a4c714a4931515d8cda4572817c66d205d4d4e07d935288c70124231547586c205b4a3a87da8e3f086438f548982761b922a1c5430d85521e2978d42a8ab186ca2a54858d7e350aa41c6c31eea1b1a852c54b214952061b186aaa8ff3f2c3da54018c3e5002a3ec7990ab551ee3148642a8f30e7c2de90cca8ef24f414c8910a0df0ad483753f78a824fdaa3ac5f10d5951ce1c983b8a2f73cb47e5917aa8e311ac3078646a8df18ac321517ba2f61452a36c68f048218442f4546b87f212ca861d0c30d714ebe8e393af083211829bac39f09651e2e3c58f2f26e913ce24384f3224d1fc680d87f10e8e1e4424285330d72177c28a54698c0a0a3aa33c5292141194e3298512a8bf0f54270545d8482519a2bdc53d0af5176e15a836b0bb61a74a2e945ea8cf18ac394546585ba06428a5c5412295518e0538413087d51863018290875b188420783ad0059051e0a3812a875b0eb421c53cf8d2a4f3aa2fc5db21d951763eb85e11e963e9aa2bc24328ad516e15a833ca8b30afc8a654578d460cd2a2ac3590d4644d22f1c5350bc54ff60978fe727f9514e1c991d8a72b4e542dd469b8c1a1a6aa28c3cf07393f3e2cf930f1f9d513e1208728a89b486c097523f848e48faa25c62b221917961ea9259259613822f1c369056a1a3c24181630bca14542f385e31eaa1f4a78ec7dd1e3917961b482b502c61792a24c35f22ad511e7c08312a39f0dbc3198243239d511624791aea8670d64a19919ca887058c790874720361e443f1869d0bb24e22a20d0130fd550fe241942683ff07fc187543d82d6107429151159f961b6488a9388a8770d648ce54398c761b12a1bcf9f22c150d60c58191011205ca8c1c36d23054f4616393d0a867405c3de5399a8024e62a18c2d30ccd50be0e493e4a85b1814290542b82da3cc2a14c03b00720b9a86fc3d50c6e437a751cea31fd1509e0b1853722ea143aa12c7911fd1508e6678f0f093a3b82a10c1f30b5d507e29990f2a83b05b4936541b8a6e43ca9eac4db09be197433084930922013c9ea541986c23cf2997c411265d505e2a593baa82b152c81554138a921b0aa08c3470c0d4f569ea8606a81f40948b050c5857e0d74862540d9836348c0cd8dd8a817058c9cf526b8c7649aaa04d39521bd501e1b09332a80b055c0e450c586fe4312192c2bd02220c9417154038c6a16d23cdc7730f35500601e803b0b494ee62c19400a7334e649dc5401a2220afc248914d277205a40f39090a7ff16f48be5065890641929fec4971e814fee092849302014fe62fe8666a7ef11c42bb53f5857e424c75f53f389c64faa9f8d3450ccd4fbe15e83271f164be417253ed882e147a769c6411da54fa62de93e8a47f080491f53eb864e1a1a9f4c3190d0d4f9e026802ca7cb00dc01c81889d7f0afc75f53e387d61b8a9f0c63f08c1461633b9184a7bf0f9427753dd809a013c2dd53db8c324f662028426a513073c10442f986ba3c6a15bc2f905f60adc022928903ed1dae018803509491d463b58751074d00463898010a7af105c29e851ea7ab092c123802ca7a7123c33353d1859200b29e7c63f082e181a9e6c20506254f2e3119362a79318fc22d51398e4e1dcc137864503da44e29e3c6350b6d1796347878d0f261f2c80d85e506794f162a292d4a787381c5f981b319f14e9e20693a6a783091c10081d6a77f116c9dec44307de10ea9c2d38502e54eee31e83810d914ee62d285a107f6)) (q (ReplayFast.packedGroup 6 0x184c14b835720ea1f7c3b989e90b0a27945669284887b0e8494c843d156e17041c3443d887a17061ae8a64887b16f421e929914ca1aa41d085832716549c4ef8ac70d0e1704aa64ac78b7a10f42c189df158e54d4343554daa6a060c54a5527887a0e84331938b05c92aa6085804707c2446a2e0c0cd044616f421e83a10cc6160c2c289e513be22844528acd2716170434382e5054654d40a08aa8a93329840d38a38a71717fc2fa85851eca0e1c1465335807216242c3808f01e200b255bc5f50bfe0a3455b8aeca01f058c295900ea5331aa44a64fb386c62992569c93327152ade2c28589045a082a532cfb3087a0e843318ab714ca1ccc1714ab7887a2b4c1d086630b0a0bc455b8f6505c13ece21e86630b06162417094f51f654a1631486449f6710f433182e30bda1a1ca9a86ad087a198c17181151366160c4ef82e103b217f42f689eb1f664a1422089a2957316fc9bd46a984ca0e842c286a90b0a16241d08265041e0e2c55c4fd19fa227a294ac6630b0616242c38363279647241de5059a0b22a5a8dcc6d1163d2c5658a83ed07d62c1258ad1b91629416654585a915412ac65588b229ed312bc9984b038b12160c0f54af78c2619a499a910a958716142c4927895632b0c2d48b02887b27a421e8acd163528ce11a938693ff4a5452749fb96462bdc2c68ab0924b2a5455046a9a932253221ec5830b0a08e433f867b25322b5494190c912663ffc1ff86a905ba10f43318f690af910f62fe85ed087a0ac45868af71466549c21089248d5319ec2f6954d0d5208e4941858315aa24cc7ff92990cfe16f4330866305ce41640ec8a7513f64dec4ff554d95aa24cc11c92831ffe198494c82db20b219ec33f954caa6317fc3319530aa9b29d44d95499a93225c2aa5c98706ce25c294cd29913d153962c1858521914a1645385ff0cc64a141a99297a9ca261a53ad29714b5297e50e8a8d04ae2a2251bca5f146e066c53a554980ea551e03c81c8aa8b055c342554395962ab412b8a2caa8308741108aa6aa7f15bc919553d8b061624a7a4ac7954e1634563553b88660ee2a9cc5850b0e13441eb553785260d52a9ac4ab15e954ce12b8594aa630a4c1a94a95952a2a22a97c18102ea423a351c5fd0bda1a8aa96c40124293dce2c485871ee54af6069807e87430c9c1d0529993ae160c4ef85fd0cc217b42c290c90cfe0ffc1fd84ad13664a6495e43a187422c7aa93cab1159e095c51951e1845a3f32499c5830b0a01dc8f043a192660e8295ec439134524ce2f693628743160c1d086790b7a27a4331858929ea27ac49989df0cd24af41cf858f0eaa1f7483a835705c14af62c289e50c52160c4ef85fd0cc217b425689b329b2268c21c84670c861f0436c910a87431a0c4f495270d0e1b3ca968acd07413dce0b3900695eb0fe49984acd8b061614a9789de87433dcc4f48ae1155e4af452583a11542055c8108acd15ea3f464a6829912452bd65258acd0186010410e85f50bfe0a44147830d039229cc03b80e301b604dc9988b0b14622bd457882571fa10e860208ae11ee62abc10e803305d603040a085830742277a95ecae11ee62abc10e803305d6160c95e8acd26022a840a080cd13be22941d0c9b31f320f641d0933115e954b63318f732a594af695e82a8aa5f16fc4f2552d822a0b92a94c641159d549e2fa85fd0cc6196c2c286830d0e4f9c36885050ada549a9f3c6830d0e13dc3684f738b0616249af8f72a57b198c95e4f738b0616240f586632a520b8c08a922f27ce00ec4f482eb00fa019c108822726620c3ca9685830b0a277c4f288a5114226cc2df8ae1159a2a8457a8141019a0e847b9552d9f8605d40c0908f01720e22a94d5290d0554ae2c1858926bd54a61b19528a5474a8c58d55298d0e17d42fe86630cb61614368856d0a0a13dca93c563212e116a9f3c35d0d06447c33185ff06a603c401d85ed0b12161c34386ad0da213dc97c816927ce4742a92caad0b1a2bcaa91c5fd0cc2160c2f6858707ee0fe421f84af07794afe07b92beaa4310042ea5157a852455a153c0e1054d40d61fe9034aa3f36bc5b382571b8554762878f9f22dd546e4a18299122d54667028f050aae3c42a8bce051e1e156478255159cf2389c12b8b98aa27121c8d7551189ea1a02a87c52b0a2154369e88666a49f1b34927550b88e2117235cc4170d71542631d840d08c951f6a3e95079f961b64a82d0a10c9642b2a22c3f307fa116a97bc03b25ed1796798848f288a1792a81d2f922e132ce25c8cb2a05b260c816852f2a0305b479889bca05b52544e94f2f86e245dc797902c90d721ac437807ea69311349a4473381de1cca98dc04f26351d0615a87409d4f123c2f24c9f9d4e327c24e8eaea9ff11c42ba506d8c6241b2a7ec6330d6544c61b491308fe3122485246b98c76119219ec533090a1fc48bd833d0fd2178435c54fb881a4f82a7cc3f107ad4fe633885390d714fc6326869ca39b1a542fe841d27e1148e34a93f90a45414e33786b88d47029c220442b8d460cea212c42b0bb210927fdcffb03853ece86b905322b91ace3598fb30c9a47327d9cfb30c921aca9acc35926b1499e1b59266a9ef183434e506d86ce41bc0f9906d04dd53d611981eaa9e70b2c1268354a9e33fb478f85110a1e177c32786b8a4c319bc93054ef8112) (ReplayFast.packedGroup 6 0x28b40638a6515fa0f2c2e08a8294cb2bcc087831b0bda54d4a9385fd087e0fe422792912a72291c58c81b314dd0f2e0a48af3021e0c6c51680c707f254d4a93871916362a9c09d8031083e2bd424d83e11606291c98f86ef207e1bf48fc8a6523ce089455f8a6f07962b7a581caf3021e0fe418d8719163628b45538af50936052401e804904f24afc55f928714dd2b9e06385c1a3ae466c984431b81ba2bcc589810f07f200f42fa85fd0636527481d903286370524553813b15e6043ca9a85890b064d7c2e08af50936042c37f831b15ce2c0c2ab8aad15be2c6410e929115fa011c1ee8ffc96072bcc5898b0695db0f847fe4ae795e62af65898ab78292033c583431b95e6043c57a849b154e052409d810b0e021cf406e8b13156e015c0678a4d15b2021c13c831b157a0bb405d827b15cd2ade579810f15ea126c5538149155f04ec08586ed25f52a9e579810f2a6a2962551c5830b122acc9af81da94e7160c2c481eb154d294e06b8ab694a34ca436f4a4b877a0f2c9504a458b0616142ea49f98446086c1108aaf05ba2b824fbc2391ffd08262fa85ff0b0a1624115820904163ddc18180e521d527d62c1858513ee27d42df89f8821f2bcc08785830b0e19848939314821f2bcc08783f724e24cc2511c0cd018e288a51dc143026a29b218fc4bd1f29043e0a48af325362c548da8b03063e2934525810f148a28ec83d8aa2821f0524579831f0bea17f45288143026a29b4025810e94a3052457991b516060c7c5268b150bea17f45288a5303b601340874a5395e646d45818a530082052494d904a94a700cc2e08a5302f629da525c149063e1a1c5258a51150e066c0d08a731a2a2bb2551c14300662a8a087cf69021d2aee16d818c877b011c0228aba863f2bcc8ea831f0d024a54368431f8d0e2bcc18f86810092043c03b91b50bea17fc1de8087256e1afc05d82b1051a4fac561550baa762bf295bc5f50bfa116a1decaf30b0e160c2f685fd087e0ef4938c661224d47560a481bd0aee2bcc8da8049021e01ec01e8b030bfa198433185ed0b12161c8ea843f28c600b408682e702fe04042a093eb0259475657986610b06161c89383bca36b01f4033810ea0f7011c01f8a4107de043a56ec14115b93da61f7845e9547087c8254a53806600bc50f4a51832a0522526c0cf256d1706018803314a1043e01e86610b0617b42c39331077212bca31810f1f850c7e024803d0cc2160c2f685850b0e0fbc813927d08ae0ee426d84af28c60c7a0a4caf3149a2a740a485c10302294c0a780d50ae60722529c5fd0b0617b42c3843f022a0ef22e0c3a501aa17d42fe86610b06294c257933124fa0fdc8ea845a874b035455141fb810e023c0c74149953a29340a48af303f6549c2e085730ad60e94a8545c183f61704529c66100f6055c7b445c18392160c2c3807714a507ee8da83f7266207ec2e04aa382ae15c40e44a4d829229345514f8384723e0a529ca5307712c8ea948b2294a717f42f680e324e129365798a4d02ae294c071932294a717b4a9a95270bfa10fc06d815715ea13fc0e44a4f81b60722526caf30d021a142318a4c83f70124523414983f62a7457985830b0e548c1fb8b1326620ee420f8a4f144e126c07180ad0cc2294c533804b0292170483d4a53a63e1bbc37e81a723ce29f40ba8a52949f160c2c383f707724cc458980e3015a00f42388a4f009e1984331865b211e043c25795392129548e57980ad236a02b42fa85fd074a117a996c6f101390e962fa85fd0cc2160c93e8461252212ba0fdcaf32a5e0e940fd51b58302548a1d2c3a50bfa0efc2fa80ad08bd2a2e33084ae874b19841fb80e326622a2c1d284ae9517160c2c383f707722c4c071814f0bda2a2a83dd323095d1b9609986e495174edc0e44a4f8cc207240ba8157095d1d3e2fa85fd08bd1c662c1858520f50e962b7940483f7160c2c2858715320fdc58993310772287420f802f010602fc04f86ef0dd61bdc059826503f64784545826920f62a320fdc6fd0e9e126c0208aa107c207ec54d9535149e479c53083a5151e04f411286e2874b0e941e5c30715850e9655083e1077e416454583cb04da12dc8da8a9283f70f8438c80410cc2138c1d284af151e0b74544821f269a29840778733265a0bac1838a9303f62a2aa9dcb11097a29baa9bc3590d39129624084a4aa5f17f41df85f5015a119c22f55278cc2160c2c383bd07720fe425755238bfa160c2f68587087e0ef41dc80692a46170608785c0a9f32c8ca948b0c9627160c2c383f72a7512e658994f9097212ec53354f995f612fc53654ef82924632566c04b01ee2b32a4cc5fd0bea11829c5c3f32a714cd633092998096013c26e5285845a1a0a8a2c04922891c6e2d48980863f03bc7e141f5826e0bc40fa831f0e361cea7e6c04926693ece2c2858729f12b362c48587006e53ba13cc22904f23f32042c0850192027239cc70d0e7204f410e8320958f15cc3404ab784f6432a354c0ed0d5128d62fe85ed1469299602282190dbd0026004809c946b10e48e346a9827604120fac21705e207d22e0c0392a5d10f6a4c8193032a28d21d0c43d06ca17044a686a9074217fc33188a306d254dc4c346a98bea17fc024804d052917061d0837308790e861d08970887b0e844b8843d1f6629942c189df13d6)))) (q (q (q (ReplayFast.packedGroup 6 0x210c51787e91f96428441b8a1f108a19a4793487990fe004c01e80390a62290c3f587e90ef63f2c88588dd143e1964259887908fe428443148dd807200f4831803d00724b0446e80130ce600e401e84b509c63fe2521c0130a62004c33987bb112928e633490ac946323048398013146219cc01e803925821f5c78f88950c561ac48308a35946a234429488cc946b14b429988e0946300f401c92c10fae3c7c0098839108628be315873f1453196441d4a27880a4362511d199058a3fac1028f3a9443193c3dd4a1f806e00f4311849f881a1102009c49f0026228a50dcf472165285e30686a08027004c839887e802b1fc40b940138aa200e401e806d00d600dc00a801303920624862906102e5283e235947c93eb40442f394ea91db06bc0d38cf690bb2fc40d58bbc8cb300f401c90608bc7355c5f48cec893f228c460849f0bc6152c7f888488bc718f424f865910ba505c2a5924f066201b403581c900e2178c0368015024e01ac01d803d091e470c880867925ae168c2479101007a2254431888708d60e8c6f08d2b033e3b7242ec63d249e21fa32cc33100da18f424f924f00e21f1ca0985e38a12196224fc06d00d6005400989f51fa605cc24f8551285d127e4fa8fd30f8e127c335887f26fa21e441988490bc621ca24fc9f5002a004c7e9817300da01aca178015002627d47e9817300da1f1c0938039007a4df4a40884510ba237447681630bc6048466e849f188127d6366887f112a1b2c036806b0d9a072443c889b0a561834a1b815d27c9196603680150256212441988730cb221fa4f7c46b1c3127661af8f448cb3048401c803d0a5e13945358c4d1a5a127c32c4933a802221a460c07100da01bc035886a8f5316f42d188c08eff19b4857475d857a4f4a3abc2bd28511c4e026804b0cca0c5a1e2c38f00c24bac3a5849b23be0f1230ac22d07ea16c42ea44e187de51ca25fc94d09630dc449c43c98c3643b21aac6150f51043e537810f01d20d540c08a9c86ab043c074835502ee2a721aac6610cc604040878355034e2a0a1aaca47067b00dc2c485872289043e51680c915960cf4519810e867b043c0a4833d0d0d043e0878a2d0192032c07480bd0cc62a645648f670392053ca9582e4867b28b4065833d01d22a640ab80c91592043c810433d817a043ca028a2d019202fc0748a39151a114c22780e9029209e482c8aa1152e2984001839f0cc2160c2c28a9f09c212fc507952b1529043e51680e9021e0cf42b78a9c867b032c0748a990ae22c32087c661021e150426d410f945a043c19e83c916220d5453743c980060e7c1e3c5fd0bda11021aac551019202fc074805500b2000c2c1858506aa28e45468a97029209e41c784bd20b20f244f78a0f0eae0e8c3bf84ea86ab15cc58f433d945a032c583410f945a02fc0658003073e19842c285871f664c4c5348a43160a2c2c22b8b09097606ac53f8fcd0962295424e89f481d3043c06380e90182286c13c8a2114520524518844f144e16a400185830b0a54ac50f858d13b1043e0878a4d00060e7c51a410f8182291c0878453159a29bc0cf8b18863719cc15a833c821f021c074814908a6043c18d8199150d0c6e2c480e90b064d7c0438453089e043c05e819904f2000c2fa85ff0cc6161453c8a7714fa0f1c0e6831b0b521d74364835514f6260438983a106de483a39cc471238d0c6e13d80ba821f03a405e810f150905261ff8718821f065c05d827b15d503a60668aca80072bcc0a4831b00062af4511400395e6043c0a48af5093654d4a93841f154e000c5168ae7150600f40748a6f00964b8c95f83cb9632068c52340e995e6043c39c8b1b01d2000c5168aa715ea126c0a49207033e0f841e54739821e1c3633c8b1e81d3043c18d8acb0e1a03a433f8b1a8e1b0844111821f14e50f2e0018aa715e6043ca9a9527083e2bd424d814907962b9c5179291144d0f2e0a48af3021e54d400185ed2a4e17f421f83cb03362bcc08783f90e1a2bfca9c8a708e1b4a4453392e314f9000e579810f15ea126c55381491626000c5668a8323ae1bfc1fc953915fa011c0a6804b027600c401e8b0707ba06547fe8a4704224af2001caf31626000c0a48aa7027600c418d810f0e1a1bfc5838acb14de155c0218b19163e4a4457e83dd1ffa088c1108b1b0cf62b7a386caa715e6043c57a849b23ce29ba2e0c3e12415000e0a48af300062c4c18d8a23154e04ec97d814915e6043c553813b15ea126c56040e984222bcc0878af5044208545708ab5126601342818ffe80071ce458d8a17063603a4001822504462b12074c3eb07c2170457c870d009e03a2001cab715e6043c5538af50936000c0a44a17821e19f4586858515e6043c57a84f5204e17b433e84ff02b20c6c39c95352a4e17f421f83f9007a2c8c50b80a91eee2ac239cc10f0cfe2adc579810f15ea0fe42c185850baa13d41088233204e1ce40a48aa702762bcc0878af50936070c001870b07ba1bb45244739954e2b6455587390b8129265538af3021e2bd424d936915ad170655b8149154e04ec0e14107819a070a074c6fd0bda2bcc08795352a4e17f421f8149154e04ec57a849b007a17d49488461010e3f0c07481068797043c1e58a41252229221e5c44f08a62bfa18dc31b15e6043ca9a9527083e2bd424d8149154e) (ReplayFast.packedGroup 6 0x1e443f087ef26c621ac3fbc3a321ae240445187bb12091ece6a68c3903363812327cd4d034e30e226ec0490096064c1e1c19517990f060c98d4c8557058c8ba901083df213c0b1942722ea44ec327411f8236013c024840d08be18dc31385fb118a476479a88a708ba149408f88eb105a278446483790f9e1fa47e58f2d22c23c940ae8ebf10b5047e08f87ed20121adc1bc8826823f047c21c801f00d20eec0f788e9104e231c2418379284e529442c890304c30d8499c41ef8e4610e400f8069077610fc0f881ef10f507c640d837910361dcc3938063009e019c15588010c220a643d98e6f0b5219120f7d0090fd23f2c33790f309064584a13850d02ba179c75f880f01363afc42f87f726720a641ab8260823f238c40f88f5117e0de424187cf0fd23f2c796850f1e4a057475f88548237121c26e40b1890e13d425740af809e013401f8049009634ec7238ee71852046c08f81f103de0f041e180b1015d23162f585f108bd2306482910b11fd22f6024804b1a7630a40cd855e916301240258de31842066c69748ad96c237cc2108de2915310447f78f4102da214a451c04f009a19bc48185cd0b71226e2088fee89bb013c02584f509b9225623890b508ba4ac48fe488f9fd249448174887a9923eb4a56487f857a1f3222cc45908aa181a43cc0d51ecd21ce0a592cd23ba527a431c0131f263fca327c3710c9e195c8bc86b490a30af4932484984b20212422c013260921061f08512875300bc528438f871e0f6c1d446d7805e02fc36b4837890e416a419c0130d021a1411c910290630c548b68310904b0ff490140a184b60282410c0c726112076018802f166d206636482851e9920560478fa490230fdc25a426984d609a472047ff98162ff41338c1a8ff7052ca4f4757860a527a289c033233d0d9e12580b901310bde3a3901b0f221f8c28985d90d4101be009807f206608dc341406d802603947ab90330d0500f6009804b207900ee7618b8908423af201bc66b21824e2200bc03508420f8c86a4013807a3e740368013002e01bc83582070ffe2254451881110660ad41b3803706320bdc44793c70c6a19ec01cc3830d8900de3ff8013102241ac4198037007a00e401d82e906ae405c837403d9f3a21243fd803706b241ac7ce803b007a221c2d185cd0eae2252401c1a1036233a23d4d2470e850abe366909e80d7020c82740379136004c035806f055620443fd889505320abc1b180370076397c5c0825b1c210abe36582ae8eaf004c40887fb0532004c408888f109220cc121906c8bcb1b2c36285eb0d4d0abe451806d908201b41ba906b106501b6420806d112a004c035806f055e18cc357803700761fec14c89d920d621244198385289e402c70640718d9e1aaa036c89b20d61fec44a8841053220cc03688950c1a18ac01b803d1fc220dc3f6406d90820de4431880300da01ac03780710bca1fa436c90d710d5179644a94cf1f6a3f6433888730eae149440185370f5223142f288bc8f531ea4473917d0b7a1734a6c88e48f531ea424788151e6623ca40ac7570bcb16142f247578026204440188950eae205442888310cd6535a40ac36f100601b4035806f00e221ac44a862b0cd644344194757912a18343ab835710920dbc42247a9912a18ac40188150c1a00ec01e87ed0fd21dcc36c94c9115211ac51c87a90c85205640188950c1a18ac00994ad2352205440c881d08d6435c3ef87730c8616f40098531201245f4412480788d63c12401c803007200f425a84e320e6225496084b3091228d440394ab11a2283c46648078fde3edc36d922511c1200e83988950c1a00e401e880311624b0425988ad0cca52b43f486d90d420d5ca144803a0e600e401e88030a4a47fc9608a34900700f401b844308ce00ec79588950c1a00e4960880328de16f440348038f821efc36c8f1f2216200a403c03d007212cc24490732582225401b8443081a11042f5803b1e5621e440386690b7e23042da844b1c51201e035801300de0aac01d8821100e0a64707487980d62254009806f055600dc43c887f1042201c14c8b7a90ff225401b803d0cd216fc2c688c1171a112c2da4879912a1a6435788790cd216fc2c688c10b6a112c43f48c191e6236493188e690ff00f43688ee290f3225431588ef11aa2394403867104b63e1a421c6711085211612194fc8d670d6435948438a5a1ac2420c013102120f6335861921823fa241ccfad0d35201631583772219196633988048bb71fb43b9946e802741ac32c80130ff620cc41e883911361ffc33985da90731fec32c806b006e00f40379401110e21049e5886310720e8c12d825505622dca420d06b1066276442480130ff6513c3158894907b19b433588872802226a41dc62b0c8920e632c806b007600f403888630746386c367887f08fa27bc44a48378ee64e3c323480584823d52401c8fd2956235232cd06b1076230440189330cb1200e01e80392582004c01d884110723cac41b88430c56289c5144659918220ec44a88030cb2221a401c0130ce6226c40183771f69200e00987e91e5a4d643ffcf9d10911966009862b007a00e4960803b1e56200c3ff8a270cb22012372c0430dc920ee036806b00de01c441d907310d520ee5188013007200f446092c110f220e441e86710a5a12cc23f84891076)) (q (ReplayFast.packedGroup 6 0x1d8436c84170ed61fcc3b788e310c11dbe24486190d4250b442383590ff11a6e34d88610ede1f742a5877491c70ed485e850310b51dd68ff88692992224a3b7c0310ec2152c8ff876b90d219ac3b8469b882e152c471901d10d1184e43e861310c223747d090b28c27149c3f980310c2623bc43487710ede1d847f68f1c8c271fcc33588ef10d1129647584a50c2621a4335876b0ec21f7434d88928c271dd4430888d0c2613cc43846138c261fac47a82af1141184e3aa8613216e22123bac4050eea2374434876309fe3fb4018912709e6045423f8871096a331428690271965184e01980350b2b184c2ca48f58c5e1cfa479c4ff0d9a1a1229dc66b0ed61ddc34d44a5894a3d4c43b44a591d621a443b87f305f2211c2528871091e14ec82088d1a6ee2342252c66b006a00c425287610fba1fd43fc48ef822a00bc01a8031076a3cac2598b3f03ce029c15648eb911a22643fc86cf005e00cc44986110d5642a41ab888511c21eac392826304820d8442348e18c162382473c53902423f7c47348e9a8d24762471c66b11c61d84a7048e78a723d62472c033006a2bda471c03500621292470c033006a16fc2c948df88d610923b5c4830ed51dd633584830ed61dd43b288dd805e00d430c91948b2b19a42ca48db8056074421783b88eaf052c3ab4209a09a0212009c0130411236600990348527004c14948d5802654c2469c0131ee5234600991cc919b004c98d48cb80265432345c0130d1523260099408918f004c9ca43ad80260eb2460c01328b122f600993d09173004ca2448b780264f5245ac013277122c600993f485f3004c17c48ab80263cda23cc01308f122a6009937882df004c0b748a380264cf244dc013268921fe00992e890d7004c78d41678026059a433c0132211217e009910690b7004c916485980263f1a42bc01323952156009914c8f5f004c3d7485380264242427c0132009213600990929083004c846483f8026425241ac013211d141e00985068f8b004c3e2482f80263f72207c013081d0ab600982ac905b004c7e1482780263dda411c0131edd00b6009802c80ff004c03f431f82720c7a410cb7b1cea1084734481f88422d3a40dc66126ea000a40bc6610cba5132407cfa729ed203684381b1034233ea3a0c3690e8107d610b81f48c070afc8ab41f18c0607c2404c0471081200634b911289630de425847f787fe29123fac61b2a6d1f6e2a38ea68fa314d489647cf8cd6445238fd24d04f91c4e29690f6801704cc00546b987b64c5a1b3c41906cd1a761bd8a228427084c98e46998a92470a2d8c49128a114462a586b885930b249fd44dd808635221e4c68f22550bf61f0871e84bf19aca2141f18be64342082d3311b65025e2fe8096802f00d4975400b81d60412002c421000a1bbc04f80010016005a0f7c5b1212d06de2108820823f047c6ee8e09036e2fd208fc11f1daa068461e411f834a068c60f411b862e0c3c07d9380815f188c7bd401b8092013c22e8525118a229c00d854f082e117c8ec85f50c6e02bc47b882d11b627841bc87cf0fd61fa43b087310db2046c9b1890482370de408d864d0cd60bf4464887f12d9046e34c88c1215a22dc21c8fef073e172c46440af8092013c46288a708ba006c2a7841708be17ec31380af0236149480487ed0f4e1fa436c811f26c6227a08fd4c90c1a42b434e835710ce18343378439073e48a408f88010792214c0b687da823f226c7e4816d10120f2442b411b809e012422e801b0a9e105c22f8637112102be453801b009e012422e854f082e117c31b85fb23b2231429286490c9a02bc47a88270f761fa43f786d90db6046c48186ad06ae473ca3a89808237532433481ef118e23ec44d88b4815f1934453801b009e012422e854f082e117c2fa85fb23b2231405788d3103e1f441bc87eb0e620bf441f811b11f219ac43f88be8237193432486ad06ae473ca3a8854815f1924453801b009e012422e85250f761fbc36d80af023607bc457411b8c92013c024845d0a4a229c3dd87e90db2006c2a7811b11be532433488bb1136235a057c04f0092117429288a70036153c20b845f0bf64764462811f0c921eec3f786db0fd21b6432680af299207bc40b88ab09124c0ca16815d1e5e213a0f7c46b117902be0579363105d02be324864d015e1ab4a3a8357239e2132057c8b90fea11ac057411f8c92013c024845d0a4a229c3dd87ed0ee61c8c00d854f082e117c31391d9118a10fc04d811b023e20bc4068611047e0a6412f864503b216f42df85a11201047e32485250f761fa436c87ed299219a408f930303e1047e32686490a4a057428b816d023e3fbc4548f2f1035047e326864910463cbc42b411b809e012422e801b0a9e105c462843f114e117c31391d91e7a0d5ca0c817f07121484389884d0ffa513c41a401b80363cd443d401b823e046c4418f35114e012402788c508ba149400d801909ba05cc0f787f7003e01a41db93630a211fde20291170556214a288c40510be232c0b183712022362ca7887910fae1fbc3fb44dd823e046c44188a70092013c462806500c63ee428881c909b91446455851121e622e2288c04d0cde3f5c45a44dd803e01a41db8063003202ac4588049009e231422e852509ba37cc2108b6089bb1014458806500c6019c03484dd0a22) (ReplayFast.packedGroup 6 0x2fc45fd893b06c604546598193033e06746318c5d17863182659cccf189e329e40d86d10d0e140c651c0b118531a4c97e4baf97e2088c0a0849b0de604545fd881b17e2524449d83630c8230a4627819f033606745d78ca30da21afc34980fd176a023c00a4ca39986334c2298bb8975f329c6518453175d30a608a868701624b6a49dc0cd12752fee0a080cd17e2088c24d893b0de619045fd4c21833a2eba49dc55112752ff608a8191251a12ca5fdd1550cca06f408a819109664a3465e4bf19d32088424d8b1517192fa62aa8cd10d7e33525ecc0df08f92f3e279881702e2449a5e2c6870a0613d40954095812a0a3a5e1c6bf0da12dce08a888d16e52e3608a8ccc97132d4c0428ce296e71e048934b4f8ae2449a591c87112992c5609e86f38de6042a589cc730dca33e2585c6930d221b42584c6010bee1182581c6930d2a153a185d2f906161cca57fce970d7e3a6a57cc7570d2e1a4c1c34af795ee2be411182151c792be657b8e310432396257bc217044a088471b4af389aa205a573d1f301551466303851927652b8608591fb071d2b660a688cc95af08949f14ac99786061c5d3484d858a2132560ce571d22190474e48e78ce2239a55ec4830ff123b666d8d5703362f6242ec37312711f563ea81ad032e06a45de47d58bc606540c98bc48deb003c476819303322f3a007c00f11da2172007cbd519ae06cc6af40078faa1274003800f0de92ade7b3954503912ad623589109557437404e4aa79e0a2e8c2108ee0953f1b2ca404a97843a08847084a959772318c0d38c54950f18ec2a694d087570eac0164a85875e168a53fc3f708f9174634185d10ba601fa53ec3590482186c9f8833494f7058c7f68f4b224a3c82155c405055529e630787730eca108ca3c864294ef0e0c81147a5930a1e944b74a738b0a490a538c163063529ae2bc8575108b055407188448a1f121429a850e94d314dc5348483217245bc3f487d70d6e3fb48c44a698a6e1abc1b2837706e2506ca0f916f0cde1f5c7f68fc502ba29a48a084b094d329a48cc89811fd625e2534d15b12b523668b08f9f23391ace12086b28e5309041ac872883c3012446c400980161bfc378871103c6078402b80088043008405d4a67811e02541484307829a08ac18388cd041629967cd85b494ab0fb40a185551f29294601891e4949b166c9a092de8ea30f8c3a8846e949303dc9c04a45a436497a521c4bd01d613b251ac1570a1123b60ca88ec94632f5c6aa819b19b128be27294ad0a5a5312514c1d50415289e4b981211411288e08b90790326066c5ef4a1f827a05046214a0f87d213c2503ca07168603246454a078196034459d49ef9a022fec0cd8dae93b32404824498b8096013418a495d8a56058ca07916292af0134116807e92ab132c18949538482516a4a8c47708ea01fa4a7c5f10bd601240278464927708940a08ffb064124de15a82410fa5164633685909267096c2c6891a920b35f46ca86411b41240e3158a26920314c4297852b140d23fe03e80790a11112614184490c0d23f62358f3891f314c4a6745d7a6c23e04834441d86e214c40b185d68837106c20e802c91ef0b040f548f59f020b92472c2b52262058c47248efa35634a2475c3270d0523968bd872e8fb3157c3ec86a091c7199c256839f00051ee60ae86528c6318c4a10468d840e08ac94246538c221a3411f862d0532191c3e08fcb0ca61ee2470c53d1151237e03d912091bb08cc11c82e49127183c235947a911f186492490b2907320e4a56488da8d612ba442c397077521f601780c91ff91f6e06593088427123c798854704261f6a43bc6cb23b521c6a6e893506d624e237ad30b08421bd2430c99f053224f242bc04d039e22a2415c6cf215120a62c186668ff310a429490e88fe710a429494248f3714a421486b50d6e1e448c54775911e43c4832476f857a0b823a3c15309564c32214c5290fde1ad429487ef0d6e14a43f794cf0ce625b429484290fde1daca6789e10ce23fac4de44298a521fbc3b594cf0f36278431393dd0c66178433886730ca219242c2874712ae254c4158829126e1a441ea917d234e17344aa87d30eea544c3b791af12a2124c21488570c46253a3cdc7ef0fc214a48c34775927625747f5898a8edf0934127869712a624dc429917e8ed718bc8294767822a02c23b1c22725111a2e04680aa840718dc9ee8fd707aa45f4101822d0426214c20c90ff08ca0ffc06c908500fd084e8be8fd7045a080c1ea863727ba1a2c26c945f024a053441788d908c90046022801104251a6e2ad879b0c85184e14c939a8bcf1a34a47453b9bd6156477344338866029c1d644a5894a2234309887110fa1dd443b85e711321a6c4308893006600d457b853b110a21a424384f521751a6e2f3889911ba1d8c3b28fed0fbe14aca8245e79126179c430869b0ece1d8c4428f1f21521b2c450876f2011179e44987f3005e00cc31186a70d5a1b2c1ab88a10ede40243f687e90f4e1c8c7e588e1110a23bc43484830a1a179c2ec876a8eeb184c79a88708edf14a479a88768c2721f430988850ede2184449876791c21d9c34d476f91ca226431186a711261b2c47088a10f4214b492b46138c26523444c476b84c61fe234dc02f006a237a309c87d0062184c43b869b114214b480487eb0fd2))) (q (q (ReplayFast.packedGroup 6 0x121c0838adb09ba112c5ad8ac90da1137611184dd17e22f2c0cf8c3095b72edc2a78c151593112c35f8ae294ab0454004878505b22044007831f007a036456d8223169e11cc05e83630936449c25a848b090e4a3c2c58a55168e332c63f935b005e0fb412b92aa94ab16842f586d1159229543644ac98d7e2d02408c03d00e60454007831f022a449c0c48487231912be0208bc6807b00f408a8810807b002400781150f0a0c7c01e922b05b20d741b1849b08fa12bc40d84b5031219742188b2515922ca45c1810b0dfe2ce46ff8cfb1b5e2d9c06492ce96732d9406486e896531974592848d093652d409d810b0dfe03340188f1316b611349d94ac998ea2b245574b258da20c8e31d93b2807b0454408814b022a00f425783230312121c631431fa51a12d2007c4ff001d014606180c91651003e23a84711ea611dc279855100121e1416c835d022a126c89384b5091612341dc858b175e003c0c48ac9063e00c408381e300ae01420f1cb8302161bfc38886e90446078c37283ed16be01746d541e39692339c12b81e2863f0c7c40e8c65188631bc59b8c73043e095c0f1804307da04e406491b695931234a5a431f969e03342a8831f08962b6c1118b3900862f0c5d98b25176a0fb401784bb1f29003e00484f308ee11d4893848d175e1e1416c8115096a11c424583b90b4217c42f5858b0aa20d5c24d817f238e2b240838b8302161bfc3888ba90446003c061829d03c62f8a007cb350896003a5d4cd6119f2069c5f94ac9959231d462b85670de92b265fe844b1592064c5e18ba895932b240ca8c4097fb11942b38aae975f052c6194b458062088c9ad81c31ffa387c5c885c500b9297624d867d18aa32e452e91ed026a005c6564b41989e067465246e99b5a33e45b2821b04ae1ba43724b35970600c411181c31bd22ff4677431f8aa2119c5a2822315da2ebc18f856718aa332c65c8c4d18fd0c7e5a78aed04462ce418f8cc703462eca18fc043166a00bc18f8f95097632d259ccc5103462e9a59acb3916822cd4626c033063d31261f086e4987f00bc18f4baf8aa220745d78c4318d60c7e021831e968b31cc6298cc9168a32dc63e80cd169e010c01783df097a086c7ca4c1d9bbe3072619c03d064604aa610c91b0532251a60ec6e519f5305e7fe81c307ce3b6a60acd53033630fa5adc22326b6070c7fe83ed1de1014602c805116b52ff61f686e489bb0fb42aa84dd1ff92fc602081a303363ff41f68d42976f2ee45db8c329773068c0cd8d4e94ab03345dc822317862e9c5928bb3176a010c0178a5497d3226c01681cf05cd295625d8a549787068c0cd8c50977333446298cc909762fa44db4b518106068c0cd8b50976f155461d4b5b9706042c37f8ffd10fa030c5944ae3819a2d6c5714b83827e04cc6794b5b84462c4c018813b02161bfc37681c316b6305c0ce8bc696b7010469a83ed0dbd2c4e5898c21174d2d3e09a814318992c4e0cd81a118912bb61f683e119612b9e7bc8dfd1bda0f7c5894ae395c630740ce8bd095c7066c0d08d2695b7314c0cd8bb6955f31540cd8bb88f0b00243c28aaf1583038c7b34aaf80121e14528856f0d010fde0718155022a0fdc1fe856f08fa4a3485584b30cca0b9c8e48231003a1e021fbc115224e12d433283f705ce08c4533d2ef264d294607185731ecd1e1600481150322037c39c83fd02b21e145fe847d0cca42ac17391c90462007403f478589fe1ce608a81910316022499384b4850f16242f68663050e0b92379c257123500263798bf10c82002474741c3808e2bb2004c00901c6070ca0286868e17246414c894480131bcc74d81c317860d8c08a86f317e2524434386d107fa1ce40c487f10e1602c428184e30446190424d8c99170629445338785057a0b4c6318da719d6095c37285c500111e1640d86d10d26126c3c24a6790361b4434980fd093604ec08586ff0de2329c14b81730102023c04e809f17820a6429286bf0d76299c4a5947d1285294640d86d10d26088c24d891904ae041c6d382d30f0b47b46538dc519b633aa083c13b02163e3c08347398d26045440d928d0966199457382e48387045440d86f317e2190414b84f303863a4c56d8739169e15ac3328ac122aa29140bc8d13035635fa39cc11517e219043798c970aa2126c6e3909d155d070e2798551022a206c3798bf10936070c2b9856f0ad22b8c64d8e951d3e29141f68d1701d612ec37d41c38aa21bcc08a849b0e721c2c0e18dd1155e326a0e1c6f30e721c2c08a8551093615b40e14001827e0fb40858a510dfe0004996470b819a03245ad41c39932070c09d813f1b91070e08586ed0e16070c6e547398f0a05fc6308dd11b02065439c8c148f0b04543c2819099bb190414b8b991d5a21244824cdb87ce1b92659c0d914fd1bce24d86f317e2088c58a4c6381ee04aa630c56d0d0d1e1608a915503161994044932709651bce08a8bf10c8232f437980e30f0a1a1c28181c898bb45543329233224d1bce379811518e12b9e06f847d2156029c31d8ae703a20ab403381ea97f70b0c08a84b3103610c49a5884e978745543328bfc8f0b1bcc5f88641022a126c2a88785175f2ebc6378ccb0ae632ea3c2c22307da1e125d7cbaf0ade15c46614baf98da15b463a493b87da3e5a379cbf10446126c0a086f3175e) (ReplayFast.packedGroup 6 0x70c0618059184d0fbe8f387030ebe04cc1f68f670aa215ac27584bd09763ba21f4c18501b60454893866505ce08c42d48155096a0f7c2438c5f197632bc1f484bd07dd16a69e59339269d0fbe08a8caf0da20c9ca018f65137616a464143e98ad606ac65f40858c82003469d405980924b6495883b307621894345400f87de016405280090146045424d818f05b21bec01f867d01a2333400786ff0de21c741f486e504360a6c6b3808516d50fa61f48469173a1f6c6cb471d97122d4c12b8cfe8df719f4893403f82aa00fa1f7c0090cfa00240528059171a0d6c06d818501a2055408a849b224e12d433282e704620f7c6a583ef00be085437d871d1c9d1bee7b380eb0aa215ac37d84bd09763bda1f7c0eb00861b9496e83dd1ddd0f7e02783ef00fd0166051800d0012045424d8d93198203b408486ff0de201645cb80c910924abc755825705b2389202cc49b001a045466080a31b2603b408487030ebe0294004835b1a7e04cc1ef8059018630ac43c85510ae215ac77f93111e0d0f7e0068009014a0d6c69f818501b6055433e81151982126c89384b51dfe199424382e707be1b9410a8e4b0e3b209c0e783b323910f7e1ec83df104e4b9c775435b8cfa0554893803f891a121c01f40a3801202940aa800d022a126c0bc81771036028c78986410446330c5cc8b0f1d5a032412c85c91a821b9455583d907c217140418eed00ba30b40278e2701aa08c403f40a3801219f43b680a30c820294374817702f2003408a849b2456449c25a848b091a121c3c280550186032414e810b165e2e1c38081fb0e3a05cc198835a8f0b088c3c2800123ce1b9437f83ed07c21bc45c98ee5013a013c973808117d1000669c800116991e1611187850dca0fb4754825917251e165a682591a351db605182230c82029400486e902ee05e40068297022a32745a182590cfa04540bb8b43005e312c50381790936449c25a8cbb0916123424383ed269a1bbc04e80810106078c5d892e70f0a154443c40a3801219f4051470f81a21bcc372829b156a2462379c46908da2662051c00d014a3c0c5c686e902ee05e408a849b224e003c245848d0dfe1bc46a5804301d61bcc5d080d11556028c040846903c61b9410a8e508de7034414d92dd173a096475946e9822a02c4a7745c9a9de2144a4f40a5801a029478986411e0913760cd8cde814b029433e8008823f08c4173410787da481a052c4dd0012029408a819105b20d74893848d031212d4915800d052e126c196832f0a76041c7c2811f0c82379c6788c6d148637c208fc11f0dd21bca083c0cd020e190465e813b14ba042c37f8d331dca4b3c70e453b809e0fbc03f94b501cd041e40881070de513760528115224e121c0c48a490011029638782230c8213740068009022a126c89384b5091612342438327065e04ac65e80a519e23e146f880eb0dca290c27680c31bce12ec5f584571be90296320818b05b20cbc65e832d044604ec52e810b0dfe1db4388881d0a76013c1f7902700fe169c05480a509c200b42c581cb0b92077c1f68e20903b19040838cbc8e1f13740068009022a126c893818b091a121c16c93eb065e04ac379881d1c051bce08f8cc118e6314c6648c7d169e0fa440880430066086c81b44dd822a05fc0449127091612340f18a550c82449c2438115096a4b9c2dc800d0012126c524870f09ba14ec52e8cf11b621bcc6f84a5d8062088c066813b155114ee29d8ee494ab003408f9127090e045425a92e70012126c5248ae7199a207608388119e061564786478595da281c5a18cbb189630fc65744dd820e1372387cc831976312c65786f3897a16a44dd44dd99e2379c7c28df101d612f437d41e3809a2fa208fc0cd01a237da01fc3270255003600680e3007e15bc7b38008807f003407180091ece2b1c006403d8216002c09f8d46802f2d546248b90801f042c005813f1a890036007811500121e1401e867d002e31d416c829709362044705822317ea36bc5b3951f0186020c04e86ef0dfa1c3c0068108801f0454004800f0f0a00f40ac83fd0cfa005c63a82d90936037c94681e3104e12cc6d1848b090e4c8419681e117ea030c60e40178012003c3c2803d02b20ff433e82d90936033400b803f006204ec08586ff023e03640f0844f09ba08440e18ef4823f126c01f813b02161bfc0188017023e03340048785007a19f416782d9022a206c60a8223168a4d6c7fe83e70b8a20742398a550b462e3c3798e1a94ab47b427085ef0b4120760ac832d1199137609d810b0dfe1bc423e841f174a38bc12b9164807f047c004803d02b219f408a84dd155d005e08f80cd0012003c3c2803d02b20ff433e82cf05b2045424d80df02fe4a3440d847d104e12cc63c841f0916121c990832d00fe078401f80170276042c37f909b0446305a00bc0cd0936005c1118a5c802f03346298c7d195632dc09a821b002d047e004803d0cfa04540f1811f1023056426ec32d03c1047e0c48d1525c6047a0f1c04b02b20ff406f806b865a01fa01ec00f00121e1416c8115063e00f405e80d908e6204426e806b09362ce45c1810b0dfe2cd425a81e30b161382035c81d188631946378b3718e62eac021821f04ae0fb409c806a89bb126c52a813b02161bfc0188811007a036405e81150f0a003c9158363224e)) (q (ReplayFast.packedGroup 6 0x449c33282e5096a166ca7a81d1004600741fd88dd0baa122c96f848d0cba48aca48881b03be0aa40ad807f08f202a40738209a96a06220adc1151036524491584b5224e1974246848b0cca0b9496f859b1f020fec46e85d529ea008c0e881df11e6056c1c4936082b704545e7815a83bf18e4052c42f007b05cc0c44039822a0ba48aa8665058212cc2cd94f4801f30446e1819b1a2100266be8d1103563a12000c00f0412000433f832f064e08e400481150936449c25a80b1091a0fec231812b00720a7c41992d9038e038c3858807174630e4667931f233600f201cc209064e000433f9127091a0cbc08a80b10256003c25a846307f6122c332823900120a5c24d80390e3e4b7c2e682e706ba029455b80e31a9a333c3878f04814b0a5c0e38f5f05160abc1c34039822a12d41fd9127091a19941da85d50c7207dc41992d901c648141478f8104023dac20780990559003e10480a5064e002418f835d00720c7c1ae8209000219fc08a84b5014a16e4246848b0cc21974915832f04720a5c31e85a9001e062429d93b3296a2312007c009014a000410485b9090e19fc08a832f0cba198425a831f0c7a0b64193848d0256520424d84370e3e003c8e3858b0d16023403182ad039627bc10d81df0e221bfc01e8aaf18e916a61fd92090b8a4ecc0c4431f8412000433f8115096a16e433086650cba0cbc11c871b0b520a7c4fb40a58012520410486a1000219fc08a85b9096a0fec1cf866524560cbc11c85bd063e426414f860d00fe16a41ab84eb184248d405245a983220b9c0548a4c863f002410486a1000219fc08a85b9096a0fec19786610cca19749158239052e1c6c1ae82d9063e06242d485d50b2e18fc9d945a987f6122c33281f7278216a403f82ad241202d4073431f8cba1994330867f022a12d438d82d9090e48ac18f84370e3e471c2e690270a9e117221bc3fb076a10dc2d490c88e370fec08a819105ce166c86491c90c72236a350c001041219fc08a85b9096a0fec246922b065e08e4004857d0e720d742e281890033254400c81728b8b037c53345b98412000433f91268b5319949e085a8893f127c23e45a98cc2197431c81f7055a02349a5818889770b9425d8a4d087f17bc300843e89d741d433491be807318ec01c435b90c22442199c2c3022a0d6c19981890032092c0478bfb051e039c4ab4209893604540048e9b0412333a25dc40111ba4db441485d4866748dc199884e84ff09fc90a43ef8d1602341f4c06311350d6e91b800d0667019c0fb85d4860f00348e3429f90260a643fe4085a9da08840428137143d08261108b1483ef18e49ee40a3a132028c3854009800219ec004405d8ae20642004c0010cf20022007c5970c4900260078363000216f408a820905a6002402e859b0969028e05181f59222245c447891481470a644308943111e2502004c00f04120b4c05186930002045447988e324560d8c1ab9491001207d2049c63d0d2601340e78f81005a17342cc824b01263d941c0829083eb18f41328487091a122c330847f0466076434985bd052e126c25a839f07f6166c5268f8103d6175490a841f0046072c0e885a7051e0a3490f844f016e0d941c0860902e62bcc97b813103ea246c7dd8593121e24b449889290f4214bc53d41f585360a740fa829f02161be437f87010dce1bc439e81f7064235b43ed8b6c853f0a7c0fb8c84853f1c5c373903f0e6a0c8459e930918b507d60fa810b0df21c04373873d03ee0c8471d41f5992e312c0fa8c828413045417280c38cca449a052c70b2132183435087df0eca030c48880a5122d030e14c886112860296235933e8147003c1b19491000216f414b81150da213cc89384b50cca12341fd82e511ba166c7c081eb0baa074402e8639051e48541468457089e0e1c2bb925f06250216395829e8013000433d800880b3030c5f5400d85861994053884e8013000408a800f06c6206c00680090cba016446e82e50b7a166c1fd81eb0baa236c31c805da1323eec610400d801a000202cc679096900fe08a9127096615b4946400f80024554006c665001319e48934001852e045424d8009001a028c0008905001e00fc3208cc3173203b406481090dfe1bc466e92af05b2545201fcba519aa032407681090dfe1bc4957884904ae38bc16c8eba801f003405182970002241400480a502aa045424d818501b6003c3208223198600c407681090dfe1c4401f8d410266017402c8231119a3bb40e180c3185a012443c84fd0f01016675682e700b2389a02ec0010d0100fe24d800f0c820454000800d1986028c14b890501da042437f8711014a06147568b0f1036036c004804b00ba00fc118875715b22dcc8a08ec71dda4d4c1998e4d0b721c6a01fcead05ce00fc713405da24e1234243925e80b3199412a91b3111a209c726403f858209548d983071c99003e789800180b2003c05280090146003408a849b031e0b6437d803f0cfa088c3208001010a08241f685c5172601747104209a3ce1bfc099804310fa2e52042c04304460a5c5038c5f168632ec63d802f07da04e412b82088003088c6258b4d19fa032412b800080b3002433e8115014a206c004835b01b6061400782230c82028c0aa800d0936449c25a865d0cca0b9c11883df010a16a41f480310266479c37f83ef1dca) (ReplayFast.packedGroup 6 0xe4893848d0d0e1a049f5832d065e121c095803d06ba0b6400c83630da2041c0c483190cba12d4915881b093609fc19983371cf6082418f83b3076218949d986bd04ee015c02f43378666323c19b80bd0276042c37f83c91a16066c60443c99a1a383c9678e80866f29fc2188b24866736ec5f28b5918ce33a46e08da507da02fc3724209863e05cc97780bd00be1afc104431f9926323459d8c4518ee2d3c1f6802f018e010c19b427f822a000401c9127091a1a1c34093eb065a0cbc243812b007a0d7416c801906c61b44083849b05524e1c1588265017a09fc18f83331706042c37f8dfb0de20f242358b61263e2fba1e4cf6319e24b3c6d443338276204408586f90dfe1bdc1998c2f23a62e6a199c5591a764b3c711431f98e233142ac8cbc84ff04540c49127090e1234915849b04fe18f41328687065e4fac095868102e6025c04084610d7e0c7a13fc63d022a06248938487091a1a1c19793eb02561a04915809708c21afc13f4107863212d40bf935d07de02d435f820919d235540d58f6c80330454343832d065e00f416c835d224e121c24693eb025612d4915849b22be0ccc1e48189296a04ac00c853b191e05cc04b838723b2008c13b820700ae368c02fc13b020e07e4085805300be303c5fb85130dfd0f2625a817f07920fbe02480d3238e0ec403f43c9870e02d219bc21f206d0cce2a882d906ba449c246922b022a126c15493870562035c9ae8265017a06240b98387010209fc18fc31f1f0a2e0c08586f90e061bdc3af80b309e22fb218fc13b02161be437f87030dee1d7c059831f179a06745fc92cf18310c7e6158a0f1d9509fe08a8c71022a2c4a0efc1df1c2109de0838f8517ca33a48de86e4820f07e46078c091656041c5df411f845e08d417240a5822a047c8aa403da24e199408a84b50322062c17380a5011200f2139c10b10121bfa11ccbe519d206cc6df4209a75a4e920fcc803033634220fbc0c701822caa05ac7d5146100f601e807707622102052c115003a018c8e490ab108100f6245807f055a02a40f383b88073000401c867b047202d401c867b00023a0c1548039022a000433d867f096a02c419391271d06199432e922b290216f440d871b06ae0d749ae803d031242c431e815d0a4a1b149d983650c12165c05289dd0afe0d5c4b78921137e26144e5812112a619dc3d483c8814b0d94292839f09d6246c4e28fab12fd00f608a8001007219ec11c832f0cfe48ac25a9127091a0fec05883270256199432e881b0e360d741f7857d14661714104800e80730454000849b0072029433c84ff007a07dc16981f900ea2ada0fcd13d1cb6325454b8b1483ef00f40528679022a000446e80b5a27a3a0a01ec0a50a0619e408a80b10002126c01e8211045a237411b82c3057a396c6e18c951c7204ac0a0810b1a221c0417891ee807b02d40528679022a000424d81f7096619941728f81007a0aa472d8c951c72085c58a403d814a140c20080b5022a07dc259866505ca53d400e807f03a2008c7c08489091a1754a488639016e0a3c9aa803c83ef029420080b50baa169c281867900720454058881b0002126c253831f05860af416082d3025607dc10382a91c72396c6e18c951c22344410b81f90282042c376871683ef045405880011036029427f8503094e0c7c15e803905820acc32f8401016a175433c84e306c60d5ca4885bd0c7207dc03f840f2906408c13983330c4a4bb4270827e84e70d9429281f70c720e7c13980dd04ee06242dd815d0a320efc1c9860902ce10dc4ee8985066e1d143a187a70ee61dec2c786450c9619242f085df09821f94502443789d610dc4bf83370efa403c3a1864b0c92404c5004437931e25cc5048a27066e1ea43be440f870e103c95d8e66881f4e1c06b80dd03120fbc91c945302cd0fbe2a7838f93b23c4218fc6790cce0b945689355270e12ea05ac0a50cf2045405880010b9a174c05a82a90b16100440d849b15a2396c64a813d02161bfc3888753063e12cc7358665071e425c738431f95a2162c253859b23da4d9c7088a2903bf4b1471c40b58b9a162c05284ff0cf21004a4881150162206c000849b016a12cc32e86650912425c172859903be42c431e92d1276606249aa82979afa370c0c98d1083bf27642a78e9f19a63be4771813d15c102d62e980a50a0619e4a488115103600041d78597076a166c172865f016a18f41f781892696077c44d40b58b3641a417285cd0ba628a40ef889b0ba2092c05a83870c7e0a520efc06305623a0a052c03906c60d5ca488115016216f440d80012456449c25a86850cba1994245839f07f6237417281d90b364b7ca7a8f810baa00740e880a5148a0c4c0ad86d10c6a16ec90f86090862077c14b89dd0b261eac3aa87250f8619142f0862d04ba241a14bc4eb123625fc120825d0e4a1f24309894683bf1b440ec939106ca1afca7d827b03be261414b86450bc227742c987a10f563d2c392833504ba0ad448542978f861d542c989dc851735bc6ba8d6b18b235cc66c8b57008a085c075949283bf13ac48d81df0482097439087231e961f7c53e41df931a262429a8e7e82b707140e3807e814b0454893866505ca12d42cd94f503a2008c1fd88dd0baa122c96f848d0cba1a14915803906c6524440d815b0da218d4052415b822a))))) (q (q (q (ReplayFast.packedGroup 6 0x31140d58c9084132d5c5be81ab1695047e03a806700fa0454154811f021219941618179224e15bc23e8367109d005e00e8015022a000400b80a50cca449caa4805d1d060426117823505d103168f3810b027a341a00bc0170189041e0838b3a818b00e405ac32d0d0d005e00a8179003a00e408a800103be13cc2b88565002e3a0a01ed2452905005e108881b09360aa411782350452047c132865f0cca291425992e7152a005c01e80ed02121be437b91d317a606ac61e401797322ccc5d280c5002d00f66b48d811b1a368401e80b483bf01e403a81c90029041e5958b7f16ee2d2c062846281872f5c6bd8cd91ae62d5c05f8462816b04f4139403d817e032c5ed401d802a061401c801d07ee31748aa856f01850076006801501b6061401c8115007a071405a9127096a199400e40b5802a071489e80db02ee000401fc5710aca13f403f804b001100f600a80db030a501489386651ece455200ec01907660ec490691c8803301fc977801d015642ac8e4400d802a036c0bb81850072000408a849b00fa019c0528665001a12cc9ab858b03d20ba411582350df6241464a80ed02121bfc38881de802b00e400081150032005401e819103120d8c01f808f063e03ac05a8453020e15b49d580011b85041e08a818908a60644108807500fa00e4000849b08fa107c22781071ce22e046e18c950b823a1a083c3630da21a4c19940b5803213fc05a40cf820e031c0678b76820f2d640658db8816b00e400a8115007a06441b1803f0312023c0758019063e000424d833706c603ac033811510361b4433e8b0b016a199416182bd05820b4c427889b096608ec542839507261894a01820f0c7a43e2075c067022a206c154822f023e197c33282c3109e226c2598a85072a189413a40579d0619f4653403f807a006401f801500ae13fc08a8191000203ac7414057807a04540c4803f01ee005401c8235023e0af45e2403f807a005400c8001007e041c0078019002a00f401f81150312019c01c82a90452047c33282c3058212cc02b84f30ac24b9c0fbc82f1e99015e32f807500ce01f423e863f00ad041e08a819106c6062403a806700fa00e440d80010ada4b5c368867d01621a4c31d8057023e0b94333822703ca4f1c15688150d7e03041f48c8e81832f9467481b11b6d021e0fb8be5017e2d6202bc66517f500fe00a8019000200fc03c807500ce01f40378e82807f006427f8115007a06441b180150422006401c800109361b4433e803f00be323c25d83e90d7e0fea01fc115007a06441b186d10162005401c82a90452047c31e866509664b9c01f86bf052a181422f403f84ca045401e849b04ee09fc01f80c7019e0304597403f96c602fc0658bea807b021c08a8015007e015c08f801900023a0c083803c810f045400a803f00ae471c043803d02fe019c10481e5065a0b92104c2ad096604041d540b5822a019c33e8b0b05ca199c0f282ac807f006400a803d007e02d40008e83020f13fc075c36300f2045440d8ca30da102d6000803f1d06006427f8001007e005401e817f06c61b4405a8106807f005403e801900f201d4033803f00dd022e6b18bf5034e33ea01fc015045201d40338115023e0034055808b055200e4117807d0cca12cc9ab85a10bd60a5401e8363007e03ac36886bf275d03ae01c8015022a047c332803f045e01d403e84b300ce00349ab85a10bd600642b193ae807b01d40338115014a00344204015803200e408a8001093600f40c88189041203ac00a8307063e4e0c19bcc951cf2370c68880cf066e002a18fc08f00920d7407b92e3063d0c1e9c38e82802b04540c883630da204540c4881b0d2603f4047819106ba00520e1ce77038639b2075c115007a00040758e83055238146678265093604ec08586f90dee2e8c8e98c3881d7082408a803d03220d8c00c8039000219f43688ca701d610c4207805f060d12ee6dc8dc119d2118e1f586e4886303ac08a8039007a06441b18209003219f43688ca709360aa41588265017a0c1c13b827f84fe304a13bc27718e10c1e35f8431086e0c1c67a81b11bb110de21b8bcd033a306a21bc1a10336348a218cb1318e103ae08a8039007a06240c883630412006433e850310361b4434980fd194e14041ae8001270e1fc464780eb0d7e103e11c83fb9a1a0fbe0cd819f18190c7696b88cd2a1103ae24d83c9017a0fa46748dcf1b6a36dc07586e505de0c721f4c49b03f23004607822516290f269778172866f1bfc09d8e791d0e2e0468883eb0086481c28982251c220b6472d4333811e01241ae8115103603f418fc1730912234428d4319985a066c6a0430780622f9c5f58bbd17e604f4021800b044a0fac88d427f8276042c37c86f704fe2f340cf8c3684ff2d44059427797862e9c0cf8bb4826b050409a8c46807b000401c8019041200f43ca8e82807b1e5408a881b007a0d8c0bf86d10162140c280812b04ee041c2818501025605fc08a881b016209dc05ac6bf016909de2818c28807b19f401e420989fe0062095c04901a601fa083c6f5146100f608a818b011200f202fd1bd2376301a02bc049060d00f608a82e922aa199416084b303d642ac1d783e91081006601c8001022a48ac893848d090e1a1c34093eb065a0cbc095803d06c60d7400c86d1020e0624a5a81150002) (q (ReplayFast.packedGroup 6 0xb1c0e9443386ba0e0c83482bd288d104e57a83ee804b110c012841322310fa61f4922f05c60ecc8a382c1086511a6333802b09310f2614693910791118e440904a8863255c14280e687f73d9451482e487ef010c69b43ef8bda17f421c43e987d20b8a145c81b05150fa647b82e887bf20847318e551a1a0bbc4af43d984da38d2080c6630cc204021ebccf91c0e06ac6b0414781de051a1e4ca2905c10ee603480650a110ecea028190876309ec7a64225808608921d7c19f18750eae16082e4872b011c0218cee868b288c670410b83ba042c0754337a6ee077a075c0eb033e064c6bc40b1816237ca199c74703110c7e0a68c28860f26044c28ab912fd0bf617e86630bea148c1a186c885fb1a4c33380c3068a4e4c36442f58c764844a5f42ed832e0674671426984d21ffa169d2910e9d0b0e2df896a852b16fc7dd40c582823e5a004c0c500110a2e8f6844284ff4bc41e4427786d2217213ac63d051d09ce417845e847718f4863423986fa468a115c70b0fb24262114c9810b7e25fa0aac02302a907e60188035005e2cfa067c0cf03f1089602384ae843f114c04340098012310c09b8c68843b08740cb81931a1108766b8819d19b1086611086e4841306940cf8d2683f703f4a5a40cf819a033a0fcc0cf01a203245ae41b59b6e36fc0da8ce883bf00949da41dd83ba064c0cc8d4e83bb338c0cf8d9c839706ac678410b8c82042a0e2c3fd093d070e22e83f3023d06be4928a5f1235063e6ed86411ba9007600e8238821304247448d1f05e238fa084c1091a260bb4682410985de0bd471d4005800a04220aac02702e504ee2f994de82030404416410b8216064c0cc8d3c826b33a43208cf8816302c46de411f8c76118422e841507ad042e6c8819f19bd017e066805e8213178c3ea8bd50362335a083c2750551016602c805e81d733640cc8d0e8197013c22e40c5827604d200ec01d07de068c68740c38d260cfc333405981a2016204ac083005e1b8c04a86ef05320272058c6411c05029610e8b14812b1b5c37b91d280b735640d38bea80af015c709821f1d31015e10e82251c5501560cf819d03362cb435f8b3080a70134114807e807f03b496e403983f200765df83ef033a1afc6014019870602540b94017901a307c6ee819b1a51005601892a8801b089449d4009827a04ec0998cea800b1f5447681a1033a2eea000c001002e0052000c039007e1a0401f9127090e123424586650cba045425a801d002a001406a80490072206c000849b001215440e2856b148a003400c807f07be0f641d9805303f6472405d81e30396099402d8055191a31146498c81191212f417e405580ae1be437f87030dce1d7c02a80a51cee39b49078e32814b1d6c23780c51d02086471a405580aa032c2788e7280b72cec5bc8b4b14862dd2029c179016208ec06180570dfe1bc405282d901d64c24062805300b63a042898e0e814b015c37f86f105ca3e0457b81070515006608a881b224e19742438a450916199425a80390002126c10880a502f202c411d80570dfe1bc400c822b04624b9c06180eb020f031498440eb9aca35ec66c92cf1ae903160628d0c8033015c37f86f100fa0b9411381e905160ee40619318801b00fc8938665022a12d400a800501aa00e40c291c7001a0ec400c4009807e005400280d5001100fe00a803f0ae2000400e8e82818b00c409986e508d2070a061c0cb1ce901767ba81dd070500fe00a815725fe001200ec015000a035401c811505520ac40848363017203aa002c015000a005e01c953f158e038c004c0391ece1a1a002c015001244f400e8001022a00140c78017224e1994243915505ce53bc5bd8c8f00ba302c01f856b1d0501760008e8300020554893848729de302c0e4806300ee126c00080570dfe1bc4893848b0cba045425a881b263e107c1dc948d03ce167436882ad018a4d2a00bc115003a001400a8009227a000400b805d1d05005e00a8115003a00140c786e900020054004913d1d0600540ab81c9017a018c08a800100720074004913d000a063c00b8b0b0cfa323c0028015001244f400e80390002126c0618c07181e2efc60083eb044a1b92061c115031e005489e80391036000424d949105d2455406182c1104207aca4683af0b3a1b440b393b3018b1aec01fcd0d036639fa00bc1571036126c5bf8a251702172408382250cfa2dba002c015001244f408a881b000205e400284f3038a071c01f91270cba005a058cb810ad60822002c015003a002489e8005224e121c32e811502f2206c0008017948a005c6054057a3ce042c09f8d0a802f34340d38d76800b055c0bc83630072000408a81c900c602f400b805706c600e400081151d06126c33e86d1161602c425388210186301c5d68c0f177e300460283eb0266089400240c3805e010498f86ef0dfa03146228c8b1926321c09b8ad68163206c24d883f286202c46038bad181e2efc6008bf7018a0fac8f886fe8163323c160881b248a12cc058849b018a1be437b811f15ee4b9c06186bb1146117a08fc20704ca474a061c49b018606bc0d38d0e802f055c0e4849b16fe2e0433e8ca71ec208940834009802a01d403c8017001202943329323224d002600a801d002e047c08a881b000205e40ef84f30ae615bc2b491270cba2914004423b98b2) (ReplayFast.packedGroup 6 0xa349d994b5262a117c2f986151e2e0a3c18c8aa710c2003a18ccaa712210a362c185cd01fa52d41464307868606420e1c1c30e150a360ef93b329722312073c00111fe039c00e879504d1039e14680e700ba0c1c28b83b9003a1a4c469822a860f08ec02e8343003a039c7a888ff0d821a4c341809702b2233422f8a53296a53e407e4303863237e2073c0e7051b0a340c840e7803a08ec146805d0d260d0c40d80fd0a961a0c281900d0d8252d404b81df02e6117c011932129723e44073830314ed0a36000820c84770074a1c405d8a8a017210cd0230f8e08ea02ec00100ba0ff49708a3508a602c2105c3db184901760008f5111fe0074158805d0cfe09a202ec01d000223fc7a8820b05620864183863d0d8a1f1c0b88fd3280a022c22b828500ba18841464309881a4762183c0011ea223fc105801d060e4acca02863b081a117c56c808a860f00047a8940504160ccc221421f887a28da0e6c21f00a30334028405f8c823b5a02cc05f00b100460e6801080b7016c183819509b90c1e5ed81931791082e2a2820a85ff0b44341420b85fe082c2928f51280a0074183943885ff0074a1c820b0a4a0bfc183c18b25f204a217fc4ff0a06408400e9301280a01d40718219063e0bb206ec0dd1f52019c03742ed8c9e366a14acb81174a19045cc4293852636240ce8ce48527065c870429191fe3d44158428daa5a1a0a143c19b1871082e10592f90a4a0074a1c8183025109a67828e830c823c4a105c54504d1022e045820b17c2066c6724269800223fc7a882b104d1017631d869308aa394c3e3805c84d3000400e88ff1ea208e410c9439280a06248e38693244202c211cc3fd08f908ae33382cf0d0508662c285832a4253e2106cf512809082e0ca819317a5070e2368aff1a9a0864667413b81ae01ba094c0f329cd016e02d8cf081cf039c21888270d0503ce1e08d9a81830e7433382ff061222f43418067242902c61a28a23078641e201cc2690ffe0f6473140219b32064c6a4401d803a054c00084a70002007497c8153004203c40be80b10d9a054c31d8509288a105c01c40b1895e18ec2a585450d7e14241dc88ff0cfa439c1f982b1016252d404b845e816318ec7c6820b03e10086000801d00424fb401cc1530c761a4c3668509077251142fe8415083203cc44d91c080430004257801d02a618ec34985450d7e19e4284867d21ce23fc15881530a120fcc1dc874725f20084206844310b604ec22f818725663e2c1e4402191fe0ac40a9850907e607243a392f925463e2c01091c7118a1a2a010c0b105da0f7a00ec0c10ada0ff40108129000212bc23e86cb0cf200e419b86930c761b2400e90cb050604148a3867d089e023c9dd9403015a0d941dc815d11360b940ec81c3041a08ac4c2896f13aa26fc120852f0e8108aea198306841b247449082951235070e4bb89b1122653a44d5401d8c7600e4060856d004204a400086c907fa12bc23e840d083e142478b81310cfa19e451a83b9066e4b6c34984651f6652e499080fd1efe16cc90086211f02070c1328201005a020400e8bc10442015619087350e6e1bdc81f820d019a02cc04f8055164d08365b18051013d070e8348382825303042b683fd004200e431d8693000212bc51a847d0d9210347f883430696432c2328fb324020642060c001095e008401c863b0cf21b34364940501820cdc09490cb050a4f1ca5c845b082e025a094d27b012e1182060cff10686432c84088408043000401083fd0ada14240a684af0c7600e43649405077211f434980c1025202e4141810123e60622094d2b30311030601c8001004215b41fe8509029a12bca0280298dea0d12010c001095e00e431d80c1029a04a40b8802927761b24186802108ba070c1f98ad90b9e4c82060c6cd0072000425788ff0562501433c80a3821602c201cc0a308a6112c2a28001095e23fc15886cb09664b6c35f854b0a4a18ec34980c100720a4493f85ff064500e633c94030562501433e803915ea0a1a01cc67d10620834233815d0d2603f419194350c120d5c01c40c18a8a000433c80a307fa12bc23e88ff0cfa0ee41f486bf0146114c00084af0a8a23fc158863b1f5e1b2c33c844b280619f425992db047208341dc8293088e119ca02815d0a9614943498357068e181c304803980720302051c545000212bc47f82b10cfa19e41dc84b325b61afc2a5863b0d26028c1158457011e432ca01820b02e6104c07e420b8d260a4c0b2823904920a341058a2908d108ae20685450cfa19e431d845f07e610ec0bf83e8807300e484c951b286e09a449f40a38a8a000425788ff05625014365867909664b6c35f854b0d2621041ab92a3016203f4051835d2969028e31d86930072028c7d7927f0645030611580c0897733d40d88bee89671afc2a28001095e5014259845325c20012259c545000212bc47f82b1280a19e435f8693031212cc8e384bb08264b4225dc135043a0bb60c786411b1e064c69d418f85da361c0c98d26826b04d46ea8cf10352356209ac135097619040c781a91ac112ee6db81a91aa912ce2a28001095e501435f82d3063e0012257c6cd1ea1129e1fe856d0a110e4e2219205081a0fe4082839308b50ebe5dc83af17a10fee1fd838300320a3c12388a880330e0c14780190bfe03f20e9c38304a2))) (q (q (ReplayFast.packedGroup 6 0xd8c3688055161619e40be92a300610156004817d09f2060c02a8bd908fa018c06c83630da21a4c2a69307004203bc41a830a80ab00240c38009030613d40be836306421b44349803185aa0e6c7c48020801301540bf8009006201540c28e051e2206646cd400980aa05fc018805500120164268845d01a64b4c8e34059801219e402a8185014600c602a817f00b2133c02a8031030a35348e38a22806313d40048055098e1334267805909f613e48ed8413030a006c13480a7015201fc18f808b25624acc14b809500b60a4c01840958cbe237202dc40d0cce08e4060833f070d016602c854d0da1016679a800909ea133c26684c700aa05fc365818500b2471c05840598cf206143528b0b0826199c02c8361081a10e402d92b3047204d40c786410439016e18483890009016615981850d4a2c2c1ab8361081a10e420980a700b64acc22c8239047a0a0418a810912c2256c4b3895d12c9015679a8055001201645908ba3199e3a6c7828e83163e04f4110809701fa02540bc8e830442333c09e8ba3019200bc7828e052a321bcc231409581922c7c26384cd051a3bd4a5a804707ba025461c40979d063a6c1108ccf027a2e8c6cd809703124c0422e84d105d9025e74180c91e0a13342678ef51a9a011c1ee8095032630e49808e0480b30024585809703f61b44983854d06860cfc02c8303260200820fdc361012d016627d84cb09a24adc02c409780122c2c33c83630da24a8c2a6863b011e07ec11d408f88ba0c0c230804f1145015679a800923fa13d427c80552602103421d845e80b346bca4f40558012110c902843f23fa13d420984f905120414263818922a6077a004c00909f201545ec842d251a16c4053817f01be13ec9188683010a012402c408580fe226c46e4059809602c202ac00909f648c427c805508fa03647028c3900b2133c0d18f1080ab00242398f3509ea0c8427d9231031213e4341895700aa05a414683470686132c9c680bb0f6501562398683064248c413f81df04660c7c9ce832301fa0b9415e81732596023c3d9400989f648c427c800901be4a345ec842d02fe10d405385b106c61b442a6805516322a740cc8a8280ab1b4431d854d260e1a4c27d8085063a119403384c91136199a004c4fb246213d427c80090bda2bd424f80d906c61b442a683cb1539002627d9231031219e427c83630da21a4c004847d00ea018c06c8f3522fa4c1c2a6863b0686025c17a84c9248a0fea004c3630da213ec918818900120d0c983400986c61b44997841f09f648c40c4869301fa13e40b98081011e11cc983854d0c7609fca8493b30422134431080091782103c219826500a90e7625f84b106da261a1cdc69309f6527c2659244872b011c1fb43938bee1804232434589960cce16a8b210ccd0c8e2f7860108810c8657a83c6863f174c341431987f24caa181c45d293241c2146c69722a50a268f591fd0bde0e4a018c00918ea37446fc8cfb1bba0e546f780310442034417783dd1f310a1e2a7841726050a0e7808b9f08423b7a140c2811ef908ee1d2818884730e7c0018289050610ba112cfb51f7a20ea105c5870b0a17f42fa94ba83f33b147698e6483bb381c6df86411be9074e6aa8d610c8235620e2c0e3030a07120e6cf3d238d070e20d93028357266c2df899c82a7489c32341318c16184448d4021826200840cc819f19c104c66ae8cf50356380200ec01d1ac633ec0d58e0881d70364865401d803a064c0cc8d5081cf068c0cf8bd28167110c81390b481270ebc9e1408799f638240d98bf4810b1124729405d83ba0f5a028c051010d01661438d4c803b33940cf8d9e801f003c00e902a804b03ac6e6400f80ba003c0bd808500ba003c078815300b200943a3850907fa110a012c53f0ac21414221802508261e7c8888172810b017400780f1003a0164042808f0a961514a5a8f511fa602ea042c00f00ba03c40a98059003a1a4c31d854b0a8a23fc7a885090472233420082d308be0e6c17f4059822a003a00cc89b05cd003e2a2805d003a1a4c02c83fd001e18ec2a586c5010a0564284881b0031021602e800f003a01641fe854b0c761b145ec8435251a1a4c04280930b4a00642c2881b11fe1752049c01d0d0502161fe863b0d8a1a4c341953d00332f6421a920106964eca007c01d00b200047a8805d0a96070c7e983fd146a114c47f850902b20ac40e681df0f8e099431d86c50262112c97186930d0600649418f7f01fa04140b98093010207e411280852a3e003ca7680e705360c8439a873b0dee3ff4059820a810b021400741c3803a01640008f510c761b142a5823907fa142402e869303860e0c94583fd11fe23ac07e93b3060e29cc6f241c38d8a0d0c0e184730765070e9a1823881cf308c0cd8d3080b30a3402e80e7080201642849283003a50e42a586c10d2603f4044840102e63f4c1a483192566199c84b839b08bd0166349805d051a022440d80fd00b2152c0b940dd848e074a02cc0e700ba0074146823b0a0605dc24d867f08024b8c2928fd325660374181805903863a0a183c51727090a362a580e700ba1a4c2008001146a0074a1c863b051a10042219205060e077c08243198d2603f47e9834906fa199c23d8498851b0074a1c863b01ce017434984010002142494180fd146a4b8c18381df012e) (ReplayFast.packedGroup 6 0x3a8a18dc86b000a016c99c922b0d5a188c4db897d13ae274c4e789a913321204338831b1f6a0b4c09d431b8cda15fc34787ed0fd61e9c3e5902f056a16f49f58966800b016c00289010a9e0c6c4e0828d13661394785431b92024ce4146831b136a26e44d286ad0c4626f482f899486373cf4480854f051a3c2c27289a71326240c4d7430b9226246c1d18910851b3cf499c828c800b21ac002428da24e045424584b522522102002c05b26721ab4311800512020a344f489df139a268c82f82ab800226ca146c901051a26d44bc82ab13290a362a789010ce20a343f48fcb061624041b882d3070e3b3a185c97b216625d2169d503056f0af4193944722cd001602d86ad267200144de89791372270431582b70a620dc44d294cf0fda1e9c3b287730c4624544ca83a308d651c48ae825708490ade4e089bd0a620dc4a6787e91e5a1fb43b982971e7a05744ca891512a649044b185bd27d50016915805b26721ab43048623000a13a427384e512ee21b44c98869135e26cc4d5891306e218aca56846b0ce21fb43f587730e62490432385bd0b7e171c14e829927d624ec4b08121056d001602d86ad0c4648ac99c800513d226cc4ef89a308d614bc33683a30b9617a42ad400580b61ab431185f10ce214b414687eb0ef60b4c0c6818b0a42471c97c847f09820efc4628bd907fe4fac1c3800485a7016c785851729160e1c95d8ec8851b1eec8c086b480b70a34435805b12fa275c4ea89d306e218ac30686b31231016e146886b051a1b44169951708a614947028c3903420654915805b0616261c491943313650c56489835912ed0c2e4f589bf13ce26c433894ad09ca1fac6ff8c350ef6066c7f143038fd20c0679686d914f901ae197806a80b70c0422987b3057a016c97c8a4905c50c061c390571da10bd618082f50aaa155c77d43019bf638042a98df285fb0744a7a42f59e02156478542d39c0a3c3c2aa8f10852f1224143851c851b0a343688297209226dc4e189d713aa274ca55941f0f3a26a40ae885f224d0a5e7028f0f0aaa0b4a146c297130a0a3414b89cb137e27ac17a89b10da2407a17ac1151e7e05748b89043063625ba14bc28d052e1b444c389790a5a0b4e2a78f10852f0a5c7578dd30aaa153c75a429786b2248c1ac841d122d0a3614486d11d6d0a264be89d506b224620d8c1ad03623382140c3dd07c63b6213dc00307ce0f6c580426b917e23c41d188b2818726bc4ed83a3133d01b61b1835d00da030c2fe82678a8e40c2061c0090186274a065c049019507163658fd2818713d40048357038a26ba036c06d0012274a036c26706c2099c03684f5001209ac06189ae84d7123c2a482fc8187099c036800904d600241ab84e313ce272485c883d260e153431d8799133e030c2ad840d09924972135c52b1391099e036887709ea002479a89af00120d5c0e2422f87023e2a0e2c98313ce27240b1852b090654720d2c36504bd04061b8898480db0d7403640e586e21fca036cf3500120d5c4e489e900b31e2c4c1405393060dbc4a4401793220db44ac4009802e00241548ad31e2e17f42f6805300060e7c21c952b09f201b433e813d04f2471c13d81db045e2c1c07284cd077a000c516842100b1039654e8b19034a2ba2036c009002e014c27c84fb01e604f2029c009002e54ac03683fd2406107c0a480e500060e7c2f68f170cfa4e1c029849f038a1a8c033821102fe061c080938b077a0166001803515be2a7457e8b1b028203a402c406d8292000c1cf89fb0292160c2c2826700da013c55888fa82774ae44eb401786c6005a079c0490275005e00480f3002e4c1c36880d70092002478b84f900dd03ce07984cf002e4c1c3688009045e1eca079c017260e1b44004822f1c0a3b440d28f10811f03cc7024017801208bc00b84cf0a9a1b44154827b0f65005e004801704f60aa200bc017011e002411782a904f611742688086811f1b4435e8693011d08be0ab9020820f18347fb401786c60024919822f260e1b440838017009201b627d806c802f4c1c3688016845f00241358f17045d09ae00481070da21534154827b24660076609801d1a92066c61b422f820e48cc00483fd23b63cd4072826b08a60bb40be834304fe0e1c117906884d7021c07283fd009201ba083c00907fa480c20684cf09a209ac34886230552041c7a6426b80120ff413593070da203940a6804b00dd09ae26884cf00120ff4901840d07620aa2133c3fd09f6004c341423b9c8a099c1358bfe847308e411d81a9035a2f4a11dcbe10362339211ccc1f1a52069c6c441dd90e2552c59140e7905e4f22043c08701ce52c20e9c62123d5072e0e981dd0c82072a110c62b101d046e332811a843b0dac53841fb860a2be20ccc369126d063e308861281230244140413d85a6526209ac415150d04262b6882481b310542d840c19316218a051c62d2271025e1ae88b480db0ff40364095818e0ea202fc52b13e9016e61c8e05032a366a02cc3e1078900760cf81a317990026004867d0cfe0074134403180be3b1a00ec0090cfa2c7c004867d164213ec91880090cfa007401880559c0a3c440cf8d4c806313eca4d8301293d0076004867d09f648c44398054801300c458f80090062060c0be8059003a131c1994059801200c41a2405588a61eca018c0090306)) (q (ReplayFast.packedGroup 6 0x3a402383db163e19f456f814120fa0bac0b88a6f033e066c58c8453148d002e02d8003073e2bc400585850b0e001c02294b9006a2a7457e8acb1636011c1118b1f0cfa031456f405b8e1a001a028d2a30185011627b806c800f0114343866300a21fdc11982e1000e011434380510fee000c1cf85ed00ea0ffc24f8187008a1a1c02887f70466000c5888adf155a296424e80a480a3001c94e865b06660142020c04104f20ef2022c0070bea17fc2c28589008a054416e805b010205f47e6832724f205ec82a929f01421a040768a33051e10dc0a38382814319ec58f40818102063416d8044810304fc022405b808a0b740038003073e196c2c185850b12161c02d817d01e20c9c93c833307de4a740bd826b005a02045838aad145a2b9455f84210141016e022805b157503b600185830879016e02282dd000e000c2ff86630b062c7c33d929d200e061c1a98a83155a2c6c2c68a1302c6263a022ca9d163e03b402d82150272064410a805b01da2c7c074867b000600d42c185850b122b3494f8fb31496050c022832726be49e4559810e808b016c0768b1f042a01120a3c5fd0bfe198c0b688d5069a051c02486bf0735051e4ec854f163104e616c804581d219ec00180350b0a1624197832724f241540ed929f008a3ecc0a1810f8dbe1bb40018b1114b2485c53740ed8316043c0768a9c821f06c40c440ed963e19ec16c80e91516000c1cf8583162229645418b1b07ca127407684352a4a230ca44405ba53a001c545805180060e7c1f7858300b5002e0748a9901a22a32003c663000e051c00586870fee08cc028817d05c101460058687000e1fdc33188dc8017001c11b8007001605440a3832720aa4a7c7d9814302723f342c2858924f228f416e8551000600d41cf858302f601440db867b03b6412c0d7400b801628cc003400b800e06dc33d821500060e7c0a385510b0616142c4800b03220cbc19382d924f206bc0ed9055000600d4087929f1f66292c13d904a801706dc33d80070ace08540a38551000600d42c28589159a043c94f8fb3149609ec25c832724f22a8c36f84ef0dda295c0058a6c8327000c2c188af11760e8c46b4147800e19842ff86630b12161c10f81a30d0a1a1c3fb86cd0ace019c116823305be061c0868ebf005a20d41b3844f07121364187814703250b7e33182e08347087c55d81b7000e159c366821f146617fc331818706a60e842fa85850b120c9c0869279067a0a3c4388385147e2bac0d18a92843f15441fd41b7800e160c2c28681207243220a1c41b0005033e33182e2800f033c34380070cc6160c2c494f505c1033e00380cf02863f342be86cd064e1ccc0db8387064506de46a804f0e9d050e003818d019e05ec09fc327021a0cf4399821e819f033c0038190819f0f8c2a885850b1204fc0a18acd021e0c9c93c8aa3008a033a0a1c007031504fe33d857c819f085400180351ffa412c3c18a9b027e4142003c00702fa11643438ad3000e11643438ad50892033c8f0810d105a02e441a40cf800e112422c86870aee033c16f92830aa210ec0a187330325050e0a183e3000600d48e880ef25f2135c25b83bd036d116616d8006827328ec09c4449830e001a0a1c14315ba2a6a003c3e30aa2001a020c047008229020dbd3df036e2a6a1f1c00307c60f945824007800e15440bf83fa842b4ad495641b7800600d436f93df207e2c1454081b71455001e0018b11160e29640038a2c827f000c1cf89fe802b000c1cf8b1714ea2c345678a5b027e034410a8014887f08cc170443d95122a4450e8933154110ee10a843a83272a74541819314dd05162b9868114d61a120a1c14502862a3a21dd541158904e654d813914c10116022804314c510d655983271585085610d8215154910ce31f88e8886301a4031847c885b134c888441d9d8e156476643ab857a23d48fb4251a9c60eac128441b87b60f9457d44198b0a1a5420b91a484db0024007423b8476399c71c826d1821105634b9410881f137c02787ae87f7000c52c8a83254e2c420d8d35d03621e521fcc5cd0b3d0fde293846b14350fce80489e087d314b447e94ac87c327840f9894887bf546c4e443d98fce429c3dd43d7853224fa1e2c62b07890f2e14c8940879317347e743c58ce214cc86140b3a3fa02ca0fec1fd0b9e16da0a5c14b24390f0e2de88ea878308149b043bb8f221f848c743558cda0d521dcc11709890ece33b82b50f950ec638589d2875f406c3f18a1683ab075434643a98afe19b432c424d849a0b2c0eb43a59d1634941788e42873717d47d98464806300c4733436f849e0262183c8df246103fe07f83068667198c33088e2846f4e1c51981b1846e1a1a0d4c1a91836348c0d38d84835306c45ef81a917990c5618a89b0835b0ccc6eb83331ab606b45f641d38776074c87e436b88b64d4422e43479d6e52dc741434586e225d21a1c14b25f90cce1998d83032a3062199c19703422f72191c4370976503218fcf0f1a9a12f477a4053863e014a190c5db299d014e89f896c802f014c00b431f86ee25b218ec49d148500360a2800c8543096404182a086370794170428d8be60a3a02dc9cf13520e8c4cc4005800a17b435691b8800b016c002831b051a26dc4e189d7209226a433886ad0c46274c18e8998851b0a3402d431d8c56) (ReplayFast.packedGroup 6 0x3cf499c84e10d5a17c42f592ff08bd073679e933909c21ab40e6928d11890f061b4898282a301140a84395938625f4a1f89d6862f0e041e04125a02a081478c8639247e092c1e988c7117a04948c840f781ee447209ec13d062d0c7684c8e8285b7018c034847d00350a060228f508423011447f40c3818627320e1c8b910aa0d9416d41378a6a2652095c0b106460d2c13f410582da070a079c63d0d8901861bb831c806b132c2648491098e197427c84fb01e613d425b845b0c0a04147828e831dea3b846a683950502034435c80350eb21d2c81f812b0422018409b832d1d3504ae27d804509f204ac1a3906717450ef67b281cf14c90ea60ed82bd12a90bc669e8e9105e23922087c10f208d0e8627b800e873704444114385a10606da12ec61b217e4dc412e437580964222097c10f025d0d1620f839f261e108c20184651966116a098c163090614dc8bd4117932a045c09889930002267a098c95f090204c44cc807110560d5c1b0899b12220ea44ba41318902257c4cf862b09ca239a08bc9950262267c08b823f8002264a08bc345022e26640d5c36300e1045e338852d299e1fac3bd8fe3022e0d8c99c82b68263265433886af06c20d4ca038071127a27641bc91770fda1dcc4cf893d0d5a4ce448881310bd6063c430823f014606aa1a9d4750be63ee216dc15d157903e609780f905b5062e0c6818b25661ccc058434d8ce21cfc2998485288107c623885f3276e48ec054927d03e10d0e93d845d0c6e52e219ec5391a490cce8b98940861f0b7c19989cc814b0c3c05243338a7226d218ec369130d0c3e29b853914050c2e0db82b685ff06dc7c542df8a6e14d44e042db8e66496c17140518926080402842d186ba447a164c379128503be016840f01de0b22148c63721fe49641ea91a7092620ba13cc2791fd109ee1bc893c84f31e443f794ce84d718aca51422b8c1e187448f421f848645ac10ac6550bcd082e090896e82a31a1416781508007000c21641fd800610520a5c003029507ee001822a83df000c1a141eb800652a20edc0032485072e00182fe807b000c01e41b780064bf20d8c00303f506be00187fa834f000c42841a3800610ba0cdc0031001030600180c08327000c3ae418980064d220c3c00311950566001951282a3000c9e941498006527a0a3c0032695051600193ce8287000c888414180064bca046c003011903f600180fc827f000c168413d8006135209cc00324c9043e001921a821b000c8f9410b80061f32084c0030c0d03c6001866681db1f0432340e986e625c2073d14b1301033e7d694ce819352ac4da40c392860dd44b240a5942a14d450840a18a6e0f6204ac537020d02064f089492676276a02ec41727c1009602e80292362009408581ca80f70ddc4b7406d8796245202dc3771269015e1b8897680a3032c0734041a1b616d201fc52f225d005631c81fc80270fd40f740118c762062005c61b0d65001e01980108007002c001839f002a17b403180690026001c2b7849f000e002c024804b02ee2a0c53781a7148d0056009805b0015004e005804f0096001c0018143002606045888afd14de0c7452c40138cc2000c1cf84ad001617f42f68441266a013c025950b0325002e00980072a7e002a009c0070016038c00980150d0e551c3fb40158026001c560800a8027002c00385690289002e009952b002a002c16f40138016004c00a8b1f0cf2000c1cf83ef0cc60b8c08a8050802b015c009c00b000e004c34380150e3201ec81080130d0e1a1400580150e320fd4003856b256d0056001839f07de196c199800715ca2b2c0678181145a09640204013963e004c11a913d000d004e33d8003073e0fbc32d833300a1002e003800b02ae0114009856f07fa14240c1881a8027002c022800702ae004c00a86830ae2060c40d8f510391005602b800a8027002c02280070802060c40d8a350aca082a005c0070016004c3438a510d01004e003800b01c6000c1cf85ed07fe21143428573030a127a005c0070306002c009800700060e7c1f7865b066654ac2c1818516222c6c5838a2d14b25494210849d13d9004e569800b800e060c005868705b2001c00981790d0e000c5888acb160e4a8c5418a59145a550c06484351016127401f400b800e060c00586632a7a0b92009c185000d002e1f185850b12539433d90d314960b6c8b482d924f20052003c0070026002c331952b05c1016e024813c800f001c02bc67d163d004e005866300ae004c17182e100060e7c2c185890d4604340f580671059004e02b8003073e0fbc1e380df000e0ff42fa85ff0b0616140ac867f00260cb40358897111622440f0908b0b7e4a94409405780ae045440d4057800e2c7c33e8679000600d42c1805b153a2b2c58d8adf01d227e41f3805680b7002c003867d019d0146001858300a1015e062886d11120e8c43240418006160c185400b80060e7c036805b0b0a161c003804529722c7c33c827b0016042433e806d030e0104a95817d00062a745838adf00ae28b4541814108420252036c00b000e0114001839f0bfa17b440d806d08260f1c939814926ba1a0c2b6808080db206c0038045001601b4148408191fe0ac2036c00b163e001c08480450ac6082a02dc187078d002e00585850b0e001c02294b9000600d454e8afd1596)))) (q (q (q (ReplayFast.packedGroup 6 0x239218ec2a90639110624083b2887b14c47ac43b38d1e0eca1dec695087903ae0758f30863700ac18d42d580da26f20a3c36905a904c61b88130811b051c0464227844e0ef211ec697047908b601a925880e745f47eb822d07aa00d426f830d0c6e11941428207208a01cc963403d828600f202bd1ad00ad0e5e0b4802c83a70e5c0e94401808a1a121ffc40112ad0ed62b28a3481bf18841da927521561034220900101be0ffc034850329651126119859b268247a2216c0890321109e4db853913ad0f5e0a181db070d073631081cc83870afc0e1400b86e2002a185c4f702f215da149c6d107f509be20384090da509862a0841d24b108f624682cd01e101c64d7807104c226aa0f6c62b080a10b4185419b86ca1fe2065c2a91d0602be1eb891280e301c44d989130d96071415480cb127d01c64d380710526244c2df89ad134e14a4315860b0afe066c3f687650e4e1dcc057899308d610142f3947104a6109a0cdcfe522e6258434e893e815f16f4348819b053224fc12480ae8337188c3158691081a02bc972819b047a07b449f837904dd0a4e294860b05261efc78f94cf295a0d941f989a4852718ac92086451326188c4898299081a066c49f41cd881a066a038c071135104a609486cb130a07344be829312f207342248549130618f434984510fe225da228c46b0c32126c86b87df0eca0d1406c843c8893260c4bd852b222e111e0008976887b123ca1e801a852707344be898308d60a4c4bb90d7087713943f086db0a5e156a149c001130507363668129a3b625e431e86c30a9625ec31e86c30a96476c15785250d8a1f1c349812f130625f41fb81bd02510656272897682531a4c09487b301fa52d20b8c15d037a06541498197183e05c422981cc83c316f40f042f591be0bd221bc37111f110d608b89a2886717ec35e8f8c88635214690442fa84e195c1b89136885b10142358a7884bb0d64120825c83d3174c0f485a088431b2c355412387aa150420e812309bd10762a0803487cf0aa4741403587aa00d20a6c14d036d006e00d83e68637006c18d40f5803603d20e1c01b0385049600d8124820b006c08240ef803603ba20dc01b108909ce00d827280d7006c035400580360012042c01b0109006600d801882b7006c0ad441580362542209c01b11c101be00d806e881f006c7c141878036061a1d6c01b07590ff600d939887e7006c45c43db8036213204bc01b012d0dd600d88b085f3006c17c431f803622aa16dc01b08f10ac600d88a882df006c0b742ad803621fa14fc01b10d5059e00d816684ff006c30142018036219a0fbc01b10bd054e00d88588257006c42a41138036455a086c01b10a502c600d8506811f006c3e2408b803620ba03fc01b055900b600d802c80d3006c03f406585b25192027c10d05e90136859846b0f11012e00d8fd722fa0f5414282010cf2136424981f6809318ac0a9401f8a5a52b41f9401d8c16533200dc01b0092012c00e8065003e21d4026804f0ad2022a027c01b00ca013400e804f0096137c2b7808e809b15b42b38374803f044c00f80b1009a01a444f886f283e21ea089c0650036159c2b0829e8163019400e93d680d3000444b4065803a006c0328049009648c4058406782260a1a031cf490d61007e4a79362803b007400d806500c64c9400e8525009a1abc00d8467009e0124025801f02da145c191838706ca0e2478c8067110622443b587ef0db6156c2718069253221d2034c4e309ca1052033c04900960074095801a803f0074032806300ce01a413f801f00360124025812b8ace1eca00fc06700c6012c032804900d204ac34b804d0d5e006c22884470f66042416d86230da10076024804b003a013400d806500c6013c00f804b00d205d4a9f81c909be15cc1588f110a6e233c2388f53076e508c45d42b1809e012c29c8d491de612f4785404d914e013415883db0d7e103a158c6cd009b013415788a6853f013c025831e809b012400d8065009648c43d9401b8036225c031804f009a012403382b11d0610cc14f407186c201c2065c2991d05006e1fe801b01961afc1fe840f80ca018c0e4804900960c8a1fec0cb07fa104c2074415a45621ba209c6cf112e227c29290090fd214f443d90b9000221ba207c0cb0a8a229a1fec891009e01341c9c6370b750a461938312840719d431841e18d961a02043c48f0d2a20a201ac4f70c6e45f47eb822d006a517c0a68203010e07841c9810e810f116c3008148806b45f42008fd7045a18dc9ee829100fe19e4265803508e607849a380868523132c83f4035806a1172091d17d1fae08b41ba812312a20a421fdc2a91fa23a0a059c47101650fe63f889c887eb0d6448f43efa216276a1f3c89b01e10c6e011889b00d60c6a1f1c5bf06a90f6e024804f0196542421843d987aa43ba1d7c24106b20ebc19a43cb801e1a1a09ac63327f103ae09a83cf01d614421e3c52f1e850eee15a86731e5d0d9e1dd90a2861714a43c787ed1442143207acebf109a0d74192869706160c9ca48835d22e21a5c0ed80f522ce0c941628ebf118217cc12781b727320c4c1cb83f90ec50b560b19151204a254a0e6c41d1bb902360468366831b40948a84113822613d4891869105aa04e2089c4f521c6073479e818d0226038c53f4113a1c607340c691230226) (ReplayFast.packedGroup 6 0x74002876712250016038801d000a06ac48c89170a524f2c488891f03da417c48d40719246007604b801d003e00140d580e51352269c0388977134a26cc9e58993080a26bc235854d02c6051c3298961277624fa072c01f000200140d5869113a627244de93cb090e069c4cf814312da051c4c14097803a007c04b89af0ece26f204bc01d0356025c00e80050002015c4d38071085e25da04bc001135100769e580e5000a2724072809701d2007c00280f507be26d44cb897b08d600143488877139a03e43f687650ee649042de917d138e00744e2861f1f62433404681e7073e043421281db04b212f207cc00510ee10dc4e640f581ca025c074801f000a03d44da897b10ee273431594710f7e3c7c21b40f5800a265a074c0050356270a04bc0e5012e071400286cb095d025e074849b0662039400f8005035626d44cb822b138627244e6896508d618ac3398097087a130425987ed0cda0e8c02487a70eca54cc21240e981ca03d4a0380050356265c11589c3139227344a1846b0966019c8b940e5822e039407480f586fa1792074c0e5022e03a407c84050356275c4f4940701ea11ac3dc894c81d3039408b8483003e04a435782c5066200141b080e909760b4a094c49b003e00140d589b706c2459c04b853703b211f2072c12b0252045c07c80e5130e1fcc1b1836522ce4d844c181ed1f0103960958129022e03e400f869101ca27041b187f3064a0d9417f40e5822e04ac09480f9033614ac072869103b6124424d89e920be277c30f808d0275066e30e8405073a1fcc808894d0f1e1e4c80d821f0c5a27a2095c129035600141ca4129822e007c34886cb0252076c19386a7080241dc30f82b682531b2c3e382a905a9045e09480f9022e04ac24d8405153e066c4f289e912e211ac1f189df012e051c4c3413b8036124c1fe412982520d7c21080f9022e04ac24d813b0337007c4e0412981f2045c095801f0252270407c8117025204ac24d813b833627a409d89de8337187c1e4413b88d610149ff835482531b2c353902321f6187c292877512d20e0c0a381288257007c095819b02761fca0cdc48328ce1e443f7852920be3f944b4413b937a0d9435783f300a504ae24194670f221fbc294849b0c3e07b480483c913c1045e0d580f9003e26dc43b81ab12ce0d8c4e9840513ae18ac339811712fa04aca3687ed24cd04ae0d5857f0b02273c1ec89d0822f09fc1b285372185025e30f809681f3045c4d180f90906509c4ba4117803e21dc4ca40f9803e06ac4ca83611332070c43b89a281d304ac089815d0335013627285270099007e00281ab003e270c9e58999080a274c07494af13ad03a600f81ab06c6274c00089a92796266400289c30d9614d43ba8f5b139d007e07480f9279612dca4086cb086a42cc3c887ef003e26bca5689b2803f42cc7f687970f221fbc29384e520ca156c23589e913b619c41a694a7003e17341df86270b6903e69e58363096e00144d3899709ca12044e48a2f139a003c07c8f5b138a07843bf40f9800a28bc36589cc81d3001425380e90002520436589e881d312dc07484290f2242cc9e5811681d30d9433886af0a4e12dc9e5843521661e443f787bb06c6045499b917100a5011e02380430989019e3f687ef0ee61b6ca37855b0b7a4fca02dc0e900b501861e0896c800b13241a98f35291a0d8c16980f9070e00144e0897100c2400a002cf35000a0d4ca46948126c606ac169813b070e0d8c07c86090be617ac9e584350a4a415c170832100ce48ac08a800102ba19f44c1896d07760ba49c88948864314944d289ab135e258423583210242347c2de85bf089616d44d642e1a0ae348c75282e1122a26e44de866d074612e42358f1f0c2d0b86517812112d904ee0d589b712fa275c4e789d30276259c338857f00023ed44d487eb090219b41d94005882e147c0b68f350356109c25f84170a36199428f8f35035618fc15881eb048e187ca40836305a60e1c9c88f6b05c219f400242d386c60b4a184c69503260e147c541bb824213140dd83bf015a0c22264c6cb282913064e2835312fd12fe1ce83891d9d12f6a2e8964897706ac4db89b5137a25e40f69419086912e60d584b912fa52b44bc44b98c5606ac1b8843727f226da25ac5810c5e179a259c52b0a622732213c4270a5e14c44e0401d8b7e40bc3c3801c89634ec474644af85520f7c741413d857a29cc78c8205027a046a16ac2d51d0512b60948938894f00044e4449f9e6a25ea22ec3df21320d9c16a40af815e26ba1f0c3e112d910fe26581da859f0b3c07840e986f203a202dc05b129910760c981b6881f17dca30408d8c7e023203ec54102463f5c1ea841d21be117426f92190aed01a603e807511ba01a4207843e88fb273c4cc94c31385082e10589be88f70cbc088911e88f301ac171446f8ed211ba239c2db0885019e03392f488d315349dd4465802a52e2163c7dd0fd643d20ffc2c703fd047e87d91db023d0a362f5828c826f119409b89f0814b40b405244658a722652231c3ed09d9117e22f85370a72249a22fc92f0a6a24aa19dc2852591027ea6a809f04c5080e1df820280bf09041ac852b02c63d7402f833b0f2219343f087f4885f1e6c3f48f2d08521e44217445988ce3f521a6c4e50ce214a47a7834d0ef2177ca3f4451890a)) (q (ReplayFast.packedGroup 6 0xc9c23f83b90625009e4b482c312d9005e0e080c4802b3e2c8b4843f070900267f388170a39001600280090462009a004c00509ee00ac00480050aca15c4018802b000a055c28281c7104e056c2b8856f0cfe023c27f80090aca06f434b82af049a0e2c1588015002e06140bb8033238e02ac146808c80670abc88782cd0716092412686970662154420f80a7005a0e3431f81a31d0609a40528ee31e2a072c71680d10b1a1d4200bc5710ade159400b4031a9060e1a004c0090057001419480278a0a056a004c0050012038411a80b0801300241328005004e15c42b7802b1c2e32a4741821b00663b1c0688aef0cfe052c0188ed71a520fac0218133054500ae00293c523424aea00bc02b1e21002600285711da20a9c00293c50aca15c40ee8ff500de030c9e284ff00120feca0f8022801302bc7414005a466005c00480270cfa055c8108077149e4c04106805d064e0004002823b1291001691e81d505ce042c14583570009005e33e807701e6002433e8157204201dc00b930102f2103c0a68238802f19f475b826502ae408474180090cfe01dc9bf8327149e4c0410692bb1716307c00082a11dad002633f867d02ae408403b8a4f0392552498080bd1d064d6c00482652342103c10c80451d6e0c9c95d810f1d8e3b5c5c58d2907d6088c0178259006225b408c87148013055c810867d149e19fc03b800901c601140ab90212602293c75b8083002e036c02d40839d063b5c5c58c1f0446096404140e38d261b1c26381fb0286008c0a08eb680133a0c0048031052a3adc12c832704fe09dc48440db87b6494a04bc13b01d228bc08b40778cfa01dc75b81b110f205e417640778cfa3d9c06d80e101c601dc43c83270cfe025c08f81cf04d206520e7c26902830fd44c1411f86ae050c08f837503ee083208fc11f02ea0afc0a190c50d2605041da879f05163a0c553835a812f03841ab8879070e0e2c34b814322b60afc124817501fa05a47b5863f051e089c1cc81e2806b154411683d51fae00d4039849309be025c206911d05e9072e78485630ac215946fc41a98d6e528c7db8992803715cc00d40058552001474140b58a8a53fa034c069016906862a68460819f033ca64418d882a13dc2a08577079a056a0c1c695064a10720c0c2f30b5d053e03d8379233207820a2ceb71a321afc68e4137896e04844774129890614ac7b84127831a1f4a07cc4052a1d03c673181a11815039693580e500071a4c00181ef25f20b42072c37d1f1502ce6de8d0d033a398a04cc70b00da0b2c1ef9249252501f6297926880df25041b9896280cb16fc4498fbf14710146028807c809f1a1c00886808033045400c403da8c60eb201dd4f327460d441a785fb049e0b3416288c8804f009c01e85710e8e036c071806500760a0c130800f13a614bc4de403ba5f2009c06d803d0ae21d1c071806504c219f4258800f0d7e013c01d82ef1f1625b2032c03d0ae21d1c01380db01c6110c0378260807b009c07180d5007a13fc0ba80db0956110c2548077154e0194143806f801e267a032c51d023e0e3a02ecb031611013e69d881f1a5d00f601381c71ea1009e0c09405016214142b8814f0306009c332806b00d21a0a013d40525f2060c0ba85050ae215940a7851d004e197c03781cb027e0ffc16b803d03b60f5c0a192bb01ca117c1d28908805702cc31f813706322a9a013d4050ae22c84078402385960f9a00dc68508361a0200cc1e700310016002835a802319f4915867d0046098400d854b05f21a54197832702921a6415882c1205218ec1c18247028a004416c82dd03ce01940a381a3009e26a41448c9e8023091c81484170d2a4f040eb8011050a425c1f8805c80470cb419784150cfa006c29e85768037105c34a832f064e052433e867b013200ac01180270582006c08581cf05f204a452781c910f22b0403b81d1076e049c07c81e70b45049e17c812681f30cbc0e480770046009c5278ac103a20b0407c8f6b035103e616c82dd01f10746221831f110904a604c82f9039e0cb4160810b00561a54011801b004e0c9c33e86cd0ad615cc0e392bb0a3e05e40ba8f6b02ee078c0e881e7227a4e3405d80f923fa4e9a07cc27d025203e20e7c099065e0b0419382f9070e0e0c36686bf048e408443c851f04ea073c7b54127a0524aea04cc099024e0ac204cc2e105620cbc43c8a4f064e125c24a8517005a02641b7824b04c20e0c81442e18ad60ac207cc99301f23a82002c00508b9082e002820a85ab00149f34293800a0a4a03dc00500f5040600281008513001414442d3800a1e92165c00521310a96002904284c30014368425b800a277212bc005113109560028920845700144d0421f800a22720f6c00512dd0786002894a838b00144f141c3800a28320d5c0051309066e00289ea832b00144f34147800a189209dc005136104ae4bc819512f904a67648ebd093a3292082c10b047a0b2c0824127800a152c79986d0822f00144ea40bf800a272a04ec6cd23b5020e04180bf054a0272086d4c9219e00fa028c2611fae0f542a0805081f3001418a40f5800a4a5c4f540e9800a26fa072c0e501d22dc412a8b6881d3096c12c8e0c81cb385472e82571709025e186812680e30014368831c803f18ac22c8642803b0c140d74005a9021b2c00e801f122a) (ReplayFast.packedGroup 6 0x36f474186bf08a603c201cc01307be0d6c1d882cb0a56445c01f4019a18a006400181e10006004c4a18039007f000449f4039855e000c4a2852b01ca24d4009860d286e04340ae8375128100ce00080128033152ca0e400384ca0aa4009805d0532006448b80590072000c072914100260a64484837304ca1b341d8852b037a1afc01f87070f321eb42af84670c8211ac2d6835b123a420401980ad122a04840dc403f8596004c36c95072172442c1ad80af01be308200cc03900b2017481486bf2742054c9368018807300fc132800324de0164366954902f2039401c403f82ba004c02e82650596183402c86cd0762000c14c86970d7e0df41a480f7121205b448b807d0a5650dc0368139015d000e009805d0532016436682650d2e000c35f837d0d7a01d41d882cb1212183401f818b02ba0d2c03f840d02121884610941d122e442c29594370fae02bc7f681390e5a245203fc15d0596004c03f891702de042c0a38913010e043448a407f8596004c306852b286e0004057403f80260a641be890904ca0b2c02c86cd07621af435f869706ae0d0400c840d0212188461090750fbe1ec49b7891d006624542978121025e352200cc0590d9a004c136835704ca0b2c30683b1053218b41ad846b231e1f7c3b986430b7a013c1ab8697007e00642958139107a244a03ac00306920cfc1be82650315000e96a800306464b548a080e500b21aec132801300ba0a6436690cb08ae11542a6807500fe49dc9b58207122a2424681891c80ff05b40ae801306ae07f4304809880c314ac73f4039a4ee081c01c405d81ca016436682650026050c15f835d05f20004219805d2282044c93b81651fce465c059926f006a48c4139405d80b2039436686bf1cfe017434b80350292343202ec1b3033e36f401a81c901aa302a02cd43906fa099434b80130552476c741829900da242409083851a99014e0f694c912c1011629a845080871b3405a401b8ade006a020c63b034100ee03a831a806b0d7423d402d8d9a150a00cc1f504a9004e01a89af0026260c08a803b0086065434b82bf06ba5244a4b8eb722e219f40ec896d028604e433d81af047a122c0fb820102d245640168019008201748828a190fbe0e7c3d3859480830d9401d8eb700a600d415786bf008214ac29a8a0a808305146508eb11d72048408e84628027004c02981630076010c0ca84f313d226f49e2836706ca267c06f891f29d2276a009c04313d20104349811503b60af40d3847f091a0c9c0228381045e07fc1d5811b05fe053403f80df0d0e004c46f808b01724762022c05302c600ec02291831291011601d805305ee0652020c053066200ec0ca896d00c20ad480789d2807706541fa80590106260c01a89af055e03944e9896d218a252401d80450f5a01044de80330a9a27841018836808301143d687790e5e25b44a4837300a6121433b81210fa2131427183bf008227841f085ad27d20bea020c035135e0d5c31a85bb008248f4a4b4045806a26bc02981950db2541c022403b81ca25b44a4837306ae49dc04689e1007626f48999002807749dc9b5803b07a60202046c96d06e6169c0f9820f1c81020e02189e880b3014c29a852b008627a44e9809d1379010e01a89af0086014c02c804302820652021c0530a6e065402187e91f6e1b64022c99f01be0fba021c04300a614dc8b99009008900f631081e7007901be238914122b249dc0b483ad03e1010e0378042810305941cb406f92da014c29b819500de1e8c06f87e90db20fba037c0530a6e06543d18fb7133d01760ca9075231e00d44fe89f301be2862029c0431392041401a89af07f201744de806f05d60e1c04080531392017409080831fce00d47a9853d067a27f2041c08127ae2722040c06f05d6014c4e4805d006a0e1c1308081141626a40908d291fce0a5a040c26100ba01bc4de82eb024214bc09b8d291daa37747f381711b1101be4e4804300de25b203bc16d23320fea037c4890d2a076a022c9e10d3a2522021c035135d00fe1bf83de806b0654021803f130600d402289c8806b00d479a89bc80bb3cd44e4403f808600fc4e4852b032a00d44de891f0c3650dc02dc15d06e900fea808035806a010c272852f032a27a401f89c921721de43e8896d01ca260c022c05f123d00fe01a8195008627a4272852f0cd6011434f87df0fba1f8439187610ef61b6c3b885cb007e156c081839f12da119c072898300b610442218439123e026c304824104c60764834405b808613940ca866b0d3e1f8436d855b08ce1f743bd899f0c32152c20b92d5297e4eec1b283bf12923d3c3289456808b0d5c0ca829f028100d602184e50a5e12040ca866b0e2619c4163877b0986067401a914e808701144f4805d0ce2010c0ca941b1391010e022804300de0cc4052805b13d20654335816d053e0d5c48f861b26e625b48cc894880df260c02289e900ba19c429c8371032a247c18186b480b701144f489d306f2016c02e81350fd23cb40ca853d27da05743de891e80bb010c4de405b85f2260a021c04313d2016c4e981951e6a2724534853706ae13dc8b393eb03b216f4a0d90b926f619bc3f491730101016e021819512da3cd44e494cb13d1011615789d2808702744e940358c36247a019c54d006900c60a1837508fe1452015c2bd03b6))) (q (q (ReplayFast.packedGroup 6 0x1a4c017812903da0c9c0ed93eb004a0e049dd822f01f603fc31081ff0236030492f80910359009e00181ab04aa090402980e9008a02fc29a80010276078416582a906da0abc08b802f025239f473081ed004e45a2029c001008a027408b813b017e000c0d581630a5645843c787930f221dcc80d87e104aa066402993eb0b7a063c23481e0808b1fc400281170d5e000c00b932f01d214bc007806b005e50540229029004e3bf411b82cb1cf9011600181ab0d5e005c997800f000a045c0179415282e001408b932f01d214bc02293fd041610c2036c53300ab001405f404d8aa20984788404b80021544001826105520a4c0658e830a52041ca0f815d06ea01b200bc0170335011e87285e6802f0abc08b8017008e012c316902907020782025c047002e012c074852f00d600cc30787f1005e1a6c2de8074808f00cc02582af022e02fc074804d000204ea00bc2af022e06ac00b87f1055e005c025800f008e237c096854b01d2082c0179486808f005c035804b008e0e0c7ba94150a9649ec0f6801100120a14178852f01d1011e022800f005e3b02022c36903d900be07484e50275005e05f82af0096005c29a852b0385005e02580e903da00cc02a84ad090a1014157860f0cee045c23590b307ee1e3c3c68fed1f461d94398877b0f2e00bc0638423008e156c1f284e9056a0da40229185042e005a02ac033055e045c859879320360b4c0b181aa80970abc79a93070066476c2a681ab0102012c08b80bf00aa0712040c0bf006607841b2860f048618b408b9151024e08543c74033845602144ba80811346004c4888033132619ac04589992992017ca2a87e1132e257c36d806b03260f1c4ca408b8066264c0428975122209041ac8081134600149e281a5132d022630686e0810b020400189a28103004c04082f9045618ac4cb8537010a257c044827b000206a2042c22b010a266c3348804811308ac042899b0cd21834315808126661a741ab926113390216040808506ca468413d4085847e08ac3158081010a14940418539132a265c0b68153010d0216115866b010209ac1108357053e265a041c537294502060418081000a14dc4cb408192ea08ac040816306e23ca448840818102020e4ba8371010600cc1158993019e004a041c53113310206002899680f3176413786eb013d01ae233807900d501feaa4913c80f310442a594bf23fe3cd403c926d02fe4ef203cc54b23fe1044a5f908100f24acc9de40798a9640ac0088013001e1044a5f9081016e013c880866500560e6c171406b88ce152c03593ed0026084c007854b082e52fc1e890fb0e9a000c0b581670022492c0a3841903d6037497c825080d74294233854b0026105ca5f848f092a003c989804e807726a42358992803f47f49df401b84c23ada002c53d00360014035857900223ccc027847108ea1994a4a93d7066e05ac209869500760444172885703ce0bf400f8393028e062201dc47708ea1054042817d007501ae00d847708ea3ccc332841327ae0ab40f2803b00d605f4172401b9e661994a4a853d27ae0cdc0b58417000a41041578f530d2a15ec2bb80110026053433c85050686006c8e280b701ae034c18881dd003207e40e9807900fe22b4a3b81b480ff067c10486411a1101e668f819f1ba9006e1b580b108ca02ea002c53d27ae3ccc0bc81750cca006c1718011000a15d2012c3810d260c5c94082fe80430084012407580ea152c9dd8693091e03aca1e818680eb505400883ca80ab18a42c081630c1e101423580f90f1e1d943b985e728da4f64a388643048609142e192548057199403c8068802f005c8254029887e043a013c6bf04c1008602a80210d2e1a4c1c3802386560ca420a8260804319f433d93eb0042000c01540218046004c0138ac100422b0400880fd03be05cc044800109320b3c09f8190804f1b341c340238cfa19eca5084db09be124c2278027272e008c16e801104c2000c560802902e60b64216402780ea008c33e84df089e19ec8be8ac101264fac01340758cfa137c2268445089e19ec8be801105d6008c130800315820e0c01488b702aa49e4519828c80570984011c47508ee01aa00fc2330ba9005601187c7033618ac00a81c50d3a0004015401580461f1c0cd801f002a4684080401595de005200fc0230f8e066c1b2801f078616aa00fc25500461f1c0cd821f04ae0d941bd81ab000204ec03a80bf03263f643f48f2d0b0218ac3f6946d04820e4400f8339066a05740b0815f05724f5c36a80970815007e011863f04aa16041bd81ab0f8e066c31583651fb21fb4a3684030ee60af430883570786060c00f8285052101d62c0862b1fb21fb4a36877304821fa43378611096a058c0988abd07860aec15c85ab044a51bc13783dd053a11ba015c7c7033606ac1b8813b1e32081403a802b0d2a02fc241807e80570efc0cd81ab06e20f5c23f807f032603a49fc85390ce21fac3bd802a80ff06ac0cd9427017d01d6577813c80c325f44bb888712f1017631081e905b5016633594c90eee1dc2021c32706ba0b443b7803fa45e4be401e82b68073004c0078042803310342388895277a4acc2308637204e17e2001c003218a0aa2001c2f9218a000c1578019002600e44a2803f1cea11ac49e403f80060abc00c80391286018400c82af060e) (ReplayFast.packedGroup 6 0x211c425801100461f7c3ee87d70ee61d847f6800112ee120c79180890942128c203890d00421bfc35440218ea63ff41d3829b0b8e191200bc0150012000c0258021039a005c3eb8f1f055602540cb879a803b07040df852b002a154428580090c1a0074001804b04c201340e6854f096e008400b87df0fc21dcc36d86430c8e156c2de83ed044645f4a8884a510da464a010c01500960924044815d1d7d00760de852b002a154400380090c1a00443ef87d70fc21dcc7f68f1f0db6190c2ad85bd09c6009424d9161025605740cb917d0f3608a44c386210d264c1c2a68687258600740104025800e111a011c0150cd6111a008c007002a00440044017802a442c00089aa8023442ca64897f01be25da003c01502c600040038089002d001e00a81630002001c04a83311352275c31d891905122364a19852506ca1b22003c1630662002400a800d000e025407a40078012000400a860d001a11c40b1841f0f162284452892313660904a1d866b006e236412f87cf20321f7c21585df080e102429282df06da1eb4391865105720aec44a914900f2001c1df85af13c9003631d802d007100260008009006600540088023134e270ca6487df0ee600344a1862d2a3651c2006c00d0012008c4d380150022270ca64803308d61f8436d83c7136a4c1c335800312f60e044b29455122d008e008800d000600cc00a80230a5626a4a63897c804700cc88b89771352005e02f891280230abc006c015002200340048033014200044d3401185560036006801500660024306868924461f7c3eb87650ee6004400b9117080a4f6c011830f0a6e048c4f286290f6e191c1298922804700cc00a860d2446005c3eb8fed273e057488b85372816456c4c34017802a183491187d71e3e00244e68027002a183491187df0ee6004400489cd28de16f4012800d0cd600ec4e38fdb20ba0b5401e8023002d00f6a6d89cc80771dcc00a860d001227349ff946e804b0054306803324461f5c78f87df0ee600242929117139a18aca6794ab0f7640241b289b50ce6271c4b281250591004600a860d24461f5c78f800d001200444e680250a4a15040644025801200444e68467002a183491187d71e3e00340128051004f52f44da4025801200444e68467002a183491187d71e3e003433589c71fb64024187801786e20b24a6d897b26660c2c8cc40118066005430692230fae3fb488b939f02ba004400b940b06ea261a00bc009061d004601980110029003600a8033001200344e189d7002314dc88b400d802a002425982610066201c235860d24461f8436d87d71e3e445c788855f139a114ca6094ce801300540008005001a0024001816d04c2275c4d98f3100ee270408689708013003400080050066005400489d71366105c008826713810046a6487e10db611ac1e340098002001400b854b0c7625dc4d48033002a1b241b28009042626b403289ab010e0acc1d7891280130004002801713522694007854b205600444bb86870b7a00944b0800900f90096000863b0a961b241b2806b002a18341c0893f0c5a190c3e083011225005e00280010066005430692230fc21b6c3ef87730eca1e9c3ee806b0c76152c1a2902b0022005c06c83bc802f0054335860d001e1a1c2de902f0c861774314862d095a005c24083b3078e259c4a289cf2676274200bc9b9249626ea006c0150c56000400280330c1a005c4d4886d10d200ec79a89a5108620e4338852d07d21fb43f5864d0092018c06687730e62019c9208961001a0ddc8c240179e6a00cc3578005084e005486b87d71e3e1f7c3b9862b29561ac480489b70ce626ec92089630b7a47d41994015804a03a400b819b004e045ca5687eb0ef614b4338800102763f8c00a820a804f015400b819b004a03a403686710c56000409d80270d2e00d401e803321860d9417f807a807b0d7415f80e9090a066c0368671005207b403d910f1eb205740b287eb0fde1dec3848471005f06ec1c5806e805300d41ae8697036e0adc02e8042804f000409d802501d2005c0cd86710c5606ac0808749043a0f141ab81ed00660c9c8b3917108e200fa012c017033600940138117000a14dc05f4027804a005c298819a804b09540138015005206ac1208005017e13dc0128611002e066c31594cf0f161fb43f483570f4e3cb41928001064e0af49f5916700d2011c09d922f0b7a0764019859105b600f412d4015802e098400a4029804e056409d8025002e066c27b8005017e09e4019854108e210349fb8895003e0f3c0538177030a484c0774027804a095400b819b0c5607b47ac87e91e5a009c05f8199035600a408b84f7006a050c1ae802b031900a600b819b000204ec02d8abc804f005c012800504c250ac1c385471da9009600b819b004a02fc0028261002a01ea012c017033618ac01286b1201219cc0e281ed02020de434e81e0804b005c0cd87e91f96009c08b84f70052005c012819a8053150409d8fe9006611c420693f7003e05dc0a78100804f0d9400b819b0aa20984038801523420a92012c10102b201ea00bc017001e000c0d582550482000402283a1022e04ec05f869302c614ac094802922c207b47c5878f064e08bc1d483650e4e4ea40f04017802e0abc08b4017804e18f400181ab04aa090402980010276011405f86af002e)) (q (ReplayFast.packedGroup 5 0x86006801d002e003c34a80f50002006c8b48309064e0af40c9838504220a04106831306761eca00fc00d002e003c1c48308803b00140074017801e00340028260801f00340088007002a2734315800b122d0036000801d002a001c00b89a70cd60044004800d1386245ca2a94c912ca1f743f093bb07021d8436d854d136a003c02c83c70b96040c233839f27d64fbc2eb85992001007600a8007002e269c3358011001218344a1862d0486245ca8d943b04ba1f7c0ec8fc10b7a18ec8f189c506da16fc05189c6802f004400a806b002e1fc400e893f06da244c316860d05320c04076401d802a0024489854b205249b4158836502ba07aca7486211355005e00880190fbe1f5c00b87731e960024997800f00d6005400e8941122a44d4a0b8962803b0054306862d0c8616f40274019a992005200bc0150cd6001403580110fbe1f843b986db078e005c4b394551231005e004932f001e001403580150c1a4fac2de86430c5218b44e8831712890046003801512f600044bb801112f2005c002806b12fa10eca64401780020044003897b002a261c00280608023127c003c009000e004400b897d003200344c340198022001c00b897d0012005400c8979000225dca0d866f01cd006600a8007002e507c2234017802a006400b837502ba025200cc00300020d7415f80090022275c00b8375006a13dc03482db081a4fdc2a08177003d005e00a801d002e00440008019136e507c4d4401986ba0afc0008009081a11c400f80a9003218fc1248ebf02ee05ec2bb944508f1007600480030022005430689d7138200044d992230fae3fb401494d30a1d005e00180170012142c2a78525002a183400089b324461f5c7f6916102ba00a48ad40178a4a005c00e80011349007600a862b0106041c1b2815d2281005e00a862b0012000c285854f08e21494338941f0e7e12143f587ef0ef61c24000835d00ae00a48ad896102ba05940174011800e14ac00b85df0c5618a400e8011130e26043eb8fed0a1a1ed423f89790a9a08b200ec0170c56177c29580150aa2142c0048003009601340e6854f13be442c3eb8fed0061005e00a8017003a012c2a8800304c214ac124860d1c0a01fc75f815d02ee05e436e834712450076295801700221f8436d855d09c61f5c78f8551000e00744c3826126ca45a44ad401d800e24342958017002a00443f086db0abe119c2ae87d70e0a1f7c3d887270fba002420680230aa21a2431d800112ee04ac2418041260e1534056836500e6116c13881b913020efc49c838112b6450c33a8180802f14ac00a80070012107c30681bf038200742368559002e) (ReplayFast.packedGroup 3 0x980050006001c00a800105f2269c4e6866b00122594a6d944a8013001c002800300120be41ae80010d2e4ccc19284af04c200a419381db22ce45c427b82d506ea00ac224817b08e5001600a800d001e000400b81930016244c48a88870009002e00a800d0c56002c0084017802a0034000862b0022005c489872912c1005e00b87e90db20062002c0051231005e00a800d0c560044933800b1211003600b800f001a004400a801d003e25c407a89230002006c4d981510cd650ec4e087dd163a110200fc017001e1a5400f8021064e0af40c983852799))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok28195 : (runProg 6 (evenMask 217) (s28195,get4 s28195 0) p28195).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit112466.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H2_R1_H1_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1.H2 := by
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
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z13 := (m.upC 0 0 [4, 16] (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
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
  have Z144 := (m.upC 3 0 [2, 7] (by decide))
  have Z146 := (m.upC 3 0 [2, 19] (by decide))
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
  have Z263 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z269 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z277 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z281 := (m.sepC 6 (by decide))
  have Z289 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z295 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z304 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z310 := (m.upC 6 1 [7, 4, 22] (by decide))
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
  have Z465 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z466 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z478 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z485 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z500 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z505 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z506 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z512 := (m.upC 10 0 [14, 26, 42] (by decide))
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
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z611 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z613 := (m.upC 12 0 [14, 4, 28] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z633 := (m.upC 12 1 [13, 4, 28] (by decide))
  have Z634 := (m.upC 12 1 [13, 4, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [4, 28, 44] (by decide))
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
  have Z700 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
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
  have Z722 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z723 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z724 := (m.upC 14 0 [10, 30, 46] (by decide))
  have Z725 := (m.upC 14 0 [6, 30, 46] (by decide))
  have Z730 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z731 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z765 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z767 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z784 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z797 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z851 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z889 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z890 := (m.lowC 17 0 [19, 21, 25, 1, 49] (by decide))
  have Z892 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z905 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z930 := (m.upC 18 0 [16, 22, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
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
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1043 := (m.upC 20 0 [28, 4, 52] (by decide))
  have Z1062 := (m.upC 20 1 [22, 16, 52] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1090 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1093 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1099 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1134 := (m.upC 22 0 [23, 18, 30] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1157 := (m.upC 22 1 [23, 20, 30] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1160 := (m.upC 22 1 [23, 18, 30] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1163 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1166 := (m.upC 22 1 [20, 18, 30] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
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
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1208 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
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
  have Z1315 := (m.upC 25 1 [24, 27, 29] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1320 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1346 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1347 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1368 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1419 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
  have Z1420 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1450 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1474 := (m.upC 28 1 [29, 30, 24] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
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
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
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
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1694 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1700 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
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
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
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
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2011 := (m.upC 38 1 [39, 46, 54] (by decide))
  have Z2012 := (m.upC 38 1 [39, 46, 6] (by decide))
  have Z2018 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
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
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2060 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2065 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2123 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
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
  have Z2216 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2228 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2282 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2284 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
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
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2486 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2488 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2490 := (m.upC 47 1 [46, 63, 15] (by decide))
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
  have Z2598 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2599 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2605 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2610 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2639 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2667 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2669 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2673 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2678 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2679 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2690 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2691 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2701 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2706 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2707 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2715 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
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
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2756 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2759 := (m.upC 53 0 [52, 49, 37] (by decide))
  have Z2760 := (m.upC 53 0 [52, 49, 21] (by decide))
  have Z2761 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2763 := (m.upC 53 0 [52, 37, 21] (by decide))
  have Z2784 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2785 := (m.upC 53 1 [52, 49, 37] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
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
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2914 := (m.upC 56 0 [57, 58] (by decide))
  have Z2917 := (m.upC 56 0 [57, 40] (by decide))
  have Z2918 := (m.upC 56 0 [57, 24] (by decide))
  have Z2921 := (m.upC 56 0 [58, 40] (by decide))
  have Z2922 := (m.upC 56 0 [58, 24] (by decide))
  have Z2926 := (m.upC 56 0 [48, 40] (by decide))
  have Z2927 := (m.upC 56 0 [48, 24] (by decide))
  have Z2928 := (m.upC 56 0 [40, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2939 := (m.upC 56 1 [60, 48] (by decide))
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
  have Z2941 := (m.upC 56 1 [60, 24] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2951 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2954 := (m.upC 57 0 [56, 49, 41] (by decide))
  have Z3010 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3014 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3110 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3116 := (m.upC 60 0 [62, 56, 52] (by decide))
  have Z3122 := (m.upC 60 0 [56, 52, 44] (by decide))
  have Z3123 := (m.upC 60 0 [56, 52, 28] (by decide))
  have Z3136 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3142 := (m.upC 60 1 [62, 56, 52] (by decide))
  have Z3148 := (m.upC 60 1 [56, 52, 44] (by decide))
  have Z3149 := (m.upC 60 1 [56, 52, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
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
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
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
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3583 := (m.bitC 27 2 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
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
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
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
  have Z3922 := (m.poolC true [31] [1, 2] 0 1 (by decide))
  have Z3966 := (m.poolC true [61] [1, 2] 0 1 (by decide))
  have Z4136 := (m.poolC true [21, 28] [2] 0 1 (by decide))
  have Z4137 := (m.poolC true [21, 31] [1] 0 0 (by decide))
  have Z4138 := (m.poolC true [21, 31] [1] 1 0 (by decide))
  have Z4140 := (m.poolC true [21, 31] [2] 0 1 (by decide))
  have Z4142 := (m.poolC true [21, 37] [1] 1 0 (by decide))
  have Z4152 := (m.poolC true [21, 41] [2] 0 1 (by decide))
  have Z4154 := (m.poolC true [21, 42] [1] 1 0 (by decide))
  have Z4158 := (m.poolC true [21, 44] [1] 1 0 (by decide))
  have Z4166 := (m.poolC true [21, 49] [1] 1 0 (by decide))
  have Z4168 := (m.poolC true [21, 49] [2] 0 1 (by decide))
  have Z4175 := (m.poolC true [21, 55] [2] 0 0 (by decide))
  have Z4184 := (m.poolC true [21, 61] [2] 0 1 (by decide))
  have Z4200 := (m.poolC true [22, 28] [2] 0 1 (by decide))
  have Z4202 := (m.poolC true [22, 31] [1] 1 0 (by decide))
  have Z4204 := (m.poolC true [22, 31] [2] 0 1 (by decide))
  have Z4206 := (m.poolC true [22, 37] [1] 1 0 (by decide))
  have Z4208 := (m.poolC true [22, 37] [2] 0 1 (by decide))
  have Z4214 := (m.poolC true [22, 41] [1] 1 0 (by decide))
  have Z4216 := (m.poolC true [22, 41] [2] 0 1 (by decide))
  have Z4218 := (m.poolC true [22, 42] [1] 1 0 (by decide))
  have Z4228 := (m.poolC true [22, 47] [2] 0 1 (by decide))
  have Z4230 := (m.poolC true [22, 49] [1] 1 0 (by decide))
  have Z4232 := (m.poolC true [22, 49] [2] 0 1 (by decide))
  have Z4234 := (m.poolC true [22, 50] [1] 1 0 (by decide))
  have Z4236 := (m.poolC true [22, 50] [2] 0 1 (by decide))
  have Z4237 := (m.poolC true [22, 55] [1] 0 0 (by decide))
  have Z4239 := (m.poolC true [22, 55] [2] 0 0 (by decide))
  have Z4240 := (m.poolC true [22, 55] [2] 0 1 (by decide))
  have Z4248 := (m.poolC true [22, 61] [2] 0 1 (by decide))
  have Z4314 := (m.poolC true [26, 28] [1] 1 0 (by decide))
  have Z4318 := (m.poolC true [26, 31] [1] 1 0 (by decide))
  have Z4320 := (m.poolC true [26, 31] [2] 0 1 (by decide))
  have Z4322 := (m.poolC true [26, 37] [1] 1 0 (by decide))
  have Z4334 := (m.poolC true [26, 42] [1] 1 0 (by decide))
  have Z4338 := (m.poolC true [26, 44] [1] 1 0 (by decide))
  have Z4342 := (m.poolC true [26, 47] [1] 1 0 (by decide))
  have Z4344 := (m.poolC true [26, 47] [2] 0 1 (by decide))
  have Z4346 := (m.poolC true [26, 49] [1] 1 0 (by decide))
  have Z4354 := (m.poolC true [26, 55] [1] 1 0 (by decide))
  have Z4362 := (m.poolC true [26, 61] [1] 1 0 (by decide))
  have Z4369 := (m.poolC true [28, 31] [1] 0 0 (by decide))
  have Z4370 := (m.poolC true [28, 31] [1] 1 0 (by decide))
  have Z4371 := (m.poolC true [28, 31] [2] 0 0 (by decide))
  have Z4372 := (m.poolC true [28, 31] [2] 0 1 (by decide))
  have Z4376 := (m.poolC true [28, 37] [2] 0 1 (by decide))
  have Z4382 := (m.poolC true [28, 41] [1] 1 0 (by decide))
  have Z4384 := (m.poolC true [28, 41] [2] 0 1 (by decide))
  have Z4396 := (m.poolC true [28, 47] [2] 0 1 (by decide))
  have Z4400 := (m.poolC true [28, 49] [2] 0 1 (by decide))
  have Z4404 := (m.poolC true [28, 50] [2] 0 1 (by decide))
  have Z4408 := (m.poolC true [28, 55] [2] 0 1 (by decide))
  have Z4414 := (m.poolC true [28, 61] [1] 1 0 (by decide))
  have Z4416 := (m.poolC true [28, 61] [2] 0 1 (by decide))
  have Z4421 := (m.poolC true [31, 37] [1] 0 0 (by decide))
  have Z4422 := (m.poolC true [31, 37] [1] 1 0 (by decide))
  have Z4423 := (m.poolC true [31, 37] [2] 0 0 (by decide))
  have Z4424 := (m.poolC true [31, 37] [2] 0 1 (by decide))
  have Z4429 := (m.poolC true [31, 41] [1] 0 0 (by decide))
  have Z4430 := (m.poolC true [31, 41] [1] 1 0 (by decide))
  have Z4431 := (m.poolC true [31, 41] [2] 0 0 (by decide))
  have Z4432 := (m.poolC true [31, 41] [2] 0 1 (by decide))
  have Z4433 := (m.poolC true [31, 42] [1] 0 0 (by decide))
  have Z4434 := (m.poolC true [31, 42] [1] 1 0 (by decide))
  have Z4436 := (m.poolC true [31, 42] [2] 0 1 (by decide))
  have Z4437 := (m.poolC true [31, 44] [1] 0 0 (by decide))
  have Z4438 := (m.poolC true [31, 44] [1] 1 0 (by decide))
  have Z4440 := (m.poolC true [31, 44] [2] 0 1 (by decide))
  have Z4441 := (m.poolC true [31, 47] [1] 0 0 (by decide))
  have Z4442 := (m.poolC true [31, 47] [1] 1 0 (by decide))
  have Z4443 := (m.poolC true [31, 47] [2] 0 0 (by decide))
  have Z4444 := (m.poolC true [31, 47] [2] 0 1 (by decide))
  have Z4445 := (m.poolC true [31, 49] [1] 0 0 (by decide))
  have Z4446 := (m.poolC true [31, 49] [1] 1 0 (by decide))
  have Z4447 := (m.poolC true [31, 49] [2] 0 0 (by decide))
  have Z4448 := (m.poolC true [31, 49] [2] 0 1 (by decide))
  have Z4449 := (m.poolC true [31, 50] [1] 0 0 (by decide))
  have Z4450 := (m.poolC true [31, 50] [1] 1 0 (by decide))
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
  have Z4474 := (m.poolC true [37, 41] [1] 1 0 (by decide))
  have Z4476 := (m.poolC true [37, 41] [2] 0 1 (by decide))
  have Z4478 := (m.poolC true [37, 42] [1] 1 0 (by decide))
  have Z4480 := (m.poolC true [37, 42] [2] 0 1 (by decide))
  have Z4486 := (m.poolC true [37, 47] [1] 1 0 (by decide))
  have Z4488 := (m.poolC true [37, 47] [2] 0 1 (by decide))
  have Z4496 := (m.poolC true [37, 50] [2] 0 1 (by decide))
  have Z4500 := (m.poolC true [37, 55] [2] 0 1 (by decide))
  have Z4508 := (m.poolC true [37, 61] [2] 0 1 (by decide))
  have Z4556 := (m.poolC true [41, 42] [2] 0 1 (by decide))
  have Z4558 := (m.poolC true [41, 44] [1] 1 0 (by decide))
  have Z4564 := (m.poolC true [41, 47] [2] 0 1 (by decide))
  have Z4566 := (m.poolC true [41, 49] [1] 1 0 (by decide))
  have Z4567 := (m.poolC true [41, 49] [2] 0 0 (by decide))
  have Z4570 := (m.poolC true [41, 50] [1] 1 0 (by decide))
  have Z4572 := (m.poolC true [41, 50] [2] 0 1 (by decide))
  have Z4576 := (m.poolC true [41, 55] [2] 0 1 (by decide))
  have Z4584 := (m.poolC true [41, 61] [2] 0 1 (by decide))
  have Z4590 := (m.poolC true [42, 44] [1] 1 0 (by decide))
  have Z4592 := (m.poolC true [42, 44] [2] 0 1 (by decide))
  have Z4594 := (m.poolC true [42, 47] [1] 1 0 (by decide))
  have Z4596 := (m.poolC true [42, 47] [2] 0 1 (by decide))
  have Z4598 := (m.poolC true [42, 49] [1] 1 0 (by decide))
  have Z4600 := (m.poolC true [42, 49] [2] 0 1 (by decide))
  have Z4602 := (m.poolC true [42, 50] [1] 1 0 (by decide))
  have Z4608 := (m.poolC true [42, 55] [2] 0 1 (by decide))
  have Z4614 := (m.poolC true [42, 61] [1] 1 0 (by decide))
  have Z4616 := (m.poolC true [42, 61] [2] 0 1 (by decide))
  have Z4622 := (m.poolC true [44, 47] [1] 1 0 (by decide))
  have Z4624 := (m.poolC true [44, 47] [2] 0 1 (by decide))
  have Z4626 := (m.poolC true [44, 49] [1] 1 0 (by decide))
  have Z4630 := (m.poolC true [44, 50] [1] 1 0 (by decide))
  have Z4632 := (m.poolC true [44, 50] [2] 0 1 (by decide))
  have Z4636 := (m.poolC true [44, 55] [2] 0 1 (by decide))
  have Z4642 := (m.poolC true [44, 61] [1] 1 0 (by decide))
  have Z4650 := (m.poolC true [47, 49] [1] 1 0 (by decide))
  have Z4652 := (m.poolC true [47, 49] [2] 0 1 (by decide))
  have Z4654 := (m.poolC true [47, 50] [1] 1 0 (by decide))
  have Z4656 := (m.poolC true [47, 50] [2] 0 1 (by decide))
  have Z4660 := (m.poolC true [47, 55] [2] 0 1 (by decide))
  have Z4668 := (m.poolC true [47, 61] [2] 0 1 (by decide))
  have Z4676 := (m.poolC true [49, 50] [2] 0 1 (by decide))
  have Z4678 := (m.poolC true [49, 55] [1] 1 0 (by decide))
  have Z4680 := (m.poolC true [49, 55] [2] 0 1 (by decide))
  have Z4688 := (m.poolC true [49, 61] [2] 0 1 (by decide))
  have Z4704 := (m.poolC true [50, 61] [2] 0 1 (by decide))
  have Z4716 := (m.poolC true [55, 61] [2] 0 1 (by decide))
  have Z5071 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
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
  have Z5137 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [21, 44, 61] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [22, 28, 31] [] 0 0 (by decide))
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
  have Z5254 := (m.poolC true [22, 37, 55] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [22, 49, 55] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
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
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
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
  have Z5553 := (m.poolC true [28, 42, 49] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [28, 42, 55] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [28, 44, 49] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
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
  have Z5619 := (m.poolC true [31, 42, 49] [] 0 0 (by decide))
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
  have Z5666 := (m.poolC true [37, 41, 49] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [37, 42, 50] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [41, 42, 50] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [41, 49, 62] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 61] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 55, 62] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [5, 6] [48] 1 0 (by decide))
  have Z5970 := (m.poolC false [5, 15] [48] 1 0 (by decide))
  have Z5974 := (m.poolC false [5, 17] [48] 1 0 (by decide))
  have Z5978 := (m.poolC false [5, 18] [48] 1 0 (by decide))
  have Z5982 := (m.poolC false [5, 23] [48] 1 0 (by decide))
  have Z5984 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6002 := (m.poolC false [5, 34] [48] 1 0 (by decide))
  have Z6006 := (m.poolC false [5, 39] [48] 1 0 (by decide))
  have Z6010 := (m.poolC false [5, 43] [48] 1 0 (by decide))
  have Z6014 := (m.poolC false [5, 45] [48] 1 0 (by decide))
  have Z6018 := (m.poolC false [5, 46] [48] 1 0 (by decide))
  have Z6022 := (m.poolC false [5, 51] [48] 1 0 (by decide))
  have Z6026 := (m.poolC false [5, 63] [48] 1 0 (by decide))
  have Z6034 := (m.poolC false [6, 10] [48] 1 0 (by decide))
  have Z6038 := (m.poolC false [6, 12] [48] 1 0 (by decide))
  have Z6042 := (m.poolC false [6, 15] [48] 1 0 (by decide))
  have Z6046 := (m.poolC false [6, 17] [48] 1 0 (by decide))
  have Z6050 := (m.poolC false [6, 18] [48] 1 0 (by decide))
  have Z6066 := (m.poolC false [6, 30] [48] 1 0 (by decide))
  have Z6074 := (m.poolC false [6, 34] [48] 1 0 (by decide))
  have Z6078 := (m.poolC false [6, 39] [48] 1 0 (by decide))
  have Z6082 := (m.poolC false [6, 43] [48] 1 0 (by decide))
  have Z6086 := (m.poolC false [6, 45] [48] 1 0 (by decide))
  have Z6090 := (m.poolC false [6, 46] [48] 1 0 (by decide))
  have Z6094 := (m.poolC false [6, 51] [48] 1 0 (by decide))
  have Z6098 := (m.poolC false [6, 63] [48] 1 0 (by decide))
  have Z6110 := (m.poolC false [9, 15] [48] 1 0 (by decide))
  have Z6114 := (m.poolC false [9, 17] [48] 1 0 (by decide))
  have Z6142 := (m.poolC false [9, 34] [48] 1 0 (by decide))
  have Z6146 := (m.poolC false [9, 39] [48] 1 0 (by decide))
  have Z6150 := (m.poolC false [9, 43] [48] 1 0 (by decide))
  have Z6154 := (m.poolC false [9, 45] [48] 1 0 (by decide))
  have Z6166 := (m.poolC false [9, 63] [48] 1 0 (by decide))
  have Z6168 := (m.poolC false [9, 63] [60] 0 1 (by decide))
  have Z6170 := (m.poolC false [10, 12] [48] 1 0 (by decide))
  have Z6174 := (m.poolC false [10, 15] [48] 1 0 (by decide))
  have Z6182 := (m.poolC false [10, 18] [48] 1 0 (by decide))
  have Z6194 := (m.poolC false [10, 29] [48] 1 0 (by decide))
  have Z6206 := (m.poolC false [10, 34] [48] 1 0 (by decide))
  have Z6210 := (m.poolC false [10, 39] [48] 1 0 (by decide))
  have Z6213 := (m.poolC false [10, 43] [48] 0 0 (by decide))
  have Z6214 := (m.poolC false [10, 43] [48] 1 0 (by decide))
  have Z6218 := (m.poolC false [10, 45] [48] 1 0 (by decide))
  have Z6222 := (m.poolC false [10, 46] [48] 1 0 (by decide))
  have Z6226 := (m.poolC false [10, 51] [48] 1 0 (by decide))
  have Z6234 := (m.poolC false [12, 15] [48] 1 0 (by decide))
  have Z6238 := (m.poolC false [12, 17] [48] 1 0 (by decide))
  have Z6242 := (m.poolC false [12, 18] [48] 1 0 (by decide))
  have Z6258 := (m.poolC false [12, 30] [48] 1 0 (by decide))
  have Z6266 := (m.poolC false [12, 34] [48] 1 0 (by decide))
  have Z6270 := (m.poolC false [12, 39] [48] 1 0 (by decide))
  have Z6274 := (m.poolC false [12, 43] [48] 1 0 (by decide))
  have Z6278 := (m.poolC false [12, 45] [48] 1 0 (by decide))
  have Z6282 := (m.poolC false [12, 46] [48] 1 0 (by decide))
  have Z6286 := (m.poolC false [12, 51] [48] 1 0 (by decide))
  have Z6294 := (m.poolC false [15, 17] [48] 1 0 (by decide))
  have Z6298 := (m.poolC false [15, 18] [48] 1 0 (by decide))
  have Z6302 := (m.poolC false [15, 23] [48] 1 0 (by decide))
  have Z6306 := (m.poolC false [15, 27] [48] 1 0 (by decide))
  have Z6310 := (m.poolC false [15, 29] [48] 1 0 (by decide))
  have Z6314 := (m.poolC false [15, 30] [48] 1 0 (by decide))
  have Z6318 := (m.poolC false [15, 33] [48] 1 0 (by decide))
  have Z6322 := (m.poolC false [15, 34] [48] 1 0 (by decide))
  have Z6326 := (m.poolC false [15, 39] [48] 1 0 (by decide))
  have Z6330 := (m.poolC false [15, 43] [48] 1 0 (by decide))
  have Z6334 := (m.poolC false [15, 45] [48] 1 0 (by decide))
  have Z6338 := (m.poolC false [15, 46] [48] 1 0 (by decide))
  have Z6342 := (m.poolC false [15, 51] [48] 1 0 (by decide))
  have Z6346 := (m.poolC false [15, 63] [48] 1 0 (by decide))
  have Z6350 := (m.poolC false [17, 18] [48] 1 0 (by decide))
  have Z6354 := (m.poolC false [17, 23] [48] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 27] [48] 1 0 (by decide))
  have Z6378 := (m.poolC false [17, 39] [48] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 45] [48] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 51] [48] 1 0 (by decide))
  have Z6398 := (m.poolC false [17, 63] [48] 1 0 (by decide))
  have Z6402 := (m.poolC false [18, 23] [48] 1 0 (by decide))
  have Z6406 := (m.poolC false [18, 27] [48] 1 0 (by decide))
  have Z6410 := (m.poolC false [18, 29] [48] 1 0 (by decide))
  have Z6414 := (m.poolC false [18, 30] [48] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 34] [48] 1 0 (by decide))
  have Z6426 := (m.poolC false [18, 39] [48] 1 0 (by decide))
  have Z6434 := (m.poolC false [18, 45] [48] 1 0 (by decide))
  have Z6442 := (m.poolC false [18, 51] [48] 1 0 (by decide))
  have Z6446 := (m.poolC false [18, 63] [48] 1 0 (by decide))
  have Z6450 := (m.poolC false [23, 27] [48] 1 0 (by decide))
  have Z6462 := (m.poolC false [23, 33] [48] 1 0 (by decide))
  have Z6470 := (m.poolC false [23, 39] [48] 1 0 (by decide))
  have Z6478 := (m.poolC false [23, 45] [48] 1 0 (by decide))
  have Z6486 := (m.poolC false [23, 51] [48] 1 0 (by decide))
  have Z6490 := (m.poolC false [23, 63] [48] 1 0 (by decide))
  have Z6492 := (m.poolC false [23, 63] [60] 0 1 (by decide))
  have Z6494 := (m.poolC false [27, 29] [48] 1 0 (by decide))
  have Z6502 := (m.poolC false [27, 33] [48] 1 0 (by decide))
  have Z6506 := (m.poolC false [27, 34] [48] 1 0 (by decide))
  have Z6510 := (m.poolC false [27, 39] [48] 1 0 (by decide))
  have Z6512 := (m.poolC false [27, 39] [60] 0 1 (by decide))
  have Z6514 := (m.poolC false [27, 43] [48] 1 0 (by decide))
  have Z6518 := (m.poolC false [27, 45] [48] 1 0 (by decide))
  have Z6526 := (m.poolC false [27, 51] [48] 1 0 (by decide))
  have Z6532 := (m.poolC false [27, 63] [60] 0 1 (by decide))
  have Z6554 := (m.poolC false [29, 45] [48] 1 0 (by decide))
  have Z6578 := (m.poolC false [30, 39] [48] 1 0 (by decide))
  have Z6586 := (m.poolC false [30, 45] [48] 1 0 (by decide))
  have Z6590 := (m.poolC false [30, 46] [48] 1 0 (by decide))
  have Z6594 := (m.poolC false [30, 51] [48] 1 0 (by decide))
  have Z6600 := (m.poolC false [30, 63] [60] 0 1 (by decide))
  have Z6606 := (m.poolC false [33, 39] [48] 1 0 (by decide))
  have Z6614 := (m.poolC false [33, 45] [48] 1 0 (by decide))
  have Z6622 := (m.poolC false [33, 51] [48] 1 0 (by decide))
  have Z6626 := (m.poolC false [33, 63] [48] 1 0 (by decide))
  have Z6630 := (m.poolC false [34, 39] [48] 1 0 (by decide))
  have Z6634 := (m.poolC false [34, 43] [48] 1 0 (by decide))
  have Z6638 := (m.poolC false [34, 45] [48] 1 0 (by decide))
  have Z6642 := (m.poolC false [34, 46] [48] 1 0 (by decide))
  have Z6646 := (m.poolC false [34, 51] [48] 1 0 (by decide))
  have Z6650 := (m.poolC false [34, 63] [48] 1 0 (by decide))
  have Z6654 := (m.poolC false [39, 43] [48] 1 0 (by decide))
  have Z6658 := (m.poolC false [39, 45] [48] 1 0 (by decide))
  have Z6662 := (m.poolC false [39, 46] [48] 1 0 (by decide))
  have Z6666 := (m.poolC false [39, 51] [48] 1 0 (by decide))
  have Z6670 := (m.poolC false [39, 63] [48] 1 0 (by decide))
  have Z6672 := (m.poolC false [39, 63] [60] 0 1 (by decide))
  have Z6674 := (m.poolC false [43, 45] [48] 1 0 (by decide))
  have Z6678 := (m.poolC false [43, 46] [48] 1 0 (by decide))
  have Z6682 := (m.poolC false [43, 51] [48] 1 0 (by decide))
  have Z6686 := (m.poolC false [43, 63] [48] 1 0 (by decide))
  have Z6690 := (m.poolC false [45, 46] [48] 1 0 (by decide))
  have Z6694 := (m.poolC false [45, 51] [48] 1 0 (by decide))
  have Z6697 := (m.poolC false [45, 63] [48] 0 0 (by decide))
  have Z6698 := (m.poolC false [45, 63] [48] 1 0 (by decide))
  have Z6700 := (m.poolC false [45, 63] [60] 0 1 (by decide))
  have Z6710 := (m.poolC false [51, 63] [48] 1 0 (by decide))
  have Z6713 := (m.poolC false [5, 6, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [5, 6, 10] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [5, 6, 30] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [5, 6, 46] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [5, 6, 63] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [5, 9, 10] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [5, 9, 63] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [5, 10, 15] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [5, 10, 23] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [5, 10, 45] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [5, 10, 46] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [5, 10, 51] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [5, 10, 63] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [5, 12, 23] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [5, 15, 45] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [5, 15, 46] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [5, 17, 30] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [5, 23, 30] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [5, 23, 46] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [5, 27, 45] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [5, 29, 30] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [5, 30, 45] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [5, 30, 63] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [5, 33, 46] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [5, 34, 63] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [5, 39, 45] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [5, 43, 45] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [5, 45, 46] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [5, 45, 51] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [5, 45, 63] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [6, 9, 10] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [6, 9, 12] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [6, 9, 15] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [6, 9, 23] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [6, 9, 30] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [6, 9, 39] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [6, 9, 43] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [6, 9, 46] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [6, 9, 51] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [6, 9, 63] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [6, 10, 12] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [6, 10, 15] [] 0 0 (by decide))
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
  have Z6923 := (m.poolC false [6, 12, 30] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [6, 12, 39] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [6, 12, 43] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [6, 12, 45] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [6, 12, 63] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [6, 15, 17] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [6, 15, 27] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [6, 15, 30] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [6, 15, 43] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [6, 15, 45] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [6, 15, 46] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [6, 15, 51] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [6, 17, 23] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [6, 17, 30] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [6, 18, 45] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [6, 18, 63] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [6, 23, 27] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [6, 23, 30] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [6, 23, 33] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [6, 23, 43] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [6, 23, 45] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [6, 23, 46] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [6, 23, 51] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [6, 27, 46] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [6, 27, 63] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [6, 30, 34] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [6, 30, 43] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [6, 30, 45] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [6, 30, 51] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [6, 30, 63] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [6, 33, 45] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [6, 33, 63] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [6, 34, 63] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [6, 39, 43] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [6, 39, 45] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [6, 39, 51] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [6, 43, 45] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [6, 43, 46] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [6, 43, 51] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [6, 43, 63] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [6, 45, 46] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [6, 45, 63] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [6, 46, 51] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [6, 46, 63] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [6, 51, 63] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 10, 12] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [9, 10, 23] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 10, 30] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 45] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 10, 46] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 10, 63] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [9, 12, 15] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 12, 23] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [9, 12, 30] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 12, 39] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [9, 12, 46] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 12, 63] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 45] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [9, 17, 63] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [9, 18, 39] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [9, 18, 45] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 23, 45] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [9, 23, 46] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 27, 45] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 27, 63] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 29, 46] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [9, 30, 39] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 30, 45] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [9, 30, 46] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 30, 63] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [9, 33, 63] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 34, 45] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 34, 46] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [9, 34, 63] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 39, 45] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [9, 39, 46] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 43, 45] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [9, 43, 46] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 43, 63] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 45, 51] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 45, 63] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 46, 51] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 46, 63] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 51, 63] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [10, 12, 15] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [10, 12, 23] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [10, 12, 33] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [10, 12, 39] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [10, 12, 45] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [10, 12, 51] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [10, 12, 63] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [10, 15, 17] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [10, 15, 30] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 45] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [10, 15, 46] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [10, 15, 63] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [10, 17, 39] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [10, 17, 63] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [10, 18, 30] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [10, 18, 39] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [10, 23, 30] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [10, 23, 45] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [10, 23, 46] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [10, 23, 63] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [10, 27, 63] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 29, 30] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [10, 29, 39] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 29, 46] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [10, 30, 39] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 45] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [10, 30, 51] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [10, 30, 63] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [10, 33, 43] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [10, 33, 45] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [10, 33, 63] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 45] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [10, 39, 45] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [10, 39, 46] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [10, 39, 63] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [10, 43, 46] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [10, 43, 63] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 45, 46] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [10, 45, 51] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [10, 45, 63] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [10, 46, 51] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [10, 46, 63] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [10, 51, 63] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 23] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 45] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [12, 15, 46] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [12, 15, 51] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [12, 15, 63] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [12, 17, 23] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [12, 17, 51] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [12, 17, 63] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [12, 18, 23] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [12, 23, 27] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [12, 23, 30] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 23, 39] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [12, 23, 43] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [12, 23, 45] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [12, 23, 46] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [12, 23, 51] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [12, 23, 63] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [12, 27, 39] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [12, 27, 63] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [12, 30, 43] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [12, 30, 45] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [12, 30, 51] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [12, 30, 63] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [12, 33, 45] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [12, 34, 63] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [12, 39, 45] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [12, 39, 46] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [12, 39, 51] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [12, 39, 63] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [12, 43, 51] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [12, 45, 46] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [12, 45, 63] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [12, 46, 51] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [12, 46, 63] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [12, 51, 63] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [15, 17, 43] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [15, 23, 30] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [15, 23, 45] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [15, 23, 46] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [15, 23, 63] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 27, 45] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 27, 63] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 29, 45] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 30, 43] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 45] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 30, 51] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [15, 30, 63] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 33, 45] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 34, 45] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [15, 34, 63] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 39, 45] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 39, 46] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 43, 45] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 43, 63] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 45, 46] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 45, 51] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 45, 63] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 46, 51] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [15, 46, 63] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 51, 63] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 23, 45] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 27, 45] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 29, 30] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 30, 63] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 33, 63] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 34, 63] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [17, 39, 45] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [17, 45, 46] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 45, 51] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [17, 46, 63] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [18, 23, 45] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 30, 39] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 30, 45] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [18, 30, 46] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 30, 63] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [18, 39, 45] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [18, 39, 46] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 39, 63] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 45, 51] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [18, 51, 63] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [23, 27, 45] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [23, 27, 46] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 29, 30] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 29, 63] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 30, 43] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 30, 45] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 30, 46] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 30, 63] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 33, 45] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [23, 34, 45] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 34, 63] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 39, 45] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 43, 45] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [23, 43, 46] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [23, 45, 46] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [23, 45, 51] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 45, 63] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 46, 63] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [27, 30, 46] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [27, 33, 45] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [27, 39, 45] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [27, 39, 46] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [27, 43, 63] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [27, 45, 46] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [27, 45, 51] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [27, 45, 63] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [27, 46, 51] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [27, 46, 63] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [29, 30, 33] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [29, 30, 39] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [29, 30, 45] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [29, 39, 43] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [29, 39, 51] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [29, 39, 63] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [29, 43, 45] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [29, 43, 46] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [29, 43, 51] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [29, 45, 46] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [29, 45, 63] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [29, 46, 51] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [29, 51, 63] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [30, 33, 45] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [30, 34, 43] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [30, 39, 43] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [30, 39, 45] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [30, 39, 46] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [30, 39, 63] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 43, 45] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [30, 43, 51] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [30, 43, 63] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [30, 45, 46] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [30, 45, 63] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [30, 46, 51] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [30, 46, 63] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [30, 51, 63] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 45] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [33, 34, 63] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [33, 45, 46] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [33, 45, 63] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [33, 46, 63] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [34, 39, 45] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [34, 43, 63] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 45, 46] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [34, 45, 63] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [34, 46, 51] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [34, 46, 63] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [39, 43, 45] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [39, 43, 46] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [39, 45, 46] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [39, 45, 51] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [39, 45, 63] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [39, 46, 51] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [39, 46, 63] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [43, 45, 46] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [43, 45, 51] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [43, 45, 63] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [45, 46, 63] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [45, 51, 63] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [46, 51, 63] [] 0 0 (by decide))
  intro h15 h32 h46 h64 h78 h79 h86 h90 h96 h103 h110 h120 h122 h123 h124
  have u15 := posOk (f:=f) (i:=15) ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mpr h15)
  have u32 := negOk (f:=f) (i:=32) (fun eq => h32 ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mp eq))
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u86 := negOk (f:=f) (i:=86) (fun eq => h86 ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := posOk (f:=f) (i:=90) ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mpr h90)
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := posOk (f:=f) (i:=103) ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mpr h103)
  have u110 := negOk (f:=f) (i:=110) (fun eq => h110 ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
  have u1 := Z1
  have u65 := Z2
  have u4 := Z141
  have u68 := Z142
  have u14 := (R u78 Z652 78)
  have u26 := (R u90 Z1288 90)
  have u39 := (R u103 Z1977 103)
  have u53 := Z2719
  have u117 := Z2720
  have u57 := Z2912
  have u121 := Z2913
  have u60 := (R u124 Z3052 124)
  have good : Claims4 f s28195 := ⟨⟨⟨⟨⟨⟨(R u1 Z8 1),(R Z4152 u86 86),(R u1 Z8 1),(R u1 Z8 1)⟩,⟨Z956,Z5790,Z956,Z956⟩,⟨(R u68 Z1864 68),Z6971,(R u68 Z1864 68),(R u68 Z1864 68)⟩,⟨(R u117 Z2749 117),(R (R Z7483 u46 46) u110 110),(R u117 Z2749 117),(R u117 Z2749 117)⟩⟩,⟨⟨Z175,(R (R Z4443 u32 32) u96 96),Z175,Z175⟩,⟨Z1167,Z6274,Z1167,Z1167⟩,⟨(R u57 Z2086 57),Z7095,(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨(R u124 (R (R Z3099 u122 122) u123 123) 124),(R (R Z7683 u46 46) u110 110),(R u124 (R (R Z3099 u122 122) u123 123) 124),(R u124 (R (R Z3099 u122 122) u123 123) 124)⟩⟩,⟨⟨Z436,Z4688,Z436,Z436⟩,⟨Z1370,Z6646,Z1370,Z1370⟩,⟨(R u124 Z2282 124),(R Z7214 u64 64),(R u124 Z2282 124),(R u124 Z2282 124)⟩,⟨Z3418,(R (R Z7837 u46 46) u110 110),Z3418,Z3418⟩⟩,⟨⟨(R u78 Z689 78),(R (R Z5516 u32 32) u96 96),(R u78 Z689 78),(R u78 Z689 78)⟩,⟨Z1597,(R Z6828 u64 64),Z1597,Z1597⟩,⟨(R u57 (R u53 Z2518 53) 57),(R Z7352 u64 64),(R u57 (R u53 Z2518 53) 57),(R u57 (R u53 Z2518 53) 57)⟩,Z3726⟩⟩,⟨⟨⟨(R u65 Z28 65),Z4230,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u4 Z987 4),Z5978,(R u4 Z987 4),(R u4 Z987 4)⟩,⟨Z1937,(R (R Z7012 u46 46) u110 110),Z1937,Z1937⟩,⟨(R u117 Z2785 117),Z7552,(R u117 Z2785 117),(R u117 Z2785 117)⟩⟩,⟨⟨(R Z253 u14 14),(R (R Z4465 u32 32) u96 96),(R Z253 u14 14),(R Z253 u14 14)⟩,⟨Z1205,Z6342,Z1205,Z1205⟩,⟨(R Z2157 u46 46),Z7134,(R Z2157 u46 46),(R Z2157 u46 46)⟩,⟨(R (R Z3182 u46 46) u64 64),Z7733,(R (R Z3182 u46 46) u64 64),(R (R Z3182 u46 46) u64 64)⟩⟩,⟨⟨(R u15 Z512 15),(R (R (R Z5125 u32 32) u86 86) u96 96),(R u15 Z512 15),(R u15 Z512 15)⟩,⟨(R (R (R Z1420 u26 26) u32 32) u60 60),(R (R (R Z6700 u46 46) u64 64) u110 110),(R (R (R Z1420 u26 26) u32 32) u60 60),(R (R (R Z1420 u26 26) u32 32) u60 60)⟩,⟨(R Z2346 u110 110),Z7260,(R Z2346 u110 110),(R Z2346 u110 110)⟩,Z3527⟩,⟨⟨(R u15 Z713 15),(R (R Z5596 u32 32) u96 96),(R u15 Z713 15),(R u15 Z713 15)⟩,⟨Z1726,(R (R Z6879 u46 46) u110 110),Z1726,Z1726⟩,⟨(R Z2608 u122 122),(R Z7397 u64 64),(R Z2608 u122 122),(R Z2608 u122 122)⟩,Z3775⟩⟩,⟨⟨⟨(R u4 (R u1 Z89 1) 4),Z4346,(R u4 (R u1 Z89 1) 4),(R u4 (R u1 Z89 1) 4)⟩,⟨(R u53 Z1032 53),Z6074,(R u53 Z1032 53),(R u53 Z1032 53)⟩,⟨(R Z1975 u110 110),Z7037,(R Z1975 u110 110),(R Z1975 u110 110)⟩,⟨Z2878,(R (R Z7601 u46 46) u110 110),Z2878,Z2878⟩⟩,⟨⟨(R u4 Z339 4),Z4566,(R u4 Z339 4),(R u4 Z339 4)⟩,⟨(R u121 (R u90 Z1270 90) 121),Z6442,(R u121 (R u90 Z1270 90) 121),(R u121 (R u90 Z1270 90) 121)⟩,⟨Z2210,Z7161,Z2210,Z2210⟩,⟨Z3257,Z7782,Z3257,Z3257⟩⟩,⟨⟨(R u4 Z563 4),(R (R Z5238 u32 32) u96 96),(R u4 Z563 4),(R u4 Z563 4)⟩,⟨Z1475,Z6741,Z1475,Z1475⟩,⟨(R u103 Z2432 103),(R Z7282 u64 64),(R u103 Z2432 103),(R u103 Z2432 103)⟩,Z3591⟩,⟨⟨(R u15 Z767 15),(R (R Z5624 u32 32) u96 96),(R u15 Z767 15),(R u15 Z767 15)⟩,⟨Z1773,Z6906,Z1773,Z1773⟩,⟨Z2669,Z7432,Z2669,Z2669⟩,Z3827⟩⟩,⟨⟨⟨(R u4 Z158 4),(R (R Z4421 u32 32) u96 96),(R u4 Z158 4),(R u4 Z158 4)⟩,⟨Z1100,Z6174,Z1100,Z1100⟩,⟨(R u103 Z2027 103),Z7065,(R u103 Z2027 103),(R u103 Z2027 103)⟩,⟨(R u121 Z2942 121),Z7655,(R u121 Z2942 121),(R u121 Z2942 121)⟩⟩,⟨⟨(R u68 Z377 68),Z4622,(R u68 Z377 68),(R u68 Z377 68)⟩,⟨(R (R u90 Z1336 90) u122 122),Z6526,(R (R u90 Z1336 90) u122 122),(R (R u90 Z1336 90) u122 122)⟩,⟨(R Z2241 u123 123),(R (R Z7184 u46 46) u110 110),(R Z2241 u123 123),(R Z2241 u123 123)⟩,⟨Z3352,(R (R (R Z7814 u46 46) u64 64) u110 110),Z3352,Z3352⟩⟩,⟨⟨(R u15 Z613 15),(R (R Z5433 u32 32) u96 96),(R u15 Z613 15),(R u15 Z613 15)⟩,⟨(R u78 Z1536 78),(R (R Z6789 u46 46) u110 110),(R u78 Z1536 78),(R u78 Z1536 78)⟩,⟨Z2485,Z7305,Z2485,Z2485⟩,Z3665⟩,⟨⟨(R Z889 u26 26),(R (R (R Z5643 u32 32) u96 96) u120 120),(R Z889 u26 26),(R Z889 u26 26)⟩,⟨(R u4 Z1828 4),(R Z6931 u64 64),(R u4 Z1828 4),(R u4 Z1828 4)⟩,⟨(R u53 Z2729 53),Z7462,(R u53 Z2729 53),(R u53 Z2729 53)⟩,Z3878⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),(R Z4168 u86 86),(R u1 Z13 1),(R u1 Z13 1)⟩,⟨Z966,Z5796,Z966,Z966⟩,⟨(R u53 Z1891 53),Z6977,(R u53 Z1891 53),(R u53 Z1891 53)⟩,⟨Z2753,(R Z7487 u64 64),Z2753,Z2753⟩⟩,⟨⟨(R u65 Z206 65),(R (R Z4447 u32 32) u96 96),(R u65 Z206 65),(R u65 Z206 65)⟩,⟨Z1175,Z6294,Z1175,Z1175⟩,⟨(R u121 Z2115 121),Z7111,(R u121 Z2115 121),(R u121 Z2115 121)⟩,⟨(R u57 (R u53 Z3110 53) 57),Z7699,(R u57 (R u53 Z3110 53) 57),(R u57 (R u53 Z3110 53) 57)⟩⟩,⟨⟨(R (R Z465 u14 14) u26 26),(R (R (R Z5089 u32 32) u86 86) u96 96),(R (R Z465 u14 14) u26 26),(R (R Z465 u14 14) u26 26)⟩,⟨Z1378,Z6662,Z1378,Z1378⟩,⟨Z2290,Z7229,Z2290,Z2290⟩,⟨Z3465,(R Z7841 u64 64),Z3465,Z3465⟩⟩,⟨⟨(R (R u78 Z700 78) u110 110),Z5553,(R (R u78 Z700 78) u110 110),(R (R u78 Z700 78) u110 110)⟩,⟨(R (R Z1603 u79 79) u96 96),(R (R Z6852 u46 46) u110 110),(R (R Z1603 u79 79) u96 96),(R (R Z1603 u79 79) u96 96)⟩,⟨(R u121 (R u117 Z2551 117) 121),(R Z7369 u64 64),(R u121 (R u117 Z2551 117) 121),(R u121 (R u117 Z2551 117) 121)⟩,Z3733⟩⟩,⟨⟨⟨(R u65 Z32 65),(R Z4237 u120 120),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u68 Z1002 68),Z6006,(R u68 Z1002 68),(R u68 Z1002 68)⟩,⟨(R Z1949 u46 46),(R (R Z7023 u46 46) u110 110),(R Z1949 u46 46),(R Z1949 u46 46)⟩,⟨(R u53 Z2807 53),(R (R Z7561 u46 46) u110 110),(R u53 Z2807 53),(R u53 Z2807 53)⟩⟩,⟨⟨(R u78 Z269 78),Z4474,(R u78 Z269 78),(R u78 Z269 78)⟩,⟨(R (R (R Z1230 u86 86) u96 96) u120 120),Z6358,(R (R (R Z1230 u86 86) u96 96) u120 120),(R (R (R Z1230 u86 86) u96 96) u120 120)⟩,⟨Z2166,(R Z7144 u64 64),Z2166,Z2166⟩,⟨(R Z3206 u122 122),Z7754,(R Z3206 u122 122),(R Z3206 u122 122)⟩⟩,⟨⟨(R Z541 u79 79),(R Z5163 u86 86),(R Z541 u79 79),(R Z541 u79 79)⟩,⟨(R u124 Z1429 124),Z6716,(R u124 Z1429 124),(R u124 Z1429 124)⟩,⟨Z2404,(R Z7264 u64 64),Z2404,Z2404⟩,Z3546⟩,⟨⟨(R u15 Z717 15),(R (R Z5610 u32 32) u96 96),(R u15 Z717 15),(R u15 Z717 15)⟩,⟨Z1736,Z6885,Z1736,Z1736⟩,⟨Z2623,Z7405,Z2623,Z2623⟩,Z3782⟩⟩,⟨⟨⟨(R u68 (R u65 Z115 65) 68),(R (R Z4370 u32 32) u96 96),(R u68 (R u65 Z115 65) 68),(R u68 (R u65 Z115 65) 68)⟩,⟨(R u117 Z1064 117),Z6090,(R u117 Z1064 117),(R u117 Z1064 117)⟩,⟨(R u103 Z2007 103),Z7044,(R u103 Z2007 103),(R u103 Z2007 103)⟩,⟨(R u57 Z2914 57),Z7620,(R u57 Z2914 57),(R u57 Z2914 57)⟩⟩,⟨⟨(R u4 Z346 4),(R Z4576 u120 120),(R u4 Z346 4),(R u4 Z346 4)⟩,⟨(R u121 Z1277 121),Z6470,(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨Z2217,Z7165,Z2217,Z2217⟩,⟨(R Z3263 u123 123),(R (R Z7787 u46 46) u110 110),(R Z3263 u123 123),(R Z3263 u123 123)⟩⟩,⟨⟨(R u68 Z577 68),(R (R (R Z5243 u32 32) u96 96) u120 120),(R u68 Z577 68),(R u68 Z577 68)⟩,⟨Z1485,Z6749,Z1485,Z1485⟩,⟨Z2439,(R (R Z7287 u46 46) u110 110),Z2439,Z2439⟩,Z3596⟩,⟨⟨(R (R Z809 u79 79) u96 96),(R (R (R Z5628 u32 32) u96 96) u120 120),(R (R Z809 u79 79) u96 96),(R (R Z809 u79 79) u96 96)⟩,⟨Z1789,Z6911,Z1789,Z1789⟩,⟨(R Z2690 u60 60),Z7439,(R Z2690 u60 60),(R Z2690 u60 60)⟩,Z3832⟩⟩,⟨⟨⟨(R u68 Z163 68),(R (R Z4429 u32 32) u96 96),(R u68 Z163 68),(R u68 Z163 68)⟩,⟨Z1135,Z6210,Z1135,Z1135⟩,⟨Z2042,Z7071,Z2042,Z2042⟩,⟨(R u57 Z2951 57),(R (R Z7663 u46 46) u110 110),(R u57 Z2951 57),(R u57 Z2951 57)⟩⟩,⟨⟨Z387,Z4632,Z387,Z387⟩,⟨(R (R u90 Z1340 90) u122 122),(R (R Z6586 u46 46) u110 110),(R (R u90 Z1340 90) u122 122),(R (R u90 Z1340 90) u122 122)⟩,⟨Z2249,Z7190,Z2249,Z2249⟩,⟨Z3359,Z7820,Z3359,Z3359⟩⟩,⟨⟨(R u78 Z633 78),(R (R Z5437 u32 32) u96 96),(R u78 Z633 78),(R u78 Z633 78)⟩,⟨(R u15 Z1565 15),Z6797,(R u15 Z1565 15),(R u15 Z1565 15)⟩,⟨Z2489,(R Z7319 u64 64),Z2489,Z2489⟩,Z3689⟩,⟨⟨(R u90 Z905 90),(R (R (R Z5649 u32 32) u96 96) u120 120),(R u90 Z905 90),(R u90 Z905 90)⟩,⟨(R u4 Z1836 4),Z6937,(R u4 Z1836 4),(R u4 Z1836 4)⟩,⟨(R u53 Z2736 53),Z7469,(R u53 Z2736 53),(R u53 Z2736 53)⟩,Z3882⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R (R Z4202 u32 32) u96 96),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z970,(R Z5813 u120 120),Z970,Z970⟩,⟨(R u117 Z1905 117),(R Z6981 u64 64),(R u117 Z1905 117),(R u117 Z1905 117)⟩,⟨(R u53 Z2757 53),(R Z7511 u64 64),(R u53 Z2757 53),(R u53 Z2757 53)⟩⟩,⟨⟨(R u65 Z213 65),(R (R Z4452 u32 32) u96 96),(R u65 Z213 65),(R u65 Z213 65)⟩,⟨Z1179,Z6310,Z1179,Z1179⟩,⟨(R u121 Z2123 121),Z7115,(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨(R u121 (R u117 Z3136 117) 121),Z7720,(R u121 (R u117 Z3136 117) 121),(R u121 (R u117 Z3136 117) 121)⟩⟩,⟨⟨(R u90 (R u78 Z478 78) 90),(R (R (R Z5115 u32 32) u86 86) u96 96),(R u90 (R u78 Z478 78) 90),(R u90 (R u78 Z478 78) 90)⟩,⟨(R Z1390 u123 123),(R (R Z6674 u46 46) u110 110),(R Z1390 u123 123),(R Z1390 u123 123)⟩,⟨(R Z2319 u46 46),(R Z7237 u64 64),(R Z2319 u46 46),(R Z2319 u46 46)⟩,⟨Z3493,(R (R (R Z7850 u46 46) u64 64) u110 110),Z3493,Z3493⟩⟩,⟨⟨(R (R u78 Z704 78) u110 110),(R Z5583 u120 120),(R (R u78 Z704 78) u110 110),(R (R u78 Z704 78) u110 110)⟩,⟨(R u1 Z1672 1),(R Z6868 u64 64),(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨Z2582,Z7385,Z2582,Z2582⟩,Z3739⟩⟩,⟨⟨⟨(R u4 (R u1 Z37 1) 4),Z4314,(R u4 (R u1 Z37 1) 4),(R u4 (R u1 Z37 1) 4)⟩,⟨(R u68 Z1010 68),Z6022,(R u68 Z1010 68),(R u68 Z1010 68)⟩,⟨Z1962,Z7028,Z1962,Z1962⟩,⟨(R u53 Z2819 53),Z7567,(R u53 Z2819 53),(R u53 Z2819 53)⟩⟩,⟨⟨(R u15 Z295 15),Z4486,(R u15 Z295 15),(R u15 Z295 15)⟩,⟨(R (R (R Z1234 u86 86) u96 96) u120 120),(R Z6398 u64 64),(R (R (R Z1234 u86 86) u96 96) u120 120),(R (R (R Z1234 u86 86) u96 96) u120 120)⟩,⟨(R Z2186 u122 122),Z7153,(R Z2186 u122 122),(R Z2186 u122 122)⟩,⟨(R Z3232 u64 64),Z7760,(R Z3232 u64 64),(R Z3232 u64 64)⟩⟩,⟨⟨Z546,(R Z5176 u86 86),Z546,Z546⟩,⟨Z1447,Z6728,Z1447,Z1447⟩,⟨(R u15 Z2411 15),(R Z7271 u64 64),(R u15 Z2411 15),(R u15 Z2411 15)⟩,Z3575⟩,⟨⟨(R u15 Z722 15),(R (R Z5615 u32 32) u96 96),(R u15 Z722 15),(R u15 Z722 15)⟩,⟨Z1749,Z6895,Z1749,Z1749⟩,⟨Z2649,Z7417,Z2649,Z2649⟩,Z3789⟩⟩,⟨⟨⟨(R u4 Z144 4),Z4382,(R u4 Z144 4),(R u4 Z144 4)⟩,⟨(R Z1070 u86 86),Z6114,(R Z1070 u86 86),(R Z1070 u86 86)⟩,⟨(R u103 Z2011 103),Z7050,(R u103 Z2011 103),(R u103 Z2011 103)⟩,⟨(R u57 Z2922 57),(R (R Z7628 u46 46) u110 110),(R u57 Z2922 57),(R u57 Z2922 57)⟩⟩,⟨⟨(R u4 Z353 4),Z4594,(R u4 Z353 4),(R u4 Z353 4)⟩,⟨(R u90 Z1317 90),(R Z6492 u64 64),(R u90 Z1317 90),(R u90 Z1317 90)⟩,⟨Z2224,Z7170,Z2224,Z2224⟩,⟨(R (R Z3314 u96 96) u120 120),(R (R (R Z7793 u46 46) u64 64) u110 110),(R (R Z3314 u96 96) u120 120),(R (R Z3314 u96 96) u120 120)⟩⟩,⟨⟨(R u68 Z586 68),(R Z5273 u120 120),(R u68 Z586 68),(R u68 Z586 68)⟩,⟨Z1497,Z6761,Z1497,Z1497⟩,⟨Z2454,(R Z7291 u64 64),Z2454,Z2454⟩,Z3635⟩,⟨⟨(R u65 Z843 65),(R (R Z5633 u32 32) u96 96),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R u103 Z1803 103),Z6915,(R u103 Z1803 103),(R u103 Z1803 103)⟩,⟨(R u124 Z2706 124),(R Z7443 u64 64),(R u124 Z2706 124),(R u124 Z2706 124)⟩,Z3861⟩⟩,⟨⟨⟨(R u68 Z167 68),(R (R Z4433 u32 32) u96 96),(R u68 Z167 68),(R u68 Z167 68)⟩,⟨Z1153,Z6222,Z1153,Z1153⟩,⟨(R u103 Z2058 103),(R (R Z7078 u46 46) u110 110),(R u103 Z2058 103),(R u103 Z2058 103)⟩,⟨(R u57 Z3011 57),(R Z7672 u64 64),(R u57 Z3011 57),(R u57 Z3011 57)⟩⟩,⟨⟨(R u65 Z418 65),Z4652,(R u65 Z418 65),(R u65 Z418 65)⟩,⟨Z1349,Z6606,Z1349,Z1349⟩,⟨(R Z2268 u60 60),Z7196,(R Z2268 u60 60),(R Z2268 u60 60)⟩,⟨Z3376,(R Z7826 u64 64),Z3376,Z3376⟩⟩,⟨⟨Z645,(R (R Z5442 u32 32) u96 96),Z645,Z645⟩,⟨(R u15 Z1569 15),Z6820,(R u15 Z1569 15),(R u15 Z1569 15)⟩,⟨Z2499,Z7334,Z2499,Z2499⟩,Z3708⟩,⟨⟨Z930,Z5686,Z930,Z930⟩,⟨(R u68 Z1851 68),Z6943,(R u68 Z1851 68),(R u68 Z1851 68)⟩,⟨(R u117 Z2740 117),Z7474,(R u117 Z2740 117),(R u117 Z2740 117)⟩,Z3886⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z4214,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R u4 Z980 4),(R Z5859 u120 120),(R u4 Z980 4),(R u4 Z980 4)⟩,⟨(R u117 (R u103 Z1913 103) 117),Z7004,(R u117 (R u103 Z1913 103) 117),(R u117 (R u103 Z1913 103) 117)⟩,⟨(R u53 Z2761 53),Z7540,(R u53 Z2761 53),(R u53 Z2761 53)⟩⟩,⟨⟨Z225,(R (R Z4461 u32 32) u96 96),Z225,Z225⟩,⟨Z1186,Z6326,Z1186,Z1186⟩,⟨Z2131,(R (R Z7124 u46 46) u110 110),Z2131,Z2131⟩,⟨Z3158,(R (R Z7728 u46 46) u110 110),Z3158,Z3158⟩⟩,⟨⟨(R u15 Z499 15),(R (R (R Z5120 u32 32) u86 86) u96 96),(R u15 Z499 15),(R u15 Z499 15)⟩,⟨Z1394,(R (R Z6690 u46 46) u110 110),Z1394,Z1394⟩,⟨Z2336,Z7248,Z2336,Z2336⟩,Z3501⟩,⟨⟨(R u15 Z709 15),(R (R Z5591 u32 32) u96 96),(R u15 Z709 15),(R u15 Z709 15)⟩,⟨(R u65 Z1700 65),(R Z6873 u64 64),(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨Z2599,(R (R Z7392 u46 46) u110 110),Z2599,Z2599⟩,Z3759⟩⟩,⟨⟨⟨(R u68 (R u65 Z63 65) 68),Z4334,(R u68 (R u65 Z63 65) 68),(R u68 (R u65 Z63 65) 68)⟩,⟨(R u68 Z1016 68),Z6042,(R u68 Z1016 68),(R u68 Z1016 68)⟩,⟨(R Z1971 u110 110),(R (R (R Z7033 u46 46) u64 64) u110 110),(R Z1971 u110 110),(R Z1971 u110 110)⟩,⟨(R u117 Z2845 117),(R Z7577 u64 64),(R u117 Z2845 117),(R u117 Z2845 117)⟩⟩,⟨⟨(R u103 Z323 103),Z4508,(R u103 Z323 103),(R u103 Z323 103)⟩,⟨(R u57 Z1253 57),Z6414,(R u57 Z1253 57),(R u57 Z1253 57)⟩,⟨Z2194,(R Z7157 u64 64),Z2194,Z2194⟩,⟨Z3237,Z7766,Z3237,Z3237⟩⟩,⟨⟨(R u4 Z555 4),(R (R Z5222 u32 32) u96 96),(R u4 Z555 4),(R u4 Z555 4)⟩,⟨Z1471,Z6734,Z1471,Z1471⟩,⟨(R u15 Z2420 15),Z7278,(R u15 Z2420 15),(R u15 Z2420 15)⟩,Z3583⟩,⟨⟨(R u15 Z730 15),(R (R Z5619 u32 32) u96 96),(R u15 Z730 15),(R u15 Z730 15)⟩,⟨Z1761,(R Z6900 u64 64),Z1761,Z1761⟩,⟨(R Z2663 u123 123),Z7428,(R Z2663 u123 123),(R Z2663 u123 123)⟩,Z3803⟩⟩,⟨⟨⟨(R u4 Z154 4),Z4404,(R u4 Z154 4),(R u4 Z154 4)⟩,⟨Z1090,(R (R Z6154 u46 46) u110 110),Z1090,Z1090⟩,⟨(R u103 Z2023 103),Z7056,(R u103 Z2023 103),(R u103 Z2023 103)⟩,⟨(R u57 Z2929 57),Z7641,(R u57 Z2929 57),(R u57 Z2929 57)⟩⟩,⟨⟨(R u68 Z367 68),Z4602,(R u68 Z367 68),(R u68 Z367 68)⟩,⟨(R u90 Z1325 90),Z6510,(R u90 Z1325 90),(R u90 Z1325 90)⟩,⟨(R Z2236 u123 123),Z7176,(R Z2236 u123 123),(R Z2236 u123 123)⟩,⟨Z3331,(R (R Z7799 u46 46) u110 110),Z3331,Z3331⟩⟩,⟨⟨(R u68 Z592 68),(R Z5309 u120 120),(R u68 Z592 68),(R u68 Z592 68)⟩,⟨Z1509,Z6781,Z1509,Z1509⟩,⟨Z2472,Z7301,Z2472,Z2472⟩,Z3644⟩,⟨⟨Z864,(R (R Z5638 u32 32) u96 96),Z864,Z864⟩,⟨Z1818,Z6923,Z1818,Z1818⟩,⟨(R u53 Z2724 53),(R (R Z7457 u46 46) u110 110),(R u53 Z2724 53),(R u53 Z2724 53)⟩,Z3874⟩⟩,⟨⟨⟨(R u68 Z171 68),(R (R Z4438 u32 32) u96 96),(R u68 Z171 68),(R u68 Z171 68)⟩,⟨Z1161,Z6242,Z1161,Z1161⟩,⟨Z2067,Z7087,Z2067,Z2067⟩,⟨(R u124 Z3095 124),(R Z7677 u64 64),(R u124 Z3095 124),(R u124 Z3095 124)⟩⟩,⟨⟨(R u65 Z427 65),Z4668,(R u65 Z427 65),(R u65 Z427 65)⟩,⟨Z1364,Z6630,Z1364,Z1364⟩,⟨(R u124 Z2276 124),Z7200,(R u124 Z2276 124),(R u124 Z2276 124)⟩,⟨Z3412,(R Z7831 u64 64),Z3412,Z3412⟩⟩,⟨⟨(R u78 Z681 78),(R (R Z5512 u32 32) u96 96),(R u78 Z681 78),(R u78 Z681 78)⟩,⟨(R u15 Z1573 15),Z6824,(R u15 Z1573 15),(R u15 Z1573 15)⟩,⟨(R Z2503 u110 110),Z7340,(R Z2503 u110 110),(R Z2503 u110 110)⟩,Z3718⟩,⟨⟨Z941,(R Z5757 u120 120),Z941,Z941⟩,⟨(R u68 Z1859 68),Z6950,(R u68 Z1859 68),(R u68 Z1859 68)⟩,⟨(R u117 Z2744 117),(R Z7478 u64 64),(R u117 Z2744 117),(R u117 Z2744 117)⟩,(R (R (R Z4137 u32 32) u86 86) u96 96)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),(R Z4154 u86 86),(R u1 Z9 1),(R u1 Z9 1)⟩,⟨Z958,(R Z5792 u120 120),Z958,Z958⟩,⟨Z1871,Z6973,Z1871,Z1871⟩,⟨(R u117 Z2750 117),(R (R Z7484 u46 46) u110 110),(R u117 Z2750 117),(R u117 Z2750 117)⟩⟩,⟨⟨(R u1 Z176 1),(R (R Z4444 u32 32) u96 96),(R u1 Z176 1),(R u1 Z176 1)⟩,⟨Z1169,(R (R Z6278 u46 46) u110 110),Z1169,Z1169⟩,⟨(R u57 Z2089 57),Z7101,(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨(R u124 (R (R Z3100 u122 122) u123 123) 124),(R (R (R Z7684 u46 46) u64 64) u110 110),(R u124 (R (R Z3100 u122 122) u123 123) 124),(R u124 (R (R Z3100 u122 122) u123 123) 124)⟩⟩,⟨⟨Z440,Z4704,Z440,Z440⟩,⟨Z1372,(R Z6650 u64 64),Z1372,Z1372⟩,⟨(R u124 Z2284 124),Z7218,(R u124 Z2284 124),(R u124 Z2284 124)⟩,⟨Z3420,(R (R Z7838 u46 46) u110 110),Z3420,Z3420⟩⟩,⟨⟨(R u78 Z690 78),(R (R (R Z5517 u32 32) u96 96) u120 120),(R u78 Z690 78),(R u78 Z690 78)⟩,⟨(R (R Z1600 u79 79) u96 96),(R (R Z6835 u46 46) u110 110),(R (R Z1600 u79 79) u96 96),(R (R Z1600 u79 79) u96 96)⟩,⟨(R u121 (R u117 Z2538 117) 121),Z7365,(R u121 (R u117 Z2538 117) 121),(R u121 (R u117 Z2538 117) 121)⟩,Z3729⟩⟩,⟨⟨⟨(R u65 Z29 65),Z4232,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R u4 Z989 4),Z5982,(R u4 Z989 4),(R u4 Z989 4)⟩,⟨(R Z1945 u46 46),(R Z7015 u64 64),(R Z1945 u46 46),(R Z1945 u46 46)⟩,⟨(R u117 Z2787 117),(R (R Z7553 u46 46) u110 110),(R u117 Z2787 117),(R u117 Z2787 117)⟩⟩,⟨⟨(R Z254 u14 14),(R (R Z4466 u32 32) u96 96),(R Z254 u14 14),(R Z254 u14 14)⟩,⟨(R Z1207 u32 32),(R Z6346 u64 64),(R Z1207 u32 32),(R Z1207 u32 32)⟩,⟨(R Z2159 u46 46),Z7139,(R Z2159 u46 46),(R Z2159 u46 46)⟩,⟨(R Z3183 u46 46),Z7735,(R Z3183 u46 46),(R Z3183 u46 46)⟩⟩,⟨⟨Z529,(R (R (R Z5126 u32 32) u86 86) u96 96),Z529,Z529⟩,⟨(R u90 Z1422 90),(R Z6710 u64 64),(R u90 Z1422 90),(R u90 Z1422 90)⟩,⟨Z2347,(R (R Z7261 u46 46) u110 110),Z2347,Z2347⟩,Z3531⟩,⟨⟨(R u15 Z714 15),(R (R Z5597 u32 32) u96 96),(R u15 Z714 15),(R u15 Z714 15)⟩,⟨Z1729,(R (R (R Z6880 u46 46) u64 64) u110 110),Z1729,Z1729⟩,⟨(R Z2610 u122 122),Z7398,(R Z2610 u122 122),(R Z2610 u122 122)⟩,Z3776⟩⟩,⟨⟨⟨(R u4 (R u1 Z90 1) 4),(R Z4354 u120 120),(R u4 (R u1 Z90 1) 4),(R u4 (R u1 Z90 1) 4)⟩,⟨(R u53 Z1038 53),Z6078,(R u53 Z1038 53),(R u53 Z1038 53)⟩,⟨(R Z1976 u110 110),Z7038,(R Z1976 u110 110),(R Z1976 u110 110)⟩,⟨(R Z2880 u64 64),Z7602,(R Z2880 u64 64),(R Z2880 u64 64)⟩⟩,⟨⟨(R u4 Z340 4),Z4567,(R u4 Z340 4),(R u4 Z340 4)⟩,⟨(R u121 (R u90 Z1271 90) 121),(R Z6446 u64 64),(R u121 (R u90 Z1271 90) 121),(R u121 (R u90 Z1271 90) 121)⟩,⟨Z2212,(R Z7162 u64 64),Z2212,Z2212⟩,⟨(R Z3258 u123 123),(R (R Z7783 u46 46) u110 110),(R Z3258 u123 123),(R Z3258 u123 123)⟩⟩,⟨⟨(R u4 Z564 4),(R (R Z5239 u32 32) u96 96),(R u4 Z564 4),(R u4 Z564 4)⟩,⟨Z1476,Z6742,Z1476,Z1476⟩,⟨Z2433,Z7284,Z2433,Z2433⟩,Z3593⟩,⟨⟨(R (R Z784 u14 14) u32 32),(R (R Z5625 u32 32) u96 96),(R (R Z784 u14 14) u32 32),(R (R Z784 u14 14) u32 32)⟩,⟨Z1779,Z6907,Z1779,Z1779⟩,⟨Z2673,(R Z7433 u64 64),Z2673,Z2673⟩,Z3828⟩⟩,⟨⟨⟨(R u68 Z160 68),(R (R Z4422 u32 32) u96 96),(R u68 Z160 68),(R u68 Z160 68)⟩,⟨Z1101,Z6182,Z1101,Z1101⟩,⟨(R u103 Z2028 103),(R Z7067 u64 64),(R u103 Z2028 103),(R u103 Z2028 103)⟩,⟨(R u121 Z2943 121),(R (R Z7656 u46 46) u110 110),(R u121 Z2943 121),(R u121 Z2943 121)⟩⟩,⟨⟨(R u68 Z378 68),Z4624,(R u68 Z378 68),(R u68 Z378 68)⟩,⟨(R (R u90 Z1337 90) u122 122),(R Z6532 u64 64),(R (R u90 Z1337 90) u122 122),(R (R u90 Z1337 90) u122 122)⟩,⟨Z2242,Z7186,Z2242,Z2242⟩,⟨Z3353,(R Z7816 u64 64),Z3353,Z3353⟩⟩,⟨⟨(R u15 Z615 15),(R (R Z5434 u32 32) u96 96),(R u15 Z615 15),(R u15 Z615 15)⟩,⟨(R u90 (R u78 Z1545 78) 90),Z6790,(R u90 (R u78 Z1545 78) 90),(R u90 (R u78 Z1545 78) 90)⟩,⟨Z2486,(R Z7306 u64 64),Z2486,Z2486⟩,Z3671⟩,⟨⟨(R Z890 u26 26),(R (R Z5645 u32 32) u96 96),(R Z890 u26 26),(R Z890 u26 26)⟩,⟨(R u4 Z1831 4),Z6932,(R u4 Z1831 4),(R u4 Z1831 4)⟩,⟨(R u53 Z2731 53),(R (R Z7464 u46 46) u110 110),(R u53 Z2731 53),(R u53 Z2731 53)⟩,Z3879⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),(R (R Z4175 u86 86) u120 120),(R u1 Z14 1),(R u1 Z14 1)⟩,⟨Z967,(R Z5798 u120 120),Z967,Z967⟩,⟨(R Z1893 u39 39),(R (R Z6978 u46 46) u110 110),(R Z1893 u39 39),(R Z1893 u39 39)⟩,⟨(R u53 Z2754 53),(R Z7488 u64 64),(R u53 Z2754 53),(R u53 Z2754 53)⟩⟩,⟨⟨(R u65 Z207 65),(R (R Z4448 u32 32) u96 96),(R u65 Z207 65),(R u65 Z207 65)⟩,⟨Z1176,Z6298,Z1176,Z1176⟩,⟨(R u121 Z2117 121),Z7112,(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨(R u57 (R u53 Z3116 53) 57),Z7702,(R u57 (R u53 Z3116 53) 57),(R u57 (R u53 Z3116 53) 57)⟩⟩,⟨⟨(R (R Z466 u14 14) u26 26),(R Z5100 u86 86),(R (R Z466 u14 14) u26 26),(R (R Z466 u14 14) u26 26)⟩,⟨Z1379,Z6666,Z1379,Z1379⟩,⟨Z2295,Z7233,Z2295,Z2295⟩,⟨Z3470,(R (R Z7843 u46 46) u110 110),Z3470,Z3470⟩⟩,⟨⟨(R (R u78 Z701 78) u110 110),(R Z5555 u120 120),(R (R u78 Z701 78) u110 110),(R (R u78 Z701 78) u110 110)⟩,⟨(R (R Z1604 u79 79) u96 96),(R Z6855 u64 64),(R (R Z1604 u79 79) u96 96),(R (R Z1604 u79 79) u96 96)⟩,⟨Z2560,(R (R Z7373 u46 46) u110 110),Z2560,Z2560⟩,Z3735⟩⟩,⟨⟨⟨(R u65 Z33 65),(R Z4239 u120 120),(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R u68 Z1004 68),Z6010,(R u68 Z1004 68),(R u68 Z1004 68)⟩,⟨(R Z1950 u46 46),Z7025,(R Z1950 u46 46),(R Z1950 u46 46)⟩,⟨(R u53 Z2808 53),(R (R Z7562 u46 46) u110 110),(R u53 Z2808 53),(R u53 Z2808 53)⟩⟩,⟨⟨(R Z277 u86 86),Z4476,(R Z277 u86 86),(R Z277 u86 86)⟩,⟨(R (R Z1231 u86 86) u120 120),Z6378,(R (R Z1231 u86 86) u120 120),(R (R Z1231 u86 86) u120 120)⟩,⟨Z2177,Z7150,Z2177,Z2177⟩,⟨(R (R Z3207 u110 110) u122 122),Z7757,(R (R Z3207 u110 110) u122 122),(R (R Z3207 u110 110) u122 122)⟩⟩,⟨⟨Z543,(R Z5164 u86 86),Z543,Z543⟩,⟨(R u124 Z1430 124),Z6719,(R u124 Z1430 124),(R u124 Z1430 124)⟩,⟨(R u15 Z2405 15),Z7266,(R u15 Z2405 15),(R u15 Z2405 15)⟩,Z3547⟩,⟨⟨(R u15 Z718 15),(R (R Z5611 u32 32) u96 96),(R u15 Z718 15),(R u15 Z718 15)⟩,⟨Z1743,Z6886,Z1743,Z1743⟩,⟨Z2634,Z7406,Z2634,Z2634⟩,Z3783⟩⟩,⟨⟨⟨(R u68 (R u65 Z116 65) 68),(R (R Z4371 u32 32) u96 96),(R u68 (R u65 Z116 65) 68),(R u68 (R u65 Z116 65) 68)⟩,⟨(R u117 Z1065 117),Z6094,(R u117 Z1065 117),(R u117 Z1065 117)⟩,⟨(R u103 Z2008 103),Z7047,(R u103 Z2008 103),(R u103 Z2008 103)⟩,⟨(R u57 Z2917 57),Z7621,(R u57 Z2917 57),(R u57 Z2917 57)⟩⟩,⟨⟨(R u4 Z347 4),Z4584,(R u4 Z347 4),(R u4 Z347 4)⟩,⟨(R u121 Z1279 121),(R (R Z6478 u46 46) u110 110),(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨Z2219,(R Z7166 u64 64),Z2219,Z2219⟩,⟨(R u124 Z3291 124),Z7789,(R u124 Z3291 124),(R u124 Z3291 124)⟩⟩,⟨⟨(R u68 Z580 68),(R (R Z5245 u32 32) u96 96),(R u68 Z580 68),(R u68 Z580 68)⟩,⟨Z1487,Z6752,Z1487,Z1487⟩,⟨(R u103 Z2441 103),(R (R Z7288 u46 46) u110 110),(R u103 Z2441 103),(R u103 Z2441 103)⟩,Z3603⟩,⟨⟨Z811,(R (R Z5630 u32 32) u96 96),Z811,Z811⟩,⟨(R Z1790 u39 39),Z6912,(R Z1790 u39 39),(R Z1790 u39 39)⟩,⟨(R Z2691 u60 60),(R (R Z7440 u46 46) u110 110),(R Z2691 u60 60),(R Z2691 u60 60)⟩,Z3837⟩⟩,⟨⟨⟨(R u68 Z164 68),(R (R Z4430 u32 32) u96 96),(R u68 Z164 68),(R u68 Z164 68)⟩,⟨Z1137,Z6213,Z1137,Z1137⟩,⟨Z2044,Z7075,Z2044,Z2044⟩,⟨(R u57 Z2952 57),(R Z7666 u64 64),(R u57 Z2952 57),(R u57 Z2952 57)⟩⟩,⟨⟨(R u1 Z389 1),(R Z4636 u120 120),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨Z1341,Z6590,Z1341,Z1341⟩,⟨Z2264,Z7191,Z2264,Z2264⟩,⟨Z3372,Z7821,Z3372,Z3372⟩⟩,⟨⟨(R u78 Z634 78),(R (R Z5438 u32 32) u96 96),(R u78 Z634 78),(R u78 Z634 78)⟩,⟨Z1566,Z6804,Z1566,Z1566⟩,⟨Z2490,Z7320,Z2490,Z2490⟩,Z3691⟩,⟨⟨(R Z913 u86 86),(R (R Z5652 u32 32) u96 96),(R Z913 u86 86),(R Z913 u86 86)⟩,⟨(R u4 Z1837 4),Z6940,(R u4 Z1837 4),(R u4 Z1837 4)⟩,⟨(R u117 Z2737 117),(R (R Z7470 u46 46) u110 110),(R u117 Z2737 117),(R u117 Z2737 117)⟩,Z3883⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R (R Z4204 u32 32) u96 96),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R u4 Z973 4),Z5817,(R u4 Z973 4),(R u4 Z973 4)⟩,⟨(R u117 Z1907 117),Z6989,(R u117 Z1907 117),(R u117 Z1907 117)⟩,⟨(R u53 Z2758 53),(R (R Z7518 u46 46) u110 110),(R u53 Z2758 53),(R u53 Z2758 53)⟩⟩,⟨⟨(R u65 Z214 65),(R (R (R Z4453 u32 32) u96 96) u120 120),(R u65 Z214 65),(R u65 Z214 65)⟩,⟨Z1180,Z6314,Z1180,Z1180⟩,⟨(R u121 Z2125 121),Z7116,(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨(R u121 (R u117 Z3142 117) 121),(R Z7722 u64 64),(R u121 (R u117 Z3142 117) 121),(R u121 (R u117 Z3142 117) 121)⟩⟩,⟨⟨(R u78 Z479 78),(R (R (R Z5117 u32 32) u86 86) u96 96),(R u78 Z479 78),(R u78 Z479 78)⟩,⟨(R Z1391 u123 123),Z6678,(R Z1391 u123 123),(R Z1391 u123 123)⟩,⟨(R Z2320 u46 46),Z7242,(R Z2320 u46 46),(R Z2320 u46 46)⟩,⟨Z3495,(R (R (R Z7851 u46 46) u64 64) u110 110),Z3495,Z3495⟩⟩,⟨⟨(R u15 Z706 15),(R (R Z5588 u32 32) u96 96),(R u15 Z706 15),(R u15 Z706 15)⟩,⟨(R u65 Z1689 65),Z6869,(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨Z2583,Z7386,Z2583,Z2583⟩,Z3741⟩⟩,⟨⟨⟨(R u4 (R u1 Z38 1) 4),(R (R Z4318 u32 32) u96 96),(R u4 (R u1 Z38 1) 4),(R u4 (R u1 Z38 1) 4)⟩,⟨(R u68 Z1012 68),(R Z6026 u64 64),(R u68 Z1012 68),(R u68 Z1012 68)⟩,⟨Z1963,Z7029,Z1963,Z1963⟩,⟨(R u53 Z2821 53),Z7572,(R u53 Z2821 53),(R u53 Z2821 53)⟩⟩,⟨⟨(R Z304 u39 39),Z4488,(R Z304 u39 39),(R Z304 u39 39)⟩,⟨Z1235,Z6402,Z1235,Z1235⟩,⟨(R (R Z2187 u110 110) u122 122),(R (R Z7154 u46 46) u110 110),(R (R Z2187 u110 110) u122 122),(R (R Z2187 u110 110) u122 122)⟩,⟨(R Z3233 u64 64),Z7761,(R Z3233 u64 64),(R Z3233 u64 64)⟩⟩,⟨⟨(R u4 Z548 4),(R (R Z5179 u86 86) u120 120),(R u4 Z548 4),(R u4 Z548 4)⟩,⟨Z1450,(R Z6730 u64 64),Z1450,Z1450⟩,⟨Z2413,Z7272,Z2413,Z2413⟩,Z3577⟩,⟨⟨(R u15 Z723 15),(R (R Z5616 u32 32) u96 96),(R u15 Z723 15),(R u15 Z723 15)⟩,⟨Z1752,Z6896,Z1752,Z1752⟩,⟨Z2658,Z7421,Z2658,Z2658⟩,Z3797⟩⟩,⟨⟨⟨(R u4 Z146 4),Z4384,(R u4 Z146 4),(R u4 Z146 4)⟩,⟨Z1079,Z6142,Z1079,Z1079⟩,⟨(R u103 Z2012 103),Z7051,(R u103 Z2012 103),(R u103 Z2012 103)⟩,⟨(R u57 Z2926 57),(R Z7632 u64 64),(R u57 Z2926 57),(R u57 Z2926 57)⟩⟩,⟨⟨(R u68 Z361 68),Z4596,(R u68 Z361 68),(R u68 Z361 68)⟩,⟨(R u90 Z1319 90),Z6494,(R u90 Z1319 90),(R u90 Z1319 90)⟩,⟨Z2228,(R Z7171 u64 64),Z2228,Z2228⟩,⟨Z3317,Z7794,Z3317,Z3317⟩⟩,⟨⟨(R u68 Z587 68),(R Z5281 u120 120),(R u68 Z587 68),(R u68 Z587 68)⟩,⟨Z1498,Z6762,Z1498,Z1498⟩,⟨Z2459,(R Z7292 u64 64),Z2459,Z2459⟩,Z3637⟩,⟨⟨(R u65 Z849 65),(R (R (R Z5634 u32 32) u96 96) u120 120),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1805,(R Z6916 u64 64),Z1805,Z1805⟩,⟨(R u124 Z2707 124),(R (R Z7449 u46 46) u110 110),(R u124 Z2707 124),(R u124 Z2707 124)⟩,Z3866⟩⟩,⟨⟨⟨(R u68 Z168 68),(R (R Z4434 u32 32) u96 96),(R u68 Z168 68),(R u68 Z168 68)⟩,⟨Z1157,Z6226,Z1157,Z1157⟩,⟨(R u103 Z2060 103),Z7080,(R u103 Z2060 103),(R u103 Z2060 103)⟩,⟨(R u57 Z3012 57),Z7673,(R u57 Z3012 57),(R u57 Z3012 57)⟩⟩,⟨⟨(R u65 Z421 65),Z4654,(R u65 Z421 65),(R u65 Z421 65)⟩,⟨Z1355,(R (R Z6614 u46 46) u110 110),Z1355,Z1355⟩,⟨Z2269,Z7197,Z2269,Z2269⟩,⟨Z3378,(R (R Z7827 u46 46) u110 110),Z3378,Z3378⟩⟩,⟨⟨(R Z651 u79 79),Z5488,(R Z651 u79 79),(R Z651 u79 79)⟩,⟨(R u15 Z1570 15),Z6821,(R u15 Z1570 15),(R u15 Z1570 15)⟩,⟨Z2500,Z7337,Z2500,Z2500⟩,Z3710⟩,⟨⟨Z935,(R Z5704 u120 120),Z935,Z935⟩,⟨(R u68 Z1853 68),Z6944,(R u68 Z1853 68),(R u68 Z1853 68)⟩,⟨(R u117 Z2741 117),(R (R Z7475 u46 46) u110 110),(R u117 Z2741 117),(R u117 Z2741 117)⟩,(R (R Z3922 u32 32) u96 96)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z4216,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u4 Z982 4),Z5954,(R u4 Z982 4),(R u4 Z982 4)⟩,⟨(R u117 Z1914 117),(R (R Z7005 u46 46) u110 110),(R u117 Z1914 117),(R u117 Z1914 117)⟩,⟨(R u53 Z2762 53),(R Z7545 u64 64),(R u53 Z2762 53),(R u53 Z2762 53)⟩⟩,⟨⟨Z228,(R (R Z4462 u32 32) u96 96),Z228,Z228⟩,⟨Z1195,Z6330,Z1195,Z1195⟩,⟨Z2136,(R Z7127 u64 64),Z2136,Z2136⟩,⟨(R (R Z3179 u46 46) u64 64),(R (R (R Z7729 u46 46) u64 64) u110 110),(R (R Z3179 u46 46) u64 64),(R (R Z3179 u46 46) u64 64)⟩⟩,⟨⟨(R u15 Z500 15),(R (R (R Z5121 u32 32) u86 86) u96 96),(R u15 Z500 15),(R u15 Z500 15)⟩,⟨(R (R Z1415 u26 26) u32 32),(R (R Z6694 u46 46) u110 110),(R (R Z1415 u26 26) u32 32),(R (R Z1415 u26 26) u32 32)⟩,⟨(R Z2342 u110 110),Z7251,(R Z2342 u110 110),(R Z2342 u110 110)⟩,Z3503⟩,⟨⟨(R u15 Z710 15),(R (R Z5592 u32 32) u96 96),(R u15 Z710 15),(R u15 Z710 15)⟩,⟨(R u65 Z1703 65),(R (R Z6874 u46 46) u110 110),(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨Z2602,(R (R (R Z7394 u46 46) u64 64) u110 110),Z2602,Z2602⟩,Z3761⟩⟩,⟨⟨⟨(R u68 (R u65 Z64 65) 68),Z4338,(R u68 (R u65 Z64 65) 68),(R u68 (R u65 Z64 65) 68)⟩,⟨Z1018,Z6046,Z1018,Z1018⟩,⟨(R Z1972 u110 110),Z7034,(R Z1972 u110 110),(R Z1972 u110 110)⟩,⟨(R u117 (R u103 Z2846 103) 117),Z7582,(R u117 (R u103 Z2846 103) 117),(R u117 (R u103 Z2846 103) 117)⟩⟩,⟨⟨(R Z328 u79 79),Z4556,(R Z328 u79 79),(R Z328 u79 79)⟩,⟨(R u57 Z1254 57),Z6422,(R u57 Z1254 57),(R u57 Z1254 57)⟩,⟨Z2196,Z7158,Z2196,Z2196⟩,⟨Z3245,(R Z7768 u64 64),Z3245,Z3245⟩⟩,⟨⟨(R u4 Z557 4),(R Z5231 u120 120),(R u4 Z557 4),(R u4 Z557 4)⟩,⟨Z1472,Z6736,Z1472,Z1472⟩,⟨Z2428,(R (R Z7279 u46 46) u110 110),Z2428,Z2428⟩,Z3585⟩,⟨⟨(R u15 Z731 15),(R (R Z5620 u32 32) u96 96),(R u15 Z731 15),(R u15 Z731 15)⟩,⟨Z1762,Z6901,Z1762,Z1762⟩,⟨(R Z2665 u123 123),Z7429,(R Z2665 u123 123),(R Z2665 u123 123)⟩,Z3806⟩⟩,⟨⟨⟨(R u4 Z155 4),(R Z4408 u120 120),(R u4 Z155 4),(R u4 Z155 4)⟩,⟨Z1093,(R Z6166 u64 64),Z1093,Z1093⟩,⟨(R u103 Z2024 103),Z7057,(R u103 Z2024 103),(R u103 Z2024 103)⟩,⟨(R u121 Z2939 121),(R Z7642 u64 64),(R u121 Z2939 121),(R u121 Z2939 121)⟩⟩,⟨⟨(R u68 Z371 68),(R Z4608 u120 120),(R u68 Z371 68),(R u68 Z371 68)⟩,⟨(R u90 Z1326 90),Z6512,(R u90 Z1326 90),(R u90 Z1326 90)⟩,⟨(R Z2238 u123 123),Z7179,(R Z2238 u123 123),(R Z2238 u123 123)⟩,⟨Z3337,(R Z7802 u64 64),Z3337,Z3337⟩⟩,⟨⟨Z595,(R (R Z5418 u32 32) u96 96),Z595,Z595⟩,⟨(R (R (R Z1521 u14 14) u26 26) u32 32),Z6782,(R (R (R Z1521 u14 14) u26 26) u32 32),(R (R (R Z1521 u14 14) u26 26) u32 32)⟩,⟨(R (R Z2475 u46 46) u64 64),Z7302,(R (R Z2475 u46 46) u64 64),(R (R Z2475 u46 46) u64 64)⟩,Z3645⟩,⟨⟨(R Z885 u26 26),(R (R (R Z5639 u32 32) u96 96) u120 120),(R Z885 u26 26),(R Z885 u26 26)⟩,⟨(R u4 Z1822 4),Z6926,(R u4 Z1822 4),(R u4 Z1822 4)⟩,⟨(R u53 Z2725 53),Z7459,(R u53 Z2725 53),(R u53 Z2725 53)⟩,Z3875⟩⟩,⟨⟨⟨(R u68 Z172 68),(R (R Z4440 u32 32) u96 96),(R u68 Z172 68),(R u68 Z172 68)⟩,⟨Z1163,Z6258,Z1163,Z1163⟩,⟨Z2071,Z7089,Z2071,Z2071⟩,⟨(R u124 Z3096 124),(R (R Z7678 u46 46) u110 110),(R u124 Z3096 124),(R u124 Z3096 124)⟩⟩,⟨⟨(R u65 Z428 65),Z4676,(R u65 Z428 65),(R u65 Z428 65)⟩,⟨Z1366,Z6634,Z1366,Z1366⟩,⟨(R u124 Z2278 124),(R Z7201 u64 64),(R u124 Z2278 124),(R u124 Z2278 124)⟩,⟨Z3413,(R (R Z7833 u46 46) u110 110),Z3413,Z3413⟩⟩,⟨⟨(R u78 Z683 78),(R (R Z5513 u32 32) u96 96),(R u78 Z683 78),(R u78 Z683 78)⟩,⟨Z1590,(R (R Z6825 u46 46) u110 110),Z1590,Z1590⟩,⟨(R Z2504 u110 110),Z7341,(R Z2504 u110 110),(R Z2504 u110 110)⟩,Z3719⟩,⟨⟨Z942,Z5778,Z942,Z942⟩,⟨(R u68 Z1860 68),(R Z6958 u64 64),(R u68 Z1860 68),(R u68 Z1860 68)⟩,⟨(R u117 Z2745 117),(R (R Z7479 u46 46) u110 110),(R u117 Z2745 117),(R u117 Z2745 117)⟩,(R (R (R Z4138 u32 32) u86 86) u96 96)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z11 1),(R Z4158 u86 86),(R u1 Z11 1),(R u1 Z11 1)⟩,⟨Z961,Z5794,Z961,Z961⟩,⟨(R u53 Z1879 53),Z6974,(R u53 Z1879 53),(R u53 Z1879 53)⟩,⟨(R u117 Z2751 117),(R (R (R Z7485 u46 46) u64 64) u110 110),(R u117 Z2751 117),(R u117 Z2751 117)⟩⟩,⟨⟨(R u1 Z180 1),(R (R Z4445 u32 32) u96 96),(R u1 Z180 1),(R u1 Z180 1)⟩,⟨Z1172,Z6282,Z1172,Z1172⟩,⟨(R u57 Z2095 57),(R (R Z7103 u46 46) u110 110),(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨(R u124 (R (R Z3101 u122 122) u123 123) 124),(R Z7686 u64 64),(R u124 (R (R Z3101 u122 122) u123 123) 124),(R u124 (R (R Z3101 u122 122) u123 123) 124)⟩⟩,⟨⟨(R (R Z461 u14 14) u26 26),(R Z4716 u120 120),(R (R Z461 u14 14) u26 26),(R (R Z461 u14 14) u26 26)⟩,⟨Z1373,Z6654,Z1373,Z1373⟩,⟨(R u124 Z2285 124),Z7221,(R u124 Z2285 124),(R u124 Z2285 124)⟩,⟨Z3460,(R (R (R Z7839 u46 46) u64 64) u110 110),Z3460,Z3460⟩⟩,⟨⟨(R u78 Z692 78),(R (R Z5519 u32 32) u96 96),(R u78 Z692 78),(R u78 Z692 78)⟩,⟨(R Z1601 u96 96),Z6839,(R Z1601 u96 96),(R Z1601 u96 96)⟩,⟨(R u121 (R u117 Z2544 117) 121),(R (R Z7366 u46 46) u110 110),(R u121 (R u117 Z2544 117) 121),(R u121 (R u117 Z2544 117) 121)⟩,Z3730⟩⟩,⟨⟨⟨(R u65 Z30 65),Z4234,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R u4 Z990 4),Z5984,(R u4 Z990 4),(R u4 Z990 4)⟩,⟨(R Z1946 u46 46),(R Z7021 u64 64),(R Z1946 u46 46),(R Z1946 u46 46)⟩,⟨(R (R Z2805 u86 86) u120 120),Z7555,(R (R Z2805 u86 86) u120 120),(R (R Z2805 u86 86) u120 120)⟩⟩,⟨⟨(R u78 Z256 78),(R (R Z4467 u32 32) u96 96),(R u78 Z256 78),(R u78 Z256 78)⟩,⟨(R Z1208 u32 32),Z6350,(R Z1208 u32 32),(R Z1208 u32 32)⟩,⟨(R Z2161 u46 46),(R (R Z7141 u46 46) u110 110),(R Z2161 u46 46),(R Z2161 u46 46)⟩,⟨Z3199,(R (R Z7737 u46 46) u110 110),Z3199,Z3199⟩⟩,⟨⟨Z535,(R Z5137 u86 86),Z535,Z535⟩,⟨(R u90 Z1423 90),Z6713,(R u90 Z1423 90),(R u90 Z1423 90)⟩,⟨Z2401,Z7262,Z2401,Z2401⟩,Z3534⟩,⟨⟨(R u15 Z715 15),(R (R Z5608 u32 32) u96 96),(R u15 Z715 15),(R u15 Z715 15)⟩,⟨Z1734,(R Z6883 u64 64),Z1734,Z1734⟩,⟨(R Z2611 u122 122),Z7399,(R Z2611 u122 122),(R Z2611 u122 122)⟩,Z3778⟩⟩,⟨⟨⟨(R u4 (R u1 Z91 1) 4),Z4362,(R u4 (R u1 Z91 1) 4),(R u4 (R u1 Z91 1) 4)⟩,⟨(R u53 Z1043 53),Z6082,(R u53 Z1043 53),(R u53 Z1043 53)⟩,⟨(R u103 Z2004 103),Z7041,(R u103 Z2004 103),(R u103 Z2004 103)⟩,⟨(R Z2881 u64 64),(R Z7604 u64 64),(R Z2881 u64 64),(R Z2881 u64 64)⟩⟩,⟨⟨(R u4 Z341 4),Z4570,(R u4 Z341 4),(R u4 Z341 4)⟩,⟨(R u121 Z1274 121),Z6450,(R u121 Z1274 121),(R u121 Z1274 121)⟩,⟨Z2215,(R (R Z7163 u46 46) u110 110),Z2215,Z2215⟩,⟨(R Z3259 u123 123),Z7784,(R Z3259 u123 123),(R Z3259 u123 123)⟩⟩,⟨⟨(R u4 Z566 4),(R (R Z5240 u32 32) u96 96),(R u4 Z566 4),(R u4 Z566 4)⟩,⟨Z1479,Z6746,Z1479,Z1479⟩,⟨(R u103 Z2435 103),Z7285,(R u103 Z2435 103),(R u103 Z2435 103)⟩,Z3594⟩,⟨⟨(R u78 Z797 78),(R (R Z5626 u32 32) u96 96),(R u78 Z797 78),(R u78 Z797 78)⟩,⟨(R Z1787 u39 39),Z6908,(R Z1787 u39 39),(R Z1787 u39 39)⟩,⟨Z2678,Z7436,Z2678,Z2678⟩,Z3829⟩⟩,⟨⟨⟨(R u68 Z161 68),(R (R Z4423 u32 32) u96 96),(R u68 Z161 68),(R u68 Z161 68)⟩,⟨Z1129,Z6194,Z1129,Z1129⟩,⟨(R u103 Z2029 103),Z7068,(R u103 Z2029 103),(R u103 Z2029 103)⟩,⟨(R u121 Z2944 121),Z7657,(R u121 Z2944 121),(R u121 Z2944 121)⟩⟩,⟨⟨(R u68 Z379 68),Z4626,(R u68 Z379 68),(R u68 Z379 68)⟩,⟨(R (R u90 Z1338 90) u122 122),(R (R Z6554 u46 46) u110 110),(R (R u90 Z1338 90) u122 122),(R (R u90 Z1338 90) u122 122)⟩,⟨Z2243,(R Z7187 u64 64),Z2243,Z2243⟩,⟨Z3355,Z7818,Z3355,Z3355⟩⟩,⟨⟨(R u78 Z631 78),(R (R Z5435 u32 32) u96 96),(R u78 Z631 78),(R u78 Z631 78)⟩,⟨Z1553,Z6791,Z1553,Z1553⟩,⟨Z2487,Z7308,Z2487,Z2487⟩,Z3675⟩,⟨⟨(R u90 Z892 90),(R (R Z5646 u32 32) u96 96),(R u90 Z892 90),(R u90 Z892 90)⟩,⟨(R u4 Z1833 4),Z6934,(R u4 Z1833 4),(R u4 Z1833 4)⟩,⟨(R u53 Z2732 53),Z7466,(R u53 Z2732 53),(R u53 Z2732 53)⟩,Z3880⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),(R Z4184 u86 86),(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z968,Z5800,Z968,Z968⟩,⟨(R u117 (R u103 Z1900 103) 117),Z6979,(R u117 (R u103 Z1900 103) 117),(R u117 (R u103 Z1900 103) 117)⟩,⟨(R u53 Z2755 53),Z7503,(R u53 Z2755 53),(R u53 Z2755 53)⟩⟩,⟨⟨(R u65 Z208 65),(R (R Z4449 u32 32) u96 96),(R u65 Z208 65),(R u65 Z208 65)⟩,⟨Z1177,Z6302,Z1177,Z1177⟩,⟨(R u121 Z2119 121),Z7113,(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨(R u57 (R u53 Z3122 53) 57),(R (R Z7708 u46 46) u110 110),(R u57 (R u53 Z3122 53) 57),(R u57 (R u53 Z3122 53) 57)⟩⟩,⟨⟨(R u90 (R u78 Z472 78) 90),(R (R (R Z5102 u32 32) u86 86) u96 96),(R u90 (R u78 Z472 78) 90),(R u90 (R u78 Z472 78) 90)⟩,⟨Z1384,(R Z6670 u64 64),Z1384,Z1384⟩,⟨(R Z2316 u46 46),(R (R Z7234 u46 46) u110 110),(R Z2316 u46 46),(R Z2316 u46 46)⟩,⟨Z3471,(R (R Z7844 u46 46) u110 110),Z3471,Z3471⟩⟩,⟨⟨(R (R u78 Z702 78) u110 110),Z5560,(R (R u78 Z702 78) u110 110),(R (R u78 Z702 78) u110 110)⟩,⟨Z1659,Z6860,Z1659,Z1659⟩,⟨Z2576,(R Z7382 u64 64),Z2576,Z2576⟩,Z3737⟩⟩,⟨⟨⟨(R u65 Z34 65),(R Z4240 u120 120),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R u68 Z1006 68),(R (R Z6014 u46 46) u110 110),(R u68 Z1006 68),(R u68 Z1006 68)⟩,⟨Z1954,(R Z7026 u64 64),Z1954,Z1954⟩,⟨(R u53 Z2810 53),(R Z7565 u64 64),(R u53 Z2810 53),(R u53 Z2810 53)⟩⟩,⟨⟨Z281,Z4478,Z281,Z281⟩,⟨(R (R (R Z1232 u86 86) u96 96) u120 120),(R (R Z6386 u46 46) u110 110),(R (R (R Z1232 u86 86) u96 96) u120 120),(R (R (R Z1232 u86 86) u96 96) u120 120)⟩,⟨(R (R Z2183 u110 110) u122 122),(R Z7151 u64 64),(R (R Z2183 u110 110) u122 122),(R (R Z2183 u110 110) u122 122)⟩,⟨(R (R Z3209 u110 110) u122 122),(R Z7758 u64 64),(R (R Z3209 u110 110) u122 122),(R (R Z3209 u110 110) u122 122)⟩⟩,⟨⟨(R Z544 u79 79),(R Z5170 u86 86),(R Z544 u79 79),(R Z544 u79 79)⟩,⟨(R u124 (R u90 Z1435 90) 124),Z6722,(R u124 (R u90 Z1435 90) 124),(R u124 (R u90 Z1435 90) 124)⟩,⟨Z2407,Z7267,Z2407,Z2407⟩,Z3550⟩,⟨⟨(R u15 Z719 15),(R (R Z5612 u32 32) u96 96),(R u15 Z719 15),(R u15 Z719 15)⟩,⟨Z1744,Z6889,Z1744,Z1744⟩,⟨Z2635,Z7409,Z2635,Z2635⟩,Z3786⟩⟩,⟨⟨⟨(R u68 (R u65 Z117 65) 68),(R (R Z4372 u32 32) u96 96),(R u68 (R u65 Z117 65) 68),(R u68 (R u65 Z117 65) 68)⟩,⟨(R u117 Z1067 117),(R Z6098 u64 64),(R u117 Z1067 117),(R u117 Z1067 117)⟩,⟨(R u103 Z2009 103),Z7048,(R u103 Z2009 103),(R u103 Z2009 103)⟩,⟨(R u57 Z2918 57),(R Z7622 u64 64),(R u57 Z2918 57),(R u57 Z2918 57)⟩⟩,⟨⟨(R u4 Z351 4),Z4590,(R u4 Z351 4),(R u4 Z351 4)⟩,⟨(R u121 Z1280 121),Z6486,(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨Z2220,(R (R Z7168 u46 46) u110 110),Z2220,Z2220⟩,⟨(R u124 Z3296 124),(R Z7790 u64 64),(R u124 Z3296 124),(R u124 Z3296 124)⟩⟩,⟨⟨(R u68 Z581 68),(R (R Z5246 u32 32) u96 96),(R u68 Z581 68),(R u68 Z581 68)⟩,⟨Z1495,Z6758,Z1495,Z1495⟩,⟨(R u103 Z2444 103),(R (R (R Z7289 u46 46) u64 64) u110 110),(R u103 Z2444 103),(R u103 Z2444 103)⟩,Z3613⟩,⟨⟨(R u1 Z814 1),(R (R Z5631 u32 32) u96 96),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R u103 Z1796 103),(R (R Z6913 u46 46) u110 110),(R u103 Z1796 103),(R u103 Z1796 103)⟩,⟨(R u124 Z2694 124),Z7441,(R u124 Z2694 124),(R u124 Z2694 124)⟩,Z3840⟩⟩,⟨⟨⟨(R u68 Z165 68),(R (R Z4431 u32 32) u96 96),(R u68 Z165 68),(R u68 Z165 68)⟩,⟨Z1146,Z6214,Z1146,Z1146⟩,⟨Z2047,Z7076,Z2047,Z2047⟩,⟨(R u57 Z2954 57),Z7667,(R u57 Z2954 57),(R u57 Z2954 57)⟩⟩,⟨⟨(R u1 Z392 1),Z4642,(R u1 Z392 1),(R u1 Z392 1)⟩,⟨Z1346,Z6594,Z1346,Z1346⟩,⟨(R Z2266 u60 60),Z7193,(R Z2266 u60 60),(R Z2266 u60 60)⟩,⟨Z3373,(R Z7822 u64 64),Z3373,Z3373⟩⟩,⟨⟨(R u78 Z635 78),(R (R (R Z5439 u32 32) u96 96) u120 120),(R u78 Z635 78),(R u78 Z635 78)⟩,⟨(R u15 Z1567 15),Z6807,(R u15 Z1567 15),(R u15 Z1567 15)⟩,⟨Z2497,Z7321,Z2497,Z2497⟩,Z3692⟩,⟨⟨Z917,Z5666,Z917,Z917⟩,⟨(R u4 Z1838 4),Z6941,(R u4 Z1838 4),(R u4 Z1838 4)⟩,⟨(R u117 Z2738 117),Z7472,(R u117 Z2738 117),(R u117 Z2738 117)⟩,Z3884⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z4206,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u4 Z976 4),(R Z5834 u120 120),(R u4 Z976 4),(R u4 Z976 4)⟩,⟨(R u117 (R u103 Z1909 103) 117),(R Z6991 u64 64),(R u117 (R u103 Z1909 103) 117),(R u117 (R u103 Z1909 103) 117)⟩,⟨(R u53 Z2759 53),Z7522,(R u53 Z2759 53),(R u53 Z2759 53)⟩⟩,⟨⟨(R u65 Z218 65),(R (R (R Z4454 u32 32) u96 96) u120 120),(R u65 Z218 65),(R u65 Z218 65)⟩,⟨Z1181,Z6318,Z1181,Z1181⟩,⟨(R u121 Z2126 121),(R Z7117 u64 64),(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨(R u121 (R u117 Z3148 117) 121),(R Z7726 u64 64),(R u121 (R u117 Z3148 117) 121),(R u121 (R u117 Z3148 117) 121)⟩⟩,⟨⟨(R u90 (R u78 Z485 78) 90),(R (R (R Z5118 u32 32) u86 86) u96 96),(R u90 (R u78 Z485 78) 90),(R u90 (R u78 Z485 78) 90)⟩,⟨(R Z1392 u123 123),Z6682,(R Z1392 u123 123),(R Z1392 u123 123)⟩,⟨Z2321,Z7245,Z2321,Z2321⟩,⟨Z3498,(R Z7852 u64 64),Z3498,Z3498⟩⟩,⟨⟨(R u15 Z707 15),(R (R Z5589 u32 32) u96 96),(R u15 Z707 15),(R u15 Z707 15)⟩,⟨(R u65 Z1692 65),(R (R Z6870 u46 46) u110 110),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨Z2585,(R Z7387 u64 64),Z2585,Z2585⟩,Z3756⟩⟩,⟨⟨⟨(R u4 (R u1 Z39 1) 4),(R (R Z4320 u32 32) u96 96),(R u4 (R u1 Z39 1) 4),(R u4 (R u1 Z39 1) 4)⟩,⟨(R u68 Z1013 68),Z6034,(R u68 Z1013 68),(R u68 Z1013 68)⟩,⟨Z1966,(R Z7030 u64 64),Z1966,Z1966⟩,⟨(R u117 Z2843 117),(R (R Z7574 u46 46) u110 110),(R u117 Z2843 117),(R u117 Z2843 117)⟩⟩,⟨⟨Z310,Z4496,Z310,Z310⟩,⟨(R u57 Z1248 57),Z6406,(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨(R (R Z2188 u110 110) u122 122),Z7155,(R (R Z2188 u110 110) u122 122),(R (R Z2188 u110 110) u122 122)⟩,⟨(R Z3234 u64 64),(R (R Z7763 u46 46) u110 110),(R Z3234 u64 64),(R Z3234 u64 64)⟩⟩,⟨⟨(R u4 Z551 4),(R (R Z5209 u32 32) u96 96),(R u4 Z551 4),(R u4 Z551 4)⟩,⟨Z1469,Z6731,Z1469,Z1469⟩,⟨(R u15 Z2414 15),Z7273,(R u15 Z2414 15),(R u15 Z2414 15)⟩,Z3581⟩,⟨⟨(R u15 Z724 15),(R (R Z5617 u32 32) u96 96),(R u15 Z724 15),(R u15 Z724 15)⟩,⟨Z1755,Z6898,Z1755,Z1755⟩,⟨(R Z2660 u123 123),Z7423,(R Z2660 u123 123),(R Z2660 u123 123)⟩,Z3799⟩⟩,⟨⟨⟨(R u4 Z152 4),Z4396,(R u4 Z152 4),(R u4 Z152 4)⟩,⟨Z1087,Z6146,Z1087,Z1087⟩,⟨(R u103 Z2018 103),(R Z7052 u64 64),(R u103 Z2018 103),(R u103 Z2018 103)⟩,⟨(R u57 Z2927 57),(R (R Z7639 u46 46) u110 110),(R u57 Z2927 57),(R u57 Z2927 57)⟩⟩,⟨⟨(R u68 Z365 68),Z4598,(R u68 Z365 68),(R u68 Z365 68)⟩,⟨(R u90 Z1320 90),Z6502,(R u90 Z1320 90),(R u90 Z1320 90)⟩,⟨Z2230,(R Z7172 u64 64),Z2230,Z2230⟩,⟨Z3321,(R Z7795 u64 64),Z3321,Z3321⟩⟩,⟨⟨(R u68 Z589 68),(R Z5299 u120 120),(R u68 Z589 68),(R u68 Z589 68)⟩,⟨Z1499,(R Z6763 u64 64),Z1499,Z1499⟩,⟨Z2461,Z7295,Z2461,Z2461⟩,Z3641⟩,⟨⟨(R u65 Z851 65),(R (R Z5636 u32 32) u96 96),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨(R u103 Z1808 103),Z6917,(R u103 Z1808 103),(R u103 Z1808 103)⟩,⟨(R Z2715 u120 120),Z7455,(R Z2715 u120 120),(R Z2715 u120 120)⟩,Z3868⟩⟩,⟨⟨⟨(R u68 Z169 68),(R (R Z4436 u32 32) u96 96),(R u68 Z169 68),(R u68 Z169 68)⟩,⟨Z1158,Z6234,Z1158,Z1158⟩,⟨(R u103 Z2061 103),(R Z7081 u64 64),(R u103 Z2061 103),(R u103 Z2061 103)⟩,⟨(R u57 Z3014 57),(R (R Z7674 u46 46) u110 110),(R u57 Z3014 57),(R u57 Z3014 57)⟩⟩,⟨⟨(R u65 Z422 65),Z4656,(R u65 Z422 65),(R u65 Z422 65)⟩,⟨Z1358,Z6622,Z1358,Z1358⟩,⟨(R u124 Z2271 124),(R (R Z7198 u46 46) u110 110),(R u124 Z2271 124),(R u124 Z2271 124)⟩,⟨Z3380,(R (R (R Z7829 u46 46) u64 64) u110 110),Z3380,Z3380⟩⟩,⟨⟨(R u78 Z679 78),(R (R Z5509 u32 32) u96 96),(R u78 Z679 78),(R u78 Z679 78)⟩,⟨Z1571,Z6822,Z1571,Z1571⟩,⟨(R Z2501 u110 110),Z7338,(R Z2501 u110 110),(R Z2501 u110 110)⟩,Z3712⟩,⟨⟨Z938,Z5755,Z938,Z938⟩,⟨(R u68 Z1854 68),(R Z6945 u64 64),(R u68 Z1854 68),(R u68 Z1854 68)⟩,⟨(R u117 Z2742 117),Z7476,(R u117 Z2742 117),(R u117 Z2742 117)⟩,Z3966⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z4218,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R u4 Z984 4),Z5970,(R u4 Z984 4),(R u4 Z984 4)⟩,⟨(R u117 Z1917 117),Z7007,(R u117 Z1917 117),(R u117 Z1917 117)⟩,⟨(R u53 Z2763 53),Z7546,(R u53 Z2763 53),(R u53 Z2763 53)⟩⟩,⟨⟨(R Z249 u14 14),(R (R Z4463 u32 32) u96 96),(R Z249 u14 14),(R Z249 u14 14)⟩,⟨Z1198,(R (R Z6334 u46 46) u110 110),Z1198,Z1198⟩,⟨Z2151,Z7131,Z2151,Z2151⟩,⟨(R Z3180 u64 64),Z7730,(R Z3180 u64 64),(R Z3180 u64 64)⟩⟩,⟨⟨(R u15 Z505 15),(R (R (R Z5122 u32 32) u86 86) u96 96),(R u15 Z505 15),(R u15 Z505 15)⟩,⟨(R (R Z1418 u26 26) u60 60),(R (R (R Z6697 u46 46) u64 64) u110 110),(R (R Z1418 u26 26) u60 60),(R (R Z1418 u26 26) u60 60)⟩,⟨(R Z2344 u110 110),Z7254,(R Z2344 u110 110),(R Z2344 u110 110)⟩,Z3505⟩,⟨⟨(R u15 Z711 15),(R (R Z5593 u32 32) u96 96),(R u15 Z711 15),(R u15 Z711 15)⟩,⟨Z1706,Z6876,Z1706,Z1706⟩,⟨Z2605,Z7395,Z2605,Z2605⟩,Z3762⟩⟩,⟨⟨⟨(R u68 (R u65 Z65 65) 68),Z4342,(R u68 (R u65 Z65 65) 68),(R u68 (R u65 Z65 65) 68)⟩,⟨Z1023,Z6050,Z1023,Z1023⟩,⟨Z1973,(R Z7035 u64 64),Z1973,Z1973⟩,⟨(R u117 Z2847 117),Z7586,(R u117 Z2847 117),(R u117 Z2847 117)⟩⟩,⟨⟨Z334,Z4558,Z334,Z334⟩,⟨(R u121 (R u90 Z1265 90) 121),Z6426,(R u121 (R u90 Z1265 90) 121),(R u121 (R u90 Z1265 90) 121)⟩,⟨Z2198,(R (R Z7159 u46 46) u110 110),Z2198,Z2198⟩,⟨Z3246,(R (R Z7772 u46 46) u110 110),Z3246,Z3246⟩⟩,⟨⟨(R u4 Z560 4),(R (R Z5235 u32 32) u96 96),(R u4 Z560 4),(R u4 Z560 4)⟩,⟨Z1473,Z6737,Z1473,Z1473⟩,⟨(R u103 Z2429 103),Z7280,(R u103 Z2429 103),(R u103 Z2429 103)⟩,Z3586⟩,⟨⟨Z758,(R (R (R Z5621 u32 32) u96 96) u120 120),Z758,Z758⟩,⟨Z1763,Z6902,Z1763,Z1763⟩,⟨Z2666,(R (R Z7430 u46 46) u110 110),Z2666,Z2666⟩,Z3823⟩⟩,⟨⟨⟨(R u4 Z156 4),Z4414,(R u4 Z156 4),(R u4 Z156 4)⟩,⟨Z1098,(R Z6168 u64 64),Z1098,Z1098⟩,⟨(R u103 Z2025 103),Z7059,(R u103 Z2025 103),(R u103 Z2025 103)⟩,⟨(R u121 Z2940 121),Z7643,(R u121 Z2940 121),(R u121 Z2940 121)⟩⟩,⟨⟨(R u68 Z372 68),Z4614,(R u68 Z372 68),(R u68 Z372 68)⟩,⟨(R u90 Z1328 90),Z6514,(R u90 Z1328 90),(R u90 Z1328 90)⟩,⟨(R Z2239 u123 123),Z7180,(R Z2239 u123 123),(R Z2239 u123 123)⟩,⟨Z3341,Z7805,Z3341,Z3341⟩⟩,⟨⟨Z599,(R Z5427 u120 120),Z599,Z599⟩,⟨(R u90 (R u78 Z1532 78) 90),Z6787,(R u90 (R u78 Z1532 78) 90),(R u90 (R u78 Z1532 78) 90)⟩,⟨(R (R Z2477 u46 46) u64 64),(R (R Z7303 u46 46) u110 110),(R (R Z2477 u46 46) u64 64),(R (R Z2477 u46 46) u64 64)⟩,Z3649⟩,⟨⟨Z887,(R (R Z5641 u32 32) u96 96),Z887,Z887⟩,⟨(R u4 Z1825 4),Z6927,(R u4 Z1825 4),(R u4 Z1825 4)⟩,⟨(R u53 Z2726 53),(R Z7460 u64 64),(R u53 Z2726 53),(R u53 Z2726 53)⟩,Z3876⟩⟩,⟨⟨⟨(R u68 Z173 68),(R (R Z4441 u32 32) u96 96),(R u68 Z173 68),(R u68 Z173 68)⟩,⟨Z1165,Z6266,Z1165,Z1165⟩,⟨(R Z2082 u120 120),Z7093,(R Z2082 u120 120),(R Z2082 u120 120)⟩,⟨(R u124 Z3097 124),Z7679,(R u124 Z3097 124),(R u124 Z3097 124)⟩⟩,⟨⟨(R u65 Z430 65),(R Z4678 u120 120),(R u65 Z430 65),(R u65 Z430 65)⟩,⟨Z1367,(R (R Z6638 u46 46) u110 110),Z1367,Z1367⟩,⟨Z2279,Z7209,Z2279,Z2279⟩,⟨Z3415,Z7834,Z3415,Z3415⟩⟩,⟨⟨(R u78 Z684 78),(R (R Z5514 u32 32) u96 96),(R u78 Z684 78),(R u78 Z684 78)⟩,⟨Z1592,Z6826,Z1592,Z1592⟩,⟨(R Z2506 u110 110),(R Z7342 u64 64),(R Z2506 u110 110),(R Z2506 u110 110)⟩,Z3722⟩,⟨⟨Z950,(R Z5785 u120 120),Z950,Z950⟩,⟨(R u68 Z1862 68),(R (R Z6967 u46 46) u110 110),(R u68 Z1862 68),(R u68 Z1862 68)⟩,⟨(R u117 Z2747 117),Z7481,(R u117 Z2747 117),(R u117 Z2747 117)⟩,(R (R (R Z4140 u32 32) u86 86) u96 96)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z12 1),(R Z4166 u86 86),(R u1 Z12 1),(R u1 Z12 1)⟩,⟨Z964,Z5795,Z964,Z964⟩,⟨(R u53 Z1888 53),Z6976,(R u53 Z1888 53),(R u53 Z1888 53)⟩,⟨(R u117 Z2752 117),Z7486,(R u117 Z2752 117),(R u117 Z2752 117)⟩⟩,⟨⟨(R u65 Z202 65),(R (R Z4446 u32 32) u96 96),(R u65 Z202 65),(R u65 Z202 65)⟩,⟨Z1174,Z6286,Z1174,Z1174⟩,⟨(R u121 Z2112 121),Z7107,(R u121 Z2112 121),(R u121 Z2112 121)⟩,⟨(R u124 (R (R Z3102 u122 122) u123 123) 124),(R Z7687 u64 64),(R u124 (R (R Z3102 u122 122) u123 123) 124),(R u124 (R (R Z3102 u122 122) u123 123) 124)⟩⟩,⟨⟨(R Z462 u14 14),(R Z5071 u86 86),(R Z462 u14 14),(R Z462 u14 14)⟩,⟨Z1375,(R (R Z6658 u46 46) u110 110),Z1375,Z1375⟩,⟨(R u124 Z2287 124),Z7227,(R u124 Z2287 124),(R u124 Z2287 124)⟩,⟨Z3462,Z7840,Z3462,Z3462⟩⟩,⟨⟨(R u78 Z695 78),(R (R Z5520 u32 32) u96 96),(R u78 Z695 78),(R u78 Z695 78)⟩,⟨(R (R Z1602 u79 79) u96 96),Z6842,(R (R Z1602 u79 79) u96 96),(R (R Z1602 u79 79) u96 96)⟩,⟨(R u121 (R u117 Z2550 117) 121),Z7368,(R u121 (R u117 Z2550 117) 121),(R u121 (R u117 Z2550 117) 121)⟩,Z3732⟩⟩,⟨⟨⟨(R u65 Z31 65),Z4236,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u68 Z999 68),Z6002,(R u68 Z999 68),(R u68 Z999 68)⟩,⟨(R Z1948 u46 46),Z7022,(R Z1948 u46 46),(R Z1948 u46 46)⟩,⟨Z2806,(R Z7556 u64 64),Z2806,Z2806⟩⟩,⟨⟨(R u78 Z263 78),(R (R Z4468 u32 32) u96 96),(R u78 Z263 78),(R u78 Z263 78)⟩,⟨(R (R Z1229 u86 86) u96 96),Z6354,(R (R Z1229 u86 86) u96 96),(R (R Z1229 u86 86) u96 96)⟩,⟨Z2164,Z7142,Z2164,Z2164⟩,⟨(R (R Z3205 u110 110) u122 122),(R (R Z7744 u46 46) u110 110),(R (R Z3205 u110 110) u122 122),(R (R Z3205 u110 110) u122 122)⟩⟩,⟨⟨(R Z540 u79 79),(R Z5157 u86 86),(R Z540 u79 79),(R Z540 u79 79)⟩,⟨(R u124 (R u90 Z1424 90) 124),Z6714,(R u124 (R u90 Z1424 90) 124),(R u124 (R u90 Z1424 90) 124)⟩,⟨Z2402,Z7263,Z2402,Z2402⟩,Z3540⟩,⟨⟨(R u15 Z716 15),(R (R Z5609 u32 32) u96 96),(R u15 Z716 15),(R u15 Z716 15)⟩,⟨Z1735,Z6884,Z1735,Z1735⟩,⟨Z2613,Z7400,Z2613,Z2613⟩,Z3780⟩⟩,⟨⟨⟨(R u4 (R u1 Z92 1) 4),(R (R Z4369 u32 32) u96 96),(R u4 (R u1 Z92 1) 4),(R u4 (R u1 Z92 1) 4)⟩,⟨(R u117 Z1062 117),(R (R Z6086 u46 46) u110 110),(R u117 Z1062 117),(R u117 Z1062 117)⟩,⟨(R u103 Z2005 103),Z7042,(R u103 Z2005 103),(R u103 Z2005 103)⟩,⟨(R Z2883 u64 64),(R (R Z7619 u46 46) u110 110),(R Z2883 u64 64),(R Z2883 u64 64)⟩⟩,⟨⟨(R u4 Z345 4),Z4572,(R u4 Z345 4),(R u4 Z345 4)⟩,⟨(R u121 Z1276 121),Z6462,(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨Z2216,Z7164,Z2216,Z2216⟩,⟨(R Z3260 u123 123),(R Z7786 u64 64),(R Z3260 u123 123),(R Z3260 u123 123)⟩⟩,⟨⟨(R u68 Z574 68),(R (R Z5241 u32 32) u96 96),(R u68 Z574 68),(R u68 Z574 68)⟩,⟨Z1481,(R Z6747 u64 64),Z1481,Z1481⟩,⟨(R u103 Z2438 103),(R Z7286 u64 64),(R u103 Z2438 103),(R u103 Z2438 103)⟩,Z3595⟩,⟨⟨(R u78 Z799 78),(R (R Z5627 u32 32) u96 96),(R u78 Z799 78),(R u78 Z799 78)⟩,⟨(R Z1788 u39 39),Z6910,(R Z1788 u39 39),(R Z1788 u39 39)⟩,⟨Z2679,Z7438,Z2679,Z2679⟩,Z3830⟩⟩,⟨⟨⟨(R u68 Z162 68),(R (R Z4424 u32 32) u96 96),(R u68 Z162 68),(R u68 Z162 68)⟩,⟨Z1134,Z6206,Z1134,Z1134⟩,⟨Z2030,Z7070,Z2030,Z2030⟩,⟨(R (R (R u121 Z2945 121) u122 122) u123 123),(R Z7659 u64 64),(R (R (R u121 Z2945 121) u122 122) u123 123),(R (R (R u121 Z2945 121) u122 122) u123 123)⟩⟩,⟨⟨Z384,Z4630,Z384,Z384⟩,⟨(R (R u90 Z1339 90) u122 122),Z6578,(R (R u90 Z1339 90) u122 122),(R (R u90 Z1339 90) u122 122)⟩,⟨Z2247,Z7188,Z2247,Z2247⟩,⟨Z3357,(R (R Z7819 u46 46) u110 110),Z3357,Z3357⟩⟩,⟨⟨(R u78 Z632 78),(R (R Z5436 u32 32) u96 96),(R u78 Z632 78),(R u78 Z632 78)⟩,⟨Z1564,(R Z6792 u64 64),Z1564,Z1564⟩,⟨Z2488,Z7318,Z2488,Z2488⟩,Z3677⟩,⟨⟨(R u90 Z899 90),(R (R (R Z5648 u32 32) u96 96) u120 120),(R u90 Z899 90),(R u90 Z899 90)⟩,⟨(R u4 Z1834 4),Z6935,(R u4 Z1834 4),(R u4 Z1834 4)⟩,⟨(R u53 Z2735 53),Z7468,(R u53 Z2735 53),(R u53 Z2735 53)⟩,Z3881⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z4200,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨Z969,Z5802,Z969,Z969⟩,⟨(R u117 Z1903 117),Z6980,(R u117 Z1903 117),(R u117 Z1903 117)⟩,⟨(R u53 Z2756 53),(R (R Z7508 u46 46) u110 110),(R u53 Z2756 53),(R u53 Z2756 53)⟩⟩,⟨⟨(R u65 Z212 65),(R (R Z4450 u32 32) u96 96),(R u65 Z212 65),(R u65 Z212 65)⟩,⟨Z1178,Z6306,Z1178,Z1178⟩,⟨(R u121 Z2121 121),(R (R Z7114 u46 46) u110 110),(R u121 Z2121 121),(R u121 Z2121 121)⟩,⟨(R u57 (R u53 Z3123 53) 57),(R (R Z7719 u46 46) u110 110),(R u57 (R u53 Z3123 53) 57),(R u57 (R u53 Z3123 53) 57)⟩⟩,⟨⟨(R u78 Z473 78),(R Z5113 u86 86),(R u78 Z473 78),(R u78 Z473 78)⟩,⟨(R Z1389 u123 123),(R Z6672 u64 64),(R Z1389 u123 123),(R Z1389 u123 123)⟩,⟨(R Z2318 u46 46),Z7235,(R Z2318 u46 46),(R Z2318 u46 46)⟩,⟨Z3491,(R (R (R Z7845 u46 46) u64 64) u110 110),Z3491,Z3491⟩⟩,⟨⟨(R (R u78 Z703 78) u110 110),Z5566,(R (R u78 Z703 78) u110 110),(R (R u78 Z703 78) u110 110)⟩,⟨(R u1 Z1663 1),(R Z6862 u64 64),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨Z2581,(R (R Z7384 u46 46) u110 110),Z2581,Z2581⟩,Z3738⟩⟩,⟨⟨⟨(R u4 (R u1 Z36 1) 4),Z4248,(R u4 (R u1 Z36 1) 4),(R u4 (R u1 Z36 1) 4)⟩,⟨(R u68 Z1008 68),Z6018,(R u68 Z1008 68),(R u68 Z1008 68)⟩,⟨Z1957,(R (R Z7027 u46 46) u110 110),Z1957,Z1957⟩,⟨(R u53 Z2817 53),(R Z7566 u64 64),(R u53 Z2817 53),(R u53 Z2817 53)⟩⟩,⟨⟨(R u15 Z289 15),Z4480,(R u15 Z289 15),(R u15 Z289 15)⟩,⟨(R (R Z1233 u96 96) u120 120),Z6394,(R (R Z1233 u96 96) u120 120),(R (R Z1233 u96 96) u120 120)⟩,⟨(R (R Z2185 u110 110) u122 122),Z7152,(R (R Z2185 u110 110) u122 122),(R (R Z2185 u110 110) u122 122)⟩,⟨Z3211,(R (R Z7759 u46 46) u110 110),Z3211,Z3211⟩⟩,⟨⟨(R Z545 u79 79),(R Z5171 u86 86),(R Z545 u79 79),(R Z545 u79 79)⟩,⟨(R u124 (R u90 Z1436 90) 124),Z6725,(R u124 (R u90 Z1436 90) 124),(R u124 (R u90 Z1436 90) 124)⟩,⟨(R u15 Z2408 15),(R (R Z7268 u46 46) u110 110),(R u15 Z2408 15),(R u15 Z2408 15)⟩,Z3574⟩,⟨⟨(R u15 Z720 15),(R (R (R Z5613 u32 32) u96 96) u120 120),(R u15 Z720 15),(R u15 Z720 15)⟩,⟨Z1746,Z6892,Z1746,Z1746⟩,⟨Z2639,(R Z7410 u64 64),Z2639,Z2639⟩,Z3787⟩⟩,⟨⟨⟨(R u68 (R u65 Z118 65) 68),Z4376,(R u68 (R u65 Z118 65) 68),(R u68 (R u65 Z118 65) 68)⟩,⟨(R u117 Z1069 117),Z6110,(R u117 Z1069 117),(R u117 Z1069 117)⟩,⟨(R u103 Z2010 103),(R (R Z7049 u46 46) u110 110),(R u103 Z2010 103),(R u103 Z2010 103)⟩,⟨(R u57 Z2921 57),Z7625,(R u57 Z2921 57),(R u57 Z2921 57)⟩⟩,⟨⟨(R u4 Z352 4),Z4592,(R u4 Z352 4),(R u4 Z352 4)⟩,⟨(R u90 Z1315 90),(R Z6490 u64 64),(R u90 Z1315 90),(R u90 Z1315 90)⟩,⟨Z2222,(R (R (R Z7169 u46 46) u64 64) u110 110),Z2222,Z2222⟩,⟨(R u124 Z3302 124),(R (R Z7791 u46 46) u110 110),(R u124 Z3302 124),(R u124 Z3302 124)⟩⟩,⟨⟨(R u68 Z583 68),(R Z5254 u120 120),(R u68 Z583 68),(R u68 Z583 68)⟩,⟨Z1496,(R (R Z6760 u46 46) u110 110),Z1496,Z1496⟩,⟨(R Z2450 u79 79),Z7290,(R Z2450 u79 79),(R Z2450 u79 79)⟩,Z3620⟩,⟨⟨(R u65 Z840 65),(R (R Z5632 u32 32) u96 96),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R u103 Z1802 103),Z6914,(R u103 Z1802 103),(R u103 Z1802 103)⟩,⟨(R u124 Z2701 124),Z7442,(R u124 Z2701 124),(R u124 Z2701 124)⟩,Z3854⟩⟩,⟨⟨⟨(R u68 Z166 68),(R (R Z4432 u32 32) u96 96),(R u68 Z166 68),(R u68 Z166 68)⟩,⟨Z1151,(R (R Z6218 u46 46) u110 110),Z1151,Z1151⟩,⟨(R Z2052 u39 39),Z7077,(R Z2052 u39 39),(R Z2052 u39 39)⟩,⟨(R u57 Z3010 57),(R (R Z7669 u46 46) u110 110),(R u57 Z3010 57),(R u57 Z3010 57)⟩⟩,⟨⟨(R u65 Z415 65),Z4650,(R u65 Z415 65),(R u65 Z415 65)⟩,⟨Z1347,(R Z6600 u64 64),Z1347,Z1347⟩,⟨(R Z2267 u60 60),Z7195,(R Z2267 u60 60),(R Z2267 u60 60)⟩,⟨Z3375,Z7825,Z3375,Z3375⟩⟩,⟨⟨Z644,(R (R Z5441 u32 32) u96 96),Z644,Z644⟩,⟨Z1568,Z6818,Z1568,Z1568⟩,⟨Z2498,Z7332,Z2498,Z2498⟩,Z3707⟩,⟨⟨Z924,Z5675,Z924,Z924⟩,⟨(R u68 Z1848 68),(R (R Z6942 u46 46) u110 110),(R u68 Z1848 68),(R u68 Z1848 68)⟩,⟨(R u117 Z2739 117),(R Z7473 u64 64),(R u117 Z2739 117),(R u117 Z2739 117)⟩,Z3885⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z4208,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u4 Z978 4),(R Z5843 u120 120),(R u4 Z978 4),(R u4 Z978 4)⟩,⟨(R u117 (R u103 Z1911 103) 117),Z7002,(R u117 (R u103 Z1911 103) 117),(R u117 (R u103 Z1911 103) 117)⟩,⟨(R u53 Z2760 53),(R Z7538 u64 64),(R u53 Z2760 53),(R u53 Z2760 53)⟩⟩,⟨⟨(R u65 Z219 65),(R (R (R Z4456 u32 32) u96 96) u120 120),(R u65 Z219 65),(R u65 Z219 65)⟩,⟨Z1182,Z6322,Z1182,Z1182⟩,⟨(R u121 Z2128 121),Z7122,(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨(R u121 (R u117 Z3149 117) 121),(R (R Z7727 u46 46) u110 110),(R u121 (R u117 Z3149 117) 121),(R u121 (R u117 Z3149 117) 121)⟩⟩,⟨⟨Z493,(R (R (R Z5119 u32 32) u86 86) u96 96),Z493,Z493⟩,⟨(R Z1393 u123 123),(R Z6686 u64 64),(R Z1393 u123 123),(R Z1393 u123 123)⟩,⟨Z2334,(R Z7247 u64 64),Z2334,Z2334⟩,Z3500⟩,⟨⟨(R u15 Z708 15),(R (R Z5590 u32 32) u96 96),(R u15 Z708 15),(R u15 Z708 15)⟩,⟨(R u65 Z1694 65),Z6872,(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨Z2598,Z7390,Z2598,Z2598⟩,Z3758⟩⟩,⟨⟨⟨(R u68 (R u65 Z62 65) 68),Z4322,(R u68 (R u65 Z62 65) 68),(R u68 (R u65 Z62 65) 68)⟩,⟨(R u68 Z1015 68),Z6038,(R u68 Z1015 68),(R u68 Z1015 68)⟩,⟨Z1969,(R (R Z7031 u46 46) u110 110),Z1969,Z1969⟩,⟨(R u117 (R u103 Z2844 103) 117),Z7576,(R u117 (R u103 Z2844 103) 117),(R u117 (R u103 Z2844 103) 117)⟩⟩,⟨⟨(R u103 Z317 103),(R Z4500 u120 120),(R u103 Z317 103),(R u103 Z317 103)⟩,⟨(R u57 Z1250 57),Z6410,(R u57 Z1250 57),(R u57 Z1250 57)⟩,⟨Z2189,Z7156,Z2189,Z2189⟩,⟨(R Z3235 u64 64),(R (R (R Z7765 u46 46) u64 64) u110 110),(R Z3235 u64 64),(R Z3235 u64 64)⟩⟩,⟨⟨(R u4 Z554 4),(R Z5218 u120 120),(R u4 Z554 4),(R u4 Z554 4)⟩,⟨Z1470,Z6733,Z1470,Z1470⟩,⟨(R u15 Z2417 15),(R (R Z7274 u46 46) u110 110),(R u15 Z2417 15),(R u15 Z2417 15)⟩,Z3582⟩,⟨⟨(R u15 Z725 15),(R (R Z5618 u32 32) u96 96),(R u15 Z725 15),(R u15 Z725 15)⟩,⟨Z1760,Z6899,Z1760,Z1760⟩,⟨(R Z2661 u123 123),Z7425,(R Z2661 u123 123),(R Z2661 u123 123)⟩,Z3801⟩⟩,⟨⟨⟨(R u4 Z153 4),Z4400,(R u4 Z153 4),(R u4 Z153 4)⟩,⟨Z1088,Z6150,Z1088,Z1088⟩,⟨(R u103 Z2021 103),Z7053,(R u103 Z2021 103),(R u103 Z2021 103)⟩,⟨(R u57 Z2928 57),Z7640,(R u57 Z2928 57),(R u57 Z2928 57)⟩⟩,⟨⟨(R u68 Z366 68),Z4600,(R u68 Z366 68),(R u68 Z366 68)⟩,⟨(R u90 Z1322 90),Z6506,(R u90 Z1322 90),(R u90 Z1322 90)⟩,⟨Z2233,Z7173,Z2233,Z2233⟩,⟨Z3325,(R Z7796 u64 64),Z3325,Z3325⟩⟩,⟨⟨(R u68 Z590 68),(R Z5308 u120 120),(R u68 Z590 68),(R u68 Z590 68)⟩,⟨Z1500,Z6767,Z1500,Z1500⟩,⟨Z2463,Z7298,Z2463,Z2463⟩,Z3642⟩,⟨⟨Z859,(R (R Z5637 u32 32) u96 96),Z859,Z859⟩,⟨Z1815,Z6920,Z1815,Z1815⟩,⟨(R u53 Z2721 53),Z7456,(R u53 Z2721 53),(R u53 Z2721 53)⟩,Z3873⟩⟩,⟨⟨⟨(R u68 Z170 68),(R (R Z4437 u32 32) u96 96),(R u68 Z170 68),(R u68 Z170 68)⟩,⟨Z1160,Z6238,Z1160,Z1160⟩,⟨(R u103 Z2065 103),Z7083,(R u103 Z2065 103),(R u103 Z2065 103)⟩,⟨(R u57 Z3015 57),Z7676,(R u57 Z3015 57),(R u57 Z3015 57)⟩⟩,⟨⟨(R u65 Z424 65),(R Z4660 u120 120),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨Z1363,(R Z6626 u64 64),Z1363,Z1363⟩,⟨(R u124 Z2274 124),Z7199,(R u124 Z2274 124),(R u124 Z2274 124)⟩,⟨Z3382,Z7830,Z3382,Z3382⟩⟩,⟨⟨(R u78 Z680 78),(R (R Z5511 u32 32) u96 96),(R u78 Z680 78),(R u78 Z680 78)⟩,⟨(R u15 Z1572 15),Z6823,(R u15 Z1572 15),(R u15 Z1572 15)⟩,⟨(R Z2502 u110 110),(R (R Z7339 u46 46) u110 110),(R Z2502 u110 110),(R Z2502 u110 110)⟩,Z3713⟩,⟨⟨Z940,Z5756,Z940,Z940⟩,⟨(R u68 Z1857 68),Z6947,(R u68 Z1857 68),(R u68 Z1857 68)⟩,⟨(R u117 Z2743 117),Z7477,(R u117 Z2743 117),(R u117 Z2743 117)⟩,(R Z4136 u86 86)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z4228,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R u4 Z986 4),Z5974,(R u4 Z986 4),(R u4 Z986 4)⟩,⟨Z1924,(R Z7008 u64 64),Z1924,Z1924⟩,⟨(R u117 Z2784 117),(R Z7551 u64 64),(R u117 Z2784 117),(R u117 Z2784 117)⟩⟩,⟨⟨(R Z250 u14 14),(R (R Z4464 u32 32) u96 96),(R Z250 u14 14),(R Z250 u14 14)⟩,⟨(R Z1203 u32 32),Z6338,(R Z1203 u32 32),(R Z1203 u32 32)⟩,⟨Z2156,(R (R Z7133 u46 46) u110 110),Z2156,Z2156⟩,⟨(R (R Z3181 u46 46) u64 64),(R Z7731 u64 64),(R (R Z3181 u46 46) u64 64),(R (R Z3181 u46 46) u64 64)⟩⟩,⟨⟨(R u15 Z506 15),(R (R (R (R Z5123 u32 32) u86 86) u96 96) u120 120),(R u15 Z506 15),(R u15 Z506 15)⟩,⟨(R (R Z1419 u32 32) u60 60),(R (R (R Z6698 u46 46) u64 64) u110 110),(R (R Z1419 u32 32) u60 60),(R (R Z1419 u32 32) u60 60)⟩,⟨(R Z2345 u110 110),Z7259,(R Z2345 u110 110),(R Z2345 u110 110)⟩,Z3506⟩,⟨⟨(R u15 Z712 15),(R (R (R Z5594 u32 32) u96 96) u120 120),(R u15 Z712 15),(R u15 Z712 15)⟩,⟨Z1712,(R (R Z6878 u46 46) u110 110),Z1712,Z1712⟩,⟨(R Z2607 u122 122),(R Z7396 u64 64),(R Z2607 u122 122),(R Z2607 u122 122)⟩,Z3763⟩⟩,⟨⟨⟨Z88,Z4344,Z88,Z88⟩,⟨(R u53 Z1027 53),Z6066,(R u53 Z1027 53),(R u53 Z1027 53)⟩,⟨(R Z1974 u110 110),(R Z7036 u64 64),(R Z1974 u110 110),(R Z1974 u110 110)⟩,⟨(R u117 (R u103 Z2848 103) 117),Z7599,(R u117 (R u103 Z2848 103) 117),(R u117 (R u103 Z2848 103) 117)⟩⟩,⟨⟨(R u4 Z335 4),Z4564,(R u4 Z335 4),(R u4 Z335 4)⟩,⟨(R u121 (R u90 Z1268 90) 121),(R (R Z6434 u46 46) u110 110),(R u121 (R u90 Z1268 90) 121),(R u121 (R u90 Z1268 90) 121)⟩,⟨Z2207,Z7160,Z2207,Z2207⟩,⟨Z3247,Z7777,Z3247,Z3247⟩⟩,⟨⟨(R u4 Z561 4),(R (R Z5237 u32 32) u96 96),(R u4 Z561 4),(R u4 Z561 4)⟩,⟨Z1474,Z6740,Z1474,Z1474⟩,⟨Z2430,Z7281,Z2430,Z2430⟩,Z3589⟩,⟨⟨(R u15 Z765 15),(R (R Z5623 u32 32) u96 96),(R u15 Z765 15),(R u15 Z765 15)⟩,⟨Z1765,Z6905,Z1765,Z1765⟩,⟨Z2667,Z7431,Z2667,Z2667⟩,Z3826⟩⟩,⟨⟨⟨(R u4 Z157 4),Z4416,(R u4 Z157 4),(R u4 Z157 4)⟩,⟨Z1099,Z6170,Z1099,Z1099⟩,⟨(R u103 Z2026 103),Z7062,(R u103 Z2026 103),(R u103 Z2026 103)⟩,⟨(R u121 Z2941 121),(R Z7651 u64 64),(R u121 Z2941 121),(R u121 Z2941 121)⟩⟩,⟨⟨(R u68 Z373 68),Z4616,(R u68 Z373 68),(R u68 Z373 68)⟩,⟨(R u90 Z1331 90),(R (R Z6518 u46 46) u110 110),(R u90 Z1331 90),(R u90 Z1331 90)⟩,⟨(R Z2240 u123 123),Z7182,(R Z2240 u123 123),(R Z2240 u123 123)⟩,⟨Z3351,(R (R Z7812 u46 46) u110 110),Z3351,Z3351⟩⟩,⟨⟨(R u15 Z611 15),(R (R Z5431 u32 32) u96 96),(R u15 Z611 15),(R u15 Z611 15)⟩,⟨(R u90 Z1533 90),Z6788,(R u90 Z1533 90),(R u90 Z1533 90)⟩,⟨(R (R Z2478 u46 46) u64 64),Z7304,(R (R Z2478 u46 46) u64 64),(R (R Z2478 u46 46) u64 64)⟩,Z3651⟩,⟨⟨(R Z888 u26 26),(R (R Z5642 u32 32) u96 96),(R Z888 u26 26),(R Z888 u26 26)⟩,⟨(R u4 Z1827 4),(R (R Z6928 u46 46) u110 110),(R u4 Z1827 4),(R u4 Z1827 4)⟩,⟨(R u53 Z2728 53),Z7461,(R u53 Z2728 53),(R u53 Z2728 53)⟩,Z3877⟩⟩,⟨⟨⟨(R u68 Z174 68),(R (R Z4442 u32 32) u96 96),(R u68 Z174 68),(R u68 Z174 68)⟩,⟨Z1166,Z6270,Z1166,Z1166⟩,⟨Z2083,(R Z7094 u64 64),Z2083,Z2083⟩,⟨(R u124 Z3098 124),(R (R Z7682 u46 46) u110 110),(R u124 Z3098 124),(R u124 Z3098 124)⟩⟩,⟨⟨(R u65 Z431 65),(R Z4680 u120 120),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨Z1368,Z6642,Z1368,Z1368⟩,⟨(R u124 Z2280 124),Z7213,(R u124 Z2280 124),(R u124 Z2280 124)⟩,⟨Z3417,Z7835,Z3417,Z3417⟩⟩,⟨⟨(R u78 Z686 78),(R (R Z5515 u32 32) u96 96),(R u78 Z686 78),(R u78 Z686 78)⟩,⟨Z1594,Z6827,Z1594,Z1594⟩,⟨(R u57 (R u53 Z2512 53) 57),Z7347,(R u57 (R u53 Z2512 53) 57),(R u57 (R u53 Z2512 53) 57)⟩,Z3725⟩,⟨⟨Z954,Z5788,Z954,Z954⟩,⟨(R u68 Z1863 68),(R Z6970 u64 64),(R u68 Z1863 68),(R u68 Z1863 68)⟩,⟨(R u117 Z2748 117),(R Z7482 u64 64),(R u117 Z2748 117),(R u117 Z2748 117)⟩,(R Z4142 u86 86)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p28195 ok28195)
