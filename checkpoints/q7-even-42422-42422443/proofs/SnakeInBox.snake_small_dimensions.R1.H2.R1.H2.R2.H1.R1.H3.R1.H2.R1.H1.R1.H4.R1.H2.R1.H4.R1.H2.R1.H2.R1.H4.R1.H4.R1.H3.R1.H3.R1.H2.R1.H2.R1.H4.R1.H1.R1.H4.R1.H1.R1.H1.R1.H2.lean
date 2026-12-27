import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H1_R1_H1_R1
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
private def s27036 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 139646432804869) (lf 155653) (lf 155653)) (node (lf 88253503491431971867082756) (lf 9298140893534214635566) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 8707854107422429315212) (lf 140750105968652) (lf 8707854107422429315212) (lf 8707854107422429315212)) (lf 8389566517)) (node (node (lf 7379454317793767374980) (lf 963882476215304199) (lf 7379454317793767374980) (lf 7379454317793767374980)) (node (lf 97318524510375) (lf 1135009369001230394) (lf 97318524510375) (lf 97318524510375)) (node (lf 122610110881991) (lf 1044923084547358742) (lf 122610110881991) (lf 122610110881991)) (lf 3293443)) (node (node (lf 10403111059) (lf 1026907583170314270) (lf 10403111059) (lf 10403111059)) (node (lf 1531963) (lf 1022431474018287628) (lf 1531963) (lf 1531963)) (node (lf 140202699579551) (lf 891817190561988670) (lf 140202699579551) (lf 140202699579551)) (lf 3309881)) (node (node (lf 12684894363) (lf 117653515960364) (lf 12684894363) (lf 12684894363)) (node (lf 12027664485213765386246) (lf 140754334040102) (lf 12027664485213765386246) (lf 12027664485213765386246)) (node (lf 1941675) (lf 972881985733853246) (lf 1941675) (lf 1941675)) (lf 3449251))) (node (node (node (lf 1204359) (lf 1026916381478387758) (lf 1204359) (lf 1204359)) (node (lf 11745419427) (lf 981896874993221684) (lf 11745419427) (lf 11745419427)) (node (lf 5436448841) (lf 891800696679612430) (lf 5436448841) (lf 5436448841)) (lf 2023655)) (node (node (lf 9887652990688889487364) (lf 981902375437156438) (lf 9887652990688889487364) (lf 9887652990688889487364)) (node (lf 3288702993) (lf 9371981929517390020684) (lf 3288702993) (lf 3288702993)) (node (lf 1777753) (lf 891800697484918810) (lf 1777753) (lf 1777753)) (lf 3293453)) (node (node (lf 84023517438318590189256710) (lf 981871586225586206) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (node (lf 16980091067) (lf 140754333843470) (lf 16980091067) (lf 16980091067)) (node (lf 57731139018789) (lf 1044956070567280732) (lf 57731139018789) (lf 57731139018789)) (lf 3227973)) (node (node (lf 990879889287708812) (lf 1026932871938015276) (lf 990879889287708812) (lf 990879889287708812)) (node (lf 5973286981) (lf 124808529936464) (lf 5973286981) (lf 5973286981)) (node (lf 16980484325) (lf 1153035866970128452) (lf 16980484325) (lf 16980484325)) (lf 3441023))) (node (node (node (lf 1220741) (lf 117656804573236) (lf 1220741) (lf 1220741)) (node (lf 11879653543) (lf 125352379449396) (lf 11879653543) (lf 11879653543)) (node (lf 14430134419) (lf 1153029266276384782) (lf 14430134419) (lf 14430134419)) (lf 2056379)) (node (node (lf 10671480971) (lf 1135026961925505114) (lf 10671480971) (lf 10671480971)) (node (lf 11363446580124630417428) (lf 9372081014206750490710) (lf 11363446580124630417428) (lf 11363446580124630417428)) (node (lf 122610379350171) (lf 990882088713158692) (lf 122610379350171) (lf 122610379350171)) (lf 3227927)) (node (node (lf 5973155865) (lf 9298077834343338311710) (lf 5973155865) (lf 5973155865)) (node (lf 140200551866543) (lf 1022425977399590938) (lf 140200551866543) (lf 140200551866543)) (node (lf 108203214782563847118798918) (lf 1153022670817132582) (lf 108203214782563847118798918) (lf 108203214782563847118798918)) (lf 3359067)) (node (node (lf 88521357582479) (lf 1135032458745249836) (lf 88521357582479) (lf 88521357582479)) (node (lf 6107537483) (lf 124809469542470) (lf 6107537483) (lf 6107537483)) (node (lf 129757943038128) (lf 140752388325468) (lf 129757943038128) (lf 129757943038128)) (lf 981871589245796382))) (node (node (node (lf 79791760605869320014184452) (lf 139646432870407) (lf 79791760605869320014184452) (lf 79791760605869320014184452)) (node (lf 12550758563) (lf 8486466146488078221370) (lf 12550758563) (lf 12550758563)) (node (lf 14832672917) (lf 855787293226024980) (lf 14832672917) (lf 14832672917)) (lf 2089087)) (node (node (lf 11879456909) (lf 1135033558995271782) (lf 11879456909) (lf 11879456909)) (node (lf 16577454231) (lf 1144040757646000230) (lf 16577454231) (lf 16577454231)) (node (lf 1810651) (lf 855785095008075832) (lf 1810651) (lf 1810651)) (lf 3309863)) (node (node (lf 10404368998033136959498) (lf 1035914783767707678) (lf 10404368998033136959498) (lf 10404368998033136959498)) (node (lf 14161633475) (lf 17181925536) (lf 14161633475) (lf 14161633475)) (node (lf 15638241449) (lf 1153040263674527792) (lf 15638241449) (lf 15638241449)) (lf 3457383)) (node (node (lf 8191210140077751713934) (lf 8412553062806469427246) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 44535388872717) (lf 720654015100207116) (lf 44535388872717) (lf 44535388872717)) (lf 2007219) (lf 9060122668)))) (node (node (node (node (lf 548871) (lf 95666437521454) (lf 548871) (lf 548871)) (node (lf 92370051022980) (lf 1135002771931463726) (lf 92370051022980) (lf 92370051022980)) (node (lf 14966988999) (lf 1153042460281896972) (lf 14966988999) (lf 14966988999)) (lf 2007269)) (node (node (lf 1812062219) (lf 1026932874152804428) (lf 1812062219) (lf 1812062219)) (node (lf 97318524477583) (lf 8486466156383682871372) (lf 97318524477583) (lf 97318524477583)) (node (lf 119311441649815) (lf 855787293360242710) (lf 119311441649815) (lf 119311441649815)) (lf 3547567)) (node (node (lf 14161240211) (lf 1144001175226777630) (lf 14161240211) (lf 14161240211)) (node (lf 11585104749883086422042) (lf 1044959917515800588) (lf 11585104749883086422042) (lf 11585104749883086422042)) (node (lf 193520221225040) (lf 122058542678078) (lf 193520221225040) (lf 193520221225040)) (lf 3473723)) (node (node (lf 14832328845) (lf 138546787024940) (lf 14832328845) (lf 14832328845)) (node (lf 15503794375) (lf 1022431476434206768) (lf 15503794375) (lf 15503794375)) (node (lf 1663147) (lf 140750643232836) (lf 1663147) (lf 1663147)) (lf 3187075))) (node (node (node (lf 1335435) (lf 95665565057031) (lf 1335435) (lf 1335435)) (node (lf 1384489) (lf 1135019264605519924) (lf 1384489) (lf 1384489)) (node (lf 1712329) (lf 122056529264654) (lf 1712329) (lf 1712329)) (lf 13872496543863466164312)) (node (node (lf 9887797121270329483268) (lf 1035945571099918422) (lf 9887797121270329483268) (lf 9887797121270329483268)) (node (lf 97318457376912) (lf 8412697199984778100822) (lf 97318457376912) (lf 97318457376912)) (node (lf 8120901657) (lf 1044923084815794202) (lf 8120901657) (lf 8120901657)) (lf 3244303)) (node (node (lf 14429659287) (lf 1134993975837884446) (lf 14429659287) (lf 14429659287)) (node (lf 4228341791) (lf 1022425976996937748) (lf 4228341791) (lf 4228341791)) (node (lf 130307766132901) (lf 6789194542823244169252) (lf 130307766132901) (lf 130307766132901)) (lf 3211591)) (node (node (lf 990895282853150860) (lf 981902372551442476) (lf 990895282853150860) (lf 990895282853150860)) (node (lf 7047159881) (lf 127558584074344) (lf 7047159881) (lf 7047159881)) (node (lf 7449927727) (lf 8560226107782356140102) (lf 7449927727) (lf 7449927727)) (lf 139647037456389))) (node (node (node (lf 188423) (lf 125353251864628) (lf 188423) (lf 188423)) (node (lf 12416524453) (lf 138546787582004) (lf 12416524453) (lf 12416524453)) (node (lf 14564352197) (lf 1153049057485979662) (lf 14564352197) (lf 14564352197)) (lf 1711436586065756268)) (node (node (lf 1187857) (lf 1035953267681312868) (lf 1187857) (lf 1187857)) (node (lf 11363716797751741415444) (lf 1035947769116541018) (lf 11363716797751741415444) (lf 11363716797751741415444)) (node (lf 9224371956933029675210) (lf 103365234393126) (lf 9224371956933029675210) (lf 9224371956933029675210)) (lf 3162395)) (node (node (lf 14563877015) (lf 8486466131094915432478) (lf 14563877015) (lf 14563877015)) (node (lf 17114325151) (lf 124806919094328) (lf 17114325151) (lf 17114325151)) (node (lf 1108013067185963174) (lf 1153042462026727462) (lf 1108013067185963174) (lf 1108013067185963174)) (lf 3490139)) (node (node (lf 122606352326799) (lf 138546787581996) (lf 122606352326799) (lf 122606352326799)) (node (lf 13758980291) (lf 1022438075651555408) (lf 13758980291) (lf 13758980291)) (lf 958563) (lf 86869471903749))) (node (node (node (lf 1384583) (lf 963872580610506759) (lf 1384583) (lf 1384583)) (node (lf 11068532859376786292772) (lf 8412697184591615311930) (lf 11068532859376786292772) (lf 11068532859376786292772)) (node (lf 990910679371776148) (lf 720660612841160726) (lf 990910679371776148) (lf 990910679371776148)) (lf 1720444884832075838)) (node (node (lf 14027202705) (lf 138547525812344) (lf 14027202705) (lf 14027202705)) (node (lf 1107989974287270038) (lf 1022398488668962828) (lf 1107989974287270038) (lf 1107989974287270038)) (node (lf 16980353229) (lf 990893083829436472) (lf 16980353229) (lf 16980353229)) (lf 3457325)) (node (node (lf 14698143899) (lf 1144001175227400222) (lf 14698143899) (lf 14698143899)) (node (lf 11953832472922519257092) (lf 1022424878559035428) (lf 11953832472922519257092) (lf 11953832472922519257092)) (node (lf 893003) (lf 855787295641944120) (lf 893003) (lf 893003)) (lf 3457387)) (node (node (lf 1335331) (lf 9371783754641110941742) (lf 1335331) (lf 1335331)) (node (lf 100344827939109294114947140) (lf 792721504743063564) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (lf 2023603) (lf 117656670355500)))) (node (node (node (node (lf 286739) (lf 837765197262700590) (lf 286739) (lf 286739)) (node (lf 125355601207428) (lf 963872580610506804) (lf 125355601207428) (lf 125355601207428)) (node (lf 14966939791) (lf 1153003977508569102) (lf 14966939791) (lf 14966939791)) (lf 8121147479)) (node (node (lf 13624254603) (lf 112159112495180) (lf 13624254603) (lf 13624254603)) (node (lf 855780697969082534) (lf 8486484170782192386124) (lf 855780697969082534) (lf 855780697969082534)) (node (lf 135804653068439) (lf 1153040261929697302) (lf 135804653068439) (lf 135804653068439)) (lf 3227913)) (node (node (lf 10182836929063844724740) (lf 7895990176750040891422) (lf 10182836929063844724740) (lf 10182836929063844724740)) (node (lf 103916399583387) (lf 124805308334094) (lf 103916399583387) (lf 103916399583387)) (node (lf 1859683) (lf 140750777221190) (lf 1859683) (lf 1859683)) (lf 3375425)) (node (node (lf 14832378005) (lf 981886979388424236) (lf 14832378005) (lf 14832378005)) (node (lf 15503909063) (lf 1044959919931719728) (lf 15503909063) (lf 15503909063)) (node (lf 7315693645) (lf 122060556173404) (lf 7315693645) (lf 7315693645)) (lf 3416479))) (node (node (node (lf 1597603) (lf 1144009971319816199) (lf 1597603) (lf 1597603)) (node (lf 7046766631) (lf 117655797940276) (lf 7046766631) (lf 7046766631)) (node (lf 6107619411) (lf 7305658328797149446158) (lf 6107619411) (lf 6107619411)) (lf 13872496542763149099064)) (node (node (lf 81604190059559036492267526) (lf 1135024762902249558) (lf 81604190059559036492267526) (lf 81604190059559036492267526)) (node (lf 3959840803) (lf 9371927891819419615318) (lf 3959840803) (lf 3959840803)) (node (lf 1794139) (lf 140750106083354) (lf 1794139) (lf 1794139)) (lf 3178773)) (node (node (lf 14429708439) (lf 8043618172535514284062) (lf 14429708439) (lf 14429708439)) (node (lf 8523341855) (lf 124805308399638) (lf 8523341855) (lf 8523341855)) (node (lf 130307497435301) (lf 8117396144929766834212) (lf 130307497435301) (lf 130307497435301)) (lf 3211601)) (node (node (lf 34636696870927) (lf 1144031961552699436) (lf 34636696870927) (lf 34636696870927)) (node (lf 15638012103) (lf 1022425980218163268) (lf 15638012103) (lf 15638012103)) (node (lf 17248919729) (lf 140752388145222) (lf 17248919729) (lf 17248919729)) (lf 86870344499230))) (node (node (node (lf 1237127) (lf 8053489669) (lf 1237127) (lf 1237127)) (node (lf 15637881001) (lf 8043699252721969889338) (lf 15637881001) (lf 15637881001)) (node (lf 14161584277) (lf 103364831641620) (lf 14161584277) (lf 14161584277)) (lf 141304224719037)) (node (node (lf 3288473613) (lf 1135032459349426276) (lf 3288473613) (lf 3288473613)) (node (lf 12819308695) (lf 1144034160576233562) (lf 12819308695) (lf 12819308695)) (node (lf 9224371956382669815962) (lf 855780696961564720) (lf 9224371956382669815962) (lf 9224371956382669815962)) (lf 3490079)) (node (node (lf 12416458905) (lf 8412697169198452523038) (lf 12416458905) (lf 12416458905)) (node (lf 175926021652528) (lf 124807724400708) (lf 175926021652528) (lf 175926021652528)) (node (lf 66527500755045) (lf 855787295105073200) (lf 66527500755045) (lf 66527500755045)) (lf 3408225)) (node (node (lf 122606218076311) (lf 918829986595897390) (lf 122606218076311) (lf 122606218076311)) (node (lf 1794251) (lf 1044959922616074328) (lf 1794251) (lf 1794251)) (lf 974931) (lf 1134993976442454046))) (node (node (node (lf 1384581) (lf 1026922978548154426) (lf 1384581) (lf 1384581)) (node (lf 34637904994343) (lf 9371927876426256826426) (lf 34637904994343) (lf 34637904994343)) (node (lf 1098999269854576788) (lf 828750302433181718) (lf 1098999269854576788) (lf 1098999269854576788)) (lf 1153061709118619838)) (node (node (lf 1812127763) (lf 1144052852743716988) (lf 1812127763) (lf 1812127763)) (node (lf 1515577) (lf 1022407284762116108) (lf 1515577) (lf 1515577)) (node (lf 14967070935) (lf 104466222415934) (lf 14967070935) (lf 14967070935)) (lf 3244337)) (node (node (lf 14698111115) (lf 918829986595848236) (lf 14698111115) (lf 14698111115)) (node (lf 13758931139) (lf 140752723410980) (lf 13758931139) (lf 13758931139)) (node (lf 909355) (lf 999903583229427768) (lf 909355) (lf 909355)) (lf 3391859)) (node (node (lf 12013838499) (lf 9298077843139431333934) (lf 12013838499) (lf 12013838499)) (node (lf 121510062301381) (lf 936836692819181580) (lf 121510062301381) (lf 121510062301381)) (lf 1859763) (lf 125353251864620)))) (node (node (node (node (lf 1138821) (lf 981880382318559237) (lf 1138821) (lf 1138821)) (node (lf 10847144904496058220550) (lf 102262634922036) (lf 10847144904496058220550) (lf 10847144904496058220550)) (node (lf 122059750981774) (lf 792721504877281294) (lf 122059750981774) (lf 122059750981774)) (lf 17114783975)) (node (node (lf 11476885643) (lf 1144026463994478597) (lf 11476885643) (lf 11476885643)) (node (lf 855780147877691534) (lf 9298185946023162839116) (lf 855780147877691534) (lf 855780147877691534)) (node (lf 9076798002144061571222) (lf 747685509408800794) (lf 9076798002144061571222) (lf 9076798002144061571222)) (lf 3178765)) (node (node (lf 1220755) (lf 9371729702649489375262) (lf 1220755) (lf 1220755)) (node (lf 9224227824150620029082) (lf 1022438071222370318) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 1892579) (lf 122060287508568) (lf 1892579) (lf 1892579)) (lf 3522881)) (node (node (lf 12684796045) (lf 1135009369000722476) (lf 12684796045) (lf 12684796045)) (node (lf 5436416071) (lf 1044959920468590648) (lf 5436416071) (lf 5436416071)) (node (lf 7315497005) (lf 1153040264614051902) (lf 7315497005) (lf 7315497005)) (lf 3539325))) (node (node (node (lf 172037) (lf 102263641554996) (lf 172037) (lf 172037)) (node (lf 3825606697) (lf 1035947767908483124) (lf 3825606697) (lf 3825606697)) (node (lf 1728707) (lf 855787292823371790) (lf 1728707) (lf 1728707)) (lf 1007675)) (node (node (lf 9961448981879698046982) (lf 1035947769988956250) (lf 9961448981879698046982) (lf 9961448981879698046982)) (node (lf 1466515) (lf 9298194958719975735382) (lf 1466515) (lf 1466515)) (node (lf 12765696388745191309338) (lf 828752502127525924) (lf 12765696388745191309338) (lf 12765696388745191309338)) (lf 3293461)) (node (node (lf 3825410071) (lf 9297996769550045495326) (lf 3825410071) (lf 3825410071)) (node (lf 12819325103) (lf 124809469149206) (lf 12819325103) (lf 12819325103)) (node (lf 9003056068993060733092) (lf 999903581887250468) (lf 9003056068993060733092) (lf 9003056068993060733092)) (lf 3424599)) (node (node (lf 88521357615255) (lf 1135026961187029036) (lf 88521357615255) (lf 88521357615255)) (node (lf 14564335817) (lf 124809469526084) (lf 14564335817) (lf 14564335817)) (node (lf 15638077617) (lf 140752388227152) (lf 15638077617) (lf 15638077617)) (lf 918821194462494750))) (node (node (node (lf 598033) (lf 138547391594548) (lf 598033) (lf 598033)) (node (lf 3959808043) (lf 9298077849736501100602) (lf 3959808043) (lf 3959808043)) (node (lf 16443449541) (lf 122056529313812) (lf 16443449541) (lf 16443449541)) (lf 9445872513900345131228)) (node (node (lf 10805715087) (lf 1144039658738401380) (lf 10805715087) (lf 10805715087)) (node (lf 12819259559) (lf 1135032458745413732) (lf 12819259559) (lf 12819259559)) (node (lf 68725718605901) (lf 990888685782925360) (lf 68725718605901) (lf 68725718605901)) (lf 3162407)) (node (node (lf 50031738740763) (lf 8486529181489698734110) (lf 50031738740763) (lf 50031738740763)) (node (lf 4765294659) (lf 124809335013468) (lf 4765294659) (lf 4765294659)) (node (lf 15638257893) (lf 1153025970023153712) (lf 15638257893) (lf 15638257893)) (lf 3375461)) (node (node (lf 8191075032088930599054) (lf 1144009971319865390) (lf 8191075032088930599054) (lf 8191075032088930599054)) (node (lf 1679437) (lf 140754334482524) (lf 1679437) (lf 1679437)) (lf 111830139851395718072385586) (lf 95666437472300))) (node (node (node (lf 1646737) (lf 102263642062906) (lf 1646737) (lf 1646737)) (node (lf 91276186993368266130636814) (lf 9371972912422530613306) (lf 91276186993368266130636814) (lf 91276186993368266130636814)) (node (lf 12618104419557713788950) (lf 936836693490270230) (lf 12618104419557713788950) (lf 12618104419557713788950)) (lf 17249059068)) (node (node (lf 10134659219) (lf 837756396002181150) (lf 10134659219) (lf 10134659219)) (node (lf 8120639529) (lf 124807187365900) (lf 8120639529) (lf 8120639529)) (node (lf 14967070879) (lf 120958896832604) (lf 14967070879) (lf 14967070879)) (lf 3424565)) (node (node (lf 120409073901723) (lf 95665565057068) (lf 120409073901723) (lf 120409073901723)) (node (lf 15369609413) (lf 1022431475763118118) (lf 15369609413) (lf 15369609413)) (node (lf 109412288176133264657432618) (lf 140752388030520) (lf 109412288176133264657432618) (lf 109412288176133264657432618)) (lf 3252619)) (node (node (lf 1351717) (lf 9298122879135705120814) (lf 1351717) (lf 1351717)) (node (lf 8707854109071898132676) (lf 140748226920460) (lf 8707854109071898132676) (lf 8707854109071898132676)) (lf 8389599349) (lf 8926461996))))) (node (node (node (node (node (lf 548869) (lf 139646903238700) (lf 548869) (lf 548869)) (node (lf 88255274378863047984037892) (lf 9371927869829187059758) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 8707854109071898083468) (lf 1153029266142167052) (lf 8707854109071898083468) (lf 8707854109071898083468)) (lf 7852564533)) (node (node (lf 1138699) (lf 963882479503720524) (lf 1138699) (lf 1138699)) (node (lf 105015240155307) (lf 1144016568390189114) (lf 105015240155307) (lf 105015240155307)) (node (lf 135804653084887) (lf 140748227002390) (lf 135804653084887) (lf 135804653084887)) (lf 3416479)) (node (node (lf 12013723795) (lf 1035914782559272990) (lf 12013723795) (lf 12013723795)) (node (lf 11585104751532957909034) (lf 1022435872064864268) (lf 11585104751532957909034) (lf 11585104751532957909034)) (node (lf 17114587295) (lf 936853186835775550) (lf 17114587295) (lf 17114587295)) (lf 3359035)) (node (node (lf 14832378011) (lf 119852807651372) (lf 14832378011) (lf 14832378011)) (node (lf 12027736542807803314182) (lf 1022418282294476848) (lf 12027736542807803314182) (lf 12027736542807803314182)) (node (lf 1859787) (lf 990896384243367998) (lf 1859787) (lf 1859787)) (lf 3473785))) (node (node (node (lf 1335431) (lf 1035923580733145134) (lf 1335431) (lf 1335431)) (node (lf 15503515811) (lf 1026932871938015284) (lf 15503515811) (lf 15503515811)) (node (lf 5436448785) (lf 936836692953399310) (lf 5436448785) (lf 5436448785)) (lf 2023639)) (node (node (lf 9887797105876965343236) (lf 981902375571374166) (lf 9887797105876965343236) (lf 9887797105876965343236)) (node (lf 11215841098488869093392) (lf 1135019264605880396) (lf 11215841098488869093392) (lf 11215841098488869093392)) (node (lf 8120901719) (lf 972865490777735194) (lf 8120901719) (lf 8120901719)) (lf 3326221)) (node (node (lf 10256777027746147745798) (lf 1026907583170379806) (lf 10256777027746147745798) (lf 10256777027746147745798)) (node (lf 16912982202) (lf 124805308383252) (lf 16912982202) (lf 16912982202)) (node (lf 107598678076773038304280644) (lf 140752253616220) (lf 107598678076773038304280644) (lf 107598678076773038304280644)) (lf 3260741)) (node (node (lf 990895282853200020) (lf 112158239719468) (lf 990895282853200020) (lf 990895282853200020)) (node (lf 7047028805) (lf 124809066807384) (lf 7047028805) (lf 7047028805)) (node (lf 15906676941) (lf 1153040265016705092) (lf 15906676941) (lf 15906676941)) (lf 3473791))) (node (node (node (lf 1351813) (lf 119855693643828) (lf 1351813) (lf 1351813)) (node (lf 12416524455) (lf 1144039658134208564) (lf 12416524455) (lf 12416524455)) (node (lf 14698569923) (lf 1153030365788028942) (lf 14698569923) (lf 14698569923)) (lf 2072701)) (node (node (lf 11745222795) (lf 1144034161046044762) (lf 11745222795) (lf 11745222795)) (node (lf 11363716797751741530148) (lf 1026940569861783642) (lf 11363716797751741530148) (lf 11363716797751741530148)) (node (lf 121510733373595) (lf 122056797847588) (lf 121510733373595) (lf 121510733373595)) (lf 3277079)) (node (node (lf 10268893333) (lf 9371864810638310735902) (lf 10268893333) (lf 10268893333)) (node (lf 140200551866527) (lf 124805576917028) (lf 140200551866527) (lf 140200551866527)) (node (lf 128108608413863) (lf 140750106181670) (lf 128108608413863) (lf 128108608413863)) (lf 3391835)) (node (node (lf 105014166282391) (lf 1144039658134208556) (lf 105014166282391) (lf 105014166282391)) (node (lf 6107521091) (lf 140752723689542) (lf 6107521091) (lf 6107521091)) (node (lf 140753327751344) (lf 1153049062720471132) (lf 140753327751344) (lf 140753327751344)) (lf 1026907585385365534))) (node (node (node (lf 1106053) (lf 139647037456436) (lf 1106053) (lf 1106053)) (node (lf 12550758539) (lf 963872582892437562) (lf 12550758539) (lf 12550758539)) (node (lf 16443482261) (lf 140750106034196) (lf 16443482261) (lf 16443482261)) (lf 1720444884832141422)) (node (node (lf 14026940557) (lf 1144040758115811430) (lf 14026940557) (lf 14026940557)) (node (lf 16577257623) (lf 9372081023002843512934) (lf 16577257623) (lf 16577257623)) (node (lf 139103053766861) (lf 882806692772347960) (lf 139103053766861) (lf 139103053766861)) (lf 3375405)) (node (node (lf 10671579283) (lf 9298194927933650157598) (lf 10671579283) (lf 10671579283)) (node (lf 8338874188302428700867) (lf 1022413883442593828) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 1049465172316979368) (lf 8560280138883256778800) (lf 1049465172316979368) (lf 1049465172316979368)) (lf 3178857)) (node (node (lf 10805829785) (lf 8486340039101441851438) (lf 10805829785) (lf 10805829785)) (node (lf 51132727140365) (lf 1152999579327774732) (lf 51132727140365) (lf 51132727140365)) (lf 2056439) (lf 102263507337260)))) (node (node (node (node (lf 155659) (lf 95661001654279) (lf 155659) (lf 155659)) (node (lf 1026913085091496068) (lf 1144009971320422446) (lf 1026913085091496068) (lf 1026913085091496068)) (node (lf 14027382927) (lf 720657313769357326) (lf 14027382927) (lf 14027382927)) (lf 2023543)) (node (node (lf 9597722763) (lf 1026932874287022156) (lf 9597722763) (lf 9597722763)) (node (lf 105015240155279) (lf 963882478497087564) (lf 105015240155279) (lf 105015240155279)) (node (lf 122609976631447) (lf 140750106050582) (lf 122609976631447) (lf 122609976631447)) (lf 3383707)) (node (node (lf 7748434236364146507923) (lf 783713200071098398) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 94905178124557991190806554) (lf 140752723214348) (lf 94905178124557991190806554) (lf 94905178124557991190806554)) (node (lf 23623073880) (lf 1044939577892864062) (lf 23623073880) (lf 23623073880)) (lf 3506491)) (node (node (lf 14832607387) (lf 139646432870444) (lf 14832607387) (lf 14832607387)) (node (lf 14430036163) (lf 1022435874480783408) (lf 14430036163) (lf 14430036163)) (node (lf 1126029664382959786) (lf 140750777450566) (lf 1126029664382959786) (lf 1126029664382959786)) (lf 3219847))) (node (node (node (lf 1597579) (lf 1135002772535476270) (lf 1597579) (lf 1597579)) (node (lf 2751782949) (lf 1144026463994478644) (lf 2751782949) (lf 2751782949)) (node (lf 1712273) (lf 1044923084010487822) (lf 1712273) (lf 1712273)) (lf 13872496543863466164280)) (node (node (lf 13758472331) (lf 117656670634070) (lf 13758472331) (lf 13758472331)) (node (lf 1466419) (lf 8486484176279750525014) (lf 1466419) (lf 1466419)) (node (lf 12691900403601495359512) (lf 140748227035162) (lf 12691900403601495359512) (lf 12691900403601495359512)) (lf 3260687)) (node (node (lf 10671546515) (lf 1144001175226843166) (lf 10671546515) (lf 10671546515)) (node (lf 8523341883) (lf 1022431474555158548) (lf 8523341883) (lf 8523341883)) (node (lf 134705812644037) (lf 846773497975144484) (lf 134705812644037) (lf 134705812644037)) (lf 3260743)) (node (node (lf 1302559) (lf 1026938369496236076) (lf 1302559) (lf 1302559)) (node (lf 13490512069) (lf 17181728956) (lf 13490512069) (lf 13490512069)) (node (lf 8523735087) (lf 8560262136579375169606) (lf 8523735087) (lf 8523735087)) (lf 86870344433694))) (node (node (node (lf 319495) (lf 125351036878855) (lf 319495) (lf 319495)) (node (lf 15637749925) (lf 139646433427508) (lf 15637749925) (lf 15637749925)) (node (lf 14564352149) (lf 720658413683654676) (lf 14564352149) (lf 14564352149)) (lf 1711436586065756252)) (node (node (lf 1140973581) (lf 125353252028516) (lf 1140973581) (lf 1140973581)) (node (lf 12819308723) (lf 9298194960918998990938) (lf 12819308723) (lf 12819308723)) (node (lf 9224371956933029675162) (lf 855775199403425830) (lf 9224371956933029675162) (lf 9224371956933029675162)) (lf 3244315)) (node (node (lf 10805780629) (lf 963857189729648670) (lf 10805780629) (lf 10805780629)) (node (lf 140200551768223) (lf 15235252384) (lf 140200551768223) (lf 140200551768223)) (node (lf 9076843046387410583718) (lf 1153049059096592422) (lf 9076843046387410583718) (lf 9076843046387410583718)) (lf 3539291)) (node (node (lf 122608365609119) (lf 139646433427500) (lf 122608365609119) (lf 122608365609119)) (node (lf 14698520779) (lf 124809469624400) (lf 14698520779) (lf 14698520779)) (lf 958547) (lf 86870345056286))) (node (node (node (lf 1646727) (lf 963872583899070522) (lf 1646727) (lf 1646727)) (node (lf 11068532859376786292748) (lf 8486484160886587736122) (lf 11068532859376786292748) (lf 11068532859376786292748)) (node (lf 1098999269854691476) (lf 7010456384819777716246) (lf 1098999269854691476) (lf 1098999269854691476)) (lf 14093884496544902529086)) (node (node (lf 1204243) (lf 139646903238776) (lf 1204243) (lf 1204243)) (node (lf 1107986675349635222) (lf 1022399588180606988) (lf 1107986675349635222) (lf 1107986675349635222)) (node (lf 1810637) (lf 122058140024888) (lf 1810637) (lf 1810637)) (lf 3522861)) (node (node (lf 12550627475) (lf 9372080983420424912926) (lf 12550627475) (lf 12550627475)) (node (lf 97926681079912863791333380) (lf 1022431475628900388) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 892971) (lf 990895284463304760) (lf 892971) (lf 892971)) (lf 3285391)) (node (node (lf 2617548835) (lf 7896125293534955274286) (lf 2617548835) (lf 2617548835)) (node (lf 100344827939109294114947084) (lf 828750301762093068) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (lf 2056419) (lf 117656804573228)))) (node (node (node (node (lf 548883) (lf 918829990421299246) (lf 548883) (lf 548883)) (node (lf 1368103) (lf 981886979388424244) (lf 1368103) (lf 1368103)) (node (lf 14966907023) (lf 720660612304289806) (lf 14966907023) (lf 14966907023)) (lf 8523800679)) (node (node (lf 10403045515) (lf 112159246712908) (lf 10403045515) (lf 10403045515)) (node (lf 792729753094504590) (lf 981896877006602316) (lf 792729753094504590) (lf 792729753094504590)) (node (lf 135804116066455) (lf 1153042460952985622) (lf 135804116066455) (lf 135804116066455)) (lf 3260681)) (node (node (lf 1243022085866012676) (lf 8486285987109820284958) (lf 1243022085866012676) (lf 1243022085866012676)) (node (lf 105015911276715) (lf 1022408384407977998) (lf 105015911276715) (lf 105015911276715)) (node (lf 827491) (lf 122059750637648) (lf 827491) (lf 827491)) (lf 3408193)) (node (node (lf 12684894349) (lf 1026922976333217836) (lf 12684894349) (lf 12684894349)) (node (lf 8486466154191170060422) (lf 140754334122032) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 7315693613) (lf 140752253845596) (lf 7315693613) (lf 7315693613)) (lf 3441021))) (node (node (node (lf 7158066364012550996100) (lf 1144009971924451374) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 3288670245) (lf 1135024762163740724) (lf 3288670245) (lf 3288670245)) (node (lf 6107586579) (lf 1153012773601722382) (lf 6107586579) (lf 6107586579)) (lf 1024123)) (node (node (lf 9961376916589078724614) (lf 1144031962157006934) (lf 9961376916589078724614) (lf 9961376916589078724614)) (node (lf 3959840787) (lf 1026938370838528086) (lf 3959840787) (lf 3959840787)) (node (lf 51133398212635) (lf 1153025968546758682) (lf 51133398212635) (lf 51133398212635)) (lf 3195157)) (node (node (lf 7895918115861830975622) (lf 8412553054010376405022) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 69823216705583) (lf 1022424877619511318) (lf 69823216705583) (lf 69823216705583)) (node (lf 9003074085041039229124) (lf 999900283352317988) (lf 9003074085041039229124) (lf 9003074085041039229124)) (lf 3244369)) (node (node (lf 34636696838159) (lf 1026940568519524396) (lf 34636696838159) (lf 34636696838159)) (node (lf 14027399365) (lf 1022431477776384068) (lf 14027399365) (lf 14027399365)) (node (lf 15906513073) (lf 8560262142076933308496) (lf 15906513073) (lf 15906513073)) (lf 86870478716958))) (node (node (node (lf 1368199) (lf 8926462004) (lf 1368199) (lf 1368199)) (node (lf 1400875) (lf 8412634134196832010298) (lf 1400875) (lf 1400875)) (node (lf 14832836805) (lf 855771900063236116) (lf 14832836805) (lf 14832836805)) (lf 141304224653501)) (node (node (lf 5435957261) (lf 1144039658134208517) (lf 5435957261) (lf 5435957261)) (node (lf 16577454265) (lf 9372081016405773746266) (lf 16577454265) (lf 16577454265)) (node (lf 1810525) (lf 882802294725836848) (lf 1810525) (lf 1810525)) (lf 3195173)) (node (node (lf 14563942553) (lf 981871588239163422) (lf 14563942553) (lf 14563942553)) (node (lf 21475344440) (lf 124807858618438) (lf 21475344440) (lf 21475344440)) (node (lf 66527500755017) (lf 122058408591408) (lf 66527500755017) (lf 66527500755017)) (lf 3440993)) (node (node (lf 122608365592731) (lf 981880382318608430) (lf 122608365592731) (lf 122608365592731)) (node (lf 1663115) (lf 140754334449752) (lf 1663115) (lf 1663115)) (lf 974899) (lf 1134993976576671774))) (node (node (node (lf 1646725) (lf 1035930177802911802) (lf 1646725) (lf 1646725)) (node (lf 26941189316623) (lf 8486529196882861523002) (lf 26941189316623) (lf 26941189316623)) (node (lf 1761367) (lf 103364831658006) (lf 1761367) (lf 1761367)) (lf 1153061709118423230)) (node (node (lf 3422740499) (lf 1144052852877934716) (lf 3422740499) (lf 3422740499)) (node (lf 3825639449) (lf 1022408384273760268) (lf 3825639449) (lf 3825639449)) (node (lf 140202699612375) (lf 108864268927046) (lf 140202699612375) (lf 140202699612375)) (lf 3309873)) (node (node (lf 14698373275) (lf 963865983540641836) (lf 14698373275) (lf 14698373275)) (node (lf 15369543875) (lf 1022413883576811558) (lf 15369543875) (lf 15369543875)) (node (lf 811083) (lf 999906881764360248) (lf 811083) (lf 811083)) (lf 3424627)) (node (node (lf 11476983971) (lf 9371864819434403758126) (lf 11476983971) (lf 11476983971)) (node (lf 114912724033677) (lf 972865489838211084) (lf 114912724033677) (lf 114912724033677)) (lf 1728691) (lf 125353386082348)))) (node (node (node (node (lf 1204357) (lf 981880385204600878) (lf 1204357) (lf 1204357)) (node (lf 10847144907794660253702) (lf 1135009369000722484) (lf 10847144907794660253702) (lf 10847144907794660253702)) (node (lf 122059750949006) (lf 828750301896310798) (lf 122059750949006) (lf 122059750949006)) (lf 17114783959)) (node (node (lf 13624369291) (lf 1144026464464650316) (lf 13624369291) (lf 13624369291)) (node (lf 1450033) (lf 9371972922318135263308) (lf 1450033) (lf 1450033)) (node (lf 9076770979996205891734) (lf 792721505682587674) (lf 9076770979996205891734) (lf 9076770979996205891734)) (lf 3195149)) (node (node (lf 1237015) (lf 837756396002246686) (lf 1237015) (lf 1237015)) (node (lf 9224227824150619963546) (lf 124809469083662) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 1859779) (lf 1044953871544025176) (lf 1859779) (lf 1859779)) (lf 3547567)) (node (node (lf 14832607381) (lf 1144016568389681196) (lf 14832607381) (lf 14832607381)) (node (lf 5973286983) (lf 140752723574840) (lf 5973286983) (lf 5973286983)) (node (lf 1941733) (lf 999920076306743358) (lf 1941733) (lf 1941733)) (lf 3359103))) (node (node (node (lf 303109) (lf 112159112134708) (lf 303109) (lf 303109)) (node (lf 7046832169) (lf 119854821228596) (lf 7046832169) (lf 7046832169)) (node (lf 1728659) (lf 140750105985038) (lf 1728659) (lf 1728659)) (lf 2072827)) (node (node (lf 10671497359) (lf 1035947770123173978) (lf 10671497359) (lf 10671497359)) (node (lf 12550824099) (lf 9371981935014948159574) (lf 12550824099) (lf 12550824099)) (node (lf 104576584816600607743361050) (lf 103365100175396) (lf 104576584816600607743361050) (lf 104576584816600607743361050)) (lf 3326229)) (node (node (lf 5972893719) (lf 9371783745845017919518) (lf 5972893719) (lf 5972893719)) (node (lf 12819325087) (lf 140754333909014) (lf 12819325087) (lf 12819325087)) (node (lf 9003074083391570215076) (lf 1153040262869221412) (lf 9003074083391570215076) (lf 9003074083391570215076)) (lf 3473751)) (node (node (lf 88521357615247) (lf 1144034160575987756) (lf 88521357615247) (lf 88521357615247)) (node (lf 15638077641) (lf 1044959921273897028) (lf 15638077641) (lf 15638077641)) (node (lf 17248690353) (lf 1153042465382170712) (lf 17248690353) (lf 17248690353)) (lf 963857190602063902))) (node (node (node (lf 335897) (lf 138547525812276) (lf 335897) (lf 335897)) (node (lf 11745452195) (lf 9371864826031473524794) (lf 11745452195) (lf 11745452195)) (node (lf 14564237461) (lf 1044923084413141012) (lf 14564237461) (lf 14564237461)) (lf 9445872513900345131196)) (node (node (lf 11879456911) (lf 126452763656294) (lf 11879456911) (lf 11879456911)) (node (lf 12819259543) (lf 1144039658134372452) (lf 12819259543) (lf 12819259543)) (node (lf 8389369933) (lf 1044931881311469616) (lf 8389369933) (lf 8389369933)) (lf 3211559)) (node (node (lf 50031738707987) (lf 1026907584512950302) (lf 50031738707987) (lf 50031738707987)) (node (lf 13356277955) (lf 15235530912) (lf 13356277955) (lf 13356277955)) (node (lf 15638257865) (lf 1153029268558086192) (lf 15638257865) (lf 15638257865)) (lf 3391845)) (node (node (lf 8191210140627843104918) (lf 7527109347266800336942) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 42336231399437) (lf 127558584352872) (lf 42336231399437) (lf 42336231399437)) (lf 2023669) (lf 3490021381))) (node (node (node (lf 1384601) (lf 1135009369739460666) (lf 1384601) (lf 1384601)) (node (lf 91277957943850287122169894) (lf 1035930176930496570) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (node (lf 103367511405016791359471638) (lf 972865490509299734) (lf 103367511405016791359471638) (lf 103367511405016791359471638)) (lf 3162371)) (node (node (lf 10403094675) (lf 918821190502809630) (lf 10403094675) (lf 10403094675)) (node (lf 8120639513) (lf 1022421578413490188) (lf 8120639513) (lf 8120639513)) (node (lf 140202699612319) (lf 14899708064) (lf 140202699612319) (lf 140202699612319)) (lf 3473717)) (node (node (lf 8043618172539877081226) (lf 1144009971319816236) (lf 8043618172539877081226) (lf 8043618172539877081226)) (node (lf 8412634141899923931268) (lf 1022435873809694758) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 1941731) (lf 882809993186279486) (lf 1941731) (lf 1941731)) (lf 3375481)) (node (node (lf 29140078370853) (lf 9371909855430677545006) (lf 29140078370853) (lf 29140078370853)) (node (lf 8117504253868195217548) (lf 1153018271025725452) (lf 8117504253868195217548) (lf 8117504253868195217548)) (lf 8121131109) (lf 9060679724))))) (node (node (node (node (node (lf 90119) (lf 139646432804871) (lf 90119) (lf 90119)) (node (lf 88255274414891845003001860) (lf 9371972905825460846638) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 14966989003) (lf 1153035863212032012) (lf 14966989003) (lf 14966989003)) (lf 16980549861)) (node (node (lf 1006739467) (lf 981896877879017548) (lf 1006739467) (lf 1006739467)) (node (lf 97318524510351) (lf 9372080998813587701818) (lf 97318524510351) (lf 97318524510351)) (node (lf 122610110881943) (lf 1153012774138593302) (lf 122610110881943) (lf 122610110881943)) (lf 3482023)) (node (node (lf 14161207443) (lf 86869472018462) (lf 14161207443) (lf 14161207443)) (node (lf 11585104751532957909018) (lf 1022438071088152588) (lf 11585104751532957909018) (lf 11585104751532957909018)) (node (lf 1144036915530088606) (lf 972881983854805054) (lf 1144036915530088606) (lf 1144036915530088606)) (lf 3391803)) (node (node (lf 12684845205) (lf 125351036878892) (lf 12684845205) (lf 12684845205)) (node (lf 98531217821732469624815622) (lf 124807187660848) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 1859755) (lf 1044939579771912254) (lf 1859755) (lf 1859755)) (lf 3506553))) (node (node (node (lf 1597575) (lf 1035923580867362862) (lf 1597575) (lf 1597575)) (node (lf 15503581351) (lf 1035940071326974004) (lf 15503581351) (lf 15503581351)) (node (lf 1513254010118275088) (lf 972865489972428814) (lf 1513254010118275088) (lf 1513254010118275088)) (lf 66528440295481)) (node (node (lf 81000834017446539126980612) (lf 1026938371710943318) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 11879702697) (lf 1144026463994839116) (lf 11879702697) (lf 11879702697)) (node (lf 5973401625) (lf 990879889287249946) (lf 5973401625) (lf 5973401625)) (lf 3162383)) (node (node (lf 10256777031044682629126) (lf 1035914782559338526) (lf 10256777031044682629126) (lf 10256777031044682629126)) (node (lf 1564735) (lf 124807187431444) (lf 1564735) (lf 1564735)) (node (lf 107598678076773038304280612) (lf 17181687968) (lf 107598678076773038304280612) (lf 107598678076773038304280612)) (lf 3342661)) (node (node (lf 990895282853200012) (lf 1135019264605519916) (lf 990895282853200012) (lf 990895282853200012)) (node (lf 5973352521) (lf 124809335242844) (lf 5973352521) (lf 5973352521)) (node (lf 16980484301) (lf 1153042464039993412) (lf 16980484301) (lf 16980484301)) (lf 3506559))) (node (node (node (lf 1613957) (lf 119855827861556) (lf 1613957) (lf 1613957)) (node (lf 15637749927) (lf 126451891093556) (lf 15637749927) (lf 15637749927)) (node (lf 14698569875) (lf 1153040261392826382) (lf 14698569875) (lf 14698569875)) (lf 68727329366109)) (node (node (lf 11745353871) (lf 1144034161180262490) (lf 11745353871) (lf 11745353871)) (node (lf 11363716797751741530132) (lf 9298185953719744233562) (lf 11363716797751741530132) (lf 11363716797751741530132)) (node (lf 122610245066907) (lf 1044925284241702948) (lf 122610245066907) (lf 122610245066907)) (lf 3293463)) (node (node (lf 10805780631) (lf 8043744273325080887326) (lf 10805780631) (lf 10805780631)) (node (lf 12819226783) (lf 124805711134758) (lf 12819226783) (lf 12819226783)) (node (lf 135805189808295) (lf 999903582021468198) (lf 135805189808295) (lf 135805189808295)) (lf 3440987)) (node (node (lf 122606352326807) (lf 1135033558256893996) (lf 122606352326807) (lf 122606352326807)) (node (lf 6107521035) (lf 140754334302278) (lf 6107521035) (lf 6107521035)) (lf 140753059315888) (lf 1035914784640122910))) (node (node (node (lf 1187975) (lf 918836587625283642) (lf 1187975) (lf 1187975)) (node (lf 837765199679471754) (lf 9298122885732774887482) (lf 837765199679471754) (lf 837765199679471754)) (node (lf 16443285653) (lf 999903580813508628) (lf 16443285653) (lf 16443285653)) (lf 14093884496544902529086)) (node (node (lf 11879587985) (lf 1144040758250029158) (lf 11879587985) (lf 11879587985)) (node (lf 855785096216887446) (lf 1144052852273938552) (lf 855785096216887446) (lf 855785096216887446)) (node (lf 14832853197) (lf 936849888300892216) (lf 14832853197) (lf 14832853197)) (lf 3391789)) (node (node (lf 10671579275) (lf 9371981904228622581790) (lf 10671579275) (lf 10671579275)) (node (lf 1613893) (lf 1022418281489170468) (lf 1613893) (lf 1613893)) (node (lf 909421) (lf 1153042462697816112) (lf 909421) (lf 909421)) (lf 3359083)) (node (node (lf 10805829777) (lf 837765196256067630) (lf 10805829777) (lf 10805829777)) (node (lf 51132458639373) (lf 720657313635139596) (lf 51132458639373) (lf 51132458639373)) (lf 2023651) (lf 112159112134700)))) (node (node (node (node (lf 286731) (lf 95666571739182) (lf 286731) (lf 286731)) (node (lf 1026913085091496068) (lf 9372080992216517935150) (lf 1026913085091496068) (lf 1026913085091496068)) (node (lf 14966988943) (lf 1153002877996924942) (lf 14966988943) (lf 14966988943)) (lf 8523817079)) (node (node (lf 10403029131) (lf 1035940073407561804) (lf 10403029131) (lf 10403029131)) (node (lf 96218744414351) (lf 9298122895628379537484) (lf 96218744414351) (lf 96218744414351)) (node (lf 118211661586583) (lf 1153025968278323222) (lf 118211661586583) (lf 118211661586583)) (lf 3178761)) (node (node (lf 1220629) (lf 6862972508620426952734) (lf 1220629) (lf 1220629)) (node (lf 105016045559979) (lf 1022398488803180558) (lf 105016045559979) (lf 105016045559979)) (node (lf 23623073872) (lf 140750240350270) (lf 23623073872) (lf 23623073872)) (lf 3522875)) (node (node (lf 10805747853) (lf 918836583665713196) (lf 10805747853) (lf 10805747853)) (node (lf 15503777987) (lf 1022438073504071728) (lf 15503777987) (lf 15503777987)) (node (lf 1941613) (lf 140751448539216) (lf 1941613) (lf 1941613)) (lf 3375485))) (node (node (node (lf 1335443) (lf 1135002772669693998) (lf 1335443) (lf 1335443)) (node (lf 3288670247) (lf 981902372551442484) (lf 3288670247) (lf 3288670247)) (node (lf 14027432081) (lf 140748226936846) (lf 14027432081) (lf 14027432081)) (lf 13872496543863466033208)) (node (node (lf 918813498284261508) (lf 117655797940231) (lf 918813498284261508) (lf 918813498284261508)) (node (lf 3959857203) (lf 981902374564741206) (lf 3959857203) (lf 3959857203)) (node (lf 14564384921) (lf 1153018271965249562) (lf 14564384921) (lf 14564384921)) (lf 3293455)) (node (node (lf 118208171532435) (lf 7527109338470707314718) (lf 118208171532435) (lf 118208171532435)) (node (lf 4228243487) (lf 124809469132820) (lf 4228243487) (lf 4228243487)) (node (lf 134705812644005) (lf 7010555471708161441828) (lf 134705812644005) (lf 134705812644005)) (lf 3342663)) (node (node (lf 17044242358287) (lf 117655797940268) (lf 17044242358287) (lf 17044242358287)) (node (lf 14027399367) (lf 17181925564) (lf 14027399367) (lf 14027399367)) (node (lf 17248919785) (lf 1153040265150922822) (lf 17248919785) (lf 17248919785)) (lf 86870478651422))) (node (node (node (lf 581639) (lf 126452763508788) (lf 581639) (lf 581639)) (node (lf 12416589993) (lf 1144052852273938484) (lf 12416589993) (lf 12416589993)) (node (lf 14832787653) (lf 720660612706942996) (lf 14832787653) (lf 14832787653)) (lf 1711436586065690716)) (node (node (lf 3288473615) (lf 125352379449351) (lf 3288473615) (lf 3288473615)) (node (lf 12416606359) (lf 9371981937213971415130) (lf 12416606359) (lf 12416606359)) (node (lf 9224371956933029609626) (lf 828759099197292592) (lf 9224371956933029609626) (lf 9224371956933029609626)) (lf 3277083)) (node (node (lf 12416393365) (lf 9298122870339612098590) (lf 12416393365) (lf 12416393365)) (node (lf 1144019321196232862) (lf 16845865120) (lf 1144019321196232862) (lf 1144019321196232862)) (node (lf 1108012517094375590) (lf 7010591507102250238000) (lf 1108012517094375590) (lf 1108012517094375590)) (lf 3318163)) (node (node (lf 87421577519247) (lf 1144052852273938476) (lf 87421577519247) (lf 87421577519247)) (node (lf 13758980235) (lf 1044959922079203408) (lf 13758980235) (lf 13758980235)) (lf 958515) (lf 86869471903751))) (node (node (node (lf 1187973) (lf 981886982274367546) (lf 1187973) (lf 1187973)) (node (lf 11068532857727317475340) (lf 981886981401952314) (lf 11068532857727317475340) (lf 11068532857727317475340)) (node (lf 1098997070428668052) (lf 1153006177068728342) (lf 1098997070428668052) (lf 1098997070428668052)) (lf 141304358756543)) (node (node (lf 1543675923) (lf 139646433427463) (lf 1543675923) (lf 1543675923)) (node (lf 1107989974287171734) (lf 1022401787203895308) (lf 1107989974287171734) (lf 1107989974287171734)) (node (lf 2072797) (lf 1044936279357980728) (lf 2072797) (lf 2072797)) (lf 3408175)) (node (node (lf 14698111123) (lf 95661001654316) (lf 14698111123) (lf 14698111123)) (node (lf 11953940559313576148996) (lf 1022438072698765348) (lf 11953940559313576148996) (lf 11953940559313576148996)) (node (lf 909411) (lf 1044938479991849016) (lf 909411) (lf 909411)) (lf 3482023)) (node (node (lf 11208532131) (lf 8043699246124900122670) (lf 11208532131) (lf 11208532131)) (node (lf 100344827939107644646129676) (lf 103364831576076) (lf 100344827939107644646129676) (lf 100344827939107644646129676)) (lf 2056403) (lf 119855693643820)))) (node (node (node (node (lf 548899) (lf 963865986695086126) (lf 548899) (lf 548899)) (node (lf 10846892702916925472774) (lf 1026922976333217844) (lf 10846892702916925472774) (lf 10846892702916925472774)) (node (lf 122059750981830) (lf 1153006176531857422) (lf 122059750981830) (lf 122059750981830)) (lf 8523800663)) (node (node (lf 11476787339) (lf 1135019265209892940) (lf 11476787339) (lf 11476787339)) (node (lf 855780697969082510) (lf 9371927886321861476428) (lf 855780697969082510) (lf 855780697969082510)) (node (lf 9076798002144061571270) (lf 140752387751958) (lf 9076798002144061571270) (lf 9076798002144061571270)) (lf 3293449)) (node (node (lf 1243022086067363844) (lf 783713204634501150) (lf 1243022086067363844) (lf 1243022086067363844)) (node (lf 105015911211163) (lf 1022424877082640398) (lf 105015911211163) (lf 105015911211163)) (node (lf 843875) (lf 1044949473497514064) (lf 843875) (lf 843875)) (lf 3440961)) (node (node (lf 14832377997) (lf 1035930175722176556) (lf 14832377997) (lf 14832377997)) (node (lf 1646665) (lf 124807187726392) (lf 1646665) (lf 1646665)) (node (lf 8389501005) (lf 17181687996) (lf 8389501005) (lf 8389501005)) (lf 3473789))) (node (node (node (lf 1089541) (lf 102263507337268) (lf 1089541) (lf 1089541)) (node (lf 3825541157) (lf 1144031961552699444) (lf 3825541157) (lf 3825541157)) (node (lf 1761491) (lf 1153018271159943182) (lf 1761491) (lf 1761491)) (lf 1040507)) (node (node (lf 9961448974183116652550) (lf 1026940570734198874) (lf 9961448974183116652550) (lf 9961448974183116652550)) (node (lf 1532083) (lf 9371972927815693402198) (lf 1532083) (lf 1532083)) (node (lf 12765696388745191374922) (lf 1153042461221421082) (lf 12765696388745191374922) (lf 12765696388745191374922)) (lf 3227925)) (node (node (lf 1253401) (lf 8486340030305348829214) (lf 1253401) (lf 1253401)) (node (lf 69823216705567) (lf 1022425977131155478) (lf 69823216705567) (lf 69823216705567)) (node (lf 9003074085041039229092) (lf 855787294299766820) (lf 9003074085041039229092) (lf 9003074085041039229092)) (lf 3359063)) (node (node (lf 1288063580369010702) (lf 1035947767908483116) (lf 1288063580369010702) (lf 1288063580369010702)) (node (lf 14564270277) (lf 1022435875822960708) (lf 14564270277) (lf 14564270277)) (node (lf 17248886993) (lf 1153040265822011472) (lf 17248886993) (lf 17248886993)) (lf 837756401169678366))) (node (node (node (lf 1630343) (lf 8053489671) (lf 1630343) (lf 1630343)) (node (lf 3154485291) (lf 8486421110491804434490) (lf 3154485291) (lf 3154485291)) (node (lf 16443482329) (lf 972865490375082004) (lf 16443482329) (lf 16443482329)) (lf 141304224522429)) (node (node (lf 5436219409) (lf 1144039658604183652) (lf 5436219409) (lf 5436219409)) (node (lf 12416508055) (lf 1035953266674679908) (lf 12416508055) (lf 12416508055)) (node (lf 6241869901) (lf 936845490254381104) (lf 6241869901) (lf 6241869901)) (lf 3227941)) (node (node (lf 14564139161) (lf 9298140884738121613342) (lf 14564139161) (lf 14564139161)) (node (lf 21475344432) (lf 124808529707088) (lf 21475344432) (lf 21475344432)) (node (lf 66527500754985) (lf 140750106263600) (lf 66527500754985) (lf 66527500754985)) (lf 3490145)) (node (node (lf 122606218043535) (lf 95665565106222) (lf 122606218043535) (lf 122606218043535)) (node (lf 14698504387) (lf 1044959922884509788) (lf 14698504387) (lf 14698504387)) (lf 811059) (lf 1144001175697211422))) (node (node (node (lf 1253521) (lf 1035930177937129530) (lf 1253521) (lf 1253521)) (node (lf 34637904994319) (lf 1026922977675739194) (lf 34637904994319) (lf 34637904994319)) (node (lf 48934106488855) (lf 855771900197453846) (lf 48934106488855) (lf 48934106488855)) (lf 1148555360443547838)) (node (node (lf 3422773267) (lf 783713199668428830) (lf 3422773267) (lf 3422773267)) (node (lf 8120639541) (lf 1022413881831981068) (lf 8120639541) (lf 8120639541)) (node (lf 122610245099679) (lf 114361827065936) (lf 122610245099679) (lf 122610245099679)) (lf 3375413)) (node (node (lf 102815008776339) (lf 981880382318559276) (lf 102815008776339) (lf 102815008776339)) (node (lf 13758963909) (lf 1022418281623388198) (lf 13758963909) (lf 13758963909)) (node (lf 811051) (lf 999913478834225208) (lf 811051) (lf 811051)) (lf 3506547)) (node (node (lf 12013887651) (lf 8043744282121173909550) (lf 12013887651) (lf 12013887651)) (node (lf 121509793800333) (lf 990879888347725836) (lf 121509793800333) (lf 121509793800333)) (lf 9224480056518695862450) (lf 126452763508780)))) (node (node (node (node (lf 1335429) (lf 981880382318559239) (lf 1335429) (lf 1335429)) (node (lf 11745435815) (lf 1144016568389681204) (lf 11745435815) (lf 11745435815)) (node (lf 122059348295822) (lf 103364831592462) (lf 122059348295822) (lf 122059348295822)) (lf 2089207)) (node (node (lf 7453250302387237781643) (lf 1144026463994478599) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 3288719405) (lf 1035940072535146572) (lf 3288719405) (lf 3288719405)) (node (lf 9076798002144061472918) (lf 828750302701617178) (lf 9076798002144061472918) (lf 9076798002144061472918)) (lf 3244301)) (node (node (lf 47830836387863) (lf 918821190502875166) (lf 47830836387863) (lf 47830836387863)) (node (lf 9224218816401005428890) (lf 1044959917650018318) (lf 9224218816401005428890) (lf 9224218816401005428890)) (node (lf 1859747) (lf 140751985180760) (lf 1859747) (lf 1859747)) (lf 3178821)) (node (node (lf 14832607373) (lf 963882476215304236) (lf 14832607373) (lf 14832607373)) (node (lf 7047028807) (lf 124807724630084) (lf 7047028807) (lf 7047028807)) (node (lf 2072813) (lf 1153042463637340222) (lf 2072813) (lf 2072813)) (lf 3383707))) (node (node (node (lf 565253) (lf 112159246352436) (lf 565253) (lf 565253)) (node (lf 7046897705) (lf 1135026961187029044) (lf 7046897705) (lf 7046897705)) (node (lf 14698602707) (lf 999903580410855438) (lf 14698602707) (lf 14698602707)) (lf 2089211)) (node (node (lf 11745239183) (lf 119855693889626) (lf 11745239183) (lf 11745239183)) (node (lf 12550824083) (lf 1135024762164019286) (lf 12550824083) (lf 12550824083)) (node (lf 12765696388194831515674) (lf 855774099891798052) (lf 12765696388194831515674) (lf 12765696388194831515674)) (lf 3162391)) (node (node (lf 3825410069) (lf 7896125284738862252062) (lf 3825410069) (lf 3825410069)) (node (lf 17114325179) (lf 124805308432410) (lf 17114325179) (lf 17114325179)) (node (lf 1892455) (lf 1153042461892509732) (lf 1892455) (lf 1892455)) (lf 3490135)) (node (node (lf 105014166282395) (lf 1035953265466703916) (lf 105014166282395) (lf 105014166282395)) (node (lf 15638143177) (lf 140752723673156) (lf 15638143177) (lf 15638143177)) (node (lf 140753327947984) (lf 140752388292696) (lf 140753327947984) (lf 140753327947984)) (lf 963857190736281630))) (node (node (node (lf 598041) (lf 139646432870405) (lf 598041) (lf 598041)) (node (lf 12550791339) (lf 8043744288718243676218) (lf 12550791339) (lf 12550791339)) (node (lf 16443449493) (lf 140748226986004) (lf 16443449493) (lf 16443449493)) (lf 9445872513900345000124)) (node (node (lf 14026940559) (lf 126452897874022) (lf 14026940559) (lf 14026940559)) (node (lf 12013854871) (lf 9372081021903331885156) (lf 12013854871) (lf 12013854871)) (node (lf 14832853197) (lf 140749300826160) (lf 14832853197) (lf 14832853197)) (lf 3227943)) (node (node (lf 50031738707979) (lf 9298185920734395400222) (lf 50031738707979) (lf 50031738707979)) (node (lf 13624713411) (lf 127558583844968) (lf 13624713411) (lf 13624713411)) (node (lf 15638257833) (lf 1153030368069730352) (lf 15638257833) (lf 15638257833)) (lf 3424613)) (node (node (lf 8191210140627843104910) (lf 7896044228741662457902) (lf 8191210140627843104910) (lf 8191210140627843104910)) (node (lf 51132458688525) (lf 17181728990) (lf 51132458688525) (lf 51132458688525)) (lf 2007267) (lf 8925904940))) (node (node (node (lf 1646745) (lf 1144016568994218042) (lf 1646745) (lf 1646745)) (node (lf 91277957943850287122169870) (lf 9298194943326812946490) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 122610110882003) (lf 990879889018814486) (lf 122610110882003) (lf 122610110882003)) (lf 3195139)) (node (node (lf 12013707411) (lf 963857187447603230) (lf 12013707411) (lf 12013707411)) (node (lf 11511308765289616048152) (lf 1022424876948422668) (lf 11511308765289616048152) (lf 11511308765289616048152)) (node (lf 17114587351) (lf 127555966599272) (lf 17114587351) (lf 17114587351)) (lf 3506485)) (node (node (lf 10805797013) (lf 102258474123308) (lf 10805797013) (lf 10805797013)) (node (lf 1630279) (lf 124809469280294) (lf 1630279) (lf 1630279)) (node (lf 2056429) (lf 891817192441036862) (lf 2056429) (lf 2056429)) (lf 3408249)) (node (node (lf 55528894308389) (lf 8412697177994545545262) (lf 55528894308389) (lf 55528894308389)) (node (lf 8707800064226900869260) (lf 999900281741705228) (lf 8707800064226900869260) (lf 8707800064226900869260)) (lf 8121131061) (lf 138547391594540))))) (node (node (node (node (node (lf 155655) (lf 139647037456428) (lf 155655) (lf 155655)) (node (lf 125905424130211) (lf 9371981913024715604014) (lf 125905424130211) (lf 125905424130211)) (node (lf 14027415695) (lf 1153040261258608652) (lf 14027415695) (lf 14027415695)) (lf 2072821)) (node (node (lf 1812045835) (lf 981896878013235276) (lf 1812045835) (lf 1812045835)) (node (lf 105015240155303) (lf 8043744298613848326220) (lf 105015240155303) (lf 105015240155303)) (node (lf 135804250415303) (lf 1153018271696814102) (lf 135804250415303) (lf 135804250415303)) (lf 3514795)) (node (node (lf 12013756563) (lf 1134993975837818910) (lf 12013756563) (lf 12013756563)) (node (lf 11585104751532957843482) (lf 124809469067276) (lf 11585104751532957843482) (lf 11585104751532957843482)) (node (lf 6241853521) (lf 990896382364319806) (lf 6241853521) (lf 6241853521)) (lf 3440955)) (node (node (lf 12684845197) (lf 8053489708) (lf 12684845197) (lf 12684845197)) (node (lf 14430052551) (lf 1022424879364341808) (lf 14430052551) (lf 14430052551)) (node (lf 2056363) (lf 140750240579646) (lf 2056363) (lf 2056363)) (lf 3539321))) (node (node (node (lf 1204363) (lf 95666438078510) (lf 1204363) (lf 1204363)) (node (lf 8486285992611741450374) (lf 112158239719476) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 1712333) (lf 990879888481943566) (lf 1712333) (lf 1712333)) (lf 66527500640313)) (node (node (lf 9887797121270128132100) (lf 1026938371845161046) (lf 9887797121270128132100) (lf 9887797121270128132100)) (node (lf 11879702673) (lf 9372081008709192351820) (lf 11879702673) (lf 11879702673)) (node (lf 8120901705) (lf 122056529362970) (lf 8120901705) (lf 8120901705)) (lf 3211535)) (node (node (lf 10671562903) (lf 86869472083998) (lf 10671562903) (lf 10671562903)) (node (lf 4228341807) (lf 1022424877485293588) (lf 4228341807) (lf 4228341807)) (node (lf 107598678076771388835266596) (lf 8560036937906308562980) (lf 107598678076771388835266596) (lf 107598678076771388835266596)) (lf 3162439)) (node (node (lf 990895282450497676) (lf 1144026463994478636) (lf 990895282450497676) (lf 990895282450497676)) (node (lf 7047094345) (lf 15235530940) (lf 7047094345) (lf 7047094345)) (node (lf 8523735143) (lf 7969930297422576746566) (lf 8523735143) (lf 8523735143)) (lf 3539327))) (node (node (node (lf 122887) (lf 125351036878853) (lf 122887) (lf 122887)) (node (lf 11879653541) (lf 1144040757645852724) (lf 11879653541) (lf 11879653541)) (node (lf 14832836819) (lf 1153042460416114702) (lf 14832836819) (lf 14832836819)) (lf 14020088513050675347548)) (node (node (lf 6420178585566483398790) (lf 1035953267547095140) (lf 6420178585566483398790) (lf 6420178585566483398790)) (node (lf 11363716796102272647188) (lf 9371972930014716657754) (lf 11363716796102272647188) (lf 11363716796102272647188)) (node (lf 122610245001371) (lf 792724804620124198) (lf 122610245001371) (lf 122610245001371)) (lf 3326231)) (node (node (lf 12416393367) (lf 8412679154799943008286) (lf 12416393367) (lf 12416393367)) (node (lf 17114325167) (lf 124806382223408) (lf 17114325167) (lf 17114325167)) (node (lf 1108013067185963206) (lf 1153040263003439142) (lf 1108013067185963206) (lf 1108013067185963206)) (lf 3473755)) (node (node (lf 105014166282383) (lf 1144040757645852716) (lf 105014166282383) (lf 105014166282383)) (node (lf 1679563) (lf 1022435876628267088) (lf 1679563) (lf 1679563)) (lf 974965) (lf 1035914784774340638))) (node (node (node (lf 1253511) (lf 963872583764852794) (lf 1253511) (lf 1253511)) (node (lf 26941055082509) (lf 9371909862027747311674) (lf 26941055082509) (lf 26941055082509)) (node (lf 1098999269854691524) (lf 1153040261795479572) (lf 1098999269854691524) (lf 1098999269854691524)) (lf 1720444884832141374)) (node (node (lf 14027071633) (lf 138547391594616) (lf 14027071633) (lf 14027071633)) (node (lf 1107989974287270054) (lf 15235022971) (lf 1107989974287270054) (lf 1107989974287270054)) (node (lf 16980353243) (lf 972878685319921720) (lf 16980353243) (lf 16980353243)) (lf 3440941)) (node (node (lf 12550660251) (lf 1134993975838441502) (lf 12550660251) (lf 12550660251)) (node (lf 55530505183301) (lf 124807187562532) (lf 55530505183301) (lf 55530505183301)) (node (lf 893027) (lf 140752387964976) (lf 893027) (lf 893027)) (lf 3391851)) (node (node (lf 88521290481808) (lf 9297996778346138517550) (lf 88521290481808) (lf 88521290481808)) (node (lf 59929625468941) (lf 6051198665889813790732) (lf 59929625468941) (lf 59929625468941)) (lf 2023635) (lf 112159246352428)))) (node (node (node (node (lf 548875) (lf 837765197128482862) (lf 548875) (lf 548875)) (node (lf 125355399856260) (lf 918836583665713204) (lf 125355399856260) (lf 125355399856260)) (node (lf 14966939847) (lf 720658413281001486) (lf 14966939847) (lf 14966939847)) (lf 8121147495)) (node (node (lf 11476770955) (lf 1035940073541779532) (lf 11476770955) (lf 11476770955)) (node (lf 105015105904783) (lf 9371909871923351961676) (lf 105015105904783) (lf 105015105904783)) (node (lf 122609976533143) (lf 1153030366324899862) (lf 122609976533143) (lf 122609976533143)) (lf 3211529)) (node (node (lf 1243006692703223812) (lf 7527055295275178770462) (lf 1243006692703223812) (lf 1243006692703223812)) (node (lf 105016045559963) (lf 1022399588314824718) (lf 105016045559963) (lf 105016045559963)) (node (lf 23623041104) (lf 140750643003460) (lf 23623041104) (lf 23623041104)) (lf 3350935)) (node (node (lf 12684894357) (lf 963872580610506796) (lf 12684894357) (lf 12684894357)) (node (lf 127008023044291) (lf 124809469362224) (lf 127008023044291) (lf 127008023044291)) (node (lf 8389501029) (lf 140751985410136) (lf 8389501029) (lf 8389501029)) (lf 3391869))) (node (node (node (lf 1597587) (lf 1144009971790233646) (lf 1597587) (lf 1597587)) (node (lf 3825541159) (lf 1026938369496236084) (lf 3825541159) (lf 3825541159)) (node (lf 1728595) (lf 1153011674090078222) (lf 1728595) (lf 1728595)) (lf 13872496543862660726840)) (node (node (lf 1171471) (lf 117656804851798) (lf 1171471) (lf 1171471)) (node (lf 3557187619) (lf 9298140915524447191126) (lf 3557187619) (lf 3557187619)) (node (lf 119311374549144) (lf 855787293628678170) (lf 119311374549144) (lf 119311374549144)) (lf 3326223)) (node (node (lf 14429642899) (lf 7896044219945569435678) (lf 14429642899) (lf 14429642899)) (node (lf 8523341871) (lf 140752723279892) (lf 8523341871) (lf 8523341871)) (node (lf 128108474179749) (lf 1153018272636338212) (lf 128108474179749) (lf 128108474179749)) (lf 3457357)) (node (node (lf 34636696870935) (lf 1135024762163740716) (lf 34636696870935) (lf 34636696870935)) (node (lf 14564270279) (lf 1022424880303865918) (lf 14564270279) (lf 14564270279)) (node (lf 17248919761) (lf 1153042464174211142) (lf 17248919761) (lf 17248919761)) (lf 783713205641134110))) (node (node (node (lf 1171591) (lf 126452897726516) (lf 1171591) (lf 1171591)) (node (lf 15637815465) (lf 7896125300132025040954) (lf 15637815465) (lf 15637815465)) (node (lf 14832787605) (lf 828750302298963988) (lf 14832787605) (lf 14832787605)) (lf 14020088513050675347548)) (node (node (lf 5435957263) (lf 125353386246244) (lf 5435957263) (lf 5435957263)) (node (lf 12819308711) (lf 1135026961187274842) (lf 12819308711) (lf 12819308711)) (node (lf 9224362949183415074970) (lf 103365905481776) (lf 9224362949183415074970) (lf 9224362949183415074970)) (lf 3359007)) (node (node (lf 14563877013) (lf 9371909846634584522782) (lf 14563877013) (lf 14563877013)) (node (lf 4228325425) (lf 124807321747518) (lf 4228325425) (lf 4228325425)) (node (lf 1908841) (lf 1153022671488221232) (lf 1908841) (lf 1908841)) (lf 3375457)) (node (node (lf 105014032031895) (lf 837765192095268910) (lf 105014032031895) (lf 105014032031895)) (node (lf 1663171) (lf 124809469689944) (lf 1663171) (lf 1663171)) (lf 974947) (lf 86870479274014))) (node (node (node (lf 1253509) (lf 981886982408585274) (lf 1253509) (lf 1253509)) (node (lf 1433647) (lf 9298140900131284402234) (lf 1433647) (lf 1433647)) (node (lf 1098999269451923604) (lf 747685509140365334) (lf 1098999269451923604) (lf 1098999269451923604)) (lf 1153061709118619870)) (node (node (lf 1812111379) (lf 139647037456504) (lf 1812111379) (lf 1812111379)) (node (lf 1107989973884518550) (lf 124805308317708) (lf 1107989973884518550) (lf 1107989973884518550)) (node (lf 16980353229) (lf 140749837697080) (lf 16980353229) (lf 16980353229)) (lf 3457327)) (node (node (lf 12550627467) (lf 837765192095219756) (lf 12550627467) (lf 12550627467)) (node (lf 11953940561512800755716) (lf 1044959919126413348) (lf 11953940561512800755716) (lf 11953940561512800755716)) (node (lf 909387) (lf 140750106329144) (lf 909387) (lf 909387)) (lf 3359091)) (node (node (lf 11476967587) (lf 918829989548884014) (lf 11476967587) (lf 11476967587)) (node (lf 121509793849485) (lf 855771899526365196) (lf 121509793849485) (lf 121509793849485)) (lf 1859795) (lf 119855827861548)))) (node (node (node (node (lf 77978150488493595035746308) (lf 963865986829303854) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 88859811084653856798556166) (lf 1035930175722176564) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 114362766901390) (lf 747685508603494414) (lf 114362766901390) (lf 114362766901390)) (lf 7986798679)) (node (node (lf 13624270987) (lf 1135019265344110668) (lf 13624270987) (lf 13624270987)) (node (lf 855780697969049742) (lf 1026932873280389196) (lf 855780697969049742) (lf 855780697969049742)) (node (lf 8191327264458147414166) (lf 1153049058022850582) (lf 8191327264458147414166) (lf 8191327264458147414166)) (lf 3326217)) (node (node (lf 10268876947) (lf 9297942726354516951070) (lf 10268876947) (lf 10268876947)) (node (lf 9224227824150620029098) (lf 1022425976594284558) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 1876195) (lf 140751448309840) (lf 1876195) (lf 1876195)) (lf 3473729)) (node (node (lf 14832607393) (lf 102262634922028) (lf 14832607393) (lf 14832607393)) (node (lf 4899528773) (lf 1022424879901212728) (lf 4899528773) (lf 4899528773)) (node (lf 8389500973) (lf 140753059151976) (lf 8389500973) (lf 8389500973)) (lf 3506557))) (node (node (node (lf 106501) (lf 102258474123271) (lf 106501) (lf 106501)) (node (lf 7046766629) (lf 1026940568519524404) (lf 7046766629) (lf 7046766629)) (node (lf 1794259) (lf 1153022669206519822) (lf 1794259) (lf 1794259)) (lf 1007707)) (node (node (lf 9961448981879765196806) (lf 1026940570868416602) (lf 9961448981879765196806) (lf 9961448981879765196806)) (node (lf 1466531) (lf 1035945570093285462) (lf 1466531) (lf 1466531)) (node (lf 12765696388745191374874) (lf 792723705108496420) (lf 12765696388745191374874) (lf 12765696388745191374874)) (lf 3277077)) (node (node (lf 1677910037) (lf 837756400163045406) (lf 1677910037) (lf 1677910037)) (node (lf 69823216607263) (lf 1022431474689376278) (lf 69823216607263) (lf 69823216607263)) (node (lf 8707908163813707907236) (lf 140750106165284) (lf 8707908163813707907236) (lf 8707908163813707907236)) (lf 3408215)) (node (node (lf 1288063580368977934) (lf 119854821228588) (lf 1288063580368977934) (lf 1288063580368977934)) (node (lf 15638012101) (lf 1022438074846249028) (lf 15638012101) (lf 15638012101)) (node (lf 17248886961) (lf 1153042464845299792) (lf 17248886961) (lf 17248886961)) (lf 918821194328277022))) (node (node (node (lf 204817) (lf 9060679732) (lf 204817) (lf 204817)) (node (lf 3959791659) (lf 918836586618650682) (lf 3959791659) (lf 3959791659)) (node (lf 14832836757) (lf 990879888884596756) (lf 14832836757) (lf 14832836757)) (lf 139104664395965)) (node (node (lf 9731956877) (lf 1144039658134208519) (lf 9731956877) (lf 9731956877)) (node (lf 16577405079) (lf 9371981942711529554020) (lf 16577405079) (lf 16577405079)) (node (lf 8389369947) (lf 972874287273410608) (lf 8389369947) (lf 8389369947)) (lf 3309861)) (node (node (lf 1269787) (lf 9371927861033094037534) (lf 1269787) (lf 1269787)) (node (lf 21475295280) (lf 124809066578008) (lf 21475295280) (lf 21475295280)) (node (lf 13282196222757367775272) (lf 999903582692556848) (lf 13282196222757367775272) (lf 13282196222757367775272)) (lf 3514795)) (node (node (lf 7010483411371519295630) (lf 1135002771930906670) (lf 7010483411371519295630) (lf 7010483411371519295630)) (node (lf 14698504331) (lf 140752723869788) (lf 14698504331) (lf 14698504331)) (lf 679987) (lf 1144001175831429150))) (node (node (node (lf 1384593) (lf 102263507845178) (lf 1384593) (lf 1384593)) (node (lf 34637770711055) (lf 9298185936127558189114) (lf 34637770711055) (lf 34637770711055)) (node (lf 12618104419557713788998) (lf 891800697216483350) (lf 12618104419557713788998) (lf 12618104419557713788998)) (lf 17249067261)) (node (node (lf 5570256915) (lf 86864908615710) (lf 5570256915) (lf 5570256915)) (node (lf 66524279119897) (lf 1022418279878557708) (lf 66524279119897) (lf 66524279119897)) (node (lf 17114587355) (lf 118759873577048) (lf 17114587355) (lf 17114587355)) (lf 3391797)) (node (node (lf 102815008776331) (lf 1026916379263352876) (lf 102815008776331) (lf 102815008776331)) (node (lf 15369576645) (lf 1022424878693253158) (lf 15369576645) (lf 15369576645)) (node (lf 614443) (lf 999920075904090168) (lf 614443) (lf 614443)) (lf 3539315)) (node (node (lf 8338730055520019054755) (lf 963865985822670894) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 130306960629901) (lf 1044923083876270092) (lf 130306960629901) (lf 130306960629901)) (lf 2007157) (lf 126452897726508)))) (node (node (node (node (lf 1138823) (lf 981880385338818606) (lf 1138823) (lf 1138823)) (node (lf 15503532199) (lf 963882476215304244) (lf 15503532199) (lf 15503532199)) (node (lf 1712209) (lf 855771899660582926) (lf 1712209) (lf 1712209)) (lf 16577781975)) (node (node (lf 1155085) (lf 1144026464598868044) (lf 1155085) (lf 1155085)) (node (lf 3288703017) (lf 9298194953222417596492) (lf 3288703017) (lf 3288703017)) (node (lf 9076798001593970114710) (lf 855771900465889306) (lf 9076798001593970114710) (lf 9076798001593970114710)) (lf 3260685)) (node (node (lf 10256524826167014998022) (lf 963857187447668766) (lf 10256524826167014998022) (lf 10256524826167014998022)) (node (lf 9224227823600260169882) (lf 140752723230734) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 1876069) (lf 122060555944028) (lf 1876069) (lf 1876069)) (lf 3195205)) (node (node (lf 846764701211852940) (lf 981896874993221676) (lf 846764701211852940) (lf 846764701211852940)) (node (lf 5436416069) (lf 124807858847814) (lf 5436416069) (lf 5436416069)) (node (lf 1941709) (lf 140752388079678) (lf 1941709) (lf 1941709)) (lf 3408255))) (node (node (node (lf 1155205) (lf 117656670355508) (lf 1155205) (lf 1155205)) (node (lf 11342766245) (lf 1144034160575987764) (lf 11342766245) (lf 11342766245)) (node (lf 14430134467) (lf 1153025967741452302) (lf 14430134467) (lf 14430134467)) (lf 2056411)) (node (node (lf 96217938911371) (lf 119855828107354) (lf 96217938911371) (lf 96217938911371)) (node (lf 31339638464533) (lf 1144031961552978006) (lf 31339638464533) (lf 31339638464533)) (node (lf 122610379350227) (lf 936838893184614436) (lf 122610379350227) (lf 122610379350227)) (lf 3211543)) (node (node (lf 5972893717) (lf 8043699237328807100446) (lf 5972893717) (lf 5972893717)) (node (lf 105015911243935) (lf 1022424877887946778) (lf 105015911243935) (lf 105015911243935)) (node (lf 57731273252903) (lf 1153018272770555942) (lf 57731273252903) (lf 57731273252903)) (lf 3277145)) (node (node (lf 122606352326811) (lf 125352379449388) (lf 122606352326811) (lf 122606352326811)) (node (lf 1663051) (lf 1022431477910601798) (lf 1663051) (lf 1663051)) (node (lf 140753327947952) (lf 1153049062452035672) (lf 140753327947952) (lf 140753327947952)) (lf 981871589111578654))) (node (node (node (lf 598057) (lf 139646903238708) (lf 598057) (lf 598057)) (node (lf 11745452171) (lf 8412679170193105797178) (lf 11745452171) (lf 11745452171)) (node (lf 16443482309) (lf 1153018271562596372) (lf 16443482309) (lf 16443482309)) (lf 9335178535360133824700)) (node (node (lf 10805715085) (lf 1135033558861054054) (lf 10805715085) (lf 10805715085)) (node (lf 12819161239) (lf 1135033558257041510) (lf 12819161239) (lf 12819161239)) (node (lf 16980353243) (lf 103366442352696) (lf 16980353243) (lf 16980353243)) (lf 3260711)) (node (node (lf 10404224882845061103626) (lf 9371972897029367824414) (lf 10404224882845061103626) (lf 10404224882845061103626)) (node (lf 14161600707) (lf 17181728928) (lf 14161600707) (lf 14161600707)) (node (lf 15638241481) (lf 1153035865627951152) (lf 15638241481) (lf 15638241481)) (lf 3457381)) (node (node (lf 8191210140627843072142) (lf 8043618181331607306286) (lf 8191210140627843072142) (lf 8191210140627843072142)) (node (lf 51132727140421) (lf 140753059471464) (lf 51132727140421) (lf 51132727140421)) (lf 2007251) (lf 3490021383))) (node (node (node (lf 1646761) (lf 963882479369502796) (lf 1646761) (lf 1646761)) (node (lf 91277957943850287122137102) (lf 9371981919621785370682) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (node (lf 119311441748167) (lf 122056529330198) (lf 119311441748167) (lf 119311441748167)) (lf 3260675)) (node (node (lf 14161191059) (lf 981871586225520670) (lf 14161191059) (lf 14161191059)) (node (lf 12416516248) (lf 1022425976460066828) (lf 12416516248) (lf 12416516248)) (node (lf 14967038111) (lf 17181409440) (lf 14967038111) (lf 14967038111)) (lf 3522869)) (node (node (lf 10805797005) (lf 112155286732844) (lf 10805797005) (lf 10805797005)) (node (lf 56630687899719) (lf 140752723427366) (lf 56630687899719) (lf 56630687899719)) (node (lf 1941707) (lf 936853188714823742) (lf 1941707) (lf 1941707)) (lf 3424633)) (node (node (lf 55528894341157) (lf 981880384332185646) (lf 55528894341157) (lf 55528894341157)) (node (lf 8707854109071898132620) (lf 855787292689154060) (lf 8707854109071898132620) (lf 8707854109071898132620)) (lf 8389566565) (lf 138547525812268))))))
set_option maxRecDepth 524288 in
private def p27036 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x399e15d8e669d4717244ea825d0c823b4a73ec5830bde133a731ce631476134c6fd8a490c8210dc75184ce9cdb0a6c1aa4e639bf6135c524449d82ae37ec5248ea7093a1d547314e27877e162a6fdc3210b92275412e86411bf617247584de7849a0bfa3b3c5a70c8f0a641128a448b9318d42d5832f1cda191c2d586350dca1d9c3c783211492261c12a8597053a39f4135864909a6027c2e485ff0af229041df83dd144e39641bc84008c8f191c24e85ab0c6a19046f38a491c4e1a0c3b384ed1dd5389e19785ab0c6a389a762c427082d379e6f3864702ae0cbc2d586350eaa19a26f3c32f0b5618d46f3858d1dd2292426c8a270b4629042ff86691d8a1e6a774cde7065e16ac31a8ee90ece39b63418e278f3e19a26f3c4d30c82379c6e88a489bcf3a9c323c6410c8e134c7138a491ba219042c08de69c4f191c7368e269dcb0a741aa4e93876e0202323ce6d14760cbc2d586350cd21e6c345878d1d263bb45248e55144e261c31a85970c8e17fc1e38ee514813bb6749832f0b5618d4334879f0d061d9c7368a3b0c823bae6e88ee98b1a16942d08a27130e29041e082550a2615e2749ce9309da2922749c32f0b5618d43348e6d147639547494ee7879610dc26e84ce9cdb215c42984e10c82372c18e8dcf05760af47364dd38642374a772c5a306f23b8e21383f89ba719042d28dd28d931e243644e3d9c7a01826e5c6410b1209841318dca9dc318d472947018e9a1c0276fc43108f119ce32083410ce53b762a185629db71a2c3714ed98b3e16f276bc5e9062d3b563b485789da70f442c54ed1886e1322767c61b0cdd3b3631986150ccd39ae32085f305760af473584d09d97190426585f3063d3b26341878e9d8f0ad47254e558c6e0f042ca8e549d8b1a2c3c686489cfb165c73e8e529d8709742c54ec1818a106275fc37907f13a560b38e949d1b1e743a04e539ca63a32731c637097212dc2b78e629d1b19a43318325066218544938e8d14613af631a86689d7716ac30a8a4513aa3ae65188eb78722372275ac3210c82181c276865c9d433a84759c3210c82181c276859d0cbd3ac619c89d49d5313545134ea18c8229247508ea71d513a867508dc11d5f34940cb8d949d5b18cc2cb829d0c9a0d54755c78f0f221c4a754c4d309ae3a8c2668a3a9c4f135c51d47558c661e6c3cf868b0d061e343a18e268d0f1a1c3aa4ea789ae1272750cea11d4a0cf45254ea58cc219e2750cea10cf13a8e26b84db14760f2c5134ea18c82371a74fc26302ee3a6a74ec1671d370cec3208e649d33181c2354e9789de0ffa74ac641056a0cec18c4e9389d6289a748c439087600ca747c641068619d2746c2b51d113a2e12782a89d13188c09882ee893b05cc51d4497893a179c24b4e8787a60f3c0194e858c6a191c741c6ef1d0318d430985a70cc939fe28c83910c3e153273ec6ef0c9939ee1a086709cf30d1c3384e77848a08fc29a4e758a3214741134e738d161d942bc4e718af21e343ce87648e931a1c3a44e6f8f221d0a736c3d71cd70f540194e69879a0f240194e1d9c3a1d0a1b0c09b06c204240194e67857a00ca732c2b5063d398e2e886629cc3146c28e80329cb316942d18a491cb2290272fc43d09ea1342729c6350cc619a4309832f1ca6291272ec6150cc5396e3ca872f8eda1cba72cc5ff0c91395e21a849a9cab1e7c34187430f361a2c3c684d90c8e172c25a4e53844a2752728c6350cc9391615a8641067609747224e4f8a2e18142d085349c9b097414a4e4b8c4604c417446ef9c821e6a342c5f3093d19ae31a8255065e19ac3d186850dde0a7413d4e49887a188c27a8131093d198e31a86629c8f055417f4e4582ce0c7a721c7411c831e743c64e3f8eda1bba71ec76b0d25082e021823f041503fe21e84ca81fb03fc07e85f49c77188c0994dc98c42372271cc47d090617d271bc041029a0202105c1ed041538d60f982649c67103c719839308120d6c1fc4e3387560eb41fc4e3180a6090c0404e2f8796162a716c05507620202369c78b0da538ae0a881e68e4f1e243934e298c661c0c385868b0d0e1e343a48e27896e12e42e585690c9d38962eb84ba9c470eec0404e218f3a1c0a70fc79d0e9d3876341879e9c3704c40f04445888a134270ccd7b17fe0f846bf4e178c6a0ccc2d582590cd237e41834ded8a26180c2c98dec9c2b04c424c45338a2e14ca709c6c10ef21aa2708c6230be9383e0fc829b04d1383614d826a8e331e9c1aa86898d121c62705c159061538266eb874e9c0f19342b583029c0b18fc21e84f107a21322701c63f087a13c41e884d09c03145c1bc853a9bff18042cb86489bfb19046fdc2b5062d37d631a8dfa8e0b18d46fa868b0f1a37ac38286830f3e37ee33386690b8e15943244deb860a17346f54df98f3e37de3c887049beb18d4381879b060a37ce2e986669be30ab41814def89da19626f6c1ff0a4d37ae183856b0c9137a631a87410e861a2c341878d0f3e191c2b286629bcf0ad418e4de58af21e7c3c887669bc717e42ca86489bc3128c3088ddf8bfa0bd43164ddd8c6e05641834ddb853a16ac19783510cca37663888dd78f3a1e6a6eac5970c99374e2748dd18c0e197a6e7c4cf0be60c726e6c437099d372e2678445888611140194dc98a3208942a64dc78c3a19d26e2c4df0991) (q (ReplayFast.packedGroup 6 0xc5a18cc64106310c6e320831a863b190418e4dff8c6637fa29bc5170a6d14ee28b853a8cbf18ec32f465b8c76196a32cc63b0cb13c3e3198f0e9dcf18fc7734e7d8c7e39f273ac0531ce93c760ac8e291bb919ee33d80169e3703546724f19818e025404bc0970b150d7e1c9851b06be17d278bc5f502163c5221fc43f088200ca78ac5850b0602747304f138b2607fc1344f11856a0cec7444f0f8c6e18d45694f0d886a11b2785c3d301820272784c3c7083131666618c59057e33aa652cca518fa06b46134f07884e170a776c70d0e363bb276dc2591bf70ccc76d478f9bf61e3a76dc5ab1c8318cc72047039db61c0a782c5ff0b1e192631986489e070cc47414f018df61ba63b686e89dff01bc03681e69dfb37641a9464b8c66192a6f8c2591be13bee19e86709dc310c425b4e418c9239047704ef79dee361277cc32f0656203a77bc5211af53bd63c6879b8f3a1e6c3314ef3808200fc00d80190352067c260817a9de31e6434483509d0718cc741864888ff11fc2fa4ee983fe3ba2777c2ad05853bb63d38e809dd70b0c3afc75f0eda1bea774c6030a26164c14e82550a4a09a4373c75d0f021b9a13dc29d04f53b5e12e833905313b460218045197233b42908ce29d9b3884388427b84aa09ea75cc2b505cd3ad6036807105513ac63b6875e8d231de434880608e671ccc0304e6786fa105a72fc0611cbe08025e9c75d0f021e4a5e2c14701012e0614382268d7b1e2435e4b3b82a2399a3b8c7910ee21762349c69300c1178e5e98b930bda178c2c38051009e014c02a8b3b16422e041498bc5093609cc23a88168d671e2c3594ea381da0482750c05100a60bba73dc6030ee71e043b985d88def1e4437b46a58f121a92398c7310d371e2c34d4e6781ca020245bc0e7010122d645b88b50101397e369868e8d271a4c087876b0d6d1cce34887790e651b563bc86d49cb303740404e5382aa020270fc257060d37ce31d84ed1ba137be1838765097911c617782e70202051c099446988d2177c2384dcd8302062c6834dc5857a0aec73447698c7a39ea3b2c70d0e361d2a3a0c63d0c3219c2341c50d0cd3387c3a045c98c76181c6f7457d8c6e19a22bcc5c90af228642be8eb5149115f63418a3b0c6e167c2be8a270f1a136c1e0879d0e821d923b3c0e503cd1d963418a3b0c6e15e450c849d14963a8425a843109fa28c23b0ced70ce11ce63c087388d0715e43418a188af315e42ce8a488d1710dc6e246478e361c322bcc579130d16363b687608afb16342cf859b144e29042ff84db0c9d15e62bc879d0f1a18e42c68e671cb2136c513457984ae18e4381879b0af228ec3238a4b0afa249c19a8df3060515f62bc8a3b0c8e292c3cd857d09ea3b3472e8a308afb15e451d81690afe15f475846478b9215f430e84f70cdd09f614e827c8af31c0c12b85c90afa15e44938ddd1cbe0c94525861d0ce115e62bc8a4b0a063a8a2bcc2570c7216043b48325066627543b38765064a1a2c2c68581078215e428a80c50c8d1da612b87030c720c0c2e9879b0ccd17262c685811b9a292c31a849d1432394c51d859f0b6216742cd8a27130e292452083c104ae13642898e670f2a1e343b6879d0ed21c0c3cd85790b56169c4ea8a450b92397c49380c5052a0c943334e5f866a3772334c32b0cd1394e2ce8a49130e3734525849d1432394c733878d0f3a1c0c31a857f0afa15ec12b84371da23ae45188ee1066a249c31184f51cbe04c4264815709320c2422a82ab0be93b863cd87030ccb18d433285d306053b4621b879b1b9a292c2bf857d1d9a13842644ecd8b4e29142d589d50b92127450c863509f2199c19a89269d731e343ce879b1b9a292c24e8a190c6a185419586649ca7167c2ce8a2709b629226e6cdcd0cee29226e6ce53147613dc6e68a191ca628ec31c858d0afe15f46e38325068e275412c8eb90e061e743c6864d09a63b4275cc6390afe15f418381571d6310dc2684ea79c421e32751c57d0692371a712c6390652056471383050aee3892733c6390b1a1932732c4310969398e31c81590971394e72986771492373450c86390b1a16042d8864d130e0c8c3c682570f3a1c0c71389271cc60a744ea834b018a0a52731c5031aa5394e26b84d5149216945134e27865237726e6c5810afe389c3418a491476135c2c08ea10cda15f46e681571cc937362c0868314763a8427e8a31086215fc7138a490c66163425b87410f3a3732713c59d064212745258ea10c823ad4336858b0be20c5a6fdc7910ea137363c6864c8d17167c51344c78c820d0426346839d42127427b8a4a898f162c26383d707aa399c18f45c98c2a3ae224ec49d0e861a0c3cf87410d161e346fd8a490b92275412e86351ca637d41928331124e1d9e0628766893b37ec52486351d42398c513849d1dc215bc26d8dcd147612d42e884310cce28c419884ff124d373624e8dfb14923a8427c84f1124e28c41988ecc893b398c513849d1c4e16342bf8dfb149218d4320879b1caa1a2c51d878d0c9a134c6e64e858c26169c3314e638b3e389e6fd8a490b92275412e8641093a398c71385170a3217c45208a45063e17fc2c783251d09389e31a849d1cc63a8c51d86410b92275412e8e27096a17442e58dfb1492215c429864b0f1a1a2c3cd8667064a162c18f83cf07a6) (ReplayFast.packedGroup 6 0x8b410d4ffd8c4215327fdc3a517993fe612682a89fef3d1c3254ff5887e12626f7c3ab1bdd3fce3a687a09fe307ac1004fef8516036c1544fed89d611aa704cebd1c1214327f5c641056a38427eac2b51fa93fa6111854c9fcf04447f2c6b30d7d3f8e2d58e50983f06b460f4fe18df20b12372c6e50e253f7e15a82e89fbb08dc71e4fdb8bf2192a7ecc2b5067a0c627ebc69f0d6d3f5619c8fd384ba0c7a7e7ce3d1f9d3f4630686668ec30d043b04fcf8e7e12aa7e6c2b506723eba7e5c6150ccd1cc611282ee814b1cc40524fc98b2a19327e3c10102653f162e8856f09693f0e1968eac9f5f09747d78f409f8305641948b3a8f0318743c04fbf856a17d2185c74b0e92191c3d2830a9f7b187c1c885469f7707fc30185249f731e7c6fb878886170cd475e86670ae2174c1854fb7866e16ac75e477f8c3a1dfa7dac15906113ece0ff82c29f630d0433a4faf83160c7a7d6c3c11cc53eae743858a9f53193c37786668ae715cc25a4fa58c023e927d3c31f03160c5a7d2c5970c9d3e8e1d387329f431d543334f9f8aee12e27cec4a308f13e6e300864a9f331a543c6476184ba1d827cbc07903cd3e5630483ab06f53e4e23584690c120dea7c8c57709793e3e21a846a9f1b390c25c4f8b883e14327c3c1731f0d3e263338e090a153e1e1e584e5099d1cce39984249f0b0de42344f8385ea0b127c0c7490f4a199a7bfc60d0bf237a27bec58f0bfe193a7bdc4ef0cbd3de625186691e513dde13082631d213dd61c884149e4f0f2c7934f6d9eda142a77ac5970c9137a66f484b50ad215bc77a864e9ee737e43334f718662199a7b7c4a30a153db63a8874f1d92375c3278f6b8aca198a7b4cdd7096a15bc3314f6786fa151a7b2c749096d3d8e25086289ec31bbc3244f3783e20822705c4dd086e3cdc7058379077a12bc0a7846e9ebf19247aecea706093d6e3cb86870a153d6621a84669eaf39bc25a4f5586d21c3c0304f538b42181432c4f518bf6148a7a7cb81082d3d3627583f89e973474688847519051a5e3a486969e5b16847964f498126031a7a3cec90ef93d162fd85510c553d0e3a687449e83097418b4f3f9df612e279ec3350e1a1d0a79dc2ad0609382e2d18e0a9e730f4421b84e109913cde21b84dd06f2119a79ac02b018d3cce33e86a69e6303b4797c1230d7a19fa796c6050a653afe2d18ebe9e570f2c26e84c89e5313541e0875a9e4f137421b84c89e4b135474b46698cd2142a791c4db1e4316543274e1f8b46387a76ac5a50c0e3b5278fce430c953c762fc8f198b2a13647518efb9c86193a770c481095d3b5627786589d4710c426c8e97878212d273cc5a51d2d399612382109c670f0425c4e1f8c12382e1bc85329c0f128c3144df184b20c2a6a3cd470a7e36b26f7c35b072537ae2a88628898f09742634ddb8c7237ba6eac6331c0d373e12b8f1c9703013c78c44719d4211c2222c63f08892cee3198dea8f3b18d46ed47618c7a1d82335c5ab0cd51e4602a8e328f1719046e747898c72382a3c0c63d1df51dfe31e8e788ef318e46f8477780923a8a3bac05317011dbe1268b3a8edb18d4770476b8c72387a3adc6371cc91d5e3198dd4860f18e418345238a26148a2a0c5150a81080e01d8202840b00ec1024201807608021b5c03d06d50da601e836886db00f41b640a5806e0292053c037014d028601b80a0814700dc05140a9806e02a2091c049024504860248120824b0124092411f8092047a088c039022102c602380b0816b011c05a40b3808e02ca05cc047017102de02380b6842f012c10b42198096086210ac04b0429045601c811486df00f41b7421b8096086a089c0390225043e01c810e870701341c14385809a0e121c0c04d0701199e31a86668dcb1e4437247358f221d6a34ac79d0d291cae3ce87348d9f1e7436740178ed6005a391c76b0e451b7e3b586de8d3f1dac34f46ab8ed61aaa390c76b0e551c6e3bc87208dbb1de436e46c18ef21b0235ac7790d691bfe38d86fe8dd71c6c375473d8eae1cf2368c7570da11d763b68ed48e9b1e043bf46f98f021be2392c7810eb91c3e38787248e5b1c3c39646f38e9a1bca370c74d0dc11b5e3a686d68cfb1e2c33e471f8f161c7a33dc7890cf51b663c486d88bb31ddc2ec46978eea176234ac76f0bb1018634b80608d1f1a54030468d8d1e018233fc68d00c1005e33f80168d031a0400b467d8cfa005a386c70d0e361e9c7284743866a056418285d70c6a0c1c2bb85d30ae239443cf87910e8612f2181c63906050c2e31c830a860b18e418243098c720c22327c6330c9d1936319864c9bc718cc6f144b98c6e12e225ec637097912d631b84b4896f18dc25b44bb8c6e12ea292c5130a49149e28985269e13109c7844f078b3e3c1a767c63d1d9d38ee0288e3a9ba318ec6e84e778a2e39da07fc63f01fd089e0298226872701541c946718c7a19c2337c63d0cdd19d631e86749b8f18f46e344cd8c7e1332265c63f09950c7e320831e89a318fc26844c98c7e1322267c63f099d1a2e31f868a8cbb18ec32e41f78a3a07da1b1c51b06c5153628c854c8267014409940c7809e031a056c03f015914d628b85348a73145c29c454b8a32152a2a4c5190a91151e28c85468413010c104421180860842106c0430419083e021820e86f701141bd43178c82))) (q (q (ReplayFast.packedGroup 6 0x440a884c3e501450d761ae837aa20f01341ac8f54a20b09442b140918a9237ba047c08f0122162a881c48521ed4406297837aa1ff09dc05850a7847e429a87ec1ad04e602c287dc1ad20051a4e01c8692a1f300e409f83a50d251976303865ca1ef05247e350f5886a127a212c03f01be0202052c39f019e0f8404280a508491c7e1cb835907020da438f8728a1e70c9c3bc50f18bf21922817c4fd1f613b3e27e8ece850b0a142c54ff188ea0482053c0a7205e3fc2877c0ef057e0442876c149090a04ca875c1eb0dc21b5c100829d042943a601d813b00920ea47ee448b891604140994f9782a63e5c81f50e7845607ac10250e584a2092429a40038e4238f4001838081e703c407986970975388e0748e22a1c700f41d08e3ca1c3022405850df8126398286ec05100a61992863d0c71729436e09b90d981da047a86bc8c91d02236286ac5e50be20bbc75090d382563c52868c5e50be2071c0e082eea19f035c04580c6a19b021c05050cb8a2e147480b50c989d20dea863cb25057e2d9a72fc1eb1cbd431634686b30229430e35b8110a0630ebc81850c180ee01d417f50bf80fa01fc17f50bd819638f285dc5170a3209442b1807d05fd42e628b851d202942de71086f4a16b14845a850b3809a012459a50b1877a158a05dc0bb083142be17a8a22964317942f88b20a15b145c28e90ab84960832854c431096d40c628c851b09020e4a1f8c3f11dbb0ecc1bd4c4983820ba2590c12f05d523b65a48b43057e2c8a466cbc1179e11d459c484b8482089a414c6770cdd1516302865e892705c40b68032891b140c6e3445d9d9a0d52225c3b111d90b7602482dd18210b8e2c0829485bb2c7c590804b1866013462182e30a8a11742a1844b091a311416e821f0892429c29c448d809630cc16a8c3705c60b7c61f87410925112e0258c3305aa30dc58f8b21009a310c171854508ba150c624820b185e112c62288cd0c4e215415f8c0d08a240c2225c04b1866082c6178b1f1642013462182e30a8a11742a18c4905ba17d4224844b091911760268c43009630cc1718543189215145908b1f0bc2182416a820b186e30bc8548c4508921174246cc4110523032171c04b18660134621805116422c7c17182dd05aa30dc4258489091a3114304820b215630bc8548c48909730dc0258c33009a310c6f78c41215a18241058c2f215631248548521188a212c22e8edca157091485550ad809a310c6f78c37009630cc590835f00fe0ebc1d88c45214e23366248c41185e14e446650ab8762158a854c609119a189c620885508ca3b7615f8c0c91db091476e48cd8c4e14844664829857e14844254493809630cc0268c430a860894624862711da0cbc414448d891a124c2fa4e3b9c7640c2853c1ed041140462189010a14b0aec1308316a14714ec1258532a143038407483fca13f10b406f83fe9cd703647a441e180a2013c0f0444582f239ac0bc8445063d39ae2f98e6a888b162413082630889427621884bca1370cf46e3509984a2054417f50978f361dea84ac6771d9d424e1248210a12311b41fa846aa11f1854218908aa11b3d84331508b89ae37a2844c145026512fe2f984bf098a372c18f50878c22135c25190858c9e3d1c31450838c3a3efa2a0c5410c520df42508494a10313cc33a507f99aa340c1a78ce4a0fb3d1c3164e6b89a20f5c735507b8722187c24a507989d2374283bc4df1ba141d61b285229f7f19047df4e018c12380282ec59305ea07fc82e507389fe04c424b50719ca215c4181506f85ea3bba836c5590b7941ae17a82ad0ee21df431550699d621d1a833c3b706f541963a487970c99418e7668350a0c3095c181505f82ae1c1282ec5250e6a18aa82dc435095d1cd639a877ca0b3054c82bc0e703cd41566eb8e50a0a71804324505182e63b9a6e1c53f1b85412e0d6901e8e5b09dc10a46af820a040c2fa44038e5a1aba1fdd04b0cfd0fde201857f07f50fbe1fb83ef0b15085e29f8216a09f00a4056504d800a028a825c6bd0db2047c10a81ab209309bc06350478b0216241ff470f8b36158a363c72d0d8d1bce34786f305451a8e1b4870f0d45411603d84ae9b7f01d42574d479a8e36fa821c5db0bce11aa820c3f108d51aee38786baa07f054c257503d827e40a281dce2120731c441a95037873a1a42342c62302621a1474450358c4208942a442ed846a00ec02481391c790b9617685e905c9116609f80ed08ea048a224c44908b217d2819c02b0159404e06b90128d43043c35a86a880bf041c2fa405d81da043a02cc05d00b2017c10086d70d721a84088800b014140b602e8059001a004481642d785ae0b342fa503185ba17d2817c6d70d4140b6050902b9fae043a814c0ef021d409e3bb86bf204b1acc087501f810a407a811c69b0d4d408604280b4a0034004354501f8166407c35346cb81e2058409086c10d95407e34d80a28ccb17c42f282ea8bab18e42e7875d0e121e8c33245cf8b9e175480ece51203737e4181501987a213e42685017848e083280ac24904193a4e0728e2a80c3011474940139c7a0184361872d0246004c1c05013811602b23c2c73d0f09404630884a308ed403e2b28e50a01b1a543bd46e58dca0d42805cbd30a4540262e98302a00f03c408f5005829a0bfa801c08901654006360811e9fff) (ReplayFast.packedGroup 6 0x49466c78d970c4e35ba927c6050a69493630d85f4899b0f44266524b8b3a19dc32c44f583f20b0a266c4f9099903fe27a80fea4930bd4306879ca48f3bf4740524582e6380a8d7c4f70ce9420630d90808287050c8d75243865e3f8a920c5a71bc948fe2ce865ea47b15647de4e1b868a386a91dc0c5052d48e60ac830b096d48de2ca91a0a46b109c2e045758c6a15d2919c3211d2948c63108548a45f05cc7ea522da0aa1e32293c5930a4d1b968d3829d0dc9176615583028b9f1c1c2e745758aea17643b986470b9f1e8483845758aea173a915c241055145a68b48f06a45318f476144e5879613948ae522789f64852912c4f70cdd45be17a916ea447192c910ceab06a5487e0b98dcaa43b18741a48670a38f13ec1a18179238d486e19483029d1f186c2808e8ea3e70a748f952198b3e109c8e85217884e0f1c1fe52158692371a909c3490a02371a8f5c0ed026e47aa1a5c34b2423140c33a5193853a464a907c32122bd3d061a08f40a41b0c9c17a903b21e5482e20f841aa407186c90152098c0a168429d51998a064662901c5012405481e02280430a7548162a78fbca4070d2c33a520187960ffa831c5971dea0a7412a90630f2911060978441021547fe2ac90349c1f166c2e08e0f0a6905de2a88aa082eb179415a833b1d3605dc75081751cc147f60a38de686d714841b551fb807e01040d051f982f23a6a8fbc54f206947d602980550a9947ce196835087d70f041f551f182ae3f528f7cdef082947b61a78d06a3d73f9c08f51e993ba3ef44f151e7864a371a8d6c2b7235947963b28f3aa3c70f447604731868a1cc28f0c32704b20c1a8efc5930a45477615c8032a3b7095c1348f0120dd152e310854aa3b340d456651d7897615dc18351d5844a0b9a831c6e904d506a6831919e81f705ec07d81a8a3a70d1c6e351d1878e0ffa8e7c02f02f5017e02f817a9c5f167c71751cd8c3e15228e5c07b00ea0aa28e4c0e10159471e18f85890cea47162f384d09fa70d047e946958d2a1d628afc33922bd470e4b491c185ea24aa8dfc055071e00ca725c2b51c963c448dec243044d3d3e2c285891e9d46ee11282908e63188439851b999ce0d3c66b51b780a2013c0ef4ecb9d9616242664e779cee089a8dac1670635428e29d90a304110cfe12e833f063d3d5e72e84311eae1e7a8d9c147026546c61128621206a0b9c2a782f10c5546be07c8132a35b096c11081f68a4b163c2ff8524a3570f5c019444388860f542644f8d878213647c68f7ca35307fc8cf90b720dd469e14e82551e25463e3c68571231d46960ac8ebd0cce15c42b785d11bb5468e6ff86ef1f6d3cfe1e084d91e7d1bae37587989ec33d8472851a1a0a63a9c3bc519f855a4182079c43301e5379631a8de480070e6c0014f95886a3e52875c23521d5441e1cb9106814f08ac053505d8c0641721afc05506bd45fe1d4917ea2cb06b48b251438462450a8a2c0cf2289456e306915aa28f033c8a350fd811243f2825c0cb2095173e2b685ce9c17182470548b780a222da877c13d21dd467606790029fe304ec7f8501f8196407a10bc231042d3d163078f44a337054c8865101876e4402817c61b205d41b62cd906c9fd318847f45021819640823bbc1370eed1dd6120877485bb011c16e448d869212328ccc6190ce941e62d29078a32f031414c4de58a2a37947405195867a37f2837c5fd20dd464e193906321e546460f281e30101463e7108302a31b15942b5901c9ca709347295033a0660dea8c5c247041114e63048538a3130ce4154514f88a211942fa40138c3e152a001c04d08ea004c0018001229d461e024813b0d21080e118852103d6080a8c2c25f012d460e2e091818afe10628bfc23d22fb0504348517b807a1c6c348800906d13d2606d8f48a05b162420e4059a05a01628bcc6b52051388e1278e228137026c04c858aa2ef18248ab5175811e02b28b9c031041945c61e3859f0b1545be15690f3216e0b127cad04308d611a47ca849aa2db16541e084d907d122de0a288b6a2d70bd47828f471e8905be0b7816b1cc145a62cf83c71e12459e14280db1701459687d80f1200136fe03c8dbea2c727a46e48a7e8a8b16842a251618f4e3af28afc2b51e81457621e84f30991456e2fc908ca1b303b486c405d826e01728acc48f0265455e2cd8534a04b01ec03b81e68e53409439441098a920e4a02fc10900bd45561f19153810a454a700c5a31c01450e13b9142a2a7032c05151518572042a8a7c6c3024545360f58214a2970d641cb8368a2930ebc040514787c6412a8a2c1b10165450e29f821a9dc30ebc0a98ee08d470f843519130a27f0ef489f514182921224257513f82a6109289ec155221d44ee1d88392a27308a417f513582a644d289bc0ed026e11cc813513581b207240f3513381da04dc35a810ea263034c1f080a2a25f034c1f1912d810e028a895c61b09fa19d2894c2510101449e2708437099d44960a9912381b2079a890c15303cd436609b90d8a23f06e47e3511d837e079a88dc085019602ca88cc1ab03cd445e2cd85bea22b19b433c5113829212ba170c2db05c217d286cc10f0d621af486c42d385a60b2c2fa5111886e132a3eac7d70faa0202887c25105fd44361dc84aea06f013481b510b8036008404051038032007c04041d183a2)) (q (ReplayFast.packedGroup 6 0x16241fc52af81b60a24915525f8b56497a956c26d01a209a2955c50d01aa034c1354f699d1a3da21c5c38b08294aa676c92191e0e038474552a78c1a3dc2952c60d0656199a94dc32b20114a662d5832f1d79496e3778ebc9eeb49a41c88f751fd204bc74350099d7a199c2b89008a4171a1c38551d580fa079a77bcef71a693f9e07681371fcd134627b83d109a13e263cb8fc09df717842ed91d494ff167c7614a7da3961d9a22ec76b053a117253dc3311f1129ae1d7839289930f4427b84c894c302bc7334a1786e6477249ac43714a90a0e17a82ae81eb0a0c53583d1050629ac2708a1701ea24d421b84c914f60bd415784f714fd29561e884ce870f181c2d2907908de0664200428381ea24d41418a55070e29fc53d860d14c229f472a8f709d5b119c0c8846c94c30e1c53f8a7b0506295426a80f5126a0cc47e888730f421e7c7b786f91cde298479284350b96175c94c48758b2a13542e885c71df63c92439c7510e9e39bc6eb8f250ba2199a1c3ca7b050629541c388730ea23b24756487381ea24d41418a5509aa0e1c9058f2914c2186c79285d70b9610bc43988750a161434250841f09fa44ac33b8499064a29f408d8de30f261e3437c86cf036e02bc20c858905be0b6c0978e87142e07dc17a84f4a4171d243cb8ead9bc619dc53e43878506295426a8a7b1d9e3de4530405f8136017a141c28309ae29f450b8a7b1daa03d449a82f5055e19dc53f42af86623bf47e8428385060e1c33b838714fa4a6c3cb87990d0e1a242858a17055e298453d82f506a62f5e192912a870f0f1c5eb8a7f01ea24d427584b114c2141430a8d1f1ee21e7c3d28ec90d0e4a6c2868a7d083e16941c3907897af0a0c4398875086a188c4ca8a7d0c76181c2d29079078e13ac213921907f20f340c9837116b247742fa49958c8619e2141c4eb01ea24d45eb8bd9132a29fc198859f078e36741a6858b05063c1a4caced5132a29f24f1cfd700b9265692d877f064a278c7568994a3c7128c6dd51298b6a0fda539c3bb22511a1617a85fd0c5519a6284837d241503d653991e30d0a298453d84a301ea3ca426a8668a547167433b85c8a3c729ac345c3d109f21a2a39bc4a31bbd13a626f8169222103d607a8dd714aa29cc3428a610c0e13a49258a7f14f6185433192430e6e278c21391e281eb1a1453080f5055f128c53d40f594e62954274860701ea492c53f40f58ef61a14530861514f6377c50b40178eb603d415783c3078a005a539ca7d254629cc3c6929a94e729cc52a868514c23a347948a6b253f10dc94f4a7394fa123453f868514c24a84535908f0bfe3d3453952a389b6135c52a8a6b254305a477351e3a3c629aa94fc16920314a763a7850aa4f71834331507389d63d8a7fac6090a693d362cd83c706f2109c7a64ec189ae3df270dc59d0b911e7612d927a8d0b123443a887303be29fc53d860d13c6265450b82f50f390e1e0c983fe83bf04c431184ff018a0d1470d81df1d821a14110821d253a3fd4839849901320e1c2f982950ede0ba294ec15301020ebc1dc841a8d0b0d1427f86851d12465c1c5825f23b93b0606280e701ca3b0294dc75713294a66303850b094213b42358a17021a3e0a39bc5a70b56278c330873714aa4a5e79484d51d1a1d3c7b7473788e612c42b783c70b3e109c94a837d1bde40441fc873709a649f294ac415082e031428252938b3a167c52c52918b8217142ce86789cbf08ac72f521f810a02c2771c3b5008a013c06d8e528f1719e42df46cd878e3b8a34bc6371e5210c434b415f8f16139c90f4017802e1b340af528f8b3e0cfc2f88dc59b8a3b0a76cc4271db12f4e2928bd31ef94a361b2810d08dd4a2e0768692a5130f043ae52879c9e429c2a4528589da1512941cf471e091d0e19a8742a2bb164c8ae4ec38c823b0a93dc63f1da538be31f8e2ea28b02248a250fd819a43f273cc5831cf1485e2cf921682eb16140ba51e389f2478a7ddc5931f751e2e273832102e60c742f0927b0f150fee02583fa9dd7164c7dd81ff1dd51cd62c985511f761cd47a252818c32151a93fc42708294996932877c850f0a1c915527d9cde1d6a23dc04d009211ea903c5a1240d14de2ac8536a4f715fc32f52798ea21422365c0890d9549de12c83029ebb3d7432552698c3e49a291fc607247d49d602e8c62a47f13b491f527386b60dea365c1ad0d9549c626b84db133d41d62e083f90a9e41d2807c77d0ef63b246eb900e9ec7182470f83790a9e3d8c233526f89c24442936c4d71f5149ae3a685cea34b0ed423740ff89c203fa3a1c7431bf24692934c391093d499e7de8934879b02ac1e683fea45b10f479551c5a31a3d8270ec4f707a2471491245679c3a159c2b6922d0c9d499628987708a9b46fc2a64f7b8b4a3dea931c051009e075a930c045007e10027f0cfe10f2515ce3c9878d0ee63a342b951b5864246d270ec6330ee21dcc3cf8793201d1db63b68e1d1cb91b9e3738f12a4bf0cdc728501d866616ac12c901c9d833b0492ec58905291d667108758a4b7187433852598c42151a92bc5ab22b514ce2cd8532a01f403c32751ab888646ac26450719bae3884838525582e20f5c268515d8aa23eea6fdc2570b2e37ea1e5c3cb22b93e661568f9920a5494e27991d2a3bb0adc8ee40ff82d203fa382c32b0e09) (ReplayFast.packedGroup 6 0x195473c871716b20f9c54d455380f2146428b80770ac6154c0728b5c8aa701e428c851700ee158c2bd93090b8105d633c855302ea2f7a2a9d0bb0aa51e2e28b851904a21e2a998d09106f5394e2f785dd08d92d8e57c8b9d07c22e823c5c3b70ac50a2e2f285ef0be217ac2ee8f1705120a2c17745538a2e05d42a98b4b21ba1e2c04f818716c600fc0ce84931ca545ae307916a96c70c8c7ea8b6326622b747748a0ca66337fc300879520c63ac47dd8a0496c7290c52689d90bfe418a3c5c78b02ea43742a9933116c64cd4960d2c1168d4cd6476898a96c72d2c020819b0332124c5b18e539ca627325b1cb5916be160c28b857b25822e445b18af50b6a0ffc5c483e3153607fc51552c1a5822d0a999c245044d4cc62a9817516ba16dc5af532f877a4b32995c2411ce94ace1cc86928aa7146428e92b30aa60904113932b064606047ea532ba56605d45d485b71755154e2f892b30bca0b9c3ba81450aa54c8603c807725994ace33c85e50be215ec2e180e726424acc1759329828a4c12990c5e50be24acc173531d96ce2e141338af8a567145c2bd85190b8616fc1dd82450ac52d965c18b6504ce2bda3c5c5170af6147486590ab0f15439e98e82e6839f17942f882eb21ba147428d81cf020200ca729c9bb09ae2d6246bc3f306f5234e2f785dd08dd122628c851b09120e4a2a9c0e526090a962ca827b89b619320bac54f26524c8428b932b15b6394c15285172656394c46a8adb21ba16142f88175265e0c8c0b7831e82eb4c84729932b0a2e2b6c28c8ad70aa615540ba82a9265e0ce419141758bca17c41538e752566146428b8ad7140a16a414d85f911ae234c4e182a90b2e3bd412a80c902ea1e5417d82f50dd238fc347826904f61b5c87342a58a2e17e42f285f1054a09044e18a0505ce0c94755532f8a2e146497b82f517294cae99586790a9e15ec2de85170a36432c5b88521177a0ecc996c42706f5238e471855111d505de0bb8aa4a657153c994c57b0f15394e2a7857b1ca61e2a993c9cb0aa2271a820c32506a5394e33c93270a324c942a7857b0b7a03a412685ef0a2e146c2ee90cb200a2dc42908bbd008a0ecc1bd8e5320814c9e14d93210a2e2b6c2fc89c31dea1e6434482f106ad05d628b88d505360a9c50289c31dea1e643448351064e0cb453c817512bd4c96472855111dd3bc67788f04a6473ebc191431d82de0c72990c5170a322b74571855115c91dd62f285f10a32147417487750cc942d685a8b42a63f06340be8f14a63b4c14175531b89aa2b4a98cc31f06454c5e2498ac6a62b135c26d8a94a59f160c2bd92ce8927147428d8492971b19545c653138af617740c981950cbd4c46039806b0bca17bc2f885eb0bba06440c18f16a61f06541fc530d848a39d2985c5e50bde17c42f585dd038606f478b4493892639f2624c5e50be2079c0e38c48a613039c5ae52fba60e2e6e0c2811903323c52597c5170a322f7c5b88b9b165e0afc97b41cf8be21794173830f0126073c97d834ca60f17942f8828b05120b9a982c1c303cd4c0e156860304ae07fc7898f0105854c065b68521176d4bfe2f785dd25fb0ed423550df8202437a97dc585043a0a4a97ac51725e94be61dd92cca5ef292c5218551148d10fe763843ea5eb10d43048fea9cb30ee472c52f3998233641338bf4a5e3165c8784f11886a181c7f54ec780de3c4419d8ec704860bfa977c4351d3110fe19d8623056a3a840b3833f087d4bb67f0864e9c23477470852e98a9e14ca031c06700d612bc031805500a210d4311849ea5cb0f4420e527980ce01ac257861b086a4b7a53dc4d725ce49e2031ca7b10f64b944378ec510ca014c010801f00c6008c72a92e90f1a3a34751886b09fa120c2a6887d25d73a1407a52e98b2a135c32652e79cde3b2479285cb1e414b96033806b09e212ba652c1e7194929ee033806b09423b14432860709da492c43e8879095e183427884ff10de1ed426a8a7a9d8b015402783c71d894b8e26b850a9bd7183c6f552e180ce01ac2574e9b8c3247d2725c57f080a16f221fc13109fe0cec74d82bb04c6392c21f926884fb095413e52df80a2015424f501982f2406296ec623056e17d280cc43720314b6e2708e04a38f471c2f48674850b0a145c043e787ce0f743ae4c9588ea32528a4c055229149862c4858124c1411e07080e9208d4b6627b91d28e071e7c6fb85718656467a13fd0f30e06469a13cc27f0ae209e2720c257066616ac7204de58b4e095c2cc8de49e43136479041cf85ce073c1754f1f9e3e12e2264c43709c21322927c559249d4b5e2e68648a5ab046c0db52d3826249a2968c60724954b3e05584009ce3144c2c78e711e094b3628c85170ac50fae2ca84d907d54b2e7588fbaa593095c1958e419c824b242e6901aa59339442e38e40a58f1d243d2874b0c8e4a6a962c59b2145285e30485170c3a18f42c0825f1d2217d450b90a285770aec130831ea0ab16ac7728eab0e22171c82a52c386e611ba960c26715dd3e0604680329be33e0425c470d8bae1744199870d1be147162eb85d10b96463e195918da31a47148c78648a57f3a9c93b52bda3d63b7a95dc77b06fa1cac80852b99a0a4ade61281b318f549fe1e3927ea56b15447034eab9dea3aac7724e078c22381a959c32505cd15063078540a563)))) (q (q (ReplayFast.packedGroup 6 0x1e06e8bb3004e2e5c09e803900a22d9410d86b70512001c58a80470d1a1a6c2a98b69057e43bc0888b3f01d6080457e91530e2e0d7c5ce42018a3a146c01f8f80800f145c28e851104361adc3328b8701ba2ecc1448b6500a2009c5cb813d00720afc8778111167e001c00890df0d1a00fc3698afd04ce0802332c027172e432c5b490ef167e07349838f488513009c5cb80c901aa033c0698b87162a2bf45a88665011607045bb8289018d086e06e821b16d92dbe12082891ce92db601c80dd17662d940138b97027a38f40238b15009a2ec42098bb896cb0e541d2839916da2ed206ecb51004e039c06e8775028a079c0e28bb881bb154c5b480dd167e03bc0138b97027a1b6c08886b70d3e2e1c5b28afd04ce2cbe04380d101411b6e0138b970a2e147415f8511841e2da206ec0dd16a111663be8628804f2d4401380dd821a17bc2ee80dc804f009c34d8b3f08b22bf428886db170d1446068851121991b6e5a881511bcd144628b851d04ce2dba22ccb9d03262d421afc18b176d086e5d980cf01a62c5457e8b2f16a1009e08685ef0bba1afc01382d5059e2ccc5d790db035e2d4459f80dd830611ba02dc1c103cd009e5bb80dd17720b445d786db0a2e14641af805b027e2d445da8ee1038a43b45d8802704362eec1de91048437450c29f8b1504360364824435f85a22ebc36d80390a2e147422c835f177614440f58b6fa02a2da2288c72d04322c5429f841317610d7e1af82d1175e051c028804b0db609442888b6903d61cb410a8b1504de09c40ea80c7170e0064045910315fa0e545b8868c8a23094428b851d0086020497c839517661a3406a9017170d0d7e1af8459845608b41bfcb6921962e1a1afc0c900f2012c28b85190d1a14448828bba81bb2ddc02586db0d7e00e42f285f10bd614642ee8b33026e03b486d812308e62dfc5c3822d08b22e3403c80c901ba0d7c3468b15176209cc1bf8ffe88b304dc076812308e617942f885eb0a32177403e815506be2ed422c8bb081bb17942f885eb0a32177403c80c901ba0d7c5b7868c971b06ac0f38b5096ff06ac7498b508ccb084c33280e505e217942f890e68ccb0bc40a2866496e3034c0658bb3162a013c7114b6b80a203e45b58b0496df2ecc1cc8bb08a230e54288839d16db12245d84b6b83821d9a5b2c19317392cbe2c1857b261e404a0b2c1651cc12c86301860113812c16020931e95cf01045cd4a07809e014c14c465b8cb62d4a3acc75907520e9c5e347599ff62f421f8c5170a360fc232dcb450a7e2d72216c42d17bd14461d183a9176910b65bf853f17850c765ef8bbd0a422dc20e7c5850be20c720bbc1c71c5505d67dd8759233d03a60ba857b0bba03a432d8659032e2d7a074c42d02ee03a450385b502ea17bc2bd85dd09da37cc0e7846708d60edc0cc8510839f05d485d90dd0af637cc19084ed0a2e1474855842d01d217942c285f10a360ef4966807100f6091424984af05ce0bac0e78b2102624c1459e8033069a0a4c04592c1133626ec0ac8908940f05d42f785170af6147428d85dd0b822e442768df30642083c5b78a0707722b9c1338b090332235c2374ae7877212842c285170a32200c4e589c3138e262c4cd85fb0c1e0bd43148b990efa05547188df721e625ec5ed840d0525281e2f785dd08d6063c5ae442d82ee10b42db85bb02ea13b45ea857b1be62f342f785dd0a0e2d745e8818f262611bc1da8510885b386c0ba43f3877a0872145c25125f1087612792cc82ef05d410e85ef0be2145c2bd851d0a3617740bb803f09da197c0c38199051643743ba846f08d60ed40a484af06f611040558032851717bc2ee8de702aa11aa0bbc175043a432c074857b0bba05dc2dd865b0cb2062c0cd83f31bce051c033806f05163fe21f9c54f165d05de10e80e902ea17bc2bd85dd02ee0114288806b00fe0ed415484ed1be611ac85f92fa82ef160c28b857b0a320ff41f9817715350fce0ba854f0af616f410e90cb07e619545b143f38a2e0fcc46a88d909262b1c26a8b0517920f845db43f395ce4c0210ec54f02ea15ec2e083f3043a13b428c9327264a238c28b851d09264bdc1078ad103fe2db426a842702ed08760ba84ed07e6154428c81750af610b4993932511c6161428b851d0bba197c19080f525ee083c13f91a905ea281c192832916ca0a444b290bf043a4644960442d8af605d42ee83f309da197c28c93270a2e14740c992f7041e07fc5a143f382ea13b42a9842d02ea153c2bd85c10bba197c0c98b590a2e236446a8493158e160c2f784d515360fcc1c345538a2e1474107442d8af6153c2e081750b7e109c28b851b15363b742168af116d20f945b3865516d910b628b89c311b223542168af90caa2c1426a9316885b099c5c38b8507ca2e32074c5170af6146428e807900ee08342b1855301d21704071842d01ce2dac96089c296d7145c28d807906f6147403b83e7841a42d2074c0790a32145c03b85630a3a05d410685830af6038407485bd07ce1444850817715ce4c0432a8b6b0a422e725b5cb6b15e20f845b44ae78e2e14841ef8b6a8e2f2bf41f18bb28a23160c28b857b0a3643241ff837a87cf01e428c851700ee158c2bd80e90b7a0a9c73a80db01c2039414d81750a222b5c4e18a0504aa16a45738aef16222d1413b8b4b06aa) (q (ReplayFast.packedGroup 6 0x1acc04990291679024e5b78b4501b6013c28e851b0126437c0198b3101d60fea096cb23025a04d409b813f16622d5c1da84af090a2d6a096c04f0a361474022808b006603ac5918b5516ba154c5a185ef0bba127c06a8b4716de2d140f5812d04de05940ea81110d621b6410b8b5307561224848901283ab47f447641658bde17c4369810a825b013c28d851d008a022c01980d70bde17c4063812d02ca042a096c5830a32075409691ee893f2d742a98b43046e2d541d3849f009e146c28e8045011600cc0758693164519962f785dd08d5127e2f785170a361774026804916a62cc41d5848926610a2e2068b5a822b002c24f8b5e815319941d985b915ea2bbc5a380d10a2e146c1bd83d908b60a2c5918b49027a02a434e86b5022a42b44764af58a2e147485592c095e70dec578c5830af6427a530c51d0a36013c0458af0893f001c5308af301ce054c8cd81e7163e17942f781c90382102c24f4af3876a114c22d8775008a160c2bd8af307fd2bc6578803295e7160c2f785f10a3a146c81f8b1f009e022c019817f02161224242841495e317bc2f881c10376042a576c04f0bde17c40f3820d0382042a575c3b707e929860038a61163e2f740e480d923aa0fd62c185ef0a2e15ec28d85dd06f63fb427583f494c329840034ae98382050a530c3b30a2e146c99640dd8a32013c0298b17163a2c64589853f01b908762bd821d0b851c5e2708e7c87eb06341ff420d82ca079a005c007001608345a983f508122d6a1fac5170a360eac1bd85191bde02bc2c18b55083240c42478b5716621c5c1fa88d78a0e2d6238bc3d90b0615ec57783ff22a6118434e91331645083600385170a3608341d9866506f60f6438b8aff203e06ac07388d7166a05140f348d7a2a61a7435a904b00ba2d040be8b288e2f0ecc33280e707e202bc0228717116f01542f285ef0be217ac2ee8f15023211ac2448f168e2f01545a8816582c60592106c0af000e160c2f785170a36177410683b706f61c5c05a8a6108311c5e003820d015e2bf445b8716841b02bc05a80af15d2083445bc193173d083605788b7019e011c02285170a36235c1bd877500d601fc1da8183032e083478a4ae98b0617bc28b851b0bba0eac20c837b14c340c47f648b7815e160c2f785170a32146c2ee8bbf075637bc20c837b2062123c1ec8b37016a2cac848805d16021adc34f91528017001c582800b162902d60c681910e2d002e00580b50b062982356c0af082d06e62bd85c0816b17bc28b851b0bba0ecc1f880e706f60f6405a901f035606e4890846a837302d428b851b07660dec1ec901f0356039c05bc14b03cd02d6332804716120e7405b8af5019a08ec05a86ad028a06e482b46ad8cca2bac0be8ae9017304dc94540b5819a0ecc332804515da02d457581ad21f61aa435a86c1160502d65768089047603341ce80e7008e02bc02888b7028a3c5407580f915d21a4c09e8af71c6209245798af104e607ac05a82170dc21ab205bc66516120ecc0578045016e2bb40448b330172015c05986a90d6a1b045818aeb00a23c543b780f915ee04f457440b98cca039c02280b904de4cac579853f04ee2bec9948aed166602bc2f285ef0be217ac28c85dd160e072c3e3876702963c5a05bc665016e06fc58340b98cca02bc0228aed1666022405c86a90d6a1b045818aeb00a23c5407580f9021e2ba2599c0e7036206b457d932915d502de1f880e716a1002e00580cb019a2cfc33285b915e9002e28b851b076e0dec1ec800b0d3a1aa48a98b3f07e2039c33285b915ea2ccc05a80b7011206ac5768b518bde17740f3817d169f054c2354b3384de09cc9868af28017145c28d83b706f60f6400581ab203e2cfc3328b0b8b6a2c2a581c05d01e22ba47f88b0280171ad428b851d1666002c0428089167e1994576817d03022ba414581132156431a599cb330a2e146c1db837b07b2146405a86a70d36028c59f80e703ce01ec2b14b0388b62c0a59fcb0103262e82599c5170a360edc1bd826f261a2ccc5bc82731712093c57e85830af60ffc06f82a8966709bc98686650b722ccc01b8af304e62bd2599cb3301ce09bc986804716e62cfc5ba8239164e44845bd4b3f81ce38aa599c0e7008e09cc2dc8b331c562e0a599c22f164e44845c54b27873645f258ac5170a362d541d9866506f62bbc1ec8037010a032c051869d0d321a9405a826f162a4c345a282730b722d1a58ac6b5008e2d741ce8b1516ae116c591805d16622c9c5a4813d047a1a42593c2d5168a09dc1688b4e962b0e7436e804722fe2d2485c8b43046e461c59882d105aa2d3c8a18b44960b0df40578583083e105a57ec5170a360edc275837a841b03ac28b851d041a2c945b38ba3175208dc87c48d7815e13ac38b47758bde145c28d85dd25fa0dea38bc5830a2e15ec28d83ff06f601ac97f86db82322c12369c1871695199628b851b0766235a288c145223d0dfe2f785170a3617741db933086bf408c050428980a2015424d421b80d201ac9664201a4e2269206ec8bb09ae2382003c007164e2d440c78b9c804f053c8864007800e009c5cb8239046a0dfa003c0dd1766009c5cb813d000e2ccc07686db0222080406a8775170d080607680491766009c5cb813d0072146428d86b10d6e1af471e839507322ec41c984730245) (ReplayFast.packedGroup 6 0x219c455c46d11373adc257412d8fa21eec1a5831b11363c943a487a51d0a40d4096489b86961edc306878b085e40d444d88911d0a04b2448c7a30f423ac43a68890825b04b41a5489b8f6e1e2c1a5855102591f463dd834b0f161edc18d860d0cce1e8c3d0879f1d621d347378df71e4a10bc2eb88910a9e154481a87d0912317ec02080451f7618a4250846d10cf181c42c47d1a0c203d23e2c34b0f6e18343e887c50ccd1f4626a83c10f3e39bc8f884b88f8b0d2c74287c48f9709747ea82b51d6e0894310919708e11f1612e831b09aa0d2c1e0878b0f6e17ec30683311faa0ad40ab84b90e8a1d348d888df236a1f123ddc31b0da61ff218dc78b06963e340ab85910f6e18342fd926d064a395474284d51efe3c6418d87bb1faa1f2c3a18eb70f891f2e1a58e851d6e03d23ddc34b0f6e18347b887ba86371e2c7c68157085e0d2c72a8e850f6e17ec78c831b238a03d475b8866863703140378041008a01cc12e833f063617843df846d032e12bc27f81dc8f6f1e2c371834b11221b4c47384db0bfe3df43c68dd70d7222f478c8e8511563adc46d478b8f161d64465478b8eb21edc371807100e622243c585630da623442fc8de30f261d347038eb711491ede2a7878b808a010c29c88cb0dc622243c588d10da7181c369478b9bc61e346eb834b1d0a40d446346e3807e011490b434b86961b8c303885f11e21edc3c5889b0d721364461478b81d21e2c26b88c28dc70d2c371889b09d61efe0378041008a01cc234905b08dd1b8e1a587bf11e21b4e0378041008a01cc37184350da51b8e02080450dc51efe1a586b91186136442f87b786961d6446a88031f4a1e547588fbb0a9e40d447147598086011430487588f1713749308e2e8dcf10dc02080450c0e1b9a35cc4e10d6701bc020804500e611a470284ae87ff144c73d434b87fe1acc1a587cb07fe1acc1a5806f00da0104022878b08d21edc21b84350f7e1eec0f386b909da1f423dbc041008a1e2c23484d307fe1acc1a5846d0bee182430387b10f861f442c7864f0f261d343ba8de10f751e2e0378073095e1dd61a3912a8d6701bc020804500e6176c35947598b3614ea38bc4a30c2218b2373c4df08dd1b8e276846e8da712bc27684688d730ffc26b86b90eae1eaa35cc4d708620ffc3c68e8d1d4612dc3db815709d647ea359c5e70c3612bc23643ff835601bc03681e707fd19961948dce893f165479f4489835a31fa1ffc48907fe474c27681ab06463bca244d1d30356010402284691dfe0ffc0378073095e06ac00d801909e605ec8fd43ff80de0104022807307fe11a42448fb109fa12ba244c041008a176c2f3846e87ff0d0415a8fae87f7327c60f8c7487eb0314816919687e317e4843437f85ea33a21afc08501960d7c90f428b8a2639cc3718f12842f3d1c31842158dce3eea106c2ff1df507ae302920683ab3bb48cf41c180a6013c2c4829883730eac93941a7806e011c85e416586620ca44f4411789fa41ea08ac00706ca234a088c5bb16bd042e00383651ca503e61ac838080af015c08f40dd800e0d942f785dd023211ba06bcfd7225902a61ce8e3c8127384c86d408b81de1a4a006c00d0429002e1288060800f001c08a808b0126002c05480f901ae03740a585e50be2042c1fa81b900fe2dbc7f78b6b05dd042e022814b01b20ecc71890d103cd03e606c80dd0296312206ec66501af03640a981e702a6013c02280d9076a0204114845b0eea160c2bd81c1039229841ff840b216616ec5e08b3917b62cb45838b8f073a034405c40b5838e072433a40a98116001c1f884530016024c0ca819107ea01f403f83ab0eb2036402780450a3a146c57681e7006607040e480bf2166233473a8b7d160e2f2c5e78b3917b62cb4118803701a604fc798400b8126022c00580070152114c1f8819507ea01e403e931101ae079a054c0a9016a17bc2ee8b4e816b02d458681e70356037402890d9161d037605a81e7008a17942f785f10bd6177410680dd0326434c78b40dd8eea01142f785f1034e02ac730810b01af071458d40a9832202a205ac5170a3601e457940a9808a15ec2ee80b5031e05f438b818d0766197c36d88b701b9024e0458115000e024c05485b5016902a6003800b0116024c05483b70a2e146c1bd85ef0bba3fb2054c3b70f16146c28b837b0a32114c0a98af10ac609140f380a903962c6a054c5e50be20b9a049c007076e145c28d837b011601142c1857b01b2024c05480d708a6054c1ff8a6103cd035e003808b01262baa054c3b708b60fd2049c5b50229022e08a800b000e17bc2ee8b110126035c2db878b01160fc4054846a8117001c08a800b1622035c04983b7259a2d245a38b55164604f428d8517076e0dec02780450b0615ec28e824504962d145a188ed01f22d5c22983ff011600cc075811121d61ae207cc04b168e0354591803909420e941bf8af51cbd035e28b851b01260edc1bd804f008a160c2bd851d08b611845ab816516aa0ffc1d280d7011600cc07580f9022e2cc403090ad027608a4122824f16862d145a3803b03d603541fd41658b6a024e1458092825b0cac07a40938126116c5ab8b5508c2235a049cb5d16aa0e9c591812d15de034c0dc8093027a04fc5a48ee316ad024e2a98b4316de2d140f5804b16ba08dc01d80450d1a))) (q (q (ReplayFast.packedGroup 6 0x183c30492e711b21df499286288da737443eb806700ca008400f804f00a20c8433fc17b194915fe2bf84168c4b06cc63c46198c46126a29cc06700ca079a29bc7c109ae1f4a292c5071a25105676c8f07049e109c1e3841522d20ec496645239db23c1c12784270b3e0f1c90c83f901c20d940038ec3055112ee208858a891743040f343a3925a136c49c43a1828e122c16b4381866a17442eb8fb90ccd0db600c8a7286d31aac39080b3001e0e0210ac23304e245320fec359072e0db20f5c037019619fa045c257055a07fc30185930f2a1e4c3c68eb10dd21be47108ded04d24ab477782c706120e8c11c813d011505d63018257042a3bac1a78174825b00646e2412184ae486a063d19f05ea40ea052c3a106d1027601d8fdc80e704ec090407184be030c04e406f8e16191c3a48799097601b62b4864c808b0c3c08082ee80870ce412e8290807f3a347108e24806b00640288bc4803b00f41f0839f1ea9006e60c8277198d006600c8853003204b4404801b106a0c9c36988590bf23aac3ee401b8da6006442c85f9003607ac42f801d0f261d3419e8e07225620fa00ec0190da6216477a87dc8037006442986d3003221642a7801d109207ac42f812d101201bc038855105fe213430c9281091a0df43d8832d1e0a00fc3c9878d0c4a189c39c8e21003620d493b85d708ee3ef441f401b80de006c01a403f803204b4404832d003a212436988591de20a743ee401980de01c417f801903d623ac01f875911a900fe0f582f5025a20bc3c58802806b0cf484d82b522b20ba200ec043008a14e200cc043008a00d429c807100de0bfc3db8019007e00740968227104e232c2c7804110ee0c9c8d040418c3a0cf475c403f825a209c29b88cb1e0a1e5437491a70ff100d6096807100de0bfc3db8019104e153c3ac88cb1dd21fe200cc60100e201cc17a803f0a3e163c78287950f261e6475886f90e9a1a24020854f0ac618ac7dd85250a4618c42e981fd07420b1409f80a50b6a0d4c1ab8325233204b4037806d006a006406381e718363c6c02382750de5029678287990d1241043a0404185ea00fc037806d091a079c768403f8086011401f853905ea1234096882100de01b40f387c3065a33841a987131bee43cc19e8870807f04b401f8759104100fe300854f00de01cc01f84af0eb2010402288a508d2381c2698ff6807f180417a9213025a01bc036803f0032011406381e70f7614dc3e1832d19c633bc5f58eab183616d40528ce48f7701c403987590ac51ede36987b70eb223423dbc6d311ce0bd4096882b00e201bc17f878b0ff91eae15690f3216e0b0a3c5c12d00860a740ff8eb51a511d7615a82ee8e07180c7d946e38c221a5a1edc65519d10c6e2ce85be861b0ab480e41eb8dc60cbc18d81eb0c1a0a2e921829d0e3107ae429831b025a3ad4371829d065e09542d583db0c6a010c92487030c26239c31d81eb0b3a232c46d859304fe07fc28c828b10ee34ac69683bf061a162a381c6e3063649241ed92430f461ba48d388e703d6232a18dc3db0dc61ff402080450fba1fe430692430f421d346ef84a109460c6c3f446e3825a0f6c415923f025a0f6c4158321025a1f64096880f10123be438187bb0ccd0f6e3ac878b0dc604b41ed88090fb220843dd8dff0f2a3ac47dd854f0eba206c78c88151f7a209c8ae88228ebb04b43ec88091bfe1e4c3a6812d008201142708469104e1ae62508dde87b71e2c3ae86e307b61fc42d585951e0a1e346eb86b90f6e1fa235ccec70ff21eac306925e87b71e2c371859507b61ae430688ca8d7316ac84643db84aa16ac37186351e0a39c43ca83c11d62418c1ed8ded0d72210a3aec6e30b2a1efc76d87e310e2144c2d585950c6a09543248dfb0f2a20d475886e90eba07fc6f683db04d91efe31a812d10121f64410880f0f7637fc28982ad0f2647143b9478b8bfe18043c547bb825a183441347b78c2a4232371c6e30eb2222409688130b560cbc92d8f048f171d6442445378b36010c02285368dcf38846eb833520111ace12e833923750d2e9638f248173012405c420d878213647ab412d8082011403880730dc61e2c28f812d041a153c2b187e506962254359846909a62f4c0ff883a8d6701bc039889a86971b8c096807100e61e2c28f820d0ac6153c3db85fb069601bc02080450c0e1b9c3df888509a622ac306842f086a3da443f877b1c0d0836371812d0f161edc2fd834b0c1a01040229035111a154474287a10f761d3444a86291c0e181c2508f0d10fd04b6096820d0a9e1e2c3db85510f8a01bc020804500e611a435984af1f7a22e23e2c7b70f1608342a8854f025a40d427088b888db0124797420d825a0d2c3db860d0f161f147428667064a1f4421b86e70d66134c10688df0fea2f4c0ff884c841b01bc020804500e201cc75b84af041a11b23e8c325069622e43e5832b10d91f162fd87a10f761d3470387c50fda228421a88908f8b1eec21b86e711221ff23ddc5fb008201143d0879f0e9a3b243148f7d0942134c234431b8c0e3c32096c12d064a0ce43e8412d8f760c6c26a878b0f6e17ec1a5860d0a3e0104022807100e61f14096854f0ac6219c314862b09420bc445b8efb08d922de1a5860d0be646c2433c34b0f6e18343c5806f0082011403987830ef63ac47b48fbb085e) (ReplayFast.packedGroup 6 0x862223cbf91a1e0f8468b433f88560a9c05e83358afe170a106c56d067e13b4106844d09d62a9c794874b0c8e1d1439c8773150a0cd4223844f10da273412b8e2715ca19e425192bd18cd21b63a6886c889b134c275820d0ada0cfc22687570f2e22dc3438f6f1549113645b89a6867f138410684d309da15b456984eb152a165432687930e9a11342ef833f159a22f45638ad10bf222e245ec5ff256a2b4219fc4e1041a134c276856d15a613ac54a85950c9a1e4c3a68447089a179c2ef833f158e17fc33c8ad10946381c6d1854f0a4215241058d3a916f16548328f288ee73f3410684eb09da134c45b8773154e227c4f987fd1d3a250c7e189a6916f3f3410684ed09c22b4c4628a030ffa3a7426989571f8626ea3b9c56d1e521d143a68335041a13b43b98a4d10db1cdc57247738ada3ca43a48797041a134c6f18757139515b621a820d09c22ac42758a8f09da2b0421784d30ada1e347468f248adb10d43ab89b0866b0cd421a820d09d62a3c2708ab109da21d45604335841a13ac27684e10c222b44552887515c908362b6886d066a113421a842f0bbe13ac27084d3146228ec51388b7041a17fc2d38a41067e29122b6c86d066a13842768f0f086a17cc21784eb09a6180445e88b7152616547918fa90f261e341928dd70cc615b42d5877313fe0ab47d78a6c917b171c30a8aad116f37a48478875151522ae8fa88dc90db13b4275833515461384276842f066a21b43a48f25159d21b621a84ed0f4a2af427684e1159e13b430a8667064a198c2d58e850be610bc26988e915be28247d78a81247221644b3433f8ab214ca19ac4e109da0cfc275842f0be610d443684d3066a1e943438f6e866b18342698e850cc6199c2d58325115623045658a011f5e29bc19a885912a922ae30684a31ed24a72436c4d311622abc5468f250e921e94436927b1d0a0c942d58ab913f23ebc532923910b2253219fc60d09c210d42f984eb0bf222ac45b8a87114616546f1878d1bae0cfc52e9243065627d474186e7155621644a248b789a622da45cd2e91c0d21661128858916f17e430684a31ed90cfe19f894524be3f344fa433f82ce0cfc92189f4915717e4306842f211522968d2846a9143188c3108dee91370dec304846a912b032c8664019887a13c400c4891a2564844099488d9eca193a444c64f0cce3af43a48fc4910b0434235487f890a21de0e2814290e3072c3b348599ffa0e3406283450532097c12d8815006604ac398464f90b21e947e8864f1d022b7c4388ebd0b56214a327c7a51fa21e5c26b864e90b321b442c885f8b3a374242cc7a50cce185475e8fd11d021c2c804832101ea217c42c43058bae0c12436c4ed10d9193e33386150c9d21b63d28fcb0f4a3f4426987970c9f3a043338ebd0b8e15942d5864f10d921c63d28fca90db214c56f486794ea28647dd899690bf3adc53148598b562792429cabd1d6e2822411cf09219e48622aec435003102ee21580ba843f087c2ae923082930d54766877880333ef473f824504460e4431091f510461254934812f02921fc400c841c909b18dc94448498b4e3972421c32b1ca21e7c6fb8ec90c9620fe2e68dd480af06b407886a50d7a015c8704019803239620b7c01902dd20ee00c930a839f00640e744938032124a41ac019142d20be00c9190905700648a4482780323842411c0191ee9077e00c81de90430064947415f8032057a40dc0191f55111600c8444902b00648ee4813803246aa407c019237d202600c8e229007006486a44bf803212fa3fec0191eed1fe600c8f1686c300641b0476f80321dba3fac0191b95131e00c84c68fe3006474347ed803239a23f4c0191d211f9600c8e608fc7006471847dd803238b2019c0190065020600c80808fb330041338d368fa318f492647cb9fa6055c78f47c5985a06cc64147c38272047a245c1510915161e0268b2688bb0c9c22e438789de0e1a2b5c5870ad51efe3008eee82ef03640bb47bb8a3a4b72386c5ab0e1903e61cb80f880e30f4c03847b786721f2a115c22b22990c6e33b831a8f630d0c8e3478b89ee4b923acc0cb243d110615c84408e8306ec735467f8b3e41d22b9c6370ae515ae2c08f4e81e718dc07943818c063baa051d1ed19b1000e09d8002803b00f4883400587c245ec34e80a3000a003c00e43379d9237dc15690530ad60c0a185c615231d041617782e7020a46ca074c04f00aa106c074850507a2105a074c0e9009e01542bf8e051d8a0c2c3e787c10f720cdc3e98dd106421eb43da87b30656031a19bce551d0a1b4c3e3430b9d8a3814074804f00aa15fc1858887117e0cdc26d88c11ba20c8442287ef10de0cd4063433780ce0194010801f009e014419b88c1070219fa19bc60d00a6013c2ca85f91f520cdc19a881f1dae21ba185cec501d2013c02a857f06161d041c0806700ca079c33c8d228e83135426b8381112d186664981ad188d0e061908dd08617015421a80510e820e041e0830b00c61862185c1590616398a1c0c86502b248e41858f9f07011d0626a874310c91b4e30f91f48a9b0c842a240e981d21f5c02780550afe106c20b83bf078e0f4444f8505118a135436988f30a9a23bc6f1878d1d1a10d47318feb10f9153600c805500a6008400f802300a2176c2ef854d0936128447285f711de)) (q (ReplayFast.packedGroup 6 0x250e1e7894296d71674927452f849614ba3d8c4fb0f612da627f92d296cb18049764b5b9972099c5f5435f86be35620b2c32d02c92d5e5f782671979035e06980d683ef16240fb87f0926b24d42824b51a4ba105a5a7c05500661fa41ad846e960b2c1465b823519990a361468e3496830cbc19589da967f037c8904aab819e035461a4a07940e2aaa59ec3b506bb06e41ae84168a63237c298858a96732fe469183e31a2d2cde26d84d514012cd62ee85f10bde1fe2599cc2b195206b46404b31912e135446049b989aa26e2583c9f109ae27b230cc61919690a162088284927f2c1c4a084d7127d22de26b88b6965b31f40d98c2696570f1c75f4b2984ce32fa046c08d01592c9e1a78cce9647054c88e4b21838a1d9a58fc04d009231da58ac07f20892b5e0aa8b1484eb09c413a8c168c631fa458f44598bfa1dc422c462f8c5e171c31849a18a26145456b41ef83de083a103cf2d040e268258fc609258600ca58ed10b220605ea58dc7f1082d2c6651484d714412c5e19e8fde962b42fc257436380661fa41b14a9389ae136c5494b13a1360c8a588c04d0096011c618402d805200b2587c5a121452c0e1f28b0295732ae406a80d117e12c3601c803b006e2f9a02cccc519da336c62d82bf00b12c2601591ce805b00b40bd4b0789aa136c4aa49938b024ac21fdc3fb1326304c0d98c68960b08cc11c8cb8960745ec581800f807a1a4434e83e52212003c7aa4b038d3a413257fc09b006507c60f8820f0a3a17d257ec1eb0d4a408257dc235047a331202dc0d9028a016a57bcc35195a06b46434af58d4a446a3e2c7c51a192bce01c90c486bf09dc1af4af1a20602b2576c05301012bae2838d6095732fa40698cd4955730640658be88c4b18946114a739956298661681ad190518963128d0294ab396c8b642939e0a17fc805409784be025c1494a17873236aa3f9c2670fe501665fb80d100b1281e06680d117c1048e076812280b333146408bf70466099c02c80b893c709d41af49c3810a02824e0c13f026e31ea054c04d01511b362cf86cc937f44dc25749bd8eee3f9402e49b3875e450231fc63d0c7e1412351c39f06b21a8a1fec57b0b060ff2201d19d080603e235dcd41045a353a0fec6bb03f926ae30f849a93430dcc01942178bf20bd410b90f093270fec0d881af181d12266538489185102864f180a0930b26144c98c0907be300a4c9c3e107c636924c2cda1180a0f946db4977980e0f846d14005873e00124a2c7d91aa9250e27e838a920313547d648f184ae165c96b830291db05647468e211f2237721b6c15101ce0db2096c5f1025923ae1a78f1291cf13548a948e38b2e390246fc1ef0411236e2f085f308cd235e11e8039027a40da46ac13f0282313a1c1d14508060e0a297c52f22e64402468c52f0415232e08091b291231abc8444045a2be3f5415a83470c3a0b9c1778045028e2242319c6331f31231e1948e6302b24792185c2ad0c020c2a0a4c327029122f65fe83e11ae922e6028805305c920fe0298245010107c60f8820e8ebf1c0c3af8dec8fe714840b747638b02281a322c0ef01da31aa2e5c59910990d261e084d50971073e2b485cb0c8a12d20b7c16f136610dc0e7899302e6138452a416f839e264c0b78eb3138105be4c281cf13261d8c1a4832502de270c444879f0c0222f23e5c64f0e923c922b3c60d0d09155e2a7868486930d244e0816f1386155c4c985670656136c26b89a11366417c7734557869227043e5816f1386155c198832f120239144bb47cb89b6235426b89a11f0e26ca2abc557069205bc33c8d9c8aaf155c4df456782de270c19585670f3e37dc764883f1179159e0b788d11385155e2698349138205bc4e1860d0bf2155c4c98843238a0cac2d385ab0ace403c4de8977055646c22abc5f902de270c7e6855712ee1e7c19788bc869348fc1908993039f05bc46589c282df073c33b898502de25dc1a48901065a270459088bd0e260d4c17a89be8693140c1a4909b132505be1a4899302de48bc4d9416f8692264c907834913263f540ab82b50ec61fcc4e0816f130a2c843e5849f077e29fc4d0476389ae13544e08dd313410d260e7876313664a7c1a489008ec722e43b181ce917326fc45c89010a0213ec4d589b30c22128c4c282ad0bfa0bd439b877d0ef61bdc39582c521b23b7a45cc1cf06930d2433b89c08cdf40ec79d43498652231a0e7c1cf0f02264a0e7c8d713821dfc4bb861d0ce20d2448089bf0cde073c4d984f3135622e46fb90f3130922e6308877d1171235e3bf8977064e231e4df85f9117a1c4c46348d589ae10dc4d948bd9bee3b2445e864a8cdf187433748d384b20ccc18348cb8656232c468cfd1137d232e3d38689065626fc463c98511870bd41a948bd89b6135c4d089b31dce41440ab8b3b132522e639b89848f1f0ab418147738a1a1e3c32647638cee27044df84d70bf2192c3c6803f242a24020e7c77310da26841e084d50ec6398c4c98321039d1dce3b989a110db19dc76a477389aa1d8c79241cf8fe6073c2188f1113551d8e746874f1ede26ac27e90948e4f060c66e457f8bea119c1b280068aaf1fcc2ab8901087e0cec4d5908f136615b627c84448aaf3edc74289770f6e26f20bac2ad02e911363c6864c843314fc2ab87630e4e1b641c18015802a) (ReplayFast.packedGroup 6 0x1954589867882232f74085c7f9021604440cb85bb175504463fc81110217042c0cb819503221fe40c185211d26432c1fe80e503ce08742db842d800e0d9428b842d16c62a5c5ca410b969613b43fc819b0316042c5b38b8482170fcc0854b858af616f23fcc7f903222d2c0cd87f989da042c2f285ef0be217ac2ee8b85030606542908b9b224a1fe25c2cb4b021617942f785f10bd615ec2ee8b9b033a062c3fc840d0b862d9e2c285f1222a4c6210ec07d04390936126900496632cc426b84db110d2c962f785dd000e0d947564af987fa001c1b28b85164a2d9c57c8b6317762e52290c5e50bd6148259ac18f022914860e481c5166910b60038b670a422ea218ec00706ca145c28c831d08592bc60708af08fe72e14003851715f22d9c3f98ba8968f2d5406a8b4696df17942f5805316de0b5459a4cf78752461a5cdc57b17352d065a089f3064e296a67ad06d0e1d33b683f834f197d339e11d8fa28c7f18fc6734b9b890a2e6a626c7e908d51aee62686ba99d3104c24d4ce79da614125cdcb9b2225337e2c584050b85111622282e899b710145ce4cd99b26363c2838d8c8e1f171438785c2995f30e464481ad195d312e3038c4b25dd285e1d383a5142d335e31182ea93570e444d54cd5a42e118490c4ccd851e12ea415c43521ea20ac24c40a9846202a25b8c62316e1100e2018d5e8de31b7437844039aba30d46ad84031959331e2c085c2998b46042e14cbf8a0e339a65ec49b0372119a62ac5432665314e21a846e9897045471c447f890e11fa4e0c9c118a604ec62548d591aa315265ccd811ad2189c6c24c5599ce04f462a4bd597da2f546674cb7886e11aa5e5c0a3179641fa65ac5250caa33ea1edc3db19bd32ce0ff859304d932a630682f5055a0cac8389038994f37646464ca580d2019c17f88b885170cbc1454bb38c062eca651ce0707e21df42b4927c972304ac8a8433386662e4493b4ca18fea47e22b9c4310ae5107602780550839327e85f87e2909b14542d4884c872700c41c94c9d8c2e18445704b8d8c4249642a4838d1719325e14e825504d132361978ee4990b1d5c7ed8fc91345320642c80f48bab3cb453c455b84b20ccc2ea43898ab60e22636c5f90c512cee306861514c5216631091f510b101be8e2832b00de2cec7218c6c98ff16ac4214c7d9b9203d263dc60d1fc51166156845898f304b47a04c778bfa41aa63ad2171bde49fa299c6090a6531b618291d68b47168c6364885885e221416248d38666234a24fc601093d31b61bc8609214511168de82ee83c305e40f084448aff17942bf4c6b9e0a19242cb816e8c671804319438987124962634c25d05512bf67b9876a91a73f8c6fc88d2808f011c57e4c678fe20d8a632ce4b082d303e6078d0898b722e45b84c5393823152626c22f047234fa624c0cb185908661188218987f0ad461f4c0b9816314a1fec00706ca0ff261fc7fd063d12fe25f84ce98630924172457f8bba17c42f7857e985708e411d8d6c985309241044c1f9476128c516498f932e128c4c74c0b981606c46264c1b983e306a612cd05194606c461245b3880e16cc8b34c27884e445c76e4c2383e60a041324c218b021702014d1c90052462a60fcc9d03623382593ccf1164e337a60ac0db0b620a12596cb2d1a0d304e6dd8c9308ea36ba607cca7035e31fa604d0a711be465a4dcd27113720802603c5e708cd30162d2920097e3141c5f84c0399b233542838cd697fb341468385071a052fde1ce8da697df345469085071a35163e2cb858e97d3183484b862a97cf419c76e85c097c3289c2a88a248d2b144c31c82ad0d2a37b2292c5251a3d2f7e218888c97832f0467c4bd584ce32ea39bd00d0e6d2f365e68d2297a7165c9644bd19bee3b244784bcf886e24d42654bcd9a3a141c68b4bcb8a0e2f268dc8d048a4b149468c4bc78b5e038e0719174978b3ca43a4864e9787164c706867e978333dc2838cf4977f31946b882bf1a712e5e2138b971e0d2ef61978efd248508b611d8233045a349a5ddc2bf04ce25fa051c0a319d12ee62d190a29603001c1f283df16012a5e8578a96843b15ec10e85bc976f0ca40634bb5868a0b925d9c7a10df21e8c75881ff058f37b494682c69763183419582ad24d6377a5d7d19f174737e47e84ba1856a2e84174415582aa379a5d0c155218242fc3f1875c973b16bc2c54b37991e325c29f8c8495ff19e46924101805a2c240808afe960f2cdc5834b9b877a0ee42e04b999b4a1c7c6d74b97a2ce105a5c8c64722c12e3e027805508352e36111803297170cc46844b899b5e370c6a4406d89ae01b2486c32b065e24325abcb5719a12e1e905850e839f19340e7864a80db47141958889258e1e7c25a8ec900d92e0e2cf923496ff0c9c93b4b7d865615c46fc888896f71e7c444458f8b1e05ba045c79501164b2a5a9c71f16a510b621688c896f3054c3b345e18bc24c8a5bbc5e105cd0e0e1cc838296eb2dd45bb81af036230425bbcc15036631b25bacc3f191a06b46594b7386b20e5c1c24777984231dc0d68ca086d31ddc1b486c296532fc45948cd496e32054174483b87f6103420590f4800b034c00241058be604120e3c1c7107520d612d88349643051459042938b1e0a4a0f5c04703d52db61979054851b02541464123826e048a58bc61d162d))))) (q (q (q (ReplayFast.packedGroup 6 0x12b424c48cd99c62fac1f08ce49193141c6de48918656224454584cb0c2a2a8c333879f1bee3b2447889a2912322443cf8df7144e15c44d1489186563af474085ab153a3adc4f74885863e06046fe477998c232243bc91ea801b1a9436c800d0161024e0d9809321fd220e17d83528dd7165c77a86eb04d122068d38f010e050c16710815906520c14476482782f2328240dc32b1035200e2ac8549214e455a3f2d25900aa2e32335c3212509132e75987e5100607ec2658a270c2a128c7e887a10f3e1ce43a68df712fe095c3b5830302ae175c2e6847908ee381c316811b06fa153c17892590a9e200c4bf81fb09da18543308a2517c2169c29f8a230cd6393c4e890a7176a247449a8f3d1e722882401c4cb03f6185430384ed1006206e5d884a10ae9200e30a89a31ee615c22bac2ad0b9e1be42fe82f5110a15d23f9cde103f51f9626581fb0c2a199c3d0874d0fe6283a265c1fb065e0cc426587e48fe7378452b47e58656283c198892d0cc22d0452b8de10ef6375c7428c808fa3302485382472475132e1908e95241e243a0fdc7f3151a132c54787e503f6123449e41fb943e180419e87d1133a07ec4f584b7865a3aaa0fdca1f133a37fc3cb86870f1a3a344408fcd1faa01140ab818702e606040c290a7150e135c285850d096e2fd462b8cc1074a034c219813f03f61a4a3f2c7e5091a24f41a383230fa1132e50f87f3151a18042658a4f055a0cac8c6860d15151fe626b875489971fcc5468a1f133a37fc3c68dd70996200c49e87f9133a37fc3c68dd71f9a27ac1978c7b1515200e2cb860123463c0c4f587b715111fe644181671faa3a744f587f5065e222454344cb8cc2220c26984d7150e10dc0b987f509963a7449a47f3943e1fcc9518a8e8fe71fcc7598a4e8fe72a2c1958baf13391f964f58a8d151617e452783271d5626723e8c7e503561f423f2c329065a293c8af89ea8fa333c45458a1f05ea122c6b4479d886a0ff238fc559250d1b6e21888ec8d5f18047f08dfe8d2b47dc07a4275874a0e641cf8d611aba356c4508448803709d400d465f827603b4813421d8bf2421210dc21d0435196e3339009167518fe4f98a2b1536469c4d3438b8fe20e2c01945f58b2e16544cf45f1a54e261a003c007199917be0038cda8bd7001c31f45e5800e337a23fc00708fd16ce00385b28bbb001c60a45c5800e1e722dfc007172d038e00380e28b17001c5ce4585800e2f1a080c00702010a1600382848a63001c2984097800e025a2c1c007112115fe00391748743001c1d044bb800e12ea2bdc00714fd0b5e00382d68ab7001c3e84555800e459a2a9c007104d15060038f1080bf001c02f451d800e206a28dc0071d85026e003809a8a33001c9144517800e4612280c007229d138e0039170811f001c04742d3800e0b4a263c0070d5d12fe0038e3a8927001c7df43ef800e0fba224c007089111360038fea885b001c5c0441b800e131a07ec00701f9102e0038e388803001c2c543fd800e17d21f9c5970b2a269a1f3c00721050cce2c085bc863b169c2a8854085ef183c17c85550c5508763338fb71fa2087210dc21b0ccd00fe01f844c85c340d407a421d8c2a27da10dc60d0c2a252a10cc00705c1081e45c8b70840316ac2ad41c78b560cca0a7cc650835045625f8eca8223309c2e2410b8c061a5205ac069016904162f3810481bb138c60240b5840e393a053c605161d009e1ce8218800f17742bd8583000e0d940858027016a0454053818f02fa063432f8e7d08022cc205ac027021615ec2ee814f0216009c08881530b0a147428d80b5022a04640be818d00663c2c82b40b58216037408880270bca15ec2de85c116f2045436d80b50cf1053e59a865e81bb009c053810b000e04540c680dd07ca2c2c58040dd8216001c1b285830af604440138115031a10040c785dd0cbe124c997824b07e6029c98e8200814f009c0858115031e2e92013c00706ca145c28c851d004e01a402980550436196c5ae83e71191020e23992e0804f042c0038365004e4b3c06e87e4804f2d2c003821d01062bbc1f2811102160454053802708e62b9c2058b5281070444085821d01060454053802708e6124c2bd85dd0332197c0a785170a32136c26a8acf038e2b2a0a7c0070e3e2e7c8188ba6814f0874041810b022a04440a7854f000e0d9428b857b014e2c042e08de7219642d454b8b48814f042c18e811481072d7404185b516bd020e088810b022a053c10e80070a2e146428e851b16ba2d541f99321077a4cbc41f839f07be2d1c882822904962d145a48b43009604640198083063a2bbc960800f014e0bdc4d1431d83322d2a10ec10b16b1071e2a88ac4822317ac2bf810b89da042c08885ef0bca0874035903f25be071c29c85010cf1071e085821b00aa014c2bd81c70b7d0876592811189da04420e3c5170a3a405c18e411182162d7c08885e50be2445475041118436015402885e50bde145c28c92df25c2233445788a7115215445ed410b8216064410e410b821608742168111032e060c0e390cb07fa2eaa0e3ce9316de071c86888028223042c10e800706ca17bc2ee83f31d59042e085842d0222154c3f94111821610b410e85170a3a42ac08885b521322be2216c19504390ff62dd83fd085914868fe82ee843b2d2c085c1110216) (q (ReplayFast.packedGroup 6 0xbd439a40978656176432387a71fa23a044b040278c76181c00d840b0902167432c92d10a8210d40138325069a001c16c87bb057204a420f8405084e16ec2f78585012e094c82c84a10342116c1b18063170e1762094c0e91635009e00d8483090a1674013848b02aa44f441d85c0804f006c2408485004e449482c8417079e0f4c10340278c76006c242859d0a820fec25d828d05c9006e303859d0cb2217c70192d10a8210d431d8f8f031e09d40288491091e0e8410c84c7025212fc0cc87bb24321fc400d831306be009c538435f86be009e194802686bf296c5418a1d09aa0dfa189c331004d0b2e3b289008037009c00d84170aaa028c6768c02803710342dd8297121a006c48c402797fa16ec2da8bc91a1634046708ccb0c4e009a13ac85f25a2181c7c78199243204642ce843513563d6431d86230f760ff414482cb0386048c1b9807104ea39dc17290e52009025604a84ba859b037c0f342cb886a32f2160c2890aa509d618981f5069a01c401941fd8c1a206a0e1c63b0b3a14720ddc2cb059a303a092d2bf0c91048e304803306e64b12088c5db180d02de0d585388107020c61b806700d20bfa050c51f03fa043a041c0511822020c05b811101423032088c0b70106014c0288c33045e304409c82f100aa310c033806500d221041728623086a126c415845b08ae3104623839702222f8c58180d1189221c402b4111831a30b205bc02300d202dc1048c2e816f0afc6068c3b031e30b2041c05118220154621847501063112059c1cb0a7102867f38122812708bc2364085874a0504347407b834a118c0cf4057810a015c66e8093038601ec57b80d9016d024e66e835f18be33740e1807b010a32b46b38af701b2015c6aa8197224235946b0903d0d6e103434f912f1abd02166b387271aca024c66e81c3190e015c812818102fa05fc62f8bfb026e043c35b869f016630d404280cb22a6028488483d9128a356c297821106e60442059ccdd00ae1c9c6b29125081a35842838d5e812709d466e407b99ba070c643807b1ac204ec13a80b318be359c16084751aba06ec6b28093195a05fc2098bfb06d20492049ccdd0386321c03d8d61027609d40598c5f021e1ac435282c108ea35746b3841301250b060598c5f19ba01ec6b081c30cbe321a059ccdd00ae052c16080b286d333740e18c8708ea10246ae42c199ba06446b28aeb00f701ec6b281bb943e337203dccdd02a6015c82b81bb19ba015c03d8d5f07c60b0480f8c348583337402b91248377355466e81c3190e353c09c8cdd02a6015c0c7819320ae449462f8bfb04ea04966af891d186902ce82b8d5e80f72fec06f8e2a80af33740d581c3190e015c35486c121b620fc62f40578356070c6438d67039206fc65681cb1ab2015c03d8d3f016635840a98c3504ee11cc8708aab221a357a059cc3504ee04ec23a90071aba1b0c35590e1155610246af407b80a601ec41780b304de015c0e18c871ace06fc65680f1039230d40d581251ac204ec23a8d5d075a357c555900121c104966b381cb039202cc1dc83af16a102ce0298d67039635640e48c35037e32b403d80b31ac20b04113853d024a0ee41da83af03750b060598d6100a6015c23981c3190e359c0df8cad01e2072461a804900f606ac01881e903da34bc01d822314d63574417808907720ed46af8d5b233a0d6479941bb9aba357c6ad8359070502ce6b381bf195a070c64380f1035604ec05986c3023d02ce02b81c3190e11d46ae8d67037e32b40e481ab0d56024e61a840920062aac6af405d876231542a1839280af359c0df8cad0356070c64380f100ae3584039805d1abe072461a86c30d56022455580b280bb359c0e58d59039230d402e809300a606ea049c093024b01ec41740938356070c6438d67037e32b407880571ac201cc361872107660eb46ad80f91ab9017627f8d6680af070c6438d67037e32b407881cb1ab2072461a807b035612840a986910126107c073808115da34fc14b8277102e015c092850f0d6222e474486c50ea60bc4155880d0dc21be402e822b0581024e0d58d67037e0724348807b0126015441740939ace07246af8aab0386321c0df8c3503563574201839906d2024a348c3b9076a0ebc20141bb9a7e0a5c13b881680f733741af8d6700f633740dd8cad0386321c07886910d861aac0e48c35019643ea348c1c3190e06ac3e141bb837633721afc99d17f506ee0df8d6680f7353c03d8cdc8127116c62f407b80ee01fc03d87e31a7e09240d58093037605fc0de8181186a2fec4a2835e812701dc03f807b0fc634fc6568d55031e064c62f8bfb010e359c0e18c870392072c61a8d590196024a13ac1c3190e03c4076893d1959070e41f8c5f007205145c9805b05ba30d44cf81c32652415c06480df05a2357c5fd8d4f027a274465681831aca0b7c16d91550d761a7413a869093a3051402d899f03864ca482b8d5f186a037c5fd89eb0d3a274250fc1971aa927ae41f8c5f133e0b446a7813d22f127468aa8d55032e35924cfc05b186a267c0e28d66933f35640a281e720ae037c6af8bfb133e32b40d88d55032e35941f1901e933f06046aa483f831e35521ddc3bb107d26760c98d54927b05f462f491da0564552487c57f0b3640ca176c0ed05da0afc86148f184a21f72476c1290c46) (ReplayFast.packedGroup 6 0x1e7c73788c1064a019c0278051166221c43ad8df11162055c27f8a730fa50d061928ec5009e015420b83d10682013c02a841707a23b141928fd10bf2053c2a7860d0f421d3431583430f3e3b2497887e68687395417a8844868322fc4498e551d0a199c30588aa863309d447043139bfe025a183cf7d11690a2674286670c2a22a2053c0a70c860a2433c42fd856a3a82175c7051d0a1fe443742d98a0e4ada144c305171d072e3e787b91e3a1f02074c4350511029e5c782fd014e19e40338065009e0144035866d0a06079c3e984fd095e22c425192b8814f2e3c762867709da03a491f832100d2008c104859d0c760bac0538ff516d6153c6528065003e02b40e581d3034213fc086832506261404155834505b217f4183887d22de20ca183c60d060d0c4e192801f0046182c1a2826508020efc18983078bfa0bd4342877d0ef637dc37b8dd70cb60b14156887c85d713b4012806b06f601a403382ff01d2014c028830711b604441754313909e218c41e88391bca1f82183c06700d613fc25743058cda329217ec8e905fa09d446e42fd8cee23bc2ce8e850f3e37dc6f987fb012e0c842b8887885b3218c41c81c710190b06275889e851f39fc282427580aa014c7fe427380aa013c0288776840f013c02883fb14e64454244420582e649ba018caa3157a3ca4567402b804a00ac017803104ca070a100c4a31e5213543a28e8d0e721d3c334901083e310d4229849883770cdc3be8de0825b3ef408b854f094218ba094c78f05f9040e26b857281fb0f448934097812e03f452485790b9103f607e8a19020628ec0948927025a055c38284c9149504b607e8a19020628ec0968a4b0dce1e3477382a5144d04b60818a3b012e3872094c103147605a409492a1144e3f243c68dd71c4204b452584fb24dd04b607e929b143104a60818a3b09b604a2081c0970206292c096921d124d04b607e8a1902430564182878d1f82135c71441038206275432180fd1432025c1958743124e0d141918d8681fb025c2bc885701fa275424e8a4b0ce61d843b4841b0a320c8430d8a3b149228c41e388b7144d03f607e8eb302422922094d2a1144d0486525810396da261a07ec781012f261c0818a1901fa28ec0908a27012e292c33b8a4909b222dc5188e8f124e3f0c81789d4812f04b404b923f1491025e0908a270252040c50c80fd1476395404b4129825a04a2090c1bb0242292c096c10314320c8475241218376040c50c80fd1476215c33b8a490b2e135c0f887950f1a1ba47468121124e3a3c1a18167146220843ad89d50aee0a7413591990a06027c63a41218af2215c7e1812113aa09741a0812d1b9a0c7a0ddc103143203f451d857910ae06ec52586771492135c10089271f8631e44ea4201820628641a18167063217a490841f181fa28ec33b8a4909ae1d5a0ddc66120f219e2094c1031d2a2862090c57910ae0cb44ea80451faa1464110816b0fd9040e07e8a3b02523aa40818a49024204a407e8a3b0e86249c4c3832b04ae06ec3cf8df7060e12cc0f885931e9a29020f8c2012482275442c8a4483770cac07e8a3b0afa3a1475d866682b71c243d190088253040c52480fd147604a4513867714960cac444864f0f3e1d246fb8f250bae41844c341298206292433b81031492261c12b84ef01fa28ec428885514964b1c19588890f461e7c75886e91bee1dac181815b02ba175c2e682b1096a15a41df83c30d02486421386d7013e09b41358233053619fc10241218cee292a081c0fd1476135c090892702b238a40814121891a2652081ce250e923e2207ec0fd099219e207ec6771496215c0af8a190656139c21b898707a238142678a3102ae185457e4097924e3edc74289d50f6e291200ac39d0a7e00541c2409581b20394215807700f21c3c1c88334811f188c0038829086a18ec30383fd05721eec2a082ab000e4b7c701808f0b4202545688a6d038e27fc0388122812b18ec2a084350c0e0ff41558e03012a28fc4908a130c1a0cc4333879f1bee04844c140958a82380c04a80fd12ad02562a086071c06001c30682831262025419584a109da15d2047c007212a188c047923f000e380c21a86070c760ff424a90f5012e0ad425084ad05ae025431d83fd020612fc0f8812900b6063c3b3829702ca355c5df8d45187a09cc4e9412997162b4451f80fd93762edc5384095812a24c204bc435043243d2047d23f09da023a04ac953124220a45d88956811f023c02a80071c06181c31d8c531eb2063c2508487136611fc07e83212496025404b895712a62ec449040978c0e10d431d87bb000e1224607834d051e070a04ac93114da284c0dd82f519d5023e1ad83ab037243241ad8055086a181c31d855301564862013c6230581006e2fe8f82800f13b42a084350c0e18ec968859d0cb2006c2058481004e023c1a680070f760ae40388dc90252109c2f790590b0a094c0d0845b014e319c0aa80970fad023e2a092d10c76181c00d840b0902009c2ce8659086a1eec15c8ca50fe21474129820704ca023c04a84170b6a41647de81a108b6029c0aa809712322424495827f12bd081e2ce863b040e01c60478070840f0aac303859d086a18ec3dd82b9194a372428e812318ce094c1b28155012e25a4484892b23821d7c4af4155923624dc07a88f91266))) (q (q (ReplayFast.packedGroup 6 0x19e4012806900ce0bfc029805100c62ed419d8811107221e430682f51779018e00987b30f6a1f3c19c87af24921eb2023c601055a18348c6402789ae136c4228ee710790096033804f00a206ac82b8a728043009401084d3004e011c0318ec510ca167426a886f20ee181c0c28cb6808f3acc013c021004a3b14598817310f6136c432402582ae004c19580250c8e1e9c0238e1b00260cac740802300d208243308003004e16d442788dd0fee393c8d490d6808f004c0ab80470026055c382404786561ffc3b586470f4e3a0418c40259e761dac3f04021804a059c0b4802102ae004c023806510de1c14460406580ca21ec175827501e90196195806f17be13fc4584047804200940e9804709da1674001806700d20bfc05185bb0b910096012802102ae004c330806700ca014c034806b01062c743e0828f0f8e3a143cf87551cde1f4c25c83210c0e0f047bd87b88107055c00981730f6a0cac04186470f4e3f443e740838ed61eb2023c06700ca4472012c06700ca06ac0f381ab0042004c3308055009e014401284c102e62cb4192834d1b92004c001841f0a1a1d3c2788dd70511009601080250356004c330800300a60a3c20f8e090b4e143476288bb10e6223a012c331002500860108d251a3e004c33084ed0cf1008605b806700ca00840c180251b3606f40f3402580420604009802502ce0c94330805500a60cbc1fa82f6804b0cbc19587af22be1ed2010c0130cc200840128325065e0702012c021004a1f0468f84c308390096010815700ce0194034806b09622c74012818b061e366a012c013111a17447d0923f0fa500860ab801300aa01448db816902ce0c94010806310de125c5ef886a804346dc0b481571a3e13b40098021064a23041a2881f11a6171c2e98f5c804301bc192888d068a1c3441640138042004c001802511ca009e02a80530b6a152a012c02111de004c00186790b5e16d401180690c0e201c10488630a6a0bd439a88d880430bf40098021060a4852010c021060a49e2010c67700aa013c012878b00ce01940f38e9b0042007c0bd82070fa61f1c3da87b30f9e1f043de85370bf23f6c30782ad0205009630d80e88027004c013848d0006109c02a804f0f163b3c01284d3083e386c0358e9b00d2158c0718067095e01540298047117622fc2518d46808f01ac74d80690ac6038c027808300aa014c02880a7008e2cdc07984a30396224c04988ce81c73a6c027808300aa014c02888b111521ef445388a303f62cdc049c1ad1f19011e033806500d201ac02385090ea239bc76480931e520c1c4604093912e3df444540479162228c53d81fa804f000c7678067221a009402a804f0f16000c213859b1c363a6c2468ecf09a618f4041841f068216e42a7805701c617940538253004e22c445181fb115e29ec2ca92e710ea17e42538de309521df43ca862b0e5e213411c804707d5009e30b8027118222fc443859509460872013c04f0106014401388971126128c0498c9081c7000c0128055009e1e2c213859b068216e402b8ecf0c7a0b0407183430fb21f9c3f787eb04021fea1a1c1971a490d062cd8ff50583008c034820881e722c425188e8814f22ec44788e111523c7446e402580aa013c3c58ecf004a000c20f84271c36225c45888c11662009e3418f28804b3b3c762802503f6123426d8340804b000c0338473004e443401240938a121d447378a7b215206b43dc402788e6000c033910d0006019c02a8051004e323c6488c950126320a013c4d70c86009c23a8dbd09ee3b14598402780aa01446d684a31b62009c7a540938a06415a013c0b70f9e13ec45f402580aa01446094013814e23141a188f309ae024c5ec8003083e007c01280130c1203cc45984350582128401342c189ae015453d889f06f22e62079c003014e23141a188f30126135c02a8daf00a2324c20f847514f63b1444f401389ae019c03588ef002622cc25791e2802701a403580130da6158a009c05500a6004c5c488e48127218c1a188f30c02024c05388c501e6000c20f84eb0a66227c1b28a551e4503ce05388c5068623cc300809301e6239426b8003003e00942a785b911de183c275820d0c12227c2ca83f1043a22cc25085e3004d03ce02a80530ab2152a049c0a70686000c16088f3118a135c46c8f7d0f1a3a343c9874d0f2a1cbc28987a9009e020c20f805500a60144034806b078245b41f58f2906ce032c4598e7f11de23942b1860f0aa218ac59b80f31a9604e40494343814e23141a184ed004601a47a988070412218c46c81ff1a790d0e26a8ed5113d029e0538003084e227c79c84f909b613841a0c00300ce415c69142fd8c3a0cf417e40038006329217bc833065620420e0c06700ca01a403587d50f5e07043b1851b06561ed212ac2551099029e70d88f280070d04053806700aa013c028806b171e3b1420b8335077e0f441a1835f1d3613f443884af1e96019c03584af009e020c02a805103f622bc45188a90bf24b9c68e8d170efa320c68880cf05ee000a1afcec500ce0194027805100d201ac477889f118a17e478e84d910e23c84459878d09fe3a343ea8a6109710d0e0278055066a2e3c70d806700aa014403588f309fa21c42578f4b11610d06053804f064a01545c78ec5082e0cd41df83d11c360d044748fd10c1a) (ReplayFast.packedGroup 6 0x363400ac40d1875002e69b82431a8609446cb807f00c6015c01d822902fa06346588c01128a0344597869d0daa080c6c484650016322c22d8cf71b1d002e5d6835e80133634600815101ca1c8c0048d9711e2002c1b48d8a80131c8c39086ab0dbe363460080d300c6002469b823706c6012c6c78c6321d2322c168817d1b0e32c404380a51b120eac6c5914518762ba423982d5002a350a052c69f226100266008d8d00c602941268008814b1c8c6c68c0100c6362c05283b506d336241f0914a859f0dac6c940a59b1602941268c62814b363c6c68c0101a600dc09f80a91a860b3c6c380a507c6364c1b4836b830632c21b4c6ab228a4abc61d4367a23630ea052c69f1b1a034c8968cb103063362004c72301a6318c1ca83af0756363c6c4813f07c20dbc052851f0012438c10582311a85012e39180d300c60e541b18d8f027e43a404e8c8b00960b546a14363872a0ebc1da8d8b1b120d641f0836a86c314a485540d781ae40a21afc45105ad0d3645080908687128423442259fe21b1c23a8b72805700ac97840bf844a372413a8299071e02fc04043418d0a3d1c6f14319a0ba174c1c04269869e09a2187c3c3078a19ea186c33d02f60f9a183c6072496014217ecd510cda354a0edc3c70a35049e3bf8677024e474c27e92d903b6297426d81db14c6378c3c68e8d1d2e10cc2eb88750f321a243cb86870f261d3443485950a1614342118a1105ea1a141ab8b65047643e20edc4c9116e136c53684a31eb6378a093c4c914de2a0426a87751ef2299205dcde30f2e1a1c26d8f6e803300644ee89e50c22066418389e9139e37843bd8dd70cce3a1419282fd01ea0f4427c8389043e02ec059802502d2049c0ed4307833225bc30e830713ce19dc9124307803227744f284a30c2217e477a87930e9a0c3c31641cf8bf241f477a419993ca00644ee89df139e37843be8e6f1d923ca44ed812d13ce16942e4867713ca277c00c89dd139e37843be8e6f1d9204b44f38f2913b61694277863b0ef61cac808837d1bae27a474280f5084e138c7f483cd04c904b626b81ce80571bbc9534019805627a400c92a313cd00ae00c89e708e627942ce8307061a128421a86071ba24bbc233812d13c206644e7896f0056335417a873520ce47a2096c9e50032279c18384350c1a48f407a8e850f461e8475886f90e9a04b2186c9e50c1a0c344f0923d01ea3a143d0874d1bbe273a186c01913ce2794303860d0c76188c21a83fd139e0aac6ef82f50efa1bdc381896e860f006427689e6825b181c4f289cf12de17f46ef82f50d0a12842a78e9908ce04341b282c91bda07e472789e0803310d418689df060e3b043c9874d003227a44f2830f1e8a04b407a430d803227a48408325061a1e643448353061f279417a89ce861b27946f184e513b50c1e00c89e913c20c1c3cb868725c6128421a86090c3618f489584fd0432126200cc9e50bf2183400c89df211610bc18789e1061a1e8472a874d20e6276a187c9cf13ca183400c89df08e63b043c9878d0e9a375c742855723d10c36742923d01e900664f2860d0bf210f400c87a10f3e1d347648de313b613747b18f0513c1006600c92ea860f135c183430b89d6208a183c75712dd0c16198832b126d0bf60b2890c81f703ec0d2423f847e30c217bd0c105d7094401a42c18a0a123c20b428f828a415a144c6770efd09f619686e484eb04c4398427386520d4c19b8712843b4a0c6f042079c0e3fcc7424201874a0ea46d441c7855a071a0fbc4d70bf2328a0efcf291e863782091d01f04f9000e00181228387000c0e141d98006209a0e9c0030715072e001836c8383000c62641bd8006319a0bdc003187d045600181148203000c080415f800607da079c00306c503a6001863081c7000c2b6400b8006002a05bc003106902ce001882e814f000c2a940938006077a047c00302bd020e001851c8103000c40a406f8006204a036c003084901ae001913e80d3000c404406780061ff2030c00300c10196001836080c7000c3b7405580061fd2029c0030fe1013e00187ec808f000c3f44033800638da013c00300650096001808080432fc45f9401fa15212e41e081fa802712942854003804e019c001801f20ae009401080130cc2011c276804f00a3001c49a404f89da004c010804f00a212243e087b30f5a3a1468f879f09aa37dc3dc857120f20c843da404789ce12c40098661011e2f3a013c0670006007c82b8275004a00840098661009e01443e38489004e12c4273808f1269009e00986610047001c282401f804a09d400f8013246603d4652884f068a0ab40e38824803f009c01292330042498c1a28025009e008402881d90b3a18ec001801f004610141328400804f00949198ca501660c9400985a7004a004c00184e9084e009c009864f0d0e000c20f805500a2382428784d50942125c2654027908a22fc654886e804b004c012827511c2184c0138ca510b60d1419d882d061a21ea013c025000609d4470806720ae1f4c010800300a6013c0288a7304e616d4599853f18de305c0d68c98804b004c01086610006019c034867905fe0094652832500c6009c3d980470f9d009e009805300a22ed40328097004e20343068c7e80cb004c02a830b066e1e7c7e888af00da392445f4063994a000c01080130cc2)) (q (ReplayFast.packedGroup 6 0x5423a8d8b002236346ca83a50016318c09b803900922eb435b8e3d001235bc176822f047208f469b8d431aaa365c0f68c5506c2103c14084008013003464580490016318c01c8137001e363c0088d8d074a1adc71e82290d621af400a84751b16365466c8cff0012015c11d8d970076436a00ac00f1b1e004466c8cff007a30ec0068c8b0016318c07680150d621af403981ad06d50046006800f1b1e322c0258d8b08ea002c631801119fe039c076813700921a4c0128d890e5203e2008c00f1b1e0e6c008404b8812365201ec03d1b2900961d98024807b003c6c7803d074a10346c6403d801e10346c68cff19b207240c180d919620654600804b007a002c631800d191602e4012c22900c60544012404b81b2475201ec00d1916002c63181371b120f8406b403b82a20034645800b18c603b409b81cb07623634209806d187630040d6891d059d00560068c8b001649d2007cd95002a36340068c8b0016318c0768137007600f467f874102fe30ec600891d001d00f667f8cb1007600546c6815300960034645800b18c603b409b8049035606b40d78c3b1b0e433c43881771802104c02b8d6f01a6362c11c92b2807709bc01e803b19fd012e0058c63001a4364645403b80760034645800b18c603b409b91351876012c0d581bf19621a84870404b8016318c0068c8b16f2448402b80df053e270c600403d807600546c6800d1916002c63180ed026e012434983950732362c240903f19fd00ee67f80151b1a03240679121039230ea004c1950011005601d8cb1002a33fc0068c8b0016318c0768137021e1ac4352803d032a300403f8366807b00ec00581a3007a416200ac00d191606b400a8d94807b054c1dc800d1916002c63181ab137d00ee6ca8cff01ce2c8a01bc00b137a318a005ccff01de33fc01b8d8d01ce052c88c800a802300ec6ca400b99fe00440068c8b01e200dc6c680e71b2a00f46c783b90016047a01ec0371b1a00346458ff1007710246c5401199fe1afc34d80111b1e116c22b8d891b260634600808700764422008c011007a30ea01dc03b1b2900f601b807f1b19004667f803d0196004201ec089001a322c09d86c30d561afc0788cff006e3634073814b00924384137804b1aaa01a46cb90e91a6e091c01283b3075a36246c5803d06b20894054867d0a7a350c0f4822680970034645813b0d5633fc01b8d8d01ce052c87e8d430776365c1d4823b034e004201bccff027232c401b80c901b230ec0258d8f001a322c09d9164809704e46588cff006e036406f8c011876107c0068c8b08b6115c4c2904a806f33fc0c88d9319fe00dc61d8139196200346459147002100de035800d191604e465880f1083e012c67f81911b2636540e4818d08b630046c483f7130a021c069839f226207ec34c869b0d9200dc0b084b10cba24fa01bccff031a300401b814b001a322c024811d035e1a346c3822910e205dc0128057077a30aa035ccff0322107c66c404b99fe05f46ca800d191632c4078806b009636242398cff029602c40c68c01010e04f40d580a0827b364c6c7800d191601cc35f869b00764422058c19119fd01ae0258d8919fe115c6c98d950902362c0be818d1962300404383e50076080c884404b88b636540258c011b1e11cc67f80b100d603bc67f800d191604ec07880730d7e1a6c0c8840d1b2630ec47386ca827305f467f40b199fe02c4077c17d196102c60d58cff0296003464580a1835a448c61d406b99fe064466c406182fe32c2025c18d19fd00360068d9480230634600400f8306364a006ccff038a05140068d6f001e21fc8768c6301d604f47708d8b009a00446c6839900c2012c59f8c0080c335bc11782351a86429c69b404b81a61a4a008c4852219003e67f81c5001e004460080d3051e3632008ccff032a33640e2828e801f363c67f800f180206340088cb118c603bc0068d6f0282012c6c5804d07361a4c11c823500c6355469b8d8901423992025c011196203bc67f80df001a35bc0a08145082604e416e8693045208f43ee8d96801f00346b78d8f028200446588cff028a07140078d8b091e04e48ac887701d6318c2048d8d01ae0f846c4804b00c61a4a007c00d1ade363c0a0839b006e01340308e3d0d6e00446588cff028a07148148c6302860644239800e80c300446588087001a35bc67f8145047208f40318d551b2e08dc0348d8c801f364c6c7839b009a027c01b8d6f0282161c0078fcf0d3a33646c49251219a039c2dc806104962512008ccff038a07440c1828f19b1003616a8d4305a2361c1218c3b002232c40d8808904ee33fc0e2823101621aa436e822b05ba2eb41d081eb1802063463180ef00d6365c00686b1207a450c6c789b31b1508c60668e931aa901ae63181cb04a201ac6c68d8f019e43e2115ccff028a08c48878d9683d709dc0d887590d521b741158d37212630a429681e91b2e08c43964011848630ec16e8cff028a14440e8817d02fe123c16a8d8f18c630046c58d43027e0e6c89c80cb03d61a4c36c80110e59090e02d8cfe846f1a8c6c440639ade08d40318d3684071a7438d914a82730e94052c4091b19002e09a8139026e00946b78c630492002a03fc40d1b2900a6123802911be0fba031cd6f045e08f46a188d11b2d012e02682dd0826362a01dc0d30196) (ReplayFast.packedGroup 6 0x128c09d87448073013c289803b1d66031c08e82f5001617f401c8a5b13361b8c440873501d100e602785130076031c08e800b0bfa00e403189a70dc601c44d840638072013c289803b09da031c08e82f5001604440ba81ff0e061d7c08082570a9e1bec3748cb302a207ec031863e82a30f942a490a7198234c40f281e3193d00e6063811d0c0e13b401d804f00720bd44e38aa102ea1c0c98184d50a9e1bf414d86871f164a4201cc51305ea17f430785511e8a1cd401c87830efa269c2188eb10dee16444d88f51058a0d940868c52809f00ec75980c7023a0bd400585fd02de29e454d9193140a013c4d086e301262ad2027c859140900ee27780c7023a0bd4759804f0c1604dc0a8899b02de18843118513138e26c42a88431094600ea0a8c0c7023a044431086231342040455a41118c160bd4381875f0dfe0d943c386b9022104de1568621133629e439a80f4809f3acc30380c7023a0bd431d804f0556174c15683fd133629e421a873520ba299c07a854f1bc24aec2a3404f9d66031c08e82f50016013c4cd8a790a26220439a810101d3006407a806314cd013e063811d0c6e17f402780e9136205bc6f0861108624992074c04f018e047417a800b026e0d943af80e9156a040442c89a0826f13bc36641018c6e17f430884310e6d013e303863b086a0ff421a85a50b92181c27782f50c761eec15c804f070e0d941b880a7079a162c12f80e9241a25ea074d1930ebe2812063c68b001502d62658a5a814313543418f24806f0dc41c3400f997e003a011c6070c7616845878373014a009a005d2a30015003e1ed8cee80173acc09b800b2386242449d82ad241a031c48c8325247e003c0508607016a03a401181011a4a00dc32985b50b7640d44b2873512be393c87290a711be0a42080d1c3227a391c81a824912ca393c39a895e81d304dc005890912760ab491f80a1016a13b412b91c302ae0614016830918521c1c37c874d0e0637844af894f1c9e44f497740b589da181c8e1843700a205c40b6818508de32dc1b2913d1c8e1d7c05a895e814304dc005893b241a246448480c7064a48fc007893b241a24648e18cef0ca2195432980a100a205c40b681850b8a2d3c0748dc912be1cd44b240a18c7602840c28101189e436463840a1860e33aa007c63b0916063c0c081970c0e003c028846b00463e5c5bc912520b211043dd82e3014104ee4cd82f50df21d3409d8ddf0c5e0d942e9854f0e06175209ec1590271002e17a8137027a002c5db813902b226ea005c13d247e13b430382f5026e18ec53881510b42002c2828307030a017c2f48c4a801713b40a98d1f001613547008a5a82a713b47a9923f0916064c6bb84d514b60de48948e1e8017347c67584d5217e4304124803300163e1452d415193360bd453c81ff0e6a03d42ce81510046054c1089093204a33aa0a9cd330916330a0a8d23f09da181c31d8181030a017c016861f2086083c2828ad718b104f691f84ed0c0e0bd409b843700a2055c0b8816d030a32dc23784a106ca04e44cd813b0e2a0d5c1a9829d02ca16742e28b4f01d2458c39a8a788277266c392874d1bda377c53c860b0c1e1c7c07a4139865219ba09bc2f5055e3acc09d813705ea32a4924860d0bfa006409e91ff01ea169c742813917d21e8c1ab854f0e5e0a6c70f8f2d252224b41b2841f09aa0f042cc83e8827732a409b92490c1a3acc00c813b027b24cc0aa91f720b904ee09b924919523acc49884e700321834302854523fe03d42d3927b0f421d346f08ddf125e128470181851f1d04e6306879b0e2104de6548eb311f104760778eb314da29a408e92a314e1047617a860d1322492439a905d0d2a0662077c11d01de09fc0ba854f026e27fc81a8289159203e45684137823a03bc0ba854f04fe07fc2c991db0aa232a414d831b23b2280a077c11d06022b0c07782f5232627f409b919f0e0e1d346f08aa924062ebc563413785ea464c4fe832b05122b1a08ec9b7254632a44dd410f86560cbc0cc40ef92a203bc51b40f1865603c2083c8f703fa23e207cc32b03a903c6198891a81df29a45618bb702dd01be2f982b7020e01ba076c127003100d601a82ee81af027c659400789fe001a043c2530c76035c04389a281af094c31d825714ae021e2d2808680e70f0403940cb86622222064c31f030e0c5a060c5ad080102fe4e5829d141502e62c4826304c203ca031c06304ea372412d825f0572203a058c4350ab5014626f8051222102a606280c104c9029612f85170529028602581d281374c5498d8aa6811318f42004087878e100203fc6211ece11da039ce630eca3ed2038c4ff0ab901b65048fcd150101ae191800880d3256c17a892280c70d1405f40618bf637aa025c09b00e101261cd8200807b10d4476403b8c72116201cc63918ed00de65a8d24804b195c2f0401581b60a12008c5310421003e2ef85ed0be6179c21a858305d100362ed8b7680170924723400999fe003c6c7800d1916002c6ca84751b1600242098c3a8013003c6c7800d1916002c23a8d8b1b2a002406780a4801700240068c8b0016004461d80cb035a01846004011801606ac0078d95002206542068cd8802300245d68c0101a603446c685b31aa9002e0068037191500260068c8b0016318c0768137021e003c6c7800d1916)))) (q (q (q (ReplayFast.packedGroup 6 0x38fc135901f04f101664c58a1d10c22174251805912561b6c388874f0ef60d54441850f1c0e0a84673401d803a004408e8e1b002219dc51f401d8b4200742e4867700222b4200ec5a10b9219dc0058011147d0006000801d00fe021c008866b14d9021e239866b1e9a132c04b8f290e921e94080407f803a01fc04b86150656199c3cf8e6f08623c946fb8301010e1e3a03fc6150656199c3cf8df7003a025c2b88011136d00760008473003a3d34265401d8cc20044759801d08623c941e084d50e923d5c32785a706560164640810e803b3acc251800b0c0a1854008898314261664195825702b6199c37487a10f3e1e9439c874d1bee1a1c18185d70b9a11dc314837d0a9e49647278e0f147207e420f8de504da0f74284400181de025c25186151d6600e4008807f0862007400084771e4a0df43a480b50c9d01fe2518615007200445098983146e0cac12b86670f421e7c39c874d1bee381c03083030a9e28e42eb807e807317342fd816f142a0cac12b901b0ccd00060778eb3012e1854008801d00024a9c3a187a112fa28543a6828b1c0e00e40cc401d8e561cf43bd864f003a381a000c43109461854008901108f211ec1be80b50cce193c3d187a10f4e1a1c758874d0d12381c316888305f2027428780d5000102d6195810f003a081c63e409d8e32199a00ec32b016a043a000c39d003a000408f86c31c7a02743ed8527108d00060008fa281df185431a8011020e0ab419585cf0cce1e7c6fb857102de0ffc21880ee820f041c008811d08623c943a487a51d660402083c473099613bc759800b14ea265c08087a31d6237b41b286cc8203002c30a8f712486212449b8c8113c903c64d6800b13010376508800b14c5033e50e800b1505033655f800b146902d601c8a14811f295c4488aa480a324ac00589688023132434580510d16023c008805980b203c449583291439016600580b480233ce4262816d02e2055c1e884e71c0a1a2c047863b0c0e48fc0c08185030e2294237846b095e128458a90f715ae04d406e80cd083e00442138e1b0b6a16ec8ab80970202033c02c87e525ed04064be898b020e1b9c3a7850e81bb181c27384c5247e0614237836502ae3814047800b01ba26b44e589970c2a3dcc79d40dd801605b40b88157011e0374541876b08ba1c245058eb10b3a37b42e2800315b50376005816d02e2055c1e884e71c0a1a2c04780dd1676199c3d1828b1d6200642ce8ded0b8a000c53a40dd801618ec0ad876b1d62191c6f6859d0f4e100410d866704b618540018ab2819b025c250923f030e037430381570d16139c047810112fa262c4bf81070fb617c43ef86e71c2e1e94388874f055e1b441aa850f05f206d406684210de5040604b84a1247e061c06e8185030205b40b8815709ce3814345808f019e28ac4958a1d08ba1dac59c89d90e16194c2e286d1000606d40578b3c819f132c7e8879f0f4a37dc34386d10ed6284441b891b055e3dbc28781b505f20f8c067842115e62f92074c6790c3619d2063c55d12c102d6182896906620ca454140b39bee3b245bf85cd0c95018e8af8912809f187c38f400f8c4a2ff416c8b2c80174a8c0078ca9001e1834005863b009e3acc30384ed00c61e849218e85014b320400c406385ea17f437c874d1bbe12844c78f8f0076043415582c4809f003c924860d001648cc00c804f00724172027c00b001e48cc924801905ea17f40278be90b4e3202027c00b018e003c91992490032153c81a80f51d0a1e843a68de1009e024c52e404f801648cc00782f5206a03d474287a10e9a37843cf8e6f0df217f4027809314bd013e303863b1c9e387c0fc82c30bae0aac792803b016900e62a7855105c100ce0ff87250df20b1a011c5150b4e172a007c039018e19ac007804f05ea002c2fe8de10066393c70f81f9214e008c52d82c314e2266c53385990df6473407a825501260062011c0391c9e07e430282f5001617f431d87ab004625ec4d88345026200ec11f8f36806716842e484ed0a9e15642da855f0ac218ac31780b30c1e128429284ff1575008e12b803909da002c7278e1f0a6607e41bb906f0dea38848cf8309064a055c01181310fa227ea011d0a7047e0b9410480b3218200cc82781a0801f00e433580390efa1bdc02780e920de07e472782f50bfa0b140868df721e61684063800b0c76003c4dd8a0304ae17248d68345061216dc0ab80a50046011c5c8400f80721df437b804f01d2018c08083790016013c37b8063007241bc0fc8e4f076e134c7a98561016616d42db82f50bfa0b140868df70c7604448cf82570612055c0d0890f2026430419281d703ba41fc00784851b7d044626a89a6820300e43be86f7009e03a483781f91c9e0bd42fe82c5021a37dc87980630016044472785a112f617248d683450b6e04040b180228223467c12b83250612055c080c3b70b4218ec27685c906f216dc2b080b301460684860890e81d31df437b806306ca1e0c39780390b420bd4063800b0bfa29c44cd82c303f2393c1db84ed0b920de42db8a5b0ac20f042cc84d501660fb404f92f280c700e417a85fd09ea4822027c2ad055600e430280c70c763acc538803b14ce077c7a68a5a8077188c3ce403985ea031c31d811d0c0e3acc01d80390bae0aac156813707fa296c21a8a671e4a) (ReplayFast.packedGroup 6 0x1e346eb8abf2532074e7ea89f683a33b2473781551e0a04b45598aad1c160a940fd41cb82aa072c04b41c9812e07243c681cb9bfe26b20e4cabf1bae3a1455b8859253227da0e1c609100501267378ec90259007650b801d009236ca0d8cc9b19a206c460c41bf998e3a2c19940a581ca0aa41278333110901ce0df8a5b00e6295c30685f9038624b4052908d0b2e2632052c1bf14b616ac2d380a4838b18343c987a11ed643c20e1c1bf14b601cc52b802b131906fe52b81bf05ea283a0dfc1bf03f6295c25180730c2217e4316877d1d924bc44c641bf94ae06fc528807309ae44ac19280730bf2283c17a9222837f13cc840832514ae10f431e807324aa283c17a83530e263b247ed8f0509a6294c22180a78c12029a029ca3f1376014c0dac0c5034506b612b859704d21efa029c1ad0f261be43ca86e9036a280c8d38053158d06d651f89bb035a1e543748a3f137606b43c986f90f6e2b3402980c7158e45ac56840539376031c2cd8ad105ea4bc43c987990e9a1a240da805314060a741a8832d12ae10fc55886110d0a153c8bb40538b36146c7ea91ad02d6014a0dac9bb018e2b4497887930e9a0bd42cb860103f2429c16182c90556174c08686851bbe153c25081b5192e280c7e6833920860b9a0dad0a71376031c56892f10f321a2417a824911be3a744ab81b523e6280a0dac51b1dae101c0be85bc835f07fc12b919f11d61efa0d6cdff018d069e03f8061013a3ba401c41a382fa00220ccc18d05ea2a4c0ad419589ae1992074c6090895000600080e880db00040364031800200c20c8c0011371063e0008b068137000404d418d80022c620c3c00110a505fe00083a282fb000433c417780022b720bac001140105c600089d682db00044a64165800227e20b1c001122d05860008ad882bb00044e4415b80022a8a0aac0011579054e000896682a3000454041498002299209dc001143504de0008ace826b00044aa4131800229ba08fc001155d0476000896a822b000449c41118002258a085c00115bd041e0008a088203000457240f980022832078c001158103be0008a8481bb000457140cf80022a9a066c0011399031e0008ad2818b000419140bf8002293205ac001125102ae0008a328153000451e409f8002262204ec00113e1021e000894080ff0004514407380022962035c001153d018600089a480bf00044d740598002241a02ac0011331014600089c4809f00044ae403980022a6201bc00114ed00ce02a82bb022a0c7c1ea83d7057a009a011cd831afe141c6c0401d874e0ea45fb40118002371c57f400b800201aa003cd351aa2099c5ff40039b8223246dc4001a546000400180f10006001c008801d0016025c3a18905038e024c4bc400b8c76002c306860700760aac3a1901d11ee024c4b6401d80063acc4cb800b12f900460018011136e002c4c140078006262c00589ca8007000400392a300c2033421a84ed0c0e18ec00e8e1b00761eec15c82ab0386014c00180331456008c2a78fbd25ed00ce2ce843509da181c31d8037084e0f340534023802228fc12b830109aa01cc02884ff012602a420c89d90b6a16ec14e8d62800718ec303803b05560ae421a87bb0b3a004451f804f1e9a000c5238a2b009616644ec8b7f04aa1c2200ec00b019a10d427686070c7600745528037243202ac053401d80c20334276800b003a0f0426a88c700a2002c04980bf0292282a003c001000e3acc01980dd00461e8c742929901ea3adc00c402380663ac400586611d6613b400e80dd086a1674303863b00761eec15c82ab0106094c01c804f1e9a03d4011808e807329d402c8bb325d5001e0008eb30066037421a859d0c0e004431d80970c1a021c03f92a705161e8c3d080190b1a1d3401d86230f760ae40258eb700be000c07a800700720c7450a40879d6610d45b480f51d0a1e9c3448093191a0062019c66109da181c008863b04ae0cac019801d001628b401d8ba30bb100ce19582570cc23acc27686070e86021c0058571055a03e40e38b7d0e0e191c26a87a7011e15f4333856f0ba2171c6ed8157013a10d4019809f060e031a04fc4351e9a2da456a409d92962adc42c89f6810f0cac0ad86e91d62095c27686070c76025c7e8879f1bee0c0c2ec85d70b9a0d2c01d84cb1e9a109c1e39219145e027c5e1407f9d66246a02cca63240a219a00ec011155a025c568811d0a9a29b407c804f159100060008059254601fc30185130b3a002c00e843109da37cc19089cb15060ab413f81751416153c81a8c9d02161a5c1b286cd154901fe005807f25462a94951800b1e9a2b6a03fc00b00fe4a8c4e5407fa546002c03f86210e3e2b6a03fc01d1e5216643a586470e8e13541e0859d001611cc03f860515c20954505920f1506231c8cf8969064a03143e88e1b1c9e14ec2da85b71bde2d4203fc00b15b5018675980ce806f0f2421c803680b3025c02c8001003a4a5c2768607249628aa02ccf4d000201649518a4280b3025c28983d90002007421886370c22128c2fd886d131621744308eb3143a01640d580610f061df43bd8eb11cde1dc439582b3056211dc1be807f23be452c1ac871d0cf60c3c0ae84bc80ff153c92c92f680c3095c2c985fb094601847038a470a9e18849188547206a084c1be89d920220a74193873b0dd2)) (q (ReplayFast.packedGroup 6 0x25a052c48d0346038c0be8147064a059c0d582b51d3a10fc66381bf01b602940708dbf179a32ac0cd813e828f038c0be82b506763a7466380a51a19038e19d81d703c6051c04b860102f2038c4ff417983ae423c21f808a828f075c0f1817d0bf2051c0bc81e112ea423c21f8972828f075c20f85970ee6075c26984d709b6051c95489ec83c7075c0db897b13b24bc43c9874d1bc210fc4fd41d7820e078c0ba87b101f205c421f816503ae0c9407141e383c6123407c41e382e2041c21f81650cc205f40ef809d03bb13ac29141d78c22199c3d0874d1bc1075618f831703023492094c3c7025106960c681a48253167c2df412189ae0482042c6231c29004e11c87730a16004c7b783a501aa02143808128819705cc06541238246418a094c2390252095c12c86f2839b10ec8a841c58862184417782e702360bc423c87850e2d06ce3068615011503be0778fd501f1036e0df80db198d069603f84d50151067e32090131c9a0a9c2d8857e82f317e427f8973211e13e44ba414d952604dc26a815a828f05e4019411d917a35ca084c43f0015039e14e818e81a3039c0e24055957210345034011802233c459380d100ea01548528dfd185216048af864117da333c6398bd51d2a04242168c1c80ab33c459380d1029a01d403e801118e63144004805517aa00d430e817c80ab015486c40d1964e2fb4667819f19e2333c5f680d1164e42fc86082ff0fc608a41248cc9197609c410a86f1054501560d58054821306cc4f1405580de0164194805480a3035c08e401199e2333c593801117da051c0288109033f099c65d824905fd04264f18c1d039a01ee037805880a32d3403d819f034a113c16b4011835600445f68b4d028e0e8416a85db1992443c85f82ff19fa04242a3824919e632ec29f826700de014201ad0a704923cdc01a41c581ca0364662416f838a075404b89cb02023e943c68e8d04ba05bc56882b51faa0ce47e680c902ae48647198aa483ab05bc56884d7020107160b78ad10202135c5058101139606dc7e18968836f05bc568810109ae272c04b87570f2a1ba47228e9d087e282c130808b234e22dc56d85a3154905be0b980fc825b016492480b481af054c264812d02da04d431e80d6825b13f4096811502a6474c0b1920d016904b626481350c7a07440b6815301af02d402c81df1bc2021c3c184eb084e138c59586e92432094c06b804e824301245bd40ed92221edc4a440cb89c22f3a037c1c5003e01bc0be80cb02e6002a065c4e124de380c49a4091830a11a200fc01f038a03b426b812100921d443cf850b0196266c3208091065a25ec7ea825d02ae262c24f84e3134d0246400880509ae01243a8850d074a0244344835306aa08e40a080d51c7a262c39f82f5095622dc39940ed838a007c02980ed0f3e3b24782816f1e9a17d40c8864c81db0cc47e889b680871e643d38df4803f03b40e2804309ae048402487510a16263c02180490ea2007a048c74b0f3204b200fc0ed038a010c26b850d083e187431e801f078e138c2cf851904c2168c2c7816f0c9a17fc3ca87991d621a240ea84eb132619fc82385b70ad648ac048401f8086135c19e82b5190a1e343cc8e8d0d9e1a2400f81571faa0c7c0db832d12e622dc4b841b78b120d4c1aa82f105362c5c0208c210236017435681b683ab19c42e183251cd903b607681d189fa426a076c043038a135c09081d1065a03b403980c503aa13ac6b5848b19f10746021812109ae25f40ea92211f35071648285f903ae23ec0e888fd038a2424021863d0b3e135c0fb864b0a9e0f1c213879317061ce42aa8e672021075e0e888fd038a242445b804283a307442c7859511f60714484863d086a18241bc87bb177107460e28909120a010c26b864d0f321a240e888c311ed07460e28bd7121107160e281e511f6075c0e888ff09b207740f189030c26210c97a88f883cb3d340eb41e3a47a07120eec5a7247a240a0ebc1c50b1e07742d585a711ea3adc48141d18cc2074447d81d709e248b20eed15b1209075e48481c591fa24140e2874d1bc223da0e8c9090b2a09ec3c68dd703462414306924311ea48bc06240438086074430e81d7064a46ba0ebc1d300de23e447b81d711fa06ec48241d783a601bc47c843d09e6494c79588f511ee23ec193923683ab25f417a899680df074c06284f700de13847938d9109b62632037c4f723a6187431e8329086e1384937815700de0ff42fb86090b1e31ac7af878d055a38848f0896c83a705cc270833d006507469138043891a26dc47f863d13060bd4139899103a20d4c1ab832d053625d4359804304ba3f544da822102d645ac0b7859b010507462fc87150e261d347648de118d64bd44d4418d89b6063209fcc5d17f230b468e813f20522bd43584109891e456401781088397329c94c41ad9bfe1e543c9878d0dd21be471081ad233d072619b879f20123a9c6fa415585961e22045c08b02aa26b40e58abf0392298c47189f717a6169c8ff8ab6811705545598f050392298c4d688ad0116025a0e5c1cb091a252a0e5c1c914c605542648121155907260aa81cb155a135c0e889f70392252c7e189ac8393055424681c883a309740e58aad02aa190404b84e303f647c424f41cb82e6074c0e587b112960cb44d68ee503a21c4a0e5c1730396) (ReplayFast.packedGroup 6 0x61404182230041003e12282b50002177c03281ed04460614010853b0892003c1d080a3034a06440c782f5065a0a746a6402197ce42c4234401d8c7a00b42f7866d056a0c7c8ca808909fa17042cd801d00f236fc017843906f6024200ec66d056a00b418f863d0bde46540c08089011a015430e82b509fa11c42e0859b041605ac0c28b0d00ba2e8458b89c108d242fc0dc80e3003a09bc5f78c03163e08ec37992f3165200841f18fa280bb43b44658bca805b19b404482b509fa1874023863d0b02098412e8067005e15fc02085c1085210242a3844522260a3c0a18011005a0682020c5b5008100be03c8075218236fc58b8143026600bc7c9404184ba18742b583b100ba0104175875c811313f430e863d078e109c271859f0af613ac366921906ea433c20b8791043e02242e0805d00820bdc3ae4089a08e31a201bc13102a20524251929700e64a4c1e384eb084e138c7a683cd0d9a00dc1b885fb010207142808449051a07cc61181c1082e03a42e040878f02002a03dc4eb2551011e023922480d305d4906813680c707fc01c405984b20552023c4c902f900b623483b32086141433885ef062202640168b09008e226a028d04308d2395c1ad8f94801b176c290800c809f3914052403b88c204640de4025818a33ea00bd0a725e500060008017004a025c027807b01c21e5437487b70c4224548d381c312b50006027807b01c21e54374802500a2016400087b70c4200ec48c91a700c500ee02780e10f261d3492485670a9e3ef401d40638386257a02cc04f00f603843c68dd700a224ac3069243121600943db8e8512490146027807b004a187407087930f2a1ba40288059000214f4031912b01da469c0e1894680c70cf40124059804a074448f4051804a18743a68739009e04fc3088de10e2e128c1788b17067a046c8d78edf1241009601289371236013c028854f00c60164497821d03ee24cc705893080b3009402c893b123624dc17a804f086a01a47ed87930e9a18bc34284a10c1e045c07a406380a2153c01280591276246c49b804f00e616541a082170c22183c250892f01ea10d408b4051804a016449d891b126e0bd4027813f00c61e4c37c874d1bc224bc028893322d6499a034c04f09a6135c1e5893080c7009449b804f1e0a3f6c4998e1f02fd016633081b4808b135c7b7402580f6009418081b4804b187402780e10f1a38843c986f90f2a1ba4012810d008a000415681af038601a4357404584ae0164031912b0089018e02780e10f321a2448583271dc9016602780e10f321a24192834700b1009602780e10f321a243c68e2104ae009419283470f1e0166772890a804b013c070878d1c421e4c3a686f90f2a1ba409f8257004a44ac0228001035e40d48ff854f12b6381c4a34045809e187433a80e10f261d343ca86e9027e165c04b891f1c0e153c81a89250aa2248c2cd80b70c12383c2028088804b013c01280e10f1a38843c9874d0e72165c895804f027e00ec19390f30ef2049404b891f0236175c2e98f9c8077242c48a8de11221009618080c4802f025c000c00112c2009401d84fd002d00ee027807b1bfe1e34710909b126e479c8cf4025809e01ec6ff878d1bae009200bc08b0c2e1454027807b1bfe1e346eb8017004b3a144b44017809e01ec6ff878d1c4218042cb8017126e095c156863303c6040c217815709a2254a00bc04f00f637fc18087cd0f921e34746804f0c02074c4a984d70206005c854400180020bd4027807b1bfe1e4c3a686010e2e2524022864105ea013c03d8dff0f261be43ca86e91d62180497a89590e0607fc6f691a70556174c164836500c6244c01d81cf021a0ce40128342808b0bd4027807b1bfe1e3471087930e9a180407a919f0ae20c944b2871722562522000c07b0002002c0278dff0f261d3430786850a9e0bd40e7916b0f1a388437c860102fa128c022805112662f5c8cf4051a2ee18240fc80b105560b0a022c04f125e251c09681ac8003013c03d8dff0f261d3430786850a9e0bd40e7916b0f2a1ba42cb80010946251c2cd917703f2429c64b82b51222097402283390bd605f40ea4001809e01ec6ff916b0f1a375c00084fd1d0a4bd44af400185ea013c03d8dff0f321a24000848b213605f469240019af24104000404f80a2054c306808701fa035c92181630f6e044402c80b505ea1cd402740d780a2054c30680d701fa3944195811481fb02d407e816300a2076c0a940fd816a016407e81150f6e04443d18eb1010e054c8ae804fa5ea013a096c1f922ed03f605a81530f4e1a24028832b1185035e04380510b56169c0b18eb70221021e028815302da021c2d585a702c604448ff9035009e153c2fd81bf0f421d34703408782da035c043805102a6183409681570cc61e7c73780fd1e5204d206bc05102a6183433187a10e7204b40ab8ee7026a05b40a980d70a0a40441be927e825b06fc0968051022a1e7c6fb81e083c70ab418441e186561dac03d412d81ae032c0b681bf025a014408885a70f3e39bc06b81350eda427426983c1010e05e42828822825b01443db8163025a054a0edd24900b106fe02881530c1a06fc08a8e850cc604442d587b702c506fe02892a502a505e62cf81da828f148c005413f8bf2180404b40e386ba3cd41bd40e1a5e20c4a06dc2fb05e6))) (q (q (ReplayFast.packedGroup 6 0x26c05986ed0246269a010c005002e27cc00280170126008454a81690046134c2664023800a005c55281fb1fb61e4c3a68de1145500860028017154a024c01081fa800b1234002402180921d4402240178056008401180010cc205f47ea83391f9a1edc0b9802d0f1a375c19880171d02367426b8a908057008c000801700de00ac5b689ee8047008419d8022805b005c09f802c804700bc0108e45014a008c921402f802e00840b3879f1d9204fc0108017005a192c2698032805b005c77a81910c95009e1988000804b0cbc05240238c2a10fc0fd402180e60cac00b80730392025c7e8879f17a225fa00ece450015005e3308017003a00041988021013a457c3db83391faa48bc0358dcd0332491a010c1cb00c1007603f801d00e63914030809d2492056a00ec6610602005e047807f195201ca009c0010f8a349421382c0802305f4000842709c60f1c160831514e5003e2458d78801b0cc40904005800e005c30e8047001e19c4009801f0cea03843c9874d011200147ea915f1f9a060400e8023029a063426d87f2800b18740238013003e000433a813f096e02240c7861d008e003c3388013003e165c33a80010ee61d5c3cb86870a160e9425087990d121e54374841f1f860ad431e800d002206740cd818b1f4e065c18682530c12117c95581ef004230845ab8041218223545828005069e2d6a002c26b000a334a010c13f00020a6c2db85dd0dd60d5c57d8c0b01b60afc4058af2801b18743388675001a37f45e08a7d0059003630e86710cea02240108023003a0032011c2b50c3a19d401680a30192430485f803525e5008615a861d0cea29f40c0802d063d004e30e8047001e000400f802100460ca40ca8bd100261c4c1e384271e9a13ac2cf8ee506aa0fe44fe829b06ca0a4c2a78b82804700647e184b709ae17e453640218c7a1874023800f0ce200f4010812700e60f1c21384eb0b3e0fe48e88371010211240628bc109160b340a28c5a8043000400f8329032a03140708cf10f1a3e5c7108d81233e307a00bc007068e0cf4007861d008e007c1928001002601ec336830a8027004c0c7814d0bf212da009c021190a005c3c68e210b2e2f4438987511f860d541a9881913ea207400940218b2e00fc00bcfc30031003e27e912b067a005a003c087001e0c040008329004a19b40118007081a03146788183051e32ba003c0230c7a00943368021007a003c1808001065200bc27e80070b1202dc12d80c5041e34d401385b70bba47246118417069a386477b8038804f19b46bf825b0b1218f401e84fd18420bf411980d5004e0a5c2258416804f104c01d8d7d19e231840268f970306016c32290f91b01001e01e800106520c0401382950522104405e90a7018202b40628cf1000e3e5c2458cb902b9009e01e830104de0004194829b0b6e16c42ee91c9018a100414c8bff1afe30e46c283cf081e08840699021004e00ec6be86a90d4e03ac63086b511ae1a6c089813903522252011c63d004a19b4010803d001e0c040008329005e18740238037004500f6061804b04be16c414a40378cda18f42f785bb0b0a02dc12d80c5041e360c00381908047003c1808001065200943368021005e13f430e8047004602dc12d8037018a083c6bd8d831afe34d40d2819107be018a011c301018a008c80991c90529008e0008329060203ec7cb8022806f19b431e8589016e03140f781b91b06105c0c890130bba001a017c61d0c7a109c27184eb04be1b341b88081018a11240114021804a19b4000800f0652187431e80210b3e138c213830109d60f3406282650d9a008c0fa84488043009427e800f0c3a011c00080210156025c054929700fd00968e9800f0c3a011c1858001004202a40b8815908ba027a010c021027a01a2010c2ad06520bd409b810700b2056a00bc025007a157421a863d204a415c3b381e7128601e406c841923060f4c0538562801f1874023863d001e19d484d91d302620544185807309aa4a5c0a4813b05ea005c68f848b1aed005e01e8435002e33ac82b82cd023a117c10c81f0802f10d416982d108aa1262007c61d008e18f427e866d006e0224007815b026e022c018814d08621d1c0508eb10dd200bc00b802102f6019c00e9194805f057430e802f0926025c2458609162e058428891a71faa041a017c17b00ce06048ca401782ba0ad4336802100ce04147d380c9002d00860ae815b0c3a124c04b860902c237b48d383e100da041c0cf8bf4801f19b404482b509fa187431e8001001e3e9c7d785810b12098413180670926182422a846308be07bc008818b032e067401780212182010421685c1184a0fec0d88a0708120b5411680f3162203ac25384a90d26302a010c1ef00022f2402a840d1842153c0d3802105ea233202ac1b118360d3c17a8b57013d00be00085dd239630946f38c1b05ea008625180aa8023187415a8fa700ce124c22f826304c23ebc7ec818308e206240b580110172009c1c6884a801f19b404482b509fa1874007800d08e20074120831718d2019c017400d856a0c347ea817b001a00bc915401d8b620ad430e847104820c4431e816b010608848e58fc705fe2c5a007c66d01120ad427e861d008e18f40169195063e11c400e82b5063e06042f785ad0182091425d83cf052a003c249860902d6) (ReplayFast.packedGroup 5 0x1240158d991a3a409400480790856039406c80df1b6a33d4783835d12ee001a004c1e72652052c004819703264864028402b809211f42408485006244846868b610252011402b800b067200ac020844c808b002c19c82871ff20ad466b403180f201dc03a842b067e002c3208129000e00c4686844d008a2bc47f78447029e14ac59e404580ae00ac020c4551a4500c65bc9125066900966de80251a49008e0848031008200860108d9f00260d1419d8023029100c6013804109fe0084009811f0c9e1d240558039000e1f2c26a85d111121e843a68ddf006101060138013003a009c2398041000e0f1c21380130c2a199c3d087390e9a0114218847706fa018403d40459db2153c0548685026d010601380130c2a00845e280a90cce1e843a68de1026d00860138013003b0074010403f9642123c02d8334804f4b6c94f8027001500f696a8e568077004c74286671f6e3f440858615030d004e02e8013001500e694f84eb078e109c36692a91db20dc442c913b00c100de27f80848027004c01d92f500b2011401b82f50632153c2a88fbd0079004e01b807f00b20114032803b007e00e4180801300020204020806d02f21edc0ab8007007a0f048ae90692139020617a827c8027011474f8167009e3ba42a78551007a004c3f2407f808a3d340038065007200fc0ef803680cb0814270817303b20192039c05d082901c626a8006802704ac08c81cc800b00140094011800a0042036c00501dd01ae00281b680d300140b74053800a014a033c00505810196002893480c700141064061800a4a5202ec00502f90166002817680ab0014418404d800a27ea025c005146901260028504808f00144ec4045800a0402020c00501f100fe00280f0807b001406e403b800a033201cc005018d00de00280be806b00144d84033800a2ad2017c0050345009e00280ca80430084013402d9f92390c74b402b81ce0642012c0d12241008e0b281c701550086012810e8033029400c40179f9a3f548af81811a45001e0108017019e001c0108017091a033a010c02100e6008c0b98fd5000a005c515860113e6269c6ff84b70f2600043a6802a8047001400b809b00461e4c3a6802d005e00ac000402f800a005c0108073065a27cc7ea915f1f9a06040be8d22805b001400b80230f321a243cb868711322274285835506a6143411c814101aa0e94399402b800a005c0108073087e28ac0fd8de11549008e002801707e61932010c005002e2a94010800114560bd41394021800a005c5528021064e008c0fd81bb1455008e00b8005004601c4550402380420c9c0d58005002e2a942fc85a901fe)) (q (ReplayFast.packedGroup 4 0x15ec039801514fa0044002401d8c22002c00480030026014c43a81dd000d004e0058003001217e480c922f248a000403784b70099003e26b8fdb0f261d342fc88b71c0e001c2a78ed8801300bc3068003001215942ca8663000e1e843cf8ed9084e1d34764854f1fb631b426984a1179a064c90c4009800617e4324878d1bae3f4492b83310002013c0054003804e0024001800f09fe002c0118013036639140eb807b0516001c00e805e801f009c0098001001e02a41418136801f0004009833100761e9c344800f1cda3c1a007c00300260004198864f0e92001c1a48157004e00242508049001e018c34384d30a1a107c36886230042343401280af082600f2012cb6100920004539848f025e0b6c10c82df00ce0cd422f815f0052111a010c003004e0124311801300020cc43278749000e0d240ab80090942003c031868709a6143420f9025012a00fc0f389ab093601f4209870f16ea4624005400f8c9e1d240a3800709aa1f2c1a48d9d1a4610bc0ab8623012a4ca4674861880070024250800f1d5e000a007c027004202a409b8d2505ea003a010c0090942009c0108003004610d401b400380063704213807080430024250802709d6018c00380370046008400ec013003a2f12011c11f094604da004c027004600040098331004a) (ReplayFast.packedGroup 3 0x174013800b000600140048001003e003c198800d16da010c344835505363c1c00384db002e27fa007c00500d1002600180090602391400c832f024216ac21f80390bea04fc0d98f60801301ac002c0030012002c00e801100a6135c0078fdb0f2a1e4c374874d000a013c21f80350096165c34291a7192e153c0968032800b000c004801100a6135c7ed87990d121e5c343878d1d1a1e4c3a686f9001600742fc8001003e001425b850b000e143400b802d008e015471984230bae03dc17a8685003643e411d83568023000c0059051002602ec0034005801619042cf8f07078e))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok27036 : (runProg 6 (evenMask 217) (s27036,get4 s27036 0) p27036).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit112466.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H1_R1_H1_R1.H2 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z5 := (m.upC 0 0 [1, 8] (by decide))
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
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
  have Z152 := (m.upC 3 0 [7, 11] (by decide))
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
  have Z249 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z250 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z251 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z253 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z254 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z263 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z277 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z281 := (m.sepC 6 (by decide))
  have Z302 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z303 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z304 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z306 := (m.lowC 6 0 [7, 2, 14, 22, 38] (by decide))
  have Z307 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z316 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z317 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z321 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z322 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z323 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z327 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z328 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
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
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z401 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z404 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z405 := (m.upC 8 0 [12, 0, 40] (by decide))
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
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z464 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z465 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z466 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z500 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z532 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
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
  have Z599 := (m.sepC 12 (by decide))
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
  have Z637 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z639 := (m.upC 12 1 [14, 4, 28] (by decide))
  have Z641 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z681 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z682 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z684 := (m.upC 13 1 [12, 9, 29] (by decide))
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
  have Z697 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z698 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z700 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z705 := (m.sepC 14 (by decide))
  have Z716 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z717 := (m.upC 14 0 [12, 10, 30] (by decide))
  have Z719 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z722 := (m.upC 14 0 [10, 6, 30] (by decide))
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
  have Z742 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z743 := (m.upC 14 1 [12, 10, 30] (by decide))
  have Z744 := (m.upC 14 1 [12, 10, 46] (by decide))
  have Z747 := (m.upC 14 1 [12, 30, 46] (by decide))
  have Z749 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z752 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z753 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z754 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z755 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z756 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z757 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z786 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z854 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z894 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z954 := (m.upC 18 1 [16, 22, 26] (by decide))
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
  have Z1023 := (m.sepC 20 (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1062 := (m.upC 20 1 [22, 16, 52] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1134 := (m.upC 22 0 [23, 18, 30] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1150 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1157 := (m.upC 22 1 [23, 20, 30] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1160 := (m.upC 22 1 [23, 18, 30] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1163 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1178 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1253 := (m.upC 24 0 [28, 16, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1309 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1368 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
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
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1410 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1561 := (m.upC 30 0 [31, 22, 14] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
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
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1611 := (m.upC 31 0 [30, 27, 23] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1700 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1738 := (m.lowC 33 0 [35, 37, 41, 49, 1] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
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
  have Z1871 := (m.sepC 36 (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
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
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1933 := (m.upC 37 0 [36, 45, 5] (by decide))
  have Z1935 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1939 := (m.upC 37 0 [39, 45, 5] (by decide))
  have Z1942 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1944 := (m.upC 37 0 [45, 53, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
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
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2045 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2062 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2066 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2102 := (m.upC 40 0 [44, 56, 8] (by decide))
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
  have Z2167 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2169 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2173 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2174 := (m.upC 41 1 [43, 45, 57] (by decide))
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2176 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2178 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2179 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2181 := (m.upC 41 1 [45, 57, 9] (by decide))
  have Z2182 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2216 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2221 := (m.upC 42 1 [43, 46, 58] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2228 := (m.upC 42 1 [40, 46, 10] (by decide))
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
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2304 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2322 := (m.upC 44 1 [45, 46, 40] (by decide))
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
  have Z2379 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2380 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2381 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2382 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2383 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2384 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2391 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2392 := (m.upC 45 1 [41, 37, 13] (by decide))
  have Z2393 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2394 := (m.upC 45 1 [37, 61, 13] (by decide))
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
  have Z2465 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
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
  have Z2599 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2600 := (m.upC 49 1 [51, 57, 33] (by decide))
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
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2659 := (m.upC 50 1 [58, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2668 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2674 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2675 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2691 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2698 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2699 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2704 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2705 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2716 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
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
  have Z2750 := (m.upC 52 1 [60, 20] (by decide))
  have Z2751 := (m.upC 52 1 [36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [53, 54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2759 := (m.upC 53 0 [52, 49, 37] (by decide))
  have Z2760 := (m.upC 53 0 [52, 49, 21] (by decide))
  have Z2761 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2763 := (m.upC 53 0 [52, 37, 21] (by decide))
  have Z2780 := (m.upC 53 1 [52, 55, 49] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2784 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2785 := (m.upC 53 1 [52, 49, 37] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2819 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2835 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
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
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2914 := (m.upC 56 0 [57, 58] (by decide))
  have Z2916 := (m.upC 56 0 [57, 48] (by decide))
  have Z2917 := (m.upC 56 0 [57, 40] (by decide))
  have Z2918 := (m.upC 56 0 [57, 24] (by decide))
  have Z2920 := (m.upC 56 0 [58, 48] (by decide))
  have Z2921 := (m.upC 56 0 [58, 40] (by decide))
  have Z2922 := (m.upC 56 0 [58, 24] (by decide))
  have Z2927 := (m.upC 56 0 [48, 24] (by decide))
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
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2980 := (m.upC 57 1 [56, 49, 41] (by decide))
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
  have Z3061 := (m.upC 59 0 [58, 51, 27] (by decide))
  have Z3072 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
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
  have Z3197 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3203 := (m.upC 61 1 [57, 45, 29] (by decide))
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
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3335 := (m.conC 9 (by decide))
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
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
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
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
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
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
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
  have Z3970 := (m.poolC true [62] [1, 2] 0 1 (by decide))
  have Z4050 := (m.poolC true [14, 21] [1] 1 0 (by decide))
  have Z4052 := (m.poolC true [14, 21] [2] 0 1 (by decide))
  have Z4056 := (m.poolC true [14, 22] [2] 0 1 (by decide))
  have Z4058 := (m.poolC true [14, 25] [1] 1 0 (by decide))
  have Z4060 := (m.poolC true [14, 25] [2] 0 1 (by decide))
  have Z4068 := (m.poolC true [14, 28] [2] 0 1 (by decide))
  have Z4074 := (m.poolC true [14, 37] [1] 1 0 (by decide))
  have Z4076 := (m.poolC true [14, 37] [2] 0 1 (by decide))
  have Z4086 := (m.poolC true [14, 42] [1] 1 0 (by decide))
  have Z4088 := (m.poolC true [14, 42] [2] 0 1 (by decide))
  have Z4090 := (m.poolC true [14, 44] [1] 1 0 (by decide))
  have Z4092 := (m.poolC true [14, 44] [2] 0 1 (by decide))
  have Z4098 := (m.poolC true [14, 49] [1] 1 0 (by decide))
  have Z4102 := (m.poolC true [14, 50] [1] 1 0 (by decide))
  have Z4104 := (m.poolC true [14, 50] [2] 0 1 (by decide))
  have Z4109 := (m.poolC true [14, 59] [1] 0 0 (by decide))
  have Z4110 := (m.poolC true [14, 59] [1] 1 0 (by decide))
  have Z4111 := (m.poolC true [14, 59] [2] 0 0 (by decide))
  have Z4112 := (m.poolC true [14, 59] [2] 0 1 (by decide))
  have Z4114 := (m.poolC true [14, 61] [1] 1 0 (by decide))
  have Z4116 := (m.poolC true [14, 61] [2] 0 1 (by decide))
  have Z4118 := (m.poolC true [14, 62] [1] 1 0 (by decide))
  have Z4120 := (m.poolC true [14, 62] [2] 0 1 (by decide))
  have Z4122 := (m.poolC true [21, 22] [1] 1 0 (by decide))
  have Z4125 := (m.poolC true [21, 25] [1] 0 0 (by decide))
  have Z4126 := (m.poolC true [21, 25] [1] 1 0 (by decide))
  have Z4127 := (m.poolC true [21, 25] [2] 0 0 (by decide))
  have Z4128 := (m.poolC true [21, 25] [2] 0 1 (by decide))
  have Z4134 := (m.poolC true [21, 28] [1] 1 0 (by decide))
  have Z4142 := (m.poolC true [21, 37] [1] 1 0 (by decide))
  have Z4144 := (m.poolC true [21, 37] [2] 0 1 (by decide))
  have Z4154 := (m.poolC true [21, 42] [1] 1 0 (by decide))
  have Z4156 := (m.poolC true [21, 42] [2] 0 1 (by decide))
  have Z4158 := (m.poolC true [21, 44] [1] 1 0 (by decide))
  have Z4160 := (m.poolC true [21, 44] [2] 0 1 (by decide))
  have Z4166 := (m.poolC true [21, 49] [1] 1 0 (by decide))
  have Z4168 := (m.poolC true [21, 49] [2] 0 1 (by decide))
  have Z4170 := (m.poolC true [21, 50] [1] 1 0 (by decide))
  have Z4172 := (m.poolC true [21, 50] [2] 0 1 (by decide))
  have Z4178 := (m.poolC true [21, 59] [1] 1 0 (by decide))
  have Z4180 := (m.poolC true [21, 59] [2] 0 1 (by decide))
  have Z4182 := (m.poolC true [21, 61] [1] 1 0 (by decide))
  have Z4184 := (m.poolC true [21, 61] [2] 0 1 (by decide))
  have Z4185 := (m.poolC true [21, 62] [1] 0 0 (by decide))
  have Z4186 := (m.poolC true [21, 62] [1] 1 0 (by decide))
  have Z4187 := (m.poolC true [21, 62] [2] 0 0 (by decide))
  have Z4188 := (m.poolC true [21, 62] [2] 0 1 (by decide))
  have Z4190 := (m.poolC true [22, 25] [1] 1 0 (by decide))
  have Z4191 := (m.poolC true [22, 25] [2] 0 0 (by decide))
  have Z4192 := (m.poolC true [22, 25] [2] 0 1 (by decide))
  have Z4198 := (m.poolC true [22, 28] [1] 1 0 (by decide))
  have Z4200 := (m.poolC true [22, 28] [2] 0 1 (by decide))
  have Z4206 := (m.poolC true [22, 37] [1] 1 0 (by decide))
  have Z4218 := (m.poolC true [22, 42] [1] 1 0 (by decide))
  have Z4220 := (m.poolC true [22, 42] [2] 0 1 (by decide))
  have Z4221 := (m.poolC true [22, 44] [1] 0 0 (by decide))
  have Z4222 := (m.poolC true [22, 44] [1] 1 0 (by decide))
  have Z4223 := (m.poolC true [22, 44] [2] 0 0 (by decide))
  have Z4224 := (m.poolC true [22, 44] [2] 0 1 (by decide))
  have Z4230 := (m.poolC true [22, 49] [1] 1 0 (by decide))
  have Z4234 := (m.poolC true [22, 50] [1] 1 0 (by decide))
  have Z4236 := (m.poolC true [22, 50] [2] 0 1 (by decide))
  have Z4242 := (m.poolC true [22, 59] [1] 1 0 (by decide))
  have Z4243 := (m.poolC true [22, 59] [2] 0 0 (by decide))
  have Z4246 := (m.poolC true [22, 61] [1] 1 0 (by decide))
  have Z4248 := (m.poolC true [22, 61] [2] 0 1 (by decide))
  have Z4250 := (m.poolC true [22, 62] [1] 1 0 (by decide))
  have Z4251 := (m.poolC true [22, 62] [2] 0 0 (by decide))
  have Z4252 := (m.poolC true [22, 62] [2] 0 1 (by decide))
  have Z4258 := (m.poolC true [25, 28] [1] 1 0 (by decide))
  have Z4259 := (m.poolC true [25, 28] [2] 0 0 (by decide))
  have Z4260 := (m.poolC true [25, 28] [2] 0 1 (by decide))
  have Z4266 := (m.poolC true [25, 37] [1] 1 0 (by decide))
  have Z4268 := (m.poolC true [25, 37] [2] 0 1 (by decide))
  have Z4278 := (m.poolC true [25, 42] [1] 1 0 (by decide))
  have Z4280 := (m.poolC true [25, 42] [2] 0 1 (by decide))
  have Z4282 := (m.poolC true [25, 44] [1] 1 0 (by decide))
  have Z4284 := (m.poolC true [25, 44] [2] 0 1 (by decide))
  have Z4289 := (m.poolC true [25, 49] [1] 0 0 (by decide))
  have Z4290 := (m.poolC true [25, 49] [1] 1 0 (by decide))
  have Z4291 := (m.poolC true [25, 49] [2] 0 0 (by decide))
  have Z4294 := (m.poolC true [25, 50] [1] 1 0 (by decide))
  have Z4296 := (m.poolC true [25, 50] [2] 0 1 (by decide))
  have Z4301 := (m.poolC true [25, 59] [1] 0 0 (by decide))
  have Z4302 := (m.poolC true [25, 59] [1] 1 0 (by decide))
  have Z4303 := (m.poolC true [25, 59] [2] 0 0 (by decide))
  have Z4304 := (m.poolC true [25, 59] [2] 0 1 (by decide))
  have Z4306 := (m.poolC true [25, 61] [1] 1 0 (by decide))
  have Z4308 := (m.poolC true [25, 61] [2] 0 1 (by decide))
  have Z4309 := (m.poolC true [25, 62] [1] 0 0 (by decide))
  have Z4310 := (m.poolC true [25, 62] [1] 1 0 (by decide))
  have Z4311 := (m.poolC true [25, 62] [2] 0 0 (by decide))
  have Z4312 := (m.poolC true [25, 62] [2] 0 1 (by decide))
  have Z4376 := (m.poolC true [28, 37] [2] 0 1 (by decide))
  have Z4386 := (m.poolC true [28, 42] [1] 1 0 (by decide))
  have Z4387 := (m.poolC true [28, 42] [2] 0 0 (by decide))
  have Z4388 := (m.poolC true [28, 42] [2] 0 1 (by decide))
  have Z4390 := (m.poolC true [28, 44] [1] 1 0 (by decide))
  have Z4392 := (m.poolC true [28, 44] [2] 0 1 (by decide))
  have Z4398 := (m.poolC true [28, 49] [1] 1 0 (by decide))
  have Z4402 := (m.poolC true [28, 50] [1] 1 0 (by decide))
  have Z4404 := (m.poolC true [28, 50] [2] 0 1 (by decide))
  have Z4410 := (m.poolC true [28, 59] [1] 1 0 (by decide))
  have Z4412 := (m.poolC true [28, 59] [2] 0 1 (by decide))
  have Z4416 := (m.poolC true [28, 61] [2] 0 1 (by decide))
  have Z4420 := (m.poolC true [28, 62] [2] 0 1 (by decide))
  have Z4478 := (m.poolC true [37, 42] [1] 1 0 (by decide))
  have Z4479 := (m.poolC true [37, 42] [2] 0 0 (by decide))
  have Z4480 := (m.poolC true [37, 42] [2] 0 1 (by decide))
  have Z4482 := (m.poolC true [37, 44] [1] 1 0 (by decide))
  have Z4484 := (m.poolC true [37, 44] [2] 0 1 (by decide))
  have Z4490 := (m.poolC true [37, 49] [1] 1 0 (by decide))
  have Z4492 := (m.poolC true [37, 49] [2] 0 1 (by decide))
  have Z4494 := (m.poolC true [37, 50] [1] 1 0 (by decide))
  have Z4496 := (m.poolC true [37, 50] [2] 0 1 (by decide))
  have Z4502 := (m.poolC true [37, 59] [1] 1 0 (by decide))
  have Z4504 := (m.poolC true [37, 59] [2] 0 1 (by decide))
  have Z4506 := (m.poolC true [37, 61] [1] 1 0 (by decide))
  have Z4508 := (m.poolC true [37, 61] [2] 0 1 (by decide))
  have Z4509 := (m.poolC true [37, 62] [1] 0 0 (by decide))
  have Z4510 := (m.poolC true [37, 62] [1] 1 0 (by decide))
  have Z4511 := (m.poolC true [37, 62] [2] 0 0 (by decide))
  have Z4512 := (m.poolC true [37, 62] [2] 0 1 (by decide))
  have Z4590 := (m.poolC true [42, 44] [1] 1 0 (by decide))
  have Z4592 := (m.poolC true [42, 44] [2] 0 1 (by decide))
  have Z4598 := (m.poolC true [42, 49] [1] 1 0 (by decide))
  have Z4600 := (m.poolC true [42, 49] [2] 0 1 (by decide))
  have Z4604 := (m.poolC true [42, 50] [2] 0 1 (by decide))
  have Z4610 := (m.poolC true [42, 59] [1] 1 0 (by decide))
  have Z4611 := (m.poolC true [42, 59] [2] 0 0 (by decide))
  have Z4612 := (m.poolC true [42, 59] [2] 0 1 (by decide))
  have Z4616 := (m.poolC true [42, 61] [2] 0 1 (by decide))
  have Z4620 := (m.poolC true [42, 62] [2] 0 1 (by decide))
  have Z4626 := (m.poolC true [44, 49] [1] 1 0 (by decide))
  have Z4628 := (m.poolC true [44, 49] [2] 0 1 (by decide))
  have Z4630 := (m.poolC true [44, 50] [1] 1 0 (by decide))
  have Z4632 := (m.poolC true [44, 50] [2] 0 1 (by decide))
  have Z4638 := (m.poolC true [44, 59] [1] 1 0 (by decide))
  have Z4640 := (m.poolC true [44, 59] [2] 0 1 (by decide))
  have Z4644 := (m.poolC true [44, 61] [2] 0 1 (by decide))
  have Z4646 := (m.poolC true [44, 62] [1] 1 0 (by decide))
  have Z4648 := (m.poolC true [44, 62] [2] 0 1 (by decide))
  have Z4674 := (m.poolC true [49, 50] [1] 1 0 (by decide))
  have Z4676 := (m.poolC true [49, 50] [2] 0 1 (by decide))
  have Z4682 := (m.poolC true [49, 59] [1] 1 0 (by decide))
  have Z4683 := (m.poolC true [49, 59] [2] 0 0 (by decide))
  have Z4684 := (m.poolC true [49, 59] [2] 0 1 (by decide))
  have Z4686 := (m.poolC true [49, 61] [1] 1 0 (by decide))
  have Z4689 := (m.poolC true [49, 62] [1] 0 0 (by decide))
  have Z4690 := (m.poolC true [49, 62] [1] 1 0 (by decide))
  have Z4691 := (m.poolC true [49, 62] [2] 0 0 (by decide))
  have Z4692 := (m.poolC true [49, 62] [2] 0 1 (by decide))
  have Z4698 := (m.poolC true [50, 59] [1] 1 0 (by decide))
  have Z4700 := (m.poolC true [50, 59] [2] 0 1 (by decide))
  have Z4702 := (m.poolC true [50, 61] [1] 1 0 (by decide))
  have Z4704 := (m.poolC true [50, 61] [2] 0 1 (by decide))
  have Z4706 := (m.poolC true [50, 62] [1] 1 0 (by decide))
  have Z4708 := (m.poolC true [50, 62] [2] 0 1 (by decide))
  have Z4722 := (m.poolC true [59, 61] [1] 1 0 (by decide))
  have Z4724 := (m.poolC true [59, 61] [2] 0 1 (by decide))
  have Z4726 := (m.poolC true [59, 62] [1] 1 0 (by decide))
  have Z4727 := (m.poolC true [59, 62] [2] 0 0 (by decide))
  have Z4728 := (m.poolC true [59, 62] [2] 0 1 (by decide))
  have Z4730 := (m.poolC true [61, 62] [1] 1 0 (by decide))
  have Z4732 := (m.poolC true [61, 62] [2] 0 1 (by decide))
  have Z4904 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [14, 21, 25] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [14, 21, 28] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [14, 21, 42] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [14, 21, 44] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [14, 21, 49] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [14, 21, 50] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [14, 21, 59] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [14, 22, 25] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [14, 22, 28] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [14, 22, 37] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [14, 22, 42] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [14, 22, 50] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [14, 22, 59] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [14, 25, 28] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [14, 25, 37] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [14, 25, 42] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [14, 25, 44] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [14, 25, 49] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [14, 25, 50] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [14, 25, 59] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [14, 25, 61] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [14, 25, 62] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [14, 28, 37] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [14, 28, 42] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [14, 28, 44] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [14, 28, 49] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [14, 28, 50] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [14, 28, 59] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [14, 28, 61] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [14, 28, 62] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [14, 37, 42] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [14, 37, 44] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [14, 42, 44] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [14, 42, 49] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [14, 42, 50] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [14, 42, 59] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [14, 42, 61] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [14, 42, 62] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [14, 44, 49] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [14, 44, 59] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [14, 44, 61] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [14, 44, 62] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [14, 49, 50] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [14, 49, 59] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [14, 49, 61] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [14, 49, 62] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [14, 50, 59] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [14, 50, 61] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [14, 50, 62] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [14, 59, 61] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [14, 59, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [21, 22, 28] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [21, 22, 42] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [21, 22, 44] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [21, 22, 49] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [21, 22, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [21, 28, 42] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [21, 28, 50] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [21, 42, 49] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [21, 44, 49] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [21, 44, 50] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [21, 44, 61] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [21, 49, 50] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [21, 49, 61] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [21, 50, 61] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [21, 50, 62] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [22, 25, 28] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [22, 25, 37] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [22, 25, 44] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [22, 25, 59] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [22, 25, 62] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [22, 28, 37] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [22, 28, 42] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [22, 28, 44] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [22, 28, 49] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [22, 28, 50] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [22, 28, 59] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [22, 28, 62] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [22, 37, 42] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [22, 37, 44] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [22, 37, 59] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [22, 37, 62] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [22, 42, 44] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [22, 42, 59] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [22, 42, 61] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [22, 42, 62] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [22, 44, 49] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [22, 44, 59] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [22, 44, 61] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [22, 44, 62] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [22, 49, 62] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [22, 50, 62] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [22, 59, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [25, 28, 42] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [25, 28, 49] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [25, 28, 50] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [25, 37, 49] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [25, 37, 50] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [25, 42, 49] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 61] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [25, 44, 49] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [25, 44, 50] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 61] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [25, 59, 61] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [28, 37, 42] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [28, 37, 49] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [28, 37, 50] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [28, 42, 49] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [28, 42, 50] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 61] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [28, 44, 49] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [28, 44, 50] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 61] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [28, 49, 50] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 61] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 61] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [28, 50, 62] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 61, 62] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [37, 42, 44] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [37, 42, 50] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [37, 42, 61] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [37, 44, 50] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [37, 49, 61] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [37, 49, 62] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [37, 50, 61] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [37, 50, 62] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [42, 44, 50] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 61] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [42, 49, 62] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 61] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [42, 50, 62] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 59, 61] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 61] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [44, 50, 59] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 61] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [44, 59, 61] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 61, 62] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 59, 61] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 61, 62] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 59, 61] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5895 := (m.poolC false [15] [48, 60] 1 0 (by decide))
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
  have Z6022 := (m.poolC false [5, 51] [48] 1 0 (by decide))
  have Z6026 := (m.poolC false [5, 63] [48] 1 0 (by decide))
  have Z6030 := (m.poolC false [6, 9] [48] 1 0 (by decide))
  have Z6034 := (m.poolC false [6, 10] [48] 1 0 (by decide))
  have Z6042 := (m.poolC false [6, 15] [48] 1 0 (by decide))
  have Z6050 := (m.poolC false [6, 18] [48] 1 0 (by decide))
  have Z6070 := (m.poolC false [6, 33] [48] 1 0 (by decide))
  have Z6074 := (m.poolC false [6, 34] [48] 1 0 (by decide))
  have Z6086 := (m.poolC false [6, 45] [48] 1 0 (by decide))
  have Z6090 := (m.poolC false [6, 46] [48] 1 0 (by decide))
  have Z6094 := (m.poolC false [6, 51] [48] 1 0 (by decide))
  have Z6098 := (m.poolC false [6, 63] [48] 1 0 (by decide))
  have Z6100 := (m.poolC false [6, 63] [60] 0 1 (by decide))
  have Z6110 := (m.poolC false [9, 15] [48] 1 0 (by decide))
  have Z6130 := (m.poolC false [9, 29] [48] 1 0 (by decide))
  have Z6138 := (m.poolC false [9, 33] [48] 1 0 (by decide))
  have Z6142 := (m.poolC false [9, 34] [48] 1 0 (by decide))
  have Z6146 := (m.poolC false [9, 39] [48] 1 0 (by decide))
  have Z6158 := (m.poolC false [9, 46] [48] 1 0 (by decide))
  have Z6166 := (m.poolC false [9, 63] [48] 1 0 (by decide))
  have Z6174 := (m.poolC false [10, 15] [48] 1 0 (by decide))
  have Z6202 := (m.poolC false [10, 33] [48] 1 0 (by decide))
  have Z6206 := (m.poolC false [10, 34] [48] 1 0 (by decide))
  have Z6210 := (m.poolC false [10, 39] [48] 1 0 (by decide))
  have Z6222 := (m.poolC false [10, 46] [48] 1 0 (by decide))
  have Z6232 := (m.poolC false [10, 63] [60] 0 1 (by decide))
  have Z6234 := (m.poolC false [12, 15] [48] 1 0 (by decide))
  have Z6262 := (m.poolC false [12, 33] [48] 1 0 (by decide))
  have Z6266 := (m.poolC false [12, 34] [48] 1 0 (by decide))
  have Z6294 := (m.poolC false [15, 17] [48] 1 0 (by decide))
  have Z6298 := (m.poolC false [15, 18] [48] 1 0 (by decide))
  have Z6302 := (m.poolC false [15, 23] [48] 1 0 (by decide))
  have Z6306 := (m.poolC false [15, 27] [48] 1 0 (by decide))
  have Z6310 := (m.poolC false [15, 29] [48] 1 0 (by decide))
  have Z6312 := (m.poolC false [15, 29] [60] 0 1 (by decide))
  have Z6314 := (m.poolC false [15, 30] [48] 1 0 (by decide))
  have Z6318 := (m.poolC false [15, 33] [48] 1 0 (by decide))
  have Z6322 := (m.poolC false [15, 34] [48] 1 0 (by decide))
  have Z6326 := (m.poolC false [15, 39] [48] 1 0 (by decide))
  have Z6330 := (m.poolC false [15, 43] [48] 1 0 (by decide))
  have Z6334 := (m.poolC false [15, 45] [48] 1 0 (by decide))
  have Z6338 := (m.poolC false [15, 46] [48] 1 0 (by decide))
  have Z6342 := (m.poolC false [15, 51] [48] 1 0 (by decide))
  have Z6346 := (m.poolC false [15, 63] [48] 1 0 (by decide))
  have Z6348 := (m.poolC false [15, 63] [60] 0 1 (by decide))
  have Z6354 := (m.poolC false [17, 23] [48] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 27] [48] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 29] [48] 1 0 (by decide))
  have Z6370 := (m.poolC false [17, 33] [48] 1 0 (by decide))
  have Z6378 := (m.poolC false [17, 39] [48] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 45] [48] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 51] [48] 1 0 (by decide))
  have Z6398 := (m.poolC false [17, 63] [48] 1 0 (by decide))
  have Z6402 := (m.poolC false [18, 23] [48] 1 0 (by decide))
  have Z6406 := (m.poolC false [18, 27] [48] 1 0 (by decide))
  have Z6418 := (m.poolC false [18, 33] [48] 1 0 (by decide))
  have Z6426 := (m.poolC false [18, 39] [48] 1 0 (by decide))
  have Z6430 := (m.poolC false [18, 43] [48] 1 0 (by decide))
  have Z6438 := (m.poolC false [18, 46] [48] 1 0 (by decide))
  have Z6446 := (m.poolC false [18, 63] [48] 1 0 (by decide))
  have Z6448 := (m.poolC false [18, 63] [60] 0 1 (by decide))
  have Z6450 := (m.poolC false [23, 27] [48] 1 0 (by decide))
  have Z6454 := (m.poolC false [23, 29] [48] 1 0 (by decide))
  have Z6462 := (m.poolC false [23, 33] [48] 1 0 (by decide))
  have Z6470 := (m.poolC false [23, 39] [48] 1 0 (by decide))
  have Z6474 := (m.poolC false [23, 43] [48] 1 0 (by decide))
  have Z6478 := (m.poolC false [23, 45] [48] 1 0 (by decide))
  have Z6482 := (m.poolC false [23, 46] [48] 1 0 (by decide))
  have Z6486 := (m.poolC false [23, 51] [48] 1 0 (by decide))
  have Z6492 := (m.poolC false [23, 63] [60] 0 1 (by decide))
  have Z6494 := (m.poolC false [27, 29] [48] 1 0 (by decide))
  have Z6502 := (m.poolC false [27, 33] [48] 1 0 (by decide))
  have Z6526 := (m.poolC false [27, 51] [48] 1 0 (by decide))
  have Z6530 := (m.poolC false [27, 63] [48] 1 0 (by decide))
  have Z6538 := (m.poolC false [29, 33] [48] 1 0 (by decide))
  have Z6542 := (m.poolC false [29, 34] [48] 1 0 (by decide))
  have Z6546 := (m.poolC false [29, 39] [48] 1 0 (by decide))
  have Z6550 := (m.poolC false [29, 43] [48] 1 0 (by decide))
  have Z6554 := (m.poolC false [29, 45] [48] 1 0 (by decide))
  have Z6558 := (m.poolC false [29, 46] [48] 1 0 (by decide))
  have Z6562 := (m.poolC false [29, 51] [48] 1 0 (by decide))
  have Z6566 := (m.poolC false [29, 63] [48] 1 0 (by decide))
  have Z6568 := (m.poolC false [29, 63] [60] 0 1 (by decide))
  have Z6570 := (m.poolC false [30, 33] [48] 1 0 (by decide))
  have Z6602 := (m.poolC false [33, 34] [48] 1 0 (by decide))
  have Z6606 := (m.poolC false [33, 39] [48] 1 0 (by decide))
  have Z6610 := (m.poolC false [33, 43] [48] 1 0 (by decide))
  have Z6614 := (m.poolC false [33, 45] [48] 1 0 (by decide))
  have Z6618 := (m.poolC false [33, 46] [48] 1 0 (by decide))
  have Z6622 := (m.poolC false [33, 51] [48] 1 0 (by decide))
  have Z6626 := (m.poolC false [33, 63] [48] 1 0 (by decide))
  have Z6630 := (m.poolC false [34, 39] [48] 1 0 (by decide))
  have Z6642 := (m.poolC false [34, 46] [48] 1 0 (by decide))
  have Z6650 := (m.poolC false [34, 63] [48] 1 0 (by decide))
  have Z6652 := (m.poolC false [34, 63] [60] 0 1 (by decide))
  have Z6654 := (m.poolC false [39, 43] [48] 1 0 (by decide))
  have Z6658 := (m.poolC false [39, 45] [48] 1 0 (by decide))
  have Z6662 := (m.poolC false [39, 46] [48] 1 0 (by decide))
  have Z6666 := (m.poolC false [39, 51] [48] 1 0 (by decide))
  have Z6678 := (m.poolC false [43, 46] [48] 1 0 (by decide))
  have Z6682 := (m.poolC false [43, 51] [48] 1 0 (by decide))
  have Z6688 := (m.poolC false [43, 63] [60] 0 1 (by decide))
  have Z6694 := (m.poolC false [45, 51] [48] 1 0 (by decide))
  have Z6698 := (m.poolC false [45, 63] [48] 1 0 (by decide))
  have Z6700 := (m.poolC false [45, 63] [60] 0 1 (by decide))
  have Z6702 := (m.poolC false [46, 51] [48] 1 0 (by decide))
  have Z6706 := (m.poolC false [46, 63] [48] 1 0 (by decide))
  have Z6710 := (m.poolC false [51, 63] [48] 1 0 (by decide))
  have Z6716 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [5, 6, 63] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [5, 15, 29] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [5, 15, 45] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [5, 27, 46] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [5, 29, 30] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [5, 29, 63] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [5, 43, 63] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [5, 45, 63] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [6, 9, 15] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [6, 9, 63] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [6, 10, 15] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [6, 10, 63] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [6, 12, 15] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [6, 12, 63] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [6, 15, 18] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [6, 15, 27] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [6, 15, 29] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [6, 15, 30] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [6, 15, 34] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [6, 15, 43] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [6, 15, 45] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [6, 15, 46] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [6, 15, 51] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [6, 18, 34] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [6, 18, 63] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [6, 27, 63] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [6, 29, 30] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [6, 29, 63] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [6, 30, 46] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [6, 30, 63] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [6, 33, 63] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [6, 34, 63] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [6, 43, 63] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [6, 45, 63] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [6, 51, 63] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [9, 12, 15] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 29] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 45] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 15, 46] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 29, 30] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 29, 63] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [9, 30, 46] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 43, 63] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [10, 12, 15] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [10, 12, 63] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [10, 15, 18] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 29] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [10, 15, 30] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 45] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [10, 15, 46] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [10, 15, 63] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [10, 18, 63] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [10, 23, 63] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 29, 30] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 29, 63] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [10, 30, 63] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [10, 34, 63] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [10, 43, 63] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [10, 45, 63] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [10, 46, 63] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [10, 51, 63] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [12, 15, 18] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 23] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 45] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [12, 15, 46] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [12, 15, 51] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [12, 15, 63] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [12, 23, 63] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [12, 29, 30] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [12, 29, 63] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [12, 30, 63] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [12, 45, 63] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 29] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [15, 17, 30] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 45] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [15, 17, 46] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 29] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [15, 18, 30] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 23, 29] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [15, 23, 30] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [15, 23, 45] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [15, 23, 63] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 27, 29] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 27, 45] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 27, 63] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 29, 30] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 29, 34] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 29, 39] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 29, 43] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 29, 45] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 29, 46] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 29, 51] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 29, 63] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [15, 30, 34] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 30, 43] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 45] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 30, 46] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 30, 51] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [15, 30, 63] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [15, 33, 63] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [15, 34, 63] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 39, 46] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [15, 43, 46] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 43, 63] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 45, 46] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 45, 51] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 45, 63] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [15, 46, 63] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 27, 45] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [17, 27, 46] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 29, 30] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 29, 63] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 30, 46] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [17, 43, 63] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 45, 63] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 29, 63] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [18, 30, 46] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [18, 43, 63] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 45, 63] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [18, 51, 63] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 29, 30] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [23, 29, 46] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 29, 63] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 30, 46] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 30, 63] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 34, 63] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 43, 63] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [23, 45, 51] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 45, 63] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 46, 63] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [27, 29, 30] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [27, 29, 45] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [27, 29, 63] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [27, 30, 46] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [27, 33, 46] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [27, 39, 46] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [27, 45, 46] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [27, 46, 63] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [29, 30, 33] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [29, 30, 34] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [29, 30, 39] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [29, 30, 43] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [29, 30, 45] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [29, 30, 51] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [29, 30, 63] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [29, 33, 63] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [29, 34, 63] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [29, 39, 63] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [29, 43, 63] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [29, 45, 46] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [29, 45, 63] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [29, 46, 63] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [29, 51, 63] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [30, 43, 63] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [30, 45, 46] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [30, 45, 63] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [30, 46, 63] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [33, 43, 63] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [33, 45, 63] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [34, 43, 63] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [34, 45, 63] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [34, 46, 63] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [39, 43, 63] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [39, 45, 63] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [39, 46, 63] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [43, 45, 63] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [43, 46, 63] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [43, 51, 63] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [45, 46, 63] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [45, 51, 63] [] 0 0 (by decide))
  intro h16 h30 h32 h47 h48 h64 h78 h86 h90 h91 h96 h103 h106 h112 h120 h124
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u47 := negOk (f:=f) (i:=47) (fun eq => h47 ((cell (p:=z) (x:=46) (s:=0) (by decide) (by decide)).mp eq))
  have u48 := posOk (f:=f) (i:=48) ((cell (p:=z) (x:=47) (s:=0) (by decide) (by decide)).mpr h48)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u86 := negOk (f:=f) (i:=86) (fun eq => h86 ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u91 := posOk (f:=f) (i:=91) ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mpr h91)
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := posOk (f:=f) (i:=103) ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mpr h103)
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u4 := Z141
  have u68 := Z142
  have u14 := (R u78 Z652 78)
  have u27 := (R u91 Z1341 91)
  have u39 := (R u103 Z1977 103)
  have u42 := (R u106 Z2136 106)
  have u53 := Z2719
  have u117 := Z2720
  have u119 := (R u120 (R u117 (R u103 Z2835 103) 117) 120)
  have u56 := (R u120 Z2859 120)
  have u57 := Z2912
  have u121 := Z2913
  have good : Claims4 f s27036 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),(R Z4185 u86 86),(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z885,Z5290,Z885,Z885⟩,⟨Z1975,(R (R Z6847 u30 30) u64 64),Z1975,Z1975⟩,(R u57 Z2953 57)⟩,⟨⟨(R u68 Z174 68),Z4479,(R u68 Z174 68),(R u68 Z174 68)⟩,⟨Z1156,(R Z5584 u124 124),Z1156,Z1156⟩,⟨Z2220,(R Z7200 u16 16),Z2220,Z2220⟩,Z3325⟩,⟨⟨(R u65 Z424 65),(R Z4915 u86 86),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨Z1447,Z6006,Z1447,Z1447⟩,⟨Z2446,(R Z7454 u16 16),Z2446,Z2446⟩,Z3586⟩,⟨⟨(R u78 Z681 78),(R (R Z5079 u86 86) u90 90),(R u78 Z681 78),(R u78 Z681 78)⟩,⟨(R Z1787 u39 39),(R Z6448 u64 64),(R Z1787 u39 39),(R Z1787 u39 39)⟩,⟨(R u117 Z2741 117),(R Z7736 u30 30),(R u117 Z2741 117),(R u117 Z2741 117)⟩,Z3861⟩⟩,⟨⟨⟨(R u65 Z25 65),Z4230,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u91 Z954 91),(R Z5355 u90 90),(R u91 Z954 91),(R u91 Z954 91)⟩,⟨(R u48 Z2041 48),(R Z6939 u16 16),(R u48 Z2041 48),(R u48 Z2041 48)⟩,(R u121 (R u91 Z3040 91) 121)⟩,⟨⟨(R Z249 u14 14),Z4590,(R Z249 u14 14),(R Z249 u14 14)⟩,⟨(R u32 Z1196 32),Z5701,(R u32 Z1196 32),(R u32 Z1196 32)⟩,⟨Z2242,(R Z7300 u16 16),Z2242,Z2242⟩,Z3378⟩,⟨⟨Z515,(R Z4944 u90 90),Z515,Z515⟩,⟨(R u78 Z1536 78),(R Z6100 u64 64),(R u78 Z1536 78),(R u78 Z1536 78)⟩,⟨Z2576,(R Z7484 u16 16),Z2576,Z2576⟩,Z3635⟩,⟨⟨(R u78 Z700 78),(R Z5132 u86 86),(R u78 Z700 78),(R u78 Z700 78)⟩,⟨(R u4 Z1833 4),(R Z6546 u30 30),(R u4 Z1833 4),(R u4 Z1833 4)⟩,⟨(R u117 Z2784 117),(R Z7807 u64 64),(R u117 Z2784 117),(R u117 Z2784 117)⟩,Z3883⟩⟩,⟨⟨⟨(R u68 (R u65 Z63 65) 68),(R Z4280 u90 90),(R u68 (R u65 Z63 65) 68),(R u68 (R u65 Z63 65) 68)⟩,⟨(R u68 Z1002 68),(R (R Z5405 u90 90) u124 124),(R u68 Z1002 68),(R u68 Z1002 68)⟩,⟨(R u121 Z2125 121),(R Z7015 u64 64),(R u121 Z2125 121),(R u121 Z2125 121)⟩,(R u121 (R u117 Z3149 117) 121)⟩,⟨⟨(R u103 Z322 103),Z4644,(R u103 Z322 103),(R u103 Z322 103)⟩,⟨(R Z1309 u30 30),Z5816,(R Z1309 u30 30),(R Z1309 u30 30)⟩,⟨Z2325,(R Z7407 u16 16),Z2325,Z2325⟩,Z3425⟩,⟨⟨(R u4 Z566 4),Z5000,(R u4 Z566 4),(R u4 Z566 4)⟩,⟨Z1594,Z6266,Z1594,Z1594⟩,⟨Z2634,(R Z7587 u64 64),Z2634,Z2634⟩,Z3733⟩,⟨⟨Z736,(R Z5181 u86 86),Z736,Z736⟩,⟨(R u53 Z1879 53),(R Z6642 u47 47),(R u53 Z1879 53),(R u53 Z1879 53)⟩,⟨(R u120 (R Z2908 u119 119) 120),(R (R Z7850 u47 47) u64 64),(R u120 (R Z2908 u119 119) 120),(R u120 (R Z2908 u119 119) 120)⟩,Z4092⟩⟩,⟨⟨⟨(R u4 Z158 4),(R Z4311 u90 90),(R u4 Z158 4),(R u4 Z158 4)⟩,⟨(R u117 Z1067 117),Z5554,(R u117 Z1067 117),(R u117 Z1067 117)⟩,⟨(R u106 Z2180 106),(R Z7128 u30 30),(R u106 Z2180 106),(R u106 Z2180 106)⟩,Z3211⟩,⟨⟨(R u68 Z372 68),Z4704,(R u68 Z372 68),(R u68 Z372 68)⟩,⟨(R u91 Z1386 91),(R Z5867 u124 124),(R u91 Z1386 91),(R u91 Z1386 91)⟩,⟨(R u106 (R u78 Z2381 78) 106),(R Z7435 u16 16),(R u106 (R u78 Z2381 78) 106),(R u106 (R u78 Z2381 78) 106)⟩,Z3505⟩,⟨⟨(R Z621 u14 14),(R Z5048 u124 124),(R Z621 u14 14),(R Z621 u14 14)⟩,⟨(R u65 Z1703 65),(R (R Z6348 u16 16) u64 64),(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨(R u120 Z2705 120),(R Z7681 u64 64),(R u120 Z2705 120),(R u120 Z2705 120)⟩,Z3789⟩,⟨⟨Z757,Z5229,Z757,Z757⟩,⟨Z1937,(R Z6716 u16 16),Z1937,Z1937⟩,(R u121 Z2934 121),(R (R Z4128 u86 86) u90 90)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),(R Z4190 u90 90),(R u1 Z11 1),(R u1 Z11 1)⟩,⟨(R (R Z911 u86 86) u90 90),(R Z5310 u124 124),(R (R Z911 u86 86) u90 90),(R (R Z911 u86 86) u90 90)⟩,⟨(R u103 Z2008 103),(R Z6880 u64 64),(R u103 Z2008 103),(R u103 Z2008 103)⟩,(R u121 (R u106 Z2980 106) 121)⟩,⟨⟨(R u1 Z186 1),Z4490,(R u1 Z186 1),(R u1 Z186 1)⟩,⟨Z1161,Z5675,Z1161,Z1161⟩,⟨Z2224,(R Z7248 u30 30),Z2224,Z2224⟩,Z3339⟩,⟨⟨(R u65 Z431 65),(R Z4920 u86 86),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨(R Z1472 u30 30),Z6022,(R Z1472 u30 30),(R Z1472 u30 30)⟩,⟨(R (R u48 (R Z2475 u47 47) 48) u64 64),(R (R Z7458 u16 16) u47 47),(R (R u48 (R Z2475 u47 47) 48) u64 64),(R (R u48 (R Z2475 u47 47) 48) u64 64)⟩,Z3594⟩,⟨⟨(R u78 Z687 78),(R (R Z5086 u86 86) u90 90),(R u78 Z687 78),(R u78 Z687 78)⟩,⟨(R u103 Z1797 103),Z6470,(R u103 Z1797 103),(R u103 Z1797 103)⟩,⟨(R u117 Z2751 117),(R (R Z7747 u30 30) u64 64),(R u117 Z2751 117),(R u117 Z2751 117)⟩,Z3866⟩⟩,⟨⟨⟨(R u65 Z29 65),(R Z4243 u124 124),(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z970,(R Z5361 u90 90),Z970,Z970⟩,⟨(R u120 (R u103 Z2062 103) 120),(R (R Z6943 u16 16) u47 47),(R u120 (R u103 Z2062 103) 120),(R u120 (R u103 Z2062 103) 120)⟩,(R Z3073 u64 64)⟩,⟨⟨(R Z254 u14 14),Z4604,(R Z254 u14 14),(R Z254 u14 14)⟩,⟨(R (R Z1229 u86 86) u96 96),Z5790,(R (R Z1229 u86 86) u96 96),(R (R Z1229 u86 86) u96 96)⟩,⟨(R u48 Z2261 48),(R Z7305 u16 16),(R u48 Z2261 48),(R u48 Z2261 48)⟩,Z3385⟩,⟨⟨(R u91 Z529 91),(R Z4950 u90 90),(R u91 Z529 91),(R u91 Z529 91)⟩,⟨(R u32 Z1556 32),Z6142,(R u32 Z1556 32),(R u32 Z1556 32)⟩,⟨Z2599,Z7501,Z2599,Z2599⟩,Z3644⟩,⟨⟨(R u78 Z704 78),(R Z5157 u86 86),(R u78 Z704 78),(R u78 Z704 78)⟩,⟨(R u4 Z1838 4),(R Z6562 u30 30),(R u4 Z1838 4),(R u4 Z1838 4)⟩,⟨(R u53 Z2819 53),Z7821,(R u53 Z2819 53),(R u53 Z2819 53)⟩,Z3970⟩⟩,⟨⟨⟨(R u4 (R u1 Z90 1) 4),(R Z4290 u90 90),(R u4 (R u1 Z90 1) 4),(R u4 (R u1 Z90 1) 4)⟩,⟨(R u68 Z1010 68),(R (R Z5415 u90 90) u124 124),(R u68 Z1010 68),(R u68 Z1010 68)⟩,⟨(R u106 Z2164 106),(R Z7036 u64 64),(R u106 Z2164 106),(R u106 Z2164 106)⟩,(R (R Z3180 u30 30) u64 64)⟩,⟨⟨Z334,Z4676,Z334,Z334⟩,⟨(R Z1314 u30 30),(R Z5829 u124 124),(R Z1314 u30 30),(R Z1314 u30 30)⟩,⟨Z2342,(R (R Z7413 u16 16) u30 30),Z2342,Z2342⟩,Z3441⟩,⟨⟨(R u68 Z581 68),Z5024,(R u68 Z581 68),(R u68 Z581 68)⟩,⟨(R u91 Z1598 91),(R Z6306 u16 16),(R u91 Z1598 91),(R u91 Z1598 91)⟩,⟨(R Z2661 u119 119),(R Z7629 u64 64),(R Z2661 u119 119),(R Z2661 u119 119)⟩,Z3739⟩,⟨⟨Z740,(R (R Z5190 u86 86) u124 124),Z740,Z740⟩,⟨(R u117 Z1903 117),Z6658,(R u117 Z1903 117),(R u117 Z1903 117)⟩,(R u57 Z2916 57),(R Z4109 u124 124)⟩⟩,⟨⟨⟨(R u68 Z162 68),Z4387,(R u68 Z162 68),(R u68 Z162 68)⟩,⟨(R Z1098 u30 30),Z5560,(R Z1098 u30 30),(R Z1098 u30 30)⟩,⟨(R u106 Z2184 106),(R Z7173 u16 16),(R u106 Z2184 106),(R u106 Z2184 106)⟩,(R (R Z3235 u47 47) u64 64)⟩,⟨⟨(R u68 Z379 68),(R Z4724 u124 124),(R u68 Z379 68),(R u68 Z379 68)⟩,⟨(R u91 Z1390 91),Z5958,(R u91 Z1390 91),(R u91 Z1390 91)⟩,⟨(R u106 Z2391 106),(R Z7440 u16 16),(R u106 Z2391 106),(R u106 Z2391 106)⟩,Z3531⟩,⟨⟨(R u78 Z629 78),(R Z5055 u124 124),(R u78 Z629 78),(R u78 Z629 78)⟩,⟨(R Z1734 u42 42),Z6370,(R Z1734 u42 42),(R Z1734 u42 42)⟩,⟨(R u53 Z2724 53),(R Z7688 u30 30),(R u53 Z2724 53),(R u53 Z2724 53)⟩,Z3806⟩,⟨⟨Z811,Z5234,Z811,Z811⟩,⟨Z1945,(R Z6781 u16 16),Z1945,Z1945⟩,(R u121 Z2938 121),(R Z4154 u86 86)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z4200,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R (R Z916 u86 86) u90 90),(R Z5331 u90 90),(R (R Z916 u86 86) u90 90),(R (R Z916 u86 86) u90 90)⟩,⟨(R u103 Z2018 103),(R Z6916 u64 64),(R u103 Z2018 103),(R u103 Z2018 103)⟩,(R u57 Z3002 57)⟩,⟨⟨(R u65 Z208 65),(R Z4502 u124 124),(R u65 Z208 65),(R u65 Z208 65)⟩,⟨(R Z1177 u119 119),Z5682,(R Z1177 u119 119),(R Z1177 u119 119)⟩,⟨Z2234,(R Z7286 u64 64),Z2234,Z2234⟩,Z3353⟩,⟨⟨(R Z464 u42 42),Z4928,(R Z464 u42 42),(R Z464 u42 42)⟩,⟨Z1481,(R Z6042 u16 16),Z1481,Z1481⟩,⟨Z2507,(R (R Z7473 u16 16) u64 64),Z2507,Z2507⟩,Z3614⟩,⟨⟨(R u78 Z691 78),(R Z5107 u86 86),(R u78 Z691 78),(R u78 Z691 78)⟩,⟨(R u103 Z1808 103),Z6486,(R u103 Z1808 103),(R u103 Z1808 103)⟩,⟨(R u53 Z2759 53),(R (R Z7763 u30 30) u47 47),(R u53 Z2759 53),(R u53 Z2759 53)⟩,Z3875⟩⟩,⟨⟨⟨(R u65 Z33 65),Z4251,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R u4 Z980 4),(R (R Z5387 u90 90) u124 124),(R u4 Z980 4),(R u4 Z980 4)⟩,⟨(R u57 Z2095 57),Z6964,(R u57 Z2095 57),(R u57 Z2095 57)⟩,(R Z3078 u64 64)⟩,⟨⟨Z302,Z4616,Z302,Z302⟩,⟨(R u57 Z1253 57),Z5795,(R u57 Z1253 57),(R u57 Z1253 57)⟩,⟨Z2295,(R (R Z7361 u30 30) u64 64),Z2295,Z2295⟩,Z3412⟩,⟨⟨(R u91 Z538 91),Z4971,(R u91 Z538 91),(R u91 Z538 91)⟩,⟨(R u32 Z1563 32),(R Z6174 u16 16),(R u32 Z1563 32),(R u32 Z1563 32)⟩,⟨Z2605,Z7518,Z2605,Z2605⟩,Z3690⟩,⟨⟨Z719,(R Z5164 u86 86),Z719,Z719⟩,⟨(R u68 Z1854 68),Z6602,(R u68 Z1854 68),(R u68 Z1854 68)⟩,⟨(R u120 Z2900 120),(R (R Z7831 u47 47) u64 64),(R u120 Z2900 120),(R u120 Z2900 120)⟩,(R Z4058 u90 90)⟩⟩,⟨⟨⟨(R u68 (R u65 Z116 65) 68),(R (R Z4301 u90 90) u124 124),(R u68 (R u65 Z116 65) 68),(R u68 (R u65 Z116 65) 68)⟩,⟨(R u68 Z1016 68),Z5524,(R u68 Z1016 68),(R u68 Z1016 68)⟩,⟨(R u106 Z2171 106),(R (R Z7072 u16 16) u30 30),(R u106 Z2171 106),(R u106 Z2171 106)⟩,Z3197⟩,⟨⟨(R u4 Z346 4),Z4686,(R u4 Z346 4),(R u4 Z346 4)⟩,⟨(R u91 Z1373 91),(R Z5836 u124 124),(R u91 Z1373 91),(R u91 Z1373 91)⟩,⟨Z2347,(R Z7425 u16 16),Z2347,Z2347⟩,Z3465⟩,⟨⟨(R u68 Z589 68),Z5030,(R u68 Z589 68),(R u68 Z589 68)⟩,⟨(R (R u32 (R Z1628 u30 30) 32) u64 64),(R Z6318 u16 16),(R (R u32 (R Z1628 u30 30) 32) u64 64),(R (R u32 (R Z1628 u30 30) 32) u64 64)⟩,⟨Z2668,(R Z7643 u30 30),Z2668,Z2668⟩,Z3759⟩,⟨⟨Z744,(R Z5196 u90 90),Z744,Z744⟩,⟨(R u117 (R u103 Z1911 103) 117),Z6682,(R u117 (R u103 Z1911 103) 117),(R u117 (R u103 Z1911 103) 117)⟩,(R u57 Z2921 57),Z4114⟩⟩,⟨⟨⟨(R u68 Z166 68),Z4398,(R u68 Z166 68),(R u68 Z166 68)⟩,⟨Z1134,Z5565,Z1134,Z1134⟩,⟨(R u106 Z2188 106),(R Z7191 u16 16),(R u106 Z2188 106),(R u106 Z2188 106)⟩,(R Z3259 u119 119)⟩,⟨⟨(R u1 Z398 1),Z4730,(R u1 Z398 1),(R u1 Z398 1)⟩,⟨Z1394,Z5974,Z1394,Z1394⟩,⟨(R u103 Z2438 103),(R (R Z7444 u16 16) u30 30),(R u103 Z2438 103),(R u103 Z2438 103)⟩,Z3547⟩,⟨⟨(R u78 Z634 78),(R Z5061 u86 86),(R u78 Z634 78),(R u78 Z634 78)⟩,⟨(R u106 Z1743 106),(R Z6398 u64 64),(R u106 Z1743 106),(R u106 Z1743 106)⟩,⟨(R u53 Z2729 53),(R Z7702 u47 47),(R u53 Z2729 53),(R u53 Z2729 53)⟩,Z3835⟩,⟨⟨(R u65 Z845 65),Z5256,(R u65 Z845 65),(R u65 Z845 65)⟩,⟨Z1961,(R Z6787 u16 16),Z1961,Z1961⟩,(R u121 Z2943 121),(R Z4166 u86 86)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z4221,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R Z941 u27 27),(R (R Z5337 u90 90) u124 124),(R Z941 u27 27),(R Z941 u27 27)⟩,⟨(R (R u103 Z2027 103) u119 119),(R Z6934 u16 16),(R (R u103 Z2027 103) u119 119),(R (R u103 Z2027 103) u119 119)⟩,(R u121 Z3036 121)⟩,⟨⟨(R u65 Z218 65),Z4509,(R u65 Z218 65),(R u65 Z218 65)⟩,⟨(R Z1181 u119 119),Z5696,(R Z1181 u119 119),(R Z1181 u119 119)⟩,⟨Z2238,(R Z7294 u16 16),Z2238,Z2238⟩,Z3372⟩,⟨⟨(R u106 (R u78 Z473 78) 106),Z4936,(R u106 (R u78 Z473 78) 106),(R u106 (R u78 Z473 78) 106)⟩,⟨Z1496,Z6086,Z1496,Z1496⟩,⟨(R u121 (R u117 Z2544 117) 121),(R (R Z7480 u16 16) u47 47),(R u121 (R u117 Z2544 117) 121),(R u121 (R u117 Z2544 117) 121)⟩,Z3619⟩,⟨⟨(R u78 Z695 78),(R Z5113 u86 86),(R u78 Z695 78),(R u78 Z695 78)⟩,⟨(R u4 Z1825 4),Z6526,(R u4 Z1825 4),(R u4 Z1825 4)⟩,⟨(R u53 Z2763 53),(R Z7790 u64 64),(R u53 Z2763 53),(R u53 Z2763 53)⟩,Z3879⟩⟩,⟨⟨⟨(R u4 (R u1 Z37 1) 4),(R Z4260 u90 90),(R u4 (R u1 Z37 1) 4),(R u4 (R u1 Z37 1) 4)⟩,⟨(R u4 Z987 4),(R Z5392 u90 90),(R u4 Z987 4),(R u4 Z987 4)⟩,⟨(R u121 (R u106 Z2117 106) 121),(R Z6992 u30 30),(R u121 (R u106 Z2117 106) 121),(R u121 (R u106 Z2117 106) 121)⟩,(R u57 (R u53 Z3123 53) 57)⟩,⟨⟨(R Z307 u39 39),Z4630,(R Z307 u39 39),(R Z307 u39 39)⟩,⟨(R u121 (R u91 Z1277 91) 121),Z5809,(R u121 (R u91 Z1277 91) 121),(R u121 (R u91 Z1277 91) 121)⟩,⟨(R Z2319 u47 47),(R Z7400 u16 16),(R Z2319 u47 47),(R Z2319 u47 47)⟩,Z3418⟩,⟨⟨(R u4 Z554 4),Z4977,(R u4 Z554 4),(R u4 Z554 4)⟩,⟨(R u91 Z1590 91),(R Z6222 u47 47),(R u91 Z1590 91),(R u91 Z1590 91)⟩,⟨Z2610,(R Z7536 u47 47),Z2610,Z2610⟩,Z3719⟩,⟨⟨Z732,(R Z5170 u86 86),Z732,Z732⟩,⟨(R u68 Z1862 68),(R Z6618 u47 47),(R u68 Z1862 68),(R u68 Z1862 68)⟩,⟨(R u120 Z2904 120),(R (R Z7841 u47 47) u64 64),(R u120 Z2904 120),(R u120 Z2904 120)⟩,Z4076⟩⟩,⟨⟨⟨(R u4 Z154 4),(R Z4306 u90 90),(R u4 Z154 4),(R u4 Z154 4)⟩,⟨(R u53 Z1038 53),Z5530,(R u53 Z1038 53),(R u53 Z1038 53)⟩,⟨(R u106 Z2176 106),(R (R Z7079 u16 16) u47 47),(R u106 Z2176 106),(R u106 Z2176 106)⟩,Z3205⟩,⟨⟨(R u68 Z365 68),Z4692,(R u68 Z365 68),(R u68 Z365 68)⟩,⟨(R u91 Z1378 91),(R Z5860 u124 124),(R u91 Z1378 91),(R u91 Z1378 91)⟩,⟨Z2356,(R Z7430 u16 16),Z2356,Z2356⟩,Z3498⟩,⟨⟨Z615,Z5042,Z615,Z615⟩,⟨(R u1 Z1663 1),(R Z6334 u16 16),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R u120 Z2693 120),(R Z7659 u64 64),(R u120 Z2693 120),(R u120 Z2693 120)⟩,Z3775⟩,⟨⟨Z753,(R Z5207 u90 90),Z753,Z753⟩,⟨Z1924,(R Z6700 u64 64),Z1924,Z1924⟩,(R u57 Z2929 57),(R Z4122 u86 86)⟩⟩,⟨⟨⟨(R u68 Z170 68),(R Z4412 u124 124),(R u68 Z170 68),(R u68 Z170 68)⟩,⟨Z1150,Z5576,Z1150,Z1150⟩,⟨(R Z2212 u47 47),(R Z7196 u16 16),(R Z2212 u47 47),(R Z2212 u47 47)⟩,(R (R (R Z3313 u96 96) u112 112) u124 124)⟩,⟨⟨(R u65 Z415 65),(R Z4907 u86 86),(R u65 Z415 65),(R u65 Z415 65)⟩,⟨(R u32 Z1412 32),(R Z5990 u30 30),(R u32 Z1412 32),(R u32 Z1412 32)⟩,⟨(R u103 Z2442 103),(R (R Z7449 u16 16) u30 30),(R u103 Z2442 103),(R u103 Z2442 103)⟩,Z3566⟩,⟨⟨Z641,(R (R Z5070 u86 86) u124 124),Z641,Z641⟩,⟨(R u106 Z1755 106),Z6426,(R u106 Z1755 106),(R u106 Z1755 106)⟩,⟨(R u53 Z2736 53),(R (R Z7731 u47 47) u64 64),(R u53 Z2736 53),(R u53 Z2736 53)⟩,Z3854⟩,⟨⟨Z864,Z5283,Z864,Z864⟩,⟨Z1971,(R (R Z6792 u16 16) u64 64),Z1971,Z1971⟩,(R u57 Z2947 57),(R (R Z4178 u86 86) u124 124)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),(R Z4186 u86 86),(R u1 Z7 1),(R u1 Z7 1)⟩,⟨Z887,Z5291,Z887,Z887⟩,⟨Z1976,(R Z6862 u64 64),Z1976,Z1976⟩,(R u57 Z2955 57)⟩,⟨⟨Z175,Z4480,Z175,Z175⟩,⟨Z1157,(R Z5585 u124 124),Z1157,Z1157⟩,⟨Z2221,(R (R Z7201 u16 16) u64 64),Z2221,Z2221⟩,Z3331⟩,⟨⟨(R u65 Z427 65),(R Z4916 u86 86),(R u65 Z427 65),(R u65 Z427 65)⟩,⟨(R Z1469 u30 30),Z6010,(R Z1469 u30 30),(R Z1469 u30 30)⟩,⟨(R u103 Z2447 103),(R Z7455 u16 16),(R u103 Z2447 103),(R u103 Z2447 103)⟩,Z3589⟩,⟨⟨(R u78 Z682 78),(R (R Z5080 u86 86) u90 90),(R u78 Z682 78),(R u78 Z682 78)⟩,⟨(R Z1788 u39 39),Z6450,(R Z1788 u39 39),(R Z1788 u39 39)⟩,⟨(R u117 Z2747 117),(R Z7737 u30 30),(R u117 Z2747 117),(R u117 Z2747 117)⟩,Z3862⟩⟩,⟨⟨⟨(R u65 Z26 65),Z4234,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R u91 Z958 91),(R Z5357 u90 90),(R u91 Z958 91),(R u91 Z958 91)⟩,⟨(R u48 Z2045 48),(R Z6940 u16 16),(R u48 Z2045 48),(R u48 Z2045 48)⟩,(R u121 (R u91 Z3041 91) 121)⟩,⟨⟨(R Z250 u14 14),Z4592,(R Z250 u14 14),(R Z250 u14 14)⟩,⟨(R Z1205 u56 56),(R Z5705 u124 124),(R Z1205 u56 56),(R Z1205 u56 56)⟩,⟨(R u48 Z2248 48),(R Z7302 u16 16),(R u48 Z2248 48),(R u48 Z2248 48)⟩,Z3380⟩,⟨⟨(R Z517 u27 27),(R Z4946 u90 90),(R Z517 u27 27),(R Z517 u27 27)⟩,⟨(R (R (R Z1548 u86 86) u90 90) u96 96),(R Z6110 u16 16),(R (R (R Z1548 u86 86) u90 90) u96 96),(R (R (R Z1548 u86 86) u90 90) u96 96)⟩,⟨Z2581,(R (R Z7485 u16 16) u64 64),Z2581,Z2581⟩,Z3637⟩,⟨⟨(R u78 Z701 78),(R (R Z5135 u86 86) u124 124),(R u78 Z701 78),(R u78 Z701 78)⟩,⟨(R u4 Z1834 4),(R Z6550 u30 30),(R u4 Z1834 4),(R u4 Z1834 4)⟩,⟨(R u117 Z2785 117),(R Z7811 u64 64),(R u117 Z2785 117),(R u117 Z2785 117)⟩,Z3884⟩⟩,⟨⟨⟨(R u68 (R u65 Z64 65) 68),(R Z4282 u90 90),(R u68 (R u65 Z64 65) 68),(R u68 (R u65 Z64 65) 68)⟩,⟨(R u68 Z1004 68),(R Z5407 u90 90),(R u68 Z1004 68),(R u68 Z1004 68)⟩,⟨(R u121 Z2126 121),(R Z7021 u64 64),(R u121 Z2126 121),(R u121 Z2126 121)⟩,Z3158⟩,⟨⟨(R u103 Z323 103),Z4646,(R u103 Z323 103),(R u103 Z323 103)⟩,⟨(R Z1310 u30 30),(R Z5825 u124 124),(R Z1310 u30 30),(R Z1310 u30 30)⟩,⟨Z2330,(R (R Z7408 u16 16) u47 47),Z2330,Z2330⟩,Z3427⟩,⟨⟨(R u68 Z574 68),Z5001,(R u68 Z574 68),(R u68 Z574 68)⟩,⟨Z1595,(R Z6294 u16 16),Z1595,Z1595⟩,⟨Z2649,(R (R Z7596 u30 30) u64 64),Z2649,Z2649⟩,Z3735⟩,⟨⟨Z737,(R Z5182 u86 86),Z737,Z737⟩,⟨(R u53 Z1888 53),(R Z6650 u64 64),(R u53 Z1888 53),(R u53 Z1888 53)⟩,⟨(R u120 (R Z2909 u119 119) 120),(R Z7851 u64 64),(R u120 (R Z2909 u119 119) 120),(R u120 (R Z2909 u119 119) 120)⟩,Z4098⟩⟩,⟨⟨⟨(R u68 Z159 68),(R Z4312 u90 90),(R u68 Z159 68),(R u68 Z159 68)⟩,⟨(R u117 Z1069 117),(R Z5556 u124 124),(R u117 Z1069 117),(R u117 Z1069 117)⟩,⟨(R u106 Z2181 106),(R (R Z7136 u30 30) u64 64),(R u106 Z2181 106),(R u106 Z2181 106)⟩,(R (R Z3232 u47 47) u64 64)⟩,⟨⟨(R u68 Z373 68),Z4706,(R u68 Z373 68),(R u68 Z373 68)⟩,⟨(R u91 Z1387 91),Z5868,(R u91 Z1387 91),(R u91 Z1387 91)⟩,⟨Z2382,(R Z7436 u16 16),Z2382,Z2382⟩,Z3527⟩,⟨⟨(R u78 Z626 78),Z5049,(R u78 Z626 78),(R u78 Z626 78)⟩,⟨Z1706,Z6354,Z1706,Z1706⟩,⟨(R Z2716 u124 124),Z7683,(R Z2716 u124 124),(R Z2716 u124 124)⟩,Z3793⟩,⟨⟨(R u78 Z785 78),Z5230,(R u78 Z785 78),(R u78 Z785 78)⟩,⟨Z1939,(R Z6730 u64 64),Z1939,Z1939⟩,(R u121 Z2935 121),(R Z4134 u86 86)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),(R Z4191 u90 90),(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R Z913 u86 86),(R Z5311 u124 124),(R Z913 u86 86),(R Z913 u86 86)⟩,⟨(R u103 Z2010 103),(R Z6886 u16 16),(R u103 Z2010 103),(R u103 Z2010 103)⟩,Z2999⟩,⟨⟨(R u65 Z202 65),Z4492,(R u65 Z202 65),(R u65 Z202 65)⟩,⟨Z1163,(R Z5677 u124 124),Z1163,Z1163⟩,⟨Z2228,(R (R Z7256 u30 30) u64 64),Z2228,Z2228⟩,Z3341⟩,⟨⟨Z436,(R Z4921 u90 90),Z436,Z436⟩,⟨Z1473,(R Z6026 u64 64),Z1473,Z1473⟩,⟨(R (R u48 (R (R Z2477 u16 16) u47 47) 48) u64 64),(R Z7459 u16 16),(R (R u48 (R (R Z2477 u16 16) u47 47) 48) u64 64),(R (R u48 (R (R Z2477 u16 16) u47 47) 48) u64 64)⟩,Z3595⟩,⟨⟨(R u78 Z688 78),(R (R Z5087 u86 86) u90 90),(R u78 Z688 78),(R u78 Z688 78)⟩,⟨(R u103 Z1802 103),Z6474,(R u103 Z1802 103),(R u103 Z1802 103)⟩,⟨(R (R u117 Z2752 117) u119 119),(R (R Z7753 u30 30) u64 64),(R (R u117 Z2752 117) u119 119),(R (R u117 Z2752 117) u119 119)⟩,Z3868⟩⟩,⟨⟨⟨(R u65 Z30 65),Z4246,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R u4 Z973 4),(R Z5362 u90 90),(R u4 Z973 4),(R u4 Z973 4)⟩,⟨(R u120 (R u103 Z2066 103) 120),(R Z6944 u16 16),(R u120 (R u103 Z2066 103) 120),(R u120 (R u103 Z2066 103) 120)⟩,(R Z3074 u64 64)⟩,⟨⟨(R u78 Z263 78),(R Z4610 u124 124),(R u78 Z263 78),(R u78 Z263 78)⟩,⟨Z1235,Z5791,Z1235,Z1235⟩,⟨(R Z2266 u42 42),(R (R Z7306 u16 16) u64 64),(R Z2266 u42 42),(R Z2266 u42 42)⟩,Z3386⟩,⟨⟨(R u91 Z531 91),(R Z4951 u90 90),(R u91 Z531 91),(R u91 Z531 91)⟩,⟨(R u32 Z1557 32),Z6146,(R u32 Z1557 32),(R u32 Z1557 32)⟩,⟨Z2600,(R Z7502 u30 30),Z2600,Z2600⟩,Z3647⟩,⟨⟨Z705,(R Z5159 u86 86),Z705,Z705⟩,⟨(R u68 Z1848 68),(R (R Z6566 u30 30) u64 64),(R u68 Z1848 68),(R u68 Z1848 68)⟩,⟨(R u53 Z2821 53),Z7825,(R u53 Z2821 53),(R u53 Z2821 53)⟩,(R Z4050 u86 86)⟩⟩,⟨⟨⟨(R u4 (R u1 Z91 1) 4),(R Z4291 u90 90),(R u4 (R u1 Z91 1) 4),(R u4 (R u1 Z91 1) 4)⟩,⟨(R u68 Z1012 68),(R (R Z5416 u90 90) u124 124),(R u68 Z1012 68),(R u68 Z1012 68)⟩,⟨(R u106 Z2166 106),(R Z7038 u16 16),(R u106 Z2166 106),(R u106 Z2166 106)⟩,(R (R Z3181 u30 30) u64 64)⟩,⟨⟨(R u4 Z335 4),(R Z4682 u124 124),(R u4 Z335 4),(R u4 Z335 4)⟩,⟨(R u91 Z1368 91),Z5830,(R u91 Z1368 91),(R u91 Z1368 91)⟩,⟨Z2344,(R Z7414 u16 16),Z2344,Z2344⟩,Z3445⟩,⟨⟨(R u68 Z583 68),(R Z5026 u124 124),(R u68 Z583 68),(R u68 Z583 68)⟩,⟨Z1599,(R (R Z6310 u16 16) u30 30),Z1599,Z1599⟩,⟨Z2663,(R Z7632 u64 64),Z2663,Z2663⟩,Z3741⟩,⟨⟨Z741,(R (R Z5191 u86 86) u124 124),Z741,Z741⟩,⟨(R u117 Z1905 117),(R Z6662 u47 47),(R u117 Z1905 117),(R u117 Z1905 117)⟩,(R u57 Z2917 57),(R Z4110 u124 124)⟩⟩,⟨⟨⟨(R u68 Z163 68),Z4388,(R u68 Z163 68),(R u68 Z163 68)⟩,⟨(R Z1100 u30 30),Z5561,(R Z1100 u30 30),(R Z1100 u30 30)⟩,⟨(R u106 Z2185 106),Z7179,(R u106 Z2185 106),(R u106 Z2185 106)⟩,(R Z3237 u47 47)⟩,⟨⟨Z387,(R Z4726 u124 124),Z387,Z387⟩,⟨(R u91 Z1391 91),Z5962,(R u91 Z1391 91),(R u91 Z1391 91)⟩,⟨(R u106 (R u78 Z2392 78) 106),(R (R Z7441 u16 16) u47 47),(R u106 (R u78 Z2392 78) 106),(R u106 (R u78 Z2392 78) 106)⟩,Z3534⟩,⟨⟨(R u78 Z631 78),Z5056,(R u78 Z631 78),(R u78 Z631 78)⟩,⟨Z1735,Z6378,Z1735,Z1735⟩,⟨(R u53 Z2725 53),(R Z7693 u30 30),(R u53 Z2725 53),(R u53 Z2725 53)⟩,Z3823⟩,⟨⟨(R u1 Z814 1),Z5249,(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z1948,(R Z6782 u16 16),Z1948,Z1948⟩,(R u121 Z2939 121),(R Z4156 u86 86)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z4206,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨Z917,(R Z5332 u90 90),Z917,Z917⟩,⟨(R u103 Z2021 103),(R Z6917 u16 16),(R u103 Z2021 103),(R u103 Z2021 103)⟩,(R u57 Z3010 57)⟩,⟨⟨(R u65 Z212 65),(R Z4504 u124 124),(R u65 Z212 65),(R u65 Z212 65)⟩,⟨(R Z1178 u119 119),(R Z5684 u124 124),(R Z1178 u119 119),(R Z1178 u119 119)⟩,⟨Z2235,(R Z7289 u64 64),Z2235,Z2235⟩,Z3355⟩,⟨⟨(R (R Z465 u14 14) u42 42),Z4932,(R (R Z465 u14 14) u42 42),(R (R Z465 u14 14) u42 42)⟩,⟨Z1484,Z6050,Z1484,Z1484⟩,⟨(R u57 (R u53 Z2512 53) 57),(R (R Z7476 u16 16) u47 47),(R u57 (R u53 Z2512 53) 57),(R u57 (R u53 Z2512 53) 57)⟩,Z3615⟩,⟨⟨(R u78 Z692 78),(R Z5109 u86 86),(R u78 Z692 78),(R u78 Z692 78)⟩,⟨Z1815,(R Z6492 u64 64),Z1815,Z1815⟩,⟨(R u53 Z2760 53),(R (R Z7765 u30 30) u64 64),(R u53 Z2760 53),(R u53 Z2760 53)⟩,Z3876⟩⟩,⟨⟨⟨(R u65 Z34 65),Z4252,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R u4 Z982 4),(R Z5388 u90 90),(R u4 Z982 4),(R u4 Z982 4)⟩,⟨(R u57 Z2102 57),(R Z6970 u64 64),(R u57 Z2102 57),(R u57 Z2102 57)⟩,(R u57 (R u53 Z3110 53) 57)⟩,⟨⟨(R Z303 u39 39),Z4620,(R Z303 u39 39),(R Z303 u39 39)⟩,⟨(R u57 Z1254 57),(R Z5804 u124 124),(R u57 Z1254 57),(R u57 Z1254 57)⟩,⟨Z2304,(R Z7369 u64 64),Z2304,Z2304⟩,Z3413⟩,⟨⟨Z541,Z4973,Z541,Z541⟩,⟨Z1568,Z6202,Z1568,Z1568⟩,⟨Z2607,(R Z7519 u47 47),Z2607,Z2607⟩,Z3691⟩,⟨⟨Z722,(R Z5166 u86 86),Z722,Z722⟩,⟨(R u68 Z1857 68),Z6606,(R u68 Z1857 68),(R u68 Z1857 68)⟩,⟨(R u120 Z2901 120),Z7835,(R u120 Z2901 120),(R u120 Z2901 120)⟩,(R Z4060 u90 90)⟩⟩,⟨⟨⟨(R u68 (R u65 Z117 65) 68),(R (R Z4302 u90 90) u124 124),(R u68 (R u65 Z117 65) 68),(R u68 (R u65 Z117 65) 68)⟩,⟨Z1023,Z5526,Z1023,Z1023⟩,⟨(R u106 Z2173 106),(R Z7073 u16 16),(R u106 Z2173 106),(R u106 Z2173 106)⟩,Z3199⟩,⟨⟨(R u4 Z347 4),Z4689,(R u4 Z347 4),(R u4 Z347 4)⟩,⟨(R u91 Z1374 91),Z5837,(R u91 Z1374 91),(R u91 Z1374 91)⟩,⟨Z2348,(R Z7426 u16 16),Z2348,Z2348⟩,Z3489⟩,⟨⟨(R u68 Z590 68),(R Z5033 u124 124),(R u68 Z590 68),(R u68 Z590 68)⟩,⟨(R (R u32 (R (R Z1629 u16 16) u30 30) 32) u64 64),(R Z6322 u16 16),(R (R u32 (R (R Z1629 u16 16) u30 30) 32) u64 64),(R (R u32 (R (R Z1629 u16 16) u30 30) 32) u64 64)⟩,⟨Z2674,(R (R Z7649 u30 30) u47 47),Z2674,Z2674⟩,Z3760⟩,⟨⟨Z747,(R Z5200 u90 90),Z747,Z747⟩,⟨(R u117 (R u103 Z1913 103) 117),(R Z6688 u64 64),(R u117 (R u103 Z1913 103) 117),(R u117 (R u103 Z1913 103) 117)⟩,(R u57 Z2922 57),Z4116⟩⟩,⟨⟨⟨(R u68 Z167 68),Z4402,(R u68 Z167 68),(R u68 Z167 68)⟩,⟨Z1135,Z5572,Z1135,Z1135⟩,⟨Z2189,(R (R Z7192 u16 16) u30 30),Z2189,Z2189⟩,(R Z3261 u119 119)⟩,⟨⟨(R u1 Z401 1),Z4732,(R u1 Z401 1),(R u1 Z401 1)⟩,⟨(R u32 Z1406 32),Z5978,(R u32 Z1406 32),(R u32 Z1406 32)⟩,⟨Z2439,(R (R Z7446 u16 16) u30 30),Z2439,Z2439⟩,Z3550⟩,⟨⟨(R u78 Z635 78),(R Z5064 u86 86),(R u78 Z635 78),(R u78 Z635 78)⟩,⟨(R u106 Z1746 106),Z6402,(R u106 Z1746 106),(R u106 Z1746 106)⟩,⟨(R u53 Z2731 53),(R Z7709 u47 47),(R u53 Z2731 53),(R u53 Z2731 53)⟩,Z3837⟩,⟨⟨(R u65 Z849 65),Z5257,(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1963,(R Z6788 u16 16),Z1963,Z1963⟩,(R u121 Z2944 121),(R Z4168 u86 86)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z4222,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R Z942 u27 27),(R Z5338 u90 90),(R Z942 u27 27),(R Z942 u27 27)⟩,⟨(R (R u103 Z2028 103) u119 119),(R Z6935 u16 16),(R (R u103 Z2028 103) u119 119),(R (R u103 Z2028 103) u119 119)⟩,(R u121 Z3037 121)⟩,⟨⟨(R u65 Z219 65),Z4510,(R u65 Z219 65),(R u65 Z219 65)⟩,⟨Z1182,Z5697,Z1182,Z1182⟩,⟨Z2239,(R Z7295 u16 16),Z2239,Z2239⟩,Z3373⟩,⟨⟨Z493,(R Z4938 u90 90),Z493,Z493⟩,⟨Z1497,(R Z6090 u47 47),Z1497,Z1497⟩,⟨(R u121 (R u117 Z2550 117) 121),(R Z7481 u16 16),(R u121 (R u117 Z2550 117) 121),(R u121 (R u117 Z2550 117) 121)⟩,Z3620⟩,⟨⟨(R u78 Z697 78),(R Z5114 u86 86),(R u78 Z697 78),(R u78 Z697 78)⟩,⟨(R u4 Z1827 4),(R Z6530 u64 64),(R u4 Z1827 4),(R u4 Z1827 4)⟩,⟨(R u120 (R u117 Z2780 117) 120),(R Z7791 u47 47),(R u120 (R u117 Z2780 117) 120),(R u120 (R u117 Z2780 117) 120)⟩,Z3880⟩⟩,⟨⟨⟨(R u4 (R u1 Z38 1) 4),(R Z4266 u90 90),(R u4 (R u1 Z38 1) 4),(R u4 (R u1 Z38 1) 4)⟩,⟨(R u4 Z989 4),(R (R Z5394 u90 90) u124 124),(R u4 Z989 4),(R u4 Z989 4)⟩,⟨(R u121 (R u106 Z2119 106) 121),(R (R Z7000 u30 30) u64 64),(R u121 (R u106 Z2119 106) 121),(R u121 (R u106 Z2119 106) 121)⟩,(R u121 (R u117 Z3136 117) 121)⟩,⟨⟨(R u103 Z316 103),Z4632,(R u103 Z316 103),(R u103 Z316 103)⟩,⟨(R u121 Z1279 121),Z5810,(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨Z2320,(R (R Z7401 u16 16) u30 30),Z2320,Z2320⟩,Z3420⟩,⟨⟨(R u4 Z555 4),Z4978,(R u4 Z555 4),(R u4 Z555 4)⟩,⟨(R u91 Z1591 91),(R Z6232 u64 64),(R u91 Z1591 91),(R u91 Z1591 91)⟩,⟨Z2611,(R Z7560 u64 64),Z2611,Z2611⟩,Z3721⟩,⟨⟨Z733,(R Z5171 u86 86),Z733,Z733⟩,⟨(R u68 Z1863 68),Z6622,(R u68 Z1863 68),(R u68 Z1863 68)⟩,⟨(R u120 Z2905 120),(R Z7845 u64 64),(R u120 Z2905 120),(R u120 Z2905 120)⟩,Z4086⟩⟩,⟨⟨⟨(R u4 Z155 4),(R Z4308 u90 90),(R u4 Z155 4),(R u4 Z155 4)⟩,⟨(R u117 Z1062 117),Z5531,(R u117 Z1062 117),(R u117 Z1062 117)⟩,⟨(R u106 Z2177 106),(R Z7080 u16 16),(R u106 Z2177 106),(R u106 Z2177 106)⟩,Z3206⟩,⟨⟨(R u68 Z366 68),(R Z4698 u124 124),(R u68 Z366 68),(R u68 Z366 68)⟩,⟨(R u91 Z1379 91),(R Z5861 u124 124),(R u91 Z1379 91),(R u91 Z1379 91)⟩,⟨(R u48 Z2362 48),(R Z7432 u16 16),(R u48 Z2362 48),(R u48 Z2362 48)⟩,Z3500⟩,⟨⟨Z618,(R Z5044 u124 124),Z618,Z618⟩,⟨(R u65 Z1689 65),(R (R Z6338 u16 16) u47 47),(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨(R u120 Z2698 120),(R Z7666 u64 64),(R u120 Z2698 120),(R u120 Z2698 120)⟩,Z3776⟩,⟨⟨Z754,Z5223,Z754,Z754⟩,⟨Z1931,(R Z6702 u47 47),Z1931,Z1931⟩,(R u121 Z2930 121),(R (R Z4125 u86 86) u90 90)⟩⟩,⟨⟨⟨(R u68 Z171 68),Z4416,(R u68 Z171 68),(R u68 Z171 68)⟩,⟨Z1151,(R Z5578 u124 124),Z1151,Z1151⟩,⟨Z2213,(R Z7197 u16 16),Z2213,Z2213⟩,Z3317⟩,⟨⟨(R u65 Z418 65),(R Z4909 u86 86),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R u32 Z1413 32),Z5994,(R u32 Z1413 32),(R u32 Z1413 32)⟩,⟨Z2443,(R (R (R Z7450 u16 16) u30 30) u47 47),Z2443,Z2443⟩,Z3568⟩,⟨⟨Z651,(R Z5072 u86 86),Z651,Z651⟩,⟨Z1761,Z6430,Z1761,Z1761⟩,⟨(R u117 Z2738 117),(R Z7733 u30 30),(R u117 Z2738 117),(R u117 Z2738 117)⟩,Z3858⟩,⟨⟨Z875,Z5284,Z875,Z875⟩,⟨Z1972,(R Z6828 u64 64),Z1972,Z1972⟩,(R u57 Z2948 57),(R (R Z4180 u86 86) u124 124)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),(R Z4187 u86 86),(R u1 Z8 1),(R u1 Z8 1)⟩,⟨Z888,Z5302,Z888,Z888⟩,⟨(R u103 Z2005 103),(R Z6873 u64 64),(R u103 Z2005 103),(R u103 Z2005 103)⟩,(R u121 Z2977 121)⟩,⟨⟨(R u1 Z176 1),Z4482,(R u1 Z176 1),(R u1 Z176 1)⟩,⟨Z1158,Z5586,Z1158,Z1158⟩,⟨Z2222,(R Z7226 u64 64),Z2222,Z2222⟩,Z3335⟩,⟨⟨(R u65 Z428 65),(R (R Z4918 u86 86) u124 124),(R u65 Z428 65),(R u65 Z428 65)⟩,⟨(R Z1470 u30 30),Z6014,(R Z1470 u30 30),(R Z1470 u30 30)⟩,⟨(R Z2450 u112 112),(R Z7456 u16 16),(R Z2450 u112 112),(R Z2450 u112 112)⟩,Z3591⟩,⟨⟨(R u78 Z684 78),(R (R Z5082 u86 86) u90 90),(R u78 Z684 78),(R u78 Z684 78)⟩,⟨Z1789,(R Z6454 u30 30),Z1789,Z1789⟩,⟨(R u117 Z2748 117),(R Z7739 u30 30),(R u117 Z2748 117),(R u117 Z2748 117)⟩,Z3863⟩⟩,⟨⟨⟨(R u65 Z27 65),Z4236,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R u91 Z961 91),(R Z5358 u90 90),(R u91 Z961 91),(R u91 Z961 91)⟩,⟨(R (R Z2053 u39 39) u56 56),(R Z6941 u16 16),(R (R Z2053 u39 39) u56 56),(R (R Z2053 u39 39) u56 56)⟩,Z3061⟩,⟨⟨Z251,Z4598,Z251,Z251⟩,⟨(R u120 Z1215 120),(R Z5706 u124 124),(R u120 Z1215 120),(R u120 Z1215 120)⟩,⟨(R u48 Z2249 48),(R Z7303 u16 16),(R u48 Z2249 48),(R u48 Z2249 48)⟩,Z3382⟩,⟨⟨(R Z519 u27 27),(R Z4947 u90 90),(R Z519 u27 27),(R Z519 u27 27)⟩,⟨Z1553,(R Z6130 u30 30),Z1553,Z1553⟩,⟨Z2582,(R (R (R Z7487 u16 16) u47 47) u64 64),Z2582,Z2582⟩,Z3641⟩,⟨⟨(R u78 Z702 78),(R Z5136 u86 86),(R u78 Z702 78),(R u78 Z702 78)⟩,⟨(R u4 Z1836 4),(R Z6554 u30 30),(R u4 Z1836 4),(R u4 Z1836 4)⟩,⟨(R u117 Z2787 117),(R Z7814 u64 64),(R u117 Z2787 117),(R u117 Z2787 117)⟩,Z3885⟩⟩,⟨⟨⟨(R u68 (R u65 Z65 65) 68),(R Z4284 u90 90),(R u68 (R u65 Z65 65) 68),(R u68 (R u65 Z65 65) 68)⟩,⟨(R u68 Z1006 68),(R (R Z5409 u90 90) u124 124),(R u68 Z1006 68),(R u68 Z1006 68)⟩,⟨(R u121 Z2128 121),(R Z7030 u64 64),(R u121 Z2128 121),(R u121 Z2128 121)⟩,Z3175⟩,⟨⟨(R u103 Z327 103),Z4648,(R u103 Z327 103),(R u103 Z327 103)⟩,⟨(R Z1311 u30 30),Z5826,(R Z1311 u30 30),(R Z1311 u30 30)⟩,⟨Z2334,(R Z7409 u16 16),Z2334,Z2334⟩,Z3428⟩,⟨⟨(R u68 Z577 68),Z5021,(R u68 Z577 68),(R u68 Z577 68)⟩,⟨(R u91 Z1596 91),(R Z6298 u16 16),(R u91 Z1596 91),(R u91 Z1596 91)⟩,⟨Z2659,(R Z7602 u47 47),Z2659,Z2659⟩,Z3737⟩,⟨⟨Z738,(R Z5185 u86 86),Z738,Z738⟩,⟨(R u53 Z1891 53),(R Z6652 u64 64),(R u53 Z1891 53),(R u53 Z1891 53)⟩,(R u120 (R Z2910 u119 119) 120),Z4102⟩⟩,⟨⟨⟨(R u68 Z160 68),Z4376,(R u68 Z160 68),(R u68 Z160 68)⟩,⟨(R Z1070 u86 86),Z5557,(R Z1070 u86 86),(R Z1070 u86 86)⟩,⟨(R u106 Z2182 106),(R Z7142 u47 47),(R u106 Z2182 106),(R u106 Z2182 106)⟩,(R Z3233 u64 64)⟩,⟨⟨(R u68 Z377 68),Z4708,(R u68 Z377 68),(R u68 Z377 68)⟩,⟨(R u91 Z1388 91),(R Z5872 u124 124),(R u91 Z1388 91),(R u91 Z1388 91)⟩,⟨(R u78 Z2383 78),(R Z7438 u16 16),(R u78 Z2383 78),(R u78 Z2383 78)⟩,Z3528⟩,⟨⟨(R u78 Z627 78),Z5050,(R u78 Z627 78),(R u78 Z627 78)⟩,⟨Z1712,Z6358,Z1712,Z1712⟩,⟨(R u53 Z2721 53),(R Z7684 u64 64),(R u53 Z2721 53),(R u53 Z2721 53)⟩,Z3801⟩,⟨⟨(R u78 Z786 78),(R Z5232 u124 124),(R u78 Z786 78),(R u78 Z786 78)⟩,⟨Z1942,(R Z6733 u16 16),Z1942,Z1942⟩,(R u121 Z2936 121),(R Z4142 u86 86)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),(R Z4192 u90 90),(R u1 Z13 1),(R u1 Z13 1)⟩,⟨(R Z914 u90 90),Z5312,(R Z914 u90 90),(R Z914 u90 90)⟩,⟨(R u103 Z2012 103),(R Z6900 u64 64),(R u103 Z2012 103),(R u103 Z2012 103)⟩,(R u57 Z3000 57)⟩,⟨⟨(R u65 Z206 65),Z4494,(R u65 Z206 65),(R u65 Z206 65)⟩,⟨Z1167,Z5678,Z1167,Z1167⟩,⟨Z2230,(R Z7264 u64 64),Z2230,Z2230⟩,Z3351⟩,⟨⟨Z440,Z4923,Z440,Z440⟩,⟨Z1475,Z6030,Z1475,Z1475⟩,⟨(R (R u48 (R (R Z2478 u16 16) u47 47) 48) u64 64),(R (R Z7460 u16 16) u64 64),(R (R u48 (R (R Z2478 u16 16) u47 47) 48) u64 64),(R (R u48 (R (R Z2478 u16 16) u47 47) 48) u64 64)⟩,Z3596⟩,⟨⟨(R u78 Z689 78),(R Z5103 u86 86),(R u78 Z689 78),(R u78 Z689 78)⟩,⟨(R u103 Z1803 103),Z6478,(R u103 Z1803 103),(R u103 Z1803 103)⟩,⟨Z2753,(R (R Z7758 u30 30) u64 64),Z2753,Z2753⟩,Z3873⟩⟩,⟨⟨⟨(R u65 Z31 65),Z4248,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u4 Z976 4),(R Z5382 u90 90),(R u4 Z976 4),(R u4 Z976 4)⟩,⟨(R u120 Z2072 120),(R (R Z6945 u16 16) u64 64),(R u120 Z2072 120),(R u120 Z2072 120)⟩,(R Z3075 u64 64)⟩,⟨⟨(R Z277 u86 86),(R Z4611 u124 124),(R Z277 u86 86),(R Z277 u86 86)⟩,⟨(R u57 Z1242 57),(R Z5793 u124 124),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨(R u106 Z2272 106),(R Z7342 u64 64),(R u106 Z2272 106),(R u106 Z2272 106)⟩,Z3388⟩,⟨⟨Z532,Z4967,Z532,Z532⟩,⟨(R u32 Z1561 32),(R Z6158 u47 47),(R u32 Z1561 32),(R u32 Z1561 32)⟩,⟨Z2601,Z7503,Z2601,Z2601⟩,Z3651⟩,⟨⟨Z716,(R (R Z5162 u86 86) u124 124),Z716,Z716⟩,⟨(R u68 Z1851 68),(R (R Z6568 u30 30) u64 64),(R u68 Z1851 68),(R u68 Z1851 68)⟩,⟨(R u120 Z2896 120),(R Z7826 u64 64),(R u120 Z2896 120),(R u120 Z2896 120)⟩,(R Z4052 u86 86)⟩⟩,⟨⟨⟨(R u4 (R u1 Z92 1) 4),(R Z4294 u90 90),(R u4 (R u1 Z92 1) 4),(R u4 (R u1 Z92 1) 4)⟩,⟨(R u68 Z1013 68),(R Z5417 u90 90),(R u68 Z1013 68),(R u68 Z1013 68)⟩,⟨(R u106 Z2167 106),(R Z7053 u16 16),(R u106 Z2167 106),(R u106 Z2167 106)⟩,(R (R Z3182 u30 30) u64 64)⟩,⟨⟨(R u4 Z340 4),(R Z4683 u124 124),(R u4 Z340 4),(R u4 Z340 4)⟩,⟨(R u91 Z1370 91),Z5831,(R u91 Z1370 91),(R u91 Z1370 91)⟩,⟨Z2345,(R Z7423 u16 16),Z2345,Z2345⟩,Z3446⟩,⟨⟨(R u68 Z586 68),Z5027,(R u68 Z586 68),(R u68 Z586 68)⟩,⟨(R Z1603 u96 96),(R (R Z6312 u16 16) u30 30),(R Z1603 u96 96),(R Z1603 u96 96)⟩,⟨(R Z2665 u119 119),Z7634,(R Z2665 u119 119),(R Z2665 u119 119)⟩,Z3756⟩,⟨⟨Z742,(R Z5192 u86 86),Z742,Z742⟩,⟨(R u117 Z1907 117),Z6666,(R u117 Z1907 117),(R u117 Z1907 117)⟩,(R u57 Z2918 57),(R Z4111 u124 124)⟩⟩,⟨⟨⟨(R u68 Z164 68),Z4390,(R u68 Z164 68),(R u68 Z164 68)⟩,⟨(R Z1101 u30 30),(R Z5563 u124 124),(R Z1101 u30 30),(R Z1101 u30 30)⟩,⟨(R u106 Z2186 106),(R Z7187 u64 64),(R u106 Z2186 106),(R u106 Z2186 106)⟩,Z3247⟩,⟨⟨(R u1 Z389 1),(R Z4727 u124 124),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R u91 Z1392 91),Z5966,(R u91 Z1392 91),(R u91 Z1392 91)⟩,⟨(R u106 (R u78 Z2393 78) 106),(R Z7442 u16 16),(R u106 (R u78 Z2393 78) 106),(R u106 (R u78 Z2393 78) 106)⟩,Z3538⟩,⟨⟨(R u78 Z632 78),(R (R Z5057 u86 86) u90 90),(R u78 Z632 78),(R u78 Z632 78)⟩,⟨(R Z1736 u42 42),Z6386,(R Z1736 u42 42),(R Z1736 u42 42)⟩,⟨(R u53 Z2726 53),(R Z7695 u30 30),(R u53 Z2726 53),(R u53 Z2726 53)⟩,Z3830⟩,⟨⟨(R u65 Z840 65),Z5250,(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z1949,(R (R Z6783 u16 16) u30 30),Z1949,Z1949⟩,(R u121 Z2940 121),(R Z4158 u86 86)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z4218,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨(R Z938 u27 27),(R Z5334 u90 90),(R Z938 u27 27),(R Z938 u27 27)⟩,⟨(R (R u103 Z2024 103) u119 119),(R Z6931 u64 64),(R (R u103 Z2024 103) u119 119),(R (R u103 Z2024 103) u119 119)⟩,(R u57 Z3011 57)⟩,⟨⟨(R u65 Z213 65),Z4506,(R u65 Z213 65),(R u65 Z213 65)⟩,⟨(R Z1179 u119 119),Z5686,(R Z1179 u119 119),(R Z1179 u119 119)⟩,⟨Z2236,(R (R Z7291 u47 47) u64 64),Z2236,Z2236⟩,Z3357⟩,⟨⟨(R (R Z466 u14 14) u42 42),(R Z4934 u124 124),(R (R Z466 u14 14) u42 42),(R (R Z466 u14 14) u42 42)⟩,⟨Z1487,Z6070,Z1487,Z1487⟩,⟨(R u57 (R u53 Z2518 53) 57),(R Z7477 u16 16),(R u57 (R u53 Z2518 53) 57),(R u57 (R u53 Z2518 53) 57)⟩,Z3616⟩,⟨⟨(R u78 Z693 78),(R Z5110 u86 86),(R u78 Z693 78),(R u78 Z693 78)⟩,⟨Z1818,(R Z6494 u30 30),Z1818,Z1818⟩,⟨(R u53 Z2761 53),(R (R (R Z7767 u30 30) u47 47) u64 64),(R u53 Z2761 53),(R u53 Z2761 53)⟩,Z3877⟩⟩,⟨⟨⟨Z35,(R Z4258 u90 90),Z35,Z35⟩,⟨(R u4 Z984 4),(R Z5389 u90 90),(R u4 Z984 4),(R u4 Z984 4)⟩,⟨(R u121 (R u106 Z2112 106) 121),(R Z6981 u64 64),(R u121 (R u106 Z2112 106) 121),(R u121 (R u106 Z2112 106) 121)⟩,(R u57 (R u53 Z3116 53) 57)⟩,⟨⟨(R Z304 u39 39),Z4626,(R Z304 u39 39),(R Z304 u39 39)⟩,⟨(R u121 (R u91 Z1274 91) 121),Z5806,(R u121 (R u91 Z1274 91) 121),(R u121 (R u91 Z1274 91) 121)⟩,⟨(R Z2316 u47 47),(R Z7394 u64 64),(R Z2316 u47 47),(R Z2316 u47 47)⟩,Z3415⟩,⟨⟨Z546,Z4974,Z546,Z546⟩,⟨Z1569,Z6206,Z1569,Z1569⟩,⟨Z2608,(R Z7522 u30 30),Z2608,Z2608⟩,Z3716⟩,⟨⟨(R (R Z729 u16 16) u47 47),(R Z5167 u86 86),(R (R Z729 u16 16) u47 47),(R (R Z729 u16 16) u47 47)⟩,⟨(R u68 Z1859 68),Z6610,(R u68 Z1859 68),(R u68 Z1859 68)⟩,⟨(R u120 Z2902 120),(R Z7836 u64 64),(R u120 Z2902 120),(R u120 Z2902 120)⟩,Z4068⟩⟩,⟨⟨⟨(R u68 (R u65 Z118 65) 68),(R (R Z4303 u90 90) u124 124),(R u68 (R u65 Z118 65) 68),(R u68 (R u65 Z118 65) 68)⟩,⟨(R u53 Z1027 53),Z5527,(R u53 Z1027 53),(R u53 Z1027 53)⟩,⟨(R u106 Z2174 106),(R Z7077 u16 16),(R u106 Z2174 106),(R u106 Z2174 106)⟩,Z3200⟩,⟨⟨(R u4 Z353 4),Z4690,(R u4 Z353 4),(R u4 Z353 4)⟩,⟨(R u91 Z1375 91),(R Z5854 u124 124),(R u91 Z1375 91),(R u91 Z1375 91)⟩,⟨(R u48 Z2350 48),(R Z7428 u16 16),(R u48 Z2350 48),(R u48 Z2350 48)⟩,Z3491⟩,⟨⟨(R u68 Z592 68),Z5034,(R u68 Z592 68),(R u68 Z592 68)⟩,⟨(R (R u32 (R (R Z1630 u16 16) u30 30) 32) u64 64),(R Z6326 u16 16),(R (R u32 (R (R Z1630 u16 16) u30 30) 32) u64 64),(R (R u32 (R (R Z1630 u16 16) u30 30) 32) u64 64)⟩,⟨Z2675,(R (R Z7651 u30 30) u64 64),Z2675,Z2675⟩,Z3762⟩,⟨⟨Z749,(R (R Z5205 u90 90) u124 124),Z749,Z749⟩,⟨(R u117 Z1914 117),Z6694,(R u117 Z1914 117),(R u117 Z1914 117)⟩,(R u57 Z2927 57),Z4118⟩⟩,⟨⟨⟨(R u68 Z168 68),Z4404,(R u68 Z168 68),(R u68 Z168 68)⟩,⟨Z1137,(R Z5574 u124 124),Z1137,Z1137⟩,⟨Z2198,(R Z7193 u16 16),Z2198,Z2198⟩,(R Z3263 u119 119)⟩,⟨⟨(R u1 Z404 1),(R Z4904 u86 86),(R u1 Z404 1),(R u1 Z404 1)⟩,⟨(R u32 Z1407 32),Z5982,(R u32 Z1407 32),(R u32 Z1407 32)⟩,⟨Z2440,(R (R Z7447 u16 16) u30 30),Z2440,Z2440⟩,Z3563⟩,⟨⟨Z637,(R Z5065 u86 86),Z637,Z637⟩,⟨(R u106 Z1749 106),Z6406,(R u106 Z1749 106),(R u106 Z1749 106)⟩,⟨(R u53 Z2732 53),(R Z7720 u47 47),(R u53 Z2732 53),(R u53 Z2732 53)⟩,Z3840⟩,⟨⟨(R u65 Z854 65),Z5277,(R u65 Z854 65),(R u65 Z854 65)⟩,⟨Z1968,(R Z6789 u16 16),Z1968,Z1968⟩,(R u121 Z2945 121),(R Z4170 u86 86)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z4223,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u91 Z948 91),(R Z5339 u90 90),(R u91 Z948 91),(R u91 Z948 91)⟩,⟨(R (R u103 Z2029 103) u119 119),(R (R Z6936 u16 16) u30 30),(R (R u103 Z2029 103) u119 119),(R (R u103 Z2029 103) u119 119)⟩,(R u121 (R u91 Z3038 91) 121)⟩,⟨⟨Z225,Z4511,Z225,Z225⟩,⟨(R u32 Z1184 32),(R Z5699 u124 124),(R u32 Z1184 32),(R u32 Z1184 32)⟩,⟨Z2240,(R Z7296 u16 16),Z2240,Z2240⟩,Z3375⟩,⟨⟨Z500,(R Z4940 u90 90),Z500,Z500⟩,⟨Z1498,Z6094,Z1498,Z1498⟩,⟨(R u121 (R u117 Z2551 117) 121),(R (R Z7482 u16 16) u64 64),(R u121 (R u117 Z2551 117) 121),(R u121 (R u117 Z2551 117) 121)⟩,Z3632⟩,⟨⟨(R u78 Z698 78),(R Z5129 u86 86),(R u78 Z698 78),(R u78 Z698 78)⟩,⟨(R u4 Z1828 4),(R Z6538 u30 30),(R u4 Z1828 4),(R u4 Z1828 4)⟩,⟨(R u120 (R u117 Z2781 117) 120),(R Z7793 u64 64),(R u120 (R u117 Z2781 117) 120),(R u120 (R u117 Z2781 117) 120)⟩,Z3881⟩⟩,⟨⟨⟨(R u4 (R u1 Z39 1) 4),(R Z4268 u90 90),(R u4 (R u1 Z39 1) 4),(R u4 (R u1 Z39 1) 4)⟩,⟨(R u4 Z990 4),(R Z5395 u90 90),(R u4 Z990 4),(R u4 Z990 4)⟩,⟨(R u121 Z2121 121),(R Z7006 u47 47),(R u121 Z2121 121),(R u121 Z2121 121)⟩,(R u121 (R u117 Z3142 117) 121)⟩,⟨⟨(R u103 Z317 103),(R Z4638 u124 124),(R u103 Z317 103),(R u103 Z317 103)⟩,⟨(R u121 Z1280 121),(R Z5814 u124 124),(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨(R Z2321 u47 47),(R Z7402 u16 16),(R Z2321 u47 47),(R Z2321 u47 47)⟩,Z3422⟩,⟨⟨(R u4 Z560 4),Z4993,(R u4 Z560 4),(R u4 Z560 4)⟩,⟨(R u91 Z1592 91),(R Z6234 u16 16),(R u91 Z1592 91),(R u91 Z1592 91)⟩,⟨Z2613,(R Z7563 u64 64),Z2613,Z2613⟩,Z3722⟩,⟨⟨Z734,(R Z5178 u86 86),Z734,Z734⟩,⟨(R u68 Z1864 68),(R Z6626 u64 64),(R u68 Z1864 68),(R u68 Z1864 68)⟩,⟨(R u120 (R Z2906 u119 119) 120),(R (R Z7847 u47 47) u64 64),(R u120 (R Z2906 u119 119) 120),(R u120 (R Z2906 u119 119) 120)⟩,Z4088⟩⟩,⟨⟨⟨(R u4 Z156 4),(R Z4309 u90 90),(R u4 Z156 4),(R u4 Z156 4)⟩,⟨(R u117 Z1064 117),Z5551,(R u117 Z1064 117),(R u117 Z1064 117)⟩,⟨(R u106 Z2178 106),(R (R Z7081 u16 16) u64 64),(R u106 Z2178 106),(R u106 Z2178 106)⟩,Z3207⟩,⟨⟨(R u68 Z367 68),(R Z4700 u124 124),(R u68 Z367 68),(R u68 Z367 68)⟩,⟨(R u91 Z1381 91),Z5862,(R u91 Z1381 91),(R u91 Z1381 91)⟩,⟨(R u106 Z2379 106),(R (R Z7433 u16 16) u64 64),(R u106 Z2379 106),(R u106 Z2379 106)⟩,Z3501⟩,⟨⟨Z619,Z5045,Z619,Z619⟩,⟨(R u65 Z1692 65),(R Z6342 u16 16),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R u120 Z2699 120),(R Z7672 u64 64),(R u120 Z2699 120),(R u120 Z2699 120)⟩,Z3778⟩,⟨⟨Z755,Z5226,Z755,Z755⟩,⟨Z1933,(R (R Z6706 u47 47) u64 64),Z1933,Z1933⟩,(R u121 Z2932 121),(R (R Z4126 u86 86) u90 90)⟩⟩,⟨⟨⟨(R u68 Z172 68),Z4420,(R u68 Z172 68),(R u68 Z172 68)⟩,⟨Z1153,Z5579,Z1153,Z1153⟩,⟨Z2216,(R Z7198 u16 16),Z2216,Z2216⟩,Z3319⟩,⟨⟨(R u65 Z421 65),(R Z4912 u86 86),(R u65 Z421 65),(R u65 Z421 65)⟩,⟨(R Z1418 u27 27),Z5998,(R Z1418 u27 27),(R Z1418 u27 27)⟩,⟨(R u103 Z2444 103),(R (R Z7451 u16 16) u30 30),(R u103 Z2444 103),(R u103 Z2444 103)⟩,Z3569⟩,⟨⟨(R u78 Z679 78),(R (R Z5074 u86 86) u90 90),(R u78 Z679 78),(R u78 Z679 78)⟩,⟨Z1765,(R Z6438 u47 47),Z1765,Z1765⟩,⟨(R u117 Z2739 117),(R Z7734 u30 30),(R u117 Z2739 117),(R u117 Z2739 117)⟩,Z3859⟩,⟨⟨Z879,Z5286,Z879,Z879⟩,⟨Z1973,(R Z6836 u47 47),Z1973,Z1973⟩,(R u57 Z2950 57),(R Z4182 u86 86)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),(R Z4188 u86 86),(R u1 Z9 1),(R u1 Z9 1)⟩,⟨Z894,Z5306,Z894,Z894⟩,⟨(R u103 Z2007 103),(R Z6877 u64 64),(R u103 Z2007 103),(R u103 Z2007 103)⟩,(R u121 (R u106 Z2978 106) 121)⟩,⟨⟨(R u1 Z180 1),Z4484,(R u1 Z180 1),(R u1 Z180 1)⟩,⟨Z1160,Z5672,Z1160,Z1160⟩,⟨Z2223,(R Z7237 u64 64),Z2223,Z2223⟩,Z3337⟩,⟨⟨(R u65 Z430 65),(R Z4919 u86 86),(R u65 Z430 65),(R u65 Z430 65)⟩,⟨(R Z1471 u30 30),(R Z6018 u47 47),(R Z1471 u30 30),(R Z1471 u30 30)⟩,⟨(R u48 Z2465 48),(R Z7457 u16 16),(R u48 Z2465 48),(R u48 Z2465 48)⟩,Z3593⟩,⟨⟨(R u78 Z686 78),(R (R (R Z5085 u86 86) u90 90) u124 124),(R u78 Z686 78),(R u78 Z686 78)⟩,⟨(R u103 Z1796 103),Z6462,(R u103 Z1796 103),(R u103 Z1796 103)⟩,⟨(R u117 Z2750 117),(R (R Z7740 u30 30) u64 64),(R u117 Z2750 117),(R u117 Z2750 117)⟩,Z3864⟩⟩,⟨⟨⟨(R u65 Z28 65),(R Z4242 u124 124),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z966,(R (R Z5360 u90 90) u124 124),Z966,Z966⟩,⟨(R u120 (R u103 Z2059 103) 120),(R Z6942 u16 16),(R u120 (R u103 Z2059 103) 120),(R u120 (R u103 Z2059 103) 120)⟩,Z3072⟩,⟨⟨(R Z253 u14 14),Z4600,(R Z253 u14 14),(R Z253 u14 14)⟩,⟨(R u120 Z1218 120),Z5707,(R u120 Z1218 120),(R u120 Z1218 120)⟩,⟨(R u48 Z2259 48),(R (R Z7304 u16 16) u47 47),(R u48 Z2259 48),(R u48 Z2259 48)⟩,Z3384⟩,⟨⟨(R u91 Z525 91),(R (R Z4949 u90 90) u124 124),(R u91 Z525 91),(R u91 Z525 91)⟩,⟨(R u32 Z1555 32),Z6138,(R u32 Z1555 32),(R u32 Z1555 32)⟩,⟨Z2585,Z7499,Z2585,Z2585⟩,Z3642⟩,⟨⟨(R u78 Z703 78),(R Z5137 u86 86),(R u78 Z703 78),(R u78 Z703 78)⟩,⟨(R u4 Z1837 4),(R (R Z6558 u30 30) u47 47),(R u4 Z1837 4),(R u4 Z1837 4)⟩,⟨(R u53 Z2817 53),Z7818,(R u53 Z2817 53),(R u53 Z2817 53)⟩,Z3886⟩⟩,⟨⟨⟨(R u4 (R u1 Z89 1) 4),(R Z4289 u90 90),(R u4 (R u1 Z89 1) 4),(R u4 (R u1 Z89 1) 4)⟩,⟨(R u68 Z1008 68),(R Z5411 u90 90),(R u68 Z1008 68),(R u68 Z1008 68)⟩,⟨(R u106 Z2163 106),(R Z7033 u64 64),(R u106 Z2163 106),(R u106 Z2163 106)⟩,(R Z3179 u64 64)⟩,⟨⟨Z328,Z4674,Z328,Z328⟩,⟨(R Z1313 u30 30),Z5827,(R Z1313 u30 30),(R Z1313 u30 30)⟩,⟨Z2336,(R Z7411 u16 16),Z2336,Z2336⟩,Z3430⟩,⟨⟨(R u68 Z580 68),Z5023,(R u68 Z580 68),(R u68 Z580 68)⟩,⟨(R u91 Z1597 91),(R Z6302 u16 16),(R u91 Z1597 91),(R u91 Z1597 91)⟩,⟨(R Z2660 u119 119),(R Z7626 u64 64),(R Z2660 u119 119),(R Z2660 u119 119)⟩,Z3738⟩,⟨⟨Z739,(R Z5186 u86 86),Z739,Z739⟩,⟨(R u117 (R u103 Z1900 103) 117),Z6654,(R u117 (R u103 Z1900 103) 117),(R u117 (R u103 Z1900 103) 117)⟩,(R u57 Z2914 57),Z4104⟩⟩,⟨⟨⟨(R u68 Z161 68),Z4386,(R u68 Z161 68),(R u68 Z161 68)⟩,⟨Z1088,Z5558,Z1088,Z1088⟩,⟨(R u106 Z2183 106),(R Z7166 u64 64),(R u106 Z2183 106),(R u106 Z2183 106)⟩,(R (R Z3234 u47 47) u64 64)⟩,⟨⟨(R u68 Z378 68),(R Z4722 u124 124),(R u68 Z378 68),(R u68 Z378 68)⟩,⟨(R u91 Z1389 91),(R Z5895 u16 16),(R u91 Z1389 91),(R u91 Z1389 91)⟩,⟨(R u78 Z2384 78),(R Z7439 u16 16),(R u78 Z2384 78),(R u78 Z2384 78)⟩,Z3530⟩,⟨⟨(R u78 Z628 78),(R Z5054 u124 124),(R u78 Z628 78),(R u78 Z628 78)⟩,⟨Z1724,(R Z6362 u30 30),Z1724,Z1724⟩,⟨(R u53 Z2722 53),(R (R Z7686 u47 47) u64 64),(R u53 Z2722 53),(R u53 Z2722 53)⟩,Z3803⟩,⟨⟨(R (R Z809 u96 96) u112 112),Z5233,(R (R Z809 u96 96) u112 112),(R (R Z809 u96 96) u112 112)⟩,⟨Z1944,Z6734,Z1944,Z1944⟩,(R u121 Z2937 121),(R Z4144 u86 86)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z4198,(R u1 Z14 1),(R u1 Z14 1)⟩,⟨(R (R Z915 u86 86) u90 90),(R Z5328 u90 90),(R (R Z915 u86 86) u90 90),(R (R Z915 u86 86) u90 90)⟩,⟨(R u103 Z2014 103),(R Z6902 u16 16),(R u103 Z2014 103),(R u103 Z2014 103)⟩,(R u57 Z3001 57)⟩,⟨⟨(R u65 Z207 65),Z4496,(R u65 Z207 65),(R u65 Z207 65)⟩,⟨Z1169,Z5679,Z1169,Z1169⟩,⟨Z2233,(R Z7277 u64 64),Z2233,Z2233⟩,Z3352⟩,⟨⟨(R (R Z462 u14 14) u42 42),Z4925,(R (R Z462 u14 14) u42 42),(R (R Z462 u14 14) u42 42)⟩,⟨Z1476,Z6034,Z1476,Z1476⟩,⟨(R (R u48 (R (R Z2479 u16 16) u47 47) 48) u64 64),(R (R Z7467 u16 16) u64 64),(R (R u48 (R (R Z2479 u16 16) u47 47) 48) u64 64),(R (R u48 (R (R Z2479 u16 16) u47 47) 48) u64 64)⟩,Z3613⟩,⟨⟨(R u78 Z690 78),(R Z5106 u86 86),(R u78 Z690 78),(R u78 Z690 78)⟩,⟨Z1805,(R Z6482 u47 47),Z1805,Z1805⟩,⟨(R u53 Z2758 53),(R (R Z7762 u30 30) u64 64),(R u53 Z2758 53),(R u53 Z2758 53)⟩,Z3874⟩⟩,⟨⟨⟨(R u65 Z32 65),Z4250,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u4 Z978 4),(R Z5384 u90 90),(R u4 Z978 4),(R u4 Z978 4)⟩,⟨Z2083,(R Z6958 u64 64),Z2083,Z2083⟩,(R Z3077 u64 64)⟩,⟨⟨Z281,(R Z4612 u124 124),Z281,Z281⟩,⟨(R u57 Z1244 57),Z5794,(R u57 Z1244 57),(R u57 Z1244 57)⟩,⟨(R (R Z2293 u112 112) u124 124),(R Z7353 u30 30),(R (R Z2293 u112 112) u124 124),(R (R Z2293 u112 112) u124 124)⟩,Z3390⟩,⟨⟨(R u91 Z535 91),Z4970,(R u91 Z535 91),(R u91 Z535 91)⟩,⟨(R u32 Z1562 32),(R Z6166 u64 64),(R u32 Z1562 32),(R u32 Z1562 32)⟩,⟨Z2602,(R Z7511 u64 64),Z2602,Z2602⟩,Z3675⟩,⟨⟨Z717,(R Z5163 u86 86),Z717,Z717⟩,⟨(R u68 Z1853 68),Z6570,(R u68 Z1853 68),(R u68 Z1853 68)⟩,⟨(R u120 Z2899 120),(R Z7829 u64 64),(R u120 Z2899 120),(R u120 Z2899 120)⟩,Z4056⟩⟩,⟨⟨⟨(R u68 (R u65 Z115 65) 68),(R Z4296 u90 90),(R u68 (R u65 Z115 65) 68),(R u68 (R u65 Z115 65) 68)⟩,⟨(R u68 Z1015 68),Z5523,(R u68 Z1015 68),(R u68 Z1015 68)⟩,⟨(R u106 Z2169 106),(R Z7071 u16 16),(R u106 Z2169 106),(R u106 Z2169 106)⟩,(R Z3183 u30 30)⟩,⟨⟨(R u4 Z341 4),(R Z4684 u124 124),(R u4 Z341 4),(R u4 Z341 4)⟩,⟨(R u91 Z1372 91),(R Z5835 u124 124),(R u91 Z1372 91),(R u91 Z1372 91)⟩,⟨Z2346,(R (R Z7424 u16 16) u30 30),Z2346,Z2346⟩,Z3460⟩,⟨⟨(R u68 Z587 68),Z5028,(R u68 Z587 68),(R u68 Z587 68)⟩,⟨(R u32 Z1611 32),(R Z6314 u16 16),(R u32 Z1611 32),(R u32 Z1611 32)⟩,⟨Z2666,(R Z7642 u64 64),Z2666,Z2666⟩,Z3758⟩,⟨⟨Z743,(R Z5194 u90 90),Z743,Z743⟩,⟨(R u117 (R u103 Z1909 103) 117),(R Z6678 u47 47),(R u117 (R u103 Z1909 103) 117),(R u117 (R u103 Z1909 103) 117)⟩,(R u57 Z2920 57),(R Z4112 u124 124)⟩⟩,⟨⟨⟨(R u68 Z165 68),Z4392,(R u68 Z165 68),(R u68 Z165 68)⟩,⟨Z1129,Z5564,Z1129,Z1129⟩,⟨(R u106 Z2187 106),(R Z7189 u16 16),(R u106 Z2187 106),(R u106 Z2187 106)⟩,(R Z3258 u119 119)⟩,⟨⟨(R u1 Z392 1),(R Z4728 u124 124),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨(R u91 Z1393 91),(R Z5970 u16 16),(R u91 Z1393 91),(R u91 Z1393 91)⟩,⟨(R u78 Z2394 78),(R (R Z7443 u16 16) u64 64),(R u78 Z2394 78),(R u78 Z2394 78)⟩,Z3540⟩,⟨⟨(R u78 Z633 78),(R Z5059 u86 86),(R u78 Z633 78),(R u78 Z633 78)⟩,⟨(R Z1738 u42 42),Z6394,(R Z1738 u42 42),(R Z1738 u42 42)⟩,⟨(R u53 Z2728 53),(R (R Z7696 u30 30) u64 64),(R u53 Z2728 53),(R u53 Z2728 53)⟩,Z3833⟩,⟨⟨(R u65 Z843 65),(R Z5255 u124 124),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z1959,(R Z6784 u16 16),Z1959,Z1959⟩,(R u121 Z2942 121),(R Z4160 u86 86)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z4220,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z940,(R Z5335 u90 90),Z940,Z940⟩,⟨(R (R u103 Z2026 103) u119 119),(R Z6933 u16 16),(R (R u103 Z2026 103) u119 119),(R (R u103 Z2026 103) u119 119)⟩,(R u57 Z3013 57)⟩,⟨⟨(R u65 Z214 65),Z4508,(R u65 Z214 65),(R u65 Z214 65)⟩,⟨(R Z1180 u119 119),(R Z5695 u124 124),(R Z1180 u119 119),(R Z1180 u119 119)⟩,⟨Z2237,(R Z7292 u64 64),Z2237,Z2237⟩,Z3359⟩,⟨⟨(R u106 Z470 106),Z4935,(R u106 Z470 106),(R u106 Z470 106)⟩,⟨Z1495,Z6074,Z1495,Z1495⟩,⟨(R u121 (R u117 Z2538 117) 121),(R (R Z7478 u16 16) u64 64),(R u121 (R u117 Z2538 117) 121),(R u121 (R u117 Z2538 117) 121)⟩,Z3617⟩,⟨⟨(R u78 Z694 78),(R (R Z5112 u86 86) u124 124),(R u78 Z694 78),(R u78 Z694 78)⟩,⟨(R u4 Z1822 4),Z6502,(R u4 Z1822 4),(R u4 Z1822 4)⟩,⟨(R u53 Z2762 53),(R (R Z7768 u30 30) u64 64),(R u53 Z2762 53),(R u53 Z2762 53)⟩,Z3878⟩⟩,⟨⟨⟨(R u4 (R u1 Z36 1) 4),(R Z4259 u90 90),(R u4 (R u1 Z36 1) 4),(R u4 (R u1 Z36 1) 4)⟩,⟨(R u4 Z986 4),(R Z5391 u90 90),(R u4 Z986 4),(R u4 Z986 4)⟩,⟨(R u121 (R u106 Z2115 106) 121),(R Z6991 u64 64),(R u121 (R u106 Z2115 106) 121),(R u121 (R u106 Z2115 106) 121)⟩,(R u57 (R u53 Z3122 53) 57)⟩,⟨⟨(R Z306 u39 39),Z4628,(R Z306 u39 39),(R Z306 u39 39)⟩,⟨(R u121 (R u91 Z1276 91) 121),(R Z5808 u124 124),(R u121 (R u91 Z1276 91) 121),(R u121 (R u91 Z1276 91) 121)⟩,⟨(R Z2318 u47 47),(R Z7399 u16 16),(R Z2318 u47 47),(R Z2318 u47 47)⟩,Z3417⟩,⟨⟨(R u4 Z548 4),(R Z4976 u124 124),(R u4 Z548 4),(R u4 Z548 4)⟩,⟨Z1573,Z6210,Z1573,Z1573⟩,⟨Z2609,(R (R Z7530 u30 30) u64 64),Z2609,Z2609⟩,Z3718⟩,⟨⟨(R (R Z730 u16 16) u47 47),(R (R Z5169 u86 86) u124 124),(R (R Z730 u16 16) u47 47),(R (R Z730 u16 16) u47 47)⟩,⟨(R u68 Z1860 68),Z6614,(R u68 Z1860 68),(R u68 Z1860 68)⟩,⟨(R u120 Z2903 120),(R Z7839 u64 64),(R u120 Z2903 120),(R u120 Z2903 120)⟩,Z4074⟩⟩,⟨⟨⟨(R u4 Z152 4),(R (R Z4304 u90 90) u124 124),(R u4 Z152 4),(R u4 Z152 4)⟩,⟨(R u53 Z1032 53),(R Z5529 u124 124),(R u53 Z1032 53),(R u53 Z1032 53)⟩,⟨(R u106 Z2175 106),(R Z7078 u16 16),(R u106 Z2175 106),(R u106 Z2175 106)⟩,Z3203⟩,⟨⟨(R u68 Z361 68),Z4691,(R u68 Z361 68),(R u68 Z361 68)⟩,⟨(R u91 Z1377 91),Z5856,(R u91 Z1377 91),(R u91 Z1377 91)⟩,⟨(R u48 Z2351 48),(R Z7429 u16 16),(R u48 Z2351 48),(R u48 Z2351 48)⟩,Z3495⟩,⟨⟨Z599,Z5035,Z599,Z599⟩,⟨(R (R u32 (R (R Z1632 u16 16) u30 30) 32) u64 64),(R Z6330 u16 16),(R (R u32 (R (R Z1632 u16 16) u30 30) 32) u64 64),(R (R u32 (R (R Z1632 u16 16) u30 30) 32) u64 64)⟩,⟨(R Z2691 u56 56),(R Z7657 u47 47),(R Z2691 u56 56),(R Z2691 u56 56)⟩,Z3763⟩,⟨⟨Z752,(R Z5206 u90 90),Z752,Z752⟩,⟨(R u117 Z1917 117),(R Z6698 u64 64),(R u117 Z1917 117),(R u117 Z1917 117)⟩,(R u57 Z2928 57),Z4120⟩⟩,⟨⟨⟨(R u68 Z169 68),(R Z4410 u124 124),(R u68 Z169 68),(R u68 Z169 68)⟩,⟨Z1146,Z5575,Z1146,Z1146⟩,⟨(R Z2210 u47 47),(R Z7195 u16 16),(R Z2210 u47 47),(R Z2210 u47 47)⟩,(R u120 Z3292 120)⟩,⟨⟨(R u1 Z405 1),(R (R Z4905 u86 86) u90 90),(R u1 Z405 1),(R u1 Z405 1)⟩,⟨Z1410,Z5986,Z1410,Z1410⟩,⟨(R u103 Z2441 103),(R (R Z7448 u16 16) u30 30),(R u103 Z2441 103),(R u103 Z2441 103)⟩,Z3564⟩,⟨⟨Z639,(R Z5067 u86 86),Z639,Z639⟩,⟨(R u106 Z1752 106),Z6418,(R u106 Z1752 106),(R u106 Z1752 106)⟩,⟨(R u53 Z2735 53),(R Z7727 u47 47),(R u53 Z2735 53),(R u53 Z2735 53)⟩,Z3841⟩,⟨⟨Z859,(R Z5282 u124 124),Z859,Z859⟩,⟨Z1970,(R Z6791 u16 16),Z1970,Z1970⟩,Z2946,(R Z4172 u86 86)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z4224,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R u91 Z952 91),(R Z5354 u90 90),(R u91 Z952 91),(R u91 Z952 91)⟩,⟨Z2030,(R Z6937 u16 16),Z2030,Z2030⟩,(R u121 Z3039 121)⟩,⟨⟨Z228,Z4512,Z228,Z228⟩,⟨(R u32 Z1193 32),Z5700,(R u32 Z1193 32),(R u32 Z1193 32)⟩,⟨Z2241,(R Z7298 u16 16),Z2241,Z2241⟩,Z3376⟩,⟨⟨(R Z514 u27 27),(R Z4943 u90 90),(R Z514 u27 27),(R Z514 u27 27)⟩,⟨Z1499,(R Z6098 u64 64),Z1499,Z1499⟩,⟨Z2560,(R (R Z7483 u16 16) u47 47),Z2560,Z2560⟩,Z3633⟩,⟨⟨(R u78 Z699 78),(R Z5130 u86 86),(R u78 Z699 78),(R u78 Z699 78)⟩,⟨(R u4 Z1831 4),(R Z6542 u30 30),(R u4 Z1831 4),(R u4 Z1831 4)⟩,⟨(R u120 (R u117 Z2782 117) 120),(R (R Z7795 u47 47) u64 64),(R u120 (R u117 Z2782 117) 120),(R u120 (R u117 Z2782 117) 120)⟩,Z3882⟩⟩,⟨⟨⟨(R u68 (R u65 Z62 65) 68),(R Z4278 u90 90),(R u68 (R u65 Z62 65) 68),(R u68 (R u65 Z62 65) 68)⟩,⟨(R u68 Z999 68),(R Z5396 u90 90),(R u68 Z999 68),(R u68 Z999 68)⟩,⟨(R u121 Z2123 121),(R Z7008 u64 64),(R u121 Z2123 121),(R u121 Z2123 121)⟩,(R u121 (R u117 Z3148 117) 121)⟩,⟨⟨Z321,(R Z4640 u124 124),Z321,Z321⟩,⟨Z1302,(R Z5815 u124 124),Z1302,Z1302⟩,⟨Z2322,(R Z7405 u16 16),Z2322,Z2322⟩,Z3424⟩,⟨⟨(R u4 Z561 4),Z4994,(R u4 Z561 4),(R u4 Z561 4)⟩,⟨Z1593,Z6262,Z1593,Z1593⟩,⟨Z2623,(R Z7577 u64 64),Z2623,Z2623⟩,Z3729⟩,⟨⟨Z735,(R (R Z5180 u86 86) u124 124),Z735,Z735⟩,⟨Z1871,Z6630,Z1871,Z1871⟩,⟨(R u120 (R Z2907 u119 119) 120),(R Z7848 u64 64),(R u120 (R Z2907 u119 119) 120),(R u120 (R Z2907 u119 119) 120)⟩,Z4090⟩⟩,⟨⟨⟨(R u4 Z157 4),(R Z4310 u90 90),(R u4 Z157 4),(R u4 Z157 4)⟩,⟨(R u117 Z1065 117),Z5553,(R u117 Z1065 117),(R u117 Z1065 117)⟩,⟨(R u106 Z2179 106),(R Z7117 u64 64),(R u106 Z2179 106),(R u106 Z2179 106)⟩,Z3209⟩,⟨⟨(R u68 Z371 68),Z4702,(R u68 Z371 68),(R u68 Z371 68)⟩,⟨(R u91 Z1384 91),(R Z5866 u124 124),(R u91 Z1384 91),(R u91 Z1384 91)⟩,⟨(R u106 Z2380 106),(R (R Z7434 u16 16) u30 30),(R u106 Z2380 106),(R u106 Z2380 106)⟩,Z3503⟩,⟨⟨(R Z620 u14 14),Z5046,(R Z620 u14 14),(R Z620 u14 14)⟩,⟨(R u65 Z1700 65),(R (R Z6346 u16 16) u64 64),(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨(R u120 Z2704 120),(R Z7677 u64 64),(R u120 Z2704 120),(R u120 Z2704 120)⟩,Z3780⟩,⟨⟨Z756,Z5227,Z756,Z756⟩,⟨Z1935,(R Z6710 u64 64),Z1935,Z1935⟩,(R u121 Z2933 121),(R (R Z4127 u86 86) u90 90)⟩⟩,⟨⟨⟨(R u68 Z173 68),Z4478,(R u68 Z173 68),(R u68 Z173 68)⟩,⟨Z1154,Z5580,Z1154,Z1154⟩,⟨Z2217,(R (R Z7199 u16 16) u47 47),Z2217,Z2217⟩,Z3323⟩,⟨⟨(R u65 Z422 65),(R Z4913 u86 86),(R u65 Z422 65),(R u65 Z422 65)⟩,⟨(R (R (R Z1446 u90 90) u96 96) u124 124),Z6002,(R (R (R Z1446 u90 90) u96 96) u124 124),(R (R (R Z1446 u90 90) u96 96) u124 124)⟩,⟨(R u103 Z2445 103),(R (R (R Z7452 u16 16) u30 30) u64 64),(R u103 Z2445 103),(R u103 Z2445 103)⟩,Z3570⟩,⟨⟨(R u78 Z680 78),(R (R Z5076 u86 86) u90 90),(R u78 Z680 78),(R u78 Z680 78)⟩,⟨Z1773,(R Z6446 u64 64),Z1773,Z1773⟩,⟨(R u117 Z2740 117),(R Z7735 u30 30),(R u117 Z2740 117),(R u117 Z2740 117)⟩,Z3860⟩,⟨⟨Z882,(R Z5289 u124 124),Z882,Z882⟩,⟨Z1974,(R Z6839 u30 30),Z1974,Z1974⟩,(R u57 Z2951 57),(R Z4184 u86 86)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p27036 ok27036)
