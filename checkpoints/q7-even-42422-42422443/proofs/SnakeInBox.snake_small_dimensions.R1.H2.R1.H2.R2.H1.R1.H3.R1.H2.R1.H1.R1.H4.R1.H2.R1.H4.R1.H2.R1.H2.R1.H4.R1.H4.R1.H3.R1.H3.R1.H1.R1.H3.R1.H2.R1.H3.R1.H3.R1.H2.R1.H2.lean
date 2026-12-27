import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H1_R1_H3_R1_H2_R1_H3_R1_H3_R1_H2_R1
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
private def s37389 : Store4 := (node (node (node (node (node (node (lf 90119) (lf 3359055) (lf 14497054808) (lf 90119)) (node (lf 3288670245) (lf 131948912214021) (lf 3288670245) (lf 3288670245)) (node (lf 6107553867) (lf 8486430117691059191866) (lf 6107553867) (lf 6107553867)) (node (lf 893027) (lf 6051252709085342334988) (lf 893027) (lf 893027))) (node (node (lf 5033287691) (lf 3391859) (lf 5033287691) (lf 5033287691)) (node (lf 105015240155303) (lf 1144052852743716988) (lf 105015240155303) (lf 105015240155303)) (node (lf 1712209) (lf 1008919572671791182) (lf 1712209) (lf 1712209)) (node (lf 9372026984762097385646) (lf 972855591146553358) (lf 9372026984762097385646) (lf 9372026984762097385646))) (node (node (lf 10403111059) (lf 139646432673797) (lf 10403111059) (lf 10403111059)) (node (lf 12416508055) (lf 1144034160575987740) (lf 12416508055) (lf 12416508055)) (node (lf 1777753) (lf 9298194964217533874272) (lf 1777753) (lf 1777753)) (node (lf 16376332472) (lf 87970996813846) (lf 16376332472) (lf 16376332472))) (node (node (lf 1279038238836817932) (lf 1026922978548154426) (lf 1279038238836817932) (lf 1279038238836817932)) (node (lf 4765294659) (lf 9371981913024715604014) (lf 4765294659) (lf 4765294659)) (node (lf 827491) (lf 16845766704) (lf 827491) (lf 827491)) (node (lf 3195157) (lf 91270471270436) (lf 3195157) (lf 3195157)))) (node (node (node (lf 1335435) (lf 3359063) (lf 127556100358206) (lf 1335435)) (node (lf 1400875) (lf 1135026961187028997) (lf 1400875) (lf 1400875)) (node (lf 42336231399437) (lf 9371927876426256826426) (lf 42336231399437) (lf 42336231399437)) (node (lf 1958115) (lf 96766418878476) (lf 1958115) (lf 1958115))) (node (node (lf 9887797105876965343236) (lf 3359103) (lf 9887797105876965343236) (lf 9887797105876965343236)) (node (lf 7583703057) (lf 927840484519739420) (lf 7583703057) (lf 7583703057)) (node (lf 101553901350691461164236816) (lf 9371954909019137376334) (lf 101553901350691461164236816) (lf 101553901350691461164236816)) (node (lf 8892402629997261095088) (lf 846764700808249364) (lf 8892402629997261095088) (lf 8892402629997261095088))) (node (node (lf 810731505810817156) (lf 1035923580733145134) (lf 810731505810817156) (lf 810731505810817156)) (node (lf 1515673) (lf 6862999539014284247086) (lf 1515673) (lf 1515673)) (node (lf 121510733439131) (lf 1022421578413490188) (lf 121510733439131) (lf 121510733439131)) (node (lf 208915598884972) (lf 6493974574551758274586) (lf 208915598884972) (lf 208915598884972))) (node (node (lf 104463940632718) (lf 981896877879017548) (lf 104463940632718) (lf 104463940632718)) (node (lf 97926681079912863791333380) (lf 9298077846437966217268) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 107598678076771388835266596) (lf 15235317828) (lf 107598678076771388835266596) (lf 107598678076771388835266596)) (node (lf 3178785) (lf 7674737337554715590692) (lf 3178785) (lf 3178785)))) (node (node (node (lf 188423) (lf 3408225) (lf 120959567380550) (lf 188423)) (node (lf 12684976293) (lf 1144037459110920197) (lf 12684976293) (lf 12684976293)) (node (lf 121509793800333) (lf 927853679062138956) (lf 121509793800333) (lf 121509793800333)) (node (lf 8389501005) (lf 108861046964236) (lf 8389501005) (lf 8389501005))) (node (node (lf 7600842263877932630150) (lf 95666571690012) (lf 7600842263877932630150) (lf 7600842263877932630150)) (node (lf 1482931) (lf 1080966172666970140) (lf 1482931) (lf 1482931)) (node (lf 8855446076609906966728) (lf 1026943867054456916) (lf 8855446076609906966728) (lf 8855446076609906966728)) (node (lf 2007267) (lf 7969786154746709934100) (lf 2007267) (lf 2007267))) (node (node (lf 5972959257) (lf 981883683739484212) (lf 5972959257) (lf 5972959257)) (node (lf 9224227824150619963546) (lf 9371783754641110941742) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 138553499295948) (lf 1044959918052671508) (lf 138553499295948) (lf 138553499295948)) (node (lf 140204511707326) (lf 12617728026) (lf 140204511707326) (lf 140204511707326))) (node (node (lf 8338730055520019054755) (lf 981897974504865797) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 927851487757353094) (lf 8265123228703135580212) (lf 927851487757353094) (lf 927851487757353094)) (node (lf 128108608413863) (lf 1859804) (lf 128108608413863) (lf 128108608413863)) (node (lf 3244337) (lf 7305793455477668479024) (lf 3244337) (lf 3244337)))) (node (node (node (lf 1384581) (lf 3211625) (lf 1384581) (lf 1384581)) (node (lf 1062952877965000844) (lf 1080990363332509798) (lf 1062952877965000844) (lf 1062952877965000844)) (node (lf 100949364581849158054887438) (lf 8486484170782192386124) (lf 100949364581849158054887438) (lf 100949364581849158054887438)) (node (lf 8523735143) (lf 7674593210272011567118) (lf 8523735143) (lf 8523735143))) (node (node (lf 10805715085) (lf 9060384796) (lf 10805715085) (lf 10805715085)) (node (lf 11363716797751741530132) (lf 1035941170838618140) (lf 11363716797751741530132) (lf 11363716797751741530132)) (node (lf 12544308436063486623812) (lf 8855446081551400173658) (lf 12544308436063486623812) (lf 12544308436063486623812)) (node (lf 7852433461) (lf 8560145015501272629268) (lf 7852433461) (lf 7852433461))) (node (node (lf 50031738724379) (lf 1144013270459334708) (lf 50031738724379) (lf 50031738724379)) (node (lf 12819325103) (lf 1080959575597416494) (lf 12819325103) (lf 12819325103)) (node (lf 1585320401457315920) (lf 882793496149786656) (lf 1585320401457315920) (lf 1585320401457315920)) (node (lf 3211529) (lf 101165807632416) (lf 3211529) (lf 3211529))) (node (node (lf 10846892702916925472774) (lf 1135020364855738446) (lf 10846892702916925472774) (lf 10846892702916925472774)) (node (lf 13490512069) (lf 9298239976024551850036) (lf 13490512069) (lf 13490512069)) (node (lf 132506789404901) (lf 7674512144379207122956) (lf 132506789404901) (lf 132506789404901)) (node (lf 3350935) (lf 107764488110136) (lf 3350935) (lf 3350935))))) (node (node (node (node (lf 286739) (lf 3178833) (lf 1540190) (lf 286739)) (node (lf 7046832169) (lf 138546787287045) (lf 7046832169) (lf 7046832169)) (node (lf 13893214411) (lf 981886979388637242) (lf 13893214411) (lf 13893214411)) (node (lf 1007727) (lf 7674566187574735667212) (lf 1007727) (lf 1007727))) (node (node (lf 13624254603) (lf 3539315) (lf 13624254603) (lf 13624254603)) (node (lf 131403519221903) (lf 918829986595848220) (lf 131403519221903) (lf 131403519221903)) (node (lf 62127843434569) (lf 1135020364117213262) (lf 62127843434569) (lf 62127843434569)) (node (lf 62129454063665) (lf 9530228750) (lf 62129454063665) (lf 62129454063665))) (node (node (lf 14161240211) (lf 810743599364210734) (lf 14161240211) (lf 14161240211)) (node (lf 12819161239) (lf 1135030259721961500) (lf 12819161239) (lf 12819161239)) (node (lf 12691792317210304249880) (lf 9372081019704308629600) (lf 12691792317210304249880) (lf 12691792317210304249880)) (node (lf 1024123) (lf 882808891124514838) (lf 1024123) (lf 1024123))) (node (node (lf 12819112091) (lf 1080966174076698682) (lf 12819112091) (lf 12819112091)) (node (lf 14161584323) (lf 7527109350565335220276) (lf 14161584323) (lf 14161584323)) (node (lf 1859779) (lf 15235514556) (lf 1859779) (lf 1859779)) (node (lf 3211543) (lf 8560118002699601379364) (lf 3211543) (lf 3211543)))) (node (node (node (lf 1597603) (lf 3490135) (lf 8560181070686570725444) (lf 1597603)) (node (lf 1433771) (lf 1144034161046044762) (lf 1433771) (lf 1433771)) (node (lf 100344827885064449117683724) (lf 9298167921729048674362) (lf 100344827885064449117683724) (lf 100344827885064449117683724)) (node (lf 1859787) (lf 936852085981970444) (lf 1859787) (lf 1859787))) (node (node (lf 13758505101) (lf 3473791) (lf 13758505101) (lf 13758505101)) (node (lf 16174686383) (lf 1026919677798285340) (lf 16174686383) (lf 16174686383)) (node (lf 123709085573321) (lf 8855473096552094679118) (lf 123709085573321) (lf 123709085573321)) (node (lf 974965) (lf 990879888884105236) (lf 974965) (lf 974965))) (node (node (lf 1252013892092182534) (lf 1135002772669693998) (lf 1252013892092182534) (lf 1252013892092182534)) (node (lf 34638576115755) (lf 8855247898978539700270) (lf 34638576115755) (lf 34638576115755)) (node (lf 1126020867820175514) (lf 1044959917515800588) (lf 1126020867820175514) (lf 1126020867820175514)) (node (lf 1139548161054703836) (lf 7674566195271317061658) (lf 1139548161054703836) (lf 1139548161054703836))) (node (node (lf 6509830173) (lf 1035940071326973957) (lf 6509830173) (lf 6509830173)) (node (lf 918844288368394372) (lf 8265069185507607035956) (lf 918844288368394372) (lf 918844288368394372)) (node (lf 9003074085041039229092) (lf 124807858077766) (lf 9003074085041039229092) (lf 9003074085041039229092)) (node (lf 3326241) (lf 96768163708966) (lf 3326241) (lf 3326241)))) (node (node (node (lf 1237127) (lf 3514795) (lf 972891875030270032) (lf 1237127)) (node (lf 11879620749) (lf 1035953265466703877) (lf 11879620749) (lf 11879620749)) (node (lf 8707800064226900869260) (lf 8486430127586663841868) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 1974509) (lf 14765096972) (lf 1974509) (lf 1974509))) (node (node (lf 3288473615) (lf 102258473926661) (lf 3288473615) (lf 3288473615)) (node (lf 1532083) (lf 112155823800348) (lf 1532083) (lf 1532083)) (node (lf 8855446076609906933904) (lf 1144037459110920276) (lf 8855446076609906933904) (lf 8855446076609906933904)) (node (lf 2056403) (lf 101165002326036) (lf 2056403) (lf 2056403))) (node (node (lf 12416393367) (lf 1008905279020367879) (lf 12416393367) (lf 12416393367)) (node (lf 139100906021045) (lf 8265060175009817395246) (lf 139100906021045) (lf 139100906021045)) (node (lf 6510338127) (lf 1022425977131155478) (lf 6510338127) (lf 6510338127)) (node (lf 3187075) (lf 10335535130) (lf 3187075) (lf 3187075))) (node (node (lf 10773132748219717271556) (lf 1008919575154917454) (lf 10773132748219717271556) (lf 10773132748219717271556)) (node (lf 1035941177349128326) (lf 9298140896832749518900) (lf 1035941177349128326) (lf 1035941177349128326)) (node (lf 1044962122311188646) (lf 15571116136) (lf 1044962122311188646) (lf 1044962122311188646)) (node (lf 3473717) (lf 891809489551409200) (lf 3473717) (lf 3473717)))) (node (node (node (lf 1646737) (lf 3359083) (lf 1646737) (lf 1646737)) (node (lf 34637904994347) (lf 1135033558995271782) (lf 34637904994347) (lf 34637904994347)) (node (lf 114912858300615) (lf 8855446073854818779212) (lf 114912858300615) (lf 114912858300615)) (node (lf 8523735087) (lf 101164599672846) (lf 8523735087) (lf 8523735087))) (node (node (lf 14027071633) (lf 123154362794012) (lf 14027071633) (lf 14027071633)) (node (lf 103916265447589) (lf 119852807913500) (lf 103916265447589) (lf 103916265447589)) (node (lf 12544308434414017740820) (lf 9298185953719744233562) (lf 12544308434414017740820) (lf 12544308434414017740820)) (node (lf 16980549861) (lf 107762072190996) (lf 16980549861) (lf 16980549861))) (node (node (lf 14698111123) (lf 927843786880041018) (lf 14698111123) (lf 14698111123)) (node (lf 17114325167) (lf 8486484154289517969454) (lf 17114325167) (lf 17114325167)) (node (lf 1585320401054597152) (lf 1044959918857977888) (lf 1585320401054597152) (lf 1585320401054597152)) (node (lf 3326217) (lf 103364831199264) (lf 3326217) (lf 3326217))) (node (node (lf 127004935774371) (lf 1144027564110495822) (lf 127004935774371) (lf 127004935774371)) (node (lf 14027399365) (lf 918836584202731578) (lf 14027399365) (lf 14027399365)) (node (lf 132506789404841) (lf 81373255860236) (lf 132506789404841) (lf 132506789404841)) (node (lf 3473729) (lf 104466221875262) (lf 3473729) (lf 3473729))))) (node (node (node (node (lf 1204357) (lf 3293521) (lf 7969876249829001691198) (lf 1204357)) (node (lf 12416524455) (lf 139647037456468) (lf 12416524455) (lf 12416524455)) (node (lf 13893198019) (lf 1080966172667183162) (lf 13893198019) (lf 13893198019)) (node (lf 811051) (lf 7010501415318493364236) (lf 811051) (lf 811051))) (node (node (lf 11476885643) (lf 3219847) (lf 11476885643) (lf 11476885643)) (node (lf 8781442908838841073806) (lf 1008901980485435420) (lf 8781442908838841073806) (lf 8781442908838841073806)) (node (lf 62128917192781) (lf 8486484171881704013902) (lf 62128917192781) (lf 62128917192781)) (node (lf 13577312605488510795824) (lf 846761402273316884) (lf 13577312605488510795824) (lf 13577312605488510795824))) (node (node (lf 46731190542357) (lf 927837189676056622) (lf 46731190542357) (lf 46731190542357)) (node (lf 104465954029718) (lf 1135032458745249820) (lf 104465954029718) (lf 104465954029718)) (node (lf 1794139) (lf 9372026978707803340900) (lf 1794139) (lf 1794139)) (node (lf 2072827) (lf 12617695254) (lf 2072827) (lf 2072827))) (node (node (lf 10403111055) (lf 1135009369605242938) (lf 10403111055) (lf 10403111055)) (node (lf 8338874188302428700867) (lf 8264979113515059462196) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 59930430971941) (lf 1859772) (lf 59930430971941) (lf 59930430971941)) (node (lf 3244315) (lf 7231979450987862016036) (lf 3244315) (lf 3244315)))) (node (node (node (lf 172037) (lf 3359067) (lf 118760409858116) (lf 172037)) (node (lf 11745452195) (lf 1026943869403299936) (lf 11745452195) (lf 11745452195)) (node (lf 114912724082885) (lf 9298185936127558189114) (lf 114912724082885) (lf 114912724082885)) (node (lf 1663147) (lf 12617613324) (lf 1663147) (lf 1663147))) (node (node (lf 9961448974183116652550) (lf 112159246352389) (lf 9961448974183116652550) (lf 9961448974183116652550)) (node (lf 16174686353) (lf 1144013269854748700) (lf 16174686353) (lf 16174686353)) (node (lf 132505178595473) (lf 9372026966613175435342) (lf 132505178595473) (lf 132505178595473)) (node (lf 974947) (lf 846766899831537684) (lf 974947) (lf 974947))) (node (node (lf 1677910037) (lf 837768490630152197) (lf 1677910037) (lf 1677910037)) (node (lf 11585104749883086422042) (lf 7600896323561772761134) (lf 11585104749883086422042) (lf 11585104749883086422042)) (node (lf 139103322218715) (lf 124804099981326) (lf 139103322218715) (lf 139103322218715)) (node (lf 9335178535360133824700) (lf 846773497304055834) (lf 9335178535360133824700) (lf 9335178535360133824700))) (node (node (lf 15100813465) (lf 1135019264605519877) (lf 15100813465) (lf 15100813465)) (node (lf 1026932878649892996) (lf 9298086853637220974644) (lf 1026932878649892996) (lf 1026932878649892996)) (node (lf 1892455) (lf 114357464449104) (lf 1892455) (lf 1892455)) (node (lf 3162407) (lf 891803991993270310) (lf 3162407) (lf 3162407)))) (node (node (node (lf 79791760605869320014184452) (lf 3424613) (lf 120960775340120) (lf 79791760605869320014184452)) (node (lf 15906250893) (lf 1080989263820882020) (lf 15906250893) (lf 15906250893)) (node (lf 1695823) (lf 981896874993287244) (lf 1695823) (lf 1695823)) (node (lf 16980484301) (lf 7231790287708884205582) (lf 16980484301) (lf 16980484301))) (node (node (lf 5435957261) (lf 112159112134684) (lf 5435957261) (lf 5435957261)) (node (lf 12550824083) (lf 1035940071326973980) (lf 12550824083) (lf 12550824083)) (node (lf 6107603027) (lf 1080990361923141716) (lf 6107603027) (lf 6107603027)) (node (lf 1728691) (lf 972880883537870868) (lf 1728691) (lf 1728691))) (node (node (lf 14563877013) (lf 1035926879268028468) (lf 14563877013) (lf 14563877013)) (node (lf 1564735) (lf 8043708253324154880046) (lf 1564735) (lf 1564735)) (node (lf 8523604059) (lf 1044959918186889238) (lf 8523604059) (lf 8523604059)) (node (lf 3293443) (lf 90170691190816) (lf 3293443) (lf 3293443))) (node (node (lf 125906229436579) (lf 1035941170838618117) (lf 125906229436579) (lf 125906229436579)) (node (lf 5973286983) (lf 8855446060660679245876) (lf 5973286983) (lf 5973286983)) (node (lf 57731273498697) (lf 7305550241306580729868) (lf 57731273498697) (lf 57731273498697)) (node (lf 3211577) (lf 120958090985520) (lf 3211577) (lf 3211577)))) (node (node (node (lf 7379454317793767374980) (lf 3285391) (lf 7379454317793767374980) (lf 7379454317793767374980)) (node (lf 34637770743823) (lf 1135039055815114757) (lf 34637770743823) (lf 34637770743823)) (node (lf 131405666967695) (lf 9298185946023162839116) (lf 131405666967695) (lf 131405666967695)) (node (lf 16175194319) (lf 855762000834707470) (lf 16175194319) (lf 16175194319))) (node (node (lf 1543675923) (lf 126450682527749) (lf 1543675923) (lf 1543675923)) (node (lf 9002857885867424759972) (lf 131948912214044) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 7986733145) (lf 9371981937213971415130) (lf 7986733145) (lf 7986733145)) (node (lf 1040503) (lf 936830092662407188) (lf 1040503) (lf 1040503))) (node (node (lf 120409073868939) (lf 981886979388424197) (lf 120409073868939) (lf 120409073868939)) (node (lf 4228259873) (lf 8412724199592309817390) (lf 4228259873) (lf 4228259873)) (node (lf 123709622460577) (lf 1130512369127571492) (lf 123709622460577) (lf 123709622460577)) (node (lf 3260685) (lf 891800693458386976) (lf 3260685) (lf 3260685))) (node (node (lf 127005338427555) (lf 119855827861588) (lf 127005338427555) (lf 127005338427555)) (node (lf 15638077641) (lf 8486421110491804434490) (lf 15638077641) (lf 15638077641)) (node (lf 132506789388489) (lf 6493947545257412608012) (lf 132506789388489) (lf 132506789388489)) (node (lf 3342661) (lf 107764756758596) (lf 3342661) (lf 3342661))))) (node (node (node (node (lf 1204359) (lf 3424597) (lf 972881979425620030) (lf 1204359)) (node (lf 15637749925) (lf 1035947769988956250) (lf 15637749925) (lf 15637749925)) (node (lf 14698504331) (lf 8412697184591615311930) (lf 14698504331) (lf 14698504331)) (node (lf 1941731) (lf 7969732107153134878732) (lf 1941731) (lf 1941731))) (node (node (lf 42333143932939) (lf 3441021) (lf 42333143932939) (lf 42333143932939)) (node (lf 1450033) (lf 1135002771930857500) (lf 1450033) (lf 1450033)) (node (lf 101553901350691461298487368) (lf 8412724217184495861838) (lf 101553901350691461298487368) (lf 101553901350691461298487368)) (node (lf 132507057660081) (lf 990876590349172756) (lf 132507057660081) (lf 132507057660081))) (node (node (lf 83418980732527781374738436) (lf 981880382318559239) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 3825639449) (lf 1144040757645852700) (lf 3825639449) (lf 3825639449)) (node (lf 12765696389844702937114) (lf 9372081023002843512934) (lf 12765696389844702937114) (lf 12765696389844702937114)) (node (lf 2072701) (lf 936831192174034966) (lf 2072701) (lf 2072701))) (node (node (lf 87971266216078) (lf 927853682350473292) (lf 87971266216078) (lf 87971266216078)) (node (lf 46734412161093) (lf 7600977391653600460852) (lf 46734412161093) (lf 46734412161093)) (node (lf 107598678076773038304280644) (lf 15235268670) (lf 107598678076773038304280644) (lf 107598678076773038304280644)) (node (lf 3440925) (lf 7305793448880598712356) (lf 3440925) (lf 3440925)))) (node (node (node (lf 1220741) (lf 3490139) (lf 127556503011396) (lf 1220741)) (node (lf 12550758539) (lf 1080987064797626464) (lf 12550758539) (lf 12550758539)) (node (lf 121509793849485) (lf 9371981919621785370682) (lf 121509793849485) (lf 121509793849485)) (node (lf 8389533805) (lf 990899679556829196) (lf 8389533805) (lf 8389533805))) (node (node (lf 13892722831) (lf 138547391594503) (lf 13892722831) (lf 13892722831)) (node (lf 3557187619) (lf 981886979388424220) (lf 3557187619) (lf 3557187619)) (node (lf 123709085556881) (lf 1035947767908483156) (lf 123709085556881) (lf 123709085556881)) (node (lf 811059) (lf 990882087907393556) (lf 811059) (lf 811059))) (node (node (lf 2214797333) (lf 98961684070405) (lf 2214797333) (lf 2214797333)) (node (lf 103916399583387) (lf 8412553062806469427246) (lf 103916399583387) (lf 103916399583387)) (node (lf 123160135155916) (lf 1022421578950361108) (lf 123160135155916) (lf 123160135155916)) (node (lf 14093884496544902398014) (lf 101165404979226) (lf 14093884496544902398014) (lf 14093884496544902398014))) (node (node (lf 2617548835) (lf 1144026463994478599) (lf 2617548835) (lf 2617548835)) (node (lf 6912860231) (lf 1026919677798547508) (lf 6912860231) (lf 6912860231)) (node (lf 108203214782563847118798918) (lf 124809066037336) (lf 108203214782563847118798918) (lf 108203214782563847118798918)) (node (lf 3359023) (lf 101166881374256) (lf 3359023) (lf 3359023)))) (node (node (node (lf 1384583) (lf 3408231) (lf 1384583) (lf 1384583)) (node (lf 15906349197) (lf 1144039658134208517) (lf 15906349197) (lf 15906349197)) (node (lf 52232238784527) (lf 1080976068271833164) (lf 52232238784527) (lf 52232238784527)) (node (lf 7584211047) (lf 82472901722126) (lf 7584211047) (lf 7584211047))) (node (node (lf 9731956877) (lf 113254932381703) (lf 9731956877) (lf 9731956877)) (node (lf 29140480991253) (lf 113255335444508) (lf 29140480991253) (lf 29140480991253)) (node (lf 14698569923) (lf 1144046255204073556) (lf 14698569923) (lf 14698569923)) (node (lf 8389566549) (lf 12617678868) (lf 8389566549) (lf 8389566549))) (node (node (lf 7969822190145161576596) (lf 1135006071204577332) (lf 7969822190145161576596) (lf 7969822190145161576596)) (node (lf 69823216705583) (lf 9298086850338686091310) (lf 69823216705583) (lf 69823216705583)) (node (lf 53332690018385) (lf 124809334964250) (lf 53332690018385) (lf 53332690018385)) (node (lf 3514795) (lf 990888685782564896) (lf 3514795) (lf 3514795))) (node (node (lf 8412526037914533249156) (lf 1080977169327194190) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 7047028805) (lf 9371972909123995729972) (lf 7047028805) (lf 7047028805)) (node (lf 62129454227529) (lf 6493920523659648335884) (lf 62129454227529) (lf 62129454227529)) (node (lf 3440955) (lf 12617973816) (lf 3440955) (lf 3440955)))) (node (node (node (lf 2885787659) (lf 3457393) (lf 2885787659) (lf 2885787659)) (node (lf 91277957943850287122137102) (lf 1144046255673950320) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (node (lf 8781587041621250719886) (lf 9298239989218691383372) (lf 8781587041621250719886) (lf 8781587041621250719886)) (node (lf 16040911023) (lf 107761669537806) (lf 16040911023) (lf 16040911023))) (node (node (lf 10134659219) (lf 131950321729564) (lf 10134659219) (lf 10134659219)) (node (lf 12819308723) (lf 1026940568519524380) (lf 12819308723) (lf 12819308723)) (node (lf 6375923735) (lf 8855464099248444571744) (lf 6375923735) (lf 6375923735)) (node (lf 16443449529) (lf 14765162516) (lf 16443449529) (lf 16443449529))) (node (node (lf 15944730714125) (lf 1008908580038639674) (lf 15944730714125) (lf 15944730714125)) (node (lf 175926021652512) (lf 9371954891426951331886) (lf 175926021652512) (lf 175926021652512)) (node (lf 123709823778976) (lf 16845684774) (lf 123709823778976) (lf 123709823778976)) (node (lf 3260687) (lf 10738188320) (lf 3260687) (lf 3260687))) (node (node (lf 1384489) (lf 125353251864660) (lf 1384489) (lf 1384489)) (node (lf 5302231115) (lf 927843783457488954) (lf 5302231115) (lf 5302231115)) (node (lf 16175145161) (lf 7674539165976971395084) (lf 16175145161) (lf 16175145161)) (node (lf 3440973) (lf 108864268386374) (lf 3440973) (lf 3440973)))))) (node (node (node (node (node (lf 155655) (lf 3440975) (lf 14765490270) (lf 155655)) (node (lf 3825541157) (lf 131950321729620) (lf 3825541157) (lf 3825541157)) (node (lf 6107521091) (lf 8855364999165921312826) (lf 6107521091) (lf 6107521091)) (node (lf 893003) (lf 6493974566855176880140) (lf 893003) (lf 893003))) (node (node (lf 9597722763) (lf 3424627) (lf 9597722763) (lf 9597722763)) (node (lf 97318524477583) (lf 1144052852877934716) (lf 97318524477583) (lf 97318524477583)) (node (lf 53331750412365) (lf 1026933971449708622) (lf 53331750412365) (lf 53331750412365)) (node (lf 1974385) (lf 118756785979406) (lf 1974385) (lf 1974385))) (node (node (lf 12013723795) (lf 139646903238684) (lf 12013723795) (lf 12013723795)) (node (lf 12819259559) (lf 1026943867054456860) (lf 12819259559) (lf 12819259559)) (node (lf 6510288981) (lf 9371981940512506298464) (lf 6510288981) (lf 6510288981)) (node (lf 134155989614776) (lf 846766899965755414) (lf 134155989614776) (lf 134155989614776))) (node (node (lf 1279039888305586188) (lf 1035930177802911802) (lf 1279039888305586188) (lf 1279039888305586188)) (node (lf 5570650179) (lf 9298239972726016966702) (lf 5570650179) (lf 5570650179)) (node (lf 843875) (lf 138003474743352) (lf 843875) (lf 843875)) (node (lf 3227925) (lf 7231916400593078714404) (lf 3227925) (lf 3227925)))) (node (node (node (lf 1597579) (lf 3408215) (lf 7674737355146901635140) (lf 1597579)) (node (lf 3959808043) (lf 1135026961791287386) (lf 3959808043) (lf 3959808043)) (node (lf 44535388872717) (lf 8412724206189379584058) (lf 44535388872717) (lf 44535388872717)) (node (lf 2056431) (lf 846777894411108364) (lf 2056431) (lf 2056431))) (node (node (lf 9887797112474236461060) (lf 3383707) (lf 9887797112474236461060) (lf 9887797112474236461060)) (node (lf 11216124826914795094032) (lf 98961684070428) (lf 11216124826914795094032) (lf 11216124826914795094032)) (node (lf 123709085573325) (lf 8486529207877977800782) (lf 123709085573325) (lf 123709085573325)) (node (lf 1085498367919390896) (lf 7010483405318030360596) (lf 1085498367919390896) (lf 1085498367919390896))) (node (node (lf 98966046916740) (lf 1080959577006932014) (lf 98966046916740) (lf 98966046916740)) (node (lf 12416622761) (lf 7600869301964008489006) (lf 12416622761) (lf 12416622761)) (node (lf 121510733373595) (lf 1022431474018287628) (lf 121510733373595) (lf 121510733373595)) (node (lf 1711436586065756268) (lf 846764701210902554) (lf 1711436586065756268) (lf 1711436586065756268))) (node (node (lf 1318945) (lf 981896878013235276) (lf 1318945) (lf 1318945)) (node (lf 112713432342723) (lf 9371864822732938641460) (lf 112713432342723) (lf 112713432342723)) (node (lf 134705812644005) (lf 16845930564) (lf 134705812644005) (lf 134705812644005)) (node (lf 3211553) (lf 990900780679086116) (lf 3211553) (lf 3211553)))) (node (node (node (lf 319495) (lf 3440993) (lf 1044956073117417542) (lf 319495)) (node (lf 11476967565) (lf 1144037459580928096) (lf 11476967565) (lf 11476967565)) (node (lf 130306960629901) (lf 8043708269816829296716) (lf 130306960629901) (lf 130306960629901)) (node (lf 16175177957) (lf 114358605185036) (lf 16175177957) (lf 16175177957))) (node (node (lf 1187857) (lf 98959536390149) (lf 1187857) (lf 1187857)) (node (lf 12550840499) (lf 1135009369000722460) (lf 12550840499) (lf 12550840499)) (node (lf 8265082710607389065360) (lf 1035951066443415636) (lf 8265082710607389065360) (lf 8265082710607389065360)) (node (lf 2007251) (lf 990888684977258516) (lf 2007251) (lf 2007251))) (node (node (lf 5973155865) (lf 981883683873701940) (lf 5973155865) (lf 5973155865)) (node (lf 9224218816401005428890) (lf 7600977388355065577518) (lf 9224218816401005428890) (lf 9224218816401005428890)) (node (lf 6510338139) (lf 9932922900) (lf 6510338139) (lf 6510338139)) (node (lf 17114808510) (lf 114359544709146) (lf 17114808510) (lf 17114808510))) (node (node (lf 1351717) (lf 981897977390645326) (lf 1351717) (lf 1351717)) (node (lf 8486430125394151096454) (lf 8412697181293080428596) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 131407143297191) (lf 2056412) (lf 131407143297191) (lf 131407143297191)) (node (lf 3309873) (lf 7674728336952530599984) (lf 3309873) (lf 3309873)))) (node (node (node (lf 1646725) (lf 3228009) (lf 1646725) (lf 1646725)) (node (lf 1062952877562298508) (lf 1080990361923141639) (lf 1062952877562298508) (lf 1062952877562298508)) (node (lf 100949364644900102929465358) (lf 8855419052257054507084) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 7449927759) (lf 91268994875406) (lf 7449927759) (lf 7449927759))) (node (node (lf 11879456909) (lf 119852807454725) (lf 11879456909) (lf 11879456909)) (node (lf 11363716796102272647188) (lf 1080977167783411740) (lf 11363716796102272647188) (lf 11363716796102272647188)) (node (lf 12544182333624451366932) (lf 9298167939321234718810) (lf 12544182333624451366932) (lf 12544182333624451366932)) (node (lf 2072821) (lf 104463537258516) (lf 2072821) (lf 2072821))) (node (node (lf 10404224881745549475850) (lf 918836583665713157) (lf 10404224881745549475850) (lf 10404224881745549475850)) (node (lf 140200551866543) (lf 1135002771931168814) (lf 140200551866543) (lf 140200551866543)) (node (lf 1585320401457315872) (lf 124809335013408) (lf 1585320401457315872) (lf 1585320401457315872)) (node (lf 3227913) (lf 855787294031331360) (lf 3227913) (lf 3227913))) (node (node (lf 88859811084653856798556166) (lf 1144027563506122757) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 14027399367) (lf 9372026952319524274228) (lf 14027399367) (lf 14027399367)) (node (lf 15638257893) (lf 990873291277369356) (lf 15638257893) (lf 15638257893)) (node (lf 3375425) (lf 891813887597920312) (lf 3375425) (lf 3375425))))) (node (node (node (node (lf 548899) (lf 3211601) (lf 15570796648) (lf 548899)) (node (lf 7046897705) (lf 138547391594580) (lf 7046897705) (lf 7046897705)) (node (lf 13758980291) (lf 1008908577555513402) (lf 13758980291) (lf 13758980291)) (node (lf 909387) (lf 990879888347234316) (lf 909387) (lf 909387))) (node (node (lf 10403045515) (lf 3252619) (lf 10403045515) (lf 10403045515)) (node (lf 131404458746023) (lf 927837185984806940) (lf 131404458746023) (lf 131404458746023)) (node (lf 62128917192783) (lf 1144027563506171982) (lf 62128917192783) (lf 62128917192783)) (node (lf 13577312605488510992464) (lf 127552879132686) (lf 13577312605488510992464) (lf 13577312605488510992464))) (node (node (lf 7748434236364146507923) (lf 837765197128482862) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 104465954128038) (lf 1144037459110920220) (lf 104465954128038) (lf 104465954128038)) (node (lf 15101272265) (lf 9298194966416557129828) (lf 15101272265) (lf 15101272265)) (node (lf 1040507) (lf 891816090379272214) (lf 1040507) (lf 1040507))) (node (node (lf 10805764239) (lf 1080966172666970119) (lf 10805764239) (lf 10805764239)) (node (lf 13624729795) (lf 7600896326860307644468) (lf 13624729795) (lf 13624729795)) (node (lf 1859747) (lf 16846127292) (lf 1859747) (lf 1859747)) (node (lf 3227927) (lf 891816091318796324) (lf 3227927) (lf 3227927)))) (node (node (node (lf 7158066364012550996100) (lf 3211609) (lf 936856480941473860) (lf 7158066364012550996100)) (node (lf 1400995) (lf 1144034160575987719) (lf 1400995) (lf 1400995)) (node (lf 12249124497688531386380) (lf 9371954898024021098554) (lf 12249124497688531386380) (lf 12249124497688531386380)) (node (lf 1859755) (lf 972880883000999948) (lf 1859755) (lf 1859755))) (node (node (lf 918813498284261508) (lf 3506559) (lf 918813498284261508) (lf 918813498284261508)) (node (lf 132503030849705) (lf 1035926877187244060) (lf 132503030849705) (lf 132503030849705)) (node (lf 132505178595529) (lf 9298194954321929224270) (lf 132505178595529) (lf 132505178595529)) (node (lf 958563) (lf 720657310548230164) (lf 958563) (lf 958563))) (node (node (lf 1253527) (lf 1144009971790233646) (lf 1253527) (lf 1253527)) (node (lf 11585104751532957909034) (lf 9297969756748374245422) (lf 11585104751532957909034) (lf 11585104751532957909034)) (node (lf 9224362949183415074970) (lf 15234859020) (lf 9224362949183415074970) (lf 9224362949183415074970)) (node (lf 1139548161054703804) (lf 990879889286758426) (lf 1139548161054703804) (lf 1139548161054703804))) (node (node (lf 6509830169) (lf 1035940073407561804) (lf 6509830169) (lf 6509830169)) (node (lf 8412634141899923931268) (lf 8412643138097551884340) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 8707908163813707907236) (lf 15235334214) (lf 8707908163813707907236) (lf 8707908163813707907236)) (node (lf 3178789) (lf 12617826342) (lf 3178789) (lf 3178789)))) (node (node (node (lf 1368199) (lf 3539297) (lf 120960238469200) (lf 1368199)) (node (lf 15906250917) (lf 1035953267547095140) (lf 15906250917) (lf 15906250917)) (node (lf 8707854109071898132620) (lf 8855365009061525962828) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 16980484325) (lf 9396011020) (lf 16980484325) (lf 16980484325))) (node (node (lf 5435957263) (lf 102263507337244) (lf 5435957263) (lf 5435957263)) (node (lf 1466531) (lf 981896874993221660) (lf 1466531) (lf 1466531)) (node (lf 8855446076609772716176) (lf 1035953265466703956) (lf 8855446076609772716176) (lf 8855446076609772716176)) (node (lf 2056371) (lf 855787293226024980) (lf 2056371) (lf 2056371))) (node (node (lf 14563877015) (lf 1026919680013271092) (lf 14563877015) (lf 14563877015)) (node (lf 16980091067) (lf 9298077843139431333934) (lf 16980091067) (lf 16980091067)) (node (lf 8523620447) (lf 1022435872735952918) (lf 8523620447) (lf 8523620447)) (node (lf 3195139) (lf 127553684439066) (lf 3195139) (lf 3195139))) (node (node (lf 10773348921001831055364) (lf 1008919575289135182) (lf 10773348921001831055364) (lf 10773348921001831055364)) (node (lf 1646665) (lf 9371927873127721943092) (lf 1646665) (lf 1646665)) (node (lf 1071983720075411622) (lf 16846225512) (lf 1071983720075411622) (lf 1071983720075411622)) (node (lf 3506485) (lf 108863462883376) (lf 3506485) (lf 3506485)))) (node (node (node (lf 1384601) (lf 3457387) (lf 1384601) (lf 1384601)) (node (lf 26941189316623) (lf 1144040757645852677) (lf 26941189316623) (lf 26941189316623)) (node (lf 114912858300559) (lf 9298167931624653324364) (lf 114912858300559) (lf 114912858300559)) (node (lf 7449731119) (lf 12617629710) (lf 7449731119) (lf 7449731119))) (node (node (lf 14027202705) (lf 125353251864604) (lf 14027202705) (lf 14027202705)) (node (lf 103916265447573) (lf 123151745450012) (lf 103916265447573) (lf 103916265447573)) (node (lf 12544308436063486509076) (lf 9371972930014716657754) (lf 12544308436063486509076) (lf 12544308436063486509076)) (node (lf 16980549813) (lf 7674737328758622568468) (lf 16980549813) (lf 16980549813))) (node (node (lf 12550627467) (lf 102260219002885) (lf 12550627467) (lf 12550627467)) (node (lf 2089151) (lf 8855419035764380090414) (lf 2089151) (lf 2089151)) (node (lf 123709890961617) (lf 15235022880) (lf 123709890961617) (lf 123709890961617)) (node (lf 3178765) (lf 12617777184) (lf 3178765) (lf 3178765))) (node (node (lf 127005338443943) (lf 119852807913477) (lf 127005338443943) (lf 127005338443943)) (node (lf 14564270277) (lf 8043699252721969889338) (lf 14564270277) (lf 14564270277)) (node (lf 15638257865) (lf 5682272791614206427148) (lf 15638257865) (lf 15638257865)) (node (lf 3522881) (lf 1044939579771912254) (lf 3522881) (lf 3522881))))) (node (node (node (node (lf 1335429) (lf 3342673) (lf 882809986878046270) (lf 1335429)) (node (lf 15637749927) (lf 1008926172224684122) (lf 15637749927) (lf 15637749927)) (node (lf 14698537163) (lf 1135009369000935482) (lf 14698537163) (lf 14698537163)) (node (lf 614443) (lf 7231862344203410636812) (lf 614443) (lf 614443))) (node (node (lf 13624369291) (lf 3375485) (lf 13624369291) (lf 13624369291)) (node (lf 8781505959783715651726) (lf 1026916379263352860) (lf 8781505959783715651726) (lf 8781505959783715651726)) (node (lf 62127843418129) (lf 8855419053356566134862) (lf 62127843418129) (lf 62127843418129)) (node (lf 132507192074449) (lf 7010456383720266088468) (lf 132507192074449) (lf 132507192074449))) (node (node (lf 46732801155093) (lf 95663149137925) (lf 46732801155093) (lf 46732801155093)) (node (lf 104465551376534) (lf 1144039658134208540) (lf 104465551376534) (lf 104465551376534)) (node (lf 52232909905947) (lf 9372081021903331885156) (lf 52232909905947) (lf 52232909905947)) (node (lf 2089211) (lf 990899680227917846) (lf 2089211) (lf 2089211))) (node (node (lf 12819062935) (lf 1135009369739460666) (lf 12819062935) (lf 12819062935)) (node (lf 1613893) (lf 8855274923874838855732) (lf 1613893) (lf 1613893)) (node (lf 57731139018789) (lf 2056380) (lf 57731139018789) (lf 57731139018789)) (node (lf 3277083) (lf 7674701308757696561188) (lf 3277083) (lf 3277083)))) (node (node (node (lf 303109) (lf 3391835) (lf 120959433162820) (lf 303109)) (node (lf 12550791339) (lf 1035951066443415557) (lf 12550791339) (lf 12550791339)) (node (lf 121510062301387) (lf 9371972912422530613306) (lf 121510062301387) (lf 121510062301387)) (node (lf 9224444023323630321834) (lf 7231979437793722482700) (lf 9224444023323630321834) (lf 9224444023323630321834))) (node (node (lf 9961593089371192508422) (lf 9060384773) (lf 9961593089371192508422) (lf 9961593089371192508422)) (node (lf 1080961229026295952) (lf 918836583665713180) (lf 1080961229026295952) (lf 1080961229026295952)) (node (lf 123709085556937) (lf 9372081009808703979598) (lf 123709085556937) (lf 123709085556937)) (node (lf 974931) (lf 7010501419716539875348) (lf 974931) (lf 974931))) (node (node (lf 2214797335) (lf 837768495663366196) (lf 2214797335) (lf 2214797335)) (node (lf 94905178124557991190806554) (lf 837765193840148526) (lf 94905178124557991190806554) (lf 94905178124557991190806554)) (node (lf 139103053766861) (lf 15234875406) (lf 139103053766861) (lf 139103053766861)) (node (lf 2089087) (lf 990888685379911706) (lf 2089087) (lf 2089087))) (node (node (lf 15100813457) (lf 1135019265209892940) (lf 15100813457) (lf 15100813457)) (node (lf 1630279) (lf 9371873829932193398836) (lf 1630279) (lf 1630279)) (node (lf 65428391796839) (lf 15235416144) (lf 65428391796839) (lf 65428391796839)) (node (lf 3227943) (lf 936839988267057190) (lf 3227943) (lf 3227943)))) (node (node (node (lf 1106053) (lf 3457381) (lf 14496284760) (lf 1106053)) (node (lf 12684927117) (lf 1135032458745249797) (lf 12684927117) (lf 12684927117)) (node (lf 44535523139599) (lf 1008918473160163404) (lf 44535523139599) (lf 44535523139599)) (node (lf 2072813) (lf 666610816484802574) (lf 2072813) (lf 2072813))) (node (node (lf 3288604689) (lf 112155286536199) (lf 3288604689) (lf 3288604689)) (node (lf 1482805) (lf 1080976068271767580) (lf 1482805) (lf 1482805)) (node (lf 5704933443) (lf 1135033558256894036) (lf 5704933443) (lf 5704933443)) (node (lf 1126034062429536434) (lf 120958896734228) (lf 1126034062429536434) (lf 1126034062429536434))) (node (node (lf 12416458905) (lf 1080962875541815348) (lf 12416458905) (lf 12416458905)) (node (lf 4228341807) (lf 8265069182209072152622) (lf 4228341807) (lf 4228341807)) (node (lf 69825364451407) (lf 15234940950) (lf 69825364451407) (lf 69825364451407)) (node (lf 3416479) (lf 7010510433512864399392) (lf 3416479) (lf 3416479))) (node (node (lf 12148088997) (lf 1035941172919189582) (lf 12148088997) (lf 12148088997)) (node (lf 7047028807) (lf 9298167918430513791028) (lf 7047028807) (lf 7047028807)) (node (lf 57731273498665) (lf 639588119208902668) (lf 57731273498665) (lf 57731273498665)) (node (lf 3277113) (lf 14765391920) (lf 3277113) (lf 3277113)))) (node (node (node (lf 1138699) (lf 3375473) (lf 1138699) (lf 1138699)) (node (lf 34637770711055) (lf 1135039056419192944) (lf 34637770711055) (lf 34637770711055)) (node (lf 131405532684431) (lf 9371972922318135263308) (lf 131405532684431) (lf 131405532684431)) (node (lf 16175194287) (lf 7305793436785970806798) (lf 16175194287) (lf 16175194287))) (node (node (lf 1812111379) (lf 126452763508764) (lf 1812111379) (lf 1812111379)) (node (lf 9002857885867424759956) (lf 138546787287068) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 6376071191) (lf 9298239996915272777818) (lf 6376071191) (lf 6376071191)) (node (lf 974951) (lf 114359142055956) (lf 974951) (lf 974951))) (node (node (lf 981886983751221386) (lf 981886982274367546) (lf 981886983751221386) (lf 981886983751221386)) (node (lf 3825606689) (lf 8486511175887282241582) (lf 3825606689) (lf 3825606689)) (node (lf 123709823844560) (lf 15235055652) (lf 123709823844560) (lf 123709823844560)) (node (lf 3162383) (lf 114359947362336) (lf 3162383) (lf 3162383))) (node (node (lf 15503515811) (lf 123154228576340) (lf 15503515811) (lf 15503515811)) (node (lf 15638143177) (lf 8855355991966666555450) (lf 15638143177) (lf 15638143177)) (node (lf 132506789388457) (lf 846761401736445964) (lf 132506789388457) (lf 132506789388457)) (node (lf 3244363) (lf 13154877508) (lf 3244363) (lf 3244363))))) (node (node (node (node (lf 1335431) (lf 3473749) (lf 120959030509630) (lf 1335431)) (node (lf 12416589993) (lf 1080983764853276677) (lf 12416589993) (lf 12416589993)) (node (lf 8043708269824413548682) (lf 8486484160886587736122) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 2056429) (lf 738667311011233804) (lf 2056429) (lf 2056429))) (node (node (lf 42333143965709) (lf 3473789) (lf 42333143965709) (lf 42333143965709)) (node (lf 3288719401) (lf 1144009971319816220) (lf 3288719401) (lf 3288719401)) (node (lf 101553310987325458780586000) (lf 8486511193479468286030) (lf 101553310987325458780586000) (lf 101553310987325458780586000)) (node (lf 132506789224625) (lf 693635712783958036) (lf 132506789224625) (lf 132506789224625))) (node (node (lf 83418980840614172431630340) (lf 1008901982968873006) (lf 83418980840614172431630340) (lf 83418980840614172431630340)) (node (lf 1405154423310975000) (lf 1135039055815114780) (lf 1405154423310975000) (lf 1405154423310975000)) (node (lf 12765696388194831515674) (lf 9372081028500401651824) (lf 12765696388194831515674) (lf 12765696388194831515674)) (node (lf 1711436586065756268) (lf 120956346155030) (lf 1711436586065756268) (lf 1711436586065756268))) (node (node (lf 104464343318678) (lf 112155823800325) (lf 104464343318678) (lf 104464343318678)) (node (lf 55531042054213) (lf 918833285667848244) (lf 55531042054213) (lf 55531042054213)) (node (lf 107598678076773038304280612) (lf 16845881406) (lf 107598678076773038304280612) (lf 107598678076773038304280612)) (node (lf 3473693) (lf 990899681167441956) (lf 3473693) (lf 3473693)))) (node (node (node (lf 1351813) (lf 3539291) (lf 8560226107782356140102) (lf 1351813)) (node (lf 11879669925) (lf 1080987064931844192) (lf 11879669925) (lf 11879669925)) (node (lf 121510062301381) (lf 9298239979323086733370) (lf 121510062301381) (lf 121510062301381)) (node (lf 7584194637) (lf 882782499087351820) (lf 7584194637) (lf 7584194637))) (node (node (lf 11745222795) (lf 95660598853637) (lf 11745222795) (lf 11745222795)) (node (lf 3557187603) (lf 1008908577555300380) (lf 3557187603) (lf 3557187603)) (node (lf 132505178579089) (lf 1080983764853276756) (lf 132505178579089) (lf 132505178579089)) (node (lf 679987) (lf 8560027921910960783380) (lf 679987) (lf 679987))) (node (node (lf 3825410069) (lf 98964972666932) (lf 3825410069) (lf 3825410069)) (node (lf 105015911211163) (lf 8486340039101441851438) (lf 105015911211163) (lf 105015911211163)) (node (lf 138553499295962) (lf 1022425976996937748) (lf 138553499295962) (lf 138553499295962)) (node (lf 14093884496544365527102) (lf 882808891392950298) (lf 14093884496544365527102) (lf 14093884496544365527102))) (node (node (lf 11208532131) (lf 1144026464598868044) (lf 11208532131) (lf 11208532131)) (node (lf 113812943986883) (lf 1080962874132299828) (lf 113812943986883) (lf 113812943986883)) (node (lf 108203214782563847118798886) (lf 15235481688) (lf 108203214782563847118798886) (lf 108203214782563847118798886)) (node (lf 3408175) (lf 12617908272) (lf 3408175) (lf 3408175)))) (node (node (node (lf 1646727) (lf 3424615) (lf 1646727) (lf 1646727)) (node (lf 846773498378748044) (lf 1144039658604183652) (lf 846773498378748044) (lf 846773498378748044)) (node (lf 52232104534031) (lf 1135019264605585484) (lf 52232104534031) (lf 52232104534031)) (node (lf 8523751535) (lf 7231844330904412749838) (lf 8523751535) (lf 8523751535))) (node (node (lf 10805715087) (lf 113258757996572) (lf 10805715087) (lf 10805715087)) (node (lf 31339638464533) (lf 981897974504865820) (lf 31339638464533) (lf 31339638464533)) (node (lf 14698569875) (lf 1144052852273938516) (lf 14698569875) (lf 14698569875)) (node (lf 8389566517) (lf 7231979442191768993812) (lf 8389566517) (lf 8389566517))) (node (node (lf 1269787) (lf 1144013269854748677) (lf 1269787) (lf 1269787)) (node (lf 12819325103) (lf 9371873826633658515502) (lf 12819325103) (lf 12819325103)) (node (lf 53332690018337) (lf 15234973722) (lf 53332690018337) (lf 53332690018337)) (node (lf 3547567) (lf 96767761055776) (lf 3547567) (lf 3547567))) (node (node (lf 1368103) (lf 1135020364117164037) (lf 1368103) (lf 1368103)) (node (lf 5973352521) (lf 8855473082258443518004) (lf 5973352521) (lf 5973352521)) (node (lf 13282128667113555558440) (lf 846758103201513484) (lf 13282128667113555558440) (lf 13282128667113555558440)) (node (lf 3473723) (lf 7231979461982978293816) (lf 3473723) (lf 3473723)))) (node (node (node (lf 5033271307) (lf 3482023) (lf 5033271307) (lf 5033271307)) (node (lf 97318524510375) (lf 1144046255204073479) (lf 97318524510375) (lf 97318524510375)) (node (lf 1071971074416656526) (lf 9372026965513663807564) (lf 1071971074416656526) (lf 1071971074416656526)) (node (lf 17114718415) (lf 891790797853736974) (lf 17114718415) (lf 17114718415))) (node (node (lf 10403094675) (lf 131950455947292) (lf 10403094675) (lf 10403094675)) (node (lf 12416606359) (lf 1035947767908483100) (lf 12416606359) (lf 12416606359)) (node (lf 12618104422856315781190) (lf 9298185957018279116896) (lf 12618104422856315781190) (lf 12618104422856315781190)) (node (lf 15638143161) (lf 9932881940) (lf 15638143161) (lf 15638143161))) (node (node (lf 18143888187405) (lf 1008908577555300359) (lf 18143888187405) (lf 18143888187405)) (node (lf 175926021586976) (lf 9371972905825460846638) (lf 175926021586976) (lf 175926021586976)) (node (lf 123709555343520) (lf 936845486160740400) (lf 123709555343520) (lf 123709555343520)) (node (lf 3293455) (lf 127554087092256) (lf 3293455) (lf 3293455))) (node (node (lf 2751782949) (lf 125353386082388) (lf 2751782949) (lf 2751782949)) (node (lf 5167996995) (lf 8043708259921224646714) (lf 5167996995) (lf 5167996995)) (node (lf 16175145129) (lf 990876589812301836) (lf 16175145129) (lf 16175145129)) (node (lf 3457357) (lf 13289095238) (lf 3457357) (lf 3457357)))))) (node (node (node (node (node (lf 155659) (lf 3457359) (lf 1802428) (lf 155659)) (node (lf 7046766629) (lf 131948912214023) (lf 7046766629) (lf 7046766629)) (node (lf 6107521035) (lf 9298086856935755857978) (lf 6107521035) (lf 6107521035)) (node (lf 892971) (lf 846764700271378444) (lf 892971) (lf 892971))) (node (node (lf 10403029131) (lf 3473779) (lf 10403029131) (lf 10403029131)) (node (lf 105015240155279) (lf 810743593928343580) (lf 105015240155279) (lf 105015240155279)) (node (lf 62127843434573) (lf 1035941170838667342) (lf 62127843434573) (lf 62127843434573)) (node (lf 62129856913489) (lf 120955809284110) (lf 62129856913489) (lf 62129856913489))) (node (node (lf 14161207443) (lf 139646432673799) (lf 14161207443) (lf 14161207443)) (node (lf 12819259543) (lf 1035951066443415580) (lf 12819259543) (lf 12819259543)) (node (lf 5973385241) (lf 9298240000213807661152) (lf 5973385241) (lf 5973385241)) (node (lf 15571026104) (lf 7305658333195195957270) (lf 15571026104) (lf 15571026104))) (node (node (lf 10805797015) (lf 1035930177937129530) (lf 10805797015) (lf 10805797015)) (node (lf 13356277955) (lf 9372026949020989390894) (lf 13356277955) (lf 13356277955)) (node (lf 1876195) (lf 15235219512) (lf 1876195) (lf 1876195)) (node (lf 3277077) (lf 96768029491236) (lf 3277077) (lf 3277077)))) (node (node (node (lf 1335443) (lf 3424599) (lf 990900782826569796) (lf 1335443)) (node (lf 3959775267) (lf 1135026961925505114) (lf 3959775267) (lf 3959775267)) (node (lf 12249124497688531386436) (lf 8486511182484352008250) (lf 12249124497688531386436) (lf 12249124497688531386436)) (node (lf 1958091) (lf 101164465455116) (lf 1958091) (lf 1958091))) (node (node (lf 9731940491) (lf 3408255) (lf 9731940491) (lf 9731940491)) (node (lf 11879702697) (lf 981883680853491740) (lf 11879702697) (lf 11879702697)) (node (lf 132505178595533) (lf 9298185947122674466894) (lf 132505178595533) (lf 132505178595533)) (node (lf 1085498367650955440) (lf 7231844334202947633172) (lf 1085498367650955440) (lf 1085498367650955440))) (node (node (lf 98966248267908) (lf 1135002771930857477) (lf 98966248267908) (lf 98966248267908)) (node (lf 12416622745) (lf 8043591159733843034158) (lf 12416622745) (lf 12416622745)) (node (lf 1126020867820241098) (lf 124809334849548) (lf 1126020867820241098) (lf 1126020867820241098)) (node (lf 208915598835820) (lf 7010483408616565243930) (lf 208915598835820) (lf 208915598835820))) (node (node (lf 2214830105) (lf 1008918475643289676) (lf 2214830105) (lf 2214830105)) (node (lf 125907840311491) (lf 927840484922605620) (lf 125907840311491) (lf 125907840311491)) (node (lf 128108474179749) (lf 1022431477910601798) (lf 128108474179749) (lf 128108474179749)) (node (lf 3244321) (lf 8560262117887677497380) (lf 3244321) (lf 3244321)))) (node (node (node (lf 581639) (lf 3473761) (lf 14765572166) (lf 581639)) (node (lf 12684976269) (lf 1144037459110920199) (lf 12684976269) (lf 12684976269)) (node (lf 8707854109071898132676) (lf 8265069198701746569292) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 16980517101) (lf 972854491634925580) (lf 16980517101) (lf 16980517101))) (node (node (lf 1140973581) (lf 98964972404764) (lf 1140973581) (lf 1140973581)) (node (lf 12148170915) (lf 1144016568389681180) (lf 12148170915) (lf 12148170915)) (node (lf 8855378520966094717072) (lf 1080987063388209236) (lf 8855378520966094717072) (lf 8855378520966094717072)) (node (lf 2007219) (lf 792714904586289172) (lf 2007219) (lf 2007219))) (node (node (lf 10268893333) (lf 1008905279020367877) (lf 10268893333) (lf 10268893333)) (node (lf 9224227823600260169882) (lf 918829987132964910) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 53332690034767) (lf 15234924564) (lf 53332690034767) (lf 53332690034767)) (node (lf 140204511707326) (lf 120956614590490) (lf 140204511707326) (lf 140204511707326))) (node (node (lf 55528894275619) (lf 981897974504865799) (lf 55528894275619) (lf 55528894275619)) (node (lf 1035937878814244998) (lf 8486484157588052852788) (lf 1035937878814244998) (lf 1035937878814244998)) (node (lf 1071984270166999238) (lf 1859678) (lf 1071984270166999238) (lf 1071984270166999238)) (node (lf 3375413) (lf 990899681972748336) (lf 3375413) (lf 3375413)))) (node (node (node (lf 1253521) (lf 3309929) (lf 1253521) (lf 1253521)) (node (lf 1062952877964951692) (lf 1135033558256893957) (lf 1062952877964951692) (lf 1062952877964951692)) (node (lf 100949364644900102929432590) (lf 9298140910026889052236) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 7449927727) (lf 7674638246268285353998) (lf 7449927727) (lf 7449927727))) (node (node (lf 14026940557) (lf 119855827861532) (lf 14026940557) (lf 14026940557)) (node (lf 11363716797751741415444) (lf 1135020364117164060) (lf 11363716797751741415444) (lf 11363716797751741415444)) (node (lf 12544308436063486623764) (lf 9371954915616207143002) (lf 12544308436063486623764) (lf 12544308436063486623764)) (node (lf 2007269) (lf 7305793440084505690132) (lf 2007269) (lf 2007269))) (node (node (lf 10404368996933625331722) (lf 918836587491065914) (lf 10404368996933625331722) (lf 10404368996933625331722)) (node (lf 17114325179) (lf 1144009971320127534) (lf 17114325179) (lf 17114325179)) (node (lf 1585320401457250336) (lf 138003474546720) (lf 1585320401457250336) (lf 1585320401457250336)) (node (lf 3260681) (lf 972880884343177248) (lf 3260681) (lf 3260681))) (node (node (lf 10847144907794660253702) (lf 1144027563976278094) (lf 10847144907794660253702) (lf 10847144907794660253702)) (node (lf 14564270279) (lf 9372080995515052818484) (lf 14564270279) (lf 14564270279)) (node (lf 16175145191) (lf 666609716973174796) (lf 16175145191) (lf 16175145191)) (node (lf 3408193) (lf 12348801080) (lf 3408193) (lf 3408193))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3244369) (lf 7305793463174249873470) (lf 77978150488493595035746308)) (node (lf 11342766245) (lf 139646433132549) (lf 11342766245) (lf 11342766245)) (node (lf 14698520779) (lf 1026922976333430842) (lf 14698520779) (lf 14698520779)) (node (lf 909355) (lf 720652912501719052) (lf 909355) (lf 909355))) (node (node (lf 11476787339) (lf 3449251) (lf 11476787339) (lf 11476787339)) (node (lf 7010555477762724118670) (lf 95663149137948) (lf 7010555477762724118670) (lf 7010555477762724118670)) (node (lf 62127843434513) (lf 8265123242996786741326) (lf 62127843434513) (lf 62127843434513)) (node (lf 13577312605488510992432) (lf 5903633724897170210836) (lf 13577312605488510992432) (lf 13577312605488510992432))) (node (node (lf 1220629) (lf 837765197262700590) (lf 1220629) (lf 1220629)) (node (lf 104465954128022) (lf 1035953265466703900) (lf 104465954128022) (lf 104465954128022)) (node (lf 15101272217) (lf 9371981942711529554020) (lf 15101272217) (lf 15101272217)) (node (lf 1007707) (lf 972880883672088598) (lf 1007707) (lf 1007707))) (node (node (lf 12819112087) (lf 1080966174210916410) (lf 12819112087) (lf 12819112087)) (node (lf 14161600707) (lf 837768492375031860) (lf 14161600707) (lf 14161600707)) (node (lf 1876069) (lf 127558584074344) (lf 1876069) (lf 1876069)) (node (lf 3277079) (lf 972880884611612708) (lf 3277079) (lf 3277079)))) (node (node (node (lf 1089541) (lf 3227993) (lf 114362363281476) (lf 1089541)) (node (lf 1532075) (lf 1144034161180262490) (lf 1532075) (lf 1532075)) (node (lf 12249124496039062568972) (lf 8486529196882861523002) (lf 12249124496039062568972) (lf 12249124496039062568972)) (node (lf 2056395) (lf 120958896668684) (lf 2056395) (lf 2056395))) (node (node (lf 1171471) (lf 3539327) (lf 1171471) (lf 1171471)) (node (lf 132503030849681) (lf 1080962874132037660) (lf 132503030849681) (lf 132503030849681)) (node (lf 132506252353743) (lf 9371981930616901648462) (lf 132506252353743) (lf 132506252353743)) (node (lf 958547) (lf 87970862596116) (lf 958547) (lf 958547))) (node (node (lf 1237139) (lf 1144009971319816199) (lf 1237139) (lf 1237139)) (node (lf 11585104751532957909018) (lf 9371756733043346669614) (lf 11585104751532957909018) (lf 11585104751532957909018)) (node (lf 1126020317460381850) (lf 16845471756) (lf 1126020317460381850) (lf 1126020317460381850)) (node (lf 1139548161054572732) (lf 720660609083113498) (lf 1139548161054572732) (lf 1139548161054572732))) (node (node (lf 6509830161) (lf 1080976068271767557) (lf 6509830161) (lf 6509830161)) (node (lf 1026930679425286276) (lf 8486430114392524308532) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 9003056068993060733092) (lf 16845946950) (lf 9003056068993060733092) (lf 9003056068993060733092)) (node (lf 3195173) (lf 7231979452087373643814) (lf 3195173) (lf 3195173)))) (node (node (node (lf 1630343) (lf 3375461) (lf 14765654096) (lf 1630343)) (node (lf 12685025421) (lf 1035953267681312868) (lf 12685025421) (lf 12685025421)) (node (lf 8707854107422429315212) (lf 9298086866831360507980) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 15906676941) (lf 127552744914956) (lf 15906676941) (lf 15906676941))) (node (node (lf 2214731789) (lf 102263641554972) (lf 2214731789) (lf 2214731789)) (node (lf 1466515) (lf 1008918473160097820) (lf 1466515) (lf 1466515)) (node (lf 1728595) (lf 1080989262411497556) (lf 1728595) (lf 1728595)) (node (lf 1859795) (lf 882808890990297108) (lf 1859795) (lf 1859795))) (node (node (lf 10805780629) (lf 1026919677798285319) (lf 10805780629) (lf 10805780629)) (node (lf 16980091061) (lf 9371864819434403758126) (lf 16980091061) (lf 16980091061)) (node (lf 69825498701903) (lf 124809334931478) (lf 69825498701903) (lf 69825498701903)) (node (lf 3227907) (lf 7010501426313609642016) (lf 3227907) (lf 3227907))) (node (node (lf 12148056227) (lf 1026933973664432206) (lf 12148056227) (lf 12148056227)) (node (lf 4899528773) (lf 8412724202890844700724) (lf 4899528773) (lf 4899528773)) (node (lf 1908841) (lf 7010402336126691033100) (lf 1908841) (lf 1908841)) (node (lf 3522869) (lf 114361021104176) (lf 3522869) (lf 3522869)))) (node (node (node (lf 1646745) (lf 3506539) (lf 1646745) (lf 1646745)) (node (lf 34637904994319) (lf 1144040758115811430) (lf 34637904994319) (lf 34637904994319)) (node (lf 131405666967751) (lf 9371954907919625748556) (lf 131405666967751) (lf 131405666967751)) (node (lf 16175194343) (lf 7231979438893234110478) (lf 16175194343) (lf 16175194343))) (node (node (lf 7674638256168252850316) (lf 125351036682247) (lf 7674638256168252850316) (lf 7674638256168252850316)) (node (lf 134702591025301) (lf 125351037141020) (lf 134702591025301) (lf 134702591025301)) (node (lf 6376071251) (lf 8855473103149164445786) (lf 6376071251) (lf 6376071251)) (node (lf 16443547829) (lf 891794096388620308) (lf 16443547829) (lf 16443547829))) (node (node (lf 14698111115) (lf 102263507550266) (lf 14698111115) (lf 14698111115)) (node (lf 4228325425) (lf 9298140893534214635566) (lf 4228325425) (lf 4228325425)) (node (lf 123709890961569) (lf 16845635616) (lf 123709890961569) (lf 123709890961569)) (node (lf 3195149) (lf 7231979448788838760480) (lf 3195149) (lf 3195149))) (node (node (lf 15503532199) (lf 119855693643860) (lf 15503532199) (lf 15503532199)) (node (lf 15638012101) (lf 8265060181606887161914) (lf 15638012101) (lf 15638012101)) (node (lf 15638257833) (lf 5903633720499123699724) (lf 15638257833) (lf 15638257833)) (node (lf 3547567) (lf 12752224318) (lf 3547567) (lf 3547567))))) (node (node (node (node (lf 1597573) (lf 3375445) (lf 107764890763326) (lf 1597573)) (node (lf 11879653541) (lf 1026940570734198874) (lf 11879653541) (lf 11879653541)) (node (lf 13893197963) (lf 1144016568389894202) (lf 13893197963) (lf 13893197963)) (node (lf 109412288176133264657432618) (lf 7305649320498383061004) (lf 109412288176133264657432618) (lf 109412288176133264657432618))) (node (node (lf 7453250302387237781643) (lf 3391869) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 8781505959783715618958) (lf 1035923578652311580) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 62128917192777) (lf 9298140911126400680014) (lf 62128917192777) (lf 62128917192777)) (node (lf 132507192074417) (lf 7231817312605183361044) (lf 132507192074417) (lf 132507192074417))) (node (node (lf 46732801187861) (lf 95666437783598) (lf 46732801187861) (lf 46732801187861)) (node (lf 1515577) (lf 1080990361923141660) (lf 1515577) (lf 1515577)) (node (lf 12765696389844703002698) (lf 9298240003512342544486) (lf 12765696389844703002698) (lf 12765696389844703002698)) (node (lf 2056411) (lf 107762206408726) (lf 2056411) (lf 2056411))) (node (node (lf 12819062927) (lf 1144016568860000314) (lf 12819062927) (lf 12819062927)) (node (lf 46734412128323) (lf 9297996781644673400884) (lf 46734412128323) (lf 46734412128323)) (node (lf 59930162274341) (lf 124807321206846) (lf 59930162274341) (lf 59930162274341)) (node (lf 3375389) (lf 7969849213937586257956) (lf 3375389) (lf 3375389)))) (node (node (node (lf 565253) (lf 3440987) (lf 14765555780) (lf 565253)) (node (lf 11745452171) (lf 1035951068523839584) (lf 11745452171) (lf 11745452171)) (node (lf 114912724082829) (lf 8855473085556978401338) (lf 114912724082829) (lf 114912724082829)) (node (lf 1941613) (lf 855760901323079692) (lf 1941613) (lf 1941613))) (node (node (lf 9961593105863934074886) (lf 126452897726469) (lf 9961593105863934074886) (lf 9961593105863934074886)) (node (lf 1466419) (lf 927843783054671900) (lf 1466419) (lf 1466419)) (node (lf 132505178579145) (lf 1008926169741606996) (lf 132505178579145) (lf 132505178579145)) (node (lf 974899) (lf 7231862348601457147924) (lf 974899) (lf 974899))) (node (node (lf 3825410071) (lf 918833288956182580) (lf 3825410071) (lf 3825410071)) (node (lf 105016045559979) (lf 8043618181331607306286) (lf 105016045559979) (lf 105016045559979)) (node (lf 139103322218701) (lf 16845488142) (lf 139103322218701) (lf 139103322218701)) (node (lf 14093884496544902529118) (lf 96767358402586) (lf 14093884496544902529118) (lf 14093884496544902529118))) (node (node (lf 123156108083344) (lf 1144026463994478597) (lf 123156108083344) (lf 123156108083344)) (node (lf 56630151028807) (lf 981883680853753908) (lf 56630151028807) (lf 56630151028807)) (node (lf 65427989127207) (lf 16846028880) (lf 65427989127207) (lf 65427989127207)) (node (lf 3260711) (lf 120957419896870) (lf 3260711) (lf 3260711)))) (node (node (node (lf 1187975) (lf 3506533) (lf 1802334) (lf 1187975)) (node (lf 15906349221) (lf 1135032459349426276) (lf 15906349221) (lf 15906349221)) (node (lf 52232238784583) (lf 1026932871938080844) (lf 52232238784583) (lf 52232238784583)) (node (lf 1941709) (lf 81373390077966) (lf 1941709) (lf 1941709))) (node (node (lf 5436088337) (lf 112159246352412) (lf 5436088337) (lf 5436088337)) (node (lf 31339638579237) (lf 1135019264605519900) (lf 31339638579237) (lf 31339638579237)) (node (lf 5704933395) (lf 1144040757645852756) (lf 5704933395) (lf 5704933395)) (node (lf 2007157) (lf 103364025892884) (lf 2007157) (lf 2007157))) (node (node (lf 14563942553) (lf 1135006070465789957) (lf 14563942553) (lf 14563942553)) (node (lf 8523341883) (lf 8486430111093989425198) (lf 8523341883) (lf 8523341883)) (node (lf 8523604047) (lf 16845553686) (lf 8523604047) (lf 8523604047)) (node (lf 3449251) (lf 91270202834976) (lf 3449251) (lf 3449251))) (node (node (lf 15369314469) (lf 1035941173053407310) (lf 15369314469) (lf 15369314469)) (node (lf 5436416069) (lf 9371954894725486215220) (lf 5436416069) (lf 5436416069)) (node (lf 62129454243913) (lf 5682263784414951669772) (lf 62129454243913) (lf 62129454243913)) (node (lf 3359035) (lf 11811930160) (lf 3359035) (lf 3359035)))) (node (node (node (lf 1006739467) (lf 3408241) (lf 1006739467) (lf 1006739467)) (node (lf 91277957943850287122169894) (lf 1135039056553410672) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (node (lf 1071971074416656582) (lf 9298194953222417596492) (lf 1071971074416656582) (lf 1071971074416656582)) (node (lf 17114718439) (lf 7674728318260832927758) (lf 17114718439) (lf 17114718439))) (node (node (lf 5570207763) (lf 126452897726492) (lf 5570207763) (lf 5570207763)) (node (lf 9002839869819446395028) (lf 139646433132572) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 5973270551) (lf 9372026973210245202010) (lf 5973270551) (lf 5973270551)) (node (lf 16443580633) (lf 990910675210141716) (lf 16443580633) (lf 16443580633))) (node (node (lf 18143888236565) (lf 981886982408585274) (lf 18143888236565) (lf 18143888236565)) (node (lf 1441185969377509408) (lf 8855446057362144362542) (lf 1441185969377509408) (lf 1441185969377509408)) (node (lf 1013430876934635680) (lf 16845668388) (lf 1013430876934635680) (lf 1013430876934635680)) (node (lf 3211535) (lf 120957017243680) (lf 3211535) (lf 3211535))) (node (node (lf 15503581351) (lf 123154362794068) (lf 15503581351) (lf 15503581351)) (node (lf 8560262142083443769540) (lf 9298077849736501100602) (lf 8560262142083443769540) (lf 8560262142083443769540)) (node (lf 15638241481) (lf 7010456379322219577356) (lf 15638241481) (lf 15638241481)) (node (lf 3375437) (lf 972886383780364358) (lf 3375437) (lf 3375437))))) (node (node (node (node (lf 1597575) (lf 3490133) (lf 14765506622) (lf 1597575)) (node (lf 15637815465) (lf 1080983766262743130) (lf 15637815465) (lf 15637815465)) (node (lf 1679437) (lf 8855419042361449857082) (lf 1679437) (lf 1679437)) (node (lf 1941707) (lf 90169349013516) (lf 1941707) (lf 1941707))) (node (node (lf 9887580933094851559428) (lf 3506557) (lf 9887580933094851559428) (lf 9887580933094851559428)) (node (lf 7583703087) (lf 837768490630152220) (lf 7583703087) (lf 7583703087)) (node (lf 101553901350691461298487312) (lf 8855446074954330406990) (lf 101553901350691461298487312) (lf 101553901350691461298487312)) (node (lf 1085498367919587536) (lf 84672327663636) (lf 1085498367919587536) (lf 1085498367919587536))) (node (node (lf 810731505810817156) (lf 1026916381478387758) (lf 810731505810817156) (lf 810731505810817156)) (node (lf 1515701) (lf 1144046255204073500) (lf 1515701) (lf 1515701)) (node (lf 104576584825607806998102042) (lf 1022407284762116108) (lf 104576584825607806998102042) (lf 104576584825607806998102042)) (node (lf 1711436586065756268) (lf 14765178902) (lf 1711436586065756268) (lf 1711436586065756268))) (node (node (lf 104464343318670) (lf 112159112200268) (lf 104464343318670) (lf 104464343318670)) (node (lf 55531042086981) (lf 8043699249423435006004) (lf 55531042086981) (lf 55531042086981)) (node (lf 107598382910851810972958756) (lf 1022425980218163268) (lf 107598382910851810972958756) (lf 107598382910851810972958756)) (node (lf 3490077) (lf 8560172045895129923620) (lf 3490077) (lf 3490077)))) (node (node (node (lf 1613957) (lf 3318163) (lf 114362497499206) (lf 1613957)) (node (lf 12685025451) (lf 1135030260326170720) (lf 12685025451) (lf 12685025451)) (node (lf 121510062301325) (lf 9372026955618059157562) (lf 121510062301325) (lf 121510062301325)) (node (lf 8389501029) (lf 107761535320076) (lf 8389501029) (lf 8389501029))) (node (node (lf 13892706443) (lf 95666437472284) (lf 13892706443) (lf 13892706443)) (node (lf 3959840803) (lf 1026922976333217820) (lf 3959840803) (lf 3959840803)) (node (lf 132506252353737) (lf 1135026961187029076) (lf 132506252353737) (lf 132506252353737)) (node (lf 111830139851395718072385586) (lf 90169885884436) (lf 111830139851395718072385586) (lf 111830139851395718072385586))) (node (node (lf 5972893717) (lf 98961684070407) (lf 5972893717) (lf 5972893717)) (node (lf 9224227824150620029098) (lf 8855274920576303972398) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 1135030266232520908) (lf 124809334915092) (lf 1135030266232520908) (lf 1135030266232520908)) (node (lf 115457101795695841518534718) (lf 972880883940524058) (lf 115457101795695841518534718) (lf 115457101795695841518534718))) (node (node (lf 12013838499) (lf 113255335444485) (lf 12013838499) (lf 12013838499)) (node (lf 127007486189767) (lf 1135006070466052148) (lf 127007486189767) (lf 127007486189767)) (node (lf 108203214782563297027211302) (lf 16846094424) (lf 108203214782563297027211302) (lf 108203214782563297027211302)) (node (lf 3457327) (lf 7231979457584931782704) (lf 3457327) (lf 3457327)))) (node (node (node (lf 1187973) (lf 3457383) (lf 1187973) (lf 1187973)) (node (lf 1062952877965000868) (lf 1144039658738401380) (lf 1062952877965000868) (lf 1062952877965000868)) (node (lf 52232104501263) (lf 1144026463994544204) (lf 52232104501263) (lf 52232104501263)) (node (lf 7584211023) (lf 87970459942926) (lf 7584211023) (lf 7584211023))) (node (node (lf 11879456911) (lf 5637373957) (lf 11879456911) (lf 11879456911)) (node (lf 64325255864341) (lf 1008919572671741980) (lf 64325255864341) (lf 64325255864341)) (node (lf 119860928987282) (lf 8412724223781565628506) (lf 119860928987282) (lf 119860928987282)) (node (lf 7852564565) (lf 990896381558767636) (lf 7852564565) (lf 7852564565))) (node (node (lf 32437539397651) (lf 1144013270325116980) (lf 32437539397651) (lf 32437539397651)) (node (lf 1564859) (lf 981880382318870574) (lf 1564859) (lf 1564859)) (node (lf 53332689952801) (lf 124807187529760) (lf 53332689952801) (lf 53332689952801)) (node (lf 3383707) (lf 846777895753285664) (lf 3383707) (lf 3383707))) (node (node (lf 56628003282983) (lf 1135020364721520718) (lf 56628003282983) (lf 56628003282983)) (node (lf 7047094345) (lf 9298194940028278063156) (lf 7047094345) (lf 7047094345)) (node (lf 13282160193960348811304) (lf 7010429357724455305228) (lf 13282160193960348811304) (lf 13282160193960348811304)) (node (lf 3506491) (lf 855785090578890808) (lf 3506491) (lf 3506491)))) (node (node (node (lf 1812062219) (lf 3506545) (lf 1812062219) (lf 1812062219)) (node (lf 105015240155307) (lf 1144046255808168048) (lf 105015240155307) (lf 105015240155307)) (node (lf 1071971074416623758) (lf 9372081008709192351820) (lf 1071971074416623758) (lf 1071971074416623758)) (node (lf 17114718383) (lf 108861181181966) (lf 17114718383) (lf 17114718383))) (node (node (lf 12013707411) (lf 138547391594524) (lf 12013707411) (lf 12013707411)) (node (lf 12819308711) (lf 1080983764853276700) (lf 12819308711) (lf 12819308711)) (node (lf 12618104422856315781142) (lf 9371972933313251541088) (lf 12618104422856315781142) (lf 12618104422856315781142)) (node (lf 16376463576) (lf 127553281785876) (lf 16376463576) (lf 16376463576))) (node (node (lf 1279039888305635348) (lf 1008908580172857402) (lf 1279039888305635348) (lf 1279039888305635348)) (node (lf 175925618933792) (lf 8855473078959908634670) (lf 175925618933792) (lf 175925618933792)) (node (lf 1013430876934635680) (lf 138003474677808) (lf 1013430876934635680) (lf 1013430876934635680)) (node (lf 3326223) (lf 7010510435711887654948) (lf 3326223) (lf 3326223))) (node (node (lf 3288670247) (lf 126450682986501) (lf 3288670247) (lf 3288670247)) (node (lf 6107537483) (lf 8265069188806141919290) (lf 6107537483) (lf 6107537483)) (node (lf 8855486620552901755048) (lf 693631314737446924) (lf 8855486620552901755048) (lf 8855486620552901755048)) (node (lf 3490125) (lf 13960183888) (lf 3490125) (lf 3490125)))))) (node (node (node (node (node (lf 286731) (lf 3490127) (lf 127555966140510) (lf 286731)) (node (lf 3825606697) (lf 131950455947348) (lf 3825606697) (lf 3825606697)) (node (lf 99739700883462732043010058) (lf 9371873833230728282170) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 909411) (lf 7010483400919983849484) (lf 909411) (lf 909411))) (node (node (lf 11476770955) (lf 3506547) (lf 11476770955) (lf 11476770955)) (node (lf 131404458762415) (lf 837765192095219740) (lf 131404458762415) (lf 131404458762415)) (node (lf 53331750412361) (lf 1080977167783460942) (lf 53331750412361) (lf 53331750412361)) (node (lf 62129722695761) (lf 14765113358) (lf 62129722695761) (lf 62129722695761))) (node (node (lf 12013756563) (lf 139647037456412) (lf 12013756563) (lf 12013756563)) (node (lf 12013854871) (lf 1080987063388209180) (lf 12013854871) (lf 12013854871)) (node (lf 6510288969) (lf 9372026976508780085344) (lf 6510288969) (lf 6510288969)) (node (lf 2056315) (lf 96767089967126) (lf 2056315) (lf 2056315))) (node (node (lf 10805797007) (lf 1080966172666970117) (lf 10805797007) (lf 10805797007)) (node (lf 13624713411) (lf 9372080992216517935150) (lf 13624713411) (lf 13624713411)) (node (lf 1892579) (lf 16845832248) (lf 1892579) (lf 1892579)) (node (lf 3162391) (lf 7231952429390097743908) (lf 3162391) (lf 3162391)))) (node (node (node (lf 1597587) (lf 3473751) (lf 891820484667686980) (lf 1597587)) (node (lf 3959775243) (lf 1144034160575987717) (lf 3959775243) (lf 3959775243)) (node (lf 12248998395249496195084) (lf 8855446063959214129210) (lf 12248998395249496195084) (lf 12248998395249496195084)) (node (lf 1958059) (lf 855787292689154060) (lf 1958059) (lf 1958059))) (node (node (lf 13758472331) (lf 3441023) (lf 13758472331) (lf 13758472331)) (node (lf 11879702673) (lf 1008905279020367900) (lf 11879702673) (lf 11879702673)) (node (lf 114912858316945) (lf 9371972923417646891086) (lf 114912858316945) (lf 114912858316945)) (node (lf 1085497268139327664) (lf 7674566191972782178324) (lf 1085497268139327664) (lf 1085497268139327664))) (node (node (lf 1237015) (lf 1135002772535476270) (lf 1237015) (lf 1237015)) (node (lf 1531963) (lf 8264952088618760306734) (lf 1531963) (lf 1531963)) (node (lf 1126020867820241050) (lf 124803965763596) (lf 1126020867820241050) (lf 1126020867820241050)) (node (lf 139104127525053) (lf 7305631313796454940698) (lf 139104127525053) (lf 139104127525053))) (node (node (lf 2214830097) (lf 1026932874152804428) (lf 2214830097) (lf 2214830097)) (node (lf 125907840344261) (lf 8043708256622689763380) (lf 125907840344261) (lf 125907840344261)) (node (lf 9003074085041039229124) (lf 1022435875957178438) (lf 9003074085041039229124) (lf 9003074085041039229124)) (node (lf 3277089) (lf 11006623780) (lf 3277089) (lf 3277089)))) (node (node (node (lf 1171591) (lf 3490145) (lf 13288325190) (lf 1171591)) (node (lf 12685025445) (lf 1144037459715145824) (lf 12685025445) (lf 12685025445)) (node (lf 8117504253868195217548) (lf 8412643151291691417676) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 16175177933) (lf 120955675066380) (lf 16175177933) (lf 16175177933))) (node (node (lf 2214731791) (lf 98965106622492) (lf 2214731791) (lf 2214731791)) (node (lf 12148170899) (lf 927853678659469340) (lf 12148170899) (lf 12148170899)) (node (lf 8855446076609906966672) (lf 1135030259721961556) (lf 8855446076609906966672) (lf 8855446076609906966672)) (node (lf 2056419) (lf 96766955749396) (lf 2056419) (lf 2056419))) (node (node (lf 10805780631) (lf 1008905281503756340) (lf 10805780631) (lf 10805780631)) (node (lf 12685107381) (lf 8043699246124900122670) (lf 12685107381) (lf 12685107381)) (node (lf 69825498701915) (lf 16845537300) (lf 69825498701915) (lf 69825498701915)) (node (lf 3162371) (lf 14765211674) (lf 3162371) (lf 3162371))) (node (node (lf 55528894308389) (lf 981897977524863054) (lf 55528894308389) (lf 55528894308389)) (node (lf 1035941177416278150) (lf 8855419039062914973748) (lf 1035941177416278150) (lf 1035941177416278150)) (node (lf 1071984270166999206) (lf 2056286) (lf 1071984270166999206) (lf 1071984270166999206)) (node (lf 3424565) (lf 107763951239216) (lf 3424565) (lf 3424565)))) (node (node (node (lf 1384593) (lf 3342697) (lf 1384593) (lf 1384593)) (node (lf 1433647) (lf 1135033558861054054) (lf 1433647) (lf 1433647)) (node (lf 100949364644899552838074382) (lf 9371927886321861476428) (lf 100949364644899552838074382) (lf 100949364644899552838074382)) (node (lf 8523735119) (lf 96766553096206) (lf 8523735119) (lf 8523735119))) (node (node (lf 11879587985) (lf 123151744991239) (lf 11879587985) (lf 11879587985)) (node (lf 103915996995749) (lf 1144027563506122780) (lf 103915996995749) (lf 103915996995749)) (node (lf 102762974708232082422267924) (lf 8855464095949909688410) (lf 102762974708232082422267924) (lf 102762974708232082422267924)) (node (lf 2007221) (lf 990899680093700116) (lf 2007221) (lf 2007221))) (node (node (lf 12550627475) (lf 927843786745823290) (lf 12550627475) (lf 12550627475)) (node (lf 1564847) (lf 8265123225404600696878) (lf 1564847) (lf 1564847)) (node (lf 12986944728738332016672) (lf 124805307940896) (lf 12986944728738332016672) (lf 12986944728738332016672)) (node (lf 3293449) (lf 120958896832544) (lf 3293449) (lf 3293449))) (node (node (lf 11342766243) (lf 1144027563506122759) (lf 11342766243) (lf 11342766243)) (node (lf 15638012103) (lf 7600977394952135344186) (lf 15638012103) (lf 15638012103)) (node (lf 132506789404873) (lf 8559955859918876213260) (lf 132506789404873) (lf 132506789404873)) (node (lf 3440961) (lf 882809993186279486) (lf 3440961) (lf 3440961))))) (node (node (node (node (lf 1138821) (lf 3260753) (lf 7674728344649111994430) (lf 1138821)) (node (lf 11879653543) (lf 139646903238740) (lf 11879653543) (lf 11879653543)) (node (lf 13758980235) (lf 1035930175722389562) (lf 13758980235) (lf 13758980235)) (node (lf 811083) (lf 87970325725196) (lf 811083) (lf 811083))) (node (node (lf 13624270987) (lf 3187075) (lf 13624270987) (lf 13624270987)) (node (lf 8781505959783715651750) (lf 981880382318559260) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 62127843418185) (lf 8412697195586731589710) (lf 62127843418185) (lf 62127843418185)) (node (lf 111225344864161882050265136) (lf 6493947549655459119124) (lf 111225344864161882050265136) (lf 111225344864161882050265136))) (node (node (lf 46732801122323) (lf 918829990421299246) (lf 46732801122323) (lf 46732801122323)) (node (lf 101167016493206) (lf 1080989262411497500) (lf 101167016493206) (lf 101167016493206)) (node (lf 123159866572952) (lf 9298240002412830916708) (lf 123159866572952) (lf 123159866572952)) (node (lf 1007675) (lf 103364160110614) (lf 1007675) (lf 1007675))) (node (node (lf 12819112079) (lf 1135009369000722437) (lf 12819112079) (lf 12819112079)) (node (lf 14161633475) (lf 8043618184630142189620) (lf 14161633475) (lf 14161633475)) (node (lf 59930430971973) (lf 1540195) (lf 59930430971973) (lf 59930430971973)) (node (lf 3162395) (lf 12617809956) (lf 3162395) (lf 3162395)))) (node (node (node (lf 106501) (lf 3277145) (lf 972885277960503364) (lf 106501)) (node (lf 1400971) (lf 1026943869269082208) (lf 1400971) (lf 1400971)) (node (lf 12249124497688531337228) (lf 8855464078357723643962) (lf 12249124497688531337228) (lf 12249124497688531337228)) (node (lf 2056363) (lf 103363489021964) (lf 2056363) (lf 2056363))) (node (node (lf 43433863553039) (lf 98964972404743) (lf 43433863553039) (lf 43433863553039)) (node (lf 16174686377) (lf 1135006070465789980) (lf 16174686377) (lf 16174686377)) (node (lf 123709085573265) (lf 9298239990318203011150) (lf 123709085573265) (lf 123709085573265)) (node (lf 958515) (lf 6125057704176870785044) (lf 958515) (lf 958515))) (node (node (lf 1253401) (lf 1144009971924451374) (lf 1253401) (lf 1253401)) (node (lf 11585104751532957843482) (lf 7527109347266800336942) (lf 11585104751532957843482) (lf 11585104751532957843482)) (node (lf 123709890977997) (lf 936826794463068174) (lf 123709890977997) (lf 123709890977997)) (node (lf 1139548160517701820) (lf 87971265249306) (lf 1139548160517701820) (lf 1139548160517701820))) (node (node (lf 10625756950164750401552) (lf 1080976069681348684) (lf 10625756950164750401552) (lf 10625756950164750401552)) (node (lf 1026932878448541828) (lf 8855364995867386429492) (lf 1026932878448541828) (lf 1026932878448541828)) (node (lf 9003074083391570215076) (lf 124808529166416) (lf 9003074083391570215076) (lf 9003074083391570215076)) (node (lf 3260709) (lf 107763280150566) (lf 3260709) (lf 3260709)))) (node (node (node (lf 598033) (lf 3391845) (lf 13959413840) (lf 598033)) (node (lf 15906349233) (lf 1080989262411497477) (lf 15906349233) (lf 15906349233)) (node (lf 8707854109071898083468) (lf 9371873843126332932172) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 1941733) (lf 6051198666989325418510) (lf 1941733) (lf 1941733))) (node (node (lf 3288473613) (lf 112155286536197) (lf 3288473613) (lf 3288473613)) (node (lf 12550824099) (lf 1026932871938015260) (lf 12550824099) (lf 12550824099)) (node (lf 696403) (lf 1144039658134208596) (lf 696403) (lf 696403)) (node (lf 1859763) (lf 891816090245054484) (lf 1859763) (lf 1859763))) (node (node (lf 12416393365) (lf 1035926877187244037) (lf 12416393365) (lf 12416393365)) (node (lf 138551150198964) (lf 927837186387722286) (lf 138551150198964) (lf 138551150198964)) (node (lf 6376087631) (lf 124804636852246) (lf 6376087631) (lf 6376087631)) (node (lf 3252619) (lf 7231862355198526914592) (lf 3252619) (lf 3252619))) (node (node (lf 15369281699) (lf 1026933973798649934) (lf 15369281699) (lf 15369281699)) (node (lf 5436416071) (lf 8486511179185817124916) (lf 5436416071) (lf 5436416071)) (node (lf 62129454243941) (lf 7231763265011608305676) (lf 62129454243941) (lf 62129454243941)) (node (lf 3178809) (lf 118759067680816) (lf 3178809) (lf 3178809)))) (node (node (node (lf 1646761) (lf 3539307) (lf 1646761) (lf 1646761)) (node (lf 25841409253391) (lf 1144040758250029158) (lf 25841409253391) (lf 25841409253391)) (node (lf 114912858267791) (lf 8486529206778466173004) (lf 114912858267791) (lf 114912858267791)) (node (lf 17114734831) (lf 7674701296663068655630) (lf 17114734831) (lf 17114734831))) (node (node (lf 1204243) (lf 125353386082332) (lf 1204243) (lf 1204243)) (node (lf 103915996881045) (lf 126450682986524) (lf 103915996881045) (lf 103915996881045)) (node (lf 6376071239) (lf 9298194960918998990938) (lf 6376071239) (lf 6376071239)) (node (lf 8523800679) (lf 108861583835156) (lf 8523800679) (lf 8523800679))) (node (node (lf 14698373275) (lf 102263641767994) (lf 14698373275) (lf 14698373275)) (node (lf 4228325409) (lf 9371927869829187059758) (lf 4228325409) (lf 4228325409)) (node (lf 123709890896033) (lf 1022424878559035428) (lf 123709890896033) (lf 123709890896033)) (node (lf 3244301) (lf 104464342564896) (lf 3244301) (lf 3244301))) (node (node (lf 11745419427) (lf 119852807913479) (lf 11745419427) (lf 11745419427)) (node (lf 14564335817) (lf 8412634134196832010298) (lf 14564335817) (lf 14564335817)) (node (lf 16175145189) (lf 675616916227932172) (lf 16175145189) (lf 16175145189)) (node (lf 3195205) (lf 120959433932868) (lf 3195205) (lf 3195205))))) (node (node (node (node (lf 1138823) (lf 3391829) (lf 114361960628286) (lf 1138823)) (node (lf 12416524453) (lf 1035947767908483077) (lf 12416524453) (lf 12416524453)) (node (lf 14698504387) (lf 8265123232001670463546) (lf 14698504387) (lf 14698504387)) (node (lf 1958125) (lf 7674584201973245181964) (lf 1958125) (lf 1958125))) (node (node (lf 1155085) (lf 3416479) (lf 1155085) (lf 1155085)) (node (lf 8781505959233624260750) (lf 1080959575597105180) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 62128917192721) (lf 9371927887421373104206) (lf 62128917192721) (lf 62128917192721)) (node (lf 132507191877809) (lf 7674539170375017906196) (lf 132507191877809) (lf 132507191877809))) (node (node (lf 83417800140907063963435012) (lf 981880385204600878) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 3825639465) (lf 1135033558256893980) (lf 3825639465) (lf 3825639465)) (node (lf 12765696389844703002650) (lf 9372026979807314968678) (lf 12765696389844703002650) (lf 12765696389844703002650)) (node (lf 2056379) (lf 891795195900248086) (lf 2056379) (lf 2056379))) (node (node (lf 12819030159) (lf 1144016568994218042) (lf 12819030159) (lf 12819030159)) (node (lf 55531042021443) (lf 9371783757939645825076) (lf 55531042021443) (lf 55531042021443)) (node (lf 64328208785445) (lf 1044959920871243838) (lf 64328208785445) (lf 64328208785445)) (node (lf 3391773) (lf 104464611000356) (lf 3391773) (lf 3391773)))) (node (node (node (lf 1155205) (lf 3473755) (lf 13154107460) (lf 1155205)) (node (lf 12550758563) (lf 1035951068658057312) (lf 12550758563) (lf 12550758563)) (node (lf 112713566560397) (lf 9298194943326812946490) (lf 112713566560397) (lf 112713566560397)) (node (lf 7584194661) (lf 104463000387596) (lf 7584194661) (lf 7584194661))) (node (node (lf 11745239183) (lf 138547525812229) (lf 11745239183) (lf 11745239183)) (node (lf 3959857203) (lf 102260219002908) (lf 3959857203) (lf 3959857203)) (node (lf 132506252353741) (lf 1026940568519524436) (lf 132506252353741) (lf 132506252353741)) (node (lf 811091) (lf 7305649324896429572116) (lf 811091) (lf 811091))) (node (node (lf 5972893719) (lf 927840488210939956) (lf 5972893719) (lf 5972893719)) (node (lf 105016045559963) (lf 8264979110216524578862) (lf 105016045559963) (lf 105016045559963)) (node (lf 1135030266232520908) (lf 124807187431444) (lf 1135030266232520908) (lf 1135030266232520908)) (node (lf 14093884496544902529086) (lf 846777895350632474) (lf 14093884496544902529086) (lf 14093884496544902529086))) (node (node (lf 1335331) (lf 1144026464464650316) (lf 1335331) (lf 1335331)) (node (lf 5302181955) (lf 1008905279020630068) (lf 5302181955) (lf 5302181955)) (node (lf 57731273252903) (lf 124809335472216) (lf 57731273252903) (lf 57731273252903)) (node (lf 3309863) (lf 11140841510) (lf 3309863) (lf 3309863)))) (node (node (node (lf 1253511) (lf 3359079) (lf 15570108510) (lf 1253511)) (node (lf 15906152589) (lf 1135032459483644004) (lf 15906152589) (lf 15906152589)) (node (lf 44535523106831) (lf 1035940071327039564) (lf 44535523106831) (lf 44535523106831)) (node (lf 1957999) (lf 675618015739559950) (lf 1957999) (lf 1957999))) (node (node (lf 5436219409) (lf 113254932381701) (lf 5436219409) (lf 5436219409)) (node (lf 31339638579221) (lf 1144026463994478620) (lf 31339638579221) (lf 31339638579221)) (node (lf 745555) (lf 1135039055815114836) (lf 745555) (lf 745555)) (node (lf 8389566565) (lf 1044938477575929876) (lf 8389566565) (lf 8389566565))) (node (node (lf 14564139161) (lf 1135006071070359604) (lf 14564139161) (lf 14564139161)) (node (lf 8523341871) (lf 8855364992568851546158) (lf 8523341871) (lf 8523341871)) (node (lf 1843297) (lf 124807187480602) (lf 1843297) (lf 1843297)) (node (lf 3482023) (lf 846773497706709024) (lf 3482023) (lf 3482023))) (node (node (lf 15369412773) (lf 1080977169192976462) (lf 15369412773) (lf 15369412773)) (node (lf 5973286981) (lf 9298185932829023305780) (lf 5973286981) (lf 5973286981)) (node (lf 62129454243881) (lf 6051198665889813790732) (lf 62129454243881) (lf 62129454243881)) (node (lf 3391803) (lf 127555160834096) (lf 3391803) (lf 3391803)))) (node (node (node (lf 1812045835) (lf 3441009) (lf 1812045835) (lf 1812045835)) (node (lf 91277957943850287122169870) (lf 1144046255204073477) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 936862535504150670) (lf 9371981929517390020684) (lf 936862535504150670) (lf 936862535504150670)) (node (lf 16040911055) (lf 882783598598979598) (lf 16040911055) (lf 16040911055))) (node (node (lf 1812127763) (lf 131948911755269) (lf 1812127763) (lf 1812127763)) (node (lf 9002857884217955877012) (lf 1008926169741606940) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 6376022087) (lf 9372081016405773746266) (lf 6376022087) (lf 6376022087)) (node (lf 16443580601) (lf 120956211937300) (lf 16443580601) (lf 16443580601))) (node (node (lf 18143888236557) (lf 1008908577555300357) (lf 18143888236557) (lf 18143888236557)) (node (lf 175926021652528) (lf 9298167915131978907694) (lf 175926021652528) (lf 175926021652528)) (node (lf 123709823844512) (lf 15235072038) (lf 123709823844512) (lf 123709823844512)) (node (lf 3244303) (lf 14765260832) (lf 3244303) (lf 3244303))) (node (node (lf 8486285992611741450374) (lf 125351037140997) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 1663051) (lf 9371864826031473524794) (lf 1663051) (lf 1663051)) (node (lf 15638241449) (lf 7305604284502109274124) (lf 15638241449) (lf 15638241449)) (node (lf 3391821) (lf 120959568150598) (lf 3391821) (lf 3391821))))) (node (node (node (node (lf 1204363) (lf 3539285) (lf 12751454270) (lf 1204363)) (node (lf 15637881001) (lf 1080983764853276679) (lf 15637881001) (lf 15637881001)) (node (lf 44535388921925) (lf 9298140900131284402234) (lf 44535388921925) (lf 44535388921925)) (node (lf 1941675) (lf 846773496364531724) (lf 1941675) (lf 1941675))) (node (node (lf 81000833945388945089052676) (lf 3539325) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 7583703081) (lf 918833285130780700) (lf 7583703081) (lf 7583703081)) (node (lf 101553901350691461298454544) (lf 9298167932724164952142) (lf 101553901350691461298454544) (lf 101553901350691461298454544)) (node (lf 1085498367919587504) (lf 6493974571253223391252) (lf 1085498367919587504) (lf 1085498367919587504))) (node (node (lf 83572884127876) (lf 1035923578652311557) (lf 83572884127876) (lf 83572884127876)) (node (lf 1515689) (lf 1144052852273938460) (lf 1515689) (lf 1515689)) (node (lf 121510733439179) (lf 124807187365900) (lf 121510733439179) (lf 121510733439179)) (node (lf 208915598884980) (lf 10067099670) (lf 208915598884980) (lf 208915598884980))) (node (node (lf 104464343285902) (lf 981896874993221637) (lf 104464343285902) (lf 104464343285902)) (node (lf 97926090784102505085681668) (lf 8265060178308352278580) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 107598678058756990325784612) (lf 124807723860036) (lf 107598678058756990325784612) (lf 107598678058756990325784612)) (node (lf 3522845) (lf 107763145932836) (lf 3522845) (lf 3522845)))) (node (node (node (lf 122887) (lf 3375457) (lf 972886377472131142) (lf 122887)) (node (lf 11879669901) (lf 1135030260460388448) (lf 11879669901) (lf 11879669901)) (node (lf 130306155323533) (lf 9372080998813587701818) (lf 130306155323533) (lf 130306155323533)) (node (lf 7315693645) (lf 891789698342109196) (lf 7315693645) (lf 7315693645))) (node (node (lf 13892968591) (lf 95660598853639) (lf 13892968591) (lf 13892968591)) (node (lf 3959840787) (lf 1035930175722176540) (lf 3959840787) (lf 3959840787)) (node (lf 132506252353681) (lf 1144034160575987796) (lf 132506252353681) (lf 132506252353681)) (node (lf 2056437) (lf 7305703368091958116372) (lf 2056437) (lf 2056437))) (node (node (lf 3825475609) (lf 981883680853491717) (lf 3825475609) (lf 3825475609)) (node (lf 9224227824150620029082) (lf 9297996778346138517550) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 138553297944780) (lf 124804502634516) (lf 138553297944780) (lf 138553297944780)) (node (lf 17114808558) (lf 120958896783386) (lf 17114808558) (lf 17114808558))) (node (node (lf 12013887651) (lf 113258623828046) (lf 12013887651) (lf 12013887651)) (node (lf 127007486173379) (lf 1144013269855010868) (lf 127007486173379) (lf 127007486173379)) (node (lf 131407277777063) (lf 15235514462) (lf 131407277777063) (lf 131407277777063)) (node (lf 3211569) (lf 104465416306736) (lf 3211569) (lf 3211569)))) (node (node (node (lf 1253509) (lf 3178857) (lf 1253509) (lf 1253509)) (node (lf 1062946280492531852) (lf 1080990361923141637) (lf 1062946280492531852) (lf 1062946280492531852)) (node (lf 100949364644900102929465414) (lf 8265123241897275113548) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (node (lf 7584210991) (lf 90169483231246) (lf 7584210991) (lf 7584210991))) (node (node (lf 14026940559) (lf 5637373959) (lf 14026940559) (lf 14026940559)) (node (lf 11363716797751741530148) (lf 1026933971449659420) (lf 11363716797751741530148) (lf 11363716797751741530148)) (node (lf 48933972254741) (lf 8486511200076538052698) (lf 48933972254741) (lf 48933972254741)) (node (lf 7852564533) (lf 855765299369590804) (lf 7852564533) (lf 7852564533))) (node (node (lf 32437539397643) (lf 1144013269854748679) (lf 32437539397643) (lf 32437539397643)) (node (lf 17114325179) (lf 1008901980485746734) (lf 17114325179) (lf 17114325179)) (node (lf 53332287299617) (lf 1022421579755667488) (lf 53332287299617) (lf 53332287299617)) (node (lf 3178761) (lf 7231952427191074488352) (lf 3178761) (lf 3178761))) (node (node (lf 56628003266595) (lf 1135020364117164039) (lf 56628003266595) (lf 56628003266595)) (node (lf 7047159881) (lf 9371981916323250487348) (lf 7047159881) (lf 7047159881)) (node (lf 13282160193960214593576) (lf 7231790286609372577804) (lf 13282160193960214593576) (lf 13282160193960214593576)) (node (lf 3522875) (lf 104465953177656) (lf 3522875) (lf 3522875)))) (node (node (node (lf 2885804043) (lf 3359091) (lf 2885804043) (lf 2885804043)) (node (lf 97318524510351) (lf 1144052852273938437) (lf 97318524510351) (lf 97318524510351)) (node (lf 1071970524325265550) (lf 981897974504915022) (lf 1071970524325265550) (lf 1071970524325265550)) (node (lf 16040714415) (lf 114358739402766) (lf 16040714415) (lf 16040714415))) (node (node (lf 14161191059) (lf 138547525812252) (lf 14161191059) (lf 14161191059)) (node (lf 12819308695) (lf 1135026961187029020) (lf 12819308695) (lf 12819308695)) (node (lf 12618104422855913029654) (lf 8855473106447699329120) (lf 12618104422855913029654) (lf 12618104422855913029654)) (node (lf 16376463544) (lf 5903651740395191353366) (lf 16376463544) (lf 16376463544))) (node (node (lf 1279039888305635340) (lf 1026922976333217797) (lf 1279039888305635340) (lf 1279039888305635340)) (node (lf 1597507) (lf 9298194936729743179822) (lf 1597507) (lf 1597507)) (node (lf 1859683) (lf 15235153968) (lf 1859683) (lf 1859683)) (node (lf 3178773) (lf 7231871364596804927524) (lf 3178773) (lf 3178773))) (node (node (lf 7046766631) (lf 126452763508820) (lf 7046766631) (lf 7046766631)) (node (lf 5167996939) (lf 8412643141396086767674) (lf 5167996939) (lf 5167996939)) (node (lf 909421) (lf 84671790792716) (lf 909421) (lf 909421)) (node (lf 3539277) (lf 118759873036376) (lf 3539277) (lf 3539277)))))))
set_option maxRecDepth 524288 in
private def p37389 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x14528c5c83f0ac9462644b88409003228c40051018b0644028c3c6ef0cc21cd28c2c6290d9a14aa8c1c3b90b7133b64238ceca303173c346517f894a11e28bec409088945ee1f680708f1f223c3c747658eca01428bcc4d709f945de0958070a2eb191c34e51738eba1cd28b8c65b0e6945be4358614a2db19bc39f516b8c92104c8a851698a621cb43618524a2cf1c243788738a26b1c5c36882cf05a244d4296516589b200aa87ac7170a4e1b441a247538ea62252419c4850d211d7638688a1114a1d743a98893106643d43018720a25708cc89551138e1a0ff43209112a2c302fc23d514fa29e2092892c8a3106133b638685190a2e182c89241718e2e05c420c8ced22c1458e385873aa2c31c5c11c81710685457e333873aa2bb0dec8adc895112e1f92859c6712199211e38488a1114a1d743a98893106642ca3acc759108d41d638b9074a2b308e40b5912186ba44828abc50309f9451638b9144a2ab43ac3dc51538c821c6a8a8c6710c65453e44688a6a29b1054208802a8e371c2c38d910722971c2c37786610e6d16f62c185bca293102488a51478c821c9636c8724a28b05bc531436386c61d028a1c5870b1607da434c75d10d218528a0c7230c2a224c4518868a27f1d6441c512b8592056c38b912aa27b154c385913b0e36224c3ae88311142425289dc5530802199c38586a90d5a1cd42638514a273225c4195137883244d620b802aa26708b487cc717059243e2898c40f081600aa897c735098f131c419438f81260e3c084802aa25b0d2c329825ca2570d841a251298b9e16ea893d105114d44963598734a24716242c5802aa2431c5c1648344a23f1bc42aa8734a23b226c3fdc87b0ff5446e3469119912a225c43a47498e921dcc0595117a0ce21ca88ac6552199444e4528753106622843ae88930e361ab428a51118cb6443e3858736a21b1614374864b0b5138de7b78ee302f638da885c0bf04660d8414951098b0a193c8665107a1d62282882c88d10b5440e1118274a2030ee42de475790ba21ec41347558b06195c31287371142229c454875d0eaa1d5c439885b0f7a16f413a827907661814056847721ff120434850fd81c60aca87dc615106e21ec43550f986ba0cf287bc70d04460d640b09061a0c21cf287ac70d0a2a1ab438f50f3899e13ea39ac70b0e6943c6215883111461fd2877c223053a09d2876c83121d7228c44950e990f61ef2873c7bd10f622a23b2c8710ec9439616686d3020a0c32871c3850785438601d820d0376076286fc0e7036903fe44887a281fb03fc07e86d2a1bb0b0c19e50db85820c3286cc0390dce049286bc5870b8618ca86ac6e705e5434e026838b08120f02868c04b045208ac0fb50cf87c20f8c22250cd8e2e08b431950cb8cee43262048632a18f012c1088070823b03ec0a7811ca18b1c5405590c384521954860c40d0c6542fe02683e700e13dee7bd86891ee542f6055865504b942ee44887aca17312cc03850b78eba224c39150b58e121f543ee875d0eb2224c41c90b38a2e146435690b18c061c8a857c3310d76146a856c7110c961ba439550ab87e201c2300c6010e46224c3ae87d510fe0cac30886bc8c03180430290a98d7a0cac853c883111a1f62852c0f90245422638a9088a1470194287486d8ffa18543ac886c99a3133c28184fa8e9f2c5468b8cd10e9d427e33f847e99a30d441b38cd116f9421e0b4816d0055334633481a90e161bc42a5873719a22282841c8a30fa941e60c88312a0cb41cc2b0505d914620fa263c753114913062608069098d33b6368852c94c74174296474f8e9e33b43e08c351a2e0d545314cd18eba20fc668506389061592668c5630a0633425edc8a1114a1d743a988930fae1c7c357908c94c7152c80f47c182de298a3a7cb151a2e427c3ae88930e9e056c0b087c11869298e38b82c9045a0d123e0c7170e160b2411683430696420c68a474f9a2e2c5484f875d107e1f8c3ca8bdb186a151c3858a5f14c606a41aa85650ac605f40bf837b06f20f6c09e80d1040e01443b1874f0f820a8c33482230e76418683f832e97b7345c84f875d11262f6c8438d1497b7345c58a909f0eba1e540d482c920c20d240be907917b541862a3870b20c64184452875310664192850c11509c9427e2a388a110621c2c66884d10a2a182c3788734a13b066c1428198a137140c2b050998b0a169a84bc715081a14aa84ac70b0cce100439a86b30a29424e456837b0eb71d6c3f5509187d61bf2847c2c90da541ce833883ea0c31c2c8309072a11b1c84302832aa1170e94015508988261492843c70b0e3e1b6466850858e2e0b2419e50838e3e1b6c1a38bdaa1031c2c840507b8e1641ec3ae889320e21f5c3a988a521031ce439d86a90bfe1c72838c32d0d5e41c283fc8a520fb225c3eb507b8e161f54450832d0d6a1ce283cc11519a141de15b832aa0eb0b24119833ca0e70d6c5be4fef873a3fba838c32f0c0a1c72837c70b106220cc3ae87531126229438d85ff0e69418e38b9063067941b638684d10a2941ae1c283e10dca0eb2834c7e320cf228c45050638e2e0cfc0ad870d20c6419628b84d119a1418e1198b7d0c4e1c5c4198753114a41843a28d16a0c319a41ab873aa0bf1d64455505d89b2136c015505b8b0e19e40fa85caa0b315241fc83b908bd) (ReplayFast.packedGroup 6 0x218463791b90bca47aa8f6c14900e147ae6da8451078e36b422a8dc685030a040fb51e99b9635e43804787911e1e1a8f2c50d00e147768cc88369af3054c6bc51b9a3721bec8f24881912e220435e4c6f90c228c463786bf23ba1c042fd91e523cf0c8403851bd835e46f43c551e59b7a01240268d5509ea36b28f1d1e1023220ac3c0c8910f0131be25f8c6ea3c30f5c28451dfa37e1d828eec69b0df6477407491db9b0e476c6c051dd8df61a6c2fd8d871b0246e4038815523b70dcc6b651b980960124365830e9997150c2a8854f194132362aa8c8c947f152464b495990c217ec51886cb0c4628fc3518959130a332c6e34c6f89761c546374ccb8d7e1c048eb8715199646e23b6cd090aa2338a07fc0ff0ed947661e2847ea3af14348e7c4bf00e125663118a3f0d4621842fd8a310c5e25641a891cf064201c406f82930e261c5c8ea8c3f06ae2cfa8eac35506a62e1a8e7c3510d962896024804b062525664308623147e1a8c2f285fb04021634518862f064225640728261239e097a4acc5810e2a1c4c383871700e22894541899314d21984377855109ae0c7439e8959114e0adc8e9c6df23a32234441c8830d79473e17481d9003601c425891b91b8d47263d091c3911e1dca8dec88b0f4946e638a871317b6470c67b4bdb8aa2155464a4a3f90c2080451886bf147e1c041908bdaa2b7152c2aa857b193d2f6e2fd85e50d7e1c045ed869b0b9a160438a87070c5a188c8ad82ad239201c485f8351050a29a423c86610dde46e48de515b8bf6179435f870117b60c7434d85cd0b021c1c31686230e2e0ac403890bf008e264c534892912b211e433086ef06ae088c15b89e10656460c8cc87da97b71c4c541832122b528fe51f8bda8eaf1bcc27d87570b7128fe51888610bf61c4c51f8a830e2a33dc34d862d0c46143403880dd08f6371c8e1c54f196528fe430869b0bf628c438a862d0c4628fc28691b91b8d46f639e91bd13c1202e40591bf91221db28dcc551144a01c42aa80dd08f6325251fc715147e338c2a58dc6947f218437d85e50bf61734100858114621c1c365871723a230a468086610dde28fc0a5855106aa1cf4454887b10ba46fc2dd4a3f947e456e15880709b9705546bcc0e700e129360a5830e930b0124025830e90c3080451886c70c461afc34f869d0dfe218410d80eb130a35e403890c7009a171c5268a68930b26146bcc03b007a372c6ba85931b45261607586bf0dfe086c14c886100e2431c31186c70b8e013436b863d0d7e1bfc18a87130e0e1c5c526898514de0d541bb915b0e3929366e58d790b6e36b2518c6230d7e17e434e89fb87de1bf24e7c8ef00e108061008d9290c31afc37e81570dfd080635f82010e0227ec43081551ad921864fd86bf04021bfc2fc85fb0e02470c38a8d6d10c215c451848618c5a188c3518db510c2039c03890bf008e36b423c8d3508ae273a4fdc6bf04021bfc2f285f90bf61c048e1862313f646e48e786a310c218b431191d300e242fc0238a4d1b5a11e41dc89cea3a736d438a862d0c46037469a8dc708f611642a88c8ea3a3155c5ed51cf8e2a370c2b5853aa3731afc10087010a1a2f6a665c4a518df14dc6e14bdb9b861c5429d49fb8d7e0804380871513f61434518c53b1b8527ee35f82010dfe470c3898d870bf217ec8e28373056236023d6ca2f146201c21bec05103960bae85d876084031eb42fc91c305d608046c0869b10c20ac41238d7503f635e419090c6840307f41008d791aea0ba487042eb8f5a1bec2f285f9238646e4311837d0d460bac6b6815301d2370c2b781b485d7188c3518dbd13f6370c38b82eb1a8e137c6d1803d08760ec24fdcd810e261c1c38b8c0d199e332c1b88bdb22950bae175834e86fb09348e187ad0d36218437d8dbd1b6a0f6c14c85e50bf2087c18a91b90e0e1a0c696802f01a231bc1d8841d13f61b641d6871f070a22546d68897008a1f941be81410abe014425091cba3961d8a4fdc41d239a35b4073815313f601c28e6c3db0282157c28484a1105a472e445880c98df34b46da87130c5a1c5c2248da3084631bc5f78c7306aa41a48a548619b6a18b401e80370892368c6968423134d1eb68e187130c461afc341869f0d3a1bf410d80eb07de055c8e28dcb055209341238d2d1aea00bc10291cb0bbe218444887ad039606e46bc82fd218e366c1ab891ca3970f4c1ec8dad1b46013401e8070a39318bc31190c700e2471e0238296a38b296c52e8070a3871b1c31186bf0bde1a7c12385a8a383037c03851bf83b60c3a834d06906ed46f64549199230546ee0ab8070a3731c54674871718622c440b087131a261c1c8dc88398de2154426b8517107221243ee88ab065e183439e50f78cd21bc487b51b98e2e30c438983551a2546de15486730525050e09a814309f942c683686d9216146d619791a90a3946ce1c683c0a36308040e451af8e2a14a43128744a35b08bc115802aa35706a47b343638e2619f41b151a98fbe1fb441d51a78e2619d43a0505d8aca417441851978e1a151c8cb51a5911a20928d1c849100d46861f7919f82ae086c8cec0eb00e142be3878161215d466e3f687dea33321ec42e519786aa1cea8cac8a10faa1cde38587370d6a0caa8c9d083112546463468299051d463e30d861706d61d128c6c4d70a86)) (q (ReplayFast.packedGroup 6 0x1cec52a87b912ae1b7c01e892700c2014c1cd85e5002607dc1008da30d3620b47de826b1f59373e056806100a60e6c2f2801303ee249c36286d50dce1bdc4ab830b105a36d43388d2c9b6b299c0298015007a018c4ee83c306d62a042aa83b9204d34b6029801500c60f1423e482d8402368c1cd85cd007a1cec52a8581006e00ec34d825f044208b44c8870f056e0cac3ea88a3109a166431f89b304f712dc13d836b15010ed61da8a0a8f7300e401d87b8876b08044938da300c2014c1cd85e5002607dc53385cd007a1cec52a86dd105a34b41da8037007635b66a386a2876b00e401d83b512ae1ee61608d6c876b017414c8a67124e19940298037001e00f40e387b913660ed42248e5b081203021daca671172017401c8037005a003c0298015007a018c4d98449081227741e180c11ce639446e783b5027205ec06680a28f731b742c0863f0b32213442988a310f61ee440d82770446264447e82c9022a1b4c26684e89a5b173401e86c50dce1bdc4ab8d2d104a0dcc7f04d2d807200f475282db1ebd2096493858100ba00dc0078053007a34b43dc88a3109a166431f89b3089210244124d2d8cca09dc111899106ba0c2a416c201124e368c1cd85cd007a1cec52a869b1a5a20b46d6c039006e00ec12f8221045a2644387832b056a0adc4ab8d6d863a0bd2416c58100ba003c029803d105934b61cd869b124e173401e873b14aa160402e8037001e014c01d82010dce368c4ab825f044208b44c8870f056e0cac416c7d5114621342cc863f13661294412c0c11cf10e6e1cd803b1ae60e6c01e873b14aa36843b1c5931b9111ce8ef8050873736f4100803d0e76295441286e7141634b47578d6d12ae11cc493839b006e00ec01e80cb018a02bc70b8e1313ba0e74770439b80c2014c00981f714ce0054031839b073a26cc75d882d1b5a0f0a1cdc06100a6004c0fb8a67073622e401c8037002a00ec01e80631d6a384c6da811500ea0f0c3b18451016511ce6968a6700c2014c00981f7007a1cec52a8825141608043738d6d08e6255a051c05123be028a7c4c671095a1a727bfc2db06e911ce75d84729dc312944d94ed7807600f47cf4ebb822a23f2757cd2d14ce20943738957141600f439d8a55007200ec2e981c71d763e7426f8fa50df20c5c7c44e0184660d6c14b4773806e00ec3b94dbd8ce60aa434f447380ba00e400780530076393c41680c108e611bc34e4d6d92ae3554154892711fa04546b64db5807600f47bf8f9d0b6e3e626d6c671094a1a726b6cd6d1b470d441ab8a811b0f19bc3a04d6d807200f46c385931db635b47664d879dc23b5c6b6c35d069d355601b803b0d3e351e313825e8ee7031c0628e008ec700e401b802d007600f43bb87731116223c3b1876b00a2044c6eb8eb5073a027a1cdc03b007a17441cd8f9c9a5b282c01e873b14aa017c03182010cda1a7469684a5095a45b44d98a3d0a1e2a041ce854b0a0640ba696c66d0b8a014c00a8063078131be33685c6904b0804412916d15010da61a8831506be0da418e8991124e255c3878223056e0dd41958959a1061f8a42dc1a91ef1209601e873b14aa20944ee86710d3a12b4252885a90c320c4451883f0ac1216e42d89b314160e7401e903690b7152c51e48258aaa199c385885b0cda19cc53389270dde0d5c39e88a7111a209437e83b912b1216e42d8a3d0cce1a7424084b713660fe4430845f1006223441286fd12b3140450586f121e521861d985c50772299a42dc4510aae2184339885b0d392186493855708a21c2c37f831506ae457c45088a30fc6216c353829906ed216e02e806304f6130a416c03900763aec75b85b71d5d1cee2c2873a8e0f1c2c110822d13220d6439e82b7114a41f419542eb90b62234401427b947a12944ee854d0cce120401e827b07ee18c431286290e0e299c8c388a11152228c43d87e3100a118c05682eb14aa1cee37285ef0b4d0bae01b803b0e76249c1ab825f05320bac1bd473b86ce00ec01e82930d361cec81090150b263e5a39dc3570552249a383c6670e1617942e285c70766117c403884911561cec1ab81f5124d09ee2a686670e16080438391870e76299c1ab85870bca19b42e389270d3e09ec31947079142228c41f856505d706a447e42018c5e2184175803b006e08046378037007a18b4224882d136508061758037007a21842f285cd04021c4c383862d0e2e18f436b8d2d0892256441689ab12ca0d5438d49598dae18f42c089b712b2283a696c2eb006e00ec430862f18df1a6c12f4a3190f6214a4acc39d23e21662416cdb51b46108c6964749807e1d223d4c6610b711b2e445876300a11afe40981af0fc21ea2284c49f23960142175d1eb0d7e28c443085fb0c4631bc351820112b246e48f485e50b9a163438386cb0d0636d46b685090df60ac4038814b02a2351c6de8dad079e47cc0188d550082361c09f8db501aa188c35182a9105a06dc8fa8d7504060b6c02882eb039147d636590e1061d47ce36b863d0b020bd40e1859b23e31c748f7c851111a22626dec3c500520aa4416c6cb03ee0c3a284cdb50d7e47a46b680d50e0236f41ed81410abe127c40688091116223c41687730a1247bc1e28027070a368c26f8d47029e047a8f7cdad008a13d46aa814900e2038c06e8d2d1a6a01d405951eb9462) (q (ReplayFast.packedGroup 6 0x3486810859320291fae11682c9068a361c3f54a3d88d20f02402c87b1009220e6c3863d0db6220c45c8a238e3623f61ab8355121522e6495899506a61d02450c5931fcd220e31e82c9045a0d143f5885d8e121bbc330871b0e3a0d5c44988a302de228448b88318aa21cd23f5c15b0c7a1c240b78a2909ae1c8c44988a31062145c28d854f07ee42cc4f24595814618f436d870906a216542f2885d12420d743f5898290bb0d44051863d0db61c6c1ae882d86d61d02412c8251c0a05e4791482582ea05ec6f947418c7a1b6c38489950fd624aa2cac0a30e82164c6aa829906a218f401c86db0e12165477e47eb84460adc19587b9a16e1f523a0cd5505320d4431e8039007a1b6c3848ee90b2b1c7416d8473913e1d6c1bb4421932a29b44958223056e0cac33685c518de435c3ed869d08d2076c43d89e50f7a19ac13a439b89be478a051c36901460e6c2f28a67007a1cec52a805300260184100892703ee368c22d8957124e1994314862b0b9a00dc01d803d04be1a6c22489b304f62644210835d0d25108647e835d007200dc69c8d2102f6357a13dc63f0dbe16043878223056e0cac3ea87db114621ec426886b0b321854210841f1a45028e1b48927014600ec1008da308e63e5c01e873b14aa0e6c2e689270b0208046d1845b12ae1b7c01b803b06ba26443878223056e0cac3ea88a3109a1f142cf859b05be18fc18a89b30b2a00f439d8a550736116c4ab86df00be00dc34d844f04f61c042cbc56d21bd11ce1cd85e514ce08044938da308b6255c2cb806100a6004c0fb80a3006e00ec349899108e61c3c11182b704be0cac31387df0e821fb45408773915a452a349c2c9045a0c4c0c283448b2f00dc01d835d08e616561a7826488e708044938da313221c3c1118957056e0cac3ed887b10d61f5445187e3007a1cec52a86df0736179453386650146068c2e68581006e0a6434a869b1efe0dd418a84731db61654349447392ae00f439d8a550dbe00e413d834f1d990ed67598f4d02f63842051c0a306d300dc01d82a90452097a051c597007a1cec52a892706d21b7c1008da30076028c1da84731f0a0dcc7a84473806e00ec12f8dad045a1f544c888a3056e1f1416f43b5807a1cec52a86df05a60e6c36286f7141620b401d803d1e9e3e0c1b98f86814700f439d8a550dbe0b4c10089271b460da403080530736179400981f714ce160401b803b0d060a6434d83b501461dcc76b84730c7e26cc224863104c61ee471982c9069d1ee601c803b0df63abc7598f4d1f2a3e4c26f91cc81471b7c49386650b0222e401c8037005a00ec70b8e330df61ee47578f7d1d663d347088f951f26077409c817b019a0f5c21180a28f73249c01d803d1d5e3e421dac39b0d361a5401e873b14aa1b7c03080530bca004c0fb86c50dee0c2c1da80ad04f634b46da43b594160e6c37b86c500c21a6c14c803d0e76295436f82d30402249c6d180530bca004c0fb8a670b9a0ed44d9839d1049165e4ab845b8dce1ee21b4c883007a1cec52a83690b2e165401b803b04f6116c2398d6c8e0f189c351447384f6116c10089271b460e6c2f28a670cca0184029801303ee00f439d8a550b0200dc14c869508e638cc15a82c913221c3c111832b0fb621ec43586938c2a0fdc2248633136608f4210841f1c5111ce3dc895714ce160418a86fb08e61d045408a670dde1c2c05689270cca0184029801303ee005403183c50d2618cc51e83f71ea60dd413787eb0c2a1fb443746938c6211e48ad870688e71ee44ab89270b023aba22dc7b912ae02b410089271b460e6c2f28a670cca173401e873b14aa160401b803b0d261a6c6d6825f0fb60884318822d10f6264442e886b0e1e1854239874115021bbc38387a908b60ecc23f89dc88e73584493427b8402249c6d1806100a60e6c2f2801303ee299c01e873b14aa160401b86c50dce1bdc505895706160e744d9847304f61122441c0370076288c6b68a23007a1cec52a83691106165c10089271b460e6c2f28a670cca0184029801303ee160414c8e171c66373c7b789270f723abc4ab4e338f72255c719830a9c2f0ad416489910e1e088c195827721d21f6a6e7c6fb147b23f40d4857b1479288e1b48883073600dc01d869b04be09941168a229ac30884332836b1c2e2a04359870709ee1ea2511c7b9069d220e01e873b14aa165c1cd86c50dce1bdc505882d873a26cc1dac9570402249c6d1806100a60e6c2f2801303ee299c01e873b14aa160401b830b076a1124239c40d1446134472d43b5873600dc01d869b04be0994116834e86d308044938da300c2014c1cd85e5002607dc533803d0e76295400a8063076a373c41683690d463ebc338826b13ba0f0c7e184571f810da649382990f720da436f895686d317342c08039007a1ee44ab81c71db611cc7528d611eda0da47bf82d905f22a043f386d30dde223426688829db71ee44ab8039007a3b8476d82db1fb53b864ab8581006e00ec01e8e33056a0b244c8870f04460cac3ea88a3109a166431f89b3089218c475dc34f04c511ce3dc895711721bec2398eaf85f238ce36984cd1cb511ce0638039006e00b401e900f1db638cc808813902f601d404e83db08e5396e1ae8e170446264270bc35d06d62644540870f056e1bbc8544e13a14e1af2416cdcf007a) (ReplayFast.packedGroup 6 0xcae387832a86671c3c199432d8e1e0cb2198c70f06611c8638487208e7b1c2c39e45198e1a146228ec70d0a39145638685148a2f1c3428b451b8e1a146a2cdc5810b35167e2c0859e8b3b16042ce45a18b021682691c6491a45383e2c48e0e9b0f1c4c6c34c6f8b0e31ba6e7c4a51b9d34b63238d2c84031c441004f91809a46ca7c3c229236d3e0e389916c9f0301348714f7f845a44b27bec67f22153db6333911e9ebf1c5c86e411d807204720fbc04b03ed0f1602683c4879301341e443c3809a0f0a1e0c04d07810f1e02683c68e871c4c3a1473f8e261cfa3a2c7130e8914a638a85288a4f1c5429343458e2e0d12296c7150a59149638a85248a571c54295472d8e221cb2055c037015507062c581c0872316241c841238072048a08fc039023d030602380c08b97161c2e54f5380724292090c0390241049601c81248b5316142d445ad8b0a16b22e4c5870b91171e2c385c68b8b161c2e241d9807607621d5c03d07550ea601e83a8875f00f41d743ad807a0eb21d8c03d07610cf638b833c867f1c5c19f43418e2e0d021a1c717068516ae2c285aa8b5f16142d747318e221cc2397c7110e5d1cae388872a8e531c443944edb8e123b6a39dc6430e750da632483689e9f1c548c24f4d8096450a77fc03d20d51d1e3a3800c9d1b0f142c4838d0da537b66f68e8d02f23bfa085c6d302163ce63158f38873704f401a839a9e7318a404a91229e5f3dac791cfd906e63eea790c6610b75201e385866708c61cf482f88069dc31b0437e4291808e012c14846938b0e07d43494edb8e1a1c3c60f4ed78dca17bc37e4ecd8b1618ac0ec825e9d670fe424184629a470ac46914eaf9fca0dcc7bc4db5864236d274fc54b0aaa327a526c321149a1c122d3c6e52122169a71bce3706e6396e79a81771c4138de76481751e7138ce36187009c5319a43308b7e9c2f008c20a91d89c2305540da4e0f87ca0fac1c84e058a1647926fdc17502f637ea701c14b02921c026f9c50d0af5373e338840908f536d618f80709b5b3bdc0bd8e469b4717ec18f86fe9adb3bc472984571dd934b633884a50d45348e33884b10d453486190812b0619288e33885f909561a723b9c7df0fda1dca3dcc7090f7122568c4889491731c2469047d78dae18f438ec7090e391d062c38692876b179437f405386d2014a051cf8f1db20b6c7ec4053814600f439d820100a60ed422d8d2311710ed605186db00a60ed42c3803d0e7608043a0891d124218f4511916d12551d060518053076a00f439d82010fae361c696899506a61d0452d4d2d86ae36623ebc3b50c5600ec01b80530146097c14c86db0e1200f439d803906a235146b982db06ee1f9444b88950fae1c743ea863d1301217601b803b04c51c8e200906c884309ec4d24053876a161c051820100a600f439d845b0842252c484895112ba18f436b872280a7028c36d83b50c561b3c2c3803d0e76080421080531a5a0d441ab8345123a248431e885c9a5b0d746cc405380a601848a186210c5218ac3678587002a018c536835d06260d140c8816f078a28a423f89e50a9e28f61dc8da8876b028c01e873b04020ed46968a3d08b6348e47e870912962424499863d0dae348a6b0c6710d3d28f6029801500c6116c6b089510bca19b42e2869d147a43326b0cd2d08b624241ab803d0e76252c6afc6d70c7a1c6a69ccf211d3e05e47014d2d88b622e68b6895c90c719c4256847c8e3f1c2438f47d5844641da3decead02f2383a349c5e518dd0ed60518709007a1cec1da88630d261f5448e898111fa1ef23eac1a3014618f436d8709006e00ec47e8a230e3a224c44a88a3112e1f543f2837b0532097c2ee822120ee260a349c3b504021a4a431c20122da00f439d8a5b040245b44314883847a18ca431c0a304020ed445c86938592017c02e800f00a6004c00a8061045a0d74349834503ee06d42f2866d02de1a7486684b7095a106a1dac0a30e1200f439d8201076a24748b68a5b06ae1ef443189808f7b19a401e873b04460adc19587db0fbe21ec3f687bd115a452c52585e518de21ae2ee81db053209d2431c039006e23ac1ae8e3690a73ab470781791e5d20b633884ad0d451c8e1ab871a8bbb17942cac66d0d3d10861af8d86876b028c1008421076a165447e863d0b021b6c3848039006e00b401d803d0d06288c7a88f9f1d7a387438e8139019a05ec44d889510f6225c42987e50b3617341ec8d5505320ddc18b85dd10c62194445883d0ede1d9c04e800100a1165610080a308420ed42ca8d87117116561a882010146108441683b58db608b41ae83b5007200dc01d8f511f2e3af470e835702f622f21dac2c9068a361c31e85810e1201740078053002600ec030892b12060ed4391889b10f6214c435859b0b9a16540fb866d0b8a435c34e846907ee03044f28e5f0cd609c430a45958626064472f82731f010ed601c803700760ed2210c0a30402165421047eb89ae154428b44219b0e18f436d870911061fac21085e514da24844c183571a4719a41118d218e3a2286875919488431c2401e842111fa3482210cd550532361c01e892b132a0d4c210823d11423faa3f5cd87007200dc3f585e514da248447983571c6d1fae11682c9068a18f401e87eb1a420d5c490866d0b8a31bc86b816f0d3a11a448b913d1221)))) (q (q (ReplayFast.packedGroup 6 0x211a8bdc03d22f54b062a88f94a57f135c2678cbca57b152c2a88cdc9c27384c3ea52bb8d6a0caa95cc0f702514ade03e80b2907b1e2c094449d806200d40198eb489331264027849c902320f440852b58ec220f42ef52b389ae133c65f51df8db6477a958c6ef2296449c3d452af844609da7cec3e11f394ab61158632a55742641d38f9ca55300f401b8448a54f458c952d0730ac94a8611692a124e9423e38b908ea547054409252a18d8a0d0a94fd1070e414a761649280a537441c38f52998a06045494bc4cf09c94a5633b81f30b954a4e3c08788a52319dc319528f8cd21cf2946c7c705c14a2e375834905861cac30f8342a5130454170528785920c32942c31506f1491e31f9246a5070194159528186b608cc1a2527f87fa10b293ec11509d149ee3348b74a4f344943ca52779086158a93ac65306961caa939c6f10e7149c60fa8312a4df0344250880b014149b63208720a4d70c7492d5269812e1122840c8ab113a4202933cc0309062fca932c1c305c9498e329872aa3e714048f952558dce4952930c1151639497e35a873ca4bb19a48b1525b8582435292cc6d90e3d495e375872aa4ab0c74380525385820c74178525184520982927c2290525493637686d2a49708a4319524989a2145a923c39d0b4149160eb82f6a48710043358466a483453c8bc523fa29a18ca885c6ed221548f638e91070e71205e40b88a496fb19a45be483982c220e2837c6db0e3933b636d906f19d948ee0eb85a8a4730b0c19f4847908e1ce291bc5cd0b8d48d636d871ea4671d9c44952318d961dda8abc4cf22ad48be0708448a45b0efc015522b80ca132a914c2550c65489e3c0875ea44b075c911c64f0b5d4886301871ca43f0adc198521d8cfe18ca90dc4cf09c1486637885030e7241cc2b1433d845a0cf290bc6d90a061c7c44a8562a42b1b5c38e5213845a3d7a8fac4d123e93fae2068feaa423128c907c52f0af1483636c86f10a0647ec2b1520b87120ea2904c6750e7d481e83785150c06182c902c71d2407441c39a52018dc247428fac6d9111e41bc28a88a523e947fe44c83b31f3d47f68a784fca3f7210441f875320ce47e638e85ff0e6947de833851523eb182c39a51f38b9a1bf28f8c5cd076617128f5d13f0a2d4796883871ca3c719e42e251df822a13a48ecc71d23af207444e51cd870a0f028e5c71d23260cb28dcc63f0a061b7426791b7873a138421291b58ff6206a8d9c535216d46c628585eb0df9465608a8ed4a31b44e428a5189873e1f8402851858c961ba4394518387ca45be1f386fc8b4f17d42d343a78c9a0e9c84c516d9102229285ec64b217945a61ce8fc0a2bf1b8c7f083f30e013f9e1fc8fe6a2b712bc2bd51438902117a8a0c21f0bf944f627d91a5106944b60ff86caa25308cc19e511f856e0cb27d6c63f1f593f067e08f20a217075c17850eb914a44e479050e3873a40d2447d1390ea6223a86ec39d0a06133c36e84e0a18b1d2c3ba50bd8dd2426285bc6510e5142c630e8728a15f128c2048474a1531bcc45488a7233246943d484fb0b9a140438250a787fa215a852c67d0e7d42562cc908d89c241de40e8854a0e3190438e506b8ca214cc3945061a1da1c7a43cc48310f14046320901120bf43b438e5059882614c4292502fa3260cba810c805106d4056328872aa023135c807c3fd0a293fae29785249fcf1c2411191409fc31b8c37f4fdb843a17f27e1c4010a293f062708fbd903220d27d7c5cd0b313eb61ce85989f4b088c199467b8cf61cfa7cfd1a509f511de31284769f3b0e141e24f998e8e1d42790c3fd20d91d5638587549d9b1c248f94e178e1e46d2300c7090c0135e6384908c94c7161476648a3802e385a3abc5830ead225e25e91d691230ff485748398e1e20e2447c7092161223638a8a62911700dc8624889806e42f2443c70920e1169e2c285a6910b1bcc8c1487f8e2a45a243dc553212921e6331905890e3160c79047d58e1e1f523d4c5830f510a06025828090df086c6bc47eb8e161faa42bc70d2319213e01991b0865f1c3c19745998b02166208bc031022d16e62c185b8839700cc0e541c9806607221d0c03507410e7e01a839e814300bc050409d805e027204fc02f013d04a60208128823700c408d40b1807e02c2059c03f016502d601f80b483c7010c0f141e1808607820f2c04303c9046601881188e731c2c39c45bb8b0616ea3cbc8970f2d1fde44b87f6902f225c40b4849912e213a3b3c8a30ecd20864518856901f228c41047b590e21ed23d7c8710f5d1dc643887708ef321c43bc47ed90e2203a3a6c88b0e991ece44587b28f17222c3c5478391161e0a3e6c7ed0f991e7e3f6879e90532124414481d909220723fec8490ff91e76424879c90cf21ec8b7485190f621e23e3c88d0f8d206644688188fe3223442847e18fc21fc2432c7e110cd204e3f08812907b20f443247c3907a1f0a3dbc83d0f6d1d2e448874a8fdf22443f74747911e1d1a3d8c88f0f611af644486bc8fe7221c35e4769910a1af23b3c87f0d7918564378614880f1fcc20340518ed201423b0c76700a11d7e3b080508ea31d7c028400d8ea200323a6c74d00191d2e3a5800c9f2f0e7431f86dd085a025c13181c30b413e561ac86690e16058411190608fbf1f7c3f688ad0e793e4e32c85832251) (ReplayFast.packedGroup 6 0x398c49e82db1cbe1b948705395860e011477f8e7c9a6b0e141d6494d9cbe0b6c2c9894c860f010c73180451cfa34d49ca83e500920c1c18086ff0b823a329cbc41308f54e560218e6306021c029c9c14d02414e3e07180eb089148be074922e8d331a6434b8632a26b012402381a085af05bc11c913482e305c454d82d7271d4e46206852f0a510b5e3938a990de222f446082c906ba44d4547855105ad4e3e0b88a9b267622f44608a910a960d741649135151e4dec9b68a98a26b05bc11b834484731b4489a42378c6208dc11c888ca71b039c708538b873a4d529c4c53f0af105c60b89381152d4e1e33685e50d391de63bc8792a70b19149c1c34924ad4e061b28d86a6ff19149bec6e30e554dee37884d7240d4de628e913f11563db2353d25915191a9635386170d494dde32384b70d3922162c18884a6eb43b428d5373a2723f0a9b8c71d21da3f0a430c8611f854dbe3a992f0a6db1b8c93a417182e22a6c9b5c35f0e854d9e371906aa63b0f8c1e351459136214434551358a5a106489a41718cb605c45488727153218e48a2931d151e104c378936b0da24d9a9b5c4130e4e2a6499d871d1126419c887835126ce22f4460936989b2136c0b78345046e08e401551e5a3ca443a9b3c16f0a594c760b88a910e4e2a6499d86390e3a196c449906710631bc4418514582e22a443938a990c722a2c3938a992676183e8f28f6c867f0fe422f42d7a3ea2a320b8c6f10cb6152c39a88a50ea64cc454c88a910a21fec45e88c106960b5c54484910c761a4414c8653045a098404b842b07ee0ff4547816f02e24c748a242d78cb6152c39a88a522721d4c9988a990dc60d2c453870b267619443988a8d0a662a3c26885150a2e183c0ad91d1056a0cfc1a8850305ad4d96371908ea197161c8655363a33622b488753618e6e224c38f535f82de4b129a8d19926a14d7633884ad26b7104c23a535191361f5a45fc72715310b5e4558759114a41f489c88a710321c9c548933b117e22ec9af85630ac24d740d581ad092a4d6c9a88a8f062e13443b2851509ca145c3c98613080a043c16b832b02c54d7e393854b15214d7654288ab0eb2229c40c872715224cec2b08491151214cc54784d109ca0434935535191561d644529139114e206445488510cb61c2c3938a91267622fc45d935b151e151c26893510ac6158428a84e5035606b424a86030c1e1014201810f0d1a474414f82b91f314d6e45587590e4e2a442998a890922152c2b05351915a1d6c45587590a8e158434483768e4f1b8c393534fa21e18341954fc1821213727d7c8670ed11c9e99d91b315122a349a68531151e1c3426883fd0e4e1cac7d78393073a2a4c9ad90990a2a178c89f8a950b0649d4543834d150a0adc37987f29f5f46cc544934d0a622a3c54684d126763ebc31d863f152e2a4c9ad8fc10a023b5a7d7d34d0a622a3c54691b315124d3c54b935b07fa134499d85151f8220dc2808a3126763b5c37e8faf15254d3e8d98a89269a14c454783fd151a134499d934f26a22a4c9ad85151f8220dc89f85010ff622ac212848515161bf42f18a95230e19ec54d515b8366456a9adc5510a9e2a6c33d8a8aa6a3134499d85990b9a173c54a86fd0a024d447e0534f87fa13444268855224a1ff428a8425090a2a2c33d934ea6b346fc04e5357946220da393ca8d23662a243258a93073a4d3439390911fe54d562cc842526a71ff442a5351a4124d3e2a88a9aa1230ec41f69090a69b194c394534b87da0ec29a4c5e30e054d1e1dc8f6d0aaa22a49a2c80508bd4d0e89f889d0e414d0618a85010e014cf64ac8376a6774cec54986dd15194cee99e933b15094cf699e8a99267f0d34856533d8db22a3299dc6e115194ce6251917ca66f075c327825c9093212443a533584ca09840e6822f00554cce2e78598a66318e439050db863a436a997c1510a1d48ee327923a99ff1d3c67f532d8bf6014c038532b899217941e353298dea1b4a993c0fd26354c96204867f25fd4c8e33c828ea6434c5c3a8444f8c2e18942244447889e1874223531f888610e431946bf81aa1afc24d531d859e08dc1a1531b829a047a0f1c5b703c54c6632785a8a1930eb41d4864d21914c5e3c38128a62b00bc0688750a62705ec08c531181e605d408c530f8ad61a8a3e1c6ed0b5d11f626f8381073d11de23b847c8ec31d843e182a2a61b03ac265530b887a132a984c06f00d6143a941c06b25050026094800903c14c1e159821b043a1c12982c15303694c0e03481b4a603185c312844aa5ff195492552fd8d12415a1bec0330baa173c1be474980fa1d2297dc0f9023d4be61b58742a5ef038470852f5a546047c37380fca23718e488d52f387a61b2a978c63920dd4bbe160830aa5db19e40fa85c6a5d7194c3758730a5d310d421f8632a5cf46643b44107820e1b4a972c2c10da506f60de81d8a5c71d343b780a0a5c3001404e52df81f6047a17dc2fb0da54b762d283aca5b710ec1d452d9810a02aa96bc7b10f554b561c28f9d0bc60eb2969c0750166027c968d1bf0ee90b36166802a907b20f43bb4737a0ce420c39b47e58fca1f8c83e90670e6d4b3e367830ea59b1c3c96588670fb622a439b52cb8d621ae4964d10f258f41fc19552c5882614b210ac21503b1446e88d871ca523453494852c38a8e)) (q (ReplayFast.packedGroup 6 0x15fc2e9849d1ad606ac6b98dc91b4216142c383d90b2608145878b0d11da01441be87e11b66002c2da45d38b0a16241d6457f80ba039c2bf442180ba019c07280eb14c509ee329834d069602ec9ce808104f610842e889fb07e64e822e8c5850b0e45047ed923a884309ec2c2858b0d821bf4951857f1ad606b40d5842100de0f2c51789fb07d6076424e85851b9236ac6d08db31ae601141c082050b261d7c58787ef0b6b12441d0442184f635ac0d685870b1210846d583c308a237142ae8db309964c2c237841d1a564b4c69944218d821bfc37e81570b0e10842da86211b9216dc6bb82fd218e1d146cc88cb06aa240a210c62b0b0e01640308211043628f49858dc91aee36cc6bf85b70d122c52040c6c1010206a42e886ff084235aa2e8c6210bf6174402e82b114c6039435145d184f615fe0d48d6a84f74e645264081810217e42fd85d10ba60a6412682b105521a6c2bf858b0b0e07dc36089cb139e09ec47988f50e9616d24e7c6c1118a231c3a5838293971b0445e88c103be1d2e6da8e0313961c0213dc2b70b9a088c1a98665065609ec84187e30e964b3c468c31506ed1d2e31486c10092380c8bd8071089223422bfc58b0b0e07dc36088cd119615fc03845d38b0a162c2fd81d90bf2188431586a304be00dc21e80e50156293400b85d28ba317ec2fc86210b0a23ac47785d10d46298c0728a4d0ba736d491d45d18b0a23bc2c388eb0b161b0415882a900e207dc2bfce0306424b3a040c6210c5615fc2c285870d821bfc37e869d0d3e0c54210939f02ae04941f78299049a0ac415481df070616d433285d106a61f543ed90e9255e174c04088eb139d174e6cb8d291ad2350417f81ad03563544078812900ea4d643c445d1919a232c51e408186a602022dac8f311ea01c21c1c8c5118e01c20efc8bd118201c2040c6df056e174c2e8870f044619943ea87db0fb2420c87487c70fc609d495782e105be0dd402181df0b6a00c409c8591035a4744433875f01ea0e0c040874aa74336ec6d9855f1ad54e7e157821f0d3d4e76360934c930b1b3c4c2539b8d9e161c2c5830d061e0d9c0fb539980ba017c0da5395829e0492954c2b7065546862c28587199e33642e78cd48ee7229483e832c823b0d643b987d4817702ec08e4d259a4a05ec69e4e8b8b0a1624646c3eb07591086745815300ba06d205dc0bb084232328c1c0e5261528f60ab8071043628f2646c3551b3129363608e8b1c221c0251ec21704bd28de07284c293971b3c2c3858b00d6055c0fb830e8843188431488a30842018c51789fb08ea272a51ac5f90d3927ee36083f113f528be36091829397371445186290d9a1eb4296891b82da05a489148a38c4218a42c38047009a28dc23f8a3d139510861a685850b16228c2108513842e0762210c42111460d443608653069a188431585850b0e097c48d86a322821bf40ab8513128f04946a245138ca60d34315825f006e3a2c6e285131ad5246e01b80e51b69144e01b80bb069a161c2898bcf154e05d48a58d5b114a021489c907d22460cb419781690d76184c28d8bc08a2702ec2c282b7128e144c58181751235144e28988a72295251e2c38b05022a330a289c6df056e1c2c2bf86ef23a2144c48dc7730659144e31486cd02b605d4289852d15ed108645180bb0d82194c1a686cf0b0e162c388824d04360a0421086fd149a143a3d6c73319963232210c21b06a2188431486cf0b0a161c36085cd22821a6c15482b11d1a11d41908db513921eb44a392a91236199c21048a386a202ec36086530e520d34314862b0b0a161c2c58fe10b9a46840ec85fd114600dc51a8a2f128e0da412f866112361a6c13d92a9134946863608701272a3f8205dc6c10ca61ca41a5834d0e2225e44be80bb23423f848af870111464e56033821d1c2248ee6b58d8506e635fa451c6210b0a161c2fe923b14c61a8c21e80e5098602ac05e88a2a477161c2c586c105020ac40388e03259d46861a8897d12f21884360923b272a1bf434e91a10d3d4e564be86cf0b0e1b042fc86fb05fe3a349ca8db99b5236e427a8d4ea72b188431486cd0aa2155460b8bfd0a5a065423f523b8b0a308c2c38c25184e173c6e48dc525621bec2778dba81770d2c329834d12fa161461189790b0e309431486cf1b320d5c59b8d2101763a2c91d8c270b9e35ac6e48371228235fc1f883ed049a36cc2248da11a56108c5f6523b8c4218ac7c382a9016e0a3c351869f07e2431a05dc6cf0b0a161c7f0915f061a0c2c0968213224617f405d8f869d17039c982411d8696188408e873f18550476310811d0e7e2c2a08ec11d02b6058431486cd1d1614b46724e8b8c421cfa08ec6210e7e0472741c5850b0e39e6036806b0bf9039e03380e701c2298a734c067036904766ad834d17aa0adc73c8e69223e0dc41b78d7f1b0a093408e8d2b02f63512734c58519fa2f5436f86c10fb21f1c73482e1062a1c049518d449cf335ac0c481871b321884367835316f2348486f924e9cd304546644e639076466c1964e5f82c2447a51ec55514793966376923a9cab152c60b430780820c1c72c494d8c9e4262183c3070dce010c73183011cd20c1c0228e7d1ea6395472f8e831dfe1b9437a8e7921c225347454e5f9ea639540218e63060239a41838e5f09be4e5473c4e5f8086) (q (ReplayFast.packedGroup 6 0x4cfca0d86b5056e4d8c5db8cb526c2331ca0ec53325254d861aa86050bfe506c3579360a8370d542ff86350c0a0caca0787db0dde43a466187410d26076c5af82750532177299fd41518160d54629863f19824cfc5db82b7281e1bbc66194198bde1cec3369417a76a171299fcc530c82331c31f933f19815056a0a8c530c824db46635415845a1c5c2ff936d198e18f4660858527d632042f78e59176e1b6ca0a8cb5081a4424339866d16be330c1ab86ef25374a6c88754158aa648d43ae8893224a21ea9b1c35502c24d8c1975413a3520cc2a08c4c70e79503e2ff860525915036334940b86ae088c39b889328121aa438f540986ae19a411187371126443c452907d06561abc38f51bb843646ea176c14f05d94f2e1d493cb07590bb61769358a80f01bc03482b2a80b010409b86ca839707fc2c981b90395500e37285a8a803187423d53ff8cfe11e29fec6490d414fee313863108fd4cae032932aa7f303a40da53f781ca10f496c53f5803a0eb29dcc1512772047a9f9c387075136160748e10812708746c240918126024431953f181d2132a9f7c2c5005535a61c28d68a7db037c26153eb8ce210243238632a7d30adc96d87e105c14f9e1fc8424a7cb446434853e3853a1a329f0c6e323654f7e1f183c2907b4adc07b883c852b470c3c380b3000a04a2146c2950c4e0a329eec65f04ed4f6e68c8b871a264f662f192eca7af22b48b153d58caa11129e9c1cf03814da644d8a310b414cce31b9332a0931b449b440a7814e025611780949d3f3a7c684503f9d02412422b903ea7a3419c7b64d3381e234ca98bc1890a51434e23b8f9d276a434c33b847aa19347341c290c88f9f0c6c98b87cea79f0f0497d83c4a79b01d49e64e6980d639a29e6c0c5013d4f2e32685a8a793090c31953c7837207829e2d2e901554f0e01a83d50ec94ee600c801102a20fbc038531387ca01c25d5c02f01aa04cc5d540ff81fe027a5d5c041264111c60728baa87334bcc3bb92b682134ee408b41078212041a132c3f308e1096e12d861f04c9013e03a817b009e46fc3c0809f07324c4a6d7c1751b5d11c60aa8470a7830fb41d653bf87ce0f129dec94d03b14eee22080aaa7734c5c3bf53b781c202aa926c2c124994ed61c283e107514ece1f5850ea7630344211809ea75f01dc04f4d97843e01c2699c1311b2e34ca9d6c0c50846116496953ab80ea031405953a98bde190c34f53a787ca0f02041c08301b202aa9d2c2f90da54e8e1b08420a73f0f5424d40fb81f6367a979c04525e54e76008801900e14e66007801700e1436686c811ea6b303f408f5311910221642de41218242436686c80fca61711041d45189808a0e048c45303895e381297dc6770b8d4bae09c9310810f021c0448632a5c3116405952dd87da4b72040c649010111c601b80e100e111ae23584710c654b6e1a987d4a5270d3497551bd87120eba878c6431f1109fe13f82890c6542ae07982db022d168e2d190e0a14700a401283ad00da048284ac06900ce0eb401481d89b5f04cc07b91bd025136a61e383c900d2369601180c09b3f054408f4d9d80d2428a6cbd29302313656323844c9b0b03ac8554d6f850607dc01080c09ad30fa496d4d5b80fa02c2176c2ed2729355e12e826301c602aa6a8c31d2729353e36692c490c313444304d41808e015414b82b28017194c360800b0e5534ee18e88ec9a6f04c4699c0f1025134c642888369a570334694c077013908562c2858b0429347e03693029a3b0bcc1868c83828a4bea5d5c43d01552e6601a80331add23ce69b81751aad237e0a792de850b037414282b28aff347c0bd8d368843020c060439b86ce0a5a07ac76501cf1e9c0d7400b8afe039c1a6800b0d82194c39491b30ad64a8c47685850b120ebc2c3850b0df60f146a286210c5211d42c28d731b4237246d58dc51b66164c22a8baa81cf2e641a6857f0016155c36086530e5246cc29893950dfa35ac6a28dbb027216142c483af11da03d40738d6f1a3a137c8f080cd105605ec8df92e10735039e07380f58b0a16241d7813908424b646d084df23c220ac3c093111ab5039e2c28589075e039c07a449d90ce1f6c19840f591da4e542c28589075e12744798aed11be2a8c5648ae9038e18fc6d083fd02720f5c8f0839b105e03cc07a87650a36033406a90f0884318840348421010217425ccc6530d82002c694834d0afe2e641a591b3272a36ec6958c831b5e13bc6d24d2b8b0e162451783c4990716142c483af0c421cfc3148475190634ac2778daa9a5736a427a8d4f031a062c6ca8d3108ae2fe41aa8c8a9907320c2778d9f09be34fa641cd3b09be36725d5cbab1906045456f4d298ada1ca25ccc56f0e5129360c481850619273e0a681248aff36142bf89cb8d821bfa479c17b1a55174e07d812281ff03fc0d7457fa2be0d3400586c10ca61ca48d985d30afe188431485850b0e162436087010ad64a8c1e284751b4235cc6d58db31a8a371416d845517322eac1ce8ba491db16142c585128fc3420c3e2474b817211ea2dac3310c26146a2bfc5850b1608640ec437d8432097a13dc63f073a4252073c4df1b41030e6d084df1b7502ee2a184d70a2d020615886a280174e7405d834b069a16142c586c10ca6020413d806900ce017406180e70ba2076437e92a30842) (ReplayFast.packedGroup 6 0x75c3e1949f248954ae3e6889eaa53073412f552785920d74890816b144a059c8915525901251baa36c34f0ba651b2a91d3d91a21548631486d2aa3f0d7416b551d82de4e42a8dc16f068554661b39190858f0b1416355178a025412a8ac4d102c2146aa89c6770b89544636c87092a1f133ca46550d8c221ae4195550b8b9a5412a84c12703b60c4aa83c4f123a15416373831d0e05540e2c983a0aa030f743654e0b82f2382aa7fc39d27cd53f608a895ca9f708cca30434182de0d02a30c16f224120260ad91208e93128ca30449b8196126c3a4880884f3010c01f8278a9f3153c39154f787f2219a7f3c6410cd63f9aa7ac66b10cd535e95b813f29ad53ce0b09488a9e3420c89284d102c252c2a77c5cd25d953b6025804d0b951ed6318825e8f1b07843da878ca9d701bc0fb54e991321c7aa73c3b30b7953961ce84e89017202c24d54e38c721c92a70c1bb061d537e0dd81f6a9bb2e2c72c8bfe8b57193c2d551c9a39206ba07fc077019a05dc07f54db81e6045aa6cc031006a13a2a6bc3dd246153560c082e30f8e1e62a69c65d0d1952362c1948ca9a30dbc0be54cf81fa048a006c7b7001950e61659438a99b104c29454cb903a1f2aa64c48527cd531e2098890a98b41dc2d054658dba18eca328faca4a71b9c92954c382c252fa938c36724e1530608684e4a97f0d4c111832ea97b466444254bb825a06628bbc19d033602dc8bb5353a6a649faa5ac353044652d2a5cc4e10fe720743f954b78b06198c43354b582c252748d4832ea967198c43454b18a3652be309832ea92b1974a4a54ad90a21f22a55c67f082618caa54c08502e5529e1d68446a94b420c40a54a383ea0c2aa50c367062116d689290830b69527e1c9810d09d152760b0946ea937041c0b95499a72250c484354978902111293cd46f24f20602a4ac4850d15524e424868aa88f0d9ca235413a82651baa48c1d72906008c6ab548f8ba6320c0cd548d8de6474291bd0e910a209d434681db246d45969c88feb02da05a48b2542f858a50baa45c3eb0751522626884010a3550be115942ea90f18743188262a8e71024a3944378452517432a82290b0a47340eb8436a8bb161432791cd28ba520aa40c03b006e096a2d4c7c3290216a2926d1cd1cb24934a42c3892901520e8e68e5929030fb41d4547f8c7618dc638547d8812112a922c6ed2489430632390c0a8f70d1c7ab547986ba484aa3bc3f9085938b67698e2d02f63d9a1c3c38708350d0e11682c3068e0d0a909c347242551d6200851c906719744195473894611ea11cc23704720d0aa38c5270a521b443188342a1171bb4845546f89a251a2a36c1151da551ae11691209f2f28c43fd8f96a8d30ff428d5467810e02aaa32c8490d19518e3b3884ca8c31024448545f8b9a0c54381545d870e18caa2dc6170c4a1112a2cc387075d4ce63289338a8af197c346543f8bc6171a845c64d2132422c2d441d183a200aa83ac3a509b93d5e1ad90749c3f387c7ab4f3186c250fa70fce1f02ee3cc27acc0511026126a799cf591d8605d47995455842207daa29c82110e54c8e0fa9322a8a3134428d544f8092011c0cf50f5a1ea18c42945261a4c22f8aa26c47707d6061c2ba544b83de0a32a24c70d09a22202a23c0bf0339422e0e8908aa88b46642de516185523df2448c67f22c118561fe861510ce466c41b8890a31b20c426b8551231a2292a21c6490d45510616081cd287150fe1198f5ea87b02e423b543b8b9a070ca1b5439846207bc0e051cb8fae224c84190670dae18f48e5832f0d6a183488754378c7a1b5c2cd5137881a14a2163c6d1058e44dc29653a38cbe4e8aa1ac5270a52136c20c802aa86707cc0e0543189b2105c292542f839a070285cc4b9217150b6338847a893b1c3c24e51918cf24bb40fa85cd232150ae33982290552192414790e104b9507e449860d283d4216116908490d721ac3a05429845219243195427a0b64bb4a12c3e70781460614e9180a84719942e793a2a167192420990b2a7df19a414e909322c54f8e31f863718b121fe397861d10fd4cb6010822b1aad473e25e91cea32741bc8c987d4a623160c988532b8bf24cb2948c587252146261f7932a809f04e402750c987c243223e7c3cd231104d609a87ce9a8301646a052198a964862746c04d1d19486e36c921aa74718e49f14bab81ee2eaa72ac5511ca94d1e3339346a557193495552cb8c0e4b2a8b4c6dd22d1298e30c8a62a15704ec85552e181964b82926c585249935be06e8d6ea5a70314969447d87a211f20f1c1ff03c54b561f692d4814f103c053530b81b24e8a977c3eb261534ae0bb8d2aa5430c7497748858cc62212912c34b254121c637788708f531bbc3d44281841e0a02543c171150d0c1e01f83069a6b0f8469a442181b210828e6c6ed2449186e1f091cc8403186c1004f8187c23e0299fc67f017e0a5a99ec29d26794bfe16393ee99834cfc6628639198e33049b68c0a99834cfc6628639198e18ec6298cc10a6632d457586030bfe18140b092f919920d549b1832f0d661f7489f851a99834cfc6628637198218e48c28cc6886f4bfc21b825ea67b0d4c99e92daa843466c44f871ea83f420c195541b82c2146299fd33f1f06332292bc34d24ad50562f78e58a6c3320c187533f95d617fc30294151816))))) (q (q (q (ReplayFast.packedGroup 6 0x20fc8338f6d18723e0c260904ea41b4834833962f186a5924b22564da0ce5924b25c67b187159262a596478de245c2b17d20d20ce449461b8bf10dc641ac60d88570c1620c47c18c38a41b48345f853ef86ae4fbab16c1a90ac5428637090a0a41b303c41f8503186e2afc0d485630a864d9c60d4c37986e58bc61292f91872152c607962d241958beb179645a5f230e2b17c6f1181e58bcab58c1aac5f58bc5f88c0f228e224c8338f6d1802104c44d88510c821bc4b228b3b0cfe02fc448942d090230d432d910f0d220d4414c924eac8b303c8a396439126419cb20c6f12af158fe05f8891213e12a41e2562f981e1b64378852f20aa155494d962eac7b154480847298c8a1ca2b1dc56506f6120414c86a2ac7308c4a5556378a8e47d2b1ac29d06f558ce2a39163111e2292b18c3ef08ed58be59d8749180158b60d48abeac5702fc23c40098f161ecc004562980ea02c2b13c6d3020e14840b956258dc61ca2b11cfcf1d8e137c7e34fdf86e23f7a913c13d01e6489ab10cfad073a4d4ab0fc39d19d5587620484a50889586e44d9070ac3312943389174a43b08cc90e561789ae153c7e1561590a21f6ab06c6472c191bae38886eaaa070f64a8150c38e2a430aa55c7152955430638a90c0a85b12b4a16537b8a8e4dea7aec6f11eb9491e36e92468b7b1bbc2de55478c8e551a925c7112495549e31595269f5b1b747d6547f8c7251faa19c2cb2865584e85f8071008e11da3aac6ef0ea958465bf83b916b15566aac80dd033d36b66d68f74a31f14c48c795c10c4a1cfab07c673055210da8d1d1a30fb94c061f784c2888f12dc22584472602102c9e09376ac1b12dc351560b894a11d2b04d13910ad581e32585a8ac0b02fc84f486d87f221b2b01c65d09161a2ab00c6590d1557fe1c985cd217957f6111832a906718ec41955fba4ae2f2aafcd257178d57de8f7871cabeb104cae343ab870a0eaaaf9c5cd1b7b19246de55f18a825332af7c48b0d2157b6248863b0d2157ae32d868aabd31c542c386792185418e2a690628bc332ac2f08cae867f120c19f55e78c8218f4567523f8ce248fa246c48d08bd53de32094f6abcb160431f95d18e1e19a4111886685bf0b7c3ec532d839a4cb2623c48b0922311aae3c7112b8d43ae875873ca6e757442a99372abc73c843349410a4af194c92b487f8a6221faaf0c67f249d577e114867305520a3aaeed19b115a1f7489f84d70aa21cf4305851ca44f489c08d55db8a8e403aaecc6451059575e0b094689117021c44555d58a9a122c2b055d38cce2ebaae8c6670aa61cf2858c5270a521b0c8584f5d8cce155439e4f378cd25742711ce231eba05dc79b55cb8a5e572a125c61d0c4a1a7a11dc23b049618caae8c66716b1573e25b86a4ab9b10f435255cb896e15e2a5cc581073a52e28a7c55515691bb68a7873883a31bb40e855c9a81e4792a31cfad099e518aae3c67f2495571684187d4ab870e4c9f355c1ab6a1ca2adfc7b906550b7e3e382deab77185cadd55bd8c721c72addd301089a0fa426455b9822a3b8aadbc65b0cce3272946d28d113156d6361852485c304543b382e0a3e30fe434591f108bd5116a228826ab6741c4ad8d1071ed90cce3ef8332ab5f0fc42615383844656527afc3491ebe187c9c142e18f8a0b82ad6c6692b571facad4c4c71061569e32d8830ab4b02440b955a3856e0b8aad0cd3508891cc632887308fc31f8417152c986b219a411192c8ab3f131c28b559da3a2566e41a85149f7b13947de8514ab3302fc33f88910c620a4aacbc4810d49565633583f910d153d620094f49f3f3e7c45355938c4e0982231c48108c55646324825eab1f1b4416684170a59563644c881909c90e961d28390a69f419c841934ea967160ca5945bd8cc216f2910d22128a1562e44e9234a05f40bc38f5589856e5442ac3c2b7246641ba6b7c20f1add5606ac08b9e859b0b2c166558586aa41eaac1c4ab08e956065e88485175155fe1ce8b0283a316a40e842e785ce1b4aabec3e908e955ee33383f925991bae37592e4aaf30d5cab454178cda505aabbc15b28dd44be8978f208f87193c3e1557586ce2dd2a0bc5e1282e42623d5c2bf057a1d1c3d581c8a8570d9ca1555738c82464aab8c0e1260955be0b79280aadb154c39147318a661cc2ab0c70b2ac12206387907d110155ae2a891f4aad319a488755578cd2555aab3c65b0c724792ab2c7150ce6430aab1c2b50655557e3ec955eaac34b2c35e91d12336557e453934ea5971844965555d822a3be2aadd55318560d5c59b5373a6e62292aacc19f0336022c06055578cce2d4aa10d4210fa94a6e3348357253555568008ff309be3b62050c075018a0282a14c6732851554e1aa835316f1554608a8ed8aa9f1c4c33e90c2aa9b3ddc77c817b1c91552e3ea8b76aa9308b41a24881aa1a2202a3ec647094a51f2aa3c4a52a8b1024224554387d20ec2aa0c39d18450bde1a59084821303c4098810885e30bc417682f6a9370244a4d553f824e13f2a9ec8430ad1492e329800b2495515e14e9456aa770fac1d8486d90da4f9aa9cc851108954de374864b0b5d54d614e865f0d2116a601e803b0b5d07460e885a8aa671514391516989a245a2a98c3532a1a3f9aa97c40d08950cd619a9460aa5b08b4a30549f8b06198c20088668f87) (ReplayFast.packedGroup 6 0x1b44501956f0db24a6c49141c586ba026a0dbc55513ad026e97c8c3d2d6e3b9c61d81b718221b642978bf30c82026c0e28c2f073a0a8c5188fad0b9a1c7444c88192a2e486a151c6d92c3507167738c3b036e14bc5f98c110db2586c97c8c3d1dce30ec0db852f17e6304404d9199228e226415184ef038a3962151c81924360e4c8e6409b81363b9c61d81b70a5e2fcc5608b93248a22643e388191136466460881150db2190497c8c3d0aaa133c60191df09ca4b141c9839d0a0213bc3618c2f038a16b438181c3062a0b9204dcee7187606dc2978bf315822e4c92288991032226c8cc8c11022a1b64320898b130e4be461e815b013630bc32784cf23be13941c984ef0dca42640e2c5cd0bc61ea4325409b822a491444e879d0302026404d817d1132206444d8a310db219041ce9655248e477c275820507be071426984d502823e620dbd2f9187a06dc2aa8c02836f3b9c97c8c3d299a304456081b728da2e4a0dbcc3b299a26344c49431210e06dc32786f121121b3415141b7987653344c689892862421c37890890d9a104c38a81b70547304436c822b29564a6c59e41b7987630bc31e82d318222b040db86f10db21b3436890c917e646f41ce81cd1f360bc412782592caa3f1471c8209109e026c85d929b0f7e0a8a864c61f0c2e128c23a90c927a93b9e97c8c3d2d7214c4a188555180653349498ac118222e4c2e98115230a30446178ee7075e34d41d684a328993b9e99c8bf3073a3b9ab53c39d2d4d5ae697c8c3d2d6f152c61356b5987a29f453c82d6ad6702ac3248086ad63116496956af86e23fb2989c04d26255ab633488b8abbb1bc4aee56ab89ae1bc49b942e18e1a134437082e0ad531b8494456a7822a3b9ab52c30b03260c3a810c4012c2e40842334e2782f6389aa3ac4d728e954f640c953cad47452c8938870ad430f8c1e255bf856e1b6cadf569f8b9a2212880c6f322015a760568466aa431c54a90852ca95f133c3789560a43f1bbc39e41d189b2136c30e81d0a403134490047b9882a02f423f46b986aa154437884d702c21474aee94ae8d6f058490f46b18f720cc2217c6b70d561ac435c8600884f10bc3018426a58f4b6cb0a945691171c5444548b991725a7435792c6ad3b443c35488b8a8235814a08933ea42b18fc90a569ba27e22ac41d919b2ccd5a662e585c70716509216fc2b70faa1b6c16f569783ea4cfa880c66322015a5620b8390a40f135c2a886f1240d5a4e370811505c54916320906e91bf0d1c1a182c3248a237c8855691810a00aa7d2c66906ae1cf23efc6bb0d660d643ef8fa4ad1f1aec35986ad2b930d54a0fd40f2b92507c38e568d881a14cc98b408b8336022c0cf568b8dce00ec01c82f4894f129c3a54a3f999628fa178c6e705e1074620c840d03a15a260ad832ea35b46b486056878812582a8bac66f22e90cee19d8236ad0b19942dc53838e1e4e0ab41c61708e95a0632384b72cff10342978444acdf59bc7d6515590a2515a2ecc65f0bb200fc8aa567d8d3a1a7c07584c2acf712042b456799f8e164c7c25677a5da2d92b3acd0303522c62b39c1f3285d59c61aa91e4a3af0e748a391d7243559be8f79146ab43191c20480bf094a56849ff51f7a24a47dab36c6670cd22cc2a16c413285959ae1fc95e4acd3196c3348b60a4bb0d5c92e566786aa4aeab32d10722c51c9631e8724a52f140c94b566386b2458a840c0e325b141b6836913f21014aee8b187390c1a4aeaa84d50909fd53d611194f4acc3133cb3054e589a25392b30c50309c14d4e25694c6a4bf1c2c33383f910ce1f6c454925f06551f4e1ce9353248d1ebe3d787d2a88b049c0ed944509fd472e1aa91caacbf150484456578c6e0e74b2b9146aad71bc4ab5565d8cb6458ab2dc4d126e14556111829d0fae455413b56598b9e221255fcabf20e1595e88e94c8acab57dc7d654efa9de3eb2b00c5cf2c01594e2818fce8bb30a7432f87090c6e16041a982230fae226c449889f21d2214443390830eb6440c957953528ae52fc1bb837b03fe032c22985d9256e04fc918565189a218f49b8522d8cee07cc23d8475017a48b2b27c40d0a5959362248540a9471b14a51564b8cd2088c1ac88a191424962b17c031006a13aaac1d10f28b3441c92c54118766076c2de520daaf241fca5f51b98aa250443f5519f880234c26cbc65d0cbe2d6a61cc89b10a24e8a616c6e5185930de2f786a4986b120c1fc91b8985b19bc59d4c259e424d5c9234c1b88ea303e1f283c498030a744194bf18c821acc354905f201d2cee32185ef27523b5c2d3869d233e1bfa55fd1192a69216e1f88d968c97303c42d8c25186e192c9f08bf08c97107455f8c1b07fa192c616839d167630e42a8918d206e195c333865b1f3a0ec4a2c8c012b0630d259dcc370dc619ec8488c010a9e40da325cc370c960ff442d8c25167630d42f78f831f1230e46008d318cce463259dc3fd167630e432d918c9677429433d8b3b18020a74b0b8d311065414e2099604957f216c6128c370a6250c420e9185185a0ebc871485b986e58bc600867b1872152c90686451446155c6078abf0a06414c287815510b54836b178c01186a4834b26883ea41b483461a84912c5e300460785030ac2152cb2556458906152484d562fa41a120c2a48451083a155c60785030ac2)) (q (ReplayFast.packedGroup 6 0x2b1433d9209156a59643254effa1be2b043738a9d0dc62b0c978889320ce1b9455e8ab70d8655ac7b686f115722ad4abc8feb21124b142918a87156602fc84f839d1dfe3fca86fd0df156a12b43728abd0dc62b0c7c18ac50fae224c83390090aa21bc455c9579298e2a1a86fc6e5157a1b8c5618f83158a56c43eb50bb8c7e4e2a815c5412c9e14ea813d0bb2056115c81350bb88ba116481150938ade4c12699c4df1a653f6e2c3858927bd37261f88dc88f1b1e340944f4d8ebe46fc770c177275d356657783b915b134f66ac81751a793a2e36087029b430d5432547b79b423a2c6d096c51dc11dee3db877a9b9316142c3869b1fb536e626784e89aff37246bf8db29b4f015c0da4d4b8ae236123d6c54b0f59166636b863d0b3135266dc8d4b09de13cc6a44d4b9b4e13e46a54dbb809204046dd4f39a5a202723bcc77902c93aee21e8540829b05349fc4e038b0e1624b504dbb8b16162401b96908f5f083c1418f4c85e718fc9aa41c986361ebc0e442158d9e1b0412382f3042936ae849914a9b1b011c02582969aef16142c386c12caa1bfa476c8ed009618843158361238e23b636788ec9a8b18e431e8d108b2f05542cb4d3b99fa173c6834b9982a6437a4c2c9851b91272e31e86d726d21f5a4c2cd770b6e36aa476c47d250120be6e48da10b2635ca23ec16702d6448a23cc21f0b0a161c360914123d211e2239c00b08e511e631086190d4511ce4c2847d0c42186423c8473049a1a7a239c4731b1911e64c280372a4e11e4417831d069d11e64c2847d11da038c154847891db23b441740c38186351223cc82f063a11cc23e86210c5218642c389cb0d36011c026896114de24bc4cb847925b627a4a5e87da930b2614417831d0c3218ac69d8eba94bb0d4c111863d2b7d272e190932a930b11f430c80532a4d20be4e5882f2475251e10981f6905f36444c2847d0d9e0934417830b06ba1b3c23e8985128e5a2c1a749cb88fa161c2c58a5d1396083c15481f6939729744e586cf2d85297623e85870b1642ec5cc821314b92e6631086190d3d2976b0d81f6930b297423e86c10dfe00ec4c286210c321b042fc85fb01021a8c0388e03139529766a98a5d1731354e3608700973311f436086ff0d3648ea239c6c10b9a11cc37f4a5d80760fbc4c286cf01d20554038820d2d71251e4c286cf05520abc1268f4d128e0c2a239c5cd0c3211f4310869f05320c545cc847d0c3211cc0298d5288e71b3c2c28a5d144a0d4423987d69aa711f42e686210c321a744fd80eb1b692e662e6847d0c4218643608a8315021a7434f8da30dfe27ec07591e693971b3c2c3858b061a0a0496749478c561b3c30c825f105e0aa4157830f2d7a04b479c482f8c56186412f82a9055e3d32415c6f30b751666afb85988ba3196432e8cac88fb272c2c285870ba2354c2ab91a11d06450437d831d1a760f2c1f883e707da2e644a38d731b7636cc6d58da1008a04946a2813d09be47845df882b105e071c3f78765092611f24a3d1a10ba216142c3914107da0c7437d8e830b0a333c6dd8da109be251a6b5c2b70ecd354e2e885850b0e46848a086fb2d8e0fc4b6485d10b0e16148d0914107ce0c74b6386fb0b9a272c67e8d0317aa18dc32c8dbb1b56002c68492f1113621443468d53260a35aa6a9c3711b3213d417f8d52a34317446e48ee11396161c2c296cb1a1a0c745ec8d3b1ae614040058d1325e21b6c44c88192342133ca8882d909c95b2e69d8d730b263a2c6d056c9a60a4e822e8c6cf0d821742085c6cd0d9e1b1c360818d0312042ab63c5850b0e01a403385fcad8b16142c493c0ad87063418556c18a8633aa6bfc6891afd51962e79464ad7f322c2a78cbe9e73065c79c56bd8d9e161c2c581f72d49586e310862b06ce4e6c0c58292a1771b3cb5c49cb94f2272ca938c3c93971b3c36090bb0ba3272cb0d870106160c3c1f9818d0ba15aeea4687d8ad730c2c0c6830ead6f080c09a50bba1760c745f150bb8b0a34440058d1b0c7a0b4c15b86df062a498485d56b580160d3a476c31d0c561864476825cacab1c041f98fdaac3716142c386c104261c04a95c3f30bf953f61f784c888c719cc2315471a9fa240a930d26119b151b65f28b1f022a336aa26c61f0c4e1a7a8e0c3ef238150d68c391270b7950063779372a6b70d5c14e8fbea6733f4c99c901c866b0cd47e9933986e23dda946c5371fa5486e30b94009ea300e401b803b1d7a38740bd8f50a37b1b747d6871d136545fe32785e3280543d636186fca193466443850bba51a1c72825c5f90bf601c2820d04b1d0a115c820503d894611da73fce7f08ba40f285bd04f208e115c7444fc580b6015c2874f9b8ce20134023840922fd3b9e2f1864a9c730fe49a34c2f8dc642da53ac401231928ee44896a12c092766338935a931719e40fa96992495213ea18908728691efe2f285c48b5b429c60e96491841134e91a952b05c5118e32482a91f0e1a8c0568462866b14f480e41b78a961544670409ba5f2026c0db84d3066a29cc53a951e866b0cd40b794710a62152c51c8a3b04710cd619a854b147228eca8f43358a6205bc19a90f489ab05bc85844d394fa29e4a8f42f193b2275c01542a38db24a6a0e2c5cd1f5a34420dbc09b25f206dc1ae96b4836f026c0e2816f226a0b5c37881b7258a) (q (ReplayFast.packedGroup 6 0x18402f805d00c60a4c530887320ce299e378873494c318dc4e48229134200dc01d91ff14ce478414c825f0caa26cc7d6884d20ce1bc453049cd8c6e08a44d089c9006e00ec53391e1139a46f28ffc229139200dc01d865304be3f8414c85cd23c127b653787d70c7a27b28f3c953022a23e28f0c65b0d19474e3299624a0871914b124a6f94de274c4a54a6f9342272402f805d007200dc01d806100c6274c53782290cb6410c52a839b0ca623ac4c0825f022a0d5414c829322c62294456907d0eb6447c1bd91c782ee3792821c9c90cb6017c02e806100c64bc431c889b112621448338293230e458c8218a4a9cc7151cb4d95da9c173f1c2118e2093a700ec01e89d294cf17342e78e0a94c3018402f805d00c60a4c4e491870e6a299c32d869314e527ce97681f50df60d9c18549ed80c2017c02e80630526272444d889310a2419c8c389ed13e6196cb2e8351141708a48c849f3802a509c349806100be0174031829313921bc439c835106aa398c4c449ed93920da4b238a6093432684505845b12761b6c030805f00ba018c14989c904520da4501865b0c721c74902889b11261bbc428906713fe410c8b149a180c2017c02e80630526272401b803b238e27b44ce863f04520da4329839b04be280c4b682990cb60d548b188a910a21a342e685cf134127b68e393e113e6408c4f6845b12761b7c2c086e30e2227243858011002a1bc426b84dd06d2280cb2488a723a20ad400586d2a38f21744fc50df85323df282ec5e50df9410e1a89190a047194401b803d081a14cc2264f2b87362622775c3fd2319398e11996969c174bb45334ddb8b02474a537c36914a129b60d4905d2c2d273614c89cc939342944e44a199cc6145a50ac6d90c72596a509cea91c163caa4cac995120600e4008800f0a2227760b081731d3927264e4890293a71b9491149cd8caa097a4e4c45b141e257408a805f00ba00e4030806305263bea4e1cddb1d4205dc74849a5877243ca4c8c98110ba26424d0d2ed13fd0e6e1a5839a93330fdcae3432980ea031479c96288527429419480710526283c4cc8293065201c44d0855113d926861b38015139926664cc8293065201c42aa89be93330a4c1948071214a283a2d4c5a9142615344e1427b8dba09ea2d4c5470aa62722149c32900e200dc01e90a5052616a44cc9547143226844f28a290a925a0452149a1806e00f4aa3854b0aaa270cb4089c8933326dc2a585510aaa26944d09353133116a6194807105260d9c00a90a50b5226dc2a88555134226644e6d05313ba0f122d4c32900e216a400a90a514de509c1e08a190bfa273450a8a6d0aaa274c2e789d694db29e42e78a6c942b28544f28a6d145215241dc8a430a5e410a50ac037007a152c2aa89c31392103450a49cda38a15544e64a6f86ce0ca40388015081229ba50ac52f0caa11322d4c32900e20a4c1b380150b5215548e38015007600f437285af0c3a193451d89988b5342944db82f18c9a16a2149c367065201c400a9399273a0a4c50a82f1082629be51d89dd83ea45ea178c0150782509c20e8039214a0bc44f28a6d077227742628a79090a3bac22d947093bb00f439d42f190ba004c00a803d0aaa274c4ee8a6f0e760bc2537c6d914de451c44c9511056a55bc1aa8966942b429450a8a19145215544e14a198aa2153c4f24a15a7b2005451d861d0b531b942d4429386ce0ca40388015214a47841e2902323ce437c33f80bf27f60a4c14c854b0aa2284c50a8a1910c61984a328a1ca3cf0ca403891e1002a0f1482990dfa14a0ca403891e1204600541e2803d0aaa133c4e989cd073a1b741b489d70bfa173c81484ef04f5408e00a83c514da296c1ce90df1452414c4f283b906d2279420e803d098a29e42429022a1bf1b7431f839d07fa153c2a189e5148602fc23b84ad0902437c53c51e186ce00548e3c1f5284e45ee114933e94df18e438d485d8dd2581a1cdc2290ca62172194d0a5008e01341cd832913d2427c1b389d48653013482d90a5073629bc2c1804b008e01243318367051a0c440cf913505320c540d185490a9e291c516816f132e1c3c4ea8a11099e448c7f58525137614c454186410db21c7444d8899113e53dca46875b06520dd2891c04b00921b4418949d58096011c3188625052d0e6e026905b0096011c024839b06ce0a340cf91350532068c2aa89d50aa2271c0b7896906aa36aa1cdc04d0096011c33f93fb07353bfe8bd91cc90174f3422b880a9b4b037c77f45c384260f9c2e085fc87570f841d5408d8182008c010808d011e435ca7583c285a3059c1689280881f11bc6d280c10b86103c04686329dff0f8c23784c49b4b037c1f1846f1b4a0f0a392ceff15761c942818ab68e4b448c5628eff1576471c5609649114a1d4c37186e515862adc3928abca38f448c56286f11dfe2aec2a591e1156a19c437186e5238e2b0c55b8abd0c96133c39291ff0f7d47868918ac50dc61b945618ab7157a56c439251c7a2462b1437186e515862adc55e91872343441c3925123a2463e0c56051239dfe2aec36086e30dca2b0c55b8abd0c721c9444d88510cf62ad424591232cae54d455c8ab32a9e2a1a891ceff1576151436a86e30dca2b0cb288abca1bf173c9aa4eff8dce2a7437186e5069e2b0c55e90df15824bc444d91991dfe) (ReplayFast.packedGroup 6 0x1852008c711005a0da4007801527c20b542c080110c8a5894298862f08e624ac4db81dd145218fc386840f1f12279420d866b115e120443682210d323552457d387115d103e16a93e1005a18bc4db80110c8a58942988a29081e1b742e68fad10aa207492b947129c922be016836900ba003c00a803d00c603044f283c30f57409c73a8e7708aa39ca317cf830021103e008802d1f06283a008c2d527c22174016805d002a01840318011141e2674501867b241226fc26289ff078617f424285cf077240ea008c02d0022474c2988a29081e18569b694711329004642e8011002a0184031918f241217f426e8fe10dc61c4439f87430c424e9216ac85d005a017c02e806100c64be48e241df8e1a18520eec02d136e0e74507402d86d20174030802d05661eac42e81df0cd20d5c317829d03ba088c20787e506f60ddc45782d5129522be0ef862f053a0da402e8061005a0acc01d803d03ba088c1ab86690e6e21cc31b967928ad0bc631b859328ad077622d81df0c5e0a741ab836900ba018401682b30f5619a417880370076194ca408f7f04be22bc4c882210c4e232c3df86370c9648dc3f4837b03ba0dda457c1df0c5e0a741b4805d00c200b41598039006e24cc4628ec71c424d6c0bc83371e6918be1b4805d00c200b415987ab007618bc7bf89888c5f1eac42e802d14a21b8c0ef866908b6254c36f92db056e1f6c3ec919b0b5228c440c87c7115a1acc47c8a0323ce4a2417183150c5e3eb44d7902327c228748cb8a388f7f18dc1ab86692302445c8a547ab8f5600b41b4805d007601843df82b31f091efe178802d14e60a740ef47ab85e200b453981df053a0bc40168a7303be0da402e8039007600f403082b306ae3b1c22d895705b60ddc4e987e914aa214431b967923c11d060bc8f348b530adc96442d583ba23aa016c02d26fe014a016c02d00a5077601c81a306e63d4416d8ec6805b0d2c22d86450e22077c01b803b00c61b8cb128469005a192c49988cb0dde0d5cabc88a5115622b489c87590eb6077414c825f0c4e0b541bc81a912f214c4aec896d12e655b44b342d585321a8c240831506e61c04280930f0ad225e20eec1df0dde55e4456875b114a0bc44c886df06ae160c6d58377034606a47a8897905aa14c44b6944912e500b603187110c8a1b8cb12846908b621740ee93e1005a17346aa82990f7d077603187110c8a1b8cb12846908b6217401b803b007a22f412f944d0b9a00b4aa385a8805b077c1ac866904461cdc426801300c20da40fb8741005a1bbc4e689ab1f5a27fa016c1df06b219a411192cd0e6e21340169569259222a435782b7233224d4457894b12a20ffc1fd859b0b7607743d548bd83be088c1ac80630e221914371962508d2002c42e8669006e00f411e88bd0ce2551c319874107ee4b3245ec29903be088c1ac864510ba1c4433485a90e824b341fb86330d2a1efe0ef83590cd2088c3f288d11fc11d06009806106d207dc0ef8741056e4b2437789cd0c7e26aa3a0c9350c7e252a2d4c1df06b219a481185a922c6229489c907d0faa24ec49b956d128111a633685e50bba1d043df9387047a1bf486b856b08d210ccb3e41df88b6077a207c36900ba01841a682b32901077e1b489090072077c48a840f1db1077e1b482f1124e0d2c48a836900ba018c030805f03be242c48482f1124e217448e80390022003c01e81151dd20e74487902313ba245a317c5cd0b261c0c28084e685e3298434189651e560bc2207c11511790bc647e896514c218e48de896d05e2103420489731d4a259a178ca6112ca260c32d95bd11362144178863911fa27e48de898112da19541b4805d006e00ec01e844909021a2c34885cd0b9e0a64325825f0b0e18bc31388cb0b8e171408a840f1c9e09b48f286b30d6a477c2c984d29c9f00e401d803d1c9e164c728425b8caa18e401b803b007a096ca438299089212049f295bc93f323f422d89332c9624ea178c2f112c923f61b488fc93071b5436c86d7130627e2795c36900ba00dc01d80610caa08b4159825e92cb25941ab8a6108b63cac49a9353114a4b3a9a9d36f14c13cae22d8f2b114a1d4c8a3924512753cae9678a6092cb0da448789652a5a3caa4b2c36912ca23f6485845b121223f415b8369122a1b64a57496594c218e48de896506ae4d4a9b4c4231bd14d4e530896d228e4b464499067259f1bc4888496594c218e44b291bd86b246f2795ca610cb60da4775891694df1bc47954a6194de29828ffc66d0f7d46f611196ac94c329845014f2b8a961cd2752c6d90aa6596a530ca6114df1c64029c64900a529861b489231497590c92c49ed86b21f524e6c03d0e761d0452549c9a20e56f24d0c8a910a257aa1b4c45b06d1260e01d803d0c9a16ba1cdc1a91d490da64f689a114de272401c83690736254c5398f2b11f20d5408a83671dc50e6e030805f00ba018c1498229139200dc01d865b14c20c544e686530736260c12f893305320d5483449cd9392196c030805f00ba018c1498a671152229451888510ea627324c1c6371392196c030805f00ba018c149822913421b7401c8037007600f4329839b04be0a6483483551306232c39a811511523af477488510b264782834d06922c5260e4e486ef0d6a196c4d0835106aa232c4c19289295a4642530c9c90cb6)))) (q (q (ReplayFast.packedGroup 6 0x297c31c802f006a1c4c4d48d9787fa1c8488e842c8e27297c01a87b7264a1c4c535865b0e9228cc1aa963313f935ee31c8d5b8cf646f45354d55a46202ca007c00f238123b600788ec88fb003c23e410b801e042a23cc00f08f1351e007904a9a83003c989484f801e213a697c00f23590cee007833a985b003c6164d1d801e48b259dc00f167530e60079612957f003c91f4239801e08e2166c00f05992a06007908694f3003cac74a73801e547a531c00f2a4d2986007908a94b7003c8b24a55801e526216bc00f05ad294600791769487003c85c42c7801e0b1a51fc00f239d28f600792fe9473003c8dd4a29801e4c0a50ec00f209108de00782368127003c049491b801e246a507c00f1479280e007933493ff003c94849f9801e298a1c7c00f071d27960078db493bb003c70249d7801e47a24e9c00f1b9521be007886e912f003c44b49cd801e45324dfc00f22612236007888c936f003c86349b3801e42fa015c00f005501c6007807092db19a44b649afa202449c7ae49ab836237ca4d3c4d907912676b3295bc932b199c37885490e6a41ccb2246758cfa19d40fb4991801e0fbc8ce45d986a617624c4c641157d24de373893693071c3490049818a9e40824bcc63f29fd25ce2ab8a3e92db1bc48dc49678e1a53d24b2c6d92cb524ae31b892a8d931b241cf4369890a0da24aec7172439255e31296988fbf19a43ef44a78812129a4a9c6dd29c9254631f96208fa718fc3e949218dc224820fdc1fb278d252e0638d5a9283196c6cb414f829e0544382493b8dba52e249bc2c11a39111e3238446926b1894add49338c9e5242495c6592301249e3738ecc891b197424649238e1253da490c2b72511247636d9420922f190ca0b49158a1a46223e7c0350f9d24460258d40921f18eca64490b801e0fcc10e8dca92134b842ae91c892070e249e045a38dce168a47ec423083523e67b5836f1fb123ae3a9907d056e41bc302832a91971bc4ae44827900a209a462d25525160d2407d926a917b0d247ab48af8ca2432a308c6130c221c3426892012b3521b6370929890bb3f247b883731fc5216e7f5840d1f221954867462f9e424d5c7d64615a9c6441cb2442f58dce0bd22f3c44d08960fa406f84c88b73135c9b945958bd216522d5c00f10b513ae0178f4c89c70f5401a80d5027e1d7a175c5b905d6117a25ac0bf0cfe380222dd3910105106e0668ee0881f0f541ee9028873f054497a439b8cba2144402848523e10da61fc865d08bd0d7e0fa933f13150b5676c817b1c610a06011802702e509c61388f6f06da3d82138c3731fbd09a61eb839e84b712442428bfc818313ac35684e280c71f748cd913f113e146c301872080c3003c03891bb043a1bfa02ec00f01d6024c8dd86fe80a7190c2f79402807b0c34140830e8077003c02491ec806f05e4855402d8db2417ca2840138c8e19b425a85e70d39004644d8720801f116c00885cd001e00ec01e802d002616ac4d34013801e00b402989af06d2243c14e801100ba0184159840e8023014c0078011005a26ba008c013001e0e6c0088015136600b61b4805d00c2014c15980111e560b5200acc3925e1004e1b48053001e106c1cd8011124e248c488890f0db61974795834f04b5003e029836900ba00dc01e80610026003c1598e0a801f106c007805313ae0da414e89108027106c007805313ae0da4488829d00ba014c1b480610566106c029805d00c610742628fcc801f00b4904836900a609a449184850cba0044493864107361b6c02e806308361074262800f0182004c00a803d00c207dc1e189210f5609c430a845d06be3eca30ac36900a609a449184850cba0044493864107361b6c02e806308361074262800f018239841afc71d0b6e4512138c01106d2249c32086db00763e8438e889b10a2274c3458593123909a6134827106a20d7c02e806300a6106c20e84c5005a003c1b480c1006e005401e91a707861eac2118dd308aa37421afc351005a106c1b48013002a0184031845908ae09cc8d381f707863ec2138c61500a609a40088a730c8200b41cd8037007a464c4c4827108b20d9471a8423202509c6007805d06d2106c060827106ca00b2138c037007a39b42118dcc84d3014c008861514e619041cd86db0e1219ac02e806308361074262802d001e0da4060806104e234bc838889b112653dc9c182b3131239941af82691cdd09c630a8053002229cc320839b0db61c2402e806308361074262862f04da09c442e959511261c7242ec05306d2017403082b31af518be029801114e6190402e806308361074262802d0736464c4c48365202d185602e806300a6106c20e84c5090a014c1b4805d00c20acc14e8fcc883719ec016c02d00a629e40088a8106d224ac1cd92f1113621449d185cd00ba0184159803b007a106c2d58a5a883700b41b4892b00222a04978889b10a24e8c14e840f807600f4b3c439b805a257433d8937001e01741b480c100a6254c484829d00c20acc016895d002a018c73392091faa11741e18fca85ab0d3ca4041dd89ae146a02fc3532325014e0088052807305ec0ba8df0802300441b4805d006e00ec030836b1f061d1415986171a8d00460168a0f005a217452d82d51452408c0ee845b0022290c02f805d007200f448181b528e20e6a16ac45b005a) (q (ReplayFast.packedGroup 6 0x4e444cd842d0e26109c1fb89bd090219ec4488a0d12261bccabc459da4b2226440c86d9006a00c46dc44e78c82004447840c189ce167432980c08b43169c90540c18dc61cacb12853127c200bc01980350062495c9b685a1133e24fc47189710dc20adc17187c90f961fec3ce881d084e060c060848103461696280857a8b4300cc01885a51192168446145a5805e00cc01a85a512c624c43e986e112fe20ac3f0863b1036261c3fd80530bde109c12395968b4b00bc01881610f2a1aac0c0459d805e00cc018865324ae4db4b12893912d614c415b88dd13d605843ca94d489cf16742738a71028a1bcc285850d116e19242cf89db078e0ee42d28dbd124a1d5c4ee82af0d3e1a94ae7866f090226c453f83f90aaa0d5c4038fc904d626ba3abc4bf05621a922d2c8b70a1a167c4ed8a09099e14042e685fb1a8e1d5c44b80810cde29fa2cfc6491a46351c7c444e79412133c2808145006a1edc01980310b3e22a44538a31103226742738a530dc225540eb8ebd1aea0e7a2cfca090a0205142cf87f90b4a263c4ed45a5828a1bcc504850b0a1a140445b803508a20ee421483c7136219542d288b5103620545189199101e267444290f314a617342a794031442073c52d45a5941200d43db80330daa1b743708a5312aa39640eb85a51ae24d622cfc4cf006a00c43f88819220a26742738a530dc2263c4aa89db2d3e39622cec1450b3a167c504482b805e00d493f91b50fc1167e33d8a7f0cc200d4018898f1152229c518919910321f1c2cf8a71133a294c4e885cd1056076c4fe89550dc236e24fec31d0582075c1878c8305e927463728033006254143818955062a27f24cec6dd2665167e0198035123e19c452986dd248e167c4d885cd26ed263e33d8a7f116e461c2a8914b14420d54539898e8b3b276c0a2859d133a285c4e849fd8dc20b924e8d50512aa294c2e78a710e0a0c544e88f831eda29fa4e8ca530dbe00cc01888a70f8e0b92214c02f006a0fe431d8485085116764ed8145006600d44e88a711466294c31b89fd0b3928ce4ce8a178dca1bf24e8c9d11dae294a4e8c9d113fb2134410888493a300cc01a859f0dba28224d4c1b1036601c24cec5cd13b6051497c8a7f129f22148938f6c8eaf19841dc85550ead1696019803500623adc2d28ee4923f17bc87848f1805e00d493f48b5806a00c428084cf09cd1e6e01980312b45168615b88b4828b051453285a1142e1e6c51987ff8a62474a3cdc9fd0f3627443ff8a6b006a00c428180c127a220523cdc5a1142e1e6c4d4840d0ffe29ac01a80310de2152c4fe850301822054833880f22e2334452f83b30ce2582a3cdc91f0f3623c248fc14514ca00bc019803514621fec21384810922120c52f89d10c8a19c434e89fd0bde491c52448f191e200bc018891e8fff23c42d08a17028a299401780350062463c5199367135219ec4e88483084e1ffc3cf891f8352060a2d0c5a111e122d626886e129b2532c171488b8d760cc2355c79909a22064a6c45a1805e00c42d089fd0f2a192c35586e10f32253c0c0815b06851aae2d0814514ca27f435786ab0d5200d401888190182260c4a7888b13524f842818a328f2b1abc356802f006205840c085b50f29222e4fe802f006249e40ad81610686192a2d0c02f006216840c08799103227f43f0c4d129b116860ad81610c9605149128a6489d30d5cb5544d38e4243b4b0b414591e20514519802f006206a40c1879f111505160a2864b1ab6292446f894f0db600cc01a8031246a134c44c86bb103213a44fe451b8c821c7444d87fb0e2505166ad8a49028a247c28d894f1cb217340eb864f06a6088c2d089d10cd600bc01988b52a1a1f8444d889310a2248c39b93a3135229ac52f84b70cde1a8c7c7824d1c3922d68cd888b913e1f8692c89fc8a3700cc01886db25b60adc3f04145806600c46cb864b028a253c36d82b709a505166cb864b0b4227440a28a17080223c4017803102c206043ca879f224a227c28d867d8d5a1c7a0a2cd5b14921c54b078d970c96356c52485a1239a3e040a281d70c9e08a44e8803514be18e445a825f0cfa02a44d48011121d19f62d089d10cba00d43db888b0cfa29ac4fe83550db215544ce48b583ae396445a802f0066087412682a71c3638544ee84ef1c3105160eb8e59045222d40198031266e08741538eff1d623e2c4ee81451f1a13d47814d5b8c7a1f5c8f78d5a9b2f365ca3d894e9b2f00bc0189235113a1e7494e815b030223c252ac6550e2a103429792ad14a91c4e017803528ed168601780351b6a26a432085a11b2e285a008c7fb002116864fe84131b6a26a4320871314be19c40178033006a00c436c871d1136226451887fb10321f1c2d0842709d2292424086bb05c6253c23a93b5239936d66da8a170e26297c33880350f6e430c48f90b30c9627f433d964b14d536d64fe8d7b8db21344a6c881929d1356e01980350dae1682389c8f10e2626a46da8a170c7200bc01a80310e42226444e88190f3a06040ad92c513fa133436c84e88e2700d43db86831af6192c3898a170e2a18e49928d5b123d35ee6e5889b1af656f26e5cd7b146218e401a80330b42292446f894f0c7200cc01a803113fa23c48ef86bb09a536d631c802f006a0ff421687fb11361c746bdc6d913f91c4e52f8d7b123e) (ReplayFast.packedGroup 6 0x377a0ded3bd037a3e8a207c3cf081d039e06a804102664f0c0734fc988f63ec623b841107893c160208f049f47162c3694f05808a010c782420f8096083c0384e2f808e38ba47ecf351c4223f47e3413581ee04d27d0c9cd213d3e464e187769f1b011c06c80709f1719e4a7643e1809a0f840384f399e724eaa7c0c0e509953dfe323961c9ee3193c7b7c6e5213137c62a585431601374e6f88dd29ed31e1c69b4f638c3218a42244f6181a21d4436591c30ede4eac241809e9ea3052c6a049c384165402213c097084d209641289c2800b09ac0024de982ee05d46f44e119b3a3842136c26d00093d36a4286d29c934134724842320693d2e1c882cc88af399c22b8fca9cfb42dc22c84551cf93d0e10182071f091d063a08e209e5747fc3254f2587d2132a781c1732d2a00aa77fc4d7227a585a59dc6e516752576476895c9dcb18ec42887fb084a57fc3454ee18dc249f2766c6e70b0e4b92765c9bf222916ae2bb857302a603a42d54ebd8b0a193c31942e78dce0b9a007c047001d04ee105803102764bca262c9030da50fc6075869b07e213120aac1550a1d3ae6384958691970adc36d88ca8f1b47dc449878c9d6f5a6c35c47cb86a61f2a27ed3470d12253a0a1c14306f204cc0a084fc9d6b37cc2bc4eb1ac92205c94b4ea58b9a09ea751c5032c92152c8324e93899e09ea748c67f2c5539d629890b09ce72c148d98ad09cdf058419891a90fd537d67498f2502f637d2736c5511e4139962a88af69cc315445b347b98f7200aa728c543184130e6a1e8c389c9f05e40bb8ea29c5f03740384e278cb6574a70ece471e8a05e477b43118092012c1884e1ba26a06840cd80db00e1386641f85629c2b012c10980709c173bec0ba8f788b6b0adc26881610b6a22d2702c3ab2afa0ec23f9c4cf0fe636e2700c1151d2137ce25784a900e137c62a585511781374e5ea85431795374636e86e117b11276111849c94e329c47b14dcd8dba166a6e5ce2f1daa05ec7b4425b84b6499c613425b84b62fb42458be69b6b3cd47a186891e95365e1dc89809b1b187c30b8d8c99970584ad547ad99961eb26bdc6df056e18fc7d6839d109a4d548418613065535e63b388b492b305844ac47ad8f5a25cc6724d758b260f6495a4d7187fa19848c6488ba0fa44e40b0941b0a2e184c4454d5b8ce24e5a637c8ab0eb2418a616c49125492df60d4921894e3389c7654a6d8dce0c7437f4a6b8db24882532c4ad0af5297e1118359065d22562b288950e41296614c906894a7153c2458a6c949f4d1441b4a4985820c7417a4a33873a42349234a21903249da504c6e113ef0adca5749d180da48aa4e5c219043e0bd24e4c6412686429a4deca3b0c630d9c31889b1939a07bc99f474b8e9606724d6c9c92c91267e330859c933b152c833964693370adc6ed498f8b9a076c438423183ea08c24c3c355221e41fc88f497f8cc2196c5be497184564f4a4b5c0872789181e30586072b3910e630e86250872021c9db49638b0a1b9436949599192151c8f54955862a076cb52493fad520454a68478d8e421c7c2ff86a922e5002631791f322d1001e3279402800b07f4004877701620014003878c846b05449d942318cee172c1df80bf06ce0a5c11a8231059a00ac096927092730d6494749318dca1bfa492c3e308de4fb2489c80508c5017637185e50bba4e1ca768fe10dfa0fbc0ab805c91ef1aec19648f1835258ea471d1ff0bca0ecc37e850109f511a61b392a08027004c23448c9915622ee2a39272916f198490f48b5902a1f14370811512424d0427248b387fa4dd483848b182c219f2415c2230cbe0a7431c92370fb6226cafe87e18d5e56f23cac3530f291f4e10694de88d3191438886e326fe11a4821467da97e466c031889f0cf91d2e05c80708b8f17b42e344b189621d2a2f4c1ed0bd231ba3e5c37b12b21f523cdc1f506ce45ea006c043001a07ea3bdc94b0ef607823cac42f04461c2431c865f053a1c8444d8893113e43a4428886721061d6c9ee82752a6a515ca5f837b06ee032c22981ff29ad1cae32185ef0d41139e0178033006a00c475c8dd708823ad2171c639253e59220a2c5ef0d390306301851480230304008814505c6139c3958d5b149d1cae2738f830e561bbc330855122e51cae019803513962962389c6611061139e27387130f2a17bc3958d7b11651e566bd8a008e57247c61693770cae35ec4de8a0d0de6153c8b94713935a22c4216c0530bde3b5c3ab81d513b90b8e0a2842d0c72196401980310e261b6c9788d5b113622644fb919910a21f1c37282e505c61e6c18a82b50d6a25ac37f85cd28ae16ec48981db06b60c2a389c42d127223742168639005e00c46ad872113ee227446f879d12d605840c0442d8db210b43f046ab87d213122cec355221e229483e87530e3e1abc6bc451b8a024952008c0c1028a004446e88e30db2146c46b867b08262404377866124b2226c44c88932332206483394d92af2443cb4788bb06a2232411994108a371b6401a80310a36233c38988f71b7210b631c91d8802303040a2859d13d610b450086ab137a00444cd87138a5e103425b86472d02112c0a2803307723e747d182531fed004632080110e251aae0198035123e272c4fb442d805e00d401886390e42226c449889d0ff6419c3ce818102b6))) (q (ReplayFast.packedGroup 6 0x5abc7dd4e998e2a104c74c8f2c9e7301d479c52dda5ba2c2a163c2c721a94bfe2f18a60a5fb22947ae52f5836e341a730ce6116f14ba65848b0b25cb2bdcab58aeaa5c333242a88cb4a5bb155456e516d89ae45b295ed5b70e694ab67758c6aa54b17ac1de91e2a533135c948c40126f14a3e328952e93432684b2e528b81ca4b62944c503177d01ee03d807910cd49f637392e4852b0a543d052798a06336a5dcc6d90dae1b6c5dc4f699ed21e8293bccd318ea491c68552738cb644ba938c3551071499e32d95a90a3948fe3788986a46f55e45995231aaf22cd2916d1e319a948ae8ab8109252d220615b888093371c3c4cd52298cb656aa913c4911d45488636c8aeaa43f49545ea521d839e014a904c6d9240948065539189a82a2c0a82bccc120ad0c961929188a393351c37e4d75840a35d28e3c22b005545ae38a916aa27744ec9bd511d8bf244728a8c0c723924ada61cce8d1871395672a8c2a9e5b19248a84eab8c3a18943514e9b9df6392c0bd8f789c1b4ba435144bb815212ec8cb4dfd9bfa3aac70681791e5937f66fe91c71d3537f60bd81751bf9415e8de8b5e9fcb552c5e94fb7984e0d5468345b7a08e415c2db8fb686db407c1b68fe4a15708a46de8673215547ce33086672aae416c64d51f19a12166467e46a187e60fbc35051ef8ce211fa8f6c3f307de1a928cbc647232d47ae8cd93d6a3d3011c02684769f7b07cc01542ad89a23ef2155c2ab055a01c28f3c35312390ac615782b100e1476696d91a92a65225632084831129473e64d86ef2b05471636d8bb6a383452c5b951bb833e0cdc0cc51b98ce602dc9274e7389a255b49b9883b0d6a1bbc8cd832d02c239ca8dac6a50df63aba219c4330d4546ce1a68b968a6f14dc82a4c99988a0e7464c51adaa822fb28cec3532bf9465e22786a2a31f1f5c31e896711354626191807090f744ec38f8893224a419c43d5181822a3bea8bdc5e31ee145de1aa8357167904765518ab715de04745465169a0fe24e28b2c27b17b1453659d8c32a23b17bc9fa8d469e030d5c1a98ac49ddf3234a2d440b8816112a06ec04701b93896712911d0916313a205c40b294d09f613e82870c653ba631c93e526613896248911c8e831d04763480b80fa202a6f1cde306e605ec7124e419e023b1a71bce3710a521862a288609c7b38f40bd8ee892133bbc0bd8e40861b0b34186480b81aa24220c7c3cf1015042e0c7810a859f059c16751458e1a527a258c67109610176322805c90b714bc42d44398c5a10e21d2c40b074944f6338968683ab17dc0ea4675841a19d2898c65f246d449e018922694a30d9c52842eb8cc60baa275c0cd09d5202e068880a8393080c0e4511d9942121463651178c96173c6184eaf9d5e3f52883c19f289e040401550f1869a4a8a86bc7210db25632863c6e50bee1bfa855ce15051d0b6e77d82db1fc909c613890ab1f7d40b6388834b205942fe314862108f540b68168172a0734bcc3bb4e5d9cba40e4573854715b540e62a2854d160139765858add0aa62bda002cf5b1cba03240024689a0721a247e350b98a962d927d3d2d92a990b6e16d8fa6a16f10249ea508da09e4bf47ea4c5f98be1ed4b41459ba926166a7bac637258d3d9e7b385510aaa2b6a7b3cb010a9e2b9a79fd2bd2d8233f2732d111222e478262fc7b504be189c23a4c1b8b12161c314862118350df6636855118bd03b6076837c854b0a9c1528070860b067418281989be339946f88b0a9ccb37c47324ed39da63d9c0ba8f3e9e8b3d1477b81751ee9391e7238f4502ee3dd27bdc6f10b51025620a809483ab07540034e7fa0be3d6a73ece7d1cfe42da794c6c5061d3a9e1a7825305e93a7606580d71ccd3a5e96c8198819f033c0688fcc85ab0b547b5425984b23dea6ffc8531bd237fc74e4e4da69a0d3a704c6390c762b52498cc8d25ba24c26fccd9d29f937862b584c08bfb17f474b8df91e5117f62fe8df902ee37822fece091d4d16be2d785fc86fb0df403842599c9a05ec12c4f5582ae143a780c17b1c4100167ad8e5d1e0200147aa42cf82d60b3c01550719c1e143a816c00b020d390e7b98e4302f63bca1c4c38909b91a26344902c9a7305d47a042458caa09143194039807234e2756d08d1fad36d67bd8db520e205d475650ab9eb60dbc7dc509f82f238c26ffc17b1bfd42367d485b71f95422e37192629dfb1b8c396406181c60182726ce211c9a1a2472142599d8e3bf43448ef2810f02ac12c8086a10f59e47eb507387de132a7bbc6830b0e1614a958d7e81bb03740304ead9d8e1a2477e4de39d5a0dcc7644a139bc6284a7a3cef91eee05d47a350719b6a3dec0ba8ef2a0bf3b1c0ba8f349ef73dec7ad4e8f83ae29226ecc413081214da01cce8f007205dc6ec4df982ea05ec6fc504d809205b41664e9984562232479c8f31ab928f651e90d49bf737ec9ea85210a7537ee1f58389279519d60dd86749107093c44142e785ce06f26f1cdfb1d3205dc6f1504b8c72134a747c0391d1d379e0ba81771bcd38be10e8e2ea09343944e6503b820e0cdcad25035847e09443195029a7aa02aa813c6172b25408e1f283c6a04309049144e0982f238227fbc5810b0634322e8c65b0ba1095e12b93c88f6b18743da47cb853a1f2a7f1d5390d213f7e31c914525e13e8e0188035005e) (q (ReplayFast.packedGroup 6 0x22684e87152056150436693430a3e195417f808784fe067201cc0051c2205bc4518d9d26120acc04386e30ca600e4b1240879b3a4c2415980fb0e2a4edcaf490c3264a408c32b82891bf239f46408ca1193e473c5fe403982da05bc38a85210a46589c13e827f033e052c838904c800b38440028039010e47b4287814b02ae06640448df11d5d02268f6850f02a2022429c8d2d0f5a4a349c540899e8a284c9cc87ac810f00e40028e110a0247b4287814b02ae066c0cc80870d3e3f842e685ef01122bac5668e93160502267088005007247b4287814b0332066c043869f02a2055c2944087a3da143c0ab8089010e3abca6692dc811347b428781511b3a02240dfcf4f060502268f6850f02a2055c81585410da234b47978e3726163a9a043d02b0a82136469692dd274e2b74900885c807300149848e110a0206fc01c8b0b160e37c457b865b0de21cd445391a522f2049c0cc8eaf02ae1bec007908c807306fc0028e11046a1b8c0448c2f202a0cd41f986fb0a1e3a0c7088235202a0cd41f98711261236741cf8eaf0ca21c443d684091c8600e4220808704a619dc2d74335846a384487883351c163d2219ad2f50f5a36d4204843d1c8600e2044cd9d0a7202248788efc846b4c246ce8e110a760cd482a8f470f5a08d49dc90b6811314e47998a131e8a02ac0448e42837f00146ce8fc51c2206fc3718259066e2bac583869f20e62b3431d891b02ae1bec28783eb0d1242f4abf491b96161bc4757827125ba0d4496294c722224d0c54888a90b9a455234fc533226d0cde38a839f037e00147088d9d26ce41cc2808337099a1364a4585290df636d485e8d07198a31a467c86f10e161b7449d8a3303861a7c9128c268d3f0adc5248bd08a53457c287814b0332020c71b43379b3a06fc708800526ce14b49628f631bfa246c37d8e368607284c7b1852884b31b349ba41bf9f8a06fc5858aeb160e2c2432d86f10c721b64b388abb05ae0d448f241bf800a3f1470881bf20561b4436686c914e6150470882591e5e209437d843d1b6a341c6628d051f6e1bc415195751fd909661a7831d1d4e38da0dfcf471b821b2429340059c22096400281bf208647b429c850f1a5a055c9d941bfa5d203ec6ce91ed0a1e055c9db8d2d2765001612c815b0a021c540b7816d114600145858aeb1576133c8e58b09208619149b385210a462b346ca867127521a7c7528b02800b228c0b6816902de1c5412c80fb1b3a3f147088337208619149b391ed0a42148c96c850f065a04bc0a58d950ce24ea4351869f0c66381499481bf1e0624940cf8303273a378c0024d958bba36747e2930120461a9461b93292a763d2a19bc2591c223f146ce80fb066e228c0b791ed0a1e055c797834f1d3e5054368852109b232347538d949d3f05bc38a9356866f05bc2a092d9109e38b41a78649045654a212cc15b066e09645858b070cb61bc46fd8abb02de56ac57b4dfb8cb6261c92b8aa684b30cdc12c8e9f01f638446ce86e31f4e40546fd8e9a9f4f14e496c8dac9d3f096419b86e301f6367470887ad1d3e40542048dfb273a390e3d68e4325e937ee3718dfa9d3f03ec29c8fa69c870a74ae38e609bf702148164259866e03ec6ce8e1104b24d9c96c8e9a865b1b8c38893091b3a3f140ab850f1a82589c1f582cb1e05096619b80fb1b3a38449b392d92a9a36749b39073114605bc0ad85010a420cb4a638259198a026c5ba84cf297e1f6440c925721422f4212cc8a30e2209641f986fb2652143c097814b298e228c0b7815b04e206549cb86eb0606195c6fd8005053a3902196cd9d20e61c449a2891b26a61bec99482b51c8609c471283510cb60cb48cd88ad1c1f1bc48874dfb966e2c9c91f8b789b8f55a483f8a5e866f0cdc5858aeb16122c1c32d86f12ad618e436c8af72ce205bc55d4337866e371c8048dc520aa14ec29093a4866f38446ce80fb276e37ec29d87ad200a370c99c8fd31b820cdc87b4dfb9c22367407d93b71f8a05bc2068e0f200a5534292834f04a61b0c3688ea70df60c941f78dfa9c1f38440b78d9d01f64edc451816d26123f1474f819504e2055c37c850f001e383a74fc5211c2205bc451871502b63a7c9de91f3a6124dda74fd3091b3a38446fc934d1d3e4d4c9988893210652fc8f98d41277b055c9ab8f2ea3e739f46408ca116a647cc82d91cf86aa473a9dbc5411f4d4a3637d93b2a40347fc1dc8b049b070dcc6c143358a7a4a341b38334a397232c8e59200a7671eb475753af8f5a40229d2c16f26ad4e767208f5aa51b14dc946939d25e943de99290f69237130412c9344914711cc451891aa1ef43dc9cec29d1cc14e666968082a71757346fe4d95881a36529bcc4a700e14dde6ce850f1a8258c29a9d353185543de5838d0725ea43da707c3eb0e2a10349ea96270a42383c1664b739986340cb258b72a6eb1b3c48d9520898f131c35c536f9f6222429adc1ed25f54d5e93e834ea6ab1874312869ca1ef309c67090f716e94d4e2aa8bfca69b341c6828c9d198a4d1ea2c8f6ca68b341c2aa8c9ca6871b0c37f4d3b9a76340a122c639253d021e12280869ec71c5430e8625081a519a2f9c7b707263d8a2f8c5f30be201c29a0d1ef0bca3a3299bd12313c94cd61f493f2a66717944a34f299e521c02989c13d022d2ef62818bbca607) (ReplayFast.packedGroup 6 0x1a2415b8b26816f001405b85af18560d9c6838d090c720d445bc9193243d16be05b83510b5e309c614865b0de2443c45287532b7a1b6460545af816e0d442d78d050de24444452907d000a0d9c1a892551fc916be3f380b706ce001492a85ae8fcf02dc1a887728f7b330c64084fd1b551dce96893308edb49545c845a3899e4b9a05bc0b7000a49541a790091fda40046c78fb70b4630ac6848bd509da13c431c85de8b47001492a834f1fda556c6c98d910b460c840908ed906aa2e4408a8c0a8bbf1b6c75c45a3800a495438287010b9a1b141858d210bbe04942d180a317a51a2638486d9099e48cc92c45df8bbe17f636c91c48bbf196c37886392b7a481444d889910a24784af58299090256649a9855519022ea4ac48c9a816f177c18e8321063e0d3c7f690092ab64bb482d81f51f1619e411889b312ae509c30d87ad016e50c414682970a82187c9c745df800a1c04373834f1fda528caad45af9a0e309c5ba8f7b17a114a637293488a4f34248258ca08a4710bc7f3451f9bd21ef2273c3531c2d12863708880881f221468143eb87ba177c40884a0879734f46b1437d8ce60aa4a2143759db234e47b5433786b245a43ea43358de24af2181ce5b1eb5021e452875d0ea6021a045c0bf01150b1632d927a851345cc5e04287856e24fc88f427d981630a45258b36846b0d543b99162811719fc152924e810f1f5c66e4085a27e227499840398de2196cad58735048a338a009c54f1939001697c8e110a02001401c8085161637c457b80871b3a4c24575956b1612022c8218539083a4dfc371871105524db4005823d1522004c55d93eb06ae39cc56e408b96161bc458382b30cb6427441881272481021e0428b0b00722bdc0028e1102b62bac043956b01162c22043cb0b24522c1a042c039000a38440438d9d2612021411a937f208614e4388800b24ae093411e92a31bfa4fac3d642358e220acc005909d0452320c11a93250f5a37f47a2931f050e0a240ce42358a7209f45094085810e00e40028e11010a022e821853926fe093432286e30e220aa49b6800b047a091c14093eb00a6323404583ef089e28d2045cd9d1f8a143c51c814b046a5564312903a810b03ec9848d9d1f8a021c371871100720014708800b0ca6022c0a5819303220404287899105ee47cc1f5949b02e61eb4312808508923e9a045cd9d000a4c241598229010e002c07d86e30e2200e4708808b0e5a14e499287ad1b964c7c1438289033d022e0438d9d000a4c2415986e30072384404542059a0e07066708c271f6e20e2045c34b0ca6002c388902d29360a1c04541bf9ace34fc0bd8d26810f00e40028e110a02021c0e0853b037e4b843d6876d099e0814a3e8a1306fa043432090d6840b08140a8827d849a3b4a102d3091b3a35048f9913d010506fe0df8e468383021c01c80051c22140429d80fb03824b843d6876d099e1b6492c8899103213841c9873b1efe3cfc1ce837c838336b40dfc24d2005021e01c80051c22021c6ce93090a760acc7a38c832139021e01c80051c22021c3d68d9d261214ec0df82b31b8637049924087810e093480441bfa5b214f407d954c810f03ec74d4039800a1c5401c8fc51b3a021c5858aeb037e0814371937f0c8a1a7c12c922515760d540e08b0b0de2140496e8add26023d749c388a7160a46944d24205837e021c5758fc50072140410294cd258a150426d84d90ce21b34697420596161bc496e8add1eda229c8d290f3076648020dfc087161600e438a800502b605bc0b4816d11462aec8e582c51611021e6ce8fc500721c540028e11040a06fc18186e326fe09649128087038319c42098882810f00e470880051f8a367410281bf0606191434f9301270e408c9bf824d0dc6096438a83350da21b2426c851f0bfa37f4a459353038209f404341c19bfa4dfc37182590d061c5414c823d069a220c12386570d2a1bfc20783152aa60cdc17e82ff1e0a07040cc888d015a01cc1e584e706ea1fa43f390e90f8e4abc5af8921164d139e7d181a7034a05dc0ba8de71bae35d46ef43cb89ce0f2c6f684f91e4d139e6ea8e95084649ba1e5c17b1bd613e46fb43379bea393c70381751bb90cd638a852d08324d5453c9328837f149c7a786c9037d0c0e2a0902b0c8e103436686c906061a5c33886730d2a4d0c51c83eb08921084196c19d05fe0662181c40d0e2a430411e90351049081601c8715000a05bc0b4816d11460814162d0430a42148c196937f0dc608d644186950dfd081607d88a31b3a3f1401c8715000a38441029431109e08d4716823f25b23d8c90e8699191a4f5211ac84f02de0d3c04482e91491081645180fb0a4208140ab814b000a384474f8f6b1db23c447ec817b01e238c41248f8f01465ada102c8a301f6148401c85410c8e148c9848d9d1f8a1a0c0028e110a1e351c4c88d4107960fac511869d08923a7c33982490842139c7b5900b060e39f47fe8f8f034e0694102850881130d3c16281cd05e900e60028e110a0200e45858b070de236749848aeb0566133c044909d024e3d4482992dd23fa4af2044caeb0cb6056c0b78abb1bf62c2431c86d92ce100e60028e1100723f146ce9309056642740a58c831ea2143c4c881bf20a60fcc1f58f7101121b8c34f9263049a37f42fe8853121238f422a8c991901)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x3414662956b28c2338201cc0b72a5a14ec17082d102463be494e815b00724b8408a8dd285c302dca96853b0cb608b41ae9121203a056c1ab95ab16cd09f68008f1109e640220e0c55122e64ab20d3d52d016f001405b81a718561bc40e0827d208614cc60b86e320ba192c2c18c0b12fa1c44005925717221c0437e8ed7062a0c842fc82e10562472415a84c5097509f660586e3099e1db45f686fd1dae173461191ad1f5a41dc77041c1834e02dc61381c1182e30ac32d918d08022ff41fb8e552b8e214a0e0c1a7016e25f4002800b03820816949853307fd07060d38c0b17221b8405b800b184e30ac37184cf0de21c44a6781c10ca6002c61586f10e160d44aad822929560d7c9a98bfd066a192c1dc88a7291a50d48d282b52a11070608a86530dc6444445488a7114a214440c87c70f2e3b841c981c10a661034398844d1dba09341b38ec3053a2cda0e0c393022a1b843718bed235a18ec91190bd0386173417291e12bd60dcc2118182834f07040d380b7000a49546648ce50dc616d45ea41c1834e02dc00281c106aa1b8c82e86f1107232d466f858324aa133c38785e71781070605b800b0382069c38886f104fa0d341aa82051072103c99287ad06ce3fa2207c355222222a4874865b16ce0a74881926b05820c740ed936084fb09f410241c1816e069c29c81c1252609f613e83550cb61bc48888987114a05844518cb4834f02dc00281a719921b8c267840f20ba340c2c186f3243e1c3c2f3c2b70dc235e2207c1a7199202dc0028d07081e14cc26786e308e61c3c388929317aa0adc37085e716f257a49928d031942160c37987670ed21f148cc892128be22122f3c2b70e1e4cf496d85e7062a1f6431b948d19fa14a4681440f88e6291c20783ff869a4a4c32986e30e220c74375926b126e136c26c852119064c9c86c836707fe24740cc440f8ca6332463684cf0dc611cc5ea86e1022a1c0437e88b5062a1734410892127d21f245bc8a3104523eb4a558cfd1942178c20745e7a67a517c96341a7816e069c2f387bd8a66410a2f3c1a7016e0014408955b24ae1bc42f386f10dc6417445086fd1dae17343de48a1aaf247023dec8a9114a28c44518b9f1f5a2f322f3cb5f0b522eda0d3c1a7016e1b8c49d873106aa179a3bdc61309f9179e378800b2186195c88788a92332229429992930e224c94af4840d0ca20d9c3bd88a317a22f3c5d491012cb2253c0ed8bcd0b9a443412382530bce0a323bdc6f1221e229483e88a9100a099c6628c81176e330c450894f135e261c95483b903fe184c11284670ef61ef24a2c2b70dc20d54a57439b8c760e6a49dc0b70ca6002c0d3822929560d9c4c5893b127f0c741a6893692770d54adb86f1221e229449f88a31276331249fcbcf173e560471c8ba89277314c6408cc3090a38e2451c4cf0941069e378955b058a02dc0d38533221e22944518b5f099e12849498b2691471bc4162955b221e229483e8a5f02b61a7a0d3c6f12ab60b1405b800511461cf445488a51462069c5af8b49099e1284593834d05820c74a82910b0b9a3eb45b841a78dc61c440058653034e4a4c1a686eb24d6136c26c852119064c9c86c83ff0332015c48ed2830842280a0d3d55b058a069a451c5550de2556c16280b7000a228c5af8b53099e0ffc8878b2709422292451c0b70aaa1bc4aad82c5000a228c0d383ff8826002c388834d05820c74a8286eb24d6442c26d8c8321b20c3c02b89d11a3a39e20d3c2230de216a48878bd1129225145cf88a9053a4b2496587e50c7621441bd82bd057e57441bb8e652a6a069c0d283ff07f6082c2478f989237571445a48a3a68a311414e863b0b523994a858ba885d70ee417548a193ea155442794311902009442ec2311379214e61586f10cb61cd4456875b114a44e445391a51152214487484d712ee25ec59b955b053a4fbc0a19069034e145430986030802101413b953528ae3e4405948118ce60d9c1548f87237202fca2195af1b7918360b08e6f0c1a56aa3f4c1612bba397a3f3c16128e917f626b95d68b5f0d9c15491b9215512ae7268efc872f0d9c11489b12b8d09f65e08dd31d6d02de05b8397185625f4614827d181655ac92c8c1711261c548338f6d17fa02fc2099053298e373c255965f0a821b0c36884d9109e4d0474681f1279d09f61cb827d18550e5e05b8005072e342466384cf0de216bc1b386931a0219841aa910f115222948cc84a117a654144c792a08b5f1bc45bb83592ad222a44528a31233241f47f295050b9a17bc2f28cfb1a023eb44a7968518d6327c203c3b322790e5e38780b7000a16bc5208a450bfa0d446649259085e226c4499199210653c41b38b79297e088c8ce891d02be057415e8bd52a0a17342f785e523e233f4681839d072e18f433288850e9a101c43345fd8b5e02dc00285fd1a06160c3798cc90d120ad415b8bd521b6541418e8c830b9a17bc4938cfc8bfb16bc05b80050d2617945bc955b2a0a24745ea45af8bfa16bc3788367133e2dca2d7c5fd016e00141a892cb06ce415c2f295050b5d17f60029255016e1f9c34986f106aa17f43f486050bfe228466047e9a83e479415b8661179d1f9e3f380b7000a1fa486d92a12a0a4ccc0dd8c8314911fa65b990570b0616ba3f3c0b7000a1794aad95052596415c2d7c6f12c96) (ReplayFast.packedGroup 6 0x1bc40af8355034a3d7445488a5227241f44ab950d197a33cc4518bc912ee33a431b845316da07d423441a5907232520afc35502be32bc66b8f6d141222a44528be120fa069463c8feb272213640ad94bf284e2e0a0d2ca3107f225dc6878fad2bca17349768b8282bf0d54378865b2222229483e815f07f606949c8885b02b6261ca5f832f0442416c595892914b60734a1943fb8aaa1bc41aa9111115a1d6c45391a51152214440287fb25960fe431d848508520e6c1b488332af6114caf588070cf20a7c150822701622d8c3bb84cf02864bca0d2c6f106aa444445487150b0e316c2678a0917421b9c0d28b4b0cf208a4a2e8c710dba558415a89910da50696874865b06aa4b2c877845303b627f4a3f415f8de20d5438a89e1191228245d8815f2ce6296a0afc355222222a46448a31189a057c33c822928ba53bc652415f8c76276c4ef8355222222b43ad88a520fa22a442892cb118a2d6415e82bf053a54d4a5f95d128ae0dec1bb8493091e057c1fd820b034a3e62229c35510a243a4111829d2a6a574422993dc8ee723dc3b9499fa53e267a3b9c773131f300c9a38c108ee71dcc4d883510cb618e43788357131e155490286d911424f64599498f931e2cc24d8c3510cb618e44d7889b112621448338f6d06ae282c59849afa5e2538c5c6499f90623db45fd48f7800a23dc3788355108e267c4d78cbb1926199cac149af8c72196c8f286d90dae25dc65b499f8de224844cf85551eda41ec452815b0ea64e4492c926d18b1267e38a8587190e592c93e8b5713231364a13498f83ea4a824bdcce712ef075c8bf48478de205842a8884691ef25ec1aa88f70de225dc7b688a50ea623ac4bed259176925ee1a786f112f60d444bb85551eba41ec452815b0ea623ac9c8925924da2e6a4bdc3550de23fa42aa897792ba507c15b8e272b062e924aec6d90db62e924abc54f0fcd25265ed8bc9066e2db249dcbc90b522db2490c245222124763a9933091ef1bc40b08ccb0aa233b471348c599664b245ac48a18db21b5c606470b8e162212429c6f32542511486d482b86a620aa002d2f900091fae8cc91a50ce91f26aa38f9d2279131683084c48e174774b0b46b191ee52c2262c161098a180c28c453d89ae153c29e8fc28ceb5424880452786d60b0495090db063a1cfc641867505e9131638e8893224a058428c85170c261aec35842c5a8a61a2a12bc2b7040b133c370948d0fb24b6a01cc65504ae1122002c2c526da00e40029254807300e455d8aa7056e081458586f10e160d54aaf85a9152219cc2628af709ae376c58182a92751131601c8aa716162aec37882c5040a16a4548800b2aca2042102c03915760b145858b07098a0d541028df115ee135c3789111114a44e4454885121d21c4400592930fd6585c28a853915ba184c30183fd264a2a4414e953528ae4f741ee849a840b131401c82c5000a23a40058204898b00e455d8aa716162c1c3788355222222944518aea858b00e45848b0b0de20b146f88af723ea2baa162c4c52a360b12262c03916122c2c972803915760b143738b0911d22c2c38a8527098a0d543e492dd04b2104c7968821845e3a623e4d167114a1d4c3eb9188898b00e455d8b0916161bc42628b068a4f00e40ad8abb16122c2c29391cb160d149e01c8b0916161bc4262c65b0c724884b3842c5858a51ac26242c5807213140b78af709ae37c4474847d0e2e149c0ad8b0b045a0b149f5929115b90b1632a8b09154e1b6c58586f1160e0b1431c92048a4f00e45848aa70db62b34262816f1be2404457b44c580722c245538b0b11962aea05bc34b26fd00e605b936d007234242628473016e1c5c11686550a4e2f541a188df068e3cc40ad816f19fa2de4672863d0dae1c7444d889310a244940ee961707ee328488a86712196341ca118d028a4f131405b822d00720014a96912119ca135c684822d08e61c5c0ad852727d61eb428b853da27e562a293cd090caa11cc68392f10a4e226c99290cb10a22de49d185cd142e34ea262c53d0f9213143b6c539208514f605b8335098b02dca96853d098a00e405b8c6d2a5a339426b8d09045a2f543b692448f9302dc9b68039016e54b46728c6d1a12135c683863b045a1c843b6c893224a023e4049468810f100487d9616807300e405b808f270a1f2401c876d011e02dc41086f12426237c1a1835102b6065439c8dcf114a44e40438ce328ea327a410c7c90eda00e404780b70f5a373c909819506851f2605b951b011d1db604780b7118a02dc047951b0a7a13161a39004883356c4936438787263b820e0c6691dd5023e05b936d011d069e29e9004811f023c0d38039016e08b414481c116ee338c148c669101256aa144c649045a1c5c47682d106c219cc15494292bbe0a444df81bb1c1a097a0e0c76d0de210644498721246a17fc144408f834e02dc01c808f070e2ddc67186f10cd207021c3c4c50f92224a047c649045a1c5c4768361055250a48b08f872bbe023c041838704be1cec87047c988321db66e98e610dd71b6c2f3c6f1253513169369235173d12ee0b78d4f2165106637890670e6a19a45b384d723ed0b16adb82c5081f10244ae43ff8b9a399201cc03926da02da170c419082e0b8219ac35d14c64d948918a1c85c327540154039800a495405b822d0072)) (q (ReplayFast.packedGroup 6 0x216c59d82c514da2ee41cd846718e629745d1446998ba119e1a9852287372ee42f342c5a3fe216c2f28a6d058a313c5d983532ae50b164ae85e6857b1bc42ed42978cd6502a145c2230de219a41ac964b237a55a439b8641114a224c83e888702b60a5a0a1d0cf078d014697c8050826f076c4b84111ad124e42028c051028604dc68c8cb314fe30fc68d81d1022233da0e8c3b90cc61bcc2c184d70a9e10044ab8837106a20148cc91a508ce117c246888509f613fc34384890bae50144b391450eee089c0584111828604dc02881110009057e38a831d24fa29b492a82c109b21b2452489cb12624734a95411199b6133c61f870f196634641dc86630de6160c68d839b01321f6c63e863b090a04445c3836702be1da436a828b0b9a0b14442415f8e2a30fc23982b5056e34845f290d924fa29b492a89cb09b2520ca954137800a01440a1815f1962345c1dc86630de629dc53d81d119ea135c2a784012c2e260477f8837106a44fc4029199234a227422f8885220213fc3eb83dd019607fc09b92b483a31c5468b86f30b0630f4658847319b24964344889b056e46645f18885063a49f42e6934282bf057c603864b077218e460a86d90e3a226c8cc9659110a0af4619415f82be18e40e884d319e2160c37992b3197e177c92c8bcb11364664b4f8a6c83a318e42e88cad192e160c37984d702c2177c99880631766226c4499199224a1ac41a892a103b616ec7c985cd1cb2329a0afc15f03a1114e7fc8ff509e63c2a0afc15f07721bcc2c1863908a6133c92c85df11364664b2c88850b9a0a2c53686e517b1114e1dc891d10b259644428ccf057b1734372828b94da1bf41a790231ff5057e66a86390ba2496404c889b18ee1fec42884852cae243c345815f1a19074665686f30b061c5431c847319161b6426786891d720ad45d9927d14da495436481cd93963a3ca95414380a211a40a18c3b195e34541dc85551eda253c45385cd234a0d543788cd721e62824280950517c1050e2348051000a17440a18c05039a29d460f41cd980a192c1dc85551326461c4a788a90b9a445c402836917ea3fac52d939109b6008453081cc828717440a18bdb0de21cd445488a5233244e437883550d7233bc64a894f2cb217346748e59197a228c5e441c9a4aa0e7c93541438ee615547b688a9100a46640a183b9129e596488083690b9a076c0e48ff9069e3964a178c7114ae296a0e4cf9d10b63dc463841438ee60d54534871519a628245ee86e7063a0b0412c86d30286342c74789fd03aa074486c90d11d7a3484145868082870d546698a0917ba3db4456875b114e46943788555099e050c9658a69115228c42c686370dba114ca578b7f057a0d9ca208fdd14b6072493b477386aa32ac6448a0917621dcc95896a303b64a844fe8367194a1efcb0847738b9a173c72c8ca488d30144234864b0ee619843f88c1d14ea300a3f8c6610c72267a3b9c05108d2192c33086f1131e18e43b9855507723db44a79205114e173435686d90db646945c6951709f51dce31c864b0cc21bc45fc86d924b2560c902889b11320d448cc88192a220ad4690877317164a840ed88711f261734a6e477397f2133c38a864b05a604541a7812509ca13bc3d48ecf0b9e269c4b18bfe88d30144234467d99262d5c1ac883888d30714378835508d2176e333859c88d3321c65486612b050a5e9c88c40838b1bc41aa8920834b0884a8c415f87260692028c00502be01446598c3f1a3619740e28cf70a9e10044ab8837107620148cd94c3170e19e41b3905b03ea08a41d9969d052d07160288d1b19b62a0c61f81c508d218ec63e4469950632cc2d881c518fa11a43fc87f50fe215d45c394ef27b515d684183532a1a4e0a234c485121e25e41c9917b1a250e6e659809918fa18ec242865d0ff6214448789790d160e4c68981a58b9a3dc2088c4850c760d4ca9a950d270621ca028c051180e30f431c84d31842305436c8997180e07145fb84852cae262461993d9168101460288111034a33d40b0854f2c2e42d489f94c3113a2e143eb9522834b18e432e84d3144e28ac65f94e30f2a226c2348b6e822301446588c970c72135c0b0867d0e422d6c4498367284e07d489292a1004e0a0428b834f02462ecc70096be80a306940288a7d19b21b640e28c7b0c821c7444d88931462420c08841c59fd614bc9c8885b14b61b440f985c92d4a1bec2d541118db254c45c292ed27b20712028c65d00a215d404cc52f2722216c822905509f2117478e81911d0d014632e863924da121444d8ee90ff6214414e890f0d160e4c2e680510736185c33c8f6f16ca595c5bd4051a4da226c3fd890f0cba18e424288510d160f642e683f9085602642148ee905420a7414f88050b6259dc26796570bb6217c43291c30162118402284ef00a2044486b45758c7231744dc89b529c61e5444d8b4d08d321441fdc367141506966458cb113ce278c3ca8b5b25da4f6482d85cd194e216cb378c4e82bf00143b986f102be264c6028c3b1826199c2aa87351152229442891392ada307c0d28bf51fd614bc52d939110b6136c26c802108d22cfc4c981cd25fe0fea234c67903e2172a1fdd3ef034630c431b953528ae12042e685751dde17120e6cc13069e2e542e99194834b214431d8485073654d433c8b3e82bf) (q (ReplayFast.packedGroup 6 0x46c42f6850d00e226a451484a7017215e49cb853e88d30d3c6c7900908d22e148f38be288d318e44158b65165a133c08a85df09e2435a04cc6770b0e1bc423484ff0e2a104c04c45e79a4216ea2edc6e704b2057a04cd255073e02622e0c4130cee53b49cb847f090212bc1f1868b13ca173497d870503da27722ddc0bf011608a4254933f08ee076ca7342c584460d4c1628cbe8a471bc44bf859c89ff0d544658921108e2f1c5b591bd0c7a25ea274c67729da161c18e8099073e320ca82830f0b8207cc3dc446986aa232c4908bbb2c962ca2162c4d702c2018c1974099a4d64084524405180a23e0c02882c50131119e11482a92bbe4c8c0ed91011a310b16057834f285617bc6de40af85820d9c5368d210bf216ba04cc00500a2026405782c5187e301460f84e9167d0e6e378835726e50b16057800500a202641628b87196633dc4ab883b2336530a162c051058a2f6c378839b12ae44fc45583eb86aa3d721cdcf9516b10b165ed8b6d0de2252464a86f11272229483e88a7234a22a48cc86e706b257f435d8a6d11c617344428cee852f44041399242815f001402880990d060a5c1628b411842301c335854f0802585c41b913f100a466444e87d718661cec30d91ff0c96160c1dc88852202490c22f81ff04de02bc49183ea858b0a5cb368099058a29d43788b3506ae560c60442c597f62cc42a883570eba459a14bc099052e0b141cd81610a9e255c85a913f113a1f5ca61892f085a2dea230c5ef1dae10be3ab89dc873711cc1008a2d16de0d4c9598cbf0db2148c2178c670c8e12dc0a78cf10de6180414582b5179629b492a831d24fa17bc2fc850d073e240c0e48ea70562465a162cc9716b6530c0b087dd233644fc44f8a6b19150a5e04c86f1052e199c1aa88cb221e21ecac188a5176a1d4c53687d70bde32da14bc6f128120a5a15ec6f118864b045a1409981320af41cd8c05058a2fd460983f9132619cc59d846118610e6e15e82c501320e6c63e8cb319b60fe454186731676344c230c6dd073a10621cdc2bd01320e6a20cc6730c920aa46de86a30b9a0bce24082f287370b141b386930736199c2aa841907f20d547ae8913115110662aa866718b631d41aa84cf07723fa4429834e87371a4c33989e11912313459d8355099e32941ce8dbd0b9a17e49a5827b078e404c277900c857b026415e8c3f180a2cfcb3686f10aaa3e9445391a511524664402835713260e6c6098bf5099e0fe4324814f0c960ee444290a921e6117c2e6831d0a0212041a786fd0af64d547f486c3031214b215ec099057a2e1c1a9839b19b631f4267841917ca29b492a85cd0bde140413d8d1288331f5448d87d90dca2064689839d1dc10af61cd82bd08323cdc23085550de22d8c26783551eba22a445388a5233246944518b2b0dce29b447185cd110a2dfa230c5550de20fe4111835912720cdc45488a521d24664af2907d2a1a497c31a886b08c229b42e688850bde342a230cbdd069e2f5c1dc873b0c363fe220ccb4b18b61bc42aa84cf12720cdc45488a7174246648d286e714da238c2e6888518e90af61cd8b59191231343788359099e2784324814f1956160c1458bb114da4954a0a85cd0a0209ec652428b8e1e0adc3708e12829f17a42f29387147e225c190812b0362053c0ac40998516026416282bd182a2fdc4cb86730bb6453215ec2c50ce61a4c32582bd0c8210642aa86610dde48244b78b3b1142481220cc64112d22fe41518b3b099e477c5ff8b8b08d259ba15ec6610dde2fa45f386d90aaa480c38f42a387260e7439d8bfe81330a2c1518b41180e305415e809917ed0af636c87090c821c7444d8649233220143fd83f90cd60af432583b9296e4404110826f08c212044d584190de61734b4244198c92265c536834f0d4a3e5c15885a718650af64cb866d270e2cec240897918650a8e37882bd0c8e1034297885b096e112c21086f10546155482042bd857a1bc420c82a396620a8c5fc42bd965e0a8c5f4428b85160b1415e86730d260d9c233864109fe1b6438e889b113216ec2ed85e70e763b5c59d801d2915179e8cc8d0d2202076caef45dbabe659ba2ddc4cf13d232b459d86f3194e266cb378469176513fe3398c8b1422335459d8ccf0fae226c27dd199091b57cc4424467989e31744dd8c77099e2cec3798c730fae226c44c9199133622142348ba2857b0af414542c58e2a3fac20686cd28510af61cd82c5057a190437884670db20d54465871b295e0ad4339869306ce28945d68b3b14da328c2e6966e88d3173453644678b3a19843498c84858b1bc42ed86f118820d54ac186610d263122145c28b058a2d6c4978b6508ce2d347f5852f096e572c36185730366368c4ee4467899e1b64320871d113622648cc84671702544444282b70b9a29b459644678c8224bc33685e5167629b45bd8b2d073a477a162c28b057a0a5e3788b4f06aa232cac18b230cc229b42f28b5485170b14145839b052e123432083f908d21b64233446984461c242348cd50d5e52dc3ed919c891b317463b86d9099e1bcc1a98601056e2e8c53685cd0bde22149a88c7289130ee4854428b85160e6e7f5840d0a5e12dcae586c30da215cc0d993171b4628944ee428b8516313c64583530c82464c5d98a6d0b9a17bcb378ca6858b19b48ff85e529da) (ReplayFast.packedGroup 6 0x2cfc0f5821d051630ea10ec071000a014404c821d0c9610741ab86690de2264c228829d0f7e55e461888a921d221441228c1f12da4634309860304ee515ca9a85d50935091632684a31fd6296cb3f86d11f3a42bc09b8754843b0d5c60984cf0cd21bc44c985870cee51cc0568a55183e154439e88a9114a43a489c85150c260a2c13b829d187507ae59f8c3f1826133c3788bf503d6192c10e85c1187508761ab829d0c761efcabc8e651862229c2e688191cb23dc41c38b9483d730fc59f866918260d5c5fa81e7183e104c4c9858703d650b49ae80bd077e1804115916a83d730fc59f866918260d5c5fa81e7183e1bc461d863b2af222a44289535090217a20f3c6f10aa243aa038c0510cf601c20acc67f29da05620ecc6e70489056633f92a503d626a2038c05100e200140ac87490f36057c29f81010ae249541a7900482bf12a425784ad0f360d9c20990532c7e0134a1889e50ad61c0438286c50dca170c1854159800a0144038879b0e9202fc44894c708ee104429f8c0f0ae501c60028051013201c40ac84ad0946057c29f84c707fe16148028dc3069e0e7c747415f800a01440ac84a9095e104c0af856f1a96422498b93371c65057e002805102b2026420984a9094612bc256807123aa057c92a834f03b24b1471989e5008e0cb20ecd30724aa4a2c0ec8193032a409c23f804d078a27940148705128e3ca20afc4a3095a15ac28694cd21124b7c94586cd1c5a057c1a74159800a014404c815903cd083e2f38b6c83cf083c0d991e900e2170410e85730a7e079c18289e50bea131a182c7010dca131a0f3c1e7098d087610785c1036647a4038850b13ba279486384c6841f47a403885c1135615e42bd853f0a16087418286f5041e27742fb84c6860b14fc536834f024a209422184411ede131a10ec50b23d20a04607903d287a02f40ca819113ca0c32107c4a7017250f431183051d19079e37291e90e064aac1d3943d13c90566028800502b206c40d9841323d201c42e081e70ae64c1c297820f24aa0d3c10e89b3277e0c7c109802300523ca40c2888c843b11d423b86170c4e020c130420fa3d2079c2b9852f036629b41a786fd0d864b140c392d9204e4e5a0f3c1b3082615b428589dd21124c5c99b81e682b301440ac800483b34b642e98a7082b31c5403885c10af6306c1cf815f069e0564033831f03b2087479741d98af6142c4d586ff26861b1496296a5041e3cba0acc57b242247a44ee81590df607620f3d4cd2112213c36881e72d49076679790fd05a9056603480b9287a4e5c90d90d3078a189c7b78023005207646ab40718422056403884a30a7e15dc33b94ed033e28a20acc159042319dca76819f135207a61de85eb2a2505662bd80710cee53b40cf89dd094e4e22038c67729da17a42548159135201c20acc1e90bda4bec108870480e317a425784a3095207a4209867729da27940cf852900e20ec4095815909d202f42379295111a213c3008521072113a620987150cee53b423f8199077e05a40b685d3059a13a20f4c67729da15ac51481e9109d17a6209867729da4e5c23a80bd077e0ef430081e9135217a20f4c5ed03d24bea300ca81111917a633b9397017253b40cf85c793ba15ea0cfc5ed26b504061b380bf289e0674080819e83d707ac2e344c78bd22e1c5bf8b6d098e1c4a2f4c5e70bd23464a618d131a361f6c428892a8bd3088c71486f126c5179e67b8ce919e61efc67743ff8bd20d4c1ff85e729850ffe2f4835319ee33cc63286f112760a7431d83ff2a0917a65c3927116d9179e3ee913f02c257742fe8c7c8bb705844b6409980a219ec04c419b825606c40cd409980a2001404c85c1895a47a4192c9ab0b3d0a2e33884a70c8e12b48f489ab26565862122c3250e0107364ee86fc813301440028099039a11cc61e8c150c72496444d88510b820a2c5a093a32a6a17342408a6d13562e5c1a782448b83305461e879b09fe2d045cb834f053a04547dd8ed9250604920e6c1cd18221b64ab586f12536307459e879b20a6531c701828a839b073432586ef0cb61704998889b1132224c8cc9067222220c4162835112ea3024a8882b50bcd170631c87210826073432586ef11362264449919920ce44441a895790b820a2c31594108b83192c4868b332a220ad469085db16660d3c0929551164109160929550839b1bc43cd865b039a091416241cd8b0e1c5420981cd135e0b0493e84db09b213a20e6c4130cb618e444d889310a2419c27f85c1069e1e6c32d957916662c8408a81cd1db211bc4d581248a471bc42a8846989ae1e32162c6f1106248c2080c281020226f20e6c6772a2611d42e684811fbd026602880050132148c23981cd051702fc1b3867f0e920a2c29f8dc308d24012145c3670826414ca63815f2c7e013425783e3069e50c44f28fed0ade23e20e6c52308e600441458a6d24aa057c0e68b85116233d20e6d2b30a0217341608639058a2d9486b810d0399177e4e5952a858b0b1414e865f0db2446a145c34f1b1e177c5c28d1719b22f8c1a986f3099e0a2a2efc6390bd22d945c08b2d099e1bcc2ef45e98c720d4c8c9895f0f29148e1aa8523017e19fc1b38d9b1fda3664234c34f0452493ca2088830dce0c7448890488133001402886770f36026423484ff8cee53b43738a6d24aa)))) (q (q (ReplayFast.packedGroup 6 0x58942988c0927c22fac92b8b8f03be4df4371800b0e220734a678286839b194cb1285310dc60732143cc1d0cb618ec08a8b35058a0a7445488a71d8e214440c824d2a6a4da477042818cb6079a04cc00d0cf60034028800505020a8c0028051001a0af404c9257050e4f8415f428782c21444a5a949d106e20d441d91990f8e1e7c8cd828717c62584596879b015e0d9c5ef81b10cb21bcc2dd42bf97461b8c2da42bd85460014028800d27c2495c04c851118ba1b8c15e85fd1076466ca6181cd16c9077e0ef95d885470014028800d24e202620e6d5c7039a02ba0efc4ad23d2288c0aec9ab0561026604c87ff02ba33d43228f89095a28b40ef415d82ba0a063228f89095a47a40efcd231356351a0aec7ff02ba02641aa8a092bf1057604c815d03bd09162d48b5c83bf32ec4f884ad064905762989089299a1b0c366815b0e523364503884f0de248345b086532c71026692b809882030a047e04099820208d4267809902021b8c15e8bcb02ba2dbc33f87110ca6571c0e6944708e6526a0aec35312350266378865b057a4f8437187110016194c0ae80992b8e511c0e6c0bf0ada15bc0ac8fb122de11da04cc6f10cb60d54504910f173a2c9445488a7115a18ec14e8dc72592214440c875b01321abca9a837b083e05d46dc415d82b648340ae867f293505764c38b248203495c38886e3057a14c44f88cbf176a196c37885a9130e2d740ad80bf2b8e002c2088415072e0d9c16686d3020a0682057c79b0201003697c800d00a200140ae80af180e30f460a84cf039a30842a78723106a20649f0937f17ee077c619873b07263b8492b8b9683bf0e7477091b2839b3054298943126ce42c43949185075e2fdc0b486e71866048cb538b96815f05740068051000a07349f081df1a62135c2a886f117f2300c5f382a3201e20d489f881911563b847d28b8b015e2cc20e6c305057e1b8c1228c1d061a30642f7897503aa1d5c0e6430da7c22fac1fc937f099e155437886dd073a0d3420c8b8f166a3b8440b8fa4860b30441508c08857f300c5fd82a18a62410a0aec00d00a2057400241df88020ff45f3415da7c205746038bf7182a12143ff8c210a9e1c8c41b87fb100a243c4bc836907260a84619415d83be0572150c3b91dce42f20efc65b14ea196c9f08f6d1152474c3fd853118122fac1fc848503be25e460c415d8cb64f845f3815d1dd62fea0aed3e117ce2fe42989431230a0ebc8718bfe801b4be4028800d000901c692a90db0a0254fa006d25700e2003411a815c844b1bc41aa82bf1eb907ae3068c7e82bb4f840ae81eb177e2f8c5d98bcb0ce60174a798bdf09f620da0f5c15d0dc61c3c15b81d1022a1b842da8cf518ce19cc02e8cf10552160c37993a92c3e1fca0e8d2b32d7e32fc6458cd90fce0584200867300ba20dc50c8cd5100a0d44331846282bb05740e8835510723d745e388a90ce601748cc848d178907469388ba682bb057426786f103a20d5425092fc83a30574150867306aa20e41548dbd1886510c9d485cd090235ec647415d82ba0d5441c8f5d197622a4339805d233236f4b4f8cb882bb49c463f400d80e207ac11a93e10dc60c14186800d12b62f2c0e8898b17bd003637192b3061a197413385b5144e319c31d83f9131633c41dc86f30dc20adc387948d0fb21e642c1811526221af43f98faf0f9a0e541138225050e5a4c0ae800c861b325c2da8bb2860b32fc6458a0d03a2262c66a41eb80e208d413393e1060a0d543788f6d03d620e44528b9d11463142182c3550de220e48888c7f174e0afe45188a4846b14c415e41eb8c760d54abd8225044e12141fc865b0de215547b68807115200fc3fd842903d6057415f8234857b1b8c25542a199262ebc1aa87e8843b416ca13838d1d9907ae7b688a910a220142aa86f1090a0da44198807076e0a8486280b083bf12147724071848a01c40ef8b5b16de2d94a798161106a20ec3e3879f23360a1c92b8b2c80e30914038821d27c20af418281eb296a19ac2678cf50c8a57ec1a982230e1e0adc37092db0fb61f64874948d10d633c2182c305189d0af66458cbf12ae20ec8cd94c3197d08769f08071048a087415e83590de2133c2aa8839066e0d647ae88a90dc60c34b3595f924ae250c5e18da308c10c3645391a50aaa1bc46318b9d11c60c742448c60857b08741ac82bd099e19f441c86e312362e9c92a8a6d0a0217342f7827b191d087618683590de2155441c833704390c361ac85db18fd01c69f08070843b495c5da4071848a25043718071043a2d345b78b65256652748929257116a2cb210ec1eb0c760a7418284850aea21cc34785cd0aea1fd411193e7072642f410e94b512f233aa10eccbf043a333a182cc97296a322a038c07103bf495c1aa81df06aa1bc47b68839114a2d744518b2483bf20e45a840719282088c1ac829d0e6e21cc92b81df106601c20efd2cb00e218ec0ef8c7f14122e9a145c15b053a0d4ca5f87db210643a43f190ef12aa0dda122c5310dc64a4c255421d8b02077a0f5c223189e319c0b084d70802153c273415fac2a54d204cc22306b24b32038c2bd1eda229489c907d12ae2d1c4f68b9c80a3014433d809900e201440028c3f03d61e6c325866118261d245fa86f102be307c2a8912e82bf057ca6341eb813201c461f800500a2) (ReplayFast.packedGroup 6 0x7c633b94ed06ba0b241088d21033e14fc75a40998cee53b40f484730e2e02645e58b2d17c605bc209951d258a08dc14e865f177e08e4361920b0c661b648109223049e446cb3c8bd8813319dca76809914e62dba04cc67729da0d741648d2114e60b1404c41ed91da067611982d106c23df433f8911059244a4441841113790606291897f06ba0b245128a730de22dac1ab95831975057636d85830c721c8444e879d1132134408a802d1306435c0be8181080a100c15d82b902820dc43a3815c82d70034378865b06ba1f0431c852302d62da459286db240a4cc444e879d113646642918b2511322464164954902b62d7431c86db0e36196c26781152a22435c0be818105721414277837102ba1ea42de87b10bae07820b5c65b06ae559cac186db1769057688d8ee90baa175c98a41598caa333c7b7907512c504961688361017e12d40ac81f1033a05ac88383bf1f4102668ac951325f6023c1de81ed02ce04b470d408faa264bec1df8fbc80f700349b5800d000a01ec047809906c204949098cb306c2057468d83050a9e135c63e900f106e4664233415d99662f940ae8c7d0cba153c20084d715060d8416888ed05924a747ab815b0a3a20dc41a883b19b651b40cd880510321e7c3708db91d9606041c98679012e346422783b9228505762a784d7201e20dc402836907660ee482d8d18824b0264006807b011e0494161928102b614445ed84d725220b0c940815b0e2e0872092c08f00f614445ed800d0132001409284d706c2057420086672c2e244c41b415d86c223b438b8683060a577c6de82a91f0e50a462681db0b9a020c3da900f21c220dc86485e0824b01ec047800d0132467c657865b225656aa04cc00d28f2023c03d800d000a02645c381251966585c41b883510324664402866b0a9e135c5f2870d0c92057425b8cdb1dc20e4c9c3873b1a32344c7fb83b9110a44042c7924304de021a0aeccb32c2e20d440c854f08022f9463e8cdb28da1b8415689530a023b5c6894125996608b45c38d1b053a2f942a7840109ae585c41b8835107620148cc885110321f1c3cf8cdb28da1b841568ee10a020e4c1ae90852242056c2e9817d1dbe0a5c1b78d192c460b9412382f122fe344a04cc07b011e003479b8a75045a0a445ac408f801a0574a3d8005001a01ec0ae830d06c2023cb0b913f113a20dc402854f080202642318dbd0bfe198c2f2906f17bd0266b0b913f113a20d440c883723320ce436d906f0c723514372926119b236e41c9894d27b21734196408f97661b6c0478cb10c724bc444c8893113a2064892879d013227a45d984d706c20b4447682c9253a3d5c690815b0336049464585171d96045433c84e5030205f428084ef012e068c484931d0af502665d986db225602620aec00d28f201ec1868325001a00140ae8bb32c2e44fc44e87d717b22584216415d8a7a023e047815d20dd023e324822d09ae224c44e91250f3a057404784b72242322c0ad811523be51440c0839307ee49a2047c893224a135c0478c4e82bb27a4320863d189e329c25b85ef186e1b941d3815c864b01ec186832517660ce68258be2864b14f4192432d910a345a192cb5b19624bc444c87c7103200542e686390db6135c645811523be13941c985011ee21c1465383150b260b92186c52300f50af60ad946a852f0ee414b407b801a01eca3c952d19ee2f6c15e82c906c223b45e487171a4204848c08cbc857b54b438b835d14c60b2467b8b6d06ae2f2469081212b7232f20bdc4b70c8e112a03dc00d28f201ec00680052a5a0af41ae82c92a92059c0ad8bcb0db628b465f92b30246496408a8899113a3b6477188190f8e1e7419c84e5030205f432a850103460dbc0bd8d211d92086c521857a858b33d42e68014857b2f2c1ae82c92a92059c15e8cbe80f7003403d800485470ee444d87eb113101ee03d952d1eda22943a9897d05463db203dc22d28c22e9c162841d0dd62d44182836100f6324a182c2a90ce6583203dc2d1138e27044e2822d0e1218e432d92f11136226444e88510f3a0b248ac9085253a46440ad8c910b0631fc0cd81152a2200ac0c0817d05760ae41bf80cd00f64b8a162c6f1174e1b6c94d8b5105a231fc15ec53f0246557210ed5ab0cc2087465542a3914a1d4c91a428782de08e20bdc09702f6499412f4285a66249b463141df86e23ba20cdd43903de091c83c828c8133135c26992071166313a006c00d0cf6014604c800d00a2066c00241cd8f36192a0cdc2870ca6077c92b93e10dc6002c38881cd299e0a8c1fe82bd033630f459e86f10aa245dcaf1419ba7c2194c9be81df050e073492b800b0e221b8ca6782a307fa0af426b96250a620afc4cb8b971682045414e830d050a0c14379864b0cee46c40cf949b03361d2a142c6e30ca658940ef81cd24ae002c38894cf022a0c3426b853126fa0b143798ec70c96091c11e8284861b06cc0d8856d0e021bf49838ec1063e26cc76284ef1d7d0c1608a8ec7049a0c12162d2570ca6002c38886e3299e07340ef96250a620b149be42858cee067ca1989ff29360a14a5d42c5822a3b1c12682c5060b04546a1851f1bfe51a408088350da60ad44c142c5836615b498342bf8de2154493942bd982a59a48c642a397ee2e245f4855123010a1e32996250a62308460484cf0ca6)) (q (ReplayFast.packedGroup 6 0xadc9388355066e4d3c3f1883f06f60de418a8319062e15942b1814301ae141c50d8a1f0ec1050e00586e30e220b142458c43168e268c1cb836721c9029e01581a9014e050c17241eb9fc615920a1c00b0e2206a40a19325046e1f2c67a81eb19b108de5b28b6f03d7150c1184143835225cc1188cbf19b2294c64540a78056002c388854b0352029c0a1932505224fbc1188b328287048c7b696491805048e45388a5103244e44368c092c2e2fe2053c6f1056e49c41aa833714121ce4a07934f19762d7445287e310e6196c11493252a3241f41bd81eb19721dec195402b835208dc29982bb0056155c60a8123014d00ae2ab8237057614cc00586530dc606a438881230056029e28181151d52384477a402b856e103466c87cb16ca08a4a5595e91916050c2a4848b2bd233541dc90c30cae28441b3802b02b605b405387d910060c2c19840a79422441416e96590da6333c1d282cc80570ee4206852b09b2136c16e880310ee117c2328603015a1a440538299289600aa16ec6d1099a0ee437991a5220a19d215dc6e30e6206a42a582bb0462152c00586531822196c9f79649166622a411494ab2bd20d9c402919917f2192c24583b9129e596488084650b9a30340ed80ad221a091c14642bb8a9606a4378840d0a660adc1aa8739269e22943f1907d06f2447c0ad852b02461334ab082dd1d525a3476e4237835208dc15d8c3d17ee12441928c14857708dc15b830d08260aecae3832d19b22e1443694a523390cb60d487cb09220c945b2430d83520c346588cd90a9208c2186c1a90aae38943e5830d0a92322c192c86d0a0654f2186c5571c4a08c42b28c5d19162d94422863b07f2197440288512c06117c43c85cd076648b2185c61308bd08de0d4854b046e08c45f482c5182108de2a581a90de20adc1aa85a9269e28243f1883f06f60de410383190aca158c06b85070616124411b95f505710c2e5028a010ec108de248848b046d0c160d486f1060a2e3c5c684d70a0647dc70c4305835249c41aa921917690bc62a582f10a0648642b18355107e26745c942f197760b145cd42e59ca23054118c86d0a0628820e0c1c1131a3bac11886610e9d0b162a58c2d2c910aee0d48bf718f631743e5886d0a062d3440c94c7108659ea11bcc4b188208dc62742b998ba0cdc5a242ad89163a8a02ec66d00b9048e2e9812309b6425a14bc35923d657f2148c54b0de20a5c26b91f7052220544368c10852f30742d48b6a848b091460442918de20adc2d4860d16d5070660e8bf303822cf2142d067224a16b45fb424f8ce21024388937f0016220c696419f894a3e6c338840926da45243db847d0be60e4c0cf80a90a7640a211cd5ab197908de08a86e11d6105163218144841f226440c886d197d07de37285f5074d07c627784f91e1907b631b859a83d3011c02691ee83770fcc287419f817a029a0cec81910da30546678cd50de6266a0c0c893224a44840ad80ba82d7135c933415d801a4db403d41598a621352090c67b013101ee04c867b00f50266008800500f600341ae82c30e2e34849508a250dce29b492a84ff04260fcc6f98c3880230044002807b001a04840ac835d059202643e09549144a05740ad85c102d50566002800d00f60044090868301320562090c1210b82346a090ca83013205745c3829d14e633dc26b835d059255240ad8d190e2e11cc69081210d0608b4842818109461954a368ec7280e0934aa28f9d21a650f40c89307141e4a1a0c0c29d0cb231f431d9469106e2144495868d1a2617344b1864f0b423dc20b5cb832b5a33ca0acc35d059228940ae86f102b105761ae82c92a92059c5318f7d0cfe3d5c4de8411049e43320acc35d059255240ad87c1059248a4092cb6d041e33bc14e83572af21b940ea88ad0eb60ddc18a830b03b607dc0dd96a30b9a4c62008c00500f61704008807b001a1c5c092815903da06020acc07b001a05ac38b81ec824b001403d800d013319dca768a73033d0046002809908e601ec00687170b820674002800d00f602642e08125002211cc38484510e2e08b40ac8be314f6345c36d923509ae160c37988991126474489282b505760ae41ae8d21224204840ad81dd116610142018c7b0e9a128c406926109323bca0acc00d045a14442399331113621440ac8b2d17be4e8c49585cd17b21b947b89121211e059c1c44159801a08b400284730e2e0d741648d21210a4484090815b02ce1b6c9988893224a144400884d703ba22cc1fb860b02b22e044968b650de604540ae8ee282b34cc444d88510c721c5c00a829d2a6a173424081e90c2e07c411b8cd51256056211bc11523be3b1c1c9821d849a55120f8cc77125631cc7b885a72416258a0f4c4730e2e4524884902108ea220c6398f9d210d04960f4812504660d847be87490cfe1f0414c8911050a33c444d86f30cb2466477485bb090226aa092c12503d329f411b4125824a2f2c596816f258a1f0432f829d177e0d4436c92592236227c2e6875b11a24d0a092c22d0e2e4bc444d885106ba0b245128a7322422dbc6788167002a24ac2e68ceb1ee20e244b14099800a01ec006867729da0494002807b043a02620cfc67729da07a41ae82c91a42067c9bc81f0846f29cc67a421d895a08463249386813301ec33b8473001a001404c85112292) (q (ReplayFast.packedGroup 6 0x155c310873f00160262122c01900ae047a109c6cf2736084c18742398afe357211bcd251ac508c60108017003e08bc55f420f87c6081621e8a3683d7020c74b41e9a89a5642064c0c904d9070633982ab261d025605e8094834f12b42b9419fa7ee0b520cec61f0e0d0396072896a8303116495b417d81be05f20a1cf6502863cf20bec46f024905762f18f6e828705dc715412587c61322008d2f90021048e7ff84f51e1d00ae2769506802300ac00881a9024604945f2819d02ba0494091817d172e00ac1a78be512be256c239818117c6364c3ca814283030574092812302fa2e5c015801117ca258423984a50ce206046ad90c1298e2efc05e8221165a1b641a9902f02b63a620c0cbe50352155c6e9818082bb00ac0088123024a2f940d48ba302ba00ac0088123024a2f945d1926d1126420c4e48bcb0e2a05f45cb834f12c211cc0d48557082657c40ad8169297e2cb43cd89bd112250a4b0283bb033d05f60158011024604945f281a902fa06765d98549030105f601580110352048c0928be502fa060690b8bbe82fb2f942ab8dd30f8212ec1a88361177e2f8c5969259053a45720aecbb30a922252092c02b0022048c0be81250a8633dc1079234824b00ac008812302fa06a40ae8231024a08b465f8181246904960158011024605f42ab834f024a25cc2a18e5119ee48d4449908325b62dbc0d3834f08e6364c9924183890222420bed52d005600440c1854902fa48d444c881910da224c841812303520d3c645819d0382305496d90b88383104c38a84730aae531c82983e32852067e9f88f6a833b1c542398c1525b64c945b2417d824600ac008815d0a9232cc541871508e606a42ab8cdb28da49e4436881f0f3e05f40ad92c50d86533c539834f1d423844768415d824600ac00881a90462336a091c02b0022048c0ae85571ba606a40ce8523242e2ed20cec6f100560044091815d0aae374c5e484d723ee20fc5de962c830754b4092c02b069e4022091c02b0022152c015801102ba048c2ab8536824700ac008854b02ba048c0158011024a155c0cf81a904621bc411691210512067429192350db6224c94d8182833b056c79b8238824b00ac32a841d02ba048c11687170de2067420790cb12fe1cd44528753246a25fc378822d06ba0b24890815b2b560494679419d805600442ab81a902ba048c11693af1ef244840b38187030a4e4c7448f1f1df634dc3c491bf0142392c129957105b50576a96812380560d3c008854b201100ae015815c822b01546d3402ba6da00ac0e081eb0246045401581c117461c449bf805d17be2efc94484cf033a2ecc2a48879104e029a0cec473082619c48b590211106513402985cd22c904560e08123005619142ab871120864dfc02e881108e606a40ce8c1517ee265c325811510da206c40f88050f3e21e40be8c0702b620848b5419d833a08142a48236833b0adc23984130ce207a4511916b11064ea41d88221045608bca26888d0c0217340ad852107220cc41d987db0fb2466440c819d10da1acc66a968516c908de11b886d0a062054841880f25b6029c5c0423798ba33545b2887923464b6a102c2b70e1e2d6c64582051959074626796ba8383048c0158557052207045cb8bcb1ba6135c0b085171076466ca5f817f16590706015812305221a0c12781c082ff19cc92582a902fd07064b992b303520b9411882b7197e07440b0823706a62862091d36d024600ac12281c1050a1bc42a58739115a1d6c45587590c8a06a447892190aca19c45cd84831749070612281c085231ef4015428586ae0d545904245824600ac2ab87bd1ba600ac09187bd060907ae2ab876c824700ac0f581230aae0cd43b6423d88264d7c33887c103d21b3419d863283d7152c091802b0aae07ac3b641c1838200aa0f5c02b024607040d4855726fe002c11e86f10462091414281ea847b348c8b58413045608bc11e8f7903d222347ea930503120db2142cc6f1ed9091615c8be883d72fe42d48b4e8383155c4084183a7a22d42091d36d024600ac2ab87bd049e1eb20bfc6450866410a091c6f1005606a40bf851109ae49c48fb883f0aca12041be81a904621bc491b824f024505fe0d482310de200ac0bf87bd048905fe005956518120d541b3901e81af12440f5409786c20bda015d36d0352155c388800b0056025c6e980d717c62e5c5e58a5302c2222c5d980bb108220ec2b2919b0922530c5d18143a64a2cb206bc5571ba60c1204bc02b0016194c0d4809717c6035c5d1863b09224a242b48845100a2144a9a8b2d045252ac4c58bb310f22f7a06bcb9717c6002c0d487110a662efc06b8bb3264a53348448b2d0da2197c14540d78a0615242b18843109646943ad80a717be57a459683532c69029e37989a4812f06a4178800b0ca6025c1ab835516422e4c11494ab171a0ab45c540978a66152c37881a90e72486445288ab115a1e5c3ac875b0aca158c1bd83790902035c2838207251e025c0bf8183127a449a015c1a90056029c0a181c11ca230f45fb82850922462a0e0c1a90382150c44582311082159466c849118b907060d48c6719ea12441928cbe8287029c015855703521bc42a581430522135c8fb883f0aca096c15d81c117e50aee2a5865b27de0b148c68999165d0a4660e82c517d5050e2a581a90de2) (ReplayFast.packedGroup 6 0x2b945798b1f24aa29cc557822515850b76142826d04622bfc2978b1f0af612b458d84af0952382432d8ad515e612044f287010e0a1b942e68b110d1621247d642918de60baa136c57b052212f425f826d24aa27945398705069e1a6c79742d795b22b1cb378ade84db15ec1368291846215ec2ab82910a5e128c04c8afd15d22c0456d82ab8c721b6430742918af60a1416b853f05222b4c57886f10556226c449919920ce55e47b682dd152e2b8c2e690532cde0ecc58787a90bc62c52148c31909024954148889b10a257ac2e687050dfa4e54372954314e60c941a7955485af0a1438482310af6120456b8b01163a2bd436c833b1312226454d82d706ce2b1457a84cf063e523492a8b19291e0d3c9ec95432aa90b5e1b082d6846315ec288826d06d208c458f857b1636196c28882e5233e128c57242318a2215ec118826d896e14fa118c3690a2215ec29f84a31ece107c1368a750461107e57a8b1d142a2b9a118d56b15b1002e005823081cb002c0724039801600e20e4c00b039110660059034882f002c7964415801649f2208c00b28cd100e005888287ff002ca4d42e780160b9a1e5c00b1e990f1600584388477002c11d42fb80160bea1e1c00b0d910e7e005839e877f002cb5943bd8016589a1ddc00b2ac902460058090876f002c86143b180164c921d7c00b29550e9e00593ea874b002c235427f801609fa083c00b020d0e5e0059358872b002c86c439180161a621c4c00b264d03f600580fc870f002c88a437b801643321bcc00b0c650db631c95ea86d315ec1b484b30972076400843698a2214fa1afd2591126419cb2081710e923db456d430b863a0c2a19dd5bd16390aee2e682ba8673191c9c3432d80161c5c992432b86ae0d54543432595e2071455b431f856e495455843198c72190456942f185e22b4a155d26d05550c5ea4183ae861b008c014841711190c2e160830e860b009401e42f1919e234c559879515110bb60b086b085d32a5c9ec8b1480f7155c03d42e595fe3bac56a42ddaa0a2ab44658a7315810b6e00582ec858b4464a4a42bb83b65a8a04ac413012a2232155d33115a50a5e005908e852356f497882898db22a8a136c65b0cce2b8a130ca87150a232c54c42598f2a2ad20b5c55102d508f63348296829b0d9c0a642398e2e08f20bbc17725a508de0628f3881b7197c06d421f88624cd2109d11317e245c20dfc03f1ec106f63048606829b08a41af40db86a643ba061c6dd146501a637985b8807731546af8c5680170534005803b0ae2036a01dc06900760532034c0690016352c0a64069829a030c02c800b00d2188430c85970d463ddc47d414d818601340248d4881b7030c08a800a8187053400580db1a96030a06dcd530016030c07490928187053406d80c300161b042b681bf037a242c37f41bd8186036c005856d0c5618640de41bf80162e6430c800b0c5606f697b826081b71b0406d8700829b030c6c440db8d821bf4310873f0c52002c23c8a2f08ea1b0403482590299030e00580c31a96036a061c6c1037e1bfc0df80db0076030c005856d0b2e4bdc0de41bf81b6002c31085850c32161c48586a32a5606fc6e0403b80d2188439f803a837f002c2b68e6881b7495406d40dd87de15ac986400b8016364201dcc1b0c521b3429282128017370436080dd0016087c6e486fe8017002c36080dd0dfd002e01d80dd07e6087c3db83930c5218641268449037e002c3db83930c521864126964c837f35dc01d80690f6e161428681bf0561087e91d80dd8076055c06e82158ad60fbc28741bd8c56186412f40dd80761bec06180690f6e0e4c31086290b0a18642c3858b0b121a7406e81bd181e08545868b0f130a35fca2a87af049a4ffc2248c471b6508563db87631ae5037601d86fb0c42186434e80c302ae01a43db83930b0a161c2c486c10a161cfc6078c1b08e6371410a8d7f01ba39f44178ade842b155457141bd8df6030c03487b7072616144178b02829b3d9c6e2403b9aa6354401d40c38f6e0e4c36686c70b0a1b0410b82e9037900ee6e0803b0186087c36086fd1b920532061d3a1007601a43db839301862baa109cf671b7d06fe47788e1073a23520a6c31f063a27e206dca632d6901a60df826d00d2053406d4069842606fc6a58068842706fc034826d271a188436785850c32161c36086a300220a242ef86fe837f01a40df815101b60fbc10941bf81b606fc11c88f327ee36220dfc06904da036c1f781bf1eaa08dc367825305ea00420dfc26d0c4208540df873f057211ca10ac26d043e036e0088a6d00d2036c0a883f3042709b4287410b843254aa06dc0690df6188436785850c32161c00889cb05ea54ac10a86a280d30a2474580691906084a034c6cf0522042c526810b0522161c2c482bb00d2036c07490bf078606146a4410b9aa61b3c36086cd2a420aac148826d0f6e0e4c31086290c320aec02a80db01d248bc85f85391c3a1eb40858744857709b498242ab852209b436095710e010a4614882ab046e36dc6dd8dbf09e63532155c2ab037e188439f847304da0ae62a58004855709b410f93a100090a4613686cd0d9e1b04a9083cb001614ea144c31d0021087e0058eba807715ec2c286190b0e1b0437e870113f6372410f9141105a12fc7ed803b1a910a162ab809884db))))) (q (q (q (ReplayFast.packedGroup 6 0x105414b8e4d1e5d05ee05093e1096e006c2fd85c701c6583433786731a5a14bc057807b00e9006e05085f90bf6006c4d4403d8f5635b426f903e803700f4b0680a10bde12dc00e801b0ada4f04a2d401b8032005c00d801d096e00f40ce80e1014217bc9f0925502f6144c37b81bf0a5e22241a784dd052d06fe0508057007a583407084b7223a516a01ec0a10bf217ec2f784b70672191c9f08557037e275c024801d00363e6c0fb86fb0ada4f04188803d1f065a04222835105920fdc02888ff120e23947b3906d11c107de0508695096e080420c83c50ae506fe05085f90bf61bd437b89a902f701240258f28814312dc32395cf26aa02840bd8445037e016c00e83ad04921b949e541bfab9e12dc9aa80a102f6038c15789dd0ae5028618f87050142015c0a981e6814312dc29786470d3a19ccb0c917527c2155c05081be831f241c470956b11c90286ae7831f096e1c1429786470d3a19cc31393552c3245d419c93e1083a08042ab857b00f63d9c19082b103ee09341fa8263088251546b78a6d0602428c167818f01423a04722903f046d063e72b8def1e2e063c78c42cf9dda3794778818f1ca5028669b878909ea46fc73d80a11c7d09367b38f9d079236a42248027071a093408f90f9043a1c14a5482cf031a3fc476a8f0f1a663ffa167c1a105f61c941a98fe884c707dc190821d07ea11041d18263030a062416f82cf06250b7e7b382df1fee2b9c5808b13231e2b1216fc357203d098e10e8705062a29b4890834f0dfa098c39281c306a60b7c5518ab12ad62a92190c04b009a0c8218fc56d2c3212dc19c90230a5e45d49f08557063e02bc0258099064323d47b385b6863f586425b91750a5e4f842ab86470d3a19cc0dfc09900eb087458f8ae515fe4afc1cd403f80ea00fc066802f037e03d206ec39101b90c660f3857685870b0cab742f386ce24da178c39f21a90bae536926b24aa17e499742e986920042047d513009a023a16bc2d300210afe83e87530fc246720ddc2c124aa29b469081ba8547160c37985a31109087610e8a990546224c35342a3950e4be454d81111522098683390830a96599a10ec21d151e0984151941d15110a8e97c8a9b02222a4413086f1150e0d542a58739114e2064160933b069a2a3426790dd0f862a4a130ca8525f22a6c5438a8d26760d544fb421d950e4be454d835502222a444648829103a151c99d84d70de21ce4452888103be2a32088c8bf0e4e2a1c99d92f915361bc4130968f06aa559c3739561152e08745478111152a0c741da4111917e2a1c1aa933b0e36452c3028641114a2a2483e8110843b22fc10e8a9b2ad62a3210ec6b5056a1aec45f933b06d619ec8d38d8715162a5454b854f054656f20efc5432455072637888310aa2135c7cf416b901205aa0e2c22f238d044e9cb84770cee303a076c79b017e4dba057c71901da079c03d92f90ad614042ab80af059229cc1ae853f0422107431c81c502e2197c14e81c916022bd426786d90676446c44d8899112617344288819224a29b4a9a84e109ca53e455883dd07262b9c08986bf0caa0cf410e8f5a83930afc1ab8551203d0716164871900f64be494e874913e6056c7b390230ba24cc482388931ab24494833924914ce2c02057c71901da079c03d92f90a1a142c0e48211015e0b5c192956b038a2ae2057c367015e3d9c17941c98e3203b40f3807b25f21434285856b0a02155c38a852f073e0ba40ef93311126419c16b81c92c8d0b5e48082ea83934cc444f875b1132206444d885121d20bc419281c90db258ba0e4c65b0e2a1c6416b81c91db23ff47b582610926123c09c8357053a09e49d180f504160dda16bc7150e320d3c74782c1063a29b420a80891d4e173429080950aaa0b5a0efc367298e077c179cf79203e0dc41528fd483bf0bcc56b8ae70cba121480b81df1ee50bce32d914f0de21672174c31915822bc458e8ad323ae0d548de86d9161e1c6c17442eb95362b14172c9050f290afe1af8ae884232c74578956b15f903b607681e70ad60842076c1e70a161434158871903ce01ec7c1850d0ad61a9475586fb1a8e12c415f80ed14e614fa15fc52f057d03b60f3856b0a161434352837d0df61a940ce82010e320e5432480ed1e5e0d3c0448947254103b6797834f01120b044a38ea7061e065c07642dd8ce23f2215fcf671d5d09b6324837a844b406480984df1dbd07c62a7896483cf4be4043c08703e214c41368b0115d24db455c9255128a2a92043d2f904da07c429a853105ba021c1128a650dc6017415f84d105ca1bf438085f906420d542d787270cd2079c563940115a10b9602e8ab50c961bc43339373077226041a88357015a3e1c39342bf956e2b64577835500d1089656b8af514ca1b8c7b38224810f021c16e826d03e214d492a82eb057e2acc4a28a9e857f0b9437082bf158215443788355056e06f2175caf115920a1632d8eea810f07c429a826d15ae2c7431d8af505ba2b1429886e3063e495455882850dfa1c042f185f51632279432c915b15ce160c3868f670de6184404342e5857e2ab20dec4d1037a43aa16ed36d03e10a161fe86fd0b9a2bd46e88b13073a0bcc2bd426da4aa0042118c6e9122d089676b80091625067e0cf837483e34be4112412388a607c40914225846209b41428aff05ba) (ReplayFast.packedGroup 6 0x1ddc3c58067009e3c1a035cd2b1c41019e033802f00d60c04138406b8612019e056806706ce0a32033cfa9005e3d6c4a587770f6607ec7c2821d02b600bc7ad801120be0bbc7dd404f82664ae2017c02f1fa901160088b1c805f00bc7e780e11e0e02e427c8fcb07ca055201bc4f91f9500be070817a804702e4033806b036a0a8c0178fcf00463cd40c981f71e0d00be05c9308804700dc0178023008a10f47e94045806a00fe0f08fcc806b02e4002402f804610740ad824d062a388403b802f037e3d6c181813f083603fc3b5878f04e2065c7838fd501ee150c0b2402f806e399c1838e210046107401a824d03f2019c03780b9027e05dc07f84eb08a2121c7e681250c8e16541e3402382b600d412681f900ce01bc05c8d81009e0c1c73381bf1eb604fc0638023098606042288e2106064eac7ea802f22a21ddc3ba855b0d963f4c7e7839f0089008e7ad80c7027e056c0fc806b00ce01bc7e680cf007e02ac011801f08a24adc3bb86cb0062047c763403f9eb63884181803e804702ac01183c083033e0451b846d077d033e1ea81c0809f01ac03380b9009e06d47ad404f806a02e44928fcd049a07e4035806700b20784041815b1cb604fc05c89251c42033c0178fcd01fe06bc47384230f4a03d44e18fc7091e3f5c1d585f1160d01166b48ec71f8e03cc0274035806a00de0df8f5a806b09cc79a80351f96093418a81f900d6019c02c806f034607947108e5b052a399c01b8fcd079e2eac1318f06806f01bc02c806700d607e41268fcb006a09cc79a81e51c42396c066802f008a02e42658fd5040a3f5c10c85f11f0a00dc1e883cd1f9e54ec7e34037819a00bc09f8d8101ea1d942ad87851f9e00dc0c04205808a07e4035806f017208142878fce852b0334017813f01720abc7e684c3052a11441cc8fd6855f0f3c01f42958172351c26541e59fa601bc05c8d8100163f34002855f03c909ce13982951f950a8e126831504e109ce126831501c2064c1384263832e09c201acfd3006a3d6c0708f071f9602e427a81e5a6123f3a01ac0351c4210747e58045049a07e403580b9027e03340f28fcd08763f1c1e687cf09d63cd496f93092c450796066802f1f9601141e782731eb207862ae8fd4806b10747e58045049a07e421e84411f9a3f1c1ea803505463d6c09f80d503c2098c3a88f8508a2115c3d88219041a10847d48ead04ce0792151cfcb01c20a5678384f91fa909ce7e584551fa907867e58381006a0f54022824d03f201ac033806f027e035427187510fde1ec4a818fd71c2a3ea40dc826308a2115c210826703c1098e02283d5006a07e43e7806b00de02e47ac850f2ca507860fc81e0849b3ee4033805900de2792102c14107be156c07a41bf817239a20c0c39f1d8d051e1f783e31f9e13bc7e540e18172062c7338147036a03e476381851e6a03cc7ea80b901c203a471087411f9a0604b5885111fa6107429c40f981f24c6a0c0c18b1cce3a7403e845902371de405940e799063b1a05ccfd301ce3c1c08d8fcf0ada15ac7e68c831d8e06047338197032239fc2ab8f5b01aa3cd40798139035e1e8c8df81bf0f4e1fb43d0878f1faa1d0c05c8f66837f15ac7e6856d1eb6039c7838049061a116c297948b11f902e67df8f351eb63f3406a84512b3202f405c821d037e388403b835302c506fe04193bb083a4e7c7e341819eb63f540738f070aae05e479a819325f206040cec00d01323d7c008418181ce3c1c0c9818104e105e609c81751015046e0738f07009214040f3856f1faa13bc7e58c8301ce3c1c0c28f351f9a0f6c7ea81470a023b1c018813d01e605e471080e103160c1c7338e9d08b24adc3bb87830d9607e408d83e12c4604620bcc03101ce3c1c0c28f351faa3f340a380cf02f206cc0c583071cce116495b93ad0eee3f1c36581f907c1046e763811b006204f47dc8fbb04a63d0c36540e79fa6039c7e6856b0339039e10280e7037e3f4c12281e6840b039c95186e71b0203f46cf40e7837e3d6c06a81330aae3b1c0738e41024f3da40d740e79d8e06fc7ad80d50aae08147e78daf037e3f4c7ea8f5b0aae3cd427c8fcb024e020c06c8195088214d47df8fc706de3ee40ab8d4103f201ec0734127837e3f547ad80d50266155c7338459024e0a540d74127837e049c2ab8fbb23760032102c1bf090216920fbc4f31fa907069da8fc6837f3f4c2b6819d9faa13cc7e7418f81aa031c7e6800f1ccd060617f830103223efc7d48e67051a09cc10e400b88e2460c10286490015046e0708ec7031e3cd40798fd31faa55c42b7856d1f9a3f3c008813d05a6067408d84f30efe3c1c8e1818b1cce3a740c0419dac464eec2208023062d063e7e98fd52ae215b40c28fcf02f713cc78340a182c2256446486b30d7644fca0d86130c160cca040c35516f901d625f808080cb17bc39d86e500363b5ca458da3003a10ba00dc0a10bf217ec2f784b70672191c9f0801b02f63e0c4d485c70af6483c032807b088e02bc0e087c900e905ee00d80a10bf217bc25b864708164f842978f8300f6063c47f401b803612dc2bd817b1f36012c00e8049014217bc2e684b706724f8437d8c8d061e5a0415a82c91db601ec47f88f511de238446d86d7054505ee05084b7003617ec2e3857b0dea038cb0685ef04021bec0bd945b1206)) (q (ReplayFast.packedGroup 6 0x441a69006845f17341178c57046231642e78c551cb207ea118c22f041e08c462d8237a6fe0d340fd423186aa00ea117c5cd045e3dec5368b9a845f4bb45a242278c7a46f43498b44841f083c45283552296506462b420f86aa083c62d88eb282a2e6a107c1fb0462315c1aa914b114a41f41aa87110dce0d3472c91cd12660f2c1109562840b0d3449941fb80222b220fcc1fb040a089c65f820f03f22ed2113cf8303f608dc65e4205840a4be465f42058e66155c11381fb83f60d3410241fb847a08bc6048719048a32fc10781fb176909167c1822f181232ec31c8237197e46f45ae820f176a0c74179423da11632f211bc22f181227ac4f78cbb0f2a42945ae422fa2662ba41a38010844f0264574420f85a608120fdc1fb0aae07e20fdc327001a2ba20fcc0050a762ba40fc8c0906860d1c9098189235507e60fc889320ce420c0fd420580222ba20fdc2b92ccd07e665e87d7196e48d49988bb5282a32ea0fbc5cd25da08720f3c6692cc506b615b823c8283153439a88ab0eb2122c2b295d50282229483e88a910a2201415b92a9035a503c3098227028e580c403845f01620a7c81c40df853a003a00bc01701bd079600b8318838b005c0e241e1802e18c2043c017010d02be00b80ae83b3005c0f34095802e02520e0c017058d06fe00b81d8836b005c30041a3802e0a1a0a7c017029d022e00b808a833f005c8e44191802e0ac20c7c0170549018600b80608303005c59d417d802e16aa0bdc0170b3d05e600b885c82ef005c6a34175802e213a0b9c0170599057e00b8a8082af005c5284149802e28fa08ac017147102e600b82648127005c049405b802e0e3a02cc01713c9015e00b89dc80ab005c4e9404d802e21ba025c017112d012600b89cc808f005c4464035833e401200bc017006a004201ed0650e69007631f80b8803322a47ae4017822a23fc02b8055002e06d400c81891cea239401e918511de013400e804900b623841d6804711aa0e748198f1309f24092023c01700aa015c08a88ff27c206d201ec01700aa015c0da811511fe013400e804700b615bc2b6853508ee238412283a911b6153c01e401780320d9c10e836b120e0524466811511fe015c02a804d0096012402c805b02ae23ec8ff88f50dde005c1878fe1056a0b042e685ef233a0e0c47787db0fb20cdc8cc899b09ee5a1200bc01902ae23ec08a88ff20861b8c0a48711002e011c02482f9077a06620abc149119a00641b3821d04460dac483866906a2012c024829d0fca0ddc18a830f056a1bc4964414986ba006201ac04b00920c2a00cc149022a23fc02b80550032005ca2781b5226a05cc298815711f6589401a8d8d1181055e08a88ff00ae0154a2781b50032052400b9135054205ca0a4c11511fe1b8c8918296822b045447d8149006a08720a4c15702b6057c466816f11ca045447d86390292241c02584b511b6154c4b288e082bf045447d86390292241c02b805500b2016c8de9585052623020abc149120e045447d865b0c72015c02a804b008e012402c805b28d623341aa91bd11820d9ca508293051a0c5452c411582be04540a4890711d2011c02481570332513c47a815b06a21bbc33092c3221e2394452816f20fa1d4c44388cc82bf0134023886311b6012c024815711ea057c466835d05920c4a0afc149120e1bbc33383551abe443c47788a511d6231c72c85cd129d055e026804b0cda172a0a4c1491f0623ea0a4c035214a230201ac68300aa0164133829d0069051e32e95ee81ff15147e140fda42e455c0d4810881cf1954115837881bf1b9c11780df038903860d4915d2661037e07e8a3c81af18ec248815f25b5033e370950e80df18ec03740b989a20ff48db406f8cbe0a7406b406b8fb622a495d404f840e082c3464043ab8e00fe4289535043900de32285ef1dae169c7aa8fe0806b0acc007402f808644b2011c06f0edd003e0bb802f1eb600d401f802f009e399c011800f02ae09c40358f07009e399c0178f5b0172065479a8fd51fa600dc492841d087a388420d80cf0edd00de03580371e0d023606f892502fa11bc323808c80d7039c7ea802f1eb602e403580e1028e3f3a070c02f1eb6008c0a5818e80d701ac0278e6703223cd40178f5b02ea04e47ea8197004606bc138855b0aba05247e7800f1f9901ae0178f5b027204340278e671faa064479a87a30f024bac0358fcf2c46156c7e984ef1f964ed420e844101fe3882035c04f1cce00bc7ad8fd5004602e40a5800f01c1013e7ea80b9000a013c79a802f1eb63f4c035855d1f9a4fdc7108549046d05de7ea802f1eb63f3c05c81478ab60012070cfcd0aba0012035c02f1eb602e40d4800480cf01bc3c8404f805e013c0ad80ad0331013e641804f1e0e3b1c0178f5b0272056c73f80c70172019c95b91c30f423f540d781790ab63f347e7814700d5019e0178f5b1d8e04e40ad8e7f009e3c1c06380b900ce06bc7ea817908ba156c7e68fcb1f9e0f8c035c14b0a1d019e0178ec70f4646fc2288f5b01723f540bc845d1f9a3f2c7e9820f00d5013e0178f5b00ce1e843c3804e80cf3b1c079802f1eb604e40ad8e7f00ce01f406381af019e1ddc3c880b302c6059407087890f024bac8ec94da824b46a496d40e1805e013c7ad40cf805e3d6c037c78b009d019e0178f5b1296) (q (ReplayFast.packedGroup 6 0xe74612876709e208ba0a1c137109a050c92380e68187030c26880e6818704dc15b86df0b021c340af80c30ecd057e09b884d0286491c57a95d723521ada0a1c7c5056e3174b498ad6818704dc84186b715ae04dc84186b715ea309427880c2821f039c087814180222b5a087c4d1026e1b7c2c0870d07fa0e744a8862f1f5a09ec85d884d10aa449440e946f12a63b8403b810f02821e4c2788d6b02c505060688771013904de0088ab0826b13441ce8953027a1382097c6450d390406641926a81cf004457a406d837e01b40cf4051a5f22d040288b3702022cf4b2488ab0eb208740d4854b01cd04060288b37043a040459f81a925f22d042a5805d0c96461c455875901cf039c2b14101843a004497c8b4100a22cdc1718b3d020204bc59941018fae0402097c54b0de2226444991a520ce33448c383b31e55014697c855700a20872080d4151671039e2818b32819f4f84060c231083a00e400b80c105ee039c34180cf1cba196c53388a522720d5402740e7883a005c06082310d06033c72e901e819f495c32987110a66103411e869f2862033c0b6815f02e6066a060d25700221a0c20e801724ae194c38880c10a661cbc1b380cf881a44dca18817502d2071407386812866094c0e7844d212a24d2060c41d002e00e492b936d06a2001472e965d114a44e483e804f018209b41b3821c8183196c06088dd15462b640d281410d663f0a060c4d10e46145455086132551013e55c8ab50e462ada01cc01704622b9c37193e1000a122c57a850310c241ac5804017846e005c027803915621c441d88a9b0cbe0a74060834b158a4b6c1a982230fb643a488181db019e2c6433b9131287e18dc58940cf8e220ec454d834b158a4b6c3ec82b70e1e033c57a40c18dc6013c01c8ab10e224f8400286530e622bd458084d10e1a030458c86e107622a6c20481010c4e43e456292db056e5aea080c38704ae2b12060c3b115360a7486586770a8608841168ac525b60d4c3ed87dd226244fc06040398e220ec40278a9b0cbe102434186e7069a0b04935839f063a494c20a8af52a0a0e5c88581c30b9a240c73c8b130cee1b7401c848103d9013e341871107624f84002865300221b9c949834d058249ac299839f127e0c7492984152a0a0e241cb835d22164a0c73c90cb0202090c0a18e1f0a06089a00bd36d046e1b8c32d84090e220ec43418653009e00441699293069a0b0418e926b24a61054299910b05e2320c1c483970386541409792831cf2173448190cb0cee005c12183ff00720dfc0a18e231c3e1204103831b0fa21fbc09a83d7074209a436e81ec826b3c2409a8f3a809f196c2048711076208741ab829d049a013c2999089299a05d4368822b01ce0a2c457864b0f7e1d5409b8abc809f1c441d8821d27c200142288245043a0d5c14e86e304c622ec02788ad0a021d6c4688702848b2a9455c8df10359013e1ab88c90a8e22ec89f8759103a158445488a50ac6125c24a90e910a241f40d5829d0cb609e483481a509a2091428a94d90c26180c2028277009e35520d2c1a51545098e10e829d06ae173413185e304ca22a44528851227241f48f0860304da151c28a84d1023909b655287d51571099645d914b15f5098e13188bb154a2be47ba8ab884c70a7445488a510a241f48f0863715521f5455e424da7c21c441d8821d0dc6196c341865325260d34160831d24d614cc88582f10e06320c1cb830f1cf2076c86582211be209d4873965c848b1aa435786e125922a7211ed5b50e5908de11b925700222a7a11bd36d046e0b5c55983551412038211bcad70463495c008422f8dba53142704227853a2d92102d1a5014d07ee1948eb2836f155c0db854319e906963ea8ab681c302845f480e126da316a050d2f918ba02845a2835700760a740708c5b0cb61a0c117824504461a349f1823118aa178c62b914b2d4622940ed89fd20fa4aa45cd40a181c2316c01d92f918ba1a0c0d280a10c0a4f8c62a822903f62fa41aa82310bc6315c8a588a520fa4aa41028b9a834b038462d803b25f2317412282268143069445280e118b600ec97c8c5d03f62fa41aa822f2bd6194c114823d000a122c62083af03f2151c0508ac883f703840fd8c5a834b038462d81a5044f2fa40fdc8bd03f5069601d92f918ba196c1aa914b07f6315a070c1fb15924be462e81a517d21c6401d852303f20b0c5a2829d06ae038404c420f802237c201dcc591f06083c1268b4518ba08dc62b86650dde0d5c62d910f114a1d4c1138b9b034a2fa446f803a846f08dc62c424d83f609945f4824d18b60694131424d849a31641b390430a6206ea132c2c3049b0994126826503f231649c2852318b509960fc8be9214a31741aa88391591098e8528c5c849b0d8c62e4227a46a316a107cc59041e3e0c62e420f80ba316c8ff93b50e76315431e86d70d262d14107800506ae1bc42a5923c841f083c5f491ff0bca19b4324826d1f124e1c1c584bd0781083e02e8c5b034b0d5412688a52296315c0d28c59041e089c62a41a586aa0934452914b18ae21d4117865b0c724e8c45c81a5168909361aa875311d61f5c5cd8c55282a4cc462c42458cb60d5443990671c1d08f6329907d227258942988ac905da07e2118cc590cb6194c11896250a622b2466581f8846308bc0028ac90a96) (ReplayFast.packedGroup 6 0x4be403780b707f21974092863b083a1a0c34591470b9a155471c845f162e0ecc09a85c903e605d203fc06f016e2bcc08788a910a2155403f8c010439022e0459146828301bc0928141016d01fe05b83f90cba049445488a5100a21443a9845f06da451c1d985cd00fd050631d8b1f15ea595c8a381411626226c2e687fb2b863dc209ac135209d050631d82c5228d02c69768aaa80df01bc8e9407fa3c63562037c125083a1a0c97c813500de14c47b3904e80df001405b8549000a4be405b83f90cba049431d806f00fe043c45487fb100a07ec215407f843a00141fc865d0c7624040a087f50ff61ff489290831002211443e8eb3067e15943458147018e06ac104837125e608a43bb894b0162146403f8b01065e2b141b0834b0681050631d93e70286050458941438c764f9c1c983f90856001432e90bd0b9a580c439880103f501be97c80050d06107409a8653016e0fe432e81250c76099c600806f10ea21cc3fb906710024f9c0878eb307260504589953702ba1f4cb3a8fb31b6209bca594141873a2bd209ac4c11bc2021a05bc0b702234be457340b7824a18ec32d810f1152214405b811115c102de092863b0cb602dc572810f1152214434585cd0d220a64a9a821d0ff6194c371960115be42641c9813506962ad41aa80b715ca049408788a90ff618ec4289535043a196c34882990d16173437186532c022b7c84c8393026a0d2c55a8e591542229483e92a90c263b9209ac653084e494205bd2f9016e2b9a092c485026a2b9c09288d911ae42949b58259043904de04592f0826b121405b8125890a2b9497c8ae7024a495c5504125890a2b949b68ab501bb251456c40b78116451c56c408b91261d4c83380b680930d9c133810f1152214432d867f017e022c11495e1267e0a6415381ef0092571c06e8355024a38240c18690824b366c1d840dd95722b0cab58ab68093196c30e862d07ee10240248411025a03748c68ab881bb1bc408788a50ea641f432d8355034203740ad8551110e261c57f92571549037673883291c69022e3cd83670d06104c51d9431298e414c1f184130e2a02fc33f82292bc20edc04580dd261a06c40ec410f8cb6590410e92cf06a20d5409280bf026a043cad382292bc2441455c829910ee0ebca63863521fd04d6b20821d024a19fc38b8140824b4b3c7b6835506a21ccc55a81352c8d02de09b8717016e049433f81419eae0b447be81e108050496b20821c816f04dcb2380b710ea1ccc0929535043a0d6c09ac7c11ecd049631c863b0e6604942a9952d026904de42c810e826b2b2c0678afe824b2b1c0678ae482231a2ca9a81f6821f196c37895a71eda443cabc835106aa087455a8ab90f3608a420994111b4102de32d8481016e1bc4ad38f6d221e55e41aa810f043902de240865b0de202da087cab5298e2ae2073cecd25da416c3cd838d28490346589802d1601030e3a48f6681831e6c10e40b78e661cd4abc821d253a53ec0b38f670cfe02fc0f0847a813b1ccc06740878ade021a04bd2db158901e638884090ce2100c6964045855208a4ac84033855208a41b3959121c2577a016c01101ce00740168045006601e444980970fae2c7a04bcac51562093c0bf8ae7043a0494391407980662b1455880e7003a00b400d8b0b09a216342889125210603fc96d8ae7043a01e4ad04045803a00b4323858d0a220114252913d1a6a45f403cc01b049e14ea022c51100363972019c02d003a144438b8011006608b41d38f66806700440198b1f0c7a039c016858d1ba200741168b1f0e2e13441d3937115cd00ce05b802d803a039c0198137008a00b404b80790caa08b404e4097812e030a04ec01125e2224c892889b10a21c5c0b8892b1632432c57382bd2911025e00e93e101820112016c02d012e00cc03c402d806601e4073809d018618f4016801115cd00b6200929d02b600b2061c011163d0276196801c80670044073858d1ba2007458e8637019e2c7c38e889b14622144019809d286e070c32a8b1f0c6e240419385d9069e0444114874904ba2b9c14c94d2813b16341938b1d163e24042e685cf16320d3c2ec9005022202bc8f1856d139e34d4aaa4033803a2c740678511163e14ec32a801d0b1a039c6e886370e3a224c8928b0b2a662b9c204889d0eb22ac42688511006616641c9844509023f7c305820f0a2900ce2048b0b0b1a17342e78b190cee17146f88d35292e426a00ec0e7003a00cc03cc011158900ce0a0839d07fa04dc116809d106e20d489f8819113a01e490a8033163d02761169525028100ce1a586531f2d007608781370186164c00e88150066317456b807989a23b82019c01d102a1fd408780c30b2604dc0e3859100660adc36f83fd01ce134493f8ee1026a138421280d107be24143af91bf1a52027403c9412803b039c09b810f056e030c2c98143224a3c84a4e801d09a21b7c2c0870d163e451c44c88190056138200ec137056e1b7c2c0870d09a21d9c08780c302864494a4e8f2107fa1644329815f10d216cc58c851109e237c400e814f0d0a2c720afc1370286449428882b70dbe160438684d10ece52747908223043a1bcc7b3879b1631050e841912518ba2b5c35b86132a29030e0618613028644940af8c5d2a2a2b5a0afc1430186181409b82b70dbe039c2c0870d09a2)))) (q (q (ReplayFast.packedGroup 6 0xd455292f91562151c0209187155622ec97c8061156101060209043155d010645292f9156200d45528547111e2a8a01ac043006a474c5574035a5f22ac404780430de21c640368aa3006a1b6402981a70081014e5518719011e4be4558800500a601e45564043811e4be45588043155e024c0298043155e023c9ae942d003602bc48f8aa31a6a2a7c2b68aa903160e7481b903109e63c52049c043155e4be45588aad012614bc551808b153d024e0218aad000a2a8c03ccaaf25f218545584043811e104c97c8ab10a6614c454f800500f22ab4087863b0922010c454408f811e2abc0498a9f00fe2ab4821853100f1024e0478aaf0a664be482180cf1559023e97c8ab115423db4a2c8aa2810f1c6403ec34f0001014e0028aa30db2481c378854b154a47ec84d848108261c543388053155218f4036923c80a7014c11d872a80f30174555937f1546001428186f31f062ac4330854b0e6a00f44538481103246940538aa10ce201e40a28a9f21ba2aa2036c3510f8201b203bc0c1155500d63788aaf0db200d4020d567155900d65578041006a2aaa020d1ff076601042a58076806b00d403bc00500e714340bd40358db2152c8a98035080e2a7a036c355153901862d885e501620caa020caaf0db21bc401a80050036247caf3923c806b1bc43768cd080632b5403f8b1a805f1b9c036400381d6000a011c56b010d002e373871507120702001c697077e10d420c400180060004788802f1db204c4005855700c23dac063812700463fec017806105aa00c41f280350492038c08a81671f1d00d601880611ed6003c9818f2f03fa0bf47d54031801601847b580c70aae0004788802f1db204c4018804100e639ac03e803505aa0dd47fe807720121b2c22c87771eb2142405a841d053a42047dd407d801601847b580c70aae0004788802f1db204c4018804100fa03d2039c00b00e601f603b8ffd0ad6401203bc00b00c23dac063855700023c440178ed902620f3c1ea8ffb1fe60e140938061005e0b54977900480e7002c0308f6b018e155c0008f11005e3b640988031008203d41ba8011032a484c0064061825a002e00583e51ff6008e0008f1109f24022005c1551ed6002c7fe80050aba4022005c00b1a963daa005c3ef00c201cc0658f4100023c446c99005001638c403b8d9d0046027c20e854126fe41ca039cf41005e3b646c980b720090186017807300c21b8c9bf90151b3a41ca039cd85006901866a59005201201847fd8d691fe64fdc7188f6b019a0fbc0178ed900023c446c982151eaa3f64039900b122a0dcc0848dd908da003c11d80a280e73f640178ed900023c4402083d9041603c2030c00109f23c42017c169000709f4000c07d1ed64024000855d0ab63ff4802900102960852000c00501b24004079814b01d201f47b580d307ca000437d92d50dea024c7ec8ff31ffa04fc1b983d50d7e3eec21180611c61000606c900100fa3dac06380d307ca03cc0a5900b14da03147a98ed9006204e40d787a10f461e948e191bf0f0203bc03983851fe60f6480280f5005e15ac0008003060e3eac7fe93b1022e0c0471880a3041a3e32039c0e9274e303c0478073017a02cc73540ef80fa3dac76c813914da0f946c9802701de040c08293cf022e258c08d90e10145034e06c90011ff604647fe8ffb079e034a062c20b03fe0312069c07d1ed6031c079814b0a1603e437d86f51fb204fc1b981af1f761e8471780612386034c71840f980fa3dac5368f531db204e40d780f90f49046603e8f6b018e0364800809320160f4c08c81391db229b47a94093829601f40498f6a8233036480080f300fa3dac0d787a5029601f47b580f901271bec0498f2281f3402c5368f531db200c409d802f0189031e06a80c71ff903ce03e815f03264be40ce40d980fa14040f2800481a703a40a140cb819a04a471840c781a6033406380cb1f7638c473584a301b103a6074807d01e6057480240f380fa03a422890091b263ff42bd845508b23fec73593a7032e0e347f6811b11f103a600285492011032e6c980d3019a031c7dd8e311cd6020c2108435087e09fa062c1411fb102de005909e80fb06147a080c5200240240c5818d1cd603e476c9005016e032c7fe80e902e201f484f8011087a1b9c931854080fb3b640799001027a01f408c877f0f1e05920b8d555043e0fa421d8f2509864ed48f740cb8ab2001205bd0050ade155c7a08ed901e6400409e8e6b1ffa0f6c0658459256e126c3bb877d083a1e0c409849f02e2004408c80b72aaa4ed423b417185a648e40069312818b0314096c56d2009046e37c82fa818b04b40c2818b018a4c6c76c40c5a5ee3d040798e6b00fa4024718909f018a00142a48543023505960b28543000905b61f2850e82d3364c1cf416784063f620afcc8306e905762b581d8829f03dc02080d52641036606c8d93049208fc1288f8f074a10841f8826705520a0c80586ab1b4a3eac7f98ffb0372072c96b81e28253364c06a80d3018e3ff47dd8e6b0106195421a823f074a09fc21040f19ed63f6409f80310ea21e1c0a58f1101e23c447b58fd9027e04a20a1d3ab1cd505061808faa826b06a41aa92a6824b079c3ef959e80ff4be40a0810f00fe01bc05b88a522721d4c8a381252ada2bfa092c8a50ea622a4428880500fe) (q (ReplayFast.packedGroup 6 0x94008406f80120012030c009000a08c497c800b00c22b5c03f8b1d15ea2b9c0048c35006e2c4a030c23125f21ef401ccb1d083a00e201ec15524a900961a481a2801700f401280210e22105429084d9063a14cc2098653069a4cb404a8101001606d405281ea807b00949498020804b009416980112bea087401e8af100c20cd41ab8a09158100f616980112bea087420986450cf608e4037821d0cd219c400480050e224dfc02e8403023a510c281854b0de2120401e406f95ea017458c86e1158a1c3c15b81d125b5018633d8b1c808f2b044a28af0804b104cae380090cf60b4c0088005043a0cd40128ac501ae033c56b40258cbe0a740048005021e22a4452885120fa57b496d80768047002462281a9158d0076578807f01c1002697c93e124ae008c1188009002e2b3c3719275004a4f8400480e109a2008c92b801d04621c345598355056e1bc42a88ddb0c221f649544033856e2862004c23124ae0094288802300660344371802500461544736913f1156002404980788067495c011802504622bd4049936d0e1a005c55b8aed00f60adc2c086df0de245b2012c0230e220094030936702b214c443f92931c9a39d40088021008e194c04f815b15ae2c4c15b95c115ce01bc31f858107ee189458e8075082200cc10e866b093901860128b0100220b4cafd4025a6da495c012823500220d545528059941207e2012d257004a011e008853110fe1c94726402580222ae2011d257002242b41a591850a6a005c01180e115ae25145594023804a1a0c8c280230a6a1ba4037804700c24ed423b808300b24c6462f83ed250638ba02cc025230a42b43748535004601bc0238059043901860129185215a1ba429a802300de011c10e922300b3091c06f4047817e11dc9da894d07ce03b2012c04726da009400891850a6214d45608af115fa005c5698355056e1b8437885510379011e8c28011008d00960129184808f2c74012c5ef00c2016200fc025003e041c02340638e3e1c8435686af0c0a018c19840b18c7a2c3a057c4010772153c5278518815b0f0c81540ab81ce192a053c3b115c5028e0378ae2813f1b0c374905901a1024e82186e300c2000c380407b821e2bc203cc10f161d01de0678ab280db226445391f880cf205440c9067113247e202cc0030e0901362b680ae805715242a18c928043004400b401d803a31ca001c059000606cc33884ad02a605dc033400380b2054c03c801b000615bc010817721ea1a949aa821b009a00ac03b806d0a7e14b40c2816f0aaa0c741a78ed51ffe3c3c0918d3307c23fc2036c153009a15bc0bb9355003601b203bc6e3033d01b629f8ae50a5a05bc55a831d005b232c00b402b809a3e0c573805900063e0c0a98021009a15bc0bb935521ea00ac05681870a5a2c0400d853f00ba04bc58c86571b2d00ae02c80031f06054c010804d00362b5c2b781770d4a086c9aa90f500f201b41f0873b16262bd42c084cf0dba0e7401685310a5a2c7c96c818902de2b143eb80770e12226c44c8a3110320c749238db909c2005c16c802a80ef39dc71d822506a60ca2016cb010a7e495c016406d80b2000c2b78e7c809b155c03d807726fd00860d98058800701640d9904300b2054c100801b02ee43d403d8f83009a01b41df80ab0c4a19cc33680210a560874a2a8f670036020c10085731f6a3a14001826b1fa101b602c815300da086c0a4857280db01640a981770d4a052410b81e8809b01640a98f83208601ec0bb90f500f206242b98185030e01b429284bd1ece01344db8ef71e364144742901b1fa23ed409e80c880b30164021407984020b6a02cc4bf097a0162036c573097a15dc0be804d0495019e324869c80c3155c7c1806126fe14c4036807900cd01b6030806d2bb101e67b3807785d20032036c06100ba19142b5850b0a1a01b2033c56b0ada019c8da406d85ba38bc7c440678a1614340c8406180f615b4057856b0a161434280801b15e62b542678191186e1a947528b10808707642be4041818637c201ac6f108d1005e00b8035154a2a8420092f91a622ac200bc035154a4be45588017008200142a386f109ae47dc41f8043153a2a8c29d85390a0619442b1840f043a19a41ab95ad231a2324202882922ae03dc03381628087010c54f840925f22ac401a8aa5008200142a384d70de247dc41f845111862a8c28185610ac6120406a806107660f3c748821d0cd204941ac81e7119222a441490e922ae04cc0a7883d05364aba030c5030de2151c66881c91046182cb044043806a2a9497c8ab107fa4634334866100ed010600b8035154a4be45588041153e14d4551956b155d01060208a9d006a2a9426b92f9156215448078061155e010c1098aac80c344fc4558835234a00d455284d725f22ac42a886f10dc6043c1aa8aad116e238c5554041a5f2005c0118035154a2ac40208aad0ce201b455786450a6a1a745518a9f0b9a1544317806080db01040218aac80c3247c554404180c222943a9804080c34be40878ab08083005c0208aaf051256f2020d2f9006a2a945588535153e2a8c08788a5227255dc912401780822ab497c8ab1006a2a940308aaf050a4be400b4061851200d455292f9240e2ac2029d29f021d0106020800520862abc021c035154a4be4558801b123e2a7c5dc963c8083) (ReplayFast.packedGroup 6 0x2b1c6a585cd0bca010c7c1809280ab000c37d83230a16352c02a86a4807f00ec3eb889b1462019400d95e70402017c01f821c8097019400d90910e021bfc2b68d4b0bf602e47244045805e06c40bd4043807646f41be821c805f00bc2568073008500be032801b007600bc567806b158e18f436b871d1126419c7c183eb15ad00be032803b005e01bc1fc80390b0218fc00cc019043a01147c1805c808b0fe42aa837d1b7a12042e685e5052201da00cc70f044619ac1a98f8310ce006402e402f807619040178045043a46f47c18ae6808b0804339818115be1f5c44d8a31007f0114a1d8dbc805f1904100803b00021c8401988930aea0874339837d008a36f403a8219009600ba01dc03b25f22b1201dc067156a1c9403d8f6d114a1d4c01d803f15821f5c37f85ef157900fe0338ab500f6155437886670c72482455b403b80ce2ad403d8f6d114a1d4c01d8ac1026e0c7400b403b8076001403d801b007d019e03392550041019e033803b000a19ec562807b009a2adcab58ab92862533408981870af1019e01d80050cf62b142568ac100f6128c559808b156d00fe5599147156d00ee01f803b0cf62b1201fcab500762b1403d8067158218e42458ab729c6226c852803e80cf00ec7c18ac480771bc40368067007501b655b854b0de201ec36c806d234a33441d991fb213612044d68ac12c6e2ae4b2289d91569019e03d8ab70db258dc55c854b135a133c2818067158213841dd8393043a1cec3348abd234229ba04bc0972a5a008204bd2f9163a1c54034831d082a49545368521009a0fcc0aa93091b3a055c00282b30a963aba04ac36524260042022c6730c9208a41be80e50089024e4428b18810b0ff404281dc807700ec97c809317ed00ee97c8bf70de200ec97c8bf701321cd445287530fae2fbc04a8bf3282a025a049c54b0aaa024c5f34099a5f22fdc33386690cc22f9c0e68050812b038497c8bf700761854049803b25f202545fb409780222aca049c093156502561558be6801303ec00440138056004c6704009801202b2018c0090061024e0048120811f0024704408d80120262044c0090111020e0048ea680ff0024682407d80122bfa03dc009158501e60048af280ef002458b406f80122b92035c00915a901a60048b1a80c3002429d405d80122c7a02dc009195d01660048d1a809f002461d4047801233ca01dc00917e900e60048b10806f002466b403380120d3a012c71504520b84201828e8047009401982c1025634841b3802280674954012831d0066496c12391ed0a1d00ce01282ef05d5009692a831d05820bd40a8816d23fe009408f8c830609009618e82c105ea05441cf86230c921a84287402385820c7418794150c921b9c0e980230fa64ccc33691ff0e06009492d8241048e4ff46a58d3500660b9c1bc808d00b60662019c0090e2a14ec6be8d831ac900961f2932e80470b2ca704021801201f200ec823234a44e445388570c1629ba005cb1d06aa2b02004c01d0046056c97c800b0012495c9b6820f0042004410e80472b5a3c0426b803315890076845834b069a0044010801d0075008e1188039244a00dc00ec2d3004600940bf92f9003a05fc97c800b0e22033c0a680a715fa01a458a4025a5f2002c0048df1000a0874780804700b206b4464913f019e0094127804e80b30b4c011d2f9004500de97c800b001237c40029225007608747808037008e429c41d913f2336232404b4047960206b455c403ba5f2002c01d8b0115720d5402c403b829a00ec0238ab31ae2192a023c009000a135c1aa8a091cc6028201dc14d0012001497c8ad7158a2c6485382b70b061bcc41a898315e900e61189257002d009697c800b001237c4012403795ae06b45594025963a06b456040238072002c0688009006d00761aa80cf1581002e118800b003a008c0378061004a2ab49498af10a662654569402580c2008c00e8335008d002e00e802300162b8c00880252a36300a012c06f00c2008c005801d15c60204643401d803a0274030401d803a01ac012806100de152c378917111561d64011800b001206a401d825b0ac900ee035951b00210076030806f0046002c245803b1d46007201dc00b00c201bc2a586f122e222ac3ac803b091606a42b3850301c100ee03f81a920c50096012806100de152c011800b00ba0ab401d405d80c20094037854b0046002c02e803a80d7008c00580a3158d01769138081158d00ee32d80e1003a124409a402580c2002c012941d002203740474025864e0184037854b0de245c4452907d115221440058355004a5074008808f034a0adc954821d281e184caf4814709fa2bba012c061055a01ba011c00b00c201bc012805d004600ec1aa80090a961bc439c88a7103201ac90c90dd035200dc56f406b80c201bc2a5802506aa1bc439c88ab0eb2002c02e802300762b64008851b2c5900ee1aa854d0cce120c0358135100a0cfc4ca8d588047410c299805d004a01841aa806f0016028490c854b0de2140c0d480230e722b4410288a6804b0cd43de802500de01840058ab51566265455b40258f7a01bc0d480610016009403b88ab0eb200ec2a585630a062fe201dc02500ee22ac3ac806f03521a0c030854d20c6158c281803a80ef1c440058061002201dc537806e80ef1984055966c804b))) (q (ReplayFast.packedGroup 6 0xca006c00328f2005c36d92070017000ca3c8007000600d41168019059254b4890835d1602056c690800f1632005401b800b0b9a00c400f870b15cd002e003800d007e12040058ae6802b169c068400f805a007401283e3006d001e001835d00064dac003800f00ba196c08788a910a20054020808f28ae1a3486f821c802b003c00a807d00064dac02e822d00de10040b54041801e005403e800326d6017408788a910a2196c0038717233e463403786030762010a00ac7c10005003e00187c10006484c00b92f11126449409b800f04662024001936b16021c5c020400f800e000c10e80152426005a003c00326d617340248047008a012c10e829d045a484c0078345002e091c0b78137000e0342025c0470092000c9b587172ade4a040ad9213002e4bc409b889316024494020c08515ae01041d8851908022b9a024c0030592000c9b5805d045a0d140ad816f245201f2023c2c90005011619e800280474be4a9680228087515c10e40238042000a000c023000100fe6b0800080771a0c085401b8036000201cc417000100de0c88000806b4e04000403382f60002018c177000100b68ff80008057458400040299f060002013c3a7000100969c38000803f348c000401d8bba000200cc6490001004e2568000801b1a94000400b8cc602ba000d2f90016155c000808d15e1002e005801d012a0004578400b8016144400e867b002600340008003182213140b086ad0032145a00ec01d000a002c28881b7006a003200ec00119b1002e005800103f1002e000800b25f23362005c001001a1c54a968c1111962eec160831d14da49542e6839f124e3a3c6664001803e003400e86d9000200940058cf50e3e224c8339083036e599a005c00d003a009400081b7003e0c9c36c84c5001500960008025004e42945b54027801a007492c8893210622648d288190cf6000400f86d9233a4b6c35a802b01fa4a5a012c00d003a49644499083224a22648d288190cf6007c36c84d101fe42945ab919d25b6530c35a81de8003007c193800d003a000429380110015000600f8025001a007436c871f113e1d6c44e87591132206419380010a064a5cb30810d0726009c1608b1d0352473490b85691a22152424091d7196231ec20994c70caa2e142248353250a020a013c00d003e0c9c0434025801a007436c871f04c2224a00fd2f9003e056c012946b003a003436c8c1d26f630f2012c00d003a1b642ab871f1126419c000809b2a5a30f4018918719fe0d9c0fa879b0cf2509c01380290049007e00686d9003e026c01692f90e3e224c833803102de3d22018c05124ba30f2016c01f0136003400e85570db2429438f889320ce53ec61e918719fe1e6c7b68c02803f007c006801d0db21c7c44991250175007e006801d003e2bf40d49216803f00740db801d0cf600aa00ec00d25f20234108952d003d0036019800d0cf60162006c069003a013c018800c803b00b400e816f008d007626b80330cf60d7402c80690de215440468011003a01c2019c02d02b6016c97c80590aaa00cc94c8046806700cc0b7802c8067013c034800d0022149c0188058805b00b497c8058805b51ac027802d00fe01a4018c081006d00b63998557011a01a2010c55701190066876806280074be40108003000a007c02e803b06aa1bc42a58739115243a4428802314da01a42e6802d00de00c400c821c8063007c024805c805b122c2a589a1129e18dc03b89770071000e00f8003003601a497c805d021e229c40c88a910a243a4518803b0042195400d806924aa29b4285850d0b9a01e42678019043a08a40c7802d007207540eb80570152097a016c5010c6e1b746e681c32982292200cc0db28ae076c31b89fd0071000e00f800300ba19ec00c80308007007c035803300fa1c5403c8003004201a408788a9146229b492685cd005900ce00f8033000601a2019c03b06aa007c1408078805b3eb401c401f805a002c00292f9003e000c58e401f805a4be400580050042000400f8af50c7207c418e925516021434026871502ea0e54044402d807600fc0168033003e199c01d835515e21b6402180450de259c2021c9771cb227f415d8b14803f00fc021801f15c6043c452875329c62b6200fc03b008600b4021803b0096007ca06821c803f1c5420a84d90dce104c00f81788097010c399803f0076503410e80490421011631c80b0808700fc00580050076044433d8901120a2c743ca821d0cfe00845369255063a0b042e6850b0a1a01340c78dc3086e0e7c4938b12807f002c0018004801700fc00c800a807f00ec31c8043007e08741a9829d0cbe0afc3dd887504f2051c33d88d70f29010e01d8043007e0872021c639237a2404172403f8aae021c1b381ba80172bc401d92591126420c892803f2106419c01d8b1d0016152c95d403f8cf60dac571953315fa429410e94bf012e056c8d740338c72014a017c0611b15006600180230041000e00d803b0e1e0194017803f00d600e402185810c7e005c01982b70dbe006433d805d0de2000c2b6953b1fde01e2001c581003601ac00187050b9a518c03c4019803601ac03783f9003100fe0178065003600ec01f8acf0086005c4658f831625010e3738055009500fe02280650036579c01787d71136466401f80170dce015402587010dfe) (q (ReplayFast.packedGroup 3 0xf2000c0090002001c00882c10dce0c7492a8a6d14923a3c0418005048e095401d954d2d4a16fc8ed809107790026008925500120e7a000c0010021001e008926b000e002e97c8020800f001c38a802e801300246e1400780220e7c92a4005810637fa001c0032a5a001403e8005000e00a402e822d0e2e0014003919f00de00e41fb918d0cd200ac10e4005800608b4a308003045a002c00680050e2e001c00780130072009c01583f7043a19a4537918d114a2b2c3a9926c8027002c2918ada801f002c89d8f6d114a1d4c92c81f8801b000c00580070046006ca3c80170db6003c0068acb2b662b6a007c0131356) (ReplayFast.packedGroup 0 0x3001600041ae81bb0021000600880011a3e)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok37389 : (runProg 6 (evenMask 217) (s37389,get4 s37389 0) p37389).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit112466.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H1_R1_H3_R1_H2_R1_H3_R1_H3_R1_H2_R1.H2 := by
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
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z13 := (m.upC 0 0 [4, 16] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z17 := (m.upC 0 0 [16, 32] (by decide))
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
  have Z154 := (m.upC 3 0 [7, 35] (by decide))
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
  have Z181 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z182 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z186 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z187 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z188 := (m.upC 4 0 [6, 0, 36] (by decide))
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
  have Z237 := (m.upC 5 0 [4, 13, 37] (by decide))
  have Z243 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z249 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z250 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z251 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z254 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z257 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z264 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z270 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z276 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z281 := (m.sepC 6 (by decide))
  have Z291 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z302 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z303 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z306 := (m.lowC 6 0 [7, 2, 14, 22, 38] (by decide))
  have Z315 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z316 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z321 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z322 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z327 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z330 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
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
  have Z396 := (m.upC 8 0 [9, 0, 40] (by decide))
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
  have Z450 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z464 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z531 := (m.upC 10 1 [8, 14, 26] (by decide))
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
  have Z605 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z607 := (m.upC 12 0 [13, 4, 28] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z637 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z638 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z639 := (m.upC 12 1 [14, 4, 28] (by decide))
  have Z640 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z641 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z650 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z705 := (m.sepC 14 (by decide))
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
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z772 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z778 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z793 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z854 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z903 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z930 := (m.upC 18 0 [16, 22, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z947 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z954 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z956 := (m.upC 18 1 [16, 22, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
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
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1143 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1157 := (m.upC 22 1 [23, 20, 30] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1160 := (m.upC 22 1 [23, 18, 30] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1163 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1164 := (m.upC 22 1 [23, 30, 54] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1173 := (m.upC 22 1 [18, 30, 54] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1178 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1211 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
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
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1304 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1330 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1368 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1405 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1458 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1593 := (m.upC 30 1 [28, 22, 14] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1596 := (m.upC 30 1 [26, 22, 14] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1611 := (m.upC 31 0 [30, 27, 23] (by decide))
  have Z1612 := (m.upC 31 0 [30, 27, 15] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1677 := (m.upC 32 0 [36, 40, 0] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1694 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1700 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1717 := (m.upC 33 0 [32, 37, 41] (by decide))
  have Z1720 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1739 := (m.upC 33 1 [32, 35, 37] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1776 := (m.upC 34 0 [32, 38, 42] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1792 := (m.upC 34 1 [35, 32, 38] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1803 := (m.upC 34 1 [32, 38, 50] (by decide))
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
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1874 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1877 := (m.upC 36 0 [37, 32, 52] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1881 := (m.upC 36 0 [37, 52, 4] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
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
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1947 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1952 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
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
  have Z1982 := (m.upC 38 0 [39, 34, 46] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1986 := (m.upC 38 0 [39, 46, 6] (by decide))
  have Z1992 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1995 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2000 := (m.lowC 38 0 [39, 36, 34, 54, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2003 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2026 := (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2033 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2036 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2040 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2046 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2051 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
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
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2091 := (m.upC 40 0 [41, 32, 56] (by decide))
  have Z2093 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2190 := (m.upC 42 0 [43, 40, 46] (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2195 := (m.upC 42 0 [43, 46, 58] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2200 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2308 := (m.upC 44 0 [46, 40, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2328 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2376 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2377 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2382 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2388 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2395 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2396 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2397 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2398 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2399 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2400 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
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
  have Z2454 := (m.sepC 47 (by decide))
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2491 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2493 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2495 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2502 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2538 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2544 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2550 := (m.upC 48 1 [52, 56, 32] (by decide))
  have Z2551 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2572 := (m.upC 49 0 [51, 53, 33] (by decide))
  have Z2573 := (m.upC 49 0 [51, 53, 17] (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2579 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2580 := (m.upC 49 0 [57, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2583 := (m.lowC 49 0 [48, 51, 53, 33, 17] (by decide))
  have Z2584 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2601 := (m.upC 49 1 [51, 57, 17] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2609 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2610 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2618 := (m.upC 50 0 [51, 54, 58] (by decide))
  have Z2622 := (m.upC 50 0 [51, 58, 18] (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2639 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2667 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2669 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2670 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2672 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2673 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2678 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2690 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2691 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2692 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2697 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2698 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2699 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2700 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2701 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2703 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2704 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2705 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2706 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2707 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2709 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2710 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2715 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2719 := (m.pinC 52 0 (by decide))
  have Z2720 := (m.pinC 52 1 (by decide))
  have Z2721 := (m.upC 52 0 [53, 54] (by decide))
  have Z2722 := (m.upC 52 0 [53, 48] (by decide))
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
  have Z2865 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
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
  have Z2931 := (m.upC 56 1 [57, 60] (by decide))
  have Z2932 := (m.upC 56 1 [57, 48] (by decide))
  have Z2933 := (m.upC 56 1 [57, 40] (by decide))
  have Z2934 := (m.upC 56 1 [57, 24] (by decide))
  have Z2939 := (m.upC 56 1 [60, 48] (by decide))
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
  have Z2941 := (m.upC 56 1 [60, 24] (by decide))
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
  have Z3010 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3013 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3092 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3093 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3094 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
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
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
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
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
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
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3679 := (m.bitC 37 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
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
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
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
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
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
  have Z3926 := (m.poolC true [37] [1, 2] 0 1 (by decide))
  have Z3934 := (m.poolC true [41] [1, 2] 0 1 (by decide))
  have Z3954 := (m.poolC true [50] [1, 2] 0 1 (by decide))
  have Z3966 := (m.poolC true [61] [1, 2] 0 1 (by decide))
  have Z3967 := (m.poolC true [61] [1, 2] 1 0 (by decide))
  have Z3981 := (m.poolC true [13, 22] [1] 0 0 (by decide))
  have Z3982 := (m.poolC true [13, 22] [1] 1 0 (by decide))
  have Z3983 := (m.poolC true [13, 22] [2] 0 0 (by decide))
  have Z3984 := (m.poolC true [13, 22] [2] 0 1 (by decide))
  have Z3985 := (m.poolC true [13, 25] [1] 0 0 (by decide))
  have Z3986 := (m.poolC true [13, 25] [1] 1 0 (by decide))
  have Z3988 := (m.poolC true [13, 25] [2] 0 1 (by decide))
  have Z3993 := (m.poolC true [13, 28] [1] 0 0 (by decide))
  have Z3994 := (m.poolC true [13, 28] [1] 1 0 (by decide))
  have Z3996 := (m.poolC true [13, 28] [2] 0 1 (by decide))
  have Z4001 := (m.poolC true [13, 37] [1] 0 0 (by decide))
  have Z4002 := (m.poolC true [13, 37] [1] 1 0 (by decide))
  have Z4003 := (m.poolC true [13, 37] [2] 0 0 (by decide))
  have Z4004 := (m.poolC true [13, 37] [2] 0 1 (by decide))
  have Z4005 := (m.poolC true [13, 38] [1] 0 0 (by decide))
  have Z4007 := (m.poolC true [13, 38] [2] 0 0 (by decide))
  have Z4008 := (m.poolC true [13, 38] [2] 0 1 (by decide))
  have Z4009 := (m.poolC true [13, 41] [1] 0 0 (by decide))
  have Z4011 := (m.poolC true [13, 41] [2] 0 0 (by decide))
  have Z4012 := (m.poolC true [13, 41] [2] 0 1 (by decide))
  have Z4017 := (m.poolC true [13, 44] [1] 0 0 (by decide))
  have Z4020 := (m.poolC true [13, 44] [2] 0 1 (by decide))
  have Z4023 := (m.poolC true [13, 47] [2] 0 0 (by decide))
  have Z4024 := (m.poolC true [13, 47] [2] 0 1 (by decide))
  have Z4026 := (m.poolC true [13, 49] [1] 1 0 (by decide))
  have Z4027 := (m.poolC true [13, 49] [2] 0 0 (by decide))
  have Z4028 := (m.poolC true [13, 49] [2] 0 1 (by decide))
  have Z4029 := (m.poolC true [13, 50] [1] 0 0 (by decide))
  have Z4030 := (m.poolC true [13, 50] [1] 1 0 (by decide))
  have Z4032 := (m.poolC true [13, 50] [2] 0 1 (by decide))
  have Z4033 := (m.poolC true [13, 55] [1] 0 0 (by decide))
  have Z4034 := (m.poolC true [13, 55] [1] 1 0 (by decide))
  have Z4036 := (m.poolC true [13, 55] [2] 0 1 (by decide))
  have Z4042 := (m.poolC true [13, 61] [1] 1 0 (by decide))
  have Z4044 := (m.poolC true [13, 61] [2] 0 1 (by decide))
  have Z4045 := (m.poolC true [13, 62] [1] 0 0 (by decide))
  have Z4046 := (m.poolC true [13, 62] [1] 1 0 (by decide))
  have Z4047 := (m.poolC true [13, 62] [2] 0 0 (by decide))
  have Z4048 := (m.poolC true [13, 62] [2] 0 1 (by decide))
  have Z4190 := (m.poolC true [22, 25] [1] 1 0 (by decide))
  have Z4198 := (m.poolC true [22, 28] [1] 1 0 (by decide))
  have Z4200 := (m.poolC true [22, 28] [2] 0 1 (by decide))
  have Z4206 := (m.poolC true [22, 37] [1] 1 0 (by decide))
  have Z4210 := (m.poolC true [22, 38] [1] 1 0 (by decide))
  have Z4213 := (m.poolC true [22, 41] [1] 0 0 (by decide))
  have Z4214 := (m.poolC true [22, 41] [1] 1 0 (by decide))
  have Z4222 := (m.poolC true [22, 44] [1] 1 0 (by decide))
  have Z4223 := (m.poolC true [22, 44] [2] 0 0 (by decide))
  have Z4226 := (m.poolC true [22, 47] [1] 1 0 (by decide))
  have Z4230 := (m.poolC true [22, 49] [1] 1 0 (by decide))
  have Z4233 := (m.poolC true [22, 50] [1] 0 0 (by decide))
  have Z4234 := (m.poolC true [22, 50] [1] 1 0 (by decide))
  have Z4238 := (m.poolC true [22, 55] [1] 1 0 (by decide))
  have Z4245 := (m.poolC true [22, 61] [1] 0 0 (by decide))
  have Z4246 := (m.poolC true [22, 61] [1] 1 0 (by decide))
  have Z4248 := (m.poolC true [22, 61] [2] 0 1 (by decide))
  have Z4250 := (m.poolC true [22, 62] [1] 1 0 (by decide))
  have Z4251 := (m.poolC true [22, 62] [2] 0 0 (by decide))
  have Z4252 := (m.poolC true [22, 62] [2] 0 1 (by decide))
  have Z4257 := (m.poolC true [25, 28] [1] 0 0 (by decide))
  have Z4258 := (m.poolC true [25, 28] [1] 1 0 (by decide))
  have Z4266 := (m.poolC true [25, 37] [1] 1 0 (by decide))
  have Z4270 := (m.poolC true [25, 38] [1] 1 0 (by decide))
  have Z4273 := (m.poolC true [25, 41] [1] 0 0 (by decide))
  have Z4274 := (m.poolC true [25, 41] [1] 1 0 (by decide))
  have Z4275 := (m.poolC true [25, 41] [2] 0 0 (by decide))
  have Z4281 := (m.poolC true [25, 44] [1] 0 0 (by decide))
  have Z4282 := (m.poolC true [25, 44] [1] 1 0 (by decide))
  have Z4284 := (m.poolC true [25, 44] [2] 0 1 (by decide))
  have Z4285 := (m.poolC true [25, 47] [1] 0 0 (by decide))
  have Z4286 := (m.poolC true [25, 47] [1] 1 0 (by decide))
  have Z4287 := (m.poolC true [25, 47] [2] 0 0 (by decide))
  have Z4290 := (m.poolC true [25, 49] [1] 1 0 (by decide))
  have Z4291 := (m.poolC true [25, 49] [2] 0 0 (by decide))
  have Z4293 := (m.poolC true [25, 50] [1] 0 0 (by decide))
  have Z4294 := (m.poolC true [25, 50] [1] 1 0 (by decide))
  have Z4298 := (m.poolC true [25, 55] [1] 1 0 (by decide))
  have Z4305 := (m.poolC true [25, 61] [1] 0 0 (by decide))
  have Z4306 := (m.poolC true [25, 61] [1] 1 0 (by decide))
  have Z4308 := (m.poolC true [25, 61] [2] 0 1 (by decide))
  have Z4309 := (m.poolC true [25, 62] [1] 0 0 (by decide))
  have Z4310 := (m.poolC true [25, 62] [1] 1 0 (by decide))
  have Z4311 := (m.poolC true [25, 62] [2] 0 0 (by decide))
  have Z4312 := (m.poolC true [25, 62] [2] 0 1 (by decide))
  have Z4373 := (m.poolC true [28, 37] [1] 0 0 (by decide))
  have Z4374 := (m.poolC true [28, 37] [1] 1 0 (by decide))
  have Z4378 := (m.poolC true [28, 38] [1] 1 0 (by decide))
  have Z4380 := (m.poolC true [28, 38] [2] 0 1 (by decide))
  have Z4381 := (m.poolC true [28, 41] [1] 0 0 (by decide))
  have Z4382 := (m.poolC true [28, 41] [1] 1 0 (by decide))
  have Z4384 := (m.poolC true [28, 41] [2] 0 1 (by decide))
  have Z4389 := (m.poolC true [28, 44] [1] 0 0 (by decide))
  have Z4390 := (m.poolC true [28, 44] [1] 1 0 (by decide))
  have Z4392 := (m.poolC true [28, 44] [2] 0 1 (by decide))
  have Z4393 := (m.poolC true [28, 47] [1] 0 0 (by decide))
  have Z4394 := (m.poolC true [28, 47] [1] 1 0 (by decide))
  have Z4395 := (m.poolC true [28, 47] [2] 0 0 (by decide))
  have Z4396 := (m.poolC true [28, 47] [2] 0 1 (by decide))
  have Z4397 := (m.poolC true [28, 49] [1] 0 0 (by decide))
  have Z4398 := (m.poolC true [28, 49] [1] 1 0 (by decide))
  have Z4402 := (m.poolC true [28, 50] [1] 1 0 (by decide))
  have Z4404 := (m.poolC true [28, 50] [2] 0 1 (by decide))
  have Z4405 := (m.poolC true [28, 55] [1] 0 0 (by decide))
  have Z4406 := (m.poolC true [28, 55] [1] 1 0 (by decide))
  have Z4407 := (m.poolC true [28, 55] [2] 0 0 (by decide))
  have Z4408 := (m.poolC true [28, 55] [2] 0 1 (by decide))
  have Z4413 := (m.poolC true [28, 61] [1] 0 0 (by decide))
  have Z4414 := (m.poolC true [28, 61] [1] 1 0 (by decide))
  have Z4416 := (m.poolC true [28, 61] [2] 0 1 (by decide))
  have Z4418 := (m.poolC true [28, 62] [1] 1 0 (by decide))
  have Z4420 := (m.poolC true [28, 62] [2] 0 1 (by decide))
  have Z4470 := (m.poolC true [37, 38] [1] 1 0 (by decide))
  have Z4473 := (m.poolC true [37, 41] [1] 0 0 (by decide))
  have Z4474 := (m.poolC true [37, 41] [1] 1 0 (by decide))
  have Z4481 := (m.poolC true [37, 44] [1] 0 0 (by decide))
  have Z4482 := (m.poolC true [37, 44] [1] 1 0 (by decide))
  have Z4484 := (m.poolC true [37, 44] [2] 0 1 (by decide))
  have Z4486 := (m.poolC true [37, 47] [1] 1 0 (by decide))
  have Z4490 := (m.poolC true [37, 49] [1] 1 0 (by decide))
  have Z4493 := (m.poolC true [37, 50] [1] 0 0 (by decide))
  have Z4494 := (m.poolC true [37, 50] [1] 1 0 (by decide))
  have Z4497 := (m.poolC true [37, 55] [1] 0 0 (by decide))
  have Z4498 := (m.poolC true [37, 55] [1] 1 0 (by decide))
  have Z4505 := (m.poolC true [37, 61] [1] 0 0 (by decide))
  have Z4506 := (m.poolC true [37, 61] [1] 1 0 (by decide))
  have Z4509 := (m.poolC true [37, 62] [1] 0 0 (by decide))
  have Z4510 := (m.poolC true [37, 62] [1] 1 0 (by decide))
  have Z4511 := (m.poolC true [37, 62] [2] 0 0 (by decide))
  have Z4512 := (m.poolC true [37, 62] [2] 0 1 (by decide))
  have Z4513 := (m.poolC true [38, 41] [1] 0 0 (by decide))
  have Z4514 := (m.poolC true [38, 41] [1] 1 0 (by decide))
  have Z4521 := (m.poolC true [38, 44] [1] 0 0 (by decide))
  have Z4522 := (m.poolC true [38, 44] [1] 1 0 (by decide))
  have Z4523 := (m.poolC true [38, 44] [2] 0 0 (by decide))
  have Z4524 := (m.poolC true [38, 44] [2] 0 1 (by decide))
  have Z4526 := (m.poolC true [38, 47] [1] 1 0 (by decide))
  have Z4528 := (m.poolC true [38, 47] [2] 0 1 (by decide))
  have Z4530 := (m.poolC true [38, 49] [1] 1 0 (by decide))
  have Z4532 := (m.poolC true [38, 49] [2] 0 1 (by decide))
  have Z4533 := (m.poolC true [38, 50] [1] 0 0 (by decide))
  have Z4534 := (m.poolC true [38, 50] [1] 1 0 (by decide))
  have Z4536 := (m.poolC true [38, 50] [2] 0 1 (by decide))
  have Z4538 := (m.poolC true [38, 55] [1] 1 0 (by decide))
  have Z4540 := (m.poolC true [38, 55] [2] 0 1 (by decide))
  have Z4545 := (m.poolC true [38, 61] [1] 0 0 (by decide))
  have Z4546 := (m.poolC true [38, 61] [1] 1 0 (by decide))
  have Z4547 := (m.poolC true [38, 61] [2] 0 0 (by decide))
  have Z4548 := (m.poolC true [38, 61] [2] 0 1 (by decide))
  have Z4549 := (m.poolC true [38, 62] [1] 0 0 (by decide))
  have Z4550 := (m.poolC true [38, 62] [1] 1 0 (by decide))
  have Z4551 := (m.poolC true [38, 62] [2] 0 0 (by decide))
  have Z4552 := (m.poolC true [38, 62] [2] 0 1 (by decide))
  have Z4557 := (m.poolC true [41, 44] [1] 0 0 (by decide))
  have Z4558 := (m.poolC true [41, 44] [1] 1 0 (by decide))
  have Z4559 := (m.poolC true [41, 44] [2] 0 0 (by decide))
  have Z4560 := (m.poolC true [41, 44] [2] 0 1 (by decide))
  have Z4562 := (m.poolC true [41, 47] [1] 1 0 (by decide))
  have Z4564 := (m.poolC true [41, 47] [2] 0 1 (by decide))
  have Z4565 := (m.poolC true [41, 49] [1] 0 0 (by decide))
  have Z4566 := (m.poolC true [41, 49] [1] 1 0 (by decide))
  have Z4568 := (m.poolC true [41, 49] [2] 0 1 (by decide))
  have Z4569 := (m.poolC true [41, 50] [1] 0 0 (by decide))
  have Z4570 := (m.poolC true [41, 50] [1] 1 0 (by decide))
  have Z4573 := (m.poolC true [41, 55] [1] 0 0 (by decide))
  have Z4574 := (m.poolC true [41, 55] [1] 1 0 (by decide))
  have Z4575 := (m.poolC true [41, 55] [2] 0 0 (by decide))
  have Z4576 := (m.poolC true [41, 55] [2] 0 1 (by decide))
  have Z4581 := (m.poolC true [41, 61] [1] 0 0 (by decide))
  have Z4582 := (m.poolC true [41, 61] [1] 1 0 (by decide))
  have Z4585 := (m.poolC true [41, 62] [1] 0 0 (by decide))
  have Z4586 := (m.poolC true [41, 62] [1] 1 0 (by decide))
  have Z4588 := (m.poolC true [41, 62] [2] 0 1 (by decide))
  have Z4622 := (m.poolC true [44, 47] [1] 1 0 (by decide))
  have Z4626 := (m.poolC true [44, 49] [1] 1 0 (by decide))
  have Z4629 := (m.poolC true [44, 50] [1] 0 0 (by decide))
  have Z4630 := (m.poolC true [44, 50] [1] 1 0 (by decide))
  have Z4633 := (m.poolC true [44, 55] [1] 0 0 (by decide))
  have Z4634 := (m.poolC true [44, 55] [1] 1 0 (by decide))
  have Z4635 := (m.poolC true [44, 55] [2] 0 0 (by decide))
  have Z4641 := (m.poolC true [44, 61] [1] 0 0 (by decide))
  have Z4642 := (m.poolC true [44, 61] [1] 1 0 (by decide))
  have Z4644 := (m.poolC true [44, 61] [2] 0 1 (by decide))
  have Z4645 := (m.poolC true [44, 62] [1] 0 0 (by decide))
  have Z4646 := (m.poolC true [44, 62] [1] 1 0 (by decide))
  have Z4647 := (m.poolC true [44, 62] [2] 0 0 (by decide))
  have Z4648 := (m.poolC true [44, 62] [2] 0 1 (by decide))
  have Z4650 := (m.poolC true [47, 49] [1] 1 0 (by decide))
  have Z4652 := (m.poolC true [47, 49] [2] 0 1 (by decide))
  have Z4653 := (m.poolC true [47, 50] [1] 0 0 (by decide))
  have Z4654 := (m.poolC true [47, 50] [1] 1 0 (by decide))
  have Z4656 := (m.poolC true [47, 50] [2] 0 1 (by decide))
  have Z4658 := (m.poolC true [47, 55] [1] 1 0 (by decide))
  have Z4660 := (m.poolC true [47, 55] [2] 0 1 (by decide))
  have Z4666 := (m.poolC true [47, 61] [1] 1 0 (by decide))
  have Z4668 := (m.poolC true [47, 61] [2] 0 1 (by decide))
  have Z4669 := (m.poolC true [47, 62] [1] 0 0 (by decide))
  have Z4670 := (m.poolC true [47, 62] [1] 1 0 (by decide))
  have Z4671 := (m.poolC true [47, 62] [2] 0 0 (by decide))
  have Z4672 := (m.poolC true [47, 62] [2] 0 1 (by decide))
  have Z4673 := (m.poolC true [49, 50] [1] 0 0 (by decide))
  have Z4674 := (m.poolC true [49, 50] [1] 1 0 (by decide))
  have Z4676 := (m.poolC true [49, 50] [2] 0 1 (by decide))
  have Z4677 := (m.poolC true [49, 55] [1] 0 0 (by decide))
  have Z4678 := (m.poolC true [49, 55] [1] 1 0 (by decide))
  have Z4685 := (m.poolC true [49, 61] [1] 0 0 (by decide))
  have Z4686 := (m.poolC true [49, 61] [1] 1 0 (by decide))
  have Z4688 := (m.poolC true [49, 61] [2] 0 1 (by decide))
  have Z4689 := (m.poolC true [49, 62] [1] 0 0 (by decide))
  have Z4690 := (m.poolC true [49, 62] [1] 1 0 (by decide))
  have Z4692 := (m.poolC true [49, 62] [2] 0 1 (by decide))
  have Z4693 := (m.poolC true [50, 55] [1] 0 0 (by decide))
  have Z4694 := (m.poolC true [50, 55] [1] 1 0 (by decide))
  have Z4695 := (m.poolC true [50, 55] [2] 0 0 (by decide))
  have Z4701 := (m.poolC true [50, 61] [1] 0 0 (by decide))
  have Z4702 := (m.poolC true [50, 61] [1] 1 0 (by decide))
  have Z4704 := (m.poolC true [50, 61] [2] 0 1 (by decide))
  have Z4705 := (m.poolC true [50, 62] [1] 0 0 (by decide))
  have Z4706 := (m.poolC true [50, 62] [1] 1 0 (by decide))
  have Z4708 := (m.poolC true [50, 62] [2] 0 1 (by decide))
  have Z4713 := (m.poolC true [55, 61] [1] 0 0 (by decide))
  have Z4714 := (m.poolC true [55, 61] [1] 1 0 (by decide))
  have Z4716 := (m.poolC true [55, 61] [2] 0 1 (by decide))
  have Z4717 := (m.poolC true [55, 62] [1] 0 0 (by decide))
  have Z4718 := (m.poolC true [55, 62] [1] 1 0 (by decide))
  have Z4719 := (m.poolC true [55, 62] [2] 0 0 (by decide))
  have Z4720 := (m.poolC true [55, 62] [2] 0 1 (by decide))
  have Z4729 := (m.poolC true [61, 62] [1] 0 0 (by decide))
  have Z4730 := (m.poolC true [61, 62] [1] 1 0 (by decide))
  have Z4732 := (m.poolC true [61, 62] [2] 0 1 (by decide))
  have Z4768 := (m.poolC true [13, 22, 25] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [13, 22, 28] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [13, 22, 38] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [13, 22, 44] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [13, 22, 49] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [13, 22, 50] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [13, 22, 62] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [13, 25, 38] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [13, 28, 38] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [13, 28, 50] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [13, 37, 49] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [13, 37, 50] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [13, 38, 41] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [13, 38, 44] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [13, 38, 49] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [13, 38, 50] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [13, 38, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [13, 38, 61] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [13, 38, 62] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [13, 44, 49] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [13, 44, 50] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [13, 49, 61] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [13, 50, 55] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [13, 50, 61] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [13, 50, 62] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [22, 25, 28] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [22, 25, 38] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [22, 25, 44] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [22, 25, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [22, 25, 62] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [22, 28, 37] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [22, 28, 38] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [22, 28, 41] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [22, 28, 44] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [22, 28, 47] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [22, 28, 49] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [22, 28, 50] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [22, 28, 55] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [22, 28, 62] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [22, 37, 38] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [22, 37, 41] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [22, 37, 44] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [22, 37, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [22, 38, 41] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [22, 38, 44] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [22, 38, 50] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [22, 38, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [22, 38, 62] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [22, 41, 44] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [22, 41, 62] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [22, 44, 47] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [22, 44, 50] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [22, 44, 55] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [22, 44, 61] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [22, 44, 62] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [22, 47, 49] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [22, 47, 50] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [22, 49, 62] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [22, 50, 55] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [22, 50, 61] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [22, 50, 62] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [25, 28, 38] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [25, 37, 38] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [25, 38, 41] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [25, 38, 44] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [25, 38, 49] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [25, 38, 50] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [25, 38, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 38, 61] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [25, 38, 62] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [25, 44, 49] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [25, 44, 50] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 61] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [25, 47, 50] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 61] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [25, 50, 55] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 61] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [28, 37, 38] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [28, 37, 49] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [28, 37, 50] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [28, 38, 41] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [28, 38, 44] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [28, 38, 47] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [28, 38, 49] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [28, 38, 50] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 38, 55] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 38, 61] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [28, 38, 62] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [28, 41, 50] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 61] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [28, 44, 49] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [28, 44, 50] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 61] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [28, 47, 50] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [28, 49, 50] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [28, 49, 55] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 61] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [28, 50, 55] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 61] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [28, 50, 62] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 61, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [37, 38, 41] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [37, 38, 44] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [37, 38, 49] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [37, 38, 50] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [37, 38, 62] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [37, 41, 49] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [37, 41, 50] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [37, 44, 50] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [37, 44, 61] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [37, 49, 61] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [37, 49, 62] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [37, 50, 61] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [37, 50, 62] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [38, 41, 44] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [38, 41, 47] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [38, 41, 49] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [38, 41, 50] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [38, 41, 61] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [38, 41, 62] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [38, 44, 47] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [38, 44, 49] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [38, 44, 50] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [38, 44, 55] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [38, 44, 61] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [38, 44, 62] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [38, 47, 49] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [38, 47, 50] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [38, 47, 62] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [38, 49, 50] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [38, 49, 61] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [38, 49, 62] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [38, 50, 55] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [38, 50, 61] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [38, 50, 62] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [38, 55, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [41, 44, 49] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [41, 44, 50] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 61] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [41, 44, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [41, 49, 50] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [41, 49, 55] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [41, 49, 62] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [41, 50, 55] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 61] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [41, 50, 62] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 61] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [44, 49, 55] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 61] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [44, 50, 55] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 61] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 55, 61] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 61, 62] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 61] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 61] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 61] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 55, 61] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 55, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 61, 62] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 55, 61] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [50, 55, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 61, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5974 := (m.poolC false [5, 17] [48] 1 0 (by decide))
  have Z5990 := (m.poolC false [5, 29] [48] 1 0 (by decide))
  have Z5994 := (m.poolC false [5, 30] [48] 1 0 (by decide))
  have Z6006 := (m.poolC false [5, 39] [48] 1 0 (by decide))
  have Z6014 := (m.poolC false [5, 45] [48] 1 0 (by decide))
  have Z6018 := (m.poolC false [5, 46] [48] 1 0 (by decide))
  have Z6022 := (m.poolC false [5, 51] [48] 1 0 (by decide))
  have Z6026 := (m.poolC false [5, 63] [48] 1 0 (by decide))
  have Z6028 := (m.poolC false [5, 63] [60] 0 1 (by decide))
  have Z6077 := (m.poolC false [6, 39] [48] 0 0 (by decide))
  have Z6090 := (m.poolC false [6, 46] [48] 1 0 (by decide))
  have Z6098 := (m.poolC false [6, 63] [48] 1 0 (by decide))
  have Z6100 := (m.poolC false [6, 63] [60] 0 1 (by decide))
  have Z6130 := (m.poolC false [9, 29] [48] 1 0 (by decide))
  have Z6134 := (m.poolC false [9, 30] [48] 1 0 (by decide))
  have Z6142 := (m.poolC false [9, 34] [48] 1 0 (by decide))
  have Z6154 := (m.poolC false [9, 45] [48] 1 0 (by decide))
  have Z6158 := (m.poolC false [9, 46] [48] 1 0 (by decide))
  have Z6162 := (m.poolC false [9, 51] [48] 1 0 (by decide))
  have Z6165 := (m.poolC false [9, 63] [48] 0 0 (by decide))
  have Z6166 := (m.poolC false [9, 63] [48] 1 0 (by decide))
  have Z6168 := (m.poolC false [9, 63] [60] 0 1 (by decide))
  have Z6206 := (m.poolC false [10, 34] [48] 1 0 (by decide))
  have Z6214 := (m.poolC false [10, 43] [48] 1 0 (by decide))
  have Z6218 := (m.poolC false [10, 45] [48] 1 0 (by decide))
  have Z6222 := (m.poolC false [10, 46] [48] 1 0 (by decide))
  have Z6226 := (m.poolC false [10, 51] [48] 1 0 (by decide))
  have Z6230 := (m.poolC false [10, 63] [48] 1 0 (by decide))
  have Z6232 := (m.poolC false [10, 63] [60] 0 1 (by decide))
  have Z6254 := (m.poolC false [12, 29] [48] 1 0 (by decide))
  have Z6278 := (m.poolC false [12, 45] [48] 1 0 (by decide))
  have Z6290 := (m.poolC false [12, 63] [48] 1 0 (by decide))
  have Z6310 := (m.poolC false [15, 29] [48] 1 0 (by decide))
  have Z6314 := (m.poolC false [15, 30] [48] 1 0 (by decide))
  have Z6319 := (m.poolC false [15, 33] [60] 0 0 (by decide))
  have Z6334 := (m.poolC false [15, 45] [48] 1 0 (by decide))
  have Z6336 := (m.poolC false [15, 45] [60] 0 1 (by decide))
  have Z6338 := (m.poolC false [15, 46] [48] 1 0 (by decide))
  have Z6342 := (m.poolC false [15, 51] [48] 1 0 (by decide))
  have Z6346 := (m.poolC false [15, 63] [48] 1 0 (by decide))
  have Z6348 := (m.poolC false [15, 63] [60] 0 1 (by decide))
  have Z6370 := (m.poolC false [17, 33] [48] 1 0 (by decide))
  have Z6376 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6398 := (m.poolC false [17, 63] [48] 1 0 (by decide))
  have Z6400 := (m.poolC false [17, 63] [60] 0 1 (by decide))
  have Z6446 := (m.poolC false [18, 63] [48] 1 0 (by decide))
  have Z6448 := (m.poolC false [18, 63] [60] 0 1 (by decide))
  have Z6469 := (m.poolC false [23, 39] [48] 0 0 (by decide))
  have Z6480 := (m.poolC false [23, 45] [60] 0 1 (by decide))
  have Z6490 := (m.poolC false [23, 63] [48] 1 0 (by decide))
  have Z6492 := (m.poolC false [23, 63] [60] 0 1 (by decide))
  have Z6520 := (m.poolC false [27, 45] [60] 0 1 (by decide))
  have Z6530 := (m.poolC false [27, 63] [48] 1 0 (by decide))
  have Z6532 := (m.poolC false [27, 63] [60] 0 1 (by decide))
  have Z6554 := (m.poolC false [29, 45] [48] 1 0 (by decide))
  have Z6556 := (m.poolC false [29, 45] [60] 0 1 (by decide))
  have Z6562 := (m.poolC false [29, 51] [48] 1 0 (by decide))
  have Z6565 := (m.poolC false [29, 63] [48] 0 0 (by decide))
  have Z6566 := (m.poolC false [29, 63] [48] 1 0 (by decide))
  have Z6568 := (m.poolC false [29, 63] [60] 0 1 (by decide))
  have Z6590 := (m.poolC false [30, 46] [48] 1 0 (by decide))
  have Z6594 := (m.poolC false [30, 51] [48] 1 0 (by decide))
  have Z6598 := (m.poolC false [30, 63] [48] 1 0 (by decide))
  have Z6600 := (m.poolC false [30, 63] [60] 0 1 (by decide))
  have Z6602 := (m.poolC false [33, 34] [48] 1 0 (by decide))
  have Z6618 := (m.poolC false [33, 46] [48] 1 0 (by decide))
  have Z6626 := (m.poolC false [33, 63] [48] 1 0 (by decide))
  have Z6628 := (m.poolC false [33, 63] [60] 0 1 (by decide))
  have Z6630 := (m.poolC false [34, 39] [48] 1 0 (by decide))
  have Z6634 := (m.poolC false [34, 43] [48] 1 0 (by decide))
  have Z6642 := (m.poolC false [34, 46] [48] 1 0 (by decide))
  have Z6650 := (m.poolC false [34, 63] [48] 1 0 (by decide))
  have Z6652 := (m.poolC false [34, 63] [60] 0 1 (by decide))
  have Z6662 := (m.poolC false [39, 46] [48] 1 0 (by decide))
  have Z6663 := (m.poolC false [39, 46] [60] 0 0 (by decide))
  have Z6670 := (m.poolC false [39, 63] [48] 1 0 (by decide))
  have Z6672 := (m.poolC false [39, 63] [60] 0 1 (by decide))
  have Z6674 := (m.poolC false [43, 45] [48] 1 0 (by decide))
  have Z6678 := (m.poolC false [43, 46] [48] 1 0 (by decide))
  have Z6686 := (m.poolC false [43, 63] [48] 1 0 (by decide))
  have Z6688 := (m.poolC false [43, 63] [60] 0 1 (by decide))
  have Z6690 := (m.poolC false [45, 46] [48] 1 0 (by decide))
  have Z6698 := (m.poolC false [45, 63] [48] 1 0 (by decide))
  have Z6700 := (m.poolC false [45, 63] [60] 0 1 (by decide))
  have Z6706 := (m.poolC false [46, 63] [48] 1 0 (by decide))
  have Z6708 := (m.poolC false [46, 63] [60] 0 1 (by decide))
  have Z6710 := (m.poolC false [51, 63] [48] 1 0 (by decide))
  have Z6712 := (m.poolC false [51, 63] [60] 0 1 (by decide))
  have Z6722 := (m.poolC false [5, 6, 30] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [5, 6, 33] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [5, 6, 34] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [5, 6, 46] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [5, 9, 30] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [5, 9, 45] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [5, 9, 63] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [5, 10, 12] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [5, 10, 15] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [5, 10, 46] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [5, 12, 23] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [5, 12, 29] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [5, 12, 45] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [5, 12, 46] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [5, 12, 63] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [5, 15, 29] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [5, 15, 45] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [5, 15, 46] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [5, 17, 30] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [5, 17, 46] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [5, 27, 63] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [5, 29, 30] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [5, 29, 43] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [5, 29, 46] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [5, 29, 63] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [5, 30, 33] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [5, 30, 46] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [5, 30, 63] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [5, 33, 46] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [5, 34, 46] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [5, 34, 63] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [5, 43, 46] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [5, 45, 46] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [5, 45, 63] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [5, 46, 63] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [6, 9, 17] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [6, 9, 33] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [6, 9, 46] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [6, 9, 63] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [6, 10, 46] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [6, 10, 63] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [6, 15, 33] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [6, 18, 39] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [6, 18, 63] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [6, 27, 63] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [6, 29, 63] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [6, 30, 33] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [6, 30, 39] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [6, 30, 46] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [6, 33, 34] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [6, 33, 39] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [6, 33, 46] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [6, 33, 63] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [6, 34, 46] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [6, 34, 63] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [6, 43, 46] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [6, 43, 63] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [6, 45, 46] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [6, 45, 63] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [6, 46, 63] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [6, 51, 63] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 12, 23] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 29] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [9, 12, 30] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [9, 12, 33] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 12, 39] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 45] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [9, 12, 46] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 12, 63] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 29] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 45] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 15, 46] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [9, 17, 30] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 17, 45] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [9, 17, 63] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 23, 45] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [9, 23, 46] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 27, 63] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 29, 30] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 29, 34] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 29, 43] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 29, 46] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 29, 63] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [9, 30, 33] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 30, 45] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [9, 30, 46] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [9, 30, 51] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 30, 63] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [9, 33, 63] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 34, 46] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [9, 34, 63] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [9, 39, 46] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 43, 45] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 45, 46] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 45, 63] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 46, 63] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 51, 63] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [10, 12, 15] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [10, 15, 63] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [10, 17, 29] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [10, 23, 63] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [10, 29, 33] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 29, 34] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 29, 43] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 29, 46] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 29, 63] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [10, 33, 45] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [10, 33, 63] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [10, 39, 46] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 45, 46] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [10, 45, 63] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [10, 46, 63] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 23] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 29] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 45] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [12, 15, 46] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [12, 15, 63] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 23, 29] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [12, 23, 45] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [12, 23, 63] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [12, 27, 29] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [12, 27, 63] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [12, 29, 33] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 29, 43] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 29, 45] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [12, 29, 63] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [12, 39, 63] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [12, 45, 46] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [12, 45, 63] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [12, 46, 63] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [12, 51, 63] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [15, 17, 30] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [15, 17, 33] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [15, 18, 30] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [15, 18, 63] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 23, 29] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [15, 23, 45] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [15, 23, 63] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 27, 29] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 27, 63] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 29, 30] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 29, 43] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 29, 45] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 29, 46] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 29, 63] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [15, 30, 33] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [15, 30, 63] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [15, 34, 46] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 45, 46] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 45, 63] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [15, 46, 63] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 51, 63] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 30] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 29, 34] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 29, 43] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 29, 63] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 30, 33] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 30, 39] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [17, 30, 43] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 30, 63] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 33, 45] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 33, 63] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 34, 45] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [17, 46, 63] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 29, 63] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [18, 30, 33] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [18, 33, 63] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 34, 46] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [18, 39, 46] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 45, 46] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 46, 63] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 29, 63] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 30, 33] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 30, 63] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 33, 45] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [23, 34, 46] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 34, 63] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 43, 63] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [23, 45, 46] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 45, 63] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 46, 63] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [27, 29, 63] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [27, 30, 33] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [27, 30, 46] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [27, 30, 63] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [27, 33, 63] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [27, 46, 63] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [29, 30, 33] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [29, 30, 46] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [29, 30, 51] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [29, 30, 63] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [29, 33, 46] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [29, 33, 63] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [29, 34, 43] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [29, 34, 45] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [29, 34, 46] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [29, 34, 63] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [29, 39, 63] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [29, 43, 46] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [29, 43, 63] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [29, 45, 46] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [29, 45, 63] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [29, 46, 51] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [29, 46, 63] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [29, 51, 63] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [30, 33, 34] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [30, 33, 39] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [30, 33, 43] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [30, 33, 46] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [30, 33, 63] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [30, 39, 63] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [30, 43, 46] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [30, 45, 46] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [30, 45, 63] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [30, 46, 63] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [30, 51, 63] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 45] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [33, 34, 46] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [33, 43, 46] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [33, 43, 63] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [33, 45, 46] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [33, 45, 63] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [33, 46, 63] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 45, 46] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [34, 45, 51] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [34, 45, 63] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [34, 46, 63] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [39, 43, 46] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [39, 45, 46] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [39, 45, 63] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [39, 46, 63] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [43, 45, 46] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [43, 46, 63] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [45, 46, 63] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [46, 51, 63] [] 0 0 (by decide))
  intro h30 h32 h43 h46 h64 h78 h79 h86 h91 h96 h106 h111 h124 h128
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u43 := posOk (f:=f) (i:=43) ((cell (p:=z) (x:=42) (s:=0) (by decide) (by decide)).mpr h43)
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u79 := posOk (f:=f) (i:=79) ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mpr h79)
  have u86 := posOk (f:=f) (i:=86) ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mpr h86)
  have u91 := posOk (f:=f) (i:=91) ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mpr h91)
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u111 := negOk (f:=f) (i:=111) (fun eq => h111 ((cell (p:=z) (x:=46) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u4 := Z141
  have u68 := Z142
  have u15 := (R u79 Z705 79)
  have u22 := (R u86 Z1076 86)
  have u27 := (R u91 Z1341 91)
  have u107 := (R u43 Z2189 43)
  have u53 := Z2719
  have u117 := Z2720
  have u57 := Z2912
  have u121 := Z2913
  have u123 := (R u124 (R u121 (R u91 Z3029 91) 121) 124)
  have u60 := (R u124 Z3052 124)
  have good : Claims4 f s37389 := ⟨⟨⟨⟨⟨⟨(R u1 Z8 1),Z3680,(R (R (R Z7762 u30 30) u64 64) u128 128),(R u1 Z8 1)⟩,⟨(R u4 Z982 4),(R Z4573 u106 106),(R u4 Z982 4),(R u4 Z982 4)⟩,⟨(R u53 Z1885 53),Z5537,(R u53 Z1885 53),(R u53 Z1885 53)⟩,⟨(R u53 Z2722 53),Z6779,(R u53 Z2722 53),(R u53 Z2722 53)⟩⟩,⟨⟨(R u1 Z188 1),Z3835,(R u1 Z188 1),(R u1 Z188 1)⟩,⟨Z1160,Z4730,Z1160,Z1160⟩,⟨Z2030,(R Z5710 u106 106),Z2030,Z2030⟩,⟨Z2857,(R Z7028 u111 111),Z2857,Z2857⟩⟩,⟨⟨(R u65 Z424 65),(R Z4045 u78 78),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R u91 Z1375 91),(R Z4882 u78 78),(R u91 Z1375 91),(R u91 Z1375 91)⟩,⟨Z2242,Z5845,Z2242,Z2242⟩,⟨(R (R u124 (R Z3101 u123 123) 124) u128 128),(R (R Z7201 u64 64) u128 128),(R (R u124 (R Z3101 u123 123) 124) u128 128),(R (R u124 (R Z3101 u123 123) 124) u128 128)⟩⟩,⟨⟨(R (R Z677 u30 30) u46 46),Z4398,(R (R Z677 u30 30) u46 46),(R (R Z677 u30 30) u46 46)⟩,⟨(R u1 Z1663 1),Z5306,(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R u57 (R u53 Z2512 53) 57),(R (R Z6492 u64 64) u128 128),(R u57 (R u53 Z2512 53) 57),(R u57 (R u53 Z2512 53) 57)⟩,⟨Z3413,(R (R Z7500 u64 64) u128 128),Z3413,Z3413⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3716,(R (R Z7796 u64 64) u128 128),(R u65 Z29 65)⟩,⟨Z1023,Z4641,Z1023,Z1023⟩,⟨Z1931,Z5565,Z1931,Z1931⟩,⟨(R u117 Z2742 117),(R (R Z6828 u64 64) u128 128),(R u117 Z2742 117),(R u117 Z2742 117)⟩⟩,⟨⟨(R Z251 u22 22),Z3880,(R Z251 u22 22),(R Z251 u22 22)⟩,⟨(R u32 Z1202 32),(R Z4788 u78 78),(R u32 Z1202 32),(R u32 Z1202 32)⟩,⟨Z2056,Z5737,Z2056,Z2056⟩,⟨Z2908,(R Z7072 u30 30),Z2908,Z2908⟩⟩,⟨⟨(R Z490 u106 106),Z4234,(R Z490 u106 106),(R Z490 u106 106)⟩,⟨(R u124 (R u91 Z1430 91) 124),Z5194,(R u124 (R u91 Z1430 91) 124),(R u124 (R u91 Z1430 91) 124)⟩,⟨Z2328,Z5994,Z2328,Z2328⟩,⟨(R (R (R Z3182 u30 30) u46 46) u64 64),Z7295,(R (R (R Z3182 u30 30) u46 46) u64 64),(R (R (R Z3182 u30 30) u46 46) u64 64)⟩⟩,⟨⟨(R (R u79 Z757 79) u111 111),Z4482,(R (R u79 Z757 79) u111 111),(R (R u79 Z757 79) u111 111)⟩,⟨Z1735,Z5361,Z1735,Z1735⟩,⟨Z2585,(R (R Z6626 u64 64) u128 128),Z2585,Z2585⟩,⟨Z3469,Z7546,Z3469,Z3469⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z90 1) 4),Z3759,(R (R Z7827 u46 46) u111 111),(R u4 (R u1 Z90 1) 4)⟩,⟨(R u86 Z1107 86),Z4669,(R u86 Z1107 86),(R u86 Z1107 86)⟩,⟨Z1968,(R Z5653 u106 106),Z1968,Z1968⟩,⟨(R u53 Z2761 53),(R (R Z6868 u64 64) u128 128),(R u53 Z2761 53),(R u53 Z2761 53)⟩⟩,⟨⟨Z330,(R Z3984 u78 78),Z330,Z330⟩,⟨(R u121 (R u91 Z1265 91) 121),(R Z4822 u78 78),(R u121 (R u91 Z1265 91) 121),(R u121 (R u91 Z1265 91) 121)⟩,⟨Z2077,(R Z5768 u106 106),Z2077,Z2077⟩,⟨(R u121 Z2932 121),Z7113,(R u121 Z2932 121),(R u121 Z2932 121)⟩⟩,⟨⟨(R u4 Z564 4),Z4282,(R u4 Z564 4),(R u4 Z564 4)⟩,⟨Z1497,Z5234,Z1497,Z1497⟩,⟨(R (R Z2400 u78 78) u106 106),Z6162,(R (R Z2400 u78 78) u106 106),(R (R Z2400 u78 78) u106 106)⟩,⟨(R (R Z3259 u123 123) u128 128),(R (R (R Z7361 u30 30) u64 64) u128 128),(R (R Z3259 u123 123) u128 128),(R (R Z3259 u123 123) u128 128)⟩⟩,⟨⟨Z859,Z4521,Z859,Z859⟩,⟨(R Z1813 u107 107),Z5390,(R Z1813 u107 107),(R Z1813 u107 107)⟩,⟨Z2649,(R (R (R Z6698 u46 46) u64 64) u128 128),Z2649,Z2649⟩,⟨Z3547,Z7660,Z3547,Z3547⟩⟩⟩,⟨⟨⟨(R u68 Z166 68),Z3794,(R u68 Z166 68),(R u68 Z166 68)⟩,⟨(R u86 Z1126 86),Z4694,(R u86 Z1126 86),(R u86 Z1126 86)⟩,⟨Z2000,Z5682,Z2000,Z2000⟩,⟨(R u53 Z2817 53),Z6965,(R u53 Z2817 53),(R u53 Z2817 53)⟩⟩,⟨⟨(R u68 Z371 68),(R (R Z4012 u78 78) u106 106),(R u68 Z371 68),(R u68 Z371 68)⟩,⟨(R Z1311 u30 30),(R Z4854 u78 78),(R Z1311 u30 30),(R Z1311 u30 30)⟩,⟨(R Z2157 u46 46),Z5819,(R Z2157 u46 46),(R Z2157 u46 46)⟩,⟨(R u57 Z2956 57),Z7143,(R u57 Z2956 57),(R u57 Z2956 57)⟩⟩,⟨⟨Z609,Z4312,Z609,Z609⟩,⟨(R u79 Z1593 79),(R Z5273 u106 106),(R u79 Z1593 79),(R u79 Z1593 79)⟩,⟨(R (R Z2475 u46 46) u64 64),Z6319,(R (R Z2475 u46 46) u64 64),(R (R Z2475 u46 46) u64 64)⟩,⟨Z3352,(R (R Z7443 u64 64) u128 128),Z3352,Z3352⟩⟩,⟨⟨(R Z938 u27 27),Z4548,(R Z938 u27 27),(R Z938 u27 27)⟩,⟨(R u68 Z1848 68),Z5413,(R u68 Z1848 68),(R u68 Z1848 68)⟩,⟨Z2693,Z6742,Z2693,Z2693⟩,⟨Z3613,(R (R Z7711 u64 64) u128 128),Z3613,Z3613⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3689,(R (R (R (R Z7767 u30 30) u64 64) u111 111) u128 128),(R u1 Z15 1)⟩,⟨(R u4 Z989 4),(R Z4581 u106 106),(R u4 Z989 4),(R u4 Z989 4)⟩,⟨(R u117 Z1900 117),(R Z5543 u106 106),(R u117 Z1900 117),(R u117 Z1900 117)⟩,⟨(R u53 Z2727 53),Z6787,(R u53 Z2727 53),(R u53 Z2727 53)⟩⟩,⟨⟨(R u65 Z208 65),Z3841,(R u65 Z208 65),(R u65 Z208 65)⟩,⟨Z1165,(R Z4772 u78 78),Z1165,Z1165⟩,⟨Z2036,(R Z5715 u106 106),Z2036,Z2036⟩,⟨Z2878,(R (R (R Z7035 u64 64) u111 111) u128 128),Z2878,Z2878⟩⟩,⟨⟨(R u65 Z431 65),Z4190,(R u65 Z431 65),(R u65 Z431 65)⟩,⟨(R u91 Z1384 91),(R Z4887 u78 78),(R u91 Z1384 91),(R u91 Z1384 91)⟩,⟨(R Z2268 u60 60),Z5852,(R Z2268 u60 60),(R Z2268 u60 60)⟩,⟨(R u57 (R u53 Z3110 53) 57),(R Z7249 u30 30),(R u57 (R u53 Z3110 53) 57),(R u57 (R u53 Z3110 53) 57)⟩⟩,⟨⟨(R u79 Z734 79),Z4406,(R u79 Z734 79),(R u79 Z734 79)⟩,⟨(R u65 Z1694 65),Z5328,(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨(R u121 (R u117 Z2550 117) 121),(R (R Z6554 u30 30) u46 46),(R u121 (R u117 Z2550 117) 121),(R u121 (R u117 Z2550 117) 121)⟩,⟨Z3424,Z7520,Z3424,Z3424⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3722,Z7801,(R u65 Z33 65)⟩,⟨(R u117 (R u86 Z1053 86) 117),Z4646,(R u117 (R u86 Z1053 86) 117),(R u117 (R u86 Z1053 86) 117)⟩,⟨Z1947,Z5570,Z1947,Z1947⟩,⟨(R u117 Z2747 117),(R Z6842 u30 30),(R u117 Z2747 117),(R u117 Z2747 117)⟩⟩,⟨⟨(R u86 Z270 86),Z3884,(R u86 Z270 86),(R u86 Z270 86)⟩,⟨(R u86 Z1212 86),(R Z4793 u78 78),(R u86 Z1212 86),(R u86 Z1212 86)⟩,⟨Z2061,Z5743,Z2061,Z2061⟩,⟨(R u57 Z2914 57),(R Z7078 u46 46),(R u57 Z2914 57),(R u57 Z2914 57)⟩⟩,⟨⟨(R (R Z514 u15 15) u27 27),Z4248,(R (R Z514 u15 15) u27 27),(R (R Z514 u15 15) u27 27)⟩,⟨Z1458,Z5204,Z1458,Z1458⟩,⟨(R Z2345 u111 111),Z6022,(R Z2345 u111 111),(R Z2345 u111 111)⟩,⟨(R Z3205 u128 128),Z7301,(R Z3205 u128 128),(R Z3205 u128 128)⟩⟩,⟨⟨(R u32 Z774 32),Z4493,(R u32 Z774 32),(R u32 Z774 32)⟩,⟨(R Z1760 u106 106),Z5366,(R Z1760 u106 106),(R Z1760 u106 106)⟩,⟨Z2608,(R Z6642 u111 111),Z2608,Z2608⟩,⟨Z3475,(R (R Z7577 u64 64) u128 128),Z3475,Z3475⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z116 65) 68),Z3763,(R Z7834 u111 111),(R u68 (R u65 Z116 65) 68)⟩,⟨(R u86 Z1114 86),Z4673,(R u86 Z1114 86),(R u86 Z1114 86)⟩,⟨Z1973,Z5658,Z1973,Z1973⟩,⟨(R u117 (R u86 Z2783 86) 117),(R (R (R Z6880 u46 46) u64 64) u128 128),(R u117 (R u86 Z2783 86) 117),(R u117 (R u86 Z2783 86) 117)⟩⟩,⟨⟨(R u4 Z340 4),(R Z3993 u78 78),(R u4 Z340 4),(R u4 Z340 4)⟩,⟨(R u121 (R u91 Z1274 91) 121),(R (R Z4839 u78 78) u106 106),(R u121 (R u91 Z1274 91) 121),(R u121 (R u91 Z1274 91) 121)⟩,⟨Z2081,(R Z5773 u106 106),Z2081,Z2081⟩,⟨(R u121 Z2940 121),(R (R Z7127 u64 64) u128 128),(R u121 Z2940 121),(R u121 Z2940 121)⟩⟩,⟨⟨(R u68 Z580 68),Z4287,(R u68 Z580 68),(R u68 Z580 68)⟩,⟨Z1533,Z5251,Z1533,Z1533⟩,⟨(R u43 Z2406 43),Z6206,(R u43 Z2406 43),(R u43 Z2406 43)⟩,⟨Z3318,(R (R (R Z7396 u64 64) u111 111) u128 128),Z3318,Z3318⟩⟩,⟨⟨(R Z885 u22 22),Z4526,(R Z885 u22 22),(R Z885 u22 22)⟩,⟨(R Z1817 u107 107),Z5395,(R Z1817 u107 107),(R Z1817 u107 107)⟩,⟨(R Z2663 u123 123),(R (R Z6710 u64 64) u128 128),(R Z2663 u123 123),(R Z2663 u123 123)⟩,⟨Z3568,(R Z7670 u111 111),Z3568,Z3568⟩⟩⟩,⟨⟨⟨(R u68 Z170 68),Z3801,(R u68 Z170 68),(R u68 Z170 68)⟩,⟨Z1131,Z4704,Z1131,Z1131⟩,⟨Z2004,Z5689,Z2004,Z2004⟩,⟨(R u53 Z2821 53),(R (R Z6991 u64 64) u128 128),(R u53 Z2821 53),(R u53 Z2821 53)⟩⟩,⟨⟨(R u68 Z378 68),(R Z4024 u78 78),(R u68 Z378 68),(R u68 Z378 68)⟩,⟨Z1325,(R (R Z4860 u78 78) u106 106),Z1325,Z1325⟩,⟨(R Z2161 u46 46),Z5826,(R Z2161 u46 46),(R Z2161 u46 46)⟩,⟨(R u121 Z2977 121),(R (R Z7151 u64 64) u128 128),(R u121 Z2977 121),(R u121 Z2977 121)⟩⟩,⟨⟨(R u79 Z638 79),Z4380,(R u79 Z638 79),(R u79 Z638 79)⟩,⟨(R u91 Z1597 91),Z5287,(R u91 Z1597 91),(R u91 Z1597 91)⟩,⟨(R (R Z2480 u46 46) u64 64),Z6342,(R (R Z2480 u46 46) u64 64),(R (R Z2480 u46 46) u64 64)⟩,⟨Z3359,(R (R Z7450 u30 30) u111 111),Z3359,Z3359⟩⟩,⟨⟨Z947,Z4552,Z947,Z947⟩,⟨(R u68 Z1857 68),(R Z5522 u106 106),(R u68 Z1857 68),(R u68 Z1857 68)⟩,⟨Z2699,(R (R Z6747 u64 64) u128 128),Z2699,Z2699⟩,⟨Z3617,(R (R Z7738 u30 30) u111 111),Z3617,Z3617⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3694,Z7771,(R u65 Z21 65)⟩,⟨(R u68 Z1004 68),(R Z4588 u106 106),(R u68 Z1004 68),(R u68 Z1004 68)⟩,⟨(R u117 Z1909 117),(R Z5547 u106 106),(R u117 Z1909 117),(R u117 Z1909 117)⟩,⟨(R u53 Z2732 53),Z6797,(R u53 Z2732 53),(R u53 Z2732 53)⟩⟩,⟨⟨(R u65 Z218 65),Z3868,(R u65 Z218 65),(R u65 Z218 65)⟩,⟨Z1178,(R Z4777 u78 78),Z1178,Z1178⟩,⟨Z2044,Z5727,Z2044,Z2044⟩,⟨(R Z2883 u64 64),(R Z7058 u30 30),(R Z2883 u64 64),(R Z2883 u64 64)⟩⟩,⟨⟨Z453,Z4210,Z453,Z453⟩,⟨(R (R u91 Z1392 91) u123 123),(R Z4892 u78 78),(R (R u91 Z1392 91) u123 123),(R (R u91 Z1392 91) u123 123)⟩,⟨Z2295,Z5859,Z2295,Z2295⟩,⟨(R u121 (R u117 Z3136 117) 121),(R (R (R Z7256 u30 30) u64 64) u128 128),(R u121 (R u117 Z3136 117) 121),(R u121 (R u117 Z3136 117) 121)⟩⟩,⟨⟨(R u79 Z742 79),Z4414,(R u79 Z742 79),(R u79 Z742 79)⟩,⟨Z1706,Z5333,Z1706,Z1706⟩,⟨Z2573,(R (R (R Z6566 u30 30) u64 64) u128 128),Z2573,Z2573⟩,⟨Z3445,Z7531,Z3445,Z3445⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z37 1) 4),Z3733,(R (R Z7811 u64 64) u128 128),(R u4 (R u1 Z37 1) 4)⟩,⟨(R u117 Z1062 117),Z4652,(R u117 Z1062 117),(R u117 Z1062 117)⟩,⟨Z1951,Z5575,Z1951,Z1951⟩,⟨(R u117 Z2751 117),(R (R (R Z6847 u30 30) u64 64) u128 128),(R u117 Z2751 117),(R u117 Z2751 117)⟩⟩,⟨⟨(R Z302 u15 15),Z3926,(R Z302 u15 15),(R Z302 u15 15)⟩,⟨(R u86 Z1224 86),(R Z4798 u78 78),(R u86 Z1224 86),(R u86 Z1224 86)⟩,⟨Z2066,Z5749,Z2066,Z2066⟩,⟨(R u57 Z2920 57),(R Z7085 u30 30),(R u57 Z2920 57),(R u57 Z2920 57)⟩⟩,⟨⟨(R u4 Z548 4),Z4257,(R u4 Z548 4),(R u4 Z548 4)⟩,⟨(R Z1472 u30 30),Z5224,(R Z1472 u30 30),(R Z1472 u30 30)⟩,⟨Z2377,(R Z6090 u111 111),Z2377,Z2377⟩,⟨Z3209,(R Z7333 u30 30),Z3209,Z3209⟩⟩,⟨⟨(R u79 Z791 79),Z4505,(R u79 Z791 79),(R u79 Z791 79)⟩,⟨(R Z1764 u106 106),Z5371,(R Z1764 u106 106),(R Z1764 u106 106)⟩,⟨Z2613,(R Z6663 u111 111),Z2613,Z2613⟩,⟨Z3498,(R Z7615 u111 111),Z3498,Z3498⟩⟩⟩,⟨⟨⟨(R u4 Z158 4),Z3778,(R (R Z7843 u46 46) u111 111),(R u4 Z158 4)⟩,⟨(R u86 Z1118 86),Z4678,(R u86 Z1118 86),(R u86 Z1118 86)⟩,⟨Z1977,(R Z5664 u106 106),Z1977,Z1977⟩,⟨(R u117 Z2787 117),Z6893,(R u117 Z2787 117),(R u117 Z2787 117)⟩⟩,⟨⟨(R u4 Z347 4),(R Z4002 u78 78),(R u4 Z347 4),(R u4 Z347 4)⟩,⟨(R u121 Z1280 121),(R Z4844 u78 78),(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨(R u57 Z2089 57),(R Z5779 u106 106),(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨(R u121 Z2944 121),(R Z7132 u30 30),(R u121 Z2944 121),(R u121 Z2944 121)⟩⟩,⟨⟨(R u68 Z587 68),Z4294,(R u68 Z587 68),(R u68 Z587 68)⟩,⟨Z1553,Z5260,Z1553,Z1553⟩,⟨(R u43 Z2413 43),Z6226,(R u43 Z2413 43),(R u43 Z2413 43)⟩,⟨Z3325,(R (R Z7410 u64 64) u128 128),Z3325,Z3325⟩⟩,⟨⟨Z899,Z4533,Z899,Z899⟩,⟨(R u4 Z1827 4),Z5399,(R u4 Z1827 4),(R u4 Z1827 4)⟩,⟨Z2669,Z6724,Z2669,Z2669⟩,⟨Z3582,(R (R Z7682 u46 46) u111 111),Z3582,Z3582⟩⟩⟩,⟨⟨⟨(R u68 Z174 68),Z3823,(R u68 Z174 68),(R u68 Z174 68)⟩,⟨Z1143,Z4713,Z1143,Z1143⟩,⟨Z2013,Z5696,Z2013,Z2013⟩,⟨(R u117 Z2835 117),(R Z7006 u111 111),(R u117 Z2835 117),(R u117 Z2835 117)⟩⟩,⟨⟨(R u1 Z389 1),(R Z4029 u78 78),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨Z1336,(R (R Z4864 u78 78) u106 106),Z1336,Z1336⟩,⟨(R u43 Z2195 43),Z5831,(R u43 Z2195 43),(R u43 Z2195 43)⟩,⟨(R u57 (R u43 Z3011 43) 57),(R Z7160 u111 111),(R u57 (R u43 Z3011 43) 57),(R u57 (R u43 Z3011 43) 57)⟩⟩,⟨⟨Z645,Z4389,Z645,Z645⟩,⟨(R u32 Z1614 32),Z5292,(R u32 Z1614 32),(R u32 Z1614 32)⟩,⟨Z2498,Z6376,Z2498,Z2498⟩,⟨Z3376,(R Z7471 u111 111),Z3376,Z3376⟩⟩,⟨⟨Z956,(R Z4560 u106 106),Z956,Z956⟩,⟨(R u68 Z1863 68),Z5527,(R u68 Z1863 68),(R u68 Z1863 68)⟩,⟨Z2704,Z6767,Z2704,Z2704⟩,⟨Z3641,(R (R Z7745 u30 30) u111 111),Z3641,Z3641⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3710,(R Z7788 u111 111),(R u65 Z25 65)⟩,⟨(R u68 Z1012 68),Z4630,(R u68 Z1012 68),(R u68 Z1012 68)⟩,⟨(R u117 Z1917 117),Z5560,(R u117 Z1917 117),(R u117 Z1917 117)⟩,⟨(R u117 Z2738 117),Z6801,(R u117 Z2738 117),(R u117 Z2738 117)⟩⟩,⟨⟨Z237,Z3876,Z237,Z237⟩,⟨Z1182,(R Z4782 u78 78),Z1182,Z1182⟩,⟨Z2051,Z5732,Z2051,Z2051⟩,⟨Z2901,(R Z7064 u46 46),Z2901,Z2901⟩⟩,⟨⟨Z462,Z4223,Z462,Z462⟩,⟨(R u32 Z1406 32),(R Z4897 u78 78),(R u32 Z1406 32),(R u32 Z1406 32)⟩,⟨(R Z2319 u46 46),Z5868,(R Z2319 u46 46),(R Z2319 u46 46)⟩,⟨Z3158,(R Z7280 u111 111),Z3158,Z3158⟩⟩,⟨⟨(R (R u79 Z753 79) u111 111),Z4470,(R (R u79 Z753 79) u111 111),(R (R u79 Z753 79) u111 111)⟩,⟨Z1723,Z5352,Z1723,Z1723⟩,⟨Z2581,(R (R Z6598 u64 64) u128 128),Z2581,Z2581⟩,⟨Z3454,Z7539,Z3454,Z3454⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z63 65) 68),Z3739,(R (R Z7817 u64 64) u128 128),(R u68 (R u65 Z63 65) 68)⟩,⟨(R u117 Z1069 117),Z4658,(R u117 Z1069 117),(R u117 Z1069 117)⟩,⟨Z1959,Z5580,Z1959,Z1959⟩,⟨(R u53 Z2755 53),(R Z6859 u46 46),(R u53 Z2755 53),(R u53 Z2755 53)⟩⟩,⟨⟨(R u79 Z316 79),Z3967,(R u79 Z316 79),(R u79 Z316 79)⟩,⟨(R u57 Z1244 57),(R Z4818 u78 78),(R u57 Z1244 57),(R u57 Z1244 57)⟩,⟨Z2071,(R Z5763 u106 106),Z2071,Z2071⟩,⟨(R u57 Z2927 57),(R Z7091 u46 46),(R u57 Z2927 57),(R u57 Z2927 57)⟩⟩,⟨⟨(R u4 Z557 4),(R Z4273 u106 106),(R u4 Z557 4),(R u4 Z557 4)⟩,⟨Z1481,Z5229,Z1481,Z1481⟩,⟨(R (R Z2396 u78 78) u106 106),Z6134,(R (R Z2396 u78 78) u106 106),(R (R Z2396 u78 78) u106 106)⟩,⟨(R Z3234 u64 64),(R (R Z7352 u64 64) u128 128),(R Z3234 u64 64),(R Z3234 u64 64)⟩⟩,⟨⟨(R u1 Z814 1),Z4511,(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R u43 Z1782 43),(R Z5376 u106 106),(R u43 Z1782 43),(R u43 Z1782 43)⟩,⟨Z2634,(R Z6678 u111 111),Z2634,Z2634⟩,⟨Z3536,(R (R Z7642 u64 64) u128 128),Z3536,Z3536⟩⟩⟩,⟨⟨⟨(R u68 Z162 68),Z3786,(R u68 Z162 68),(R u68 Z162 68)⟩,⟨(R u86 Z1122 86),Z4689,(R u86 Z1122 86),(R u86 Z1122 86)⟩,⟨Z1986,(R Z5668 u106 106),Z1986,Z1986⟩,⟨(R u53 Z2807 53),(R (R Z6916 u64 64) u128 128),(R u53 Z2807 53),(R u53 Z2807 53)⟩⟩,⟨⟨(R u68 Z361 68),(R Z4007 u78 78),(R u68 Z361 68),(R u68 Z361 68)⟩,⟨Z1296,(R (R Z4849 u78 78) u106 106),Z1296,Z1296⟩,⟨(R u121 Z2126 121),(R Z5785 u106 106),(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨(R u57 Z2952 57),(R (R (R Z7136 u30 30) u64 64) u128 128),(R u57 Z2952 57),(R u57 Z2952 57)⟩⟩,⟨⟨Z595,Z4308,Z595,Z595⟩,⟨Z1568,Z5266,Z1568,Z1568⟩,⟨Z2459,(R Z6278 u46 46),Z2459,Z2459⟩,⟨Z3337,(R Z7430 u46 46),Z3337,Z3337⟩⟩,⟨⟨Z914,Z4540,Z914,Z914⟩,⟨(R u4 Z1834 4),Z5407,(R u4 Z1834 4),(R u4 Z1834 4)⟩,⟨Z2678,Z6736,Z2678,Z2678⟩,⟨Z3593,(R (R (R Z7696 u30 30) u64 64) u128 128),Z3593,Z3593⟩⟩⟩,⟨⟨⟨(R u1 Z181 1),Z3829,(R u1 Z181 1),(R u1 Z181 1)⟩,⟨Z1154,Z4718,Z1154,Z1154⟩,⟨Z2026,Z5703,Z2026,Z2026⟩,⟨(R u117 Z2845 117),(R (R Z7015 u64 64) u128 128),(R u117 Z2845 117),(R u117 Z2845 117)⟩⟩,⟨⟨(R u65 Z415 65),(R Z4034 u78 78),(R u65 Z415 65),(R u65 Z415 65)⟩,⟨(R u91 Z1368 91),(R Z4877 u78 78),(R u91 Z1368 91),(R u91 Z1368 91)⟩,⟨(R u43 Z2207 43),Z5839,(R u43 Z2207 43),(R u43 Z2207 43)⟩,⟨(R u124 Z3094 124),(R (R (R Z7169 u46 46) u64 64) u128 128),(R u124 Z3094 124),(R u124 Z3094 124)⟩⟩,⟨⟨Z657,Z4394,Z657,Z657⟩,⟨(R (R u32 (R Z1629 u30 30) 32) u64 64),Z5297,(R (R u32 (R Z1629 u30 30) 32) u64 64),(R (R u32 (R Z1629 u30 30) 32) u64 64)⟩,⟨(R (R Z2504 u111 111) u128 128),(R (R Z6448 u64 64) u128 128),(R (R Z2504 u111 111) u128 128),(R (R Z2504 u111 111) u128 128)⟩,⟨Z3386,(R (R (R Z7487 u64 64) u111 111) u128 128),Z3386,Z3386⟩⟩,⟨⟨Z970,(R Z4566 u106 106),Z970,Z970⟩,⟨(R u53 Z1874 53),(R Z5532 u106 106),(R u53 Z1874 53),(R u53 Z1874 53)⟩,⟨(R u124 Z2709 124),Z6773,(R u124 Z2709 124),(R u124 Z2709 124)⟩,⟨Z3674,(R (R Z7751 u30 30) u111 111),Z3674,Z3674⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3683,(R (R (R Z7763 u30 30) u46 46) u111 111),(R u1 Z9 1)⟩,⟨(R u4 Z984 4),(R Z4574 u106 106),(R u4 Z984 4),(R u4 Z984 4)⟩,⟨(R u53 Z1888 53),Z5538,(R u53 Z1888 53),(R u53 Z1888 53)⟩,⟨(R u53 Z2724 53),Z6781,(R u53 Z2724 53),(R u53 Z2724 53)⟩⟩,⟨⟨(R u65 Z202 65),Z3837,(R u65 Z202 65),(R u65 Z202 65)⟩,⟨Z1161,Z4732,Z1161,Z1161⟩,⟨Z2032,(R Z5711 u106 106),Z2032,Z2032⟩,⟨Z2859,(R (R Z7030 u64 64) u128 128),Z2859,Z2859⟩⟩,⟨⟨(R u65 Z427 65),(R Z4046 u78 78),(R u65 Z427 65),(R u65 Z427 65)⟩,⟨(R u91 Z1378 91),(R Z4883 u78 78),(R u91 Z1378 91),(R u91 Z1378 91)⟩,⟨(R u43 Z2243 43),Z5846,(R u43 Z2243 43),(R u43 Z2243 43)⟩,⟨(R u124 (R Z3102 u123 123) 124),(R Z7205 u30 30),(R u124 (R Z3102 u123 123) 124),(R u124 (R Z3102 u123 123) 124)⟩⟩,⟨⟨(R (R Z678 u30 30) u46 46),Z4402,(R (R Z678 u30 30) u46 46),(R (R Z678 u30 30) u46 46)⟩,⟨(R u1 Z1677 1),Z5308,(R u1 Z1677 1),(R u1 Z1677 1)⟩,⟨(R u57 (R u53 Z2518 53) 57),(R Z6520 u46 46),(R u57 (R u53 Z2518 53) 57),(R u57 (R u53 Z2518 53) 57)⟩,⟨Z3415,Z7504,Z3415,Z3415⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3718,Z7797,(R u65 Z30 65)⟩,⟨(R u53 Z1038 53),Z4642,(R u53 Z1038 53),(R u53 Z1038 53)⟩,⟨Z1937,Z5566,Z1937,Z1937⟩,⟨(R u117 Z2743 117),(R Z6829 u30 30),(R u117 Z2743 117),(R u117 Z2743 117)⟩⟩,⟨⟨(R Z254 u22 22),Z3881,(R Z254 u22 22),(R Z254 u22 22)⟩,⟨(R Z1205 u22 22),(R (R Z4789 u78 78) u106 106),(R Z1205 u22 22),(R Z1205 u22 22)⟩,⟨Z2058,Z5738,Z2058,Z2058⟩,⟨(R Z2909 u128 128),Z7073,(R Z2909 u128 128),(R Z2909 u128 128)⟩⟩,⟨⟨(R (R Z491 u78 78) u106 106),Z4238,(R (R Z491 u78 78) u106 106),(R (R Z491 u78 78) u106 106)⟩,⟨(R u124 Z1435 124),Z5197,(R u124 Z1435 124),(R u124 Z1435 124)⟩,⟨Z2330,Z6006,Z2330,Z2330⟩,⟨(R (R Z3183 u30 30) u46 46),(R Z7297 u30 30),(R (R Z3183 u30 30) u46 46),(R (R Z3183 u30 30) u46 46)⟩⟩,⟨⟨Z758,Z4484,Z758,Z758⟩,⟨Z1739,Z5362,Z1739,Z1739⟩,⟨Z2601,(R (R Z6628 u64 64) u128 128),Z2601,Z2601⟩,⟨Z3470,(R Z7548 u46 46),Z3470,Z3470⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z91 1) 4),Z3760,(R Z7828 u46 46),(R u4 (R u1 Z91 1) 4)⟩,⟨(R u86 Z1108 86),Z4670,(R u86 Z1108 86),(R u86 Z1108 86)⟩,⟨Z1970,Z5655,Z1970,Z1970⟩,⟨(R u117 Z2780 117),(R (R Z6873 u64 64) u128 128),(R u117 Z2780 117),(R u117 Z2780 117)⟩⟩,⟨⟨Z334,(R Z3985 u78 78),Z334,Z334⟩,⟨(R u121 Z1268 121),(R Z4824 u78 78),(R u121 Z1268 121),(R u121 Z1268 121)⟩,⟨Z2078,(R Z5769 u106 106),Z2078,Z2078⟩,⟨(R u121 Z2933 121),(R Z7114 u46 46),(R u121 Z2933 121),(R u121 Z2933 121)⟩⟩,⟨⟨(R u4 Z566 4),Z4284,(R u4 Z566 4),(R u4 Z566 4)⟩,⟨Z1498,Z5247,Z1498,Z1498⟩,⟨(R u43 Z2402 43),(R (R Z6165 u64 64) u128 128),(R u43 Z2402 43),(R u43 Z2402 43)⟩,⟨(R (R (R Z3260 u111 111) u123 123) u128 128),(R (R Z7387 u64 64) u128 128),(R (R (R Z3260 u111 111) u123 123) u128 128),(R (R (R Z3260 u111 111) u123 123) u128 128)⟩⟩,⟨⟨Z864,Z4522,Z864,Z864⟩,⟨Z1814,Z5391,Z1814,Z1814⟩,⟨Z2658,(R (R (R Z6700 u46 46) u64 64) u128 128),Z2658,Z2658⟩,⟨Z3550,Z7661,Z3550,Z3550⟩⟩⟩,⟨⟨⟨(R u68 Z167 68),Z3795,(R u68 Z167 68),(R u68 Z167 68)⟩,⟨(R u86 Z1127 86),Z4695,(R u86 Z1127 86),(R u86 Z1127 86)⟩,⟨Z2001,Z5683,Z2001,Z2001⟩,⟨(R u53 Z2818 53),(R (R Z6970 u64 64) u128 128),(R u53 Z2818 53),(R u53 Z2818 53)⟩⟩,⟨⟨(R u68 Z372 68),(R Z4017 u78 78),(R u68 Z372 68),(R u68 Z372 68)⟩,⟨(R Z1313 u30 30),(R Z4855 u78 78),(R Z1313 u30 30),(R Z1313 u30 30)⟩,⟨(R Z2158 u46 46),Z5821,(R Z2158 u46 46),(R Z2158 u46 46)⟩,⟨(R u124 (R u121 Z2973 121) 124),(R (R Z7144 u64 64) u128 128),(R u124 (R u121 Z2973 121) 124),(R u124 (R u121 Z2973 121) 124)⟩⟩,⟨⟨(R Z620 u15 15),Z4373,(R Z620 u15 15),(R Z620 u15 15)⟩,⟨Z1594,(R Z5275 u106 106),Z1594,Z1594⟩,⟨(R (R Z2477 u46 46) u64 64),(R Z6334 u46 46),(R (R Z2477 u46 46) u64 64),(R (R Z2477 u46 46) u64 64)⟩,⟨Z3353,(R Z7444 u30 30),Z3353,Z3353⟩⟩,⟨⟨Z940,Z4549,Z940,Z940⟩,⟨(R u68 Z1851 68),Z5414,(R u68 Z1851 68),(R u68 Z1851 68)⟩,⟨(R u124 Z2694 124),(R Z6744 u46 46),(R u124 Z2694 124),(R u124 Z2694 124)⟩,⟨Z3614,(R Z7715 u111 111),Z3614,Z3614⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3690,(R (R (R Z7768 u30 30) u64 64) u128 128),(R u1 Z17 1)⟩,⟨(R u4 Z990 4),(R Z4582 u106 106),(R u4 Z990 4),(R u4 Z990 4)⟩,⟨(R u117 Z1903 117),(R Z5544 u106 106),(R u117 Z1903 117),(R u117 Z1903 117)⟩,⟨(R u53 Z2728 53),(R Z6789 u46 46),(R u53 Z2728 53),(R u53 Z2728 53)⟩⟩,⟨⟨(R u65 Z212 65),Z3854,(R u65 Z212 65),(R u65 Z212 65)⟩,⟨Z1173,(R Z4773 u78 78),Z1173,Z1173⟩,⟨Z2038,(R Z5716 u106 106),Z2038,Z2038⟩,⟨(R Z2880 u64 64),(R (R Z7036 u64 64) u128 128),(R Z2880 u64 64),(R Z2880 u64 64)⟩⟩,⟨⟨Z436,Z4198,Z436,Z436⟩,⟨(R (R u91 Z1389 91) u123 123),(R Z4888 u78 78),(R (R u91 Z1389 91) u123 123),(R (R u91 Z1389 91) u123 123)⟩,⟨(R u124 Z2285 124),Z5855,(R u124 Z2285 124),(R u124 Z2285 124)⟩,⟨(R u57 (R u53 Z3116 53) 57),(R Z7250 u30 30),(R u57 (R u53 Z3116 53) 57),(R u57 (R u53 Z3116 53) 57)⟩⟩,⟨⟨(R u79 Z736 79),Z4407,(R u79 Z736 79),(R u79 Z736 79)⟩,⟨(R u65 Z1698 65),Z5329,(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨(R u121 (R u117 Z2551 117) 121),(R (R Z6556 u30 30) u46 46),(R u121 (R u117 Z2551 117) 121),(R u121 (R u117 Z2551 117) 121)⟩,⟨Z3425,(R Z7524 u30 30),Z3425,Z3425⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3726,(R Z7805 u111 111),(R u65 Z34 65)⟩,⟨(R u117 (R u86 Z1056 86) 117),Z4647,(R u117 (R u86 Z1056 86) 117),(R u117 (R u86 Z1056 86) 117)⟩,⟨(R Z1948 u46 46),Z5571,(R Z1948 u46 46),(R Z1948 u46 46)⟩,⟨(R u117 Z2748 117),(R Z6843 u30 30),(R u117 Z2748 117),(R u117 Z2748 117)⟩⟩,⟨⟨(R Z276 u78 78),Z3885,(R Z276 u78 78),(R Z276 u78 78)⟩,⟨Z1215,(R Z4794 u78 78),Z1215,Z1215⟩,⟨Z2062,Z5745,Z2062,Z2062⟩,⟨(R u57 Z2916 57),(R Z7079 u111 111),(R u57 Z2916 57),(R u57 Z2916 57)⟩⟩,⟨⟨(R u91 (R u79 Z525 79) 91),Z4250,(R u91 (R u79 Z525 79) 91),(R u91 (R u79 Z525 79) 91)⟩,⟨(R Z1469 u30 30),Z5206,(R Z1469 u30 30),(R Z1469 u30 30)⟩,⟨Z2346,(R (R Z6026 u64 64) u128 128),Z2346,Z2346⟩,⟨(R Z3206 u128 128),(R Z7303 u46 46),(R Z3206 u128 128),(R Z3206 u128 128)⟩⟩,⟨⟨(R u32 Z777 32),Z4494,(R u32 Z777 32),(R u32 Z777 32)⟩,⟨Z1761,Z5367,Z1761,Z1761⟩,⟨Z2609,(R (R Z6650 u64 64) u128 128),Z2609,Z2609⟩,⟨Z3488,(R (R (R Z7596 u30 30) u64 64) u128 128),Z3488,Z3488⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z117 65) 68),Z3764,(R (R Z7837 u46 46) u111 111),(R u68 (R u65 Z117 65) 68)⟩,⟨(R u86 Z1115 86),Z4674,(R u86 Z1115 86),(R u86 Z1115 86)⟩,⟨Z1974,Z5659,Z1974,Z1974⟩,⟨(R u117 Z2784 117),(R (R (R Z6882 u64 64) u111 111) u128 128),(R u117 Z2784 117),(R u117 Z2784 117)⟩⟩,⟨⟨(R u4 Z341 4),(R Z3994 u78 78),(R u4 Z341 4),(R u4 Z341 4)⟩,⟨(R u121 (R u91 Z1276 91) 121),(R Z4841 u78 78),(R u121 (R u91 Z1276 91) 121),(R u121 (R u91 Z1276 91) 121)⟩,⟨Z2082,(R Z5774 u106 106),Z2082,Z2082⟩,⟨(R u121 Z2941 121),(R Z7128 u30 30),(R u121 Z2941 121),(R u121 Z2941 121)⟩⟩,⟨⟨(R u68 Z581 68),Z4290,(R u68 Z581 68),(R u68 Z581 68)⟩,⟨(R u86 Z1535 86),Z5256,(R u86 Z1535 86),(R u86 Z1535 86)⟩,⟨(R u43 Z2407 43),Z6214,(R u43 Z2407 43),(R u43 Z2407 43)⟩,⟨Z3319,(R (R Z7397 u64 64) u128 128),Z3319,Z3319⟩⟩,⟨⟨(R Z887 u22 22),Z4528,(R Z887 u22 22),(R Z887 u22 22)⟩,⟨Z1818,Z5396,Z1818,Z1818⟩,⟨(R Z2665 u123 123),(R (R Z6712 u64 64) u128 128),(R Z2665 u123 123),(R Z2665 u123 123)⟩,⟨Z3569,(R (R Z7672 u64 64) u128 128),Z3569,Z3569⟩⟩⟩,⟨⟨⟨(R u68 Z171 68),Z3806,(R u68 Z171 68),(R u68 Z171 68)⟩,⟨Z1135,Z4705,Z1135,Z1135⟩,⟨Z2007,Z5691,Z2007,Z2007⟩,⟨(R u53 Z2822 53),(R (R (R Z7000 u30 30) u64 64) u128 128),(R u53 Z2822 53),(R u53 Z2822 53)⟩⟩,⟨⟨(R u68 Z379 68),(R Z4026 u78 78),(R u68 Z379 68),(R u68 Z379 68)⟩,⟨Z1326,(R (R Z4861 u78 78) u106 106),Z1326,Z1326⟩,⟨(R Z2162 u46 46),Z5827,(R Z2162 u46 46),(R Z2162 u46 46)⟩,⟨(R u121 Z2979 121),Z7152,(R u121 Z2979 121),(R u121 Z2979 121)⟩⟩,⟨⟨(R u79 Z639 79),(R Z4381 u106 106),(R u79 Z639 79),(R u79 Z639 79)⟩,⟨(R u91 (R u79 Z1598 79) 91),Z5288,(R u91 (R u79 Z1598 79) 91),(R u91 (R u79 Z1598 79) 91)⟩,⟨Z2491,(R (R Z6346 u64 64) u128 128),Z2491,Z2491⟩,⟨Z3372,(R (R (R Z7452 u30 30) u64 64) u128 128),Z3372,Z3372⟩⟩,⟨⟨Z950,(R Z4557 u106 106),Z950,Z950⟩,⟨(R u68 Z1859 68),Z5524,(R u68 Z1859 68),(R u68 Z1859 68)⟩,⟨(R u124 Z2700 124),Z6748,(R u124 Z2700 124),(R u124 Z2700 124)⟩,⟨Z3619,(R Z7739 u30 30),Z3619,Z3619⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3696,(R Z7773 u111 111),(R u65 Z22 65)⟩,⟨(R u68 Z1006 68),Z4622,(R u68 Z1006 68),(R u68 Z1006 68)⟩,⟨(R u117 Z1911 117),(R Z5549 u106 106),(R u117 Z1911 117),(R u117 Z1911 117)⟩,⟨(R u53 Z2735 53),Z6798,(R u53 Z2735 53),(R u53 Z2735 53)⟩⟩,⟨⟨(R u65 Z219 65),Z3873,(R u65 Z219 65),(R u65 Z219 65)⟩,⟨Z1179,(R Z4778 u78 78),Z1179,Z1179⟩,⟨Z2046,Z5728,Z2046,Z2046⟩,⟨Z2891,Z7059,Z2891,Z2891⟩⟩,⟨⟨Z456,(R Z4213 u106 106),Z456,Z456⟩,⟨(R (R u91 Z1393 91) u123 123),(R Z4893 u78 78),(R (R u91 Z1393 91) u123 123),(R (R u91 Z1393 91) u123 123)⟩,⟨Z2308,Z5862,Z2308,Z2308⟩,⟨(R u121 (R u117 Z3142 117) 121),(R Z7268 u46 46),(R u121 (R u117 Z3142 117) 121),(R u121 (R u117 Z3142 117) 121)⟩⟩,⟨⟨(R u79 Z743 79),Z4416,(R u79 Z743 79),(R u79 Z743 79)⟩,⟨Z1712,Z5336,Z1712,Z1712⟩,⟨Z2576,(R (R (R Z6568 u30 30) u64 64) u128 128),Z2576,Z2576⟩,⟨Z3446,Z7533,Z3446,Z3446⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z38 1) 4),Z3735,(R (R Z7812 u46 46) u111 111),(R u4 (R u1 Z38 1) 4)⟩,⟨(R u117 Z1064 117),Z4653,(R u117 Z1064 117),(R u117 Z1064 117)⟩,⟨Z1952,Z5576,Z1952,Z1952⟩,⟨(R u117 Z2752 117),Z6848,(R u117 Z2752 117),(R u117 Z2752 117)⟩⟩,⟨⟨(R Z303 u15 15),(R Z3934 u106 106),(R Z303 u15 15),(R Z303 u15 15)⟩,⟨(R Z1233 u96 96),(R Z4814 u78 78),(R Z1233 u96 96),(R Z1233 u96 96)⟩,⟨Z2067,Z5752,Z2067,Z2067⟩,⟨(R u57 Z2921 57),Z7086,(R u57 Z2921 57),(R u57 Z2921 57)⟩⟩,⟨⟨(R u4 Z551 4),Z4258,(R u4 Z551 4),(R u4 Z551 4)⟩,⟨Z1473,(R Z5225 u106 106),Z1473,Z1473⟩,⟨Z2382,(R (R Z6098 u64 64) u128 128),Z2382,Z2382⟩,⟨Z3211,(R Z7339 u46 46),Z3211,Z3211⟩⟩,⟨⟨(R u79 Z793 79),Z4506,(R u79 Z793 79),(R u79 Z793 79)⟩,⟨Z1765,Z5372,Z1765,Z1765⟩,⟨Z2618,(R (R Z6670 u64 64) u128 128),Z2618,Z2618⟩,⟨Z3501,(R Z7620 u111 111),Z3501,Z3501⟩⟩⟩,⟨⟨⟨(R u68 Z159 68),Z3780,(R (R (R Z7847 u64 64) u111 111) u128 128),(R u68 Z159 68)⟩,⟨(R u86 Z1119 86),Z4685,(R u86 Z1119 86),(R u86 Z1119 86)⟩,⟨Z1981,(R Z5665 u106 106),Z1981,Z1981⟩,⟨(R u117 (R u86 Z2788 86) 117),(R Z6898 u111 111),(R u117 (R u86 Z2788 86) 117),(R u117 (R u86 Z2788 86) 117)⟩⟩,⟨⟨(R u4 Z351 4),(R Z4003 u78 78),(R u4 Z351 4),(R u4 Z351 4)⟩,⟨Z1288,(R Z4845 u78 78),Z1288,Z1288⟩,⟨(R u57 Z2091 57),(R Z5781 u106 106),(R u57 Z2091 57),(R u57 Z2091 57)⟩,⟨(R (R u121 Z2945 121) u123 123),(R (R Z7133 u30 30) u46 46),(R (R u121 Z2945 121) u123 123),(R (R u121 Z2945 121) u123 123)⟩⟩,⟨⟨(R u68 Z589 68),Z4298,(R u68 Z589 68),(R u68 Z589 68)⟩,⟨(R u32 Z1555 32),Z5261,(R u32 Z1555 32),(R u32 Z1555 32)⟩,⟨Z2415,(R (R Z6230 u64 64) u128 128),Z2415,Z2415⟩,⟨Z3331,Z7414,Z3331,Z3331⟩⟩,⟨⟨(R u86 Z901 86),Z4534,(R u86 Z901 86),(R u86 Z901 86)⟩,⟨(R u4 Z1828 4),Z5401,(R u4 Z1828 4),(R u4 Z1828 4)⟩,⟨Z2670,(R Z6728 u111 111),Z2670,Z2670⟩,⟨Z3585,(R (R (R Z7684 u46 46) u64 64) u128 128),Z3585,Z3585⟩⟩⟩,⟨⟨⟨Z175,Z3826,Z175,Z175⟩,⟨Z1146,Z4714,Z1146,Z1146⟩,⟨Z2022,Z5697,Z2022,Z2022⟩,⟨(R u117 Z2836 117),Z7009,(R u117 Z2836 117),(R u117 Z2836 117)⟩⟩,⟨⟨(R u1 Z392 1),(R Z4030 u78 78),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨Z1337,(R (R Z4866 u78 78) u106 106),Z1337,Z1337⟩,⟨(R u43 Z2196 43),Z5833,(R u43 Z2196 43),(R u43 Z2196 43)⟩,⟨(R u57 (R u43 Z3013 43) 57),(R (R Z7162 u64 64) u128 128),(R u57 (R u43 Z3013 43) 57),(R u57 (R u43 Z3013 43) 57)⟩⟩,⟨⟨(R Z650 u78 78),Z4390,(R Z650 u78 78),(R Z650 u78 78)⟩,⟨(R u32 Z1623 32),Z5293,(R u32 Z1623 32),(R u32 Z1623 32)⟩,⟨(R (R Z2501 u111 111) u128 128),(R (R Z6398 u64 64) u128 128),(R (R Z2501 u111 111) u128 128),(R (R Z2501 u111 111) u128 128)⟩,⟨Z3382,(R (R Z7478 u64 64) u128 128),Z3382,Z3382⟩⟩,⟨⟨(R u91 Z958 91),(R Z4562 u106 106),(R u91 Z958 91),(R u91 Z958 91)⟩,⟨(R u68 Z1864 68),Z5528,(R u68 Z1864 68),(R u68 Z1864 68)⟩,⟨Z2705,(R Z6769 u30 30),Z2705,Z2705⟩,⟨Z3665,(R (R (R Z7747 u30 30) u64 64) u128 128),Z3665,Z3665⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3712,(R (R Z7791 u46 46) u111 111),(R u65 Z26 65)⟩,⟨(R u68 Z1013 68),Z4633,(R u68 Z1013 68),(R u68 Z1013 68)⟩,⟨Z1919,Z5561,Z1919,Z1919⟩,⟨(R u117 Z2739 117),(R Z6803 u111 111),(R u117 Z2739 117),(R u117 Z2739 117)⟩⟩,⟨⟨Z243,Z3877,Z243,Z243⟩,⟨(R u32 Z1187 32),(R Z4783 u78 78),(R u32 Z1187 32),(R u32 Z1187 32)⟩,⟨Z2052,Z5733,Z2052,Z2052⟩,⟨Z2904,(R Z7065 u111 111),Z2904,Z2904⟩⟩,⟨⟨Z464,Z4226,Z464,Z464⟩,⟨(R (R Z1418 u27 27) u60 60),(R Z4899 u78 78),(R (R Z1418 u27 27) u60 60),(R (R Z1418 u27 27) u60 60)⟩,⟨(R Z2320 u46 46),Z5871,(R Z2320 u46 46),(R Z2320 u46 46)⟩,⟨(R (R Z3179 u46 46) u64 64),(R (R Z7287 u46 46) u111 111),(R (R Z3179 u46 46) u64 64),(R (R Z3179 u46 46) u64 64)⟩⟩,⟨⟨(R (R u79 Z754 79) u111 111),(R Z4473 u106 106),(R (R u79 Z754 79) u111 111),(R (R u79 Z754 79) u111 111)⟩,⟨Z1726,(R Z5353 u106 106),Z1726,Z1726⟩,⟨Z2582,(R (R Z6600 u64 64) u128 128),Z2582,Z2582⟩,⟨Z3455,(R Z7542 u46 46),Z3455,Z3455⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z64 65) 68),Z3741,Z7821,(R u68 (R u65 Z64 65) 68)⟩,⟨(R u86 Z1103 86),Z4660,(R u86 Z1103 86),(R u86 Z1103 86)⟩,⟨Z1961,Z5582,Z1961,Z1961⟩,⟨(R u53 Z2756 53),(R Z6860 u111 111),(R u53 Z2756 53),(R u53 Z2756 53)⟩⟩,⟨⟨(R u79 Z321 79),(R Z3981 u78 78),(R u79 Z321 79),(R u79 Z321 79)⟩,⟨(R u57 Z1245 57),(R Z4819 u78 78),(R u57 Z1245 57),(R u57 Z1245 57)⟩,⟨Z2072,(R Z5764 u106 106),Z2072,Z2072⟩,⟨(R u57 Z2928 57),Z7093,(R u57 Z2928 57),(R u57 Z2928 57)⟩⟩,⟨⟨(R u4 Z560 4),(R Z4274 u106 106),(R u4 Z560 4),(R u4 Z560 4)⟩,⟨Z1487,Z5230,Z1487,Z1487⟩,⟨(R (R Z2397 u78 78) u106 106),Z6142,(R (R Z2397 u78 78) u106 106),(R (R Z2397 u78 78) u106 106)⟩,⟨(R Z3235 u64 64),(R Z7354 u30 30),(R Z3235 u64 64),(R Z3235 u64 64)⟩⟩,⟨⟨(R u65 Z840 65),Z4512,(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z1792,(R Z5378 u106 106),Z1792,Z1792⟩,⟨Z2635,(R (R Z6686 u64 64) u128 128),Z2635,Z2635⟩,⟨Z3538,(R (R (R Z7651 u30 30) u64 64) u128 128),Z3538,Z3538⟩⟩⟩,⟨⟨⟨(R u68 Z163 68),Z3787,(R u68 Z163 68),(R u68 Z163 68)⟩,⟨(R u86 Z1123 86),Z4690,(R u86 Z1123 86),(R u86 Z1123 86)⟩,⟨Z1992,(R Z5670 u106 106),Z1992,Z1992⟩,⟨(R u53 Z2808 53),Z6938,(R u53 Z2808 53),(R u53 Z2808 53)⟩⟩,⟨⟨(R u68 Z365 68),(R Z4008 u78 78),(R u68 Z365 68),(R u68 Z365 68)⟩,⟨Z1302,(R Z4851 u78 78),Z1302,Z1302⟩,⟨(R u121 Z2128 121),(R Z5788 u106 106),(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨(R u57 Z2953 57),Z7137,(R u57 Z2953 57),(R u57 Z2953 57)⟩⟩,⟨⟨Z599,Z4309,Z599,Z599⟩,⟨(R u91 Z1590 91),Z5267,(R u91 Z1590 91),(R u91 Z1590 91)⟩,⟨Z2461,(R (R Z6290 u64 64) u128 128),Z2461,Z2461⟩,⟨Z3339,(R (R Z7433 u64 64) u128 128),Z3339,Z3339⟩⟩,⟨⟨Z917,Z4545,Z917,Z917⟩,⟨(R u4 Z1836 4),Z5408,(R u4 Z1836 4),(R u4 Z1836 4)⟩,⟨(R Z2690 u60 60),(R Z6738 u30 30),(R Z2690 u60 60),(R Z2690 u60 60)⟩,⟨Z3594,Z7697,Z3594,Z3594⟩⟩⟩,⟨⟨⟨(R u1 Z182 1),Z3830,(R u1 Z182 1),(R u1 Z182 1)⟩,⟨Z1156,Z4719,Z1156,Z1156⟩,⟨(R Z2027 u111 111),Z5704,(R Z2027 u111 111),(R Z2027 u111 111)⟩,⟨(R u117 Z2846 117),(R Z7019 u111 111),(R u117 Z2846 117),(R u117 Z2846 117)⟩⟩,⟨⟨(R u65 Z418 65),(R Z4036 u78 78),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R u91 Z1370 91),(R Z4878 u78 78),(R u91 Z1370 91),(R u91 Z1370 91)⟩,⟨(R u43 Z2210 43),Z5841,(R u43 Z2210 43),(R u43 Z2210 43)⟩,⟨(R u124 Z3098 124),(R (R (R Z7171 u64 64) u111 111) u128 128),(R u124 Z3098 124),(R u124 Z3098 124)⟩⟩,⟨⟨Z663,Z4395,Z663,Z663⟩,⟨(R (R u32 (R Z1630 u30 30) 32) u64 64),Z5302,(R (R u32 (R Z1630 u30 30) 32) u64 64),(R (R u32 (R Z1630 u30 30) 32) u64 64)⟩,⟨(R (R Z2505 u111 111) u128 128),Z6469,(R (R Z2505 u111 111) u128 128),(R (R Z2505 u111 111) u128 128)⟩,⟨Z3388,(R (R Z7488 u64 64) u128 128),Z3388,Z3388⟩⟩,⟨⟨(R u4 Z973 4),(R Z4568 u106 106),(R u4 Z973 4),(R u4 Z973 4)⟩,⟨(R u53 Z1877 53),Z5534,(R u53 Z1877 53),(R u53 Z1877 53)⟩,⟨(R u124 Z2710 124),(R Z6775 u46 46),(R u124 Z2710 124),(R u124 Z2710 124)⟩,⟨Z3675,(R (R (R Z7753 u30 30) u64 64) u128 128),Z3675,Z3675⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z12 1),Z3684,(R (R (R (R Z7765 u30 30) u46 46) u64 64) u128 128),(R u1 Z12 1)⟩,⟨(R u4 Z986 4),(R Z4575 u106 106),(R u4 Z986 4),(R u4 Z986 4)⟩,⟨(R u53 Z1891 53),Z5540,(R u53 Z1891 53),(R u53 Z1891 53)⟩,⟨(R u53 Z2725 53),(R Z6783 u30 30),(R u53 Z2725 53),(R u53 Z2725 53)⟩⟩,⟨⟨(R u65 Z206 65),Z3839,(R u65 Z206 65),(R u65 Z206 65)⟩,⟨Z1163,(R Z4768 u78 78),Z1163,Z1163⟩,⟨Z2033,(R Z5712 u106 106),Z2033,Z2033⟩,⟨Z2865,(R (R Z7031 u46 46) u111 111),Z2865,Z2865⟩⟩,⟨⟨(R u65 Z428 65),(R Z4047 u78 78),(R u65 Z428 65),(R u65 Z428 65)⟩,⟨(R u91 Z1379 91),(R Z4884 u78 78),(R u91 Z1379 91),(R u91 Z1379 91)⟩,⟨(R u43 Z2246 43),Z5848,(R u43 Z2246 43),(R u43 Z2246 43)⟩,⟨(R (R u124 (R Z3103 u123 123) 124) u128 128),Z7220,(R (R u124 (R Z3103 u123 123) 124) u128 128),(R (R u124 (R Z3103 u123 123) 124) u128 128)⟩⟩,⟨⟨(R u79 Z732 79),Z4404,(R u79 Z732 79),(R u79 Z732 79)⟩,⟨(R u65 Z1689 65),Z5309,(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨(R u121 (R u117 Z2538 117) 121),(R (R Z6530 u64 64) u128 128),(R u121 (R u117 Z2538 117) 121),(R u121 (R u117 Z2538 117) 121)⟩,⟨Z3417,(R (R Z7511 u64 64) u128 128),Z3417,Z3417⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3719,(R Z7799 u46 46),(R u65 Z31 65)⟩,⟨(R u53 Z1041 53),Z4644,(R u53 Z1041 53),(R u53 Z1041 53)⟩,⟨(R Z1945 u46 46),Z5567,(R Z1945 u46 46),(R Z1945 u46 46)⟩,⟨(R u117 Z2744 117),(R (R Z6838 u64 64) u128 128),(R u117 Z2744 117),(R u117 Z2744 117)⟩⟩,⟨⟨(R u86 Z257 86),Z3882,(R u86 Z257 86),(R u86 Z257 86)⟩,⟨(R u86 Z1209 86),(R Z4791 u78 78),(R u86 Z1209 86),(R u86 Z1209 86)⟩,⟨Z2059,Z5741,Z2059,Z2059⟩,⟨(R Z2910 u128 128),Z7074,(R Z2910 u128 128),(R Z2910 u128 128)⟩⟩,⟨⟨(R (R Z492 u78 78) u106 106),Z4245,(R (R Z492 u78 78) u106 106),(R (R Z492 u78 78) u106 106)⟩,⟨(R u124 Z1436 124),Z5200,(R u124 Z1436 124),(R u124 Z1436 124)⟩,⟨(R Z2342 u111 111),(R Z6014 u46 46),(R Z2342 u111 111),(R Z2342 u111 111)⟩,⟨(R (R (R Z3184 u30 30) u46 46) u64 64),Z7298,(R (R (R Z3184 u30 30) u46 46) u64 64),(R (R (R Z3184 u30 30) u46 46) u64 64)⟩⟩,⟨⟨(R u32 Z770 32),Z4486,(R u32 Z770 32),(R u32 Z770 32)⟩,⟨Z1744,(R Z5363 u106 106),Z1744,Z1744⟩,⟨Z2602,Z6630,Z2602,Z2602⟩,⟨Z3471,Z7559,Z3471,Z3471⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z92 1) 4),Z3761,(R (R (R Z7829 u46 46) u64 64) u128 128),(R u4 (R u1 Z92 1) 4)⟩,⟨(R u86 Z1110 86),Z4671,(R u86 Z1110 86),(R u86 Z1110 86)⟩,⟨Z1971,Z5656,Z1971,Z1971⟩,⟨(R u117 Z2781 117),(R Z6875 u111 111),(R u117 Z2781 117),(R u117 Z2781 117)⟩⟩,⟨⟨(R u4 Z335 4),(R Z3986 u78 78),(R u4 Z335 4),(R u4 Z335 4)⟩,⟨(R u121 Z1270 121),(R Z4825 u78 78),(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨Z2079,(R Z5770 u106 106),Z2079,Z2079⟩,⟨(R u121 Z2934 121),(R Z7115 u111 111),(R u121 Z2934 121),(R u121 Z2934 121)⟩⟩,⟨⟨(R u68 Z574 68),Z4285,(R u68 Z574 68),(R u68 Z574 68)⟩,⟨Z1499,(R Z5248 u106 106),Z1499,Z1499⟩,⟨Z2403,(R (R Z6166 u64 64) u128 128),Z2403,Z2403⟩,⟨(R (R Z3263 u111 111) u123 123),(R (R Z7392 u46 46) u111 111),(R (R Z3263 u111 111) u123 123),(R (R Z3263 u111 111) u123 123)⟩⟩,⟨⟨Z873,Z4523,Z873,Z873⟩,⟨(R Z1815 u107 107),Z5392,(R Z1815 u107 107),(R Z1815 u107 107)⟩,⟨(R Z2660 u123 123),(R (R (R Z6706 u64 64) u111 111) u128 128),(R Z2660 u123 123),(R Z2660 u123 123)⟩,⟨Z3563,(R Z7663 u46 46),Z3563,Z3563⟩⟩⟩,⟨⟨⟨(R u68 Z168 68),Z3799,(R u68 Z168 68),(R u68 Z168 68)⟩,⟨(R u86 Z1128 86),Z4701,(R u86 Z1128 86),(R u86 Z1128 86)⟩,⟨Z2002,Z5685,Z2002,Z2002⟩,⟨(R u53 Z2819 53),Z6976,(R u53 Z2819 53),(R u53 Z2819 53)⟩⟩,⟨⟨(R u68 Z373 68),(R Z4020 u78 78),(R u68 Z373 68),(R u68 Z373 68)⟩,⟨(R Z1314 u30 30),(R Z4857 u78 78),(R Z1314 u30 30),(R Z1314 u30 30)⟩,⟨(R Z2159 u46 46),Z5822,(R Z2159 u46 46),(R Z2159 u46 46)⟩,⟨(R u124 (R u121 Z2974 121) 124),Z7145,(R u124 (R u121 Z2974 121) 124),(R u124 (R u121 Z2974 121) 124)⟩⟩,⟨⟨(R Z621 u15 15),Z4374,(R Z621 u15 15),(R Z621 u15 15)⟩,⟨(R u79 Z1595 79),(R Z5276 u106 106),(R u79 Z1595 79),(R u79 Z1595 79)⟩,⟨(R (R Z2478 u46 46) u64 64),(R Z6336 u46 46),(R (R Z2478 u46 46) u64 64),(R (R Z2478 u46 46) u64 64)⟩,⟨Z3355,(R Z7448 u30 30),Z3355,Z3355⟩⟩,⟨⟨(R Z942 u27 27),Z4550,(R Z942 u27 27),(R Z942 u27 27)⟩,⟨(R u68 Z1853 68),Z5417,(R u68 Z1853 68),(R u68 Z1853 68)⟩,⟨(R u124 Z2697 124),(R Z6745 u111 111),(R u124 Z2697 124),(R u124 Z2697 124)⟩,⟨Z3615,(R (R (R Z7731 u64 64) u111 111) u128 128),Z3615,Z3615⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3691,Z7769,(R u1 Z18 1)⟩,⟨(R u68 Z999 68),(R Z4585 u106 106),(R u68 Z999 68),(R u68 Z999 68)⟩,⟨(R u117 Z1905 117),(R Z5545 u106 106),(R u117 Z1905 117),(R u117 Z1905 117)⟩,⟨(R u53 Z2729 53),(R Z6790 u111 111),(R u53 Z2729 53),(R u53 Z2729 53)⟩⟩,⟨⟨(R u65 Z213 65),Z3861,(R u65 Z213 65),(R u65 Z213 65)⟩,⟨Z1176,(R (R Z4774 u78 78) u106 106),Z1176,Z1176⟩,⟨Z2040,Z5725,Z2040,Z2040⟩,⟨(R Z2881 u64 64),Z7038,(R Z2881 u64 64),(R Z2881 u64 64)⟩⟩,⟨⟨Z440,Z4200,Z440,Z440⟩,⟨(R (R u91 Z1390 91) u123 123),(R Z4889 u78 78),(R (R u91 Z1390 91) u123 123),(R (R u91 Z1390 91) u123 123)⟩,⟨(R u124 Z2287 124),Z5856,(R u124 Z2287 124),(R u124 Z2287 124)⟩,⟨(R u57 (R u53 Z3122 53) 57),(R Z7252 u30 30),(R u57 (R u53 Z3122 53) 57),(R u57 (R u53 Z3122 53) 57)⟩⟩,⟨⟨(R u79 Z737 79),Z4408,(R u79 Z737 79),(R u79 Z737 79)⟩,⟨(R u65 Z1700 65),(R Z5330 u106 106),(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨Z2560,(R Z6562 u30 30),Z2560,Z2560⟩,⟨Z3427,(R Z7526 u30 30),Z3427,Z3427⟩⟩⟩,⟨⟨⟨Z35,Z3727,(R (R Z7807 u64 64) u128 128),Z35⟩,⟨(R u117 (R u86 Z1058 86) 117),Z4648,(R u117 (R u86 Z1058 86) 117),(R u117 (R u86 Z1058 86) 117)⟩,⟨(R Z1949 u46 46),Z5572,(R Z1949 u46 46),(R Z1949 u46 46)⟩,⟨(R u117 Z2749 117),(R (R Z6844 u30 30) u46 46),(R u117 Z2749 117),(R u117 Z2749 117)⟩⟩,⟨⟨Z281,Z3886,Z281,Z281⟩,⟨Z1218,(R Z4795 u78 78),Z1218,Z1218⟩,⟨Z2064,Z5746,Z2064,Z2064⟩,⟨(R u57 Z2917 57),(R (R Z7081 u64 64) u128 128),(R u57 Z2917 57),(R u57 Z2917 57)⟩⟩,⟨⟨(R u91 (R u79 Z531 79) 91),Z4251,(R u91 (R u79 Z531 79) 91),(R u91 (R u79 Z531 79) 91)⟩,⟨(R Z1470 u30 30),Z5207,(R Z1470 u30 30),(R Z1470 u30 30)⟩,⟨(R Z2347 u111 111),(R (R Z6028 u64 64) u128 128),(R Z2347 u111 111),(R Z2347 u111 111)⟩,⟨(R Z3207 u128 128),(R Z7304 u111 111),(R Z3207 u128 128),(R Z3207 u128 128)⟩⟩,⟨⟨(R u32 Z778 32),Z4497,(R u32 Z778 32),(R u32 Z778 32)⟩,⟨(R Z1762 u106 106),Z5368,(R Z1762 u106 106),(R Z1762 u106 106)⟩,⟨Z2610,(R (R Z6652 u64 64) u128 128),Z2610,Z2610⟩,⟨Z3489,Z7597,Z3489,Z3489⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z118 65) 68),Z3775,(R (R (R Z7839 u46 46) u64 64) u128 128),(R u68 (R u65 Z118 65) 68)⟩,⟨(R u86 Z1116 86),Z4676,(R u86 Z1116 86),(R u86 Z1116 86)⟩,⟨Z1975,Z5661,Z1975,Z1975⟩,⟨(R u117 Z2785 117),(R (R Z6883 u64 64) u128 128),(R u117 Z2785 117),(R u117 Z2785 117)⟩⟩,⟨⟨(R u4 Z345 4),(R Z3996 u78 78),(R u4 Z345 4),(R u4 Z345 4)⟩,⟨(R u121 (R u91 Z1277 91) 121),(R Z4842 u78 78),(R u121 (R u91 Z1277 91) 121),(R u121 (R u91 Z1277 91) 121)⟩,⟨Z2083,(R Z5775 u106 106),Z2083,Z2083⟩,⟨(R u121 Z2942 121),(R Z7129 u30 30),(R u121 Z2942 121),(R u121 Z2942 121)⟩⟩,⟨⟨(R u68 Z583 68),Z4291,(R u68 Z583 68),(R u68 Z583 68)⟩,⟨(R u86 Z1544 86),Z5257,(R u86 Z1544 86),(R u86 Z1544 86)⟩,⟨Z2409,(R Z6218 u46 46),Z2409,Z2409⟩,⟨Z3321,Z7402,Z3321,Z3321⟩⟩,⟨⟨(R u86 Z895 86),Z4530,(R u86 Z895 86),(R u86 Z895 86)⟩,⟨(R u4 Z1822 4),Z5397,(R u4 Z1822 4),(R u4 Z1822 4)⟩,⟨Z2666,Z6722,Z2666,Z2666⟩,⟨Z3570,(R (R Z7677 u64 64) u128 128),Z3570,Z3570⟩⟩⟩,⟨⟨⟨(R u68 Z172 68),Z3808,(R u68 Z172 68),(R u68 Z172 68)⟩,⟨Z1137,Z4706,Z1137,Z1137⟩,⟨Z2009,Z5692,Z2009,Z2009⟩,⟨(R u117 Z2833 117),Z7001,(R u117 Z2833 117),(R u117 Z2833 117)⟩⟩,⟨⟨Z384,(R Z4027 u78 78),Z384,Z384⟩,⟨Z1330,(R (R Z4862 u78 78) u106 106),Z1330,Z1330⟩,⟨(R u43 Z2190 43),Z5828,(R u43 Z2190 43),(R u43 Z2190 43)⟩,⟨(R u121 Z2981 121),(R Z7155 u111 111),(R u121 Z2981 121),(R u121 Z2981 121)⟩⟩,⟨⟨(R u79 Z640 79),(R Z4382 u106 106),(R u79 Z640 79),(R u79 Z640 79)⟩,⟨(R u32 Z1611 32),Z5290,(R u32 Z1611 32),(R u32 Z1611 32)⟩,⟨Z2493,(R (R Z6348 u64 64) u128 128),Z2493,Z2493⟩,⟨Z3373,Z7453,Z3373,Z3373⟩⟩,⟨⟨(R u91 Z952 91),(R Z4558 u106 106),(R u91 Z952 91),(R u91 Z952 91)⟩,⟨(R u68 Z1860 68),Z5525,(R u68 Z1860 68),(R u68 Z1860 68)⟩,⟨(R u124 Z2701 124),Z6749,(R u124 Z2701 124),(R u124 Z2701 124)⟩,⟨Z3620,(R (R (R Z7740 u30 30) u64 64) u128 128),Z3620,Z3620⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3707,(R (R Z7775 u64 64) u128 128),(R u65 Z23 65)⟩,⟨(R u68 Z1008 68),Z4626,(R u68 Z1008 68),(R u68 Z1008 68)⟩,⟨(R u117 Z1913 117),(R Z5550 u106 106),(R u117 Z1913 117),(R u117 Z1913 117)⟩,⟨(R u53 Z2736 53),Z6799,(R u53 Z2736 53),(R u53 Z2736 53)⟩⟩,⟨⟨Z225,Z3874,Z225,Z225⟩,⟨Z1180,(R Z4779 u78 78),Z1180,Z1180⟩,⟨Z2047,Z5730,Z2047,Z2047⟩,⟨Z2892,Z7060,Z2892,Z2892⟩⟩,⟨⟨Z459,(R Z4214 u106 106),Z459,Z459⟩,⟨Z1394,(R Z4894 u78 78),Z1394,Z1394⟩,⟨(R Z2316 u46 46),Z5864,(R Z2316 u46 46),(R Z2316 u46 46)⟩,⟨(R u121 (R u117 Z3148 117) 121),(R (R Z7271 u64 64) u128 128),(R u121 (R u117 Z3148 117) 121),(R u121 (R u117 Z3148 117) 121)⟩⟩,⟨⟨(R u79 Z745 79),Z4418,(R u79 Z745 79),(R u79 Z745 79)⟩,⟨Z1717,Z5338,Z1717,Z1717⟩,⟨Z2579,(R Z6590 u111 111),Z2579,Z2579⟩,⟨Z3451,Z7534,Z3451,Z3451⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z39 1) 4),Z3737,(R (R (R Z7814 u46 46) u64 64) u128 128),(R u4 (R u1 Z39 1) 4)⟩,⟨(R u117 Z1065 117),Z4654,(R u117 Z1065 117),(R u117 Z1065 117)⟩,⟨Z1954,Z5577,Z1954,Z1954⟩,⟨Z2753,(R Z6853 u111 111),Z2753,Z2753⟩⟩,⟨⟨(R Z306 u15 15),Z3954,(R Z306 u15 15),(R Z306 u15 15)⟩,⟨Z1235,(R Z4815 u78 78),Z1235,Z1235⟩,⟨Z2068,(R Z5761 u106 106),Z2068,Z2068⟩,⟨(R u57 Z2922 57),Z7087,(R u57 Z2922 57),(R u57 Z2922 57)⟩⟩,⟨⟨(R u4 Z554 4),Z4266,(R u4 Z554 4),(R u4 Z554 4)⟩,⟨Z1475,Z5227,Z1475,Z1475⟩,⟨Z2388,(R (R Z6100 u64 64) u128 128),Z2388,Z2388⟩,⟨(R Z3232 u64 64),(R (R Z7342 u64 64) u128 128),(R Z3232 u64 64),(R Z3232 u64 64)⟩⟩,⟨⟨(R (R Z810 u78 78) u96 96),Z4509,(R (R Z810 u78 78) u96 96),(R (R Z810 u78 78) u96 96)⟩,⟨Z1771,(R Z5374 u106 106),Z1771,Z1771⟩,⟨Z2622,(R (R Z6672 u64 64) u128 128),Z2622,Z2622⟩,⟨Z3503,(R (R Z7627 u46 46) u111 111),Z3503,Z3503⟩⟩⟩,⟨⟨⟨(R u68 Z160 68),Z3782,(R (R (R (R Z7850 u46 46) u64 64) u111 111) u128 128),(R u68 Z160 68)⟩,⟨(R u86 Z1120 86),Z4686,(R u86 Z1120 86),(R u86 Z1120 86)⟩,⟨Z1982,(R Z5666 u106 106),Z1982,Z1982⟩,⟨(R u117 (R u86 Z2789 86) 117),(R (R Z6900 u64 64) u128 128),(R u117 (R u86 Z2789 86) 117),(R u117 (R u86 Z2789 86) 117)⟩⟩,⟨⟨(R u4 Z352 4),(R Z4004 u78 78),(R u4 Z352 4),(R u4 Z352 4)⟩,⟨Z1290,(R Z4847 u78 78),Z1290,Z1290⟩,⟨(R u57 Z2093 57),(R Z5782 u106 106),(R u57 Z2093 57),(R u57 Z2093 57)⟩,⟨Z2946,(R (R Z7134 u30 30) u111 111),Z2946,Z2946⟩⟩,⟨⟨(R u68 Z590 68),Z4305,(R u68 Z590 68),(R u68 Z590 68)⟩,⟨(R u32 Z1557 32),Z5263,(R u32 Z1557 32),(R u32 Z1557 32)⟩,⟨(R u43 Z2418 43),(R (R Z6232 u64 64) u128 128),(R u43 Z2418 43),(R u43 Z2418 43)⟩,⟨Z3333,(R (R Z7422 u64 64) u128 128),Z3333,Z3333⟩⟩,⟨⟨(R u86 Z903 86),Z4536,(R u86 Z903 86),(R u86 Z903 86)⟩,⟨(R u4 Z1831 4),Z5402,(R u4 Z1831 4),(R u4 Z1831 4)⟩,⟨Z2672,Z6732,Z2672,Z2672⟩,⟨Z3589,(R (R (R Z7686 u64 64) u111 111) u128 128),Z3589,Z3589⟩⟩⟩,⟨⟨⟨(R u1 Z176 1),Z3827,(R u1 Z176 1),(R u1 Z176 1)⟩,⟨Z1151,Z4716,Z1151,Z1151⟩,⟨(R Z2024 u111 111),Z5700,(R Z2024 u111 111),(R Z2024 u111 111)⟩,⟨(R u117 Z2843 117),Z7010,(R u117 Z2843 117),(R u117 Z2843 117)⟩⟩,⟨⟨(R u1 Z396 1),(R Z4032 u78 78),(R u1 Z396 1),(R u1 Z396 1)⟩,⟨Z1338,(R (R Z4867 u78 78) u106 106),Z1338,Z1338⟩,⟨(R u43 Z2198 43),Z5834,(R u43 Z2198 43),(R u43 Z2198 43)⟩,⟨(R u124 Z3092 124),(R Z7163 u46 46),(R u124 Z3092 124),(R u124 Z3092 124)⟩⟩,⟨⟨Z653,Z4392,Z653,Z653⟩,⟨(R u32 (R Z1627 u30 30) 32),Z5294,(R u32 (R Z1627 u30 30) 32),(R u32 (R Z1627 u30 30) 32)⟩,⟨(R Z2502 u111 111),(R (R Z6400 u64 64) u128 128),(R Z2502 u111 111),(R Z2502 u111 111)⟩,⟨Z3384,(R (R Z7483 u46 46) u111 111),Z3384,Z3384⟩⟩,⟨⟨(R u91 Z961 91),(R Z4564 u106 106),(R u91 Z961 91),(R u91 Z961 91)⟩,⟨Z1865,Z5530,Z1865,Z1865⟩,⟨(R u124 Z2706 124),Z6770,(R u124 Z2706 124),(R u124 Z2706 124)⟩,⟨Z3671,(R Z7749 u30 30),Z3671,Z3671⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3713,(R (R (R Z7793 u46 46) u64 64) u128 128),(R u65 Z27 65)⟩,⟨(R u68 Z1015 68),Z4634,(R u68 Z1015 68),(R u68 Z1015 68)⟩,⟨Z1924,Z5562,Z1924,Z1924⟩,⟨(R u117 Z2740 117),(R (R Z6805 u64 64) u128 128),(R u117 Z2740 117),(R u117 Z2740 117)⟩⟩,⟨⟨(R Z249 u22 22),Z3878,(R Z249 u22 22),(R Z249 u22 22)⟩,⟨(R u32 Z1191 32),(R Z4785 u78 78),(R u32 Z1191 32),(R u32 Z1191 32)⟩,⟨Z2054,Z5734,Z2054,Z2054⟩,⟨(R Z2906 u128 128),(R (R Z7067 u64 64) u128 128),(R Z2906 u128 128),(R Z2906 u128 128)⟩⟩,⟨⟨(R Z487 u78 78),Z4230,(R Z487 u78 78),(R Z487 u78 78)⟩,⟨(R u124 (R u91 Z1424 91) 124),(R Z4900 u78 78),(R u124 (R u91 Z1424 91) 124),(R u124 (R u91 Z1424 91) 124)⟩,⟨Z2321,Z5974,Z2321,Z2321⟩,⟨(R (R Z3180 u30 30) u64 64),(R (R (R Z7289 u46 46) u64 64) u128 128),(R (R Z3180 u30 30) u64 64),(R (R Z3180 u30 30) u64 64)⟩⟩,⟨⟨(R (R u79 Z755 79) u111 111),(R Z4474 u106 106),(R (R u79 Z755 79) u111 111),(R (R u79 Z755 79) u111 111)⟩,⟨Z1729,Z5355,Z1729,Z1729⟩,⟨Z2583,Z6602,Z2583,Z2583⟩,⟨Z3456,Z7544,Z3456,Z3456⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z65 65) 68),Z3756,(R (R Z7822 u64 64) u128 128),(R u68 (R u65 Z65 65) 68)⟩,⟨(R u86 Z1104 86),Z4666,(R u86 Z1104 86),(R u86 Z1104 86)⟩,⟨Z1965,Z5583,Z1965,Z1965⟩,⟨(R u53 Z2758 53),(R (R Z6862 u64 64) u128 128),(R u53 Z2758 53),(R u53 Z2758 53)⟩⟩,⟨⟨(R u79 Z322 79),(R Z3982 u78 78),(R u79 Z322 79),(R u79 Z322 79)⟩,⟨(R u57 Z1253 57),(R Z4820 u78 78),(R u57 Z1253 57),(R u57 Z1253 57)⟩,⟨Z2073,(R Z5766 u106 106),Z2073,Z2073⟩,⟨(R u57 Z2929 57),(R (R Z7094 u64 64) u128 128),(R u57 Z2929 57),(R u57 Z2929 57)⟩⟩,⟨⟨(R u4 Z561 4),(R Z4275 u106 106),(R u4 Z561 4),(R u4 Z561 4)⟩,⟨Z1495,Z5231,Z1495,Z1495⟩,⟨(R Z2398 u78 78),(R Z6154 u46 46),(R Z2398 u78 78),(R Z2398 u78 78)⟩,⟨Z3237,(R Z7357 u30 30),Z3237,Z3237⟩⟩,⟨⟨(R u65 Z845 65),(R Z4513 u106 106),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨Z1797,(R Z5380 u106 106),Z1797,Z1797⟩,⟨Z2639,(R (R Z6688 u64 64) u128 128),Z2639,Z2639⟩,⟨Z3540,Z7652,Z3540,Z3540⟩⟩⟩,⟨⟨⟨(R u68 Z164 68),Z3789,(R u68 Z164 68),(R u68 Z164 68)⟩,⟨(R u86 Z1124 86),Z4692,(R u86 Z1124 86),(R u86 Z1124 86)⟩,⟨Z1995,(R Z5671 u106 106),Z1995,Z1995⟩,⟨(R u53 Z2809 53),(R (R Z6945 u64 64) u128 128),(R u53 Z2809 53),(R u53 Z2809 53)⟩⟩,⟨⟨(R u68 Z366 68),(R (R Z4009 u78 78) u106 106),(R u68 Z366 68),(R u68 Z366 68)⟩,⟨Z1304,(R Z4852 u78 78),Z1304,Z1304⟩,⟨(R (R Z2131 u106 106) u107 107),Z5817,(R (R Z2131 u106 106) u107 107),(R (R Z2131 u106 106) u107 107)⟩,⟨(R u57 Z2954 57),(R Z7141 u46 46),(R u57 Z2954 57),(R u57 Z2954 57)⟩⟩,⟨⟨Z605,Z4310,Z605,Z605⟩,⟨(R u91 (R u79 Z1591 79) 91),(R Z5269 u106 106),(R u91 (R u79 Z1591 79) 91),(R u91 (R u79 Z1591 79) 91)⟩,⟨Z2463,(R Z6310 u30 30),Z2463,Z2463⟩,⟨Z3341,(R Z7434 u30 30),Z3341,Z3341⟩⟩,⟨⟨Z924,Z4546,Z924,Z924⟩,⟨(R u4 Z1837 4),Z5410,(R u4 Z1837 4),(R u4 Z1837 4)⟩,⟨(R Z2691 u60 60),Z6739,(R Z2691 u60 60),(R Z2691 u60 60)⟩,⟨Z3595,(R Z7702 u111 111),Z3595,Z3595⟩⟩⟩,⟨⟨⟨(R u1 Z186 1),Z3831,(R u1 Z186 1),(R u1 Z186 1)⟩,⟨Z1157,Z4720,Z1157,Z1157⟩,⟨(R Z2028 u111 111),Z5707,(R Z2028 u111 111),(R Z2028 u111 111)⟩,⟨(R u117 Z2847 117),(R (R Z7021 u64 64) u128 128),(R u117 Z2847 117),(R u117 Z2847 117)⟩⟩,⟨⟨(R u65 Z421 65),(R Z4042 u78 78),(R u65 Z421 65),(R u65 Z421 65)⟩,⟨(R u91 Z1372 91),(R Z4879 u78 78),(R u91 Z1372 91),(R u91 Z1372 91)⟩,⟨(R u43 Z2212 43),Z5842,(R u43 Z2212 43),(R u43 Z2212 43)⟩,⟨(R (R u124 (R Z3099 u123 123) 124) u128 128),(R (R Z7172 u64 64) u128 128),(R (R u124 (R Z3099 u123 123) 124) u128 128),(R (R u124 (R Z3099 u123 123) 124) u128 128)⟩⟩,⟨⟨(R (R Z675 u30 30) u46 46),Z4396,(R (R Z675 u30 30) u46 46),(R (R Z675 u30 30) u46 46)⟩,⟨(R (R u32 (R Z1632 u30 30) 32) u64 64),Z5303,(R (R u32 (R Z1632 u30 30) 32) u64 64),(R (R u32 (R Z1632 u30 30) 32) u64 64)⟩,⟨(R Z2506 u128 128),(R Z6480 u46 46),(R Z2506 u128 128),(R Z2506 u128 128)⟩,⟨Z3390,Z7492,Z3390,Z3390⟩⟩,⟨⟨(R u4 Z976 4),(R Z4569 u106 106),(R u4 Z976 4),(R u4 Z976 4)⟩,⟨(R u53 Z1879 53),Z5535,(R u53 Z1879 53),(R u53 Z1879 53)⟩,⟨Z2715,(R Z6776 u111 111),Z2715,Z2715⟩,⟨Z3677,(R (R (R Z7758 u30 30) u64 64) u128 128),Z3677,Z3677⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z13 1),Z3686,(R (R Z7766 u30 30) u111 111),(R u1 Z13 1)⟩,⟨(R u4 Z987 4),(R Z4576 u106 106),(R u4 Z987 4),(R u4 Z987 4)⟩,⟨Z1893,Z5541,Z1893,Z1893⟩,⟨(R u53 Z2726 53),Z6784,(R u53 Z2726 53),(R u53 Z2726 53)⟩⟩,⟨⟨(R u65 Z207 65),Z3840,(R u65 Z207 65),(R u65 Z207 65)⟩,⟨Z1164,(R Z4770 u78 78),Z1164,Z1164⟩,⟨Z2035,(R Z5713 u106 106),Z2035,Z2035⟩,⟨Z2871,(R (R (R Z7033 u46 46) u64 64) u128 128),Z2871,Z2871⟩⟩,⟨⟨(R u65 Z430 65),(R Z4048 u78 78),(R u65 Z430 65),(R u65 Z430 65)⟩,⟨(R u91 Z1381 91),(R Z4885 u78 78),(R u91 Z1381 91),(R u91 Z1381 91)⟩,⟨(R u43 Z2247 43),Z5849,(R u43 Z2247 43),(R u43 Z2247 43)⟩,⟨Z3105,(R (R Z7237 u64 64) u128 128),Z3105,Z3105⟩⟩,⟨⟨(R u79 Z733 79),Z4405,(R u79 Z733 79),(R u79 Z733 79)⟩,⟨(R u65 Z1692 65),Z5312,(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R u121 (R u117 Z2544 117) 121),(R (R Z6532 u64 64) u128 128),(R u121 (R u117 Z2544 117) 121),(R u121 (R u117 Z2544 117) 121)⟩,⟨Z3422,Z7514,Z3422,Z3422⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3721,(R Z7800 u111 111),(R u65 Z32 65)⟩,⟨(R u53 Z1043 53),Z4645,(R u53 Z1043 53),(R u53 Z1043 53)⟩,⟨(R Z1946 u46 46),Z5568,(R Z1946 u46 46),(R Z1946 u46 46)⟩,⟨(R u117 Z2745 117),(R Z6839 u30 30),(R u117 Z2745 117),(R u117 Z2745 117)⟩⟩,⟨⟨(R u86 Z264 86),Z3883,(R u86 Z264 86),(R u86 Z264 86)⟩,⟨(R u86 Z1211 86),(R Z4792 u78 78),(R u86 Z1211 86),(R u86 Z1211 86)⟩,⟨Z2060,Z5742,Z2060,Z2060⟩,⟨(R Z2911 u128 128),Z7076,(R Z2911 u128 128),(R Z2911 u128 128)⟩⟩,⟨⟨Z493,Z4246,Z493,Z493⟩,⟨Z1447,Z5201,Z1447,Z1447⟩,⟨(R Z2344 u111 111),(R Z6018 u111 111),(R Z2344 u111 111),(R Z2344 u111 111)⟩,⟨Z3204,Z7300,Z3204,Z3204⟩⟩,⟨⟨(R u32 Z772 32),Z4490,(R u32 Z772 32),(R u32 Z772 32)⟩,⟨Z1750,Z5365,Z1750,Z1750⟩,⟨Z2607,Z6634,Z2607,Z2607⟩,⟨Z3472,(R (R (R Z7565 u64 64) u111 111) u128 128),Z3472,Z3472⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z115 65) 68),Z3762,(R (R (R Z7831 u64 64) u111 111) u128 128),(R u68 (R u65 Z115 65) 68)⟩,⟨(R u86 Z1113 86),Z4672,(R u86 Z1113 86),(R u86 Z1113 86)⟩,⟨Z1972,Z5657,Z1972,Z1972⟩,⟨(R u117 Z2782 117),(R (R Z6878 u46 46) u111 111),(R u117 Z2782 117),(R u117 Z2782 117)⟩⟩,⟨⟨(R u4 Z339 4),(R Z3988 u78 78),(R u4 Z339 4),(R u4 Z339 4)⟩,⟨(R u121 Z1271 121),(R Z4838 u78 78),(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨Z2080,(R Z5772 u106 106),Z2080,Z2080⟩,⟨(R u121 Z2939 121),(R (R Z7117 u64 64) u128 128),(R u121 Z2939 121),(R u121 Z2939 121)⟩⟩,⟨⟨(R u68 Z577 68),Z4286,(R u68 Z577 68),(R u68 Z577 68)⟩,⟨(R u86 Z1531 86),Z5250,(R u86 Z1531 86),(R u86 Z1531 86)⟩,⟨Z2404,(R (R Z6168 u64 64) u128 128),Z2404,Z2404⟩,⟨Z3317,(R (R (R Z7394 u46 46) u64 64) u128 128),Z3317,Z3317⟩⟩,⟨⟨Z879,Z4524,Z879,Z879⟩,⟨(R Z1816 u107 107),Z5393,(R Z1816 u107 107),(R Z1816 u107 107)⟩,⟨(R Z2661 u123 123),(R (R (R Z6708 u64 64) u111 111) u128 128),(R Z2661 u123 123),(R Z2661 u123 123)⟩,⟨Z3566,(R (R Z7666 u64 64) u128 128),Z3566,Z3566⟩⟩⟩,⟨⟨⟨(R u68 Z169 68),Z3800,(R u68 Z169 68),(R u68 Z169 68)⟩,⟨Z1129,Z4702,Z1129,Z1129⟩,⟨Z2003,Z5686,Z2003,Z2003⟩,⟨(R u53 Z2820 53),(R (R Z6981 u64 64) u128 128),(R u53 Z2820 53),(R u53 Z2820 53)⟩⟩,⟨⟨(R u68 Z377 68),(R Z4023 u78 78),(R u68 Z377 68),(R u68 Z377 68)⟩,⟨Z1319,(R Z4858 u78 78),Z1319,Z1319⟩,⟨Z2160,Z5824,Z2160,Z2160⟩,⟨(R u124 (R u121 Z2976 121) 124),(R Z7148 u46 46),(R u124 (R u121 Z2976 121) 124),(R u124 (R u121 Z2976 121) 124)⟩⟩,⟨⟨(R u79 Z637 79),Z4378,(R u79 Z637 79),(R u79 Z637 79)⟩,⟨(R u91 (R u79 Z1596 79) 91),Z5285,(R u91 (R u79 Z1596 79) 91),(R u91 (R u79 Z1596 79) 91)⟩,⟨(R Z2479 u64 64),(R Z6338 u111 111),(R Z2479 u64 64),(R Z2479 u64 64)⟩,⟨Z3357,(R (R Z7449 u30 30) u46 46),Z3357,Z3357⟩⟩,⟨⟨(R u91 Z945 91),Z4551,(R u91 Z945 91),(R u91 Z945 91)⟩,⟨(R u68 Z1854 68),Z5521,(R u68 Z1854 68),(R u68 Z1854 68)⟩,⟨Z2698,Z6746,Z2698,Z2698⟩,⟨Z3616,(R Z7733 u30 30),Z3616,Z3616⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3692,Z7770,(R u65 Z20 65)⟩,⟨(R u68 Z1002 68),(R Z4586 u106 106),(R u68 Z1002 68),(R u68 Z1002 68)⟩,⟨(R u117 Z1907 117),(R Z5546 u106 106),(R u117 Z1907 117),(R u117 Z1907 117)⟩,⟨(R u53 Z2731 53),(R (R Z6792 u64 64) u128 128),(R u53 Z2731 53),(R u53 Z2731 53)⟩⟩,⟨⟨(R u65 Z214 65),Z3866,(R u65 Z214 65),(R u65 Z214 65)⟩,⟨Z1177,(R Z4776 u78 78),Z1177,Z1177⟩,⟨Z2042,Z5726,Z2042,Z2042⟩,⟨Z2882,Z7056,Z2882,Z2882⟩⟩,⟨⟨Z450,Z4206,Z450,Z450⟩,⟨(R (R u91 Z1391 91) u123 123),(R Z4890 u78 78),(R (R u91 Z1391 91) u123 123),(R (R u91 Z1391 91) u123 123)⟩,⟨(R (R Z2290 u106 106) u107 107),Z5858,(R (R Z2290 u106 106) u107 107),(R (R Z2290 u106 106) u107 107)⟩,⟨(R u57 (R u53 Z3123 53) 57),(R (R Z7254 u30 30) u111 111),(R u57 (R u53 Z3123 53) 57),(R u57 (R u53 Z3123 53) 57)⟩⟩,⟨⟨(R u79 Z739 79),Z4413,(R u79 Z739 79),(R u79 Z739 79)⟩,⟨(R u65 Z1703 65),Z5332,(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨Z2572,(R (R (R Z6565 u30 30) u64 64) u128 128),Z2572,Z2572⟩,⟨Z3441,(R (R (R Z7530 u30 30) u64 64) u128 128),Z3441,Z3441⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z36 1) 4),Z3729,(R Z7809 u111 111),(R u4 (R u1 Z36 1) 4)⟩,⟨(R u117 (R u86 Z1059 86) 117),Z4650,(R u117 (R u86 Z1059 86) 117),(R u117 (R u86 Z1059 86) 117)⟩,⟨(R Z1950 u46 46),Z5573,(R Z1950 u46 46),(R Z1950 u46 46)⟩,⟨(R u117 Z2750 117),(R (R Z6845 u30 30) u111 111),(R u117 Z2750 117),(R u117 Z2750 117)⟩⟩,⟨⟨Z291,Z3911,Z291,Z291⟩,⟨(R u86 Z1221 86),(R Z4797 u78 78),(R u86 Z1221 86),(R u86 Z1221 86)⟩,⟨Z2065,Z5748,Z2065,Z2065⟩,⟨(R u57 Z2918 57),Z7082,(R u57 Z2918 57),(R u57 Z2918 57)⟩⟩,⟨⟨Z546,Z4252,Z546,Z546⟩,⟨(R Z1471 u30 30),Z5223,(R Z1471 u30 30),(R Z1471 u30 30)⟩,⟨Z2376,Z6077,Z2376,Z2376⟩,⟨(R Z3208 u128 128),(R (R Z7306 u64 64) u128 128),(R Z3208 u128 128),(R Z3208 u128 128)⟩⟩,⟨⟨(R Z780 u15 15),Z4498,(R Z780 u15 15),(R Z780 u15 15)⟩,⟨(R Z1763 u106 106),Z5369,(R Z1763 u106 106),(R Z1763 u106 106)⟩,⟨Z2611,(R Z6662 u111 111),Z2611,Z2611⟩,⟨Z3493,(R (R Z7611 u64 64) u128 128),Z3493,Z3493⟩⟩⟩,⟨⟨⟨(R u4 Z154 4),Z3776,(R (R (R Z7841 u64 64) u111 111) u128 128),(R u4 Z154 4)⟩,⟨(R u86 Z1117 86),Z4677,(R u86 Z1117 86),(R u86 Z1117 86)⟩,⟨Z1976,Z5662,Z1976,Z1976⟩,⟨(R u117 (R u86 Z2786 86) 117),Z6887,(R u117 (R u86 Z2786 86) 117),(R u117 (R u86 Z2786 86) 117)⟩⟩,⟨⟨(R u4 Z346 4),(R Z4001 u78 78),(R u4 Z346 4),(R u4 Z346 4)⟩,⟨(R u121 Z1279 121),(R Z4843 u78 78),(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨(R u57 (R u43 Z2086 43) 57),(R Z5778 u106 106),(R u57 (R u43 Z2086 43) 57),(R u57 (R u43 Z2086 43) 57)⟩,⟨(R u121 Z2943 121),(R Z7130 u30 30),(R u121 Z2943 121),(R u121 Z2943 121)⟩⟩,⟨⟨(R u68 Z586 68),Z4293,(R u68 Z586 68),(R u68 Z586 68)⟩,⟨(R (R Z1549 u78 78) u96 96),(R Z5258 u106 106),(R (R Z1549 u78 78) u96 96),(R (R Z1549 u78 78) u96 96)⟩,⟨(R u43 Z2412 43),(R Z6222 u111 111),(R u43 Z2412 43),(R u43 Z2412 43)⟩,⟨Z3322,Z7403,Z3322,Z3322⟩⟩,⟨⟨(R u86 Z897 86),Z4532,(R u86 Z897 86),(R u86 Z897 86)⟩,⟨(R u4 Z1825 4),Z5398,(R u4 Z1825 4),(R u4 Z1825 4)⟩,⟨Z2667,Z6723,Z2667,Z2667⟩,⟨Z3581,(R (R Z7681 u64 64) u128 128),Z3581,Z3581⟩⟩⟩,⟨⟨⟨(R u68 Z173 68),Z3809,(R u68 Z173 68),(R u68 Z173 68)⟩,⟨Z1141,Z4708,Z1141,Z1141⟩,⟨Z2010,Z5693,Z2010,Z2010⟩,⟨(R u117 Z2834 117),Z7003,(R u117 Z2834 117),(R u117 Z2834 117)⟩⟩,⟨⟨Z387,(R Z4028 u78 78),Z387,Z387⟩,⟨Z1331,(R (R Z4863 u78 78) u106 106),Z1331,Z1331⟩,⟨(R u43 Z2194 43),Z5830,(R u43 Z2194 43),(R u43 Z2194 43)⟩,⟨(R u57 Z3010 57),(R (R Z7157 u64 64) u128 128),(R u57 Z3010 57),(R u57 Z3010 57)⟩⟩,⟨⟨(R u79 Z641 79),(R Z4384 u106 106),(R u79 Z641 79),(R u79 Z641 79)⟩,⟨(R u32 Z1612 32),Z5291,(R u32 Z1612 32),(R u32 Z1612 32)⟩,⟨Z2495,Z6370,Z2495,Z2495⟩,⟨Z3375,(R (R Z7460 u64 64) u128 128),Z3375,Z3375⟩⟩,⟨⟨(R u91 Z954 91),(R Z4559 u106 106),(R u91 Z954 91),(R u91 Z954 91)⟩,⟨(R u68 Z1862 68),Z5526,(R u68 Z1862 68),(R u68 Z1862 68)⟩,⟨(R u124 Z2703 124),(R Z6761 u111 111),(R u124 Z2703 124),(R u124 Z2703 124)⟩,⟨Z3633,(R (R Z7744 u30 30) u46 46),Z3633,Z3633⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3708,(R (R Z7786 u64 64) u128 128),(R u65 Z24 65)⟩,⟨(R u68 Z1010 68),Z4629,(R u68 Z1010 68),(R u68 Z1010 68)⟩,⟨(R u117 Z1914 117),Z5559,(R u117 Z1914 117),(R u117 Z1914 117)⟩,⟨(R u117 Z2737 117),Z6800,(R u117 Z2737 117),(R u117 Z2737 117)⟩⟩,⟨⟨Z228,Z3875,Z228,Z228⟩,⟨Z1181,(R Z4780 u78 78),Z1181,Z1181⟩,⟨Z2050,Z5731,Z2050,Z2050⟩,⟨Z2895,Z7062,Z2895,Z2895⟩⟩,⟨⟨Z461,Z4222,Z461,Z461⟩,⟨(R u32 Z1405 32),(R Z4896 u78 78),(R u32 Z1405 32),(R u32 Z1405 32)⟩,⟨(R Z2318 u46 46),Z5865,(R Z2318 u46 46),(R Z2318 u46 46)⟩,⟨(R u121 (R u117 Z3149 117) 121),(R Z7275 u111 111),(R u121 (R u117 Z3149 117) 121),(R u121 (R u117 Z3149 117) 121)⟩⟩,⟨⟨(R u79 Z748 79),Z4420,(R u79 Z748 79),(R u79 Z748 79)⟩,⟨Z1720,Z5339,Z1720,Z1720⟩,⟨Z2580,Z6594,Z2580,Z2580⟩,⟨Z3452,(R (R Z7538 u64 64) u128 128),Z3452,Z3452⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z62 65) 68),Z3738,(R (R (R Z7816 u64 64) u111 111) u128 128),(R u68 (R u65 Z62 65) 68)⟩,⟨(R u117 Z1067 117),Z4656,(R u117 Z1067 117),(R u117 Z1067 117)⟩,⟨Z1957,Z5579,Z1957,Z1957⟩,⟨(R u53 Z2754 53),(R (R Z6855 u64 64) u128 128),(R u53 Z2754 53),(R u53 Z2754 53)⟩⟩,⟨⟨(R u79 Z315 79),Z3966,(R u79 Z315 79),(R u79 Z315 79)⟩,⟨(R u57 Z1242 57),(R (R Z4816 u78 78) u106 106),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨Z2070,(R Z5762 u106 106),Z2070,Z2070⟩,⟨(R u57 Z2926 57),Z7088,(R u57 Z2926 57),(R u57 Z2926 57)⟩⟩,⟨⟨(R u4 Z555 4),Z4270,(R u4 Z555 4),(R u4 Z555 4)⟩,⟨Z1476,Z5228,Z1476,Z1476⟩,⟨(R Z2395 u106 106),(R Z6130 u30 30),(R Z2395 u106 106),(R Z2395 u106 106)⟩,⟨(R Z3233 u64 64),(R Z7343 u30 30),(R Z3233 u64 64),(R Z3233 u64 64)⟩⟩,⟨⟨Z811,Z4510,Z811,Z811⟩,⟨(R u43 Z1776 43),(R Z5375 u106 106),(R u43 Z1776 43),(R u43 Z1776 43)⟩,⟨Z2623,(R Z6674 u46 46),Z2623,Z2623⟩,⟨Z3505,(R (R (R Z7631 u64 64) u111 111) u128 128),Z3505,Z3505⟩⟩⟩,⟨⟨⟨(R u68 Z161 68),Z3784,(R (R (R Z7852 u64 64) u111 111) u128 128),(R u68 Z161 68)⟩,⟨(R u86 Z1121 86),Z4688,(R u86 Z1121 86),(R u86 Z1121 86)⟩,⟨Z1984,(R Z5667 u106 106),Z1984,Z1984⟩,⟨Z2806,(R Z6914 u111 111),Z2806,Z2806⟩⟩,⟨⟨(R u4 Z353 4),(R Z4005 u78 78),(R u4 Z353 4),(R u4 Z353 4)⟩,⟨Z1291,(R Z4848 u78 78),Z1291,Z1291⟩,⟨(R u57 (R u43 Z2095 43) 57),(R Z5784 u106 106),(R u57 (R u43 Z2095 43) 57),(R u57 (R u43 Z2095 43) 57)⟩,⟨(R u57 Z2951 57),(R Z7135 u30 30),(R u57 Z2951 57),(R u57 Z2951 57)⟩⟩,⟨⟨(R u68 Z592 68),Z4306,(R u68 Z592 68),(R u68 Z592 68)⟩,⟨(R u32 Z1562 32),Z5264,(R u32 Z1562 32),(R u32 Z1562 32)⟩,⟨Z2454,(R Z6254 u30 30),Z2454,Z2454⟩,⟨Z3335,(R Z7424 u30 30),Z3335,Z3335⟩⟩,⟨⟨(R u86 Z908 86),Z4538,(R u86 Z908 86),(R u86 Z908 86)⟩,⟨(R u4 Z1833 4),Z5406,(R u4 Z1833 4),(R u4 Z1833 4)⟩,⟨Z2673,Z6734,Z2673,Z2673⟩,⟨Z3591,(R (R Z7687 u64 64) u128 128),Z3591,Z3591⟩⟩⟩,⟨⟨⟨(R u1 Z180 1),Z3828,(R u1 Z180 1),(R u1 Z180 1)⟩,⟨Z1153,Z4717,Z1153,Z1153⟩,⟨(R Z2025 u111 111),Z5701,(R Z2025 u111 111),(R Z2025 u111 111)⟩,⟨(R u117 Z2844 117),(R Z7013 u111 111),(R u117 Z2844 117),(R u117 Z2844 117)⟩⟩,⟨⟨(R u1 Z398 1),(R Z4033 u78 78),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨Z1339,(R Z4876 u78 78),Z1339,Z1339⟩,⟨(R u43 Z2200 43),Z5837,(R u43 Z2200 43),(R u43 Z2200 43)⟩,⟨(R u124 Z3093 124),(R (R Z7167 u46 46) u111 111),(R u124 Z3093 124),(R u124 Z3093 124)⟩⟩,⟨⟨Z654,Z4393,Z654,Z654⟩,⟨(R (R u32 (R Z1628 u30 30) 32) u64 64),Z5296,(R (R u32 (R Z1628 u30 30) 32) u64 64),(R (R u32 (R Z1628 u30 30) 32) u64 64)⟩,⟨(R (R Z2503 u111 111) u128 128),(R (R Z6446 u64 64) u128 128),(R (R Z2503 u111 111) u128 128),(R (R Z2503 u111 111) u128 128)⟩,⟨Z3385,(R (R (R Z7485 u46 46) u64 64) u128 128),Z3385,Z3385⟩⟩,⟨⟨Z966,(R Z4565 u106 106),Z966,Z966⟩,⟨Z1871,Z5531,Z1871,Z1871⟩,⟨(R u124 Z2707 124),Z6772,(R u124 Z2707 124),(R u124 Z2707 124)⟩,⟨Z3672,(R (R Z7750 u30 30) u46 46),Z3672,Z3672⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3715,(R (R (R Z7795 u64 64) u111 111) u128 128),(R u65 Z28 65)⟩,⟨(R u68 Z1016 68),Z4635,(R u68 Z1016 68),(R u68 Z1016 68)⟩,⟨Z1925,Z5564,Z1925,Z1925⟩,⟨(R u117 Z2741 117),(R Z6819 u30 30),(R u117 Z2741 117),(R u117 Z2741 117)⟩⟩,⟨⟨Z250,Z3879,Z250,Z250⟩,⟨(R u32 Z1200 32),(R Z4787 u78 78),(R u32 Z1200 32),(R u32 Z1200 32)⟩,⟨Z2055,Z5736,Z2055,Z2055⟩,⟨(R Z2907 u128 128),Z7070,(R Z2907 u128 128),(R Z2907 u128 128)⟩⟩,⟨⟨(R (R Z488 u78 78) u106 106),Z4233,(R (R Z488 u78 78) u106 106),(R (R Z488 u78 78) u106 106)⟩,⟨(R u124 (R u91 Z1429 91) 124),(R Z4903 u78 78),(R u124 (R u91 Z1429 91) 124),(R u124 (R u91 Z1429 91) 124)⟩,⟨Z2326,(R Z5990 u30 30),Z2326,Z2326⟩,⟨(R (R (R Z3181 u30 30) u46 46) u64 64),(R (R (R Z7291 u64 64) u111 111) u128 128),(R (R (R Z3181 u30 30) u46 46) u64 64),(R (R (R Z3181 u30 30) u46 46) u64 64)⟩⟩,⟨⟨(R (R u79 Z756 79) u111 111),Z4481,(R (R u79 Z756 79) u111 111),(R (R u79 Z756 79) u111 111)⟩,⟨Z1734,Z5356,Z1734,Z1734⟩,⟨Z2584,(R Z6618 u111 111),Z2584,Z2584⟩,⟨Z3458,(R (R Z7545 u64 64) u128 128),Z3458,Z3458⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z89 1) 4),Z3758,(R Z7824 u111 111),(R u4 (R u1 Z89 1) 4)⟩,⟨(R u86 Z1105 86),Z4668,(R u86 Z1105 86),(R u86 Z1105 86)⟩,⟨Z1966,Z5586,Z1966,Z1966⟩,⟨(R u53 Z2759 53),(R Z6866 u111 111),(R u53 Z2759 53),(R u53 Z2759 53)⟩⟩,⟨⟨(R u79 Z327 79),(R Z3983 u78 78),(R u79 Z327 79),(R u79 Z327 79)⟩,⟨(R u57 Z1254 57),(R Z4821 u78 78),(R u57 Z1254 57),(R u57 Z1254 57)⟩,⟨Z2076,(R Z5767 u106 106),Z2076,Z2076⟩,⟨(R u121 Z2931 121),Z7111,(R u121 Z2931 121),(R u121 Z2931 121)⟩⟩,⟨⟨(R u4 Z563 4),Z4281,(R u4 Z563 4),(R u4 Z563 4)⟩,⟨Z1496,Z5233,Z1496,Z1496⟩,⟨(R (R Z2399 u78 78) u106 106),(R Z6158 u111 111),(R (R Z2399 u78 78) u106 106),(R (R Z2399 u78 78) u106 106)⟩,⟨(R (R (R Z3258 u111 111) u123 123) u128 128),(R (R Z7358 u30 30) u46 46),(R (R (R Z3258 u111 111) u123 123) u128 128),(R (R (R Z3258 u111 111) u123 123) u128 128)⟩⟩,⟨⟨(R u65 Z854 65),(R Z4514 u106 106),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨Z1803,(R Z5381 u106 106),Z1803,Z1803⟩,⟨Z2646,(R (R Z6690 u46 46) u111 111),Z2646,Z2646⟩,⟨Z3546,(R (R Z7659 u64 64) u128 128),Z3546,Z3546⟩⟩⟩,⟨⟨⟨(R u68 Z165 68),Z3793,(R u68 Z165 68),(R u68 Z165 68)⟩,⟨(R u86 Z1125 86),Z4693,(R u86 Z1125 86),(R u86 Z1125 86)⟩,⟨Z1998,Z5680,Z1998,Z1998⟩,⟨(R u53 Z2810 53),(R (R Z6958 u64 64) u128 128),(R u53 Z2810 53),(R u53 Z2810 53)⟩⟩,⟨⟨(R u68 Z367 68),(R (R Z4011 u78 78) u106 106),(R u68 Z367 68),(R u68 Z367 68)⟩,⟨(R Z1310 u30 30),(R Z4853 u78 78),(R Z1310 u30 30),(R Z1310 u30 30)⟩,⟨Z2151,Z5818,Z2151,Z2151⟩,⟨(R u57 Z2955 57),(R Z7142 u111 111),(R u57 Z2955 57),(R u57 Z2955 57)⟩⟩,⟨⟨Z607,Z4311,Z607,Z607⟩,⟨(R u91 Z1592 91),(R Z5270 u106 106),(R u91 Z1592 91),(R u91 Z1592 91)⟩,⟨Z2472,Z6314,Z2472,Z2472⟩,⟨Z3351,Z7436,Z3351,Z3351⟩⟩,⟨⟨Z930,Z4547,Z930,Z930⟩,⟨(R u4 Z1838 4),Z5411,(R u4 Z1838 4),(R u4 Z1838 4)⟩,⟨(R Z2692 u60 60),Z6740,(R Z2692 u60 60),(R Z2692 u60 60)⟩,⟨Z3596,(R (R Z7704 u64 64) u128 128),Z3596,Z3596⟩⟩⟩,⟨⟨⟨(R u1 Z187 1),Z3833,(R u1 Z187 1),(R u1 Z187 1)⟩,⟨Z1158,Z4729,Z1158,Z1158⟩,⟨(R Z2029 u111 111),(R Z5709 u106 106),(R Z2029 u111 111),(R Z2029 u111 111)⟩,⟨(R u117 Z2848 117),(R (R Z7026 u64 64) u128 128),(R u117 Z2848 117),(R u117 Z2848 117)⟩⟩,⟨⟨(R u65 Z422 65),(R Z4044 u78 78),(R u65 Z422 65),(R u65 Z422 65)⟩,⟨(R u91 Z1373 91),(R Z4881 u78 78),(R u91 Z1373 91),(R u91 Z1373 91)⟩,⟨(R u43 Z2215 43),Z5843,(R u43 Z2215 43),(R u43 Z2215 43)⟩,⟨(R (R u124 (R Z3100 u123 123) 124) u128 128),Z7173,(R (R u124 (R Z3100 u123 123) 124) u128 128),(R (R u124 (R Z3100 u123 123) 124) u128 128)⟩⟩,⟨⟨(R (R Z676 u30 30) u46 46),Z4397,(R (R Z676 u30 30) u46 46),(R (R Z676 u30 30) u46 46)⟩,⟨Z1659,Z5305,Z1659,Z1659⟩,⟨Z2507,(R (R Z6490 u64 64) u128 128),Z2507,Z2507⟩,⟨Z3412,Z7493,Z3412,Z3412⟩⟩,⟨⟨(R u4 Z980 4),(R Z4570 u106 106),(R u4 Z980 4),(R u4 Z980 4)⟩,⟨(R u53 Z1881 53),Z5536,(R u53 Z1881 53),(R u53 Z1881 53)⟩,⟨(R u53 Z2721 53),(R (R Z6778 u64 64) u128 128),(R u53 Z2721 53),(R u53 Z2721 53)⟩,⟨Z3679,(R (R Z7760 u30 30) u111 111),Z3679,Z3679⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p37389 ok37389)
