import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1_H3_R1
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
private def s22357 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 126454441230380) (lf 90117) (lf 90117)) (node (lf 3288670247) (lf 117653516222518) (lf 3288670247) (lf 3288670247)) (node (lf 14564384921) (lf 1022424880303865918) (lf 14564384921) (lf 14564384921)) (lf 3424547)) (node (node (lf 10403029131) (lf 126454441230432) (lf 10403029131) (lf 10403029131)) (node (lf 11363716797751741530132) (lf 126450682986572) (lf 11363716797751741530132) (lf 11363716797751741530132)) (node (lf 135805189808295) (lf 120958896750614) (lf 135805189808295) (lf 135805189808295)) (lf 3539291)) (node (node (lf 3825410071) (lf 1135026961187029036) (lf 3825410071) (lf 3825410071)) (node (lf 8523341871) (lf 1144052852273938528) (lf 8523341871) (lf 8523341871)) (node (lf 2056419) (lf 140749300367408) (lf 2056419) (lf 2056419)) (lf 98964972404780)) (node (node (lf 122606352326811) (lf 139646433230894) (lf 122606352326811) (lf 122606352326811)) (node (lf 1663175) (lf 124809334964250) (lf 1663175) (lf 1663175)) (lf 2089087) (lf 963872583899070522))) (node (node (node (lf 1204359) (lf 981883685417205812) (lf 1204359) (lf 1204359)) (node (lf 1400875) (lf 1144034160575987766) (lf 1400875) (lf 1400875)) (node (lf 9224371956933029675162) (lf 124809469722718) (lf 9224371956933029675162) (lf 9224371956933029675162)) (lf 3309873)) (node (node (lf 1215997189231337478) (lf 98961147199532) (lf 1215997189231337478) (lf 1215997189231337478)) (node (lf 9002857884217955877012) (lf 139646433230924) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 811083) (lf 846773497706709024) (lf 811083) (lf 811083)) (lf 3391851)) (node (node (lf 7969822190145161576596) (lf 1026919677798285358) (lf 7969822190145161576596) (lf 7969822190145161576596)) (node (lf 175926021652512) (lf 124807187365900) (lf 175926021652512) (lf 175926021652512)) (node (lf 16980549813) (lf 120959568150598) (lf 16980549813) (lf 16980549813)) (lf 98964972404782)) (node (node (lf 7010483411371519295630) (lf 9297996781644673400884) (lf 7010483411371519295630) (lf 7010483411371519295630)) (node (lf 48933972369477) (lf 124807187562532) (lf 48933972369477) (lf 48933972369477)) (lf 2105597) (lf 139646433067013))) (node (node (node (lf 1351813) (lf 102265185271866) (lf 1351813) (lf 1351813)) (node (lf 61026184060943) (lf 1135009369000869946) (lf 61026184060943) (lf 61026184060943)) (node (lf 17114587351) (lf 990883187016384526) (lf 17114587351) (lf 17114587351)) (lf 3375425)) (node (node (lf 10403094675) (lf 139646432886828) (lf 10403094675) (lf 10403094675)) (node (lf 12416622761) (lf 139646433230932) (lf 12416622761) (lf 12416622761)) (node (lf 8389501005) (lf 1153018272636338212) (lf 8389501005) (lf 8389501005)) (lf 3391869)) (node (node (lf 120407194820755) (lf 963872580610506798) (lf 120407194820755) (lf 120407194820755)) (node (lf 97926681115941660810297348) (lf 1022421578547707918) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 16577667257) (lf 140752253911108) (lf 16577667257) (lf 16577667257)) (lf 139646903238702)) (node (node (lf 11476967587) (lf 963869282746941492) (lf 11476967587) (lf 11476967587)) (node (lf 48934106488855) (lf 1022439172344627238) (lf 48934106488855) (lf 48934106488855)) (lf 3326217) (lf 119855827910746))) (node (node (node (lf 598041) (lf 119857371365460) (lf 598041) (lf 598041)) (node (lf 3557187603) (lf 8486484160886587736122) (lf 3557187603) (lf 3557187603)) (node (lf 1876069) (lf 140752253468686) (lf 1876069) (lf 1876069)) (lf 3424597)) (node (node (lf 12147925139) (lf 139646433067052) (lf 12147925139) (lf 12147925139)) (node (lf 9224227824150620029098) (lf 9371981935014948159574) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 958515) (lf 846777896827027504) (lf 958515) (lf 958515)) (lf 98966650806324)) (node (node (lf 14832378005) (lf 125351037141038) (lf 14832378005) (lf 14832378005)) (node (lf 5973286981) (lf 124804502716436) (lf 5973286981) (lf 5973286981)) (lf 2089211) (lf 8926167094)) (node (node (lf 1026913085091496068) (lf 9372080995515052818484) (lf 1026913085091496068) (lf 1026913085091496068)) (node (lf 9076798002144061571270) (lf 124807187726392) (lf 9076798002144061571270) (lf 9076798002144061571270)) (lf 3162391) (lf 1135033558861054054)))) (node (node (node (node (lf 548871) (lf 10603642926) (lf 548871) (lf 548871)) (node (lf 3825541157) (lf 138546787287094) (lf 3825541157) (lf 3825541157)) (node (lf 12765696389844703002698) (lf 1022425980218163268) (lf 12765696389844703002698) (lf 12765696389844703002698)) (lf 3162407)) (node (node (lf 11476787339) (lf 1135032461027147876) (lf 11476787339) (lf 11476787339)) (node (lf 101716973740181) (lf 117654187327564) (lf 101716973740181) (lf 101716973740181)) (node (lf 1108012517094375590) (lf 990910675344359446) (lf 1108012517094375590) (lf 1108012517094375590)) (lf 3490145)) (node (node (lf 5972893717) (lf 138546787385388) (lf 5972893717) (lf 5972893717)) (node (lf 69823216672815) (lf 124805710831654) (lf 69823216672815) (lf 69823216672815)) (node (lf 1728691) (lf 990899682509619256) (lf 1728691) (lf 1728691)) (lf 8926167084)) (node (node (lf 105014166282383) (lf 1135033558256893998) (lf 105014166282383) (lf 105014166282383)) (node (lf 1826959) (lf 1022413883174158368) (lf 1826959) (lf 1826959)) (lf 14093884496544902398014) (lf 1135009369000722437))) (node (node (node (lf 1597579) (lf 1144013272002838580) (lf 1597579) (lf 1597579)) (node (lf 3959775243) (lf 139646433230902) (lf 3959775243) (lf 3959775243)) (node (lf 16980353243) (lf 990874390789013516) (lf 16980353243) (lf 16980353243)) (lf 3522869)) (node (node (lf 2214731791) (lf 1026919677798285356) (lf 2214731791) (lf 2214731791)) (node (lf 65425170178103) (lf 1144052852273938508) (lf 65425170178103) (lf 65425170178103)) (node (lf 1941731) (lf 855787294031331360) (lf 1941731) (lf 1941731)) (lf 3482023)) (node (node (lf 1270046982567772170) (lf 102258474139694) (lf 1270046982567772170) (lf 1270046982567772170)) (node (lf 13356277955) (lf 1022435872064864268) (lf 13356277955) (lf 13356277955)) (node (lf 8523800663) (lf 122060556173406) (lf 8523800663) (lf 8523800663)) (lf 102263507337262)) (node (node (lf 8191210140627843072142) (lf 981883680853688372) (lf 8191210140627843072142) (lf 8191210140627843072142)) (node (lf 48933972254741) (lf 1022435873675477028) (lf 48933972254741) (lf 48933972254741)) (lf 3227907) (lf 119855827861588))) (node (node (node (lf 188423) (lf 1035930179480633402) (lf 188423) (lf 188423)) (node (lf 91277957943850287122137102) (lf 102261024522298) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (node (lf 1144036915530088606) (lf 1153018271159943182) (lf 1144036915530088606) (lf 1144036915530088606)) (lf 3547567)) (node (node (lf 12013723795) (lf 981886979388424236) (lf 12013723795) (lf 12013723795)) (node (lf 32439015923739) (lf 1144040757645852756) (lf 32439015923739) (lf 32439015923739)) (node (lf 2072813) (lf 1153029267752779812) (lf 2072813) (lf 2072813)) (lf 3506557)) (node (node (lf 120409073868947) (lf 1035930175722176558) (lf 120409073868947) (lf 120409073868947)) (node (lf 1630279) (lf 124804100063246) (lf 1630279) (lf 1630279)) (node (lf 17248755897) (lf 999920078051590232) (lf 17248755897) (lf 17248755897)) (lf 98961684070407)) (node (node (lf 12013887651) (lf 981883681256456244) (lf 12013887651) (lf 12013887651)) (node (lf 122610110882003) (lf 124807187660848) (lf 122610110882003) (lf 122610110882003)) (lf 3326221) (lf 1144034161180262490))) (node (node (node (lf 1384583) (lf 139648580960340) (lf 1384583) (lf 1384583)) (node (lf 12550840499) (lf 1035930175722487866) (lf 12550840499) (lf 12550840499)) (node (lf 107598678076771388835266596) (lf 1153009475469443092) (lf 107598678076771388835266596) (lf 107598678076771388835266596)) (lf 3424599)) (node (node (lf 10256632912558071889926) (lf 125351037141036) (lf 10256632912558071889926) (lf 10256632912558071889926)) (node (lf 9224227823600260169882) (lf 1135026961187078234) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 811059) (lf 120958896963632) (lf 811059) (lf 811059)) (lf 10604306516)) (node (node (lf 12684796045) (lf 117654187327534) (lf 12684796045) (lf 12684796045)) (node (lf 6107537483) (lf 1022413882503069718) (lf 6107537483) (lf 6107537483)) (lf 1711436586065756268) (lf 125353251864630)) (node (node (lf 1368103) (lf 102261024309302) (lf 1368103) (lf 1368103)) (node (lf 9076798002144061472918) (lf 124809335210040) (lf 9076798002144061472918) (lf 9076798002144061472918)) (lf 3293463) (lf 1144052852273938437)))) (node (node (node (node (lf 286739) (lf 119857371365422) (lf 286739) (lf 286739)) (node (lf 7046897705) (lf 1026938369496236086) (lf 7046897705) (lf 7046897705)) (node (lf 104576584825607806998102042) (lf 124807723941956) (lf 104576584825607806998102042) (lf 104576584825607806998102042)) (lf 3326247)) (node (node (lf 1155085) (lf 98959536537644) (lf 1155085) (lf 1155085)) (node (lf 103916265447573) (lf 1144031961552699468) (lf 103916265447573) (lf 103916265447573)) (node (lf 909421) (lf 1153018271965249562) (lf 909421) (lf 909421)) (lf 3457381)) (node (node (lf 10805780631) (lf 1144039658134208556) (lf 10805780631) (lf 10805780631)) (node (lf 139650796044446) (lf 1022398488668962828) (lf 139650796044446) (lf 139650796044446)) (node (lf 8389566517) (lf 891817192441036862) (lf 8389566517) (lf 8389566517)) (lf 6442811399)) (node (node (lf 105014032031895) (lf 981883680853508148) (lf 105014032031895) (lf 105014032031895)) (node (lf 6107603027) (lf 1022435873407041568) (lf 6107603027) (lf 6107603027)) (lf 140204310257855) (lf 1144016568860000314))) (node (node (node (lf 7158066364012550996100) (lf 117658348077110) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 59926403915789) (lf 1144040757645852726) (lf 59926403915789) (lf 59926403915789)) (node (lf 69825498701915) (lf 990896381021896716) (lf 69825498701915) (lf 69825498701915)) (lf 3178809)) (node (node (lf 3288604689) (lf 5100716076) (lf 3288604689) (lf 3288604689)) (node (lf 93696104730989123407855654) (lf 1144031961552699476) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 1859787) (lf 1153025968949411872) (lf 1859787) (lf 1859787)) (lf 3473779)) (node (node (lf 12550660251) (lf 119852807667758) (lf 12550660251) (lf 12550660251)) (node (lf 14161633475) (lf 1022398488803180558) (lf 14161633475) (lf 14161633475)) (node (lf 7986667575) (lf 990899682912272446) (lf 7986667575) (lf 7986667575)) (lf 117656670355502)) (node (node (lf 6509830161) (lf 1144013269854945332) (lf 6509830161) (lf 6509830161)) (node (lf 12544182333624451366932) (lf 1022413883576811558) (lf 12544182333624451366932) (lf 12544182333624451366932)) (lf 3514795) (lf 126452897726548))) (node (node (node (lf 1237127) (lf 117658348077132) (lf 1237127) (lf 1237127)) (node (lf 3288719377) (lf 1144016568389894202) (lf 3288719377) (lf 3288719377)) (node (lf 193520556769312) (lf 140750105985038) (lf 193520556769312) (lf 193520556769312)) (lf 3211591)) (node (node (lf 7748434236364146507923) (lf 1135009369000722476) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 11585104749883086422042) (lf 9298140915524447191126) (lf 11585104749883086422042) (lf 11585104749883086422042)) (node (lf 8523735087) (lf 990888686185218086) (lf 8523735087) (lf 8523735087)) (lf 3408255)) (node (node (lf 14832378011) (lf 117653516156974) (lf 14832378011) (lf 14832378011)) (node (lf 98531217821732469624815622) (lf 1022407285298987028) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 135256306548920) (lf 140752388325470) (lf 135256306548920) (lf 135256306548920)) (lf 1026919677798285319)) (node (node (lf 88253503491431971867082756) (lf 9371927873127721943092) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 122610110881943) (lf 1022435874480783408) (lf 122610110881943) (lf 122610110881943)) (lf 3260687) (lf 139646433230853))) (node (node (node (lf 92369178378372) (lf 1135024764445753430) (lf 92369178378372) (lf 92369178378372)) (node (lf 12550824083) (lf 9371972912422530613306) (lf 12550824083) (lf 12550824083)) (node (lf 1062975421309026468) (lf 140750106034196) (lf 1062975421309026468) (lf 1062975421309026468)) (lf 3227993)) (node (node (lf 118208171532435) (lf 981902372551442476) (lf 118208171532435) (lf 118208171532435)) (node (lf 16980091061) (lf 9371972930014716657754) (lf 16980091061) (lf 16980091061)) (node (lf 2056437) (lf 990899681972748336) (lf 2056437) (lf 2056437)) (lf 125354929856612)) (node (node (lf 846764701211852940) (lf 119853210615854) (lf 846764701211852940) (lf 846764701211852940)) (node (lf 1663171) (lf 1022435872735952918) (lf 1663171) (lf 1663171)) (lf 1711436586065756268) (lf 138547525812278)) (node (node (lf 88859811120682653817520134) (lf 1144016568389681206) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 48934106603593) (lf 124807321976894) (lf 48934106603593) (lf 48934106603593)) (lf 3244315) (lf 98966650126380)))) (node (node (node (node (lf 1204357) (lf 139648580960302) (lf 1204357) (lf 1204357)) (node (lf 11879653541) (lf 119853210615862) (lf 11879653541) (lf 11879653541)) (node (lf 121510733439131) (lf 124807858159686) (lf 121510733439131) (lf 121510733439131)) (lf 3522861)) (node (node (lf 9463480452) (lf 6442827820) (lf 9463480452) (lf 9463480452)) (node (lf 6936804533563976614036) (lf 1135026961187029068) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 909411) (lf 1153029267081691162) (lf 909411) (lf 909411)) (lf 3211625)) (node (node (lf 14563877013) (lf 98961684070446) (lf 14563877013) (lf 14563877013)) (node (lf 4228325409) (lf 1022407284762116108) (lf 4228325409) (lf 4228325409)) (node (lf 2072821) (lf 104466221957182) (lf 2072821) (lf 2072821)) (lf 126452763508780)) (node (node (lf 105014031999119) (lf 1135006070465806388) (lf 105014031999119) (lf 105014031999119)) (node (lf 14430134419) (lf 140752723378208) (lf 14430134419) (lf 14430134419)) (lf 1148555360443547838) (lf 117656804573260))) (node (node (node (lf 303109) (lf 126454441230390) (lf 303109) (lf 303109)) (node (lf 26941189349391) (lf 981886979388571706) (lf 26941189349391) (lf 26941189349391)) (node (lf 122610245099679) (lf 1153003977508569102) (lf 122610245099679) (lf 122610245099679)) (lf 3473723)) (node (node (lf 3422724115) (lf 6442893356) (lf 3422724115) (lf 3422724115)) (node (lf 31339772813353) (lf 1135026961187029076) (lf 31339772813353) (lf 31339772813353)) (node (lf 1941613) (lf 999920074293493792) (lf 1941613) (lf 1941613)) (lf 3449251)) (node (node (lf 12550627467) (lf 138546787041326) (lf 12550627467) (lf 12550627467)) (node (lf 46734412161093) (lf 1022408384407977998) (lf 46734412161093) (lf 46734412161093)) (node (lf 17114783959) (lf 999920076306759742) (lf 17114783959) (lf 17114783959)) (lf 125353386082350)) (node (node (lf 1335331) (lf 1026919677798547508) (lf 1335331) (lf 1335331)) (node (lf 1761367) (lf 1022424878693253158) (lf 1761367) (lf 1761367)) (lf 3211529) (lf 117656804655190))) (node (node (node (lf 204807) (lf 126454441230412) (lf 204807) (lf 204807)) (node (lf 1466419) (lf 9298122885732774887482) (lf 1466419) (lf 1466419)) (node (lf 1876195) (lf 1153030365788028942) (lf 1876195) (lf 1876195)) (lf 3375437)) (node (node (lf 10182836929063844724740) (lf 6443073580) (lf 10182836929063844724740) (lf 10182836929063844724740)) (node (lf 103916399648939) (lf 1144031961552781398) (lf 103916399648939) (lf 103916399648939)) (node (lf 2105521) (lf 990896382766727206) (lf 2105521) (lf 2105521)) (lf 3539327)) (node (node (lf 12684845197) (lf 139646433067054) (lf 12684845197) (lf 12684845197)) (node (lf 1035945575395639430) (lf 1022421578950361108) (lf 1035945575395639430) (lf 1035945575395639430)) (lf 1040507) (lf 1144013270325116980)) (node (node (lf 125905424130211) (lf 1144013269855109172) (lf 125905424130211) (lf 125905424130211)) (node (lf 118211661586583) (lf 140749300326448) (lf 118211661586583) (lf 118211661586583)) (lf 3227925) (lf 1135032459349426276))) (node (node (node (lf 5033271307) (lf 1035947771666677850) (lf 5033271307) (lf 5033271307)) (node (lf 29140480991253) (lf 117653516222540) (lf 29140480991253) (lf 29140480991253)) (node (lf 65427989127207) (lf 990883187553255446) (lf 65427989127207) (lf 65427989127207)) (lf 3391835)) (node (node (lf 963857191877664902) (lf 1144031961552699436) (lf 963857191877664902) (lf 963857191877664902)) (node (lf 4228341807) (lf 1135032458745249888) (lf 4228341807) (lf 4228341807)) (node (lf 2056439) (lf 1153040263674527792) (lf 2056439) (lf 2056439)) (lf 139648581017726)) (node (node (lf 990895282853150860) (lf 1144034160575987758) (lf 990895282853150860) (lf 990895282853150860)) (node (lf 14698504331) (lf 1022408385213284378) (lf 14698504331) (lf 14698504331)) (lf 9445872513900345131228) (lf 102259682131975)) (node (node (lf 126455112851590) (lf 125351037075510) (lf 126455112851590) (lf 126455112851590)) (node (lf 53332287332377) (lf 15235514556) (lf 53332287332377) (lf 53332287332377)) (lf 3211553) (lf 117658348077100))))) (node (node (node (node (node (lf 90119) (lf 138549069316140) (lf 90119) (lf 90119)) (node (lf 3825541159) (lf 119852807913526) (lf 3825541159) (lf 3825541159)) (node (lf 14564376728) (lf 1022435875420307518) (lf 14564376728) (lf 14564376728)) (lf 3195173)) (node (node (lf 11476770955) (lf 138549069316192) (lf 11476770955) (lf 11476770955)) (node (lf 11363716796102272647188) (lf 138546787287116) (lf 11363716796102272647188) (lf 11363716796102272647188)) (node (lf 135255434215622) (lf 140750106050582) (lf 135255434215622) (lf 135255434215622)) (lf 3318163)) (node (node (lf 5972893719) (lf 1144034160575987756) (lf 5972893719) (lf 5972893719)) (node (lf 34638576148527) (lf 9371981942711529554020) (lf 34638576148527) (lf 34638576148527)) (node (lf 2056371) (lf 855787295641944120) (lf 2056371) (lf 2056371)) (lf 102263507337260)) (node (node (lf 88521357582479) (lf 1035953265466703918) (lf 88521357582479) (lf 88521357582479)) (node (lf 1663119) (lf 124804905369626) (lf 1663119) (lf 1663119)) (lf 69826975227999) (lf 981886982408585274))) (node (node (node (lf 1335431) (lf 98966650486836) (lf 1335431) (lf 1335431)) (node (lf 3154485291) (lf 125351037239350) (lf 3154485291) (lf 3154485291)) (node (lf 9224371956933029609626) (lf 15235514472) (lf 9224371956933029609626) (lf 9224371956933029609626)) (lf 3375413)) (node (node (lf 10671480971) (lf 963869282075574316) (lf 10671480971) (lf 10671480971)) (node (lf 9002857885867424645268) (lf 1035953265466703948) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 811051) (lf 1153018272367902752) (lf 811051) (lf 811051)) (lf 3457387)) (node (node (lf 1269787) (lf 1035926877187244078) (lf 1269787) (lf 1269787)) (node (lf 175926021586976) (lf 1022421578413490188) (lf 175926021586976) (lf 175926021586976)) (node (lf 16443547829) (lf 140750777450566) (lf 16443547829) (lf 16443547829)) (lf 98965106622510)) (node (node (lf 8191075032088930599054) (lf 9371783757939645825076) (lf 8191075032088930599054) (lf 8191075032088930599054)) (node (lf 48933972369429) (lf 1022421580024102948) (lf 48933972369429) (lf 48933972369429)) (lf 3162371) (lf 139646433067015))) (node (node (node (lf 1613957) (lf 963872585442574394) (lf 1613957) (lf 1613957)) (node (lf 34637770711055) (lf 1144016568389828666) (lf 34637770711055) (lf 34637770711055)) (node (lf 14967038111) (lf 1153012773601722382) (lf 14967038111) (lf 14967038111)) (lf 3408193)) (node (node (lf 12013707411) (lf 102259682132012) (lf 12013707411) (lf 12013707411)) (node (lf 12416622745) (lf 1035953265466703956) (lf 12416622745) (lf 12416622745)) (node (lf 8389500973) (lf 1153022670682914852) (lf 8389500973) (lf 8389500973)) (lf 3416479)) (node (node (lf 102815008776331) (lf 981886979388424238) (lf 102815008776331) (lf 102815008776331)) (node (lf 13222035588) (lf 1022424877082640398) (lf 13222035588) (lf 13222035588)) (node (lf 17248985305) (lf 990910678565584966) (lf 17248985305) (lf 17248985305)) (lf 139647037456430)) (node (node (lf 12013838499) (lf 8412679166894570913844) (lf 12013838499) (lf 12013838499)) (node (lf 52232641372183) (lf 124805710676006) (lf 52232641372183) (lf 52232641372183)) (lf 3195149) (lf 1026940570734198874))) (node (node (node (lf 79791760605869320014184452) (lf 10603987028) (lf 79791760605869320014184452) (lf 79791760605869320014184452)) (node (lf 3959873587) (lf 9298140900131284402234) (lf 3959873587) (lf 3959873587)) (node (lf 57731139018789) (lf 1153043559927758862) (lf 57731139018789) (lf 57731139018789)) (lf 3473749)) (node (node (lf 12147957909) (lf 117653516222508) (lf 12147957909) (lf 12147957909)) (node (lf 9224227824150620029082) (lf 9372081014206750490710) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 974947) (lf 990893084902883376) (lf 974947) (lf 974947)) (lf 10604306486)) (node (node (lf 12684894349) (lf 138546787287086) (lf 12684894349) (lf 12684894349)) (node (lf 7047028805) (lf 1022401787874983958) (lf 7047028805) (lf 7047028805)) (lf 2056411) (lf 9060384822)) (node (node (lf 8412526037914533249156) (lf 102259682132022) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 8191327264458147414166) (lf 1022421581366280248) (lf 8191327264458147414166) (lf 8191327264458147414166)) (lf 3211543) (lf 1135033558995271782)))) (node (node (node (node (lf 155659) (lf 102265185058862) (lf 155659) (lf 155659)) (node (lf 7046766629) (lf 139646433132598) (lf 7046766629) (lf 7046766629)) (node (lf 12765696389844703002650) (lf 1022435875822960708) (lf 12765696389844703002650) (lf 12765696389844703002650)) (lf 3227943)) (node (node (lf 13624270987) (lf 1144039660281905252) (lf 13624270987) (lf 13624270987)) (node (lf 103915996995749) (lf 1026938369496236108) (lf 103915996995749) (lf 103915996995749)) (node (lf 1108012517094375590) (lf 999920073622405142) (lf 1108012517094375590) (lf 1108012517094375590)) (lf 3514795)) (node (node (lf 3825475609) (lf 139646433230892) (lf 3825475609) (lf 3825475609)) (node (lf 140200551866527) (lf 15235252347) (lf 140200551866527) (lf 140200551866527)) (node (lf 9224480056518695862450) (lf 999920075904106552) (lf 9224480056518695862450) (lf 9224480056518695862450)) (lf 9060384812)) (node (node (lf 122606352326799) (lf 1144040757645852718) (lf 122606352326799) (lf 122606352326799)) (node (lf 122059348295822) (lf 124807187529760) (lf 122059348295822) (lf 122059348295822)) (lf 14093884496544365527102) (lf 1135009369605242938))) (node (node (node (lf 1335443) (lf 102265185058870) (lf 1335443) (lf 1335443)) (node (lf 12550758563) (lf 1035953265466703926) (lf 12550758563) (lf 12550758563)) (node (lf 16913244378) (lf 1153018271025725452) (lf 16913244378) (lf 16913244378)) (lf 3408183)) (node (node (lf 3288473615) (lf 1135006070465789996) (lf 3288473615) (lf 3288473615)) (node (lf 31339772698647) (lf 117654187327572) (lf 31339772698647) (lf 31339772698647)) (node (lf 2056429) (lf 120958896832544) (lf 2056429) (lf 2056429)) (lf 3359091)) (node (node (lf 1270064574753816586) (lf 5100716078) (lf 1270064574753816586) (lf 1270064574753816586)) (node (lf 13624713411) (lf 124809334849548) (lf 13624713411) (lf 13624713411)) (node (lf 8523800631) (lf 17181671612) (lf 8523800631) (lf 8523800631)) (lf 102263641554990)) (node (node (lf 8191210140077751713934) (lf 98962489573428) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 64327403610133) (lf 124809335046180) (lf 64327403610133) (lf 64327403610133)) (lf 3260675) (lf 9060483156))) (node (node (node (lf 319495) (lf 1135009371282964538) (lf 319495) (lf 319495)) (node (lf 91277957943849737030778894) (lf 1026922976333430842) (lf 91277957943849737030778894) (lf 91277957943849737030778894)) (node (lf 53332690018337) (lf 1153022669206519822) (lf 53332690018337) (lf 53332690018337)) (lf 3260741)) (node (node (lf 14161207443) (lf 102261024309292) (lf 14161207443) (lf 14161207443)) (node (lf 11585104751532957909034) (lf 1144052852273938516) (lf 11585104751532957909034) (lf 11585104751532957909034)) (node (lf 16980484325) (lf 999920074561929252) (lf 16980484325) (lf 16980484325)) (lf 3539325)) (node (node (lf 120409073868939) (lf 1135009369000722478) (lf 120409073868939) (lf 120409073868939)) (node (lf 56630687899719) (lf 140752723230734) (lf 56630687899719) (lf 56630687899719)) (node (lf 140753999134936) (lf 140752254074968) (lf 140753999134936) (lf 140753999134936)) (lf 981883683873701940)) (node (node (lf 8338730055520019054755) (lf 8412697181293080428596) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 119311441748119) (lf 1022421580829409328) (lf 119311441748119) (lf 119311441748119)) (lf 3162383) (lf 125353386082400))) (node (node (node (lf 1253509) (lf 981902377114878038) (lf 1253509) (lf 1253509)) (node (lf 12148170915) (lf 1135009369001033786) (lf 12148170915) (lf 12148170915)) (node (lf 130307497435301) (lf 1153018271562596372) (lf 130307497435301) (lf 130307497435301)) (lf 3490135)) (node (node (lf 10256777027746147745798) (lf 126450682986540) (lf 10256777027746147745798) (lf 10256777027746147745798)) (node (lf 12685107381) (lf 1144034160576036954) (lf 12685107381) (lf 12685107381)) (node (lf 679987) (lf 140750106263600) (lf 679987) (lf 679987)) (lf 117658348478550)) (node (node (lf 14832279693) (lf 1026938369496236078) (lf 14832279693) (lf 14832279693)) (node (lf 5167996939) (lf 124807187447830) (lf 5167996939) (lf 5167996939)) (lf 1711436586065756268) (lf 126452763508790)) (node (node (lf 56628540203047) (lf 1026922976333217846) (lf 56628540203047) (lf 56628540203047)) (node (lf 9076798001593970114710) (lf 1022439173552586808) (lf 9076798001593970114710) (lf 9076798001593970114710)) (lf 3326231) (lf 1144052852273938439)))) (node (node (node (node (lf 548899) (lf 10603986990) (lf 548899) (lf 548899)) (node (lf 11342766245) (lf 1035945568885194806) (lf 11342766245) (lf 11342766245)) (node (lf 122610379350227) (lf 140752723673156) (lf 122610379350227) (lf 122610379350227)) (lf 3375405)) (node (node (lf 42334217707533) (lf 102258474074156) (lf 42334217707533) (lf 42334217707533)) (node (lf 101716973625493) (lf 119853210615884) (lf 101716973625493) (lf 101716973625493)) (node (lf 893027) (lf 855787293628678170) (lf 893027) (lf 893027)) (lf 3506533)) (node (node (lf 12416393367) (lf 1144040757645852716) (lf 12416393367) (lf 12416393367)) (node (lf 139650796044446) (lf 1022399588180606988) (lf 139650796044446) (lf 139650796044446)) (node (lf 7852564565) (lf 972881985733853246) (lf 7852564565) (lf 7852564565)) (lf 9060483116)) (node (node (lf 122606218076311) (lf 98962489393204) (lf 122606218076311) (lf 122606218076311)) (node (lf 6107619411) (lf 124809335013408) (lf 6107619411) (lf 6107619411)) (lf 1153061709118619870) (lf 1144016568994218042))) (node (node (node (lf 1089541) (lf 119857371365430) (lf 1089541) (lf 1089541)) (node (lf 11068532859376786292772) (lf 1144052852273938486) (lf 11068532859376786292772) (lf 11068532859376786292772)) (node (lf 69825498701911) (lf 990910674673270796) (lf 69825498701911) (lf 69825498701911)) (lf 3359035)) (node (node (lf 1204243) (lf 5637586988) (lf 1204243) (lf 1204243)) (node (lf 93696104730989123407855638) (lf 119853210615892) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 1859755) (lf 990899680899006496) (lf 1859755) (lf 1859755)) (lf 3506547)) (node (node (lf 14698143899) (lf 6442893358) (lf 14698143899) (lf 14698143899)) (node (lf 8338874188302428700867) (lf 1022399588314824718) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 2089207) (lf 990900782423916606) (lf 2089207) (lf 2089207)) (lf 119855827861550)) (node (node (lf 1297089471455625232) (lf 963869282075836468) (lf 1297089471455625232) (lf 1297089471455625232)) (node (lf 12544308436063486623764) (lf 1022418281623388198) (lf 12544308436063486623764) (lf 12544308436063486623764)) (lf 3547567) (lf 138547525812308))) (node (node (node (lf 1368199) (lf 119857371365452) (lf 1368199) (lf 1368199)) (node (lf 3288702993) (lf 8043744288718243676218) (lf 3288702993) (lf 3288702993)) (node (lf 827491) (lf 990896381156114446) (lf 827491) (lf 827491)) (lf 3260743)) (node (node (lf 1220629) (lf 5637767212) (lf 1220629) (lf 1220629)) (node (lf 105016045559987) (lf 9371927891819419615318) (lf 105016045559987) (lf 105016045559987)) (node (lf 2105581) (lf 1153018272770555942) (lf 2105581) (lf 2105581)) (lf 3441023)) (node (node (lf 10403094669) (lf 6443073582) (lf 10403094669) (lf 10403094669)) (node (lf 12027736550504451858438) (lf 1022408384810631188) (lf 12027736550504451858438) (lf 12027736550504451858438)) (node (lf 140753998905528) (lf 17181671528) (lf 140753998905528) (lf 140753998905528)) (lf 1026919680147488820)) (node (node (lf 88255274378863047984037892) (lf 1026919677798645812) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 119311441649815) (lf 124809335144496) (lf 119311441649815) (lf 119311441649815)) (lf 3326223) (lf 139646433230855))) (node (node (node (lf 1006739467) (lf 1144031963700510806) (lf 1006739467) (lf 1006739467)) (node (lf 837768498751226002) (lf 9298194943326812946490) (lf 837768498751226002) (lf 837768498751226002)) (node (lf 1099004218327990436) (lf 990896381558767636) (lf 1099004218327990436) (lf 1099004218327990436)) (lf 3277145)) (node (node (lf 711652314142883974) (lf 117654187327532) (lf 711652314142883974) (lf 711652314142883974)) (node (lf 138551150198964) (lf 9298194960918998990938) (lf 138551150198964) (lf 138551150198964)) (node (lf 2007267) (lf 1153029268558086192) (lf 2007267) (lf 2007267)) (lf 125354929872996)) (node (node (lf 990879889287708812) (lf 1026940568519524398) (lf 990879889287708812) (lf 990879889287708812)) (node (lf 1794251) (lf 124809334931478) (lf 1794251) (lf 1794251)) (lf 208915598835820) (lf 139646903238710)) (node (node (lf 88859811120685952419553286) (lf 5637767222) (lf 88859811120685952419553286) (lf 88859811120685952419553286)) (node (lf 53332287348809) (lf 138001461510206) (lf 53332287348809) (lf 53332287348809)) (lf 3277083) (lf 10603642924)))) (node (node (node (node (lf 1335429) (lf 98966650322996) (lf 1335429) (lf 1335429)) (node (lf 12416524453) (lf 1026940568519524406) (lf 12416524453) (lf 12416524453)) (node (lf 121510733373595) (lf 140752723689542) (lf 121510733373595) (lf 121510733373595)) (lf 3359023)) (node (node (lf 1171471) (lf 125351036829740) (lf 1171471) (lf 1171471)) (node (lf 9002857885867424759972) (lf 1144034160575987788) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 1007727) (lf 990910675612794906) (lf 1007727) (lf 1007727)) (lf 3228009)) (node (node (lf 12416458905) (lf 963869282075574318) (lf 12416458905) (lf 12416458905)) (node (lf 4228259873) (lf 1022408384273760268) (lf 4228259873) (lf 4228259873)) (node (lf 2007269) (lf 140750240579646) (lf 2007269) (lf 2007269)) (lf 138547391594540)) (node (node (lf 122606218043535) (lf 1144013269854765108) (lf 122606218043535) (lf 122606218043535)) (node (lf 14698569923) (lf 1022408385884373028) (lf 14698569923) (lf 14698569923)) (lf 17249067261) (lf 9060483148))) (node (node (node (lf 565253) (lf 138549069316150) (lf 565253) (lf 565253)) (node (lf 34637904994343) (lf 102261024456762) (lf 34637904994343) (lf 34637904994343)) (node (lf 17114587355) (lf 1153009475066789902) (lf 17114587355) (lf 17114587355)) (lf 3506491)) (node (node (lf 1812127763) (lf 125351036895276) (lf 1812127763) (lf 1812127763)) (node (lf 3825655849) (lf 1144034160575987796) (lf 3825655849) (lf 3825655849)) (node (lf 8389501029) (lf 140752253616160) (lf 8389501029) (lf 8389501029)) (lf 3187075)) (node (node (lf 14698111115) (lf 139646432886830) (lf 14698111115) (lf 14698111115)) (node (lf 55531042054213) (lf 1022413881966198798) (lf 55531042054213) (lf 55531042054213)) (node (lf 16577781975) (lf 140752253861950) (lf 16577781975) (lf 16577781975)) (lf 126452763508782)) (node (node (lf 2617548835) (lf 1135006070466052148) (lf 2617548835) (lf 2617548835)) (node (lf 52232775721031) (lf 1022425978204897318) (lf 52232775721031) (lf 52232775721031)) (lf 3227913) (lf 1026938371845161046))) (node (node (node (lf 598023) (lf 138549069316172) (lf 598023) (lf 598023)) (node (lf 3691421747) (lf 9371909862027747311674) (lf 3691421747) (lf 3691421747)) (node (lf 1892579) (lf 990910674807488526) (lf 1892579) (lf 1892579)) (lf 3457357)) (node (node (lf 10182981044251920580612) (lf 125351037075500) (lf 10182981044251920580612) (lf 10182981044251920580612)) (node (lf 105015911276715) (lf 8486529212276024311894) (lf 105015911276715) (lf 105015911276715)) (node (lf 17181802672) (lf 1153029267886997542) (lf 17181802672) (lf 17181802672)) (lf 8926167047)) (node (node (lf 14832328845) (lf 117653516222510) (lf 14832328845) (lf 14832328845)) (node (lf 4899528773) (lf 1022424877485293588) (lf 4899528773) (lf 4899528773)) (lf 1007707) (lf 102263641554998)) (node (node (lf 125906229436579) (lf 9371972909123995729972) (lf 125906229436579) (lf 125906229436579)) (node (lf 122609976533143) (lf 140752723509296) (lf 122609976533143) (lf 122609976533143)) (lf 3277077) (lf 1144039658604183652))) (node (node (node (lf 1812062219) (lf 1135026963469008986) (lf 1812062219) (lf 1812062219)) (node (lf 31339638464533) (lf 119852807913548) (lf 31339638464533) (lf 31339638464533)) (node (lf 57731273252903) (lf 990888685111476246) (lf 57731273252903) (lf 57731273252903)) (lf 3440987)) (node (node (lf 963857191810515078) (lf 119853210615852) (lf 963857191810515078) (lf 963857191810515078)) (node (lf 8523341883) (lf 1144039658134208608) (lf 8523341883) (lf 8523341883)) (node (lf 2023651) (lf 999920075367235632) (lf 2023651) (lf 2023651)) (lf 139648581034110)) (node (node (lf 88521357615255) (lf 125351037239342) (lf 88521357615255) (lf 88521357615255)) (node (lf 42336231399437) (lf 1022421579353014298) (lf 42336231399437) (lf 42336231399437)) (lf 9445872513900345131196) (lf 102263641702458)) (node (node (lf 126455045701766) (lf 126450682921014) (lf 126455045701766) (lf 126455045701766)) (node (lf 103971162662587912732344344) (lf 15235252328) (lf 103971162662587912732344344) (lf 103971162662587912732344344)) (lf 3244321) (lf 119857371365420))))) (node (node (node (node (node (lf 155655) (lf 139648580960300) (lf 155655) (lf 155655)) (node (lf 7046766631) (lf 6443139126) (lf 7046766631) (lf 7046766631)) (node (lf 1794139) (lf 138003474792510) (lf 1794139) (lf 1794139)) (lf 3227941)) (node (node (lf 13624254603) (lf 139648580960352) (lf 13624254603) (lf 13624254603)) (node (lf 11363716797751741415444) (lf 139646433132620) (lf 11363716797751741415444) (lf 11363716797751741415444)) (node (lf 135255434215590) (lf 990896381692985366) (lf 135255434215590) (lf 135255434215590)) (lf 3375457)) (node (node (lf 2214797333) (lf 125351037239340) (lf 2214797333) (lf 2214797333)) (node (lf 69823216705591) (lf 9372081021903331885156) (lf 69823216705591) (lf 69823216705591)) (node (lf 1859795) (lf 140750106329144) (lf 1859795) (lf 1859795)) (lf 102263641554988)) (node (node (lf 105014166282391) (lf 1135032458745249838) (lf 105014166282391) (lf 105014166282391)) (node (lf 1827015) (lf 1022407286104293408) (lf 1827015) (lf 1827015)) (lf 14093884496544902529118) (lf 102263641866298))) (node (node (node (lf 1597575) (lf 1026919681690992692) (lf 1597575) (lf 1597575)) (node (lf 3959791659) (lf 126450683084854) (lf 3959791659) (lf 3959791659)) (node (lf 9224362949183415074970) (lf 17181728988) (lf 9224362949183415074970) (lf 9224362949183415074970)) (lf 3424565)) (node (node (lf 86871016292486) (lf 981883680853491756) (lf 86871016292486) (lf 86871016292486)) (node (lf 34638441930791) (lf 1144039658134208588) (lf 34638441930791) (lf 34638441930791)) (node (lf 614443) (lf 846777895753285664) (lf 614443) (lf 614443)) (lf 3539307)) (node (node (lf 50031738707987) (lf 1135006070465789998) (lf 50031738707987) (lf 50031738707987)) (node (lf 1597507) (lf 1022424876948422668) (lf 1597507) (lf 1597507)) (node (lf 2023543) (lf 120960776110168) (lf 2023543) (lf 2023543)) (lf 8925921326)) (node (node (lf 8191210140627843104918) (lf 98961684267060) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 46734814781461) (lf 1022424878559035428) (lf 46734814781461) (lf 46734814781461)) (lf 3187075) (lf 139647037456460))) (node (node (node (lf 1105927) (lf 981886983952089146) (lf 1105927) (lf 1105927)) (node (lf 91277957943850287122169894) (lf 963872580610719802) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (node (lf 140202699579551) (lf 846773496498749454) (lf 140202699579551) (lf 140202699579551)) (lf 3473729)) (node (node (lf 14161191059) (lf 102260219002924) (lf 14161191059) (lf 14161191059)) (node (lf 101716906541208) (lf 1144039658134208596) (lf 101716906541208) (lf 101716906541208)) (node (lf 7315497005) (lf 855787294299766820) (lf 7315497005) (lf 7315497005)) (lf 3441021)) (node (node (lf 120407194820747) (lf 102261024309294) (lf 120407194820747) (lf 120407194820747)) (node (lf 125357547602052) (lf 1022425976594284558) (lf 125357547602052) (lf 125357547602052)) (node (lf 17248985273) (lf 999920076843630662) (lf 17248985273) (lf 17248985273)) (lf 98965106638900)) (node (node (lf 11476983971) (lf 9298122882434240004148) (lf 11476983971) (lf 11476983971)) (node (lf 103367511432038939215151174) (lf 140752723427366) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (lf 3244301) (lf 1035947770123173978))) (node (node (node (lf 1106053) (lf 126454441230420) (lf 1106053) (lf 1106053)) (node (lf 3691405347) (lf 9371927876426256826426) (lf 3691405347) (lf 3691405347)) (node (lf 107598678076773038304280644) (lf 140747018665998) (lf 107598678076773038304280644) (lf 107598678076773038304280644)) (lf 3490133)) (node (node (lf 810731505810817156) (lf 119852807913516) (lf 810731505810817156) (lf 810731505810817156)) (node (lf 9224227824150619963546) (lf 1026940568519573594) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 974931) (lf 1153022671488221232) (lf 974931) (lf 974931)) (lf 102265185689658)) (node (node (lf 14832377997) (lf 139646433132590) (lf 14832377997) (lf 14832377997)) (node (lf 7047159881) (lf 1022405086409916438) (lf 7047159881) (lf 7047159881)) (lf 2056379) (lf 119855827861558)) (node (node (lf 1026919682161262724) (lf 102260219002934) (lf 1026919682161262724) (lf 1026919682161262724)) (node (lf 9076798002144061571222) (lf 1022424879901212728) (lf 9076798002144061571222) (lf 9076798002144061571222)) (lf 3227927) (lf 1144040758115811430)))) (node (node (node (node (lf 286731) (lf 10603888686) (lf 286731) (lf 286731)) (node (lf 3825606697) (lf 981902372551442486) (lf 3825606697) (lf 3825606697)) (node (lf 12765696389844702937114) (lf 124809335308356) (lf 12765696389844702937114) (lf 12765696389844702937114)) (lf 3260711)) (node (node (lf 13624369291) (lf 1135033560538775654) (lf 13624369291) (lf 13624369291)) (node (lf 99517816152213) (lf 1035945568885194828) (lf 99517816152213) (lf 99517816152213)) (node (lf 1621353597059530792) (lf 140752253534230) (lf 1621353597059530792) (lf 1621353597059530792)) (lf 3375461)) (node (node (lf 5972959257) (lf 1035953265466703916) (lf 5972959257) (lf 5972959257)) (node (lf 12819316894) (lf 124809066274904) (lf 12819316894) (lf 12819316894)) (node (lf 8389566565) (lf 140752253812792) (lf 8389566565) (lf 8389566565)) (lf 119855693643820)) (node (node (lf 122608365609119) (lf 1144052852273938478) (lf 122608365609119) (lf 122608365609119)) (node (lf 1728595) (lf 1022424878290599968) (lf 1728595) (lf 1728595)) (lf 115457101795695841518534718) (lf 1135009369000722439))) (node (node (node (lf 1597587) (lf 10603823158) (lf 1597587) (lf 1597587)) (node (lf 12550758539) (lf 1135032458745249846) (lf 12550758539) (lf 12550758539)) (node (lf 1826911) (lf 855787292689154060) (lf 1826911) (lf 1826911)) (lf 3424567)) (node (node (lf 2214731789) (lf 1144013269854748716) (lf 2214731789) (lf 2214731789)) (node (lf 34638307581975) (lf 1026938369496236116) (lf 34638307581975) (lf 34638307581975)) (node (lf 1941707) (lf 140750106132512) (lf 1941707) (lf 1941707)) (lf 3391859)) (node (node (lf 10671579283) (lf 5637586990) (lf 10671579283) (lf 10671579283)) (node (lf 14161584323) (lf 1022439170599796748) (lf 14161584323) (lf 14161584323)) (node (lf 7986798679) (lf 140752388063326) (lf 7986798679) (lf 7986798679)) (lf 8926101550)) (node (node (lf 1318945) (lf 1035926877187440692) (lf 1318945) (lf 1318945)) (node (lf 64327135043605) (lf 124805576458276) (lf 64327135043605) (lf 64327135043605)) (lf 3416479) (lf 125353251864660))) (node (node (node (lf 581639) (lf 1144016570537721914) (lf 581639) (lf 581639)) (node (lf 1450033) (lf 1035930175722389562) (lf 1450033) (lf 1450033)) (node (lf 193520556818520) (lf 855787292823371790) (lf 193520556818520) (lf 193520556818520)) (lf 3342661)) (node (node (lf 12013756563) (lf 1026922976333217836) (lf 12013756563) (lf 12013756563)) (node (lf 11585104751532957909018) (lf 981902372954128470) (lf 11585104751532957909018) (lf 11585104751532957909018)) (node (lf 8523735143) (lf 140752253648932) (lf 8523735143) (lf 8523735143)) (lf 3359103)) (node (node (lf 10805797013) (lf 1144016568389681198) (lf 10805797013) (lf 10805797013)) (node (lf 12027664485213765386246) (lf 140754333843470) (lf 12027664485213765386246) (lf 12027664485213765386246)) (node (lf 140753999134904) (lf 1153043564893814872) (lf 140753999134904) (lf 140753999134904)) (lf 98965106982964)) (node (node (lf 1351717) (lf 8486484157588052852788) (lf 1351717) (lf 1351717)) (node (lf 122610110881991) (lf 1022424879364341808) (lf 122610110881991) (lf 122610110881991)) (lf 3211535) (lf 126452897726560))) (node (node (node (lf 1384581) (lf 117658348159062) (lf 1384581) (lf 1384581)) (node (lf 12148170899) (lf 1144016568389992506) (lf 12148170899) (lf 12148170899)) (node (lf 1099008066820260036) (lf 855787293226024980) (lf 1099008066820260036) (lf 1099008066820260036)) (lf 3178841)) (node (node (lf 10256777044238889312262) (lf 138546787287084) (lf 10256777044238889312262) (lf 10256777044238889312262)) (node (lf 139100906021045) (lf 8486529214475047567450) (lf 139100906021045) (lf 139100906021045)) (node (lf 111830139851395718072385586) (lf 990896383437815856) (lf 111830139851395718072385586) (lf 111830139851395718072385586)) (lf 119857371734106)) (node (node (lf 14832607381) (lf 1135024762163740718) (lf 14832607381) (lf 14832607381)) (node (lf 6107521091) (lf 1022424877619511318) (lf 6107521091) (lf 6107521091)) (lf 208915598884980) (lf 126452897726518)) (node (node (lf 88858040197222780681601030) (lf 1035930175722176566) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 1777753) (lf 124806918635576) (lf 1777753) (lf 1777753)) (lf 3162395) (lf 1144052852877934716)))) (node (node (node (node (lf 77978150488493595035746308) (lf 125354929586222) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 11879653543) (lf 1135024762163740726) (lf 11879653543) (lf 11879653543)) (node (lf 122610379350171) (lf 1022435875957178438) (lf 122610379350171) (lf 122610379350171)) (lf 3440941)) (node (node (lf 9887652990688889487364) (lf 117653515911212) (lf 9887652990688889487364) (lf 9887652990688889487364)) (node (lf 134702591025301) (lf 1026940568519524428) (lf 134702591025301) (lf 134702591025301)) (node (lf 893003) (lf 120958896783386) (lf 893003) (lf 893003)) (lf 3457383)) (node (node (lf 14563877015) (lf 1144052852273938476) (lf 14563877015) (lf 14563877015)) (node (lf 17047216286) (lf 1022401787203895308) (lf 17047216286) (lf 17047216286)) (node (lf 7852564533) (lf 120959031279678) (lf 7852564533) (lf 7852564533)) (lf 125353251864620)) (node (node (lf 122606218076303) (lf 1026919677798301748) (lf 122606218076303) (lf 122606218076303)) (node (lf 14698602707) (lf 1022439171941974048) (lf 14698602707) (lf 14698602707)) (lf 1153061709118619838) (lf 8926167116))) (node (node (node (lf 106501) (lf 10603986998) (lf 106501) (lf 106501)) (node (lf 11068532859376786292748) (lf 102260219150394) (lf 11068532859376786292748) (lf 11068532859376786292748)) (node (lf 69825364451415) (lf 1153002877996924942) (lf 69825364451415) (lf 69825364451415)) (lf 3391803)) (node (node (lf 1543675923) (lf 117653515976748) (lf 1543675923) (lf 1543675923)) (node (lf 1515577) (lf 1026940568519524436) (lf 1515577) (lf 1515577)) (node (lf 1663147) (lf 1153029267484344352) (lf 1663147) (lf 1663147)) (lf 3539315)) (node (node (lf 12550627475) (lf 125351036895278) (lf 12550627475) (lf 12550627475)) (node (lf 1613893) (lf 1022405085873045518) (lf 1613893) (lf 1613893)) (node (lf 2023655) (lf 990910678028714046) (lf 2023655) (lf 2023655)) (lf 9060483118)) (node (node (lf 10805829785) (lf 981883680853753908) (lf 10805829785) (lf 10805829785)) (node (lf 12544308434414017740820) (lf 124807187578918) (lf 12544308434414017740820) (lf 12544308434414017740820)) (lf 3383707) (lf 139647037456468))) (node (node (node (lf 1630343) (lf 10603987020) (lf 1630343) (lf 1630343)) (node (lf 11215841098488869093392) (lf 963872581281824826) (lf 11215841098488869093392) (lf 11215841098488869093392)) (node (lf 843875) (lf 1153025967741452302) (lf 843875) (lf 843875)) (lf 3293511)) (node (node (lf 46732801122323) (lf 117653516156972) (lf 46732801122323) (lf 46732801122323)) (node (lf 105016045559979) (lf 1026938369496318038) (lf 105016045559979) (lf 105016045559979)) (node (lf 17248919729) (lf 855787294433984550) (lf 17248919729) (lf 17248919729)) (lf 3473791)) (node (node (lf 12684845205) (lf 125351037075502) (lf 12684845205) (lf 12684845205)) (node (lf 14430036163) (lf 1022413882368851988) (lf 14430036163) (lf 14430036163)) (lf 140753864687800) (lf 1035926879402246196)) (node (node (lf 88255274414891845003001860) (lf 1035926877187604532) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 135804250415255) (lf 1022439173015715888) (lf 135804250415255) (lf 135804250415255)) (lf 3178773) (lf 139647037456480))) (node (node (node (lf 1812045835) (lf 119857371414618) (lf 1812045835) (lf 1812045835)) (node (lf 1482805) (lf 9371981919621785370682) (lf 1482805) (lf 1482805)) (node (lf 9003074083391570215076) (lf 1153029266679037972) (lf 9003074083391570215076) (lf 9003074083391570215076)) (lf 3342681)) (node (node (lf 7895918115861830975622) (lf 1026938369496236076) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 1564735) (lf 9372081016405773746266) (lf 1564735) (lf 1564735)) (node (lf 2007251) (lf 1153030368069730352) (lf 2007251) (lf 2007251)) (lf 126454441500774)) (node (node (lf 990895282853200020) (lf 1035947767908483118) (lf 990895282853200020) (lf 990895282853200020)) (node (lf 1663115) (lf 124804636934166) (lf 1663115) (lf 1663115)) (lf 141304224522429) (lf 139647037456438)) (node (node (lf 92370185240710) (lf 117653516156982) (lf 92370185240710) (lf 92370185240710)) (node (lf 53332287348761) (lf 124807724630084) (lf 53332287348761) (lf 53332287348761)) (lf 3293467) (lf 10603823148)))) (node (node (node (node (lf 1597573) (lf 98966650388532) (lf 1597573) (lf 1597573)) (node (lf 12416589993) (lf 1035947767908483126) (lf 12416589993) (lf 12416589993)) (node (lf 122610245066907) (lf 124809335472216) (lf 122610245066907) (lf 122610245066907)) (lf 3408175)) (node (node (lf 1215980696489771014) (lf 138546786975788) (lf 1215980696489771014) (lf 1215980696489771014)) (node (lf 9002857885867424759956) (lf 126450683084876) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 909387) (lf 140752253567002) (lf 909387) (lf 909387)) (lf 3309929)) (node (node (lf 14563942553) (lf 981883680853491758) (lf 14563942553) (lf 14563942553)) (node (lf 3825606689) (lf 1022413881831981068) (lf 3825606689) (lf 3825606689)) (node (lf 2007221) (lf 120959433932868) (lf 2007221) (lf 2007221)) (lf 138547525812268)) (node (node (lf 122608365592727) (lf 837768491838160948) (lf 122608365592727) (lf 122608365592727)) (node (lf 14698569875) (lf 1022413883442593828) (lf 14698569875) (lf 14698569875)) (lf 17249067261) (lf 125353251864652))) (node (node (node (lf 1155205) (lf 139648580960310) (lf 1155205) (lf 1155205)) (node (lf 26941189316623) (lf 1026922976333365306) (lf 26941189316623) (lf 26941189316623)) (node (lf 14967070879) (lf 1153011674090078222) (lf 14967070879) (lf 14967070879)) (lf 3522875)) (node (node (lf 3422773267) (lf 126450682740780) (lf 3422773267) (lf 3422773267)) (node (lf 3825655833) (lf 126450683084884) (lf 3825655833) (lf 3825655833)) (node (lf 7315693645) (lf 6789194542823244169252) (lf 7315693645) (lf 7315693645)) (lf 3219847)) (node (node (lf 14698373275) (lf 102259682132014) (lf 14698373275) (lf 14698373275)) (node (lf 55531042086981) (lf 1022418280012775438) (lf 55531042086981) (lf 55531042086981)) (node (lf 17249001689) (lf 1153043563148984382) (lf 17249001689) (lf 17249001689)) (lf 138547391594542)) (node (node (lf 87650737709102135901454371) (lf 1144013269855010868) (lf 87650737709102135901454371) (lf 87650737709102135901454371)) (node (lf 52232775720983) (lf 1022435873809694758) (lf 52232775720983) (lf 52232775720983)) (lf 3260681) (lf 1135024762902249558))) (node (node (node (lf 204817) (lf 139648580960332) (lf 204817) (lf 204817)) (node (lf 3959857203) (lf 981886979791339578) (lf 3959857203) (lf 3959857203)) (node (lf 1859779) (lf 1153040261392826382) (lf 1859779) (lf 1859779)) (lf 3490125)) (node (node (lf 83418980840614172431630340) (lf 126450682921004) (lf 83418980840614172431630340) (lf 83418980840614172431630340)) (node (lf 105015911211163) (lf 9371972927815693402198) (lf 105015911211163) (lf 105015911211163)) (node (lf 974965) (lf 999920074696146982) (lf 974965) (lf 974965)) (lf 10604306476)) (node (node (lf 14832607387) (lf 119852807913518) (lf 14832607387) (lf 14832607387)) (node (lf 5973286983) (lf 1022435872601735188) (lf 5973286983) (lf 5973286983)) (lf 1007675) (lf 8926101558)) (node (node (lf 125906229469349) (lf 9298194940028278063156) (lf 125906229469349) (lf 125906229469349)) (node (lf 135804653068439) (lf 140749300523056) (lf 135804653068439) (lf 135804653068439)) (lf 3293461) (lf 1144039658134208519))) (node (node (node (lf 5033385995) (lf 1144034162723766362) (lf 5033385995) (lf 5033385995)) (node (lf 11363446580124630417428) (lf 6443139148) (lf 11363446580124630417428) (lf 11363446580124630417428)) (node (lf 108203214782563847118798886) (lf 1153018271696814102) (lf 108203214782563847118798886) (lf 108203214782563847118798886)) (lf 3473755)) (node (node (lf 1677910037) (lf 1026940568519524396) (lf 1677910037) (lf 1677910037)) (node (lf 4228309039) (lf 1135033558256894048) (lf 4228309039) (lf 4228309039)) (node (lf 2023635) (lf 140752253747248) (lf 2023635) (lf 2023635)) (lf 8925855788)) (node (node (lf 88521357615247) (lf 126450683084846) (lf 88521357615247) (lf 88521357615247)) (node (lf 1495254455082893380) (lf 1022424877887946778) (lf 1495254455082893380) (lf 1495254455082893380)) (lf 9445872513900345000124) (lf 102263507550266)) (node (node (lf 1384489) (lf 138546787221558) (lf 1384489) (lf 1384489)) (node (lf 12691760790363645214744) (lf 17181728956) (lf 12691760790363645214744) (lf 12691760790363645214744)) (lf 3277089) (lf 10603986988))))) (node (node (node (node (node (lf 286727) (lf 98966650126382) (lf 286727) (lf 286727)) (node (lf 3288670245) (lf 125351037141046) (lf 3288670245) (lf 3288670245)) (node (lf 52232909840411) (lf 124807321288766) (lf 52232909840411) (lf 52232909840411)) (lf 3309861)) (node (node (lf 10403045515) (lf 1035953269224816740) (lf 10403045515) (lf 10403045515)) (node (lf 101716973740197) (lf 981902372551442508) (lf 101716973740197) (lf 101716973740197)) (node (lf 127008761233574) (lf 990900779739562006) (lf 127008761233574) (lf 127008761233574)) (lf 3408225)) (node (node (lf 3825410069) (lf 126450683084844) (lf 3825410069) (lf 3825410069)) (node (lf 69823216705583) (lf 9372081023002843512934) (lf 69823216705583) (lf 69823216705583)) (node (lf 1859763) (lf 1153025970560024632) (lf 1859763) (lf 1859763)) (lf 8926101548)) (node (node (lf 122606352326807) (lf 1144039658134208558) (lf 122606352326807) (lf 122606352326807)) (node (lf 1630351) (lf 1022408385615937568) (lf 1630351) (lf 1630351)) (lf 14093884496544902529086) (lf 1026922978548154426))) (node (node (node (lf 1335435) (lf 1135006072748081204) (lf 1335435) (lf 1335435)) (node (lf 3959808043) (lf 138546787385398) (lf 3959808043) (lf 3959808043)) (node (lf 9224371956382669815962) (lf 17181728872) (lf 9224371956382669815962) (lf 9224371956382669815962)) (lf 3473717)) (node (node (lf 1140973581) (lf 98962489376812) (lf 1140973581) (lf 1140973581)) (node (lf 34638441930775) (lf 1135033558256894028) (lf 34638441930775) (lf 34638441930775)) (node (lf 109412288176133264657432618) (lf 1153022670414479392) (lf 109412288176133264657432618) (lf 109412288176133264657432618)) (lf 3285391)) (node (node (lf 50031738707979) (lf 1144013269854748718) (lf 50031738707979) (lf 50031738707979)) (node (lf 4765294659) (lf 1022425976460066828) (lf 4765294659) (lf 4765294659)) (node (lf 8523800679) (lf 140751985410136) (lf 8523800679) (lf 8523800679)) (lf 9060139054)) (node (node (lf 8191210140627843104910) (lf 963869282075770932) (lf 8191210140627843104910) (lf 8191210140627843104910)) (node (lf 64327403610181) (lf 1022425978070679588) (lf 64327403610181) (lf 64327403610181)) (lf 3195139) (lf 117656804573268))) (node (node (node (lf 122887) (lf 102265185370170) (lf 122887) (lf 122887)) (node (lf 91277957943850287122169870) (lf 981886979388637242) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 17114587295) (lf 990888684574605326) (lf 17114587295) (lf 17114587295)) (lf 3522881)) (node (node (lf 10403111059) (lf 963872580610506796) (lf 10403111059) (lf 10403111059)) (node (lf 1531963) (lf 1135033558256894036) (lf 1531963) (lf 1531963)) (node (lf 1941733) (lf 140750106165284) (lf 1941733) (lf 1941733)) (lf 3473789)) (node (node (lf 120409073901723) (lf 1026922976333217838) (lf 120409073901723) (lf 120409073901723)) (node (lf 15302434948) (lf 124809334865934) (lf 15302434948) (lf 15302434948)) (node (lf 16443449529) (lf 140752253927494) (lf 16443449529) (lf 16443449529)) (lf 98964972666932)) (node (node (lf 12013854883) (lf 9371909858729212428340) (lf 12013854883) (lf 12013854883)) (node (lf 103367511432038939215151126) (lf 1022418282294476848) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (lf 3260685) (lf 1135026961925505114))) (node (node (node (lf 1253511) (lf 138549069316180) (lf 1253511) (lf 1253511)) (node (lf 3691405331) (lf 1026922976333529146) (lf 3691405331) (lf 3691405331)) (node (lf 107598678076773038304280612) (lf 990874391325884436) (lf 107598678076773038304280612) (lf 107598678076773038304280612)) (lf 3408215)) (node (node (lf 1237015) (lf 6443139116) (lf 1237015) (lf 1237015)) (node (lf 9224218816401005428890) (lf 1035947767908532314) (lf 9224218816401005428890) (lf 9224218816401005428890)) (node (lf 974899) (lf 855787295105073200) (lf 974899) (lf 974899)) (lf 10604306508)) (node (node (lf 14832607393) (lf 981902372551442478) (lf 14832607393) (lf 14832607393)) (node (lf 5167996995) (lf 1022408384944848918) (lf 5167996995) (lf 5167996995)) (lf 2072701) (lf 9060483126)) (node (node (lf 1026919682362613892) (lf 981886979388424246) (lf 1026919682362613892) (lf 1026919682362613892)) (node (lf 9076770979996205891734) (lf 1022425979412856888) (lf 9076770979996205891734) (lf 9076770979996205891734)) (lf 3277079) (lf 1144040758250029158)))) (node (node (node (node (lf 548875) (lf 117658348077102) (lf 548875) (lf 548875)) (node (lf 7046832169) (lf 117654187327542) (lf 7046832169) (lf 7046832169)) (node (lf 12765696388194831515674) (lf 1022439174357893188) (lf 12765696388194831515674) (lf 12765696388194831515674)) (lf 3309863)) (node (node (lf 7453250302387237781643) (lf 1144052854421438588) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 103916265447589) (lf 1135024762163740748) (lf 103916265447589) (lf 103916265447589)) (node (lf 1621353596925313064) (lf 7969741122048971030554) (lf 1621353596925313064) (lf 1621353596925313064)) (lf 3424613)) (node (node (lf 10268893333) (lf 1135032458745249836) (lf 10268893333) (lf 10268893333)) (node (lf 17047216314) (lf 1022395190134030348) (lf 17047216314) (lf 17047216314)) (node (lf 8389566549) (lf 882809993186279486) (lf 8389566549) (lf 8389566549)) (lf 119855827861548)) (node (node (lf 87421577519247) (lf 963869282075590708) (lf 87421577519247) (lf 87421577519247)) (node (lf 5839167571) (lf 1022425977802244128) (lf 5839167571) (lf 5839167571)) (lf 141304358756543) (lf 1135009369739460666))) (node (node (node (lf 1597603) (lf 10603888694) (lf 1597603) (lf 1597603)) (node (lf 26941055082509) (lf 1144039658134208566) (lf 26941055082509) (lf 26941055082509)) (node (lf 53332690034775) (lf 140750105968652) (lf 53332690034775) (lf 53332690034775)) (lf 3473719)) (node (node (lf 3288473613) (lf 102258474139692) (lf 3288473613) (lf 3288473613)) (node (lf 65425170161703) (lf 1135024762163740756) (lf 65425170161703) (lf 65425170161703)) (node (lf 1941675) (lf 990896382364074016) (lf 1941675) (lf 1941675)) (lf 3424627)) (node (node (lf 10671579275) (lf 117653515976750) (lf 10671579275) (lf 10671579275)) (node (lf 14161600707) (lf 124803965845516) (lf 14161600707) (lf 14161600707)) (node (lf 7986798647) (lf 17181409384) (lf 7986798647) (lf 7986798647)) (lf 8926167086)) (node (node (lf 6509830169) (lf 1135006070465986612) (lf 6509830169) (lf 6509830169)) (node (lf 12544308436063486623812) (lf 140752723410980) (lf 12544308436063486623812) (lf 12544308436063486623812)) (lf 3482023) (lf 125351037140999))) (node (node (node (lf 1171591) (lf 10603888716) (lf 1171591) (lf 1171591)) (node (lf 3288719405) (lf 1135009369000935482) (lf 3288719405) (lf 3288719405)) (node (lf 1585320401457315872) (lf 120958896685070) (lf 1585320401457315872) (lf 1585320401457315872)) (lf 3162439)) (node (node (lf 14161240211) (lf 1035930175722176556) (lf 14161240211) (lf 14161240211)) (node (lf 11585104751532957843482) (lf 8412697199984778100822) (lf 11585104751532957843482) (lf 11585104751532957843482)) (node (lf 7449927727) (lf 846773498109362214) (lf 7449927727) (lf 7449927727)) (lf 3383707)) (node (node (lf 10805797005) (lf 5637767214) (lf 10805797005) (lf 10805797005)) (node (lf 12027736542807803314182) (lf 1022405086275698708) (lf 12027736542807803314182) (lf 12027736542807803314182)) (node (lf 1153056760913395896) (lf 122060555485278) (lf 1153056760913395896) (lf 1153056760913395896)) (lf 1026919680013271092)) (node (node (lf 55528894341157) (lf 9298140896832749518900) (lf 55528894341157) (lf 55528894341157)) (node (lf 135804653084887) (lf 1022425978875985968) (lf 135804653084887) (lf 135804653084887)) (lf 3244303) (lf 138547525812320))) (node (node (node (lf 1384601) (lf 1026938373388664918) (lf 1384601) (lf 1384601)) (node (lf 12550824099) (lf 9298185936127558189114) (lf 12550824099) (lf 12550824099)) (node (lf 1099008066820260004) (lf 120958896734228) (lf 1099008066820260004) (lf 1099008066820260004)) (lf 3211609)) (node (node (lf 118208171548823) (lf 139646433132588) (lf 118208171548823) (lf 118208171548823)) (node (lf 16980091067) (lf 9298185953719744233562) (lf 16980091067) (lf 16980091067)) (node (lf 2023669) (lf 1153025970023153712) (lf 2023669) (lf 2023669)) (lf 10604306528)) (node (node (lf 14832607373) (lf 1144031961552699438) (lf 14832607373) (lf 14832607373)) (node (lf 6107521035) (lf 1022425977131155478) (lf 6107521035) (lf 6107521035)) (lf 208915598884972) (lf 138547391594550)) (node (node (lf 88859811084653856798556166) (lf 1135009369000722486) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 53332287348821) (lf 140752723574840) (lf 53332287348821) (lf 53332287348821)) (lf 3195163) (lf 10603577388)))) (node (node (node (node (lf 1138821) (lf 138549069316142) (lf 1138821) (lf 1138821)) (node (lf 12416524455) (lf 1144031961552699446) (lf 12416524455) (lf 12416524455)) (node (lf 121510733439179) (lf 124809335324742) (lf 121510733439179) (lf 121510733439179)) (lf 3457325)) (node (node (lf 9887797105876965343236) (lf 119852807602220) (lf 9887797105876965343236) (lf 9887797105876965343236)) (node (lf 103915996881045) (lf 1035947767908483148) (lf 103915996881045) (lf 103915996881045)) (node (lf 892971) (lf 140750106083354) (lf 892971) (lf 892971)) (lf 3178857)) (node (node (lf 12416393365) (lf 98959670804526) (lf 12416393365) (lf 12416393365)) (node (lf 4228325425) (lf 1022405085738827788) (lf 4228325425) (lf 4228325425)) (node (lf 7852433461) (lf 999903583498125374) (lf 7852433461) (lf 7852433461)) (lf 125353386082348)) (node (node (lf 122608365592731) (lf 1035926877187260468) (lf 122608365592731) (lf 122608365592731)) (node (lf 14430134467) (lf 124805308022816) (lf 14430134467) (lf 14430134467)) (lf 9445881521099733975230) (lf 9060384844))) (node (node (node (lf 172037) (lf 125354929586230) (lf 172037) (lf 172037)) (node (lf 11068532857727317475340) (lf 963872580610654266) (lf 11068532857727317475340) (lf 11068532857727317475340)) (node (lf 14967070935) (lf 990874390923231246) (lf 14967070935) (lf 14967070935)) (lf 3440955)) (node (node (lf 1812111379) (lf 119852807667756) (lf 1812111379) (lf 1812111379)) (node (lf 3825655861) (lf 1035947767908483156) (lf 3825655861) (lf 3825655861)) (node (lf 1126029664382959786) (lf 1153040262600785952) (lf 1126029664382959786) (lf 1126029664382959786)) (lf 3252619)) (node (node (lf 14698111123) (lf 126450682740782) (lf 14698111123) (lf 14698111123)) (node (lf 55531042021443) (lf 1022407284896333838) (lf 55531042021443) (lf 55531042021443)) (node (lf 2023639) (lf 1153040264614051902) (lf 2023639) (lf 2023639)) (lf 125353251864622)) (node (node (lf 10805821592) (lf 98962489638964) (lf 10805821592) (lf 10805821592)) (node (lf 12544308436063486509076) (lf 1022421580158320678) (lf 12544308436063486509076) (lf 12544308436063486509076)) (lf 3178761) (lf 981902375571374166))) (node (node (node (lf 139271) (lf 125354929586252) (lf 139271) (lf 139271)) (node (lf 1450152) (lf 8486466146488078221370) (lf 1450152) (lf 1450152)) (node (lf 811043) (lf 1153029266276384782) (lf 811043) (lf 811043)) (lf 3342663)) (node (node (lf 46732801155093) (lf 119852807847980) (lf 46732801155093) (lf 46732801155093)) (node (lf 105016045559963) (lf 1135024762163822678) (lf 105016045559963) (lf 105016045559963)) (node (lf 1941681) (lf 140750106181670) (lf 1941681) (lf 1941681)) (lf 3506559)) (node (node (lf 14832328853) (lf 138546787221550) (lf 14832328853) (lf 14832328853)) (node (lf 15503909063) (lf 124807187431444) (lf 15503909063) (lf 15503909063)) (lf 1024123) (lf 1135006071204577332)) (node (node (lf 99517145063587) (lf 1135006070466150452) (lf 99517145063587) (lf 99517145063587)) (node (lf 122609976631447) (lf 124806381764656) (lf 122609976631447) (lf 122609976631447)) (lf 3195157) (lf 1035953267547095140))) (node (node (node (lf 2885787659) (lf 1026940572411920474) (lf 2885787659) (lf 2885787659)) (node (lf 31339638579221) (lf 9372080998813587701818) (lf 31339638579221) (lf 31339638579221)) (node (lf 1892455) (lf 140752253517844) (lf 1892455) (lf 1892455)) (lf 3359067)) (node (node (lf 963853893275631750) (lf 1135024762163740716) (lf 963853893275631750) (lf 963853893275631750)) (node (lf 4228341815) (lf 1035953265466703968) (lf 4228341815) (lf 4228341815)) (node (lf 2007219) (lf 990910677089189936) (lf 2007219) (lf 2007219)) (lf 138549069406332)) (node (node (lf 990895282853200012) (lf 1135026961187029038) (lf 990895282853200012) (lf 990895282853200012)) (node (lf 14698504387) (lf 1022407285701640218) (lf 14698504387) (lf 14698504387)) (lf 139104127525053) (lf 102259682131973)) (node (node (lf 1035920284480454790) (lf 6443073590) (lf 1035920284480454790) (lf 1035920284480454790)) (node (lf 53332287332425) (lf 124809066807384) (lf 53332287332425) (lf 53332287332425)) (lf 3178785) (lf 10603888684)))) (node (node (node (node (lf 1138823) (lf 963869286907691060) (lf 1138823) (lf 1138823)) (node (lf 828759099802173604) (lf 1135026961187029046) (lf 828759099802173604) (lf 828759099802173604)) (node (lf 9224371956933029675210) (lf 124809066119256) (lf 9224371956933029675210) (lf 9224371956933029675210)) (lf 3457327)) (node (node (lf 9961448974183116652550) (lf 139646432821292) (lf 9961448974183116652550) (lf 9961448974183116652550)) (node (lf 9002839869819446395028) (lf 138546787385420) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 909355) (lf 7969732118148251156512) (lf 909355) (lf 909355)) (lf 3359083)) (node (node (lf 14564139161) (lf 98962489376814) (lf 14564139161) (lf 14564139161)) (node (lf 175926021652528) (lf 1022418279878557708) (lf 175926021652528) (lf 175926021652528)) (node (lf 16980549861) (lf 140750643232836) (lf 16980549861) (lf 16980549861)) (lf 139646903238700)) (node (node (lf 122608365592719) (lf 8043618184630142189620) (lf 122608365592719) (lf 122608365592719)) (node (lf 981902380672499858) (lf 1022418281489170468) (lf 981902380672499858) (lf 981902380672499858)) (lf 2105599) (lf 138547525812300))) (node (node (node (lf 1220741) (lf 102265185206330) (lf 1220741) (lf 1220741)) (node (lf 34637904994319) (lf 1035930175722324026) (lf 34637904994319) (lf 34637904994319)) (node (lf 140202699612319) (lf 846767998940528654) (lf 140202699612319) (lf 140202699612319)) (lf 3350935)) (node (node (lf 10134659219) (lf 138546787041324) (lf 10134659219) (lf 10134659219)) (node (lf 11511025036863824265240) (lf 138546787385428) (lf 11511025036863824265240) (lf 11511025036863824265240)) (node (lf 7315693613) (lf 846773497975144484) (lf 7315693613) (lf 7315693613)) (lf 3375485)) (node (node (lf 102815008776339) (lf 102260219002926) (lf 102815008776339) (lf 102815008776339)) (node (lf 97926090784102505085681668) (lf 124807187382286) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 17249001657) (lf 1153030369411907652) (lf 17249001657) (lf 17249001657)) (lf 138547525812270)) (node (node (lf 11208532131) (lf 8043744285419708792884) (lf 11208532131) (lf 11208532131)) (node (lf 65426915254343) (lf 124809335062566) (lf 65426915254343) (lf 65426915254343)) (lf 3293449) (lf 1144031962157006934))) (node (node (node (lf 598033) (lf 117658348077140) (lf 598033) (lf 598033)) (node (lf 3557187619) (lf 8412697184591615311930) (lf 3557187619) (lf 3557187619)) (node (lf 1859747) (lf 999920073085534222) (lf 1859747) (lf 1859747)) (lf 3375445)) (node (node (lf 10182981059645284720644) (lf 138546787221548) (lf 10182981059645284720644) (lf 10182981059645284720644)) (node (lf 102816351084699) (lf 9298194958719975735382) (lf 102816351084699) (lf 102816351084699)) (node (lf 958547) (lf 140752253665318) (lf 958547) (lf 958547)) (lf 10604306478)) (node (node (lf 12684894357) (lf 6443139118) (lf 12684894357) (lf 12684894357)) (node (lf 7047028807) (lf 124809334915092) (lf 7047028807) (lf 7047028807)) (lf 2072827) (lf 9060319286)) (node (node (lf 810740302977712260) (lf 9371981916323250487348) (lf 810740302977712260) (lf 810740302977712260)) (node (lf 135804116066455) (lf 140754334122032) (lf 135804116066455) (lf 135804116066455)) (lf 3326229) (lf 1144039658738401380))) (node (node (node (lf 9597722763) (lf 125354929586272) (lf 9597722763) (lf 9597722763)) (node (lf 11363716797751741530148) (lf 125351037141068) (lf 11363716797751741530148) (lf 11363716797751741530148)) (node (lf 108203214782563297027211302) (lf 855787293360242710) (lf 108203214782563297027211302) (lf 108203214782563297027211302)) (lf 3490139)) (node (node (lf 2214797335) (lf 1035947767908483116) (lf 2214797335) (lf 2214797335)) (node (lf 8523341879) (lf 1144040757645852768) (lf 8523341879) (lf 8523341879)) (node (lf 2023603) (lf 1153043562209460272) (lf 2023603) (lf 2023603)) (lf 9060073516)) (node (node (lf 105014166282395) (lf 138546787385390) (lf 105014166282395) (lf 105014166282395)) (node (lf 1495254455082893324) (lf 1022425977399590938) (lf 1495254455082893324) (lf 1495254455082893324)) (lf 9335178535360133824700) (lf 102263641767994)) (node (node (lf 2751782949) (lf 139646433067062) (lf 2751782949) (lf 2751782949)) (node (lf 12691792317210438467608) (lf 17181925564) (lf 12691792317210438467608) (lf 12691792317210438467608)) (lf 3359011) (lf 125354929586220))))))
set_option maxRecDepth 524288 in
private def p22357 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x39ce2ad855915e937e629b845b1bf1155626884cd1311154e2a984ef0aa939c61ba80a3011d39be2a5854d023e0b12736c0690046078a71fc225060a370431ec63d0c9238fa2b8c5570ae111f622a84cf0a5e11f26ddc50d044e0c1c6dd4def856a09fa360cdef0d8111f60f5847c9b771344319c5571b7516d62da86329cd713d41e5854e8d9b1b3c3668dd69cd3188c13f82b50a99399e28684bb0ad7155c2b54e4d88b63932732c5330b29398e31386178d52185a730c2ff1c95397e6638c7104f63412724c4bb0a1a392272ecb57174209ec5f04e5b85d600fc020851d1b1539563b4850d1ca9394e2868e529abf14c46cb43219abe0c8272cc5ed0251395e17f8dd89cab1da43b58e5389763762728c4470619393e1138df28adb155c2b64d73844e35ca726c5350909392e2618dd89c930c046ec4df7872610d42054dbb8ad636ec6fb4e459c8a3462723c30105f61ca2722c4631a1d390e21a85848ae315c43194e418d9616cc18f4e3f8db2375a150c26905d60a8271ec27f0d231a4435486269c7708946f94e398d1e1ae430a4e2b849e38aa71bc25b056e0ac271ac24f0e3538ce6dc86389b2b3654276461b8d9e186a718c1ff1785386670c80629c5f01b412b84da9c5b11142c946419b261902715c223048911b622c851b08d938a603682569c4f1aa434845a5808e16922ddc6b70b76018a712c50d0976114c14f81cd08ce15ac711c68f0d721b12710c11300e1387e1e683d30351383e70783fe8bc31aec2f046c3823601c2356c6c30d5a13b22dec5bd00c538360d98e0d0bc9387633785d78d7a175a70dc063012a386670485b89c2f02d40754dad822a03ca2e1cdad0b85382e17d8e0a9c2b0acc709c6d30c5b1ae43164e118a2a1abe35c86af09d919c635b86708b971aec2e54e0f8ce2383635b85fa93df0bec17f89ee9c170be44c64e098d7a170a27cc11d00e113c627884f91c121532567c431159d16f62de80db0d4e176a704c4db1c0f087412b46058d6e1812702c7db0fbe01c2701cd5f063d19fe29484350726102c33f868b0c761b5c167849f0b19380611282ce8ad3359428784950ad137ae6f585948cd31ae43344dff87de352a6fec11f043a01c26fdc6490c791a5635486949b8315741828dc0848f093c1234df986ae120a6fbc6cd0c66161e2ac858709ce0b2a6facd930d7d37ce2ae82f71b8137c61c9842f081137be36186869bdb149c26685849b2315946ab82e71ab209bc1388d908bdb1aec2f64db39b66018a6abc565096a08ac1168d568b6b16d43094deb89fe0b82351c6a3094d37a629c85929bcf155c294858886631594284826f04e20cc421345ad8b5a1b026e3c55b06d213046e346778d9e19da2c5c5590b15052e2b2822d02960b9a172c56505c90c8e2ab84c3049e15bc1918de58d821b0c32146898a56162233cc5570d9a1b442da85ad0d7e19e46f245b18b621a226f2c40d0816125426f856881f7031c07d4de387de0f1a6e9c4c31ba616126f0c565061616626efcdbb0c350fa62b281471b950f8e1f484fd07c5377626885590a560c242c34ddb86ea0dc40184dd98ab215a430f8dd78ab2149c266858688ff115423f448b88b60d5c29d848a9bab13042b9c50f0ae5374e30f856e8d43129c12286a10d86187234fc4a70d7e1b3c34f4dd18b6219fa6e7c6c30cf136461bc833186ee00c2067c5851b2219e2046c08d0662033c0184dcd88ba117c0184dcb872a10e4213465b8d52196a6e4c13f028600c22d2c5a50b9602726e3c6d10b5a19e436685b50d7e15a426f84089b8b15642c34dc388b2147c265846e8c3f36ec36645af8ab2088c180858d0daa16bc30f824f0489370613182ca9b7f0e3c1e245858ab216126dec6771b771b3c35f4db98d52187a6dbc61f0d521b526dac0bf01c907d602981f49b671a9c2de42a38082084c0df81e285330a6427b82a29b63014c10a81f49b5f175c6d6c6bd0bf136ae1ca8420818b0314061850a879f09a417043c987920f3c2854da9807e045c0384da7837e07826d2c51d0539368e029821700e136861628d9f8a3a0a82301c6bd0c05366e1098d9a9b3b046c0db4d9b80a606fc0fb4001801e000c0008063069a16dc327c6bb0c9d15c62da86bf0ae136662af84cb0a3e15ea6cbcd970ae21afc2da86330d560b2c25184ec9b2f124c24b84ed0596365635786b90c6d05161c783ef078905060a081450061364e36786329b2316b43684d559aaa109a6c7c355006135c62298515097e35c26c6c2b70641362e13482a09b1319dc1c8833d0b6a197c1d74d8787de11326c2c45908d90b9617182e509ee12bc2bf4d6b8bca1adc2e746478ac635aa2d9c5b30c8d360e6ae86849b0315bc24b82ca9aff158c1ca843706e6107a6bec563072a10dc1b984269af71444261856a9aeb15646bd46358ab235d42da86bf1ade18d42d686d11af716242c584dd092215aa6b7c2cd09c235ba6bcc6d11aef1b0c31a4d758ab218cc36682cd09ce16226b9c25d059535c60e784689adf0b3c24b856a9adb156433b86790b6a16b435f86d10ad212442c24d6b86e60e542134d698ab2134411185871acf129c36886c30d4135962ad83910811358e194851b0689358612784d106020c7c2c38d5f8c82357636786cc9ab7130c2b74d59884a14241734d57884a35561cd839d0061) (ReplayFast.packedGroup 6 0x3d4e2e785e501d53d4603f80989e9f0e541f24f4d8862259a7a5c433086a2b927a4c4911b893d1e71184649e8b139c1654f43817603a27a0c07b01393cfe2dc8683091d3cf673f83e49e7713fc28483e49e7306ec0e84acf95ba2b3c56a4f378a563bea79ac61f0add3cce1c783b29e630364797c5d70bc53cb6268858c9e57096c7774f299bca3632793c20b1b653c962878e909e0712f47814f2384ba0b32790cdb30ce60ff278fc5190a953c7629485889e3713042b74f19818e03d278bc4e5093a102278ac2b704b60aca789c6d70d9235d2788c4dd0ad53c3e1f6854a9e1b073c28a84669e1713442c54edf8a1e15b235bcedf0d6e15ea784c4970ad53c1e0e7827e9e0b0e442054f03867a11a2780c3151dd93bfe17583ce9ddb0bac7764efd9bb612da77dc56b0c3e162277cce8105cd3bde25084088b2f14cc2cb4ef584b614447774ef3821e03ca778c1eb04893bbe22a852f0d5d3bb613482e29dd714442b64ee98b821afa6f1c38f1bc53b9e13182cc9dcb045407c4ee38c5213b2770c21703f11ade25786b69dbf13bc2ca4edd8932161276dc24f063d3b661e08d449daf09a414e4ed5822203ca769c5d70b6d3b462878e2d1b7a3582767c13d1b213b361c783ae9b0714a41f785891b06113a765c2690a153b2628783ef0ada1b042274ec79ba21b5c2c44ec58b5a15aa75ac3911d693b0e287852907de3aec2274ec18a160cb619683429adb35b42048495093a3afe2b5861f0b093af628b86ae9d6b143c2b48d6d08121b4475a4ebb8d0e1a142d68d5d1d7315ac24885849d6f35742048eb5893a1612759cdd108153ac630f856a9d5f070c0ef4ead8cca1b22755cdf505993aa625e83ef0a260e3c753c33d1d4b0ebc1be865b0cc53a8e6e784089d43132c28f85789d3f37443004e8b89963a2a74ec33d1ba53a6e04380a49d33031c74bc11301e53a5617582e69d2708741624dd39ba63582748c4c30ad515a66e785ad0ad13a3e19e83ef071e144c1d74e8d8bc216aa745c51f1b093a261b4869c9d0f0ebc735c6650d2539a621485789c5b13042b54e258982380470bcdbd0ad538061c98df786d210226f8c21903cd37ae28c854c9ba70ebc330867a9b2f13046ec4d818a66164a1e2c669078935ce19483589adf37442044d6186d235926adc5151cd135662ab8e249aab155c6e946cf8aae365a361c5571b01022602780888cff157433f45698aae15a235ec5631aa91aee2ab8d6e8d7315646b046b78ac237aa2d7c4d10b5d1ad62b28d588d6713f473546b18aba35ca355c0491c2d1aa62b08e2c8d4f087436146a58ab237da351c55d1c011a762ad8df08d37155c6ad468b82260b12344c5590d110b3e2ae82ce88cb114c23240d9806e03620e9c03903a5075601c81d483a300e40e8433f80760cfa1a0c03b0681025601a8094812f00d404b40eb809203aa076c04901d903a602480e881bb00dc06e409f808e027a04ec0470139028602380a083df012c0f741f1809607c20f6c04b03d9037e01b80de83e7012c0f940db806e036a1a7c04d069d0d460268350869b01341a64353809a0d4a2c4c5590b11170636785c08b7f1b3c2df40158d4e0052325c6a70c951836353860c8b8f1a9c2e345d18d4e1742329c6a70ca516a635b85a88c931adc34d460b8d6e182a2f2c6b70bc9176635b85d88c53192431446198c921862335c68b0cd5199634586648cbb1a2c32e468f8d521a8a0dec6b90379189635c86248cc31ae4330464d8d721a3a31fc63f0c9919d631f86748caf18fc32b46838d061a72310c6830c41183e341860e8c0f1a0c30345a78d7a169a2f7c6bd0bdd022e35d808a8c131aec30444ed8d6a13b2300c6b309d917fe35884ec8b831aac27644a78d4a129a0dec601037916fe2ff81bc80c7170403145b98b7e018a2dbc5b900c516ae2db8062802b16ac00a45a98b5200522d3c5a700290b2e2ae82ca859b157416642d18aba0b422b7c5570add16362ac858c881b156c20644118ab61042204c55b0811102e2ad840a881f156c207446788a6119a234c45308d136b60288dac9ccb15847324de98ac237a2742c21303e936d601f8db481f7014407d4dcb8ac6372a6d5c5631b550f3e2b283ce9b4f084c6d341f780a607da0fdc05303f50d6602a83588b2f15842cb45958ac216522c9c5610b2516662b0859883f3014c0fc41e180820782211c563084510862b1842085d3159417444278ac6109a20fc563083d10962b184248afb157c2be41cb88be072a199c45d066503d602880f481ef014407b40f980a203e2052c04f0149026601e809881cb00fc07240f380a203ca237c45908dd11ce22c84728913116c244448788b6121a242c45b0909120e22d848283bf01040ef41e78082079a0f1c04103c5079602081e48687010c1a1434580860d121a3c043068d0b862b282e085c7159417142e78aca0b9a6bdc5571af511c622c847088eb116423a457f8abe15fa2bdc55f0af515e62af85789ce7155c7394e6d808239b26b1c4c708d9168e0218d628117168c00a4089814a022404584b69d07018c06c85d70b710cbe1ac845d065e142a047c50b01a2023a740c4b3045a08ac2858e7f872e0e64018408f896612c40478dcc9cfb32b4682831d19d539ee0bc81750102026273cc4f309f6152a73bc51b0a9539d625f81cf0465)) (q (ReplayFast.packedGroup 6 0x131453e43458922125c7af4029868a00a404c503d8432077a81dc3d501ed18ae356862b056140e629d8488a06f110c1f150358a6a120a819c4b5071540c611e8ff2a05f14dc1f5502d84d600c2815c02f03c140a6260836906f9409e2cf85929d9715947654135827204d46e646b387c614dc35983e08cdf3d0405d866ea04b1b642c54fc18a1210747e05023825617b42ea4f7581fa3dd2810c4c708dd407e2428358a03b06ec0f6501b8772100a2a3c5410a8e031280cc11100e1170e2e180968ce736cc33983fea02f00b41a150159b6617f40d94f6b8bce194c1a64d6b8c420d42337cd6b01d10ff61fe8f6b0cdd3f6e7ed81b286530ca41a1501380ea025a706c0ff1c1a03aa808c2170589403e0c081b6a01b01cc053809c9ccb131c26d46fb8b3e399237cc6fb0df201c27bec04d1ef9402e28e82690791402600c802100e1007e00b801f00e10a560728289052a142a803c1051ed902160418085096d401608a83d10805027e121809e9fa3084c7e845bd806e16f21a7c32708f60d3a1c1c383096d400e17c86b0888311046f450018a560bfc15b8e031b893c660c98f189fff0f040754ffd80960d7c23d85b90c1e07c27fdc039020601241b28f269c3b03fc05d8e0d01d10fee06d8e1d07f53fe60638dac9fef07fc0dd81d49feb086c2374f6981fa3da26d7c1b31b5e036a7f9c07b013d3fc61e08b749fdf2f2418e8be09fdb021c6e64feb87823d560548f549fd33f9c42682f710793f9e17d82ff105527a617f89e89fcb01440638dcd025e03ca7f1cb4f02122e427f0c0fd016a03a2718c463174131966328e3117593f76086810516b93f6603f80a49faf02b47e6c07501293d6e22c845f1eb5319610582051735318e01d80391749317662e85b6801716ec2db85c50bae002a62ec5d701bd31662e7809c98af0a4c0f14c5598aa2f5c1008bc298ab083c1028bb098972d641d48c00988702b403a80950b87170c0d941e388b2117c0f14c3d9b26188a61dc463171930e607f80ea986b13ec28283e7070a0f925f7c42f0726102a5edc45908ba0d125cccbad16c209ec5f64b4d860e18f43584751973e118c5f2474997262fa418e8bd283c7086c0f146db97322fbc18e8bda8bbf08540fb413b8b3a164a09bc13b026e00c21a0c43508622952151ca530866297202dc04900b630e2064c11507a603da02dc0c9009a316402d85a318ad016e5a68c35009a31643a883d318ba0f6c63183b90192012c62183a90db6016c3a485df068211841518c3d08c631922efc051089630ec08880711b46084c625827b1879016e1d48c630772001402c805b04ea148406e85df0cea0fec2258c61187610ac0a88646969b032428e8db48c970ca41a243418012016402d83fb0682192c33947518ea231746328b4d1fb203da5a6c0c9009a316401680bf06b230d40268c5909de14742d1851b1f9a315c61e83a908c61eba3a8c04d18b2012c6218c650192045407b80bf0a3a168c2a3851b186a315c62582a3187a09ec23187508193012c621804d18b22d345a580c9022a0f4c07b802d019612041ac40c99fae30ec0258c43009a31647e9804d18b22d345a58c55005a03247ef835898ab04440258c43009a31645a68b4b01ee03cc7ef8185038e31540fb8215042e312418b8c4a9faf013462c8b4d16963f747ef8fd7009a31640258fd318853f7e1ec83df0a153f760258c431fba013462c81c71fa607da7eec215042e312418e8c4a9fb717e42eb80d89faf012c6218fd71fb3044c2a94fd781ee00ac2a98fd5842e07da7e9c4810a9536d60878db49fa306fc0ef4ccf8486333a7e7c21509112486288850d12413f36151848485c309bc11582e09f9714fc2a2850a9f93135c25b4fc780a2013c0d54fc5828e0cc47e04fc39f7e0b9a7e0c1471f7e0ba2198c50906613efe25a822b045a1af2232c33d08c93ef610d81e69f77393426d8fb9842a095a7dbc5d10be53ed629483931ad93b8e0e78ee2883b1424209841d1aae0ba27d9c25b0a621702198c42706f20cc27d8c39507c1390e2948e429b2310746c84faf9bf61b646e24fad828e3cf27d5c59d0af53ea617f8dc49f4f086412b4fa59b8a127c16545ff8d1e17fa771cf5704b63b8a7d1c32d06860ca41f04fa19c4e19f2232c4650cbb0df432e86929f3f3744364856e8c83190418f4f9d844a0b2a7cdc11d036d3e666ae8dc49f2f09b4070829c9f2b13f42a84f9388f6354a7c8c11908053e3e12181ec9f1b03dc065c0cb0192142a2e9c34d0cae174a7c5c3a9016a037231fc26f04560b9a19fc35b064e036c31f833e9f1311ec0f7461188f607bc1a986570c213e1e14980e48c43195c2f542558c4209527c2c30105f20bf44f84f8380de100a7c0c0e9002207b231fc63f0bbd3dfe03d85a49efb0d7c2dd4f7b8a2215aa7bcc5210afd3dde1e684029eeb02d406d4f738386078a005c0d9001602527b8c51b08dd3dbe2e280949edb02dc06d4f6b8bae036a7b4c0b501b617542f086aa8bbb181c2ee4f6180e63d827b3ce090b993cbe06c8f2f01d53d96039809e9ec302747b085cc9ec702ec09580eb0bca17c27b0ce09012d161e6ae8d930b0d13a627184e91ebf37147aecd7905953cf61b9843d084d363e73f8f3d07c203c46c74f5b8432078a7acc21b03c13d5e12d82b704fd3d5607f8f410176) (q (ReplayFast.packedGroup 6 0x134453a8445888a409a87dc4d1129143e60e281f49f0317943058f809d3f03e40798537019532de28c8578996b33e463583a919e531a665a8cb7075231a2683c31b1a0d037608480b701b9355e2ad8e8907263a7a2bfc57f0852355a00ac0150be604a286bcd7b039e435c36250f788ce388c7334e199c323f5a87ac0b50b7941fe83f8e3aa1e70da43474fb58726357a784cd770b5a3c246f94f0d88623ed2781c5131e051ad625f8f0c8aff10a4177813d05ce13dc2bf86b49c7b12fc78681cf1c793bde08285bc8563098c1588e4e89270e4477b856b09261254357867b1ac911ce74284728997373c34e446f899611ba878c5b5059515fe256857ea1df37d472750ed80f63d8a875c0fd1e5d43a609981a29e5f02d479750e7844e0b2a755ceab0ad90d5e29d83569b5710a46d5412181de0482872c4311df51486290857c9da70d942dd44119bf61b6431d8dd1072610d42c6849d0821037676980dca1c710c46fb435786ae0faa824c263060a4122870c4ad09b51806229833d0c01437e09680f10349115e22b82650b81437607880d08a47043c07b41db898e148c0ed50db868a3ac286cc3911e9115c61138570953b2bdc19e8a9c9b0b14ec6c245718ae20b2a7a4cf490926126475850d78c4a09fa774c4531dd2399a199c35506650526138814905c54356028804f0341434e1128dc0856307ac31b862d05613bde36286bf0d5e19dc77b50d18266108a867c11301ed43361128f251bea0b2a172c2ef05c91ade17786b6a1973fe41f54f498aae1ab435786d10d8a3d22851c55b0b0a1b4c85186d0a19338e473a50c7839e3c343488282987b097411281cf05a230f41414f5f860e13441138f5e9ef30bc47bc50c58d5e430e33d8408a183156422a84cd0bfd42fe6c9868ca17b1484178857a878b0f1436950bb9afe05446be50b98d8a19841d94f499e9215aa436c43510d940c605590309b5704cc6d550b785f618d2211c373087a108a6d5c4391b55076e23781da9de30a2c2854425883e057421344218446093c77842e5827a10a417284210b1e15f427a84f7027a10a417384b5084942d609e8d7c9bcb379476d50b39b26402a828c10f20a142c61808fa4a15f13346b3504189a23ac277cc53b1df11a8622a84cf03d61a82067c0cf1ac136168208d84a15b12f419e8369027610b4855cd610cfa196c1be50a99ba23582853cc771a960ea46a050a585fe0c0449950a38d5e373c77b44e98ab213a2824c34520913b1e21a8eb48d4b10d476386a49f4b13446e244ed89a23e6435f44e989d213b43578dfb0da63e92274c4a309d1426e84d89e914d942866938d1f075231c284fc4c31d61427627a83eaa1370bec17c89809c3b02a470e5099827a3bb26f0c43b0b25355e09e8d568a7314e42228de0a12f0be440949f793ee0cf45114f31867a299a746c0b501fa3cc2619ce8d01d511d66198f6118b511be021804108e9076e0ed846ea12b0c2c8484e9d87223a72849c11701c941ce2618e91049e088c83986c68c5315b431486ca9db70bf476d509182623bb2847c8e1049e2562846c0b1041e40526afc55705ee098c6af508b8962142a367c2630a1e1b3a339c3650ce5422629b851d04d23a0474a508784da142a842c38f20dd1b3e1c786ce9e9f14dc7a7508393fe0bf44ac508194420bf44bc4f9589ea3e5274ac2691d29312e6258c028493012c0238248a0ff37d474846cf8a621b3a83ec2b70501122602980550911183630685e686ff0da41bf45c380ea02b42e14f319e6203a283dc0b701b13f6e05b81051fb541be22a906e9cd739ac2344d958aba098c71d85311b2941e67b082348c030ebc3328600a0ef0e542855075881e129416750738c2e08d2320c641201541c67a88172a0df14b4357506d83d238da835cfbf06620b9a210c4210846142425a82e6a0d3223441d81eb102d18ae22a852f03d618aa833c39106d2103a832c5c10d19418e33e8d6083b7076c018506186863612195c32b0685417e18a82e288e70ca4239505d8232039282dc051009e06a282cc81905fa20f282bcfbf06620ba282aca3305fa2632751ce43072610d475186d08c5f0ac41228db90c5d03d608980f4a0a7414c17d82f71415414e52889e585fe27927e1c1471f85414605f80f4a09f14ac6ae8d931b8a127c6f9446789761434233504d849e088c73a504b844e399c6fa8df2a09315ac35f8d9305f614ac6f9849f1d61410e35f849f2085186630c86ca9d633ac46e250479ef637d4358500b84ba3e726c7c4431b1d3be62b28ef89acf15646b343fd82120ff27fec2051ff90a5608b82949b5f04146d7461186be18426c1c4331b053a062b28e80865f01541974dc18a563702766c50f1d9938362b2900a868302ec70642a386820a8a6c8c4131b2113a624c84e89ba70e446e94e9d8a263a72816c263205940660289018869f0d8c1a74fff82063ffa7b0c0a71ec13e2e0818f8a9f1308147c441bd88ae06f22dfc4570b7d40ee08a903a9e7307fc79c4f87822e3e1a822c0a71ec93ebe10c81e08d57044c07c46a981fa1aaa278c5390d51016e023805a895712ac2784e85837e3a126d3c0411b4d37061828faf1b8140b611283050595359e22a8d671bad09b6136902c87f704241fd50278a66409a0dac1b500e1410e6c982caa0830ca4241503f91ce) (ReplayFast.packedGroup 6 0x7542a481d508b20e9c517845b16061f7422b8c6518c6007c0ac8ac515f61e4c57083f9161a2d741d683a5183a15d45828edf091e1b1434c8eef0c06096c24643f987520fe45af8f3f0362059c5a74ae18f262d6c6058109181a3cfc0d8816717191e4e1b18365181512362468b511fee2ef41d48b52891b2e947fb8bb8874f075422d815908ae2e6c00f8b0b0d2e0e9c1d0847b06be13ec282854915922e0c57f8c0b07de1684570848d07ce09d43454697822e1e4a246c45b160e143451884571736319415a8ac90a9212345c186970d322e943048603037607bc6f28f3896170b04585815908ae2e6c1d383a108f6116c254821d09b62b242898a3106be012c6328c63003e0ad44ef85a10a92096c5838b8316b6454486b816f02ba059c70c4b0b82b2007c0b6915088af116c22f8fd4874f0754282801f02b2168425883a7084a116c22e843706b10e9e2159150874330242318ba683ab12a426d9157043a116473c811f175e381200fc4fb09e6007c2a581591752315c5b085a1003e056422c845b17ea0d8c5858ba117ee082c23183a1074e2c0c5178b05091e15b429786990d8a1afc3018eef08ae096c0ea4ba9803e0564129917916c12e0e2318b5197520ea45a84b6188b22b147188bf484a7116422f8f58803f152408f81590952116c22f845d09b608740fb9009003e38bc0188f190fce2f1423d8c1a82b3309c2a4917717f6085c5e1804b043a2f5c10d8bad03fa304460f8361007611648b88b6107522b1447781cf04a608bc06e8b2f02b22e0a8bbd177022e1e4c5fd517788be116c0fb8bc3183e30445b083a922ee25928bdc7750fce07ac3a14baf984e304c2318bae828730ec5cb413f827e050c6e6517997ee2fd41d48b56a2bf457c5e851658966141c8b25177959207ac50551758226402474b5173831236726e4c4b30a0e117c22e874112761d0c17b894d1b920ba285fc6b5217e402a8b8c16d18452e1658b8b89045e2e12894c31d22522e128b7c4a909b545b627d84f30aa12f9e5f3831d179e11ec5d84be7976611ec5f34b9d973a118c5e6516b88b611741e9835897372e6c2318bb8a2d3116c22f85dea2cf3a4430c904ca2cb04d41734c3b98762e128b1c52d1aad458612e827ea2bf2d541d48bcca2bb06140db515b885e2bc28acc2ef10913fbe7f78b8aa2af116422f8faea1e3089412e831d063243c473a515589f613cc2a6515384ba145411281cf1cea398c13f51519756118c6064e19971a2c945be80ad020a38627f6c0c71fd912be25784daa29733f469d831b19751e4e14882c486af1e148a5879300ce100c3bd914b00a20fb48a887830862113434386851b9e35746fb8ded071a0d5c4245151a29640be02a8051072a40ba8a7c37307151e4e8138792a29b019c201514b80ce100c22186e4a29316b473344e38446130c18084d10ab20da434d86c70d7e1a3c6ae84e31f49091e1118246a28f14ac17f8e36a28b014402a83ea9e93096c7a451438266372a895c5112255450618d8d1a9de702fc7794f1980aa01c2300c5130c0134760898f1898df347463783a91a4944fe3688d77227b0bec80545b5a00616d48264e33899e38ca89dc225060e422e2688632882314a42084d67899a08942628d66a10f13842b543798a3a158c2588379210d109e2b1908b084d13a61c7852909d144e6293858c8a430bc429042b18a5e0ac275ec3911d7944de1ba80a307151a7e22984bb0d3e399a88dd11b0d7d44d63638e270d6944ce11282fb0c6718cc89984e11eb944ce6e284dd0c6544c626490bc8d03374436b86811bf64452719c3031c9e07ac7198244a25f147474281f5042e0a6a896c26f04560ba2895c2b71bc93e6626e8f988d43088c12786a088171034205849d09ca1632894c22f162d449e3128f56a24b0204018512389a20c042c650778ac641da890c4eb09ca137c86dc2fb20870d1486d90430ad53e5e28e8041007e0a7a6c5c1311d29038628e8f9701c23d646c54473890611cc24240598bb216a402c80d885bb0b747df4f4789763d1c733511f863a114288eccf308c63302766c30b109d204685888109d5b0cf46ea8ead1d99446e6ae8ddca23308dc05782329d6f19dc75b511785fe1a2288ac2fb1e89444e26883010b15444607381a49e670fbc799510f860e162a886c2ff1e27375c4244d659aca37447894f458b16162424f8f44a2170ea463650fb9cce1b1c32d833d205142ae1c790aa9c8b391466250ab87de0eba763c369097a0cf48554d878a523b1a360c6c11b0d164e2238592a09314ac8244de59bca3a427d0c373084d39de8338dbd1ba9396672c85d494eb0bec6e2861f1dbd298628d8533147d233e6b08fa11e052126467884894af14dc2a84a3f9cca39dc4a4cdfd0a99233e4a48a57147e233c223843d14c229d2467c8cf147e252452b90fd14ea442c530d0fb14c1442e4678e698992168428c8e68a1f70da487d8ea2a213166c539c4471b0102f605e825f14d30db41b78014919f29cc53486bf119d29a6534910514ea252452b85290866357487d8584a20f04cc79e5105888e409a4a4c94922022982526c4311d6927b612d85170d59252651f8a4d14d227b42218949220a409c53a51058a56440e21880cea20304cc6be4fa98a563ea287fc5ad0add43f62cd8d80919f1a6c46749499292)))) (q (q (ReplayFast.packedGroup 6 0x11ec1a788490ca2169c5d18307060a24da2d3c2410076116422d81bb08c6169c0938aec946301fc027803d1b9a141428380e701a202cc0b585de8fcb0c9c1a645df81ce017402f824107120e1c2ef8c1701d60c9c7b5413f827e3d443f249df86be36ca494c1fd08b2117c0f08c648eeb115c3ba45bd816e16f2489c515218d09065ed82408fcb02c40568b1c8fbb043407f8b708eeb01340258bba8c3b187460b475183663dfc2fb4739983e3fc460c472384ea36d234cc5050a0e060c0be80d08d2f013c5a3440788b21bfc39c8723080e1c9a318c4bf1b7504be0db812d825a04ba314c0fd21e9187660e83c116e50ed61c783b48bbf308460b83c316e51736183801e8b8f14347a342bf80a2031c15f40959ece02522bcc0eb0bd619d41ff448d815a0d021fcc4fb0a0a014402a83e6848309046064087809e021a1d6c45b08ba0d62120c24116b605b45fa42bf88be117401e9124848309045f2810701a6141c279848d16fa02dc15f8275053e03648ab85d5179a172c1d68b4308b240c46d38bb8875b0904069850709e60afc14f9157179a2f9422c845f063a0c5c5c68c01031206dc03781e0857f09045f282bf07f22e3215fc24117ca041c22d845f075a0afc2ef8bb8875b18745d2848d16fa02dc1208be5020e15e406c85db0b8e2f341d68b25045e173230ec45908be07922e6c075015e02522bcc24117ca116422f827b03ca2e92246c48d0c522e32246c24117ca0fe618e8578848309042e68bf4848309047048b7d07f22c9434c80af091a3f321fccb7d016e1a5c12085d7075a2e3408280d904ea078c5d283f90c62082c60843f980be304430e835f07f230242f385d1070e3d045a1469780961a5a318c6310d33381c5e64631971a04145be8037016216ec2e7863116863fcc11e869788ae2ee2318c037171a041405885bb0bf60e2460781b30896302c2a48c128c530544606448d88b2117c117848c85db02dc17645cd82ba3032120c45704822db42f180b509f6141c280845b09e617346058c35065e3ffc60445cd84822db42f1811f08cf406c35443f996da116c22e8c1106be30241ac83b90d5109062e683f9180209042338bcd043a044c028917500e206140cc803d171a2d0c59286291ec9119e1fc8c0108ce02bc05880ab164a2e345a1807f030a0292233cbb907f23004089803718221874233810502122e3460581850a9203e418a83d11bd109061fc8c010b9a0904813858f1825090618a8241033206445c68b4316fa18a47a043f987f22f3418d8b8d17ea059c606448d9eb22e92233c04b040a16da15fc2bf05561232120c185030630041208b42857f455c6088ba50376080c15a84fb08b61174279855108ce0afc31885e10c1207c423d8c0906b245ac1dc80ed16d902860508f810b9d18a605480ad16862c940cc8fd88c3b1e4c1af916b1811180e05a8e8288cf09d47ad8467174915e61fc8bcc891b2db4152811122ba3002233cbf504f6057c5ad43f989b2304a1d6c16317e90bb608280d8825f04bc6e6429d85fe24a2120c45b08be090c0fd8bb884731454288890e827f02a40588b3a803f04fc00f82fd003e0bd46e48818827f24ec3b98775003e0bd425985071f0a0ba409f883c803f090400f82390ee61dd48b2830f17e1007e11c845b14621164517829d0b4228cc51484fb003e13cc2a883ed0ee61dd428285070a02399c36485b108a20bb40d68d9b22ae2f9c3a4916b02da05bc0ae8387011d0bb611c8459145e0a7427d801f09e615441f68a290b4228cc73386c90b6211440d684d90e922f6c0b788c10ea244a45ce429d847211645178c07053a28cc4608bfb05da2eb40e782f113350bb622c845f03ca0bb4187429d847211645178bfb1cce1b1c7138467039a45c422c8a2f003e141c2798b991ab2266a120c01f22a9030689a8e66810f00fc22f845d010e030401842398472090414e82eb113e11644c3801f08be07942038926853b08e414e898d08b2261c286894d20fe227a14ec29d095213cc2d08578853b09042ba801f09f637aa120cbf1061e007c5f083ad04820adc3ac91648483141c25982e717c20eb422d84f31f2e0a6c14e813f1b3609021d6c05100a60eb21d3cb6716ea11ec5b742419de60eb211cc239061e2fc422d845f03f608e41878bb703d6007c5f182b713be09041788b068483116c22f81fb04720c3c5db845903d62c0c82583a6847308e4120915707f207ac22d84591606141c25982e7003e0bac4ef8913080f0adc0e78b9e87f3141c259824105ce08e4126845b08be07ec00f845917660adc17782eb115a277c4ed89e10446133c12291490c39090622d845f03f609045db82d71769090622d917b03d61f9409a423988b608e48bd81eb0fca090409f831517963a6c11e8b408483116c0f5801f0966141c174831504822f1c15b8d8b13bd090622d81eb049e244a11cc45b08be07ec5db8bb1062a2ed416b845b08be07ec5bc8b09003e2ecc27d85050a0e1164279831d049e2f145c38189031a2ce45e084270472090448889030b42101c34f8914875b2dac1558bb4874f21240f5894c874b0e945c7401f97b6007a1d2cb8708f62e5a0acc45f08b2078200fc01f02b2075614781e282b3007c15a845909520e9c517815901a60a4434b89db043a096c26d85a1160a1444314828082b3) (q (ReplayFast.packedGroup 6 0x3dc200dc01700a2388200cc3d3019200b41ac4017802e00fc37d8e51204d005e02180190036005c3ed401b803600fc00c87910e82412c3b9403f9cb6010a00dc0430a3a00fc02082a10462024c3c5876f00da006c0fa873d041239343f04231812638d439e406b82ba33f2021c06b00861c8400c87590b3e38a4380824f1a01010e00c806b0eb21c84020804304621d3c2cf8e290e02093c88e42318082010c238406b8126010c6b1806b0e7a1f6428a871b209a073c30a86251eae1dba035c0431ac60064035806d06761d0470282310e3d0cee0218d63204e10b419d846f0f5a3b443e1843f0de111be19d846f16161cba237c59f204e10b4299846f0e123b446f0870c88df144482681cf0f0e18543128f570ec10cee28880431ac61c1c396879d209a073c30a86251eae1d72124d00b039e364c6ad42318a22459a049c0930c6108261138e3281270bbc04940df8a2a3c1a049c09301be076e18686fa81bf4424049c01901261f6c38f81db01be073c34f875883b7006438f80930fb61d0417882ef0eb216d43c840df80321d0438f824f1c52010465f403d9c1e06ca019c25d1ebd006600c81db0b320c04237822309a2093c30d90b10daa36e412286510492091c714803f007a00cc02080430b4233046358cf318562f6435c82090462029c03981071ad20dec04b85c50bb218142dd80df06763fda328c1e91c9a1f840f5876e8c370064295876f0a4e14ac26485a11f761daa2ccc46f03b6093c18084d100321664293861b0992024c71480410b423eec66081cf0fad186e3f086511c9a41340f486130c3638aa2ccc1db08de0c0400c90b10daa1b4430b8d77209a1ac42cc86510dfb0bbc318446f88de006438d863189921464318446f80321c6c17887010992076c18085a11f761c646eb86d11aee1ac4177870283b7006439e81db08de1a7e264851d0c6316842bd446f80321cf417881db80321cf404987370086076c39785a11a3e0cf439641db80321cf4177872100321cf404987370dfa073c28a872904ba1cbc723913d09d2364c39885190b4214dc6ad4065860e2c3a00ec5290e4900660218d6308de1cbc2378709003211bc58987ad044613443ca846f0ab2399c34f86c71c4e41cc1bd8d710e8d006623780171cb61cbc38487ad0c621df200bc0650032005c00e81da962714443a34b118a5210cc75f4b0f844e422a3cac46f0f291c96219858488df11bc392830100da006c0fa80431ac6393472a4b0d844e161a585c7870df91cee29390b088df11bc287806d003607d4726873b099a14ac17f909f0df911be6ee86d10b5a010c6b1850f08de15aa584c1eb228d2b8612d85de8f0f0cf43c34adb8b4244c2518ce030b1511962648464930714d4737488788621a0487147879af6388c6b847698a1a389238ad1470cab07a472646518086358c3ec4629809218a231ec5350a9511c626384708bbf114c70845cd898243fa2d3c15d1af916663c380930f1511be25d84c30e2911962d08cb6874b432435a433f867a35c2049c51f08dd021e31e900a80ff12f4232405d80ba015c03f808702de2e2a043c057172501fe02e816502c62fe202ec05700ba090419a807f015e021c61a83ad074a2f3c5c48b6917a20f045e9816116aa457c05a833f0126238a1d2c087027f136473c412f97860aac5f6408780fe02bc0538087025e2cec1c385a6825f01fc0538087027e0e1c5a48055075a2ccc2cc8b3d22d22ce415583a5023a13ec28285070a0213cc097808f02c22d1a1d2c24108b201041d287688b330ee408e805d043a36a45988f2f04ea0b1209fc13f22d2169c5a48b4508f62ce209fd169027e16642d3c11d09f614141c483eb08051666120845908b62ccc5a48b39167a0aac3b68a2b0ed6118c27c8219166d04fe26c813f16950e962318b36827f12a40278e2f1bf9021e03f80af014e015c59a8b8907120e1c02b9169074a2e5c5c78b6504820cd427d850508b2116c5ca83eb07862b6c8ab8c3a80ff2cac02b8b1702ce2c8202bc05f048202b4054813f00ae2c3c8b48b2f16360e1c593832708f601fc5898087162a02ec2cc85a706a2188461c45a7870e2c9c1dc83c11f222ca22ccc057015a01fc589805f01522c3c09f916916362cbc1c38b2708f616641208327009e141c22d84f31622169c1e08b291bfa455c58f829f163209ec1558996810f09041c38b27064e021c1c48b11165a0f0c2d3cd6b0d5101fe0568057027e2cbc0548b0f22d22c6c1c38b2708f616640278fed00fd1666120845908b601043eb8463163101fe02b80ad027e02a4587916916362cbc1c38b2708f6090422c845b22ae2c64231807f0332221a03fc4fb0966141c22c845b16460ba44248887033616642e6898280af04fc054805709b22d2a02bc05702b6013c15f803d00fe373405985df16e502961208335074211ec5cd4057827e015c26c8c2680af117c09f84591f5e01fc5188389070e015c8b4824109f612cc283845b16f22ddc5b18b7f069e06ec052847b0caa16641748b7b1092183c00f83071f11015e03f804f007a373451885a700ae02960cc80a48b4f141428380d102d62dca02bc13f07120e1c28384f309f6141421384b30b320ba400f805709b2306a02bc04f007a01fc6e680b3027e45a422f84591f5e015c2d384d91789169e120832708b6) (ReplayFast.packedGroup 6 0x2825bfc23f055a02823a0c74119d52df65a190a296f340d44244b77844a130c84382ca9227146c48949498b3e25225bac5111b2d18ce112863296e314747784b6f898644ea5b6c52916d310cc2c44b63809e01c20e0c1c103bd002e01b800a8b93195c2e440f5818e03d25b0c3c1016a0ff259ec11d08051bde12e85110ded2c360e78e751c723c0a4f8c4351ac123d62c0890f11e9244612e8263133523d647a88fa921f243c218843311e1243e481842f11f121b629585270a52284a435c86b10da2212486c5b1035a1142482cd81085a2cca47ec5131b12419a0e1c1c303c9092612e824891eb10d447944ad895a23a602780550715236e46d8431086626fa46dc9c9086a2702466c9d913a210bc4e348bb8a26145c4ed486d90da21d2454c5311aad1a4606f86911ae1226e23181fe8cbb073c32e43b1937a23bc1d88a5090d721ac43e842f10e521ae219843110d51ffe016802f04e5024e19e80928e2f118c1b18f3e888f27c412d89a283ff07fc4824379892a137c20441ff91d2111c48881ff05ea0de447e8b3911b50de646d8379119a1c5c3ff857f121d1ffe22389110a1e22ec380889a8bbb1444824437986f2243c474850f088e244417d856d0d7e226c2688b0c83ff22ec3ff88a906f2243c11c84471222412446687ff11520bfc38b81ff11fa2cf42168b630d1107fe12d82b7088e244417f852b0e3623d436986250c5a0a047ab91471e2a06ec0ff81d383a617747ba48f5888e24442c48dd7086a24346fc88f486f31bf41bc88cc8fff2d8484887fe96c3111c48888cd06f2243c5b09048888f409c22387fe8e6f09a439b42cf844e0c1c1674b638da216b476f88e88b2709741654379920a168473488fd0b262444218868111d2358446d437786ee0de22c9c5330b2a2d8c2c9830c96c70c2c3ff4b618a1e23a25aec43d0fc10e9612e83a496b7073415a829a96ab07d45a9c2170a9919761b4833d0cba3c0a5a8c33d1d0e3c0a1a2c2ff0a56098c30883450d7e15ba274c51704ba13a25a7c4c11f3e3a225a5c4cd1631016612e85de801310cc21a8ae8800f2ba46fb8a9e800b0a3c0ef40038012001c002800300b23dba5a4c035015e36ca2bcc1030af10c8617f8321222d2d162cd84409687127424c90c4968302ec0954b3d827a298259dc48908623aca59cc489086242a259bc431091216242c58dd11e2d2cce7878e9c966300dc08280b10b55028610080a0965f06340db4b2d861e0692595c3071e592c9e10c829a894314ac2448dd1086215641c88409093a12842c689ed0da1262629a85778a361532244c4890dae1b242188d74891315dc4c484890dae10c478e896c9313122421886d7164a37e44c4857788621b5c785448988ca2c9c59585770aea10c436b8b250c7616247a2852522b2146426d84890082152a595c631164d0b3627582cc964f10c436b86c916562cb42c4858b09ba1244268856b164d2cb621886d71e392cae21886d70b161b5c364843109221554788858896530bbc2154b279bf225b2592c4cd227102460488172964713242d08fba812b40340398094810b021404c4485842a121258fc515039e43c48a99161063642cc3114b1d8ab643ca58dc21b05892c6617d8dc50da235dc361c5ad0ada138436140938d2619940494b15818a4172589c2b50aa5191e12e8646961f0a0c7318236872f08fc1cb412d820604246334017802e04b209ac01702690de600b8378836b005c0da4b0b802e3c62530c01720ad28fe00b8ece85bb005c16e4949802e2982489c017147d15fe00b857e8fcb005c77e47e1802e3f123edc01720d5050600b81408fb3005c77c47d7802e42223e1c0171f851eb600b901884db005c136479d802e37f23cac0171f811e4600b8fbe826f005c09b478b802e3f92198c01706611df600b8d908ee7005c6c7476f802e39fa3b5c0171d011d8600b8e7a811f005c047408d802e023227cc01709f11a9e00b86a68ebb005c6ed4759802e373235ec0170d791d3e00b8da28063005c018474792a2093c46a4741985e08bc663473d9dc2154a39bc2eb05351ab6229851504b61ab2038c01700e1016601b80588927155c24940e18ab63af2015c02b01c11cc628890d68e3f143438f4647897e244a2a0cbdb0a810c0e21c864685630c0c158472f88663b0a383c0fd0e0d1cb61ad87e4872f02a47f94333872e0cca394c43b229d1c9628e8ed68e431474765429b8a3a0a6a38fc5571dd11c6e28790d88e33149c860470d8a2a30f2308c2ff209d081610286108e1310c46b64707816a0362381ccad0632341224bc5ad1aee09747bd849705951c0688d8e2c8def14a486d441d802e04f420e905689471294251855b07223af4861453b8a761222378c4650ded0f9e27784f507cd1b7e18086de8d63077c01f429f8a3a0a7a34fc0a91efe175207cc3d11dc9032e08980f301f20f74065434187860d02007c5d10ca60274007834c8ca3081c11d901c8c3700d405385aa8a83046420185410a8e0a541cb83428b330e047e4447189fa152a237c23f047a33621dbcc47188208ec62943b1958a16d44b243a58a2a08941d28e3d062e42fa1acc35919620c5c6534359863a341a19dc1911d310a8601c8f268463040c0754093876e137c1d8406d8c7637ec6e886cb081e010e24a856e8083005c4a4403f898e))) (q (ReplayFast.packedGroup 6 0x24421c82c90cc6218c366c8611082010c43342c9812210e433185cd10ea156420083ed059117362e6887b108a3b7c6fc82fb0d7e1b3443c45cd88620e442e680431da220fa2e6c84b110e216a21cc09110d2198c21c445188a2217474e888a88a3214c414880506fe222a21cc091013321f41f68391111e143c76f86c50cc20ebc19a8d63111643ec42e40918a6e024404c8439028e0fa4817833117e10266048809908a20bbc2e68abf0e7740fc5028df91e6a2ee22e6c73b1572280c6fc8bbd14f61734368473b888610ac5da43798ade0de42b644e58a2226da228c09105de02641f684510e76143c2b686c50d7e19846ae89f7075e13941c890b112e127de19a8d631bf227dc5dcc2ff1bba375c4be473b8ab2289c5748a9f1bf20da457e897f121213143504451813210ac5dc8edf0d7e35745dd8df908a22ef450e873b12212ef617f8ddd1bae25d25ddc44317692ee66fc84430aaa2ed450f8af312ee0bfc6eb86d51b7210844804bb587da10c467d8d510a922f8a564cae911f62864573850f1cc1114676f86bf1aba37b488b8a1c8133024404c8abb08a20bbc56544518ab6282c6fc8ac912ca2a141b484c10d4223ba04cc09105de39cc04c8b0115d628a46fc8aff13022a841b484c10d42242a04cc0910aca14dc2158451007e146c2638d6301320cb41a1806903b2142c016890d85b21f92228c2eb0262159429b83ed176a11442a18b1509a6302c0428edf02e62434364445189b643842284bb595ea2a6c48189d10f0e2bc2228c4b907da0e44605857317721b2406985b108a206b40b98f5117750b5e0d482d703452ec628b8dd2953b13345de4a938b420bc425583b081230244331c5a10992136a1bfc4c50cb902460488be506fe198c5248abf11fb40fc340c06512bd198e33188fd008629ec4ae84c100c9010e89082fb08622cdc34086d1081216b402148fd948e10c46fc8849146a1b5e6e38dec8cc70fb45278ab905f610c42218489085616c45fb437f95762b2c5288df915922a1422a84c11e361b1c4778225163a133c4b2409197ca39cc20083ed01220dfc1648a9315d22974260850f1bf20bec6ec8ae685930e44164850f1dbe1b1435f86611aba0ebc19a8d630cc60bec6eb8df91539198e7988a3a85932a7c53587cf1bf22bf422a84cd0a4e0b2457c803f176a01c2164c3910a260cf425e88fd0c020ebc1648b1d0cc50dfe1f6842b06fe1b5c2878edf0d8a1afc3308d5d17620bec8908dd7075e0cd46b18df9152e0cf45764bb19bf2212429390b112851b5e215837f0802298c54c82fb1bf22bcc6eb86d70b622ec4263834715de0cf42698d4097631f1c1f684db0a9211440388bb1176a00fa5d8ca99068e2bbc19e8cf1063a34221bfc43106fe15a476886d117622cda1bfc43107da0dfc17d84890b62110c5fbc44f1aa233ec2a4831d1a150dfe52089ef167102461f6809116022bac287839117ed02462008091007e358c5da8343004a01c2048c3ed180210ac2a4834701222bd454d8af11dbe0cf43648cf11a1216c488f40918722302c2878edf0d8a1b2433085b1076611440d68c0d01a63b7c363865b181e07fc55284c31cee0dfc0918090981f143c87d88e120fe27fa606ca4321f629c2605c391160a2aa42898369067a12f47524c0985f2439a600c4010a6e110c26d84ad05e601c428e82c10a992fde55084c10ad61b1433083af066a0cf46b18afa97eb0b040384bf1a0ee150c8704321856e0c825f6ceb70d092f9e6bc8b3697cb0e5429b81330872372c817837705e52f8e685831d062e113c2d8848897c30bfc25045778da22cda255c4ab0a36131c04c8ff50aed2f6e25d81fe8e3313141b483910e312f5e2d38d7e97a321743c3888a813300fc28d8d6301323b025e7c04f00812f366be842a97970e542124bc78a6e01025e2c537009e0e1c5ca804086a30c9c1ad8350801f1aa400785e68b4f169c2154bc3817630e2488c931086224ea223c911088d000e056800280570bac015400584360012199c3710665037601b80dc8d430bf43504bc18a4e3ad25dec527019d20ae17e82f91055214e429885d086221525ddc443034e068c1e9819907152ee62b7850f21712ed60ee82f288cf03f42334bb3865a0ca41f541a783420f440d34b9589de42721acc35917292d0603d8b408ebb12d40e5875c91eb23d4487890a97630c0417d893c959f2b3c7a5915b15f52ebe098813d089115ee28c857a8383070423584b6975b047c2014ba5856e1764176457d8afa3402249c50f0925023e27985070a0a023a2beccd308f633d2050c0ab014111be28c857c876f4474680428b88de0edc5d28cec81330a2c7574081810202625d4c41508552e9e18b8ca0974b090c66840d18a0e14140684523817e148a5cfc11d201d11be23783b6973b114c22a8b028b7b04142de4b8583be3dcc5ce414382862e140ff40d181a21d620e1c1c303ca2e7622f850a8c37186c2e59044932f11ec4cb421580a608540384b99806e317214cc219043a0a625cbc51d05821542153c2a71d192e566728ca3063233ba4efc22f03fd226e117889a91b701344ef48cd91b623325c7c1150805119e02480370b5617842334b8d971a279c1848942971b0c1418389309717299417b8a20970f16ac2e5900c851b1474146850a97070e4459d40a1847a) (q (ReplayFast.packedGroup 6 0xa6a31ac4c317b5177e10b90f885472fe415145cd8a5214ac50745a788a6157412e90651ae101662ae80588b330fbc74e42a38c620a8a2cac4cd098644ca2c5c95316de236229dcde70da211166bb85ad16ed0a8e1518a3f088913561618bf4888b0a8c6558d2b09b21114674831b06223452238c4f508e111162b18133088912a6023849984161c5a203ccbb1a96112c6a842a38546101c6958565175e11162008176880f34a4435813102ee05d42918f5103451006269808484fb09f41f5c1cd007d0b267448dd109110a8e1518d2b1a4a32ac2258d2909b211241c2838919d23484627831b1a2a065c0ce8c951fd63202151cd25195604341518ad714d62ba4580843505f634a468a867f0892067c62780a90ea10a8e1648a5514da297415185291d6a2922164ccab05922b6457583931582143c6af8a2885930d1450c82fb068a0b2421a8a0e859334546948635089206740cf8c811c3a313a151c2a314d907ee218839116f9040626984b6812314dc04885050202451421b8537012214140809145085a11641f681fb0dce1bb43748e9d0de507ee04881010a6e141422191448203040423281010aea0b22080c1fb0122090422c8101043f1eac3e5833d0f35040604885a70202087c2a484d91f361d2210fc0910b4e3092080c0910b4e09041dc8017059215245c08c2317d20d8c108810107a212a2080c241007601745b98049020107ee04884b1049a024428283eb0a6e116428084f305d6070c22d845f03f612642a48445043e01a434b840704ae2efc11e8bd2843f12642a4809107d6116c22f81fb0a0a14dc22c850109e60bac0e1840109b2087c03844998932111659483eb81220fac222859f0b9a007a24ccc2501211116048842b18490fae22283ea8203040405d8c3287d70fac2168091003e116c1f6844d0d0e1a146bb8d5d1bda445442443eb8122007c28285370772451400b84990a9210ac25483eb18422e045f4843116e60e1c08090ed168d12a68b580f1226e1d6224cc537012214148a284f3178e45bc04842c9812212a42798bc709b509de5ea831d17d5093621b8bca812302447348bd70121069e4ec8aa10f0e2bea048c2c905de069c0488863034e024443a83ed034e02441c88663034e220c048c2c9034e0244126853905d609dc560903f157e26dc502851105fe0adc720856a84ef069c26a82771bf22b2213bc4010122135416481a705d63a4c29c8e7307da0e4424c850f1dbe1b1433083b3075e0cd46b18df11bf214ec26c82768a7707fc45c890705fe394a13bc50f098609dc4ea8e57132509de1c884d7144a288c29381cf0bbe09dc66144d78a560bfc12d871a89330e4404884d50592069c17585391ce6093451389d70a560bfc15b9001063e12644f6864289ab069c164853915d60e4429c81a707da2c04514890b0a1e3c9436286610c4a0ebc19a8d6315f60bac4ec81cf1ead0f266b28569093a1b442c542c9834e024426b82c90a32168426a42c989ae14dc1e4859f05910f2626b81a710c6069c1e4842d09ae0f3481a8885108e0bec29d8ae911f62b9c2878e4a8a77220c5e0888089af110c1e444859bf640921e4c1a701220f2428c85a1090a13563778bc6890b0f2481385948793069c24286ef012213641e44485834e409c04884d5158240fc5248abf05f6239c31984cd090a2af226ac091034e409c24284d509ae0bec29d850f20923b7c35f8d5d1bae289229dc1a70122409c24284d509ae242457e8225099a370451344d794d62124465850f098627a46ec44d594da2c04485850f20fe28a2242c4010a6e121481a853b16c606d41878e1e88a3149c5a543c98dae0bca0d3c1a705de11420d3cbd70872024426c81a6866709c448641a78122069c2288f9b05d610047498b29062a32ec68682d3863234ea0d3c4510a6e100404882eb1d2604c40d3815f05a644b481e803f08863f1c1a38333079212ae26c854c879344b427a84f705d208b486e80308733351c7c98cde85a7024426c81a7030a14dc0488401165e114412b806905aa159402085991729069e22881310a6e02442b284ab0a861354169912d034e435422180a321be1dbc3f282d90a150b4e0988565080214dc16982d50a160f2425b83cb0732068c0278b631f7208643ae44ab88a20bac25580911b6a04c42218bc5034512ae22881310aca0244255817309ae0212255cb2908a310e442984650852114442986cd0a6e14642d084c905e23eec255884510fa0bec4308b37103a44fc3fb487d908a14dc17d887d10ee1fec124882090fb0bec59c8b370fea44fc40d4845909213342938841107e440c422445190a61b3429b83ed0b420bc454984ab109a1144578890312f216d44e8487986d2359a366c8530b2b024423281670a6e14642d08bcf0b2917362e686cc90cb2dbc4ae48598c3e2cda429c09105e6136436b806904ad1b5e28e8bc68b2b057418781a68123024421cc59f08810b2618685948133143c83f4091812239a45eb809181220b2404c843905de2184431843110ce37e443286d7109d10e616482ef01220b2404c843910f63b7c35f8d5d102337e443c8527102110e604882c9013210e41c883ed1106198e2878edf0d8a215433083af066a0cf46b1887e887310c46fc8439149a3b4429388588873223454e885a813321a417780988593) (ReplayFast.packedGroup 6 0xfe614e83f8884b0bdc367442192b226c4552904d11c1100617f830112590fe649d82f7129907de01781f684cf13441138dc0802b099c00a43ad8a22207213bc5370ede09da1d3c48d18550b360e7801e83b300fc4ea81d9165d005e00b82cc851b005c1464101802e04021d0c0171f950e0e00b84008667005c19941c1802e07021adc0171f190d3e00b8b70810b005c04242bf802e2c52065c01701950a5600b9076851f005c74f4277802e1c82129c0171c19090600b83828417005c14a41e5802e151a0f1c0171fbd022600b8088818b005c06241e1802e12da0eac0170a1505e629b86ba82eb130c26088e082d3133453a4163a1621fba0acc345221905568588fa91271050e00b82691f961c9209fc4d115a504d62688a92825f14542d340a585fa108204ac56515cd023e0538094807b043401e405d89362d0a02bc4c30c6501061ae8b60803f144c5a84017802e007c5fc40178082005c048914c803f010400b805500a6014400f850708b2116c0b080570a92059c6d28e6d1cba1d4c3aa8745014a04bc1d3405780ba2ff2020c04100ae005a020c04122d9015e028805507f21872020c01f02ce0584283801700d2117c22c81e100ce368200bc13509f613cc047801709b2010200bc057003e058400b845f0a0e369422c816503ca04fa047d16d00af005c02b801f1b3a05440b08165011d04d600b8bf881bb18c42154017803e005c08e80d18122100a00bc01f09f613cc2a8811b036e058c00b815f011f13ec25884b308be39c43ac80d10ee61a640c3879a80bb059c00fc01f09b2017202bc54917f9007e00f805d00ae15247f7405d97fa015e02e84d9003e01742a480570e910176612805782da13ec27980570956023c2cf801f012201747c1815880bb023c2ba801f0962141402e842502de0574048805704820cd4259850708b20a7c0a182f305d209dc43588e90f36028c5be405d803e02440b7815d07120172047c0570db5017627d85010806453408a808e80af007c022c0911759007e8b6801f00ae05540228bf880af011402b8177008a007c62b8117052236d40728c3501660eb43ba835b0fba017460e8bab18462dcc60b82a10bce3ffa02bc04502d2007a022c01f02da05ac62b8e7909b204fa00fc0451726011400f8b7f00ae05e4129801f008a2dfc02b82bf186a0eb41ad820a80af11940ea8057026a0bcc120803b08b6117c13a82c31faa1e2c6328c3516ce0eb41ad85b70bae090460e8b5f1f162dca022c0450b42037209fcbc9048211645908ba111362fea06ec01f0962117c22e842b175223a409b4045803e05745fe401f803e05d400f8c2509b22e4c00f845f000a015c120833508b230745af8b8118460d841d480b708ae45443d78ef6803f007c318801f09f613cc2ba854a803f01140b8842b027e141c279850509f6109c21d801f00ae0e2459a8b88803f007c259850705ce090419a84fb0a0a140422c845b08be13cc0f1821b170a09d47ea830f12520a746258c07176e300c5bd8b590f26012c06e41e396fe090401d8f5117422cfc2548bfa808b04fc0b78b7f1cf2078c0b784fb0a0a141c279842b084e10ec02241e380ae2e240578b16808b007c120803b08b6117c02282f3051e3f54187829d1746301c5db804b09310116120803b066a0bac2c781e300a20114029805507f218a4632835b0e72018c79f8b9b069e0e822c7c4b30a0e0ba42c787a7033a0c523d3c4fb0a020e2404746ab833a1aaa30ec61d0c53090422c87990f4e0cf43dd416982d22fe21adc35b0481082e02e8241066a2fec5ab8ba116d631bc10586288fbb1f745b24b918cc63ac209ac2eb026a01a403382c496ff3f747f14b7d8332034259ac0ab16692d965c8810316c92d9e025804916cd115e22b8c5496ef13247d5435b86b60d8460a4b2f9b863a2c0ef802f068508fe11f8b2e969702ac5bf457b8a6e14642bd80910a9d08fe11d823e89df3354673823d18990f9627784f507c919ce1078672968f0bfc2958e151f5108fe11f8c3e853b0bec14e4b4186161bea597cccf188918be29784cf0c5d2ca618082ff122d2b9e21e83731f5a1f84474850505ba12da569c307090a439a0a3c1470f212b2621e833095270c047d28db71c5529ee22a84cf1639286618082ff126118be0f582fd04b60adc3174a0d8a622b824b3cad312ce37745064a0f85fa133c21049f7849e088c11947c38a563d22198c14706621f0a4f6c2fb09d11aee28e84d50a9d0b360898f8c853b0c0414e406da2420bec03686bb1b7a0b324f4c3bd0776321a166c2cd20e9277e1b68014859f0c1c16749d5807e1c6c2a949b9856e1ae24a9c42d05ea1f860a38fc70fc124366938c83077a34b2446ce670ad6130c0ff44e58a1e139243ec5110a1a274a429c2b704b60bf431548458a62098c357482b839a449c36248098e06346a167cfa51af20b3a0e3c1c716a91f96115826f0395186e023861a8f370eb41c5471789ea13f42a6420d8e2e339a101c203041a334a3aec0fd1eda2ec483d47519056202c17b88088e37086c0ef47179c8a33144ef8c2c8de732a45d38ca48daf450467546cd816e408c176469796823edc7a0468787760d741ff468584b2369233fcd4b191a0f046a340798a22143c4de407780f201dc347434f8cae0d3a331c50f0a1a14444dc41d783ae))))) (q (q (q (ReplayFast.packedGroup 6 0x5b40b58c2b08ee3e1c3a0808e88ef0edc67e816d09ca39f21dbc4e519461a7c1db8c7d18d6139465181050152006483d82751e8211dc2e5819d0d1617dc67f8e7d0366112c67c811501a111de27280190d160d621dbc4e5194601ec05483b708cf16942fb43b798d61394651810500f602a40d98c5909ca328c63581050bb21794803907b178603241f782b7077233e45d68ce486770ee401c85bb07e63e4467c4291852233aa121c113202107b61ae803c831f0aac0644153848633aa076c11700320b12064c0ff1e85027e0358e7c803300647c18081812233aa00ccb13003101160fe88db1a0100666728019005213940228ca280c3054c648404584360edc0228d0103fa02042798f51192231247a085cf0c92123a022c09f1a01006667284e51946086c660803900de1d3c669804b1a0230ac00c804500c233fc0cf8c4901920d7c25940c9815a07f45c340619a02018404fc36306be33cc1948cf480c307f46728d0100de1d3c669804b0436330401c84e5194630ac05680ed19f2006402282f51b6616dc2ed85f31c1233f40308c910322055c63e846718d5018661580751fae1d040b68c6b016e0bb43208128808b328c03080ff021a041463e8cf918d60cec05f8c910a4603241dc8cf50afa11dc2e48352803313946518c2b015a086c660803900de1d3c66981bb009634040fe8bdf19de027c6248019008a31f40cd818f19fe32440768cf90a8e07b40828c6b0a820edc23b85c50c0a1c8c7fb454786be07be1c38cf483db027c62480ad19a6012c2d5860905fa07c41c3857c81db04341b2844b202901160fe806f0e9e086c6608cd3037600e42728ca3185633bc04f8c49015a340407f82ad008a33e47fd85e701da12641de8c91032a33fa022c0450dad006667784e5194630ac056821b198200e4037874f19a606ec0258d0103fa2f7c00c8c7d01fe0ab40f686090c1e16ac2f4836506c63f8467c8cf30a8231aa00cc1fd00de1d3c10d8cc119a606ec01c84e5194630ac677809f1892063c6488019021a041467c8c6b017e11dc2e2860b03de03242be447798563f5c3a0824382da33f200cc1fd00de1d3c10d8cc119a606ec01c84e5194633bc04f8c49033633fc0568d01003217ec0d983870b2e121c67a857d040a10cc4c540198096182c2dd8f7d03de0d9467a8477003233e204fc0ad19a6012c68080730486027c2e7860b1f1e07bc15684770afa31f400c8cf9021a3b4a285c5370a9e168c359450794324202282c3cb041513862708ca28a03084446d44fb82da33aa279c0ad015230ac7a88c48874f055c0b583a71921139667e84e182ce33aa25bcf41189112ce1c28cf4896303fc0828c7d1de631aa255c15b19f9021673e833b0dad00a65ef8085098e00a2254c4c90b3a42f2253c52b21c9126e02f81b2893302ec15680e888df130c748861904651176884845b814a0b942cd8533108e116c17888230ffa425c22e842d21f9117611288550a32164c124863b10fe37447508d61085221d222dc59b10aa1464299846f1b3210a443f890510e90b9628c859b0a66116c17782e51b3221d442a890510fd116e18586b6884f096c15b8309a09a398c06f40a5814a2b042138a490df60c2c43140a5814a2afc473845b09ca257c2688301213e1cec2948aaa814b02944af845b140a0c24268852b0b1a1b4c31689b716122c8c55e445b814a218c4af84d1084e29243d5851d04d204c41758401140a239c29585af0b1a07ac3688abd1b9e1f64555845d15660e4c22d445f89c641e222ec0a5084e2924200895f09a22814295858d0da216b447387ab0afe1a6c55f40a5885a11745598435155628144af84d11bba1b546dc8df9157a0294473445d90c6257c2688427149240fc3d5857f06622afc502840105d614ac2728eb088b737dc53e4427884e2b042cf8863084e29cc560442791fa109a0eec1dd007d109e21389b715b62afa213c45d0aba40fc22d842709922b04473913d044a37ec65b8b23157a11542668429094e29f41b48ab288bb40fc22e8ac10b421a0455f445d90c6442422dc25d207e2afc7bd86bf1b2630244af4427a212218a1bbc53705290a7e0b6829e80fb0e541bb8dca80671bf403e8adb0066116c122852908ca2c8c21489ad134a26ac4d484cd1bae228424490d30da20894332866b1aee109c27082ca8067116c12284e90a5200cc4a7407d848a24f403e8adb133901f651d85290866448c36986d10cd2373c23284330eee1de42948559085228d451c838f0a2e378c78281fb081201f405d825f13bd116e17f83011255115e15b851120020c7c2488ec50c850916428845f1522091422b8adb151d115e2b3895108b60c046c5826905d6088446a8747098610ec22b42458932091454789a711aa35ec35f8d5d13ea37744a84245934e2a2422e8245146d11763cc857f150e27d44a8845d05fa2a442508a78848b0b1c22d874712a20be4113863108ba2a44122900305e2269a22ec5a108b9116e51b8951151e116c54584bb00ca1266548845fa20a214222eca7310a1116e5478a3712a2116c5488b6f11a9091626886391bf636e436c8dd7048a1954546445b8f32252222ccdfb0d961a6a22bcedf14f110ee36585b30d8e185c1198b5b063d109e21783931bc60fbc74683b287f33e141fc43c58a52390c21a83930789) (q (ReplayFast.packedGroup 6 0x77c77381f7040633746458c5f197203fc05084d919f5080e0108431095a3c8c7bc874c83ef3b9c01085211d4239b40fb84311e461d320fbc05500a6013c0288cdd1916317c6a28cb9199603fc054803903763ff46a741df85ea01b43e78b830f65075e351870e81eb14a4352402183ae03d43ea802100a212b40ef87c90f4a16843f68b4f0f7e14dc5d987b508da43ec3ef41df8406075e01080f50b421fb43ea806700d21e9437c843d0886075c3e440f58b3e0082030c4bd00c1008601081df00aa013c22087290856453407a41df83be110453986ea83bf0ee48a6805500a219fa010c7d500421ed40ef81f70f7d077e010805500a640e41cc87e68043008421580210f921f5402a8053004a1e941a187b506d2132485e81df0fbe22ec19e8ea900fe336c69f87bf08f6122c3f3402180ce00840128203086e08243f684c9085242f41a187b5229a039485342098f4a080c21b87bf085a1f543da86c11ba9080e1b988e883ef45346ff41f18e7e1f8c0f5877083df1d0c17d872a83db088c53d41df804a147c830418f8b5a063c34d870a831f16b42878569031d075e5a787be83731ed43cb87b10efe1c2c43c87a8832b097409f418f9d221c3a0a9c05500a6121a0a7c0330f3d04a6245844881ef0dcc20f81511f4103d6299859b1e3d03b663d8cfb077a33da064d0ef0ad9031e1c781eb099e1154131855d1c9e0ac410486390c6e0aec15e82510d2a1abc23e847f0a260d2c79f4027804e09b426a81d6813f0a7c14d408f8a2e4212042c373026610f435e406b995e053c618406187220da47534045808a211c030863108ca2c8c17884291102208c3fe80a508b6215443a825d0a2e089438c888480c3204c022884705f202944418045108e1ff486682631069017e127822308dd01160228061102620d4377894910fe147441184270ff90116052806105ca017c022863f11061bbc4a4887f0976204c41a859f0a1e14cc5aa8e4d11021ff45078ddf0ad50116052806105ca220c377894910fe12ec813842d0a1e385c0224061814a1bf4441850f00d621546ea86c50c4a1b1c30b80608103093c21d40619e020182035c0a5027a21d40918e7710a901863fe882300c200fc43f904d1025018641181cd1eae20d202fc7fd05d6208c44180a50a1e3c943628625106a096c15b8f570e62073401f887e808b048c09e8f0510e900f60638ed4805302fc07b903b0a09006667e84e119d600640358c90803333ac0768153003200a467c8045175900666728c6b016e30ac03a8019096213cc01a808118fa00f402f8cf3010a404c19c808f0be204ac2e7833d008a358c43f886f00c210bc67f408f809202dc2ec85e50b760bb415c80e8810b171404285e501910206091802919f206b408a808080bf30ac091802919f206b400c805f18fa04547798081880602440b8405f805233e419a84f3007a006425880451f062eb47c88ce518d60c6402f8081031e334c1a38343131207da042cba50b89020605d80750bc6178470485d70bde17dc809812b036610bc3ae405f817601d40758f6321d6178c1c885171c1217bc1d78fd7025242cc32f40458052020467c403d803200f405680a918563f64624403d99fa13ec0148cf9003212c46358037016e401c6d785d50bb617b401e8cff0d3e3124027838719ea3f646158075025610bc0228f6900e2045463e403d810a31aa014cceb01da30ac056806b192200a467e816d18d600f402f8085a00e17542e58061871212da02fc3ed196a0fbc1fb8329071233d46248343064a01762e98f40807b31ac05b8075015a00a421683ed003212c45ee8bd91b5e3f6c0d985c3188606e41d583a30bee17ec2628cf50bda19c41ae812902560ffc112825d06d20efc02e85fe8053006401483b919fe0ef463e9051077633d422583ed035a00f461581b9192203d404f403d99fe112c00c84b100520ee41dd8cf5007a06cc2fc85d7077a31f48288c6b07da12ac648808f200d00f60548387189100a667f844b003212c402f8cf506ba00f41ff80ad0cda30ac32780290e5a33ca02fccff0896006467e84b1035a011c0308c7d00be32440ae808480bf13ec63583ed016e06e4615819500be0fec0148cb4832b0fb427d8c6b016e06520dccc6b016e02b40cacdaf011f0ca465a4061874e023a023c5eb0bc219d42fb849b07fd00660238c49070e006467c829118fa011c62481b91922065467f83bd09ca328c2258061185602b40f68cf48373011c62484e519460184615801919f20a4463e838719ea0f04246844b071233fa030c0471892018400c8cf9052231f41e081ee80c3011c62480610bce194c014838719e61cb467a4061852231f42728ca30d522f0c0308c6a803313940238c4900322d8c08c811f19ca0d6463580471892067c67f8387052231f400c8cf507861aa487585e904ea09ec3078cc11fa2077c669820303720aac2be81f0852f112c0524291808e3124272819900320d640898b6281db05bc67e4047808e32440358cea811f1aa4635404781da13940478c7d194603fc1db80a9008e119c0d98f551e8219bc2e7829119ca39f415d829706763302233c07b09ca328c054846681db1394651808f18fa03fc1db80a9008e3d547a0866f0b9e172c2f285f7036603b4672818f0576334c19d8e851981023e1db80bf19fa) (ReplayFast.packedGroup 6 0xb3e55490f7039e2382162c5a108ca18c4027816d18d101fe030851506d201fa030c9bd058a26c423088bb00c10b164d889bd13b20fb41f789c70a6e43ec4f085190b42152a15ec22504ba0cf419f8b0d0d221a3418b90b285770e44112825d05a218ec6e8840e857314ac4dc40cf927e0aec4a0894510160ae44a682bd129636ac2d089430862033a15ec80b057625044a282b9129a37e44248527149a44044a142bb857a16844a5893f128a0ae44a682bb086614a436286bf0cd235740a28ded06922de215ec893128a0ae44a68433019e252c4a282b9129a10cc2948d550d36133436288490cd240d41a48145127d033e15c894d08ca2c8c8988429109224fc4a184cd019d0aee2878e9111250ae621c814f128e0ae44a18945128210bc49f83ef1d3a24f215cc80b087e409a151c05f1d122ac2130c5131cd60eba12fc033154103866b78488819f0e4422a85271bda033c36986d10eee1de44ce80e11b9e097c1308f0514d2102214fc3e5070a0f9a148c38103c106de08881b685030bec4f2427b826601f210fc21f220a213a10fc21f129e2a1413d828115010576175815c8503133c29383011506371436885ad0d36234a13dc94f150a087c54085270b42132413b82450af60ad435c88d284ef0ee401942518a3a09a40388d8a843f087c54286fb05ea409c2cf8b23150640d41948d6314fe094451a8277134a12ec823894e84ef40d429a851d0c7a15341e68f8305862c2a128c21f150a3b3437d421f9c9a07a44f9852b11a604d44a7405f843e094455d8ab911ca017c4328a46843f017c523825115760bec10f82f1136a23948058dfb0db2375c5918ab6843f087c02f8a4711ca09444328aba84a34414430421f8c622ae202fc21f0c62239455c805f04a2257412782690986088c10f8abb060209b621d869a80bf26d41368ab90a22017c4ae426d839a073c01f8ab484a34254430421f92ba087c55d84d105d626d4472824f2002280a10fc6fb06162182104c4d1221d03167b08246804f031484940218042009a042c021010901f6010807c8407008413b4179804205e20fbc0210d75051e010814683e3008419841ef80422b220efc02109a9075e01082a283a7008419941b980422d720dac021122506be010841c831f00840da417f804229820aec021147d054e01082dc829f00844a4414180421f6a09bc021028104be01087d6825300843ce412380421e5207ac0210f2102860108136811b00843be407180421daa036c021011901a601084f880cf0084353405580421af2018c0210061014e010807080a300842888e250726155c2b686c51292215c506882c804b0fd40d7844e80472fb42264021804600842c080530852014402a82c7060a00940a981b8804b0154010802300a610a4028852b004a0d0c03387c10c62358c1c8871305e2087c3e5812f0e99019e010802300a610a40288055060a13242b3806700d218c42d082f1058a15ec0a78b390e9613a43db40558046015437e877e80ab008401180530852014417f80550f0a1dec59c878280ab1bf401140518ece1d8c3af876500a22ce2029c4650045013e23281670c61008e0a9802300421dc417f804f0eae1f8c6eb86d30c5a07c48a34023809e00840a9802300da14442ee825d00a61db2011c153009e01a4010802300aa1d543a282ff1ca61ac43a940558042013c050805502a6144407a876d00421d7c39383011b2d03d6010852b05fe115c09180f5222e10b421881530f8a2124256809481eb0adc12d85110da61b44312862d0b5a3d5c1408f151c6e35ec76f8e6701e9048e17f8457056e096c2958511099a375c729909f168e1b4c36886250c5a16b47ab82811c6e3b7c07ac2070376074a02ac0550e9a1d9c81a87cd0e6a2ee47098b088143008402a80a10a221b8c29582ff206a1bd4266909f0db9028602786e080db11443aa40538a4e436a028c3010e4d013e027802100a61e3c3ad872b1bba1b44028870480a7014c29582631ebe0d1439f40538ee21c9c03284c10ebd01462d6869a809f014474a805305d600842c0826900aa013c819843d20bd014e0288e95004201540279033085a014c38e873f22261b543b881531b72283c3f1405380a23bb417a802100a61bfc3998735098621642b74053804201540288e95009e40cc2169113031e1b42028c053026204cc028842d02460084035806d0f0642dc3e3406d885a01b43c78679222e1d6a036c2fb00da03d422187bc80d711940ae863080a70144216812300421604029806b0dda04a437a8ded0da2373c20683690dcd01ae21681230042105409e86e5216e1bc2028c067014206b40a6815103ae01440bf81b680a30154027805100d631cc69c8c851a66314c03980a7016a03f41e18f530139075e01086df0262160418081ee8143008405086df014200842c081d70dda04f40fb831303bd07de20d88e883bf01540288d39190a34cc1e18d7f0dd5075e0508123004201145c186e88143048c010805500a2416c099813105ea02841ab878307c61e041c98b3b0f09028682d8133024602840ae86310042077c17a87c70e660b3c26e84e71d55028682d82f5014237ec36c802103ae375c0a987c483af37ec36c80530822075c21887b90916375c3e641d79bf61b6431d8dd10815028682d82f50042014c027805103ae))) (q (ReplayFast.packedGroup 6 0x3fa41868d1a8037006c5cf8403175a34bc6828cad0576004c63880011906012410880e906be043a00dcd2b02b630bc69681510036348c1948d1f02b630bc65680ad08062eb46978d05002631c40008c8300920d8c10880e8803732b405680011906004c63880b501fa00dc1e18c390bce2eb41548d048027035c656801b0052004c64b8d2b02d630bc6938001190600b4023c3c1021d00b603a8001190603fc7b1840501b900a66958119080632b40008c8302ae325c00d81191eee348c07f83b91786179c0b58653185e01d47b18405085636641a3872d1a3d006e6568d2d0036112c6958d2702ae046420186311799006e6568d2d003634ac0008c8301fe01240ab8c9702d630bc01a80ad03660d042fd85fd1a4600a42dd8001190601245ff8d2f04220a846828cc703ca3e1a014cd2f06c60ca468f401b800224346938cad0002320c07f80471786325c009c1571a5500060008029014900060008013195a006c0168d2c805300040098cad003634b4014802d889600b2014c001005200b65c78d268053004c656810d07da000400d8d2d0a4642840148d2306ba0eec343866d0c9e09fa014cd730b463f4c726400197fe00040148d2307be0f64016805d214236d405f851d0416153a02ec01b1a5a004c6568001052e349a016c07b0053004c65680011a4e043400d8d2d08960ee41ae83ff0cda193c396834d0476347a000c3d31a460f2c1ea83b9002632b406a80cb005a018c0be8d2f009a04540098cad17fe01746828029025231c400c820f166200042e586d7013a06646284063815a07cc617405d842201340098cad00c60c7432b8ceb06a6085423d8cd6805b004c65683d31a460ee47798ff91b5a325c01683431a5e347c1af8171064e3f640f9805d18a103565ff803700720a3463840cb822a004c6568bff02160414682802918e100f622580448027004c693801b007a325c69581b70306058463880f3021202dc06d85d90196060c06a8c5081e742841958329071503562e7900c80f70ca46914013967a004c0788f9a80271eb401e8c97167a0f541e983b9022203cc0c181851a3604946288d2301a601ec00c80ab02fa004a03dcd23043a0a6410a80d51f9e34146978cd71cbe0a944cb4013806e314403d81fd009a027402e85cf002616ec0838d05043a085c697823f040a335a065c165185d006e00d8187036d016e19490a0803732b400d805b0d560b9202dc2af01f6325c6828cad019603e469382ad021a006c15d905118e20e2402d82f907de34bc10885bc81f7006c0c980fa81f3006c65680f90d56346c18d812919d503e63818d1b033a03e2065c0cb021f0e1469140cba00a006c2918d2706ba32b4026801b057631c418b8d1d192e02dc3558daf214232b415d8d27021a006c68e8c97036617dc2e58d1b0196066c628839705a1032e5ff810f01950c5e0de8d2718e200dc656810d20290be66828c71006e349c69782110b723c8434190a1068e1184247401b80360f442a942cf82b634aa087c51b068d006e22182cf021e31c41e88d2707b6348c1ae804d195a0aec695815b1a5e325c05b801b0032083c77b8e97202e4282167ccad059e0674172cd1b06360b4600d8cea859f043c74c8170821f0f741eb8bff017e082c087428d998e0a346da42bb81520e24628410f821e02fc07982af833a2022156c35d0896348c1c28d2c855314046974283870e348c1c48d2d078602ec07585e70ca61cb468f8d2f06be09fe1a6823b864a0d0a11bc317003107ce0548f5118a103a66568d05021600dc2db85d70b56178408a8c83016a1c1c6418cad1a0a042c15b80e8837b34141088d2e82fb0d7c6974127831205f468d8c97055a12643068650824b31c406bc1611a55035610c806881833ffc31083c106a1006e10e801a807b05ec01e4097a216343a03fc07f1589022e6e289530b0901fe230806100fe29444de8515097609744b282f90ae101fe16789bc80c301fc565404f809e018428a846108a6156c06083b107220b943d187a111c2290c25f81cf04ba089419880d51cea446411b820f01160aec04b80d70b8a0a0c386860b0c4e188c0928e271b261704234900b066e16a42df82af047607ca06ac25d039e0e4428a86150c2e189402c86c704fe149415a8d7b155216846f5408b844a09740e784bf072214542dd85ab0b8a182419980d5067208dc30a86130c9a189402c8d9304fe0b448058127055216d40f98469037a0cdc04541f388f207ca19cc2bb012d0cce112825d039e12fc28a870d161e049c04b433187220d941b18260857701d41b782ba85cb118406083b100c20dfc48582e50616101447c890f0b310c2e28c85370c62168416ec0910a95030606082dc85cb23bc87d891485bb0b7437e8aa885bb238403084611af61b1c30b84208183018406082cf91de1bf45658d7b0d8e185c82689648183018406082cf0dfa2452167c33d097a14542b586c70cb640a2060c4bd0cba0182027c061009e0b3c56580c111dd0b3e027846100ff1bf41d8404f80fe018402782cf0752171c55486fd11c20e9452142cf80c20b3c37e88e10c8e290a027c07f009e2a8403088e10d6a1a4c2d8844c809f2a840308461085e2a441a382dd059e23840e785a10dfa013c58f8a42809f1324318804f0af602447de8c9e85bb2a841f6844b058a) (q (ReplayFast.packedGroup 6 0x23a0b2c4c5109207b4067408f964600cc2ad8e890cf609d408f8b030dfa29c412e808f1589055e229815682b72b6c0b280a9004600cc08f815b02c3013c4ed415b82c20fbc2178e9d02b50596011816482bf057c4de416582ca2b6c4de41658a32057c1788b7682c3441440d415fa20a20720add105104900ce2d0803302b639a489891051041056e019815b1cd214642998b230dfa1bec17a805f02be28e446b82491529057e1c783ef0a6614640af855d04ba0584124810e82c30e3c1f78e6903fe23fc29686008067056c734913113a239a454d8e69120609d457886fd14ca0af41d8402395b6047c37e8023015214a40b0811115b61b446e78433077239a4019899e82c3008c054852908660ee417d85890da2373c0b08033872637dc01941618a5210cc17d85890da619841dc8e690992168485e803313963a3c02f40238152008c13b86fd1cd2017c21983931bee374414e848880470ee401989ed071e0fbc29484330046057e37e8e6911920b3452f40a9877239a40528adb08ba056c37e825f02c202a447d8ae5057a2972054c3b9014a2b6c22e815b02be1bf42d0825f02c22c8c2ac843513e2042433d8a6701522bda0b0ce691392274c4668ec682bf39a4575804f15f5056e56d811e82af14c40a64151898a07b20a6c5151dc503b637980ed06320c74673414b832a22520a2c4371e9d050e69b8d3d089632c209dc11506b500be1c78513005d04e65c68b8a825b11548b1410f8252043c299813b029e1194591842d147a212426280cf0852115426782231496297c58e9062821f166c0874129844a14cc232813b0df6053c591842d05ea164c214863b1ba2032c15b812905622a8c5618d6115d904a64aa89611ac225ca093c1070385049629b82dc823f18c42d081d901223e0c597411d860a40b46bc8688823315646ae8edd0b81044685880ce821f0bbc000410b894618dc2c94109872214642ad8d611666233c33d8525039e2b8402c88ae820f3ef438b40fd9b160c52043c2fb010d01f629b807c81f708fc27740ed8de6340c18d8ce081af07fc0278902803f0e3c00f40cb819628b406b8a1101da28bc2ce84f1106d03b641b8a23019628b406b8a111b56286c2188b23145627e454e8a0681af035c51680cb944603b40658a2e81db441441b40d7964628ac296845508ca16842648a23217a10a437e8a07132a286c4fc89eb0a2e09746ab40cb819627ac0768a1b027a035c6be8a11140e10cc29483ef1d761132076c431106e03b417a83c9140d03b606589eb086242440ff89951af61afc05a8d5d01d9032e4fc80d7106e38b435f8d5d0196286c786843101db28446f68df91455035e2878a06819704cc71686bf1aba35f45088433041224d201bc0fd006d0226134814b0a3a159417182e70c7e050425a80550b22075203dc5650111003e00780218586038c392400f80a60b0439280fb0a3a295c29185530b3e09a414d81cd01a63e5408481dd0042041c31885650706035c171905f05ea3eb421581d7031a06240eb81ad1a5223d4007807b049e0c8c6718c7b19a203b41558a1480f7032c2198f4c801f029456788f5021603b4007807b08e9003e1de83f118f230dc0078c28821709145668ad912d2138c56b40d78e4a053406b40fb84d203ec6d28d9f023e086c0294109842e084c14d40fb81f6042408c840304a6409c18a410982320f3c170822d0406100a07dc269026203ec08c812f0805041e10e8b2681f7077c6d24037809200dc30140f98a66167c6f040f38a4e1c22075c6c50da63ae2074c65f0cc235743628eb881bb046c58d40db826205da06bc1570272080c0eb40d5883210aa065c979085e25ba05ac52907263adc35f856f0922125475140ad87de14a42188145078a199c24e84ca8153097404740a785e6000202ac41300a902765e88804812718d4276856e80f7024c781407589ee071a017c55d10890086017802080c715940a1405d8a06074a02dc2ff08ad011e2ad81fa808307040f3402d8aca0a3a014cb05009e2bd2009cd331a6a32146398d3107520102007c201047a186c096815f19010006007800100c632b2000c00f0002320c0098c7101fa34ac0a88165192e30bc053828318a1003e0168c510036349c0008c83002631c401480471a460f040074047805a006c0008c83002631c41c2890d01e63da2014c0290036349c0098c710002011c641402d8036349c01483891a5a112c6568001121a320c0098c71016a03f401b80490462178c2f385d700b600b46d9405b8036349c0008c83002631c405a80fd07ee036a023c3f307ee3da2016c1fd037a046c02940298036349c0168d2306ba004c63880290002320c05a8578805b006c009802900b6000464180131ed231c2014c01b1a4e000464180471219006e0008c83002631c407e801b192e00a40d681711ea231440548f411eaa19bc2e783b90bb20bb415b8bad1a0900a600d8c971a560004641801318e202d407e8cad02ca30bc59e83b901d6179c2e8802d0052346c0c48c51014e3d02016cf9b195900a608e80530002320c0098c7101fa00a4094874f03be2c6c00c8cd7198e2d2c0938c5080530004641801318e234141538e5f043208da00dc01b07720004641801318e202d407e80eb0bce174431882cf185e403462883891bd234ac215813d0266) (ReplayFast.packedGroup 6 0x6b42218406807300e407385370772154c2a5851d07ce0f942d18cbb0316060407881030092354c6a08c61193a00641b2803b015602ec1078c3281e3046c74940e5814a426c041403982f2050464680ef01e232ec01c8d0d01ca0b4c64683b9033a064428581228073050465d8d4b021a05e464680ef07722c6c8088e93199a337c00c8d530072012c0588673080e06748a54141991a03c4077818702f614dc1dc81f701ca152c27a851b07c2192c091cd4b193a31dc05b8d41214e0d841fe4101816e396483d40fd81fa3bfa06ac509073e40ac6cf40a785d60502002c1df000900f6031808d0281001601e80a7000a035409182d50ac60aa420b81008553434400242a79dd63b7c48c42a58aae3bd206ad1070009008e01180d48053008c014415580460552150c02320a90a660118e0a800f008c00340098046002211cc02304710a5e0118554851f008c739428d804627ba141c02315f109fe01187ea84ef008c582427380461fa2138c023143d097e0118a1484b3008c4bb425380462492124c02310e108fe011896c8477008c40b4237804620ea118c02315d108be0118a58844b008c4d0421d80461e3210cc0230f110856011887a8427008c531421180462b42106c02315e5082e0118aca8413008c43342058046258a101c023144d080601189d683fb008c57e41fb80462c020f9c023127107b60118a3283cb008c53541dd80462b5a0ecc0231095074e0118a9e8393008c4bf41c7804626320e2c02315bd070e0118ae28383008c53b41bd80462c1a0dbc023155106ce0118914835f008c57a419b80460bca0ccc0231331064e01189e0831b008c4134189804627120c2c023139d060e01188aa82ff008c4ee417d804610aa0bbc02312ad05c6011885a82db008c54c416b804627f20b2c023135d056e0118a408297008c55341498046237a0a2c023113904de0118900825b008c47b41298046200a093c0231211049601188d0823f008c577411380462222087c0231309042e0118a6e8213008c50440fb80462b1a066c023155d030e01189ba8183008c47640af8046293a053c02305e600f204ec0af1c350016011803d000a0bca041cd351a620ea4639402d963640440e540058a8a0014089802c800b04f40118549000a203440388170a1e167c40c80451dbe1b1435f86611aba051440787ef086614a41c7872f1e6600746f381190636127c13c846e80bb09c4018400580ba167c01e8315225a001401f834680bb358c011803d0b3e158c15a8315225a05fc0d7842d0742017425c80a7010621a4414809d111d020e01184d1222628c4368824f0b5a15bc401403d807a04cc06184d306e6151429f85630212005c0f084d90b3e1524066839d0736020c0e28343203e0c3c1fc8d0f1a32344c63f8cd51926344423d80bb0181020e018871b010600fc1a1830f07f20832066cf3d0079030e2698095007b1524084859f1b3a075c2a2853f0ac6005c269837303c2136407d8fe90622344c6738ca918fe02c406183a1082600f468b40c386223fa420281c904e6030c0668fd919261a5c62640fb8046167c2b184d306e6078426c82b5045a08ac03d871b062a177c01f814901f600c41cd83a104b2201c40a87ef0e62205a084c4d30ac60dcc0f0854506ee072408583830211042e6e583e90ffe04da084cd9d0392030c16f8d7c818709cc06180cd02e103ae6dc81e91c5502a60119068814f0c0482c408f9172029c3f9808f116a02a488088b6815322cc01188c1086222fc04788b51d6a149c6fc88bc811f008c46088bf0a5202a43f9808f118102a645b8a4d1165029e88287f2811f008c45f84330a5204cc21e88b31162143c39780eb098206b43348efb1bc60bd488840878046029a030ccc519ce08bc61640598046223a019cd5d1e25008e02c8b450066008c73488f100b2238c299814f03fe42b41224059861600cc0118adb1146016473488f50c620bbc0a588c680b300cc7348adb023e035a019cadb006601640438567023e0182043c03300461bf45a28a450a32166c299814f0df612a455682f5049226ca02cc023006601640438e6900be0bec5f382fb044a39a402f82cb09d6221c10f40878dfa0c2c522406b844a0bec4438b3709d63d7202cc0a5006700cc01186fd0b4239a426490bd08ca047c1a3863102da01ac59180591352267c41089cd137e272c262833d044a13c404889d105f642bc1628c9918ea0dac36640598a32016404382bd024a0912043ce6902522bc40438aec80b31464734855f1472294c52f833d0a6e073c0938cc880672b6c02c808f00662ce4084811f015104262188ec681530bfc065408f8066008c04780a90a66166c856811f138613c441240a9823e0582047c03306fe145c1c8855b021e1bf4591811f019629c45818e3b1e5618da02cc03315b6008c18589c10dfa047c52a82bd15a900ce011830b0489008e05480230066156c1c9815b011e05ac2ce85190a662c8c37e86fb05ea01640ab824913c63a240b2867c80b31bf459180a9004600cc0ad808f0a2a016410f88eb025a231202cc0a90046056c0b586fb05ea1bf45918033011e16741c9842f02122374461852d04ba0164085416b811e09d40278032811f09d4047816b023e2a920b5c275021e05aa047c275011e05ae08f81fe825b0974096408f821e)))) (q (q (ReplayFast.packedGroup 6 0x18b433080ad0986043c076891701be0bd40dc40ed8d9616cc35f8d5d05fe445c6c68433216a246a063c0ad1682023c44f889103160a9c0828f28811702b45a0808b124e24ec06380ec8117043405680ff0986043c04580ad021a03fc08784c31af61b1435f86c90cc218b46ae85b101be0bd417f844f168210b43f08910821f247c49990a51e5235ea07fc899021a22440478321086203fc44b410d80b603b4448810580b6226402d8105021a10c444b410d968202b444b818b027104160568511168203fc04a808f031612e479b40ff886642d444a40ed9682227a02dc0ad1682016c493893b018f14446bd86c50c4a02fe7ab81cd007e02fa02dc0ad0986016c48f808b9652245c04589231c9a3a1401f8921111a129c35f891d1aba42d407f91168117031c6ec405b80b602b42618131168235ec36286bf0cc218b46ae80df05ea429418d82ff225a03b47268937099a149c6f6808b122103b67428db103ea00fc10b80cb039e32f206fc0ad0a22376406f89330e2a25f206fc0ad0a222cdc06f8fad012a42d41c684c70f8603b206fc9310e2a25d202dcb41063a0c6406c80ad16820a9c36286bf0cc2357406f8095216a131c076805b222e247c07fc433123503b6499892d125624bc74780ca81bf037c02d89331262244409c40df923e2cdc48e40d9924e0adc49d40bf930e073c49340ad828a003c0568b41038d02b606c823f0a52156412980ad04b23eb404a838d03e6131c05f810e815b036411f81c9015a1b446e78e8902ed02b600e8297206a0d24056820481b314e40f981c701b204c412981810772072406f830304b1037e15b825b0a562f8421891170da6189431680df0566043c7b4827c81b314dc12840c78a1e246202ec26f00b902ce4108877056e02ca001cd9d0005015620c805480eb13fc03a40a7827a029a010c2eb0041031629780c6817f114c0a640b384b6037a04ec0c520e5025e2488efa80c3018439e407384d20a6a030cf8303f1016618d8ec880530a3c073802900fe0e4402781610cc628bc4c388531605013613b81b3039e064a025c39302ad012611f81c300920624134825f0a5613440aa86d51b7204c4175863f025a44bc5078e4d0389012612f82b9025900de1bc805e806b24ec219892e804b2cf42a4801b8122006a00bc299019e0c040e0401183be021a001c0ed00060004002817d1955003611e805880170094094400380060c6c00080ed000a05f46744003800203b400185491a25000e07680031952339c0068c2d006a02c40868d19041e0d9400580611e7e11847de400b841e00d41b2810d0016027422580731a2e0e24626400d8096012466a824318fd002e388908c8007339c65480ed0002000c63f801701fe0124058800b006e0032005cc2d00c23314103800a800732a40008c2d17e602c428e80ed006e00440308017000631b405f82890a92344c086800b009a34440f190ce800702c413a81050006002a008c0ed1952000401b851d050e004400b800c806f083c68c40178a9234641b28d12801b0a4c6368105000230b4058800b049e0032008cbf3009a012c6888cd503c606fc7ea8481002d00360588275052631b401b8c7f020a30b428e8b9916622d2430485db01b202cc00885491a26025c1948d191a223e2466a8da7037e3f54867846b1b09002e01a8275013a16e4005800d0c0e31b40e88293198908f612b823d031a05c428e82090a6603e410a814f0b3e2ccc0894257885a409a11ec14f022608ec11b82b704b60c2409441698a4e05a20b1c04502c6086c35f8d5d1022086c35f8d5d086237b488b8df91071058e85a816284373b7c34d87f682c7058c36885ad1dbe21041a2882e82c73f9c6eb8df902b220e209cc1390aed057688288f482031b2c36c8d74804b1fdc11e821b0ff2058c402815d0a1e18d42b586bf0cee1b242d886c50cc207fc22983930aae011434e842f1e662fbc012836f02021fc47d9808e820309d40808fb5011d08f60b1814f1009086e0b184391009058e2c08162832304f478041638fea2014260856f0d7e35740c887f90a52058a0c8c1910a4e37e44004191898215bc35f8d5d02c5057607c8190811304f40ae82eb011106b628780a4832344143fd418b811e0bf417f889e830f208440d8ed11039035639282c101a9060617f81f280cf141c033808f0196013c1808b290e6207ca033c2fd05fe227c0e38927130e0adc398401982361d3c0c7821b00ce438426d838b098e192c6a88c611aa600646668cdf1a8208f4231898712f610cc218896b1afe25ca017c453005d02d621a80b481d3143c07483b2828313440a08b190d7e13742b6417b892e1b447a28df51ae9056e218843304210506113830709a2161a09ccdcf0b5a0de2007c2eb001d048e748824f1c8103f607e89e28207377406740fd8206230c72681e901fa290c2958135019d040e07e8a431092133446180fd1486056c29582ff213e143c10f40fda20a20fa078c551000a152a073c0e714ca28841318139035e240c866805e81cf141c07389d105d625e41348903049e06bc26180fd044210ec792805e81cf240c07886c70c2e039c48140f19af606ba073c979035e130c127904d04462bc41f582328177096c83e40ab815632244f48c8a815702ac6a483c31a8502ae4f48ed880773e0c12b40398072) (q (ReplayFast.packedGroup 6 0x19f407280e71c02285a072c6d51e1502a60ae88cd159e073c28a904d0c2a185c31286c71eae3c6c054404b898e00fc7d384da805300a443e863500961734072404b851e039c57d8a2915b2242c02589d881bb04c406e82e881cb4294820402980520802070c63510fa3ac206fc9d90402270405a89c881bb00ec25740db86e6093206cc15b047e06540c440d1872210c407040c7893a129412e82fb090a0b2a05dc195040902de05b829c816702fc06740978016441c27a84fd01e101660058059012e44140db405980ba025c02c89b111c235ec3638617012e01744ac805911c205d405d842080b302cc07e8059027a017404b82eb04d2426474a88e102ea423c17a822104d9016602e80972106017404b805913fd02ee1f589f680b3017404b80d10d9616cc05d824500b226c415b831f00ba025c8474059816603f402c812e8177017404b8aa1153602cc3d087a30d7e19dc5f7869d06da0dbc05d801584ca005205dc53100ba025c5508a9b085e124c10f40b380ba025c10f8edf0d7e364c4ff8e4f12b1025e00580c70da216b405980970176144434d88a0812f003c04b40d19dbe087a063c097017e13441808fa92162375c29482451bf227ea05dc56d016502de18080be812f03f417d809701fa02cc0808dfb222a1b0c3684097812e091405b84310016087c05d8df922022a5a05dc0b302d203f205bc0fd0b1602ca04bc0fd0166025c219858a812f02cc10f850f01fa14a42c486d1088a025c46c40b38292074c0b580b301fa434c08e84cd017502ce05b81d302d602cc88b842d0862029c0b640b38daa36e40bb816b0a56283c0598134817710cc0a58df9048902de0b2817702d60bfc2958fa50da618b471b8b09016707a4726814a815714d407840a983da10cc12f40999aba184408140839dbe017a03dc33d06f901c6099800a80db066c3b040378cf61b1476f803680bb441400540278336345a012c109018608148a38b0903d2122c07d4019817e002a001c023001e002c0019105004e00948b9847101ee05f400c40278016008c09881a31ea2000c00580230262068c0518e071cca3ef41c390351dc21f94042817d0006002c01181310346028c7038e651f7a0e1c81a8ee10fca021405f8565220a0ad406d817305aa034c12084b9004e40dc6a888f5119a2b3c28a81cf050a189c016c61713ed00a61478049024e080c118804b0505009e08b80d08047002c882830e8007000c2b28561061d000e2cf8003061d004e0d2800a8007077c26984d90b3e14fc2a48545000a009c011822b07061c6c2ef90211c9a00a416d82df05b2004c0d2800280530cbc819807b02fa02fc01480ab048a012433187010196392450940238a8a152429f84d3004e077c2cf824103c20dd41b8838100ba0754016811b0016068c16b802303ad00b629f848306e20dd402e859f0a9215140028053005a3fd403682e902fa0bd418a80ab017e00a4024886d09a218d45c840279e760f8c03882908027046c3a78e4d0a8a077c06e90210b3e14fc2a4800500260fe4013817d068e00a40728c731a72321404184331ed1004e08d874f1b3a39342a281df01ba40842cf853f0a92001409880bf03560e1c0148301004e05f41a3801280b304c4005405182760682022c1b3024e030409b8b39029100361ca90cb1f61002e0058051016e00340228099103a207c76f838f07de14a421986c50d7e03a43348d5d078e445c746400b80a202dc04c80a9001a011410d86c70d8a185c330800b00b2130c6b1803f066a07344fb880d2156203a02cc00d04361afc6ae86c50cc21b1c30b800b0c6a02cc58885290866379c24f84d1101a0e3c7998059023209e41194051816e014404c80a9001a011443488731dbe0fbc362866121560cd46b1888b1d5a217205bc051001a058c41e8051001a058c40c8099105202a415b82fd0246002a028c0f900a102ce05d800c80a300342cf9027085a053c10d86c50c4a02dc00580b300a2110405dc24510de1e1c42f40b3813202cc41940b78132061c00640998132003c05b884d001a02ec0b18842817702ec35f8d5d013214a408840bb801a026476f8840816f003c0ed409d899e0272044c089032102c66c98df304523c2432182f7056e363405d8f57063e02c405b8207025609542fa40978a5210cc04b8a748153003428783ac8133002c054800d008a0b1c7f484450da202640b180c70a1e433483f84e716d220c204cc00d10d2026441e40c7801a21a442f82fb086614ea054c2c703b5003611b80c70152044c10480df049205c41c780d9001a063206fc171018e037c1048237001b003417f823d008a2ce40c8821481bf08240548113018e08dc0c680d9072242d410a40d9801a14ac2ac86ad0da20362054c129007e003411b852b04763a14054813481b3003417f852b1f4a08ea063c23703b2098c006852b1ebe08ea054ce4d015102fe007805a81170bac0f74067886204e202dc0c7011602b45a082a70d8a1afc36586251aba16cc05f805b01fe037c493893b01b214447ab825b1b1a0fac03340df81be041459b80f308010416498891d14323632079c50f08620e440799117126e37e449740ff821e2602076c969014a361c4b840df87de02d402f40bf818e02b415386c50c4a02b45a080df124e24ec28880be81bf016c35f8d5d0d8a) (ReplayFast.packedGroup 6 0x4940678393001e02e46ca851301c100560058015056a04a405a80ff01be04cc003807d019e007c05c8e3b0c6e00bc070401f85d601cc07081cd003d005609480ff016a12fc22980df024a033c0708513071e365405c802b05d6005404480a7011a441a00ac0b905d609a4067838f01be040407e8103015200a400581311b1618fc06e8115045a001c897803107de393419280b70d4207ac315836f002a323a092c537025203fc05a80e10a26049405c825100150496070853701be157471d82630c6e002c092827b0151049606f83911dde049200fc05907de007a094c0ff014a037c12d80b5056e0c2406e4127a20e002a092cdf9016d01964ad80651489044e03a811480bb0a3408980b8808b0174022404180ba0102016c05d005901e602e8078806b017401a404980ba0122073c05d01cd048e02e816081af017406b407f80ba01fa027c05d009d047e02e82a2823b0174434411b80ba2cb208cc05d0315045e02e8966822b0174150411380ba0a62088c05d1739043e02e83f8821b0174223410b80ba414a082c05d159d040e02e828e8203017413f40ff80ba09da07ec05d04e503e602e8a0a81ef01744cd40f180ba296a076c05d12dd03ae02e89c681d3017418940e580ba285a070c05d0415037e02e81ec81bb01740e340cf80ba070a05cc05d038102de02e81bc816b01740d940a980ba06ba052c05d0325028e02e89a2813f017447c409d80ba29c204dc05d15b9021602e89da80ef0174581406d80ba2b12034c05d11dd00ce02e8a50804f0174558401980ba0c3c1fc8026801305f46a84007801200cc00c8077000e01a403686d10b5a399c0ff8e4d1d0a00fa036cddd011d01a618084d101361374036400780ba001c00480330032002c03b80691216441c21e84f509fa029c0528473034d01a602e8009003200cc03b909b00d229b46fc8ad9014a1b3c5144069810a2dbc04d852900d1026e32a8134810b0504465407780ee241c02e8aff060213440d6909e80ef017457f852b144901b674886c701d63932034cdf914a900660058007001200cc4be8019019e01a448f851d026637e488384230a1213f42398e4d1b4e03c45d6809e80d301744c086f71bf225a2019c00b00ba00cc4c080090166165444c4033800e00cc026d101001500ce02e800700660bd484d81b9001500ce02e84cf08aa00242ab80070016441c0528059071a143c2608dd51bb21b1c36287d30fa22b6448586171b7219848378223049e039411a82471c561a3c0dd8077201a0dec1b385cf076a02e42d4400980ba07ec0e48301001207f46eb86d51b72049c5078202801301740fd8e4d03d2049c09a852b0405001e02e8009058e426c003803303f607241338202806701740198aeb1bf2029402e898115fe143c76f86c700d2242a019c141009a1334019404d8282029453a8527006737e44be400980ba001c0048a6d213607940528edf0d7e37e4019400980ba001c005853704a20024485812711f6229c04784d70149002602e8007001614dc12880b3049e00240fd820104061344800400980ba001c005853704a202cc00489d9225628a2004c4c3049e088c26880b7001200fc0e689f708de3e64309400981c221f4295846f0196073c4c94007801601b40048007024e23cc05a88fa8013002c0368009028203b2004c1dd001207242948b2b044e1b446bb8df30405001e03680b309a202dc0038231159a130c29481ad1d61001e03680b3016e021402e80df000e01346bd400783ba0024294839322461b446e78006810b01b405b80b3014a01b40268f25001e0792026c4d10d8e1afc30b8db91aba38ac12381e91c9a02140ee80090099021612782230986117a036c05d03f62bac052890b09863c94363861700da29b405f8223049e27dc0e6803f15f6013c848826905d60bd421d406d80ba02940fd8ad9084a28a2034cdb902a20272026cb2503f900ee78d8dbd1bed005e1f6805d1f06002c00b843d220e04cc02c838d0a120cb42018b3d1ac604540d290e905ea026c0518085165a012404a81471b1602b425c81e7039607a40fc9035069200ec13b804d067a098201dc52909a23e9436a86d31b7219a41258dbf044610cc0934017807605f402c80291f0601745d68045002e01b41a380a9067a3424678831d00d232ca036c05d1ac600fc732832d1f222cf429e806d0ec20d3c1878c04808b049402282fb036502a61418277021601ac08f4075816e002a028ce4d16a6260a020c1b3049e071a014c00b005215940989091017e010406e84f709fe01d401d82bf02fa0a2c59e90708083150c29e80292122159415f817d167a150c29e81310aca05cc7a880508053159400780590052358c01f8f8306560102014c00b001e02fc5a08029001602fc5a082f5015200b6016805901d2023c06581cf01f22642074c059017e03fc12d80f703fe08e422980fd01d222a409c88f881fb039c07e813681ff016405f80f901ce061407ec52b012503e60748139169e271a07bc0bf056e073c07980e9023d03ce288812281d30124164804c805b016405f802d01d2039430986170cee191436380f3056e3b6a079c0590d360124744818481d301640ff80e901e622b40c188a5016a228a079c2391ead03a631186250cee1b1473380491d1204da072c4c513ed00b604784c5005a))) (q (ReplayFast.packedGroup 6 0x3c10980030026004408940138862089410e8219000212246e88df9109202bc29380d10a2e3c1405e80468023002c00091010022004c0018007008600046fc89cd0a4e133453a805e8027000c003801100860bec000851102f6125c12e86d12086375c2c180571bf223fa008c00f000e000c00f899f000237e44248059000601d45ba400f80164404000400983d207ac726817e8003002402c8003000e3c6c35f8d5d000210cc03a8de6800300240018007003e002400080591e361afc6ae8116801301640008003000e002410880cd00ea2ce2004c0590002000c003800f0012017a007c0030002001c0ad817d00b20fbc005800f002e352403a8d831a6a06c40cb819d033e326c644869718b5003e0018007001301d4164400180b2003c00484c100023c6c35f8d5d000601941408012801f002c00484c10002000c05f84011e6a004c6ee8a00801300040668009001e022c044400f8006001c2198001015e0424131813f040900260048003000e10cc0008037015d00260018001001602fc002c0c101860ae4084400180e2002c00880090002049c00784fd09ea10f40028edf0d7e00542b180ab1f0604ec0c7811a802b000c003886d053a006404c80930069001600280171f2900260058373027a049c868841301ea049c00180bf09a2001c0008005001e016427e84f50022158c2a881e10972005c2878008801f003c093401396da001a004c7011622032c004808e8023049c28e8001000a158c27e8f9502762cf4201800b004204cc21e811a801f358c1cd83428007002c0018015000e003c2878edf0d8a198400980e521560cd46b180110195004e00a800f0a1e000c009801d00b6008c07582b71bca027a011c2fd002a001c76f86c50cc2143c1c790ab0a620cd46b1802304b6004404240238c5a00542ab86af0e3e0444042906d1c99007600a80071dbe1b1431286610d7e143c2ab810d003a10941c790ab0146283419a8d63013900766c9801501d603c47ab82f720fe3aac80181cd016200fc027809a802700540078edf0a1e000c009801d01e20324076401d802a362c134909105d603b404f822105ea130c0404013800200540038edf0d8a198428784251e6642ac06983351ac6004c09882eb0056018c01e80d48027001c00a8edf0d8a198428790ab066a358c04e80119d1e0162007c0f9001e0054008869b00d1004600a80110a1a01b4009803e80231afc6c980f90022004e0e680690d7e364c363861701f2005426189f71c7602ca008c01500d238ec0198737017e0ad46f2400f80260052001c01500020134073800b0886000c1f685490122003c07c8011002701e403f815f0ada20ac01f40118002005402680e70016110c00183ed0a92024400780f90a6e0944019810b04c60074034400f9bf200542ab850f1dbe0e443628661075e0ecc19a80d31ac6003c0658077054a3bbc3428122801f005487d805880030004005400994021e1c4c74001801200bc08780090046003c0088167000100460048373228610f4099800702862e3c009400f801201c400484230015002600880070012007c0048011001e2e3402f8edf0d7e35746eb8027206a14d419481b500b205f46a0833d14be0d14065402782b2287200ec4591f39004600880010122009a008c00f0022154a007c00b0012000417582c70166003c02586350ade1b1c30b801d02320bf41278223019639d407b401d8096039c16380b300020bac02780d70246032c15b80f2801f0b1c059800700120c04268806701061afc6ae8fa91bae003c00dcdf91439003e00e81168013006c0188015000e002c007802902b60022014c3ed000e05f401c400f80b2002c0078031000e110c00a811300760b24014401b801600b4020800f0062001c00a801b086200a60c28271010e005401480ac8037006c6a6402d805a003c0188015000e0624108825f17c20332020c02d001e00c400384430077005402480d9045d00de05d80c2805b01640188007002a044c164800f030a00b410989ed00bd00b60188007002a044c00784330772012c016400f801e006c0bc400f801e00c401b81df0aa500de00a8007002e017c05780c100d60162018c007002a0dcc0059143220e10f427e802f010e008c02e8d3d0866033400b81f68047008c017d10709fa13d421e813308460dcc8a181f1012a06e4053815302de131c738810700a2015403087e480530ae409b401f80ea019a001c04d02fa000c6fc8537002a35fc07380591f46014c2608d63172e01fc091804f0ae60e4403b86c5054a032a001c0070052000c85d8373086e450c85a80db0ea203a468b8ca90896344a001c059005214dc00f802f085a002c0779037053e0e1c2a88003035100be0148537003e0054017805f006e00ec31284df09d600c403f815f007e146c0e68def0aa100c616180e302420472017c0e71da20052014c097004f016407380070052005481483351ac600bc013806d085e1da2017c36909823b4403d81048053005432c865b0cee1b1c6ea811e803f01bc0c7800a802b00a429b80b501be007c05c8e3b0c7236e400a851b01ba11cc50780b68053005401f80df003e02e408080fd019e038406e8e85018a393405b401f802a00fc05a80df01ba010474282231c9a02dc317800f0149005609480b501fe114c06f80150152) (q (ReplayFast.packedGroup 3 0x14ac0048134800b001c0018001001a003c00880bf0a6e09440098137011e12840024013800e000c000800d001e004405f853704a20ae4138843122261b4c31680170049004603a8002801b0004008810f001a001c009800300ce00040098df90006005446489e70d36187c0ac4015868a28742ca808e80270004008800d00b201746fc8003000e01140098b3906d202bc6b380fa8027084c1388e3f0419003628e8537052a35f421b827b04d602841aa800c8023000c00982fb0026003c0088001000637e400a8185041a2d3412c40158006001c00a80c3002f2ce402c4015800e000c21880bb018e0342009c0070022) (ReplayFast.packedGroup 1 0x6003400580bf09a20004003800f000a007c008805f1dbe1afc6ae8dd71f52006a002c00b0002003429b800304a202fc00281990306))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok22357 : (runProg 6 (evenMask 217) (s22357,get4 s22357 0) p22357).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit112466.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1_H3_R1.H2 := by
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
  have Z144 := (m.upC 3 0 [2, 7] (by decide))
  have Z145 := (m.upC 3 0 [2, 11] (by decide))
  have Z147 := (m.upC 3 0 [2, 35] (by decide))
  have Z152 := (m.upC 3 0 [7, 11] (by decide))
  have Z154 := (m.upC 3 0 [7, 35] (by decide))
  have Z156 := (m.upC 3 0 [11, 35] (by decide))
  have Z158 := (m.lowC 3 0 [2, 1, 7, 11, 19, 35] (by decide))
  have Z159 := (m.upC 3 1 [2, 1] (by decide))
  have Z161 := (m.upC 3 1 [2, 11] (by decide))
  have Z162 := (m.upC 3 1 [2, 19] (by decide))
  have Z165 := (m.upC 3 1 [1, 11] (by decide))
  have Z166 := (m.upC 3 1 [1, 19] (by decide))
  have Z171 := (m.upC 3 1 [11, 19] (by decide))
  have Z174 := (m.lowC 3 1 [2, 1, 7, 11, 19, 35] (by decide))
  have Z176 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z180 := (m.upC 4 0 [5, 0, 12] (by decide))
  have Z181 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z182 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z186 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z193 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z202 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z206 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z207 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z208 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z212 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z213 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z214 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z219 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z225 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z228 := (m.sepC 5 (by decide))
  have Z244 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z249 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z250 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z277 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z281 := (m.sepC 6 (by decide))
  have Z303 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z304 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z306 := (m.lowC 6 0 [7, 2, 14, 22, 38] (by decide))
  have Z322 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z328 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z335 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z339 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z345 := (m.upC 7 0 [5, 3, 15] (by decide))
  have Z346 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z351 := (m.upC 7 0 [3, 15, 23] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z395 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z404 := (m.upC 8 0 [12, 0, 24] (by decide))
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
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z464 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z466 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z478 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z526 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z532 := (m.upC 10 1 [8, 14, 42] (by decide))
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
  have Z638 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z639 := (m.upC 12 1 [14, 4, 28] (by decide))
  have Z640 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z641 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z682 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z684 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z685 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z686 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z687 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z688 := (m.upC 13 1 [12, 29, 45] (by decide))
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
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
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
  have Z746 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z747 := (m.upC 14 1 [12, 30, 46] (by decide))
  have Z748 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z749 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z750 := (m.upC 14 1 [10, 30, 46] (by decide))
  have Z751 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z752 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z753 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z754 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z755 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z756 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z757 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z778 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z833 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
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
  have Z892 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z894 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z905 := (m.upC 17 1 [19, 25, 49] (by decide))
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
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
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
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1010 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1013 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1043 := (m.upC 20 0 [28, 4, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1095 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1134 := (m.upC 22 0 [23, 18, 30] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1139 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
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
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1309 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1330 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1346 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1347 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1348 := (m.upC 26 0 [27, 30, 58] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1359 := (m.upC 26 0 [30, 18, 58] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1396 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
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
  have Z1474 := (m.upC 28 1 [29, 30, 24] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1611 := (m.upC 31 0 [30, 27, 23] (by decide))
  have Z1612 := (m.upC 31 0 [30, 27, 15] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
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
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1802 := (m.upC 34 1 [32, 38, 42] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1827 := (m.upC 35 0 [34, 43, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1833 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1838 := (m.upC 35 0 [43, 51, 3] (by decide))
  have Z1877 := (m.upC 36 0 [37, 32, 52] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1881 := (m.upC 36 0 [37, 52, 4] (by decide))
  have Z1888 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1891 := (m.upC 36 0 [44, 52, 4] (by decide))
  have Z1909 := (m.upC 36 1 [38, 32, 52] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1913 := (m.upC 36 1 [38, 52, 4] (by decide))
  have Z1914 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1917 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2008 := (m.upC 38 1 [39, 34, 46] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2012 := (m.upC 38 1 [39, 46, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2062 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2066 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2123 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2138 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2140 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2150 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2152 := (m.upC 41 0 [43, 57, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2197 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2216 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2221 := (m.upC 42 1 [43, 46, 58] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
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
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2244 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2255 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2322 := (m.upC 44 1 [45, 46, 40] (by decide))
  have Z2325 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2328 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2384 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2395 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2438 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2440 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2441 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2442 := (m.upC 46 1 [44, 38, 14] (by decide))
  have Z2443 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2444 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2445 := (m.upC 46 1 [42, 38, 14] (by decide))
  have Z2446 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2447 := (m.upC 46 1 [38, 62, 14] (by decide))
  have Z2450 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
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
  have Z2605 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2609 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2610 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2622 := (m.upC 50 0 [51, 58, 18] (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2639 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2659 := (m.upC 50 1 [58, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2662 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2691 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2692 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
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
  have Z2738 := (m.upC 52 1 [53, 48] (by decide))
  have Z2739 := (m.upC 52 1 [53, 60] (by decide))
  have Z2740 := (m.upC 52 1 [53, 36] (by decide))
  have Z2741 := (m.upC 52 1 [53, 20] (by decide))
  have Z2747 := (m.upC 52 1 [48, 36] (by decide))
  have Z2748 := (m.upC 52 1 [48, 20] (by decide))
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
  have Z2784 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2819 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2835 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2905 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2914 := (m.upC 56 0 [57, 58] (by decide))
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
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3084 := (m.upC 59 1 [58, 63, 43] (by decide))
  have Z3085 := (m.upC 59 1 [58, 63, 27] (by decide))
  have Z3088 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3090 := (m.upC 59 1 [57, 63, 43] (by decide))
  have Z3091 := (m.upC 59 1 [57, 63, 27] (by decide))
  have Z3094 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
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
  have Z3158 := (m.sepC 61 (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3228 := (m.upC 62 0 [58, 54, 46] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3256 := (m.upC 62 1 [58, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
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
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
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
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3477 := (m.bitC 16 0 (by decide))
  have Z3481 := (m.bitC 16 2 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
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
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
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
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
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
  have Z3935 := (m.poolC true [41] [1, 2] 1 0 (by decide))
  have Z4052 := (m.poolC true [14, 21] [2] 0 1 (by decide))
  have Z4056 := (m.poolC true [14, 22] [2] 0 1 (by decide))
  have Z4060 := (m.poolC true [14, 25] [2] 0 1 (by decide))
  have Z4064 := (m.poolC true [14, 26] [2] 0 1 (by decide))
  have Z4068 := (m.poolC true [14, 28] [2] 0 1 (by decide))
  have Z4076 := (m.poolC true [14, 37] [2] 0 1 (by decide))
  have Z4084 := (m.poolC true [14, 41] [2] 0 1 (by decide))
  have Z4088 := (m.poolC true [14, 42] [2] 0 1 (by decide))
  have Z4092 := (m.poolC true [14, 44] [2] 0 1 (by decide))
  have Z4096 := (m.poolC true [14, 47] [2] 0 1 (by decide))
  have Z4098 := (m.poolC true [14, 49] [1] 1 0 (by decide))
  have Z4100 := (m.poolC true [14, 49] [2] 0 1 (by decide))
  have Z4104 := (m.poolC true [14, 50] [2] 0 1 (by decide))
  have Z4116 := (m.poolC true [14, 61] [2] 0 1 (by decide))
  have Z4118 := (m.poolC true [14, 62] [1] 1 0 (by decide))
  have Z4120 := (m.poolC true [14, 62] [2] 0 1 (by decide))
  have Z4122 := (m.poolC true [21, 22] [1] 1 0 (by decide))
  have Z4124 := (m.poolC true [21, 22] [2] 0 1 (by decide))
  have Z4126 := (m.poolC true [21, 25] [1] 1 0 (by decide))
  have Z4134 := (m.poolC true [21, 28] [1] 1 0 (by decide))
  have Z4136 := (m.poolC true [21, 28] [2] 0 1 (by decide))
  have Z4142 := (m.poolC true [21, 37] [1] 1 0 (by decide))
  have Z4150 := (m.poolC true [21, 41] [1] 1 0 (by decide))
  have Z4152 := (m.poolC true [21, 41] [2] 0 1 (by decide))
  have Z4158 := (m.poolC true [21, 44] [1] 1 0 (by decide))
  have Z4160 := (m.poolC true [21, 44] [2] 0 1 (by decide))
  have Z4163 := (m.poolC true [21, 47] [2] 0 0 (by decide))
  have Z4164 := (m.poolC true [21, 47] [2] 0 1 (by decide))
  have Z4166 := (m.poolC true [21, 49] [1] 1 0 (by decide))
  have Z4168 := (m.poolC true [21, 49] [2] 0 1 (by decide))
  have Z4170 := (m.poolC true [21, 50] [1] 1 0 (by decide))
  have Z4182 := (m.poolC true [21, 61] [1] 1 0 (by decide))
  have Z4184 := (m.poolC true [21, 61] [2] 0 1 (by decide))
  have Z4186 := (m.poolC true [21, 62] [1] 1 0 (by decide))
  have Z4190 := (m.poolC true [22, 25] [1] 1 0 (by decide))
  have Z4192 := (m.poolC true [22, 25] [2] 0 1 (by decide))
  have Z4194 := (m.poolC true [22, 26] [1] 1 0 (by decide))
  have Z4196 := (m.poolC true [22, 26] [2] 0 1 (by decide))
  have Z4198 := (m.poolC true [22, 28] [1] 1 0 (by decide))
  have Z4200 := (m.poolC true [22, 28] [2] 0 1 (by decide))
  have Z4206 := (m.poolC true [22, 37] [1] 1 0 (by decide))
  have Z4214 := (m.poolC true [22, 41] [1] 1 0 (by decide))
  have Z4218 := (m.poolC true [22, 42] [1] 1 0 (by decide))
  have Z4224 := (m.poolC true [22, 44] [2] 0 1 (by decide))
  have Z4228 := (m.poolC true [22, 47] [2] 0 1 (by decide))
  have Z4230 := (m.poolC true [22, 49] [1] 1 0 (by decide))
  have Z4232 := (m.poolC true [22, 49] [2] 0 1 (by decide))
  have Z4234 := (m.poolC true [22, 50] [1] 1 0 (by decide))
  have Z4246 := (m.poolC true [22, 61] [1] 1 0 (by decide))
  have Z4248 := (m.poolC true [22, 61] [2] 0 1 (by decide))
  have Z4250 := (m.poolC true [22, 62] [1] 1 0 (by decide))
  have Z4252 := (m.poolC true [22, 62] [2] 0 1 (by decide))
  have Z4256 := (m.poolC true [25, 26] [2] 0 1 (by decide))
  have Z4274 := (m.poolC true [25, 41] [1] 1 0 (by decide))
  have Z4275 := (m.poolC true [25, 41] [2] 0 0 (by decide))
  have Z4284 := (m.poolC true [25, 44] [2] 0 1 (by decide))
  have Z4288 := (m.poolC true [25, 47] [2] 0 1 (by decide))
  have Z4290 := (m.poolC true [25, 49] [1] 1 0 (by decide))
  have Z4291 := (m.poolC true [25, 49] [2] 0 0 (by decide))
  have Z4292 := (m.poolC true [25, 49] [2] 0 1 (by decide))
  have Z4296 := (m.poolC true [25, 50] [2] 0 1 (by decide))
  have Z4308 := (m.poolC true [25, 61] [2] 0 1 (by decide))
  have Z4310 := (m.poolC true [25, 62] [1] 1 0 (by decide))
  have Z4316 := (m.poolC true [26, 28] [2] 0 1 (by decide))
  have Z4322 := (m.poolC true [26, 37] [1] 1 0 (by decide))
  have Z4324 := (m.poolC true [26, 37] [2] 0 1 (by decide))
  have Z4330 := (m.poolC true [26, 41] [1] 1 0 (by decide))
  have Z4332 := (m.poolC true [26, 41] [2] 0 1 (by decide))
  have Z4340 := (m.poolC true [26, 44] [2] 0 1 (by decide))
  have Z4344 := (m.poolC true [26, 47] [2] 0 1 (by decide))
  have Z4346 := (m.poolC true [26, 49] [1] 1 0 (by decide))
  have Z4350 := (m.poolC true [26, 50] [1] 1 0 (by decide))
  have Z4352 := (m.poolC true [26, 50] [2] 0 1 (by decide))
  have Z4362 := (m.poolC true [26, 61] [1] 1 0 (by decide))
  have Z4364 := (m.poolC true [26, 61] [2] 0 1 (by decide))
  have Z4366 := (m.poolC true [26, 62] [1] 1 0 (by decide))
  have Z4368 := (m.poolC true [26, 62] [2] 0 1 (by decide))
  have Z4373 := (m.poolC true [28, 37] [1] 0 0 (by decide))
  have Z4375 := (m.poolC true [28, 37] [2] 0 0 (by decide))
  have Z4376 := (m.poolC true [28, 37] [2] 0 1 (by decide))
  have Z4382 := (m.poolC true [28, 41] [1] 1 0 (by decide))
  have Z4384 := (m.poolC true [28, 41] [2] 0 1 (by decide))
  have Z4388 := (m.poolC true [28, 42] [2] 0 1 (by decide))
  have Z4392 := (m.poolC true [28, 44] [2] 0 1 (by decide))
  have Z4396 := (m.poolC true [28, 47] [2] 0 1 (by decide))
  have Z4398 := (m.poolC true [28, 49] [1] 1 0 (by decide))
  have Z4413 := (m.poolC true [28, 61] [1] 0 0 (by decide))
  have Z4414 := (m.poolC true [28, 61] [1] 1 0 (by decide))
  have Z4415 := (m.poolC true [28, 61] [2] 0 0 (by decide))
  have Z4416 := (m.poolC true [28, 61] [2] 0 1 (by decide))
  have Z4418 := (m.poolC true [28, 62] [1] 1 0 (by decide))
  have Z4420 := (m.poolC true [28, 62] [2] 0 1 (by decide))
  have Z4474 := (m.poolC true [37, 41] [1] 1 0 (by decide))
  have Z4476 := (m.poolC true [37, 41] [2] 0 1 (by decide))
  have Z4480 := (m.poolC true [37, 42] [2] 0 1 (by decide))
  have Z4488 := (m.poolC true [37, 47] [2] 0 1 (by decide))
  have Z4490 := (m.poolC true [37, 49] [1] 1 0 (by decide))
  have Z4508 := (m.poolC true [37, 61] [2] 0 1 (by decide))
  have Z4509 := (m.poolC true [37, 62] [1] 0 0 (by decide))
  have Z4511 := (m.poolC true [37, 62] [2] 0 0 (by decide))
  have Z4512 := (m.poolC true [37, 62] [2] 0 1 (by decide))
  have Z4556 := (m.poolC true [41, 42] [2] 0 1 (by decide))
  have Z4560 := (m.poolC true [41, 44] [2] 0 1 (by decide))
  have Z4564 := (m.poolC true [41, 47] [2] 0 1 (by decide))
  have Z4566 := (m.poolC true [41, 49] [1] 1 0 (by decide))
  have Z4567 := (m.poolC true [41, 49] [2] 0 0 (by decide))
  have Z4572 := (m.poolC true [41, 50] [2] 0 1 (by decide))
  have Z4584 := (m.poolC true [41, 61] [2] 0 1 (by decide))
  have Z4588 := (m.poolC true [41, 62] [2] 0 1 (by decide))
  have Z4592 := (m.poolC true [42, 44] [2] 0 1 (by decide))
  have Z4596 := (m.poolC true [42, 47] [2] 0 1 (by decide))
  have Z4600 := (m.poolC true [42, 49] [2] 0 1 (by decide))
  have Z4616 := (m.poolC true [42, 61] [2] 0 1 (by decide))
  have Z4620 := (m.poolC true [42, 62] [2] 0 1 (by decide))
  have Z4624 := (m.poolC true [44, 47] [2] 0 1 (by decide))
  have Z4626 := (m.poolC true [44, 49] [1] 1 0 (by decide))
  have Z4632 := (m.poolC true [44, 50] [2] 0 1 (by decide))
  have Z4644 := (m.poolC true [44, 61] [2] 0 1 (by decide))
  have Z4648 := (m.poolC true [44, 62] [2] 0 1 (by decide))
  have Z4652 := (m.poolC true [47, 49] [2] 0 1 (by decide))
  have Z4656 := (m.poolC true [47, 50] [2] 0 1 (by decide))
  have Z4668 := (m.poolC true [47, 61] [2] 0 1 (by decide))
  have Z4669 := (m.poolC true [47, 62] [1] 0 0 (by decide))
  have Z4671 := (m.poolC true [47, 62] [2] 0 0 (by decide))
  have Z4672 := (m.poolC true [47, 62] [2] 0 1 (by decide))
  have Z4674 := (m.poolC true [49, 50] [1] 1 0 (by decide))
  have Z4686 := (m.poolC true [49, 61] [1] 1 0 (by decide))
  have Z4690 := (m.poolC true [49, 62] [1] 1 0 (by decide))
  have Z4691 := (m.poolC true [49, 62] [2] 0 0 (by decide))
  have Z4692 := (m.poolC true [49, 62] [2] 0 1 (by decide))
  have Z4702 := (m.poolC true [50, 61] [1] 1 0 (by decide))
  have Z4704 := (m.poolC true [50, 61] [2] 0 1 (by decide))
  have Z4706 := (m.poolC true [50, 62] [1] 1 0 (by decide))
  have Z4708 := (m.poolC true [50, 62] [2] 0 1 (by decide))
  have Z4729 := (m.poolC true [61, 62] [1] 0 0 (by decide))
  have Z4731 := (m.poolC true [61, 62] [2] 0 0 (by decide))
  have Z4732 := (m.poolC true [61, 62] [2] 0 1 (by decide))
  have Z4904 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [14, 21, 25] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [14, 21, 26] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [14, 21, 41] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [14, 21, 42] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [14, 21, 44] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [14, 21, 49] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [14, 21, 50] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [14, 22, 25] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [14, 22, 26] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [14, 22, 28] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [14, 22, 41] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [14, 22, 42] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [14, 22, 44] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [14, 22, 49] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [14, 25, 37] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [14, 25, 41] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [14, 25, 42] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [14, 25, 44] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [14, 25, 49] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [14, 25, 61] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [14, 25, 62] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [14, 26, 28] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [14, 26, 37] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [14, 26, 41] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [14, 26, 42] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [14, 26, 44] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [14, 26, 49] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [14, 26, 50] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [14, 26, 61] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [14, 28, 37] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [14, 28, 41] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [14, 28, 42] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [14, 28, 44] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [14, 28, 47] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [14, 28, 50] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [14, 28, 61] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [14, 28, 62] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [14, 37, 41] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [14, 37, 42] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [14, 37, 44] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [14, 37, 47] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [14, 37, 49] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [14, 37, 50] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [14, 41, 42] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [14, 41, 44] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [14, 41, 47] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [14, 41, 50] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [14, 41, 62] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [14, 42, 44] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [14, 42, 47] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [14, 42, 49] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [14, 42, 61] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [14, 42, 62] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [14, 44, 47] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [14, 44, 49] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [14, 44, 50] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [14, 44, 61] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [14, 44, 62] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [14, 47, 49] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [14, 47, 50] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [14, 49, 50] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [14, 49, 61] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [14, 49, 62] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [14, 50, 61] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [21, 22, 28] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [21, 22, 42] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [21, 22, 44] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [21, 22, 49] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [21, 26, 50] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [21, 28, 42] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [21, 28, 50] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [21, 37, 50] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [21, 41, 50] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [21, 42, 49] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [21, 44, 49] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [21, 44, 50] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [21, 44, 61] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [21, 47, 50] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [21, 49, 50] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [21, 49, 61] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [21, 50, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [22, 25, 26] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [22, 25, 41] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [22, 25, 42] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [22, 25, 44] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [22, 25, 49] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [22, 25, 50] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [22, 25, 62] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [22, 26, 28] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [22, 26, 37] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [22, 26, 44] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [22, 26, 49] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [22, 26, 50] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [22, 28, 37] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [22, 28, 41] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [22, 28, 42] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [22, 28, 44] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [22, 28, 47] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [22, 28, 49] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [22, 28, 50] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [22, 28, 62] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [22, 37, 41] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [22, 37, 42] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [22, 37, 49] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [22, 37, 62] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [22, 41, 42] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [22, 41, 44] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [22, 41, 49] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [22, 41, 62] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [22, 42, 44] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [22, 42, 49] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [22, 42, 61] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [22, 42, 62] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [22, 44, 47] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [22, 44, 49] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [22, 44, 50] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [22, 44, 61] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [22, 44, 62] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [22, 47, 49] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [22, 47, 50] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [22, 49, 50] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [22, 49, 61] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [22, 49, 62] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [22, 50, 61] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [22, 50, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [25, 26, 50] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [25, 37, 50] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [25, 42, 49] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 61] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [25, 44, 49] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [25, 44, 50] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 61] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [25, 47, 50] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 61] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [26, 28, 50] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 61] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [26, 37, 49] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [26, 37, 50] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [26, 41, 44] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 61] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [26, 42, 49] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 61] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [26, 44, 50] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 61] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [26, 47, 50] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 61] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [28, 37, 42] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [28, 37, 49] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [28, 37, 50] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [28, 41, 42] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [28, 41, 50] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 61] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [28, 42, 50] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 61] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [28, 44, 49] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [28, 44, 50] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 61] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [28, 47, 50] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 61] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 61] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [28, 50, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 61, 62] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [37, 41, 49] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [37, 41, 50] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [37, 42, 44] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [37, 42, 49] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [37, 42, 50] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [37, 42, 61] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [37, 44, 49] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [37, 44, 50] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [37, 44, 61] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [37, 47, 50] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [37, 49, 62] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [37, 50, 61] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 61] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [41, 44, 49] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [41, 44, 50] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 61] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [41, 44, 62] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [41, 49, 50] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [41, 49, 62] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 61] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [41, 50, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 61] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [42, 49, 62] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 61] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [42, 50, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 61] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [44, 49, 50] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 61] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 61] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 61, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 61] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 61] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 61, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 61, 62] [] 0 0 (by decide))
  have Z5903 := (m.poolC false [18] [48, 60] 1 0 (by decide))
  have Z5915 := (m.poolC false [29] [48, 60] 1 0 (by decide))
  have Z5935 := (m.poolC false [43] [48, 60] 1 0 (by decide))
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
  have Z6010 := (m.poolC false [5, 43] [48] 1 0 (by decide))
  have Z6014 := (m.poolC false [5, 45] [48] 1 0 (by decide))
  have Z6018 := (m.poolC false [5, 46] [48] 1 0 (by decide))
  have Z6022 := (m.poolC false [5, 51] [48] 1 0 (by decide))
  have Z6030 := (m.poolC false [6, 9] [48] 1 0 (by decide))
  have Z6034 := (m.poolC false [6, 10] [48] 1 0 (by decide))
  have Z6042 := (m.poolC false [6, 15] [48] 1 0 (by decide))
  have Z6046 := (m.poolC false [6, 17] [48] 1 0 (by decide))
  have Z6050 := (m.poolC false [6, 18] [48] 1 0 (by decide))
  have Z6054 := (m.poolC false [6, 23] [48] 1 0 (by decide))
  have Z6058 := (m.poolC false [6, 27] [48] 1 0 (by decide))
  have Z6062 := (m.poolC false [6, 29] [48] 1 0 (by decide))
  have Z6066 := (m.poolC false [6, 30] [48] 1 0 (by decide))
  have Z6070 := (m.poolC false [6, 33] [48] 1 0 (by decide))
  have Z6074 := (m.poolC false [6, 34] [48] 1 0 (by decide))
  have Z6086 := (m.poolC false [6, 45] [48] 1 0 (by decide))
  have Z6094 := (m.poolC false [6, 51] [48] 1 0 (by decide))
  have Z6098 := (m.poolC false [6, 63] [48] 1 0 (by decide))
  have Z6100 := (m.poolC false [6, 63] [60] 0 1 (by decide))
  have Z6110 := (m.poolC false [9, 15] [48] 1 0 (by decide))
  have Z6114 := (m.poolC false [9, 17] [48] 1 0 (by decide))
  have Z6118 := (m.poolC false [9, 18] [48] 1 0 (by decide))
  have Z6122 := (m.poolC false [9, 23] [48] 1 0 (by decide))
  have Z6130 := (m.poolC false [9, 29] [48] 1 0 (by decide))
  have Z6134 := (m.poolC false [9, 30] [48] 1 0 (by decide))
  have Z6138 := (m.poolC false [9, 33] [48] 1 0 (by decide))
  have Z6150 := (m.poolC false [9, 43] [48] 1 0 (by decide))
  have Z6154 := (m.poolC false [9, 45] [48] 1 0 (by decide))
  have Z6162 := (m.poolC false [9, 51] [48] 1 0 (by decide))
  have Z6170 := (m.poolC false [10, 12] [48] 1 0 (by decide))
  have Z6174 := (m.poolC false [10, 15] [48] 1 0 (by decide))
  have Z6182 := (m.poolC false [10, 18] [48] 1 0 (by decide))
  have Z6186 := (m.poolC false [10, 23] [48] 1 0 (by decide))
  have Z6194 := (m.poolC false [10, 29] [48] 1 0 (by decide))
  have Z6202 := (m.poolC false [10, 33] [48] 1 0 (by decide))
  have Z6206 := (m.poolC false [10, 34] [48] 1 0 (by decide))
  have Z6214 := (m.poolC false [10, 43] [48] 1 0 (by decide))
  have Z6218 := (m.poolC false [10, 45] [48] 1 0 (by decide))
  have Z6226 := (m.poolC false [10, 51] [48] 1 0 (by decide))
  have Z6238 := (m.poolC false [12, 17] [48] 1 0 (by decide))
  have Z6242 := (m.poolC false [12, 18] [48] 1 0 (by decide))
  have Z6258 := (m.poolC false [12, 30] [48] 1 0 (by decide))
  have Z6262 := (m.poolC false [12, 33] [48] 1 0 (by decide))
  have Z6266 := (m.poolC false [12, 34] [48] 1 0 (by decide))
  have Z6278 := (m.poolC false [12, 45] [48] 1 0 (by decide))
  have Z6286 := (m.poolC false [12, 51] [48] 1 0 (by decide))
  have Z6294 := (m.poolC false [15, 17] [48] 1 0 (by decide))
  have Z6298 := (m.poolC false [15, 18] [48] 1 0 (by decide))
  have Z6302 := (m.poolC false [15, 23] [48] 1 0 (by decide))
  have Z6310 := (m.poolC false [15, 29] [48] 1 0 (by decide))
  have Z6318 := (m.poolC false [15, 33] [48] 1 0 (by decide))
  have Z6322 := (m.poolC false [15, 34] [48] 1 0 (by decide))
  have Z6330 := (m.poolC false [15, 43] [48] 1 0 (by decide))
  have Z6334 := (m.poolC false [15, 45] [48] 1 0 (by decide))
  have Z6338 := (m.poolC false [15, 46] [48] 1 0 (by decide))
  have Z6342 := (m.poolC false [15, 51] [48] 1 0 (by decide))
  have Z6346 := (m.poolC false [15, 63] [48] 1 0 (by decide))
  have Z6350 := (m.poolC false [17, 18] [48] 1 0 (by decide))
  have Z6354 := (m.poolC false [17, 23] [48] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 27] [48] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 29] [48] 1 0 (by decide))
  have Z6366 := (m.poolC false [17, 30] [48] 1 0 (by decide))
  have Z6370 := (m.poolC false [17, 33] [48] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 34] [48] 1 0 (by decide))
  have Z6382 := (m.poolC false [17, 43] [48] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 45] [48] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 51] [48] 1 0 (by decide))
  have Z6398 := (m.poolC false [17, 63] [48] 1 0 (by decide))
  have Z6402 := (m.poolC false [18, 23] [48] 1 0 (by decide))
  have Z6406 := (m.poolC false [18, 27] [48] 1 0 (by decide))
  have Z6410 := (m.poolC false [18, 29] [48] 1 0 (by decide))
  have Z6414 := (m.poolC false [18, 30] [48] 1 0 (by decide))
  have Z6418 := (m.poolC false [18, 33] [48] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 34] [48] 1 0 (by decide))
  have Z6430 := (m.poolC false [18, 43] [48] 1 0 (by decide))
  have Z6434 := (m.poolC false [18, 45] [48] 1 0 (by decide))
  have Z6438 := (m.poolC false [18, 46] [48] 1 0 (by decide))
  have Z6442 := (m.poolC false [18, 51] [48] 1 0 (by decide))
  have Z6446 := (m.poolC false [18, 63] [48] 1 0 (by decide))
  have Z6450 := (m.poolC false [23, 27] [48] 1 0 (by decide))
  have Z6454 := (m.poolC false [23, 29] [48] 1 0 (by decide))
  have Z6458 := (m.poolC false [23, 30] [48] 1 0 (by decide))
  have Z6462 := (m.poolC false [23, 33] [48] 1 0 (by decide))
  have Z6466 := (m.poolC false [23, 34] [48] 1 0 (by decide))
  have Z6474 := (m.poolC false [23, 43] [48] 1 0 (by decide))
  have Z6478 := (m.poolC false [23, 45] [48] 1 0 (by decide))
  have Z6482 := (m.poolC false [23, 46] [48] 1 0 (by decide))
  have Z6486 := (m.poolC false [23, 51] [48] 1 0 (by decide))
  have Z6489 := (m.poolC false [23, 63] [48] 0 0 (by decide))
  have Z6490 := (m.poolC false [23, 63] [48] 1 0 (by decide))
  have Z6491 := (m.poolC false [23, 63] [60] 0 0 (by decide))
  have Z6492 := (m.poolC false [23, 63] [60] 0 1 (by decide))
  have Z6494 := (m.poolC false [27, 29] [48] 1 0 (by decide))
  have Z6498 := (m.poolC false [27, 30] [48] 1 0 (by decide))
  have Z6502 := (m.poolC false [27, 33] [48] 1 0 (by decide))
  have Z6506 := (m.poolC false [27, 34] [48] 1 0 (by decide))
  have Z6518 := (m.poolC false [27, 45] [48] 1 0 (by decide))
  have Z6522 := (m.poolC false [27, 46] [48] 1 0 (by decide))
  have Z6526 := (m.poolC false [27, 51] [48] 1 0 (by decide))
  have Z6530 := (m.poolC false [27, 63] [48] 1 0 (by decide))
  have Z6534 := (m.poolC false [29, 30] [48] 1 0 (by decide))
  have Z6536 := (m.poolC false [29, 30] [60] 0 1 (by decide))
  have Z6538 := (m.poolC false [29, 33] [48] 1 0 (by decide))
  have Z6550 := (m.poolC false [29, 43] [48] 1 0 (by decide))
  have Z6554 := (m.poolC false [29, 45] [48] 1 0 (by decide))
  have Z6562 := (m.poolC false [29, 51] [48] 1 0 (by decide))
  have Z6566 := (m.poolC false [29, 63] [48] 1 0 (by decide))
  have Z6568 := (m.poolC false [29, 63] [60] 0 1 (by decide))
  have Z6570 := (m.poolC false [30, 33] [48] 1 0 (by decide))
  have Z6582 := (m.poolC false [30, 43] [48] 1 0 (by decide))
  have Z6588 := (m.poolC false [30, 45] [60] 0 1 (by decide))
  have Z6594 := (m.poolC false [30, 51] [48] 1 0 (by decide))
  have Z6602 := (m.poolC false [33, 34] [48] 1 0 (by decide))
  have Z6610 := (m.poolC false [33, 43] [48] 1 0 (by decide))
  have Z6614 := (m.poolC false [33, 45] [48] 1 0 (by decide))
  have Z6618 := (m.poolC false [33, 46] [48] 1 0 (by decide))
  have Z6622 := (m.poolC false [33, 51] [48] 1 0 (by decide))
  have Z6626 := (m.poolC false [33, 63] [48] 1 0 (by decide))
  have Z6634 := (m.poolC false [34, 43] [48] 1 0 (by decide))
  have Z6638 := (m.poolC false [34, 45] [48] 1 0 (by decide))
  have Z6646 := (m.poolC false [34, 51] [48] 1 0 (by decide))
  have Z6650 := (m.poolC false [34, 63] [48] 1 0 (by decide))
  have Z6674 := (m.poolC false [43, 45] [48] 1 0 (by decide))
  have Z6682 := (m.poolC false [43, 51] [48] 1 0 (by decide))
  have Z6690 := (m.poolC false [45, 46] [48] 1 0 (by decide))
  have Z6694 := (m.poolC false [45, 51] [48] 1 0 (by decide))
  have Z6698 := (m.poolC false [45, 63] [48] 1 0 (by decide))
  have Z6710 := (m.poolC false [51, 63] [48] 1 0 (by decide))
  have Z6760 := (m.poolC false [5, 10, 45] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [5, 29, 30] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [5, 29, 63] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [5, 30, 45] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [5, 43, 45] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [6, 9, 63] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [6, 10, 45] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [6, 10, 63] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [6, 18, 29] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [6, 18, 45] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [6, 18, 63] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [6, 23, 29] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [6, 23, 45] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [6, 27, 63] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [6, 29, 30] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [6, 29, 45] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [6, 29, 63] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [6, 30, 45] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [6, 30, 63] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [6, 33, 63] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [6, 34, 63] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [6, 43, 45] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [6, 43, 63] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [6, 45, 46] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [6, 45, 63] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [6, 46, 63] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [6, 51, 63] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 45] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 29, 30] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 29, 63] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 30, 45] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [9, 33, 63] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 45, 63] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [10, 18, 45] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [10, 23, 45] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [10, 23, 63] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 29, 30] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 29, 45] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 29, 63] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 45] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 45] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [10, 43, 45] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 45, 46] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [10, 45, 63] [] 0 0 (by decide))
  have Z7327 := (m.poolC false [12, 18, 43] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [12, 23, 63] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [12, 29, 30] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 29, 45] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [12, 29, 63] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [12, 33, 63] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [12, 43, 45] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [12, 45, 63] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [15, 17, 43] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 23, 29] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [15, 23, 63] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 27, 29] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 27, 63] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 29, 30] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 29, 45] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 29, 63] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 45] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [15, 30, 63] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 33, 45] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [15, 33, 63] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 43, 63] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 45, 46] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 45, 63] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 29, 30] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 29, 63] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 33, 63] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [17, 45, 46] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 45, 63] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 23, 29] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [18, 23, 45] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 29, 30] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 29, 63] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 30, 45] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [18, 33, 63] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 45, 46] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 45, 63] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 27, 29] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [23, 27, 45] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 29, 30] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 29, 45] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 29, 63] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 30, 45] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 30, 63] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 33, 45] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 34, 63] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 43, 45] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 43, 63] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [23, 45, 46] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 45, 63] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 46, 63] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [27, 29, 30] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [27, 29, 63] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [27, 30, 63] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [27, 33, 45] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [27, 45, 46] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [27, 45, 63] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [29, 30, 33] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [29, 30, 34] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [29, 30, 43] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [29, 30, 45] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [29, 30, 46] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [29, 30, 51] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [29, 30, 63] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [29, 33, 63] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [29, 34, 45] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [29, 34, 63] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [29, 43, 45] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [29, 43, 63] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [29, 45, 46] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [29, 45, 63] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [29, 46, 63] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [29, 51, 63] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [30, 33, 45] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [30, 34, 45] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 43, 45] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [30, 43, 63] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [30, 45, 46] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [30, 45, 63] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [30, 46, 63] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [33, 34, 63] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [33, 45, 63] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 43, 45] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 45, 46] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [34, 45, 63] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [43, 45, 46] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [43, 45, 63] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [43, 46, 63] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [45, 46, 51] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [45, 46, 63] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [45, 51, 63] [] 0 0 (by decide))
  intro h15 h30 h32 h46 h64 h78 h86 h87 h91 h96 h103 h104 h106 h116 h120 h124
  have u15 := negOk (f:=f) (i:=15) (fun eq => h15 ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u86 := negOk (f:=f) (i:=86) (fun eq => h86 ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mp eq))
  have u87 := negOk (f:=f) (i:=87) (fun eq => h87 ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mp eq))
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := posOk (f:=f) (i:=103) ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mpr h103)
  have u104 := posOk (f:=f) (i:=104) ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mpr h104)
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
  have u1 := Z1
  have u65 := Z2
  have u4 := Z141
  have u68 := Z142
  have u14 := (R u78 Z652 78)
  have u39 := (R u103 Z1977 103)
  have u40 := (R u104 Z2030 104)
  have u102 := (R u120 (R u104 (R u103 Z2059 103) 104) 120)
  have u100 := (R u120 (R u104 (R u103 Z2062 103) 104) 120)
  have u112 := (R u120 (R u104 (R u103 Z2064 103) 104) 120)
  have u72 := (R u120 (R u104 (R u103 Z2066 103) 104) 120)
  have u53 := Z2719
  have u117 := Z2720
  have u119 := (R u120 (R u117 (R u103 Z2835 103) 117) 120)
  have u56 := (R u120 Z2859 120)
  have u57 := Z2912
  have u121 := Z2913
  have u60 := (R u124 Z3052 124)
  have good : Claims4 f s22357 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),(R (R Z4916 u15 15) u86 86),(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R u4 Z976 4),(R (R Z5464 u91 91) u106 106),(R u4 Z976 4),(R u4 Z976 4)⟩,⟨(R u124 Z2278 124),Z6570,(R u124 Z2278 124),(R u124 Z2278 124)⟩,Z3481⟩,⟨⟨(R u65 Z206 65),(R (R Z5037 u15 15) u112 112),(R u65 Z206 65),(R u65 Z206 65)⟩,⟨(R Z1311 u30 30),(R (R Z5667 u102 102) u106 106),(R Z1311 u30 30),(R Z1311 u30 30)⟩,⟨Z2659,(R (R Z7253 u30 30) u46 46),Z2659,Z2659⟩,Z3741⟩,⟨⟨(R u4 Z554 4),(R Z5170 u86 86),(R u4 Z554 4),(R u4 Z554 4)⟩,⟨(R u32 Z1562 32),(R Z5852 u112 112),(R u32 Z1562 32),(R u32 Z1562 32)⟩,⟨(R u121 Z2939 121),(R (R Z7687 u64 64) u116 116),(R u121 Z2939 121),(R u121 Z2939 121)⟩,(R Z4126 u86 86)⟩,⟨⟨Z735,(R (R Z5297 u87 87) u112 112),Z735,Z735⟩,⟨(R u104 (R u103 Z2004 103) 104),(R Z6278 u46 46),(R u104 (R u103 Z2004 103) 104),(R u104 (R u103 Z2004 103) 104)⟩,Z3211,Z4388⟩⟩,⟨⟨⟨(R u65 Z25 65),(R Z4944 u15 15),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z1023,(R Z5487 u91 91),Z1023,Z1023⟩,⟨Z2344,(R Z6690 u46 46),Z2344,Z2344⟩,Z3550⟩,⟨⟨(R (R Z306 u15 15) u39 39),(R (R Z5076 u86 86) u102 102),(R (R Z306 u15 15) u39 39),(R (R Z306 u15 15) u39 39)⟩,⟨Z1339,(R (R Z5692 u102 102) u112 112),Z1339,Z1339⟩,⟨(R u53 Z2731 53),(R Z7424 u30 30),(R u53 Z2731 53),(R u53 Z2731 53)⟩,Z3803⟩,⟨⟨Z595,(R Z5202 u87 87),Z595,Z595⟩,⟨(R (R u32 (R Z1629 u30 30) 32) u64 64),(R Z5990 u30 30),(R (R u32 (R Z1629 u30 30) 32) u64 64),(R (R u32 (R Z1629 u30 30) 32) u64 64)⟩,⟨(R u121 Z2979 121),(R (R Z7750 u30 30) u46 46),(R u121 Z2979 121),(R u121 Z2979 121)⟩,(R Z4190 u87 87)⟩,⟨⟨Z752,Z5338,Z752,Z752⟩,⟨Z2138,(R Z6362 u30 30),Z2138,Z2138⟩,(R u124 (R u120 Z3301 120) 124),(R Z4509 u102 102)⟩⟩,⟨⟨⟨(R u68 (R u65 Z64 65) 68),(R (R Z4969 u15 15) u106 106),(R u68 (R u65 Z64 65) 68),(R u68 (R u65 Z64 65) 68)⟩,⟨Z1139,(R Z5530 u102 102),Z1139,Z1139⟩,⟨(R u103 Z2444 103),(R Z6967 u46 46),(R u103 Z2444 103),(R u103 Z2444 103)⟩,Z3614⟩,⟨⟨(R u65 Z418 65),(R (R Z5101 u86 86) u91 91),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R u124 Z1435 124),(R (R Z5773 u106 106) u112 112),(R u124 Z1435 124),(R u124 Z1435 124)⟩,⟨(R u53 Z2761 53),(R Z7511 u64 64),(R u53 Z2761 53),(R u53 Z2761 53)⟩,Z3874⟩,⟨⟨Z638,(R Z5226 u87 87),Z638,Z638⟩,⟨Z1736,Z6066,Z1736,Z1736⟩,⟨(R u124 Z3088 124),(R (R Z7814 u46 46) u64 64),(R u124 Z3088 124),(R u124 Z3088 124)⟩,(R Z4250 u87 87)⟩,⟨⟨(R u65 Z843 65),(R Z5383 u112 112),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z2198,Z6438,Z2198,Z2198⟩,Z3359,(R Z4624 u112 112)⟩⟩,⟨⟨⟨(R u4 Z156 4),(R (R Z5013 u15 15) u106 106),(R u4 Z156 4),(R u4 Z156 4)⟩,⟨(R u57 Z1245 57),Z5561,(R u57 Z1245 57),(R u57 Z1245 57)⟩,⟨Z2560,(R (R Z7033 u46 46) u64 64),Z2560,Z2560⟩,Z3710⟩,⟨⟨(R u78 Z472 78),(R (R Z5137 u86 86) u102 102),(R u78 Z472 78),(R u78 Z472 78)⟩,⟨Z1495,Z5810,Z1495,Z1495⟩,⟨(R u57 Z2918 57),(R Z7633 u30 30),(R u57 Z2918 57),(R u57 Z2918 57)⟩,(R Z4060 u15 15)⟩,⟨⟨(R u78 Z691 78),(R (R Z5271 u87 87) u106 106),(R u78 Z691 78),(R u78 Z691 78)⟩,⟨(R u4 Z1833 4),(R Z6162 u116 116),(R u4 Z1833 4),(R u4 Z1833 4)⟩,(R u121 (R u117 Z3142 117) 121),(R (R Z4330 u91 91) u106 106)⟩,⟨⟨(R Z913 u86 86),Z5417,(R Z913 u86 86),(R Z913 u86 86)⟩,⟨Z2236,(R Z6494 u30 30),Z2236,Z2236⟩,Z3422,Z4702⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),(R (R (R Z4922 u15 15) u87 87) u91 91),(R u1 Z11 1),(R u1 Z11 1)⟩,⟨(R u4 Z984 4),(R (R Z5471 u91 91) u106 106),(R u4 Z984 4),(R u4 Z984 4)⟩,⟨(R Z2316 u46 46),Z6602,(R Z2316 u46 46),(R Z2316 u46 46)⟩,Z3498⟩,⟨⟨(R u65 Z213 65),(R Z5045 u15 15),(R u65 Z213 65),(R u65 Z213 65)⟩,⟨Z1317,(R (R Z5673 u102 102) u112 112),Z1317,Z1317⟩,⟨(R Z2663 u116 116),(R Z7283 u46 46),(R Z2663 u116 116),(R Z2663 u116 116)⟩,Z3762⟩,⟨⟨(R u4 Z561 4),(R (R Z5176 u86 86) u112 112),(R u4 Z561 4),(R u4 Z561 4)⟩,⟨Z1571,Z5903,Z1571,Z1571⟩,⟨(R u121 Z2944 121),(R Z7708 u46 46),(R u121 Z2944 121),(R u121 Z2944 121)⟩,(R (R Z4150 u86 86) u106 106)⟩,⟨⟨Z739,(R Z5305 u87 87),Z739,Z739⟩,⟨(R u104 (R u103 Z2012 103) 104),Z6302,(R u104 (R u103 Z2012 103) 104),(R u104 (R u103 Z2012 103) 104)⟩,(R Z3234 u64 64),Z4413⟩⟩,⟨⟨⟨(R u65 Z30 65),(R Z4951 u15 15),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R u53 Z1043 53),(R (R Z5493 u91 91) u112 112),(R u53 Z1043 53),(R u53 Z1043 53)⟩,⟨(R u78 Z2384 78),(R Z6760 u46 46),(R u78 Z2384 78),(R u78 Z2384 78)⟩,Z3570⟩,⟨⟨(R u4 Z339 4),(R Z5082 u86 86),(R u4 Z339 4),(R u4 Z339 4)⟩,⟨Z1348,(R Z5707 u102 102),Z1348,Z1348⟩,⟨(R u117 Z2738 117),(R Z7444 u30 30),(R u117 Z2738 117),(R u117 Z2738 117)⟩,Z3830⟩,⟨⟨(R (R Z620 u14 14) u15 15),(R (R Z5208 u87 87) u91 91),(R (R Z620 u14 14) u15 15),(R (R Z620 u14 14) u15 15)⟩,⟨(R u65 Z1689 65),Z6010,(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨(R u57 Z3011 57),(R (R Z7763 u30 30) u46 46),(R u57 Z3011 57),(R u57 Z3011 57)⟩,(R Z4198 u87 87)⟩,⟨⟨Z756,(R Z5355 u102 102),Z756,Z756⟩,⟨Z2151,Z6382,Z2151,Z2151⟩,Z3321,(R Z4560 u106 106)⟩⟩,⟨⟨⟨(R u4 (R u1 Z90 1) 4),(R Z4974 u15 15),(R u4 (R u1 Z90 1) 4),(R u4 (R u1 Z90 1) 4)⟩,⟨Z1154,(R (R Z5544 u106 106) u112 112),Z1154,Z1154⟩,⟨(R Z2450 u112 112),(R Z6981 u64 64),(R Z2450 u112 112),(R Z2450 u112 112)⟩,Z3620⟩,⟨⟨(R u65 Z427 65),(R Z5107 u86 86),(R u65 Z427 65),(R u65 Z427 65)⟩,⟨Z1464,(R Z5782 u106 106),Z1464,Z1464⟩,⟨(R u120 (R u117 Z2781 117) 120),(R Z7545 u64 64),(R u120 (R u117 Z2781 117) 120),(R u120 (R u117 Z2781 117) 120)⟩,Z3878⟩,⟨⟨Z644,(R Z5230 u87 87),Z644,Z644⟩,⟨Z1765,(R Z6094 u116 116),Z1765,Z1765⟩,⟨(R u124 Z3097 124),(R Z7843 u46 46),(R u124 Z3097 124),(R u124 Z3097 124)⟩,(R Z4275 u106 106)⟩,⟨⟨(R u65 Z854 65),(R Z5390 u112 112),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨Z2216,(R Z6454 u30 30),Z2216,Z2216⟩,Z3380,Z4648⟩⟩,⟨⟨⟨(R u68 Z162 68),(R (R Z5020 u15 15) u106 106),(R u68 Z162 68),(R u68 Z162 68)⟩,⟨(R u121 Z1268 121),(R Z5567 u112 112),(R u121 Z1268 121),(R u121 Z1268 121)⟩,⟨Z2585,(R Z7081 u64 64),Z2585,Z2585⟩,Z3719⟩,⟨⟨(R Z514 u15 15),(R (R Z5151 u86 86) u106 106),(R Z514 u15 15),(R Z514 u15 15)⟩,⟨Z1499,(R Z5821 u112 112),Z1499,Z1499⟩,⟨(R u57 Z2927 57),(R (R Z7648 u30 30) u46 46),(R u57 Z2927 57),(R u57 Z2927 57)⟩,(R (R Z4084 u15 15) u106 106)⟩,⟨⟨(R u78 Z695 78),(R (R Z5278 u87 87) u112 112),(R u78 Z695 78),(R u78 Z695 78)⟩,⟨(R u53 Z1879 53),Z6186,(R u53 Z1879 53),(R u53 Z1879 53)⟩,(R (R Z3179 u46 46) u64 64),(R Z4346 u91 91)⟩,⟨⟨Z917,(R (R Z5424 u91 91) u112 112),Z917,Z917⟩,⟨Z2240,(R Z6518 u46 46),Z2240,Z2240⟩,Z3428,Z4729⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),(R (R Z4929 u15 15) u87 87),(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R u4 Z990 4),(R Z5475 u91 91),(R u4 Z990 4),(R u4 Z990 4)⟩,⟨Z2321,(R Z6622 u116 116),Z2321,Z2321⟩,Z3506⟩,⟨⟨Z228,(R (R Z5057 u86 86) u87 87),Z228,Z228⟩,⟨Z1326,(R Z5679 u102 102),Z1326,Z1326⟩,⟨(R u53 Z2721 53),(R Z7342 u64 64),(R u53 Z2721 53),(R u53 Z2721 53)⟩,Z3780⟩,⟨⟨(R u68 Z577 68),(R Z5182 u86 86),(R u68 Z577 68),(R u68 Z577 68)⟩,⟨(R (R Z1602 u91 91) u96 96),Z5958,(R (R Z1602 u91 91) u96 96),(R (R Z1602 u91 91) u96 96)⟩,⟨(R u57 Z2953 57),(R Z7734 u30 30),(R u57 Z2953 57),(R u57 Z2953 57)⟩,(R (R Z4163 u86 86) u112 112)⟩,⟨⟨Z743,(R Z5319 u91 91),Z743,Z743⟩,⟨(R u57 Z2089 57),Z6330,(R u57 Z2089 57),(R u57 Z2089 57)⟩,Z3256,Z4418⟩⟩,⟨⟨⟨(R u65 Z34 65),(R (R Z4957 u15 15) u91 91),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z1095,(R Z5502 u91 91),Z1095,Z1095⟩,⟨Z2404,(R Z6852 u46 46),Z2404,Z2404⟩,Z3581⟩,⟨⟨(R u4 Z351 4),(R (R (R Z5090 u86 86) u91 91) u102 102),(R u4 Z351 4),(R u4 Z351 4)⟩,⟨Z1363,(R Z5760 u106 106),Z1363,Z1363⟩,⟨(R u117 Z2747 117),(R Z7460 u64 64),(R u117 Z2747 117),(R u117 Z2747 117)⟩,Z3839⟩,⟨⟨(R u78 Z628 78),(R (R Z5214 u87 87) u91 91),(R u78 Z628 78),(R u78 Z628 78)⟩,⟨(R u65 Z1703 65),Z6030,(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨(R u57 Z3015 57),(R Z7772 u46 46),(R u57 Z3015 57),(R u57 Z3015 57)⟩,(R Z4218 u87 87)⟩,⟨⟨(R u32 Z778 32),(R Z5362 u102 102),(R u32 Z778 32),(R u32 Z778 32)⟩,⟨(R Z2158 u46 46),Z6402,(R Z2158 u46 46),(R Z2158 u46 46)⟩,Z3337,(R Z4572 u106 106)⟩⟩,⟨⟨⟨(R u68 (R u65 Z116 65) 68),(R (R Z4993 u15 15) u102 102),(R u68 (R u65 Z116 65) 68),(R u68 (R u65 Z116 65) 68)⟩,⟨(R u32 Z1190 32),(R Z5550 u106 106),(R u32 Z1190 32),(R u32 Z1190 32)⟩,⟨(R (R (R Z2480 u40 40) u46 46) u64 64),(R (R Z7000 u30 30) u64 64),(R (R (R Z2480 u40 40) u46 46) u64 64),(R (R (R Z2480 u40 40) u46 46) u64 64)⟩,Z3644⟩,⟨⟨Z436,(R Z5113 u86 86),Z436,Z436⟩,⟨(R Z1472 u30 30),Z5794,(R Z1472 u30 30),(R Z1472 u30 30)⟩,⟨(R u53 Z2821 53),(R Z7574 u46 46),(R u53 Z2821 53),(R u53 Z2821 53)⟩,Z3882⟩,⟨⟨(R u78 Z682 78),(R (R Z5249 u87 87) u102 102),(R u78 Z682 78),(R u78 Z682 78)⟩,⟨Z1789,Z6114,Z1789,Z1789⟩,⟨(R u124 (R Z3102 u116 116) 124),(R (R Z7850 u46 46) u64 64),(R u124 (R Z3102 u116 116) 124),(R u124 (R Z3102 u116 116) 124)⟩,Z4291⟩,⟨⟨Z885,Z5396,Z885,Z885⟩,⟨Z2222,Z6474,Z2222,Z2222⟩,Z3386,(R Z4669 u112 112)⟩⟩,⟨⟨⟨(R (R (R u68 Z174 68) u72 72) u100 100),(R Z5027 u15 15),(R (R (R u68 Z174 68) u72 72) u100 100),(R (R (R u68 Z174 68) u72 72) u100 100)⟩,⟨(R u121 Z1280 121),Z5576,(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨(R Z2609 u116 116),(R (R Z7136 u30 30) u64 64),(R Z2609 u116 116),(R Z2609 u116 116)⟩,Z3727⟩,⟨⟨Z532,(R Z5157 u86 86),Z532,Z532⟩,⟨(R u78 Z1545 78),Z5827,(R u78 Z1545 78),(R u78 Z1545 78)⟩,⟨(R u121 Z2931 121),(R Z7663 u46 46),(R u121 Z2931 121),(R u121 Z2931 121)⟩,(R Z4098 u15 15)⟩,⟨⟨(R u78 Z699 78),(R (R Z5285 u87 87) u112 112),(R u78 Z699 78),(R u78 Z699 78)⟩,⟨(R u117 (R u103 Z1909 103) 117),Z6214,(R u117 (R u103 Z1909 103) 117),(R u117 (R u103 Z1909 103) 117)⟩,(R (R Z3183 u30 30) u46 46),(R Z4364 u91 91)⟩,⟨⟨Z941,(R Z5430 u91 91),Z941,Z941⟩,⟨Z2244,(R Z6534 u30 30),Z2244,Z2244⟩,Z3445,(R (R Z4905 u15 15) u86 86)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R (R Z4936 u15 15) u87 87),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u68 Z1008 68),(R (R Z5481 u91 91) u112 112),(R u68 Z1008 68),(R u68 Z1008 68)⟩,⟨Z2328,(R Z6646 u116 116),Z2328,Z2328⟩,Z3534⟩,⟨⟨(R (R (R Z277 u72 72) u86 86) u102 102),(R (R (R Z5066 u86 86) u87 87) u112 112),(R (R (R Z277 u72 72) u86 86) u102 102),(R (R (R Z277 u72 72) u86 86) u102 102)⟩,⟨Z1335,(R Z5685 u102 102),Z1335,Z1335⟩,⟨(R u53 Z2726 53),(R Z7376 u64 64),(R u53 Z2726 53),(R u53 Z2726 53)⟩,Z3794⟩,⟨⟨(R u68 Z587 68),(R (R Z5198 u87 87) u106 106),(R u68 Z587 68),(R u68 Z587 68)⟩,⟨(R u32 Z1612 32),Z5974,(R u32 Z1612 32),(R u32 Z1612 32)⟩,⟨(R u124 (R u121 Z2973 121) 124),(R (R Z7739 u30 30) u116 116),(R u124 (R u121 Z2973 121) 124),(R u124 (R u121 Z2973 121) 124)⟩,(R Z4170 u86 86)⟩,⟨⟨Z748,(R Z5325 u91 91),Z748,Z748⟩,⟨(R u121 Z2125 121),(R Z6346 u64 64),(R u121 Z2125 121),(R u121 Z2125 121)⟩,(R Z3263 u119 119),(R Z4480 u102 102)⟩⟩,⟨⟨⟨(R u4 (R u1 Z38 1) 4),(R (R Z4961 u15 15) u91 91),(R u4 (R u1 Z38 1) 4),(R u4 (R u1 Z38 1) 4)⟩,⟨Z1132,(R Z5524 u102 102),Z1132,Z1132⟩,⟨Z2440,(R Z6916 u64 64),Z2440,Z2440⟩,Z3594⟩,⟨⟨(R u1 Z395 1),(R (R (R Z5095 u86 86) u91 91) u112 112),(R u1 Z395 1),(R u1 Z395 1)⟩,⟨Z1396,(R Z5766 u106 106),Z1396,Z1396⟩,⟨Z2753,(R Z7483 u46 46),Z2753,Z2753⟩,Z3861⟩,⟨⟨(R u78 Z633 78),(R (R Z5220 u87 87) u91 91),(R u78 Z633 78),(R u78 Z633 78)⟩,⟨Z1723,Z6050,Z1723,Z1723⟩,⟨(R u121 Z3037 121),(R Z7791 u46 46),(R u121 Z3037 121),(R u121 Z3037 121)⟩,(R Z4232 u87 87)⟩,⟨⟨Z811,(R Z5376 u106 106),Z811,Z811⟩,⟨Z2189,Z6418,Z2189,Z2189⟩,Z3352,(R Z4596 u112 112)⟩⟩,⟨⟨⟨(R u4 Z145 4),(R (R Z4997 u15 15) u102 102),(R u4 Z145 4),(R u4 Z145 4)⟩,⟨Z1235,Z5557,Z1235,Z1235⟩,⟨(R u121 (R u117 Z2538 117) 121),(R Z7021 u64 64),(R u121 (R u117 Z2538 117) 121),(R u121 (R u117 Z2538 117) 121)⟩,Z3671⟩,⟨⟨(R Z461 u14 14),(R (R (R Z5131 u86 86) u102 102) u112 112),(R Z461 u14 14),(R Z461 u14 14)⟩,⟨Z1478,(R Z5801 u112 112),Z1478,Z1478⟩,⟨(R u120 (R u104 Z2905 104) 120),(R Z7601 u46 46),(R u120 (R u104 Z2905 104) 120),(R u120 (R u104 Z2905 104) 120)⟩,Z3886⟩,⟨⟨(R u78 Z686 78),(R (R Z5257 u87 87) u102 102),(R u78 Z686 78),(R u78 Z686 78)⟩,⟨(R Z1815 u100 100),Z6134,(R Z1815 u100 100),(R Z1815 u100 100)⟩,(R u57 (R u53 Z3116 53) 57),Z4310⟩,⟨⟨Z894,(R Z5402 u112 112),Z894,Z894⟩,⟨Z2230,(R Z6489 u64 64),Z2230,Z2230⟩,Z3415,Z4686⟩⟩,⟨⟨⟨(R u1 Z182 1),(R Z5031 u15 15),(R u1 Z182 1),(R u1 Z182 1)⟩,⟨Z1296,(R (R Z5663 u102 102) u106 106),Z1296,Z1296⟩,⟨Z2622,(R Z7223 u46 46),Z2622,Z2622⟩,Z3735⟩,⟨⟨(R Z544 u91 91),(R Z5164 u86 86),(R Z544 u91 91),(R Z544 u91 91)⟩,⟨(R u32 Z1555 32),(R Z5841 u112 112),(R u32 Z1555 32),(R u32 Z1555 32)⟩,⟨(R u121 Z2935 121),(R Z7681 u64 64),(R u121 Z2935 121),(R u121 Z2935 121)⟩,(R Z4118 u15 15)⟩,⟨⟨(R u78 Z704 78),(R Z5291 u87 87),(R u78 Z704 78),(R u78 Z704 78)⟩,⟨(R u117 Z1917 117),Z6242,(R u117 Z1917 117),(R u117 Z1917 117)⟩,Z3205,(R Z4375 u102 102)⟩,⟨⟨(R (R Z968 u87 87) u91 91),(R (R Z5448 u91 91) u102 102),(R (R Z968 u87 87) u91 91),(R (R Z968 u87 87) u91 91)⟩,⟨Z2255,(R (R Z6554 u30 30) u46 46),Z2255,Z2255⟩,Z3470,(R (R Z4912 u15 15) u86 86)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),(R (R Z4919 u15 15) u86 86),(R u1 Z8 1),(R u1 Z8 1)⟩,⟨(R u4 Z978 4),(R (R Z5465 u91 91) u106 106),(R u4 Z978 4),(R u4 Z978 4)⟩,⟨(R (R (R Z2290 u100 100) u106 106) u112 112),Z6582,(R (R (R Z2290 u100 100) u106 106) u112 112),(R (R (R Z2290 u100 100) u106 106) u112 112)⟩,Z3489⟩,⟨⟨(R u65 Z207 65),(R (R Z5040 u15 15) u112 112),(R u65 Z207 65),(R u65 Z207 65)⟩,⟨(R Z1313 u30 30),(R (R Z5670 u102 102) u106 106),(R Z1313 u30 30),(R Z1313 u30 30)⟩,⟨(R (R Z2660 u116 116) u119 119),(R (R Z7256 u30 30) u64 64),(R (R Z2660 u116 116) u119 119),(R (R Z2660 u116 116) u119 119)⟩,Z3756⟩,⟨⟨(R u4 Z555 4),(R Z5171 u86 86),(R u4 Z555 4),(R u4 Z555 4)⟩,⟨Z1564,Z5856,Z1564,Z1564⟩,⟨(R u121 Z2941 121),(R Z7688 u30 30),(R u121 Z2941 121),(R u121 Z2941 121)⟩,(R Z4134 u86 86)⟩,⟨⟨Z736,(R Z5298 u87 87),Z736,Z736⟩,⟨(R u104 (R u103 Z2007 103) 104),(R Z6286 u116 116),(R u104 (R u103 Z2007 103) 104),(R u104 (R u103 Z2007 103) 104)⟩,Z3228,Z4392⟩⟩,⟨⟨⟨(R u65 Z26 65),(R (R Z4945 u15 15) u112 112),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R u53 Z1027 53),(R (R Z5488 u91 91) u112 112),(R u53 Z1027 53),(R u53 Z1027 53)⟩,⟨Z2345,(R (R Z6694 u46 46) u116 116),Z2345,Z2345⟩,Z3563⟩,⟨⟨(R u103 Z322 103),(R Z5079 u86 86),(R u103 Z322 103),(R u103 Z322 103)⟩,⟨Z1340,(R Z5693 u102 102),Z1340,Z1340⟩,⟨(R u53 Z2732 53),(R Z7433 u64 64),(R u53 Z2732 53),(R u53 Z2732 53)⟩,Z3806⟩,⟨⟨Z599,(R Z5203 u87 87),Z599,Z599⟩,⟨(R (R u32 (R Z1630 u30 30) 32) u64 64),Z5994,(R (R u32 (R Z1630 u30 30) 32) u64 64),(R (R u32 (R Z1630 u30 30) 32) u64 64)⟩,⟨(R u121 Z2981 121),(R (R Z7753 u30 30) u64 64),(R u121 Z2981 121),(R u121 Z2981 121)⟩,(R Z4192 u87 87)⟩,⟨⟨Z753,Z5339,Z753,Z753⟩,⟨Z2140,Z6366,Z2140,Z2140⟩,Z3317,(R Z4511 u102 102)⟩⟩,⟨⟨⟨(R u68 (R u65 Z65 65) 68),(R Z4970 u15 15),(R u68 (R u65 Z65 65) 68),(R u68 (R u65 Z65 65) 68)⟩,⟨Z1146,(R Z5531 u102 102),Z1146,Z1146⟩,⟨(R u103 Z2445 103),(R Z6970 u64 64),(R u103 Z2445 103),(R u103 Z2445 103)⟩,Z3615⟩,⟨⟨(R u65 Z421 65),(R (R Z5103 u86 86) u102 102),(R u65 Z421 65),(R u65 Z421 65)⟩,⟨(R u124 Z1436 124),(R Z5774 u106 106),(R u124 Z1436 124),(R u124 Z1436 124)⟩,⟨(R u53 Z2762 53),(R Z7521 u64 64),(R u53 Z2762 53),(R u53 Z2762 53)⟩,Z3875⟩,⟨⟨Z639,(R Z5227 u87 87),Z639,Z639⟩,⟨(R (R (R Z1760 u100 100) u102 102) u106 106),Z6070,(R (R (R Z1760 u100 100) u102 102) u106 106),(R (R (R Z1760 u100 100) u102 102) u106 106)⟩,⟨(R u124 Z3090 124),(R Z7823 u46 46),(R u124 Z3090 124),(R u124 Z3090 124)⟩,(R Z4252 u87 87)⟩,⟨⟨(R u65 Z845 65),Z5384,(R u65 Z845 65),(R u65 Z845 65)⟩,⟨Z2207,(R Z6442 u116 116),Z2207,Z2207⟩,Z3373,Z4626⟩⟩,⟨⟨⟨(R u4 Z158 4),(R (R (R Z5014 u15 15) u106 106) u112 112),(R u4 Z158 4),(R u4 Z158 4)⟩,⟨(R u57 Z1248 57),Z5564,(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨Z2576,(R Z7035 u64 64),Z2576,Z2576⟩,Z3712⟩,⟨⟨(R u78 Z478 78),(R (R Z5148 u86 86) u106 106),(R u78 Z478 78),(R u78 Z478 78)⟩,⟨Z1496,Z5816,Z1496,Z1496⟩,⟨(R u57 Z2920 57),(R Z7639 u46 46),(R u57 Z2920 57),(R u57 Z2920 57)⟩,(R (R Z4064 u15 15) u91 91)⟩,⟨⟨(R u78 Z692 78),(R (R Z5275 u87 87) u106 106),(R u78 Z692 78),(R u78 Z692 78)⟩,⟨(R u4 Z1834 4),Z6170,(R u4 Z1834 4),(R u4 Z1834 4)⟩,(R u121 (R u117 Z3148 117) 121),(R (R Z4332 u91 91) u106 106)⟩,⟨⟨Z914,(R (R Z5419 u91 91) u102 102),Z914,Z914⟩,⟨Z2237,Z6498,Z2237,Z2237⟩,Z3424,Z4704⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),(R (R Z4923 u15 15) u87 87),(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R u4 Z986 4),(R (R Z5472 u91 91) u106 106),(R u4 Z986 4),(R u4 Z986 4)⟩,⟨(R Z2318 u46 46),Z6610,(R Z2318 u46 46),(R Z2318 u46 46)⟩,Z3501⟩,⟨⟨(R u65 Z214 65),(R Z5046 u15 15),(R u65 Z214 65),(R u65 Z214 65)⟩,⟨Z1319,(R Z5674 u102 102),Z1319,Z1319⟩,⟨(R Z2665 u119 119),(R Z7287 u46 46),(R Z2665 u119 119),(R Z2665 u119 119)⟩,Z3763⟩,⟨⟨(R u4 Z563 4),(R (R Z5177 u86 86) u112 112),(R u4 Z563 4),(R u4 Z563 4)⟩,⟨Z1595,(R Z5915 u30 30),Z1595,Z1595⟩,⟨(R u121 Z2945 121),(R Z7727 u46 46),(R u121 Z2945 121),(R u121 Z2945 121)⟩,(R (R Z4152 u86 86) u106 106)⟩,⟨⟨Z740,(R Z5306 u87 87),Z740,Z740⟩,⟨(R (R u103 Z2029 103) u119 119),(R Z6310 u30 30),(R (R u103 Z2029 103) u119 119),(R (R u103 Z2029 103) u119 119)⟩,(R Z3235 u64 64),Z4414⟩⟩,⟨⟨⟨(R u65 Z31 65),(R (R Z4952 u15 15) u91 91),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u117 Z1067 117),(R Z5494 u91 91),(R u117 Z1067 117),(R u117 Z1067 117)⟩,⟨(R (R (R Z2395 u102 102) u106 106) u112 112),(R Z6828 u64 64),(R (R (R Z2395 u102 102) u106 106) u112 112),(R (R (R Z2395 u102 102) u106 106) u112 112)⟩,Z3574⟩,⟨⟨(R u4 Z340 4),(R Z5086 u86 86),(R u4 Z340 4),(R u4 Z340 4)⟩,⟨Z1349,(R (R Z5754 u106 106) u112 112),Z1349,Z1349⟩,⟨(R u117 Z2739 117),(R (R Z7449 u30 30) u46 46),(R u117 Z2739 117),(R u117 Z2739 117)⟩,Z3833⟩,⟨⟨(R (R Z621 u14 14) u15 15),(R (R (R Z5210 u87 87) u91 91) u102 102),(R (R Z621 u14 14) u15 15),(R (R Z621 u14 14) u15 15)⟩,⟨(R u65 Z1692 65),(R Z6014 u46 46),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R u57 Z3012 57),(R (R (R Z7765 u30 30) u46 46) u64 64),(R u57 Z3012 57),(R u57 Z3012 57)⟩,(R Z4200 u87 87)⟩,⟨⟨Z757,(R (R Z5356 u102 102) u112 112),Z757,Z757⟩,⟨Z2152,(R Z6386 u46 46),Z2152,Z2152⟩,Z3323,(R (R Z4564 u106 106) u112 112)⟩⟩,⟨⟨⟨(R u4 (R u1 Z91 1) 4),(R Z4977 u15 15),(R u4 (R u1 Z91 1) 4),(R u4 (R u1 Z91 1) 4)⟩,⟨Z1155,(R Z5545 u106 106),Z1155,Z1155⟩,⟨Z2461,(R Z6991 u64 64),Z2461,Z2461⟩,Z3637⟩,⟨⟨(R u65 Z428 65),(R (R Z5108 u86 86) u112 112),(R u65 Z428 65),(R u65 Z428 65)⟩,⟨(R Z1469 u30 30),(R Z5788 u106 106),(R Z1469 u30 30),(R Z1469 u30 30)⟩,⟨(R u117 Z2784 117),(R Z7561 u46 46),(R u117 Z2784 117),(R u117 Z2784 117)⟩,Z3879⟩,⟨⟨Z645,(R Z5233 u87 87),Z645,Z645⟩,⟨Z1773,(R Z6098 u64 64),Z1773,Z1773⟩,⟨(R u124 (R Z3099 u116 116) 124),(R (R Z7845 u46 46) u64 64),(R u124 (R Z3099 u116 116) 124),(R u124 (R Z3099 u116 116) 124)⟩,Z4284⟩,⟨⟨Z859,Z5391,Z859,Z859⟩,⟨Z2219,Z6458,Z2219,Z2219⟩,Z3382,(R Z4652 u112 112)⟩⟩,⟨⟨⟨(R u68 Z165 68),(R Z5021 u15 15),(R u68 Z165 68),(R u68 Z165 68)⟩,⟨(R u121 Z1270 121),(R Z5570 u112 112),(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨Z2605,(R Z7117 u64 64),Z2605,Z2605⟩,Z3722⟩,⟨⟨(R Z515 u15 15),(R (R Z5152 u86 86) u106 106),(R Z515 u15 15),(R Z515 u15 15)⟩,⟨(R u78 Z1532 78),(R Z5822 u112 112),(R u78 Z1532 78),(R u78 Z1532 78)⟩,⟨(R u57 Z2928 57),(R (R Z7651 u30 30) u64 64),(R u57 Z2928 57),(R u57 Z2928 57)⟩,(R Z4088 u15 15)⟩,⟨⟨(R u78 Z696 78),(R Z5279 u87 87),(R u78 Z696 78),(R u78 Z696 78)⟩,⟨(R u53 Z1881 53),(R Z6194 u30 30),(R u53 Z1881 53),(R u53 Z1881 53)⟩,(R (R Z3180 u30 30) u64 64),(R Z4350 u91 91)⟩,⟨⟨Z935,(R Z5425 u91 91),Z935,Z935⟩,⟨Z2241,Z6522,Z2241,Z2241⟩,Z3430,Z4731⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),(R (R (R Z4930 u15 15) u87 87) u112 112),(R u1 Z17 1),(R u1 Z17 1)⟩,⟨(R u68 Z999 68),(R Z5476 u91 91),(R u68 Z999 68),(R u68 Z999 68)⟩,⟨Z2322,(R Z6626 u64 64),Z2322,Z2322⟩,Z3527⟩,⟨⟨Z244,(R (R Z5059 u86 86) u87 87),Z244,Z244⟩,⟨Z1328,(R (R Z5680 u102 102) u112 112),Z1328,Z1328⟩,⟨(R u53 Z2722 53),(R Z7353 u30 30),(R u53 Z2722 53),(R u53 Z2722 53)⟩,Z3782⟩,⟨⟨(R u68 Z580 68),(R Z5186 u86 86),(R u68 Z580 68),(R u68 Z580 68)⟩,⟨(R (R Z1603 u87 87) u96 96),Z5962,(R (R Z1603 u87 87) u96 96),(R (R Z1603 u87 87) u96 96)⟩,⟨(R u57 Z2954 57),(R Z7736 u30 30),(R u57 Z2954 57),(R u57 Z2954 57)⟩,(R (R Z4164 u86 86) u112 112)⟩,⟨⟨Z744,(R (R Z5320 u91 91) u112 112),Z744,Z744⟩,⟨(R u57 Z2095 57),(R Z6334 u46 46),(R u57 Z2095 57),(R u57 Z2095 57)⟩,(R Z3258 u119 119),Z4420⟩⟩,⟨⟨⟨Z35,(R (R Z4958 u15 15) u91 91),Z35,Z35⟩,⟨(R Z1098 u30 30),(R Z5508 u91 91),(R Z1098 u30 30),(R Z1098 u30 30)⟩,⟨Z2407,(R Z6874 u46 46),Z2407,Z2407⟩,Z3589⟩,⟨⟨Z387,(R (R (R Z5092 u86 86) u91 91) u106 106),Z387,Z387⟩,⟨Z1364,(R (R Z5761 u106 106) u112 112),Z1364,Z1364⟩,⟨(R u117 Z2748 117),(R Z7464 u46 46),(R u117 Z2748 117),(R u117 Z2748 117)⟩,Z3840⟩,⟨⟨(R u78 Z629 78),(R (R (R Z5215 u87 87) u91 91) u112 112),(R u78 Z629 78),(R u78 Z629 78)⟩,⟨Z1706,Z6034,Z1706,Z1706⟩,⟨(R u124 (R u121 Z3026 121) 124),(R Z7778 u46 46),(R u124 (R u121 Z3026 121) 124),(R u124 (R u121 Z3026 121) 124)⟩,(R Z4224 u87 87)⟩,⟨⟨(R (R Z780 u14 14) u15 15),(R Z5373 u106 106),(R (R Z780 u14 14) u15 15),(R (R Z780 u14 14) u15 15)⟩,⟨(R Z2159 u46 46),Z6406,(R Z2159 u46 46),(R Z2159 u46 46)⟩,Z3339,(R Z4584 u106 106)⟩⟩,⟨⟨⟨(R u68 (R u65 Z117 65) 68),(R (R Z4994 u15 15) u102 102),(R u68 (R u65 Z117 65) 68),(R u68 (R u65 Z117 65) 68)⟩,⟨(R u32 Z1196 32),Z5551,(R u32 Z1196 32),(R u32 Z1196 32)⟩,⟨(R u57 (R u53 Z2512 53) 57),(R Z7005 u46 46),(R u57 (R u53 Z2512 53) 57),(R u57 (R u53 Z2512 53) 57)⟩,Z3647⟩,⟨⟨Z440,(R (R (R Z5128 u86 86) u102 102) u106 106),Z440,Z440⟩,⟨Z1474,Z5795,Z1474,Z1474⟩,⟨(R u120 (R u104 Z2899 104) 120),(R Z7577 u64 64),(R u120 (R u104 Z2899 104) 120),(R u120 (R u104 Z2899 104) 120)⟩,Z3883⟩,⟨⟨(R u78 Z683 78),(R (R (R Z5251 u87 87) u102 102) u112 112),(R u78 Z683 78),(R u78 Z683 78)⟩,⟨(R Z1790 u39 39),Z6118,(R Z1790 u39 39),(R Z1790 u39 39)⟩,⟨(R u124 (R Z3103 u116 116) 124),(R (R (R Z7851 u46 46) u64 64) u116 116),(R u124 (R Z3103 u116 116) 124),(R u124 (R Z3103 u116 116) 124)⟩,Z4292⟩,⟨⟨Z887,(R Z5397 u112 112),Z887,Z887⟩,⟨Z2224,(R Z6478 u46 46),Z2224,Z2224⟩,Z3390,(R Z4671 u112 112)⟩⟩,⟨⟨⟨(R u1 Z176 1),(R Z5028 u15 15),(R u1 Z176 1),(R u1 Z176 1)⟩,⟨(R Z1282 u91 91),Z5579,(R Z1282 u91 91),(R Z1282 u91 91)⟩,⟨(R Z2610 u116 116),(R Z7141 u46 46),(R Z2610 u116 116),(R Z2610 u116 116)⟩,Z3729⟩,⟨⟨(R Z540 u91 91),(R (R Z5158 u86 86) u112 112),(R Z540 u91 91),(R Z540 u91 91)⟩,⟨(R (R Z1548 u86 86) u96 96),Z5830,(R (R Z1548 u86 86) u96 96),(R (R Z1548 u86 86) u96 96)⟩,⟨(R u121 Z2932 121),(R Z7666 u64 64),(R u121 Z2932 121),(R u121 Z2932 121)⟩,(R Z4100 u15 15)⟩,⟨⟨(R u78 Z700 78),(R Z5286 u87 87),(R u78 Z700 78),(R u78 Z700 78)⟩,⟨(R u117 (R u103 Z1911 103) 117),(R Z6218 u46 46),(R u117 (R u103 Z1911 103) 117),(R u117 (R u103 Z1911 103) 117)⟩,(R (R (R Z3184 u30 30) u46 46) u64 64),(R Z4366 u91 91)⟩,⟨⟨Z942,(R (R (R Z5444 u91 91) u102 102) u106 106),Z942,Z942⟩,⟨Z2247,(R Z6536 u30 30),Z2247,Z2247⟩,Z3446,(R (R (R Z4906 u15 15) u86 86) u91 91)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R (R Z4940 u15 15) u102 102),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u68 Z1010 68),(R Z5482 u91 91),(R u68 Z1010 68),(R u68 Z1010 68)⟩,⟨Z2330,(R Z6650 u64 64),Z2330,Z2330⟩,Z3536⟩,⟨⟨Z281,(R (R Z5067 u86 86) u87 87),Z281,Z281⟩,⟨Z1336,(R Z5686 u102 102),Z1336,Z1336⟩,⟨(R u53 Z2727 53),(R Z7388 u46 46),(R u53 Z2727 53),(R u53 Z2727 53)⟩,Z3795⟩,⟨⟨(R u68 Z589 68),(R Z5199 u87 87),(R u68 Z589 68),(R u68 Z589 68)⟩,⟨(R u32 Z1614 32),Z5978,(R u32 Z1614 32),(R u32 Z1614 32)⟩,⟨(R u124 (R u121 Z2974 121) 124),(R (R Z7740 u30 30) u64 64),(R u124 (R u121 Z2974 121) 124),(R u124 (R u121 Z2974 121) 124)⟩,(R Z4182 u86 86)⟩,⟨⟨Z749,(R Z5326 u91 91),Z749,Z749⟩,⟨(R u121 Z2126 121),Z6350,(R u121 Z2126 121),(R u121 Z2126 121)⟩,(R u124 Z3291 124),(R (R Z4488 u102 102) u112 112)⟩⟩,⟨⟨⟨(R u4 (R u1 Z39 1) 4),(R (R Z4964 u15 15) u91 91),(R u4 (R u1 Z39 1) 4),(R u4 (R u1 Z39 1) 4)⟩,⟨Z1134,(R (R Z5525 u102 102) u112 112),Z1134,Z1134⟩,⟨(R u103 Z2441 103),(R Z6945 u64 64),(R u103 Z2441 103),(R u103 Z2441 103)⟩,Z3595⟩,⟨⟨(R u1 Z398 1),(R (R Z5096 u86 86) u91 91),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R u32 Z1399 32),(R Z5767 u106 106),(R u32 Z1399 32),(R u32 Z1399 32)⟩,⟨(R u53 Z2758 53),(R (R Z7485 u46 46) u64 64),(R u53 Z2758 53),(R u53 Z2758 53)⟩,Z3866⟩,⟨⟨(R u78 Z634 78),(R (R Z5221 u87 87) u91 91),(R u78 Z634 78),(R u78 Z634 78)⟩,⟨Z1726,Z6054,Z1726,Z1726⟩,⟨(R u121 Z3039 121),(R (R Z7793 u46 46) u64 64),(R u121 Z3039 121),(R u121 Z3039 121)⟩,(R Z4234 u87 87)⟩,⟨⟨(R u1 Z814 1),(R Z5380 u106 106),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z2194,Z6422,Z2194,Z2194⟩,Z3353,Z4600⟩⟩,⟨⟨⟨(R u4 Z147 4),(R (R Z5000 u15 15) u102 102),(R u4 Z147 4),(R u4 Z147 4)⟩,⟨(R u57 Z1239 57),Z5558,(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨(R u121 (R u117 Z2544 117) 121),(R Z7027 u46 46),(R u121 (R u117 Z2544 117) 121),(R u121 (R u117 Z2544 117) 121)⟩,Z3675⟩,⟨⟨(R Z462 u14 14),(R (R Z5132 u86 86) u102 102),(R Z462 u14 14),(R Z462 u14 14)⟩,⟨Z1484,Z5802,Z1484,Z1484⟩,⟨(R u120 (R (R Z2907 u116 116) u119 119) 120),(R Z7611 u64 64),(R u120 (R (R Z2907 u116 116) u119 119) 120),(R u120 (R (R Z2907 u116 116) u119 119) 120)⟩,(R Z3935 u106 106)⟩,⟨⟨(R u78 Z687 78),(R (R Z5268 u87 87) u106 106),(R u78 Z687 78),(R u78 Z687 78)⟩,⟨(R u4 Z1822 4),Z6138,(R u4 Z1822 4),(R u4 Z1822 4)⟩,(R u57 (R u53 Z3122 53) 57),(R Z4316 u91 91)⟩,⟨⟨Z899,Z5407,Z899,Z899⟩,⟨Z2233,(R Z6490 u64 64),Z2233,Z2233⟩,Z3417,Z4690⟩⟩,⟨⟨⟨(R u1 Z186 1),(R Z5034 u15 15),(R u1 Z186 1),(R u1 Z186 1)⟩,⟨Z1302,(R (R Z5664 u102 102) u106 106),Z1302,Z1302⟩,⟨Z2623,(R Z7234 u46 46),Z2623,Z2623⟩,Z3737⟩,⟨⟨(R Z545 u91 91),(R (R Z5165 u86 86) u112 112),(R Z545 u91 91),(R Z545 u91 91)⟩,⟨(R u32 Z1557 32),(R Z5842 u112 112),(R u32 Z1557 32),(R u32 Z1557 32)⟩,⟨(R u121 Z2936 121),(R Z7682 u46 46),(R u121 Z2936 121),(R u121 Z2936 121)⟩,(R Z4120 u15 15)⟩,⟨⟨Z732,(R (R Z5292 u87 87) u112 112),Z732,Z732⟩,⟨Z1931,Z6258,Z1931,Z1931⟩,Z3206,(R Z4376 u102 102)⟩,⟨⟨(R (R Z969 u87 87) u91 91),(R (R Z5449 u91 91) u102 102),(R (R Z969 u87 87) u91 91),(R (R Z969 u87 87) u91 91)⟩,⟨Z2264,(R (R Z6562 u30 30) u116 116),Z2264,Z2264⟩,Z3471,(R (R Z4913 u15 15) u86 86)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),(R (R Z4920 u15 15) u86 86),(R u1 Z9 1),(R u1 Z9 1)⟩,⟨(R u4 Z980 4),(R (R (R Z5466 u91 91) u106 106) u112 112),(R u4 Z980 4),(R u4 Z980 4)⟩,⟨Z2295,(R Z6588 u46 46),Z2295,Z2295⟩,Z3491⟩,⟨⟨(R u65 Z208 65),(R (R Z5041 u15 15) u112 112),(R u65 Z208 65),(R u65 Z208 65)⟩,⟨(R Z1314 u30 30),(R (R Z5671 u102 102) u106 106),(R Z1314 u30 30),(R Z1314 u30 30)⟩,⟨(R (R Z2661 u116 116) u119 119),(R Z7261 u46 46),(R (R Z2661 u116 116) u119 119),(R (R Z2661 u116 116) u119 119)⟩,Z3758⟩,⟨⟨(R u4 Z557 4),(R (R Z5172 u86 86) u112 112),(R u4 Z557 4),(R u4 Z557 4)⟩,⟨Z1566,Z5862,Z1566,Z1566⟩,⟨(R u121 Z2942 121),(R (R Z7696 u30 30) u64 64),(R u121 Z2942 121),(R u121 Z2942 121)⟩,(R Z4136 u86 86)⟩,⟨⟨Z737,(R Z5301 u87 87),Z737,Z737⟩,⟨(R u104 (R u103 Z2008 103) 104),Z6294,(R u104 (R u103 Z2008 103) 104),(R u104 (R u103 Z2008 103) 104)⟩,(R Z3232 u64 64),(R Z4396 u112 112)⟩⟩,⟨⟨⟨(R u65 Z27 65),(R Z4946 u15 15),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R u53 Z1032 53),(R (R Z5489 u91 91) u112 112),(R u53 Z1032 53),(R u53 Z1032 53)⟩,⟨Z2346,(R (R Z6698 u46 46) u64 64),Z2346,Z2346⟩,Z3566⟩,⟨⟨(R (R Z328 u72 72) u87 87),(R Z5080 u86 86),(R (R Z328 u72 72) u87 87),(R (R Z328 u72 72) u87 87)⟩,⟨Z1346,(R Z5697 u102 102),Z1346,Z1346⟩,⟨(R u53 Z2735 53),(R Z7434 u30 30),(R u53 Z2735 53),(R u53 Z2735 53)⟩,Z3809⟩,⟨⟨Z618,(R Z5206 u87 87),Z618,Z618⟩,⟨Z1659,Z5998,Z1659,Z1659⟩,⟨Z2999,(R (R Z7759 u30 30) u46 46),Z2999,Z2999⟩,(R (R Z4194 u87 87) u91 91)⟩,⟨⟨Z754,(R (R Z5353 u102 102) u106 106),Z754,Z754⟩,⟨Z2145,Z6370,Z2145,Z2145⟩,Z3318,(R Z4512 u102 102)⟩⟩,⟨⟨⟨Z88,(R Z4971 u15 15),Z88,Z88⟩,⟨Z1151,(R Z5542 u106 106),Z1151,Z1151⟩,⟨Z2446,(R Z6972 u30 30),Z2446,Z2446⟩,Z3617⟩,⟨⟨(R u65 Z422 65),(R (R Z5105 u86 86) u106 106),(R u65 Z422 65),(R u65 Z422 65)⟩,⟨(R (R Z1441 u91 91) u96 96),(R Z5778 u106 106),(R (R Z1441 u91 91) u96 96),(R (R Z1441 u91 91) u96 96)⟩,⟨(R u53 Z2763 53),(R Z7522 u30 30),(R u53 Z2763 53),(R u53 Z2763 53)⟩,Z3876⟩,⟨⟨Z640,(R (R Z5228 u87 87) u112 112),Z640,Z640⟩,⟨(R (R Z1762 u100 100) u106 106),Z6074,(R (R Z1762 u100 100) u106 106),(R (R Z1762 u100 100) u106 106)⟩,⟨(R u124 Z3091 124),(R Z7827 u46 46),(R u124 Z3091 124),(R u124 Z3091 124)⟩,(R Z4256 u91 91)⟩,⟨⟨(R u65 Z849 65),Z5388,(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z2210,(R Z6446 u64 64),Z2210,Z2210⟩,Z3375,Z4632⟩⟩,⟨⟨⟨(R u68 Z159 68),(R (R Z5016 u15 15) u106 106),(R u68 Z159 68),(R u68 Z159 68)⟩,⟨(R u57 Z1250 57),Z5565,(R u57 Z1250 57),(R u57 Z1250 57)⟩,⟨Z2581,(R (R Z7036 u64 64) u116 116),Z2581,Z2581⟩,Z3713⟩,⟨⟨(R Z490 u106 106),(R (R Z5149 u86 86) u106 106),(R Z490 u106 106),(R Z490 u106 106)⟩,⟨Z1497,(R Z5817 u112 112),Z1497,Z1497⟩,⟨(R u57 Z2921 57),(R Z7642 u64 64),(R u57 Z2921 57),(R u57 Z2921 57)⟩,(R Z4068 u15 15)⟩,⟨⟨(R u78 Z693 78),(R (R Z5276 u87 87) u106 106),(R u78 Z693 78),(R u78 Z693 78)⟩,⟨(R u4 Z1838 4),Z6174,(R u4 Z1838 4),(R u4 Z1838 4)⟩,(R u121 (R u117 Z3149 117) 121),(R Z4340 u91 91)⟩,⟨⟨(R Z915 u86 86),(R (R Z5421 u91 91) u106 106),(R Z915 u86 86),(R Z915 u86 86)⟩,⟨Z2238,Z6502,Z2238,Z2238⟩,Z3425,Z4706⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),(R (R (R Z4927 u15 15) u87 87) u106 106),(R u1 Z13 1),(R u1 Z13 1)⟩,⟨(R u4 Z987 4),(R Z5473 u91 91),(R u4 Z987 4),(R u4 Z987 4)⟩,⟨(R Z2319 u46 46),(R Z6614 u46 46),(R Z2319 u46 46),(R Z2319 u46 46)⟩,Z3503⟩,⟨⟨(R u65 Z219 65),(R Z5049 u15 15),(R u65 Z219 65),(R u65 Z219 65)⟩,⟨Z1322,(R Z5675 u102 102),Z1322,Z1322⟩,⟨(R (R Z2691 u56 56) u60 60),(R (R Z7289 u46 46) u64 64),(R (R Z2691 u56 56) u60 60),(R (R Z2691 u56 56) u60 60)⟩,Z3775⟩,⟨⟨(R u4 Z564 4),(R Z5178 u86 86),(R u4 Z564 4),(R u4 Z564 4)⟩,⟨(R (R (R Z1600 u87 87) u91 91) u96 96),Z5935,(R (R (R Z1600 u87 87) u91 91) u96 96),(R (R (R Z1600 u87 87) u91 91) u96 96)⟩,⟨(R u57 Z2951 57),(R (R Z7729 u46 46) u64 64),(R u57 Z2951 57),(R u57 Z2951 57)⟩,(R Z4158 u86 86)⟩,⟨⟨Z741,(R Z5312 u87 87),Z741,Z741⟩,⟨Z2083,Z6318,Z2083,Z2083⟩,Z3237,Z4415⟩⟩,⟨⟨⟨(R u65 Z32 65),(R (R (R Z4954 u15 15) u91 91) u102 102),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u117 Z1069 117),(R Z5497 u91 91),(R u117 Z1069 117),(R u117 Z1069 117)⟩,⟨Z2401,(R Z6839 u30 30),Z2401,Z2401⟩,Z3575⟩,⟨⟨(R u4 Z345 4),(R Z5087 u86 86),(R u4 Z345 4),(R u4 Z345 4)⟩,⟨Z1358,(R Z5755 u106 106),Z1358,Z1358⟩,⟨(R u117 Z2740 117),(R (R Z7452 u30 30) u64 64),(R u117 Z2740 117),(R u117 Z2740 117)⟩,Z3835⟩,⟨⟨(R u78 Z626 78),(R (R (R Z5212 u87 87) u91 91) u106 106),(R u78 Z626 78),(R u78 Z626 78)⟩,⟨(R u65 Z1694 65),Z6018,(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨(R u57 Z3013 57),(R (R Z7767 u30 30) u64 64),(R u57 Z3013 57),(R u57 Z3013 57)⟩,(R (R Z4206 u87 87) u102 102)⟩,⟨⟨Z758,(R Z5358 u102 102),Z758,Z758⟩,⟨Z2156,(R Z6394 u116 116),Z2156,Z2156⟩,Z3331,(R Z4566 u106 106)⟩⟩,⟨⟨⟨(R u4 (R u1 Z92 1) 4),(R Z4978 u15 15),(R u4 (R u1 Z92 1) 4),(R u4 (R u1 Z92 1) 4)⟩,⟨Z1182,(R Z5546 u106 106),Z1182,Z1182⟩,⟨(R (R (R Z2475 u40 40) u46 46) u64 64),(R Z6992 u30 30),(R (R (R Z2475 u40 40) u46 46) u64 64),(R (R (R Z2475 u40 40) u46 46) u64 64)⟩,Z3641⟩,⟨⟨(R u65 Z430 65),(R Z5109 u86 86),(R u65 Z430 65),(R u65 Z430 65)⟩,⟨(R Z1470 u30 30),(R Z5789 u112 112),(R Z1470 u30 30),(R Z1470 u30 30)⟩,⟨(R u53 Z2817 53),(R (R Z7563 u46 46) u64 64),(R u53 Z2817 53),(R u53 Z2817 53)⟩,Z3880⟩,⟨⟨(R u78 Z679 78),(R Z5234 u87 87),(R u78 Z679 78),(R u78 Z679 78)⟩,⟨(R Z1787 u39 39),(R Z6100 u64 64),(R Z1787 u39 39),(R Z1787 u39 39)⟩,⟨(R u124 (R Z3100 u116 116) 124),(R Z7847 u64 64),(R u124 (R Z3100 u116 116) 124),(R u124 (R Z3100 u116 116) 124)⟩,(R Z4288 u112 112)⟩,⟨⟨Z864,Z5392,Z864,Z864⟩,⟨Z2220,Z6462,Z2220,Z2220⟩,Z3384,(R Z4656 u112 112)⟩⟩,⟨⟨⟨(R u68 Z166 68),(R (R Z5022 u15 15) u112 112),(R u68 Z166 68),(R u68 Z166 68)⟩,⟨(R u121 Z1271 121),(R Z5571 u112 112),(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨(R Z2607 u116 116),(R Z7128 u30 30),(R Z2607 u116 116),(R Z2607 u116 116)⟩,Z3725⟩,⟨⟨(R Z518 u15 15),(R (R Z5155 u86 86) u106 106),(R Z518 u15 15),(R Z518 u15 15)⟩,⟨Z1533,Z5823,Z1533,Z1533⟩,⟨(R u57 Z2929 57),(R Z7656 u46 46),(R u57 Z2929 57),(R u57 Z2929 57)⟩,(R Z4092 u15 15)⟩,⟨⟨(R u78 Z697 78),(R Z5283 u87 87),(R u78 Z697 78),(R u78 Z697 78)⟩,⟨(R u53 Z1888 53),Z6202,(R u53 Z1888 53),(R u53 Z1888 53)⟩,(R (R (R Z3181 u30 30) u46 46) u64 64),(R Z4352 u91 91)⟩,⟨⟨Z938,(R Z5426 u91 91),Z938,Z938⟩,⟨Z2242,(R Z6526 u116 116),Z2242,Z2242⟩,Z3441,Z4732⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R (R Z4931 u15 15) u87 87),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R u68 Z1002 68),(R Z5479 u91 91),(R u68 Z1002 68),(R u68 Z1002 68)⟩,⟨Z2325,Z6634,Z2325,Z2325⟩,Z3530⟩,⟨⟨(R Z249 u14 14),(R (R Z5064 u86 86) u87 87),(R Z249 u14 14),(R Z249 u14 14)⟩,⟨Z1330,(R Z5681 u102 102),Z1330,Z1330⟩,⟨(R u53 Z2724 53),(R (R Z7358 u30 30) u46 46),(R u53 Z2724 53),(R u53 Z2724 53)⟩,Z3789⟩,⟨⟨(R u68 Z581 68),(R Z5192 u86 86),(R u68 Z581 68),(R u68 Z581 68)⟩,⟨(R (R (R Z1604 u87 87) u91 91) u96 96),Z5966,(R (R (R Z1604 u87 87) u91 91) u96 96),(R (R (R Z1604 u87 87) u91 91) u96 96)⟩,⟨(R u57 Z2955 57),(R (R Z7737 u30 30) u46 46),(R u57 Z2955 57),(R u57 Z2955 57)⟩,(R Z4166 u86 86)⟩,⟨⟨Z746,(R Z5321 u91 91),Z746,Z746⟩,⟨(R u121 Z2121 121),Z6338,(R u121 Z2121 121),(R u121 Z2121 121)⟩,(R Z3259 u119 119),(R (R Z4474 u102 102) u106 106)⟩⟩,⟨⟨⟨(R u4 (R u1 Z36 1) 4),(R (R (R Z4959 u15 15) u91 91) u112 112),(R u4 (R u1 Z36 1) 4),(R u4 (R u1 Z36 1) 4)⟩,⟨(R Z1100 u30 30),(R (R Z5522 u102 102) u106 106),(R Z1100 u30 30),(R Z1100 u30 30)⟩,⟨Z2413,(R Z6900 u64 64),Z2413,Z2413⟩,Z3591⟩,⟨⟨(R u1 Z389 1),(R (R Z5093 u86 86) u91 91),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨Z1394,(R Z5762 u106 106),Z1394,Z1394⟩,⟨(R u117 Z2751 117),(R Z7467 u64 64),(R u117 Z2751 117),(R u117 Z2751 117)⟩,Z3841⟩,⟨⟨(R u78 Z631 78),(R (R Z5216 u87 87) u91 91),(R u78 Z631 78),(R u78 Z631 78)⟩,⟨Z1712,Z6042,Z1712,Z1712⟩,⟨(R u124 (R u121 Z3027 121) 124),(R Z7787 u46 46),(R u124 (R u121 Z3027 121) 124),(R u124 (R u121 Z3027 121) 124)⟩,(R (R Z4228 u87 87) u112 112)⟩,⟨⟨(R u78 Z785 78),(R Z5374 u106 106),(R u78 Z785 78),(R u78 Z785 78)⟩,⟨(R Z2161 u46 46),(R Z6410 u30 30),(R Z2161 u46 46),(R Z2161 u46 46)⟩,Z3341,(R Z4588 u106 106)⟩⟩,⟨⟨⟨(R u68 (R u65 Z118 65) 68),(R (R (R Z4995 u15 15) u102 102) u112 112),(R u68 (R u65 Z118 65) 68),(R u68 (R u65 Z118 65) 68)⟩,⟨(R Z1205 u56 56),(R Z5552 u112 112),(R Z1205 u56 56),(R Z1205 u56 56)⟩,⟨(R u57 (R u53 Z2518 53) 57),(R Z7008 u64 64),(R u57 (R u53 Z2518 53) 57),(R u57 (R u53 Z2518 53) 57)⟩,Z3649⟩,⟨⟨Z450,(R (R Z5129 u86 86) u102 102),Z450,Z450⟩,⟨Z1475,(R Z5796 u112 112),Z1475,Z1475⟩,⟨(R u120 Z2900 120),(R Z7588 u30 30),(R u120 Z2900 120),(R u120 Z2900 120)⟩,Z3884⟩,⟨⟨(R u78 Z684 78),(R (R Z5252 u87 87) u102 102),(R u78 Z684 78),(R u78 Z684 78)⟩,⟨(R u103 Z1802 103),Z6122,(R u103 Z1802 103),(R u103 Z1802 103)⟩,(R u124 (R Z3104 u116 116) 124),Z4296⟩,⟨⟨Z888,(R Z5398 u112 112),Z888,Z888⟩,⟨Z2225,Z6482,Z2225,Z2225⟩,Z3412,(R Z4672 u112 112)⟩⟩,⟨⟨⟨(R u1 Z180 1),(R (R Z5029 u15 15) u112 112),(R u1 Z180 1),(R u1 Z180 1)⟩,⟨Z1288,Z5580,Z1288,Z1288⟩,⟨Z2611,(R Z7151 u64 64),Z2611,Z2611⟩,Z3732⟩,⟨⟨Z541,(R Z5159 u86 86),Z541,Z541⟩,⟨Z1553,Z5837,Z1553,Z1553⟩,⟨(R u121 Z2933 121),(R Z7672 u64 64),(R u121 Z2933 121),(R u121 Z2933 121)⟩,(R Z4104 u15 15)⟩,⟨⟨(R u78 Z701 78),(R Z5287 u87 87),(R u78 Z701 78),(R u78 Z701 78)⟩,⟨(R u117 (R u103 Z1913 103) 117),(R Z6226 u116 116),(R u117 (R u103 Z1913 103) 117),(R u117 (R u103 Z1913 103) 117)⟩,Z3200,(R Z4368 u91 91)⟩,⟨⟨(R (R Z964 u87 87) u91 91),(R (R Z5445 u91 91) u102 102),(R (R Z964 u87 87) u91 91),(R (R Z964 u87 87) u91 91)⟩,⟨Z2249,(R Z6538 u30 30),Z2249,Z2249⟩,Z3447,(R (R (R Z4909 u15 15) u86 86) u102 102)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R (R Z4942 u15 15) u106 106),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u68 Z1013 68),(R Z5483 u91 91),(R u68 Z1013 68),(R u68 Z1013 68)⟩,⟨Z2334,(R Z6674 u46 46),Z2334,Z2334⟩,Z3538⟩,⟨⟨(R (R Z303 u15 15) u39 39),(R (R Z5071 u86 86) u87 87),(R (R Z303 u15 15) u39 39),(R (R Z303 u15 15) u39 39)⟩,⟨Z1337,(R (R Z5688 u102 102) u112 112),Z1337,Z1337⟩,⟨(R u53 Z2728 53),(R (R Z7394 u46 46) u64 64),(R u53 Z2728 53),(R u53 Z2728 53)⟩,Z3799⟩,⟨⟨(R u68 Z590 68),(R Z5200 u87 87),(R u68 Z590 68),(R u68 Z590 68)⟩,⟨(R u32 Z1623 32),Z5982,(R u32 Z1623 32),(R u32 Z1623 32)⟩,⟨(R u124 (R u121 Z2976 121) 124),(R (R Z7744 u30 30) u46 46),(R u124 (R u121 Z2976 121) 124),(R u124 (R u121 Z2976 121) 124)⟩,(R Z4184 u86 86)⟩,⟨⟨Z750,(R Z5328 u102 102),Z750,Z750⟩,⟨(R u121 Z2128 121),Z6354,(R u121 Z2128 121),(R u121 Z2128 121)⟩,(R u120 Z3292 120),(R Z4490 u102 102)⟩⟩,⟨⟨⟨(R u68 (R u65 Z62 65) 68),(R (R Z4965 u15 15) u91 91),(R u68 (R u65 Z62 65) 68),(R u68 (R u65 Z62 65) 68)⟩,⟨Z1135,(R Z5526 u102 102),Z1135,Z1135⟩,⟨(R u103 Z2442 103),(R Z6958 u64 64),(R u103 Z2442 103),(R u103 Z2442 103)⟩,Z3596⟩,⟨⟨(R u1 Z404 1),(R (R Z5097 u86 86) u91 91),(R u1 Z404 1),(R u1 Z404 1)⟩,⟨(R u32 Z1400 32),(R (R Z5769 u106 106) u112 112),(R u32 Z1400 32),(R u32 Z1400 32)⟩,⟨(R u53 Z2759 53),Z7501,(R u53 Z2759 53),(R u53 Z2759 53)⟩,Z3868⟩,⟨⟨(R u78 Z635 78),(R (R Z5223 u87 87) u102 102),(R u78 Z635 78),(R u78 Z635 78)⟩,⟨Z1729,Z6058,Z1729,Z1729⟩,⟨(R u124 Z3084 124),(R Z7795 u64 64),(R u124 Z3084 124),(R u124 Z3084 124)⟩,(R Z4246 u87 87)⟩,⟨⟨Z833,(R Z5381 u106 106),Z833,Z833⟩,⟨Z2196,Z6430,Z2196,Z2196⟩,Z3355,Z4616⟩⟩,⟨⟨⟨(R u4 Z152 4),(R (R Z5001 u15 15) u102 102),(R u4 Z152 4),(R u4 Z152 4)⟩,⟨(R u57 Z1242 57),(R Z5559 u112 112),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨(R u121 (R u117 Z2550 117) 121),(R Z7030 u64 64),(R u121 (R u117 Z2550 117) 121),(R u121 (R u117 Z2550 117) 121)⟩,Z3677⟩,⟨⟨Z464,(R (R Z5133 u86 86) u102 102),Z464,Z464⟩,⟨Z1487,Z5806,Z1487,Z1487⟩,⟨(R u57 Z2914 57),(R Z7627 u46 46),(R u57 Z2914 57),(R u57 Z2914 57)⟩,(R (R Z4052 u15 15) u86 86)⟩,⟨⟨(R u78 Z688 78),(R (R Z5269 u87 87) u106 106),(R u78 Z688 78),(R u78 Z688 78)⟩,⟨(R u4 Z1827 4),Z6150,(R u4 Z1827 4),(R u4 Z1827 4)⟩,(R u57 (R u53 Z3123 53) 57),(R (R Z4322 u91 91) u102 102)⟩,⟨⟨Z905,Z5410,Z905,Z905⟩,⟨Z2234,(R Z6491 u64 64),Z2234,Z2234⟩,Z3418,Z4691⟩⟩,⟨⟨⟨(R u1 Z193 1),(R Z5035 u15 15),(R u1 Z193 1),(R u1 Z193 1)⟩,⟨(R Z1309 u30 30),(R (R (R Z5665 u102 102) u106 106) u112 112),(R Z1309 u30 30),(R Z1309 u30 30)⟩,⟨Z2635,(R Z7237 u64 64),Z2635,Z2635⟩,Z3738⟩,⟨⟨(R u4 Z548 4),(R Z5166 u86 86),(R u4 Z548 4),(R u4 Z548 4)⟩,⟨(R u32 Z1558 32),(R Z5845 u112 112),(R u32 Z1558 32),(R u32 Z1558 32)⟩,⟨(R u121 Z2937 121),(R (R Z7684 u46 46) u64 64),(R u121 Z2937 121),(R u121 Z2937 121)⟩,(R (R Z4122 u86 86) u87 87)⟩,⟨⟨Z733,(R (R Z5293 u87 87) u112 112),Z733,Z733⟩,⟨(R (R Z1945 u40 40) u46 46),Z6262,(R (R Z1945 u40 40) u46 46),(R (R Z1945 u40 40) u46 46)⟩,Z3207,(R Z4382 u106 106)⟩,⟨⟨Z970,(R (R Z5452 u91 91) u102 102),Z970,Z970⟩,⟨(R Z2266 u60 60),(R (R Z6566 u30 30) u64 64),(R Z2266 u60 60),(R Z2266 u60 60)⟩,Z3472,(R (R (R Z4914 u15 15) u86 86) u112 112)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z10 1),(R (R Z4921 u15 15) u87 87),(R u1 Z10 1),(R u1 Z10 1)⟩,⟨(R u4 Z982 4),(R (R Z5467 u91 91) u106 106),(R u4 Z982 4),(R u4 Z982 4)⟩,⟨Z2310,(R Z6594 u116 116),Z2310,Z2310⟩,Z3495⟩,⟨⟨(R u65 Z212 65),(R Z5042 u15 15),(R u65 Z212 65),(R u65 Z212 65)⟩,⟨Z1316,(R Z5672 u102 102),Z1316,Z1316⟩,⟨(R (R Z2662 u116 116) u119 119),(R Z7274 u46 46),(R (R Z2662 u116 116) u119 119),(R (R Z2662 u116 116) u119 119)⟩,Z3759⟩,⟨⟨(R u4 Z560 4),(R (R Z5173 u86 86) u112 112),(R u4 Z560 4),(R u4 Z560 4)⟩,⟨Z1568,Z5868,Z1568,Z1568⟩,⟨(R u121 Z2943 121),(R Z7704 u64 64),(R u121 Z2943 121),(R u121 Z2943 121)⟩,(R (R Z4142 u86 86) u102 102)⟩,⟨⟨Z738,(R Z5302 u87 87),Z738,Z738⟩,⟨(R u104 (R u103 Z2010 103) 104),Z6298,(R u104 (R u103 Z2010 103) 104),(R u104 (R u103 Z2010 103) 104)⟩,(R Z3233 u64 64),Z4398⟩⟩,⟨⟨⟨(R u65 Z29 65),(R Z4950 u15 15),(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R u53 Z1038 53),(R (R Z5492 u91 91) u112 112),(R u53 Z1038 53),(R u53 Z1038 53)⟩,⟨Z2347,(R (R Z6710 u64 64) u116 116),Z2347,Z2347⟩,Z3568⟩,⟨⟨(R u4 Z335 4),(R (R Z5081 u86 86) u112 112),(R u4 Z335 4),(R u4 Z335 4)⟩,⟨Z1347,(R Z5700 u102 102),Z1347,Z1347⟩,⟨(R u53 Z2736 53),(R Z7443 u64 64),(R u53 Z2736 53),(R u53 Z2736 53)⟩,Z3823⟩,⟨⟨Z619,(R Z5207 u87 87),Z619,Z619⟩,⟨(R u1 Z1663 1),Z6002,(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R u57 Z3010 57),(R (R Z7762 u30 30) u64 64),(R u57 Z3010 57),(R u57 Z3010 57)⟩,(R (R Z4196 u87 87) u91 91)⟩,⟨⟨Z755,(R Z5354 u102 102),Z755,Z755⟩,⟨Z2150,Z6374,Z2150,Z2150⟩,Z3319,(R Z4556 u106 106)⟩⟩,⟨⟨⟨(R u4 (R u1 Z89 1) 4),(R (R Z4972 u15 15) u112 112),(R u4 (R u1 Z89 1) 4),(R u4 (R u1 Z89 1) 4)⟩,⟨Z1153,(R Z5543 u106 106),Z1153,Z1153⟩,⟨(R u103 Z2447 103),(R Z6978 u46 46),(R u103 Z2447 103),(R u103 Z2447 103)⟩,Z3619⟩,⟨⟨(R u65 Z424 65),(R Z5106 u86 86),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨Z1447,(R Z5781 u106 106),Z1447,Z1447⟩,⟨(R u120 (R u117 Z2780 117) 120),(R (R Z7530 u30 30) u64 64),(R u120 (R u117 Z2780 117) 120),(R u120 (R u117 Z2780 117) 120)⟩,Z3877⟩,⟨⟨Z641,(R Z5229 u87 87),Z641,Z641⟩,⟨(R (R (R Z1764 u100 100) u102 102) u106 106),(R Z6086 u46 46),(R (R (R Z1764 u100 100) u102 102) u106 106),(R (R (R Z1764 u100 100) u102 102) u106 106)⟩,⟨(R u124 Z3094 124),(R (R Z7829 u46 46) u64 64),(R u124 Z3094 124),(R u124 Z3094 124)⟩,(R Z4274 u106 106)⟩,⟨⟨(R u65 Z851 65),Z5389,(R u65 Z851 65),(R u65 Z851 65)⟩,⟨Z2212,Z6450,Z2212,Z2212⟩,Z3376,Z4644⟩⟩,⟨⟨⟨(R u68 Z161 68),(R (R Z5019 u15 15) u106 106),(R u68 Z161 68),(R u68 Z161 68)⟩,⟨(R u57 Z1251 57),(R Z5566 u112 112),(R u57 Z1251 57),(R u57 Z1251 57)⟩,⟨Z2582,(R Z7049 u46 46),Z2582,Z2582⟩,Z3718⟩,⟨⟨Z493,(R (R (R Z5150 u86 86) u106 106) u112 112),Z493,Z493⟩,⟨Z1498,(R Z5818 u112 112),Z1498,Z1498⟩,⟨(R u57 Z2922 57),(R Z7643 u30 30),(R u57 Z2922 57),(R u57 Z2922 57)⟩,(R (R Z4076 u15 15) u102 102)⟩,⟨⟨(R u78 Z694 78),(R Z5277 u87 87),(R u78 Z694 78),(R u78 Z694 78)⟩,⟨(R u53 Z1877 53),Z6182,(R u53 Z1877 53),(R u53 Z1877 53)⟩,Z3158,(R (R Z4344 u91 91) u112 112)⟩,⟨⟨(R Z916 u86 86),(R Z5423 u91 91),(R Z916 u86 86),(R Z916 u86 86)⟩,⟨Z2239,Z6506,Z2239,Z2239⟩,Z3427,Z4708⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),(R (R Z4928 u15 15) u87 87),(R u1 Z14 1),(R u1 Z14 1)⟩,⟨(R u4 Z989 4),(R (R Z5474 u91 91) u112 112),(R u4 Z989 4),(R u4 Z989 4)⟩,⟨(R Z2320 u46 46),Z6618,(R Z2320 u46 46),(R Z2320 u46 46)⟩,Z3505⟩,⟨⟨Z225,(R Z5056 u15 15),Z225,Z225⟩,⟨Z1325,(R Z5678 u102 102),Z1325,Z1325⟩,⟨(R (R Z2692 u56 56) u60 60),Z7327,(R (R Z2692 u56 56) u60 60),(R (R Z2692 u56 56) u60 60)⟩,Z3778⟩,⟨⟨(R u68 Z574 68),(R Z5181 u86 86),(R u68 Z574 68),(R u68 Z574 68)⟩,⟨(R (R (R Z1601 u87 87) u91 91) u96 96),Z5954,(R (R (R Z1601 u87 87) u91 91) u96 96),(R (R (R Z1601 u87 87) u91 91) u96 96)⟩,⟨(R u57 Z2952 57),(R Z7733 u30 30),(R u57 Z2952 57),(R u57 Z2952 57)⟩,(R Z4160 u86 86)⟩,⟨⟨Z742,(R Z5318 u91 91),Z742,Z742⟩,⟨(R u57 Z2086 57),Z6322,(R u57 Z2086 57),(R u57 Z2086 57)⟩,Z3247,Z4416⟩⟩,⟨⟨⟨(R u65 Z33 65),(R (R (R Z4956 u15 15) u91 91) u106 106),(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z1088,(R Z5498 u91 91),Z1088,Z1088⟩,⟨Z2402,(R (R Z6847 u30 30) u64 64),Z2402,Z2402⟩,Z3577⟩,⟨⟨(R u4 Z346 4),(R (R Z5088 u86 86) u91 91),(R u4 Z346 4),(R u4 Z346 4)⟩,⟨Z1359,(R Z5759 u106 106),Z1359,Z1359⟩,⟨(R u117 Z2741 117),(R Z7457 u46 46),(R u117 Z2741 117),(R u117 Z2741 117)⟩,Z3837⟩,⟨⟨(R u78 Z627 78),(R (R Z5213 u87 87) u91 91),(R u78 Z627 78),(R u78 Z627 78)⟩,⟨(R u65 Z1700 65),(R Z6022 u116 116),(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨(R u57 Z3014 57),(R (R (R Z7768 u30 30) u64 64) u116 116),(R u57 Z3014 57),(R u57 Z3014 57)⟩,(R (R Z4214 u87 87) u106 106)⟩,⟨⟨(R u32 Z777 32),(R Z5361 u102 102),(R u32 Z777 32),(R u32 Z777 32)⟩,⟨(R Z2157 u46 46),(R Z6398 u64 64),(R Z2157 u46 46),(R Z2157 u46 46)⟩,Z3335,(R Z4567 u106 106)⟩⟩,⟨⟨⟨(R u68 (R u65 Z115 65) 68),(R (R (R Z4992 u15 15) u102 102) u106 106),(R u68 (R u65 Z115 65) 68),(R u68 (R u65 Z115 65) 68)⟩,⟨(R u32 Z1184 32),(R Z5549 u106 106),(R u32 Z1184 32),(R u32 Z1184 32)⟩,⟨(R (R Z2477 u46 46) u64 64),(R (R Z6997 u30 30) u46 46),(R (R Z2477 u46 46) u64 64),(R (R Z2477 u46 46) u64 64)⟩,Z3642⟩,⟨⟨(R u65 Z431 65),(R Z5110 u86 86),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨(R Z1471 u30 30),Z5790,(R Z1471 u30 30),(R Z1471 u30 30)⟩,⟨(R u53 Z2819 53),(R Z7568 u30 30),(R u53 Z2819 53),(R u53 Z2819 53)⟩,Z3881⟩,⟨⟨(R u78 Z680 78),(R (R (R Z5248 u87 87) u102 102) u106 106),(R u78 Z680 78),(R u78 Z680 78)⟩,⟨(R Z1788 u39 39),Z6110,(R Z1788 u39 39),(R Z1788 u39 39)⟩,⟨(R u124 Z3101 124),(R (R Z7849 u46 46) u116 116),(R u124 Z3101 124),(R u124 Z3101 124)⟩,Z4290⟩,⟨⟨Z882,Z5395,Z882,Z882⟩,⟨Z2221,Z6466,Z2221,Z2221⟩,Z3385,(R Z4668 u112 112)⟩⟩,⟨⟨⟨(R u68 Z171 68),(R Z5023 u15 15),(R u68 Z171 68),(R u68 Z171 68)⟩,⟨(R u121 Z1279 121),Z5575,(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨(R Z2608 u116 116),(R (R Z7133 u30 30) u46 46),(R Z2608 u116 116),(R Z2608 u116 116)⟩,Z3726⟩,⟨⟨Z526,(R (R Z5156 u86 86) u106 106),Z526,Z526⟩,⟨(R u78 Z1536 78),Z5826,(R u78 Z1536 78),(R u78 Z1536 78)⟩,⟨(R u121 Z2930 121),(R Z7659 u64 64),(R u121 Z2930 121),(R u121 Z2930 121)⟩,(R (R Z4096 u15 15) u112 112)⟩,⟨⟨(R u78 Z698 78),(R Z5284 u87 87),(R u78 Z698 78),(R u78 Z698 78)⟩,⟨(R u53 Z1891 53),Z6206,(R u53 Z1891 53),(R u53 Z1891 53)⟩,(R (R (R Z3182 u30 30) u46 46) u64 64),(R Z4362 u91 91)⟩,⟨⟨Z940,(R Z5429 u91 91),Z940,Z940⟩,⟨Z2243,(R Z6530 u64 64),Z2243,Z2243⟩,Z3443,(R (R (R Z4904 u15 15) u86 86) u87 87)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R (R Z4935 u15 15) u87 87),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R u68 Z1004 68),(R Z5480 u91 91),(R u68 Z1004 68),(R u68 Z1004 68)⟩,⟨Z2326,(R Z6638 u46 46),Z2326,Z2326⟩,Z3531⟩,⟨⟨(R Z250 u14 14),(R (R Z5065 u86 86) u87 87),(R Z250 u14 14),(R Z250 u14 14)⟩,⟨Z1331,(R Z5682 u102 102),Z1331,Z1331⟩,⟨(R u53 Z2725 53),(R (R Z7361 u30 30) u64 64),(R u53 Z2725 53),(R u53 Z2725 53)⟩,Z3793⟩,⟨⟨(R u68 Z586 68),(R (R Z5193 u87 87) u91 91),(R u68 Z586 68),(R u68 Z586 68)⟩,⟨(R u32 Z1611 32),Z5970,(R u32 Z1611 32),(R u32 Z1611 32)⟩,⟨(R u57 Z2956 57),(R Z7738 u30 30),(R u57 Z2956 57),(R u57 Z2956 57)⟩,(R Z4168 u86 86)⟩,⟨⟨Z747,(R Z5322 u91 91),Z747,Z747⟩,⟨(R u121 Z2123 121),(R Z6342 u116 116),(R u121 Z2123 121),(R u121 Z2123 121)⟩,Z3260,(R (R Z4476 u102 102) u106 106)⟩⟩,⟨⟨⟨(R u4 (R u1 Z37 1) 4),(R (R Z4960 u15 15) u91 91),(R u4 (R u1 Z37 1) 4),(R u4 (R u1 Z37 1) 4)⟩,⟨(R Z1101 u30 30),(R Z5523 u102 102),(R Z1101 u30 30),(R Z1101 u30 30)⟩,⟨(R u103 Z2438 103),(R Z6913 u46 46),(R u103 Z2438 103),(R u103 Z2438 103)⟩,Z3593⟩,⟨⟨(R u1 Z392 1),(R (R Z5094 u86 86) u91 91),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨(R u32 Z1395 32),(R Z5763 u106 106),(R u32 Z1395 32),(R u32 Z1395 32)⟩,⟨(R (R u117 Z2752 117) u119 119),(R Z7482 u64 64),(R (R u117 Z2752 117) u119 119),(R (R u117 Z2752 117) u119 119)⟩,Z3854⟩,⟨⟨(R u78 Z632 78),(R (R Z5217 u87 87) u91 91),(R u78 Z632 78),(R u78 Z632 78)⟩,⟨Z1720,Z6046,Z1720,Z1720⟩,⟨(R u124 (R u121 Z3028 121) 124),(R Z7790 u64 64),(R u124 (R u121 Z3028 121) 124),(R u124 (R u121 Z3028 121) 124)⟩,(R Z4230 u87 87)⟩,⟨⟨(R (R (R Z809 u72 72) u96 96) u112 112),(R (R Z5375 u106 106) u112 112),(R (R (R Z809 u72 72) u96 96) u112 112),(R (R (R Z809 u72 72) u96 96) u112 112)⟩,⟨(R Z2162 u46 46),Z6414,(R Z2162 u46 46),(R Z2162 u46 46)⟩,Z3351,Z4592⟩⟩,⟨⟨⟨(R u4 Z144 4),(R (R Z4996 u15 15) u102 102),(R u4 Z144 4),(R u4 Z144 4)⟩,⟨(R (R (R (R Z1229 u72 72) u86 86) u87 87) u96 96),Z5554,(R (R (R (R Z1229 u72 72) u86 86) u87 87) u96 96),(R (R (R (R Z1229 u72 72) u86 86) u87 87) u96 96)⟩,⟨(R u57 (R u53 Z2525 53) 57),(R Z7015 u64 64),(R u57 (R u53 Z2525 53) 57),(R u57 (R u53 Z2525 53) 57)⟩,Z3651⟩,⟨⟨Z456,(R (R Z5130 u86 86) u102 102),Z456,Z456⟩,⟨Z1476,(R Z5800 u112 112),Z1476,Z1476⟩,⟨(R u120 (R u104 Z2901 104) 120),(R (R Z7596 u30 30) u64 64),(R u120 (R u104 Z2901 104) 120),(R u120 (R u104 Z2901 104) 120)⟩,Z3885⟩,⟨⟨(R u78 Z685 78),(R (R Z5256 u87 87) u102 102),(R u78 Z685 78),(R u78 Z685 78)⟩,⟨(R u103 Z1808 103),(R Z6130 u30 30),(R u103 Z1808 103),(R u103 Z1808 103)⟩,(R u57 (R u53 Z3110 53) 57),Z4308⟩,⟨⟨Z892,(R Z5401 u112 112),Z892,Z892⟩,⟨Z2228,(R Z6486 u116 116),Z2228,Z2228⟩,Z3413,Z4674⟩⟩,⟨⟨⟨(R u1 Z181 1),(R Z5030 u15 15),(R u1 Z181 1),(R u1 Z181 1)⟩,⟨Z1291,Z5586,Z1291,Z1291⟩,⟨Z2613,(R (R Z7169 u46 46) u64 64),Z2613,Z2613⟩,Z3733⟩,⟨⟨(R Z543 u91 91),(R Z5163 u86 86),(R Z543 u91 91),(R Z543 u91 91)⟩,⟨(R u32 Z1554 32),(R Z5838 u112 112),(R u32 Z1554 32),(R u32 Z1554 32)⟩,⟨(R u121 Z2934 121),(R Z7678 u46 46),(R u121 Z2934 121),(R u121 Z2934 121)⟩,(R Z4116 u15 15)⟩,⟨⟨(R u78 Z702 78),(R Z5290 u87 87),(R u78 Z702 78),(R u78 Z702 78)⟩,⟨(R u117 Z1914 117),Z6238,(R u117 Z1914 117),(R u117 Z1914 117)⟩,Z3204,(R Z4373 u102 102)⟩,⟨⟨(R Z967 u91 91),(R (R (R Z5447 u91 91) u102 102) u112 112),(R Z967 u91 91),(R Z967 u91 91)⟩,⟨Z2253,(R Z6550 u30 30),Z2253,Z2253⟩,Z3469,(R (R (R Z4911 u15 15) u86 86) u106 106)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R Z4943 u15 15),(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R Z1018 u116 116),(R Z5486 u91 91),(R Z1018 u116 116),(R Z1018 u116 116)⟩,⟨Z2342,(R Z6682 u116 116),Z2342,Z2342⟩,Z3540⟩,⟨⟨(R Z304 u39 39),(R (R Z5072 u86 86) u87 87),(R Z304 u39 39),(R Z304 u39 39)⟩,⟨Z1338,(R (R Z5691 u102 102) u112 112),Z1338,Z1338⟩,⟨(R u53 Z2729 53),Z7406,(R u53 Z2729 53),(R u53 Z2729 53)⟩,Z3801⟩,⟨⟨(R u68 Z592 68),(R (R Z5201 u87 87) u112 112),(R u68 Z592 68),(R u68 Z592 68)⟩,⟨(R (R u32 (R Z1628 u30 30) 32) u64 64),Z5986,(R (R u32 (R Z1628 u30 30) 32) u64 64),(R (R u32 (R Z1628 u30 30) 32) u64 64)⟩,⟨(R u121 Z2977 121),(R (R Z7747 u30 30) u64 64),(R u121 Z2977 121),(R u121 Z2977 121)⟩,(R Z4186 u86 86)⟩,⟨⟨Z751,Z5332,Z751,Z751⟩,⟨(R Z2131 u106 106),Z6358,(R Z2131 u106 106),(R Z2131 u106 106)⟩,(R u124 (R u120 Z3295 120) 124),(R Z4508 u102 102)⟩⟩,⟨⟨⟨(R u68 (R u65 Z63 65) 68),(R (R Z4967 u15 15) u102 102),(R u68 (R u65 Z63 65) 68),(R u68 (R u65 Z63 65) 68)⟩,⟨Z1137,(R Z5527 u102 102),Z1137,Z1137⟩,⟨Z2443,(R Z6961 u30 30),Z2443,Z2443⟩,Z3613⟩,⟨⟨(R u65 Z415 65),(R (R Z5100 u86 86) u91 91),(R u65 Z415 65),(R u65 Z415 65)⟩,⟨(R Z1418 u60 60),(R (R Z5772 u106 106) u112 112),(R Z1418 u60 60),(R Z1418 u60 60)⟩,⟨(R u53 Z2760 53),(R Z7502 u30 30),(R u53 Z2760 53),(R u53 Z2760 53)⟩,Z3873⟩,⟨⟨Z637,(R (R Z5225 u87 87) u106 106),Z637,Z637⟩,⟨Z1734,(R Z6062 u30 30),Z1734,Z1734⟩,⟨(R u124 Z3085 124),(R Z7802 u64 64),(R u124 Z3085 124),(R u124 Z3085 124)⟩,(R Z4248 u87 87)⟩,⟨⟨(R u65 Z840 65),Z5382,(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z2197,(R Z6434 u46 46),Z2197,Z2197⟩,Z3357,Z4620⟩⟩,⟨⟨⟨(R u4 Z154 4),(R (R Z5012 u15 15) u106 106),(R u4 Z154 4),(R u4 Z154 4)⟩,⟨(R u57 Z1244 57),Z5560,(R u57 Z1244 57),(R u57 Z1244 57)⟩,⟨(R u121 (R u117 Z2551 117) 121),(R Z7031 u46 46),(R u121 (R u117 Z2551 117) 121),(R u121 (R u117 Z2551 117) 121)⟩,Z3707⟩,⟨⟨(R Z466 u14 14),(R (R Z5136 u86 86) u102 102),(R Z466 u14 14),(R Z466 u14 14)⟩,⟨Z1490,Z5809,Z1490,Z1490⟩,⟨(R u57 Z2917 57),(R (R Z7629 u46 46) u64 64),(R u57 Z2917 57),(R u57 Z2917 57)⟩,(R (R Z4056 u15 15) u87 87)⟩,⟨⟨(R u78 Z690 78),(R (R (R Z5270 u87 87) u106 106) u112 112),(R u78 Z690 78),(R u78 Z690 78)⟩,⟨(R u4 Z1828 4),(R Z6154 u46 46),(R u4 Z1828 4),(R u4 Z1828 4)⟩,(R u121 (R u117 Z3136 117) 121),(R (R Z4324 u91 91) u102 102)⟩,⟨⟨(R Z911 u86 86),Z5411,(R Z911 u86 86),(R Z911 u86 86)⟩,⟨Z2235,(R Z6492 u64 64),Z2235,Z2235⟩,Z3420,Z4692⟩⟩,⟨⟨⟨(R u65 Z202 65),(R (R Z5036 u15 15) u112 112),(R u65 Z202 65),(R u65 Z202 65)⟩,⟨(R Z1310 u30 30),(R (R Z5666 u102 102) u106 106),(R Z1310 u30 30),(R Z1310 u30 30)⟩,⟨Z2639,(R Z7248 u30 30),Z2639,Z2639⟩,Z3739⟩,⟨⟨(R u4 Z551 4),(R Z5167 u86 86),(R u4 Z551 4),(R u4 Z551 4)⟩,⟨(R u32 Z1560 32),(R Z5846 u112 112),(R u32 Z1560 32),(R u32 Z1560 32)⟩,⟨(R u121 Z2938 121),(R Z7686 u64 64),(R u121 Z2938 121),(R u121 Z2938 121)⟩,(R (R Z4124 u86 86) u87 87)⟩,⟨⟨Z734,(R (R Z5296 u87 87) u112 112),Z734,Z734⟩,⟨(R (R Z1948 u40 40) u46 46),Z6266,(R (R Z1948 u40 40) u46 46),(R (R Z1948 u40 40) u46 46)⟩,Z3209,(R Z4384 u106 106)⟩,⟨⟨(R u4 Z973 4),(R (R Z5453 u91 91) u102 102),(R u4 Z973 4),(R u4 Z973 4)⟩,⟨(R Z2267 u60 60),(R (R Z6568 u30 30) u64 64),(R Z2267 u60 60),(R Z2267 u60 60)⟩,Z3477,(R (R Z4915 u15 15) u86 86)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p22357 ok22357)
