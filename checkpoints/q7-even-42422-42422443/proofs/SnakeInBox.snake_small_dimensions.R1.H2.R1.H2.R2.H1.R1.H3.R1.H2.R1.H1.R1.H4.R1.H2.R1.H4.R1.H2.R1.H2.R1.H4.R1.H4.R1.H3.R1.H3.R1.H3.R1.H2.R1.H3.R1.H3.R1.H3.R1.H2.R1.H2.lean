import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H3_R1_H2_R1_H3_R1_H3_R1_H3_R1_H2_R1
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
private def s26768 : Store4 := (node (node (node (node (node (node (lf 155655) (lf 3359103) (lf 155655) (lf 155655)) (node (lf 6862972516324592599178) (lf 9150620983040286703660) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 15638012103) (lf 1130507970812559392) (lf 15638012103) (lf 15638012103)) (node (lf 8389501029) (lf 990874387568066582) (lf 8389501029) (lf 8389501029))) (node (node (lf 13624270987) (lf 1116992772072472630) (lf 13624270987) (lf 13624270987)) (node (lf 11879686289) (lf 9150611980239078457396) (lf 11879686289) (lf 11879686289)) (node (lf 13893165199) (lf 7010429357724455305228) (lf 13893165199) (lf 13893165199)) (node (lf 8389566565) (lf 8117360113933724549152) (lf 8389566565) (lf 8389566565))) (node (node (lf 10182728842672787832836) (lf 810742494416699420) (lf 10182728842672787832836) (lf 10182728842672787832836)) (node (lf 103916399648939) (lf 9150620990736868098106) (lf 103916399648939) (lf 103916399648939)) (node (lf 1777753) (lf 5903624714399380570126) (lf 1777753) (lf 1777753)) (node (lf 3416479) (lf 990900775847247928) (lf 3416479) (lf 3416479))) (node (node (lf 10805772432) (lf 1144031961552699420) (lf 10805772432) (lf 10805772432)) (node (lf 1144019321196298414) (lf 9372081032898448162936) (lf 1144019321196298414) (lf 1144019321196298414)) (node (lf 1859747) (lf 720660612706992148) (lf 1859747) (lf 1859747)) (lf 3350935))) (node (node (node (lf 1597603) (lf 126452763508764) (lf 1597603) (lf 1597603)) (node (lf 103915728511117) (lf 9297978763947629002798) (lf 103915728511117) (lf 103915728511117)) (node (lf 14698537163) (lf 1022421580158320678) (lf 14698537163) (lf 14698537163)) (node (lf 8523735143) (lf 846764701211131936) (lf 8523735143) (lf 8523735143))) (node (node (lf 5301739535) (lf 1135019265344110668) (lf 5301739535) (lf 5301739535)) (node (lf 1482805) (lf 7896125297933001785398) (lf 1482805) (lf 1482805)) (node (lf 14027432081) (lf 84671791038476) (lf 14027432081) (lf 14027432081)) (node (lf 16712130743) (lf 8560145022098342395936) (lf 16712130743) (lf 16712130743))) (node (node (lf 3825410071) (lf 963865983540641820) (lf 3825410071) (lf 3825410071)) (node (lf 33539064438813) (lf 9371909871923351961676) (lf 33539064438813) (lf 33539064438813)) (node (lf 12765696388745191374922) (lf 8117243010447808053262) (lf 12765696388745191374922) (lf 12765696388745191374922)) (node (lf 3244303) (lf 8117504248913009967172) (lf 3244303) (lf 3244303))) (node (node (lf 99517413531813) (lf 7895990184446622285868) (lf 99517413531813) (lf 99517413531813)) (node (lf 4094042145) (lf 1022405085873045518) (lf 4094042145) (lf 4094042145)) (node (lf 108203214782563297027211302) (lf 7010510426915794632724) (lf 108203214782563297027211302) (lf 108203214782563297027211302)) (lf 3408215))) (node (node (node (lf 1368199) (lf 1144008872278605868) (lf 1368199) (lf 1368199)) (node (lf 34637770711055) (lf 9150548926545760272430) (lf 34637770711055) (lf 34637770711055)) (node (lf 114912724082829) (lf 127558583386168) (lf 114912724082829) (lf 114912724082829)) (node (lf 16040730801) (lf 108861986488376) (lf 16040730801) (lf 16040730801))) (node (node (lf 2214731789) (lf 1135024762902249558) (lf 2214731789) (lf 2214731789)) (node (lf 34638441930791) (lf 9150566945342316298294) (lf 34638441930791) (lf 34638441930791)) (node (lf 14564352149) (lf 7010501415318493364236) (lf 14564352149) (lf 14564352149)) (node (lf 136905708339416) (lf 7231916401692590342182) (lf 136905708339416) (lf 136905708339416))) (node (node (lf 120409073868939) (lf 981884780365135900) (lf 120409073868939) (lf 120409073868939)) (node (lf 139100905971885) (lf 9298140911126400680014) (lf 139100905971885) (lf 139100905971885)) (node (lf 68725718491165) (lf 7231844330904412749838) (lf 68725718491165) (lf 68725718491165)) (lf 3178789)) (node (node (lf 6715398561535624495238) (lf 9150404810258172526636) (lf 6715398561535624495238) (lf 6715398561535624495238)) (node (lf 11953832472922519257092) (lf 1130507970007253012) (lf 11953832472922519257092) (lf 11953832472922519257092)) (node (lf 15638257833) (lf 792718206879268886) (lf 15638257833) (lf 15638257833)) (lf 3375461))) (node (node (node (lf 1646725) (lf 837768495663366196) (lf 1646725) (lf 1646725)) (node (lf 131404458745999) (lf 7896026217641687826484) (lf 131404458745999) (lf 131404458745999)) (node (lf 8707854109071898083468) (lf 1044959922616074328) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 679987) (lf 990910675612827736) (lf 679987) (lf 679987))) (node (node (lf 7674638256168252850316) (lf 1144039658604183652) (lf 7674638256168252850316) (lf 7674638256168252850316)) (node (lf 1107986125593821334) (lf 9150503897146556252218) (lf 1107986125593821334) (lf 1107986125593821334)) (node (lf 12618104419557713788950) (lf 936825693676175372) (lf 12618104419557713788950) (lf 12618104419557713788950)) (node (lf 8389566525) (lf 990888681219227696) (lf 8389566525) (lf 8389566525))) (node (node (lf 51131384569869) (lf 1035940071326973980) (lf 51131384569869) (lf 51131384569869)) (node (lf 1040447) (lf 9298185953719744233562) (lf 1040447) (lf 1040447)) (node (lf 1810649) (lf 7674692289463813898254) (lf 1810649) (lf 1810649)) (lf 3309873)) (node (node (lf 11879653541) (lf 9298086849239174463532) (lf 11879653541) (lf 11879653541)) (node (lf 8486466154191170060422) (lf 138001327013948) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 1958125) (lf 7969714098252183502870) (lf 1958125) (lf 1958125)) (lf 3391859)))) (node (node (node (node (lf 1138821) (lf 3473791) (lf 1138821) (lf 1138821)) (node (lf 33538393350157) (lf 9372080991117006307372) (lf 33538393350157) (lf 33538393350157)) (node (lf 14564335817) (lf 1022435873407041568) (lf 14564335817) (lf 14564335817)) (node (lf 8389500973) (lf 7305766419586253045782) (lf 8389500973) (lf 8389500973))) (node (node (lf 1155085) (lf 1144014369970962486) (lf 1155085) (lf 1155085)) (node (lf 3959857203) (lf 9372062981116543303732) (lf 3959857203) (lf 3959857203)) (node (lf 12396576851988690042896) (lf 6051207673089068548108) (lf 12396576851988690042896) (lf 12396576851988690042896)) (node (lf 8523817079) (lf 936836688792453152) (lf 8523817079) (lf 8523817079))) (node (node (lf 12147957909) (lf 927836086473162780) (lf 12147957909) (lf 12147957909)) (node (lf 105015911211163) (lf 9372062984415078187066) (lf 105015911211163) (lf 105015911211163)) (node (lf 1777879) (lf 7674512145478718750734) (lf 1777879) (lf 1777879)) (node (lf 3178761) (lf 7305766440476973973564) (lf 3178761) (lf 3178761))) (node (node (lf 11476967587) (lf 1117018059967332380) (lf 11476967587) (lf 11476967587)) (node (lf 1144019321196298414) (lf 1022407284762116108) (lf 1144019321196298414) (lf 1144019321196298414)) (node (lf 107598678076773038304280644) (lf 855768601528352788) (lf 107598678076773038304280644) (lf 107598678076773038304280644)) (lf 3260741))) (node (node (node (lf 303109) (lf 138547525812252) (lf 303109) (lf 303109)) (node (lf 130303739076749) (lf 7896125293534955274286) (lf 130303739076749) (lf 130303739076749)) (node (lf 8043708269824413548682) (lf 1044959919260631078) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 8523735087) (lf 936836693758705696) (lf 8523735087) (lf 8523735087))) (node (node (lf 113811198713999) (lf 1026933973664432206) (lf 113811198713999) (lf 113811198713999)) (node (lf 31339638464533) (lf 9150503894947532996662) (lf 31339638464533) (lf 31339638464533)) (node (lf 1728595) (lf 990876589812842508) (lf 1728595) (lf 1728595)) (node (lf 16577781975) (lf 7969885240535582031904) (lf 16577781975) (lf 16577781975))) (node (node (lf 5972893717) (lf 1116988373152940060) (lf 5972893717) (lf 5972893717)) (node (lf 4094074909) (lf 9371972922318135263308) (lf 4094074909) (lf 4094074909)) (node (lf 1558312547387064394) (lf 846761401870942222) (lf 1558312547387064394) (lf 1558312547387064394)) (node (lf 3162391) (lf 8560262142076933308496) (lf 3162391) (lf 3162391))) (node (node (lf 8412526037914533249156) (lf 9371729710346070769708) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 466993) (lf 1022420479036063758) (lf 466993) (lf 466993)) (node (lf 128108608413863) (lf 855765297222058004) (lf 128108608413863) (lf 128108608413863)) (lf 3178841))) (node (node (node (lf 598033) (lf 837765197128482862) (lf 598033) (lf 598033)) (node (lf 91277957943850287122137102) (lf 8486484154289517969454) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (node (lf 130306155323589) (lf 1022425979681292348) (lf 130306155323589) (lf 130306155323589)) (node (lf 15638077617) (lf 855787293628678204) (lf 15638077617) (lf 15638077617))) (node (node (lf 5436088337) (lf 1026940570868416602) (lf 5436088337) (lf 5436088337)) (node (lf 93696104730989123407855654) (lf 9150611981338590085174) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 14832836805) (lf 7231871351402665394188) (lf 14832836805) (lf 14832836805)) (node (lf 136905708339416) (lf 936839987327336486) (lf 136905708339416) (lf 136905708339416))) (node (node (lf 119859250946186) (lf 918836583665713180) (lf 119859250946186) (lf 119859250946186)) (node (lf 138551150198956) (lf 9298276019115222040654) (lf 138551150198956) (lf 138551150198956)) (node (lf 16980353243) (lf 8117288046444081840142) (lf 16980353243) (lf 16980353243)) (lf 3211559)) (node (node (lf 8486322024707295297670) (lf 9150422824656682041388) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 15369576645) (lf 124804905746454) (lf 15369576645) (lf 15369576645)) (node (lf 16712016073) (lf 882790199426842646) (lf 16712016073) (lf 16712016073)) (lf 3359079))) (node (node (node (lf 1384601) (lf 981883683739484212) (lf 1384601) (lf 1384601)) (node (lf 8781505959783715651726) (lf 9371765743541136310324) (lf 8781505959783715651726) (lf 8781505959783715651726)) (node (lf 12322920481182758551566) (lf 693632417335984140) (lf 12322920481182758551566) (lf 12322920481182758551566)) (node (lf 2023635) (lf 738678303577374752) (lf 2023635) (lf 2023635))) (node (node (lf 10134659219) (lf 1135033558861054054) (lf 10134659219) (lf 10134659219)) (node (lf 8120639543) (lf 8486430117691059191866) (lf 8120639543) (lf 8120639543)) (node (lf 119311441748119) (lf 7010609501709550452748) (lf 119311441748119) (lf 119311441748119)) (node (lf 139105000063196) (lf 7305793455477668479024) (lf 139105000063196) (lf 139105000063196))) (node (node (lf 2214780943) (lf 963883575726948380) (lf 2214780943) (lf 2214780943)) (node (lf 4228341807) (lf 9371981937213971415130) (lf 4228341807) (lf 4228341807)) (node (lf 1777825) (lf 7969849201842958352398) (lf 1777825) (lf 1777825)) (lf 3408183)) (node (node (lf 3154485291) (lf 8486466138791496826924) (lf 3154485291) (lf 3154485291)) (node (lf 5436416071) (lf 124808529657936) (lf 5436416071) (lf 5436416071)) (node (lf 1941675) (lf 7010510428015306260502) (lf 1941675) (lf 1941675)) (lf 3375481)))) (node (node (node (node (lf 1138823) (lf 98964972404764) (lf 1138823) (lf 1138823)) (node (lf 90673421238057828838834188) (lf 6863008546213539004462) (lf 90673421238057828838834188) (lf 90673421238057828838834188)) (node (lf 5302231115) (lf 124805576065060) (lf 5302231115) (lf 5302231115)) (node (lf 1941709) (lf 7674728322658879438870) (lf 1941709) (lf 1941709))) (node (node (lf 81000834017446539126980612) (lf 1116994971229945914) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 12148170915) (lf 7896044233139708969014) (lf 12148170915) (lf 12148170915)) (node (lf 14027448525) (lf 6936651388628737638412) (lf 14027448525) (lf 14027448525)) (node (lf 8523800663) (lf 7231970441589584003104) (lf 8523800663) (lf 8523800663))) (node (node (lf 819738705199775878) (lf 1035922479140667420) (lf 819738705199775878) (lf 819738705199775878)) (node (lf 9224218816401005428890) (lf 9150512914241415659596) (lf 9224218816401005428890) (lf 9224218816401005428890)) (node (lf 14564384921) (lf 5903633721598635327502) (lf 14564384921) (lf 14564384921)) (node (lf 3293449) (lf 7674728343549600366652) (lf 3293449) (lf 3293449))) (node (node (lf 1351717) (lf 1135033558256893980) (lf 1351717) (lf 1351717)) (node (lf 4228325425) (lf 1022421578413490188) (lf 4228325425) (lf 4228325425)) (node (lf 1062977070778040516) (lf 6936696429023057936404) (lf 1062977070778040516) (lf 1062977070778040516)) (lf 3457357))) (node (node (node (lf 1351813) (lf 810742499852582956) (lf 1351813) (lf 1351813)) (node (lf 8707655931444491223180) (lf 9298077843139431333934) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 42336231399437) (lf 1022425978875985968) (lf 42336231399437) (lf 42336231399437)) (node (lf 1958095) (lf 990882088310505508) (lf 1958095) (lf 1958095))) (node (node (lf 7600842263877932630150) (lf 1135020364721520718) (lf 7600842263877932630150) (lf 7600842263877932630150)) (node (lf 103915996995733) (lf 8043708257722201391158) (lf 103915996995733) (lf 103915996995733)) (node (lf 1728707) (lf 7010483400919983849484) (lf 1728707) (lf 1728707)) (node (lf 2039929) (lf 7010510435711887654948) (lf 2039929) (lf 2039929))) (node (node (lf 10268893333) (lf 1035926877187244060) (lf 10268893333) (lf 10268893333)) (node (lf 8389107741) (lf 9372062994310682837068) (lf 8389107741) (lf 8389107741)) (node (lf 14698569883) (lf 936833394418515982) (lf 14698569883) (lf 14698569883)) (lf 3391773)) (node (node (lf 88858040197222780681601030) (lf 9371756731943835041836) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 4765294659) (lf 1022431474152505358) (lf 4765294659) (lf 4765294659)) (node (lf 8781695141208057757862) (lf 990873288056438804) (lf 8781695141208057757862) (lf 8781695141208057757862)) (lf 3359067))) (node (node (node (lf 1106053) (lf 1035923580733145134) (lf 1106053) (lf 1106053)) (node (lf 105015240155303) (lf 8486529190285791756334) (lf 105015240155303) (lf 105015240155303)) (node (lf 121509793800333) (lf 1044959920871243838) (lf 121509793800333) (lf 121509793800333)) (node (lf 130857723101360) (lf 972880883940524092) (lf 130857723101360) (lf 130857723101360))) (node (node (lf 11879456911) (lf 1135026961791287386) (lf 11879456911) (lf 11879456911)) (node (lf 105015642841255) (lf 9298194941127789690934) (lf 105015642841255) (lf 105015642841255)) (node (lf 120960776290500) (lf 7231916387398939181068) (lf 120960776290500) (lf 120960776290500)) (node (lf 1007707) (lf 7231979452087373643814) (lf 1007707) (lf 1007707))) (node (node (lf 33537319477269) (lf 1026922976333217820) (lf 33537319477269) (lf 33537319477269)) (node (lf 4228341807) (lf 9298140915524447191126) (lf 4228341807) (lf 4228341807)) (node (lf 1794263) (lf 8117315068041846112270) (lf 1794263) (lf 1794263)) (lf 3440941)) (node (node (lf 3825541159) (lf 7896125292435443646508) (lf 3825541159) (lf 3825541159)) (node (lf 56630687948871) (lf 1022421579084578838) (lf 56630687948871) (lf 56630687948871)) (node (lf 893003) (lf 990876590483931158) (lf 893003) (lf 893003)) (lf 3539303))) (node (node (node (lf 1138699) (lf 1135006071070359604) (lf 1138699) (lf 1138699)) (node (lf 3288719405) (lf 7896125296833490157620) (lf 3288719405) (lf 3288719405)) (node (lf 114912858300559) (lf 7674485122781442850828) (lf 114912858300559) (lf 114912858300559)) (node (lf 2056371) (lf 6494001599448057430048) (lf 2056371) (lf 2056371))) (node (node (lf 10403111059) (lf 1135043454465704056) (lf 10403111059) (lf 10403111059)) (node (lf 94905178124558541550665770) (lf 9150548933142830039098) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (node (lf 119311441649815) (lf 7674701295563557027852) (lf 119311441649815) (lf 119311441649815)) (node (lf 14093884496544902529086) (lf 855787287454646328) (lf 14093884496544902529086) (lf 14093884496544902529086))) (node (node (lf 157234323783702) (lf 1117005965339246620) (lf 157234323783702) (lf 157234323783702)) (node (lf 69823216672815) (lf 9298194966416557129828) (lf 69823216672815) (lf 69823216672815)) (node (lf 14832771233) (lf 693636815919431700) (lf 14832771233) (lf 14832771233)) (lf 3178809)) (node (node (lf 11611234467) (lf 8412697176895033917484) (lf 11611234467) (lf 11611234467)) (node (lf 5973286981) (lf 127558583795816) (lf 5973286981) (lf 5973286981)) (node (lf 1958059) (lf 7010555464011580047382) (lf 1958059) (lf 1958059)) (lf 3219847)))) (node (node (node (node (lf 1335435) (lf 113254932381701) (lf 1335435) (lf 1335435)) (node (lf 95119232770189) (lf 8043600166933097791534) (lf 95119232770189) (lf 95119232770189)) (node (lf 13758980291) (lf 1044959919126413348) (lf 13758980291) (lf 13758980291)) (node (lf 15906676909) (lf 738678310154043424) (lf 15906676909) (lf 15906676909))) (node (node (lf 7527046280383705464964) (lf 1144016568994218042) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 12282388627) (lf 9150422830154240180278) (lf 12282388627) (lf 12282388627)) (node (lf 1712335) (lf 8117243009348296425484) (lf 1712335) (lf 1712335)) (node (lf 7986667575) (lf 7305766425083811184672) (lf 7986667575) (lf 7986667575))) (node (node (lf 963870385950048390) (lf 819750793317302300) (lf 963870385950048390) (lf 963870385950048390)) (node (lf 4094124077) (lf 8412679180088710447180) (lf 4094124077) (lf 4094124077)) (node (lf 16711884953) (lf 6936651389728249266190) (lf 16711884953) (lf 16711884953)) (node (lf 3244301) (lf 8117459209618201296958) (lf 3244301) (lf 3244301))) (node (node (lf 88255274414891845003001860) (lf 1144052852273938460) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 516129) (lf 1022435872064864268) (lf 516129) (lf 516129)) (node (lf 1892455) (lf 6125057704176870785044) (lf 1892455) (lf 1892455)) (lf 3178833))) (node (node (node (lf 319495) (lf 963864887183458348) (lf 319495) (lf 319495)) (node (lf 1433647) (lf 8412643134799017001006) (lf 1433647) (lf 1433647)) (node (lf 51132458639373) (lf 124807723647032) (lf 51132458639373) (lf 51132458639373)) (node (lf 17114718383) (lf 846773497304154160) (lf 17114718383) (lf 17114718383))) (node (node (lf 1140973581) (lf 1026938371710943318) (lf 1140973581) (lf 1140973581)) (node (lf 99517749035156) (lf 8412679167994082541622) (lf 99517749035156) (lf 99517749035156)) (node (lf 14430134419) (lf 8117288045344570212364) (lf 14430134419) (lf 14430134419)) (node (lf 8120901689) (lf 8560081973902582349860) (lf 8120901689) (lf 8120901689))) (node (node (lf 14563877013) (lf 837769590141796380) (lf 14563877013) (lf 14563877013)) (node (lf 68723570745373) (lf 9150548944137946316878) (lf 68723570745373) (lf 68723570745373)) (node (lf 1810525) (lf 6493974567954688507918) (lf 1810525) (lf 1810525)) (lf 3408159)) (node (node (lf 100617059360931) (lf 7896026213243641315372) (lf 100617059360931) (lf 100617059360931)) (node (lf 14161600707) (lf 1022407285298987028) (lf 14161600707) (lf 14161600707)) (node (lf 66527500754985) (lf 7674701299961603538964) (lf 66527500754985) (lf 66527500754985)) (lf 3490139))) (node (node (node (lf 1646727) (lf 1135002772669693998) (lf 1646727) (lf 1646727)) (node (lf 131403519221903) (lf 9372062977818008420398) (lf 131403519221903) (lf 131403519221903)) (node (lf 8117504253868195217548) (lf 1022438074846249028) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 958547) (lf 990896381961666622) (lf 958547) (lf 958547))) (node (node (lf 14026940557) (lf 1035953267547095140) (lf 14026940557) (lf 14026940557)) (node (lf 135802505322647) (lf 7600977394952135344186) (lf 135802505322647) (lf 135802505322647)) (node (lf 120960776175764) (lf 846753699786588172) (lf 120960776175764) (lf 120960776175764)) (node (lf 2056411) (lf 8117450189224807006246) (lf 2056411) (lf 2056411))) (node (node (lf 51131384602653) (lf 1144016568389681180) (lf 51131384602653) (lf 51131384602653)) (node (lf 516151) (lf 9298276023513268551766) (lf 516151) (lf 516151)) (node (lf 2089175) (lf 846754799298215950) (lf 2089175) (lf 2089175)) (lf 3408175)) (node (node (lf 7046897705) (lf 9150503889449974857772) (lf 7046897705) (lf 7046897705)) (node (lf 127007486189767) (lf 124805576867876) (lf 127007486189767) (lf 127007486189767)) (node (lf 811083) (lf 6936696430122569564182) (lf 811083) (lf 811083)) (lf 3539307))) (node (node (node (lf 11476770955) (lf 927841587722567734) (lf 11476770955) (lf 11476770955)) (node (lf 11879702701) (lf 9150548929844295155764) (lf 11879702701) (lf 11879702701)) (node (lf 131405666967695) (lf 693635715870916620) (lf 131405666967695) (lf 131405666967695)) (node (lf 1126035161941164210) (lf 792721499105919008) (lf 1126035161941164210) (lf 1126035161941164210))) (node (node (lf 14161240211) (lf 1144052852273938437) (lf 14161240211) (lf 14161240211)) (node (lf 11585104751532957909034) (lf 9298140900131284402234) (lf 11585104751532957909034) (lf 11585104751532957909034)) (node (lf 16577650887) (lf 8117540246923703418892) (lf 16577650887) (lf 16577650887)) (node (lf 8523849849) (lf 891817184522125368) (lf 8523849849) (lf 8523849849))) (node (node (lf 2214830105) (lf 1026938369496236060) (lf 2214830105) (lf 2214830105)) (node (lf 140200551866551) (lf 9372081021903331885156) (lf 140200551866551) (lf 140200551866551)) (node (lf 843875) (lf 6936651393026784149524) (lf 843875) (lf 843875)) (lf 3440955)) (node (node (lf 12550791339) (lf 8486529189186280128556) (lf 12550791339) (lf 12550791339)) (node (lf 7047159881) (lf 792721503602212896) (lf 7047159881) (lf 7047159881)) (node (lf 2056363) (lf 855766396733685782) (lf 2056363) (lf 2056363)) (lf 3441021))))) (node (node (node (node (node (lf 155659) (lf 3383707) (lf 155659) (lf 155659)) (node (lf 1417261) (lf 9371981911925203976236) (lf 1417261) (lf 1417261)) (node (lf 14027399365) (lf 1022424878290599968) (lf 14027399365) (lf 14027399365)) (node (lf 7315693645) (lf 7010609507207108591638) (lf 7315693645) (lf 7315693645))) (node (node (lf 11476885643) (lf 1135007170581987382) (lf 11476885643) (lf 11476885643)) (node (lf 797232803100295312) (lf 9371972909123995729972) (lf 797232803100295312) (lf 797232803100295312)) (node (lf 16040714383) (lf 8117234002149041668108) (lf 16040714383) (lf 16040714383)) (node (lf 8389566517) (lf 846764694902865952) (lf 8389566517) (lf 8389566517))) (node (node (lf 10182836929063844724740) (lf 819749693805658140) (lf 10182836929063844724740) (lf 10182836929063844724740)) (node (lf 103916399648923) (lf 9298194943326812946490) (lf 103916399648923) (lf 103916399648923)) (node (lf 1549287205854838808) (lf 666610813934665742) (lf 1549287205854838808) (lf 1549287205854838808)) (node (lf 3514795) (lf 990906273405468728) (lf 3514795) (lf 3514795))) (node (node (lf 1335331) (lf 1117012562409111580) (lf 1335331) (lf 1335331)) (node (lf 139650796044470) (lf 1022399588180606988) (lf 139650796044470) (lf 139650796044470)) (node (lf 1876069) (lf 747682210471264276) (lf 1876069) (lf 1876069)) (lf 3408193))) (node (node (node (lf 7158066364012550996100) (lf 126452897726492) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 130304812916909) (lf 9371765740242601426990) (lf 130304812916909) (lf 130304812916909)) (node (lf 13893197963) (lf 1022424878693253158) (lf 13893197963) (lf 13893197963)) (node (lf 7449927759) (lf 855771900465889312) (lf 7449927759) (lf 7449927759))) (node (node (lf 5301985295) (lf 1144026464464650316) (lf 5301985295) (lf 5301985295)) (node (lf 29140480991253) (lf 8043699250522946633782) (lf 29140480991253) (lf 29140480991253)) (node (lf 14027432081) (lf 846761401736724492) (lf 14027432081) (lf 14027432081)) (node (lf 17114783975) (lf 7674728328156437577760) (lf 17114783975) (lf 17114783975))) (node (node (lf 5972893719) (lf 981880382318559260) (lf 5972893719) (lf 5972893719)) (node (lf 68723570860077) (lf 9150566957436944203852) (lf 68723570860077) (lf 68723570860077)) (node (lf 1558312547454246994) (lf 720660612304338958) (lf 1558312547454246994) (lf 1558312547454246994)) (node (lf 3178773) (lf 8560226106682844512324) (lf 3178773) (lf 3178773))) (node (node (lf 125906229502117) (lf 8412499018511429255212) (lf 125906229502117) (lf 125906229502117)) (node (lf 499761) (lf 78071969808398) (lf 499761) (lf 499761)) (node (lf 131407277777095) (lf 7231871355800711905300) (lf 131407277777095) (lf 131407277777095)) (lf 3424599))) (node (node (node (lf 1630343) (lf 1144008872412823596) (lf 1630343) (lf 1630343)) (node (lf 91276186993368266130636814) (lf 9298122879135705120814) (lf 91276186993368266130636814) (lf 91276186993368266130636814)) (node (lf 112713566560397) (lf 1022421581634715708) (lf 112713566560397) (lf 112713566560397)) (node (lf 15906709713) (lf 114359544709176) (lf 15906709713) (lf 15906709713))) (node (node (lf 3288473613) (lf 1144031962022789206) (lf 3288473613) (lf 3288473613)) (node (lf 34638441930775) (lf 9298140897932261146678) (lf 34638441930775) (lf 34638441930775)) (node (lf 14832787653) (lf 7231862344203410636812) (lf 14832787653) (lf 14832787653)) (node (lf 16712122600) (lf 8117360117232259432486) (lf 16712122600) (lf 16712122600))) (node (node (lf 102264984453258) (lf 1116992771199516700) (lf 102264984453258) (lf 102264984453258)) (node (lf 103916332548268) (lf 9150611994532729618510) (lf 103916332548268) (lf 103916332548268)) (node (lf 1810651) (lf 7305631307199385174030) (lf 1810651) (lf 1810651)) (lf 3195173)) (node (node (lf 8486285992611741450374) (lf 9297978762848117375020) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 125907840311491) (lf 1022424877485293588) (lf 125907840311491) (lf 125907840311491)) (node (lf 16712016101) (lf 84672462127126) (lf 16712016101) (lf 16712016101)) (lf 3391845))) (node (node (node (lf 1253521) (lf 918833288956182580) (lf 1253521) (lf 1253521)) (node (lf 7010555477762724118670) (lf 8043600170231632674868) (lf 7010555477762724118670) (lf 7010555477762724118670)) (node (lf 1695823) (lf 1044959922884509788) (lf 1695823) (lf 1695823)) (node (lf 111830139851395718072385586) (lf 1044956070164627548) (lf 111830139851395718072385586) (lf 111830139851395718072385586))) (node (node (lf 1204243) (lf 1144039658738401380) (lf 1204243) (lf 1204243)) (node (lf 1107989974220062870) (lf 9298077849736501100602) (lf 1107989974220062870) (lf 1107989974220062870)) (node (lf 12618104419557713690646) (lf 972854491232010252) (lf 12618104419557713690646) (lf 12618104419557713690646)) (node (lf 8389369917) (lf 8117414165925346115632) (lf 8389369917) (lf 8389369917))) (node (node (lf 10478164998020239958036) (lf 1117004865827602460) (lf 10478164998020239958036) (lf 10478164998020239958036)) (node (lf 34638576148527) (lf 9371972930014716657754) (lf 34638576148527) (lf 34638576148527)) (node (lf 1810641) (lf 8117414147233648443406) (lf 1810641) (lf 1810641)) (lf 3375413)) (node (node (lf 15637749925) (lf 9371873825534146887724) (lf 15637749925) (lf 15637749925)) (node (lf 8486466157489772093574) (lf 138001461231678) (lf 8486466157489772093574) (lf 8486466157489772093574)) (node (lf 1941731) (lf 8117288050842128351254) (lf 1941731) (lf 1941731)) (lf 3424627)))) (node (node (node (node (lf 1204357) (lf 3506559) (lf 1204357) (lf 1204357)) (node (lf 33538124849165) (lf 6715425586424339398702) (lf 33538124849165) (lf 33538124849165)) (node (lf 15638077641) (lf 1022438072430329888) (lf 15638077641) (lf 15638077641)) (node (lf 7315497005) (lf 7674701301061115166742) (lf 7315497005) (lf 7315497005))) (node (node (lf 42334217805837) (lf 963872583764852794) (lf 42334217805837) (lf 42334217805837)) (node (lf 3959873587) (lf 9372080995515052818484) (lf 3959873587) (lf 3959873587)) (node (lf 12396576851988690042896) (lf 6124994649384040972300) (lf 12396576851988690042896) (lf 12396576851988690042896)) (node (lf 8121147479) (lf 972865486348288032) (lf 8121147479) (lf 8121147479))) (node (node (lf 810731505810817156) (lf 963864884028997660) (lf 810731505810817156) (lf 810731505810817156)) (node (lf 9224227824150620029098) (lf 9372080998813587701818) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 14564384969) (lf 7969660050658608447502) (lf 14564384969) (lf 14564384969)) (node (lf 3211529) (lf 7674701321951836094524) (lf 3211529) (lf 3211529))) (node (node (lf 12013838499) (lf 1135032458745249820) (lf 12013838499) (lf 12013838499)) (node (lf 4228358201) (lf 1022413881831981068) (lf 4228358201) (lf 4228358201)) (node (lf 107598678076773038304280612) (lf 972862191840198676) (lf 107598678076773038304280612) (lf 107598678076773038304280612)) (lf 3260743))) (node (node (node (lf 565253) (lf 139646903238684) (lf 565253) (lf 565253)) (node (lf 130304812884109) (lf 8043699246124900122670) (lf 130304812884109) (lf 130304812884109)) (node (lf 1679437) (lf 124806381371440) (lf 1679437) (lf 1679437)) (node (lf 7449731119) (lf 972865490777735200) (lf 7449731119) (lf 7449731119))) (node (node (lf 113811198697611) (lf 1035941173053407310) (lf 113811198697611) (lf 113811198697611)) (node (lf 33538661720085) (lf 9298077847537477845046) (lf 33538661720085) (lf 33538661720085)) (node (lf 6107619411) (lf 6125039685380314759180) (lf 6107619411) (lf 6107619411)) (node (lf 16577781943) (lf 7969930276531855818784) (lf 16577781943) (lf 16577781943))) (node (node (lf 3825475609) (lf 1135002771930857500) (lf 3825475609) (lf 3825475609)) (node (lf 8389107765) (lf 9150621000632472748108) (lf 8389107765) (lf 8389107765)) (node (lf 14832853203) (lf 855768601125699598) (lf 14832853203) (lf 14832853203)) (lf 3277079)) (node (node (lf 8412526040113556504708) (lf 6862999537914772619308) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 466977) (lf 1022421578547707918) (lf 466977) (lf 466977)) (node (lf 135805189808295) (lf 891794094777892884) (lf 135805189808295) (lf 135805189808295)) (lf 3227993))) (node (node (node (lf 598041) (lf 918829990421299246) (lf 598041) (lf 598041)) (node (lf 91277957943849737030778894) (lf 9150566940944269787182) (lf 91277957943849737030778894) (lf 91277957943849737030778894)) (node (lf 114912724033677) (lf 1022431477239513148) (lf 114912724033677) (lf 114912724033677)) (node (lf 130857723298000) (lf 882808891392950332) (lf 130857723298000) (lf 130857723298000))) (node (node (lf 5436219409) (lf 1035947770123173978) (lf 5436219409) (lf 5436219409)) (node (lf 93696104730989123407855638) (lf 9298185933928534933558) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 14832836757) (lf 792710503989641228) (lf 14832836757) (lf 14832836757)) (node (lf 16712007896) (lf 990883183661088806) (lf 16712007896) (lf 16712007896))) (node (node (lf 981886983751221386) (lf 927843783054671900) (lf 981886983751221386) (lf 981886983751221386)) (node (lf 138551150149804) (lf 9372062995410194464846) (lf 138551150149804) (lf 138551150149804)) (node (lf 1810637) (lf 8560009904213916385294) (lf 1810637) (lf 1810637)) (lf 3309863)) (node (node (lf 1384489) (lf 9297996777246626889772) (lf 1384489) (lf 1384489)) (node (lf 15369609413) (lf 1022405086409916438) (lf 15369609413) (lf 15369609413)) (node (lf 16712016041) (lf 891797398681600022) (lf 16712016041) (lf 16712016041)) (lf 3408231))) (node (node (node (lf 1646745) (lf 1026919680013271092) (lf 1646745) (lf 1646745)) (node (lf 8781505959783715618958) (lf 9150422829054728552500) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 12322920481182758518798) (lf 5903597691702104670220) (lf 12322920481182758518798) (lf 12322920481182758518798)) (node (lf 2023603) (lf 6936714450018637217824) (lf 2023603) (lf 2023603))) (node (node (lf 10403094675) (lf 1135033558995271782) (lf 10403094675) (lf 10403094675)) (node (lf 8120639541) (lf 9150512904345811009594) (lf 8120639541) (lf 8120639541)) (node (lf 14564384967) (lf 7674692288364302270476) (lf 14564384967) (lf 14564384967)) (node (lf 139105000063164) (lf 7674728336952530599984) (lf 139105000063164) (lf 139105000063164))) (node (node (lf 4228128791) (lf 981897974504865820) (lf 4228128791) (lf 4228128791)) (node (lf 69823216705583) (lf 9298276025712291807322) (lf 69823216705583) (lf 69823216705583)) (node (lf 1712289) (lf 8117423154432903200782) (lf 1712289) (lf 1712289)) (lf 3424567)) (node (node (lf 3959791659) (lf 9150548925446248644652) (lf 3959791659) (lf 3959791659)) (node (lf 5973286983) (lf 124809066528856) (lf 5973286983) (lf 5973286983)) (node (lf 1958115) (lf 7674593214670058078230) (lf 1958115) (lf 1958115)) (lf 3424633)))) (node (node (node (node (lf 1204359) (lf 100064484048924) (lf 1204359) (lf 1204359)) (node (lf 97318390292645) (lf 7527091332868290822190) (lf 97318390292645) (lf 97318390292645)) (node (lf 6107537483) (lf 1022420480512458788) (lf 6107537483) (lf 6107537483)) (node (lf 1941677) (lf 8117450180428713984022) (lf 1941677) (lf 1941677))) (node (node (lf 81000834017453136398098436) (lf 1135009369605242938) (lf 81000834017453136398098436) (lf 81000834017453136398098436)) (node (lf 12148170899) (lf 8043618185729653817398) (lf 12148170899) (lf 12148170899)) (node (lf 14027448525) (lf 7010438364923710062604) (lf 14027448525) (lf 14027448525)) (node (lf 8523800631) (lf 7674692299359418548256) (lf 8523800631) (lf 8523800631))) (node (node (lf 963853893275631750) (lf 1116987273641295900) (lf 963853893275631750) (lf 963853893275631750)) (node (lf 9224227823600260169882) (lf 9298086866831360507980) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 1777865) (lf 6124994650483552600078) (lf 1777865) (lf 1777865)) (node (lf 3326217) (lf 8117450201319434911804) (lf 3326217) (lf 3326217))) (node (node (lf 55528357437477) (lf 1144040757645852700) (lf 55528357437477) (lf 55528357437477)) (node (lf 4228325409) (lf 1022424876948422668) (lf 4228325409) (lf 4228325409)) (node (lf 1062977070778040484) (lf 7010483405318030360596) (lf 1062977070778040484) (lf 1062977070778040484)) (lf 3440975))) (node (node (node (lf 1613957) (lf 819749699107340332) (lf 1613957) (lf 1613957)) (node (lf 8707709976289488486540) (lf 9371864819434403758126) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 51132727140421) (lf 1022431476434206768) (lf 51132727140421) (lf 51132727140421)) (node (lf 1958063) (lf 91269800329254) (lf 1958063) (lf 1958063))) (node (node (lf 927837190414786694) (lf 1135020364855738446) (lf 927837190414786694) (lf 927837190414786694)) (node (lf 103915996881045) (lf 8412643139197063512118) (lf 103915996881045) (lf 103915996881045)) (node (lf 1728659) (lf 7231844329804901122060) (lf 1728659) (lf 1728659)) (node (lf 8121131065) (lf 8117315080136474017828) (lf 8121131065) (lf 8121131065))) (node (node (lf 10805780631) (lf 1116991671687872540) (lf 10805780631) (lf 10805780631)) (node (lf 33538661785629) (lf 9372081008709192351820) (lf 33538661785629) (lf 33538661785629)) (node (lf 14698504347) (lf 972862191437545486) (lf 14698504347) (lf 14698504347)) (lf 3473693)) (node (node (lf 88859811084653856798556166) (lf 6863008545114027376684) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 13356277955) (lf 1022435872199081998) (lf 13356277955) (lf 13356277955)) (node (lf 9076870067985174806694) (lf 7010609506107596963860) (lf 9076870067985174806694) (lf 9076870067985174806694)) (lf 3391835))) (node (node (node (lf 1187975) (lf 1035923580867362862) (lf 1187975) (lf 1187975)) (node (lf 97318524477583) (lf 9371972905825460846638) (lf 97318524477583) (lf 97318524477583)) (node (lf 130305886822541) (lf 1022425980218163268) (lf 130305886822541) (lf 130305886822541)) (node (lf 130857454665904) (lf 990895282450038844) (lf 130857454665904) (lf 130857454665904))) (node (node (lf 14026940559) (lf 1135026961925505114) (lf 14026940559) (lf 14026940559)) (node (lf 105015642841239) (lf 9298276005921082507318) (lf 105015642841239) (lf 105015642841239)) (node (lf 120960776290452) (lf 7674638245168773726220) (lf 120960776290452) (lf 120960776290452)) (node (lf 1007675) (lf 7674701309857208188966) (lf 1007675) (lf 1007675))) (node (node (lf 51129505521685) (lf 1035930175722176540) (lf 51129505521685) (lf 51129505521685)) (node (lf 516155) (lf 9371927891819419615318) (lf 516155) (lf 516155)) (node (lf 1794255) (lf 7010555459613533536270) (lf 1794255) (lf 1794255)) (lf 3457325)) (node (node (lf 3288670245) (lf 8043699245025388494892) (lf 3288670245) (lf 3288670245)) (node (lf 98531217785703672605851654) (lf 1022424877619511318) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 892971) (lf 6125039690877872898070) (lf 892971) (lf 892971)) (lf 3359083))) (node (node (node (lf 1006739467) (lf 1144013270325116980) (lf 1006739467) (lf 1006739467)) (node (lf 3288702993) (lf 9150503893848021368884) (lf 3288702993) (lf 3288702993)) (node (lf 14027448519) (lf 7969633027961332547596) (lf 14027448519) (lf 14027448519)) (node (lf 1859795) (lf 747685502832132128) (lf 1859795) (lf 1859795))) (node (node (lf 12013723795) (lf 1135043454599921784) (lf 12013723795) (lf 12013723795)) (node (lf 11585104751533025091634) (lf 9298122885732774887482) (lf 11585104751533025091634) (lf 11585104751533025091634)) (node (lf 135804250415255) (lf 8117423153333391573004) (lf 135804250415255) (lf 135804250415255)) (node (lf 17114783935) (lf 891816085010481208) (lf 17114783935) (lf 17114783935))) (node (node (lf 157234323783694) (lf 1135020364117164060) (lf 157234323783694) (lf 157234323783694)) (node (lf 8523341879) (lf 9371981942711529554020) (lf 8523341879) (lf 8523341879)) (node (lf 14564335777) (lf 5903633724897170210836) (lf 14564335777) (lf 14564335777)) (lf 3277113)) (node (node (lf 12550774955) (lf 9150566939844758159404) (lf 12550774955) (lf 12550774955)) (node (lf 7047028805) (lf 1022407286104293408) (lf 7047028805) (lf 7047028805)) (node (lf 1859787) (lf 7231916392896497319958) (lf 1859787) (lf 1859787)) (lf 3375485)))) (node (node (node (node (lf 1597579) (lf 113258757996572) (lf 1597579) (lf 1597579)) (node (lf 103915460059277) (lf 8412535048407959912494) (lf 103915460059277) (lf 103915460059277)) (node (lf 14698520779) (lf 1022413883576811558) (lf 14698520779) (lf 14698520779)) (node (lf 16980484301) (lf 747685509408800800) (lf 16980484301) (lf 16980484301))) (node (node (lf 918828891447050372) (lf 1026932874152804428) (lf 918828891447050372) (lf 918828891447050372)) (node (lf 12550824099) (lf 9297996782744185028662) (lf 12550824099) (lf 12550824099)) (node (lf 14027448465) (lf 8559964867118130970636) (lf 14027448465) (lf 14027448465)) (node (lf 17114800375) (lf 7674701306558673305632) (lf 17114800375) (lf 17114800375))) (node (node (lf 1253401) (lf 837765192095219740) (lf 1253401) (lf 1253401)) (node (lf 4094124061) (lf 8486466156383682871372) (lf 4094124061) (lf 4094124061)) (node (lf 16711885001) (lf 7010438366023221690382) (lf 16711885001) (lf 16711885001)) (node (lf 3260685) (lf 8117504245614475083838) (lf 3260685) (lf 3260685))) (node (node (lf 99517413499043) (lf 6715398563727063498796) (lf 99517413499043) (lf 99517413499043)) (node (lf 4094107697) (lf 1022438071088152588) (lf 4094107697) (lf 4094107697)) (node (lf 57731273252903) (lf 7010501419716539875348) (lf 57731273252903) (lf 57731273252903)) (lf 3211601))) (node (node (node (lf 581639) (lf 1035922481221517356) (lf 581639) (lf 581639)) (node (lf 34637904994343) (lf 9298086850338686091310) (lf 34637904994343) (lf 34637904994343)) (node (lf 100344827939109294114947084) (lf 124807857881144) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 16040714415) (lf 990888685380272176) (lf 16040714415) (lf 16040714415))) (node (node (lf 2214731791) (lf 1035945571099918422) (lf 2214731791) (lf 2214731791)) (node (lf 846776247694688404) (lf 9150548930943806783542) (lf 846776247694688404) (lf 846776247694688404)) (node (lf 14698569923) (lf 6125057699778824273932) (lf 14698569923) (lf 14698569923)) (node (lf 66527500640313) (lf 846766893926121508) (lf 66527500640313) (lf 66527500640313))) (node (node (lf 14563942553) (lf 918834384642424860) (lf 14563942553) (lf 14563942553)) (node (lf 103916399665325) (lf 9298122896727891165262) (lf 103916399665325) (lf 103916399665325)) (node (lf 68725718605901) (lf 720654009463209998) (lf 68725718605901) (lf 68725718605901)) (lf 3473695)) (node (node (lf 127005338427555) (lf 8043600165833586163756) (lf 127005338427555) (lf 127005338427555)) (node (lf 14161633475) (lf 124804502323220) (lf 14161633475) (lf 14161633475)) (node (lf 66527500738633) (lf 8117423157731438084116) (lf 66527500738633) (lf 66527500738633)) (lf 3539291))) (node (node (node (lf 1187973) (lf 1144009971790233646) (lf 1187973) (lf 1187973)) (node (lf 105015105904783) (lf 9372080992216517935150) (lf 105015105904783) (lf 105015105904783)) (node (lf 8707800064226900869260) (lf 1044959921273897028) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 958515) (lf 990899680496549956) (lf 958515) (lf 958515))) (node (node (lf 11879587985) (lf 1035953267681312868) (lf 11879587985) (lf 11879587985)) (node (lf 855784546461073558) (lf 7896125300132025040954) (lf 855784546461073558) (lf 855784546461073558)) (node (lf 1761367) (lf 855760899175546892) (lf 1761367) (lf 1761367)) (node (lf 2056379) (lf 8117540261217354580006) (lf 2056379) (lf 2056379))) (node (node (lf 33537050976269) (lf 927853678659469340) (lf 33537050976269) (lf 33537050976269)) (node (lf 8523341879) (lf 9372062999808240975958) (lf 8523341879) (lf 8523341879)) (node (lf 2089167) (lf 855761998687174670) (lf 2089167) (lf 2089167)) (lf 3440943)) (node (node (lf 11342766245) (lf 9371864818334892130348) (lf 11342766245) (lf 11342766245)) (node (lf 127007486173379) (lf 124805711085606) (lf 127007486173379) (lf 127007486173379)) (node (lf 811051) (lf 7010483406417541988374) (lf 811051) (lf 811051)) (lf 3285391))) (node (node (node (lf 13624254603) (lf 927841587856785462) (lf 13624254603) (lf 13624254603)) (node (lf 11879702697) (lf 9150566944242804670516) (lf 11879702697) (lf 11879702697)) (node (lf 13893198023) (lf 5903624713299868942348) (lf 13893198023) (lf 13893198023)) (node (lf 8389599349) (lf 6936768493214165762080) (lf 8389599349) (lf 8389599349))) (node (node (lf 7748434236364146507923) (lf 1144052852743716988) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 105016045559987) (lf 9371927876426256826426) (lf 105016045559987) (lf 105016045559987)) (node (lf 14430036119) (lf 8560262104693537964044) (lf 14430036119) (lf 14430036119)) (node (lf 1040509) (lf 936853181466918968) (lf 1040509) (lf 1040509))) (node (node (lf 2214830097) (lf 1035945568885194780) (lf 2214830097) (lf 2214830097)) (node (lf 140200551866543) (lf 9298276032309361573990) (lf 140200551866543) (lf 140200551866543)) (node (lf 1876195) (lf 7010438369321756573716) (lf 1876195) (lf 1876195)) (lf 3473723)) (node (node (lf 11745452171) (lf 9150611975841031946284) (lf 11745452171) (lf 11745452171)) (node (lf 13490512069) (lf 124805307629600) (lf 13490512069) (lf 13490512069)) (node (lf 1663147) (lf 891795194289520662) (lf 1663147) (lf 1663147)) (lf 3473789))))) (node (node (node (node (node (lf 548875) (lf 3408255) (lf 548875) (lf 548875)) (node (lf 24741897609229) (lf 9298276000423524368428) (lf 24741897609229) (lf 24741897609229)) (node (lf 14564270277) (lf 1022425977802244128) (lf 14564270277) (lf 14564270277)) (node (lf 7315693613) (lf 7674692293861860409366) (lf 7315693613) (lf 7315693613))) (node (node (lf 13624369291) (lf 1135007170716205110) (lf 13624369291) (lf 13624369291)) (node (lf 1466419) (lf 9371981916323250487348) (lf 1466419) (lf 1466419)) (node (lf 8781587041621250719886) (lf 693636815382560780) (lf 8781587041621250719886) (lf 8781587041621250719886)) (node (lf 7852564533) (lf 855771894291824672) (lf 7852564533) (lf 7852564533))) (node (node (lf 10182836931263069331460) (lf 837764092583575580) (lf 10182836931263069331460) (lf 10182836931263069331460)) (node (lf 103916399583387) (lf 9371981919621785370682) (lf 103916399583387) (lf 103916399583387)) (node (lf 12691900403601495359512) (lf 6936642382528994508814) (lf 12691900403601495359512) (lf 12691900403601495359512)) (node (lf 3547567) (lf 990910671452045368) (lf 3547567) (lf 3547567))) (node (node (lf 2617548835) (lf 1135026961187029020) (lf 2617548835) (lf 2617548835)) (node (lf 139650796044462) (lf 137999045197836) (lf 139650796044462) (lf 139650796044462)) (node (lf 57731139018789) (lf 84672327909396) (lf 57731139018789) (lf 57731139018789)) (lf 3522881))) (node (node (node (lf 106501) (lf 136348368306204) (lf 106501) (lf 106501)) (node (lf 130304007577741) (lf 9371783754641110941742) (lf 130304007577741) (lf 130304007577741)) (node (lf 14698504387) (lf 1022425978204897318) (lf 14698504387) (lf 14698504387)) (node (lf 7449927727) (lf 882793498230161440) (lf 7449927727) (lf 7449927727))) (node (node (lf 81605370723237347941498886) (lf 1144026464598868044) (lf 81605370723237347941498886) (lf 81605370723237347941498886)) (node (lf 33538930286629) (lf 8412634131997808754742) (lf 33538930286629) (lf 33538930286629)) (node (lf 1712329) (lf 855768600991481868) (lf 1712329) (lf 1712329)) (node (lf 17114783959) (lf 8117450185926272122912) (lf 17114783959) (lf 17114783959))) (node (node (lf 2214797333) (lf 1026916379263352860) (lf 2214797333) (lf 2214797333)) (node (lf 68723570860061) (lf 9298140910026889052236) (lf 68723570860061) (lf 68723570860061)) (node (lf 1558312547454246986) (lf 792718206342397966) (lf 1558312547454246986) (lf 1558312547454246986)) (node (lf 3227925) (lf 8560262135479863541828) (lf 3227925) (lf 3227925))) (node (node (lf 6641602578041397330052) (lf 9150368781461153497132) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 499745) (lf 124804099670030) (lf 499745) (lf 499745)) (node (lf 135805324288199) (lf 6936768486617095995412) (lf 135805324288199) (lf 135805324288199)) (lf 3473751))) (node (node (node (lf 204817) (lf 810743599364210734) (lf 204817) (lf 204817)) (node (lf 91277957943850287122169894) (lf 9371909855430677545006) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (node (lf 121509793849485) (lf 1130507972691607612) (lf 121509793849485) (lf 121509793849485)) (node (lf 15906709681) (lf 118757591285816) (lf 15906709681) (lf 15906709681))) (node (node (lf 5435957261) (lf 1144031962157006934) (lf 5435957261) (lf 5435957261)) (node (lf 31339772698647) (lf 9371927874227233570870) (lf 31339772698647) (lf 31339772698647)) (node (lf 14832787605) (lf 6494001588452941152268) (lf 14832787605) (lf 14832787605)) (node (lf 16712122584) (lf 855775192826708006) (lf 16712122584) (lf 16712122584))) (node (node (lf 119857170497674) (lf 1135007169977434140) (lf 119857170497674) (lf 119857170497674)) (node (lf 1135011022429913260) (lf 9371972923417646891086) (lf 1135011022429913260) (lf 1135011022429913260)) (node (lf 14832853197) (lf 7674566188674247294990) (lf 14832853197) (lf 14832853197)) (lf 3260709)) (node (node (lf 8486322021408760414342) (lf 9371765739143089799212) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 13758963909) (lf 1130524462681915412) (lf 13758963909) (lf 13758963909)) (node (lf 15638241481) (lf 846761402407813142) (lf 15638241481) (lf 15638241481)) (lf 3424613))) (node (node (node (lf 1384593) (lf 927840488210939956) (lf 1384593) (lf 1384593)) (node (lf 8781505959783715651750) (lf 9150404814656219037748) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 44535523106831) (lf 5460875833932270125068) (lf 44535523106831) (lf 44535523106831)) (node (lf 2056439) (lf 6125057710773940551712) (lf 2056439) (lf 2056439))) (node (node (lf 1543675923) (lf 1117019160351539302) (lf 1543675923) (lf 1543675923)) (node (lf 9076653868811560468630) (lf 9371864826031473524794) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 12618104419007622332438) (lf 990868890009927692) (lf 12618104419007622332438) (lf 12618104419007622332438)) (node (lf 114852565098911132447113276) (lf 8560136023695180660784) (lf 114852565098911132447113276) (lf 114852565098911132447113276))) (node (node (lf 10478164998020239958028) (lf 1135019264605519900) (lf 10478164998020239958028) (lf 10478164998020239958028)) (node (lf 4228341815) (lf 9150621008329054142554) (lf 4228341815) (lf 4228341815)) (node (lf 1810593) (lf 7305766415188206534670) (lf 1810593) (lf 1810593)) (lf 3424565)) (node (node (lf 15637815465) (lf 8043744281021662281772) (lf 15637815465) (lf 15637815465)) (node (lf 8486466157489704943750) (lf 124807724351556) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 2056429) (lf 8560009908611962896406) (lf 2056429) (lf 2056429)) (lf 3539315)))) (node (node (node (node (lf 1335429) (lf 3539327) (lf 1335429) (lf 1335429)) (node (lf 90673421238059478307651620) (lf 9150395804158429397038) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (node (lf 15638143177) (lf 1130524463487221792) (lf 15638143177) (lf 15638143177)) (node (lf 1941733) (lf 7969849206241004863510) (lf 1941733) (lf 1941733))) (node (node (lf 80999653353768227677749252) (lf 1026922978548154426) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 12282405043) (lf 7527109351664846848054) (lf 12282405043) (lf 12282405043)) (node (lf 1513254010252492816) (lf 6493929530858903093260) (lf 1513254010252492816) (lf 1513254010252492816)) (node (lf 8121147447) (lf 990879885126205472) (lf 8121147447) (lf 8121147447))) (node (node (lf 5838921751) (lf 981879282806915100) (lf 5838921751) (lf 5838921751)) (node (lf 9224227824150620029082) (lf 7896134317226884448332) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 16711885015) (lf 8117234003248553295886) (lf 16711885015) (lf 16711885015)) (node (lf 3227913) (lf 7969849227131725791292) (lf 3227913) (lf 3227913))) (node (node (lf 12013854883) (lf 1144039658134208540) (lf 12013854883) (lf 12013854883)) (node (lf 4228358177) (lf 124803965452300) (lf 4228358177) (lf 4228358177)) (node (lf 130307766132933) (lf 990876590349713428) (lf 130307766132933) (lf 130307766132933)) (lf 3342663))) (node (node (node (lf 1155205) (lf 139647037456412) (lf 1155205) (lf 1155205)) (node (lf 6936768500368374268044) (lf 8486421103894734667822) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 44535388921925) (lf 1022421580829409328) (lf 44535388921925) (lf 44535388921925)) (node (lf 1958119) (lf 990879889287249952) (lf 1958119) (lf 1958119))) (node (node (lf 783705509597364358) (lf 1117005966212005966) (lf 783705509597364358) (lf 783705509597364358)) (node (lf 93091568025198314593337380) (lf 9371864823832450269238) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 1761491) (lf 720652909951582220) (lf 1761491) (lf 1761491)) (node (lf 16577650871) (lf 8117504229121800667168) (lf 16577650871) (lf 16577650871))) (node (node (lf 5972959257) (lf 1144009971319816220) (lf 5972959257) (lf 5972959257)) (node (lf 4094009373) (lf 9298194953222417596492) (lf 4094009373) (lf 4094009373)) (node (lf 14832853147) (lf 882790198889971726) (lf 14832853147) (lf 14832853147)) (lf 3326231)) (node (node (lf 1368103) (lf 9150395803058917769260) (lf 1368103) (lf 1368103)) (node (lf 401441) (lf 1022424877082640398) (lf 401441) (lf 401441)) (node (lf 9076870068535266394310) (lf 936830091722686484) (lf 9076870068535266394310) (lf 9076870068535266394310)) (lf 3277145))) (node (node (node (lf 598057) (lf 963865986829303854) (lf 598057) (lf 598057)) (node (lf 105015240155307) (lf 9298140893534214635566) (lf 105015240155307) (lf 105015240155307)) (node (lf 121510062301325) (lf 1022438074309378108) (lf 121510062301325) (lf 121510062301325)) (node (lf 130857723297968) (lf 891816090647707708) (lf 130857723297968) (lf 130857723297968))) (node (node (lf 9731956877) (lf 1117012563281772634) (lf 9731956877) (lf 9731956877)) (node (lf 93696104730989123407757334) (lf 9371972910223507357750) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 14564237461) (lf 6936768482219049484300) (lf 14564237461) (lf 14564237461)) (node (lf 1024123) (lf 1044926379994841126) (lf 1024123) (lf 1024123))) (node (node (lf 981886983751221386) (lf 963872580610506780) (lf 981886983751221386) (lf 981886983751221386)) (node (lf 1564735) (lf 9372081009808703979598) (lf 1564735) (lf 1564735)) (node (lf 2072797) (lf 7010501416418004992014) (lf 2072797) (lf 2072797)) (lf 3375405)) (node (node (lf 2751782949) (lf 9371783753541599313964) (lf 2751782949) (lf 2751782949)) (node (lf 8412634141899923931268) (lf 1022408384944848918) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 9150634525732254580904) (lf 936833394955386902) (lf 9150634525732254580904) (lf 9150634525732254580904)) (lf 3424615))) (node (node (node (lf 1646761) (lf 1035926879268028468) (lf 1646761) (lf 1646761)) (node (lf 8781505959233624260750) (lf 9297996781644673400884) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 12322920480632667160590) (lf 6936615359831718608908) (lf 12322920480632667160590) (lf 12322920480632667160590)) (node (lf 2056419) (lf 7010501426313609642016) (lf 2056419) (lf 2056419))) (node (node (lf 12013707411) (lf 1144040758115811430) (lf 12013707411) (lf 12013707411)) (node (lf 94300641405253634983526424) (lf 9298086856935755857978) (lf 94300641405253634983526424) (lf 94300641405253634983526424)) (node (lf 16577667287) (lf 8117414146134136815628) (lf 16577667287) (lf 16577667287)) (node (lf 139104999932092) (lf 8117450194722365145136) (lf 139104999932092) (lf 139104999932092))) (node (node (lf 4228128783) (lf 1026933971449659420) (lf 4228128783) (lf 4228128783)) (node (lf 8523341883) (lf 9372063002007264231514) (lf 8523341883) (lf 8523341883)) (node (lf 14832836817) (lf 8117450176030667472910) (lf 14832836817) (lf 14832836817)) (lf 3473719)) (node (node (lf 3959808043) (lf 9298122878036193493036) (lf 3959808043) (lf 3959808043)) (node (lf 7047028807) (lf 124809334964316) (lf 7047028807) (lf 7047028807)) (node (lf 2056431) (lf 8117315072439892623382) (lf 2056431) (lf 2056431)) (lf 3449251)))) (node (node (node (node (lf 1597575) (lf 102263507337244) (lf 1597575) (lf 1597575)) (node (lf 103915728511147) (lf 7600878309163263246382) (lf 103915728511147) (lf 103915728511147)) (node (lf 6107553867) (lf 1022424878559035428) (lf 6107553867) (lf 6107553867)) (node (lf 16980484325) (lf 8117459187627968741398) (lf 16980484325) (lf 16980484325))) (node (node (lf 774698310208405636) (lf 1135009369739460666) (lf 774698310208405636) (lf 774698310208405636)) (node (lf 12550856883) (lf 8412553067204515938358) (lf 12550856883) (lf 12550856883)) (node (lf 114912858316945) (lf 7231799293808627335180) (lf 114912858316945) (lf 114912858316945)) (node (lf 7986798679) (lf 8117414157129253093408) (lf 7986798679) (lf 7986798679))) (node (node (lf 7896026202252887867526) (lf 1135001672419213340) (lf 7896026202252887867526) (lf 7896026202252887867526)) (node (lf 1548349) (lf 9371873843126332932172) (lf 1548349) (lf 1548349)) (node (lf 2040025) (lf 6493929531958414721038) (lf 2040025) (lf 2040025)) (node (lf 3178765) (lf 8117504244514963456060) (lf 3178765) (lf 3178765))) (node (node (lf 55528894341157) (lf 1135043453861691420) (lf 55528894341157) (lf 55528894341157)) (node (lf 516153) (lf 1022425976460066828) (lf 516153) (lf 516153)) (node (lf 8707908163813707907236) (lf 7674566191972782178324) (lf 8707908163813707907236) (lf 8707908163813707907236)) (lf 3457359))) (node (node (node (lf 122887) (lf 837764097616855084) (lf 122887) (lf 122887)) (node (lf 8707709974640019669132) (lf 7896134300734210031662) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 44535388872717) (lf 124807186710584) (lf 44535388872717) (lf 44535388872717)) (node (lf 17114718439) (lf 990883187822133286) (lf 17114718439) (lf 17114718439))) (node (node (lf 927837190347636870) (lf 1144027563976278094) (lf 927837190347636870) (lf 927837190347636870)) (node (lf 103366241173668) (lf 9150512902146787754038) (lf 103366241173668) (lf 103366241173668)) (node (lf 14698602707) (lf 7305631306099873546252) (lf 14698602707) (lf 14698602707)) (node (lf 8121032793) (lf 792723698129174564) (lf 8121032793) (lf 8121032793))) (node (node (lf 14563877015) (lf 1135006070465789980) (lf 14563877015) (lf 14563877015)) (node (lf 68723570810925) (lf 8412679181188222074958) (lf 68723570810925) (lf 68723570810925)) (node (lf 120410684874907) (lf 990876589947060238) (lf 120410684874907) (lf 120410684874907)) (lf 3490077)) (node (node (lf 88859811120682653817520134) (lf 7527091331768779194412) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 13624713411) (lf 124804905730068) (lf 13624713411) (lf 13624713411)) (node (lf 1908841) (lf 8117414150532183326740) (lf 1908841) (lf 1908841)) (lf 3440987))) (node (node (node (lf 1253511) (lf 1116988374025961518) (lf 1253511) (lf 1253511)) (node (lf 105015240155279) (lf 9150620984139798331438) (lf 105015240155279) (lf 105015240155279)) (node (lf 130306960629901) (lf 1022431477776384068) (lf 130306960629901) (lf 130306960629901)) (node (lf 129757943038128) (lf 936853186433122366) (lf 129757943038128) (lf 129757943038128))) (node (node (lf 10805715085) (lf 1144034161046044762) (lf 10805715085) (lf 10805715085)) (node (lf 105015642742935) (lf 9372062982216054931510) (lf 105015642742935) (lf 105015642742935)) (node (lf 118761350267028) (lf 8117360102938608271372) (lf 118761350267028) (lf 118761350267028)) (node (lf 2072827) (lf 7969849215037097885734) (lf 2072827) (lf 2072827))) (node (node (lf 33537319477261) (lf 1116994970222805020) (lf 33537319477261) (lf 33537319477261)) (node (lf 8523341883) (lf 9150621006130030886998) (lf 8523341883) (lf 8523341883)) (node (lf 2089179) (lf 7674638246268285353998) (lf 2089179) (lf 2089179)) (lf 3506477)) (node (node (lf 3825541157) (lf 8412634126500250615852) (lf 3825541157) (lf 3825541157)) (node (lf 98531217821732469624815622) (lf 124805308432416) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 909387) (lf 6493974572352735019030) (lf 909387) (lf 909387)) (lf 3457387))) (node (node (node (lf 9597722763) (lf 1144013270459334708) (lf 9597722763) (lf 9597722763)) (node (lf 11215841098488869093392) (lf 8486430114392524308532) (lf 11215841098488869093392) (lf 11215841098488869093392)) (node (lf 114912858267791) (lf 8117206980551277395980) (lf 114912858267791) (lf 114912858267791)) (node (lf 1859763) (lf 7010510433512864399392) (lf 1859763) (lf 1859763))) (node (node (lf 14161207443) (lf 1144050653720461432) (lf 14161207443) (lf 14161207443)) (node (lf 11585104751533025091626) (lf 8486484160886587736122) (lf 11585104751533025091626) (lf 11585104751533025091626)) (node (lf 14430134471) (lf 8560145011103226118156) (lf 14430134471) (lf 14430134471)) (node (lf 17114718399) (lf 972880879511109688) (lf 17114718399) (lf 17114718399))) (node (node (lf 1288063580436086798) (lf 1144027563506122780) (lf 1288063580436086798) (lf 1288063580436086798)) (node (lf 8523341871) (lf 9298276031209849946212) (lf 8523341871) (lf 8523341871)) (node (lf 120960776274080) (lf 6124994653782087483412) (lf 120960776274080) (lf 120960776274080)) (lf 3359035)) (node (node (lf 11611234443) (lf 9298140892434703007788) (lf 11611234443) (lf 11611234443)) (node (lf 5973352521) (lf 1022408385615937568) (lf 5973352521) (lf 5973352521)) (node (lf 1859755) (lf 7674638250666331865110) (lf 1859755) (lf 1859755)) (lf 3391869)))) (node (node (node (node (lf 1335443) (lf 117656804573212) (lf 1335443) (lf 1335443)) (node (lf 103915728511141) (lf 8486322024702932336686) (lf 103915728511141) (lf 103915728511141)) (node (lf 13758980235) (lf 124805710282790) (lf 13758980235) (lf 13758980235)) (node (lf 16980484269) (lf 792721505682587680) (lf 16980484269) (lf 16980484269))) (node (node (lf 918828891648401540) (lf 1117004866700378188) (lf 918828891648401540) (lf 918828891648401540)) (node (lf 12550824083) (lf 9371783759039157452854) (lf 12550824083) (lf 12550824083)) (node (lf 14027432137) (lf 720660612170121228) (lf 14027432137) (lf 14027432137)) (node (lf 16712130791) (lf 7969849211738563002400) (lf 16712130791) (lf 16712130791))) (node (node (lf 1677910037) (lf 918829986595848220) (lf 1677910037) (lf 1677910037)) (node (lf 8389107771) (lf 9150548943038434689100) (lf 8389107771) (lf 8389107771)) (node (lf 16711884953) (lf 7674521152677973508110) (lf 16711884953) (lf 16711884953)) (node (lf 3162383) (lf 8117459212916736180292) (lf 3162383) (lf 3162383))) (node (node (lf 125905692565667) (lf 7527055302971760164908) (lf 125905692565667) (lf 125905692565667)) (node (lf 4094107681) (lf 1044959917515800588) (lf 4094107681) (lf 4094107681)) (node (lf 108203214782563847118798918) (lf 6494001592850987663380) (lf 108203214782563847118798918) (lf 108203214782563847118798918)) (lf 3244369))) (node (node (node (lf 1171591) (lf 1116987274514333740) (lf 1171591) (lf 1171591)) (node (lf 26941189316623) (lf 8043744282121173909550) (lf 26941189316623) (lf 26941189316623)) (node (lf 100344827939107644646129676) (lf 124808529051704) (lf 100344827939107644646129676) (lf 100344827939107644646129676)) (node (lf 16040927441) (lf 103364428267576) (lf 16040927441) (lf 16040927441))) (node (node (lf 3288473615) (lf 1117010364392734806) (lf 3288473615) (lf 3288473615)) (node (lf 103366241058964) (lf 9298122883533751631926) (lf 103366241058964) (lf 103366241058964)) (node (lf 14698569875) (lf 6493992581253686394892) (lf 14698569875) (lf 14698569875)) (node (lf 113643491687329514818043960) (lf 891802890870915108) (lf 113643491687329514818043960) (lf 113643491687329514818043960))) (node (node (lf 972865490711134356) (lf 927841584031383580) (lf 972865490711134356) (lf 972865490711134356)) (node (lf 139100906021045) (lf 8486484171881704013902) (lf 139100906021045) (lf 139100906021045)) (node (lf 51133398229021) (lf 6936696425724523053070) (lf 51133398229021) (lf 51133398229021)) (lf 3490079)) (node (node (lf 127005875298467) (lf 8412535047308448284716) (lf 127005875298467) (lf 127005875298467)) (node (lf 8338874188302428700867) (lf 1022420479438716948) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 15638257893) (lf 8560145015501272629268) (lf 15638257893) (lf 15638257893)) (lf 3318163))) (node (node (node (lf 1253509) (lf 1144009971924451374) (lf 1253509) (lf 1253509)) (node (lf 105015105872015) (lf 6863008549512073887796) (lf 105015105872015) (lf 105015105872015)) (node (lf 8707854109071898132620) (lf 1022435876628267088) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 974931) (lf 990900780008177734) (lf 974931) (lf 974931))) (node (node (lf 14027071633) (lf 1117018060839911524) (lf 14027071633) (lf 14027071633)) (node (lf 1107989974220161190) (lf 8043699252721969889338) (lf 1107989974220161190) (lf 1107989974220161190)) (node (lf 48934106488855) (lf 882782497342423052) (lf 48934106488855) (lf 48934106488855)) (node (lf 2072701) (lf 846773490995888176) (lf 2072701) (lf 2072701))) (node (node (lf 51129237020685) (lf 963882476215304220) (lf 51129237020685) (lf 51129237020685)) (node (lf 516143) (lf 9372081014206750490710) (lf 516143) (lf 516143)) (node (lf 17114554575) (lf 990869989521555470) (lf 17114554575) (lf 17114554575)) (lf 3457327)) (node (node (lf 11879653543) (lf 8412643133699505373228) (lf 11879653543) (lf 11879653543)) (node (lf 7896134315035445444742) (lf 124806382174256) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 614443) (lf 7231844335302459260950) (lf 614443) (lf 614443)) (lf 3482023))) (node (node (node (lf 10403045515) (lf 963870384875814966) (lf 10403045515) (lf 10403045515)) (node (lf 11879702673) (lf 9298140896832749518900) (lf 11879702673) (lf 11879702673)) (node (lf 13893197967) (lf 666609714423037964) (lf 13893197967) (lf 13893197967)) (node (lf 8121131109) (lf 7010555469509138186272) (lf 8121131109) (lf 8121131109))) (node (node (lf 1220629) (lf 1144052852273938439) (lf 1220629) (lf 1220629)) (node (lf 105016045559979) (lf 9298185936127558189114) (lf 105016045559979) (lf 105016045559979)) (node (lf 16577650839) (lf 5534689832924518449166) (lf 16577650839) (lf 16577650839)) (node (lf 1040505) (lf 990896377800671288) (lf 1040505) (lf 1040505))) (node (node (lf 270365) (lf 1117010363385823260) (lf 270365) (lf 270365)) (node (lf 140200551833775) (lf 9372063008604333998182) (lf 140200551833775) (lf 140200551833775)) (node (lf 1892579) (lf 7674521155976508391444) (lf 1892579) (lf 1892579)) (lf 3506491)) (node (node (lf 12550758563) (lf 9298185928430976794668) (lf 12550758563) (lf 12550758563)) (node (lf 14027399367) (lf 1022420480244023328) (lf 14027399367) (lf 14027399367)) (node (lf 9224444023323630321834) (lf 936831191234314262) (lf 9224444023323630321834) (lf 9224444023323630321834)) (lf 3506557))))) (node (node (node (node (node (lf 286739) (lf 3441023) (lf 286739) (lf 286739)) (node (lf 26941055082509) (lf 9372062976718496792620) (lf 26941055082509) (lf 26941055082509)) (node (lf 15638012101) (lf 1022431475360464928) (lf 15638012101) (lf 15638012101)) (node (lf 8389501005) (lf 8117414151631694954518) (lf 8389501005) (lf 8389501005))) (node (node (lf 7453250302387237781643) (lf 1144014369836744758) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 3691421747) (lf 9298276004821570879540) (lf 3691421747) (lf 3691421747)) (node (lf 1712209) (lf 5903633720499123699724) (lf 1712209) (lf 1712209)) (node (lf 2023543) (lf 891800691847659552) (lf 2023543) (lf 2023543))) (node (node (lf 12147925139) (lf 918828887084204060) (lf 12147925139) (lf 12147925139)) (node (lf 105015911276699) (lf 9298276008120105762874) (lf 105015911276699) (lf 105015911276699)) (node (lf 1549304248486395928) (lf 7010429358823966933006) (lf 1549304248486395928) (lf 1549304248486395928)) (node (lf 3383707) (lf 7231979464182001549372) (lf 3383707) (lf 3383707))) (node (node (lf 11208532131) (lf 1144034160575987740) (lf 11208532131) (lf 11208532131)) (node (lf 139650796011694) (lf 1022405085738827788) (lf 139650796011694) (lf 139650796011694)) (node (lf 59930162274341) (lf 846761402273595412) (lf 59930162274341) (lf 59930162274341)) (lf 3547567))) (node (node (node (lf 172037) (lf 138547391594524) (lf 172037) (lf 172037)) (node (lf 103915460010125) (lf 7600977388355065577518) (lf 103915460010125) (lf 103915460010125)) (node (lf 14698504331) (lf 1022431475763118118) (lf 14698504331) (lf 14698504331)) (node (lf 8523735119) (lf 891800697484918816) (lf 8523735119) (lf 8523735119))) (node (node (lf 96216999387275) (lf 963883579015348302) (lf 96216999387275) (lf 96216999387275)) (node (lf 33538930286613) (lf 8486421108292781178934) (lf 33538930286613) (lf 33538930286613)) (node (lf 1712273) (lf 972862191303327756) (lf 1712273) (lf 1712273)) (node (lf 17114783927) (lf 7674737335355692335136) (lf 17114783927) (lf 17114783927))) (node (node (lf 3825410069) (lf 1035923578652311580) (lf 3825410069) (lf 3825410069)) (node (lf 4094074925) (lf 9371927886321861476428) (lf 4094074925) (lf 4094074925)) (node (lf 12765696388745191374922) (lf 84671925256206) (lf 12765696388745191374922) (lf 12765696388745191374922)) (node (lf 3277077) (lf 8117540284307098763344) (lf 3277077) (lf 3277077))) (node (node (lf 8412490009117514285188) (lf 9297942734051098345516) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 3825606689) (lf 78073580421134) (lf 3825606689) (lf 3825606689)) (node (lf 135805324288167) (lf 846758097833099284) (lf 135805324288167) (lf 135805324288167)) (lf 3539287))) (node (node (node (lf 335889) (lf 819750798618968110) (lf 335889) (lf 335889)) (node (lf 91277957943850287122169870) (lf 8412697177994545545262) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 121510062301381) (lf 1022424880169648188) (lf 121510062301381) (lf 121510062301381)) (node (lf 15906513073) (lf 120956614574136) (lf 15906513073) (lf 15906513073))) (node (node (lf 3288604689) (lf 1026940570734198874) (lf 3288604689) (lf 3288604689)) (node (lf 34638307581975) (lf 8486529194683838267446) (lf 34638307581975) (lf 34638307581975)) (node (lf 14161584277) (lf 747674507715854348) (lf 14161584277) (lf 14161584277)) (node (lf 136905708339416) (lf 882796790993584166) (lf 136905708339416) (lf 136905708339416))) (node (node (lf 119859250946194) (lf 1144014369366392860) (lf 119859250946194) (lf 119859250946194)) (node (lf 138551150198964) (lf 9298194954321929224270) (lf 138551150198964) (lf 138551150198964)) (node (lf 14832853197) (lf 7969714093854136991758) (lf 14832853197) (lf 14832853197)) (lf 3162407)) (node (node (lf 8486322024707362447494) (lf 8412553061706957799468) (lf 8486322024707362447494) (lf 8486322024707362447494)) (node (lf 125907840344261) (lf 1044959918052671508) (lf 125907840344261) (lf 125907840344261)) (node (lf 15638241449) (lf 855768601662570518) (lf 15638241449) (lf 15638241449)) (lf 3457381))) (node (node (node (lf 1646737) (lf 963869285229969460) (lf 1646737) (lf 1646737)) (node (lf 8781442908838841073806) (lf 9297978767246163886132) (lf 8781442908838841073806) (lf 8781442908838841073806)) (node (lf 12322920481182758551622) (lf 5534662810227242549260) (lf 12322920481182758551622) (lf 12322920481182758551622)) (node (lf 2023651) (lf 6493992592248802672672) (lf 2023651) (lf 2023651))) (node (node (lf 3422724115) (lf 1117019160485757030) (lf 3422724115) (lf 3422724115)) (node (lf 3825655861) (lf 8043708259921224646714) (lf 3825655861) (lf 3825655861)) (node (lf 14564384979) (lf 1044912086343680012) (lf 14564384979) (lf 14564384979)) (node (lf 139104127525053) (lf 8117423173124600873008) (lf 139104127525053) (lf 139104127525053))) (node (node (lf 10478164998020038557708) (lf 1144026463994478620) (lf 10478164998020038557708) (lf 10478164998020038557708)) (node (lf 69823216705591) (lf 9298194960918998990938) (lf 69823216705591) (lf 69823216705591)) (node (lf 1777873) (lf 7674701296663068655630) (lf 1777873) (lf 1777873)) (lf 3473717)) (node (node (lf 1400875) (lf 8412679162496524402732) (lf 1400875) (lf 1400875)) (node (lf 1646665) (lf 124807858569286) (lf 1646665) (lf 1646665)) (node (lf 1941707) (lf 738672806019235862) (lf 1941707) (lf 1941707)) (lf 3252619)))) (node (node (node (node (lf 1597573) (lf 95666437472284) (lf 1597573) (lf 1597573)) (node (lf 90673421238059478307651596) (lf 9371756733043346669614) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 1663051) (lf 1044959918857977888) (lf 1663051) (lf 1663051)) (node (lf 2072813) (lf 8117423158830949711894) (lf 2072813) (lf 2072813))) (node (node (lf 81000833945388945089052676) (lf 1116994971095728186) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 12550840499) (lf 7600896327959819272246) (lf 12550840499) (lf 12550840499)) (node (lf 1513254010118275088) (lf 675616913677795340) (lf 1513254010118275088) (lf 1513254010118275088)) (node (lf 8523800679) (lf 7010609512704666730528) (lf 8523800679) (lf 8523800679))) (node (node (lf 84023517546404981246148614) (lf 1026915279751708700) (lf 84023517546404981246148614) (lf 84023517546404981246148614)) (node (lf 9224227824150619963546) (lf 8043708269816829296716) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 16711885015) (lf 693636815516778510) (lf 16711885015) (lf 16711885015)) (node (lf 3260681) (lf 8117423179721670639676) (lf 3260681) (lf 3260681))) (node (node (lf 8338730055520019054755) (lf 1117019159478976540) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 516157) (lf 1022420478901846028) (lf 516157) (lf 516157)) (node (lf 128108474179749) (lf 720657307998093332) (lf 128108474179749) (lf 128108474179749)) (lf 3375437))) (node (node (node (lf 1220741) (lf 783720902088310828) (lf 1220741) (lf 1220741)) (node (lf 8707709976289488486564) (lf 9150503890549486485550) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 51132458688581) (lf 1022424879364341808) (lf 51132458688581) (lf 51132458688581)) (node (lf 2089199) (lf 846766900234387492) (lf 2089199) (lf 2089199))) (node (node (lf 927820697673220230) (lf 1117005966346223694) (lf 927820697673220230) (lf 927820697673220230)) (node (lf 103915996995749) (lf 7896134305132256542774) (lf 103915996995749) (lf 103915996995749)) (node (lf 1794259) (lf 6936696424625011425292) (lf 1794259) (lf 1794259)) (node (lf 9372063017957162926262) (lf 747687701855387684) (lf 9372063017957162926262) (lf 9372063017957162926262))) (node (node (lf 5973155865) (lf 837768490630152220) (lf 5973155865) (lf 5973155865)) (node (lf 8389107757) (lf 9298276018015710412876) (lf 8389107757) (lf 8389107757)) (node (lf 14698569931) (lf 891797398144729102) (lf 14698569931) (lf 14698569931)) (lf 3375389)) (node (node (lf 56628540203047) (lf 9297969755648862617644) (lf 56628540203047) (lf 56628540203047)) (node (lf 11806195463340117327904) (lf 1022425976594284558) (lf 11806195463340117327904) (lf 11806195463340117327904)) (node (lf 9076870068535266394278) (lf 972858889278521364) (lf 9076870068535266394278) (lf 9076870068535266394278)) (lf 3342681))) (node (node (node (lf 79791760605869320014184452) (lf 1026916381478387758) (lf 79791760605869320014184452) (lf 79791760605869320014184452)) (node (lf 97318524510351) (lf 9371927869829187059758) (lf 97318524510351) (lf 97318524510351)) (node (lf 130306155323533) (lf 1022424880303865918) (lf 130306155323533) (lf 130306155323533)) (node (lf 1071986469257216176) (lf 936852086921494588) (lf 1071986469257216176) (lf 1071986469257216176))) (node (node (lf 10805715087) (lf 1117012563415990362) (lf 10805715087) (lf 10805715087)) (node (lf 93696104730988573316399126) (lf 9150620988537844842550) (lf 93696104730988573316399126) (lf 93696104730988573316399126)) (node (lf 14832672917) (lf 7010555458514021908492) (lf 14832672917) (lf 14832672917)) (node (lf 1040507) (lf 8117414160427787976742) (lf 1040507) (lf 1040507))) (node (node (lf 18143888187405) (lf 981886979388424220) (lf 18143888187405) (lf 18143888187405)) (node (lf 4228341815) (lf 9150566962934502342742) (lf 4228341815) (lf 4228341815)) (node (lf 16980353229) (lf 7010510423617259749390) (lf 16980353229) (lf 16980353229)) (lf 3391789)) (node (node (lf 3288670247) (lf 7600977387255553949740) (lf 3288670247) (lf 3288670247)) (node (lf 1630279) (lf 1022420479572934678) (lf 1630279) (lf 1630279)) (node (lf 893027) (lf 972862191974416406) (lf 893027) (lf 893027)) (lf 3457383))) (node (node (node (lf 7379454317793767374980) (lf 1116991672560844852) (lf 7379454317793767374980) (lf 7379454317793767374980)) (node (lf 1450033) (lf 9371783757939645825076) (lf 1450033) (lf 1450033)) (node (lf 14027448523) (lf 7010402336126691033100) (lf 14027448523) (lf 14027448523)) (node (lf 2056403) (lf 7231862355198526914592) (lf 2056403) (lf 2056403))) (node (node (lf 14161191059) (lf 1144040758250029158) (lf 14161191059) (lf 14161191059)) (node (lf 1531963) (lf 8486466146488078221370) (lf 1531963) (lf 1531963)) (node (lf 14564384919) (lf 7231979437793722482700) (lf 14564384919) (lf 14564384919)) (node (lf 2089087) (lf 8117504237917893689392) (lf 2089087) (lf 2089087))) (node (node (lf 4228046863) (lf 1035941170838618140) (lf 4228046863) (lf 4228046863)) (node (lf 4228309039) (lf 9372081016405773746266) (lf 4228309039) (lf 4228309039)) (node (lf 14832836769) (lf 8117540248023215046670) (lf 14832836769) (lf 14832836769)) (lf 3522871)) (node (node (lf 11745468587) (lf 9371909854331165917228) (lf 11745468587) (lf 11745468587)) (node (lf 5436416069) (lf 138003474497628) (lf 5436416069) (lf 5436416069)) (node (lf 1958091) (lf 6936768487716607623190) (lf 1958091) (lf 1958091)) (lf 3187075)))) (node (node (node (node (lf 1204363) (lf 112159112134684) (lf 1204363) (lf 1204363)) (node (lf 97318390292621) (lf 7896026214343152943150) (lf 97318390292621) (lf 97318390292621)) (node (lf 13893214411) (lf 1022431475628900388) (lf 13893214411) (lf 13893214411)) (node (lf 15906676941) (lf 8117504223624242528278) (lf 15906676941) (lf 15906676941))) (node (node (lf 918813498284261508) (lf 1144016568860000314) (lf 918813498284261508) (lf 918813498284261508)) (node (lf 12282388643) (lf 8486340043499488362550) (lf 12282388643) (lf 12282388643)) (node (lf 14027448521) (lf 7674521151578461880332) (lf 14027448521) (lf 14027448521)) (node (lf 7986798647) (lf 7231979448788838760480) (lf 7986798647) (lf 7986798647))) (node (node (lf 963870386017198214) (lf 1144008871808172060) (lf 963870386017198214) (lf 963870386017198214)) (node (lf 4094124085) (lf 8043744298613848326220) (lf 4094124085) (lf 4094124085)) (node (lf 1777817) (lf 675618013189423118) (lf 1777817) (lf 1777817)) (node (lf 3195149) (lf 8117540273311982485564) (lf 3195149) (lf 3195149))) (node (node (lf 88253503491431971867082756) (lf 1144050653250650140) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 516145) (lf 1022431474018287628) (lf 516145) (lf 516145)) (node (lf 1062975421309026468) (lf 8117288049742616723476) (lf 1062975421309026468) (lf 1062975421309026468)) (lf 3490127))) (node (node (node (lf 188423) (lf 918828890909671468) (lf 188423) (lf 188423)) (node (lf 8707709976289488437388) (lf 8043708253324154880046) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 51132727140365) (lf 124807320944696) (lf 51132727140365) (lf 51132727140365)) (node (lf 16040911023) (lf 96767358468144) (lf 16040911023) (lf 16040911023))) (node (node (lf 1187857) (lf 1144027564110495822) (lf 1187857) (lf 1187857)) (node (lf 103366241173652) (lf 9298086854736732602422) (lf 103366241173652) (lf 103366241173652)) (node (lf 14430134467) (lf 7674566187574735667212) (lf 14430134467) (lf 14430134467)) (node (lf 8121032761) (lf 6936768495413189017636) (lf 8121032761) (lf 8121032761))) (node (node (lf 10805780629) (lf 1144013269854748700) (lf 10805780629) (lf 10805780629)) (node (lf 68723570810909) (lf 8486466157483194499150) (lf 68723570810909) (lf 68723570810909)) (node (lf 9224362949183415074970) (lf 6051252710184853962766) (lf 9224362949183415074970) (lf 9224362949183415074970)) (lf 3522845)) (node (node (lf 100617059377319) (lf 7600878308063751618604) (lf 100617059377319) (lf 100617059377319)) (node (lf 13624729795) (lf 1022405086275698708) (lf 13624729795) (lf 13624729795)) (node (lf 66527500755045) (lf 7231979442191768993812) (lf 66527500755045) (lf 66527500755045)) (lf 3473755))) (node (node (node (lf 1384583) (lf 1135002772535476270) (lf 1384583) (lf 1384583)) (node (lf 131404458762415) (lf 9298276001523035996206) (lf 131404458762415) (lf 131404458762415)) (node (lf 8707854109071898132676) (lf 1022435875822960708) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 974965) (lf 972881983452151870) (lf 974965) (lf 974965))) (node (node (lf 11879456909) (lf 1144034161180262490) (lf 11879456909) (lf 11879456909)) (node (lf 135802505322663) (lf 9372080996614564446262) (lf 135802505322663) (lf 135802505322663)) (node (lf 120960373522580) (lf 8560081960708442816524) (lf 120960373522580) (lf 120960373522580)) (node (lf 2089211) (lf 8117423167627042734118) (lf 2089211) (lf 2089211))) (node (node (lf 51129505521677) (lf 1135009369000722460) (lf 51129505521677) (lf 51129505521677)) (node (lf 4228309039) (lf 9298194958719975735382) (lf 4228309039) (lf 4228309039)) (node (lf 1761487) (lf 8117360104038119899150) (lf 1761487) (lf 1761487)) (lf 3359023)) (node (node (lf 3825606697) (lf 8486421102795223040044) (lf 3825606697) (lf 3825606697)) (node (lf 118211393167559) (lf 137999447965728) (lf 118211393167559) (lf 118211393167559)) (node (lf 909355) (lf 720658407509721110) (lf 909355) (lf 909355)) (lf 3506539))) (node (node (node (lf 10403029131) (lf 837769595174993974) (lf 10403029131) (lf 10403029131)) (node (lf 97318524526737) (lf 9150512901047276126260) (lf 97318524526737) (lf 97318524526737)) (node (lf 14027448463) (lf 5534689831825006821388) (lf 14027448463) (lf 14027448463)) (node (lf 1728691) (lf 7231871362397781671968) (lf 1728691) (lf 1728691))) (node (node (lf 12013756563) (lf 1144050653854679160) (lf 12013756563) (lf 12013756563)) (node (lf 11585104750433446281258) (lf 9150566947541339553850) (lf 11585104750433446281258) (lf 11585104750433446281258)) (node (lf 14430134423) (lf 8117450174931155845132) (lf 14430134423) (lf 14430134423)) (node (lf 1148555360443678910) (lf 990895278289027128) (lf 1148555360443678910) (lf 1148555360443678910))) (node (node (lf 1318945) (lf 981902372551442460) (lf 1318945) (lf 1318945)) (node (lf 105015911309487) (lf 9372063007504822370404) (lf 105015911309487) (lf 105015911309487)) (node (lf 827491) (lf 675621311724306452) (lf 827491) (lf 827491)) (lf 3391803)) (node (node (lf 11745452195) (lf 9371927868729675431980) (lf 11745452195) (lf 11745452195)) (node (lf 7047094345) (lf 1022413883174158368) (lf 7047094345) (lf 7047094345)) (node (lf 2056395) (lf 846759197344727062) (lf 2056395) (lf 2056395)) (lf 3416479)))) (node (node (node (node (lf 1597587) (lf 119855693643804) (lf 1597587) (lf 1597587)) (node (lf 97318390243469) (lf 9150404811357684154414) (lf 97318390243469) (lf 97318390243469)) (node (lf 13893198019) (lf 1022420480646676518) (lf 13893198019) (lf 13893198019)) (node (lf 15906480301) (lf 87971265445920) (lf 15906480301) (lf 15906480301))) (node (node (lf 1171471) (lf 1135019265209892940) (lf 1171471) (lf 1171471)) (node (lf 6863008549520194945170) (lf 7600977392753112088630) (lf 6863008549520194945170) (lf 6863008549520194945170)) (node (lf 1712333) (lf 747682209934393356) (lf 1712333) (lf 1712333)) (node (lf 16712130775) (lf 8117423164328507850784) (lf 16712130775) (lf 16712130775))) (node (node (lf 2214797335) (lf 927837185984806940) (lf 2214797335) (lf 2214797335)) (node (lf 33539064504365) (lf 9298122895628379537484) (lf 33539064504365) (lf 33539064504365)) (node (lf 1794139) (lf 7969669057857863204878) (lf 1794139) (lf 1794139)) (node (lf 3211535) (lf 7969930296323065118788) (lf 3211535) (lf 3211535))) (node (node (lf 125906229436579) (lf 7600842279266732589100) (lf 125906229436579) (lf 125906229436579)) (node (lf 499769) (lf 124804905680910) (lf 499769) (lf 499769)) (node (lf 108203214782563847118798886) (lf 747678905762365460) (lf 108203214782563847118798886) (lf 108203214782563847118798886)) (lf 3260753))) (node (node (node (lf 1237127) (lf 1135001673023848492) (lf 1237127) (lf 1237127)) (node (lf 34637904994319) (lf 8412679163596036030510) (lf 34637904994319) (lf 34637904994319)) (node (lf 114912724082885) (lf 124809065988152) (lf 114912724082885) (lf 114912724082885)) (node (lf 16040927409) (lf 104463939911736) (lf 16040927409) (lf 16040927409))) (node (node (lf 5435957263) (lf 1135024762768031830) (lf 5435957263) (lf 5435957263)) (node (lf 1499191) (lf 8412697182392592056374) (lf 1499191) (lf 1499191)) (node (lf 14564352197) (lf 6936714439023520940044) (lf 14564352197) (lf 14564352197)) (node (lf 136905775456473) (lf 8117414159328276348964) (lf 136905775456473) (lf 136905775456473))) (node (node (lf 120409073868947) (lf 963870381587218460) (lf 120409073868947) (lf 120409073868947)) (node (lf 139100906021037) (lf 9150566958536455831630) (lf 139100906021037) (lf 139100906021037)) (node (lf 68725718605853) (lf 7010483402019495477262) (lf 68725718605853) (lf 68725718605853)) (lf 3522847)) (node (node (lf 127005875364007) (lf 8486322023603420708908) (lf 127005875364007) (lf 127005875364007)) (node (lf 1613893) (lf 1022421578950361108) (lf 1613893) (lf 1613893)) (node (lf 16712016103) (lf 720660612841209878) (lf 16712016103) (lf 16712016103)) (lf 3514795))) (node (node (node (lf 1384581) (lf 819754097153851444) (lf 1384581) (lf 1384581)) (node (lf 131403384938639) (lf 7600878312461798129716) (lf 131403384938639) (lf 131403384938639)) (node (lf 8707854107422429315212) (lf 1044959922079203408) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 974899) (lf 990906277566316624) (lf 974899) (lf 974899))) (node (node (lf 14027202705) (lf 1135032459349426276) (lf 14027202705) (lf 14027202705)) (node (lf 1107989974220161174) (lf 8412634134196832010298) (lf 1107989974220161174) (lf 1107989974220161174)) (node (lf 12618104419557713788998) (lf 891789696731381772) (lf 12618104419557713788998) (lf 12618104419557713788998)) (node (lf 8389566557) (lf 855780690384846896) (lf 8389566557) (lf 8389566557))) (node (node (lf 51131384569877) (lf 981896874993221660) (lf 51131384569877) (lf 51131384569877)) (node (lf 8523341871) (lf 9150612001129799385178) (lf 8523341871) (lf 8523341871)) (node (lf 139652608213198) (lf 7010609502809062080526) (lf 139652608213198) (lf 139652608213198)) (lf 3522863)) (node (node (lf 15637749927) (lf 9150512896649229615148) (lf 15637749927) (lf 15637749927)) (node (lf 8486430125394151096454) (lf 15234973752) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 109412288176133264657432618) (lf 7674566193072293806102) (lf 109412288176133264657432618) (lf 109412288176133264657432618)) (lf 3359091))) (node (node (node (lf 11476787339) (lf 1026920779524898870) (lf 11476787339) (lf 11476787339)) (node (lf 11879686313) (lf 9371927873127721943092) (lf 11879686313) (lf 11879686313)) (node (lf 16040714439) (lf 6936642381429482881036) (lf 16040714439) (lf 16040714439)) (node (lf 8121131061) (lf 7674638256163890004000) (lf 8121131061) (lf 8121131061))) (node (node (lf 83417800140907063963435012) (lf 1144052852877934716) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 105016045559963) (lf 9371972912422530613306) (lf 105016045559963) (lf 105016045559963)) (node (lf 9076770979996205891734) (lf 693635716005134350) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 1024121) (lf 936856480001851448) (lf 1024121) (lf 1024121))) (node (node (lf 270353) (lf 1135024762163740700) (lf 270353) (lf 270353)) (node (lf 105015844192430) (lf 9372081023002843512934) (lf 105015844192430) (lf 105015844192430)) (node (lf 1859779) (lf 8559964871516177481748) (lf 1859779) (lf 1859779)) (lf 3522875)) (node (node (lf 12550758539) (lf 9371972904725949218860) (lf 12550758539) (lf 12550758539)) (node (lf 14564270279) (lf 1022421579755667488) (lf 14564270279) (lf 14564270279)) (node (lf 1941613) (lf 972859988790149142) (lf 1941613) (lf 1941613)) (lf 3539325))))))
set_option maxRecDepth 524288 in
private def p26768 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x1fc423387970f7e202c28a86c10d0e1a84378835b11051fc61e790630d8216b428787f0a0c71a7434f87f191d20f4445f45918af616421b5c6cf03ce07cc449836b0fe11e4e3e687ed0f25418614a82dc8b23170c2c8505f8fba1f1a82ec51509a9416e36b86db04aa0e12386c7e70e1a013a82cc48d206740cc027505784a2070a82ad0410d891ca63f78728a0a714740375051877e14e426847e18fee1f84331504f88ca21ea453c46509ba229a826c5670d89412e1f88506a09304d4088476b8fda1daa4d7c329065a26ba823c6850fc71fb43f186628f571f9c3d5471d8fde1c72822c38304c9410e3478621090a0f3c3788fbf0b393cee811877a8fe30a2479d82f08f371e6c38bc7f10e2d410609d80db00dd40fe32585670d8140f62e186c29193147436248c79192231c037503b8cca40e628a86c4a06f141c387c04f0e1e1eb2819d0330e1940d63d590338fce1e72818c28100dd238e47088e300dd40be253806e82931b6436d81478292005c0a3502d84420d22813c2791fff18cc1344fe385ea3eac2944fd587720ecc2684fc3853a0a6c7e14faf8dae18e47ea4fab8efe1e1c3dd4fa98dae1a8c31a86f6859f1a641674a818db23eaa539c6d51f510bde81686131fc60bda3d8cfff0ded1e8e3f687a285ef40bc53d82f714d63ebc544855914f212ac2ad8a77082a1b443088a8114e61fcc81388030f621482817c2f714d63ebc2aa8a8885ef0bdc816c60f150d40ae3c3877e935b156c53b42f785ee184c4d650298eda408e3ee87ce85ef1b4c19182f710061fcc8118a89150317fc308860d14e62a0434086e5204f14ec812c55514f5408e1aa82f710061fcc0f583230da617fc308860d14e62a042bb86810dca14ec53d855314ee189c20882f51f63177c7d8877a85ef0c8c3ab877505ee29ec7eb81eb0bca178480f8a650d4e1bdc1a6837d0aba283453b862b014609c412342f78eea07ac19186d30bca178479a902305ee0d345448a650d4e1bda811c36d1e6940867a887f2a03f1b4c17b501d9f7a17f27dac5791f69406e0df8266a033034405750178be619cc29b42cf821a0b3a80ac3d10b39404e30786eaa023054c6c4500f9b76054474f500d814605f40b9500b89261212804c41708ad401e203806e9f8b106c25785470a6d3cc636d8f2d06223cc414d829d1f894016387804e9e5b1b6c2fd81fd03fe3cb2801c5a90b991c1e383874ca00318443254fff8cd60c2a7fec6330ca13fee3ea85de9ff3184c2108fde9fef18cc13247f58976008a380c7010fe93fd60fc85fc9fe70f2c22b4ff18cee134a7f7c8030f613fb63188f7e9fd703c408c4fe9896212cc0114fe783ca0a0a7f2c10d06de06bc6f44fe3865e26b27f0c61306953f7e31885fc9fbb108c20f80229fb715e42d04fd9882e3eea7ebc6fb15113f561bd86f69fa70df437b4fd183be076c2c94fcf8afa16040e147d38e0e1f4c2ef4faf9f9e183c7d74fcf8db61bec7d48a869f9b127c21447b983ba094414147038e061ee27e5c51700dd3f263fb87b29f8b109c7e24fc7810a04fc7e2c42500453f0e20e841900453d3e7a787b29f83007c0a243bb810a0eec07c80229f7f3edc4034fbd8afe160401147918fba1e423c7c78f08793eee30f8f7e8ebf07e413447058e0a1d7a7dcc59f0eb63ede3f687cc9f6b0f442d04fb38bbe1edc7d8c7dd0fa93ebe37d8a869f5b07b414582f89f5715243744fa98a9a1ba27d3c52108761e3e3d888030f1d3e9625584150a513e8e3d888030fe51d763ee875c9f43070431b81c49f3f01040e086371ec91c3e3ed870e9f3b0ecc1ef4f9b8062076c0c381a89f3301040ee825103810256016822101293e5e07780ed0cf13e56147830a9f27044435681129f2318cc04e80950c2201ec0fd85fc9f1f0a3416f4f8d805e0a3414c810a9d5715ac3284ea989ce13b433c4ea79d4e3aa41f48eaa9d4f0fac1fa8ea689f316a420084f89f17061c0d34f8980860edc20b83dc9f0f01040f781f103853e162bd857f07993e0e60283e9180d3e0623d83b707b93cae23d8f2a9eff1b6c0f985fc89f3010427c4f7d81d6042a7bdc37f0c720e0a7bcc143028a0c247bbc5330bf93dd636c8f67012e07bc30f8f73883617f227cc1c500420f8227ac4f909ea19e27b8c043080201ba7b7c0f9095e05127b6c57d0dae1a8c33c4f6b85fe050a7b4c0d503013d9e01680948e871fc43a14f6380823d8a7b2c1db0082061c0e24f63838a00340374f61808207740e3449d893a01ba7afc7770fee1ce27aec6cd0ba2149417987b10cb61c1c3f986e48ba31b343ba877d0e0e1c0c3f987b90a46149432c85d10dc93d6e1b480a302e53d660f98235045e0c4403b80d7012d3d5e36a86150dd53d56367869306e61bc23efc40b00dd173e2e786e50fe61c1c3ba87df05e2176c33145cf8b9e174c33182f11ea71f8c3f687789e871b3c1b68f431e773cec3784f5190061dd27a7c7011009084630582109e9b068c1184f4b851e0aea7a4c57b0b213d1e35686789e8b1b6420d85369e871b3c1b6832103d60bd23c2c7050f093d0608681709e7f068c79ec57b0796165a79dc8051e731fdc3bb42118116084279bc28905e10bde14582f69e6b1b4417a480190062002799c70310153cc629b867706213cbe196808b02c93cb629b84bb097a008a795c3b707c9) (q (ReplayFast.packedGroup 6 0x180c34285770da607b414482f10eea1dec40187dd0f821f542c485df086210b45cb47cd90ae17ac2f9805b001201441bc88fb015a209c367904302fa22c43e2c0a317410a7e14f86788eef06bc1738ec48eb7215c312908911061a5c0d7859f0f961f343fb87ed0eee1d6c6644587a052161a1b5d0750066164446f836b0aba20fc30285a10b6a00c43e787c511061f1c4388e651cde224c0f58319069e34dc736877510060eb43a6820c9cdf00bc0188d9b851e0ae2660cd9b1cda053c6604e658066164446f85a10b6a0dac2ae883f0f9e1f1444187c710e2016c02f805d0b7e01847b18633005e00c481d8e650ca239bc1a482bc9ccb00cc2c888df0b4216d41b5855d107e1f3c3e288830f8e21c430285bf11d215dc81d90651cc9419e34d8382a0cb00bc018828f05760bfc4138d9982fa38623e3c6050aee1a14193828705ce162c15687c70fba1d9a3e2c7cf06d6157431985a10066164446f805b0012014481d87c504de194483281f906ee17f46cc8268a0cb20fc0188893063242241a283ad1cd51f1641f86050b6a15dc84488710d0a0c9c2c587c50fda1d4410681e703d6224c826c29506ee3ba61a5830a8f9f0dac2ae883f0c6600cc2c888df005e00c40ca88710f9e194415c866b20993b061a482ba9cdf016c004805103f2099c2fe8d9988e202ba3e7c5a10b7e23a4019859111be0dac2ae883f032a21c484488830d2e18143198577005e00c481d82b90cd60a3c6cc88930da634dc3bf8787101a399437b87cf11f539962ae883f1106224c69b877b0fba1f540f586d30c6609342fe8383081e177c311855b116136661a6835b0dee23ea69bc1eb0632407a65dc6cf0f9f1884378455d805a00c413c81ef04610dae1b5805f00a216842df800d0386215c474802f005a00c42ae88712112220c0d78d99197641f4732455d86d6017c02885a10b7e00340e1885711d200c42ae8883035e0b9c757455d8066164446f85a10b6a215c1b58e67107e1a1481d90830062157469b83a90f9d399e34285770c0a09c40f483270b1608343e287ed0ea134de0168031046208dc84081f3062a1dd4449880305121d8c15647cf9cce0eac75a455d8066164446f885706d6017c2d0805b005a19241418d370f9e1574301889f1d82116a3e7c03100661f3a69bc05b0012014401880ad210a34da3e7d0851cdd0dae2d085bf11d2215c31285b50066164446f85772076420c1b588830d2e06bc2cf87cb0f9a1f3c3fb87ed0fba1ddc3ad876d0b0e21c4664ccc9210220fc6a0c27120c9332642b805b005a00c402f826f050609140f381ed046a0cec4494587850e0b9c164436b9a8200cc2c888df1992161c0168031211221c40ca883f06d615748334ceb8be219422aec36b211221c481d8857210616842df88e90c4a017c028800d038600cc2c888df0aee00b431f8ee9050a0a5444986d303da0c5c178877b0fba1f542ef840f08b617f444f8215086210b4675436ba11221c4350903b10ae420c2d085bf11d21894019859111be15dc01680310c7a19248408231046e1dec0f381f3062a1f7444987d50da6177c1b581f310ae0e1405188b10926157444f841311a10dae37b88fb0d1e0daa760c4172115350681d8857210616842df88e90c4a16d4019859111be15dc6a088830d2e06bc7dc859f04de09c43e5883f0fee1ddc8404d418066164446f802d006242244388195107e35047609067a0ce1942760d08910e240ec42b90830b4216fc474862500be014400681c304de3b04774c6a1211e1b12760c285052a224c36981ed062e0bc41238e778eba1dea6a0c0330b22237c8448871032a20fc2d0802d00621924118823703e635026d1cd3b055234026a0d089068d332681d88572106017c02885a10b7e00340e188e90066164446f800f00c235048468cc90ca23b04318823d11620f7c77584651dd1332642b805b00be0a0c664908921221a144384cc9805e00b40198883035e368c664907d1ced42462da90890d421b144388577005a00c4019908f050a0a5444986d303da0c5c178877510061f042c48603113e116c2fd83470469423e02e800b00a219e417084e902253d4e7a98662a11b017c02885a10b7e00340e1885711d200cc2c888df0c923b040d78883211221c4342908c9d8339dc1d68ec0a11b00cc42b859111be065441f903b210616842da80330b22237c2bb802d00621924118823703ce07cc18a88930da60a24178877510061f042c48603113e124c845c0a311613506028803300b6002484280ad1a8142260178031210f0a3415c4fb98c4a1a5c0d78fb9049142160be8826a1070d7c836869b11f51d5e4018756a10300bc0168031046208dc0f381f3062a224c36982f1050a0a2483fc2b910e1168683d85a0a0fb053c413507b8ce641e6017803320b941de1278255062541d602e805b030141ce15482ab075d41c631981f906ee09b2837c05b00be0a0a836c34d06be23ec835c62f0ded41a601680310c9a419e2f882309d9b13ac3644ec7806200cc7578ecd0b0a3b1a81fc62d0b5d16862d088fb0d3618bc81f506583d209122d0c5a111621fc631884990c95168631386cf0066164446f85770fe218b431988e910ae1a3c1af86f110121f743e785a120c7145436045a18d42418c44181af0b411fc631386cf0c96121c24f889f0822) (ReplayFast.packedGroup 6 0xcac34186cd0c021bec44b88410ec60a240ca81eb072a0e5c156820d0ece1d4e3ee87528ec7225c4208289032a07ac178877510061d343b1820d07520ab2364c36b054208042ae903b03f2208443c86c90cd63ba2364c20106d600cc2c88faf081e08047d7836b0aba1b2243cc55d006616441bd88790d3e103c005805d00a2044401886fb110e210446182e7032a04346f348798aba00cc2c8840f0d931bec005805d00a20444018888710820b9c0ca87c71bce16d408686c90a1e230a410c20103f20a842ae903b2099204e28a84d88f9b00b4019849f08c11dde0be8bd4840341ec1b5903b04021bec3e6805100be00343bb81c1106a00cc2c8882100a2017c00681c1006200cc443885b11c223b41c0889706ae15dc3128697035e3b44758831d03da161480f8f3b0b3d1f3602f805b005a002400780330f9a20443178eab0aca15ac2aa855b050611842148f7e902300bc0188d9b10e51f36028805f001a1ddc0e0883510f21a6c835862f00b600bc018805f10221f3442248118016017402881110c5e017c00681c1106a016c0178031102620443e6c28f05760cec17e82830bfa1f34328481190da06bc4088dd3021a1564433481182fa2042409c05b005e00c402f885f051e0aec19d82ff050620cc409827102fa387243cc05100be00340e0805b005e00b4018888710b621cc476828f035e0aec19d8283108220ac1388cc51b3a053c73847778d424224439842f0eee18bc3508051001e01842df85ad0c963b3423983dc8eef002402d8051015a2114436800b0012014400780610aaa15642ad814d07c2219c43280a307a234ba100c36b0df6014402f800d0402070441a80330b22016c0168009001e40ec3bb88790d3618bc83585651d5615542b5855b050611842148f7f06fd21e602f8051001a0704443885b11c21f46476877f86ae0a1c17385770c4a1a5c0d78ec7059216d43b7859f0f0e1f423bbc05100be003410081c1106a40ec3bf8821110e0e0442d88ed06ae1dda410c69b06fe41aa407c1ed203d1f560f68f368eff014402f800d0402070441a836b0066164402d800b001240ec3bf82830faa1a6c317906b0c9a16d40568f791042213c42387c7105d1f563ea88e08eff014402f800d0382016c0168009006207cc11a877f0d3641ac17f80ad1042211c40782e71151208643c82e7111a2084454c17d1c3d21e6018881302fa21e470c488d85ce06bc7194879805e204c2ad817d10f2028c6d1477f80a2017c00681c1110e216c41588ed05ce06bc3bf48358b7e1a7481f477f805e00b46cf8e73029e331a151c2150bf9080683a86a106d600cc2c8903b0402213c151840f8df62382151c32b0d9a41ac217834d111a07b414482f10efe1e1c3dd805d00b6017c03085550ab2156c46388b91f4a22a2100c6a106d60a8402d805f20760a8c1418b9119820d1437d805b00be0a0c30085770062080419a81951cd60eb475b4201801a002410086cd108220d4417883b0c5e0c740f6828906a218942fe82f1081e3ec2660c42f0df61f525dfc631093219425c8c5bf116b18b432647d580b6017c14182a10062216c420832b04e206541a58eb6885f0de483542a386d61bec81d836b054610bc35088b520d6216c44b832b06a21f5245ac34d20760dac151842f0d420a84005800900620cac3ea862f1ef20d1c71747d58c0215dc34186cd10b6225c0f6828905e21dd440187958f82162c3adc5b50d8510be350802d006207cc11a842f0df641ac42d882b06ba00bc0168031198110be1bc82ff0df600c46cc882a85470dac81d82a3085d14862558522885f10bc350906b0a4216fc37d88ec8a431bec83585208a6b1f743ca442f86561a8483586830a6a1bec42d88970eb60d4483485b5085d1d6e19586010aee1b34019885b112e0d443ad842f042a161478345358c021a84366802d00620a540f9831304621bec41585210c7e19e47bf84a90a6a103c46a853f0dca3e8c293452190b620ac1ae802f005a14842c285a19b7a33d40a78ea08a4300bc01680331b6e3a5c0a78cee85470dac150834d085a16fc2d085210df60a8c47645218df614822d0c42d0b6a0d341b582a106561bec290842f05470d1c195802f005a002c0048031006608dc11a864903ce17ec22d81431b0e002c0048143065600b415185a10f9f38843c1c14f194516863668815102e0bc42aa881f0a761742217c6010aee1a0c366802d0066225c2d0885b03da0a24178840f0eea200c3e087f30b121b9429c842f08be228a290c34d0d9a00b401881f306f208c411a826f0c7e0bfc7bf882b081e05f4290802f1b011486017803320e61e0c28a905d0fee136425484af0f6614e429088d48eb700b401985a1081e17f43188641116a116c3ad47cd88de002400785551f991d6e20888a28b43225c42d81ed05120bc43128fb0885b1a84831436b86d619d42d085b50066164446f802f006210b42ae883f0eb6220c83f87c7832a1f1a3adc83f006242244388195064e0d2c609442d86d6199c2d085bf11d216d4019859111be15dc028800d00be40ec42b81c320da1d6c43887cf085a20fc218c1951ccd10b642b86250be617d42da8577005a00c40198231046a192418a845b113e10b44499075104e1f3421847cf90e2220c0d782e7183910c6017802d177e2e440a78bfe885b))) (q (q (ReplayFast.packedGroup 6 0x41de14782b6a0eb0bfc0a3507382660442836c1a320d718642cb506983d60bd2832c63b0bf9415e17f8382a0a707cc185504d851e19e2824c311208707e41c35033a066122a81fc07f016940a60f98eaea04f07f480cc1ff1fd1405e03c8f66a02b066c11750138e6a05927fdc4af09a118de31b85ac8317062c0d24ff3835a0f3c2d94feb87660f72053c1fb014e09a27f1c1df03813f4e19b86e48fd33f3c3f3479f8f3e1fa21e3c617078e3d227e8c07d01593f3e20a84ab0f661f2a7e6c26904d607dc0e24fc589be1e8c3da4fb983f20c2a7d8cfa30a493eb671384dd1c553e9e03e80b49f2f3e5c0854fa58a9615d27d1cfa30dc93e8608787290e113e7e2a583cb095a14242684f9d8922105c30b854b1fe53e5630b8ff29f2701f47744f9180fa02ba7c5c5b50a021b2a30ac61514e53e1606980b28c3714d43db454f8c36153c3744f81895614ec7bec4130a4d3dd620a85269ed703c40884f63882614927acc6010dc93cee0f682f89e6f03440594f3583d21ef2717c3b307c11d8e34287628d9f1b3c8214dbb8da63f8a470c6d11f4d223636d8f588b9f1b342e7486183d638ba401c03d1b751fde23788e08fdf00b47c847ed805a3dd23f5c5791f711f9e34a90148f631b5c3d847e58db22182217c6d7085d1f7636b8fd28fb7054c44647d98db641da3c1c1510f051f5636987d48faf010482b45218d9e14823e4c3631f591f0e03b8f6a85eb1b4c17a45898aee162207fc02701fd16762bc859c833300a40cc41978052065a1e0c02b078102460128090811b0094046408f804a023a049c0250125043e01b810e8207009c08140a5806a02920d9c039036506d601c81b4836300e40d84105804e0412080c02702010f4e01d83d287ab00ec1ea474f8fee1d3a398c7f70e611efe3fb87c28f3f200c3e447898fb61e223a2c7db0e891c6e3ed871a8f171f6c3cf47878fb61e2a392c7e70e491dbe3c3876e8e7f1e1c39f47378f0e1cda39ec7bf0e791cd63df87348f7b1f747fd47af8fda1faa3b2c7ed0ec91e063c087ae8f1b1e043c647618f7a1d823a5c7bd0e951d1e3f787468cc71f9433145df8fb2177a389c7d70bbd013e389804e8e231c44027470b8e16013a384c709009d197e1b682f30cc21b3c17a85dd0cbe175c3788f33900a1ece3fb87b30a510bc636982f085f31b4c17c42f38da60bca372c6cd0dc91bc636786f08a4b1b4429245298da214a2291c6d10a45149e36885268b1715dc2c54cc9807a332224dc61309353cae01f904886d71b5c1b54f078dae41aa774c03d20313b762be903e9023184440847cd8c221f32768c1ef204d3b3636a90129d8f00fc7c94ec183b63e7a75ec0411f41025606b80949d7715ec7e84eb780863e72758c03f1fd53abe36d8f949cf7010c7954e7380863e02738c1db1f1513e60ef84f89cdf00bc7be41c1808207020e1c0410385071602081c4839301040e443e180860f821f2c04307c90f7e02183de87bb010c1ee43e380860f8a37bc6d70ded071e02081c6834f00c40d343138db60c4a29bc6d90a6d1bb636a86ec813700b404d4097805a025a0c7c581031d0ef62bf83bc821700bc08540b1807a02c205ac03d016916ce2be85b2822700fc0894115807e045208cc03f0231045e01f8116816700f405940ad807a02b2057c03d015d02660168098813b00b404e4111807e04422c9c57b0b2516c62be85b08b5f15f42d745ad8afa16b20d2c031034906a601881a8835700c40d543cd80660f32185c6db06150c3636d830c861f1b6c18743118db60c422cac57b0b29165e2bd85968dd71b5437546e98daa1ba2677c03d19dd33063668cc09cd71b647e245918c1a16422aec6130ab9399e36c90169ccb01047e74e3380663e12717c3231c33174479a4de78d3640e26e9c5150d9536f673b824a9b7702b403f8db7810217f26d1c555028d367629681469b370f842bf83b90cf112de2fa81ff03fa19e425b84b9004536662fa85f3010e3ef267accf51d060ea473d4cf587560eb476e47c7803e005c214479785ce1f1c0ca8ebd0b363aba234c6cf0c4e11a43788f330f2d33be0698471199302040574cc783f20ddc1344cc5807a0104133420d8c0a06541064cc18da21b3c5b74b718aee15e45b8449b8502126a5c8c68f0d222d5a470c49f0aa210a2463c69f0a1a1b1245cc4ad09a922a628d8574912f33cc6dd814f1d3d146e28d9052911b053c6544879826a1b12430c4af0cf120e66588d9302ba3a7a41ace991a7e119474d4821807e010417248138022004c0a248118c62124c328449b8c62126c32847958c62172424b864a8b3f15e43128697035e167a3bac02f0066204a383c7070ee91d9e40b853b103d1d8e2bb8794881f15f441a436b8d3641aa100c36b0df60dac100855d0ec640ec2078767102219dc83c47cf8f9e361a408c02f00623b023b3c6cd10c220c4439831d03d61a6c835834d0ab2156c2aa886710ca21a420a84ab1fc51d8e207820106d61b2437d88108d931a6c7d7440f86d60a84100855d20761b241a2832b00ba103c37d855d0066164400580510ec604443b38821032a21fc17385591bee043445c482180ba016c0188ebb07560604735476780160174028811110660b9c2ac8df7021a20e23b1c55d006616443b188e0881f157431980330b221a847e9840f0ec7) (ReplayFast.packedGroup 6 0x184425180d508b945660678fd0a2af191c32085fca2ab12ac29446578cae1fa449651538c5a16fc32551518afa1aa48a2514f89aa114426946578cae1564490514d8c1e0cf43755145895a19e284ecf810a7642723f4d1330df624aa32bd1331256195c3f491331256156c48f8623124e1bfc49485bf21591fa63f48655124644cc49586fb0dfe24b4494862f0ab6431434d891f12321a64086914d079e0f448a2514d882a12ac27287a50f4214d47e484671f02121c800891c8fd319544919133125616d437d86ff125a24a42df87e9124d1956899892b0aaa195a329c6550bc2194a8a5c611093e192a3f3c5790fcd45260b78d3ca28f04cc0894f2d8cee14ac2988f2d06251fa62bc855b0fd2247a8a2c5ad124d450e35390c09e6314c479851418d42430289fc3bf0b11430636d90c0a27b0784141513b851a1ab416f5139852a0c2a89bc5bd0c5a192a3e9c7d30e9944ae2ac892c924b44ac4928681226b24ac899c60f14e544c620383cca25f19a4362512ba2561854495512d8b861b2a895c67b1252170c85686578df624b2270c6570cb21e8c27085010d8944a636b86a7224f0a3433c512583d60bc2891c6ab0cf140660c381c09e7f19dc88090190621187e30f8f3ea243106c21283cca23f0dcc7a051178cd60ad284dc7a3213544560d18619045d44463508f8e8b2718642c9510f8b960804037510d8552065a763c0f501e619e2227c075019a3d9c04b9109015a105c31d844e88c304c40888ec71f1a19e222cc0cf0301115623085e708b1111622a84450bf9440614d81fd062142be3a381b1047202b274cc025018a1c2274bc5e90bf611726edc6430c7a17f2224c4070c2211223b0c60d0b9909d6388876104e91c6e1a883571539163620083e2897f19a426944958bc217bc22e444f8c3e42ba220c28d22010b8e2f385fb045d0b6e220844f0bf9060e020813101d201bc0db811082030b8c33582da809b12fc33c404b8092012c88b804d1d3a443473e849501be034406b8e9b1a7e32c41f483ef00e63a6474b84cd0992364c41c8e9f030610dc04787190e4a040407180e50226376a24ac4951d2e0fbc2c64495a21a39f488b8033092a3a6c1f483f71d323a840f28f708b1b3a6c24ac04d0ace3a72224c58d079910fe07b8678836703940804183809a13ac74e40918e360402026c3f507d63a6c74c804d08e64442026c3f51d36013406c8cb101a634fc06f8e7d00ca0fc474b803307d63a641d9804307f23a841f38bff180210ac21f8449092a0f741ef86a90b32168c2d485fd1cea02440d98183030a39b42c781a703ea12b4011867901ee388a048c203040e39b42c78189034d013688f8ddb07e23a5c1f58e990766010c1fa8e9b07f23a8488b83e717fe300480381df03c6079473a8e6d1d0a39f40c282c5222a10ac225843f089232c4103804d1a7e11d41ef85a3221e17f2026c049009a08f40398091036144561d99115079944461fc8ea107e23a5c1f58e9907660f9c888511f87ce0fd474d83eb1d320fc474b83b3223d06ce024804d047a01cc0d9809181221c5c3a4511f88e613ec1ee511d80ee025a88dc3b307ba12b42698447222344441e651178a2e3a741f88e9707d63a641d983f51d360f9c88b9119893e0f3288bc5171d3a0fc474b83eb1d320ecc1fa8e9b07f23a841f3911588e64442889c083028944462de83dea21f01fc057510d87523a12885ce85075239f2884c075019a02ba883c6750cce0b82882c07901b2025a881c1e103510ab614382e70559440635082dca00f00cc80350ff87ea032482c50fd9fd2135273fc0bd017639fa87dc0c9017e34e2717c3fb1c5d43e60c28196a1ef087c0d350f5862e0c9c1948904a1e709540688282a1e30cbc18e832b13553d7e1b481ed1eb63d7c17a50ef851e43bc188830d0d42410a877c6db051e0c442fa86789e8f1b6c14a8f46a1ab0a5486a50ed81aa0272875c133022d43a606780b2a1cf01dc0a250e580fa0512871c3750c521bc2867c359219d4386189829d0231437e14a82dea1bb189c86dc6910de143661bd81f91f5e19ac18950c3852a0de486190c4a1af0c34187866b0be21bda38dc71b0e4d43561bb90d383f20c4a21ec4130879433680290cca1a33fbc39750cf821a1a64864507b86f641ea866c7ad0a0942060be9080891f0314247879b0121432e0788112a1930b9c14382caa18f0d740f482468ba30c741a985d0a18b1a9c1bc86f6a18717c4189508186ba4202860c2950cf142fe35086c48b170654342858aa17b177417c50bb882a149285cc28d056d1f7635386390fb942de1b48f3a8ba7174c37250b5851a0ad2859c1ef046542c60f78268a15f07bc2fe50ad8d36418a855c4150c5611b2854c6350b651c167ee85fc8cc71dbc33145df8e0a177a853c3250ba112de25b8310a1271a0c3049092a14b01d401150a381461faa7e9c6831fa542864028fc90a49427e3138f54a13b181c7d1509b821a0f4427250998262044284bc28f0621164e0d18592a12b06bc1225093866a1b92848c28f0619423e14d81c09e6b18ac79a508d84de091a80fc1eb0646407a123c0a30c56091a845c28b059d421614582f28ba317441795083826a045a840c415014614940b9907f8e7e1eea83ec617034d41ee31c81f90f6140760a0813f0612407283cc4ad09a5)) (q (ReplayFast.packedGroup 6 0x18447b9527d8116182c107527b80d2018c141527981ae026293bcdb519da053c74a52758c161ef2939c15b02ba3a52938c1f3051e0cec1885029867640a2533ca67150e0b9c5694a6785d2299a229c1f9061d110e22184530bf9434e1bd90d2a4df05f46c0526d82fa2632935d1d3012d49a60a8815518f946e68dc80770469499e06b809ca4cb17842f78456a4c70cb419489b0a4c3358c74a81691c0d481e1bb92069f83006c7e05049a0920c3244bc06700d6060241cc8971072054c0ab8c8094d329a454482e715a9497e06c91fea4bb04d4089525b81b6060292cc07b1ecd495e042807708b9495621f814494d30bac1748a688feb1b6c1898679087e05043fa4ee984ca3ba41364ebb9d760712929c01b015d494614d921f0625493e1ac835d1441299e1758a66a49b165c8b081a4a497408c7ed5249852a43540a084bb05ba06e4011524780ee026a922c6130ca140563ae876c83e307c480a52439f4e02d403f8310a48303a4089523f8c5609c40f485dea47b106c308901ca47707dc0dc818e9f77106c7dd44a180420ee4907449d894212722efc4150bbe091a117c1f3045d48e690f9100841b0c9c13881e9041948de34d86f6a46b07bc30985fca46710041ee4fed8c2610847f6473d8c52028c39e86f0a4630a54188521f803200740a24fb1882614ec7d8512581160ccc65f502f894a40ba18fc289063e449288dc3fd2235443e2e4910e896f1b6c25b501d8db64072367c5790d9d43fe09690fe9b37010c6cd48e1882623828d9c3f9243d0a6673282989e63178c8d9446181d21182295c52b1e61060e0178182a14f14fc853520f8c6a483a901c425240546be0e691aea21b075488651ed83c647b287ec10721f9474620391d0a1f3073487c47e78c461f9a89bc60d226d43de0f090f69cff02fc73f50fb819643ea3ebc1dd0fad1f2636987c8885f1a9c217491b8cae246a8e6c075239940660ed9018816303340584feb87f63faa760c1871d813ade1fd8eb69ce300c4738520f8d46458a149c293241d48be0a78da6a16709e485943c78b8a0f1a916cf4f0de148ae35585b2a45307840d2522781b202728f6c40723d9131e26386788f0f1e1c2815225806e048c3864005800a029212fc1fb04be36da911c0d308ee3e42910c63b0909487e0ec921d825e1c3290dc6130c9d486606b91fea42f03447e8521581b2113488e52138bc217c411747df83ca1f7a908c085010617f28edc0d923b5483e1488022a41b00840d347898c62105c30885fc87830fbc21987890781413636d904ca417093c904c0d11005447e1fe83de84d704dc0c0426384d617c41314f55a23e1cfc4068f54a40f0a547dc473d8e7a05ca902c0cf1f21471e8e390cb0a6d1cf639e880aa407006c00f84bb028614da900c0d523ff01dc7b351fd8c220794324900708ad47ee31685ac836704740d951f98d72141221fc0f9087d47de21b815d23eb01cc8fa4f3d8c2e3cf28fac0b9011d086610c85fca3e701a40328180a3e30b6c04b51ef87fe01ba8d4c6b50a0d448e06c91a8846f11dc06980ae845b08b42f48236a1fb005c009800b003a43f214cc01d0382070c14c9122a3db163c2e647898f12140a8f5c40107c147a606a8096a3cf03547b351e5895e14da8f1c6a70ded4786763811285a70b4c16c8678a3bf0ffc1ee51dd80ea033404b51db8896025a8ecc00b002601ba8ebc009002201ba1dac3b50799475634f869d07c1052e07c84af0295474e03c807b0bf9473e27791cea3a3163c1e6516d83b645b28c3c613230d473e09a90caa39b03347b351cb805a0354037447188e211e42fe47d5862e0d443ea42598c1a1fc2127c24f04b217f28e4c13509de044a8e3c4f701ea044a8e2c47d1991470e24083dca383006405651bf839a06140cc51bd895a143426a47df81be1f7a8ddc02b07e240123c1c78318f10e4e1c68393188546e6117823501ae025a8d9c5f50af616048d9809700ca035c0d4822e871b0e741c68c36a36f01f47de51b38bea46ca8dac03f0082441a5dccbb9182230d41558bbaa36708d45de8232a3630efc26a4a758b3629d28d2d1a518b60fbc62f51af855643e28d6c0cd235701d40565103986a05545c64bbd8af616048814bb9a3562ef41528bb8a3570a9c1548c12a353113404b51a7805600a460a51a587ee0fcc62a51a3804e00ac5e151a18022014c04b40b180ea02c28c2c3ff2309467e0998180a33b04c4074810aa33718745395199987a30e421a8b8ca32f005c04b4bd997be2f641548bb4a32b16146015193812e005c0855191881a17328c7c5dd0a4d46362bd858103c606a28c5c1e3046146262558522a30f0a043284e338a9e38ca8c2c57d0afe13ac1f04275847a09d22c3c69706ae167c0d78586888f111c8c1c403079945ce1628bca983300bc8b94bc798322f1c1548c40a3030714132517f8b92192a8becbfb17e60aa45db517ba2f22fec1d48bf6a2f30eac1d68c2aa2ef09e4326517597e2318c0a98157178e2e748b9c0eb00ee3ef2179c7bb20560bca801c40120051c3e3878502a2e317842f482688f0f1e1c3d6516f88021732801c1df20051e263c487aca2db061c0d2516b81ae3d9a8b4c2950d560b7a8b3c29b03fa0c2a8b2c1370215458e2d98fe30b5945862cb81e31e91457e09c8e6ea2bb035c06f845aa2b7) (ReplayFast.packedGroup 6 0x4a960a78ce8901b12ac40690bd05f220142eb86f09503183c54043fd87fa0f827dac6951f691a5e36c85f3084e4a92164c69705911a3e3478cbaa6b715f42bd85cca6b31fec82f858a9cef180c340853b0dc91c4e2bb86d303d61c4a1b1c5b30b5e0edc919424586c6203c0d78e7704894d5e0f181a6a6ab0a6c0fe8312a6a7474c04a5351882643426bccd7902d234129a7c7350ff94d366af8e8f02d2380a400cd5902d237da2eacfef1002149429185d50cba1bc2868c53d0a4a43447974fb58c463ed29a5c66b1f5d4d2603b80229e6b0cec79a528b8db24a2a9a3d30d12b20cc45855241806200bc15c4f35851e490479a523f9a8e05bc6f04f5b8da63d6a85bc35d247d3d6e20a929b0ef61edc85b86610a513cee20a8f5b0e723f2479c85290cc23cea79acf3524e14d1631691628c0b15dc30250b38c2642ca9a1c41b0a8a115a7e3c21722d53cd67e390288c0b181479a53418642270a99fc63304f24c5a99ec147223a07cc11953198aca14da94dc1ed2535492e93d8116a427184c9098650a45b492c2724ff39fe61392806c6fb16ed3dce3198f729f8f0c2480e91b903363f1a7a2c6450bf92c163088ff4960715147a24b01a45a148257ac35d20192bbe2e1865295d31a6c81e4a9780fa050a4a9c95322662c0c37d86ff02fa2c1458085590aaa156c28a836b15de2bd457490bf069a14fc98f8a970f76043498c533b8aae431a99cc49f08a9238629e860b0116238299bc53508d94cd610e916ca6670344904863101654cc61109218887b104c305808b08760fbc21e532f826e39ba994d13326514cb6656815d1b1d4cae0868df8a6531bfc5455327851e1b6c0fc831124220512992c01700c6042a832c1f920c94c7e2558f74887b14f421e42cb8dfe1bf4899930d05d20d3c145868d264a2dbc84287790ed60b2c086931ea64b0ba41a782ef057e147c1c181471c7d3d8e29e8f62a6470c6c18c8916a62f184498b4ff58db63fd293ec32d24f949ce0a79272a4a307f49285283863a4a0a944c6d925113dce36c8f728977183425d52c58c224b122c5c6050b154c86308864c85930a2c164880ea63f15445ae531d85d20b2a98dcf39101d3a4e3518e92a6331cfc0b85317893e194280fc609203d4c56317914aa62715e43118f52a62316f42ca530f8e0e084297bce9d02d235a28c7c365231d0b8e309923503de157413c8cc50c9a194497b82e285e307b4178530d86360c744cc530b86360c5c49a43b387660f3285ecf391f9242f2984c725036545de309863322ed44fe3188484897718b425d4fcb8b6a44fa382c6310e090f2626b84d307923f2a97fc4d109a60f1497f530789a6135c28983cca17b42f429447bd8da618a40f687bca60b4c140b0815919614c1674f815519e54b4696892e4a60704344f65301821a2d4297fc10900dd2036815880d0efa1c0c25586f10baa14a297ec63304cd40063189000a5f318a497c52fb83de099a809d0130ef94be63138a3aa5ef078c81745b18c5a16c297acd9302b236ca08ac13102294bce05190aaa50f07cc141518f85161b449759287231d4bc60798118a0434084178501f8646407c810d0210dc949d63169274859306bc3bc876b05914bbe00e8142a003124c80052ed9d8e0462925d24b0f49174e79c87010ba60bc2971c26303be3f3293ac60d25c5463e8c782f89ea71b4c0f5841124e9071e0ef81c68bb317742ec8f5305f14bae1b2828b0bb51c4e3028712a3d301dc8f452e9896a3d1a973d21102851f067a887c0a5cb189c37852e38b7a193294dc41525354b862f882329e9318347a452df8c2608c21e1c3c307794b763098232868318741a086eaa5b7026c923807b0a6d4b6691392670ca14b5e3528678a5ab183c374509583d209c484a52978eba4a5a969c8010e994906018802f0575431e09892409aa739f46f881691aa5399e13890c683ef399c0fb8536a563124c9588490a5a33d3c7ba4ff58c663fd291ac63324694b3e0ee8282a59b1b5c31c8ff4a59707943254f5f82fa3d7a953d2a706254b2618285fc897716f432741f7897612f40fb85fc8923184424843b987720f72963cd6b1c1e05a474f52c58926105c22d4dbb882a0d4c6dd52c382fa3882960c15b19394afe1bd8fb89d2718d42d64e91995e3a4c21a8e90a53b18ac94e52bd9dd206e47e352bb83f218cc13c8cc50aba1b641bb90d504ca050409f81b91f7a3f1c91a52b9893e18442a292b78836117295ac43519d94ace3198386a563473424252af8e4a1e7293ec1e904e249f2956d1d301354aae0be8164a5530fe486652a783e60d2a952c2930cf14a8e189830f051e0d2a950c17d1e814a7e34e85aca53b10443de529b8c561ef294cc041008616ca94bc35d048d1e6e3cd8488a52b05f40b15293830e070a91dc3792051465e0319196852f0a5c91d429f803e008414f41f783f607dc01142f586a207b417a52918c0a1622842c34f21094a3e316921aa51b15e431187bca51712d433c52898c7610842fe4f278e821d1c0d84ce18d5606fc1704cdd9e4e10d467c475599c210cc66e420f841e059439a8754a50f1de429385d90fc54a1631a86a30b5d176e36987b50f761f8c81585db05f13f3e7e787e6837710546dd418f83ee06ec0c7528386360c6448a52818036007c0a14491892249fe20b845c9ee7)))) (q (q (q (ReplayFast.packedGroup 6 0x125e2be80a10b0208e40e484970702308461b82e9233246525d5c2e7032a304224bc57d0b02028411c81c9092e0e1c6104497892e08e4050857d035e0e1c4c98c3702fa0b145ff87c517a1125e11c80a1183630741c38497185a456411e8baa983b028411c85f50cea0e1c1894c1b8afa160405082390392306c2be8581014208e40e483a918392eee61a8bfb02a2440c60c8bba979f2f3c1628c1ea333199c81c519596fa2b540d78a58a2eb178c53950ffa1fe3012223c57b0afe111a87fcbf50b36303a6ccc3f307f2315a631cc15237e308a630c56f0dd1317e8ca8c0e98570e1c1854c298e3a0292609c35914452f1e19289cc8f83162c3e0831e9773475c7b34bb3881a2e760f2935a814344cc0504b898af616049b34b73982e2e2421a8c148eef17ac2f187770c952d162fa867518320c449a34a85a29e0f3247ecb8f188e10d462548f98dfe2cc23ebc31d065e27323bbd1ef205d161637f8b088a17296c251c6ff14b111365c38bf7040e2fca1ebc6ff132d028625180a122f50cf654589370a7e29fa0d0cbc9173e05a45ea418383be070a050c4a303424dd40508182840b0e949bb41838cea0ad48ce8bb9126e2a2c198937717f902869ba84a30342161433386750142088413f937105ba060c19d82ff233a08143bb8936840b17cc2f1917d178e19240be820512ce152c22e42058cce40e49ad8997080e0bac8cc4183814206849b940a186924dd425181a1236a1614333867501420d2c15c818305fe0b740ee8e64830703a4837927b0bea19d42bd857f0626060c1028d9921e63cdc03681e50922303c5ce8c63079a45d462d843912cd08162f980d724ce47f45f8418381d217ac2f184cb099e469c0c180d724ce0a0c22692ca830715f42c087d720de36648798f37039607942318c0f1852318401c90ff0932317a050d0d526624dd4078936b20e209f413d8315094606848da86750af60d2c92082b91f7a03f486381830282136c28583e707ae330419e820516f223e447e8a09169a05f45f98bfb174230240c980a1025e1c3a102c6730af62d1410289ff0c022a125a2c5390a8214fc97f8b26840b18242bd857d17662dcc9368b4516c62fcc5c38163082a0814946873297671824542c6810dca1ff439a9294867b151c19e44a389464dd43e2c13324b5128e8da86670bd619d42f1865101ba128c8cf82e08947178c2f5864d0ca2102c333857b0afa128c0ef813b0d8a1732251c5eb0af6178c2be86510c9a102c06e81df221e17321cecc2b1822081c5c641a18bd6178c0d08bbd231a19320d0d2a7006246d42c286670cea15ec2c081a1056e128c9ba81e1026203a40d38c131f7a09e41408e6505ba2a141c284b704d601f41eb87c5073a303c5fe833117650e761ce9377875630d21cec39d06622ecc62047c594b626645a6817d0f89128e95385eb0bc623d40f184a2834317ac2bd85e30b024da40d0936fa6ae19320d0d369254e17ac2f1864d03424da42f585e309454a9e95386670d8600c48da86670bd615ec2f185810b92172c9ab91870ca201bc43c9374a54f4d8c2b986670d8619248bd45858cce16d43618584a063112c1e64c138af6160401881e12062069a278c57d0afe13c41f04a85a6ea19d45de936911db431c15b45858af64dec2bd857d0b0a4d7c5be4585a6fa4dd42be88ed236a16d42f586750bc616145de936903c20adc098902f0c9516162c2857d26ee19d42bd92a7056a304c1958a84a54f4ddc9be85b726ea4dbc2be857b150a4a9c1a5919d02fa0a049bf536f8afa4dd433a857b05724dbc9538131077e05f492d91948b0b4ddc9be85b726ea06442c2936f032215f42bd8a85032a281c14092a7233a05f49bfd19f22f94dbe9ba86750af615f415c92a70262431c0be925b1806133c2a8936f18154dce333867504f209fc1108e6526e60b729bec5b511eb17ac2f1864c91db23b42db88f4a6f715f49af8b76a4db15ec93653798a960f329bbc5b50cce15ec2be8b7916fe16dc3618b80a6eb199c33a857d0b020b7c3eb9106a32b46545f953738bea178c118827907094dc62fa85e3046209e413f8e64a6df14fc5b6536d83be39929b5c6670cea095412982dca6d315ec2c0821d26cf07840d3536585aa09a29b1c6670d894d8620284d2a36f03c48db4497986e30b41d38bfe87af17ac2f9806b092e044c1eb8484976715f42f585f30af624b44cb85cd00ce102c200840d1fa212144ba80a3174a1ae45d9433d932e481c19e86ff1331151e350903889471944205935a88bf151c735841b0c22115c22f84a323fd4d7e9af86ff16fd4d7e2db86ff16f12a165448a830b6e2a12953c997131a16dc4c950d1882a43423a7c74f0eb14a7e953830c837b00840de83dea5331bfc47a52978aba0d2a302c6050f6d47be47a86ff11f5426637e86fb11e141a62e485cb00dd402e3188043007a105c80550158c6a1a8c94c50138b7e4a7a767c24f10051cf61ba873c8fcb1a843f2478d812e027430991d28e4303a484c4707808647ba1e9c3210116404c1e9424b859e405412543d3864241a2124c7d50e0e0832027c1af1d9d0016027870d0f1a1c8400283d282eb0b341d38174848709242eb824287430d4c79d841503da36ec29483a1252e1eda122c62504894d7630483390dc9422e1b2908a8c37105498f861b08d9) (ReplayFast.packedGroup 6 0x16042bf802d2691000e3e28c5504a6009c2dd8c39024e00045d680350e161c5c1ef8727007e03f42f5857b0bc616042bf803104e609d415080ff01c6000c0118be500ee2e4c046820326ae193a13ac0fd04e630bc01a8c39024e009c2bd85811f3606ac611820304e9000601f8001182a00c48db8be480030f7c3938b8d185e1f1462a82530b7600fc61c8127004e0aa407f8be50002001c8db870b005a1d0c5c98207032d2e3601f8c39024e03f41398c15055203fc5f280e3236e017490b936b0221094e61c8127016e032c05f80c5019230bc5d68b93180606d403a8c2304a602b21efc7c518aa1d141ef80cb017e102c6178997975a308c3efc1dd04a639921efc7c518aa16ec61c8127004e17ac2f19005007600e401a8c5318462eb41ef806d08023994129864e87bf009c3e28c550b7630e40939005006a2eb401d8c530afa15fc24083de8b770f9c1fa83e90b76315a3ecc273075230ba3e2c56b18061d2e1d58c388e8f09547e8471182ba2f9488e8b928a1f159462c440b98aa15ec2c080cb017e03146178bad17261f6487b8ba5188e305410191ae854b13bc08b41b197860afc47a8c230cea15f40d88273035e305415c82a9126106d606d81b5058a0a920dac99701b606b45c681b5030230543338675027604dc09986c717860ae488382a914c906d60f28667036a01ac02e805520aa4d6a0dac5eb0be606d43ef8649007a010c8da8c55175a12148278c52836b143c5c68c15030a469c06d81b104720744030840b0802103462a8c5318ae1d1c5c981b5017e46ac5d641b580721c4486690590e9606d23a3c0391d321f143a390cd20b206d61e881b48fbf079406d86670bc64d6c3628c61221d143e0f286670afa15fc1f3935b0d8a192462a83e918a6143c8f547c5818a02e462a8bad007a1f7a0d8c1b10756300c3b8c13724b51d262db8c5a836306c41d58c028e130f9c6cc83ed0b7713c462941b184e606c416287c517a509ce33a9369056e2ef20d8cbc3024e468c0e881ad007230540c282a903621d243a387430ee2318c17682730a361c242dd8c5a97570bb44cbc9970a371ac45ce840d0d72315a139c0b7175630540c283a9185e0eac1398c030e8e146c152d19f17a509ce3a082730ee22eac60a804503a20eac6018bcf175a02e45c982a522d6005c5e882ed05420aa48b28bc297a30afc162907317a50a96101822121f20a946234bcf8756300c3a08bab182a061405b8bcf040644341358bc2979f00f43a082730ee22eac60a804503a217d433a8bcf189e0b041c582ed188e0a841548bc3141e0c4c1a14bcf8bc609548798f3703ca1fc2139c27317572e3461780bd01860e6c5d68b93188e089c8e64b8da6d20e7c623427385d6305487c820304e630bc5c68c55018a2e4c5d280bf17592e9603a916a971b19244cbc6b718b51f6603a80948a37074416281b0874f0e9c601450b86b628421c9c5eb0bea1f5c9b2936c871b0e341c98c34867b05a45cf40a1867a0d640504497807a010413640a18a16028424b8a2304f6146a3bbc7d90691146e050877715ae142c19e834d0bd617d447a8497144609b406888871112199c37f851b15a91dde19e834d0bd617d4050850b11ea125c511826d233627144cb8947239a1ddc5c64997872a0cf23bbc08b0a9e2ab2285c33d069a02842f585f50bc6125c51182650fae193224bc35d067b0cf4050849722ea2b5a24bc0a1067a199c37f903915a90e762f585e30ca20374887433d8cce40e48ba839d014223d419e9369092e17ac33a857b0bc615f42bf850b0c961fc425283df174a2f4452c88f716fa09e413d8a070eee2eac5e78997057204dc87f4bd18af615f49af82e918812e965bc86ff16ed142e8ba84970a160e745ce806b014223d419e93690cea2e9453483ab0572496c3908c1a974b0e745ce840122ea19242f98c37187a30ec12a8ba5244211945a586ff1699265e0be899691eb15f42c081dd03890e76050839d26fa23d41c1833d01420e749be88f505fe2f7c1d48bdc979f4ca45444b45819e09aa507c02f0b0215fc03e80eb004526a617f834691eb17ac2fa82650fae31423b1cf510ec50e762bd85eb0bc616045a2936f092e2d145079175014219d415c839d07520e1c616439d9352216c42e839d0a1645ec09b80d520d223d2507c9a90af6294c2c081ab1756283a5a2cb45092e028419e833b141e0b9c1c38c36968b02841c08c37075230b23ebc57d0b021bae0ef81c4867b178c3eb8c430dd630d45e782e701422f4433a85f5062230d45a286670bd617cc2f18873203a0ba449b833d151205f46268bfd0ade1b125e8c675186a15f415a82b71eca2f425e7c0a107052d1601f8041179d1f5e3eb8b452336498c49b8327122d2d165a28a8b065226625a2c331065624da28dc51b0d891f5e050857d0cea0ad47b284970bd617d42bd85810fae015c01e885d034e09e413347d78cea0adc24b85f518220c4460e86dd063a1f5c5a290b31449307633a85f5092e304418880a10afa0ad47b285eb183e2894585919b17124112608cc11183a307e991919b2619307633a80a10bea30746158a24983b19d492082b701d63ef403e80a10afa0ad47b285eb0bea099c5c4827723362664390826b02fa2eec60dd17317e9304633a82b718320cc4197892d2166245a5e8c721179d)) (q (ReplayFast.packedGroup 6 0xf14607864907262fdc5fa81cf07da2fea0cbc6730ace134a047c2750002023c0cb8c05036615ec2bf83fb079a15f471780430ce6461427d8bcb03b2453c60c8bd483b310ac2f985e3170e11748fa84cf0e324c245db41b383b230120cbc0010af615fc0cb81b283b315f475b8573088e11ca0d9c0010afa143c2f985eb013e12142bd800107be101c333857d036617344648001103617ac2f1900701b619420d9c09f0bd617d40f281df18623094133823d123d023e13a80010bd6178c0d981d9011e15ac325408f879e023c05c80bd07fa15cc3248b8a87fb15ec2bf8407079a027c2f585f3090a2e5c22887111036472c0f281df0d8e30cc11e8c26811f15fc2bd8407079a0f3c04f840b07fa023c039870c811f027c1e783fd081615ec2bf8407079a10ac052871f0e2e023c386c49f0d8f15ec2bf8407079a17ac2f985f5090a2e5c228881b0e22247c3a191ca87fb101c01983fc8817101c019823926da102c613823d07fa30ca205c57b0afe101c88c43ed87d648720ecc57b0afe301c2018573079a2e1c215802500e602e404787190e2a1c74052823903b24db45fa823d0c922fda0ecc035181e0fb41e28c09099a2edc5fd812703b21c321e2c03523662fea0d9c275090e17cc1e785eb013e12140d983c50002302c264857b0afe102c245c40726f1102e2be896f0af625b43338c0f0b6e1b1c4b843c580020f1406a85650e910f1600084870aca15ec2f585f30bc615fc20541b3879e0fa413a8001078a06ca225c6730af615fc9b083cc878b14e42f985eb090e00042bd85e30afe0f14205c45d079a101c32543c5800214e42f983cf0bd6027c243848507d202fc01a867301aa102c29b896b09161c4440d83c52396072c215881909121e74386844b176a049c5ef444b899a112c5f5448b92b6027429d919b12e5112e21583c50912472c3ce81cb0e1a04bc5ef440b8be60f3c2f5809f090a206c60c840a836717cc2f5809f090e121405f857b0afe2f543a2844b1796206c60c8bb70e9610141e6842b03661c9c3c5848a8e9714e433984d28e8b02fc5c38073086e1e6c047474383be099a13ac27517aa09d43a180010aca15f43a28eb70e96100c2f185f308ba1ba433985f30a6e2f9c5f48bed08ca1c2a3a5c5e30be615ec2bf83cd08ba03743a4c1810e2300cc339857b0afe01ac034805500c604ec38883cc8e8b17cc2f5809f08e615ac24244738be615ec2f1857f07f60f34239845c8e8715942b487428e234bfc388474381aa19cc13584d28e5300cc2f585e3080e0ff475547118ce60f14269813723b2042a385c70b162614fc587470b8a7a15045a04709826e3da22ddc5eb0bc62e7432845738af615fc20190308a3704cc865444b807e03c404643a78af615fc2018447079a302c225851a84eb0e9c00086730af615fc13a8403088e0f34269844b0ae62edc605851b82ba2e1a13ac3a7081609d2287ceb70aae38ba205c6730ad20f9a1fec66703ca2e7482a805524b50f9e2b284d284eb0e9c01a80010be615ec2f1857f176e301c05f8275080a13248c291cf079a302c7c18c05179610ac22e925702be119408e80e517fa02545fb83e70f3a12221f3c0270af61604392870d0206072c0e982a103522fca13ac3a7176e027c00085eb0be619cc2bd857d0afe09d424283fb1c5e0f3427d84d3229e2f2c6ce8b8702b62ff417f816f17fd09d66038c09074e09d400086670ce615ec2be8eb7180a11941f3808d01e213fc5e584dd166a2cdc1fe8c0f0b6e1b1c59c43fd8ce615ec2bf840715090f9e00083a7176e15ec2bf8b8702ba302c9bc840707bf17ac2f1864a874f027c00080330cce17ac2f9857b0bc615fc26680eb099e06d41d38c091816301c13a8fbd1832495c5c383cd086e101c1fd8c0f090a30142328bfb0d8e1aec5884275980e302404f85eb0be600fc0218275179612144538c04874f133c2f9857b0bc615fc09b83a7079a3da422e43a7826e0e9a0dac57b0afe065e201911880030f7c0008bd30ad206d4601400180022f0c0cb83df83621d2c2b28c02874f019c0c042ed8d72141a13ac6670ce600fc02184fe84a700f4852420792a62bc41e88aea836b00045e1816917ca001c5d641b18ce613420ccc0e91f79065e07491c8800f00f450740038afa15fc1fe40019872001c61783a7032e2e4c06a8003000217cc2f185650ad6316422b8710832f000c0cb8000800f000c00080071726065e0a7815d0a1e300a003cc39024e065c0da8c23000e094c2b58c54832f000c0008c0317ca05449988c46800f001c61c80fd04e630541548003024e009c2be858103ba071415f9375032e40143b98baa832f1c242dd8c5b0c923152003c039006a265a001cc3901fa075c0ea8c2f04e63052000c7c518aa30e4093800117a603940038b93032e03fc39380030e8a032c2058c2f18464dd447a4197987215ec2c082a105520a9c60a8c47044e06aa003c00117a603943e28c551872049c07e80c5000603fc15487d91829000e072803718aa30e409380270afa15fc39187270e5240141f391a507d2314c1f084db021e0afc16287d7184500063e28c551872049c07e80270cea15f401f85bb07be1dcc393825300022eb401a870b0e86000c60a82b9055203fc5f280e3000e065c0cc808d1726081c617893103620bb428d8748811b) (ReplayFast.packedGroup 6 0x181c215913300a20804217861321e20d141b5834d226600bc004803320ba1dd42aa814b0a7215941d383931029014635080330b2244cc1af805d00b6014402f806111c6418c2da910f0862184c420420b805a00c475c8cd704163b92164c34f05911326374861d068512a646e886f049220f2122c1ed0489122e14a82e488a3158c32844478ab615641ee435fa2661bf437d800b005a00c442b90990c520d7c10084470c22184c44f883f20de09c4413927d01161d3465e8757032a11446a044898aee15e446f844b11d10c861908195261e0c7a239c4371dd511460d688f110e2103c84488e9035e220a226c62d2025112e306803100664c421eac6110c2620da1d9c0330b22103c46c43178c220802005c3b30896002c37d83b300161454019802f20ba19a436084a90eea14e42a583d5062e220c44f88d106b61a4c20985270b7e1c0c474880b19750ff6340909c862f002c1fe86fb062d0ff622583b2862f0ecc223855d107e4224438819507660804308889f0aba20fc18b9089005a00c41fe9297197d0c5e8448871062a481c18b8892889715343ba44478066164446f440b8d3a16fc3604405881e20ea201c60d0b290ff6045882687f712bc2a18536876744cc84c800a85bb00dc7d041bf852a06fc35582dc8017002c1d9913311f50ece00583b325310fb601880330c1a165a1eac4af005e00cc2a184d6878b15dc82343c1832a44921d9c00b006600bc8de88c30eea14e42a1854b0a9a20ac46a88a311f6181c7c087bb0e061cfc3fe8fd310e6422444383b186b24a821d3c02f005a1f3a155c02f00660aac26b400b80ba016c0c0800a867b19ec0a6c6071f61002e005814d005e00cc92086770557158426a400b8fba379c1d3814d067a002c37f854d10e1002e6f383a7029a094c2a6800b0012050c1a382ab02fa205418b8e3c855700bc0188d8f1cd20aac741433d911e21bc440854d0a7223c4341901f0aba20f2129c25310de0b9c440425385d20bac42f414d805e00cc26c8de7074e016c016800b001215a48e484d70cee139c257814d0ab6159c05787dd08aa0cf492082531d9a466c1a14253868e094c9308275863a4c2a129c27504a6227437f889e874f0e9c7d7802f006619a426b43a786f6150c9a581f9001600240a283128727207c413881708263d7219ec00b00ba044c4458877102a05f415d42f385e6148a15dc10d1b7d0a9627087b484eb1d9c41342538a7a150446842058d5a0a3494541cb808200f42fd85ef04d906d68fa84650f35065e1fd83b282ff0d841a98a2481871b5436d8346815b130433c4093842e405a022c6fb12b1000e0018045008f011c00040458aca0112046c6fb0dfa2a1a001c0450e12000a022c0c3000605fc00083bf0af615f42c08045180e024c04680ad0082010c5d080bd17ee43dc3248c5f21fe236a049c17f008a301c00180eb00024854023c3bf0ce6135a022c00302fe011402380b70af6160405f80cb17422fdc056800721ee1d1c04940c382fe2f52056c02d0b0215fc12940758ce646c40004003815a000c2b380c502fe15a46034003815a03140bf8001077e199c339800309fe155c03a8197180d000e056817f000606d40e580c30ad62f2a0e5c56b1811030e06180b902fe011402480010ad62e845fb8c050c921f7c1d884dd21fe1e1c1ea41b5815a03140bf8c070aca06c600083bf0361000e05680b9018a15f42bf800307ca12045d840ad815a2e540bf8b8700020efc3399185032f159426840ad970605fc5c380ad09ba065a056c001076202b45cb817f170e0114000856517360f040cbc569173102b60bf856b170d023e349828b101901d62be857f223d00060009179011d00062f18001032e1324266844b0be601d42b3845c80eb06d499880d70002065c26680330ce619d40e5803d00ea3ef407d8135015a4dac15241cb836a4cc40e58205173e2f242c0857b21ee00040cb84cd01ae00cc20281b526622f642b98be90cea0ae42f585f30afa04d4278806f090a07940ee8bdb17ce2fc42328a74840b0cf404741cb811e00fc19e8bc8836b08140474197800206d40cb81ca84e703443a341cb800206d422383de836b00040da81cb011d066601f819883b30fd424490350a05072e0bb8574820b137438740ff807600e461240e3825630fa066c95d163e14fc58b409397fe2fcc3ef8bf5030a038c03a80cd176e199c33985f50cea2f2c07d82e5058e4cc48578bfd05760c2c3918741055646bc07f832114b9023e04780010ce6072c5d081d9088e024c13a81050bd6178c26682730c9909d60ec8093181e199c33a8275099a2edc1d38bfb0d8645f415c86b7126509d60ec84470ce60412049c4470ce6024c082c4d3000e2f52049c5730806192413a8b8717ee030c2bd857f079a10ac2668bb717f60e9c09380930e321c9408282a1231a45f213ac57b0b02080c9ab844c83b30f7c01e85f30af6178c2bf84070b760f3471981d90992146422e80cd221d076620393630b75065e2bd857f0915023e0008275011e065c0e5c0010ad6178c2f587290c9506ce37d897e832f15f42318eb70cce19cc2bd857f180a11946038403088e15cc1e68b870856009405c91f50e321eac0cb84cd18120fac0d98bcb09fe1374912812312f6072c28285b90d624d6c60741b3970e02e40128035013e))) (q (q (ReplayFast.packedGroup 6 0x2482a447380123f0a225c0091fb90e760048fe885df00247b8423d80122232011c009004501be004806e820b048c08241cf8c5212a2027c34d02ee08f41358709026e496c033806500a602dc06780dd2266145485f912d2076194c390855d0b6a16fc1ce9317230e19442f485ff0ade07149ab826706fe0e1c183869b0ab615542ac8565098e0f8c17f804f039e082610482ef1dde10d477642ef887211ca104ccd519a610cc66841cf839e0bbc1048a2885df07a422580a305de3454553810d1635112e5868a9f1626256c08683391bdd0bbe31285790146112c3f58aa2839f273c4da899d2146275a027c2ef0d62013c0e7820904e2273c4eb8fcf13a508265168a271f9e28aa0e7c1cf03a6246c138859483a7074c2a0853d04e229320e7c209039e385c2dcc4351931165648489111f9e24320e9c5410a7a27d2027c1d30b2a26844dc890b13ca27a44f683310a7a013a2cac2710cae28f48688a3483a728a413889d0839f00dc104802b0bbe0fc40919037039e074c759456f8042487c1e685431ff508f62ca80dd047a0bfc0a3855507060e1485f86330ade461c96a8348847b165406a80db01ba033c85c855d047a0e1c1c190b306123d2c1338e7109763d9211ed0b90aba165406d80dd15d2194c8c385b8841333dc7908f131db235b478e820908ca08f44cf45df9e2e33e46b78edb19ba082411e899c8b7315540a3921f26ae3d2a2cac5b90b2a177c34d85690d81177e2dc90b920ee0e0a2dcc2ff0302147436290bf20cd1656004857320d204ec15b85838cd61b122b9c0550301140e0d785028abb18bc9594519810a10a2287c6811eb1143636b92d68a0b0024338829d053607cc38245039f6a3efc86e44f18ce619a433792ec83b3048c26e846503b1118625684608493092480c432183d60c82270c3691e7512a63488b0089131a3498e44678da24a6a210c631084110f636d906486c717bc1b144238a7a10f2028c28f00a100ce2118032837f0ddc0df42ad895a0ab2225c6d10bbd10c69088f788843105c958440f8da242da202c31b2555100e004840d03ca41021f6c2b326690cd619c8335126d0f561cc83951d0508061988200878b0df431c90b087671a7c8a243a78956139485585350f490e4e00481410bde108495e435f9f1a02b21a2c5e10bce121218fc16d02de377a18bccb91d5a10d475242ad808600fc286869f09fd0aae64a84371c21094e800881103ca124c3088631082e124422b80d7077e00047ec8ff5050509267b2869d0b7e45dc81e8e70847f120c23e85fc84770d241a58303057108ce2779082841b0a34106422d8b8222d2106c6ad2289082e016899516d614f4597402d805a150429d898284030cac1978900832b476c89184d8829716743c9846680c33c646b584651e35017e14a90b905720cec738405d847e08f476b405b9aae354411d8d6a80a30cec15a403383f602ac04340318c3a08b41198189035100be7448d3b08ca3a1a016c9630a7e2c8a007cc9d001b32140b48c688013002492086770555002e0b6816f1ba90026899835f001221cc438800d00161bfc43785590aaa16fc43388690ab621b47e7886480170024899887100161bfc437400ba2660024006800b108a0804309906f106209c41a5820a801b0d7c0048873226621c42da800f10d61a04006886f04021844309886310620cbc2ac855510ce4274434400da266002437f8870801344cc1af8009001a47ba007c0310066100a006c0310066003c201800900be00bc37f800f005a2394006800b0386215431788dd0efe2204028888f0faa12a41a881ed0ef6184c3ae864d0ab609bc12388ac80a31a9c1bc9060805b002c42a832b0d0618bc006805f00c215f422586a31dba16b446e81c100a21fec3f987531ea208343ea883d111e184c7bf8379052a39cc27d82de801f0024005802f0dfe2154195868307da2374007805104a61fcc7a887d5085e223a007c00b0dfe2154195868300be01842c1800f0b9a20f4028802d02fa2092028c6010dca14e43e68555113a39dc466402d8c26002c42a802d00621fcc3ff8f510f0a1f5444781f3046209bc1d7834d1f5100be899802f07da237a017c009226623c417584890016215c317800f107e184c02888930da61f540f6877b005e452c3f8889f1162180c94e402f801244cc47882eb0016215c02888930faa1de414486d30b6a00bc2ac88be805f1ebc33f82eb226600bc019868b078a1af4255850111a2150c26c4051a266002c42b800f107e184c317800d00be018421781c111061dfc474857d0d46458c7bf85591ce5003e0058031040609c40ca906f1d690026899835f001600cc2c8800911f6215c46f836b0d0a0804309883f049208340ca832711261d441bc8765055a220a004c0330b2244cc0058009001e080430883d51136212c34d875b0861003e899835f062e228a004c033005e46f42c8835f0016017402d800d001e017c03080090382103c1f080510296221c3e888e2829744cc34d82010d86184c2da805f001600340e080330b22052c21883b30b0e21fa0a5c05f001600340e088330b0e1012028c05f001600340e0840f006616448998031109e211c42887970402184c41740098c0e00cc2c8913306be002c350800910b6213c1b58201085e0d343098849105e0c7c0ca87628013) (ReplayFast.packedGroup 6 0x21cc7734893a5460d22447c39907563b7a3a4c7d90e920544446c16b02da3462157c15302b2361a0c5c2af0315218e82688629117378c0b78d4890df33c40a78db890db21b44378e52910f058464e486d82b221b23bacf650eea0ae2441c331065a272a03fc07f015d216e42d8d0c9103080448a8327126921fe0ff802290ef0bfc1a4487384823b0a15ec6d724a9045614982b681d303a408a4219856e0af433a821885230a4415c47738ee63742151c22305451f3e3ed8d8c8edf1dbc3e792c11b0121c6650814f1b0921be0ab8ca290db0554654405d80ba016a435ce6f253e0d1a433c217044a17f2432c5e125c10496433812510ca31ec0b08d9690d3265418e895490cf219c0aa815102b2320a433d27702a6055c63f486582be49cc65c4125995e49cc6c8411d824a04721ffc3ff07c5218e09c8f9690bf0b9c55a485b829e054c63a48578c72099a42ac44b090901fe00c807f2301214631c8fcc84530de486f42198452086238bc7170045213e0b581691acd047608e8d730242363a425c25524124dd41bf4849860e19e2423cd4b1bca05bc75048459ae6364c0b78d009083210477d8e0b058a3b4a420c8411bfa0b046f5484185860b1c764482b85860b1c76540c9819220aa14fc57f053d20f601b883c907f34b40b48dc88fd7347418f8e0a818f031c3f5482b9c46348c0b78dbe817b02f43f54125824a20aa065c2fb0cf102f606580bc907b00e401a8d12824f00dc093483b8082077403748379ab605ac68b4833806a3482418c4ab231d1c566f984351be9049e01a8d10823b049c092811d1bad032638a816d02d6343a060c365144502ee05d80c9018120be4178d448193031405f8c6a818332dc05c8d448177030406480bb18e120be18f8e9a905704ac08f8d768fd739fc87d8d548fb31fac3ec8cfc904f078415c482587f246a240fcd951afa05a468440a98152038240cc3a319e9205e6bb8d8f02d2340a40ac1fb1b6e099a05ec0bd1a89203669881691b991fd63548f64820b00dc08247eb82d205b46bd47d982d6341a22dc5e30be6116a3d3ccab03a232b23d0c4f709e1001601a846507d2001231bc6e9081a18da3c1c1dd03811dbe3e781550f050c6687a892f0632240238acdc71c4605a469544df8ad21c521b9c28f06e60e9e899895686e70a3c022828f06e6156c4a54373851a0a3c49c8373074e246c31c85590aaa25344a78699095604343b787a112a6137c37f89548edf19ac14287a70ede122481c89548f4312ac1e88fcf09ca16d43d0914b1f923e044a443a785220a3414783a6849706bc1e8824a874f08e449c85550ab2253c4a680a30d3204341d383cf07a2483c4a94373851a0dcc3ec836d0fc30d944a347d9851a0dcc3eb834d0cd61f523ebc36906ca24621b9c34d051a0a3c335893906de0dcc48d89590fab18e437b47d189563f1498f47cd8d3212ac29d918e8edb15f435591268d871a74361424b814618ac167824b0eda177499b47c5831206923d7c67709a11e9603e808304d11e6e2c7920d23a11e5e06791c30902494a230c461218d1e4e76391468f0f349470e81691b811dfe3488f428ef33624711814f19491dd60c681c48ee738b40b48d348ed33a8c21c8cb68ea344bc26a4469814611a23a4c74919623a3c0ad8d928e931d440a887488ecf0f4430d44978bd2178424b4765805600a40128cc28a17142c5124763a38207023adc0e51b8d096e12d8cef0bf91d5e24f8fa48ea34a946d94441888239c48434529884a109c011417582ea27fc37d8528896b12d4286474d821a122231ac28b0486422a17cc1af0c4a0dbc0f6828b1b7a0be22edc0b50166006403281c08a5344cc4fe42a589560e820bad13313fa156c2ac855513ce05d44f84243a17a1da20bac9dd054a268c051862b0956105429487b70f6a1eec3ae85350ed61cfc23683cf07a227e435186350b6606b42ed89bd06de043434c81750485176e31a83a1218a271a294c52913b90a964ee82a50a534c7c3a6890e854b0a944fd867b0ea21ed43d182a513f61a2c255810d25d613944e383d106f63ea44fc42a58c7212ac20a869b246e3ebc3ee834d138e26f4145810d0d3214a415285da8ea31f744de4697884a1a5a3a6c53f0a7a27f42a789d48da30d6414386d1095604343f0876921911d2e0518b4a8e93364c0aa8c808e8f056c65647439ce21d0c7b2474583c60ae213bc0a904ee4bea3a1c5bd1e911d0606d821d22791ca68e991f08e4f0c448808675053a1b4a1c9c1f921aa0ddc0e583928e4b078415a46c38b7e1b0a26fc69d089a16fc1e786c10a02137a391c1db25251b5636a862d0c1e17f20d1c33b03451c7e2d38f64877b03ac03b8e6f00aa018c011911d08320ef238cc0210e2f0e741de461f8b86192a0d1c1a30c3e07cc30c91b924e11c5634d86c48b27170c2c94711893e184422e87090ae91c3e03b81428e1b184c24d87050fe11c1e2da914a8b3b16d42ce45038b8609621b8c3710a0512a619282f4833345fc0f284a8801300240cc4705801241a234bc0090d2d1ba60048706879300241e446d380121c120fbc00903ed1b1e0049248893b002424e468d80121fd2342c009247918a6004902e85270024149461d80123cb22efc009204d16560048f3e8a57002429544b7801212da1ddc009077515be00488a88953)) (q (ReplayFast.packedGroup 6 0x33aa116c22d0391060e2d4818297cf403c78748d19b52057466d482b905623447004be59b4e33640ae8ef697bf055c0a98c6497bb3f8c94781c88e530364394447382c231e222ece9708ba11cc1894bc9a06a12323a3cbc924d21d1a5eace1f02aa3282163cd771b3e0b1c6d447478e8e3a0a52ec4ad09fd282e36d92c892db17cc52e489b85d62a62443c21b045617f2436ce47194205746c2485f83de2f5411846bb94160bac50f4445913621b44438e2087f311144b6885e87ef1aec95443f387ee0fe479483f31e3d2f6e64d814f1afd2f666c5814f194d0fde1fa83f697ab42c47608262824704b40914bd187ea2f4212bc0d704ae49aa5e1cc731786351a1fbc3ef07ee3c925e9d0191d821d7a1fcc3f107f23c8a5e8c3f11e212f0e0a78d0a935f08044d747478e8e363a376c3290dd929de77b8e8302a6369a453c31b114d298653082e914f111164b68a768127035c049844487ab0f547474bbd826e3e5a536c44309b11e7e17382eb15751bb618d833114d915262a486ec8d7b1a2c3f3879f0d7926c61ff8bbc8c3f183430f4335978627da199c333066a0cdc4d8441d9fd6115c20e8f8900ce3d9a5e7ce471c3e055c6504bcb9c3e391c0a98d8497171f4c6d88e8d029e33923e9d32d02a6055c63e41e98c1607a43e9435793ee293c5b48ac506ae2e2c5934bc999b248bc7414bc580ba0bfc41c4bc381162c9a1abca4f06ae2b125d2c02107c1298e5d28a6305d229ea5cec69117392ef67ea83e4976f1bf45bd4bb5893e184422e4ba585d62e920f3c62303cd2ec61948a8a973b1a4c5ce433395160ccc5044bad8cf62eae544868317012e9653d82e715811f4e3e9927c974327545994b9f83ca20625cec68915752e0e344869115e12d1e37f8af083cf0f442bc84ab1eea186c5c187b7013e079c8118b4704d92e6e37e8b6a97331bfc5b64b978dfa295a5cac6fd1691161637d858497271bec37f8b4a971b0d5c5c5c6250e9d1f46255868b07a23dd43e887b720461ad43f34b879e9e1a3a5c1c4151f664c7a3a7d27d0e9e42520a5c3d102951bb626486ec85930b241d482448b9f12ac2e74b47835a3ed23dfc0fd02cd1c0636c84af0ed9162634087bf0e02162482886e490e321c470f4b35868e1dba587c09d1ece27ec22284430c2201ec22b4b0183f24a1a431c6db10c52a9e3198a9f84f24912542d0e325a649f2053cebd014d29d68b88ffc94bf112c38b4a5d8db2179c2f7841b24d5116e00083bf08b528461ae835306b22842516c61d0a6d28ae013802518fd27f64fe8e28933f39644cf8d34831306249b3496f92de38aa513ccef0c8e19049054a2582da38b2507c5bf0305142e285923e93ff17a42f8864e93fb39540b58dcc92df395c0b68d32913f03ac011488b92de222c96346198c32227a091c12313f927ee06c89fb244d27f60978dd6823f04ac08f8dfe93f7405c16d46718cca19c416f49f98cd213424f8c4af1cd64b6a3ebc7d712360dd41b7894693d312bc26949e781b244724f2d3031385142e0b5816d1a3d0306060850a93bb04846f049d782d235720fbc63303ed2426304890893ab1bf4597487f90fe26524e9c5e904cd273e0ab8e8e915b0d4c54e4883915a4a0c441449381d64b9a10bc4930f1212442f882172489271e36c8ff8937b105479992e49357184c7ef44858c62124c242881090b7216c6a4487f8dfa266207dc0fb26aa21fc18949a38bd6178c2dd864a934318bc922499f82de37424cec63325c619324cbcdc31a4e05a470f497b8c5a17042d6496f92de05ac0b48d6a92df383c0b68d2088131034204865292db0ba41758a5e85972e0458582cb15ad1216905848492d709ec13e806e926309fc140806e875b1e1c1d483ad1c3d24661ae8c12921f179c2f7865085e30d4417842f981460be2484c60102e9223e00c92ee849f332412740cb8186032c1a3479b875a223a38ac71519191b567138d2f02d2372a282c0f121cd0fa60a987d886cf19d428241b587d206d2047c367011d08a635382288afb078c3cd44198afa1b521e1c41907850b8e31982e28d8f0ddc363414b8c46052a0dac0c5036907de36c81f691e32f144788c0c8017354c0058d1502d634e2482c37506da142a0bfc35d02fd2406643815d1ae523ee635815d1a01234616182c11bd90c5e3b483168eab1d5421b84391dfd09962f085e904c91da6468876891e3054c5f748d9a4620e1a458c0e111b10abe4588d8d055e3602458c8f11162054471648f191e236441578db491e322c472948e997c205645f748e5860e0e0a3edd219024914a629491e480bb01743ed8c9d02ba3602006c1570019238e07590e691bf0d241a382270571227e0ce85969033206444f48dd8a8214f456144c989920d1a46dcb47082a2d9a44fc89f19e923668c5806e91ab41340a348d1886e10cc65948cd832e0ed424248c9838a1f740e148498de62122461c3ab074a200245fc0190dd522d6296907485370a6c011424b86de092a437c86f1d3522c60af82af1c4121467d487dd10a122b69418905065e255a3edc7db00ba055c63c40c782ba057c65140bd818e02f2454c275114f43d419689aa901b203471448a39b9a34c40b78e54913f0e941cf8e78913b095479b489b90da38b2439c47d1d9d20fe41f8e248f9f0884933405d8f9e38b202dc05d00b6) (ReplayFast.packedGroup 6 0x116c1c6817d1e5e2c9a2fac6e50a1e19ec5bb4525851e41d415a45218a4a14842098b1e8be72c945b08a7d078227d20d8c1b116650cce1998bad0bea1c0c3fe85f28beb116c1c68b2716c60f0453f457f800218c4306913704b2493423b91eb21fa2152054c8c7015106860d080c8815300040548d9d2076150c2af86310afe184c24d8a9f08ee49ac2f1c38502fe032486387788aff0d2444185470bc502a62a1855f015217d493885470afd02a600085430abe02a42fa834b0b2a45041c545f58c62102c90f8fc10d961d448f580eb21ca21520d8cb7914120f0454540a98a86157c81d90fd217e0a3c08c85f5209206c485f8631081640ec0fc85eb0d961d4405485c9021225ac48740a9800240ec36587510c7e04240548704836300041c381b1019217a423b466796de282431bc17d26a117d687e85430abe102c7e0881f028a01f489f91eb0d950e960be8e91074a0cb44f2438b86960e2a2f9c50f26ba05d22f5c00123ba024c04d8653117e099a2f1c383182a431c3d0905c827b042409e457f800218c481d8613020a07cc4d58a9f070e494494f86d3077615fa2ddc0010c2649c421890288b0305343418681150515fe075905c8af707e49288313028a43943d2826d04f6071227fc68b05d204347f982cc89f7156c2ac84fa89130d6424444fb92b64c7c4ae448fa31242ec29284131619116e8c490bb0a4a104c58a855716410fc67128e29086a32721efc5d1063a196c0a643a5990e377c21a8ddc871b27bc4ed8f8113ed0e2e2c1904886cf3ebc32b424f9e6e0004068824e86330d647a04257901a22744fe422d8dde2412053c09d24ce0194053422586aa24e2109c2d525f60e120e6c001039907660ef8774814f477404d809d04c6006405341cda4ce089412b41b1870e224a0d0c117232e04620c9c79f14c106263c1822c825f1e0c5ee401580360052015c6690055001e0358006825b229c18c41058c260d9a07fc2130311038e0bb8748800b02fc00240a18d321b42043c6db0e4d005600a871880eb1a54916403b817e076201cc3eb020900ae25e86c680131f6c157400780da18da000c0010ace00041ef91990bd6178c5d98650800306c48cc800100b2158c4d1400392a6244419189908003158c2b0854d0aca001c001867500ea4674000838d17120ad2000c007000600ac03a800900e204bc10180870001001e01580030bd6178c01c8075000e192c1c68b89233219d42dd806b056a39ba003c00701d617ac2f1803b0c9646642dd8401025a021e1cf83a517f500ee5dd82030b0215fc0118071025e0e7c000c001077e312c5c788fd091d00e600185f50cea0c441c681a10bd619b42f1884b01fd00ae03a80030bd619d42bd85e30b020e3487b82b50c9646642dd806b0056042c2a580171e6100ae2f585e30a964b62001c6670bd60e2c03a838d26d2000c45a80eb000e14b437b80bb014200e46ce81312196467481484fb00761bf4071812f005630241d58c3e8057000401590370df6116c8cc8001077e15ec5ba8a05165e064c5b940398cce17ac37b91990ce6178c2c0864b1346100427f88550abd000e1c58075071a021c2a183f10ce6199c2f585e30c9646644d1840109fe4dd447a93690006199c2f5855b113a1bda001c0390006038c050855f08c61bf40978beb000200ac82590370f5a1e2c24681cc87e30684043c5f30bea0024390808701a24dac99d80b287df1bf437d89948717152c1c5438d8bd6178c328438b8bd6178c3e7865081ff0e345ff8bfb07162ff201dc03b0fbe03fa096c001077e23f46258b8f175206d462440e3825a038c604403b807600d45d7412f80020fbc1f88c5c825b04bc0968bfa807300e401b8bcc839b309c0e68c16980303c4387421f843e44f2049c0d701261e32474c8e917ad2f065e08c4502a2300261ac28f0de60c324e7c9cf111530ce0a391131d5d30c61628c9e939f4c144e78ce8984b0a347c78c25020126768b8899c985f18bc3b04c0ba26e1d824ffd13f181647ac4ff44fd8c5e13f2616c90f227d11de23e863108ee13f6905865089ef13f427b904c8c7f18fc7a24c2b80f644fa612c6ab25260ae2611c01b17b50a4680c82911fc52f7e3068e7097b7183430884492306194a249c49d17d104ae2f885f90bd2124a090c12b02412f561c2838305ae4bea480c6d91eed23ee5ea8e3c824304840978de08dcf1b9c7f0486fa07e0322423cf47070d207e042853302891686080916903850c7e2d08bdb02d6211a0a7c86f103e0c7c417814f18e1216e42d883902da05bc480888a90b7216c5ef88fa982b392460a8e2083eb0064008801703ea1b4a06cc6130c5e49ac06c918698431dcc41f84331019191631f86452421307e4008e82983b1dbc2968124983738846e281691a5130660af8d00982b05ac6e24c13816a4c940594c1194da39823b0c6530ec21942607c0c71b0d303630892b693bb1944329862d0b99047e091811f13ba3a2a605c9ff0b4a44fa603c06500d2464a602c0eb0e1d300e7288e2b02aa329a242d2c5082e38bc2424bf78d5a0b82536cca702ae38aa023c04714d92f6e5ed8de497eb09947fa40319eae00c21a1c2ff06852fce0fc8ffe97e3234477e4bed9c8e38f40af8d848ef707cc80b446788ce1dea42fd17110bd2f665ec8e2a845b08b40e04be98bd2))))) (q (q (q (q (ReplayFast.packedGroup 6 0x43f4836861313422a9c05d864b1e6e09fc2da85cd065201ac08983d6800b156c2aa862f0ab210bc00286a31f5e040c097c0010c263dfc1b1812f004200642144103a26e1b3429c86ff02060fbc208817b0c5627cc5af857703d100162aa855b0ab20014090caa707390016000833107b605f4748842f0c5e0fcc30989a11efe0cec10e864b1e6e3d843e38e7b103e1d942da811904ae20fc4cb843503260fe40908a6318d632d43d38fcf07ae00121f9c5390dfe040c1f7835d02f618ac5608b650e9e27ca1f7c17d134a4d44525410382062cfa1edc0010c5e1b5c049878d00ce019461743d784ae20fc05183d687b33cdc933927b022e20fc40683d7886a31a21d2d21f1f824d141ee806700da10041418652873b10bc3178faf20f60dec335834b21fa15ea1c6cd5b1a9e0b1468d436d80021b5c42442118ede477469440bb8c0e084405d867b0dca1fcc7f78f51091e12a457343339bce00ca0bdc17b091d0ca6194850f148e29447e78a3e86531fec3f990231fde123c51e87e71491084651b8a3507fa28e2019c543006614e4108832190fe0fbc1eb42ef92c6260c4b889551252263c30385791eb50bb63048607120d09664b189831f0225f2108c8c704b2102c2c8821113322dc44b28985131626444bf89570956104c30186210a4e1edc38187bd0e2624ac5538914842309642c882110df64d1a12cc8c7081609644cc8965130a26444bf84130956149c381880b063d09662c882112076157c31886fb065e0cac48b893721fa16ea108c6fb010f259c4c3898d07fa2602019c0330aa2021a054c6131e6a15748144087806612b404380a906620c6c194832d04221bf40008a05150e2c1c8148aa7108d08460008315268e2a2c50486db21fa40a4309820d070e157499341cf8c1a193a043c033015214e42a88557010e1bec073c179154e2e6c0c7868901ce42ec381880b21c62e5a0c7cb492102295a0bdd07f15e905e65cd86fd140a18dc597416793c218dc589410393be18dc58840878aae15440438103169a2dbc091c45b0f761cfc57a8aa714b5040e2a886ff16da2cc422d86070e0605343fe8bab20da17d2043c5510a4a1bfc04340e796822c4c51d84132142438a05dcb3f16860296340814c810f15445b68a071662116c04587bb0e6e1efc45c4071961229647af8b4a8067150c05485390abe18c40198613248a2a7c0388d9d010e4d1c19880a506362be2043c55f00020e140bf8e490f9e178c5f1847680e300042af8631248a09fc1378a9f0936184c29c86db020a07cc7bf926b00e202ec9388311062a039c0438b3302fa0fc205dd21f103e43f40d491b9062a02ec073c6fb029d02ee0438b8116ba2dbc5458a5b231205f4175835d0f761e141d7408791f216045cc40718002184c36d81f50c623dfc0f9906b0c320874225839d010e03ac26a40338a86157c2318cc1015214e40198d9d0692220c05d80710df6039c150810281cf039c5cd407191060d24292818f00e21fcc3fe80891fde1cd422d840515f502ee000863108c6183496c876f1806393c5f090c717a211dc05d848d0f3a1eac47d812305d9040e4548103164a2be45b08a7d13ea0db4190410381ce148472887b70f76417c815865f160e2bf44e586b50b15039e29087b70f6a1eec3c887372056197c5838af315c62bf44e58b830956022c21185770cfa1f8c470816502ce05ec0bc80e702064abc2464191851a0b820c7c50f0bea05d43058b2880e3063c0388335194501c622d87030ffa01c20c7c339178d01c67278e4b1946143c21a8b28806701c401989af06964b0a019c0a90a8601c40e782ef0666000436d855f0c6214e401991dd0136499c956834503fe194c8018267029d00ce2af853904b20c5414790fd13aa2e6c29080a50f6e1c0c0fc90d50ea6202c9518b9d069a00cc34786f1176e175c0c78191056608445ec88710d722812019c521014a1c0c019880b14be008c34783db176d0cce37d82ef8a8614942a181b18dfe06c212cc001051e1654188904d17d203fc88b41cf80021b6c2af86310c1a096423b92d90b6a17140e7924d069648e20e7c0010c1a165c89b86db0c6243f4147819f08961b4c42a8d9b087a177c34384d50566300c18688fb069a1ae40d886cf14aa28045428b2a83632cc45b68637140d01c636d85430abe02a429c921f1f82491c2bf8071069606ac0e781b10be602949038eb1074a27520e7d21f03560d2c37d833280e300042a1855f0db6487c7e0857f0c6202a487e911321ca1b4c42a85ff071a0bbc87e90e50abe18c429c852500e21d7c0528b2516d627d45268689150901c600083cf21fa4394889881f248e1b6c318863f07e601c40e7826d037e06b45c88bb70c423f6c7db8807063f0d8434741cf8a72053e5cd80a58a421c0c4058b9706ea073c871868916b101c600086db2226207c31f814500e2439429c8eb1173a02944028fc90a422e6a052c00101760a3c318846321c62e5c136857b04fa16ac1ec904d1076131408d814f091a1e743cc87ab0e3a02945e18825063d14963338b32871b00047e0921f20ea0e34329935723d63d2c2d284c511a90e3690f93670a490bbe2a190e5248e3f0490f85390cda194c070935723d617041778109071a3d2a336c543243e14e49b3852518660e3618a86fb0bea1fcc3fe8fef0e6a) (ReplayFast.packedGroup 6 0x426a04ec98304b2263c4a184ab0f6a1a5484d408f8ab610bc08286ff1306263c4a189330af21a0c05040879bce00ce0198005064100ce04385570065021e0438543000a027406c897f12ae150c4c2808f217e251206cc0050a86021c37d809d9332259c4ac898713023e0485f87bb268e251c815880f1a6e24b45538916810f001419080010006130c8a0809d0a86001429c8033118e021c1b080d912ca26144bf84ab1efa1c0c405868f0816264206cc001098645042a18033118e1bec043c9811332259c4c389471f021ed43b590cf126e43bc18a8503010d027600180050642150c7e080330a06063a038c5e90be2192a002c0050ab2000400184c3000a01c46ce809d22520d1c37692c2813b01c46ce80050ab6048c00140718002000c26180052286000404e80030986133c00280d901c61bcc826807081c70364261855b1fd6039c31784cf0a8648dc08280e314ce044a04ec001000a000c26184cf013a36740949129068e03643b741298006001404e8d9d0ab6048e267854301b2048c3b740d9800218bc36b80d925b2024c611809a8247000431786d7069226845538f3705460dfc3e381190191032e8ee81a0813b000400184c3000a02748a1855b1fd6130c07380ca8227000443887471f8214645054105800218bc826828f0de649448148105254617a432591ed0571039e31786a31eda25ec2d98faf211d032e000862f0ab6130c26785430dae0f6c07380711e0e19ac94f8fc10a323ac4071864b09fa032a071c62f0bd21b9c3d840cb9f8247b40658449047a038c10083d480e30004379807081cf0004317904d051e1bcc9289029020a436418980e724962fa2082c28f020a194c32588270c1a069c15c4105a3da032c7a540e790de0c4a065c0011f8214642248a0a813b379c002407186da032c3b740338a86231c2af4005800a367400185390a86133c019809d0c262a9c1c2817f0ef247744b780e702fe0e1471f86b902261bec9a3807081cf00043188bbf0f9e2f04049409d91060d243b7809b013a499c00d806700ca194c8988c0b0c6601ce1c2817f1c9100ce000903b118e102c2af8e2f0c62140c01986130f2a11dc466403391060d24108876f013e30ac04d4005800614e42a1812f006601cc2ab80e70aae0efc5b78b4d02460012039c5430a72157c0398179154e053a039c0010c621b6c1df853916de2e0422d87bb0f0a00143098aa7020a07cc92287f10bfa296c1378407083e05f41ae83b523a2068c11e8a8b062a0bac1d74005966600143058a088067000409780030986133c2a183bf0a721ac42059141118e38bc2af84630a0600cc0d8817d1d4e07a41c590ef062a01cc5a88b67158618847aa407386c205f4290926f0baa38ac7148e230f7604a43978507070e1cfc0b287a9047205cc03980c5185106c65998b790c060012097c0010006130c2a1812f1e8e231c37d817d03622a9c1c3902914d22464742412f8002000c2a186db0abe18c437d812f0362184c0f987f10bfa101c1da81a3175a0cc447c86ff029a2db2097c0010006130c37d85430abe102c8a085031c5e04bc019c61300661e547e083cc825f00040be8ea70a06130c8a0840b0d6218c423184cf0a861b6c29c8257025e0cd41ab81f90bd63272097c17d0662116c9378e2b1c5204bc0948507017e2f2212bc50303d33f040c7d1310d9504be3dd87030e7e1ff40b9850f06b22b32019caa7020a49c41c3929e800b2ccc5b78a0908b6104c045878e800714e401985590c5e15542ad8005000626144bf897309564c7c3da876b0f4604844a287dd218a24ac1d08956824318bc1ac8699021a13941e889910d46102c27f89948007001401985550ab618bc2ac85390006257c27d895d12b61ed4255876b0f46048449d87dd218a24741d08948824318bc1ac8699021a13941e889610d46102c27f89628007001401985550ab6156429c8de702f6048409780031f520d340c78aa70dfe25f44aa82a51251063e37f81668007000c3ee818e800705ec0c78aa7000609644c7891312aa4c4c3db418f8dfe0bba090c121025f1bfc4c14121885e05ec208862f02421a8c89b8faf06ce04bc37f86cd04b2244c30289888243048432b862b01461bfc4be8767131d05ee37f897082e3407c4864167922621844aa40038cf6059c33d8003127e253480f890a800719ec84e87d10005059e4b4893d0f9a252a002c0330ab615542ac8539000a059c5928b1f1626123c3dd873f02fa05ec51887dd06322aaa0b3c001006600146f385550ab6156436b853902fa059c0a383f101b2220c1a48e2082cf059c7d78aa704ad059e217817d0c5e05c43519137025e0e940b38b41149a2d844fa84110c56028c2bb81e904e20f645fc416782fa4d440b3817b134d05c6217924f0c5e1b5c0b88b5116822d9c5618a4d0c460f440d7824b260201d6330807482e300040be848f26a21eec39f817113ca184c7bf87c70b76207c5338e1e8227063c5b540bb82da37e2002c0330ab615542ac8333000a14e40898147020602ec1a441138a72044c05dcaa70175044e0898faf04af1a8c1ce41138a7202ee37f8b23162205ec51740058aaa156c2ac8005028e0cc436b817d01763ea4081834706922684553821d06fe0a343b684c50571040e0be83311c4102ee0a3862f0a720f6c74883470692)) (q (ReplayFast.packedGroup 6 0x113424b88c08c0b07bc13c86331989125e30288b286f32304463863f0c89072e1bd81ca85930c7416441918d42064216dc6a706f218820e5c1cb092e0b6a330c87d109a06bc45d465f808623ac80a844d0c89195e23281691c1117162e288e68cab14ec7ae463f8dba1bec31f464591e61bf447f4191808200fc0c8463f91ee1bfc47f454d8c661532310c29510411866051836f0719182e6fd84651a2d18161e888ea8c07185c95b45918b2244cc41445fd80860104316922a8b2317f42c845ff808600f401f86d48bfb015402980430026004401e803f202a208c2ac881d0302156c2aa881b028a0f4436a429b81ee0a6c0a145f58df623e22f9c86906620c6c58345bd8b7a4a122f5c2e905ce00122f1c6ff13d5175e149808e8bab250429d893a84eb09d42ea86ed12ad175618e832b0dda24ba2c5c1ef04f242cc8848ffe85ef19044324005800a0bdc5434005800a29ec2aa8fd6800b001453c86dd011a156454440058dba17540028a6b063a175c3be870322aa10544d642f389560a2c1b2858b0dc20bca2ebc00514d60bd48428a0d0fba2992002c2f7000a17560468a88800b4094499817d05ee2a1c29f842f0ab229940028a7885ef0bdc53945a38aca1432116c82f109e1faa060c22d0181161e14a836689e7161c279908288ff03c483944018b4611fc2c641838802060c2d48ba48123057404891f683eb184c0fa45d193ae38022e7c3591575171645788bd1f9e233a2e0c4a7230d165e3b982ff24c113de34c84f688630e1c2ae8266855b3c4c95a8f148333024c1568dd3093e40ec81c869f0d7e105c0cc85750a8a157a0ccc2ad1ba640e433486bf01aa06643828137229d105e30884170c622044108843122d5066615680d50ae5024e24f82ad0c5e4c5c0cc903b0126165a0ccc69b0c5e4c5c15686110332035c2b942ad9bce127c2a58c0d0c2249fc2e082ad0abd170624f854b0a2a303424a861124fe1d5c0cc869f0abd16ee4a2899912fe25cc1b8899089c3232c455885309c2254a2d5c05500a60602001c0030ae9087e06b821e8b2f14542ba45918df620b22c5c6991061161e0c68f2a8b0312ac12384150f661d620ccceab0ad60664325457f90f20fca25ac5650ac212d2244c18d0231102e25683ae8487090c244410591b20c3a066c0cd22662c7a066c6fb1642041456d86dd0afe1f742aa8aa1162e0a2c06685d0820b1bec590862f085e2a8437f8b1d0d36156c364855515d22c345148b17163215dc300840f13a2184c082858114e2145485685b50b0e102c58d4581a4e208f425885188aff2b6c58f857f163228a430085770df62c842ad8555161a3d6c58b457f963e1bec37f8b2115d22c72040d03f010202d2019c7e9125a246c89a831d0afe2484492862f0caa248c84e891d093e452c2da86ff0ab624a448f80331f9e249a2bfc7e92255098e131817e8af71e6c2bd8395072e39e22bdc79b2215158e33784d28a9b2fa41334525904e0a0a060c71b018114863f089588a1b158426a45078df624da27fc613020913f69b382b489f727044df89b70fa226e227bc663219d13d655382a319de3b42040c081013913562a684b4899f32940b58c84898f158c55344c582fa0c6c71044c380ca078499e44b58ac6000a0a5c695029511a61ba846889531bec5cc42619f0a098412d400180022402247c00109ed12360008bf483eb00040fa44858002376a049c001012511de000863e88e3000439444618002191222dc001090904ae000812a889f0004443444980022ef21afc00106bd110e0008862887f000458742d380020b4a21ec001144d10d60008f72842f000410b44318002219a214c00113f5108e00089c6883f00044d544058002449a1fec00125cd0fce00091e087e3000493543ef800221ca1efc00125590af600082bc87b7000440a425b8002096a1ecc0010f250f5e00084b487ab0004230420d800208321e6c001088508fe000823e8767000458243af800214321d2c001076502b600080ac840b0004102439d80021e321c5c00126a50d9e00087e486c70004905435780024cca171c00105c50cce00086d2865300047fa431980024ba2177c00124210b6e00092cc85a3000434642a580024a22151c00124690a7e0008fec850b00047dd425f8002097a12cc001098d095e0008788847b000482642118002474a0f4c00108e106c60008f968343000421f418f8002455a0c6c0011d8d05e600090c082e300042274167800244a20a7c00122810136000804c825f000416d41298002200a091c0010fdd048600084f482270004754410580023dfa073c0010fd903660008430813b00042fe408f800219e2001c54b0005021e48b9093126d00ce3089152800b462483f8318800700cc2ac80030066001404780870a8614e42ad809d130a25fc4ab8973095646243da876b0f4604841d089450fba24aa04ec4c30a8614e404e897712ba0f7c4a6409d8ab63fac31786d7013a1a8c7d491371eda3a4c2d9834d22620a14168818d1f320a7c4d083731106039c33d868b0b9e0362073c167130502762ad86ff05de1f7404e40d9928205c44a7409d813a25c2047c0870006130c26785430066001429c855b1fd610bc073808f130a25fc4ca8973128a264425580d9263d023e2ad8feb085e039c04780e38dfe25f206cc7b50d16) (ReplayFast.packedGroup 6 0x4ec730886d02b6394c02480c50315074602e813b1cc204cc6e8806b09b613743cb8e5c818b01a40eb81d51c7603147184049809247e20c5c11b00ba04cc6e88d8d195200d4072810f0e5600dc09d8e6110da009416e83f723760fd41f58e631cb6397c72e84752235031610e818b24f64b543bb4089819e467a01ac03501fa022402e80cf057e47cc0c0813310da374416282c31c6a396412e8762806b03f4044805d0ad6397c01a83ed1c7500d607e80891a6a03140ad8e5300ba036c92d811b026604ec436899f1cc20fd435c803503a2075471a8e3104a208749674035806a009c81b43ed811203f41d4886c8793083422642b1a5ea054c0af8e8e8497075473681d703a239f41f68e74836319ac15881b08367394c654815b1b1901d6125810d07a201d2052c3c90ae9024e899897f036626044a6831d01c62ba42aa809312f225dc05280cc896f12f401141b3a26606ca25ac571079112ce13c81ef25bd12761988bb0892f4d64849446d8912420c39084be853b12cc14e808e859f49ec92d42cd83e646e491c84c30351073e2e181ce840f379c8998555040e125c23684ab0fba0b3454d89570a7a148c3dd873f07610b3637f82078ab611b426d87dd0c722a645838af715d61a6429d84ab263e1ed43b587a3021a13941e782070d463ea42d9834d035a0b3c166865b073e427224bc6ff15f111b62368559092744cc579446d8ab22d1a235d0c7210613c4269412f843604ba22ece592022388a22dc1a10e1d09de31d827683b7076c08042359f0e1c8c11a4179852a05e4170818700a5113614688ec88971ab420243c1814618941e887e708d611b42da84870bba423432943b7a40e4aec1a5422f889a16fc316861309fe1fc48a983b7094a0f720d5c1ab078107c6319828f240e07e436d861309fe09e4859822f03e2010c0299109011e1fd4133441b829a1d8215ec5f10bd2034c094429ba1720f5488840a9a4e248ec36b8613007a0bbc05482bc801f003c14d440d801e175a201c00f0b45000e007800287af003c25a40a9801e02a21e4c00f09a90f1e007850c8787003c24943bb801e28b20fbc00f03ed0de6007896a81f7003c07d4333801e24c216dc00f0a510b4600788b0822b003c08a42bb801e1c5a149c00f0e190a16007840283cb003c38241e1801e1a5a0ecc00f0791072e00783328057003c0154191801e12720c4c00f05a1053600786288207003c1494097801e472a041c00f0c3901be00785de80b3003c2ca4057801e14aa02ac00f200d014e00783ba809b003c2b74043801e112a011c00f00450106007806e807b127c01e833b0c5e431430886d70ca2192c0f2804101b60a0c580837b21b2095c7d4920504d607641364041808200f419d914d051e003c31786110c96103432881e50dae0e2c04980431f5215842e6845d08aa163c266823a80871b5c2a584550de60132020c00f229a000a01ec00f051e184431786d7007e00f435283d7075e12dc25c82ef028900fe3179316807b0664007828f257e18bc8628611007a44049388311031249ec27e85fb0b7a0ad40f08283093a45748f6864a807b00f400786d70c5e184434282ef0de60af201ec62f0f62435c78386691f521b5c041902922d6459c147861108b6003c27e83c707c60adc1e1889e8027017409282ff10b5003e0298573001d004605682b6801f0aec00781030b22015402980430026004401e805700b200fc8058611093e22dc0a188130aa2151420d88c5256e0ecc5dc885d050a028c31688ef07a205f46a1403f8b220de408188a50a82003c0208013002200f40a188130aa622dc04b907110ba028c01f82ff066205f469e403f807a00fc0a64097820600f42c8800f10260de44528541007e025c0a6c52d1115025e0818591001e204c009801102860de44528541007a00fc0c882ff10860ce42969260801f040c2c88053002200f401f814d057603240e58097114a0644421808b001d072e01e803f02060aec0a68889033223dc17489968323040c3028386829b0534081863f06f105360e582950b22015402980130322042c0a683110ef61dba0a6c1cb03220a540818379062a0aec43a868306ce235c0cc814d11490aee37d83788397072c08183790dba00f401f80c9070a18141a441cb82060de40e582bb11221be444c42bb8b2200f401f83251835072e0c8859100aa004c085876f03324682081c1cb002216440098555028a156c2ac901506f21b7402a805302060aec0c085ff02fa1bfc24b84e10b3617140498191012e042c59a4103839600442c880130aaa05141bc86dd00aa014c30281810692040a15dc5550ab6156480a82ba839715542ad8559202a0b6c0e582bb80a6164402a81810022004c0a2803f02fa125c33084c5057621ea262c011002605142ff803d07a2214c0518d22892f010470d4379a26616440098011007a00fc1bc88950b56050c2ff80c9098a0d24302837f070a17f42ac849686f30154029818122661644020803d06f2204c0be8553116615442aa88c111fe1a4439e862710b23d543334379807a00fc2ff83790ee644cc32f85990c4214542848645092f23042ad84968c4344cc2c885750eae126445086210a7a19142aa88d28ccf41c44424379a26616440be803f008615846df8fad118215641bc46638c5e0272310c043118e))) (q (q (ReplayFast.packedGroup 6 0x1640378eaf0c5e0364323881882b70fdc65c414f834e0ad2098c28f08160a3c15a815b051e053c188813124463abc1c3855d0db645447b282670e4a05320adc6db0419053e098814d051e1c942f885e9056a078c32640df851e037c3928b00826304c40fc828f03e641dc15a8137029e2062098c28f0db63abc188815b0262058c1c386ad063242d483b81790e46238c0c792dd24ea39c20b1c28f02622fdc0ad83871d5d04c6098907682b70a3c18880690db60ad40ad86332446099c323818f05de14cc7e087f682b7481c14783111d5e1b6c12881871eca49d435481a7034207c2083c107099a0aea0a7c0df2279042e290835b044903f61999244805700ac0a740f781ee1ae435a8ce681ef338c35b8cfa801f04cc647800f073e3242007c0fd02b604cc6478c85026e01a40b1800f01ee0bfc08540f7828e2a041a44051857208ec18180f70c1e0eba007cc8f04060874111805119120ae4447928103aa0a3407b800f075e01f47bd8ebd18ce324c6458241030a43e41608f2682c704cc6478c8502c626a408541638266323c6428163067e130a0b1c3430215056e07e8133191e04dc63b8c8500c601a415082a705523244644821d050648a41a1834b22da1f14319860f04da4814152921e81fb04cc07e8c8c82170e5464940fd82660ea464740efa0b643cc12a861306ad025e0fd83db04be09a2018c0970062060406e889723e6496c487865317d2106430a85cc812f100c04b40c381861bec37f874b14b1030e06186fd14ae028c5a440c394b6028c5a64097a4b6060444b91f3012e00c406180ef01fa03745f48653121e456c1cf83a9097a0d2c96f92450c5a47b410481d081fb03f42018ccb18fa21b4672815f17ca26a41cb8cda81fb0374487856522b603f40858db1086e0742085c86d02b605745f28ee113520e5c77e40fd9e0605746d640efa266042c077932f01fa030c018818124b603744879319038203744878177045212740b185390a7e14f48ad8b3282c7058c3978fef2176462413186ff169a155c5ae42639696155c5ad422981ba243c13183a90806456c1148e4684c7100c8ad8e3b045314fc29e89d483830d045cc8b6e827b0e0c80d83848187100c96a855b0ab215542b484030062060406e889723e6025c92d80c309b212fc7f5813d028e487c86582291f5e483c617413d898a21b48618a6714c614fc076c3ed1c75030e2ac85550ad2100c0c080dd019e225c8f9809724b64cbc8ce810b003e111c1fe834b135e393c651813d1ca500c66f38181019e225c8f9809724b6151c1f3932f021603b4077801d0062030c22483a50d3a0714899886b04ee0e1a018c01d20920e0c018826303823af40e282690d3a17e4047426384c63922018c6ed0062229a25ec4bd1dc50f9e2b4912f07cd09de1a3834b03e6033c42f827704ce26a42af85ef263113962b486c489c317844e944d5880615a44f444c5868e1bb40d943ed99520fb46c644c3828e15241a344bd999a05746d244b993d2051a25acd0518da05746b144ad828e154c902401180221b121b8c6d70cc508d68ea86c4811b023424e41e58ad213620e8c5f51741015602a903880c3184c553823480ab1b2c2e485cb0b7e231c2c685c3225e03a40cc85650d421a6c875855f097e134409b83b52262015492d85370042480c0678e6f009e0714246805b01ca2854511836100c1065e7878e0702de358a01bc037106504f621b8e511c9a371401d8d2881d340e435085150a7212fc6e985cb032e053409b88c701d204f42e481990b8627e41da903b090a079429c88190af60bf4264419783ca1b0c6e990390d42170c0cc85150a7227e489880210dd6065c46384bf01d21a1c6f392d508ea05dc09b87090302033c2a68c2d070e07441b884ad108210dc9278cdb0752333a0e8c38701d21bec0e8854114662ab430c8b1483a31f5c019894703a225d20f2c5390a2a40e425f8dd325aa192423a80db026e0792256cad7156e1cf4510437186e20332241d2f71c1911e66378c9302d232c21b8cb1316662aac51883711659020e041823c88eb145400144738366479c157444f8a9e24540cc86ff1225105e20b849088870d2401e834a8883110c2208506889b12ac31a4443a26624d2220d133126a379c37f8004887f16cc91985ae87fb184c5df89a10abd0fde64c816918ea488c654400d82ee00343b943ef9972491c71643eb9c760ea4723435f8d4242fc1af8440825302cc3188128858f181c209865485870b0c16343418df62e6a158c2b117cd00c61a0803087b32f1409243af82920ff2068c48301a10d7e09c835e87571304221429d8db60a72003c067000d0d8e2b684b4867317ec4ff43238c0216220e7c1cf1815011e2b1804681a303441f74219889e086216ec61108ad0b1e49c89450646240a161c2c3064a4d02161c9b306722a6a15ec2c7057a36841628d7a857b0b0c1608d7481cb20ac072425ba02e10fa0f4c66f0cee19a425683d905bd06ce6078e52818f06cc0638473181d0746051838c8323152c1e58f950c2e45840c841118222045c25c80f3075d062e3068363097501260248bef02e101260248b451c8e0eac716410f88f2096c15e81e881cb3b5c4158e0f058a3bf2062c4bf0d89012602e80cf0302046c02e81331ba23634654803501ca0744087872d0f02) (ReplayFast.packedGroup 6 0x6168b3888e82e72fa403c8fc6824304845eb414f8b2e222a090c157170902360a48bee806f33fc0a98d2280471b6c88480b31f4e40fc222805d00c606c41894003a266231c01b8003058615642ab83d70aa2070429f8211011a05dc5c980230f761cfc0618173069a0482061d133018504868998557006e0f5c00185510ab2231c0e0853f042235ac1ca8d5c817f14fc84040519f0a43a42ba4037a26606142b4856b00060b0c2ac855707ae154426d88c7154e089412e80370242051c90f9201112e47cc028814f006208040d2932f0236358c78a8ef71e2e3afc51580bf0d720fd40ea90cc829f2a9c319828f20ee053c09b8379039d0146899814723e6225c0fc921f154e18cc83a834b14ea09b41bc8137227601443ba913726cd048689983d70aae06142a88559000615a4463822504ba15ac55382c317de267c7308d351cbe0afc1a482fb0242397472384650d721bec5a542bfa266394c1008883051e07e4188425da40a0122112c53f05e106168998003058615642ab83d70aa2231c112853f011a012428482f2811b44cc112853f11161dcc83a8147002a498419b808c805f01243b94003a266156446385510382155c1eb817d00060d8437e8b49030a18cc0178ad30d26427c4de8809100a196482f8fc91ec62cbc99f82c122963e7c50283bf0b6a4a445ba4185a2661bf45a4841506c2030c52b81730e7a1ce432e87b2805f44cc35680030dfa1564463836102fa15440e082c307ae18cc0178aa7140a0cb49a88b2f05824c5c8a5840706f209f42888575026e06140a3834917c2048c0d9402fa26615ac24f820b1c5a3a7c1bb8146800744cc2ac82c300062b5c356802f06a60d74585818514b500be899855900062b5c35688c70aa20b0c12e91330ab2000c56b86ad0aae231c2a881c105861424017425da2662e043198185028e4d1c15f82cb051a0b8467081b704a209741d6856b112e1d82165d133268e0d1c54582eb1c790afe8998f8f068e39220c2c29506ee0b7a017d133169a05f40618a5b02e61cec29a90ab079e2972001d1330aae15645a688c7170205f42a881c107ae0afc1ac82e905960c0c01780030ad62a9c061838721d2356a001d13300063a3424f853d03a100be2ab856909ce13ac2b384ed1c3e00bc11e8184860744cc2ac88c706b22e04174817d0aa20704504832d26a22ccc18185691c3e3a1483a8e82860744cc24f83d7060615d2186d20117c90c0e8998611093e0f5c83c826b0e12036c24a8eaa85e7488c9028574858744cc2ac83d709de0b0c1ea872102922fbc179853d226642fc2fb871103a10bce89982c309de1c8485f85590aa20702178d13303810b0e89984ef07ae41e2103d133040e03a44e086ff1385081e8998207138a1bec4e14207920615548998207133626ec2ad83d70ab226dc10889b9014618ac69a861b243e0f3c1e8920f137d081e4dd820706f615643648fa90ab613ea103d133058626cc4e186ff138215540cc89bb136a081c16342ef8bd61aea160c6330c224cfc24f93172672115c13e9258857744241334185a2663e4c0c28818855344cc5ca42a78d3a47ec1dc823c831b063492e42a588ce0bc2130c44f120d043e0878260854325d44c983d11301081e1a98a1106b2081c546429d86b20a0e1b088ac84ef49ec2bd4263a20a11c212fd00d16e90956192836903da14fc70c40bb8176375c69d816f1d09090e36286cb1f9627e2120c32d064e110204bc43d1f0a025c11b422fa17e0e0a114c5b50ac21b2a112c3411731088e2c683e3094a194a10ec7c91f564552108cfa7009107fe29f8fa3231107c67d38d3f05fe34f20cdc3d101463592098c6990d9a0bcc36f8130830f2b5437d8ad2830b26a42bd41799faa0f820b1c9c3069e0a2c2ac855513da27944fa84ab048504c61458365095617648aa84ab25d5044e7f591310b5902ee41b8169017503be1ea823a81bf479c876801920fa084206ec6330c9e486c5ef84e081af13a422540978c66025a047c0d7011e2b3206bc0d70ab22ae2021c0d7157215640218acc81af035c8998aca81af023c56684db0dfe2b240cc836b0ab61554552834d15662afc7c087b70eba14d406b8a950d92286c73392f302ea0f441178ac681af0c74163408f8dfa2b2446380e903322ae4552808f157e12ac7be870310161b0c18f8ac6811f2a0437d8aca8087231c37c8ac8804714fc85d40159032005402b914d08e9005683b80dd0996035c83b80dd02720a3c39286db099a005400c84611e92144c06f8040802b037483b84c120ee0374147805701ae0054392808f1d5e03bc8a6836d056a066c26691cf22d611540e888c3062d005614780570e4a023c75786db022603ac0118015084a014c021836d0abd005614780570e4a023c36d84cd027211dc7a480df0dd2005206fc28109f9023e14786db022603ac2fd81ff03fa2c04038802300ce12c4083808f0b4a0f8c2a9911281af037483b828f0e4a453436d830d06222c0406b8445015a1bcc19040dd814a015e147813100ae0374320864701be0c44000805881bb15ac40c406f8db633bc06983290251016624c855e80af155402b805920ee03ac3798c3280b330d402bc28f007a159c36d808f00ae016403784b102f20dc40c78bdb02c60374135856509b105e6237851882c71b6c147829d011e)) (q (ReplayFast.packedGroup 6 0x34d2007c075001e15ea048c53f154501d61b5800f0ad6194c7d481c713421564875855b21d23c1c01685550446284403a819b0dfe029c0868df1075237e203ac55b0ab23ea48748f07005a0dac007856b0ca6071c31784030aaa268498b833d019a016c048807509260ee4138816281231bfc29d8b4e801f3ea42ac855b0dae04c413b81af06d618bc2018555112e0f8c2b590eb1ec209bc007833d00ea1bfc5788abb063e2d52007ca111ec23cdc0cd86ff24b6046c09b927b028e070427382bd0c26267c72488a3071a04343ad838b0122003a0d7c6a71e0d04c62aa84030c5e478c1b582771f5215642ad8131035e285c50a8a1d14320d0450f87d11f9e14ec2da914b142506be13b83590ab615647d4836b0c5e478c201855502623cdc1938eb1218e117401941319ec23cdc1378075039207b41b4821d0262028c1238d6b0eb21b8c98d413186d204c459b8203048a1b8c76b413186d204c40868b3f167a06bc0da421d84de08745588255127908761b481ed0146091c6b587590dc63ce417a41c992a607245488a93151e2a643e8853b1f9e1c1c54641c986de06bc73a8d4f02d2028c0da8aea80eb07244a9840707ce01d424941c983da0da40e483f5067e16041fb41c983920bec17c83e083930da40e4810d036a06bc261821d068d0c9e0a380c8863f0c74122427783ba3c1a0ddc4ab037505b6773816d1aad0776379802c82230bfc00a8e6e80e32fa47f38070805b19ac0ee802d02220c4c0f985f10bd2099e1678eaa82231a9c01681dd0cd60c4c0f9855b01c6032413b811083930c94193831f00ea0f3a053ca1f159e2b0455a82070af21824207402d8d4e1a6c05381dd0d4a3ac42aa866b0ab6038c35192511f8207241f2819b0dfe15540ee855b0d4e1a6c0e083590059070650f8943158202fc55a402d8dfe100c2aa80a70d360394086802d1bf200f42f5419b887a066c0e083248337099c1a0840b03360cfa133c2e9265507762ad86a30cd618e40fc90d30aaa077403e8f911dd2019492888c883bb155492881dc8483145c1bc41dd83f218e4351875f04da07744644233811608420e0c3271fca0c7a0dacde904663b5435c8ec4814f029c34d86a50dae06d41bd84f5038106d637981b484072cdc0d78aae836b029c353869b0d4a19ac2ad820301c606d40e0c5e3038106d62ad86a70d461a6c352866b0dae07cc81490530626064c6ad862f0c2613fc2aa8403103e39ec77e80eb0f8e3be42159317093e0e2c77d8cdb11a206d2101c35d06b2285a071c5091f4e0c4a053c6a70d461a6c35280a7040600f40668241067a099c071836484cf2e3417d86ff16a9080e353869b0d4a080c120cabb0dfe0fd2101c6a50d361a9c101824103260d64133433d87da1bfc5204267844a1bcc77840a784ce1a9c101837b014e1a94066866b257e0c5434d84030aaa0cf404583ef0c6e0d2a1f7c5410dfe173c679433d86ca25f419e897684cf19ac95f8203088506e6319861303de2a9c23884b2834b1b643198613054607bc13c8aa709ea10942138cef04ce06941c181b9081908061f78ae50df6080203ac1af0c4a01d21f7c201066a1bfc57043358ab203341008ae915be1a04300855b0aaa03a456c8add263e1c0c3fe86e506622522027c04f002909764c3824384860974254833513ee231c1df851d0526157a1dfc8c700b202921b1c04909f60172191d0c700b9090e178851504ba0cc41b1819901d21b0c36589f7164e2da481c912f0b6a170c30386a116c62b14340850f06461fec3e5905f0b3e090c2638a4e866b080c12e817d09520f1c0cc80e9066a0fba1b1c20303320cd4101819921da2c9c4638b5301d2097419785150d9616d42e1903916c61a84340850f158a43ac3fd810d20be3264647800f25220d8c1d4925b077e1c52156c20907460ab2288ce170b72384a286c62f01f914260fc903e8a0f154c8e28f9107f513f61ea888a89f70f543b944b787060ecc1c3440d8db212dc20641e18a5e078212fd13304bd03be89980ee82c744cc0b14187a266061a23ad13308e9110e899844289e344cc44041d1a26607421dbd133076d09d6899827489df44cc2dd44eba266299a274d1332059139e89985f289c344cc5cb4321a2660c8226dd133135d131689986ec898744cc46d44bda266237224ed13311bd1256899889288cf44cc4414461a26621da22dd133253d115e89989a8847744cc11d41d3a266074a105d13304151156899870a889f44cc97c4449a2664a8a21ed133249d10668998b78869344cc1a4440ba2662b42203d13315350fde8998ac287eb44cc55e43eda266290a1f3d13315d90f868998b3a87b744cc4ca43d7a26628121e7d13316910ee68998b58875f44cc58343ada26626121d2d13312290db6899894486cb44cc4bf435ba26626421abd13312e50d3e8998964869744cc5a84347a2662d9a1a1d13313310d068998a20867f44cc55b4337a2662b5a193d13316f50c968998ad2863f44cc52b4317a2662e02181d13314b50bee8998b5685d744cc5ae42dfa2662c2a165d13316fd0b0e8998b4c857f44cc504425da2662dba112d133069508468998aaa840344cc57141c1a26627b20d8d133068d05be157845b024902667028f0b02de358204ac6d9086a0a8c04c4079a2660254110807911250696332810f17a9) (ReplayFast.packedGroup 6 0xa640804175889e1bc2085c6890d2200b207bc14922be03ac05286470c820362029c28f0569010e1ca8399001e0d4c1b0835d06b2010c0b1811b030a0c0c0d7800f0db613d40ba81bf059607e431983170642014c18c8141021610d492382eb0c1a074420c808b0cfa16dc2a9819b1dd20f4435e81b719be14048b780f680a71b6c00784f5240e08940ba81bf059607e431982f1243e06ac1d9914b04ae014c2da819b08963f3c17541ab801e0bc4190935103a1061636d800f0dfe29640df84f5240e2df40ba8321044a061417881ab041a00b20d5c53f0c12003c31986ff0d9a07fc9a881e70d0207445a58f9d16ed06160fc86ff021610d430681d104be1504797934f0a1d046e0c386ff066d010e1cb839906ba0d841a9800f118e03a40cc81b50086046c0c2817f060600cc5228a3314a60a54303868103fe0d9c12e4185a07613d4923835f044a481c0c280450402273453781ab15fd010e81d835906c224644a38337155a13d43198607009e022c797820f0e661cdc2ee87910ffe10ec28784870c3e010a0dad03b06c2003c0da829d1232114c0fc84f5092906d6463800f036a05fc14a805f08b506d608d800f06a60d841ae8359035e40ec07484f521aa0d24027835f14de2bfc24b82291ca506be16f830321aa0cda0d6cc2503b6421a0cdcb9305520b0a068c0d1049d063628882ab087210cc64b41798466081a0bac04f057d058e2c282df0dfa0eba09ece712169033e09b813b0806134a060c14917c101b624c863100da119c06080a50a2e144c07e40c180da119c30987f10c621264922849b03020a1409b84031fe2011415b84c480db100c0b184990c6215a403681730e1203542b18047808e0e72036c4990aa6051c0368163112e155c02285690c6212440d98137218e496c0c08bbf17d2194c0e780cf068a23340bc85a90f5e27e409e8ff705ca030472441638aa6051c24c847525860c820a5c53d03a101b62a98147093218c4036806500d247cc07e80a508ea119c1908be104b61114265876e82630b3c00a412d84f60de40a685130149042e1c98328821319242e585c90b86066481d851508ea44bc06d8b0104d611dc1da905c815f49d42e3841a809f013c2aa86fb015e231c4f780e90aa6150c361851513c6280c4d889e907a21b1486386a11c2a0434103404f809e1bec48b804f0216004408486fb04ba27bc25585230f761c0c39f87fd0762143c37f820702ea281c08dc6a12079042e29f86fb0485042602788c7015f1bfc37d8a0681530d2411e8224809f02a4007834d009e00446f380af0dfe276416389c8815f379c2ad80a9009e01ac37f89d913be269429d9081122502a66f3842b009e00443178559262e025c48481750d021bfc01681ff04c1025e2a58f3d07960b0410f9338809f155437f8de713e50046198801106420cac04b83310882004419781dd0dfe18bc054891280230cc418e832b012e11041b986db062a013c3508010809f0cc418e832b012e11041b9832f062a1bec05789172092013c82940af8656025c198844103ba0c542728014809f013c190409786620112003c0070d81024e146870921721c2424e405f851e1b6c85f842d0d420eac0c685c300be0b82022c1090ab6042404b8559012602bc1ed804506ae042c2aa83ac82171054007834d095645541d087b500661dac1be836d05161d32084c321012f06640578097017f379c1a14097815e0d3c02286ef118e024c05f835720721a8434e84ef06b600cc2bc8096817f02bc1a788c7017e154c1d640bf812601141aa80af082612ac81c80e90d3a149c5c3835a815f02bc6f380be815f046c37d810908c602fc0578045063a231c81c80e90b261a1c350869d131a251c085899305421a0428a828b0ba6188c36587cb0b39046e37d80bf008a0c7422081b10d06379c81c88c7033203a4350809312ce251c84e82e7130e150c77b4109817e02bc02290391bce1a8434e86fb12ea251c4c980d3059200ca05fc6ff017d034e24c8aa6817f0c8405780bf03de011436b800f0ab218e43ee834d0126250c2e082790546156c66488570aaa06b42268982817f0c842ac8093008a0c7401981ed06a2156c2aa86ff12e206ec4c140af815e1bfc022831d0ab2024c6f3891303d615544c184ab0ab636ec4b840af808a0c7419086fb2072066407489170d420bb40f5810b128e0a2c28a90210d961a042e1898c812f1044313835521ba20247a983a5154e45dc24385b50b7e052c1ad4045874e025c02280af078e034c04980bf12b21b5c007869b0aaa03a40cc8ae9129e051c2bf8773066a254444e86811c760e8c84e40d3918e025a05fc6fb074d02be02280970ad6029e2b48054808b0e9c2ad8044812f255437f83a680ff24341d2853b04c100b64be802d077201fc520855b0aaa2ce405f8b4e80ff003c1a683b900d60df45788abb0516429c2aa8b4e805b00b45ad406b86f6003a016c6fb0771003e08d800f0faa19a43ee84031f52156c36b84d1005a01ac4ce80a701a602bc611809680d7003c3ee86391f52156c033806d00fe2142016c11b001e1f543ee8403097e156436b846d005a155413e810900d612940c080a4821313d41bc8137021204b426481471829046e289800f0ace0904053c00f0c7248dc7d48651185e194c0ef8264801f06bc0074075944a)))) (q (q (q (ReplayFast.packedGroup 6 0x34fc02581271d3a092c05c903680c3158444580e908f2003c2b0856709da222c116843703a23034248855e800300040cb81f300c2025c2018003000a025444b85690062036c875813700de01e4050806b0ab6184c1b88e7301fa0534073810b09ba0cf401680a30dfe0f820a6cd5d1a06057c69384571ab1042e6d78f051c8a057c22b8ef481fb38046bb815f1b86115c6fb40e79c823c046d5845702be3bca050c079012a15ac0008aa7070d02061e6808080f301840cb8001000a025c04a8031026e100c0f980a106160c5403c804317e102860cb8061012a00c409b84030ad23fc204bc061012a065c018813700c647cc44b8001000a07cc20180030ad6025c5f6886d04562a9c487837107fa0e1c1dd40978006100c1fe819d0a62076204ac1970002001403081f30db6100c001809701c2028474680e701760bfc60f816102be32b440b807711c639bc2aa853300c602541c340e782e21f4c73780eb00c6039a070c99702e22f3a050c403014239bc075806301c2039e28390e481c302ec17f880102b21742050c6db17162f2c0b880bb102e0bfc0a88800812f46747588bca810340249a1855e80c30c840cb80010db618bc035855b0ab21554309808100660014220806101462e9c5d1809706da0f6c1d683650cfe028204bc441038e1bfc4a18983005a12ac0d7406182f60d5a000c42f06420004073842f030900062178001064100de48783fa800300040cb8031026615a404b8565026e018c8f988970ad60a5425781e5097e0764170912109fe4c6431682ff01c20182000c403000200dc24f808e8163053c6a481511a190146028815302b235e2028cc1903e100de000809706ee039c21780c3069a065c0e8803722be0f644f380e0806f01440588d35006e46742668139180e0534610405187b2467460980fc8003025c1bb80e7085e030c0cb80a500a2129c24f80011a6a00dc8ce83fb12da03f60068d228003184c0f982ff0002279c17b40e783e6108c2018557085e07cc36d8613083e07d43188257093211ec08588970ad203f424d813702660fc40738177064206460a582f082ef39841908e5d10da1ae46e884dd0059042e3098499177e064405240e7828a3dbc07584d2812f039c11c81c103e644e418a8295062610bc0cb80970336038c061810b008608e4001819b01860a54071817d1a7e225c8f985690a36356c2d08d69020245a40de86b91aca2df41e8802c82170dd420180031ad6042c39e817702ae054c6378d0722be02943ab89e681cf1b6c0e484f501cd025e36d84f5052a07cc1898097084649420e4c42f0392128c18141c98db613d20e0c42f0641068e0f484d2832f068c19d8197112e47cc0d8856b033906c692d813720ed067630989dc832f0cec00a412988c6030a037c6130db604a40378aa68323144c28b833281cf1bec27040e1811e150c2ba80d504d627a2047c5510a8612bc28985150a2e039c04780e101fa0ccc32992130c5a17c420081e30b9a47b488a819d077a135a073c5690a2e144c2a986d901ce145c28983fb0bde03f2073c53301fa184c15183330ca617c47d382d081c315a42aa808f0442089c2bd87c308ae415c0759086811f145c28984af07f62c0c21385ef121e03f493c40418ace15442018517238e479402080650ad2145425786d90132038407385c12426023c31691ed0222135a073c0e70c5a4c5c92340e78a2e14548c88191248d01062b485170a262e7c02040d781ae13ca067d109180a032204cd34d010b22340e0407380e602140228031028e14c4067403b912e4a040a3852d0ad6000c2a984ad01320f740cb80431abe3c347848e0308ca137401d854107c1026e0ac815f1089021603980e70c6218cc7d3809b010a06c402284c502fe07248ce934c81cf01cc0a385330a5a026c04281b1029201142a984c50392457c09580e7031e15d20e4c1470a5a052460e82b1180205c40cb83e9038345246ec40e7808a131404281b100e64674075812b152e09a40bf934c8137003c042c1b100e6051c0a48045010a3014296809b0de605ba04dc073029202140a3853300ee0e1431982a301ce486404d806500c60f0c21a4143870a0e0c16a92fc810b01cc0a38045036230740e0807301d6050c04281b1025605240c78818838301cc0a3852d22be15d20b4c157192205a463641bf806e34d2039c1b100e5048e0ab84ce80e7100c0398275008a111415788e9233a05c460d40c1826600c2039c1b100e6003c37a86d704ea0114201856b0ad200c40318047826e06cc0b9804680e709d402284030ad601cc0188063026e06cc55380c10245064e7298e510d72082a039c27500e50616001855e811f14cc2aa808e825f0abc02e812f0456098a04bc613177e072c13f8184811f0a8c1c2403f9bce001627581db000a15545314005837e147c27583950bd61bec37f811b000a1b5c0c98aa9262a00fc2a585b5012e023c2bb86010382072414487c1040e4cfc10b82ef054a0fe20e0c5eb09d601ac2ad81c083b71bec53441c98bd6226a0e3c67b038d064e2ac8193037e13ac84e86b3038f1a0c00241bf802213aa0cbcf0f1c0e065c0b592051d29015602a80a4806b057401a41bb8baa0db203cd33100f106de26d84f0836b084c1c141af850e13da043c087068506ae1b2810d06d9061607880f90ce2) (ReplayFast.packedGroup 6 0x1e41b0803302ea11a440484870eba14d4811915307820d6a026c011000202fc0f980010db6021c20f846f0c62184c5df84030526170413f851d009a44bc09b84d2810f00441d6808700020d5c46383650d2212ac968834d071e010a043c0e9000101e636d806506ee13d202fc0010aa6011c28a805480231bec00d80450db6004402f832101ae01e42a984030036251c4638981021a1b0c23689b10542385203cc01b0332259c4638981130e42743408515225a263202fc01b00f2011419088c700bd01e602284410116006c19080d7118e0664043898100f2259a045c01b008a000422086830022231c0cc80e91302259c30386e500f31fe43f9876b1fde433c7c089470b0e261a02dd2f10191011e03c826f004a488c2b3856b08060524022804700360efc07486cb0a6604fc321863d01160ca406c81fd0066283c02d4079808e0094022814900f2488c2b3856b0806006c1df86cb027e1924321863d1d0203640b6407981d2011e012801b064100962b38403004a011c83a853109a6009402382ff00e601e460282b320ea14cc0a4818f01a1011e2b38149008e15ac01280b301d6207c03c808b890a1b2a03cc3090255011e2b58403015e05241ea92230ad6100c00d84a7093e126404a81d10336011c930815b02aa01e46a440478a8202b40b48caf1a7a022c09490b3008d02b60b0815918d601e609490b309b6005423340258ace15ac201802500f202b409240798ad6488c012814907aa02641cf80ba804b052491185670ad6100c05c83d5017601e435c80c5072a0092062c8e300ee476c7fd40b98ace02b418a856b0806010c41c40b38ace02cc83a82ff0aaa08ba059c403015f04942b380ad80ee065204acc05000247fa01dc07306120bfc36d801b030a095c01d84db0002184c28182cc807718c424c84031f8200ec04a932f0ad23aac5ed84d8812b01cc36d830904ae000c24c803b07fa491c201834d07b2457c052403b880601cc17f800f00760254140827f009900ee90c840301ee0492007c0ad001e00ec03980af052a19ac997925b0276100c362800500020c3419040af80e63ee482982ce807702b492d81b1027604cc01d8044815b036c13580ad20ee0adc85c81470aaa2392056d25b0276036c1358403018a100c03980db04d609cc00092010f720b3c00d90710642027e0028be4812f18cc13c81b51da101fe04f8097045901ae22083b7219e0db2033c5531f4e0fea027c8270e8a194a023c2bf0dfa0f5a01fc01b007e2a9c03286db0db201140018058807f006c01e803f009e006c0238045050605f437d8a9d01d206641e98aac808f00fc0278011003603a40cc86fb128e2ab40be808b0806011c9a88ac4808f011c0248ca925b643b43d0814e808f491c6769057008633ca01fc36d02fa006c19b8361007e0cfc31380470db215441fa90db100a1cc40328207065a1dfc20381f9086a05e401e80e902c9019630981ef037209e455384f5021e4bf41c182490001011e01f836d0036061201fc01b06da05f406982070aa60fdc9a88211033200f608d86fd030d006e2ac85550c5e1b5c00d842f0d4e1f74201803d0ad600fc00d86d70c5e15542ac842f0d4e100c01e91f3112e137c2b5807302ce156c09b84b124b6143420d81cf069204f4073403f80e60a3484382b706921d04922403d80e60a340228147007a15d485f84a7093e01941ce8322807b159c056805d02de0d2427492448037003c1a685590aaa18bc36b8de7008e01ac0ee80010036100c033803f00fe49ec08b8773132e03cc01e823d002a1f3c10580af05d206ea057c3d90982019203fc4030ab211ac317803f00ce011c0ee84031bce006c000855b00d6155436b87730f0e03cc11e828f096202bc2b38065006609c403f40af8ab218bc36b80a50ca610248ef80ad0a2e02bc3a282912152464201fc0671bce011c00d80010ab2003c2aa90751d6200540db803e80cf379c023800100d615542b5889723e60b3c6178067243e3f04223920e80cf18bc023806b1bce0004167931708061554033803307d606ec105807f05d209c471b40679bce011c000862f00d60b3c98b90ed112e47cc2b581cf17d230bc2b4855921d60774201801b0ab6155403380a90942044c22380b3016a0ea471d40b584160ba4048c4bd01220842059ce471c861d541058455019a182c08680f480cf000418880b3051e06da023cde70ab2003c2aa862f0dae100c379804700cd02ce0c98e3c808f051c2b58569008a0dfc05c8aa708ce02cc06d804724b502ce23381471c7a0ea471c40678912051c02280650ace122402280b9088a0abc0b8837f0272306c171846680cb00bc2ba84a7093e0e741058a6d0d72038200dc55b00d610bc2ac862f01663cdc2ed80b500ce0194031801b01ce106a01fc03f183d03d637f821081e700144cb40e78d4610fa068d2df08c1028e2f380d10145022604491f30266496c8759073070e231c00e80f301ea07e497e80010622071435480a881af03a419040c7826a035c27982d907e502e61a48aa706fd028e677890e814343ac8a380f50a3604cc2b5925b01421b6c93882d317d21122050c1330302035492d856b228e03d428d90c7008a15940638349121e4c641fe4097890e195c41a40798a16120a037c7d91089009642d80bb023e222c23c802502ae)) (q (ReplayFast.packedGroup 6 0x38402889f10169014600d8611010101060048721002a00bc01c91cd0192006c1c1403981d2006c004800107060a740648be302e100b6001801b0012127c2538059244e032c4b680010c2607dc1c44015802a124400d92b9030900560048721002a03a40178771006d00560048721008200dc01685e50bda3aac00a40378006006c004802f015a01242b5865317d2243c1fd8185185a13e4218402d8082000c0048721005a15ac2b4890f07f600c41058dcf00121c8435c8dc2805b010400180090e4200e40188037182203840018031001200b408686b91552150419240378ace13044878536805b000c01686b91822159c01b40418006006c00487210ee200bc01c8bcf007a0434174802c807336fc0ab8c8480630024048810d019a14f42a0834a8047392472c815f1b1100667ea8234802f01dc03992810206127408a401582422fba006d09108cd0026004800d0ace42fa006c00d08ea0022006c08b00130024006856b0032005c09b925b0ca62d1400a889723e6000c04a801b121e0fec0c28631185a1d843558023069201b2011c28d21aa060c1704019812a08940398031240e0a54188806300e1005e004800d0ad615a48f98403012a008c00b803321da479c00c8093210e1b6c06f81a724ca163c32940338036243c5da89e90321005e04a8009001a008c201801701d9008e14682cf056e43541a440178012100c006801b011a025487691e7082e006400b82db03090056006800301420302006c00908060254006805d055e47341128349037e1b6c21790d50046005406180750932117406380a480470024201802f002b002404a8403001a0abc1a490d5085e01748e68023037d0036004840300060254863800d0692119c22291cd1835003600484030006431c01786db085e435400680150146019a006c00d085e00242018003218e00bc04a89f1002b00540c2400d8012435421784030006431c017800d1a46008e0618553002b094c0c84009808210bc00a81851f82100c012814904a6008c0048305006608fc872860d01f203ac9834033812a000c00a921f008210bc0c280250806008c004830500660c543188253007247cc44b856900a21d8461686530d5616a4245405181b609ac0d140398322053a004c295012a481c185911317d203ac167800880470254020842f004a000c2018015030a008c1298fc105fe0ddc01d8131177e2f6c01c81d103a60ab201cc20903a100ce0a490cb01e203bc03481cb0c1a069a011c6311f8205248e6924724321414663825708424c8418483390306122a00ac0150aa6010409f85330a62100c012829502920254019822508c21db401c80a52392013c028885b1f26008c204806a80a3491c1d981ac807314c404a8033015200542018569097d00ce00a8553080601042178295012a481c92180332402030c85c81b7096900ce2a98041240e0a549218015027e100c012842f014a4724061803300a202c200ac003004a010404a8039010e029400a915e810f02540208025000600e429884030ad204dc92d932f09a21c0404391ed0ca5021e85a932e807305241ea85530a6614c4201842f062a089423082b30eda021c44b92050ad204dc135925b016e00a62a983e314ea030c0218d4d1ad2359468d8d5b0052075401c4087829208943b682b30152118418a83d50aa6050421780a507fe133408382971f4e053c22f8061a48e0744030876902d60632020c1470aaa025423380730692026c05580eb152e021c01290b5016602641c28533014a04e409680410ca502ce60281470a5a119c447834923e615a400781a713f2180c2be8652815701cc04a83492171026e0a483c8812b026c04a80ab0165026e04a809b0157022c04a8097804a11d2043c08700e5025600d8097012a02ac0f981048157025404b817f070a392404a809700e602ac1c2829b0636058a055c6db0dae05fc1c28be2812f435403981ef012a09e48598633012e162c15d837d05ae06140f086d90545025e04b8095216609e486a80730156024c4cb8c1b07361e1a04bc0952166435404b80ab2211025e13c83c5012d02ae0558237154d02562a38095013602ce0008147004a023c052409b8002051c2aa8073034a0e14102888f23e6028404386ab0386040204ac547000201cc001840300360254050856b154e0e140bf80ad015e2f8c2a9809a815f030c8748d2a815b01244cf40958a8e006c2018003000202540568363005e012403a82210436431c0a1845c815b000400d840300e6026c2a981a5070a05fc22e8e2307aa033c091409b830a0bc410b814a812b006c30986d9011a04840c28221177d022e2b490be810f05240a38531080902163098be91e9a0672035c6330ec1016e233804d85460e02022c5830d960ae42e180ff08ed00ce1a68125235a021404d888a80573ac4870401180b60c4a003c01100360d0c1b0801b0642021c2a98011118e0d94043804500360d0c02683a506ae437440488070eba408c3b587a31cce00cc035802b0356022c1ad85bf0d3a001c153408b8022006c1a1869107a21f9c7c584e2810f022c00883ad010e0f6c0cc834f00360d0c07488c706ca12ac7be870310161a3c361835a8117004400d83610685021e00d86b1064101360228011009a0a7c1ab855506860004309855103320d941a786910822) (ReplayFast.packedGroup 5 0x40ca00bc00d171647348ff8063001a00247b580ba802b00240028225036e29da008c00d00120e0c14e801710710036011801f001a006c3098015002218cc13c8aa7267e114409781d10db223c429e82f080230044011800d24e2006c2018032801b007c011801124e2006c00680090006100c2b590eb154e0e240bf80ad015e2f8c6e3855304ae00c200fc023002249c400d800901d2231c201801f21d60e0c056401f8806008c0089271003600b401940118036008c006800900e60004201800301d2012400f802d070e004200fc02300e60004001801f00360054004856921d601e42c1912f070e03ea00fc0230c26003400f8021006a01cc01786db000215a42b581cb00a900d600f8035005f008c00a80090006100c08c805d007200ba01ac02324e2008400f801b0c26003400484030ad6480c5538185071205fc5f181ca80670054004817f07021172016d03b0046005431984c7025e2a9a011c023001a125401680330012006c0748403070e00d401f4033804600340228349092a010401183490036003424a8045002a00242b4856b080602241c3886d007a00cc1288035006e05746c182c51ae100de6188c84806b005465480351b1900ce00a8033006d011600a8059005b006c016849f244d00b620191cd004608941a4828f0db6003424a80150012000c2ae838700a2073497e83df17be0ae2011c00d005a425c00a804508ce008a022c00d008a43b430891e700f60dc4004802d212e119c25b829d1c9100b6039800d061e00b40208045802a100c15740418db6002406a855d04b500b600a81b70047100c0d9400d802a17e42f8800d004600b4033876e805b008c2f885f900ce003400a831500460d2417e80430ef1008e00685f10bd20054011821b042a114402e40238bf617c427f8073001a17e400a82190edd003600680150bf617c42fc85e9005a13fc0118072805b17ec2f885f90bd2008c2f885e900e607e413340239d5615a4022400d8bf617e40168023008201342f885e9001a036c755400d802a00341128349060207e4292804d0be217a4755400d809a016c0168015001a01a40d9400d801a06da034c5650099016e06a9016809b01342f885f900b6019e214817280b7005402cc40300b9013601680230bf617e4020c0010546006c0bf402d8012006c0209043003600b42fd85f10bf217a400a80090702016c0fd824d08a211ca020c5fb0bf20024000804c805b002417e838103de0d22011c5f10bd20054201845d004647cc75580db042a2c041a44015880600b43848014805b0054004801b0e4200bc00180e9005a00e48e680c900821b6c2ae838703f2))) (q (q (ReplayFast.packedGroup 4 0x1dc440f8459112e09ac2b48bf30036100c00180b722b6194c5f48eaf062a0acc00a8185010600a401e80c30086169c1c640158012006c006847f0aa644fc0c1819101ca00f2009c1370ad215ac3b88459112e100c02a80191859002e00a8013001a002c0a3856b0aa6029a00acda30019004e00d80110ad20024006801108fe01cc00980eb026e11646ce856b103e000c384877123e6225c0a39281070609ac7fd8bb5010a194c05b91d12262119c25d8028802700346ce84b88023006c005c403001a002c07580090e4200440098c05152e051c01280a5011e002414e8349139d004e008800d001603ac009807d028a154c01282f308ea005c8af4013802200340a4800b00121c8407584fd01d2009440f8001014a13341d582dd00c100460048383001600340888139004a0292005c00b012e0032005c01100160034000801520ee0c14230823b0db6002400980250006005c00e813f03420614357863108fa12040c593571ce216c200bc003001a009403e828f0012051440f855301063e4c07186af0ca6169c24640138012004c247802a80170044000801520ee003411d8461002e0c1418a86db00124cc48e6924723fe497c5e980bd1ffe10ac308825700c63dac445811d001608b4037883d07d2000c1c881d7004e07c4025841d00fe) (ReplayFast.packedGroup 3 0x13c15c800301b6149492d813b002e100c4f440178c66002c00086db001249440d3860d226e3aec04e80a304d90056001800d044a06dc00740058006002c92d813b02121b2a001c56b0026002c0068653000606645778005051e40a415c857d26ae487c20185691ff500160068003033247a42b58aef23e62fa400585690b060c2c11286130462017c92881a88007004c004800d001600049008003044a06dc002840317c9000e00580010ad6194c009800d051e0ae4001935709aa487a001c01300160a3c15c8003003615ac5f480090c1a067c89b8bbf0d5e06242af40138026002c006932f01d604dc004847f0ad6)) (q (ReplayFast.packedGroup 2 0xe1c001800f000a41dc02b8053168a0374218871f04b21d0a007c00b0002002400d83870db60192002c0050016003400081b7240215a499782ff0012154c201804700aa027a002c00d00760002001c00b001a0004004801b070e0bfc0d8800f04f206da000c00b001a004c0028001002a41dc182856b051e) (ReplayFast.packedGroup 0 0x3801100161b6c006800900020bfc18383090036))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok26768 : (runProg 6 (evenMask 217) (s26768,get4 s26768 0) p26768).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit112466.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H3_R1_H2_R1_H3_R1_H3_R1_H3_R1_H2_R1.H2 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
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
  have Z175 := (m.sepC 4 (by decide))
  have Z176 := (m.upC 4 0 [5, 6, 0] (by decide))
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
  have Z248 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z249 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z250 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z251 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z254 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z275 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z276 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z277 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z279 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z280 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z281 := (m.sepC 6 (by decide))
  have Z290 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z301 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z304 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z310 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z317 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z323 := (m.upC 6 1 [4, 22, 38] (by decide))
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
  have Z384 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z395 := (m.upC 8 0 [9, 0, 24] (by decide))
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
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z482 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z512 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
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
  have Z581 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z583 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z587 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z590 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z648 := (m.lowC 12 1 [13, 14, 8, 28, 44] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z650 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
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
  have Z710 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z711 := (m.upC 14 0 [15, 10, 30] (by decide))
  have Z713 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z722 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z728 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z729 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z730 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z759 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z760 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z761 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z766 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z805 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z851 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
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
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z984 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z987 := (m.upC 19 0 [23, 27, 3] (by decide))
  have Z990 := (m.upC 19 0 [27, 3, 51] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1002 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1006 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1015 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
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
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1090 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1093 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1116 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1117 := (m.upC 21 1 [23, 29, 53] (by decide))
  have Z1118 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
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
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1211 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1300 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1320 := (m.upC 25 1 [24, 29, 9] (by decide))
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
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1385 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1386 := (m.upC 26 1 [30, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1474 := (m.upC 28 1 [29, 30, 24] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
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
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1505 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1511 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1517 := (m.upC 29 0 [25, 21, 13] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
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
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1607 := (m.upC 31 0 [30, 29, 27] (by decide))
  have Z1609 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1610 := (m.upC 31 0 [30, 29, 63] (by decide))
  have Z1611 := (m.upC 31 0 [30, 27, 23] (by decide))
  have Z1612 := (m.upC 31 0 [30, 27, 15] (by decide))
  have Z1613 := (m.upC 31 0 [30, 27, 63] (by decide))
  have Z1615 := (m.upC 31 0 [30, 23, 63] (by decide))
  have Z1616 := (m.upC 31 0 [30, 15, 63] (by decide))
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1618 := (m.upC 31 0 [29, 27, 15] (by decide))
  have Z1619 := (m.upC 31 0 [29, 27, 63] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1621 := (m.upC 31 0 [29, 23, 63] (by decide))
  have Z1622 := (m.upC 31 0 [29, 15, 63] (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1624 := (m.upC 31 0 [27, 23, 63] (by decide))
  have Z1625 := (m.upC 31 0 [27, 15, 63] (by decide))
  have Z1626 := (m.upC 31 0 [23, 15, 63] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1700 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1803 := (m.upC 34 1 [32, 38, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1816 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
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
  have Z1929 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1935 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1939 := (m.upC 37 0 [39, 45, 5] (by decide))
  have Z1942 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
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
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2003 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2005 := (m.upC 38 1 [39, 36, 46] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2008 := (m.upC 38 1 [39, 34, 46] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2012 := (m.upC 38 1 [39, 46, 6] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2014 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z2018 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2020 := (m.upC 38 1 [34, 46, 54] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2023 := (m.upC 38 1 [46, 54, 6] (by decide))
  have Z2026 := (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2060 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2062 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2066 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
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
  have Z2136 := (m.sepC 41 (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2167 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2169 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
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
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2216 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2221 := (m.upC 42 1 [43, 46, 58] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2228 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2234 := (m.upC 42 1 [46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2284 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2322 := (m.upC 44 1 [45, 46, 40] (by decide))
  have Z2325 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2356 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2357 := (m.upC 45 0 [44, 37, 13] (by decide))
  have Z2358 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2368 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2376 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2379 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2380 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2385 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2386 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2391 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2430 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2432 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2433 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2435 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2441 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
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
  have Z2579 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2598 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2609 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2639 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2647 := (m.upC 50 1 [51, 58, 34] (by decide))
  have Z2648 := (m.upC 50 1 [51, 58, 18] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2659 := (m.upC 50 1 [58, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2662 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2668 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2675 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2680 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2693 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2697 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2699 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2703 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2704 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2705 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2709 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2710 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2716 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2719 := (m.pinC 52 0 (by decide))
  have Z2720 := (m.pinC 52 1 (by decide))
  have Z2722 := (m.upC 52 0 [53, 48] (by decide))
  have Z2724 := (m.upC 52 0 [53, 36] (by decide))
  have Z2725 := (m.upC 52 0 [53, 20] (by decide))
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
  have Z2845 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2848 := (m.upC 54 1 [52, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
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
  have Z2917 := (m.upC 56 0 [57, 40] (by decide))
  have Z2918 := (m.upC 56 0 [57, 24] (by decide))
  have Z2921 := (m.upC 56 0 [58, 40] (by decide))
  have Z2922 := (m.upC 56 0 [58, 24] (by decide))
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
  have Z2947 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2948 := (m.upC 57 0 [56, 59, 49] (by decide))
  have Z2950 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2951 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2955 := (m.upC 57 0 [56, 49, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3000 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3002 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3003 := (m.upC 58 0 [59, 56, 26] (by decide))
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
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3065 := (m.upC 59 0 [57, 63, 27] (by decide))
  have Z3069 := (m.upC 59 0 [63, 51, 43] (by decide))
  have Z3070 := (m.upC 59 0 [63, 51, 27] (by decide))
  have Z3071 := (m.upC 59 0 [63, 43, 27] (by decide))
  have Z3072 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3086 := (m.upC 59 1 [58, 51, 43] (by decide))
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
  have Z3170 := (m.upC 61 0 [63, 57, 45] (by decide))
  have Z3171 := (m.upC 61 0 [63, 57, 29] (by decide))
  have Z3174 := (m.upC 61 0 [63, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3256 := (m.upC 62 1 [58, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3271 := (m.upC 63 0 [62, 59, 31] (by decide))
  have Z3277 := (m.upC 63 0 [61, 59, 31] (by decide))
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
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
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
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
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
  have Z3982 := (m.poolC true [13, 22] [1] 1 0 (by decide))
  have Z3986 := (m.poolC true [13, 25] [1] 1 0 (by decide))
  have Z3990 := (m.poolC true [13, 26] [1] 1 0 (by decide))
  have Z3994 := (m.poolC true [13, 28] [1] 1 0 (by decide))
  have Z4002 := (m.poolC true [13, 37] [1] 1 0 (by decide))
  have Z4005 := (m.poolC true [13, 38] [1] 0 0 (by decide))
  have Z4008 := (m.poolC true [13, 38] [2] 0 1 (by decide))
  have Z4016 := (m.poolC true [13, 42] [2] 0 1 (by decide))
  have Z4018 := (m.poolC true [13, 44] [1] 1 0 (by decide))
  have Z4030 := (m.poolC true [13, 50] [1] 1 0 (by decide))
  have Z4032 := (m.poolC true [13, 50] [2] 0 1 (by decide))
  have Z4038 := (m.poolC true [13, 59] [1] 1 0 (by decide))
  have Z4042 := (m.poolC true [13, 61] [1] 1 0 (by decide))
  have Z4044 := (m.poolC true [13, 61] [2] 0 1 (by decide))
  have Z4046 := (m.poolC true [13, 62] [1] 1 0 (by decide))
  have Z4048 := (m.poolC true [13, 62] [2] 0 1 (by decide))
  have Z4122 := (m.poolC true [21, 22] [1] 1 0 (by decide))
  have Z4126 := (m.poolC true [21, 25] [1] 1 0 (by decide))
  have Z4130 := (m.poolC true [21, 26] [1] 1 0 (by decide))
  have Z4134 := (m.poolC true [21, 28] [1] 1 0 (by decide))
  have Z4142 := (m.poolC true [21, 37] [1] 1 0 (by decide))
  have Z4154 := (m.poolC true [21, 42] [1] 1 0 (by decide))
  have Z4170 := (m.poolC true [21, 50] [1] 1 0 (by decide))
  have Z4178 := (m.poolC true [21, 59] [1] 1 0 (by decide))
  have Z4182 := (m.poolC true [21, 61] [1] 1 0 (by decide))
  have Z4186 := (m.poolC true [21, 62] [1] 1 0 (by decide))
  have Z4188 := (m.poolC true [21, 62] [2] 0 1 (by decide))
  have Z4190 := (m.poolC true [22, 25] [1] 1 0 (by decide))
  have Z4194 := (m.poolC true [22, 26] [1] 1 0 (by decide))
  have Z4198 := (m.poolC true [22, 28] [1] 1 0 (by decide))
  have Z4206 := (m.poolC true [22, 37] [1] 1 0 (by decide))
  have Z4220 := (m.poolC true [22, 42] [2] 0 1 (by decide))
  have Z4230 := (m.poolC true [22, 49] [1] 1 0 (by decide))
  have Z4234 := (m.poolC true [22, 50] [1] 1 0 (by decide))
  have Z4236 := (m.poolC true [22, 50] [2] 0 1 (by decide))
  have Z4242 := (m.poolC true [22, 59] [1] 1 0 (by decide))
  have Z4246 := (m.poolC true [22, 61] [1] 1 0 (by decide))
  have Z4248 := (m.poolC true [22, 61] [2] 0 1 (by decide))
  have Z4250 := (m.poolC true [22, 62] [1] 1 0 (by decide))
  have Z4252 := (m.poolC true [22, 62] [2] 0 1 (by decide))
  have Z4254 := (m.poolC true [25, 26] [1] 1 0 (by decide))
  have Z4258 := (m.poolC true [25, 28] [1] 1 0 (by decide))
  have Z4266 := (m.poolC true [25, 37] [1] 1 0 (by decide))
  have Z4270 := (m.poolC true [25, 38] [1] 1 0 (by decide))
  have Z4278 := (m.poolC true [25, 42] [1] 1 0 (by decide))
  have Z4282 := (m.poolC true [25, 44] [1] 1 0 (by decide))
  have Z4290 := (m.poolC true [25, 49] [1] 1 0 (by decide))
  have Z4294 := (m.poolC true [25, 50] [1] 1 0 (by decide))
  have Z4302 := (m.poolC true [25, 59] [1] 1 0 (by decide))
  have Z4306 := (m.poolC true [25, 61] [1] 1 0 (by decide))
  have Z4310 := (m.poolC true [25, 62] [1] 1 0 (by decide))
  have Z4312 := (m.poolC true [25, 62] [2] 0 1 (by decide))
  have Z4314 := (m.poolC true [26, 28] [1] 1 0 (by decide))
  have Z4326 := (m.poolC true [26, 38] [1] 1 0 (by decide))
  have Z4328 := (m.poolC true [26, 38] [2] 0 1 (by decide))
  have Z4336 := (m.poolC true [26, 42] [2] 0 1 (by decide))
  have Z4346 := (m.poolC true [26, 49] [1] 1 0 (by decide))
  have Z4358 := (m.poolC true [26, 59] [1] 1 0 (by decide))
  have Z4362 := (m.poolC true [26, 61] [1] 1 0 (by decide))
  have Z4364 := (m.poolC true [26, 61] [2] 0 1 (by decide))
  have Z4366 := (m.poolC true [26, 62] [1] 1 0 (by decide))
  have Z4368 := (m.poolC true [26, 62] [2] 0 1 (by decide))
  have Z4386 := (m.poolC true [28, 42] [1] 1 0 (by decide))
  have Z4398 := (m.poolC true [28, 49] [1] 1 0 (by decide))
  have Z4410 := (m.poolC true [28, 59] [1] 1 0 (by decide))
  have Z4412 := (m.poolC true [28, 59] [2] 0 1 (by decide))
  have Z4414 := (m.poolC true [28, 61] [1] 1 0 (by decide))
  have Z4416 := (m.poolC true [28, 61] [2] 0 1 (by decide))
  have Z4418 := (m.poolC true [28, 62] [1] 1 0 (by decide))
  have Z4420 := (m.poolC true [28, 62] [2] 0 1 (by decide))
  have Z4490 := (m.poolC true [37, 49] [1] 1 0 (by decide))
  have Z4502 := (m.poolC true [37, 59] [1] 1 0 (by decide))
  have Z4506 := (m.poolC true [37, 61] [1] 1 0 (by decide))
  have Z4508 := (m.poolC true [37, 61] [2] 0 1 (by decide))
  have Z4510 := (m.poolC true [37, 62] [1] 1 0 (by decide))
  have Z4512 := (m.poolC true [37, 62] [2] 0 1 (by decide))
  have Z4520 := (m.poolC true [38, 42] [2] 0 1 (by decide))
  have Z4530 := (m.poolC true [38, 49] [1] 1 0 (by decide))
  have Z4536 := (m.poolC true [38, 50] [2] 0 1 (by decide))
  have Z4542 := (m.poolC true [38, 59] [1] 1 0 (by decide))
  have Z4544 := (m.poolC true [38, 59] [2] 0 1 (by decide))
  have Z4546 := (m.poolC true [38, 61] [1] 1 0 (by decide))
  have Z4548 := (m.poolC true [38, 61] [2] 0 1 (by decide))
  have Z4550 := (m.poolC true [38, 62] [1] 1 0 (by decide))
  have Z4552 := (m.poolC true [38, 62] [2] 0 1 (by decide))
  have Z4598 := (m.poolC true [42, 49] [1] 1 0 (by decide))
  have Z4604 := (m.poolC true [42, 50] [2] 0 1 (by decide))
  have Z4612 := (m.poolC true [42, 59] [2] 0 1 (by decide))
  have Z4614 := (m.poolC true [42, 61] [1] 1 0 (by decide))
  have Z4616 := (m.poolC true [42, 61] [2] 0 1 (by decide))
  have Z4618 := (m.poolC true [42, 62] [1] 1 0 (by decide))
  have Z4620 := (m.poolC true [42, 62] [2] 0 1 (by decide))
  have Z4626 := (m.poolC true [44, 49] [1] 1 0 (by decide))
  have Z4628 := (m.poolC true [44, 49] [2] 0 1 (by decide))
  have Z4632 := (m.poolC true [44, 50] [2] 0 1 (by decide))
  have Z4638 := (m.poolC true [44, 59] [1] 1 0 (by decide))
  have Z4640 := (m.poolC true [44, 59] [2] 0 1 (by decide))
  have Z4642 := (m.poolC true [44, 61] [1] 1 0 (by decide))
  have Z4644 := (m.poolC true [44, 61] [2] 0 1 (by decide))
  have Z4646 := (m.poolC true [44, 62] [1] 1 0 (by decide))
  have Z4648 := (m.poolC true [44, 62] [2] 0 1 (by decide))
  have Z4674 := (m.poolC true [49, 50] [1] 1 0 (by decide))
  have Z4676 := (m.poolC true [49, 50] [2] 0 1 (by decide))
  have Z4682 := (m.poolC true [49, 59] [1] 1 0 (by decide))
  have Z4686 := (m.poolC true [49, 61] [1] 1 0 (by decide))
  have Z4690 := (m.poolC true [49, 62] [1] 1 0 (by decide))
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
  have Z4728 := (m.poolC true [59, 62] [2] 0 1 (by decide))
  have Z4729 := (m.poolC true [61, 62] [1] 0 0 (by decide))
  have Z4730 := (m.poolC true [61, 62] [1] 1 0 (by decide))
  have Z4731 := (m.poolC true [61, 62] [2] 0 0 (by decide))
  have Z4732 := (m.poolC true [61, 62] [2] 0 1 (by decide))
  have Z4752 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [13, 21, 38] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [13, 21, 50] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [13, 22, 26] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [13, 22, 28] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [13, 22, 38] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [13, 22, 42] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [13, 22, 44] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [13, 22, 49] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [13, 22, 50] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [13, 22, 59] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [13, 22, 62] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [13, 26, 38] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [13, 26, 61] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [13, 28, 38] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [13, 28, 42] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [13, 28, 50] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [13, 37, 50] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [13, 38, 42] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [13, 38, 44] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [13, 38, 49] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [13, 38, 50] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [13, 38, 59] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [13, 38, 61] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [13, 38, 62] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [13, 42, 49] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [13, 42, 50] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [13, 42, 61] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [13, 49, 61] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [13, 50, 61] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [13, 50, 62] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [21, 22, 38] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [21, 22, 42] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [21, 22, 49] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [21, 22, 59] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [21, 26, 38] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [21, 26, 50] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [21, 37, 50] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [21, 38, 49] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [21, 38, 59] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [21, 38, 61] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [21, 38, 62] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [21, 42, 49] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [21, 42, 50] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [21, 44, 49] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [21, 44, 61] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [21, 49, 50] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [21, 49, 61] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [21, 50, 62] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [22, 25, 26] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [22, 25, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [22, 25, 62] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [22, 26, 28] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [22, 26, 37] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [22, 26, 38] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [22, 26, 44] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [22, 26, 49] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [22, 26, 50] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [22, 28, 62] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [22, 37, 38] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [22, 37, 42] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [22, 37, 44] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [22, 37, 50] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [22, 37, 59] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [22, 37, 62] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [22, 38, 42] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [22, 38, 44] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [22, 38, 49] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [22, 42, 44] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [22, 42, 49] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [22, 42, 59] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [22, 42, 61] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [22, 42, 62] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [22, 44, 49] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [22, 44, 50] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [22, 44, 59] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [22, 44, 61] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [22, 44, 62] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [22, 49, 50] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [22, 49, 62] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [22, 50, 59] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [22, 59, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [25, 26, 38] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [25, 38, 50] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [25, 38, 59] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 61] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [25, 59, 61] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [26, 28, 38] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [26, 28, 42] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [26, 28, 50] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 61] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [26, 37, 38] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [26, 37, 44] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [26, 37, 49] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [26, 37, 50] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [26, 38, 42] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [26, 38, 44] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [26, 38, 49] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [26, 38, 59] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 38, 61] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [26, 42, 49] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 61] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 61] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 61] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 61] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [28, 37, 38] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [28, 37, 42] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [28, 37, 49] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [28, 38, 44] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [28, 38, 50] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [28, 38, 59] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 38, 61] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [28, 42, 50] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 61] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [28, 44, 50] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 61] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 61] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 61] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [28, 50, 62] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 61, 62] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [37, 38, 42] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [37, 38, 44] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [37, 38, 59] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [37, 38, 62] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [37, 42, 44] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [37, 42, 49] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [37, 42, 50] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [37, 42, 61] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [37, 44, 61] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [37, 49, 62] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [37, 50, 61] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [38, 42, 49] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [38, 42, 50] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [38, 42, 59] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [38, 44, 50] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [38, 44, 59] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [38, 44, 61] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [38, 49, 59] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [38, 49, 62] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [38, 50, 61] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [38, 59, 61] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [38, 59, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 61] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 61] [] 0 0 (by decide))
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
  have Z5855 := (m.poolC true [49, 50, 61] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 59, 61] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 61, 62] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 59, 61] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5962 := (m.poolC false [5, 10] [48] 1 0 (by decide))
  have Z5968 := (m.poolC false [5, 12] [60] 0 1 (by decide))
  have Z5970 := (m.poolC false [5, 15] [48] 1 0 (by decide))
  have Z5974 := (m.poolC false [5, 17] [48] 1 0 (by decide))
  have Z5982 := (m.poolC false [5, 23] [48] 1 0 (by decide))
  have Z5986 := (m.poolC false [5, 27] [48] 1 0 (by decide))
  have Z5990 := (m.poolC false [5, 29] [48] 1 0 (by decide))
  have Z5994 := (m.poolC false [5, 30] [48] 1 0 (by decide))
  have Z5998 := (m.poolC false [5, 33] [48] 1 0 (by decide))
  have Z6002 := (m.poolC false [5, 34] [48] 1 0 (by decide))
  have Z6006 := (m.poolC false [5, 39] [48] 1 0 (by decide))
  have Z6010 := (m.poolC false [5, 43] [48] 1 0 (by decide))
  have Z6014 := (m.poolC false [5, 45] [48] 1 0 (by decide))
  have Z6022 := (m.poolC false [5, 51] [48] 1 0 (by decide))
  have Z6038 := (m.poolC false [6, 12] [48] 1 0 (by decide))
  have Z6042 := (m.poolC false [6, 15] [48] 1 0 (by decide))
  have Z6057 := (m.poolC false [6, 27] [48] 0 0 (by decide))
  have Z6058 := (m.poolC false [6, 27] [48] 1 0 (by decide))
  have Z6059 := (m.poolC false [6, 27] [60] 0 0 (by decide))
  have Z6062 := (m.poolC false [6, 29] [48] 1 0 (by decide))
  have Z6066 := (m.poolC false [6, 30] [48] 1 0 (by decide))
  have Z6070 := (m.poolC false [6, 33] [48] 1 0 (by decide))
  have Z6074 := (m.poolC false [6, 34] [48] 1 0 (by decide))
  have Z6078 := (m.poolC false [6, 39] [48] 1 0 (by decide))
  have Z6082 := (m.poolC false [6, 43] [48] 1 0 (by decide))
  have Z6106 := (m.poolC false [9, 12] [48] 1 0 (by decide))
  have Z6110 := (m.poolC false [9, 15] [48] 1 0 (by decide))
  have Z6114 := (m.poolC false [9, 17] [48] 1 0 (by decide))
  have Z6126 := (m.poolC false [9, 27] [48] 1 0 (by decide))
  have Z6130 := (m.poolC false [9, 29] [48] 1 0 (by decide))
  have Z6134 := (m.poolC false [9, 30] [48] 1 0 (by decide))
  have Z6136 := (m.poolC false [9, 30] [60] 0 1 (by decide))
  have Z6138 := (m.poolC false [9, 33] [48] 1 0 (by decide))
  have Z6156 := (m.poolC false [9, 45] [60] 0 1 (by decide))
  have Z6162 := (m.poolC false [9, 51] [48] 1 0 (by decide))
  have Z6170 := (m.poolC false [10, 12] [48] 1 0 (by decide))
  have Z6174 := (m.poolC false [10, 15] [48] 1 0 (by decide))
  have Z6182 := (m.poolC false [10, 18] [48] 1 0 (by decide))
  have Z6194 := (m.poolC false [10, 29] [48] 1 0 (by decide))
  have Z6198 := (m.poolC false [10, 30] [48] 1 0 (by decide))
  have Z6202 := (m.poolC false [10, 33] [48] 1 0 (by decide))
  have Z6234 := (m.poolC false [12, 15] [48] 1 0 (by decide))
  have Z6236 := (m.poolC false [12, 15] [60] 0 1 (by decide))
  have Z6238 := (m.poolC false [12, 17] [48] 1 0 (by decide))
  have Z6242 := (m.poolC false [12, 18] [48] 1 0 (by decide))
  have Z6246 := (m.poolC false [12, 23] [48] 1 0 (by decide))
  have Z6250 := (m.poolC false [12, 27] [48] 1 0 (by decide))
  have Z6256 := (m.poolC false [12, 29] [60] 0 1 (by decide))
  have Z6260 := (m.poolC false [12, 30] [60] 0 1 (by decide))
  have Z6262 := (m.poolC false [12, 33] [48] 1 0 (by decide))
  have Z6266 := (m.poolC false [12, 34] [48] 1 0 (by decide))
  have Z6270 := (m.poolC false [12, 39] [48] 1 0 (by decide))
  have Z6274 := (m.poolC false [12, 43] [48] 1 0 (by decide))
  have Z6278 := (m.poolC false [12, 45] [48] 1 0 (by decide))
  have Z6280 := (m.poolC false [12, 45] [60] 0 1 (by decide))
  have Z6286 := (m.poolC false [12, 51] [48] 1 0 (by decide))
  have Z6294 := (m.poolC false [15, 17] [48] 1 0 (by decide))
  have Z6298 := (m.poolC false [15, 18] [48] 1 0 (by decide))
  have Z6302 := (m.poolC false [15, 23] [48] 1 0 (by decide))
  have Z6303 := (m.poolC false [15, 23] [60] 0 0 (by decide))
  have Z6306 := (m.poolC false [15, 27] [48] 1 0 (by decide))
  have Z6310 := (m.poolC false [15, 29] [48] 1 0 (by decide))
  have Z6314 := (m.poolC false [15, 30] [48] 1 0 (by decide))
  have Z6316 := (m.poolC false [15, 30] [60] 0 1 (by decide))
  have Z6318 := (m.poolC false [15, 33] [48] 1 0 (by decide))
  have Z6322 := (m.poolC false [15, 34] [48] 1 0 (by decide))
  have Z6326 := (m.poolC false [15, 39] [48] 1 0 (by decide))
  have Z6330 := (m.poolC false [15, 43] [48] 1 0 (by decide))
  have Z6334 := (m.poolC false [15, 45] [48] 1 0 (by decide))
  have Z6336 := (m.poolC false [15, 45] [60] 0 1 (by decide))
  have Z6342 := (m.poolC false [15, 51] [48] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 27] [48] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 29] [48] 1 0 (by decide))
  have Z6370 := (m.poolC false [17, 33] [48] 1 0 (by decide))
  have Z6378 := (m.poolC false [17, 39] [48] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 51] [48] 1 0 (by decide))
  have Z6402 := (m.poolC false [18, 23] [48] 1 0 (by decide))
  have Z6406 := (m.poolC false [18, 27] [48] 1 0 (by decide))
  have Z6410 := (m.poolC false [18, 29] [48] 1 0 (by decide))
  have Z6414 := (m.poolC false [18, 30] [48] 1 0 (by decide))
  have Z6418 := (m.poolC false [18, 33] [48] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 34] [48] 1 0 (by decide))
  have Z6426 := (m.poolC false [18, 39] [48] 1 0 (by decide))
  have Z6442 := (m.poolC false [18, 51] [48] 1 0 (by decide))
  have Z6450 := (m.poolC false [23, 27] [48] 1 0 (by decide))
  have Z6458 := (m.poolC false [23, 30] [48] 1 0 (by decide))
  have Z6462 := (m.poolC false [23, 33] [48] 1 0 (by decide))
  have Z6466 := (m.poolC false [23, 34] [48] 1 0 (by decide))
  have Z6470 := (m.poolC false [23, 39] [48] 1 0 (by decide))
  have Z6494 := (m.poolC false [27, 29] [48] 1 0 (by decide))
  have Z6498 := (m.poolC false [27, 30] [48] 1 0 (by decide))
  have Z6502 := (m.poolC false [27, 33] [48] 1 0 (by decide))
  have Z6506 := (m.poolC false [27, 34] [48] 1 0 (by decide))
  have Z6510 := (m.poolC false [27, 39] [48] 1 0 (by decide))
  have Z6514 := (m.poolC false [27, 43] [48] 1 0 (by decide))
  have Z6526 := (m.poolC false [27, 51] [48] 1 0 (by decide))
  have Z6534 := (m.poolC false [29, 30] [48] 1 0 (by decide))
  have Z6536 := (m.poolC false [29, 30] [60] 0 1 (by decide))
  have Z6538 := (m.poolC false [29, 33] [48] 1 0 (by decide))
  have Z6542 := (m.poolC false [29, 34] [48] 1 0 (by decide))
  have Z6546 := (m.poolC false [29, 39] [48] 1 0 (by decide))
  have Z6554 := (m.poolC false [29, 45] [48] 1 0 (by decide))
  have Z6570 := (m.poolC false [30, 33] [48] 1 0 (by decide))
  have Z6594 := (m.poolC false [30, 51] [48] 1 0 (by decide))
  have Z6602 := (m.poolC false [33, 34] [48] 1 0 (by decide))
  have Z6606 := (m.poolC false [33, 39] [48] 1 0 (by decide))
  have Z6610 := (m.poolC false [33, 43] [48] 1 0 (by decide))
  have Z6614 := (m.poolC false [33, 45] [48] 1 0 (by decide))
  have Z6622 := (m.poolC false [33, 51] [48] 1 0 (by decide))
  have Z6654 := (m.poolC false [39, 43] [48] 1 0 (by decide))
  have Z6666 := (m.poolC false [39, 51] [48] 1 0 (by decide))
  have Z6682 := (m.poolC false [43, 51] [48] 1 0 (by decide))
  have Z6694 := (m.poolC false [45, 51] [48] 1 0 (by decide))
  have Z6713 := (m.poolC false [5, 6, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [5, 6, 10] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [5, 6, 12] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [5, 6, 29] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [5, 6, 30] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [5, 6, 43] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [5, 6, 45] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [5, 9, 10] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [5, 9, 30] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [5, 9, 45] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [5, 10, 12] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [5, 10, 15] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [5, 10, 18] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [5, 10, 23] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [5, 10, 27] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [5, 10, 29] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [5, 10, 30] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [5, 10, 33] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [5, 10, 45] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [5, 10, 51] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [5, 12, 15] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [5, 12, 29] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [5, 12, 45] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [5, 15, 29] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [5, 15, 45] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [5, 17, 30] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [5, 18, 23] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [5, 18, 33] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [5, 23, 30] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [5, 27, 30] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [5, 27, 45] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [5, 29, 30] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [5, 30, 33] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [5, 30, 39] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [5, 30, 45] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [5, 30, 51] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [5, 43, 45] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [6, 9, 10] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [6, 9, 12] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [6, 9, 15] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [6, 9, 27] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [6, 9, 29] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [6, 9, 30] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [6, 9, 39] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [6, 9, 43] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [6, 9, 45] [] 0 0 (by decide))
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
  have Z6917 := (m.poolC false [6, 12, 15] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [6, 12, 23] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [6, 12, 27] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [6, 12, 29] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [6, 12, 30] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [6, 12, 33] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [6, 12, 34] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [6, 12, 39] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [6, 12, 43] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [6, 12, 45] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [6, 15, 17] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [6, 15, 27] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [6, 15, 29] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [6, 15, 30] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [6, 15, 33] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [6, 15, 34] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [6, 15, 43] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [6, 15, 45] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [6, 15, 51] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [6, 17, 30] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [6, 18, 30] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [6, 18, 45] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [6, 23, 30] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [6, 23, 45] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [6, 27, 29] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [6, 27, 30] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [6, 27, 45] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [6, 29, 30] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [6, 29, 39] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [6, 29, 45] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [6, 30, 34] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [6, 30, 39] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [6, 30, 43] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [6, 30, 45] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [6, 33, 45] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [6, 43, 45] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 10, 12] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 10, 18] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 29] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 10, 30] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [9, 12, 15] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [9, 12, 18] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 29] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [9, 12, 30] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [9, 12, 43] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 45] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 29] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 45] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [9, 17, 30] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [9, 18, 30] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 27, 45] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 29, 30] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [9, 30, 33] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [9, 30, 39] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 30, 45] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [9, 30, 51] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [10, 12, 15] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [10, 12, 23] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [10, 12, 27] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [10, 12, 29] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [10, 12, 33] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [10, 12, 34] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [10, 12, 39] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [10, 12, 43] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [10, 12, 45] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [10, 15, 18] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 29] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [10, 15, 30] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [10, 15, 33] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 45] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [10, 18, 30] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [10, 18, 39] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [10, 18, 45] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [10, 23, 29] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [10, 23, 30] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [10, 23, 33] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [10, 27, 29] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [10, 27, 30] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 27, 45] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 29, 30] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [10, 29, 39] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 29, 45] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [10, 30, 34] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [10, 30, 39] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 45] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [10, 33, 45] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 45] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [10, 39, 45] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [12, 15, 17] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [12, 15, 18] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 23] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 29] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [12, 15, 33] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 45] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [12, 17, 29] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [12, 17, 45] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [12, 18, 45] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [12, 23, 27] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 23, 29] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [12, 23, 45] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [12, 27, 29] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [12, 27, 30] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [12, 27, 34] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [12, 27, 39] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [12, 27, 43] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [12, 27, 45] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [12, 29, 30] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [12, 29, 33] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [12, 29, 34] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 29, 39] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 29, 43] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 29, 45] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [12, 30, 39] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [12, 30, 43] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [12, 30, 45] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [12, 33, 45] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [12, 34, 45] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [12, 39, 45] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [12, 43, 45] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [12, 45, 51] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 29] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [15, 17, 30] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [15, 17, 33] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [15, 18, 30] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [15, 18, 33] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 23, 29] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [15, 23, 30] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [15, 23, 45] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 27, 29] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 27, 45] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 29, 30] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 29, 33] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 29, 39] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 29, 45] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [15, 30, 33] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [15, 30, 34] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 30, 43] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 45] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 30, 51] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 33, 45] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 39, 45] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 30] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 45] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 29, 45] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [18, 23, 33] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [18, 23, 45] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 27, 45] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 29, 45] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [18, 30, 33] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 30, 39] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [18, 30, 43] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 30, 45] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 33, 45] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [18, 43, 45] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 27, 29] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [23, 27, 45] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 29, 45] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [23, 29, 51] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 30, 45] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 33, 45] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 39, 45] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [27, 29, 30] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [27, 29, 34] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [27, 29, 43] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [27, 29, 45] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [27, 30, 34] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [27, 30, 45] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [27, 34, 45] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [27, 39, 45] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [27, 43, 45] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [29, 30, 33] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [29, 30, 34] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [29, 30, 39] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [29, 30, 43] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [29, 30, 45] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [29, 33, 39] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [29, 39, 45] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [29, 43, 45] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [30, 34, 45] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [30, 39, 45] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 45] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [33, 39, 45] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [39, 43, 45] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  intro h13 h15 h32 h64 h78 h79 h92 h96 h106 h111 h112 h120 h122
  have u13 := negOk (f:=f) (i:=13) (fun eq => h13 ((cell (p:=z) (x:=12) (s:=0) (by decide) (by decide)).mp eq))
  have u15 := posOk (f:=f) (i:=15) ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mpr h15)
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u64 := posOk (f:=f) (i:=64) ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mpr h64)
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u111 := posOk (f:=f) (i:=111) ((cell (p:=z) (x:=46) (s:=1) (by decide) (by decide)).mpr h111)
  have u112 := posOk (f:=f) (i:=112) ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mpr h112)
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u4 := Z141
  have u68 := Z142
  have u42 := (R u106 Z2136 106)
  have u47 := (R u111 Z2401 111)
  have u48 := (R u112 Z2454 112)
  have u53 := Z2719
  have u117 := Z2720
  have u56 := (R u120 Z2859 120)
  have u57 := Z2912
  have u121 := Z2913
  have u128 := (R u64 Z3264 64)
  have good : Claims4 f s26768 := ⟨⟨⟨⟨⟨⟨(R u1 Z9 1),Z3880,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨Z1070,Z5184,Z1070,Z1070⟩,⟨(R u68 Z1854 68),Z6316,(R u68 Z1854 68),(R u68 Z1854 68)⟩,⟨(R u53 Z2758 53),(R Z7244 u92 92),(R u53 Z2758 53),(R u53 Z2758 53)⟩⟩,⟨⟨(R u65 Z214 65),Z4358,(R u65 Z214 65),(R u65 Z214 65)⟩,⟨(R u120 Z1224 120),Z5405,(R u120 Z1224 120),(R u120 Z1224 120)⟩,⟨(R u111 Z2021 111),Z6739,(R u111 Z2021 111),(R u111 Z2021 111)⟩,⟨(R u57 Z2951 57),Z7430,(R u57 Z2951 57),(R u57 Z2951 57)⟩⟩,⟨⟨(R Z462 u42 42),(R Z4752 u78 78),(R Z462 u42 42),(R Z462 u42 42)⟩,⟨Z1478,Z5578,Z1478,Z1478⟩,⟨Z2242,Z6886,Z2242,Z2242⟩,⟨Z3331,(R Z7714 u92 92),Z3331,Z3331⟩⟩,⟨⟨(R (R (R Z805 u78 78) u79 79) u96 96),(R Z4875 u78 78),(R (R (R Z805 u78 78) u79 79) u96 96),(R (R (R Z805 u78 78) u79 79) u96 96)⟩,⟨(R Z1601 u96 96),Z5872,(R Z1601 u96 96),(R Z1601 u96 96)⟩,⟨(R u121 (R u117 Z2551 117) 121),(R Z7053 u13 13),(R u121 (R u117 Z2551 117) 121),(R u121 (R u117 Z2551 117) 121)⟩,Z3613⟩⟩,⟨⟨⟨(R u65 Z33 65),(R Z4030 u78 78),(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z1116,Z5220,Z1116,Z1116⟩,⟨(R u117 Z1911 117),Z6414,(R u117 Z1911 117),(R u117 Z1911 117)⟩,⟨(R u53 Z2817 53),(R Z7297 u13 13),(R u53 Z2817 53),(R u53 Z2817 53)⟩⟩,⟨⟨(R u15 Z290 15),Z4508,(R u15 Z290 15),(R u15 Z290 15)⟩,⟨Z1288,Z5445,Z1288,Z1288⟩,⟨(R u112 Z2071 112),(R (R Z6768 u13 13) u92 92),(R u112 Z2071 112),(R u112 Z2071 112)⟩,⟨(R u121 Z3029 121),Z7459,(R u121 Z3029 121),(R u121 Z3029 121)⟩⟩,⟨⟨(R u4 Z554 4),(R Z4775 u78 78),(R u4 Z554 4),(R u4 Z554 4)⟩,⟨Z1508,Z5679,Z1508,Z1508⟩,⟨(R Z2316 u47 47),Z6913,(R Z2316 u47 47),(R Z2316 u47 47)⟩,⟨Z3385,Z7804,Z3385,Z3385⟩⟩,⟨⟨Z901,Z5064,Z901,Z901⟩,⟨(R u32 Z1620 32),Z6042,(R u32 Z1620 32),(R u32 Z1620 32)⟩,⟨Z2639,Z7098,Z2639,Z2639⟩,Z3718⟩⟩,⟨⟨⟨(R u68 (R u65 Z117 65) 68),Z4186,(R u68 (R u65 Z117 65) 68),(R u68 (R u65 Z117 65) 68)⟩,⟨Z1146,Z5282,Z1146,Z1146⟩,⟨Z1954,(R Z6526 u92 92),Z1954,Z1954⟩,⟨(R u120 Z2895 120),(R (R Z7346 u13 13) u92 92),(R u120 Z2895 120),(R u120 Z2895 120)⟩⟩,⟨⟨(R u4 Z345 4),Z4616,(R u4 Z345 4),(R u4 Z345 4)⟩,⟨Z1346,Z5485,Z1346,Z1346⟩,⟨(R u106 Z2166 106),Z6797,(R u106 Z2166 106),(R u106 Z2166 106)⟩,⟨(R (R Z3099 u122 122) u128 128),Z7570,(R (R Z3099 u122 122) u128 128),(R (R Z3099 u122 122) u128 128)⟩⟩,⟨⟨Z645,(R Z4805 u78 78),Z645,Z645⟩,⟨Z1544,Z5730,Z1544,Z1544⟩,⟨Z2368,Z6938,Z2368,Z2368⟩,Z3488⟩,⟨⟨Z964,Z5099,Z964,Z964⟩,⟨(R Z1734 u42 42),Z6136,(R Z1734 u42 42),(R Z1734 u42 42)⟩,⟨(R u120 Z2699 120),(R Z7176 u13 13),(R u120 Z2699 120),(R u120 Z2699 120)⟩,Z3775⟩⟩,⟨⟨⟨(R u68 Z167 68),Z4258,(R u68 Z167 68),(R u68 Z167 68)⟩,⟨Z1175,Z5318,Z1175,Z1175⟩,⟨Z1976,Z6682,Z1976,Z1976⟩,⟨(R u57 Z2928 57),(R Z7388 u13 13),(R u57 Z2928 57),(R u57 Z2928 57)⟩⟩,⟨⟨Z384,Z4690,Z384,Z384⟩,⟨(R Z1391 u92 92),Z5529,(R Z1391 u92 92),(R Z1391 u92 92)⟩,⟨(R Z2212 u47 47),(R Z6833 u92 92),(R Z2212 u47 47),(R Z2212 u47 47)⟩,⟨(R u64 Z3171 64),(R Z7639 u92 92),(R u64 Z3171 64),(R u64 Z3171 64)⟩⟩,⟨⟨Z672,(R Z4844 u78 78),Z672,Z672⟩,⟨(R u32 (R u15 Z1563 15) 32),Z5826,(R u32 (R u15 Z1563 15) 32),(R u32 (R u15 Z1563 15) 32)⟩,⟨(R u112 (R u111 Z2481 111) 112),Z6995,(R u112 (R u111 Z2481 111) 112),(R u112 (R u111 Z2481 111) 112)⟩,Z3550⟩,⟨⟨(R u68 Z1008 68),Z5146,(R u68 Z1008 68),(R u68 Z1008 68)⟩,⟨Z1815,(R Z6256 u13 13),Z1815,Z1815⟩,⟨(R u117 Z2737 117),Z7197,(R u117 Z2737 117),(R u117 Z2737 117)⟩,Z3835⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3884,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z1090,Z5192,Z1090,Z1090⟩,⟨(R u68 Z1862 68),Z6330,(R u68 Z1862 68),(R u68 Z1862 68)⟩,⟨(R u53 Z2762 53),Z7258,(R u53 Z2762 53),(R u53 Z2762 53)⟩⟩,⟨⟨Z228,Z4368,Z228,Z228⟩,⟨(R u57 Z1242 57),Z5416,(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨(R Z2052 u48 48),Z6750,(R Z2052 u48 48),(R Z2052 u48 48)⟩,⟨(R u57 Z3000 57),(R Z7438 u92 92),(R u57 Z3000 57),(R u57 Z3000 57)⟩⟩,⟨⟨(R u106 Z482 106),(R Z4757 u78 78),(R u106 Z482 106),(R u106 Z482 106)⟩,⟨Z1487,Z5585,Z1487,Z1487⟩,⟨(R u112 (R u106 Z2269 106) 112),Z6895,(R u112 (R u106 Z2269 106) 112),(R u112 (R u106 Z2269 106) 112)⟩,⟨Z3351,Z7734,Z3351,Z3351⟩⟩,⟨⟨(R u65 Z843 65),(R Z4891 u78 78),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R Z1605 u79 79),Z5974,(R Z1605 u79 79),(R Z1605 u79 79)⟩,⟨Z2581,(R Z7059 u13 13),Z2581,Z2581⟩,Z3637⟩⟩,⟨⟨⟨(R u4 (R u1 Z38 1) 4),(R Z4044 u78 78),(R u4 (R u1 Z38 1) 4),(R u4 (R u1 Z38 1) 4)⟩,⟨Z1121,Z5249,Z1121,Z1121⟩,⟨Z1919,Z6442,Z1919,Z1919⟩,⟨(R u53 Z2821 53),(R Z7301 u13 13),(R u53 Z2821 53),(R u53 Z2821 53)⟩⟩,⟨⟨Z317,Z4530,Z317,Z317⟩,⟨Z1302,Z5451,Z1302,Z1302⟩,⟨Z2083,(R Z6775 u13 13),Z2083,Z2083⟩,⟨(R u121 Z3039 121),Z7469,(R u121 Z3039 121),(R u121 Z3039 121)⟩⟩,⟨⟨(R u4 Z561 4),(R Z4781 u78 78),(R u4 Z561 4),(R u4 Z561 4)⟩,⟨(R u32 Z1512 32),Z5697,(R u32 Z1512 32),(R u32 Z1512 32)⟩,⟨(R (R Z2321 u13 13) u47 47),(R Z6922 u13 13),(R (R Z2321 u13 13) u47 47),(R (R Z2321 u13 13) u47 47)⟩,⟨Z3422,Z7835,Z3422,Z3422⟩⟩,⟨⟨Z914,Z5072,Z914,Z914⟩,⟨(R u64 (R u32 Z1624 32) 64),Z6062,(R u64 (R u32 Z1624 32) 64),(R u64 (R u32 Z1624 32) 64)⟩,⟨Z2649,(R Z7119 u92 92),Z2649,Z2649⟩,Z3725⟩⟩,⟨⟨⟨(R u4 Z154 4),Z4198,(R u4 Z154 4),(R u4 Z154 4)⟩,⟨Z1154,Z5287,Z1154,Z1154⟩,⟨Z1962,Z6542,Z1962,Z1962⟩,⟨(R u120 Z2904 120),(R Z7353 u13 13),(R u120 Z2904 120),(R u120 Z2904 120)⟩⟩,⟨⟨(R u4 Z352 4),Z4628,(R u4 Z352 4),(R u4 Z352 4)⟩,⟨Z1363,Z5496,Z1363,Z1363⟩,⟨(R u106 Z2173 106),Z6810,(R u106 Z2173 106),(R u106 Z2173 106)⟩,⟨(R (R Z3103 u92 92) u128 128),(R Z7582 u92 92),(R (R Z3103 u92 92) u128 128),(R (R Z3103 u92 92) u128 128)⟩⟩,⟨⟨(R (R Z649 u78 78) u79 79),(R Z4814 u78 78),(R (R Z649 u78 78) u79 79),(R (R Z649 u78 78) u79 79)⟩,⟨(R (R Z1550 u78 78) u96 96),Z5750,(R (R Z1550 u78 78) u96 96),(R (R Z1550 u78 78) u96 96)⟩,⟨(R u106 Z2380 106),Z6942,(R u106 Z2380 106),(R u106 Z2380 106)⟩,Z3500⟩,⟨⟨Z969,Z5112,Z969,Z969⟩,⟨(R u106 Z1752 106),(R Z6170 u13 13),(R u106 Z1752 106),(R u106 Z1752 106)⟩,⟨(R u120 Z2709 120),(R Z7180 u13 13),(R u120 Z2709 120),(R u120 Z2709 120)⟩,Z3784⟩⟩,⟨⟨⟨(R u68 Z171 68),Z4282,(R u68 Z171 68),(R u68 Z171 68)⟩,⟨Z1179,Z5326,Z1179,Z1179⟩,⟨(R Z2001 u47 47),(R Z6715 u13 13),(R Z2001 u47 47),(R Z2001 u47 47)⟩,⟨(R u121 Z2937 121),(R Z7400 u92 92),(R u121 Z2937 121),(R u121 Z2937 121)⟩⟩,⟨⟨(R u65 Z415 65),Z4702,(R u65 Z415 65),(R u65 Z415 65)⟩,⟨(R u32 Z1401 32),Z5537,(R u32 Z1401 32),(R u32 Z1401 32)⟩,⟨Z2219,Z6839,Z2219,Z2219⟩,⟨(R (R Z3205 u122 122) u128 128),Z7660,(R (R Z3205 u122 122) u128 128),(R (R Z3205 u122 122) u128 128)⟩⟩,⟨⟨(R u15 Z710 15),(R Z4850 u78 78),(R u15 Z710 15),(R u15 Z710 15)⟩,⟨(R u15 Z1567 15),Z5831,(R u15 Z1567 15),(R u15 Z1567 15)⟩,⟨(R u112 (R u111 Z2487 111) 112),Z7004,(R u112 (R u111 Z2487 111) 112),(R u112 (R u111 Z2487 111) 112)⟩,Z3574⟩,⟨⟨(R u53 Z1027 53),Z5160,(R u53 Z1027 53),(R u53 Z1027 53)⟩,⟨(R u4 Z1825 4),(R Z6270 u13 13),(R u4 Z1825 4),(R u4 Z1825 4)⟩,⟨(R u117 Z2741 117),Z7218,(R u117 Z2741 117),(R u117 Z2741 117)⟩,Z3858⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R Z3986 u78 78),(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z1101,Z5208,Z1101,Z1101⟩,⟨(R u53 Z1874 53),(R Z6358 u92 92),(R u53 Z1874 53),(R u53 Z1874 53)⟩,⟨(R u120 (R u117 Z2782 117) 120),Z7266,(R u120 (R u117 Z2782 117) 120),(R u120 (R u117 Z2782 117) 120)⟩⟩,⟨⟨Z251,Z4412,Z251,Z251⟩,⟨(R u121 Z1270 121),Z5422,(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨(R u112 Z2058 112),Z6754,(R u112 Z2058 112),(R u112 Z2058 112)⟩,⟨(R u57 Z3011 57),Z7445,(R u57 Z3011 57),(R u57 Z3011 57)⟩⟩,⟨⟨(R Z540 u79 79),(R Z4763 u78 78),(R Z540 u79 79),(R Z540 u79 79)⟩,⟨Z1498,Z5660,Z1498,Z1498⟩,⟨(R u112 Z2275 112),Z6902,(R u112 Z2275 112),(R u112 Z2275 112)⟩,⟨Z3357,Z7742,Z3357,Z3357⟩⟩,⟨⟨Z864,(R Z4896 u78 78),Z864,Z864⟩,⟨(R u32 Z1611 32),Z5994,(R u32 Z1611 32),(R u32 Z1611 32)⟩,⟨(R Z2607 u122 122),Z7072,(R Z2607 u122 122),(R Z2607 u122 122)⟩,Z3675⟩⟩,⟨⟨⟨(R u68 (R u65 Z64 65) 68),Z4126,(R u68 (R u65 Z64 65) 68),(R u68 (R u65 Z64 65) 68)⟩,⟨Z1125,Z5256,Z1125,Z1125⟩,⟨Z1931,Z6466,Z1931,Z1931⟩,⟨(R u120 (R u117 Z2835 117) 120),(R Z7316 u13 13),(R u120 (R u117 Z2835 117) 120),(R u120 (R u117 Z2835 117) 120)⟩⟩,⟨⟨Z330,Z4546,Z330,Z330⟩,⟨Z1320,Z5456,Z1320,Z1320⟩,⟨(R u121 (R u106 Z2117 106) 121),Z6784,(R u121 (R u106 Z2117 106) 121),(R u121 (R u106 Z2117 106) 121)⟩,⟨Z3052,Z7492,Z3052,Z3052⟩⟩,⟨⟨(R u68 Z574 68),(R Z4794 u78 78),(R u68 Z574 68),(R u68 Z574 68)⟩,⟨(R u32 Z1516 32),Z5706,(R u32 Z1516 32),(R u32 Z1516 32)⟩,⟨(R u111 Z2334 111),(R Z6926 u13 13),(R u111 Z2334 111),(R u111 Z2334 111)⟩,Z3452⟩,⟨⟨Z938,Z5087,Z938,Z938⟩,⟨(R u1 Z1663 1),Z6078,(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨Z2662,(R Z7124 u92 92),Z2662,Z2662⟩,Z3733⟩⟩,⟨⟨⟨(R u68 Z159 68),Z4234,(R u68 Z159 68),(R u68 Z159 68)⟩,⟨Z1160,Z5298,Z1160,Z1160⟩,⟨Z1968,Z6594,Z1968,Z1968⟩,⟨(R (R u120 Z2909 120) u128 128),(R Z7357 u13 13),(R (R u120 Z2909 120) u128 128),(R (R u120 Z2909 120) u128 128)⟩⟩,⟨⟨(R u68 Z366 68),Z4642,(R u68 Z366 68),(R u68 Z366 68)⟩,⟨Z1378,Z5501,Z1378,Z1378⟩,⟨(R (R u106 Z2183 106) u122 122),Z6821,(R (R u106 Z2183 106) u122 122),(R (R u106 Z2183 106) u122 122)⟩,⟨(R u57 (R u53 Z3122 53) 57),Z7597,(R u57 (R u53 Z3122 53) 57),(R u57 (R u53 Z3122 53) 57)⟩⟩,⟨⟨Z664,(R Z4820 u78 78),Z664,Z664⟩,⟨(R u32 Z1555 32),Z5794,(R u32 Z1555 32),(R u32 Z1555 32)⟩,⟨(R u112 (R u111 Z2428 111) 112),Z6967,(R u112 (R u111 Z2428 111) 112),(R u112 (R u111 Z2428 111) 112)⟩,Z3530⟩,⟨⟨(R u4 Z978 4),Z5129,(R u4 Z978 4),(R u4 Z978 4)⟩,⟨Z1782,Z6198,Z1782,Z1782⟩,⟨(R u53 Z2724 53),(R Z7184 u13 13),(R u53 Z2724 53),(R u53 Z2724 53)⟩,Z3792⟩⟩,⟨⟨⟨Z175,Z4306,Z175,Z175⟩,⟨(R u32 Z1184 32),Z5354,(R u32 Z1184 32),(R u32 Z1184 32)⟩,⟨Z2007,Z6725,Z2007,Z2007⟩,⟨(R u121 Z2941 121),Z7411,(R u121 Z2941 121),(R u121 Z2941 121)⟩⟩,⟨⟨(R u65 Z424 65),Z4722,(R u65 Z424 65),(R u65 Z424 65)⟩,⟨Z1469,Z5556,Z1469,Z1469⟩,⟨Z2224,Z6850,Z2224,Z2224⟩,⟨(R Z3237 u47 47),(R Z7688 u92 92),(R Z3237 u47 47),(R Z3237 u47 47)⟩⟩,⟨⟨(R (R u15 (R Z728 u13 13) 15) u47 47),(R Z4856 u78 78),(R (R u15 (R Z728 u13 13) 15) u47 47),(R (R u15 (R Z728 u13 13) 15) u47 47)⟩,⟨Z1571,Z5855,Z1571,Z1571⟩,⟨(R u112 Z2495 112),(R Z7037 u13 13),(R u112 Z2495 112),(R u112 Z2495 112)⟩,Z3581⟩,⟨⟨(R u117 Z1056 117),Z5166,(R u117 Z1056 117),(R u117 Z1056 117)⟩,⟨(R u4 Z1833 4),(R Z6286 u13 13),(R u4 Z1833 4),(R u4 Z1833 4)⟩,⟨(R u117 Z2745 117),Z7229,(R u117 Z2745 117),(R u117 Z2745 117)⟩,Z3868⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),(R Z4005 u78 78),(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z1108,Z5214,Z1108,Z1108⟩,⟨(R u117 Z1903 117),Z6394,(R u117 Z1903 117),(R u117 Z1903 117)⟩,⟨(R u117 Z2786 117),(R Z7293 u13 13),(R u117 Z2786 117),(R u117 Z2786 117)⟩⟩,⟨⟨Z277,Z4420,Z277,Z277⟩,⟨(R u121 Z1277 121),Z5428,(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨(R u120 (R u112 Z2064 112) 120),Z6760,(R u120 (R u112 Z2064 112) 120),(R u120 (R u112 Z2064 112) 120)⟩,⟨(R u57 Z3015 57),Z7454,(R u57 Z3015 57),(R u57 Z3015 57)⟩⟩,⟨⟨(R Z545 u79 79),(R Z4769 u78 78),(R Z545 u79 79),(R Z545 u79 79)⟩,⟨(R u32 Z1502 32),Z5674,(R u32 Z1502 32),(R u32 Z1502 32)⟩,⟨(R u106 Z2284 106),Z6907,(R u106 Z2284 106),(R u106 Z2284 106)⟩,⟨Z3375,Z7778,Z3375,Z3375⟩⟩,⟨⟨Z888,(R Z4903 u78 78),Z888,Z888⟩,⟨(R u64 (R u32 Z1616 32) 64),Z6010,(R u64 (R u32 Z1616 32) 64),(R u64 (R u32 Z1616 32) 64)⟩,⟨Z2613,Z7082,Z2613,Z2613⟩,Z3689⟩⟩,⟨⟨⟨(R u4 (R u1 Z91 1) 4),Z4154,(R u4 (R u1 Z91 1) 4),(R u4 (R u1 Z91 1) 4)⟩,⟨Z1129,Z5262,Z1129,Z1129⟩,⟨Z1942,(R Z6502 u92 92),Z1942,Z1942⟩,⟨(R u117 Z2847 117),(R Z7333 u13 13),(R u117 Z2847 117),(R u117 Z2847 117)⟩⟩,⟨⟨(R u4 Z335 4),Z4598,(R u4 Z335 4),(R u4 Z335 4)⟩,⟨(R (R Z1338 u92 92) u122 122),Z5475,(R (R Z1338 u92 92) u122 122),(R (R Z1338 u92 92) u122 122)⟩,⟨(R u121 Z2125 121),Z6789,(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨(R u64 Z3071 64),Z7510,(R u64 Z3071 64),(R u64 Z3071 64)⟩⟩,⟨⟨(R u68 Z587 68),(R Z4799 u78 78),(R u68 Z587 68),(R u68 Z587 68)⟩,⟨Z1520,Z5722,Z1520,Z1520⟩,⟨Z2348,Z6934,Z2348,Z2348⟩,Z3462⟩,⟨⟨Z954,Z5093,Z954,Z954⟩,⟨(R u65 Z1700 65),Z6114,(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨Z2675,Z7139,Z2675,Z2675⟩,Z3739⟩⟩,⟨⟨⟨(R u68 Z163 68),Z4248,(R u68 Z163 68),(R u68 Z163 68)⟩,⟨Z1165,Z5311,Z1165,Z1165⟩,⟨Z1972,Z6614,Z1972,Z1972⟩,⟨(R u57 Z2917 57),(R Z7366 u13 13),(R u57 Z2917 57),(R u57 Z2917 57)⟩⟩,⟨⟨(R u68 Z373 68),Z4674,(R u68 Z373 68),(R u68 Z373 68)⟩,⟨Z1386,Z5521,Z1386,Z1386⟩,⟨(R (R u106 Z2188 106) u122 122),(R Z6829 u92 92),(R (R u106 Z2188 106) u122 122),(R (R u106 Z2188 106) u122 122)⟩,⟨(R u121 (R u117 Z3148 117) 121),Z7608,(R u121 (R u117 Z3148 117) 121),(R u121 (R u117 Z3148 117) 121)⟩⟩,⟨⟨Z668,(R Z4825 u78 78),Z668,Z668⟩,⟨(R u32 (R u15 Z1559 15) 32),Z5814,(R u32 (R u15 Z1559 15) 32),(R u32 (R u15 Z1559 15) 32)⟩,⟨(R u112 (R u111 Z2433 111) 112),(R Z6982 u92 92),(R u112 (R u111 Z2433 111) 112),(R u112 (R u111 Z2433 111) 112)⟩,Z3538⟩,⟨⟨(R u4 Z990 4),Z5135,(R u4 Z990 4),(R u4 Z990 4)⟩,⟨Z1797,(R Z6238 u13 13),Z1797,Z1797⟩,⟨(R u53 Z2731 53),Z7192,(R u53 Z2731 53),(R u53 Z2731 53)⟩,Z3809⟩⟩,⟨⟨⟨(R u65 Z207 65),Z4326,(R u65 Z207 65),(R u65 Z207 65)⟩,⟨(R u120 Z1212 120),Z5387,(R u120 Z1212 120),(R u120 Z1212 120)⟩,⟨Z2013,(R Z6732 u13 13),Z2013,Z2013⟩,⟨(R (R u121 Z2945 121) u122 122),(R Z7423 u92 92),(R (R u121 Z2945 121) u122 122),(R (R u121 Z2945 121) u122 122)⟩⟩,⟨⟨(R u65 Z431 65),Z4729,(R u65 Z431 65),(R u65 Z431 65)⟩,⟨(R Z1473 u13 13),Z5564,(R Z1473 u13 13),(R Z1473 u13 13)⟩,⟨(R u111 Z2232 111),Z6874,(R u111 Z2232 111),(R u111 Z2232 111)⟩,⟨(R u64 Z3265 64),(R Z7698 u92 92),(R u64 Z3265 64),(R u64 Z3265 64)⟩⟩,⟨⟨(R u15 Z759 15),(R Z4870 u78 78),(R u15 Z759 15),(R u15 Z759 15)⟩,⟨Z1592,Z5862,Z1592,Z1592⟩,⟨(R u57 (R u53 Z2518 53) 57),Z7043,(R u57 (R u53 Z2518 53) 57),(R u57 (R u53 Z2518 53) 57)⟩,Z3593⟩,⟨⟨(R u117 Z1064 117),Z5178,(R u117 Z1064 117),(R u117 Z1064 117)⟩,⟨(R u4 Z1838 4),Z6303,(R u4 Z1838 4),(R u4 Z1838 4)⟩,⟨(R u117 Z2750 117),(R Z7239 u92 92),(R u117 Z2750 117),(R u117 Z2750 117)⟩,Z3876⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z12 1),Z3881,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨Z1076,Z5186,Z1076,Z1076⟩,⟨(R u68 Z1857 68),Z6318,(R u68 Z1857 68),(R u68 Z1857 68)⟩,⟨(R u53 Z2759 53),Z7248,(R u53 Z2759 53),(R u53 Z2759 53)⟩⟩,⟨⟨(R u65 Z218 65),Z4362,(R u65 Z218 65),(R u65 Z218 65)⟩,⟨(R Z1229 u96 96),Z5407,(R Z1229 u96 96),(R Z1229 u96 96)⟩,⟨(R u111 Z2023 111),Z6744,(R u111 Z2023 111),(R u111 Z2023 111)⟩,⟨(R u57 Z2953 57),(R Z7434 u92 92),(R u57 Z2953 57),(R u57 Z2953 57)⟩⟩,⟨⟨(R Z464 u42 42),(R Z4753 u78 78),(R Z464 u42 42),(R Z464 u42 42)⟩,⟨Z1479,Z5579,Z1479,Z1479⟩,⟨(R (R Z2264 u42 42) u48 48),(R Z6890 u92 92),(R (R Z2264 u42 42) u48 48),(R (R Z2264 u42 42) u48 48)⟩,⟨Z3337,(R Z7719 u92 92),Z3337,Z3337⟩⟩,⟨⟨Z811,(R Z4880 u78 78),Z811,Z811⟩,⟨(R (R Z1602 u79 79) u96 96),Z5962,(R (R Z1602 u79 79) u96 96),(R (R Z1602 u79 79) u96 96)⟩,⟨Z2560,(R Z7055 u13 13),Z2560,Z2560⟩,Z3615⟩⟩,⟨⟨⟨(R u65 Z34 65),(R Z4032 u78 78),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z1117,Z5221,Z1117,Z1117⟩,⟨(R u117 Z1913 117),Z6418,(R u117 Z1913 117),(R u117 Z1913 117)⟩,⟨(R u53 Z2818 53),(R Z7298 u13 13),(R u53 Z2818 53),(R u53 Z2818 53)⟩⟩,⟨⟨(R u15 Z301 15),Z4510,(R u15 Z301 15),(R u15 Z301 15)⟩,⟨Z1296,Z5446,Z1296,Z1296⟩,⟨(R u120 Z2072 120),(R Z6769 u13 13),(R u120 Z2072 120),(R u120 Z2072 120)⟩,⟨(R u121 Z3036 121),Z7462,(R u121 Z3036 121),(R u121 Z3036 121)⟩⟩,⟨⟨(R u4 Z555 4),(R Z4776 u78 78),(R u4 Z555 4),(R u4 Z555 4)⟩,⟨Z1509,Z5684,Z1509,Z1509⟩,⟨(R (R Z2318 u13 13) u47 47),(R Z6917 u13 13),(R (R Z2318 u13 13) u47 47),(R (R Z2318 u13 13) u47 47)⟩,⟨Z3412,Z7806,Z3412,Z3412⟩⟩,⟨⟨Z908,Z5067,Z908,Z908⟩,⟨(R u64 (R u32 Z1621 32) 64),(R Z6057 u92 92),(R u64 (R u32 Z1621 32) 64),(R u64 (R u32 Z1621 32) 64)⟩,⟨Z2645,Z7099,Z2645,Z2645⟩,Z3719⟩⟩,⟨⟨⟨(R u68 (R u65 Z118 65) 68),Z4188,(R u68 (R u65 Z118 65) 68),(R u68 (R u65 Z118 65) 68)⟩,⟨Z1150,Z5283,Z1150,Z1150⟩,⟨Z1957,Z6534,Z1957,Z1957⟩,⟨(R u120 Z2897 120),(R (R Z7347 u13 13) u92 92),(R u120 Z2897 120),(R u120 Z2897 120)⟩⟩,⟨⟨(R u4 Z346 4),Z4618,(R u4 Z346 4),(R u4 Z346 4)⟩,⟨Z1347,Z5486,Z1347,Z1347⟩,⟨(R u106 Z2167 106),Z6798,(R u106 Z2167 106),(R u106 Z2167 106)⟩,⟨(R (R (R Z3100 u92 92) u122 122) u128 128),Z7574,(R (R (R Z3100 u92 92) u122 122) u128 128),(R (R (R Z3100 u92 92) u122 122) u128 128)⟩⟩,⟨⟨(R (R Z646 u78 78) u79 79),(R Z4810 u78 78),(R (R Z646 u78 78) u79 79),(R (R Z646 u78 78) u79 79)⟩,⟨(R (R Z1547 u78 78) u96 96),Z5740,(R (R Z1547 u78 78) u96 96),(R (R Z1547 u78 78) u96 96)⟩,⟨(R u112 (R u106 Z2375 106) 112),Z6939,(R u112 (R u106 Z2375 106) 112),(R u112 (R u106 Z2375 106) 112)⟩,Z3489⟩,⟨⟨Z966,Z5100,Z966,Z966⟩,⟨Z1744,Z6138,Z1744,Z1744⟩,⟨(R u120 Z2703 120),(R (R Z7177 u13 13) u92 92),(R u120 Z2703 120),(R u120 Z2703 120)⟩,Z3776⟩⟩,⟨⟨⟨(R u68 Z168 68),Z4266,(R u68 Z168 68),(R u68 Z168 68)⟩,⟨Z1176,Z5319,Z1176,Z1176⟩,⟨Z1977,Z6694,Z1977,Z1977⟩,⟨(R u57 Z2929 57),(R Z7393 u13 13),(R u57 Z2929 57),(R u57 Z2929 57)⟩⟩,⟨⟨Z387,Z4692,Z387,Z387⟩,⟨(R Z1392 u92 92),Z5530,(R Z1392 u92 92),(R Z1392 u92 92)⟩,⟨(R Z2214 u47 47),(R Z6834 u92 92),(R Z2214 u47 47),(R Z2214 u47 47)⟩,⟨(R u64 Z3174 64),Z7648,(R u64 Z3174 64),(R u64 Z3174 64)⟩⟩,⟨⟨(R Z675 u13 13),(R Z4846 u78 78),(R Z675 u13 13),(R Z675 u13 13)⟩,⟨Z1564,Z5827,Z1564,Z1564⟩,⟨(R u112 (R u111 Z2482 111) 112),Z6997,(R u112 (R u111 Z2482 111) 112),(R u112 (R u111 Z2482 111) 112)⟩,Z3563⟩,⟨⟨(R u68 Z1012 68),Z5147,(R u68 Z1012 68),(R u68 Z1012 68)⟩,⟨Z1816,(R Z6260 u13 13),Z1816,Z1816⟩,⟨(R u117 Z2738 117),Z7198,(R u117 Z2738 117),(R u117 Z2738 117)⟩,Z3837⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3885,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z1093,Z5193,Z1093,Z1093⟩,⟨(R u68 Z1863 68),Z6334,(R u68 Z1863 68),(R u68 Z1863 68)⟩,⟨(R u53 Z2763 53),Z7259,(R u53 Z2763 53),(R u53 Z2763 53)⟩⟩,⟨⟨Z248,Z4386,Z248,Z248⟩,⟨(R u57 Z1248 57),Z5417,(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨(R Z2053 u56 56),Z6751,(R Z2053 u56 56),(R Z2053 u56 56)⟩,⟨(R u57 Z3002 57),(R Z7439 u92 92),(R u57 Z3002 57),(R u57 Z3002 57)⟩⟩,⟨⟨(R Z487 u78 78),(R Z4759 u78 78),(R Z487 u78 78),(R Z487 u78 78)⟩,⟨Z1495,Z5586,Z1495,Z1495⟩,⟨(R u106 Z2270 106),Z6896,(R u106 Z2270 106),(R u106 Z2270 106)⟩,⟨Z3352,Z7735,Z3352,Z3352⟩⟩,⟨⟨(R u65 Z845 65),(R Z4892 u78 78),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨(R u32 Z1607 32),Z5982,(R u32 Z1607 32),(R u32 Z1607 32)⟩,⟨Z2582,(R Z7063 u13 13),Z2582,Z2582⟩,Z3647⟩⟩,⟨⟨⟨(R u4 (R u1 Z39 1) 4),(R Z4046 u78 78),(R u4 (R u1 Z39 1) 4),(R u4 (R u1 Z39 1) 4)⟩,⟨Z1122,Z5250,Z1122,Z1122⟩,⟨Z1924,(R Z6450 u92 92),Z1924,Z1924⟩,⟨(R u53 Z2822 53),(R Z7302 u13 13),(R u53 Z2822 53),(R u53 Z2822 53)⟩⟩,⟨⟨Z323,Z4536,Z323,Z323⟩,⟨Z1305,Z5452,Z1305,Z1305⟩,⟨(R u57 Z2095 57),Z6780,(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨(R u121 Z3040 121),Z7474,(R u121 Z3040 121),(R u121 Z3040 121)⟩⟩,⟨⟨(R u4 Z563 4),(R Z4782 u78 78),(R u4 Z563 4),(R u4 Z563 4)⟩,⟨(R u32 Z1513 32),Z5699,(R u32 Z1513 32),(R u32 Z1513 32)⟩,⟨(R u111 Z2322 111),(R Z6923 u13 13),(R u111 Z2322 111),(R u111 Z2322 111)⟩,Z3427⟩,⟨⟨Z915,Z5074,Z915,Z915⟩,⟨(R u64 (R u32 Z1625 32) 64),Z6066,(R u64 (R u32 Z1625 32) 64),(R u64 (R u32 Z1625 32) 64)⟩,⟨Z2659,(R Z7121 u92 92),Z2659,Z2659⟩,Z3727⟩⟩,⟨⟨⟨(R u4 Z156 4),Z4206,(R u4 Z156 4),(R u4 Z156 4)⟩,⟨Z1155,Z5289,Z1155,Z1155⟩,⟨Z1963,Z6546,Z1963,Z1963⟩,⟨(R (R u120 Z2906 120) u128 128),(R Z7354 u13 13),(R (R u120 Z2906 120) u128 128),(R (R u120 Z2906 120) u128 128)⟩⟩,⟨⟨(R u4 Z353 4),Z4632,(R u4 Z353 4),(R u4 Z353 4)⟩,⟨Z1364,Z5497,Z1364,Z1364⟩,⟨(R u106 Z2175 106),(R Z6818 u92 92),(R u106 Z2175 106),(R u106 Z2175 106)⟩,⟨(R (R (R Z3104 u92 92) u122 122) u128 128),(R Z7584 u92 92),(R (R (R Z3104 u92 92) u122 122) u128 128),(R (R (R Z3104 u92 92) u122 122) u128 128)⟩⟩,⟨⟨(R Z650 u78 78),(R Z4815 u78 78),(R Z650 u78 78),(R Z650 u78 78)⟩,⟨(R (R Z1552 u78 78) u96 96),Z5751,(R (R Z1552 u78 78) u96 96),(R (R Z1552 u78 78) u96 96)⟩,⟨(R u112 (R u106 Z2385 106) 112),Z6944,(R u112 (R u106 Z2385 106) 112),(R u112 (R u106 Z2385 106) 112)⟩,Z3505⟩,⟨⟨Z970,Z5113,Z970,Z970⟩,⟨(R u106 Z1755 106),Z6174,(R u106 Z1755 106),(R u106 Z1755 106)⟩,⟨(R u120 Z2710 120),(R Z7181 u13 13),(R u120 Z2710 120),(R u120 Z2710 120)⟩,Z3786⟩⟩,⟨⟨⟨(R u68 Z172 68),Z4290,(R u68 Z172 68),(R u68 Z172 68)⟩,⟨Z1180,Z5337,Z1180,Z1180⟩,⟨(R Z2002 u47 47),Z6716,(R Z2002 u47 47),(R Z2002 u47 47)⟩,⟨(R u121 Z2938 121),Z7401,(R u121 Z2938 121),(R u121 Z2938 121)⟩⟩,⟨⟨(R u65 Z418 65),Z4704,(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R u32 Z1407 32),Z5539,(R u32 Z1407 32),(R u32 Z1407 32)⟩,⟨(R u111 Z2220 111),Z6842,(R u111 Z2220 111),(R u111 Z2220 111)⟩,⟨(R (R Z3206 u122 122) u128 128),Z7661,(R (R Z3206 u122 122) u128 128),(R (R Z3206 u122 122) u128 128)⟩⟩,⟨⟨(R u15 Z711 15),(R Z4851 u78 78),(R u15 Z711 15),(R u15 Z711 15)⟩,⟨Z1568,Z5835,Z1568,Z1568⟩,⟨(R u112 (R u111 Z2489 111) 112),Z7005,(R u112 (R u111 Z2489 111) 112),(R u112 (R u111 Z2489 111) 112)⟩,Z3575⟩,⟨⟨(R u53 Z1032 53),Z5162,(R u53 Z1032 53),(R u53 Z1032 53)⟩,⟨(R u4 Z1827 4),(R Z6274 u13 13),(R u4 Z1827 4),(R u4 Z1827 4)⟩,⟨(R u117 Z2742 117),Z7221,(R u117 Z2742 117),(R u117 Z2742 117)⟩,Z3860⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R Z3990 u78 78),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z1103,Z5210,Z1103,Z1103⟩,⟨(R u53 Z1879 53),Z6362,(R u53 Z1879 53),(R u53 Z1879 53)⟩,⟨(R u120 (R u117 Z2783 117) 120),Z7268,(R u120 (R u117 Z2783 117) 120),(R u120 (R u117 Z2783 117) 120)⟩⟩,⟨⟨Z254,Z4414,Z254,Z254⟩,⟨(R u121 Z1271 121),Z5423,(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨(R u120 Z2059 120),Z6755,(R u120 Z2059 120),(R u120 Z2059 120)⟩,⟨(R u57 Z3012 57),Z7447,(R u57 Z3012 57),(R u57 Z3012 57)⟩⟩,⟨⟨(R Z541 u79 79),(R Z4765 u78 78),(R Z541 u79 79),(R Z541 u79 79)⟩,⟨Z1499,Z5661,Z1499,Z1499⟩,⟨(R u112 (R u106 Z2279 106) 112),Z6904,(R u112 (R u106 Z2279 106) 112),(R u112 (R u106 Z2279 106) 112)⟩,⟨Z3359,Z7744,Z3359,Z3359⟩⟩,⟨⟨Z877,(R Z4897 u78 78),Z877,Z877⟩,⟨(R u32 Z1612 32),Z5998,(R u32 Z1612 32),(R u32 Z1612 32)⟩,⟨(R Z2608 u122 122),Z7073,(R Z2608 u122 122),(R Z2608 u122 122)⟩,Z3683⟩⟩,⟨⟨⟨(R u68 (R u65 Z65 65) 68),Z4130,(R u68 (R u65 Z65 65) 68),(R u68 (R u65 Z65 65) 68)⟩,⟨Z1126,Z5257,Z1126,Z1126⟩,⟨Z1935,Z6470,Z1935,Z1935⟩,⟨(R u120 (R u117 Z2836 117) 120),(R (R Z7321 u13 13) u92 92),(R u120 (R u117 Z2836 117) 120),(R u120 (R u117 Z2836 117) 120)⟩⟩,⟨⟨(R Z332 u79 79),Z4548,(R Z332 u79 79),(R Z332 u79 79)⟩,⟨Z1331,Z5458,Z1331,Z1331⟩,⟨(R u121 (R u106 Z2119 106) 121),Z6785,(R u121 (R u106 Z2119 106) 121),(R u121 (R u106 Z2119 106) 121)⟩,⟨(R u64 Z3065 64),Z7497,(R u64 Z3065 64),(R u64 Z3065 64)⟩⟩,⟨⟨(R u68 Z577 68),(R Z4796 u78 78),(R u68 Z577 68),(R u68 Z577 68)⟩,⟨Z1517,Z5707,Z1517,Z1517⟩,⟨(R u111 Z2336 111),(R Z6927 u13 13),(R u111 Z2336 111),(R u111 Z2336 111)⟩,Z3455⟩,⟨⟨Z940,Z5088,Z940,Z940⟩,⟨(R u65 Z1689 65),Z6082,(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨Z2665,Z7128,Z2665,Z2665⟩,Z3735⟩⟩,⟨⟨⟨(R u68 Z160 68),Z4236,(R u68 Z160 68),(R u68 Z160 68)⟩,⟨Z1161,Z5302,Z1161,Z1161⟩,⟨Z1969,Z6602,Z1969,Z1969⟩,⟨(R (R u120 Z2910 120) u128 128),(R Z7358 u13 13),(R (R u120 Z2910 120) u128 128),(R (R u120 Z2910 120) u128 128)⟩⟩,⟨⟨(R u68 Z367 68),Z4644,(R u68 Z367 68),(R u68 Z367 68)⟩,⟨Z1379,Z5506,Z1379,Z1379⟩,⟨(R (R u106 Z2185 106) u122 122),Z6823,(R (R u106 Z2185 106) u122 122),(R (R u106 Z2185 106) u122 122)⟩,⟨(R u57 (R u53 Z3123 53) 57),Z7599,(R u57 (R u53 Z3123 53) 57),(R u57 (R u53 Z3123 53) 57)⟩⟩,⟨⟨Z665,(R Z4821 u78 78),Z665,Z665⟩,⟨(R u32 (R u15 Z1556 15) 32),Z5795,(R u32 (R u15 Z1556 15) 32),(R u32 (R u15 Z1556 15) 32)⟩,⟨(R u112 (R u111 Z2429 111) 112),Z6973,(R u112 (R u111 Z2429 111) 112),(R u112 (R u111 Z2429 111) 112)⟩,Z3531⟩,⟨⟨(R u4 Z982 4),Z5130,(R u4 Z982 4),(R u4 Z982 4)⟩,⟨Z1788,Z6202,Z1788,Z1788⟩,⟨(R u53 Z2725 53),Z7189,(R u53 Z2725 53),(R u53 Z2725 53)⟩,Z3801⟩⟩,⟨⟨⟨(R u1 Z176 1),Z4310,(R u1 Z176 1),(R u1 Z176 1)⟩,⟨(R u32 Z1196 32),Z5360,(R u32 Z1196 32),(R u32 Z1196 32)⟩,⟨(R u111 Z2008 111),Z6726,(R u111 Z2008 111),(R u111 Z2008 111)⟩,⟨(R u121 Z2942 121),(R Z7412 u92 92),(R u121 Z2942 121),(R u121 Z2942 121)⟩⟩,⟨⟨(R u65 Z427 65),Z4724,(R u65 Z427 65),(R u65 Z427 65)⟩,⟨(R Z1470 u13 13),Z5557,(R Z1470 u13 13),(R Z1470 u13 13)⟩,⟨Z2225,Z6852,Z2225,Z2225⟩,⟨(R u111 Z3256 111),(R Z7690 u92 92),(R u111 Z3256 111),(R u111 Z3256 111)⟩⟩,⟨⟨(R (R u15 (R Z729 u13 13) 15) u47 47),(R Z4857 u78 78),(R (R u15 (R Z729 u13 13) 15) u47 47),(R (R u15 (R Z729 u13 13) 15) u47 47)⟩,⟨(R u15 Z1572 15),Z5856,(R u15 Z1572 15),(R u15 Z1572 15)⟩,⟨(R u112 Z2498 112),Z7038,(R u112 Z2498 112),(R u112 Z2498 112)⟩,Z3585⟩,⟨⟨(R u117 Z1058 117),Z5169,(R u117 Z1058 117),(R u117 Z1058 117)⟩,⟨(R u4 Z1834 4),Z6294,(R u4 Z1834 4),(R u4 Z1834 4)⟩,⟨(R u117 Z2747 117),Z7230,(R u117 Z2747 117),(R u117 Z2747 117)⟩,Z3873⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),(R Z4008 u78 78),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z1110,Z5216,Z1110,Z1110⟩,⟨(R u117 Z1905 117),Z6402,(R u117 Z1905 117),(R u117 Z1905 117)⟩,⟨(R u117 Z2787 117),(R Z7294 u13 13),(R u117 Z2787 117),(R u117 Z2787 117)⟩⟩,⟨⟨(R Z279 u78 78),Z4490,(R Z279 u78 78),(R Z279 u78 78)⟩,⟨(R u121 Z1279 121),Z5429,(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨(R u120 Z2066 120),Z6762,(R u120 Z2066 120),(R u120 Z2066 120)⟩,⟨(R u121 Z3026 121),Z7455,(R u121 Z3026 121),(R u121 Z3026 121)⟩⟩,⟨⟨Z546,(R Z4770 u78 78),Z546,Z546⟩,⟨(R u32 Z1503 32),Z5675,(R u32 Z1503 32),(R u32 Z1503 32)⟩,⟨(R u112 Z2285 112),Z6908,(R u112 Z2285 112),(R u112 Z2285 112)⟩,⟨Z3376,Z7783,Z3376,Z3376⟩⟩,⟨⟨Z895,Z5058,Z895,Z895⟩,⟨(R u32 Z1617 32),Z6014,(R u32 Z1617 32),(R u32 Z1617 32)⟩,⟨Z2623,Z7086,Z2623,Z2623⟩,Z3690⟩⟩,⟨⟨⟨(R u4 (R u1 Z92 1) 4),Z4170,(R u4 (R u1 Z92 1) 4),(R u4 (R u1 Z92 1) 4)⟩,⟨Z1134,Z5266,Z1134,Z1134⟩,⟨Z1948,(R Z6506 u92 92),Z1948,Z1948⟩,⟨(R u117 Z2848 117),(R Z7339 u13 13),(R u117 Z2848 117),(R u117 Z2848 117)⟩⟩,⟨⟨(R u4 Z339 4),Z4604,(R u4 Z339 4),(R u4 Z339 4)⟩,⟨(R Z1339 u122 122),Z5478,(R Z1339 u122 122),(R Z1339 u122 122)⟩,⟨(R u121 Z2126 121),Z6793,(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨Z3072,(R Z7512 u92 92),Z3072,Z3072⟩⟩,⟨⟨(R u68 Z590 68),(R Z4801 u78 78),(R u68 Z590 68),(R u68 Z590 68)⟩,⟨Z1531,Z5723,Z1531,Z1531⟩,⟨Z2356,(R Z6935 u92 92),Z2356,Z2356⟩,Z3464⟩,⟨⟨Z956,Z5094,Z956,Z956⟩,⟨(R u65 Z1703 65),(R Z6126 u92 92),(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨Z2680,Z7141,Z2680,Z2680⟩,Z3741⟩⟩,⟨⟨⟨(R u68 Z164 68),Z4250,(R u68 Z164 68),(R u68 Z164 68)⟩,⟨Z1169,Z5312,Z1169,Z1169⟩,⟨Z1973,Z6622,Z1973,Z1973⟩,⟨(R u57 Z2918 57),(R Z7373 u13 13),(R u57 Z2918 57),(R u57 Z2918 57)⟩⟩,⟨⟨(R u68 Z377 68),Z4676,(R u68 Z377 68),(R u68 Z377 68)⟩,⟨(R Z1388 u92 92),Z5523,(R Z1388 u92 92),(R Z1388 u92 92)⟩,⟨Z2189,(R Z6830 u92 92),Z2189,Z2189⟩,⟨(R u121 (R u117 Z3149 117) 121),Z7623,(R u121 (R u117 Z3149 117) 121),(R u121 (R u117 Z3149 117) 121)⟩⟩,⟨⟨Z669,(R Z4838 u78 78),Z669,Z669⟩,⟨(R u32 Z1560 32),Z5815,(R u32 Z1560 32),(R u32 Z1560 32)⟩,⟨(R u112 (R u111 Z2435 111) 112),(R Z6983 u92 92),(R u112 (R u111 Z2435 111) 112),(R u112 (R u111 Z2435 111) 112)⟩,Z3539⟩,⟨⟨(R u68 Z999 68),Z5137,(R u68 Z999 68),(R u68 Z999 68)⟩,⟨Z1803,(R Z6242 u13 13),Z1803,Z1803⟩,⟨(R u53 Z2732 53),Z7193,(R u53 Z2732 53),(R u53 Z2732 53)⟩,Z3823⟩⟩,⟨⟨⟨(R u65 Z208 65),Z4328,(R u65 Z208 65),(R u65 Z208 65)⟩,⟨(R u120 Z1215 120),Z5394,(R u120 Z1215 120),(R u120 Z1215 120)⟩,⟨(R u111 Z2014 111),Z6733,(R u111 Z2014 111),(R u111 Z2014 111)⟩,⟨(R u57 Z2947 57),Z7424,(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨Z436,Z4730,Z436,Z436⟩,⟨Z1474,Z5565,Z1474,Z1474⟩,⟨(R u111 Z2233 111),Z6876,(R u111 Z2233 111),(R u111 Z2233 111)⟩,⟨(R u64 (R u32 Z3268 32) 64),(R Z7699 u92 92),(R u64 (R u32 Z3268 32) 64),(R u64 (R u32 Z3268 32) 64)⟩⟩,⟨⟨(R u15 Z760 15),(R Z4871 u78 78),(R u15 Z760 15),(R u15 Z760 15)⟩,⟨Z1594,Z5866,Z1594,Z1594⟩,⟨(R u121 (R u117 Z2538 117) 121),Z7044,(R u121 (R u117 Z2538 117) 121),(R u121 (R u117 Z2538 117) 121)⟩,Z3594⟩,⟨⟨(R u117 Z1065 117),Z5180,(R u117 Z1065 117),(R u117 Z1065 117)⟩,⟨(R u68 Z1848 68),(R Z6306 u92 92),(R u68 Z1848 68),(R u68 Z1848 68)⟩,⟨(R u117 Z2751 117),(R Z7241 u92 92),(R u117 Z2751 117),(R u117 Z2751 117)⟩,Z3877⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z14 1),Z3882,(R u1 Z14 1),(R u1 Z14 1)⟩,⟨Z1082,Z5190,Z1082,Z1082⟩,⟨(R u68 Z1859 68),Z6322,(R u68 Z1859 68),(R u68 Z1859 68)⟩,⟨(R u53 Z2760 53),Z7251,(R u53 Z2760 53),(R u53 Z2760 53)⟩⟩,⟨⟨(R u65 Z219 65),Z4364,(R u65 Z219 65),(R u65 Z219 65)⟩,⟨Z1235,Z5411,Z1235,Z1235⟩,⟨Z2026,(R Z6748 u13 13),Z2026,Z2026⟩,⟨(R u57 Z2955 57),(R Z7435 u92 92),(R u57 Z2955 57),(R u57 Z2955 57)⟩⟩,⟨⟨(R Z466 u42 42),(R Z4754 u78 78),(R Z466 u42 42),(R Z466 u42 42)⟩,⟨Z1481,Z5580,Z1481,Z1481⟩,⟨(R Z2266 u42 42),Z6891,(R Z2266 u42 42),(R Z2266 u42 42)⟩,⟨Z3339,(R Z7723 u92 92),Z3339,Z3339⟩⟩,⟨⟨(R u1 Z814 1),(R Z4881 u78 78),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R (R Z1603 u79 79) u96 96),(R Z5968 u13 13),(R (R Z1603 u79 79) u96 96),(R (R Z1603 u79 79) u96 96)⟩,⟨Z2576,(R (R Z7057 u13 13) u92 92),Z2576,Z2576⟩,Z3619⟩⟩,⟨⟨⟨(R u4 (R u1 Z36 1) 4),(R Z4038 u78 78),(R u4 (R u1 Z36 1) 4),(R u4 (R u1 Z36 1) 4)⟩,⟨Z1118,Z5234,Z1118,Z1118⟩,⟨(R u117 Z1914 117),Z6422,(R u117 Z1914 117),(R u117 Z1914 117)⟩,⟨(R u53 Z2819 53),(R Z7299 u13 13),(R u53 Z2819 53),(R u53 Z2819 53)⟩⟩,⟨⟨Z304,Z4512,Z304,Z304⟩,⟨Z1299,Z5448,Z1299,Z1299⟩,⟨(R u120 (R u112 Z2073 112) 120),(R Z6770 u13 13),(R u120 (R u112 Z2073 112) 120),(R u120 (R u112 Z2073 112) 120)⟩,⟨(R u121 Z3037 121),Z7464,(R u121 Z3037 121),(R u121 Z3037 121)⟩⟩,⟨⟨(R u4 Z557 4),(R Z4778 u78 78),(R u4 Z557 4),(R u4 Z557 4)⟩,⟨Z1510,Z5685,Z1510,Z1510⟩,⟨(R (R Z2319 u13 13) u47 47),(R Z6920 u13 13),(R (R Z2319 u13 13) u47 47),(R (R Z2319 u13 13) u47 47)⟩,⟨Z3415,Z7810,Z3415,Z3415⟩⟩,⟨⟨Z911,Z5070,Z911,Z911⟩,⟨(R u64 (R u32 Z1622 32) 64),(R Z6058 u92 92),(R u64 (R u32 Z1622 32) 64),(R u64 (R u32 Z1622 32) 64)⟩,⟨Z2647,Z7108,Z2647,Z2647⟩,Z3721⟩⟩,⟨⟨⟨(R u4 Z152 4),Z4190,(R u4 Z152 4),(R u4 Z152 4)⟩,⟨Z1151,Z5284,Z1151,Z1151⟩,⟨Z1959,Z6536,Z1959,Z1959⟩,⟨(R u120 Z2898 120),(R (R Z7348 u13 13) u92 92),(R u120 Z2898 120),(R u120 Z2898 120)⟩⟩,⟨⟨(R u4 Z347 4),Z4620,(R u4 Z347 4),(R u4 Z347 4)⟩,⟨Z1349,Z5487,Z1349,Z1349⟩,⟨(R u106 Z2169 106),Z6806,(R u106 Z2169 106),(R u106 Z2169 106)⟩,⟨(R (R (R Z3101 u92 92) u122 122) u128 128),(R Z7579 u92 92),(R (R (R Z3101 u92 92) u122 122) u128 128),(R (R (R Z3101 u92 92) u122 122) u128 128)⟩⟩,⟨⟨(R (R Z647 u78 78) u79 79),(R Z4811 u78 78),(R (R Z647 u78 78) u79 79),(R (R Z647 u78 78) u79 79)⟩,⟨(R Z1548 u96 96),Z5742,(R Z1548 u96 96),(R Z1548 u96 96)⟩,⟨(R u112 Z2376 112),Z6940,(R u112 Z2376 112),(R u112 Z2376 112)⟩,Z3493⟩,⟨⟨Z967,Z5101,Z967,Z967⟩,⟨(R u106 Z1749 106),Z6156,(R u106 Z1749 106),(R u106 Z1749 106)⟩,⟨(R u120 Z2704 120),(R Z7178 u13 13),(R u120 Z2704 120),(R u120 Z2704 120)⟩,Z3778⟩⟩,⟨⟨⟨(R u68 Z169 68),Z4270,(R u68 Z169 68),(R u68 Z169 68)⟩,⟨Z1177,Z5324,Z1177,Z1177⟩,⟨Z1984,Z6713,Z1984,Z1984⟩,⟨(R u121 Z2935 121),Z7398,(R u121 Z2935 121),(R u121 Z2935 121)⟩⟩,⟨⟨(R u1 Z389 1),Z4698,(R u1 Z389 1),(R u1 Z389 1)⟩,⟨Z1393,Z5531,Z1393,Z1393⟩,⟨(R Z2215 u47 47),(R Z6835 u92 92),(R Z2215 u47 47),(R Z2215 u47 47)⟩,⟨Z3183,Z7650,Z3183,Z3183⟩⟩,⟨⟨(R Z676 u13 13),(R Z4847 u78 78),(R Z676 u13 13),(R Z676 u13 13)⟩,⟨(R u15 Z1565 15),Z5829,(R u15 Z1565 15),(R u15 Z1565 15)⟩,⟨(R u112 (R u111 Z2484 111) 112),Z7002,(R u112 (R u111 Z2484 111) 112),(R u112 (R u111 Z2484 111) 112)⟩,Z3566⟩,⟨⟨(R u68 Z1015 68),Z5157,(R u68 Z1015 68),(R u68 Z1015 68)⟩,⟨Z1817,(R Z6262 u13 13),Z1817,Z1817⟩,⟨(R u117 Z2739 117),Z7200,(R u117 Z2739 117),(R u117 Z2739 117)⟩,Z3841⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3886,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z1098,Z5205,Z1098,Z1098⟩,⟨(R u68 Z1864 68),Z6336,(R u68 Z1864 68),(R u68 Z1864 68)⟩,⟨(R u120 (R u117 Z2780 117) 120),Z7260,(R u120 (R u117 Z2780 117) 120),(R u120 (R u117 Z2780 117) 120)⟩⟩,⟨⟨Z249,Z4398,Z249,Z249⟩,⟨(R u121 Z1265 121),Z5419,(R u121 Z1265 121),(R u121 Z1265 121)⟩,⟨(R (R Z2055 u48 48) u56 56),Z6752,(R (R Z2055 u48 48) u56 56),(R (R Z2055 u48 48) u56 56)⟩,⟨(R u57 Z3003 57),(R Z7440 u92 92),(R u57 Z3003 57),(R u57 Z3003 57)⟩⟩,⟨⟨(R u15 Z512 15),(R Z4760 u78 78),(R u15 Z512 15),(R u15 Z512 15)⟩,⟨Z1496,Z5654,Z1496,Z1496⟩,⟨(R u106 Z2271 106),Z6897,(R u106 Z2271 106),(R u106 Z2271 106)⟩,⟨Z3353,Z7736,Z3353,Z3353⟩⟩,⟨⟨(R u65 Z851 65),(R Z4893 u78 78),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨(R u32 Z1609 32),(R Z5986 u92 92),(R u32 Z1609 32),(R u32 Z1609 32)⟩,⟨Z2598,(R Z7064 u13 13),Z2598,Z2598⟩,Z3651⟩⟩,⟨⟨⟨(R u68 (R u65 Z62 65) 68),(R Z4048 u78 78),(R u68 (R u65 Z62 65) 68),(R u68 (R u65 Z62 65) 68)⟩,⟨Z1123,Z5253,Z1123,Z1123⟩,⟨Z1925,Z6458,Z1925,Z1925⟩,⟨(R u120 (R u117 Z2833 117) 120),(R Z7303 u13 13),(R u120 (R u117 Z2833 117) 120),(R u120 (R u117 Z2833 117) 120)⟩⟩,⟨⟨(R Z328 u79 79),Z4542,(R Z328 u79 79),(R Z328 u79 79)⟩,⟨Z1310,Z5453,Z1310,Z1310⟩,⟨(R u121 (R u106 Z2112 106) 121),(R Z6782 u92 92),(R u121 (R u106 Z2112 106) 121),(R u121 (R u106 Z2112 106) 121)⟩,⟨(R u121 Z3041 121),Z7475,(R u121 Z3041 121),(R u121 Z3041 121)⟩⟩,⟨⟨(R u4 Z564 4),(R Z4783 u78 78),(R u4 Z564 4),(R u4 Z564 4)⟩,⟨(R u32 Z1514 32),Z5700,(R u32 Z1514 32),(R u32 Z1514 32)⟩,⟨(R u111 Z2325 111),(R Z6924 u13 13),(R u111 Z2325 111),(R u111 Z2325 111)⟩,Z3430⟩,⟨⟨Z917,Z5085,Z917,Z917⟩,⟨(R u64 (R u32 Z1626 32) 64),Z6070,(R u64 (R u32 Z1626 32) 64),(R u64 (R u32 Z1626 32) 64)⟩,⟨Z2660,(R Z7122 u92 92),Z2660,Z2660⟩,Z3729⟩⟩,⟨⟨⟨(R u4 Z157 4),Z4220,(R u4 Z157 4),(R u4 Z157 4)⟩,⟨Z1157,Z5290,Z1157,Z1157⟩,⟨Z1965,Z6554,Z1965,Z1965⟩,⟨(R (R u120 Z2907 120) u128 128),(R Z7355 u13 13),(R (R u120 Z2907 120) u128 128),(R (R u120 Z2907 120) u128 128)⟩⟩,⟨⟨(R u68 Z361 68),Z4638,(R u68 Z361 68),(R u68 Z361 68)⟩,⟨Z1366,Z5498,Z1366,Z1366⟩,⟨(R u106 Z2177 106),Z6819,(R u106 Z2177 106),(R u106 Z2177 106)⟩,⟨(R u57 (R u53 Z3110 53) 57),(R Z7586 u92 92),(R u57 (R u53 Z3110 53) 57),(R u57 (R u53 Z3110 53) 57)⟩⟩,⟨⟨(R Z651 u79 79),(R Z4817 u78 78),(R Z651 u79 79),(R Z651 u79 79)⟩,⟨Z1553,Z5752,Z1553,Z1553⟩,⟨(R u112 (R u106 Z2386 106) 112),Z6950,(R u112 (R u106 Z2386 106) 112),(R u112 (R u106 Z2386 106) 112)⟩,Z3527⟩,⟨⟨(R u4 Z973 4),Z5114,(R u4 Z973 4),(R u4 Z973 4)⟩,⟨Z1761,Z6182,Z1761,Z1761⟩,⟨Z2716,(R Z7182 u13 13),Z2716,Z2716⟩,Z3787⟩⟩,⟨⟨⟨(R u68 Z173 68),Z4294,(R u68 Z173 68),(R u68 Z173 68)⟩,⟨Z1181,Z5338,Z1181,Z1181⟩,⟨(R Z2003 u47 47),Z6721,(R Z2003 u47 47),(R Z2003 u47 47)⟩,⟨(R u121 Z2939 121),Z7402,(R u121 Z2939 121),(R u121 Z2939 121)⟩⟩,⟨⟨(R u65 Z421 65),Z4706,(R u65 Z421 65),(R u65 Z421 65)⟩,⟨Z1418,Z5540,Z1418,Z1418⟩,⟨(R u111 Z2221 111),Z6844,(R u111 Z2221 111),(R u111 Z2221 111)⟩,⟨(R (R Z3207 u122 122) u128 128),Z7663,(R (R Z3207 u122 122) u128 128),(R (R Z3207 u122 122) u128 128)⟩⟩,⟨⟨(R u15 Z713 15),(R Z4853 u78 78),(R u15 Z713 15),(R u15 Z713 15)⟩,⟨(R u15 Z1569 15),Z5836,(R u15 Z1569 15),(R u15 Z1569 15)⟩,⟨(R u112 Z2491 112),Z7012,(R u112 Z2491 112),(R u112 Z2491 112)⟩,Z3577⟩,⟨⟨(R u53 Z1038 53),Z5163,(R u53 Z1038 53),(R u53 Z1038 53)⟩,⟨(R u4 Z1828 4),(R Z6278 u13 13),(R u4 Z1828 4),(R u4 Z1828 4)⟩,⟨(R u117 Z2743 117),Z7223,(R u117 Z2743 117),(R u117 Z2743 117)⟩,Z3861⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R Z3994 u78 78),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z1104,Z5211,Z1104,Z1104⟩,⟨(R u53 Z1885 53),Z6370,(R u53 Z1885 53),(R u53 Z1885 53)⟩,⟨(R u117 Z2784 117),Z7274,(R u117 Z2784 117),(R u117 Z2784 117)⟩⟩,⟨⟨(R Z275 u78 78),Z4416,(R Z275 u78 78),(R Z275 u78 78)⟩,⟨(R u121 Z1274 121),Z5425,(R u121 Z1274 121),(R u121 Z1274 121)⟩,⟨Z2060,Z6756,Z2060,Z2060⟩,⟨(R u57 Z3013 57),Z7449,(R u57 Z3013 57),(R u57 Z3013 57)⟩⟩,⟨⟨Z543,(R Z4766 u78 78),Z543,Z543⟩,⟨Z1500,Z5662,Z1500,Z1500⟩,⟨(R u112 (R u106 Z2280 106) 112),Z6905,(R u112 (R u106 Z2280 106) 112),(R u112 (R u106 Z2280 106) 112)⟩,⟨Z3372,Z7755,Z3372,Z3372⟩⟩,⟨⟨Z882,(R Z4901 u78 78),Z882,Z882⟩,⟨(R u64 (R u32 Z1613 32) 64),Z6002,(R u64 (R u32 Z1613 32) 64),(R u64 (R u32 Z1613 32) 64)⟩,⟨Z2609,Z7076,Z2609,Z2609⟩,Z3684⟩⟩,⟨⟨⟨(R u4 (R u1 Z89 1) 4),Z4134,(R u4 (R u1 Z89 1) 4),(R u4 (R u1 Z89 1) 4)⟩,⟨Z1127,Z5259,Z1127,Z1127⟩,⟨Z1937,(R Z6494 u92 92),Z1937,Z1937⟩,⟨(R u117 Z2843 117),(R Z7328 u13 13),(R u117 Z2843 117),(R u117 Z2843 117)⟩⟩,⟨⟨(R Z333 u79 79),Z4550,(R Z333 u79 79),(R Z333 u79 79)⟩,⟨(R (R Z1336 u92 92) u122 122),Z5461,(R (R Z1336 u92 92) u122 122),(R (R Z1336 u92 92) u122 122)⟩,⟨(R u121 Z2121 121),Z6786,(R u121 Z2121 121),(R u121 Z2121 121)⟩,⟨(R u64 Z3069 64),(R Z7501 u92 92),(R u64 Z3069 64),(R u64 Z3069 64)⟩⟩,⟨⟨(R u68 Z581 68),(R Z4797 u78 78),(R u68 Z581 68),(R u68 Z581 68)⟩,⟨Z1518,Z5719,Z1518,Z1518⟩,⟨Z2339,(R Z6928 u13 13),Z2339,Z2339⟩,Z3456⟩,⟨⟨Z941,Z5090,Z941,Z941⟩,⟨(R u65 Z1692 65),(R Z6106 u13 13),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨Z2666,Z7133,Z2666,Z2666⟩,Z3737⟩⟩,⟨⟨⟨(R u68 Z161 68),Z4242,(R u68 Z161 68),(R u68 Z161 68)⟩,⟨Z1163,Z5304,Z1163,Z1163⟩,⟨Z1970,Z6606,Z1970,Z1970⟩,⟨(R (R u120 Z2911 120) u128 128),(R Z7364 u13 13),(R (R u120 Z2911 120) u128 128),(R (R u120 Z2911 120) u128 128)⟩⟩,⟨⟨(R u68 Z371 68),Z4646,(R u68 Z371 68),(R u68 Z371 68)⟩,⟨Z1384,Z5507,Z1384,Z1384⟩,⟨(R (R u106 Z2186 106) u122 122),Z6825,(R (R u106 Z2186 106) u122 122),(R (R u106 Z2186 106) u122 122)⟩,⟨(R u121 (R u117 Z3136 117) 121),Z7600,(R u121 (R u117 Z3136 117) 121),(R u121 (R u117 Z3136 117) 121)⟩⟩,⟨⟨Z666,(R Z4823 u78 78),Z666,Z666⟩,⟨(R u32 Z1557 32),Z5808,(R u32 Z1557 32),(R u32 Z1557 32)⟩,⟨(R u112 (R u111 Z2430 111) 112),Z6976,(R u112 (R u111 Z2430 111) 112),(R u112 (R u111 Z2430 111) 112)⟩,Z3533⟩,⟨⟨(R u4 Z984 4),Z5132,(R u4 Z984 4),(R u4 Z984 4)⟩,⟨Z1789,(R Z6234 u13 13),Z1789,Z1789⟩,⟨(R u53 Z2728 53),Z7190,(R u53 Z2728 53),(R u53 Z2728 53)⟩,Z3806⟩⟩,⟨⟨⟨(R u65 Z202 65),Z4312,(R u65 Z202 65),(R u65 Z202 65)⟩,⟨(R Z1205 u56 56),Z5368,(R Z1205 u56 56),(R Z1205 u56 56)⟩,⟨Z2010,Z6727,Z2010,Z2010⟩,⟨(R u121 Z2943 121),Z7414,(R u121 Z2943 121),(R u121 Z2943 121)⟩⟩,⟨⟨(R u65 Z428 65),Z4726,(R u65 Z428 65),(R u65 Z428 65)⟩,⟨(R Z1471 u13 13),Z5561,(R Z1471 u13 13),(R Z1471 u13 13)⟩,⟨(R u111 Z2226 111),Z6854,(R u111 Z2226 111),(R u111 Z2226 111)⟩,⟨(R u111 Z3257 111),(R Z7692 u92 92),(R u111 Z3257 111),(R u111 Z3257 111)⟩⟩,⟨⟨(R (R u15 Z730 15) u47 47),(R Z4858 u78 78),(R (R u15 Z730 15) u47 47),(R (R u15 Z730 15) u47 47)⟩,⟨(R u15 Z1573 15),Z5860,(R u15 Z1573 15),(R u15 Z1573 15)⟩,⟨(R (R u112 Z2506 112) u128 128),Z7040,(R (R u112 Z2506 112) u128 128),(R (R u112 Z2506 112) u128 128)⟩,Z3589⟩,⟨⟨(R u117 Z1059 117),Z5170,(R u117 Z1059 117),(R u117 Z1059 117)⟩,⟨(R u4 Z1836 4),Z6298,(R u4 Z1836 4),(R u4 Z1836 4)⟩,⟨(R u117 Z2748 117),Z7232,(R u117 Z2748 117),(R u117 Z2748 117)⟩,Z3874⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),(R Z4016 u78 78),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z1113,Z5217,Z1113,Z1113⟩,⟨(R u117 Z1907 117),(R Z6406 u92 92),(R u117 Z1907 117),(R u117 Z1907 117)⟩,⟨(R u117 Z2788 117),(R Z7295 u13 13),(R u117 Z2788 117),(R u117 Z2788 117)⟩⟩,⟨⟨(R Z280 u78 78),Z4502,(R Z280 u78 78),(R Z280 u78 78)⟩,⟨(R u121 Z1280 121),Z5430,(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨(R u112 Z2067 112),(R Z6764 u13 13),(R u112 Z2067 112),(R u112 Z2067 112)⟩,⟨(R u121 Z3027 121),Z7456,(R u121 Z3027 121),(R u121 Z3027 121)⟩⟩,⟨⟨(R u4 Z548 4),(R Z4772 u78 78),(R u4 Z548 4),(R u4 Z548 4)⟩,⟨(R u32 Z1504 32),Z5677,(R u32 Z1504 32),(R u32 Z1504 32)⟩,⟨(R u112 Z2287 112),Z6911,(R u112 Z2287 112),(R u112 Z2287 112)⟩,⟨Z3382,Z7799,Z3382,Z3382⟩⟩,⟨⟨Z897,Z5061,Z897,Z897⟩,⟨(R u32 Z1618 32),Z6022,(R u32 Z1618 32),(R u32 Z1618 32)⟩,⟨Z2634,Z7095,Z2634,Z2634⟩,Z3691⟩⟩,⟨⟨⟨(R u68 (R u65 Z115 65) 68),Z4178,(R u68 (R u65 Z115 65) 68),(R u68 (R u65 Z115 65) 68)⟩,⟨Z1135,Z5277,Z1135,Z1135⟩,⟨Z1949,(R Z6510 u92 92),Z1949,Z1949⟩,⟨(R u120 Z2891 120),(R (R Z7343 u13 13) u92 92),(R u120 Z2891 120),(R u120 Z2891 120)⟩⟩,⟨⟨(R u4 Z340 4),Z4612,(R u4 Z340 4),(R u4 Z340 4)⟩,⟨(R (R Z1340 u92 92) u122 122),Z5479,(R (R Z1340 u92 92) u122 122),(R (R Z1340 u92 92) u122 122)⟩,⟨(R u121 Z2128 121),Z6794,(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨Z3076,(R Z7515 u92 92),Z3076,Z3076⟩⟩,⟨⟨(R Z595 u92 92),(R Z4802 u78 78),(R Z595 u92 92),(R Z595 u92 92)⟩,⟨Z1533,Z5727,Z1533,Z1533⟩,⟨Z2357,Z6936,Z2357,Z2357⟩,Z3465⟩,⟨⟨Z958,Z5096,Z958,Z958⟩,⟨Z1706,Z6130,Z1706,Z1706⟩,⟨(R u120 Z2693 120),Z7143,(R u120 Z2693 120),(R u120 Z2693 120)⟩,Z3756⟩⟩,⟨⟨⟨(R u68 Z165 68),Z4252,(R u68 Z165 68),(R u68 Z165 68)⟩,⟨Z1172,Z5313,Z1172,Z1172⟩,⟨Z1974,Z6654,Z1974,Z1974⟩,⟨(R u57 Z2921 57),(R Z7379 u13 13),(R u57 Z2921 57),(R u57 Z2921 57)⟩⟩,⟨⟨(R u68 Z378 68),Z4682,(R u68 Z378 68),(R u68 Z378 68)⟩,⟨(R Z1389 u92 92),Z5524,(R Z1389 u92 92),(R Z1389 u92 92)⟩,⟨Z2198,(R Z6831 u92 92),Z2198,Z2198⟩,⟨Z3158,(R Z7633 u92 92),Z3158,Z3158⟩⟩,⟨⟨Z670,(R Z4840 u78 78),Z670,Z670⟩,⟨(R u32 (R u15 Z1561 15) 32),Z5816,(R u32 (R u15 Z1561 15) 32),(R u32 (R u15 Z1561 15) 32)⟩,⟨(R u111 Z2441 111),(R Z6988 u92 92),(R u111 Z2441 111),(R u111 Z2441 111)⟩,Z3540⟩,⟨⟨(R u68 Z1002 68),Z5142,(R u68 Z1002 68),(R u68 Z1002 68)⟩,⟨Z1813,(R Z6246 u13 13),Z1813,Z1813⟩,⟨(R u53 Z2735 53),Z7194,(R u53 Z2735 53),(R u53 Z2735 53)⟩,Z3830⟩⟩,⟨⟨⟨(R u65 Z212 65),Z4336,(R u65 Z212 65),(R u65 Z212 65)⟩,⟨(R u120 Z1218 120),Z5395,(R u120 Z1218 120),(R u120 Z1218 120)⟩,⟨(R u111 Z2018 111),(R Z6737 u92 92),(R u111 Z2018 111),(R u111 Z2018 111)⟩,⟨(R u57 Z2948 57),Z7425,(R u57 Z2948 57),(R u57 Z2948 57)⟩⟩,⟨⟨Z440,Z4731,Z440,Z440⟩,⟨Z1475,Z5575,Z1475,Z1475⟩,⟨(R u111 Z2234 111),Z6884,(R u111 Z2234 111),(R u111 Z2234 111)⟩,⟨(R u64 (R u32 Z3271 32) 64),(R Z7701 u92 92),(R u64 (R u32 Z3271 32) 64),(R u64 (R u32 Z3271 32) 64)⟩⟩,⟨⟨(R u32 (R u15 Z761 15) 32),(R Z4873 u78 78),(R u32 (R u15 Z761 15) 32),(R u32 (R u15 Z761 15) 32)⟩,⟨Z1597,Z5867,Z1597,Z1597⟩,⟨(R u121 (R u117 Z2544 117) 121),Z7047,(R u121 (R u117 Z2544 117) 121),(R u121 (R u117 Z2544 117) 121)⟩,Z3595⟩,⟨⟨(R u117 Z1067 117),Z5181,(R u117 Z1067 117),(R u117 Z1067 117)⟩,⟨(R u68 Z1851 68),Z6310,(R u68 Z1851 68),(R u68 Z1851 68)⟩,⟨(R u117 Z2752 117),(R Z7242 u92 92),(R u117 Z2752 117),(R u117 Z2752 117)⟩,Z3878⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z15 1),Z3883,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z1088,Z5191,Z1088,Z1088⟩,⟨(R u68 Z1860 68),Z6326,(R u68 Z1860 68),(R u68 Z1860 68)⟩,⟨(R u53 Z2761 53),Z7253,(R u53 Z2761 53),(R u53 Z2761 53)⟩⟩,⟨⟨Z225,Z4366,Z225,Z225⟩,⟨(R u57 Z1239 57),Z5415,(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨Z2030,Z6749,Z2030,Z2030⟩,⟨Z2999,(R Z7437 u92 92),Z2999,Z2999⟩⟩,⟨⟨(R u106 Z476 106),(R Z4756 u78 78),(R u106 Z476 106),(R u106 Z476 106)⟩,⟨Z1485,Z5584,Z1485,Z1485⟩,⟨(R (R Z2268 u42 42) u48 48),Z6892,(R (R Z2268 u42 42) u48 48),(R (R Z2268 u42 42) u48 48)⟩,⟨Z3341,Z7733,Z3341,Z3341⟩⟩,⟨⟨(R u65 Z840 65),(R Z4882 u78 78),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R (R Z1604 u79 79) u96 96),Z5970,(R (R Z1604 u79 79) u96 96),(R (R Z1604 u79 79) u96 96)⟩,⟨Z2579,(R Z7058 u13 13),Z2579,Z2579⟩,Z3620⟩⟩,⟨⟨⟨(R u4 (R u1 Z37 1) 4),(R Z4042 u78 78),(R u4 (R u1 Z37 1) 4),(R u4 (R u1 Z37 1) 4)⟩,⟨Z1119,Z5247,Z1119,Z1119⟩,⟨(R u117 Z1917 117),Z6426,(R u117 Z1917 117),(R u117 Z1917 117)⟩,⟨(R u53 Z2820 53),(R Z7300 u13 13),(R u53 Z2820 53),(R u53 Z2820 53)⟩⟩,⟨⟨Z310,Z4520,Z310,Z310⟩,⟨Z1300,Z5449,Z1300,Z1300⟩,⟨(R u120 (R u112 Z2076 112) 120),(R Z6774 u13 13),(R u120 (R u112 Z2076 112) 120),(R u120 (R u112 Z2076 112) 120)⟩,⟨(R u121 Z3038 121),Z7468,(R u121 Z3038 121),(R u121 Z3038 121)⟩⟩,⟨⟨(R u4 Z560 4),(R Z4779 u78 78),(R u4 Z560 4),(R u4 Z560 4)⟩,⟨(R u32 Z1511 32),Z5686,(R u32 Z1511 32),(R u32 Z1511 32)⟩,⟨(R Z2320 u13 13),(R (R Z6921 u13 13) u92 92),(R Z2320 u13 13),(R Z2320 u13 13)⟩,⟨Z3417,Z7833,Z3417,Z3417⟩⟩,⟨⟨Z913,Z5071,Z913,Z913⟩,⟨(R u32 Z1623 32),(R Z6059 u92 92),(R u32 Z1623 32),(R u32 Z1623 32)⟩,⟨Z2648,(R Z7118 u92 92),Z2648,Z2648⟩,Z3724⟩⟩,⟨⟨⟨(R u4 Z153 4),Z4194,(R u4 Z153 4),(R u4 Z153 4)⟩,⟨Z1153,Z5286,Z1153,Z1153⟩,⟨Z1961,Z6538,Z1961,Z1961⟩,⟨(R u120 Z2901 120),(R (R Z7349 u13 13) u92 92),(R u120 Z2901 120),(R u120 Z2901 120)⟩⟩,⟨⟨(R u4 Z351 4),Z4626,(R u4 Z351 4),(R u4 Z351 4)⟩,⟨Z1358,Z5494,Z1358,Z1358⟩,⟨(R u106 Z2171 106),(R Z6807 u92 92),(R u106 Z2171 106),(R u106 Z2171 106)⟩,⟨(R (R Z3102 u92 92) u122 122),(R Z7580 u92 92),(R (R Z3102 u92 92) u122 122),(R (R Z3102 u92 92) u122 122)⟩⟩,⟨⟨(R (R Z648 u78 78) u79 79),(R Z4812 u78 78),(R (R Z648 u78 78) u79 79),(R (R Z648 u78 78) u79 79)⟩,⟨(R (R Z1549 u78 78) u96 96),Z5745,(R (R Z1549 u78 78) u96 96),(R (R Z1549 u78 78) u96 96)⟩,⟨(R u106 Z2379 106),Z6941,(R u106 Z2379 106),(R u106 Z2379 106)⟩,Z3498⟩,⟨⟨Z968,Z5109,Z968,Z968⟩,⟨Z1750,Z6162,Z1750,Z1750⟩,⟨(R u120 Z2705 120),(R Z7179 u13 13),(R u120 Z2705 120),(R u120 Z2705 120)⟩,Z3780⟩⟩,⟨⟨⟨(R u68 Z170 68),Z4278,(R u68 Z170 68),(R u68 Z170 68)⟩,⟨Z1178,Z5325,Z1178,Z1178⟩,⟨(R Z1998 u47 47),Z6714,(R Z1998 u47 47),(R Z1998 u47 47)⟩,⟨(R u121 Z2936 121),Z7399,(R u121 Z2936 121),(R u121 Z2936 121)⟩⟩,⟨⟨(R u1 Z395 1),Z4700,(R u1 Z395 1),(R u1 Z395 1)⟩,⟨(R u32 Z1395 32),Z5534,(R u32 Z1395 32),(R u32 Z1395 32)⟩,⟨(R u111 Z2216 111),(R Z6837 u92 92),(R u111 Z2216 111),(R u111 Z2216 111)⟩,⟨Z3204,Z7656,Z3204,Z3204⟩⟩,⟨⟨(R Z677 u13 13),(R Z4848 u78 78),(R Z677 u13 13),(R Z677 u13 13)⟩,⟨Z1566,Z5830,Z1566,Z1566⟩,⟨(R u112 (R u111 Z2485 111) 112),Z7003,(R u112 (R u111 Z2485 111) 112),(R u112 (R u111 Z2485 111) 112)⟩,Z3568⟩,⟨⟨Z1023,Z5159,Z1023,Z1023⟩,⟨Z1818,(R Z6266 u13 13),Z1818,Z1818⟩,⟨(R u117 Z2740 117),(R Z7204 u92 92),(R u117 Z2740 117),(R u117 Z2740 117)⟩,Z3854⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R Z3982 u78 78),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z1100,Z5207,Z1100,Z1100⟩,⟨Z1871,Z6342,Z1871,Z1871⟩,⟨(R u120 (R u117 Z2781 117) 120),Z7261,(R u120 (R u117 Z2781 117) 120),(R u120 (R u117 Z2781 117) 120)⟩⟩,⟨⟨Z250,Z4410,Z250,Z250⟩,⟨(R u121 Z1268 121),Z5420,(R u121 Z1268 121),(R u121 Z1268 121)⟩,⟨(R (R Z2056 u48 48) u56 56),(R Z6753 u92 92),(R (R Z2056 u48 48) u56 56),(R (R Z2056 u48 48) u56 56)⟩,⟨(R u57 Z3010 57),Z7444,(R u57 Z3010 57),(R u57 Z3010 57)⟩⟩,⟨⟨Z517,(R Z4762 u78 78),Z517,Z517⟩,⟨Z1497,Z5655,Z1497,Z1497⟩,⟨(R u112 Z2274 112),(R Z6901 u13 13),(R u112 Z2274 112),(R u112 Z2274 112)⟩,⟨Z3355,Z7737,Z3355,Z3355⟩⟩,⟨⟨Z859,(R Z4895 u78 78),Z859,Z859⟩,⟨(R u64 (R u32 Z1610 32) 64),Z5990,(R u64 (R u32 Z1610 32) 64),(R u64 (R u32 Z1610 32) 64)⟩,⟨Z2602,(R Z7071 u92 92),Z2602,Z2602⟩,Z3671⟩⟩,⟨⟨⟨(R u68 (R u65 Z63 65) 68),Z4122,(R u68 (R u65 Z63 65) 68),(R u68 (R u65 Z63 65) 68)⟩,⟨Z1124,Z5255,Z1124,Z1124⟩,⟨Z1929,Z6462,Z1929,Z1929⟩,⟨(R u120 (R u117 Z2834 117) 120),(R Z7310 u13 13),(R u120 (R u117 Z2834 117) 120),(R u120 (R u117 Z2834 117) 120)⟩⟩,⟨⟨(R Z329 u79 79),Z4544,(R Z329 u79 79),(R Z329 u79 79)⟩,⟨Z1319,Z5455,Z1319,Z1319⟩,⟨(R u121 (R u106 Z2115 106) 121),Z6783,(R u121 (R u106 Z2115 106) 121),(R u121 (R u106 Z2115 106) 121)⟩,⟨Z3050,(R Z7490 u92 92),Z3050,Z3050⟩⟩,⟨⟨(R u4 Z566 4),(R Z4785 u78 78),(R u4 Z566 4),(R u4 Z566 4)⟩,⟨(R u32 Z1515 32),Z5705,(R u32 Z1515 32),(R u32 Z1515 32)⟩,⟨(R u111 Z2332 111),(R Z6925 u13 13),(R u111 Z2332 111),(R u111 Z2332 111)⟩,Z3451⟩,⟨⟨Z935,Z5086,Z935,Z935⟩,⟨(R u32 Z1627 32),Z6074,(R u32 Z1627 32),(R u32 Z1627 32)⟩,⟨Z2661,(R Z7123 u92 92),Z2661,Z2661⟩,Z3732⟩⟩,⟨⟨⟨(R u4 Z158 4),Z4230,(R u4 Z158 4),(R u4 Z158 4)⟩,⟨Z1158,Z5291,Z1158,Z1158⟩,⟨Z1966,Z6570,Z1966,Z1966⟩,⟨(R u120 Z2908 120),(R Z7356 u13 13),(R u120 Z2908 120),(R u120 Z2908 120)⟩⟩,⟨⟨(R u68 Z365 68),Z4640,(R u68 Z365 68),(R u68 Z365 68)⟩,⟨Z1367,Z5500,Z1367,Z1367⟩,⟨(R u106 Z2180 106),Z6820,(R u106 Z2180 106),(R u106 Z2180 106)⟩,⟨(R u57 (R u53 Z3116 53) 57),Z7593,(R u57 (R u53 Z3116 53) 57),(R u57 (R u53 Z3116 53) 57)⟩⟩,⟨⟨Z663,(R Z4818 u78 78),Z663,Z663⟩,⟨(R u32 Z1554 32),Z5793,(R u32 Z1554 32),(R u32 Z1554 32)⟩,⟨(R u106 Z2391 106),Z6962,(R u106 Z2391 106),(R u106 Z2391 106)⟩,Z3528⟩,⟨⟨(R u4 Z976 4),Z5127,(R u4 Z976 4),(R u4 Z976 4)⟩,⟨Z1765,Z6194,Z1765,Z1765⟩,⟨(R u53 Z2722 53),(R Z7183 u13 13),(R u53 Z2722 53),(R u53 Z2722 53)⟩,Z3789⟩⟩,⟨⟨⟨(R u68 Z174 68),Z4302,(R u68 Z174 68),(R u68 Z174 68)⟩,⟨Z1182,Z5339,Z1182,Z1182⟩,⟨(R u111 Z2005 111),Z6722,(R u111 Z2005 111),(R u111 Z2005 111)⟩,⟨(R u121 Z2940 121),Z7403,(R u121 Z2940 121),(R u121 Z2940 121)⟩⟩,⟨⟨(R u65 Z422 65),Z4708,(R u65 Z422 65),(R u65 Z422 65)⟩,⟨Z1447,Z5554,Z1447,Z1447⟩,⟨(R u111 Z2222 111),Z6848,(R u111 Z2222 111),(R u111 Z2222 111)⟩,⟨Z3211,Z7674,Z3211,Z3211⟩⟩,⟨⟨(R u15 Z722 15),(R Z4854 u78 78),(R u15 Z722 15),(R u15 Z722 15)⟩,⟨(R u15 Z1570 15),Z5837,(R u15 Z1570 15),(R u15 Z1570 15)⟩,⟨(R u112 Z2493 112),Z7027,(R u112 Z2493 112),(R u112 Z2493 112)⟩,Z3579⟩,⟨⟨(R u117 Z1053 117),Z5164,(R u117 Z1053 117),(R u117 Z1053 117)⟩,⟨(R u4 Z1831 4),(R Z6280 u13 13),(R u4 Z1831 4),(R u4 Z1831 4)⟩,⟨(R u117 Z2744 117),Z7228,(R u117 Z2744 117),(R u117 Z2744 117)⟩,Z3866⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R Z4002 u78 78),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z1105,Z5213,Z1105,Z1105⟩,⟨(R u117 Z1900 117),Z6378,(R u117 Z1900 117),(R u117 Z1900 117)⟩,⟨(R u117 Z2785 117),Z7279,(R u117 Z2785 117),(R u117 Z2785 117)⟩⟩,⟨⟨(R Z276 u78 78),Z4418,(R Z276 u78 78),(R Z276 u78 78)⟩,⟨(R u121 Z1276 121),Z5426,(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨(R u120 Z2062 120),Z6758,(R u120 Z2062 120),(R u120 Z2062 120)⟩,⟨(R u57 Z3014 57),Z7453,(R u57 Z3014 57),(R u57 Z3014 57)⟩⟩,⟨⟨(R Z544 u79 79),(R Z4767 u78 78),(R Z544 u79 79),(R Z544 u79 79)⟩,⟨(R u32 Z1501 32),Z5672,(R u32 Z1501 32),(R u32 Z1501 32)⟩,⟨(R u112 (R u106 Z2281 106) 112),(R Z6906 u92 92),(R u112 (R u106 Z2281 106) 112),(R u112 (R u106 Z2281 106) 112)⟩,⟨Z3373,Z7759,Z3373,Z3373⟩⟩,⟨⟨Z885,(R Z4902 u78 78),Z885,Z885⟩,⟨(R u64 (R u32 Z1615 32) 64),Z6006,(R u64 (R u32 Z1615 32) 64),(R u64 (R u32 Z1615 32) 64)⟩,⟨(R Z2611 u122 122),Z7078,(R Z2611 u122 122),(R Z2611 u122 122)⟩,Z3686⟩⟩,⟨⟨⟨(R u4 (R u1 Z90 1) 4),Z4142,(R u4 (R u1 Z90 1) 4),(R u4 (R u1 Z90 1) 4)⟩,⟨Z1128,Z5260,Z1128,Z1128⟩,⟨Z1939,(R Z6498 u92 92),Z1939,Z1939⟩,⟨(R u117 Z2845 117),(R (R Z7332 u13 13) u92 92),(R u117 Z2845 117),(R u117 Z2845 117)⟩⟩,⟨⟨Z334,Z4552,Z334,Z334⟩,⟨(R (R Z1337 u92 92) u122 122),Z5462,(R (R Z1337 u92 92) u122 122),(R (R Z1337 u92 92) u122 122)⟩,⟨(R u121 Z2123 121),Z6787,(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨(R u64 Z3070 64),Z7502,(R u64 Z3070 64),(R u64 Z3070 64)⟩⟩,⟨⟨(R u68 Z583 68),(R Z4798 u78 78),(R u68 Z583 68),(R u68 Z583 68)⟩,⟨Z1519,Z5720,Z1519,Z1519⟩,⟨Z2346,Z6932,Z2346,Z2346⟩,Z3458⟩,⟨⟨Z948,Z5091,Z948,Z948⟩,⟨(R u65 Z1698 65),Z6110,(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨Z2668,Z7137,Z2668,Z2668⟩,Z3738⟩⟩,⟨⟨⟨(R u68 Z162 68),Z4246,(R u68 Z162 68),(R u68 Z162 68)⟩,⟨Z1164,Z5310,Z1164,Z1164⟩,⟨Z1971,Z6610,Z1971,Z1971⟩,⟨(R u57 Z2914 57),(R Z7365 u13 13),(R u57 Z2914 57),(R u57 Z2914 57)⟩⟩,⟨⟨(R u68 Z372 68),Z4648,(R u68 Z372 68),(R u68 Z372 68)⟩,⟨Z1385,Z5508,Z1385,Z1385⟩,⟨(R (R u106 Z2187 106) u122 122),Z6827,(R (R u106 Z2187 106) u122 122),(R (R u106 Z2187 106) u122 122)⟩,⟨(R u121 (R u117 Z3142 117) 121),Z7601,(R u121 (R u117 Z3142 117) 121),(R u121 (R u117 Z3142 117) 121)⟩⟩,⟨⟨Z667,(R Z4824 u78 78),Z667,Z667⟩,⟨(R u32 Z1558 32),Z5809,(R u32 Z1558 32),(R u32 Z1558 32)⟩,⟨(R u112 (R u111 Z2432 111) 112),Z6978,(R u112 (R u111 Z2432 111) 112),(R u112 (R u111 Z2432 111) 112)⟩,Z3536⟩,⟨⟨(R u4 Z987 4),Z5133,(R u4 Z987 4),(R u4 Z987 4)⟩,⟨Z1796,(R Z6236 u13 13),Z1796,Z1796⟩,⟨(R u53 Z2729 53),(R Z7191 u92 92),(R u53 Z2729 53),(R u53 Z2729 53)⟩,Z3808⟩⟩,⟨⟨⟨(R u65 Z206 65),Z4314,(R u65 Z206 65),(R u65 Z206 65)⟩,⟨Z1211,Z5370,Z1211,Z1211⟩,⟨(R u111 Z2012 111),Z6731,(R u111 Z2012 111),(R u111 Z2012 111)⟩,⟨(R u121 Z2944 121),Z7415,(R u121 Z2944 121),(R u121 Z2944 121)⟩⟩,⟨⟨(R u65 Z430 65),Z4728,(R u65 Z430 65),(R u65 Z430 65)⟩,⟨(R Z1472 u13 13),Z5563,(R Z1472 u13 13),(R Z1472 u13 13)⟩,⟨(R u111 Z2228 111),Z6859,(R u111 Z2228 111),(R u111 Z2228 111)⟩,⟨(R Z3259 u128 128),(R Z7693 u92 92),(R Z3259 u128 128),(R Z3259 u128 128)⟩⟩,⟨⟨Z758,(R Z4868 u78 78),Z758,Z758⟩,⟨Z1590,Z5861,Z1590,Z1590⟩,⟨(R u57 (R u53 Z2512 53) 57),(R Z7042 u92 92),(R u57 (R u53 Z2512 53) 57),(R u57 (R u53 Z2512 53) 57)⟩,Z3591⟩,⟨⟨(R u117 Z1062 117),Z5171,(R u117 Z1062 117),(R u117 Z1062 117)⟩,⟨(R u4 Z1837 4),Z6302,(R u4 Z1837 4),(R u4 Z1837 4)⟩,⟨(R u117 Z2749 117),(R Z7238 u92 92),(R u117 Z2749 117),(R u117 Z2749 117)⟩,Z3875⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),(R Z4018 u78 78),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z1114,Z5219,Z1114,Z1114⟩,⟨(R u117 Z1909 117),Z6410,(R u117 Z1909 117),(R u117 Z1909 117)⟩,⟨(R u117 Z2789 117),(R (R Z7296 u13 13) u92 92),(R u117 Z2789 117),(R u117 Z2789 117)⟩⟩,⟨⟨Z281,Z4506,Z281,Z281⟩,⟨Z1282,Z5443,Z1282,Z1282⟩,⟨(R u120 (R u112 Z2070 112) 120),(R Z6766 u13 13),(R u120 (R u112 Z2070 112) 120),(R u120 (R u112 Z2070 112) 120)⟩,⟨(R u121 Z3028 121),Z7457,(R u121 Z3028 121),(R u121 Z3028 121)⟩⟩,⟨⟨(R u4 Z551 4),(R Z4773 u78 78),(R u4 Z551 4),(R u4 Z551 4)⟩,⟨Z1505,Z5678,Z1505,Z1505⟩,⟨Z2295,Z6912,Z2295,Z2295⟩,⟨Z3384,Z7803,Z3384,Z3384⟩⟩,⟨⟨Z899,Z5062,Z899,Z899⟩,⟨(R u64 (R u32 Z1619 32) 64),(R Z6038 u13 13),(R u64 (R u32 Z1619 32) 64),(R u64 (R u32 Z1619 32) 64)⟩,⟨Z2635,(R Z7096 u92 92),Z2635,Z2635⟩,Z3692⟩⟩,⟨⟨⟨(R u68 (R u65 Z116 65) 68),Z4182,(R u68 (R u65 Z116 65) 68),(R u68 (R u65 Z116 65) 68)⟩,⟨Z1137,Z5279,Z1137,Z1137⟩,⟨Z1951,(R Z6514 u92 92),Z1951,Z1951⟩,⟨(R u120 Z2892 120),(R (R Z7344 u13 13) u92 92),(R u120 Z2892 120),(R u120 Z2892 120)⟩⟩,⟨⟨(R u4 Z341 4),Z4614,(R u4 Z341 4),(R u4 Z341 4)⟩,⟨Z1341,Z5482,Z1341,Z1341⟩,⟨(R u106 Z2164 106),Z6796,(R u106 Z2164 106),(R u106 Z2164 106)⟩,⟨Z3086,Z7527,Z3086,Z3086⟩⟩,⟨⟨Z644,(R Z4804 u78 78),Z644,Z644⟩,⟨Z1535,Z5729,Z1535,Z1535⟩,⟨Z2358,Z6937,Z2358,Z2358⟩,Z3467⟩,⟨⟨Z961,Z5097,Z961,Z961⟩,⟨Z1712,Z6134,Z1712,Z1712⟩,⟨(R u120 Z2697 120),(R Z7173 u13 13),(R u120 Z2697 120),(R u120 Z2697 120)⟩,Z3763⟩⟩,⟨⟨⟨(R u68 Z166 68),Z4254,(R u68 Z166 68),(R u68 Z166 68)⟩,⟨Z1174,Z5316,Z1174,Z1174⟩,⟨Z1975,Z6666,Z1975,Z1975⟩,⟨(R u57 Z2922 57),(R Z7384 u13 13),(R u57 Z2922 57),(R u57 Z2922 57)⟩⟩,⟨⟨(R u68 Z379 68),Z4686,(R u68 Z379 68),(R u68 Z379 68)⟩,⟨(R Z1390 u92 92),Z5526,(R Z1390 u92 92),(R Z1390 u92 92)⟩,⟨(R Z2210 u47 47),(R Z6832 u92 92),(R Z2210 u47 47),(R Z2210 u47 47)⟩,⟨(R u64 Z3170 64),(R Z7634 u92 92),(R u64 Z3170 64),(R u64 Z3170 64)⟩⟩,⟨⟨Z671,(R Z4841 u78 78),Z671,Z671⟩,⟨(R u32 Z1562 32),Z5825,(R u32 Z1562 32),(R u32 Z1562 32)⟩,⟨(R u111 (R Z2453 u79 79) 111),Z6992,(R u111 (R Z2453 u79 79) 111),(R u111 (R Z2453 u79 79) 111)⟩,Z3543⟩,⟨⟨(R u68 Z1006 68),Z5145,(R u68 Z1006 68),(R u68 Z1006 68)⟩,⟨Z1814,(R (R Z6250 u13 13) u92 92),Z1814,Z1814⟩,⟨(R u53 Z2736 53),Z7196,(R u53 Z2736 53),(R u53 Z2736 53)⟩,Z3833⟩⟩,⟨⟨⟨(R u65 Z213 65),Z4346,(R u65 Z213 65),(R u65 Z213 65)⟩,⟨(R u120 Z1221 120),Z5396,(R u120 Z1221 120),(R u120 Z1221 120)⟩,⟨(R u111 Z2020 111),Z6738,(R u111 Z2020 111),(R u111 Z2020 111)⟩,⟨(R u57 Z2950 57),Z7428,(R u57 Z2950 57),(R u57 Z2950 57)⟩⟩,⟨⟨Z461,Z4732,Z461,Z461⟩,⟨Z1476,Z5576,Z1476,Z1476⟩,⟨Z2239,(R Z6885 u13 13),Z2239,Z2239⟩,⟨(R u64 (R u32 Z3277 32) 64),(R Z7706 u92 92),(R u64 (R u32 Z3277 32) 64),(R u64 (R u32 Z3277 32) 64)⟩⟩,⟨⟨(R u32 (R u15 Z766 15) 32),(R Z4874 u78 78),(R u32 (R u15 Z766 15) 32),(R u32 (R u15 Z766 15) 32)⟩,⟨(R (R Z1600 u79 79) u96 96),Z5868,(R (R Z1600 u79 79) u96 96),(R (R Z1600 u79 79) u96 96)⟩,⟨(R u121 (R u117 Z2550 117) 121),Z7051,(R u121 (R u117 Z2550 117) 121),(R u121 (R u117 Z2550 117) 121)⟩,Z3596⟩,⟨⟨(R u117 Z1069 117),Z5182,(R u117 Z1069 117),(R u117 Z1069 117)⟩,⟨(R u68 Z1853 68),Z6314,(R u68 Z1853 68),(R u68 Z1853 68)⟩,⟨Z2753,(R Z7243 u92 92),Z2753,Z2753⟩,Z3879⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p26768 ok26768)
