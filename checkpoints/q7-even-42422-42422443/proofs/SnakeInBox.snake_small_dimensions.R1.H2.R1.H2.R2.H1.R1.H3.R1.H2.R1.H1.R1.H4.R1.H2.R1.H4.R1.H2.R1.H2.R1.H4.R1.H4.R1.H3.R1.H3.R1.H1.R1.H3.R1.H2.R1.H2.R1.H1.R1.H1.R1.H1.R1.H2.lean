import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H1_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1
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
private def s24211 : Store4 := (node (node (node (node (node (node (lf 155655) (lf 125353251864620) (lf 155655) (lf 155655)) (node (lf 91277957943850287122137102) (lf 1026919677798547508) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (node (lf 122609439694991) (lf 124805308334094) (lf 122609439694991) (lf 122609439694991)) (lf 2056403)) (node (node (lf 918813498284261508) (lf 1144031961552699399) (lf 918813498284261508) (lf 918813498284261508)) (node (lf 9002857885867424645268) (lf 1008908577555562554) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 8191327264458147414166) (lf 122056529248268) (lf 8191327264458147414166) (lf 8191327264458147414166)) (lf 2089211)) (node (node (lf 5973155865) (lf 1144016568389681196) (lf 5973155865) (lf 5973155865)) (node (lf 16912982202) (lf 1135020364117213262) (lf 16912982202) (lf 16912982202)) (node (lf 1013431976714764496) (lf 114359142055956) (lf 1013431976714764496) (lf 1013431976714764496)) (lf 3309863)) (node (node (lf 1026919682161262724) (lf 927837186387722286) (lf 1026919682161262724) (lf 1026919682161262724)) (node (lf 4899528773) (lf 1117010363385856086) (lf 4899528773) (lf 4899528773)) (node (lf 1958115) (lf 15570567272) (lf 1958115) (lf 1958115)) (lf 3318163))) (node (node (node (lf 303109) (lf 98964972666932) (lf 303109) (lf 303109)) (node (lf 3288719405) (lf 9298167918430513791028) (lf 3288719405) (lf 3288719405)) (node (lf 101553901350691461298487368) (lf 124807858618438) (lf 101553901350691461298487368) (lf 101553901350691461298487368)) (lf 16980582645)) (node (node (lf 3288473613) (lf 1117018060839911524) (lf 3288473613) (lf 3288473613)) (node (lf 8120639541) (lf 9298185936127558189114) (lf 8120639541) (lf 8120639541)) (node (lf 103972048137830297584074776) (lf 118756651761676) (lf 103972048137830297584074776) (lf 103972048137830297584074776)) (lf 1720444884832141422)) (node (node (lf 6107127819) (lf 136347495596076) (lf 6107127819) (lf 6107127819)) (node (lf 17114325167) (lf 8486529207877977800782) (lf 17114325167) (lf 17114325167)) (node (lf 130307766132901) (lf 792721505682587674) (lf 130307766132901) (lf 130307766132901)) (lf 3424565)) (node (node (lf 3825541159) (lf 963865983809404974) (lf 3825541159) (lf 3825541159)) (node (lf 15638077641) (lf 1117015860944044122) (lf 15638077641) (lf 15638077641)) (node (lf 8389501005) (lf 107763951239216) (lf 8389501005) (lf 8389501005)) (lf 3457383))) (node (node (node (lf 1187975) (lf 1116994971095728186) (lf 1187975) (lf 1187975)) (node (lf 3959857203) (lf 8265060181606887161914) (lf 3959857203) (lf 3959857203)) (node (lf 6107603027) (lf 1044959919931719728) (lf 6107603027) (lf 6107603027)) (lf 2040055)) (node (node (lf 10134659219) (lf 1135043454465704056) (lf 10134659219) (lf 10134659219)) (node (lf 103916399583387) (lf 1035940071327039564) (lf 103916399583387) (lf 103916399583387)) (node (lf 1558312547386998810) (lf 104463134605326) (lf 1558312547386998810) (lf 1558312547386998810)) (lf 3449251)) (node (node (lf 156134677839884) (lf 1135030259721961516) (lf 156134677839884) (lf 156134677839884)) (node (lf 8338874188302428700867) (lf 1144031961552699476) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 62129454243941) (lf 14899429402) (lf 62129454243941) (lf 62129454243941)) (lf 3195205)) (node (node (lf 15637815465) (lf 1026916380069101614) (lf 15637815465) (lf 15637815465)) (node (lf 44535388921925) (lf 1144050653250650202) (lf 44535388921925) (lf 44535388921925)) (node (lf 8523735087) (lf 114361826410556) (lf 8523735087) (lf 8523735087)) (lf 3506547))) (node (node (node (lf 9597722763) (lf 126452763508820) (lf 9597722763) (lf 9597722763)) (node (lf 93091568025198314593337364) (lf 102260621869114) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 12618104419557713788998) (lf 127558584352872) (lf 12618104419557713788998) (lf 12618104419557713788998)) (lf 136905775456441)) (node (node (lf 810731505810817156) (lf 918833285130780716) (lf 810731505810817156) (lf 810731505810817156)) (node (lf 4094124077) (lf 9298167931624653324364) (lf 4094124077) (lf 4094124077)) (node (lf 1144037465621446862) (lf 90169885884436) (lf 1144037465621446862) (lf 1144037465621446862)) (lf 3391773)) (node (node (lf 2885984291) (lf 810743596478529582) (lf 2885984291) (lf 2885984291)) (node (lf 1630279) (lf 1135032458745249876) (lf 1630279) (lf 1630279)) (node (lf 1117020815994978472) (lf 120959031050302) (lf 1117020815994978472) (lf 1117020815994978472)) (lf 3424597)) (node (node (lf 33538393350181) (lf 837768494254080052) (lf 33538393350181) (lf 33538393350181)) (node (lf 8117504253868195217548) (lf 1144039658134306916) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 958515) (lf 14899773508) (lf 958515) (lf 958515)) (lf 3506557)))) (node (node (node (node (lf 1335429) (lf 136348368306220) (lf 1335429) (lf 1335429)) (node (lf 105015240155303) (lf 963869283820683316) (lf 105015240155303) (lf 105015240155303)) (node (lf 8781587041621250719886) (lf 124809469132820) (lf 8781587041621250719886) (lf 8781587041621250719886)) (lf 9224480056518695862450)) (node (node (lf 3154255887) (lf 136348368306266) (lf 3154255887) (lf 3154255887)) (node (lf 12819308695) (lf 1116994970223067194) (lf 12819308695) (lf 12819308695)) (node (lf 9076798001593970114710) (lf 990888684440387596) (lf 9076798001593970114710) (lf 9076798001593970114710)) (lf 14020088513050675347516)) (node (node (lf 14563877015) (lf 1026932871938015276) (lf 14563877015) (lf 14563877015)) (node (lf 516155) (lf 8412679181188222074958) (lf 516155) (lf 516155)) (node (lf 1013430876934635680) (lf 720660612841160726) (lf 1013430876934635680) (lf 1013430876934635680)) (lf 3506477)) (node (node (lf 56628003282983) (lf 927837188266770478) (lf 56628003282983) (lf 56628003282983)) (node (lf 5973286981) (lf 9150593984532266614870) (lf 5973286981) (lf 5973286981)) (node (lf 1859755) (lf 7010609514903689986084) (lf 1859755) (lf 1859755)) (lf 3473761))) (node (node (node (lf 1351813) (lf 1035926879268028468) (lf 1351813) (lf 1351813)) (node (lf 7583703087) (lf 9371972909123995729972) (lf 7583703087) (lf 7583703087)) (node (lf 101553901350691461164236816) (lf 16846127264) (lf 101553901350691461164236816) (lf 101553901350691461164236816)) (lf 16980549813)) (node (node (lf 10805715087) (lf 1144039658134208519) (lf 10805715087) (lf 10805715087)) (node (lf 16711622809) (lf 9298194943326812946490) (lf 16711622809) (lf 16711622809)) (node (lf 136903762043081) (lf 127552744914956) (lf 136903762043081) (lf 136903762043081)) (lf 14093884496544902529086)) (node (node (lf 12483518610) (lf 1026938369496236076) (lf 12483518610) (lf 12483518610)) (node (lf 1441185969646010416) (lf 9150621001731984375886) (lf 1441185969646010416) (lf 1441185969646010416)) (node (lf 9003056068993060733092) (lf 120957017735194) (lf 9003056068993060733092) (lf 9003056068993060733092)) (lf 3391803)) (node (node (lf 7046766629) (lf 9371909855430677545006) (lf 7046766629) (lf 7046766629)) (node (lf 6107537483) (lf 125351842578522) (lf 6107537483) (lf 6107537483)) (node (lf 15906676941) (lf 14899609648) (lf 15906676941) (lf 15906676941)) (lf 3457387))) (node (node (node (lf 1187973) (lf 1035940073407561804) (lf 1187973) (lf 1187973)) (node (lf 1482931) (lf 9371864826031473524794) (lf 1482931) (lf 1482931)) (node (lf 14430134467) (lf 15235317828) (lf 14430134467) (lf 14430134467)) (lf 16577781975)) (node (node (lf 10403111059) (lf 1144052852273938439) (lf 10403111059) (lf 10403111059)) (node (lf 9224227824150620029082) (lf 1144026463994544204) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 138553499295948) (lf 127552879132686) (lf 138553499295948) (lf 138553499295948)) (lf 3178761)) (node (node (lf 4228046863) (lf 1117018059967332396) (lf 4228046863) (lf 4228046863)) (node (lf 55530505183301) (lf 7516930132) (lf 55530505183301) (lf 55530505183301)) (node (lf 66527500755017) (lf 120958091526192) (lf 66527500755017) (lf 66527500755017)) (lf 3211591)) (node (node (lf 3959791659) (lf 1035923579323858990) (lf 3959791659) (lf 3959791659)) (node (lf 12249124497688531386380) (lf 9150621011627589025888) (lf 12249124497688531386380) (lf 12249124497688531386380)) (node (lf 16040911023) (lf 999906882167013438) (lf 16040911023) (lf 16040911023)) (lf 3408249))) (node (node (node (lf 10403045515) (lf 138546787287045) (lf 10403045515) (lf 10403045515)) (node (lf 103915996995749) (lf 102262098264122) (lf 103915996995749) (lf 103915996995749)) (node (lf 122610110882003) (lf 990869992742436876) (lf 122610110882003) (lf 122610110882003)) (lf 136904835801273)) (node (node (lf 98966248267908) (lf 1026919677798285356) (lf 98966248267908) (lf 98966248267908)) (node (lf 499765) (lf 9371981929517390020684) (lf 499765) (lf 499765)) (node (lf 23623114840) (lf 7010555462912068419604) (lf 23623114840) (lf 23623114840)) (lf 3522845)) (node (node (lf 12013838499) (lf 837765193840148526) (lf 12013838499) (lf 12013838499)) (node (lf 98530627489893313900199942) (lf 1135033558256894036) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 909411) (lf 13154648132) (lf 909411) (lf 909411)) (lf 3408215)) (node (node (lf 90671650296583557193433100) (lf 918833285667848244) (lf 90671650296583557193433100) (lf 90671650296583557193433100)) (node (lf 8707854109071898083468) (lf 1117019159479058534) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 811091) (lf 14899789894) (lf 811091) (lf 811091)) (lf 3408255)))) (node (node (node (node (lf 1335435) (lf 95663551791109) (lf 1335435) (lf 1335435)) (node (lf 105015105904783) (lf 1026919677798596660) (lf 105015105904783) (lf 105015105904783)) (node (lf 1712209) (lf 1044959918186889238) (lf 1712209) (lf 1712209)) (lf 8121131093)) (node (node (lf 113811198697611) (lf 139646903238746) (lf 113811198697611) (lf 113811198697611)) (node (lf 12819259543) (lf 8486511182484352008250) (lf 12819259543) (lf 12819259543)) (node (lf 66526963769431) (lf 990895281510252556) (lf 66526963769431) (lf 66526963769431)) (lf 139104664395965)) (node (node (lf 12416458905) (lf 1008919572671741996) (lf 12416458905) (lf 12416458905)) (node (lf 1040447) (lf 1008919572671840334) (lf 1040447) (lf 1040447)) (node (lf 1892579) (lf 122056529330198) (lf 1892579) (lf 1892579)) (lf 3440943)) (node (node (lf 10847144907794593103878) (lf 95663552102446) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 13490512069) (lf 9371981935014948159574) (lf 13490512069) (lf 13490512069)) (node (lf 1941613) (lf 14899511332) (lf 1941613) (lf 1941613)) (lf 3391845))) (node (node (node (lf 319495) (lf 1144013269854748677) (lf 319495) (lf 319495)) (node (lf 7583703057) (lf 1135006070466281524) (lf 7583703057) (lf 7583703057)) (node (lf 123709085573265) (lf 2056352) (lf 123709085573265) (lf 123709085573265)) (lf 8121147495)) (node (node (lf 11879456909) (lf 1135033558861054054) (lf 11879456909) (lf 11879456909)) (node (lf 94905178124558541550665754) (lf 1144016568390123578) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 1117015867454570696) (lf 720660612304289806) (lf 1117015867454570696) (lf 1117015867454570696)) (lf 1148555360443678942)) (node (node (lf 1812111373) (lf 125351037190188) (lf 1812111373) (lf 1812111373)) (node (lf 175926021652528) (lf 1135020364117442638) (lf 175926021652528) (lf 175926021652528)) (node (lf 108203214782563847118798918) (lf 96767358402586) (lf 108203214782563847118798918) (lf 108203214782563847118798918)) (lf 3522875)) (node (node (lf 11342766245) (lf 95665028546606) (lf 11342766245) (lf 11342766245)) (node (lf 6107521035) (lf 126451354222682) (lf 6107521035) (lf 6107521035)) (node (lf 7584211047) (lf 118759604551736) (lf 7584211047) (lf 7584211047)) (lf 3408241))) (node (node (node (lf 1253521) (lf 1026933973664432206) (lf 1253521) (lf 1253521)) (node (lf 1466531) (lf 8265069188806141919290) (lf 1466531) (lf 1466531)) (node (lf 48933972369429) (lf 1022435876628267088) (lf 48933972369429) (lf 48933972369429)) (lf 66528440295481)) (node (node (lf 14161240211) (lf 95663551791148) (lf 14161240211) (lf 14161240211)) (node (lf 1548349) (lf 1008918473160212556) (lf 1548349) (lf 1548349)) (node (lf 138553499295948) (lf 792721505279934484) (lf 138553499295948) (lf 138553499295948)) (lf 3293449)) (node (node (lf 157234323701774) (lf 1135033558256893996) (lf 157234323701774) (lf 157234323701774)) (node (lf 97926681079912863791333380) (lf 1035951066443415636) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 108807751488355205487591464) (lf 12349341752) (lf 108807751488355205487591464) (lf 108807751488355205487591464)) (lf 3457357)) (node (node (lf 11745452195) (lf 1135002771931398190) (lf 11745452195) (lf 11745452195)) (node (lf 121509793849485) (lf 9298276029010826690656) (lf 121509793849485) (lf 121509793849485)) (node (lf 62129856913489) (lf 999917877283455038) (lf 62129856913489) (lf 62129856913489)) (lf 3506553))) (node (node (node (lf 13624369291) (lf 139646903238740) (lf 13624369291) (lf 13624369291)) (node (lf 134702859493557) (lf 963872580879171642) (lf 134702859493557) (lf 134702859493557)) (node (lf 135804653084887) (lf 81373255860236) (lf 135804653084887) (lf 135804653084887)) (lf 9187586568371679461560)) (node (node (lf 10256777027746147745798) (lf 1144013269854748716) (lf 10256777027746147745798) (lf 10256777027746147745798)) (node (lf 1024061) (lf 9298276018015710412876) (lf 1024061) (lf 1024061)) (node (lf 123710025212065) (lf 990893083023835156) (lf 123710025212065) (lf 123710025212065)) (lf 3522847)) (node (node (lf 55528894275619) (lf 837765195719196718) (lf 55528894275619) (lf 55528894275619)) (node (lf 118211393151171) (lf 139646433362004) (lf 118211393151171) (lf 118211393151171)) (node (lf 811051) (lf 120960239009872) (lf 811051) (lf 811051)) (lf 3211609)) (node (node (lf 90673421238059478307602444) (lf 9150503893848021368884) (lf 90673421238059478307602444) (lf 90673421238059478307602444)) (node (lf 12322920481182758551622) (lf 9372081023002843512934) (lf 12322920481182758551622) (lf 12322920481182758551622)) (node (lf 2023669) (lf 127557308317776) (lf 2023669) (lf 2023669)) (lf 3539327)))) (node (node (node (node (lf 1597603) (lf 95665028186119) (lf 1597603) (lf 1597603)) (node (lf 8781442908838841073806) (lf 1144013269855060020) (lf 8781442908838841073806) (lf 8781442908838841073806)) (node (lf 62128917192781) (lf 124806382223408) (lf 62128917192781) (lf 62128917192781)) (lf 8389566517)) (node (node (lf 927837190347636870) (lf 1035953267681312868) (lf 927837190347636870) (lf 927837190347636870)) (node (lf 1107986675349635222) (lf 9371954898024021098554) (lf 1107986675349635222) (lf 1107986675349635222)) (node (lf 66526963769417) (lf 107761535320076) (lf 66526963769417) (lf 66526963769417)) (lf 1139548161054572732)) (node (node (lf 483355) (lf 6040485932) (lf 483355) (lf 483355)) (node (lf 8523341871) (lf 1135020364117262414) (lf 8523341871) (lf 8523341871)) (node (lf 57731139018789) (lf 114359276273686) (lf 57731139018789) (lf 57731139018789)) (lf 3277107)) (node (node (lf 15503581351) (lf 95665028497454) (lf 15503581351) (lf 15503581351)) (node (lf 14027399365) (lf 9298276023513268551766) (lf 14027399365) (lf 14027399365)) (node (lf 7584194605) (lf 990895283926171696) (lf 7584194605) (lf 7584194605)) (lf 3539301))) (node (node (node (lf 1368199) (lf 102263507550266) (lf 1368199) (lf 1368199)) (node (lf 11879694480) (lf 9372080995515052818484) (lf 11879694480) (lf 11879694480)) (node (lf 1008921229322158224) (lf 1022413883576811558) (lf 1008921229322158224) (lf 1008921229322158224)) (lf 7986798679)) (node (node (lf 14027202705) (lf 138546787516421) (lf 14027202705) (lf 14027202705)) (node (lf 105016045559987) (lf 8265069198701746569292) (lf 105016045559987) (lf 105016045559987)) (node (lf 9150593986187843141784) (lf 855771899660582926) (lf 9150593986187843141784) (lf 9150593986187843141784)) (lf 9408965512754617893054)) (node (node (lf 156132396138508) (lf 139646433181740) (lf 156132396138508) (lf 156132396138508)) (node (lf 13624713411) (lf 1008923970718318676) (lf 13624713411) (lf 13624713411)) (node (lf 9076870068535266394310) (lf 107762474844186) (lf 9076870068535266394310) (lf 9076870068535266394310)) (lf 3440961)) (node (node (lf 11879653541) (lf 1008901981559586862) (lf 11879653541) (lf 11879653541)) (node (lf 13893198019) (lf 136347495825498) (lf 13893198019) (lf 13893198019)) (node (lf 8523735143) (lf 990896384243122236) (lf 8523735143) (lf 8523735143)) (lf 3506545))) (node (node (node (lf 1646745) (lf 1144027563506122759) (lf 1646745) (lf 1646745)) (node (lf 1482805) (lf 9150512904345811009594) (lf 1482805) (lf 1482805)) (node (lf 12544308436063486623764) (lf 1044959922616074328) (lf 12544308436063486623764) (lf 12544308436063486623764)) (lf 13872496543863466164280)) (node (node (lf 3556974613) (lf 1116988373152940076) (lf 3556974613) (lf 3556974613)) (node (lf 8389107771) (lf 1144026463994593356) (lf 8389107771) (lf 8389107771)) (node (lf 140202699579599) (lf 120957017686036) (lf 140202699579599) (lf 140202699579599)) (lf 3195157)) (node (node (lf 15033704592) (lf 1135043453861691436) (lf 15033704592) (lf 15033704592)) (node (lf 8412634141899923931268) (lf 1144037459110920276) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 1117020816129425576) (lf 12617777212) (lf 1117020816129425576) (lf 1117020816129425576)) (lf 3178833)) (node (node (lf 12550758539) (lf 7527109350565335220276) (lf 12550758539) (lf 12550758539)) (node (lf 121509793800333) (lf 9298194966416557129828) (lf 121509793800333) (lf 121509793800333)) (node (lf 13577312605488510795824) (lf 127556100358206) (lf 13577312605488510795824) (lf 13577312605488510795824)) (lf 3391869))) (node (node (node (lf 5167521805) (lf 1035945571099918422) (lf 5167521805) (lf 5167521805)) (node (lf 9002857885867424759972) (lf 963872582355566650) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 135804653068487) (lf 84671790792716) (lf 135804653068487) (lf 135804653068487)) (lf 1040507)) (node (node (lf 1677910037) (lf 1026922976333217836) (lf 1677910037) (lf 1677910037)) (node (lf 8389107757) (lf 113255738146894) (lf 8389107757) (lf 8389107757)) (node (lf 123709890961617) (lf 103364025614356) (lf 123709890961617) (lf 123709890961617)) (lf 3309861)) (node (node (lf 125906229436579) (lf 918829987535618094) (lf 125906229436579) (lf 125906229436579)) (node (lf 8486430125394151096454) (lf 1008923970718351446) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 1941731) (lf 14496825432) (lf 1941731) (lf 1941731)) (lf 3440987)) (node (node (lf 34637770711055) (lf 9298086853637220974644) (lf 34637770711055) (lf 34637770711055)) (node (lf 122609573945543) (lf 9372081032898448162936) (lf 122609573945543) (lf 122609573945543)) (node (lf 2023651) (lf 1818844) (lf 2023651) (lf 2023651)) (lf 8926167084))))) (node (node (node (node (node (lf 77978150488493595035746308) (lf 125353386082348) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 91277957943849737030778894) (lf 98963563380788) (lf 91277957943849737030778894) (lf 91277957943849737030778894)) (node (lf 131406606491791) (lf 124809469083662) (lf 131406606491791) (lf 131406606491791)) (lf 1859795)) (node (node (lf 112159649513604) (lf 123154362794074) (lf 112159649513604) (lf 112159649513604)) (node (lf 12819308723) (lf 1026922976333479994) (lf 12819308723) (lf 12819308723)) (node (lf 9076798002144061571222) (lf 10738565132) (lf 9076798002144061571222) (lf 9076798002144061571222)) (lf 2056379)) (node (node (lf 10268893333) (lf 112155823800364) (lf 10268893333) (lf 10268893333)) (node (lf 16912982196) (lf 1144027563506171982) (lf 16912982196) (lf 16912982196)) (node (lf 1013431976714764448) (lf 14765162516) (lf 1013431976714764448) (lf 1013431976714764448)) (lf 3375405)) (node (node (lf 1026919682362613892) (lf 7896134300734210031662) (lf 1026919682362613892) (lf 1026919682362613892)) (node (lf 5436416071) (lf 1135024762163773526) (lf 5436416071) (lf 5436416071)) (node (lf 1958091) (lf 999895885305741348) (lf 1958091) (lf 1958091)) (lf 3375457))) (node (node (node (lf 565253) (lf 98961684070407) (lf 565253) (lf 565253)) (node (lf 62125695688749) (lf 9371954894725486215220) (lf 62125695688749) (lf 62125695688749)) (node (lf 101553310987325458780586000) (lf 124808529707088) (lf 101553310987325458780586000) (lf 101553310987325458780586000)) (lf 16712114405)) (node (node (lf 5435957261) (lf 1135032459349426276) (lf 5435957261) (lf 5435957261)) (node (lf 8120639529) (lf 9371972912422530613306) (lf 8120639529) (lf 8120639529)) (node (lf 123709622509769) (lf 122060555780108) (lf 123709622509769) (lf 123709622509769)) (lf 14093884496544902529086)) (node (node (lf 6107389979) (lf 138546787287084) (lf 6107389979) (lf 6107389979)) (node (lf 139650796044462) (lf 1026933972255146062) (lf 139650796044462) (lf 139650796044462)) (node (lf 128108474179749) (lf 846764701211131930) (lf 128108474179749) (lf 128108474179749)) (lf 3473717)) (node (node (lf 7046766631) (lf 963865985285799982) (lf 7046766631) (lf 7046766631)) (node (lf 15638143177) (lf 1135030259721961562) (lf 15638143177) (lf 15638143177)) (node (lf 8389500973) (lf 118759067680816) (lf 8389500973) (lf 8389500973)) (lf 3309929))) (node (node (node (lf 1253511) (lf 1135009369605242938) (lf 1253511) (lf 1253511)) (node (lf 3959840803) (lf 8486421110491804434490) (lf 3959840803) (lf 3959840803)) (node (lf 6107619411) (lf 11811971120) (lf 6107619411) (lf 6107619411)) (lf 17114783975)) (node (node (lf 10403094675) (lf 1144050653720461432) (lf 10403094675) (lf 10403094675)) (node (lf 105015911276699) (lf 112157702914124) (lf 105015911276699) (lf 105015911276699)) (node (lf 12765696388194831515674) (lf 107761669537806) (lf 12765696388194831515674) (lf 12765696388194831515674)) (lf 3514795)) (node (node (lf 1812127759) (lf 1144037459110920236) (lf 1812127759) (lf 1812127759)) (node (lf 1613893) (lf 123151745499220) (lf 1613893) (lf 1613893)) (node (lf 66527500755045) (lf 127553684439066) (lf 66527500755045) (lf 66527500755045)) (lf 3260741)) (node (node (lf 15637881001) (lf 9150611976940543574062) (lf 15637881001) (lf 15637881001)) (node (lf 44535388921869) (lf 1144052852273938522) (lf 44535388921869) (lf 44535388921869)) (node (lf 7449731119) (lf 14765490236) (lf 7449731119) (lf 7449731119)) (lf 3539315))) (node (node (node (lf 10403029131) (lf 126450682986503) (lf 10403029131) (lf 10403029131)) (node (lf 93091568025196665124454420) (lf 1008908577555513402) (lf 93091568025196665124454420) (lf 93091568025196665124454420)) (node (lf 12618104419557713788950) (lf 1859806) (lf 12618104419557713788950) (lf 12618104419557713788950)) (lf 136905641238745)) (node (node (lf 83572884127876) (lf 98961684070444) (lf 83572884127876) (lf 83572884127876)) (node (lf 68723570860077) (lf 9371954907919625748556) (lf 68723570860077) (lf 68723570860077)) (node (lf 139652943757518) (lf 6494001592850987663380) (lf 139652943757518) (lf 139652943757518)) (lf 3440925)) (node (node (lf 3422855203) (lf 8264952088618760306734) (lf 3422855203) (lf 3422855203)) (node (lf 56630151028807) (lf 1144039658134208596) (lf 56630151028807) (lf 56630151028807)) (node (lf 909421) (lf 122058542678078) (lf 909421) (lf 909421)) (lf 3490133)) (node (node (lf 26941055082509) (lf 9150422829054728552500) (lf 26941055082509) (lf 26941055082509)) (node (lf 8707800064226900869260) (lf 9298276031209849946212) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 974947) (lf 127556503011396) (lf 974947) (lf 974947)) (lf 3539325)))) (node (node (node (node (lf 1138823) (lf 138547391594540) (lf 1138823) (lf 1138823)) (node (lf 105015240155279) (lf 9150548929844295155764) (lf 105015240155279) (lf 105015240155279)) (node (lf 8781650092566125297806) (lf 15234924564) (lf 8781650092566125297806) (lf 8781650092566125297806)) (lf 2007157)) (node (node (lf 5301739535) (lf 138546787336197) (lf 5301739535) (lf 5301739535)) (node (lf 16577454265) (lf 1135009369000984634) (lf 16577454265) (lf 16577454265)) (node (lf 1777753) (lf 999895883695128588) (lf 1777753) (lf 1777753)) (lf 1711436586065756220)) (node (node (lf 10805780629) (lf 112157702848556) (lf 10805780629) (lf 10805780629)) (node (lf 8523341883) (lf 8486466157483194499150) (lf 8523341883) (lf 8523341883)) (node (lf 827491) (lf 84672461881366) (lf 827491) (lf 827491)) (lf 3522861)) (node (node (lf 10846892702916925472774) (lf 9150512897748741242926) (lf 10846892702916925472774) (lf 10846892702916925472774)) (node (lf 5973352521) (lf 9371954913417183887446) (lf 5973352521) (lf 5973352521)) (node (lf 2056395) (lf 999902482375606308) (lf 2056395) (lf 2056395)) (lf 3490145))) (node (node (node (lf 1613957) (lf 98964972896308) (lf 1613957) (lf 1613957)) (node (lf 3288702993) (lf 1035926877858742324) (lf 3288702993) (lf 3288702993)) (node (lf 114912858317001) (lf 15235530912) (lf 114912858317001) (lf 114912858317001)) (lf 16443547829)) (node (node (lf 11879456911) (lf 126452763590758) (lf 11879456911) (lf 11879456911)) (node (lf 1116994424494424216) (lf 9371981919621785370682) (lf 1116994424494424216) (lf 1116994424494424216)) (node (lf 136903762043033) (lf 6493920524759159963662) (lf 136903762043033) (lf 136903762043033)) (lf 140204310388959)) (node (node (lf 12483518602) (lf 1117010363385823276) (lf 12483518602) (lf 12483518602)) (node (lf 1441185969646010416) (lf 9298194954321929224270) (lf 1441185969646010416) (lf 1441185969646010416)) (node (lf 9003074083391570215076) (lf 122056529362970) (lf 9003074083391570215076) (lf 9003074083391570215076)) (lf 3440955)) (node (node (lf 3825606697) (lf 1008901980485795886) (lf 3825606697) (lf 3825606697)) (node (lf 6107553867) (lf 1117018059967332442) (lf 6107553867) (lf 6107553867)) (node (lf 16980484301) (lf 127555160834096) (lf 16980484301) (lf 16980484301)) (lf 3539307))) (node (node (node (lf 1253509) (lf 112159112429644) (lf 1253509) (lf 1253509)) (node (lf 12550840499) (lf 927843783457488954) (lf 12550840499) (lf 12550840499)) (node (lf 14430134419) (lf 124809469542470) (lf 14430134419) (lf 14430134419)) (lf 2023655)) (node (node (lf 12013723795) (lf 810743593928343596) (lf 12013723795) (lf 12013723795)) (node (lf 9224227824150619963546) (lf 963882476483821644) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 15034196172) (lf 720660612706942996) (lf 15034196172) (lf 15034196172)) (lf 3211529)) (node (node (lf 1288063580033433614) (lf 1135032458745249836) (lf 1288063580033433614) (lf 1288063580033433614)) (node (lf 55531042054213) (lf 136347495645268) (lf 55531042054213) (lf 55531042054213)) (node (lf 66528037642341) (lf 122057603153968) (lf 66528037642341) (lf 66528037642341)) (lf 3342663)) (node (node (lf 3959808043) (lf 9298194936729743179822) (lf 3959808043) (lf 3959808043)) (node (lf 12249124496039062568972) (lf 1117015860944175200) (lf 12249124496039062568972) (lf 12249124496039062568972)) (node (lf 17114718415) (lf 107764890763326) (lf 17114718415) (lf 17114718415)) (lf 3424633))) (node (node (node (lf 11476787339) (lf 138547391594580) (lf 11476787339) (lf 11476787339)) (node (lf 103915996995733) (lf 1116994970223018042) (lf 103915996995733) (lf 103915996995733)) (node (lf 119311441748167) (lf 720657313635139596) (lf 119311441748167) (lf 119311441748167)) (lf 1121531563521933528)) (node (node (lf 1237015) (lf 98963563118636) (lf 1237015) (lf 1237015)) (node (lf 8389107765) (lf 1117004865827897420) (lf 8389107765) (lf 8389107765)) (node (lf 23623114832) (lf 990888684977258516) (lf 23623114832) (lf 23623114832)) (lf 3359007)) (node (node (lf 11476983971) (lf 837765194242801710) (lf 11476983971) (lf 11476983971)) (node (lf 98531217821735768226848774) (lf 1144040757645852756) (lf 98531217821735768226848774) (lf 98531217821735768226848774)) (node (lf 909387) (lf 936857584882286662) (lf 909387) (lf 909387)) (lf 3424599)) (node (node (lf 90673421238059478307651620) (lf 918833286070501428) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (node (lf 1695823) (lf 1135033558256975974) (lf 1695823) (lf 1695823)) (node (lf 811059) (lf 118761215164496) (lf 811059) (lf 811059)) (lf 3441023)))) (node (node (node (node (lf 1597579) (lf 95663551791111) (lf 1597579) (lf 1597579)) (node (lf 131403384938639) (lf 98963563429940) (lf 131403384938639) (lf 131403384938639)) (node (lf 62127843434573) (lf 15234940950) (lf 62127843434573) (lf 62127843434573)) (lf 8121131061)) (node (node (lf 783705509597364358) (lf 139646433181703) (lf 783705509597364358) (lf 783705509597364358)) (node (lf 855785096216887446) (lf 1008908578629353530) (lf 855785096216887446) (lf 855785096216887446)) (node (lf 66526963769429) (lf 999902480764993548) (lf 66526963769429) (lf 66526963769429)) (lf 139104127525053)) (node (node (lf 14563942553) (lf 113257214492716) (lf 14563942553) (lf 14563942553)) (node (lf 4228341807) (lf 1035941170838716494) (lf 4228341807) (lf 4228341807)) (node (lf 1859779) (lf 10738647062) (lf 1859779) (lf 1859779)) (lf 3457327)) (node (node (lf 11745419427) (lf 1008901980485746734) (lf 11745419427) (lf 11745419427)) (node (lf 14027399367) (lf 1117010363386036310) (lf 14027399367) (lf 14027399367)) (node (lf 7584194661) (lf 14899527718) (lf 7584194661) (lf 7584194661)) (lf 3424613))) (node (node (node (lf 581639) (lf 1144013270325116980) (lf 581639) (lf 581639)) (node (lf 91882494582086001678942224) (lf 1144013269855240244) (lf 91882494582086001678942224) (lf 91882494582086001678942224)) (node (lf 1008921229322191048) (lf 1022408385884373028) (lf 1008921229322191048) (lf 1008921229322191048)) (lf 8121147479)) (node (node (lf 14026940557) (lf 1144040758115811430) (lf 14026940557) (lf 14026940557)) (node (lf 94905178124558541550600218) (lf 9372062984415078187066) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 1008925627905540248) (lf 84671925010446) (lf 1008925627905540248) (lf 1008925627905540248)) (lf 1148555360443678910)) (node (node (lf 4093861909) (lf 7516930092) (lf 4093861909) (lf 4093861909)) (node (lf 175925887434800) (lf 1144027563506401358) (lf 175925887434800) (lf 175925887434800)) (node (lf 108203214782563847118798886) (lf 990895282449776666) (lf 108203214782563847118798886) (lf 108203214782563847118798886)) (lf 3350935)) (node (node (lf 11879653543) (lf 1116988373153300526) (lf 11879653543) (lf 11879653543)) (node (lf 13893214411) (lf 1117019159478976602) (lf 13893214411) (lf 13893214411)) (node (lf 8523751535) (lf 14765457464) (lf 8523751535) (lf 8523751535)) (lf 3441009))) (node (node (node (lf 1384593) (lf 113258624057422) (lf 1384593) (lf 1384593)) (node (lf 1466515) (lf 8412643141396086767674) (lf 1466515) (lf 1466515)) (node (lf 46734814781461) (lf 124809469624400) (lf 46734814781461) (lf 46734814781461)) (lf 66528440164409)) (node (node (lf 7748434236364146507923) (lf 1008901980485435436) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 4094124085) (lf 1026932871938129996) (lf 4094124085) (lf 4094124085)) (node (lf 123710025162959) (lf 828750302298963988) (lf 123710025162959) (lf 123710025162959)) (lf 3326217)) (node (node (lf 10805772432) (lf 136347495825452) (lf 10805772432) (lf 10805772432)) (node (lf 97926681115941660810297348) (lf 123152819290196) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 136904835916005) (lf 855787294031331388) (lf 136904835916005) (lf 136904835916005)) (lf 3490125)) (node (node (lf 12550791339) (lf 1144009971320356910) (lf 12550791339) (lf 12550791339)) (node (lf 121510062301381) (lf 9372063005305799114848) (lf 121510062301381) (lf 121510062301381)) (node (lf 62129454063665) (lf 122060556189758) (lf 62129454063665) (lf 62129454063665)) (lf 3187075))) (node (node (node (lf 7453250302387237781643) (lf 139646433132551) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 134702591025301) (lf 8265105217603160948794) (lf 134702591025301) (lf 134702591025301)) (node (lf 122610110881943) (lf 82472767504396) (lf 122610110881943) (lf 122610110881943)) (lf 1121531562716496056)) (node (node (lf 14429659287) (lf 918836583665713196) (lf 14429659287) (lf 14429659287)) (node (lf 4094074925) (lf 9372062994310682837068) (lf 4094074925) (lf 4094074925)) (node (lf 123710025179345) (lf 101165002326036) (lf 123710025179345) (lf 123710025179345)) (lf 3178789)) (node (node (lf 55528894308389) (lf 9297996778346138517550) (lf 55528894308389) (lf 55528894308389)) (node (lf 127007486173379) (lf 1135043453861691476) (lf 127007486173379) (lf 127007486173379)) (node (lf 614443) (lf 13959954512) (lf 614443) (lf 614443)) (lf 3277145)) (node (node (lf 1433647) (lf 9371864822732938641460) (lf 1433647) (lf 1433647)) (node (lf 12322920481182758551566) (lf 1135043453861691504) (lf 12322920481182758551566) (lf 12322920481182758551566)) (node (lf 2007267) (lf 14765719640) (lf 2007267) (lf 2007267)) (lf 95666437472300)))) (node (node (node (node (lf 7158066364012550996100) (lf 837768495663366196) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 8781505959783715618958) (lf 8486511179185817124916) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 62127843418129) (lf 124806919094328) (lf 62127843418129) (lf 62127843418129)) (lf 7852564565)) (node (node (lf 1140973581) (lf 125353251962980) (lf 1140973581) (lf 1140973581)) (node (lf 1107989974287171734) (lf 8486529196882861523002) (lf 1107989974287171734) (lf 1107989974287171734)) (node (lf 66526963769369) (lf 108861046964236) (lf 66526963769369) (lf 66526963769369)) (lf 1139548160517701820)) (node (node (lf 745499) (lf 123151745450028) (lf 745499) (lf 745499)) (node (lf 12819325103) (lf 1144027563506221134) (lf 12819325103) (lf 12819325103)) (node (lf 107598678076773038304280644) (lf 14765178902) (lf 107598678076773038304280644) (lf 107598678076773038304280644)) (lf 3309875)) (node (node (lf 8486285992611741450374) (lf 1116988373153251374) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 14564270277) (lf 9372081014206750490710) (lf 14564270277) (lf 14564270277)) (node (lf 8389501029) (lf 999902483180912688) (lf 8389501029) (lf 8389501029)) (lf 3359079))) (node (node (node (lf 1630343) (lf 1026922978548154426) (lf 1630343) (lf 1630343)) (node (lf 97318457376912) (lf 7600977394952135344186) (lf 97318457376912) (lf 97318457376912)) (node (lf 1008921229187940496) (lf 1022424878693253158) (lf 1008921229187940496) (lf 1008921229187940496)) (lf 17114800375)) (node (node (lf 1543675923) (lf 138547391594608) (lf 1543675923) (lf 1543675923)) (node (lf 105016045559979) (lf 927853680941187148) (lf 105016045559979) (lf 105016045559979)) (node (lf 1117015867454455960) (lf 122056529264654) (lf 1117015867454455960) (lf 1117015867454455960)) (lf 3162371)) (node (node (lf 156134677889044) (lf 1026943867054456876) (lf 156134677889044) (lf 156134677889044)) (node (lf 14161584323) (lf 117655261069396) (lf 14161584323) (lf 14161584323)) (node (lf 9076870068535266394278) (lf 114359544709146) (lf 9076870068535266394278) (lf 9076870068535266394278)) (lf 3473729)) (node (node (lf 12416524453) (lf 9150593962542034059310) (lf 12416524453) (lf 12416524453)) (node (lf 13893197963) (lf 138546787516506) (lf 13893197963) (lf 13893197963)) (node (lf 7449927759) (lf 8560145037491505184828) (lf 7449927759) (lf 7449927759)) (lf 3539313))) (node (node (node (lf 1646761) (lf 117653516222471) (lf 1646761) (lf 1646761)) (node (lf 29140480991253) (lf 9298086856935755857978) (lf 29140480991253) (lf 29140480991253)) (node (lf 12544308434414017740820) (lf 15235481688) (lf 12544308434414017740820) (lf 12544308434414017740820)) (lf 13872496543863466033208)) (node (node (lf 5704458261) (lf 1135002771930857516) (lf 5704458261) (lf 5704458261)) (node (lf 33539064504365) (lf 8412724216084984234060) (lf 33539064504365) (lf 33539064504365)) (node (lf 123160269340878) (lf 122056529313812) (lf 123160269340878) (lf 123160269340878)) (lf 3162391)) (node (node (lf 123156108083344) (lf 1144050653250650156) (lf 123156108083344) (lf 123156108083344)) (node (lf 1026930679425286276) (lf 1035953265466703956) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 1049465172316979368) (lf 891817190561988670) (lf 1049465172316979368) (lf 1049465172316979368)) (lf 3211601)) (node (node (lf 837765199679471754) (lf 837768492375031860) (lf 837765199679471754) (lf 837765199679471754)) (node (lf 130305886822541) (lf 9371981942711529554020) (lf 130305886822541) (lf 130305886822541)) (node (lf 13577312604388730732592) (lf 114362363281476) (lf 13577312604388730732592) (lf 13577312604388730732592)) (lf 3416479))) (node (node (node (lf 5167751181) (lf 117656804786262) (lf 5167751181) (lf 5167751181)) (node (lf 9002857885867424759956) (lf 9150548933142830039098) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 122609976533143) (lf 792721504743063564) (lf 122609976533143) (lf 122609976533143)) (lf 1007707)) (node (node (lf 5972893719) (lf 1035930175722176556) (lf 5972893719) (lf 5972893719)) (node (lf 139100906021045) (lf 1008919572671791182) (lf 139100906021045) (lf 139100906021045)) (node (lf 123709890961569) (lf 999903580813508628) (lf 123709890961569) (lf 123709890961569)) (lf 3162407)) (node (node (lf 810740302977712260) (lf 8265060175009817395246) (lf 810740302977712260) (lf 810740302977712260)) (node (lf 8486466154191170060422) (lf 1026938369496268886) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 2056429) (lf 14899970208) (lf 2056429) (lf 2056429)) (lf 3473755)) (node (node (lf 91277957943850287122169894) (lf 9371873829932193398836) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (node (lf 114912858267791) (lf 124805308317708) (lf 114912858267791) (lf 114912858267791)) (node (lf 2023635) (lf 15571058792) (lf 2023635) (lf 2023635)) (lf 5637505031))))) (node (node (node (node (node (lf 1138821) (lf 126452763508780) (lf 1138821) (lf 1138821)) (node (lf 97318524510375) (lf 1116991671688134708) (lf 97318524510375) (lf 97318524510375)) (node (lf 8781650092566125297862) (lf 15234875406) (lf 8781650092566125297862) (lf 8781650092566125297862)) (lf 1859763)) (node (node (lf 112159850864772) (lf 125353251864666) (lf 112159850864772) (lf 112159850864772)) (node (lf 12416606359) (lf 1035930175722438714) (lf 12416606359) (lf 12416606359)) (node (lf 9076770979996205891734) (lf 6936714439023520940044) (lf 9076770979996205891734) (lf 9076770979996205891734)) (lf 2072701)) (node (node (lf 10805780631) (lf 112156226453548) (lf 10805780631) (lf 10805780631)) (node (lf 1564735) (lf 963883575995449422) (lf 1564735) (lf 1564735)) (node (lf 1013431976714698912) (lf 14899380244) (lf 1013431976714698912) (lf 1013431976714698912)) (lf 3440941)) (node (node (lf 1368103) (lf 927837186790375470) (lf 1368103) (lf 1368103)) (node (lf 5973286983) (lf 1144031961552732246) (lf 5973286983) (lf 5973286983)) (node (lf 1958059) (lf 96768029491236) (lf 1958059) (lf 1958059)) (lf 3408225))) (node (node (node (lf 1155205) (lf 98964972716084) (lf 1155205) (lf 1155205)) (node (lf 3288719401) (lf 1026919678603984948) (lf 3288719401) (lf 3288719401)) (node (lf 101553901283135817486237712) (lf 124809066578008) (lf 101553901283135817486237712) (lf 101553901283135817486237712)) (lf 16712114357)) (node (node (lf 5436219409) (lf 1144039658134208517) (lf 5436219409) (lf 5436219409)) (node (lf 8120639513) (lf 1035930176393625658) (lf 8120639513) (lf 8120639513)) (node (lf 136904298930391) (lf 14765096972) (lf 136904298930391) (lf 136904298930391)) (lf 1720444884832141374)) (node (node (lf 102264984453258) (lf 139646433132588) (lf 102264984453258) (lf 102264984453258)) (node (lf 4228325425) (lf 9150611994532729618510) (lf 4228325425) (lf 4228325425)) (node (lf 9003074085041039229124) (lf 855771900465889306) (lf 9003074085041039229124) (lf 9003074085041039229124)) (lf 3522869)) (node (node (lf 3288670245) (lf 9150548926545760272430) (lf 3288670245) (lf 3288670245)) (node (lf 1663051) (lf 1144037459110920282) (lf 1663051) (lf 1663051)) (node (lf 7315497005) (lf 1044956071641022512) (lf 7315497005) (lf 7315497005)) (lf 3359083))) (node (node (node (lf 1384583) (lf 1144016568860000314) (lf 1384583) (lf 1384583)) (node (lf 3959840787) (lf 918836586081779770) (lf 3959840787) (lf 3959840787)) (node (lf 6107586627) (lf 15235153968) (lf 6107586627) (lf 6107586627)) (lf 17114783959)) (node (node (lf 12013707411) (lf 1144052852273938437) (lf 12013707411) (lf 12013707411)) (node (lf 105015911211163) (lf 1117004865827668044) (lf 105015911211163) (lf 105015911211163)) (node (lf 12765696388194831515674) (lf 14765113358) (lf 12765696388194831515674) (lf 12765696388194831515674)) (lf 3547567)) (node (node (lf 4228079639) (lf 1035953265466703916) (lf 4228079639) (lf 4228079639)) (node (lf 55530505150531) (lf 125351037190228) (lf 55530505150531) (lf 55530505150531)) (node (lf 57731273498665) (lf 11007164452) (lf 57731273498665) (lf 57731273498665)) (lf 3342661)) (node (node (lf 1400875) (lf 9298185929530488422446) (lf 1400875) (lf 1400875)) (node (lf 44535388872717) (lf 9371972933313251541088) (lf 44535388872717) (lf 44535388872717)) (node (lf 17114718439) (lf 14899707964) (lf 17114718439) (lf 17114718439)) (lf 3252619))) (node (node (node (lf 11476770955) (lf 8926396500) (lf 11476770955) (lf 11476770955)) (node (lf 93091568025198314593222676) (lf 1026922976333430842) (lf 93091568025198314593222676) (lf 93091568025198314593222676)) (node (lf 12618104419557713690646) (lf 2056414) (lf 12618104419557713690646) (lf 12618104419557713690646)) (lf 136905641238713)) (node (node (lf 810731505810817156) (lf 98962086723628) (lf 810731505810817156) (lf 810731505810817156)) (node (lf 8389107771) (lf 9371972922318135263308) (lf 8389107771) (lf 8389107771)) (node (lf 1843297) (lf 6789149498030877360148) (lf 1843297) (lf 1843297)) (lf 3473693)) (node (node (lf 3422871587) (lf 810743597954924590) (lf 3422871587) (lf 3422871587)) (node (lf 56630151012419) (lf 126451354222676) (lf 56630151012419) (lf 56630151012419)) (node (lf 893003) (lf 12751994942) (lf 893003) (lf 893003)) (lf 3539285)) (node (node (lf 33538393350157) (lf 9371783757939645825076) (lf 33538393350157) (lf 33538393350157)) (node (lf 8707854109071898132620) (lf 9372063007504822370404) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 974931) (lf 114362497499206) (lf 974931) (lf 974931)) (lf 3359103)))) (node (node (node (node (lf 1204359) (lf 139646903238700) (lf 1204359) (lf 1204359)) (node (lf 131404458762415) (lf 9298122882434240004148) (lf 131404458762415) (lf 131404458762415)) (node (lf 8781650092566125265038) (lf 124805308399638) (lf 8781650092566125265038) (lf 8781650092566125265038)) (lf 8389599349)) (node (node (lf 5301985295) (lf 138547391594586) (lf 5301985295) (lf 5301985295)) (node (lf 12416508055) (lf 1144016568389943354) (lf 12416508055) (lf 12416508055)) (node (lf 53332287348821) (lf 96766418878476) (lf 53332287348821) (lf 53332287348821)) (lf 1711436586065690684)) (node (node (lf 12416393365) (lf 1135019264605519916) (lf 12416393365) (lf 12416393365)) (node (lf 516143) (lf 963883577471844430) (lf 516143) (lf 516143)) (node (lf 843875) (lf 846764700942696470) (lf 843875) (lf 843875)) (lf 3359023)) (node (node (lf 10847144904496058220550) (lf 9371873826633658515502) (lf 10847144904496058220550) (lf 10847144904496058220550)) (node (lf 7047094345) (lf 1026938370301657174) (lf 7047094345) (lf 7047094345)) (node (lf 1663147) (lf 103365099356196) (lf 1663147) (lf 1663147)) (lf 3514795))) (node (node (node (lf 122887) (lf 1116991672560844852) (lf 122887) (lf 122887)) (node (lf 7583703085) (lf 9150620987438333214772) (lf 7583703085) (lf 7583703085)) (node (lf 123709085573325) (lf 127558583844968) (lf 123709085573325) (lf 123709085573325)) (lf 2023543)) (node (node (lf 14026940559) (lf 126452897808486) (lf 14026940559) (lf 14026940559)) (node (lf 1531963) (lf 1116994970223247418) (lf 1531963) (lf 1531963)) (node (lf 136904298930377) (lf 720658413281001486) (lf 136904298930377) (lf 136904298930377)) (lf 140204310257855)) (node (node (lf 102264984453258) (lf 1135024762163740716) (lf 102264984453258) (lf 102264984453258)) (node (lf 175926021685304) (lf 9371981930616901648462) (lf 175926021685304) (lf 175926021685304)) (node (lf 1892455) (lf 10738679834) (lf 1892455) (lf 1892455)) (lf 3473723)) (node (node (lf 7046832169) (lf 1026916379263713326) (lf 7046832169) (lf 7046832169)) (node (lf 5302214667) (lf 1135032458745249882) (lf 5302214667) (lf 5302214667)) (node (lf 138554371768524) (lf 990895284463042616) (lf 138554371768524) (lf 138554371768524)) (lf 3285391))) (node (node (node (lf 1384581) (lf 1144026464464650316) (lf 1384581) (lf 1384581)) (node (lf 12148170899) (lf 7896134307331279798330) (lf 12148170899) (lf 12148170899)) (node (lf 117661905731730) (lf 1044959921408114758) (lf 117661905731730) (lf 117661905731730)) (lf 2023639)) (node (node (lf 14161207443) (lf 918829986595848236) (lf 14161207443) (lf 14161207443)) (node (lf 9224218816401005428890) (lf 8265105227498765598796) (lf 9224218816401005428890) (lf 9224218816401005428890)) (node (lf 16913268957) (lf 999883789603913748) (lf 16913268957) (lf 16913268957)) (lf 3227913)) (node (node (lf 157234323734550) (lf 1144039658134208556) (lf 157234323734550) (lf 157234323734550)) (node (lf 55531042086981) (lf 138546787336276) (lf 55531042086981) (lf 55531042086981)) (node (lf 66527500738601) (lf 11812470832) (lf 66527500738601) (lf 66527500738601)) (lf 3375437)) (node (node (lf 3959775267) (lf 9371981913024715604014) (lf 3959775267) (lf 3959775267)) (node (lf 121509793849541) (lf 1135030259722092640) (lf 121509793849541) (lf 121509793849541)) (node (lf 17114718383) (lf 108864402407486) (lf 17114718383) (lf 17114718383)) (lf 3449251))) (node (node (node (lf 13624270987) (lf 138546787287047) (lf 13624270987) (lf 13624270987)) (node (lf 103916265447589) (lf 1135009369000935482) (lf 103916265447589) (lf 103916265447589)) (node (lf 119311441748119) (lf 990873291277369356) (lf 119311441748119) (lf 119311441748119)) (lf 1121531563521933496)) (node (node (lf 5838675991) (lf 1116991671687872556) (lf 5838675991) (lf 5838675991)) (node (lf 499757) (lf 1135019264605814860) (lf 499757) (lf 499757)) (node (lf 123710025212121) (lf 999895884231999508) (lf 123710025212121) (lf 123710025212121)) (lf 3408159)) (node (node (lf 8338730055520019054755) (lf 8264979110216524578862) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 127007486189767) (lf 136347495825492) (lf 127007486189767) (lf 127007486189767)) (node (lf 909355) (lf 120959567921222) (lf 909355) (lf 909355)) (lf 3473751)) (node (node (lf 90673421238059478307651596) (lf 8265060178308352278580) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 44535523139599) (lf 1144040757645934694) (lf 44535523139599) (lf 44535523139599)) (node (lf 679987) (lf 14765654096) (lf 679987) (lf 679987)) (lf 3473791)))) (node (node (node (node (lf 1335443) (lf 95665028186117) (lf 1335443) (lf 1335443)) (node (lf 7010555477762724118670) (lf 1116991671688183860) (lf 7010555477762724118670) (lf 7010555477762724118670)) (node (lf 62128917192783) (lf 124805308432410) (lf 62128917192783) (lf 62128917192783)) (lf 8389566565)) (node (node (lf 927820697673220230) (lf 1144037459715145824) (lf 927820697673220230) (lf 927820697673220230)) (node (lf 1107989974287270054) (lf 9150593969139103825978) (lf 1107989974287270054) (lf 1107989974287270054)) (node (lf 66526426865737) (lf 103363488743436) (lf 66526426865737) (lf 66526426865737)) (lf 1139548161054703836)) (node (node (lf 14564139161) (lf 1117005965339246636) (lf 14564139161) (lf 14564139161)) (node (lf 69823216705583) (lf 113257214591054) (lf 69823216705583) (lf 69823216705583)) (node (lf 1859747) (lf 104463671476246) (lf 1859747) (lf 1859747)) (lf 3522863)) (node (node (lf 127005338427555) (lf 1026916379263664174) (lf 127005338427555) (lf 127005338427555)) (node (lf 14564270279) (lf 1135024762163953750) (lf 14564270279) (lf 14564270279)) (node (lf 8389533805) (lf 101166881374256) (lf 8389533805) (lf 8389533805)) (lf 3457381))) (node (node (node (lf 1171591) (lf 1144013269854748679) (lf 1171591) (lf 1171591)) (node (lf 97318457376912) (lf 9298276004821570879540) (lf 97318457376912) (lf 97318457376912)) (node (lf 8265082710607389065360) (lf 1044959919126413348) (lf 8265082710607389065360) (lf 8265082710607389065360)) (lf 8523800679)) (node (node (lf 11879587985) (lf 1144040757645852679) (lf 11879587985) (lf 11879587985)) (node (lf 94905178115550791936065562) (lf 9372080998813587701818) (lf 94905178115550791936065562) (lf 94905178115550791936065562)) (node (lf 1117015867454570648) (lf 792721504877281294) (lf 1117015867454570648) (lf 1117015867454570648)) (lf 1148555360443547838)) (node (node (lf 4093861901) (lf 136347495645228) (lf 4093861901) (lf 4093861901)) (node (lf 4765294659) (lf 9298276019115222040654) (lf 4765294659) (lf 4765294659)) (node (lf 108203214782563297027211302) (lf 7674701303260138422298) (lf 108203214782563297027211302) (lf 108203214782563297027211302)) (lf 3375425)) (node (node (lf 12416524455) (lf 1135002771931217966) (lf 12416524455) (lf 12416524455)) (node (lf 13758980291) (lf 1135033558256894042) (lf 13758980291) (lf 13758980291)) (node (lf 7584211023) (lf 14899675192) (lf 7584211023) (lf 7584211023)) (lf 3457393))) (node (node (node (lf 1646737) (lf 113258758275150) (lf 1646737) (lf 1646737)) (node (lf 12550824099) (lf 8486430117691059191866) (lf 12550824099) (lf 12550824099)) (node (lf 48933972254741) (lf 15235416144) (lf 48933972254741) (lf 48933972254741)) (lf 66527500640313)) (node (node (lf 1220629) (lf 1026916379263352876) (lf 1220629) (lf 1220629)) (node (lf 4094124077) (lf 112157702963276) (lf 4094124077) (lf 4094124077)) (node (lf 140202833862871) (lf 846764700808478740) (lf 140202833862871) (lf 140202833862871)) (lf 3195149)) (node (node (lf 123156108083344) (lf 138546787516460) (lf 123156108083344) (lf 123156108083344)) (node (lf 125907571876035) (lf 1117015860944044116) (lf 125907571876035) (lf 125907571876035)) (node (lf 136904835915977) (lf 120958896832572) (lf 136904835915977) (lf 136904835915977)) (lf 3408207)) (node (node (lf 11745452171) (lf 9298276001523035996206) (lf 11745452171) (lf 11745452171)) (node (lf 130306960662733) (lf 9372081019704308629600) (lf 130306960662733) (lf 130306960662733)) (node (lf 13577312605488510992464) (lf 14765506622) (lf 13577312605488510992464) (lf 13577312605488510992464)) (lf 3219847))) (node (node (node (lf 1155085) (lf 1026938371710943318) (lf 1155085) (lf 1155085)) (node (lf 103915996881045) (lf 8412679170193105797178) (lf 103915996881045) (lf 103915996881045)) (node (lf 122609976631495) (lf 720660612170072076) (lf 122609976631495) (lf 122609976631495)) (lf 1121530463204868280)) (node (node (lf 14429642899) (lf 102260621656108) (lf 14429642899) (lf 14429642899)) (node (lf 68723570810925) (lf 9372081008709192351820) (lf 68723570810925) (lf 68723570810925)) (node (lf 123710025179297) (lf 990895282047123476) (lf 123710025179297) (lf 123710025179297)) (lf 3195173)) (node (node (lf 55528894341157) (lf 7600977388355065577518) (lf 55528894341157) (lf 55528894341157)) (node (lf 127008023044291) (lf 1144050653250650196) (lf 127008023044291) (lf 127008023044291)) (node (lf 109412288176133264657432618) (lf 120960775880792) (lf 109412288176133264657432618) (lf 109412288176133264657432618)) (lf 3359067)) (node (node (lf 26941189349415) (lf 8265069185507607035956) (lf 26941189349415) (lf 26941189349415)) (node (lf 12322920480632667160590) (lf 1144050653250650224) (lf 12322920480632667160590) (lf 12322920480632667160590)) (node (lf 2007251) (lf 14899937368) (lf 2007251) (lf 2007251)) (lf 98964972404780)))) (node (node (node (node (lf 106501) (lf 918833288956182580) (lf 106501) (lf 106501)) (node (lf 8781505959233624260750) (lf 1008905280094470196) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 62128917192777) (lf 124807187529788) (lf 62128917192777) (lf 62128917192777)) (lf 7852564533)) (node (node (lf 3288473615) (lf 125351842578439) (lf 3288473615) (lf 3288473615)) (node (lf 1107989973884518550) (lf 1026922977138868282) (lf 1107989973884518550) (lf 1107989973884518550)) (node (lf 103971162662587912732344344) (lf 114358605185036) (lf 103971162662587912732344344) (lf 103971162662587912732344344)) (lf 9335178535360133824700)) (node (node (lf 6107389979) (lf 125351037141036) (lf 6107389979) (lf 6107389979)) (node (lf 17114325179) (lf 1008919573745631310) (lf 17114325179) (lf 17114325179)) (node (lf 107598678076773038304280612) (lf 14899396630) (lf 107598678076773038304280612) (lf 107598678076773038304280612)) (lf 3375413)) (node (node (lf 2751782949) (lf 1135002771931168814) (lf 2751782949) (lf 2751782949)) (node (lf 15638012101) (lf 1026943867054456922) (lf 15638012101) (lf 15638012101)) (node (lf 7315693645) (lf 103365904662576) (lf 7315693645) (lf 7315693645)) (lf 3408231))) (node (node (node (lf 598033) (lf 102262098051077) (lf 598033) (lf 598033)) (node (lf 11879645328) (lf 918836584202731578) (lf 11879645328) (lf 11879645328)) (node (lf 1728595) (lf 1044959919260631078) (lf 1728595) (lf 1728595)) (lf 16712130791)) (node (node (lf 1812111379) (lf 138546787516423) (lf 1812111379) (lf 1812111379)) (node (lf 105016045559963) (lf 963882476215369804) (lf 105016045559963) (lf 105016045559963)) (node (lf 1558312547387064394) (lf 10738581518) (lf 1558312547387064394) (lf 1558312547387064394)) (lf 3293443)) (node (node (lf 156134677889036) (lf 123152819290156) (lf 156134677889036) (lf 156134677889036)) (node (lf 14161600707) (lf 1117010363385823316) (lf 14161600707) (lf 14161600707)) (node (lf 9076870067985174806694) (lf 118757591285786) (lf 9076870067985174806694) (lf 9076870067985174806694)) (lf 3522881)) (node (node (lf 15637749925) (lf 9298167915131978907694) (lf 15637749925) (lf 15637749925)) (node (lf 927853687049044106) (lf 139646433362010) (lf 927853687049044106) (lf 927853687049044106)) (node (lf 7449927727) (lf 104466221613116) (lf 7449927727) (lf 7449927727)) (lf 3359091))) (node (node (node (lf 7379454317793767374980) (lf 8926216276) (lf 7379454317793767374980) (lf 7379454317793767374980)) (node (lf 33538930286613) (lf 9371873833230728282170) (lf 33538930286613) (lf 33538930286613)) (node (lf 1761367) (lf 15235530972) (lf 1761367) (lf 1761367)) (lf 13872496542763149099064)) (node (node (lf 5704687637) (lf 1144009971319816236) (lf 5704687637) (lf 5704687637)) (node (lf 4094124085) (lf 8486511192379956658252) (lf 4094124085) (lf 4094124085)) (node (lf 139653010940118) (lf 10738630676) (lf 139653010940118) (lf 139653010940118)) (lf 3277079)) (node (node (lf 123156108083344) (lf 7527082325669036064814) (lf 123156108083344) (lf 123156108083344)) (node (lf 1026932878448541828) (lf 125351842578516) (lf 1026932878448541828) (lf 1026932878448541828)) (node (lf 9150634525732254580904) (lf 936853186835775550) (lf 9150634525732254580904) (lf 9150634525732254580904)) (lf 3244369)) (node (node (lf 26941055131685) (lf 837768492777685044) (lf 26941055131685) (lf 26941055131685)) (node (lf 130306960629901) (lf 1117018059967430756) (lf 130306960629901) (lf 130306960629901)) (node (lf 974965) (lf 118760409858116) (lf 974965) (lf 974965)) (lf 3441021))) (node (node (node (lf 81000834017446539126980612) (lf 1117010364392734806) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 9002839869819446395028) (lf 9298122885732774887482) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 135804653068439) (lf 846764700271607820) (lf 135804653068439) (lf 135804653068439)) (lf 1007675)) (node (node (lf 3825410069) (lf 102262098051116) (lf 3825410069) (lf 3825410069)) (node (lf 12685099188) (lf 113257214541902) (lf 12685099188) (lf 12685099188)) (node (lf 123709890896033) (lf 104463537258516) (lf 123709890896033) (lf 123709890896033)) (lf 3211559)) (node (node (lf 1026913085091496068) (lf 918829989012013102) (lf 1026913085091496068) (lf 1026913085091496068)) (node (lf 8486466157489772093574) (lf 1035945568885227606) (lf 8486466157489772093574) (lf 8486466157489772093574)) (node (lf 1941707) (lf 1802400) (lf 1941707) (lf 1941707)) (lf 3490139)) (node (node (lf 91277957880799342247591950) (lf 98962086985780) (lf 91277957880799342247591950) (lf 91277957880799342247591950)) (node (lf 122609573945487) (lf 124809469067276) (lf 122609573945487) (lf 122609573945487)) (node (lf 2023603) (lf 15571075176) (lf 2023603) (lf 2023603)) (lf 117656670355500))))) (node (node (node (node (node (lf 1204357) (lf 8926396460) (lf 1204357) (lf 1204357)) (node (lf 105015240155307) (lf 1144013269855010868) (lf 105015240155307) (lf 105015240155307)) (node (lf 8191291231262545068174) (lf 124805308383252) (lf 8191291231262545068174) (lf 8191291231262545068174)) (lf 1728691)) (node (node (lf 1171471) (lf 125353386082394) (lf 1171471) (lf 1171471)) (node (lf 12819308711) (lf 102262098313274) (lf 12819308711) (lf 12819308711)) (node (lf 9076798002144061472918) (lf 999889286625263628) (lf 9076798002144061472918) (lf 9076798002144061472918)) (lf 1711436586065756268)) (node (node (lf 12416393367) (lf 1008918473160097836) (lf 12416393367) (lf 12416393367)) (node (lf 4228341807) (lf 8265105228598277226574) (lf 4228341807) (lf 4228341807)) (node (lf 1013431976446263456) (lf 127553281785876) (lf 1013431976446263456) (lf 1013431976446263456)) (lf 3457325)) (node (node (lf 25841275035683) (lf 8412643134799017001006) (lf 25841275035683) (lf 25841275035683)) (node (lf 5436416069) (lf 1008923971792142422) (lf 5436416069) (lf 5436416069)) (node (lf 1859787) (lf 101166076067876) (lf 1859787) (lf 1859787)) (lf 3440993))) (node (node (node (lf 1220741) (lf 1026919680013271092) (lf 1220741) (lf 1220741)) (node (lf 3288719377) (lf 9150611980239078457396) (lf 3288719377) (lf 3288719377)) (node (lf 101553901350691461298487312) (lf 15235514528) (lf 101553901350691461298487312) (lf 101553901350691461298487312)) (lf 16980549861)) (node (node (lf 9731956877) (lf 1144039658604183652) (lf 9731956877) (lf 9731956877)) (node (lf 16711622837) (lf 9150620990736868098106) (lf 16711622837) (lf 16711622837)) (node (lf 123709622509721) (lf 14899314700) (lf 123709622509721) (lf 123709622509721)) (lf 1720444884832075838)) (node (node (lf 10403070090) (lf 1008923970718318636) (lf 10403070090) (lf 10403070090)) (node (lf 4094107697) (lf 9298185947122674466894) (lf 4094107697) (lf 4094107697)) (node (lf 9003074085041039229092) (lf 972865490777735194) (lf 9003074085041039229092) (lf 9003074085041039229092)) (lf 3359035)) (node (node (lf 3825541157) (lf 9298122879135705120814) (lf 3825541157) (lf 3825541157)) (node (lf 5302231115) (lf 1035953265466703962) (lf 5302231115) (lf 5302231115)) (node (lf 16980484325) (lf 14765391920) (lf 16980484325) (lf 16980484325)) (lf 3391851))) (node (node (node (lf 1646727) (lf 1026932874152804428) (lf 1646727) (lf 1646727)) (node (lf 11289668610479358230546) (lf 9298077849736501100602) (lf 11289668610479358230546) (lf 11289668610479358230546)) (node (lf 6107586579) (lf 15235219512) (lf 6107586579) (lf 6107586579)) (lf 2089207)) (node (node (lf 14161191059) (lf 1144052852743716988) (lf 14161191059) (lf 14161191059)) (node (lf 9224227824150620029098) (lf 1135019264605585484) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 139103322218701) (lf 14899331086) (lf 139103322218701) (lf 139103322218701)) (lf 3383707)) (node (node (lf 4228079631) (lf 125351842578476) (lf 4228079631) (lf 4228079631)) (node (lf 55531042021443) (lf 126450683035732) (lf 55531042021443) (lf 55531042021443)) (node (lf 66528037642343) (lf 846773497706807344) (lf 66528037642343) (lf 66528037642343)) (lf 3162439)) (node (node (lf 3154485291) (lf 9371972905825460846638) (lf 3154485291) (lf 3154485291)) (node (lf 12249124497688531386436) (lf 1035951067114553440) (lf 12249124497688531386436) (lf 12249124497688531386436)) (node (lf 16040911055) (lf 127555966140476) (lf 16040911055) (lf 16040911055)) (lf 3375481))) (node (node (node (lf 13624254603) (lf 136348368306260) (lf 13624254603) (lf 13624254603)) (node (lf 103916265447603) (lf 1035930175722389562) (lf 103916265447603) (lf 103916265447603)) (node (lf 12618104419007622332438) (lf 15571116136) (lf 12618104419007622332438) (lf 12618104419007622332438)) (lf 136905641107641)) (node (node (lf 98966046916740) (lf 1008905279020367916) (lf 98966046916740) (lf 98966046916740)) (node (lf 4094074925) (lf 1035940071998275660) (lf 4094074925) (lf 4094074925)) (node (lf 193520556769360) (lf 91269397528596) (lf 193520556769360) (lf 193520556769360)) (lf 3490077)) (node (node (lf 11208532131) (lf 9150395804158429397038) (lf 11208532131) (lf 11208532131)) (node (lf 56630687948871) (lf 1117019159478976596) (lf 56630687948871) (lf 56630687948871)) (node (lf 892971) (lf 120959433703492) (lf 892971) (lf 892971)) (lf 3359063)) (node (node (lf 33538124849165) (lf 7600977391653600460852) (lf 33538124849165) (lf 33538124849165)) (node (lf 8707854107422429315212) (lf 9372081021903331885156) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 974899) (lf 118760544075846) (lf 974899) (lf 974899)) (lf 3383707)))) (node (node (node (node (lf 1204363) (lf 927837185984806919) (lf 1204363) (lf 1204363)) (node (lf 96218744414351) (lf 1008905279020679220) (lf 96218744414351) (lf 96218744414351)) (node (lf 8781650092016033906830) (lf 124809469149206) (lf 8781650092016033906830) (lf 8781650092016033906830)) (lf 8121131109)) (node (node (lf 81605370723237347941498886) (lf 138546787336199) (lf 81605370723237347941498886) (lf 81605370723237347941498886)) (node (lf 16577405079) (lf 8412724206189379584058) (lf 16577405079) (lf 16577405079)) (node (lf 66526426882133) (lf 7010609501709550452748) (lf 66526426882133) (lf 66526426882133)) (lf 14020088513050675347516)) (node (node (lf 14563877013) (lf 1144026463994478636) (lf 14563877013) (lf 14563877013)) (node (lf 8523341871) (lf 9298122896727891165262) (lf 8523341871) (lf 8523341871)) (node (lf 1876195) (lf 855771900197453846) (lf 1876195) (lf 1876195)) (lf 3408175)) (node (node (lf 10847144907794660253702) (lf 963865983540953134) (lf 10847144907794660253702) (lf 10847144907794660253702)) (node (lf 7047159881) (lf 9150611998930776129622) (lf 7047159881) (lf 7047159881)) (node (lf 9224444023323630321834) (lf 114360215797796) (lf 9224444023323630321834) (lf 9224444023323630321834)) (lf 3375461))) (node (node (node (lf 188423) (lf 1135006071070359604) (lf 188423) (lf 188423)) (node (lf 7583703081) (lf 1116991671688364084) (lf 7583703081) (lf 7583703081)) (node (lf 123709085573321) (lf 1859744) (lf 123709085573321) (lf 123709085573321)) (lf 8523817079)) (node (node (lf 10805715085) (lf 1117019160351539302) (lf 10805715085) (lf 10805715085)) (node (lf 94905178124558541550665770) (lf 1135009369001164858) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (node (lf 136904298930329) (lf 82472901722126) (lf 136904298930329) (lf 136904298930329)) (lf 140203773386943)) (node (node (lf 102264984453258) (lf 123151745499180) (lf 102264984453258) (lf 102264984453258)) (node (lf 175926021685296) (lf 1117005965339525198) (lf 175926021685296) (lf 175926021685296)) (node (lf 57731273252903) (lf 999895884634652698) (lf 57731273252903) (lf 57731273252903)) (lf 3506491)) (node (node (lf 7046897705) (lf 1035923578652672046) (lf 7046897705) (lf 7046897705)) (node (lf 6107521091) (lf 1144039658134208602) (lf 6107521091) (lf 6107521091)) (node (lf 1957999) (lf 107764488110136) (lf 1957999) (lf 1957999)) (lf 3375473))) (node (node (node (lf 1646725) (lf 113255335444487) (lf 1646725) (lf 1646725)) (node (lf 1532083) (lf 927843783860142138) (lf 1532083) (lf 1532083)) (node (lf 48933972369477) (lf 15235334214) (lf 48933972369477) (lf 48933972369477)) (lf 2039929)) (node (node (lf 12013756563) (lf 95663149137964) (lf 12013756563) (lf 12013756563)) (node (lf 9224227823600260169882) (lf 9298122895628379537484) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 16913244364) (lf 738678309751390228) (lf 16913244364) (lf 16913244364)) (lf 3260681)) (node (node (lf 157234323734542) (lf 126451354222636) (lf 157234323734542) (lf 157234323734542)) (node (lf 97926090784102505085681668) (lf 139646433181780) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 66528037642313) (lf 120958628397112) (lf 66528037642313) (lf 66528037642313)) (lf 3440973)) (node (node (lf 3959775243) (lf 1116988373153480750) (lf 3959775243) (lf 3959775243)) (node (lf 112713566560397) (lf 1144037459111051360) (lf 112713566560397) (lf 112713566560397)) (node (lf 16040714415) (lf 114361960628286) (lf 16040714415) (lf 16040714415)) (lf 3473785))) (node (node (node (lf 11476885643) (lf 139646433132549) (lf 11476885643) (lf 11476885643)) (node (lf 103916265447573) (lf 1144016568389894202) (lf 103916265447573) (lf 103916265447573)) (node (lf 122610110881991) (lf 999880490532110348) (lf 122610110881991) (lf 122610110881991)) (lf 1121531563521802424)) (node (node (lf 5838659603) (lf 1135006070465789996) (lf 5838659603) (lf 5838659603)) (node (lf 8389107757) (lf 1144026463994773580) (lf 8389107757) (lf 8389107757)) (node (lf 123710025212113) (lf 96766955749396) (lf 123710025212113) (lf 123710025212113)) (lf 3490079)) (node (node (lf 1351717) (lf 8486340039101441851438) (lf 1351717) (lf 1351717)) (node (lf 127008023060679) (lf 138546787516500) (lf 127008023060679) (lf 127008023060679)) (node (lf 811083) (lf 13288865862) (lf 811083) (lf 811083)) (lf 3178841)) (node (node (lf 90673421238057828838834188) (lf 918833287546896436) (lf 90673421238057828838834188) (lf 90673421238057828838834188)) (node (lf 44535523106831) (lf 9298276032309361573990) (lf 44535523106831) (lf 44535523106831)) (node (lf 111830139851395718072385586) (lf 14899871824) (lf 111830139851395718072385586) (lf 111830139851395718072385586)) (lf 3506559)))) (node (node (node (node (lf 1597587) (lf 95666438012974) (lf 1597587) (lf 1597587)) (node (lf 8781505959783715651750) (lf 1135006070466101300) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 62127843434513) (lf 124809469181978) (lf 62127843434513) (lf 62127843434513)) (lf 8389566549)) (node (node (lf 927837190414786694) (lf 1035953267547095140) (lf 927837190414786694) (lf 927837190414786694)) (node (lf 1107989974287270038) (lf 9298167921729048674362) (lf 1107989974287270038) (lf 1107989974287270038)) (node (lf 66526426865689) (lf 999906878811570188) (lf 66526426865689) (lf 66526426865689)) (lf 1139548161054703804)) (node (node (lf 1269787) (lf 117653516222508) (lf 1269787) (lf 1269787)) (node (lf 8523341883) (lf 1117005965339344974) (lf 8523341883) (lf 8523341883)) (node (lf 1876069) (lf 107762206408726) (lf 1876069) (lf 1876069)) (lf 3309873)) (node (node (lf 15503515811) (lf 1035923578652622894) (lf 15503515811) (lf 15503515811)) (node (lf 15638012103) (lf 1144031961552912470) (lf 15638012103) (lf 15638012103)) (node (lf 7584194637) (lf 7010609521500759752752) (lf 7584194637) (lf 7584194637)) (lf 3506533))) (node (node (node (lf 1237127) (lf 918836587491065914) (lf 1237127) (lf 1237127)) (node (lf 11879694504) (lf 9372062981116543303732) (lf 11879694504) (lf 11879694504)) (node (lf 1008921229322190992) (lf 15235055652) (lf 1008921229322190992) (lf 1008921229322190992)) (lf 8523800663)) (node (node (lf 14027071633) (lf 1144040758250029158) (lf 14027071633) (lf 14027071633)) (node (lf 94905178124557991190806554) (lf 927853679062138956) (lf 94905178124557991190806554) (lf 94905178124557991190806554)) (node (lf 1117012018962432152) (lf 846764700405825550) (lf 1117012018962432152) (lf 1117012018962432152)) (lf 1148555359906676926)) (node (node (lf 4093812749) (lf 138546787336236) (lf 4093812749) (lf 4093812749)) (node (lf 13356277955) (lf 9372081009808703979598) (lf 13356277955) (lf 13356277955)) (node (lf 131407277777063) (lf 104463939911706) (lf 131407277777063) (lf 131407277777063)) (lf 3408193)) (node (node (lf 15637749927) (lf 1144009971320176686) (lf 15637749927) (lf 15637749927)) (node (lf 13758980235) (lf 1144040757645852762) (lf 13758980235) (lf 13758980235)) (node (lf 7584210991) (lf 7231979464182001549372) (lf 7584210991) (lf 7584210991)) (lf 3482023))) (node (node (node (lf 1384601) (lf 1135020364721520718) (lf 1384601) (lf 1384601)) (node (lf 12550824083) (lf 927843785336537146) (lf 12550824083) (lf 12550824083)) (node (lf 12544308436063486623812) (lf 124809469689944) (lf 12544308436063486623812) (lf 12544308436063486623812)) (lf 13872496543863466164312)) (node (node (lf 3556941843) (lf 95665028186156) (lf 3556941843) (lf 3556941843)) (node (lf 499771) (lf 1135019264605634636) (lf 499771) (lf 499771)) (node (lf 140202833862863) (lf 855771900063236116) (lf 140202833862863) (lf 140202833862863)) (lf 3162383)) (node (node (lf 15033704600) (lf 139646433361964) (lf 15033704600) (lf 15033704600)) (node (lf 918844288368394372) (lf 1135030259721961556) (lf 918844288368394372) (lf 918844288368394372)) (node (lf 1117020816129425608) (lf 122058408460348) (lf 1117020816129425608) (lf 1117020816129425608)) (lf 3457359)) (node (node (lf 12550758563) (lf 9372080992216517935150) (lf 12550758563) (lf 12550758563)) (node (lf 121510062301325) (lf 9150621013826612281444) (lf 121510062301325) (lf 121510062301325)) (node (lf 13577312605488510992432) (lf 14899724350) (lf 13577312605488510992432) (lf 13577312605488510992432)) (lf 3375485))) (node (node (node (lf 5167489035) (lf 1026938371845161046) (lf 5167489035) (lf 5167489035)) (node (lf 6936804533563976614036) (lf 8486466146488078221370) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 122609976631447) (lf 990876589812301836) (lf 122609976631447) (lf 122609976631447)) (lf 1024123)) (node (node (lf 963853893275631750) (lf 1008908577555300396) (lf 963853893275631750) (lf 963853893275631750)) (node (lf 8389107765) (lf 963883575726997582) (lf 8389107765) (lf 8389107765)) (node (lf 123710025113761) (lf 8560136008302017871892) (lf 123710025113761) (lf 123710025113761)) (lf 3227941)) (node (node (lf 88253503491431971867082756) (lf 918829987132964910) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 127008023109831) (lf 1144052852273938516) (lf 127008023109831) (lf 127008023109831)) (node (lf 1958125) (lf 122060287508568) (lf 1958125) (lf 1958125)) (lf 3391835)) (node (node (lf 26941189349391) (lf 9150512901047276126260) (lf 26941189349391) (lf 26941189349391)) (node (lf 114912858300559) (lf 1144052852273938544) (lf 114912858300559) (lf 114912858300559)) (node (lf 2007219) (lf 127557845188696) (lf 2007219) (lf 2007219)) (lf 102263507337260)))) (node (node (node (node (lf 172037) (lf 98961684070405) (lf 172037) (lf 172037)) (node (lf 1450033) (lf 9150593965840568942644) (lf 1450033) (lf 1450033)) (node (lf 62128917192721) (lf 124807321747518) (lf 62128917192721) (lf 62128917192721)) (lf 7852433461)) (node (node (lf 5435957263) (lf 125353386180708) (lf 5435957263) (lf 5435957263)) (node (lf 1515577) (lf 9150611983537613340730) (lf 1515577) (lf 1515577)) (node (lf 103972048106303450790821912) (lf 990910674673270796) (lf 103972048106303450790821912) (lf 103972048106303450790821912)) (lf 2089087)) (node (node (lf 6107127827) (lf 7516880940) (lf 6107127827) (lf 6107127827)) (node (lf 140200551866543) (lf 9150593980134220103758) (lf 140200551866543) (lf 140200551866543)) (node (lf 107598678076771388835266596) (lf 747685509408800794) (lf 107598678076771388835266596) (lf 107598678076771388835266596)) (lf 3391797)) (node (node (lf 3288670247) (lf 1144009971320127534) (lf 3288670247) (lf 3288670247)) (node (lf 14564335817) (lf 123152819290202) (lf 14564335817) (lf 14564335817)) (node (lf 7315693613) (lf 104465416306736) (lf 7315693613) (lf 7315693613)) (lf 3424615))) (node (node (node (lf 79791760605869320014184452) (lf 102263507779642) (lf 79791760605869320014184452) (lf 79791760605869320014184452)) (node (lf 1466419) (lf 918836584605384762) (lf 1466419) (lf 1466419)) (node (lf 5839167571) (lf 15235072038) (lf 5839167571) (lf 5839167571)) (lf 16712130775)) (node (node (lf 3422724115) (lf 139646433361927) (lf 3422724115) (lf 3422724115)) (node (lf 103916399648923) (lf 112156226519116) (lf 103916399648923) (lf 103916399648923)) (node (lf 1558312547387064346) (lf 990896381156114446) (lf 1558312547387064346) (lf 1558312547387064346)) (lf 3416479)) (node (node (lf 1279055281267048460) (lf 1117015860944044076) (lf 1279055281267048460) (lf 1279055281267048460)) (node (lf 14161633475) (lf 1135024762163740756) (lf 14161633475) (lf 14161633475)) (node (lf 1908841) (lf 14765211674) (lf 1908841) (lf 1908841)) (lf 3547567)) (node (node (lf 12416589993) (lf 9371954891426951331886) (lf 12416589993) (lf 12416589993)) (node (lf 1679437) (lf 1135043453861691482) (lf 1679437) (lf 1679437)) (node (lf 8523735119) (lf 990899682778054716) (lf 8523735119) (lf 8523735119)) (lf 3424627))) (node (node (node (lf 1006739467) (lf 125353251864660) (lf 1006739467) (lf 1006739467)) (node (lf 93091568025198314593337380) (lf 963872580610719802) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 48934106488855) (lf 1859804) (lf 48934106488855) (lf 48934106488855)) (lf 136905775456473)) (node (node (lf 83418980840614172431630340) (lf 837768490630152236) (lf 83418980840614172431630340) (lf 83418980840614172431630340)) (node (lf 68723570860085) (lf 1008918474234003532) (lf 68723570860085) (lf 68723570860085)) (node (lf 139653010940110) (lf 6936714443421567451156) (lf 139653010940110) (lf 139653010940110)) (lf 3375389)) (node (node (lf 2617548835) (lf 810743596075876398) (lf 2617548835) (lf 2617548835)) (node (lf 1026932878649892996) (lf 1117018059967332436) (lf 1026932878649892996) (lf 1026932878649892996)) (node (lf 1117020816129196200) (lf 972881983854805054) (lf 1117020816129196200) (lf 1117020816129196200)) (lf 3342673)) (node (node (lf 24741897609229) (lf 8264979113515059462196) (lf 24741897609229) (lf 24741897609229)) (node (lf 8707854109071898132676) (lf 1135032458745348196) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 958547) (lf 14765555780) (lf 958547) (lf 958547)) (lf 3473789))) (node (node (node (lf 79174300680324) (lf 1135024762768031830) (lf 79174300680324) (lf 79174300680324)) (node (lf 9002857884217955877012) (lf 9371909862027747311674) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 9076798002144061571270) (lf 120957017620492) (lf 9076798002144061571270) (lf 9076798002144061571270)) (lf 2072827)) (node (node (lf 5972893717) (lf 1135009369000722476) (lf 5972893717) (lf 5972893717)) (node (lf 138551150198964) (lf 1117005965339295822) (lf 138551150198964) (lf 138551150198964)) (node (lf 123709622460577) (lf 107762072190996) (lf 123709622460577) (lf 123709622460577)) (lf 3227943)) (node (node (lf 8412526037914533249156) (lf 9371864819434403758126) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 8486466157489704943750) (lf 117655261102166) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 1941675) (lf 1818784) (lf 1941675) (lf 1941675)) (lf 3539291)) (node (node (lf 91277957943850287122169870) (lf 1008905279020630068) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 131405666967695) (lf 15234859020) (lf 131405666967695) (lf 131405666967695)) (lf 2056419) (lf 8926216236))))))
set_option maxRecDepth 524288 in
private def p24211 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x110c2314ec38c8e1ac235bc683063e1ada708cef305a2384451a84b1942a19ec76187d70d8e1dd408d84b09df31b1c3814ee38b663b8a77bc5fd058d3bd62d986a0896319ec2584ef39c2228d41788dc49c2328547698df9098e38444f88a050eea0ea4363874d1de63934513859d069a0f2c03d88ec9de73b4c50a8df91c221dd4363874d0e06281426389f107520b44348869311da01ec2d283cb06860d34513850f0a5605bc0f8822d145d3bc63d485749ddf19143584eed8cee18dc3524eeb8d7e1f62774c4130bb1384633d84c713e228141d48e109dcf074c2c74ee38cf612d47718e9e9dcb1cd41974ee38eea1a8436385dd0fae1a1a770c7e70ee93a7e33d84c1097e15ac74f4edf86221a9a76ec6790d4d3b6e02a805902a93b6631b8a2d12ce282c76bc37702b13b562df86a69da7055c6bf4ed18cee168c17782210d1a0cbc3c5c7d90fb61cda25ac6770fca1fa436386bf0fae1ddc25a46c38d861e2a717c6831c5d12d626084bf0aca177c34344b19d0a12fa11cc4b100b212d211bc23900a608da767c683063a37fa243c5a11d95120624385fb09013b361dd83b900353b2e33c86871d931c54763c6790c6a16e435145358a1a14d2762c5110b8e0ddc324853c9d871a2c30b8a049d830c7c3594ebf86421aca75ec1b70362149a75dce170d4117a625e85e90ae93ae636387a50ae93ade3a9878d0e111df6361877c9d6b046c2604eb38cf23acc34387d70d8e1dd43f28e3a9d670eac2df86790bba177c3508eab09793ac63ed87769d5f0edc1da801a9d5b1a84755c4370eed3aa600b81269d4f01c419f80d100353a9611685d69d4715042994ea18f3e1faa74fc5e50d413a76289851500353a6e31b86a08ea31edc3a84e99898e16ac34d43a78b32104c1d3807b07913a5e2eb8e958fb21f6c3d84e939c121eba386c70d1d231f9c3d74e8f8b663a3633c86a28e2b39ec3f246c58d8a1c523cfc7cd0f3d3a2e0e581fa8447071c11181fa9c2b38542ba4e8986ce14d273bc1231a551db63d087b70ed91aa63548e7703f50fce2ba877b0f6e1ea20fbc5670ae617640fb83f29d0716042bb8e828d4319e43504e879c262812742c44114093a0e31385269d0312f41e48e7f8eea1f9c3a64e7d8eea39ee3f387d68e271edc3894e798cf2072c18a82030d5239de38987b70fd91b3e3d686ce9ceb094c30480cd052d39ce19b8378850300a40d8816702fd09de13b85f7050139c605a815c818f031c06286089cdf092c1634e6d8c9a03da735c249052d39a6013862501d1056632581589ccf11a423886089ad70e141c58d6a9ccb059c0be4e6382d6076a730c5c70766163a070c0c301c1397e061810d01c111e623c84750c11397608881529cb736042e98d729cb302bc0a9407f804a01fa37ac7d50de91d1e3e987468e531ca43ed86ec8d1f1b1c3eb868e9caf19dc393872f0d8e1b0c3eb877d097e13042ef85650d1d39561898e53811a053a728c2b51c9f17b426146c182ea0bcc3604e4d8cfe169c31386969c970e8402e4e498f7e1f34395474f8182039a360c34d0c3601ec285851f0f261b04382874f1c6615cc1e54e4780a212ca722c7e70e4d390e3f38782886f1afc3f444338866015421b4e0584423812719c5a51c65390633c83150b82072c3538e37056538fe125827e8a4b143c2924e3d8c9a182271dc6790b7e0eac35085e5097938e633c831702320b840e482b299bf0bcc0ba80dd19bd38c63f8832f0e7b1b1439e4e2b873619aa711c123056d2b9e127860893932724176894e945738243c149c994562fa45f68e2313922fac310867f0d2e22ac2d58ae7129e356403d8c95015e02124e4c9c9154a389e18b82e51c71272633c8e27139238c43eb86c70fca1a9c2e08e2a9c6319e41788e3a9c5b18642d18e2c939319e471481d31392253c2e086a70fca1b1c3eb8e069c5b0bd43444e298d06093c1634e278d0638c2711cbed06220b445f68e230cfe1a0c5f58bb1154a048c7144e2397da389c5528e230d8e1cd47164e3b8d1a168c4a74e2d89ca055c4a78e05044238b2711c7e50eea2fb47138aa50cf21a94353824f0bca15ac2e089c903a60c6c16781171c4538a633c8e289c4b0ac42f08e249c7319e408c8e299c521b1c3eb868b0bba178435282b11c6f1fa471ac7db0e5138a633c87270fca0ac42f386a49c4f19e471487290e5e1afc36187e90efa389a719c07b03dd389e33c86a50d4e17942b581191c4713145d84e1d84820aba515ce2317d619fc5f68e27154a28ac70e8e31860a0c644e48e2f849e074c1634e1d97da18bc33c8e1c9457388c5f58bed0c5e13940ab8311145638b66b28e2b86362722714c11905a20acc0e4894e9c4f2fb43178679062e387670e86a49c4b0acc2b386889c472fb431786791c461f5c36387e506221a92711c60d17da19e4178868a9c430e742af4e1f8cf21dd43bb86c70d7e1f5c3f486870ac61a8270ec7e50d8e1e0c5b28e1b892613a270cc6790b82071c3518e178aea1fa470ac7db0f4d28ae33c82d105f6253c51582a11c19384e33d8e11888212f2707c67b02460aca706c2210b820c3c19586a31c171cd4704c7e70fc9381e2d182f90d193816176832e9c070bb4700c07b0279056628885c9033214f20abc15700a205626ffc6470d71156602880570479155e2ab805b0ab1) (q (ReplayFast.packedGroup 6 0x1ac235cc6810d7137fe3408dfe82fb00a40be42cf8d060b3a34cc67f0d31020e012808282db14540b643418a260d02073c02701cd038e01380e2813300d404c453d8a2214f23a7c0270e9d03de01b80f6812f00d404b4093806a024a04ac035012902060128080810b009404240e5804e0392074c02701d1149e28785268a53143c294453b8a2214ea29cc5110a7105ee014817a830700a40c1417f805205fa0c0c02903010d66015835886af00ac1ab435d80560d721adc02b06b50d7e015835e858f1a0c16342c98d060b22165c68305950b3634182cc9c5b19dc716452b8a1e14aa34ec67f0d391a6e33f869a8d2f19fc34b46958cfe1a52799c6771e651aee35d80029e8b024c035806d80da163a46dcf45045208b446d4f4593a208844aa4f4393aa08a45f94f4186f6144c19e86089e7718240698f3a9e7f16240ec81d70c123cf6224844b00353cee2c4858700e63a7219fc33f077a003c2264f398b7214ca79bc5f30bf219aa102c207040a0a5279ac59f02ea07aa799c67b0cf22f0a796c03b090119d60798f2c8ce719cc2f886749e63044c0ae4f2f8212041c3374f2d89561202795ce11002a03240cd829c9ab7356c65c83ef1ab93c0e005800d024d1a3e33b868e9df338243c747d99e061f62393cef90e4d3ca630a859b0d1319dc3444f278c761a9a792c7230e0f1edc3834f238756384a790cc0717f63c7e0988c1499a33484668813118f5382e705832c8d1719dc3454e1d8396387278eccdd0262320a73dccdd190604c46964d8d82ea36326ddc443097d1f9673d87e49b6f36dc6dd47578f6e1d5a6dbc5191b6d3c6e1888ec89e2b31f40988d228d1f1a3c3934ec98cee3b24344446b88d61822786c185042d3bee120825e9def097c3cac7950f6e1c8a761c6251d85392672485ee9db3134c2834ec3804e00a412482a704f93b060ce8c3c846b012402682349d77391439a4eb5849e0a52757c7b70f291b363e286cd007d28b6516803e9d231e4c3e687dc9d0f08240cd4e818ede1b6e3e986da9c871dc436cc7d50db1384601b8039053923be17482ed11dd1efe3e687bf0bdd1c7e3ed871e8daf1f4c36b476d8c7211843b685308dab1f5436a4de186460a526c8c3050529363e1cf866a910f221c442805c8d9f00fc3678772945b1b343e2875c94171a0c18046f78f8a1bda3d4c0ad00b91e9608a805c82571a0c094c12b001e04a23bac1c905c60aca3b5ce130c2e159434344c5856617a42624755853a0a54064810701ed1d3612b82551d5d1a9e34085cd1d8117a6398873f0efd10de34086430b8a1aca1bace430ee90dce33d86a685030a044f18a1506e628d475a874d143d0dce1b982d1142a19ec14089e30d7e28dc70885910d1a1f5c3f3877506ea0eac4fb84d91416110c77d43759d0e28521b9c28113c61afc51b857f0af615dc18e836f9dee1aca1b6c7cd0ed50a0650a8f0d146a23b40e485ab13e228bc33e859107520dbc1408a0b06da27dc26c8a370b663b6421b85e886db0a045058f0d146a16ac4f883a911da07242d38a270a1628bc33e85910af215dc2da841306ea15d41b087a50fce1ebc2ea853f0a8228b4324853885033c3451a85ab13e20ea447681c90b4e289c2858a2f0cfa164475d8a3705020db44fb85b5082615d42ea8e910f490db62c8867d1e1a28d451785a7144e142c47681c90b5627c41d48ebb146e110c1b784d7143e1064740428186de3c3451a85ab13e20ea447681c90b4e289c2858a2f0cfa16442bc8577105a14fc2a08a2d0c8614ec29c828106c20dd44fb84d707f20db41b98a1f06b210646ed85191b1d0dd62da84130aea1d541f8436f9e1a28d42d589f1075223b40e485a7144e142c517867d0b2215ec2bb87a90a8228b41b78a0b1d7628dc32186b086df3c3451a8a2f0b4e289c3d48541145a14fc2d585790aee20b4324853b0a720a041ba836f06b2378428c8d908f533c3451a85ab13e20ea447681c90b4e289c2858a2f0cfa16442bd85771d86282c7778a370b6615d43d287a90fce1edc3d787ed0baa104c78a4ec39e1a28d42d589f1075223b40e485a7144e142c517867d0b223aec7618a369d7716cc31b8eba9ca319f408e8e509e331cfc3984f0d9e1a23b278aced913ed3b0e2bd85771d851e863db87a09e1b3c543f387d71e193c5678a8a149e2f08840ff4f158e4e0724171857b0aee383c78a8305146e191c3594f15862e383a353c30b0d4d3b6635f89e30cf21a843538f01062a3b623f2c7e50e4e1a8e33c86a30bce0aba789c78509d13c4672287d69e1f175c10f82169c9f19f418481231e0a0ac42b98e4e9e1b19f42c8868d05c623b2785c44309793c2633e812309813c1e02d823c9e0b0c247074eb58d7e28dc70884d51416110c26b89f7075619ec2c885ab13e228bc47684131d0301ec74046c78eea1b1c3c184ea8e9b19ec2c885ab13e228bc47683a9083201ec1e4874d0d8e1dd475a4f038fb61e12744c50d1d113c0631a85b90d413b7e05580949d3f055c6be44b5896a3a7a6dec5410bad1afe47682ed06223b7c35f8967063636f276fc2d111da0c4451786790b6608b47188ede9dff01ec1a683ca9d0b11ec14e47a785de088419745e98eee1e9c2f446bf861e170433c86a70fd21afc3bb8a151d0a3bea77ec6cf007d1d563d387db0ea93bee08d84be9de7) (ReplayFast.packedGroup 6 0x3dce1248f72a0973b5452b50498c2e1a2a800c6290d2d0dbe800836f0d2d411e32387bd8b9a1ef2822c6210cdd410e128819aa0830c4c0e587c2a07f0a9c337503d8c56182281dd02f024629a47918a56a01b40bc80684bea073166c2d18946a06f046c81ac441097d1b1636284c0a0670d3428f50318756170c1fa502f897e130422083ab15f940b615f8608a00b40146b2502b85e2359469682bd1ab1401615e8d2c8d8b40140a645758d8a15d2814c6870e2a1a9279fcf3f0599409e21683b31f93171c7e450258c561492811c63b0d694086030801aa03f18f429e501d82361eb27cfc6191f3d406e08d84c0a03317044c45017823612fa706c5c31c19405629f853aa0270eac1d48abaa0230bdc30c868a83ff02342e181fea01f1b4c3eb500d89b22cee22184411675402e72b82b0a0130eac04684c1200f053c802c6f10efd400e02b815486df15dc2bf836ea00317c42fb86b30b0a0b1a7ffc5cd03a60dba7fec05506b13fee02a815a9ff315cc2614ff78d861f427fac24b04f53fce6ab8d631a563fc615e81289f3b10fc7ce4fef8b520d6a7f6cf5f1fd739f43f34fe985f61a727f3c2d503920aca7f2c5cf0b1d3f8e3528a2b09d13f8612586089fbf1a2c7eec7d909d1109651684249fb70c443524fd98efa1fbc3524fd79dd61a1a7eac59b0c2a1a1a7e9c311097e1dfc3be8ee10de21fbc3c1814f1e023b742758087139216bc208837708113f46032807e9f7711047dd4fcf822201727e6c7e11f971b9c09e4fc986ee10127e3c33b06ad3f1632185c50d613f0e2d182ef0d113f0670f84bd0aca15ac34387150d413eee30b876b1c3e12f43f48fba9f7f38dc3524fbd892213a27ddc56b0d413ee60ab8d649f6f0d842304fb58a7e19aa7d9c53f06c214e27d8c77d097d3ebe06e813a9f5b14fc24586569f571c543444fa982d205ea7cac6891e220ac27adc1191eb53e1630686331f0a123c70983610ef23e5429c4fa78c1e110c2478ef09f4b131c7b845558a7a14e40db8560895b12b42aa866a9f4717a47a44d739ae635bc1f78cbc9cdb03247364fa19d6212f27cfc2f70d111cce1a78733007d3e7624784609f37169c31386949f331d9c3e34f978746379a7cac7810a7e195a778c34d1de13e4e03480929f23188479c83a30cdd3e3e77587c89f1b070c2ad4f8b8c1e150c32c4f898386157a7c3c48d1e271dac7894f858886123c709846106da1de27c1c1d3058d3e067bc84c08e630c5c3988f489eff01a404c4f7d8a8639462ce8e509de33bc43f34f7b8fd23ac43f34df59bea37f27bcce7d0d113dde2d186889eeb0d346ef4f6782363d9a3b5ceb11dd61daa7b9c62504f51b6e07886db0d793dc62d586949edf01a404a4f6d8b9a3dae31d86b09ed317346ff4f67897e3d961ba84e89ec7146c7b0c4570ec61e5a7afc5a10d0d3d6e0e58f5a9ebb39f43434f5b85ca1a247accf1105653d5e05680969eab16ac34b4f538b963bba7a8c0b702a93d3e36184e69e9b110c1d484bc9e8b172c26b86b09e7318843364f2b8382156a785c3ab09793bc622b8ebf8ec21de2743c6110926195a73cc61b1ca30d3428d4e2583960ada711c63b1c3b172c3584e118156025a706c1c70f45101e2c184069beb36d432a8df49c0f0cdc1bd4dbb891e195a3f3c3a91c25131633e84c483ef170c0fb46a98cf21aa23edc0351e891f561298f2a8edb14343b647d3875239423aace110ea91dae33b876a8f9b19dc71247cb8cf238321b7c68106dd1f162e08e788f8719f471147c18a1a3ce23dec6811d7d1ede33e8e1c8f6b00e474347ad8cf236ea3bac67d0ee91eae33d8f0a8f3719dc70342238b6e088a3c8c0b104790ace33e82b28a37142c28d45318a1a14c20bbc02102ed0d460118350869f008c1a7435380460d4a03ec01d00f903c601780f081bf007c06f408f805a023a0c6c0310319062e018818a832300c40c8418f8062063a1b4c03306d10dae019836a8d4b19e435245338a1a14ca370c7db0dc11e363ed87908da71f9c36947678fce1e6a3a1c7e70ecd1bae3f386ea8e7f1eb43a146ff8f8a1bfa392c73f0e491c2e39f870a8de31cfc37846e98e7e1ba23b1c78d0ec51d4e3c687528ddf1e3437746e78f1a1b9a3d1c7b71de11e4e3db87b48f031f343e547218f9a1c823b0c7cd0ec11d163e687928e671ccc3a2475f8e661d7a3a5c7330e951b463c086d08e831e043d147178f021c5a380c7810e011be63c086f88e371f543a046bb8fa61aea37dc7d30df517be3e185ee8e331f042f746d38f7a17ba2bac7ab0ae9091e38c82468da31c6c123403f8da600fa365c6d1007d1b26365803e8d7b1b2401f40038d7a000a398c7310e7e3d2e3f88e8c9d4716c42868ea29e930c5c09182b10bda19e415985730bce15b474687778fd21f6c3bb84c29dab19e476a42af8cfa0aba15bc67d056d0ac633e82b0856b19f415a46878cee1a1a346c6770d19130633d84c0897b19ec25e44bf8cf612fa261c67b09851476285851c8a3f142c28f46c18b4a1b0276fc0351dbd1ade2e686b69ddf1a047774e6d806e39b275ec50f1d7939ce01d8e729d3319fc74c4e6f8d0639ba732c1b11cc9397e0138e5e81c3009c0704f4780c601fa0cdc03903350dee01d837a86ff00ec1bf437980760de21bec03b06f91ad634086b48d671a0435946b18d02))) (q (ReplayFast.packedGroup 6 0x171c2c7425b80c6049a04ecf05013a357c5de8d27098e2d2456a8311183e2dfc31b843f04b60b44349869105f6284c499861f01ba01ec360814117521b9437186df0e0e1d84704845b1d1a0d0c2b6852b02de38ca12dc24f0cf239345d4825b20aa26c418d8f8284b72b541a6859d0c36142c3f687eb1d5e1d843df851f08b605bc12d8d1e983f02746af8bbd0622349c27884ef1e0a1a0c2698b15049e193465a81d30636307c16382cf0d2211e43048d5b08963ebe0348126996b131c56a89b1011a24cc11b822100f631ec65a8f77814e021268fc0d51426347c13f4d27813a357c5de81570622349c6b287f10e7a0c6c4d88e0512653c1604e8bbb1abe2ef41888f050fae38246938eed1daa2dfc2698b149e0b2eec3cd89329973050c65c4e798c520bec12586970afe0b326afc09d1abe40ec73c4e8181ba098273cc09d099a357e27884d7063a2c5454e90471efe26c4186808d1971357612782969a4f2ef426e84df06223c0476e8bb10b820ddc0ac89b09a3f2b543148cd794261b044994bdd863e074c35385fd059d2e36306868a96770be430b8f76953b093c18e906320cd2826127831d05911b3e24684e88d8b1674819433f84820b4c158409d813a046c80e86cf0ef61de43bf877d0d8a1d443b086e91e321fbc26584ed09e20cfc504831121122a7416886911e9229a4556813b01ba414c4f04a9d8252393454e82d71e91282655883091fce255a19fc6cf0d8a132c278877f1e321de43b0877b0ea2027480e84d509ae28243498691067e0c34184904712e10cfe168867f0252046c60a8d250d5a1abc823907f1e0a0ac40e2823f0b1e0cfc3044a098252046c7268a9d05ae348a367c09d0236403482f84c1097e15ac2f2844114d20b5c39846c5a03a131c04e8329823641aa154c051047502767e98b8d203a3f4c26384ef21021dec3bc877f0efa1d4437486f120c2027427182a905a20bec08d832889430c6c19ec1d3059d0ca67d7813b027a01ec47580dd123d0aa63f7831121121d84726832902360aa2194cb3b0c1618843148b6d14122baa154ce4d0fde0c44844867f0d2e15dc2bc857d0afe1644154814f010e102412782cd0c821824068833d08990aa65b68aeb12a62f7403d834d050f0ea41e5409d8efa1fbc80e90811fa6131c830831121121dfc39e86f10dd21de43b0877b09e213bc27684e50cfe134c8098e790d220bec08d82d10d8a053c04e8a2f027603745b6409d805e193412782d108ba19bc14f82a9065203a404e8cd7057a0a1c60a8d271996347c23c8d6b01f6128400f819f0d9d335e6ae8d5f19ae0e2c07d84a101763a040784faf95863ebc4f74e799c9a39e430586210c522f745b68aeb145e0d342208fb581ba116a73cce4d20260c443a88eaf0d2e15fc2c89087049e193416682c7063639e408b90089cf3273c7da8e78a10f2bf455d8b231dfe244a830c77f0dd2046c83082d105f6421a830ce4d20c13f4e84084df09ba3f4c80e505b9dc21b7a7e9d05b05f60b440ab84cb07663f4c82f908b8622046c8024fd382361df43f7877f0dd23f4c843505b82ae132c2d586970c161884314905b1ab240dc1748a02a0b7132c1d987790efe1df43b086e90fde416c08d8fd2a11318bc3524fd39fa62d4c50e80dd05d204ea7e9c3110d4a17947e9508796e23ebc5195081a03a19fc84084d5049e191c18e90670b0a160416382cf0d221824841c0d1089a004c0934fff863e3ffa840d01d20770c74323824f0cfe419c82384370b0a16042e582c7059e136c348860908ee0a5c14e81b50fa940ae310866a9cf327044cc8e7912f94076266902b203a40ec557877f02461bc4840902f17ed40fe320903ea103048c26b8b31208e39544e8501da05613348408bf7203a40ac84084cd0efa1fbc3bf86f117ee0c4408d814d01d6420c2698b95210b18dc3525083849e2fdc2718b310c9a16fc8048e8d13a218d418d8beb03320a72840d02b099a135c598904713a2415e08d9056a0db048c836507b8622158a815c4cd205613c483d507f94ae40244b8507b823604a417883011a4540ae83d84cd09e2046c815507586221dac2b187e90efa3b742b58e12a05740ac3be9074a0571f84815831116e241f61789048a0f7133426a824f0c8e0c748339047086e161416787550faa015c0da829720f3032407b47d58faa066c0088126a0ef17942b584bca0eb12fc22084b516e141ce1868ed0a0e30c340e381fe9ee70a9c7b945638fde1f8476e86a50ac6177434347cd82460c243e6506f83963c12836c2d90612402a835c15720d304a469650678c8e419618e86b2a0c7161416747cd85b21f3282bc30d201140fe312903ea0a7190481f502f8efe1df478c87ef20a53e9e02880e2953b29a45228a9d08820ea430d859d069a116c1e58075026e3c525c6d057205d282650480dd08b611641a68b8d091e2f72354c5c10d51282650489ef144a3e9c51750618ef21d843bd8eaf16e22f8457784410c3616741a6845b0a3e035406e816f146618a471f505fa06e2dc282ec5c70c920ddc29c505b979e2dc45198bf50882124c06e8458a0b305d430e851ca07740ec82bc4d31676405a80ed01d172a134c598901b8756406a817c11b205d415618c86a4a0a70c5c76e90518d4a15b42f382b6a09b0c64826504f8b361a1a826c5c11db9) (q (ReplayFast.packedGroup 6 0x19ba10dc10b02a5085610d8585042946062a9829aa24b169c89251478fe23b727f7cfef07c90f861f083e50b52448277ec0a91edd1db61b385430ed90ce61ab833706721012067c0d1019d1d2e01183871df90dae1b5874b007d425e278815682ab13ec0aa43fb87f602521a9c4fb022612ea19ac455066a425c8a38352a2ff14dc2af517d801e01fa8bdc39d06b50dee1cb837aa2f30f640405177822a19a41d184b6a2eb02bc0405173815e01fa81ec24920790cde19b839106ad45c61cd84b28707191426c86b886d30e0c1b4516fa16e03da060c0c101ed0a2e14582830c1145b60e182aaa2bf030c8af516b8c4a092c733406780ce038a8b4c0c701c5459e0288055097510d61cf80b7086939a607280679cd2031a032c06500ce163a3a4c4730e91447e1cf810908e612ca291c39d0a4506c60d8911e8e93042483c43f7804a02bc02e438187ee0ffc2c7434f87020cd41b4834f0e361d2235cc5cb0d711ede16983070f6d459630686888d470c2c0e486a283e3078c03e41e983d2159c0f8516389e20552380c10908e603da0afc15f00621b2436586f50e0205dc110818aa2c311dc06680f6a2bf043c0714e4780aa391a8aec1c30376149a725c0b91c9540ce01183891df909ce139913a9823117c6084ec1980e03fc6124c358a8e2d6a0d1c1a31d8230d2053c0a72065456e08784baa13b038c13d4c418206427261cc10b02b906b628785130359068e0d481a3186506b61ec835c833f06b4620819f187906b60d681a3187144f61ca913ca2b3014c02882aaa2af016402d82aa9d27164c7495155820a054a8a9c10b01d14546158813b0dce1cba8a7cb5f0a822d9a8a6c0c301cd452e2768c62a293391438e51478e7e1b72623cc6718b619546234ff99ff20ad28a2cebf08b13d8e2ce834d1ec5450e624845518b5450622184bea27f143c289835a8e831d04365513d8a22144c237837a86b30f4c1cc83589d3b009c74e513b821a03a289cc7e91c6a0ac289bd12d0ce144d6287851322670e6c1ad50ab816642aa898c19b0531363e2fc85f30742363a62bc6fb0d79303e6258c5708be303a897c11b15013a7606180631d3944b6287851100b2015c2ad512b8efe3c64158512987561302893c0b908714496313869ca24716cc3178e8ca2430cdc1ad511f82ce05ea88ec24f0c960a5a163c25503ae0b1a862c52b037a14926cdc60f2189324e6498d8b03c6366a88dc0b51e61446622184c2a22f1f5c7048d5aa22b0bac824511386224222800c2fb2001444632082969f8318dc2218fc0a21f3eac350510d820a03da785c6871cfa3c2a7a9c4d91ea53a567e18e951d49442e3438f8f0cad442632286b4a20f172c6ff47678ece1f5a882c3770c9211fa881c64121e944062a58656a1ff1f5c87ece0921f143ee3be87ef21f30c4476e50f78cb61f1c7048fda9cc3144473050f58d062b9a86fc29f21bd43ce2a085b11d493e6632b8f990a61024e0498408a1e33a342b682ae88a31c843c087bf04c2114432d50ef845a07aa77dc2a11df543b632485389d4b166475250eb9d721c0a874c4d71f89439e26b8e22a1cb0ea4220878f1dc212f2871ceaf0ef538ae1af839d1c5543860de8182a1bf190479c50dd8b660c2c84650db9cfa12fa75dcebb06554366340864702fd435e3a987b8a1ab16cc2cb84190ba9434e18586a4a1a307241574e938b6618bc2a58e931d1942fe85f87eca19f0c447188e8ca19b092c71f8279021a038a865c59521930bc434650c78f1a1ec2831d0630fd5430e2a5851d21861962862c54b0a35430e3c687c89ea3044c7a850c19c123a3285fc7930bad42f60758e6aa17719041538e6a85bf186416f86889d273a4c2ea50b98c2e1a1a5e3c9c9178d197e85c810901ee11b4148865ea173032c066865f8cc6197c30450b7819a032c304406180c2029c03f50b58b92085a859c0a902a502ee05d80dea03f15dc2c183e287d3156c80f856087bb0fa42be83e087a30f741e8858ea16309540eb82cca15f15fc2c683e4a15b0e8421d440d8c5614aa203c40708191c5e2e286b884671b2c38b8232a147428c6bf50ab87ae10ea854c05b00ae12ca154c0570551429e2bb858307c942963238e1ca14713940ab50a19c8a1cd4196509f8ba637f284ec0c101c5400e05a900304753a5e2ca8e96a13716547cf507f849241fa84cc6470d690a6e32585c9033214ea149c29b0bfa0a4a84bc0ff0176117c07840cf819e18220bfc2490c1105a60b4817e851f030c0714285851e0a1430445238a460d6a84ac0630101424e03781269c0f0cdc703855306b5094e129801aa123018405380948d47382472286a2a11f18142fc8298a11b19f484387a30e5a1fb435150878bc617ac7468e37055d3a5e74b86868a3f3b3428f5081837605f283fc6410529418e3c08658a0c3110c21f8b4c884f23dc1778a968843179c157403d884200f4213505f8c9614f2829c6f90d9540ee3088613140d40ce03080929c0f0e44703501d8f021faa806c15f02ed40262cd85a312511ca618981cb1caa1ca41594a2b945613aa7fdc2e906593f4e341824f1c793c1608780e89c67044c7fd84b29abf2dc45778a3317c21b044ab44a1849e12826adc3111da9095e12b82cc9aa30c9c6a84d278e2a1a2a68fc0af010932d60548096983f171c0cb853c8a3f) (ReplayFast.packedGroup 6 0xb3e12782cea3930c748e4433f82320cfa90dc2d704523bea905c11d05ae3e247d8872ea3f7048c81a41fba3f607ea19fc309067d47e6116811906123f9c7228ee4818f031c07351b384a246ca2e8c34d0c36142c1d485971d5e1d443d18e510ba20f1a7c4c30703960aca6bac4551ae93a061508e809913482c6444f2586120464197873b0e6e1e4c71a82b30ace3e2277dc1cb060e47e26ddc6111b7507ae0e482d303d63c9477d5219860a46e2195c30906553fe626185730565237630888dc8e3b3fe438e5217a41a3b8438e4e8184823a0290ac34d1b35484e1698efaa4233b847228e4ea41f066414a520d823a479a905cd1f1a91482632581990531430e2a590c2a3770a6c8dd81589ff33b847228ff8a40f1ba409d4dbb8c6636ea710c5e704c1149e293852b03820cdc0ac8e20a3ff016402b8560a187166428e87990e8a1c2c3d981eb1f1315b42eb4ceb8e0e07b2206c355081a33ac13a839d0026005c04180e30ab23222675cceb23c231b2206c07b045a035413e816f03d247fc381435584da0e74206852706aa0cec7c4864b20793bde2cc81750a96430c28e85e71ded04fe08d91e720b604fa902cd9923c23242901d1592276397466c52018b26152c2ea50c78b6a152c2c9834d0826366c86385d4a3ff3b843f350159b5a44ec67a45eb8dce1c22111c5b70e261e4c1118ea5030a40522f1c185053e0a521f9c4410b6e072c33e859723ce0fcc2f185eb0cfa1de43bf87bf1e3215c415b44518c2211421f9c3a907e51ae626b86b8a3d30ecc8f45189876646248f4516b845a0cba097d16b019e163c0ea812e9bff17341908dfea3f304648fc51fd8882048c1d484c4a3f7061429d43c3878617621cec40d073a149a8fbc01323ed47e61598e450e6a47c21cec39d06ad47de00b812ea3eb033c09751e38b6e08a41a691e2a3e71b8439b51f1861a0cba8f7c07b0b4a07b21f9c3f323cd47b62478b9a8e1f07fc81a8eb10e1d1c7e30f80dd05d21c7a8f5c3ab09853ba62da8ee8a3d310b420542cb863e074c16543db87560f6a767cbdf0a862faa1edc1c70b3216dc86642cf863a0b3c2c28ece879f0f3c1ed858e867b0c7c19e51e788824792861c593218547961d484c2a3c7164c2a58d9b218e175a8f0c0b1010946fe8df82cca3bf186c2c9854b08820d341d4851b21c6130a8eec5b70bad38be18d8e2e9d53431402d83569a43004c7544c7b9a4204d463d51db807e1d7c21151d980aa470e02c815291bb18cc247865a8e3f0984196871f0e6d06560ca88dd12ad06d60da819aa19b151c86642179cca085c10e81b923853dbe2c9854121e6431c82c4215830a085c10a85cf1edd475e2ac91d5816a054a85ac1992169474e11688dca1c3070411e4195845a08844e9416d8b9206540b690e10a7547460678126a39f110426151cb817208f28bfc0dd1465237611488dc9dbf085c76f821c84ab09548d282ce9d07157c29341b18b4e189c862802b00b6143c30480cf1d4e0cec2c7844d23960a540d8917f1d05472e31385a700b645740bd82ab1d0603cc8bf829c80b7431402d839d2395473675e819aa39705ec29351c99c5216146ff51c78b3207b28e2c0130899470e055823ca18b14ac862817aa38318bc31b8b3c9ddb0c447764fa19d36110c7d087e8a37f469471f51bd80c6020a866cea5213b3ae43d743f9898e0fe2840c54b0b263abc38387931b3607b41e285da9c7f092c84e80c31c7e420413d509d849643340be8057037642728ddc1c3072e15828dcc1990c960a6c14a853f053e1962737c1d31cdd46de11490be8aeb170c11081c70ae946d62a59086a36707440c9816ca3632b1403d8920a35f166c30a851ca10f16dc84351ada17e18bc19391aa896b046c25a4575875615d40ff50b1a34a42c28d5c54b20c6448a85fc5b30b26448c2a590be8e4f0b4c2c991a70e4e43428cfd0670b0a467a8d4c63b0d65469e0ba81c921dd3c3e2e4829b033214fc787519b82463b74352856d0ad6466a6dec2291b7946960088015024d468e2e082291c623b727c0c3a91f0146862f886b2990b01ec1798c84a30f40748914fab9f563a32868c24105b6434261ac54b1869147e288851e9e7f1a0c79f516b8b1646827a0c03b1e81421e2ca91868d470b5435143858d0645aa19ac385066915a62b490869de3186c77841f1814207c281ec50f207945fe0db917e9c0f0e7470344ad8c7a12b27c5c6311f15040e1fe8f568183040c060511f89e6447a21ac4ff086940360ce900c9b37164c6cd507f854e41fa60fc64b183d40e60dc817c8f83165481c47b58c6a1f020d9c1b30f6944860df8790851f042c14743918722448238bc6430e2d39ce1c88e729ccb00a473251a1819e01c40974ebb85a608a475d519f863a38a28cecb530b32246a8cdc2b30bca1cbc3be84c29df7184c77d4ebb860e3aec3db51999d563a32101c08d0b860c6474687ed0e261d5c101857307e9465e1d184ba9d0b05640cc8e848f4b06fc3d24273821a09ca8cac38b014a1af2059c0b30109464e1cf84b687f316ac34e439387260fe41be427384e645a2812c17b204a05f28c8c6230a4d084e0ea821300d9463e2e78408a31b02c47a3518b81660f5c84a51898422163a725c1c11c9501be038806f0b1d3f863418fe0a30f08a42eb51858c423e928c1c5f50bf6)))) (q (q (ReplayFast.packedGroup 6 0x6c411c80bf02ae2e2c31784dd16f2123c6bb4b79a1ca2de25c5c0bf0c9e06c411c8b8b091e055c6bc50158a1e189c87a4ffb85423fea44ac2f10d151efe06e8cdc836302fc7ae85ab202a225480081b10c5e26fc3df51bf8c5e43924dfc2a105d20c4470591228f7f439450741b18c9e19343088ba514460a8406e81b10f7d225644a8311137e18bc87291bea3bf18bc85e8fdaa37f283c15082e921e30cb439a8e0921111f2e17387ca937f405446e8f5c912b02fc5e741b1860a250c51182e9174a2254127867f137e115c25081d30dc6469439081b104ca05d45e247bf94460ba422b91f3065917be31791be88a30c2c317867908a115a62b485ef0f7e3c643f590f088a30a8412082d3207a11442b4c5710ad140f618587eb2111405605f90150c5e46fc184903ca37f2a04872cfdb218f046c85eceab206940f67738119125e3f9c78c87f12111405609481571cea2a627b2c0dd1a053d762668e9e9dcf048c81791fa94430bc451082e7128126fe1868311137d2b6e2e0830f05e2349c746407d8b460bbc7d5405f80be026c03e4a7389061204224837894370b6416a894093eb1a042e68ee692c71cf48f848e7891e35e23a9c54707b708a474b40bf817e1d4c2938adb0cf6411c1949067046e234c2e285cb188629cc06e896311ce286c1ed89f49b2b03745c3cdb32276340a56dc527141e2a0406e892f045a29ce8238a9d046e45346774527973e2a4c220893d143a03741508527091e2e1c32286a7137208dc1108d95227633ba3a9d047017e1034220871d15b502fe05f875314e53c960948c89823634b2539cc89208e29cc2d5900112da08a4710c2371a63055c6a64a73a08e133453989bc99132f3454988dd8b5640023a9d047055a23743a9823711a604740948d308ea7411c4dc82d70ea624f246ed04705ae388205fc6110d0a133405f8f2511ba165464486870fae3b847ae922915393d7634282ff05e2370a644c685099a3222792c685099a0ab416b82ff1b852a3e4698da6817f353c30888dd0b2a2a3c05f8687153a1f5c08b8efb9dc240d2547d0470d0a13344d58a73845208dc6d348dd973e2a4c83382f10d16172c3eb8b1d1dc23c8a23acf5d1e4502fe549904712da16dc11486470d0218442ca80bf0d0e3a5c3ee853f0a96151c3c08a8f1522237481e8fc51d0a11d45394e8182321ca273ac1191a5938864d58753125d353e34284cd0409118e31984629913055c3278a0f054203749018d4e98eb0b042c749df941e0a8406e901492cb29cc4b289de88c71e041b6848f08c52e7618482b288c7237414f90bd08c52c462f490348ec73f0c34385a1120d1c9609190350efe1bc472a45278c220a8406e82e908b21d943b187250fa2149a56fc2d71df52b762208f668e3b0b5c08e84410c22090438e8e8095b7482c4b148d3845a08a4469497b8232348a441c2fb2485081615682048ea7088477d471f84f209cc13f406f80de47d2384c13718e9149e710865a881b283c150824106121c7a1f9c61107e6287417492171d010fce15684cb05ae0bf489290e5045a01ec902435595be2e7c49e91e3152508160ab8129023234a20f5cf65206904be1248647099618a4340864f081a0b5c56d85170a1e169c892903d248a0d5421e812f045a07240f5888315a201ec8f78c890e1208dc29382050ea6173419081790b1e0e9c73a8ecd162107ae323868115b640f421e824923c60474905897b1bfe0c840f58295206a2b740c2877b0f420d42097c6470c22241c49783f3241a37fc1908779025e0a5c1b6848f0c6603ac2314adb85ae439456d8ad1218e2e7256dc22d23c62b6c2a58f24a1cb241c497893b023a477a206c249099646fc31486810c9e290454088f721ca0bb403d822d0b4e103489251bf85f6449431482fb04961a742bf91be9def0a8477b51dd863e3e0a742c5c50a7134d627481230f0a3ac481a4337845247720f5c1c9045a166416a829b02b214fc19b852b02de07ac87789ed0e0a09243c08e851b762b32493c39b06bd1e263c9878892230c1c3dd873d210d04be2e682ad0d02249c49d84d90a1e189c2d3812f0866244418481231a690fce469830702460fca923c6270b4e14aa866c50d0b6243328f1c1c905aa0c248fe50c7a42a152c8638eaf16221f3c6dd8b7907060c848f189aa9a6b104c69a5245805600a42954ef785ce3bda921c31f1cdd3d86322847e9dd318441a68f61242929462cb8ee90bae2944920c53f20b948fe3bc87e6a1cb2a045498a8f21ca4852778c4411de148f608c8f88a47714fc14d8aaaa4731d441e34ceb8b463f0c11081c719d61f7a91bc117027948d60e3822123dd48ce08c813ca463037422b522f8c464312916c0dd106548ae2e7840aa453045c81a522781fa1162912c5c30f45488e29f829aa443391477082d91c9d487e01c803b0a79421e114832e92cb0a8446e473f92ca0884475471b926608844d846d3822e1282328c30d03fd153e08b84c288af046c09d43518b62151c3188532848f08a48f841fd85e20cb205fc6170b2a1a1c1df87d71dc2384c2db84410ae615bc1d783ab017d007e00f802308b502fe15086170b2a1a1c3ee87610fbe1e4c38987d70cee46d484382290a9e195432885d908ae11643698351017e1c6c39f82470eb60594211809f03f948762a386310cb1) (q (ReplayFast.packedGroup 6 0x1f9c87186c4882731945548a850252046c6a08d3f09de135c2638d3b14aa290c2098aa49537387426a8a9b150938765488a851ea629545338f231dc21e0c2758f5314aa10545524c6591f61a1426688fb1d3d25be38a889491f725bc55588fb14ee299c31b8fbb150925be5428a6711f629dc21f861712de29547858595154925be26b8e1c91f742f45218a670c2e2a1422088fb15563d4c52a8aa51f663c2a47dd0bd14862a14533876b0fd241344b783111ab623ec87c8fed1bae29542d78c6518c64622866c5b321f142f65338e850fae3b843f38a84a0e30a8482cc31121e102d605a823ca04f16cc11682ed219d403e08d8d2a9fdb134c26a8a551ab62aaa7f5c11b025234fa70ec647208e38744b78aa514aa02341148cc71c2236a254dc1290236350247dc5a9154a2a6c47d85b30c2a43e438a8fc29fcb16cc7d04ef58c6e3bd27edc30f23453f5e7758fd49f9718bc3504fbf9e46037422091449f6f1dac3f4416b82d60a627d9c5930b2a2a6c55486271f4928863088595144236ea7d6c6210d293eae6d18cef08aa36827c7cd691af2115466e40e1821603827bec01300223aa27bdc083237a07641664f5f83a63f927acd1af1d223f52777c3a90f452e9618b8ba49d7f185c2b4413f8cfe04fa756c2ed246909560eb82549d570c3c8db4ae18c6e2b82362c61b0d8914d631a85349d0b185c7af4e518c363942741c59f20b1057e010815e9cdf14fc2a1853917d9392602985609c6f0b7417088f09c2b135477746438c863a12700c305056d36fe20883e49b7318a47b84d3d823234f26d6c6291f4936563218fb71d09353e6a78fd49aef169c9224d4f8a86353a6b0c5b5082a17526a7cf8f1d0d33ae2da841524012b8e3248ae2992b10542ec4c6d8832165c2ec43e78b060f9a621c6290d312f5633e81c90b321e8a5e2c60f2201139e24884e6974b3d2471b919a97473c643f8872f0efa110c746856b09852e2e043821896f30ab417e4ae386ee1222570c5bf1d192b467e5872e959b04d46414ab98bae17548ca8656952f134c813427785ca15a408c8f5881ab035413b4a8f8b9243b2347c68f055d2a0608d90bd0d41294659d84638236118a520c5950d0d1d1e285900f1fa90d061b8834086d31d1c1b44a219fae1f2217ac2f51f55283e3088f7c9413151c29849ed8c5e3bd24efc5c1137b1eb47558e9a9357018c8ba479582ea41643ca826292db09040e48175056a45241314965862e43424a1d1cd0531250618b892f9f7e38e2483c4591d7e12f247bc0f50035234e1d592248adf1acc35a85cb09b5098622080dd0c22090408e82dd04c2130c2b9856f1c920ad23e5c3031c5d1d8e14a81850e3b150c3da4719a0ba3eb488245358b7214d2379c5270ef115c629387dc84c3090430887790efe1df43b087211e32116413082b50ca615c438c456985ca1a2a293c633091e10fc1b6878108c23ecc6dd44639cfa40d202dc17b00b63a0a129c25104a5109e322860886ab1a8c381430784d2182213fc07b19290816014802704fd04fe314817e817f0d5405f412f9ef63f6a05fc13f0c5e04bc05f892f040a283c15087cb1356132c507892f15a201ec06e84a1229a46f46364205860e04bc05f82fb04090c1e1838355a37e04fa183c307017e1324097861117463d7c3ef87070ad224bc03d9235194a26ac8de84a0860f0d5409fc463025e0c1c1688427174a149c17d8a23128601ec06e813e8a4f118c2138ba50c223fb45ea4427860e04bc21382fb017e132c09782ad208e08dc5478526884f0c1c2318427060517be1109070884f0b44097824b084e18442f78fed128117be05f86110bde045c8f3877f0dd238022f7c33d0fce1dec3be87070fc21d8c91a89bc884f04bc1258611174624bc7af807b0fc233ac37389ab246e0cf2183c6f3084e17bc05f84cb14460a8405f864f05d20c1a379c5ef0c522a5a2f7c463025e02fc26485ef0de61c7447b80bf0c2238bc504811711a523de05f84c90bde2e8c50782eb13bd1bce5ea86f314451c7605f84c9025e0c745108db88bdf118c2f7812f04960c1416481171cde02fc308871d11a7479c3be87e10ec60c344de471d861a26aa2f7c0bf099217bc5ea8dc305de250a2f7c0bf09921c7409744638bde02fc57188d311ee0c1405f8ad1025e184417d890715c23f0c3ee87d71dc211043238f2315720e0c2318acc91a702fc4698ae291ef27b415084cb1b29234e05f812f09961c7618e81571ac11bce1758dc28bdf02fc5718427a33e04ba102c629084d04be10285ef025d103675687e6840b02fc2658204848b448c77c92148487091412186bb0de605da1f9c22d217d0d5605f862f15c23eec568412f817e04bc5718ba51532478c4a1430795c644946d68bc522ae0d341af8dbe825f0c1c0978a93017e29042cb8a81075219ec823923f12da23dc46982370f0216dc0e390cd1886259470a8a910f622942183c307025e103438e80bf07e504be18380bf025e0d5238ec0bf0e3a27b254bc0bf084f132c34c4307817e184421382d1060e2b8c5d28a9917aa1a2c3eb8ee124190c1e16880bf0c220c1c54b8a8114823fac3454307a08e0b4405f8d4f15c22e8c4de81cb060e47f2213c42716f1286e6818df308aa377a213ca1b084d2de605f84c91b8515a6177892e836319e42b440bf8c9e) (ReplayFast.packedGroup 6 0xdd43288b55088203f47ea87d71dc2405a328c14b0be23d122a4c375029618942f88f4517410dd617c80fd0466166c0a586250be20dd42e58f530d6615245a58b8121721f6436745499faa1f5c7708549167a110c25f812314d60c7c4909073133515267c3922114f60c7c495907313490dd657f90b90fae3b8481b8b1685f303f4119859b0c4a182c17c8b6d08ea2ee217cc23306ea0be407e859b0cee142c312830d0a922d2c2ba89208a93052c119837505f203f42cd860b08ea08a404685b501fa18943058fd51d2e1f7c29f85410e261d5c328857307ea0d843218bb286eb411c0a542f981fa166c312860b133611d44d942338c4a18a45b9814b0be22efc82382331e860eac59a8f451ea62f445cc8239091a35e48018da2846718a43128b7301fa2fcc2c9814b0a1617c433d904713aa0c341198b350aea2562119cf451ea62f445cc87ab06ea1b3a0f5c6251771052e3128b750c522fe45e08a5112b503f631280fd0c56052c5f281eb208e270a0f5c62b01fa18944a4822103d60bbc3b389c4829718ac31280fd03d6182c0a589c312de41320a5c62501fa18ac1198a9f03d6182c0e68bd70c6a16e40a58948846718ac07e862516be07ac185823313862eb46ad8eed1d8e2c945c78ed717ad03f607e862b0a9226540f58719123a0be48b282210ecf258c3f142b78bda0ada3a9c2d91f123c448b247198c5603f40f585a31239152607e862b0a92411c5b146878fba1e043ef87a10c62182c2fb85f10a66178c32c45498c5603f45a281eb01fa18ac2a48a6505b22e922a4c62f0c5607ac07e860b039a2d6c2dc891d02970c4403e40fd829618bc0f58fbb01f90da630585f50e3103f64e287d71c1203f40a5862f0c5641544d640fd83d603f43de41cd863638bc13882e481fb07340a5862f01fa182c2fb87dd0f020c6c8dc4277a4321a920e6c1eb029618ac31781cd1f762a0a0e6c62b03d603f40a581cd0c1615a20e6c29b0a7e18bc30585f70fba1f5c3c08e09237236ec1828e8d0ada16fc0e68ed704ee29d20e6c27714a5052e0a580fd1f8a052c0e680bf09aa17c407e85c503d618ac305836916f6149c3ee889486d3073405f814b09ae135407e85c503d618ac305844106d22c248048f0a86d3182c2f88f850a4e15940fac7dd0d0d073631581eb03ea07341b445358b2a42e21b4c60b09262a0c1a8c2d91fbd07d60a5831d01fa052c2e291a082970d4407e862b060a07ac30585f7112a0bc43eb87e30dd61cf419781fd043e0a7c0fa85c90332482418d80eb1546046413b814b038a2e2a1a8c0fd03d618ac30588950fc61cf41a8829f05ca07d60fa89c686a30bc40fe8333061a0c2410f89c71546074c85a42e58bee17c4907418b8ef61d5c81840fd81fa062c31781eb0c162b6a119c5c103960c5417287e51d7d062e0c580fd03d618ac0fac30d1da225320c4c033006214d200fc5bd0c62143422086770b2a151c1a887670d0e3a5c51080310312125c3ef87dd03ea1e843c988d30f461d843c085310baa0ebc00f83691571062e0f5862b0c16062c05f81cd1752124c3b38ba6839b124c78981ea831707ac07e862b0c1617c47a281cd0466062c2208b230f823c2a119c62b03d603f40e6830d03d618ac30585f1031608cc541831d0d6a02746ea4233861a07ac30581cb04ed07362f88f450c162c845d38f230efa1f8444a418b8b7a1d4a07ec62b152202fc55480fd138e18ac0f585f11e8a261c30588950fae3b8479189ac81fb411c554862b17b603f40f5862517c2155c2a3860b0bee17c417883511b8e06141388294814322543f1873d0fc21b9c3eb8e450fba1e043ef87930f420bc41849233023207f4159832f0eea0a8c15285670ada0734050818a81fb182c31581eb15520c6c18283211152229455182e5112a046413b87df0fba1f843f185670ada07240e687a10f261e04373873d246604ec0fe832f01fa0a8c0508bdb031718c40c582330a92125432b4aa995522c9c18281eb0c160c6c5ec8b6118c92f664b78ec6964f2aa40f5862b0c1617dc1888b2717b22a0c7c182d10d161f5c7048ec7174d2f660f58b6196c22eb63f48eeb1d7d2d86317860b1d1a15b413b4b278c5e3eec0f54aa98c5607ac3178fbb13592a867ee90489523124c7ee89c583d61ef630588948ecf18c42ca854722150d462ca83510ece1a1a0f5c62b0c522aa45f3862517c62d8454880bf092617c43de89c5154207ac5d64aa197c610dc3598bd90b962f7c2ab8b270452151c20a8df71be236ac1cf912683d72d8424981eb02460c745504aa98c5618943148b6115222f8c05f8aa78c5e124c52a4aa586360c447dc418b86a2151c0c586fb15712a46314862b16c218945f18a9117ce46fc5d647ada3321eb2548c6290c562d842f88f45164e2a4455086a7138a2eb408d90350efe1bc454dc30d1ca52a46314862b208e271490d8bde950b18bc83189ec931b16d42db898c95032d745b6854316c9299e61a914e94872dbc5b9854b16c11d0602c80570ab619ca0efc1df079515463a08550882704a408d8d4109e234b2194c41315562a942d98a670652290c54290fb0fcd0ca62098aab0b660ca45488c651552299c8c28aa70c5e2a04542432989ca0ca45424a778236055c6964a5586223f8a209ca85153629dc53384131522123421f8f668d8b))) (q (q (ReplayFast.packedGroup 6 0x18bc8c38bc484ef150c7cc42039d223a120d0c54d034e46ba0c4c493017d000e36880028113234c13b90c7040602243148a8b031207340d04189840602243148a8b0342080c03e80fd0c520c6c0c48beb06220fcc4a84243863626d20e7c2ed23e1068631480fd00fa080c4da8eab1775062678085390fd5022603e862f01fa0b5c232807d0c5e09dc31482d7207a1a7c15682b7064602243a280fd053614fc3c0830b04b2182c84486590fd20a8c7588e3502320acc15885670ae617b428d84c300460d1c44781ce81130f0403e82770bea18a404480bf05ae40f43c0860b0c5e03f42a1865709161e7c2dc853106c236ec3a2830b0d4a1fa471a85f1048611fc269871d1f1606842dc85430c5e14c40c482591e92222c58c83650232073e5ce8fe7039e0ac2121cf491705073e2b381cf048614721e0c07d0c5e18a418586a50fd238d416b8f4917690ade03e82d7207a0adc1e0807d0c5e18a429c8731176914e63c0879f00fa03f42fb85f10e3a178c7c543c180fa0adc81e8781078201f4314862f05ae1cc408c853886d3134c1b445399c8226d21e0c07d0c5e182c2fb91b8856f01f416b830b0ada42243f48e3502320aca13bc07d0c5e03f41e0827708ca0f0416c827787820adc0448a6305e209da232cf290fae3824869427780fa03f42cd862f0c1617dc794910f0fba1f5c2dc85c10f02382447d827712d10f0615b862914da18a403e831712460cc6317892e856f18a4101807d01fa234c3f687a1056e26747558b6e856f01f407e86290bee17c471781cd063609c43b18b68811716cc2e089988113022c2728aa500fa24541018629133a41343f8873d0fde1b0c3f687131d5e0c642e0886910da18bc07e850b0c16295475584eb0932126c491859f038e3c5c1108e19011a022419886550546146c1e08424840701f431780fd0c16166c188902883f718bc4f6901d1789022e07e88d303f6245446987ef0dde1fa471a87eb0f020db43f6879301fa18ac312862914da022c4958b690406171c5b78a431602164c6b0420383960c5c03e862f0c5217c4354853f0a7614e40c283610f8a080c580905d167e1244232846102860ada354c1cb062e18a403e862f0c16196432b829f12b20614354832720de2d324acc62900fa124459f85f70be214f414c837701d62c0404681509257234c3f687eb0f021fbc37789150c5229b404581f30f4201f434f80fd0bee17c438e8f8b030a0a7c6f0408b862e18a43d0807d01fa17dc2f8808b16d21c747c58185053e0a6407581190299022e314899d10d221b403e862f0c1617dc296829b02b2066429f86590cae0a9414f82a3093212449048b3f01d611ec76b81511b262c040458c57031d2456553807c91a7444c03e48a985b23ca2452c4cd1af91f963eb87d99c8a38243e0c30b08411ef638a8edc8ed7166c85c41df8ae6077a38cc37715c63f2460f80f51d99108676e86a50ada1082328cd5b162d154618e83828a93072c469445b897e17b483643f182ae34aa1e5c5f10d4d0e3631b86a885f311041a6845a83ef36dc6c441eb875211042ce834d0cf2142c36287e71de21dec3bc8eaf0ea21e8c3b08e5107960f1c2dc845b03520e3405180ff0aa1052e3f78edc80fb01f43128629177e052c0f585b301fa07dc0fd8edc83ef18a403e8625177e03f40fb81fb9fae1fa20fbc07d029618947808bb3209a0c5c4d981cd151107ae0f5807d82961a7c07e862500fa07dc2cd81fb16da2f2c2a48fbb1d662e4c31a876b165e27243f48ed7209a273a0fdc1fb029618940fb80fd0b36182c7e08b3d1faa3acc3eb8aff1c123c045b38ed7209a266a0fdc1f7029616cc3b587e921f107de03e814b0cf203f428586250c522dcc5f98bd10b2616cc0fd8b35075610547918fa10ef61df45cc87570f261e8c3f783f11ac207dc78083610a7e27545478bee83f7189403e862917e603f431581fb0aae2fbc2a084cd1bf507ee2e3814b0c4a18a45f985b301fa164c5b984410be207ec4ac92231d4a43f43d741fb97e616cc4ea8f43061e3b743f687e90e261e4c7588337097a14fc2b981fa80fb052c31286290be20be403e8bf30b6619445cc8e9b0fda1e4c38c8bef0b8e1ef44ea830f044625623dec6250c521c645f7895924463a9238cc0fd0c4a18a487989588ca303f4312862900fa2fcc5b982f90c56134c328871915e22a5c3d5c5571bf91c6622080fd0c56189430585f50be20d347b1848b220a11fc2ab83911bc5194629f854120ba2fba03ec14b0c4a0be407e807d1faa1f7c3eb8eaf1c12194438c90f90b7216cc5758be92482394238cc65105f2052c3128a970e3216e42d98be88e33052c07e90ff1fa919460a5807d0a9203f47ea87d71c1218948668b928a9318dc7dd407d82960c44312860b02960be45b685b301fa166c03e8ac507523b2c7d08b6709462cf203ec6250c16052c17c8b6d0b6603f42cd892105de01f476491c1152e2d9a251c5c70c5618942fa85f109a644141bb84a30aa90dd628582e317aa1f7c79442f9829603f431286290c160be45b98aff0b363aca17cc2f9166a356c3f48eb11e450be6188859b08ea1dac59787e9046716cc76e414b81fa18942f8814b0466166c17c8375165e2c5c7ea87df0fae1e4c9108a590d4e262c18685b71b7a2ca42e2822312290dd62a482330c4a) (ReplayFast.packedGroup 6 0x3ac43e24033811200043148869178500862c98d61082a3d3c3dc40039b763fdc367400181fa3f541f9808900fa1f743eb87e10f023b843618dbb000600040c68539179d000603e80010bce1794001819d01fa166c1f9860b0fbe3abc28d834b235e00843ee87811b761f5c7708761011218ac31285f1017a15ac2d785b50b6e058c07880bf0312035432e803305a209c40d0815f0406063c5c281510985080e7098bb6831f0ddc82e853d036e158421583a31bd6379c20f836a82bf16d42b680fd0b360224305898d165a07341728a5d060a1a3a078c5b70b6a15ac07884c302a215ac26181170b6e0224091822b152e27342508aaa82a302245c889a90246073453f40f18112057a05ec07d0fbe1e4c1f980fd0b36080c2eb85d5014a3abc8d781a500021794001860b0a360d2c01087dd0f0236ec3eb86eb1dc21d8433b80890a1609640b183ad0e961af436586dd0df61be41a38eb907560fb40c78653064a11640a78151017a03c20c7c07d07e6022431586250c1617dc32e845507d6063c38e4347834a07740b08176831f175c0d2818f066e26da0c7c1f3237648240cc818f18823392101c07d0002179400183f30fba1e046dd87e10d861d843ef87931d5e022407e860b02c6048445a888110b200cc25181888243166c2eb85d5014a46bc0d2851b0696008410186cd0eba108c249812082c7125c913865c82bf2e140448bb709462c6a019c0890c5618942f88033116a220442c837720ba171c7cb85548243166c2eb85d5014a46bc0d2851b0696008410186cd0eba13a421140018006067407e859b07e6182c3ef8eaf0a360d1c1a591af004201f43ee87811b761e4c3eb82030cee022428582590cae19647438189092e113c0d0874702c6057c0908e970baa0294000837108460da43ae88810d9900068d781630342008400086cb0df23a940bb436988460da43ae8a97116a1b321b8c657092e3b8433b8371075b3c8c44943718baa02940108ab90d961aec37c83ad02ee077475c436988462164516415f80fa1f743c0860b07e6195c0c480031b761f5c7708089172e2fb41b4815e82431f7c75787e30e7a03f42cd83f30c16146c1a5800300fa1f743c086590cae125c33b844f0e8e048414f84550312122c0ce91af02de36ec3eb8ee1031a16dc04485f706e22e444d492090332030467343718b6e16bc11580890bea17c425183b309a610b445b88b3139a1014205848323660dc404888f6845716d42b58089131a2c6c38e81cd0986048c52e418d81122e5c5f684a302bf1cc45de412181fa0fcc8d7816300fa068414f802104b217dc2f88031030a063437e86fb0dea1af480682ef04563644197400381fa166c1f9860b0fbe3abc28d8347235e008403e87dd0f021f5c7708677011209643188657089e1d1c0b1815f0ad616c445f8bbd09860484091811f0005057e30580fd00fa1f743c083f30fbe3abc2cd86310a36195c24b848b111602fc1a58dbb0fae3b843c987a1040602242fa85f10a620d840af85d5172e11fc5de84d30e61057e03e863107e61f7c3d0853106c214cc3ee87810c16195c24580fd1d5e3e2c0d091af0fae1bac04482590bea17c40af809f014a3a5c5cb84850d0e03ac182815082bf00c401086cd02be1d7474b8428833b03f42cd83f30c161f7c757851b069646bc3ee87810f261e84101808900fa096457783c115d218c42d88ea30cae175c2ea819d092e02940af488b8c62353a436c4cd1bf121a6220886900f911d62cd847481ab062405f859b21721f7c3ee8eaf0ec21e048d78e870cba05bc2f2829f01aa1162434c0bf03123d9a3e2cf2317851d8e09482bd22391c765968f23176d080e1018e5080f31aec03c86bc8de70c4c7ad43f38de603f41f9859b0cee01f42a5853f0112142c31585f1177a3f543ef87631cde14ec1c88e65053608dc0ca871c8ec7171c2e48b3313a60eac70689568e633c8c599471d9b4214646c2406580ca01fa379c0fd00fa150c044854b17d915363198f9c88cb29bc3a9899e87e70224314807d01fa152c5fb43c18112119456c846501120f04524862915ea03f47ea81230fae3b841f9446581fa15342cd85f1078201f423286f3017e1c742e28a3f0d520b64565857122c91c7603e84650de602fc2a683c101fa17c47ea87d71dc23c8c9108f4514751bce55f871d0fae1bcc18284368e3b0f0451e80fd11521532379c3c1147a03f42a6859b0c16391477081230de615cc26185ed05b23e52379c12305b20aca232c54d078203f43798a3d157e3f5409187d71dc2391425f8f0908ca17b42b98e008de7153403e849301fa178e7ee876a8a9b0f0403e86290be22b1c523854d017e062469a8ad68a9b17143548acf15ae1bcc8fd43c1811218a41e08af50b8a419a1e0c0890a9a0f021f9c089206a2b221e0c90f011215341f98ed10781153607e85e30a9a1b462318fd48d531354358454d863a178c2e2807d01fa17c438b8fd50fba1f8429386c30a99178e07e831d0bc50fce04480fd060a0fcc56485e39faa1f5c7708abf0236119625f84c108860eac55e8383156d0fce182807d01fa17dc2f883f30b8a1c5c7ea87dd0fae1f842938ee10d86119408b90350a9b2b2c26a80bf0a7306242744465867a40dc186897887e7022418683c1839a25fa1b2c29b06510ade08284828547)) (q (ReplayFast.packedGroup 6 0x25cc55785c50452028206dca9d14b5000e00080030b8a036c03e8033003e18a42f880f1163243a405f85270f0e1b3a078c5f10002000c03e8033003e03f42e285710ed5000e03e8033003e123c07e862901e202fc00185e31769000e00f80f100fa00cc05f80fd0a86000a078c0db000218a42f880f102423d1458c412180fa007c319860b0066123c07e85430cae1f24775904e81e33d1458940db80fa00cc00f848f087e18cc00080fd0c16057c06d836d0f02118432b8bc506c214fc3218bb081b7036c07e859b0c1607d206dc60b01fa01f4019801f091e057c21f86330c522eec2a58593178a1f3c3e387930e862ed4230836102b20cdc4da40a18b861c4c3ab8201206206141b0905e804316ec3b6401f8066000403e80fd0c16008405f801f063a0c8406d812101e211d44d0896b1026204426a8fc5014226ba078c0db0066048407e860b08ea03c406d80fd0b36000400f831d0c161bcc54340f18242170c03e80f101b5048603e8033004202fc00f8001063a0c8406d812101fa166c30585f11e8a260c3798a4c824303f42cd80010c1617c47a2812113121bcc52b41218be2000401986a90b5e3d1403e80fd0c16152c09083db130904862a584411faa3a5c3ef87dd0fc208a475787930ec21e04361880f02c6048206dc18f0002007c190831d060a01f40198021017e03f431485f1034a036c5c1800100fa03f431484d51f8a2fac2a5819c81b7142c0d084d51f8a2fac4e583290b26036a0d2cf45161e2cac2e286a8831f000400f8321063a01f40198021017e03f431586250c5217c429685431e8a063c0d28a5b0246155c0948d42834b068426a81a4834329f439289a6831f01f40198021017e03f42a18001003e0c8418e8305031e067607e8629177626d4545859304520cdc0e5870d03fd063e00085f11e8a18a458c40db8cfa068200fc5f1000201f40198021017e1ae407e862b0c4a411c35a843709aa155c00f8b0513422df40468543199237647bf8313153a29c200fc0fd01b6000403e8033004202fc2f886b509aa10dc82386b90c1611d44c18b0d003e2c2a06dc00100fa00cc01080bf0be21ad426a90470d7203f42858629134e2e0c5ca8b0f0cf6164c4968089861a15d2010c0fd00fa0084019876b0fc21b0c70d40218112036c03e803301fa18a45dd84930a96008206dc001011218a458c8f5317050226019844100fa124c7b34033839a063c07e819d011200cc53181230612069c48d4033833a03f403e81cd1faa1f8436187d71dc21f7c3d08089039e036c2748a5f091600cc80d8a4a80670224000807d01fa17d426c8383220a3d8419483610c62150c019832112d1073e091845a839b07340c780890c5204a40ab8119099a34a20c7c089039e29840e7807d033a03f42cd82d922ca2d2403e87df0f2603f42a5818f0b6a3a9448c81cf8002411c0c7807d033a03f4044860b039e25a42e18a690a960f6a0e7c59b0cee142c16c91650fbe15240e7899883e3110c09184c2839f142c33b859b05b245943ef8549075616d41ba88ce831f063c00085f11e8a2be20e6c08914c1063e00081cd031e048c0e790471301073e0ce800101fa17c426b86b9060a069c4678dff0001063e0e68089000225a40c78a4a839b022400085f1039a3d1452541cd81fa06742cd807d02461d4a0d3c2e30eea3c4479441a59f8a1eaa0d0c12307561524396877b031a41020cec629033a26740448a6d01fa18ac3128b6f1486164c19b82d7122106768238000831f135c6ff418d8bda130a0c5c123075639543768eb11c6a130c2f68e2482bf18cc1b385bb04ed05467e1878b0f4d036e7ea87e10d863ef2044c15101b602244cc415182a2036c1868ed1123d05463148b6f01b701f407e86290b26152c06d8151066e08a43dd873d039e248a0a8c07d01b616dc078c0fd0a96182c1ed40db81b6000431485f10d4e267206dc0fd00023f543ef879301120c7446790f3086e265a044c3cb000302240008b4f0112000403e862916ee03f41788f290fbe1e4c06d80f1133e46d45b840f181120004492862916ee03f41788f290fbe1e4c0e68b6b21e62dc206dc0890c5200045bb892507e6182c03e80fd05e23ca43ee87810fae3914770859b0bee29bc0e4811d05660ad423283050bda179c8dc84c316d615ac34340d5811a062c79140bd872e0de2019c5bd0a6100061f9808900fa03f4285862904b2182c0008bf7119223142c98f33178602f424a8497006616d41d587c50ef63abc3c987a30a3a175c2ea8347034a0352019c6290002022403e80bd091e2e6c24b8495091600cc27280fd17ee164c46288c907e6182c2fa85f1166e134c882847f17e20d8431885b10a621e743cf87a10f1a1ecc3e792150a3a175c2ea8f8b034e02948ed40bd8066139404480010c522f0c2208f33118a23245fb83f300fa03f412c860b02363ba457a80bd166e03c406d87cf1b762f145cd8631152e2fc206dc5930a163abc28d851d0696036a078c4410ad616c42618bf10ef22a5c3c08dbb1735036e3c9811b0882175c2ea81a5014a108c3ae875b0dee1b3436a834701b61e8c22c83b10eca07c43748138817b2f0c2208f330b262314464850b04b216d41d58f23017a1dec3bc865d1d5e1e4c3d187610a3614742eb85d5068e058c1a581a701ab105c82940bd8f92) (ReplayFast.packedGroup 6 0x151681a88908a73230c438804b009a125e41982ab245a0a840258049004e054c66944258a163ae43818f348733189c6bb4391824e1282102c001049208121aecf05000245a20d1c0250a2a144c2dd419f8a1e14540cf903903450d665348ba5169106b662c8c111899007600e8c2f1892301430590b2831714bc43c409b815e151200ecc490a72062c00e81ad184d007660a802d010e17e42c085870a1e144c2f98bfb003a125c04d8135226a309c60e8c2506b20e442988d6b18461024610835d22f6306c33883ef077e30b408086550849062e29c8087189216042c385e3073244d41ac8391081218c4314913f188218cc27284f1181e18940c5463380aa30e221ccc6708723152314cc49073218a484b8c0902622ff2318c391226a17e4301909708fd0e4628783908c5331241cc913f00aa01648b18c168bc7178c624460b80b244fa2f1c0af238644fa2a2c11302a514e62a2860b0a7231242f18c5c8a73312429c8399873244fa29cc087189216042c3851106b2102c73985390c4b314c1f78c4a8a73312489a85111ce6180c2fc847f0c2a303c0c584e50a1e31242898edb06b5062e6249135160e14e458782f10315185608290788317143c2888b0916162c3c2cd86150d121f7c757851b0a7e15042a18f370315182e2a28c2a8bc7143c289806307b23ff48bc40a1806e03240504545989230bc89f805500b2458c62f44258a1e14445948b250a82151421245c38bf2180c01b803b090916ee01a902087af0f5c05940a18a2a144c01280a08b1302bc72e45759c623b1a2b8c5b30b72253a2aec5430a82072a2aac05702a5086e054821a8a9330340a18c008a77048c80545398a1e144c2f98fa506b90d66287851306b114be6338c3f0a5e313a299c5890c0a143c28a85f30a6506fe0df91ca8a6738fc166453184de44ea28ccc671892146461b4527a286302a251c1b70335125e78f8c06892b13fc7a844878bf217cc33744759866146461d42df9c5a0b7c48041b38bf218142888515052e06cc84743e987460fa20adc15b185d119661b8c4503c62ffa22dc50f0a22113e02a80530ab502f62888513017910e62e98c44885702bc10d44238a1e145481c441789f6055a1ccc5870a1e15e4289839907ca0d721fac3a30ab50fce8b383ed873e10e20fac64d063a07d21edd17f16e10f2e252902a878328e406e8b76875b3bec36f4397873e1ea21c1cd451906078c6a64379861e0dd61148d9e86e3281c5b5892516e23dbc5b1436f81ba33821b5c221045a205a129c2531c790da66f78de907de331a1a5c6211ee10d1e6b683ef1ae10cde17491a2864f188488142f5806e00ec24442e390ca185c17142e590aa214c00d42e39096121c45542cf8c8e3d120e6c2e100f62b447f341cb977207345fa81cb0fd21fc4758873d05ca045c08e8aad12a60b8c18782ce85c73814167c4a1139d07360e682cf05ea0b8c55642f5823a0b5c7c4872f0efa0b9681a8b6c85c7062c2728a9d233e045c0ab9004859f0c340e64277820e41e212bc7e91c6a25920e6d047139d062e0c58311039a2ee45b6827717e6095c51787e90dc20ace174923084ef062c1888b6d17723edc0e6425780022db40108bb904ee2ab417d83f915d6095c3f3427796da2ee4773818a84e30b5c5d242578efa062c3f781cb862207320c5cbf50042062c556831d0395062e5fa802117720c2432381cb0642273c7a2818b165d08ae184818a840718dc5d142018b460bd20e5c69f0c8e072c3bd875703fe2e4c35c8b2f208e1acc21b89cf0b5e2fa45dc8367011a0eac1fa41ff8c8e07d626a86b4839b3b743528ec71daa170431b8be9165e273c76b8b928397073455681cb02462ee20e5c1cb17e907365fa81cd022e072e0e586b4839b0b3c0e5811b1771072e26a86b917262ee4597844323d5069e1d9922a804300845d041218c7204820cec43f0c6e06c2019c19720bd00860108a95023a06743be8032834b1444287855c83431654344419d927e1cbc0108a9505aa067491e89ba833b1cbc0108a95208e38e45e9418f8efa1fbc3bf8f190f8105462e087a702a21cd42ee90c0804324fc01084a113760884710415f8752057a010c0211741036e7e68e2c8043063c5e9893f05da008415e831f02ae26ec11082371a8d00860c78bd30c8e036c5e8818f17a60dbc5aa893f01b62f440c78bd3179608b401082fb143e453435380dd046e33a206dc18f17a624fc3cd87d71dc2036a0c7c021031e1fa475881170065063e76a8edd0d4a3c0458f85c10c6e2f244dd8ed71711058e7708e09098212fc2b585e51d19057e260905b1c0504862dd8e8881fb039c8a6825680430c440108bd281e308a43b340db8236130425f83ab08862c7c1c18b8880430c3401040a180c6006a03ecfd9098100ce81a8b548043411c4dd401f800200a4013827c80071c7c000c0fd0066000c368800300fa00cc00f848f087e18cc00080fd0c5618a430585f1004214fc2a58ecf0b8a14ec35981851b2a149c18287430e221cac3bc87c70cb6411c83389d1155e072c0918e0f09860c9c2b58e8a804318a4019807d003e18cc305848f0cae1f4436187c70e861f2475887cf000610fc00085f11de612fc08b81450286048c01084e9017e3d1406d40218c5200cc001807d003e123c21f800101fa00848238a9d0652))))) (q (q (q (ReplayFast.packedGroup 6 0x124002804d047a201c01587f706160b4c1208233033a1fa43fe8e35055e071402788050b92066476b80950431013e026804f0052201c0e7802b0fee0c2c11987ed1d5e1fd412082d30012164c096861b0a2e009c29686350a82156c5bc81b10a36114c67b402b809a012411e802902ba00ac40242159c1243320c4c5b30bad00ae0e7804d00923c043f687a1063612840e9863500520024403823d042a3a8a014c02b001204b40ba802700520dba0aec1d3063642d2015c009003e012c0248025005201340c4882f047a20ac116802b103a46140ae8382805704b4015834d1b410626004882b025a186c7e187df0f26073c2d990f31d2a488c4144009825a007c0e780290056002441383990c4614a4417882b0a7e1fd430b85b31d2900260048801025a187c00f81cf005200ac1cc86230a5214ac2a98591100a202c2b886350d0d002600f81cf005200ac13082e30f5e382400483990c4614a42a988b10c6a0622004c1cf05c61ec471a896500123ac4130812d11460d1c1b98846868f16ac22842e384c20b9c0e7804b0092013402782e311460d1c33f8391108e221c206800908a21df43f78f01112e39846ad885088a3012c027804d0092221c09684410cfe00940148f23097a21441d285cf0b1e08f4232440d839e04b4220861f061609040c7819d03623c8c43a863510a23b5c44b4391825a0dce013802501ba01ec63843478b2216ac42381cf00920094015804d047a226c2d9822d0bb236841e28c8c85c7007c0e7802900560e643118529117614fc12b4261803e00a40158e2d0fbe1e843c982e30c4614ac2d4826085c738b43eb8e090fbe1e4c0e7889b04ae14fc32e42618afe15dc342801f039e0124014802b009a08f42d686230a52154c29f825705c622ac1828f0d0f69095e2d98ea4840b169477f4189839e1a842d988ba825b073c3fc812d0b662192096c5bb1072007c42e8ec31042073c12b83728013007c004802b0afe074c917883a803f06240e7801f025a18343178049004e00ac0268fc30fba1f5c3c08e0913da3c0484483910a7e196432b83250bc6122c11e8faa83131fe40e7801f025a18bc7dd87fe825b072c0e7801f10ce185c4048fc30fae38242d98e950a7e0a6c78088ae803f007c404801f025a1fd4026804b05560a8400f86330ff104b60968399003e081417d87f7081a2002096c80b003f073c09688c110d6007c42184510c5220ba00fc1cf025a2304435802b031220bc125831b003e0a7c1a382610622372a1a3c027062233f2130c62f0c22115487b4189825a09643e5412d825a0d1c130804d0096062412c82ab02ea00a41508d8684c306240ba802700520dbc4334189839e0624433882d040a0bec420830b111204745888fe68313062410282611c5e206a130c1cf0c5e0c2c35287e91c6a3f9c08e88248313183c0e7862f0312207417d883706160924352801f0fd60a7c3c086591f1609820c4c04b0092013c26284d10312190c0278049009a0e642638561047a20ac344822d1b49062617d81cf031207ec41f44d190420bec41c44c596f21036124801f053e073c185840c831336b40c4440d8c1e073c31786a523561fac3c086591f1614fc1c8c29b11550d1e1cc81cf114218bc1a38827040a0b4417d883b04920c2c00f86a5053e382a1a3c3991142217c025804d04b20a84155802701ba33ca130c53f05362122096c347025a219c1cc885f04c220e430781cf0c5e178c18586a50fd61e0432c8f8b0a7e182a130c1cf1c5e0b442f19058825b073c096840d0732098441288850d821ffa130c1cf0c5e0e6433c8007000a13144138261072220ea262c7e70ef21d843bd8eaf0c220d342ce8a0f0a360be429f80dd053620a2206c399114220b4444861b069a11043f387790ec23ed2096c20505f6001c002812d05a20e640258049009a013c2068887100220ec22083a9023a072418584c4881b0d340138025005633fc64c81311a710d1e1a3807b10150d1e025804f118221ac1df8025068e12ec0c484d1193d0d1e460886b004e00940158347091e21fc2068c6f08aa325a206c1cf118218bc43584d310ae22342df840c868f1a3c0258049004a00140278ca3193e12dc27a84f309a611bc42b8095068e31a2347c025194200942768ca68d13209c2a5882a8d0f0bac887402f805e1b6a33ec1751eb119de250824f1dae066432587548cbb3c0414d88968cb705d464241e583ca360a32ac5a11f01194e0a18d108c7332f468981431a5918c66928cb91a1d073e82381ce8a7344ac25f44979ace35d466c41cf839e125c29c880d10e248b41cc88a71066012c0248027005205d4360884d230a0574667454585e604744b64539892e21c4463883305ee41243eb8ee101ba009c67c82ff0942045c2a244979d86073e29c904710e2211431882d1092e18e446390490fae3b840e788908c7318e44618871009601240278643897606240ae8d788c7320344228025000e00146d6884d112204b403d811d18f1125e026804b208e230c24b88708c67012c013802b009e33cc6d78db508aa36cc6d884ed097518c68238539040a211441982d310e2009c9168cf88c530c04102460b853621822f1c29f05422084124801e8a7314e42e690668b7712840038005024d14e62508e2f022e21c429c82fb101a231c59d87d71dc2) (q (ReplayFast.packedGroup 6 0x253413d88f9059309c4498427b84f6251c299837884f709ec4a58617123909ee13d89490bb638bc29982c9060514ce4988e2f05f623a41ba85331299176e1bc8946859342ec62085e284f70dd44a682c904f6252a164c375129a0c442f388d505920bec47482a105a20dd44a6862f049e0cb439c87350f0238248dc85da8bcf0b2417d88e905420b441ba894d0c5e0c3c705905485930dd44a6862f049e38bc16382c911aa0c3c82a87f10e7a0e747fd88e882fb0dd44a68fb702f9178e83f8e650ae1176e763894486f30dd44a688d5046e0de22b4c60d0ad10dd64a3904711aa08a42ed83748bbb0004153866c8bb70c7447c904715be23521bad04711aa0dd4823830d11a9170618e9098855f090416982ae8a67058c48e437583e6251c11b837484f705f43f48eb1096a24c20bed04d1e02235410e8944803318847aa40038002176c47c82fb0a66092c33f85c10c12000c13d817d00320054226427b8006000402b81bb22d209ea2edc441061604741d0893b0bb63e9448445db823a0b5c7d191e68b83170417d85da8b8317042edc8e902c70c44159811b02c61b7a2e0c8030002092c2e890b1073915c612482a704c1158e2a08e828ac3165c20c85da878716cc0e4822d06160b543518355211a1ebc1e1421d8b92074c18d81990942109476f80690439147e68c83c518e511fe63883c51a01070e0de81c304c110861d48fe4881f08b4110897c8803143c311860887433ec40a542e582961a9476e877d20ed0ad6124827882971fbc35287ef02963b720f5c63d0aa6075e311866c8297075c2df856d0bce1fbc11984e50d3e052c39781eb09be1f0c6e9831b14ad07ae2b581d709ca1fbc76382330d3e2f1c2df85c10c6e109415a847e83af13943f78ec704661a7c2b18bc72112072c31e85af243e16fc2e0856d0c6e179c2ee85110e5e27444d18819102a262433f862106ee4174019855313821f0c23f81d721ea022c22581eb0a3e16ac4be42b1823a3f9a0ecc5ed056105b62008bee82971fbc0b6814b04661394763869f178e3b543528edd0c6e17040ec812308fd05b617282d10fde1cbc21086a51dba18b431b85c10b5e0fac11990891d8e139434f8bc70a22487c23f8683099605b426683b30d26075c2c742e585a21fbc119872f05ca1084825414b89ca13342b0814b081e139426586830d260e842b88e6105760b0469b45718fde15840a5840f05cb0b941198ed520323b72172c4e504663b1c34f8bc702db178c11984e50b9218f490f851103a61a0c76a86a50c6e1334348869305f6163c8c084cb076e15c41da8e610c1205b4172844b1619178e11990890395103e3f78ec7065208cc76a86a51dba18dc20785c112e115860a587ef074208cc76a86a51dba18dc2e081d908ff25c4207ca571dae29e20ecc5c11c5e103c4c441d783ae076434181cb134618842dd8ae6881f144427289a3013a03d2200cb9913aa3b5c59a43a18fde3b1c272869f1dba16cc5e3414b8fde1cbc828814a86ab07242d9822d06aa471a0cbc2d9080103d632585c7243e3b141bb905d032e06dc00286010b760eec7e4840f074202b402e87db215a19d42d48560800b417476281b7032e0ddc32585c7243e178c23f8ae301ea04242b38005081d10062ca868d0fc61cf420046118cf63bba305c083010a003c7d343978c7619ba002c005072d094e00282528bc7001438c451f800a147a2e8c0051e7d16ee0028f3c8b5b001479d458d800a3a9a2b8c0050e99159e0028ecc8037001400d405d800a01722a2c5c109890ef615e82fe80e301c41de44278d02109a090c1211d422b820d0c7bd034114a62e685c50335139e65e81491a25036e17b80da866f0c3c19b44d18c3a15120efc56703bd131631b87ac88a7185c37944518d063d7a17cc61b05f1112616b923c862b183c18a43fb815a0fea024c3bb0091109618d8676868311241a0440d80023fd2201c0011fc109e6000827884f7000413d44018626421a1cec0011c7d05b60e8816c8733183c86140898cf602221c8c63712810e0e3098ef686e71664877436f8cf617421b5c11b15350d76315839c868f183c8d643158c5e46aa171c2fb1c5d0b7e310869c85b7346c0a18cc4856b048c8178f08852327b477c8d9a850b1f9c8718e5084fb0a443044263880610042c74261800209f2083c10722c20a1212fc0050bf619ac8c181c31f9d08d61499043052d0856515823283f3183430b8b4a83df043c1ae415d854e00041278e6504f902e620c8f4d1dc21e0c273404b96c605d430e859f0482072416d804b1d061e543c787991c8a1c2c15a813103dd012e16d8b6302ea167c29f804b01721c8c38391a716e102e61208b630c3a484c12f90df16e9012e5b1859f16ee0ab416f82db039209040ba861d0b3e1f7c3ee87d70e0e1c8472281ef04c604c415a404983aa02440394025800a01743d281c10cd9002600280b91c961e9433640078c2e3de48e740058092012c0a9815d001208d4003800500490576004836b02ba201a012c1270049073e6558ce303f233a20d8c58d07c50676323831d1d690576004836b04521fca013c123088614e2012c027004a3342096c00121b1013e06e82a119e101362cf842480570c542e087b71e32451a014c6210d2d007e10a87d68013007c76180290fea04b4004861b039e) (ReplayFast.packedGroup 6 0x1ac04c40bb81f202ea1dcc6cb01990e6e32386b8868318fc1e5433b87720d02004c39f00110ce688182fc860f032c09442c38b5a0ae41b440498646012412942138c7e11b409f420f8cfe07ba105c39b067102b605683ec83af101c23580cd8b0e160420540cb8d0640b204dcdef213e36a204cc20f1cc5025e66c86e11aa9024e04c8093012e03348af80c10136032c19a409b8136025c087919301263f143688269019b026c04b86db021e054a04dc0931ed6025c2c0863b0d0207ba04bc0931afe026c04980971afd032e1058f691c21026604990a4812f025c08986db02a5025e04b8f730c76024c7b58581012e388c34080cb019a0a9c2b88307067602620b3c4410a71032e0498f6d046e18ec0498f6b0b02025c0008213095e075c0658577060209cc7118fad086610240b341d78d0245ba0b3c63b000219b47b5857104920a640de81668197024c2e04099a266148c0eb409787ca024c7b58099012e388c23f8f6d1efe0f1204cc09907ca024c7b58e23019a032c23f81290c7102661f28093012e006437540978126388c7b583e5019a0b0c7b68e232046026404b8e47230a0bfa04bce231eda025a04cc63b0d020ae404c8013001e113489940cd8b0615dc1f383e309f20332161c0930196388c7b583e508fe0b0c31c40cd9c8e0fb2065c63b0d02042407b8017019a032c1f042c39ed61604811863b0d020af417f8621058647dc200913288ff160c2bb847f1c8e194c35e447f89f613fc85343e5812610d41f240078752001a21ac5c1025110ce27c84328803033c20091c523e90f961f28621086a133c6be443587ca198c08991d50126388c21a84c909f61c221f2c0931ed615dc1f286f90d2e133a204c66904d10f961f283c50126388c7b68cb51ed6160423f82da87cb024c7b585771f5a1bda1dbcd3f1a0604c465242c3858604a211cc52b1e55024e11c8129012508e618e8239012613d426b874909ce411c7bf4239876e08e21f0c40122650ede0498749076e13d426b83e10b9a3dfc35784e687c3024c094863b20c90ede1da8093063a04a21dac63b0add08ee1ee85ab1f360f941da835a81271bec0498e4707da0ff488f839f0bce18e2055c3b3231d024e8238e471e6242a411d809322ee09a2049d0a91c8e08ec05586fd0d02024c1db85ab09b6172c03243b79c8e3cc44524093a152391c11d80ab047218ec37e8681012616ac79c84db0b960ecc3ed83e31c0e1022049d0a91c8e08ec37e8e4709b61c7426685cb07660e8c1f083b701251c762668708889b113420045498a9230521f3c57707cd1c6616b82e905da237a264c5e704e60e8c26487088d33188434c42db85b634fa105c20b1c21086610c8d4c8d9b1b346aa47119a5a344c0a28d648e1b323465485d3193912e6023804309711c2e6778d070ba63402384cded1b4e174c6fd46fd84261bee27684f51af9084e2658e331af901b604b806d012902ae288850f07ea10e2036c5cd042601b2012c0ab00491be654e82fc8def2a7417f42699cb63532128c2691f51076e26b910682d7076c128816a836315fc0d843dfa26a0f7a1dbc3dd00260edc7f74073876e01ca379c24b1ef51bb616b82f105da23fa375c30323910f7e2bc858707bd1b860998d288dbb37fc89846db80aa014425b46d18746157c02b84b682cf059c29446bd87da0f8a23fc1090d790f161e2847f0e12332a366cc7f026a34a2365d13d0c011af6340839581ee191c85b437d872a0df232ec22d0cb91ae618e8d5c8d5308b411488ca8d431e242ec468f8b4e43120b4c17b02d21a3a202c567080918c6237853c86d318c41b48cb102923422347c5150c11139e2738d648d1315fc0e890248d0f160435946778d6613722eec6410bb919d6116822911a1197611488d88c4708a446642199aa23562036c1d500da08620f1c1e30005149631185248caf008c399445f88be21e2329c11322e1190e2bc858707c518ce3f4811b1d6212fa28fccb71a46050c686447f826604d463543c59e2a33521b4c631028e0514656427d88da09f219acd2b0ca632ea139c157230a439c31d86210cfe197427884fd09f63db47b586b51f8a19bc33585770b020a7c72e82730d2e015405780a90506113c1448ff114e618247a085171f8e14ac13685c106d2195c33a86330c86147c23f83c5066a326a33acddb1bd6340468c83351bc919760ab863b0c421a5434c857723521ac427a866f054e197232ccded0cb2329232ec31d05f919661e28dde8caf279c4ba8a3b1d762aea321ccc31a72050c68b463399420f146ee462b84c20bf2314c4150d8d187e11688ce8c37129476c430780020c1a061c0c304b518062c38581081117b685b910c8bcf044c25945e380023fa2218cf050861177e08c912e8bb70ecc2e384088acb40dc08d92070efd151631e866e8863031c89d80e90c7a1d02217c6210d323d5426541e7826e336a02ec431085e01720f2c61b0c3e28a20f0cc9303ca07840f38c8a83cb079464344d1869a1dec3bc87510ec20a1c09b82f886eb046c47a404b940e24940258a6e859301ec471427b81ba13420bece351d62393a001c91d126209ec16488f902360c6c46a817d12960c141ba894d02c623a42a280030c9a24a2299c5650bbe12f20bec931059223e40be891c86f3187c7df42c986ea0b244a6427b86ea))) (q (ReplayFast.packedGroup 6 0x23ac1a38002853b169428681c70b7a0a721a5c07b15b10cee02e840486730bc45c6432985d228e218bc61713f90ac60e491ef0e063b8472287d2853b43ac756426784ce47ba0c6c5bf023a0eac0c6427da1ba176403a83a51b7d099e75b83a6844f310473d418f994a370c09b8d02831b0b5c0c7818d044d0986320903f03de3dca0ecc1d91ff1094e2fe866e849b06d414e423f8a963a0a11cc2fd0d31027e04f91da844f0c2c89c8edc844b037438541e79aae079c640421f849e4442109cd2f191604c467641d583aa365a0a2c1451ac507de00e83430c8505ee0dd817a83c7070433841d583ee36240f18c8e80e70754039420f8cca198430441479a5a32f40a38d64841b015c83c41459a56051468841798a4205e44a1405580aa39220bfc00102fd082e174907082cf16cc4de413f8c8204fa0adc641053101be107901f00dd047e6a08ca70262341207cccdb190204c469540d59bae0c946da401b803600be0ab8c2e803703e401780090036035417d8b53173e287411b81631e4e2f3a084c441120d03e600d80d5005e08dc793911b05f618fc34181ef0012122c106825281ab00bc88d88a48037006c18086210d0200bc31f84a9046e0bf42e68f6d0d6611bc733820904ce3ce40e083e91f360424265401b805e087c00482d101aa006c004848b0426093200dc02f043e0024168801b01ab2dc4534831101f1006e1688009005e087c00d848b01a9006e5fb8aaf003603e63ec8ee481ab08e482487e502b500be06a802f04c2002407c800916a62e7c1688bcd0c2e1a2c3eb8ee11e46154458e40d5805e09840048a931ea62c745cf822b208e26e2017c261005e035400480f98c7e188418e86b3221215dc04e869481ab0024168848b01aa2dbc5a484e90f0a3ac4775827c81ab00bc130800909163d4c2e0838501aa2eec5098fdd222903567898b3106f228c2017c02f04c200247a98afd14d20b445a481230e5201268238998805f098410582730c7e1a040f786211ea60024024802f1cce08fc06a80f9162a047c82389b0823f0b4474040f985a20c240b340d59e4a2a1a017c2731ea60b4422e8fc51eda04a40178e77162a3a044d8402f907a2a1c52b832912e2352c06a8d2b19b63444112822706c6047c07c802e84170024168848b04162dbc53482b11691082e168848b15420024245820a85cb2d1c10e899085872e945a142b99c4e2d32158c3090a7617841a8427d8d1a14cc34542699c1238ea130c2610c7e3d7433f81ef0012122c0ab821305f6083413e8b52841b33741348b4909d20c44106426981ba2b74509421382ae18fc33f81ef001209a41098129015b34b40568f1c84d30b441ac815704d109f65cf8163143909a666e80dd13c22e94509420782fa0c2c10342619eba0024129cbbd16e20b442b2903707b61dfc17d8f191562255c128c309056108e6004848b17ee08e45b8424d979e2ac469a8bbc84732f3c7898bbc841b1b0c0a5420b955e34d45dd42078fd20b920ebc0dd0ac906e668f8ca482b729a45508a9280370c5c55740098036002488d8c2e822b098418140258a5e2262004c01b02b6006c88d82070cfe12a431f84ab0c42002423484731cce0c1c126802506d100260dc82070c4212ac31f84a9022a19fc004801b041a173c105833b004a173c0eb84070816181c01d83bb04a5083611b801a837309a400d815b040e1a4400d911b095218fc2558025041a11cc1f28638822b006c88d8d7d0036056c00d8207041a11c413e84cb0cfe1a44733846f0952042634986910cfe08dc0dc86a70b9a0bf43598267022a042479c83cd0471093609f824c837306e4128427d89be0832134c34b040d093615c82fc841b006c88d8d7e804b00d4012420790da11a400d83030602056c31f840282b715648b38f070975042610682090a7901a62ca8ee28013006c0848559239601141cf8069001212ea08ac207041a163a004c63f09560022084c495114901a631084ba8037006c0348439092a30ba034c01b225a116c0ad401b82ae006a031c06300d205140a38cae80d332cc0a48d0a80c7330468a81431a6d006e034801b00c60e8c8cb80570abe042408a8762841f15ec2c583e280d3006c0348063232e042405641d186ee176a034c01b0746018c8ad8e7a80c7006c331806308da074474f4063803618fc331806900c602b6030863880c7018c05640699d3e01a41f6863880d33a7c31f801b0cc6083c73d80690159083e10784cc82cf048c0b341d1899a084c19c40ad82564742024c47304fa1ad200dce9f04d20e7c1f391670976042408a804300ae0fcc1a9915b003601247f884e6809309a41cf8e9f21560f9c1a9915b22ce0fcc25d805700860454084801b08760f4c19d8f53099a19fc348833506d211a423882c30091006e1cf843b07a60f541d983e1003602b40958f930bfa0e0422886890c55006e1ff83d306760f541d984cd0cfe0e043ed806b08a207442dd801b05fa093406943fb89963a7a134c3e722ce3cc413443e782ae0f9c2398d7e87cf0f9c74f83ed87ca35fa056c12b07aa02b41ff806907020fec16084890bea01ba1f3c2691afe0f8431c43e58c7e11a42668621060d0f861fe80ac8797032412d43c59baa346c0a48cc484fb1914340827c842b0c4410a41a18b6606821e1c5970785054618781508133) (q (ReplayFast.packedGroup 6 0x11401d80370bf2180c287851105ea12e4607887d10ee21e42a18c60804b008c00e806f00ca3c0c04c402380de0074022803b007200dc2fc86030a22008c17a802509f2303c0c54025803a008c30185f905ea010c023806f096e141a011c4ef00de007402284ed004610e401d803908460092011c5c300de011401d80370a1e144443d889f115a15740d6401d98c600742bc85f30045007600e806f00c9008e34b84cd003b00742778c62803b452c00e84c7185e347c8eb8022803b00740b5402380de143c28880310aae01aa00ec023015e13c42159155015e00748c68e5d0061007630185f909061814288851301a6068c066837f181e04d400e83430a4e2bda011c16b004631040118e9d00c21522011c023007e0284056403f814e4634037801d0686143c2888557087200fc293806f0a1e1444540403f80de144428785571b01008e0b580230a6231040d9803180de143c28885570872311c0e540238a0e01bc2878511099e008c8c685570872027409440238c0a008c21191210229008e1df8ec100e61394037801d0686143c28885570872072c62380bd014e0a340cf80230062227423a8c3c804701bc288850f0aae10e4052801d004600fc3af842918a9029e301860501a6068c2a44025803a0d0c28785110a320092035c0a700d50326854823c8037129400d406b803a0d0c287806a817b17e430185ff0a1e17cc0dd826d02d1029e00e83430af214540dd9024814b308c0528c18810338bc0944073803a0e1c1c48c5080df02f403780c900e6029c04083d7184d01ce03780c9021e02041cf8073003612ca064c08101920f94056918b184d03266138c2b01923c847f8806f00e6006c2fc85810ced03261eb8080814f457c04c4081814e02042ee810c814f318c03780730af2029c00d80291149029e03985f90b02029c1f280c91e41029e2fc85f3010219b40378073026601bc039812909b6137479380a7077104ce03083b90bf21604270909102661aca040cc63010201bc08783a30cd201cc302850f0a220434259801b04f206f41fa410d9e0a01ba040c06f00e617e42c0808107ca3c8400d80c99fe219da040c06f0cd201cc2bc81a507ce020426683de810301bc7bb845b212a020400787010a9101be05e85f90be619bc03780c9054e397a064c48700de03242988098819317e42f9866b00de0434071800f019101be03780bd80e6055a037cc2b184e17e428785110be601bc335866f1b1e3e32037c073003a0d0c2fc86030af217cc33580bd099a1a5c037845b1e8d02f62fc85f30cd619bc0fb80730c06181410880bd09be121414483f2842317e42f9866b0cde07dc79080610bfe0fb42a441f79e42069603080730a22144c1bd860109b505ae00e83430b0e15e41f184ce826b1894601407398c601cc617413385121522064c45b00fd02b660e8c150266301a055d03f05fd026660e8bfb026a3052039c4f51e6e17cc2fc866f0222116c0a9406d85c20ac2035c51908ca000a032c157185e0192022c047008a0692032c15700ca19fc5054065819201940308227005e2294032806105f601cc064800103ee16ac73d826f00d61364322916900a21564036406b89b6098c388806b0d5a08440b54065805e2294039800103ee16ac04c80ab00ca11dc096406589b6172c0328051072902ae06486388133032473d8c410c7101ce064802f0002229417d84dd03ee16ac26f80ad04de09ac620847900e6098c04c83fc80e736e4326829902fe39ac01c832301560f5c03940ad805e1374056847d08ee05fa056c0c9015907de2658d7c81a311f423b8402819335f4017812905f61332017c02f01a2032420281f681a303447ae840102ae03240fb80611d3e1a4426e8fd308ee18e2068c0c9153a1002064c40103ee3d7474f80c902ae46347a391590431032612d80d101921a0c16082bd0d220c1c8de8f4707a2014c8ac86ab09be13742e7823483ef00bc0fb440798f6351a0fbc1f708121d3c0ab871102ae07dc1f0840908020c0c2198e9f0d22101a219c30308020aec0ab84090e9e07dc3418d7d0c721a4c13184de881307dc1ff44078d061ab406341f782ae30bc0fb43e597f6307409b8c0683ef07dc0ab83e483ef3a7c8d28401057e0af47ae869103ee137c26d84370c8a109c3538477049b093414b41f788023d7474f86910d260af416081570d06098c1fd83b303ee172c26e84e708ee11f40654235a23a08d21cdd0790735100620082fd025210160ab83d307b5100617e815702520f821ffc1571cf50f6e6ac83db19b90026004809287c30f846ac43fd8c9a0a621f9c6450d0e109a1f6c47b0c02041a037c6910d2601bc26543e98c7e129482243e78c7e1884014801b0cdd0f968a683d487c32b3469643db826634b21eacd59190604dc66e43d381d2039c028917c846b193411a41f78d0631d2037c1f7019601ba1e6c65d039504c664881311a65078e89081e30f210eee2d591bc81eb144407a43ab8aa614921d3c2f111dd064e89d80e91e0a44dc0634073832601cc2dd43858d521cfa098c13119e90e060858e6886f317ac701420785ae081a1b4c22d0b320da2134c41509d61e143c18eb104d10da635084ea840b39fc102434b869624e21b1d153076d0d663608ad486a7110c3bb40d581aa36a21a8c40f12150d1e17482ed11da) (ReplayFast.packedGroup 6 0x187a007c01f001e04d47928129098e050473a8a3e828304a473a8f25150e0b3c8238a4f12d623d411482ed038e099a09ac0ab001d01c62638fff17ba1adc3498d2109ae01c40c540fd9a424694754400f803e003c07e412f85ae25ea07ec0fd098e04a41888c8902d204d46968119025e2a24317902711e904be33f8621025d04d656a8a8702320734499412f825234b408c903f0c8227740c987be81fb04a4792813481cf0c240e640598c5e04ba007c01f001e0162059c62f204d0166263867f01a2016434880b301ce2b5455f89eb120a03748138cdd0c5a031a059c0b315b1016626380d12162393402c818101ce27ac569890504223632073d08b01a2393418880fd00520d1c6ac40d185f642c40fc40b39592046c02c82fb13e602561d682b280b32bbc56490b11c9a2b9448781f9045a27cc0c08cdf229a182c0748559080d003e0a0801f03da131c113869105f61a4c33f800f14262d2449980d1013a037403d80590a0d003e1888d651fe20aec05981e3188203a40738d7f0c72014400781a50129078e66e806f01ba353411688e481672464813807b045a18b43178c831a9a078c5a54059898e13bc0598059002a039c6374059a18a01646374227a16207e46ac821185d20bb447241ed8282007c84581ec841f435c1e441ed83da0ea408d84c10efa1fbc8669113039507e6726820e83db00a481f80fd8afe03f41ed83bb07a9050600f84c703f22d3c5de8597069624e4176822d04220bec50c80dd0d8205045d786e50ea21c1c0f681e902de077c1a19246842331f48f08d4683f307e410882fb041908468588e4d041a083e1ce8e78841b1f9c3bf86e90566046c0af88f083f3026449240d19692335c5d4401f803e13bc6bf401d803a03420fbc01d070107be00e826083b30074107413f803a04fa0bfc01d02fd06f600e83268197007406541bb803a45ba0dac01d0bd906ce00e8430820f007408341ad803a0f3a0d2c01d04c5068e00e8450833f0074213419b803a07ba063c01d018d062e00e89f482db007420140cf803a033a0b3c01d22d1055600e828a80cf0074033412d803a43d208ac01d025903c600e865e815f007423c406b803a163a00fc0af022a007c28384d700d62a2c58c82d71d02411c4da406b803e04540578507025213540b4816d208e01ac078815502ce2dfa0b6c01f022a02bc0949047207e0bfc178897b01e32a1c078896a82d339d4530406b93662a2403581ca82cf2684078c2f101e2432a08acf25015f007c055c31d04aa093c18e864703ea411c54e84370eaa0934106819a8143411c31d9067153a0c7412785c5234a1d540da816680d71654229401f803e02ac050806b022a02bc834411586223b6458c8d5b0fda1c4c58c8d65063626d42f78936815702ac00f80a100d60c4408d845d1db204543be87ef2226356c8268ec702d902ae00f816903162a2c16b80af025202ac691418b8142007c0b4806b0c362c646ad87f10e7a0c440c58d65207e0c6c50b89b505d2091a0c5c09d0a0d05ae08e82d703b105a600f80a100d6046c30d81150efe1df437487ef207e356c58082b313f1059e2518672822b44a481a8b00803f028400f811503f2059c0868b17222e22520b3ced900d5045603f80a0817b29047e18932803f02f40508507013a034c00f40a180d602845e18b770a0e134c59b811b1e461dfc37486f1056628e4834801d00022f0c2698b3706d6275c341824b08f2193425080cf1f5e35ca087d21114dd0286087806b0a0e134c08a8bc116360bc419c8d590fbe1c4c0b38303003a093c3268c310002100c23c8939089635cc2f78faf0141059e09481359cea2a3208ac4d30236045481a8a510efa1f840b4411582362dd458183391cfa44a2087c10f169e185c1788bbd148235643f087e30dce1cf412389b7207e286417f80dd0da604ea087c06b0c3640fc08d810f0c2e40d43be87e114824044519410f96e2165408d8b03140e44a473e8f9e80d7043c035410da2261c5419c406b8a0e01ac0868115169a2e0c4738bbe822b043408d8115039604d48ef8b3e826b4504099c77d0fde444a086c07f03f204d40b38b7e80d704340358d78821b04345a78b8511ce2f02086c133021a1df43f08fc302d30ce44ad4167839602745a48129150e05562478d3c826b29043eb8e0913da3bd45c041338c1a185c5ba41158b66046c0b38b3f21f640d2087c507022a02f6094810f0179007e81f801e821f40fc0874115a07e043c04e81150266285c18882e91fb6090c6b24133822a046c0b38b3f02c6283208acbc3173628e41e0906102360ba422b80cda0b612fa00fc01f0199043e17883031ab1043608d903522822d0207bc5b30b722faa069c11b00d10336520909b062d016607380e9002e016205ec0af1a59016602c8356815f046c08c8a8a808f46f402340ad82363fca053c62f0c1a387c25a40479eee011a052cff1052d028625089b68133046c0af407f896a1df483d40738b622822037d1e11cf501ae5fc91ed16ed011e0418085001e014407b8334808b0074881403f8bee094a01dc3e907cd00e616a83548063191c36e40258bea097a011c59d09a1007662f801d0086008c020815500720072011c01d004600c4020800b00fe009201cc5c300de011401d8039006e144462d8c130a5e117c627403180de)))) (q (q (ReplayFast.packedGroup 6 0x1664481402b958604bc56487bb00561cf451e8e2f05a2034c188832e82df064c3f8873d158604bc564816f147a090c4814193832628f40b7ce2f05a205ba0c9cac3025e2b24185823282df2b0c0978ac90b66074c18d8f0f04de18d4560412fa08e2b0c045c1b712ed00d626a86450d6215dc2528273001e3eb2015c02b120616cc01a402b861600ac560863515863a3c3f8873d0422240a015c53f025e022c01585dd13d104be14d8976811704bc0458ac0825f04bc56285471585022e562812f0a7e18bc14d897701164152097c30b158a18bc5618e8f0fda1e4c12b890281171fa471a8e391205002600c800902a20c0200ccb4900322d2c0979185157e022c5a7815104022982097c15104d62982045c019169609cc0a88a61025239d200cc9190032411c0a88a611322088456f403385420c24850833e80332d3c48c815114c20c2c1984009923200645a680090d322d2c5a48019169a00cc2d58abf045a054453081c905aa00248928b4507320e0c840816f13fa1cec15a829f065500ce0048019169a44945a282df0d3a2d2c000838313f900660a88a6105b2370c004c15114c2022c5a58009169e00640198b4d098e086455f403382f213ec81f803313f900660458b4b00122d3c0a88a61085e0ae2004c08b169604bc0138009169a05445308b49032e0702004c15114c200640148b49157e24642bb822d08320b540048d9d037e3702097c08b169605445308193169a09cc094812e83270544530817909e23db40c98b488383411c4c8408b83822644114808a85130c24108422982a2298418590890fd23bac2b48b4d04520b5c08c81570252348a114c4c7157e05445308219969208061e1891883830544530921b169105460a88991036e2d220adc16904cd0546045821d168e18d45a490271231022e8238b4e80670bac30c83111232168c7168f1b0fae2d1c7048e4500663b544b28b4b15f229840ad8425011500ce48c82ef00662d148c08151132100ce34281c11e5100161bb84d3000a00cc24041c18fae382415c904d14c23c04172400589a600120dbc22904cd056e309862f040100161bb800480bb08b402e402580ca428a005c00b0049049e00583f6822b002c2e840f5801616ea079c00b0b1901067e890ae8017010400540379b9e0fbc6e640358d461ebc12b400d854e056a005c00d001600d401b812680bb16d464a40098c7609cc02e86b304a6024c00481c10431017631d9044800b417476281b70c92171c90f8c1f000a03d422584a7067500ce82e8ec5036e0454079805d00650a0611b819501f109f61e6826682ab05543374023882a16d41b440218512278c08c8a05142a2c4450a828104fa28d4010869b05a20a2414589e280430a244f18119051a289c13e8a35142a0a6401084c7140a27c48f380230efe3c64145cf4920de0a2c51b4299851204a44f1811909ca0a62146c27d146a0a244f1862702320a344f88fa502520a6601783f0851b0a244f1811904fa28d472682d1142a28148f3877f1e323d2451b828913c63e24145d04712cd0a261308a3504fb0bc4258426185021afc51b826111da09f44b386a700e217c434a427d942a046c502830d038e088438782cf13ed098635f8261146d078e27881e284f3048c72b8e4f0efa1f843e640398b66166411681c90d460b5401c87af04f906be3138fa50b4e0eac256863d1f8e40520d5c1ab035e175a137c0d3219d09b620c821484d704a40ab8e7484cf08dc07c42638622375a130c02f0b81097e8a68f6484b715dc01442438616084207aced701e9001e2d0800683cf236c07c4127824e18e207ccd4d02ae03e46a641d983b245b207ccda909e2369a021c0f91fe2079a020c0430082054a104c5cd0d65070600d863b1c9a3ce411b81c107ea08241214253894a024a121cfc50b8a18c211ec00f0a0502fe01080bf004d08d679781ba803f13c4276801e822b00dc79640279236009c11b8993044234c2065cb53004e264c7ed82ed1235009e5a9802714c6246c0658b59204e18d410e8b508197009c53180cb1bfe3c9c01740cb804e298c12580cb022a2d648ee80651bfd045608a80cb16ae00840538b42822b009c1718a628197009c53182e31686032c5ac8b57233a43243eb8ee10969032e0138a6316ae092c000919d23ba0cf431d8117019610f45a190db2191009e013823516b1009e5a9802713fe045411e82530002090c01082a7072d094e23480928487246c11e8b530c9e0b541168243064208dc0328d9c8487246c5a9823d045a0b5418480651b2e15647388d52847b37fc4c9921b16a508d616b82c2804f0b4c11a830905a6090411e8afb1ea62ce40138b42847b0cfc397877d055a177c8948b42846b0b0c5ac42279c9a000a069c22d045223340699047121d034e11680d311e60b5c5d2890481a708b4113890d01a62412113c22d0452233418d84a105c6240c8a688e10622037467e421185aa45aa0fcc2ed22d5005e00b835c83db047469f41eb8232046c54641e389da003a0bcc00f09da35fa0aec683054e093c32080010bba05742b881bb03d605e20aec24f0c820004153815d03760a620e6cdd11b92115467d41a5887a153a0c9c1971321062e2f2807c8067171c7e4910506ee00cc225856683031df43f7823282d319d438d4141881e188c1a841358452) (q (ReplayFast.packedGroup 6 0x13404485ab0cfe01dc480805d14ba0ecc2e7806b038a05d417383730e0a1d142b1923b1d05017602f804d009601dc0448ab1120201743bd903480bb164c7578793047e2acc8c2805d1531022603b805f00f22ac455a89010cfa14fc2a0836480f301dc02584a1022e025203bc05f0096013451989e500ee01e451180890b5601cc4fd86291e450226519804b1472118c29a407980ee017c4f2804d00f246143e54079946628dc2a580770b26017c4f2851700960794026807913f60224263821d0aae37ea044c4411e1628e203cc3b3034623c42d58a51147101de519808b11e1017e0258e3703ae38dc51988f102fa1cdc144404b8a2e012c503803916ee24942cd8f9f023619f43eb853f1dc245048948b41160641745b5854116e1016e1d783b10d750136026851700b6012c02f890f04f6292202fc05b0a2e0834025405b80b614fc026805f041a249401c807b16ee046c06d405f8c3a2b24487844101ba0bcc0ba82b30dc61d84390845904ca122c14f82a10ce62bca02dc04d00b62b244878e830f2e1b9c159405b850a013402f8b770072016a02fc11b0c3a0bdc32a405b94de0b7408e82410b3a21bc439861d021e0c243c786df22a2146c28e813d01b2035c1a4834502e205cc03b8078809b27cc2ce8a07069a0ea441888350fce0a1477886c50ef61de40d4838f0ea21d841e3828705f2028c07f86c90dea01341b78a32809b05840ef8176808b0e0c5de403981a20066011803916e2280c00c820b03950066011803916e2280c00c80450622055c17480ad013a35f2022c91f230a0264015403980723c9c1398023123e266411b82211a9202746a54039804600640b780391f36189c33d8fa5025e0ea448f8071013a26647e2829d16c900e60b78b5d123e142c2cf9047059e26640448afc804f0aa48ea40238326008a012c2ed066647cc701402381a2008c01280270b4e189c0c6824f09420c6c10e91a500b6015c75e915d052639b414a402796be000c0598b6280470344012802300062d8c500822d05ce009c10e83110aea2d6a013c08b0005008e01184a10319008e01185a70c420344013804d0195009e00c8023004e1df4188814a804f006408b8621097e10f402240238c42034401c805f004e249406885a701fa008c58183b303460a0202fc5a70c4201368c280fc8073249400c867b0072009c8c281af15922dac1d4829d0942267a01cc4e514ee0062012c019007200940138193124a013400082fb07f22b2449286f305da09fa026c22d140e0b9c0ba838316ea4614015807b03d2046c1bc4035806a094c0504025804a0134793818c809b00e4492808b0072145c171821d06e1009601c802516ea24941c1828105c6281a012c0250032013449084e5077e02e448b805f046e04d426581571a91017e32286a6809b13942c9822d009a0c7c4418025077e017c047817f23620e0c164408f8a2e299c032871680bf0ea420c82cb022e1b1c260404d845a01342db81c7004a164c285867b07524274636404d845a266c2a5838312be000417d824b004a0ea405c8561131e1ec4322819f022a3ac40d24039803200e402690cd0fe21cf4136805f062207e202fc64f00bd01ce1d981a2809b16cc0268fcb0a961fb43c990d5005616ac03940398032032c047804d0c1e040401c408f8032461401583a90b660c44047811b0315034e0bc8d7c809b19ec49080390752013417d83a90b66164c285867b1c5e266c0e38e172099013611685b3140a0b9c02681c701a50406210854b0b26142c2d989ed03f60a4454287ed0712040475787930c22127428e85d5031206ac3b9841b03ba1fec8194073877e164c28585b30cf218bc7e5860f0a9607ec14887ed0fd22a14248849b09320d0c75787a10f263ac40d5851d0baa33ac0c48411083e0d3c03981bf074a0ebc1f1865700c2213c42d81d110c506fe3d184bd03ba11143fd8656836f0d341d487e7050a1dec2e99238829b05340db8a1313de23ac51284410752046c10291e4836f0374682414d923e280c5ae82f302ea362a09ccba915aa24cc32d8a1281bf3c148a9800e811f18cc87c405f84d216cc188811b042a052c26283a1083e10743be86c30dce1bbc22384c109d205340a783b101f6127c3b787710dae1b5436c808f00be0cdc06f8138832f40d426083a9005505fe1d48419041e158207ac0f5006719340bf4025807200940198193a08e0632019cb752076281c15082e9006629bc0c98b6b0b62151c90e87cf0f263a9449241938c9608744cf82470e762494389830d044617bc2e38b02831b04d41334025804a00aa045c22d04cd009600085ab1f4a1a5c0128026807300ac2d58039004e022c00080250d2d022e045818d0416238a0c6c22d01f21564738802f1afd022e045892082df00bc769408b8b6608b407c823703e6034c535830b0d460b5439a916a807316cc0158dad00720084490822d032500e6059802b1d320b442d9803902de022a01cc02b098e3e6c6d684e50072276c411881f14020c2c85f83151d260a8c118822f054a0e2c8ed818d001100e601584c70b5626fc53580391241064e1748311219e0cbc2ba91c10e6a2d9c54b8e091ab62bfa0b7c4c70b56178c116831122461fc439e8ffb11c5034e4cd821d16ce18d4813408b924218bc867402b9586022c561802b02de) (ReplayFast.packedGroup 6 0x78c03b806b00f2122c03883111ac6403c8de804280e301740258a2901ba0794084406f8006039c023c0d1082501167a485e9032d000e02280d1008e005c0378003150e03544994003862200246d68071000624d4122890480e3039c0f1822d01f2475c6bf406f92722ef40968a8c808b005c037800900e22ebc0228a1880e301c4263801280e30c440389123175202641ac893280e31fb43f88eaf0e7a3fec5088a13242a27aa037c047002e008449a8bab05e6072c066822d011e01c407c4047808e01bc07384fb207d01be02391d9230a188400b915306be01bc035c4fb00d600a2023c04703c60392023c67f0c42020c03c84a5095e032c00b804701a203c40948144808f020c03c84a50a0a00248c2801701be011c06d8baf14322b64360893881b7010c13140cb8c8206ea059c4f700ee35f2022c0451271020e03b800901ce004e0098d7c80d70444035406f81ce01ec0148113143501ae2a280da802f020c03585a720023e6c0f180170252032c6a04017845a39342d390011f36131c07c85590252475c03780e304ea005a041c06b1f36169c80081e3025202cc6a0406b9f36131c2d386271efa020c07e80df00d504be0b18260813323ac4f78099142504b616b91f8802700a4089915323b23e6c50d835b002634848b983b681cb18847cd80e71afa008c01480db02261512066c0e507062a22038d1d700e2131c6be407185f6475c11b80cd02a2145c8f08d7d1cf6003c0388ff1124e35946b4834d06222b62092cbbb155e27441158b30823b19040aa40ff9efe02e207ac39300f103ce30a824c81d34764029855e81cb0c2439340e181ce08e206ac309072238e45bf8f190fe200167638d5b1762001458a4057a0f2015c3ea40cd81be35f2019c46d0065031e001805d127101f608d831100f9031618086ed011d02a6217802e809f190406340238222008a018c0b3045a032a014c02323aa47640ab805302a6049c05b80e101d2005401881e3098e00a40274055977a01745f0404f9c9a060c02a8135029900c605b91d904763e6c03a805500561c2409789ef054236ca014c01501d203840a980b723b2014c0938157004647540f18417098e1a44349812d00aa03f408f401581d247640298127004647540ab80151b66078c6da4015819a03e40ab801503c6052c1de80d4802b063c1de83251ba900468ec8153016e014c09381570022078c00a823b09ea03fc7cd835f00ea00a200ac157002213540f191d900a6049c01180e9002a0e6c0944015953a02a2008c05300463f1402780110e9e039406280150061013e02991d902a602dc8ea80e11f8a157c011812c8023014c8ec8153016e47540708fc50abe049c01184170e12072c008823b00ea00ac02789ee802347640708053024e105c0ab8023096e3854008818f033a0bfa008c529002200542e08125015103868ec8053024e055c01191d50c82038433f8621230a0fa40fb866f036a105c27a8699047201d410f831b02820af410940e18606052a066c157076e01ae0f1811e804747640298127004601ac89d811e80d7008c8ec8053024e03a403540a985fe1c64098406b82ae078c1db402382ae014c1558153016e19048ec812701c2008c690811d00d6078c05483dd01e902a60f1835704760c0a035c05305561904011811d02a602dc0358d2102ae476428080cd06ad01ae011815700a60aac09480e123aa054c05b80a9026e105c03580cd898e0c0a035c2bd2046469416082d10256045c32084cf0c4206f401c868f0d2619ac21e80f300d6113c2e48537027204f4066813b01ba232c701895c827b23444bc89610d8226b209cc1390632073209cc195039e0374514805d143104de3208501023b006c333811c81eb1964014ca1b0055008e09491d500a60aac8ec812702a602a405b8137060a04ac08b81571c5e04f407a843d0046023c1d380291c9a461434c85770afa060c0f1840b0272404c261877f0de207840a788d7011a244a011c14b005239348c286990b22060c0f1802301f205040b481b703c2089a09ec157027a052e1d3808e827b06f41a09082826f03848ec813702520b1c714817b0afe16148c891a9027a0d7c09a8029074e07541888d5e827b06c4690835a826f199432081290256033c8498e28826b1c2c3868137011d04be0e58225004104b66fa809b039504760949083025901360268ae4806f00dc6604119a00e446208ac23703cd0406889865080f7039c00c8feb001101d608080751afa01ec073836280f735f4080812901ce01ec1df8f9b23b20d7c0018f750031043e77e83c482030efc0dc8d7c81ff03a4073cc431b720bec07f80e711fa291403d80cb025231dc68f8d2881cf039c62182fb025207b2073c0ff126603fc62182fb1b722b5406580e681ff310c17d812901fe08b40598d3e81ff03e42ac91d51af903c633f83230492190415385dd207e066c7c880f1038648242ad40f58506076206dc11101b501de27c807681b7044c3a040d99a0609746d940b980c202e206bd1b301e902e605c8d7c8197046c08c8a868173086c1db40b382320dd2056c63f003619ba051c5fb02cd014e0298554814340fc3a7408f9b8a356484b8dc281170414859404b80962d8a044c27304a6003a03cc00f0a1101de27e800e80bf0bc4194405d850201e40f5805f1562))) (q (q (ReplayFast.packedGroup 6 0x22408c86f10ad63d2a044c02d029d00ee01f804f00fa00ec76387e91d62110c01240878b8e417a041c07d009e18dc3b4836d1d621fac82a8e8d009215ac250911902460112006c00d009901f634f830b00f9003602783110106021c024800d030a0664090803a801b013c2df863706223a343f48eb1010601143f5836d1c6a021c0248089001a07c401f400d809e15cc1578059049200c421f854d08ce072c075800c8113013c1b0836702b200ea043c0450b7e013c31b83111d1a1fa471a8448810716fc027863706223a343f68713094201242f7803480c7078c6be4025a02e00fa00ec049071a013a008c0110c76003c2b740118022007431d82090d66172c0128cb50252018a00ed023002204a4007805d08e6028400e8157012d00763408033005e0046811863b0d661614008801d004238a2008c63b041210dc12a808300222a72041c63b0d66161471440338002190485d903f006608d203ec07d01031284022407d808e0c3c024407b88c641f202bc00f063a005a00fc021011d00660ab807a801f411c03e800f086e07fc0ed808100322dfc5d883672132020c65a801f00ad020e6b7837d01e9020603e800f03b62c5203ec1ff03b6191c35a81e3023603fc1e28d3f0c2a35f202bca8713622c54189808d197d004615f824c801f07fc04981db001e00440a384e7025207fc13b8647086e015c0ce401183fe024c00f864703b6003c340812900c606d408280010021007e323843703fe095412780f3153900660f19098801f007c65a800e801700a400c91d900a2002a03dc05d1af901d66a08d1d0286331a016c02d013d000e001812480e3000c07b406f80060e9a036c00311b501ae00188b880cb000c180405f80062f3202ec003099901660018a30809f000c5ca404d80062cc2024c00313a1011e0018bf6808b000c557403f80062eea01dc00317d500e600188bc806f000c576403580062552018c00316dd00be00182fe8057000c376402383ea005a010c0030605007e7ab8cb50a11006e127831b052d005600184d509a6007c272801b004235f427b84f5002a00ac1e580228057000c00a808f1afa3bf4094812b022e117468d8df3078a33146f68149058a0e2c01180c31356162406c8d03081a00ac81a8a1b0efa06b43f785af1dba017a015c0fb093a390c05d4023851e063a00ac003025235f4018801d020a0052010c003003e35f40018021005613545e1801b09ea000c0118a170052082c1748105177e023c31f803f014900ae00184d300422c6426a8bc3003604a409581170002092c05783111ab61fbc377814f010e00ac0478ff1200a13dc01b402b8006134c0108b190036045c26a8bc30622356c3f786ef029e02344da82d101010086001801b0252135400f8035004200bc50c4021806a00ac26981010fd23bac808810d004100d6001801b0252134c00f801d05e2023c6be80319fe2043a017c25f02a100ae001801b02521354269801f094a054430b80bd0fae3824015903f229a3d9450c402b82a2185c17883111ab6068458a401b8006006c00f80b905b5006e001801f1afa04146208e59076d006601484a7056d005e00180c480270454001c019002623740248129002e000c00980011eaa47841f04003800600ac00d8017007639ea00dc0170006006c015c0651afd006e009813f0ab2004c000867f0145005e07c8003006241aa009c00302de01140018013002e0ffa009c01b005600bc09486b7002609f2017d0231ed63fc412d402b803604a4001802f1e4e08dc01582d1007203e40b481d7070900ae00d919f0251006e0158003005e188433f84dd0c7e033c7d7812902ae02a415e80ad020e139a00bc00302ae00d401d80170e320bf40948d470062348a00bc003006a00ac00b84dd063a0ed200bc03507a6000c0ab863f002e0bf400d8039008e3eb426583d91f1d011e00182fd007218840ab85a70b561a4c7158496802f005c01a403ba3c202c487085ab224219cc01d8046806b000c0b7401380261adc01a404b824641aa023c003008d01260018156808f391c06440458c4219fc0274035846e0e1407c402b80063b4a012c4e71efe1c4200cc00307f5005e001842e8027193c00180bf0006193c12c802f2145000e0018013208e056a009c0030026078c00b80390d6e034411b80df01f2009468240178826004e0738f9b0026005c6be802923ae37e48ff84f70e11005e0018017006a0382009c045002600e40158a690032247a022c013008a011c0098045009227bc08d815f11d5012600181e304b2037406f811b086a3332022c0e700ea27bc08d80948027131c03d8dad0025010e17e8719011d009606e83848033000c03682210091005e044800380de000c021801700321104038804c80330064263807a8033009400b804300de000c00c802b0752012c08d802114d60ba4022404b8c5e01f2012c003004a01bc00b804300b20132012c025009501360b18020809701bc00b8003009609c44ec404b802e058c0014025804a000c01c801700de01aa012c0030072005c021806f00b204ba00bc003002e01bc02e811b018e010c5f28a290542012c06e8055170e131c026822d004901c60999016808746140378003002e010c026802b00d711041888163202e06044f7404380de005c33f86210366461400180750752) (ReplayFast.packedGroup 5 0x82004c00703c6001427a903f0042010c014806f049e01440858131059a010404240058002001400b80ab001608746bf8053016a03a400480770135002600b80ab00160c6c02980b501f2002405b8e5d1baa0c946d94009802e02ac005821d01d2014c05a8708800b005c0558001001600140f180b30012018a005c27d00260a04053815a8013014c05a842501d21c22003cd7f000e041462091d900a6049c08f400780ea35fc030821b023d001626f801509c5000e037801e8003000c003800116e202ac00c400380020024002800304f229a2004c2f10005001e002807f0005001600480018006001430b82f10d161f8c39e87e10d861394274848b0926072c0038305065a0a7c0ab808f1d3e460c6bf8c31013a0474000802e800f00142728fb9000a000c30b82f10d161f8436184e90926072c0088311000d0016002800b000e000c30b82f11a4e3bb2002c00b000a001c001907516fd002e02b800a800f2ef403d8002800b002c006800500062ef417890490fae3b847918b3309a648845588683001e0c1418689d303a612842e78117000e2bbc03991e90b52024402a821701ad003e326800b001a001400182f120921f5c7708f231666134c9108ab10fc61cf4047811b03fa4014003829f15de10b414081a70116006a002c00320ea002c18882f10c2e1a2c3eb8e0900090036011800b800624f45288b9e800700fc005805f0006011c103804502ae3a7c04e8d7e8007003432280030d4e0034005803f0092055c82b804d09b201746bd400b801a193400581cb003a0094055816d008e10f40079112804b011400180470616002c0e5862f0d4a1fa471a8eb102d600fa001c00d1ea6411c001401d801a00947a984d50039009600580590396082c023401da08e1704001400b801a129481f8015047a129431f800a801f1fa47588024801b003c094800c801f00fc0278443001e011c055805f1ece1234018400f8622003408b804f13be1314024821d00e1003600680470c8e007402f80ab001e01141908f450092013416b8e80803b00fc272800d008e2a740258044801b013c31b800d00fa1a943f786c30d9e00c2006c03f001a013c31b811b007600b41b08159010e01240c29055003a0d4a016c11b009e00dc3f48eb122320ea4016801d8ae6013c03e811b040600d4036801c806b12840228251006900de03e9085009d00b6041804f088618dc230846701da03bc296807d0236080c02f800d07d601ac01b842d1a7600f43ae87590dfe00b401c91190efa1fbc82a8e8d009206442b684a102ca1f0c022403980d600e42b9805b030e059402487c3010100b61c58637005a)) (q (ReplayFast.packedGroup 2 0x4a405581171c5e3dcc013806f1b32000403691d300d219d2001c0d3000a105c81f8002800f0014003801503c6002427b84f3001a40fc250802100de040c0058096801b019401586cd012e0184005c0c10a3d0026004800703c600540028079095e002c0218065185207ba005c6410d061284033809702ba) (ReplayFast.packedGroup 0 0x6400380d3051e001c002812b000200847f880328003001c00180d3000a))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok24211 : (runProg 6 (evenMask 217) (s24211,get4 s24211 0) p24211).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit112466.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H1_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1.H2 := by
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
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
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
  have Z154 := (m.upC 3 0 [7, 35] (by decide))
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
  have Z237 := (m.upC 5 0 [4, 13, 37] (by decide))
  have Z243 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z248 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z251 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z275 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z277 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z279 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z280 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z281 := (m.sepC 6 (by decide))
  have Z289 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z290 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z301 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z304 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z323 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z328 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z329 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z332 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z333 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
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
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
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
  have Z446 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z464 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z500 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z506 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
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
  have Z602 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z603 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z612 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z614 := (m.upC 12 0 [14, 4, 44] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z648 := (m.lowC 12 1 [13, 14, 8, 28, 44] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z650 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z658 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z660 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z669 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z674 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z716 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z717 := (m.upC 14 0 [12, 10, 30] (by decide))
  have Z719 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z722 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z726 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
  have Z728 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z729 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z730 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z761 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z805 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z807 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z819 := (m.upC 16 0 [17, 24, 0] (by decide))
  have Z825 := (m.upC 16 0 [18, 24, 0] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z918 := (m.upC 18 0 [19, 16, 22] (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z954 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z956 := (m.upC 18 1 [16, 22, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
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
  have Z1041 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1043 := (m.upC 20 0 [28, 4, 52] (by decide))
  have Z1062 := (m.upC 20 1 [22, 16, 52] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1090 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1093 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1152 := (m.lowC 22 0 [23, 20, 18, 6, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1157 := (m.upC 22 1 [23, 20, 30] (by decide))
  have Z1160 := (m.upC 22 1 [23, 18, 30] (by decide))
  have Z1163 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1164 := (m.upC 22 1 [23, 30, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1178 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1253 := (m.upC 24 0 [28, 16, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1300 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1315 := (m.upC 25 1 [24, 27, 29] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1320 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1327 := (m.upC 25 1 [27, 29, 57] (by decide))
  have Z1330 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1368 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1374 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1377 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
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
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1505 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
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
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1561 := (m.upC 30 0 [31, 22, 14] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1567 := (m.upC 30 0 [28, 22, 14] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1611 := (m.upC 31 0 [30, 27, 23] (by decide))
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1694 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1700 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1718 := (m.upC 33 0 [32, 37, 49] (by decide))
  have Z1720 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1741 := (m.upC 33 1 [32, 35, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1777 := (m.upC 34 0 [32, 38, 50] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1802 := (m.upC 34 1 [32, 38, 42] (by decide))
  have Z1803 := (m.upC 34 1 [32, 38, 50] (by decide))
  have Z1805 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1816 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1827 := (m.upC 35 0 [34, 43, 3] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1833 := (m.upC 35 0 [33, 43, 3] (by decide))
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
  have Z1887 := (m.upC 36 0 [38, 52, 4] (by decide))
  have Z1888 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1891 := (m.upC 36 0 [44, 52, 4] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1907 := (m.upC 36 1 [37, 52, 4] (by decide))
  have Z1909 := (m.upC 36 1 [38, 32, 52] (by decide))
  have Z1913 := (m.upC 36 1 [38, 52, 4] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1964 := (m.upC 37 1 [39, 45, 53] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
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
  have Z1981 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2003 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2008 := (m.upC 38 1 [39, 34, 46] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2012 := (m.upC 38 1 [39, 46, 6] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2018 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2023 := (m.upC 38 1 [46, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2026 := (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2033 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2040 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2046 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2051 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2065 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2100 := (m.upC 40 0 [44, 32, 56] (by decide))
  have Z2102 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2123 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2138 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2140 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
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
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2228 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2234 := (m.upC 42 1 [46, 58, 10] (by decide))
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
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2256 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2258 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2388 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2395 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2396 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2397 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2399 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2400 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2432 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2433 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2435 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2444 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2450 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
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
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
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
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2667 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2668 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2670 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2671 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2674 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2677 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2681 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2683 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2691 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2700 := (m.upC 51 1 [50, 59, 35] (by decide))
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
  have Z2744 := (m.upC 52 1 [54, 36] (by decide))
  have Z2745 := (m.upC 52 1 [54, 20] (by decide))
  have Z2747 := (m.upC 52 1 [48, 36] (by decide))
  have Z2748 := (m.upC 52 1 [48, 20] (by decide))
  have Z2749 := (m.upC 52 1 [60, 36] (by decide))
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
  have Z2809 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2810 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2818 := (m.upC 54 0 [52, 50, 38] (by decide))
  have Z2819 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2820 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2822 := (m.upC 54 0 [52, 38, 22] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2844 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2845 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2846 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2848 := (m.upC 54 1 [52, 38, 22] (by decide))
  have Z2865 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2914 := (m.upC 56 0 [57, 58] (by decide))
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
  have Z2939 := (m.upC 56 1 [60, 48] (by decide))
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2947 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2948 := (m.upC 57 0 [56, 59, 49] (by decide))
  have Z2949 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2950 := (m.upC 57 0 [56, 59, 25] (by decide))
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
  have Z3000 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3001 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3002 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3010 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3013 := (m.upC 58 0 [56, 50, 42] (by decide))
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
  have Z3061 := (m.upC 59 0 [58, 51, 27] (by decide))
  have Z3062 := (m.upC 59 0 [58, 43, 27] (by decide))
  have Z3072 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3086 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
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
  have Z3122 := (m.upC 60 0 [56, 52, 44] (by decide))
  have Z3123 := (m.upC 60 0 [56, 52, 28] (by decide))
  have Z3136 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3142 := (m.upC 60 1 [62, 56, 52] (by decide))
  have Z3149 := (m.upC 60 1 [56, 52, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3203 := (m.upC 61 1 [57, 45, 29] (by decide))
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
  have Z3254 := (m.upC 62 1 [58, 54, 46] (by decide))
  have Z3256 := (m.upC 62 1 [58, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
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
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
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
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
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
  have Z3799 := (m.bitC 51 4 (by decide))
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
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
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
  have Z4122 := (m.poolC true [21, 22] [1] 1 0 (by decide))
  have Z4126 := (m.poolC true [21, 25] [1] 1 0 (by decide))
  have Z4134 := (m.poolC true [21, 28] [1] 1 0 (by decide))
  have Z4150 := (m.poolC true [21, 41] [1] 1 0 (by decide))
  have Z4151 := (m.poolC true [21, 41] [2] 0 0 (by decide))
  have Z4154 := (m.poolC true [21, 42] [1] 1 0 (by decide))
  have Z4158 := (m.poolC true [21, 44] [1] 1 0 (by decide))
  have Z4166 := (m.poolC true [21, 49] [1] 1 0 (by decide))
  have Z4168 := (m.poolC true [21, 49] [2] 0 1 (by decide))
  have Z4170 := (m.poolC true [21, 50] [1] 1 0 (by decide))
  have Z4174 := (m.poolC true [21, 55] [1] 1 0 (by decide))
  have Z4178 := (m.poolC true [21, 59] [1] 1 0 (by decide))
  have Z4182 := (m.poolC true [21, 61] [1] 1 0 (by decide))
  have Z4186 := (m.poolC true [21, 62] [1] 1 0 (by decide))
  have Z4211 := (m.poolC true [22, 38] [2] 0 0 (by decide))
  have Z4221 := (m.poolC true [22, 44] [1] 0 0 (by decide))
  have Z4223 := (m.poolC true [22, 44] [2] 0 0 (by decide))
  have Z4237 := (m.poolC true [22, 55] [1] 0 0 (by decide))
  have Z4238 := (m.poolC true [22, 55] [1] 1 0 (by decide))
  have Z4239 := (m.poolC true [22, 55] [2] 0 0 (by decide))
  have Z4258 := (m.poolC true [25, 28] [1] 1 0 (by decide))
  have Z4266 := (m.poolC true [25, 37] [1] 1 0 (by decide))
  have Z4273 := (m.poolC true [25, 41] [1] 0 0 (by decide))
  have Z4274 := (m.poolC true [25, 41] [1] 1 0 (by decide))
  have Z4275 := (m.poolC true [25, 41] [2] 0 0 (by decide))
  have Z4282 := (m.poolC true [25, 44] [1] 1 0 (by decide))
  have Z4290 := (m.poolC true [25, 49] [1] 1 0 (by decide))
  have Z4294 := (m.poolC true [25, 50] [1] 1 0 (by decide))
  have Z4298 := (m.poolC true [25, 55] [1] 1 0 (by decide))
  have Z4302 := (m.poolC true [25, 59] [1] 1 0 (by decide))
  have Z4306 := (m.poolC true [25, 61] [1] 1 0 (by decide))
  have Z4309 := (m.poolC true [25, 62] [1] 0 0 (by decide))
  have Z4310 := (m.poolC true [25, 62] [1] 1 0 (by decide))
  have Z4311 := (m.poolC true [25, 62] [2] 0 0 (by decide))
  have Z4374 := (m.poolC true [28, 37] [1] 1 0 (by decide))
  have Z4382 := (m.poolC true [28, 41] [1] 1 0 (by decide))
  have Z4398 := (m.poolC true [28, 49] [1] 1 0 (by decide))
  have Z4405 := (m.poolC true [28, 55] [1] 0 0 (by decide))
  have Z4406 := (m.poolC true [28, 55] [1] 1 0 (by decide))
  have Z4410 := (m.poolC true [28, 59] [1] 1 0 (by decide))
  have Z4414 := (m.poolC true [28, 61] [1] 1 0 (by decide))
  have Z4418 := (m.poolC true [28, 62] [1] 1 0 (by decide))
  have Z4490 := (m.poolC true [37, 49] [1] 1 0 (by decide))
  have Z4494 := (m.poolC true [37, 50] [1] 1 0 (by decide))
  have Z4498 := (m.poolC true [37, 55] [1] 1 0 (by decide))
  have Z4510 := (m.poolC true [37, 62] [1] 1 0 (by decide))
  have Z4515 := (m.poolC true [38, 41] [2] 0 0 (by decide))
  have Z4530 := (m.poolC true [38, 49] [1] 1 0 (by decide))
  have Z4538 := (m.poolC true [38, 55] [1] 1 0 (by decide))
  have Z4540 := (m.poolC true [38, 55] [2] 0 1 (by decide))
  have Z4546 := (m.poolC true [38, 61] [1] 1 0 (by decide))
  have Z4551 := (m.poolC true [38, 62] [2] 0 0 (by decide))
  have Z4555 := (m.poolC true [41, 42] [2] 0 0 (by decide))
  have Z4558 := (m.poolC true [41, 44] [1] 1 0 (by decide))
  have Z4566 := (m.poolC true [41, 49] [1] 1 0 (by decide))
  have Z4570 := (m.poolC true [41, 50] [1] 1 0 (by decide))
  have Z4571 := (m.poolC true [41, 50] [2] 0 0 (by decide))
  have Z4574 := (m.poolC true [41, 55] [1] 1 0 (by decide))
  have Z4578 := (m.poolC true [41, 59] [1] 1 0 (by decide))
  have Z4581 := (m.poolC true [41, 61] [1] 0 0 (by decide))
  have Z4582 := (m.poolC true [41, 61] [1] 1 0 (by decide))
  have Z4583 := (m.poolC true [41, 61] [2] 0 0 (by decide))
  have Z4585 := (m.poolC true [41, 62] [1] 0 0 (by decide))
  have Z4586 := (m.poolC true [41, 62] [1] 1 0 (by decide))
  have Z4587 := (m.poolC true [41, 62] [2] 0 0 (by decide))
  have Z4598 := (m.poolC true [42, 49] [1] 1 0 (by decide))
  have Z4600 := (m.poolC true [42, 49] [2] 0 1 (by decide))
  have Z4604 := (m.poolC true [42, 50] [2] 0 1 (by decide))
  have Z4608 := (m.poolC true [42, 55] [2] 0 1 (by decide))
  have Z4612 := (m.poolC true [42, 59] [2] 0 1 (by decide))
  have Z4614 := (m.poolC true [42, 61] [1] 1 0 (by decide))
  have Z4619 := (m.poolC true [42, 62] [2] 0 0 (by decide))
  have Z4624 := (m.poolC true [44, 47] [2] 0 1 (by decide))
  have Z4626 := (m.poolC true [44, 49] [1] 1 0 (by decide))
  have Z4628 := (m.poolC true [44, 49] [2] 0 1 (by decide))
  have Z4638 := (m.poolC true [44, 59] [1] 1 0 (by decide))
  have Z4641 := (m.poolC true [44, 61] [1] 0 0 (by decide))
  have Z4642 := (m.poolC true [44, 61] [1] 1 0 (by decide))
  have Z4643 := (m.poolC true [44, 61] [2] 0 0 (by decide))
  have Z4646 := (m.poolC true [44, 62] [1] 1 0 (by decide))
  have Z4647 := (m.poolC true [44, 62] [2] 0 0 (by decide))
  have Z4672 := (m.poolC true [47, 62] [2] 0 1 (by decide))
  have Z4674 := (m.poolC true [49, 50] [1] 1 0 (by decide))
  have Z4676 := (m.poolC true [49, 50] [2] 0 1 (by decide))
  have Z4678 := (m.poolC true [49, 55] [1] 1 0 (by decide))
  have Z4679 := (m.poolC true [49, 55] [2] 0 0 (by decide))
  have Z4680 := (m.poolC true [49, 55] [2] 0 1 (by decide))
  have Z4682 := (m.poolC true [49, 59] [1] 1 0 (by decide))
  have Z4686 := (m.poolC true [49, 61] [1] 1 0 (by decide))
  have Z4689 := (m.poolC true [49, 62] [1] 0 0 (by decide))
  have Z4690 := (m.poolC true [49, 62] [1] 1 0 (by decide))
  have Z4691 := (m.poolC true [49, 62] [2] 0 0 (by decide))
  have Z4694 := (m.poolC true [50, 55] [1] 1 0 (by decide))
  have Z4696 := (m.poolC true [50, 55] [2] 0 1 (by decide))
  have Z4698 := (m.poolC true [50, 59] [1] 1 0 (by decide))
  have Z4702 := (m.poolC true [50, 61] [1] 1 0 (by decide))
  have Z4706 := (m.poolC true [50, 62] [1] 1 0 (by decide))
  have Z4707 := (m.poolC true [50, 62] [2] 0 0 (by decide))
  have Z4708 := (m.poolC true [50, 62] [2] 0 1 (by decide))
  have Z4713 := (m.poolC true [55, 61] [1] 0 0 (by decide))
  have Z4714 := (m.poolC true [55, 61] [1] 1 0 (by decide))
  have Z4715 := (m.poolC true [55, 61] [2] 0 0 (by decide))
  have Z4719 := (m.poolC true [55, 62] [2] 0 0 (by decide))
  have Z4722 := (m.poolC true [59, 61] [1] 1 0 (by decide))
  have Z4726 := (m.poolC true [59, 62] [1] 1 0 (by decide))
  have Z4729 := (m.poolC true [61, 62] [1] 0 0 (by decide))
  have Z4730 := (m.poolC true [61, 62] [1] 1 0 (by decide))
  have Z4731 := (m.poolC true [61, 62] [2] 0 0 (by decide))
  have Z5057 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [21, 22, 44] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [21, 22, 49] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [21, 22, 59] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [21, 28, 50] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [21, 38, 59] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [21, 42, 49] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [21, 44, 49] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [21, 44, 61] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [21, 49, 50] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [21, 49, 61] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [21, 50, 55] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [21, 50, 61] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [22, 25, 37] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [22, 25, 41] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [22, 25, 44] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [22, 25, 55] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [22, 25, 59] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [22, 28, 41] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [22, 28, 44] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [22, 28, 47] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [22, 28, 50] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [22, 28, 55] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [22, 37, 38] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [22, 37, 41] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [22, 37, 44] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [22, 37, 55] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [22, 37, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [22, 38, 41] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [22, 38, 42] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [22, 38, 44] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [22, 38, 49] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [22, 38, 55] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [22, 38, 62] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [22, 41, 42] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [22, 41, 44] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [22, 41, 49] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [22, 41, 50] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [22, 41, 59] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [22, 41, 62] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [22, 42, 44] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [22, 42, 59] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [22, 42, 61] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [22, 42, 62] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [22, 44, 47] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [22, 44, 49] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [22, 44, 50] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [22, 44, 55] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [22, 44, 59] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [22, 44, 61] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [22, 44, 62] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [22, 49, 55] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [22, 49, 59] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [22, 49, 61] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [22, 49, 62] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [22, 50, 55] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [22, 50, 61] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [22, 50, 62] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [25, 37, 38] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [25, 38, 59] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 38, 61] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [25, 38, 62] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 61] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [25, 44, 49] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 61] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [25, 47, 50] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [25, 49, 55] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [25, 50, 55] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [25, 59, 61] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [28, 37, 38] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [28, 37, 50] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [28, 38, 41] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [28, 38, 42] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [28, 38, 44] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [28, 38, 47] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [28, 38, 49] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [28, 38, 50] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 38, 55] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [28, 38, 59] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 38, 61] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [28, 38, 62] [] 0 0 (by decide))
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
  have Z5554 := (m.poolC true [28, 42, 50] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [28, 42, 55] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 61] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [28, 44, 49] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [28, 44, 50] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 61] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [28, 47, 50] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [28, 49, 50] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [28, 49, 55] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 61] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [28, 50, 55] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 61] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [28, 50, 62] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 61, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [37, 38, 41] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [37, 41, 50] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [37, 42, 44] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [37, 42, 61] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [37, 44, 49] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [37, 44, 61] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [37, 47, 50] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [37, 49, 62] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [37, 50, 55] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [37, 50, 62] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [38, 41, 42] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [38, 41, 44] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [38, 41, 47] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [38, 41, 59] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [38, 41, 61] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [38, 41, 62] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [38, 42, 44] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [38, 42, 49] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [38, 42, 50] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [38, 42, 55] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [38, 44, 47] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [38, 44, 50] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [38, 44, 55] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [38, 44, 59] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [38, 44, 61] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [38, 44, 62] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [38, 49, 50] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [38, 49, 55] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [38, 49, 59] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [38, 49, 61] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [38, 50, 59] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [38, 50, 61] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [38, 50, 62] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [38, 55, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [38, 59, 61] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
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
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [41, 49, 50] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [41, 49, 55] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 61] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [41, 49, 62] [] 0 0 (by decide))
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
  have Z5789 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [42, 44, 50] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 61] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [42, 49, 55] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [42, 50, 62] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 59, 61] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 61] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [44, 49, 50] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [44, 49, 55] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 61] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [44, 50, 55] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [44, 50, 59] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 61] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 55, 61] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [44, 59, 61] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 61, 62] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 61] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 55, 61] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 55, 62] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 59, 61] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 61, 62] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 55, 61] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [50, 55, 62] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 59, 61] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 61, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5970 := (m.poolC false [5, 15] [48] 1 0 (by decide))
  have Z6018 := (m.poolC false [5, 46] [48] 1 0 (by decide))
  have Z6026 := (m.poolC false [5, 63] [48] 1 0 (by decide))
  have Z6042 := (m.poolC false [6, 15] [48] 1 0 (by decide))
  have Z6090 := (m.poolC false [6, 46] [48] 1 0 (by decide))
  have Z6098 := (m.poolC false [6, 63] [48] 1 0 (by decide))
  have Z6110 := (m.poolC false [9, 15] [48] 1 0 (by decide))
  have Z6158 := (m.poolC false [9, 46] [48] 1 0 (by decide))
  have Z6166 := (m.poolC false [9, 63] [48] 1 0 (by decide))
  have Z6174 := (m.poolC false [10, 15] [48] 1 0 (by decide))
  have Z6222 := (m.poolC false [10, 46] [48] 1 0 (by decide))
  have Z6226 := (m.poolC false [10, 51] [48] 1 0 (by decide))
  have Z6230 := (m.poolC false [10, 63] [48] 1 0 (by decide))
  have Z6234 := (m.poolC false [12, 15] [48] 1 0 (by decide))
  have Z6282 := (m.poolC false [12, 46] [48] 1 0 (by decide))
  have Z6302 := (m.poolC false [15, 23] [48] 1 0 (by decide))
  have Z6306 := (m.poolC false [15, 27] [48] 1 0 (by decide))
  have Z6310 := (m.poolC false [15, 29] [48] 1 0 (by decide))
  have Z6314 := (m.poolC false [15, 30] [48] 1 0 (by decide))
  have Z6322 := (m.poolC false [15, 34] [48] 1 0 (by decide))
  have Z6326 := (m.poolC false [15, 39] [48] 1 0 (by decide))
  have Z6330 := (m.poolC false [15, 43] [48] 1 0 (by decide))
  have Z6334 := (m.poolC false [15, 45] [48] 1 0 (by decide))
  have Z6336 := (m.poolC false [15, 45] [60] 0 1 (by decide))
  have Z6338 := (m.poolC false [15, 46] [48] 1 0 (by decide))
  have Z6342 := (m.poolC false [15, 51] [48] 1 0 (by decide))
  have Z6346 := (m.poolC false [15, 63] [48] 1 0 (by decide))
  have Z6348 := (m.poolC false [15, 63] [60] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [48] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 51] [48] 1 0 (by decide))
  have Z6398 := (m.poolC false [17, 63] [48] 1 0 (by decide))
  have Z6402 := (m.poolC false [18, 23] [48] 1 0 (by decide))
  have Z6418 := (m.poolC false [18, 33] [48] 1 0 (by decide))
  have Z6442 := (m.poolC false [18, 51] [48] 1 0 (by decide))
  have Z6446 := (m.poolC false [18, 63] [48] 1 0 (by decide))
  have Z6486 := (m.poolC false [23, 51] [48] 1 0 (by decide))
  have Z6489 := (m.poolC false [23, 63] [48] 0 0 (by decide))
  have Z6490 := (m.poolC false [23, 63] [48] 1 0 (by decide))
  have Z6530 := (m.poolC false [27, 63] [48] 1 0 (by decide))
  have Z6626 := (m.poolC false [33, 63] [48] 1 0 (by decide))
  have Z6642 := (m.poolC false [34, 46] [48] 1 0 (by decide))
  have Z6646 := (m.poolC false [34, 51] [48] 1 0 (by decide))
  have Z6650 := (m.poolC false [34, 63] [48] 1 0 (by decide))
  have Z6654 := (m.poolC false [39, 43] [48] 1 0 (by decide))
  have Z6662 := (m.poolC false [39, 46] [48] 1 0 (by decide))
  have Z6670 := (m.poolC false [39, 63] [48] 1 0 (by decide))
  have Z6678 := (m.poolC false [43, 46] [48] 1 0 (by decide))
  have Z6682 := (m.poolC false [43, 51] [48] 1 0 (by decide))
  have Z6686 := (m.poolC false [43, 63] [48] 1 0 (by decide))
  have Z6690 := (m.poolC false [45, 46] [48] 1 0 (by decide))
  have Z6698 := (m.poolC false [45, 63] [48] 1 0 (by decide))
  have Z6702 := (m.poolC false [46, 51] [48] 1 0 (by decide))
  have Z6706 := (m.poolC false [46, 63] [48] 1 0 (by decide))
  have Z6708 := (m.poolC false [46, 63] [60] 0 1 (by decide))
  have Z6710 := (m.poolC false [51, 63] [48] 1 0 (by decide))
  have Z6727 := (m.poolC false [5, 6, 45] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [5, 9, 45] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [5, 9, 63] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [5, 10, 63] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [5, 12, 15] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [5, 12, 45] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [5, 12, 63] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [5, 15, 29] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [5, 15, 45] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [5, 15, 46] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [5, 17, 46] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [5, 23, 46] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [5, 29, 30] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [5, 29, 46] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [5, 29, 63] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [5, 33, 46] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [5, 34, 63] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [5, 43, 45] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [5, 43, 63] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [5, 45, 46] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [5, 45, 63] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [5, 46, 63] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [6, 9, 23] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [6, 10, 15] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [6, 10, 63] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [6, 12, 15] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [6, 12, 63] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [6, 15, 29] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [6, 15, 30] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [6, 15, 46] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [6, 30, 45] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [6, 30, 63] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [6, 33, 63] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [6, 45, 63] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [6, 46, 63] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [6, 51, 63] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [9, 12, 15] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [9, 12, 46] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 29] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 45] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 15, 46] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [9, 17, 63] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [9, 18, 63] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [9, 23, 30] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 23, 45] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [9, 23, 46] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 27, 45] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 27, 63] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 29, 63] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [9, 30, 46] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 30, 63] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [9, 33, 63] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 45, 63] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 46, 63] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 51, 63] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [10, 12, 15] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [10, 12, 63] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 29] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [10, 15, 30] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [10, 15, 46] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [10, 15, 63] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [10, 30, 63] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [10, 33, 63] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [10, 39, 63] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [10, 45, 63] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [10, 46, 63] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [12, 15, 18] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 23] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 29] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 45] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [12, 15, 46] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [12, 15, 63] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [12, 23, 46] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [12, 23, 63] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 29, 45] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [12, 30, 39] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [12, 30, 63] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [12, 33, 63] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [12, 39, 63] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [12, 43, 63] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [12, 45, 63] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [12, 46, 63] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [12, 51, 63] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 23, 29] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [15, 23, 45] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [15, 23, 46] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [15, 23, 63] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 27, 45] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 27, 63] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 29, 30] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 29, 45] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 29, 46] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 29, 63] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [15, 30, 34] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 30, 43] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 45] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 30, 46] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [15, 30, 63] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 33, 45] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [15, 33, 63] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 34, 45] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [15, 34, 63] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 39, 45] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 43, 45] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [15, 43, 46] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 43, 63] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 45, 46] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 45, 63] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [15, 46, 63] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 51, 63] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 23, 46] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 29, 30] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 29, 46] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 29, 63] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [17, 46, 63] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 46, 63] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 29, 30] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 29, 45] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [23, 29, 46] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 29, 63] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 30, 63] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 43, 63] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [23, 45, 51] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 45, 63] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 46, 63] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [27, 29, 45] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [27, 33, 63] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [27, 43, 63] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [27, 45, 63] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [27, 46, 63] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [29, 30, 33] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [29, 30, 45] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [29, 30, 51] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [29, 30, 63] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [29, 39, 63] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [29, 45, 63] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [29, 46, 63] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [29, 51, 63] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [30, 33, 46] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [30, 33, 63] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [30, 34, 63] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [30, 39, 63] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [30, 43, 46] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [30, 45, 46] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [30, 45, 63] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [30, 46, 63] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [30, 51, 63] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [33, 43, 63] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [33, 45, 63] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [33, 46, 63] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [34, 43, 63] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [34, 46, 63] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [39, 43, 63] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [39, 45, 63] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [39, 46, 63] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [43, 45, 63] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [43, 46, 63] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [43, 51, 63] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [45, 46, 63] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [45, 51, 63] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [46, 51, 63] [] 0 0 (by decide))
  intro h14 h15 h32 h46 h47 h64 h78 h79 h86 h91 h96 h106 h109 h120 h128
  have u14 := posOk (f:=f) (i:=14) ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mpr h14)
  have u15 := posOk (f:=f) (i:=15) ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mpr h15)
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u47 := negOk (f:=f) (i:=47) (fun eq => h47 ((cell (p:=z) (x:=46) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u86 := negOk (f:=f) (i:=86) (fun eq => h86 ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mp eq))
  have u91 := posOk (f:=f) (i:=91) ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mpr h91)
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u109 := negOk (f:=f) (i:=109) (fun eq => h109 ((cell (p:=z) (x:=44) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u4 := Z141
  have u68 := Z142
  have u16 := (R u32 (R u15 (R u14 Z761 14) 15) 32)
  have u27 := (R u91 Z1341 91)
  have u53 := Z2719
  have u117 := Z2720
  have u57 := Z2912
  have u121 := Z2913
  have good : Claims4 f s24211 := ⟨⟨⟨⟨⟨⟨(R u1 Z9 1),(R Z4166 u86 86),(R u1 Z9 1),(R u1 Z9 1)⟩,⟨Z1154,(R Z5376 u106 106),Z1154,Z1154⟩,⟨Z2018,(R Z6042 u16 16),Z2018,Z2018⟩,(R u121 Z2940 121)⟩,⟨⟨(R Z277 u86 86),Z4619,(R Z277 u86 86),(R Z277 u86 86)⟩,⟨Z1340,(R Z5559 u109 109),Z1340,Z1340⟩,⟨Z2237,(R (R Z6790 u16 16) u47 47),Z2237,Z2237⟩,(R u121 (R u117 Z3142 117) 121)⟩,⟨⟨(R u4 Z566 4),(R Z5114 u86 86),(R u4 Z566 4),(R u4 Z566 4)⟩,⟨(R (R (R Z1550 u78 78) u86 86) u96 96),(R Z5715 u106 106),(R (R (R Z1550 u78 78) u86 86) u96 96),(R (R (R Z1550 u78 78) u86 86) u96 96)⟩,⟨(R Z2501 u128 128),(R (R Z7162 u64 64) u128 128),(R Z2501 u128 128),(R Z2501 u128 128)⟩,Z3505⟩,⟨⟨(R Z915 u86 86),(R Z5258 u106 106),(R Z915 u86 86),(R Z915 u86 86)⟩,⟨(R u4 Z1822 4),(R Z5793 u109 109),(R u4 Z1822 4),(R u4 Z1822 4)⟩,⟨(R u117 Z2742 117),(R (R (R Z7488 u16 16) u64 64) u128 128),(R u117 Z2742 117),(R u117 Z2742 117)⟩,Z3756⟩⟩,⟨⟨⟨(R u4 (R u1 Z38 1) 4),(R Z4274 u106 106),(R u4 (R u1 Z38 1) 4),(R u4 (R u1 Z38 1) 4)⟩,⟨(R u32 Z1184 32),Z5401,(R u32 Z1184 32),(R u32 Z1184 32)⟩,⟨Z2051,(R Z6322 u16 16),Z2051,Z2051⟩,(R u121 Z2973 121)⟩,⟨⟨(R u4 Z346 4),Z4682,(R u4 Z346 4),(R u4 Z346 4)⟩,⟨(R u32 Z1407 32),Z5575,(R u32 Z1407 32),(R u32 Z1407 32)⟩,⟨Z2267,(R (R Z6877 u64 64) u128 128),Z2267,Z2267⟩,(R (R Z3232 u47 47) u64 64)⟩,⟨⟨(R u15 Z614 15),(R (R Z5154 u86 86) u106 106),(R u15 Z614 15),(R u15 Z614 15)⟩,⟨(R u91 Z1597 91),Z5738,(R u91 Z1597 91),(R u91 Z1597 91)⟩,⟨Z2599,(R Z7295 u16 16),Z2599,Z2599⟩,Z3566⟩,⟨⟨(R u4 Z978 4),(R Z5277 u109 109),(R u4 Z978 4),(R u4 Z978 4)⟩,⟨(R u68 Z1863 68),(R Z5820 u109 109),(R u68 Z1863 68),(R u68 Z1863 68)⟩,⟨(R u53 Z2761 53),(R (R Z7666 u64 64) u128 128),(R u53 Z2761 53),(R u53 Z2761 53)⟩,Z3789⟩⟩,⟨⟨⟨(R u68 Z160 68),Z4410,(R u68 Z160 68),(R u68 Z160 68)⟩,⟨(R u57 Z1242 57),Z5525,(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨(R u57 Z2089 57),Z6486,(R u57 Z2089 57),(R u57 Z2089 57)⟩,(R u121 (R u91 Z3029 91) 121)⟩,⟨⟨(R u65 Z415 65),Z4722,(R u65 Z415 65),(R u65 Z415 65)⟩,⟨Z1481,(R Z5667 u106 106),Z1481,Z1481⟩,⟨(R (R Z2319 u46 46) u47 47),(R (R Z7008 u64 64) u128 128),(R (R Z2319 u46 46) u47 47),(R (R Z2319 u46 46) u47 47)⟩,Z3333⟩,⟨⟨(R (R (R u14 Z678 14) u16 16) u46 46),(R Z5176 u86 86),(R (R (R u14 Z678 14) u16 16) u46 46),(R (R (R u14 Z678 14) u16 16) u46 46)⟩,⟨Z1706,(R Z5760 u106 106),Z1706,Z1706⟩,⟨Z2667,(R (R (R Z7396 u47 47) u64 64) u128 128),Z2667,Z2667⟩,Z3633⟩,⟨⟨(R u68 Z1015 68),(R Z5299 u120 120),(R u68 Z1015 68),(R u68 Z1015 68)⟩,⟨Z1925,(R Z5836 u109 109),Z1925,Z1925⟩,⟨(R u53 Z2821 53),(R (R Z7758 u64 64) u128 128),(R u53 Z2821 53),(R u53 Z2821 53)⟩,Z3840⟩⟩,⟨⟨⟨(R u65 Z202 65),(R Z4570 u106 106),(R u65 Z202 65),(R u65 Z202 65)⟩,⟨Z1311,(R (R Z5543 u106 106) u109 109),Z1311,Z1311⟩,⟨(R Z2210 u47 47),(R Z6702 u47 47),(R Z2210 u47 47),(R Z2210 u47 47)⟩,Z3087⟩,⟨⟨(R Z487 u78 78),(R Z5076 u86 86),(R Z487 u78 78),(R Z487 u78 78)⟩,⟨(R u14 Z1508 14),Z5691,(R u14 Z1508 14),(R u14 Z1508 14)⟩,⟨(R Z2452 u79 79),(R (R Z7094 u64 64) u128 128),(R Z2452 u79 79),(R Z2452 u79 79)⟩,Z3452⟩,⟨⟨(R u1 Z817 1),(R Z5200 u109 109),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨Z1765,(R Z5777 u106 106),Z1765,Z1765⟩,⟨(R Z2718 u120 120),(R (R Z7457 u16 16) u46 46),(R Z2718 u120 120),(R Z2718 u120 120)⟩,Z3710⟩,⟨⟨Z1087,(R Z5336 u120 120),Z1087,Z1087⟩,⟨Z1972,(R Z5859 u120 120),Z1972,Z1972⟩,⟨(R u57 Z2918 57),(R (R (R Z7816 u47 47) u64 64) u128 128),(R u57 Z2918 57),(R u57 Z2918 57)⟩,Z3878⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R Z4178 u86 86),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z1160,(R Z5386 u120 120),Z1160,Z1160⟩,⟨Z2026,(R Z6158 u47 47),Z2026,Z2026⟩,(R u121 Z2945 121)⟩,⟨⟨(R u15 Z289 15),(R Z4638 u109 109),(R u15 Z289 15),(R u15 Z289 15)⟩,⟨(R u91 Z1373 91),(R Z5563 u109 109),(R u91 Z1373 91),(R u91 Z1373 91)⟩,⟨Z2241,(R Z6825 u46 46),Z2241,Z2241⟩,(R Z3180 u64 64)⟩,⟨⟨(R u68 Z581 68),(R Z5132 u86 86),(R u68 Z581 68),(R u68 Z581 68)⟩,⟨(R u32 (R u15 Z1556 15) 32),Z5719,(R u32 (R u15 Z1556 15) 32),(R u32 (R u15 Z1556 15) 32)⟩,⟨(R Z2506 u128 128),(R Z7173 u16 16),(R Z2506 u128 128),(R Z2506 u128 128)⟩,Z3533⟩,⟨⟨Z924,(R Z5264 u120 120),Z924,Z924⟩,⟨(R u4 Z1833 4),Z5799,(R u4 Z1833 4),(R u4 Z1833 4)⟩,⟨(R u117 Z2748 117),Z7522,(R u117 Z2748 117),(R u117 Z2748 117)⟩,Z3761⟩⟩,⟨⟨⟨(R u68 (R u65 Z64 65) 68),Z4294,(R u68 (R u65 Z64 65) 68),(R u68 (R u65 Z64 65) 68)⟩,⟨(R u32 Z1191 32),Z5407,(R u32 Z1191 32),(R u32 Z1191 32)⟩,⟨Z2056,(R (R Z6336 u16 16) u46 46),Z2056,Z2056⟩,(R u121 Z2979 121)⟩,⟨⟨(R u68 Z365 68),Z4691,(R u68 Z365 68),(R u68 Z365 68)⟩,⟨(R u91 Z1430 91),Z5579,(R u91 Z1430 91),(R u91 Z1430 91)⟩,⟨Z2276,(R (R Z6883 u64 64) u128 128),Z2276,Z2276⟩,(R Z3237 u47 47)⟩,⟨⟨(R (R (R Z648 u78 78) u79 79) u109 109),(R Z5159 u86 86),(R (R (R Z648 u78 78) u79 79) u109 109),(R (R (R Z648 u78 78) u79 79) u109 109)⟩,⟨(R u32 (R Z1627 u16 16) 32),Z5744,(R u32 (R Z1627 u16 16) 32),(R u32 (R Z1627 u16 16) 32)⟩,⟨Z2610,(R (R Z7303 u16 16) u46 46),Z2610,Z2610⟩,Z3591⟩,⟨⟨(R u4 Z986 4),Z5284,(R u4 Z986 4),(R u4 Z986 4)⟩,⟨(R u53 Z1879 53),(R (R Z5824 u109 109) u120 120),(R u53 Z1879 53),(R u53 Z1879 53)⟩,⟨(R u117 Z2785 117),(R (R (R Z7686 u47 47) u64 64) u128 128),(R u117 Z2785 117),(R u117 Z2785 117)⟩,Z3806⟩⟩,⟨⟨⟨(R u68 Z164 68),Z4494,(R u68 Z164 68),(R u68 Z164 68)⟩,⟨(R u121 (R u91 Z1265 91) 121),Z5531,(R u121 (R u91 Z1265 91) 121),(R u121 (R u91 Z1265 91) 121)⟩,⟨(R u121 Z2123 121),(R (R Z6626 u64 64) u128 128),(R u121 Z2123 121),(R u121 Z2123 121)⟩,(R u121 Z3039 121)⟩,⟨⟨(R u65 Z424 65),Z4731,(R u65 Z424 65),(R u65 Z424 65)⟩,⟨Z1496,(R Z5671 u106 106),Z1496,Z1496⟩,⟨(R (R Z2395 u106 106) u109 109),(R (R Z7036 u64 64) u128 128),(R (R Z2395 u106 106) u109 109),(R (R Z2395 u106 106) u109 109)⟩,Z3351⟩,⟨⟨(R u15 Z722 15),(R Z5180 u86 86),(R u15 Z722 15),(R u15 Z722 15)⟩,⟨Z1724,(R (R (R Z5764 u106 106) u109 109) u120 120),Z1724,Z1724⟩,⟨Z2674,(R (R Z7430 u16 16) u46 46),Z2674,Z2674⟩,Z3644⟩,⟨⟨(R u53 Z1032 53),(R Z5303 u120 120),(R u53 Z1032 53),(R u53 Z1032 53)⟩,⟨(R Z1948 u46 46),Z5844,(R Z1948 u46 46),(R Z1948 u46 46)⟩,⟨(R u117 Z2845 117),(R Z7773 u47 47),(R u117 Z2845 117),(R u117 Z2845 117)⟩,Z3859⟩⟩,⟨⟨⟨(R u65 Z212 65),(R Z4581 u106 106),(R u65 Z212 65),(R u65 Z212 65)⟩,⟨Z1319,(R (R Z5547 u106 106) u120 120),Z1319,Z1319⟩,⟨Z2216,(R Z6727 u46 46),Z2216,Z2216⟩,Z3098⟩,⟨⟨(R (R Z492 u78 78) u106 106),(R Z5082 u86 86),(R (R Z492 u78 78) u106 106),(R (R Z492 u78 78) u106 106)⟩,⟨(R u32 (R u14 Z1512 14) 32),Z5701,(R u32 (R u14 Z1512 14) 32),(R u32 (R u14 Z1512 14) 32)⟩,⟨(R (R (R (R Z2477 u16 16) u46 46) u47 47) u64 64),Z7109,(R (R (R (R Z2477 u16 16) u46 46) u47 47) u64 64),(R (R (R (R Z2477 u16 16) u46 46) u47 47) u64 64)⟩,Z3458⟩,⟨⟨(R u65 Z845 65),(R Z5225 u106 106),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨Z1787,(R Z5781 u106 106),Z1787,Z1787⟩,⟨(R u53 Z2726 53),(R (R (R Z7467 u16 16) u64 64) u128 128),(R u53 Z2726 53),(R u53 Z2726 53)⟩,Z3718⟩,⟨⟨Z1097,(R Z5353 u106 106),Z1097,Z1097⟩,⟨Z1976,(R Z5863 u120 120),Z1976,Z1976⟩,⟨(R u57 Z2926 57),(R (R (R Z7831 u47 47) u64 64) u128 128),(R u57 Z2926 57),(R u57 Z2926 57)⟩,Z3882⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),(R Z4221 u109 109),(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z1169,(R Z5391 u109 109),Z1169,Z1169⟩,⟨Z2030,Z6226,Z2030,Z2030⟩,(R u57 Z2949 57)⟩,⟨⟨Z323,(R Z4646 u109 109),Z323,Z323⟩,⟨(R u91 Z1379 91),Z5567,(R u91 Z1379 91),(R u91 Z1379 91)⟩,⟨Z2248,(R Z6844 u46 46),Z2248,Z2248⟩,Z3203⟩,⟨⟨(R u68 Z589 68),(R Z5141 u86 86),(R u68 Z589 68),(R u68 Z589 68)⟩,⟨(R u32 (R u15 Z1563 15) 32),(R Z5725 u109 109),(R u32 (R u15 Z1563 15) 32),(R u32 (R u15 Z1563 15) 32)⟩,⟨(R u121 (R u117 Z2544 117) 121),(R (R Z7199 u16 16) u47 47),(R u121 (R u117 Z2544 117) 121),(R u121 (R u117 Z2544 117) 121)⟩,Z3539⟩,⟨⟨(R Z943 u27 27),(R (R Z5269 u106 106) u109 109),(R Z943 u27 27),(R Z943 u27 27)⟩,⟨(R u68 Z1848 68),Z5810,(R u68 Z1848 68),(R u68 Z1848 68)⟩,⟨Z2753,(R (R (R Z7565 u47 47) u64 64) u128 128),Z2753,Z2753⟩,Z3776⟩⟩,⟨⟨⟨(R u4 (R u1 Z91 1) 4),Z4309,(R u4 (R u1 Z91 1) 4),(R u4 (R u1 Z91 1) 4)⟩,⟨(R u32 Z1202 32),(R Z5413 u120 120),(R u32 Z1202 32),(R u32 Z1202 32)⟩,⟨Z2065,(R (R (R Z6348 u16 16) u64 64) u128 128),Z2065,Z2065⟩,(R u57 Z3001 57)⟩,⟨⟨(R u68 Z372 68),Z4702,(R u68 Z372 68),(R u68 Z372 68)⟩,⟨Z1470,(R Z5583 u120 120),Z1470,Z1470⟩,⟨(R Z2289 u106 106),(R Z6917 u16 16),(R Z2289 u106 106),(R Z2289 u106 106)⟩,(R Z3258 u128 128)⟩,⟨⟨(R u14 Z657 14),(R (R Z5166 u86 86) u109 109),(R u14 Z657 14),(R u14 Z657 14)⟩,⟨(R (R u32 (R Z1631 u16 16) 32) u64 64),(R Z5748 u120 120),(R (R u32 (R Z1631 u16 16) 32) u64 64),(R (R u32 (R Z1631 u16 16) 32) u64 64)⟩,⟨Z2634,(R (R Z7342 u64 64) u128 128),Z2634,Z2634⟩,Z3596⟩,⟨⟨(R u68 Z999 68),(R (R Z5288 u109 109) u120 120),(R u68 Z999 68),(R u68 Z999 68)⟩,⟨(R u53 Z1891 53),(R (R Z5828 u109 109) u120 120),(R u53 Z1891 53),(R u53 Z1891 53)⟩,⟨(R u53 Z2807 53),(R (R Z7726 u64 64) u128 128),(R u53 Z2807 53),(R u53 Z2807 53)⟩,Z3827⟩⟩,⟨⟨⟨(R u68 Z168 68),Z4530,(R u68 Z168 68),(R u68 Z168 68)⟩,⟨(R u121 (R u91 Z1276 91) 121),Z5535,(R u121 (R u91 Z1276 91) 121),(R u121 (R u91 Z1276 91) 121)⟩,⟨Z2140,Z6654,Z2140,Z2140⟩,Z3061⟩,⟨⟨(R u65 Z431 65),(R (R Z5065 u86 86) u109 109),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨Z1500,(R Z5680 u109 109),Z1500,Z1500⟩,⟨(R (R Z2400 u78 78) u106 106),(R Z7070 u16 16),(R (R Z2400 u78 78) u106 106),(R (R Z2400 u78 78) u106 106)⟩,Z3357⟩,⟨⟨(R (R (R u15 Z730 15) u16 16) u47 47),(R Z5185 u86 86),(R (R (R u15 Z730 15) u16 16) u47 47),(R (R (R u15 Z730 15) u16 16) u47 47)⟩,⟨Z1735,(R Z5769 u106 106),Z1735,Z1735⟩,⟨Z2691,(R (R (R Z7443 u16 16) u64 64) u128 128),Z2691,Z2691⟩,Z3675⟩,⟨⟨(R u117 Z1062 117),(R Z5308 u120 120),(R u117 Z1062 117),(R u117 Z1062 117)⟩,⟨Z1959,Z5850,Z1959,Z1959⟩,⟨Z2865,(R Z7788 u47 47),Z2865,Z2865⟩,Z3863⟩⟩,⟨⟨⟨(R u65 Z219 65),(R Z4586 u106 106),(R u65 Z219 65),(R u65 Z219 65)⟩,⟨Z1327,(R Z5551 u109 109),Z1327,Z1327⟩,⟨Z2221,(R (R Z6747 u64 64) u128 128),Z2221,Z2221⟩,Z3102⟩,⟨⟨(R Z517 u27 27),(R Z5087 u86 86),(R Z517 u27 27),(R Z517 u27 27)⟩,⟨(R u32 (R u14 Z1516 14) 32),Z5705,(R u32 (R u14 Z1516 14) 32),(R u32 (R u14 Z1516 14) 32)⟩,⟨Z2484,(R Z7124 u46 46),Z2484,Z2484⟩,Z3467⟩,⟨⟨Z873,(R Z5231 u120 120),Z873,Z873⟩,⟨Z1802,(R (R Z5785 u106 106) u120 120),Z1802,Z1802⟩,⟨(R u53 Z2732 53),(R (R Z7475 u16 16) u46 46),(R u53 Z2732 53),(R u53 Z2732 53)⟩,Z3726⟩,⟨⟨Z1102,Z5360,Z1102,Z1102⟩,⟨(R Z1998 u47 47),Z5868,(R Z1998 u47 47),(R Z1998 u47 47)⟩,⟨(R u121 Z2930 121),(R (R Z7842 u64 64) u128 128),(R u121 Z2930 121),(R u121 Z2930 121)⟩,Z3886⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),(R Z4239 u120 120),(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z1178,(R Z5396 u109 109),Z1178,Z1178⟩,⟨Z2044,(R Z6302 u16 16),Z2044,Z2044⟩,(R u57 Z2953 57)⟩,⟨⟨(R Z333 u79 79),Z4676,(R Z333 u79 79),(R Z333 u79 79)⟩,⟨(R u91 Z1391 91),Z5571,(R u91 Z1391 91),(R u91 Z1391 91)⟩,⟨Z2259,(R (R Z6862 u64 64) u128 128),Z2259,Z2259⟩,(R Z3207 u128 128)⟩,⟨⟨(R u15 (R u14 Z602 14) 15),(R (R (R Z5149 u86 86) u106 106) u109 109),(R u15 (R u14 Z602 14) 15),(R u15 (R u14 Z602 14) 15)⟩,⟨(R u15 Z1573 15),(R Z5730 u109 109),(R u15 Z1573 15),(R u15 Z1573 15)⟩,⟨Z2576,(R (R Z7282 u64 64) u128 128),Z2576,Z2576⟩,Z3559⟩,⟨⟨(R u91 Z961 91),(R (R Z5273 u106 106) u120 120),(R u91 Z961 91),(R u91 Z961 91)⟩,⟨(R u68 Z1857 68),Z5814,(R u68 Z1857 68),(R u68 Z1857 68)⟩,⟨(R u53 Z2757 53),(R Z7648 u46 46),(R u53 Z2757 53),(R u53 Z2757 53)⟩,Z3783⟩⟩,⟨⟨⟨(R u68 (R u65 Z117 65) 68),(R Z4382 u106 106),(R u68 (R u65 Z117 65) 68),(R u68 (R u65 Z117 65) 68)⟩,⟨(R (R (R Z1232 u86 86) u96 96) u120 120),Z5417,(R (R (R Z1232 u86 86) u96 96) u120 120),(R (R (R Z1232 u86 86) u96 96) u120 120)⟩,⟨(R Z2081 u120 120),Z6402,(R Z2081 u120 120),(R Z2081 u120 120)⟩,(R u57 Z3013 57)⟩,⟨⟨(R u68 Z379 68),(R Z4713 u120 120),(R u68 Z379 68),(R u68 Z379 68)⟩,⟨Z1474,Z5656,Z1474,Z1474⟩,⟨Z2293,(R Z6937 u16 16),Z2293,Z2293⟩,Z3263⟩,⟨⟨(R (R (R u14 Z674 14) u16 16) u46 46),(R (R Z5171 u86 86) u109 109),(R (R (R u14 Z674 14) u16 16) u46 46),(R (R (R u14 Z674 14) u16 16) u46 46)⟩,⟨(R u65 Z1692 65),(R Z5754 u106 106),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨Z2660,(R (R Z7376 u64 64) u128 128),Z2660,Z2660⟩,Z3616⟩,⟨⟨(R u68 Z1008 68),(R Z5294 u120 120),(R u68 Z1008 68),(R u68 Z1008 68)⟩,⟨(R u117 Z1909 117),(R (R Z5832 u109 109) u120 120),(R u117 Z1909 117),(R u117 Z1909 117)⟩,⟨(R u53 Z2817 53),(R Z7737 u46 46),(R u53 Z2817 53),(R u53 Z2817 53)⟩,Z3831⟩⟩,⟨⟨⟨(R u68 Z172 68),Z4551,(R u68 Z172 68),(R u68 Z172 68)⟩,⟨Z1288,Z5539,Z1288,Z1288⟩,⟨(R Z2159 u46 46),Z6682,(R Z2159 u46 46),(R Z2159 u46 46)⟩,(R Z3074 u64 64)⟩,⟨⟨(R u14 Z452 14),(R Z5070 u86 86),(R u14 Z452 14),(R u14 Z452 14)⟩,⟨(R u32 Z1504 32),(R Z5686 u109 109),(R u32 Z1504 32),(R u32 Z1504 32)⟩,⟨Z2444,(R (R Z7078 u16 16) u46 46),Z2444,Z2444⟩,Z3413⟩,⟨⟨(R (R (R Z808 u78 78) u79 79) u96 96),(R Z5190 u86 86),(R (R (R Z808 u78 78) u79 79) u96 96),(R (R (R Z808 u78 78) u79 79) u96 96)⟩,⟨Z1761,(R Z5773 u106 106),Z1761,Z1761⟩,⟨(R Z2714 u120 120),(R (R (R Z7452 u16 16) u64 64) u128 128),(R Z2714 u120 120),(R Z2714 u120 120)⟩,Z3689⟩,⟨⟨(R u117 Z1069 117),Z5328,(R u117 Z1069 117),(R u117 Z1069 117)⟩,⟨Z1968,Z5855,Z1968,Z1968⟩,⟨(R Z2883 u64 64),(R (R Z7796 u64 64) u128 128),(R Z2883 u64 64),(R Z2883 u64 64)⟩,Z3874⟩⟩,⟨⟨⟨(R u14 Z243 14),Z4604,(R u14 Z243 14),(R u14 Z243 14)⟩,⟨Z1336,(R Z5555 u120 120),Z1336,Z1336⟩,⟨Z2232,(R (R Z6778 u64 64) u128 128),Z2232,Z2232⟩,(R u57 (R u53 Z3116 53) 57)⟩,⟨⟨(R u4 Z548 4),(R Z5109 u86 86),(R u4 Z548 4),(R u4 Z548 4)⟩,⟨(R u14 Z1520 14),(R (R Z5709 u106 106) u109 109),(R u14 Z1520 14),(R u14 Z1520 14)⟩,⟨Z2491,(R (R Z7136 u64 64) u128 128),Z2491,Z2491⟩,Z3495⟩,⟨⟨Z899,(R Z5250 u109 109),Z899,Z899⟩,⟨Z1814,(R Z5789 u109 109),Z1814,Z1814⟩,⟨(R u117 Z2738 117),(R (R (R Z7482 u16 16) u64 64) u128 128),(R u117 Z2738 117),(R u117 Z2738 117)⟩,Z3737⟩,⟨⟨Z1146,Z5371,Z1146,Z1146⟩,⟨Z2008,Z5872,Z2008,Z2008⟩,⟨(R u121 Z2936 121),(R (R (R (R Z7850 u46 46) u47 47) u64 64) u128 128),(R u121 Z2936 121),(R u121 Z2936 121)⟩,(R (R Z4150 u86 86) u106 106)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z18 1),(R Z4168 u86 86),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z1155,(R (R Z5378 u106 106) u120 120),Z1155,Z1155⟩,⟨Z2023,(R Z6090 u47 47),Z2023,Z2023⟩,(R u121 Z2942 121)⟩,⟨⟨(R (R Z279 u78 78) u86 86),(R Z4624 u109 109),(R (R Z279 u78 78) u86 86),(R (R Z279 u78 78) u86 86)⟩,⟨(R u91 Z1368 91),(R Z5560 u109 109),(R u91 Z1368 91),(R u91 Z1368 91)⟩,⟨Z2238,(R (R (R Z6792 u16 16) u64 64) u128 128),Z2238,Z2238⟩,(R u121 (R u117 Z3149 117) 121)⟩,⟨⟨(R u68 Z574 68),(R (R Z5128 u86 86) u106 106),(R u68 Z574 68),(R u68 Z574 68)⟩,⟨(R (R (R Z1552 u78 78) u86 86) u96 96),(R Z5716 u106 106),(R (R (R Z1552 u78 78) u86 86) u96 96),(R (R (R Z1552 u78 78) u86 86) u96 96)⟩,⟨(R Z2503 u128 128),(R (R (R Z7169 u46 46) u64 64) u128 128),(R Z2503 u128 128),(R Z2503 u128 128)⟩,Z3527⟩,⟨⟨(R Z916 u86 86),Z5259,(R Z916 u86 86),(R Z916 u86 86)⟩,⟨(R u4 Z1825 4),(R Z5794 u109 109),(R u4 Z1825 4),(R u4 Z1825 4)⟩,⟨(R u117 Z2744 117),(R Z7509 u47 47),(R u117 Z2744 117),(R u117 Z2744 117)⟩,Z3758⟩⟩,⟨⟨⟨(R u4 (R u1 Z39 1) 4),(R Z4275 u106 106),(R u4 (R u1 Z39 1) 4),(R u4 (R u1 Z39 1) 4)⟩,⟨Z1186,Z5402,Z1186,Z1186⟩,⟨Z2052,(R Z6326 u16 16),Z2052,Z2052⟩,(R u121 Z2974 121)⟩,⟨⟨(R u4 Z347 4),Z4686,(R u4 Z347 4),(R u4 Z347 4)⟩,⟨(R u32 Z1412 32),Z5576,(R u32 Z1412 32),(R u32 Z1412 32)⟩,⟨Z2273,(R (R Z6878 u46 46) u47 47),Z2273,Z2273⟩,(R Z3233 u64 64)⟩,⟨⟨(R u15 Z615 15),(R (R Z5155 u86 86) u106 106),(R u15 Z615 15),(R u15 Z615 15)⟩,⟨(R (R Z1603 u79 79) u96 96),(R Z5739 u120 120),(R (R Z1603 u79 79) u96 96),(R (R Z1603 u79 79) u96 96)⟩,⟨Z2602,(R Z7297 u16 16),Z2602,Z2602⟩,Z3568⟩,⟨⟨(R u4 Z980 4),(R Z5281 u120 120),(R u4 Z980 4),(R u4 Z980 4)⟩,⟨(R u68 Z1864 68),(R Z5821 u109 109),(R u68 Z1864 68),(R u68 Z1864 68)⟩,⟨(R u53 Z2762 53),(R (R Z7681 u64 64) u128 128),(R u53 Z2762 53),(R u53 Z2762 53)⟩,Z3799⟩⟩,⟨⟨⟨(R u68 Z161 68),Z4414,(R u68 Z161 68),(R u68 Z161 68)⟩,⟨(R u57 Z1253 57),Z5527,(R u57 Z1253 57),(R u57 Z1253 57)⟩,⟨(R u57 Z2095 57),(R (R Z6489 u64 64) u128 128),(R u57 Z2095 57),(R u57 Z2095 57)⟩,(R u121 Z3036 121)⟩,⟨⟨(R u65 Z418 65),Z4726,(R u65 Z418 65),(R u65 Z418 65)⟩,⟨Z1485,(R (R Z5668 u106 106) u120 120),Z1485,Z1485⟩,⟨(R Z2320 u46 46),(R (R Z7015 u64 64) u128 128),(R Z2320 u46 46),(R Z2320 u46 46)⟩,Z3337⟩,⟨⟨(R u15 Z716 15),(R Z5177 u86 86),(R u15 Z716 15),(R u15 Z716 15)⟩,⟨Z1712,(R (R Z5761 u106 106) u109 109),Z1712,Z1712⟩,⟨Z2668,(R (R Z7397 u64 64) u128 128),Z2668,Z2668⟩,Z3637⟩,⟨⟨(R u68 Z1016 68),Z5300,(R u68 Z1016 68),(R u68 Z1016 68)⟩,⟨Z1928,(R Z5837 u109 109),Z1928,Z1928⟩,⟨(R u53 Z2822 53),(R (R (R Z7765 u46 46) u64 64) u128 128),(R u53 Z2822 53),(R u53 Z2822 53)⟩,Z3841⟩⟩,⟨⟨⟨(R u65 Z206 65),(R Z4571 u106 106),(R u65 Z206 65),(R u65 Z206 65)⟩,⟨Z1313,(R Z5544 u106 106),Z1313,Z1313⟩,⟨(R Z2212 u47 47),(R (R (R Z6706 u47 47) u64 64) u128 128),(R Z2212 u47 47),(R Z2212 u47 47)⟩,Z3092⟩,⟨⟨(R (R Z488 u78 78) u106 106),(R (R Z5078 u86 86) u106 106),(R (R Z488 u78 78) u106 106),(R (R Z488 u78 78) u106 106)⟩,⟨Z1509,Z5692,Z1509,Z1509⟩,⟨(R (R Z2453 u79 79) u109 109),Z7095,(R (R Z2453 u79 79) u109 109),(R (R Z2453 u79 79) u109 109)⟩,Z3454⟩,⟨⟨(R u1 Z819 1),Z5201,(R u1 Z819 1),(R u1 Z819 1)⟩,⟨Z1771,(R Z5778 u106 106),Z1771,Z1771⟩,⟨(R u53 Z2721 53),(R (R Z7458 u16 16) u47 47),(R u53 Z2721 53),(R u53 Z2721 53)⟩,Z3713⟩,⟨⟨Z1088,Z5337,Z1088,Z1088⟩,⟨Z1973,Z5860,Z1973,Z1973⟩,⟨(R u57 Z2920 57),(R (R Z7817 u64 64) u128 128),(R u57 Z2920 57),(R u57 Z2920 57)⟩,Z3879⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R Z4182 u86 86),(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z1163,Z5387,Z1163,Z1163⟩,⟨Z2027,(R (R Z6166 u64 64) u128 128),Z2027,Z2027⟩,Z2946⟩,⟨⟨(R u15 Z290 15),(R Z4641 u109 109),(R u15 Z290 15),(R u15 Z290 15)⟩,⟨(R u91 Z1374 91),(R Z5564 u109 109),(R u91 Z1374 91),(R u91 Z1374 91)⟩,⟨Z2242,(R Z6826 u47 47),Z2242,Z2242⟩,(R (R Z3181 u46 46) u64 64)⟩,⟨⟨(R u68 Z583 68),(R (R Z5134 u86 86) u120 120),(R u68 Z583 68),(R u68 Z583 68)⟩,⟨(R u32 Z1557 32),Z5720,(R u32 Z1557 32),(R u32 Z1557 32)⟩,⟨(R u57 (R u53 Z2512 53) 57),(R (R Z7187 u64 64) u128 128),(R u57 (R u53 Z2512 53) 57),(R u57 (R u53 Z2512 53) 57)⟩,Z3534⟩,⟨⟨(R Z938 u27 27),Z5265,(R Z938 u27 27),(R Z938 u27 27)⟩,⟨(R u4 Z1836 4),Z5801,(R u4 Z1836 4),(R u4 Z1836 4)⟩,⟨(R u117 Z2749 117),(R Z7528 u47 47),(R u117 Z2749 117),(R u117 Z2749 117)⟩,Z3762⟩⟩,⟨⟨⟨(R u68 (R u65 Z65 65) 68),(R Z4298 u120 120),(R u68 (R u65 Z65 65) 68),(R u68 (R u65 Z65 65) 68)⟩,⟨(R u32 Z1196 32),(R Z5408 u120 120),(R u32 Z1196 32),(R u32 Z1196 32)⟩,⟨Z2057,(R (R Z6338 u16 16) u47 47),Z2057,Z2057⟩,(R u121 Z2981 121)⟩,⟨⟨(R u68 Z366 68),(R Z4694 u120 120),(R u68 Z366 68),(R u68 Z366 68)⟩,⟨(R Z1446 u96 96),Z5580,(R Z1446 u96 96),(R Z1446 u96 96)⟩,⟨Z2278,Z6889,Z2278,Z2278⟩,Z3254⟩,⟨⟨(R (R (R Z649 u78 78) u79 79) u109 109),(R Z5162 u86 86),(R (R (R Z649 u78 78) u79 79) u109 109),(R (R (R Z649 u78 78) u79 79) u109 109)⟩,⟨(R (R u32 Z1628 32) u64 64),Z5745,(R (R u32 Z1628 32) u64 64),(R (R u32 Z1628 32) u64 64)⟩,⟨Z2611,(R (R Z7304 u16 16) u47 47),Z2611,Z2611⟩,Z3593⟩,⟨⟨(R u4 Z987 4),(R Z5285 u109 109),(R u4 Z987 4),(R u4 Z987 4)⟩,⟨(R u53 Z1885 53),(R Z5825 u109 109),(R u53 Z1885 53),(R u53 Z1885 53)⟩,⟨(R u117 Z2787 117),(R (R Z7687 u64 64) u128 128),(R u117 Z2787 117),(R u117 Z2787 117)⟩,Z3809⟩⟩,⟨⟨⟨(R u68 Z165 68),(R Z4498 u120 120),(R u68 Z165 68),(R u68 Z165 68)⟩,⟨(R u121 Z1268 121),(R Z5532 u106 106),(R u121 Z1268 121),(R u121 Z1268 121)⟩,⟨(R u121 Z2125 121),(R Z6642 u47 47),(R u121 Z2125 121),(R u121 Z2125 121)⟩,(R u121 (R u91 Z3040 91) 121)⟩,⟨⟨(R u65 Z427 65),(R Z5057 u86 86),(R u65 Z427 65),(R u65 Z427 65)⟩,⟨Z1497,(R Z5672 u109 109),Z1497,Z1497⟩,⟨(R (R (R Z2396 u78 78) u106 106) u109 109),(R Z7053 u16 16),(R (R (R Z2396 u78 78) u106 106) u109 109),(R (R (R Z2396 u78 78) u106 106) u109 109)⟩,Z3352⟩,⟨⟨(R (R u15 Z726 15) u16 16),(R Z5181 u86 86),(R (R u15 Z726 15) u16 16),(R (R u15 Z726 15) u16 16)⟩,⟨Z1726,(R (R Z5765 u106 106) u109 109),Z1726,Z1726⟩,⟨Z2677,(R (R Z7431 u16 16) u47 47),Z2677,Z2677⟩,Z3651⟩,⟨⟨(R u53 Z1038 53),Z5305,(R u53 Z1038 53),(R u53 Z1038 53)⟩,⟨(R Z1949 u46 46),(R Z5847 u120 120),(R Z1949 u46 46),(R Z1949 u46 46)⟩,⟨(R u117 Z2846 117),(R (R Z7775 u64 64) u128 128),(R u117 Z2846 117),(R u117 Z2846 117)⟩,Z3860⟩⟩,⟨⟨⟨(R u65 Z213 65),(R Z4582 u106 106),(R u65 Z213 65),(R u65 Z213 65)⟩,⟨Z1320,(R Z5548 u106 106),Z1320,Z1320⟩,⟨Z2217,(R Z6733 u16 16),Z2217,Z2217⟩,(R Z3099 u128 128)⟩,⟨⟨Z493,(R (R Z5084 u86 86) u120 120),Z493,Z493⟩,⟨(R u32 Z1513 32),(R Z5702 u120 120),(R u32 Z1513 32),(R u32 Z1513 32)⟩,⟨(R (R (R (R Z2478 u16 16) u46 46) u47 47) u64 64),(R Z7114 u46 46),(R (R (R (R Z2478 u16 16) u46 46) u47 47) u64 64),(R (R (R (R Z2478 u16 16) u46 46) u47 47) u64 64)⟩,Z3460⟩,⟨⟨(R u65 Z849 65),(R Z5227 u109 109),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1790,(R Z5782 u106 106),Z1790,Z1790⟩,⟨(R u53 Z2728 53),(R Z7468 u16 16),(R u53 Z2728 53),(R u53 Z2728 53)⟩,Z3719⟩,⟨⟨Z1098,(R Z5355 u109 109),Z1098,Z1098⟩,⟨Z1977,(R Z5864 u120 120),Z1977,Z1977⟩,⟨(R u57 Z2927 57),(R (R Z7836 u64 64) u128 128),(R u57 Z2927 57),(R u57 Z2927 57)⟩,Z3883⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),(R Z4223 u109 109),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z1174,(R (R Z5393 u109 109) u120 120),Z1174,Z1174⟩,⟨Z2033,(R (R Z6230 u64 64) u128 128),Z2033,Z2033⟩,(R u57 Z2950 57)⟩,⟨⟨(R Z328 u79 79),(R Z4647 u109 109),(R Z328 u79 79),(R Z328 u79 79)⟩,⟨(R u91 Z1388 91),(R Z5568 u120 120),(R u91 Z1388 91),(R u91 Z1388 91)⟩,⟨Z2254,(R Z6845 u47 47),Z2254,Z2254⟩,Z3204⟩,⟨⟨(R u68 Z590 68),(R (R Z5144 u86 86) u120 120),(R u68 Z590 68),(R u68 Z590 68)⟩,⟨(R u15 Z1567 15),(R Z5727 u109 109),(R u15 Z1567 15),(R u15 Z1567 15)⟩,⟨(R u121 (R u117 Z2550 117) 121),(R (R (R Z7201 u16 16) u64 64) u128 128),(R u121 (R u117 Z2550 117) 121),(R u121 (R u117 Z2550 117) 121)⟩,Z3540⟩,⟨⟨(R u91 Z954 91),(R Z5270 u106 106),(R u91 Z954 91),(R u91 Z954 91)⟩,⟨(R u68 Z1851 68),(R Z5811 u120 120),(R u68 Z1851 68),(R u68 Z1851 68)⟩,⟨(R u53 Z2754 53),(R (R (R Z7631 u47 47) u64 64) u128 128),(R u53 Z2754 53),(R u53 Z2754 53)⟩,Z3778⟩⟩,⟨⟨⟨(R u4 (R u1 Z92 1) 4),Z4310,(R u4 (R u1 Z92 1) 4),(R u4 (R u1 Z92 1) 4)⟩,⟨Z1205,(R Z5414 u120 120),Z1205,Z1205⟩,⟨(R Z2077 u120 120),Z6350,(R Z2077 u120 120),(R Z2077 u120 120)⟩,(R u57 Z3002 57)⟩,⟨⟨(R u68 Z373 68),Z4706,(R u68 Z373 68),(R u68 Z373 68)⟩,⟨Z1471,Z5585,Z1471,Z1471⟩,⟨(R Z2290 u106 106),(R (R Z6931 u64 64) u128 128),(R Z2290 u106 106),(R Z2290 u106 106)⟩,(R Z3259 u128 128)⟩,⟨⟨(R u14 Z658 14),(R (R (R Z5168 u86 86) u109 109) u120 120),(R u14 Z658 14),(R u14 Z658 14)⟩,⟨(R (R u32 (R Z1632 u16 16) 32) u64 64),(R Z5749 u120 120),(R (R u32 (R Z1632 u16 16) 32) u64 64),(R (R u32 (R Z1632 u16 16) 32) u64 64)⟩,⟨Z2635,(R Z7358 u46 46),Z2635,Z2635⟩,Z3613⟩,⟨⟨(R u68 Z1002 68),(R Z5289 u109 109),(R u68 Z1002 68),(R u68 Z1002 68)⟩,⟨(R u117 Z1900 117),(R Z5829 u109 109),(R u117 Z1900 117),(R u117 Z1900 117)⟩,⟨(R u53 Z2808 53),(R (R (R Z7729 u46 46) u64 64) u128 128),(R u53 Z2808 53),(R u53 Z2808 53)⟩,Z3828⟩⟩,⟨⟨⟨(R u68 Z169 68),(R Z4538 u120 120),(R u68 Z169 68),(R u68 Z169 68)⟩,⟨(R u121 (R u91 Z1277 91) 121),Z5536,(R u121 (R u91 Z1277 91) 121),(R u121 (R u91 Z1277 91) 121)⟩,⟨Z2145,(R Z6662 u47 47),Z2145,Z2145⟩,Z3062⟩,⟨⟨Z436,(R Z5066 u86 86),Z436,Z436⟩,⟨(R u32 Z1501 32),(R Z5681 u109 109),(R u32 Z1501 32),(R u32 Z1501 32)⟩,⟨Z2432,(R Z7071 u16 16),Z2432,Z2432⟩,Z3359⟩,⟨⟨(R (R (R Z805 u78 78) u79 79) u96 96),(R (R Z5187 u86 86) u120 120),(R (R (R Z805 u78 78) u79 79) u96 96),(R (R (R Z805 u78 78) u79 79) u96 96)⟩,⟨Z1736,(R (R Z5770 u106 106) u120 120),Z1736,Z1736⟩,⟨Z2694,(R Z7444 u16 16),Z2694,Z2694⟩,Z3677⟩,⟨⟨(R u117 Z1064 117),(R Z5309 u120 120),(R u117 Z1064 117),(R u117 Z1064 117)⟩,⟨Z1961,Z5851,Z1961,Z1961⟩,⟨Z2878,(R (R Z7791 u46 46) u47 47),Z2878,Z2878⟩,Z3866⟩⟩,⟨⟨⟨Z225,(R Z4587 u106 106),Z225,Z225⟩,⟨Z1330,Z5552,Z1330,Z1330⟩,⟨Z2222,(R (R Z6763 u64 64) u128 128),Z2222,Z2222⟩,(R Z3103 u128 128)⟩,⟨⟨(R u91 Z529 91),(R Z5103 u86 86),(R u91 Z529 91),(R u91 Z529 91)⟩,⟨(R u14 Z1517 14),Z5706,(R u14 Z1517 14),(R u14 Z1517 14)⟩,⟨Z2485,(R (R Z7127 u64 64) u128 128),Z2485,Z2485⟩,Z3488⟩,⟨⟨Z879,Z5233,Z879,Z879⟩,⟨Z1803,(R Z5786 u106 106),Z1803,Z1803⟩,⟨(R u53 Z2735 53),(R (R (R Z7478 u16 16) u64 64) u128 128),(R u53 Z2735 53),(R u53 Z2735 53)⟩,Z3729⟩,⟨⟨Z1129,Z5362,Z1129,Z1129⟩,⟨(R Z2001 u47 47),(R Z5869 u120 120),(R Z2001 u47 47),(R Z2001 u47 47)⟩,⟨(R u121 Z2932 121),(R (R (R Z7845 u46 46) u64 64) u128 128),(R u121 Z2932 121),(R u121 Z2932 121)⟩,(R Z4122 u86 86)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z34 65),Z4258,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z1180,Z5398,Z1180,Z1180⟩,⟨Z2046,(R Z6306 u16 16),Z2046,Z2046⟩,(R u57 Z2954 57)⟩,⟨⟨(R u4 Z335 4),(R Z4678 u120 120),(R u4 Z335 4),(R u4 Z335 4)⟩,⟨(R u91 Z1392 91),Z5572,(R u91 Z1392 91),(R u91 Z1392 91)⟩,⟨Z2261,(R (R Z6868 u64 64) u128 128),Z2261,Z2261⟩,(R Z3208 u128 128)⟩,⟨⟨(R u15 (R u14 Z603 14) 15),(R (R Z5150 u86 86) u106 106),(R u15 (R u14 Z603 14) 15),(R u15 (R u14 Z603 14) 15)⟩,⟨(R u91 Z1590 91),(R Z5731 u109 109),(R u91 Z1590 91),(R u91 Z1590 91)⟩,⟨Z2581,(R (R (R Z7289 u46 46) u64 64) u128 128),Z2581,Z2581⟩,Z3560⟩,⟨⟨Z966,(R Z5274 u106 106),Z966,Z966⟩,⟨(R u68 Z1859 68),Z5816,(R u68 Z1859 68),(R u68 Z1859 68)⟩,⟨(R u53 Z2758 53),(R Z7649 u47 47),(R u53 Z2758 53),(R u53 Z2758 53)⟩,Z3784⟩⟩,⟨⟨⟨(R u68 (R u65 Z118 65) 68),Z4398,(R u68 (R u65 Z118 65) 68),(R u68 (R u65 Z118 65) 68)⟩,⟨(R (R Z1233 u96 96) u120 120),Z5521,(R (R Z1233 u96 96) u120 120),(R (R Z1233 u96 96) u120 120)⟩,⟨(R Z2082 u120 120),Z6418,(R Z2082 u120 120),(R Z2082 u120 120)⟩,(R u121 Z3026 121)⟩,⟨⟨(R u1 Z389 1),(R Z4714 u120 120),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨Z1475,(R Z5659 u120 120),Z1475,Z1475⟩,⟨(R Z2294 u106 106),(R (R Z6943 u16 16) u47 47),(R Z2294 u106 106),(R Z2294 u106 106)⟩,Z3317⟩,⟨⟨(R (R (R u14 Z675 14) u16 16) u46 46),(R Z5172 u86 86),(R (R (R u14 Z675 14) u16 16) u46 46),(R (R (R u14 Z675 14) u16 16) u46 46)⟩,⟨(R u65 Z1694 65),(R (R Z5757 u106 106) u120 120),(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨Z2661,(R (R Z7387 u64 64) u128 128),Z2661,Z2661⟩,Z3617⟩,⟨⟨(R u68 Z1010 68),Z5295,(R u68 Z1010 68),(R u68 Z1010 68)⟩,⟨(R u117 Z1913 117),(R (R Z5833 u109 109) u120 120),(R u117 Z1913 117),(R u117 Z1913 117)⟩,⟨(R u53 Z2818 53),Z7739,(R u53 Z2818 53),(R u53 Z2818 53)⟩,Z3832⟩⟩,⟨⟨⟨(R u68 Z173 68),(R Z4555 u106 106),(R u68 Z173 68),(R u68 Z173 68)⟩,⟨Z1296,Z5540,Z1296,Z1296⟩,⟨(R Z2161 u46 46),(R (R Z6686 u64 64) u128 128),(R Z2161 u46 46),(R Z2161 u46 46)⟩,(R Z3075 u64 64)⟩,⟨⟨(R u14 Z453 14),(R Z5071 u86 86),(R u14 Z453 14),(R u14 Z453 14)⟩,⟨Z1505,Z5687,Z1505,Z1505⟩,⟨(R (R Z2449 u79 79) u109 109),(R (R Z7079 u16 16) u47 47),(R (R Z2449 u79 79) u109 109),(R (R Z2449 u79 79) u109 109)⟩,Z3422⟩,⟨⟨(R (R Z809 u79 79) u96 96),(R Z5191 u86 86),(R (R Z809 u79 79) u96 96),(R (R Z809 u79 79) u96 96)⟩,⟨(R Z1762 u106 106),(R Z5774 u106 106),(R Z1762 u106 106),(R Z1762 u106 106)⟩,⟨(R Z2715 u120 120),(R Z7454 u16 16),(R Z2715 u120 120),(R Z2715 u120 120)⟩,Z3690⟩,⟨⟨(R Z1070 u86 86),(R Z5330 u106 106),(R Z1070 u86 86),(R Z1070 u86 86)⟩,⟨Z1969,Z5856,Z1969,Z1969⟩,⟨(R Z2885 u64 64),(R (R Z7807 u64 64) u128 128),(R Z2885 u64 64),(R Z2885 u64 64)⟩,Z3875⟩⟩,⟨⟨⟨(R u14 Z248 14),(R Z4608 u120 120),(R u14 Z248 14),(R u14 Z248 14)⟩,⟨Z1337,Z5556,Z1337,Z1337⟩,⟨Z2233,(R Z6781 u16 16),Z2233,Z2233⟩,(R u57 (R u53 Z3122 53) 57)⟩,⟨⟨(R u4 Z555 4),(R Z5110 u86 86),(R u4 Z555 4),(R u4 Z555 4)⟩,⟨Z1533,(R Z5710 u106 106),Z1533,Z1533⟩,⟨Z2493,(R Z7142 u47 47),Z2493,Z2493⟩,Z3498⟩,⟨⟨(R Z911 u86 86),Z5251,(R Z911 u86 86),(R Z911 u86 86)⟩,⟨Z1815,(R Z5790 u109 109),Z1815,Z1815⟩,⟨(R u117 Z2739 117),(R (R (R Z7483 u16 16) u46 46) u47 47),(R u117 Z2739 117),(R u117 Z2739 117)⟩,Z3738⟩,⟨⟨Z1151,Z5372,Z1151,Z1151⟩,⟨Z2010,(R Z5970 u16 16),Z2010,Z2010⟩,⟨(R u121 Z2937 121),(R (R (R Z7851 u46 46) u64 64) u128 128),(R u121 Z2937 121),(R u121 Z2937 121)⟩,(R (R Z4151 u86 86) u106 106)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z20 65),(R Z4170 u86 86),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z1156,(R Z5379 u106 106),Z1156,Z1156⟩,⟨Z2024,(R (R Z6098 u64 64) u128 128),Z2024,Z2024⟩,(R u121 Z2943 121)⟩,⟨⟨(R (R Z280 u78 78) u86 86),(R Z4626 u109 109),(R (R Z280 u78 78) u86 86),(R (R Z280 u78 78) u86 86)⟩,⟨(R u91 Z1370 91),(R Z5561 u109 109),(R u91 Z1370 91),(R u91 Z1370 91)⟩,⟨Z2239,Z6796,Z2239,Z2239⟩,Z3158⟩,⟨⟨(R u68 Z577 68),(R (R Z5130 u86 86) u109 109),(R u68 Z577 68),(R u68 Z577 68)⟩,⟨Z1553,(R Z5717 u109 109),Z1553,Z1553⟩,⟨(R Z2504 u128 128),(R (R (R Z7171 u47 47) u64 64) u128 128),(R Z2504 u128 128),(R Z2504 u128 128)⟩,Z3530⟩,⟨⟨Z917,(R Z5260 u109 109),Z917,Z917⟩,⟨(R u4 Z1827 4),(R Z5795 u109 109),(R u4 Z1827 4),(R u4 Z1827 4)⟩,⟨(R u117 Z2745 117),(R (R Z7511 u64 64) u128 128),(R u117 Z2745 117),(R u117 Z2745 117)⟩,Z3759⟩⟩,⟨⟨⟨(R u68 (R u65 Z62 65) 68),(R Z4282 u109 109),(R u68 (R u65 Z62 65) 68),(R u68 (R u65 Z62 65) 68)⟩,⟨(R u32 Z1187 32),(R Z5404 u120 120),(R u32 Z1187 32),(R u32 Z1187 32)⟩,⟨Z2053,(R Z6330 u16 16),Z2053,Z2053⟩,(R u121 Z2976 121)⟩,⟨⟨(R u4 Z353 4),Z4689,(R u4 Z353 4),(R u4 Z353 4)⟩,⟨(R u32 Z1413 32),(R Z5577 u120 120),(R u32 Z1413 32),(R u32 Z1413 32)⟩,⟨Z2274,(R (R (R Z6880 u46 46) u64 64) u128 128),Z2274,Z2274⟩,(R (R Z3234 u47 47) u64 64)⟩,⟨⟨(R (R Z646 u78 78) u79 79),(R (R Z5156 u86 86) u106 106),(R (R Z646 u78 78) u79 79),(R (R Z646 u78 78) u79 79)⟩,⟨(R u32 Z1611 32),Z5740,(R u32 Z1611 32),(R u32 Z1611 32)⟩,⟨Z2607,(R Z7298 u16 16),Z2607,Z2607⟩,Z3570⟩,⟨⟨(R u4 Z982 4),Z5282,(R u4 Z982 4),(R u4 Z982 4)⟩,⟨Z1871,(R Z5822 u109 109),Z1871,Z1871⟩,⟨(R u53 Z2763 53),(R Z7683 u46 46),(R u53 Z2763 53),(R u53 Z2763 53)⟩,Z3801⟩⟩,⟨⟨⟨(R u68 Z162 68),Z4418,(R u68 Z162 68),(R u68 Z162 68)⟩,⟨(R u57 Z1254 57),(R Z5528 u120 120),(R u57 Z1254 57),(R u57 Z1254 57)⟩,⟨(R u57 Z2100 57),(R (R Z6490 u64 64) u128 128),(R u57 Z2100 57),(R u57 Z2100 57)⟩,(R u121 Z3037 121)⟩,⟨⟨(R u65 Z421 65),Z4729,(R u65 Z421 65),(R u65 Z421 65)⟩,⟨Z1487,(R Z5669 u106 106),Z1487,Z1487⟩,⟨(R Z2321 u47 47),(R (R (R Z7033 u46 46) u64 64) u128 128),(R Z2321 u47 47),(R Z2321 u47 47)⟩,Z3339⟩,⟨⟨(R u15 Z717 15),(R Z5178 u86 86),(R u15 Z717 15),(R u15 Z717 15)⟩,⟨Z1718,(R (R Z5762 u106 106) u109 109),Z1718,Z1718⟩,⟨Z2670,(R (R (R Z7410 u16 16) u64 64) u128 128),Z2670,Z2670⟩,Z3641⟩,⟨⟨Z1023,Z5301,Z1023,Z1023⟩,⟨Z1937,Z5842,Z1937,Z1937⟩,⟨(R u117 Z2843 117),(R (R (R Z7767 u47 47) u64 64) u128 128),(R u117 Z2843 117),(R u117 Z2843 117)⟩,Z3854⟩⟩,⟨⟨⟨(R u65 Z207 65),(R (R Z4574 u106 106) u120 120),(R u65 Z207 65),(R u65 Z207 65)⟩,⟨Z1314,(R Z5545 u106 106),Z1314,Z1314⟩,⟨(R Z2214 u47 47),(R (R (R Z6708 u47 47) u64 64) u128 128),(R Z2214 u47 47),(R Z2214 u47 47)⟩,Z3093⟩,⟨⟨(R Z490 u106 106),(R (R Z5080 u86 86) u109 109),(R Z490 u106 106),(R Z490 u106 106)⟩,⟨(R u14 Z1510 14),Z5697,(R u14 Z1510 14),(R u14 Z1510 14)⟩,⟨Z2454,Z7096,Z2454,Z2454⟩,Z3455⟩,⟨⟨(R u1 Z825 1),(R Z5204 u120 120),(R u1 Z825 1),(R u1 Z825 1)⟩,⟨Z1777,(R (R Z5779 u106 106) u120 120),Z1777,Z1777⟩,⟨(R u53 Z2724 53),(R (R (R Z7460 u16 16) u64 64) u128 128),(R u53 Z2724 53),(R u53 Z2724 53)⟩,Z3715⟩,⟨⟨Z1090,Z5339,Z1090,Z1090⟩,⟨Z1974,Z5861,Z1974,Z1974⟩,⟨(R u57 Z2921 57),(R (R Z7822 u64 64) u128 128),(R u57 Z2921 57),(R u57 Z2921 57)⟩,Z3880⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R Z4186 u86 86),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z1164,Z5388,Z1164,Z1164⟩,⟨Z2028,(R Z6174 u16 16),Z2028,Z2028⟩,(R u57 Z2947 57)⟩,⟨⟨(R u15 Z301 15),(R Z4642 u109 109),(R u15 Z301 15),(R u15 Z301 15)⟩,⟨(R u91 Z1375 91),(R Z5565 u109 109),(R u91 Z1375 91),(R u91 Z1375 91)⟩,⟨Z2243,(R (R Z6828 u64 64) u128 128),Z2243,Z2243⟩,(R (R Z3182 u46 46) u64 64)⟩,⟨⟨(R u68 Z586 68),(R Z5136 u86 86),(R u68 Z586 68),(R u68 Z586 68)⟩,⟨(R u32 (R u15 Z1561 15) 32),(R Z5721 u120 120),(R u32 (R u15 Z1561 15) 32),(R u32 (R u15 Z1561 15) 32)⟩,⟨(R u57 (R u53 Z2518 53) 57),(R Z7192 u16 16),(R u57 (R u53 Z2518 53) 57),(R u57 (R u53 Z2518 53) 57)⟩,Z3536⟩,⟨⟨(R Z941 u27 27),Z5267,(R Z941 u27 27),(R Z941 u27 27)⟩,⟨(R u4 Z1837 4),(R Z5803 u120 120),(R u4 Z1837 4),(R u4 Z1837 4)⟩,⟨(R u117 Z2751 117),(R (R Z7530 u64 64) u128 128),(R u117 Z2751 117),(R u117 Z2751 117)⟩,Z3763⟩⟩,⟨⟨⟨(R u4 (R u1 Z89 1) 4),Z4302,(R u4 (R u1 Z89 1) 4),(R u4 (R u1 Z89 1) 4)⟩,⟨(R u32 Z1197 32),Z5409,(R u32 Z1197 32),(R u32 Z1197 32)⟩,⟨Z2058,(R Z6342 u16 16),Z2058,Z2058⟩,Z2999⟩,⟨⟨(R u68 Z367 68),(R Z4696 u120 120),(R u68 Z367 68),(R u68 Z367 68)⟩,⟨Z1447,(R Z5581 u120 120),Z1447,Z1447⟩,⟨Z2285,(R Z6902 u16 16),Z2285,Z2285⟩,Z3256⟩,⟨⟨(R (R Z650 u78 78) u109 109),(R Z5163 u86 86),(R (R Z650 u78 78) u109 109),(R (R Z650 u78 78) u109 109)⟩,⟨(R (R u32 (R Z1629 u16 16) 32) u64 64),Z5746,(R (R u32 (R Z1629 u16 16) 32) u64 64),(R (R u32 (R Z1629 u16 16) 32) u64 64)⟩,⟨Z2613,(R (R (R Z7306 u16 16) u64 64) u128 128),Z2613,Z2613⟩,Z3594⟩,⟨⟨(R u4 Z989 4),(R Z5286 u109 109),(R u4 Z989 4),(R u4 Z989 4)⟩,⟨(R u53 Z1887 53),(R Z5826 u109 109),(R u53 Z1887 53),(R u53 Z1887 53)⟩,⟨(R (R Z2805 u86 86) u120 120),(R Z7693 u46 46),(R (R Z2805 u86 86) u120 120),(R (R Z2805 u86 86) u120 120)⟩,Z3823⟩⟩,⟨⟨⟨(R u68 Z166 68),Z4510,(R u68 Z166 68),(R u68 Z166 68)⟩,⟨(R u121 Z1271 121),Z5533,(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨(R (R Z2131 u106 106) u109 109),Z6646,(R (R Z2131 u106 106) u109 109),(R (R Z2131 u106 106) u109 109)⟩,(R u121 (R u91 Z3041 91) 121)⟩,⟨⟨(R u65 Z428 65),(R Z5061 u86 86),(R u65 Z428 65),(R u65 Z428 65)⟩,⟨Z1498,Z5673,Z1498,Z1498⟩,⟨(R (R (R Z2397 u78 78) u106 106) u109 109),(R Z7065 u47 47),(R (R (R Z2397 u78 78) u106 106) u109 109),(R (R (R Z2397 u78 78) u106 106) u109 109)⟩,Z3353⟩,⟨⟨(R (R (R u15 Z728 15) u16 16) u47 47),(R Z5182 u86 86),(R (R (R u15 Z728 15) u16 16) u47 47),(R (R (R u15 Z728 15) u16 16) u47 47)⟩,⟨Z1729,(R (R Z5766 u106 106) u109 109),Z1729,Z1729⟩,⟨Z2681,(R (R (R Z7433 u16 16) u64 64) u128 128),Z2681,Z2681⟩,Z3671⟩,⟨⟨(R u53 Z1041 53),Z5306,(R u53 Z1041 53),(R u53 Z1041 53)⟩,⟨Z1955,(R Z5848 u120 120),Z1955,Z1955⟩,⟨(R u117 Z2847 117),(R (R Z7781 u64 64) u128 128),(R u117 Z2847 117),(R u117 Z2847 117)⟩,Z3861⟩⟩,⟨⟨⟨(R u65 Z214 65),(R Z4583 u106 106),(R u65 Z214 65),(R u65 Z214 65)⟩,⟨Z1325,(R Z5549 u106 106),Z1325,Z1325⟩,⟨Z2219,(R Z6744 u46 46),Z2219,Z2219⟩,(R Z3100 u128 128)⟩,⟨⟨(R u15 Z500 15),(R Z5085 u86 86),(R u15 Z500 15),(R u15 Z500 15)⟩,⟨(R u32 (R u14 Z1514 14) 32),(R Z5703 u120 120),(R u32 (R u14 Z1514 14) 32),(R u32 (R u14 Z1514 14) 32)⟩,⟨Z2481,(R Z7115 u47 47),Z2481,Z2481⟩,Z3462⟩,⟨⟨Z859,Z5228,Z859,Z859⟩,⟨Z1797,(R (R Z5783 u106 106) u120 120),Z1797,Z1797⟩,⟨(R u53 Z2729 53),(R (R Z7470 u16 16) u46 46),(R u53 Z2729 53),(R u53 Z2729 53)⟩,Z3721⟩,⟨⟨Z1100,Z5356,Z1100,Z1100⟩,⟨Z1981,(R Z5865 u120 120),Z1981,Z1981⟩,⟨(R u57 Z2928 57),(R (R (R Z7839 u46 46) u64 64) u128 128),(R u57 Z2928 57),(R u57 Z2928 57)⟩,Z3884⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),(R Z4237 u120 120),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z1176,(R Z5394 u109 109),Z1176,Z1176⟩,⟨Z2038,(R Z6234 u16 16),Z2038,Z2038⟩,(R u57 Z2951 57)⟩,⟨⟨(R Z329 u79 79),Z4672,(R Z329 u79 79),(R Z329 u79 79)⟩,⟨(R u91 Z1389 91),Z5569,(R u91 Z1389 91),(R u91 Z1389 91)⟩,⟨Z2256,(R (R Z6847 u64 64) u128 128),Z2256,Z2256⟩,(R Z3205 u128 128)⟩,⟨⟨(R u68 Z592 68),(R Z5145 u86 86),(R u68 Z592 68),(R u68 Z592 68)⟩,⟨Z1568,(R (R Z5728 u109 109) u120 120),Z1568,Z1568⟩,⟨(R u121 (R u117 Z2551 117) 121),(R (R Z7264 u64 64) u128 128),(R u121 (R u117 Z2551 117) 121),(R u121 (R u117 Z2551 117) 121)⟩,Z3543⟩,⟨⟨Z956,(R Z5271 u106 106),Z956,Z956⟩,⟨(R u68 Z1853 68),(R Z5812 u120 120),(R u68 Z1853 68),(R u68 Z1853 68)⟩,⟨(R u53 Z2755 53),(R (R Z7642 u64 64) u128 128),(R u53 Z2755 53),(R u53 Z2755 53)⟩,Z3780⟩⟩,⟨⟨⟨(R u68 (R u65 Z115 65) 68),Z4311,(R u68 (R u65 Z115 65) 68),(R u68 (R u65 Z115 65) 68)⟩,⟨(R (R Z1229 u86 86) u96 96),Z5415,(R (R Z1229 u86 86) u96 96),(R (R Z1229 u86 86) u96 96)⟩,⟨Z2078,Z6394,Z2078,Z2078⟩,(R u57 Z3010 57)⟩,⟨⟨(R u68 Z377 68),Z4707,(R u68 Z377 68),(R u68 Z377 68)⟩,⟨Z1472,Z5586,Z1472,Z1472⟩,⟨(R Z2291 u106 106),(R Z6934 u16 16),(R Z2291 u106 106),(R Z2291 u106 106)⟩,(R Z3260 u128 128)⟩,⟨⟨(R u14 Z660 14),(R (R Z5169 u86 86) u109 109),(R u14 Z660 14),(R u14 Z660 14)⟩,⟨(R u1 Z1663 1),Z5750,(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨Z2639,Z7364,Z2639,Z2639⟩,Z3614⟩,⟨⟨(R u68 Z1004 68),(R Z5290 u109 109),(R u68 Z1004 68),(R u68 Z1004 68)⟩,⟨(R u117 Z1903 117),(R Z5830 u109 109),(R u117 Z1903 117),(R u117 Z1903 117)⟩,⟨(R u53 Z2809 53),(R (R (R Z7731 u47 47) u64 64) u128 128),(R u53 Z2809 53),(R u53 Z2809 53)⟩,Z3829⟩⟩,⟨⟨⟨(R u68 Z170 68),(R Z4540 u120 120),(R u68 Z170 68),(R u68 Z170 68)⟩,⟨(R u121 Z1279 121),Z5537,(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨Z2151,(R (R Z6670 u64 64) u128 128),Z2151,Z2151⟩,Z3072⟩,⟨⟨Z440,(R Z5067 u86 86),Z440,Z440⟩,⟨(R u32 Z1502 32),(R (R Z5683 u109 109) u120 120),(R u32 Z1502 32),(R u32 Z1502 32)⟩,⟨Z2433,(R Z7072 u16 16),Z2433,Z2433⟩,Z3373⟩,⟨⟨(R (R Z806 u78 78) u79 79),(R (R Z5188 u86 86) u120 120),(R (R Z806 u78 78) u79 79),(R (R Z806 u78 78) u79 79)⟩,⟨Z1741,(R Z5771 u106 106),Z1741,Z1741⟩,⟨Z2700,(R (R Z7449 u16 16) u46 46),Z2700,Z2700⟩,Z3682⟩,⟨⟨(R u117 Z1065 117),Z5310,(R u117 Z1065 117),(R u117 Z1065 117)⟩,⟨Z1964,Z5852,Z1964,Z1964⟩,⟨(R Z2880 u64 64),(R (R (R Z7793 u46 46) u64 64) u128 128),(R Z2880 u64 64),(R Z2880 u64 64)⟩,Z3868⟩⟩,⟨⟨⟨Z228,Z4598,Z228,Z228⟩,⟨Z1331,Z5553,Z1331,Z1331⟩,⟨Z2226,(R Z6764 u16 16),Z2226,Z2226⟩,(R Z3104 u128 128)⟩,⟨⟨(R u91 Z535 91),(R (R Z5107 u86 86) u109 109),(R u91 Z535 91),(R u91 Z535 91)⟩,⟨Z1518,Z5707,Z1518,Z1518⟩,⟨Z2487,(R Z7133 u46 46),Z2487,Z2487⟩,Z3489⟩,⟨⟨Z882,Z5247,Z882,Z882⟩,⟨Z1805,(R Z5787 u106 106),Z1805,Z1805⟩,⟨(R u53 Z2736 53),(R (R Z7479 u16 16) u46 46),(R u53 Z2736 53),(R u53 Z2736 53)⟩,Z3733⟩,⟨⟨Z1130,Z5366,Z1130,Z1130⟩,⟨(R Z2003 u47 47),(R Z5870 u120 120),(R Z2003 u47 47),(R Z2003 u47 47)⟩,⟨(R u121 Z2933 121),(R (R (R Z7847 u47 47) u64 64) u128 128),(R u121 Z2933 121),(R u121 Z2933 121)⟩,(R Z4126 u86 86)⟩⟩⟩,⟨⟨⟨⟨(R u4 (R u1 Z36 1) 4),Z4266,(R u4 (R u1 Z36 1) 4),(R u4 (R u1 Z36 1) 4)⟩,⟨Z1181,(R Z5399 u120 120),Z1181,Z1181⟩,⟨Z2047,(R Z6310 u16 16),Z2047,Z2047⟩,(R u57 Z2955 57)⟩,⟨⟨(R u4 Z340 4),(R Z4679 u120 120),(R u4 Z340 4),(R u4 Z340 4)⟩,⟨(R u91 Z1393 91),(R Z5573 u120 120),(R u91 Z1393 91),(R u91 Z1393 91)⟩,⟨Z2264,(R (R Z6873 u64 64) u128 128),Z2264,Z2264⟩,Z3209⟩,⟨⟨(R u14 Z609 14),(R (R Z5151 u86 86) u106 106),(R u14 Z609 14),(R u14 Z609 14)⟩,⟨(R u91 Z1592 91),(R Z5734 u120 120),(R u91 Z1592 91),(R u91 Z1592 91)⟩,⟨Z2582,(R (R (R Z7291 u47 47) u64 64) u128 128),Z2582,Z2582⟩,Z3563⟩,⟨⟨(R u4 Z973 4),(R Z5275 u106 106),(R u4 Z973 4),(R u4 Z973 4)⟩,⟨(R u68 Z1860 68),(R Z5817 u109 109),(R u68 Z1860 68),(R u68 Z1860 68)⟩,⟨(R u53 Z2759 53),(R (R Z7651 u64 64) u128 128),(R u53 Z2759 53),(R u53 Z2759 53)⟩,Z3786⟩⟩,⟨⟨⟨(R u4 Z154 4),(R Z4405 u120 120),(R u4 Z154 4),(R u4 Z154 4)⟩,⟨(R (R (R Z1234 u86 86) u96 96) u120 120),(R Z5522 u106 106),(R (R (R Z1234 u86 86) u96 96) u120 120),(R (R (R Z1234 u86 86) u96 96) u120 120)⟩,⟨Z2083,Z6442,Z2083,Z2083⟩,(R u121 Z3027 121)⟩,⟨⟨(R u1 Z392 1),(R Z4715 u120 120),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨Z1476,(R Z5663 u106 106),Z1476,Z1476⟩,⟨(R (R Z2316 u46 46) u47 47),(R (R (R Z6945 u16 16) u64 64) u128 128),(R (R Z2316 u46 46) u47 47),(R (R Z2316 u46 46) u47 47)⟩,Z3325⟩,⟨⟨(R (R (R u14 Z676 14) u16 16) u46 46),(R (R Z5174 u86 86) u120 120),(R (R (R u14 Z676 14) u16 16) u46 46),(R (R (R u14 Z676 14) u16 16) u46 46)⟩,⟨(R u65 Z1700 65),(R Z5758 u106 106),(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨Z2665,(R (R Z7391 u64 64) u128 128),Z2665,Z2665⟩,Z3619⟩,⟨⟨(R u68 Z1012 68),Z5296,(R u68 Z1012 68),(R u68 Z1012 68)⟩,⟨(R Z1919 u109 109),(R (R Z5834 u109 109) u120 120),(R Z1919 u109 109),(R Z1919 u109 109)⟩,⟨(R u53 Z2819 53),(R (R Z7740 u64 64) u128 128),(R u53 Z2819 53),(R u53 Z2819 53)⟩,Z3833⟩⟩,⟨⟨⟨(R u68 Z174 68),(R (R Z4558 u106 106) u109 109),(R u68 Z174 68),(R u68 Z174 68)⟩,⟨Z1300,Z5541,Z1300,Z1300⟩,⟨Z2189,(R (R Z6690 u46 46) u47 47),Z2189,Z2189⟩,(R Z3078 u64 64)⟩,⟨⟨(R u14 Z459 14),(R Z5072 u86 86),(R u14 Z459 14),(R u14 Z459 14)⟩,⟨(R u14 Z1506 14),Z5688,(R u14 Z1506 14),(R u14 Z1506 14)⟩,⟨(R (R Z2450 u79 79) u109 109),(R (R (R Z7081 u16 16) u64 64) u128 128),(R (R Z2450 u79 79) u109 109),(R (R Z2450 u79 79) u109 109)⟩,Z3427⟩,⟨⟨(R (R Z810 u78 78) u96 96),Z5196,(R (R Z810 u78 78) u96 96),(R (R Z810 u78 78) u96 96)⟩,⟨(R Z1763 u106 106),(R (R Z5775 u106 106) u120 120),(R Z1763 u106 106),(R Z1763 u106 106)⟩,⟨Z2716,(R Z7455 u16 16),Z2716,Z2716⟩,Z3691⟩,⟨⟨Z1077,(R Z5332 u109 109),Z1077,Z1077⟩,⟨Z1970,(R Z5857 u120 120),Z1970,Z1970⟩,⟨(R u57 Z2914 57),(R (R Z7811 u64 64) u128 128),(R u57 Z2914 57),(R u57 Z2914 57)⟩,Z3876⟩⟩,⟨⟨⟨Z251,Z4612,Z251,Z251⟩,⟨Z1338,Z5557,Z1338,Z1338⟩,⟨Z2234,(R Z6783 u16 16),Z2234,Z2234⟩,(R u57 (R u53 Z3123 53) 57)⟩,⟨⟨(R u4 Z560 4),(R (R Z5111 u86 86) u120 120),(R u4 Z560 4),(R u4 Z560 4)⟩,⟨(R (R (R Z1547 u78 78) u86 86) u96 96),(R (R Z5713 u106 106) u120 120),(R (R (R Z1547 u78 78) u86 86) u96 96),(R (R (R Z1547 u78 78) u86 86) u96 96)⟩,⟨Z2495,(R (R Z7144 u64 64) u128 128),Z2495,Z2495⟩,Z3500⟩,⟨⟨(R Z913 u86 86),(R Z5254 u120 120),(R Z913 u86 86),(R Z913 u86 86)⟩,⟨Z1816,(R Z5791 u109 109),Z1816,Z1816⟩,⟨(R u117 Z2740 117),(R (R (R (R Z7485 u16 16) u46 46) u64 64) u128 128),(R u117 Z2740 117),(R u117 Z2740 117)⟩,Z3739⟩,⟨⟨Z1152,(R (R Z5374 u106 106) u109 109),Z1152,Z1152⟩,⟨Z2012,(R Z6018 u47 47),Z2012,Z2012⟩,⟨(R u121 Z2938 121),(R (R (R Z7852 u47 47) u64 64) u128 128),(R u121 Z2938 121),(R u121 Z2938 121)⟩,(R Z4154 u86 86)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z21 65),(R (R Z4174 u86 86) u120 120),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z1157,(R Z5381 u106 106),Z1157,Z1157⟩,⟨Z2025,(R Z6110 u16 16),Z2025,Z2025⟩,(R u121 Z2944 121)⟩,⟨⟨Z281,(R Z4628 u109 109),Z281,Z281⟩,⟨(R u91 Z1372 91),(R (R Z5562 u109 109) u120 120),(R u91 Z1372 91),(R u91 Z1372 91)⟩,⟨Z2240,(R Z6803 u47 47),Z2240,Z2240⟩,(R (R Z3179 u46 46) u64 64)⟩,⟨⟨(R u68 Z580 68),(R Z5131 u86 86),(R u68 Z580 68),(R u68 Z580 68)⟩,⟨(R u32 Z1555 32),Z5718,(R u32 Z1555 32),(R u32 Z1555 32)⟩,⟨(R Z2505 u128 128),(R (R Z7172 u64 64) u128 128),(R Z2505 u128 128),(R Z2505 u128 128)⟩,Z3531⟩,⟨⟨Z918,Z5262,Z918,Z918⟩,⟨(R u4 Z1831 4),(R Z5798 u120 120),(R u4 Z1831 4),(R u4 Z1831 4)⟩,⟨(R u117 Z2747 117),(R (R Z7521 u64 64) u128 128),(R u117 Z2747 117),(R u117 Z2747 117)⟩,Z3760⟩⟩,⟨⟨⟨(R u68 (R u65 Z63 65) 68),Z4290,(R u68 (R u65 Z63 65) 68),(R u68 (R u65 Z63 65) 68)⟩,⟨(R u32 Z1190 32),Z5405,(R u32 Z1190 32),(R u32 Z1190 32)⟩,⟨Z2054,(R (R Z6334 u16 16) u46 46),Z2054,Z2054⟩,(R u121 Z2977 121)⟩,⟨⟨(R u68 Z361 68),Z4690,(R u68 Z361 68),(R u68 Z361 68)⟩,⟨(R u91 Z1424 91),Z5578,(R u91 Z1424 91),(R u91 Z1424 91)⟩,⟨Z2275,(R (R (R Z6882 u47 47) u64 64) u128 128),Z2275,Z2275⟩,(R (R Z3235 u47 47) u64 64)⟩,⟨⟨(R (R (R Z647 u78 78) u79 79) u109 109),(R Z5158 u86 86),(R (R (R Z647 u78 78) u79 79) u109 109),(R (R (R Z647 u78 78) u79 79) u109 109)⟩,⟨(R u32 Z1617 32),Z5741,(R u32 Z1617 32),(R u32 Z1617 32)⟩,⟨Z2608,(R Z7302 u16 16),Z2608,Z2608⟩,Z3589⟩,⟨⟨(R u4 Z984 4),Z5283,(R u4 Z984 4),(R u4 Z984 4)⟩,⟨(R u53 Z1874 53),(R Z5823 u109 109),(R u53 Z1874 53),(R u53 Z1874 53)⟩,⟨(R u117 Z2784 117),(R (R (R Z7684 u46 46) u64 64) u128 128),(R u117 Z2784 117),(R u117 Z2784 117)⟩,Z3803⟩⟩,⟨⟨⟨(R u68 Z163 68),Z4490,(R u68 Z163 68),(R u68 Z163 68)⟩,⟨(R Z1256 u27 27),Z5530,(R Z1256 u27 27),(R Z1256 u27 27)⟩,⟨(R u57 Z2102 57),(R (R Z6530 u64 64) u128 128),(R u57 Z2102 57),(R u57 Z2102 57)⟩,(R u121 (R u91 Z3038 91) 121)⟩,⟨⟨(R u65 Z422 65),Z4730,(R u65 Z422 65),(R u65 Z422 65)⟩,⟨Z1495,(R Z5670 u106 106),Z1495,Z1495⟩,⟨Z2388,(R (R (R Z7035 u47 47) u64 64) u128 128),Z2388,Z2388⟩,Z3341⟩,⟨⟨(R u15 Z719 15),(R (R Z5179 u86 86) u120 120),(R u15 Z719 15),(R u15 Z719 15)⟩,⟨Z1720,(R (R Z5763 u106 106) u109 109),Z1720,Z1720⟩,⟨Z2671,(R Z7424 u16 16),Z2671,Z2671⟩,Z3642⟩,⟨⟨(R u53 Z1027 53),Z5302,(R u53 Z1027 53),(R u53 Z1027 53)⟩,⟨(R Z1945 u46 46),(R Z5843 u120 120),(R Z1945 u46 46),(R Z1945 u46 46)⟩,⟨(R u117 Z2844 117),(R (R Z7768 u64 64) u128 128),(R u117 Z2844 117),(R u117 Z2844 117)⟩,Z3858⟩⟩,⟨⟨⟨(R u65 Z208 65),(R Z4578 u106 106),(R u65 Z208 65),(R u65 Z208 65)⟩,⟨Z1315,(R Z5546 u106 106),Z1315,Z1315⟩,⟨(R Z2215 u47 47),(R (R Z6710 u64 64) u128 128),(R Z2215 u47 47),(R Z2215 u47 47)⟩,Z3094⟩,⟨⟨(R (R Z491 u78 78) u106 106),(R Z5081 u86 86),(R (R Z491 u78 78) u106 106),(R (R Z491 u78 78) u106 106)⟩,⟨(R u32 Z1511 32),(R Z5698 u120 120),(R u32 Z1511 32),(R u32 Z1511 32)⟩,⟨(R (R (R Z2475 u46 46) u47 47) u64 64),(R (R Z7106 u64 64) u128 128),(R (R (R Z2475 u46 46) u47 47) u64 64),(R (R (R Z2475 u46 46) u47 47) u64 64)⟩,Z3456⟩,⟨⟨(R u65 Z840 65),Z5205,(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z1782,(R Z5780 u106 106),Z1782,Z1782⟩,⟨(R u53 Z2725 53),(R (R Z7464 u16 16) u46 46),(R u53 Z2725 53),(R u53 Z2725 53)⟩,Z3716⟩,⟨⟨Z1093,Z5352,Z1093,Z1093⟩,⟨Z1975,Z5862,Z1975,Z1975⟩,⟨(R u57 Z2922 57),(R (R Z7826 u64 64) u128 128),(R u57 Z2922 57),(R u57 Z2922 57)⟩,Z3881⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z4211,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z1167,(R Z5390 u109 109),Z1167,Z1167⟩,⟨Z2029,(R Z6222 u47 47),Z2029,Z2029⟩,(R u57 Z2948 57)⟩,⟨⟨Z304,(R Z4643 u109 109),Z304,Z304⟩,⟨(R u91 Z1377 91),Z5566,(R u91 Z1377 91),(R u91 Z1377 91)⟩,⟨Z2245,Z6839,Z2245,Z2245⟩,(R Z3183 u46 46)⟩,⟨⟨(R u68 Z587 68),(R Z5137 u86 86),(R u68 Z587 68),(R u68 Z587 68)⟩,⟨(R u32 Z1562 32),Z5723,(R u32 Z1562 32),(R u32 Z1562 32)⟩,⟨(R u121 (R u117 Z2538 117) 121),(R Z7193 u16 16),(R u121 (R u117 Z2538 117) 121),(R u121 (R u117 Z2538 117) 121)⟩,Z3538⟩,⟨⟨(R Z942 u27 27),(R Z5268 u106 106),(R Z942 u27 27),(R Z942 u27 27)⟩,⟨(R u4 Z1838 4),Z5804,(R u4 Z1838 4),(R u4 Z1838 4)⟩,⟨(R u117 Z2752 117),(R (R Z7556 u64 64) u128 128),(R u117 Z2752 117),(R u117 Z2752 117)⟩,Z3775⟩⟩,⟨⟨⟨(R u4 (R u1 Z90 1) 4),Z4306,(R u4 (R u1 Z90 1) 4),(R u4 (R u1 Z90 1) 4)⟩,⟨(R u32 Z1200 32),(R Z5412 u120 120),(R u32 Z1200 32),(R u32 Z1200 32)⟩,⟨Z2061,(R (R (R Z6346 u16 16) u64 64) u128 128),Z2061,Z2061⟩,(R u57 Z3000 57)⟩,⟨⟨(R u68 Z371 68),Z4698,(R u68 Z371 68),(R u68 Z371 68)⟩,⟨Z1469,(R Z5582 u120 120),Z1469,Z1469⟩,⟨Z2287,(R (R Z6916 u64 64) u128 128),Z2287,Z2287⟩,Z3257⟩,⟨⟨(R (R Z651 u79 79) u109 109),(R (R Z5165 u86 86) u109 109),(R (R Z651 u79 79) u109 109),(R (R Z651 u79 79) u109 109)⟩,⟨(R (R u32 (R Z1630 u16 16) 32) u64 64),(R Z5747 u120 120),(R (R u32 (R Z1630 u16 16) 32) u64 64),(R (R u32 (R Z1630 u16 16) 32) u64 64)⟩,⟨Z2623,(R Z7340 u47 47),Z2623,Z2623⟩,Z3595⟩,⟨⟨(R u4 Z990 4),(R Z5287 u109 109),(R u4 Z990 4),(R u4 Z990 4)⟩,⟨(R u53 Z1888 53),(R Z5827 u109 109),(R u53 Z1888 53),(R u53 Z1888 53)⟩,⟨Z2806,(R (R Z7711 u64 64) u128 128),Z2806,Z2806⟩,Z3826⟩⟩,⟨⟨⟨(R u68 Z167 68),(R Z4515 u106 106),(R u68 Z167 68),(R u68 Z167 68)⟩,⟨(R u121 (R u91 Z1274 91) 121),(R Z5534 u109 109),(R u121 (R u91 Z1274 91) 121),(R u121 (R u91 Z1274 91) 121)⟩,⟨Z2138,(R (R Z6650 u64 64) u128 128),Z2138,Z2138⟩,Z3052⟩,⟨⟨(R u65 Z430 65),(R (R Z5063 u86 86) u106 106),(R u65 Z430 65),(R u65 Z430 65)⟩,⟨Z1499,Z5678,Z1499,Z1499⟩,⟨(R (R (R Z2399 u78 78) u106 106) u109 109),(R Z7068 u16 16),(R (R (R Z2399 u78 78) u106 106) u109 109),(R (R (R Z2399 u78 78) u106 106) u109 109)⟩,Z3355⟩,⟨⟨(R (R (R u15 Z729 15) u16 16) u47 47),(R (R Z5183 u86 86) u120 120),(R (R (R u15 Z729 15) u16 16) u47 47),(R (R (R u15 Z729 15) u16 16) u47 47)⟩,⟨Z1734,(R (R Z5767 u106 106) u109 109),Z1734,Z1734⟩,⟨Z2683,(R (R Z7440 u16 16) u46 46),Z2683,Z2683⟩,Z3674⟩,⟨⟨(R u53 Z1043 53),(R Z5307 u120 120),(R u53 Z1043 53),(R u53 Z1043 53)⟩,⟨Z1957,(R Z5849 u120 120),Z1957,Z1957⟩,⟨(R u117 Z2848 117),(R (R Z7786 u64 64) u128 128),(R u117 Z2848 117),(R u117 Z2848 117)⟩,Z3862⟩⟩,⟨⟨⟨(R u65 Z218 65),(R Z4585 u106 106),(R u65 Z218 65),(R u65 Z218 65)⟩,⟨Z1326,(R Z5550 u106 106),Z1326,Z1326⟩,⟨Z2220,(R Z6745 u47 47),Z2220,Z2220⟩,(R Z3101 u128 128)⟩,⟨⟨(R u15 Z506 15),(R Z5086 u86 86),(R u15 Z506 15),(R u15 Z506 15)⟩,⟨(R u32 Z1515 32),(R Z5704 u120 120),(R u32 Z1515 32),(R u32 Z1515 32)⟩,⟨Z2482,(R (R Z7117 u64 64) u128 128),Z2482,Z2482⟩,Z3465⟩,⟨⟨Z864,Z5230,Z864,Z864⟩,⟨Z1799,(R (R Z5784 u106 106) u120 120),Z1799,Z1799⟩,⟨(R u53 Z2731 53),(R (R (R Z7473 u16 16) u64 64) u128 128),(R u53 Z2731 53),(R u53 Z2731 53)⟩,Z3725⟩,⟨⟨Z1101,(R Z5359 u120 120),Z1101,Z1101⟩,⟨Z1984,Z5866,Z1984,Z1984⟩,⟨(R u57 Z2929 57),(R (R (R Z7841 u47 47) u64 64) u128 128),(R u57 Z2929 57),(R u57 Z2929 57)⟩,Z3885⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),(R Z4238 u120 120),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z1177,(R Z5395 u109 109),Z1177,Z1177⟩,⟨Z2040,(R Z6282 u47 47),Z2040,Z2040⟩,(R u57 Z2952 57)⟩,⟨⟨(R Z332 u79 79),Z4674,(R Z332 u79 79),(R Z332 u79 79)⟩,⟨(R u91 Z1390 91),Z5570,(R u91 Z1390 91),(R u91 Z1390 91)⟩,⟨Z2258,(R Z6860 u47 47),Z2258,Z2258⟩,(R Z3206 u128 128)⟩,⟨⟨Z599,(R (R Z5148 u86 86) u106 106),Z599,Z599⟩,⟨(R u15 Z1569 15),(R Z5729 u109 109),(R u15 Z1569 15),(R u15 Z1569 15)⟩,⟨Z2560,(R (R Z7271 u64 64) u128 128),Z2560,Z2560⟩,Z3550⟩,⟨⟨(R u91 Z958 91),(R Z5272 u106 106),(R u91 Z958 91),(R u91 Z958 91)⟩,⟨(R u68 Z1854 68),(R Z5813 u120 120),(R u68 Z1854 68),(R u68 Z1854 68)⟩,⟨(R u53 Z2756 53),Z7643,(R u53 Z2756 53),(R u53 Z2756 53)⟩,Z3782⟩⟩,⟨⟨⟨(R u68 (R u65 Z116 65) 68),Z4374,(R u68 (R u65 Z116 65) 68),(R u68 (R u65 Z116 65) 68)⟩,⟨(R (R (R Z1230 u86 86) u96 96) u120 120),Z5416,(R (R (R Z1230 u86 86) u96 96) u120 120),(R (R (R Z1230 u86 86) u96 96) u120 120)⟩,⟨(R Z2080 u120 120),(R (R Z6398 u64 64) u128 128),(R Z2080 u120 120),(R Z2080 u120 120)⟩,(R u57 Z3011 57)⟩,⟨⟨(R u68 Z378 68),Z4708,(R u68 Z378 68),(R u68 Z378 68)⟩,⟨Z1473,(R Z5653 u106 106),Z1473,Z1473⟩,⟨(R Z2292 u106 106),(R Z6936 u16 16),(R Z2292 u106 106),(R Z2292 u106 106)⟩,(R Z3261 u128 128)⟩,⟨⟨(R u14 Z669 14),(R (R Z5170 u86 86) u109 109),(R u14 Z669 14),(R u14 Z669 14)⟩,⟨(R u65 Z1689 65),Z5752,(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨Z2646,(R (R Z7369 u64 64) u128 128),Z2646,Z2646⟩,Z3615⟩,⟨⟨(R u68 Z1006 68),(R Z5291 u109 109),(R u68 Z1006 68),(R u68 Z1006 68)⟩,⟨(R u117 Z1907 117),(R Z5831 u109 109),(R u117 Z1907 117),(R u117 Z1907 117)⟩,⟨(R u53 Z2810 53),Z7733,(R u53 Z2810 53),(R u53 Z2810 53)⟩,Z3830⟩⟩,⟨⟨⟨(R u68 Z171 68),Z4546,(R u68 Z171 68),(R u68 Z171 68)⟩,⟨(R u121 Z1280 121),(R Z5538 u120 120),(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨(R Z2157 u46 46),(R Z6678 u47 47),(R Z2157 u46 46),(R Z2157 u46 46)⟩,(R Z3073 u64 64)⟩,⟨⟨(R u14 Z446 14),(R (R Z5069 u86 86) u120 120),(R u14 Z446 14),(R u14 Z446 14)⟩,⟨(R u32 (R u14 Z1503 14) 32),(R Z5685 u109 109),(R u32 (R u14 Z1503 14) 32),(R u32 (R u14 Z1503 14) 32)⟩,⟨Z2435,(R Z7073 u16 16),Z2435,Z2435⟩,Z3382⟩,⟨⟨(R (R (R Z807 u78 78) u79 79) u96 96),(R (R Z5189 u86 86) u120 120),(R (R (R Z807 u78 78) u79 79) u96 96),(R (R (R Z807 u78 78) u79 79) u96 96)⟩,⟨(R Z1760 u106 106),(R Z5772 u106 106),(R Z1760 u106 106),(R Z1760 u106 106)⟩,⟨(R Z2713 u120 120),(R (R Z7450 u16 16) u47 47),(R Z2713 u120 120),(R Z2713 u120 120)⟩,Z3684⟩,⟨⟨(R u117 Z1067 117),Z5312,(R u117 Z1067 117),(R u117 Z1067 117)⟩,⟨Z1965,Z5854,Z1965,Z1965⟩,⟨(R Z2881 u64 64),(R (R (R Z7795 u47 47) u64 64) u128 128),(R Z2881 u64 64),(R Z2881 u64 64)⟩,Z3873⟩⟩,⟨⟨⟨(R u14 Z237 14),Z4600,(R u14 Z237 14),(R u14 Z237 14)⟩,⟨Z1335,Z5554,Z1335,Z1335⟩,⟨Z2228,(R Z6775 u46 46),Z2228,Z2228⟩,(R u57 (R u53 Z3110 53) 57)⟩,⟨⟨(R Z541 u79 79),(R Z5108 u86 86),(R Z541 u79 79),(R Z541 u79 79)⟩,⟨(R u14 Z1519 14),(R Z5708 u106 106),(R u14 Z1519 14),(R u14 Z1519 14)⟩,⟨Z2489,Z7135,Z2489,Z2489⟩,Z3491⟩,⟨⟨Z885,(R Z5248 u106 106),Z885,Z885⟩,⟨Z1808,(R Z5788 u106 106),Z1808,Z1808⟩,⟨(R u117 Z2737 117),(R (R Z7480 u16 16) u47 47),(R u117 Z2737 117),(R u117 Z2737 117)⟩,Z3735⟩,⟨⟨Z1132,Z5370,Z1132,Z1132⟩,⟨Z2007,(R Z5871 u120 120),Z2007,Z2007⟩,⟨(R u121 Z2934 121),(R (R Z7848 u64 64) u128 128),(R u121 Z2934 121),(R u121 Z2934 121)⟩,(R Z4134 u86 86)⟩⟩⟩,⟨⟨⟨⟨(R u4 (R u1 Z37 1) 4),(R Z4273 u106 106),(R u4 (R u1 Z37 1) 4),(R u4 (R u1 Z37 1) 4)⟩,⟨Z1182,Z5400,Z1182,Z1182⟩,⟨Z2050,(R Z6314 u16 16),Z2050,Z2050⟩,(R u57 Z2956 57)⟩,⟨⟨(R u4 Z341 4),(R Z4680 u120 120),(R u4 Z341 4),(R u4 Z341 4)⟩,⟨Z1394,Z5574,Z1394,Z1394⟩,⟨Z2266,(R Z6874 u46 46),Z2266,Z2266⟩,Z3211⟩,⟨⟨(R u15 Z612 15),(R (R (R Z5153 u86 86) u106 106) u120 120),(R u15 Z612 15),(R u15 Z612 15)⟩,⟨Z1594,Z5735,Z1594,Z1594⟩,⟨Z2585,(R Z7294 u16 16),Z2585,Z2585⟩,Z3564⟩,⟨⟨(R u4 Z976 4),(R Z5276 u106 106),(R u4 Z976 4),(R u4 Z976 4)⟩,⟨(R u68 Z1862 68),(R (R Z5819 u109 109) u120 120),(R u68 Z1862 68),(R u68 Z1862 68)⟩,⟨(R u53 Z2760 53),(R (R Z7659 u64 64) u128 128),(R u53 Z2760 53),(R u53 Z2760 53)⟩,Z3787⟩⟩,⟨⟨⟨(R u4 Z158 4),(R Z4406 u120 120),(R u4 Z158 4),(R u4 Z158 4)⟩,⟨Z1235,(R Z5524 u109 109),Z1235,Z1235⟩,⟨(R u57 Z2086 57),(R (R Z6446 u64 64) u128 128),(R u57 Z2086 57),(R u57 Z2086 57)⟩,(R u121 Z3028 121)⟩,⟨⟨(R u1 Z395 1),(R Z4719 u120 120),(R u1 Z395 1),(R u1 Z395 1)⟩,⟨Z1479,(R (R Z5664 u106 106) u109 109),Z1479,Z1479⟩,⟨(R (R Z2318 u46 46) u47 47),(R Z7005 u46 46),(R (R Z2318 u46 46) u47 47),(R (R Z2318 u46 46) u47 47)⟩,Z3331⟩,⟨⟨(R (R u14 Z677 14) u46 46),(R Z5175 u86 86),(R (R u14 Z677 14) u46 46),(R (R u14 Z677 14) u46 46)⟩,⟨(R u65 Z1703 65),(R Z5759 u106 106),(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨Z2666,(R (R (R Z7394 u46 46) u64 64) u128 128),Z2666,Z2666⟩,Z3620⟩,⟨⟨(R u68 Z1013 68),Z5297,(R u68 Z1013 68),(R u68 Z1013 68)⟩,⟨Z1924,(R Z5835 u109 109),Z1924,Z1924⟩,⟨(R u53 Z2820 53),(R Z7744 u46 46),(R u53 Z2820 53),(R u53 Z2820 53)⟩,Z3837⟩⟩,⟨⟨⟨(R u1 Z176 1),(R Z4566 u106 106),(R u1 Z176 1),(R u1 Z176 1)⟩,⟨Z1310,(R Z5542 u106 106),Z1310,Z1310⟩,⟨Z2198,(R (R (R Z6698 u46 46) u64 64) u128 128),Z2198,Z2198⟩,Z3086⟩,⟨⟨Z464,(R Z5074 u86 86),Z464,Z464⟩,⟨Z1507,(R Z5689 u120 120),Z1507,Z1507⟩,⟨(R (R Z2451 u79 79) u109 109),Z7085,(R (R Z2451 u79 79) u109 109),(R (R Z2451 u79 79) u109 109)⟩,Z3451⟩,⟨⟨(R u1 Z814 1),(R Z5198 u106 106),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R Z1764 u106 106),(R Z5776 u106 106),(R Z1764 u106 106),(R Z1764 u106 106)⟩,⟨(R Z2717 u120 120),(R Z7456 u16 16),(R Z2717 u120 120),(R Z2717 u120 120)⟩,Z3696⟩,⟨⟨Z1082,Z5333,Z1082,Z1082⟩,⟨Z1971,(R Z5858 u120 120),Z1971,Z1971⟩,⟨(R u57 Z2917 57),(R (R (R Z7814 u46 46) u64 64) u128 128),(R u57 Z2917 57),(R u57 Z2917 57)⟩,Z3877⟩⟩,⟨⟨⟨(R (R Z275 u78 78) u86 86),Z4614,(R (R Z275 u78 78) u86 86),(R (R Z275 u78 78) u86 86)⟩,⟨Z1339,Z5558,Z1339,Z1339⟩,⟨Z2236,(R (R Z6789 u16 16) u46 46),Z2236,Z2236⟩,(R u121 (R u117 Z3136 117) 121)⟩,⟨⟨(R u4 Z561 4),(R Z5113 u86 86),(R u4 Z561 4),(R u4 Z561 4)⟩,⟨(R (R Z1549 u78 78) u96 96),(R Z5714 u106 106),(R (R Z1549 u78 78) u96 96),(R (R Z1549 u78 78) u96 96)⟩,⟨Z2498,(R (R Z7151 u64 64) u128 128),Z2498,Z2498⟩,Z3501⟩,⟨⟨Z914,Z5257,Z914,Z914⟩,⟨Z1817,(R (R Z5792 u109 109) u120 120),Z1817,Z1817⟩,⟨(R u117 Z2741 117),(R (R (R (R Z7487 u16 16) u47 47) u64 64) u128 128),(R u117 Z2741 117),(R u117 Z2741 117)⟩,Z3741⟩,⟨⟨Z1153,(R Z5375 u106 106),Z1153,Z1153⟩,⟨Z2013,(R (R Z6026 u64 64) u128 128),Z2013,Z2013⟩,(R u121 Z2939 121),(R (R Z4158 u86 86) u109 109)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p24211 ok24211)
