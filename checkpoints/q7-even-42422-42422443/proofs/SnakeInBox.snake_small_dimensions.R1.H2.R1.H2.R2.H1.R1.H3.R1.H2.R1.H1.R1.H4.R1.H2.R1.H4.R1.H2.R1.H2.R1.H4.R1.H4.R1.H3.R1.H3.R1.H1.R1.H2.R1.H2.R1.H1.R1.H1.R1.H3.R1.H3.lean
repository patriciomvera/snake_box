import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H3_R1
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
private def s38214 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 3440941) (lf 6789149506826970382372) (lf 90117)) (node (lf 1035920284480454790) (lf 927853682350473292) (lf 1035920284480454790) (lf 1035920284480454790)) (node (lf 7047094345) (lf 963872580610506796) (lf 7047094345) (lf 7047094345)) (node (lf 13208400242012120989734) (lf 1022413883576811558) (lf 13208400242012120989734) (lf 13208400242012120989734))) (node (node (lf 1646725) (lf 3342685) (lf 104465416306736) (lf 1646725)) (node (lf 96218744414351) (lf 11678236718) (lf 96218744414351) (lf 96218744414351)) (node (lf 12322920481182758551566) (lf 9371954891426951331886) (lf 12322920481182758551566) (lf 12322920481182758551566)) (node (lf 7315497005) (lf 7010429357724455305228) (lf 7315497005) (lf 7315497005))) (node (node (lf 14027071633) (lf 1294471) (lf 8560226107782356140102) (lf 14027071633)) (node (lf 9002857885867424645268) (lf 131955086458956) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 64327672045589) (lf 9150512914241415659596) (lf 64327672045589) (lf 64327672045589)) (node (lf 991349) (lf 7010591488410552565774) (lf 991349) (lf 991349))) (node (node (lf 102815008776331) (lf 112159112134700) (lf 102815008776331) (lf 102815008776331)) (node (lf 12819226783) (lf 102265185271866) (lf 12819226783) (lf 12819226783)) (node (lf 68725987057741) (lf 1022418279878557708) (lf 68725987057741) (lf 68725987057741)) (node (lf 139104597410012) (lf 90170020102166) (lf 139104597410012) (lf 139104597410012)))) (node (node (node (lf 1138823) (lf 3473719) (lf 101166076067876) (lf 1138823)) (node (lf 12416524455) (lf 1080977169192976462) (lf 12416524455) (lf 12416524455)) (node (lf 13758980291) (lf 131948912214060) (lf 13758980291) (lf 13758980291)) (node (lf 7584161865) (lf 936845487771353136) (lf 7584161865) (lf 7584161865))) (node (node (lf 13624254603) (lf 3424615) (lf 8117423177522647384120) (lf 13624254603)) (node (lf 11216124826914660876304) (lf 13690830892) (lf 11216124826914660876304) (lf 11216124826914660876304)) (node (lf 62127843434569) (lf 927840484922605620) (lf 62127843434569) (lf 62127843434569)) (node (lf 17114734831) (lf 7969732107153134878732) (lf 17114734831) (lf 17114734831))) (node (node (lf 14161240211) (lf 13825531982) (lf 14161240211) (lf 14161240211)) (node (lf 8120639513) (lf 16643981396) (lf 8120639513) (lf 8120639513)) (node (lf 12618104419007622332438) (lf 9371981929517390020684) (lf 12618104419007622332438) (lf 12618104419007622332438)) (node (lf 8121147479) (lf 127552879132686) (lf 8121147479) (lf 8121147479))) (node (node (lf 10671579287) (lf 138547391594540) (lf 10671579287) (lf 10671579287)) (node (lf 12685025441) (lf 963883580558852174) (lf 12685025441) (lf 12685025441)) (node (lf 17114603727) (lf 1022399588717477908) (lf 17114603727) (lf 17114603727)) (node (lf 3416479) (lf 107762206408726) (lf 3416479) (lf 3416479)))) (node (node (node (lf 1155205) (lf 3342661) (lf 114360215797796) (lf 1155205)) (node (lf 12550758539) (lf 136347495596039) (lf 12550758539) (lf 12550758539)) (node (lf 100344827939109294114947140) (lf 1135043453861691436) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 1117020816129196200) (lf 1044959920737026108) (lf 1117020816129196200) (lf 1117020816129196200))) (node (node (lf 9961448974183116652550) (lf 3391859) (lf 8117423179721670639676) (lf 9961448974183116652550)) (node (lf 12550824099) (lf 123156980039726) (lf 12550824099) (lf 12550824099)) (node (lf 132505178595473) (lf 8855473082258443518004) (lf 132505178595473) (lf 132505178595473)) (node (lf 132507192074449) (lf 104463000387596) (lf 132507192074449) (lf 132507192074449))) (node (node (lf 711652314142883974) (lf 16644087928) (lf 711652314142883974) (lf 711652314142883974)) (node (lf 94905178115550791936065562) (lf 138553901154406) (lf 94905178115550791936065562) (lf 94905178115550791936065562)) (node (lf 53332287348809) (lf 1080987063388209236) (lf 53332287348809) (lf 53332287348809)) (node (lf 66527500640313) (lf 8117306064141126238228) (lf 66527500640313) (lf 66527500640313))) (node (node (lf 10805829785) (lf 1116988374025961518) (lf 10805829785) (lf 10805829785)) (node (lf 5704818755) (lf 1135030262003892320) (lf 5704818755) (lf 5704818755)) (node (lf 53332555800609) (lf 1022421579084578838) (lf 53332555800609) (lf 53332555800609)) (node (lf 3162383) (lf 120956614574106) (lf 3162383) (lf 3162383)))) (node (node (node (lf 335877) (lf 3244369) (lf 7674701309857208188966) (lf 335877)) (node (lf 1433647) (lf 1117015860944044039) (lf 1433647) (lf 1433647)) (node (lf 121509793800333) (lf 9150422825756193669166) (lf 121509793800333) (lf 121509793800333)) (node (lf 1958091) (lf 15235416144) (lf 1958091) (lf 1958091))) (node (node (lf 3288473615) (lf 3441021) (lf 107764890763326) (lf 3288473615)) (node (lf 93091568025198314593222676) (lf 139650057355316) (lf 93091568025198314593222676) (lf 93091568025198314593222676)) (node (lf 1761491) (lf 9371873833230728282170) (lf 1761491) (lf 1761491)) (node (lf 974899) (lf 6493974567954688507918) (lf 974899) (lf 974899))) (node (node (lf 10268893333) (lf 102265185673274) (lf 10268893333) (lf 10268893333)) (node (lf 68723570860077) (lf 810743601041932334) (lf 68723570860077) (lf 68723570860077)) (node (lf 1117015867454570696) (lf 9372081014206750490710) (lf 1117015867454570696) (lf 1117015867454570696)) (node (lf 9187586568371679461560) (lf 7231979442191768993812) (lf 9187586568371679461560) (lf 9187586568371679461560))) (node (node (lf 1351717) (lf 1144013269854748677) (lf 1351717) (lf 1351717)) (node (lf 127008023044291) (lf 1008901980485435436) (lf 127008023044291) (lf 127008023044291)) (node (lf 123709622460577) (lf 1022425977802244128) (lf 123709622460577) (lf 123709622460577)) (node (lf 3326231) (lf 101165807632416) (lf 3326231) (lf 3326231))))) (node (node (node (node (lf 155655) (lf 3440943) (lf 8560036937906308562980) (lf 155655)) (node (lf 2751782949) (lf 1008918475643289676) (lf 2751782949) (lf 2751782949)) (node (lf 14564270279) (lf 1144016568389681196) (lf 14564270279) (lf 14564270279)) (node (lf 135805189808295) (lf 1022425978204897318) (lf 135805189808295) (lf 135805189808295))) (node (node (lf 1384601) (lf 3440993) (lf 114361021104176) (lf 1384601)) (node (lf 8781505959783715651750) (lf 13825720398) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 16040730831) (lf 9372062977818008420398) (lf 16040730831) (lf 16040730831)) (node (lf 1957999) (lf 82472767504396) (lf 1957999) (lf 1957999))) (node (node (lf 1812111379) (lf 11678031918) (lf 8117540284307098763344) (lf 1812111379)) (node (lf 4228325399) (lf 13825114190) (lf 4228325399) (lf 4228325399)) (node (lf 102762974708232082422267924) (lf 1035940071327039564) (lf 102762974708232082422267924) (lf 102762974708232082422267924)) (node (lf 8389566549) (lf 7969840194643703595022) (lf 8389566549) (lf 8389566549))) (node (node (lf 12550627467) (lf 113254932512775) (lf 12550627467) (lf 12550627467)) (node (lf 140200551866543) (lf 1080966175754420282) (lf 140200551866543) (lf 140200551866543)) (node (lf 15101305037) (lf 1044959917515800588) (lf 15101305037) (lf 15101305037)) (node (lf 1139544861982818492) (lf 91269531746326) (lf 1139544861982818492) (lf 1139544861982818492)))) (node (node (node (lf 1204363) (lf 3309881) (lf 7969840206738331500580) (lf 1204363)) (node (lf 15637749925) (lf 1144027563506122759) (lf 15637749925) (lf 15637749925)) (node (lf 1663171) (lf 1008923970718318636) (lf 1663171) (lf 1663171)) (node (lf 66528037642281) (lf 11812167728) (lf 66528037642281) (lf 66528037642281))) (node (node (lf 11476885643) (lf 3391851) (lf 8117450199120411656248) (lf 11476885643)) (node (lf 132503030849681) (lf 15033172012) (lf 132503030849681) (lf 132503030849681)) (node (lf 101553310987325458780586000) (lf 1035926877187506228) (lf 101553310987325458780586000) (lf 101553310987325458780586000)) (node (lf 16040911055) (lf 8560036924712169029644) (lf 16040911055) (lf 16040911055))) (node (node (lf 10182836929063844724740) (lf 14362386518) (lf 10182836929063844724740) (lf 10182836929063844724740)) (node (lf 12416622745) (lf 126458199326806) (lf 12416622745) (lf 12416622745)) (node (lf 16577667287) (lf 1008919572671791182) (lf 16577667287) (lf 16577667287)) (node (lf 1040503) (lf 82473304375316) (lf 1040503) (lf 1040503))) (node (node (lf 105014031999119) (lf 837765192095219717) (lf 105014031999119) (lf 105014031999119)) (node (lf 104466222612640) (lf 123155906297940) (lf 104466222612640) (lf 104466222612640)) (node (lf 2089175) (lf 1022418280415428628) (lf 2089175) (lf 2089175)) (node (lf 3383707) (lf 120956346138646) (lf 3383707) (lf 3383707)))) (node (node (node (lf 122887) (lf 3342663) (lf 127554355527716) (lf 122887)) (node (lf 33538124898317) (lf 1008923973335646294) (lf 33538124898317) (lf 33538124898317)) (node (lf 114912724082885) (lf 7527082325669036064814) (lf 114912724082885) (lf 114912724082885)) (node (lf 1007725) (lf 1044959920871243838) (lf 1007725) (lf 1007725))) (node (node (lf 96217938927759) (lf 3539315) (lf 107764756545596) (lf 96217938927759)) (node (lf 31339638579237) (lf 138550143057966) (lf 31339638579237) (lf 31339638579237)) (node (lf 123709085556881) (lf 7600977394952135344186) (lf 123709085556881) (lf 123709085556881)) (node (lf 132507057660081) (lf 114358605185036) (lf 132507057660081) (lf 132507057660081))) (node (node (lf 963857191810515078) (lf 16912523388) (lf 963857191810515078) (lf 963857191810515078)) (node (lf 103916399648939) (lf 139654083887216) (lf 103916399648939) (lf 103916399648939)) (node (lf 66526963769429) (lf 1135039055815114836) (lf 66526963769429) (lf 66526963769429)) (node (lf 113643491687329514818043960) (lf 7010555462912068419604) (lf 113643491687329514818043960) (lf 113643491687329514818043960))) (node (node (lf 15100813457) (lf 837768495663366196) (lf 15100813457) (lf 15100813457)) (node (lf 97926090784102505085681668) (lf 1144040759793533030) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 1585320401323098144) (lf 1022438071759241238) (lf 1585320401323098144) (lf 1585320401323098144)) (node (lf 3326223) (lf 7010501426313609642016) (lf 3326223) (lf 3326223)))) (node (node (node (lf 598033) (lf 3424597) (lf 104464745218086) (lf 598033)) (node (lf 26941189316623) (lf 1117019160351539302) (lf 26941189316623) (lf 26941189316623)) (node (lf 8117504253868195217548) (lf 8486421103894734667822) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 1663147) (lf 15235481688) (lf 1663147) (lf 1663147))) (node (node (lf 5435957261) (lf 3359103) (lf 8560262132181328658494) (lf 5435957261)) (node (lf 99517816152213) (lf 117660227125306) (lf 99517816152213) (lf 99517816152213)) (node (lf 1728659) (lf 1144016568389894202) (lf 1728659) (lf 1728659)) (node (lf 2007267) (lf 6125057700878335901710) (lf 2007267) (lf 2007267))) (node (node (lf 10805780629) (lf 131951999623280) (lf 10805780629) (lf 10805780629)) (node (lf 16980091067) (lf 963865988372807726) (lf 16980091067) (lf 16980091067)) (node (lf 9150593986187843141784) (lf 9372026976508780085344) (lf 9150593986187843141784) (lf 9150593986187843141784)) (node (lf 1040507) (lf 104463537258516) (lf 1040507) (lf 1040507))) (node (node (lf 92370051022980) (lf 927843786745823290) (lf 92370051022980) (lf 92370051022980)) (node (lf 8486466154191170060422) (lf 918833285130780716) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 1859747) (lf 15235022880) (lf 1859747) (lf 1859747)) (node (lf 3277083) (lf 103364830920736) (lf 3277083) (lf 3277083))))) (node (node (node (node (lf 548875) (lf 3244337) (lf 8560081973902582349860) (lf 548875)) (node (lf 3288670245) (lf 1117004866834595916) (lf 3288670245) (lf 3288670245)) (node (lf 15638012101) (lf 1080976068271767596) (lf 15638012101) (lf 15638012101)) (node (lf 9076870067985174806694) (lf 15235072038) (lf 9076870067985174806694) (lf 9076870067985174806694))) (node (node (lf 1138699) (lf 3375461) (lf 7010609525898806263864) (lf 1138699)) (node (lf 8781505959233624260750) (lf 15436333158) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 13893165199) (lf 8855274923874838855732) (lf 13893165199) (lf 13893165199)) (node (lf 7584210991) (lf 7674566187574735667212) (lf 7584210991) (lf 7584210991))) (node (node (lf 10134659219) (lf 12080701492) (lf 120960775323736) (lf 10134659219)) (node (lf 11437512784544570687526) (lf 131955220676686) (lf 11437512784544570687526) (lf 11437512784544570687526)) (node (lf 48934106587159) (lf 1144026463994544204) (lf 48934106587159) (lf 48934106587159)) (node (lf 7852433461) (lf 8560145012202737745934) (lf 7852433461) (lf 7852433461))) (node (node (lf 10805829787) (lf 123154228576300) (lf 10805829787) (lf 10805829787)) (node (lf 12819341497) (lf 112160789921868) (lf 12819341497) (lf 12819341497)) (node (lf 138553499295948) (lf 1022408384407977998) (lf 138553499295948) (lf 138553499295948)) (node (lf 1720444884832141374) (lf 101165136543766) (lf 1720444884832141374) (lf 1720444884832141374)))) (node (node (node (lf 1597587) (lf 3473723) (lf 7674701308757696561188) (lf 1597587)) (node (lf 1400875) (lf 117653516222471) (lf 1400875) (lf 1400875)) (node (lf 51132458688581) (lf 1144031961552699436) (lf 51132458688581) (lf 51132458688581)) (node (lf 132506789404841) (lf 1022435875017654328) (lf 132506789404841) (lf 132506789404841))) (node (node (lf 9887652990688889487364) (lf 3285391) (lf 118759604551736) (lf 9887652990688889487364)) (node (lf 1466419) (lf 16912449580) (lf 1466419) (lf 1466419)) (node (lf 114912858317001) (lf 1144013269855010868) (lf 114912858317001) (lf 114912858317001)) (node (lf 16040714415) (lf 7010591487311040937996) (lf 16040714415) (lf 16040714415))) (node (node (lf 810731505810817156) (lf 15033491552) (lf 810731505810817156) (lf 810731505810817156)) (node (lf 1116994424494424216) (lf 139652339056726) (lf 1116994424494424216) (lf 1116994424494424216)) (node (lf 14430134423) (lf 9371954909019137376334) (lf 14430134423) (lf 14430134423)) (node (lf 17114800375) (lf 6936696429023057936404) (lf 17114800375) (lf 17114800375))) (node (node (lf 7010483411371519295630) (lf 927837189676056622) (lf 7010483411371519295630) (lf 7010483411371519295630)) (node (lf 1597507) (lf 138549069316180) (lf 1597507) (lf 1597507)) (node (lf 2089119) (lf 1044959918052671508) (lf 2089119) (lf 2089119)) (node (lf 3260681) (lf 96767358402586) (lf 3260681) (lf 3260681)))) (node (node (node (lf 1171591) (lf 3490125) (lf 7231952430489609371686) (lf 1171591)) (node (lf 59927477755949) (lf 1117010364258517078) (lf 59927477755949) (lf 59927477755949)) (node (lf 121509793849485) (lf 8264952088618760306734) (lf 121509793849485) (lf 121509793849485)) (node (lf 909355) (lf 1022431477910601798) (lf 909355) (lf 909355))) (node (node (lf 6420178585566483398790) (lf 3424633) (lf 114361826410556) (lf 6420178585566483398790)) (node (lf 33538930286613) (lf 113261777895476) (lf 33538930286613) (lf 33538930286613)) (node (lf 8855446076609906966728) (lf 8855355991966666555450) (lf 8855446076609906966728) (lf 8855446076609906966728)) (node (lf 8892402629997261095088) (lf 7010429358823966933006) (lf 8892402629997261095088) (lf 8892402629997261095088))) (node (node (lf 3825410071) (lf 17046741118) (lf 3825410071) (lf 3825410071)) (node (lf 855787295844221098) (lf 95668115193900) (lf 855787295844221098) (lf 855787295844221098)) (node (lf 103972048106303450790821912) (lf 1144052852273938516) (lf 103972048106303450790821912) (lf 103972048106303450790821912)) (node (lf 136905775325369) (lf 7231952420594004721684) (lf 136905775325369) (lf 136905775325369))) (node (node (lf 3422855203) (lf 98964972666932) (lf 3422855203) (lf 3422855203)) (node (lf 112163609419908) (lf 1144050655398183032) (lf 112163609419908) (lf 112163609419908)) (node (lf 15101305041) (lf 1022420479841370138) (lf 15101305041) (lf 15101305041)) (node (lf 3277077) (lf 6789194540624220913696) (lf 3277077) (lf 3277077)))) (node (node (node (lf 1106053) (lf 3424599) (lf 118758396592166) (lf 1106053)) (node (lf 91277957943849737030778894) (lf 1144040758250029158) (lf 91277957943849737030778894) (lf 91277957943849737030778894)) (node (lf 8707854109071898083468) (lf 9298086850338686091310) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 8389533805) (lf 5903597691702104670220) (lf 8389533805) (lf 8389533805))) (node (node (lf 9731956877) (lf 3473791) (lf 7674737355146901635140) (lf 9731956877)) (node (lf 134702591025317) (lf 136351925076026) (lf 134702591025317) (lf 134702591025317)) (node (lf 51132995624981) (lf 8855446063959214129210) (lf 51132995624981) (lf 51132995624981)) (node (lf 2023635) (lf 8560027918612425900046) (lf 2023635) (lf 2023635))) (node (node (lf 14563942553) (lf 95666437472300) (lf 14563942553) (lf 14563942553)) (node (lf 1564735) (lf 837768497341087796) (lf 1564735) (lf 1564735)) (node (lf 1810587) (lf 9372026979807314968678) (lf 1810587) (lf 1810587)) (node (lf 14020088513050675347516) (lf 118757188632596) (lf 14020088513050675347516) (lf 14020088513050675347516))) (node (node (lf 1368103) (lf 963872580610506759) (lf 1368103) (lf 1368103)) (node (lf 4899528773) (lf 1008905279020367916) (lf 4899528773) (lf 4899528773)) (node (lf 1603345246266916900) (lf 1022420480512458788) (lf 1603345246266916900) (lf 1603345246266916900)) (node (lf 3277089) (lf 7674728328156437577760) (lf 3277089) (lf 3277089))))) (node (node (node (node (lf 1138821) (lf 3473717) (lf 7231952429390097743908) (lf 1138821)) (node (lf 7046832169) (lf 1144026464598868044) (lf 7046832169) (lf 7046832169)) (node (lf 1663051) (lf 1008919572671741996) (lf 1663051) (lf 1663051)) (node (lf 7047274569) (lf 1022421580829409328) (lf 7047274569) (lf 7047274569))) (node (node (lf 2885804043) (lf 3506533) (lf 103366441533496) (lf 2885804043)) (node (lf 62125695672361) (lf 17046945918) (lf 62125695672361) (lf 62125695672361)) (node (lf 44535523156041) (lf 8265060178308352278580) (lf 44535523156041) (lf 44535523156041)) (node (lf 8523735119) (lf 7010501415318493364236) (lf 8523735119) (lf 8523735119))) (node (node (lf 10403111059) (lf 12483354682) (lf 10403111059) (lf 10403111059)) (node (lf 3825639465) (lf 14362001492) (lf 3825639465) (lf 3825639465)) (node (lf 12618104419557713788998) (lf 9371954907919625748556) (lf 12618104419557713788998) (lf 12618104419557713788998)) (node (lf 138555110105268) (lf 108861181181966) (lf 138555110105268) (lf 138555110105268))) (node (node (lf 105014166282383) (lf 126452897726508) (lf 105014166282383) (lf 105014166282383)) (node (lf 12819308705) (lf 1080976071359070284) (lf 12819308705) (lf 12819308705)) (node (lf 1843359) (lf 1022425976594284558) (lf 1843359) (lf 1843359)) (node (lf 3162371) (lf 7231979443291280621590) (lf 3162371) (lf 3162371)))) (node (node (node (lf 106501) (lf 3547567) (lf 7969876235535350530084) (lf 106501)) (node (lf 11745452195) (lf 126452763508820) (lf 11745452195) (lf 11745452195)) (node (lf 44535388872717) (lf 1117019159478976556) (lf 44535388872717) (lf 44535388872717)) (node (lf 136905372803241) (lf 1022424880169648188) (lf 136905372803241) (lf 136905372803241))) (node (node (lf 918813498284261508) (lf 3457393) (lf 7231979464182001549372) (lf 918813498284261508)) (node (lf 417811) (lf 112161863598126) (lf 417811) (lf 417811)) (node (lf 123709085573321) (lf 8486511179185817124916) (lf 123709085573321) (lf 123709085573321)) (node (lf 13577312605488510992464) (lf 103363488743436) (lf 13577312605488510992464) (lf 13577312605488510992464))) (node (node (lf 98966248267908) (lf 16107044869) (lf 98966248267908) (lf 98966248267908)) (node (lf 34638576115739) (lf 138553498501216) (lf 34638576115739) (lf 34638576115739)) (node (lf 9076770979996205891734) (lf 1117010363385823316) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 17114783959) (lf 7010501419716539875348) (lf 17114783959) (lf 17114783959))) (node (node (lf 158336117121048) (lf 1008901983103090734) (lf 158336117121048) (lf 158336117121048)) (node (lf 14161584323) (lf 1117010365936238678) (lf 14161584323) (lf 14161584323)) (node (lf 17114456223) (lf 1022408384944848918) (lf 17114456223) (lf 17114456223)) (node (lf 3195149) (lf 104463939911706) (lf 3195149) (lf 3195149)))) (node (node (node (lf 57349) (lf 3457359) (lf 7010609516003201613862) (lf 57349)) (node (lf 90673421238059478307651620) (lf 1144031962157006934) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (node (lf 130306960662733) (lf 837765193840148526) (lf 130306960662733) (lf 130306960662733)) (node (lf 1941731) (lf 15235334214) (lf 1941731) (lf 1941731))) (node (node (lf 7600842271574514024582) (lf 3219847) (lf 127555966140476) (lf 7600842271574514024582)) (node (lf 64324987297813) (lf 126455917625396) (lf 64324987297813) (lf 64324987297813)) (node (lf 8855446076609906933904) (lf 7896134307331279798330) (lf 8855446076609906933904) (lf 8855446076609906933904)) (node (lf 974965) (lf 6936651389728249266190) (lf 974965) (lf 974965))) (node (node (lf 5972893717) (lf 10604306476) (lf 5972893717) (lf 5972893717)) (node (lf 855786745484361882) (lf 10603888684) (lf 855786745484361882) (lf 855786745484361882)) (node (lf 136903762043081) (lf 9298194958719975735382) (lf 136903762043081) (lf 136903762043081)) (node (lf 136904835801273) (lf 101165002326036) (lf 136904835801273) (lf 136904835801273))) (node (node (lf 11476983971) (lf 1080962875541815348) (lf 11476983971) (lf 11476983971)) (node (lf 98531217785703672605851654) (lf 918829986595848236) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 15101206689) (lf 1022413883174158368) (lf 15101206689) (lf 15101206689)) (node (lf 3211543) (lf 6936804522011184791584) (lf 3211543) (lf 3211543)))) (node (node (node (lf 1646727) (lf 3211609) (lf 7969840213335401267248) (lf 1646727)) (node (lf 97318524477583) (lf 1144050653854679160) (lf 97318524477583) (lf 97318524477583)) (node (lf 44535523106831) (lf 8265105211006091182126) (lf 44535523106831) (lf 44535523106831)) (node (lf 893005) (lf 7674485122781442850828) (lf 893005) (lf 893005))) (node (node (lf 10805715085) (lf 131950455947269) (lf 114362363281476) (lf 10805715085)) (node (lf 9002857885867424759972) (lf 13690896460) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 64327403610181) (lf 9298276008120105762874) (lf 64327403610181) (lf 64327403610181)) (node (lf 1728691) (lf 91268994875406) (lf 1728691) (lf 1728691))) (node (node (lf 1270046982567772170) (lf 98965106622508) (lf 1270046982567772170) (lf 1270046982567772170)) (node (lf 8523341871) (lf 1135006072748081204) (lf 8523341871) (lf 8523341871)) (node (lf 120960373571738) (lf 9372081032898448162936) (lf 120960373571738) (lf 120960373571738)) (node (lf 14020088509751603462204) (lf 6936696430122569564182) (lf 14020088509751603462204) (lf 14020088509751603462204))) (node (node (lf 127005338443943) (lf 1135009369605242938) (lf 127005338443943) (lf 127005338443943)) (node (lf 5436416069) (lf 1144013269854748716) (lf 5436416069) (lf 5436416069)) (node (lf 57731273252903) (lf 1022431475628900388) (lf 57731273252903) (lf 57731273252903)) (node (lf 3309861) (lf 114359947362336) (lf 3309861) (lf 3309861)))))) (node (node (node (node (node (lf 155653) (lf 3457325) (lf 6936723459416915230756) (lf 155653)) (node (lf 1035923583082487942) (lf 927853682484691020) (lf 1035923583082487942) (lf 1035923583082487942)) (node (lf 7047159881) (lf 1008908577555300396) (lf 7047159881) (lf 7047159881)) (node (lf 135805324288167) (lf 1022418281623388198) (lf 135805324288167) (lf 135805324288167))) (node (node (lf 1253521) (lf 3318163) (lf 7674728336952530599984) (lf 1253521)) (node (lf 105015105872015) (lf 12080889908) (lf 105015105872015) (lf 105015105872015)) (node (lf 114912858300559) (lf 9298194936729743179822) (lf 114912858300559) (lf 114912858300559)) (node (lf 16980517101) (lf 7674512144379207122956) (lf 16980517101) (lf 16980517101))) (node (node (lf 14027202705) (lf 360453) (lf 114362497499206) (lf 14027202705)) (node (lf 4228325427) (lf 136353133035596) (lf 4228325427) (lf 4228325427)) (node (lf 64327135043605) (lf 9371873843126332932172) (lf 64327135043605) (lf 64327135043605)) (node (lf 8121131093) (lf 8560117990604973473806) (lf 8121131093) (lf 8121131093))) (node (node (lf 10671579275) (lf 112155286667271) (lf 10671579275) (lf 10671579275)) (node (lf 17114325167) (lf 963872585442574394) (lf 17114325167) (lf 17114325167)) (node (lf 68725718556749) (lf 1022420478901846028) (lf 68725718556749) (lf 68725718556749)) (node (lf 139104597409980) (lf 6936723451720333836310) (lf 139104597409980) (lf 139104597409980)))) (node (node (node (lf 1204359) (lf 3211577) (lf 7010609514903689986084) (lf 1204359)) (node (lf 15637749927) (lf 1080977169327194190) (lf 15637749927) (lf 15637749927)) (node (lf 1679563) (lf 136347495596076) (lf 1679563) (lf 1679563)) (node (lf 7584161833) (lf 1022435874480783408) (lf 7584161833) (lf 7584161833))) (node (node (lf 10403045515) (lf 3457383) (lf 8560145035292481929272) (lf 10403045515)) (node (lf 11879702697) (lf 13825065004) (lf 11879702697) (lf 11879702697)) (node (lf 62128917192783) (lf 8265069185507607035956) (lf 62128917192783) (lf 62128917192783)) (node (lf 16175194319) (lf 90169349013516) (lf 16175194319) (lf 16175194319))) (node (node (lf 7748434236364146507923) (lf 688133) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 66524279119913) (lf 16912449620) (lf 66524279119913) (lf 66524279119913)) (node (lf 14564384979) (lf 9298239989218691383372) (lf 14564384979) (lf 14564384979)) (node (lf 991351) (lf 5903633724897170210836) (lf 991351) (lf 991351))) (node (node (lf 105014032031887) (lf 139646903238700) (lf 105014032031887) (lf 105014032031887)) (node (lf 12416589985) (lf 1008919576832639054) (lf 12416589985) (lf 12416589985)) (node (lf 15101190303) (lf 1022405086275698708) (lf 15101190303) (lf 15101190303)) (node (lf 3482023) (lf 7969885235038023893014) (lf 3482023) (lf 3482023)))) (node (node (node (lf 1220741) (lf 3162439) (lf 118758262374436) (lf 1220741)) (node (lf 837765199679471754) (lf 136348502523988) (lf 837765199679471754) (lf 837765199679471754)) (node (lf 100344237589254090412032012) (lf 1144050653250650156) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (node (lf 9150666052579047833768) (lf 15235252284) (lf 9150666052579047833768) (lf 9150666052579047833768))) (node (node (lf 9961593089371192508422) (lf 3424627) (lf 8560145037491505184828) (lf 9961593089371192508422)) (node (lf 12550824083) (lf 126455514972206) (lf 12550824083) (lf 12550824083)) (node (lf 123709085556937) (lf 9371981916323250487348) (lf 123709085556937) (lf 123709085556937)) (node (lf 132507192074417) (lf 8560172032700990390284) (lf 132507192074417) (lf 132507192074417))) (node (node (lf 7895918115861830975622) (lf 16643981319) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 94905178124557991190806554) (lf 139653412798566) (lf 94905178124557991190806554) (lf 94905178124557991190806554)) (node (lf 66526963769431) (lf 1135030259721961556) (lf 66526963769431) (lf 66526963769431)) (node (lf 13872496543863466164312) (lf 90169885884436) (lf 13872496543863466164312) (lf 13872496543863466164312))) (node (node (lf 10805829777) (lf 1135002772535476270) (lf 10805829777) (lf 10805829777)) (node (lf 46734412161093) (lf 1144037461258649696) (lf 46734412161093) (lf 46734412161093)) (node (lf 53332555735073) (lf 1022425977131155478) (lf 53332555735073) (lf 53332555735073)) (node (lf 3211535) (lf 127553684439066) (lf 3211535) (lf 3211535)))) (node (node (node (lf 598021) (lf 3260753) (lf 7969849215037097885734) (lf 598021)) (node (lf 26941189349415) (lf 1144037459715145824) (lf 26941189349415) (lf 26941189349415)) (node (lf 130305886822541) (lf 9297996778346138517550) (lf 130305886822541) (lf 130305886822541)) (node (lf 1958059) (lf 13959651408) (lf 1958059) (lf 1958059))) (node (node (lf 5435957263) (lf 3473789) (lf 7969885257028256448574) (lf 5435957263)) (node (lf 103916265447603) (lf 112162668904506) (lf 103916265447603) (lf 103916265447603)) (node (lf 14430134467) (lf 1008908577555513402) (lf 14430134467) (lf 14430134467)) (node (lf 679987) (lf 6936696425724523053070) (lf 679987) (lf 679987))) (node (node (lf 10805780631) (lf 10604290132) (lf 10805780631) (lf 10805780631)) (node (lf 68723570810925) (lf 918829992099020846) (lf 68723570810925) (lf 68723570810925)) (node (lf 1008925627905540248) (lf 9298194964217533874272) (lf 1008925627905540248) (lf 1008925627905540248)) (node (lf 1121531562716496056) (lf 7305766418486741418004) (lf 1121531562716496056) (lf 1121531562716496056))) (node (node (lf 3557105701) (lf 1144013270325116980) (lf 3557105701) (lf 3557105701)) (node (lf 127008023109831) (lf 1135002771930857516) (lf 127008023109831) (lf 127008023109831)) (node (lf 1013430876934635680) (lf 1022431475360464928) (lf 1013430876934635680) (lf 1013430876934635680)) (node (lf 3162395) (lf 7010609512704666730528) (lf 3162395) (lf 3162395))))) (node (node (node (node (lf 286727) (lf 3457327) (lf 91270471270436) (lf 286727)) (node (lf 3288670247) (lf 1035940073407561804) (lf 3288670247) (lf 3288670247)) (node (lf 15638012103) (lf 112155823800364) (lf 15638012103) (lf 15638012103)) (node (lf 9076870068535266394310) (lf 1022435873809694758) (lf 9076870068535266394310) (lf 9076870068535266394310))) (node (node (lf 1646745) (lf 3473761) (lf 118759067680816) (lf 1646745)) (node (lf 8781442908838841073806) (lf 1294420) (lf 8781442908838841073806) (lf 8781442908838841073806)) (node (lf 14027448463) (lf 9372080992216517935150) (lf 14027448463) (lf 14027448463)) (node (lf 7584211047) (lf 84671790792716) (lf 7584211047) (lf 7584211047))) (node (node (lf 3422724115) (lf 11678048302) (lf 118761215164496) (lf 3422724115)) (node (lf 3825524759) (lf 117661569302606) (lf 3825524759) (lf 3825524759)) (node (lf 102762974726246480931749908) (lf 1080976068271833164) (lf 102762974726246480931749908) (lf 102762974726246480931749908)) (node (lf 8389566517) (lf 8117414147233648443406) (lf 8389566517) (lf 8389566517))) (node (node (lf 837756402512576650) (lf 8926167084) (lf 837756402512576650) (lf 837756402512576650)) (node (lf 140200551866527) (lf 1116994972773449786) (lf 140200551866527) (lf 140200551866527)) (node (lf 16980386013) (lf 15234859020) (lf 16980386013) (lf 16980386013)) (node (lf 2089087) (lf 96767089967126) (lf 2089087) (lf 2089087)))) (node (node (node (lf 1335435) (lf 3359035) (lf 103365099356196) (lf 1335435)) (node (lf 12416589993) (lf 1144027564110495822) (lf 12416589993) (lf 12416589993)) (node (lf 1663115) (lf 1080981565829988396) (lf 1663115) (lf 1663115)) (node (lf 108807751488355205487591464) (lf 1022420481854636088) (lf 108807751488355205487591464) (lf 108807751488355205487591464))) (node (node (lf 13624369291) (lf 3457387) (lf 107764488110136) (lf 13624369291)) (node (lf 16174686377) (lf 15435874348) (lf 16174686377) (lf 16174686377)) (node (lf 101553901283135817486237712) (lf 1080962874132299828) (lf 101553901283135817486237712) (lf 101553901283135817486237712)) (node (lf 16040911023) (lf 91268860657676) (lf 16040911023) (lf 16040911023))) (node (node (lf 10182981044251920580612) (lf 14362402902) (lf 10182981044251920580612) (lf 10182981044251920580612)) (node (lf 16711622837) (lf 131955757547606) (lf 16711622837) (lf 16711622837)) (node (lf 14564384919) (lf 1135020364117213262) (lf 14564384919) (lf 14564384919)) (node (lf 7986798679) (lf 84672327663636) (lf 7986798679) (lf 7986798679))) (node (node (lf 10671546511) (lf 837765197128482862) (lf 10671546511) (lf 10671546511)) (node (lf 104466222547104) (lf 126454441230420) (lf 104466222547104) (lf 104466222547104)) (node (lf 1761439) (lf 1022420479438716948) (lf 1761439) (lf 1761439)) (node (lf 3178761) (lf 127553416003606) (lf 3178761) (lf 3178761)))) (node (node (node (lf 188423) (lf 3375437) (lf 8560081975002093977638) (lf 188423)) (node (lf 33538393350181) (lf 1035945570965700694) (lf 33538393350181) (lf 33538393350181)) (node (lf 114912724082829) (lf 7600869301964008489006) (lf 114912724082829) (lf 114912724082829)) (node (lf 893003) (lf 15235268670) (lf 893003) (lf 893003))) (node (node (lf 113811198713999) (lf 3252619) (lf 7969885255928744820796) (lf 113811198713999)) (node (lf 31339638579221) (lf 139649654702126) (lf 31339638579221) (lf 31339638579221)) (node (lf 132505178579089) (lf 918836584202731578) (lf 132505178579089) (lf 132505178579089)) (node (lf 132506789224625) (lf 118756651761676) (lf 132506789224625) (lf 132506789224625))) (node (node (lf 1253401) (lf 16912449543) (lf 1253401) (lf 1253401)) (node (lf 103916399648923) (lf 138555109113976) (lf 103916399648923) (lf 103916399648923)) (node (lf 53332287332377) (lf 1144046255204073556) (lf 53332287332377) (lf 53332287332377)) (node (lf 13872496542763149099064) (lf 7674638249566820237332) (lf 13872496542763149099064) (lf 13872496542763149099064))) (node (node (lf 1008894837821472912) (lf 918833288956182580) (lf 1008894837821472912) (lf 1008894837821472912)) (node (lf 918844288368394372) (lf 1135039058096914544) (lf 918844288368394372) (lf 918844288368394372)) (node (lf 1585320401323032608) (lf 1044959918186889238) (lf 1585320401323032608) (lf 1585320401323032608)) (node (lf 3178773) (lf 7231862355198526914592) (lf 3178773) (lf 3178773)))) (node (node (node (lf 335897) (lf 3473749) (lf 107763280150566) (lf 335897)) (node (lf 34637904994319) (lf 1117019160485757030) (lf 34637904994319) (lf 34637904994319)) (node (lf 8707800064226900869260) (lf 9298077843139431333934) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 1071986468854513834) (lf 1044959922884509788) (lf 1071986468854513834) (lf 1071986468854513834))) (node (node (lf 3288604689) (lf 3383707) (lf 118760007204926) (lf 3288604689)) (node (lf 103916265447589) (lf 123157785346106) (lf 103916265447589) (lf 103916265447589)) (node (lf 48933972369477) (lf 8855401027962940342330) (lf 48933972369477) (lf 48933972369477)) (node (lf 2007251) (lf 6936714440123032567822) (lf 2007251) (lf 2007251))) (node (node (lf 12416393365) (lf 138549069316101) (lf 12416393365) (lf 12416393365)) (node (lf 139100906021045) (lf 1008901984646594606) (lf 139100906021045) (lf 139100906021045)) (node (lf 1117015867454455960) (lf 9372063005305799114848) (lf 1117015867454455960) (lf 1117015867454455960)) (node (lf 1007675) (lf 7674728321559367811092) (lf 1007675) (lf 1007675))) (node (node (lf 810740302977712260) (lf 102263507550266) (lf 810740302977712260) (lf 810740302977712260)) (node (lf 8486466157489772093574) (lf 927840484519739436) (lf 8486466157489772093574) (lf 8486466157489772093574)) (node (lf 7852597317) (lf 1022408385884373028) (lf 7852597317) (lf 7852597317)) (node (lf 3178785) (lf 7231979448788838760480) (lf 3178785) (lf 3178785))))) (node (node (node (node (lf 286739) (lf 3309873) (lf 96768029491236) (lf 286739)) (node (lf 3825541157) (lf 1135019264605519877) (lf 3825541157) (lf 3825541157)) (node (lf 14564335817) (lf 1135019264605519916) (lf 14564335817) (lf 14564335817)) (node (lf 1908841) (lf 11141079078) (lf 1908841) (lf 1908841))) (node (node (lf 1006739467) (lf 3391845) (lf 7231970454783723536440) (lf 1006739467)) (node (lf 1450033) (lf 16107421808) (lf 1450033) (lf 1450033)) (node (lf 16040714383) (lf 9371783757939645825076) (lf 16040714383) (lf 16040714383)) (node (lf 8523735143) (lf 8117288045344570212364) (lf 8523735143) (lf 8523735143))) (node (node (lf 10403094675) (lf 12482723845) (lf 127558113624156) (lf 10403094675)) (node (lf 11437512784544570687510) (lf 136353267253326) (lf 11437512784544570687510) (lf 11437512784544570687510)) (node (lf 48934106488855) (lf 8486466156383682871372) (lf 48934106488855) (lf 48934106488855)) (node (lf 16980582645) (lf 104463134605326) (lf 16980582645) (lf 16980582645))) (node (node (lf 88521357582479) (lf 123154362794028) (lf 88521357582479) (lf 88521357582479)) (node (lf 12819341489) (lf 963882481047224396) (lf 12819341489) (lf 12819341489)) (node (lf 1843415) (lf 1022413881966198798) (lf 1843415) (lf 1843415)) (node (lf 1720444884832075838) (lf 7010609507207108591638) (lf 1720444884832075838) (lf 1720444884832075838)))) (node (node (node (lf 1597603) (lf 3522875) (lf 8560145024297365651492) (lf 1597603)) (node (lf 3154485291) (lf 117656804573268) (lf 3154485291) (lf 3154485291)) (node (lf 42336231399437) (lf 1035951066443415596) (lf 42336231399437) (lf 42336231399437)) (node (lf 136904835915977) (lf 1044959920468590648) (lf 136904835915977) (lf 136904835915977))) (node (node (lf 9887797105876965343236) (lf 3375473) (lf 8560280143281303289912) (lf 9887797105876965343236)) (node (lf 434227) (lf 17046683692) (lf 434227) (lf 434227)) (node (lf 123709085573325) (lf 8265105214304626065460) (lf 123709085573325) (lf 123709085573325)) (node (lf 1974385) (lf 7674674273965792755724) (lf 1974385) (lf 1974385))) (node (node (lf 83572884127876) (lf 15435874309) (lf 83572884127876) (lf 83572884127876)) (node (lf 1531963) (lf 126458870415456) (lf 1531963) (lf 1531963)) (node (lf 16577650887) (lf 9298194954321929224270) (lf 16577650887) (lf 16577650887)) (node (lf 16712130791) (lf 7010483405318030360596) (lf 16712130791) (lf 16712130791))) (node (node (lf 1318945) (lf 95666437783598) (lf 1318945) (lf 1318945)) (node (lf 4765294659) (lf 139648580960340) (lf 4765294659) (lf 4765294659)) (node (lf 17114521807) (lf 15234924564) (lf 17114521807) (lf 17114521807)) (node (lf 3293449) (lf 7010591495007622332442) (lf 3293449) (lf 3293449)))) (node (node (node (lf 1237127) (lf 3359055) (lf 8117396146029278461990) (lf 1237127)) (node (lf 59926672416781) (lf 1117010363385823239) (lf 59926672416781) (lf 59926672416781)) (node (lf 121510062301381) (lf 8486313017503677579310) (lf 121510062301381) (lf 121510062301381)) (node (lf 614443) (lf 1022435875957178438) (lf 614443) (lf 614443))) (node (node (lf 7600770206283894702214) (lf 3449251) (lf 8117540273311982485564) (lf 7600770206283894702214)) (node (lf 31339638464533) (lf 12080283700) (lf 31339638464533) (lf 31339638464533)) (node (lf 8265082710607389065360) (lf 9298077849736501100602) (lf 8265082710607389065360) (lf 8265082710607389065360)) (node (lf 1085498367919390896) (lf 7674512145478718750734) (lf 1085498367919390896) (lf 1085498367919390896))) (node (node (lf 5972893719) (lf 17046683655) (lf 5972893719) (lf 5972893719)) (node (lf 855787295844221082) (lf 98966650126380) (lf 855787295844221082) (lf 855787295844221082)) (node (lf 103972048137830297584074776) (lf 8486511197877514797142) (lf 103972048137830297584074776) (lf 103972048137830297584074776)) (node (lf 136905641238745) (lf 7674674278363839266836) (lf 136905641238745) (lf 136905641238745))) (node (node (lf 11208532131) (lf 963869282075574277) (lf 11208532131) (lf 11208532131)) (node (lf 1630279) (lf 1144052854421438588) (lf 1630279) (lf 1630279)) (node (lf 15101304993) (lf 15234973722) (lf 15101304993) (lf 15101304993)) (node (lf 3293461) (lf 7674638256163890004000) (lf 3293461) (lf 3293461)))) (node (node (node (lf 1187975) (lf 3473751) (lf 127554489745446) (lf 1187975)) (node (lf 97318524510375) (lf 1135039056419192944) (lf 97318524510375) (lf 97318524510375)) (node (lf 1695823) (lf 9371873826633658515502) (lf 1695823) (lf 1695823)) (node (lf 7584194637) (lf 6051171644292049518604) (lf 7584194637) (lf 7584194637))) (node (node (lf 10805715087) (lf 3506559) (lf 8560181070686570725444) (lf 10805715087)) (node (lf 134702591025301) (lf 138550948364346) (lf 134702591025301) (lf 134702591025301)) (node (lf 46734814781461) (lf 9371954898024021098554) (lf 46734814781461) (lf 46734814781461)) (node (lf 2023603) (lf 90169483231246) (lf 2023603) (lf 2023603))) (node (node (lf 14564139161) (lf 95666571690028) (lf 14564139161) (lf 14564139161)) (node (lf 4228341807) (lf 918833290633904180) (lf 4228341807) (lf 4228341807)) (node (lf 14832787611) (lf 9372063008604333998182) (lf 14832787611) (lf 14832787611)) (node (lf 14020088513050675216444) (lf 120956211920916) (lf 14020088513050675216444) (lf 14020088513050675216444))) (node (node (lf 6912548903) (lf 1035930177802911802) (lf 6912548903) (lf 6912548903)) (node (lf 5436416071) (lf 1035926877187244076) (lf 5436416071) (lf 5436416071)) (node (lf 1603345245998186532) (lf 1022421580024102948) (lf 1603345245998186532) (lf 1603345245998186532)) (node (lf 3326241) (lf 8117450185926272122912) (lf 3326241) (lf 3326241))))) (node (node (node (node (lf 1204357) (lf 3522869) (lf 7674674287159932289060) (lf 1204357)) (node (lf 7046897705) (lf 113258623828046) (lf 7046897705) (lf 7046897705)) (node (lf 5302231115) (lf 117653516222508) (lf 5302231115) (lf 5302231115)) (node (lf 7047274537) (lf 1022424879364341808) (lf 7047274537) (lf 7047274537))) (node (node (lf 9597722763) (lf 3539301) (lf 7231979461982978293816) (lf 9597722763)) (node (lf 62125695672337) (lf 11677319212) (lf 62125695672337) (lf 62125695672337)) (node (lf 53331750412365) (lf 8486421107193269551156) (lf 53331750412365) (lf 53331750412365)) (node (lf 8523735087) (lf 7231862344203410636812) (lf 8523735087) (lf 8523735087))) (node (node (lf 12013723795) (lf 13690830853) (lf 12013723795) (lf 12013723795)) (node (lf 3825639449) (lf 15033172052) (lf 3825639449) (lf 3825639449)) (node (lf 12618104419557713788950) (lf 8855473095452583051340) (lf 12618104419557713788950) (lf 12618104419557713788950)) (node (lf 2023543) (lf 114358739402766) (lf 2023543) (lf 2023543))) (node (node (lf 10805829775) (lf 131950321729580) (lf 10805829775) (lf 10805829775)) (node (lf 12819243169) (lf 1117004868378099788) (lf 12819243169) (lf 12819243169)) (node (lf 15101255887) (lf 1022431474152505358) (lf 15101255887) (lf 15101255887)) (node (lf 3195139) (lf 7674701301061115166742) (lf 3195139) (lf 3195139)))) (node (node (node (lf 172037) (lf 3195205) (lf 8117450188125295378468) (lf 172037)) (node (lf 12550791339) (lf 126452897726548) (lf 12550791339) (lf 12550791339)) (node (lf 51132727140365) (lf 1135033558256893996) (lf 51132727140365) (lf 51132727140365)) (node (lf 1117024664621465800) (lf 1022425979681292348) (lf 1117024664621465800) (lf 1117024664621465800))) (node (node (lf 112159649513604) (lf 3482023) (lf 7305766440476973973564) (lf 112159649513604)) (node (lf 12550840499) (lf 113261375242286) (lf 12550840499) (lf 12550840499)) (node (lf 132505178595529) (lf 8855446060660679245876) (lf 132505178595529) (lf 132505178595529)) (node (lf 13577312605488510992432) (lf 7231979437793722482700) (lf 13577312605488510992432) (lf 13577312605488510992432))) (node (node (lf 10256777027746147745798) (lf 16107217008) (lf 10256777027746147745798) (lf 10256777027746147745798)) (node (lf 94905178124558541550665770) (lf 139653010145376) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (node (lf 1777753) (lf 1135024762163740756) (lf 1777753) (lf 1777753)) (node (lf 16577781975) (lf 7231862348601457147924) (lf 16577781975) (lf 16577781975))) (node (node (lf 158336117121040) (lf 1035923580733145134) (lf 158336117121040) (lf 158336117121040)) (node (lf 13624729795) (lf 1135024764445753430) (lf 13624729795) (lf 13624729795)) (node (lf 1144037465017401502) (lf 1022413882503069718) (lf 1144037465017401502) (lf 1144037465017401502)) (node (lf 3244301) (lf 107762474844186) (lf 3244301) (lf 3244301)))) (node (node (node (lf 335879) (lf 3490127) (lf 7231970444888118886438) (lf 335879)) (node (lf 90673421184014633310388236) (lf 1035951068658057312) (lf 90673421184014633310388236) (lf 90673421184014633310388236)) (node (lf 121510062301325) (lf 7896044228741662457902) (lf 121510062301325) (lf 121510062301325)) (node (lf 1941707) (lf 1022435876628267088) (lf 1941707) (lf 1941707))) (node (node (lf 1187857) (lf 3375485) (lf 7969876249829001691198) (lf 1187857)) (node (lf 93091568025198314593337380) (lf 131953475846196) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 8855446076609772716176) (lf 8265069188806141919290) (lf 8855446076609772716176) (lf 8855446076609772716176)) (node (lf 958547) (lf 7305586271203111387150) (lf 958547) (lf 958547))) (node (node (lf 3825475609) (lf 95668115906606) (lf 3825475609) (lf 3825475609)) (node (lf 1548349) (lf 123155906297900) (lf 1548349) (lf 1548349)) (node (lf 136903762043033) (lf 9372026971011221946454) (lf 136903762043033) (lf 136903762043033)) (node (lf 1121531563521933528) (lf 7010609506107596963860) (lf 1121531563521933528) (lf 1121531563521933528))) (node (node (lf 12013854883) (lf 1116991672560844852) (lf 12013854883) (lf 12013854883)) (node (lf 98531217821732469624815622) (lf 927837185984806956) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 123709890961617) (lf 1022418281220735008) (lf 123709890961617) (lf 123709890961617)) (node (lf 3227927) (lf 7010591498306157215776) (lf 3227927) (lf 3227927)))) (node (node (node (lf 1187973) (lf 3227993) (lf 103365904662576) (lf 1187973)) (node (lf 131403519221927) (lf 1144052852743716988) (lf 131403519221927) (lf 131403519221927)) (node (lf 43435743043599) (lf 8855401021365870575662) (lf 43435743043599) (lf 43435743043599)) (node (lf 892973) (lf 78074720927756) (lf 892973) (lf 892973))) (node (node (lf 11879456909) (lf 138547391594503) (lf 118760409858116) (lf 11879456909)) (node (lf 9002857885867424759956) (lf 117661435084876) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 48933972254741) (lf 9372062984415078187066) (lf 48933972254741) (lf 48933972254741)) (node (lf 1108019663920054450) (lf 7674638246268285353998) (lf 1108019663920054450) (lf 1108019663920054450))) (node (node (lf 155032951603210) (lf 102258474057733) (lf 155032951603210) (lf 155032951603210)) (node (lf 12819325103) (lf 1144013272002838580) (lf 12819325103) (lf 12819325103)) (node (lf 1810525) (lf 1022399588180606988) (lf 1810525) (lf 1810525)) (node (lf 139104664527037) (lf 87970996813846) (lf 139104664527037) (lf 139104664527037))) (node (node (lf 127005338427555) (lf 1144016568389681157) (lf 127005338427555) (lf 127005338427555)) (node (lf 5973286981) (lf 918836583665713196) (lf 5973286981) (lf 5973286981)) (node (lf 13208400242012188368966) (lf 1044959919126413348) (lf 13208400242012188368966) (lf 13208400242012188368966)) (node (lf 3227943) (lf 118757993938976) (lf 3227943) (lf 3227943)))))) (node (node (node (node (node (lf 548869) (lf 3522861) (lf 7010510435711887654948) (lf 548869)) (node (lf 1035923583015338118) (lf 112159112200268) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 13490512069) (lf 1080966172666970156) (lf 13490512069) (lf 13490512069)) (node (lf 128108608413863) (lf 1022420480646676518) (lf 128108608413863) (lf 128108608413863))) (node (node (lf 1384593) (lf 3375457) (lf 107763951239216) (lf 1384593)) (node (lf 131403384938639) (lf 12483543098) (lf 131403384938639) (lf 131403384938639)) (node (lf 14027448519) (lf 9371981913024715604014) (lf 14027448519) (lf 14027448519)) (node (lf 16175177933) (lf 81373255860236) (lf 16175177933) (lf 16175177933))) (node (node (lf 7674638256168252850316) (lf 1089580) (lf 118760544075846) (lf 7674638256168252850316)) (node (lf 3825623063) (lf 138552156323916) (lf 3825623063) (lf 3825623063)) (node (lf 102762974726248130400632900) (lf 963882476215369804) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 8121131061) (lf 101164599672846) (lf 8121131061) (lf 8121131061))) (node (node (lf 12550660251) (lf 112159246352428) (lf 12550660251) (lf 12550660251)) (node (lf 17114325151) (lf 1008908581716361274) (lf 17114325151) (lf 17114325151)) (node (lf 1567305453124878412) (lf 1022421578413490188) (lf 1567305453124878412) (lf 1567305453124878412)) (node (lf 139104597278908) (lf 8117315072439892623382) (lf 139104597278908) (lf 139104597278908)))) (node (node (node (lf 1335431) (lf 3227961) (lf 7231970443788607258660) (lf 1335431)) (node (lf 11879653541) (lf 1117005966212005966) (lf 11879653541) (lf 11879653541)) (node (lf 13758980235) (lf 138546787287084) (lf 13758980235) (lf 13758980235)) (node (lf 8121032777) (lf 1044959919931719728) (lf 8121032777) (lf 8121032777))) (node (node (lf 11476787339) (lf 3309929) (lf 104465953177656) (lf 11476787339)) (node (lf 11879702673) (lf 688172) (lf 11879702673) (lf 11879702673)) (node (lf 62128917192781) (lf 8855364995867386429492) (lf 62128917192781) (lf 62128917192781)) (node (lf 16175194287) (lf 7010510422517748121612) (lf 16175194287) (lf 16175194287))) (node (node (lf 1220629) (lf 1089620) (lf 1220629) (lf 1220629)) (node (lf 11511308765289616048152) (lf 17046683732) (lf 11511308765289616048152) (lf 11511308765289616048152)) (node (lf 119311441748119) (lf 9372026965513663807564) (lf 119311441748119) (lf 119311441748119)) (node (lf 8523800679) (lf 6789077440436839301140) (lf 8523800679) (lf 8523800679))) (node (node (lf 10671579279) (lf 139647037456428) (lf 10671579279) (lf 10671579279)) (node (lf 855787295642878112) (lf 1135020366399242318) (lf 855787295642878112) (lf 855787295642878112)) (node (lf 17114603679) (lf 1022407285298987028) (lf 17114603679) (lf 17114603679)) (node (lf 3514795) (lf 108861718052886) (lf 3514795) (lf 3514795)))) (node (node (node (lf 1351813) (lf 3227975) (lf 8560280132286187012132) (lf 1351813)) (node (lf 26941055131685) (lf 138547391594580) (lf 26941055131685) (lf 26941055131685)) (node (lf 100344827939107644646129676) (lf 1144052852273938476) (lf 100344827939107644646129676) (lf 100344827939107644646129676)) (node (lf 1117024664621220008) (lf 12617474108) (lf 1117024664621220008) (lf 1117024664621220008))) (node (node (lf 81605370723237347941498886) (lf 3473779) (lf 104466221613116) (lf 81605370723237347941498886)) (node (lf 837768498751226002) (lf 131953073193006) (lf 837768498751226002) (lf 837768498751226002)) (node (lf 132505178579145) (lf 9372026952319524274228) (lf 132505178579145) (lf 132505178579145)) (node (lf 132507191877809) (lf 107761535320076) (lf 132507191877809) (lf 132507191877809))) (node (node (lf 963853893275631750) (lf 16644104312) (lf 963853893275631750) (lf 963853893275631750)) (node (lf 105016045559987) (lf 136355548954736) (lf 105016045559987) (lf 105016045559987)) (node (lf 53332287348761) (lf 1144037459110920276) (lf 53332287348761) (lf 53332287348761)) (node (lf 13872496543863466164280) (lf 7010510426915794632724) (lf 13872496543863466164280) (lf 13872496543863466164280))) (node (node (lf 15100813471) (lf 1144009971790233646) (lf 15100813471) (lf 15100813471)) (node (lf 5704851525) (lf 1080990365010231398) (lf 5704851525) (lf 5704851525)) (node (lf 53332287299617) (lf 1022431474689376278) (lf 53332287299617) (lf 53332287299617)) (node (lf 3244303) (lf 6789140497428692369440) (lf 3244303) (lf 3244303)))) (node (node (node (lf 204817) (lf 3342673) (lf 8117423167627042734118) (lf 204817)) (node (lf 26941189349391) (lf 1080990363332509798) (lf 26941189349391) (lf 26941189349391)) (node (lf 130306960629901) (lf 918829987132964910) (lf 130306960629901) (lf 130306960629901)) (node (lf 1859787) (lf 1022438076188426328) (lf 1859787) (lf 1859787))) (node (node (lf 2214731789) (lf 3506557) (lf 8117504245614475083838) (lf 2214731789)) (node (lf 101716973740197) (lf 113262180548666) (lf 101716973740197) (lf 101716973740197)) (node (lf 14430134419) (lf 1080966172667183162) (lf 14430134419) (lf 14430134419)) (node (lf 13651140118578578735154) (lf 7674566188674247294990) (lf 13651140118578578735154) (lf 13651140118578578735154))) (node (node (lf 12416393367) (lf 10604306516) (lf 12416393367) (lf 12416393367)) (node (lf 1423171021246464044) (lf 927837191353778222) (lf 1423171021246464044) (lf 1423171021246464044)) (node (lf 1117015867454570648) (lf 9371981940512506298464) (lf 1117015867454570648) (lf 1117015867454570648)) (node (lf 1121530463204868280) (lf 7674701299961603538964) (lf 1121530463204868280) (lf 1121530463204868280))) (node (node (lf 3557138469) (lf 1144013270459334708) (lf 3557138469) (lf 3557138469)) (node (lf 7896134315035445444742) (lf 1144009971319816236) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 1892579) (lf 1022435873407041568) (lf 1892579) (lf 1892579)) (node (lf 3195163) (lf 7305757417884556427296) (lf 3195163) (lf 3195163))))) (node (node (node (node (lf 548871) (lf 3522863) (lf 7010555471708161441828) (lf 548871)) (node (lf 3825541159) (lf 1035940073541779532) (lf 3825541159) (lf 3825541159)) (node (lf 14027399365) (lf 1008918473160097836) (lf 14027399365) (lf 14027399365)) (node (lf 9076870068535266394278) (lf 1022438072832983078) (lf 9076870068535266394278) (lf 9076870068535266394278))) (node (node (lf 1646761) (lf 3490145) (lf 120958090969136) (lf 1646761)) (node (lf 8781505959783715651726) (lf 14362591318) (lf 8781505959783715651726) (lf 8781505959783715651726)) (node (lf 113813078204559) (lf 7527109350565335220276) (lf 113813078204559) (lf 113813078204559)) (node (lf 8523751535) (lf 6493974566855176880140) (lf 8523751535) (lf 8523751535))) (node (node (lf 5570207763) (lf 12080021509) (lf 120960238452816) (lf 5570207763)) (node (lf 4228276247) (lf 123159127523406) (lf 4228276247) (lf 4228276247)) (node (lf 102762974726248130400518164) (lf 1117004865827668044) (lf 102762974726248130400518164) (lf 102762974726248130400518164)) (node (lf 958549) (lf 8560136005003482988558) (lf 958549) (lf 958549))) (node (node (lf 88521357615255) (lf 5637505031) (lf 88521357615255) (lf 88521357615255)) (node (lf 140200551768223) (lf 1135009371282964538) (lf 140200551768223) (lf 140200551768223)) (node (lf 16980353229) (lf 1022399588314824718) (lf 16980353229) (lf 16980353229)) (node (lf 1720444884832141422) (lf 6936804516513626652694) (lf 1720444884832141422) (lf 1720444884832141422)))) (node (node (node (lf 1597579) (lf 3391803) (lf 7231979450987862016036) (lf 1597579)) (node (lf 15637815465) (lf 117653516222469) (lf 15637815465) (lf 15637815465)) (node (lf 1679437) (lf 1117010363385823276) (lf 1679437) (lf 1679437)) (node (lf 136905372803303) (lf 1022421581366280248) (lf 136905372803303) (lf 136905372803303))) (node (node (lf 7453250302387237781643) (lf 3506539) (lf 114361557975096) (lf 7453250302387237781643)) (node (lf 16174686353) (lf 16107044908) (lf 16174686353) (lf 16174686353)) (node (lf 101553901350691461298454544) (lf 1116991671688134708) (lf 101553901350691461298454544) (lf 101553901350691461298454544)) (node (lf 17114718415) (lf 7674638245168773726220) (lf 17114718415) (lf 17114718415))) (node (node (lf 83418980840614172431630340) (lf 15033475168) (lf 83418980840614172431630340) (lf 83418980840614172431630340)) (node (lf 16711622825) (lf 136353804124246) (lf 16711622825) (lf 16711622825)) (node (lf 119311441649815) (lf 8265105228598277226574) (lf 119311441649815) (lf 119311441649815)) (node (lf 974951) (lf 6051252713483388846100) (lf 974951) (lf 974951))) (node (node (lf 12819095703) (lf 918829990421299246) (lf 12819095703) (lf 12819095703)) (node (lf 104465954111648) (lf 131951999451220) (lf 104465954111648) (lf 104465954111648)) (node (lf 2089167) (lf 1022421578950361108) (lf 2089167) (lf 2089167)) (node (lf 3211529) (lf 90170288537626) (lf 3211529) (lf 3211529)))) (node (node (node (lf 319495) (lf 3391821) (lf 96768163708966) (lf 319495)) (node (lf 26941055082509) (lf 1035945571099918422) (lf 26941055082509) (lf 26941055082509)) (node (lf 121509793849541) (lf 810743596075876398) (lf 121509793849541) (lf 121509793849541)) (node (lf 892971) (lf 1022425980218163268) (lf 892971) (lf 892971))) (node (node (lf 96217938911371) (lf 3375481) (lf 8117459208518689669180) (lf 96217938911371)) (node (lf 33538661834773) (lf 102266661453876) (lf 33538661834773) (lf 33538661834773)) (node (lf 132506252353737) (lf 7896125300132025040954) (lf 132506252353737) (lf 132506252353737)) (node (lf 1085498367919587536) (lf 120955675049996) (lf 1085498367919587536) (lf 1085498367919587536))) (node (node (lf 1677910037) (lf 16912539772) (lf 1677910037) (lf 1677910037)) (node (lf 105015911276699) (lf 139654620758136) (lf 105015911276699) (lf 105015911276699)) (node (lf 66526426865689) (lf 1135043453861691476) (lf 66526426865689) (lf 66526426865689)) (node (lf 136905775456473) (lf 96766955749396) (lf 136905775456473) (lf 136905775456473))) (node (node (lf 1335331) (lf 918833289090400308) (lf 1335331) (lf 1335331)) (node (lf 109964384813188) (lf 1144046257351671920) (lf 109964384813188) (lf 109964384813188)) (node (lf 1585320401054597152) (lf 15234940950) (lf 1585320401054597152) (lf 1585320401054597152)) (node (lf 3195157) (lf 90170691190816) (lf 3195157) (lf 3195157)))) (node (node (node (lf 598057) (lf 3490133) (lf 7969885243834116915238) (lf 598057)) (node (lf 34637770711055) (lf 1135033558861054054) (lf 34637770711055) (lf 34637770711055)) (node (lf 8707854109071898132620) (lf 8265069182209072152622) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 1941613) (lf 15235514460) (lf 1941613) (lf 1941613))) (node (node (lf 5436088337) (lf 3408255) (lf 120959030493246) (lf 5436088337)) (node (lf 103916265447573) (lf 126456320278586) (lf 103916265447573) (lf 103916265447573)) (node (lf 48933972369429) (lf 9298122885732774887482) (lf 48933972369429) (lf 48933972369429)) (node (lf 2007219) (lf 7010501416418004992014) (lf 2007219) (lf 2007219))) (node (node (lf 14563877013) (lf 138549069389948) (lf 14563877013) (lf 14563877013)) (node (lf 16980091061) (lf 1035923582410866734) (lf 16980091061) (lf 16980091061)) (node (lf 1810643) (lf 9372081019704308629600) (lf 1810643) (lf 1810643)) (node (lf 2072701) (lf 107762072190996) (lf 2072701) (lf 2072701))) (node (node (lf 98967120789636) (lf 963872580610506757) (lf 98967120789636) (lf 98967120789636)) (node (lf 8486466157489704943750) (lf 98961684070444) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 7046996005) (lf 1022413883442593828) (lf 7046996005) (lf 7046996005)) (node (lf 3211553) (lf 8560145022098342395936) (lf 3211553) (lf 3211553))))) (node (node (node (node (lf 548883) (lf 3375413) (lf 6936804524210208047140) (lf 548883)) (node (lf 7046766629) (lf 1135019265209892940) (lf 7046766629) (lf 7046766629)) (node (lf 15638077641) (lf 1144026463994478636) (lf 15638077641) (lf 15638077641)) (node (lf 7584161895) (lf 1022418282294476848) (lf 7584161895) (lf 7584161895))) (node (node (lf 1812045835) (lf 3424613) (lf 7674692312553558081592) (lf 1812045835)) (node (lf 62125695688749) (lf 16644292728) (lf 62125695688749) (lf 62125695688749)) (node (lf 8781587041621250719886) (lf 918833285667848244) (lf 8781587041621250719886) (lf 8781587041621250719886)) (node (lf 7449927759) (lf 87970325725196) (lf 7449927759) (lf 7449927759))) (node (node (lf 12013707411) (lf 12483338298) (lf 12013707411) (lf 12013707411)) (node (lf 11437512784544167936022) (lf 138552290541646) (lf 11437512784544167936022) (lf 11437512784544167936022)) (node (lf 65426915254295) (lf 9371909871923351961676) (lf 65426915254295) (lf 65426915254295)) (node (lf 16712114357) (lf 7674728318260832927758) (lf 16712114357) (lf 16712114357))) (node (node (lf 105014166282391) (lf 126452763508780) (lf 105014166282391) (lf 105014166282391)) (node (lf 12819341473) (lf 1008918477321011276) (lf 12819341473) (lf 12819341473)) (node (lf 1843407) (lf 1022418280012775438) (lf 1843407) (lf 1843407)) (node (lf 14093884496544902529086) (lf 8117414151631694954518) (lf 14093884496544902529086) (lf 14093884496544902529086)))) (node (node (node (lf 7158066364012550996100) (lf 3244349) (lf 104464611000356) (lf 7158066364012550996100)) (node (lf 3959791659) (lf 123154228576340) (lf 3959791659) (lf 3959791659)) (node (lf 51132458688525) (lf 1080987063388209196) (lf 51132458688525) (lf 51132458688525)) (node (lf 136904835915945) (lf 15235219512) (lf 136904835915945) (lf 136904835915945))) (node (node (lf 81000834017446539126980612) (lf 3408241) (lf 120958627840056) (lf 81000834017446539126980612)) (node (lf 3959857203) (lf 98967723868206) (lf 3959857203) (lf 3959857203)) (node (lf 132505178595533) (lf 8486466143189543338036) (lf 132505178595533) (lf 132505178595533)) (node (lf 62129856913457) (lf 7969840193544191967244) (lf 62129856913457) (lf 62129856913457))) (node (node (lf 810731505810817156) (lf 15436128358) (lf 810731505810817156) (lf 810731505810817156)) (node (lf 34638710399019) (lf 131956428636256) (lf 34638710399019) (lf 34638710399019)) (node (lf 14430036119) (lf 9298239990318203011150) (lf 14430036119) (lf 14430036119)) (node (lf 16712130775) (lf 87970862596116) (lf 16712130775) (lf 16712130775))) (node (node (lf 158331889188880) (lf 963865983540641797) (lf 158331889188880) (lf 158331889188880)) (node (lf 5570601027) (lf 1008923974879150166) (lf 5570601027) (lf 5570601027)) (node (lf 14430101663) (lf 1022405086409916438) (lf 14430101663) (lf 14430101663)) (node (lf 3326217) (lf 101165404979226) (lf 3326217) (lf 3326217)))) (node (node (node (lf 1368199) (lf 3408207) (lf 8560118003799113007142) (lf 1368199)) (node (lf 33538124849165) (lf 1135024762768031830) (lf 33538124849165) (lf 33538124849165)) (node (lf 130306155323589) (lf 9371756733043346669614) (lf 130306155323589) (lf 130306155323589)) (node (lf 13355992209000642461738) (lf 1022438074980466758) (lf 13355992209000642461738) (lf 13355992209000642461738))) (node (node (lf 7600842263877932630150) (lf 3473785) (lf 118759872987196) (lf 7600842263877932630150)) (node (lf 33538661720085) (lf 117659824472116) (lf 33538661720085) (lf 33538661720085)) (node (lf 8855378520966094717072) (lf 9371864826031473524794) (lf 8855378520966094717072) (lf 8855378520966094717072)) (node (lf 1085498367650955440) (lf 8559955861018387841038) (lf 1085498367650955440) (lf 1085498367650955440))) (node (node (lf 2214797333) (lf 17046757502) (lf 2214797333) (lf 2214797333)) (node (lf 855787295844155546) (lf 102265185058860) (lf 855787295844155546) (lf 855787295844155546)) (node (lf 103972048137830297449857048) (lf 8855446079352376918102) (lf 103972048137830297449857048) (lf 103972048137830297449857048)) (node (lf 136905641238713) (lf 7969822183543728963604) (lf 136905641238713) (lf 136905641238713))) (node (node (lf 11476967587) (lf 963869285229969460) (lf 11476967587) (lf 11476967587)) (node (lf 56630687948871) (lf 810743593928343596) (lf 56630687948871) (lf 56630687948871)) (node (lf 15101272273) (lf 1022407286104293408) (lf 15101272273) (lf 15101272273)) (node (lf 3326229) (lf 8560081971703559094304) (lf 3326229) (lf 3326229)))) (node (node (node (lf 1253511) (lf 3490135) (lf 7010591507102250238000) (lf 1253511)) (node (lf 97318524510351) (lf 1135043454465704056) (lf 97318524510351) (lf 97318524510351)) (node (lf 44535523139599) (lf 1080959575597416494) (lf 44535523139599) (lf 44535523139599)) (node (lf 7584194605) (lf 6493893502061884063756) (lf 7584194605) (lf 7584194605))) (node (node (lf 11879456911) (lf 3539327) (lf 108864805060676) (lf 11879456911)) (node (lf 103915996881045) (lf 139650460008506) (lf 103915996881045) (lf 103915996881045)) (node (lf 51133264076869) (lf 9298239979323086733370) (lf 51133264076869) (lf 51133264076869)) (node (lf 1859795) (lf 7674593210272011567118) (lf 1859795) (lf 1859795))) (node (node (lf 7969822190145161576596) (lf 98959536521221) (lf 7969822190145161576596) (lf 7969822190145161576596)) (node (lf 8523341883) (lf 1008905283181477940) (lf 8523341883) (lf 8523341883)) (node (lf 1728667) (lf 9372081023002843512934) (lf 1728667) (lf 1728667)) (node (lf 14020088513050138345532) (lf 127553281785876) (lf 14020088513050138345532) (lf 14020088513050138345532))) (node (node (lf 6912598055) (lf 1080966174076698682) (lf 6912598055) (lf 6912598055)) (node (lf 5973286983) (lf 1080962874132037676) (lf 5973286983) (lf 5973286983)) (node (lf 1603345246266621988) (lf 1022424878559035428) (lf 1603345246266621988) (lf 1603345246266621988)) (node (lf 3195173) (lf 107762877497376) (lf 3195173) (lf 3195173))))) (node (node (node (node (lf 1335429) (lf 3408183) (lf 7969822192339821985828) (lf 1335429)) (node (lf 11342766245) (lf 1008919575154917454) (lf 11342766245) (lf 11342766245)) (node (lf 5302214667) (lf 123151745450028) (lf 5302214667) (lf 5302214667)) (node (lf 66528037642343) (lf 1022425978875985968) (lf 66528037642343) (lf 66528037642343))) (node (node (lf 10403029131) (lf 3359079) (lf 7305766438277950718008) (lf 10403029131)) (node (lf 11215841098488869093392) (lf 12080021548) (lf 11215841098488869093392) (lf 11215841098488869093392)) (node (lf 62127843434573) (lf 8855355988668131672116) (lf 62127843434573) (lf 62127843434573)) (node (lf 7449731119) (lf 7305649320498383061004) (lf 7449731119) (lf 7449731119))) (node (node (lf 14161207443) (lf 13691297868) (lf 14161207443) (lf 14161207443)) (node (lf 8120639541) (lf 15435874388) (lf 8120639541) (lf 8120639541)) (node (lf 103367511405016791359471638) (lf 9150621000632472748108) (lf 103367511405016791359471638) (lf 103367511405016791359471638)) (node (lf 8523817079) (lf 118756785979406) (lf 8523817079) (lf 8523817079))) (node (node (lf 12819112095) (lf 136348368306220) (lf 12819112095) (lf 12819112095)) (node (lf 12685090993) (lf 1135019266887614540) (lf 12685090993) (lf 12685090993)) (node (lf 17114603735) (lf 1044959917650018318) (lf 17114603735) (lf 17114603735)) (node (lf 3227907) (lf 8117423158830949711894) (lf 3227907) (lf 3227907)))) (node (node (node (lf 303109) (lf 3227973) (lf 107763145932836) (lf 303109)) (node (lf 11745452171) (lf 131950321729620) (lf 11745452171) (lf 11745452171)) (node (lf 51132458639373) (lf 1144040757645852716) (lf 51132458639373) (lf 51132458639373)) (node (lf 1117024664621465768) (lf 1022431477239513148) (lf 1117024664621465768) (lf 1117024664621465768))) (node (node (lf 112159850864772) (lf 3506545) (lf 7674701321951836094524) (lf 112159850864772)) (node (lf 12148170915) (lf 11677630510) (lf 12148170915) (lf 12148170915)) (node (lf 132506252353743) (lf 9298167918430513791028) (lf 132506252353743) (lf 132506252353743)) (node (lf 13577312605488510795824) (lf 8117423153333391573004) (lf 13577312605488510795824) (lf 13577312605488510795824))) (node (node (lf 118207768879251) (lf 16107233392) (lf 118207768879251) (lf 118207768879251)) (node (lf 94905178124558541550665754) (lf 131956831289446) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 53332287348821) (lf 1144031961552699476) (lf 53332287348821) (lf 53332287348821)) (node (lf 1144050661371723990) (lf 7674584206371291693076) (lf 1144050661371723990) (lf 1144050661371723990))) (node (node (lf 1297089471455625232) (lf 1080959575597105157) (lf 1297089471455625232) (lf 1297089471455625232)) (node (lf 8338874188302428700867) (lf 1035951070201561184) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 1843297) (lf 1022418280549646358) (lf 1843297) (lf 1843297)) (node (lf 3260685) (lf 114359544709146) (lf 3260685) (lf 3260685)))) (node (node (node (lf 139269) (lf 3178833) (lf 103365233573926) (lf 139269)) (node (lf 90673421238059478307651596) (lf 1080987064797626464) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 130306155323533) (lf 8264979110216524578862) (lf 130306155323533) (lf 130306155323533)) (node (lf 1941675) (lf 1022438075651555408) (lf 1941675) (lf 1941675))) (node (node (lf 1140973581) (lf 3391869) (lf 8117450202418946539582) (lf 1140973581)) (node (lf 93091568025198314593337364) (lf 136351522422836) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 1728595) (lf 8855364999165921312826) (lf 1728595) (lf 1728595)) (node (lf 958515) (lf 82472901722126) (lf 958515) (lf 958515))) (node (node (lf 5972959257) (lf 95668115922990) (lf 5972959257) (lf 5972959257)) (node (lf 33539064504365) (lf 136350046027820) (lf 33539064504365) (lf 33539064504365)) (node (lf 136904298930377) (lf 9298276023513268551766) (lf 136904298930377) (lf 136904298930377)) (node (lf 1121531563521933496) (lf 7674692292762348781588) (lf 1121531563521933496) (lf 1121531563521933496))) (node (node (lf 12013887651) (lf 1135006070465789957) (lf 12013887651) (lf 12013887651)) (node (lf 98531217821735768226848774) (lf 95663149137964) (lf 98531217821735768226848774) (lf 98531217821735768226848774)) (node (lf 123709890961569) (lf 1022420480244023328) (lf 123709890961569) (lf 123709890961569)) (node (lf 3277079) (lf 7231952427191074488352) (lf 3277079) (lf 3277079)))) (node (node (node (lf 1253509) (lf 3277145) (lf 7231979457584931782704) (lf 1253509)) (node (lf 105015240155279) (lf 1144052852877934716) (lf 105015240155279) (lf 105015240155279)) (node (lf 12322920481182758551622) (lf 9371909855430677545006) (lf 12322920481182758551622) (lf 12322920481182758551622)) (node (lf 8389501005) (lf 5903624713299868942348) (lf 8389501005) (lf 8389501005))) (node (node (lf 14026940557) (lf 1294341) (lf 120959433146436) (lf 14026940557)) (node (lf 9002839869819446395028) (lf 123158993305676) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 64327403610133) (lf 9372080998813587701818) (lf 64327403610133) (lf 64327403610133)) (node (lf 2007157) (lf 8560081961807954444302) (lf 2007157) (lf 2007157))) (node (node (lf 102815008776339) (lf 102263507337260) (lf 102815008776339) (lf 102815008776339)) (node (lf 12819325087) (lf 918836589168787514) (lf 12819325087) (lf 12819325087)) (node (lf 53332555767885) (lf 1022405085738827788) (lf 53332555767885) (lf 53332555767885)) (node (lf 139104664395965) (lf 6936714444521079078934) (lf 139104664395965) (lf 139104664395965))) (node (node (lf 783718705347707014) (lf 1144016568860000314) (lf 783718705347707014) (lf 783718705347707014)) (node (lf 7047028805) (lf 927843783054671916) (lf 7047028805) (lf 7047028805)) (node (lf 13208400242012188368934) (lf 15235055652) (lf 13208400242012188368934) (lf 13208400242012188368934)) (node (lf 3375405) (lf 120957017227296) (lf 3375405) (lf 3375405)))))) (node (node (node (node (node (lf 90119) (lf 3408175) (lf 7305658340891777351716) (lf 90119)) (node (lf 1384489) (lf 963882479503720524) (lf 1384489) (lf 1384489)) (node (lf 14027399367) (lf 1116994970222805036) (lf 14027399367) (lf 14027399367)) (node (lf 131407143297191) (lf 1022424878693253158) (lf 131407143297191) (lf 131407143297191))) (node (node (lf 1646737) (lf 3408225) (lf 108863462883376) (lf 1646737)) (node (lf 7010555477762724118670) (lf 13691502668) (lf 7010555477762724118670) (lf 7010555477762724118670)) (node (lf 114912858267791) (lf 9372026949020989390894) (lf 114912858267791) (lf 114912858267791)) (node (lf 16980484301) (lf 6051207673089068548108) (lf 16980484301) (lf 16980484301))) (node (node (lf 1543675923) (lf 1105964) (lf 127556637229126) (lf 1543675923)) (node (lf 4228325415) (lf 139651667968076) (lf 4228325415) (lf 4228325415)) (node (lf 102762974726248130400632852) (lf 1008918473160163404) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 1024117) (lf 7010609502809062080526) (lf 1024117) (lf 1024117))) (node (node (lf 12550627475) (lf 113258623778860) (lf 12550627475) (lf 12550627475)) (node (lf 105015911243935) (lf 1035930179480633402) (lf 105015911243935) (lf 105015911243935)) (node (lf 1567320846489067604) (lf 1022431474018287628) (lf 1567320846489067604) (lf 1567320846489067604)) (node (lf 139104060407996) (lf 8560036930209727168534) (lf 139104060407996) (lf 139104060407996)))) (node (node (node (lf 1597575) (lf 3277113) (lf 7674692301558441803812) (lf 1597575)) (node (lf 12416524453) (lf 1135020364721520718) (lf 12416524453) (lf 12416524453)) (node (lf 1695947) (lf 139646433132588) (lf 1695947) (lf 1695947)) (node (lf 8121032745) (lf 15235153968) (lf 8121032745) (lf 8121032745))) (node (node (lf 13624270987) (lf 3359083) (lf 7969876246530466807864) (lf 13624270987)) (node (lf 16174686383) (lf 14362001452) (lf 16174686383) (lf 16174686383)) (node (lf 62128917192777) (lf 1008905279020630068) (lf 62128917192777) (lf 62128917192777)) (node (lf 17114718439) (lf 7674593209172499939340) (lf 17114718439) (lf 17114718439))) (node (node (lf 46732801155093) (lf 1106004) (lf 46732801155093) (lf 46732801155093)) (node (lf 12416622761) (lf 123159664394326) (lf 12416622761) (lf 12416622761)) (node (lf 14564384967) (lf 9372081008709192351820) (lf 14564384967) (lf 14564384967)) (node (lf 8523800663) (lf 7010438369321756573716) (lf 8523800663) (lf 8523800663))) (node (node (lf 12819095707) (lf 810743599364210734) (lf 12819095707) (lf 12819095707)) (node (lf 104466222612656) (lf 117658348077140) (lf 104466222612656) (lf 104466222612656)) (node (lf 1761487) (lf 1022413882368851988) (lf 1761487) (lf 1761487)) (node (lf 3547567) (lf 114359276273686) (lf 3547567) (lf 3547567)))) (node (node (node (lf 1613957) (lf 3260743) (lf 120957285662756) (lf 1613957)) (node (lf 24741897609229) (lf 139646903238740) (lf 24741897609229) (lf 24741897609229)) (node (lf 100344827939109294114897932) (lf 6862999539014284247086) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (node (lf 909421) (lf 1022431477373730878) (lf 909421) (lf 909421))) (node (node (lf 9961593105863934074886) (lf 3506547) (lf 8560172059089269456956) (lf 9961593105863934074886)) (node (lf 1482805) (lf 136351119769646) (lf 1482805) (lf 1482805)) (node (lf 132506252353741) (lf 9372080995515052818484) (lf 132506252353741) (lf 132506252353741)) (node (lf 132507057856689) (lf 108861046964236) (lf 132507057856689) (lf 132507057856689))) (node (node (lf 963857191877664902) (lf 16912449541) (lf 963857191877664902) (lf 963857191877664902)) (node (lf 105016045559963) (lf 138554572243056) (lf 105016045559963) (lf 105016045559963)) (node (lf 53332287332425) (lf 1080990361923141716) (lf 53332287332425) (lf 53332287332425)) (node (lf 13872496543863466033208) (lf 91269397528596) (lf 13872496543863466033208) (lf 13872496543863466033208))) (node (node (lf 15100813465) (lf 1144009971924451374) (lf 15100813465) (lf 15100813465)) (node (lf 5704884293) (lf 1117019162029260902) (lf 5704884293) (lf 5704884293)) (node (lf 1585320401323098192) (lf 1022435872735952918) (lf 1585320401323098192) (lf 1585320401323098192)) (node (lf 3260687) (lf 6936714450018637217824) (lf 3260687) (lf 3260687)))) (node (node (node (lf 335889) (lf 3375445) (lf 8560145025396877279270) (lf 335889)) (node (lf 34637904994343) (lf 1080990363466727526) (lf 34637904994343) (lf 34637904994343)) (node (lf 8707854109071898132676) (lf 7896125293534955274286) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 1859755) (lf 1044959922616074328) (lf 1859755) (lf 1859755))) (node (node (lf 3288473613) (lf 3539325) (lf 114361960628286) (lf 3288473613)) (node (lf 101716973740181) (lf 12482936890) (lf 101716973740181) (lf 101716973740181)) (node (lf 1728707) (lf 1135009369000935482) (lf 1728707) (lf 1728707)) (node (lf 2023669) (lf 87970459942926) (lf 2023669) (lf 2023669))) (node (node (lf 14563877015) (lf 117658348077061) (lf 14563877015) (lf 14563877015)) (node (lf 12685107381) (lf 95668115505198) (lf 12685107381) (lf 12685107381)) (node (lf 1117012018962432152) (lf 9298240000213807661152) (lf 1117012018962432152) (lf 1117012018962432152)) (node (lf 1024123) (lf 8560145015501272629268) (lf 1024123) (lf 1024123))) (node (node (lf 88253503491431971867082756) (lf 918836587491065914) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 8486430125394151096454) (lf 837768490630152236) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 1859779) (lf 1044959918857977888) (lf 1859779) (lf 1859779)) (node (lf 3244315) (lf 8117414157129253093408) (lf 3244315) (lf 3244315))))) (node (node (node (node (lf 155659) (lf 3178801) (lf 7674638258362913259556) (lf 155659)) (node (lf 7046766631) (lf 1080976069681348684) (lf 7046766631) (lf 7046766631)) (node (lf 14564270277) (lf 1035940071326973996) (lf 14564270277) (lf 14564270277)) (node (lf 8781695141208057757862) (lf 1044959919260631078) (lf 8781695141208057757862) (lf 8781695141208057757862))) (node (node (lf 7379454317793767374980) (lf 3514795) (lf 127555160834096) (lf 7379454317793767374980)) (node (lf 8781505959783715618958) (lf 15033679968) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 13893197967) (lf 837768492375031860) (lf 13893197967) (lf 13893197967)) (node (lf 7584211023) (lf 7231844329804901122060) (lf 7584211023) (lf 7584211023))) (node (node (lf 1812127763) (lf 12080685108) (lf 127557308317776) (lf 1812127763)) (node (lf 4228177943) (lf 126457662455886) (lf 4228177943) (lf 4228177943)) (node (lf 1761367) (lf 1135019264605585484) (lf 1761367) (lf 1761367)) (node (lf 958517) (lf 103363622961166) (lf 958517) (lf 958517))) (node (node (lf 88521357615247) (lf 117653515894789) (lf 88521357615247) (lf 88521357615247)) (node (lf 1144019321196232862) (lf 927853684028194892) (lf 1144019321196232862) (lf 1144019321196232862)) (node (lf 139103322218701) (lf 1022405085873045518) (lf 139103322218701) (lf 139103322218701)) (node (lf 14093884496544902529086) (lf 8117396137233185439766) (lf 14093884496544902529086) (lf 14093884496544902529086)))) (node (node (node (lf 1335443) (lf 3440955) (lf 7305766427282834440228) (lf 1335443)) (node (lf 15637881001) (lf 117656670355540) (lf 15637881001) (lf 15637881001)) (node (lf 44535388921869) (lf 1135024762163740716) (lf 44535388921869) (lf 44535388921869)) (node (lf 132506789404873) (lf 1022424879901212728) (lf 132506789404873) (lf 132506789404873))) (node (node (lf 1155085) (lf 3539307) (lf 8117540271112959230008) (lf 1155085)) (node (lf 1080961229026295952) (lf 16643981356) (lf 1080961229026295952) (lf 1080961229026295952)) (node (lf 101553901350691461164236816) (lf 1135006070466052148) (lf 101553901350691461164236816) (lf 101553901350691461164236816)) (node (lf 17114718383) (lf 96766418878476) (lf 17114718383) (lf 17114718383))) (node (node (lf 10182981059645284720644) (lf 15033171975) (lf 10182981059645284720644) (lf 10182981059645284720644)) (node (lf 16711622809) (lf 138552827412566) (lf 16711622809) (lf 16711622809)) (node (lf 135804250415255) (lf 8855446074954330406990) (lf 135804250415255) (lf 135804250415255)) (node (lf 974935) (lf 6789122476433113088020) (lf 974935) (lf 974935))) (node (node (lf 12819095695) (lf 927837185984806917) (lf 12819095695) (lf 12819095695)) (node (lf 103366442483872) (lf 136350046027860) (lf 103366442483872) (lf 103366442483872)) (node (lf 1695903) (lf 1022435872601735188) (lf 1695903) (lf 1695903)) (node (lf 3227913) (lf 91269800181786) (lf 3227913) (lf 3227913)))) (node (node (node (lf 581639) (lf 3457357) (lf 6936804525309719674918) (lf 581639)) (node (lf 33538393350157) (lf 1080981567373705302) (lf 33538393350157) (lf 33538393350157)) (node (lf 112713566560397) (lf 7896017207143898185774) (lf 112713566560397) (lf 112713566560397)) (node (lf 909387) (lf 15235317828) (lf 909387) (lf 909387))) (node (node (lf 113811198828687) (lf 3408249) (lf 108864268189756) (lf 113811198828687)) (node (lf 33538930286629) (lf 112162266251316) (lf 33538930286629) (lf 33538930286629)) (node (lf 132506252353681) (lf 8265060181606887161914) (lf 132506252353681) (lf 132506252353681)) (node (lf 1085498367919587504) (lf 127552744914956) (lf 1085498367919587504) (lf 1085498367919587504))) (node (node (lf 2214797335) (lf 17046683653) (lf 2214797335) (lf 2214797335)) (node (lf 105015911211163) (lf 139654889193596) (lf 105015911211163) (lf 105015911211163)) (node (lf 103971162662587912732344344) (lf 1144050653250650196) (lf 103971162662587912732344344) (lf 103971162662587912732344344)) (node (lf 136905775456441) (lf 7010591491709087449108) (lf 136905775456441) (lf 136905775456441))) (node (node (lf 2617548835) (lf 927840488210939956) (lf 2617548835) (lf 2617548835)) (node (lf 112163408068740) (lf 1135043456143425656) (lf 112163408068740) (lf 112163408068740)) (node (lf 15101305049) (lf 1022405086678351898) (lf 15101305049) (lf 15101305049)) (node (lf 3227925) (lf 91270202834976) (lf 3227925) (lf 3227925)))) (node (node (node (lf 79791760605869320014184452) (lf 3408215) (lf 114360350015526) (lf 79791760605869320014184452)) (node (lf 91277957943850287122169894) (lf 1144040758115811430) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (node (lf 8707854107422429315212) (lf 8486430111093989425198) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 925805) (lf 15571116136) (lf 925805) (lf 925805))) (node (node (lf 5436219409) (lf 3441023) (lf 127556100358206) (lf 5436219409)) (node (lf 101716973625493) (lf 131953878499386) (lf 101716973625493) (lf 101716973625493)) (node (lf 51132995625029) (lf 9371909862027747311674) (lf 51132995625029) (lf 51132995625029)) (node (lf 2023651) (lf 7674584203072756809742) (lf 2023651) (lf 2023651))) (node (node (lf 12416458905) (lf 138549069406332) (lf 12416458905) (lf 12416458905)) (node (lf 138551150198964) (lf 1135002774213197870) (lf 138551150198964) (lf 138551150198964)) (node (lf 1810635) (lf 9298240003512342544486) (lf 1810635) (lf 1810635)) (node (lf 14020088513050675347548) (lf 114359142055956) (lf 14020088513050675347548) (lf 14020088513050675347548))) (node (node (lf 98967322140804) (lf 963872583764852794) (lf 98967322140804) (lf 98967322140804)) (node (lf 1646665) (lf 963869282075574316) (lf 1646665) (lf 1646665)) (node (lf 1603345246266916932) (lf 1022418281489170468) (lf 1603345246266916932) (lf 1603345246266916932)) (node (lf 3244321) (lf 104464342564896) (lf 3244321) (lf 3244321))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3424565) (lf 7010591500505180471332) (lf 77978150488493595035746308)) (node (lf 3825606697) (lf 1144026464464650316) (lf 3825606697) (lf 3825606697)) (node (lf 15638143177) (lf 113255335444524) (lf 15638143177) (lf 15638143177)) (node (lf 8121032807) (lf 1022420481317765168) (lf 8121032807) (lf 8121032807))) (node (node (lf 1812062219) (lf 3457381) (lf 7969840217733447778360) (lf 1812062219)) (node (lf 62125695688745) (lf 16912728188) (lf 62125695688745) (lf 62125695688745)) (node (lf 1712209) (lf 7896125296833490157620) (lf 1712209) (lf 1712209)) (node (lf 7449927727) (lf 6936714439023520940044) (lf 7449927727) (lf 7449927727))) (node (node (lf 14161191059) (lf 12482723847) (lf 14161191059) (lf 14161191059)) (node (lf 1515577) (lf 139651802185806) (lf 1515577) (lf 1515577)) (node (lf 65426780905495) (lf 8855446073854818779212) (lf 65426780905495) (lf 65426780905495)) (node (lf 16980549813) (lf 107761669537806) (lf 16980549813) (lf 16980549813))) (node (node (lf 10805829783) (lf 126450682658823) (lf 10805829783) (lf 10805829783)) (node (lf 12819308721) (lf 1035940075085283404) (lf 12819308721) (lf 12819308721)) (node (lf 2089185) (lf 1022420479036063758) (lf 2089185) (lf 2089185)) (node (lf 140204243271870) (lf 103364159832086) (lf 140204243271870) (lf 140204243271870)))) (node (node (node (lf 1089541) (lf 3350935) (lf 7674728330355460833316) (lf 1089541)) (node (lf 3959808043) (lf 123151745449991) (lf 3959808043) (lf 3959808043)) (node (lf 51132727140421) (lf 1144037459110920236) (lf 51132727140421) (lf 51132727140421)) (node (lf 136905372803273) (lf 1022421581634715708) (lf 136905372803273) (lf 136905372803273))) (node (node (lf 79174300680324) (lf 3441009) (lf 127555697705016) (lf 79174300680324)) (node (lf 483379) (lf 102266258800686) (lf 483379) (lf 483379)) (node (lf 114912858316945) (lf 8855401024664405458996) (lf 114912858316945) (lf 114912858316945)) (node (lf 62129454063665) (lf 8117414146134136815628) (lf 62129454063665) (lf 62129454063665))) (node (node (lf 98966046916740) (lf 15436144742) (lf 98966046916740) (lf 98966046916740)) (node (lf 34638710399003) (lf 136354475212896) (lf 34638710399003) (lf 34638710399003)) (node (lf 16577650839) (lf 9372081009808703979598) (lf 16577650839) (lf 16577650839)) (node (lf 17114783975) (lf 6936714443421567451156) (lf 17114783975) (lf 17114783975))) (node (node (lf 1297089471455625232) (lf 963865986829303854) (lf 1297089471455625232) (lf 1297089471455625232)) (node (lf 13356277955) (lf 1080981568917209174) (lf 13356277955) (lf 13356277955)) (node (lf 17114521759) (lf 1022407285433204758) (lf 17114521759) (lf 17114521759)) (node (lf 3178765) (lf 103364428267546) (lf 3178765) (lf 3178765)))) (node (node (node (lf 1630343) (lf 3440975) (lf 101166210285606) (lf 1630343)) (node (lf 59927477723149) (lf 1144031961552699399) (lf 59927477723149) (lf 59927477723149)) (node (lf 114912724033677) (lf 7527109347266800336942) (lf 114912724033677) (lf 114912724033677)) (node (lf 1958125) (lf 1044959921408114758) (lf 1958125) (lf 1958125))) (node (node (lf 7600842271574581174406) (lf 3187075) (lf 120958896275516) (lf 7600842271574581174406)) (node (lf 64325524299797) (lf 123157382692916) (lf 64325524299797) (lf 64325524299797)) (node (lf 8855446076609906966672) (lf 927843783457488954) (lf 8855446076609906966672) (lf 8855446076609906966672)) (node (lf 1085497268139327664) (lf 81373390077966) (lf 1085497268139327664) (lf 1085497268139327664))) (node (node (lf 3825410069) (lf 10604290092) (lf 3825410069) (lf 3825410069)) (node (lf 846779546229620890) (lf 112160789856300) (lf 846779546229620890) (lf 846779546229620890)) (node (lf 136904298930391) (lf 9371954913417183887446) (lf 136904298930391) (lf 136904298930391)) (node (lf 136905641107641) (lf 8117396136133673811988) (lf 136905641107641) (lf 136905641107641))) (node (node (lf 12013838499) (lf 1035926879268028468) (lf 12013838499) (lf 12013838499)) (node (lf 98530627489893313900199942) (lf 837765192095219756) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 15101272225) (lf 1022408385615937568) (lf 15101272225) (lf 15101272225)) (node (lf 3162391) (lf 96767761055776) (lf 3162391) (lf 3162391)))) (node (node (node (lf 1384583) (lf 3178841) (lf 101166881374256) (lf 1384583)) (node (lf 105015240155303) (lf 1144050653720461432) (lf 105015240155303) (lf 105015240155303)) (node (lf 61028331806791) (lf 1144009971320127534) (lf 61028331806791) (lf 61028331806791)) (node (lf 1024109) (lf 6936615359831718608908) (lf 1024109) (lf 1024109))) (node (node (lf 14026940559) (lf 95666571689989) (lf 8560226106682844512324) (lf 14026940559)) (node (lf 6936804533563976614036) (lf 113263388508236) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 51133264076821) (lf 9372026955618059157562) (lf 51133264076821) (lf 51133264076821)) (node (lf 1859763) (lf 8560036925811680657422) (lf 1859763) (lf 1859763))) (node (node (lf 1269787) (lf 98964972404780) (lf 1269787) (lf 1269787)) (node (lf 69823216705583) (lf 1116991674238566452) (lf 69823216705583) (lf 69823216705583)) (node (lf 1663131) (lf 9372081028500401651824) (lf 1663131) (lf 1663131)) (node (lf 114852565098911132447113276) (lf 6789122477532624715798) (lf 114852565098911132447113276) (lf 114852565098911132447113276))) (node (node (lf 88859811084653856798556166) (lf 1116994971095728186) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 7047028807) (lf 1135006070465789996) (lf 7047028807) (lf 7047028807)) (node (lf 1892455) (lf 1022425978070679588) (lf 1892455) (lf 1892455)) (node (lf 3227941) (lf 8117504229121800667168) (lf 3227941) (lf 3227941))))) (node (node (node (node (lf 1597573) (lf 3424567) (lf 8117396144929766834212) (lf 1597573)) (node (lf 11879653543) (lf 1008919575289135182) (lf 11879653543) (lf 11879653543)) (node (lf 13893214411) (lf 126450682986540) (lf 13893214411) (lf 13893214411)) (node (lf 8121098345) (lf 1022431476434206768) (lf 8121098345) (lf 8121098345))) (node (node (lf 11476770955) (lf 3408231) (lf 7674701319752812838968) (lf 11476770955)) (node (lf 11216124826914795094032) (lf 12482723884) (lf 11216124826914795094032) (lf 11216124826914795094032)) (node (lf 53331750412361) (lf 9371864822732938641460) (lf 53331750412361) (lf 53331750412361)) (node (lf 16175194343) (lf 7674584201973245181964) (lf 16175194343) (lf 16175194343))) (node (node (lf 12013756563) (lf 13691314252) (lf 12013756563) (lf 12013756563)) (node (lf 8120639529) (lf 16107044948) (lf 8120639529) (lf 8120639529)) (node (lf 12618104419557713690646) (lf 9298194953222417596492) (lf 12618104419557713690646) (lf 12618104419557713690646)) (node (lf 8121147495) (lf 120955809267726) (lf 8121147495) (lf 8121147495))) (node (node (lf 105014032031895) (lf 138546786959365) (lf 105014032031895) (lf 105014032031895)) (node (lf 12685090977) (lf 1144026466142371916) (lf 12685090977) (lf 12685090977)) (node (lf 15101255839) (lf 15234875406) (lf 15101255839) (lf 15101255839)) (node (lf 3260675) (lf 104463671476246) (lf 3260675) (lf 3260675)))) (node (node (node (lf 565253) (lf 3260741) (lf 108862657576996) (lf 565253)) (node (lf 12550758563) (lf 136348368306260) (lf 12550758563) (lf 12550758563)) (node (lf 59928551661581) (lf 1144046255204073516) (lf 59928551661581) (lf 59928551661581)) (node (lf 1080992019110232232) (lf 1022435875286089788) (lf 1080992019110232232) (lf 1080992019110232232))) (node (node (lf 1171471) (lf 3359091) (lf 7969849227131725791292) (lf 1171471)) (node (lf 12148170899) (lf 117659421818926) (lf 12148170899) (lf 12148170899)) (node (lf 123709085573265) (lf 9371954894725486215220) (lf 123709085573265) (lf 123709085573265)) (node (lf 13577312604388730732592) (lf 8560145011103226118156) (lf 13577312604388730732592) (lf 13577312604388730732592))) (node (node (lf 118208171548823) (lf 16643981317) (lf 118208171548823) (lf 118208171548823)) (node (lf 94905178124558541550600218) (lf 136354877866086) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 66526426882133) (lf 1035951066443415636) (lf 66526426882133) (lf 66526426882133)) (node (lf 2039929) (lf 7969732111551181389844) (lf 2039929) (lf 2039929))) (node (node (lf 1297089471455625232) (lf 1080959577006932014) (lf 1297089471455625232) (lf 1297089471455625232)) (node (lf 1613893) (lf 1080987066475348064) (lf 1613893) (lf 1613893)) (node (lf 53332555800657) (lf 1022420479572934678) (lf 53332555800657) (lf 53332555800657)) (node (lf 3326221) (lf 118757591285786) (lf 3326221) (lf 3326221)))) (node (node (node (lf 204805) (lf 3211601) (lf 7231979452087373643814) (lf 204805)) (node (lf 90673421238057828838834188) (lf 1117015861816655968) (lf 90673421238057828838834188) (lf 90673421238057828838834188)) (node (lf 130306960629957) (lf 8855274920576303972398) (lf 130306960629957) (lf 130306960629957)) (node (lf 1958115) (lf 1044959922079203408) (lf 1958115) (lf 1958115))) (node (node (lf 2214731791) (lf 3416479) (lf 8560172060188781084734) (lf 2214731791)) (node (lf 93091568025196665124454420) (lf 138550545711156) (lf 93091568025196665124454420) (lf 93091568025196665124454420)) (node (lf 5839167571) (lf 9298086856935755857978) (lf 5839167571) (lf 5839167571)) (node (lf 974931) (lf 84671925010446) (lf 974931) (lf 974931))) (node (node (lf 5973155865) (lf 98966650789940) (lf 5973155865) (lf 5973155865)) (node (lf 68723570860085) (lf 138549069316140) (lf 68723570860085) (lf 68723570860085)) (node (lf 136904298930329) (lf 9372062999808240975958) (lf 136904298930329) (lf 136904298930329)) (node (lf 1121531563521802424) (lf 103364025614356) (lf 1121531563521802424) (lf 1121531563521802424))) (node (node (lf 8338730055520019054755) (lf 1135006071070359604) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 127008023060679) (lf 963865983540641836) (lf 127008023060679) (lf 127008023060679)) (node (lf 123709890896033) (lf 1022424878290599968) (lf 123709890896033) (lf 123709890896033)) (node (lf 3293463) (lf 8560118000500578123808) (lf 3293463) (lf 3293463)))) (node (node (node (lf 1384581) (lf 3342681) (lf 8560145030894435418160) (lf 1384581)) (node (lf 131403519221903) (lf 1294380) (lf 131403519221903) (lf 131403519221903)) (node (lf 100949364581849158054887438) (lf 9298167915131978907694) (lf 100949364581849158054887438) (lf 100949364581849158054887438)) (node (lf 8389500973) (lf 6051198665889813790732) (lf 8389500973) (lf 8389500973))) (node (node (lf 11879587985) (lf 1294469) (lf 127556503011396) (lf 11879587985)) (node (lf 9002857884217955877012) (lf 126457528238156) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 51132995510293) (lf 8855365009061525962828) (lf 51132995510293) (lf 51132995510293)) (node (lf 8389599349) (lf 96766553096206) (lf 8389599349) (lf 8389599349))) (node (node (lf 10671579283) (lf 112155286667269) (lf 10671579283) (lf 10671579283)) (node (lf 17114325179) (lf 927843788423544890) (lf 17114325179) (lf 17114325179)) (node (lf 68725987057749) (lf 1022407284762116108) (lf 68725987057749) (lf 68725987057749)) (node (lf 139104127525053) (lf 7010501420816051503126) (lf 139104127525053) (lf 139104127525053))) (node (node (lf 8486285992611741450374) (lf 1144016568994218042) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 5973352521) (lf 102260219002924) (lf 5973352521) (lf 5973352521)) (node (lf 13208364209916567142438) (lf 11006861348) (lf 13208364209916567142438) (lf 13208364209916567142438)) (node (lf 3391789) (lf 127554087092256) (lf 3391789) (lf 3391789)))))))
set_option maxRecDepth 524288 in
private def p38214 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x15f48a44ee98e6a155c3ad48a18d4a0a9c367447b8e4a1a643b4837903ea3ba4803847b224d215e45088d310ad4a6e87085ed20694a6619582fca52f22ec44b40c38092030a94ac6930bf51ebe46587af00dd1fce43281b7106e1fca949c4ad249b493403752918e0e19dc17e82fb03c20d6c2f88771251f225446988e0a51b0594047528ba4c2497c3af528990ee1f5e46b87d6a50f157c047525f82de497a460c8df11821b92942c1b724d349a43ed5283a4fa04ac940c8790f9b23643e6527f97f20d7c604527d87f6155293dd2630f5906fe3f781bea4f3041c09d527782ce05028d0c1b50f7346843dc52758abe49ce267808ea4e323bc40fc8d3103d49be38788c391a6230c372487b919621ea936c7eb0f83235c3e0526b836e21ec934c8cb0fdd499e918883090e71cac28c88730bf5499642f926391b21ee2930c17124bf03fc047525d86c20d7c4bb525b88261d6a92cc101011d495e1b883aca4ab1ee446c87d8a4a7219c28352518aaa1ec603787b110f9493692687aea49f21ec926c8cb10c1492e1ce86cea493014414847f791961fda923c39d0eb9491607b808ea48705cc0475241855a0aac047433f846a0d8419f523f8d4a0a328f3c6af23cd48f639b86a70f2d48ee3b583751119482e905879690e3234c43852398bda410291bc103011d48d641c8832a4672084918c8bb114546ee3b58375237548be448884b0bea0954223522d87c6182a915c8e910561e3e3b4878f0dc20cea914d15b11b5489e8ed866aa44b0da48a7484d909a488e46f8886a4430f5472c485391d6214a90fc7250d261e3290ec6650dea15e290dc3d50bf545568aa8350a4331a0c3c152178822023a8efc4970c261b3288bd11506ae445c16091dea29f1e143c386ed229d48563f587e391ae1f8a909c7f124231ec403751158cd208fc1209114a41f1fbc412c8cb1049483645488df10a920a64418828a4171bcc1a852098d1a1e32903c6a50da522ae4558654a40b1c2465647a18f422372901c49d0d791ea63d488db0ee1480611d837b06a947fe11d866a8f271da43c951fd848206241ab51fb810e022c0e551f98d321e4a446c7290f211e963d2888ca3ef04640a451f58d1a47a6394878c8acb19fc8f4878c8ac315840458564a3e71a6c3b4872906f21e3a8f8c7690ede47be40691ed8ed21c94349878ea3d7179435483e30e7618423bcc67d0e121de28f4c80d0ee9479e1c48796a3cb17942f481fe914f1ea44538654900f195413788a911be201a8f1c7770caa236c47588a6a3c30a9c1d551df858610ac2148034884b10942108034a3bb470447751db8bce17a401a51d986fa0d628ebc7270f194756471884f9176213a8e9c18506a947462c786870f0d473e35d91cd91ba237c45a51cba23622ca8e4c68d238f1da43c751c5819e08ec1c3828ca38708ec146482d852a1af2406d1b311d11e8e41688310f421e8c403889f115609c4300847b0ca91e9e3d3880c901320248e0c8d3114146fe119829504dd448e8918654a37b0f543004873914622ec43951afa35e09ba8ddc2b7067546e632686530d7a099424051b789be14628dac18506b11e363b4878ca36723ac46d51b19176202a8d7c80b117623c28d6c1fd0d5608028d5c05503fa1aac8be47b191621ec28d4c3b707cd0c06022821d03a607aa17bc2f70dda0c028d3c055043e09dc0fe51a582aa042409481b923471f348d0c8d90fd9467e07281b4822b045c08a86faa33b0aec1a840b78d4a02f405b8685014208f43354fdf80861c5409c4fd58a4614a437d4fd19fbe3f4410d8fd49fbf085c10c8fdea337010c0b5808ea3171814205918aa333074c0f443bb80ae0eec20f83e4a25b0d8489651978d0a18fa8cac011000213fc1e4518b80aa462a8c9c0550442023a098c113026146460c5834f0aee19aa8c7c11302d604c28c6c4230cd5462e100803307d14626203848509b1461e02b840b011d46167ff86b71ff1460e08982ef0261460602080b6a2ff0e641d190808feb23643fa517980aa45e28bec21d00aa074c100517b84ee45da8bcc201003a023a8bbc055043e080a421c8d7108545d63989170a2e7130c04751718d5e0e0c3cb516f865a0cbc047516d882a023a8b5d1650eee45a646d91678f5222fc37251658c9a1b9419d91639186234c4175161822204da8afc0830ac522b642886550f4a22b28aec4df0a7a14620bfc17f030600d28adc8eb105545663b482b70e520d0c89c878e89af44f42e344d189a2021c26b515786aa0d4c32e91558dda1e0a8a9c49b0b9545463b483770d3608dc3c99139067d44c6387867b2261453e32e8350a29b0aec17f514b8afa19e41e3850d05a617d28a4c53d0b8d451e3ed88cb0f8945162118578a2871bac2bc514186560bea89fc40f0eb544f688d8884a2771c4c3c251358e1619fc1b18770a25b1da489a87a911b644b441687a111da1e443c986d90c8e1dc2896c33d0dba44b289cc8ed226f237c41651358ed220ac474833d0dc21e42899c2b5067544c60f285f4a25f126c2e3512d867e19343b8512b8f82235c42e51298ed21a6c11991278f1e449632a88ed2247237c45451218dfe19f43b8511f856e0d0288ec3b7080a0f3288dc8eb11d144663d288f2a22f15e437c8356a22b15e427384e9006918f620d83d508f918ee31d808d0c79) (ReplayFast.packedGroup 6 0x18428b0c04322c1050e0298142828b014c0a2414980a605220a3c053028d035e02880d681a3014406840d380a2034a05cc041017102f602080bc826b010c09a414180a6050209cc0430271183e2f2860e8c1b1794306460b8bca182a0f7c04503dd07ae02281ea83db01140f643cb808e0f2a1e7c047079d0f3602383cc87a3011c1e851358ece44d2241c051090523a602288e8a3cb01548f2511d808e4472906d20d0ca94b9e127824b1d454b96213866a8f331e6400b52e387e64a4a970c0d1014a029e053866a90b71bec091885a89cb199c120823f0df6138c2728034a2333fa486885c521a9216e333885aa1eb056401f90f490b7199405691da8f2b1da434c84810f2a446442d448381ee120c96d52dd8dd21bbc3ad52db814e034a96bc05100aa0a2a969c67b03ca0962916c7350d461794316922ca577106c24d84809ab31c943938d58a0d73c4c1349068990741ac87f47658d361a4c64147638ec61b9c3b2529fa02a178a943c4e51ec5447e204840f077940562ae92869ec7156c29c48e980ee00940f548bf8aba15c42f148a99da23d9423c8f6290571a8c25a86d289df1a8c26086d288f71a8c31b84bb0d9901c6040807f008a010c03d807d129201c4450862d08f613bc1ad92e310330cac17b44ef810201fc03d807d00e20a9c35286d3114218b423d91751292206438a832b25321bcc3af882b09dd20ce4198839257520ae33f807b00fe01f4040917922ea20ac11a895123761c1c3d4c7670f5120ae040807f00f601f423d82a70d4a20ac14783ad0bc2228e0cd81ca90570e044b044ef932a25f44d1870709dd20660388949114601ec03f807d114218b40409179054e1a9423d861322ea405414482310cd220644158375115120ae383867f0ece278c53782b30e5a07942f892d3112a23ac469882b117e238488f86e50eee05dc26e88978af615e240cc7070cfe1a943b389c913e627f40f287250d260acc2f892d3112e23ac45d889d11d220642fe82db060e1e5280ac7070cfe228431686a522ea1d9c1b88381202a25828f7d11b112122a633f87670e0e22a480ac235202a278c4eb86932365405611a81e5056a4a7c96948a9808a40544e448a3810201fc03d807d00e22284316847b22ea25244bb899512fa268c38584ef86ea47bc96b447b854e1a9411d837b22f20a22038c949008601c400e804500fe13bc23d871506564a6417b82b10de607f41ad875d2596184c451837125aa4ad4454837306ea271295ac97106e625f2451c767140222a411a833b106222ec4518909126a4abe34b872d25c922a633f87670082011c4d589f30e0e08cc0fa86970e5a17f444e889f11d6237c44888db11524ad42f74a01932a25c44be86970e5a07d411b92ae88f7252427792e308f64b5450089a71392278c33b92238e0e08dc752c37725b528064a484ef25c611ec75292d503ca28044d589c506ea4b82500ca0124454ad63bb86550af61064218846f13cd488e022901583ca40d2752d2d512e213bc7528a0186e60de44fe48dda4462372405c1c5075911ee4a484ef25c61d9c038801d00fe0dc40fe92cb08f6269c4e489d70cee08dc15b833b03ea1cb434b88310f4622ec4e7880b11461a8c13790150bf911ee4a484ef25c64b9c15983710ece079423d89ab046a0cec41588eb25ba26ca23dc94909de4b8c97381e5003a006433f870b00e201fc0fe92cb06e21d9c03d8041003e0114023808104664ad4899882b11d622443fe88db25a617d412f87770cc21a84351857b087a03541f3846f1416280423d8a16a56b07949658045256a27ca973c3711d4b13bc75252e583ea17f2971d25d13920d8c4be52db8d3646ce3b391b29d4b1c2c3b3897112fa44cc33b87a8901323ac47491ec89df13bc38a82bb253113be038807f003a07f4965804500824b6c96a84ef10120d8c4d389e313ae0de40fa900504aa3a92404c043008a25c44d18977132a0de40fa900505aa3d12277c07100fe00740fe8041008a011c48289510e5213bc4d389d70d3608cc1bc81f520be401475285ed049a17f4404826e89df19fc0f282b30e161ca4038807f003a07f402292e106f213bc16d8307201513be3b38819103622ec41c889711ce23242fa87770dca13bc4d952e1808a40d296fc891102a17c416d8613062e1d7296ec7070cee1d9c448881511b617d416f84ff0eed4b6e1be88fea5b31c1c96bc6770ee31d9c3b852cb8bca4b2a96ac73125414b4e44887fd0be2096480ac61305261b3a7bed0151efa0c2c80152d19032200e45d8802a59f40ac7af82d321314b360208047098e11c23b9c7670ee544ce11b9132a59718b43999126a59307c4963c29304dd4b160f2902aa5871a8c25e86d2a58318b4941c69f0d9d48ae0f29012a3671dc48d9922a90b322ec42c47a98f5220aa87ac4fb250541ae83585f921e94a66021804525314afe16286faa57b1dac11b837306754aee47a91eca5730b6c95bc8971176206295ac1f520154ace44a88d310014ac640a82daa55f17f4933833aa55b198c36952aba36220c2954cf6105a6426a8b1d1630dc94a9e1048e0ea4f749ec03752a58d4612f436652a3878e40f2950c6a10f2d4a7e475882b067511ee119867b03ca11ea94ec1e5200541563509051870a1e5a800c045008e400482a85ed20a1449e34f860ca00f)) (q (ReplayFast.packedGroup 6 0x4fa607680e31dc14f9e7298e0b0bf2399a9f2c4f702554f8e33f87090ee145662029158a7c3225447753df8e0e47c29eec047008211aa9edc16d02714f660b88563010e072a9ebc4df0a0d4f5607c80bca7a703cc06b53d18f9a1f629e7c0f101794f3634d91c6a7971c5c1b582bb0f0619741ab53c9842a48429e3c3890476479c3798358a78b0d4c1aa86f30cc61e5a9e1c679274d4efe3de87d0997748449df4c359976079461a53c18e3a1e429dfc87d0aa14ef693280b4a77704640a153b999ba126c66853b786d61e0a9dac7110e1a32aa1f1c6a90e760f8c30553b383ca1c3c2f853b18566230a9d7c35f11754eb638b8782a4170dfc1b4936924161e0a9d5c71706da1e0a9d4c1e505b54e9e1e385f4a74b0aec272919ca7471e843bb53a18ede20343c8539f8aae4e529cec73b0df54e1e385867f270d4e6e04d8034a73319fc3b753978e664e3a9bec37b26f94e5639a938ea7271cc49c753918a7e146a9b9c2b726e54e3e38a832b0ebd4e360b08140a717477495753898e5a07d49579233a4660c429c3c3630eed4e1639688c2a7070aec1a95381860a230a9bfc24106a94df611d934ea6f722543a34835906a1f3c0945213a42606d29bcc08d011215aa9bbc1f520d1147e1e9851ea6eb1bfc9795373856632428a0c71522814dc60b38146a6df03e4235536d8442080a9b5c0850112072a905c6570cba482a9b4c6e70dda1e5c3318350a44f06240c3834f244d4d9e04184daa6cb0aec17d536382c605029b0c3170e8d4d7e26f85048597137c165535d85761bea165c869112a230c28382cb0e8d4d6e92684aaa6b323b43d0876ea6af19dc383876ea6ab027c8c053538e121c9c29e9351a68a17229a7c36723394d361dc83caa6970dec9855349901a1e329a3c32b0eb94d1644388850f42446c9a1c76f0c8e1e329a0c3d30a314cfe309933d87a6182a99dc56d0df54ce64068770a66f1aac305533583ae07aa999c86d11c94cc61db83e4a5ff1604979849b24f349e4472486b8cf214f438684df0afa0f1c2828441109e21aa2c7c58f25fd4cbe11181fca65b076c0fe532b8792210403753298812102c3ad5327918e1d0c43188cca64b14f42bf870909be14643b787a110dd4c8e46088eca643028c068531f8e26497c20b875ea63b1e84467531b82324c660b28140a62f00c41f35315839245ba989c22f0c7d4c4638086170e894c3e146828f04720802986c16b02694c2e11d8350a613079489948138f5a204c14f53078c2e46e633c91b8a60b1e6c3e153038fae1e7a980c58b0f014bfe3438780a5fb028c06952f98e5623c497c88eea5f70a94151808ea5f348c443892950a32184c29d8762a5ef17bc97ac50510da2262979c58125e319f43b752e38d0e16343c052e18e7245c231ec49b0c794b7e07b80d6a5231a1c3c152878202072a93cc7a50b8d45262bf9148a4eb06cc1d6525f8e261d72917c22d0c7d486e08c8140a37f1c0c2a4874285431eb440982a0a3730f1c2f751918a861d0a8c1c237068545ae11281eaa2cb03d406b5159876e0fa28a5c53f0e8544ce38792de94034ad450047a38d3a1e8a7b1c1a7232123ae02792e291bf1d9c94848d98cf648ba46bc69d237115963b3856491a71d9c8b548d18e1e452a465c05125c123262669274816f010405b46498c924592463c72b243523161ba91588c7b1a5431e413d827a4a1a45dc76b226522e60259278916308ac92f48af8e6a3d8a19fc76b067d227634891be911b1da4446489382d6460a094c03b0251079e01e81e6879300fc1e440b5807202d2058c039016102ce01c80b28277012c09d412d807604b2060c0490181031602480c4818f012406341f7809a07da097c03b025d04ae01d812a87b3013c1ec43db809e0f6a1ebc04f07ad0f7602783dc8f231da43c847ff91be1ffa447c8df1125218e475889c802f22c400b483f916220fa3dec8b10f791f1e45887c6908f22c443148459162211a3cec8cb0f3920f6465883c8ff7232c3fd47db91961f6a3e7c8cb0f9d20e64658844903720e440d48059072201243ac88f10e921b6447886c90a3223c42848ab917622aa452c8bb1171225646988d0902f234c40b486991a621a2440c8d3112920de41b8880908320dc420487f906e21fa432c83710c9212641b88489107220c45248139106204a3fcc8830ff11e6e46c879a9077236441d47e591b21f923ccc8d70f311b9646486e48f6b231c37247b3918a1b9232ac8af0ca901be3da806e8f5b1ecc03747ab8f5a01ba3cfc7ab00dd005e3cf80168f3b1e7400b479b8f36005a977c8f5238d47e63b491f886771dac19d43438ed60d0a19ec76b06790d063b583408edf1d9c3b747778ece1dda3bac7670ee944863b39120a5b7014496d511f8bce447a93bc05324ed4a6638a9298a24f1794893482b8d0a20aa966c685259946ae10e91aaa35b01548d652ed81f646028d4c0572351471635891c4a3ef014c8fb52eb8d32475a8ccc21d2331463e021918ea317088c8c54131808604c2974c09d230107f602a81fc83ff01540ff420180aa0802102c05504090fa602b83e887db015c1f643e780ae0f9a1f2c05707c90fae02b83ea8407015410141e9808a07a205dc0410175077e2f481de877b179c1de4137808604da099c0430265035602880d481b3014406c46118bca) (q (ReplayFast.packedGroup 6 0x53569fe8abc87172a04a6a8acb071616e491e8abb0d2a2b0aa6aca810d3216bc55d54d3a9a61d8c2ae855f0daf490436ac6d70cae1b52a69c4cf0baa13348b78762a99f1a1426386cca9971c4c90c54c18a860c7485854738df25302979d2f30df251cc565890912160dfca60c56d0aea44541ac533d85664c9e3979166a64b00bc0fe52f3a5e6532c3978abea5e7532ca67932725e619c43398ac929a22ae2979d4cb299e4c949938ac128e62b2c2d68abb09461a3c55f94d70d72184c97994d511ca1e9455e914929a54bcea398acb0e622b0455d84a30d1e526c55c841b29822b2497988e310b218f423e933d15855306a3994c0a9af1cc4a4d88b511661e8442994d51572106c31e92f308fa2b0c56483d30bca1c4c305932d0df5535655e946d29a72b24a68c71325c54c9e5609473159616b455d8abf29362b1c2a19327158651cc565837f24794c96a398acb2996533c2d68ac115761a9c9058ac90ce22afc56183d5264a2af2993c68f0c3a4c9aa67d4730b2e2b2aa66c165028d532ea3985a91595532647188a50d71531e2ba9116a8e751cc56094c58b322a020dfc7af037d530e20d847ca977187c3a154738e521a343c688f111da23cc45287a10f4a51cc56494bb158e1c4c1b487850f0615ec3368687157212942e386b90a76184c30a875b0e662b0aa5dc68d0f1a23b43d094731592482c565871d0d1a1e3447788950c3e1c741708ac1293652ec3a154bf85c22b04270949b0bca1ceca5f86fb24160ac415d8acb0e522ad43b4836924322b1497187850f06482454d8ab90af619b447888ef11e607942528abd252e230c3d285f509d6171aa5fd4bf2983482c56554bf8e262b1c1708ac10e3a2af42a48717156a1bb4a4d831d0e8e0da4466911b0f220dc454094bd830a0d4aa5dc549157952e61bf8796a95f19fc54d54aba46a4bba9fbd4810be11deea4d87468be752043a142e18ef60b843898ac70e2e2ad455e91d115720f1c2f98ab70b161e1c8a7868306e22b1430f920b15960c749fb45f38b160b8438b8ab5056a2af43bd91d115720f1c3898ac7295e526c3c3868315362b140f2861f297222442f9477b85c21c4c5638717156a2af4a4d835b0ef652bc1b494ab15362adc33d823503ca52e444887fd0be20964309861f0c2e0a4c5629283158552e63b5949b22ce137c2c98abea96f471c328833a85bb205c44a88c305ba13b43a354b5912a22daa59c73b0c150b861708ac50d064c02170c2e10f67162c3c242e18b1e2ae433982e1158e52bca4d835b2602196c3bf8a9b0c3e0da455b823506da2ad415a81e50f6617c426e889122b60d040bb85788f671dac15a81e50f664a5c2f854b18e821412a57c7210e3a2afc2ce8acaa95b22ac3d954ab86da0da455a82b5156d52a69f091c685c3162c17054a78bde1104a50c851113144fe1e88411227d0b862c787810f0a19b41ad836d157a2ae41e38a9b29362ad40f285f51122226c94b881b29420b842ab8abf09be165c56587270ed20acc3d954a5845207ba170c75b05c2528e20883d0a943526c38d87310e6a2b2c55f876909be40e6159916685c31d6c3af8317045e0b840f7903b09ee40e2a4fc411079552761ea8872a9371c3455e549986da1e12a4bc68d0ce6129435c5495846a0ceaa49c6872755524611a8a9aa8df1a3438e861f28de471aa47c4290795523637982f8a8fb51f44785489857652228fec42323fa11bc23380fd2301522e0c39489a29a0be40b58132a90f223c45a53fba7f623baa42c61f0be252043a254838c3e17baa40c88f119d51fe88d91c6a8fb229435d54738ce251caa3dc70b06be1dc2a3cd13d0f1951de8e5878ca8eb05b42b15473a8da2af2a38c4e10df551be8e586b8a8db15fc384876ea65b18d49968610a8d351a493b546b8c7201c4047546982360474a33c7530e9a1beaa32c11528ad518e06f81b4a8c30514a2fc11d02361beaa2ec09b01e246023e4c8490f91516e083812c88e3195c330846a88cb11c432d846888a31194228866a8fe703b43f984a8a8b30b0411f8356a8af05a4099545582ca0884198406b807203a43cf406780da01ac0339453a4d6153aa28c2ef0269513e2ed86d2a89b21243f0544b879221043df54498206136aa23c45b09b5511607e84d8a83f025ca0f93ea985b195c330846c983730b42a48543183530b6611853d1859510e046808509b151063ac8642a87f046493b543da7b604cc2b587150229473e33891cea8770fdc3d754398e2e1e22a1bc44b08ba19aaa1ac213007a012c0a89210a86708bc20b87590c8950c608f86faa85f041c09553d182564f4445c542d843a07f2a15c52d028950a62878562a84f044c09954258eb20cc2a11d3bf02555086084812aa83f505405a541d890a14d41f2541b813a02e2a0cc3b70799505e04980c30166505693187c2a82704a49e8813aa8230edc1e5540f8e721e5aa06c09301891f9e087817b02761f6c3f3540b812a02c40bd94098fc61edaa03c09b01e2034a3c7d11b22b61e3aa02c8ab106223c43c75403a38e500689c833aa39f473c3b753ff844e07a29fec7090afe1dca90bc047242d4fee44a8744a7f31c34387870119594fde380871d0e8a23544669297223617bc9fac647238d4fce8b188baa7e3459c46653efa51e17ba9f6c0e101be3f4a9f5c0970185) (ReplayFast.packedGroup 6 0x55ee23c80c2aaf309a40605539807654e2abbc03b02b20ffca9c5321876617e41ec41a383464c829dec3f901c610e404993bd095555d63f487bd016555ce37f877084ff0ee41e7427584ea09fc335557183424eeaab7c513027555b608482d3025155ae2e0956989ee514aab3c5d30395559601981eaaac700f40a9804b08064f22ab0c10902b213dcaafc12b2502153aaaec48f25b5556e0b68132aab312441f2515f810e457aaabc49125f94f460a6810727a100164229211000a0f5aaaac4d909a6554e342846eaaa3029413a80d4aa9f06dc8d1812aaa9b10142489330a2db040c8b6554b84f207fc01580d4aa9300fc1fd9210aa8f025c060554585e6536aaa1c5131b9555062f8888f113d54fe05191da9b5336946f78e2b05aa36a2a9ec0df1b3554ae6d181591bc94a9e16881570251347630a8d1c9bf754ac9538dfaaa7705740aa8daeaa7348443e8812aaa6f025405855358bd245aaa99c16d0ad554c607780e11b3554be0b0811102653696a978dab059e3692a97c2d105a637c2a96c45b017154ae10a820f1bd554a601f803d1be9549e07280ed1b0d549630b8afeaa47008403980b8aa430bbc530551f81360352712d51f1c4a082c707551f8432083c70054f3881253caa8ec173081215aaa8dc6cb2625546608490f4aa2f22ac4188340a9c7538c737546f8cde51ba686c1690271342668686171a11545609d92890a9d53f60898136a9c7538c30f94fcaa27037490855118f820302a87c7b9036d29862f48a60aa1b456c40a550b87fe5412a84c0290171541e0a7813aaa0b03ac15055038c2e2c72a80c6ef0dea17942f38539090a0f9aa7fce6f1cd21d0471a54fd8bca185c59e54fb8bd208a40f552f78cf20f1c97b54f99c9e13ec7344ddf9bbe13ec6f254f78916501aa7ac5e7079953ce2f285e70a4e0fa2a78d263016153be4878911011d53b6484890b011d53ae7348e610b8a37a2a74c40d0795539e30a8e6ea9cb0c2c6da4a37808628da6d8cdfb1b620b4c71954e38bca2cfe5a28615167d536e0b58138a8ab179458f86151639511e20680fd08ae136aa15c5e500f201dc31f4e2f9bde17b471753299666185459a525b81fa511a8d2c0fd09a53c7631b86cc9e331bbc374841524b53c5e37786e926513b9e204875a94c3089c0f54a538e1e17b416d4a419bb637541698da2946f044c04e91da9463179404580890c7d1ec608184d88c131a3438e91c680b3012c02c8edc8c0f1ec42a745a38cae197414642f182ce50aa02cc04f1e3214d402c411d907e21f202cc11d009a3be40278f1900b2462c79094e31e3a0bc4045808d080a051c0a28f17005e046408882011dbe3b5c30384fb148228c43a085431e0a28dca2a81c5058e469477342f1a9c63c740278f19009a3be48c58f2105e205140a4816102ca3b5c78287630e82290452984fb0a7a3c5c53085a326610bc608e804f1e3200c4017811107d23b5c3038609079a3c5c27d8a410e8217b478282f11de518260268ef928aa3c143a08a4109f60f3478b4607809e3c640268ef90c0e1b9c38a911d29b6182478b54e3809e3c640268ef923163c8408e81670812159c38a911d1e2e0c04304c5ed1de504760268ef9009e3c646cf811d02ce14b420481450062517c30483e8823b013c78c8535023953760de87ed0f9a04a208ecf1d009a3be40278f1929c6181430494dd1e42367ca2f804d1df2013c78c811d1e0a1d0452081450116058476b84fb28323c5a08ec16528aa051415f811d0df5538e0268ef9009e3c648ac8f1722fa462c77985ed1e4153861108200a9bf04440b08144a9bb1814304875aa9b707ac18082290c195366160823f06a152be0b48134a65f1844997860aa90706249bf54798e02520a9dbc73129714eb6080810307554e9607d810308d54dbe080936ea72b1a1426580f908d931365ee81e518994d262a4871d28f21722979c0f3264148b636486c50cd51dee36a83a30ec51b868b7808f0c721d8a272c22703dd0b2e9798ac505962afc9d68acb0dc21394563877b245a2b2434193b6a45b0b2c55f922d11da1e8455e8593158252bca36522d85962afc9d68acb0dc21394563877b0e3a2424485921f0f222b0c1b8873b06ce4e923bdc71d0e2e2b2455e86770b26169c5608abb28da1a649a444e585962afc37082bb0e2a242c484873509ca1c5415d8367272a0cac1ab855b284e0bea370cab5275a2b2c1658abf25e62b143bd8ac715361b8456486830e260da43c146e18cf6079439a949b226a0d8c47188e111b64a5c40b911b0be2487c3098ac30d3e48b43058abb0a4e1a643b194d7062e1b8416d54bf8d3e18b436648d1a4f251b23bdc77b1592234447687a1226a2a6a468d3ad15961c741658abf0f1a1a6455d85b515011dee9d68acb05962afc9798ac50d060da43c38abd0ef6487ca5f8ac28ef70b8456085490e3a23c4477929710d222543bd88d10b1a2ae2a6ac7c70fd1531634286d0a75b0b2c55f873925e62b149c1c6a129710e2e1b593ac85972a0416585b115950b2e1c58a810e4e5314560878d11de23b43d082cb06b64e0ca6a8ac8a7072a04a628ac107161c9c3c688ef11da1e841b482cb8e4e1da49798ac529364e0c56486830f061e1c38987170af62b1c55e8ab50a860b2a9c1c18529aa2a6c1b18ab506fa4e0aa6bd3390f19)))) (q (q (ReplayFast.packedGroup 6 0x4f84304567986c608cc14a91352cef4b4cb3ac80511cd4ce699c91c6a4e71334939547ba8f648a49d756738c2a4abab38c1c507020eaaa4ac2b506ba5252b37c2b5046a0cec418882f1006205c38781e525a60b6cb36c293062e0e9ab35c31d0e461d12a35c63728d559663b49658a6b319c49ac56578ce2595a08ec3fb023956ce0d795b2aa9f0554aa7556b82ba55aa940c159250156361f8958c85cf05ac1734005809e0012996c6f32659597e394965eac6f100cb1b535f8e124d7a942c10f2509580638e9600ab530394ad45579812e55e2a0fc0dd283d4e36088938ca98f15b4a635669881a5042b2ec2b72cb9596e353965aaccf1a343c95631880658c2b17c1572c5d58a62069628a4b3014c92c556d82ae55b2b05c45b2c15579e07195e6aaf7038cabd532187fa4c82ac5c4052b1555be0a9956eabff10a4aff56658322559aaa5c0f52a9557360aa812aa82f0374a0b5441845e5102988c71f26210b9611382e4ab071754ac15425845e5092acac2232b99555e2f09594a8f319bca3c5511834a555aa28c16b28a1231e34a88c6a83b101ca0e540d81ba50329f6c22503d14fa607193eca52b03bc9f4413d8e6a04f245cc14d1171224e3929294901f010c449429f81c20a7ca88880e956f0b2c55b566382d2509aaa8c0f52aa101660248058aa3f03c4a8f5661881e53d2998c405266146ae0e991aaa35310148d45199808a4662b2fc375295646eab2ec23506ea0ceab2dc737265d596689291eca6b34d643c95621857e5882b2bd3390f25557e0ac955eacab16343c356538c8e1934a015651830a4802b27c45b0da5593620b856aa48708ac921564b8d56183ab24c3cb005a02e240ec8c1103a0c42aa2c16b2a89591e1ff80ef0f3d591607e80bcac87101c24283eaac8310443205545aa8a567ab1fc08d011607f40178144ac7b012c0a987ae814f03d406a9551014d58ee23c80e30f761edc41c87c107ae58e600880c4a5fb03dc24581a525f94f96084815927c958de10d963582be1ebab19d5cf026558c60af87410aa9003601f883d0f5e00341e4512b81f64ba2001d12b09510006000800302f51ee63dc919eac5f0b4c097562d81fa116ca0d562b804e0f32af5c16d2bd604cab14c04701fa115c0478027079545b6116916cac4f02ac054866aac4b09a454d5623820608b436582aeac430af401a542d83a650b2b0fc48b2c3b03dc269561b8d46107cb0cc6850cd549660b19258823b04741e456178e724a82b0ac275119703d4465535f8b064d7a220c41b0881584e37586f10ebd0a3e20383e6850f0a3c3318286ac231a2c453560f91ea1e4ab06c57909c216eab05c45d013a4874ac256098c5a1d8ab02d60506722a3aa0cc36115d511a6a0c8468ac0b0ce4b02857f152d581e07992fcac0b0ce4545523f854e48fab01c1690266509c08b8578abff00b401884e728cb062c2bc450181f24ba219cc339038a07042bd95ff293a108c0ce8edf0dd61bc437a850128ca580c496893128e62bac2d88b3b06ea43ac27b8f68ac07071458d56018dfe535a280d49d08461402a4ecb1b0b062bf2280c5ab0de213742d885af16762c6c2b18417081214ec2bd8583164e2c3457e86990a02195c342860b2652527459955ff838a2ce2afec6f10dd61d6a19cc57b2bfa15fc2be8b0508460ce43788edf832215e276bd11b25d521ce1ea861710e50ce62bf85ab165e16c45a78727067114062b18413081e119a19cc1910ed215ec2be857f160a108c0ce894d129206cc90e85ab0af2066c2d78b2f0dd61374a398b150a7a519457992eb11de23cc43887a50a32173423c8f131dbe3b5c19c8501118557f62bd8925124e2c8c2c08af9084606740cd8191032e16c490e8579164a1bac378947328ca2b9c1ba8f131ed23ee47cf8097020e50bcafdc17b0fc61f2aa17c14d285d57e629a8142a863484443e855282430484a1855f7887657ce04995f2abeb06741d355f381ba02caaf8c3b32b6d57be1fe9210abdb00fc1fc9210abd7008c00d816d0826023aa87d50f016557a6204808eabcf025cabd55e5807203b4accc14f2b31578e39a915eabc31d443ab8114abbf065c0e554f7835653daaeec407090e0f92aedc4910336501a940c12b25021542aecc84900dd54b607e952cabaf0254add55d58f7602cc21683caaba750ec3e293eaaba317dc10055cf8052460208ec11d0a9d50960b99424ab9b181410055cb82e61d6420b8566ab9303e405c55c78252468e8d181b4ab8b11e49de55c381f24602ae0c3b7080a0f2aadfc45709a556f62078562ab7703a421c80b2ab73025405955ad82aa56b2adbc3f307ad4a160a79285027556d6117808eab67035c1c185baa77706349dd55b18126037406155af88120f92ad6c1072a9d56ae08882f0ab53498c41d95a7887a0f2400880b2ab4b044caad543b809e50eaad1c01b0046023aad0c0190042023a7efcfdf0265567e08a8132a87f0684a1f559d887a02caacdc083010e15aaaccc04b2425565ea2f9276ab2b104c08084d2ab27230444f8600ab23003c059558f826a3f7e7ef8114ab1b013c1d9932a85cb0b940f542f3845e1902173c13505ce0bcc37d558b876e45641f286a90c1956260aa9420ab0f0bb48c75585813e028433555838826059c2958562ab0310441e6557f84da0302abec7ef0369) (ReplayFast.packedGroup 6 0x18bc34f82a70da6169c8e084d2af0b020c0808331075947062f2868308461634aff80b68bfb187439191c1112a17f41838744af071a0c15386a50d9e1b4cbbe9779082a033c269577d810a03249874bbdaefa2ef457541bb8e4614fcb4e83090a3506e60dc806503752ef6bbf9782976b48f42d685b1177a2ed45d184df0a431a542905783af061dac3818723056e0dd46b68d5709be230c470973f186d5e0e2d49782ada7238c4709231112a5b4abc1c37516755e06978880d25d55b4eb6983070bf95dfe2d88a8eaefb2bac59c82b72ed62aa2bbdc8a12ef30a1c111930eaeef05940a25775882a134abb9c68d26b15dc607082a0aedf1c0cbb2576d846e5d12b71c7030c3e5b8abb5c23506c25cfc914833a8be7187c2f99478871753f409b82c306a50dae1b5919d0cba0e2abb4c6132cd55d9e3b582352d73106cb5c576589be230abb1d6b123714c1e3819306868744e41a15761861a230a9fac7671182230c47688e127e95d7e38e9208aebb0a9c41556f98e065be2badc76b0e062b5c59382b52df3137cb7c57598bca18ec73757578cde0a549d992b3a5664b4aae4c09d2b915d560f293b32ea74adc16f40b7854e1a9445086d32b02132c05b846eaddf1a8c25a96ef223a119aa86c2b5046a07941a0950d05bd481e1539206aea30ad438e940386ee1a6c11b9402a4a71c0c26f853f22ce494aba7c61f0cde1a3447882c9114a2fc462882950d750b2630f866f0e3a1c0c47888ef2e9a4a5c44a85f105921d12ba6c61f0e3a1da438188f111de4a5c44a96e311855d2e3418786ae93456c44857478d32471aba2c69d0836229aba1c21b24254fd69fa876eae831dbc33f8aa88c031a4c3004ea586c208d433f8ea4a67f238428cc7210a7e137c43888950a324cfc8a5573f86c24f8ab9ec66f1155552e10f954aae7703cc0695739843e0abab9bc58325e15cd686a90d90e824262b99d4a307a210343685731ac8a5abc369571b8e7e15842c88b39164e5274b8d572f878e2bf2b96c6830f010cfe914833eae57527459c57298f8e0302b93c04500860bfab92d6dd105d4e9e18b83c70e06220443493a7237207843a082f7024a1432b45c1612d155c8e34d9338ae4318248f796c6ae3f033c143571da9460f4420686ccae3714fc88857199ee6444427d90fcae2f0614b4b570b8ed25c2ab8ac76b118108f690e823d0af15c4ea6d8f70addf12d4b7796c098db1a6c63657118c3e51e427a8742ae1f1a6ca3f88daae1b4d5c59c5709905e5c22b85c6e5118648d4b84c8ef296d31b634c8c6ca3ff1a948ff5707a1aa432427d8f5eae0b024c06e80b4aaab103c2b544e78312061c8ed42dd85ba238211ec4e709d208f433553dd8102011c020807b2aaa4f72b60c685096a5b02b81c737224d5c0625a841f08d55bfe20683d0adfb0f8499756c5ac9a105cb6250398e4640e2b7dc6a70c155be639093f122955bde20783d0915b22b422052f58afa152438196c70c3e4bd494b86df11aa1d0a97ac703078e4bd4b63559387aa564a9c8c4df27215bd6211846cade7160c58356f18e8613d42f754b1a3720f1ca5856efa8ba1252b76c7cf10c15b0e23696c308dd234e15b870911a550c6201943091a7137c46956eb880206fab74c23b070e0d52b73c61518795b96399860a91a71cbc46956e38e8613aca3c56e180aa015c30856dd8e465b72b6fc59316555b7615982dcadb707d444e5265a4ca12a22fec68b0c3a1c7c2fe56d9a4da06daa87c09501ca543ab6bc10902515376084815529b95b5601d803f0a155b4e30e871f0e8942a685486ba822b045409b52bf806200cc95f423d847a08e401a56d1893a1102b67c67b0bdd5b3628287b590da1ed2b65c69511555b2634a88a6a2971c0c8a5569d8e065a72972c6b125c95b1e1e39478a2971c848a556c581121912853c66f0c3e1ae27abc6a70e6e183216ec70305b93d568538f551ead4e463909390ad87130c1e656c1883e11b2a43c3c7290d4636342918ca7631c8c9d856bf89da459ab5ec73b224d5aee20d8444817303ec05c56b98d0222aa853cf5709ee13fc8534f559ea213d47aa56b782d6509a901c68f240535be30b8d6e88c7113c231866aad6b229435e54858cde5212b59d5850171521e337861f28f2521c35d56b1a2ce2242b57c0fb01795ab632b866108cd5aae20783ccad531a4435d56a78e661832b52c031026d5a8eac292ecad4301bc43284a8ad3f2d34598969d8e4214fc3a343e180ae0f8401a569b81fa4ba2b4cc6151ae942be24b8464a153218c45940ab815602742364f57a15e3d5c27d90a890eb1be41a585788a431cbc1ea95930f6a0c3c43a85209a731c743938d38ad2f08ec1c38358ad2b027405d569385765a4c089914d27fe0beab49c2bb291207a4044822702660bea410c237056e07d4188826f23622082964c69f0da24b248935691a06a0954760548d8dce5232b36d47d2cda5a1ab47d297114a17c412586baad1b05940a1568b8222050a8b9c6770e0e17c251dc5e51476476a264c4c922e55a261b08aa4ad0f187c9fd8608aa2f1daca8b547d8d1a19bc304861f28f95a163418c20ad071cc43cb523383ea48ccb40c617255d59fe20583e4acfb1c3c30f966aacdf0d74b3754818cf61c3c30f966b29024ecab3dc61f2cf5550633786152a8259cab3dc3792cd6)) (q (ReplayFast.packedGroup 6 0xadc3b585992dfa59748dd8651238e23bc46184df154d5bf6546882f0e061c8c15b876b2ec95a7e15b91372e2a597426f8c2ea60f1a6cb4f52ef856e0dd4b29877125de4c1ab66c0a92dfa5b32b86c59915055bf615b83752ed6166453f56ef8d1a597ab71c65b0cc21b3ab6ec08501060cc21b5c08906d55b360548599152d5b1e3429206ad3f1a6463856478d761ae4b238742ace30ebc8d383a8acdb131c36a56558d3e183a1efc62f0e761a7c1ef860aabb30a9cb3854b3875e52b61d4948b854e0e3a9eec3c72d992db65b283e316d92e1e5bf83e3170d4ec6381873f15c20c74b4f5233950648cc546539d8d0e595265cc7031971455644a870322a94c1eb299338a5df236c328915b237547fe20f96ee9967049417b4bb5846e34ba054c0a9176a32cc5475155adc6230a659c38516752ef62f28cb2976b455457582b7177a02a41b88bb4a33b1aaca594bbd8e4602a48ce8381158243a45de8683275623bc44a91ff164e2b5c919c31d2d3947fe2d5919d977a1a0c3c580a9071e228430993ab233a47fcbad8aeaa3ff02a41b88723238e1a642d38b0ca33b2ef434193ab0e0623bc44a966b15ad2ef65de915581520df45474d538e065c425b5c02316d534be19d92290eed17ce38183c70be534b63469656997b187cb474c51902e0b6a5e1c6851785146634f85189787011c020970127b902a6bbf80a8977f19c43b74b6b80ea04d2054c0a916750dae04182ae85930aeca4540a985920dac0548b6b177e2cd45e18c5129022f825e1c7232e9e43a25dfc0a906d22dac9008185177d2dae1b494d90d0648648aa86ed03da090411d835329fa0b2c1bc90c5206a3da416a8bf12d22092c976908086d702a41b582c8869345a49ab42c9978602a459d82c906925cac2c882cb06f243b21a4cbc316760b243b4872301521c0c2118349177e0614983857b059615e487484dd15ae4ec44774349815232f41ad8bc316760b2439f8719246616ac5b58d2d1c961a7c6598349231932f62118bc316760b2465e8d2f177d2dae1bc8b6a9a5f02a40c28353260e1be444b4cbd9aa648ca164c0a904760b24b958591155232f45df85ab2e3532f615386a505120a348468301279e411c1268ecc859302a48ff87230e06108c8ce8bbf2e2e21d42d7857b1a5e1e3447687a12e8232f41648d669a5f1a3434c8d2ea3ff02a49008185151d47f60b781caa33b0a9c8ff4bbf977e2d6ca408b74978702a41b382bb06a606145e180a926fa1c8c8fe919d25dd47f6054937d246602a41b3937d0e461c0c16583792cda2cd28cec0a906ce0aec1a98185233a19748fe4d2d8e460b2c1bc90e911de23b43d0939d197a0c741598d2ca73b4f8c55452338e4602a4983857b2e560b2ca568685084643a443a88f12dde4e7491893dd030a48cc1ac85790d3e445437896e0a60f1c8c98380a8a95b108c054857b273a06141a986f90af14e7621186852dde16ea8ffc685084647fa977c5a718da5cac977878ca3ff08ec35292d7051247fc2f485e50dee08041ac807f09cd354e21186850e4602a4a6c9483273a354c983d3070595354e21185ab0d0a1c8c2bd82cb0b4e583487493dd030e23c491892330d3e354a9ced34b0dee47fa8fec72326fa47f42bd8b6b260f43a4977c8ed0f425c328fec0a929b20aec1a996930dce4674331937d0e4647f42d3911d18da4cbc3c688f1246248ce1659681166543a61bc93cc9aa71cecb7e40a981525dfc59d4cb9ad625b1a659c4e1273930ce18e8375056e1c743b596dd2e113066aec95b686870dd415b857902ee0d0c3c840a995d60dd415b80a9176b2cd405bd74d0c1102a657582b70e461c0c5de80b718321dac59d9617176a02a260cd2e316761b9c95040b78e3a2bac1ba80b71aa602a6575873f177a02a434193ab18661cfc2b08cb31972306429f8617294643a26a9c0b715d60dd415b871d01522ef43b584230b1a4b8cba586eb06b615e40bb833d105e48d4bb788f51aa61a4c8e34d2d903e0c4459981f51581328e11a965e816f2ef4575871d016e0dd439f80a9194630ce6968c32a38307d4417881f062130ce18e82b70ed630cca4a835d2e4930ce619923317c144a611a835d2cbd34b634182a70d4a2284bc186d3082a1904179936b0759328e5de8aeb0e3a02dc1ba80a90d064eac65c8c990d264c1c63cd47f112102de2708375056e1a0c211858d0b564b8cba585a70af21ba41ad81772bfe0cf405b923518da4bba054d23d167602a42d78a8e98530f1c8704c198e7e15846598c990a7e0f1c86d40a981522ef434193ab15d634b439f9785054e31b41568375056e1c743818c191946137c6148c7906ba500a651c31d0e060adc34f876b2252207430981f10d9a183c20384d2983332cc65184df183134b60548aeb06ea0adc38e869f0bca2ef43b5858d231a5d2c118835b237620bc91a976f11ea5d1c69640a98b5602a2894c76b22ce1b944489235237252546064c198ed631445f88c99046e19ec20d94ac815313848e08aeb06ea2ef434193ab0e7e169c0549785055607bc8948ca318320c74b3781e5073a405a894c3750e3a2e545b58b5b0d02106c89457858d3e1b3c369862f0c625e1426940a98d3e1794211858d231a15e405482432f0f00bc0c551c1977a1cfc34193ab054e1a7c36988a10c625e142d586831142) (q (ReplayFast.packedGroup 6 0x4f7430b93411a3e50e46b757118e2e0db43c282f705f60af40f485d32e1308941d75703a74e30bc2d28a8c8c13182459556fd86025c0aa1cc6a1299d4ec638187230e8e0c742d88b789adf1c0c6098d6ea6831cdc9a096fa9983304c6604c33982632da617d3a7016e30cc3818723056e1dac1a480b7169e30bc34193ab274e1c0c05b8723056e1dac46088cf276132e63439438985f4e9c05b8c2f1867137c5984c2f8ed60adc39180b7274e30bc65c853f18665be2a4cc717293132e66ad8cb91a2930be38180b70e460adc3b58c2f22d21dbc3388b48985f5b3429f8703016e1c8c15b876b1182233cb4e831d185e304c6bb4c2fa92630bab66d3a7016e2cc228ec04f009614729d3c5a9274d429e8539356ad7b16ac54c567d878e5312b35c08309a5429e30b90a6a8730db4a1c48ad883622b2a62c49b0881504e337861f18a652d496453a78b5602dc54c52c98d1e128c35c52bd8d161ae2906c37318a9477e2a488e111ca22543d291bf23be171a901c41b241943a604b87e6a14f4c748df4ca1a8be050261dc2b7257930ce381861f27ba3492617ccc518274fc46294c0b820e504a5fbc2370675284e33992028c9b1a3c25190a68c1332e457d44198d46125205bcca118161c8c05b841921d22b2220cc0b7194259f460583750e460adc3b588f111de23cc8d89231112a1e9438088c309ba2ac411a86090cf62d1c56484190d365a042bd8b412cd62c548948b050d0a2c8c2a491bf09be171c3098b2f092e1cec964434389461af205bd23b194259f460583750e460adc47788950c9a0d0c1188235164602dc8df8b470c2e1a9461d85e523190d0e32684230ed60adc47787230e02230c26e88f30f4a2254650967d18160dd41a1857b1646152405b91bf0b8e2d1c30984970d4a0a9ca62464d856e23bc391870106ea207cb428895194259f46058c3314262d1cb5e864d046a304c6178bf7274e2c8ab5ec76b11e232846058ab1160a44a458a966b8b5e2a5a617c7010e460c74b3583110e8e4c4430981f10a8630ecb5e8c2ead3f1a3435c54c381ca484a894c6992d71284e650967d18160dd415b969f016e284c89453a78afa4e9a9fac49b29853286b3e8ca12e361bfc1ba8723056e5b349fa968909be2a9c2d58a7ead9b5c6c2bf9688ad0f4d142e353a7912a4e9aa8ac1532a295a16026804b062952ee33c94baacfb302cb66967c883308dca5d8419068559f6b3e8c0b184a5a24b8d567d98165b346508c0b164532861b0971a8c131c041ba860911da44dc478868d0cea3282a5dc76b0d3608dc45554b38e2e1e129d3c549274e1d1a9b0c7052cd54d26190831f242544a61ba860911e24a5c4778723056e1dac380947d2d0e51bca3c88c301de0c8418f84a7076a4caa650ccbd2cb9314e38094ba985703ac9094c0b98664e74615837518a6302c58f8b1b2d3e2be2605cc5318162d6461992190dfa1a0c9d583750f161c8c15b83332eb65c248628895071e313cbb48ad298a7302c6298375056e02dc5494c53981629fc199872306ea30cc6058c2b01525d2c2bd8c530d064eac2a48703273a0adcbb586a32e3a32841ae8a8299435c2c86a90c927b613cc7af4c538a921c0c3c591f9225223bc0d9889526c252ca605cc33273a30ac1ba8ca118a64d249d5866d2cfa5a1460e969f181559f61ba8235163e1a34304965f11e21c0465e53499866328462983750e464d24610860911de2254b3e534986ea0adc11a975b28064314b2f83810d1a31d2629cc5319425c441ba82b7016e169c5954c53985602a42a48ca118664e7462987170f0a15ec9a496fcae231c0c39182b70ed6137c991923aadfb0dd415b80b716214d261ba91f911e61e942e384a309362c02629c375056e314c05b9764a2531a649a44ca1aede16bc61992190dfa1a0c9d5974b06ea1c8c15b912919420c7491d88ef11da207c44a913706221d1cb35949503e2184cb884ca199425d6c5f6512998565bf46948c1d0d3244a2bb7c5af185602a42a48c3324321bf434193ab2e964e741ba976b0a9215ec39191f911de23cc44a87a50e8e171c18e849b159d5dae61992190dfa0dd4391976b0e8e0c74568576b919e44dc5689495154530ae61983750e460adc3b5858b2e961e1c3c285930cb61bac37e871724760d0c4778235112a230c615967d184130ae26f80b7185559f6b3e8becaecb2ab41ae8adaaeb70d74569574f88061ebaba6c2a710170e0440556c7898e5b1aba0c3810511313624e8d2a98673134619835b2e363094b92d65d246a23d491d571b8e461bfc97757118e7e306c98896bd183d31363808c4cad3f1294a374c4d98665a7c1b6835b06ea0adc3919709112a205ca018c33063a59ac16d8613189a0794b3e8c20989b313c626569f86da2b4a650cca12d3e2fb2b7ec58b194d5616ac29180989747b459e4c3398660d6c625569f846a1a64b2f4c4b8e065c44391923b11da44dcb4f965d0b562d7a619d6fd01521c8c381854906b60dd415b9709112a1d0c309970b09be30cca01836d1896313c629971b11da44dcb2e85a717dd5c6e30491ed196e0f8c59e4c5398660dd43918c5311da44dcb2e8a9c994b128c2e34c538c12471c34c8ca4989f1a0c4504c4b97aa313c11a965f0d261a6462983e318955bbe11a96eeae231c8c97756fd86b6164c38183750e46) (ReplayFast.packedGroup 6 0xd845734cbd816e339a055c0ab170f1c5c5d840abaf4a1c74055935711b6446c3c6869b170d02ae5ac937d0af65e9433b86470e3a1bf437597b5084645145b3869b0f1a58044789231197a2c6c4928927163e5a0434280ab163a1a7c91357b586662adc38e87690d3608cc3c688f116362be42ca9129161131d6346869b18e92dbe9be82ca96db1c74baf93e118a5191ebdb97a50e3a1c5c37e97b5243e1e343c891f30c8e1a645b78b6d17022e1e9be8b6696db1524a3688e110e222548df87470c260c249c88b6d26fa2e1c5c14b6d96da2da25b7cb8d26fa2dbabdac8ed0f425f0c33b97b4af871c5c54b57b7816e5e92bdad46d15155e96be186ed2f6a5e94bdb92d911b65f1cb8b97cd223648eabe6c71515e15f1ebda97a52f6e4b6446d911b0e2a5f1abdbd7b70e2a2bc4bda83610e2a2ababdbc71516425ed4bdb97a50cee51b446d911b26fa47cc16557c58b2243f2b3ec67728d95286a50967caf4b5f14bd253d78a7a4f5abe5c58908cd5f261b092ee81571a142c484c72f2602ac211846d269e4bb43318cc098c30dd46304247909e106c1239128af5f5ebc59057b78e2a5edc59b57c7a3e62b1abe2c5b12f871c5454a57bb878e19e42be97baaf831b9c9c157bf8afa5ef626f97bca6474c8cb7c57bd8a7a1412a02c7690d32106ca0257bb893622b28b1c769056e458c8dd57b98b2244325e3c615178d47563378583078e4754b6657b78e2a166454a57b58e2a1c5c5a557b38c2a231abd8c4a328da23748a451d5a3aa5b42bd7c58316055eb630a91b8af4b5e9438a8bd0af57160c8dc928f0eed5ea629e908aaf4f0424ae3c1552b8d5e9638a85b116995e8e15783acaf431ca4977579f8d4a4632bcec6e722e15e6e338946cae7f11ac2c8433f867e5cfabccc6c70cd5143601d803f0a1952f61be94bcaf2f0d9c1a9536986fe0d9c9b457958d5e1e5abc9c58922895e462958560af1f0df41b394bc9aa723c44779297112a354a9fdc71d27f65d7a639c68f0d2231ca6a6cd490c3e3532123c247088921ae24d841b10d54c0638993009aa71c746a953518afe1c242a4871d26a15e3620483e8af17028c0c555b5882a56d2803c49b200d5e268af9252af0b1c9c9045783894619c42e388dd0edd5dfe1c292d4aedf1c743c6576b85661c444605769882a4c4abadd3ed00564bb20ecc21f03b209cc0fe574781260302b9bc14702821cd4a2f571b8e261e02b89d08b1e9a13ec842571182d204c2b81c7d102595c0620f84b508cd3aa630b81f51d51314662888e0adfb45cc947935699831a1466056fb820e54e2b1dc3f32c7555e60709578adf31c9cba34bc3a59a2f0a9e1c70d278518063928600ad9b1c24b9b54918d0a5c028dcc70d23714ece33d93b2a883105ca2054398d064eaa172c1d705c94fc61c0977ca57319ec9d981e525714f7634286cea763451c06053a782aa54e2220c3c7240e228424b8613088252848dc53418cf259f28e0c2b7238230ea8f0c38123c1494e20984d2a46708dca484d1f8e6e5bea616c4c708da119461684212b02533a660c4c70da532e60fa87a2996b2b3c2c18ade98272cbc2c18afa8be718249d387030e460adc3b58c130be6137c8b388cd0b6248ca2f9ccb50152152439f93a70ac217cc30487030e460adc3b58ad5063a1d1c85888cf118213c4b894cb58b2e304eb6684df0e061c8c15b876b18260c749f8969c9827182405b8ae0976f0d746224609816e17cc3048bb7182630be2bf8bba982702dc2f98609176e15eca4c8b050afa2eee2cb80a8976f15ecb799499169d18262f986090afe02a42cb86090be615fc05480b71743166454c46098be615ec65c86090b622a5a304c0b729262d3a2f9c5f30eda182426f8c2f274e1c0c391873f17421a8460980a90ac2152488885910d0a477c9cc8aa6974317cc30484df185e4e9c3818c13015215242d885ad177623943d285c7176e128c5d04bbb8ede19c459545f38c12137c9d38b2f17761a0c61786a10e7e4e9c60985610152152488886090be6163426f8ad5063a42c4a6d8f7109e65c7487d4bbb8e7e4e9c6098561015215248888609185e163426f85490e7e15845958cb515f517ce30484df274e1c8c60980a90a9230bc2f985b1177532d6252910b0b5a13422f9c4df0e2e0db49d592190d0e2cac2f98afa98670d7c54e46098e061c8c3b582b706921822609c597185d182661793a70e061c8c39f82b70ed623048b388cf10ce347c05485610a9246fc3a38505063a182460993b10e06230446791bf0c26152443788c311124d0461986a10d064f72619c6171981304e3098723056e1dac61986170bda32d4b7e90428c130adc381876b0e46459c4338d1f0152152428381251182233c8df86130e8e1cfc9d3856110de230c4448c2f0c12494c60986a12222164434293dd8d9a35be24b85c698271c8c617876b056e1c0c460886f0e7e4e9c68f8561015215244678747237e184c8b388670a0e049430492530a921c0c3b58c131ade2f2c828c6a70e6e4142929c31706da0bdc9a0917d20e20c2c28d4609965e1dac38b836d292648643044d1fae06347c3b582b70e4630bc38188c110de5be4467969d063a184c29f870327ba185c9a08cc12872326a68fc2b70e061dac39197031182233cb4e831724a60494b7c8c2f10de5c44309853f0e06))))) (q (q (q (ReplayFast.packedGroup 6 0x1a3c639937d19c11d2e2c98d5a8c8f23446598c4d196619dc3a588d101565e9437e8a191a421c7c65e80a917a6224446688db0c8d32f638f857f214d2f4e43180ab0e96286469088d117a6164c68a4bd3918e16546814bc9997a2f4a46ac1d504851d2e0558717197a2f4cbd288d5077e449c67a80a90e9619a434286770afe51b447287a51ade2f2246ac8d12f4a1bf446a80a9196619dc9f7946c996732f4055871717a5235646880ab2f4a1c5c37e8593196635848a588d5188a4a5cb674cb38b26234405597a50dfa34da5e4c46719ba11aa439c68523fd1d2e5e486e92c36234405597a50e2e1bf48c686890d3e1a9443980a90e9635d499f8c8a8e9733d4054867728da15fc47188e1252e21a444a9173237e1d2c0f086df062e32cc283487391a202acbd287170dfa164c89383bf10e634de33b85ef252e23548a58b3090e734dc4398d7497931ba4b0d80ab2f4a1c5c5e48d37231a1a2434f86a51aea322c99f8d6d0b2621ce4398d60a67f5e9438f88d1266746fc46a92312d01449e342912697932f2437e88d10d0a19dc1ad92d911c64a5c2f783bf224f131c69ac4232f952f26468835b25b2238444a86e9197a02acbd280a9237e1c7c8c6869f179133763318685013e4bb4b274cbd91a232f433b97a50b3202a4a3686fd19ea238444a87230e8532f638b80ab2f4a1bb42f9978f19f9313662691b897670d9c1be83a891a35e9430f80ab17665e9430b80ab168634d48938cbd11a2286405597a519ba4c762c98b30a24f02ac5924d359a6a32f44688a19015635142c086e70d3e184c305911d224e1c5c2c890fd0bda46648234d358dce1a7c309860b223a234450c8cbd0e2e160c69a52e98cd2119a828c1fd064e59c266cd0850bda404a468d7a50c2e02ac5a197a50c3e02ac373861311a2182c34f8bb39a962ecc2f98cf697675e9430f80ab1765234646897a50c3e02ac6a585f319ee2ece376978f179923463098cd9197a02ac24b84c720a223442d58bb291a319dcbd280a919ea15fc4685051898e125c88e8cbd0cee02acbd286eb20a215ec97480a919ea2342974cd451a7a150c93c935699df17cc677505189961a14211914525d211ba693c5f319f932f60558717169d30be0c79606919f19dc46787a128da2e840544b93a63a55ca50cc0ab17263444bd28a190be633525c9cb9320a22e425c9cb9314325e943738597015233d4b3e88e1112a1c8c2f98c5316fa41546684b9394325e9438b8d0f0be6334a50cc71714321b9c0558d270d4e52e46934a19943202ac5c997a5185e2be25c9d6f31a2128665c98a191979354e30f8691052a473a50cc37d143132f60558b9e943302ac5c987170dda28625c9c37f197a5e943738b92997b16c45c84b938d4e503c2d88b93267e4d5a50cca19142e2e7c0c28599197a0d6269ac42d078e5f1266ec53f19b92da63098b6899bb0f1cb66933326bd313694796cc9827446c8f94321816e338a055c32101561bb4bdb978f15cd27c60c291448a3b097c07382588a33189c1099172864302ac2cc8cdd2f4a02dc28c871d0cee147421680ab0dfa1bb40548cf528da15fc9a88b6d11c2236c9d093450b8e21a44388895223603b428691bf0e8e1e34312862706420c2434c939126b65e3c4f84b838c3e4fea28cc51901565e9438b86ed1825146628c80ab0dda5e3c38b97b70b5e337a28ccc4d01565e9438e87170dda1b9c34c8b8301521e344778895237e185cbc78cdd016e33b428c8aec99b31a1437486e70d3e449c8c681d90da1313605597a50e2e1bb45c18cf516da5e3c6264cbd8b22445228ecb830a392136b449601153d147628e80ab2f4a1c5c376884d18275e3c65e484daf4a147405586ed2f1e16bc42688ed0f424d5c57c937529392136bd2871d0f1a1a6405b8cd68a3b213435980ab2f4a1c7437e86ed015233d4609967d0afe4d4447188e111b64d1494b886910e2225488d85c70a1a46fc3a3878d01da1894313815b0d323374bc785af19b2137c28e94b126b5336638e878d0d3202dc66c4cdd8b5602aa609d7a501521c5c6098c758afa2c12609c717015616bc376978f2f4a02a467a8c13016e337a609c71d0d321e3447987a5225e02dc669484d81565e9438b8b83182631d40548cf519ba348c33c83c70afa16bc69a94c5109a44ba66ed7a5170631d40548c1301561c74376967d11b65e3c2d7911b0f1a1a6405b8cdc98eb304c5c197a50e3a1c5c6858d491a824dd446d911b0f1a31d49be80b719c9304e38b8b8301565e9438e86fd2ebe19bc346861f16da4fec47888ed062e22943d086b90d760a4c67a85af1826535c9ab835b06720eba67ac5490151313605b8cf4982731346874b838b3202aa5bfd297237121ce29f84df10e502ae38b80ab152d06ee6a9975e81575e9405586fd03762d9633b871d0c2e487c47888ef11da4a5c44a87a10c8f5bc49ab41bb95225e9438e81bb0f221bf40558677274223c494b88ef112a5bc43098d530c8e02a45bf85930e2e2d94b6f4b7faf4a1c743c888ef112a21c405586fd0ed2137c9c893812d392da634f94ce96cb1a7ca678c12837702acbd2871d2f6e191c05481bb11de1e3434c869b0b2a2d920ddc0ab2f4a5edc32380a906f2164c44a887116d2137c0dd4b6997064df45b44b6596fe4df45b240abaf4a02dc0558b80ac03) (ReplayFast.packedGroup 6 0x3dc20a946b262553e62f285e9045e080432f8667051259641539768a6a3099c7134cc38f0651aa61ece3d065653ec61e8e3d065653ec2f285e9045e08047088dfd03ea53e261ec5e519864d4461e54cf845e1bbc2f286e926264a2ca6756599c7a0caca7d87590cce1bdc32c86e929d60e7c3c183512c9f390ca008dfca9f331540f28be49c7b179431d822f2452190404595e9066250e420b840b07de1acca7c85e90402197c33386f70cb21b4c16083a3072e53ac1a88e3d2a532acc949d64f15e938f6a948ddd1c7e38f46f88e051c760574076804d041201bc949886508f212bc6cb945d1c71593e1b08b4eac8f201412f49ffa7665d24a4a49e593ca4b444ff5641ab424602b1cc4171bf1581e11792289bf308b45d24c438bca310a6facdf91afe10e46fa55e98cbe19641ce86d2aae7197c32c924aa80349fca008cc6a4ff49fca9fc36306c2324aa7cc5e5045e5902a67c65f0cb21b4a71ccd831c7210e471e54c58cee5eaaa5cd4f91b6537566be8dd9049a37525c9cb930e8952de1348dd6a96b088c0ff54a1882e2e926c0ce151bde09346c04ded8426085c6f654898bca17a415582a703fd36b66f98e2d05a636b2a09c6ef0dd21d7a703cdeb0bda381a621cc430c2e30f253cca710c2e29e2a07d401188a0d746f8540183ca311270dc5e50c2a330a6d3cda709f6386a9fdcdfd1c4e09346c553df844647929c0c5e5010e021431f5375894a30da28cc5e50bce14626b9c5e51ae54da62f296e69ae7187c30a8d72a6bf1adc713535b8bd24fb29abc1e5187d4d460f28dfca5a30ad4387823503ca4b4c96882daa683003cae6533f8ebe105c9175333823254fa981c6ef0bca1ba431d82230ebe4aee20b863ea557566c926c41309b1477e8ef8b36a48b08ccbab5229882a2e92901c65d0cc61b3a8ffc0e523cf05540da51df815235128e7c4132489180690f91dd0c0147060548b36a37b3ff488885c5221946ee8449041049a3b228d9c7571fa946460548a34a2e70d8ca77514387fa4c0a885c5c30b82442a853ccf50e8d3ace31b8639011d3a9e39a856a9aeb01d403c85629adf1a64bb74d6b8b56158a6b0c61515d9357e35387372dc1356e31696e49aa71024178852d1a9b00c41f24d439d4e3acc11081fc9447288c51080349a77095c05847e782a61f9a69bc0572bd133be15d979699db0da494886ed06a133ae2be934099c30594ab84cdd91da44dc11a835d2375333643d8554997b01bc3d788490f8a58e41ec47f98d2e1fe2659c361046a0ddc34d86d898fb1a4c11a86812cb131ee1b194d698b70dd44694c13880e0fa236ec6dd0ee11d2e395874a97a7137c393970a97931cb48e04a13a92a44e4b7c47a9852a284a325c8db0ee9111e3d483408887111c3258442974b17943204b8d9826236a5c3d6cd251e4f0a36cd1b30db21b74a0046d9a38e1b648d94a5786c25972514c3752ccd286697184230b1a450a468c6710ee1204639494b68ff30dcc61d81f5255609ba160c22903d108fe160823f06b11fde05594888e971a548de471785765e3a38ac72529ad191e04e80348c1319dc9ef434999ea35ac29e8d5e853b02ac022804305f902ae30497a50e960a7405586fd0b2e02a41a480ab0b5a191c38b8ba48c135e943a5829d0c121bf41a487f901511826bd2874b0c8e1c5c38a87f70c122e323fbd7c101551c56bd2874b01562eecbd2874b053a14fc39086470e2e504c5e5434989be1c8429f87672cfa15fc1a488e110e2225428d83052d39191e2d880aa8a9b1c8c30b9332853b20442a686e701564e0c14e454d853a191c3a580ab2f4a1c542cb85f30e461a840548cf50ac259f465e857f11c22bb444a91bf0c26347c8ef911d0d0a43ec1e38ccc853b1d2cbd2854d11a2191c14e874b2f4a1bf43fc80a90afe354c2f98c008c8f1c5cbd2874b0a9a1fda14ec74b01565e94373829d2542191c40885f306fe316a14ec29d0e9602acbd286e7102231ec8f388d18be633aa408c5a901550a7614e874b01565e9438b86e722e217cc9b48c628fef17cc676429d8156165cbd2861f0e9602a4b3e88e1112a1c8c8df400b84220a7440887f70f5e002c0f34625878a18942f7474b95161d2c05586e720aa2c7a3a5c8d10e965e943fc867701561bf42d48b1b0c3e4b2445b889503a22c62468c0ab0b5a2c22467d22925b11fe62cb80aa8e971d2c05585a5170d1d2e38b8d430e962ec23ccc67924064aea3a5c0ab2f4a1c5438b86fd0dce41542dc85b71a9235346958d3b0cde4b24a5a81d08c8f5e74055454da6d202aa0e8c721232102ae05581d11649146620583e68783108c34286d3013f11ac04f92ec857319e48dc857d294109163b5976c83a31c5c0558bc911a202acbd2867703a251b405485931662233c8a541d1af4a1c8c33b88d10dfa238c94b85ef07820f148b9803d2f4a238444a914b114a236c626876701560b1cb7887430e8a46fc67a854d09d614641a481d10c8e1d2c8e786b901de0ae412284a90f32218452b87ae848b1d0c2a68cf522961d9c122859314ad1e662cd8a18848b1ae4077803d2c8e1eb43cc87f9083a079c12288a6943312a4514924c8e97191c47088951431191ebd288e1112a1bf4468874319ea452c32380ab0e952866bd285f30dfa23443a18cf5229602ac3488a190b3633bc9be8c7c9433)) (q (ReplayFast.packedGroup 6 0x1b3a4e3c9c70cb222849038b55844648a24e3c6ef0dd248844e34a7d8dde1ba4981875c93c3185c30a8b448017466402a865f0cce1bdc2f285e9040248844f08d2700fe29f45aa8c8706f60d64716828d1be6315470c945d266600f46c28dc1049a039c0a88bf30c32002a643c5e515da196445094e719212d5669389e12442466402a8c87198e0e045aa8dfc9aef49c418a4d51863a301a663cc870cbe199c1468df31c6e31545aa85e515da0dbca2e8c4f1aa218546024c878cbe199c37b837b06b2331c1464a7d94fa321a5aac1e516a9321e2f2922113c238cc2f48201011a4664a7a8e2e94fb197c3338d2706e20a342f285e9040201fc8cc80550dee0c2453e8359070e51749998c871b6e36ec6bd8da1049a0b4c5a94a7d93c2488437786e914fa2dc418e875d171529f632f86671a4e0dc4146830914fa064c6e64a7da442349c92b49c793c21d7245fc05100aa0a42141c8bf1c6a0a0c18385e50bd229f44e34d738d7647344684a7d85060dc445f8a7d1cde197c33385e513c20a241538d610c7535c61878dbc93cb1bbc374875d0ebe05b47594283850627941c98e4a9ac31bbc2f286e9267e1d72693c5e50bd2087c10043879a4e01541c34a7994f2376a1c3c65f0cce0e1c9248d278dee48324f2c9e515320e046934d518bca0e0461e8e191b0a45f41268df29a4f29f462a4cc79b5a321e02185e90bce028c089803498ab197c333828913c2392253ec8bf0dde1964374861311421d74a074a59856e08d469749e593ca2b2a4f0c5e50bd20a7e11182008507279452c8a7d1c6e22fc37b86e9050636fc14f82fb063706b49c6429f853e31541c08b7a85070a7c45f8e2b0dee17942f486e900960c2c0a88e0504020814141917b22fa081c1118d971c2e0be472080e113c2386c30c8812853f22fc71585e50bd20b1c18c831b1c0a0804102828322f645f404482231b2e385c6d48e41053e04c46e8429f812e185414f431b917e38ac18d82c70bd20c2c6df8cc7190e02240b081eb1b49331e16388bf1c5617942f485e702223694a7d81eb1c8202342fc8e3b07ce169c1f44c878282067c0ca81a91ba237746cb80df2a8e32163e087eb03692ede93f8cfd176e331a53ec9e50dee29f457a934b1595310e6dc8dcb0bf2370a61ec65f0cce5d0253eca7d0dd219643c18b4e94fb0d845594a79a9ca375a52cc5e51685279613085e513ca17942f489c693cb07d45a149c7840a38424d2cd271aa122fe45f8e6f244222fc32f86590bca32144e389a50d9e503c6b8832b03ea298461e8dea934b271c64294e1062e199c37b85e505260e5c1a88a59134a35c467b872d0d2e0dcc41049a58456310c0b983310dee5384333839706a20a4c37486590f0622fc18b865f0d9a01c4209924114fa2694a9f89e494b353846218173117e197c37b86590bca1ba41959727281e1b342098a792481271e64294e1188605cc45f865f0dee19643748c87045629641959727281e1b3445082ad0826271c0474a598dee5384333839706a208ac14986e90cb21e0c6218173062e54d452c83311ac233dc662835f25a230fa6b0c6e90cb253843c18c43117e197c36688a1055a01c420989c722dd321e64286e90cb253843c19221117e197c2f486cf281e35dc643832d065650040f58cc519ee0d7c61e8df0990b538491086b31ae60cac6b08c8528021ba432c8783298a38f26b0cd730656386c374865929c21e0c71e86670dee17949b4839706a253e41af8d60a9f3538472154c5a4fe390a9b4d369298a0d8c70b54e1917e39bc91094e107220e7445f9573190a4d4670893511c9535de71e8d76a98b0a549b44c858bca321430a8c86988722fc37786e90eb6310ca6254e18cbe199c1ce83910511500632f86670dee4d2c1bd839d0511310e2f488bf0cb2197c36782ab03d21bdcab98667072e0d4437492190d9a1bbc3ad8dfd1cde310c72182551b16500419496291b4d5316a078e6ea8d7167c9c65357a6ae3782a07cd730bca2d1430b8d70a6af375c2fc8de6a44317942f494e09c9b2c945a7857f167537de72685ed1bed483666196969c7b1794b4c4ddf9bbe368a705c2ed29b5369e7378e4f0bda37f2661c17d0302476a61bc70d298928ae6d38e22917f179411788bf1c7a1d645159313082a30dc1cf832b28564e0451892170272178c2de873f0ae239a47278cbf9b6654646e948bf9c7a0caca7d85e514564c4c20a8c370cb21ba43c188bf2c9d30f69ab8cc4917f199c37b835106ae0e6445f4a71a41a324a52cccc7281e33f2515ce3d0eb219643748c3d29f228ac19782ad2bd2330a515c6ef0cbe199437a85e500a6014402b8a71092a14e4515922114b130f671e8637186e1d642f285e9045e080432f86590da64b0c28c8c3d197e17940298a71138e54040fa8a591c1636e42898e08997f38f431b8c370cbe196436984cf12a245ba61ecc370cbe196471e86d3099e17942f4822f0402199c37492d705120cbc1c88cc2986f546c1b8946b187a38f4309832b06f632fc67989ff186d546e32f8c3d0cce17942f4822f04020a24a358e3d0c260c5c37b86590dd20cac1ce8cbf0f060d4461b82b30e1e35b493f92b8a9f31794a7c546ba8d630f2a7cc4152a3551ae71e87590bca17a411782010cbe199c32c86e9065e53e41cb839107324b5c145878329d6) (q (ReplayFast.packedGroup 6 0x2041c19171247a1ce48bc8a6907d20514528853d0b5a28941ea906d1f460c3c871526587aa46da8f4c5f313e9393e2f989f8871325449e3807f0d5e0e2411d801d1c9e0a4491e82009cbb277c18e8a749c9f01ec00c81a50b5a034a523ca4714ee17cc4fe4e33846a4b4a717c8a70ffa4b4a712c70d25ed388e9d9835d2565387e0f2903c9c3b0f1c8984e1babe611e49324df7876601bc424942907ad371607a97389b7700e402495129b6f1adc20088129b63038caf64d9fa7b602acacf4d9ba4d206d26cad1c1163535c657285b5150934164778895237e2b9a04fc09f0e872b942d78a84813f304c57586fd0dd235c43a18aed1a0a2bc43898af315ce4bfc689857f2cfa2b8c57788e508461a7c3168d5b0d0a1e94335911d0b8e125c04f86d09a0b35c46828af501562b3437e871d1ade23bc6c9c895063a1d1a3a1cd0515ea1bf43928d9315e235bc47788950c2e1d0a6c9cd0515ea304c575871315e62b9c90f8d91901a59f26b8cc1315d6341457a86991ae22bc43898af315ce59f446d911b23d135c66098cf515cd344e2bf97829a0b16c45424cad8b2e2bd2609c599150901960328c132c8a036c621d1810cbe582a609cd1300ca036c6098cad188634140208e3d077e19649e78e4f1a6a47f2656c0db1c7a0efc33286f50cb2119ca0d85789887344c03293d51c7a0efc32c8d3518261bdc37485e918864fb417e8d1301b635c40e583a10736503c6d482830dde1ba42d58cad0ac6105c3ae8560995b1bdc33383511c7a0efc37786e90ebe52e465680b7191d35c66218d2700ca344c06d865f0cce1964045808902e2321c1cd8e2505221b341574c439826019437a86f7188628ac2b881229827344c03280db1826573c0b486f70bd21ba4515813518864fb41d082f89827344c0328c13145634161d18c43aa62364c0718e1e9827019406d95ce94f31214b274a2b808217a42f38e1a80cb362c0738065188634146c88c1314f238746dd80e71c46144c06e8d931afe376406d8a2b02d2228a515c0e71c7a0efc5158b1894f334146218d91182635fc2f28e6514f2349c1d18db51bca4d5c6f08513165129e66bf8d2714f235c46e6830b1c2135c6693839b1ae1364637786f52a0214e2682cd051b15310e6c580e91cc201946c580e701ba036c6898c431b2605c44514d8d8cbe196475986ce9887344c0328d8b01ba310cb388d9e98870e8c6c68e651a4e310c6cd8d951b3a36642fc8d909b37349c0228df71c1e0c2c7194d8d9cca1bdc2f28d27074636346ca804500860a744eb8db11c7a0efc2f68e071c5e0c2c6db4d9580a205c4209926129c2122ca214d8d9b1a36441858d949a2735fc6f440659b1601942ea8d0581d23982032cd8b01d21bbc37a80650a72166cb278e6080cb362c6bf8d9b1a0a344c6e280650bb236d26e2c5d91bc9344e71e83bf0cca196423785df1bd101962de80e701ba35fc03280691c7a17942ec8d8f1bb2378473287f50766144c9ab83db1a26210c1e388770a9d34166cd8d8b01d235fc71e83bf0cca19642358de31b8a394472d85130ba6396c71e8e5d087a13d46824d9b9b16037407485e50bce304c1f684911b3554062039500a9f305a40e54d8982d2559a6bfc0e529f258bca938e651b1238f49ad85ed1afd53e6a7c80df2cb2367ab38c4872c9d596697e96589bef38f41df8df70bf2381ab2cc09b0cca1bd4a968578ac9f17942f3828e9ccb1054732563587660f5ab17c0eb1c4d58a62e18e60a683498c3e69341016557a60729589277f4efcadc558187e64842924c3f72421389637786e9249137ee2f48e2527da37ea0d1c0f50345550e3d592632b7154fe0849538aa7b132c9c054f981da03aca7c8c871c3d549658c8b1d07aa2c226e1c0531b85546e3879754a49f0ffc254924f0a9d371e0ae814f1b8d546628986069c13013c0268e089b93372472a4e3182b638c2a7dd6d92a8d53e6076953ca9eb185c69f4e2d9cce550c72b4d719c0635c471654e7816e2ba2a72c10f2a294da6117919aa3b70bd4a7d4e4f8bd2179c028809b23b538f672796611c79476e01a86f50dee064c0c781229c7b393c71e936923b6393aa70c05124814da632f865926d1531636694e2a9133b7c0e5540f8dde197c1cd8796a803397c23c8e56a7bf02dc56653bb923202dc4a24c0b829a302a9cdcda9122138ee2ec8e3aa6d31b3496e94e2a6bf0534b7d4e658bca399299fc3f52c693996365922e9b9339942898dc8a667137c285527fa9fe2d14938ce6f26be398292bc5d32bbd49263af920d8cbe19642f2863b1bf21b4a8f2c1632775191e02981190c8d476e20694f4a39b17540c8917b820239260b881ca9c8303e40e54e3d8bce560271dc16903224a1a71bc08b026538ae37786f500a6015c29c4e1b80a24e6a70cc39f282537ce20995329baf116c2c84dc38222476a6d0c6591b4137062f295249b7f0cac0984da588b659126d0c6e90f01304e2f285e7182520962a78cf50aa5191e2f485e70082191a3fac21f04f24792312c09501ce02c20f3c24d1539004e3f788250fda1fd43e681570076084c169962f02520c940048013021a042c39187030f5e079c8b3867b112218926cbc5e9058135ee04980b0834709f40d14c5582123152663c0ed036d321e04d92ec98ab055409449c78cbe1964a4489c727be) (ReplayFast.packedGroup 6 0x1c4342891c930326048f988ed0f425b3447987a50082011c50489cb13b6108c342912708d62f0c8e08cf5092e15ec2e34a09ad9a1c2402180450156282433f8bbd27324f8ca36857b06b64704966914d13cd26068f98729189a47cc47687a12d9a44d44c0876d00e126063428980989b23b43d09135133a23b43d096cd11de22543848047063a1d1c67a9127123928260558043008a267405b8991229a25f24c8c36712f924a6159926e87c748241c4c80d177d002e1f18991124a0104023800b0af6160c2bf84ff09ee24b448e84650baa43ea123c5af11fd002e1f189250e120e240058bbf11b6446c47f97850b5624a2005c3e30eda24940058247189a24ec03886850b2224747ec83e3124a160c2bf8a08989b091c1f1892500fa01ec03f808112765b1c48e890529de29561e3858313a9091e022800b0656010c17b835b26fa24941f1870907121ca412392ef12f9091e49283e30e120e245de8246932324941f18709071226445de8904932324144c881e5048e285603e807b00fe0204a774991808601147a143e392920f8c005871306d21e0c343837b229e4864492891d078e28544c8899a942b4df41b4800b0e261e0c343891d00fa01ec03f808129de24941e38045008e387a1f1c3e31229265647888a52d3d0f8e0058c5107c626544d094cb13352656492870d1c9e0e243948043008a08d44ca89df06ba07948b18c4d09e63cda4cace4f124a002c02280470e261e0c90c868713b2283c1ae81e5078e40921f1cc5107c60d6c1c4965d10624a5c41782b70e52249400587690e1a230c26f899514e6295439a80710d0a28541e391b9189a184c522c0ab268d2656492800b139e3b0c4ca8613189e24ea4cad3b32372272a1f1cc510712249400589a11336313c1f18613132a1a4c6c0889123722912628cc51124a002c7a889a10e261e0c3c2868713020f1c4c8c58b13021acc03d80470102264426d8fa3894a43e27a8ce4f071228a41c4837500fa01ec03f808111da44dca4a94ee9c9f002c0218045103131461c4868d06b631441b68ca3134131461ad838918a2393c7a88ec313413d46b7783889c9f1a34651898098a30d6c1c4868d1b0222446288ca312ed36061c483751a5b1ca4a3f4c51924a0f1c8988904989b26844ef965d2e9244c25dec7292f912e1e34686ba94b31a0cb8d4a258e221da439482b322ce13cc16f4a0586ea0d8452c49d5a70e4a3c89849cf80860114512471980964d7a1f1c62d189d0c0e4cd92cb1329002e1c48a0512821bfc482800b016e27ac9be89d1226a0d8c0f2831d05663142005c905140a01f403d807f0102002c8b9937d12823f141c4400b8712250405b800b048f4df448a400b940a250437f83890e3a1da496c88e10e320c0c46184df11c64a5c8aa890505ba02dc33f8261003a01fc4e489d913aa08ec352837b054e0a24100800b231a272c2c183c7170e3134123861307c6273a181c941062e28141c492d911c221a447192970ed21c7448282dd0cfe1bfc3b68041008e1b8c1588303053a34b499c89d90d32273ca488cb52962272a38cc941140a0e2496c88e1112a1da438e890505ba02dc37f876d26221d1cb4e8d8111860ac4727829d0e32275c5de89d49c9f01f403f833126fa02ac5768bbd13dd3606021804709da13ac7b642dda26a0d8c18e82b305b928f603e807b00fe02048b94a059292281451e8a459d862602502ca0514ea3e8c4ef8a3d142a291403e8041008a01fc72789f904760cc472e8f510d4a0a9c6c0918c9ea352045394e4f8666393a79fc72922c52e0e88d8d6e940b28f41c4894120323cfc5028701008601147a891d113960bdc5c1901c9ea30e2403e8045010215ac67a8b6d203a3d44821501da8724df48f44a05940a524c4e84b83862e2e0a79fc925203240740f282c7128201f403f83311e7d40768e8891c9e7f01f40218045010215ac67a8f3f20520b4480e501992820e241b48fc5816e24527a8c1e513a20e2403e8041010215ac67a8b6d13b20a9c765824d21153b0e343858d0082011c211846e947b25244a08a3d078e01f40218045008e01fc76185f312fa4df41b4833112ee0c747a8901905aa424a761ca3d078e0e24020804700fe02042f98fc526fa50e41b689f50c8a1a3430f8ec29f8b28f42f983c7071201f4020804700fe0204198903b13920dec1b4930b0dda486432289d91f8a1a34761d4871d86093c863503b808a011c18e81e5203128f61c48a3f016e27ac9be89d1071202dc4f5836913164d2ca4086ed243228f27ecc07d00f601fc04094ef008a011c1e3903b03ca24127d1cfa307113f1630f89d89f4702dc9be89f897770794b7e4b93a25e44f46b74a539d7617b475f4a5194a644c2523c69929ad28d637f82d505a62e4a1c6c38d08dd28961b68818943719c43ba49f39f8a0b547ec4389871245d44a8441f8ce25ec21c6c41f09b10e261c4838d148d258e03e8043008e0204b8c8fd50acd16e603e8043008e02047ac90ab09fe13ec85a90b10b9e15aa1c6c38900fa007c04089f3147e165c2b58a3512c616dc1c68a2f247a16e42a18a3907d23e8c50d49f393e628942cb8b36944b2eec4f9c07d010216f42b58a250b5a29442f98081003e143c1f2854913d20e0c91e89f31f470f548824a518be64b844f74a2580fa01ec00d801f00fe)))) (q (q (ReplayFast.packedGroup 6 0x4e8c4d0447f870a40c2131c49d0ce601ec0408303048e10b426a8a150086011402387670e16098c3b8876f08fe10f481b82d51ed511fe0218041008a3a0c16a8e9e84cb01040238f15087a39e2131c49d0ce61a7420d807b01020c0c123842d09aa23ec00c800b01aa007403f88e311b6216445286bd0d72184c132847f07a65d1468f826303fe3bd2132c67304ca5d124a0c70b177d2086338881986e651ea34bc7a128d916e63968820886352540f2915b22650c0e2dc88ff00e21a1432b8697060600dc005801d00fe07f4965836f276e271453d89a3142e10c453745b9806e2544181835b0d2e206403f807d0662002c00e81fd11fe0204350837f2706585c91e86e70de61bbc2cb89410b7225844af857b0b221a148c682310c821b3c14989631386397453681f52001258eb3b938692c3020403e8567147e5304517495f810201f42b3807f066223fc02180471eaa39742bf89628b7326744c5831d0b71243e01b800b138a184c30b8f571375206618188ff06dd1a5e03f807d006e278c34b833113b6002c00e81fd134e006c40c89c906fe48f4b0b89d7028a07d403f80810c2e19047c390010612419a40cc5f313a11a5e01b8696860700dc4af83030d2f278c398890e860723fc0388657006e0c0c34b8a7b13424edc1ae89f88d2f00dc40c836312fa4edc4d144318ece08cc34b8430860701fc005801d03fa4b2c02288ff0606270c4d08a6d03ea4a72181c2b300fe002c00e81fd259623fc0388657008e011435980370ece25844d1897106064edc0fa8a01200617b482d4961808a4b124afc04511fe00dc005807d0036007403f895f14ee276c4ce8a7506c607f419881e51efa05142db814092bf01f403f895f066225dc47f89df006e278c03e807b00fe02048b9807f001600740fe807d0036426482e8307061643147cb83850281257e03f807d0662258403f807d06620c7484c490fa0aa257a47fc981121e23ec05597270de64eac32b8797070a23fa4c0ca15121e01f4022807f058e26044e589cf20560b4c1989098939f260416389e693972604163890f00fa010c03f89cb1ebd260616389809367149c2b1498191f6482c00d8731121e1c4c3c187850cb20074162933a92c326cc4c04957a0f63abc12a9012921f0db44874941a322297a496c00b003a01fc0fe8f568ff308dc3fc49258e1e4ea2487c8fb2416243c3898731124a0dc41c283910eba184c4af896113fe255a492c8fb0e621c4c905878f00fa006c00e807f01024b5491e87970c7e197c3ad82c51faa158a487c78f00fa0114040856b128224b4492890f120a15240f29042923b002c11b823512e123ee01b895091371a0c980480583ea1d2a3c7c0370b2e254239bc61f0c2e29922d0c00b003a007c04085a10d4e1cdc2ce83e5265d00de482889b006e20144e789d911f608cc33d81e5123a1e3a4ecc9d9052a25da4e7c805121e01ec01b800b00fe0abc47d8043008a273c8098f4d05a60b5483b907b07220da495a9080939f00dc03d800b00fe0abc022922a900b2f0c7e288fb139e2502129c2d31d6100de4028949006e24140209439123a094c1268eb906d2079444d869b19462722129c905006e2474a1c889b046601040228ea304a6243c3c7c04520560da444d869b122a28f41bb82b50f1e1ff4389871b226528f644d89152ea2250248ec041008a4b9a01bc037123a0d6c47d94cb2872279e03e807f139726cc19889809367010c02282cf05a23d0a4c0c043008a408416a8f58923b23eca1c8a1491f720144a447fd856a500a01bc8050ffa24744ef88fb113624141198043008200dc02281e525a62004440913127660ff44c090131e863a8c1ce83a120423f340ab821b29852606022902a8ffb2474482807d0086011402380810ffa532c8158f5f219207944e883c709f6272c86a91d10ad51ff63b4889b0d362414119891d06d2010402280470cf63b0c3fe890f03ca38bc751843320791ff644d82330d36272c4f392d306ee1e3c3fe491da872226c48282330d3620145e1965f13f124261698f4c9137002c48448058e0e260448e889b052a201244dc91d11361c1c0058bbd13552476005890911361c1c4c0868d06f2595c4be80b710322672402c805130219c43468041008e47cc1bc88f12ee622942bd90af0d79226e0058bc3120a24744d38363113524765e18905123a2f0c51e8904923b260448e8b8d27c52476b3c89d09137002c48e89b313a21c2c44d491d801601f403d807f01021c24a76889b93022e34468480591360de4402489b9302002c4d689b32d9a236c88d91f4900b247449289810d1a1c242c19358886b1604252910c88630d8c33e81e5086a44c4218938711c6200c6ad88aa886310c421e96470ca910d61b1867d1122226c44088a7100a238412f8435270d356e219825e989b1c9ca6b4981930231344c54c518d3e356a626c98118a2313236cc3610db1314600589b30e0e2f0c75289ea989b260400589d1226a236c88d91f3136528261bb8a129303260449d4819808601141ad881924b9260600587290ed2260450489c1016e26ac00589c112e22f0c16e89a69787010c02280ab06ce4532504c07f001600740fe87090eda4b2c4dd867700e2197434289ad12e2160c1e38bbd23e227544d58371269e269a4c0d1f311da1e84b6689810eda) (q (ReplayFast.packedGroup 6 0x1d1607b8744939f0fc4b1a40438812010a4e5c2791b89272606f9546938b1a3463949c381ba5d1a4e0c0ab26c926fe055935c85f302ac17c42ff81560bfa17dc0ab05f526ee0c792f288831c3422049b381565a4a4d8c66f2d1d26b6b138f6293571a1461649a781ca569a46fc0ab11bd268e3b4912893431c3c95c42c981560b224cec70f2a19266e382903893231c04a42498b8e0a59ea4c3c03f2b1926062bf935292fb19ccb6849778016105c11692608033041c094400d887200343dd80b3000e004400c497182d204c49be818a92db02ac180496981da56024b1c4390c89257e4af8acd03ca40d40f7822712c308941d3495fa18a53640f690352d22092c840912b22ad256e1b18ae092a32e3497844e78016139c90e47898e261e224a4c73b2dc124eebaf91ef28f124d632b865b09291b9e37386eb0a7124b67498ff708723fca48ec05700a6138439a8538922b5e6c4069784921f05b4a99890f0e6a158a487c16d28790bf605582fc920b14ac9b848ffa4d6209247dc8fb19ea2cdc29e8bb891f72ea45d38543175d232e0b28141028e14dca2f44939c7a361421c8e468777459424988ca806f1a1462892cb0bca4b04a5f803703b20eec91646318c624a0a06bc00b22dd034e24180d701a6136426980a50d4a5862467c00b2b69225e1fb824690af00e4aa1485581be53ea009c15701ca004c8cf43d78f8e2114061801107ad1e3e01c80e90f591dde1fc803f01da056c3d54745890e034a271c16d081e15ac2b187512bc20b9c27183cc8e6f013c2a5853d18311c7e3bf91188d2317ec42b847c8cfb1bfc38592048c8b0394adc462f87f2100487945a1807600e473e44d582da367a21fc00b09ce51c2181c54318a50bc65a7858116750a760fa906084cb0fec1e44263833e4c6a123c03d279102060a9813a80ff129424e8cda80fb1c4c30986150eb601ee3998aec80e3002c0479243045a1d72023c00b020645b4921875c808b002c029928c808714b4178803107d101068728ebd0872437201bc6850d3e131431786cc803f4f54b5783aa803b0e841d19090803300fc21c83f92655002e01b807b0086002c15b89fc8017007c02182b1053a02acb93839d072201fc005801d03fa006403d8041008a020491e8641056e26ac4fb899115da185c0fa8ea9201209348254043848e011c4828361048e011c96c88db22b601c4470889500860c5c03f800b003a07f43838c3b0e46243c3a240718032002c61d89c08087091c00f804500860bdc1ad8047123a01c400f829d0de6011402182f706b601fc005801d03fa00640238707006e02041b88373138a270495089bf0c8a3d5c96c96d3137501c6467833a803300dc4a8801f06564a6437980190d6602ac005807d003a01fc04093930eba18fcb2d85a1136500661238037001601c44e289bf123a0062038c07f0016007400f81fd01560cac94c86f30eba01c4965893a80e3011400f804306560bdc1ad82470c2624d400dd2af24ce30ea00cc8ff00e2196c022801f00860cac17b835b25321be437982b1048e011c383867700f6006c00c92d520aa0dc40c588971a5d091e48a807b9786007a023c8ff1291007e13188fb142a23fc0058043008a099400f923d0606091c03d89c3135a26ec338804713821c7c7ba8a35209101ee181801d00fe002c47d801f247a07fc21f807a860723ec00f923d060601fc040863e887f43bc1369072848f23ec00f923d04ca098c1818737087e011c30a8a68808f007c47d82470606011a21fc615141501ee00f801900f6002c12380d51e22007403f800b11f6007c91e81ff003201ec12380d5142a010c0228ef71de23b5413382d505a63bf4786839d1e05007e47d83850016256c00f85a911f50b6638582d8803f020412388fb070a0dfc1b882650016007400f83e52cb6285415988ff087e2bb451c8a6d14961dac9d7847f89be1cbc937882e887f23fc4b681f50e5a1a4450a82b3048e1d9c385882113d227ac4f784df2b25099621f830304ca23ec309892d0e6e2d141318a0f048e011e03d8041008e0204b4186570cc211c423785d109b110fe0058303137e23ec1328613125a29940fa872d11fe29cc33b8767003a006400d8247003e288c50a837106fe27d411b87a3275d099618188fb04ca16944b442658606091c03d808109b2099216cc35f17690996023804104c60c0c50784650af623fc5398a152dfa07944cd4263848e098c1818a2104ca12943c78a1c84cb091c1318987048e002c13189b10606288434888ff144e19f450a870b0ece01ec040842d09aa0104023807f04660d8c14a82af1d5a420c21e843323c5098e03d80810606091c21684d500160104022807f04c626fc24e82af237625c2131c07b0606002c03f82af0d3a0204123842d09aa28540218045008e10fc132885504c608cc23f8e2121063d2c80782d52d72238c16c4263860623fc4cd8263134110fe47d8303093a126c2cb8a5c85b3011403d80810606091c21684d5201e28540218f4b05b223ec47f843f087a1ddc2d8896c88ff23ec181804504d60a54126847f12d121560058043008200740228e831d3e3ab416982691a85099603d8303001601fc157869d08360204123842d09aa006406a8a1511fe010c0208045008e3c5473c8eef1da6099477d8481087e093416a82d910aa) (ReplayFast.packedGroup 6 0x1b526adc2b3191d311e0fa8c469a87532c69bc36915cd347e431913299b7336c1ba8cdb06e20de4661d4cb06d220045428ab71232330a66dc37125aa532c1b48af506e24b54341880106e6336c31b8acb0d4a0a9c903977900a203dc5c680d7075a070454c4cdb86e60dc496a868311422b2a5f2c37317c9330e3528c4f054e18dc63a977d1923035c1d642718d061a9462782a7240e18dcb0e828c84df23bc40f968511e248c48d881f5255e0c4418a826f04e2186c30c81512ee131d60e081c3171931ce811909105a63d6a630c3690ae5314e15e81e88ef707240e3877b171a15742f086d68ef707240e386e1171a13343bd4c3f899e133406b87630d960eb2616c217037d23762e588dd0ee9301630a93b2979b07a4193970882fb0b0c0be8352973f1c0c8534a7196762d242528b0694d730fc9ba8c1494bb0c74391874691f319cc25286be8ae723e41d3456586d22974ba5857324161e143c387130cda2c945598b49169a079430f831d0e46159467a853f263929769058b250b1a482c58383c70b162cec2b987110af62acc898889910a221b467597bd162e169c5984573a41615cc52e871728722f3252ec57306d2482c66292190dda52f45bd4573a41615cc59d8ae113f7162ca4c457394d6297490582830afa2b841e3870d26fa52649e589fb059615cc0f09541137e4f0c5a188990e7621b4bde8b3094d7482c5924a5da41628b464f8717173d28b61b4939c93f70da416493ca93db5ad447849eb81164d9a4eec229045e0bf2154c4c10552032c49a86d293a719cc25292bc85b30dcc16c438987125e124ded6e114d526d61769160877310441dc83cc935f29c41ba8379188d26a617c82bd03f9267e22b83ca931f00e4073921092f703cca88497582a60fd4289882492e3054c2a99289010125ae07495b892cf56ec21c944a9273043c0bd4933843236da491c16d2b79246e1bb93cc921b0e9c11282f8890f101c243961c920732449d98c0491fb0a9406b88f98e26497c3af897707512006a658683100123de1b68ada90031ccc31692c1073a497a2fac2d5059a5ac42fa474986d24742380c6a30d061b3236fc6830da5193e8a395b08c07105426d45658e024fdc3a4450d8c0645f2285c1c30382023a284c2952d51111601e8039088a3a5c4c789ed06ba274a264c4210779110e01c803d007e00ec7a08e7f08c23cea031c4c906b600f401d806306ce110c4ee899f0cf60acc639870f2ea5110e221867f1205110e3ba88e1121a248c385844280c724cc264835b128e240c0318651046a08cc4d4917513f61c942b240638cfe00e401e80630ee913261ad836d06d253444918913007200f448687110886200448d89030d0208d412f44c3a09240fc2fc900a895b3a2476585131d8d111601c803d1d3a3a842898e86888700f401d8c6080c759d412f4061918e4774975405f81f60aba013c37912e1001601389330986132433c8c2d11322144436889110c61c1c2de8039007e1424222844318a6193c491805d00be018c030803f0076143428585530dbe21f44238005095a18542fd45098b06164c51644c98e0e19e4616889910da248c01f803b0b064cca013c933127e009c261c9390b3225aa013c03f007619dc3838c2d113221b44ba891b1246009c29d85570a12137c2cc8966804f19dc61685891122218c01384c30bc6071447e40279266009c47b84c911f226f42c98595136a5ecc4d748f98ec6184c95748f7926623dcb3988f8804f131c2f181c9038e1b8401383cd224d1326197832d14ba13242f14975926619dc616889122ea253c88d921e927324fc389858b29322964b8d87850cda0d6c1b48939007a00ec4ba897b0e1e0ad4ba98c72927300ec49c8913121a185415a89ea98e700f401f870f0be9318643488172daa1b8c16f4c53807200fcb5d4c2d807a00fc38385f498331c244a84bc98b1a5d2a4e4c10f02f113c613589c8821b0434278812a8c4b039c105927b0c492f0e1018205011a00cc1f3400b801636324f2c00b13c92ee60058dc2976b002c8e7438780160e1a5d7c00b19852e9e00594ce971b002c7594b65801634da36bc00b0dad05fe005817e847b002c11e43e180160f82264c00b099128ee0058a3a94f7002c9394a778016496253ac00b2c4129ce005924294df002c8b646e180161b82536c00b28e529a600594d294cb002ca634a5f80164bea52ec00b2629292e005922690b7002c42d4a3f80164a7a51ec00b202928e6005928a946b002c93048b1801622c2464c00b119128be0059114944f002c9204a238016445a212c00b084928860059192943b002c8c34035801600d2047c00b011d285e0a99518942b02ac1ca83992cc6450417b86f3057a0b043ae497183ea25c2507c24f049639ca505ceb9049a40aa502c37918c12806383877293fb4d844cd88cc92e31d2c8ee96f889571a64393878d227a401a062c00b082648da05ac09301ba1eec3e28861016a031414a84aa8783198c1e04113822625c24b4c04f12d127e6072934093ef19fc50242d9856a0b624fac04f267d27be3868b64864302a419049eb8cf6546a2dcc3730b71225e027889689c7598427149e9809236c24f3c2351c45278e1ae92d093bf058caef49db82c6495a4ecc57f18e9275e1b98bc8933b0d744ce4019829a00624e8c109254d))) (q (ReplayFast.packedGroup 6 0x336c37081e7180629642bd94cb06b61a0c21745ff8c3220c42ff889f1002336c3708c0304de16e430989ff0ca6303c9578bd88ca74a5c3b586792372305c5ee8c1f083608dcb6546198b72184c66d86e113fe079c1378c0314b215eca65835b0d0622ec2c5842f17b22f6c5f082b917b917fe2dc861319b61b844ff81e7180629642bd94cb06b61a0c89b888f117610bc5ec91b917b910be4ff92070702125c5ab89cd16b1094e4ff804f009a26244cb89830d2a17fc44f888f237226320f3c7131002532c341943914b2336c3708c0304de16e430c81b3074217740b893d52aae194c0e580db01e61b4c32f920725aa1d34a5286390c26079cb7b93db0e7e1acc2dd95970ae2149c10182530fa61fe4380909b085e417a380c701106641841858f9a8ff322a43fc8f49049a2faa380d0751d620934380483387f2084c0ab8325104e57b44f49435009e3b6a3e9d005202e0c2c7bf425393fe094c81690311d3240bcae28eec84a74aa43e982531d011f4e38082d311523d949de8ed08e03427484f8fb31e0211e421c941e8ca705c42ee86371ad5186630c880129961a0ca1c8a5919b6300c0f383ad27b65abc2dc94a5054e588c649826f0d86029c31b85cf0b5615c42b1816703611866a1c94cb19b6300c52c93db10021a0c0f383ad2d5e16e4a5282a72c46324c15692d50e9a18dc31c826f06d21c4c2e785bb0ab651c451395a3004a0b122dcc68314b2300c1378619055a194c366868928720aac0f788011142532cb57839307420a4c66d81e72dee4f6c37090351b6e1c043e98a530ed6004c56c85b915691b8e10d95e48ca7176c92946199002532c341943914b2336c60181e724be1cd436a85db22be36c20f3d6f727b615ec03186b3065a50941cf8391073a07bc45086d526da59142ed8db101b603dc6c686530e021f4c30c86e30bda41f40f38eba8dc73afc83f824d0dc51f4e7f685ed1fd51c067b385ed1ec118660f281e3009a055437185ed20fa541430c8aaa8dc741fcb128f108ca701348198fc91e7240348168eed07fa08640aa8269102509bea1c868329961a8c1379425249509be34194cb18061a8cb988a592dee50e49ed8cdb100215ec031826f11421b3c8bb82ab07420e4c0f786530dc636dc8199005202e40b474c83fd043601340ad94c28dc73f6c7e482d31e65194e351868304de1b3c1558701098211ec4b9826f24be1cd4a6586a30d061b3c1c98801114245dc9528c0308f6336c329943915a5194e1e396f70ac6426c82f8167085f0c2c7cc426f8a761b8466d8a590af6532c1ad8613085e125c36589990cf21f4c0d983ad148209bc38691b9078e389444894a70dc6194a137c6e1056e1b8466d94cb06b650e4400826f195208d436f833b106632c2520c6130dc2336c52c857b29960d6c15a89ff139a09be3708cdb2996200452c857b00c61acc36f8c1f184e1c943498b5923da0e045ee823704dd273638782b50cf246e41e38891294e194e8ad86530675266660186e119b650e4661497398061b84a65835b28722fa44e68235011e156c64a8c970dbe1c3426f8f3f193d1fe673e83951d011f4e3e9842f098218e4341847b2872532c9ed8cdb0ff20e540b88a771e9e2e34793805506163d123fcc7d328724f6c79a47d394b210bc26086cb2872529430986832996300c351847b27b61b8466d88010af60d6c38987f9072a1f4c52089ff056a109c3358231067620c494b91b915491f4ea5286130e7e31f40a5897315a61f4c414899898fb18e4a774999878e5ccc7ee8fcb04260c924b9c53b025e46e41e38e252e6622447ee8fcb0dc6456cab6833c8ff319e426086cb0e9a18e430986a308f60eb40b88b8d00a25de43fc89ff29dd1fe64b9899912f20adc957938905a6347a217d4390d06532c60186a32e624f6c3708cdb1002481c369829307264b54a52861306b6330c7b4842f2062427c1698ab50ff22b62217d4a5206a429476082d3085e2a745708c7d15b1330e56789ff1541324e2498dad159d300e2c68a5896e300c401982c490c7023404485628dbf29642c5871325c6532c39892d50d4216a42d6839107261d7cbc486de8dc31b843098d4329960da44008aed19b62964a1c886316e2324c404858d19192dc6a65836928721cc482a8b7090c7532c1b4880115da300c37086131a86336c389886325c62fec404d1b910122242431d4cb06d2200457686e10c264ecc4488863255e2adc66183811509300e37086131a86532c1b4880115da300c9d9889110c62bd49579175156d300e604859729a216a42d68c0317f630044358bfc8dc31a0c45087131a86532c1b4880115da336ca1c92e31b021b846cf8c471b8a0e446e181e503ea2f5a6e2d4cb06d2200457687130d0622846a18d810dc2367ca1c8c4725c629642c58cdb24be1d8c39a93db22be36c41c98db71b8740b41e38ae29b6f36dc2f692a89b6f3d9c16990a29b631b5436786a324a51b8652c858b287223a40f7808d010a022419686e10ac61cd492f4d9f8d06350c6c088a119b6532c4008d85072645dc6c64d859b021c4c9718a590b161a0c4508cdb29962004a1c86d50d9e1a8c6c284d3010a080c6c6839124be578c3b14d8da00a419c2f6905e9b0b022c04684130272080c3b1839120c6417c27d8f449b031c4c97194cb2dee0f443b1840d073a) (q (ReplayFast.packedGroup 6 0xaba189c7130f06195c1b896830cba4a443c28063074e0eac19781b30b720c4c24b93ad0bbe180c39681cb09a2104c36f875b0de61ccc1a884eb15da1c4c3c2857b2522172c4458885114a446c90f8cf719aa01f44e943138e261e142b885b906e2075c38992910f06197403183550f3219741b883550756007c32b96830fa62bd41b883ab0386071432e8355074e0cbc1968657237601fc36f8313076a2bb40cd893507a61b8490f860111e209b46239297180a317a03fc07f277233c203fc07f199e128c66447d386e230242f7819b0b451e6654285b98e261e142c585b88f2b3ec47de86b71f8516e61b883a707561c4c3c185b90b4603cc0cd91fc8b730dc438987830cae5a0c2ff85b920f51cb69d684da8b730dc43899291003e075c3c186572d0616e42ff8a0a8e03065c8fd45ff866617fa370ceff141e3bac1268e768dbf033c2d145ff8bfe26ba0ebc37103ae07bc196896083af0dc419583a7075208940f4802f03ae515c17d46b98ed60dd468a8c31046a1e6233cc3751ac9194e592837519ca1a341ba872919c6332c90484a513d9186632e8657117d17fe1ae85b88bdf0de45eb45b986ea2f92277c03f007a00e474d44eb89d633cc1b98c8089d70dd41bc8c5c88f71c4c94882711932279c66743b58e665b84308860d0816035a189c20314421ccc3198ee70c1501ee33a81e52266301403d427184a62fec2b2836906f22d5cb288bd884a70dd41b9825283cf079c4768271226e525455042718566079c478923111de018c1388c0d18222fec2b283690ed21ca4387926f06261bcc399934b181e59cc5ec43138aca1ca438983690f0619b432b806318221a34477881f11e22294918929709de0c5c189831103e20ed43068c0f0c2a59cc877837b17b10ed64bf8c111306184ca1985ef0d761ae41da820b01de129c23d84eb02a64caa23dc47b21d513be4c28c6108f70df45ab427184e20b1c23d8aed06d2257c1be8b9688f7079c23d88f1252e301223dc063160109c60f388ef103e23c494b80630e261ccc1388cd10aca0da49d987830c26195c92f860d062e07c418842718e66079c477881f11e246c494b911b0e2610bc9d9835b0c261e0c92f8657062e18340f8889d04e20c46394831084e3159466a917518ad079e13881e70b5a2c1a220c61513fd10be33d930884e3018cb338b0083cf2bf403184d103ce0b1c3898271056a0d74a4a915b085e33fc33a84411a061cc4984444180c65bbc67f442f83ce0b1c03184d104e247e4031842f1a4a16c45cc442f88822c1c251868f22ea16dc2178b62888319d4a4a882f10e2456c1ae82b50e26110468a872f09de11ec69044ef87aa4574688447b8e664c22220c4a30d1e5254417887122ea10bc633872f088231a491e838516c511061ea915d18c910be33a949510622294416427180c609c48fc856519a233542518b7d070a439a138ccc906d2257c1be8b8e84a730548ba8bd883cf018c60881e72cce30520f3c5b116ad018e3898801299650e41ad8cdb0dc2300c0f3806304a610bc1378c0f182a47b440080631806532c1ad8cdb0dc2079c3899439113610bc13782b511da44dc45d833b17b208c45ab83810b5e09c2217c25306b62fa464d842f193d094e39892d507221d7a031c1e70dc2336ca6588010e26018c129847b07221d8c3af86130e6211041ad965d106248d494b88f5237247b4a1c8ca888f71b84129806319b6532ca1c880125aa110456c835b085d1106a1c8ae0885f47b447691372cb9094e031889b0dc2336ca65835b28721a0c400897917e62fc43968253062e0e441ce844113ae4b545f58bd517f2106c24d86a5189e5de405f879484a7018ca1c81e710022fcc3968cdb0e261d8c3af86130e622fe434991c711e24a5c8dc8bec80c7079c370876b19b629642bd94cb06b61a0c38982b50e1e09bc217847b00c60e443b1875f0c261c6c8dc89cd1122125c8ad9167240e22ec26f8bde80c711ec21783c72996226c601835b19b61b840f3826f0d06018c351971d21b62aa429e8aa680c710bc1e38cdb03ce300c031876329464382031c42f078e532c1ad8cdb0dc2079c137889b180629642bd839f00c6184ca518253139a3fac86d85c51325018ea1c832d03de532c1ce839f14b2079c66d88010af6018c3598d851b02013486f8feb21b641f4816821508060574a824253a8720cb40f794cb073a0e7c197842f078e0d6c66d86e103ce09bc601880114b215ec03186b30c26528c5c689cd04a63fac86d907d205a036c1ff815d04220a8223dc42f078e38f452c94cb18060d6c66d86e103ce09bc400857b00c61a0c35987130e6a2474a38875b0ebe44fc1728613073e0e441ce84411fd6436c81689cd04a641f40ae81e32a15110623d839d09de035a217d4cb06b6336c37081e704de2d642d78c170836336c4008c1f1136300c36f8c2723da23c434986790dc21daca5d88ab17ba08c41c0827084df0ad44ff94950c2620c44178763252e205c18b8a5083cf16e4a1c8613100209bc37081e7085e110421786e1046a300c66d94391002326c2ff923511ea1b7c8f68c9e8bff532c3708cdb06b60adc19d444195a22b6420d867b046a1dacb64889123722b4a217c5b90c261a0ca1c8a59180609bc370857b17d22fac33c8bed23721104448824517a9079e2ff85b90c26) (ReplayFast.packedGroup 6 0x302443585ad17f9096e12287130f0a162c55442458e261e142c5801f0f0619b4031825b048a17fc57589ff08621ccc99445ff848a079400f87130f0a162c94881e704b61e0c33680630bfe1864a4a843110621cc494b93c316491866031801f04b6091438987850b164a440f385ff03ca1c3c30c83c727862bd444c85a910da5efc574461980c6007c12d82450e261e142c5929103ce17fc67485b1170117fe0f287130f0619b42dc8aef15ce4f0c448889922362144bc28ceb1ae22ba22dcc1e5292a10c441892350e364a5c47a93c323922c7a122c71304a64a44567825b0e261e142c582530f0619b42bd92910b722b4c5668ad70e1a0f1c3b58235094a17ec46c911b0bfe2b848ba8ab50b5a091456845ff894a1a34bc288ad15aa169c56845fba1925bfc86845b984a6018c56d425b8e261e142c58253003e1e0c031856504b60a4c2fd85b90bfe2b6c0f2872905962c7c34d8c79278516e61bd85b9074d17fe12d82950666094c00f895f06f60b2a2fdc25b06661c4c3c2858b04a6007c948806303ce327414a8c4906f6257a12dc3330e261e142c58253003e4a4412d81e712be0df45b945ef8e66497a12dc5650ed21c4c129801f0f0619b403185fb0bde1c3c0f2825b163e0acc39493c3112222648b3885109be33ac59584338b4e2c4212dc7130f06094c031866d003e15942fd85ef03ca1da4199868d094a257c35e837b116e22d416588810ffe08cc89891230866096a2f7c5ef15b517ee2b287130f0a162c129801f00c62b5c0f28b1b166a4f0c346872918f117be252868d0e521af48e591c88b73197432b837b24024b5c1d585a3185e032c8e291fb01ad15ce26f87b52665130e25284c289df07bca52832d0ec5130e26b966688630ad41ae8430897f094c00f8713252212e60f38be888ef12fc25c808e84df0d7413743bd894a126c5884335966a2bf424e8b0c86271c342f8425386561c4c3c186590f0a018c098831305f6094c9cb8763058208a431f802f1c6d0c4e37982bd0582497a129c1312ab613540b6802f0e6a07a45e6808d03af17742b141318656523417b84d5271d007e38987830cb2075c00f832b291a0bdc26a875e80ff249495b9130803f1c4c3c2858b03ae0dc43899291003e1e0c32b968300c601fc1de84772eca04c4189861508f60cd4129923888f70d741ba8ae0866b1c4c1b892910f06195cb41806304a643e4b7b875b0e662aaa189c0632092443c767825504a70dd4535413186261c4c3c1865706e25a0c1de807f08ee17fc15282a30c32018cbb283350ed60a4c0eb9291003e19b424b89eb2892104c20684c30e6604c48248ecf21fe1afc12a88b304a62aac219961082630cdc30a81311d8a40f412a8aaa826317b48218fad02623d0c27d85fa88ef0ef418981d706e21c4c948801f00c640ac75c90d9007a085423b944909a216e42098407081a0fbc23982610ec6435486790c90746013c7f480e502ba50ec03787c5109250349908f0f04f2417223bc3bd21b20dc4389929103ae40ac03f83130f06195cb4180630bda4324b7b875b08ee1ccc61a86150cf111de38987830f0a1d8c1d1871e877b01fc19983130e261e0c32b83712d064a44031822d077a512431f87332dc223f451c8573286617fc88c84ea877b184c03f833306260a4c0eb83710e264a4400f87830cae5a0c031808701160fbc1da8417082a102c208826109de17bc39a874f07520ef484c902b21a23ae486490cf21aa084c0748439009e0ecc0af87af08f64cac3e287370a7a270c23b86b8877b01fc38987852cca0cdc0eb83710e264a4400f83bd1d163eec7de82550872094a2f7c613082e1054208831300f20dc42b983a30ca61c4c3c186590116563c2f7465380fe0ccc189829306e21c4c948801f2232434475c90c9087211ea2f7c7130f06195c1b8968306260a4c03f878525220ccc3368063066e15c42f745fb86ea2c922f7cfbb1e563efc27d8652877b40ac19b8fac80ff0c4c1b887130f06197432d85ef0c3201fca6c83510de61be416188fd0dc2102c20883bd0bf51b86a6c875b223e17eea4180348987180c062875a80ff0c4c1b885ef054a0a8c38987830c32075c948801f00c61b8419780d700fe180c062840d0eb61ccc57684c32092185457744c389863b142f68ece89872a7c12a90c90bda436203fc1d706e21c4c948801f00fe3b2482090d104aa2a7a03fc31306e217bc15287130f06186437080d707de0e8c19782a30526075c948801f0cae5a0c32c806300fe1e642fd87512dee2d94305893515da09e40678c8309865cdc2f68fff1d9e41cc7d582092bc917ee03187130f06195c1b8968306260a4c37085ef054a186406b87990cda1d6c57a871b0e662bb4349872d07a62bbc30a90a90bf51cb6349831305261c4c3c1866d00c624d4067878d11e21cb430a8b888f331c4c3c1866d0c2618cc57a8aed0d261c943c688f10e5b4a5c45286bb12051b8618983710bde0a9415187130f0618640eb9291003e018c1d485730e661b843b1922f0c0647ec39685af00fd1cb6764904121a242b412a82cf17cd1b8651a841323f616bc380807f1f4e0c2485645ef80c61c4c94887830cae0dc4b4181d7062616e42f785650c030de455b45ef89d626bc57a85ef03ca410457784a515c50ed604383b48b734eb4a2483b5811a)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x1ab43da876b056e09c456182e115822afca4d872b0a7a137c1ea88c110de46da138c2b70ed6275c61d8ad908fe2ca20f3c07f048a0e4418b835b03ce2c948ba923d157a275c58e41e780fe0dd40f3807f0b6609120f3c041048a0e4403187130b164b8c60e81e7094a439c5ac80cb8b5e134205dc32d048a0db402081ef0e6601fc1c880630e26162c97186bf03cd01fe122836915ce09141ad836906da0c5c2dc871325c62b8a020c24507220c5c129836d06d20d6c38987810cae19b434396830082137437880bb105e20b403f8af5159a2ba454f87690e220794159872722ce44ca05dc24506da1c4c3c08687008209fc37883910cda0da403e8c29058a2b8a03ecad3154a10c45734041848a0e4438987810cae5a0c196836d03de1a1c32c832f062e094c1b4806300fa5bdc3a887590df609c405d829f0ac6032c209829d0dc201042be8b250d7e2b9a14fc2450e261e041b4836d0cb201f43a8865b053d0b16567843115410a7e37d827108ee1664a32429d848a1c4c3c0868706d20e4432b96830cf220ba138c02b0bfd032e15885630812182c065410583b60802065d329020901f612283910e261e0432b96830d0e19641cf839d065e0cb418b825306da0da4031829d0c2609c43a786fb05622dc422080cb00fa04163968aa880fb1c4c3c08687048a0e4403e40cb80c6094c196832f048a0e441ce839f0e261e0414e86590e9e1bec1b4836d16e2110434382710cae5a0c32e82c50196200414481db053d032e031824506d20db4129832d065e0e441ce839f0e261e0432b9683053a1d3c32c86fb16e21104343865b0c665b8406b80cb265a0f942bc9559090a5a5408240cb8b46032c06485ba858b1c4c3c086590df6197432d865709d60a240ed82c508ef04842bc44418e9e195c2f1841526265b84467847701ee0f942d1932c853b09141c887130f02195cb41868706d21d6c399829d088220bc2208679848a0e4438987810cae5a0c18b836d06d20d6c416807f0b7320cc566407f86ea0adc559807f15c11106389875b0e6609141c8831706da0da41ad8063088216e45698aa504de2b9a2dcc67915b62b641e385b88cf319e4419ca9f056601fe1e3807e8cf309bc556826f078e2aac2dcc61521bd110638987810d0e09141b6836900c62b3c5808ae315fe1104550407d80fa43b42be86e080fb16f412283910e261e0432b9683065a0db40f78687062e0da41ad8063164a079c41985b917fe356c672807d134116e633c85b8906732ac33c8c8e83cf09141b681e7192920be583837515c5200612283910e261e0432b96830d0e382c41688010afa5c62400cb0706f22ae214ec24507221c4c3c086572d061a1c32e839f073a0cb41b4806307a20f3c20680330bc6080414495ff0b5e0a74400824507221c4c3c086572d061a1c1b48063105a20bc5718373157120be1de857d221920b61228369164a0dd45734801848a0e7c2f187130f021a1c1c880630dc20ef4873429d89d60a723ffcb75170a27fc5ad47f99fe210f474847d3811a136a25cc24506da12e23dacb0f13ae2aea3cccbd517e6275c5f3472d86b6268428c42718e9e09c238fcab715de491454f46e1848a0db40f38ace853b134419a8ac1053a2cca35cc1c102e9194e1ff85548b6f03d4047459d9fc242c42e290ac8a330d6c47b8acd15c25bbc54e44338a7216d428c4271877e527c71e92be84a7164c32984330b6e09c41298735048a0db403187130d720e442ce8b250d7f2c6c216913f0b720dd433cd29b0cf116e66108cab0d020dd42dc46b9886616dc1298b250e6a497c309865304a609141b686b9183a329c1ba89fe8d73094c0318b1f0e6a497c309865304e219e6a4b88b3223628a2329c2531a6e0912219c253151509c6129824506d20d6c031843329a2194c2db859304e2332c68596ef1a21194ea688253172118661bb8b6683bb077412185ff80520b1225fc2372cbd10ce129824506da534464a4253848a0db4a688433097e094c64f85b716e5094e03194d1086609141b684bf193a0da464682530b670d6cb7744bf886609141b6806315b612fc031824506da094ca6884330e6a1c4c89f85ff0b660da41ad8ae12dde2b322ffc3c70b7a13447d18ada886712fc2de94d104a61cd40318713227e10cc2ce85ff094a169c26881e5078e40da2ffc7350b3a10cc12984bf29a2018c0f285a70b7a134457b84a320811676122836d03de5294196925e886712fca68806304a62c040f293c3113221446758432897f09141b484bf0b262baa25fc593048a0db456b825329a209141b6835b00c62bf415a87350e2644fc0f283c700fe0c5c92f85a7294a134419a903685cb0154111808e84b7033c987425384a61cd412283690e262a7c3b582b505ca163c77485571542184c3af83911c16167455983750e52096a172c24515520da454f8063155a094c39a871325c644fc138857d078e129417285a915650b9671e835b0d1a43f4b2f90f90efe08c491992e509a109c613881e684b744fc38683c723723d8486d96bf1121094e122836d0b562d4a122c253048a2a7412287130f0a162c25f82530f0619642bd92910e1e096c55283c705ca2a9c2ff84df2f7a4cf443342e58e6a51c489f81151eda432416882d521560b9481e45ff8e261e142c58245097e1da43b585651802) (ReplayFast.packedGroup 6 0x171c07685af15ca35bc24f88ef26924dea00fc01f0b6219e2066c3731591007e1ba86d9019a0dd400f8ab306da2d3c33f82e306b61ad41b98acb0ed60dc45a789550de60ac437683ad0eba1d7c20b8a5f0ab639345928b310eea1c2439784df22d103361ba801f05c6255433c86f30dda07040e180cd16920a8c5c6875c819b0dd400f82e306da2d3c33c81c103861b841d08ab30cfe0d6c35a8b3b06e62b2c1b886f30dda1dc447188e1114a03345a6875d0ebe184c20b92c905ca5c7c58b40cd912a1c8c3268303162e16d4598401f86ea2acc1ba86d906ea0a945a48675019a06cc35a8b3b0576007c5a7929303c220bc53882f111b907861ba82a516921ad459d801f169e0aec949832b0cea08d433c80cd03820dcc4aa82bd057e1be4158842d084a0f843ba88db22b60d0433a86f90cf20f843ba88e50f4a238c40181b3129e0afc09982f703c2096412f851d0532025405987bb0f6e1f04aa3819b032e23742e48ed9094e58f21f0c57b1dbd0a961ba837315960dc415382a306560e9a151c3750db103361ba86d906e20dd41b98acb0d6a2cec15d86f30dda007c1958b4f074a0a4c15282a3054e2d245598671046a4a4c066882f14e216043ba88e31006229412c88f90d7a0784309868b05ee1d845a1816d16ca4cda066c375003e0aec1b98acb06e20cac1d28ab3252608d45a782a7169219c415182930cf21ad459d8955057a0afc37c86f70de60ac437684250e2605dc7268b250eea1c2447188e1100621a412c81e105ee049426a81332a5e4f5c3b0808b03622cc406682750a720f848cb4713846a111c370c70916491b7619583a88db32d342f98b248d7f5d3417195d88d6b166433cc60b0cf20dd454c46798c1618cc1b886498de65e52319c3731501182e15d8a848bff15fc57345ef92320d844a645b986c208d433f86dd0675133e61f84cd099e232406b82ab075916ce11a86d88a33456c88d82b706ea204226bc68d0971130e33f8cb2897308d41b0965e88ff4e2c8f9447782a6144c2a9444180a22ed21ecc3b3107218541ec442f886e0fe407484a910c2217c41e9263232a5672170c1d503d50b1608783ff29ca33d44b8429f843600ec0ab943a853b199432f849484e311e4af387c907b1094e02b840b26d1091622b964483cf03f420695be83bb0574a29407f82325a3203ec1072a0d01ee28981072501018e0b8856280831c4c031824506d2094c03d91750e6201043af925f263e079c1c2836d00fe0dc403e82712466184c398835b0e2618fc35381dd0f0219b43438a83056a10c419d8aa116fe20c2138c0890b2e158a03ec07d00f60104398931f24be1c4c3af917504a609141b6836900c609c40ee407d8e2609141b4836d03ce0dc403d87310f0219b403e41dd8e621c4c3bf85cf0ac628c42b6856f0df607743354271808201ec39881e7070a091403f925f0c2645d41ad86a716ce30ec4189231255e2eaa0f3c04100f61cc498f87130ebe45d412980632d06195cb8d85cf22be158c04481712f4501fe122836906da2b34020807b0e62497c309824522ea0da41ad80630e3d01ee14e807f0082094c122836906b609c403d829f00f60a74122836904a6010403f81e704e20ad43b584df0e4e5e1493788ee80f709141b48253008201fc0f3829d00f609c4388871315662cc433a84df058a2d0c399875f24be4c7c21885630c260dc40b889e705260eb2162c2b50ed61cacb588c04853f5bbc553427195ea2a7c574978511e24a5c138407b853a079c03f8253048a0da41ad829f15ea2a7c57482b30e4e137c3b487130e22459c448807a853f1c4c2c781e7053a1c4403f804104a61dac15a829f15662a9c55084df0e4e0b14555873324be184cbb142c58e4e137c8b388912f590a7e14e82b50ed61c4c2c781e70e22094c14f8b0716620f1c26f9131264e224214fc23500fe19d414e876b0e26163c0f382530d1a0a7c57d81e527862244453841b161616bc546429f8e4e01fc346824506b659741ba94aa853b018c122836906da146213fc53d09ae5e12138d3b3180a184c2f78aec83cf01fc5928245154a0da42d98ae68177157c52f880a80ff09141b4806315de09141b6806304a60d6c03f8cab198a2fd465b823509be4ed479f407f80c6094c595806316921cbc031824506b601041b4836d26e601fc26f871106ea5c544768c4b0e5e1c4426f83750c921dac389873324be184c05d916725c622448dc8c1081770dd4389843080ff1c4c6108d4b2cba48d48ad88f500fe351c399842e80ff0dd48f6404184a609141ad8063062e0e4403f804103ce02ec13888f6817701fc031824506b60c5c020839103ce30846a5965d06ea48d447a80bb189509c63888b49155a2cac11a84df1e7d079e8ba923d167a275c562404180fe09141c8831704a60d6c0f38271008209fc8ba923d1556275c54d427f954e0ad43888ab306ea2f4a020c27103ce01fc020857b048a0e4418b825306da0da41ad871317de09fc5fc83750b164b8c5f884b90a7a130a13fd175247a1e6212dc6b104b509c603f81e7048a094c1b6836906b6018c138827f0a320c5c15b89e31342185435a8ca3168509fe33a87130e6609fc56a8b3106ea10c213fc70d09be1cbc15b82350ed63cfc8b3842f15c109c603f81e7048a0e4418b825306da0d6c8ba9683247a)) (q (ReplayFast.packedGroup 6 0x39c0749088913301041b7482d905a22625edd15f24992d5e5ab8fa897b305540a78f2897af104c2324bd3887610dc7474bc79f4e41bc18590ac976b5704a4784949227244c9094bab81be039473d4973a39a0eb22e3c9730b8e2be44ec8afc974744ac1d64b99813a0d2c0c54989866a39824b9c335221918be31781bf131225ca5cbcfe11ef60c2c7e74b95952a2a2c2f98a8497231adc87c4b8f88ca1a1c236842107992e2e35b8f209137226c8474b858dd21bdc37a885a96ff52dc6c7482d81d620b25bec42514fd2dde7d58f8b0d6e3e9a44dd04d0bf2421a436c89b10d92dd67cf8f89060e3e4244fcff91f7a3e9c78d889f029e2dce0878097157e06d25b8d4171d992d9e1c182ae80e303ec0384b5b952e2a1c21a8a8e894f129c5ad4b639d5e3b3c35b8ec896bb229c8874b5996b23d325adc5970ac12d667ba86b71edd2d5e0a78ecd124a3c7a59fc0ab05da1d7259ec21724252c1e886908d0d6e444a57fc4ff086e2be257bd08d1e9a13fc84244a78b2e16b42534ac599b2423a561c41309b52afe90a817a95771acc2f292bb24e12ae60208590894f16c402084a694e303d403842d995022a1454b82d9150529ae38392fe94bf46147eb4a59a6aa1142529c1352b1e00a48c089f2867f2a145458a97067e29fa528d661141529062328a39805a0f3250bc5c32dd5283e8be810505f9282e32c866508cd27ce32c866508dd27b64f682fa8bfb53640be85fc8483090401a49ed98a60bda4b3c5ef120d22a64548967093a2e8a419c04b106526263178989037d0af615e82fc93cf021c0418566894f2a245458a8d151e107c54b44a18942129c5d149e382e60cc24ebca8515060d7c54b49d395ae2ce41af8aea939b2d2c578835f15b922fea79829c914f1acc4e643bd914e22fa19ac6b3066a0ef42518af6939b187c59f49af846a545a4d0cf8d21220c3c827499998820d7c603499796ee2e2c1ae8b5c802b005459b499382aa484a4c4c3fd07ee43c247ec8fd1e5a3cbc1678f3092f326244bc8f5d05a6409a4c6c1672ae126264bc82d1059e3cf24c2c671299225fa4c1c1552a7d25fe38588d092f3406c7a982d52129258ea9a8225266a1bea48ec1eb266a2472455c8ab12c525ce88083f121ed20ce0278832917f22fc79181511e5d259e4548b94915703ac4554963915603bc0738e909227244c109821b20892586184830f20a5257e30f8bc692af19749744935812e202a317c0ed036e1fbc3f887af12d218ba44dc0eb113521b6436889a914f0554453486d81de21b2492c093233e03043f6829529e124762f486fa922f084c10d90109227407c10a90b2921b129c908490380aa087c04748fd93e60b441698fc691f355c47d848d9a85a236482848f7834214e2006c6230019237611c81e891b30af417f489f81da227a464c3f912cd22fe0ab8155029a3dda2dbc0510b6d22ee7d88eaf12c6421245bc055011d22d69078324915b22b488783f7220522b620083f3220d22ae45580e501da3ab2455ce8d01d23f4a44cc8991dc2037474648a9894a128c5c748a782b6053c79240f180a203c4047489f81be3c6a44dd3e9252a3bea44cc0e501be39d2447c5c32111220633886ff1ae50e361c684da90df4b6438393ee90db0384772486b80ae1014047485fa21e170c88948398c3e185461c483380923b6a416c0e101ce39c2408c04b142d202e64280c29003013c92447c9812e05ea3dac19f23ed1dde3e687768f331a14b80477f91420a9c2d1474f82aa468cac4472d809600ec3cf87d70ac6143c45c4723807e4caa38fc1712b791c4e01595c28dc30c9c48646d987f20ecc4b346bf8cb2199423546b988f2579c3e489ce8d6b03a43cf87af0f821eecad8849b01650ba605582e90df51a9e82b820b20ed1a5e0e991a68cf30b4416a9016818306d493680c08c932d9420b93368c1709e42ffc21f03f917f69bf8034802b2d1425284a31a01003e87a84fb001e00544b345c78b8e17f476684371d8917f621c843b21f9171e87c8ec9087a44322c7ceff08f2421a28fc3f9001910964ab92e714150f8605b8b48860717cc58440bb857602ec579830328722bba181c2bb06062bac1f08af101762bcca498ae325ea2b9a181c2bb195a0aec1818aef07c22bc405d8af3003e1bb42c78ae32e422b9a1f0c2bb017601045794303857602eca1c8af281770aec05d8c1315d502ee15d801f01762bd444688ed0f422a7c33f946d15cd081623f8aec817702ec1c2860a8177192455b82bb003e0af405d86a715da08149bb40bb8de61e5a00fc2bb0cf2007c05d8ab706f207862d88af481770aec00f80bb15e207843818ae683c3007c15d81e10d6a2baa0f0c01f05760c0c57480bb15e21c8c0f08aef0de6150c8b88af52f0a23bc6828871112a17f4309874715da0c2428f9336860716ac33c42f1827e1ae205dc2bb003e0784577804115e619c48ba8af50d1a0cac48c867906e21bcc376875d271e184c20b80bb15d60bc414986bb116a1a5c57342f1a2ea2bd4394804115e60e9c1ad870729ad078615d801f123219e41b886f30dda4a8457a8379156e0a9c0f08af106561d74152cc750759078600f82bb0cf21bcc1b892a115ea50e45798379156e1afc57581e10b562ba2151cae5153e35bc406939883c317fc37f85430e52244c48b93450b92) (q (ReplayFast.packedGroup 6 0x2d4ad289dd087e0dba05ac6b30b8e001c2f2863b0082164435980072cc2105c51893812856023c1de9633016a1afa1dec5c7000e5984359942b0bca51049c084171462023c2d58e490a561bd437b857b0246128435f8a2b117e0ef2250c41728561bbc92d8c131709110e2528c5c813b41ac133826b1df1001e003809d02e2593402083d684e30fcc13843bd80b221b41de82070452088c2218bc7172e128490943d78b5614ec1eb45a1966e02a4683409d800e0274629434b962e2c4c05b8ae485330ecc1f883da83170fcc909409d8b560272090c0e518f9027604e8ab90b8d0276359809d000e105c2ad81210c7e062c2e3853b0b1a217a0c5d1eb096e0b92090c09d0d6602d62d39442813b001c3a98c41000e1cd43a980b503160274090418b816a51742d38a8f1512128c44f40b5800e169c0c5842d0eb2143c05a418b8e6a3182090c12103160d2ca3840b5877a22ac5478a8909463fe47b78ec9016a3e9a003c6b30532001c62342998b560a6203ec07d0fae1fac8ff42998b8e168414c81670a5e16443be8ca08533001c2d082992b3602f22d0c5ab0b8e14ec2c683d78b4e217a14cc5c7000e566c72488ab0ae2320205acc8923fd001e359855b000e02d461885b5250d02d62e38ab90a56001c05a8b630b5630e205ac0070a4e22b45bb85a10e6a320c5ac850f17be02d4844858f210e3bfc14bc8b907ae1f7205acbdf000e149c456873519062d645bb814d00961684216803b0a1e1cb435b910f220e11e405a87af052e0a64b1d97048d6f2f7c2e3873519062d640a6803b0d6e0864881943b0f7656e42b887948e5b2e2c78d45a18ab603cc2d581ca800f14ac00344e5809e01bc42483b30c2a0f6a003c5c70e6a320c2ac86b30a1e001c52f8f7b24b62ae422985a100963a5479a8fff1fae3fd40a688b90432039c8a1400789ca171c3598ab908a6156492d87351906156c28780071722053c0258f4d1d5e423c84288b901ca0ff43ee8c15048e1cb41639013041e2f66180904c9723156439a8c830ab6143c075814f085a1acc92d8b91191a3b3a5c8c0eb029e1acc92d842d08a62e446468e8497230864075814f11721cb43eb83fd0fd6467c762400799062f647448f8b01ca1acc7d58219000e1fc48cf400780721f1c4008fa5000e134424384732b623b72003c7bd007210b422980b31f42001caf744e58e6a320c5ac803b16ee053c025850f11721f743eb84e52112423c07684010f3e091c107821b2026413483b82eb060113965bb850f0b8e1cd46418b5911721f5c3f587dd0076053c0758c9316ee012c5c8910f1572118487f95ed042e084485b904905d613925c8c2190d6e2004908910307fa2e4423095c09927053c8cf8b62991b06d4644c7eb0fda1f5c9319591027532160a781b499072cfc9ed4c8194be143c3ca8b7718fb053c0878d9b027525ce087950692bf0ac405d801f0679217e5458a97151e2a243848d128b8f1acc42f895f24e24e0471e83bf1416368490e85a72836171a4afc85f0b5625cc2f286b312be5d625adc5271cb1217e42f8b5b18a71accb624c3981f23922609c48b1825217e5ad85ab2b3639246298c7d16b6149c52f8c39029605b45ac803b1b2a22b442f4c3994be566c2b5963307de30e45ac4c7d8a56314c5ad959b0b5639242938b6300722c1c52f88ab1b2a170c447910f1f4e22b410c959898a72d6c3598c478b4e4aaa607c4e122892e3e5c7846496b72d6c63e87530ab616acb9b4b5b988e31f43ac83ad008225cc2ad87350b56143cb0281cb01f203cc26a8b5b085a314c766908d181e3c7a63ec973008216ac63e4c539ee622e47d44c47872a01044b987350b56138463e875328d2519c1a28c81188e0484bc58c52990345145ad4c7d98922c1a63cca95153202dc542451f81d2147a62fc3f318bd21be33b886e88ef0fd423b42a98d4a0aa2284c6750a1100761cd801c98d30534a2d4beb81f22faa5ccc11f1731245e10b891698cf05a4720499f881a267a632c6f109a9011e209804698c305b47ef46918d2a1a4242bc0e510ad317e0748e1a926703bc4994c5d9a62127468c49738b4e25ca62bc347075925ce2ac86b3182651146188c5690eb21d41a391b312e5315e29585ab0082314e6248b5698972b9c575857f15e5312654b8a8f0afe2a2a623c6fb02422e62484d013182a242483b4c418ab65cda61fc523228930e601d81551b2a217e58385c3111e217c88180eb043230e25abc82d16ad06a60d483ac9873013c9094c35955e02dc54f4c31882630a608084d898432cdc19091de8c9f3b347b98f1f1f52193c45c4c1f833e0eb25abcffd16ae423260bd0811f160c2483b4c159f16302c7a64bc38c0a2f0a609c0f7249930463eb87eb23cd303e3ec87dd24c61f1cb82829513852e4687f8b91210924e604b893898130c241838f84980f31dc6518c58980b170c6634c03882e1d342b34c01a16a3ea418490ec97ff03a49df4b7196e23c7a5c7c40f171e5bda502ca0517fe0dcc67d4bff940a32225fed3bb12a92fee99b964b23325232496c61f1a391fe63fc892c97a7195c32e82888ff32f4c3fc4bf5952e2a1453f912d15310d361a6838e97e71174ac24bf18d1a1ca435ed4770d7907be4f681ee97df00ac8c04bebaa12515a5f4c32b075d2f9607180ef1dfd2f8607280b297bf) (ReplayFast.packedGroup 6 0xa2c2d78c7889772764454428b898212ec1454345868a20e42dc89f7176d16e633e88ef11da364444a91370f421e4489a85b9191d1e4660d8c2314ba2fb21a2c9a50f2235643b488ef068a4fe467c854d856e230a1a2c34511860adc6738c630a9a2bb24fbc72913ed0a2e06b8a2b0ec507ee0fd828a94571b2c1d749f78f1a487c34c869b18dd26964d28d78938f0d8461a496f86c20d8c5664965a3c216ea4b1ceb713863c2a392caf30e4a2d2a3c8c79127821c9c6ae495f9cda39a42e08de892bb061451149598a7a434a49ac57d0a922e4a1a4c3491a7a150c29e8d4e907320e486b486d90da46f2484cb8d0eb5237e26584c5011d22fe045966a915b444c87e85ed208d22ae4ec8b231153160457c489f8432484244cd0eb0b823fba43ac6cb0ec521b68858ffb0b7e3fe242fc0df1269216e07e96b2802718dc0094849896e233a41cd0d50b823fa2411c0b71711202638a8b4c8f2b1e542bf85811a151e56691857d1a911d9633386f7175e47623a9cc8b06e633f215cc6a3096a0ae441543e1968a0f845774725816e2d3a190c32116751c5637e8b248483358c23f8c7e8247048c11f824106b11bf62f98af48d2738f421e84371b0d1a2632f8659241a1b32069c0f701a518e6352977a8c4319fc11a844689cb05b4aaa44e1882e104c36a44bf881e2f5a1ebce3d07fa0fc472b43458e0a1c0c657402580820092066c3c71a2d009627280250dd2156c39a83450eba18e406685ab0a560f5c48084e687af0d9c9ed865f0dea199c37b86590dd216442b8835907261b4c220845b1202216a066c4e50e6a009437483450eba18e44e3865f0cce19642ad85590b5616a414180cd0da611041459287071e0eb21a2c7592ae50ae6b0a8494854b48d4b07402589ca00942ad8559144e16ac48040d997ee0cec11a8b50819b289c153891912de2564261895c804b16a402084e5004a03342c880d9004a03342ad87530eb201042c887350b5651c4b9b8345075a581460040d98daa5b8c27088750af1033601284e5054a1b54b7182b909ca0a949ee86890daa132cb5e80cd01b2156c39a85590af616ac943835b07ae1bf43ab8773075a236c1b88d2c87af1d744b280d6854b00943a9875909ca184c06680d90d0a1cd41ad84230b5651c41a283ad1c924dbc1df886e81b316ac0208bb0819b139401280d90daa5b8c15c84e501b21b5424b80cd06b614ec2bd85ab0f2a2a3a06cc0250ea613941b394a50eb218e406687090d0a4b0441596bd0e6a13542ad835b0a1e1c545c682a509965cdc36992070c42080c16596ab077200b4a3380d9068a027448442b990ea303a066c5ab00822a5a012d6bd0e6a139426a835b004a2264055832b0eba18b406682b907ae3074671949d0e0e27da1ebc73501561d74309853b07ae2c7433b8aa50d2616cc00f88de87af169c1eb42b98082343c6128ce7046a19ec1ba94050b4e34aa066c0250e6a139444c96f701560cac3ae861300821644b5e835b019a0ae4a4e84bf0e1230dc4fb8c0c85731cd4055832b0eba0b1c26a80410e7e4ff44ec8af71ee642d446d821702ae0c948ad88230f9a1cd426a8f73058e0064b6b8fa912be1494a3340cd80822ce439a80ab06561d743168613008203343b283750b4e1cd4055832b0eba18b430980410e4a0ae440447258d4a1cd4055832b0eba18b4020872527e22e723b2c7690eca20e45f18c6b046a5eec2d38c709073169c11b837710721da4bdd8809901234ca41cc5ab173912fe61b8cce819b334c2d382b919bd0096272855b0e6a1a14066889901560cac3ae8025240e132c4938b8c804b1cd427296bd019a2264055832b0eba184c34292c10ab615641ad80250da61a2441c84bf180e2f7241ccaed08fe31623d1cae7157a130c55246c18cee34ba012c63909961b045c695a1004a090c8c640cd89ca1cd444c80ab06561d7406687090d0a4b0441596bd0ab60d6c38a8b8d09961b4c90386610d121cb41b8801f075a519c1dc936e8e5b1da43d18aa915d62ccc5868ac10cfe08d4394872c8f474ff469688da8f2b49e49fe4715924224dc34c86770e291df615b837717ee48d447a872912351c962ad8b8d0b5625ba066c4e50e6a01041b780ab06561d7434292c110565af43b4855b06b625345588b1515e62d045c682350cf61c94265920715920334396c1f50f465972152c37d05491886330936f075a0d14a38452380565e1a272c0070b562a4a221c7292cba48d447a891a887f1c24bd044318cf610c21ebccd714d6332a05ac6992f75005634082352809004eb158b8c800f001c009935b0d660e741d08d612eb2188471e803f0d66143c6fe8e351bd25d6410a815b1afe13945ad40138b4e0f5c2948013000e1acc0209171087d004e1eb80130a4e02d400386b3008210fcb62919d002a44ac61f96ae802b1accb62853b171e2d74359801516da110a009c3d70a521df426a80070742148c05a839d06da258c2c685ab2d5e004a35bd2db04e9004e4548ec91cc63fe47b790ad0026410231fd5f3282a270a2e3c05114e1110e2218c5d0946340a250c3091eb110fe1da836b0ad50ef6055836e816b1acc00384130b4e1ec2003c00707ae1acc05a92710826171c92d85e50bd201041b681ed1cde4fec41c40b58d66001c37485e50c7628c420b93812856023c37786f70082)))) (q (q (ReplayFast.packedGroup 6 0x25c73d448389061b2436296148c1f12d4a7446038e8a00b4aee415982061b2c301412982b204a22e6c1092bf65b5a2dcc0b9005645aa2bbc56f0b5e554433543458d8a0d12260c0dd02ff24e4a6a93ea818f031c2f485e7243a05fc547895f018d045619594ad17d1031e08a80c7037b01046ca40c7822a13040638a2309d22bac5938b3b1672316c58d40c7822a031c0d28a8e818f130408a857712ba069c0d084e921a63f9c7ca8f0b2182057406f81bd0fd61fbc3e0887b12ea43342758261018e258c239969522565a6c99889572d5a0a322a4d4a30ec513062a481151446135c2a481152e5645143788423144630847268685098221cc01b938f09d631b41e88b390e5a2c6a2a4c54912ba15de08a8a8e89af2ce459d8aa915d6135c59a4549822a15240d385af0aee2cec5938aa915d62c3456b8375142515de19086dd166d152608a8bc11c9a2ea43848aa9177a2baa274cb3928322aa2120c2411ad912de8a08c2087a32ce456b8363155109066b38d630c2a09021e7c3d1079e0234ab244b18a7a2cb2237c46f16410d3e081834e88f7086ca1d446f8a862c62222c0fd069d10fe00f82fa884f037c1d2c2d12f4d0d3e5f99644868b1b2442d433f8a260a5a0c3c377230504560c38115068a21b421385790dd61e1208ac11510d9077e5798adf06ba2ac20a4caef168e0d845564115830e0d14511811502920cac39283e1101220e44268445101a5e6a0a4c4270af21bc437c86eb05f6567c045808313d6136421684730b5e12242458331069d04560c38345084e15e437886eb092e288c08a8149062e077c21f833f0eb620e4309846f0d01077e41c95290b722734222871d11de22545cf884d1645052621385790de21bac24b8a2303be1d843098415029258343d883a506e20e0421f833f138a1a0426e8b4f130a2b8221fc5b915de2c7c5a3843f1691052621385790de21bac51181df0ec2184c24b85af15260cfc0a483a506e2137454c41498b5e15e42748a6f029205d2198d60b2301077e41c83af075254a42dc89cd05260dc4a3e418783be01040c3834510da4e74a59833083bf077c436446f88f60d320efc1872d36077c4ae807f08de0cac8c792fd0b7611cc25888ab2222193c29e8a8a896312dc25880d688df061c1a2969b03be257403f857525fa16ec2e68549137e4df439e82cb099611bc1cb8577101e2df22bbc329090a23642bb88490c1d15262dd847325fa5a6c198842d069f31245b841df868a125c0c381770a920cac31981a707560a4c23781df069d18ce41c952917ea11ee23d84c88a9320e4a948497186a1c941b0960115e2312c38485488aef22ac5ab8576899718cc3c8446f913243b21dad76515dd061e4368187068a109c1da83a509965a6c2d784d10f621a1c206846e89970ed40c383a505260d1424b87a30aca132c54947a3808231e2222d75f2f0a2cb21dac345030e11141bd939d076a0eba222c345030e069c02083e10cde20241c7969b0f6a0dc424b92fd0b9a16ec239848509ba111430988a704ee183a222c26107c22024337966709ba23cc30988a70f4a17dc5fd860f233211120c3c18710d91e4655b8379153111ee23d8acd06c62bca264c375153d061e0c383a8869f2bbc1ba8b48830f069c0c3433f8ce219d4558418786e20d140bb83af020646242ba85cd030e0dec19f434d969e256c55941df9072132ca9441878206109c1da82af071e0d34112821f0312061c1a78a4b03be00d422a84c88d032edc26e85b8884f108c21384d08b9b12242dd45b995b62d1c1af8aee8aef1e5458f8b471692306458044dd932a599a265c66f17e112ee06f880a89570a5463b433193d65b743e98330876b0ed4a244445888a20b441984ab0976100c26e8fd11ef2132c77144dd8b82057448944cb9fca054c65e44bb9066173478490cb212e41e475a83f7122e056c49288128957265ca378822868b21b41a2895d095612d42dd44ab868a25742dd828b2e962a5c25d88fb22210d2611d837b247d0d16436834908461a1426584c509564514260834501ae584a260c6a504790d161a484ab2e960d1426083a906e21c944048c350f4619fc2bf87090e524e821a2d74b096a451437884dd0dd604541a28839176e15dc340857f109915de5648af3165e2c545588a0915bd0d1626584b508465d2c8c093552c1648b434f83ab06e20d12255c349098a132c25a85bb0956069c06b83a8895712d42dd81a723c20ea42608177092e5d2c25544c186520c9c46f44ab8e4a20243c8857f0b710d2626085bb23c2130445f85772e960d24b228875027212aa43acbe9065621d2255c8ab09561a04454d38f0de64502340c681164a2edc4ac8b308d031e8c41c8f731f8244447fe8ecd021214f4072940b06c62b52255cb4f15922bcc5978b15160a2ac43b4930706ee08dcb7c8681083644921a4c4c1092e5d2c45588a909560d24559929321a512ae3d187090a922c0c59684ab162515de26089650aed22a65a78b2f162a2c8c2558b048aef130445f974b0aee16ec0d38183075222a419583ab0d9648b451388d5081a254425d88ac92a32d3c5648af315622b7c3be847b2cdd22a624b974b0e4a20243d184bb0e1215245818951158d1e4633e85b90a922734563915115e1152638e85492d0d16e669c8abd15a62b9c1af87fc8983) (q (ReplayFast.packedGroup 6 0x19642358e391be22b3c0f28aa08c8f37740ae8e3e801f16f400792dd0cbe19642f289c50c8e44ac369807b2625271639f85bd1c7a32fc734495b92b637b41088dee92b3371c4ac415f82be38c46f249b9809e01246cc49a59c7a0fe41fd8e5a934313d493e4997aa7654aa007ce3d1cd20fec39f8e3d1cd239846d9800f1b15265671e83bf1bbd12ae71e83bf2972389c2558e4a92a325441b7407b9e2e0fbc39f8e3d077e39a4a5c8e591b6601ec6e64985804a158a4bcce650eb9259611492ba88671bbc37a84328d73144c35c496389d2390a4b0c32b29b5257632c86e901060bb43c1415f82be05746ed495b9bda38524accde502a636d24abc04d009636e24a8c39106b124a632f86590da64e048c049258422082c6f5491b966e02a4a7a49178bf22932442c65f0cb206441d091fb26d6221231cc65f0cb218e4367491380f201dc5d248fd91fa376c0a88db491fb053c0ad8dbc91f74e3417e48eb8cbe196436783ad0c73581c36942bda85a0af40fe45a38b4618e2247c48f0d46122cb0a86d291b3439c2e290ea91ab1b0cbcc48bf89161342456c2ab11bd20365ba83091019229e0a8815b1ef51afe01781328487235415e82428d4f1afc35348a189164b7a443d6051cd922165d286ce910304048c448238612208a2dfd0d721aa16fc8684875881a134a439c45b09a1216e1f883fb1ca5212650c836e9073122461441eb805607aa30cc561018d0cc607e83312c8912ae25586191701001e00384a68bfb03e48fe41818bfa060401a48338e3a52a43a3482d841e2002411d0a5101b0c3c82b47b18f6226847c9830b20b1202e1688f708f6b1ed484447d396fe376204ec09d210241341368efe8f6b421c77f90850d723ec231ac65d2559048e31a81228f63268418483071f051dce30294b4810704e409b80832b9d1d4e4b08c091f1d18d627585cb110a1d4c502911b0dfe18d23a9c887110a1e8488d87730c6b18d43a991f318c51b2633286c88f4750b48d591c28ab3156c2ac808e8cf319e479c82cf1e9d1e4611091ac858b1714162478587fe181a3b0c40709b11d3607d8a588e9705cc2b147458e56499213fc4a304fd1cf62a18a5c88c718dc23147058e0a2972255cd4b0956309a1f4c03307d11c7e397892888db131c342846c8e27588c3b142398d565b920fdc23903f518d61ba875283f307e431a96a68d530594a30462189be1dac15a871127e5135e38e93cc8987023c513863088a3137cbb5401d8b6200721e8c1850de100760de801c86431aa4b53401d803a1c5c1e8401d95d62aa459c8b3b003a130c560401d89ae0f4400e83810642114459b43d196722b5c310871f07a21c4a396c6f30ebd1c7e59c8ad713a61c4e55485af0cfe2cec593870b0e4e291c5864621830a05dc59c8ad70e162bac4e982b50c422aa2378c37d06d20d4c3769218870f0e1c11d979e8007038c00193ea8dbf187c9d94661819e1b7c31c44b7854e1d2c46381f10c262f4c450446398ea3242228d397054e1a941958763075a066cbbc44458c3a2202050c0bd2302111422884630d0a0284233401d803a15821e8c37d19de0f4200ec5b10082007429d8b1b096e16bc33044b796722c6c3848b3b164e1c9c4988b350d1a19c4bc294d711da0d6c2d787a117b65b345df8afd0af629448a2895d0df2319425b89d28a9b0df467741878e5e153200ec01d030a2baa00ec71316762c9c3938931034e05dc00e82b7030e2b048af82a70de11c4e59a818516762c9c3938b1b16761a340208b390ce21c2427494d68de30eb427080d6830f246c89c81868dbb48d44738a1a8cc32c9c59d8727161a4bac4778871236e0f4c62883d51665192621195528adf03ecb2043bd8826158a00ec561003a070c1d185b1077a138449880d6877b05c40e1801d065a0cac1d1804107320e7c3ab87590ea2018c6ba8339033606441de835506a617f4334856e877b104c4e990c5077a13ac55d8b070c920a1c082933a803b067400e465b8cb61984366466d8de61d722b7c6f9223d090637586f10eb90076120801c82473e7c852830b20d100762b081230322065c02085b100c6218c38f8409082e15bc00e875d0dda02aca5e89d309d6431200ec041074e070c0cd81970de652f4275866d0d6613a4861801d1e0e42f485c90bb1f26086c0a880e3007e11e4475466d855e0e9a2b7c0412dd213a4862856da1320c247cb4123824609062098062824715841d0819b0246168c43181c30482481c1438a7d2b0a1aac3898200877b35a46aa8d671a82316c678424182461cf42b083a10336168c020859108461c7cb9f41238ac206442d7873d0ada15bc12085b1032e19b41de872d0eba018c6ba86ed223e048a1dec6dd077a1cb620b8062877b0ef43ae466d8dba0e8437987330e9a1cb436a8063223e048c26b42418e7a15ec2d883a106b64f6ca2b892300c615848af8029082e1b5459f804106ce1c6c3998591230213ac2b785af08d619b43a289c50482355c6a28d6d11a633ca120d1c711da1e843ba82408e8b35546b38cf111a6350239ec3a10dba018c19c841709c22c1c59a472d94b629245318a1f004e26e236ec0410ac11b2632d866108465aca35fc20d042e4132260c09701c6130449c849b2ae91a0671e83bf0d7d193e53685788c6723f42e2897883ab07549f64615812a) (ReplayFast.packedGroup 6 0x19643c48149110e002a0f9c4f51cd1075e27a88108293002c1d1807b0dde1ba43ad800b174e18dc32f86650dea17942cb8edf243a1654b0184e7185e0e64bbc84aa80f7002c1d181d70dde1ba43ad800b174e18dc04380710cb21e0c33386f7073247f4195835114c201ec34089c5029216bc4c4407b8dde002c19586e90eb624a401494af0e0201ea0ebc5d3001501c600581f302e2009403885e1077901c637786e903ae01c43ae422d8dde08b20ebc1f30016197c32c841712ee1b4c9c081d7049b002c0b886650dea52242eb800a83af0094005817103ad08b60cd8197170907ce70c800a815b288c71e4071873e002e03885db071a1bdc0f9800b00ea008c09a85db2a6a0e3400580712735002e2ed86ef0dd20e343ae8e650016105c6b080710f2a08b4a9a80ad049a05b4513424d9c7a0efc5058da9049a39b4b148da315fe378a116c6f703e74d6c17c40ad8bb61bbc374838d0eba08b47328d610cb2002c71e83bf0cca17942f39535015a4e9423589e50ab25e340f9912b0c8d02b605687958bb61bbc374838d0eba002c20b8d610abe289a304ce431b660b546fe45db80e20e341d745c78dde197c32c85e50dd21b4c4b2875c871b002c05cc7590171093671e8ca7078e3262066d2710bb502e650c828a815b1ba432c80710f061642038c00b1c7a0efc37786650cb2093406680b902da01c450593a51cca2cfc5294071819a5abc005824d1c7a0efc37786590dd201c405684131cca040c1c695730eb902b606686ef0dd2491c2f2800b049a033405c96af02da105c9178e6d0d26247c5134071801602e40b680cd0dde1ba40388e65008e2cfc5b5407181721bbc37486090bca179c00580252f1a1eac12680b902da1bbc37480cd0aba171c03885bd0ff256943338665015a2ee403281f326b61d6447e8d270f291eae71e83f107f239423cace3d007e0d1e4b081be81730334126800b0dde1ba405c8a511cca491a05cc24d019a002c01286ef0cb21ba4b8d80b91aea1e543ae8173008e0d1a3cac24d01721964b8d80cd1cca0d1e50d96af1cda2764111c69315f102e6126800b019a15742af8223144e02e2111c9eb1c7902e671e85e5245e39b473783471b6501c62ae855f0dde1ba403880210171033600580cd0826088c01286ef0dd21e543a5875c8f2b002c066841304460094a3a800b004a088c1268d750eb21964b8d86f71b2e139c368c2fd06dd033632c865f0f561b441268e3d077e282c111971b24e239b43ca80cd1a811eae111800b004a197c32c84170da628c42b14625946e4872304ce0b0eb9088e126800b0446569490e422380161754111434789fe5152111c24d0cb25c6c00585e50bce0094bc68e3d077e197c37b86d31416176c9388abb0eb2088c11489dd1c120eb4323834706dd176e71e8b1f078e2c02126c00b004a1bbc37485db02da382c1268608804b155c01246098ac6105c3ae45db8dde1ba4304862512f218241d68041001618942ed87f5004a15c420985db1c7a0efc6eb915f0b221eaca4895b28feb1bbc374875d001600942f288632575189630486ef0dd218943ae40cd819a38f2312c00b0c12105c40987f50c4a38f41df86650cb244ac235891d008238f41df86650cb244acb9f491d9ac2002c71e855f13d6289a409c65f0cb217949ad82290da64aea3fac609001618942f285e7049a0094bc681f30c8d1eae37785631aea059c5c247778cce1bdc395c36f07260d62323ce3d1bd239846fe8db31ba638d410987772ad9189600584170cbe19643698a31049a2612304c00b0eb20bac145ce3d077e369a126c5cf0017002ca0941f393721fd470441e3841a082c70a400f95b2182456f400b83e605ac6df921d03e605ac0078f192442384402695210dde1ba43ad8e651c4e24940f18625049a179498986b3109219643c186670dee0d5c71e803f12ce0cac005828b22c203dcb27895910b6484c3e988128c4b010417686670dee2542274c32b13a5093671e803f1c7e37443238d831be2385c70283fb049a013431241e3aa5a00a4195930c801f07ccb5b800f0e5653ac0f186670dee0d5c32c86e90f0638f41df86650cb211ac57e84e91c71078ea758e3d077e199432c872b08d626940f99521001e0bb44da8ad715fa24bc03289591bea078c3d5472b83e6003ca7586670dee2574705835712c50bae37786f50dd2089c175891c878b39ac2e08e6683e707cc007895f0e5507ce2b881f3078a257a424cd7f1bb2039c6be43c58082003c4fb8da50cce1bdc2c8842d065e0cac4248357078a259c96e953d119d212633386f707220d6442443c59c7a377471f8dab1ba2360c27d95e883e7265c0078e3d007e179458d892f166626541e28d7f065648840df8a6115ae07cc0f18dea944713d427f8dae943f06b4a454a1b9c7a5cbc58d4a198bd24ffa504cd7f1bc603bc6ec4a07835a53324fbd4eb001e1cae71e83bf29722c6a007c00f28251a4671e8a07078e28ca007c00f065e125c37786590bca1ba43ad8f190c26399411793132586131c53d89371c5624ac490891f0e560f5420d869093d7249c1e3891e90b7216c71e47f99c7a0efc6f18d7d0ff2378462f8d8e801f1ba4377800f0ebd1eae71e803f0f5606fc9318de31b9e575c6be49cda8d6537a4b0cdfd04123842007c961001d271671e83bf0cca))) (q (ReplayFast.packedGroup 6 0xefc50589f301fa310a010c0210172008c00585e51236014c2be806500c1008e05c80230042002c2b0959b26f2020c6f380a91cbe169c92940a9801638f421b85c30b41020e00594a080cb1794a81406180162c82029cdc100162c0a011c0470042002c2f2802312be246a011c023008e00840058de7078a3652011c0470042002c71e83bf0bca179c31d8023085a282c26287991cca581c5aa83e712be057c0f18b37015234fc6948e590766261c1ea8d7f023a3792011c047004236844af972b01710086030822d0baa002c489805700a616f471e8e2b00ca131c0f986911c5a0f1c0118021001628ec30b8a4280cb0934005891300ae01540298e3d0dde197c0418dfb00ca515430f84f527ce26f2032c3d700ca38f401f8e671b96075c72b424d9c56002c489805700aa014c02385e51cd6383472a8dc9122d08b603080471c7a0efc50580b9045a0934a918692849b002c2f28a110c2e28320f9c05700a6002c4898e2b0d2238b402a85e5142228340f9853f27cd08b60288057053a011c71e83bf1416002c4898e5f1b3a10dca008a0280c3011c6d080608247002c116975880c3048c2ea8060845b002c2f2892d13c2346a091c061045a02e40238e3d077e282c005921d0b26279c091941b1cde1a4c6e0422d8016018432f86590bca58e412641f38016179468441499c7a02e40f9800b05d502e60238e6c80c3011c030814901721bdc2f4921d2d6e509ca7e808903d20be205cc0470bc612f42c98a79017105261768149008e08b4b5b921c80c3011c2f1800b0bca01847058149045a133490e942729fa022417a8641051508b6023800b0bca18ec73694ff0245052602386650cb2179c31296c282475ebc5a54061808e178c53c82ed097a164c05c404780c201d403c800b008e15ac0308e2b0016244c02b80530bca24ac4a289370c2e38b2041ce2b0016244c02b80530bca293c53389e11c5901c6081807080c3048c030935b051501c62098a7280df0d6436840618246011c00586670dee19642f286e90c2658e431d8e651bf2021c0a48783045a0e6c1d191fb13b6503c1538351086616bc141935b05f20d2c0388083138a01bc165806129cd08b6091800b1cca58e402394eb001636520a4c12300163994b1c8047074253ac6ca4123845a048c0a4804700161794374863b243217a4160800b0bca18ec377865f0cce1bdc32c86d31be636941448395110a4a841ac82ff05050a2600585e50c7623aca1c837106d2184c3778289050641545418a7f13fe2a12144c8490016179431d863902be197c32c86d314f2216c5aa8e090bd20b044ad8e3d007e0da461a92131ba9048e116812302920a84023800b0bca0a2431d41e383c6380410b8e02851305a4005865f0cb21b4c31c95f5250d048e11682a1008e0e54005835b036615ec377865f0cce1bdc32c85e50c7622141ac86d30c721e5c24b8b5502020a244ed812285972bb4555836116810a86150822d0016179431d8639075d0a8602381490542002c32f8659045a1b4c31c91db1be648a45aa8a7912b6057c04280891c12216c4758da510920b2c1b3800b0dde0d1c141905517290d1e00582ffa7f630d2165ce3d007e0dbc09a876506f60b2c01480d124261f4a150c00b0bca18ec1164149829208b6005865f0cb21b3ca7141498016052420b8ba5008e4de20a4c6590cbe0a8402386590ae2002c32f85e50c761b4c9148a791b4a0524116936a85431b3c17641499092002c2f2863b132e197c32c86d3245208a41038b550d6638f401f885b1c12389c9fd82a0808f174402340b99c7a0efc2f294b92a4a3962023c0470292002cb1c80b88293197c0238659289e0522176c00b1c7a0efca5c82eba8aa5d62126c6d30c75011e2c580468293002c2f2863b29c5011e2e985710cce011c37b8357001603362cb859918f102e6005865f0cb25312038c6f705fe002c6d48acd15a617cc56e406f8d02002c5818a050925011e023807100de0e740af935b134a2734693895700ca16f471e803f068e37a2037c6670dee01bc176958712a101c62b8868100e2002c32f86590bca1b4c31d80cc808f002c32f8667008e382c0378c8701f658cc693808b01121a2402f8393052101be005865f0cb21794369863b24fd011e02385710cce1bdc037935b073a0bf43954071a6b61bdc1ce82fd0eed01be2168997134a16f40058e3d077e197c32c85e50da618ec9388b4529fe0bac9108dfb00de01347038e0e80df002c2f2865f0cb21b4c31d9271141238f401f806f10ca12bc73040478016197c32c85e52d5e1b4c2cb85990c760a0c938800b168a17945e28bcb13de2eb2005c1490016011c01194570dee01c48a080b88293002c02380550cbe199c1d092d7072a4d4448540b991d24e6a03dc4371cc101c602380750046002c1cf832b14c2244409a8608808f01ec00581490bc205c494380b900e21bbc37480472be90526a0980b9801601ec08080b90826035a05cc00b02de01ec08088cf25b901ee03d800b0dde1ba405c838d00f6052405c86ef0cbe1964374875d0da64e04126414980f6002c37786e9017205241c6c9770eb90526038807b0016177405c81710dde197c37b86590bca1ba43ae85c70da60e9c30982f927024c0c9ed81cb187a36a41c28ad9156a11fc141407b8dd21bbc3af807b00e2) (q (ReplayFast.packedGroup 6 0x103c45c872f103a572c2b38751211e07c4107958b1002421a19ec0ed01be42242208efe84b307b40b982c7231e3d3418b81b321020eac12c835b11721cbc187830d284a413419e80db01da28842099088867b423c7a68155211a38a40da87ed0fe21f34a17810d0e222bdc372840f10360b6c44b83cd076e421a12ec1a1151509667a68155211a1f5c3f58c0521124bf4a318efe83db49d40d381b309ce096429182c703da48ac53f4259a4ea0dc483b81770366139c1d781a706b6056c5418a8506da0adc19e8a7f152e20c433f8235088e200c37f825d04b2467c10988b48bcb0ff484745d1885a10e4a5190848b135174757455f87fe0fcc1fc908b210e421424885272661157607680e501be422475794f71dfd155e24585d1081a034a263c3fb07ea421484383b72839119e0a781551f164e347a643e7a8ba3bfa0f5c1eb0bb242220f5c08b011216f40b18f8b02e2422c0b48f4d02de052c07c8eff17ca0ffc0f590870b1e0cfa0f5d08b1e9a07ac27b9713211a1184a0841eb87fe2f9401d90771f160164169901303d61f443ea921110fe0c7c32941eb98d20b1c0f5918085a7041ca1a82d32e050ef60a681070e3204ac10387d5143a21ac43f908f210a189c93e43b98d96178a0e3c5830ef103eeb5283e6802716642c48685098e03ec69a855d0bc603e423381c7002503ee2ae8467098e1a142ab855f084634d42c483b900264e542bc83bd01f62e642f2456f8e620364950455d8b1226aa236cb4f165e2c540138b4088cf119c3bd966d098e196c2c4846d00ea01dc03c856e88cf59b426385890bc6157432d846d0d0a119c1e6802d25d918963bd83af054e0aac15686248c9710eca87462189ee153a0bcc097020e1fac3f687c10fae1f8c3e69547117205e400c942f0e5e188231dd17d03a646b4b724639866e2722024c0930092039401c80a9037d183e13580528b8f1ac435591a881b318ec2cb85a90c1e16cc1cb8393070a0e0c1bf839b06e2171c431915f01b22d9a2e3c0410b8e1d8c9c9861313ae44643ff40d980820adc14982ad055618e44eb80d9106248d440188e7189228045af8e3316f1191e77c830b1db918ce319880a8c770e141bf8b948c731cc4055939313da1d740b68b8c8c4b28f402385c7147d183e1c2837f15090a3e242828e8bd3087c2f444cf899e5aba2d9c385120112d61d483af06e24b1a1ecc3692e950ae625a83d90d0a108ca5f82b90782169c8ac435d86ba1ff2240c73509010de61bc87292e451466b2985190c95033606689fb0b66166454545b38e1a15943b487490082180422a860f165a2b7458184df0566459c44885b28c1f15943a483690c1e2bec1e3858b2e9624ec595460fae1a14fc381831d0b161594912837106f617d434d8832819b03340208601013e2bc454f858b13f65cb4566948107c103360208333019918260208b948c03482c02085b1172917d63008acb156e17d454d83610c1117d63008acb156e17d43008acb156e526c02097a11591182656480410be918062d88a808beb02dc56345f38b5600722f4d42d1351179e33f877088ab1ca4598872116990936055873506564e3c3ae855b1719077e12681de8893115422482f48bcb1b54ae583ae8bb70854815401586ba00522e3c713075d0a7614e8ae2808f162c02345b39c3a2aba181c30315c916865968b190be62ba22bbcb31162e20145a142e38e6a02ac3af82e30901139e62b83ae89ab27e443c400b80162352267c00b0e99133600586a88143002c05044838016120a262c00b0aed0ba600582e8868b002c1a2434f80160d3a15cc00b057104c60058130897b002c46543bb80160eea255c00b18c1034e00580d2893b002c63244958016243a249c00b09a9123e00596a28903002ca38447f80165cda219c00b2319029e00580a687b7002caa243d98016586a1ebc00b137d09d6005827487ab002cacf42e780160b9a1e5c00b2bc10f16005922c877b002ca33438d801650da1a3c00b1fa90bfe00589ac85eb002c33542ed80161bea175c6712d3d011e2c480468447088c59042dd87660f6a150c41b12fa1274425885309010a7605b8b0285170dd4300428380161a8c32e866905050a2632e86630d99057e09b81390062057a141c48f0929057e04583ca822b0d9c4e040478b2e164c0af8ba10af616642b88595152e011c54581152d9a2a1a08ac8db223635bc5444047952a011c5458115151a137c39387090ed22a141ba82b7264504565858ae518b60d6c1af811515a1011e0238a8b150e2a0c52a8a7e849b25bc6198a9e830353640c0404780160d9c0989459008d08b600580f50d6d088e05b8ae683f70dd457841f996f60c745e841f38e121bfc590415f8b32057a0f1c68d0d322c420ebc6ed0e59057e2ca8a8715162a5c54991d51511052630786d482471dec267411d8bb220e2060c6ab03f502e635581f8815b00fc6fb40a980921ad2006c3f90019020e1f9873680f71c3c2fa406582ba23fa030c76705b9014e06f80c0808f2f340f640238cfe16ca010c3fd07b1002e02380b9001600846d096048017002c01080471c7a0efc50585e1098e0522005c0b9004238f432f86590046178400586cd00f6048a011c04701720084332921d2c0657242ec80ad0445002e00585e50c7600842f084170d11008601080471c7a) (ReplayFast.packedGroup 6 0x3b49f583e680ff0db4004c0031f1600244e68f4c80d3105417240098a76004484680031f1616f427b800902ca01a47eb85e30aba131caa7956b0212063a034c0031f1600240b28011211a16f42ec819721120ffc0348fb104aa5582034c5d92112000c7c581970012004484684f700fe04642cd818c80130044846806927ca3ec40978008831b30bc5f2412f800600347c5411980063e2c8f2850f031a058c08c8011211a16f42ec95f90b364224617858f249e10b421d81ec801301a483b8011211a13dc01d853b00063e2c2de8fd70bc657342ae84c7025e00240db81bf0fde0c8c666406980063e2c2de87cd0fda01a47eb855d036d01a683b81dd1d5e004484684f70b7a1f5443f9631211e1f440018f8b02c603e40348263082a29dc1728207209a0134aa4908508ae5922131c0031f16058c008908d0b7a1f5443f908907fe065c31082558a1e051a034d07703ba3abc0018f8b0022423427b85bd0faa21fc41b87cb0fc601a4310850f23ca3ec40848011211a16f42c2842d279e1f2477f41dd8022423427b85bd0faa21fcb1887cd0fda20dc3e887bd03ba095407285d91fad09568478415002242340018f8b0b7a06dc7eb8a77001a08a47d890130b0a54dc2c3843d04aa21ba0eec7d510fe1f443de853b002242340018f8b0b7a42242f183ff0876058c310896b031f143c47c411384362002008c5d3008d003608c818d26c5000e001804703b9000e2e985d92112000c5f28bdf0b11000e2de85d9002242342eb908b031e3d340068113210a42241ff81691f62000c843859304c62bec1a38eaf0072025462f80b31dfe1eec3df805101e621ecb1e886508ee081c2578629242e423a1a3c44f2c05098e216843b17d63aba001c5bd0bb2004484685d72116063c7a6800d022642148448405076e422c1ff8fb10b7a164cae0955907ca10b477f84730005044e84483ff1f62043c27a9514801b42241ff81531f62143c289908704c63abc5ef8095087602cc3db87bf0f82219408984a9095e421423984f5119200341d8967f211d098e28990871f6203e4aed8eff17ca098c21684370145098e28990870a2a143c1ff815302d2012c00184732662421427a81eb143a423c2f6901304c6086c83b82ef1a19098e02581530bda00fc1ff963d24a221843a08991095d07ae046820707ca0ec4391418fa11a0e440088fb1211a053408785d9211216f409587cb0fa21f043de85d721160ffcaaf850f0a26421c0899085086e25ac75780f92bb62f940f583bc822755349988eff17ca11cc9f540a3ab824212008c0112cc63d32008c5d3211a176484480111dfe0eac0a68107068d00461d585d9211216f40c7945d137630bc0518eaf08e6044c5ef8f4d029a041c008908707e6098c21d84a92dda04aa008d45d185e12340089085080a17642e984692b810eaeb318f4d0ba642341c8c4f706db175c8454011877e598c00897130bba2bda008d6631e9a041c0a685d9211216f41b6801128ba3abc21782638ba64232008c5d92112598c7a6814d020e0db413183f90b7a3bfc5f284a910c2217441e87c107920044061436d88e630bc77f85d3211a0d1e16b85011d5d0b5ea1195f684c710b421c81edab923aba0eecfd703da17540ee908b05ae42120f6c3470bc5077601f8fd7029e012c84685bd0baa422c27a83fb04c63bfc06f95ad036e07740df8f4d0fda1fbc289820703da21ec8438eaf24fa015c20380fd23360c7c83b42638baa422c7eb92fd1f62098c2c443479fae0b340bb8fd7029e42342ea9089180a1fac3f185bd1f62192c75789391dfe16542cc9406867b4f3c77f432781560f5216bc40d05ae3abc22b810d269a523c2bc42d784c60b360868fb084c742340ae85c101ca06dc3f681ed210a1f343f587d727ca3d344e68f8b021e4a14ab7850f210e0976242933083db0fec27a95a8821b42340f6810d03720974447943f25fa3e2c77f80df04c6463c7a681072b8d098e846825d111e06e420985bd03da05cc0558263034e420400f83470ac5098e0dc908d04ba50fc7c5814f111e4bf477f841303da05cc48080df211a223c1939499036a023c54b87ed01fa160493195f31d5d09760f6825d03da04340dc82d7059a098c7c58a8f08ce423400c87cd0fda30142ea9088859b119c541817321020db4ac38f4d059a33847c58019061e1f3482687ed04420cf40db42d7837204340f6859905ad0db60d983aa859b02ac28782cc85af2b5c00e80ab0a1e5adc7a682cd98163e2c13185250a5e420400f82ec84bb5adc7a641b984ba06e47c5908d211617040ae810d03da06cc0d381a51dfe037c0db87ed0f9a00647a69587075509760dc8f8b211a422c2e0815d021a07b40d98901151e178c97e8eff01be06dc3f687f124c61f3400c8f4d02d6561c40790132ac6423c46780fd1d5e10946bd41b9821a07b40dc80ab034212f20dcc1a1150504360f6908d058e463c7a6810d2116170427b81b90fda1f34a17825d1f150436086825981ca037c1f38eae821b043428781ed058e463c7a68155007606cc0da87eb0fe21f5c45c8f8b04c614b41d59087004a0964103822f1002423a12cc9e303d904360f68173058e463c7a6815500760c5c8468e2919c23e2c12c8371072241ec16b82cd05aa404c113833d036a1fac3f687f10fae1f34a17810d15ee))))) (q (q (q (ReplayFast.packedGroup 6 0x21140cd8eff012e012c00083ef082a10342039085210e00fc1d982dd002e17dc44d81cd040101fe0048f8b03220674840819b000205c404480a3020201fa051c1910336022400080a300ae142a051c19b21122f940048f8b032206748408eff0006421c3da81dd07e60a5c7a6830909c641da044c413081e10243da407f916e07b2024c1d32b29010e826828704da26da000c001015a3ec2000c00100fe3f5a000c08900920004042808d000602f422d845d211a010c2e0908b090a4624293863107d5010e0448049017a115c842803f01463bfc06f80590086056c0008207000600740df850f07f64a14845852d1f1502f600080bd2112000c2e2908b0a4e218a05ec0030be5028ea2e8089809210b40218eaf01123f5c0ad87b90c8902260448043001206640cf40899d5e025401c8049085a0004021820700b23bfc06e80a31fae00247c5815101121ebc3dd80b2811300247c58089010a023405e90890802051c84740bd817a447484240bd82961792051ceff00b23abc024842d0002010c1038085011a000c0ad94172a1e215c239849f21121d8434286310b560faa024c00100860214046800303163bfc03f8049090a134a024cfd702b6081c0429089014602f47eb80491d5d01fe03f804281470fe4051418b80860c5c0c58fd70012066460b418b8002000c2439089279e3abc10381ab1f16157caf24001808600047eb807f80123e2c184819d21010006843804f0086081c0ad80011d5e00e4072807f0316422203fc08d00ee021404482070086421c03f80ad1f62000475781a91dfe000cb0f41a981ca00e40ad800303ee422426981a908e6574c84741f787e601220d4c04f0006134c26d8473171a4fac3e287af13ea0fc484595552109000600080031b4a16ac844801d0b8a08ba000d08d0086056c0568fb100fe421c0278207011a000c2d791a52112223c1f980ed064606fc3f587e3000102b605681a70086067e18b8c16815b00240218317033e49d47eb407fa10e010c18b80ad00fe00240d48c1f1f6106a60048fd70086056c846842d062e081c0d481f70b82223cac1908a83ef00247eb950f036e3abc3f587c103ee421412290892bce098e0d58efe83ef013c01f83f1037d06a60048fd701be06a477f407f815a421c0fb8043062e3e2c0a8807f1f62098c77f81af0759098e7c590e91f16000c2878513045f218c84541f783ee06447d841f7815a42340bb80032c0a1a1c3c086eb228902b6843804f0086081c0568eaf007207dc7eb80091f160544117908917be0fcc3cf81910f823ec4af38eff06120664840422f808607dc7eb80091f1605440568eaf0072421c229908503223ec4087822f01ba066c77f422f87e2013c103800324221f74ab7813b2116143c43141f7815a3abc01c842d210e013c02182070112056c07281f72112114c84283f110ae3ec4a1389931e9907de843804f07e6215c0358fb10f8207dcad881a51dfd07de0d2858e815b10b48438043062e116c2309089210a07dc7eb815b01da02b42c781af0356305a0fbd087008600247c5815103ba02b40cd8be483bb066c2c740ad809e0fe401f82070f3e210c4c38089011a000caf896a1015a5ea2021c2070112021404690771442089c11781dd1fae010c0a48263059a421c0fb833d08c22b1219ed08901da404c01e904d009a000c846888f037e05740aa908b1e9a138c56241f7a11208bc0a4822720260214046808914424134103808528363ec40fb80ed007a01343cf87c12bce0cf2191cc0521190b3683b822f008605241139013007a021404680891442413402681dd1fae098c84480ed040e484c0a7815d02aa3e2c84595ab1e99098e83b822f0086089c1228ac48293423c001840107fa0fdc8449085210e079ca2383b70291010e83b81dd1fae089c809803d010a02340448a21209a0134117908f1d5e010c13181ad034e06bc7c58fb11dfe0b34200840307fa0fdc844908b210a421c293825c859b03941038085011a000c3cf95e510ae1f04844842d2b6211cc26942639fae07de0a7815504c63e2a021c1dd1fae3abc1139013007a02140468089144241340e7822f040e42040218eff03ee06ac7c54263aa5e3d3212ac1a51f6107de8408085011a022451081ed861e4132021c0e5209a0134847809304da55fc3e287fb03ee0c3c2fb889b1f16010c845815d2e9d07760048f8b010a02340448a21209a0c3c8bf418f8916034a0c6c3092101052e0048f8b01120234080814785ca0c2c826400980060024844810113bd050e2d58862825f36948464119804a15aa004c00313be125c0b18003010e03cc07c81c300123bfc7579417151e2a242168439094a421454986a317690026239858f2bf214d46a6400380060024845815d025e3f5a001c00900063e2c0978fd702b6055483b8f4d02220464004812f1fae000c7c581551e9a04440a58144825f07142c980090296000c0a38f8a823314bc29282e680ff04347eb4009802201fc7eb82cd0012422c2ea801100fe3f5c004908b211a000c7c585bd211203b43258c050a563abc3f587f10f82211c08c8473025e06b40d590811dfe163caa395af266209841368033210a413421b89e907f21dcc2578623211d04be23981670286501c01895af0b1d0466008807f1fae42348448c050fd61f042de864b1d5e) (ReplayFast.packedGroup 6 0x2faa05ec15b01d630b2056c21704361aea054c8d91fdd022601282e280870ae42dd4021803a2a3a00bc163032a4e340a082bf05f5002600e8c6680070bbc1804001802e3f5c0048001011241ea000c35b0006000400b8fd7015a3d346338eaf29f203cc77f80930042422c0b4928721120ffc01c80091f16054c5478b7d015202f417790770d4e086c0e9908f00861f0c93185d12be502f600b8fd700060004a7c80f31dfe05a4943908918ce3abc0048f8b2e2213047d840ad802e3f5c00180010042422c0048f8b015a41ec05e8a8f16fa03c416382d120ee45fc1878bd881e304945418c0b1152150c54a40bd815a000400b8fd700064dac01080091f1603e42fe9077074e0c2c8268bef017a07f43b1837b070631e205ec001002e3f5c00185fd20ee02b483d82d1024a02f417b8a82817b000400b8fd7000617f483b80091f160084056830b209a0e9c4b6942d0a1a0dec1c1875f18f102b600b8fd7001202261cf8395182d010e049957b1386421c13087728043000400b8fd7000647ec0b8856b004200949ec4021802e3f5c0048f8b02e2000400181cb01f2008483b8b7d0616466482640218006000400b8fd702e200247c581cb23f617f48bf8399073e03cc83d8b7d0ad60c3c1958041209a1e8c4eb4017802e02b47d8401782ee005c845800108ce000c02180bd02e604347c5810f004215842b595552a3a143c2099085210e022409d90890766501c3ee8473108a56da010c0bd021a3e2c087804b002e422c0b9804304b2000423380030eb2423c0a480210e96143c09d87dd048e404c11380f121d23bfa010c043017a005c8458759211e104c20784e1081242248429087000251745498eff0b1e579c01087c4821b005c8458001028e05ea05ec017211600040868f8b271a05ec7a680bd004a4dc2086d07704b2005c845800108ce012c08683ef081e105c842908f007e5d0a086c25920ee0c2402180172116000c24a8f4d017a0d6ca2e8eff02f2479a05ed07704b20e9483d4043802e422c00080031d5e02f40b6938d1f16010c83b812f021a158a097c01721160fbc209841721121b8c84740438002005c84580bd271a3e2c0878eaf08ce000c0c6808d07de104c20b84090086422484795072bca0854107850f2026413431d8560817b04bc757825902ee005c845800108ce062c7c580bd031a104c84491a11175063600b908b000604343a540bda0ee3d34757800108ce096401c818b1f1602f40979085234256e41e1957d00961f3c3d7831918a9062e7a6812f002e422c0d980010006059c0bd814720ee062c2b18025075d062e12c8177002e422c209841708124224847908711760a7c3dd417b802e422c0019790828f059c3ab847e825f3abc00b908b04b2000423391a12b7210b4b7b410d821e0004233850f008604ea060c4e5004a248a021c7d70fd6467a00bc0170002000c54785c50b8204bc84440178002000c75780171f62025454785c50b82422484680bd0a7a010c9c687e71f1502f60008a8a808714ecb8984532dfd005e29d8571037100060218eff04aa010c77f80bd2112005c7eb81471d5e039408692630002422c0608f8b029e000c0878645085a121c8438d9b2add02f60a3810d24c6000484580c11f16010c77f80171fae000c05e8fb111760b1428785132a9a421a086c0c11f16005c7eb87d90316043445c89731e9a5adc7d8410d821a42040608f8b061e41340bd87ed0002422c00b8fd7029e010c77f80030a26421c248951f05020a140c6908901da17140db418d871a121a0c5c10d0182305a0bdc0171fae3abc07287ed018232147c54001802e3f5c000908901823e2c0a7817b0fda03b40da417b8fca03047c580431dfe06947d8810f028e3abc0a5c09502f5051e02183e6800303047c580431dfe0004220817320ee0634086c043035e3bfa03fd26300fd0306131804380863ec405ec0171fae02b62b8810c8087005c7eb80431f16053c06f8b72808754bc02140a38f9a01fe3f691e68087005c7eb8f4d01be479c7a68109012e2afa00bc19b033a3bfc8408017209a0a1c13685f4802f005c28780091f1606447d8810f033a066c77f804b0002015402180a30066073406081d304b6404c1f6803d210e144c845807f0a15028e02a80010a16010c130801700123e2c0c88fb103363bfc0ce804b00020fbc051908b0a26421c203840b080a4224847908517ca00fcaa387c52c6e58f483b82150f22404c46e828c8147066c00081911f623bfc209840f08124224842908707665744138407f812e104c2079089210a579c1d993048087010c845817100aa066c77f81911f62000410185f70386142c5b28413081e421c8449085076609c2021c1911f62066c77f809700123e2c0ce908100861fa41849077073e18e483d4043802e143c0048f8b0a26421c03f908f03360004051840721122f9402140a380aa142a03fc40b0ee618141f4401783223ec40cd8eff012e00247c5810f033a420403f908b01021f743e3801721122f94af3957f2a8e030c843904d04c211cc5e181911f6200247c5810f00fe422c04087dd0f8e066c77f801721122f940ce9081012e55fc826954704c2423c021d563285a404a00bc19d2102066c77f85ab002e01540214017802e0004285401780123e2c0c88fb1021e01fc84580810fba)) (q (ReplayFast.packedGroup 6 0x1642150c0b5058a10b435982a11646165c26881bd13b24432150c597058a10b435984d1054210d458d42a18b06443205ac601013301043b6810d0d1e19cc1588b4d019a06f4590857d19d602d41e3884b109e2144150911b111622f404c8793194a454c0b1854b0c1d0ac615880cd8b260332158c76d037a043497a864d164a2e0c459410d821a2c5415c873f05620d2c1588b170e3a0b143398aa305b217d49be948115a10b6614a8056856304343008b14821b1db4162842d0d660b6428782b10b2e129c2688b0d0b0216440868b0885630b6458b82b12f090b6658582cd8b560142162c42d02920cd20e2c1c500a10ae60208b12856323b43d096cd161106f60de8b38852f133c2448872852303b450b4125824a19fc5594125964a137c3b685bd1c9a1bfc2a187210ede238443488950a0e1d1c092831705222b8408a86fc85231db42de8e4d0a861bfc3b788e10e42364a0c0c5a103022cbc574829106c22a9a148cae905222cc48ba85f5046e06045978297165619dc38392d506e20ae459382b7056234ba15cc2911662169402842b18afe2c6214bc5a103022cbc33882911662129c57482970bea4e4c40c8ad4852f45d4598429185222cbc5748707177a2a9a0c0c601052d05f60be818084630df402841d1a3ea23c456a8231165e07442fa8ad50082262c5964231a3ea23b43d09135154d0746452823103a22beca4b80410c3e2cb2118c8a500a22ca45538231051b16bc58542318cea4b2430e828c83a31a1c34686ab0846163417a81d1046208ec0bb88c515d10a5e5988291a9ce0a360208b2c850b058c58b41c780822b720ddc0411011022ea978493027204dc29c808b262d04be6ca812f08dd067e10a8982816b1da405a41498b32014203dc2ad03d901ce0b380c480a301d454b8061153201cc46d911b00a229fc03a8a9700e6236c0308a9922b6295c542937d15060d8c470881711c64a5c0f29131144a2a2a03ac061153205242fa869b00f601d45418041152a1c743c688ef112a0c745cf8a8a8293182453f8075150601041b4837b152a4c2c376948124322a4a03dc58b0082018454c8a950e3a01ec54986830f0e0d6c1ec8a8514fe01d454181e51516018454c87fd0bea313cb6394a529464a8c543407b952a018454c8075150629fc36f889122365d7a03aca7f00c22a64a1c804115262a5463c937d0bea132c14a947c80e701cc549867700c22a64545946d151e004403a8a9513de5b345488a870d3e1a144d5848f198101d633b8a8b28da2a3c03a835b0b26004c5468a870b060f1c03d8a8306560a1203dc06115321c9c26f86770e0e1da403d82b30ae501d69fe81c7151e004c54340738e0e018454c8769177e4b641ad8075152a2a2cbcd8a8f0b2616545468a8909be1c9cbc288f111de23b491888c32f660ac4548873302922a141af8a83065601cc9c7414986b6018454c8769033e0f5cbb58a8280eb018454c81bb1515018603a8061152616a45468a8b0c022a5c20f85ad1511018603085a91519018603080758b2e2a3a030c50f0d422a2c3008a970b7a15fc29e872f00c24edcb419175150a0dc406c88d30cee0d6c16c8be927b24e4a030ca8b0c022a5c2bf85bd152a15845ca91110b2229fc03a80611505001e0038148850b001c312424d800e09320c0c007030101c600380708503001c4564271800e1862131c0070ab1096e003846284b3001c2614255800e193a11ec0071211031e00380c6845f001c46f4123800e048a101c0070ef507de0038c74818b001c06241f5800e233a0f6c0071719077600386d683a3001c11e41b9800e29ea0d4c00714dd06960038a68833f001c5324195800e485a0c6c0071479062e0038a3482f7001c4584179800e28ba06bc007144d023e003919a806b001c01a4079800e023a03bc00701ad01d61b380750d421a1436786d3082a01dc1bf923d05e6105415d82f90452190203bc0070e6229941eb407581b24f14a6c89b280e7124c17d40578d1a1af202ad05d004f0c2c84c4007800e2534013860100822ff2013c901030a001c4a68041128a0da42b2807500e601dc03c854d0de24804a77893d131617d2003c90100ae001c0c28918800f001c4aa8027127a1a3402a4057800e2554013893d0d1a19c403a807300ee01e439480570a9a53bc483870b18f5015e02b85991261015e48c800712aa009c49e8a2911da1e84bcd892680ab12e448340279202166448085ab126216bc490800712aa015449b921f11da44dc47888591256009c31e890b123e0e1c4838a5712310156003895500ae0154b2a8c510d3e18443098bfd128a252437986ff125607444669717223601468f985f4800f16cc6af8937000e24f402885f503ea4b54b0b85971256251403a805500f224c42b4854320e101463508d5f00a201dc1538383261d001e00389451abe24dc345876d00aa01440bc890b07061abc1438291120e0a4c11d85ef088905e600389451abe24dc30e80770d6601e4321805503ea41ca003c6b31abe24dc039805500f205e449891750bea07d40038919276e1ab449084d9094641ba003cd5f126e45d42fa81f502f201d4039805506e620848348911070a03649c981cb000e2fa20bcc5a51201058e3478342829302ac53a82ec828f08d41b086dd067504be67a84b0821b14f488440f188c2) (q (ReplayFast.packedGroup 6 0x1b62022cfe900ca013c02c90d52232019c6708a071f6e431402d815d1e1e025c307907b0456040c022805304c209b4b1f905c80cf01440d683a880b301640d5890480b350fc7db80651fd23c3c04b8059219e04fc7af815500ce281c862860f20f601c4868847910bd019e02c90cf287e3edc7878167022243140d6805080b3059c02785bd00ca10242b1404f80ca3fa41bf804f219e01646708fb700ce03d4787810902aa0bea084c1b70fd61f0408440679fd2019402c8ce11f6e281c862837f21aa05740db87eb0f82016c787809710aa13c4abf826120f6417411593252eed016e0d5805080b3013c86780651fd20dfc84c815b02b2435414c8059092206acaa68603280e5a2c864970721a23ae4033805b0a3d016602790cf02b2435414c8fe900ca0dfc02c94df00cd05667f4909902b6013c867806506fe50fc7db81b70fd61f0407a8f0f02134fac2398d5281eb10240d59559006249da027c15921320424a1f8fb7027e3d7c7f481550076059c027837f29ba06dc96787eb0fde1f0414f958321b2434420b822907e6579c03c8b3d1e1e03d483d4159821250fc7db813f1ebe3fa40aa803b02ce01941bf81b70fd61fc43e095832b96434486c95e712d220b410c8f0f040e417483d85b704f258fa09fc06529bd044604b8fe92132056c42f80530c1e11e4136907b21a20a8482e410980ca537c86a83f51fd20574027806506fe3d7c0338ce11f6e06dc3f687cd27ca02f60a090d680cf019c057d09904260592033d0d51ebe00ec7f4815d037d01967f4837f0a1e14ac29a90d5219e057402783f502223d7c01d8065213204fc0848eb9015e02f4ab4907b21ae05640cf80670c0d067e0cf970682cb0d0c81541599ebe43541fa842d02b25c1c229845f089a434462f8f0f04ea0eea0acc15d09aa153a057d0d507ea013c7f4815d0b7a44642e090d7015e08b40ac8f0f085a114caf990c92e0e1eec41e82ec815f3fa486a85c121ae446484c8f5f02ba00040578217131e155c97e87d12e0e50847db4159a1323d7c01d90d502b24364b9a821b19765bfcb83410980ca42640888f5f007614ac86a8535219e0fd40278fe902ba143c1bf81650b7a44642e094f721ae3c3c22d962d1f6e042459e907b02b24364b9a963725021f14b8393eb08e6079a0b2cf5f21aa0fd47f4815d0a1e55a486b81652e0e11840cfc549033d04fe03281111ebe00ec7f4837f027e0db20cfc0471b290596aaf81090ae23eda032c1111ebe14ac86a8535219e0fd47f4850f06fe01947db85712ad6435a032c16500ca12f417381111ebe14ac86a8535219e0fd40278fe902ba143c1bf95610212435caaf970708c2011c05588251b2a21f43aa90d9079e091c815416580ca12f405582e702ca04447af852b21aa14d486783f5009e3fa41bf91190b8203f486b81f508b658b486c8fb70212067c0008219274e4c64b838031133d067e0b280fd03ea43647af82c50b725c1c0cf902a80cb0b9c0888f5f0a56435429a90cf07ea3fa40ae850f06fe06840d681ab0b6a167cab58fb7218a3c3c03290d7012e446422d88730c1e0d1483d42e782ca04447af852b21aa14d486783f5009e3fa40ae850f06fe01440d081ad0356167c7db90c51e1e185403281090c1e446483d82c503525c1c86c89830c4e4a020a0c0470379044629b85311fd20dfc08882e905ce0502174c03d20560ba48b0437f81da039406f90d11d7253dc787414182c204440a0836da13214ac86a8535219e0fd40278fe902ba143c2cf8065167a446483d81a92426086c86c42fba9be3d7a14cc3ff05f6507486840af9e1e3fa484c8093015e00040ad80eb036a014c3f6826104d2498c82e80b1285a1092073c04b21b24324289815301ce41ec29d83f700720a6442188770aa25cd4313879f01ca0e8c7f4429981ce41ec1fb80390532273c2fb85f90c2e186c239905d1976552c06e8f0e81cf0fdc01c80e704321e7c65d88430c2e0a621afc0df068f51747874343a13208348cc905c867b03a406e90d11e1e066c0c7433b86761754868840107e6436486785272b950cee0b985630ad6149c3ac90cf07ee4362133c5d700c50886110905d011a05ec000936b0732431413385f503360a1a19acf5f259e302a10ec227043a0152191c4090bae149c03142f9857e0be217dc3f507f6433c1db90c8841340ac104905c85e72ffca1042ed87660fc41e4411985d617840b88118831708940c542eb8826178403142e38e661cec2b342d9aade513416c40cb8bbe04e42c892870156486406542dd9d4e158a16cc51305310b16115840d0206011215cc5dd1c910ac610f818a8543087c062422d890622fc450848b08b208b20dec5f3151d043605a82a105722d3c1588b4b021a2c8c49a814903790ae608682b9058a35bc47888ed114a1e84b669121154a0d8c42687a916de2b4a162c2b1021a475459042b985420ae45924189831200d215cc2a1016a1acc162842d2de6052426897b885630a8405a810d05622c948ea8b4e856347d402885ab11e61e9447687a10562014405a810d2d9a2cbc803859903790ac63b48051016a043420d868f058a2c8c15c88f110b222942d582b10bea235cb9e42b9a5d616ac58c42b1821a106c34782c511e223b442c88a50f4211f417596cd07a6184c11c9524854302d4150842d0022) (ReplayFast.packedGroup 6 0x3e5c087814a801301147cb810f000a000c86880970012017406e80e11d7241ec01390c908ae4f52013c00321a200140b481a921b21f640228f970062417401f90cf080e05ec013403f8bf20b62018c005000643440808169008a3e5c0258903043e101c86783b305b21e6c2fb81cd03fe09ec139838d2c89002604b80451f2e054c3ee87c70fb2043c002800321a204040b4804b2a8e0984004907b03524364ab1902b044a01e420684072192433c01f83b305b220b43cd85f720ba07340ff4009808a3e5c0a987c7000a000c868810102d2012cabc905d00d2436420182192a9236ec86482451d71000e00380311f6e000c06d800501fe00040798f0f01f23ae401c800921aa0ffc02a8473010e11e486783e50066021402c95472af209840fe905c80b3001400180f91d72001c0188fb701b603fc00080f31e1e00e400490d507fe01542398479219e4cc486486150f86498cadd4055808a3e5c08793eb0f8a1f6cb1e956f0432082c8678011a1b2462c82e4009800a000c043800704cd000e0228007000a000c00485dd27b603d415c856110c60c8c20b8131065618ec0ce87b08013435c0048f0f01c600c47db80970006001c00280451f2e175c49190c900223ae4ace94091271004600180050bae319c24e86c91dbd0026001800502d2066c2eb81ca80070014004811121aa0ffc0228f970096000c0a980f11d7201ac3eb87c10f1e220c07480311f6e0254004810f000e001472280c32bce020423990cf0a224cc402a8d890022016486440f18006001400490d507fe01147cb815300623edc08780070096391407890c9007e5174787809701c61ae44f4879f0f5a433c3ee87c111060204061851100aa36240088059a1b206742518543218a18ac18685eb0a4101560028169008a3e5c205825305ca0152001c00921aa00c47db800502d201147cb820700b23ae407890c90006436450e90cf0d720446787819b1b11000e10d800321310166103800502d2016421684392192057c057819505de176c86c40598012001c0028011000a01147cb81690b7a072c0ce819b218a3c3c02c80cb8612426202cc00507460004135863e8023004400e8d888013002486a83ff1d7203a486b843b092e16fc0188fb72b721efc43284a908e601147cb87bb0fb6043c003956f219e4cc4864846509ea2be2004c4970b7e00c4003800500122faca2b81172f25001e00296631f6e001c864815921aa0fec0228f9702a6143c00280cb0b7a174c86b84f50a9e016443c8eb924c60442065c0cb219e14cc0028169064e04e2065c0451f2e3edc08780072192056486a83fb0a1e00140b483d30dce04dc27a84f919ea435c1ea808112e20b6438d87350e721f7442289cf0d2a032c09f92910b562f3c5e8867729ad04fe2d58b9a819700140b4842d0936032c8684137800e43241d980451f2e043c0ac90d507f6054c28780050102545416c87d90fba1f8441d884510fe09944e78551085a185c239849b21b243440809774800f001400385d7000a001c207816902a903d60b485dd02a900c6b318004800f01147cb90d502a6143c002804b01ea3ae401c8031000e16f42ec90d107fe03a43c2854f015e21e41d19263000204441088fb7101e40aa003c0f51d7243542878005000e04dc71d8fb6826f00140228f9702d2043c04a80810fba1f1c09b9286800f435486883ff000d04de00281690336067478790c501ba270cabf826b20ba41ec07f821f116e21ac20690cf2af64342097d6631f6d00c607a8eb9007201147cb90d502a6143c00281690096598c7db810f025e16f42a380070202103403c833d040e00a63cf87d70101001e0228f97000a598c7db810f007243540a9850f009643440749457006200bc01481171a1a001c39d80810fba484410380af04020bbc104412f808a3e5c00296631f6e043c07a8eb921aa143c04087d90fc2498c43f811112ea44748674111812a17642e990d121ae10ec07480b281eb00140789663181e2faa02cc50f000a05a40228f9729ca3edc0c8805880070854107902b00064172047c25d219100160228f971fd2053c025800521aa03d47db81110b7a016c94281b70a1e144c3f687ef0fe2433c0089263107621ec86b85e304ba101c86483fb09ea26844d39549063e3ae4103909901fa023a088c0f51f6e001486a8fe9008a3e5c08890d7037a44646d28eb90242143c289812f219e590c24284070e660f941ed875f006202ac09b4111a1aa17040de40f5ad6e01440d383a8800b05b47f481110baa173c86890d701ea4324ad284931f6e103c02d85bd008a3e5c942850f0ace1cfc0a7804b18060b8c3a890d9000a02bc14840f582b204442ea90d10b9e435c21b83f9007e0efc7f4805b0b7a05b40228f97029e012c0998493006200bc601813f21b218bc86787f30432083c23c80f482233fa4033816d008a3e5c0a7804b02b2158c491856107de105c86490d9007e17b481581112e8642620acc5290925055616e8492827f1024171978c82230f2ca284109808a3e5cae5918b00a903d6787907b0c16417202dc0ed00b64342075cfe9085a115c5f08eb880cf03941af8eb880cb17e482e405b81ca037c02d8eb91e1e12cc9e7405b81d6039406f907b1d723c3c9e7951f0896117413a40598b263902022c045032e0142027d0c92e0e)))) (q (q (ReplayFast.packedGroup 6 0x43540018f5f008a3e5c02e8107029a00ec02580952a72016c1d88082809f03cc00390d5008a3e5c0018f5f2e764f4ca03802d01223ae4027805900b6017610380af02de01e202dc03b2c7a575202cc261008a3e5c0018f5f029a00ec025841121b224cc83d83a304fa09e441190c480ab001c86a80451f2e144c2de800301ee122c02a819b280e063c75c840d082a5c1c07340558b7a001c86a80031ebe01147cb8fe90b82435c9e8970708a621d2013c0090b7a001c86a80031ebe01147cb8491004e01547f491190b8203dc20384d321ae114cb8393d080ab002424885bd01e6576c0cd897b2e76557475c93d31f6e029402a8407031d0156004800721a216fc02485c705ea117cae04049800e01147cb80031ebe0534864970708720bca013c4910b7a001c86a80451f2e000c7af8107029a143c29e954d219204ac3e887bd107e009c86891192bb6066cb9d8eb9012256ea013c0f7080e577426983b1085a0992004c00721aa01147cb80031ebe041c0a6803b1c8a002400c84fd09da009c86783f500921f3c43d963d0252154c15989fd13360c7c10a92b08093000c7af80451f2e05343f78049036e3fa2024c00721aa000c7af8009003213dc86b85d30379009e00390d500063d7c004801909ee435cb8380451f2e5704216845308c2434475c83ff009201547db80270f762184af984a91e1e11cc6174027800e43540228f9700063d7c0a6803b10f658f4013855280ab041cadc9255010101260018007003243547af84f7017900660228f9700064f447af4009800e43540228f9700063d7c083814d0096143c28990cf001204ac3e880192aee552404790d0803301147cb80031ebe041c0a6800902561f5443f800721aa144c867806d0aaa00640138fe8807f08641d1907a804f0c7c84c83a3007d006600480451f2e000cad68f5e8013001c86a80451f2e144c8678003223a5c1a003c0451f2e000c7af8107029a391400385bd00123fa402d80272a9e06dc3f587ed0fae1f3445c80190a1e137c38882b306324cf484c88152b960b6c10a90d8807f000410582190422417486c80492055009e00380091fd2016c2de80451f2e000c7af814d0076012c0df80270baa4342013c00700123fa402d85bd008a3e5c0018f5f029a0fcc20090cf21b206dc3f587d71172143c0844009838a001e004800721a201147cb80031ebe041c0a6805900aa00fc0b889bb032239047878eb905ae009a02ac009000e43440018f5f1f6e01547f480ed0e9d0156004800721a23edc0228f9700063d7c083814d02561f2c3e087e300a2066c0ce8f0f218a025c02a83731391016601f80590322014202cc0451f2e000c7af8107029a002409587cb0f8200fc0b88261000e43447db80551e1e03cc451405581c6551a01fc009000e43440228f9700063d7c083814d1fd203b40024009800e434429d80451f2e000c7af8009011a0fbc2078409082e432486784ff09e6140c02a88b90a1e145c2b0803f00b206cc0228f971c8a47ec00e819d0b924314bb0888880b33fa486c90c9008a3e5c0018f5f00b2417431d85ed2055016601d804b041e264a02ad0d921a201147cb80031ebe053401d87dd0fae1fac01f88010226086484c907b0746479c7f4403f81d2038c1a38eb88013001c86880451f2e000c7af8107029a00240b880630ad6143c39f813b0fbe1f744148055213200fc185905d0562000410b832480ab01147cb80031ebe053401d804b02f61d6400090d901de100444f403f858e01147cb80031ebe053401d804b21324b3c0c5800101de085c90884010063529486c400980123edc00390d11fd206f42e180278ae2435a004cfe900063d7c00390d101da01147cb8107029a00242878c1102750026003874b008a3e5c7f480031ebe4344076909906164174bd382c706024b3a003c413000e3fa40b881010396050c03c4007800e019c7db80451f2e00246d28eb9012a000c7af814d0242143c8af8561234202cc216859129962b0a004c413000e3edc0228f9700063d7c0a690d700123fa40de805100ce009c84c8309234243140d78f0f012e00c427f857d219205fcadc80eb08e6469475c4031800e3edc0048fe90006019c3a78f5e804f435c0048fe90826001c00181bd00ce3edc7af817300e215ac000875921b2086401380fd1d721d3c0228f9700063d7c0a6804b0afa0cec42b4027843201147cb805100063d7c083814d0076012c510807920ba089c187902b218a073c0d78f0f012e55e413487c50bea50ec3ce80b9219e0ec414740098012104c0b890d70ad644ec624400982e2104c0038fb7008a3e5c0018f5f029a15ac00490c503323c3c874850f05d50026209810100ee01142b64007800e143c0048413020205c403c80451f2e000c10e822106690026003850f00063d7c0228f971fd24f4400480271d7258b422b90d709fe4322013c0451f2e000c03e8f5e8013001c28780451f2e000c7af8107029a04ec3eb87eb1fd2104c00491ff1d7100262d391a4800f104c0228f9700a2069c862874b01950016051812a8007001409780451f2e043c002800321a2001c00482eb000a000c8688101000e05a40228f9721aa55bc86785d9080e590c242888109a61a1412c400980124354002800321a2001c17540098fb2002478787e5004e517475c4027808a) (q (ReplayFast.packedGroup 6 0x15ec2d7846d1402238c46d9231223647cc2bb402b8dda19b2005c00b0023001c00282ad055600f40238ab8801700f4005800f000a0ab415580470085002e0038005055a0aac01e80470082004401d85910d0a002c24a80c102da57ac78e963308e1002e0038005055a0aac01e8047008200ec2c88423176602ac005875d0de60bf401581d5078900ae37982fd0b221a1436681e9006600acb5592ed08e1002e21182a70d9618dc00583c11472090a01dc005055a0aac01e804700220e4c003876303ae1b1c03d86c3157215c42628433036207540b082fc8023001415682ab007a011c0038011157100c63b5818680430e9c00283a8802300f4155800913da108c09880110ec60754005401182da0042006c6471e09002601e800507520df401d4007800e0aac010803d001205b400893da8013001c002803d075208c4155803d000e27b401d4007804200f400782ab00820e4c024800700e626340b3807b028a0a24017811b03d201ba003c00707260ab41558005007a011c007804100a2007400688ab001100360248393055600f415380410bfe076415e81db236a0dba003c03100920e4c1568021000a00f415380410d0a12fcb60800d02ce001c02580510aea27c432481832dea0dbc12186c50891012e0d88050800f1a1406a80a70d8a001a018c393000a0ab401e8ba32d5e00c436182412289003634282ab01ae003420796ad1e39012601082ab007a05b403d800d0482196cad285788043001401e87630d9621b415682ab008e003c0104047831a011c1dc8762807b0ab403b8637007a0a2432d832f072e0e7402494d906a20d5437686f30df2047c11e911f03110126195839d007500f6197839d001e0aac0208005037203141178591018d003e15582ad0082093439a8263001e0e741cb8077065e18dc11e95fd0dda00f420386e70006077c1a988f7263500f639a82ad0556098c007832f047a1bb4153807707be45dc31b8397073a093427785930a1e0104002828906a200f4054911905162eda01ec73f09d613a485e8fe3217e408c82c90c302ba03b401e8215009a50c2007c00f05560ab413187630d9607b4b0496130e6a09342c982a70b4e001404582f1151e132c054400f85560ab413187630d8e07b43618049027a0bfc15682ab04c61d8c0f69613009222bc50f831b035a0e4c1b886cb2c12075c12684ef0b26010400283570cd20a0cb06857b0282167488c834d0c66003a024c2ab055a098c3b181ed2c1218dc12680050a6a05d42d380fa807701040134005800a05a41d083a3073634340998011057e1b82006c1a9018a1d8a002c05107360e8c0068005032e2032002c00d074200141cd81d9009e0d4402580490bea0a2c01d404980a20e84002839b03b2013c1a8804b0746003421f82a7076a077c024809f06ea0112027c3a307420144006843f03b2087c002839b03b617fc15391d3020a48f437683b503be0126948882f0b5e02d2006c051032200341d0800507460e6c85280511f7227443e587e300923e7c0cd89391e25012e10f83a3073648f43008a0f03bd01261d1839b214a0e8400282d102ae064c78980970b9900fe03a89d6801b003401f83a3060e3d62006c00d1e8d01164048041176d00361cd8f6907420e8c21f8301001900ee1b98af4801b0e84002803b001a3cac19b83a31eb20e6c0ec835505ee3d0c1678acc807f0e6c7b4403b87363da479483a3094100263a9800880634d5405040298cf231ca013c1df0005006639289c72a5100464f68133005e4fb417c4009a0ca1d4c7ce830b2141001e04d8a408007000c00280671fd1001600180051e1e038c06e80e121a23ae483d85d9000e435c00483310cae04743c3833923f50026362834e800f133c3628296800b51740018eb901d243440cd848b0bb247ec069400380324264004800721aa004429e80052232009c78780451f2e000c7af8107074600040148191033a02047db90c50fba025c13597288053002400380052232006484c85bd0746000486a80110a7a009c78780451f2e000c7af81070bfa0e6475c90c5012609ac9d880808033000c00380110012435429e800521a20ffc0228f971ebe041c0a6803b00960c5c0578028802301147cb80031ebe041c0a6812b000e43540228f97000a43441ff80031ebe053401d804b0fa24844008909905a6083410d902b20ba43640e982c0802301147cb804b00063d7c01d814d000e435400290d107fe1f4490880190a26433c287800922320e8c000821904160042002c0451f2e000c7af8107029a012401880051fd100c600485bd007e012402a90cf080e001c86a80451f2e000c7af8107029a012c08084d3085a013c287854126620f9486483b103d61c8c1e48079108205bc3ea9099025a086c1638031259d015600390d5008a3e5c289804f8032012624b800721aa000c7af970709ee13ec86b84530bf500fe0138f0f000e43540228f9700063d7c239803f090a0cfc867403f8012001c86a80031ebe011401f8f96804f002400390d500063d7c0228f97004e00fe2a0854727a1009e0048007004e433c02a90d1223216fc0cd857101e6001c86a80451f2e144c0018f5f029a00ec0258fb7009e11cca2e8eb90092016c046841100b24364068802b007e1e7c42181fd00ca0f7201fc03f015d016e0248009000e) (ReplayFast.packedGroup 6 0x17c4a7c816923f6184c08081dc808701e411a8085004e5c94035808b169a002415b800f0e661b041958042810b009c03c873f016e013e05081bc809315fc38480490a0d010e352800706e2010c2d180510382070c06781f7009e1d8c9ee925280cf06f461d923511ce23d49fe91f3164900ce035844300f900260a48085013e01e405c818100660044004806b06ea001c03e806713fe09bc218966f0c261d5c1c086d522f60eba05cc00900d60dd400380b900224e3c52286130c5a01f403a91ed11e223b49189137118e224cb2e807307a60d6c05182a91c922fa205cc051001201ac1ba80a300e6284c03e409f801201ac39480790bea002c00880970ff9021604f8181001e00ce195938f011209342ad8085006604c204fc009013e01e405c809d25b102e600480318062238205ac00b1032004204fc14900f248ec47691370f42295c0de967d1549023e0a481bc80f3014403c8599037901e602881e100f216f4573808f0e121ca404f81810712137c29e9345009245240258aef0a0a125c43883bf22ba0f4c05a8ae30d0a108c2358a9f28ba4e6420c88db1dae2b9205acae7013e060439480790e1216f40479345200e1d0a04fc09f15ce01e439480b515e2120405d8709153e025c33f8a471ae102d603c8ae70e1216f404785a7054502ce2d5807a815f16bc03940a9a26a4ff455240a780162dba018cb2509be01ac3848030814b2acc40b806b0e0e1d9c00880912262079415982df164a13cc38f82cd1661028e0038381019e1984316877e80ab01540e4915e80ab175c02a40a180d604945a64055a9f2066c00280a128ae1584431802f09561ccc1008054814306747244015897a16ac266400f802a003a04ec0152a51006600a8018813700542364099802a1c9204bc01503bd025600a82ca812300541a6408f802a312a046c0151331022e00a8e4c810f00544a34083802a2d2a040c015179d01f600a8ab080f700545974079802a2bca03bc015164501d600a8b4080e7005458a4071802a2c12037c015168d01b600a894a80d700545a74069802a3112033c01506dd019600a8590806b05e411f825506b210a421582c30069018e00a8b4f13aa2aca030c0f7088208f202ec0152c090106338876f11ca1e9447188a50946058c96497830b9608642018545185500ce0f486bf03dd006e15d88fa802b006c00a94930021005600d8a2d003601042fa801500ba1c749ce92e306b61ff404f401b808217d400d801500ba1c74030943900222a84019835d15c500ce019806180362c04030861f0029018600a805d00362c0402085f50d361c7455094770a11010600d805d0082018c14e8063002a0184008805d00361c741b4934b0dda486418e8aa1160207944c8406380c608ec1bd8cec80c70174020822300ba1e2c020806307c200540308011029233d4baf88ef112a1c12031c01500ba05240de871d0082313cbae86130606088c8df93e11add01869be949300ba006c020829c8037005400d805d00c202dc04f406180361bb41b494bd00a1006e030801b00ba00540208063037a1e2c1a586991ade24d44788ae72ece2a92031c06100ba1e2c00d8099002a162cb968aad16222bbc11a89a311e235ba030c01b06d248643d9801500ba1e2c04c8b11037a24d458f405d8c0215940dd40158036010400a8b45021a2c0c02e804129262b743008b4d155e33748fa405d808200545a2810d160628b4578401580820054578803387a2014200ac041162618045a686991642250c49f943915ba0ad400a8b0317924b8c2c6835b0dd645145578177046a079433d8341133a26bc4188127083a4a5c4018033062644c4969851d0f760ff410c87ae802b0104557804116260ccc3008b4d28722b740fd801480b71c5c02840599ed20b5481a4055850e02742fa404f83da1b52025c8e111de4d0a024c86710d2446c4709342808f1a142354043800e0eb201ec83506c900ee168801080671474059825e80270dd415b87290a31004600d801115be071c0a48013159e2b440138ae1037a24d4569401380222b7c00980cd0379004e0088adf038e004456f858d15a2004c1ec802715c235bc47888a50c9a2b6a009c02727be2b82008c011059a2b52008c011004e2b845688013037a00cc975401395a200ec569802715c21db43848013159e32d4bc04013804e2b840098add1ade14fc4778871112a1d148a58b6915b100ee0a48adb037a2b4c0138ae10e1215fc39483e2806723b43d0946d15a5009e2d88050803716bc02840118cfe2a72007c36f004d002e195800700160ebc0108a1504060024130800f071e045415d816906ae4a1c31a400f80160cac0108007033a0eba005c32b00160694003832b04c20d9c00586d50ec6003c2d7800700161b54020800901560cac1ad836701121d8c3ae873300220eb400d978906e21c6c4158af5169e2acc5a18b170ed608dc61d867f1971006e003832b00220eb41b88367001602ac3ae871b06b6010401986770036488c62540338efa2bca00dc6772e1e1dd2008c32b000e002c36a876309c20462007c00700120e3c1d6812322f5002e028836706b60cac00381f7075a0dc400486130c5a003c005869b054a30ea007caf500362d0a005c20515e90026bbf8060800f15bc005805100120a9c2fa835b0022003c01b80070082))) (q (ReplayFast.packedGroup 6 0x666288002801f18b4001400d8daa000a005c00104b5001e0009202800b0df40104003963e009c037808f0afe1c245a4800309be14f44c0872700924d14025914910e203b428d8107000a0accae3400580961d9c4614003859a2caa000c027000e00140a4800b00020194166827080030004013814900160a9c002800d07520a04001816b06520244008800f29b245ac1458030801b0b340a4800b00a2000401382a7000e0aac1568005002e09c40be857b005a10842d791d3030a52f438b92ed01aa011c17086ed0de600441c581b1077e1334031828b0051000602881ad003a000400c8f89041a01340028f7b003e3a240728039001a229c0da94c30fda1fbc9318051035e3b7404984bb2be612642168fa72c463eac23d83fd1f4a59a47d04019801a50b400c40018036007c00e801923324fb41858eab01ca384c1c98003072e001464287eb0fda1f043eb926300023be404989c32b6257cc0588d3b0d3a106c12486550f4e12d2000c1a328b200047d7401b800a00641cb801a801b007c002801d00320e5c130827704fa009400d88a700460032012c8a71ef63b74744809300a5008e029830b01263aaa00fd75b0031006e34b8b968033006400e800500363f341c98003059e004200dc01d0726000c00d82cf0032004200dc01d0726000c1cb801b2016008c1bd838104fa3bcc185801f1f02058401e4023804606b400d900b004a0072011c01b2016007406c838f004600961858f808047016c00e839300064e3401d401f817e0c2c7c0938d2436008a00dc01b1bfe00740ad839300060dc414981f1043e09dc2ff802528b2068c779801f00be0abc75181030126095c12490410976014c34e8475100d007e1c98277004a0df41cb85e903e2006c00e800301b20dc4003801f15ba0d8c040401f852607e418e8b6109ae1a6c00f4025872609dc1cb85e903e2006c00180d906e20a4c02287290bea1a6c9e6801f846646ba00dc393000603641cb801b066600fc10f8277135217fc00f802f009e001c02189cb00be3d0c5d5807f0049013e0468adc807f402c00e801b066603641858f81009e006c199839300060e5c1c0938d007b0bdc01f401b803a0e4c00180d9072e00f4805830b1f02006c1bd8381271a0bdc7a182d117cd006e1858f81000601541be801b271a3d0c1688b5280ab0c2c7c0804f835a0e3a01ec397043e0e4c13b89a903e200740ad800301b20dc42ff802f007a3d0c02182311aa22f9a021c00706d604d201ec2d1007a2f545fc8107021647cc3948d76807700ec7a140259de635ec751401987260062011cfad1de6109c7a1401981b204c400c401d80a2069c0288397003a06b47c8401d872e3ed4028837d000a3f840a781af1e0a037c0da87eb0fae000600089728033007403c8019000500763fb82c905f20e5c677400b8086009400e800b054e001c01385f506ee1a6c61a80230131010e03c8025803a002c153800706b6016c6ca801100a217d434d87290f1a23bc47688950f4202a404185ab00f6150c382401d8016001c01380139b2a014405085ab1661002e013801300d6009c028801300160154012804f003a010c2d58d5680870d6c37f88d111c62294013804305260a12027c027169900762878051003a009c00580130141009602885b50016004c013804f1661004e0058051002616ac03785af168a1bfc1ad8b2b155a078c33f8c4c8027002c013805105260d6c34681bd0b56005c22a866f06ce00443c6805711da128c3d0897f015d002e028800b00261a341ad80250ce20164008870b0e52535a02cc3670112005a012c293037a47d447888a50cde058c057401380160a4c1ad806f00260d9c0de8011155a1c2c054867f0e52238ca6b88030ca24b4a009c06f072600141ad81bd15de005c1ba80251132004a005c00b004e0d6c03592d911c6238494b80a48017009c02a8367001501560138b48808719c433a8068806b061401a40338e3a1da426f93912d3a0c14460403180b2000a010c32b06ce008200fc0b70089005e0008180801700040c08715169a02ac2408079056e00040c08715169a4e7c035801f1566022c0a340018292009c000804f0002002c03c801703e62ef200bc027013200060058001037a005c018806f0cde009c035807900de5e14476913706ea5254b7782b711de1dac0198075270a137c03b4033af0a23c48d888a5006617d44778871103e1a34393806d010e1cfc02181f106220c540568151064a209c02a861304720f4c8ae807680ab2e1c26e829b1219010e35587330c1a184c4d84033852a1424b6d889d02c6184c03a81f1064201ca018c0170016009c03c8bbd06c200c42f340178e0e1c3403b400b800206f4013807d155a2acc48a8aa48003002c000870700f9000600586db004e143c03c803306b6027400c809700ba00240038375111a0cac0008be90de61ccc010824f228202541c0801700aa4be463383d3095900ce01380790e0e5c94035400b810a009c03c80430bea002c02e80332e4a19fc05a8b4c80bb17d4005802700f200641b0809e80170214013807900fa2abc033800b012d010e042802700f20a9c021807d155e2acc26487292f420d6c04b867717d201749d04043854e009c03c804306b6027400c8097001248ec1958be900021bcc478802104a2092c8a092970702) (q (ReplayFast.packedGroup 4 0x3a000c0050002000c013806b1ade475c039869b238a17d2001c051059a005c0068aa700060d8c0074003859a000c0068aa70cfe2cb437f80090e52291c146400d859a005c0028001000600240a481bd001a475c975869b0bea4df48e280110cfa2c4c551913511c2225439e400d800607cc47687a1059a005c0069135001f1c5c008400d801223b4477889510e2000c5528033155d000e00482cd002e1d9c002800300221ca4006800f11da1e8489a84511549003e00282cd002e002400691d7243e4bac34d85f500462c3c0078006801b001416680170006004438580090e522a9c33f8363148e0de458580230be900260138005002600240018011004a15ec006861317762aca006c00500120144003c001001a001c0c2837d06aa0d6437686f300560cb4197839f002a00840d840138292004a012c2cd002e01441be8034800b0b3400b805106fa00142bd8034800b0b3400b8717002200140a481bd059a0744bc288ed0f4225042d7802d00e500160a481bd059a005c013806b129e254c5988051014200142d780110116009458b402d84fe01da014c0990013005c39a8008804b1c2c0204003814e000a004c0090005008e05180028043018400140018002000a005c00b0005007e25b8002803b0d240014007800e000a00dc0370005) (ReplayFast.packedGroup 2 0x1440138003000a00a40a485af000a000c0008083004e01ac394837d00e61a6400491c705160074064800b000d0026001802700d606f40398699000a0004041837d11e2216491885ab0012006400d83d327ea01c2004c00300ea01cc013800500f6026c00f85f48003000c05981bd0a86000447788950e0a)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok38214 : (runProg 6 (evenMask 217) (s38214,get4 s38214 0) p38214).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit112466.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H3_R1.H3 := by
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
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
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
  have Z143 := (m.upC 3 0 [2, 1] (by decide))
  have Z146 := (m.upC 3 0 [2, 19] (by decide))
  have Z148 := (m.upC 3 0 [1, 7] (by decide))
  have Z149 := (m.upC 3 0 [1, 11] (by decide))
  have Z150 := (m.upC 3 0 [1, 19] (by decide))
  have Z151 := (m.upC 3 0 [1, 35] (by decide))
  have Z152 := (m.upC 3 0 [7, 11] (by decide))
  have Z153 := (m.upC 3 0 [7, 19] (by decide))
  have Z154 := (m.upC 3 0 [7, 35] (by decide))
  have Z155 := (m.upC 3 0 [11, 19] (by decide))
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
  have Z187 := (m.upC 4 0 [6, 0, 20] (by decide))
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
  have Z275 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z277 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z279 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z280 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z281 := (m.sepC 6 (by decide))
  have Z302 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z303 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z304 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z306 := (m.lowC 6 0 [7, 2, 14, 22, 38] (by decide))
  have Z315 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z317 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z321 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z327 := (m.upC 6 1 [14, 22, 38] (by decide))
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
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z395 := (m.upC 8 0 [9, 0, 24] (by decide))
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
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z464 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z466 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z526 := (m.upC 10 1 [11, 14, 42] (by decide))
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
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z637 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z638 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z639 := (m.upC 12 1 [14, 4, 28] (by decide))
  have Z640 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z641 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z732 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z733 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z735 := (m.upC 14 1 [15, 12, 46] (by decide))
  have Z736 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z737 := (m.upC 14 1 [15, 10, 30] (by decide))
  have Z738 := (m.upC 14 1 [15, 10, 46] (by decide))
  have Z739 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z740 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z741 := (m.upC 14 1 [15, 30, 46] (by decide))
  have Z743 := (m.upC 14 1 [12, 10, 30] (by decide))
  have Z744 := (m.upC 14 1 [12, 10, 46] (by decide))
  have Z745 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z746 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z747 := (m.upC 14 1 [12, 30, 46] (by decide))
  have Z748 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z749 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z750 := (m.upC 14 1 [10, 30, 46] (by decide))
  have Z751 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z752 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z781 := (m.lowC 15 0 [14, 13, 11, 31, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z784 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z792 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z803 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z819 := (m.upC 16 0 [17, 24, 0] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z851 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z854 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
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
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1062 := (m.upC 20 1 [22, 16, 52] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1084 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1090 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1091 := (m.upC 21 0 [23, 29, 53] (by decide))
  have Z1092 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1093 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1096 := (m.upC 21 0 [29, 5, 53] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1099 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1134 := (m.upC 22 0 [23, 18, 30] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1160 := (m.upC 22 1 [23, 18, 30] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1162 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1163 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1172 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1178 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1208 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1291 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1294 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1300 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1307 := (m.upC 25 0 [29, 9, 57] (by decide))
  have Z1308 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1315 := (m.upC 25 1 [24, 27, 29] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1330 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1342 := (m.upC 26 0 [27, 24, 30] (by decide))
  have Z1344 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1346 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1347 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1353 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1396 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1409 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1420 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1450 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1459 := (m.upC 28 0 [30, 24, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1474 := (m.upC 28 1 [29, 30, 24] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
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
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1587 := (m.upC 30 1 [31, 22, 14] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1593 := (m.upC 30 1 [28, 22, 14] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1633 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1668 := (m.upC 32 0 [33, 40, 0] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1694 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1720 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1805 := (m.upC 34 1 [32, 42, 50] (by decide))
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
  have Z1887 := (m.upC 36 0 [38, 52, 4] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1907 := (m.upC 36 1 [37, 52, 4] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1914 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1917 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1929 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1933 := (m.upC 37 0 [36, 45, 5] (by decide))
  have Z1935 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1939 := (m.upC 37 0 [39, 45, 5] (by decide))
  have Z1942 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1964 := (m.upC 37 1 [39, 45, 53] (by decide))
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
  have Z1981 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1983 := (m.upC 38 0 [39, 34, 54] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2000 := (m.lowC 38 0 [39, 36, 34, 54, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2008 := (m.upC 38 1 [39, 34, 46] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2011 := (m.upC 38 1 [39, 46, 54] (by decide))
  have Z2012 := (m.upC 38 1 [39, 46, 6] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2018 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2023 := (m.upC 38 1 [46, 54, 6] (by decide))
  have Z2026 := (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2031 := (m.upC 39 0 [38, 37, 35] (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2033 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2036 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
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
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2123 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2138 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2140 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2141 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2143 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2147 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2149 := (m.upC 41 0 [43, 45, 9] (by decide))
  have Z2150 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2152 := (m.upC 41 0 [43, 57, 9] (by decide))
  have Z2154 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2155 := (m.upC 41 0 [45, 57, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2193 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2199 := (m.upC 42 0 [43, 58, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2216 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2221 := (m.upC 42 1 [43, 46, 58] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2228 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2234 := (m.upC 42 1 [46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2255 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2258 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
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
  have Z2295 := (m.sepC 44 (by decide))
  have Z2322 := (m.upC 44 1 [45, 46, 40] (by decide))
  have Z2323 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2325 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2328 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2359 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2360 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2362 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2365 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2370 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2371 := (m.lowC 45 0 [44, 47, 41, 61, 13] (by decide))
  have Z2376 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2377 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2382 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2388 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2400 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2430 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2431 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2432 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2433 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2434 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2435 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2436 := (m.upC 46 1 [47, 38, 14] (by decide))
  have Z2437 := (m.upC 46 1 [47, 62, 14] (by decide))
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
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2465 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2467 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2469 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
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
  have Z2544 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2550 := (m.upC 48 1 [52, 56, 32] (by decide))
  have Z2551 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2574 := (m.upC 49 0 [51, 57, 33] (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2584 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2636 := (m.lowC 50 0 [51, 48, 54, 34, 18] (by decide))
  have Z2639 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2648 := (m.upC 50 1 [51, 58, 18] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2659 := (m.upC 50 1 [58, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2662 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2667 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2668 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2669 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2670 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2671 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2677 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2678 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2679 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2680 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2681 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2684 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2691 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2697 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2698 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2699 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2700 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2701 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2709 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2710 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2713 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2714 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2715 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2716 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2717 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2718 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2719 := (m.pinC 52 0 (by decide))
  have Z2720 := (m.pinC 52 1 (by decide))
  have Z2721 := (m.upC 52 0 [53, 54] (by decide))
  have Z2723 := (m.upC 52 0 [53, 60] (by decide))
  have Z2724 := (m.upC 52 0 [53, 36] (by decide))
  have Z2725 := (m.upC 52 0 [53, 20] (by decide))
  have Z2728 := (m.upC 52 0 [54, 36] (by decide))
  have Z2729 := (m.upC 52 0 [54, 20] (by decide))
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
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2759 := (m.upC 53 0 [52, 49, 37] (by decide))
  have Z2760 := (m.upC 53 0 [52, 49, 21] (by decide))
  have Z2761 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2763 := (m.upC 53 0 [52, 37, 21] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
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
  have Z2859 := (m.sepC 55 (by decide))
  have Z2866 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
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
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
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
  have Z3026 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3027 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3036 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3072 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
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
  have Z3202 := (m.upC 61 1 [57, 53, 29] (by decide))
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
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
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
  have Z3372 := (m.bitC 5 0 (by decide))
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
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3583 := (m.bitC 27 2 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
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
  have Z3906 := (m.poolC true [22] [1, 2] 0 1 (by decide))
  have Z3958 := (m.poolC true [55] [1, 2] 0 1 (by decide))
  have Z3967 := (m.poolC true [61] [1, 2] 1 0 (by decide))
  have Z3973 := (m.poolC true [13, 14] [1] 0 0 (by decide))
  have Z3974 := (m.poolC true [13, 14] [1] 1 0 (by decide))
  have Z3976 := (m.poolC true [13, 14] [2] 0 1 (by decide))
  have Z3977 := (m.poolC true [13, 21] [1] 0 0 (by decide))
  have Z3978 := (m.poolC true [13, 21] [1] 1 0 (by decide))
  have Z3980 := (m.poolC true [13, 21] [2] 0 1 (by decide))
  have Z3982 := (m.poolC true [13, 22] [1] 1 0 (by decide))
  have Z3984 := (m.poolC true [13, 22] [2] 0 1 (by decide))
  have Z3985 := (m.poolC true [13, 25] [1] 0 0 (by decide))
  have Z3986 := (m.poolC true [13, 25] [1] 1 0 (by decide))
  have Z3988 := (m.poolC true [13, 25] [2] 0 1 (by decide))
  have Z3993 := (m.poolC true [13, 28] [1] 0 0 (by decide))
  have Z3994 := (m.poolC true [13, 28] [1] 1 0 (by decide))
  have Z3995 := (m.poolC true [13, 28] [2] 0 0 (by decide))
  have Z3996 := (m.poolC true [13, 28] [2] 0 1 (by decide))
  have Z4001 := (m.poolC true [13, 37] [1] 0 0 (by decide))
  have Z4002 := (m.poolC true [13, 37] [1] 1 0 (by decide))
  have Z4004 := (m.poolC true [13, 37] [2] 0 1 (by decide))
  have Z4008 := (m.poolC true [13, 38] [2] 0 1 (by decide))
  have Z4009 := (m.poolC true [13, 41] [1] 0 0 (by decide))
  have Z4010 := (m.poolC true [13, 41] [1] 1 0 (by decide))
  have Z4012 := (m.poolC true [13, 41] [2] 0 1 (by decide))
  have Z4014 := (m.poolC true [13, 42] [1] 1 0 (by decide))
  have Z4016 := (m.poolC true [13, 42] [2] 0 1 (by decide))
  have Z4022 := (m.poolC true [13, 47] [1] 1 0 (by decide))
  have Z4023 := (m.poolC true [13, 47] [2] 0 0 (by decide))
  have Z4024 := (m.poolC true [13, 47] [2] 0 1 (by decide))
  have Z4029 := (m.poolC true [13, 50] [1] 0 0 (by decide))
  have Z4030 := (m.poolC true [13, 50] [1] 1 0 (by decide))
  have Z4032 := (m.poolC true [13, 50] [2] 0 1 (by decide))
  have Z4033 := (m.poolC true [13, 55] [1] 0 0 (by decide))
  have Z4034 := (m.poolC true [13, 55] [1] 1 0 (by decide))
  have Z4036 := (m.poolC true [13, 55] [2] 0 1 (by decide))
  have Z4037 := (m.poolC true [13, 59] [1] 0 0 (by decide))
  have Z4038 := (m.poolC true [13, 59] [1] 1 0 (by decide))
  have Z4039 := (m.poolC true [13, 59] [2] 0 0 (by decide))
  have Z4040 := (m.poolC true [13, 59] [2] 0 1 (by decide))
  have Z4041 := (m.poolC true [13, 61] [1] 0 0 (by decide))
  have Z4042 := (m.poolC true [13, 61] [1] 1 0 (by decide))
  have Z4043 := (m.poolC true [13, 61] [2] 0 0 (by decide))
  have Z4044 := (m.poolC true [13, 61] [2] 0 1 (by decide))
  have Z4045 := (m.poolC true [13, 62] [1] 0 0 (by decide))
  have Z4046 := (m.poolC true [13, 62] [1] 1 0 (by decide))
  have Z4047 := (m.poolC true [13, 62] [2] 0 0 (by decide))
  have Z4048 := (m.poolC true [13, 62] [2] 0 1 (by decide))
  have Z4050 := (m.poolC true [14, 21] [1] 1 0 (by decide))
  have Z4052 := (m.poolC true [14, 21] [2] 0 1 (by decide))
  have Z4054 := (m.poolC true [14, 22] [1] 1 0 (by decide))
  have Z4056 := (m.poolC true [14, 22] [2] 0 1 (by decide))
  have Z4058 := (m.poolC true [14, 25] [1] 1 0 (by decide))
  have Z4066 := (m.poolC true [14, 28] [1] 1 0 (by decide))
  have Z4082 := (m.poolC true [14, 41] [1] 1 0 (by decide))
  have Z4084 := (m.poolC true [14, 41] [2] 0 1 (by decide))
  have Z4085 := (m.poolC true [14, 42] [1] 0 0 (by decide))
  have Z4106 := (m.poolC true [14, 55] [1] 1 0 (by decide))
  have Z4113 := (m.poolC true [14, 61] [1] 0 0 (by decide))
  have Z4114 := (m.poolC true [14, 61] [1] 1 0 (by decide))
  have Z4116 := (m.poolC true [14, 61] [2] 0 1 (by decide))
  have Z4122 := (m.poolC true [21, 22] [1] 1 0 (by decide))
  have Z4124 := (m.poolC true [21, 22] [2] 0 1 (by decide))
  have Z4125 := (m.poolC true [21, 25] [1] 0 0 (by decide))
  have Z4126 := (m.poolC true [21, 25] [1] 1 0 (by decide))
  have Z4128 := (m.poolC true [21, 25] [2] 0 1 (by decide))
  have Z4133 := (m.poolC true [21, 28] [1] 0 0 (by decide))
  have Z4134 := (m.poolC true [21, 28] [1] 1 0 (by decide))
  have Z4141 := (m.poolC true [21, 37] [1] 0 0 (by decide))
  have Z4142 := (m.poolC true [21, 37] [1] 1 0 (by decide))
  have Z4143 := (m.poolC true [21, 37] [2] 0 0 (by decide))
  have Z4144 := (m.poolC true [21, 37] [2] 0 1 (by decide))
  have Z4146 := (m.poolC true [21, 38] [1] 1 0 (by decide))
  have Z4147 := (m.poolC true [21, 38] [2] 0 0 (by decide))
  have Z4150 := (m.poolC true [21, 41] [1] 1 0 (by decide))
  have Z4151 := (m.poolC true [21, 41] [2] 0 0 (by decide))
  have Z4153 := (m.poolC true [21, 42] [1] 0 0 (by decide))
  have Z4162 := (m.poolC true [21, 47] [1] 1 0 (by decide))
  have Z4164 := (m.poolC true [21, 47] [2] 0 1 (by decide))
  have Z4170 := (m.poolC true [21, 50] [1] 1 0 (by decide))
  have Z4171 := (m.poolC true [21, 50] [2] 0 0 (by decide))
  have Z4172 := (m.poolC true [21, 50] [2] 0 1 (by decide))
  have Z4174 := (m.poolC true [21, 55] [1] 1 0 (by decide))
  have Z4178 := (m.poolC true [21, 59] [1] 1 0 (by decide))
  have Z4181 := (m.poolC true [21, 61] [1] 0 0 (by decide))
  have Z4182 := (m.poolC true [21, 61] [1] 1 0 (by decide))
  have Z4186 := (m.poolC true [21, 62] [1] 1 0 (by decide))
  have Z4188 := (m.poolC true [21, 62] [2] 0 1 (by decide))
  have Z4190 := (m.poolC true [22, 25] [1] 1 0 (by decide))
  have Z4197 := (m.poolC true [22, 28] [1] 0 0 (by decide))
  have Z4198 := (m.poolC true [22, 28] [1] 1 0 (by decide))
  have Z4206 := (m.poolC true [22, 37] [1] 1 0 (by decide))
  have Z4209 := (m.poolC true [22, 38] [1] 0 0 (by decide))
  have Z4210 := (m.poolC true [22, 38] [1] 1 0 (by decide))
  have Z4214 := (m.poolC true [22, 41] [1] 1 0 (by decide))
  have Z4217 := (m.poolC true [22, 42] [1] 0 0 (by decide))
  have Z4220 := (m.poolC true [22, 42] [2] 0 1 (by decide))
  have Z4228 := (m.poolC true [22, 47] [2] 0 1 (by decide))
  have Z4234 := (m.poolC true [22, 50] [1] 1 0 (by decide))
  have Z4237 := (m.poolC true [22, 55] [1] 0 0 (by decide))
  have Z4238 := (m.poolC true [22, 55] [1] 1 0 (by decide))
  have Z4242 := (m.poolC true [22, 59] [1] 1 0 (by decide))
  have Z4246 := (m.poolC true [22, 61] [1] 1 0 (by decide))
  have Z4250 := (m.poolC true [22, 62] [1] 1 0 (by decide))
  have Z4252 := (m.poolC true [22, 62] [2] 0 1 (by decide))
  have Z4258 := (m.poolC true [25, 28] [1] 1 0 (by decide))
  have Z4266 := (m.poolC true [25, 37] [1] 1 0 (by decide))
  have Z4268 := (m.poolC true [25, 37] [2] 0 1 (by decide))
  have Z4270 := (m.poolC true [25, 38] [1] 1 0 (by decide))
  have Z4274 := (m.poolC true [25, 41] [1] 1 0 (by decide))
  have Z4277 := (m.poolC true [25, 42] [1] 0 0 (by decide))
  have Z4278 := (m.poolC true [25, 42] [1] 1 0 (by decide))
  have Z4294 := (m.poolC true [25, 50] [1] 1 0 (by decide))
  have Z4298 := (m.poolC true [25, 55] [1] 1 0 (by decide))
  have Z4302 := (m.poolC true [25, 59] [1] 1 0 (by decide))
  have Z4305 := (m.poolC true [25, 61] [1] 0 0 (by decide))
  have Z4306 := (m.poolC true [25, 61] [1] 1 0 (by decide))
  have Z4309 := (m.poolC true [25, 62] [1] 0 0 (by decide))
  have Z4310 := (m.poolC true [25, 62] [1] 1 0 (by decide))
  have Z4312 := (m.poolC true [25, 62] [2] 0 1 (by decide))
  have Z4374 := (m.poolC true [28, 37] [1] 1 0 (by decide))
  have Z4378 := (m.poolC true [28, 38] [1] 1 0 (by decide))
  have Z4382 := (m.poolC true [28, 41] [1] 1 0 (by decide))
  have Z4385 := (m.poolC true [28, 42] [1] 0 0 (by decide))
  have Z4386 := (m.poolC true [28, 42] [1] 1 0 (by decide))
  have Z4387 := (m.poolC true [28, 42] [2] 0 0 (by decide))
  have Z4402 := (m.poolC true [28, 50] [1] 1 0 (by decide))
  have Z4406 := (m.poolC true [28, 55] [1] 1 0 (by decide))
  have Z4410 := (m.poolC true [28, 59] [1] 1 0 (by decide))
  have Z4414 := (m.poolC true [28, 61] [1] 1 0 (by decide))
  have Z4417 := (m.poolC true [28, 62] [1] 0 0 (by decide))
  have Z4418 := (m.poolC true [28, 62] [1] 1 0 (by decide))
  have Z4420 := (m.poolC true [28, 62] [2] 0 1 (by decide))
  have Z4470 := (m.poolC true [37, 38] [1] 1 0 (by decide))
  have Z4472 := (m.poolC true [37, 38] [2] 0 1 (by decide))
  have Z4474 := (m.poolC true [37, 41] [1] 1 0 (by decide))
  have Z4480 := (m.poolC true [37, 42] [2] 0 1 (by decide))
  have Z4486 := (m.poolC true [37, 47] [1] 1 0 (by decide))
  have Z4494 := (m.poolC true [37, 50] [1] 1 0 (by decide))
  have Z4496 := (m.poolC true [37, 50] [2] 0 1 (by decide))
  have Z4498 := (m.poolC true [37, 55] [1] 1 0 (by decide))
  have Z4504 := (m.poolC true [37, 59] [2] 0 1 (by decide))
  have Z4505 := (m.poolC true [37, 61] [1] 0 0 (by decide))
  have Z4506 := (m.poolC true [37, 61] [1] 1 0 (by decide))
  have Z4510 := (m.poolC true [37, 62] [1] 1 0 (by decide))
  have Z4512 := (m.poolC true [37, 62] [2] 0 1 (by decide))
  have Z4514 := (m.poolC true [38, 41] [1] 1 0 (by decide))
  have Z4526 := (m.poolC true [38, 47] [1] 1 0 (by decide))
  have Z4528 := (m.poolC true [38, 47] [2] 0 1 (by decide))
  have Z4538 := (m.poolC true [38, 55] [1] 1 0 (by decide))
  have Z4540 := (m.poolC true [38, 55] [2] 0 1 (by decide))
  have Z4542 := (m.poolC true [38, 59] [1] 1 0 (by decide))
  have Z4546 := (m.poolC true [38, 61] [1] 1 0 (by decide))
  have Z4551 := (m.poolC true [38, 62] [2] 0 0 (by decide))
  have Z4552 := (m.poolC true [38, 62] [2] 0 1 (by decide))
  have Z4553 := (m.poolC true [41, 42] [1] 0 0 (by decide))
  have Z4554 := (m.poolC true [41, 42] [1] 1 0 (by decide))
  have Z4555 := (m.poolC true [41, 42] [2] 0 0 (by decide))
  have Z4556 := (m.poolC true [41, 42] [2] 0 1 (by decide))
  have Z4562 := (m.poolC true [41, 47] [1] 1 0 (by decide))
  have Z4563 := (m.poolC true [41, 47] [2] 0 0 (by decide))
  have Z4570 := (m.poolC true [41, 50] [1] 1 0 (by decide))
  have Z4572 := (m.poolC true [41, 50] [2] 0 1 (by decide))
  have Z4574 := (m.poolC true [41, 55] [1] 1 0 (by decide))
  have Z4578 := (m.poolC true [41, 59] [1] 1 0 (by decide))
  have Z4579 := (m.poolC true [41, 59] [2] 0 0 (by decide))
  have Z4580 := (m.poolC true [41, 59] [2] 0 1 (by decide))
  have Z4582 := (m.poolC true [41, 61] [1] 1 0 (by decide))
  have Z4586 := (m.poolC true [41, 62] [1] 1 0 (by decide))
  have Z4596 := (m.poolC true [42, 47] [2] 0 1 (by decide))
  have Z4602 := (m.poolC true [42, 50] [1] 1 0 (by decide))
  have Z4604 := (m.poolC true [42, 50] [2] 0 1 (by decide))
  have Z4608 := (m.poolC true [42, 55] [2] 0 1 (by decide))
  have Z4610 := (m.poolC true [42, 59] [1] 1 0 (by decide))
  have Z4611 := (m.poolC true [42, 59] [2] 0 0 (by decide))
  have Z4614 := (m.poolC true [42, 61] [1] 1 0 (by decide))
  have Z4619 := (m.poolC true [42, 62] [2] 0 0 (by decide))
  have Z4620 := (m.poolC true [42, 62] [2] 0 1 (by decide))
  have Z4656 := (m.poolC true [47, 50] [2] 0 1 (by decide))
  have Z4658 := (m.poolC true [47, 55] [1] 1 0 (by decide))
  have Z4662 := (m.poolC true [47, 59] [1] 1 0 (by decide))
  have Z4663 := (m.poolC true [47, 59] [2] 0 0 (by decide))
  have Z4672 := (m.poolC true [47, 62] [2] 0 1 (by decide))
  have Z4694 := (m.poolC true [50, 55] [1] 1 0 (by decide))
  have Z4696 := (m.poolC true [50, 55] [2] 0 1 (by decide))
  have Z4698 := (m.poolC true [50, 59] [1] 1 0 (by decide))
  have Z4700 := (m.poolC true [50, 59] [2] 0 1 (by decide))
  have Z4702 := (m.poolC true [50, 61] [1] 1 0 (by decide))
  have Z4706 := (m.poolC true [50, 62] [1] 1 0 (by decide))
  have Z4708 := (m.poolC true [50, 62] [2] 0 1 (by decide))
  have Z4714 := (m.poolC true [55, 61] [1] 1 0 (by decide))
  have Z4722 := (m.poolC true [59, 61] [1] 1 0 (by decide))
  have Z4726 := (m.poolC true [59, 62] [1] 1 0 (by decide))
  have Z4728 := (m.poolC true [59, 62] [2] 0 1 (by decide))
  have Z4730 := (m.poolC true [61, 62] [1] 1 0 (by decide))
  have Z4732 := (m.poolC true [61, 62] [2] 0 1 (by decide))
  have Z4733 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [13, 14, 22] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [13, 14, 25] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [13, 14, 28] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [13, 14, 37] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [13, 14, 38] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [13, 14, 41] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [13, 14, 50] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [13, 14, 55] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [13, 14, 59] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [13, 21, 38] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [13, 21, 50] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [13, 22, 25] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [13, 22, 28] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [13, 22, 38] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [13, 22, 42] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [13, 22, 50] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [13, 22, 59] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [13, 22, 62] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [13, 25, 38] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [13, 28, 38] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [13, 28, 42] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [13, 28, 50] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [13, 37, 50] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [13, 38, 41] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [13, 38, 42] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [13, 38, 50] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [13, 38, 55] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [13, 38, 59] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [13, 38, 61] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [13, 38, 62] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [13, 42, 50] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [13, 42, 61] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [13, 50, 55] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [13, 50, 61] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [13, 50, 62] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [14, 21, 25] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [14, 21, 28] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [14, 21, 41] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [14, 21, 59] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [14, 22, 25] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [14, 22, 37] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [14, 22, 38] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [14, 22, 41] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [14, 22, 42] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [14, 22, 50] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [14, 25, 28] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [14, 25, 37] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [14, 25, 59] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [14, 25, 61] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [14, 25, 62] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [14, 28, 37] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [14, 28, 38] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [14, 28, 41] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [14, 28, 42] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [14, 28, 47] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [14, 28, 50] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [14, 28, 55] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [14, 28, 59] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [14, 28, 61] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [14, 37, 38] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [14, 37, 41] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [14, 37, 42] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [14, 37, 47] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [14, 37, 50] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [14, 37, 55] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [14, 37, 59] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [14, 38, 42] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [14, 38, 47] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [14, 38, 61] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [14, 41, 42] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [14, 41, 47] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [14, 41, 50] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [14, 41, 55] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [14, 41, 59] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [14, 41, 62] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [14, 42, 47] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [14, 42, 55] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [14, 42, 59] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [14, 42, 61] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [14, 47, 50] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [14, 47, 55] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [14, 50, 55] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [14, 50, 59] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [14, 50, 62] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [14, 59, 61] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [14, 59, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [21, 22, 28] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [21, 22, 38] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [21, 22, 42] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [21, 25, 38] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [21, 25, 50] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [21, 28, 38] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [21, 28, 42] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [21, 37, 50] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [21, 38, 41] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [21, 41, 50] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [21, 47, 50] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [21, 50, 61] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [21, 50, 62] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [22, 25, 28] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [22, 25, 37] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [22, 25, 38] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [22, 25, 41] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [22, 25, 42] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [22, 25, 50] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [22, 25, 62] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [22, 28, 37] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [22, 28, 41] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [22, 28, 42] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [22, 28, 47] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [22, 28, 55] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [22, 28, 59] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [22, 37, 41] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [22, 37, 42] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [22, 37, 50] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [22, 38, 50] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [22, 38, 62] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [22, 41, 62] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [22, 42, 62] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [22, 50, 61] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [22, 50, 62] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [22, 59, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [25, 37, 50] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [25, 38, 41] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [25, 38, 55] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [25, 41, 50] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [25, 42, 50] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [25, 47, 50] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [25, 50, 55] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [28, 37, 38] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [28, 37, 42] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [28, 38, 41] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [28, 38, 42] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [28, 38, 47] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 38, 55] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 38, 61] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [28, 38, 62] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 61] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [28, 42, 55] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 61] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 61, 62] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [37, 38, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [37, 38, 62] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [37, 41, 50] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [37, 42, 50] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [37, 50, 55] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [37, 50, 61] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [37, 50, 62] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [38, 41, 47] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [38, 41, 61] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [38, 47, 62] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [38, 50, 61] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 61] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [41, 50, 55] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 59, 61] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [42, 47, 50] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 61] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 59, 61] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 61] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 55, 61] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [50, 55, 62] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 61, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5962 := (m.poolC false [5, 10] [48] 1 0 (by decide))
  have Z5970 := (m.poolC false [5, 15] [48] 1 0 (by decide))
  have Z5974 := (m.poolC false [5, 17] [48] 1 0 (by decide))
  have Z5986 := (m.poolC false [5, 27] [48] 1 0 (by decide))
  have Z5990 := (m.poolC false [5, 29] [48] 1 0 (by decide))
  have Z5994 := (m.poolC false [5, 30] [48] 1 0 (by decide))
  have Z6006 := (m.poolC false [5, 39] [48] 1 0 (by decide))
  have Z6022 := (m.poolC false [5, 51] [48] 1 0 (by decide))
  have Z6026 := (m.poolC false [5, 63] [48] 1 0 (by decide))
  have Z6034 := (m.poolC false [6, 10] [48] 1 0 (by decide))
  have Z6042 := (m.poolC false [6, 15] [48] 1 0 (by decide))
  have Z6050 := (m.poolC false [6, 18] [48] 1 0 (by decide))
  have Z6054 := (m.poolC false [6, 23] [48] 1 0 (by decide))
  have Z6058 := (m.poolC false [6, 27] [48] 1 0 (by decide))
  have Z6062 := (m.poolC false [6, 29] [48] 1 0 (by decide))
  have Z6074 := (m.poolC false [6, 34] [48] 1 0 (by decide))
  have Z6078 := (m.poolC false [6, 39] [48] 1 0 (by decide))
  have Z6094 := (m.poolC false [6, 51] [48] 1 0 (by decide))
  have Z6098 := (m.poolC false [6, 63] [48] 1 0 (by decide))
  have Z6102 := (m.poolC false [9, 10] [48] 1 0 (by decide))
  have Z6110 := (m.poolC false [9, 15] [48] 1 0 (by decide))
  have Z6114 := (m.poolC false [9, 17] [48] 1 0 (by decide))
  have Z6122 := (m.poolC false [9, 23] [48] 1 0 (by decide))
  have Z6126 := (m.poolC false [9, 27] [48] 1 0 (by decide))
  have Z6130 := (m.poolC false [9, 29] [48] 1 0 (by decide))
  have Z6134 := (m.poolC false [9, 30] [48] 1 0 (by decide))
  have Z6150 := (m.poolC false [9, 43] [48] 1 0 (by decide))
  have Z6162 := (m.poolC false [9, 51] [48] 1 0 (by decide))
  have Z6166 := (m.poolC false [9, 63] [48] 1 0 (by decide))
  have Z6174 := (m.poolC false [10, 15] [48] 1 0 (by decide))
  have Z6178 := (m.poolC false [10, 17] [48] 1 0 (by decide))
  have Z6182 := (m.poolC false [10, 18] [48] 1 0 (by decide))
  have Z6186 := (m.poolC false [10, 23] [48] 1 0 (by decide))
  have Z6190 := (m.poolC false [10, 27] [48] 1 0 (by decide))
  have Z6194 := (m.poolC false [10, 29] [48] 1 0 (by decide))
  have Z6198 := (m.poolC false [10, 30] [48] 1 0 (by decide))
  have Z6206 := (m.poolC false [10, 34] [48] 1 0 (by decide))
  have Z6210 := (m.poolC false [10, 39] [48] 1 0 (by decide))
  have Z6214 := (m.poolC false [10, 43] [48] 1 0 (by decide))
  have Z6218 := (m.poolC false [10, 45] [48] 1 0 (by decide))
  have Z6226 := (m.poolC false [10, 51] [48] 1 0 (by decide))
  have Z6230 := (m.poolC false [10, 63] [48] 1 0 (by decide))
  have Z6234 := (m.poolC false [12, 15] [48] 1 0 (by decide))
  have Z6254 := (m.poolC false [12, 29] [48] 1 0 (by decide))
  have Z6290 := (m.poolC false [12, 63] [48] 1 0 (by decide))
  have Z6294 := (m.poolC false [15, 17] [48] 1 0 (by decide))
  have Z6298 := (m.poolC false [15, 18] [48] 1 0 (by decide))
  have Z6302 := (m.poolC false [15, 23] [48] 1 0 (by decide))
  have Z6306 := (m.poolC false [15, 27] [48] 1 0 (by decide))
  have Z6310 := (m.poolC false [15, 29] [48] 1 0 (by decide))
  have Z6318 := (m.poolC false [15, 33] [48] 1 0 (by decide))
  have Z6322 := (m.poolC false [15, 34] [48] 1 0 (by decide))
  have Z6326 := (m.poolC false [15, 39] [48] 1 0 (by decide))
  have Z6330 := (m.poolC false [15, 43] [48] 1 0 (by decide))
  have Z6342 := (m.poolC false [15, 51] [48] 1 0 (by decide))
  have Z6346 := (m.poolC false [15, 63] [48] 1 0 (by decide))
  have Z6350 := (m.poolC false [17, 18] [48] 1 0 (by decide))
  have Z6354 := (m.poolC false [17, 23] [48] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 27] [48] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 29] [48] 1 0 (by decide))
  have Z6366 := (m.poolC false [17, 30] [48] 1 0 (by decide))
  have Z6370 := (m.poolC false [17, 33] [48] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 34] [48] 1 0 (by decide))
  have Z6378 := (m.poolC false [17, 39] [48] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 51] [48] 1 0 (by decide))
  have Z6398 := (m.poolC false [17, 63] [48] 1 0 (by decide))
  have Z6399 := (m.poolC false [17, 63] [60] 0 0 (by decide))
  have Z6402 := (m.poolC false [18, 23] [48] 1 0 (by decide))
  have Z6406 := (m.poolC false [18, 27] [48] 1 0 (by decide))
  have Z6410 := (m.poolC false [18, 29] [48] 1 0 (by decide))
  have Z6418 := (m.poolC false [18, 33] [48] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 34] [48] 1 0 (by decide))
  have Z6430 := (m.poolC false [18, 43] [48] 1 0 (by decide))
  have Z6434 := (m.poolC false [18, 45] [48] 1 0 (by decide))
  have Z6442 := (m.poolC false [18, 51] [48] 1 0 (by decide))
  have Z6446 := (m.poolC false [18, 63] [48] 1 0 (by decide))
  have Z6447 := (m.poolC false [18, 63] [60] 0 0 (by decide))
  have Z6450 := (m.poolC false [23, 27] [48] 1 0 (by decide))
  have Z6454 := (m.poolC false [23, 29] [48] 1 0 (by decide))
  have Z6458 := (m.poolC false [23, 30] [48] 1 0 (by decide))
  have Z6462 := (m.poolC false [23, 33] [48] 1 0 (by decide))
  have Z6466 := (m.poolC false [23, 34] [48] 1 0 (by decide))
  have Z6470 := (m.poolC false [23, 39] [48] 1 0 (by decide))
  have Z6471 := (m.poolC false [23, 39] [60] 0 0 (by decide))
  have Z6474 := (m.poolC false [23, 43] [48] 1 0 (by decide))
  have Z6486 := (m.poolC false [23, 51] [48] 1 0 (by decide))
  have Z6490 := (m.poolC false [23, 63] [48] 1 0 (by decide))
  have Z6491 := (m.poolC false [23, 63] [60] 0 0 (by decide))
  have Z6494 := (m.poolC false [27, 29] [48] 1 0 (by decide))
  have Z6498 := (m.poolC false [27, 30] [48] 1 0 (by decide))
  have Z6502 := (m.poolC false [27, 33] [48] 1 0 (by decide))
  have Z6514 := (m.poolC false [27, 43] [48] 1 0 (by decide))
  have Z6526 := (m.poolC false [27, 51] [48] 1 0 (by decide))
  have Z6530 := (m.poolC false [27, 63] [48] 1 0 (by decide))
  have Z6534 := (m.poolC false [29, 30] [48] 1 0 (by decide))
  have Z6538 := (m.poolC false [29, 33] [48] 1 0 (by decide))
  have Z6542 := (m.poolC false [29, 34] [48] 1 0 (by decide))
  have Z6546 := (m.poolC false [29, 39] [48] 1 0 (by decide))
  have Z6550 := (m.poolC false [29, 43] [48] 1 0 (by decide))
  have Z6562 := (m.poolC false [29, 51] [48] 1 0 (by decide))
  have Z6566 := (m.poolC false [29, 63] [48] 1 0 (by decide))
  have Z6567 := (m.poolC false [29, 63] [60] 0 0 (by decide))
  have Z6578 := (m.poolC false [30, 39] [48] 1 0 (by decide))
  have Z6594 := (m.poolC false [30, 51] [48] 1 0 (by decide))
  have Z6598 := (m.poolC false [30, 63] [48] 1 0 (by decide))
  have Z6602 := (m.poolC false [33, 34] [48] 1 0 (by decide))
  have Z6626 := (m.poolC false [33, 63] [48] 1 0 (by decide))
  have Z6630 := (m.poolC false [34, 39] [48] 1 0 (by decide))
  have Z6634 := (m.poolC false [34, 43] [48] 1 0 (by decide))
  have Z6638 := (m.poolC false [34, 45] [48] 1 0 (by decide))
  have Z6646 := (m.poolC false [34, 51] [48] 1 0 (by decide))
  have Z6650 := (m.poolC false [34, 63] [48] 1 0 (by decide))
  have Z6654 := (m.poolC false [39, 43] [48] 1 0 (by decide))
  have Z6658 := (m.poolC false [39, 45] [48] 1 0 (by decide))
  have Z6666 := (m.poolC false [39, 51] [48] 1 0 (by decide))
  have Z6670 := (m.poolC false [39, 63] [48] 1 0 (by decide))
  have Z6671 := (m.poolC false [39, 63] [60] 0 0 (by decide))
  have Z6674 := (m.poolC false [43, 45] [48] 1 0 (by decide))
  have Z6682 := (m.poolC false [43, 51] [48] 1 0 (by decide))
  have Z6686 := (m.poolC false [43, 63] [48] 1 0 (by decide))
  have Z6694 := (m.poolC false [45, 51] [48] 1 0 (by decide))
  have Z6698 := (m.poolC false [45, 63] [48] 1 0 (by decide))
  have Z6710 := (m.poolC false [51, 63] [48] 1 0 (by decide))
  have Z6716 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [5, 6, 29] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [5, 6, 63] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [5, 9, 30] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [5, 9, 63] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [5, 10, 63] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [5, 12, 63] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [5, 15, 45] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [5, 17, 30] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [5, 18, 30] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [5, 18, 39] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [5, 18, 63] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [5, 27, 30] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [5, 29, 43] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [5, 29, 63] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [5, 30, 33] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [5, 30, 45] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [5, 30, 51] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [5, 30, 63] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [5, 34, 63] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [5, 43, 63] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [5, 45, 63] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [6, 9, 30] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [6, 9, 39] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [6, 9, 51] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [6, 9, 63] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [6, 10, 29] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [6, 10, 34] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [6, 10, 63] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [6, 12, 63] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [6, 15, 29] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [6, 17, 29] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [6, 17, 30] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [6, 18, 39] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [6, 18, 51] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [6, 18, 63] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [6, 23, 51] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [6, 27, 30] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [6, 27, 51] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [6, 27, 63] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [6, 29, 30] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [6, 29, 43] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [6, 29, 45] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [6, 29, 51] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [6, 29, 63] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [6, 30, 51] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [6, 30, 63] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [6, 33, 39] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [6, 33, 63] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [6, 34, 63] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [6, 43, 63] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [6, 45, 63] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [6, 51, 63] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 10, 30] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 10, 63] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 12, 63] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 29] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [9, 17, 30] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 17, 45] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [9, 17, 63] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [9, 18, 30] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [9, 18, 63] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [9, 23, 30] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 27, 45] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 27, 63] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 29, 30] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 29, 63] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [9, 30, 33] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [9, 30, 34] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [9, 30, 39] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [9, 30, 51] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 30, 63] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [9, 33, 63] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 43, 63] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 45, 63] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 51, 63] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 29] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [10, 15, 63] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [10, 17, 29] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [10, 17, 30] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [10, 17, 63] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 29] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [10, 18, 45] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [10, 18, 51] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [10, 18, 63] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [10, 23, 63] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [10, 27, 29] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 27, 45] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [10, 27, 63] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 29, 30] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 29, 45] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 29, 63] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [10, 30, 33] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [10, 30, 39] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 45] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [10, 30, 63] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [10, 33, 63] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [10, 34, 63] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [10, 39, 63] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [10, 45, 63] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [10, 51, 63] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [12, 17, 63] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [12, 18, 63] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [12, 23, 63] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [12, 27, 30] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [12, 27, 63] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [12, 29, 63] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [12, 30, 63] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [12, 33, 63] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [12, 39, 63] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [12, 43, 63] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [12, 45, 63] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [12, 51, 63] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 29] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [15, 17, 30] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [15, 17, 33] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [15, 18, 63] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [15, 23, 63] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 27, 29] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 27, 63] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 29, 30] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 29, 34] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 29, 45] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 29, 63] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [15, 30, 33] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 30, 51] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [15, 30, 63] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 33, 45] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [15, 33, 63] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 39, 45] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 43, 63] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 45, 63] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 51, 63] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 30] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 27, 45] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 29, 30] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 29, 43] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 29, 63] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 30, 33] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 30, 34] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 30, 39] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 30, 51] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 30, 63] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 33, 45] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 33, 63] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 34, 63] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [17, 43, 63] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 45, 51] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 45, 63] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 27, 45] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 29, 30] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 29, 33] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 29, 63] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [18, 30, 33] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 30, 39] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [18, 30, 43] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 30, 45] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 30, 51] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 30, 63] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [18, 33, 63] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 39, 63] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [18, 43, 63] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [18, 51, 63] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 29, 43] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 29, 63] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 30, 33] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [23, 30, 51] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 30, 63] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 34, 63] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 43, 63] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 45, 63] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [27, 29, 30] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [27, 29, 33] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [27, 29, 39] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [27, 29, 43] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [27, 29, 63] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [27, 30, 33] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [27, 30, 34] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [27, 30, 45] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [27, 30, 63] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [27, 33, 45] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [27, 33, 63] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [27, 43, 45] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [27, 43, 63] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [27, 45, 51] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [27, 45, 63] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [27, 51, 63] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [29, 30, 33] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [29, 30, 34] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [29, 30, 39] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [29, 30, 43] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [29, 30, 45] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [29, 30, 51] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [29, 30, 63] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [29, 33, 63] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [29, 34, 43] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [29, 34, 45] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [29, 34, 63] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [29, 39, 63] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [29, 43, 45] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [29, 43, 63] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [29, 45, 63] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [29, 51, 63] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [30, 33, 43] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [30, 33, 45] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [30, 33, 51] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [30, 33, 63] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [30, 34, 43] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [30, 39, 45] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [30, 39, 63] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [30, 43, 51] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [30, 43, 63] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [30, 45, 63] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [30, 51, 63] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [33, 34, 63] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [33, 43, 63] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [33, 45, 63] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [34, 43, 63] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [34, 51, 63] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [39, 43, 45] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [39, 43, 63] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [39, 45, 63] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [43, 45, 63] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [45, 51, 63] [] 0 0 (by decide))
  intro h14 h15 h27 h50 h64 h78 h86 h91 h96 h106 h109 h111 h114 h128
  have u14 := negOk (f:=f) (i:=14) (fun eq => h14 ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mp eq))
  have u15 := negOk (f:=f) (i:=15) (fun eq => h15 ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mp eq))
  have u27 := posOk (f:=f) (i:=27) ((cell (p:=z) (x:=26) (s:=0) (by decide) (by decide)).mpr h27)
  have u50 := posOk (f:=f) (i:=50) ((cell (p:=z) (x:=49) (s:=0) (by decide) (by decide)).mpr h50)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u86 := negOk (f:=f) (i:=86) (fun eq => h86 ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mp eq))
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u109 := posOk (f:=f) (i:=109) ((cell (p:=z) (x:=44) (s:=1) (by decide) (by decide)).mpr h109)
  have u111 := posOk (f:=f) (i:=111) ((cell (p:=z) (x:=46) (s:=1) (by decide) (by decide)).mpr h111)
  have u114 := negOk (f:=f) (i:=114) (fun eq => h114 ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u4 := Z141
  have u68 := Z142
  have u32 := (R u96 Z1606 96)
  have u45 := (R u109 Z2295 109)
  have u47 := (R u111 Z2401 111)
  have u53 := Z2719
  have u117 := Z2720
  have u57 := Z2912
  have u121 := Z2913
  have u125 := (R u121 (R u117 (R u109 Z3148 109) 117) 121)
  have u49 := (R u57 (R u53 (R u50 Z2512 50) 53) 57)
  have good : Claims4 f s38214 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z3530,Z7490,(R u1 Z4 1)⟩,⟨(R Z967 u91 91),Z4470,(R Z967 u91 91),(R Z967 u91 91)⟩,⟨(R u4 Z1837 4),(R Z5106 u86 86),(R u4 Z1837 4),(R u4 Z1837 4)⟩,⟨(R Z2639 u49 49),Z6402,(R Z2639 u49 49),(R Z2639 u49 49)⟩⟩,⟨⟨(R u68 Z167 68),Z3749,(R (R Z7659 u64 64) u128 128),(R u68 Z167 68)⟩,⟨Z1167,(R (R (R Z4734 u14 14) u15 15) u78 78),Z1167,Z1167⟩,⟨(R Z2001 u47 47),Z5297,(R Z2001 u47 47),(R Z2001 u47 47)⟩,⟨(R u53 Z2763 53),Z6739,(R u53 Z2763 53),(R u53 Z2763 53)⟩⟩,⟨⟨(R u68 Z378 68),(R (R (R Z3976 u14 14) u15 15) u78 78),Z7821,(R u68 Z378 68)⟩,⟨Z1340,(R (R Z4845 u14 14) u78 78),Z1340,Z1340⟩,⟨Z2155,Z5660,Z2155,Z2155⟩,⟨(R u57 (R u50 Z2948 50) 57),Z6983,(R u57 (R u50 Z2948 50) 57),(R u57 (R u50 Z2948 50) 57)⟩⟩,⟨⟨Z639,(R Z4142 u86 86),Z639,Z639⟩,⟨(R u96 Z1587 96),(R (R Z4969 u15 15) u106 106),(R u96 Z1587 96),(R u96 Z1587 96)⟩,⟨Z2362,Z5986,Z2362,Z2362⟩,⟨(R (R Z3205 u125 125) u128 128),(R (R Z7214 u64 64) u128 128),(R (R Z3205 u125 125) u128 128),(R (R Z3205 u125 125) u128 128)⟩⟩⟩,⟨⟨⟨(R u65 Z24 65),Z3577,(R (R Z7521 u64 64) u128 128),(R u65 Z24 65)⟩,⟨(R u68 Z1004 68),Z4538,(R u68 Z1004 68),(R u68 Z1004 68)⟩,⟨(R u117 Z1903 117),(R (R Z5153 u86 86) u106 106),(R u117 Z1903 117),(R u117 Z1903 117)⟩,⟨(R u50 Z2678 50),Z6471,(R u50 Z2678 50),(R u50 Z2678 50)⟩⟩,⟨⟨(R u65 Z208 65),Z3787,Z7701,(R u65 Z208 65)⟩,⟨(R Z1208 u32 32),(R (R (R Z4756 u14 14) u78 78) u86 86),(R Z1208 u32 32),(R Z1208 u32 32)⟩,⟨Z2036,(R Z5363 u106 106),Z2036,Z2036⟩,⟨(R u117 Z2834 117),Z6801,(R u117 Z2834 117),(R u117 Z2834 117)⟩⟩,⟨⟨(R u65 Z431 65),(R (R Z4008 u14 14) u78 78),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨(R u27 Z1404 27),(R (R (R Z4865 u14 14) u78 78) u106 106),(R u27 Z1404 27),(R u27 Z1404 27)⟩,⟨(R Z2215 u47 47),Z5701,(R Z2215 u47 47),(R Z2215 u47 47)⟩,⟨(R u57 Z3002 57),(R (R Z7036 u64 64) u128 128),(R u57 Z3002 57),(R u57 Z3002 57)⟩⟩,⟨⟨(R u111 Z744 111),(R Z4182 u86 86),(R u111 Z744 111),(R u111 Z744 111)⟩,⟨(R u96 Z1646 96),(R Z5003 u15 15),(R u96 Z1646 96),(R u96 Z1646 96)⟩,⟨(R u111 Z2435 111),Z6102,(R u111 Z2435 111),(R u111 Z2435 111)⟩,⟨Z3331,(R (R Z7271 u64 64) u128 128),Z3331,Z3331⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z62 65) 68),Z3641,(R (R Z7556 u64 64) u128 128),(R u68 (R u65 Z62 65) 68)⟩,⟨(R u117 Z1069 117),(R Z4579 u106 106),(R u117 Z1069 117),(R u117 Z1069 117)⟩,⟨Z1945,(R Z5190 u86 86),Z1945,Z1945⟩,⟨(R Z2716 u114 114),Z6562,(R Z2716 u114 114),(R Z2716 u114 114)⟩⟩,⟨⟨(R Z302 u15 15),Z3835,Z7737,(R Z302 u15 15)⟩,⟨(R u121 Z1279 121),(R (R Z4777 u14 14) u78 78),(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨Z2066,Z5408,Z2066,Z2066⟩,⟨Z2891,(R (R Z6855 u64 64) u128 128),Z2891,Z2891⟩⟩,⟨⟨(R Z540 u91 91),(R (R Z4038 u14 14) u78 78),(R Z540 u91 91),(R Z540 u91 91)⟩,⟨Z1472,(R (R Z4896 u14 14) u78 78),Z1472,Z1472⟩,⟨Z2247,(R Z5770 u106 106),Z2247,Z2247⟩,⟨Z3072,Z7091,Z3072,Z3072⟩⟩,⟨⟨(R u96 Z790 96),Z4242,(R u96 Z790 96),(R u96 Z790 96)⟩,⟨(R u50 Z1720 50),(R Z5040 u15 15),(R u50 Z1720 50),(R u50 Z1720 50)⟩,⟨Z2467,Z6198,Z2467,Z2467⟩,⟨Z3382,(R (R Z7394 u64 64) u128 128),Z3382,Z3382⟩⟩⟩,⟨⟨⟨(R u4 Z150 4),Z3691,Z7599,(R u4 Z150 4)⟩,⟨Z1129,Z4663,Z1129,Z1129⟩,⟨Z1968,Z5232,Z1968,Z1968⟩,⟨(R u117 Z2744 117),(R (R Z6670 u64 64) u128 128),(R u117 Z2744 117),(R u117 Z2744 117)⟩⟩,⟨⟨(R u4 Z340 4),Z3876,(R (R Z7775 u64 64) u128 128),(R u4 Z340 4)⟩,⟨Z1314,(R (R Z4798 u14 14) u78 78),Z1314,Z1314⟩,⟨(R u121 (R u109 Z2121 109) 121),Z5541,(R u121 (R u109 Z2121 109) 121),(R u121 (R u109 Z2121 109) 121)⟩,⟨(R u57 Z2922 57),Z6934,(R u57 Z2922 57),(R u57 Z2922 57)⟩⟩,⟨⟨(R u68 Z574 68),(R Z4066 u15 15),(R u68 Z574 68),(R u68 Z574 68)⟩,⟨Z1509,(R Z4921 u15 15),Z1509,Z1509⟩,⟨(R Z2289 u106 106),Z5816,(R Z2289 u106 106),(R Z2289 u106 106)⟩,⟨Z3102,Z7137,Z3102,Z3102⟩⟩,⟨⟨Z864,Z4309,Z864,Z864⟩,⟨Z1805,(R Z5066 u86 86),Z1805,Z1805⟩,⟨Z2498,Z6322,Z2498,Z2498⟩,⟨Z3430,(R (R Z7443 u64 64) u128 128),Z3430,Z3430⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3539,Z7499,(R u1 Z9 1)⟩,⟨(R u4 Z973 4),Z4486,(R u4 Z973 4),(R u4 Z973 4)⟩,⟨(R u68 Z1853 68),(R Z5114 u86 86),(R u68 Z1853 68),(R u68 Z1853 68)⟩,⟨Z2659,Z6422,Z2659,Z2659⟩⟩,⟨⟨(R u68 Z171 68),Z3760,(R (R Z7677 u64 64) u128 128),(R u68 Z171 68)⟩,⟨Z1177,(R (R (R Z4740 u14 14) u15 15) u78 78),Z1177,Z1177⟩,⟨(R u111 Z2011 111),Z5311,(R u111 Z2011 111),(R u111 Z2011 111)⟩,⟨Z2806,(R (R Z6763 u64 64) u128 128),Z2806,Z2806⟩⟩,⟨⟨(R u1 Z392 1),(R (R Z3982 u14 14) u78 78),Z7833,(R u1 Z392 1)⟩,⟨(R u27 Z1347 27),(R (R (R Z4849 u14 14) u78 78) u106 106),(R u27 Z1347 27),(R u27 Z1347 27)⟩,⟨Z2160,(R Z5667 u106 106),Z2160,Z2160⟩,⟨(R u57 Z2952 57),Z6996,(R u57 Z2952 57),(R u57 Z2952 57)⟩⟩,⟨⟨(R u109 Z645 109),(R Z4147 u86 86),(R u109 Z645 109),(R u109 Z645 109)⟩,⟨Z1594,(R Z4975 u15 15),Z1594,Z1594⟩,⟨(R u109 Z2376 109),Z6022,(R u109 Z2376 109),(R u109 Z2376 109)⟩,⟨(R Z3209 u125 125),(R (R Z7226 u64 64) u128 128),(R Z3209 u125 125),(R Z3209 u125 125)⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3586,Z7526,(R u65 Z28 65)⟩,⟨(R u68 Z1012 68),Z4551,(R u68 Z1012 68),(R u68 Z1012 68)⟩,⟨(R u117 (R u109 Z1914 109) 117),(R Z5158 u86 86),(R u117 (R u109 Z1914 109) 117),(R u117 (R u109 Z1914 109) 117)⟩,⟨Z2684,(R (R Z6491 u64 64) u128 128),Z2684,Z2684⟩⟩,⟨⟨(R u65 Z218 65),Z3803,Z7708,(R u65 Z218 65)⟩,⟨Z1218,(R (R (R Z4761 u14 14) u78 78) u86 86),Z1218,Z1218⟩,⟨Z2052,(R Z5377 u106 106),Z2052,Z2052⟩,⟨(R u117 Z2844 117),Z6816,(R u117 Z2844 117),(R u117 Z2844 117)⟩⟩,⟨⟨(R Z461 u14 14),(R (R Z4014 u14 14) u78 78),(R Z461 u14 14),(R Z461 u14 14)⟩,⟨(R u96 Z1432 96),(R (R Z4871 u14 14) u78 78),(R u96 Z1432 96),(R u96 Z1432 96)⟩,⟨(R u111 Z2221 111),(R Z5710 u106 106),(R u111 Z2221 111),(R u111 Z2221 111)⟩,⟨(R u57 (R u27 Z3012 27) 57),(R (R Z7052 u64 64) u128 128),(R u57 (R u27 Z3012 27) 57),(R u57 (R u27 Z3012 27) 57)⟩⟩,⟨⟨Z748,Z4197,Z748,Z748⟩,⟨(R (R u96 Z1655 96) u128 128),(R (R Z5014 u15 15) u106 106),(R (R u96 Z1655 96) u128 128),(R (R u96 Z1655 96) u128 128)⟩,⟨(R u111 (R u109 Z2439 109) 111),Z6126,(R u111 (R u109 Z2439 109) 111),(R u111 (R u109 Z2439 109) 111)⟩,⟨Z3341,(R (R Z7289 u64 64) u128 128),Z3341,Z3341⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z89 1) 4),Z3651,(R (R Z7566 u64 64) u128 128),(R u4 (R u1 Z89 1) 4)⟩,⟨Z1084,Z4596,Z1084,Z1084⟩,⟨Z1951,Z5196,Z1951,Z1951⟩,⟨(R u53 Z2723 53),Z6594,(R u53 Z2723 53),(R u53 Z2723 53)⟩⟩,⟨⟨Z315,Z3841,(R (R Z7747 u64 64) u128 128),Z315⟩,⟨Z1290,(R (R Z4782 u14 14) u78 78),Z1290,Z1290⟩,⟨Z2071,Z5521,Z2071,Z2071⟩,⟨Z2901,(R (R Z6873 u64 64) u128 128),Z2901,Z2901⟩⟩,⟨⟨(R Z545 u91 91),(R (R Z4042 u14 14) u78 78),(R Z545 u91 91),(R Z545 u91 91)⟩,⟨Z1478,(R (R Z4900 u14 14) u78 78),Z1478,Z1478⟩,⟨Z2254,(R Z5784 u106 106),Z2254,Z2254⟩,⟨Z3076,Z7109,Z3076,Z3076⟩⟩,⟨⟨(R u96 Z804 96),Z4258,(R u96 Z804 96),(R u96 Z804 96)⟩,⟨Z1734,(R Z5050 u15 15),Z1734,Z1734⟩,⟨(R (R Z2477 u47 47) u64 64),Z6218,(R (R Z2477 u47 47) u64 64),(R (R Z2477 u47 47) u64 64)⟩,⟨Z3390,Z7402,Z3390,Z3390⟩⟩⟩,⟨⟨⟨(R u4 Z154 4),Z3710,(R (R Z7604 u64 64) u128 128),(R u4 Z154 4)⟩,⟨Z1135,Z4698,Z1135,Z1135⟩,⟨Z1972,Z5253,Z1972,Z1972⟩,⟨(R u117 Z2751 117),(R (R Z6686 u64 64) u128 128),(R u117 Z2751 117),(R u117 Z2751 117)⟩⟩,⟨⟨(R u4 Z347 4),Z3880,Z7789,(R u4 Z347 4)⟩,⟨Z1322,(R (R Z4817 u14 14) u78 78),Z1322,Z1322⟩,⟨(R u121 (R u109 Z2128 109) 121),(R Z5550 u106 106),(R u121 (R u109 Z2128 109) 121),(R u121 (R u109 Z2128 109) 121)⟩,⟨(R u121 Z2932 121),Z6946,(R u121 Z2932 121),(R u121 Z2932 121)⟩⟩,⟨⟨(R u68 Z583 68),(R Z4106 u15 15),(R u68 Z583 68),(R u68 Z583 68)⟩,⟨(R u96 Z1530 96),(R Z4928 u15 15),(R u96 Z1530 96),(R u96 Z1530 96)⟩,⟨Z2293,Z5849,Z2293,Z2293⟩,⟨(R u57 (R u53 Z3116 53) 57),(R (R Z7144 u64 64) u128 128),(R u57 (R u53 Z3116 53) 57),(R u57 (R u53 Z3116 53) 57)⟩⟩,⟨⟨(R (R Z913 u86 86) u114 114),Z4378,(R (R Z913 u86 86) u114 114),(R (R Z913 u86 86) u114 114)⟩,⟨Z1815,(R Z5076 u86 86),Z1815,Z1815⟩,⟨(R u121 (R u117 Z2551 117) 121),(R (R Z6346 u64 64) u128 128),(R u121 (R u117 Z2551 117) 121),(R u121 (R u117 Z2551 117) 121)⟩,⟨Z3446,(R (R Z7452 u64 64) u128 128),Z3446,Z3446⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3547,Z7510,(R u1 Z14 1)⟩,⟨(R u4 Z982 4),Z4504,(R u4 Z982 4),(R u4 Z982 4)⟩,⟨(R u68 Z1860 68),(R Z5134 u86 86),(R u68 Z1860 68),(R u68 Z1860 68)⟩,⟨Z2665,(R (R Z6446 u64 64) u128 128),Z2665,Z2665⟩⟩,⟨⟨Z175,Z3775,Z7688,Z175⟩,⟨Z1181,(R (R (R Z4746 u14 14) u15 15) u78 78),Z1181,Z1181⟩,⟨(R u111 Z2021 111),Z5336,(R u111 Z2021 111),(R u111 Z2021 111)⟩,⟨(R u53 Z2810 53),Z6787,(R u53 Z2810 53),(R u53 Z2810 53)⟩⟩,⟨⟨(R u65 Z415 65),(R (R Z3988 u14 14) u78 78),(R (R Z7845 u64 64) u128 128),(R u65 Z415 65)⟩,⟨(R u27 Z1363 27),(R (R Z4855 u14 14) u78 78),(R u27 Z1363 27),(R u27 Z1363 27)⟩,⟨Z2193,(R Z5671 u106 106),Z2193,Z2193⟩,⟨(R u57 Z2956 57),Z7007,(R u57 Z2956 57),(R u57 Z2956 57)⟩⟩,⟨⟨(R u111 Z735 111),(R Z4162 u86 86),(R u111 Z735 111),(R u111 Z735 111)⟩,⟨(R u96 Z1633 96),(R (R Z4992 u15 15) u106 106),(R u96 Z1633 96),(R u96 Z1633 96)⟩,⟨(R (R Z2400 u78 78) u106 106),Z6050,(R (R Z2400 u78 78) u106 106),(R (R Z2400 u78 78) u106 106)⟩,⟨(R (R Z3234 u47 47) u64 64),(R (R Z7247 u64 64) u128 128),(R (R Z3234 u47 47) u64 64),(R (R Z3234 u47 47) u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3594,Z7533,(R u65 Z32 65)⟩,⟨Z1023,(R Z4555 u106 106),Z1023,Z1023⟩,⟨Z1929,(R Z5164 u86 86),Z1929,Z1929⟩,⟨Z2699,Z6514,Z2699,Z2699⟩⟩,⟨⟨(R Z249 u14 14),Z3823,(R (R Z7726 u64 64) u128 128),(R Z249 u14 14)⟩,⟨Z1235,(R (R (R Z4766 u14 14) u78 78) u86 86),Z1235,Z1235⟩,⟨Z2057,(R Z5381 u106 106),Z2057,Z2057⟩,⟨(R u117 Z2848 117),Z6830,(R u117 Z2848 117),(R u117 Z2848 117)⟩⟩,⟨⟨(R Z487 u78 78),(R (R Z4024 u14 14) u78 78),(R Z487 u78 78),(R Z487 u78 78)⟩,⟨(R Z1444 u91 91),(R (R Z4875 u14 14) u78 78),(R Z1444 u91 91),(R Z1444 u91 91)⟩,⟨(R u111 Z2228 111),Z5737,(R u111 Z2228 111),(R u111 Z2228 111)⟩,⟨(R u121 Z3026 121),Z7072,(R u121 Z3026 121),(R u121 Z3026 121)⟩⟩,⟨⟨Z752,Z4210,Z752,Z752⟩,⟨Z1659,(R (R Z5019 u15 15) u106 106),Z1659,Z1659⟩,⟨(R u111 (R u109 Z2443 109) 111),Z6162,(R u111 (R u109 Z2443 109) 111),(R u111 (R u109 Z2443 109) 111)⟩,⟨Z3355,(R (R Z7342 u64 64) u128 128),Z3355,Z3355⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z115 65) 68),Z3677,Z7580,(R u68 (R u65 Z115 65) 68)⟩,⟨Z1091,Z4610,Z1091,Z1091⟩,⟨Z1959,Z5201,Z1959,Z1959⟩,⟨(R u53 Z2729 53),Z6630,(R u53 Z2729 53),(R u53 Z2729 53)⟩⟩,⟨⟨Z328,Z3860,(R (R Z7758 u64 64) u128 128),Z328⟩,⟨Z1300,(R (R Z4788 u14 14) u78 78),Z1300,Z1300⟩,⟨Z2077,Z5528,Z2077,Z2077⟩,⟨Z2908,Z6892,Z2908,Z2908⟩⟩,⟨⟨(R u4 Z554 4),(R (R Z4046 u14 14) u78 78),(R u4 Z554 4),(R u4 Z554 4)⟩,⟨(R Z1495 u125 125),(R (R Z4904 u15 15) u86 86),(R Z1495 u125 125),(R Z1495 u125 125)⟩,⟨Z2266,(R Z5788 u106 106),Z2266,Z2266⟩,⟨Z3088,Z7120,Z3088,Z3088⟩⟩,⟨⟨(R u1 Z819 1),(R Z4274 u106 106),(R u1 Z819 1),(R u1 Z819 1)⟩,⟨(R (R Z1764 u106 106) u114 114),(R Z5055 u15 15),(R (R Z1764 u106 106) u114 114),(R (R Z1764 u106 106) u114 114)⟩,⟨(R u111 Z2482 111),Z6254,(R u111 Z2482 111),(R u111 Z2482 111)⟩,⟨Z3417,Z7423,Z3417,Z3417⟩⟩⟩,⟨⟨⟨(R u68 Z159 68),Z3719,(R (R Z7626 u64 64) u128 128),(R u68 Z159 68)⟩,⟨Z1155,Z4708,Z1155,Z1155⟩,⟨Z1976,Z5266,Z1976,Z1976⟩,⟨(R u53 Z2755 53),Z6716,(R u53 Z2755 53),(R u53 Z2755 53)⟩⟩,⟨⟨(R u68 Z361 68),Z3884,Z7797,(R u68 Z361 68)⟩,⟨Z1329,(R (R Z4823 u14 14) u78 78),Z1329,Z1329⟩,⟨Z2143,Z5568,Z2143,Z2143⟩,⟨(R u121 Z2937 121),Z6957,(R u121 Z2937 121),(R u121 Z2937 121)⟩⟩,⟨⟨(R u68 Z590 68),(R Z4122 u86 86),(R u68 Z590 68),(R u68 Z590 68)⟩,⟨Z1553,(R Z4938 u15 15),Z1553,Z1553⟩,⟨(R u111 (R u109 Z2325 109) 111),Z5865,(R u111 (R u109 Z2325 109) 111),(R u111 (R u109 Z2325 109) 111)⟩,⟨(R Z3180 u64 64),(R (R Z7166 u64 64) u128 128),(R Z3180 u64 64),(R Z3180 u64 64)⟩⟩,⟨⟨Z917,Z4387,Z917,Z917⟩,⟨(R u4 Z1822 4),(R Z5081 u86 86),(R u4 Z1822 4),(R u4 Z1822 4)⟩,⟨(R u50 (R Z2582 u49 49) 50),Z6362,(R u50 (R Z2582 u49 49) 50),(R u50 (R Z2582 u49 49) 50)⟩,⟨Z3472,Z7462,Z3472,Z3472⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3568,Z7514,(R u65 Z20 65)⟩,⟨(R u4 Z989 4),Z4512,(R u4 Z989 4),(R u4 Z989 4)⟩,⟨Z1871,(R Z5141 u86 86),Z1871,Z1871⟩,⟨(R u50 Z2669 50),Z6458,(R u50 Z2669 50),(R u50 Z2669 50)⟩⟩,⟨⟨(R u1 Z187 1),Z3782,(R (R Z7696 u64 64) u128 128),(R u1 Z187 1)⟩,⟨Z1195,(R (R (R Z4750 u14 14) u15 15) u78 78),Z1195,Z1195⟩,⟨Z2031,Z5356,Z2031,Z2031⟩,⟨(R u53 Z2820 53),Z6797,(R u53 Z2820 53),(R u53 Z2820 53)⟩⟩,⟨⟨(R u65 Z424 65),(R (R Z3996 u14 14) u78 78),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R u27 Z1396 27),(R (R (R Z4859 u14 14) u78 78) u106 106),(R u27 Z1396 27),(R u27 Z1396 27)⟩,⟨(R Z2210 u47 47),Z5692,(R Z2210 u47 47),(R Z2210 u47 47)⟩,⟨(R (R Z2998 u106 106) u114 114),(R (R Z7021 u64 64) u128 128),(R (R Z2998 u106 106) u114 114),(R (R Z2998 u106 106) u114 114)⟩⟩,⟨⟨Z739,(R Z4172 u86 86),Z739,Z739⟩,⟨(R u96 Z1638 96),(R Z4998 u15 15),(R u96 Z1638 96),(R u96 Z1638 96)⟩,⟨(R u111 (R u109 Z2431 109) 111),Z6074,(R u111 (R u109 Z2431 109) 111),(R u111 (R u109 Z2431 109) 111)⟩,⟨Z3317,Z7257,Z3317,Z3317⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z36 1) 4),Z3620,Z7541,(R u4 (R u1 Z36 1) 4)⟩,⟨(R u117 Z1062 117),(R Z4570 u106 106),(R u117 Z1062 117),(R u117 Z1062 117)⟩,⟨Z1937,(R Z5184 u86 86),Z1937,Z1937⟩,⟨Z2710,Z6538,Z2710,Z2710⟩⟩,⟨⟨(R Z277 u86 86),Z3829,Z7733,(R Z277 u86 86)⟩,⟨(R u57 (R u27 Z1251 27) 57),(R (R Z4772 u14 14) u78 78),(R u57 (R u27 Z1251 27) 57),(R u57 (R u27 Z1251 27) 57)⟩,⟨Z2061,Z5398,Z2061,Z2061⟩,⟨(R Z2880 u64 64),(R (R Z6847 u64 64) u128 128),(R Z2880 u64 64),(R Z2880 u64 64)⟩⟩,⟨⟨(R (R Z492 u78 78) u106 106),(R (R Z4033 u14 14) u78 78),(R (R Z492 u78 78) u106 106),(R (R Z492 u78 78) u106 106)⟩,⟨Z1459,(R (R Z4887 u14 14) u78 78),Z1459,Z1459⟩,⟨Z2239,(R Z5758 u106 106),Z2239,Z2239⟩,⟨(R u121 Z3037 121),Z7086,(R u121 Z3037 121),(R u121 Z3037 121)⟩⟩,⟨⟨(R (R (R Z781 u14 14) u15 15) u32 32),Z4228,(R (R (R Z781 u14 14) u15 15) u32 32),(R (R (R Z781 u14 14) u15 15) u32 32)⟩,⟨(R u65 Z1694 65),(R Z5026 u15 15),(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨(R u111 Z2447 111),Z6182,(R u111 Z2447 111),(R u111 Z2447 111)⟩,⟨Z3373,(R (R Z7369 u64 64) u128 128),Z3373,Z3373⟩⟩⟩,⟨⟨⟨(R u4 Z143 4),Z3684,Z7588,(R u4 Z143 4)⟩,⟨Z1098,Z4620,Z1098,Z1098⟩,⟨Z1964,(R Z5225 u106 106),Z1964,Z1964⟩,⟨(R u117 Z2738 117),(R (R Z6650 u64 64) u128 128),(R u117 Z2738 117),(R u117 Z2738 117)⟩⟩,⟨⟨Z333,Z3868,(R (R Z7768 u64 64) u128 128),Z333⟩,⟨Z1308,(R (R Z4794 u14 14) u78 78),Z1308,Z1308⟩,⟨Z2081,Z5533,Z2081,Z2081⟩,⟨(R u57 Z2914 57),Z6907,(R u57 Z2914 57),(R u57 Z2914 57)⟩⟩,⟨⟨(R u4 Z561 4),(R (R Z4052 u15 15) u86 86),(R u4 Z561 4),(R u4 Z561 4)⟩,⟨(R Z1499 u125 125),(R (R (R Z4911 u15 15) u86 86) u106 106),(R Z1499 u125 125),(R Z1499 u125 125)⟩,⟨Z2276,Z5809,Z2276,Z2276⟩,⟨Z3098,(R (R Z7127 u64 64) u128 128),Z3098,Z3098⟩⟩,⟨⟨(R u65 Z849 65),Z4298,(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1788,(R Z5061 u86 86),Z1788,Z1788⟩,⟨(R u111 Z2489 111),Z6302,(R u111 Z2489 111),(R u111 Z2489 111)⟩,⟨Z3424,Z7434,Z3424,Z3424⟩⟩⟩,⟨⟨⟨(R u68 Z163 68),Z3726,Z7647,(R u68 Z163 68)⟩,⟨Z1161,Z4728,Z1161,Z1161⟩,⟨Z1984,Z5278,Z1984,Z1984⟩,⟨(R u53 (R u50 Z2759 50) 53),Z6725,(R u53 (R u50 Z2759 50) 53),(R u53 (R u50 Z2759 50) 53)⟩⟩,⟨⟨(R u68 Z371 68),Z3958,(R (R Z7807 u64 64) u128 128),(R u68 Z371 68)⟩,⟨Z1336,(R (R (R Z4839 u14 14) u78 78) u106 106),Z1336,Z1336⟩,⟨Z2150,Z5584,Z2150,Z2150⟩,⟨(R u121 Z2944 121),(R (R Z6970 u64 64) u128 128),(R u121 Z2944 121),(R u121 Z2944 121)⟩⟩,⟨⟨(R (R Z620 u14 14) u15 15),(R Z4128 u86 86),(R (R Z620 u14 14) u15 15),(R (R Z620 u14 14) u15 15)⟩,⟨(R u27 Z1571 27),(R Z4950 u15 15),(R u27 Z1571 27),(R u27 Z1571 27)⟩,⟨(R (R u109 Z2346 109) u125 125),Z5872,(R (R u109 Z2346 109) u125 125),(R (R u109 Z2346 109) u125 125)⟩,⟨(R Z3184 u64 64),Z7192,(R Z3184 u64 64),(R Z3184 u64 64)⟩⟩,⟨⟨Z950,Z4414,Z950,Z950⟩,⟨(R u4 Z1831 4),(R Z5087 u86 86),(R u4 Z1831 4),(R u4 Z1831 4)⟩,⟨Z2623,Z6378,Z2623,Z2623⟩,⟨Z3495,(R (R Z7478 u64 64) u128 128),Z3495,Z3495⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3531,Z7491,(R u1 Z5 1)⟩,⟨(R Z968 u91 91),Z4472,(R Z968 u91 91),(R Z968 u91 91)⟩,⟨(R u4 Z1838 4),(R Z5108 u86 86),(R u4 Z1838 4),(R u4 Z1838 4)⟩,⟨Z2648,Z6406,Z2648,Z2648⟩⟩,⟨⟨(R u68 Z168 68),Z3756,Z7661,(R u68 Z168 68)⟩,⟨Z1172,(R (R (R Z4735 u14 14) u15 15) u78 78),Z1172,Z1172⟩,⟨Z2007,Z5305,Z2007,Z2007⟩,⟨(R u117 Z2781 117),Z6742,(R u117 Z2781 117),(R u117 Z2781 117)⟩⟩,⟨⟨(R u68 Z379 68),(R (R (R Z3977 u14 14) u78 78) u86 86),(R (R Z7822 u64 64) u128 128),(R u68 Z379 68)⟩,⟨(R u27 Z1342 27),(R (R Z4846 u14 14) u78 78),(R u27 Z1342 27),(R u27 Z1342 27)⟩,⟨Z2156,Z5662,Z2156,Z2156⟩,⟨(R u57 Z2949 57),Z6990,(R u57 Z2949 57),(R u57 Z2949 57)⟩⟩,⟨⟨(R u109 Z640 109),(R Z4143 u86 86),(R u109 Z640 109),(R u109 Z640 109)⟩,⟨(R u96 Z1588 96),(R Z4970 u15 15),(R u96 Z1588 96),(R u96 Z1588 96)⟩,⟨Z2365,Z5990,Z2365,Z2365⟩,⟨(R (R Z3206 u125 125) u128 128),Z7217,(R (R Z3206 u125 125) u128 128),(R (R Z3206 u125 125) u128 128)⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),Z3582,Z7522,(R u65 Z25 65)⟩,⟨(R u68 Z1006 68),Z4540,(R u68 Z1006 68),(R u68 Z1006 68)⟩,⟨(R u117 (R u109 Z1905 109) 117),(R (R Z5154 u86 86) u106 106),(R u117 (R u109 Z1905 109) 117),(R u117 (R u109 Z1905 109) 117)⟩,⟨(R u50 Z2679 50),Z6474,(R u50 Z2679 50),(R u50 Z2679 50)⟩⟩,⟨⟨(R u65 Z212 65),Z3789,Z7703,(R u65 Z212 65)⟩,⟨(R u96 Z1213 96),(R (R (R Z4757 u14 14) u78 78) u86 86),(R u96 Z1213 96),(R u96 Z1213 96)⟩,⟨Z2038,Z5366,Z2038,Z2038⟩,⟨(R u117 Z2835 117),(R (R Z6805 u64 64) u128 128),(R u117 Z2835 117),(R u117 Z2835 117)⟩⟩,⟨⟨Z436,(R (R (R Z4009 u14 14) u78 78) u106 106),Z436,Z436⟩,⟨Z1409,(R (R (R Z4866 u14 14) u78 78) u106 106),Z1409,Z1409⟩,⟨(R u111 Z2216 111),Z5703,(R u111 Z2216 111),(R u111 Z2216 111)⟩,⟨(R u57 (R u27 Z3003 27) 57),Z7038,(R u57 (R u27 Z3003 27) 57),(R u57 (R u27 Z3003 27) 57)⟩⟩,⟨⟨Z745,(R Z4186 u86 86),Z745,Z745⟩,⟨(R u96 Z1649 96),(R Z5005 u15 15),(R u96 Z1649 96),(R u96 Z1649 96)⟩,⟨(R u111 Z2436 111),Z6110,(R u111 Z2436 111),(R u111 Z2436 111)⟩,⟨Z3335,Z7273,Z3335,Z3335⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z63 65) 68),Z3642,(R (R Z7560 u64 64) u128 128),(R u68 (R u65 Z63 65) 68)⟩,⟨(R Z1070 u86 86),(R Z4580 u106 106),(R Z1070 u86 86),(R Z1070 u86 86)⟩,⟨Z1946,(R Z5191 u86 86),Z1946,Z1946⟩,⟨Z2717,(R (R Z6566 u64 64) u128 128),Z2717,Z2717⟩⟩,⟨⟨(R Z303 u15 15),Z3837,Z7739,(R Z303 u15 15)⟩,⟨(R u121 Z1280 121),(R (R Z4779 u14 14) u78 78),(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨Z2067,Z5411,Z2067,Z2067⟩,⟨Z2892,Z6861,Z2892,Z2892⟩⟩,⟨⟨Z541,(R (R Z4039 u14 14) u78 78),Z541,Z541⟩,⟨Z1473,(R (R Z4897 u14 14) u78 78),Z1473,Z1473⟩,⟨Z2248,(R Z5772 u106 106),Z2248,Z2248⟩,⟨(R Z3073 u64 64),(R (R Z7094 u64 64) u128 128),(R Z3073 u64 64),(R Z3073 u64 64)⟩⟩,⟨⟨(R u96 Z792 96),Z4246,(R u96 Z792 96),(R u96 Z792 96)⟩,⟨Z1723,(R Z5041 u15 15),Z1723,Z1723⟩,⟨Z2469,Z6206,Z2469,Z2469⟩,⟨Z3384,(R (R Z7397 u64 64) u128 128),Z3384,Z3384⟩⟩⟩,⟨⟨⟨(R u4 Z151 4),Z3692,Z7600,(R u4 Z151 4)⟩,⟨Z1130,Z4672,Z1130,Z1130⟩,⟨Z1969,Z5233,Z1969,Z1969⟩,⟨(R u117 Z2745 117),(R (R Z6671 u64 64) u128 128),(R u117 Z2745 117),(R u117 Z2745 117)⟩⟩,⟨⟨(R u4 Z341 4),Z3877,Z7777,(R u4 Z341 4)⟩,⟨Z1315,(R (R Z4814 u14 14) u78 78),Z1315,Z1315⟩,⟨(R u121 Z2123 121),(R Z5544 u106 106),(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨(R u57 Z2928 57),Z6936,(R u57 Z2928 57),(R u57 Z2928 57)⟩⟩,⟨⟨(R u68 Z577 68),(R (R Z4082 u15 15) u106 106),(R u68 Z577 68),(R u68 Z577 68)⟩,⟨Z1518,(R Z4925 u15 15),Z1518,Z1518⟩,⟨(R Z2290 u106 106),Z5845,(R Z2290 u106 106),(R Z2290 u106 106)⟩,⟨(R Z3103 u128 128),Z7138,(R Z3103 u128 128),(R Z3103 u128 128)⟩⟩,⟨⟨(R u50 Z879 50),Z4310,(R u50 Z879 50),(R u50 Z879 50)⟩,⟨Z1808,(R Z5071 u86 86),Z1808,Z1808⟩,⟨(R Z2506 u128 128),Z6326,(R Z2506 u128 128),(R Z2506 u128 128)⟩,⟨Z3441,Z7444,Z3441,Z3441⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z10 1),Z3540,(R (R Z7500 u64 64) u128 128),(R u1 Z10 1)⟩,⟨(R u4 Z976 4),Z4494,(R u4 Z976 4),(R u4 Z976 4)⟩,⟨(R u68 Z1854 68),(R (R Z5128 u86 86) u106 106),(R u68 Z1854 68),(R u68 Z1854 68)⟩,⟨Z2660,Z6430,Z2660,Z2660⟩⟩,⟨⟨(R u68 Z172 68),Z3761,(R (R Z7681 u64 64) u128 128),(R u68 Z172 68)⟩,⟨Z1178,(R (R (R (R Z4741 u14 14) u15 15) u78 78) u106 106),Z1178,Z1178⟩,⟨(R u111 Z2012 111),Z5312,(R u111 Z2012 111),(R u111 Z2012 111)⟩,⟨(R u53 Z2807 53),(R (R Z6778 u64 64) u128 128),(R u53 Z2807 53),(R u53 Z2807 53)⟩⟩,⟨⟨(R u1 Z395 1),(R (R Z3984 u14 14) u78 78),(R (R Z7836 u64 64) u128 128),(R u1 Z395 1)⟩,⟨(R u27 Z1349 27),(R (R Z4850 u14 14) u78 78),(R u27 Z1349 27),(R u27 Z1349 27)⟩,⟨Z2161,(R Z5668 u106 106),Z2161,Z2161⟩,⟨(R u57 Z2953 57),Z6997,(R u57 Z2953 57),(R u57 Z2953 57)⟩⟩,⟨⟨(R Z646 u78 78),(R (R Z4150 u86 86) u106 106),(R Z646 u78 78),(R Z646 u78 78)⟩,⟨Z1595,(R Z4976 u15 15),Z1595,Z1595⟩,⟨(R u109 Z2377 109),(R (R Z6026 u64 64) u128 128),(R u109 Z2377 109),(R u109 Z2377 109)⟩,⟨Z3211,(R (R Z7237 u64 64) u128 128),Z3211,Z3211⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3589,(R (R Z7530 u64 64) u128 128),(R u65 Z29 65)⟩,⟨(R u68 Z1013 68),Z4552,(R u68 Z1013 68),(R u68 Z1013 68)⟩,⟨(R u117 (R u109 Z1917 109) 117),(R Z5161 u86 86),(R u117 (R u109 Z1917 109) 117),(R u117 (R u109 Z1917 109) 117)⟩,⟨Z2691,Z6494,Z2691,Z2691⟩⟩,⟨⟨(R u65 Z219 65),Z3806,(R (R Z7711 u64 64) u128 128),(R u65 Z219 65)⟩,⟨(R u96 Z1226 96),(R (R (R Z4763 u14 14) u78 78) u86 86),(R u96 Z1226 96),(R u96 Z1226 96)⟩,⟨Z2053,(R Z5378 u106 106),Z2053,Z2053⟩,⟨(R u117 Z2845 117),(R (R Z6817 u64 64) u128 128),(R u117 Z2845 117),(R u117 Z2845 117)⟩⟩,⟨⟨(R Z462 u14 14),(R (R Z4016 u14 14) u78 78),(R Z462 u14 14),(R Z462 u14 14)⟩,⟨(R u96 Z1433 96),(R (R Z4872 u14 14) u78 78),(R u96 Z1433 96),(R u96 Z1433 96)⟩,⟨(R u111 Z2222 111),(R Z5715 u106 106),(R u111 Z2222 111),(R u111 Z2222 111)⟩,⟨(R u57 Z3013 57),(R (R Z7067 u64 64) u128 128),(R u57 Z3013 57),(R u57 Z3013 57)⟩⟩,⟨⟨(R u111 Z749 111),Z4198,(R u111 Z749 111),(R u111 Z749 111)⟩,⟨(R (R u96 Z1656 96) u128 128),(R (R Z5016 u15 15) u106 106),(R (R u96 Z1656 96) u128 128),(R (R u96 Z1656 96) u128 128)⟩,⟨(R u111 (R u109 Z2440 109) 111),Z6130,(R u111 (R u109 Z2440 109) 111),(R u111 (R u109 Z2440 109) 111)⟩,⟨Z3351,(R (R Z7292 u64 64) u128 128),Z3351,Z3351⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z90 1) 4),Z3671,Z7576,(R u4 (R u1 Z90 1) 4)⟩,⟨Z1087,Z4602,Z1087,Z1087⟩,⟨Z1954,Z5197,Z1954,Z1954⟩,⟨(R u53 Z2724 53),(R (R Z6598 u64 64) u128 128),(R u53 Z2724 53),(R u53 Z2724 53)⟩⟩,⟨⟨Z317,Z3854,Z7749,Z317⟩,⟨Z1291,(R (R Z4783 u14 14) u78 78),Z1291,Z1291⟩,⟨Z2072,(R Z5522 u106 106),Z2072,Z2072⟩,⟨Z2904,(R (R Z6877 u64 64) u128 128),Z2904,Z2904⟩⟩,⟨⟨Z546,(R (R Z4043 u14 14) u78 78),Z546,Z546⟩,⟨Z1479,(R (R Z4901 u14 14) u78 78),Z1479,Z1479⟩,⟨Z2255,(R Z5785 u106 106),Z2255,Z2255⟩,⟨(R Z3078 u64 64),Z7112,(R Z3078 u64 64),(R Z3078 u64 64)⟩⟩,⟨⟨(R Z806 u78 78),Z4266,(R Z806 u78 78),(R Z806 u78 78)⟩,⟨(R Z1760 u106 106),(R Z5052 u15 15),(R Z1760 u106 106),(R Z1760 u106 106)⟩,⟨(R (R Z2478 u47 47) u64 64),Z6226,(R (R Z2478 u47 47) u64 64),(R (R Z2478 u47 47) u64 64)⟩,⟨Z3412,Z7403,Z3412,Z3412⟩⟩⟩,⟨⟨⟨(R u4 Z155 4),Z3712,(R (R Z7611 u64 64) u128 128),(R u4 Z155 4)⟩,⟨Z1137,Z4700,Z1137,Z1137⟩,⟨Z1973,Z5256,Z1973,Z1973⟩,⟨(R (R u117 Z2752 117) u125 125),Z6694,(R (R u117 Z2752 117) u125 125),(R (R u117 Z2752 117) u125 125)⟩⟩,⟨⟨(R u4 Z351 4),Z3881,(R (R Z7790 u64 64) u128 128),(R u4 Z351 4)⟩,⟨Z1325,(R (R Z4819 u14 14) u78 78),Z1325,Z1325⟩,⟨Z2138,Z5555,Z2138,Z2138⟩,⟨(R u121 Z2933 121),Z6949,(R u121 Z2933 121),(R u121 Z2933 121)⟩⟩,⟨⟨(R u68 Z586 68),(R Z4113 u15 15),(R u68 Z586 68),(R u68 Z586 68)⟩,⟨Z1533,(R Z4930 u15 15),Z1533,Z1533⟩,⟨(R Z2294 u106 106),Z5851,(R Z2294 u106 106),(R Z2294 u106 106)⟩,⟨(R u57 (R u53 Z3123 53) 57),Z7146,(R u57 (R u53 Z3123 53) 57),(R u57 (R u53 Z3123 53) 57)⟩⟩,⟨⟨(R Z914 u114 114),(R Z4382 u106 106),(R Z914 u114 114),(R Z914 u114 114)⟩,⟨Z1816,(R Z5077 u86 86),Z1816,Z1816⟩,⟨(R u50 Z2574 50),Z6350,(R u50 Z2574 50),(R u50 Z2574 50)⟩,⟨Z3469,Z7453,Z3469,Z3469⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3550,(R (R Z7511 u64 64) u128 128),(R u1 Z15 1)⟩,⟨(R u4 Z984 4),Z4505,(R u4 Z984 4),(R u4 Z984 4)⟩,⟨(R u68 Z1862 68),(R Z5136 u86 86),(R u68 Z1862 68),(R u68 Z1862 68)⟩,⟨Z2666,(R (R Z6447 u64 64) u128 128),Z2666,Z2666⟩⟩,⟨⟨(R u1 Z176 1),Z3776,Z7689,(R u1 Z176 1)⟩,⟨Z1182,(R (R (R Z4747 u14 14) u15 15) u78 78),Z1182,Z1182⟩,⟨(R u111 Z2023 111),Z5339,(R u111 Z2023 111),(R u111 Z2023 111)⟩,⟨(R u53 Z2817 53),Z6789,(R u53 Z2817 53),(R u53 Z2817 53)⟩⟩,⟨⟨(R u65 Z418 65),(R (R Z3993 u14 14) u78 78),(R (R Z7851 u64 64) u128 128),(R u65 Z418 65)⟩,⟨(R u27 Z1364 27),(R (R Z4856 u14 14) u78 78),(R u27 Z1364 27),(R u27 Z1364 27)⟩,⟨Z2198,Z5675,Z2198,Z2198⟩,⟨(R u121 Z2973 121),(R (R Z7008 u64 64) u128 128),(R u121 Z2973 121),(R u121 Z2973 121)⟩⟩,⟨⟨Z736,(R Z4164 u86 86),Z736,Z736⟩,⟨(R u96 Z1634 96),(R Z4993 u15 15),(R u96 Z1634 96),(R u96 Z1634 96)⟩,⟨(R u111 (R u109 Z2428 109) 111),Z6054,(R u111 (R u109 Z2428 109) 111),(R u111 (R u109 Z2428 109) 111)⟩,⟨(R (R Z3235 u47 47) u64 64),Z7248,(R (R Z3235 u47 47) u64 64),(R (R Z3235 u47 47) u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3596,Z7537,(R u65 Z33 65)⟩,⟨(R u53 Z1027 53),(R Z4556 u106 106),(R u53 Z1027 53),(R u53 Z1027 53)⟩,⟨Z1931,(R Z5173 u86 86),Z1931,Z1931⟩,⟨Z2700,Z6526,Z2700,Z2700⟩⟩,⟨⟨(R Z250 u14 14),Z3826,Z7728,(R Z250 u14 14)⟩,⟨(R u57 (R u27 Z1239 27) 57),(R (R (R Z4767 u14 14) u78 78) u86 86),(R u57 (R u27 Z1239 27) 57),(R u57 (R u27 Z1239 27) 57)⟩,⟨Z2058,Z5383,Z2058,Z2058⟩,⟨Z2859,Z6833,Z2859,Z2859⟩⟩,⟨⟨(R (R Z488 u78 78) u106 106),(R (R Z4029 u14 14) u78 78),(R (R Z488 u78 78) u106 106),(R (R Z488 u78 78) u106 106)⟩,⟨Z1447,(R (R Z4884 u14 14) u78 78),Z1447,Z1447⟩,⟨(R u111 Z2232 111),Z5745,(R u111 Z2232 111),(R u111 Z2232 111)⟩,⟨(R u121 Z3027 121),Z7073,(R u121 Z3027 121),(R u121 Z3027 121)⟩⟩,⟨⟨Z758,(R Z4214 u106 106),Z758,Z758⟩,⟨(R u1 Z1663 1),(R (R Z5020 u15 15) u106 106),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R u111 Z2444 111),(R (R Z6166 u64 64) u128 128),(R u111 Z2444 111),(R u111 Z2444 111)⟩,⟨Z3357,Z7344,Z3357,Z3357⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z116 65) 68),Z3680,Z7584,(R u68 (R u65 Z116 65) 68)⟩,⟨Z1092,Z4611,Z1092,Z1092⟩,⟨Z1961,Z5203,Z1961,Z1961⟩,⟨(R u53 Z2735 53),Z6634,(R u53 Z2735 53),(R u53 Z2735 53)⟩⟩,⟨⟨Z329,Z3861,Z7759,Z329⟩,⟨Z1302,(R (R (R Z4789 u14 14) u78 78) u106 106),Z1302,Z1302⟩,⟨Z2078,Z5530,Z2078,Z2078⟩,⟨(R Z2909 u128 128),Z6895,(R Z2909 u128 128),(R Z2909 u128 128)⟩⟩,⟨⟨(R u4 Z555 4),(R (R Z4047 u14 14) u78 78),(R u4 Z555 4),(R u4 Z555 4)⟩,⟨(R Z1496 u125 125),(R (R Z4905 u15 15) u86 86),(R Z1496 u125 125),(R Z1496 u125 125)⟩,⟨Z2267,Z5797,Z2267,Z2267⟩,⟨Z3092,Z7122,Z3092,Z3092⟩⟩,⟨⟨(R u65 Z840 65),Z4277,(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z1765,(R Z5056 u15 15),Z1765,Z1765⟩,⟨(R u111 Z2484 111),(R (R Z6290 u64 64) u128 128),(R u111 Z2484 111),(R u111 Z2484 111)⟩,⟨Z3418,Z7428,Z3418,Z3418⟩⟩⟩,⟨⟨⟨(R u68 Z160 68),Z3721,(R (R Z7632 u64 64) u128 128),(R u68 Z160 68)⟩,⟨Z1156,Z4714,Z1156,Z1156⟩,⟨Z1977,Z5267,Z1977,Z1977⟩,⟨(R u53 Z2756 53),Z6717,(R u53 Z2756 53),(R u53 Z2756 53)⟩⟩,⟨⟨(R u68 Z365 68),Z3885,Z7801,(R u68 Z365 68)⟩,⟨Z1330,(R (R Z4824 u14 14) u78 78),Z1330,Z1330⟩,⟨Z2145,Z5571,Z2145,Z2145⟩,⟨(R u121 Z2938 121),(R (R Z6958 u64 64) u128 128),(R u121 Z2938 121),(R u121 Z2938 121)⟩⟩,⟨⟨(R u68 Z592 68),(R Z4124 u86 86),(R u68 Z592 68),(R u68 Z592 68)⟩,⟨(R u27 Z1564 27),(R Z4940 u15 15),(R u27 Z1564 27),(R u27 Z1564 27)⟩,⟨(R u109 Z2328 109),Z5867,(R u109 Z2328 109),(R u109 Z2328 109)⟩,⟨(R Z3181 u64 64),(R (R Z7169 u64 64) u128 128),(R Z3181 u64 64),(R Z3181 u64 64)⟩⟩,⟨⟨(R u27 Z926 27),Z4402,(R u27 Z926 27),(R u27 Z926 27)⟩,⟨(R u4 Z1825 4),(R Z5083 u86 86),(R u4 Z1825 4),(R u4 Z1825 4)⟩,⟨(R u50 (R Z2584 u49 49) 50),Z6366,(R u50 (R Z2584 u49 49) 50),(R u50 (R Z2584 u49 49) 50)⟩,⟨Z3475,Z7464,Z3475,Z3475⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3570,Z7516,(R u65 Z21 65)⟩,⟨(R u4 Z990 4),(R Z4514 u106 106),(R u4 Z990 4),(R u4 Z990 4)⟩,⟨(R u53 Z1874 53),(R (R Z5148 u86 86) u106 106),(R u53 Z1874 53),(R u53 Z1874 53)⟩,⟨(R u50 Z2670 50),Z6462,(R u50 Z2670 50),(R u50 Z2670 50)⟩⟩,⟨⟨(R u65 Z202 65),Z3783,Z7697,(R u65 Z202 65)⟩,⟨Z1198,(R (R (R Z4751 u14 14) u78 78) u86 86),Z1198,Z1198⟩,⟨Z2032,Z5358,Z2032,Z2032⟩,⟨(R u53 Z2821 53),Z6798,(R u53 Z2821 53),(R u53 Z2821 53)⟩⟩,⟨⟨(R u65 Z427 65),(R (R Z4001 u14 14) u78 78),(R u65 Z427 65),(R u65 Z427 65)⟩,⟨(R u27 Z1397 27),(R (R (R Z4861 u14 14) u78 78) u106 106),(R u27 Z1397 27),(R u27 Z1397 27)⟩,⟨(R Z2212 u47 47),Z5698,(R Z2212 u47 47),(R Z2212 u47 47)⟩,⟨Z2999,(R (R Z7026 u64 64) u128 128),Z2999,Z2999⟩⟩,⟨⟨(R u111 Z740 111),(R Z4174 u86 86),(R u111 Z740 111),(R u111 Z740 111)⟩,⟨(R u96 Z1640 96),(R Z4999 u15 15),(R u96 Z1640 96),(R u96 Z1640 96)⟩,⟨(R u111 Z2432 111),Z6078,(R u111 Z2432 111),(R u111 Z2432 111)⟩,⟨Z3319,Z7259,Z3319,Z3319⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z37 1) 4),Z3633,Z7542,(R u4 (R u1 Z37 1) 4)⟩,⟨(R u117 Z1064 117),(R Z4572 u106 106),(R u117 Z1064 117),(R u117 Z1064 117)⟩,⟨Z1939,(R Z5185 u86 86),Z1939,Z1939⟩,⟨(R Z2713 u114 114),Z6542,(R Z2713 u114 114),(R Z2713 u114 114)⟩⟩,⟨⟨(R (R Z279 u78 78) u86 86),Z3830,Z7734,(R (R Z279 u78 78) u86 86)⟩,⟨(R u121 Z1268 121),(R (R Z4773 u14 14) u78 78),(R u121 Z1268 121),(R u121 Z1268 121)⟩,⟨Z2062,Z5399,Z2062,Z2062⟩,⟨(R Z2881 u64 64),Z6848,(R Z2881 u64 64),(R Z2881 u64 64)⟩⟩,⟨⟨(R Z515 u15 15),(R (R Z4034 u14 14) u78 78),(R Z515 u15 15),(R Z515 u15 15)⟩,⟨Z1469,(R (R Z4888 u14 14) u78 78),Z1469,Z1469⟩,⟨Z2242,(R Z5759 u106 106),Z2242,Z2242⟩,⟨(R u121 Z3039 121),Z7087,(R u121 Z3039 121),(R u121 Z3039 121)⟩⟩,⟨⟨(R (R (R Z782 u14 14) u15 15) u32 32),Z4234,(R (R (R Z782 u14 14) u15 15) u32 32),(R (R (R Z782 u14 14) u15 15) u32 32)⟩,⟨(R u65 Z1698 65),(R Z5027 u15 15),(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨(R u111 Z2452 111),Z6186,(R u111 Z2452 111),(R u111 Z2452 111)⟩,⟨Z3375,(R (R Z7376 u64 64) u128 128),Z3375,Z3375⟩⟩⟩,⟨⟨⟨(R u4 Z146 4),Z3686,Z7589,(R u4 Z146 4)⟩,⟨Z1099,Z4656,Z1099,Z1099⟩,⟨Z1965,Z5226,Z1965,Z1965⟩,⟨(R u117 Z2740 117),Z6654,(R u117 Z2740 117),(R u117 Z2740 117)⟩⟩,⟨⟨Z334,Z3873,Z7771,Z334⟩,⟨Z1310,(R (R Z4795 u14 14) u78 78),Z1310,Z1310⟩,⟨Z2082,Z5535,Z2082,Z2082⟩,⟨(R u57 Z2917 57),Z6910,(R u57 Z2917 57),(R u57 Z2917 57)⟩⟩,⟨⟨(R u4 Z563 4),(R Z4054 u15 15),(R u4 Z563 4),(R u4 Z563 4)⟩,⟨Z1500,(R (R Z4914 u15 15) u86 86),Z1500,Z1500⟩,⟨Z2278,Z5813,Z2278,Z2278⟩,⟨(R Z3099 u128 128),Z7128,(R Z3099 u128 128),(R Z3099 u128 128)⟩⟩,⟨⟨(R u65 Z851 65),Z4302,(R u65 Z851 65),(R u65 Z851 65)⟩,⟨Z1789,(R Z5062 u86 86),Z1789,Z1789⟩,⟨Z2491,Z6306,Z2491,Z2491⟩,⟨Z3425,Z7435,Z3425,Z3425⟩⟩⟩,⟨⟨⟨(R u68 Z164 68),Z3727,(R (R Z7651 u64 64) u128 128),(R u68 Z164 68)⟩,⟨Z1162,Z4730,Z1162,Z1162⟩,⟨Z1990,Z5281,Z1990,Z1990⟩,⟨(R u53 (R u50 Z2760 50) 53),(R (R Z6730 u64 64) u128 128),(R u53 (R u50 Z2760 50) 53),(R u53 (R u50 Z2760 50) 53)⟩⟩,⟨⟨(R u68 Z372 68),Z3967,(R (R Z7811 u64 64) u128 128),(R u68 Z372 68)⟩,⟨Z1337,(R (R Z4840 u14 14) u78 78),Z1337,Z1337⟩,⟨Z2151,Z5585,Z2151,Z2151⟩,⟨(R (R u121 Z2945 121) u125 125),Z6976,(R (R u121 Z2945 121) u125 125),(R (R u121 Z2945 121) u125 125)⟩⟩,⟨⟨(R (R (R Z621 u14 14) u15 15) u45 45),(R Z4133 u86 86),(R (R (R Z621 u14 14) u15 15) u45 45),(R (R (R Z621 u14 14) u15 15) u45 45)⟩,⟨(R u96 Z1581 96),(R Z4951 u15 15),(R u96 Z1581 96),(R u96 Z1581 96)⟩,⟨Z2348,Z5962,Z2348,Z2348⟩,⟨Z3202,(R (R Z7201 u64 64) u128 128),Z3202,Z3202⟩⟩,⟨⟨Z956,Z4417,Z956,Z956⟩,⟨(R u4 Z1833 4),(R Z5103 u86 86),(R u4 Z1833 4),(R u4 Z1833 4)⟩,⟨(R Z2634 u49 49),Z6394,(R Z2634 u49 49),(R Z2634 u49 49)⟩,⟨Z3501,(R (R Z7482 u64 64) u128 128),Z3501,Z3501⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3534,Z7492,(R u1 Z7 1)⟩,⟨(R Z969 u91 91),(R Z4474 u106 106),(R Z969 u91 91),(R Z969 u91 91)⟩,⟨(R u68 Z1848 68),(R Z5111 u86 86),(R u68 Z1848 68),(R u68 Z1848 68)⟩,⟨Z2649,Z6410,Z2649,Z2649⟩⟩,⟨⟨(R u68 Z169 68),Z3758,(R (R Z7666 u64 64) u128 128),(R u68 Z169 68)⟩,⟨Z1174,(R (R (R Z4737 u14 14) u15 15) u78 78),Z1174,Z1174⟩,⟨(R u111 Z2008 111),Z5306,(R u111 Z2008 111),(R u111 Z2008 111)⟩,⟨(R u117 Z2782 117),(R (R Z6747 u64 64) u128 128),(R u117 Z2782 117),(R u117 Z2782 117)⟩⟩,⟨⟨Z384,(R (R (R Z3978 u14 14) u78 78) u86 86),(R (R Z7826 u64 64) u128 128),Z384⟩,⟨(R u27 Z1344 27),(R (R Z4847 u14 14) u78 78),(R u27 Z1344 27),(R u27 Z1344 27)⟩,⟨Z2157,(R Z5663 u106 106),Z2157,Z2157⟩,⟨(R u57 Z2950 57),(R (R Z6991 u64 64) u128 128),(R u57 Z2950 57),(R u57 Z2950 57)⟩⟩,⟨⟨(R u109 Z641 109),(R Z4144 u86 86),(R u109 Z641 109),(R u109 Z641 109)⟩,⟨(R u96 Z1589 96),(R Z4972 u15 15),(R u96 Z1589 96),(R u96 Z1589 96)⟩,⟨(R (R Z2370 u14 14) u45 45),Z5994,(R (R Z2370 u14 14) u45 45),(R (R Z2370 u14 14) u45 45)⟩,⟨(R (R Z3207 u125 125) u128 128),Z7223,(R (R Z3207 u125 125) u128 128),(R (R Z3207 u125 125) u128 128)⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3583,Z7523,(R u65 Z26 65)⟩,⟨(R u68 Z1008 68),Z4542,(R u68 Z1008 68),(R u68 Z1008 68)⟩,⟨(R u117 Z1907 117),(R (R Z5155 u86 86) u106 106),(R u117 Z1907 117),(R u117 Z1907 117)⟩,⟨(R u50 Z2680 50),Z6486,(R u50 Z2680 50),(R u50 Z2680 50)⟩⟩,⟨⟨(R u65 Z213 65),Z3799,(R (R Z7704 u64 64) u128 128),(R u65 Z213 65)⟩,⟨(R u96 Z1216 96),(R (R (R (R Z4758 u14 14) u78 78) u86 86) u106 106),(R u96 Z1216 96),(R u96 Z1216 96)⟩,⟨Z2044,Z5369,Z2044,Z2044⟩,⟨(R u117 Z2836 117),Z6809,(R u117 Z2836 117),(R u117 Z2836 117)⟩⟩,⟨⟨Z440,(R (R (R Z4010 u14 14) u78 78) u106 106),Z440,Z440⟩,⟨(R Z1420 u32 32),(R (R (R Z4867 u14 14) u78 78) u106 106),(R Z1420 u32 32),(R Z1420 u32 32)⟩,⟨Z2219,Z5704,Z2219,Z2219⟩,⟨(R u57 Z3010 57),Z7042,(R u57 Z3010 57),(R u57 Z3010 57)⟩⟩,⟨⟨(R u111 Z746 111),(R Z4188 u86 86),(R u111 Z746 111),(R u111 Z746 111)⟩,⟨(R u96 Z1653 96),(R Z5010 u15 15),(R u96 Z1653 96),(R u96 Z1653 96)⟩,⟨(R u111 Z2437 111),Z6114,(R u111 Z2437 111),(R u111 Z2437 111)⟩,⟨Z3337,(R (R Z7277 u64 64) u128 128),Z3337,Z3337⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z64 65) 68),Z3645,Z7562,(R u68 (R u65 Z64 65) 68)⟩,⟨Z1077,(R Z4582 u106 106),Z1077,Z1077⟩,⟨Z1949,(R Z5192 u86 86),Z1949,Z1949⟩,⟨(R Z2718 u114 114),(R (R Z6567 u64 64) u128 128),(R Z2718 u114 114),(R Z2718 u114 114)⟩⟩,⟨⟨Z304,Z3839,(R (R Z7740 u64 64) u128 128),Z304⟩,⟨(R Z1282 u91 91),(R (R Z4780 u14 14) u78 78),(R Z1282 u91 91),(R Z1282 u91 91)⟩,⟨Z2068,Z5414,Z2068,Z2068⟩,⟨Z2895,(R (R Z6862 u64 64) u128 128),Z2895,Z2895⟩⟩,⟨⟨(R Z543 u91 91),(R (R Z4040 u14 14) u78 78),(R Z543 u91 91),(R Z543 u91 91)⟩,⟨Z1474,(R (R Z4898 u14 14) u78 78),Z1474,Z1474⟩,⟨Z2249,(R Z5773 u106 106),Z2249,Z2249⟩,⟨(R Z3074 u64 64),Z7098,(R Z3074 u64 64),(R Z3074 u64 64)⟩⟩,⟨⟨(R u96 Z794 96),Z4250,(R u96 Z794 96),(R u96 Z794 96)⟩,⟨(R u50 Z1726 50),(R Z5047 u15 15),(R u50 Z1726 50),(R u50 Z1726 50)⟩,⟨Z2472,Z6210,Z2472,Z2472⟩,⟨Z3385,Z7400,Z3385,Z3385⟩⟩⟩,⟨⟨⟨(R u4 Z152 4),Z3696,Z7601,(R u4 Z152 4)⟩,⟨Z1132,Z4694,Z1132,Z1132⟩,⟨Z1970,(R Z5248 u106 106),Z1970,Z1970⟩,⟨(R u117 Z2747 117),Z6674,(R u117 Z2747 117),(R u117 Z2747 117)⟩⟩,⟨⟨(R u4 Z345 4),Z3878,Z7783,(R u4 Z345 4)⟩,⟨Z1316,(R (R Z4815 u14 14) u78 78),Z1316,Z1316⟩,⟨(R u121 Z2125 121),(R Z5547 u106 106),(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨(R u57 (R Z2929 u49 49) 57),Z6940,(R u57 (R Z2929 u49 49) 57),(R u57 (R Z2929 u49 49) 57)⟩⟩,⟨⟨(R u68 Z580 68),(R (R Z4084 u15 15) u106 106),(R u68 Z580 68),(R u68 Z580 68)⟩,⟨(R (R Z1521 u14 14) u32 32),(R Z4926 u15 15),(R (R Z1521 u14 14) u32 32),(R (R Z1521 u14 14) u32 32)⟩,⟨(R Z2291 u106 106),Z5846,(R Z2291 u106 106),(R Z2291 u106 106)⟩,⟨(R Z3104 u128 128),Z7139,(R Z3104 u128 128),(R Z3104 u128 128)⟩⟩,⟨⟨(R u50 Z882 50),Z4312,(R u50 Z882 50),(R u50 Z882 50)⟩,⟨Z1813,(R Z5072 u86 86),Z1813,Z1813⟩,⟨(R u121 (R u117 Z2544 117) 121),Z6330,(R u121 (R u117 Z2544 117) 121),(R u121 (R u117 Z2544 117) 121)⟩,⟨Z3443,Z7446,Z3443,Z3443⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z3543,Z7503,(R u1 Z11 1)⟩,⟨(R u4 Z978 4),Z4496,(R u4 Z978 4),(R u4 Z978 4)⟩,⟨(R u68 Z1857 68),(R Z5131 u86 86),(R u68 Z1857 68),(R u68 Z1857 68)⟩,⟨Z2661,Z6434,Z2661,Z2661⟩⟩,⟨⟨(R u68 Z173 68),Z3762,(R (R Z7684 u64 64) u128 128),(R u68 Z173 68)⟩,⟨Z1179,(R (R (R Z4742 u14 14) u15 15) u78 78),Z1179,Z1179⟩,⟨Z2016,Z5328,Z2016,Z2016⟩,⟨(R u53 Z2808 53),Z6781,(R u53 Z2808 53),(R u53 Z2808 53)⟩⟩,⟨⟨(R u1 Z396 1),(R (R Z3985 u14 14) u78 78),(R (R Z7839 u64 64) u128 128),(R u1 Z396 1)⟩,⟨(R u27 Z1353 27),(R (R Z4852 u14 14) u78 78),(R u27 Z1353 27),(R u27 Z1353 27)⟩,⟨Z2162,(R Z5669 u106 106),Z2162,Z2162⟩,⟨(R u57 (R u50 Z2954 50) 57),Z6999,(R u57 (R u50 Z2954 50) 57),(R u57 (R u50 Z2954 50) 57)⟩⟩,⟨⟨Z732,(R (R Z4151 u86 86) u106 106),Z732,Z732⟩,⟨Z1599,(R Z4977 u15 15),Z1599,Z1599⟩,⟨(R u109 Z2382 109),Z6034,(R u109 Z2382 109),(R u109 Z2382 109)⟩,⟨(R (R Z3232 u47 47) u64 64),Z7238,(R (R Z3232 u47 47) u64 64),(R (R Z3232 u47 47) u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3591,Z7531,(R u65 Z30 65)⟩,⟨(R u68 Z1015 68),(R Z4553 u106 106),(R u68 Z1015 68),(R u68 Z1015 68)⟩,⟨Z1924,(R Z5162 u86 86),Z1924,Z1924⟩,⟨Z2697,Z6498,Z2697,Z2697⟩⟩,⟨⟨Z225,Z3808,(R (R Z7722 u64 64) u128 128),Z225⟩,⟨(R u96 Z1228 96),(R (R (R Z4764 u14 14) u78 78) u86 86),(R u96 Z1228 96),(R u96 Z1228 96)⟩,⟨Z2055,(R Z5379 u106 106),Z2055,Z2055⟩,⟨(R u117 Z2846 117),Z6823,(R u117 Z2846 117),(R u117 Z2846 117)⟩⟩,⟨⟨Z464,(R (R Z4022 u14 14) u78 78),Z464,Z464⟩,⟨(R u96 Z1438 96),(R (R Z4873 u14 14) u78 78),(R u96 Z1438 96),(R u96 Z1438 96)⟩,⟨Z2224,Z5718,Z2224,Z2224⟩,⟨(R u57 (R u27 Z3014 27) 57),Z7068,(R u57 (R u27 Z3014 27) 57),(R u57 (R u27 Z3014 27) 57)⟩⟩,⟨⟨(R u111 Z750 111),Z4206,(R u111 Z750 111),(R u111 Z750 111)⟩,⟨(R (R u96 Z1657 96) u128 128),(R (R Z5017 u15 15) u106 106),(R (R u96 Z1657 96) u128 128),(R (R u96 Z1657 96) u128 128)⟩,⟨(R u111 (R u109 Z2441 109) 111),Z6134,(R u111 (R u109 Z2441 109) 111),(R u111 (R u109 Z2441 109) 111)⟩,⟨Z3352,(R (R Z7319 u64 64) u128 128),Z3352,Z3352⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z91 1) 4),Z3672,(R (R Z7577 u64 64) u128 128),(R u4 (R u1 Z91 1) 4)⟩,⟨Z1088,Z4604,Z1088,Z1088⟩,⟨Z1955,(R Z5198 u106 106),Z1955,Z1955⟩,⟨(R u53 Z2725 53),Z6602,(R u53 Z2725 53),(R u53 Z2725 53)⟩⟩,⟨⟨Z321,Z3858,Z7750,Z321⟩,⟨Z1294,(R (R Z4785 u14 14) u78 78),Z1294,Z1294⟩,⟨Z2073,Z5523,Z2073,Z2073⟩,⟨(R Z2906 u128 128),(R (R Z6880 u64 64) u128 128),(R Z2906 u128 128),(R Z2906 u128 128)⟩⟩,⟨⟨(R u4 Z548 4),(R (R Z4044 u14 14) u78 78),(R u4 Z548 4),(R u4 Z548 4)⟩,⟨Z1485,(R (R Z4902 u14 14) u78 78),Z1485,Z1485⟩,⟨Z2258,(R Z5786 u106 106),Z2258,Z2258⟩,⟨Z3086,(R (R Z7117 u64 64) u128 128),Z3086,Z3086⟩⟩,⟨⟨Z811,Z4268,Z811,Z811⟩,⟨(R (R Z1762 u106 106) u114 114),(R Z5053 u15 15),(R (R Z1762 u106 106) u114 114),(R (R Z1762 u106 106) u114 114)⟩,⟨(R (R Z2479 u47 47) u64 64),(R (R Z6230 u64 64) u128 128),(R (R Z2479 u47 47) u64 64),(R (R Z2479 u47 47) u64 64)⟩,⟨Z3413,(R (R Z7410 u64 64) u128 128),Z3413,Z3413⟩⟩⟩,⟨⟨⟨(R u4 Z157 4),Z3713,Z7613,(R u4 Z157 4)⟩,⟨Z1146,Z4702,Z1146,Z1146⟩,⟨Z1974,Z5261,Z1974,Z1974⟩,⟨Z2753,(R (R Z6698 u64 64) u128 128),Z2753,Z2753⟩⟩,⟨⟨(R u4 Z352 4),Z3882,(R (R Z7793 u64 64) u128 128),(R u4 Z352 4)⟩,⟨Z1326,(R (R Z4821 u14 14) u78 78),Z1326,Z1326⟩,⟨Z2140,Z5557,Z2140,Z2140⟩,⟨(R u121 Z2934 121),Z6950,(R u121 Z2934 121),(R u121 Z2934 121)⟩⟩,⟨⟨(R u68 Z587 68),(R Z4114 u15 15),(R u68 Z587 68),(R u68 Z587 68)⟩,⟨(R u96 Z1539 96),(R Z4932 u15 15),(R u96 Z1539 96),(R u96 Z1539 96)⟩,⟨(R u111 (R u109 Z2322 109) 111),Z5852,(R u111 (R u109 Z2322 109) 111),(R u111 (R u109 Z2322 109) 111)⟩,⟨Z3158,(R (R Z7151 u64 64) u128 128),Z3158,Z3158⟩⟩,⟨⟨(R (R Z915 u86 86) u114 114),Z4385,(R (R Z915 u86 86) u114 114),(R (R Z915 u86 86) u114 114)⟩,⟨Z1817,(R (R Z5078 u86 86) u106 106),Z1817,Z1817⟩,⟨(R u50 Z2576 50),Z6354,(R u50 Z2576 50),(R u50 Z2576 50)⟩,⟨Z3470,Z7459,Z3470,Z3470⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3563,Z7512,(R u1 Z16 1)⟩,⟨(R u4 Z986 4),Z4506,(R u4 Z986 4),(R u4 Z986 4)⟩,⟨(R u68 Z1863 68),(R Z5137 u86 86),(R u68 Z1863 68),(R u68 Z1863 68)⟩,⟨(R u50 Z2667 50),Z6450,(R u50 Z2667 50),(R u50 Z2667 50)⟩⟩,⟨⟨(R u1 Z180 1),Z3778,Z7691,(R u1 Z180 1)⟩,⟨Z1186,(R (R (R Z4748 u14 14) u15 15) u78 78),Z1186,Z1186⟩,⟨Z2026,(R Z5353 u106 106),Z2026,Z2026⟩,⟨(R u53 Z2818 53),(R (R Z6792 u64 64) u128 128),(R u53 Z2818 53),(R u53 Z2818 53)⟩⟩,⟨⟨(R u65 Z421 65),(R (R Z3994 u14 14) u78 78),(R u65 Z421 65),(R u65 Z421 65)⟩,⟨(R u27 Z1367 27),(R (R Z4857 u14 14) u78 78),(R u27 Z1367 27),(R u27 Z1367 27)⟩,⟨Z2199,Z5679,Z2199,Z2199⟩,⟨(R u121 Z2976 121),Z7010,(R u121 Z2976 121),(R u121 Z2976 121)⟩⟩,⟨⟨Z737,(R Z4170 u86 86),Z737,Z737⟩,⟨(R u96 Z1635 96),(R Z4995 u15 15),(R u96 Z1635 96),(R u96 Z1635 96)⟩,⟨(R u111 (R u109 Z2429 109) 111),Z6058,(R u111 (R u109 Z2429 109) 111),(R u111 (R u109 Z2429 109) 111)⟩,⟨(R Z3237 u47 47),Z7253,(R Z3237 u47 47),(R Z3237 u47 47)⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3601,(R (R Z7538 u64 64) u128 128),(R u65 Z34 65)⟩,⟨(R u53 Z1032 53),(R Z4562 u106 106),(R u53 Z1032 53),(R u53 Z1032 53)⟩,⟨Z1933,(R Z5174 u86 86),Z1933,Z1933⟩,⟨Z2701,(R (R Z6530 u64 64) u128 128),Z2701,Z2701⟩⟩,⟨⟨Z251,Z3827,(R (R Z7729 u64 64) u128 128),Z251⟩,⟨(R u57 Z1242 57),(R (R Z4768 u14 14) u78 78),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨Z2059,Z5385,Z2059,Z2059⟩,⟨Z2866,Z6843,Z2866,Z2866⟩⟩,⟨⟨(R Z490 u106 106),(R (R Z4030 u14 14) u78 78),(R Z490 u106 106),(R Z490 u106 106)⟩,⟨Z1449,(R (R Z4885 u14 14) u78 78),Z1449,Z1449⟩,⟨(R u111 Z2233 111),Z5748,(R u111 Z2233 111),(R u111 Z2233 111)⟩,⟨(R u121 Z3028 121),(R (R Z7081 u64 64) u128 128),(R u121 Z3028 121),(R u121 Z3028 121)⟩⟩,⟨⟨(R (R (R Z779 u14 14) u15 15) u32 32),Z4217,(R (R (R Z779 u14 14) u15 15) u32 32),(R (R (R Z779 u14 14) u15 15) u32 32)⟩,⟨(R u1 Z1668 1),(R Z5022 u15 15),(R u1 Z1668 1),(R u1 Z1668 1)⟩,⟨(R u111 Z2445 111),Z6174,(R u111 Z2445 111),(R u111 Z2445 111)⟩,⟨Z3359,(R (R Z7352 u64 64) u128 128),Z3359,Z3359⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z117 65) 68),Z3682,Z7586,(R u68 (R u65 Z117 65) 68)⟩,⟨Z1093,Z4614,Z1093,Z1093⟩,⟨Z1962,Z5207,Z1962,Z1962⟩,⟨(R u53 (R Z2736 u49 49) 53),Z6638,(R u53 (R Z2736 u49 49) 53),(R u53 (R Z2736 u49 49) 53)⟩⟩,⟨⟨Z330,Z3862,(R (R Z7762 u64 64) u128 128),Z330⟩,⟨Z1305,(R (R Z4790 u14 14) u78 78),Z1305,Z1305⟩,⟨Z2079,Z5531,Z2079,Z2079⟩,⟨(R Z2910 u128 128),Z6899,(R Z2910 u128 128),(R Z2910 u128 128)⟩⟩,⟨⟨(R u4 Z557 4),(R (R Z4048 u14 14) u78 78),(R u4 Z557 4),(R u4 Z557 4)⟩,⟨(R Z1497 u125 125),(R (R Z4907 u15 15) u86 86),(R Z1497 u125 125),(R Z1497 u125 125)⟩,⟨Z2268,Z5798,Z2268,Z2268⟩,⟨Z3093,Z7123,Z3093,Z3093⟩⟩,⟨⟨(R u65 Z843 65),Z4278,(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z1782,(R Z5057 u86 86),Z1782,Z1782⟩,⟨(R u111 Z2485 111),Z6294,(R u111 Z2485 111),(R u111 Z2485 111)⟩,⟨Z3420,Z7432,Z3420,Z3420⟩⟩⟩,⟨⟨⟨(R u68 Z161 68),Z3722,Z7634,(R u68 Z161 68)⟩,⟨Z1158,Z4722,Z1158,Z1158⟩,⟨Z1981,(R Z5273 u106 106),Z1981,Z1981⟩,⟨(R u53 Z2757 53),Z6719,(R u53 Z2757 53),(R u53 Z2757 53)⟩⟩,⟨⟨(R u68 Z366 68),Z3886,(R (R Z7802 u64 64) u128 128),(R u68 Z366 68)⟩,⟨Z1331,(R (R Z4825 u14 14) u78 78),Z1331,Z1331⟩,⟨Z2147,Z5582,Z2147,Z2147⟩,⟨(R u121 Z2942 121),Z6965,(R u121 Z2942 121),(R u121 Z2942 121)⟩⟩,⟨⟨Z595,(R Z4125 u86 86),Z595,Z595⟩,⟨(R u27 Z1566 27),(R Z4945 u15 15),(R u27 Z1566 27),(R u27 Z1566 27)⟩,⟨(R u111 (R u109 Z2334 109) 111),Z5868,(R u111 (R u109 Z2334 109) 111),(R u111 (R u109 Z2334 109) 111)⟩,⟨(R Z3182 u64 64),(R (R Z7172 u64 64) u128 128),(R Z3182 u64 64),(R Z3182 u64 64)⟩⟩,⟨⟨(R u27 Z935 27),Z4406,(R u27 Z935 27),(R u27 Z935 27)⟩,⟨(R u4 Z1827 4),(R Z5084 u86 86),(R u4 Z1827 4),(R u4 Z1827 4)⟩,⟨(R u50 (R Z2585 u49 49) 50),Z6370,(R u50 (R Z2585 u49 49) 50),(R u50 (R Z2585 u49 49) 50)⟩,⟨Z3489,(R (R Z7467 u64 64) u128 128),Z3489,Z3489⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3574,Z7517,(R u65 Z22 65)⟩,⟨(R u68 Z999 68),Z4526,(R u68 Z999 68),(R u68 Z999 68)⟩,⟨(R u53 Z1887 53),(R (R Z5150 u86 86) u106 106),(R u53 Z1887 53),(R u53 Z1887 53)⟩,⟨Z2671,Z6466,Z2671,Z2671⟩⟩,⟨⟨(R u65 Z206 65),Z3784,Z7698,(R u65 Z206 65)⟩,⟨(R Z1203 u32 32),(R (R (R Z4752 u14 14) u78 78) u86 86),(R Z1203 u32 32),(R Z1203 u32 32)⟩,⟨Z2033,Z5359,Z2033,Z2033⟩,⟨(R u53 Z2822 53),Z6799,(R u53 Z2822 53),(R u53 Z2822 53)⟩⟩,⟨⟨(R u65 Z428 65),(R (R Z4002 u14 14) u78 78),(R u65 Z428 65),(R u65 Z428 65)⟩,⟨(R u27 Z1398 27),(R (R (R Z4863 u14 14) u78 78) u106 106),(R u27 Z1398 27),(R u27 Z1398 27)⟩,⟨Z2213,Z5699,Z2213,Z2213⟩,⟨(R u57 Z3000 57),(R (R Z7030 u64 64) u128 128),(R u57 Z3000 57),(R u57 Z3000 57)⟩⟩,⟨⟨(R u111 Z741 111),(R Z4178 u86 86),(R u111 Z741 111),(R u111 Z741 111)⟩,⟨(R u96 Z1643 96),(R Z5000 u15 15),(R u96 Z1643 96),(R u96 Z1643 96)⟩,⟨(R u111 Z2433 111),Z6094,(R u111 Z2433 111),(R u111 Z2433 111)⟩,⟨Z3321,Z7261,Z3321,Z3321⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z38 1) 4),Z3635,(R (R Z7545 u64 64) u128 128),(R u4 (R u1 Z38 1) 4)⟩,⟨(R u117 Z1065 117),(R Z4574 u106 106),(R u117 Z1065 117),(R u117 Z1065 117)⟩,⟨Z1942,(R Z5186 u86 86),Z1942,Z1942⟩,⟨(R Z2714 u114 114),Z6546,(R Z2714 u114 114),(R Z2714 u114 114)⟩⟩,⟨⟨(R (R Z280 u78 78) u86 86),Z3831,Z7735,(R (R Z280 u78 78) u86 86)⟩,⟨(R u121 Z1270 121),(R (R (R Z4774 u14 14) u78 78) u106 106),(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨Z2064,Z5401,Z2064,Z2064⟩,⟨(R Z2883 u64 64),Z6852,(R Z2883 u64 64),(R Z2883 u64 64)⟩⟩,⟨⟨Z523,(R (R Z4036 u14 14) u78 78),Z523,Z523⟩,⟨Z1470,(R (R Z4894 u14 14) u78 78),Z1470,Z1470⟩,⟨Z2243,(R Z5760 u106 106),Z2243,Z2243⟩,⟨(R Z3050 u91 91),Z7089,(R Z3050 u91 91),(R Z3050 u91 91)⟩⟩,⟨⟨(R (R Z783 u15 15) u32 32),Z4237,(R (R Z783 u15 15) u32 32),(R (R Z783 u15 15) u32 32)⟩,⟨Z1706,(R Z5037 u15 15),Z1706,Z1706⟩,⟨Z2454,Z6190,Z2454,Z2454⟩,⟨Z3376,(R (R Z7387 u64 64) u128 128),Z3376,Z3376⟩⟩⟩,⟨⟨⟨(R u4 Z148 4),Z3689,(R (R Z7596 u64 64) u128 128),(R u4 Z148 4)⟩,⟨Z1100,Z4658,Z1100,Z1100⟩,⟨Z1966,Z5228,Z1966,Z1966⟩,⟨(R u117 Z2741 117),Z6658,(R u117 Z2741 117),(R u117 Z2741 117)⟩⟩,⟨⟨(R u4 Z335 4),Z3874,Z7772,(R u4 Z335 4)⟩,⟨Z1311,(R (R Z4796 u14 14) u78 78),Z1311,Z1311⟩,⟨Z2083,Z5538,Z2083,Z2083⟩,⟨(R u57 Z2918 57),(R (R Z6916 u64 64) u128 128),(R u57 Z2918 57),(R u57 Z2918 57)⟩⟩,⟨⟨(R u4 Z564 4),(R Z4056 u15 15),(R u4 Z564 4),(R u4 Z564 4)⟩,⟨Z1505,(R (R Z4918 u15 15) u86 86),Z1505,Z1505⟩,⟨Z2285,Z5814,Z2285,Z2285⟩,⟨(R Z3100 u128 128),Z7131,(R Z3100 u128 128),(R Z3100 u128 128)⟩⟩,⟨⟨(R u65 Z854 65),Z4305,(R u65 Z854 65),(R u65 Z854 65)⟩,⟨Z1790,(R (R Z5063 u86 86) u106 106),Z1790,Z1790⟩,⟨Z2493,Z6310,Z2493,Z2493⟩,⟨Z3427,Z7436,Z3427,Z3427⟩⟩⟩,⟨⟨⟨(R u68 Z165 68),Z3729,Z7652,(R u68 Z165 68)⟩,⟨Z1163,Z4732,Z1163,Z1163⟩,⟨(R Z1998 u47 47),Z5284,(R Z1998 u47 47),(R Z1998 u47 47)⟩,⟨(R u53 Z2761 53),Z6733,(R u53 Z2761 53),(R u53 Z2761 53)⟩⟩,⟨⟨(R u68 Z373 68),(R (R (R Z3973 u14 14) u15 15) u78 78),(R (R Z7814 u64 64) u128 128),(R u68 Z373 68)⟩,⟨Z1338,(R (R Z4842 u14 14) u78 78),Z1338,Z1338⟩,⟨Z2152,Z5586,Z2152,Z2152⟩,⟨Z2946,Z6980,Z2946,Z2946⟩⟩,⟨⟨Z637,(R Z4134 u86 86),Z637,Z637⟩,⟨(R u96 Z1582 96),(R Z4967 u15 15),(R u96 Z1582 96),(R u96 Z1582 96)⟩,⟨Z2359,Z5970,Z2359,Z2359⟩,⟨Z3203,Z7205,Z3203,Z3203⟩⟩,⟨⟨(R Z964 u91 91),Z4418,(R Z964 u91 91),(R Z964 u91 91)⟩,⟨(R u4 Z1834 4),(R Z5104 u86 86),(R u4 Z1834 4),(R u4 Z1834 4)⟩,⟨(R Z2635 u49 49),(R (R Z6398 u64 64) u128 128),(R Z2635 u49 49),(R Z2635 u49 49)⟩,⟨Z3527,(R (R Z7485 u64 64) u128 128),Z3527,Z3527⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3538,Z7494,(R u1 Z8 1)⟩,⟨Z970,Z4480,Z970,Z970⟩,⟨(R u68 Z1851 68),(R Z5112 u86 86),(R u68 Z1851 68),(R u68 Z1851 68)⟩,⟨Z2658,Z6418,Z2658,Z2658⟩⟩,⟨⟨(R u68 Z170 68),Z3759,(R (R Z7672 u64 64) u128 128),(R u68 Z170 68)⟩,⟨Z1176,(R (R (R Z4739 u14 14) u15 15) u78 78),Z1176,Z1176⟩,⟨Z2010,Z5309,Z2010,Z2010⟩,⟨(R u117 Z2787 117),Z6750,(R u117 Z2787 117),(R u117 Z2787 117)⟩⟩,⟨⟨(R u1 Z389 1),(R (R (R Z3980 u14 14) u78 78) u86 86),(R (R Z7832 u64 64) u128 128),(R u1 Z389 1)⟩,⟨(R u27 Z1346 27),(R (R Z4848 u14 14) u78 78),(R u27 Z1346 27),(R u27 Z1346 27)⟩,⟨Z2159,(R Z5665 u106 106),Z2159,Z2159⟩,⟨(R u57 (R u50 Z2951 50) 57),Z6992,(R u57 (R u50 Z2951 50) 57),(R u57 (R u50 Z2951 50) 57)⟩⟩,⟨⟨(R u109 Z644 109),(R Z4146 u86 86),(R u109 Z644 109),(R u109 Z644 109)⟩,⟨Z1593,(R Z4974 u15 15),Z1593,Z1593⟩,⟨(R (R Z2371 u14 14) u45 45),Z6006,(R (R Z2371 u14 14) u45 45),(R (R Z2371 u14 14) u45 45)⟩,⟨(R (R Z3208 u125 125) u128 128),Z7225,(R (R Z3208 u125 125) u128 128),(R (R Z3208 u125 125) u128 128)⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3585,Z7525,(R u65 Z27 65)⟩,⟨(R u68 Z1010 68),Z4546,(R u68 Z1010 68),(R u68 Z1010 68)⟩,⟨(R u117 (R u109 Z1911 109) 117),(R (R Z5156 u86 86) u106 106),(R u117 (R u109 Z1911 109) 117),(R u117 (R u109 Z1911 109) 117)⟩,⟨(R u50 Z2681 50),(R (R Z6490 u64 64) u128 128),(R u50 Z2681 50),(R u50 Z2681 50)⟩⟩,⟨⟨(R u65 Z214 65),Z3801,Z7707,(R u65 Z214 65)⟩,⟨(R u96 Z1217 96),(R (R (R Z4759 u14 14) u78 78) u86 86),(R u96 Z1217 96),(R u96 Z1217 96)⟩,⟨Z2047,(R Z5375 u106 106),Z2047,Z2047⟩,⟨(R u117 Z2843 117),Z6812,(R u117 Z2843 117),(R u117 Z2843 117)⟩⟩,⟨⟨Z456,(R (R (R Z4012 u14 14) u78 78) u106 106),Z456,Z456⟩,⟨(R u96 Z1431 96),(R (R Z4869 u14 14) u78 78),(R u96 Z1431 96),(R u96 Z1431 96)⟩,⟨(R u111 Z2220 111),Z5707,(R u111 Z2220 111),(R u111 Z2220 111)⟩,⟨(R u57 Z3011 57),Z7044,(R u57 Z3011 57),(R u57 Z3011 57)⟩⟩,⟨⟨(R u111 Z747 111),Z4190,(R u111 Z747 111),(R u111 Z747 111)⟩,⟨(R (R u96 Z1654 96) u128 128),(R (R Z5012 u15 15) u106 106),(R (R u96 Z1654 96) u128 128),(R (R u96 Z1654 96) u128 128)⟩,⟨(R u111 (R u109 Z2438 109) 111),Z6122,(R u111 (R u109 Z2438 109) 111),(R u111 (R u109 Z2438 109) 111)⟩,⟨Z3339,(R (R Z7282 u64 64) u128 128),Z3339,Z3339⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z65 65) 68),Z3647,(R (R Z7563 u64 64) u128 128),(R u68 (R u65 Z65 65) 68)⟩,⟨Z1082,(R Z4586 u106 106),Z1082,Z1082⟩,⟨Z1950,Z5194,Z1950,Z1950⟩,⟨(R u53 Z2721 53),Z6578,(R u53 Z2721 53),(R u53 Z2721 53)⟩⟩,⟨⟨(R Z306 u15 15),Z3840,Z7746,(R Z306 u15 15)⟩,⟨Z1288,(R (R Z4781 u14 14) u78 78),Z1288,Z1288⟩,⟨Z2070,Z5417,Z2070,Z2070⟩,⟨Z2898,(R (R Z6868 u64 64) u128 128),Z2898,Z2898⟩⟩,⟨⟨(R Z544 u91 91),(R (R Z4041 u14 14) u78 78),(R Z544 u91 91),(R Z544 u91 91)⟩,⟨Z1476,(R (R Z4899 u14 14) u78 78),Z1476,Z1476⟩,⟨Z2253,(R Z5779 u106 106),Z2253,Z2253⟩,⟨(R Z3075 u64 64),(R (R Z7106 u64 64) u128 128),(R Z3075 u64 64),(R Z3075 u64 64)⟩⟩,⟨⟨(R u96 Z803 96),Z4252,(R u96 Z803 96),(R u96 Z803 96)⟩,⟨(R u50 Z1729 50),(R Z5048 u15 15),(R u50 Z1729 50),(R u50 Z1729 50)⟩,⟨(R (R Z2475 u47 47) u64 64),Z6214,(R (R Z2475 u47 47) u64 64),(R (R Z2475 u47 47) u64 64)⟩,⟨Z3386,Z7401,Z3386,Z3386⟩⟩⟩,⟨⟨⟨(R u4 Z153 4),Z3707,Z7603,(R u4 Z153 4)⟩,⟨Z1134,Z4696,Z1134,Z1134⟩,⟨Z1971,Z5249,Z1971,Z1971⟩,⟨(R u117 Z2748 117),Z6682,(R u117 Z2748 117),(R u117 Z2748 117)⟩⟩,⟨⟨(R u4 Z346 4),Z3879,(R (R Z7786 u64 64) u128 128),(R u4 Z346 4)⟩,⟨Z1317,(R (R (R Z4816 u14 14) u78 78) u106 106),Z1317,Z1317⟩,⟨(R u121 (R u109 Z2126 109) 121),(R Z5549 u106 106),(R u121 (R u109 Z2126 109) 121),(R u121 (R u109 Z2126 109) 121)⟩,⟨(R u121 Z2930 121),(R (R Z6945 u64 64) u128 128),(R u121 Z2930 121),(R u121 Z2930 121)⟩⟩,⟨⟨(R u68 Z581 68),(R Z4085 u15 15),(R u68 Z581 68),(R u68 Z581 68)⟩,⟨(R u96 Z1527 96),(R (R Z4927 u15 15) u106 106),(R u96 Z1527 96),(R u96 Z1527 96)⟩,⟨(R Z2292 u106 106),Z5848,(R Z2292 u106 106),(R Z2292 u106 106)⟩,⟨(R u57 (R u53 Z3110 53) 57),Z7143,(R u57 (R u53 Z3110 53) 57),(R u57 (R u53 Z3110 53) 57)⟩⟩,⟨⟨Z885,Z4374,Z885,Z885⟩,⟨Z1814,(R Z5074 u86 86),Z1814,Z1814⟩,⟨(R u121 (R u117 Z2550 117) 121),Z6342,(R u121 (R u117 Z2550 117) 121),(R u121 (R u117 Z2550 117) 121)⟩,⟨Z3445,Z7449,Z3445,Z3445⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3545,Z7506,(R u1 Z12 1)⟩,⟨(R u4 Z980 4),Z4498,(R u4 Z980 4),(R u4 Z980 4)⟩,⟨(R u68 Z1859 68),(R Z5133 u86 86),(R u68 Z1859 68),(R u68 Z1859 68)⟩,⟨Z2662,Z6442,Z2662,Z2662⟩⟩,⟨⟨(R u68 Z174 68),Z3763,(R (R Z7687 u64 64) u128 128),(R u68 Z174 68)⟩,⟨Z1180,(R (R (R Z4744 u14 14) u15 15) u78 78),Z1180,Z1180⟩,⟨(R u111 Z2018 111),(R Z5330 u106 106),(R u111 Z2018 111),(R u111 Z2018 111)⟩,⟨(R u53 Z2809 53),Z6785,(R u53 Z2809 53),(R u53 Z2809 53)⟩⟩,⟨⟨(R u1 Z398 1),(R (R Z3986 u14 14) u78 78),(R (R Z7842 u64 64) u128 128),(R u1 Z398 1)⟩,⟨(R u27 Z1358 27),(R (R Z4854 u14 14) u78 78),(R u27 Z1358 27),(R u27 Z1358 27)⟩,⟨Z2189,(R Z5670 u106 106),Z2189,Z2189⟩,⟨(R u57 (R u50 Z2955 50) 57),(R (R Z7000 u64 64) u128 128),(R u57 (R u50 Z2955 50) 57),(R u57 (R u50 Z2955 50) 57)⟩⟩,⟨⟨Z733,(R Z4153 u86 86),Z733,Z733⟩,⟨(R Z1605 u91 91),(R Z4991 u15 15),(R Z1605 u91 91),(R Z1605 u91 91)⟩,⟨Z2388,Z6042,Z2388,Z2388⟩,⟨(R Z3233 u64 64),Z7244,(R Z3233 u64 64),(R Z3233 u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3593,Z7532,(R u65 Z31 65)⟩,⟨(R u68 Z1016 68),(R Z4554 u106 106),(R u68 Z1016 68),(R u68 Z1016 68)⟩,⟨Z1928,(R Z5163 u86 86),Z1928,Z1928⟩,⟨Z2698,Z6502,Z2698,Z2698⟩⟩,⟨⟨Z228,Z3809,Z7723,Z228⟩,⟨(R Z1231 u86 86),(R (R (R Z4765 u14 14) u78 78) u86 86),(R Z1231 u86 86),(R Z1231 u86 86)⟩,⟨Z2056,(R Z5380 u106 106),Z2056,Z2056⟩,⟨(R u117 Z2847 117),(R (R Z6828 u64 64) u128 128),(R u117 Z2847 117),(R u117 Z2847 117)⟩⟩,⟨⟨(R Z466 u14 14),(R (R Z4023 u14 14) u78 78),(R Z466 u14 14),(R Z466 u14 14)⟩,⟨(R u96 Z1439 96),(R (R Z4874 u14 14) u78 78),(R u96 Z1439 96),(R u96 Z1439 96)⟩,⟨Z2225,Z5734,Z2225,Z2225⟩,⟨(R u57 (R u27 Z3015 27) 57),Z7071,(R u57 (R u27 Z3015 27) 57),(R u57 (R u27 Z3015 27) 57)⟩⟩,⟨⟨(R u111 Z751 111),Z4209,(R u111 Z751 111),(R u111 Z751 111)⟩,⟨(R (R u96 Z1658 96) u128 128),(R (R Z5018 u15 15) u106 106),(R (R u96 Z1658 96) u128 128),(R (R u96 Z1658 96) u128 128)⟩,⟨(R u111 (R u109 Z2442 109) 111),Z6150,(R u111 (R u109 Z2442 109) 111),(R u111 (R u109 Z2442 109) 111)⟩,⟨Z3353,(R (R Z7331 u64 64) u128 128),Z3353,Z3353⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z92 1) 4),Z3675,Z7578,(R u4 (R u1 Z92 1) 4)⟩,⟨Z1090,Z4608,Z1090,Z1090⟩,⟨Z1957,Z5199,Z1957,Z1957⟩,⟨(R u53 Z2728 53),(R (R Z6626 u64 64) u128 128),(R u53 Z2728 53),(R u53 Z2728 53)⟩⟩,⟨⟨Z327,Z3859,(R (R Z7753 u64 64) u128 128),Z327⟩,⟨Z1299,(R (R Z4787 u14 14) u78 78),Z1299,Z1299⟩,⟨Z2076,Z5525,Z2076,Z2076⟩,⟨(R Z2907 u128 128),(R (R Z6883 u64 64) u128 128),(R Z2907 u128 128),(R Z2907 u128 128)⟩⟩,⟨⟨(R u4 Z551 4),(R (R Z4045 u14 14) u78 78),(R u4 Z551 4),(R u4 Z551 4)⟩,⟨Z1487,(R (R Z4903 u14 14) u78 78),Z1487,Z1487⟩,⟨Z2264,(R Z5787 u106 106),Z2264,Z2264⟩,⟨Z3087,Z7119,Z3087,Z3087⟩⟩,⟨⟨(R u1 Z814 1),Z4270,(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R (R Z1763 u106 106) u114 114),(R Z5054 u15 15),(R (R Z1763 u106 106) u114 114),(R (R Z1763 u106 106) u114 114)⟩,⟨(R u111 Z2481 111),Z6234,(R u111 Z2481 111),(R u111 Z2481 111)⟩,⟨Z3415,(R (R Z7422 u64 64) u128 128),Z3415,Z3415⟩⟩⟩,⟨⟨⟨(R u4 Z158 4),Z3718,(R (R Z7622 u64 64) u128 128),(R u4 Z158 4)⟩,⟨Z1151,Z4706,Z1151,Z1151⟩,⟨Z1975,Z5263,Z1975,Z1975⟩,⟨(R u53 (R u50 Z2754 50) 53),(R (R Z6710 u64 64) u128 128),(R u53 (R u50 Z2754 50) 53),(R u53 (R u50 Z2754 50) 53)⟩⟩,⟨⟨(R u4 Z353 4),Z3883,(R (R Z7796 u64 64) u128 128),(R u4 Z353 4)⟩,⟨Z1328,(R (R Z4822 u14 14) u78 78),Z1328,Z1328⟩,⟨Z2141,Z5558,Z2141,Z2141⟩,⟨(R u121 Z2936 121),Z6953,(R u121 Z2936 121),(R u121 Z2936 121)⟩⟩,⟨⟨(R u68 Z589 68),(R Z4116 u15 15),(R u68 Z589 68),(R u68 Z589 68)⟩,⟨(R (R Z1551 u78 78) u86 86),(R Z4935 u15 15),(R (R Z1551 u78 78) u86 86),(R (R Z1551 u78 78) u86 86)⟩,⟨(R u111 (R u109 Z2323 109) 111),Z5864,(R u111 (R u109 Z2323 109) 111),(R u111 (R u109 Z2323 109) 111)⟩,⟨(R Z3179 u64 64),(R (R Z7162 u64 64) u128 128),(R Z3179 u64 64),(R Z3179 u64 64)⟩⟩,⟨⟨(R (R Z916 u86 86) u114 114),Z4386,(R (R Z916 u86 86) u114 114),(R (R Z916 u86 86) u114 114)⟩,⟨Z1818,(R Z5079 u86 86),Z1818,Z1818⟩,⟨(R u50 (R Z2581 u49 49) 50),Z6358,(R u50 (R Z2581 u49 49) 50),(R u50 (R Z2581 u49 49) 50)⟩,⟨Z3471,(R (R Z7460 u64 64) u128 128),Z3471,Z3471⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3566,Z7513,(R u1 Z18 1)⟩,⟨(R u4 Z987 4),Z4510,(R u4 Z987 4),(R u4 Z987 4)⟩,⟨(R u68 Z1864 68),(R (R Z5138 u86 86) u106 106),(R u68 Z1864 68),(R u68 Z1864 68)⟩,⟨(R u50 Z2668 50),Z6454,(R u50 Z2668 50),(R u50 Z2668 50)⟩⟩,⟨⟨(R u1 Z186 1),Z3780,Z7692,(R u1 Z186 1)⟩,⟨Z1189,(R (R (R Z4749 u14 14) u15 15) u78 78),Z1189,Z1189⟩,⟨Z2030,Z5354,Z2030,Z2030⟩,⟨(R u53 Z2819 53),Z6796,(R u53 Z2819 53),(R u53 Z2819 53)⟩⟩,⟨⟨(R u65 Z422 65),(R (R Z3995 u14 14) u78 78),(R u65 Z422 65),(R u65 Z422 65)⟩,⟨Z1394,(R (R Z4858 u14 14) u78 78),Z1394,Z1394⟩,⟨Z2209,Z5689,Z2209,Z2209⟩,⟨(R u121 Z2979 121),(R (R Z7015 u64 64) u128 128),(R u121 Z2979 121),(R u121 Z2979 121)⟩⟩,⟨⟨(R u111 Z738 111),(R Z4171 u86 86),(R u111 Z738 111),(R u111 Z738 111)⟩,⟨(R u96 Z1637 96),(R Z4997 u15 15),(R u96 Z1637 96),(R u96 Z1637 96)⟩,⟨(R u111 (R u109 Z2430 109) 111),Z6062,(R u111 (R u109 Z2430 109) 111),(R u111 (R u109 Z2430 109) 111)⟩,⟨(R (R Z3259 u125 125) u128 128),(R (R Z7256 u64 64) u128 128),(R (R Z3259 u125 125) u128 128),(R (R Z3259 u125 125) u128 128)⟩⟩⟩,⟨⟨⟨Z35,Z3613,Z7540,Z35⟩,⟨(R u53 Z1038 53),(R Z4563 u106 106),(R u53 Z1038 53),(R u53 Z1038 53)⟩,⟨Z1935,(R Z5177 u86 86),Z1935,Z1935⟩,⟨Z2709,Z6534,Z2709,Z2709⟩⟩,⟨⟨(R (R Z275 u78 78) u86 86),Z3828,(R (R Z7732 u64 64) u128 128),(R (R Z275 u78 78) u86 86)⟩,⟨(R u57 (R u27 Z1248 27) 57),(R (R Z4770 u14 14) u78 78),(R u57 (R u27 Z1248 27) 57),(R u57 (R u27 Z1248 27) 57)⟩,⟨Z2060,Z5386,Z2060,Z2060⟩,⟨Z2878,Z6844,Z2878,Z2878⟩⟩,⟨⟨(R (R Z491 u78 78) u106 106),(R (R Z4032 u14 14) u78 78),(R (R Z491 u78 78) u106 106),(R (R Z491 u78 78) u106 106)⟩,⟨Z1450,(R (R Z4886 u14 14) u78 78),Z1450,Z1450⟩,⟨(R u111 Z2234 111),Z5752,(R u111 Z2234 111),(R u111 Z2234 111)⟩,⟨(R u121 Z3036 121),Z7085,(R u121 Z3036 121),(R u121 Z3036 121)⟩⟩,⟨⟨(R (R Z780 u14 14) u15 15),Z4220,(R (R Z780 u14 14) u15 15),(R (R Z780 u14 14) u15 15)⟩,⟨(R u65 Z1689 65),(R Z5025 u15 15),(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨(R u111 Z2446 111),Z6178,(R u111 Z2446 111),(R u111 Z2446 111)⟩,⟨Z3372,(R (R Z7361 u64 64) u128 128),Z3372,Z3372⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z118 65) 68),Z3683,(R (R Z7587 u64 64) u128 128),(R u68 (R u65 Z118 65) 68)⟩,⟨Z1096,Z4619,Z1096,Z1096⟩,⟨Z1963,Z5223,Z1963,Z1963⟩,⟨(R u117 Z2737 117),Z6646,(R u117 Z2737 117),(R u117 Z2737 117)⟩⟩,⟨⟨Z332,Z3866,(R (R Z7765 u64 64) u128 128),Z332⟩,⟨Z1307,(R (R Z4792 u14 14) u78 78),Z1307,Z1307⟩,⟨Z2080,(R Z5532 u106 106),Z2080,Z2080⟩,⟨(R Z2911 u128 128),(R (R Z6900 u64 64) u128 128),(R Z2911 u128 128),(R Z2911 u128 128)⟩⟩,⟨⟨(R u4 Z560 4),(R (R Z4050 u15 15) u86 86),(R u4 Z560 4),(R u4 Z560 4)⟩,⟨(R Z1498 u125 125),(R (R Z4909 u15 15) u86 86),(R Z1498 u125 125),(R Z1498 u125 125)⟩,⟨Z2274,Z5801,Z2274,Z2274⟩,⟨Z3094,Z7124,Z3094,Z3094⟩⟩,⟨⟨(R u65 Z845 65),Z4294,(R u65 Z845 65),(R u65 Z845 65)⟩,⟨Z1787,(R Z5059 u86 86),Z1787,Z1787⟩,⟨(R u111 Z2487 111),Z6298,(R u111 Z2487 111),(R u111 Z2487 111)⟩,⟨Z3422,(R (R Z7433 u64 64) u128 128),Z3422,Z3422⟩⟩⟩,⟨⟨⟨(R u68 Z162 68),Z3725,(R (R Z7642 u64 64) u128 128),(R u68 Z162 68)⟩,⟨Z1160,Z4726,Z1160,Z1160⟩,⟨Z1983,(R Z5276 u106 106),Z1983,Z1983⟩,⟨(R u53 (R u50 Z2758 50) 53),Z6721,(R u53 (R u50 Z2758 50) 53),(R u53 (R u50 Z2758 50) 53)⟩⟩,⟨⟨(R u68 Z367 68),Z3906,Z7806,(R u68 Z367 68)⟩,⟨Z1335,(R (R Z4838 u14 14) u78 78),Z1335,Z1335⟩,⟨Z2149,Z5583,Z2149,Z2149⟩,⟨(R u121 Z2943 121),Z6969,(R u121 Z2943 121),(R u121 Z2943 121)⟩⟩,⟨⟨Z599,(R Z4126 u86 86),Z599,Z599⟩,⟨Z1568,(R Z4949 u15 15),Z1568,Z1568⟩,⟨(R u111 (R u109 Z2336 109) 111),Z5871,(R u111 (R u109 Z2336 109) 111),(R u111 (R u109 Z2336 109) 111)⟩,⟨Z3183,Z7191,Z3183,Z3183⟩⟩,⟨⟨Z940,Z4410,Z940,Z940⟩,⟨(R u4 Z1828 4),(R Z5086 u86 86),(R u4 Z1828 4),(R u4 Z1828 4)⟩,⟨Z2613,Z6374,Z2613,Z2613⟩,⟨Z3491,Z7475,Z3491,Z3491⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3575,Z7518,(R u65 Z23 65)⟩,⟨(R u68 Z1002 68),Z4528,(R u68 Z1002 68),(R u68 Z1002 68)⟩,⟨(R u117 Z1900 117),(R (R Z5152 u86 86) u106 106),(R u117 Z1900 117),(R u117 Z1900 117)⟩,⟨(R u50 Z2677 50),Z6470,(R u50 Z2677 50),(R u50 Z2677 50)⟩⟩,⟨⟨(R u65 Z207 65),Z3786,Z7699,(R u65 Z207 65)⟩,⟨(R Z1207 u32 32),(R (R (R Z4754 u14 14) u78 78) u86 86),(R Z1207 u32 32),(R Z1207 u32 32)⟩,⟨Z2035,Z5362,Z2035,Z2035⟩,⟨(R u117 Z2833 117),Z6800,(R u117 Z2833 117),(R u117 Z2833 117)⟩⟩,⟨⟨(R u65 Z430 65),(R (R Z4004 u14 14) u78 78),(R u65 Z430 65),(R u65 Z430 65)⟩,⟨(R u27 Z1403 27),(R (R (R Z4864 u14 14) u78 78) u106 106),(R u27 Z1403 27),(R u27 Z1403 27)⟩,⟨(R Z2214 u47 47),Z5700,(R Z2214 u47 47),(R Z2214 u47 47)⟩,⟨(R u57 Z3001 57),(R (R Z7033 u64 64) u128 128),(R u57 Z3001 57),(R u57 Z3001 57)⟩⟩,⟨⟨Z743,(R Z4181 u86 86),Z743,Z743⟩,⟨(R u96 Z1644 96),(R Z5001 u15 15),(R u96 Z1644 96),(R u96 Z1644 96)⟩,⟨(R u111 Z2434 111),(R (R Z6098 u64 64) u128 128),(R u111 Z2434 111),(R u111 Z2434 111)⟩,⟨Z3323,(R (R Z7264 u64 64) u128 128),Z3323,Z3323⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z39 1) 4),Z3637,(R (R Z7551 u64 64) u128 128),(R u4 (R u1 Z39 1) 4)⟩,⟨(R u117 Z1067 117),(R Z4578 u106 106),(R u117 Z1067 117),(R u117 Z1067 117)⟩,⟨Z1943,(R Z5189 u86 86),Z1943,Z1943⟩,⟨(R Z2715 u114 114),Z6550,(R Z2715 u114 114),(R Z2715 u114 114)⟩⟩,⟨⟨Z281,Z3833,Z7736,Z281⟩,⟨(R u121 Z1271 121),(R (R Z4775 u14 14) u78 78),(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨Z2065,Z5402,Z2065,Z2065⟩,⟨(R Z2885 u64 64),Z6854,(R Z2885 u64 64),(R Z2885 u64 64)⟩⟩,⟨⟨Z526,(R (R Z4037 u14 14) u78 78),Z526,Z526⟩,⟨Z1471,(R (R Z4895 u14 14) u78 78),Z1471,Z1471⟩,⟨Z2245,(R Z5769 u106 106),Z2245,Z2245⟩,⟨Z3052,Z7090,Z3052,Z3052⟩⟩,⟨⟨(R (R Z784 u14 14) u32 32),Z4238,(R (R Z784 u14 14) u32 32),(R (R Z784 u14 14) u32 32)⟩,⟨Z1712,(R Z5038 u15 15),Z1712,Z1712⟩,⟨Z2465,Z6194,Z2465,Z2465⟩,⟨Z3380,(R (R Z7391 u64 64) u128 128),Z3380,Z3380⟩⟩⟩,⟨⟨⟨(R u4 Z149 4),Z3690,Z7597,(R u4 Z149 4)⟩,⟨Z1101,Z4662,Z1101,Z1101⟩,⟨Z1967,Z5231,Z1967,Z1967⟩,⟨(R u117 Z2742 117),Z6666,(R u117 Z2742 117),(R u117 Z2742 117)⟩⟩,⟨⟨(R u4 Z339 4),Z3875,Z7774,(R u4 Z339 4)⟩,⟨Z1313,(R (R Z4797 u14 14) u78 78),Z1313,Z1313⟩,⟨(R u57 Z2086 57),Z5540,(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨(R u57 Z2921 57),(R (R Z6931 u64 64) u128 128),(R u57 Z2921 57),(R u57 Z2921 57)⟩⟩,⟨⟨(R u4 Z566 4),(R Z4058 u15 15),(R u4 Z566 4),(R u4 Z566 4)⟩,⟨Z1507,(R (R Z4919 u15 15) u86 86),Z1507,Z1507⟩,⟨Z2287,Z5815,Z2287,Z2287⟩,⟨(R Z3101 u128 128),(R (R Z7136 u64 64) u128 128),(R Z3101 u128 128),(R Z3101 u128 128)⟩⟩,⟨⟨Z859,Z4306,Z859,Z859⟩,⟨Z1799,(R Z5064 u86 86),Z1799,Z1799⟩,⟨Z2495,Z6318,Z2495,Z2495⟩,⟨Z3428,Z7442,Z3428,Z3428⟩⟩⟩,⟨⟨⟨(R u68 Z166 68),Z3732,Z7658,(R u68 Z166 68)⟩,⟨Z1165,(R (R (R (R Z4733 u14 14) u15 15) u78 78) u86 86),Z1165,Z1165⟩,⟨Z2000,Z5296,Z2000,Z2000⟩,⟨(R u53 Z2762 53),Z6734,(R u53 Z2762 53),(R u53 Z2762 53)⟩⟩,⟨⟨(R u68 Z377 68),(R (R (R Z3974 u14 14) u15 15) u78 78),(R (R Z7817 u64 64) u128 128),(R u68 Z377 68)⟩,⟨Z1339,(R (R Z4844 u14 14) u78 78),Z1339,Z1339⟩,⟨Z2154,Z5659,Z2154,Z2154⟩,⟨(R u57 Z2947 57),(R (R Z6981 u64 64) u128 128),(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨(R u109 Z638 109),(R Z4141 u86 86),(R u109 Z638 109),(R u109 Z638 109)⟩,⟨(R u96 Z1583 96),(R Z4968 u15 15),(R u96 Z1583 96),(R u96 Z1583 96)⟩,⟨Z2360,Z5974,Z2360,Z2360⟩,⟨Z3204,Z7206,Z3204,Z3204⟩⟩,⟨⟨Z966,Z4420,Z966,Z966⟩,⟨(R u4 Z1836 4),(R (R Z5105 u86 86) u106 106),(R u4 Z1836 4),(R u4 Z1836 4)⟩,⟨(R Z2636 u49 49),(R (R Z6399 u64 64) u128 128),(R Z2636 u49 49),(R Z2636 u49 49)⟩,⟨Z3528,(R (R Z7488 u64 64) u128 128),Z3528,Z3528⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p38214 ok38214)
