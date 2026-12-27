import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H1_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1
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
private def s40498 : Store4 := (node (node (node (node (node (node (lf 155659) (lf 14093884496544902529086) (lf 122055320911886) (lf 155659)) (node (lf 3825541159) (lf 95666572050478) (lf 3825541159) (lf 3825541159)) (node (lf 14161600707) (lf 9371756731943835041836) (lf 14161600707) (lf 14161600707)) (node (lf 123710025212121) (lf 1022413881966198798) (lf 123710025212121) (lf 123710025212121))) (node (node (lf 9597722763) (lf 3359023) (lf 96767089967126) (lf 9597722763)) (node (lf 1433647) (lf 113258623828046) (lf 1433647) (lf 1433647)) (node (lf 13893198019) (lf 9298276001523035996206) (lf 13893198019) (lf 13893198019)) (node (lf 15638257865) (lf 1022413883442593828) (lf 15638257865) (lf 15638257865))) (node (node (lf 12013707411) (lf 3342687) (lf 7674737335355692335136) (lf 12013707411)) (node (lf 103916265447589) (lf 1135032459349426276) (lf 103916265447589) (lf 103916265447589)) (node (lf 12396576851988690042896) (lf 9298086866831360507980) (lf 12396576851988690042896) (lf 12396576851988690042896)) (node (lf 17114718439) (lf 15235334214) (lf 17114718439) (lf 17114718439))) (node (node (lf 4093861909) (lf 13691314252) (lf 127555697705016) (lf 4093861909)) (node (lf 9224227824150620029082) (lf 136351925076026) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 53332287348821) (lf 1144052852273938516) (lf 53332287348821) (lf 53332287348821)) (node (lf 1135043461982748852) (lf 101164465455116) (lf 1135043461982748852) (lf 1135043461982748852)))) (node (node (node (lf 1597579) (lf 3326211) (lf 7010483405318030360596) (lf 1597579)) (node (lf 15637815465) (lf 927840488210939956) (lf 15637815465) (lf 15637815465)) (node (lf 1026932878649892996) (lf 1008900880974168108) (lf 1026932878649892996) (lf 1026932878649892996)) (node (lf 827491) (lf 1130511268542185492) (lf 827491) (lf 827491))) (node (node (lf 112711552868493) (lf 3408193) (lf 7010510430214329516058) (lf 112711552868493)) (node (lf 131404458746023) (lf 117656804573268) (lf 131404458746023) (lf 131404458746023)) (node (lf 121509793849485) (lf 98962086985780) (lf 121509793849485) (lf 121509793849485)) (node (lf 909355) (lf 1022424878693253158) (lf 909355) (lf 909355))) (node (node (lf 810731505810817156) (lf 3309929) (lf 7010555471708161441828) (lf 810731505810817156)) (node (lf 12819308723) (lf 1144052852877934716) (lf 12819308723) (lf 12819308723)) (node (lf 1728595) (lf 9298194953222417596492) (lf 1728595) (lf 1728595)) (node (lf 130857723101360) (lf 1859804) (lf 130857723101360) (lf 130857723101360))) (node (node (lf 15033704592) (lf 15033171975) (lf 122058407919676) (lf 15033704592)) (node (lf 499765) (lf 123159127523406) (lf 499765) (lf 499765)) (node (lf 1117015867454570696) (lf 1035951066443415642) (lf 1117015867454570696) (lf 1117015867454570696)) (node (lf 2023655) (lf 122055186694156) (lf 2023655) (lf 2023655)))) (node (node (node (lf 319495) (lf 3260687) (lf 990888684977258516) (lf 319495)) (node (lf 1417261) (lf 918836583665713157) (lf 1417261) (lf 1417261)) (node (lf 1646665) (lf 7896044228741662457902) (lf 1646665) (lf 1646665)) (node (lf 128108474179749) (lf 124809334931478) (lf 128108474179749) (lf 128108474179749))) (node (node (lf 7600842263877932630150) (lf 3539277) (lf 104463939911706) (lf 7600842263877932630150)) (node (lf 11879686289) (lf 1008923973335646294) (lf 11879686289) (lf 11879686289)) (node (lf 1695823) (lf 9298194940028278063156) (lf 1695823) (lf 1695823)) (node (lf 2056395) (lf 1044959919931719728) (lf 2056395) (lf 2056395))) (node (node (lf 3825410069) (lf 3375481) (lf 8191237165519779430438) (lf 3825410069)) (node (lf 1107989974287171734) (lf 102266258800686) (lf 1107989974287171734) (lf 1107989974287171734)) (node (lf 1761367) (lf 1035941170838716494) (lf 1761367) (lf 1761367)) (node (lf 2056437) (lf 6936642381429482881036) (lf 2056437) (lf 2056437))) (node (node (lf 55528894341157) (lf 17046683653) (lf 990906280519008326) (lf 55528894341157)) (node (lf 138551150198956) (lf 125358687682646) (lf 138551150198956) (lf 138551150198956)) (node (lf 16913244364) (lf 9372081019704308629600) (lf 16913244364) (lf 16913244364)) (node (lf 1121531563521933528) (lf 84671925010446) (lf 1121531563521933528) (lf 1121531563521933528)))) (node (node (node (lf 1646727) (lf 3490077) (lf 108861583835156) (lf 1646727)) (node (lf 103915460059277) (lf 927853682350473292) (lf 103915460059277) (lf 103915460059277)) (node (lf 14564270277) (lf 1116988373153251374) (lf 14564270277) (lf 14564270277)) (node (lf 9076870068535266394310) (lf 16845586458) (lf 9076870068535266394310) (lf 9076870068535266394310))) (node (node (lf 11879456911) (lf 3408215) (lf 990888685782564896) (lf 11879456911)) (node (lf 1482805) (lf 136348368306266) (lf 1482805) (lf 1482805)) (node (lf 122609439695047) (lf 8412679170193105797178) (lf 122609439695047) (lf 122609439695047)) (node (lf 15906676941) (lf 1130531062436134972) (lf 15906676941) (lf 15906676941))) (node (node (lf 1269787) (lf 3441023) (lf 122057602613296) (lf 1269787)) (node (lf 34638710399003) (lf 117659824472116) (lf 34638710399003) (lf 34638710399003)) (node (lf 119311441649815) (lf 1026938369496236116) (lf 119311441649815) (lf 119311441649815)) (node (lf 8389599349) (lf 990876589812301836) (lf 8389599349) (lf 8389599349))) (node (node (lf 1368103) (lf 1008900883457245228) (lf 1368103) (lf 1368103)) (node (lf 4094107697) (lf 126459138850916) (lf 4094107697) (lf 4094107697)) (node (lf 140202699579599) (lf 1022420478901846028) (lf 140202699579599) (lf 140202699579599)) (node (lf 14020088513050675347516) (lf 104463134605326) (lf 14020088513050675347516) (lf 14020088513050675347516))))) (node (node (node (node (lf 548899) (lf 140204310388959) (lf 82473304375316) (lf 548899)) (node (lf 7046766629) (lf 1116988373152940037) (lf 7046766629) (lf 7046766629)) (node (lf 46734412128323) (lf 7600977387255553949740) (lf 46734412128323) (lf 46734412128323)) (node (lf 123710025179297) (lf 124809334865934) (lf 123710025179297) (lf 123710025179297))) (node (node (lf 10403045515) (lf 3424565) (lf 122055857782806) (lf 10403045515)) (node (lf 34637770711055) (lf 113258623877198) (lf 34637770711055) (lf 34637770711055)) (node (lf 42336231399437) (lf 837768492777685044) (lf 42336231399437) (lf 42336231399437)) (node (lf 15638241449) (lf 1022424878559035428) (lf 15638241449) (lf 15638241449))) (node (node (lf 14161207443) (lf 3514795) (lf 108862389141536) (lf 14161207443)) (node (lf 134702591025317) (lf 1144039658134208519) (lf 134702591025317) (lf 134702591025317)) (node (lf 14027448525) (lf 9150548943038434689100) (lf 14027448525) (lf 14027448525)) (node (lf 17114718383) (lf 1022439175163199568) (lf 17114718383) (lf 17114718383))) (node (node (lf 4093911053) (lf 688133) (lf 107764756545596) (lf 4093911053)) (node (lf 1548349) (lf 13690896460) (lf 1548349) (lf 1548349)) (node (lf 66526426865737) (lf 1135024762163773526) (lf 66526426865737) (lf 66526426865737)) (node (lf 8121147479) (lf 103363488743436) (lf 8121147479) (lf 8121147479)))) (node (node (node (lf 7158066364012550996100) (lf 3547567) (lf 8191075026037589147668) (lf 7158066364012550996100)) (node (lf 3959791659) (lf 963869285229969460) (lf 3959791659) (lf 3959791659)) (node (lf 98530627489893313900199942) (lf 9371954890327439704108) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 1859779) (lf 124809334915092) (lf 1859779) (lf 1859779))) (node (node (lf 918828891447050372) (lf 3195205) (lf 990888685379911706) (lf 918828891447050372)) (node (lf 8781505959783715651726) (lf 125353251864660) (lf 8781505959783715651726) (lf 8781505959783715651726)) (node (lf 121510062301325) (lf 1135006070466052148) (lf 121510062301325) (lf 121510062301325)) (node (lf 109412288176133264657432618) (lf 1022439172344627238) (lf 109412288176133264657432618) (lf 109412288176133264657432618))) (node (node (lf 1252013892092182534) (lf 3457387) (lf 101166076067876) (lf 1252013892092182534)) (node (lf 12819308695) (lf 112161729380396) (lf 12819308695) (lf 12819308695)) (node (lf 14430134467) (lf 963883575726997582) (lf 14430134467) (lf 14430134467)) (node (lf 958563) (lf 16846143582) (lf 958563) (lf 958563))) (node (node (lf 2617548835) (lf 15301927012) (lf 118760007204926) (lf 2617548835)) (node (lf 1024061) (lf 138552290541646) (lf 1024061) (lf 1024061)) (node (lf 9150593986187843141784) (lf 1135032458745249882) (lf 9150593986187843141784) (lf 9150593986187843141784)) (node (lf 66527500640313) (lf 7010429358823966933006) (lf 66527500640313) (lf 66527500640313)))) (node (node (node (lf 1368199) (lf 3195157) (lf 101165002326036) (lf 1368199)) (node (lf 33538393350157) (lf 102263507550266) (lf 33538393350157) (lf 33538393350157)) (node (lf 7047028807) (lf 918829987535618094) (lf 7047028807) (lf 7047028807)) (node (lf 8707908163813707907236) (lf 16845553686) (lf 8707908163813707907236) (lf 8707908163813707907236))) (node (node (lf 1140973581) (lf 3490127) (lf 108861986488346) (lf 1140973581)) (node (lf 3557187619) (lf 1117010363385823237) (lf 3557187619) (lf 3557187619)) (node (lf 52232238784527) (lf 918836584605384762) (lf 52232238784527) (lf 52232238784527)) (node (lf 1941613) (lf 1022435875017654328) (lf 1941613) (lf 1941613))) (node (node (lf 5973155865) (lf 3187075) (lf 101166881374256) (lf 5973155865)) (node (lf 8120639529) (lf 117659421818926) (lf 8120639529) (lf 8120639529)) (node (lf 52232775720983) (lf 8412724217184495861838) (lf 52232775720983) (lf 52232775720983)) (node (lf 2056439) (lf 7969660049559096819724) (lf 2056439) (lf 2056439))) (node (node (lf 99517413499043) (lf 783720902088310828) (lf 14765572166) (lf 99517413499043)) (node (lf 8523341883) (lf 139652339056726) (lf 8523341883) (lf 8523341883)) (node (lf 53332690034767) (lf 9298276032309361573990) (lf 53332690034767) (lf 53332690034767)) (node (lf 1121531562716496056) (lf 90169483231246) (lf 1121531562716496056) (lf 1121531562716496056)))) (node (node (node (lf 1646725) (lf 3227941) (lf 114359142055956) (lf 1646725)) (node (lf 103915728511117) (lf 112156226453509) (lf 103915728511117) (lf 103915728511117)) (node (lf 15638143177) (lf 9298122879135705120814) (lf 15638143177) (lf 15638143177)) (node (lf 1908841) (lf 1022418281220735008) (lf 1908841) (lf 1908841))) (node (node (lf 14026940557) (lf 3178841) (lf 8191183119025716002848) (lf 14026940557)) (node (lf 33538930286629) (lf 139647037456474) (lf 33538930286629) (lf 33538930286629)) (node (lf 122609439662223) (lf 1026922976333479994) (lf 122609439662223) (lf 122609439662223)) (node (lf 15906480301) (lf 1044959920871243838) (lf 15906480301) (lf 15906480301))) (node (node (lf 50031738707979) (lf 98964972404743) (lf 104465953177656) (lf 50031738707979)) (node (lf 94905178124558541550665754) (lf 126455917625396) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 118211661586583) (lf 126450683035732) (lf 118211661586583) (lf 118211661586583)) (node (lf 8389566565) (lf 7674566187574735667212) (lf 8389566565) (lf 8389566565))) (node (node (lf 10847144904496058220550) (lf 1116987274514333740) (lf 10847144904496058220550) (lf 10847144904496058220550)) (node (lf 11806195463340117327904) (lf 136354877866086) (lf 11806195463340117327904) (lf 11806195463340117327904)) (node (lf 139653010940110) (lf 1022425976460066828) (lf 139653010940110) (lf 139653010940110)) (node (lf 1711436585663037500) (lf 8191237152325639897102) (lf 1711436585663037500) (lf 1711436585663037500))))) (node (node (node (node (lf 1335429) (lf 1148555360443678910) (lf 7010456383720266088468) (lf 1335429)) (node (lf 11342766245) (lf 1135002772669693998) (lf 11342766245) (lf 11342766245)) (node (lf 55531042086981) (lf 9150512896649229615148) (lf 55531042086981) (lf 55531042086981)) (node (lf 123709890896033) (lf 16845488142) (lf 123709890896033) (lf 123709890896033))) (node (node (lf 13624369291) (lf 3359035) (lf 7010483408616565243930) (lf 13624369291)) (node (lf 97318524510351) (lf 1026933973798649934) (lf 97318524510351) (lf 97318524510351)) (node (lf 12249124497688531386380) (lf 918833286070501428) (lf 12249124497688531386380) (lf 12249124497688531386380)) (node (lf 16712016041) (lf 1022435873675477028) (lf 16712016041) (lf 16712016041))) (node (node (lf 1220629) (lf 3457381) (lf 8191327234213792120864) (lf 1220629)) (node (lf 134702859460757) (lf 1135033558995271782) (lf 134702859460757) (lf 134702859460757)) (node (lf 123709085556937) (lf 1117004865827717196) (lf 123709085556937) (lf 123709085556937)) (node (lf 16040730801) (lf 124809335472216) (lf 16040730801) (lf 16040730801))) (node (node (lf 1279055281267048460) (lf 14362386518) (lf 990906279847919676) (lf 1279055281267048460)) (node (lf 8389107771) (lf 125358016593996) (lf 8389107771) (lf 8389107771)) (node (lf 103972048137830297449857048) (lf 9371954913417183887446) (lf 103972048137830297449857048) (lf 103972048137830297449857048)) (node (lf 17114800375) (lf 990900779068473356) (lf 17114800375) (lf 17114800375)))) (node (node (node (lf 303109) (lf 3227913) (lf 8191093040436098662420) (lf 303109)) (node (lf 12550774955) (lf 1026919677798285319) (lf 12550774955) (lf 12550774955)) (node (lf 118211393167559) (lf 9371981911925203976236) (lf 118211393167559) (lf 118211393167559)) (node (lf 57731139018789) (lf 16845537300) (lf 57731139018789) (lf 57731139018789))) (node (node (lf 9961448974183116652550) (lf 3227975) (lf 7969840201240773361690) (lf 9961448974183116652550)) (node (lf 26941189365801) (lf 136347495596039) (lf 26941189365801) (lf 26941189365801)) (node (lf 130305886822541) (lf 9371909858729212428340) (lf 130305886822541) (lf 130305886822541)) (node (lf 1941707) (lf 1022418282294476848) (lf 1941707) (lf 1941707))) (node (node (lf 14429642899) (lf 3482023) (lf 14765293604) (lf 14429642899)) (node (lf 12819259543) (lf 11543461932) (lf 12819259543) (lf 12819259543)) (node (lf 48933972369429) (lf 963883575995449422) (lf 48933972369429) (lf 48933972369429)) (node (lf 974947) (lf 6124958620587021942796) (lf 974947) (lf 974947))) (node (node (lf 12013838499) (lf 15436144742) (lf 7674737355146901635140) (lf 12013838499)) (node (lf 8389107757) (lf 15033172052) (lf 8389107757) (lf 8389107757)) (node (lf 12765696389844702937114) (lf 1144050653250650202) (lf 12765696389844702937114) (lf 12765696389844702937114)) (node (lf 13872496542763149099064) (lf 81373390077966) (lf 13872496542763149099064) (lf 13872496542763149099064)))) (node (node (node (lf 204817) (lf 3211543) (lf 103364025614356) (lf 204817)) (node (lf 90673421238059478307651596) (lf 1026922978548154426) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 5973352521) (lf 927837186790375470) (lf 5973352521) (lf 5973352521)) (node (lf 108203214782563847118798918) (lf 1022420479841370138) (lf 108203214782563847118798918) (lf 108203214782563847118798918))) (node (node (lf 2214731789) (lf 3260753) (lf 118757591285786) (lf 2214731789)) (node (lf 12550840499) (lf 1144031962022789206) (lf 12550840499) (lf 12550840499)) (node (lf 100949364644899552838074382) (lf 8265069188806141919290) (lf 100949364644899552838074382) (lf 100949364644899552838074382)) (node (lf 8389501005) (lf 16845832248) (lf 8389501005) (lf 8389501005))) (node (node (lf 14563877015) (lf 3416479) (lf 104465416306736) (lf 14563877015)) (node (lf 12416622745) (lf 126455514972206) (lf 12416622745) (lf 12416622745)) (node (lf 103367511432038939215151126) (lf 9371972923417646891086) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 2056419) (lf 81373255860236) (lf 2056419) (lf 2056419))) (node (node (lf 125905692598437) (lf 837764097751072812) (lf 999920077514719312) (lf 125905692598437)) (node (lf 17114325179) (lf 16643981402) (lf 17114325179) (lf 17114325179)) (node (lf 52232909938767) (lf 1022398488668962828) (lf 52232909938767) (lf 52232909938767)) (node (lf 1040507) (lf 96766553096206) (lf 1040507) (lf 1040507)))) (node (node (node (lf 1384601) (lf 3227943) (lf 14765162516) (lf 1384601)) (node (lf 130304812884133) (lf 1008918475643289676) (lf 130304812884133) (lf 130304812884133)) (node (lf 6107537483) (lf 9150593962542034059310) (lf 6107537483) (lf 6107537483)) (node (lf 66527500754985) (lf 1022431475360464928) (lf 66527500754985) (lf 66527500754985))) (node (node (lf 1204243) (lf 3359067) (lf 990895282852429856) (lf 1204243)) (node (lf 93091568025198314593337380) (lf 1135030260326170720) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 8781587041621250719886) (lf 9150593969139103825978) (lf 8781587041621250719886) (lf 8781587041621250719886)) (node (lf 7449927727) (lf 1044959921273897028) (lf 7449927727) (lf 7449927727))) (node (node (lf 12483518610) (lf 11678031918) (lf 8191246182614638837816) (lf 12483518610)) (node (lf 105016045559987) (lf 112162668904506) (lf 105016045559987) (lf 105016045559987)) (node (lf 135804116066455) (lf 1117015860944044116) (lf 135804116066455) (lf 135804116066455)) (node (lf 7852564533) (lf 87970325725196) (lf 7852564533) (lf 7852564533))) (node (node (lf 11745419427) (lf 1144008872412823596) (lf 11745419427) (lf 11745419427)) (node (lf 1441184869865881632) (lf 139654620758136) (lf 1441184869865881632) (lf 1441184869865881632)) (node (lf 53332690018385) (lf 1022439170599796748) (lf 53332690018385) (lf 53332690018385)) (node (lf 1139548161054703804) (lf 108861181181966) (lf 1139548161054703804) (lf 1139548161054703804))))) (node (node (node (node (lf 1335431) (lf 3162371) (lf 990876590349172756) (lf 1335431)) (node (lf 11879653541) (lf 837768490630152197) (lf 11879653541) (lf 11879653541)) (node (lf 918844288368394372) (lf 1144008871808499756) (lf 918844288368394372) (lf 918844288368394372)) (node (lf 1013431976714764448) (lf 1022413882368851988) (lf 1013431976714764448) (lf 1013431976714764448))) (node (node (lf 5167751181) (lf 3506491) (lf 990879889286758426) (lf 5167751181)) (node (lf 105015240155279) (lf 1144027563976278094) (lf 105015240155279) (lf 105015240155279)) (node (lf 121510062301387) (lf 8486430114392524308532) (lf 121510062301387) (lf 121510062301387)) (node (lf 893003) (lf 15235055652) (lf 893003) (lf 893003))) (node (node (lf 83418980840614172431630340) (lf 3424615) (lf 8560289137286418513952) (lf 83418980840614172431630340)) (node (lf 9002857885867424759956) (lf 1144040758250029158) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 14027432081) (lf 9298167931624653324364) (lf 14027432081) (lf 14027432081)) (node (lf 15638077617) (lf 15235481688) (lf 15638077617) (lf 15638077617))) (node (node (lf 794657) (lf 737287) (lf 8191327249606954909756) (lf 794657)) (node (lf 4094124077) (lf 139651667968076) (lf 4094124077) (lf 4094124077)) (node (lf 136903762043081) (lf 9298276023513268551766) (lf 136903762043081) (lf 136903762043081)) (node (lf 17114783975) (lf 990910674673270796) (lf 17114783975) (lf 17114783975)))) (node (node (node (lf 1351813) (lf 3195149) (lf 990883187419037716) (lf 1351813)) (node (lf 11745452171) (lf 1135006071070359604) (lf 11745452171) (lf 11745452171)) (node (lf 8486430125394151096454) (lf 8264952088618760306734) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 107598678058756990325784612) (lf 1022420479572934678) (lf 107598678058756990325784612) (lf 107598678058756990325784612))) (node (node (lf 113811198713999) (lf 3375437) (lf 7231979445490303877146) (lf 113811198713999)) (node (lf 11879702701) (lf 139647037456468) (lf 11879702701) (lf 11879702701)) (node (lf 8707800064226900869260) (lf 9298167918430513791028) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 1958091) (lf 1022425978875985968) (lf 1958091) (lf 1958091))) (node (node (lf 2214797335) (lf 3473779) (lf 101166210285606) (lf 2214797335)) (node (lf 855785096216887446) (lf 136350985551916) (lf 855785096216887446) (lf 855785096216887446)) (node (lf 12544308436063486623764) (lf 9298122896727891165262) (lf 12544308436063486623764) (lf 12544308436063486623764)) (node (lf 811059) (lf 78074720927756) (lf 811059) (lf 811059))) (node (node (lf 29140078338083) (lf 16912449541) (lf 114362363281476) (lf 29140078338083)) (node (lf 139100905971885) (lf 16912449620) (lf 139100905971885) (lf 139100905971885)) (node (lf 138553499295948) (lf 9371972933313251541088) (lf 138553499295948) (lf 138553499295948)) (node (lf 136905641238745) (lf 5903651735997144842254) (lf 136905641238745) (lf 136905641238745)))) (node (node (node (lf 79791760605869320014184452) (lf 3326231) (lf 990899680093700116) (lf 79791760605869320014184452)) (node (lf 103915728511147) (lf 1135009369605242938) (lf 103915728511147) (lf 103915728511147)) (node (lf 14027399367) (lf 9298086850338686091310) (lf 14027399367) (lf 14027399367)) (node (lf 131407277777063) (lf 124809334964250) (lf 131407277777063) (lf 131407277777063))) (node (node (lf 5436088337) (lf 3424597) (lf 990882088712699936) (lf 5436088337)) (node (lf 1466531) (lf 125351037190149) (lf 1466531) (lf 1466531)) (node (lf 122609573945543) (lf 1026922976333430842) (lf 122609573945543) (lf 122609573945543)) (node (lf 2072813) (lf 1022431477239513148) (lf 2072813) (lf 2072813))) (node (node (lf 12416458905) (lf 3539325) (lf 990906279042613296) (lf 12416458905)) (node (lf 136901614280873) (lf 102266661453876) (lf 136901614280873) (lf 136901614280873)) (node (lf 122610110881991) (lf 9298276019115222040654) (lf 122610110881991) (lf 122610110881991)) (node (lf 1859763) (lf 7010456379322219577356) (lf 1859763) (lf 1859763))) (node (node (lf 8412490009117514285188) (lf 94563637493765) (lf 14765719640) (lf 8412490009117514285188)) (node (lf 4228358177) (lf 126458870415456) (lf 4228358177) (lf 4228358177)) (node (lf 12913288357932668993614) (lf 1022407284762116108) (lf 12913288357932668993614) (lf 12913288357932668993614)) (node (lf 2089211) (lf 101164599672846) (lf 2089211) (lf 2089211)))) (node (node (node (lf 1006739467) (lf 3440941) (lf 84672461881366) (lf 1006739467)) (node (lf 8707655931444491223180) (lf 1117004866700378188) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 5302214667) (lf 9371972905825460846638) (lf 5302214667) (lf 5302214667)) (node (lf 13282196222757233557544) (lf 1044959918857977888) (lf 13282196222757233557544) (lf 13282196222757233557544))) (node (node (lf 1812127763) (lf 3490139) (lf 8191210140623480274976) (lf 1812127763)) (node (lf 101716973740197) (lf 1035953267547095140) (lf 101716973740197) (lf 101716973740197)) (node (lf 1712209) (lf 9371972912422530613306) (lf 1712209) (lf 1712209)) (node (lf 1958119) (lf 1022435875957178438) (lf 1958119) (lf 1958119))) (node (node (lf 2214813717) (lf 12080701492) (lf 990910677626060856) (lf 2214813717)) (node (lf 103916399648923) (lf 12482986042) (lf 103916399648923) (lf 103916399648923)) (node (lf 9076770979996205891734) (lf 1117019159478976596) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 16712114357) (lf 91268860657676) (lf 16712114357) (lf 16712114357))) (node (node (lf 8486285992611741450374) (lf 95666437783598) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 13356277955) (lf 6862999537914772619308) (lf 13356277955) (lf 13356277955)) (node (lf 1585320401457315920) (lf 1022398488803180558) (lf 1585320401457315920) (lf 1585320401457315920)) (node (lf 2089087) (lf 8191327224318187470862) (lf 2089087) (lf 2089087)))))) (node (node (node (node (node (lf 286731) (lf 14093884496544902398014) (lf 127552879132686) (lf 286731)) (node (lf 7046766631) (lf 1008901982968873006) (lf 7046766631) (lf 7046766631)) (node (lf 14161633475) (lf 8412553061706957799468) (lf 14161633475) (lf 14161633475)) (node (lf 123710025212113) (lf 1022425976594284558) (lf 123710025212113) (lf 123710025212113))) (node (node (lf 10403029131) (lf 3457327) (lf 101165136543766) (lf 10403029131)) (node (lf 34637904994343) (lf 963883575726948357) (lf 34637904994343) (lf 34637904994343)) (node (lf 13893197963) (lf 9372062977818008420398) (lf 13893197963) (lf 13893197963)) (node (lf 15638257833) (lf 1022418281489170468) (lf 15638257833) (lf 15638257833))) (node (node (lf 14161191059) (lf 3375457) (lf 7969885240535582031904) (lf 14161191059)) (node (lf 103916265447573) (lf 1135032459483644004) (lf 103916265447573) (lf 103916265447573)) (node (lf 12396644407632502259728) (lf 112156226519116) (lf 12396644407632502259728) (lf 12396644407632502259728)) (node (lf 16040911055) (lf 16845946950) (lf 16040911055) (lf 16040911055))) (node (node (lf 4093861901) (lf 13825064965) (lf 7969849227131725791292) (lf 4093861901)) (node (lf 9224227824150619963546) (lf 138550948364346) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 66526426882133) (lf 1008923970718351446) (lf 66526426882133) (lf 66526426882133)) (node (lf 2023543) (lf 7969840193544191967244) (lf 2023543) (lf 2023543)))) (node (node (node (lf 1335443) (lf 3416479) (lf 7674566191972782178324) (lf 1335443)) (node (lf 15637881001) (lf 98961684070405) (lf 15637881001) (lf 15637881001)) (node (lf 1630279) (lf 1026915279752085548) (lf 1630279) (lf 1630279)) (node (lf 843875) (lf 1022425976996937748) (lf 843875) (lf 843875))) (node (node (lf 774698310208405636) (lf 3506497) (lf 990883187821690906) (lf 774698310208405636)) (node (lf 7010555477762724118670) (lf 6040485893) (lf 7010555477762724118670) (lf 7010555477762724118670)) (node (lf 121510062301381) (lf 1008905279020630068) (lf 121510062301381) (lf 121510062301381)) (node (lf 811083) (lf 1022425978204897318) (lf 811083) (lf 811083))) (node (node (lf 98966046916740) (lf 3359083) (lf 990888686051000356) (lf 98966046916740)) (node (lf 12416606375) (lf 95669054717996) (lf 12416606375) (lf 12416606375)) (node (lf 5839167571) (lf 9371981929517390020684) (lf 5839167571) (lf 5839167571)) (node (lf 130857454665904) (lf 2056412) (lf 130857454665904) (lf 130857454665904))) (node (node (lf 123156108083344) (lf 15033491552) (lf 127555966140476) (lf 123156108083344)) (node (lf 8389107765) (lf 125358150811726) (lf 8389107765) (lf 8389107765)) (node (lf 1008925627905540248) (lf 1135030259721961562) (lf 1008925627905540248) (lf 1008925627905540248)) (node (lf 2023639) (lf 5903624714399380570126) (lf 2023639) (lf 2023639)))) (node (node (node (lf 581639) (lf 3293455) (lf 96766955749396) (lf 581639)) (node (lf 24741897609229) (lf 918836587491065914) (lf 24741897609229) (lf 24741897609229)) (node (lf 4899528773) (lf 9150422825756193669166) (lf 4899528773) (lf 4899528773)) (node (lf 134705543946405) (lf 1022439171270885398) (lf 134705543946405) (lf 134705543946405))) (node (node (lf 927837190414786694) (lf 3408207) (lf 990899680496353306) (lf 927837190414786694)) (node (lf 797232803100295312) (lf 1026938371710943318) (lf 797232803100295312) (lf 797232803100295312)) (node (lf 52232238784583) (lf 9371981916323250487348) (lf 52232238784583) (lf 52232238784583)) (node (lf 2056363) (lf 15235153968) (lf 2056363) (lf 2056363))) (node (node (lf 5972893717) (lf 3408249) (lf 14765309990) (lf 5972893717)) (node (lf 1107989973884518550) (lf 112161863598126) (lf 1107989973884518550) (lf 1107989973884518550)) (node (lf 52232775721043) (lf 1117005965339344974) (lf 52232775721043) (lf 52232775721043)) (node (lf 2007267) (lf 7010429357724455305228) (lf 2007267) (lf 2007267))) (node (node (lf 88253503491431971867082756) (lf 17046741118) (lf 114362497499206) (lf 88253503491431971867082756)) (node (lf 138551150149804) (lf 126458199326806) (lf 138551150149804) (lf 138551150149804)) (node (lf 138553499295948) (lf 9371981942711529554020) (lf 138553499295948) (lf 138553499295948)) (node (lf 1121531563521933496) (lf 7674566188674247294990) (lf 1121531563521933496) (lf 1121531563521933496)))) (node (node (node (lf 1187973) (lf 3522845) (lf 990906277163565076) (lf 1187973)) (node (lf 103915728511141) (lf 112155823800325) (lf 103915728511141) (lf 103915728511141)) (node (lf 15638012101) (lf 1144009971320127534) (lf 15638012101) (lf 15638012101)) (node (lf 9076870068535266394278) (lf 1022407286104293408) (lf 9076870068535266394278) (lf 9076870068535266394278))) (node (node (lf 14026940559) (lf 3424599) (lf 8191147090228696973344) (lf 14026940559)) (node (lf 31339638579237) (lf 138547391594586) (lf 31339638579237) (lf 31339638579237)) (node (lf 113813078204559) (lf 9150548933142830039098) (lf 113813078204559) (lf 113813078204559)) (node (lf 15906676909) (lf 15235252284) (lf 15906676909) (lf 15906676909))) (node (node (lf 6107127827) (lf 3473791) (lf 127555160834096) (lf 6107127827)) (node (lf 33539064487963) (lf 12080332852) (lf 33539064487963) (lf 33539064487963)) (node (lf 135804250415255) (lf 1035945568885194836) (lf 135804250415255) (lf 135804250415255)) (node (lf 8121131109) (lf 84671790792716) (lf 8121131109) (lf 8121131109))) (node (node (lf 56628003282983) (lf 1026915279751708677) (lf 56628003282983) (lf 56628003282983)) (node (lf 4094107681) (lf 136354743648356) (lf 4094107681) (lf 4094107681)) (node (lf 1144037465621446862) (lf 1022421578413490188) (lf 1144037465621446862) (lf 1144037465621446862)) (node (lf 1711436586065756220) (lf 7305793436785970806798) (lf 1711436586065756220) (lf 1711436586065756220))))) (node (node (node (node (lf 77978150488493595035746308) (lf 140204310257855) (lf 5903651739295679725588) (lf 77978150488493595035746308)) (node (lf 3825606697) (lf 1116988374025961518) (lf 3825606697) (lf 3825606697)) (node (lf 55531042021443) (lf 8265060173910305767468) (lf 55531042021443) (lf 55531042021443)) (node (lf 123710025113761) (lf 1022439170734014478) (lf 123710025113761) (lf 123710025113761))) (node (node (lf 11476787339) (lf 3473717) (lf 6051252716781923729434) (lf 11476787339)) (node (lf 91277957943850287122169894) (lf 1008919575154917454) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (node (lf 44535388872717) (lf 8412553066105004310580) (lf 44535388872717) (lf 44535388872717)) (node (lf 136904835899593) (lf 1130511269615927332) (lf 136904835899593) (lf 136904835899593))) (node (node (lf 12013756563) (lf 3375461) (lf 7969930276531855818784) (lf 12013756563)) (node (lf 134702591025301) (lf 1144039658738401380) (lf 134702591025301) (lf 134702591025301)) (node (lf 14027448521) (lf 9371909871923351961676) (lf 14027448521) (lf 14027448521)) (node (lf 16040714415) (lf 1044959922079203408) (lf 16040714415) (lf 16040714415))) (node (node (lf 4093812749) (lf 1089620) (lf 8191246184813662093372) (lf 4093812749)) (node (lf 4094124085) (lf 117661435084876) (lf 4094124085) (lf 4094124085)) (node (lf 66526426865689) (lf 1144031961552732246) (lf 66526426865689) (lf 66526426865689)) (node (lf 8523800679) (lf 104463000387596) (lf 8523800679) (lf 8523800679)))) (node (node (node (lf 1089541) (lf 3383707) (lf 87970862596116) (lf 1089541)) (node (lf 3959808043) (lf 98964972716084) (lf 3959808043) (lf 3959808043)) (node (lf 98531217785703672605851654) (lf 9298185928430976794668) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 1859747) (lf 1022439171136667668) (lf 1859747) (lf 1859747))) (node (node (lf 918828891648401540) (lf 3227973) (lf 96767358402586) (lf 918828891648401540)) (node (lf 8781505959783715618958) (lf 125353386082388) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 130306155323533) (lf 1144013269855010868) (lf 130306155323533) (lf 130306155323533)) (node (lf 1958125) (lf 1044959919260631078) (lf 1958125) (lf 1958125))) (node (node (lf 10256777027746147745798) (lf 3506539) (lf 8191201135623248773156) (lf 10256777027746147745798)) (node (lf 16577454265) (lf 113261241024556) (lf 16577454265) (lf 16577454265)) (node (lf 14430134419) (lf 113255738146894) (lf 14430134419) (lf 14430134419)) (node (lf 958547) (lf 15571116136) (lf 958547) (lf 958547))) (node (node (lf 3422871587) (lf 15435874309) (lf 14765506622) (lf 3422871587)) (node (lf 4094074925) (lf 139651802185806) (lf 4094074925) (lf 4094074925)) (node (lf 1117015867454455960) (lf 1144039658134208602) (lf 1117015867454455960) (lf 1117015867454455960)) (node (lf 13872496543863466164312) (lf 990873291411587086) (lf 13872496543863466164312) (lf 13872496543863466164312)))) (node (node (node (lf 1630343) (lf 3227925) (lf 7010609506107596963860) (lf 1630343)) (node (lf 33538124849165) (lf 102263507599418) (lf 33538124849165) (lf 33538124849165)) (node (lf 5436416069) (lf 9150503890549486485550) (lf 5436416069) (lf 5436416069)) (node (lf 9003074083391570215076) (lf 1022405086678351898) (lf 9003074083391570215076) (lf 9003074083391570215076))) (node (node (lf 2214731791) (lf 3178833) (lf 990906277566218266) (lf 2214731791)) (node (lf 3959840803) (lf 1117010364258517078) (lf 3959840803) (lf 3959840803)) (node (lf 52232104501263) (lf 8265060181606887161914) (lf 52232104501263) (lf 52232104501263)) (node (lf 8389501029) (lf 124809335210040) (lf 8389501029) (lf 8389501029))) (node (node (lf 10268893333) (lf 3219847) (lf 8191201142220318539824) (lf 10268893333)) (node (lf 8120639513) (lf 11677679662) (lf 8120639513) (lf 8120639513)) (node (lf 48934106488855) (lf 8486511193479468286030) (lf 48934106488855) (lf 48934106488855)) (node (lf 2023651) (lf 990873291277369356) (lf 2023651) (lf 2023651))) (node (node (lf 125905692565667) (lf 810742499852582956) (lf 122059079008326) (lf 125905692565667)) (node (lf 8523341871) (lf 15033172058) (lf 8523341871) (lf 8523341871)) (node (lf 69825498701915) (lf 9372063008604333998182) (lf 69825498701915) (lf 69825498701915)) (node (lf 1121530463204868280) (lf 990883187016384526) (lf 1121530463204868280) (lf 1121530463204868280)))) (node (node (node (lf 1253521) (lf 3309861) (lf 990910675210141716) (lf 1253521)) (node (lf 130304812916909) (lf 112159112249420) (lf 130304812916909) (lf 130304812916909)) (node (lf 1663051) (lf 1008901980485795886) (lf 1663051) (lf 1663051)) (node (lf 66527500755045) (lf 1022420480244023328) (lf 66527500755045) (lf 66527500755045))) (node (node (lf 11879587985) (lf 3227993) (lf 101165807632416) (lf 11879587985)) (node (lf 33538930286613) (lf 1026943869403299936) (lf 33538930286613) (lf 33538930286613)) (node (lf 131406606491791) (lf 1135009369000984634) (lf 131406606491791) (lf 131406606491791)) (node (lf 1957999) (lf 15235268670) (lf 1957999) (lf 1957999))) (node (node (lf 10404369013426299748362) (lf 112159246352389) (lf 990899682509619256) (lf 10404369013426299748362)) (node (lf 94905178124558541550600218) (lf 136351522422836) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 135804653068487) (lf 136347495645268) (lf 135804653068487) (lf 135804653068487)) (node (lf 8389566549) (lf 7969714092754625363980) (lf 8389566549) (lf 8389566549))) (node (node (lf 10847144907794660253702) (lf 1135001673023848492) (lf 10847144907794660253702) (lf 10847144907794660253702)) (node (lf 1441185969646010416) (lf 138553901154406) (lf 1441185969646010416) (lf 1441185969646010416)) (node (lf 1144037465621446862) (lf 1022431474018287628) (lf 1144037465621446862) (lf 1144037465621446862)) (node (lf 139104664395965) (lf 107761669537806) (lf 139104664395965) (lf 139104664395965))))) (node (node (node (node (lf 1597573) (lf 1148555360443547838) (lf 7305604288900155785236) (lf 1597573)) (node (lf 11879653543) (lf 1144009971319816197) (lf 11879653543) (lf 11879653543)) (node (lf 97926090784102505085681668) (lf 9371873825534146887724) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 123709622460577) (lf 1022401787740766228) (lf 123709622460577) (lf 123709622460577))) (node (node (lf 7453250302387237781643) (lf 3391803) (lf 7305631313796454940698) (lf 7453250302387237781643)) (node (lf 105015240155303) (lf 1117005966212005966) (lf 105015240155303) (lf 105015240155303)) (node (lf 12249124496039062568972) (lf 8265060178308352278580) (lf 12249124496039062568972) (lf 12249124496039062568972)) (node (lf 9150634525732254580904) (lf 124809335046180) (lf 9150634525732254580904) (lf 9150634525732254580904))) (node (node (lf 3556974613) (lf 3506533) (lf 118757993938976) (lf 3556974613)) (node (lf 134702322458773) (lf 1144040757645852677) (lf 134702322458773) (lf 134702322458773)) (node (lf 14027432137) (lf 1135019264605634636) (lf 14027432137) (lf 14027432137)) (node (lf 15906709713) (lf 1022439175700070488) (lf 15906709713) (lf 15906709713))) (node (node (lf 1279055281669701644) (lf 14362402902) (lf 8191291220809935880252) (lf 1279055281669701644)) (node (lf 33539064504365) (lf 126457528238156) (lf 33539064504365) (lf 33539064504365)) (node (lf 123709622509769) (lf 8486529212276024311894) (lf 123709622509769) (lf 123709622509769)) (node (lf 16712130791) (lf 108861046964236) (lf 16712130791) (lf 16712130791)))) (node (node (node (lf 565253) (lf 3260681) (lf 90169885884436) (lf 565253)) (node (lf 11611234443) (lf 1035926879268028468) (lf 11611234443) (lf 11611234443)) (node (lf 118211393151171) (lf 9372062976718496792620) (lf 118211393151171) (lf 118211393151171)) (node (lf 59930162274341) (lf 1022405086409916438) (lf 59930162274341) (lf 59930162274341))) (node (node (lf 9961593089371192508422) (lf 3260743) (lf 990895282449776666) (lf 9961593089371192508422)) (node (lf 3288719405) (lf 138547391594580) (lf 3288719405) (lf 3288719405)) (node (lf 130306960629901) (lf 1008905279020679220) (lf 130306960629901) (lf 130306960629901)) (node (lf 1941675) (lf 1022420481317765168) (lf 1941675) (lf 1941675))) (node (node (lf 963853893275631750) (lf 3359091) (lf 122056797306916) (lf 963853893275631750)) (node (lf 12013854871) (lf 123156845821996) (lf 12013854871) (lf 12013854871)) (node (lf 48933972254741) (lf 8265105228598277226574) (lf 48933972254741) (lf 48933972254741)) (node (lf 974931) (lf 7010402336126691033100) (lf 974931) (lf 974931))) (node (node (lf 11476983971) (lf 16643981317) (lf 8191246189211708604484) (lf 11476983971)) (node (lf 103916399665325) (lf 15301640276) (lf 103916399665325) (lf 103916399665325)) (node (lf 12765696388194831515674) (lf 1144052852273938522) (lf 12765696388194831515674) (lf 12765696388194831515674)) (node (lf 136905775456473) (lf 6936651389728249266190) (lf 136905775456473) (lf 136905775456473)))) (node (node (node (lf 335889) (lf 3227927) (lf 990896381558767636) (lf 335889)) (node (lf 90673421238057828838834188) (lf 1026922978682372154) (lf 90673421238057828838834188) (lf 90673421238057828838834188)) (node (lf 7047094345) (lf 8412643134799017001006) (lf 7047094345) (lf 7047094345)) (node (lf 108203214782563847118798886) (lf 1022425977399590938) (lf 108203214782563847118798886) (lf 108203214782563847118798886))) (node (node (lf 3288473613) (lf 3342673) (lf 999920073890840602) (lf 3288473613)) (node (lf 12148170915) (lf 1144031962157006934) (lf 12148170915) (lf 12148170915)) (node (lf 114912858300615) (lf 9150512904345811009594) (lf 114912858300615) (lf 114912858300615)) (node (lf 8389500973) (lf 1022424880169648188) (lf 8389500973) (lf 8389500973))) (node (node (lf 10805780629) (lf 3441021) (lf 990899681972748336) (lf 10805780629)) (node (lf 16711622837) (lf 136351119769646) (lf 16711622837) (lf 16711622837)) (node (lf 122610110882003) (lf 9150621001731984375886) (lf 122610110882003) (lf 122610110882003)) (node (lf 2056403) (lf 82472767504396) (lf 2056403) (lf 2056403))) (node (node (lf 125906229469349) (lf 918828887084204037) (lf 14765654096) (lf 125906229469349)) (node (lf 140200551866543) (lf 16912449626) (lf 140200551866543) (lf 140200551866543)) (node (lf 69825364451415) (lf 1022399588180606988) (lf 69825364451415) (lf 69825364451415)) (node (lf 1007707) (lf 7305739393590442262542) (lf 1007707) (lf 1007707)))) (node (node (node (lf 1646745) (lf 3260711) (lf 122055723565076) (lf 1646745)) (node (lf 130304812884109) (lf 1026932871938015237) (lf 130304812884109) (lf 130304812884109)) (node (lf 5167996939) (lf 9298167915131978907694) (lf 5167996939) (lf 5167996939)) (node (lf 66527500738633) (lf 1022435873407041568) (lf 66527500738633) (lf 66527500738633))) (node (node (lf 1543675923) (lf 3391835) (lf 8191201133424225517600) (lf 1543675923)) (node (lf 93091568025198314593337364) (lf 1135030260460388448) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 8781650092566125297806) (lf 9298167921729048674362) (lf 8781650092566125297806) (lf 8781650092566125297806)) (node (lf 8523735119) (lf 15235317828) (lf 8523735119) (lf 8523735119))) (node (node (lf 12483518602) (lf 11678048302) (lf 108863999754296) (lf 12483518602)) (node (lf 105016045559979) (lf 113262180548666) (lf 105016045559979) (lf 105016045559979)) (node (lf 9076798002144061571270) (lf 1144037459110920276) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 7852433461) (lf 90169349013516) (lf 7852433461) (lf 7852433461))) (node (node (lf 127005338427555) (lf 810743599364210734) (lf 127005338427555) (lf 127005338427555)) (node (lf 1597507) (lf 139654889193596) (lf 1597507) (lf 1597507)) (node (lf 53332690018337) (lf 1044959917515800588) (lf 53332690018337) (lf 53332690018337)) (node (lf 1139548161054572732) (lf 990906276760911886) (lf 1139548161054572732) (lf 1139548161054572732))))) (node (node (node (node (lf 1597575) (lf 3195139) (lf 84672327663636) (lf 1597575)) (node (lf 12416524453) (lf 837768495663366196) (lf 12416524453) (lf 12416524453)) (node (lf 8412634141899923931268) (lf 963864884297777196) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 1013431976714698912) (lf 1022418280415428628) (lf 1013431976714698912) (lf 1013431976714698912))) (node (node (lf 81000834017446539126980612) (lf 3522875) (lf 8191075029336124031002) (lf 81000834017446539126980612)) (node (lf 131403519221903) (lf 1144027564110495822) (lf 131403519221903) (lf 131403519221903)) (node (lf 114912724082829) (lf 9150512901047276126260) (lf 114912724082829) (lf 114912724082829)) (node (lf 892971) (lf 16845668388) (lf 892971) (lf 892971))) (node (node (lf 99516071190675) (lf 3457383) (lf 122056528871456) (lf 99516071190675)) (node (lf 9002839869819446395028) (lf 1135043454465704056) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 15101206729) (lf 9371954907919625748556) (lf 15101206729) (lf 15101206729)) (node (lf 130857723298000) (lf 16846094424) (lf 130857723298000) (lf 130857723298000))) (node (node (lf 10805772432) (lf 1106010) (lf 118759872987196) (lf 10805772432)) (node (lf 68723570860077) (lf 13825114190) (lf 68723570860077) (lf 68723570860077)) (node (lf 136903762043033) (lf 9372062999808240975958) (lf 136903762043033) (lf 136903762043033)) (node (lf 17114783959) (lf 118756651761676) (lf 17114783959) (lf 17114783959)))) (node (node (node (lf 1613957) (lf 3162383) (lf 91269397528596) (lf 1613957)) (node (lf 12550758563) (lf 1135006071204577332) (lf 12550758563) (lf 12550758563)) (node (lf 8486466154191170060422) (lf 9371756733043346669614) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 107598678076771388835266596) (lf 1022425977131155478) (lf 107598678076771388835266596) (lf 107598678076771388835266596))) (node (node (lf 113811198697611) (lf 3440973) (lf 7674701303260138422298) (lf 113811198697611)) (node (lf 11879702697) (lf 117653784674309) (lf 11879702697) (lf 11879702697)) (node (lf 8707854109071898132620) (lf 9371954894725486215220) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 1958059) (lf 1022431476434206768) (lf 1958059) (lf 1958059))) (node (node (lf 3825410071) (lf 3506547) (lf 8191201136722760400934) (lf 3825410071)) (node (lf 1107989974287270054) (lf 138550008840236) (lf 1107989974287270054) (lf 1107989974287270054)) (node (lf 102762974708232082422267924) (lf 9371909873022863589454) (lf 102762974708232082422267924) (lf 102762974708232082422267924)) (node (lf 679987) (lf 5682263784414951669772) (lf 679987) (lf 679987))) (node (node (lf 55528357404707) (lf 16912523388) (lf 999920076709412932) (lf 55528357404707)) (node (lf 103916332548268) (lf 17046683732) (lf 103916332548268) (lf 103916332548268)) (node (lf 15034196172) (lf 9298194964217533874272) (lf 15034196172) (lf 15034196172)) (node (lf 136905641238713) (lf 6125012664882062114830) (lf 136905641238713) (lf 136905641238713)))) (node (node (node (lf 1187975) (lf 3195163) (lf 107762072190996) (lf 1187975)) (node (lf 97318390292621) (lf 1135009369739460666) (lf 97318390292621) (lf 97318390292621)) (node (lf 14564270279) (lf 963865983540953134) (lf 14564270279) (lf 14564270279)) (node (lf 128108608413863) (lf 1022439171539320858) (lf 128108608413863) (lf 128108608413863))) (node (node (lf 5436219409) (lf 3473749) (lf 8191093047033168429088) (lf 5436219409)) (node (lf 1466515) (lf 125353251864666) (lf 1466515) (lf 1466515)) (node (lf 114912858267791) (lf 1116994970223018042) (lf 114912858267791) (lf 114912858267791)) (node (lf 1941709) (lf 1022435875286089788) (lf 1941709) (lf 1941709))) (node (node (lf 14563942553) (lf 3359103) (lf 114361021104176) (lf 14563942553)) (node (lf 136901614280857) (lf 112162266251316) (lf 136901614280857) (lf 136901614280857)) (node (lf 135804653084887) (lf 9372062995410194464846) (lf 135804653084887) (lf 135804653084887)) (node (lf 1728691) (lf 7305604284502109274124) (lf 1728691) (lf 1728691))) (node (node (lf 8412526037914533249156) (lf 94566926155820) (lf 122060286967896) (lf 8412526037914533249156)) (node (lf 4228325425) (lf 136354475212896) (lf 4228325425) (lf 4228325425)) (node (lf 123710025162959) (lf 1022408384273760268) (lf 123710025162959) (lf 123710025162959)) (node (lf 2056379) (lf 8191201123528620867598) (lf 2056379) (lf 2056379)))) (node (node (node (lf 1812045835) (lf 3457325) (lf 7969714098252183502870) (lf 1812045835)) (node (lf 8707709976289488486540) (lf 1135019265209892940) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 13893214411) (lf 9150620984139798331438) (lf 13893214411) (lf 13893214411)) (node (lf 15638257893) (lf 15235022880) (lf 15638257893) (lf 15638257893))) (node (node (lf 3422773267) (lf 3539291) (lf 104464342564896) (lf 3422773267)) (node (lf 101716973740181) (lf 1035953267681312868) (lf 101716973740181) (lf 101716973740181)) (node (lf 53331750412365) (lf 9298194943326812946490) (lf 53331750412365) (lf 53331750412365)) (node (lf 2089199) (lf 124809335324742) (lf 2089199) (lf 2089199))) (node (node (lf 2214813709) (lf 12483338298) (lf 118759604551736) (lf 2214813709)) (node (lf 103916399583387) (lf 123157785346106) (lf 103916399583387) (lf 103916399583387)) (node (lf 9076798002144061472918) (lf 1135033558256894036) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 16980549861) (lf 6789194529629104635916) (lf 16980549861) (lf 16980549861))) (node (node (lf 1384489) (lf 963865986695086126) (lf 1384489) (lf 1384489)) (node (lf 13624713411) (lf 810742496966901804) (lf 13624713411) (lf 13624713411)) (node (lf 1585320401457315872) (lf 1022399588314824718) (lf 1585320401457315872) (lf 1585320401457315872)) (node (lf 69826975096895) (lf 118756785979406) (lf 69826975096895) (lf 69826975096895)))))) (node (node (node (node (node (lf 548875) (lf 14093884496544365527102) (lf 5903633724897170210836) (lf 548875)) (node (lf 3288670245) (lf 1026916381478387758) (lf 3288670245) (lf 3288670245)) (node (lf 8338874188302428700867) (lf 9297996777246626889772) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 123710025212065) (lf 1022431474152505358) (lf 123710025212065) (lf 123710025212065))) (node (node (lf 11476770955) (lf 3309873) (lf 103364159832086) (lf 11476770955)) (node (lf 26941189316623) (lf 963883578881130574) (lf 26941189316623) (lf 26941189316623)) (node (lf 927853687049044106) (lf 9372080992216517935150) (lf 927853687049044106) (lf 927853687049044106)) (node (lf 16712016101) (lf 1022420480512458788) (lf 16712016101) (lf 16712016101))) (node (node (lf 10403111059) (lf 3408225) (lf 990900780410650656) (lf 10403111059)) (node (lf 134702859493557) (lf 1144039658134208517) (lf 134702859493557) (lf 134702859493557)) (node (lf 12396644407632368042000) (lf 1144026463994544204) (lf 12396644407632368042000) (lf 12396644407632368042000)) (node (lf 16040911023) (lf 1022435876628267088) (lf 16040911023) (lf 16040911023))) (node (node (lf 2214764557) (lf 13825515598) (lf 104466221613116) (lf 2214764557)) (node (lf 9224218816401005428890) (lf 139650460008506) (lf 9224218816401005428890) (lf 9224218816401005428890)) (node (lf 66526963769431) (lf 1026938369496268886) (lf 66526963769431) (lf 66526963769431)) (node (lf 8523817079) (lf 990895281510252556) (lf 8523817079) (lf 8523817079)))) (node (node (node (lf 1597587) (lf 3449251) (lf 7969714097152671875092) (lf 1597587)) (node (lf 1400875) (lf 98964972666932) (lf 1400875) (lf 1400875)) (node (lf 56630151012419) (lf 1144008871808548908) (lf 56630151012419) (lf 56630151012419)) (node (lf 1876195) (lf 1022431474555158548) (lf 1876195) (lf 1876195))) (node (node (lf 918813498284261508) (lf 3522881) (lf 91269800181786) (lf 918813498284261508)) (node (lf 8781505959783715651750) (lf 8926216276) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 114912724033677) (lf 1026919677798547508) (lf 114912724033677) (lf 114912724033677)) (node (lf 811051) (lf 1022435873809694758) (lf 811051) (lf 811051))) (node (node (lf 98966248267908) (lf 3391851) (lf 96768029491236) (lf 98966248267908)) (node (lf 12416606359) (lf 98967589650476) (lf 12416606359) (lf 12416606359)) (node (lf 6107603027) (lf 9372062994310682837068) (lf 6107603027) (lf 6107603027)) (node (lf 129757943038128) (lf 1044959923018727518) (lf 129757943038128) (lf 129757943038128))) (node (node (lf 123156108083344) (lf 15301640197) (lf 107764890763326) (lf 123156108083344)) (node (lf 499757) (lf 126457662455886) (lf 499757) (lf 499757)) (node (lf 1117015867454570648) (lf 1144037459110920282) (lf 1117015867454570648) (lf 1117015867454570648)) (node (lf 2039929) (lf 6124985643284297842702) (lf 2039929) (lf 2039929)))) (node (node (node (lf 1171591) (lf 3326223) (lf 7969822183543728963604) (lf 1171591)) (node (lf 33538393350181) (lf 927843786745823290) (lf 33538393350181) (lf 33538393350181)) (node (lf 5436416071) (lf 9297996778346138517550) (lf 5436416071) (lf 5436416071)) (node (lf 9003074085041039229124) (lf 1044959918186889238) (lf 9003074085041039229124) (lf 9003074085041039229124))) (node (node (lf 927837190347636870) (lf 3440975) (lf 107762474844186) (lf 927837190347636870)) (node (lf 1466419) (lf 1026938371845161046) (lf 1466419) (lf 1466419)) (node (lf 44535523106831) (lf 9372062981116543303732) (lf 44535523106831) (lf 44535523106831)) (node (lf 1663147) (lf 16845766704) (lf 1663147) (lf 1663147))) (node (node (lf 3825475609) (lf 3424633) (lf 990893084902883376) (lf 3825475609)) (node (lf 1515577) (lf 113261375242286) (lf 1515577) (lf 1515577)) (node (lf 52232775721031) (lf 1135020364117262414) (lf 52232775721031) (lf 52232775721031)) (node (lf 2007251) (lf 7231790286609372577804) (lf 2007251) (lf 2007251))) (node (node (lf 88255274378863047984037892) (lf 17046683655) (lf 8191327255104513048646) (lf 88255274378863047984037892)) (node (lf 1564735) (lf 136353804124246) (lf 1564735) (lf 1564735)) (node (lf 1826911) (lf 9372063007504822370404) (lf 1826911) (lf 1826911)) (node (lf 1121531563521802424) (lf 990879888481452046) (lf 1121531563521802424) (lf 1121531563521802424)))) (node (node (node (lf 1253509) (lf 3178789) (lf 8191291198819703324692) (lf 1253509)) (node (lf 97318390243469) (lf 112159112200268) (lf 97318390243469) (lf 97318390243469)) (node (lf 14564335817) (lf 963865983809404974) (lf 14564335817) (lf 14564335817)) (node (lf 9076843046387410583718) (lf 1022408385615937568) (lf 9076843046387410583718) (lf 9076843046387410583718))) (node (node (lf 10805715085) (lf 3473751) (lf 96767761055776) (lf 10805715085)) (node (lf 31339638579221) (lf 138547525812314) (lf 31339638579221) (lf 31339638579221)) (node (lf 122609439694991) (lf 9298122885732774887482) (lf 122609439694991) (lf 122609439694991)) (node (lf 16980484301) (lf 16845865020) (lf 16980484301) (lf 16980484301))) (node (node (lf 6107127819) (lf 3506559) (lf 8191201146618365050936) (lf 6107127819)) (node (lf 32439015923739) (lf 123157382692916) (lf 32439015923739) (lf 32439015923739)) (node (lf 122609976631495) (lf 1117010363385823316) (lf 122609976631495) (lf 122609976631495)) (node (lf 8121131093) (lf 6936696424625011425292) (lf 8121131093) (lf 8121131093))) (node (node (lf 10846892702916925472774) (lf 1026915281966759980) (lf 10846892702916925472774) (lf 10846892702916925472774)) (node (lf 4094042145) (lf 138553766936676) (lf 4094042145) (lf 4094042145)) (node (lf 123160269340878) (lf 1022424876948422668) (lf 123160269340878) (lf 123160269340878)) (node (lf 1711436586065690684) (lf 7674728318260832927758) (lf 1711436586065690684) (lf 1711436586065690684))))) (node (node (node (node (lf 1138821) (lf 140203773386943) (lf 6789095454835348815892) (lf 1138821)) (node (lf 7046832169) (lf 1116988373152940039) (lf 7046832169) (lf 7046832169)) (node (lf 46734412161093) (lf 9371864818334892130348) (lf 46734412161093) (lf 46734412161093)) (node (lf 123709890961617) (lf 1044959917650018318) (lf 123709890961617) (lf 123709890961617))) (node (node (lf 13624270987) (lf 3522869) (lf 6125039693076896153626) (lf 13624270987)) (node (lf 91277957943850287122169870) (lf 1026933971449659397) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 12249124497688531386436) (lf 9297996781644673400884) (lf 12249124497688531386436) (lf 12249124497688531386436)) (node (lf 136904835899561) (lf 1022425978070679588) (lf 136904835899561) (lf 136904835899561))) (node (node (lf 14161240211) (lf 3391845) (lf 114359947362336) (lf 14161240211)) (node (lf 103915996881045) (lf 1117019160351539302) (lf 103915996881045) (lf 103915996881045)) (node (lf 15101206735) (lf 1008918473160212556) (lf 15101206735) (lf 15101206735)) (node (lf 16040927441) (lf 15235416144) (lf 16040927441) (lf 16040927441))) (node (node (lf 1279055281669750804) (lf 688135) (lf 108864268189756) (lf 1279055281669750804)) (node (lf 4094124077) (lf 13690945612) (lf 4094124077) (lf 4094124077)) (node (lf 103971162662587912732344344) (lf 8412724221582542372950) (lf 103971162662587912732344344) (lf 103971162662587912732344344)) (node (lf 8523800663) (lf 990899679556829196) (lf 8523800663) (lf 8523800663)))) (node (node (node (lf 106501) (lf 3178761) (lf 6493992585651732906004) (lf 106501)) (node (lf 11745468587) (lf 1008905281503756340) (lf 11745468587) (lf 11745468587)) (node (lf 98531217821732469624815622) (lf 9371972904725949218860) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 1876069) (lf 1044959918052671508) (lf 1876069) (lf 1876069))) (node (node (lf 1171471) (lf 3162439) (lf 990893083426488346) (lf 1171471)) (node (lf 8781505959233624260750) (lf 126452763508820) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 130306960629957) (lf 963869282344288308) (lf 130306960629957) (lf 130306960629957)) (node (lf 1941731) (lf 15235072038) (lf 1941731) (lf 1941731))) (node (node (lf 118207768879251) (lf 3539307) (lf 103365099356196) (lf 118207768879251)) (node (lf 12416508055) (lf 11543412780) (lf 12416508055) (lf 12416508055)) (node (lf 117661905731730) (lf 1117005965339295822) (lf 117661905731730) (lf 117661905731730)) (node (lf 958515) (lf 16846225512) (lf 958515) (lf 958515))) (node (node (lf 11208532131) (lf 15436128358) (lf 122058542137406) (lf 11208532131)) (node (lf 68723570810925) (lf 14362001492) (lf 68723570810925) (lf 68723570810925)) (node (lf 12765696389844703002698) (lf 1135033558256894042) (lf 12765696389844703002698) (lf 12765696389844703002698)) (node (lf 13872496543863466164280) (lf 8191020979543525720078) (lf 13872496543863466164280) (lf 13872496543863466164280)))) (node (node (node (lf 139271) (lf 3277077) (lf 990895282047123476) (lf 139271)) (node (lf 90671650296583557193433100) (lf 1008908580038639674) (lf 90671650296583557193433100) (lf 90671650296583557193433100)) (node (lf 5973286981) (lf 9371864819434403758126) (lf 5973286981) (lf 5973286981)) (node (lf 1892455) (lf 1022407285701640218) (lf 1892455) (lf 1892455))) (node (node (lf 3288473615) (lf 3211601) (lf 114359544709146) (lf 3288473615)) (node (lf 3959840787) (lf 1117010364392734806) (lf 3959840787) (lf 3959840787)) (node (lf 100949364644900102929465414) (lf 8412634134196832010298) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (node (lf 7315693645) (lf 1044959920468590648) (lf 7315693645) (lf 7315693645))) (node (node (lf 10805780631) (lf 3375485) (lf 103365904662576) (lf 10805780631)) (node (lf 11511308765289616048152) (lf 123156980039726) (lf 11511308765289616048152) (lf 11511308765289616048152)) (node (lf 52232641372183) (lf 9298167932724164952142) (lf 52232641372183) (lf 52232641372183)) (node (lf 2023635) (lf 8191020978444014092300) (lf 2023635) (lf 2023635))) (node (node (lf 125906229436579) (lf 837764092583575557) (lf 8191327260602071187536) (lf 125906229436579)) (node (lf 69823216705583) (lf 15301640282) (lf 69823216705583) (lf 69823216705583)) (node (lf 69825498701911) (lf 9372081032898448162936) (lf 69825498701911) (lf 69825498701911)) (node (lf 2056315) (lf 91268994875406) (lf 2056315) (lf 2056315)))) (node (node (node (lf 1384593) (lf 3162407) (lf 118757188632596) (lf 1384593)) (node (lf 130304007577741) (lf 112156226453511) (lf 130304007577741) (lf 130304007577741)) (node (lf 5302231115) (lf 1035923578652672046) (lf 5302231115) (lf 5302231115)) (node (lf 57731273498665) (lf 1022424878290599968) (lf 57731273498665) (lf 57731273498665))) (node (node (lf 14027071633) (lf 3277145) (lf 7674692299359418548256) (lf 14027071633)) (node (lf 31339638464533) (lf 1035951068658057312) (lf 31339638464533) (lf 31339638464533)) (node (lf 8781650092566125297862) (lf 1144016568389943354) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 8523735143) (lf 16845881406) (lf 8523735143) (lf 8523735143))) (node (node (lf 102264984453258) (lf 9060384773) (lf 107764488110136) (lf 102264984453258)) (node (lf 94905178115550791936065562) (lf 138550545711156) (lf 94905178115550791936065562) (lf 94905178115550791936065562)) (node (lf 122609976533143) (lf 138546787336276) (lf 122609976533143) (lf 122609976533143)) (node (lf 8389566517) (lf 990879888347234316) (lf 8389566517) (lf 8389566517))) (node (node (lf 11745435815) (lf 1135001673158066220) (lf 11745435815) (lf 11745435815)) (node (lf 1441185969646010400) (lf 139653412798566) (lf 1441185969646010400) (lf 1441185969646010400)) (node (lf 139652943757518) (lf 1022435872064864268) (lf 139652943757518) (lf 139652943757518)) (node (lf 139104127525053) (lf 990900779202691086) (lf 139104127525053) (lf 139104127525053))))) (node (node (node (node (lf 1138823) (lf 1148555359906676926) (lf 7674539170375017906196) (lf 1138823)) (node (lf 12416524455) (lf 1144009971790233646) (lf 12416524455) (lf 12416524455)) (node (lf 97926681079912863791333380) (lf 963864884029325356) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 1013431976714764496) (lf 1022405086275698708) (lf 1013431976714764496) (lf 1013431976714764496))) (node (node (lf 1155085) (lf 3440955) (lf 7674566195271317061658) (lf 1155085)) (node (lf 97318524477583) (lf 1135020364721520718) (lf 97318524477583) (lf 97318524477583)) (node (lf 12249124497688531337228) (lf 9371864822732938641460) (lf 12249124497688531337228) (lf 12249124497688531337228)) (node (lf 909421) (lf 1022439172210409508) (lf 909421) (lf 909421))) (node (node (lf 5704458261) (lf 3359079) (lf 999920074293493792) (lf 5704458261)) (node (lf 6936804533563976614036) (lf 1144040758115811430) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 15101206733) (lf 1144026463994593356) (lf 15101206733) (lf 15101206733)) (node (lf 15906709681) (lf 1044959922616074328) (lf 15906709681) (lf 15906709681))) (node (node (lf 1318945) (lf 737285) (lf 114361826410556) (lf 1318945)) (node (lf 4094124085) (lf 136353133035596) (lf 4094124085) (lf 4094124085)) (node (lf 136904298930391) (lf 9371972927815693402198) (lf 136904298930391) (lf 136904298930391)) (node (lf 16712130775) (lf 990906276626694156) (lf 16712130775) (lf 16712130775)))) (node (node (node (lf 1155205) (lf 3293449) (lf 6494001592850987663380) (lf 1155205)) (node (lf 11745452195) (lf 1116991672560844852) (lf 11745452195) (lf 11745452195)) (node (lf 127008023109831) (lf 9372080991117006307372) (lf 127008023109831) (lf 127008023109831)) (node (lf 107598678076773038304280644) (lf 1022408384944848918) (lf 107598678076773038304280644) (lf 107598678076773038304280644))) (node (node (lf 81605370723237347941498886) (lf 3293511) (lf 8191201130125690634266) (lf 81605370723237347941498886)) (node (lf 11215841098488869093392) (lf 139646433132549) (lf 11215841098488869093392) (lf 11215841098488869093392)) (node (lf 8707854109071898132676) (lf 1144013269855060020) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 1958115) (lf 1130506872374657072) (lf 1958115) (lf 1958115))) (node (node (lf 1253401) (lf 3391859) (lf 990888686185218086) (lf 1253401)) (node (lf 12819161239) (lf 125355869110316) (lf 12819161239) (lf 12819161239)) (node (lf 12544308436063486623812) (lf 8412679181188222074958) (lf 12544308436063486623812) (lf 12544308436063486623812)) (node (lf 974899) (lf 7674485122781442850828) (lf 974899) (lf 974899))) (node (node (lf 8338730055520019054755) (lf 16644087928) (lf 108864805060676) (lf 8338730055520019054755)) (node (lf 139100906021045) (lf 15435874388) (lf 139100906021045) (lf 139100906021045)) (node (lf 104576584825607806998102042) (lf 8486529217773582450784) (lf 104576584825607806998102042) (lf 104576584825607806998102042)) (node (lf 136905775456441) (lf 990874390923231246) (lf 136905775456441) (lf 136905775456441)))) (node (node (node (lf 598033) (lf 3277079) (lf 104463537258516) (lf 598033)) (node (lf 90673421238059478307602444) (lf 1035930177937129530) (lf 90673421238059478307602444) (lf 90673421238059478307602444)) (node (lf 7047159881) (lf 8486430111093989425198) (lf 7047159881) (lf 7047159881)) (node (lf 108203214755541699262988326) (lf 1022431474957811738) (lf 108203214755541699262988326) (lf 108203214755541699262988326))) (node (node (lf 5435957261) (lf 3375445) (lf 14765211674) (lf 5435957261)) (node (lf 12148170899) (lf 123154228576346) (lf 12148170899) (lf 12148170899)) (node (lf 122609573945547) (lf 9298086856935755857978) (lf 122609573945547) (lf 122609573945547)) (node (lf 7315497005) (lf 1022425979681292348) (lf 7315497005) (lf 7315497005))) (node (node (lf 12416393365) (lf 3473789) (lf 107763951239216) (lf 12416393365)) (node (lf 16711622825) (lf 138550143057966) (lf 16711622825) (lf 16711622825)) (node (lf 119311441748167) (lf 9298194954321929224270) (lf 119311441748167) (lf 119311441748167)) (node (lf 2056371) (lf 5903651734897633214476) (lf 2056371) (lf 2056371))) (node (node (lf 125906229502117) (lf 918828890909671468) (lf 122059750096976) (lf 125906229502117)) (node (lf 17114325167) (lf 17046683738) (lf 17114325167) (lf 17114325167)) (node (lf 69825364451407) (lf 1022401787203895308) (lf 69825364451407) (lf 69825364451407)) (node (lf 1007675) (lf 7674674275065304383502) (lf 1007675) (lf 1007675)))) (node (node (node (lf 1646761) (lf 3309863) (lf 127553281785876) (lf 1646761)) (node (lf 6936768500368374268044) (lf 1026932874152804428) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 5302214723) (lf 9371954891426951331886) (lf 5302214723) (lf 5302214723)) (node (lf 66527500738601) (lf 124809335013408) (lf 66527500738601) (lf 66527500738601))) (node (node (lf 1812111379) (lf 3440987) (lf 103364830920736) (lf 1812111379)) (node (lf 93091568025196665124454420) (lf 1144037459580928096) (lf 93091568025196665124454420) (lf 93091568025196665124454420)) (node (lf 8781650092566125265038) (lf 9371954898024021098554) (lf 8781650092566125265038) (lf 8781650092566125265038)) (node (lf 8523735087) (lf 16845930564) (lf 8523735087) (lf 8523735087))) (node (node (lf 102264984453258) (lf 12080021509) (lf 8191291218610912624696) (lf 102264984453258)) (node (lf 105016045559963) (lf 12482936890) (lf 105016045559963) (lf 105016045559963)) (node (lf 8191327264458147414166) (lf 1035953265466703956) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 16980582645) (lf 7010510422517748121612) (lf 16980582645) (lf 16980582645))) (node (node (lf 15503515811) (lf 837765197128482862) (lf 15503515811) (lf 15503515811)) (node (lf 4765294659) (lf 783720899202629676) (lf 4765294659) (lf 4765294659)) (node (lf 53332689952801) (lf 15234859020) (lf 53332689952801) (lf 53332689952801)) (node (lf 1139548160517701820) (lf 114358739402766) (lf 1139548160517701820) (lf 1139548160517701820))))) (node (node (node (node (lf 1204363) (lf 3227907) (lf 6051252713483388846100) (lf 1204363)) (node (lf 15637749925) (lf 837768495797583924) (lf 15637749925) (lf 15637749925)) (node (lf 1026930679425286276) (lf 8412679162496524402732) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 1013431976446263456) (lf 1022420479438716948) (lf 1013431976446263456) (lf 1013431976446263456))) (node (node (lf 95117487743115) (lf 3350935) (lf 87971265249306) (lf 95117487743115)) (node (lf 96218744414351) (lf 117653516222469) (lf 96218744414351) (lf 96218744414351)) (node (lf 121509793849541) (lf 9371873829932193398836) (lf 121509793849541) (lf 121509793849541)) (node (lf 909411) (lf 1022418281623388198) (lf 909411) (lf 909411))) (node (node (lf 810731505810817156) (lf 3506535) (lf 127554087092256) (lf 810731505810817156)) (node (lf 9002857884217955877012) (lf 1144050653720461432) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 15101206673) (lf 8486529206778466173004) (lf 15101206673) (lf 15101206673)) (node (lf 130857723297968) (lf 124809469722718) (lf 130857723297968) (lf 130857723297968))) (node (node (lf 123156108083344) (lf 15033171973) (lf 999920076172542012) (lf 123156108083344)) (node (lf 8389107771) (lf 117661569302606) (lf 8389107771) (lf 8389107771)) (node (lf 136904298930377) (lf 9372081014206750490710) (lf 136904298930377) (lf 136904298930377)) (node (lf 2089207) (lf 999920072951316492) (lf 2089207) (lf 2089207)))) (node (node (node (lf 122887) (lf 3211535) (lf 6789194534027151147028) (lf 122887)) (node (lf 12550758539) (lf 1144013270325116980) (lf 12550758539) (lf 12550758539)) (node (lf 8486466157489772093574) (lf 7600896323561772761134) (lf 8486466157489772093574) (lf 8486466157489772093574)) (node (lf 134705812644037) (lf 1022431474689376278) (lf 134705812644037) (lf 134705812644037))) (node (node (lf 783705509597364358) (lf 3457357) (lf 990896381961420826) (lf 783705509597364358)) (node (lf 11879702673) (lf 117656670388310) (lf 11879702673) (lf 11879702673)) (node (lf 8707854107422429315212) (lf 9298185932829023305780) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 1859787) (lf 1022435874480783408) (lf 1859787) (lf 1859787))) (node (node (lf 5972893719) (lf 3539315) (lf 103365233573926) (lf 5972893719)) (node (lf 1107989974287270038) (lf 139649520484396) (lf 1107989974287270038) (lf 1107989974287270038)) (node (lf 12544308434414017740820) (lf 1008919572671840334) (lf 12544308434414017740820) (lf 12544308434414017740820)) (node (lf 111830139851395718072385586) (lf 5903624713299868942348) (lf 111830139851395718072385586) (lf 111830139851395718072385586))) (node (node (lf 55528357437477) (lf 16912449543) (lf 14765555780) (lf 55528357437477)) (node (lf 1135011022429913260) (lf 14362034262) (lf 1135011022429913260) (lf 1135011022429913260)) (node (lf 16913268957) (lf 9371981940512506298464) (lf 16913268957) (lf 16913268957)) (node (lf 136905641107641) (lf 7010456380421731205134) (lf 136905641107641) (lf 136905641107641)))) (node (node (node (lf 1253511) (lf 3375389) (lf 990900779605344276) (lf 1253511)) (node (lf 103915460059301) (lf 1144016568860000314) (lf 103915460059301) (lf 103915460059301)) (node (lf 15638012103) (lf 95663552102446) (lf 15638012103) (lf 15638012103)) (node (lf 131407143297191) (lf 1044959918455324698) (lf 131407143297191) (lf 131407143297191))) (node (node (lf 9731956877) (lf 3490133) (lf 90170691190816) (lf 9731956877)) (node (lf 12550824099) (lf 125353386082394) (lf 12550824099) (lf 12550824099)) (node (lf 122609573945487) (lf 1144016568389894202) (lf 122609573945487) (lf 122609573945487)) (node (lf 1941677) (lf 124809335242812) (lf 1941677) (lf 1941677))) (node (node (lf 14564139161) (lf 3383707) (lf 118759067680816) (lf 14564139161)) (node (lf 1116994424494424216) (lf 113261777895476) (lf 1116994424494424216) (lf 1116994424494424216)) (node (lf 122610110881943) (lf 9372081009808703979598) (lf 122610110881943) (lf 122610110881943)) (node (lf 9224480056518695862450) (lf 7674539165976971395084) (lf 9224480056518695862450) (lf 9224480056518695862450))) (node (node (lf 8412526040113556504708) (lf 94564040146949) (lf 14899970142) (lf 8412526040113556504708)) (node (lf 4228325409) (lf 138553498501216) (lf 4228325409) (lf 4228325409)) (node (lf 140202833862871) (lf 1022413881831981068) (lf 140202833862871) (lf 140202833862871)) (node (lf 2072701) (lf 103363622961166) (lf 2072701) (lf 2072701)))) (node (node (node (lf 1812062219) (lf 3506477) (lf 990879889018322966) (lf 1812062219)) (node (lf 8707709974640019669132) (lf 1144026464464650316) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 13758980291) (lf 9298194936729743179822) (lf 13758980291) (lf 13758980291)) (node (lf 136904835916005) (lf 16845635616) (lf 136904835916005) (lf 136904835916005))) (node (node (lf 10134659219) (lf 3162463) (lf 990899680899006496) (lf 10134659219)) (node (lf 103915996995749) (lf 1117018060839911524) (lf 103915996995749) (lf 103915996995749)) (node (lf 53331750412305) (lf 9372080998813587701818) (lf 53331750412305) (lf 53331750412305)) (node (lf 1958095) (lf 1022439174492110918) (lf 1958095) (lf 1958095))) (node (node (lf 4093911067) (lf 12483354682) (lf 14765457464) (lf 4093911067)) (node (lf 105015911211163) (lf 125356808634426) (lf 105015911211163) (lf 105015911211163)) (node (lf 9076798001593970114710) (lf 1144040757645852756) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 16980549813) (lf 990888684440387596) (lf 16980549813) (lf 16980549813))) (node (node (lf 2751782949) (lf 963865986829303854) (lf 2751782949) (lf 2751782949)) (node (lf 14161584323) (lf 8264952087519248678956) (lf 14161584323) (lf 14161584323)) (node (lf 1585320401457250336) (lf 1022401787338113038) (lf 1585320401457250336) (lf 1585320401457250336)) (node (lf 69826438225983) (lf 999920073085534222) (lf 69826438225983) (lf 69826438225983)))))) (node (node (node (node (node (lf 286739) (lf 115457101795695841518534718) (lf 7969669061156398088212) (lf 286739)) (node (lf 3825541157) (lf 1035923580733145134) (lf 3825541157) (lf 3825541157)) (node (lf 1613893) (lf 9371783753541599313964) (lf 1613893) (lf 1613893)) (node (lf 123710025179345) (lf 1022435872199081998) (lf 123710025179345) (lf 123710025179345))) (node (node (lf 13624254603) (lf 3375413) (lf 14765178902) (lf 13624254603)) (node (lf 34637904994319) (lf 963883579015348302) (lf 34637904994319) (lf 34637904994319)) (node (lf 1679437) (lf 7527109350565335220276) (lf 1679437) (lf 1679437)) (node (lf 15638241481) (lf 1130506871569350692) (lf 15638241481) (lf 15638241481))) (node (node (lf 12013723795) (lf 3490145) (lf 8191246169420499304480) (lf 12013723795)) (node (lf 101716973625493) (lf 1144039658604183652) (lf 101716973625493) (lf 101716973625493)) (node (lf 123709085573325) (lf 8486466156383682871372) (lf 123709085573325) (lf 123709085573325)) (node (lf 17114718415) (lf 124809335406672) (lf 17114718415) (lf 17114718415))) (node (node (lf 4093911061) (lf 13825531982) (lf 990899682778054716) (lf 4093911061)) (node (lf 9224227823600260169882) (lf 113263388508236) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 66526963769429) (lf 1117010363385856086) (lf 66526963769429) (lf 66526963769429)) (node (lf 8121147495) (lf 8191201122429109239820) (lf 8121147495) (lf 8121147495)))) (node (node (node (lf 1597603) (lf 3514795) (lf 990879888884105236) (lf 1597603)) (node (lf 3154485291) (lf 98961684070407) (lf 3154485291) (lf 3154485291)) (node (lf 56630687948871) (lf 9298167914032467279916) (lf 56630687948871) (lf 56630687948871)) (node (lf 1892579) (lf 1022435872601735188) (lf 1892579) (lf 1892579))) (node (node (lf 7527046280383705464964) (lf 3547567) (lf 6789194537325686030362) (lf 7527046280383705464964)) (node (lf 8781442908838841073806) (lf 123154228576340) (lf 8781442908838841073806) (lf 8781442908838841073806)) (node (lf 130306960662733) (lf 1116991671688134708) (lf 130306960662733) (lf 130306960662733)) (node (lf 614443) (lf 124809335062566) (lf 614443) (lf 614443))) (node (node (lf 1237015) (lf 3441003) (lf 990893084097576996) (lf 1237015)) (node (lf 12819308711) (lf 102266124582956) (lf 12819308711) (lf 12819308711)) (node (lf 6107619411) (lf 9372081008709192351820) (lf 6107619411) (lf 6107619411)) (node (lf 974965) (lf 15235530846) (lf 974965) (lf 974965))) (node (node (lf 1335331) (lf 15301910628) (lf 114361960628286) (lf 1335331)) (node (lf 8389107757) (lf 136353267253326) (lf 8389107757) (lf 8389107757)) (node (lf 1117012018962432152) (lf 1035953265466703962) (lf 1117012018962432152) (lf 1117012018962432152)) (node (lf 66528440164409) (lf 6493920524759159963662) (lf 66528440164409) (lf 66528440164409)))) (node (node (node (lf 1237127) (lf 3178773) (lf 990893083023835156) (lf 1237127)) (node (lf 26941055082509) (lf 102260219002885) (lf 26941055082509) (lf 26941055082509)) (node (lf 5973286983) (lf 7600977388355065577518) (lf 5973286983) (lf 5973286983)) (node (lf 9003074085041039229092) (lf 15234940950) (lf 9003074085041039229092) (lf 9003074085041039229092))) (node (node (lf 1187857) (lf 3457359) (lf 990900780007997466) (lf 1187857)) (node (lf 3959857203) (lf 1035945571099918422) (lf 3959857203) (lf 3959857203)) (node (lf 61029271347279) (lf 9372080995515052818484) (lf 61029271347279) (lf 61029271347279)) (node (lf 9224444023323630321834) (lf 1022420481854636088) (lf 9224444023323630321834) (lf 9224444023323630321834))) (node (node (lf 5972959257) (lf 3449251) (lf 8191183127821809025072) (lf 5972959257)) (node (lf 8120639541) (lf 11677630510) (lf 8120639541) (lf 8120639541)) (node (lf 65427317923927) (lf 1144027563506221134) (lf 65427317923927) (lf 65427317923927)) (node (lf 2007219) (lf 7674512144379207122956) (lf 2007219) (lf 2007219))) (node (node (lf 88255274414894044227608580) (lf 17046757502) (lf 999920076843630662) (lf 88255274414894044227608580)) (node (lf 4228341807) (lf 138552827412566) (lf 4228341807) (lf 4228341807)) (node (lf 53332690034775) (lf 9372081021903331885156) (lf 53332690034775) (lf 53332690034775)) (node (lf 9187586568371679461560) (lf 87970459942926) (lf 9187586568371679461560) (lf 9187586568371679461560)))) (node (node (node (lf 1384581) (lf 3195173) (lf 8560226080294565445652) (lf 1384581)) (node (lf 130304007577765) (lf 963882479369502796) (lf 130304007577765) (lf 130304007577765)) (node (lf 15638077641) (lf 9150548926545760272430) (lf 15638077641) (lf 15638077641)) (node (lf 9076870067985174806694) (lf 1022413883174158368) (lf 9076870067985174806694) (lf 9076870067985174806694))) (node (node (lf 11879456909) (lf 3490135) (lf 6936804522011184791584) (lf 11879456909)) (node (lf 29140480991253) (lf 139646903238746) (lf 29140480991253) (lf 29140480991253)) (node (lf 131406606491847) (lf 1008908577555562554) (lf 131406606491847) (lf 131406606491847)) (node (lf 16980484269) (lf 1022431477373730878) (lf 16980484269) (lf 16980484269))) (node (node (lf 6107389979) (lf 3539327) (lf 103366441533496) (lf 6107389979)) (node (lf 94905178124558541550665770) (lf 125356405981236) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (node (lf 122609976631447) (lf 1144031961552699476) (lf 122609976631447) (lf 122609976631447)) (node (lf 8121131061) (lf 7010483400919983849484) (lf 8121131061) (lf 8121131061))) (node (node (lf 88859811084653856798556166) (lf 1035922481221517356) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 3825606689) (lf 139653278580836) (lf 3825606689) (lf 3825606689)) (node (lf 139653010940118) (lf 1130511268005314572) (lf 139653010940118) (lf 139653010940118)) (node (lf 14020088513050675347516) (lf 990899679691046926) (lf 14020088513050675347516) (lf 14020088513050675347516))))) (node (node (node (node (lf 1204357) (lf 1148555360443678942) (lf 6936669407425293664276) (lf 1204357)) (node (lf 7046897705) (lf 1135002772535476270) (lf 7046897705) (lf 7046897705)) (node (lf 55531042054213) (lf 8486430109994477797420) (lf 55531042054213) (lf 55531042054213)) (node (lf 123709890961569) (lf 15234875406) (lf 123709890961569) (lf 123709890961569))) (node (node (lf 11476885643) (lf 3309881) (lf 6936696432321592819738) (lf 11476885643)) (node (lf 105015240155307) (lf 1026933973664432206) (lf 105015240155307) (lf 105015240155307)) (node (lf 12248998395249496195084) (lf 9371783757939645825076) (lf 12248998395249496195084) (lf 12248998395249496195084)) (node (lf 16712016073) (lf 1022431475628900388) (lf 16712016073) (lf 16712016073))) (node (node (lf 7748434236364146507923) (lf 3424613) (lf 990910676015448096) (lf 7748434236364146507923)) (node (lf 134702859460773) (lf 1135033558861054054) (lf 134702859460773) (lf 134702859460773)) (node (lf 14027448465) (lf 1026932871938129996) (lf 14027448465) (lf 14027448465)) (node (lf 16040927409) (lf 16846028880) (lf 16040927409) (lf 16040927409))) (node (node (lf 1279055281669750796) (lf 1106004) (lf 7969930291925018607676) (lf 1279055281669750796)) (node (lf 499771) (lf 123158993305676) (lf 499771) (lf 499771)) (node (lf 103972048137830297584074776) (lf 9298167937122211463254) (lf 103972048137830297584074776) (lf 103972048137830297584074776)) (node (lf 7986798679) (lf 107761535320076) (lf 7986798679) (lf 7986798679)))) (node (node (node (lf 172037) (lf 3211529) (lf 990882087907393556) (lf 172037)) (node (lf 11611234467) (lf 1026919680013271092) (lf 11611234467) (lf 11611234467)) (node (lf 98531217821735768226848774) (lf 9298194935630231552044) (lf 98531217821735768226848774) (lf 98531217821735768226848774)) (node (lf 59930430971973) (lf 15234924564) (lf 59930430971973) (lf 59930430971973))) (node (node (lf 43433863553039) (lf 3211591) (lf 101165404979226) (lf 43433863553039)) (node (lf 1450033) (lf 136348368306260) (lf 1450033) (lf 1450033)) (node (lf 121509793800333) (lf 9150548929844295155764) (lf 121509793800333) (lf 121509793800333)) (node (lf 2056429) (lf 16845684774) (lf 2056429) (lf 2056429))) (node (node (lf 14429659287) (lf 3285391) (lf 990899681167441956) (lf 14429659287)) (node (lf 16577405079) (lf 117659287601196) (lf 16577405079) (lf 16577405079)) (node (lf 48933972369477) (lf 1144027563506171982) (lf 48933972369477) (lf 48933972369477)) (node (lf 1007735) (lf 5903597691702104670220) (lf 1007735) (lf 1007735))) (node (node (lf 11476967587) (lf 15435874311) (lf 127556100358206) (lf 11476967587)) (node (lf 8389107765) (lf 737364) (lf 8389107765) (lf 8389107765)) (node (lf 12765696389844703002650) (lf 1144040757645852762) (lf 12765696389844703002650) (lf 12765696389844703002650)) (node (lf 13872496543863466033208) (lf 8559955861018387841038) (lf 13872496543863466033208) (lf 13872496543863466033208)))) (node (node (node (lf 598021) (lf 3162391) (lf 8191201126827155750932) (lf 598021)) (node (lf 90673421238059478307651620) (lf 1026922976333217797) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (node (lf 7047028805) (lf 927837186387722286) (lf 7047028805) (lf 7047028805)) (node (lf 57731273252903) (lf 1022413882771505178) (lf 57731273252903) (lf 57731273252903))) (node (node (lf 5435957263) (lf 3244369) (lf 990910675612794906) (lf 5435957263)) (node (lf 1482931) (lf 1135024762902249558) (lf 1482931) (lf 1482931)) (node (lf 100949364644900102929465358) (lf 9371864826031473524794) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 7315693613) (lf 15235219512) (lf 7315693613) (lf 7315693613))) (node (node (lf 12416393367) (lf 3391869) (lf 990896383437815856) (lf 12416393367)) (node (lf 12416622761) (lf 125356003328046) (lf 12416622761) (lf 12416622761)) (node (lf 103367511432038939215151174) (lf 9150611994532729618510) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 2023603) (lf 8559955859918876213260) (lf 2023603) (lf 2023603))) (node (node (lf 99517413531813) (lf 837764097616855084) (lf 118761215164496) (lf 99517413531813)) (node (lf 12819325103) (lf 15435874394) (lf 12819325103) (lf 12819325103)) (node (lf 69825498701903) (lf 1022395190134030348) (lf 69825498701903) (lf 69825498701903)) (node (lf 1024123) (lf 990888684574605326) (lf 1024123) (lf 1024123)))) (node (node (node (lf 1646737) (lf 3211559) (lf 999920073488187412) (lf 1646737)) (node (lf 103915460010125) (lf 112159246467148) (lf 103915460010125) (lf 103915460010125)) (node (lf 5167996995) (lf 1144009971320176686) (lf 5167996995) (lf 5167996995)) (node (lf 66527500755017) (lf 1022425977802244128) (lf 66527500755017) (lf 66527500755017))) (node (node (lf 14027202705) (lf 3342681) (lf 7969840204539308245024) (lf 14027202705)) (node (lf 33538661720085) (lf 1117015861816655968) (lf 33538661720085) (lf 33538661720085)) (node (lf 8191291231262545068174) (lf 8412724206189379584058) (lf 8191291231262545068174) (lf 8191291231262545068174)) (node (lf 7449927759) (lf 1022425980218163268) (lf 7449927759) (lf 7449927759))) (node (node (lf 10403070090) (lf 11543830572) (lf 7674737348549831868472) (lf 10403070090)) (node (lf 94905178124557991190806554) (lf 139650057355316) (lf 94905178124557991190806554) (lf 94905178124557991190806554)) (node (lf 135804653068439) (lf 139646433181780) (lf 135804653068439) (lf 135804653068439)) (node (lf 7852564565) (lf 8191075021639542636556) (lf 7852564565) (lf 7852564565))) (node (node (lf 15503532199) (lf 1144008872278605868) (lf 15503532199) (lf 15503532199)) (node (lf 1441185969645944864) (lf 138555109113976) (lf 1441185969645944864) (lf 1441185969645944864)) (node (lf 1843297) (lf 124809334849548) (lf 1843297) (lf 1843297)) (node (lf 1139548161054703836) (lf 8191246159524894654478) (lf 1139548161054703836) (lf 1139548161054703836))))) (node (node (node (node (lf 1204359) (lf 9408965512754617893054) (lf 7969687075554907602964) (lf 1204359)) (node (lf 15637749927) (lf 1144009971924451374) (lf 15637749927) (lf 15637749927)) (node (lf 97926681115943860034904068) (lf 1116987273641623596) (lf 97926681115943860034904068) (lf 97926681115943860034904068)) (node (lf 8302034753247350751392) (lf 1022407285298987028) (lf 8302034753247350751392) (lf 8302034753247350751392))) (node (node (lf 5167521805) (lf 3473723) (lf 7969714100451206758426) (lf 5167521805)) (node (lf 131403519221927) (lf 1135020364855738446) (lf 131403519221927) (lf 131403519221927)) (node (lf 114912724082885) (lf 927840485325258804) (lf 114912724082885) (lf 114912724082885)) (node (lf 893027) (lf 1044959919126413348) (lf 893027) (lf 893027))) (node (node (lf 5704687637) (lf 3408231) (lf 14765260832) (lf 5704687637)) (node (lf 9002857885867424759972) (lf 1144040757645852679) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 123709085556881) (lf 8486511192379956658252) (lf 123709085556881) (lf 123709085556881)) (node (lf 15906513073) (lf 14496325720) (lf 15906513073) (lf 15906513073))) (node (node (lf 270361) (lf 1089626) (lf 990910677894496316) (lf 270361)) (node (lf 68723570860085) (lf 138552156323916) (lf 68723570860085) (lf 68723570860085)) (node (lf 123709622509721) (lf 9298194958719975735382) (lf 123709622509721) (lf 123709622509721)) (node (lf 2040055) (lf 114358605185036) (lf 2040055) (lf 2040055)))) (node (node (node (lf 1220741) (lf 3326217) (lf 7010510426915794632724) (lf 1220741)) (node (lf 12550791339) (lf 1116991671687872519) (lf 12550791339) (lf 12550791339)) (node (lf 7896134315035445444742) (lf 810743596478529582) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 107598678076773038304280612) (lf 1022413882503069718) (lf 107598678076773038304280612) (lf 107598678076773038304280612))) (node (node (lf 9961593105863934074886) (lf 3342663) (lf 103364428267546) (lf 9961593105863934074886)) (node (lf 97318524526761) (lf 139646903238740) (lf 97318524526761) (lf 97318524526761)) (node (lf 8117504253868195217548) (lf 8412724202890844700724) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 2056431) (lf 1022424879364341808) (lf 2056431) (lf 2056431))) (node (node (lf 1677910037) (lf 3424627) (lf 96768163708966) (lf 1677910037)) (node (lf 16577257623) (lf 126455380754476) (lf 16577257623) (lf 16577257623)) (node (lf 12544182333624451366932) (lf 9150548944137946316878) (lf 12544182333624451366932) (lf 12544182333624451366932)) (node (lf 811091) (lf 990869992742436876) (lf 811091) (lf 811091))) (node (node (lf 1351717) (lf 16644104312) (lf 8191291225207982391364) (lf 1351717)) (node (lf 139100906021037) (lf 16643981396) (lf 139100906021037) (lf 139100906021037)) (node (lf 139103322218701) (lf 9298185957018279116896) (lf 139103322218701) (lf 139103322218701)) (node (lf 136905775325369) (lf 82472901722126) (lf 136905775325369) (lf 136905775325369)))) (node (node (node (lf 598057) (lf 3293463) (lf 7969876226739257507860) (lf 598057)) (node (lf 97318390292645) (lf 1116994971095728186) (lf 97318390292645) (lf 97318390292645)) (node (lf 13490512069) (lf 9150512897748741242926) (lf 13490512069) (lf 13490512069)) (node (lf 108203214782563297027211302) (lf 1022435873004388378) (lf 108203214782563297027211302) (lf 108203214782563297027211302))) (node (node (lf 3288604689) (lf 3391829) (lf 122056126218266) (lf 3288604689)) (node (lf 1532083) (lf 123154362794074) (lf 1532083) (lf 1532083)) (node (lf 114912858300559) (lf 963872580610719802) (lf 114912858300559) (lf 114912858300559)) (node (lf 1941733) (lf 1130512370738184252) (lf 1941733) (lf 1941733))) (node (node (lf 14563877013) (lf 3506557) (lf 108863462883376) (lf 14563877013)) (node (lf 16711622809) (lf 139649654702126) (lf 16711622809) (lf 16711622809)) (node (lf 119311441748119) (lf 9371981930616901648462) (lf 119311441748119) (lf 119311441748119)) (node (lf 1859795) (lf 6936669403027247153164) (lf 1859795) (lf 1859795))) (node (node (lf 6641602578041397330052) (lf 927836090164428844) (lf 999920078051590232) (lf 6641602578041397330052)) (node (lf 139650796044462) (lf 125359358771296) (lf 139650796044462) (lf 139650796044462)) (node (lf 69825364418639) (lf 1022405085738827788) (lf 69825364418639) (lf 69825364418639)) (node (lf 2072827) (lf 8191183109130111352846) (lf 2072827) (lf 2072827)))) (node (node (node (lf 7379454317793767374980) (lf 3375405) (lf 990876590483390486) (lf 7379454317793767374980)) (node (lf 8707709976289488486564) (lf 1035940073407561804) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 6107553867) (lf 9150611976940543574062) (lf 6107553867) (lf 6107553867)) (node (lf 13282196222757367775272) (lf 1022439171941974048) (lf 13282196222757367775272) (lf 13282196222757367775272))) (node (node (lf 3422724115) (lf 3473755) (lf 990896382364074016) (lf 3422724115)) (node (lf 93091568025198314593222676) (lf 1144037459715145824) (lf 93091568025198314593222676) (lf 93091568025198314593222676)) (node (lf 8781650092016033906830) (lf 9298185936127558189114) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 7449731119) (lf 1022431477910601798) (lf 7449731119) (lf 7449731119))) (node (node (lf 102264984453258) (lf 12080685108) (lf 114361557975096) (lf 102264984453258)) (node (lf 103916399648939) (lf 117660227125306) (lf 103916399648939) (lf 103916399648939)) (node (lf 9076798002144061571222) (lf 1144039658134208596) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 16712114405) (lf 990883186882166796) (lf 16712114405) (lf 16712114405))) (node (node (lf 15503581351) (lf 918829990421299246) (lf 15503581351) (lf 15503581351)) (node (lf 5033746499) (lf 9371729710346070769708) (lf 5033746499) (lf 5033746499)) (node (lf 53332287299617) (lf 16845471756) (lf 53332287299617) (lf 53332287299617)) (node (lf 9335178535360133824700) (lf 990910674807488526) (lf 9335178535360133824700) (lf 9335178535360133824700))))) (node (node (node (node (lf 1335435) (lf 3293443) (lf 6936696429023057936404) (lf 1335435)) (node (lf 12416589993) (lf 918833288956182580) (lf 12416589993) (lf 12416589993)) (node (lf 1026932878448541828) (lf 9371909854331165917228) (lf 1026932878448541828) (lf 1026932878448541828)) (node (lf 1013430876934635680) (lf 1022424877485293588) (lf 1013430876934635680) (lf 1013430876934635680))) (node (node (lf 112711552835723) (lf 3375425) (lf 990882088310046746) (lf 112711552835723)) (node (lf 105015105904783) (lf 117656670355540) (lf 105015105904783) (lf 105015105904783)) (node (lf 112713566560397) (lf 963869282075836468) (lf 112713566560397) (lf 112713566560397)) (node (lf 909387) (lf 1130506871703568422) (lf 909387) (lf 909387))) (node (node (lf 83572884127876) (lf 3211625) (lf 6936768495413189017636) (lf 83572884127876)) (node (lf 9002857885867424645268) (lf 1144052852743716988) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 8265082710607389065360) (lf 9371972922318135263308) (lf 8265082710607389065360) (lf 8265082710607389065360)) (node (lf 1071986469257216176) (lf 1802339) (lf 1071986469257216176) (lf 1071986469257216176))) (node (node (lf 15033704600) (lf 15033475168) (lf 14765490236) (lf 15033704600)) (node (lf 4094074925) (lf 13825163342) (lf 4094074925) (lf 4094074925)) (node (lf 136904298930329) (lf 1026943867054456922) (lf 136904298930329) (lf 136904298930329)) (node (lf 16577781975) (lf 14765096972) (lf 16577781975) (lf 16577781975)))) (node (node (node (lf 188423) (lf 3244303) (lf 7010555462912068419604) (lf 188423)) (node (lf 6862972516324592599178) (lf 1144013270459334708) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 8486466157489704943750) (lf 837765193840148526) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 134705812644005) (lf 1022435872735952918) (lf 134705812644005) (lf 134705812644005))) (node (node (lf 927820697673220230) (lf 3490125) (lf 8191210137324945391642) (lf 927820697673220230)) (node (lf 11879686313) (lf 117656804606038) (lf 11879686313) (lf 11879686313)) (node (lf 8707854109071898083468) (lf 9371972909123995729972) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 1859755) (lf 124809335144496) (lf 1859755) (lf 1859755))) (node (node (lf 2214797333) (lf 3252619) (lf 990896382766727206) (lf 2214797333)) (node (lf 1107986675349635222) (lf 98967723868206) (lf 1107986675349635222) (lf 1107986675349635222)) (node (lf 12544308436063486509076) (lf 1026933971449757774) (lf 12544308436063486509076) (lf 12544308436063486509076)) (node (lf 2023669) (lf 6493920523659648335884) (lf 2023669) (lf 2023669))) (node (node (lf 55528894308389) (lf 16912539772) (lf 122058944790596) (lf 55528894308389)) (node (lf 138551150198964) (lf 123159664394326) (lf 138551150198964) (lf 138551150198964)) (node (lf 138553499295948) (lf 9372063005305799114848) (lf 138553499295948) (lf 138553499295948)) (node (lf 136904835801273) (lf 990876589946519566) (lf 136904835801273) (lf 136904835801273)))) (node (node (node (lf 1384583) (lf 3440925) (lf 8191246162823429537812) (lf 1384583)) (node (lf 95119232770189) (lf 1144016568994218042) (lf 95119232770189) (lf 95119232770189)) (node (lf 14027399365) (lf 1035923578652622894) (lf 14027399365) (lf 14027399365)) (node (lf 135805189808295) (lf 15234973722) (lf 135805189808295) (lf 135805189808295))) (node (node (lf 10805715087) (lf 3359063) (lf 8191102054232423186464) (lf 10805715087)) (node (lf 12550824083) (lf 126452763508826) (lf 12550824083) (lf 12550824083)) (node (lf 131405666967695) (lf 963872580879171642) (lf 131405666967695) (lf 131405666967695)) (node (lf 16980484325) (lf 1044959920737026108) (lf 16980484325) (lf 16980484325))) (node (node (lf 7969822190145161576596) (lf 3408255) (lf 14765391920) (lf 7969822190145161576596)) (node (lf 1531963) (lf 12080283700) (lf 1531963) (lf 1531963)) (node (lf 135804250415303) (lf 1008923970718318676) (lf 135804250415303) (lf 135804250415303)) (node (lf 2007157) (lf 7969687071156861091852) (lf 2007157) (lf 2007157))) (node (node (lf 8412526040113757855876) (lf 94566926204972) (lf 15571058792) (lf 8412526040113757855876)) (node (lf 4228259873) (lf 139653010145376) (lf 4228259873) (lf 4228259873)) (node (lf 140202833862863) (lf 1022418279878557708) (lf 140202833862863) (lf 140202833862863)) (node (lf 1711436586065756268) (lf 990896381156114446) (lf 1711436586065756268) (lf 1711436586065756268)))) (node (node (node (lf 5033385995) (lf 3522861) (lf 87970996813846) (lf 5033385995)) (node (lf 8707709976289488437388) (lf 113255335444485) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 13758980235) (lf 9371981913024715604014) (lf 13758980235) (lf 13758980235)) (node (lf 16712016103) (lf 1022408385884373028) (lf 16712016103) (lf 16712016103))) (node (node (lf 10403094675) (lf 3318163) (lf 107762877497376) (lf 10403094675)) (node (lf 103915996995733) (lf 1117018059967332359) (lf 103915996995733) (lf 103915996995733)) (node (lf 101553310987325458780586000) (lf 8265069198701746569292) (lf 101553310987325458780586000) (lf 101553310987325458780586000)) (node (lf 1958063) (lf 1044959921408114758) (lf 1958063) (lf 1958063))) (node (node (lf 1812111373) (lf 13691297868) (lf 122058139484216) (lf 1812111373)) (node (lf 9224227824150620029098) (lf 126456320278586) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 1777753) (lf 1144050653250650196) (lf 1777753) (lf 1777753)) (node (lf 16443547829) (lf 96766418878476) (lf 16443547829) (lf 16443547829))) (node (node (lf 3288670247) (lf 95666437832750) (lf 3288670247) (lf 3288670247)) (node (lf 13624729795) (lf 9297969755648862617644) (lf 13624729795) (lf 13624729795)) (node (lf 1585320401054597152) (lf 1022405085873045518) (lf 1585320401054597152) (lf 1585320401054597152)) (node (lf 14093884496544902529118) (lf 14765113358) (lf 14093884496544902529118) (lf 14093884496544902529118)))))))
set_option maxRecDepth 524288 in
private def p40498 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x21a649f8868a69f2c1c5858076a6771d4435b87db0e821a1499d871d0c8e098c1de534d81c601da9a5c1e1067d4d268f583eaa68f258c9919310a68b057403b53439b521f6c67b81671cc223e63ed817082e71e342e985270b5e23e4484889912ca0dac350880682e305cc00e8170a68314242f1533f8baa34e299ec26907814cee3a887490ef21a143e183010c8d4ce615c86ff05514cde8f9876b0d321f7a99ac36b113616d2999c343067604140a78132a6631b4c1d387e4a65f0b7c16e92aca58b1f6438492c49137226c45388faa65b1f643cc87011021489691288f0900b1f4c2e58804a5ef4bdc408532b928e238a464c90911914ca60ae821f264f03bc03b523b8faa059c91d5325914e226a991c93112354a2e354928b112d20161e48804a64310d4330531f92b62244400c7d110021cd41b3531d920a17ea98dd22712994c6629385c70b594c5e0cf8e7aa62b1e2c37687fea627038405f5311884e1942951c90725454c3e10f835ca61b02642088492a61715b41a153098a1213c2983c3a7260b0acc1f752bf88c601da492c8f3124a4afa981c83300b1223e47f888ea603149c2a852ff8cb61a4a415c82b10ed4bf636d871aa5f74a243ff52f982f6094297bc74f06fd4bd637f8720a5e724a435452f18df6203a977c6ff05494bb63cd880e9047208c4a752898fa6256c4af882b1046253447992890d321f9294cc7d308e21b4494c52eb846e1b1a974c95d11e14a8e3e985b10b5e1a7c95152e78fa22012972c06f00e60672971c43503414b863798804a5bf067c88d48158df62052963c94f12a22282483c7cf12b6257c4158823129a23cc9634827904e241a900c7db24014b1e2d885af0d321cac3ef51f9879647e22d2c6d3258e1ffa2d0c5a100e6169296ec22105854b6e2e292d98fb60f448f0457b8dba0f0a2bac57b0e9a15d296bc6fd0d8d4b56241848100514b4e3e887df25a34a44967c7d10f161bb440046578c46195a966c6270e0610d43cf8666a59711ec94d52c98ed6329a3f4c6d10ed61fa2963d2910fc94b161e98810a5870f5440852c18c4e18ac0fc492391e2248c95fc5ad0e6e1aa295ec82b12461aa295dc7e70d5225344ae8922a5731b749308277057207e295bc82711f14ad636892b38baa1f4495887df129a20ac478895b242d4ac62ea84770de61f44393872b0ffe488c2d652af92a223ca956c47f08fa00a2955c7ff2447488c47952a9804a05ba201c0910806043401452a7876e1b9c13b52a5a51e2582951c7330ffd4a86314862b00514a7e3c685d70ffd22f649888bca53b16dc37287f4a5371ba492e529992be208c479895b105625343ef872b0b594a5e3e88800a52b43ec82a81851f154a4e11b82a8a52349f44ad527b8fa249ea947c94712314a36115828a91cb246c49888e4a4f7089c1e582b3100e49ec145528b926224a2944c7d30b5a1cac3f152878a46153a942c6b50d564a123ffc7d10ffd4a163bd8646892316b4248928391e2257445c528182ba0d7293fc8f124fb25744a648839262220a93dc8831262258a419c92f106549e616d875d02120cf293bc3f908710a5e0248659052e07e218fc039042206b40ed4315862a1d1c18f527581d60692051c03504d2028a080c10302021d72939c2d106fd49c63d18132a4df1bfc05580a30db6021c11c86c6a4db0b3c19e526b806e1de409241a18f420682934c60b0e41442e2a9855b0eb9440e8809103088a442a880c44708a24402933c03702aa01da32ec6270cba1b1a932c1ad03b1498e02583ff08f610da930c213042209da92fc1b3047d478e8f1925f087a10ec26c83f90969497e22b84590969478e27091e2a4bb1f6c11886c6a4b71c0c92cc47b0d8d495e024821500ed047607f811ca4ab03fc0aa811c8ad715ac2b2875ca4a705640cd52518096117403b524f84de491a926d247014a1ba413b524b86ea05b2924c0e50335491e01a80a2a48b252c433524382b2068a456c949115949062888076a47f20ac4a687e6a47b1f3c44888991056209c4a688f90b5e16c439586990fcd48ee1b6873b0b6548e607380a4a46f07041d58824a46b1f5c36f877b0fe148ce2338076a46324dc4a38894a45f03f4091482588221dbc04c86210c76243c41288bb90f222ec902d2050d4e124a916c06b0b4548ae45f86a9104e24aa914c5230b02153a913c95d112148964ae8902a447208c4af522192b6257c4158823129a224c3f1872d241d479e15991e6a40b1b5490251ff8c421dc436791fea43f0b4418e521d91e21494208882b11aa14d290dc6250c8948663d1875ca42f1f4437984770ffe1ccc2d648a592ce0fbc414c8291149485623087c0a4270b5c3ae5211a3d2240a907c7e50d360d9a906c76d0da60eb43f0520b8fb60b5c1bf51fd86d21cb48fe520992be481e4a88892a40b02641295203858e0d9a900c2d7046e0dfa8ffc1c10c7547f61b5869b0fc147ee3e888f111e620ac411894d12be1f7c34a87fea3f31f44401895f104623cc23886d523f21cdc2d651f98fa21bd4113880123ef1aa44af8951124947d63b383470f5d47ce3e991f18a4a16b28f7c3f908ae1ddc20e51ed85661bd41e583eb100247ae44f91e992ba256a8f3c199074a0fba8f2c3a501323d920d0c6270e0a07dc333419f833e01ac0d051e387fe10fa8f0c79d102d) (q (ReplayFast.packedGroup 6 0x11c5728b2114b62c442bc86ed0f162b3c2e9852706a6201c51d8961058e1dc449bc947126e1cf2615c7d90ea61d2418081db004e006403b851d0a1e3bb421c83290af22aac66c4c05927e23aa57dc94910752aae3ec891b1b6635742e88d9c9237246c99f8d889237174c2eb8d4491c719e42248c030e921d0447187c506ae246a508c7db077a30bc67d8a1119812a5e3c586ed0af215dc2e28423100e4a943284a1187162aaa48dc6910cfe1d243a087c518561c6433486210f9a1d4c36086b714220af49a8807724a20f1414c8047162215e427886ed0f16246c57d8ace94231a4433f87490e821f1461583530e3219a431087cd0ea61d2436086b70fb6301403b9251008e011452d8b11142228ec2bc84f10dda1e2c1e5822b07160b1c5678a9706ce4c449918896980b18b43ed82c1077a077c6398c05191a07041cf8e8698e71f6c1de8c8b17fe0e2c7724c2b8c5a1f643ed8cfd16420d5c03b82c1186a0e341a983bd03be331c555c1c11d0d238e471922091cb1e3c2a788e50ca1238e60186790d221f644718b211b661c6436086b70b3e165403b8d9d01c23c8c30084f31e5217446ae48e38cf21c643488c030d821adc471859f0b2a246c5554afb900e4d1c54b4aab9e5218047914a55919a20e64a5883893db0f5c19d491b8b8a246c2e985d5159e34e403b80e109e5246e2e28ae51b1201dc2eb80e109e63512471c6790e321a4460186c10d6e1f6c4718da319d62b944f685c50b9e17346a28d8909e6166c070807691c719e43df87190cfe1a4433484490c42300c3ec87cd0eaa1d2436086b70fb64d846798dbb0dda1e2c471859b02a2363c2e983c9100e258c498891b2696194a471caf300ee038447185c50baa13cc6a648e399e62bcc1e48077057a31cc1608c270f161bb42bf927b100e07844b08947067e0cec471812714aa4c046c749ed93da0f2477649ed9806112431686790e321a4479489ed0cfe1f64360829303f2009c2f3859b00ee107407384b926b527b634887bf0fb21f6c4f68eed0bce29562cd8d7500ed294e0ad8a1d81d601da4f6c7550e920f1419d49d1808e012419f46798892300c3a887490d6e1d0438e871b0f862aac10f80ef13a227b403b92570096198c33c8b1093a327444f6c03900763cb474d86311de9274607787410e921f0c10f82af155601dc92b86b70ea21d24331804b0ed21b2c3a087c3068a1f643e687db0cf2295458c839107920fac96387e08cf33cb4757864f1e05112660187510e921adc3a0844915f619e4342871d0e3619143e18647043e03bc01d807724ae27b43ed8ee5074e0e8c1c889d103aa28724f6c6b70ea21d24331804b0fb62c4452d8a53071a0e2c4f681d51475294e7708e9f0c9e3b5a33ccc030d6e19e4529821f0d221c72601c7490d6e1d04347871b160711943e04a5395f6112436186b70fb6300c3908a5319ee2c04581807701d209ec6154a538fb63b94762839107ca294c5288e7d197b03b403b4c0395f611243ed8cbd1dca0e9c1c88c0314a6294448f4cbd95f611243ed8cf716022c0c03b82c1185730ac645c38d1dc919e657d84490e921d043e186910d1e3b9476883e307c239f476287190cf12bee22487490fb61d045558ee515f61f14768815b07c639f257dc68506b62bec67b838b19792bee1ad868507460e446454aab8e921d043e0815d0f8511263a4874108921f145558afb02b639f257dcaab0e821d2422487c30d1e1a443e2933b1cfa19e4309922095234d0479446798d821adc3908f0f0cf203ac03b9251008a3c0c2788e11098a2a42555c7410e9211243e1867f0d1e1a443e2933b0d6e35dc9a1935f0e422aac2ca9220955719e436086b70b462aac03b9251008a2bec5628f0309e2109c5484aab9e1e1b0435b80e11c223c8c3008f2909e613245558d3ea6c317bc910535f9e4618342de53438e821d2422493430f894d76284935b8b723c8a6bbc7490e8211243e28d772687167c910c5bd1e4535de3a0874908921f0c99d87d90fb63b443478691269e0f9c1ee8ec51dda35d615e83d699b3178c7944add95ba2b6c03b4aab8ba6175469a4867a48a20ba224c4490d1e4cec3ed886715563b1438c867906a60ef416082631d3607f4757835724ad2aae0ff82051d5e3a6c180831e90cf11243df867f0d1e4cec9a186b710ce1c845558e7d02b203b4791861103492aae35b87211e36336479187db155638c42998ef50076128c2104cd99d8a0e243ec87cd0fb633646bb8d7507be488496753598b2220ce02c883311d92aae18183be90cf1f6c99e933b08921c6433c87bf1e363c3c22882af0cfe1a3c111834526860e243e687a51bee00b406a88670842121c555876b083a1f8c1fc894f1e06254402188a107e2051c2fb935780b21414666cccd10612aae24393571cfa03ac0ac8aab00ed4d5e22881470bee16449aac5051a3b23ac666c93f119d247e160807690cf37dc78787d90d821f6c25c8ef5091634746668d1f07924d2496746799e1e1b0401d803509723bd46fb848b14e9112699d87d90e921adc3a087a50e3a1c6c3e0821f01de11940ae934f1e5a4d4c12082b904d2098c6fb8e9b005a08242248679123e252c43381c503523abc19392571dda0f2c50244498892113c7818ef5009600ec03b53538fb60f029a8c6c30d6e495c03b80450559) (ReplayFast.packedGroup 6 0xd4007800d02da3a2c74dd00f203e05ec7a04e8b801e00340b683a3006a3a1e7248f6502fe423a724c179030a3d5a710c6cb0eda1f3c52e8a1504560b1c6f383669b3b0f444e14d8f937636743188923055e0f14365803707461db43e78d8f20e9379e91f88909b3b248c15783c50d9600dc01d83a30eda1f3c82d8d8f8fc20bb46c4c95910520faa6bbc7cf25a21f822aac5550eb921e60e088789aeb0b1c1784cfb8c1e49d2488c9111262222a67bc2d7079e33661e1837e999b0f0418e4cc1806a00e415c822d04f121e63b886210d9e0acc113839f0c6e093c487894710f130be51c8aab8ef22aaa3f3c2b30fcd30ae35d872098070efc13e4ae3a4621cf2567c5db0c392aae01b8039059e2aaa440c95d11012aae1a9831a952b07f47554a7b8dfa143438d4a7180ca018c0cd43e985da0bbc1f44a618dfe08dc1e782ac9253018c03382c2924b1bec4084923806a00e438e86bb04f1246637c866291e34604894863122d9230e913889e8fcf089c14547cd8332446a361c8f112ba240c2fc46798f2a16543e044498c4a1122267c919128e2312224c7770d0a19120d3c7db0d6e1b0c3e687d9089219e4334867f034e00e401a87e7118613e438c82791246145428484ce918700d401d86c109722aac53d47e7834e00d401d86790cfe19a422487d90f9a1b043ed86cb0ed2230c25c87e7155629dc52183c925a51f9e3b486cb0c42297453e8ab7072210443f38c8b0c69230e22486cb034e00d401c86790d861c6413c89230a12249453088c2924b00d401c87d914c227ba461c9d72566277a267c62115c62c7c52c8b0f13d62bc454a82290f161bb436785cb08ee24944a888c3122e257c2678653100e02b414481e1054e283a491c67f0c421f643e687db12461b345388ae3163e296458789eb08e208a437686a9125224c447b8acf0a1a2a5455985d523e12b3e2388af10b9647c45594a718d9a19a431087d90f9a1f6c3b48acf180529ae498891094c33b1474d82471bed248e53e8a77148629ec4ea8a6b0f161bb411486cb0ed20e6c2d28a710a1a29842ea8477247e248a2d2c5cb0b49300e52489db14ca2adc5568aa5073608a4376847125752b3e3b486cb006e00d401c803b0c421f343aa8741082218d46f38e211d16243c4a389530fce0e2412582ef063a272a555cf0f1dea122c6fb483b807a252441d80b294231f643ed829907ad27f6376865091d717b430d4831927e20c402c45918a0610ce6668058834f2aac3a08749180619e434886b713fa1c84224843314222c4433f86690c5a1f343aa8f0f1cfa16443df88eb00ee166c0a881571c6230bc7818445198200bc724803f1da2051478780d90d6e1c84615824105722b3c0d38cd91d36081c176886780b2219c0e14cd98eaa1d2418f833e99831da4365862106360c640db83890c6e1f84645c90f128e254a615c7db185530be76887550fb61d0421d8027159e0ae40ec831b18570ef41f18ee4959f1d543a481f9067d23ae16087db07520f0477245919e1e1d043a48b111cfa03643d287c51e3611440a385f70a06233c49f88eb0b22163c2a08acf087600941fc8ef50a6638c40aa811e959f15043ec86c10d6e3c0c2a585451c923ca40a7807701c213c42f64aab8e821d2460186790d221adc4fe872114222c4433f87a509823c3c73e80d918561f1478d81470bee30bc21e8aab01c22b3a617cf0f1e36114426087530e9215042c788eb127e233c2828c2f155615e40708c73829e01da617c487087249dc0108ef5091648e46fb4c2b9e1e30ac2cd807701c2384455584c90ab23ca2615cf0f09821f6421e8aab1e06038426180771e52167c2f14bff852607e2588ca53143a1f12548c8e9109f25244274a878b3e01da50ec1591439284635b86c1008a012c2788a110f7e2a445558a86926b254449a873c95573c3c78184c51c212a1e3a9804700961d242bc8a871e36152c7814a91808e39224fec67918062aac3a4874115221f1438c869113fa2b3e1ab807693fb3c6c76287530e921b0c35b8047008a01240258e491c223abc1538f030af20a142a589fc9093252c4244aab8a3a30aa548c7190f7e2aac0768ed115223b12555c7bf0e321a447688ec5142201dc0ad8a9187ce39f2508c049008e1d243aa833e91c703cc09544338cf219fc3488c030fb21d543a486b70e82238c3908a110f8a27445678433185601dc2cd8a9126b510ce3a487410f8a2b3c555807701c610ca555c59b17fd10ce2e287490e821f1456787d90d821adc55584f7162210cc5ff4aab8e921d043e28acf1556166c03b8c2b8a324d6a5ffd35d15552c46567850f00ee166c2f3843b09ed2b3e2cf8a978a3a01da508c6b711c61c8433c869118061b0c50883c5152e0d5c03b80e305521f643ed8acf19fa0f2c6224acf87920f1c6424a97878a1d543a48a3b808e01241a14a118cf219fc3488449180628441ab8a3a94b70e841d28bfe94231adc47187210a1e038c28e8a5b0cf21efc33f86910cd2112431686210fb21f343a987490d861f6c7768acf06a60c9c19481df054e28445888f290bc62a5c67e8cc7190a30d41c582b31d692c463a987490b8a15dc5554acfa6a6296e33c87bf0d6e238c390867f0d2211243168c030d860d5c51d80e904f630ac13c4a3b8f7e18843ec87cd0ea61d243ed807724a2))) (q (ReplayFast.packedGroup 6 0x49ca932c21124c9495601b9254823b00dc08e537f8106493a0fcc04903f110ee025843a887f012c21f4439809610e221bc04b086d10f6025843c90271f6440948118fb22042407c7d9101d205e3ec8816a3c31f648f041d9807207621c3c7db070d1fce3eb87f2815300d405440a5806a02920dac62b0369048e01b8122823f00dc08f40c1808a0302062c0450189199e3138666a45f00dc9174133808e04ca061c045018502f602280bc817f011405f40a7806a029a055c0350155048601b8120a6fb00dc09246478c4a191a332c6270cc9198e31386628cc3189c33041d78072075a0efc03903bd076e01c81da83bb00e40ee441b8076106a20cc03b0831107e01d841e883b00ec20e4421807610821bfc7db06fd0e063ed838087071f6c1c143858fb60e12906c7cf2419192631286488c97189432547f78fae1fda3fac7d70fe91fc63eb87f08fdf1f5c3f7536b808a4daa675c7cf19d54d463e7935088931b5c2244cc18dba3302960c049258147be01d91eea6f709241228f7290332064005408d817a022c04686c6a6f310ec31484010eb94dde35f823d04761d749bac5290a5600a29b9d0f5232a17dc8cd5371a1ea459c1f3914ca6df1354301851ea6db1bb4329536b81c6135c9b2536987fe10e29b3c7430e961f029b2c08d017d4d8e11b83cf05514d860228049054d3cb631381f71e5933ae3e987d519d54d7e3bb86850f814d7636781c1049d4d6e5ee85cb17a54d463e987d11b654c863ca86fd0c4e19fc99047cb8f964d2e0258574a68f18ac35f81db04f14d0e1609074a68345fc1f3911a9b2f1e2c3c68d96a0cb0d5c83246458eee4854322533fa15605ec7bf533ba09205e4857531f8f2a15dc3a287c498fb1bd43768c7c8f971e542ba8577080210e23e4c7c90e7e1f2a968ca870c3d4b160ad81a4880b116c2308404950f167454352bb82f206147b0529582a2053c3e2528b8b3615e293ec6fd08f613ca832c35500ed417e3cb869106aa1f0a7dcd0db20520bb48744fada0ca3eb4262905e9f473ee4797817f1f4549ee2089238a47f005400b816ea4734164861817f1f1948860cc8bdca34b1bf42848720a0eb1bf428787209ddb1bf4347850b0e35379e3e78de69daf1b2c3b4822b079a1bd4448c7cf1dad20ae41588909d3f1d142ab87c492b725744ad92ce99b31da436587e18f9e1f824a7c6271e590eb63c889248527253c01d844905262aac517429393760eb46608cd91dda1f3c36587690fc225344ae8aab12b626ec74f83ad19823364776894f14360ef41e491850f2e0a4a74fc3ad129e069c5558e9e9ddb0e9c1c889ce9d3f1bfc51e87912585336655587971376069c1d6894f1c423a7c11b92210f9e00ec2248a2f0ed21b2c3f0894d12ba256c660829305ae3362149c3c5259e28cc31382929d3f2aac51e4e218f224b124a7c2e1075a33044dd83a31c42253c1de8ee29c4326ec17083ad1982069c4a783bd0746330437f803b08921e5c9618e211d3e2c1c52883c923093a7e1d180391d3e44b48c281c10792273a445c88b10f724c443d4e2187461db4660803b08920f141498e2107461db401c86cb1d3e35dc89681c113cd3a7e01c907513dd38865838eed13c90a4e37f867f0cc60a4c7814cf7a25a41441769166929f0eb411b82e11982069c67b4893806a00ec28a84be875b480c4b889bb07463a7c1d6874b007611240d38893124a253c52e83c71c422c1a4a7c3cb1dd5224e1d686bf007200d474f82e113760e8c8d283bd04f20abc3b687cf0076112401b83c51c5e3a6417683eb114225444a788930fc2423c3658a50a34b1ad435f8063006e00d401c803b00ce3b4c70e827d234a0b0c38e8eb30f7e0acc76d853313b53b8623b91f29d3f0eb43a586bf0c4e26ec0d38e9f1dc148c60bf8e4aa44300d401c8389074e48849184ee18076112401a803915563b8451789f3146628f43658769079635dc1c483a7246309f44e551a5806e00e470e8e8505da3b1a74fc9bb07461db41d6874b0c4e00ec22481a71dc2270c8d283cb140a281c3658e9ea34b0e8c3b68627134e46944d643ad875a480a910c03700721de490f5203955625da8f8c6fd0a1a13d28d7d1eb07d946963658d768fc71f3c3f1508f8456480a7abd02b02fe3dc2796c67f0f262462538c2590d8d0eb6538803b08920eb44d34eed8da635dc57c4d8fa0563dc40bf909c875b1e5c4dd876d05c2018c03381a70d96363c1618f031dda0ef479686cb0c4200e47ab83ad20eb07048964f578022003411f87cf13de273c4e489e70df60e4411582c7078e1bc4363836708d64a2a776c06300ce0b0c365876d1dc23bb4796cf2d075a07047ab4f658dfa14343904f578072437489282b307be35dc5034f2d8eda27244f383a3079635da781c67f1deb1be438e4eed80c6019c1618039142a27bc15981c122493b861e889249b1f363c745c037006a00e486e9033030a3dca6c7c9bb034e363c7454eaf8a4e174c2d74e8b9d5e3a2a76bc7e11da349f498f4e8b8f2e249401b80351d1619fc58a8a0707964a52745c03b1da23a2c8d7863123493b4649289c2918f24c44634eaf87461e5c492876d1d5d3ad61e583c913e93abe36589c31d3f35dc745c3cb12e136762e987fe9b1f363c6ce867f135936761e289bb0d961db417083a31aee36741df83a3006e) (q (ReplayFast.packedGroup 6 0xe12a2bc50708f6505e3819416a8ab1e444095453810200a20b9c16702e54f8e3b693e2a8a3160c29a544f8da24eeaa26c1d50c8d4bce37b92f2a8970ebca24c76d0fc52426484894ca88f01d403885aaa88b11ec2f24a1d8d561acc50e54438e7e1d1c40886bb06fd51060ad85ab00de068aa1fd27f0b6150f61d9827aa8770b4418c543986ea05c2138c2710d8d4f8629193e0a86f2124416543583aa1b8c32554338ed64e7c93f924ca8631a643ef542f871a08a41b5542d8e161b1aa15c5230a69484690885faa85308c41bf542785a21d72172c8d9121e24dc29c82e50f5d1406229820f086710cc28054258f0a1d848fd54238d961da43ef40c581160312a10c23124e5507e0429246a83b072413b541b8a4a5022a0cc15900ed505e21a84eca81b50342fd541587fa1062a09c7990e02203aa08c161070d503e36983a70fc147ee8fd85ad0d321a7c3ef92910ffd50263b591ed23f616b44af9408914f229c467540d920a240c41191e90fbe1a543ff540ba3d216b4a04c69f0ffd501e33484230cc1501695b85aea2e745cc2a59082a80719a4a00c57f0f554ffe94887e0a7fb06c40eb53fb822e0ebc29e87e127f323744ab53f787f210da9c7d38f12ad4fd63f0931b06d14fce2088535091a22f446d53f18ec21e249e3858323e6108c47a93d70cc14fbe3b185270b064dba9f6c5b727654fae8869109098a3f1a9f4c53320e54f9e95b896526294f9695785aca7c70ebc3f053e18b06153a9efc6df0ef61fba9eec7630c694f6e3d593d991be25029ebc90f0cd21eaa345d1132212152c83f46458d1619129ead2b712594dbe208936ea7a7022405e53d18eea4e1423487c4a79f208c4a153cd82ba16aa9e5c7630cd61eb29e4c581263b47b498e53c78a4e160c8f9854f265623d29e2c15502414f0e11b837ea783022406253bf8cd64cce3669332a6df4dbc92653bd83aa0c5a9ddd27f0fc14ee636987e0a3db4abc41191eca76f1de418c53b58256213c41053b38dca1fba9d8c089017d4ebe082816ca75b183c3e453ab8f22203a9d4c6690afe1f229d3c471125d489691285faa74b18d429a93a391ba244a9d0c5bb0fdd4e7e36887dea73b49fc3f1539b8ec24e66368938d24fe1f7a9cbc0e30185231e46388f6a72b1b943f853938e0e4bb29c8c0ed03394e3e41385f8a71b149c9c5c4710b594e2638385df101d4e1e10c81dea70b1dd43e1538388ee16b29b7c53526db236447a534788ee253497491f2a66f1d942c387aaa66b11c42d85333882218d2998c22b06dd4c66383880ea6234cac2a752f781c2030a979c227124113be35c84eea5870fe421d52b9a56e16b2945c66b0f5549be2c187aaa49b11c48f9524b8faa4cd2248c7d30921483e3e7920e811b0114046523b8c4a4d1a472c62311c916963e785a4a42f11c491d51fd94764cca0b9c7d502e547b63e79336a3c7012495c508f806a49ba757c03524993a7e3e791fc9c931f448f646458c4a19125ffc78f262128763ec92f693fb012c8f148258daa20924aec5d5242d254624c936e9297188c9b649498e9a3a7a4a3c7d9258525160c38e48927f1f5484748e3807e238a49ec62313f924ee0248bfe9273087c50e49338fa23aba498c795251524be3e99318924f1f3c9984125806a049248ac08324951956311865486d71f541b546358c4218d2328c6230ca1071601881c4838700c40e1441580661052209c0330825026e016809a825700fc0954129807e04a208cc02f023102c601e80b0816b00f405a40b3807a02ca05bc03d016d079e02081e683d301040f441e58082079220bc033082d071e01881c683d701040f5442b808610aa216c043085910a60218428885f010c21748038fa2200a329c6230ca5235e4a888d6921b2544486490992ba249a46fc95d122923464ae88de90e724bc4394841925e2102459c92f11a122c649788b2903b24fc40e48ab927e22aa438c93f10e1214e49f8852909724fc42548a7927e22c2446c8a7111921fe453887e90c7229c43148e79212239a46ec90911b922fe48488be90c32424430492192624bca487c947128922264a3888891b3251c46c4901928e243a44ec89d120123be44e88ee91a7227446948b7913a22da47fc8ff1241221647f888490eb23fc43a486b91fe21aa40dc94b103522a64a588a890b7252c42d48199292206247ec94911f921b64a4886c8e7b24f439e492d92761cf2495c9390e79249e499873c8d5324b4354483792561aa241ac9270d51016641b8058905f20d402c482d905e0162410c82d00b1002e410800a903f207c005481d903a002a40dc81b00154e0620886cd0ede124c04a827d036e18ea479c95f12a223cc2da52e18fa24b821b3c7d506cd0dbe3ea836e86d31f541b4436d8faa0db23efc7cf0fbd1f963e787e4900f1f4440345b18fa616c22dac7d30b6916b63e985ac8b5f1f4c2d745b38fa616ca31bc6210c6d18e631086388c77188431d52378daa48da9b4c04b26d14d960229364a6871b749a144058c5210121d6c7d9075924963ec8924a627011498949198c4e246293ec50924f9469636d91a491271b6c44941a78fae069a99cc22d267120563ec8814a5e31f6497852ed8fb24bb2938c04724e10a5e10982968147039c0515277809649da953c231254d4a763eb929ca53f1bcc94f52738fb6) (ReplayFast.packedGroup 6 0x1ba413e561982ae0472b0bc0e701de12e2b0ac0df27a5584e38b87110d8d584607592c4ac1f1bec96c54098a4a1754a04560d88f61424a0b560b838244cab04c21b03bd57764a78f032c0e084caee54a18eea5282b03c6f90cfe1c6ab02c5872639580e36c9601876a510aaffc9410f5d513e3cb833ca3f71e3429391faa71b513c9c655fda7fe1ffa392c3dd0f5d1c8e39286ab0e4557ee36d85150e352ffe3118bfeabf31beca4755f7829a04caafad27f0b6557ce3ef927f27054e4e2f09392abe31e242c295ef8fbe57b69e787aaabd710d43cf85729b3b1e346ce55e98f2e484a92dc62724b54fa68df93e923b5579e2038634a4271f6c90955e5a64a259c94b55e383f20ceaad5c6cf068e0704ad555e184320b0aaefc7ab27b34f6432855dd81de0b0aaedd2970d420d9a298c889121e24dc17985310f5d35d61a38d74abb3123427c871aabaf19ec37c871aabab1e7497855d38df64bb2ae8c7a90a69573e95e88769257248449555cd8bbe504aae5d41508320fe42b955c994d623daae3d5c30925571631a848d2b8722fc48952158842118c90a55c1843a077aadfc463084156f69e287c4ab774e0cadcd2b712ae1f92adbd27f0b5d56d61a2857f0f89230e46183eaab671f643ce954eab6308a41b355af8f421d72ad6c2d1243e0c5c0aa811eab5718dc3d695a9921a250aad3d1e9252d56963cb835324d9568e3b683970fc156860ab85a2a89b1b8ca2654658fb65192198c76b0fbd041e08381510266155c198959aab3f1a441498076820f041c084959aab3b03b4309819cab371ee43d9875cab33008c00e812d29f9533e21d843724c6533aacbc109020e1d72acac08101ba491c0529535017a55a623d870b2ad1564e45b8844ab231c14152558f81be066aac6c0f3023112fe35586b9097112de25f86b1096d562e25984a10d8d562616e823b0709561e0a9811eab0b21b40f282810179560e01680d5104156060ac80df257d55fe389870d0d8d55f641c88a90136105c120862d03bd55ee36b8692aaf3183439055778efe192a92cc45d0cb61b6c92c843889eb22dc42c44ef89de13d2abac701102d55ce4178885056955c62fb91daaadf04a400381e4aadb117421e556b8d561ae425d55698dd251b2ab3c5ef033d559644f83ec907701f441d556381fa047aab0d4e1023e16ac3bc8100aabf0b3ca92555d8f421c140fb8662aab71ac43628276aab31b9c3be87f6aaaf126c25586c68683081c018803f02764c0a19cc3410e9e0ce2aaac54b0255554ea9088ceaaa3042c3ae554f859e1d72aa6c60d0b45552e07f811eaa930cbc192875caa8f190420e554581060292aa1c08f02dd55064368864aa7f0fe4961867d083920f641c883caa7b0fe420c553b85b600a205ac07901695436a86883eaa732d345a285cf16ad54de43a81eaaa6b020406e80be900347a491388009143228444f920723d22002a99c7590e960cfaa98c7d52a5e248444b8963100154be39887392a5b4a5ca95d20906cd54a610c81daaa4f086c0ec55258f2e0ceaa91c1392a1e03e441f952190a604aa95fc03b257d547e22885f701b21642a8ec5d32849546e3c485850b8e153a8c7d199231e17d487755198d2a4a5aa8bcc8b0c69545639a8366aa2703e4094551182aa0c0c1ae550f80fa02caa86c8530251542e3d08666aa131bd41158890aa0f1144785550581c20a64508808caa0721ac4175501853202f26dfcdbf0cd636e2a7fc7650ece32aaa7ed3750aed4fee3b693faa54b1e2c96792a5127953ee3ad8576851b08ac14654f9810202f2961c457258553de15c83d6a9eb06a40e154f384ca0762a78ce2d05de3a5aa77c29901c20b0a60ec6cb0da63072a76c3a707220e8c5fc54eb807600d425c54e987420fb2a73c6d30fc9539611894dd2941538e3ed82d7243153860ab937ca9bf08c41c154dd8e8e0e12164c099032506e616481b905e952ce16b94b2a9b70b7c1c254d987c243aaa6bd2910fc5535607280aaa9a7037c06154d18e0607d433354cf8e061b1aa66c08302dd532e06e80aaa9931bd440354c791120bcaa62c77d076a0b443f886b30709530e08b82f2a9830b5c19e54bf84124c0aa5ec7610fc552ee1d894b98ed64ee2a46c2d707a25234a4754b78d9a519aa5ac2c707160da2a59c3cf296308dc1c354af880214b2a56c471092552ae08b853ca9534ba442e54a78f0a200aa52c1610709528e086852d004205ba1bfd37706fd528637383b70fe151de3cb9476a93f1e34401549d83ee0d0a52ac0d50a0a295404d549b8da21f92a4cc1050265525e399869f0b594ede1a993b6a92b4b9c401869529271c9c3ef5491833e05c484e548f8f3a0f44408548d8d760e1a17bc389036e0bdaa45c6e70fe151de3bc9476a91301ac08f54878e061e7c21a8660a90b07043b88636a907200c350873506dd52061cb893ea8ff1bd497353b7859e4edaa3ec76b0fc5510e3be87f0943b510c50e87f0928f1e743848946a8f71dd43e2547985b207e2a3bc3530f8951d634d87e0a8e70b3c1a98316a8e308b413d42a9845a0aa2a37c77f0eb951b611686c6a8d714942d754698e120f4c40b5467882218ea0eac1d506395196168937724e5518e1bc875ca8bf517c87d5461875243d2a2fc3752139517696a86c6a77b1dfc9de545b8fbe4a444015459a6ee)))) (q (q (ReplayFast.packedGroup 6 0xcac190875cae1b271c4e18076ae17088c1ae570981fe5b3ab83c77905a2442ab82c00f002e01dab81c00d002a01da935d26b023d0c26080811e85f30c2417c875cae0301ac03785aaadff0fec20d56fd824249ae9358100adf712bc20c56f98f2a1e4c21d430b84461a4a17dc12105f60c2c3ae56f786064f12b7ac30324a95bce04280870d8d54860799520ade3190420d554788c6551ab11c2112c455bbe26280b2addb0a1405856eb80421062b74c3f50c9e10aab73c0790916026ab23c6dd2c8d5b960a89498adc7037492344df806a039403b44d789ae137c36348af88860fd42148413115222bab70c707102d5b7e1c583c7127d5b763b087e0adb70f241148800aab30ee4aac56d987fa107a148c6d714f50956148829b0d8d0936126869b04a95b5e302819cadab21d40f456d380e60482b68c06f00da107401381daa97f00c409e803f08aa52fa084c567021204cab67c157023d48b6037922cad9b088c10d8646ad9713a49d8523381de48cab64c033089a4c0a7a0c07d01613cee1859632928b251479d817d1e815b1e3be877b03b53946728818902fa3752b62c27704fa039c0524e458a963912b61c90d122d4986930893b06795b061a99632ad7f3c542f98f24ad7b022495055238196548ab5cce570bee395270ec6bf2d71386e70e8e831d8e0bbc70d56bb81963812b5cc27d2a5209eab5bc3532cd95ad670a81431ce55a7609b80f302512a56b4e8a951d2d5ace0a3813f1c4d53e606e94f89ca339440bd8de0ad6300e401a827caa5318943159528ad5f055c2d556ad823e0c62b55c0db019a3812ab1c14b2ac55aa607596a782a6069270ed6a71c3a0ba470b56a785d60bb474256a580e2073c9be4a378dce1d0c51b87f086670fd419956a389520292b50c38507ad5a7e31286292d255a7610482031cfd540ea8181c690cf06a4433569bad36061c0be8e12ad3738740bc8e50ad330554aa5569781a203646f55695803a047ab49c4af083d59ceb398de1030a3872b39c1872ce55a4600a805b01495a0e3a587570ae61ad435e84ed1c2a39c47378e732c925a0c73b568f860e59b2b46c081018159ce0c48dd0ac83116cb204f139e2639cc73b85f11ce13c4e7898f050be63c22789c5f70bea3c4ab31ce270bee3892b21c85502552ac673881791ca928de55883b92ce628dc3a186e727da58cc73d96431c5d59760c28dd8ac87598cb2195452cb9590e35a96432c8d5a2e036806b06b95a26039807506b92ac6b3983b90dce0564558819aad07130c2a28d28ace71b9c3a18a372ce65a1c1db83b92d055a1e30887eead0705c4b3f9682ad0b05340cd4ab180c62ac2b41ce2f1cbe1ad4390826902fe37d2b40cd6b02ce336ab3fc15326f959f609e85492cf704ac548858c8667151419956739cf659cc7178fcd04d2598ab39d6731cf559e60649302acef03fc0915675823a017457f5673877228dc3a193ed26fa048c035801d01fe029472f817b1be959c622f9644acdf189431382230d2601cc1ae566d8c4a18ac801566ba44e221ab34c01d0149599e3188e6caccb04e40955663830a37d2b30c043007e38eab2fc0a5003a0482b2ec1791cbd596e0a796589ac718943138d630cd63582b2cc74b0eae189c31485790aee136421c56579e56595678c87a91d9d594e2348692aca30db435385b2ac9f1894315821d03b559369b68538a74b1b3420893a4ac973bcc2998f18ac9339b42998e72ac8f0b0439056458c4a18a420e564380c601b407480ef247523fe47f882eac83189c3148559087558fe0748720ac7b066473d563b868a0faab1ccf191e1a17dc73d53178946117c20d4a37946e066498b49d18e961d644e84aff806e2bfab1bce971c5a0bb4766563580c601940d2563382aa4df2b18c95f240e0da2b17cdef030a38a2b16c6250c5258ae230841cac5339d476583e71d7d589e96287c4ac4b0c9c3e1544d81d2147a97fc68f0e352c0e3a5874308ce2c0a93ccbbf0bae2e82801c21b03b53fee7348e6305da38527e6ce7b1d9e0f9c7614e439dfa3c4c2a58e429f930ae438e4a37876e2dec51b8fb782ce2f2a57fc0ff01064a82558c06d01d6039491d4a37876e05c472f4a3191f64c941b44a2788ee16c2453c77b0fed20ce3bf944c862700fc1898fb6866f20cc2c6433388a217c42618429114e13fa189c0411f9a010c7f88333065a3f6419b87790efe190c7fd8a2708ba115c80183131fd5289e3bf877900823f340218ff10cbe3fac51b900306271ea45188ab11f9214cc1898fb08c8705442b0863f88b6169a19bc0411f9a0cb47ec833300863fc49178fb10c7e3fec0a8856108b6169c8f787770f723fac18f8337200518fe9178fb100823f341968fd90666010c7f8863f0a663fac22b86428c7f01047e68a2705da3f2418f863f0eee400c3d48ab08c8748bc7d8833300863fc48f783f90cbe18f43219002946f085c97f4a318f5218c457f465f87f21072321c33300823f341968fd90f522ac451b853305da3fac7e4864308390cde7e482ed0c6228c2199d6251f8e05340208fcd00863fc47088e0f066a0cdc199832d24f2197c099562580823f3419a832d1fc20f747ec465f8ad215c43ae465b8cb6197c3e05623835a075ab10c0e7248d199610982210cc9546e293951aac3f0b5c3d0833cac3b192c10e921aac37) (q (ReplayFast.packedGroup 6 0x11ac363580b80b2234c27f580980de601e039819ab00b2fc41a38b6eb0071e242c187aeb003055c0904215842a07e2bffc0e92eb94f669ec87acaffb558c18d57fb82a204caac8c0eb033552760fb9590a2f31e84a4e41f38e0a07cc0da95c10cc545aeaa8816ea08f45e4823853322d5366e29285b29ab736c46ad85d11b355fe6152931305594a1616e97cd070d196636f877b2c3a00ec312875d2aa2100c1fe86c70a5a5fe419d96230cb24a12bfcc77b0dbe5b340eb835d250a04bc32c8342afef587403a846303ae191abfac4b7097600ec95657f38fa6149449a561d8c9658740eb57f18f0a1e346b257ef8db61bf423d927d09da5b8c32f84b8afdb11c43548921264a23dc90b53e59b3a149c2e993e512bd5faebe69526afd34adc2d856ad810602a2a93c2d12d5a03fc90f952706315ab616895ad03b201c410d96acafcf1b74390541d845e5072bf2c1f70f42557419d8669068a1eb2bf1c23503e206d29faccd9129a489c8f487690d964fd4bf0c36b0e6a1a8494b57df855e1c8abeec6cb0ed218dabedc6cf056609440bd83eea5f30acc97c9306a48307d40da45178a2e4902becc6dd046209dabebd7cd2b1159ae36c89250e7e1fc26bac38b038256c4b358d74afab0e7c159822726b95f4e3c88810af7f253435097bea41708c490557d1845a1b7436357cf85ae0e12be6c01f004605babe5c5c5101d0dbe3e886f504560f34490889711ee0dbc39d85b2af9321fc4ac53ffa7fe4a5a54bc51b152d5206ad1931b290156c616383932b6157961c795e4aa4304dca90559f8d1e567aa2cc7db28b10dfe3ed837ea3ef1f448fb42fb82aa0beaaddc5c92b7556ae3b895aaaa3f051ca8f53c78f124f1a9bbc7db26ed4de60259378892311c424848c38716230abd9c6e12f655e4e2289792a8571daca1556db871a5b6ab83c7db2e0d56be96095aea39b1e148e6572781f25c9aaccc0652b3154be34e952ea793171c9e4536f8ede4dba91dc6ad24755e9622397a4af0b117cbc24cbd808e32f2b77c0cf2ddd5ba622796e8a8df1894a374659842e1962aaac13d2aa95b9e06796e6ab3b054cace558184465602a9fc4632a7d4f2e3c393caaf8f11842d35737843a5cda9cbc4dd272d5e5610e9794a38b11fc8e2570f82965c3ab78c4632de15bee23096faa9eb07f4a7a4e1d8d5a3872aafc3532abd2ffe3778bfeabaf1b5caeb54e5876e5392a68c7a129a102d606480b4a9e70864a79494b8f16252a471c13711c524f63c5893c9277084c49d412582a60492b71c0812dc55a360a9954a862700f4189465f88ae197a06ec0dd2d1955d63cc9574a86b1dfca1a53f788ae4fda0d3c6af034d49de22b9276a4cb00e493251f78c4647dc96742d587a2482a169c2d505a55f1695b85b29aeb1d9c6ba48c3878e230cb6f5471857251c2be1d32512b21f8abe0c79125e15efe9138366af7b059c2d857bbaac60cfabdcc3d107595edeb908660af6b17542d855e58792059caf2836aaf6719ecaeb84a324355ec634a869b2a595ebe2548720a61706840fb930aa68b087c9a257ad8432075a79dc1551e75071620c81c508395eae22880db10415ea607480aaaf4f11942d3577f87165dfab9bc4632e6d3cee79d8308af4b15142618428af4701d403786ff05855e863bb8646af3f038c26e93b0af3b1bf438f979b8d6213cabccc5950ae95e5e38584f0af2b19040ed57938be2132427f57918dba1c7abc7c0e72eb95e3607484a92a895e2e00d841caf130a7c363578787f61062bc2c03b01d2129403b801b083548ce1109232811f024404786c6af07121cb90574181d25d02169c2d300515e0637e847b0db61b1abbfc2c72dbe59ac179577d8da211c42464cbd829a32f2bbdc79b1249509e3ed9426aef31b6c23d927d2eef0954bbac0e101195dce236848caee31dd49f6576f8e8a1d343e249498aea1e544a48572aedb18a431387570e9615ccbb5c45908715da65e48bab0ba22f52bb3c15303355436065883f079602da155d50f01f25432151c2ab0d760a8a397c7310e5e1aa233ec67d2ab95d962ee85df1739229e36f88a6aeb75d6c25a576381be4ec2bb0c74706795d7e072975d8106491a8e6c7612bf9471604f823301253fe67fc91cd098a4712badc6e9248e12dabacc6f90cc12396213866b11c95c4622583f509865c42babd30311da163a931c4ef25865c84931870309e55d5620c972107f613b2ba9c6d70c8d54dea9b88b4aea30b6c0875551821a55420e2c6e10c8d002600481c4ae3b0fd4b8e574f83520792ba6d55701495d2e019844b26055d262328076ae8f116c03b56ef80fa5bbab93c02d01b204e4b93574589d254d2ba1c48709fd5d0625280a4833b17bc0ce573f8c0a067ab93c03f2e4d5a8e07496a2ae7b183c0ce427f90aa04a213ac2750d6609fab93d72710415cee27a842caa8f0094aa35739885a22dc42c812aab5f008c0fc82db2b5d196632c86ff03f15cde3208692ae6b0074923573382ba5c2ab98c46308395cbe22e843aae5b0394b95c4af01495ca60ae87bf08d2169ab93c84f02515c9607280a4ae470394923546f859e51bab90c3f908ae1062b8fc79b0bc25b82b8ec44508515c6e1118076ae3301e406480b2ae2f1a1436b871cae2b565c099443788b610dab89c08101ba0292b88c54d08515c3e07e81328657) (ReplayFast.packedGroup 6 0x64e6c95946ab26f0f3ca59967720a964d6c7a8bdeaa5f488c9c1453187921e143e88347058e0e2ca97853132672254c99473daa5e1cf449b932532672584aed5845a59e61144af552f8d4a54bac98c3a51c9164b6c7a8bdf16f664bcc7a8bcb0a4a0e3c0b3986512be529c96785c5325658345ec5929822e41c2c30d86119755f0e1e58b4c95e30ea49ff463daf8624fa2b2d8f515e215943d287a30b7a646c5bd82d7325a16f47908f230db64bacc9485090dfa469494d86db0e360884161806f00b6585cb2287db0db61b1c38d872126ee088416187810c7a585ac97c3c917bd1596c7a991b0ac9535e37a83cb0752535c94b45658f4a16f45bd8565325b11ecc94c5e9325647722b2cf231e421b6c975856523ba64a4284992b97be2f2c2ea8ba0b25347747918f210db612ec8e9959524fa3ffc2648ba0a5d71bfc9755927a33646242999050b24b1b4c1d393fe813701e4064809aafa31bfcbe859238aee15d42948438b243445c8be991f87ce457ac8ec2130585646e1af85bd02e22f2cc8cc16721a9645ebbc91a48acb1b6c3d185e90a121bf48d2871b2eea08842788565086210d4a37869295e31b6c01d803531fa2bc2c3fc5770aea1d4c3ab852b0a52012cc3f4af195ea2bc456a8a8b0f0a5022c8ac583208932e665c85bd32270d1c08b9911a2fa58cc838590ba22e41c40c28f9eb2131b94b0058f5b2166424c7a8bcab2176424c8586db17ba1df43f8838907722f2c3d299110b420d7c5df81710b06059c86859118df61504976977b320217145e58b33078a11dc292822902ce492ac87c7651966045c6358cb3321b0d1cbbf590bab6e642637d9907a91e2deac63c509318d62f6c5e8386b19f1714a35589d86f61b1aadbc7652b6e0e44c4e8bcb319e2d32adbc3910eca2f2c292816723c21f8c2e295b6b20b19ec38f5903969a5b7c5b2587fb0fe1b1ac19c6db0a1260cac80cba10bc22efac7fc16128d563f6284847b097163c609398f0b1f7117c21058f9882233bac7bccf3284633bac7acb6530c30e3cc2fc1670a4a1d94163986130bd63ce1db920ab1e30d1493652258b924894c6d58ef862e3cec18e58ed811e60ba7aac18b1ea963ae0b3985511ee23ec43d8863264a61d23fbc3b5114e1fdabf5c87f11f51fdeaac877d076a0b443fb86b32fd563a63808660a8db1b9c51b946cb1cf4e8c29c58e588c21082915d22b2ee5638e3bd86df0c95638688585a0b1bf00ec01c864ab1bb1e6c2b958db8b923b829b7c52526dd4f36b4493ccb087148cc2158d9b0ea2cf2c6bc48b1f0963564879802b0a31b4ca0782b3044e61444aa481f903e0792c69c1310a56043aae8d33308225742c68c67b2ab9629e2c1926f314e14d2c67c3c7312d63363358d22911b22344ac58c788f61bf436d84ed24fa197cc6384b8b1971e8c9bb58c9adc613c2c63c09f014202f2c62c227056660a2c61d6f30151612e4a692e9303e14944a988d912aa22f4c2594aca5f3089c97c58c1a4fe508ac5fc5070c2d62f611883c2b177059c2d958b98d4a1ce41b358b78cd262ca2a3c547126d62d62e88ee0b1671e5c3bc83530f8d62c61c3838305a20f0a20ac631082962b6c5690f6b15f05fc7b658ad86ea43c2c55c4112ee562a608b8a3cb14f19a4203921ab14b52cc5ab58a38a7214f4c50c44d2ead627e0b0983a91971e4c330483b819e13fc41d88cab13b25343f1589b8dee2482c4cc1673075625e91392e90a4a059cc31589582f214e2c49c0490096199a439c1e510e62152c48c1612965623e0b09820b11b06b419f588b835a07e2c44c3d12841621e01780330a7962160c882f51112217ac24c6233091620e1ee818cb1030404091481f90ea207abf1c2d92fc561fe11c8235005151ce3bc9472b0fb059cc3dc3c704560daac3cd32317fd61de3678634b0bf0d1cc2f5875871e08a4c14838f013250bc1ef818eb0e7570ca565871871e0f1c115986cb0df14d446e892cb0db059cc2a986b91360daac34d2e9303d49be3b2926eb0cf0f14bf25865a55e481cc31c5b30d4e0daac01c765300551462919450b08b1d94c225861aca2221ac2fc2c7298561760418174b0b7107425b585983ee0ceac2bc3c716ad61560b3981eb0a71e840fb833eaca34ba49139650a4df1e24937585190f60942a54d81f29520642c27c18507dd61360b38bd4b09705fc29e58498f1e24dac23c1e1068a0cea41ac9011069611631187872fe5610e2c18538b0830894490583f8e0e52c2298c7650a6160f62308418b077149423b85b2b0731ac4362827ca96311eca58578988f65e24a584275807200d413a51e18e120f548f05835aaee60d43234177804205dac1bd435106651bc1fe983588c61062c19c47b097560c65c183c716a905de0128176b05f55440bb582d97060e3459d41d58efe0752c15d68b24a560a604c86d504a1609e038806b0585609610f82c287f70fec242582387422db2c10c23105a20ecc1c2542187665082a58c50709e54b6638392d8a0834104854817f1ef912c624f84b10d8d0f4e1e994b0b03f1494c0d581d94d622f49c0581b88e216ca41ec83d01696066b7980a4b02f08c4be756c5ad8a020c13e581581ce02aac09c6ab0d7212d2bf5d7eb070960461fd841e8cc71e4c3315201879e4802bfbd61d2fee1062954c0212551603e0128122b01b))) (q (ReplayFast.packedGroup 6 0x488c6ce54658efa0ed4a3257ef8a125fbac75d265067d629e29198a6b193020cb9249118382521448882f4b1371bf428498c90cbe12d2befc09908221b3c53588bd10f64ccc24a98290cd213e4bef58958df21e8431e586182f241b2a96c3cd0dea08aca965841811e05b2be2c53926da16b2be1d22712155ede27c8722abd72364c4a55dbaeea13c2ae3c67b0e39556637b846d25792b8e23b989a8f4f1e7449246a38a4a045c3b282c702ce0e543d385b30d4e1a8c571836ca6234c444b0553b8d7609eaa33c11728cd546636b921aa94b1b7413c51cd8da64732a33c95311b214e2a18d5190fbd501e8f492272bb5500e900956907854f1e335894aa703521ca0195eaa5f31b7413d52ab8cd6521232bc6ed0cad482e2e98bbe925b4abc41194311b351e9e163876511ea23ec95b88d911124c9429c82f306da1e9c352892ca3ef0e743f1463d8f12160c291932b121e153ca03926e872f0e5c31e4dbf884e4f1a6d2d27f28d5368623b93f0817f037c05f431f863e0a9a6c1c1172efd34f616c953a99eb1df437383b90fe133be8cd91a30f52459a65cd7a9302a1c8265bd6db10ee60a2659c79b0eb931ae36c87ee98430d1c3c2993a981715f422d936897fb47a443b4819807200dc18e45658de611b4a98436f86de30841188c0b076e32dc3c2856505ae482c9008385078a05845c78cb90aca32dc3c28c0b06de30841db8b8f19de482c1e292010dce1f443b28c6b19661bd41a3929712c6258448787ad0cd22ff440c8d9e97fb600c6c18bfd279611b46d094871a7933be2dd955898730f2c8884c21984233bc2b28cf50b762d945998117013230e2677ccb706de3084a59878516662d945a683473275339e37691f699732d34c0f86f5256e259494b4c39acee5ab47a54c2198160dbc2b283b51871302e65b878506de1d9467a8c2118160e2467383b319721b449cf894d25d2607c0b094b32f8633bc5a64ce797ba0dbc605838919ea308465b87650da24e7c4aa894d12b24ba44148ce7303d33be37a93fe99cf058443d94b316665f0c97c8b4c984f1bd44954c0b984233d42b285b9196e3c7c3c2836f0eca302c1188c27273e2f72605c5650b72467c1d28c0a984333d42b285b906de1d946d1939f12aa21ec1d48c21322632ca610d19f0766308404c98c51f3e31acb5694b2996f2f7cafc836e99271be46d24c398efa33ba613c5250fa6254c4a6893725d20b14a52981e98170ea4613436f86de2dea5fec8bd14d618843669841270124ae955924c903316ec453436f99ce1e141e485313236302c1b78389103224ac659481986de0e24673991b18160f243c283b910323084495c52502ce61b4c3286a11b7d20661e4822930da2f2a1b7cce73236302c29883c90f0a1d9440c852508e2519c91a86d90fe21df45fe8cb70c421b341b78c9318710dbe3e8822b0dea0dbca9883631255556e33d9486a8cf339cc8d8819181611c429883c90aca08a41c686d52a621bac91a86d9326a1fc48c4877d082232da6e0c5d327dd369633d97b7243520662988da51965070e16682cb103221940e14c938d9a104436c87d70dfe0ae4a36822d08d6556c13d81b7012a571ca334c0b8a620f243c28565192634342928dc10772302c0b38229285e579444c869f2f8937062b28531192636963be8d1b8db21fc267ac565171d339e2b28ce731ee346c6d28cf51b8261841dc98eb185137062b28d1b0f4a48d46dc84110db21fc43be8cbb068e0e2c6e058f796f6339c2b286d927421e744a392f10b8a63dc4a385650db2643c9d0c77d27415766366841108e21bec36c92f10b8a493447b8a6b117a57649995935ab7e1084c81c45f0e35576633495d8b1ef640c5c788992b6f4adc9264dc1a2ce4624b44842099df16ec3f94ce78aca1d94c9a838919ce346c6d28cf51b821f8c4a692e930a9339e1df879d0fb215943b283c1306e56dc6798ce7199663dc67786d1327f1044c2555b7ab6e2f72c9ad93507520e3c679593d884264e683891d90a6646f2c9ac5650b72467ac7ac5d51dc11cf63e8873cb1ab174ca0d5199921e5f92888c6f5252d36fe4af92969b7b36fc6de4d918f4224622b2c7a50aca16846c88bbf0b062d941a3811722f658cc8364d919b221e942b285a131ea067cc9a9939076a4804be185e7177e44442e98bcaa223160c3c28803233244444b083e331a964e65df98f50cb22dec1c781731795632628498c9306536463d285650b4263d4c9c99431b221964be18bbf0fb608dc2c18f192f0264fa6c8c7651b22370465d8347300664f44a15943b1ea64e41e287a50aca16843b28659177e2f74a1085831666503c0cf89532226243c1ee9802b27364e43d285650b4264d43c2819f177e160c8d49113079e4884ca192970dea2d32ca1c765328364f44af593f8bd649e48ed593d90466422c9cd91b16f564de312877b242564be16b83cf25d628ec95054e9868e53a2c96d5a7129964261d487e28cb364bc5bd4565b26a6424c9682d70aca1f5c3d187a5326e0f141e598f314762d945998b4d022e52cc11b96772f9a19640ee8bd7038240cac9bd9090f0a64b42b298f517962d941a39939076e64dc5a69931166564de5b28117326d64e616b87d724022d3437a9931252e2ccc4af8231146e4abc1c2978102c264e2c9dc39f1c916426c9699090ac9) (q (ReplayFast.packedGroup 6 0x584cee4c1db3a20d8ca098da133a24b6c1b785dd0b8a1cfc1b18701339a1dfc3af8c1d1b0a33a431e8953184530766d092db06de67442ef85dd0b8a0d8c38099cd0efe1d7c29293f119c234d4af9988918394fc63af873f27e218f434c99d792a61f7a6d0d2db06de67442ef85dd0b8a0d8c38099cd0efe1cfcceb8ba31b422f02cebc73f33be361296dd2db33ad677e31e895331894b6e2c3836333a21c04ce6877f33c255d496d93c9244a199e3a2873f0ccd4b6e96d99cd0efe677c1b199d133c255d42c387010efe1d7c3a2873f129a4ba4c6d99e30b8e199e5e08ba3086a654c19a8666b3c72534974895311b21494cf159e18a4a161cce6875f0b8a5814cf08953129a2364cf2d2e933c714e40bc946ab3c31dfcce692db33bf51f41c88b7ca63b1714cda52db86c6674438092db0b0e6734ce8877f0ebe066498e85fb120a208c611d40f18456776c0f927f331561663a3873f30b1190e8bc8643034136fe38a86c686c70d8c6df8785339a1d7ca6b59db8dea08ac1e6839d1da263126dfcdbf33a1195e02180410cad676601780330a7d50269e7998a984762246114dbf8efe36fc1b7940933b257e467459d98b0e673439f839128fa255c41381990bf667562e292f0a81367342c3873f25e217140cc931c9b7f1dfc5f0873f271250242e285dd17822e8c6df8bcca8131cfc97843638efe2d3c4a3877f06c62f9a9e1c72108ce1a4a34bc6db25d50d8ece98363078a67343bf875f079e4f0c34b8b7ea78765049674363b3a667343bf875f0e8e50241b199d519d24f0c1c487e3129a47a4cec59d5b39a1dfc34bd9d912be208cc6243638f0a67343bf875f0d2e67541b1895f33b34b3c5f059d5b39a1dfc3af8be116fa4b4ca1086d316695026ce6877f33aa1e14a048bccb3ab67543bf8ba2b3ab674ccea99d78efe2f32cead9cd0efe1d7c3a399d5046e4f0c1c3838902c21f8c4a692e9303e2e443a187412f0167563bf83c916f9674e3bf8b4eb3a31dfc5f359cf87920e4494b929128f94f6e3c393db129563c62ae85a08aa31d7c39f932b121e1544c7887aeb39b1dfc3be8be4b39730e4904987ab3931bcc2ea87feb37311dccdc59c78f2a4d7a47fc77711fd671634287228487090c24948ff8df61e44994467791fe19dace1d24d2b9252daa06c76b0b0e1e14a0653af81124ebace0c4ed337f116c21d53298dae1a14b8b935f0c8a1c6c99487c2b37b05c486a571b88ce5c6acddc3470ece1eb2cdcc6f327c9124636a8099092166de0cc9112b36b06642fd59b38f0a1ffacd8c669290966bec6d81170a4a5932cd6c5fd07de13e41578720b357172ca0d59a9a3d230e2433c1fd10cd55be42988712add01e603c80b0b34f09a4bc740c381c25dd437e80c2b34b1dd43f759a3a2ba410c2999154b343054c08e599f87be45a2a1bc14301ea50da426c84d02316676999841130e5666e29285349177026436a88baa9870e84a61599988f6142425a599781525ab411e8384b32b00740358120a7ab1f4c9d3852727a9664e28486fd25f950b611b942cb323149c2e89382b31f5f746459422944f059c2e48a26b31b17449c659818db66602c80c4711241547ea8f83eca5571b3c95552eb8fb64baac62c76b23ed113e1d298c4882b113c20a5765aeca6402942c23b25095e4e0679792a3f7172c8fd559980ba5662c82c6d7320952de3b794b68caf1e2c32b598b8ed64e7ac7ec6db31f951b63eb946ca6671dbc999524185b24902a42c6cf29095606022958085cb1d9c17259898db61c72ad4c6cf0cd65214ad493cab30f1b3427d5985971a2f3491b8b30a5db1774976598388ca147ac74c79931d155ae28a84bb096e55ac23e97312bf5660628a87208d4b23d447d8937264a1a941b6597f8a1213b29d9c77d276565f62c391d8b2f71df49f659798c06504a497d2af125d65de46c890f125965d629285231b155dcebb99422b1bf1b7cc6f44fb882213eacb8c67b0c915dce3359970a45711b491544fb89f65dcacb9c9050bf135762e48d5cb2e34f3c99b58bf8bb662faae9c5dd2ba565be1158366b2db309467a8cb4b2a71e7cca9596b85725e42cb4c6d90fe9659e1c582f09f931b7437f8fc8b2cb1bf427859058df26412af3c71f096a19a4af3545d8dfa5172b3dc13d2cf55e560d69794b2c71f5437a822b1241658648799329b6b1f5c6da552f98b21754a97595f8bb6185218fd36b063d0aa638582a8a86f50dc08c595d8b964e2acadc2b932b31b647b2595782ce606acaac35f0775654e21a857c98b31bcc2ea880684cf1bd462c425784ae099c363595183063dc262cc6f318b1653e28a8722b14f145430d586f8c421044c3754578bb6515a496c765314d0d8e411892d06c61f8aca6c2310585652ebd893fe8d2f149434b589b88f6626a18ac111062936d6385946c9a2f36d42088d168cc31be43cf867b0cc165269489422b28f045c1ca82f2aab31bf4c8b49359bce0d9a34ec6f92ab11a5e49a86970d3a2bc2c21c7653085651610f9266ab5b0b4418e80ff2b59242631089092845650e08b906eb277045c82a54c7a98e254ac8dc1670b5d643e45b800ab1ef1cfc49249118cd61b3c48855c78db21dec6494dbf88ee36faa3ad207104651d41b355598dae571aa18c22b2ab14efe3b293be926b1f3c49a893712be254ca1849339266) (ReplayFast.packedGroup 6 0x516c4a983c5281a2f3a2a8cc3f07a61e14a0d83630d961d7c2a8945b0c730f2c5a5455187a60d8c36587850ebe1d1cc84945b12a60f148cc442592a664220f5c6f30dea30f20b4c3d30f0a0d8c1c78ce907a61e1461f877d0e4a0dbc9b6932b0ff20d7c2a883d702d2068421193e112020d8caae86690efe197c0fb864d0502243c1e482e10ebe1d1ca5387ad0f56257c1a28349255e614c5e3856d084a18e4c3b914103d65504a7a44258a5e2f4cae185ac82d31fe41af855107ae51a41e98c3f0e8a1df4392836f26da243c3af878506c619ac3d5857f251e4f1c9e582010dda1944211926f0cae0f24401895f255e0a0439f8bc70ae6176c4dc8bd317521494c228477084a16d416682cb02d2207aa34c77d17d515461e9936d0aa21df45f5940d921e4a3c1e983630e8e1cfc9e39847279515461e987850efa503461f936d121e51a42a896810d3657945e956818efa0d8c1e987850e4a30fc1b783c9100e257c95789630c422d545e3996317a6570e9268477172e515c5d455098bb63682a34c3d30f0a1d7c3a397e4a81b1df41e98c3f26da243c3c287470e7e1bb437986f50aa22f1c5aa8beb17524c2c6d0536d87922584a53455187a6160c2918550987f0f4c3c28363287e30fc674943f072230fea1f940d075230fa674ccd9129a47a49b64c3f87a60d8c36587850ebe1d1c66c95fd12a6253437686f5121e47a45bf8ce9187d50fe3be8bb8a81b1df45dc83d30f0a0d8ca11894d23d24c543ff86f52a2931a6aae8c688e4b51a41b199492a12243ca1f83d30f0a1d7c98a880318721c94a8a8b748e4b1e142c38725281954565da8667168d54261b18953284551a6a1f83d30f0a1df45c1946912c2534698a8c3917d6199c5aa546987a61df45dc943f17061e141b1873f121e4cdc334866b17d61be4333863d16aa2f1c61c948712be2ea495798db17a550fe1e985ef0f0a1fe41b187790efa1d7c39f835f287e25844af890f104651a45dc8587266e0f243d786690cd60d145f5955d07ae46a493698f1235951a61c88cd8a87f0f4c9fac78526db0f2440143d387a61df42f78199033e4c6e2de9116a5670f2ca3f51838792305a825d29125cd3e3636583309ae3570c27d4d0982e25514118827a99e3170430a42438d4e090a321c4110d9652b4c2587e10306062cc0f936d33bd0f4e1b199cd32920f4c3bc8b8133a667341b186cb0efe1de43af874325661bf467885c5176e508c4a692e90c862edcbf7993f172933c6c6299d3256667343bc8745262a2edc5ed89b5136e2fa4c6a850d178a176c66dc43532a6505ca68813125a931c62ea8ba6920b02647c646438dba608492e816108d6366a1e9c3d30ef224145f899cd07220d8c36587790ebe0f24a848cd9129a47a49138c170b8a190c5a94c17a5ce200c35095148c8767341b1839107924fd41af87792d0267341b1839119b225348f492e90ef2190c5e8895d174d190e37f99cd06c60e4466c895514d60f24365875f1aee1de43a1874117d25574971866930ce18d43218c170db65e2260bcd1131aa3422321c7790e8e45e4c2c86432e1e0c148c18533209524163bc8bda8e13104491543d3b3a667841b199cd0d961f3c3108779120a11dccf483d30e1235c466d85c9284625544a692f325d2305cc4785b08e1324143bc870933990f4ecf4890533c20d8cce686cb0ef21d7c3a3873f07a64c6c6788c7133ce51a21e9c4771ae2318466d85c907a6508c0b0943eb3d324143bc99cd33c20d8c365875f07221f844a692e9176e636c5ed59e78b8a6742571c22b15c52416cf389050ef26734cf083630efe1d7c5ed8bb7284667ac5ca98c70bc267a45e259eba846254c46c8955117a149420894332efa17c429a59e992ae209c2e385813369679e3bc8ba6a79306649e449058ef22e9c3bc8bb707aa67843bc8bdb339a1bec39f88172e3e17144828bc4b3c31d7c3bc8363339a1cfc9c492f10b8a6782cf1d3bb1dc167863658bb7174e67445e858c7b18e5fba33bc5230ced677e29284110a79670e2ea92e08cef160429a448d88e2149436684110fa21884ce1924d26de23dc47a8a6b117a248446c933309261234376853d0412114c06a81430ced61ce2089873296d674e3bc8bd0b1ab1e34c6a52b3b18a0d8c3bc877d17de1b2c9598ba6b18b63143bc99d3174e2edcce6873f26324e249c985c517b62f145e88905a3da160448299b4b3a71de45e88779176e6734c628709b3a62d4c38483630d961d7c39f97cb33a1674e3bc8bb706c61b2c9c09423044e08ac4a68b3917024ba4c4fd89f3041674629295f2b39b1de43be8beeb18b1de45f84da59b4a0cc2c33d33319161f829c0c7cf0c422b8c4aa9422a63714942e495f286c71dfc1b1877917c54b6e1c8987b26365b72670d27f321130764a9890f12aa4c8c3c3875f0e8e1cfc32998470f590d8e3bf8bb319c225348f48c1d0f0a30e41b199d29b431d7c3a2938099c33384ce64363b39a0d8c670c75f3211199e1e79201060a61621b1c667183a1e141b1875f0e8e254c48783cf2fc9199e1b18c1d0f0a1d7c3a386670b8a33844a9894d121e47a4674d8671005338660e8785339a199c2e2941b0efe33a4c6299cc8ccf1dfc5be877f339a0d8c60e98c52aba19a438287850ebe1d1c4a9894d121e47a4bf2926f078a4a5c37986669847))))) (q (q (q (ReplayFast.packedGroup 6 0x308c28a87430e825e046918c5f12a6243c3d5852f0f5a488c299858b0afe128423e846b0bde103cbee8031129a4ba49918311061e0c143a387450e7e16b42e297690aee15cc0238c5d0cab108c5f684390caa1944037845d00821bbc9b28faf1e9e419c06485909a471d7c1b184050db61b2c1c48cd912aa29ac31a8407184614542f787430e825e0444984b506c61b2c202875f071233644aa8a6b0c6a101c25b953512a6243c188848707a6317c3658635081e5f7401887ab0f5a162c299922320c63eac01e80cf26ad317e35c83d3080a0d8c1c48cd912a6243c937894d25d21b2c188830f060a05a43a3873f0e661e1c5f6989318be11ac69d8d47248216cc956816131a5317e39f86b931261d7c3a384e318bb490495698d3020a05c41ba961e984710141e98363071233644a9890f187e0dbc99b87330f0e1b2c3a187412f0205a462e87410db61d0c37c86c708fe0d8c1e9838919b2255453584050ebe254c48787b10d9618d42038957104e1df42de8c5f0e4213e46114c5f814612dc38c91de98bb355cadd8dae98b7126438d4c23b23e17fa042c6bb0db6021405197ae95e31d0c3a0978131fa469404280a28ffb3174999440586c61ff43af83d302d213ec2028c2303422bc45dd4c238cd6348c6be8af18d9664fccc5440586c60f4c33581691b5e2bc427d87fd03420d8c334816907a610144868bab290e2f22578c1691add147e38d871d01de147a3fec36309f61b2c1e9866b0cd205a43fe8c231ade36bc37c8af10661308e0b48bbb06c613ec1e9866b02d2308c37e86f90dfe355c63f86cb28464e044a6822704564ba4618989f16fd308e1e986690ffa13ec1b1942315e3255c41386db2bf61c6c1b78c3f09f217fa48bd617122d1ff63fe83d302d22bc40cc8d7295e306641b747fd8ffa19a437c95fa922f1d0c3a086c709725bcc12d92468ffb065427d836307a619ac0b4875f1b5e35f428a852531821c946ab938330761714a11861d12a615fcaf547258cd2664a333c78927c113ee3be816917e510161e983630d96508c4aa88bd09f60dbcc5584f908221df4243877f0e8a1012271c4c12ed267446c544058b8246f4c08841f084201bc03984050336187a0d0c16903422e62218d3cf2db906865c481a1171a0d8c36583d328261c043af85c533a24fc45c385e1171506863be8b9682d30d8c3fe81a107a610c4a11894d23d24ba40b485d50b8a1e143af8c3909c6316c967869f1b3605843338ba5135e2d44a0594b317262dfc1c893da8ccf0f4c3c2843106c61ff40d09423129a47a461c895514d605a42e985d50b8a199c5ce8b492aba502c33493331715199e1b183d30ffa068421884e30f0a508c4a691e91872254c48781690baa17146d08b450cce18e65b98391312d138e1e9878508620d8c3fe81a1284625348f48c3912a6243c0b485cb06de174c2ea85c50ebe1d1c39f83c51476138cbf28971169251a45a244e386c61ff40d083d30862508c4a983c5281a0f243c2894d23d230e40b485d50b8a2e945a88b7f281652cc6118b9288630f4c3fe81690342172c1b785d30baa17141b1877d0e8e1cfc5d489bb137e2f1ca348beb0cd6138c1e283c907962e0c5aa9201060a49b419d81e103da10c2271c7850ebe1d1439f940083431df45e98917166206841e283c928422de20d0c75f06c606845e784e30d9635dc3928391079e2de2271c6cb0c724b4a0d0c75f06c60f4c365878503422d2c31c86f515e106863af836307a61be448b8b310d961e143a18741045a0ae4be88667034207dca4e82a716f20f14271839127fe1bcc5cf491786c61b2c1e987fd02d217143c2875f074e503c4a9894d121e47a461c8b4b122e0f14c928d770de62f3c5cf955d1b4219a49378bbc922f0f4c3c2894d23d230e45a58953121e1d7c3a3940d2fca2f3a486c58326d910c61b187fd07a64f1c48b890d277e208c0b485cb06de174c2ea85c50efa1d7c3a2873f18be15fca118ba913762e5c5e3870b296204bc2b980b9086201daa34c7450a1a336a9edc5252846254c46c988712b220a44aa88bd14d61b2c20898672efa574429a86752a3d4db6208998b27f250aa979c66b2bbd317e33593da98bb322ccc54c5b8f0a652494b47258e4a4b3a3fec7fd02d22ebc2e58bb08ffb50fc1d492f30ffa0d8ca1f86cb07a605a43c2875f19b2254c4a6890f23d230e462e85d318b6542462f8d77078a5032979c7fd06c650fc36583d30f0a1d7c97987fd06c650fc36583d30f0a1d7c37983a926da4ffa3fed469287e1ff41b186cb07a61e143af8b9b0de62bc2a34d43f0ffa05a42e283d30f0a0d8c3af87450e7e516c9718bb50cd6500695292cf084625842b9890f2801516e5d785d317591ff61e487fca8171dfc3a187412ad25fba3fec28107a605a41b183c50ffa2dd4a8a92010cd60e2460e8cd8a6db0f2c5a352f3989e1bd41e58af0a44719d410397dca3334ba4a055141b1b633a691199c8987f161c1b74c3d94d64cca2a8c6cf25e505a62a88c3f06c61df43a18c3d0a4a05a4674896312be259c43d92af105251ac92685ad02c21a9c235982116762e5c36d92eb16aa0e941e597da99d305a42a883d30f0a1df4a684c3d8aa224063be8bd282d315440b4877d1705207eca493148e4b50344b045518aa230fc1e9878528360d8c365875f2846) (q (ReplayFast.packedGroup 6 0x6d43e981a10d96508c484895512a6253453588d92656243c97484c70a6a14e43d787ab316a102c07b81410cd66754212c54f260210ac27a81288663251c5aa41a1810a1bec0da83d302d203ec2c185230ef20d8c3be875f0e861cfc97889250b8a4fbc212938909fa340419881a089fb021439f87430ebe1df43bc83d301f605a40da86fb25e2249421285c50b06148c3c495fb0cd21eac4a192af11ae13f423585ac89fb1beccc085150db61d7c48b84070a6910962c185410f120dbc2d085e523b216e436d9993234a11ec28486692a0a1eac278894108462344a8d41b58efa2f4c39f8085036a1c041e9816901f61d7ca0985c50c7a10920dacbcf09fa0f4c0b4836f06c61df40da8bd289fb13f4042877d0e7e18bc31c93891a8918e61e980fb0f121d7c0b4858306c619ac3d5894310461b2c3ef462fa712350227ec36307a605a407d858312021d7c32a86cb010a1cfc5e799d70e025f2c31e4479904e66d20d0c77d03423482198c6ef11c90b2e23d997e81f70b2c0b4833106c602143af873f01f6675418a40fb87a605a407d836f010a574c5de44758082219a198c3d302d203ec1b7808506621cfc9c48b9c8663574c04242cb810a0f4c0b480fb06de1df4ae98bc681f70cc43be8bd30e7e0d8c1e9808502d203ec2c38f8d12ae209c98e881281f70cc4042877d078a0f441ea8bd30c5e2de45a5836307a605a4365875f25b63e344aa86210f9e1b2c37b822b124211d423c858712a62364cec8a6b098e255c413894d244e243c4cc839132de1cec39a80fb059614e43d587af103619d40a0882d033213f42ff462f810a1cfc5cf93190bc22ef2263c40f0ce618d2202c6fb25f90cc60b4808507a60d8c3be873f066217142e484052aea5b845d481b51749101604283310b8a17243be873f078a0f442029319175110160b4808506c61cfca11894d263218e2198c169010a0f4c1b1877f0efa1d7c198840528462b8c4a944058b0e4dbc2028b9717522f1c2f083d5318e2ea2202c5870bde4884912433182d218bcc6d88fb264a23dc1e984770ebe0d8c18a84c1098e0cc43c387350fa617bc042877d0e7e2bc44098beb183a2d542028b3b31122e0cc189330983b1d1c39f930b0bc92bc60b483d30b0e18bc91285250ebe57ac263462f898e05a41e983630ebe18bc571c5870a4a236457194228c5f1df45d480850efa18ba263c169010a0d8c3be88f512a6636c7c6862f17510cc60b483d30b0e02141b1877d0ebe1d1c39f890f266e1ebc334866b068a0cf419884c1062a17bc5f598e92aea15b42f243318e8e1cfc1e9875f02d2161c48787af068a0cf41b193370cd619a446c80850efa0cc4263862fae3e2f1a263cd39098e3552198c5870a4a14d4317833115c75814cf2894c898f63a42b6957482d32bc45d88baf06c650fc36587cf02d202141e986210ebe1d14a11895512a64c8c4878b7518ba2eb462f8cd7176a1e1c3d5857f098e17845cd8ae30dde2d1c1ea8c1c898f63748f08423098e2d1a66bd43f175e0d8c1e9875f010a31745d68cd727262e6a66bc169287e2ebc1b183d32846254c487875f16ea02144aa86cb0f9e18843a385c92be62b8c3998b4707aa5f9262fd42312aa1b2c3e786210cd219ac5da948717362b8caae8b4698bb508c4a9932b0d9657c4a8d86690cd6108cc748bb495e32ebc042894715e1308e1d496dc95e305a439f836307a60214a1f8c2318ba1b2c3af95d325e2335c2e28af098bb1b2c3e7862107225b744aa8ae3168d308e042873f27122e6a578c5272be516d639d85b48cab1e2421386ef25e5162ea0792c7260d15460cc911682d357e4042c08502d22eea27dc3452795138e22e8438898f1bc432844058c421542188c6cd1ae24cca187c6dd28e10c163ea9430836b1e1cbb9408589f60214202816906c6508c4aa8a6b26662e62042c16917aa06d436286db080a05a41e983630efa1d7c182830f0622145427d84c7080e12d404284b8898f1b2ca8b942286230e241b785e90b7a0c446ae91dc8623149436595bb17550c3e18281b50d8a1aec18785090db61dfc3a1874115e21c8432f95da861f1df43a18741046e55a41e043058efe0c4418783050b8a502cc63430586220c3c28481b50d8a1b6c202816907a60d8c3af87430e8213ec3658305284647b44aa894314d649bc31a84070972565493e85db17910c463be9351036a05a41e983630ebe0c445f983158d966742188c477044a18842e4836f17e614543659423270225545ab8921046e131c5c2839123290c3e0b48baa836b05a43a187412f022eac1b184fb02d206d43a38bd5284611dc4a692e91b3605841c2989917090c1661f836f0d960cc44aa895314d6236448797dd266e1ec40db8733068a0c5429c41b58efa05a45f983890e861d04bc086db080a05a41e983630ebe1b2c66c895512a62534991890f25d249bc4e181b50d8e1bac37c8bed0f0e19443d584230afe2f545d5875f0e8a1cfc2718ee10b8a15ca0dacd23094211f4611875f06c60f4c0b484050d960e2466c895514d618d428a85ef081e5f740188953121e49bc9918311061e0c143a187412f021d1c3a2873f18be1eac3d6857f0b1614cc9118d3b1a8e2ba46c58c5d1b5e19543778579183a04c419a81b5255934ee3af836307a605a420286cb071233644aa8a6b0c6a) (ReplayFast.packedGroup 6 0x39fc70a818b1bad10c658586bf0c4a1ab431584311cfe30ccb36821b1d6f0764180827a9cff0564ac84c338d7e1ab413c8b3c88632c2c0f486bf0c4a1ab43158e791cd6088c21883b32cde30cc6e5c1db04f130ce585835703d239e435682c10526271c8e3443196160d140f486250c4e0f0c6168c31186a0d4c365876918661e1c21887ac9617372c5858fcc998b085c0fc4b0b998a577c73f87430eb20c5c9178e1b1616331a73fd5df198a07a41c48e7f04d23adc1d9922f1d8e2dba918d2311c293b1eb1b87190d7a18943568bf317ce1db436587e112aa29ac31a840709722e64c338bba9d6f39fc66294f69d43084c9604e7fabbe33143ac87432ffa0f0a6e3c625186a331c67e838d1b8e3a126e5cdcb2bbe0534ac84dcb93a21d2c35a87590d5a1c840768dcb2d0a0cfa6e5c6ad0d6a1c7439084670e96189431387431b96085c0ad87c50d25372e35a86250d5a189c390871d08ce03b410b959f0d2533160db81e90c4a2fcccc78be68cdf1d2c3a187c483d31d2c3a186690cde1f0c0f44b179d0218c475b4b15874e614248fc6250c5600e410c891f03b12c4e31386290ac210ea33ace7f0c623a820f4d51d0cde2fcc3a587590c4e1b2c3b495ff055e596c5898b171b9619cc33a9667198a0e24b6e895512b221ec4148b15057e0aec1098b0918fe0cecc288227078a093c6c483ef0c6206ec3d4834b01a220bc43a81e91d4258b47524b158c4e596c6e586690cde2c54aff8bf313a2577cb3386b50d5a1c6ca6d965501de052cba44cc58eb218943138743062e33141a383a31d8d599ea638b0aa9ef1d2c3ac82b9057e09a496094f70675596e3358bf0962b2c543358b1c9a4b63346925605848e3792affc66926071ab435a871c8cdf19a435a86ad0cde1c72584cc330cd630c2337cbf30cde19a435686b50e362c24585c3a91dc52c26a638e990c6259c4779466f8cd21ab435a871b2bfe087c1578bf30c4a189c3158b051612370c6e2866f0ce21d845858f010c9e3ab419681f9052a391c7e48e0f185a503c4ac8829074e0d1477195111c5e03cc09b812910aa4c0c06583f0961718945858b0701de087c3a587590ea2189c3a18459269e4d14b2d93789afb35f43358d7eabff0abc1a28bf30d5a0d4cb0282932bfd58163a587590c4a28fc5858a3b07460f146c4cd8919b157fe33495f18d6a1ab438d8b0301de4192aefc74b0eb2189c315833d127654caaedd6671cc553de35f86ad29ee09e2ae8c6bf0d5a09e415c82bf2581570e74b82471be5371e6e381c11869569e77b8eef091637a2abaca372ee230642088c0c866f050c19b55419c3214cc75b552b83823a5a761ce991d86091c6fa4ecf9d323b3c1768e2e89c7189c31484e2aa3f06646dc551d8c4a2f9aa8dc1991cc554566b38d2f0ba235baa84c0e52ecd536e3ac8743063618943138f2b1d323b3c71782ed198953463a5875905320a5419d54c78c4a18ac13194c384320762445c60f033d0bc61638771045207049ae888b05e151c635e86250d5a18a422f84bb083d51a608296bc9c1b383477482891d5550fe6b98bdaa7ff1e8c1e893fea86318943148e790f7e5cc4b24540d88ce2402662ccc5197e19ac661540b998e045c6c054018d661aec38e53ff8bba204a9b1c6ff26c535ce1b78d72a7e303acc1253e388ca2a5c2d5534d88ca4d329f0c76129ad4f6e86e8f71048e43929e3c6d32db94ef688b91d30bea47729c0d11723b217dc8e943dfa2be0f7c8d54381b17a0e029b7c02703ea10e21efc3df222d4cde355979aa66337d471781851cf54c761e19200a63300dc01c89df15b62a9451581c12617045c819530986de2a9a980c4632ea94bf6cd48940a5e71e142e58765187e4664aff5219a98e1f8269ecd3d24314b6e293951ca38f1a3c34880769ffb47447fe84c5238d4b4e7fa84cb238540068ea91cb098a4002963c7950b554a2ecb992af10464e2c395939ea4831bf4025804508f64c22911cf97219a05fc83451ed8f0e4a2a8bcc6f33365446638087993125441e88c864f220d232e33f88ca911b0ebca25888d05e9419e1d386d3079644444af88230fc9407e3ba95e89f5f011c025857c9f1b045c0cc818c9e9f1daca6b4905882224126f3c79d271136862a2854b211135c605280ab0dba5bca6aec3e507be46126abc04b2e8d34ee5e885cb17e1348e16b81f7296645e4985833b1a43053ca4c4d01a30e4134299919699af257c90383c92b6120aeb6f882b2fa922461cd8229079a1bd44484c5f8ee6530a62ed7e106d1231e1d0901e89a311dccc888c709a13076350880695e32224c994ae388b210ea4a1c2c70eda24d248bc78b100d12566f3836c891f125434c848e9203189c312869291cb1dacc8448d784520e6c1e488919122235c396952a91af4a5c393889091a31884366846d106d219e95b896511f64c948c1477d843a076211dc2dd04760e1a3bcd6f301451956c13937c8b171bd4983858b113e1c9cad3463da5d247a42d885af0d3e1ccc40346398f1657f2317c4772f69153e10b833889fb048cb3b94da88571b449f141d58766608416881d52d324ef21e9c08300510d8e37a83cb100d06d639d87330e560e441e497b132965efc3f041a1871e0ea467e4169810a00e401b831a81f763bc042c73f0ebe0d8c04283d301f605a43c485230b06))) (q (ReplayFast.packedGroup 6 0x3b1a20dc6250c5201bc20d862b146e01b40ec86271612349458b8943013237624a1c6312c0909de03786270c4a01b434986b50d5a09da436ce8f1bb2122c7444431868e230a124c06f0c4e189403686930d6a1ab4124827781de1c6a124c06f0c4e1894036869303d228dc35a86ad0e3e3b0428e80ed049239e40cc8c2884931894315806d01d20764ae141e9849207a47954249886209dc1248b0b0c4a189c1118693142e11a44368b191b0121b65908aff2a221d6435f838503423b8a218c2771642092458586b50d5a10c4a6d80e72c7d10c613b8b0b06a6331cb5b824903d21ad4356843129e221b476f443184ee2c2c1a98cc706ae0d54590824903d21ad43568aff12865bdc218801d0e3e2a6c0749704953701bc28980a492871afc3ac8edf070a0e2c67e4277961607a412482772d8218943138a9b04461a4ca88806112863b8a54dc6b50d5a2a6c10f871c9537544461949438d7e1d6457f8385034109de58582771286285c54d86b50d5a640a54dd64504ed285e312862704462b4a4a1c27704922c2c312862906aa0d4c1ab9785123e10c4b988c34923f1ad4356872090db1c74218c0e704d2669c48f83bc84ef09dc61a824916164c0c0738269334e0c3ec1294b3078109de1248b0b0d6a1ab413b830f0d1e1efc218886d0e4110c634783570446039cb86427784ee2c2c12486b50d5a10c434787bf10da1c840738269334e247ea59982490db2c2c124803501d2419458c8ab8886309dc585822304921ad431286ad0c4e59bc349940d076601bcbae94b3304a1c8213bcb0b0446092435a86ad04ee10c4a06933d0e4110c613b8b0b06a60efa13bcb0b0446092401a83450c4a0c3c1a983570d1e09dc15780e7153641949a782b9147e27c452f8c0705e109de58596b7049200d435a86bf0d5a09dc3908c0701d23acc8328bf705664d8450b430f84461ad43ac86250d5a18ac3a1966f281a0c74a79872084932c2c31382490862250c1a7886d060e0c3cb9b891e861f0c3c58582490862250c4368301186b07a4619c3a91dbd247e312862718661a4a187c62b0c4a2c2c124843112860d3c43681d906020c3c0f4862719fa32141e38c352e6e247a61ac3d71dd1247e124862b0c4a2c2c2188943069e21b40ec83010d5a1afc13d83511642247c1838c33a81a11a454a486d961609242188943069e07a435e86250d5a189c4368c332a22318c349940d08c612e463c8c3519fa349c1c68de11da6122c76c4c799dc6301e1c883a7180d318e6f98e971dbe092c61a8391180d30ce43682490862250c3ac874319992b4e2318692952b1af435684b91e1a37d47798b191a0921b658582490862250c1a781e90d7a1afc31286ad0c4e09e415c886d0d26118c38c84b9152a2b4c1e383d71dd5300eb1c943e98031b2cc334b19ac9638ba569cc8518f231343fe8c62952b33f467c8ccf0ffa3372436c6bf0d5a09e415c82490862250c58595d104820b840f48e971d562a54a7a81a910ca21b40f28ad306523ba41e38b8495a71d2c3ac83d70685250e58581e90d7e1ab4b36966f18060ef44a18dc68863092458581e90c4a1ab4b5b835506a60d5c2188c0104820ef46e383a71dbe3a1434794db269e070451f4a9b96160d4c0f4874b0d6a1af43ab86ad0c4e1efca6d8719008e01140258a3f1632285c52f84f10af25b7c54d8ad330f2225a600c24916160d4c35686bf2d6e10c46018bf796160d4c0f486ad13e20ef461a94db128753b476f44318d7e1ab4218894304f20ef461a94ed1dc5250e31282bd05822fdc6168c351802301c1e3822b0d9653b44a1443184820ef46e383a71dc5092658581e9049210c463f835328422c2c0f48249086231fcb5b8c3305822cf263fc06f0d7e189435686272d160c2c6f98c7f167a0b04a1e4c7f80da1894315824103b23a5c1258edf060606147164431aa3a2c2c1a281e90c4a189c7068241304a54ac63f82b3086231e263fc6b50c4a1ab43138ec104464f0a218c6cf190a31fc64183a7086154ae5858241304a07a431296b706a60d5cb1b8a15142e31e461d91c72a5558de585835706aa07a431282b32c6e3b04347934eac6f2c2c1a981e90d5a21e41598a3f29b63b02a10c2410d7e1d641e1838524aa59ca706cb0b0d7e1ab4706803900ca27bc13e827907660a4c9874e0d967a092458586bf0d5a38341d9827d060e59ca706cb0b0492547470681e90d7e1ab4b368e1d04f20dd410f94212cde1a3c1ab970ca84337cc0bd8e5c9c1b2c2c0f4874b0d7e1d643568a3b070e50849e9966d04f2574410f8343029e01dc987868f1c1a2d5aa8ecb0b0d7e1ab4900951d167a0ae41d9966d04f15476120920107122c2c1a2862707860d4ca8e86cf17e62fb45f88431adba4f3c9e5424996161d2c3ac8249079e52cc9008a3b2dea10c49298b0b03d21af431286ad0c4e39e46eb8e150446536c349846308d2119c73684b92c9239c4682c48b1a09536e1ab959e88631ad435682bd26c6038c3904249961607a431286270c5610c4120824900de01b40ec94db06160d4c1e196371bae39ac1258e62ac6f1ad435693f129ef03b439054db8d6a1ab473c93f101da1c7a124c241304a09241e1830124a63b1e6eb8e67048e398a124d2531bae39ac1248e6688632c2c35f86ad08620e241d483a1186a331c13e827b060e) (q (ReplayFast.packedGroup 6 0x39cc5848d8113a2440473884f11cde107cb988e690f8e13142438e7902921ea433645459a1602b477986b50d7a349c69a962d161236042788db90a8a5914ab18d7d0bde181469c8cfb161535f603796a68a8b3bcc0568d351b0235f46dc86bd16121ad42788d952e7e3bcc584962d1b7a05fc6f68deb0a8a37c26decef3161258b47128e2b1c4e151626285449b733604b16874b0eae5cfc2b94d959bd205fc7114d818c4a197a6becef31a6a2c2472a80ad1ca613146be96448a8b15142f88b0a9afb394c35e8ef316121ad4278962d1cae1d2c3ab806f00e60674b6b85731cb615145854d279a4e3bca6a8c0732c89349e07298072c89347e0ad819a9a1702b477986b50d7a189c6858d1f1a4e020cba084f324ee33ec3a58d271a4a1d5c3138ef30d6a1af405680832e8213cc93b857d1aa2189c77992772c5a34e26a9cf1d1df615347204d518d6a1af405684f31739349e7798d271a6b51c4b224d27815a3bcc35a86bd0c4e2c2427992771a4e33ee67d8f09098a3bf2693cef32c5a189c93b87570e9615cc69a8d39161617bc3128ef30c524b9420e4b0b9de62c246998b0b1a4d34e66a88e429a4f34e41d48d269aa335442a285491c75354677c854d1c7d34d60a694989a4f1ad431286ad1a6a34e436587690fc2255453586350cd21c6a68fcd0b015a3bcc3a586b50d7a1d5c3138e771a3e13cc7389277099239bcb168e731e2615cc2a2861d1a653496023810507a5347e5848e749a173bcc73d964500de01ccb6b8f208cdb18943138d531a9e19b42194d0581fe5914039811e99f713242658ef699bb1d2c3ab8ccf808e012c2bc4ccd808a514a661c4a90b8532ee07e92a099631ab43a189d10fe1321625497a899075a549234c7f82a64e42600c04518012b8e313862915c531e62c68c3f0b1d0f4e3158629006a0f4a14ac213052a4b0263ac6cd2b89318e14c93d2989b03949294c358eb21d0ca6383192a5130ce04080a2914b22949674c318196035c7004c2d842e5032614c19917bd3066038819a9827037cbb34c01806e18ac314808901fe00a249ac22912692c4e0ad8cfa96171894314874327da107a57bcaf71cdd114e585845508a63c12585d5071e292c263128629262d2bde732864f1cf127c64f88f2a952b152cbab4a5f9dde18c47464a3f9bca37b42998dd093e33ab43278f0093a30c0cb19486dabb639e220dc76f18010d5eaa08ebc85e3122c6ed4249a90a5f0cad841e98c5618940f48a3704921d0c82f81d90d5a1d2c35a86bd0eb2106c17889d12bbe4f443e187c502a22c4cb22871906ae471c588961701ce038415e84f12ffa07a43a593d12c8a1d0c3e28b1302a218ac3128a3720be0764313886d1b8632fc6a88d1f2b4e109c6ca859502620484a8f8ffa90db1d2c3a187c30cd21f14312862713e221b46618c95193a569c2138cb10b2a32ac1888b0893e31d2c3a187c30cd21f146068c131616165460c8311185121b643c81c110da31321abc6bd0eb21894356803502d22c1c4f78a3d29d607044368a7c85e3106c315862503d228dc124874320be076435687ef0e961ad435e875106a60d5c4f88a950e364d9c58180ef0c1a4d3cb819705058649d457b82f1325e28f40e0951a85e30d5c0f486ad0d6a1c6c58186250e86417c077934f13e20d4c1a282af0fe20e2451f95f114ba0bc451e4a3f947e0bc452f4af783d21ab435a871b0e861fbc9b3860d15ea2bdcaf84a958492106c1a9963303d2092434796450e3228dc3a1905f06ae307c3df8a94983f039c603d703248d27c61ab83530e8607a482f8a370e9618944f789f1185a57c438c868f0f7e300c58896452c72039c614957526fa379470f81851cd9106e0f482490d5a1ad438e87210c56189451b874320be07643f7874b08364fb428e957901561f141ab8ec3180727bc4f891c6883707a412486ad0d6a1c7433487210c4a28dc3a187f1083603b40718fcd06a60eec9b1963d161330a46dc8cbb10f231d220dc24903d21ab435a871d0d1e1d0c82f8a37033e3f341a983572e065c1492393c508362bd457b91c6883707a435686b50e3a3f343a186690c56189451b905f03b238bc0cc94311d8e306213bc4691285092613b81e90c4a1ab431386290e86106c9f687ef083e2c2412487190a1a146c301860d1de210e4bb68f251e2a3bfc2a295151b2a1044685424983d2106c58486ad0e8618a431293ed083e092451b80ab0fe21ad438d8221128611a454a951117ef558caef4b21a4622c5e0c2817b1c252c2e3138c31181a307c60984272b4d2c2635a86ad0e862b4cb4387208837067c20d8ad38d6a1ab438e87211f9a285e111940c883709dc20d87191e55106e35a86ad08361c6c4a1c2211201106e0cf86b50d5a1c6c2348c0284ef07a451b95ff04ee2b4c584841b033e250c0cc96712bb5106e0f48a37142e189c31286290e864fb46be9815083e106c20880991bc92c2635681e90e8657fc56987ef146e285c31386250e961d5c3148dc316124fb4286851b0c061834c0a841b087235442b980991bd2109c6ca4b09833e58f44a14ad38cd22ae635a86ad0e35285e3128627161230b24a1c6250c4e36f220dc6250c4e349468f42778c4a18aca61424983d228dc35a86250d5a189c315806f00da0764349824904ee1c7c074851d0a3203b420d8c2d2a3e) (ReplayFast.packedGroup 6 0x31c02c84071c320d5c0bf80971c9e22bc26093b0800f577c25e8df50192049c0638007052a490c6ff4007abbe1f1c38c84e906c22b8c25e812700a2015402980c700b2297c9218e731cca2bdc73783f50a9610b4b9c88b5000e5b5252fd5df097a049c06392431c650d863a5875706c215e23e3c4bd1bea034c06a8127018e39c475d92432bbd13a625e80c7258a049c73d44bd9bea049c25e84e90c26183473a44e981aa3c3225ecdf501aa1d2c3ab84bd0af215dc2ed812d1e1912f66fa812709d21f1c25e8b0914be38cc3088e40961339cc3088f10897b016420386bd0d5a12f43088e7a94bf17bc06980c9024e014402a80590c4a189c4328dff1cce39bc38c829507ea152c57b842d1a0e364c456841111d21632432c6111e411f1e27485ef1bea032406a812700b2101c35a86bd0d5a12e47388e3d1c0a3c1478386051e1213b402a80c70f8e4ec472a44e98bde37d406480d500aa016420386bd0d5a189c3148ae32e5e10fc25c8e3d1c0a3c1478584e91e1215243e38e55180238942998d628f8f152402c862501f259ec5e0841117150d8622c9658856f054cb6b412780aa016406880cb0f8e049cb4b8dcf0e320a546f98ddb056e37a41fa864f06c2374c5848dd501f2219452f842d186313d4b324a5f856e37a42a0854d0a9637c46f6860708ca5682432c12701a20d846e980552d2e032c6e787c7052a376c38c8df3056e37a4327886500b20fd402280c71ba2297c2a58ded08ca136a584c059056e37a41fa8c012f3e37446f8854d14bf5cec471436181a2049c3e396970e3237cc0658dcf052a376c15b8de90c9e2194022946906c1219602c86250c4e00e46188af886c3049c06887c70196373c14a8ddb2d2e1c646f982b71bd2193c02280590e961d5c35f87590c4a189c6ea8865006e052c5848de1070a2dfc1b08de305325c3c9cb8573269a086452f4c318c623762584c12701a21f1c0658dcf052a376cb4b87191be60adc6f4864f00b2189431394c714bf37643188be090cb034409388179baa05e46e841278f8e036406381271b7a30cc0408ed92a020f647734675ab0a2192093c0cb024e383a26dd3452bbd0ade26d812c824f02043e38127262504b631386292ed5049e3e387191e5618ac3e3862529e61c6404081270982137426d8b090e960a5402980c700b2101c35a8c312a02205c0f480bd050204b433a8a5f2dd2193ca9b412d89b61374022803501024a843a587570c4a2f342e985cb17822f5c2b9812d0a0e4d3415b94ca98635a8c7204b098f8e0a5402c86250c4e3aa474a8efd1e4a18c43278be0824f1f1c0408045006a4a84315862529e603c4b51812695930fd421441278f8e0a540288053018e3a4c75381a9024e0304140887390e604a2093c12700a2015402c84c109ba136c6a98efb02560fd442a88b108511f1e06b80d91862371c75d80812d463afa02ccef32c5a3bcc31286292e620162229ce27030a37b2056cdeb030a389202ccef31e4218943149693015a114c02c8ac904121f1c0fd820d16123416b3994c72cba385a584c6bf0c4a1ab43158e811d6e59b2229c0590f8e3bcc79080ad0c4a18a4b4981552a963414b4782091bb205ec72640598f8e3bcc7908b0908a602b4312862900b23c146be969302aa37b4aa58e572e4e558c71f4d7d80b23bcc79086250c52389c20f84af1c8637b202cc0591de618943148d7d083e3bcc7908b09015a17dc25781851bd535f605680590bee1f1c7798f211612189431496632d260554722817b1bd5016677986250c5235f47798f21161202b46e18f211de62c2422987c71b0201040568147068a387c7118ddf1bea0164469817b161238b40aa85051c8938b62828e249c475a7c7794e1f9e423bcc31286291c865a4c6fa4ddf805e00c40168e1f1ba10106020832d2cc1370e0638dbd2d2e0204b954ac9959234166828df295933bccb4f8f208f8f3bcc79086250c5238b471187c72d2637ca3e3cef31e4238b4711874b0e861f1c0568dc31612114c3128629083e197c24384af1bd237b46f58ddf00861ea42fb80d91592558c6e8802f26ad2b266f480431bda1d2c3ab85791ba6152c56497569c5b1d2c35f87590c4a1ab4313862b03f638b4106820f0412080c7588e831d3a0764a638c352ac64982716cecd0416081c7608e9717ee30d2682c0ad1de606140bd8e2d1a0a3972711ce3b015a370c7798f211612114c72180ad01a200b4779862502f6197c58486250c52591420f8073090e39149ab80432cc2558c7114e459c4a552c72a4e43830a02b271dc0ad1de63c845848e3b030a598a6c0cd811de538ee0568ef31e422c24b2280732a9605ecb5c4e1f9bb25a3c6ef4e139cb205e47144d638e961d0c6b187c11ac9383672c817d1db9379604096e3057202f265dc0471975377622884ff1a3a16326e3c0d701a23772020c04300823a8a6e1c147028a3b226dec0d92d75328e1b78ca29b733c547228efe9b2b03e4b3d4d7d890e107a69ac2950e961d641a140ad815a34d473d4d518446499a69acef31c1e3544ac74d2780b6069268fc6b50d5a250c3904d0b8982173cc954b0b93e22b1a43ac875108515160728d1e815b3bcc6858545015a5a7c73a466d8d961da46bb40ad9c9600f4056874b0d6a1af431286290e86375c0168b210192060cb168e751cd6)))) (q (q (ReplayFast.packedGroup 6 0xe401d955d15f22b6e36b8648950b330445b8c010d4626d43c2806500c6019c03484152836277a45bccc113b51a8e600803500721a8c56d8add0fae2a145578a7913d208b4b0d8a37116e2b841c483b92ad2295c2928a351526059c1e482c70baa28c2542c6a315b62b746548ddb00ce01941ae8347150a22dc4ea8adb13b6300401a803b13be63f46de85d516112a1656e881b15b632a46ed8a851982273a542cc010a622a145544ddb9982272a654cadd10362b6c3518819076a0ee44e789db13aa32a44f24add95b633044f54adb93761a8c56e8ddb00ce019456d82e106ba070401c83472251376e56d81c1006e00e49858aae95b73004032806300ce01a456d8aaf146a20641da8a5707922b840b3942f11324adc20a946a95b72b6c40c8ddb2402286a6edcc010f0a0194031806700d20f2420a880312be481ca17816714552b6e3b18c010f0a0194031806700d2376c50f83b514860f2420a82cf100605a44b08345121e1eb49e58ada9bb7019403180691bb6377c44985ab2612069461f99b69bbf28941da8a489bb70904caa8a8519530b3c0b4834518020f24033806500c601a420a876318021e144018961121e1ebc61f88938b6e224a56ec81b0d463004032806300ce01a45548afd14ea1d943c28add145e20641c483b514a2105416783c902d2200c1a2896112be259c487920710521ebca1783ed07d630fc0bc85b719512b7640d8afd1552019403382e1068e0d7401b811720912b6e334955d14ed1a8e4dd86a3131521963b18c010f0a2192542c76318021e14033806500c601a420a8a5f0792200c4b0890f10cb1eb49e5866915091a8e033806500c601a420a8c0115ba376c40d86a314562b6c91b8cc113bd1a8e600878510361f44007800d1bbe28bc351886514a1377e033806500c601a420a924d11ea236447b8a6b0eca104436693bf0c6a677c33481172aba28ca29ec2e70a79376e40d8afd146a2b843b784110a4a493447a88d929552b7640c83b9076a003c00681750712206c032806300ce01a46ed8add13ca2944292847102ce08a41e4924a9bb7104401b80350076416c7c7817f2189241601a803b1bb6272c4828a2e9bb700dc01d8ddb0822045c82c4ddb806e00d44f28099022e3d2a6ecc411038244ba6ead20d0fc20e6c50d4dd3874657f26e8c5d3271924d61a289349b9f00fc9da4dc7961e279c51981c1331d370ea5982d725c607dc3d091fc9b7b33044eb4d938dae192a6c0c5850f121eba6bed0251ed605fc84b4d638c02203a518ca310b5d34d60b3897a9a0f409cc579098999b297401b800f001a059c0ba901a960f2adcc54881b160e28f40328063006e00e40e0923714fa5dc457a81a503324072654c037006a00e47a58247205d318e3748278986710447c74c0180ca018c0338069128e5c32584c065006e00ec034904922da45fc299917d22f618042d54ad5868e411a568c427250d2a2e1e088189513294440d8a58950b55745564a5f868a0d1c5128935859e05a245bc3b70e7922d6a59800f001a05ba457c6d3126921be31092bd10ee4d723e3c7c715aa173c54447b1a79e1ec23e3c5cb0baa2a2a27dc035007663f455e84fb0ba6174454c44fb95a2175454244e9a81249ba20ac4fb0b8a478427480772e0a5c0c4cb84152e1a17544c287c710ca25ea3e3c98b25c626b4376878b339e26ea27dc5c523c213a403b8997082a5c342ea898509d201dcb82970310ca265c2e292e30f461f5c8f0970d131626b44bd85250f8e188c3c584fb12ee0b1cbf9895f10db0f24967481b8ef6637a27dc81907120f2440d84fa90cb05bca594819810a0b3c40c473d845a1b9cb5844fb8f164b3c39e8961058a0b1c4878977155651bc0b489b509f6269a40dc78b0eb61d1401c816915560d144da92cf12c2243c3d693cb0cd25d4c4d347c78eca1dcc90189b489d317148f084e92e1919d602480470eb61d341a144e989d2261c2ea899a89d3012c02285c509de266c2e5850d13451056b8689970ba62642004c6310012105226dc02d007a59e225ec0cf2e9510b6a70808506110fd63eb87db077d0d5e12d941e812f066c30e404d809a46dc26291b2809b132c26491b0800f391c026800710ca067c0264007809a001c1ab8097018e494a1abc059080e1af435684b52e263c1c0678e088353386c58c81a883cf09a41e141a99942327c65392db1951049e02c84071631025eaef804d000e00d4063805501025b8c51b9535017a16f43a586b50d7a1ab431386290c1e1814c3f84ed300e10ea02ad6ab1c02033c75d404d800e049c3ab87590c4a18ac1ab8055024e0d5c72580f9012e049c7258007006a031c312862b00a237fc066807d1cce53cc38c8e63035201340258ae308b2136c1b041a98c561894a798059080e1c644368e4b1d4252cc057cb7d02ce2f32026c059024e39bc1fa8e79009a014c0198e6515ee06a4005881b116e21bcb7480af03cd0d5e0938007085a0d5c738442d824e031c06780db1bfe399c6318d3486af5e3473a4097824e001c00e96a31ce9015673880cf01b637fc733808100a25b8ca79810f048201540938e63052a39940d48053018e0b8433a94f480ab58ccaef4051806a18ac3148ccc800f37d406984bd09d21f1c1b08ae3000e3ae471b80d31d7a152c0938e67018e5a9c06980c91c02) (q (ReplayFast.packedGroup 6 0x10c440c86d9048614bc4e589e90ec61e144948ade851b00ac514848910320a344e589e9058e1e141ca952c851b00ac13a82af14520f3437a84fb091210c440c828d146a1e1461c896311064a340f08065261e0d7c36c87f904861fc439f874713d90a361578a29079a00ac24486f5058e230c1c596df068e54b444b93250f061e343c5888312ce2b2c586828d251a4b9c0f08919259a1c6454984c9232910c64f58b1b04ea1b7415796b1103208c451c843114b1122601584fb08e62a9c4f544738db2070e3ba87f0805700ac27d89ba80572c244e7802b03850b8e033806506ba00dc01d8a5714362b5452441c3876e0e2451481c3055e0b8c52b8a1b0f0a0d1c1e5934922210b8e51482e3058e26b4a9642e3945208ac37a84728387019c032835d0db2206c51486f5006a00e413c8923044a1aec33481c305c611ce51a87852bca28aa171ca290dea0f344508037006a00e401d82c72a5a1c9c3c28afd05c611bc23990331ea2416c81586332c6a54c4cc0848914f111ce08b8aae88df00dc0ca83e71d160bb482142e3aefe3e040f1c18507d9070e51484fb14ae2a2450d87850ec60d1c97e87ac8057273c1db8b090db21f5c1c48a29006a00e40348775334a134c0158b7f14361e2c1e58c3912be25944b392af104e20a43cb81c3055e09e435d81e307da066452699591492292cc7a8a4483c70abc39084f9068a0f9c3e2857f2af217fc52641c394521e2c61c89671052257c27d8a890ee20f2c31188a507d6065474582e314925fcc525402b80d21f5c36c89cf0eea66942698b0910360e2451486f5079a08ac0e197710f8e00aca98866912460abc465952d058e287c2388a2a838701a43eb86d9139e1dd4cd284d31612206c1c48035007200ec4eb8279280219a401598fd0cb900ae51483cd0dea08ac400890b0022019c12181f90f8e00ac3c589e514ee4ccc556402b94520f3437a822b2a622004485802b222254b44b1872d058e4c8c50f8969145e28cc239846f0c6e194c0f181c293af28a411583cd00d21f5c36c8775334a134c51b881b07121bd401a803b04b2197437e98fd0d8e1f1c2359530919728a41e686f5045622843c1963b27091f1e0088067048607e451487c7058e54b43c589e50d9a29da3e3ca1f0d9a28ba32eca29079a1bd43e392e712be4abc903893f144a2884c7a8a2a8a3f316c28f44d38df219fc7818793129e232cb0382590f82197430684d30932147a4e7cb0913961b6440d83891452090c49483cb180227a4aee89e7259e257c9579207127e273c4f0995913b64c64c7a89d693c301940318037006a27840d281991eae517a600ca29048624a427d852f1612272c3b886d90f0a2b7e1a38c3912c2243c56f4b098db20e2451486f509f6090c1dc83b5125214bc75a89cf045620044a082cf155605a44f483450f0a1d8c56fc7ad279619a477a89e695bb045cc214ab38df2232a27dc4fb13152a1636b8a84954f1b7414944fb89f628a41e588e5129a47a488889ad8f0a26d227dc9ad129a47a427d8a29848625c24d6d98b0ed61f74a078a5f052513ee55584fb187226b43c68a2889f71bd401d84490ff226b41e58c3925ce1ccc3c684fb1586299c3658a8f88224fea4d6c9ad0f1630e24d6c6f5135a0f2c99092e7130a17544cb4a85807200eccb84a5f8db61b744ea49e5807611244a78af8916f1dac36893bb2499219608b8a1e8e7b1044432452f93d6206c4f242438a5e2aac033806500c601a420a852f048622dc66089eb0eea1cf452f86d912be1fc49579955139e52cc0b0946b13bd22de12188b7284625348f48a5f998214bc600806500c6019c03484151e5a4c544f34a5183322292516c6d93349090e12188b70e7a070401b80392615289e11b83cf2939090e2978a5114721dd445b86cf0e7a1dbc36c87f10712289c4b1895f14d622f49578a2d143e1044a5b82432fbd28b639e852f006a00ecbb898fd145628b4c6d8a2094a322dc39e876f281e25348f48a278a5e3004032806300ce01a420a8f2d262a28ca45bc9a70a5e00ec22448b58b96219ccae4865a41a322c8ff481f8daa4c32402c76f09191cf639e852f1556019c032806300d210546008a25156633044ed920d12aa253453591e9262a2ab433e955d33622aa239ec8b7103e14bc5558a2503821cf45328035007202647b9473d8a5e30044328a9f0e7a276c40286f30dda2a049908aac8e7b22d4524852f2ee22a9c55287d700ce01940318069082a300451b873d2ad20e245408867144d201645a8a490a5e5dc45538aa5155628946008cd7100921962a0852f2ee22aac40f8a2500ce01940318069082a30043fc8035007200ec66098fd13b6178cb05481f90362aa2351c03b08922c02297c52f14a226d45478953121e297c432452f94a2300435189b50f0a0194031806700d2105440f941b0a5e19a4aae8ade8a5f300435189b500ce01940318069082a1e14547894d23d2200c1e28953121e25545358a510ec2207c3108a8504821f743e898770f5a1eac1a2852f126e0b14bf281691b8d2a3e3518a850da626d43b087e10712480440c8dd494a32a1460086a3136a1d843c2806500c6019c034940f12a6253448791e9082a4c54a539179078a0f2456e86690f5a0d1c52886d7161129465288af91b862a3a584c03900766344abb8a3295bb) (ReplayFast.packedGroup 6 0x18cc27d47c78fde1b9c1dd463388de4e4c033824300ca0d744da863313e60d1c3e344fb88de1e74033806506ba003c27d87ef0e8e04cc19f44fb88de1e7435586e51022203c41383c50b8a13ea3f3c46f106a4e4c3f348358bfe02f41c480c112f611bc99683c5282617142f2883509f6209a41ac035007663f227dc0c1133e26d44cb897f08e220d4cb784fb11321cac95c4835858e25da27dd96f11364e2c39b84fb1321209e060881b048628145018a0b13e627d44fd89ff13ee18843b182c709f51f9e2ff806700ca02f41ae8243136a25c44bd86339036269c11587d5007200ec3108977132e2614b6f83470dee11dc44b916d225218cc49047c780d2206c0338693048628145058a070cd646022ffc06700ca02f41ae846f048600443ce948f05ae0f4438095e2817b02f423783d10bfd0fa639089510d8d068e16b8342817b02f43ba87d700d20eec37384d30fdd02f603280630182068c0068243017a0e2401b8035001e004401c806703f217fc1e2816d12f625dc4b8899f127e06649138fa3113e265c0b3908b211a402c14283e88bff0eb423744fb8f124f52237c02b01822bd4032806300ce11bc58e84fb147a0d741a381a5033243aa27dc02b19ea27bc0608243142a01940318037006a00e449482b320863dfc0d2818527b511be0158ab700562b9c555802b31522c1c4f794a1199910c6cc3928331b503063eb802b04860034009846f0eea5dc421886210db266944c584fb03d2285453e85ff15ce1b343e987e714f62a6424286f7018213e49158225044e584c3e340c1ac0e03023f3c43108de5dc401584fb14fa1b34573898b0ede01940318669333a4ccc04c89131806237467a98a933bd0306015824300c60034009803b00d2030454c8439009a1e5c297404d809a3f947f484c31fc514be2e28601249a1f0447b8669187913ee23786d9334a11ccbb887d70486003400987912f821bec9c48603090a1c844948a3714e111be40d87dd005601940318037001e004c033806908de4d3c57e88932ba629d45548ac30a5a169c2c184fb013214bc67a8a2f06ba045c1a3904489f7206c554802b00ce01940318069269e00dc01a803b147e3d2408b8a2f09130214ad9446f848611bc5058243005628544ff87631126574c4fb89f913f6576429285830f324e943358a0688df00ac2378b1d15c2224c53c8aaf0ede20d2237c02b0486019401b806700d21224494889319ea0d7427d8a7d14ca287c23795d3068e169cc8a8a6689f7090c244892919ea28dc36c802b006a00e427d87e7104e2adc52486fb076e60e492e48278ec6209c41ac79d2bb1209e01589c28fcf00ac552841113862a940328037007601a441344fb8d9a090c244892919ea1d8c3108065006e00ec03483c7071e13ec55284110fce209eae98a2b0b4e2af408b858320ad1f9e0158a3d3152643227dc22b005661b44008ab70dee1bc454095cd15591226310881b006a00e4033806909120acc27d86d9112665643f787f50f8e02141c486930df21c843f389db14ca2a0495382790d9a1bdc5528827044a20063e997ec8fcf122415984fb0db21fbc04287f51126206c3f383b7120a27523f3c48905661b6427d87ef010a224c40087e6904f00ac0328a5d05c6574cbd34801806e00d4007800d007611bc0ba927a8fcf00dc838465d868e360a27dc65d00b216dc310881b0fae00ac006801300ce01a436c9959090a1f1c334869309f61be453e8ab715322b9c36386cd26661bdc23687d3044a20d23e3c02b0e3a248c37d89ee8cbb16dc40d806700d21972351c6d90df61c7227dc7012826180c36c87208913206c0338069091216dc27d865d8db217fc37d871d0e4265e434945ff805629f42088ab689f700ec8aa448980ca00ec03386d911261fbc042835d22a645141a38a1f08222892237c86514c910c640d89a685d3021490f428d806e00e417482eb206509d601b803922520bbc8244251858e54b2015c02b145213ec13a828d0f0a094451c8819071224d4724425194520f2c015828d0f0a30e44b3882912be481c13a8241048624a415984fb006e00d440d8251145e20641da838915120fbc218942f02f23cfa128c02b074a28a41e5802b051a1e1461c89630d9e089c1598967105221ec120824312520fbc128803708630614821428d84ea28a401583cb044e13ec1468c3912c6257c4b3887b240e20a4218881b08de2bf451a8819076a0e2452b97db285d11be27d8a2904ea0f2c01582b3051a30e42188967105209041218929006e00d423983892086613c7bf428d84ea13ec1468431985e2c6a146c78b04ea00ac12082430db20a34aee8aab14650a3636c881b0fae09d451483cb0056089c12086f5048600340088afd161a28d436786270df220641da838914ae08fcc06953084eb00ac1208243125228a415983cb044e1bd427d87d100720e7c61082750f160a343eb881b0db210c457e8b0d0d9e20ac0e086270df221bc52b911f224211ac1b986c688631b6440d8241048624a401c95dd224a070457c428d96362c3c351894f2faa078443b88810fcd09d6514802b073e0904121892905660f2c7248c3912ce20a423783ee805728a427d802b091210c436c8819051a17fc13a96b1055e08c452b8a1b0f0a0f2c1a38c3912ce20a41d083ea8bff00ac27d8a290912))) (q (q (ReplayFast.packedGroup 6 0xdfe006837e947f00349ba4a3d801a4dda51cc00d2475100e0068402946b00349684a33801a4192517c00d150d28ae0068b10945300345294939801a24e2512c00d265d288600692d4943f00349564a1b801a495a50ac00d24a100a6006802880ef003403b4a0bad1a282a507cf7d22b2122c8a94a0ba8724eda13dc27b046608c40b64a079f12091c8964a0586ea0efa501c091090927fe3ec8cb293f700343aa82df05ba08c4a2e49f98b2a18524fbd39d0b5d27d634d86a120961f7a4f9d6c70fe127be0068465264d27b62f792f28c871dbc32149eb8ede67aa4f4c76f2bb1019622880648013082400444d18ba2134223ac03108e9279e36698aa862b1dbc18a49e58ed667424f0c76b33c524263b4890893bf1d4c1cb49db8fb650b225ec03d0979275e3fc8d0a93ab0534b6b44c78eca131a4e7c76528a1272e3b799de93931b34cce49c38d9a61ca49fc773127d110e2218ac88177120c05d43a7874e4f1a4ddc3cf1b8526d60fe974e80f3032403c49ad85b6634a4d3c0852875267e0429426862f021418b431d810a0c7218cc08506311e060428780932f1d043a187450e7e0bea4c8c15502ae1f224c5c6db2bcd26163b7986e92ff0214a93497b811e05ba4bbc6db2ad524263e7890892231d9c48842358db6626a0f9c23503e525c637e977892d30b1ccb34951810a56b249fc2c7328d24d636b8c928eff1dfcc1a492987fa5cc2491c2652f1d241609b80f30a9a18ccb2140658be20192478d82d07220e9c59348cba8ee53141da9709276d230e3cf9892914b1aac35884f091431cfc3a28578912f051c0a287ae912701746934881a49a5724999486fb326469428486db08f61bf4314862700b25cbc20384f131fa585c6f24865825e15da41ac2550185209e36d8059080e585c4138d1f00e611a493a9638904f00343a5874304424bfc8e38b110b3658e240dc00d3326469411085090dfa11ec93e84ed322e038422e92510e861d5c3a589010b364a542bb4819b326469411085090db61bf423d9833096a039c203805925964bac161473d8fb611ec28486db0dfa189cb06843525d61cf427847e782ae5abc3f387950b451f9e0ab956089d713ac27286c68f5b0f041e183790637021418d414f829e30fc5ed85811789053e5d88bad0b0a2eda084c14f0212552239ed2f709d65dd2328c4c11a1664ac2e48bd48c970034b8d4633908222c40598005085117fe01680c910410d561aa95248a7f5ea4052826d2de514de0828914899f194426784cc8a3f00343a687c12ede088ca0c44fb867251e419e446f8ec21dac6b5442d8ec21db496443e98bae2ef21cbc15708590e4e1a9808505ae4edc18d83b324c90bd6076976685e70a1c142913e85c73f3c7e582831fbd094e1c98229058e07043b886cf12aa254c4a6887b1112489c12982f502fe0db2149d051030a3e22146c28d21f60f6c875428d87ce667a13ac0cd01a63cda121c6e90466027c13c422b827a04aa05dc2390176024a0f1c53f0e5614da0b4c899264a4adc4ac85b302671a643f240c1801a01dc9a282210f8501a600680ef24664d143e140678dae1a14bd040658286152463c80639522238a01dc33d12760cfa01ac00d008e31ca015c76b2776366a007c6db0df2144c340871a801b090c4b8800d005625ea006c035001e003401d9435078e08ac4d3800f059e05a41a280c10ec21b741c88cd91b12254c4a682af121e489c1b387350f5a19a44914035801e003436e8035007650d41e3822b15fa03041c8802b19b22534913836b1a6a2b82006c02b001e0034545403992aa1f92015c02b2bf2270a01bcfa7206a0a2481f4035801a0a4a009c6c5097100463c89388801f25dc01589c300c6090c033806506ba03040078a0b0746004457e8cd9129a489cb6f95f914ad00461218a0b0eda004401c803b00ce1b5c542864b03f21cfc3a3833b078a0f441cb8a56801f0e8c3b6806700d20d1c007862d19b2254c444890f002619a434987ad0e6a0bcc66c8959105200d47c0932d078a078a009c00f068e00e401d88f0801f00e401d800f15b6269a007c34704ea574c4d38037209200ec8b68065001e004c0348a850b4e10ec8bd8533026645cc54f42758eda0e8c1a38669131630fc3d8947c818300344dd4063801a00ac121803b0892018c58f8a0f16020eb414986dd13d620ac1e88a5880c7003401580c1156e018c53e86db0525018e015806700ca018c034803b08924d3c006873d154e27ba060c03b0892269c0608243001a0a4c36e827513f21cf44e44275801a0a4c36e97c10b8a0eb41d1827513b622dc4ef427590561cf41e88a488183003414986db075a00ec224824314be29d44fb882b07a2290a05ec94f0cfe1e5cb1283ac801b02f4033800d10320194239835d006e00e467b828d04e902f600680c108e602f403280690b56206401b8035146a28942c3919b20da062c7cd423fa29a3dfc1259124817b4c24577400d85c6090c008800d017a0ed41dc823f1252021423787d700c6019c034879d1556240436c86fb25e20fa463542e3817a090c1dc89290d4611ba05ec2e30fda01a405e881b00ce1f9c349846f0bfe03043eb8035007613ec1dd8a370df663f438d871d0a3e0964b0944fb85c603042dd42e38022019c12187e703f217fc05e83890182019403485ab05c6) (ReplayFast.packedGroup 6 0x4b8c63047dfa94e245ca3f8c7a84cf0664cd641eb90061e340f541f38b962594a4f85cb12ca529c0f9895703d7245c970880325ce1c9c34a86f50fbe07aa0f9c5cb12ca255c133863d10064b9c39386950fbe07ca31ec5cb12ca527a133c5cb12ca4b9c4b289570b961a5413394931005099e2e58965122e35ec007c5ef001e16f20f9c6f50cfe31a49908f2d04cd003e29289650b96200c39392e70d3e16b447a88d9310e1bd43c6878325c2003c31e94a708e607cc241c5cb294e245c5f441f39426059c51141eb93c63722007c00f12ae0e24a3e863d02c2172c4b294a7122e226460b880325ce1e0c3c681eb16fe120c79689dc83d7172ca5385ef296616ec36d81eb18fa1fac41341eb8b76490436d87db0dea1bac31385bd24b64b2c3f583772bba28f4633400f92ae0e24a3e863d02c2172c4b294a7122e226460b92e125ce1bd443e81eb001e52cc62a400f8bde16ec2e594a703e6003c62b41eb96fe334c79681ea90fb17bc2de463d8bde18f42de485d84ce4b9a31ec96513b2255c1c4947d0b96274c520863d0bde16ec3ed87eb0fda217443e925b06e60dec860487d93b2172c4e98a410bde16ec4b28957071251f431e87eb0fda21741da83b7294e21f400797b325c2353c64d8c112faa315a42ec3b70b96259448b88a3144a209c62a91e7181d209e1db87db0dfa11ec2849993234a0884161806f01c2585c4b5927d09e25914bc083770ad518f62f785bb0fb608dc37f863d24825e0423d850933264694413886e8c7b07cc1c485cb0c7a217448b85ef0b7a0ed45128f8d193128962e592e083e73cb42e594a70bde1c14313823705021f6c97088030f061e34c4989e30fd60edc1da86830b7611fc512847d2f025ecc3ae81f3005214ac69b4a4192ca529c48b8b7f25c2200c973878d09063cb450c49dda5c6338a241c6f503d631049908c42801f003c24149d993a6172c4b294a713ba2762246c6a10dea12324eec5cb0c7a235429294a725c2200c97387270f061e3434a86f5310e27745098a2319ca31149718cd49447288c2398c42944711cc50ccce325c6334a509c6eb0dea1a842f785bd2402284c2398c569427284c37284730a12319c39e87209427172c246c4732b8e2834625848d18ed278e6cc8c8125c635624ecc9d30bde276423985bc93bb172c6d249d98b962594a3f85cb13b2245e376891693b32dfc9008c7a93a7172c4b288992906172c4b292e6939b28c41b587351839221e46a88870ee6045c49f95b50a71270ec35983a935711c4afa939e934b2f6c1b78bb092db1714aea491982220d1418c42118422622a241c6d90fae1dd4239848314591a0e3eb86f90db21b1a2e3c39130f64c940b489590e561f8a269c5c7179107be0f786831b21120e26995dc842f0884109891883eb1e843819893259a10d4a4381f5042e1d4c51f8483282e13dc045957e842f521c966821703ea10d43d087033126297c2b99953026205445108a7909ed25ae23d961701c24b0c27848dd8daa21ec45e8099240922ee3e99900911b02a4055801d2911217e3b6888c891f1a1438d419188e24f9201cc191136600e44ca41e38f2a16549af4039935600e44d283a9150100e61d4803903c61a1442f848f12d9217e3bb8a9911fe57ec33c86eb091e2a7453f8ab50f1e174497d41e394c625ac0f180670d0a2a944e98aad03a228ba412c7910f8900e61d480388c771a14419453b87220f2494b895f240e208c3f1872d241d123e3b58a8911b2254c47241e38ed62a249fc94b880731b4401c8a96832326e44d981e30a765dc4016803103221b9c36f89d313c6270c4ee4191aee21dd40198059005a00c43f88389091e274c4ee89c30322278c4e687972bd211243229414891f1dd43f8977119ea52844ca8389005a00c40198191148228644e18773149e2a2446d88bd00ce1a1424782632f6d0646016802f02ce2a2c42f81908a77078c3ba802d006200bc4ec86e719ea52843f88a23148e0e241638aa302ce2a2cc4241e383c62624bb88031006614ec5348525154a29cc3b786cf0c764e8cc43453b88e60e24018853b104a2a9456c453b8daa11cc1c4802d006200cca5689c311722304974887f249a09342e282af05665f04cac853b0ba663d454699c7150514ee5828a130dfe5c5a0f1d771005a00cc2ca81e3153a298c36a8a2d0c022a8cbe084710a4e52b455a88b90ba64ba42d641e38b2a15fc0188033005e078c3b786cf0c76244c46e853b0a46149455d41e3aee22adc2bf8031006600bc53984730712078c46c88ba956f15fc0168031006600bc9ef92350c1a0e240f188db10f6093415799c4955f1b54a564aad8a3a0b043914aab8dba4d0c53a8a7a95535b0c49e4aa7aac60c6a552c79726bd2a7e080980095331a141484a97805a00cca564a938e760db242fc85f0a4a2364c434a8b8e5a1cac016802f02ce0644b28885c95131494c434a878fca49fccc84a818d9633646458a80950b4bfc1108a2a807322f401c4a81806200cc3b4863a94fb0e8c1c88c86801b003465d4a79801a4d3253bc00d27c529d600691c694cf00346ab4a65801a34f252fc00d19b523fe00688fe94bb00349944a59801a517252bc00d28c9294e00698ca8a2f003428b4a4d801a2a5a525c00d19790b4e00682d2949300349a24a45801a5162521c00d29f9)) (q (ReplayFast.packedGroup 6 0x115e025845700ed315607c967c9897050c09b907a988b04e40a39006988744741f291a298830a0c1438fa4987b1b6cccc47558a962b1a3a4c7550e920cf2618c84f2d3930be3ec85e6983b1ab435e84b8982f1314b779593088530467b58183212d303e6079145040a449a607c2070416448a605d13903fe4522217c54b2aaa13d42174a5385ae294a4f6c52513d9300e04c8b38980314940074945963a06244a247b18ec20e8c1a387b12db92c7e0c081831e792c767438e9a80030a140004b1b82f605e47a8490589962412551caa321ad2c460cc8b64961f11142618904961b3dec81e817f214d2c269219626960f04f41554b05833e1e44582860525e12c160cf87910eea1fbc3f986ab0dce5f4c40786090f8a0d4c5824b01a3a62c047cf4b0587a20eea580c48b23792bf67e884c522ad281e80084c909863fc2490c2070416449211fc23f26f6281a37bc6d3044e1f3c23b86f715fa248447b895527061caca074afd8e6e1ca4af94a5d8eee297257cc595159d2bd63b994aa95df021431387a12a9d25ae3c9896a95cf0edc94e4ae18c32185456fc15901da192a56dcc0b14852246369889095b303fca6642eb827a152c2c74119827603cc1758118835f06bc0eb4ad581f211446ca8c3f0fbd2b2e35e86b509e12b26025845d1aa119062a58c312f490a5e0d682970092118c320926504ae287cb7f4ac382b6168a371c3a9233225343714abda02242440c28f589577045c0e0902e956f43dc8298179217909265b28b7b166609245eb4ab582ce28c2555c17920e52a8e86685f521392a7635687ee952f61345c24a93a17242ec2458f58952305fc0bd9020951b038403b4a8b9f6e2dea52bc4d314ae2f7a544c47b0e0613c2541c04700920ce22fdc9030bf52a0683981792235221e163852502ce59444434a7fa9c256f20f9c167072a5fa40f94a798ede4874c0f41b183620772509c5ef142529ce9ca85ba94c7062c0c4902894bf1dbc3b98cbe94af482c5e54a4faae24752523cf87209e06148794a418a961f7a125c24b0c622cd2400c3991001134621384d089a729042698bd4948317342e58bbc944b17d42f991ce8c5f059c3174a23a4f2173c2e68b9c9433059c0074a1393ae172c5cf480184521b544004a0d8b5a11c45b8429f853e4dac3634a09a40e4abc0b397bd0b5e1a9c549481b903621bcaac49f78cd21e14cdd49e38ee666ba4eec66933752766aaf92651195274e3b091f6939b02141a987c293770b1c1c58366931764b4472491381f60214038821b06120c62465c2cf06a60c6a382c1172c9907de3828237079e07dca5989bb2ff2022415648a7843a088c18d48a5914a1c82451c6d12b724e9a44bc3c9252e4824a5a487d8602075a439c6d90df61c6a42ed6f32e991fee06f96ca8fbf04f42c78a9104551ebe3c285cb0ffd140606c87af0f56225c28047278c4a1ddc3ae400f801e172ca0241cf8f162f3c3c581cf29662d4437a87fb17d61f7c393878d178664244a691e925ce1714974895510f626c43c28be90f0625742fe8ba517b2165442e88730e8a02143bb857716d22f8409797d515562cda439c59505ae1f6c51e97810a1a33c242ec59505ae1d0c35f8757070e15dc19487c48ff71e2c0e794b316a21e345e189b10fbe1e145f482d70f061dd452283b7166e2f3c37a878b0e5e2e4cbb88bd9091a17f2397c22708e2113c36a887f0e5d1cf600785cb2b6d073e3c5878517d20b5c3c1873d07120e841d2920116d22cdc1a98003134e07240e781f92f751cf63c581610ff62fac3ed8bcf0e4e1f8c4a691e925d21e343c58bc30e6626ac39e895d1726171440d8ba48ff71e2c3c28be90fbe232c5b488cb0ff60dd423947fb976a59dcc9d47df8f0a1e343c58be905ae1e0c39a8733078a1fec51d87df0eea2f0c52b837f147a2da41c4838702c22f3c2d788f511f622244318bb51007317c08b98828fbf1fec3c58beb07962d44a59920102c20e245e7873d8e4e1ccc4fb46e38fca1f8c34a872725f517f62e5800f10064b9c95b9496891b47ac8f344838dc65e82001c2cf062d00060ff956f107e02c4000800310e502de26480b684cf0f34a6441eb84320c5a007c00f12ca255c2e59494801f172c4b292e104ce07ac00785cb12ca245c6aa8f2d10b9099e133848303d6003c4b285cb091a19fca4f8c68891b120c00785cb12ca365c401448383d6003c2e58965122e4c845f542678b962594a3f41eb801e172c4b294a712ae07aa007c00f0b962594a538899122628b413387f3010a120c97386f510061e343c1872725c228b42fe8a232402229c37a86eb0d2a28b46308c67141231dc62b848d0e7a142423d898a8bfb305c1c58b6a84cf172c4b288990712305c0078a2d122e17bc13387df16fe0664a59819f3159099e4b285cb10061ccc973869f0b5a4ba448188990712305c37a878d25c2003c51694a711460664cda85fd07da0fbc0a4845109f2036c157820b320a1c8c3348267144e2862133c965294e244c6308a09141a31dc999843283e7059c43e400f83e6003c3f683890b962594451880325ce1ccc34f86eb0b5a4ba4481826692d71dd433f8f032c0e624c9c287c108ca0574034400f801e11cc0f9487d92ca22641b4873b139918f639d8368801f18f400785cb12ca529c48b8d651af24b849738d2d0dea) (ReplayFast.packedGroup 6 0x2f7c5ea98db256e255ca3e8bf299a3172c8ee44798db23c0c23c4ccb8db23a4a579c52531ea54bc47d8735264a059c1b4492b8dda24aa533c6d91e0615fc23cc5cf14ce0f24970847912c9299e5bf819924224c524c2c6fd14ce1c7224cc4990e4104ce0da83c90b9617f4433895f0b5a208c0994365a5324c520e8c3890a4a07443b5947d12a6253446c91e90a6a101c224836507924b3c4c293211a2d261667f84111a910d96c7c8cca83a334646798af31a9a1bf49908dbb0c461bb43c583651b6e019c36b868503a21c7c287807686cb14943b784110d9a29e44c2853506ca22ec46d49f58db646946a68cd128fa0f244a691e9259e27d46a54a67a0ea29d24facab30df219fc0f78a670a321c7a0e9c76b28fa0f244fa41d183a2074a750c4bf0e413a761ac807692bb4ac43f1894d25d247a44ae4639879218e2481d19912053a6e50483c91d3527d64fa8ed09d37257c2fe4e97916e2e1c5c886cb13c13a565cb843117c93a4ecc487210a3229d250cd38f28f918e62928a18879b1b2c31c42678b9e0b1c3c583cd04ce4824cb74e8f8d962cd2746d4d51f3d3a2e342978b14e93a2618d83c29d0f05c458e42fd84320bf2731ce6320913a16a70990a9d074d9412a4e818ca22aae6c78aab21ad2a0654090d69cdb39b425d4d65808a359273cc7bf09f50a6e14d92f69bc7378c8d54e6d88fa616a734c7950b3601a2733d0551f1605fc8604e658fd616f2357c6af0d8212e2544c4351511398e0c28f809cbb43fc60b91089caf194488d4ddb91f245aa319c8e30c6621524e2d061030a3e4a4d7cddb2085129e253808c8caf271432b89ae9cab0414a664d2387ce45f2328c6513256284c5d549fb8eb227ea630c6cb18c10bae22382ea92d71b644b540b7819e02da1f4c5d507d1162e1e78d22853b0f2c2c5408b81160a72729c1372b19383e0728e0e9c9f177cc1f4cb38f3a32ca622c7bf2e65277e09f8c448d07189c34142cb8dfa0b2a43ec21b10f91a363a689de83a31a340e844258e761092034c46500d1393601794369c93055c93544cf8dde133a722c76d2431390e9a091609c7f05ec6f74e3d946e5ab271dce2302e1120656583d701765e5c2408a6492571e2c495489b913650ba58bcecb1cea38a458b8e929c6f0ee4b714a9d8e862a72716d05d1c5a431a0e9c1d3077938b60bf8f909c4f1184baa4dbd8992474a146c28d1b7a4542712c6bd0d6a13ca711c7db28c5361e1428f749ab747447ce848b23750a7614e925e87c343a41f090f29a8754d4a7c97132dc611ec6da4d379ab6350c2ea85d31a6d350e6a185d71b0d387e31486270d7a1ad4ce04b1f9c3e2c7c813817d20312c7e70f8187163d387e82690f102f242ca241d0d320de05e488a41d183a2120a70ccfab1e6e05fc7df41b3803e06cc7574e17a22e3e7c0bd90d49c1f59a4ac344cb89964702503ca0725a64002700c747067d37ce06780db1fa10a7e010841c811b0a7c04640d381a603548ad4293852643d26f6c1d30c8d36666c78b1b1b32406a3e3c7c7077d37ae238802a9bd306240c38f509bcb056cac844cb89963fca6aad0d520e205fc7cf4cbd997a40546aa9094997b32f46aa817b1e8d32f665e90229bc745f41ee91169bc305742d14ddf8196034479c4ddb830a3dfa16ec2dd005137568868f97030a41a225bc4b70dca4f7c25d847d083937260bc8187216d371e09b81412105370e23d97969b7b43941ee91489b4b05fc0c08f889b3306147b14bf9871e0e841d28bf8800303340004d978eea522a406c80d0d8d1fce3ba87f298b7316c9b890e507c64522672d117233e05f486a4ce399ca338c8784d9181ce03022d4c06100ba16a26c4c2693029359607080c09a0f0d4c6b24b1d963a341a558cab11c49360e886906902f24332179cd7921c90b8e838911702f24352144c2f305c60a248a74d7bb1620f026bcd04302f242aa6b5d0631f2a05fc86542fd85fa4ff254fc99f153d0226be6923f02de2884044400182760002009c6b30025359646582cf31d53566b168d4e9aaf11fc0494ce599ca3e140bd90b299cb05f46724d5582f206147ae4d4f8d5a1af425a4d3d86ea0f02144c289226934d61678318963f060484c407580ea2c7a696c06f00d6169a58fc0710b4d29c623083fd038909ae1358a70963b4aec80c817b1e9525164a28b1d163e3d548054d27871e0ea45c14b2183322dea58bc2ed1621205e5908dd7162e205a685c221151933960c48f6099c73db40c1909899b7394473a42f385e60b8a66bc1991345335635686bf04f9334eaa883753081333612d826d0d8d3306bad80a48d571aaca9d427188b610f212ec25d04e132f60bf8f68997728842784cb387a25302654c6df2c39326e0178033005a3d12044c08909e5326623d84f099274784a7c4c8b96c60d1c5e84a4f89e610ee2778481087518c6265916e8bff06c40ee862b0eb909163188245166902d62ff8afb0169084e024821300ed28965128a4e990f05040a1917a990303540648ff498fb1ad44084a8d808a2a3263dc0c718d2011403b40a7ae06029a63bc8110bcd31ce7e896ef22ad31a66348c7301aa033c7974c739ed203247e14c6981a203640658f34939b1e5c4e64c678432087c18d4c6199b21da4a8b4c5f8276402262dc2af26e20f94a6c4c4b827e312a62bc4a52de1)))))) (q (q (q (q (ReplayFast.packedGroup 6 0xf6c8bf42bb88d2119438f41ed88d2119439140c18db63a8205cc0c100b6005c00a81ed017228dc2cd9247023e4b14124c017002a05bc40b40c183da02e454e81ed0b3202e4b2286b50d7a1ab43a1859b0f2a16ec0608cca842f067c58b40c1ac2e03020f6c5bd1e4202e610b87950afe09243ed80b90eea0ed451685bb06ee07b449283652f8107b65d8992b0e0a2f2a05cc21717620924bdc8217179615fc10b8bdf017209243ed83890a4a0aec3b581ed12ba254c4a688d923d214d4203844917424c845ec8bd7262a10442e28971171d0aee10b8bdc854b5ddc2784249842e02e415d855d054a1f5c3ba86d902e20bf44d18795124a0f1405c859b0b321dd43eb8397042e074447f8e6910e6341c334824885fb154c2ac855d0bd2268c37e859b0f2a16646b28ab31b220304734806d057a1c6c2408e78854b02e42cd85990b7a0a9400a801702ea028c08f961116390aee10b80b90b361e542cc838925e2268c0e883c107761dd436c93a11aca49f45bd8bb117422f2c5ef83c915e5085e3ca82fd0eea0aec51687db0b760ddc10b910b06e224942f4421785760bf451685bb01721e543ba86d9076e0ed43ed8217334e5f3491f8e231bb6100cbd68e69011e12e43878a70842f0aec17e87750f2a0ed451685bb06ee15fc2fe879505760bf43ba8a2d0b760ddc97883b50172584436c8217055e0e242bf86a30eb628f41c383c508f22eec5288bb488f324ac23c8bd48d470bf43ba879524260aea31cc1d107850ef629297c486ef1f6cbc0924106ee28f210bc59b0f2a085c37c88c313de581a17ec0b92c22066498d42bb8172166c2cc857f05764e4c1de82fd19ea07442fec98f12f2261c4f1899a85fb1f64be0877522161e542ae82fc8863059c4e142fd85fa019c3ec83971a0e0eea1dec2bb0fb202e43ca83972c220f0413485bd1d0d0aee05c82bb145a2c4c2cd87950b321dd43eb8397071205c421885bb077a0f2431c85cb0bfa28244af4639933606646c88d8e877b166c3ca85991aca25f47348d91077a06647ab4431857628b40b880b91626166c3ca85990eea35942dd8b85309a0ef44e38e68877b2a8c2ac85e90dfa326215dc0b90b3616641c482bb07820ae413181d100ce25f44df89731dae26a215dc0b90b3616642bf83bd05762eea1dec2bf05825c3215dc389077a2fcc21882bb057a5c32218c3d717aa51f44a988d90ed6149429a8539080e044422489d886230aec15e8076854b0f040e8c2bf058201da05cc795071202e43ec81d1054a1bec49297c12e2e4e4c1b885c50aa6442cacd877533122f745e58e9717610a960e880b90b361e541528bb117961becb8b89a317ae332c4f48b8e854b02e4be085c527261becb8b81d10b360e24152871d0e422ec433483111b3e2b5c6d1841b2b3e1464686431197ba268c74b85192b3d074605c87d90f2a07441888775124a4bc41b2c37122150c460e880b90fb21e541c486fb124a5f04b8b93931c420dc42e285532e0e566c38e872333121b742dc998331ca01b40ef831117722d1c5968baf0dee2e6a188c311179a2cc45b18dd917190c4674b8e951751074605c859b03a20c4437d8a2d131e332c2dd4311817207449c9859b0f2a15fc37d86a32e2e19a41b2863913362f34665831117190d9637d86d90e4213e497885c50d861494c6d938b130e332c5c341d18172166c2bf81d10df65f0415285c50e3a1c8427c8bb9175e263c9458a750a322e220e8c0b90b360e242bf86fb2f824e4c2e282a50e42074427c8a18854b5f042a986dd09120ef20e8d7170e3a1c8433481d11a8a2b946d48a750622146468941d1937e2ea45f28a75086214645cb413387920f2c5a040b98266074405c8365145a16ec8d285e9175e067c1528bb086cb2ebc5d883890b962ee44ae8b9b264246945da8365171102e609981d1017228b41da85bb033e46942f488b5179624ae50987cc916b46942f4819f0afe0a94c9587058a4a2e845b293830ee61c12152c5cb0f9902e609981d1116a02e20f6c38928f902e62cd859907122f4ca3e894d23d224ac5cf86fd26422f3c3c59315259e30e41e28b4b046e4a4c15280b903da1052495c9d725c24c541e58bcf144e2d2a45ac13303a20e2449585250afe2f7445a8ba10ed651f48d28953171e236429a8407082211245eb492b8b96334499091a5125666ac45b878b172524ae5f5892b172d07465dd838903a228b41da85bb234a2f7c5ea857f08f32dbc4f18baa83a32f540e88bde83a7101c22441d18a4a15fc5f9876b28fa254c4a688d925d214d4c6d8cfe8267166c1c48cf303a204cc5d886d90afe11e44c78985173504ce5d88baf16ea04cc5dc41d199e6166c0e886d903a62f2c2928f0316f6268c5ec83c90f1654bc4c28ba083a733cc0e8859b03a6299c31cc6d9133626145cf41d399e607445338a2d0b76469431c8b7283a3074c5e587d10b3616641c4857f116a27d40e848b592ba2f720e9c389116a074c5e98b9f16f251f499083c9129a256c5e741d38de6275c5e981d316f122d61c48d170b96149445a8133116e2dc245acb83116a2e5a68bd1a519a317a42de8cd099e72eec6798d17145a16ec8d28baa9a2f2f7c0cc8bd50afe4892679c38919e62f7c5ea857f0a4a2fcc3b5947d12a6236429a8cff880e2eac22491a517ce27ac5cc4cf38712) (q (ReplayFast.packedGroup 6 0x357637386e52d5915562af8554899735742654f35805e00c480e4d5d898613247f64c4b9896357409e90049e673ccc7a4817b202d3cce0c281791ebd2b568778ad52161347622884ff1a3a3c320fac62703e93cc601f803d1f65296e1d48a5a9e5f39447354ad582f63e0a0d9c1ad036508e62fb8ad483e307c411c8a3e991b0e846464f2599324672651cca317b53c569be812329c25662786c4510b1d17c62f985f121d93c2e2d091129e130664a304f03a16a413c0bf8f8686af039c1ab958a9dff05fc8264efda09242bc0bf8f809df3054cb7e4ab58df61b6c3ec8b1f128a128425796f32d46101439086912c2e33341614547858e2ad22a1c5430a8d32361c783a919193bde75598f49deb05fc8354ef380ce098cb8b4ab58a4e2ad2777c6ff28da0ae47774e9b871e3a6a2a9c3470f0a154a778c785068e0b1c1e494072ac93bbe36c849914593ace02f805d06ba2a0a568c3cb1d6647ac888478f8f1e2b422fdd1990bf53baeaf590d09dd305fc868496b8df225aa773d1930bee43ca219c44508653b7e3b095ec9db316ec3fa4ed78dfa11ec3eb8473146e09ac8d2448f8dae123a769d67f1aa93b461a399109d9b02a405597a91b1232e4010801f00de01b439186f91d975fdc3494ec98152665405542fd85fa458274fc50d0db21bf4cac92dd0e351bc636a8623044e1bc474f4ec78dfa5b8c93e86c29d87188c37888ba9d8316745244ebf875252f275ec2b3044e093a2c5c7a10b153aee4f384f92c0d12ee28a86db09753ae61d4949a9d6f0ae475ac6ff33012006400938a9d670f2c9824eb18742331a64ac117077930ee64a9871187521de114982910ee4ba4913921690035fac22746a588e220041cc86a49d574adc754c96522f10bde3bd923505ee364a753c9cd07753a7eae7844e8e5323ec992886311ea22241ca88028b6b1bcc2da41f3879207ca340c7750d0116d60b384770baa16d2384c6210e111a9639486a49b6f43d47c4817b216d1cde04287368f573e7c8cf818b20e11b0637e8d712e261b02392c72524dd1ce63b087aa88374db49d4841a8e6f28643e246e38f1a174c29386e28e630784aaf45b5871e219c2da8db6836b0e740b381b5079205a474f927f0c791a9639b87310e721a942d94635ad8618d2750c3a912b93a7620886ff0dba0ae47e487210cd213e463a4e95a2f24a44a5e4e938de614ea747c78d29ad33861c7987c8e0748f4c3e4305a44e0f1cc5c8304892b338424a463d8c7a618a24ac167092a1a642d844958fc2253497481670b6216bc353873b0929198e3818662904f1d3c3e247f38db21dd423995dd104d0d0e10a83428fab466c842854923411a963ea86a48f8f149ccab46818f8e1fca22cc6f90f421a04bc884592eb13a2e1e09472896302ac9238a672b1612c436d808709693a1e3b095ed297939e611b994c9cd34f5c4a94b1b96363d5a54fc7db153d384e7098e749c575a6c7354e218dfe0ae4bf34e01a0a243d40bc90b69bbf4cfc8724ddb803a029470b472f8e5e47e26ecc3b729bd36eebc085ba90070b1c40194b49b6f0f24b1892e697fb0d8c5fe844e9b5328641e14abd9cee38ac0c28df095234904b484a63ae121aba1f1cabd15223d9c0bc8f4287c30f8c1f04a4794c6291a620cc41233d298e5318f6f030e3d326d1c0e704ca301a05ac03d0169367e16b944e9b1f1ac435c871a8d831b04279474d8e8a1d343e143e387c645941f3914a9b0f1b64a824d5d93be312c8124d178402082c89b4caf9bbe03247e34c1d80b2101c60e4ca78436075a512ca250b0e16046574a25993e161465346898d12289468b4689944a444a343c6890d0e01da6abc45f2f0d353603d807d1e71343684e85f321ad10ee21d8d0d2f39352e35886b90e3d10ee37e84f32f3a19fc21d42398472355a021c043007a3fba6a4c67f1989347e3cb8e010f890f8e1f283e3228d34663dd87b50eb9345e88d85f122190f666ae914d07b24542689d1a107ca4582686c45d09dd341e3e487c50eee56fa67fc027007522465bd8bdf17ba2ccc4488b4c99e701c4a4c453f81de14fa533c0e914ce5ea229fc53f199a299ea0f955689eb4264887907d14ce441487e80f9088613d41154cd18a16143c9334ccb8a9618ca652d11703123e7a64cd115030e41ba620d117030e41c258bc73f2ec12c4e074954495e70b643cb872695cb1e5c27d4ad7810a553a551c76b0ed21db46524a9b9536513254ec6d31d1d29c61e4838f02e5299e83e91050a96443a528c2cf06a651cc3cb98ea944f2dd45be841116e1072e0e5806694371bb446bc6d311ad28661ad8e9c93eb29d43e043e187c2438a289c5190a2601da4f4c22f0051261688b91d90be647724adc5092f0260cc35d825b2fcd24ae2f38a5723b923ce23b88f318b1230e3478e8a916b1b7496b47058d621ae439042a58dfa142415291a48d875b8c05497a9010e13ca357d0731f42061488d46a38d5e12fcc7645fda1ae3e840bf90728b33555c3904559814214640604553879646bc61c42838aa6156414182871e6115666c38f328aa7154c0bf855905060a1c7dd45599f7a0a148504553988240dc1428fa889033ec4142903a88f31ad43568d1f0e350dde3c283c9058e65848fa41a385ae068c19e43718df65f9a1b2c15d261d068e0ae968b2d12286c0d142fda35a) (ReplayFast.packedGroup 6 0x1fbe27382590fdd137637e84dd2eee1c82319c56b0a823664b718c85095e360c31980d91cb9202e2de82590782139c3f788190bd11fbe40582e289cf06cc27383b502e1139e2de82591a7a06cc27383031bc51eb61e087ad2c3e084419c44e789ce06cc0b883b50b79139e3f782593216139cb5647ef8366021450e87ef1aba642a50ec2590782642cbff81b305a202142f3910b1ebd129e07184a6901b1c3c6df480b911a385a319cd830ad6442c31944998db6126436348099e92444a3f6c4a30b850b7e7cc8ef5219d09660cf825903660b7c13483b30fda0c0cc9047ed82e20b8a16fc259033e0b7a12cc25903650b7e0d983b302e2385a12cc3b90b7908ee7a586f92fcd06ce0d9825905be08ec3ac86bf070a59d40cf8e7b1dc6061c717457b80b2101cb5697ff1a9d0b7e12c81b30d6a523c11d81b305be28dc35687430fde32146a186b50c561c8438d84790146018422e801d197617a216fc3c3047606cc134826f033e1ad435687210e3a39ecb37940d16223b3c63e84a91e4106ce16f81b30476202c12c81b3302e0b7e2bd82de8a9f1b6437d84e731850b7e12c854f076e08ec24f854f04b20edc11d87db10121fb416f85e88fdb1fac3f68ecc9013067c0d982e28cab345c605457b8366523412c454f8b7a153c0d9819f19c9153e12c81b3291a06cc1e1823b04b21f6caca854f238a09a47c285e88a9f08ec0d983c304d2067c1718c7d2a226482273c6fb0db6299c3bc872085bf1b6c37e8779234906ce11d82590af6153c40481b31aba287476c84a10ca906ce12c823b0af6153c40494cd020a0b7cbe6978d1aba067c3ed95950bd2179c76c87f1151212844ed81b32f1e5d74b458c5a83671cfc050929b09ce4f34a23803b03660cfa404d4cd021a04143ed837b06ea1fac1db8e3b2d5a5d74ac5806d2d1620242f485e70e1632ca2ccc6fb0b3119563ed837d101915ee2de854e89cf17a427385e68a9f3d6412c87db0a9e0decbc08f688a9f08ecaa2968b334e09641ba819f051908ee70e823b033e37d473d817b1cbd13563ed988087eb1e149f043739ea641e40bf9008847708ecafc8258847708ec70e83f48477067c70e8d991c2e08ec1b982590b7a3764a5986548477387412c83730476067c70b8d990af648bc2f487db0dfa135483a87210e3a08dc2858eb31aa2153c71143738bd2067c70e8e1704b20dcc3ed8dba8af71fb42bd44d58dfa1b1c26a87209c3b3db435687431c3a3eec3f84e6bace6375c735818b1c293eee12c8f6d0e960dd449285e71f7648bc08e961900e60d8423c4fbb833e4cc47b64e1d9eda3eec70e8a5b1dc53eee12c819f1eda3eec02c84070b7e63f47b4c3751ed13db67de819f1ed90d0e1a1833c9f7b09647de837506f61f6c6dd8f68994b32948cf4091812205ba7e1d8f718d53ef60cf868a9f7759dc7a1d62f1ce9388e19c961f03f132ceb0f8e2295375264659468bacee642a12cc2590d160eec0b8880b833e127c6e4468b84b20eec54d425990161a2c37382590fea3b6425486e71f1a3d0cbf34e7d803e005400e823314b12a6e0cf81711b6d202e0b88259033e16f4672468b82e209641fac19f1b6d09ae36e86fb303203a4b23425995360efc7dd87eb146e0fd4405868b31023e34bf3825904d65e04a22879b0bd1202e54d83bf1f761fac51b83f50d161424c408f69101617a2345c5bb1f7518ce73e868b0c652a6e1df86e7146e0fd454d8171033e36627ddc3bf07ea05c40cf8e170dce28dc54dc26904c23e3452197e72de6166426a8a9a9eb3067cb3b8c409c035b349404dc99c0237247ac902a9f6f43ec82a817921813ece254944c9f531c8cabd87209f4f0ebc1ce8b589f4b007c0eb4fa3a32211448cb4f9d8e423e563918f918df21a4a0eec21d2a3207727afd381134931f603680712cbd304663e8b8089cf139c4504ad595aa30440c4817d1ebd3da62f2977b0bd10a96c7e847b25860a926dbcf691b6d3e3637d86fd0bd1300e6018b949f0f1e8c19f4c7d82ce2f424ffc79b18fa27fa7c2d343234a0292617c26d01ce30bcc0c9445199915b62b68acb02113e0e51e83869efb11449aa8f0c8c67440c8158fc720fe4fac3199108983b1fac3f68c1d0b7506ce0d981f89ef71ca4c1d4dc78dfe0c44abc4c5f9b8e317a7bac02f0066416a7b9c7950b2a51ea7b7c7950eea070c05c87c49edb59dc6f44f699ed2654484e4f6982fa06247b14f61a1d642bc0bd8f809cc73da47b08e63334e459a7b5c231283d398e73190ea9ed343ac0c390489ecf5b8cb898eb7234a03727b0d33b21d53d76bc68de89b9337240c0909c9bd30a4c6f48f5b9ee2062c8154f5982fa406a7abd07121aa06048cf4dcf8276373a799cf5b202606148494d7d9e6635f273ec5f730c2434272ed09d1cba3f1a718ce311cc205e473e4f558f2a5dbc2bc4f4b9e9630ae3598c2a9e9b1bf499b87209e971c8c36e80c12e6e09e27a4d0d102f63e6a7a1c7d7146e039c7a14f478fae039cc0a8a371ae13d169b485789e870d5cc0c485390a608aa24fd37d024601acb9a43fb893e0fea42ec0e910b90aae26482aa9dcf364c3494e238f4613ea2f8d18f0be23b9a625c7db3139307660e8e230d45277e4ef8c4a9487098413986c68aeb15d40258a429e7f1cfc3a285769e7b033c79bc4c92a1d3bfe7c28eff2165))) (q (ReplayFast.packedGroup 6 0x18ac312877d0f8a092450c81271d3230546b081c1193d02b63a587430f821f1411180ad1432049c55040ad94720f0a02ac059080e1af4056859f00aa047c00e82d305d603943098cc085d70b4c056859f00aa047c00e874300821d2c2df94e10c4e18a42ca99bf0b3a0bac6ac80e900d22864b1442eb9e3a558c35a86bd2e26029427b80e90996354c5ce42d38e8601043a580ad00aa189c3148595337e1ad43068d631c3e07a416993ed2a6a0bc45ce8b9b175263545cf42d3911a28dc2e0405585a6015470980410c36629c5894009a48a22a400440558d7a010416986270c5202b42ca99bf0b3a167c02c84070e961d0c07286131a9e3304b489713003a36447048f071c523c7477d97fb00aa112c4828e4085a702b42ce859f0e961ad4356874305a648fc6c8957885a702b435a860d0d5a1c6c056874305a64fb43078a170f7e0baa178ccfb07d2382a175cfcd04d20472169c0ad0c1e285c35a86ad1b1255e2056c0ad05a616fc57f42d3815a020c02c84070d7a0b4c17580e53192145466042eb815a0b4c3ab80411a4a001c3a585770bde1e9402c803313be185c0748b1315c61444b308d39247e3c44c5081fb0a2e28cc0af42d38e961d0c16980e524a61f12169c0ad2f1a0a56020861c838709bc43e411d8eb21894315877d1d1102b63a587430f8a3134020861d10e603a425489010b810106169880b0082180438e84e680831d2c3a187c5008205540569477023902b63a1874b0f8a2bac020c74b0e861f0440581c305a617bc35a86ad0c4e18a47358f43102e0dd430197d3123e4bfc02084e315f25cba020c8170e861d2c3e287c104461e9402c8041052a4a54690832d18f615040568dd71ce23854739848b02863df2056c0ad2d6634142298059089600ccbab8f7d03fa0bc214ac0590e961d5c00389df0af217b42608acb052a0bac6eb8e711cde39cc719848b14810bae0038059006602b4682844b0a06164446781fd180a3a9471a82eb1d452bae0e186bf0eb227441c2480b90161804790480b8d6a1ab44059771146e32e2405c2d3101621cc30181c3154f1d0c3a587c50d6a1ab435f8759070a1c8435a86ad0146039c134801525fe36a2405c80b2ee238f2405c7430e961f143e086ad247e202c07394da90170b4c40580832d46247a544c6b50d5a299ecd387209483152c68e41c38e863c843a586010f8a070ca3b9632943b349c76d8e3914823b520e1c17103860b4c50b8a1d01ce09a448083c0943b3c84301891e942f38acb4d8e4b03023852480d771146e02aa43bd477077d21ce3a586b50e861f0430f87c508ce088c38c80e933025a449338e1290171d2c35a87430f82187c38c99811625070e169817109ce18040e1433b9ca23cbc6eb81831c95070e40b87430e961f14b4786ad13a2070c19d8f2e89cf139c73a471d9e8611f63a587432e125a643e242d38c121d0c3a587c502b2182c169433b99aa23c2174c15905a71ad435695910e4103ee1cc8876813f0ba419d871d0366003437d87d9013e039c2728d71163e1b6cb79962104ca3334617847d0f3616fc16980fa813f0cec174871d0366021400686fb013e202c36d87209017346c3ec85c3163e09ac446409f86761f64174871d0366003437d80e9094e299c6b88b1f0dba507404f85090b7e17943cd8a3f15ad1c76afc81708c670994af045bf802e017408f44e581ce0d5c6b8433b801a06cc0428d1b067616f40068ce4894f03a42548d7086770ba40b88ad90fb656540d982d1010a0cecbc685e70bd216ec2b584a132c90cee0068c4085d300346db800d05d20cec253966b0b79129e174800d0366021425381710bce0434a7144a782e2550c93942e985d203fc19d88f91f1a25ec36c86db0b7d0cee0068ca485d323e400681b3010a05c47c697d7247e269c17484a709ca0ceca6144e591f2095c201832a894f086c0b8837d11f200340d9808525f2076419dc6d712f60434195408b97b62bac3358aec801b067c272808b0d6a1afc3ac81b30c6628dc25394c7001a38dc073956318ce0c6c1618329065a0ab2006c3b5146e1d2c35e86bf0eb205c440b8303001a024c14a80e129a20cec161939707ae088443944a7811613940d98633146e1ad43ac86250d5a18ac253871d0efa2a9a319c08b09ca16f43198d252ac6384a319d5631e8515be7a199a71c25129e35a86ad094e1c722a7c06100be2402272c08b036613942a783030acf39ec7178179030a397ccd38df48a9f022caef84e489cf38fc72c44e581161ad4356871d0e4230b450b9532894f285c39042ff9f363ba4836408b833e022a12cc6fb1f5107c6aeb8fa88117096404587d726a5022e0d981f10a9e38dc04584e7010a13949d986e51b320bfcc708809029e1becbbd84a72a0a1c822a7c1f10ace09642a7808a8acf06cc27380851b320c0c17f830d2ac663847b08809134a053c2a0856b0332442484e8f7120fe43742238caf01f20d0442a822a8867131421944eba18243ec0bd8f8a83e3022c2738259291a0f02045c4e704b206cc042880b076a179c27286e50bd2159c18182ff2ac615ac0f884eb01163e1a0f8d3b30f460cfc56b926d00920f5c6e18c8503e1159e0d985e70c6615bc2b38ad68c67202c0d984e504b2139c2f393b3010a269416786328fdf1c14cb244e58b761fba26ec4e509b9) (q (ReplayFast.packedGroup 6 0x18aca79812d02f61ad4356811d0e350026004882c82f71d6418e804104ee1c647898249194504b62b38127800e247c0de9330823b001c0de410f80821d64312862b036639aca79831c815b1ab43a180ad0fe2001c2de40ad8082001c006405180a20166003819e80ab5a3c1254007800e015407780590a3665145fb405980aa001c38c86ad14f61834301976d0d6a1d2c4078041015a595c02c40ad800e183430180550e321ab453d812d2eda146c077821f006a34e40938bac80b334dc7934055800e1844028c04115a5001e00380410d6a1ab402882770e35014635a86ad2af1001e003891f2b2201040398478800f001c0288cb105d50146003891f0d5a1d0c2b387f0800f0b4c028810f000d014602a800701ca1ad43a58605101e07a43ab857700a22bfc0208059080e1d649298319123e30d40d44051800e1814a84805080ab001c0728605015a5a1402a410f829a4922056c0e502a6320c134891e80ab2a24028c7570e9615dc35a880f03d21d643138629021e0144712843f1a720bc402c8407163234a2003c2d3023a001c57f8e7b1dc605f472f4007823a001c6928a16800f047418786b50c4a1ab4315891f29e65e3c38d82410eb20c740038055015a1afc313862b0606478c70d817a861f047450b4303808259ba08ec11d05a50bbe10f9510823b04744e882ebaac6577c48f411d8d6a1ab42e08a670d6a247c13480e72bf60c3c08e4295873622ba125ccd500b218947718f2b1bea092c74c40a781ce029a124cee31c5e0bbc74c40b98b2a02e210bc46d099d05ee74c84751d5902b602c844b089a3c1202ad6b32d6901060bd8055042e0bac14a82eb042e02b402a8041037a5c2412442eb80aa085c0ab80ad08ca0104174c0b90b45085e05682171cd6285cbc68edd1cea061c714421780aa0104056846501720ba46f08f4301d21d64709937f0636085a174c2e905d62af402a804101721ad49d58a5685d70ba440b943900aa010405c874b0d6a31da174c041037a02b214ad709067502b655c805500821efc23480ad02ae168c02a80410d5a3dbc05c847d0b7a0922056c0550d6a02b49d581e900820a547358abd0172387c511429580aa1ad405693ab03d211a4020874b0eae1d0c14a8faf0b36364448f42959c3e070e5118f26815b02b402a87bf0082016420386bd0d5a070c25c82951ede02e42e1847d19b50a5602a80ad02ae11a402085a2838701540ab84690e961ad435687430b7e0a52056c05500821d2c35a80ad1cd6205c05c943918ed02b602a87bf0eb2189431580ad00aa59043df80410eae1ab40e1855d1ede24c417485bd1ab10ba602a84690e961ad435687432d220a566c887208387593c0208059080e1ad435f86ad0e42070c6a78e130ade5b14b5641c38d6a070c43785e483873d1c2e1405582f61d2c3a187c500aa070c1a99254838719bc02a81c313a20cea0e1c05503862744124ce0d1ce9070e02a81550e961d0c3e082950492070a14ac4a901d25a4432542498d5a1d0c51b849f06061fc20e1d6390e961d0c3e0822300aa05543d286bf0eb2558c2df89d1023e0e14078891f01ce2b249338441143901560bd8054815b229c18d80ad063105ee020819e80ab010402c874b0eae01540bd81c31e863c4469285771c523c7473a8e410a6617cc2a48d5e8387092402a81c3157a1d2c35a874327561f043e28b0304460a541b0976d0a1e00d214ac04114ad09260e1804100b2101c35e86ad097216ea0e1c17b00aa01043a587570c4e18a40de8d250aee070cb97936683871d5c3a58d250aee3c4c02c84070d6a1af4312968309da34e4a9a8d8d1582357c699840b07a633ec0788e051c16380c6fd86411c0d05ee02a80410e961d0c40b8e13037a16f47898a372dc61f04712817b09c633ec5d04055838601547a18e131a4a0d8458980e91606310402c84070e961d0c3e087c5187a088c2bd8a370d6a09244088915140a0d6cb824249808217aa0e1c0551e86384c2bd8059080e020c35e8cc10d6a591a02ac0410e961ad43a18055037a39ac40b94390b761f043e28b0310221c6428c8223006a46941b085e2837b330c51b8c8482f737f46ff81791bf102b613781d880ab010402c84070e961ad43ab86ad0e8601542de8a370fe23074bc7872080ab1d2c3a187c10f8a015405680410eae1d640bd84e30bd215e419489fe82f71d2c3a187c12c721f1402a80ad0a82205c51b96e300b22ac4225862b142e070c02087a500661d4431284c10ada16ec00389df090e3df44d08bd7166616440de8e90815b205c51b96e30082189c314972f1596179202aca17102e2a9c43b404180b21ad42f7804100aa02b412485950b3e5c2408f801d02f6183c30993ab1c3e07a405f8def1e3a3c1c72c83e91c12112c245883a82f71d0c020874b015a0924b84859d0b3e165402a86b509ce0cec0bd860d1ac6274470f81e91f9a0fa46b282e90ba62e7a124c249015a1d2c3a187c10f8a088c0aa85bf14990926124829482f739dc72d817b1be10ba631486271c4a10fc1788b9c815b3c8435a86ad015a183438d80ad00aa183c73587bf0ace3f32169c059080e1af435684b90b8102b6056861104931d0c3a582e90f8902b614a80551cd601043a586ad0e861f043e28b030e32088c7b2851d2eda04b401a8d39015a28dc3a587430f82) (ReplayFast.packedGroup 6 0x202e0038834900f001c72447e7800e276a34bc0070d2d095e00382568efb001caa4468d800e1a323bcc0070fcd0e5e00383968ebb001c6b84759800e1de23abc0072eed1d560038a648187001c0614751800e60ba3a5c00714b11d0e00392ca8e63001cc40471d800e4baa047c007011d1c0e00397748e03001cab446c7800e5f42362c0071e751afe00397808d7b001c4b846b5800e267a356c0072de5135e00384d684ab001c12a46a5800e5542184c00706110be600382f88657001c19542fb800e0bea337c00724d5192e00396128c83001cacb463d800e484a315c0072b2918a600394ce8913001c2444107800e041a313c0072b15189600392588bc7001ca714101800e04022ebc007211d15ae003856a8b53001c885459b800e49722bec00712f515ee00386c68adf001c3ae4559b3722ea223ac2490a2a1702237c7950e6d10c67508b9c879b1b4c3688c0c878f175477b43318baa33a4770424986622f4c1248331079a18740b885dd175e1dac1e38bd116f22ef42c1852313a6254c7759112878f0cc41e6861d04922ebc3b585dd19d62de45de8523128e51dc5a58b63078e5b7c1639481112a61243649607179d0f361ab8248866309241e6835717722e0c30e81670b8a51ac47d932506610f3612485c106ae05c4693879d0c3a379c4a385c5079a1dac2378475256e255c3f094bd124a1a6c5d38b81078a10c223acee128d6059c5b9446f800e251c3ce87d928ee0efc36d86fb2c0e660455a95631e76048c0ee83d2879b2dd45a381670e050d5e1e8928505ae0f443ce93ff128e523499691fd068633cc0fc4215928e1e44a47948d07a20b5c38097cd23fa08542374249879a2f4c23a83cd06ae09242ac861c8adb2fbc2a7c54f17524adc2ea8ea88ab317142ed8bef0a9e3aac5d44475879a2f4c1e683570492170423a8559175216d45c145598ab2257c95792071a4e2e0c0b383c90c791566a2b8b8310da2faa23ac249079a0d5c23a895f255e2be42a7cbb931ea2ea223ac249079a11d41ab451f83ee2d5223ac61d15f217145d4931525c22fac1e5858b16a911be66287c8879b0d5c1e6851f0ab211bc5e88785173e3a4c5bc446f8b820d5c1e6855908de092428f8bd10f0a535c00383a90f0a153c23a86970f460f3ca59847f250a05bc2b3c1310ae9157604281cd1b2515662e08357079a147c2ac8d2712ba06d45b945598ab21d84ca080070f0a67245cd8ebf187214944a68b4525d21a5c23598910b6515667508ba68a9f2ebc7a78b4a8a3f2b3c1244511929a47a44aa9323316e144228bc08505a23e0a288d2cf12960f1439843cd8c3a17141248af90b820d5c36d81e32c0e51dc0eb8aa30a222e7c5e78bcd0de60f32288cea125124c545d244f7820a15e21abc35717e512e636d960686af0d5c124861d17aa176c2e28bf117762eac9a38ebe86af2f5430e85c504922be45dd8bab268e2392048c091299a12e2124c5c106ae0922278d8d5176d092630e84f709e22f4c27885ed098217142438bef177209244de89b9178e14942c187652332444c8e7850192821402278c5ed0b8a13c42378bd1175e2ef412499931d7e160c73444f78bda2fcc5f88bc917763afc9e7872489e30924a0d8bad25b62eda276c7610ed635fa1abc0070b8218742f686db034e469437e960706ae0a92273c0070fb6500a24bc0070dfa1acc362849689c7059c35244dd8dfe65aa267c099155d1216091937d004a121224bc4dd09e11216039841886633384198447d804e007c242447991ce199a23ad4bd129a489c8f485c51d2a460c98a8b4516e6162c5d2445d8dae1c7a229c583308604446be443f9e9e2d4a217cbc70ba62f4a212c2cf067d0fee5e781f716950f4e011803a8737073c403439597362e8c595923716b90dde00386dd12f660821b0c94718a10ceea598b52861f646c5064303a5ee0bc600380e11d050bbe9c1938b170d0baea4698a485a70f245bc4277800e1ed479d424b965e175c59542498f0a1e345e241e9800e57a20eec747104d075e1d49822838710440264109800e1eec08441bd800e57a43dd8d1e835307740eb417b87163bc2096c34518bd049e1608558823b0e2c1bb410f8dba27ea043c08707f502b624b8d5681171cd421240599f5e2b6a02ac395110d01463a2851e8083111c21740079e42001c02e805100b65cf4020800680a3001c028805500b1010666e80410a9e012c02480470c4e3c6472389f10eaa3c0202cc0410a9e012c02480470e961d5c31286271f5e16a469c8acd15822b14563866b2d7e2bda02ac007002a0154b518051000e0104006923f067501560288041000e153c030800d00aa5abc087930280ab01042a7804b008e18943138cdd2c722b040458db880a30104003854f00960124023874b0eae189c0288faf00aa183469c8b0a80ab001c02887570e963ebc02e80610082169c30e40518082001c030860308f1001e0288059000e5aa40d4812d024e0164056800700822ae408e805502f506a60288059000e5aa4020805100b20bbc0968127015a001c020817bacae05ec5ed412d824e0144056800700821ad435e871912861174276874b0eae15cc35a880f038607a2093c059015a001c020874b0eae1684b57845b2ac615f202cc059024e04b4735417b9e4e39ec2f98f18824f001c05681270c4a)))) (q (q (ReplayFast.packedGroup 6 0x19bc3918c2b338a1a443dc87bf14ea20b457283d705ae10240f494a312520e1409383c288130b5c3cb808506a60e4c416833e87d3528c41a43bdaed2250c1b4d76907d2174c5ce43639ade35a46818ca10dda1e2c3688dd2863f1b742cd430f8dae1a1c38d42f7973e2ef45ff8bce82cb0594be042ef8da21b2c68742c99c4209ae363936b267107ce350880482cb1714a19400b83e611d42db8b8d03e611d43eb85b70016059436c824d2ba605c45d78bbd04d62f442c184530f3a251c56a8d7d11b62d2c3f5873110f633d42278b3084d7574c5de877512d61e4400888ff0f822f3c5cf8bcd0cd22ffc3b786cd082218d20f9c4750fae16dc00581650db20934ae9817103e62dc45c48b8b02ce09ac4048b9484d7574c5c587d70db209343ba896b0f2200443e0882504ee2e4cab68b87084e3cca0f9c4750fae16dc00581650db209340b8826b02ce07ccae98bad128e1f1c5a388fb264a3382135d5d316ea2ddc1358b8108a62354974924d33220b22135c7750f225f0447f852f16f9093637d826b197107cec38985511ee23ec394887b10c64c94c3a81f319ea251c59f41f3928e2c8a0b2c357001711d4005816517aa2de45d787d103e633d45b18773058e14c41e48bd112d62f3c311878b049a22544448937127e148c1a28f73177909362398cf516c61b643eb89bb2dbe08945a58e210dfe0ae4a3684a71de60c7c13c41f3975e2de459881f307762d8c239853117a107ce1e485b7171a1b5404c822907322ebc36c80850fe251dc5e88565173e1434cac861d1b12176c7cd8583177905962db824d02ca33d40f982f702ce0c3c1778b5b0e5251aa187c16719ea615447a88fb256e2224431932512ca0f241c7987110060da459f873532b631645ae42f783e614945ac82f711ea0c3a17bc773022e23644448af5080e289c17b8449068e2e020f9cb75171228dc5af847103e505960b886d902c60d8c0b28b7116520bbc0b3946b0792226a0b2c6d902c60d8c3eb816530aa23ec95b932512ca10240b3809909c652a43758111077910264a5918282cb1b640b183630a4a059420488f7061f0c3cc7a82c98b8a0b22204c6d9010a1fc459387d7117a21ec267844f080e289c5a098e30dfe0c341dec8171b310d8e5ba8b89146e059c23888670b6105965938b59246e2df40b285c50baa0b2630e850d16e505963b9811707560264292938b11ee23d447d88bd10f6222443184cf0592101c0b2424d970a2a5c5dd8b99303e28745dd8a971732607c47d932510c623dc43d98d91709058e1c4944317f1002e23a87a10b6e162c0058b8d0b6e2834b0186d916c62cc491b8bcd246a1dec49a8aa517a23b34126400b88ea1e842c596030db216dc292800b16b60bbc0b18b950f0a0f1c8cc8b871282277453d42ef8b8a175430e850d170d058eb018b5b141a2ca436c816305de16b453d8a9908d619a45c887e710f22d0a0b1c96b17261e2c36c92b712ca245c1b1886f078a058c5a141b9926a52ca0b1d2850e3a100ca59400b8f4216dc5069603142e02640058163022e0eaca548161037217142ea861d13b614345d3824d868e25c20dcc0990756045ca5481610ee648dc292924d11ee23d447d88bd10f6222443184cf0592101c0b2880129662d3a0b2d8e305ee06dc1f3824c82c72dac1e38b5d0a1a656437e861d1e8e176c7cd858316c1002e50b85ef0f4a11cc4b583890072288c00585c50ba6175430e850d072a078c5ce400b8132045ca54816502c648dc3b987a508e214949268491077a23dc47a88fb08a222f4991888910c6133c32b81b90592101c204800b028e0364224881d11a623bc5f0883f0a06163c40086ed01621342511c4710fa22da43788b3f0dfe288c2e285d50c3a14345ae4a2388e21494926849111ee13e445e848f103e2d9a50bc525164a045c3b9894b249a23d446c888915ea272c2038b3508920bdc1a38b38929717142ea861d0a1a2caa2c5c4750b6e2e245d784750b6e2834b0186d90fae2d7c5968099075628dc50b8bb7068e30845a3871d0dfe205c7c48fa11f021fac30196891296363c49a858b0615285e4b58a1714462ed251bc5c50baa18742868b9a94474f9c9c547a18b6e1e8249ad2a92f9a5fda3d0ca0d2c062f545dd8b9916de2cf43e98471022e0e8404c923729522f9c0b0877b05d61bc45f687a1126928763948cf516dd285e290886e941b0edc4fd497f876a5f5c4bf48c7822e231a4ffc3a1074a2fea4fdd7d70dce08c4a7296c513e627c603682191a1125fe91a897f2989276ebc694e52f51274e7ae8dc8933f059c5ba497ba552280a4b8c94b1ec120262c1880892b72aa4999494b9b3227446db494387d22e7a48fca330f9124562ea8ba89227059c5c14007800e39f2253c007094d2406003957e89cb001c272480d800e203226ac00709a92176003885c8933001c24c4599800e1662152c007054909ae003826a813f001c04f48e7800e312a2aac0070aa922d60038a42915f001c77c46c1800e1b02454c007153d12c600384b0914f001c6c3488d800e3462443c00712b514fe003853e90fb001c6664877800e22d2351c0070d4521ce0038ad690df001c80f486d800e610241ac0071c7520b60039714904f001cc0c408d800e023240bc007318520460038cd284bb001c12e4297800e0a5a407c0071225) (q (ReplayFast.packedGroup 6 0x9c66241bd8f2e069c0e2860f28ee22bc302881b024e006402186850a2a12e436d977101d6660461580c10dfe49dcb9889292da215cc0128027255209e41de95f71a920f0c0de88f11e05071600c80430d1e1a1428a86db1cd9049e00c80430d1e1a1428a86db2ee25f0409381e70c0a39b2093c6fb00321e5c02186851ac625da043c0870123017402d819a810f490402e80490036011c00c879700861a1428a86db010e071419f89772e6216543dc82d7059e4df430086a325e20ef45554087808a006428a8c692482005c00d80470f2e010c34286db090e069c2f787a50f7e1eec1a9861d0e625cc404889df08a615046be8f7d19790066093924100ba016c02580150032011c043879700861a3c34886850a2a12e4bb881a7180e38841aa861f28ee071430e84a12006114c2ee85790cea0f5c1e28f6b101a3abc1c489bf1362271c33689a888a71eec00b801b0a5a0cac1fec3ad0bd90d5609392410092005c00d8047010e1e5c02186850a2a12e4bb881a70afe1654b9483972c562a0c19f83c5058a0b5c167985d12fa26fc551839d04921804a3a92f111c20ef44c389b1131e1e3c4c942498a2a1b6cc098b1f0eb26602093c0432ee214540438691024a079c2ca806b01ce660437d86ff0972049a0f3c2490c3d0496bb88a35145e0922043c79700861a3c34886850a2a12e4bb881a701ca04940439981234a1bec06e81e7145e014403b8a330e6e22bc0a687c51a3e1d7c662802726de5cc449883bd0bda4fa45dc8a07189e34a47478d2e83d301347d685331ff1079e09280873302010c34285150036079c30797313025079e0258017002a006400d80470a2a04940438c2b01ca010c342977128ee071480187bb03ce18147579799077e14b40f441e78086017409280873302039428a88c33025049607281a71d6e175a043c79700861a3c348808714560174ac8408780861c3c07287970d1e1a4428a84b92ee2069c3a380850f721eec0f38125038a01dc16184e5029a21f4443803b010e5f5cbe68d271a022ee45ba858b175d071602380491a3d010e28a86db329e363c02184bb096a0d54030801b083a114c3bb81c486ab14546c7804309765dc4ca783fd139a079c3cb80e70db61c6c37f86bb080a1eb43a387b705865d7cc8e96a106a91edeca785151b1e010c25d80e707fa0afc51792530f9118ce07386328f5b1f0476087c288a7017402f80611b450ff6ca785151b1e010c25d86db096a187c2cf859d07fa017c00d962b1b46019a1fed94f0a2a010c30f859f0b3a07446c784bb0db612d40738a2f04325e840bac41d0042588204bcc9d196a2784655404380861f2404b805d02b2002a04bc043329e145444a82c1012e1e5433c87450336333c0054097b29e010c28a88950582664c20285ed012d010e30786010b3a167c2ca8515329e664c20284b92ee205d40738043077a26fc0e88a491906491c229801f003a5fec3cb82d70075010e30786010b2a010c2df83bd247e2a020bac59f02ea27349be4175b326145420285952ee21b6c38d86ff077a183c300859d0b3e653c1fe8aab28725b9491f81d102ea1eb21fec3bd148d05d62ce859f0b2a653c36d871b0dfe2224bb881a70f6e087c3de866f183e12fc44d8021004a0ff42b789cd07860b5c0ba89449137071420e89cd194e008c2968af2912b653c36d871b0dfe2224bb8824891134fc49d648798a1a177c30d487580161862437c86f161203aca7b486fa4d2182c542871a90cf040453f4835a52a20b2412c3b7253a2832355c7950d8a4c7a23ac6050c0211d204ec2c1013a14743559646849f1b4c9dc97c9049d207676f83a69013011c9a54805906a1e443ca85e69007142425c4801939a4edca3b868f2b411f1e0ab821111951e8600695d48eff058460047358016187a357c79708921c9c9af83fd3079185e00586168d43172c74d45fb8a4a172c2fd4657a7da16dc28a99810ef625dcc0987230df25cc423180210d2601b492346398db21f5c9f6929d0b6e66043bd875912ed18d6012877e83cb0a140f2887500f116b63c68d9d0ba6149c988458b873a059c85944d1846627a2138c2710f3a002c30092f084e309c400542a798560a9a138c27105ae1f6c02180751a5a183430087dd0b82206c1de911b0b1616b426891a10462061c1c2970920e516b603a8d2d0b1e0b0c13483b329c21aba2c7c7232e52390a2c5c7db0c021bfca59998109ca298a268c60d0c020b0c61583852e125d745234271808605c43ee85c10c02349c2c581570c7e169c26882cb03da4cf4138458b9c622a0440d83bc8acb180400544f38dfa13ca297c29117cd134630697c70b4e12fc23495fa894f1b243b086692bdd10ce2e98b60885728146cf40a78ed6519c21540438016167c021867f139a165455986010866581c39181ef0b3a2a3499b8437004a048437c95fb0dba029c3ee83c31bd11246104912c88671834204c51d0a36247a138c3bd234107e637e8a4e80871e5c00586012f82167c2ce85950c1a1e9401c81a70fba19bc2e084870db6206c6e38271077a049c0e892f708a60b5c0218685091e1c9c4e686bb294618e41c240438fba07442298043081218e49c383a92fae44ac7ed9193209e43cc8c580cf027e10cc0fd81fd03f244ea229c171078223c485a904f02f243ca093c1a70f2e) (ReplayFast.packedGroup 6 0x417c00d8a2f155a4ff2026c043009a02fe0b280bf2f82171400880191d2e5ee453e40bfaf821bec3c8935f0c0e123a026c0191732010c01c804d074622dc3f4836912aa254c54c8a6b11b22f9ca5b82e71395013602183a3007222dc3f4836912a62a6446c876b0f9e2f9c5e486210822150ca1540438ed600e400c80430f22249400883c52f7201345c58abf195a34c466f86d108da23fc16394811b0a0a546328e9d183501360268c89192e32441c886d10fd225344a38305186d01361e283a3128e01343f4895512a6253445e922716f21b44291876b0f9e0b1ca4095b1309228041b08bf518da23fc36e8ebb169d01365378cc9189223fc177948080871dac3e780390032069c6c599751a2a32d436883a30fc225544a98a6b11b2010c6d79849058a1abc6d584110a7a52da021cd150da22ba465a86f90f2629745478daa8073165401c87c9009a0564021809dab221c8a026c59500721e5433c8745199e1cd4021c5950f2a00e433c8745199e102201cc03900322e3401c801903c61a3c21080c10cfe1e542ca81a7008601343ba86d9145a3dcc00586c51272494cb43860532b2037c09287cb0ad22e245c385d503d1013601c8019172e00642e08595038a010c01c8ea1170d010e00c95d3173200e600c81e30d1e1084060867f2ba616540d380390eea1b645168f73001624e492996870c0a656406f81250f9615a40218bbb1756070c5f340438032078c33f868f0842049c01c8473145a03042ca800b032a1dd436c96870d223dcc0ac84df127230accac81a70c0a1c8437f9477024a14843ad87cb0652010c2b4925301be0e24026838702650136238816102e216cc50688fb10c6063c1ca8099009a2cd42088b2c8087010c50681cf2a5e0e52021c1711526010c3c5952f00a32e6c5b998711689010e0b38b7e8073030433f868f0d22078c3ca85950032069c2e081c50072010c04e861f017e1c5438780eb1cf256442bd8051029a3d1205fc5c10d1e1084348867f185602fc0728b0082bf2a8c3f040bf8f2a01dc39b9253029a0f0c7aa86dd0872008401380a51b95027600c85c1008616540e280c10d1e1a440f18795034e147438c87130e1a1cdc41383c30462166c13c847d03b5010e060868f0f2a16541df83c1010a11bc36e87c500d6147416083010c3e30ac9248278807300642e08595038a078c347842101821e9433f80390d221e542a085ef013a010c0af861f017e07740758a2b127256440288747029a15e467f843883bb30ac0ee80e525f223c48c398d723210776615868f0d221e9403b873724a6029409a814d141e4be413a95c111e2303c79891971f465d5a0afc09d008605c400c85c106aa147430580a519c5010e0b880190b820d540d380430a3a1c4c386860b104e338a049c8f11a01010e2ca81c50cfe1a3c01084390182187c04981590085024e347869114ea137cac880df0e0a30ac049409d803217040f1868f08420304348859502be187c0ee809d029a137c58041dd81821654beb81c50d1e19fc3ca8a3f05e2085a04ec0c1003217042ca815f0c3e06541aa85c5038a049c0f1868f084219fc3ca8021087215e445085210eb601449c5837f148a027447d8a0b02c2218c52d818f230e122c8c8415fafae00642e08595038a0304347867f0f2a069c28e87130e1a1cdc0af8021047a023c21c838507061d6c0ee83290af10d562ca81c50d1e1a4433f89f90c32292c3e5415f8b2a00642e081c501821a3c33f8795147e0bc410b80190b82057a10bc59501821a3c34887950c3e085c0758a2b1cf25372178d2a902de10e427b421798565f3a0afc217018216540e2868f0d2219fc28e8a4d0c1604bc519815e842f1a3c34887950b2a27e430c8a4b0ae90716286995e824f00640f1868f084219fc33495d3034e049c2e285db038a18145169351042e36cc6d587fd1add085e3348baf05e2085c69f87fd1a890bc66d687fd1b4d085e5e686cd0f16188c379846d0cd21dbc9998411121631d48f488df257a245c49e8653044a0f1426281e11fce534c977871505e1071606085950e6a049c2ed85c501821a3c33f866903c6574c3ca85950032069c27c851d0c061cdc5169351038a0d547aa842326d22404112821706c636bc6d98dab1a8e1bbc368870886c70d8c69f895b1a810d8e23686f3099a2314464928f11a224f46d342179ad235bc695878b042d0d562108d51327235b4551836282bf3d540af980f087107160938603145a03043488a4d0b2a1a3c3ca851d0e6e171400c81e3084219fcae9929502961d7cc9c83631ad9049e060868f0d22165400c81270eea3cfc43a8a4b19e1049e00c81e30d1e108406086910cfe1e542ca81a70f8a2b840928529024e2b7c51580510b82037ccac8439175e2e7c02684111799049e060859510e904963ca85950ade0c942bb40c18cd2078c2ca8019101217144c0898f133622044d440878db611ec37e91a50d5a21f4b104043829a5dbc4984019824e021c00c879700861a3c34886850a2a12e436d9771034e030409281e700d616543dc87bf072e0a944bb882d0c02371c1de84fb037b2aaca1c8a468183049c04380190f2e010c34786910d0a145425c81a7038a1814307881b28ee22bc0de8077146601440a68d1f03ba15dc1de80c100765f342fe40c18a2a660406086ff2e62))) (q (ReplayFast.packedGroup 6 0x4c545ec8f2d129e2d340f0822705661bd41e5828a82ef041c5bd87f9145a16ec0a2c5e908f61a5c3f94107934a041c1af8145030e05dc7454187934a041c5ee835f16661fe446b88910dda19f45ec4177934a2ccc0838bdd0da60e645eb92650ed2557c4a783c51aee2f620a2c9a5020e2f7459981452c46253c50d8bd8828b2d9408389a516662f74369806717ae094cad14139833e027a083c9a506be1fe432c87d716660e641148bb1020e2a2c5e5836b138622645d092b7319e206a083cbb112d62f64376835f08e60eec0cf86d90fae2ccc3e88b8f0132041c2368ba10dfa3bb440b813917ae64d461941398892019c20c830d02ee3662083c6d50c460e6411486f10d5220dc5a6887f117e1bfcc14881f055e5c5c5eb4081810a1e443ec83ad2f820d4c16789cd28ee1a3c08385a9067e1f1c2d140658da237aa018d701017248b2004c3072c450016002808121c9001600490ab00ca45740028ec522be5c244d781872f1a18ac8b0915b1fa213242fa8f4d17410026032915d027206540028ec502c205140be8ddf1af218aca70914d2d9e0c4c18689d10ef20074892914900de11042308469014a491c018820722aa458c24382410011051676280d901a2032c8ad8f7f1fa205148af418982ae5c3c07e922f24e2155c4394145895209d208cd6a3047a0074b69406580ca15fc0ca800522be07747bf8ddf023206248a6800d2ede05120eed15f00ca15fc0028ec5030e42ac6bc817d2ac64534840800d03d2456c11c85410a96455c0ee8103295d07a6b51823d003a119cb7b87c883bb3b14ab190810c563f4403280050bee114411c8a8b0a82152c2f385e522ae1e44260870709c21ad441d88b5090e3b220c3d15f000a533456c810d2086061c8a6800d028b39944024065832a458403285410a924204b87904305e626bc0c38d21229a14dc1464065800a45842f98bbf0afe3b140a2908100ca1aac4d24065a2be0654002904305e626bcbc6806522b505168af8195000a0514ab18fd120860bcc4d78187020a5e34c2e914d22b60dd48a885f3028e13242288c7911d2301447e950d0bb1060617485aa82333dfc87289af1bbe0624b7a914c81a702e46f040b78f2a1f148f78948816702e42d54081800a067a020c0fd2b0d00168af8005210201048ae860f2ac643941798e55135d01060029081008e15fc005861122b6114430291610bde3b1402080e50c560c4c7e88df309923954855807d107602cc243883f2e4a02ac00e9587208631340178143229206048a6826f124220c2020c0052102011c2bf800b029a563c0029081008e15fc0058f7f0c22034c302916122b617bc7e884c92e3245842648451108a234c2814005800a457c020915b0c0618348b0915d0a92002c404899280830204020800522be16fc005408181023f44020800521ca457c76286012e12055c8b090ab0992548c2a0854d22ae5b3c1cb845b0c7e0094b7c40819d8a18ac0228041000a457c6ef97090015010600290e5135e410c00290e5008245740bc90ab000a457c3009161010215348ab845b009615048728ec5030e45340b8837b04e202dcb56826f07664a9c5b68117177102de25992a90c510206002915f0c02458487285ef1d8a238c42a8859108222740c3914d0c563f4426480b70bb20f2ca1c91508083410c00290e501b2457c762857f08a218ac0058fd1009607a2002c5ef042e456c00290ab01f2457c302860f22c245742a484512cf608ac42a88410082410ccd1817f1efe5cb425780812e4231ca020d15f0c1e457430291610a92001485580f90456215442085ef042e456c0a985bf02323dfc069804101be3cdc7e8404188a204f401f85490456213cac181fb10aa22cc3ef85050916455422b92bf22ae458c2618671008104668af860f22ba001485580f90c0a45842a4821722b6561c00e822b10aa22ccb9284872f263d9c7e8403380420ffc6604005a2be5a34821800522aa085c8ad85ef0c0a183c8b0915d0a9211440198fd11be62414471915710aa5c8445984872f2500ce8b0968d2086456c76280df0c565854bb18f7f0e1613040698033090e601cbaa403388a2152407981372aa613fa002c4072d1a0014cd1860f22bd0016b469043026e085c8ad82c10bde3b1416280050c563dfc069915f0c0a183c8b081dd22b9001610b915b2d1a410c09b82c50582112c019803f0bde37cc27f980b119e23340fd884b1156394c20b841305c206fc00291252afa0462162c4c12ec63f4426491610c0a457a08ccf7f02324922160c487091663247bf429589b24fda0a2cec52ac618ac4d7413f911a5c2a09ccec5028e051409c813f22ba4524840904301fa5c3c1978325132e155c2b74275a9f24dac36394ca847b5a8c6428fb3000f1b7400341198232456c10bc61122bd04660398071029a42040ad915d02a6410c0ac813501ca3f446f98451023207a68ab8afd199504668ae90430232668c8af84af2a7904662288df3229242040f19125023230c442341199ca60464170914d249e09bc7d241e381e60d04176884c83bb15246ee41c383863f5c8ba84c522e1070e0e18fd309863f520e1c4c90c6105962f48984824f1b6438e40bf878a1dfa026c6ff149a0c4439040438086013405f8b6e824b1474b2340c180ce1a1422487770032069c9af983d0d5e) (q (ReplayFast.packedGroup 6 0x2d1c0fb8bb4894311ec3f34217842e17a2219c43316c51266a70967f0015125e2e5805488bb1a1422e436186c201cc192408d8db2229c046872088fb17445b9446f8f3604e497841c58db2656453d822127be07141dc9652871f0e841c78b5888d30f245c044539852426a21acbab17aa2eec5b78f7b170910960cf8b2102e22a5c84d441786be0f5cc2b90be882b17140fa8a568827067c0c290fa80070c9c0014409809236d2201c07705a90ffe2e28a570f4615d20d6c2d70c7a0cfc0d6805e85ab1e8c439425180ee1c9a0dfc14d2721038e0d9819925bd0236071808c823b1d8c3c283c907160b1c1a3817b023a35d4128940707fe051c44f8941037e0faccdd80d70ce655ca030c79b00c20b521ffc2c707920e2c578896887a346ac1ed917c8773176c0fa4395872a2e1a1d5c15105dd0e8e1f494b2842f1afc2848087042e004a085c1b325e1005600a810a83d300540f44383802a21ba1bfc0150ac90dd600a8874820f0054083436b802a185a026c01500990da600a84d0861f00541874271802a09c2005c01500150d8e00a851686c3005439b4355802a2b7a1a0c0150d0d0cbe00a8cd0864b00544fa4311802a2862182c0150a250bce00a831083a300540e842f1802a5fd2087c015021d0bbe00a89ee80d3005403442e9802a3542153c01514ed0a9600a87548547005447f428b802a1d2a13ac01514a5099e00a8a4c84a70054524424f802a137a124c015257d048600a8a44812300541bf4077802a28fa030c0151479017e00a840280bb0054519405b802a28a2025c0151271012600a8a20808b005450f4029802a00a201bc01500ed006e04382a4802f274c62040158122005c00a816f006e01240228a61049e012c00d805d00b6017c030970d12e6073c7a7898e806f006c3ee8121006e0922090c1210493093c025801b00ba016c02f80612e1a26c44be89b70dda0e741248973054e10548e6896e8493676c4c74121849e012c00d805d00b6005c02f806104a604844a28a912d22301c00c82a7130e0154b8689b112fa25e47d3826712e5012e02595d500361f741458893013e094c1df8f0900a9012eaea91190096005c00a85dd0bbe05bc14589b11326261c4be899b084e059c864403784a60efa00dc9bf006e006c12485b712fa266c4c7898102ce1494c0d987111ee23ec4b9887b10c64c94153987512dd092600b8037002a05b402d805d033625f44cd8cd702ce427200dc017006e00540b6805b00ba066c00d897d1336335c0b3909880371f5c00d806127be16fc20e8b1d04925a42023c6fb0af500deb01804731e609d402280490546017400b812112f225bc4c78973022e0acc01b404780ba005c090805b03360054023847329420dd49238d98808f017400b81210db20124023805f06ba0b5c19f873f05d20dd43f842e980b601740cd8d9900ba016c02f8061180e3dac173c3b707090b762e582c5920617e2160d1db1b42472a156cd1322350a9e11682b90dfe4d820fec6cd03f90a2e3ce83d1051509d602d805f1cf209d41614227844e3b0a14ec6ff054d0a2e16b8a3a84eb012402286ff0559094e02480470f2e0d4c212424f8096012437c950a847b17249c1410b82160b740b6423989963ff210bc65f092d07f6292847127e507a6302856483c312bc70741dd81be03ac28786fd00da01bc7d484351149065e02a8b3d16de2f9c0e083ab246e045c5cc819717da07745f88473033e0eec614814517aa5fbc5d5865113c640a486d857f2c6657043e441dd8ee2161c48892ab0e76639a0cbcb6f167a2f9c91b8b9900aa25ac5f881b30b0e5fbc5d589e317a9061e37c8638830b066402a40bb8d5a02ea083c7d70db21d2a02ac0d317be0154be089a480ab067c02a8b3301a62f7c3ec89a3013e1e4447f8bd7030a11cc5ee81072f72251c5bd8b4d10562d94042883514a106160698bdf0df6641c0698bdf033e027c02a835f07820eec4b58947010101564d2805517962efc0698bdf134623fc5eb97c10b8a1b743ec85e5030a2f741d48769271a2e3c0438803054906160698bdf2f8217141d683c508e6528467a838916f6151c5b2405581a62f7c3c88bcb020e2f743ba94a119ea2dec5b280551761041e0698bdf17965f042a09765134623fc5eb85c507521b2c4f08bb081a7268c06989a5020e2f745e583a9036a3a843718b7b17422efc3ed8231021e1afc9908b8f17b22ec43c586ed131601940bbc3c52821041e239896b29420ee45ec8b7b16ca1e2c3768a8b112d034e4d28185020e2dec23983b5145a05dc3ed87f901a62d3411b81270dfe061c5d88b6516662f5c0e09237171e5fbc24c992b270e44ca069c473076a2d945d881170eea1f6c59982b30f2e417c26a80d317ae077c0e09237205a40c45c786bd3255034e3cb84730db21a149af864501a64e120c3c449015a123a0c2c18517ae2ccc5ee8bb12976255445e8177030e2e3c3218bca830f2ccc1d897ef030d06165998bdd176252ec4aa81850dfe041c5bd8237076205dc3ed86d70d0a1124033857b080e06dc05688dd1a962e3c35e8187974225745e5418597ba2d3459987a5134226745d894bb12a623644aa88830ed61bd411383b105660a7483383cb162a093c1458197030a0344399878d03fa628a0bbcb330b8a2ec40bb8bdd297625544a6888323d2) (ReplayFast.packedGroup 6 0x459c0c485630ac2463416a80690f72468c1f3914d075603bc1098665043244f467b864f16d101a60a8804121ea01a4103423580aa037611a9051052e010406e861d0aae15840df8ee51bd218ac16a84ef16ba045c5cd423581ba0a5c020861d0ac63b941cb40dd80820a5c1ba860d233d035e06b80d1019603748a68f891fba141c12d41bfaac6010400b8235037e010414b91a1232a18742618561231908d60df84c100820a5c8d083752ff608d40129195086e130c8c64235aac6010400b41bfaac6010487a8297234201542fa80172329037677280d701a2032c8a68f891fba5c4c06e849b09560952020c041037e465414b91a107463f74264823487474144772862b07460f866d290b6846b0e348cd9051028606fc8ca8451029a066cac880df01ca00147ee8f8907c2461414380b5041607fc11a916687c300141948335227a195414280b48747585490093ae837f06fc308919e871b067c307919e86cf1ef43be429786ce0a5cb4681052e7e53343d54367852e558c82890b71eae369407289d48687116c2d1420787ce0012100d167040e08048964297aac60a5a166c20722cd0a5e6e48e551bd109e6ab18dc884db18443d5425ba9963b9412d826d09ae0ae406e42439dca036406b80cb232a45347ee97132dc61ba424d825b09ae095406e423b8bea467cbc691948403459c77282010416083c89e914d2346551c14b4235865a44f210ec447089a46341fc91888167085c309815b0165085e23286131585077622f84a52dd65d020ddc7930f3e169a0d0c61118fd065e96385a283271194aa6418d826e00bc01f84471529026e41e809a8303002c30f40bd82b618240c04081810a02f4040407f8d9e1d8c1c683c904521bb433592cf19ce5b6c952895f07ee242c90393dd0c6e50bc1b38443037601fc166990e82eb184400540a1997e4f7c66340979b8a4f7c6e6407b99f24f7c67e402996de070459e4015802a05c454b81dd005206841df80970a2a0a7c03d900e8053005454b81dd005218e437e8434805318b40ee8015152e02840d9819f0fae05c46148029213502860b88019012e1f5c23983bb042e3b5c7778651082e109204bc1a10b7a0efc85940299036194200ac1dd0c5a005401480190a2a025c2db863912ee195cbd181753025025e0ee80150052145405083c3053e414403dcbbb022e2dba014c01503ba18b401485bd046a0632014c015177618b40cb40158fb6077431682310d7e025c15f807b0ca217a40cf818d076e5284a7297d709fa291c792943f2552020cbc681db09ca00a400a86f9020a478c34493cd1f0e16820c6c19f0bd219441a1407b83ba09045dd862d14be121c4128515053e02845f98b6f0d961f844ab886112a623642f78525022e4fec29c840f0afe079c0ca8193031a01ec52a906881430ea4758409783ba18b404b80190a2a0284391823b043a09bcbeb81da8143025c412862d03ba00643c085150fb608c435f86db04f2090c05087230e0a0e8c0f485ed198224a42f143a383ba14543918669003218b41d1807103360dac2bf8b6f17e62fc436587b08747660437c85150e460064b2983a3301218721d1c51500323e54cc040978fb6077411886bf0ca217a40cf8097254e0d0e2de8c292229025e0cf87db03ba08c435f85e90ca218b404b81db00465f5c942812304de06f204bc19f0fb6077411886bf0bd21944b52821b012e0edc1f040978bd219442de8c99012d0a7ea70967f03cd025e5dd906f3286502c3658096805752cc9008161071200aa0fec701263907765dd81b9973210442928b6f03722bd454b986911a906e60dc8b9908e214945b7823108221b3457a93fb11b62fcc1db86e73039071629298ba83732dbc5cc8bbb246e2cf2054c6190c3615fc27c81fc8147580c00fc1b90686028cafc8343003e20940548b8909725fc40dc8baf165a2ff42688b4703ee1332054d3ed0b6e18e432b85150ef608d437f84b311d5007e0dc8343003e028e0718bb0803f20940dc834309722ebc0e280a9003e07a49ef996903ba2e2431c86570a2a25dcbd19813053e028a0eecb47165a1bd439740a98dfe049ca59863912f5007e0dc91dd0f463c541a181b9038a0b5c41286d90fae16dc0ee86f90746002c3068593096a665cc0a80ab01521fac391806d0042007c76544b58f4606f452381a30fd6155c2f143a38fae1b640dc8825068607143d18f150b6e077437c86110c1e12cc39183a3033601cc097992287472e243d1882503720d0c25c8baf00de01b4ae586930ef632a4c9b92850a420f149c592b712ca245c5da41dd902e12d45558a4712f6239a0e2c7a305ae209436c87d732b2071437e850d0bb6206c361849907463a7c38181dd2d1647c400581bd0ac20cf21d1c7d7240252cc3f586a5011106e61a184b90db22ebc3eb85c50b9617545d88bb728b62d7c5cd8825068e1e141d081c514f63b1c40d8b2d326219a45c48099168e56ac7c48bb30fd606e21a1c4b9175e0d0c2e58bb10072516a1a1c47312d61dd425c8baf0fae132c00c803917120e8c26892b712ca2ed448b83c5250a1e5c16b8835068513469c585271759133695b8965262a2ed21d1c7970745132eafc8a2d0b762ec4a50819f028a1f3225cd5f9177512d630887210967609cac844af84625b14beb89f103b5003e1e2800e8953))))) (q (q (q (ReplayFast.packedGroup 6 0x7840ce8ed283c3445c0df8099033a66845969929164906fe2438e8d222d06ee0ce937c83435ea4c0a80ab19721c8c037806d1f2106760428c6a832f05c4c8c41938f2e064a09fc321027d064ea3b839713b10626042836082eb1054328413b8276078a0b6c7d90499058e0ff81e482a30e448c1414782c623c2095c8f910d904660318e18806703bc0194103aba611ba07ec76323d902ee04780ba81e71a3445440e78c1a05d202cc07700b1037622e81f081b30ea424a40d7802a2f9a06acc1723910346a0f84b081930ef42fe406380c63c8c3154069afc6100a031cd551826385a02bc79501721f12029c91317a501067bb817f207100260368c188003000400480d121e9002600080c71dca00247ee80cf019203348ca8f89229a00ce388875d093614fa004cee50c5600047c480d5232a0024136819e8003014c00080332ace4dca019c009002e559c000c0532336002402090851dca015c3ea854b231a00cc000806900124144ba287fb07c100ce029919b008242142a5918d0faa1504228844d01b1000600490510082421409b805701ae3f742a080530faa0374031916703c644b48cd854b231a00bc01f8ee500aa07a43058f570f560394c64975f12461ba412f800513fa496c105800127ee4d6489e80333026189467740dd801231041bf805480c7014c02080570faa0024626973f0f55015e029919b00824214004905101e6015cb3d80e700c6015c06e88cf00a6466c0209085001241440799927233e1f7c61f800b03d218448d09195020603f47ee410380a6466c00490510082421448297932f06463207ed581234639fc106800481cf015c029919b00824214004905101e604dc017803f1042213c115406380ae0104842800920a203cc01791671b9e014c8cd8041210a002482881370402649c031858c80af014c8cd8041210a002482880f3026e015c228844d08aa08748ca91892346005c1aa91670256215c428888f1092039c67b8e530b120d32073d6f118ae128c3d540dd80824214004952120a1036607e919481af014c8cd8041210a152c8c685410012649c2c180d701ba2f6a06bc05300821f540f4919e80a7014c073918c80a7014c1c68009188207a48d08017232a0a4c06c805721ea035c2f78041210a4144079813709861534587812b1fba2154b8988b32e85039e004838d1b920a4c06c845b0206248c0738253059a44b2081c0d9071a43d400283d918b607fc193913c81b3014c1c690f501ae17bc02090850012414409b802f007e03647ee8017188246540f48103234213242c84103888a112c8c6918907f20e3400482932df6310206cc38d00123b94034c62b0525014e0cf8053216e43d40048293188201a48d0823b00a901a608c85bd010a1dd40d94053a1ea00240bc9050801301a400491950342467a004c10300d201048428147216e002406380eb01be03940028fdd1f12014c8cd813d08a2036426084c5231a4fdc8c4815110a2215441c884109b65b9c1588f4082a3051c85b805323360104842813d2a2503660208b072109014e034800900de3b9406c919e80130024034919f02a65cf2004c041210a051c85b80f900d200fc8cd813d08a2467c00480531f12560c42782b70faa08aa029c00900d2467c8cd8041210a04f40a390b701f207848c480531fba12f413f40539dca18aa004d19f233601a40a981fb00a605447c481e1231205b42438009234628548c68333056e4682004c20f0012459a0b6ce0f00d105460fd806902a60544243848b231212141008249060e12448d1415180a6467c8cd8451008242140a390b701f201a40a882b70a0a1f5442988ce82a301a40a9819c81b3054c30780d8828f5a34034410380d23b94ac3810305aa59fa004c20d0412080c8a6912d227a099400440fd852a4622034c06921ea03f407f96772d32459c0a3837f194a020c0b689511246081a0a3c0fd2cee02148cf811994e616f207ec0fd1dca36dc8cf800b028e330c6428cf50231051e8cf800b26e6015207ec06921ea467c300818481e3156c1cb4069a1ea3b948d080690bde17d42f99195233611943bc40d9832e0e5a034c05500d2055c020908521ea468477280d90a82047cb848397004a03c42af9665231a21548cf8db711621834b7d91952312130cb8e40d980d246840ab8041210a43d4772811f2e120e5c012801d01e203648c6854d1b6e59948cf96a310aa5bec8ca88b12e22462206cc45b037666fa034c37500a90106034970f01fa03640208297002e187402a40d980d2010487a8297234217d42f99195233e466c0a8819281af036406b919481fb01a402096e504f103769fb92c323de54fc32d866280d3010487a829723423b9406e8069233617cc0c4918d0ae215a40a381bf06de649c9178bdb01fa021417d87c4837f0a5c8d0804121ea01a48cd85f301ba2ec20a3c2972342010487a8069233617cc06e8541037e08d42438147042646520a3c14701b237741b78d1c846b0624b90918c8313010487a80692336051c14b91a10be603742a081bf088e31e447488ad088610a48c483f30312465422f8419042712942518ca4831315040df80692336111c02090f5028e037414b91a10be631e447688b301b2140a068c0d104863e22034cee50aae03740a8804121ea0a5c8d082350bea465423285ab06ce) (q (ReplayFast.packedGroup 6 0x1a4c7d4804d27be48d437581e900f20e243bd809b038649dc21c98e3004e4aa410881a9161a0edc1eb8283167e2d4c5ab8b470a622d0204dcb4501362eaa03cc38903d21c14615868332b20804c028079168a026e5ae8553174d01e664598f50baa4adc17e8965078a0e6c1eb403da6fa004c0cd98090012093c0c5959101da037c0cf800500f200f48be904902be45dc7ec8f8103d2222c64383c3140a45fc8bd824122d213242288287013602d42458655041a08148b691812f2a44a201ec079000a067c06380c903d200f450282fc81931eac50283db2355031e06f80c9000a00f450280c707b63f82063c00501da031c1ed91a6818f001410580df0626067c2f784c907b641540a080c72356114444591a8818f00b4063859081930014064803d807a0002064ca0507b63e2a03cc00501da037c06392231dfa082c18981d7019200041df83c305ae52cc120838100f20cd409683730252406c09f969c82530c4c07c8129027f213cbd582ff1116355203cc20b00f220fc4218871110a05240b18f39027e3de20b1c17f1f6240ec2408163136a2cfc5aa81ab10bd05261058fc1214a04fe14282b480f304fc7e08f63214a0a1403c413f9a9a04fc0bf8fb1090202c209fcf392dda3de2064c9b3068e25d205bc7a329f60cf204ed809033603b4004824f033e02740f480b7096e18240dd93df084204540ff40b7833e02742ee81e930120024127818b26fa02dc54d8170816f523412a409d801260240cd80ed2b22004ca09825880276024004824f033e004c582937d013a222c30494551aaa28143d5409d833e5f040f485dd1aaa08540b8403d94b604fc646401383161e5c00987750f8a222c6354013a6fa066cc048009049e062cac8803d002617040cf818b30120024127803d013a1654b7287ab085605c204ec19b01da067c04e861480271e5c076801311f21ddc37086a5016e222c3e240b7af9a0bc2009c0ed0012602400997cd03b6318c1e181b8807b1e940cd80ed01be031cc048009049e067c2f7818b2b2235540f4888b0b8202dc64d84bf296200f47e08fb102fe3ce201ec03d000a3bf491185fd05fe082c1de814908a21504bab40b7816e498c064418bab22067c004819b06ba03b40c54257b0ae2e1212ac3bf191a3bfa0ffd939171106e652d80008027004c954841c831b2fe4000418b80823114391415f80023e040c5904882ab170c495413f84624be2023c7d9008d04662178bf2821306743458e16813b18142e280390032010451687c90d0a1e5c3e28085013a2e245d78bb9049a1b4495b89570752057a04ec019008218143cb87c5010a28b414f8d073271024e5c585d3171901765ea81b917cd010602e8159034e00e4020850d0dfa2a64929806f01d6037c39187ef087619fc3dd87b52e5e07a49bc840125520c8c14e832b0512024c5a3404180ba05640cd805d008203ac06f803900ba18440f497c10e4619fcab683bd0f76069c3da8835140e00e41608b9c8083017404e81a7003200e42f781550a3a03ac07286150e460104191888d29463552020c0eb338a1c8c3dd87b5242a19fcab680df01ca069c14e8041021204fc1fe41099ad604647169239098a313c623841118a5010608480df01ca03ac06387a5051204fc820818d0082428a09fc1591416528c09f418d83fe0a147fb8fed1f5606347da4155a4a6017602e8180813b02740c0851d0a360c44b19409d82aa069cb19827706b2099c04e405d8a3a146c02e41af8a361c64179859f0f91024e51681a700320c941c19215024a1acc18498b11af6024a056c067043611240d39717091e03bc28d80ad0c960c4412b81ae84a760f420c845f0c2909262cf859d03a20dc430397c0848700e430097c104860ef4124424da49a1342121c243049a6562124c6010c1a183c01c858f0486167c2ce84730eea1804307801900720744124981504a61dd43cb83e884a73a9c1da94e1155509260e89815034e1ecc3378248849b090c4b586d90c1a18042ce859f007207e46858a7a84930fa455542438032170211dc01d00461e8c2b3423584e2186a10ec0873065084eafc83c0841f006c2f242098f1a149c8cc894d0fca1a5434c93e4840f16043c685cb245216b4470869f125d080e3ee83bf03e30ea4000401b8db6006a0a2c79508e602e49af8a2d0b763b5cbf781450775078e3d28f0a83c32f448bc8b9e837f1b747b283710bd904ee09d8e170276067457381e082771b943fa8ae70276669c32b413b833a1a2a00fc19d003e2ebc4cf99bc822b06749ef87d7090e06fc37387f5334a0edc0f882030c5609a4137811503c663240729809305615140cd8421029a2ebc4cf8fbf2152427c8619019215a433c83b80cd089a04ea0f1c1e3222d04560df86e70fea080c13782690fae067431581f103c66694120848727be081c8138fc521c23cd486c8115022e00f40668205041243f4c7d98e50c3e0792104c411081a540a103c20303e2121c9ef98090a8a64f2101c1bf0dce1fd41db817103e23552100cb5f068e2eda0fdcbe3068e2d9a0f8c487033a59fc0f841e3890e06740ca81e303e359dc9be812300d6376a0f2c9a5036626120f1c1bf0dce1fd41db8171032a0b8a0dfc487033a06fc0ca81e3037e0654c8581bf032a385c0ce967683c75ab40f0c49f05c506fe0df8095222e) (ReplayFast.packedGroup 6 0x5cc9ef9235076e05a4aeb80a3093216dc08b81cf02fe00f464580aa807b4f7c0518117246a0edc24c83890b6e1dec36f812d29520d1c01e90491c0206020bfd235076e4f7c05185b70dbe0264598803f06623d945954173a7be16dc5c693df246a05a42db86df025a05cc01f92f482e748d41db93df014616dc36f8785007e0cc47b2800518120acc62340aba0923d44b4580aa824f049c5f88169a7be053e34282430135049e09394ff27be12642db877b0dbe053c0a48169175e32d4676865d18dd05a60b88a97177605a461d8c8e82d31e941a38117201a5b3494080c30015053e91a83b71679049e9ef923501ce16dc3bd86df04820eecaeb8bd50fa6090449a8b9908e22fb437882ea82132c8c9008b2680f30f245ac405d8026056cb3f980900ba20949ef9939083a008495497231aa90176516807900ba045c4d287f7033206cc0cf9115092e17245b792d916b901e651689a503321fdc0d9819f204e048ca70910f0476053a02ec1170fee2d8a01fc3b5076e1f5c02e8009301203ac259805b2ece1b640939787021252cc0cf98092f0e12cc37f86110e36004ca1c803f00f10426c9c801e80bb0edcc0a83b500ba16ec7428a2d03c9017636c83b7302a0ed4051810932162c6c6cc87eb03d2002ca1c89350afe090c40a836500ba398c64581fb025a29e41a38b5a8213605424c810882cb2f4c48a8bf282c7053c877415d874200020acc12d17a10556412897e829711e448e411b91e2056207fc7e30fca1cac396869b02d20db2077c947168103860ba8bce81770e6450440718e1602ea036ca2d0eea1e5c12180410f8901863c285cb0bde14948a08c3f13da1d948cc85fb058a0f740704017ab220012001c2d10fb601c400187110e2e03bc1c2801701fe15f2001c0712c0657e400182d1010a316c0309401070a01b418397d92ea6046c000800507ca310c86e824521fd046e22f811b0fda24aa036cc5b00da24ac00080052f1a0f947ad406180e2316c0308307002d046e28e816280c301c462d822308ce57e400182d1063a5f64174832f0a3a03a42f582ad047e092c030407181da494c17a89a680db147428d816280c308fc59e403783d24bc2001c2d1010a018400185190a1e1474076807100da580c4d285e90b722612001d60305a2000c038806d0fb61e8c407830504ce00dc9c889a50b72142c0b240ef85a203bc0b98e788007021413a806b00e60b4404287db24e60e14900811b0296058c3d18003134e06b41088ad90c964be434e926482970b44039806b0352046e93983290296269a038c15506b6269c08d82d1062e01c44c8815506b6269c08d87db0e1a0dda038c0710fb62644389870d0d0a07642be958882ab01b40aa8691316505560aa93b70f2a1f6c337415584ce0c14239815d2f8205520aec26702ba00dc28585e482bb143c2f2406d80da4edc168806d0632057418e821b054d01b60ab817f054e0b44ace806d02ae062c232816318b506a60b18f86831705cc177417f8f2e1f6c1cb4173843e07aa0b1c34f06a200da0afc6ff061d05661e08000829331ac36c80e70fe238841dd413fa77a186c02a4135aac60b8a04ec09d026a1bf431c4135825a02742db8785003e0cc4c898b5c813b04b404e854f013a075c0968785036a52f475083f512a62d745b98b45121e66ec33486ff33120ae498e409d825a027409a81b50dc60fd45bb84e7169104d6096878516da2f1c1a38a71170611ec37e86db0e3a0c7c5aa99311675027623d850703ae04b43c294570bb604d45b68beb068e1d9c37686fd059649f436d842327b219a4335809d17c904d623d812d036a52f41fa813516b21a5c59f413592b220a44a9890f0bb6141c3c291f50afe0dac0ca8013305653a40a683c5016d04b65b58129025a2fbc3b681b532123a843718b81129a2e9c5e287db23d204d4a2b81cf187207f45a94135825204b45f78b95176e1b8c5e28ea1174e06d45c099dd02c252cc1dc81cf087d04b65b583a102521f4c09a85b7176e2e543b9811708e204b45068b39180652a40b0803d001615fc64a85d318e204fc5e2403d8026535401e413f87722fa4378833a826b2dac1d08129176e149408b8135027e05c46088b8108d24064163817314625384b3f8bc5317e31c209fc129104a04d4094813f16722edc5b593df02762f8c00481df157504feb3f813a826b04545ca412d98222e04394981e8253125c071805481c31cf428040c983a25f9a063c2d702e102b636b86ff0d0a02b4b8b81af0e35030e0ac818a816b1f64be0896b041d02763d1871f0eae03843a087530c8e486c10c84570b2e219204dc0410f9101e60a6815900e201cc6cf961f162e3b9a01fc06b00e2098c16197ad07861bfc36c80230af900f60a68f5302b63e6c0cf8f9f03d23e840cf8f9f0c223e5c07c854904562154458803f033e17bc7cf800502a604d42288c551ea214cc01e8df71f1e12b403c849d10163ce201fc09b007e056c7cd403f81b63e7c0a6815902a604d4228819f03d23d4c7a88f811f4200fc07c802f041615249da409b9f2e3e7c308819e80f3033c155404d942253bc14c86dd018500f60398f510a663e3cb9084191f260fccbd24027a87205c4c798934802700f49be809d0026066c07680df30120024127819f031656440ca87050e4630accac86830db2))) (q (ReplayFast.packedGroup 6 0x74011c7d70141007667a803f0026067c028852b003a008c01286e70fae06cc3d1823b02620a9478a9447279a5d44b638b171f0e05c4953837d287224ecb62827d02ea1be4313911480a333d409186e70026020c04b80790b760234cd280130b76067c0288ab6811b01e4041809719ea048c1eb80130b76067c37387f5011a1024bf1826f16390236009819f0bd2194424140798106025c01f8013033e1f5c03c83d70e02023a03cc083012e00fc009819f011a08b403c408d812e1f5c16486bf00da0232050c7750f2a15ba04bc23105cd023e2f48e5681071b9c0b897cd2a8605bc1db808304f609f410c89f2811b004c0cf85e90ca2061487c407b96de007c5f84079a1f601b6099825680a3014403c8b6e80a3007c2348bf0807b02342ff40358c461bb445d4027987e666a00fc7a50026269401387a505c2007a013c013033e009c3d282e1300a00fc8758027007e1e94170803c804f1e94028803f02f601b461083470f4a004c1cf824105c21f5c03d8b4b004e1b7c3bd80972d125a2cb6683cf29664a0401a86ff250a023c1ff80e2812f004c0cf90ea80f7004c0cf82e10776439c5ba9633118d01b601f817b0f4a01b40288b7880db00fc3d283a10aa6014459883b724022d2a028c2e1002604a201fc013030900a60148be6807b004c0cf9633279a2eec08b8c3f2049009e0138b79007a0edc0ae403d97a2004c01e89ff179a06142a98347166256a41fd403d80262694afc8dab1b620d1c01e8c25038256a46d781ef03be004c0d98199033e05d486d403dabf21b6416b80130fae0edc11883850332067c0d983a1095e43cc35f8650804f2f4400f801317aa06140bd401f80261e7408540138026009c635873f25e200f437d8fc332d250e431c95d3022a2e2c36c801f145a05b470b967f0c120b7c2c18b94804f009c009403d80260674013c1e92ba900561dd818c802700f4009806d00f6027400a803d00020e941d0802713f62c92013c015007a02da00ac07b00da00f40098027007e0054096898d16be2dd44c4811d176500560098097007a00fc1dd807b002a01b408a817103d212640968785066238841eb813300a2399c9a186c0812f00fc03d806d007a004c096803d16b601ec2988106807f004c05183b700f601b401e8027025a0f1c01f9959072901ee01e8013004e035a00ac06d007a004c3ee80e700f6028c05580150142644c04b40ab802601ec05180e700da00f405581171da204b2055c01301ce045401e806d013a2d6a03dc0e700da00f400987dd01561b9c3fa838900f603ec08a8107807a01b4009809d16e103ee00980e7032d01ee00a8bbb00f60284c2f8096815700f407383bb32d101ce04282cf0aa901764e29108807b004c0ce815501ce65ec67a80270db201cc01e8b2716fa289c5b88b750132133c4e488b9118219a4974887f0e3629ecc7a844f0dfe2d1201ec01332f606740aa8cf50db2051c03980e703d21f5c1e480ab0c5e00f45c4805d170d00f601e9855165902ae009816711f64adc992896518b901ce67a8b3d002606740aa86d901ce65ec0a78b9880bb656437e81c508d61d5c27940138156004c02e997b02aa1b640398c2502d23452039c05d0db2041c009997b004e055405587d71662051c0d08baf179a2de45c6809902fe10440398aee80bb041c0098027175e27fc00083bb01f616dc02e4107824e041c0ce860f28ed03ee07d8bae824f049c0f48a2c824f02ac0c082430c35041e0098baf2ee2009c07dd98516c5004e03686e7104a02ac0138013253a16dc4bb8eb70c72061c13483d730261c8c2318f9d0616002414640b7871e0002009c0b70156388467a8499175e20940b8824107ae03ec08b996d00f2004a07dc3d702e2406c54b82d320a902de4128cf5004e045405b40ab81ce02aa02ec05d027502de5348d0f1a2a32445368cc9023a3442055c515022a2e32046d6092b821d32039d6d91f1d009e36f80272c0203ec5bc814927be039caeb86df004e580407d8b7f0dda07a42db812702be01cc1e28b7106a206445bb812f0b2e02da039c0ab0a4a05249ef80e72bae1b7c013960101f62dfc3c5952f16e64f7c073812702be01cc36f86ff0e361c843eb802719ea16dc40b960102e2575c91a81e90ef64c046c9855d061a399c147808d020e26b40fc4127a7be1b7c013960102e202ac292814901ce575c07d8b7f0f1648d467a81e90b6e04cca978b7332b23b1c2599827024e366207dc17302924f7c07395d7015648d40138cf507120f2407d852502ce61944af92cf166d03ee07d817382924f7c07395d7246a1b7c1c4817302ff00f40c5817f0dda2f3a0c5c2af05661c8437f8b4a82ff08a465b417382924f7c07380ab0b6e2e341e493df2bae48d41c485b70a4a059cc32895f259e2e4a0afc6df0dfe057c15e87208293009c67a8b3d27be1b7c013960101ce05240b4cbd5029f00f45c24149a7be16dc5cc4127823e0c3431a40fb804e33d459840ab8dbe4f7c073802719ea58042db8b89175e2cb45ba803d81f6138c15786eb0e41009e3bd93df0dbe16dc91a8027029e00f40938499029204cc1eb8013015630448088117176d02ae1a38fb7018645a2009c1e9235a3edc219860f0186004c0a680b6807b049c9ef80e70b6e48d436f83b7007a00fc00287210dfe2c941598b3e807b) (q (ReplayFast.packedGroup 6 0x16f467140478f3a02140e4848931121f6437d8049033e1b74027804704661d444a2404f80be2512024c1c9061a09740cf805f000609bc2de8b1c80770d4c024804f1a6a09bc01d819f00c601e42f3805680c71e5c04292952b49015e52b81bc807751dc0248353009e34d413181c90f2e1b7416780850b46116415d803b0d6e006a01dc797289e0cfc01d821105420aea027c049061a2002024d47706a60b3c18d879702ae0d0c5598049023e558c1e9404986a60b3c18d81570f2e0e5c35b86dd0576168a01fcdbd1ffd00f628a86fb330208842024029b01210f2012c029004a5752014c6fb3302574c014803d175a2e24aea85c527362eba01ec0292baa1beccc095d30b8a07a401e8b8b28662ef201ec5830f1247643038723094e1c82014c6fb3302574c5e28bb7172a1dacaea85c527322f42012c0032ba62f1c5dc8bef0b061beccc08b970b8a07a45e991d927de01d40f6860701ba2f9200bd5d30006007c00b817121ae014c54b802516f20e7474a8039182100960018ea100a5005e00184c1004a005c0148bbb00062fcc77089e5062a4adc3698be712ae2cf4a2581d516dd00a6750856c802f000c3ca85950f4a1f6c00f85410bde0dd48ee91db01ce17048ea8029090e41cc0a18f0d11d2213c4719089029a005c06d8f7c804b00e45e8802517a900ce959931507f500c60018bbb175e25745dc402d80060f0a011d76300c5007e01181710bba176c2e2801f17aa2e7c012803917a100960018bd31d2a45e41d883af12be2cc45b1882303aa508c5e6401f804605c447c8161003e17742ed85c5120e00949519315256e255ca258927284600c40168b5d007245e4096402d810a0b442b5802c8063176c2e28ba3007245e45f1402d83aa198459b4025975611dc2d892b712ae512c493942316de2cf40ea8be68047000c01185dd0bb611d42a085ef21aa018c7ff9087062603e401280310c1200b48ec804f132a27044c18d95078e1f7a018c0030a8211d40119087004a435407c80631ffe01f479185dd0b8a445c1718ce502fa032ca91966510a2215442d884101620a0407891d903ce03a400f803107ae0d7c7b5816b12ba1bdc59e826f04e644c442e94bf0d7224048ef40319e4600cc1ef402da1aa03e42a085ef0c16182407291d323b2033c228813d0fbe4ed4929834922f900a6001829f2b0e02140804025800611d486a80f900c60c4c70b8d551f3e182c3048153005a060c64091d323b256440008451027a00149da820b13a245f2011c00308ea04d40a695632492355200fc00317a6176c5d485dd17e617145dc98f5256e259498a8beb0b6a4acc28f8b82803b000c08d401b8c825fea009c00300261b8c2ac4013800610c45e340038026067c009800300361e9404f95d48007004c0c2801b0f4a004c4d280490046446c009801b00061e140248023003e1b6400e87d709a619442e589d70b9a3b1c5b18b31133226541d28ad1169601c4012817116f2427416a80e100d201dc03f81cd015d009600e8b31076a12848f28b8c8007004c012819900062a5ca48400380361e9403d8023003a004c00d87a5004a012401883a5033200f43288ec700521f5c04282d1076a000c8f285f10aaa0b2c5cc4031803a2cf2014c04900361e940098a57007e00f2012c0131ae6006a011c01b0f4a004c09c401b8046006c5f8801300461b6401480850f421fc2011c7d7003a009401186fb01a22c140148791031211cc40380850db20eb44088d98804b00a423980130049008e0148473076a05c4009819f00362a5c01185e90ca2114a00dc02900261fe404184730036009601894768047006c035806f08e60ed40b88013033e1b643eb86fd20ea0bcc3ac83d700da13aa00dc96b08e628b404286d900261f5c0118eed0622015c00d85ba804711cc1da81710026067c00e87d7004a0f5c3cb94770bae0e5c011403d802600f2041c01317b606643fc801317b6067c69d803d813e446a014c029011a0562014c03f0026067c00e87d701221dd42398083011e00a404b879501724d7c01e40978026067c01f808f01060074014962321be25acbe08bed012e1a1422492c3220d025e00e81b12c12025a014d7c100ce00a486d409796de1dd4009803f033e1f5c721879710ce20d401d988d1f71024600981b32baa01ea046c08d011f020cbe0801314ae0514328408d8026020c01f92de810700740098473077657e42f381450bd102062e297c080f3251c040400f824202440b0800e80a31b545bf822701dd009600e87d7139a1a140c9401d8026067c01f8025002600742f38a572235009600e8013004a33d4a508681016a16ea024c013033d009600e801319ea00945b583a1033e00fc02485a102c5012667a803f0026067c0128bdb036600741db8171182216846869096804b33d400f803f0026067c00e89a5144a078a00ec01d018e00743a3948b19ea00743a3874f00a2004c0cf8d99003a33d401f87470e9e014401286e70fae09a4130859902d900961db8013033e0094134808f004a350c009819f00920aa40368fb6804b004c0cf802300920f8c012806c80a31f5c398404987ae00966da82d905b60122011c0130bd23a0200ec01d020633d400e801329421e6c3eb87750e621b9c6cb8023033e14ac29483690d0216ec0b88d9904d2166200ec0510a56) (ReplayFast.packedGroup 6 0xea4a3e8cd917665124a5e892716be2edc31d8b2c80272d240fb8bc2801b0ea401a8761016e1f8c1fa8953129a23648f4890f001a004c02c86e316922eb43c2941b046e1f6c35f80930da211c40154059975e2ef44e78add24de101c5b183fb0cd219ac04295191799004e3fc8013077a0782006c0350ec20ea405b87e3129a47a44aa8a6b07ea1fe400689a5003e0b5c3d180c1078a4a14055816125520324032895d00620fec5a5864d00b2280c5c6871d277e1b5c5e640598d2e11fc022810500b101963b087e3129a4ba45cd8b45173e366c032846b0d2e2e1a064c2d70f4602ac37e80c58a1a0222055c363015502263d180890a56041411d86b5034503063c292cf252e0fec25486950d3e1bcc0158b5107722d12006c3a90bde0664006807d222e2ebca20997c806b02dc1d48bd1001a269409682d10dc62f147508bb7174e00bc3b588e50a4a0ee45ca8955129a2fa43688035135647a4967822502ed00362f785cb000201f400640b7817a02dc00e88e5129a489c8f487f901820f24ced81b502a24b3c5a58bd101c21e1429d86f301922e7a060cb7917023a8429283f516e650945a080c9092d02f60b887f900a64354024807d017a0f2403740bd80a605c400e8e6121820f5c380800321ae007c2f640b7975e06d45ba408b8f2e0302008c011165900561d480b70001004600a8b2f01a62cf459883a90ed6004405e8b291146663402a8de7165500460698b3d16621dac00a8b2f0a4e0ea454e8b350fc225544a9894d14d62364995890f25d262d40088b390f12160c26389cf3086600c48480c50816050407b896d0115004600a8b2f01a62cf459883a90ed62a743f0894d25d262d400840bd81a62cf437080bd05462ce2008cb2b00224f2402a40bd802a2cbc1d487890b0652f44a9890f32ee47d4077401581a62cf459883a9002a1a643688a9d16520a8cae98b3900aa1d843f18953129a23649748b2d31b647cc0138b2b0b8a101c05e8c9331f903be0428b24802b034c59e801527262caa00ac3a901a62cf4ae98055166256ec39d85210fca253497484770b9216c407787d905aa2c940798b392f720052079c3a90fca2564414834707da05e472240f1a5d23b82077c3c501a61e9c59e40d396623a843718b2b165e034c99083a9166206d459380d30dc62cbc596947d129a47a459b81cf262a3d3c24b81090b2a144401640d396621b8c5978ea1165606d41d48b39297a0fd44a691e916461c2c59387db16624b8c3d1810929662cdc01686ed262a02143d780d30b8a1a942868088802b01e400a40e9805a000206ec19f030a445a06ad27f01fd006e16887db010a51dc4e6879706a603cc00d868507260cfa066c5d3041103262868e2081831ddc00c81a70892019c342935f08c21f0c060941505f1031666c93cf01f9030ec218919300502f62f0927c816748345b540a98df617b2053c60f04e101ce06293c1070d017600f8374805f1f6c2ed881a804705c454b90d4802f008c00b8bd4804716545f885db03ea2fb43c3802f00e2165c2c9857f0dfa032459e881d0cd219ac2974017805e16545d580230c1e180400b8bab1776149403884ed0afe017429c88d511b24ba44a9983b2976512c0b08a97167a60845b7405d97562eec088811716de021405384c9098601cca9a8de91b3201740b8837911f21552039ca071c2201ca053c0851e1e360c6ea81712a6a0b442aa8a0680472eac017801f002e186c011803e805f181c5ea86130c1a165403884ed1776165c2bf8525314e14741538b9901522f9c36b8341014e2dbc0428dec801b00348ee40219aaa0b8c07280a500425c4c1898f5729aa09bc1208d89000a43548388fff226200bc0668205018602cc05e91d902863934417993910d6107c31681c6817b3d5c6aa8d8903da0b8c0ad8d5501ca3d5c05e80dd01aa0692059c441083246f4226844b016503766aa82e301ca02940108f5729aa09bc6c480052e2643548388fff2262033410280dd23b2030c0748441089a10648de40e9a0e247640a1802f2e263ffc18988211c9a2becc9c950f03ba5c8411c40c385c20bb4061917c81bb35547ab8d89000a0b8ca6a826f01ca029489882052e263ffc0669071005e43548ee80210626090410b983d23a646f42258f3d107e21a44188113026e0504a7a908722fa0cb48a140d5803e150406d82e301ca02940108f5729aa09bc6c480052e260c4c2f782531eea46f486a90711ffe44c407a80cd040a037484380d523b264e4226833681ab43542a082e30c26158406a91d281bb238c09b8855276a5d2cb6484410167474c05991d881b7036c6c480052a12445c4e88d2281b7383c67240c5846e0312065c01f0c29000e0018164818f000c08c40b78006084a05ac0031235014e00180528163000c2b640af8006349a055c0030701028e001935a8143000c910409f800626f204bc0031371024600183c0811f000c5e3408d80062ea2041c00316a901fe0018bee80fb000c2de407b80062f4a03ac003177101c60018bf280df000c5c1406d80062faa035c00316d901a60018b9680c7000c59d405f80062f9202bc003077d013e00185c28093000c2e040478f3a00ec02381391025011e3ec86fb07aa1b74023825f0c6621741b84047800602143ce848931121f6437d8049033e1b7402381010256)))) (q (q (ReplayFast.packedGroup 6 0x257c903800f00fe0094334866b00be20cc03183c9285d013e0378025001e01fc3c2807524de19a4aae8083015e672a01dc04f004a01b4376808f0076009202cd26f00e9013e01281f701061bd4047803b926601ea00cc025001e01fc3c2803900de006498a87ff00da1bd40fb808280730064012800f27ea01fa00cc025001e023c2e985cd002a0152007c797004a01ec00c803900aa028c01d804f00de1f6c16b823100ea1494007806b010e02e40cf818500fa045c02c9027222a130443b86bf245e59dc24284e109e9021e1189429017e0e12007c0850766003a027c0190072015403d86a1004900ee01d808300c6006401c8055004a0f2c051848d256500ee0318025003200e4051807b1e5a01b498a895f255e02ec03794b331fe01d200cc07b004a023ccdc808d009e021c353869f08e23674034895f240e009400c86fd00761d0c035806f079226ea043c08f00f600949f286f50dda020c796806c809f009403d808f00a666e404685270f1a031c03a808700aa179c2c0820705ba108c27c84ef059601a4060804f2996356c37f8e2723ad021e00c8075011e014c03d809f012e009403480c1015a017c2388dc10ba607cc9f24081816201ea038c3a70165016e1d480e8809b175447940278eca009a025c0d902ce1cac06a85ae808b0414086874906722c5cad74043a71a22dc6b34041809a01fa01fc0450d2d00de0278651093a63f2012c05300e10046008806280435a247b2850d00960d940c04009803600540028b99001247749cd801f179100262e2813f0c32143400b83bc800b0094004801b002a001435886b91eca6604934808d23ba17542e88b992ba62e2a002c009004a3c8c010801b075200040028d5502a60bd49be8c2b061a00fa002c00502e250e41bd83d1007e0c04c154021806e002402085151626036c010404181ca185406581bf29aa03448d280a8807f44c400284bb294a3e7c1238b28806f002430987230cd21c14304857f004a006c1d4854509762e5474387830f0a4bc45cc4025801207c4012815b0c261824615870523ba15147cf8f230132066c00880df10ee00fc046402580120e2401295092ece3e7c0768615019602640df8010804b006c00a949b12aa22f48ec9071006e171430a84f90a1a5df40468533256a00945dd4037a93625349748487008100260ca801b002a0abc07583a92ece002401b949b129a2564974882907e20fbc1e287a7009a37948ec87a923be1c6430a85c500834cd40b08020801303ac1d480012ece6024004805b0a2a185436d80cb1e4608742f686fb0f4e1d64a1c8d54806f03ac1d480012ece006c01094390f4e00345cc401b834e006400d86dd0092021c75c8955129a22f48f48041006e023454c86fd0a1a001c9a19935014a2c02020c0871d722534974801b075200e40408043008202ac5e44081975e2eec040824c8083010c020863b01562f9a043c01b003200e45c68b8b17121b8c02180ab173101069b6841b0afe010201bc46d0dba00e494f8bad0ed6022c5e089e71d3a13e401b96070f162f0a00dc3a9000200e400e801b005901365f8804d178a13c400a404d8072024c5f84037a53e30e45a44015975e013401b801500f62f445de998b12a6243c46c86d70f9e1e242c18523125a021404382e516c5021e78f80a71e2d01365e68015009a0234236803700f61b445e88baf331624343fe841112aa19a433588bd1786279c24986f909f21c6c36e8099165d013601b8bd100f600545d78bbd09d224343348291179900de03d95d3006d00f604980168053109c3338074802b01ec5e88b8d002a00a401bc09317a900a65ea85150db62f440148037011a0ef42f693f71e5208d450383031d6a534a01bcbbd17a200dc40c80b6806f07a4138860f175e00dc40d4029977a00a4c7e8c3d04e2183c0438baf006f160c78d4029977a2f5428a808d0bda4a7c11a8961121e00dc33495fb0e461be414d8029140d00de9378bae802b2e3428a87610bde1bec97687a7007a6604202804d0cd2393c1d4800101a6037406787992bae00dc4bb82690029033e0468bbd0f1219a44ca8999179e55b421386ef27b23fc48e183490696033c225935681bb1beccc085150f4e1b6c01e804d1c9e02341d484050cd24bb48dc8feb18c213242628bcd237e46d4aeb81e913f9034e0468bbd080e4fdc6308a07179a1714aeb8bcf05ee2ebc213814a818301c4034808f010601ec063878d184d014e06080dd00fe014c03c806a80a7037403f83ad078a57542e280d300de01ec163838b00ea14940298a3081bb575406087a50271034e060960f2f7204e2060d5f9018203266f3808c8183574c047807b02e2014c2e890d503d2435a055c6fb024a1e44124818881372d6c95a8b62811b01945cd809b174e02340558515170e03245ce8789121a030436b8ba281930234ae98093175502ae04683a91736026c5d380c91756574c5ce87890b0602ac5c38e870cd21012060c583011a2434cc58ba312a6243ccbb91f50181032604d8ba7011a024c5ce92db173d03060428b5c81571504046809b174e1d845cf93990b8a57541de409b973600e45ce8019170e02343b5998b0a46254c46c80ab013615fc9b6853503a62e8a055c08d0cd21a143fe8ba28127019401c800c80cb01f406e40598ff2284c2f49114806b) (q (ReplayFast.packedGroup 5 0xc1d483b300221b4c00d80410ec2005400485c5003e17b40068043043a008a004c02b0016000c00d8041001a0014c53800880570154005819f0aa1002e03e802f003a000c00595d301262e12005c02b005e000c00595f9007900ae00183a900020ecc008801b002a539c4ac8829129a4ba4369802f2ba6065416887db03d2021404980491776206c13a808d307611dc0b0802b070e2d5c1e29306805f01f400e802f16ee2de400e8003075203345c28b7528fa25349749991019100be00183a9000207a43ed83b30022539c4a692e9009257e440d801b002a02341de8ee10061008e00183a9171a2e2c54380cd011a379c5cc4007800600d45dd894d0a4a4ba411e808d000e008c06b81cb04a1008e003800310e618ec03b8be7045e27ac35f8b98803b000c1d480230f3a0074cea804a803b000c1d4800106be015c011879d003a004401780ab00f100be97880150271008e0118065000606d4017402397aa0194001801d00220d7c0118a9701ce171c7108b5680470d7c011402f8036005200ec24106be0072016cbe9003a004400183a900520154afc8bf10dda1e2c2d28bd080530d5c0204025805a480200cc02b16ad003e00182e100b5000e0078019007600e4017802500fe1e1461c808300061c2ca598029252e0f143ff85c50189000e0178025001e01fc3c280290ffe014c001403b804a00a4007807f0f0a00bc05187fe805f003c03f809f012e009403d8075005e018402a402f807601bc027806b005e0584c10805900c500be01f8083004a00ec037804f00d60f2c00c80750f461ad4290807b12be4abc007807f0f0a0134c0f802f0119016601d806f003201ec01f808312c621ec0078025089e02c4017c02f00d1013e007807f007e020c4b3882912c2243c0128785079647d42bf804f29d202842868080809f0064007807f29d20654050801f06d500fe01d806f0fb62584487800f00fe00941e7803f00d6013c13589f709b900fe01d806f296605843ed895f255e00643d180850d6a1a9403d97cd0a4200fcc0d8068809f00ec037920105c200b201dc35f007302f401240298032009437a86f30dda020c04692e300d9006603a802500521bb403686f501065574334801902c252cc037808f001e01fc937894123d200e2014c08f004a003c03f803b011a02d494f8961005201b4c4a807480530094047803b011a4a7c4b0932b016a003c014807e807700ec0348025011e064403d403b811e003c03f8075004a01ec6ce8961121e1c9200cc03b00de00644af9207004a013c1e494b4809f00644b0890f011e003c03f806b00b2023c00c8961121e00ec027806d00de) (ReplayFast.packedGroup 4 0x345b7878518722cfc0128004800f0034000800b0006006c02a801d075200d44aa8953129a21ec46c92e900122e145dd8bd5003e1f6cc6d86d70892019c3bb808d080e06dc37e867717921e5416b8275000e15ec35f8011079a11ac75e80188013000c00d8055006a25348f4800d0002002c00e809314ae4c549598013001247ec019401380262dda00fc00d0002035c5ea400dabf20012005c0030eda1dac5af40058006080c000c001003a000c0028b8501260074000800b170200145c2800316ee4b6c5bc400b803a00040028b85000600240498b76801300244a691e90006006c02a801d0b9a1e3461c931516823cb45bf4009800600741d4947d16e90016000801d000a002403c8b808013001402a80090fb20004005801d0006308c4aa8953129a2364974800d0f362de45ba98db004e023420385e1187a07d45b88a2700a260dc008400d803a00045ba801d0002001402a80030ec200246118953121e2ddc2448521059e36041a2858511b2030c29c81110636011c048400580120004005801d0006006cae98b81000a00545bb8c2310f22534046847d01e22dd2004c001010a007400186c90d961b4c5be8011054620cc5c08b750cd219ec4728b7f12a61e1c48799770e722ddcae98c3e800300ac1ab80030752000401587db0016))) (q (q (ReplayFast.packedGroup 3 0xc003800d0016010475f895910520d1c1d483c507da0fac0ca82af0006001c02080151d7e25348f492e900121b747b2808d338666445e4801700b9002e00680070002000c02a81852896038c4ab895910c220a400583c529d234ea005c003033e0154003800d0aa200040718185000a0b5c00482310fb60ea41648387082605840c78095006e21dc046953900e6173c7e39805050e0fc2004c007001200b4002802900aa00045b58003002201c44a692e912a623644aa887b0da610b41d481f716a65f5475e8be3036e1b5c33d8649176e101c33b8bc52ab60234c6d8bd08013003c0008003000e0044038894d23d2) (ReplayFast.packedGroup 2 0x3c37e85db01120e1a007c0010016001400783cf167d00460008007013a0052007c001000e002c5b5878500060ea461c895f104651f45af400b801a001416b800904621f6c00380010006002c02080151d7e2534974800f070e4a140b082c900220234c1d8ea11775004636e8f6500420a2c15f8044801f)) (q (ReplayFast.packedGroup 1 0x1540068b6f01c6125c5b140038002002c002800306ae2dba001c001000e002c0028003002a0024118842d0752004404d8b5b011a3744087850d16c2) (ReplayFast.packedGroup 0 0x4003800b0006)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok40498 : (runProg 6 (evenMask 217) (s40498,get4 s40498 0) p40498).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit112466.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H1_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1.H3 := by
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
  have Z144 := (m.upC 3 0 [2, 7] (by decide))
  have Z151 := (m.upC 3 0 [1, 35] (by decide))
  have Z152 := (m.upC 3 0 [7, 11] (by decide))
  have Z153 := (m.upC 3 0 [7, 19] (by decide))
  have Z154 := (m.upC 3 0 [7, 35] (by decide))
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
  have Z176 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z180 := (m.upC 4 0 [5, 0, 12] (by decide))
  have Z186 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z193 := (m.upC 4 0 [0, 12, 36] (by decide))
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
  have Z243 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z248 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z251 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z257 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z264 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z270 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z275 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z276 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z277 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z279 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z280 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z281 := (m.sepC 6 (by decide))
  have Z291 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z302 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z303 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z304 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z306 := (m.lowC 6 0 [7, 2, 14, 22, 38] (by decide))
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
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z464 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z469 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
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
  have Z606 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z608 := (m.upC 12 0 [13, 4, 44] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z619 := (m.upC 12 0 [4, 28, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z648 := (m.lowC 12 1 [13, 14, 8, 28, 44] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z650 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z655 := (m.upC 13 0 [12, 15, 29] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z658 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z660 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z664 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z666 := (m.upC 13 0 [15, 5, 29] (by decide))
  have Z669 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z805 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z807 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z825 := (m.upC 16 0 [18, 24, 0] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z869 := (m.upC 17 0 [16, 21, 25] (by decide))
  have Z871 := (m.upC 17 0 [16, 21, 49] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z890 := (m.lowC 17 0 [19, 21, 25, 1, 49] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z903 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z905 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z954 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z956 := (m.upC 18 1 [16, 22, 50] (by decide))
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
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1090 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1093 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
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
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1157 := (m.upC 22 1 [23, 20, 30] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1160 := (m.upC 22 1 [23, 18, 30] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1162 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1163 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1173 := (m.upC 22 1 [18, 30, 54] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1178 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1183 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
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
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1300 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1320 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1327 := (m.upC 25 1 [27, 29, 57] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1330 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1332 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1333 := (m.upC 25 1 [29, 9, 57] (by decide))
  have Z1334 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1368 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1374 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1377 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1387 := (m.upC 26 1 [18, 10, 58] (by decide))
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
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1450 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1453 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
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
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1609 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1611 := (m.upC 31 0 [30, 27, 23] (by decide))
  have Z1612 := (m.upC 31 0 [30, 27, 15] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1618 := (m.upC 31 0 [29, 27, 15] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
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
  have Z1738 := (m.lowC 33 0 [35, 37, 41, 49, 1] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1777 := (m.upC 34 0 [32, 38, 50] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1802 := (m.upC 34 1 [32, 38, 42] (by decide))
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
  have Z1877 := (m.upC 36 0 [37, 32, 52] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1881 := (m.upC 36 0 [37, 52, 4] (by decide))
  have Z1883 := (m.upC 36 0 [38, 32, 52] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1887 := (m.upC 36 0 [38, 52, 4] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1907 := (m.upC 36 1 [37, 52, 4] (by decide))
  have Z1909 := (m.upC 36 1 [38, 32, 52] (by decide))
  have Z1913 := (m.upC 36 1 [38, 52, 4] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1952 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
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
  have Z1982 := (m.upC 38 0 [39, 34, 46] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1985 := (m.upC 38 0 [39, 46, 54] (by decide))
  have Z1986 := (m.upC 38 0 [39, 46, 6] (by decide))
  have Z1995 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2003 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2005 := (m.upC 38 1 [39, 36, 46] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2008 := (m.upC 38 1 [39, 34, 46] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2012 := (m.upC 38 1 [39, 46, 6] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2014 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2018 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2020 := (m.upC 38 1 [34, 46, 54] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2023 := (m.upC 38 1 [46, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2026 := (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2039 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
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
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2123 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2138 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2140 := (m.upC 41 0 [40, 43, 9] (by decide))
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
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2216 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2221 := (m.upC 42 1 [43, 46, 58] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2228 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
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
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2256 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2258 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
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
  have Z2398 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2399 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2400 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2403 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2409 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2412 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2415 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2418 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2426 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2432 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2433 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2435 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2444 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2448 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2450 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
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
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2502 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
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
  have Z2572 := (m.upC 49 0 [51, 53, 33] (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2579 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2584 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2600 := (m.upC 49 1 [51, 57, 33] (by decide))
  have Z2601 := (m.upC 49 1 [51, 57, 17] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2606 := (m.upC 49 1 [57, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2609 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2637 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2639 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2659 := (m.upC 50 1 [58, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2668 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2670 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2674 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2675 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2680 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2681 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2691 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2692 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2697 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2698 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2699 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2703 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2704 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2705 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2706 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2707 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2709 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2710 := (m.upC 51 1 [55, 59, 19] (by decide))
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
  have Z2806 := (m.sepC 54 (by decide))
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
  have Z2919 := (m.upC 56 0 [58, 60] (by decide))
  have Z2920 := (m.upC 56 0 [58, 48] (by decide))
  have Z2921 := (m.upC 56 0 [58, 40] (by decide))
  have Z2922 := (m.upC 56 0 [58, 24] (by decide))
  have Z2926 := (m.upC 56 0 [48, 40] (by decide))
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
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
  have Z2941 := (m.upC 56 1 [60, 24] (by decide))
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
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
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
  have Z3062 := (m.upC 59 0 [58, 43, 27] (by decide))
  have Z3072 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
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
  have Z3105 := (m.sepC 60 (by decide))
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
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3203 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3230 := (m.upC 62 0 [58, 46, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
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
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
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
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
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
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3679 := (m.bitC 37 5 (by decide))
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
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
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
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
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
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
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
  have Z3911 := (m.poolC true [25] [1, 2] 1 0 (by decide))
  have Z3926 := (m.poolC true [37] [1, 2] 0 1 (by decide))
  have Z3934 := (m.poolC true [41] [1, 2] 0 1 (by decide))
  have Z4052 := (m.poolC true [14, 21] [2] 0 1 (by decide))
  have Z4054 := (m.poolC true [14, 22] [1] 1 0 (by decide))
  have Z4056 := (m.poolC true [14, 22] [2] 0 1 (by decide))
  have Z4057 := (m.poolC true [14, 25] [1] 0 0 (by decide))
  have Z4058 := (m.poolC true [14, 25] [1] 1 0 (by decide))
  have Z4060 := (m.poolC true [14, 25] [2] 0 1 (by decide))
  have Z4066 := (m.poolC true [14, 28] [1] 1 0 (by decide))
  have Z4068 := (m.poolC true [14, 28] [2] 0 1 (by decide))
  have Z4074 := (m.poolC true [14, 37] [1] 1 0 (by decide))
  have Z4076 := (m.poolC true [14, 37] [2] 0 1 (by decide))
  have Z4077 := (m.poolC true [14, 38] [1] 0 0 (by decide))
  have Z4078 := (m.poolC true [14, 38] [1] 1 0 (by decide))
  have Z4080 := (m.poolC true [14, 38] [2] 0 1 (by decide))
  have Z4081 := (m.poolC true [14, 41] [1] 0 0 (by decide))
  have Z4082 := (m.poolC true [14, 41] [1] 1 0 (by decide))
  have Z4083 := (m.poolC true [14, 41] [2] 0 0 (by decide))
  have Z4084 := (m.poolC true [14, 41] [2] 0 1 (by decide))
  have Z4086 := (m.poolC true [14, 42] [1] 1 0 (by decide))
  have Z4088 := (m.poolC true [14, 42] [2] 0 1 (by decide))
  have Z4089 := (m.poolC true [14, 44] [1] 0 0 (by decide))
  have Z4090 := (m.poolC true [14, 44] [1] 1 0 (by decide))
  have Z4091 := (m.poolC true [14, 44] [2] 0 0 (by decide))
  have Z4092 := (m.poolC true [14, 44] [2] 0 1 (by decide))
  have Z4093 := (m.poolC true [14, 47] [1] 0 0 (by decide))
  have Z4094 := (m.poolC true [14, 47] [1] 1 0 (by decide))
  have Z4095 := (m.poolC true [14, 47] [2] 0 0 (by decide))
  have Z4096 := (m.poolC true [14, 47] [2] 0 1 (by decide))
  have Z4097 := (m.poolC true [14, 49] [1] 0 0 (by decide))
  have Z4098 := (m.poolC true [14, 49] [1] 1 0 (by decide))
  have Z4100 := (m.poolC true [14, 49] [2] 0 1 (by decide))
  have Z4101 := (m.poolC true [14, 50] [1] 0 0 (by decide))
  have Z4102 := (m.poolC true [14, 50] [1] 1 0 (by decide))
  have Z4103 := (m.poolC true [14, 50] [2] 0 0 (by decide))
  have Z4104 := (m.poolC true [14, 50] [2] 0 1 (by decide))
  have Z4109 := (m.poolC true [14, 59] [1] 0 0 (by decide))
  have Z4110 := (m.poolC true [14, 59] [1] 1 0 (by decide))
  have Z4112 := (m.poolC true [14, 59] [2] 0 1 (by decide))
  have Z4113 := (m.poolC true [14, 61] [1] 0 0 (by decide))
  have Z4114 := (m.poolC true [14, 61] [1] 1 0 (by decide))
  have Z4115 := (m.poolC true [14, 61] [2] 0 0 (by decide))
  have Z4116 := (m.poolC true [14, 61] [2] 0 1 (by decide))
  have Z4117 := (m.poolC true [14, 62] [1] 0 0 (by decide))
  have Z4118 := (m.poolC true [14, 62] [1] 1 0 (by decide))
  have Z4119 := (m.poolC true [14, 62] [2] 0 0 (by decide))
  have Z4120 := (m.poolC true [14, 62] [2] 0 1 (by decide))
  have Z4122 := (m.poolC true [21, 22] [1] 1 0 (by decide))
  have Z4126 := (m.poolC true [21, 25] [1] 1 0 (by decide))
  have Z4133 := (m.poolC true [21, 28] [1] 0 0 (by decide))
  have Z4134 := (m.poolC true [21, 28] [1] 1 0 (by decide))
  have Z4136 := (m.poolC true [21, 28] [2] 0 1 (by decide))
  have Z4141 := (m.poolC true [21, 37] [1] 0 0 (by decide))
  have Z4142 := (m.poolC true [21, 37] [1] 1 0 (by decide))
  have Z4146 := (m.poolC true [21, 38] [1] 1 0 (by decide))
  have Z4149 := (m.poolC true [21, 41] [1] 0 0 (by decide))
  have Z4150 := (m.poolC true [21, 41] [1] 1 0 (by decide))
  have Z4157 := (m.poolC true [21, 44] [1] 0 0 (by decide))
  have Z4158 := (m.poolC true [21, 44] [1] 1 0 (by decide))
  have Z4162 := (m.poolC true [21, 47] [1] 1 0 (by decide))
  have Z4165 := (m.poolC true [21, 49] [1] 0 0 (by decide))
  have Z4166 := (m.poolC true [21, 49] [1] 1 0 (by decide))
  have Z4170 := (m.poolC true [21, 50] [1] 1 0 (by decide))
  have Z4178 := (m.poolC true [21, 59] [1] 1 0 (by decide))
  have Z4182 := (m.poolC true [21, 61] [1] 1 0 (by decide))
  have Z4184 := (m.poolC true [21, 61] [2] 0 1 (by decide))
  have Z4186 := (m.poolC true [21, 62] [1] 1 0 (by decide))
  have Z4188 := (m.poolC true [21, 62] [2] 0 1 (by decide))
  have Z4190 := (m.poolC true [22, 25] [1] 1 0 (by decide))
  have Z4198 := (m.poolC true [22, 28] [1] 1 0 (by decide))
  have Z4206 := (m.poolC true [22, 37] [1] 1 0 (by decide))
  have Z4214 := (m.poolC true [22, 41] [1] 1 0 (by decide))
  have Z4218 := (m.poolC true [22, 42] [1] 1 0 (by decide))
  have Z4220 := (m.poolC true [22, 42] [2] 0 1 (by decide))
  have Z4222 := (m.poolC true [22, 44] [1] 1 0 (by decide))
  have Z4224 := (m.poolC true [22, 44] [2] 0 1 (by decide))
  have Z4226 := (m.poolC true [22, 47] [1] 1 0 (by decide))
  have Z4230 := (m.poolC true [22, 49] [1] 1 0 (by decide))
  have Z4234 := (m.poolC true [22, 50] [1] 1 0 (by decide))
  have Z4241 := (m.poolC true [22, 59] [1] 0 0 (by decide))
  have Z4242 := (m.poolC true [22, 59] [1] 1 0 (by decide))
  have Z4243 := (m.poolC true [22, 59] [2] 0 0 (by decide))
  have Z4246 := (m.poolC true [22, 61] [1] 1 0 (by decide))
  have Z4248 := (m.poolC true [22, 61] [2] 0 1 (by decide))
  have Z4249 := (m.poolC true [22, 62] [1] 0 0 (by decide))
  have Z4250 := (m.poolC true [22, 62] [1] 1 0 (by decide))
  have Z4252 := (m.poolC true [22, 62] [2] 0 1 (by decide))
  have Z4257 := (m.poolC true [25, 28] [1] 0 0 (by decide))
  have Z4258 := (m.poolC true [25, 28] [1] 1 0 (by decide))
  have Z4260 := (m.poolC true [25, 28] [2] 0 1 (by decide))
  have Z4266 := (m.poolC true [25, 37] [1] 1 0 (by decide))
  have Z4270 := (m.poolC true [25, 38] [1] 1 0 (by decide))
  have Z4273 := (m.poolC true [25, 41] [1] 0 0 (by decide))
  have Z4274 := (m.poolC true [25, 41] [1] 1 0 (by decide))
  have Z4275 := (m.poolC true [25, 41] [2] 0 0 (by decide))
  have Z4278 := (m.poolC true [25, 42] [1] 1 0 (by decide))
  have Z4282 := (m.poolC true [25, 44] [1] 1 0 (by decide))
  have Z4286 := (m.poolC true [25, 47] [1] 1 0 (by decide))
  have Z4290 := (m.poolC true [25, 49] [1] 1 0 (by decide))
  have Z4291 := (m.poolC true [25, 49] [2] 0 0 (by decide))
  have Z4294 := (m.poolC true [25, 50] [1] 1 0 (by decide))
  have Z4302 := (m.poolC true [25, 59] [1] 1 0 (by decide))
  have Z4303 := (m.poolC true [25, 59] [2] 0 0 (by decide))
  have Z4306 := (m.poolC true [25, 61] [1] 1 0 (by decide))
  have Z4308 := (m.poolC true [25, 61] [2] 0 1 (by decide))
  have Z4310 := (m.poolC true [25, 62] [1] 1 0 (by decide))
  have Z4312 := (m.poolC true [25, 62] [2] 0 1 (by decide))
  have Z4373 := (m.poolC true [28, 37] [1] 0 0 (by decide))
  have Z4374 := (m.poolC true [28, 37] [1] 1 0 (by decide))
  have Z4378 := (m.poolC true [28, 38] [1] 1 0 (by decide))
  have Z4381 := (m.poolC true [28, 41] [1] 0 0 (by decide))
  have Z4382 := (m.poolC true [28, 41] [1] 1 0 (by decide))
  have Z4390 := (m.poolC true [28, 44] [1] 1 0 (by decide))
  have Z4394 := (m.poolC true [28, 47] [1] 1 0 (by decide))
  have Z4397 := (m.poolC true [28, 49] [1] 0 0 (by decide))
  have Z4398 := (m.poolC true [28, 49] [1] 1 0 (by decide))
  have Z4400 := (m.poolC true [28, 49] [2] 0 1 (by decide))
  have Z4404 := (m.poolC true [28, 50] [2] 0 1 (by decide))
  have Z4410 := (m.poolC true [28, 59] [1] 1 0 (by decide))
  have Z4414 := (m.poolC true [28, 61] [1] 1 0 (by decide))
  have Z4416 := (m.poolC true [28, 61] [2] 0 1 (by decide))
  have Z4418 := (m.poolC true [28, 62] [1] 1 0 (by decide))
  have Z4420 := (m.poolC true [28, 62] [2] 0 1 (by decide))
  have Z4470 := (m.poolC true [37, 38] [1] 1 0 (by decide))
  have Z4473 := (m.poolC true [37, 41] [1] 0 0 (by decide))
  have Z4474 := (m.poolC true [37, 41] [1] 1 0 (by decide))
  have Z4478 := (m.poolC true [37, 42] [1] 1 0 (by decide))
  have Z4481 := (m.poolC true [37, 44] [1] 0 0 (by decide))
  have Z4482 := (m.poolC true [37, 44] [1] 1 0 (by decide))
  have Z4483 := (m.poolC true [37, 44] [2] 0 0 (by decide))
  have Z4484 := (m.poolC true [37, 44] [2] 0 1 (by decide))
  have Z4486 := (m.poolC true [37, 47] [1] 1 0 (by decide))
  have Z4489 := (m.poolC true [37, 49] [1] 0 0 (by decide))
  have Z4490 := (m.poolC true [37, 49] [1] 1 0 (by decide))
  have Z4494 := (m.poolC true [37, 50] [1] 1 0 (by decide))
  have Z4502 := (m.poolC true [37, 59] [1] 1 0 (by decide))
  have Z4506 := (m.poolC true [37, 61] [1] 1 0 (by decide))
  have Z4510 := (m.poolC true [37, 62] [1] 1 0 (by decide))
  have Z4513 := (m.poolC true [38, 41] [1] 0 0 (by decide))
  have Z4514 := (m.poolC true [38, 41] [1] 1 0 (by decide))
  have Z4517 := (m.poolC true [38, 42] [1] 0 0 (by decide))
  have Z4518 := (m.poolC true [38, 42] [1] 1 0 (by decide))
  have Z4520 := (m.poolC true [38, 42] [2] 0 1 (by decide))
  have Z4522 := (m.poolC true [38, 44] [1] 1 0 (by decide))
  have Z4526 := (m.poolC true [38, 47] [1] 1 0 (by decide))
  have Z4529 := (m.poolC true [38, 49] [1] 0 0 (by decide))
  have Z4530 := (m.poolC true [38, 49] [1] 1 0 (by decide))
  have Z4532 := (m.poolC true [38, 49] [2] 0 1 (by decide))
  have Z4542 := (m.poolC true [38, 59] [1] 1 0 (by decide))
  have Z4546 := (m.poolC true [38, 61] [1] 1 0 (by decide))
  have Z4548 := (m.poolC true [38, 61] [2] 0 1 (by decide))
  have Z4550 := (m.poolC true [38, 62] [1] 1 0 (by decide))
  have Z4552 := (m.poolC true [38, 62] [2] 0 1 (by decide))
  have Z4553 := (m.poolC true [41, 42] [1] 0 0 (by decide))
  have Z4554 := (m.poolC true [41, 42] [1] 1 0 (by decide))
  have Z4556 := (m.poolC true [41, 42] [2] 0 1 (by decide))
  have Z4557 := (m.poolC true [41, 44] [1] 0 0 (by decide))
  have Z4558 := (m.poolC true [41, 44] [1] 1 0 (by decide))
  have Z4562 := (m.poolC true [41, 47] [1] 1 0 (by decide))
  have Z4566 := (m.poolC true [41, 49] [1] 1 0 (by decide))
  have Z4568 := (m.poolC true [41, 49] [2] 0 1 (by decide))
  have Z4570 := (m.poolC true [41, 50] [1] 1 0 (by decide))
  have Z4578 := (m.poolC true [41, 59] [1] 1 0 (by decide))
  have Z4579 := (m.poolC true [41, 59] [2] 0 0 (by decide))
  have Z4582 := (m.poolC true [41, 61] [1] 1 0 (by decide))
  have Z4585 := (m.poolC true [41, 62] [1] 0 0 (by decide))
  have Z4586 := (m.poolC true [41, 62] [1] 1 0 (by decide))
  have Z4588 := (m.poolC true [41, 62] [2] 0 1 (by decide))
  have Z4589 := (m.poolC true [42, 44] [1] 0 0 (by decide))
  have Z4590 := (m.poolC true [42, 44] [1] 1 0 (by decide))
  have Z4592 := (m.poolC true [42, 44] [2] 0 1 (by decide))
  have Z4596 := (m.poolC true [42, 47] [2] 0 1 (by decide))
  have Z4598 := (m.poolC true [42, 49] [1] 1 0 (by decide))
  have Z4600 := (m.poolC true [42, 49] [2] 0 1 (by decide))
  have Z4604 := (m.poolC true [42, 50] [2] 0 1 (by decide))
  have Z4609 := (m.poolC true [42, 59] [1] 0 0 (by decide))
  have Z4610 := (m.poolC true [42, 59] [1] 1 0 (by decide))
  have Z4612 := (m.poolC true [42, 59] [2] 0 1 (by decide))
  have Z4616 := (m.poolC true [42, 61] [2] 0 1 (by decide))
  have Z4618 := (m.poolC true [42, 62] [1] 1 0 (by decide))
  have Z4620 := (m.poolC true [42, 62] [2] 0 1 (by decide))
  have Z4622 := (m.poolC true [44, 47] [1] 1 0 (by decide))
  have Z4624 := (m.poolC true [44, 47] [2] 0 1 (by decide))
  have Z4625 := (m.poolC true [44, 49] [1] 0 0 (by decide))
  have Z4626 := (m.poolC true [44, 49] [1] 1 0 (by decide))
  have Z4628 := (m.poolC true [44, 49] [2] 0 1 (by decide))
  have Z4630 := (m.poolC true [44, 50] [1] 1 0 (by decide))
  have Z4638 := (m.poolC true [44, 59] [1] 1 0 (by decide))
  have Z4642 := (m.poolC true [44, 61] [1] 1 0 (by decide))
  have Z4644 := (m.poolC true [44, 61] [2] 0 1 (by decide))
  have Z4646 := (m.poolC true [44, 62] [1] 1 0 (by decide))
  have Z4648 := (m.poolC true [44, 62] [2] 0 1 (by decide))
  have Z4652 := (m.poolC true [47, 49] [2] 0 1 (by decide))
  have Z4656 := (m.poolC true [47, 50] [2] 0 1 (by decide))
  have Z4662 := (m.poolC true [47, 59] [1] 1 0 (by decide))
  have Z4666 := (m.poolC true [47, 61] [1] 1 0 (by decide))
  have Z4668 := (m.poolC true [47, 61] [2] 0 1 (by decide))
  have Z4670 := (m.poolC true [47, 62] [1] 1 0 (by decide))
  have Z4672 := (m.poolC true [47, 62] [2] 0 1 (by decide))
  have Z4674 := (m.poolC true [49, 50] [1] 1 0 (by decide))
  have Z4676 := (m.poolC true [49, 50] [2] 0 1 (by decide))
  have Z4682 := (m.poolC true [49, 59] [1] 1 0 (by decide))
  have Z4683 := (m.poolC true [49, 59] [2] 0 0 (by decide))
  have Z4686 := (m.poolC true [49, 61] [1] 1 0 (by decide))
  have Z4688 := (m.poolC true [49, 61] [2] 0 1 (by decide))
  have Z4689 := (m.poolC true [49, 62] [1] 0 0 (by decide))
  have Z4690 := (m.poolC true [49, 62] [1] 1 0 (by decide))
  have Z4691 := (m.poolC true [49, 62] [2] 0 0 (by decide))
  have Z4692 := (m.poolC true [49, 62] [2] 0 1 (by decide))
  have Z4698 := (m.poolC true [50, 59] [1] 1 0 (by decide))
  have Z4702 := (m.poolC true [50, 61] [1] 1 0 (by decide))
  have Z4704 := (m.poolC true [50, 61] [2] 0 1 (by decide))
  have Z4705 := (m.poolC true [50, 62] [1] 0 0 (by decide))
  have Z4706 := (m.poolC true [50, 62] [1] 1 0 (by decide))
  have Z4707 := (m.poolC true [50, 62] [2] 0 0 (by decide))
  have Z4708 := (m.poolC true [50, 62] [2] 0 1 (by decide))
  have Z4722 := (m.poolC true [59, 61] [1] 1 0 (by decide))
  have Z4726 := (m.poolC true [59, 62] [1] 1 0 (by decide))
  have Z4730 := (m.poolC true [61, 62] [1] 1 0 (by decide))
  have Z4732 := (m.poolC true [61, 62] [2] 0 1 (by decide))
  have Z4904 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [14, 21, 25] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [14, 21, 28] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [14, 21, 38] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [14, 21, 41] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [14, 21, 42] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [14, 21, 44] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [14, 21, 49] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [14, 21, 50] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [14, 21, 59] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [14, 22, 25] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [14, 22, 28] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [14, 22, 37] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [14, 22, 38] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [14, 22, 41] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [14, 22, 42] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [14, 22, 44] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [14, 22, 49] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [14, 22, 50] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [14, 22, 59] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [14, 25, 28] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [14, 25, 37] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [14, 25, 38] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [14, 25, 41] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [14, 25, 42] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [14, 25, 44] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [14, 25, 49] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [14, 25, 50] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [14, 25, 59] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [14, 25, 61] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [14, 25, 62] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [14, 28, 37] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [14, 28, 38] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [14, 28, 41] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [14, 28, 42] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [14, 28, 44] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [14, 28, 47] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [14, 28, 49] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [14, 28, 50] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [14, 28, 59] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [14, 28, 61] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [14, 28, 62] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [14, 37, 38] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [14, 37, 41] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [14, 37, 42] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [14, 37, 44] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [14, 37, 47] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [14, 37, 49] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [14, 37, 50] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [14, 37, 59] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [14, 38, 41] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [14, 38, 42] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [14, 38, 44] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [14, 38, 47] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [14, 38, 49] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [14, 38, 50] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [14, 38, 59] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [14, 38, 61] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [14, 38, 62] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [14, 41, 42] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [14, 41, 44] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [14, 41, 47] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [14, 41, 49] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [14, 41, 50] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [14, 41, 59] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [14, 41, 62] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [14, 42, 44] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [14, 42, 47] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [14, 42, 49] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [14, 42, 50] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [14, 42, 59] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [14, 42, 61] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [14, 42, 62] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [14, 44, 47] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [14, 44, 49] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [14, 44, 50] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [14, 44, 59] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [14, 44, 61] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [14, 44, 62] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [14, 47, 49] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [14, 47, 50] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [14, 47, 59] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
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
  have Z5065 := (m.poolC true [21, 22, 44] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [21, 38, 50] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [21, 38, 59] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [21, 38, 62] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [21, 42, 49] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [21, 44, 49] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [21, 49, 61] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [21, 50, 61] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [21, 50, 62] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [22, 25, 44] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [22, 25, 62] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [22, 28, 38] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [22, 28, 41] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [22, 28, 42] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [22, 28, 59] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [22, 37, 38] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [22, 37, 44] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [22, 37, 59] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [22, 37, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [22, 38, 41] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [22, 38, 44] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [22, 38, 49] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [22, 38, 50] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [22, 41, 42] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [22, 41, 44] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [22, 41, 50] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [22, 41, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [22, 41, 62] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [22, 42, 44] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [22, 42, 59] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [22, 42, 61] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [22, 44, 47] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [22, 44, 50] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [22, 44, 62] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [22, 49, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [22, 49, 62] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [22, 50, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [22, 50, 61] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [22, 50, 62] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [22, 59, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [25, 28, 49] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [25, 38, 44] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [25, 38, 50] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [25, 38, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [25, 38, 62] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 61] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 61] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [28, 37, 49] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [28, 38, 47] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [28, 38, 59] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 38, 61] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [28, 41, 42] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [28, 42, 49] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 61] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [28, 44, 49] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 61] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 61] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 61] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 61, 62] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [37, 42, 50] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [37, 44, 49] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [37, 44, 61] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [37, 47, 50] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [37, 49, 62] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [37, 50, 61] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [37, 50, 62] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [38, 41, 42] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [38, 41, 44] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [38, 41, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [38, 41, 62] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [38, 42, 44] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [38, 42, 49] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [38, 42, 59] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [38, 42, 62] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [38, 44, 47] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [38, 44, 49] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [38, 44, 50] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [38, 44, 59] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [38, 44, 61] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [38, 44, 62] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [38, 47, 49] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [38, 47, 50] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [38, 49, 59] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [38, 49, 62] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [38, 50, 59] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [38, 50, 61] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [38, 50, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [38, 59, 61] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [38, 59, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [41, 42, 50] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [41, 44, 50] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 61] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [41, 44, 62] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [41, 49, 50] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [41, 49, 62] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 61] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [41, 50, 62] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 61] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [42, 49, 62] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 61] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 59, 61] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 61] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [44, 49, 50] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 61] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 61] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 61, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 61] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 61] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 61, 62] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 59, 61] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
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
  have Z6000 := (m.poolC false [5, 33] [60] 0 1 (by decide))
  have Z6002 := (m.poolC false [5, 34] [48] 1 0 (by decide))
  have Z6006 := (m.poolC false [5, 39] [48] 1 0 (by decide))
  have Z6010 := (m.poolC false [5, 43] [48] 1 0 (by decide))
  have Z6014 := (m.poolC false [5, 45] [48] 1 0 (by decide))
  have Z6018 := (m.poolC false [5, 46] [48] 1 0 (by decide))
  have Z6022 := (m.poolC false [5, 51] [48] 1 0 (by decide))
  have Z6026 := (m.poolC false [5, 63] [48] 1 0 (by decide))
  have Z6028 := (m.poolC false [5, 63] [60] 0 1 (by decide))
  have Z6030 := (m.poolC false [6, 9] [48] 1 0 (by decide))
  have Z6034 := (m.poolC false [6, 10] [48] 1 0 (by decide))
  have Z6038 := (m.poolC false [6, 12] [48] 1 0 (by decide))
  have Z6042 := (m.poolC false [6, 15] [48] 1 0 (by decide))
  have Z6054 := (m.poolC false [6, 23] [48] 1 0 (by decide))
  have Z6074 := (m.poolC false [6, 34] [48] 1 0 (by decide))
  have Z6078 := (m.poolC false [6, 39] [48] 1 0 (by decide))
  have Z6082 := (m.poolC false [6, 43] [48] 1 0 (by decide))
  have Z6086 := (m.poolC false [6, 45] [48] 1 0 (by decide))
  have Z6090 := (m.poolC false [6, 46] [48] 1 0 (by decide))
  have Z6094 := (m.poolC false [6, 51] [48] 1 0 (by decide))
  have Z6098 := (m.poolC false [6, 63] [48] 1 0 (by decide))
  have Z6100 := (m.poolC false [6, 63] [60] 0 1 (by decide))
  have Z6106 := (m.poolC false [9, 12] [48] 1 0 (by decide))
  have Z6110 := (m.poolC false [9, 15] [48] 1 0 (by decide))
  have Z6114 := (m.poolC false [9, 17] [48] 1 0 (by decide))
  have Z6122 := (m.poolC false [9, 23] [48] 1 0 (by decide))
  have Z6126 := (m.poolC false [9, 27] [48] 1 0 (by decide))
  have Z6130 := (m.poolC false [9, 29] [48] 1 0 (by decide))
  have Z6138 := (m.poolC false [9, 33] [48] 1 0 (by decide))
  have Z6140 := (m.poolC false [9, 33] [60] 0 1 (by decide))
  have Z6142 := (m.poolC false [9, 34] [48] 1 0 (by decide))
  have Z6146 := (m.poolC false [9, 39] [48] 1 0 (by decide))
  have Z6150 := (m.poolC false [9, 43] [48] 1 0 (by decide))
  have Z6154 := (m.poolC false [9, 45] [48] 1 0 (by decide))
  have Z6158 := (m.poolC false [9, 46] [48] 1 0 (by decide))
  have Z6162 := (m.poolC false [9, 51] [48] 1 0 (by decide))
  have Z6166 := (m.poolC false [9, 63] [48] 1 0 (by decide))
  have Z6168 := (m.poolC false [9, 63] [60] 0 1 (by decide))
  have Z6174 := (m.poolC false [10, 15] [48] 1 0 (by decide))
  have Z6182 := (m.poolC false [10, 18] [48] 1 0 (by decide))
  have Z6186 := (m.poolC false [10, 23] [48] 1 0 (by decide))
  have Z6194 := (m.poolC false [10, 29] [48] 1 0 (by decide))
  have Z6206 := (m.poolC false [10, 34] [48] 1 0 (by decide))
  have Z6210 := (m.poolC false [10, 39] [48] 1 0 (by decide))
  have Z6214 := (m.poolC false [10, 43] [48] 1 0 (by decide))
  have Z6218 := (m.poolC false [10, 45] [48] 1 0 (by decide))
  have Z6222 := (m.poolC false [10, 46] [48] 1 0 (by decide))
  have Z6226 := (m.poolC false [10, 51] [48] 1 0 (by decide))
  have Z6230 := (m.poolC false [10, 63] [48] 1 0 (by decide))
  have Z6232 := (m.poolC false [10, 63] [60] 0 1 (by decide))
  have Z6234 := (m.poolC false [12, 15] [48] 1 0 (by decide))
  have Z6238 := (m.poolC false [12, 17] [48] 1 0 (by decide))
  have Z6246 := (m.poolC false [12, 23] [48] 1 0 (by decide))
  have Z6254 := (m.poolC false [12, 29] [48] 1 0 (by decide))
  have Z6266 := (m.poolC false [12, 34] [48] 1 0 (by decide))
  have Z6270 := (m.poolC false [12, 39] [48] 1 0 (by decide))
  have Z6274 := (m.poolC false [12, 43] [48] 1 0 (by decide))
  have Z6278 := (m.poolC false [12, 45] [48] 1 0 (by decide))
  have Z6282 := (m.poolC false [12, 46] [48] 1 0 (by decide))
  have Z6286 := (m.poolC false [12, 51] [48] 1 0 (by decide))
  have Z6290 := (m.poolC false [12, 63] [48] 1 0 (by decide))
  have Z6292 := (m.poolC false [12, 63] [60] 0 1 (by decide))
  have Z6294 := (m.poolC false [15, 17] [48] 1 0 (by decide))
  have Z6298 := (m.poolC false [15, 18] [48] 1 0 (by decide))
  have Z6302 := (m.poolC false [15, 23] [48] 1 0 (by decide))
  have Z6306 := (m.poolC false [15, 27] [48] 1 0 (by decide))
  have Z6310 := (m.poolC false [15, 29] [48] 1 0 (by decide))
  have Z6318 := (m.poolC false [15, 33] [48] 1 0 (by decide))
  have Z6322 := (m.poolC false [15, 34] [48] 1 0 (by decide))
  have Z6326 := (m.poolC false [15, 39] [48] 1 0 (by decide))
  have Z6330 := (m.poolC false [15, 43] [48] 1 0 (by decide))
  have Z6334 := (m.poolC false [15, 45] [48] 1 0 (by decide))
  have Z6338 := (m.poolC false [15, 46] [48] 1 0 (by decide))
  have Z6342 := (m.poolC false [15, 51] [48] 1 0 (by decide))
  have Z6346 := (m.poolC false [15, 63] [48] 1 0 (by decide))
  have Z6348 := (m.poolC false [15, 63] [60] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [48] 1 0 (by decide))
  have Z6354 := (m.poolC false [17, 23] [48] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 27] [48] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 29] [48] 1 0 (by decide))
  have Z6364 := (m.poolC false [17, 29] [60] 0 1 (by decide))
  have Z6370 := (m.poolC false [17, 33] [48] 1 0 (by decide))
  have Z6372 := (m.poolC false [17, 33] [60] 0 1 (by decide))
  have Z6374 := (m.poolC false [17, 34] [48] 1 0 (by decide))
  have Z6378 := (m.poolC false [17, 39] [48] 1 0 (by decide))
  have Z6382 := (m.poolC false [17, 43] [48] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 45] [48] 1 0 (by decide))
  have Z6390 := (m.poolC false [17, 46] [48] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 51] [48] 1 0 (by decide))
  have Z6398 := (m.poolC false [17, 63] [48] 1 0 (by decide))
  have Z6400 := (m.poolC false [17, 63] [60] 0 1 (by decide))
  have Z6406 := (m.poolC false [18, 27] [48] 1 0 (by decide))
  have Z6412 := (m.poolC false [18, 29] [60] 0 1 (by decide))
  have Z6418 := (m.poolC false [18, 33] [48] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 34] [48] 1 0 (by decide))
  have Z6430 := (m.poolC false [18, 43] [48] 1 0 (by decide))
  have Z6434 := (m.poolC false [18, 45] [48] 1 0 (by decide))
  have Z6438 := (m.poolC false [18, 46] [48] 1 0 (by decide))
  have Z6442 := (m.poolC false [18, 51] [48] 1 0 (by decide))
  have Z6446 := (m.poolC false [18, 63] [48] 1 0 (by decide))
  have Z6448 := (m.poolC false [18, 63] [60] 0 1 (by decide))
  have Z6450 := (m.poolC false [23, 27] [48] 1 0 (by decide))
  have Z6454 := (m.poolC false [23, 29] [48] 1 0 (by decide))
  have Z6456 := (m.poolC false [23, 29] [60] 0 1 (by decide))
  have Z6462 := (m.poolC false [23, 33] [48] 1 0 (by decide))
  have Z6466 := (m.poolC false [23, 34] [48] 1 0 (by decide))
  have Z6470 := (m.poolC false [23, 39] [48] 1 0 (by decide))
  have Z6474 := (m.poolC false [23, 43] [48] 1 0 (by decide))
  have Z6478 := (m.poolC false [23, 45] [48] 1 0 (by decide))
  have Z6486 := (m.poolC false [23, 51] [48] 1 0 (by decide))
  have Z6490 := (m.poolC false [23, 63] [48] 1 0 (by decide))
  have Z6492 := (m.poolC false [23, 63] [60] 0 1 (by decide))
  have Z6494 := (m.poolC false [27, 29] [48] 1 0 (by decide))
  have Z6514 := (m.poolC false [27, 43] [48] 1 0 (by decide))
  have Z6518 := (m.poolC false [27, 45] [48] 1 0 (by decide))
  have Z6526 := (m.poolC false [27, 51] [48] 1 0 (by decide))
  have Z6530 := (m.poolC false [27, 63] [48] 1 0 (by decide))
  have Z6532 := (m.poolC false [27, 63] [60] 0 1 (by decide))
  have Z6538 := (m.poolC false [29, 33] [48] 1 0 (by decide))
  have Z6542 := (m.poolC false [29, 34] [48] 1 0 (by decide))
  have Z6544 := (m.poolC false [29, 34] [60] 0 1 (by decide))
  have Z6546 := (m.poolC false [29, 39] [48] 1 0 (by decide))
  have Z6550 := (m.poolC false [29, 43] [48] 1 0 (by decide))
  have Z6554 := (m.poolC false [29, 45] [48] 1 0 (by decide))
  have Z6562 := (m.poolC false [29, 51] [48] 1 0 (by decide))
  have Z6564 := (m.poolC false [29, 51] [60] 0 1 (by decide))
  have Z6566 := (m.poolC false [29, 63] [48] 1 0 (by decide))
  have Z6568 := (m.poolC false [29, 63] [60] 0 1 (by decide))
  have Z6578 := (m.poolC false [30, 39] [48] 1 0 (by decide))
  have Z6594 := (m.poolC false [30, 51] [48] 1 0 (by decide))
  have Z6598 := (m.poolC false [30, 63] [48] 1 0 (by decide))
  have Z6600 := (m.poolC false [30, 63] [60] 0 1 (by decide))
  have Z6602 := (m.poolC false [33, 34] [48] 1 0 (by decide))
  have Z6622 := (m.poolC false [33, 51] [48] 1 0 (by decide))
  have Z6626 := (m.poolC false [33, 63] [48] 1 0 (by decide))
  have Z6628 := (m.poolC false [33, 63] [60] 0 1 (by decide))
  have Z6630 := (m.poolC false [34, 39] [48] 1 0 (by decide))
  have Z6634 := (m.poolC false [34, 43] [48] 1 0 (by decide))
  have Z6638 := (m.poolC false [34, 45] [48] 1 0 (by decide))
  have Z6642 := (m.poolC false [34, 46] [48] 1 0 (by decide))
  have Z6646 := (m.poolC false [34, 51] [48] 1 0 (by decide))
  have Z6650 := (m.poolC false [34, 63] [48] 1 0 (by decide))
  have Z6652 := (m.poolC false [34, 63] [60] 0 1 (by decide))
  have Z6654 := (m.poolC false [39, 43] [48] 1 0 (by decide))
  have Z6658 := (m.poolC false [39, 45] [48] 1 0 (by decide))
  have Z6662 := (m.poolC false [39, 46] [48] 1 0 (by decide))
  have Z6666 := (m.poolC false [39, 51] [48] 1 0 (by decide))
  have Z6670 := (m.poolC false [39, 63] [48] 1 0 (by decide))
  have Z6672 := (m.poolC false [39, 63] [60] 0 1 (by decide))
  have Z6674 := (m.poolC false [43, 45] [48] 1 0 (by decide))
  have Z6678 := (m.poolC false [43, 46] [48] 1 0 (by decide))
  have Z6682 := (m.poolC false [43, 51] [48] 1 0 (by decide))
  have Z6685 := (m.poolC false [43, 63] [48] 0 0 (by decide))
  have Z6686 := (m.poolC false [43, 63] [48] 1 0 (by decide))
  have Z6688 := (m.poolC false [43, 63] [60] 0 1 (by decide))
  have Z6690 := (m.poolC false [45, 46] [48] 1 0 (by decide))
  have Z6697 := (m.poolC false [45, 63] [48] 0 0 (by decide))
  have Z6698 := (m.poolC false [45, 63] [48] 1 0 (by decide))
  have Z6700 := (m.poolC false [45, 63] [60] 0 1 (by decide))
  have Z6702 := (m.poolC false [46, 51] [48] 1 0 (by decide))
  have Z6706 := (m.poolC false [46, 63] [48] 1 0 (by decide))
  have Z6708 := (m.poolC false [46, 63] [60] 0 1 (by decide))
  have Z6710 := (m.poolC false [51, 63] [48] 1 0 (by decide))
  have Z6712 := (m.poolC false [51, 63] [60] 0 1 (by decide))
  have Z6716 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [5, 6, 18] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [5, 6, 30] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [5, 6, 45] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [5, 6, 63] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [5, 9, 30] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [5, 9, 45] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [5, 9, 63] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [5, 10, 63] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [5, 12, 15] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [5, 12, 29] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [5, 12, 45] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [5, 12, 63] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [5, 15, 29] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [5, 15, 45] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [5, 15, 46] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [5, 18, 30] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [5, 18, 45] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [5, 18, 63] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [5, 27, 63] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [5, 29, 43] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [5, 29, 46] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [5, 29, 63] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [5, 30, 63] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [5, 34, 45] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [5, 34, 63] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [5, 39, 45] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [5, 43, 45] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [5, 43, 63] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [5, 45, 46] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [5, 45, 63] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [5, 46, 63] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [6, 9, 15] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [6, 9, 18] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [6, 9, 23] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [6, 9, 30] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [6, 9, 45] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [6, 9, 46] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [6, 9, 51] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [6, 9, 63] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [6, 10, 29] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [6, 10, 45] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [6, 10, 63] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [6, 12, 15] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [6, 12, 18] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [6, 12, 30] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [6, 12, 45] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [6, 12, 63] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [6, 15, 45] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [6, 18, 45] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [6, 18, 63] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [6, 23, 45] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [6, 27, 34] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [6, 27, 39] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [6, 27, 46] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [6, 27, 63] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [6, 29, 46] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [6, 29, 63] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [6, 30, 45] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [6, 30, 63] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [6, 33, 34] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [6, 33, 39] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [6, 33, 45] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [6, 33, 46] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [6, 33, 63] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [6, 34, 45] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [6, 34, 46] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [6, 34, 63] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [6, 39, 45] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [6, 43, 45] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [6, 43, 46] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [6, 43, 63] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [6, 45, 46] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [6, 45, 63] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [6, 46, 63] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [6, 51, 63] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 10, 63] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [9, 12, 15] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 29] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [9, 12, 30] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 12, 39] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [9, 12, 43] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 45] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 12, 63] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 29] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 45] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 15, 46] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 17, 45] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [9, 17, 46] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [9, 17, 63] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [9, 18, 30] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [9, 18, 45] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [9, 18, 63] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [9, 23, 30] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 23, 45] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 27, 45] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 27, 63] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 29, 30] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 29, 46] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 29, 63] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 30, 45] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 30, 63] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [9, 33, 63] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 34, 45] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 34, 46] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [9, 34, 63] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 39, 45] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [9, 39, 46] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 43, 45] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 43, 63] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 45, 46] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 45, 63] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 46, 63] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 51, 63] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [10, 12, 45] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [10, 12, 63] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 45] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [10, 15, 63] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [10, 23, 63] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [10, 27, 63] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 29, 63] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [10, 45, 63] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [10, 46, 63] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [12, 15, 17] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [12, 15, 18] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 29] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 45] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [12, 15, 46] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [12, 15, 63] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [12, 17, 45] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [12, 18, 30] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [12, 18, 45] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [12, 18, 63] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [12, 23, 27] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [12, 23, 45] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [12, 23, 63] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [12, 27, 45] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [12, 27, 63] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 29, 43] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 29, 45] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [12, 29, 46] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [12, 29, 63] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [12, 30, 33] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [12, 30, 39] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [12, 30, 45] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 30, 46] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [12, 30, 63] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [12, 33, 45] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [12, 33, 63] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [12, 34, 45] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [12, 34, 63] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [12, 39, 45] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [12, 39, 63] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [12, 43, 45] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [12, 43, 63] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [12, 45, 46] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [12, 45, 63] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [12, 46, 63] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 45] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [15, 17, 46] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [15, 18, 46] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [15, 23, 45] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [15, 23, 46] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [15, 23, 63] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 27, 29] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 27, 63] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 29, 39] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 29, 43] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 29, 45] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 29, 46] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 29, 63] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 45] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 30, 46] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [15, 30, 63] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 33, 45] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [15, 33, 63] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 34, 45] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [15, 34, 46] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [15, 34, 63] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 43, 45] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [15, 43, 46] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 43, 63] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 45, 46] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 45, 63] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 46, 51] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [15, 46, 63] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 51, 63] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 23, 45] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 27, 45] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 29, 46] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 29, 63] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 33, 45] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 45, 63] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [17, 46, 63] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [18, 23, 45] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 29, 46] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 29, 63] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 30, 45] [] 0 0 (by decide))
  have Z7609 := (m.poolC false [18, 33, 46] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 45, 63] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [23, 27, 45] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [23, 27, 46] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [23, 29, 46] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 29, 63] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 30, 45] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 30, 63] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 33, 45] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 34, 63] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 39, 45] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 43, 63] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 45, 63] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 46, 63] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [27, 29, 46] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [27, 29, 63] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [27, 30, 63] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [27, 33, 45] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [27, 33, 63] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [27, 34, 63] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [27, 39, 46] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [27, 43, 45] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [27, 43, 63] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [27, 45, 63] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [27, 46, 63] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [27, 51, 63] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [29, 30, 43] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [29, 30, 63] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [29, 33, 63] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [29, 34, 46] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [29, 34, 63] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [29, 39, 43] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [29, 39, 45] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [29, 39, 46] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [29, 39, 63] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [29, 43, 45] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [29, 43, 46] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [29, 43, 63] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [29, 45, 46] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [29, 45, 63] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [29, 46, 63] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [29, 51, 63] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [30, 33, 63] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [30, 39, 63] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [30, 43, 63] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [30, 45, 63] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [30, 46, 63] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [30, 51, 63] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [33, 34, 46] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [33, 34, 63] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [33, 45, 46] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [33, 45, 63] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [33, 46, 63] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [34, 39, 45] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 45, 46] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [34, 45, 63] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [34, 46, 63] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [39, 43, 46] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [39, 43, 63] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [39, 45, 46] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [39, 45, 63] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [39, 46, 63] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [43, 45, 46] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [43, 45, 63] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [43, 46, 63] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [45, 46, 63] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [45, 51, 63] [] 0 0 (by decide))
  intro h14 h15 h32 h46 h64 h78 h79 h91 h96 h106 h109 h120 h128
  have u14 := posOk (f:=f) (i:=14) ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mpr h14)
  have u15 := negOk (f:=f) (i:=15) (fun eq => h15 ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mp eq))
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u91 := posOk (f:=f) (i:=91) ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mpr h91)
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u109 := negOk (f:=f) (i:=109) (fun eq => h109 ((cell (p:=z) (x:=44) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u4 := Z141
  have u68 := Z142
  have u27 := (R u91 Z1341 91)
  have u53 := Z2719
  have u117 := Z2720
  have u56 := (R u120 Z2859 120)
  have u57 := Z2912
  have u121 := Z2913
  have good : Claims4 f s40498 := ⟨⟨⟨⟨⟨⟨(R u1 Z12 1),(R Z3233 u64 64),(R (R Z7035 u64 64) u128 128),(R u1 Z12 1)⟩,⟨(R u4 Z978 4),(R Z4224 u109 109),(R u4 Z978 4),(R u4 Z978 4)⟩,⟨(R u65 Z1700 65),Z5087,(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨Z2481,Z6054,Z2481,Z2481⟩⟩,⟨⟨(R u65 Z202 65),Z3536,(R (R Z7237 u64 64) u128 128),(R u65 Z202 65)⟩,⟨Z1129,(R Z4514 u106 106),Z1129,Z1129⟩,⟨(R u117 Z1909 117),Z5310,(R u117 Z1909 117),(R u117 Z1909 117)⟩,⟨(R u120 Z2698 120),Z6354,(R u120 Z2698 120),(R u120 Z2698 120)⟩⟩,⟨⟨(R u65 Z421 65),Z3757,Z7468,(R u65 Z421 65)⟩,⟨Z1325,Z4686,Z1325,Z1325⟩,⟨(R Z2053 u56 56),Z5661,(R Z2053 u56 56),(R Z2053 u56 56)⟩,⟨(R u117 Z2843 117),(R (R Z6650 u64 64) u128 128),(R u117 Z2843 117),(R u117 Z2843 117)⟩⟩,⟨⟨(R u14 Z658 14),(R (R Z4076 u15 15) u79 79),(R (R Z7732 u64 64) u128 128),(R u14 Z658 14)⟩,⟨Z1496,(R (R Z4976 u15 15) u79 79),Z1496,Z1496⟩,⟨Z2243,(R Z5788 u106 106),Z2243,Z2243⟩,⟨(R Z2998 u106 106),(R (R Z6838 u64 64) u128 128),(R Z2998 u106 106),(R Z2998 u106 106)⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3327,Z7073,(R u65 Z30 65)⟩,⟨(R u68 Z1015 68),Z4270,(R u68 Z1015 68),(R u68 Z1015 68)⟩,⟨(R Z1764 u106 106),(R Z5165 u109 109),(R Z1764 u106 106),(R Z1764 u106 106)⟩,⟨(R u57 (R u53 Z2512 53) 57),Z6140,(R u57 (R u53 Z2512 53) 57),(R u57 (R u53 Z2512 53) 57)⟩⟩,⟨⟨Z270,Z3615,Z7323,Z270⟩,⟨Z1173,(R Z4556 u106 106),Z1173,Z1173⟩,⟨Z1959,(R (R Z5374 u106 106) u109 109),Z1959,Z1959⟩,⟨(R u53 Z2729 53),Z6418,(R u53 Z2729 53),(R u53 Z2729 53)⟩⟩,⟨⟨(R Z490 u106 106),Z3799,Z7503,(R Z490 u106 106)⟩,⟨(R u91 Z1368 91),Z4732,(R u91 Z1368 91),(R u91 Z1368 91)⟩,⟨Z2083,Z5700,Z2083,Z2083⟩,⟨(R (R u120 Z2909 120) u128 128),(R (R (R Z6698 u46 46) u64 64) u128 128),(R (R u120 Z2909 120) u128 128),(R (R u120 Z2909 120) u128 128)⟩⟩,⟨⟨(R (R (R Z808 u78 78) u79 79) u96 96),(R (R Z4095 u15 15) u79 79),(R (R Z7767 u64 64) u128 128),(R (R (R Z808 u78 78) u79 79) u96 96)⟩,⟨(R u32 (R u14 Z1512 14) 32),(R (R Z5005 u15 15) u79 79),(R u32 (R u14 Z1512 14) 32),(R u32 (R u14 Z1512 14) 32)⟩,⟨(R Z2289 u106 106),(R Z5818 u109 109),(R Z2289 u106 106),(R Z2289 u106 106)⟩,⟨(R u121 (R u91 Z3040 91) 121),(R (R Z6882 u64 64) u128 128),(R u121 (R u91 Z3040 91) 121),(R u121 (R u91 Z3040 91) 121)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z91 1) 4),Z3386,(R Z7114 u46 46),(R u4 (R u1 Z91 1) 4)⟩,⟨Z1076,Z4373,Z1076,Z1076⟩,⟨Z1818,Z5226,Z1818,Z1818⟩,⟨Z2602,(R Z6218 u46 46),Z2602,Z2602⟩⟩,⟨⟨Z330,Z3679,(R (R Z7369 u64 64) u128 128),Z330⟩,⟨(R u120 Z1224 120),Z4596,(R u120 Z1224 120),(R u120 Z1224 120)⟩,⟨Z1977,Z5410,Z1977,Z1977⟩,⟨(R u117 Z2749 117),Z6486,(R u117 Z2749 117),(R u117 Z2749 117)⟩⟩,⟨⟨(R u4 Z560 4),Z3858,Z7609,(R u4 Z560 4)⟩,⟨(R u91 Z1392 91),(R (R Z4923 u15 15) u79 79),(R u91 Z1392 91),(R u91 Z1392 91)⟩,⟨Z2189,(R Z5727 u109 109),Z2189,Z2189⟩,⟨(R u121 Z2931 121),Z6738,(R u121 Z2931 121),(R u121 Z2931 121)⟩⟩,⟨⟨Z882,(R (R Z4117 u15 15) u79 79),(R Z7819 u46 46),Z882⟩,⟨(R (R Z1550 u78 78) u96 96),(R (R Z5023 u15 15) u79 79),(R (R Z1550 u78 78) u96 96),(R (R Z1550 u78 78) u96 96)⟩,⟨(R (R (R Z2399 u78 78) u106 106) u109 109),Z5852,(R (R (R Z2399 u78 78) u106 106) u109 109),(R (R (R Z2399 u78 78) u106 106) u109 109)⟩,⟨(R Z3099 u128 128),(R (R Z6931 u64 64) u128 128),(R Z3099 u128 128),(R Z3099 u128 128)⟩⟩⟩,⟨⟨⟨(R u68 Z163 68),Z3456,(R (R Z7157 u64 64) u128 128),(R u68 Z163 68)⟩,⟨Z1110,Z4470,Z1110,Z1110⟩,⟨(R u68 Z1859 68),(R Z5274 u106 106),(R u68 Z1859 68),(R u68 Z1859 68)⟩,⟨Z2660,(R (R Z6292 u64 64) u128 128),Z2660,Z2660⟩⟩,⟨⟨(R u68 Z366 68),Z3718,(R Z7430 u46 46),(R u68 Z366 68)⟩,⟨Z1288,(R Z4638 u109 109),Z1288,Z1288⟩,⟨Z2014,Z5553,Z2014,Z2014⟩,⟨(R u117 Z2785 117),Z6564,(R u117 Z2785 117),(R u117 Z2785 117)⟩⟩,⟨⟨Z599,Z3883,(R (R Z7686 u64 64) u128 128),Z599⟩,⟨Z1450,(R (R Z4943 u15 15) u79 79),Z1450,Z1450⟩,⟨Z2224,(R Z5755 u106 106),Z2224,Z2224⟩,⟨(R u57 Z2947 57),(R Z6775 u46 46),(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨Z917,Z4162,Z917,Z917⟩,⟨(R u32 Z1617 32),(R (R Z5042 u15 15) u79 79),(R u32 Z1617 32),(R u32 Z1617 32)⟩,⟨Z2444,Z5990,Z2444,Z2444⟩,⟨(R Z3180 u64 64),(R (R Z7008 u64 64) u128 128),(R Z3180 u64 64),(R Z3180 u64 64)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3254,(R (R Z7052 u64 64) u128 128),(R u1 Z17 1)⟩,⟨(R u4 Z986 4),Z4241,(R u4 Z986 4),(R u4 Z986 4)⟩,⟨Z1717,Z5127,Z1717,Z1717⟩,⟨Z2487,(R Z6086 u46 46),Z2487,Z2487⟩⟩,⟨⟨(R u65 Z212 65),Z3566,(R (R Z7291 u64 64) u128 128),(R u65 Z212 65)⟩,⟨Z1146,(R Z4522 u109 109),Z1146,Z1146⟩,⟨Z1931,(R Z5332 u109 109),Z1931,Z1931⟩,⟨(R u120 Z2705 120),Z6370,(R u120 Z2705 120),(R u120 Z2705 120)⟩⟩,⟨⟨(R u65 Z428 65),Z3763,(R (R Z7473 u64 64) u128 128),(R u65 Z428 65)⟩,⟨Z1329,Z4691,Z1329,Z1329⟩,⟨(R u120 Z2059 120),Z5677,(R u120 Z2059 120),(R u120 Z2059 120)⟩,⟨(R u117 Z2847 117),Z6662,(R u117 Z2847 117),(R u117 Z2847 117)⟩⟩,⟨⟨(R u14 Z666 14),(R (R (R Z4081 u15 15) u79 79) u106 106),(R (R Z7747 u64 64) u128 128),(R u14 Z666 14)⟩,⟨Z1500,(R (R (R Z4992 u15 15) u79 79) u106 106),Z1500,Z1500⟩,⟨Z2256,(R Z5794 u109 109),Z2256,Z2256⟩,⟨(R u57 Z3002 57),(R (R Z6847 u64 64) u128 128),(R u57 Z3002 57),(R u57 Z3002 57)⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3339,Z7079,(R u65 Z34 65)⟩,⟨(R u53 Z1032 53),Z4278,(R u53 Z1032 53),(R u53 Z1032 53)⟩,⟨Z1787,Z5177,Z1787,Z1787⟩,⟨(R u121 (R u117 Z2550 117) 121),(R Z6154 u46 46),(R u121 (R u117 Z2550 117) 121),(R u121 (R u117 Z2550 117) 121)⟩⟩,⟨⟨(R Z279 u78 78),Z3633,(R Z7339 u46 46),(R Z279 u78 78)⟩,⟨Z1179,(R Z4566 u106 106),Z1179,Z1179⟩,⟨Z1965,(R Z5380 u106 106),Z1965,Z1965⟩,⟨(R u53 Z2736 53),Z6438,(R u53 Z2736 53),(R u53 Z2736 53)⟩⟩,⟨⟨(R (R Z514 u15 15) u27 27),Z3806,(R (R Z7521 u64 64) u128 128),(R (R Z514 u15 15) u27 27)⟩,⟨(R u91 Z1373 91),(R (R Z4909 u15 15) u79 79),(R u91 Z1373 91),(R u91 Z1373 91)⟩,⟨(R u121 Z2123 121),(R Z5708 u106 106),(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨(R u57 Z2916 57),(R (R Z6708 u64 64) u128 128),(R u57 Z2916 57),(R u57 Z2916 57)⟩⟩,⟨⟨(R u1 Z814 1),(R (R Z4100 u15 15) u79 79),(R (R Z7790 u64 64) u128 128),(R u1 Z814 1)⟩,⟨(R u32 (R u14 Z1516 14) 32),(R (R Z5010 u15 15) u79 79),(R u32 (R u14 Z1516 14) 32),(R u32 (R u14 Z1516 14) 32)⟩,⟨Z2293,(R Z5826 u109 109),Z2293,Z2293⟩,⟨Z3072,Z6892,Z3072,Z3072⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z117 65) 68),Z3413,(R (R Z7127 u64 64) u128 128),(R u68 (R u65 Z117 65) 68)⟩,⟨Z1090,(R Z4382 u106 106),Z1090,Z1090⟩,⟨(R u4 Z1828 4),(R Z5250 u109 109),(R u4 Z1828 4),(R u4 Z1828 4)⟩,⟨Z2609,(R (R Z6232 u64 64) u128 128),Z2609,Z2609⟩⟩,⟨⟨(R u4 Z335 4),Z3686,(R (R Z7382 u64 64) u128 128),(R u4 Z335 4)⟩,⟨(R u57 Z1244 57),Z4609,(R u57 Z1244 57),(R u57 Z1244 57)⟩,⟨Z1986,(R Z5524 u109 109),Z1986,Z1986⟩,⟨Z2753,Z6514,Z2753,Z2753⟩⟩,⟨⟨(R u4 Z566 4),Z3866,(R (R Z7642 u64 64) u128 128),(R u4 Z566 4)⟩,⟨(R u32 Z1412 32),(R (R Z4928 u15 15) u79 79),(R u32 Z1412 32),(R u32 Z1412 32)⟩,⟨Z2196,Z5732,Z2196,Z2196⟩,⟨(R u121 Z2935 121),Z6743,(R u121 Z2935 121),(R u121 Z2935 121)⟩⟩,⟨⟨Z895,Z4122,(R (R (R Z7829 u46 46) u64 64) u128 128),Z895⟩,⟨(R u32 Z1557 32),(R (R Z5028 u15 15) u79 79),(R u32 Z1557 32),(R u32 Z1557 32)⟩,⟨Z2403,Z5866,Z2403,Z2403⟩,⟨(R Z3103 u128 128),(R (R Z6958 u64 64) u128 128),(R Z3103 u128 128),(R Z3103 u128 128)⟩⟩⟩,⟨⟨⟨(R u68 Z167 68),Z3491,(R (R Z7162 u64 64) u128 128),(R u68 Z167 68)⟩,⟨Z1116,(R Z4481 u109 109),Z1116,Z1116⟩,⟨(R u68 Z1864 68),Z5283,(R u68 Z1864 68),(R u68 Z1864 68)⟩,⟨Z2666,Z6306,Z2666,Z2666⟩⟩,⟨⟨(R u68 Z373 68),Z3725,Z7441,(R u68 Z373 68)⟩,⟨Z1299,(R Z4648 u109 109),Z1299,Z1299⟩,⟨Z2021,(R Z5560 u109 109),Z2021,Z2021⟩,⟨(R u117 Z2789 117),Z6594,(R u117 Z2789 117),(R u117 Z2789 117)⟩⟩,⟨⟨Z619,Z3911,(R (R Z7704 u64 64) u128 128),Z619⟩,⟨Z1470,(R (R Z4947 u15 15) u79 79),Z1470,Z1470⟩,⟨Z2230,(R (R Z5763 u106 106) u109 109),Z2230,Z2230⟩,⟨(R u57 Z2951 57),Z6787,(R u57 Z2951 57),(R u57 Z2951 57)⟩⟩,⟨⟨(R Z941 u27 27),Z4178,(R Z941 u27 27),(R Z941 u27 27)⟩,⟨(R u32 Z1627 32),(R (R Z5048 u15 15) u79 79),(R u32 Z1627 32),(R u32 Z1627 32)⟩,⟨(R (R Z2451 u79 79) u109 109),Z6002,(R (R Z2451 u79 79) u109 109),(R (R Z2451 u79 79) u109 109)⟩,⟨(R (R Z3184 u46 46) u64 64),Z7013,(R (R Z3184 u46 46) u64 64),(R (R Z3184 u46 46) u64 64)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R Z3259 u128 128),Z7059,(R u65 Z22 65)⟩,⟨(R u68 Z999 68),Z4248,(R u68 Z999 68),(R u68 Z999 68)⟩,⟨Z1729,Z5145,Z1729,Z1729⟩,⟨Z2495,(R (R Z6100 u64 64) u128 128),Z2495,Z2495⟩⟩,⟨⟨(R u65 Z219 65),Z3589,Z7298,(R u65 Z219 65)⟩,⟨Z1158,Z4532,Z1158,Z1158⟩,⟨(R Z1948 u46 46),(R Z5355 u109 109),(R Z1948 u46 46),(R Z1948 u46 46)⟩,⟨(R u120 Z2710 120),Z6382,(R u120 Z2710 120),(R u120 Z2710 120)⟩⟩,⟨⟨Z440,Z3780,Z7480,Z440⟩,⟨Z1333,Z4704,Z1333,Z1333⟩,⟨Z2067,(R Z5684 u109 109),Z2067,Z2067⟩,⟨(R u120 Z2895 120),(R Z6674 u46 46),(R u120 Z2895 120),(R u120 Z2895 120)⟩⟩,⟨⟨(R (R u14 Z677 14) u46 46),(R (R Z4086 u15 15) u79 79),(R Z7755 u46 46),(R (R u14 Z677 14) u46 46)⟩,⟨(R u32 Z1504 32),(R (R Z4996 u15 15) u79 79),(R u32 Z1504 32),(R u32 Z1504 32)⟩,⟨Z2268,Z5801,Z2268,Z2268⟩,⟨(R u121 Z3026 121),(R Z6865 u46 46),(R u121 Z3026 121),(R u121 Z3026 121)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z38 1) 4),Z3353,Z7092,(R u4 (R u1 Z38 1) 4)⟩,⟨(R u117 Z1058 117),Z4291,(R u117 Z1058 117),(R u117 Z1058 117)⟩,⟨Z1796,Z5186,Z1796,Z1796⟩,⟨Z2576,(R (R Z6168 u64 64) u128 128),Z2576,Z2576⟩⟩,⟨⟨(R Z302 u15 15),Z3645,Z7357,(R Z302 u15 15)⟩,⟨Z1183,(R Z4579 u106 106),Z1183,Z1183⟩,⟨Z1969,Z5389,Z1969,Z1969⟩,⟨(R u117 Z2740 117),Z6450,(R u117 Z2740 117),(R u117 Z2740 117)⟩⟩,⟨⟨(R u91 Z535 91),Z3830,(R (R (R Z7563 u46 46) u64 64) u128 128),(R u91 Z535 91)⟩,⟨(R u91 Z1379 91),(R (R (R Z4913 u15 15) u79 79) u109 109),(R u91 Z1379 91),(R u91 Z1379 91)⟩,⟨Z2140,(R Z5717 u109 109),Z2140,Z2140⟩,⟨(R u57 Z2920 57),Z6718,(R u57 Z2920 57),(R u57 Z2920 57)⟩⟩,⟨⟨(R u65 Z845 65),(R (R Z4104 u15 15) u79 79),Z7797,(R u65 Z845 65)⟩,⟨(R u14 Z1520 14),(R (R (R Z5014 u15 15) u79 79) u106 106),(R u14 Z1520 14),(R u14 Z1520 14)⟩,⟨(R Z2319 u46 46),(R Z5836 u109 109),(R Z2319 u46 46),(R Z2319 u46 46)⟩,⟨(R Z3078 u64 64),(R (R Z6900 u64 64) u128 128),(R Z3078 u64 64),(R Z3078 u64 64)⟩⟩⟩,⟨⟨⟨(R u4 Z152 4),Z3424,(R (R Z7136 u64 64) u128 128),(R u4 Z152 4)⟩,⟨Z1100,Z4398,Z1100,Z1100⟩,⟨(R u4 Z1836 4),(R Z5260 u109 109),(R u4 Z1836 4),(R u4 Z1836 4)⟩,⟨Z2634,Z6254,Z2634,Z2634⟩⟩,⟨⟨(R u4 Z345 4),Z3692,(R (R Z7391 u64 64) u128 128),(R u4 Z345 4)⟩,⟨(R u121 Z1268 121),Z4618,(R u121 Z1268 121),(R u121 Z1268 121)⟩,⟨Z2003,Z5535,Z2003,Z2003⟩,⟨(R u53 Z2761 53),(R (R Z6532 u64 64) u128 128),(R u53 Z2761 53),(R u53 Z2761 53)⟩⟩,⟨⟨(R u68 Z581 68),Z3875,(R (R Z7659 u64 64) u128 128),(R u68 Z581 68)⟩,⟨(R u91 Z1423 91),(R (R Z4932 u15 15) u79 79),(R u91 Z1423 91),(R u91 Z1423 91)⟩,⟨Z2212,Z5742,Z2212,Z2212⟩,⟨(R u121 Z2939 121),(R (R Z6747 u64 64) u128 128),(R u121 Z2939 121),(R u121 Z2939 121)⟩⟩,⟨⟨Z903,Z4136,(R Z7837 u46 46),Z903⟩,⟨(R u91 Z1592 91),(R (R (R Z5033 u15 15) u79 79) u109 109),(R u91 Z1592 91),(R u91 Z1592 91)⟩,⟨Z2412,Z5958,Z2412,Z2412⟩,⟨(R u57 (R u53 Z3116 53) 57),(R (R Z6981 u64 64) u128 128),(R u57 (R u53 Z3116 53) 57),(R u57 (R u53 Z3116 53) 57)⟩⟩⟩,⟨⟨⟨(R u68 Z171 68),Z3501,(R (R (R Z7169 u46 46) u64 64) u128 128),(R u68 Z171 68)⟩,⟨Z1120,Z4486,Z1120,Z1120⟩,⟨(R u53 Z1879 53),Z5295,(R u53 Z1879 53),(R u53 Z1879 53)⟩,⟨Z2675,Z6326,Z2675,Z2675⟩⟩,⟨⟨Z387,Z3733,(R Z7449 u46 46),Z387⟩,⟨Z1310,Z4666,Z1310,Z1310⟩,⟨Z2026,Z5569,Z2026,Z2026⟩,⟨(R u53 Z2819 53),Z6622,(R u53 Z2819 53),(R u53 Z2819 53)⟩⟩,⟨⟨(R (R (R Z648 u78 78) u79 79) u109 109),(R (R Z4054 u15 15) u79 79),Z7715,(R (R (R Z648 u78 78) u79 79) u109 109)⟩,⟨Z1474,(R (R Z4967 u15 15) u79 79),Z1474,Z1474⟩,⟨Z2235,(R Z5771 u106 106),Z2235,Z2235⟩,⟨(R u57 Z2955 57),(R (R Z6792 u64 64) u128 128),(R u57 Z2955 57),(R u57 Z2955 57)⟩⟩,⟨⟨(R u91 Z954 91),Z4188,(R u91 Z954 91),(R u91 Z954 91)⟩,⟨(R (R u32 Z1632 32) u64 64),(R (R Z5055 u15 15) u79 79),(R (R u32 Z1632 32) u64 64),(R (R u32 Z1632 32) u64 64)⟩,⟨Z2459,Z6018,Z2459,Z2459⟩,⟨(R Z3206 u128 128),(R (R Z7021 u64 64) u128 128),(R Z3206 u128 128),(R Z3206 u128 128)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3317,(R Z7064 u46 46),(R u65 Z26 65)⟩,⟨(R u68 Z1008 68),Z4257,(R u68 Z1008 68),(R u68 Z1008 68)⟩,⟨(R Z1760 u106 106),(R Z5156 u106 106),(R Z1760 u106 106),(R Z1760 u106 106)⟩,⟨(R Z2503 u128 128),Z6122,(R Z2503 u128 128),(R Z2503 u128 128)⟩⟩,⟨⟨(R u14 Z248 14),Z3595,(R Z7303 u46 46),(R u14 Z248 14)⟩,⟨Z1163,Z4550,Z1163,Z1163⟩,⟨Z1952,Z5368,Z1952,Z1952⟩,⟨(R u53 Z2724 53),(R (R Z6398 u64 64) u128 128),(R u53 Z2724 53),(R u53 Z2724 53)⟩⟩,⟨⟨Z464,Z3787,Z7486,Z464⟩,⟨Z1337,Z4708,Z1337,Z1337⟩,⟨(R u120 Z2072 120),Z5691,(R u120 Z2072 120),(R u120 Z2072 120)⟩,⟨(R u120 Z2904 120),(R (R Z6686 u64 64) u128 128),(R u120 Z2904 120),(R u120 Z2904 120)⟩⟩,⟨⟨(R u32 (R u14 Z774 14) 32),(R (R (R Z4091 u15 15) u79 79) u109 109),Z7760,(R u32 (R u14 Z774 14) 32)⟩,⟨(R u14 Z1508 14),(R (R Z5001 u15 15) u79 79),(R u14 Z1508 14),(R u14 Z1508 14)⟩,⟨Z2276,Z5814,Z2276,Z2276⟩,⟨(R u121 Z3036 121),(R Z6874 u46 46),(R u121 Z3036 121),(R u121 Z3036 121)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z64 65) 68),Z3373,(R Z7103 u46 46),(R u68 (R u65 Z64 65) 68)⟩,⟨(R u117 Z1065 117),Z4306,(R u117 Z1065 117),(R u117 Z1065 117)⟩,⟨Z1814,Z5201,Z1814,Z1814⟩,⟨Z2584,Z6194,Z2584,Z2584⟩⟩,⟨⟨Z317,Z3671,Z7362,Z317⟩,⟨(R u120 Z1212 120),(R Z4588 u106 106),(R u120 Z1212 120),(R u120 Z1212 120)⟩,⟨Z1973,Z5401,Z1973,Z1973⟩,⟨(R u117 Z2744 117),Z6466,(R u117 Z2744 117),(R u117 Z2744 117)⟩⟩,⟨⟨(R u4 Z551 4),Z3839,(R (R Z7587 u64 64) u128 128),(R u4 Z551 4)⟩,⟨(R u91 Z1388 91),(R (R Z4918 u15 15) u79 79),(R u91 Z1388 91),(R u91 Z1388 91)⟩,⟨(R Z2159 u46 46),Z5723,(R Z2159 u46 46),(R Z2159 u46 46)⟩,⟨(R u57 Z2927 57),(R (R Z6730 u64 64) u128 128),(R u57 Z2927 57),(R u57 Z2927 57)⟩⟩,⟨⟨Z869,(R (R Z4113 u15 15) u79 79),(R (R Z7807 u64 64) u128 128),Z869⟩,⟨Z1544,(R (R (R Z5019 u15 15) u79 79) u106 106),Z1544,Z1544⟩,⟨(R (R Z2395 u106 106) u109 109),Z5842,(R (R Z2395 u106 106) u109 109),(R (R Z2395 u106 106) u109 109)⟩,⟨Z3092,Z6917,Z3092,Z3092⟩⟩⟩,⟨⟨⟨(R u4 Z158 4),Z3430,(R Z7148 u46 46),(R u4 Z158 4)⟩,⟨Z1104,Z4414,Z1104,Z1104⟩,⟨(R u68 Z1851 68),Z5266,(R u68 Z1851 68),(R u68 Z1851 68)⟩,⟨Z2646,(R Z6278 u46 46),Z2646,Z2646⟩⟩,⟨⟨(R u4 Z352 4),Z3710,(R Z7407 u46 46),(R u4 Z352 4)⟩,⟨(R u121 (R u91 Z1276 91) 121),(R Z4625 u109 109),(R u121 (R u91 Z1276 91) 121),(R u121 (R u91 Z1276 91) 121)⟩,⟨Z2008,(R Z5545 u106 106),Z2008,Z2008⟩,⟨(R u120 (R u117 Z2781 117) 120),Z6546,(R u120 (R u117 Z2781 117) 120),(R u120 (R u117 Z2781 117) 120)⟩⟩,⟨⟨(R u68 Z589 68),Z3879,(R Z7674 u46 46),(R u68 Z589 68)⟩,⟨Z1435,(R (R Z4938 u15 15) u79 79),Z1435,Z1435⟩,⟨Z2220,Z5750,Z2220,Z2220⟩,⟨(R u121 Z2943 121),Z6770,(R u121 Z2943 121),(R u121 Z2943 121)⟩⟩,⟨⟨Z913,(R Z4149 u106 106),(R (R (R Z7845 u46 46) u64 64) u128 128),Z913⟩,⟨(R u32 Z1609 32),(R (R Z5037 u15 15) u79 79),(R u32 Z1609 32),(R u32 Z1609 32)⟩,⟨(R Z2426 u15 15),Z5974,(R Z2426 u15 15),(R Z2426 u15 15)⟩,⟨(R u121 (R u117 Z3142 117) 121),(R (R Z6991 u64 64) u128 128),(R u121 (R u117 Z3142 117) 121),(R u121 (R u117 Z3142 117) 121)⟩⟩⟩,⟨⟨⟨(R u1 Z176 1),Z3530,(R (R Z7187 u64 64) u128 128),(R u1 Z176 1)⟩,⟨Z1125,Z4502,Z1125,Z1125⟩,⟨(R u53 Z1887 53),Z5302,(R u53 Z1887 53),(R u53 Z1887 53)⟩,⟨(R Z2692 u56 56),Z6342,(R Z2692 u56 56),(R Z2692 u56 56)⟩⟩,⟨⟨(R u1 Z398 1),Z3739,Z7458,(R u1 Z398 1)⟩,⟨Z1316,Z4674,Z1316,Z1316⟩,⟨Z2030,Z5576,Z2030,Z2030⟩,⟨(R u120 (R u117 Z2833 117) 120),Z6634,(R u120 (R u117 Z2833 117) 120),(R u120 (R u117 Z2833 117) 120)⟩⟩,⟨⟨(R u14 Z653 14),(R (R Z4060 u15 15) u79 79),(R Z7723 u46 46),(R u14 Z653 14)⟩,⟨Z1479,(R (R (R Z4971 u15 15) u79 79) u109 109),Z1479,Z1479⟩,⟨Z2239,(R Z5780 u106 106),Z2239,Z2239⟩,⟨(R u121 Z2976 121),(R (R Z6817 u64 64) u128 128),(R u121 Z2976 121),(R u121 Z2976 121)⟩⟩,⟨⟨Z966,(R Z4214 u106 106),Z966,Z966⟩,⟨(R u65 Z1689 65),Z5074,(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨(R (R Z2475 u46 46) u64 64),Z6030,(R (R Z2475 u46 46) u64 64),(R (R Z2475 u46 46) u64 64)⟩,⟨Z3211,Z7028,Z3211,Z3211⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z13 1),(R Z3234 u64 64),(R (R Z7036 u64 64) u128 128),(R u1 Z13 1)⟩,⟨(R u4 Z980 4),Z4226,(R u4 Z980 4),(R u4 Z980 4)⟩,⟨(R u65 Z1703 65),Z5109,(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨Z2482,Z6074,Z2482,Z2482⟩⟩,⟨⟨(R u65 Z206 65),Z3540,(R (R Z7247 u64 64) u128 128),(R u65 Z206 65)⟩,⟨Z1134,Z4517,Z1134,Z1134⟩,⟨(R u117 Z1913 117),Z5311,(R u117 Z1913 117),(R u117 Z1913 117)⟩,⟨(R u120 Z2699 120),Z6358,(R u120 Z2699 120),(R u120 Z2699 120)⟩⟩,⟨⟨(R u65 Z422 65),Z3758,Z7469,(R u65 Z422 65)⟩,⟨Z1326,Z4688,Z1326,Z1326⟩,⟨(R Z2055 u56 56),(R (R Z5664 u106 106) u109 109),(R Z2055 u56 56),(R Z2055 u56 56)⟩,⟨(R u117 Z2844 117),(R (R Z6652 u64 64) u128 128),(R u117 Z2844 117),(R u117 Z2844 117)⟩⟩,⟨⟨(R u14 Z660 14),(R (R Z4077 u15 15) u79 79),Z7736,(R u14 Z660 14)⟩,⟨Z1497,(R (R Z4977 u15 15) u79 79),Z1497,Z1497⟩,⟨Z2245,(R Z5789 u109 109),Z2245,Z2245⟩,⟨Z2999,Z6843,Z2999,Z2999⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3331,Z7076,(R u65 Z31 65)⟩,⟨(R u68 Z1016 68),(R Z4273 u106 106),(R u68 Z1016 68),(R u68 Z1016 68)⟩,⟨Z1765,(R Z5166 u109 109),Z1765,Z1765⟩,⟨(R u57 (R u53 Z2518 53) 57),Z6142,(R u57 (R u53 Z2518 53) 57),(R u57 (R u53 Z2518 53) 57)⟩⟩,⟨⟨(R Z275 u78 78),Z3618,(R Z7328 u46 46),(R Z275 u78 78)⟩,⟨Z1176,(R (R Z4557 u106 106) u109 109),Z1176,Z1176⟩,⟨Z1961,(R Z5375 u106 106),Z1961,Z1961⟩,⟨(R u53 Z2731 53),Z6422,(R u53 Z2731 53),(R u53 Z2731 53)⟩⟩,⟨⟨(R (R Z491 u78 78) u106 106),Z3801,(R Z7508 u46 46),(R (R Z491 u78 78) u106 106)⟩,⟨(R u91 Z1369 91),(R (R Z4904 u15 15) u79 79),(R u91 Z1369 91),(R u91 Z1369 91)⟩,⟨(R u57 Z2086 57),Z5701,(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨(R (R u120 Z2910 120) u128 128),(R (R (R Z6700 u46 46) u64 64) u128 128),(R (R u120 Z2910 120) u128 128),(R (R u120 Z2910 120) u128 128)⟩⟩,⟨⟨(R (R Z809 u79 79) u96 96),(R (R Z4096 u15 15) u79 79),(R (R Z7768 u64 64) u128 128),(R (R Z809 u79 79) u96 96)⟩,⟨(R u32 Z1513 32),(R (R Z5006 u15 15) u79 79),(R u32 Z1513 32),(R u32 Z1513 32)⟩,⟨(R Z2290 u106 106),(R Z5821 u109 109),(R Z2290 u106 106),(R Z2290 u106 106)⟩,⟨(R u121 (R u91 Z3041 91) 121),Z6886,(R u121 (R u91 Z3041 91) 121),(R u121 (R u91 Z3041 91) 121)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z92 1) 4),Z3388,(R (R Z7117 u64 64) u128 128),(R u4 (R u1 Z92 1) 4)⟩,⟨Z1082,Z4374,Z1082,Z1082⟩,⟨(R u4 Z1822 4),Z5232,(R u4 Z1822 4),(R u4 Z1822 4)⟩,⟨Z2606,Z6222,Z2606,Z2606⟩⟩,⟨⟨(R Z332 u79 79),Z3682,(R Z7373 u46 46),(R Z332 u79 79)⟩,⟨(R Z1229 u96 96),Z4598,(R Z1229 u96 96),(R Z1229 u96 96)⟩,⟨Z1982,Z5411,Z1982,Z1982⟩,⟨(R u117 Z2750 117),(R (R Z6490 u64 64) u128 128),(R u117 Z2750 117),(R u117 Z2750 117)⟩⟩,⟨⟨(R u4 Z561 4),Z3859,(R (R (R Z7629 u46 46) u64 64) u128 128),(R u4 Z561 4)⟩,⟨(R u91 Z1393 91),(R (R Z4925 u15 15) u79 79),(R u91 Z1393 91),(R u91 Z1393 91)⟩,⟨Z2190,(R Z5729 u109 109),Z2190,Z2190⟩,⟨(R u121 Z2932 121),Z6739,(R u121 Z2932 121),(R u121 Z2932 121)⟩⟩,⟨⟨Z885,(R (R Z4118 u15 15) u79 79),(R (R Z7822 u64 64) u128 128),Z885⟩,⟨(R (R Z1552 u78 78) u96 96),(R (R Z5024 u15 15) u79 79),(R (R Z1552 u78 78) u96 96),(R (R Z1552 u78 78) u96 96)⟩,⟨(R (R Z2400 u78 78) u106 106),Z5856,(R (R Z2400 u78 78) u106 106),(R (R Z2400 u78 78) u106 106)⟩,⟨(R Z3100 u128 128),Z6940,(R Z3100 u128 128),(R Z3100 u128 128)⟩⟩⟩,⟨⟨⟨(R u68 Z164 68),Z3458,(R Z7159 u46 46),(R u68 Z164 68)⟩,⟨Z1113,(R Z4473 u106 106),Z1113,Z1113⟩,⟨(R u68 Z1860 68),(R Z5276 u106 106),(R u68 Z1860 68),(R u68 Z1860 68)⟩,⟨Z2661,Z6294,Z2661,Z2661⟩⟩,⟨⟨(R u68 Z367 68),Z3719,Z7431,(R u68 Z367 68)⟩,⟨Z1290,(R Z4642 u109 109),Z1290,Z1290⟩,⟨Z2016,Z5556,Z2016,Z2016⟩,⟨(R u117 Z2786 117),(R (R Z6566 u64 64) u128 128),(R u117 Z2786 117),(R u117 Z2786 117)⟩⟩,⟨⟨(R u14 Z606 14),Z3884,(R (R Z7687 u64 64) u128 128),(R u14 Z606 14)⟩,⟨Z1453,(R (R (R Z4944 u15 15) u79 79) u109 109),Z1453,Z1453⟩,⟨Z2225,(R Z5756 u106 106),Z2225,Z2225⟩,⟨(R u57 Z2948 57),(R (R Z6778 u64 64) u128 128),(R u57 Z2948 57),(R u57 Z2948 57)⟩⟩,⟨⟨Z924,Z4165,Z924,Z924⟩,⟨(R u32 Z1618 32),(R (R Z5044 u15 15) u79 79),(R u32 Z1618 32),(R u32 Z1618 32)⟩,⟨(R Z2448 u109 109),Z5994,(R Z2448 u109 109),(R Z2448 u109 109)⟩,⟨(R (R Z3181 u46 46) u64 64),Z7009,(R (R Z3181 u46 46) u64 64),(R (R Z3181 u46 46) u64 64)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3256,Z7053,(R u1 Z18 1)⟩,⟨(R u4 Z987 4),Z4242,(R u4 Z987 4),(R u4 Z987 4)⟩,⟨Z1720,Z5131,Z1720,Z1720⟩,⟨Z2489,Z6090,Z2489,Z2489⟩⟩,⟨⟨(R u65 Z213 65),Z3568,Z7293,(R u65 Z213 65)⟩,⟨Z1151,Z4526,Z1151,Z1151⟩,⟨Z1937,Z5334,Z1937,Z1937⟩,⟨Z2706,Z6372,Z2706,Z2706⟩⟩,⟨⟨(R u65 Z430 65),Z3775,Z7474,(R u65 Z430 65)⟩,⟨Z1330,Z4692,Z1330,Z1330⟩,⟨(R u120 Z2062 120),Z5679,(R u120 Z2062 120),(R u120 Z2062 120)⟩,⟨(R u117 Z2848 117),Z6666,(R u117 Z2848 117),(R u117 Z2848 117)⟩⟩,⟨⟨(R u14 Z669 14),(R (R (R Z4082 u15 15) u79 79) u106 106),Z7751,(R u14 Z669 14)⟩,⟨(R u32 Z1501 32),(R (R Z4993 u15 15) u79 79),(R u32 Z1501 32),(R u32 Z1501 32)⟩,⟨Z2258,(R Z5795 u109 109),Z2258,Z2258⟩,⟨(R u57 Z3010 57),(R (R Z6855 u64 64) u128 128),(R u57 Z3010 57),(R u57 Z3010 57)⟩⟩⟩,⟨⟨⟨Z35,Z3341,(R (R Z7081 u64 64) u128 128),Z35⟩,⟨(R u53 Z1038 53),(R Z4282 u109 109),(R u53 Z1038 53),(R u53 Z1038 53)⟩,⟨Z1788,Z5181,Z1788,Z1788⟩,⟨(R u121 (R u117 Z2551 117) 121),Z6158,(R u121 (R u117 Z2551 117) 121),(R u121 (R u117 Z2551 117) 121)⟩⟩,⟨⟨(R Z280 u78 78),Z3635,(R (R Z7342 u64 64) u128 128),(R Z280 u78 78)⟩,⟨Z1180,(R Z4568 u106 106),Z1180,Z1180⟩,⟨Z1966,(R Z5381 u106 106),Z1966,Z1966⟩,⟨(R u117 Z2737 117),Z6442,(R u117 Z2737 117),(R u117 Z2737 117)⟩⟩,⟨⟨(R Z515 u15 15),Z3808,Z7528,(R Z515 u15 15)⟩,⟨(R u91 Z1374 91),(R (R Z4910 u15 15) u79 79),(R u91 Z1374 91),(R u91 Z1374 91)⟩,⟨(R u121 Z2125 121),(R (R Z5709 u106 106) u109 109),(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨(R u57 Z2917 57),(R (R Z6710 u64 64) u128 128),(R u57 Z2917 57),(R u57 Z2917 57)⟩⟩,⟨⟨(R u1 Z825 1),(R (R Z4101 u15 15) u79 79),(R (R (R Z7793 u46 46) u64 64) u128 128),(R u1 Z825 1)⟩,⟨(R u14 Z1517 14),(R (R Z5011 u15 15) u79 79),(R u14 Z1517 14),(R u14 Z1517 14)⟩,⟨(R Z2294 u106 106),(R Z5827 u109 109),(R Z2294 u106 106),(R Z2294 u106 106)⟩,⟨(R Z3073 u64 64),(R Z6897 u46 46),(R Z3073 u64 64),(R Z3073 u64 64)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z118 65) 68),Z3415,Z7128,(R u68 (R u65 Z118 65) 68)⟩,⟨Z1093,(R Z4390 u109 109),Z1093,Z1093⟩,⟨(R u4 Z1831 4),Z5255,(R u4 Z1831 4),(R u4 Z1831 4)⟩,⟨Z2611,Z6234,Z2611,Z2611⟩⟩,⟨⟨(R u4 Z339 4),Z3689,(R Z7384 u46 46),(R u4 Z339 4)⟩,⟨(R u57 Z1253 57),Z4610,(R u57 Z1253 57),(R u57 Z1253 57)⟩,⟨Z1995,Z5525,Z1995,Z1995⟩,⟨(R u53 Z2758 53),(R Z6518 u46 46),(R u53 Z2758 53),(R u53 Z2758 53)⟩⟩,⟨⟨(R u68 Z574 68),Z3868,Z7649,(R u68 Z574 68)⟩,⟨(R u32 Z1413 32),(R (R (R Z4929 u15 15) u79 79) u109 109),(R u32 Z1413 32),(R u32 Z1413 32)⟩,⟨Z2198,Z5733,Z2198,Z2198⟩,⟨(R u121 Z2936 121),(R Z6744 u46 46),(R u121 Z2936 121),(R u121 Z2936 121)⟩⟩,⟨⟨Z897,Z4126,(R (R Z7831 u64 64) u128 128),Z897⟩,⟨(R u32 Z1562 32),(R (R (R Z5029 u15 15) u79 79) u109 109),(R u32 Z1562 32),(R u32 Z1562 32)⟩,⟨Z2404,Z5867,Z2404,Z2404⟩,⟨(R Z3104 u128 128),(R Z6967 u46 46),(R Z3104 u128 128),(R Z3104 u128 128)⟩⟩⟩,⟨⟨⟨(R u68 Z168 68),Z3495,(R Z7163 u46 46),(R u68 Z168 68)⟩,⟨Z1117,(R Z4482 u109 109),Z1117,Z1117⟩,⟨Z1871,(R Z5285 u109 109),Z1871,Z1871⟩,⟨Z2668,Z6310,Z2668,Z2668⟩⟩,⟨⟨(R u68 Z377 68),Z3727,(R (R Z7443 u64 64) u128 128),(R u68 Z377 68)⟩,⟨Z1300,Z4652,Z1300,Z1300⟩,⟨Z2023,(R Z5564 u109 109),Z2023,Z2023⟩,⟨Z2806,(R (R Z6598 u64 64) u128 128),Z2806,Z2806⟩⟩,⟨⟨(R Z625 u15 15),Z3926,(R Z7708 u46 46),(R Z625 u15 15)⟩,⟨Z1471,(R (R Z4949 u15 15) u79 79),Z1471,Z1471⟩,⟨Z2232,(R (R Z5765 u106 106) u109 109),Z2232,Z2232⟩,⟨(R u57 Z2952 57),Z6788,(R u57 Z2952 57),(R u57 Z2952 57)⟩⟩,⟨⟨(R Z942 u27 27),Z4182,(R Z942 u27 27),(R Z942 u27 27)⟩,⟨(R (R u32 Z1628 32) u64 64),(R (R Z5049 u15 15) u79 79),(R (R u32 Z1628 32) u64 64),(R (R u32 Z1628 32) u64 64)⟩,⟨(R Z2452 u79 79),Z6006,(R Z2452 u79 79),(R Z2452 u79 79)⟩,⟨Z3203,(R (R Z7015 u64 64) u128 128),Z3203,Z3203⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R Z3260 u128 128),Z7061,(R u65 Z23 65)⟩,⟨(R u68 Z1002 68),Z4249,(R u68 Z1002 68),(R u68 Z1002 68)⟩,⟨Z1734,Z5147,Z1734,Z1734⟩,⟨Z2498,Z6106,Z2498,Z2498⟩⟩,⟨⟨Z225,Z3591,Z7300,Z225⟩,⟨Z1160,Z4542,Z1160,Z1160⟩,⟨(R Z1949 u46 46),Z5356,(R Z1949 u46 46),(R Z1949 u46 46)⟩,⟨Z2716,(R Z6386 u46 46),Z2716,Z2716⟩⟩,⟨⟨(R u14 Z452 14),Z3782,(R (R Z7482 u64 64) u128 128),(R u14 Z452 14)⟩,⟨Z1334,Z4705,Z1334,Z1334⟩,⟨(R u120 Z2068 120),(R Z5685 u109 109),(R u120 Z2068 120),(R u120 Z2068 120)⟩,⟨(R u120 Z2897 120),Z6678,(R u120 Z2897 120),(R u120 Z2897 120)⟩⟩,⟨⟨(R (R u14 Z678 14) u46 46),(R (R Z4088 u15 15) u79 79),Z7756,(R (R u14 Z678 14) u46 46)⟩,⟨Z1505,(R (R Z4997 u15 15) u79 79),Z1505,Z1505⟩,⟨Z2273,Z5802,Z2273,Z2273⟩,⟨(R u121 Z3027 121),(R (R Z6868 u64 64) u128 128),(R u121 Z3027 121),(R u121 Z3027 121)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z39 1) 4),Z3355,(R (R Z7094 u64 64) u128 128),(R u4 (R u1 Z39 1) 4)⟩,⟨(R u117 Z1059 117),Z4294,(R u117 Z1059 117),(R u117 Z1059 117)⟩,⟨Z1802,Z5191,Z1802,Z1802⟩,⟨Z2579,Z6174,Z2579,Z2579⟩⟩,⟨⟨(R Z303 u15 15),Z3647,(R Z7358 u46 46),(R Z303 u15 15)⟩,⟨(R u32 Z1184 32),(R Z4582 u106 106),(R u32 Z1184 32),(R u32 Z1184 32)⟩,⟨Z1970,(R Z5390 u109 109),Z1970,Z1970⟩,⟨(R u117 Z2741 117),Z6454,(R u117 Z2741 117),(R u117 Z2741 117)⟩⟩,⟨⟨(R Z541 u79 79),Z3833,(R (R Z7565 u64 64) u128 128),(R Z541 u79 79)⟩,⟨(R u91 Z1381 91),(R (R Z4914 u15 15) u79 79),(R u91 Z1381 91),(R u91 Z1381 91)⟩,⟨Z2151,Z5718,Z2151,Z2151⟩,⟨(R u57 Z2921 57),Z6722,(R u57 Z2921 57),(R u57 Z2921 57)⟩⟩,⟨⟨(R u65 Z849 65),(R (R Z4109 u15 15) u79 79),Z7800,(R u65 Z849 65)⟩,⟨Z1531,(R (R (R Z5015 u15 15) u79 79) u106 106),Z1531,Z1531⟩,⟨(R Z2320 u46 46),(R Z5837 u109 109),(R Z2320 u46 46),(R Z2320 u46 46)⟩,⟨Z3086,Z6907,Z3086,Z3086⟩⟩⟩,⟨⟨⟨(R u4 Z153 4),Z3425,(R Z7141 u46 46),(R u4 Z153 4)⟩,⟨Z1101,Z4400,Z1101,Z1101⟩,⟨(R u4 Z1837 4),Z5262,(R u4 Z1837 4),(R u4 Z1837 4)⟩,⟨Z2635,Z6266,Z2635,Z2635⟩⟩,⟨⟨(R u4 Z346 4),Z3696,(R Z7392 u46 46),(R u4 Z346 4)⟩,⟨(R u121 Z1270 121),Z4620,(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨Z2004,Z5539,Z2004,Z2004⟩,⟨(R u53 Z2762 53),Z6538,(R u53 Z2762 53),(R u53 Z2762 53)⟩⟩,⟨⟨(R u68 Z583 68),Z3876,(R Z7663 u46 46),(R u68 Z583 68)⟩,⟨(R u91 Z1424 91),(R (R Z4934 u15 15) u79 79),(R u91 Z1424 91),(R u91 Z1424 91)⟩,⟨Z2216,Z5744,Z2216,Z2216⟩,⟨(R u121 Z2940 121),(R (R Z6763 u64 64) u128 128),(R u121 Z2940 121),(R u121 Z2940 121)⟩⟩,⟨⟨Z905,Z4141,(R (R (R Z7839 u46 46) u64 64) u128 128),Z905⟩,⟨Z1594,(R (R (R Z5034 u15 15) u79 79) u109 109),Z1594,Z1594⟩,⟨Z2413,Z5962,Z2413,Z2413⟩,⟨(R u57 (R u53 Z3122 53) 57),Z6985,(R u57 (R u53 Z3122 53) 57),(R u57 (R u53 Z3122 53) 57)⟩⟩⟩,⟨⟨⟨(R u68 Z172 68),Z3503,(R (R Z7171 u64 64) u128 128),(R u68 Z172 68)⟩,⟨Z1122,Z4489,Z1122,Z1122⟩,⟨(R u53 Z1881 53),Z5296,(R u53 Z1881 53),(R u53 Z1881 53)⟩,⟨Z2680,Z6330,Z2680,Z2680⟩⟩,⟨⟨(R u1 Z389 1),Z3735,Z7450,(R u1 Z389 1)⟩,⟨Z1311,Z4668,Z1311,Z1311⟩,⟨Z2027,Z5570,Z2027,Z2027⟩,⟨(R u53 Z2820 53),(R (R Z6626 u64 64) u128 128),(R u53 Z2820 53),(R u53 Z2820 53)⟩⟩,⟨⟨(R (R (R Z649 u78 78) u79 79) u109 109),(R (R Z4056 u15 15) u79 79),(R (R Z7717 u64 64) u128 128),(R (R (R Z649 u78 78) u79 79) u109 109)⟩,⟨Z1475,(R (R Z4968 u15 15) u79 79),Z1475,Z1475⟩,⟨Z2236,(R Z5773 u106 106),Z2236,Z2236⟩,⟨(R u57 Z2956 57),(R (R Z6805 u64 64) u128 128),(R u57 Z2956 57),(R u57 Z2956 57)⟩⟩,⟨⟨Z956,Z4190,Z956,Z956⟩,⟨Z1659,(R (R Z5056 u15 15) u79 79),Z1659,Z1659⟩,⟨Z2461,Z6022,Z2461,Z2461⟩,⟨(R Z3207 u128 128),(R Z7023 u46 46),(R Z3207 u128 128),(R Z3207 u128 128)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3319,(R (R Z7067 u64 64) u128 128),(R u65 Z27 65)⟩,⟨(R u68 Z1010 68),Z4258,(R u68 Z1010 68),(R u68 Z1010 68)⟩,⟨Z1761,(R Z5157 u109 109),Z1761,Z1761⟩,⟨(R Z2504 u128 128),Z6126,(R Z2504 u128 128),(R Z2504 u128 128)⟩⟩,⟨⟨Z251,Z3596,Z7304,Z251⟩,⟨Z1165,Z4552,Z1165,Z1165⟩,⟨Z1954,Z5370,Z1954,Z1954⟩,⟨(R u53 Z2725 53),(R (R Z6400 u64 64) u128 128),(R u53 Z2725 53),(R u53 Z2725 53)⟩⟩,⟨⟨Z469,Z3789,(R (R Z7487 u64 64) u128 128),Z469⟩,⟨Z1338,Z4722,Z1338,Z1338⟩,⟨(R u120 Z2073 120),Z5692,(R u120 Z2073 120),(R u120 Z2073 120)⟩,⟨(R (R u120 Z2906 120) u128 128),(R (R Z6688 u64 64) u128 128),(R (R u120 Z2906 120) u128 128),(R (R u120 Z2906 120) u128 128)⟩⟩,⟨⟨(R (R (R Z805 u78 78) u79 79) u96 96),(R (R (R Z4092 u15 15) u79 79) u109 109),(R (R Z7762 u64 64) u128 128),(R (R (R Z805 u78 78) u79 79) u96 96)⟩,⟨Z1509,(R (R (R Z5002 u15 15) u79 79) u106 106),Z1509,Z1509⟩,⟨Z2278,Z5815,Z2278,Z2278⟩,⟨(R u121 Z3037 121),(R (R Z6877 u64 64) u128 128),(R u121 Z3037 121),(R u121 Z3037 121)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z65 65) 68),Z3382,(R (R Z7106 u64 64) u128 128),(R u68 (R u65 Z65 65) 68)⟩,⟨(R u117 Z1067 117),Z4308,(R u117 Z1067 117),(R u117 Z1067 117)⟩,⟨Z1815,Z5207,Z1815,Z1815⟩,⟨Z2585,Z6206,Z2585,Z2585⟩⟩,⟨⟨Z323,Z3674,Z7364,Z323⟩,⟨(R u120 Z1215 120),(R Z4589 u109 109),(R u120 Z1215 120),(R u120 Z1215 120)⟩,⟨Z1974,Z5402,Z1974,Z1974⟩,⟨(R u117 Z2745 117),Z6470,(R u117 Z2745 117),(R u117 Z2745 117)⟩⟩,⟨⟨(R u4 Z554 4),Z3840,Z7594,(R u4 Z554 4)⟩,⟨(R u91 Z1389 91),(R (R Z4919 u15 15) u79 79),(R u91 Z1389 91),(R u91 Z1389 91)⟩,⟨Z2160,Z5724,Z2160,Z2160⟩,⟨(R u57 Z2928 57),Z6732,(R u57 Z2928 57),(R u57 Z2928 57)⟩⟩,⟨⟨Z871,(R (R Z4114 u15 15) u79 79),(R Z7812 u46 46),Z871⟩,⟨(R (R Z1547 u78 78) u96 96),(R (R (R Z5020 u15 15) u79 79) u106 106),(R (R Z1547 u78 78) u96 96),(R (R Z1547 u78 78) u96 96)⟩,⟨(R (R (R Z2396 u78 78) u106 106) u109 109),Z5845,(R (R (R Z2396 u78 78) u106 106) u109 109),(R (R (R Z2396 u78 78) u106 106) u109 109)⟩,⟨Z3093,Z6919,Z3093,Z3093⟩⟩⟩,⟨⟨⟨(R u68 Z160 68),Z3443,(R (R Z7151 u64 64) u128 128),(R u68 Z160 68)⟩,⟨Z1105,Z4416,Z1105,Z1105⟩,⟨(R u68 Z1853 68),(R Z5268 u106 106),(R u68 Z1853 68),(R u68 Z1853 68)⟩,⟨Z2649,Z6282,Z2649,Z2649⟩⟩,⟨⟨(R u4 Z353 4),Z3712,Z7408,(R u4 Z353 4)⟩,⟨(R u121 (R u91 Z1277 91) 121),(R Z4626 u109 109),(R u121 (R u91 Z1277 91) 121),(R u121 (R u91 Z1277 91) 121)⟩,⟨Z2010,(R Z5548 u106 106),Z2010,Z2010⟩,⟨(R u120 (R u117 Z2782 117) 120),Z6550,(R u120 (R u117 Z2782 117) 120),(R u120 (R u117 Z2782 117) 120)⟩⟩,⟨⟨(R u68 Z590 68),Z3880,(R (R Z7677 u64 64) u128 128),(R u68 Z590 68)⟩,⟨Z1436,(R (R Z4940 u15 15) u79 79),Z1436,Z1436⟩,⟨Z2221,Z5751,Z2221,Z2221⟩,⟨(R u121 Z2944 121),Z6772,(R u121 Z2944 121),(R u121 Z2944 121)⟩⟩,⟨⟨Z914,(R Z4150 u106 106),(R (R Z7847 u64 64) u128 128),Z914⟩,⟨(R u32 Z1611 32),(R (R Z5039 u15 15) u79 79),(R u32 Z1611 32),(R u32 Z1611 32)⟩,⟨Z2432,Z5978,Z2432,Z2432⟩,⟨(R u121 (R u117 Z3149 117) 121),Z6998,(R u121 (R u117 Z3149 117) 121),(R u121 (R u117 Z3149 117) 121)⟩⟩⟩,⟨⟨⟨(R u1 Z180 1),Z3531,Z7197,(R u1 Z180 1)⟩,⟨Z1126,Z4506,Z1126,Z1126⟩,⟨(R u117 Z1900 117),Z5304,(R u117 Z1900 117),(R u117 Z1900 117)⟩,⟨(R u120 Z2693 120),(R (R Z6346 u64 64) u128 128),(R u120 Z2693 120),(R u120 Z2693 120)⟩⟩,⟨⟨(R u1 Z404 1),Z3741,(R (R Z7460 u64 64) u128 128),(R u1 Z404 1)⟩,⟨Z1317,Z4676,Z1317,Z1317⟩,⟨Z2032,Z5579,Z2032,Z2032⟩,⟨(R u120 (R u117 Z2834 117) 120),(R Z6638 u46 46),(R u120 (R u117 Z2834 117) 120),(R u120 (R u117 Z2834 117) 120)⟩⟩,⟨⟨(R u14 Z654 14),(R (R Z4066 u15 15) u79 79),(R (R Z7726 u64 64) u128 128),(R u14 Z654 14)⟩,⟨Z1481,(R (R Z4972 u15 15) u79 79),Z1481,Z1481⟩,⟨Z2240,(R Z5781 u106 106),Z2240,Z2240⟩,⟨(R u121 Z2977 121),Z6818,(R u121 Z2977 121),(R u121 Z2977 121)⟩⟩,⟨⟨Z970,Z4218,Z970,Z970⟩,⟨(R u65 Z1692 65),(R Z5080 u109 109),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R (R Z2477 u46 46) u64 64),Z6034,(R (R Z2477 u46 46) u64 64),(R (R Z2477 u46 46) u64 64)⟩,⟨Z3230,(R (R Z7030 u64 64) u128 128),Z3230,Z3230⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z14 1),(R Z3235 u64 64),Z7038,(R u1 Z14 1)⟩,⟨(R u4 Z982 4),Z4230,(R u4 Z982 4),(R u4 Z982 4)⟩,⟨Z1706,Z5113,Z1706,Z1706⟩,⟨Z2484,Z6078,Z2484,Z2484⟩⟩,⟨⟨(R u65 Z207 65),Z3550,(R (R Z7256 u64 64) u128 128),(R u65 Z207 65)⟩,⟨Z1135,Z4518,Z1135,Z1135⟩,⟨(R Z1919 u109 109),Z5312,(R Z1919 u109 109),(R Z1919 u109 109)⟩,⟨(R u120 Z2703 120),Z6362,(R u120 Z2703 120),(R u120 Z2703 120)⟩⟩,⟨⟨(R u65 Z424 65),Z3759,(R Z7470 u46 46),(R u65 Z424 65)⟩,⟨Z1327,Z4689,Z1327,Z1327⟩,⟨(R Z2056 u56 56),(R Z5671 u106 106),(R Z2056 u56 56),(R Z2056 u56 56)⟩,⟨(R u117 Z2845 117),Z6654,(R u117 Z2845 117),(R u117 Z2845 117)⟩⟩,⟨⟨(R u14 Z663 14),(R (R Z4078 u15 15) u79 79),(R (R Z7740 u64 64) u128 128),(R u14 Z663 14)⟩,⟨Z1498,(R (R Z4978 u15 15) u79 79),Z1498,Z1498⟩,⟨Z2248,(R Z5790 u109 109),Z2248,Z2248⟩,⟨(R u57 Z3000 57),(R Z6844 u46 46),(R u57 Z3000 57),(R u57 Z3000 57)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3333,Z7077,(R u65 Z32 65)⟩,⟨Z1023,(R Z4274 u106 106),Z1023,Z1023⟩,⟨Z1777,(R Z5171 u109 109),Z1777,Z1777⟩,⟨(R u121 (R u117 Z2538 117) 121),Z6146,(R u121 (R u117 Z2538 117) 121),(R u121 (R u117 Z2538 117) 121)⟩⟩,⟨⟨(R Z276 u78 78),Z3619,(R (R Z7331 u64 64) u128 128),(R Z276 u78 78)⟩,⟨Z1177,(R (R Z4558 u106 106) u109 109),Z1177,Z1177⟩,⟨Z1963,(R Z5376 u106 106),Z1963,Z1963⟩,⟨(R u53 Z2732 53),Z6430,(R u53 Z2732 53),(R u53 Z2732 53)⟩⟩,⟨⟨(R (R Z492 u78 78) u106 106),Z3803,(R (R Z7511 u64 64) u128 128),(R (R Z492 u78 78) u106 106)⟩,⟨(R u91 Z1370 91),(R (R Z4905 u15 15) u79 79),(R u91 Z1370 91),(R u91 Z1370 91)⟩,⟨(R u57 Z2089 57),Z5706,(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨(R (R u120 Z2911 120) u128 128),Z6702,(R (R u120 Z2911 120) u128 128),(R (R u120 Z2911 120) u128 128)⟩⟩,⟨⟨(R (R Z810 u78 78) u96 96),(R (R Z4097 u15 15) u79 79),(R (R Z7775 u64 64) u128 128),(R (R Z810 u78 78) u96 96)⟩,⟨(R u32 (R u14 Z1514 14) 32),(R (R Z5007 u15 15) u79 79),(R u32 (R u14 Z1514 14) 32),(R u32 (R u14 Z1514 14) 32)⟩,⟨(R Z2291 u106 106),(R Z5822 u109 109),(R Z2291 u106 106),(R Z2291 u106 106)⟩,⟨Z3052,Z6888,Z3052,Z3052⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z115 65) 68),Z3390,Z7123,(R u68 (R u65 Z115 65) 68)⟩,⟨Z1087,Z4378,Z1087,Z1087⟩,⟨(R u4 Z1825 4),Z5233,(R u4 Z1825 4),(R u4 Z1825 4)⟩,⟨Z2607,Z6226,Z2607,Z2607⟩⟩,⟨⟨(R Z333 u79 79),Z3683,(R (R Z7376 u64 64) u128 128),(R Z333 u79 79)⟩,⟨Z1235,Z4600,Z1235,Z1235⟩,⟨Z1984,Z5416,Z1984,Z1984⟩,⟨(R u117 Z2751 117),(R (R Z6492 u64 64) u128 128),(R u117 Z2751 117),(R u117 Z2751 117)⟩⟩,⟨⟨(R u4 Z563 4),Z3860,(R Z7639 u46 46),(R u4 Z563 4)⟩,⟨Z1394,(R (R Z4926 u15 15) u79 79),Z1394,Z1394⟩,⟨Z2194,(R Z5730 u109 109),Z2194,Z2194⟩,⟨(R u121 Z2933 121),Z6740,(R u121 Z2933 121),(R u121 Z2933 121)⟩⟩,⟨⟨Z887,(R (R Z4119 u15 15) u79 79),Z7824,Z887⟩,⟨Z1553,(R (R Z5026 u15 15) u79 79),Z1553,Z1553⟩,⟨Z2401,Z5861,Z2401,Z2401⟩,⟨(R Z3101 u128 128),(R Z6942 u46 46),(R Z3101 u128 128),(R Z3101 u128 128)⟩⟩⟩,⟨⟨⟨(R u68 Z165 68),Z3488,Z7160,(R u68 Z165 68)⟩,⟨Z1114,(R Z4474 u106 106),Z1114,Z1114⟩,⟨(R u68 Z1862 68),(R Z5277 u109 109),(R u68 Z1862 68),(R u68 Z1862 68)⟩,⟨Z2663,Z6298,Z2663,Z2663⟩⟩,⟨⟨(R u68 Z371 68),Z3721,(R (R Z7433 u64 64) u128 128),(R u68 Z371 68)⟩,⟨Z1291,(R Z4644 u109 109),Z1291,Z1291⟩,⟨Z2018,Z5557,Z2018,Z2018⟩,⟨(R u117 Z2787 117),(R (R Z6568 u64 64) u128 128),(R u117 Z2787 117),(R u117 Z2787 117)⟩⟩,⟨⟨(R u14 Z608 14),Z3885,Z7694,(R u14 Z608 14)⟩,⟨Z1464,(R (R Z4945 u15 15) u79 79),Z1464,Z1464⟩,⟨Z2226,(R Z5758 u106 106),Z2226,Z2226⟩,⟨(R u57 Z2949 57),Z6783,(R u57 Z2949 57),(R u57 Z2949 57)⟩⟩,⟨⟨(R Z938 u27 27),Z4166,(R Z938 u27 27),(R Z938 u27 27)⟩,⟨(R u32 Z1620 32),(R (R Z5045 u15 15) u79 79),(R u32 Z1620 32),(R u32 Z1620 32)⟩,⟨(R (R Z2449 u79 79) u109 109),Z5998,(R (R Z2449 u79 79) u109 109),(R (R Z2449 u79 79) u109 109)⟩,⟨(R (R Z3182 u46 46) u64 64),Z7010,(R (R Z3182 u46 46) u64 64),(R (R Z3182 u46 46) u64 64)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3257,Z7057,(R u65 Z20 65)⟩,⟨(R u4 Z989 4),Z4243,(R u4 Z989 4),(R u4 Z989 4)⟩,⟨Z1723,Z5137,Z1723,Z1723⟩,⟨Z2491,Z6094,Z2491,Z2491⟩⟩,⟨⟨(R u65 Z214 65),Z3570,Z7294,(R u65 Z214 65)⟩,⟨Z1153,Z4529,Z1153,Z1153⟩,⟨(R Z1945 u46 46),Z5338,(R Z1945 u46 46),(R Z1945 u46 46)⟩,⟨Z2707,Z6374,Z2707,Z2707⟩⟩,⟨⟨(R u65 Z431 65),Z3776,(R (R Z7478 u64 64) u128 128),(R u65 Z431 65)⟩,⟨Z1331,Z4698,Z1331,Z1331⟩,⟨(R u120 Z2064 120),(R Z5680 u109 109),(R u120 Z2064 120),(R u120 Z2064 120)⟩,⟨(R u120 Z2891 120),(R (R Z6670 u64 64) u128 128),(R u120 Z2891 120),(R u120 Z2891 120)⟩⟩,⟨⟨(R (R u14 Z675 14) u46 46),(R (R (R Z4083 u15 15) u79 79) u106 106),(R (R Z7753 u64 64) u128 128),(R (R u14 Z675 14) u46 46)⟩,⟨(R u32 Z1502 32),(R (R (R Z4994 u15 15) u79 79) u109 109),(R u32 Z1502 32),(R u32 Z1502 32)⟩,⟨Z2264,Z5796,Z2264,Z2264⟩,⟨(R u57 Z3011 57),(R Z6859 u46 46),(R u57 Z3011 57),(R u57 Z3011 57)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z36 1) 4),Z3351,Z7083,(R u4 (R u1 Z36 1) 4)⟩,⟨(R u117 Z1053 117),Z4286,(R u117 Z1053 117),(R u117 Z1053 117)⟩,⟨Z1789,Z5182,Z1789,Z1789⟩,⟨Z2560,Z6162,Z2560,Z2560⟩⟩,⟨⟨Z281,Z3642,(R Z7349 u46 46),Z281⟩,⟨Z1181,(R Z4570 u106 106),Z1181,Z1181⟩,⟨Z1967,(R Z5382 u109 109),Z1967,Z1967⟩,⟨(R u117 Z2738 117),(R (R Z6446 u64 64) u128 128),(R u117 Z2738 117),(R u117 Z2738 117)⟩⟩,⟨⟨Z523,Z3809,(R (R Z7530 u64 64) u128 128),Z523⟩,⟨(R u91 Z1375 91),(R (R (R Z4911 u15 15) u79 79) u106 106),(R u91 Z1375 91),(R u91 Z1375 91)⟩,⟨(R (R Z2131 u106 106) u109 109),(R Z5714 u106 106),(R (R Z2131 u106 106) u109 109),(R (R Z2131 u106 106) u109 109)⟩,⟨(R u57 Z2918 57),(R (R Z6712 u64 64) u128 128),(R u57 Z2918 57),(R u57 Z2918 57)⟩⟩,⟨⟨(R u65 Z840 65),(R (R Z4102 u15 15) u79 79),(R (R Z7795 u64 64) u128 128),(R u65 Z840 65)⟩,⟨Z1518,(R (R (R Z5012 u15 15) u79 79) u106 106),Z1518,Z1518⟩,⟨(R Z2316 u46 46),(R Z5830 u109 109),(R Z2316 u46 46),(R Z2316 u46 46)⟩,⟨(R Z3074 u64 64),Z6898,(R Z3074 u64 64),(R Z3074 u64 64)⟩⟩⟩,⟨⟨⟨(R u4 Z144 4),Z3417,(R Z7133 u46 46),(R u4 Z144 4)⟩,⟨Z1097,Z4394,Z1097,Z1097⟩,⟨(R u4 Z1833 4),Z5257,(R u4 Z1833 4),(R u4 Z1833 4)⟩,⟨Z2613,Z6238,Z2613,Z2613⟩⟩,⟨⟨(R u4 Z340 4),Z3690,(R (R Z7387 u64 64) u128 128),(R u4 Z340 4)⟩,⟨(R u57 Z1254 57),Z4612,(R u57 Z1254 57),(R u57 Z1254 57)⟩,⟨Z1998,Z5526,Z1998,Z1998⟩,⟨(R u53 Z2759 53),Z6526,(R u53 Z2759 53),(R u53 Z2759 53)⟩⟩,⟨⟨(R u68 Z577 68),Z3873,(R (R Z7651 u64 64) u128 128),(R u68 Z577 68)⟩,⟨(R Z1418 u27 27),(R (R Z4930 u15 15) u79 79),(R Z1418 u27 27),(R Z1418 u27 27)⟩,⟨Z2207,Z5736,Z2207,Z2207⟩,⟨(R u121 Z2937 121),Z6745,(R u121 Z2937 121),(R u121 Z2937 121)⟩⟩,⟨⟨Z899,Z4133,Z7834,Z899⟩,⟨Z1568,(R (R (R Z5030 u15 15) u79 79) u109 109),Z1568,Z1568⟩,⟨Z2407,Z5872,Z2407,Z2407⟩,⟨Z3105,(R (R Z6970 u64 64) u128 128),Z3105,Z3105⟩⟩⟩,⟨⟨⟨(R u68 Z169 68),Z3498,(R (R Z7166 u64 64) u128 128),(R u68 Z169 68)⟩,⟨Z1118,(R Z4483 u109 109),Z1118,Z1118⟩,⟨(R u53 Z1874 53),(R Z5287 u109 109),(R u53 Z1874 53),(R u53 Z1874 53)⟩,⟨Z2670,Z6318,Z2670,Z2670⟩⟩,⟨⟨(R u68 Z378 68),Z3729,Z7447,(R u68 Z378 68)⟩,⟨Z1302,Z4656,Z1302,Z1302⟩,⟨Z2024,(R Z5565 u109 109),Z2024,Z2024⟩,⟨(R u53 Z2817 53),(R (R Z6600 u64 64) u128 128),(R u53 Z2817 53),(R u53 Z2817 53)⟩⟩,⟨⟨(R (R Z646 u78 78) u79 79),(R Z3934 u106 106),(R (R Z7711 u64 64) u128 128),(R (R Z646 u78 78) u79 79)⟩,⟨Z1472,(R (R Z4950 u15 15) u79 79),Z1472,Z1472⟩,⟨Z2233,(R (R Z5766 u106 106) u109 109),Z2233,Z2233⟩,⟨(R u57 Z2953 57),(R Z6789 u46 46),(R u57 Z2953 57),(R u57 Z2953 57)⟩⟩,⟨⟨(R u91 Z948 91),Z4184,(R u91 Z948 91),(R u91 Z948 91)⟩,⟨(R (R u32 Z1629 32) u64 64),(R (R Z5050 u15 15) u79 79),(R (R u32 Z1629 32) u64 64),(R (R u32 Z1629 32) u64 64)⟩,⟨(R (R Z2453 u79 79) u109 109),Z6010,(R (R Z2453 u79 79) u109 109),(R (R Z2453 u79 79) u109 109)⟩,⟨Z3204,(R Z7018 u46 46),Z3204,Z3204⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R Z3261 u128 128),Z7062,(R u65 Z24 65)⟩,⟨(R u68 Z1004 68),Z4250,(R u68 Z1004 68),(R u68 Z1004 68)⟩,⟨Z1735,(R Z5148 u106 106),Z1735,Z1735⟩,⟨(R Z2501 u128 128),Z6110,(R Z2501 u128 128),(R Z2501 u128 128)⟩⟩,⟨⟨Z228,Z3593,Z7301,Z228⟩,⟨Z1161,Z4546,Z1161,Z1161⟩,⟨(R Z1950 u46 46),Z5362,(R Z1950 u46 46),(R Z1950 u46 46)⟩,⟨(R u53 Z2721 53),Z6390,(R u53 Z2721 53),(R u53 Z2721 53)⟩⟩,⟨⟨(R u14 Z453 14),Z3784,(R Z7483 u46 46),(R u14 Z453 14)⟩,⟨Z1335,Z4706,Z1335,Z1335⟩,⟨(R u120 Z2070 120),(R Z5686 u109 109),(R u120 Z2070 120),(R u120 Z2070 120)⟩,⟨(R u120 Z2898 120),Z6682,(R u120 Z2898 120),(R u120 Z2898 120)⟩⟩,⟨⟨Z758,(R (R (R Z4089 u15 15) u79 79) u109 109),(R (R Z7758 u64 64) u128 128),Z758⟩,⟨(R u14 Z1506 14),(R (R Z4999 u15 15) u79 79),(R u14 Z1506 14),(R u14 Z1506 14)⟩,⟨Z2274,Z5806,Z2274,Z2274⟩,⟨(R u121 Z3028 121),(R Z6870 u46 46),(R u121 Z3028 121),(R u121 Z3028 121)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z62 65) 68),Z3357,Z7095,(R u68 (R u65 Z62 65) 68)⟩,⟨(R u117 Z1062 117),Z4302,(R u117 Z1062 117),(R u117 Z1062 117)⟩,⟨Z1808,Z5192,Z1808,Z1808⟩,⟨Z2581,Z6182,Z2581,Z2581⟩⟩,⟨⟨Z304,Z3649,Z7359,Z304⟩,⟨(R Z1205 u56 56),(R Z4585 u106 106),(R Z1205 u56 56),(R Z1205 u56 56)⟩,⟨Z1971,(R Z5396 u109 109),Z1971,Z1971⟩,⟨(R u117 Z2742 117),Z6456,(R u117 Z2742 117),(R u117 Z2742 117)⟩⟩,⟨⟨Z546,Z3835,(R Z7574 u46 46),Z546⟩,⟨(R u91 Z1384 91),(R (R Z4915 u15 15) u79 79),(R u91 Z1384 91),(R u91 Z1384 91)⟩,⟨(R Z2157 u46 46),Z5719,(R Z2157 u46 46),(R Z2157 u46 46)⟩,⟨(R u57 Z2922 57),Z6725,(R u57 Z2922 57),(R u57 Z2922 57)⟩⟩,⟨⟨Z859,(R (R Z4110 u15 15) u79 79),(R (R Z7802 u64 64) u128 128),Z859⟩,⟨Z1533,(R (R (R Z5016 u15 15) u79 79) u106 106),Z1533,Z1533⟩,⟨Z2321,Z5838,Z2321,Z2321⟩,⟨Z3087,(R Z6913 u46 46),Z3087,Z3087⟩⟩⟩,⟨⟨⟨(R u4 Z154 4),Z3427,(R (R Z7144 u64 64) u128 128),(R u4 Z154 4)⟩,⟨Z1102,Z4404,Z1102,Z1102⟩,⟨(R u4 Z1838 4),Z5263,(R u4 Z1838 4),(R u4 Z1838 4)⟩,⟨Z2637,Z6270,Z2637,Z2637⟩⟩,⟨⟨(R u4 Z347 4),Z3707,(R (R (R Z7394 u46 46) u64 64) u128 128),(R u4 Z347 4)⟩,⟨(R u121 Z1271 121),(R Z4622 u109 109),(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨Z2005,Z5540,Z2005,Z2005⟩,⟨(R u53 Z2763 53),Z6542,(R u53 Z2763 53),(R u53 Z2763 53)⟩⟩,⟨⟨(R u68 Z586 68),Z3877,(R (R Z7666 u64 64) u128 128),(R u68 Z586 68)⟩,⟨(R u91 Z1429 91),(R (R Z4935 u15 15) u79 79),(R u91 Z1429 91),(R u91 Z1429 91)⟩,⟨Z2217,Z5745,Z2217,Z2217⟩,⟨(R u121 Z2941 121),Z6764,(R u121 Z2941 121),(R u121 Z2941 121)⟩⟩,⟨⟨Z908,Z4142,(R (R Z7841 u64 64) u128 128),Z908⟩,⟨(R u91 Z1597 91),(R (R (R Z5035 u15 15) u79 79) u109 109),(R u91 Z1597 91),(R u91 Z1597 91)⟩,⟨Z2415,Z5966,Z2415,Z2415⟩,⟨(R u57 (R u53 Z3123 53) 57),Z6986,(R u57 (R u53 Z3123 53) 57),(R u57 (R u53 Z3123 53) 57)⟩⟩⟩,⟨⟨⟨(R u68 Z173 68),Z3505,(R (R Z7172 u64 64) u128 128),(R u68 Z173 68)⟩,⟨Z1123,Z4490,Z1123,Z1123⟩,⟨(R u53 Z1883 53),Z5297,(R u53 Z1883 53),(R u53 Z1883 53)⟩,⟨Z2681,(R Z6334 u46 46),Z2681,Z2681⟩⟩,⟨⟨(R u1 Z392 1),Z3737,(R (R Z7452 u64 64) u128 128),(R u1 Z392 1)⟩,⟨Z1313,Z4670,Z1313,Z1313⟩,⟨Z2028,Z5571,Z2028,Z2028⟩,⟨(R u53 Z2821 53),(R (R Z6628 u64 64) u128 128),(R u53 Z2821 53),(R u53 Z2821 53)⟩⟩,⟨⟨(R (R Z650 u78 78) u109 109),(R (R Z4057 u15 15) u79 79),Z7720,(R (R Z650 u78 78) u109 109)⟩,⟨Z1476,(R (R (R Z4969 u15 15) u79 79) u106 106),Z1476,Z1476⟩,⟨Z2237,(R Z5774 u106 106),Z2237,Z2237⟩,⟨(R u121 Z2973 121),Z6809,(R u121 Z2973 121),(R u121 Z2973 121)⟩⟩,⟨⟨(R u91 Z958 91),Z4198,(R u91 Z958 91),(R u91 Z958 91)⟩,⟨(R u1 Z1663 1),(R Z5065 u109 109),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨Z2463,(R (R Z6026 u64 64) u128 128),Z2463,Z2463⟩,⟨(R Z3208 u128 128),(R (R Z7026 u64 64) u128 128),(R Z3208 u128 128),(R Z3208 u128 128)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3321,Z7068,(R u65 Z28 65)⟩,⟨(R u68 Z1012 68),Z4260,(R u68 Z1012 68),(R u68 Z1012 68)⟩,⟨(R Z1762 u106 106),Z5159,(R Z1762 u106 106),(R Z1762 u106 106)⟩,⟨(R Z2505 u128 128),Z6130,(R Z2505 u128 128),(R Z2505 u128 128)⟩⟩,⟨⟨Z257,Z3613,(R (R Z7306 u64 64) u128 128),Z257⟩,⟨Z1167,(R Z4553 u106 106),Z1167,Z1167⟩,⟨Z1955,Z5372,Z1955,Z1955⟩,⟨(R u53 Z2726 53),Z6406,(R u53 Z2726 53),(R u53 Z2726 53)⟩⟩,⟨⟨(R Z487 u78 78),Z3791,(R (R Z7488 u64 64) u128 128),(R Z487 u78 78)⟩,⟨Z1339,Z4726,Z1339,Z1339⟩,⟨(R u120 Z2076 120),Z5693,(R u120 Z2076 120),(R u120 Z2076 120)⟩,⟨(R (R u120 Z2907 120) u128 128),(R Z6690 u46 46),(R (R u120 Z2907 120) u128 128),(R (R u120 Z2907 120) u128 128)⟩⟩,⟨⟨(R (R Z806 u78 78) u79 79),(R (R Z4093 u15 15) u79 79),(R Z7763 u46 46),(R (R Z806 u78 78) u79 79)⟩,⟨(R u14 Z1510 14),(R (R Z5003 u15 15) u79 79),(R u14 Z1510 14),(R u14 Z1510 14)⟩,⟨Z2285,Z5816,Z2285,Z2285⟩,⟨(R u121 (R u91 Z3038 91) 121),(R Z6878 u46 46),(R u121 (R u91 Z3038 91) 121),(R u121 (R u91 Z3038 91) 121)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z89 1) 4),Z3384,Z7107,(R u4 (R u1 Z89 1) 4)⟩,⟨(R u117 Z1069 117),Z4310,(R u117 Z1069 117),(R u117 Z1069 117)⟩,⟨Z1816,Z5224,Z1816,Z1816⟩,⟨Z2600,Z6210,Z2600,Z2600⟩⟩,⟨⟨(R Z328 u79 79),Z3675,(R Z7366 u46 46),(R Z328 u79 79)⟩,⟨(R u120 Z1218 120),(R Z4590 u109 109),(R u120 Z1218 120),(R u120 Z1218 120)⟩,⟨Z1975,Z5406,Z1975,Z1975⟩,⟨(R u117 Z2747 117),Z6474,(R u117 Z2747 117),(R u117 Z2747 117)⟩⟩,⟨⟨(R u4 Z555 4),Z3841,(R (R Z7596 u64 64) u128 128),(R u4 Z555 4)⟩,⟨(R u91 Z1390 91),(R (R Z4920 u15 15) u79 79),(R u91 Z1390 91),(R u91 Z1390 91)⟩,⟨(R Z2161 u46 46),(R Z5725 u109 109),(R Z2161 u46 46),(R Z2161 u46 46)⟩,⟨(R u57 Z2929 57),Z6733,(R u57 Z2929 57),(R u57 Z2929 57)⟩⟩,⟨⟨Z877,(R (R Z4115 u15 15) u79 79),(R (R (R Z7814 u46 46) u64 64) u128 128),Z877⟩,⟨(R Z1548 u96 96),(R (R (R Z5021 u15 15) u79 79) u109 109),(R Z1548 u96 96),(R Z1548 u96 96)⟩,⟨(R (R (R Z2397 u78 78) u106 106) u109 109),Z5846,(R (R (R Z2397 u78 78) u106 106) u109 109),(R (R (R Z2397 u78 78) u106 106) u109 109)⟩,⟨Z3094,Z6923,Z3094,Z3094⟩⟩⟩,⟨⟨⟨(R u68 Z161 68),Z3451,(R Z7154 u46 46),(R u68 Z161 68)⟩,⟨Z1107,Z4418,Z1107,Z1107⟩,⟨(R u68 Z1854 68),(R (R Z5269 u106 106) u109 109),(R u68 Z1854 68),(R u68 Z1854 68)⟩,⟨Z2658,Z6286,Z2658,Z2658⟩⟩,⟨⟨(R u68 Z361 68),Z3713,(R (R Z7410 u64 64) u128 128),(R u68 Z361 68)⟩,⟨(R u121 Z1279 121),(R Z4628 u109 109),(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨Z2012,(R Z5550 u106 106),Z2012,Z2012⟩,⟨(R u120 (R u117 Z2783 117) 120),(R Z6554 u46 46),(R u120 (R u117 Z2783 117) 120),(R u120 (R u117 Z2783 117) 120)⟩⟩,⟨⟨(R u68 Z592 68),Z3881,(R (R Z7681 u64 64) u128 128),(R u68 Z592 68)⟩,⟨(R Z1446 u96 96),(R (R Z4941 u15 15) u79 79),(R Z1446 u96 96),(R Z1446 u96 96)⟩,⟨Z2222,Z5752,Z2222,Z2222⟩,⟨(R u121 Z2945 121),Z6773,(R u121 Z2945 121),(R u121 Z2945 121)⟩⟩,⟨⟨Z915,(R Z4157 u109 109),(R (R (R Z7850 u46 46) u64 64) u128 128),Z915⟩,⟨(R u32 Z1612 32),(R (R Z5040 u15 15) u79 79),(R u32 Z1612 32),(R u32 Z1612 32)⟩,⟨Z2433,Z5982,Z2433,Z2433⟩,⟨Z3158,(R (R Z7000 u64 64) u128 128),Z3158,Z3158⟩⟩⟩,⟨⟨⟨(R u1 Z186 1),Z3533,(R Z7198 u46 46),(R u1 Z186 1)⟩,⟨Z1127,Z4510,Z1127,Z1127⟩,⟨(R u117 Z1903 117),Z5305,(R u117 Z1903 117),(R u117 Z1903 117)⟩,⟨Z2694,(R (R Z6348 u64 64) u128 128),Z2694,Z2694⟩⟩,⟨⟨(R u65 Z415 65),Z3750,(R Z7464 u46 46),(R u65 Z415 65)⟩,⟨Z1319,Z4682,Z1319,Z1319⟩,⟨Z2039,Z5586,Z2039,Z2039⟩,⟨(R u120 (R u117 Z2835 117) 120),Z6642,(R u120 (R u117 Z2835 117) 120),(R u120 (R u117 Z2835 117) 120)⟩⟩,⟨⟨(R u14 Z655 14),(R (R Z4068 u15 15) u79 79),(R (R (R Z7729 u46 46) u64 64) u128 128),(R u14 Z655 14)⟩,⟨Z1487,(R (R Z4973 u15 15) u79 79),Z1487,Z1487⟩,⟨Z2241,(R Z5782 u106 106),Z2241,Z2241⟩,⟨(R u121 Z2979 121),(R Z6825 u46 46),(R u121 Z2979 121),(R u121 Z2979 121)⟩⟩,⟨⟨(R u4 Z973 4),Z4220,(R u4 Z973 4),(R u4 Z973 4)⟩,⟨(R u65 Z1694 65),Z5081,(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨(R (R Z2478 u46 46) u64 64),Z6038,(R (R Z2478 u46 46) u64 64),(R (R Z2478 u46 46) u64 64)⟩,⟨Z3231,(R Z7031 u46 46),Z3231,Z3231⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z15 1),Z3237,Z7048,(R u1 Z15 1)⟩,⟨(R u4 Z984 4),Z4234,(R u4 Z984 4),(R u4 Z984 4)⟩,⟨Z1712,Z5114,Z1712,Z1712⟩,⟨Z2485,Z6082,Z2485,Z2485⟩⟩,⟨⟨(R u65 Z208 65),Z3563,(R (R (R Z7289 u46 46) u64 64) u128 128),(R u65 Z208 65)⟩,⟨Z1137,Z4520,Z1137,Z1137⟩,⟨Z1924,Z5328,Z1924,Z1924⟩,⟨(R u120 Z2704 120),Z6364,(R u120 Z2704 120),(R u120 Z2704 120)⟩⟩,⟨⟨(R u65 Z427 65),Z3762,Z7471,(R u65 Z427 65)⟩,⟨Z1328,Z4690,Z1328,Z1328⟩,⟨Z2058,Z5675,Z2058,Z2058⟩,⟨(R u117 Z2846 117),(R Z6658 u46 46),(R u117 Z2846 117),(R u117 Z2846 117)⟩⟩,⟨⟨(R u14 Z664 14),(R (R Z4080 u15 15) u79 79),(R Z7744 u46 46),(R u14 Z664 14)⟩,⟨Z1499,(R (R Z4991 u15 15) u79 79),Z1499,Z1499⟩,⟨Z2254,(R Z5793 u109 109),Z2254,Z2254⟩,⟨(R u57 Z3001 57),Z6845,(R u57 Z3001 57),(R u57 Z3001 57)⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3337,(R Z7078 u46 46),(R u65 Z33 65)⟩,⟨(R u53 Z1027 53),(R Z4275 u106 106),(R u53 Z1027 53),(R u53 Z1027 53)⟩,⟨Z1782,Z5176,Z1782,Z1782⟩,⟨(R u121 (R u117 Z2544 117) 121),Z6150,(R u121 (R u117 Z2544 117) 121),(R u121 (R u117 Z2544 117) 121)⟩⟩,⟨⟨Z277,Z3620,Z7332,Z277⟩,⟨Z1178,(R Z4562 u106 106),Z1178,Z1178⟩,⟨Z1964,(R Z5379 u106 106),Z1964,Z1964⟩,⟨(R u53 Z2735 53),(R Z6434 u46 46),(R u53 Z2735 53),(R u53 Z2735 53)⟩⟩,⟨⟨Z493,Z3805,(R Z7518 u46 46),Z493⟩,⟨(R u91 Z1372 91),(R (R Z4907 u15 15) u79 79),(R u91 Z1372 91),(R u91 Z1372 91)⟩,⟨(R u57 Z2095 57),Z5707,(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨(R u57 Z2914 57),(R (R Z6706 u64 64) u128 128),(R u57 Z2914 57),(R u57 Z2914 57)⟩⟩,⟨⟨Z811,(R (R Z4098 u15 15) u79 79),(R (R Z7786 u64 64) u128 128),Z811⟩,⟨(R u32 Z1515 32),(R (R Z5009 u15 15) u79 79),(R u32 Z1515 32),(R u32 Z1515 32)⟩,⟨(R Z2292 u106 106),(R Z5823 u109 109),(R Z2292 u106 106),(R Z2292 u106 106)⟩,⟨Z3062,Z6889,Z3062,Z3062⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z116 65) 68),Z3412,(R Z7124 u46 46),(R u68 (R u65 Z116 65) 68)⟩,⟨Z1088,(R Z4381 u106 106),Z1088,Z1088⟩,⟨(R u4 Z1827 4),Z5247,(R u4 Z1827 4),(R u4 Z1827 4)⟩,⟨Z2608,(R (R Z6230 u64 64) u128 128),Z2608,Z2608⟩⟩,⟨⟨Z334,Z3684,(R Z7379 u46 46),Z334⟩,⟨(R u57 Z1242 57),Z4604,(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨Z1985,Z5417,Z1985,Z1985⟩,⟨(R u117 Z2752 117),Z6494,(R u117 Z2752 117),(R u117 Z2752 117)⟩⟩,⟨⟨(R u4 Z564 4),Z3861,Z7640,(R u4 Z564 4)⟩,⟨(R u32 Z1407 32),(R (R (R Z4927 u15 15) u79 79) u106 106),(R u32 Z1407 32),(R u32 Z1407 32)⟩,⟨Z2195,(R Z5731 u109 109),Z2195,Z2195⟩,⟨(R u121 Z2934 121),Z6742,(R u121 Z2934 121),(R u121 Z2934 121)⟩⟩,⟨⟨Z890,(R (R Z4120 u15 15) u79 79),(R Z7827 u46 46),Z890⟩,⟨(R u32 Z1555 32),(R (R Z5027 u15 15) u79 79),(R u32 Z1555 32),(R u32 Z1555 32)⟩,⟨Z2402,Z5862,Z2402,Z2402⟩,⟨Z3102,(R (R Z6945 u64 64) u128 128),Z3102,Z3102⟩⟩⟩,⟨⟨⟨(R u68 Z166 68),Z3489,Z7161,(R u68 Z166 68)⟩,⟨Z1115,Z4478,Z1115,Z1115⟩,⟨(R u68 Z1863 68),Z5282,(R u68 Z1863 68),(R u68 Z1863 68)⟩,⟨Z2665,Z6302,Z2665,Z2665⟩⟩,⟨⟨(R u68 Z372 68),Z3722,Z7434,(R u68 Z372 68)⟩,⟨Z1296,(R Z4646 u109 109),Z1296,Z1296⟩,⟨Z2020,(R Z5559 u109 109),Z2020,Z2020⟩,⟨(R u117 Z2788 117),Z6578,(R u117 Z2788 117),(R u117 Z2788 117)⟩⟩,⟨⟨(R u14 Z609 14),Z3886,(R (R Z7696 u64 64) u128 128),(R u14 Z609 14)⟩,⟨Z1469,(R (R Z4946 u15 15) u79 79),Z1469,Z1469⟩,⟨Z2228,(R Z5760 u106 106),Z2228,Z2228⟩,⟨(R u57 Z2950 57),Z6784,(R u57 Z2950 57),(R u57 Z2950 57)⟩⟩,⟨⟨Z940,Z4170,Z940,Z940⟩,⟨(R u32 Z1623 32),(R (R Z5046 u15 15) u79 79),(R u32 Z1623 32),(R u32 Z1623 32)⟩,⟨(R (R Z2450 u79 79) u109 109),Z6000,(R (R Z2450 u79 79) u109 109),(R (R Z2450 u79 79) u109 109)⟩,⟨(R Z3183 u46 46),(R Z7012 u46 46),(R Z3183 u46 46),(R Z3183 u46 46)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R Z3258 u128 128),Z7058,(R u65 Z21 65)⟩,⟨(R u4 Z990 4),Z4246,(R u4 Z990 4),(R u4 Z990 4)⟩,⟨Z1726,Z5143,Z1726,Z1726⟩,⟨Z2493,(R (R Z6098 u64 64) u128 128),Z2493,Z2493⟩⟩,⟨⟨(R u65 Z218 65),Z3586,Z7297,(R u65 Z218 65)⟩,⟨Z1157,Z4530,Z1157,Z1157⟩,⟨(R Z1946 u46 46),Z5339,(R Z1946 u46 46),(R Z1946 u46 46)⟩,⟨(R u120 Z2709 120),Z6378,(R u120 Z2709 120),(R u120 Z2709 120)⟩⟩,⟨⟨Z436,Z3778,(R Z7479 u46 46),Z436⟩,⟨Z1332,Z4702,Z1332,Z1332⟩,⟨(R u120 Z2066 120),(R Z5681 u109 109),(R u120 Z2066 120),(R u120 Z2066 120)⟩,⟨(R u120 Z2892 120),(R (R Z6672 u64 64) u128 128),(R u120 Z2892 120),(R u120 Z2892 120)⟩⟩,⟨⟨(R (R u14 Z676 14) u46 46),(R (R (R Z4084 u15 15) u79 79) u106 106),Z7754,(R (R u14 Z676 14) u46 46)⟩,⟨(R u32 (R u14 Z1503 14) 32),(R (R Z4995 u15 15) u79 79),(R u32 (R u14 Z1503 14) 32),(R u32 (R u14 Z1503 14) 32)⟩,⟨Z2267,Z5800,Z2267,Z2267⟩,⟨(R u57 Z3013 57),(R (R Z6862 u64 64) u128 128),(R u57 Z3013 57),(R u57 Z3013 57)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z37 1) 4),Z3352,(R Z7091 u46 46),(R u4 (R u1 Z37 1) 4)⟩,⟨(R u117 Z1056 117),Z4290,(R u117 Z1056 117),(R u117 Z1056 117)⟩,⟨Z1790,Z5185,Z1790,Z1790⟩,⟨Z2572,(R (R Z6166 u64 64) u128 128),Z2572,Z2572⟩⟩,⟨⟨Z291,Z3644,(R (R Z7352 u64 64) u128 128),Z291⟩,⟨Z1182,(R Z4578 u106 106),Z1182,Z1182⟩,⟨Z1968,Z5387,Z1968,Z1968⟩,⟨(R u117 Z2739 117),(R (R Z6448 u64 64) u128 128),(R u117 Z2739 117),(R u117 Z2739 117)⟩⟩,⟨⟨(R u91 Z529 91),Z3823,(R Z7542 u46 46),(R u91 Z529 91)⟩,⟨(R u91 Z1377 91),(R (R Z4912 u15 15) u79 79),(R u91 Z1377 91),(R u91 Z1377 91)⟩,⟨Z2138,(R Z5716 u106 106),Z2138,Z2138⟩,⟨(R u57 Z2919 57),Z6716,(R u57 Z2919 57),(R u57 Z2919 57)⟩⟩,⟨⟨(R u65 Z843 65),(R (R Z4103 u15 15) u79 79),(R (R Z7796 u64 64) u128 128),(R u65 Z843 65)⟩,⟨(R u14 Z1519 14),(R (R (R (R Z5013 u15 15) u79 79) u106 106) u109 109),(R u14 Z1519 14),(R u14 Z1519 14)⟩,⟨(R Z2318 u46 46),(R Z5831 u109 109),(R Z2318 u46 46),(R Z2318 u46 46)⟩,⟨(R Z3075 u64 64),Z6899,(R Z3075 u64 64),(R Z3075 u64 64)⟩⟩⟩,⟨⟨⟨(R u4 Z151 4),Z3422,Z7134,(R u4 Z151 4)⟩,⟨Z1098,Z4397,Z1098,Z1098⟩,⟨(R u4 Z1834 4),(R Z5258 u106 106),(R u4 Z1834 4),(R u4 Z1834 4)⟩,⟨Z2623,Z6246,Z2623,Z2623⟩⟩,⟨⟨(R u4 Z341 4),Z3691,(R Z7388 u46 46),(R u4 Z341 4)⟩,⟨(R u121 (R u91 Z1265 91) 121),Z4616,(R u121 (R u91 Z1265 91) 121),(R u121 (R u91 Z1265 91) 121)⟩,⟨Z2001,Z5531,Z2001,Z2001⟩,⟨(R u53 Z2760 53),(R (R Z6530 u64 64) u128 128),(R u53 Z2760 53),(R u53 Z2760 53)⟩⟩,⟨⟨(R u68 Z580 68),Z3874,(R Z7656 u46 46),(R u68 Z580 68)⟩,⟨(R u91 Z1422 91),(R (R Z4931 u15 15) u79 79),(R u91 Z1422 91),(R u91 Z1422 91)⟩,⟨Z2210,Z5740,Z2210,Z2210⟩,⟨(R u121 Z2938 121),Z6746,(R u121 Z2938 121),(R u121 Z2938 121)⟩⟩,⟨⟨Z901,Z4134,(R (R Z7836 u64 64) u128 128),Z901⟩,⟨(R u91 Z1590 91),(R (R (R Z5031 u15 15) u79 79) u109 109),(R u91 Z1590 91),(R u91 Z1590 91)⟩,⟨Z2409,Z5954,Z2409,Z2409⟩,⟨(R u57 (R u53 Z3110 53) 57),(R Z6978 u46 46),(R u57 (R u53 Z3110 53) 57),(R u57 (R u53 Z3110 53) 57)⟩⟩⟩,⟨⟨⟨(R u68 Z170 68),Z3500,(R Z7167 u46 46),(R u68 Z170 68)⟩,⟨Z1119,(R Z4484 u109 109),Z1119,Z1119⟩,⟨(R u53 Z1877 53),(R Z5291 u109 109),(R u53 Z1877 53),(R u53 Z1877 53)⟩,⟨Z2674,Z6322,Z2674,Z2674⟩⟩,⟨⟨(R u68 Z379 68),Z3732,Z7448,(R u68 Z379 68)⟩,⟨Z1305,Z4662,Z1305,Z1305⟩,⟨Z2025,Z5566,Z2025,Z2025⟩,⟨(R u53 Z2818 53),Z6602,(R u53 Z2818 53),(R u53 Z2818 53)⟩⟩,⟨⟨(R (R (R Z647 u78 78) u79 79) u109 109),(R (R Z4052 u15 15) u79 79),Z7712,(R (R (R Z647 u78 78) u79 79) u109 109)⟩,⟨Z1473,(R (R Z4951 u15 15) u79 79),Z1473,Z1473⟩,⟨Z2234,(R (R Z5767 u106 106) u109 109),Z2234,Z2234⟩,⟨(R u57 Z2954 57),Z6790,(R u57 Z2954 57),(R u57 Z2954 57)⟩⟩,⟨⟨(R u91 Z952 91),Z4186,(R u91 Z952 91),(R u91 Z952 91)⟩,⟨(R (R u32 Z1630 32) u64 64),(R (R Z5054 u15 15) u79 79),(R (R u32 Z1630 32) u64 64),(R (R u32 Z1630 32) u64 64)⟩,⟨Z2454,(R Z6014 u46 46),Z2454,Z2454⟩,⟨(R Z3205 u128 128),Z7019,(R Z3205 u128 128),(R Z3205 u128 128)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3263,Z7063,(R u65 Z25 65)⟩,⟨(R u68 Z1006 68),Z4252,(R u68 Z1006 68),(R u68 Z1006 68)⟩,⟨Z1738,(R Z5154 u106 106),Z1738,Z1738⟩,⟨Z2502,Z6114,Z2502,Z2502⟩⟩,⟨⟨(R u14 Z243 14),Z3594,Z7302,(R u14 Z243 14)⟩,⟨Z1162,Z4548,Z1162,Z1162⟩,⟨Z1951,(R Z5365 u109 109),Z1951,Z1951⟩,⟨(R u53 Z2722 53),Z6394,(R u53 Z2722 53),(R u53 Z2722 53)⟩⟩,⟨⟨(R u14 Z459 14),Z3786,(R (R (R Z7485 u46 46) u64 64) u128 128),(R u14 Z459 14)⟩,⟨Z1336,Z4707,Z1336,Z1336⟩,⟨Z2071,Z5688,Z2071,Z2071⟩,⟨(R u120 Z2901 120),(R (R Z6685 u64 64) u128 128),(R u120 Z2901 120),(R u120 Z2901 120)⟩⟩,⟨⟨(R u32 (R u14 Z770 14) 32),(R (R (R Z4090 u15 15) u79 79) u109 109),(R Z7759 u46 46),(R u32 (R u14 Z770 14) 32)⟩,⟨Z1507,(R (R Z5000 u15 15) u79 79),Z1507,Z1507⟩,⟨Z2275,Z5809,Z2275,Z2275⟩,⟨(R u121 (R u91 Z3029 91) 121),(R (R Z6873 u64 64) u128 128),(R u121 (R u91 Z3029 91) 121),(R u121 (R u91 Z3029 91) 121)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z63 65) 68),Z3359,Z7098,(R u68 (R u65 Z63 65) 68)⟩,⟨(R u117 Z1064 117),Z4303,(R u117 Z1064 117),(R u117 Z1064 117)⟩,⟨Z1813,(R Z5200 u109 109),Z1813,Z1813⟩,⟨Z2582,Z6186,Z2582,Z2582⟩⟩,⟨⟨(R Z306 u15 15),Z3651,(R (R Z7361 u64 64) u128 128),(R Z306 u15 15)⟩,⟨Z1209,(R Z4586 u106 106),Z1209,Z1209⟩,⟨Z1972,Z5397,Z1972,Z1972⟩,⟨(R u117 Z2743 117),Z6462,(R u117 Z2743 117),(R u117 Z2743 117)⟩⟩,⟨⟨(R u4 Z548 4),Z3837,(R (R Z7577 u64 64) u128 128),(R u4 Z548 4)⟩,⟨(R u91 Z1387 91),(R (R Z4916 u15 15) u79 79),(R u91 Z1387 91),(R u91 Z1387 91)⟩,⟨(R Z2158 u46 46),Z5722,(R Z2158 u46 46),(R Z2158 u46 46)⟩,⟨(R u57 Z2926 57),(R Z6727 u46 46),(R u57 Z2926 57),(R u57 Z2926 57)⟩⟩,⟨⟨Z864,(R (R Z4112 u15 15) u79 79),Z7805,Z864⟩,⟨Z1535,(R (R (R Z5018 u15 15) u79 79) u106 106),Z1535,Z1535⟩,⟨Z2388,Z5841,Z2388,Z2388⟩,⟨Z3088,(R (R Z6916 u64 64) u128 128),Z3088,Z3088⟩⟩⟩,⟨⟨⟨(R u4 Z157 4),Z3428,Z7147,(R u4 Z157 4)⟩,⟨Z1103,Z4410,Z1103,Z1103⟩,⟨(R u68 Z1848 68),Z5265,(R u68 Z1848 68),(R u68 Z1848 68)⟩,⟨Z2639,Z6274,Z2639,Z2639⟩⟩,⟨⟨(R u4 Z351 4),Z3708,(R (R Z7396 u64 64) u128 128),(R u4 Z351 4)⟩,⟨(R u121 (R u91 Z1274 91) 121),(R Z4624 u109 109),(R u121 (R u91 Z1274 91) 121),(R u121 (R u91 Z1274 91) 121)⟩,⟨Z2007,(R Z5542 u106 106),Z2007,Z2007⟩,⟨(R u120 (R u117 Z2780 117) 120),Z6544,(R u120 (R u117 Z2780 117) 120),(R u120 (R u117 Z2780 117) 120)⟩⟩,⟨⟨(R u68 Z587 68),Z3878,(R (R Z7672 u64 64) u128 128),(R u68 Z587 68)⟩,⟨(R u91 Z1430 91),(R (R Z4936 u15 15) u79 79),(R u91 Z1430 91),(R u91 Z1430 91)⟩,⟨Z2219,Z5746,Z2219,Z2219⟩,⟨(R u121 Z2942 121),Z6769,(R u121 Z2942 121),(R u121 Z2942 121)⟩⟩,⟨⟨Z911,Z4146,(R Z7843 u46 46),Z911⟩,⟨(R (R Z1603 u79 79) u96 96),(R (R Z5036 u15 15) u79 79),(R (R Z1603 u79 79) u96 96),(R (R Z1603 u79 79) u96 96)⟩,⟨Z2418,Z5970,Z2418,Z2418⟩,⟨(R u121 (R u117 Z3136 117) 121),Z6989,(R u121 (R u117 Z3136 117) 121),(R u121 (R u117 Z3136 117) 121)⟩⟩⟩,⟨⟨⟨(R u68 Z174 68),Z3527,(R Z7184 u46 46),(R u68 Z174 68)⟩,⟨Z1124,Z4494,Z1124,Z1124⟩,⟨(R u53 Z1885 53),Z5300,(R u53 Z1885 53),(R u53 Z1885 53)⟩,⟨(R Z2691 u56 56),Z6338,(R Z2691 u56 56),(R Z2691 u56 56)⟩⟩,⟨⟨(R u1 Z395 1),Z3738,(R Z7457 u46 46),(R u1 Z395 1)⟩,⟨Z1314,Z4672,Z1314,Z1314⟩,⟨Z2029,Z5575,Z2029,Z2029⟩,⟨(R u53 Z2822 53),Z6630,(R u53 Z2822 53),(R u53 Z2822 53)⟩⟩,⟨⟨(R (R Z651 u79 79) u109 109),(R (R Z4058 u15 15) u79 79),(R (R Z7722 u64 64) u128 128),(R (R Z651 u79 79) u109 109)⟩,⟨Z1478,(R (R Z4970 u15 15) u79 79),Z1478,Z1478⟩,⟨Z2238,(R Z5778 u106 106),Z2238,Z2238⟩,⟨(R u121 Z2974 121),(R Z6814 u46 46),(R u121 Z2974 121),(R u121 Z2974 121)⟩⟩,⟨⟨(R u91 Z961 91),Z4206,(R u91 Z961 91),(R u91 Z961 91)⟩,⟨(R u1 Z1672 1),Z5072,(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨Z2472,(R (R Z6028 u64 64) u128 128),Z2472,Z2472⟩,⟨Z3209,(R Z7027 u46 46),Z3209,Z3209⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z3325,Z7072,(R u65 Z29 65)⟩,⟨(R u68 Z1013 68),Z4266,(R u68 Z1013 68),(R u68 Z1013 68)⟩,⟨(R Z1763 u106 106),Z5164,(R Z1763 u106 106),(R Z1763 u106 106)⟩,⟨(R Z2506 u128 128),Z6138,(R Z2506 u128 128),(R Z2506 u128 128)⟩⟩,⟨⟨Z264,Z3614,(R Z7316 u46 46),Z264⟩,⟨Z1169,(R Z4554 u106 106),Z1169,Z1169⟩,⟨Z1957,(R Z5373 u106 106),Z1957,Z1957⟩,⟨(R u53 Z2728 53),Z6412,(R u53 Z2728 53),(R u53 Z2728 53)⟩⟩,⟨⟨(R (R Z488 u78 78) u106 106),Z3794,Z7502,(R (R Z488 u78 78) u106 106)⟩,⟨Z1340,Z4730,Z1340,Z1340⟩,⟨Z2078,Z5697,Z2078,Z2078⟩,⟨(R u120 Z2908 120),(R (R (R Z6697 u46 46) u64 64) u128 128),(R u120 Z2908 120),(R u120 Z2908 120)⟩⟩,⟨⟨(R (R (R Z807 u78 78) u79 79) u96 96),(R (R Z4094 u15 15) u79 79),(R (R (R Z7765 u46 46) u64 64) u128 128),(R (R (R Z807 u78 78) u79 79) u96 96)⟩,⟨(R u32 Z1511 32),(R (R (R Z5004 u15 15) u79 79) u109 109),(R u32 Z1511 32),(R u32 Z1511 32)⟩,⟨Z2287,(R Z5817 u109 109),Z2287,Z2287⟩,⟨(R u121 Z3039 121),(R (R (R Z6880 u46 46) u64 64) u128 128),(R u121 Z3039 121),(R u121 Z3039 121)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z90 1) 4),Z3385,Z7109,(R u4 (R u1 Z90 1) 4)⟩,⟨Z1070,Z4312,Z1070,Z1070⟩,⟨Z1817,(R Z5225 u106 106),Z1817,Z1817⟩,⟨Z2601,Z6214,Z2601,Z2601⟩⟩,⟨⟨(R Z329 u79 79),Z3677,Z7367,(R Z329 u79 79)⟩,⟨(R u120 Z1221 120),(R Z4592 u109 109),(R u120 Z1221 120),(R u120 Z1221 120)⟩,⟨Z1976,Z5407,Z1976,Z1976⟩,⟨(R u117 Z2748 117),(R Z6478 u46 46),(R u117 Z2748 117),(R u117 Z2748 117)⟩⟩,⟨⟨(R u4 Z557 4),Z3854,(R Z7601 u46 46),(R u4 Z557 4)⟩,⟨(R u91 Z1391 91),(R (R Z4921 u15 15) u79 79),(R u91 Z1391 91),(R u91 Z1391 91)⟩,⟨(R Z2162 u46 46),(R Z5726 u109 109),(R Z2162 u46 46),(R Z2162 u46 46)⟩,⟨(R u121 Z2930 121),Z6736,(R u121 Z2930 121),(R u121 Z2930 121)⟩⟩,⟨⟨Z879,(R (R Z4116 u15 15) u79 79),(R (R Z7816 u64 64) u128 128),Z879⟩,⟨(R (R Z1549 u78 78) u96 96),(R (R Z5022 u15 15) u79 79),(R (R Z1549 u78 78) u96 96),(R (R Z1549 u78 78) u96 96)⟩,⟨(R (R Z2398 u78 78) u109 109),Z5851,(R (R Z2398 u78 78) u109 109),(R (R Z2398 u78 78) u109 109)⟩,⟨Z3098,(R Z6928 u46 46),Z3098,Z3098⟩⟩⟩,⟨⟨⟨(R u68 Z162 68),Z3454,Z7155,(R u68 Z162 68)⟩,⟨Z1108,Z4420,Z1108,Z1108⟩,⟨(R u68 Z1857 68),(R Z5272 u106 106),(R u68 Z1857 68),(R u68 Z1857 68)⟩,⟨Z2659,(R (R Z6290 u64 64) u128 128),Z2659,Z2659⟩⟩,⟨⟨(R u68 Z365 68),Z3716,Z7420,(R u68 Z365 68)⟩,⟨(R u121 Z1280 121),(R Z4630 u109 109),(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨Z2013,(R Z5551 u109 109),Z2013,Z2013⟩,⟨(R u117 Z2784 117),Z6562,(R u117 Z2784 117),(R u117 Z2784 117)⟩⟩,⟨⟨Z595,Z3882,(R (R (R Z7684 u46 46) u64 64) u128 128),Z595⟩,⟨Z1447,(R (R (R Z4942 u15 15) u79 79) u106 106),Z1447,Z1447⟩,⟨Z2223,(R Z5754 u106 106),Z2223,Z2223⟩,⟨Z2946,Z6774,Z2946,Z2946⟩⟩,⟨⟨Z916,(R Z4158 u109 109),(R (R (R Z7851 u46 46) u64 64) u128 128),Z916⟩,⟨(R u32 Z1614 32),(R (R Z5041 u15 15) u79 79),(R u32 Z1614 32),(R u32 Z1614 32)⟩,⟨Z2435,Z5986,Z2435,Z2435⟩,⟨(R (R Z3179 u46 46) u64 64),(R Z7005 u46 46),(R (R Z3179 u46 46) u64 64),(R (R Z3179 u46 46) u64 64)⟩⟩⟩,⟨⟨⟨(R u1 Z193 1),Z3534,(R (R Z7201 u64 64) u128 128),(R u1 Z193 1)⟩,⟨Z1128,(R Z4513 u106 106),Z1128,Z1128⟩,⟨(R u117 Z1907 117),Z5306,(R u117 Z1907 117),(R u117 Z1907 117)⟩,⟨(R u120 Z2697 120),Z6350,(R u120 Z2697 120),(R u120 Z2697 120)⟩⟩,⟨⟨(R u65 Z418 65),Z3756,(R (R Z7467 u64 64) u128 128),(R u65 Z418 65)⟩,⟨Z1320,Z4683,Z1320,Z1320⟩,⟨Z2052,Z5656,Z2052,Z2052⟩,⟨(R u120 (R u117 Z2836 117) 120),Z6646,(R u120 (R u117 Z2836 117) 120),(R u120 (R u117 Z2836 117) 120)⟩⟩,⟨⟨(R u14 Z657 14),(R (R Z4074 u15 15) u79 79),(R (R Z7731 u64 64) u128 128),(R u14 Z657 14)⟩,⟨Z1495,(R (R Z4974 u15 15) u79 79),Z1495,Z1495⟩,⟨Z2242,(R Z5787 u106 106),Z2242,Z2242⟩,⟨(R u121 Z2981 121),(R (R Z6828 u64 64) u128 128),(R u121 Z2981 121),(R u121 Z2981 121)⟩⟩,⟨⟨(R u4 Z976 4),(R Z4222 u109 109),(R u4 Z976 4),(R u4 Z976 4)⟩,⟨(R u65 Z1698 65),Z5086,(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨(R (R Z2480 u46 46) u64 64),Z6042,(R (R Z2480 u46 46) u64 64),(R (R Z2480 u46 46) u64 64)⟩,⟨(R Z3232 u64 64),(R (R (R Z7033 u46 46) u64 64) u128 128),(R Z3232 u64 64),(R Z3232 u64 64)⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p40498 ok40498)
