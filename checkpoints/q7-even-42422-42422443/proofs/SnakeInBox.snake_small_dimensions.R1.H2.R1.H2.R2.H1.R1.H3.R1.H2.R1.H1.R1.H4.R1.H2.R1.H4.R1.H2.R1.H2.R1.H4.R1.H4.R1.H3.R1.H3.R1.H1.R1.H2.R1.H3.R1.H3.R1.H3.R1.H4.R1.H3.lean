import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H1_R1_H2_R1_H3_R1_H3_R1_H3_R1_H4_R1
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
private def s21160 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 1144052858447970394) (lf 155653) (lf 155653)) (node (lf 11611185293) (lf 990873291411587086) (lf 11611185293) (lf 11611185293)) (node (lf 977398781112287384) (lf 120957285367844) (lf 977398781112287384) (lf 977398781112287384)) (lf 3506491)) (node (node (lf 11476787339) (lf 1022431474689376278) (lf 11476787339) (lf 11476787339)) (node (lf 8523341879) (lf 6125012668180596998164) (lf 8523341879) (lf 8523341879)) (lf 15101272273) (lf 131950455947318)) (node (node (lf 117657878806662) (lf 124809065988152) (lf 117657878806662) (lf 117657878806662)) (node (lf 44535388872717) (lf 882787994900365334) (lf 44535388872717) (lf 44535388872717)) (lf 9224444023323630321834) (lf 9371927868729675431980)) (node (node (lf 12013854883) (lf 8191029985643268849676) (lf 12013854883) (lf 12013854883)) (node (lf 14698586323) (lf 8560226083593100328986) (lf 14698586323) (lf 14698586323)) (lf 210015244501054) (lf 131955623329846))) (node (node (node (lf 1335435) (lf 124803965386764) (lf 1335435) (lf 1335435)) (node (lf 62125695672337) (lf 693632410088325134) (lf 62125695672337) (lf 62125695672337)) (node (lf 9224371956933029675162) (lf 120960238354488) (lf 9224371956933029675162) (lf 9224371956933029675162)) (lf 3293521)) (node (node (lf 96216999387275) (lf 1130517866014703642) (lf 96216999387275) (lf 96216999387275)) (node (lf 125908377247941) (lf 972858889278324756) (lf 125908377247941) (lf 125908377247941)) (lf 1612349146718330918) (lf 123159530176517)) (node (node (lf 1269787) (lf 124809335324742) (lf 1269787) (lf 1269787)) (node (lf 130305886822541) (lf 936831191234314262) (lf 130305886822541) (lf 130305886822541)) (lf 8523735143) (lf 1135009372356165678)) (node (node (lf 1368103) (lf 76969974956044) (lf 1368103) (lf 1368103)) (node (lf 119311307415701) (lf 1044926379994693664) (lf 119311307415701) (lf 119311307415701)) (lf 3383707) (lf 1008922877246570554))) (node (node (node (lf 188423) (lf 137998239006734) (lf 188423) (lf 188423)) (node (lf 34638441930791) (lf 999877188910317582) (lf 34638441930791) (lf 34638441930791)) (node (lf 69825498701915) (lf 8560262135479863541828) (lf 69825498701915) (lf 69825498701915)) (lf 3457387)) (node (node (lf 14026940559) (lf 124807723647008) (lf 14026940559) (lf 14026940559)) (node (lf 1646665) (lf 999880487445397524) (lf 1646665) (lf 1646665)) (lf 128108608659657) (lf 1080987064931844192)) (node (node (lf 2214764557) (lf 1044959923018727518) (lf 2214764557) (lf 2214764557)) (node (lf 16040730767) (lf 8191327228716233981974) (lf 16040730767) (lf 16040730767)) (lf 16175194321) (lf 1144016572014116922)) (node (node (lf 7046766631) (lf 882782497342357516) (lf 7046766631) (lf 7046766631)) (node (lf 122610110881991) (lf 107756703432736) (lf 122610110881991) (lf 122610110881991)) (lf 3293461) (lf 9371927886321861476428))) (node (node (node (lf 1646725) (lf 1130517865612050452) (lf 1646725) (lf 1646725)) (node (lf 1532085) (lf 990906276760911886) (lf 1532085) (lf 1532085)) (lf 1843297) (lf 3506559)) (node (node (lf 1220629) (lf 1022431475628900388) (lf 1220629) (lf 1220629)) (node (lf 14564270277) (lf 693636808134836246) (lf 14564270277) (lf 14564270277)) (lf 614443) (lf 139654889193479)) (node (node (lf 4228079631) (lf 6124985642184786214924) (lf 4228079631) (lf 4228079631)) (node (lf 12396644407632368042000) (lf 84666556481562) (lf 12396644407632368042000) (lf 12396644407632368042000)) (lf 1126035161941164210) (lf 1144046258828066928)) (node (node (lf 11611234467) (lf 7969930265536739541004) (lf 11611234467) (lf 11611234467)) (node (lf 9076770979996205891734) (lf 972891874627551264) (lf 9076770979996205891734) (lf 9076770979996205891734)) (lf 3457325) (lf 126459139752038)))) (node (node (node (node (lf 286727) (lf 8855473106447699329120) (lf 286727) (lf 286727)) (node (lf 1433647) (lf 675618011578810382) (lf 1433647) (lf 1433647)) (node (lf 190221820583962) (lf 1044926379994775590) (lf 190221820583962) (lf 190221820583962)) (lf 3350935)) (node (node (lf 7453250302387237781643) (lf 1022439171270885398) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 13356277955) (lf 7305604288900155785236) (lf 13356277955) (lf 13356277955)) (lf 1859779) (lf 116560715882554)) (node (node (lf 3825410071) (lf 124807723647038) (lf 3825410071) (lf 3825410071)) (node (lf 114912724082829) (lf 120956345647126) (lf 114912724082829) (lf 114912724082829)) (lf 16175177957) (lf 1144039661221429292)) (node (node (lf 10773096719422698307588) (lf 693631311650439180) (lf 10773096719422698307588) (lf 10773096719422698307588)) (node (lf 14430134467) (lf 8560289133987883630618) (lf 14430134467) (lf 14430134467)) (lf 17114783967) (lf 1144034160575987766))) (node (node (node (lf 1597603) (lf 1022431474018287628) (lf 1597603) (lf 1597603)) (node (lf 11216124826914660876304) (lf 990876589946519566) (lf 11216124826914660876304) (lf 11216124826914660876304)) (node (lf 123709890978005) (lf 120960238354494) (lf 123709890978005) (lf 123709890978005)) (lf 3227993)) (node (node (lf 1187857) (lf 138003474497562) (lf 1187857) (lf 1187857)) (node (lf 8412670172895966150788) (lf 738671706507608084) (lf 8412670172895966150788) (lf 8412670172895966150788)) (lf 135805324288167) (lf 981902375571374166)) (node (node (lf 6107389979) (lf 1130522267685158992) (lf 6107389979) (lf 6107389979)) (node (lf 8707800064226900869260) (lf 972859988790198294) (lf 8707800064226900869260) (lf 8707800064226900869260)) (lf 1974511) (lf 138552693604398)) (node (node (lf 88859811120685952419553286) (lf 972854491231813644) (lf 88859811120685952419553286) (lf 88859811120685952419553286)) (node (lf 972894631594852500) (lf 108856349163552) (lf 972894631594852500) (lf 972894631594852500)) (lf 3260681) (lf 8265123232001670463546))) (node (node (node (lf 1237127) (lf 1022424877082640398) (lf 1237127) (lf 1237127)) (node (lf 1396149973036613654) (lf 78069486714894) (lf 1396149973036613654) (lf 1396149973036613654)) (node (lf 69825364451415) (lf 990910679236673616) (lf 69825364451415) (lf 69825364451415)) (lf 3457393)) (node (node (lf 1543675923) (lf 124808529051680) (lf 1543675923) (lf 1543675923)) (node (lf 7047028807) (lf 120956211675156) (lf 7047028807) (lf 7047028807)) (lf 132506789388489) (lf 138553498591328)) (node (node (lf 2214813711) (lf 6124958620587021942796) (lf 2214813711) (lf 2214813711)) (node (lf 14966907023) (lf 747682203089240090) (lf 14966907023) (lf 14966907023)) (lf 16175145169) (lf 131955623886960)) (node (node (lf 3825606697) (lf 999876089398820876) (lf 3825606697) (lf 3825606697)) (node (lf 119311441649815) (lf 14764458016) (lf 119311441649815) (lf 119311441649815)) (lf 3375389) (lf 1135039061183823948))) (node (node (node (lf 1384601) (lf 1022439171136667668) (lf 1384601) (lf 1384601)) (node (lf 1482925) (lf 8560289127390813863950) (lf 1482925) (lf 1482925)) (lf 53332287299617) (lf 1008901983103090734)) (node (node (lf 810731505810817156) (lf 124809335062566) (lf 810731505810817156) (lf 810731505810817156)) (node (lf 15638143177) (lf 693636810148102166) (lf 15638143177) (lf 15638143177)) (lf 2056429) (lf 1080962878159061036)) (node (node (lf 6375530511) (lf 7231790286609372577804) (lf 6375530511) (lf 6375530511)) (node (lf 101553901350691461164236816) (lf 999883785980215322) (lf 101553901350691461164236816) (lf 101553901350691461164236816)) (lf 139654554501334) (lf 981886979388424246)) (node (node (lf 12550791339) (lf 990910674673270796) (lf 12550791339) (lf 12550791339)) (node (lf 6510288983) (lf 120960775290912) (lf 6510288983) (lf 6510288983)) (lf 3260721) (lf 139654889898110)))) (node (node (node (node (lf 548883) (lf 1135039062928654438) (lf 548883) (lf 548883)) (node (lf 96218744414351) (lf 675618013592076302) (lf 96218744414351) (lf 96218744414351)) (node (lf 122610379350227) (lf 14764408880) (lf 122610379350227) (lf 122610379350227)) (lf 3342661)) (node (node (lf 112709673787531) (lf 1022407285701640218) (lf 112709673787531) (lf 112709673787531)) (node (lf 8338874188302428700867) (lf 8191048004439824875540) (lf 8338874188302428700867) (lf 8338874188302428700867)) (lf 128108474179749) (lf 1080966174210916410)) (node (node (lf 5972893717) (lf 138003608223806) (lf 5972893717) (lf 5972893717)) (node (lf 121510062301381) (lf 738672805482364950) (lf 121510062301381) (lf 121510062301381)) (lf 15906676941) (lf 1144052855360962604)) (node (node (lf 125906229436579) (lf 7674539165976971395084) (lf 125906229436579) (lf 125906229436579)) (node (lf 121510599237843) (lf 882795691481792544) (lf 121510599237843) (lf 121510599237843)) (lf 2089201) (lf 139653278580790))) (node (node (node (lf 303109) (lf 1022439170599796748) (lf 303109) (lf 303109)) (node (lf 12550824099) (lf 78068547059726) (lf 12550824099) (lf 12550824099)) (node (lf 139103053766861) (lf 999917870841004094) (lf 139103053766861) (lf 139103053766861)) (lf 3490139)) (node (node (lf 5435957263) (lf 124805575901216) (lf 5435957263) (lf 5435957263)) (node (lf 12027736542807803314182) (lf 747678906165018644) (lf 12027736542807803314182) (lf 12027736542807803314182)) (lf 9076870068535266394278) (lf 1035945571099918422)) (node (node (lf 119857170497674) (lf 1044959922079203408) (lf 119857170497674) (lf 119857170497674)) (node (lf 14027415751) (lf 7674728322658879438870) (lf 14027415751) (lf 14027415751)) (lf 16040911023) (lf 1135039059170557998)) (node (node (lf 8486285992611741450374) (lf 738667308461096972) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 52232775721031) (lf 122052099309600) (lf 52232775721031) (lf 52232775721031)) (lf 3244301) (lf 9371954898024021098554))) (node (node (node (lf 598057) (lf 1022401787740766228) (lf 598057) (lf 598057)) (node (lf 172627486793754) (lf 78069486780430) (lf 172627486793754) (lf 172627486793754)) (node (lf 123710025195735) (lf 999920078051590232) (lf 123710025195735) (lf 123710025195735)) (lf 3187075)) (node (node (lf 12013707411) (lf 15235514400) (lf 12013707411) (lf 12013707411)) (node (lf 5973352521) (lf 990900779605344276) (lf 5973352521) (lf 5973352521)) (lf 8855486620552901755048) (lf 131956697243760)) (node (node (lf 4228128791) (lf 7305550241306580729868) (lf 4228128791) (lf 4228128791)) (node (lf 999913480043151502) (lf 882790193923620890) (lf 999913480043151502) (lf 999913480043151502)) (lf 2023635) (lf 138553096306778)) (node (node (lf 15637749927) (lf 999876089398886412) (lf 15637749927) (lf 15637749927)) (node (lf 118211661586583) (lf 936856480001851424) (lf 118211661586583) (lf 118211661586583)) (lf 3522847) (lf 1144031967324389462))) (node (node (node (lf 1138699) (lf 1130488178931875862) (lf 1138699) (lf 1138699)) (node (lf 34638576148527) (lf 675621312126959636) (lf 34638576148527) (lf 34638576148527)) (lf 123710025212113) (lf 14228553861)) (node (node (lf 954862087250813060) (lf 124807723647024) (lf 954862087250813060) (lf 954862087250813060)) (node (lf 14698520779) (lf 990876590483390486) (lf 14698520779) (lf 14698520779)) (lf 2056431) (lf 125355868733484)) (node (node (lf 270361) (lf 8191020978444014092300) (lf 270361) (lf 270361)) (node (lf 14027432081) (lf 972862187813453850) (lf 14027432081) (lf 14027432081)) (lf 2056411) (lf 138550947823670)) (node (node (lf 6862972516324592599178) (lf 5534689832924518449166) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 119311441764553) (lf 127558113624096) (lf 119311441764553) (lf 119311441764553)) (lf 3522871) (lf 9371954913417183887446)))) (node (node (node (node (lf 1204359) (lf 1022398488668962828) (lf 1204359) (lf 1204359)) (node (lf 130853629149326) (lf 7969669057857863204878) (lf 130853629149326) (lf 130853629149326)) (node (lf 121510733373595) (lf 999913472794427440) (lf 121510733373595) (lf 121510733373595)) (lf 3342663)) (node (node (lf 918828891447050372) (lf 137999044558874) (lf 918828891447050372) (lf 918828891447050372)) (node (lf 117111747289283) (lf 81367618813972) (lf 117111747289283) (lf 117111747289283)) (lf 1044961022799544484) (lf 1008918475777507404)) (node (node (lf 10268893333) (lf 124809335308356) (lf 10268893333) (lf 10268893333)) (node (lf 121510062301325) (lf 82467130572822) (lf 121510062301325) (lf 121510062301325)) (lf 9298240007367613317292) (lf 1008901980485500974)) (node (node (lf 8412490009117514285188) (lf 8559982881516640485388) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 121510330785941) (lf 91262686642208) (lf 121510330785941) (lf 121510330785941)) (lf 1974497) (lf 8265060181606887161914))) (node (node (node (lf 1351813) (lf 1130485979371716622) (lf 1351813) (lf 1351813)) (node (lf 12148170901) (lf 891790796242812942) (lf 12148170901) (lf 12148170901)) (node (lf 1135030266232520908) (lf 7969885260326791331908) (lf 1135030266232520908) (lf 1135030266232520908)) (lf 3490145)) (node (node (lf 3288604689) (lf 15234170912) (lf 3288604689) (lf 3288604689)) (node (lf 15503777987) (lf 120956211560468) (lf 15503777987) (lf 15503777987)) (lf 7584161895) (lf 1008926172358901850)) (node (node (lf 981886983751221386) (lf 1044959922616074328) (lf 981886983751221386) (lf 981886983751221386)) (node (lf 16040730823) (lf 7969930271034297679894) (lf 16040730823) (lf 16040730823)) (lf 1974385) (lf 131953475846198)) (node (node (lf 1384489) (lf 7969732107153134878732) (lf 1384489) (lf 1384489)) (node (lf 1540282755513507862) (lf 118753161838624) (lf 1540282755513507862) (lf 1540282755513507862)) (lf 3178773) (lf 9372026955618059157562))) (node (node (node (lf 1384583) (lf 124804502372372) (lf 1384583) (lf 1384583)) (node (lf 12550824107) (lf 972855590743687182) (lf 12550824107) (lf 12550824107)) (lf 140202699612375) (lf 3383707)) (node (node (lf 14161207443) (lf 127558583386144) (lf 14161207443) (lf 14161207443)) (node (lf 14027399367) (lf 990910675210141716) (lf 14027399367) (lf 14027399367)) (lf 909421) (lf 1144040758250029158)) (node (node (lf 6375858209) (lf 8190993956846249820172) (lf 6375858209) (lf 6375858209)) (node (lf 1071978770662473870) (lf 120956614082586) (lf 1071978770662473870) (lf 1071978770662473870)) (lf 2056371) (lf 139653279023230)) (node (node (lf 3154485291) (lf 120955674804236) (lf 3154485291) (lf 3154485291)) (node (lf 135804116066455) (lf 1044942872669356064) (lf 135804116066455) (lf 135804116066455)) (lf 3326245) (lf 125359359688800))) (node (node (node (lf 10403029131) (lf 124804636475414) (lf 10403029131) (lf 10403029131)) (node (lf 69823216705583) (lf 990874391325884436) (lf 69823216705583) (lf 69823216705583)) (lf 15101321425) (lf 123154362794038)) (node (node (lf 118207768879251) (lf 127558583386160) (lf 118207768879251) (lf 118207768879251)) (node (lf 1663115) (lf 747680004065984534) (lf 1663115) (lf 1663115)) (lf 1859755) (lf 138552693588012)) (node (node (lf 11208532131) (lf 6051207673089068548108) (lf 11208532131) (lf 11208532131)) (node (lf 123709085556881) (lf 8191237158922709663770) (lf 123709085556881) (lf 123709085556881)) (lf 2072797) (lf 138552155930678)) (node (node (lf 11068532857727317475340) (lf 666610813934665742) (lf 11068532857727317475340) (lf 11068532857727317475340)) (node (lf 123709622493337) (lf 90163711967268) (lf 123709622493337) (lf 123709622493337)) (lf 3309881) (lf 9371954915616207143002))))) (node (node (node (node (node (lf 286725) (lf 1035953273654001760) (lf 286725) (lf 286725)) (node (lf 15906218149) (lf 8191020979543525720078) (lf 15906218149) (lf 15906218149)) (node (lf 1008925627905540248) (lf 1044925280483213348) (lf 1008925627905540248) (lf 1008925627905540248)) (lf 3522875)) (node (node (lf 13624270987) (lf 1022435872735952918) (lf 13624270987) (lf 13624270987)) (node (lf 8523341871) (lf 693635709696950292) (lf 8523341871) (lf 8523341871)) (lf 1013431976714764496) (lf 16912523318)) (node (node (lf 1253401) (lf 15235514424) (lf 1253401) (lf 1253401)) (node (lf 12249124497688531386380) (lf 891795194289324054) (lf 12249124497688531386380) (lf 12249124497688531386380)) (lf 7584194637) (lf 1135030262943186988)) (node (node (lf 12013887651) (lf 8559964867118130970636) (lf 12013887651) (lf 12013887651)) (node (lf 14295916739) (lf 990910675612794906) (lf 14295916739) (lf 14295916739)) (lf 1720444884026638398) (lf 1080981565829988406))) (node (node (node (lf 1597579) (lf 124803965452300) (lf 1597579) (lf 1597579)) (node (lf 11215841098488869093392) (lf 6125012664882062114830) (lf 11215841098488869093392) (lf 11215841098488869093392)) (node (lf 9224371956933029609626) (lf 120960775290936) (lf 9224371956933029609626) (lf 9224371956933029609626)) (lf 3342673)) (node (node (lf 11745239183) (lf 1022435873004388378) (lf 11745239183) (lf 11745239183)) (node (lf 7822338331541218279556) (lf 120956211429396) (lf 7822338331541218279556) (lf 7822338331541218279556)) (lf 135805726957799) (lf 123159530176519)) (node (node (lf 483355) (lf 1022439174492110918) (lf 483355) (lf 483355)) (node (lf 130306960629901) (lf 120956345843734) (lf 130306960629901) (lf 130306960629901)) (lf 7449927727) (lf 9371783754641110941742)) (node (node (lf 56628540203047) (lf 882782497342226444) (lf 56628540203047) (lf 56628540203047)) (node (lf 121510330671253) (lf 3758489632) (lf 121510330671253) (lf 121510330671253)) (lf 3178761) (lf 1080980471284629562))) (node (node (node (lf 319495) (lf 1022408384407977998) (lf 319495) (lf 319495)) (node (lf 34638441930775) (lf 1044913185855111182) (lf 34638441930775) (lf 34638441930775)) (node (lf 6510338139) (lf 990906280519008326) (lf 6510338139) (lf 6510338139)) (lf 3539307)) (node (node (lf 14026940557) (lf 138001863180320) (lf 14026940557) (lf 14026940557)) (node (lf 4899528773) (lf 882786895388983316) (lf 4899528773) (lf 4899528773)) (lf 128108608659625) (lf 138553498271749)) (node (node (lf 156132798840844) (lf 5534662810227242549260) (lf 156132798840844) (lf 156132798840844)) (node (lf 14966939847) (lf 8560262110191096102934) (lf 14966939847) (lf 14966939847)) (lf 16175177961) (lf 1008918478797406284)) (node (node (lf 3288670245) (lf 936825693676109836) (lf 3288670245) (lf 3288670245)) (node (lf 135804653084887) (lf 108856349278240) (lf 135804653084887) (lf 135804653084887)) (lf 3162391) (lf 1135030265090670668))) (node (node (node (lf 1253521) (lf 1022435872601735188) (lf 1253521) (lf 1253521)) (node (lf 1532077) (lf 990910674807488526) (lf 1532077) (lf 1532077)) (lf 53332690018385) (lf 3539327)) (node (node (lf 1243006692703223812) (lf 124809335046180) (lf 1243006692703223812) (lf 1243006692703223812)) (node (lf 15638012101) (lf 6125012669280108625942) (lf 15638012101) (lf 15638012101)) (lf 1630363545496010794) (lf 783720896786710572)) (node (node (lf 6375563279) (lf 666609713886167052) (lf 6375563279) (lf 6375563279)) (node (lf 12396716465226405969936) (lf 936833390257504282) (lf 12396716465226405969936) (lf 12396716465226405969936)) (lf 17114783975) (lf 139654889635966)) (node (node (lf 12550774955) (lf 990906276626694156) (lf 12550774955) (lf 12550774955)) (node (lf 9076798002144061472918) (lf 120960238354464) (lf 9076798002144061472918) (lf 9076798002144061472918)) (lf 3178801) (lf 131956697890928)))) (node (node (node (node (lf 548871) (lf 1135039062526001248) (lf 548871) (lf 548871)) (node (lf 34637904994343) (lf 6124994650483552600078) (lf 34637904994343) (lf 34637904994343)) (node (lf 1558297154224209946) (lf 936839987327336486) (lf 1558297154224209946) (lf 1558297154224209946)) (lf 3547567)) (node (node (lf 1155085) (lf 1044959918186889238) (lf 1155085) (lf 1155085)) (node (lf 13624713411) (lf 7674539170375017906196) (lf 13624713411) (lf 13624713411)) (lf 1859747) (lf 1008908577555300359)) (node (node (lf 5972893719) (lf 124807857881150) (lf 5972893719) (lf 5972893719)) (node (lf 121509793849541) (lf 999881586956828694) (lf 121509793849541) (lf 121509793849541)) (lf 16175177933) (lf 1135033561478119468)) (node (node (lf 1315073083908046852) (lf 693631312187310092) (lf 1315073083908046852) (lf 1315073083908046852)) (node (lf 14430134419) (lf 90163174998048) (lf 14430134419) (lf 14430134419)) (lf 17114718431) (lf 1080987063388209206))) (node (node (node (lf 7158066364012550996100) (lf 1022435872064864268) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 12550840499) (lf 8191048001141289992206) (lf 12550840499) (lf 12550840499)) (node (lf 123709890977997) (lf 999913472794427454) (lf 123709890977997) (lf 123709890977997)) (lf 3277145)) (node (node (lf 1140973581) (lf 1022439171539320858) (lf 1140973581) (lf 1140973581)) (node (lf 8412670172896167501956) (lf 7231862348601457147924) (lf 8412670172896167501956) (lf 8412670172896167501956)) (lf 128108608413863) (lf 1008923970718318597)) (node (node (lf 120409073868947) (lf 124809335406672) (lf 120409073868947) (lf 120409073868947)) (node (lf 8707854109071898132620) (lf 120956345892886) (lf 8707854109071898132620) (lf 8707854109071898132620)) (lf 16175194287) (lf 1135030263077404718)) (node (node (lf 96218610196643) (lf 120955674558476) (lf 96218610196643) (lf 96218610196643)) (node (lf 990909030104334484) (lf 114354578391072) (lf 990909030104334484) (lf 990909030104334484)) (lf 3293449) (lf 1135026965347778618))) (node (node (node (lf 1368199) (lf 124809334865934) (lf 1368199) (lf 1368199)) (node (lf 1405154423445192728) (lf 891790796242944014) (lf 1405154423445192728) (lf 1405154423445192728)) (node (lf 6376087639) (lf 8560262142076933308496) (lf 6376087639) (lf 6376087639)) (lf 3482023)) (node (node (lf 1812127763) (lf 138002668584992) (lf 1812127763) (lf 1812127763)) (node (lf 5436416069) (lf 999880487445446676) (lf 5436416069) (lf 5436416069)) (lf 132506789388457) (lf 1144037459110920199)) (node (node (lf 4228128795) (lf 639588116121894924) (lf 4228128795) (lf 4228128795)) (node (lf 16040648847) (lf 84665616826394) (lf 16040648847) (lf 16040648847)) (lf 1085498367919587536) (lf 16913170612)) (node (node (lf 7046832169) (lf 1044912086343614476) (lf 7046832169) (lf 7046832169)) (node (lf 135804250415255) (lf 122052099424288) (lf 135804250415255) (lf 135804250415255)) (lf 3490077) (lf 1144052857508446284))) (node (node (node (lf 1646745) (lf 1130525562193559572) (lf 1646745) (lf 1646745)) (node (lf 2072757) (lf 5682272796012252938260) (lf 2072757) (lf 2072757)) (lf 1585320401457315872) (lf 125356003614766)) (node (node (lf 954846693886673028) (lf 1044959919260631078) (lf 954846693886673028) (lf 954846693886673028)) (node (lf 6107537483) (lf 7305604289999667413014) (lf 6107537483) (lf 6107537483)) (lf 1941707) (lf 1144013272942362668)) (node (node (lf 6375858199) (lf 7674512144379207122956) (lf 6375858199) (lf 6375858199)) (node (lf 14027432137) (lf 84666556547098) (lf 14027432137) (lf 14027432137)) (lf 7047159865) (lf 1008908577555300406)) (node (node (lf 11745452171) (lf 8191327223218675843084) (lf 11745452171) (lf 11745452171)) (node (lf 6510288969) (lf 999917870841004064) (lf 6510288969) (lf 6510288969)) (lf 3309873) (lf 8265123247394833252438)))) (node (node (node (node (lf 1204357) (lf 9372026979807314968678) (lf 1204357) (lf 1204357)) (node (lf 96218677297294) (lf 7231799294908138962958) (lf 96218677297294) (lf 96218677297294)) (node (lf 122610379350219) (lf 127550328602672) (lf 122610379350219) (lf 122610379350219)) (lf 3162439)) (node (node (lf 112711552868493) (lf 124804904910874) (lf 112711552868493) (lf 112711552868493)) (node (lf 1613893) (lf 8559982885914686996500) (lf 1613893) (lf 1613893)) (lf 1062977070778040516) (lf 138550948438074)) (node (node (lf 3825475609) (lf 1022425980218163268) (lf 3825475609) (lf 3825475609)) (node (lf 130306155323589) (lf 7231871356900223533078) (lf 130306155323589) (lf 130306155323589)) (lf 15906676909) (lf 1144013273076580398)) (node (node (lf 99517413531813) (lf 7969687071156861091852) (lf 99517413531813) (lf 99517413531813)) (node (lf 119311307530437) (lf 891802890870751264) (lf 119311307530437) (lf 119311307530437)) (lf 2089185) (lf 138554572144694))) (node (node (node (lf 565253) (lf 1044959917515800588) (lf 565253) (lf 565253)) (node (lf 12550824083) (lf 78069083930638) (lf 12550824083) (lf 12550824083)) (node (lf 123709890928845) (lf 1044953867785797694) (lf 123709890928845) (lf 123709890928845)) (lf 3539291)) (node (node (lf 2214731789) (lf 124805710135328) (lf 2214731789) (lf 2214731789)) (node (lf 98531217821732469624815622) (lf 81368021598228) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (lf 8781695141208057757862) (lf 138552827486294)) (node (node (lf 119859250946194) (lf 124809335472216) (lf 119859250946194) (lf 119859250946194)) (node (lf 14966989003) (lf 8191237156723686408214) (lf 14966989003) (lf 14966989003)) (lf 2089199) (lf 9372026949020989390894)) (node (node (lf 1035920284480454790) (lf 738667308863750156) (lf 1035920284480454790) (lf 1035920284480454790)) (node (lf 52232775720983) (lf 127550328537120) (lf 52232775720983) (lf 52232775720983)) (lf 3326221) (lf 1144039662160953402))) (node (node (node (lf 79791760605869320014184452) (lf 124804502126612) (lf 79791760605869320014184452) (lf 79791760605869320014184452)) (node (lf 1414164371814563866) (lf 891790796243009550) (lf 1414164371814563866) (lf 1414164371814563866)) (node (lf 15101321435) (lf 1044956074325377112) (lf 15101321435) (lf 15101321435)) (lf 3219847)) (node (node (lf 14161191059) (lf 16846127136) (lf 14161191059) (lf 14161191059)) (node (lf 7047094345) (lf 990906277163565076) (lf 7047094345) (lf 7047094345)) (lf 1049465172316979368) (lf 131956697260144)) (node (node (lf 6375612439) (lf 7674485122781442850828) (lf 6375612439) (lf 6375612439)) (node (lf 1071971074081079438) (lf 891797393312579610) (lf 1071971074081079438) (lf 1071971074081079438)) (lf 2023603) (lf 1080987067951743072)) (node (node (lf 15637749925) (lf 882782497342472204) (lf 15637749925) (lf 15637749925)) (node (lf 135804653068487) (lf 972885277557686304) (lf 135804653068487) (lf 135804653068487)) (lf 3178789) (lf 1008926177526284378))) (node (node (node (lf 1006739467) (lf 124804636344342) (lf 1006739467) (lf 1006739467)) (node (lf 4228341815) (lf 7305586274501646270484) (lf 4228341815) (lf 4228341815)) (lf 15101321437) (lf 16912908421)) (node (node (lf 1237015) (lf 124808529051696) (lf 1237015) (lf 1237015)) (node (lf 13758980235) (lf 8191048005539336503318) (lf 13758980235) (lf 13758980235)) (lf 1958091) (lf 138550008266796)) (node (node (lf 270353) (lf 8559955859918876213260) (lf 270353) (lf 270353)) (node (lf 16174948553) (lf 120956614328346) (lf 16174948553) (lf 16174948553)) (lf 2056379) (lf 1144016568389681206)) (node (node (lf 1417261) (lf 666610812324053006) (lf 1417261) (lf 1417261)) (node (lf 119311441764505) (lf 1044957166320730144) (lf 119311441764505) (lf 119311441764505)) (lf 3178809) (lf 1135039061854912598)))) (node (node (node (node (lf 1335431) (lf 1022399588180606988) (lf 1335431) (lf 1335431)) (node (lf 130853629116558) (lf 990874390923231246) (lf 130853629116558) (lf 130853629116558)) (node (lf 122610245066907) (lf 120960775290928) (lf 122610245066907) (lf 122610245066907)) (lf 3457357)) (node (node (lf 918828891648401540) (lf 1022424877887946778) (lf 918828891648401540) (lf 918828891648401540)) (node (lf 125907840311491) (lf 81368021467156) (lf 125907840311491) (lf 125907840311491)) (lf 1062975421309026468) (lf 125358016864332)) (node (node (lf 14563877015) (lf 1022439174357893188) (lf 14563877015) (lf 14563877015)) (node (lf 130306155323533) (lf 82467533226006) (lf 130306155323533) (lf 130306155323533)) (lf 1957999) (lf 1144009971319881774)) (node (node (lf 8412526037914533249156) (lf 747674506507845644) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 117112149942421) (lf 91263223513120) (lf 117112149942421) (lf 117112149942421)) (lf 139654890127584) (lf 1135019268766269498))) (node (node (node (lf 1613957) (lf 1022401787338113038) (lf 1613957) (lf 1613957)) (node (lf 99517816152213) (lf 936826793187606542) (lf 99517816152213) (lf 99517816152213)) (node (lf 1135028616763703500) (lf 8560181070686570725444) (lf 1135028616763703500) (lf 1135028616763703500)) (lf 3514795)) (node (node (lf 5436088337) (lf 16844783648) (lf 5436088337) (lf 5436088337)) (node (lf 127008023044291) (lf 1044916484390125588) (lf 127008023044291) (lf 127008023044291)) (lf 7584161865) (lf 125358956388442)) (node (node (lf 2214813717) (lf 124809469722718) (lf 2214813717) (lf 2214813717)) (node (lf 14027382927) (lf 990906277297782806) (lf 14027382927) (lf 14027382927)) (lf 62129454063665) (lf 16912908342)) (node (node (lf 2751782949) (lf 990882087370522636) (lf 2751782949) (lf 2751782949)) (node (lf 12617996333166656798742) (lf 14764408864) (lf 12617996333166656798742) (lf 12617996333166656798742)) (lf 3195157) (lf 1144052856300486714))) (node (node (node (lf 1646727) (lf 1022424877485293588) (lf 1646727) (lf 1646727)) (node (lf 12550824091) (lf 120955809021966) (lf 12550824091) (lf 12550824091)) (lf 17114587355) (lf 3408255)) (node (node (lf 12013756563) (lf 124805575999524) (lf 12013756563) (lf 12013756563)) (node (lf 14564270279) (lf 8191327227616722354196) (lf 14564270279) (lf 14564270279)) (lf 892971) (lf 138554572333168)) (node (node (lf 1812127759) (lf 8559928838321111941132) (lf 1812127759) (lf 1812127759)) (node (lf 1712209) (lf 999883785980084250) (lf 1712209) (lf 1712209)) (lf 1859795) (lf 138553901613158)) (node (node (lf 3959791659) (lf 999876089398935564) (lf 3959791659) (lf 3959791659)) (node (lf 9076798002144061571270) (lf 936857579513495584) (lf 9076798002144061571270) (lf 9076798002144061571270)) (lf 3162407) (lf 1080987070099226720))) (node (node (node (lf 11476770955) (lf 124804636540950) (lf 11476770955) (lf 11476770955)) (node (lf 8523341883) (lf 8191029990041315360788) (lf 8523341883) (lf 8523341883)) (lf 123709890961617) (lf 15301910582)) (node (node (lf 83573018345606) (lf 124807723647032) (lf 83573018345606) (lf 83573018345606)) (node (lf 14698504387) (lf 82466593570838) (lf 14698504387) (lf 14698504387)) (lf 2056395) (lf 1144030865128407084)) (node (node (lf 11476967587) (lf 6124994649384040972300) (lf 11476967587) (lf 11476967587)) (node (lf 132505178579089) (lf 7969930273233320935450) (lf 132505178579089) (lf 132505178579089)) (lf 2089087) (lf 1144026463994478646)) (node (node (lf 11611234469) (lf 666610814337318926) (lf 11611234469) (lf 11611234469)) (node (lf 1008925627905638600) (lf 120957285302308) (lf 1008925627905638600) (lf 1008925627905638600)) (lf 3359035) (lf 1144039664308437082))))) (node (node (node (node (node (lf 548869) (lf 1080989269927788640) (lf 548869) (lf 548869)) (node (lf 15906218125) (lf 8559955861018387841038) (lf 15906218125) (lf 15906218125)) (node (lf 1008925627771322520) (lf 1044956070835716132) (lf 1008925627771322520) (lf 1008925627771322520)) (lf 3162431)) (node (node (lf 11476885643) (lf 124809334931478) (lf 11476885643) (lf 11476885643)) (node (lf 11732696719070832541742) (lf 693635710233821204) (lf 11732696719070832541742) (lf 11732696719070832541742)) (lf 1876195) (lf 139646432886791)) (node (node (lf 1677910037) (lf 124809468690488) (lf 1677910037) (lf 1677910037)) (node (lf 12249124496039062568972) (lf 936831191234117654) (lf 12249124496039062568972) (lf 12249124496039062568972)) (lf 7584194605) (lf 9371954890327439704108)) (node (node (lf 8338730055520019054755) (lf 693631310576697356) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 14295916691) (lf 999920073890840602) (lf 14295916691) (lf 14295916691)) (lf 1720444884026638398) (lf 1080983764853276726))) (node (node (node (lf 1335443) (lf 124803965501452) (lf 1335443) (lf 1335443)) (node (lf 11216124826914795126824) (lf 693632412101591054) (lf 11216124826914795126824) (lf 11216124826914795126824)) (node (lf 9224362949183415074970) (lf 127558113624120) (lf 9224362949183415074970) (lf 9224362949183415074970)) (lf 3408215)) (node (node (lf 11745222795) (lf 1130522264061280282) (lf 11745222795) (lf 11745222795)) (node (lf 8412634141899923931268) (lf 999880487445200916) (lf 8412634141899923931268) (lf 8412634141899923931268)) (lf 131407277777063) (lf 123159530496096)) (node (node (lf 745499) (lf 1044959921408114758) (lf 745499) (lf 745499)) (node (lf 8707854109071898132676) (lf 999881586957025302) (lf 8707854109071898132676) (lf 8707854109071898132676)) (lf 8523735087) (lf 963886880167477294)) (node (node (lf 88858040197222780681601030) (lf 891789696731185164) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 990910679573217476) (lf 4161142816) (lf 990910679573217476) (lf 990910679573217476)) (lf 3211529) (lf 1144030866067931194))) (node (node (node (lf 581639) (lf 124804099604494) (lf 581639) (lf 581639)) (node (lf 31339772698647) (lf 7305649321597894688782) (lf 31339772698647) (lf 31339772698647)) (node (lf 6510338135) (lf 8560226107782356140102) (lf 6510338135) (lf 6510338135)) (lf 3285391)) (node (node (lf 114358941237388) (lf 124807857881120) (lf 114358941237388) (lf 114358941237388)) (node (lf 5436416071) (lf 936830091722735636) (lf 5436416071) (lf 5436416071)) (lf 132506789404873) (lf 138553498574944)) (node (node (lf 156132396138508) (lf 639588115048153100) (lf 156132396138508) (lf 156132396138508)) (node (lf 13624729743) (lf 999920073622405142) (lf 13624729743) (lf 13624729743)) (lf 132507057856721) (lf 117661972725846)) (node (node (lf 3825541157) (lf 972854491231944716) (lf 3825541157) (lf 3825541157)) (node (lf 122610110881943) (lf 114354578505760) (lf 122610110881943) (lf 122610110881943)) (lf 3277079) (lf 9371954907919625748556))) (node (node (node (lf 1384593) (lf 124809334915092) (lf 1384593) (lf 1384593)) (node (lf 2072763) (lf 8191327224318187470862) (lf 2072763) (lf 2072763)) (lf 53332690018337) (lf 1008900883591462956)) (node (node (lf 117110136283283) (lf 124805710331942) (lf 117110136283283) (lf 117110136283283)) (node (lf 14564335817) (lf 693636809208578070) (lf 14564335817) (lf 14564335817)) (lf 1958125) (lf 116560313548844)) (node (node (lf 6375858203) (lf 666609714423037964) (lf 6375858203) (lf 6375858203)) (node (lf 12396716473473078755344) (lf 972862187813339162) (lf 12396716473473078755344) (lf 12396716473473078755344)) (lf 17114783959) (lf 918836583665713206)) (node (node (lf 11611234443) (lf 8191291194421656813580) (lf 11611234443) (lf 11611234443)) (node (lf 9076798001593970114710) (lf 999913472794427424) (lf 9076798001593970114710) (lf 9076798001593970114710)) (lf 3211569) (lf 138554572963952)))) (node (node (node (node (lf 286731) (lf 1144052858850623584) (lf 286731) (lf 286731)) (node (lf 26941189316623) (lf 675618012652552206) (lf 26941189316623) (lf 26941189316623)) (node (lf 190221619118106) (lf 1044926379994841126) (lf 190221619118106) (lf 190221619118106)) (lf 3195205)) (node (node (lf 5167751181) (lf 124804904779802) (lf 5167751181) (lf 5167751181)) (node (lf 14161584323) (lf 7969687075554907602964) (lf 14161584323) (lf 14161584323)) (lf 130307766132933) (lf 1008908580172857402)) (node (node (lf 2214797333) (lf 16846127166) (lf 2214797333) (lf 2214797333)) (node (lf 112713566560397) (lf 1044917583901622294) (lf 112713566560397) (lf 112713566560397)) (lf 16175177901) (lf 1135039059036340268)) (node (node (lf 125905424130211) (lf 693631312589963276) (lf 125905424130211) (lf 125905424130211)) (node (lf 14698569923) (lf 90163711868960) (lf 14698569923) (lf 14698569923)) (lf 1148555360443678942) (lf 138553498271798))) (node (node (node (lf 106501) (lf 124809334849548) (lf 106501) (lf 106501)) (node (lf 12148170915) (lf 738668406630514702) (lf 12148170915) (lf 12148170915)) (node (lf 121510733455565) (lf 1044949469739221054) (lf 121510733455565) (lf 121510733455565)) (lf 3359067)) (node (node (lf 2214731791) (lf 1130525562596212762) (lf 2214731791) (lf 2214731791)) (node (lf 1630279) (lf 7674584206371291693076) (lf 1630279) (lf 1630279)) (lf 135805189808295) (lf 1008923973335646294)) (node (node (lf 120409073868939) (lf 138003474939984) (lf 120409073868939) (lf 120409073868939)) (node (lf 8707854107422429315212) (lf 999881586957074454) (lf 8707854107422429315212) (lf 8707854107422429315212)) (lf 17114718439) (lf 9371954891426951331886)) (node (node (lf 127005338427555) (lf 999876089398689804) (lf 127005338427555) (lf 127005338427555)) (node (lf 990910679573102740) (lf 118753161773088) (lf 990910679573102740) (lf 990910679573102740)) (lf 3326217) (lf 9371927876426256826426))) (node (node (node (lf 1630343) (lf 138003474399246) (lf 1630343) (lf 1630343)) (node (lf 1531963) (lf 936826793187737614) (lf 1531963) (lf 1531963)) (node (lf 8523604059) (lf 999920077514719312) (lf 8523604059) (lf 8523604059)) (lf 3252619)) (node (node (lf 10134659219) (lf 124809065988128) (lf 10134659219) (lf 10134659219)) (node (lf 5973286981) (lf 1044916484390240276) (lf 5973286981) (lf 5973286981)) (lf 1080992019110461640) (lf 1144037459715145824)) (node (node (lf 6375612443) (lf 639588116658765836) (lf 6375612443) (lf 6375612443)) (node (lf 16040845455) (lf 84666153697306) (lf 16040845455) (lf 16040845455)) (lf 2056439) (lf 138552827871318)) (node (node (lf 7046897705) (lf 76969975152652) (lf 7046897705) (lf 7046897705)) (node (lf 122609976631495) (lf 127550328651808) (lf 122609976631495) (lf 122609976631495)) (lf 3408159) (lf 1080981572541087830))) (node (node (node (lf 1646761) (lf 1044959918052671508) (lf 1646761) (lf 1646761)) (node (lf 2072749) (lf 675621310113693716) (lf 2072749) (lf 2072749)) (lf 1585320401457250336) (lf 1080959577141149742)) (node (node (lf 7822230218758660702340) (lf 15234170928) (lf 7822230218758660702340) (lf 7822230218758660702340)) (node (lf 1679563) (lf 7674539171474529533974) (lf 1679563) (lf 1679563)) (lf 1941675) (lf 837764092583657516)) (node (node (lf 6375858191) (lf 7969660049559096819724) (lf 6375858191) (lf 6375858191)) (node (lf 15101206733) (lf 120956614279194) (lf 15101206733) (lf 15101206733)) (lf 2072827) (lf 125356808290358)) (node (node (lf 12550758563) (lf 999920072951316492) (lf 12550758563) (lf 12550758563)) (node (lf 12691792317210438467608) (lf 1044953867785797664) (lf 12691792317210438467608) (lf 12691792317210438467608)) (lf 3326257) (lf 1135026967226826838)))) (node (node (node (node (lf 1597573) (lf 1144052859253276774) (lf 1597573) (lf 1597573)) (node (lf 130853629149350) (lf 7305586271203111387150) (lf 130853629149350) (lf 130853629149350)) (node (lf 122610379350171) (lf 122052099424304) (lf 122610379350171) (lf 122610379350171)) (lf 3211591)) (node (node (lf 774698310208405636) (lf 124804904976410) (lf 774698310208405636) (lf 774698310208405636)) (node (lf 11953832472922519257092) (lf 747678904554356756) (lf 11953832472922519257092) (lf 11953832472922519257092)) (lf 1062977070778040484) (lf 116561923375111)) (node (node (lf 5972959257) (lf 1022431477776384068) (lf 5972959257) (lf 5972959257)) (node (lf 114912724033677) (lf 7305658333195195957270) (lf 114912724033677) (lf 114912724033677)) (lf 16980484301) (lf 837765192095285294)) (node (node (lf 125906229502117) (lf 990876589812301836) (lf 125906229502117) (lf 125906229502117)) (node (lf 119311307530389) (lf 936838887815544864) (lf 119311307530389) (lf 119311307530389)) (lf 2072817) (lf 1144046255204073526))) (node (node (node (lf 1155205) (lf 1022398488803180558) (lf 1155205) (lf 1155205)) (node (lf 837768498751226002) (lf 78069486583822) (lf 837768498751226002) (lf 837768498751226002)) (node (lf 139103053717709) (lf 122060555403326) (lf 139103053717709) (lf 139103053717709)) (lf 3318163)) (node (node (lf 3288473613) (lf 15234105376) (lf 3288473613) (lf 3288473613)) (node (lf 14430052551) (lf 882786895388868628) (lf 14430052551) (lf 14430052551)) (lf 9076870067985174806694) (lf 138552827502678)) (node (node (lf 119859250946186) (lf 1022439175700070488) (lf 119859250946186) (lf 119859250946186)) (node (lf 14027415695) (lf 7674737329858134196246) (lf 14027415695) (lf 14027415695)) (lf 17114718383) (lf 1144052855495180334)) (node (node (lf 1035923583082487942) (lf 7231862344203410636812) (lf 1035923583082487942) (lf 1035923583082487942)) (node (lf 48934106488855) (lf 4161208352) (lf 48934106488855) (lf 48934106488855)) (lf 3162383) (lf 8855473085556978401338))) (node (node (node (lf 1187975) (lf 124804502257684) (lf 1187975) (lf 1187975)) (node (lf 172627285327898) (lf 999877188910514190) (lf 172627285327898) (lf 172627285327898)) (lf 15101321431) (lf 3416479)) (node (node (lf 10403111059) (lf 124809468690464) (lf 10403111059) (lf 10403111059)) (node (lf 7047159881) (lf 8191291198819703324692) (lf 7047159881) (lf 7047159881)) (lf 1080992019110232232) (lf 16913301637)) (node (node (lf 4228128783) (lf 7969633027961332547596) (lf 4228128783) (lf 4228128783)) (node (lf 1071978771065159822) (lf 936833390257373210) (lf 1071978771065159822) (lf 1071978771065159822)) (lf 2056419) (lf 138553498959968)) (node (node (lf 127554691580068) (lf 936825693676224524) (lf 127554691580068) (lf 127554691580068)) (node (lf 122609976533143) (lf 120959432949792) (lf 122609976533143) (lf 122609976533143)) (lf 3195173) (lf 138553096568922))) (node (node (node (lf 1812045835) (lf 137998775877654) (lf 1812045835) (lf 1812045835)) (node (lf 69823216705591) (lf 7674521155976508391444) (lf 69823216705591) (lf 69823216705591)) (lf 123710025179345) (lf 139650057412734)) (node (node (lf 5838921751) (lf 15235514416) (lf 5838921751) (lf 5838921751)) (node (lf 1663171) (lf 8559982887014198624278) (lf 1663171) (lf 1663171)) (lf 1958059) (lf 1026922981165056044)) (node (node (lf 794657) (lf 5682272791614206427148) (lf 794657) (lf 794657)) (node (lf 15101206673) (lf 999883785980330010) (lf 15101206673) (lf 15101206673)) (lf 16980484317) (lf 1008918473160097846)) (node (node (lf 26941055082509) (lf 6051198666989325418510) (lf 26941055082509) (lf 26941055082509)) (node (lf 123709622509769) (lf 747687701855387684) (lf 123709622509769) (lf 123709622509769)) (lf 3227961) (lf 1144052858179534934)))) (node (node (node (node (lf 1597575) (lf 1022401787203895308) (lf 1597575) (lf 1597575)) (node (lf 1071952929991475342) (lf 8191029986742780477454) (lf 1071952929991475342) (lf 1071952929991475342)) (node (lf 122610245001371) (lf 114354578505784) (lf 122610245001371) (lf 122610245001371)) (lf 3211601)) (node (node (lf 1171471) (lf 1022425977399590938) (lf 1171471) (lf 1171471)) (node (lf 125908377182403) (lf 891794094777696276) (lf 125908377182403) (lf 125908377182403)) (lf 1892455) (lf 1035940073541779532)) (node (node (lf 14563877013) (lf 1044959921273897028) (lf 14563877013) (lf 14563877013)) (node (lf 130306960629957) (lf 999881586956959766) (lf 130306960629957) (lf 130306960629957)) (lf 7584211047) (lf 8264979110216524578862)) (node (node (lf 8412526040113556504708) (lf 76969035431948) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 121510599237829) (lf 91263626166304) (lf 121510599237829) (lf 121510599237829)) (lf 3416479) (lf 9371864826031473524794))) (node (node (node (lf 1105927) (lf 1130488178395004942) (lf 1105927) (lf 1105927)) (node (lf 12148056213) (lf 972855590743441422) (lf 12148056213) (lf 12148056213)) (node (lf 1135030266232471756) (lf 7969930296323065118788) (lf 1135030266232471756) (lf 1135030266232471756)) (lf 3408231)) (node (node (lf 5436219409) (lf 15234220064) (lf 5436219409) (lf 5436219409)) (node (lf 15503909063) (lf 972858889278521364) (lf 15503909063) (lf 15503909063)) (lf 7584161833) (lf 125359359041632)) (node (node (lf 2214813709) (lf 138003609256030) (lf 2214813709) (lf 2214813709)) (node (lf 16040845521) (lf 8191291199919214952470) (lf 16040845521) (lf 16040845521)) (lf 13577312605488510992464) (lf 1008908583192756282)) (node (node (lf 3288670247) (lf 747674508118507532) (lf 3288670247) (lf 3288670247)) (node (lf 122610110882003) (lf 122052099375136) (lf 122610110882003) (lf 122610110882003)) (lf 3227925) (lf 1144030867275890764))) (node (node (node (lf 1187973) (lf 1022425976996937748) (lf 1187973) (lf 1187973)) (node (lf 12550758555) (lf 999877188910563342) (lf 12550758555) (lf 12550758555)) (lf 17114587351) (lf 3441023)) (node (node (lf 14161240211) (lf 124805576065060) (lf 14161240211) (lf 14161240211)) (node (lf 15638012103) (lf 999920073488187412) (lf 15638012103) (lf 15638012103)) (lf 909387) (lf 139654889193477)) (node (node (lf 4228079639) (lf 666609712812425228) (lf 4228079639) (lf 4228079639)) (node (lf 62128917192781) (lf 1044919782924877850) (lf 62128917192781) (lf 62128917192781)) (lf 1859763) (lf 1144040761269928038)) (node (node (lf 3959808043) (lf 1044912086343729164) (lf 3959808043) (lf 3959808043)) (node (lf 8191327264458147414166) (lf 120959567183904) (lf 8191327264458147414166) (lf 8191327264458147414166)) (lf 3227943) (lf 138553499222112))) (node (node (node (lf 13624254603) (lf 1022424877619511318) (lf 13624254603) (lf 13624254603)) (node (lf 4228309039) (lf 8559964871516177481748) (lf 4228309039) (lf 4228309039)) (lf 15101305049) (lf 15301926966)) (node (node (lf 963853893275631750) (lf 124807857881144) (lf 963853893275631750) (lf 963853893275631750)) (node (lf 14698504331) (lf 82467130441750) (lf 14698504331) (lf 14698504331)) (lf 2056363) (lf 8265105209906579554348)) (node (node (lf 12013838499) (lf 675616914080448524) (lf 12013838499) (lf 12013838499)) (node (lf 8855446076609772716176) (lf 990906277566218266) (lf 8855446076609772716176) (lf 8855446076609772716176)) (lf 210015244632158) (lf 119860995244086)) (node (node (lf 95119232770189) (lf 7674512145478718750734) (lf 95119232770189) (lf 95119232770189)) (node (lf 8265118743802991411352) (lf 1044925280483147812) (lf 8265118743802991411352) (lf 8265118743802991411352)) (lf 3391803) (lf 1135039062123348058))))) (node (node (node (node (node (lf 90119) (lf 138553767755872) (lf 90119) (lf 90119)) (node (lf 1062944631225090188) (lf 5682272792713718054926) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 1794139) (lf 91263223595046) (lf 1794139) (lf 1794139)) (lf 3277119)) (node (node (lf 13624369291) (lf 138003474464790) (lf 13624369291) (lf 13624369291)) (node (lf 4765294659) (lf 693635710636474388) (lf 4765294659) (lf 4765294659)) (lf 1892579) (lf 139647037456438)) (node (node (lf 2214797335) (lf 127558583386168) (lf 2214797335) (lf 2214797335)) (node (lf 121510062301387) (lf 972859988789952534) (lf 121510062301387) (lf 121510062301387)) (lf 7315497005) (lf 138553767329836)) (node (node (lf 1351717) (lf 6125012663782550487052) (lf 1351717) (lf 1351717)) (node (lf 14698602707) (lf 1044956070164627482) (lf 14698602707) (lf 14698602707)) (lf 17114783983) (lf 138553095569462))) (node (node (node (lf 1597587) (lf 1022424876948422668) (lf 1597587) (lf 1597587)) (node (lf 11216124826914795094032) (lf 7969687072256372719630) (lf 11216124826914795094032) (lf 11216124826914795094032)) (node (lf 9224371956382669815962) (lf 972891874627551294) (lf 9224371956382669815962) (lf 9224371956382669815962)) (lf 3539287)) (node (node (lf 783705509597364358) (lf 124809334964250) (lf 783705509597364358) (lf 783705509597364358)) (node (lf 8412670170696942895236) (lf 1044916484389994516) (lf 8412670170696942895236) (lf 8412670170696942895236)) (lf 135805324288199) (lf 981902372551442439)) (node (node (lf 6107389979) (lf 1022435876628267088) (lf 6107389979) (lf 6107389979)) (node (lf 8117504253868195217548) (lf 936831191234363414) (lf 8117504253868195217548) (lf 8117504253868195217548)) (lf 16175194343) (lf 1008922876441264174)) (node (node (lf 88859811120682653817520134) (lf 936825693675978764) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 990910679573217428) (lf 107756703318048) (lf 990910679573217428) (lf 990910679573217428)) (lf 3227913) (lf 9371909862027747311674))) (node (node (node (lf 1171591) (lf 124804099719182) (lf 1171591) (lf 1171591)) (node (lf 34638307581975) (lf 7305658328797149446158) (lf 34638307581975) (lf 34638307581975)) (node (lf 8523620447) (lf 990910678565584966) (lf 8523620447) (lf 8523620447)) (lf 3375473)) (node (node (lf 1204243) (lf 138001997414432) (lf 1204243) (lf 1204243)) (node (lf 5973286983) (lf 972858889278570516) (lf 5973286983) (lf 5973286983)) (lf 132506789404841) (lf 138553498271751)) (node (node (lf 2214813719) (lf 6051171644292049518604) (lf 2214813719) (lf 2214813719)) (node (lf 14966939791) (lf 8560289131788860375062) (lf 14966939791) (lf 14966939791)) (lf 16175177937) (lf 123159530864736)) (node (node (lf 7046766629) (lf 120955674689548) (lf 7046766629) (lf 7046766629)) (node (lf 135804250415303) (lf 118753161887776) (lf 135804250415303) (lf 135804250415303)) (lf 3326231) (lf 1035953272311824460))) (node (node (node (lf 1646737) (lf 138003474448404) (lf 1646737) (lf 1646737)) (node (lf 16980074669) (lf 999920073085534222) (lf 16980074669) (lf 16980074669)) (lf 53332689952801) (lf 963865983540641799)) (node (node (lf 117110136316053) (lf 1022424878693253158) (lf 117110136316053) (lf 117110136316053)) (node (lf 15638077641) (lf 693636809745448982) (lf 15638077641) (lf 15638077641)) (lf 1941731) (lf 981883686356729900)) (node (node (lf 4228046863) (lf 666609714825691148) (lf 4228046863) (lf 4228046863)) (node (lf 12396716473473078722576) (lf 120956614213658) (lf 12396716473473078722576) (lf 12396716473473078722576)) (lf 16577781975) (lf 116560715268150)) (node (node (lf 11745452195) (lf 8560226075896518934540) (lf 11745452195) (lf 11745452195)) (node (lf 1777753) (lf 1044949469739221024) (lf 1777753) (lf 1777753)) (lf 3244337) (lf 1144046260975550576)))) (node (node (node (node (lf 548875) (lf 1144040764491153510) (lf 548875) (lf 548875)) (node (lf 34637904994319) (lf 675618013189423118) (lf 34637904994319) (lf 34637904994319)) (node (lf 1558297154224209946) (lf 936839987327385638) (lf 1558297154224209946) (lf 1558297154224209946)) (lf 3227973)) (node (node (lf 81000834017446539126980612) (lf 137999044313114) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 14161600707) (lf 990876590349172756) (lf 14161600707) (lf 14161600707)) (lf 130307766132901) (lf 125356808904762)) (node (node (lf 3825410069) (lf 124809468690494) (lf 3825410069) (lf 3825410069)) (node (lf 121509793849485) (lf 6125057705276382412822) (lf 121509793849485) (lf 121509793849485)) (lf 16980484325) (lf 9372026947921477763116)) (node (node (lf 99517413499043) (lf 7305604284502109274124) (lf 99517413499043) (lf 99517413499043)) (node (lf 14698569875) (lf 90164114522144) (lf 14698569875) (lf 14698569875)) (lf 2089213) (lf 1144037459110920246))) (node (node (node (lf 172037) (lf 138003474382860) (lf 172037) (lf 172037)) (node (lf 12148170899) (lf 747675606019473422) (lf 12148170899) (lf 12148170899)) (node (lf 139103053766869) (lf 120960775290942) (lf 139103053766869) (lf 139103053766869)) (lf 3391835)) (node (node (lf 3288473615) (lf 1044959918455324698) (lf 3288473615) (lf 3288473615)) (node (lf 12027664485213765386246) (lf 990882087907393556) (lf 12027664485213765386246) (lf 12027664485213765386246)) (lf 9076870068535266394310) (lf 125358687969366)) (node (node (lf 102264984453258) (lf 1130525566220091472) (lf 102264984453258) (lf 102264984453258)) (node (lf 8707854109071898083468) (lf 1044917583901868054) (lf 8707854109071898083468) (lf 8707854109071898083468)) (lf 1958119) (lf 1144039661355647022)) (node (node (lf 783718705347707014) (lf 1044912086343483404) (lf 783718705347707014) (lf 783718705347707014)) (node (lf 1761367) (lf 14764343328) (lf 1761367) (lf 1761367)) (lf 3195149) (lf 1135030263882711098))) (node (node (node (lf 598033) (lf 1130525561790906382) (lf 598033) (lf 598033)) (node (lf 172627486793770) (lf 999877188910448654) (lf 172627486793770) (lf 172627486793770)) (node (lf 8523604055) (lf 1044956073788506192) (lf 8523604055) (lf 8523604055)) (lf 3449251)) (node (node (lf 10403094675) (lf 138003205521440) (lf 10403094675) (lf 10403094675)) (node (lf 7047028805) (lf 7674728321559367811092) (lf 7047028805) (lf 7047028805)) (lf 1080992019110461608) (lf 126459139121254)) (node (node (lf 2214780943) (lf 639588117061419020) (lf 2214780943) (lf 2214780943)) (node (lf 1071978771065159878) (lf 84666556350490) (lf 1071978771065159878) (lf 1071978771065159878)) (lf 2023651) (lf 1080983769416859738)) (node (node (lf 11342766245) (lf 120955674755084) (lf 11342766245) (lf 11342766245)) (node (lf 122609976631447) (lf 891820483057057824) (lf 122609976631447) (lf 122609976631447)) (lf 3440927) (lf 138552828133462))) (node (node (node (lf 7379454317793767374980) (lf 1022401787874983958) (lf 7379454317793767374980) (lf 7379454317793767374980)) (node (lf 138550948823212) (lf 675621311724306452) (lf 138550948823212) (lf 138550948823212)) (lf 123710025212121) (lf 1144009971924451374)) (node (node (lf 954862087049461892) (lf 15234220080) (lf 954862087049461892) (lf 954862087049461892)) (node (lf 13758980291) (lf 7969687076654419230742) (lf 13758980291) (lf 13758980291)) (lf 1958115) (lf 1008900880973873196)) (node (node (lf 10551960982613441822734) (lf 990873291277369356) (lf 10551960982613441822734) (lf 10551960982613441822734)) (node (lf 16174948557) (lf 936833390257618970) (lf 16174948557) (lf 16174948557)) (lf 2089211) (lf 1080966172666970166)) (node (node (lf 12550758539) (lf 1044956069225103372) (lf 12550758539) (lf 12550758539)) (node (lf 123709622509781) (lf 122060555403296) (lf 123709622509781) (lf 123709622509781)) (lf 3424567) (lf 9371927891819419615318)))) (node (node (node (node (lf 1138823) (lf 1144052859924365424) (lf 1138823) (lf 1138823)) (node (lf 1071952929991475342) (lf 7674521152677973508110) (lf 1071952929991475342) (lf 1071952929991475342)) (node (lf 121510733439131) (lf 120960238354480) (lf 121510733439131) (lf 121510733439131)) (lf 3260743)) (node (node (lf 918813498284261508) (lf 124804905025562) (lf 918813498284261508) (lf 918813498284261508)) (node (lf 1459208065542299652) (lf 81367081943060) (lf 1459208065542299652) (lf 1459208065542299652)) (lf 8707908163813707907236) (lf 963882479503720524)) (node (node (lf 5973155865) (lf 1022435875822960708) (lf 5973155865) (lf 5973155865)) (node (lf 130306960662733) (lf 7674593214670058078230) (lf 130306960662733) (lf 130306960662733)) (lf 15906480301) (lf 963865983540707374)) (node (node (lf 6641602578041397330052) (lf 8191048000041778364428) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 121510330785989) (lf 120957285204000) (lf 121510330785989) (lf 121510330785989)) (lf 2072801) (lf 139654889193526))) (node (node (node (lf 1220741) (lf 1022399588314824718) (lf 1220741) (lf 1220741)) (node (lf 12148170917) (lf 882783596853854222) (lf 12148170917) (lf 12148170917)) (node (lf 1135030266232520916) (lf 1044957166320730174) (lf 1135030266232520916) (lf 1135030266232520916)) (lf 3375457)) (node (node (lf 5435957261) (lf 16844718112) (lf 5435957261) (lf 5435957261)) (node (lf 14430036163) (lf 936830091722620948) (lf 14430036163) (lf 14430036163)) (lf 1908841) (lf 1144031962157006934)) (node (node (lf 981886983751221386) (lf 1130525566756962392) (lf 981886983751221386) (lf 981886983751221386)) (node (lf 14966988999) (lf 990900779739562006) (lf 14966988999) (lf 14966988999)) (lf 1958063) (lf 123157382692918)) (node (node (lf 1035923583015338118) (lf 7305649320498383061004) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 52232641372183) (lf 114354578456608) (lf 52232641372183) (lf 52232641372183)) (lf 3244303) (lf 1135039059975864378))) (node (node (node (lf 1253511) (lf 124804502323220) (lf 1253511) (lf 1253511)) (node (lf 1414164371814563866) (lf 936826793187852302) (lf 1414164371814563866) (lf 1414164371814563866)) (lf 14967070935) (lf 3359103)) (node (node (lf 12013723795) (lf 138003608223776) (lf 12013723795) (lf 12013723795)) (node (lf 13490512069) (lf 8560226080294565445652) (lf 13490512069) (lf 13490512069)) (lf 1080992018976014504) (lf 138553901244518)) (node (node (lf 6375612431) (lf 990869992742436876) (lf 6375612431) (lf 6375612431)) (node (lf 1071978771065127054) (lf 972862187813208090) (lf 1071978771065127054) (lf 1071978771065127054)) (lf 2056403) (lf 1144037462735044704)) (node (node (lf 1400875) (lf 972854491232059404) (lf 1400875) (lf 1400875)) (node (lf 135804653068439) (lf 999906875724562464) (lf 135804653068439) (lf 135804653068439)) (lf 3227941) (lf 1144034166347645018))) (node (node (node (lf 9597722763) (lf 1022408384944848918) (lf 9597722763) (lf 9597722763)) (node (lf 4228341807) (lf 7969669061156398088212) (lf 4228341807) (lf 4228341807)) (lf 15101321433) (lf 14228168758)) (node (node (lf 84023517546404981246148614) (lf 124809468690480) (lf 84023517546404981246148614) (lf 84023517546404981246148614)) (node (lf 1794251) (lf 738672804677025814) (lf 1794251) (lf 1794251)) (lf 1859787) (lf 9371783753541599313964)) (node (node (lf 2617548835) (lf 675616912067182604) (lf 2617548835) (lf 2617548835)) (node (lf 16174948497) (lf 1044919782925123610) (lf 16174948497) (lf 16174948497)) (lf 2072813) (lf 1080976068271767606)) (node (node (lf 11068532859376786292748) (lf 6124985643284297842702) (lf 11068532859376786292748) (lf 11068532859376786292748)) (node (lf 123709622509721) (lf 747687702258040868) (lf 123709622509721) (lf 123709622509721)) (lf 3277113) (lf 1135030266030194778)))) (node (node (node (node (lf 1204363) (lf 124803965255692) (lf 1204363) (lf 1204363)) (node (lf 62125695688749) (lf 8559964868217642598414) (lf 62125695688749) (lf 62125695688749)) (node (lf 9224371956933029675210) (lf 122052099424312) (lf 9224371956933029675210) (lf 9224371956933029675210)) (lf 3244369)) (node (node (lf 9961448974183116652550) (lf 1022431474957811738) (lf 9961448974183116652550) (lf 9961448974183116652550)) (node (lf 125907840344261) (lf 936830091722489876) (lf 125907840344261) (lf 125907840344261)) (lf 57731273252903) (lf 117661972357206)) (node (node (lf 118757524684948) (lf 1022435875957178438) (lf 118757524684948) (lf 118757524684948)) (node (lf 121509793800333) (lf 82467533291542) (lf 121509793800333) (lf 121509793800333)) (lf 8523751535) (lf 8855274920576303972398)) (node (node (lf 8412526040113757855876) (lf 76969572302860) (lf 8412526040113757855876) (lf 8412526040113757855876)) (node (lf 121510599237781) (lf 120957419438112) (lf 121510599237781) (lf 121510599237781)) (lf 3514795) (lf 981901279482298426))) (node (node (node (lf 122887) (lf 124804099473422) (lf 122887) (lf 122887)) (node (lf 99517749035156) (lf 120955808776206) (lf 99517749035156) (lf 99517749035156)) (node (lf 1826911) (lf 8560226106682844512324) (lf 1826911) (lf 1826911)) (lf 3457383)) (node (node (lf 9731956877) (lf 16844832800) (lf 9731956877) (lf 9731956877)) (node (lf 8486466154191170060422) (lf 120956211626004) (lf 8486466154191170060422) (lf 8486466154191170060422)) (lf 132506789404901) (lf 1035951068658057312)) (node (node (lf 1812111373) (lf 127558584336488) (lf 1812111373) (lf 1812111373)) (node (lf 14966988943) (lf 8560226081394077073430) (lf 14966988943) (lf 14966988943)) (lf 16175194345) (lf 1080966177230815290)) (node (node (lf 3825541159) (lf 76969975087116) (lf 3825541159) (lf 3825541159)) (node (lf 119311441748167) (lf 127550328602656) (lf 119311441748167) (lf 119311441748167)) (lf 3277077) (lf 1135024767532449868))) (node (node (node (lf 1253509) (lf 1022431474555158548) (lf 1253509) (lf 1253509)) (node (lf 1126002723126591642) (lf 8191237152325639897102) (lf 1126002723126591642) (lf 1126002723126591642)) (lf 1144037465621479638) (lf 3473791)) (node (node (lf 7748434236364146507923) (lf 1022425978070679588) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 14027399365) (lf 1044956069761974292) (lf 14027399365) (lf 14027399365)) (lf 909355) (lf 139654889250942)) (node (node (lf 6375563287) (lf 6051198665889813790732) (lf 6375563287) (lf 6375563287)) (node (lf 12396716473473078755400) (lf 747682204699901978) (lf 12396716473473078755400) (lf 12396716473473078755400)) (lf 1728691) (lf 138554572701808)) (node (node (lf 11745468587) (lf 990900779068473356) (lf 11745468587) (lf 11745468587)) (node (lf 9076798002144061571222) (lf 1044943972181000224) (lf 9076798002144061571222) (lf 9076798002144061571222)) (lf 3375405) (lf 1144037464882528352))) (node (node (node (lf 10403045515) (lf 1022425977131155478) (lf 10403045515) (lf 10403045515)) (node (lf 69823216672815) (lf 693635708623208468) (lf 69823216672815) (lf 69823216672815)) (lf 15101305041) (lf 131950321729590)) (node (node (lf 117657945956486) (lf 124808529051704) (lf 117657945956486) (lf 117657945956486)) (node (lf 1679437) (lf 82467533094934) (lf 1679437) (lf 1679437)) (lf 1663147) (lf 1135026964408254508)) (node (node (lf 11476983971) (lf 990874390789013516) (lf 11476983971) (lf 11476983971)) (node (lf 14430150867) (lf 8191291202118238208026) (lf 14430150867) (lf 14430150867)) (lf 210015244632126) (lf 123159530176566)) (node (node (lf 11611234445) (lf 7969660050658608447502) (lf 11611234445) (lf 11611234445)) (node (lf 1008925627905638552) (lf 936838887815708708) (lf 1008925627905638552) (lf 1008925627905638552)) (lf 3473723) (lf 9372026973210245202010))))))
set_option maxRecDepth 524288 in
private def p21160 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x13cc1a8464b85120afa324c39d080119160f48cae8107011c0414643890a33ea315c0170c55190641c8cea8c7715c462a463584ea31d230bc03119c9062e018818a831300c40c4429580660a52047c02d011d03de02080f681c700bc071409f807e027a0d3c043034d069602181a4852f00cc14b41a9808606a2158c04505610ace02282b2855f011415745e98c8a17a2307c6450c2d182e326860e8bbb19342ee45bd8c9a16f22f8c60b0be1174630585d08b9718ec2e546238c961902308c64b0c91182630486108c331824311460d8c1218622f5c6350bd51816329860c8bb7194430245ad8ca2176a271c64309c5014e2d680528b5716ac02945a58b4a014a2d1c5a300a5341e13d812904a1328e0248ca299eb0dbc67a4d0583be339a653c04b194d32860258ca0996f121465b43fb80920fea64ec571193932460e78c90991300dc64441af809606ba0d8c04b036106ce02581b2836f012c0db42bf809a0afa2c6c56f0b1906d602581b4833300e40cc44238ae2108a210c5710841097e2b9825e884f15c4213441f8ae2107a212c5710849133e2b884ce813300d404c4097806a025a0c2c48b03090a46244829081df00dc07740eb806e03aa074c03701d112d624384b481fb012407e41018092040207fc04901fd029e02380a6813700d404d40ed806e03b207dc04901f503c601b80f0892b121424a4499890a1262259c487096512c624384b0895f121c25741978072065a0cfc039033d066e01c819a833b00e40ce42a580760a92151c03b05450aa601d82a8854f00ec15342ab80760aaa24bc485092d126e242849a999b15c46664cd78ae2335a32ac04b0ca9340e141844f0a45020e053808101061402680c41502650a3e15f8489051e158267fc97714da04fc570438b87120e2c0154cfd808e012c10b47f7888e11343fb45238a46161267dc48b09f2066c103462b80460be43154cf986fe0ea24ecc9d9159205045e44cf7827605044ca4cf58a5233ce176835495bb2b740a089ec99e328844a2813f13e533be5ac8b0902b628fa2fdc017003204c22d0c5a10bf5178632585e0969304fc4464a9596962a5c09f899c93372d244cd813f15292b362248408958711242be49dd959a27740a08bcc93a700dc01a803b10b32b0c5e0814113a5209642c8825028222f2676c1df040d169e32685a700a533a61b3887199d2014a2eac0530baa062241cc871109e20f41ea8147107121c60a7814910e20f544564ceb91ae223c42083d502b621d22e1c6510b8516ee32985ba8c9f17d42f3462b857e0d622f7c64f0bdd16d632885b48b5f194c2d745d58baa16922d4c0530b5218aa674cce90b4d18a63148ce98c9a187a2ebc64d0bad04d6060806e826704d400f813299cf14ac10c4ce583860622671c17508d93386119823105dd337e13a858098e311b4316cc710c59133e1c084ce99bb049c12a46038c16180a31fc64b0c7d336e13a824e995f15cc29a8501083a0bf417d8caf04bd3366290857c995f08c46574cd789ee156c212424981ea092266ac5370a01334e1ae846c99a30dbc1a94ccf85da0c92666c2f1070210b42124ccb8b52014a62bc57309fe07b40f78c568beb19342fa45f983a613522efc6350bf116862d085de9993147c2be46418c82138a663c50d197f0bdc65f4cb38ae6157c11882331966109a662c1e90a01330e2b981e90a6a16342a9825e99830a8419246598abe0e9a31cc6590c59167e2cf863887ff035409843fb81aa04021c2c3fb00d60ffa1c1c383070a00aa1f1c5730b190f761f1855107b932fe2948500997b0be417a802a997714842bf4cb9890e14bc15e85670969323e1768c8e996f07440e784948cab121c24581b08c63167c318462f8caa18ba65ac2fd19670bec01542ef85e60bbc015459d8b3a18ba658c027026132be119802a995b1224245802a8c37192c30d4c8f8a2e323a655c51f0afd32a6242850f0929329e0c081b6994b07a410c4ca3823603ea650c1af0a6206ca2d4c6450b51327e01c81cf02f2066a64ec3870841326e06980d10ac132662a9855f07b50ef61de83c30ac1325e64b8ba3039a2eca64bc1c903962efa648c17903312f6e5e182c917992f666488bd905962f9a5e7cbcf058a0b0c5e84bcf97b60b2c5e74c958a22142c26848c5918a0b144644c9399262f7c1618bd899270b241678bce82ff05fc0f84c9185a60b3c5e84c8f8ae6078c2804c8d8a5e322e17685009903012c6404c89819e03a2643c1c9049532160ef851719070bc42804c81836600a415f43cd87a60f342b04c7f8a920df263ec04d05ba01ba63dc4870ade158c2b04c798402025601a80948bab194c2ea4613839e012c0bc81b28bfb194430945cd84ae05bc2fe86550b9931de1c0842918cf15c42298c6698eb095c639cc610afd31c632c86368b3b167432d4c5598aa109a637c5fd0c0216742cf865b0c6215f4636c4dd081507e628381f8892712142494c6b8ae20bc42124c5b8ae2316a634c571070e115c633c2f7083d31962b8838708ae0bdc2134c63890a0a8424d4c618cb6204e32a85fc83f302340fc47b590261ed413288109027204c223827b0b02317e32d859d0bfa048c1284c5d85c6135262dc2f7070e109a32bc6590cad3166046814298af109462ac38d071e00aa267c42f083d1336266806d099d) (ReplayFast.packedGroup 6 0x36165e182c5178a0de61bc84048b6701940fa804f00a20b0464a8d9705fe023c2d885b30bae18640c48177173a36142308379178a0b141af8bc30a72367e25584d49b2f325416082a305122f0c6cb82c5146a03045e24d9d83162f1c5e4847b1b3715e421e4d9781160274062818b178e32546cacd8508f62f226c2c18b178e060c1608404992b062c6c28bc68317062c1638bc305a22f1457f833706762f2c63fc1691469062e1638bc305a22f140c583f9867628d20c5c2c717860b445e283371796060c0b18839169d060e0c18bc7059a2f041688bc50582018c16a8bcd058e2f0c144818b07f2060c5e382cd17820b1c5e1828905a22f141608d9703062f1c1668bc105820b445e282d5179a01a463f836f0542134263fc183178e0b445e282c103160b545e6806318fd0fe664a837d097e0a921fbc079012d062e0c18bc7059a2f040c583f7072e2f221fbc18303160fdc1d38183178e0b4423f8bc487ef062c0c18bc7059a2f041d18bc88317060c5e382cd17820b1c5e1828905820a8c0c18bc7059a2f041688d9483070144160811b15fe2ed40c183f7178a0b1416582d317862f045e6864b057212ac24e8b9d048a366c1fc82a709222e3c0bb818b034f069c2d685d29b37060c1fb8bc505962f046c2838487ef12041fb8183070936665e082891b2f325415143f787ee364e5e68d91859e363e6c28bc087ef0fe408d8aff00c601a4160854906fa135c28882a109362f046c782c3146a2f0c19b81691795060e03183f307ee36446c98bc1030636565e28c9586222f220c1c2ed1b262f0408d8aff00ae017c03482c1117a22fc16282d317862f341df83c707820a2415e8bcb192a13542b0852919ea140404081830056036c0af8b4e9b2701a416082cf05860b2c5e68bc3178a0af41b784d49b230b046c98d9118fe2f126c8c2c1058a0b2c6c88bc29b270b045e68bdb059e364615b82a31781363e160836f06762f0c5ed82c309ae12445e04d8d80e6027a6c5c319063e2f141658bc09b1305a457f4d8785962f141618337178536161ce8bc89b0715fc630824e9b0301ec06180968023332c02985c50c1a03dc00882ae9aff0b4423480bb19d135f624882aa9af70e1c1ef4d7987060ea26bbc0af015a2eaa6bac0bb016228c21b2c02f006600c455541a9837a06a21afc35f009e0d92697c2d11261306e5d78c1b08d2305a3edc38b07bd192e16b864a8f9b05dc0c4476f9a5e1dbc2398d75085e1f6c3f3857d1aba19842cf817508d60fa422b87cc9aeb1dbc239859a9ae704740784d718a5e1402697c5791a5d35be03f81309adb02fc04d476f8b1e1dba6b5c15b14691dbe22d876e8c7307a412f45c98c7217226b4c3e90f99359e06a80fc9ac7102c31886611ac5359603180ea9ac735742be4d618a5e159c15e84ae9abf0ba426b4d5d85021602270c4e104ad160e14185250b05356e0ef82189ab3077c2804d4d879a0d4a69dc25b0ac134be3b787fd1a5e353440b4d2f8b26202c6978d3b0fe5355e0d182488c4332f428045eb8bd618826aac5670ac134d61b682ed0a5e34d26a9c0770055354629a858c8edf11cc3b74d4f823203ea6a6c57d05021ff409285810cb618bc204476f8b361ff44058d2f0edd352e092840a8f17051c0a58b288f0b01b40348404877303d41dc4783823603fa3bbc27d04e61c7a3b7c45d0fe515f63c9857d0b1e165c3ca84470f1519fe03382a48afb1e043c9867f0afa18de17b84ce8afb1e142be87930b2e1dbc3c5457d8f26165c3c5858f0f0210d43bb82eb02ea049420586390c6e11ac1f4857d0f0535261bf83a69a8f0e045a04d4580c60df26a1c1e91a8314dc10a4b4185ee107a532cb41029e299269fc2030a0116ee2dd85a4832b065469ec513093534ee2b28d398a661632698c06308091dbe33f817517dd19fe33f84530f261e2c33f8d3b0f2a10fc0ba84570f060fa423586370cae1dba683c45b0b3531be11585608cff19fc2cb87928d0318c433085808cff10fc69c8c6e8afb1e2c3bb859b0ada1e543c0837f05d61a0433f8175024a102c31886390cc218dc66c857d08d61ed428d83e7090e159c15e8561095e12d469883e098df1e543c28793024a31bc6834d3b8b1e1e4a69cc78b0f0a10fc22e8d2f0f0534de03d80948edf160413d82650edd31d61788c749a6b0af41a74d33851a0a8a698c1d1030206bc2b680d7197a03ec035806309ae0df4287835304221402697c3e90c5931660928c5888eb0bc428882a11a2611d41924d2d82fa065a695c5190a0134a621683811a26339415082e9080604741d54d278a5a158c16d82e9095d34962968563096a12bc0e884d6814307ac050821887eb07440d742b580d6316c15a83f51a4720e41ee4d21852a18240294d1f81060d4a68ec07f014d30ce10c821b03ce06ca5f6c5eb0b552d0e5f68b4302a230ca68dcb53076a2d5a68cc235004204ba68bcc9b01d134562d585eb044d341e1328d069a270e0421682a1074918b60ba81250c59344607b8d0f8b86168a683cd070edd33061b682ed0a2210cc6604d0d8a223302685c0d5025d34261b682ed069d33ee2168ceb8702107a62cc17518b118b6204862d08d5339628882a1092532be1e0840298eb10ac20f4c55886a0a9a41cc0d501f5194e09282eb081519462d585eb045119360ee825686a3)) (q (ReplayFast.packedGroup 6 0x46406680ea832701a40c980f09bff11fc1df4dfd8632025a6fdc2d3059e24522eac1770ba937e61d1831f055137de00b8055012d37d627784f7069d37ce6ed80ea9be324c423489389087010c01f88429b9b0b6c6e64def90c611a442f4ded918204ec44d4deb919204ec44f4de99256379e29d88f49bcb041c08688831b5e218a6f1c0cf01dd378664480571b7536be08c8dae9bbf240c2b589329bbb200c402c4b91009376e00f80969bb30114020887e9baf153c2ad83e1066e0f7a6eac487091606ca6e9c92b08d224ca6e8c4850916074c0cd4dcf890a12241ce82a69b9b121c24483c1057d372e18882df0549372615283a89b7700dc6dd4dc780a6182414b4dc585be030c18a837c9b87196c40982509b8320b40a088649b7f23444168141027a21946d188a6877f030c1df4dbd97da088a491cc9f042922264918935076a22226ddc0cf00f232b26dcc39f1ae516a62d483ec9b6f16ac2ef8c869b6b139427682189b67327c6d48db18a26124a6d7c0cd01d136b614482a687b30bdc1aa43d187a20f642b04dab819a046407e4da982f2065a6d3c4b507ea12ba6d2c49b03a6124a6d1c11d191136865208b0b02ce2f2a6cec2f10856108a659c55f1965366627f81ed03de18ea6cac0f51689364e178841e9b230ea418f83a69b1f0dfc2b04d8b80c603fa6c4c025035d361e07a8b0a9b0b158c2a246118c2214f26bec06301f50f8e29983e29967109c17e8cb29ab30af42b383da991b121c6464cfb88a231d2679c5af0bc9067e0e9819e99c70db46674c958cc2167c671480985420eaa3dac7b510111f6e1be80c106b103e6012801f01f21f6a5edcc8d057d036606c80d70ac12f0e03b80bf012a025c0538bc185da14dc198453183ce06b60d685310429274e130812e865f03240714327865e13ac193464986460c3c28046178a2612522e9c61f06c1171e30685c686af0a1c14a435186a20d5a2a2c52d0b19134626a83f980d2100a1e3c06308050efe18c837c87270bc467d43798a6633ca1bac4e509e60caa198c5171ab10c6e06a8ca286130b242d3418b86120c6c28041838726158200ac015174901c6240837c802b062c5e38183058200545e182c505862f145e08d87179100561608015134201c41988bc505962f0414482a3063e2f2219cc0db00f2096c09b43318306062c5e382c1030e01c60c58bc700e22f141658d8e80e300544d0818b178e060c16088bd117e01c418a8d8b066e0ce419d8cf506da100c1e3858d0b36100c13583bf1a2e0eaa038c01513420ce419880c3117a22fc6c0809b003b08142804015858201c400a8bcd17b60b4c1678d99178900560388015171e00e40c58bc703060b040e98379178235f41ba801d05123614037437980e20b2c1bc437589220a9a038c015171e00e40c182c100e200642a281d300de0dd451a80c1178a0b2c324437580320b0401c818303a601bc045818b178e027406283f903162f1c0c182c109a20dd22d9c0db0ac10dd600c803903a60dd403745458a8a2f32038c18b178e01c46c944d183162f1c1e083c91b122f2a038c18b178e01c41fccbc30586363a038c07103162f1c0c182c107f2154425383c70c96100c23e83aa87f300545c781d3030600e463e818b178e0b0445e88bf07f232545e082cb178a16cc26885608b670efc1bac3750805134600a8237171d0fe600a8b8f03a6062c5e388bd117e0fe45e08393092215841fec17d03350fe600a8b8f03a600e402688bd117e0b2c5e283f90336065c24781fb067218821fcc015171e062c5e388bd117e05f42b08391179101c60c58bc70b6601c203ac23b01d101c60c58bc703060b0445e88bf00e22f041618bc300ea04e664d80ea80eb0f1c2004071802a2e3c0c58bc703060b0445e88bf047a03b401382a7054612445e68bdb19360b4c1e38bc506da0ff2028c1cf035d013e24884d6802b062c5e38183002a2a6c0278b4f019e16cc075404f83ea005454d807100a22f041658bc503162f1c0278075011e2f2417f839f1b3901c626881f500e2005454d813903a22e740bb85b10bae185a028c4d103ea01c400a8a9b027207445ce817703162f1c1d08183009e014416080eb004e033c1518b4f03120bfc03a85d713a504e601b818b178e060c1608c7d00de2f0c00c82c317820e84075401589a201c40fa8bc9027e2d3c00a8b9d02ee0fe45e081390ba628d209cc18b178e0e740c182c100fe361c5e282c502722f0a6c3c39d08f610121fcc2c305962f0c5e283f900e2134400a8b9d02ee07d42e9c20d0ba6185a4e9c5b1011d00560c58bc703060b0402581d100de00544e982c30596361c5e18bc5179612ac15f83c9067631fe63f8afe8c9332545e044d1979a13442a2c18b1b222f1a268cbcd05a60de65e2818b1b2a2f1a0c3c481080901c60c58bc703060b040388bcd17b60b4c1678bc517820a2464a8379054501c603281f5030e0b040388bc105860b2c5e18bc5018228d42a285d3041a13422a2cbc105962f141618bc300ca061c02882c1031205dc268cb9d0956134426a85450935174e02785d30b6a3632268c06506ee13422d9c39f179101c62d9807100e601d451a8b4f01822f141628bc3192a19226cbc0cf01d519265e4813985820a24151818b178e060c45e88bf0c9210141df83c70856158412d80db0271) (q (ReplayFast.packedGroup 6 0x16840fb4f0d8a4e12ca31ac5250c6934d622a8d3485371444177802b05360c926aac4871aa9035e06b81009e1714d410c4409889a1022784c2b705210aee2b382ba9aab0e1c6aa425784ea107c212843f0242095c2c04f07804a04ba782c1d104250af61c38457057a319264ec0d9020131861c38427193a0bc421e4acd8c26085212bcc6104ad0af62b382bd1ab20c6c1f24ac383a206d2250c1a309411676566859d15853c0e0ed82549b0709e429281dd1b053c06732812e8aff048c13d8dc30afd3a4e28484929d173a24745841e9b6f07246db4e8f832e3a3c7494eff81323a3403e84249dfb15942b04efb846e158277cc38708b2109a77bc45b1a7129265d28b1b029e292277ac25f0aa616323f5c44f0fd53bce1b7854a871b335c1c684249de30dbc7698ee4990b15c42958c849ddf1fdc4064eed8a563312738c52b1ce13bae2b7853519893afe7328ebe9dd315bc29a8c849dcf09742804ec1897e152a1c6c38d071e3b042804ee58a160dbc7574ee394b62cac0a78bc89dc30dbc76fc2ed06513b760d084a085770aec6d3462d888618b275cce8305d23ae2257c52d095d0aae17082aa9db70ef41c24ed9807600e424d4ed780aa00aa563c9d7178e05045634ed585e20caa769cdcf06a53b4671580989d9f152c03284d2996b32d4766c4f70ac132d61168cb49d9704fc4d54ec98096013425a4ec789fe081a250c51d097212826edc0631bb53b1664d80ee9d870bdc22984229d8307ac0f3802a9d7f16cc0974ebd8a6e0d3a75dc06b1d7301a426b4b6d82762db275bc52d0ac612c275acbf3148605a4586432185da0c82759cd850999009e0118027025d3ac60ab8a48851b0a3417182a29d5f0bb41954c838a16320a756c157176907de046850703ed2c0651b816916012c9658381691479295651f8b0902d22fba507ca0f177a2bf40b48a32941f29545928157141d3aae5368aa502d227ca754c15714190c861b68354861b0c3419085009d4f2db45dd813d139d1036175840c9d4b38ac04b4ea389ca13cc1924ea199ba3a3c1514cb1804632c274fcbaf157204ec5b342bb809a0aec0154e9d8186396268fc4f509f213fc68f4e9b9c76124c16e8e909d33157c12d8424892b36a425484949d2f326465183e49d2b08c4733825e9d27135424a4e919b4a13542494e8f99ba01b41718197092932de65b8d99892a317424d4cb39b3232cc12f4cdd893636940cb44e385d6138c3018cdc9d1b01e404c4cb58abe08bc65a84269d170bf40154e89871a0bec20f4e858a2e0cb2738c1df0a1a140267dc38719f5399e01080250261004602080108b8b0b1c2e24e17838a385a690c2c31a4135fe08a8d7e851f01341474e4b85aa39c270ac1071c2903e602f80f89a9f03346a744d185d2134223ac43308e9190e27386429c4f14b474245458aca1512065c10b019538861748e669c3b02d470e4de5822a37921abc2c706ad06260e281888edf10fc3b74d5d888e357215ac453056935e60e98e4a81cb03946bc404f83a6013a6c6c2e31c4d1f360dd87cc9aef02ac6c640b1816235da6bac0bd1ae90d2e05f834a9b9f01dc7104dad85ae36b266dc2e11b9d324601c8c9098e709d46398cda9d0f076c66d4e858ac6369a52ac14f02a62952730c22f1cc1136e29581df0429136626c84db1b053a0e17484048a8b14b42a283d509693a0616880bd0b4539fe061809a9c970b8c725439b87361582065c3b5019603da73ec537014d183e29b8d1c8b8b01141da80118022183c00085c501ed39ee24981989cf307043e64e77801e027a73ac4eb06a939ce29b83529ce30734737c1170b4d39b6286854a801700cc30585a700160a52735c0c306320fda734cd250999393e08e8e4f01d5399e2a484d69ccb021c04285009cc732dc0d94e61845a00aa72fc029033101460bc80509cbb14a4176850b0a0131be31d812b00550f1e2b98c6e8437019c1e34213843613d41094e579cae0c9272dc489090a0a9a72cc079012918d60ee86349caf145c04a83269cab0d443258e3b05da14bc1aa45b381ba16ca729c4cd18c714446314e5182ee0692727c01900260474172806e9c9b0b6c0374805900a1ed26fec0c31bf935e600f8019002600946bc45c781ee171c1594e4b8922134a724c4a90365391e00f80949c8b105421b4e4385c60a9a720c2dd057d38fe0cb8db1033538f618f80969c770a2416b82a29c73159422e8d389c6f0e042124e3580ee02fc04b4e3383a631f2184c045061138c60be82349c5f018c033840306fe1012716c0d91c350a2e14582a49a4301141438d209c5701ec03e85009c530f147114e2789220a926d4c1cf1b51389603480fe9c47046c6b34e21817e025270fc37f07c9185619a83410a0101c61728070855f0b0c14382af052a181430a4e0386a20bb41a78375069714dc7014345868a0d2c2804e1d83ea023a6cfc06900d6367a6fdc1bf1bf5013e171804e9c37046c1e280fc9c3316ac70bc5df049538560e282430495183e3078ccb000a0aba709c033059a332a708c3b51115383e03f8cac913f228c234889e9bff0b046ff891c9c1b14ec4644e0b873e0462704c853022223323f0c4b90fc137ee120824a923b37ec48e82cb1261381e08a810d10c5381605f8e0380ee029a2e9c5a70ba5380608e839f0809315662a82a48233) (ReplayFast.packedGroup 6 0xb94201484981c2216c0a3814f1136170c4244891890a121c6ee487d864a211671a8352904f0e7c21b481b8a921332375c3191cfd170e02386ea8b73121c24482d881ef0b9470040cd819a00dc0248cad09de13dc03b835481c32304070891b02b22422070c5b91bda170c41388c1123239ac47880b911f6043c20a80e1122e38a443e80c901ee038a070c81b123203842ad83e7075220de2bc84369037246423989091182056448d45c3828223022dcc8fb039223c207bc0c90082245447d810f005e121c24485b90b7e170c66582c1123a0b1448982bf075e03dc12288e511cd1e462458489006a317a3b0c485091635541348dd08ebb007c07d47599a9e21f23a0c2011b9d1cbe05680b910891bde3a08147029220da0d1c1a30ded1c4e27784f911ca08520d1c759090a1cbc389827d03451d6627784f90aba121c67e82150432184c472823f04d21bac6e787590e26068c7968ed711223c8c09e875d0ad620aa3aec13d104620b41218e0b10351d664578833027a2362389c4850f21093e24284870b3213320d1c4850f2213e427781a30432068c3ae86f704c209a412746f7890a1d62127c4f909de068c67e824f0aba09bc6e7823f1a9e1c4c09186f71dae051c09e881a8ebb13bc27c848715991d06439815b107d1c4e44b86eb806e122c244807f019e00aa0d1c1a30e6a093e13581a30e2609b437582650e82076c12785ff0c7e121c3ae84ef09f2165410a8edd0ec12396243848b101f07440d941a3890e122c10481b711ca121424381a3101d34be69782d505a6249a697cd2f12711b6624284891b951a1e243848908ae0afa337c6870db2068c3374f2f8b6a027a5a4cb4910a3050409e88509e5b12143844f2b9b220a9276bc81f116a07d4458405d8916122402e8ed690df21bc41d814f111906c60e881b09123224444981f510392d265a488529e530ba46c14f2780ce01946c14f2591ea238c0fa882c9e4723b446e81f51045236e0e281c911b53c8614983a8862b0c541524f1f890e12241e482be9e2f0e8478b4f1d88660a9278dc2690331379e6f3893e9e330ecc43d4f1785c2396a6f4cde9127d383646c8e0d1169383e06a8e0e9e2b0b9c6c1413585ca04d273ac4e51ce93a2e099812f070200847454f1386da0d42788c04d008e12041a84ef986fa0d426c9c3871b253bbe2b2838707c93a5617b8e949ddb14cc176835899a314a4026804705da3342774c52d0ac63b22770c15102962bc276cc2db05ca0d3a719c0391c650f96024804d07c93a5e2a98e969d9b145c6714e7788c62f12726c097013614347154c27809a3932306c2ed062a0a241a945b785da0a6478442b180a6169c30685b71cee0ac20c7c18f184d092613982489d83052452e4e958a660d6216cc2d9057d3a1e774854f1ded370e2b88ecd084d32d62b8838708b2159465a8ef884a707741294d83890e12142694cf383be33ca6aac1d3033107b611881ed04bd27364e6813d176934c65b089bf027a2e92694c2650b3533ce29a821498bf01e401546818d02102a613c1910963324425a8c5f09611f362338c26834f28f40b38b0682ef05dc0d387cc99bf010c2ea4cd582f607c2669c12304a932ee2c8857c8e430a0c13d87208eff1e840a1877e995714a41a747878f56050c3c347938f6e050c3c9477982861de2129c27704a5320e2218b5a8b9b03d42e64c7388b631b617b842698bf0b740e984d696830bc421346638cc6109a56ec52b0a951fb6299834e8f8701fc685475b869e1d4e16d82be8e9f033c3a4c07f025d1c2e19e85008e07090c14246ff870210a420f45d58376175237cc5610b66105c09b46e985da0dbc19243038726121418183bd1a251b9e00f806301d11b9615c85688d8707a466a466380fa0262318c5731dd9188616782948c3707b474a46018ae2320a07cc05701f10c0e1818d288893142422445e18ae235522e5c50b1dc116ee03284d68b432b745f744af8ac612ba2c2c45b1681143e2878ed88a4b019c698452181b203ea270c1e1035d137e14482a4860b204c317830489b314a41a9447599e6088a224c5271d81103e2948620860b1384207430388ea0e4a12bc52503ba188a128c17519a507e617083aa83ef0a4c1d541458c5e102a0a1c14304ea111c62f8cde8287095c26f82510eaa15ec13487031d0e180c3318cdf1dde3a1c301866319be10fc0ed8c730c02172c2ff85e10c36147c26e86c70d8609d426c8d8307020bdc1c984270f8604840fb808d03f205140a18303060a070c08680b9059634521f7c44f0fd9094626f8c7704ae1124290812904ae137c63b84490a4209d412886030b0a198c6558cdf197610fc2dd837f07de35643ad82690e1514863a882690dfd112674386030cc6337c21f81db18e6148428f84df18ee095c2d084490b760dfc1f78d590b3220422ddc5990fe516860f982570b3216822c2c6030cc61804318844918da161226fc25709be1f742cc87e50a3e31cc0ed82690df115fe2dd80e289bf1d2c12bc26d04d6137c2bf838104ad15fe13a85970b2a15fc0ed8e8718e6180c28f86630ea61d3c2208cde8aff1b9c37481271b8632aa26fc6e503b631cc28f85950e91095e217825709be15fa12bc2f704ad3c3e093840c9de714a42858ef28b431bfc3fe81db0b4107de0ed81f71d0d168628f8c7283ef)))) (q (q (ReplayFast.packedGroup 6 0x1e0a2dec11d0b7a04e2347c10f04951a261808e1c8d0700b405585a28cf7019c03284d48cef0b2c1698c3a8ceb00bc016895c8c5701fc3154673802615646708cc48ce3042c0848c228caf07ac05280888c8f07a410a453d89fe0ca2287c2ed006d137e0aa816715f512de0a0813b1311110655989bf02822e9201bc517065100d61218978802700d4009867702861a241308670806b00d43398037002500d62cb803480770104688403984da166a01bc683028609843494035802615ec01a80370d7900d6009857b006a00de28786b30b3500d601c80350026137c34d857b0da2147c281835d0a7a166c32380370cae1aec2208cc88073004c2bd8039007612dc24c86750cf6050c694868e8ceb00ec01c849909bf165436a4035802615ec01a803b09be172c2cd40138d8a004c13586748d8b004c36f46b3807200ec030c509093500de1c080370076018226fc035007610d428a82ed0659018621783aa80bf2a844d4813f16ad004e00985930b1e1b12009c05f006e00d4009806108c2163c0ba8e39080603f435983e9088a2a844d48bc7160e2fac09f816716ae137c51e415b82c6056c58548299482057c50448218abe0eaa403c551075518865a78d6b15fd18262228d868c0f2a8c7658b588bb3044c55e45b18aca35ea26fc01308b635ba10ecccb0c0d023e025804709fe13cc10e400f816a07d473c85d90bae18242d88621001e023a16bc2d709bd1d6610682228e5f14ec1698d148b8332846ad81ae8b7b0e542b04369887a2d0421b431585520da418a85bd055239ac46845bd862a0aa42de835f0dee22322dec47505520c5400f8dfd11a111d61548369919202f445a435f806a122c2448758862b0c5405a82a911690c5640f82a9817202ec397882111e601dc6fe88f481c303840ba85c081c3170407082a91e2e336c1af83151b810d7e1af882906be16f427380e10552336c78b891b09ee0cac2e08807021a00bc17f847512561e4416988f51bce22140e58369008221c2414c0e10552336c49f435f890a121c26680e105520b8424284870a72134c02c806503a20d7a2dec5c1017602e4479435f81c20aa466d8f1712360bfc2de861f06be24aa2dec4e701c20aa466d8f17123613dc19584ef09f216f41a980771a82029a2dec4e701c20aa466d8f17123613dc195803b09de37341aa8077195a031c2e08807021a16f4071482390960524453480781c20aa478b8cdb10c911d607082a919b63c5c47d85c0855317040708475090a122415482e3054a0c7c72183a31052038423a86d905520b8c2e0848509120a9418f8e430746315462f8823090a201a411c469104637ba414c863028220aa411c141105119fe09e88288c5313bc27b88448553038423a86d91a5e170424284891166231431482a9127224c44198df1017637e418f886d054a00bc16b8925008a16a44298791027622ba154c0e108ea231431485c111661b64697848509120aa41d1867f120223fc411885708d202ec18f802f054a0b5c47e80450b520ed443d813b0f22225233fc2a90c5211d407083a308ea1704070856b10c620ac09d867f11450aa607084750c52121424482a9063e246441548c5918a238e0e581cd11d923160dc84870916241c0df81b311d518a623a86290b8203840a0813d10da2314457462988ea17040708629028204f442b8895118b0e8c06788e68c53170407084750c5215ac43183a31cb601ac6cb813d114518a60a085c088eb18a4499890308ea15ac49f44758b82156c07088c505be396c1d3813d114e170c4258073120602cc2428489054a0bfc4728dcb11ea23a446d88e3041a07d423a8e1c8c5318a441648c581c2121424484e70c5213dc19582a505c6231248cc56b104518a62e080e1062a18a405d892a922b051c44248fb914e04ec43246298c5223166ef893e8c53121424480e105c60a9417f85c1062a374c2438933022a231432583af12560fb616883610c520fb2462c92112660b1c02285c1022a03841718915062a374c6e588e30062360c0dc85a9075e36ac48e4881828e2202410c0b901662082441c115020e220a45ec91d124122ce08a88b182262402445c8af028e222a429c9391c22249240dc8a3115e15ac44a45d5890a121c40d45c181c2246407088bd107e23ec6ee82e31b0622e445a81c9119202f4429810f005e122424282e3054a011c01d84f709ce122c0e881d3116622c402185d5119a336c19580770056031c07185bf0b82332c70b88c5048a3c7c43945d5808622d405e8853005e0f9c16889151aa6175247dc489090a377447d8e429bbb234446c88b919b615ac4664dcb847a37426a9c485091607cc6aa8ed698bf121424482e31e3a390a48fc2c71cdd247649983b51109246e2ad848509120aa415282e1074d0c56242848905be0c52444c88912360ec41d9887e9237247c1db8882917b22f404e80e109de13dc48c83548cff12142448079063e19fc71e4791809203543c848bd81c222f448cc6d911a1245e27784f706a522f604e80e109de13dc24383530c960f544398167117924562ad848509120b8c7958e42922711cc484c579087123ee1d188d091e313bc1aa48e79cb601ac07548c1836623a242dc2db1e3d21262a7855b009201341f04759808e354a070c8c101c2216c424875891370c6421e4897823a) (q (ReplayFast.packedGroup 6 0x230e02380bf00dd02c60588d751499200e25c880290eb230c43a89f0926f28c457d8169176102b605980ad129524c61748402925f1b0463d84d490db011c1a3834910d924b654f8a75029e27f2397c1090e5d063e2a88ee9031e0e0a246c48d0a3104460868110925302bc51d491f967e0544616491d807e285248dc0af016a2512480c157029e2d1a467c157029e29ea465c14f130104460888105160d231e083811514ed230e0a7815514e122ee24584e70aba39ec11f48458182211243ac15113f521ae105820f13ed0efe1df8dc505ca0ea2430c3d502011ba628586e88f13218446b844310c2235c435844710ea15c42b788bb117e090c3c4486b90c2235c2b884610ade21ac1d7827e90d7218446b88cb11a6233c2b884610ada10dc1ce88c308720bfc2b782af118e0f2413f486190c221ac233866502762282435c8610ae215cc09d8133115921862b8856d08c22184497886b08d224dc413893c90c315c42b6846108ca119c4808929104e218248cc2db0792241e08d84029203119c49648eb8ade15c422f48e789ce13dc19448cf91ae118c46748b3808600fc51748af915e30440e18c00915f07140e48bfa912b225445781cb037a3032457c895180e07046094895837e07340e48c08879f0f3c31f447188e20c5c36147d3888e11343e943b987d20ee22e2c2330b8922365748b4f029e289243dc87b02c2052c0ae8a0890f718840a481471421056e414815b028e053450e482990f6056c414487b94422b840b48b5a801f28c45168a43145e003c51b4871948a292c0fa895090db0a4433c4853853200aa422c2df06f920ce0ef87f1890a144c28046738aba19ca009c047002507f60fe87ef82f6065a3f5c1cd005e043c18447b58222045408b8a988f5313c427d83528f2b0e6421b477b934607d45c844918922397c6c6415b8292056a3b9ca87169e05044c6475997922b2409d8b728dfb06040d946ef8dde03d437e40f381e633bc0a3814f14511cbe087811314d900d601a89b08e4704fc09e8a9a8e0f048c09287a884ff09fc38387f108961fe238ec2ed0c6714bc1a946038c66180c781471580960744037470982fa0672383c44d0fd509e613d82790f1d09fe223844508861fba13cc2730f6109d60198031005a26d2138c2750f621e3c138872c84eb09d438e827f0ed509d613c82750e311bd613b82830ee51bc639182810e291b7e13982810e450aae1ce82aa8db700a40f8450795e6053c51544e383b6141c27146d785f60bf401546d58e0e1bc436a87090286099437a46d58b1e1c1a32ec3870cb91b4e2b083a50da30a4c07046cf819e04c2205c2eb06ba110c092817518e2102a364c7950ef60d743c746c380d6351235fcc910d7e184a360c1d3047d1afe25f8e9283f307e41d340ed9c6e109406980ec89c3077c27042c7874e0a8a065c04101960b1c68746b983961cba181c5530ae20c0a35acdad06951ace0748025032d1a9604c809b003e359234ec02d006200cc0178aaf12be0c7c55543b580f204ba09ac02d006226dc4dc83b512f1004e00981348d33004c7074697802632d2348c013184d1a360098cb28cfb004c745440f8026103a14dc01305350e36009838c8cf3004c730466f802631ba1c5c0130715190e00986428cdb004c62b464580261912335c01319790bbe00982ee8707004c1c1463b802618ea334c01318f900ae009802a80df004c03746658ae615c4099465f837a072460541f78ab607dc070465d8ade3bf232bc21b00e118fe2ad85510aae32722e6c2730b99188e022891e8b8b157c74b45b78062337a15dc5290575099e27e8266837715cc3614177837605da1dcc44b077116c60e88e4885f30be432b458383763942291c4590b610e261c48f088a070e242db446d88b63a52235c4591ddd0aee1768ef084cf13b468f425782161712129c0331a4107660ef8f0a8037011c0268351087e19bc00d845f05ee0d4c73985290a5e076433687b50506148c32d88130db6094c132869084a7048c12941d98cde006c026804706a2117c17b83530a5e10fc12b86bf199219842cf86d703b2099c34e42578cde006c026804706a2117c17b8e7304ae1ab43348d03050619742f78d570cf1095e337801b009a011c1a8843f199219842cf82570576099c34b42bb8036076435a426786ba11b212bc04d008e0d4421f866f199219842cf843f009a01240ba8bdd16120ed423541d9809a011c1a8801b08be0bdc362832b04da1aca00dc01b18d21b42047c1491435006e2c18c690cde011c0268351087e1ae434c801b0d8214a41a981d90d7e0bac04786690506148c32d862f1a95023e27f8cfc8037011c0268351087e006c0478e7283b3159c764401b802631a435c8019002e006c33481d90d7e14bc15d41d98506140c28f82eb0a46197c12b86230d921a340ec82670cc9160e35282ed1a1a013402383530a5e39cc668866f06a210fc369866b0d9e160c32f863f094219f2352cc690da21a92337c6cd0daa14dc0ba852f009619bc5cf46d5808e01341a982f70d9a1b4602380490bf605d467746c589ca13ac1a946bd82aa059c58246bb837a2fb43ac446d808e012459d8a61029e11b2359c055002e02521bac15502a228721a5c36d1a120d441a583748d3703546be8d1c840707ec101834d869a0d1c2804693878a) (ReplayFast.packedGroup 6 0xe4401b83bf073a08040ff82051a7a0d946af826904c60bf403c83f705fe0c3c2168339026e31ec06a84bd111a144c277854f1bfe2e442c68dcd0a1d144e2b785b30b0e140217ec1f908fa14e4134839d006e080469e820503fe0e7c1c883bf05fa0bfc1878513090e13bc2a780e1172212f42c682a91b9a15fc086813b04a62272289c56f0a66140217ec1f908fa15e401b821b072210e404b82fd08b6109a287c3151bb2038466582530bee242c46f88fd1c2a21fa01bc1f908fa143c2968487073a15bc29c85791b0a00dc6028513093607ec6128413191a10e2428c4b7150516f64c5814115090d0e4d189a5133e26740e48252806f36141ce84af066e0d0c01b85630b79207e19f8e2d0c410fe603683f89033116c21c457f81c2217442b811304a5143e2bf85330b1a153c0fc857f103211f41c982630436145c2b7850f05ca100c5e0811b026615bc0418620903b04ec09e89728a1f07e440c839d0a1d20660fc853908fa0e442bc857f08722514131853305ee3b6421387ed004e0afa2bfc1f90af20e741c8847d0ade16242bf806b00da0ba41728c5704d20ff45b080370b7b3bdc21c457f83f211f42bc845b08720bb41ce851706520cfc13184031a02135e08d862085b72d2416d881e898722340568969192e26e45ec8cff008215fa16dc851103204ec40e428b851616f214cc5131d210a2e11c8c0e83f3164c29984c3051607e408e889708060b6c76c829906a107e614584c30a7231542a88563100e07e46e2864b150e1fb414cc2ed1c690a2e29984c3051604742018ed909ee13ac44b82db06a2349c036821b0ade09a40748025036633cc041428b898614cc2b7853903ee086c14582ed0a2e2f0476c832d0a02100c150829903ca0784034805709ae00ac6c48eb70c96020c776497f92fe050453c428b8a72195c10d81f7098614cc2b78c550aa2158c40381f90c96100c54387ed00d213ac27f828b1b322b340414c8b97e22ebc29d8be298ab130c69c487d8a661f6c3f644c38a66130c62a84e709ee03846e681f70526225c43e4c558a6615bc62a82ed18fb145c0ff850098ab086c613c097040a38aa30bce2b03fe322c04b44c388b61624299856f09860bb46058897067e07dc7168c8f18e1130e2c4856f09860474201806d0c2d30265848bc902ba2d6230bc2690c86303a261c69303ee14e432b845b0b1214cc2b78263026631f41a482030c2e134460284c3184e12d230bc4af0c2e302257ac14b02a22bd2604ce9f181214ec62a880298fb116c1318c7182661882637cdcd122d317e1768e8490eb21d40aa89568b4f169c2f382230416083c51749df8282277a2bfc0c90afd315e498840305c236c203ac485074201d424d4c5582ea2f8a03ac11d193601d42de4c45802e04ba3e3c4b90f8d30ee74f89390a7630365f18c0d16f924e65f88b8702762b7a446c939111930b62b78ebe98133024553caa7135e04fc5ae4c278a2613841034c2583f634fa611c175100530760c18326982304fc4d34c0f823a345a566cd850a6a2b32606c13b15a5302e28b832a981333dc56f49578282255a603c1d5042a05ec0ce4c0595da3aca10bc535042d2e26119802a96c313ac7634a5780560e0c1484a4782b2055c52b4a2d808a010c01f8a468bf30ba42fc4969805e00cc016896887fb38fc1fe8a2c928b120432b400f801e2512056c0ad171119de25d8677188a0b0c61f4b1b82a2053c52b491d808a2472554c1c903862aa2446c88d14da042454c4ae595ca052c0a38b1a95cb2d840a88ae4980301140208b3495db0ba426b8e6900d22bb225ec539099a12f25fec15902a62cba5fdc29301c20a2c6954bed837206d444a4b9b857e1fb225eca4b097a304c51dca4b14752e4629c8487099a38325c6c04300822be2056c0b901592e2605680bd016a269a4afc02f006200b44af4b4782a22b2a5a0cba5176205ac57d4b3f967e051c0a68b46967f2bd40a98b88935314ec4d44b2186a20b6c5434b159dae1b52577cbcd0a762f124c4ca4313122c32576c2db195d2b2617683529313059c5e64677858a19da4aec95d13112af60a8814b15d9091e1238c1d164e09146074247848e2c841208b16848f090c1238c0a95672dcc0a38b2a8e37090c1238b9a8c431c6c3104aaf96de051c5934aab839206f45cd49a99352051c0a68b3c952f2bec29d8b0c931b01044c64a0782ae281a50bca170d7a2c9a543c53306aa0d4417a82be93532dfc0a98aec90f701044d440b1817202c2310c62110f628840b38ae0937326e454f4a7784822be2494c929016129d6572814d163929be0a3815102a62dd249cc10d127129360e181c9171924a605e89289497072c0e181c91416300a1dbca9f073e2f8a038c0a9017202f405780b5128a268c4bb89a700e20bfc19f833b135a0edc4d24a3b941627da51bc709033a28b62458560941706e46d9889493ef07140e68bfc937f00fc4da49b9952e14ec55349b580620b3c6e346838d0616d46bb49a9808a010c58a498d808600fc50549899802071c612495d838a073460245d98f6a17624a8caef02a22dc2446c10f021a041457e471b90f622340aa8151140d02de139871a815b02b405980bb138502b64ce80b7175502ae0568a31015626724a5ca3b0d7a2f1249ec14f02a6293a49cc113020e29ba1dbc3b7055d))) (q (ReplayFast.packedGroup 6 0x11c34c42f585ea0e2235cc0430d7502f605e86b8871b15c41c6490f921e22ac0a588d4922324440a6815911312446488814b1159219e433893111a5137e52484df141a054451849fd850609ec37849ef82a6055c50d49b9829a055c5144615937204ca1a0c3c5067e0e42009c34100261854041817f180d277e4ef8c1492d738ac4b549df9d622e924dfc5330b3506ae0d5821490a3011442847df8efe1f7a478c4f711e107e650581f8937315cc69d49b192ee07d457b49a9934207d45c74973841a26f24b7c8951b5227da4b5cc7d012925962ac855d0515258e17b8e36842329345c581c5174505fe108817e92b7277c5684957840231e4032819882ef09b46e7404f852603841d08539011e30ec71a8dcf017e2f0c02785f903e61c5424e8176928b38d47668dce927b13942768214926f2d2c5ae853b16a902ee49b80bb0172306249bcbb1017a2f920bbc17710ce24c609d88a882ef1d645dd8b9f172e09040bb49298226041c591491b84c634dc12f487d821a2afa36bc6d71c6d21d6485862b0a76292c645486f959e2b5c4fe89bf1559215e33c826f03da2e223adc0c11a3919f6622867c8def0ba474884cc8db710e421e86918702109a315c96317e1144e2898eb48aff2cfc2bf4607828226c21b2c607126d02ae1b280aa8c0f24f47548b1c8b7b16f409e813b12c9143e2878a8b128a2d52287c50f128a04f44b5450f98222a7a19cc339175513863f78500898705044ad44bb84c609a468c4231846200aa25bc96f178912d618686db054d0e5625b8a9487231bdc43743658172246a1a1c51718160e7419442fd83c2081a058c0b1125106d62708051040d06ce5c3813d13dd060e09e89e28303016c02b8402826f0b941be40f39ba2081a047c1370c0d01c66f5885e806f0d94079808f19dd003e29c853310ae164c10d83f903020b941be82ed001e0e4c01b81331cce32c46c2825d0ea606cc3158d41014e0d6201bc00f0b260604172853904360df44ab83f910ae163c29980371b0a1634268855319ca01c453a826f047e0664010817b159a029a038c59305fa0602007c59303020b9429c821b06fa0bb442b8533006e15bc22d8589066e0cfc1c88e670266086c72c82e50806046c081853906fa0bfc4ab83f904b609741308ca5032e369c0da895f18c6134444a800f08e214040708315162a094c28784bb1249003e29c84d10806046c08181f7030614b448589d900e221d444a8c93001e0d0c10786828723060419f859305fb0b94115c4d70805060642b859307f2086c0c0811d1b560e7c11589310d2224041c88e030b26163c17e83948723164c0c0811d10ae0e7c498856f0b1237a414541818a6614e40c08391098632c425a82ed1b0a1d6a261c59307f2086c29983d905ee34741a78ed91aa2158c3a98c811a86009a25ac59307f2086c2c788570266399c21c81f71b0a21f40d98d42885b0e046364391806e060429c8390872b10e421643918b260fe410d858f10ae14cc6c2858d164213442a9855114f231b4137823f07220bb4672834f033200a43a943918a6616342a785511b0a10e443e83ab159a192c27f834e8303116c42b81810266164c10d80371cb2388c2c4858f0ade096c170885d1372276451d8a1e85c30b841c8839d11ce1582170c1f71839063e7708ab283030b8408d805700d6162422d88570b260fe410d858f006e14e41ca8aed09a2360c0c08391087231ec63182371a59060629c8aed12e60edc04d85330ade12d40c08821075626a4137823f00a20be40c74181830612340c084c3069a084404144c386a613fc33582191b110e56170811b072a0ede1a48620872b0b8408d88570b26086c01b8395073a0eda1cac99113460e5457242e18f06164c20182e104360fe4348893110ae00dc1dbc45b0b26163c29984c308720bb41a98dcf076e2642261c53309860bb476983268987026c51d84c2935318e4133825e872b14ec4d4422b873e24041ca811d0a66033c6448a850bf6399c6588131045619ac03f8c7b0ea60d4a542c90102652a0e0d98d4094f314cc53a487d8a6615bc5908083014e13ac0118ed90ea621f253ac58d0a9e15bc6618ef509da020a534cbe314972b4c0a089e2947727640a8897e943f2c240b38a3e937335bc1a38dcf0b66139c07081f705260ca442e49a996fa051c59d49a395ea2ddc0a38b2e932326444cccbc5160a05745aa4991952e262c29d8aef02ba2d724c5cba502ba2d2a4b9c2ed1a1925be4ea8141158924061c085848a7b07d45ca45139202144c50f42f389da14f2044c2f3011117e62fc8e528dfb184c37e823e876f12dc1db853b1039258e56f814113dd242e4858bae92af120444b485180822cda40ec81d12ae2a4a25bc851096e04f44b14957828226621dbc3b7128a25ac09e8a8a928b04ec0a08990876f2d544d3813f076d24764ab8a009217271c0a08ab891fb139c27b8324913b139c27b832c90a70bbc4298a5690ff07bc015485d882a10e242bc593070915fe5868bf302be2d7201bc593006d14b6020891c8a27054c53444bd808a0104581440180ce018c200442d97922fbc0b58b0886cb03cc57842fd967e26a417e4037806e0e1219cc9c302822ada17eca7502a6051c5b441f99476292c5fc81c7182504de67b8a8f027a25ba01bc1f908fa0fe410d8539073e) (q (ReplayFast.packedGroup 6 0x74c28884e095a32b645f4814113d12b3e6f180ef071e31aa0fac1f51b792b361508c630402317a562cc890751280609d8a008dcf0264373809a957f008400f899f01dd271e5d78b67027a271a54ccbbb16da2afa4e7cabf177605044e743558a52373c67a83548c072a640474127824e180c787477d82861df255ece4106a12ae62a883a8956f081c1374a9988fe143a4cfc511133d27b62bc89ec933f0a8466e49998a9e2662210c369084116f62de899e92b7256c5ee40619d26018429f8c248307060c5be49e59b7e0a2a47dc8fb11a1259e2bc808e90d32354434814110611dce6688df68e471dcc39189a10276259a4cfca99133e04fc5a6494993ca2b540a08be48c6b18d4406486b90d605044a44ab39c6a023a558c39307ee025c03e869092d700fc34140a199420282335c66b14ad13ae2758424900b07dc4b585570755071e34c81c71806070c609480390062012557caaf184e026a557c32312d5296612f826e89d715c427584f305e23a920a3ca59028e2f2a556c3b307622c0a54fc15f169e05ac5704a978d2e04445504a958ab63c8407046d18da22a6a4f9c2dd1b3e1c520e3c1cb038d239e070829311cd26662ae855b0da517e62fc89988e8b0fa43a246d193e6058453f43318a2e0cc436883288f171e2c5ab8bc702ba2c1a549c0e105262272491c83303be248a265c4cb099201ba513ca271465197e0e181c90cbe36a45ff4a1f943e2a4c5e342df85be34ca549ca1f16ae058451e4a87808200fc50c4a5d82aa05845ac4a59828e2a1a307c34f0c1e0d42171c2e30e29295616a82d1189d29365268c2e834f29540d34a2b9456052c7604a2b96ea05545154147828e29bc579815915d128e627684f50a95057e0af816515fd289e5a6816117692546022803f1471051e0a5814716591e2e3c58950943f287c5b8814914b1287e0a58155144d26464678a02919726b446589588f332974596814f17951dd64c88a1f1dc51c2e3cc87c502861dd213cc2790f620a043b5431386261c2a548c24304ad2a3e0858a8e9517030c5458e7e951f045c57e4a7b94f6298a545cd3703152a1e5ad815d16152a1629c859a94f729842348a3e94f327b44f4846513550b5e16b84490c9529d61c08ccd1dfd1bc63788c3494cf145476a4a5b8a6e20ca3b6c0c307ed16ee03385ba8e670a0413d876c8e3f1c7c3994a5582a2055450c46f1985e11945e440b7816e1bc2526ca6302aa2fa2392c3e90e49292e0f48ce68f3714047158cd48deb09f437a477184f60a043b847798ef21e6a524cc2f185211a45e442b98572295a28fc51f0b3928ee1f487d092530bdc2124671925219c45844a1b9476286c2328467189128ee5f48bef08c62f8a511c1e10055286e626846918a128360678f00941715c4663478d8f1a1eba503ca4102ce2c2a283c5410a0d27de0a187e691bf03844da825311bd0d566e780991cfe01f41aa437b86f603124f7c43708720e742e5497f92fe2c2248ec91d147d1e363c6880c93931f14046870492e325c455289ad027e2d6a38fc27b0e3d25ce4e4894992e6082c107894892e725cc4a749c990d604fc4e4820b041e288a4e4ca25041a2d7a435c86b156208344fd497193922a4409e89709393050409d89969383144466e487f81be07b443f825e8a0f151c28042fd846a141c17e49a996c2081c0f28a56934f0ba4172854a831f063c6044991932205440a78a5a93232cac0aa8a1a92bb2cf40a88c2a81732d1c53d40b3817202cc4e4493192622ebc05a89aa926302e405989c6912b25746d488948f0f1e1c400491181c20b3c1618924921f13bc24284e7091635542a548d9898e35823c6c1430f1922fe023804d06a1222e1198259081d213e53381491709210612c8560907b26a45d246358f5e1cac31a878c90530084783471f85061c7a399c7b904ee1cca3e9c88b11b10d0e17683428def29544f78b45029e299a2fecbbf174209045e643a182c628d2009c5390742004a2ecc1411381141e77d8e30856717f4159415b82b620a42838153140d14f629e88d7111e058c420453d8a7a22b40ab883c8a7b05240a6884e89af318421b43a18af2231a0e3c1c7039a225464f8bf886830bb43f641b39222235c4478165117d013e4d3853d1755004e6348013009e0fcc71c81f7090e14e424284cd0a9e166c1358daf191227dc6f4404f8026013c2c7826b04ca068c09981b30fa6243a0d9c34109ad013e29c88c6802731a471c80130a72166c2b6857704da09ac132813309ae0fc41bf83f3036617641d5804f0c420f1448c8350836730ec1d08d4f0516124c31089910ace308c6e781b289af35cc61d808f1d0605dc26b45f9957a2aba2ecc3a10516159c37b40138a72004c2fc8e390bb2159c1f9837f0b3615b430a8a0a8bf30b942028eb900d21b0c08d851109aa38e465c859b0ada09b41328c8d026605fc31045d985ca19ec2fc837c802714e4498837f07e638e42cd856d0aee09b41358265026617641d08d4f01d2124c310801f0182004a505c52113ef188419f833b1c3d24c61728539080a047408d8e390b3609b413281330c42373c04748c79c72166a2ecc3ab1b8a023a086c10d0bb1056e090815a8d1f0714347417f810205fa197c105065d1aee63788f08d3307244fb4697821a231a248c1d3092111ae23586968713) (ReplayFast.packedGroup 6 0x2b3c66680cf067a3c02305c3bf00f615c42cd850b0c16378c6d18415019e266476a85411e01182e137807b199a03c4031806901de007c2cd83bf1b5e190c64283f1814e18821dfc07b05fa0fc41df4517890e15c417b8d7087e309b41a143bf80f6166c1f882fd0686166c71a8d051b5e0efa1f8c2fd068636bc66680f100d20efc4e08dd519090efe702862086871b9c66689e885fb033c1da42978026003a0c1c437030610e209fc13f1539089646688a3027a20aa101c383131d064e21b8a950c9101ee03d845f0b1616242c8858f11d604cc0c9800f07f20e1413782030c860a2c0478439103e0d0a102c33f0c41080e0f9821b0402081430b8487090a156c27b80e11b9a13340e3829312220bf41018e351c0a0bfc47e82091b720cc411285e70c160a5a198c855116a04ec44942fd870a086c44b8657077e2012101c8eb06a6245c36283f0832701ec22f858b0b22163c475813304de1a8446c82031b5e064a101c347067e16f404782db00be27ac21b82030a2e0cc463180830b761dca0c9c33f04de117c2c488eb05fa139c27c855b01c2190c47382070526244c1d2819285fb04cc17e818e91b31a8403d845f0b1e09bc2c5859111d604cc6388daf0b7a023c16d805f086e10e41768c2518c61dcc75d80fe918f14ec28748af899a1dce2b5881c85fb09bc21b84390732145c64d82fc8d4301ec22f858f04de07cc2c888eb026607fc10082050d4238d4702833f06920d1c5e18c8d0412296c07086bb099a071c0198daf1a5e376418a87731b7a29146f288cc8ee7133447788b511f2308c0ea46a180f6117c2c7826f0b1604cc3508c710d76362c30b46bb952a10dc47d4617840a23ac30b43f185da3a921e1c9231b51060e2e583a31dc901ee099807b07e2259c2c7856d0af20f0c09989c71d4e07246d786a1067e0d24056818287870f0c4f246a182661dca1f8c3f100f605dc09988af04da15e435d813315323a7c0e481770ada0ebc08686a1067a23ec54546a1981a02c450f86a108d2292452e8a3e915f01ec6d7817718e10fc603d813307e222bc0bb86bb1a9122be0bb87739b5e188235dc3c50c410fce07d862087e315e403d40939d1e0a9203dc13300f610dc1f88093118d062e47d887d1d3e22bc1d782ff03163034058818f07aa19c451e86a11499024e03d843704de07fc099852907c223ec43387591786007472e83331c9a1f742928a5d14f501ee03d813301260fc604783e19b5e063a0eac57d04e61cfa049c13300f609bc0f988c708720bfc29c89ef0b960dbc1d180ad0b7a017c1ca850f03920b4411485eb06c501ee71c826f0266166c03d83c1078a024c05f862081270fc41f987730a5201bc46c80930a921c544e08e050d7613643d482ed1c99024e1008ef303aa38d404b8d05004206da03dc09300f602fc5388c7080f7166c03d854907c229c66d78d4887c329c41bf83e080f70dfc03d8daf074d024e2cd826f06fe244c18c809314e20f846d78d9087c304cc1db83e094e314a42a6854f07a62f0c5648e4c80f71dcc2948ef30136025c2868e6d0042007c03d8dd7066e103c2a683e08bb32ad42ec8ba69307260c586486b841e082c43549cb93962aec0a08bb294db2b2c0a08bca93d710e455941e383c634da4c7c2a1075125b64c78a8902822d4a02fc96d00bd207640e8aa692eb05044f54943928605844ba4a2f94e604ec57540f981f22b5a0d8c4ab03610eae1bf83aa93d303c407780631c8d21f64f4811310f927a65dd810f154521ae4358a2e936b2e2c4da8ba68997132c67249d190ce39724e2c541151503e61bf80f89387274456049c18426136c6e7499d93862d8c09e8baa837f2d9409e89c481972ea44ce8ba517462eb457d8b4b173200b412081bf148a032a47fc46708c6017a47bc20b116523ce779843891c300fc4b048b788d20b2c1628c3890bf15cc773468f91e6119c47b4247862a038411486510bce0b2c2fa824710be23fc34788e08d2f14e46498651116e22d428341118d2e04424cdc14114e125861078d14928b259c2cd48b392c2266a00ec1ff0039169e45985a686430c9c751894506411a8e52a82d318a519c651f8bdd17aa02bc12941839d4e19c439b8a490d462704234818293832d644d58bdd161200b44e046a3970627a409e8be88d431a843518ad4947b11a456c813b1705255616882c5188d00464bf82c504860042088c111152e042c536475792aa1d5c62582cf187927ce4a68bb69327032401d49839306050453e468993e612ac33d4007808601040038b0f12f62c5c3448b12930f28f429d820f13b9181e0e18aa90392181a4b6c98712da04f45464987828204ec4c94961930e258409e8a80930f050409d898693ff27fc5f082cd17a127fe16882cb17a527e61b0895585a227fa4a6cbe10ad62f9a3dac94d13f20504519410d821a1ed44aa4a45822a2a3a17ec2fd0ac125564aa8bb8947b28c429d8a4292ab043c0898aa08e7b255439e8a3c93ff0b2c1698c40831306245224757859a0b5461f473d828227fa39bc7570e6e050c39e4a7794ee2bf24e0c24301951c26137885710fd05f6384817d13812b7e0e9819693a32ef40a089d095af36bc6dc83de94a7011401f8a5295ab0b442d440f981e203bc6b980f88d7302bc35c4ad387020e9a270cbe9147e083c392419f833e))))) (q (q (q (ReplayFast.packedGroup 6 0x3cc09f83ad0e4e2b4471c8724827f00242cd833f04ba15cc22e833306261b0c6b3877481e70f9c4ec891d0eea05547148be8803b004400482651a0d0046004825d04ca15cc09f8de31c8a276400e8591121624c44e7887d08be07241d781ad14d203cc6b7834901aa00444ad40f38012099472289311bc6242c3ba8e2901aa0f544aa81b4803b04fc6f1800904ca391412e8573083a164428380f3139e18ac00e856b15a106d64e781c913b214e40048a4b123a1dd401f820f1c361c9c0868ad112c211a433a413f801209942b9813f1b5e033c0da85291ade04c4732850b10ba1dd20dac13f001209742b9841d0a0e03cc20a841d036a02b4644810300c6368c6d785390012098c2b986a3112a1dd468e834904122b74295893d10a2115c1e181d518363454018802d1375075667481350d5506d60568c890206018c6d18daf0012098c2b98c29036a34741a48add0a5624f428483c3038e2cec6248c211522310a0dacc29015a14e459d8c4913c6298444a8c17008229540168960827f002412d825d04ca15cc09f859108be0dfc72e885d077a0e9a0d6c3330a0d04fe004825d0ae6105420e85910a0e03cc569801d882a18ac4858a69003a02b400489d904c638a409f4189814e115c10d413f911a04fc0ba8675111a0b4c4e7897f0082090c6db413f92fe01040a88675135602f414189c881e714fc2a1885e80f72ed41228b9c801301ec22d800881a72534069856b13ce04f45c040d393c204f45bd40618e4e09dc3d0403983862fd200ec50b1da900363bc87ca8013018403d857108ae0bdc0048027082a106c00e890b001a166c136803914d2299c2bb89d901a614dc297871f0a7618ac26684d1074e20a475040d393b229a405689cf121603cc03f8349025e256c0128045058a034c03f812f01aa223401281c90a0216cc0f8817f041215a413c81d509660d7456f895f02ea36f44d882430eca09ec36440f394d20d4c079859b1216009c7808e650a02009406a85b303e22234104821307861a24256895f195218ac32587530a7602f440188071ad22a1a01cc07b00121054030801d001a166c136841b08ae0cfc19e833712b600e4079c48b01a712146e0819d162900e62cd8027121615dc05582f70ae23c0473285010b66009406a81f104260f0c01c836b065a034c1538495196d034e4af8209111a01144e781c9074e20241fc8e2101a500e64af8209111a166c4e78577008a072432b83a71d4200e4069c62b059215a424e82b1123900e625484cc801b003400e807b00121054294806105ee15c401c833f066e256c0f985391216273c0e480ab0452179c28685490c5615ac16487eb01a636fc43140d383e63c0461280d512be2234068403980f60024030801d04da143429482f70ae239b40c4803909f203ca01cc1f30a72105448589cf039202b42948a690a1a3b9420d802705ee115c2b88f011cca309406a895f111a00e403380c504360b1c1a483a70fba024c42886508073029c3ba401d80f6002420d8415004e115c0308571076a009400e80391cb23a746e78e8d00ce019410d819704de14541d38ccf1cb60a9c6548e8f0b66129c38e403980f6002401c801d801a027c29482f70ae2007204fc41501c20a4c37483f70eda38d40338687122d002603080d3128a0184069807b001200362ca826e801314a41ca85bd05b60bdc22b857103e630947388a0b03ca07840068373067e0cdc05585bd039214e411485e70bae00244af8549103a392c115805e801b257c0f985290a720e540e480ad0a1e39b411485e70bc617b42ee85b50c3200341a480a70436017c168862306ce25b4234813f1349003639181c909b206c44598973048206942c1800d013e33c44a3814113e9034e03d80d305ee09bc2bc8425071e373c22b81010c41034e01c807b05ee115c03085710a7214a40d6836f06e60cfc1bb83371cfe360404b8e4d03e616543f88021003e156c0708cd706621b6406983a900660fe42018e1b1e2a066c081831503f2244406841ad8b2a09bc294807b05ee115c2b8850d1cda07fc00e85170912390426c87131c090626286852b09b60f0c67640d38186226c66b84ea81a308a432885e70bae0026022803f001206245294093916e27fa030c061019e04bc042802100f615c46d18de3082a2664644806900d6106c013860b01a2166c1368577074a145c04940d18b2a282c137406180c201ec2bc896301a203ba030c60b00f60184077843d01a3034c494406184de018403480e9003e01942cd83bf1b5e14340688ced07e1034603480e9003e01942cd8daf039e136c1f8406180c209ba003c275015a089c68a85e50b5e001a030c07b07020efc0308db912510186321859b0a1a15c403080d11a0a077c67681ad1ce20cd4224819a81a3166c03086430702185c494857108260e8c2938643184a09d4286850103ca07cc29c8daf036a034464d82b9015a28e4253887b0f1617e452282d10d420f4c3288175037a070c13c8bf68d432b9406541bf837e032a1e9caab179e194215cc549066e3c3211aca39094e1362068c0e900ae0ae401540618b361a8403080d10c860e042b8856108ae15a2030c6430a1a0e042b880e9046a015c36b8413074601842b0819b0ad20f4c4d446a18c86185e0f08a0a8c170efc03d85710c1614542188ed51526) (ReplayFast.packedGroup 6 0x19b41e6845e837b026c04c8063003e03ec3ba41b5878213620a5c00904ca001c004814b0b36162c1318e5900c620e42b98e8d04ba19245e1877482970024003857304ba098c72e8e8c8017252c29d8988800f001c2ae800b001213e412f413f88d2275409e8b6e82132f1c5b8813d13ad01160228243048225ec571813d15f1011601c8245137a2e7409e8b5e800f04246d78007001600242b9826304ca04fc0f686210b12162c14581b503d218e410a82331a2e3b141a38eeb037a1dbc1d18471008a17e429d814b0c42011c34480a514ad06f600583e0836b00240848daf001618840f680070ae6116c19f83490bf202b471381b70d42063c3b78437087214ec68b899f1d76052e4d18bcd126e0574586413f9a520022084c00700160024047826304ca1dbc2cd857b0b160e542de829700be043408481e90c7233f4652855f027e052c1d4845b086d052e047831d02962114463881c82970c74246413f8c8a19cc21c41098392002c391800903da023c3b7824d021205d433a813f1166010c120820b0dc60a141f58221043904fe1fa8772821315ac40e83f5116609041058718800f164400340f398ca060a078c109022e2c1a076ccbf08bd032e065815d02a22d32065cafd02962b9a022cae513162bea01ccaff12fa04f45744007808a36bc00482650016001c632801d8306063a003c0451b5e002c00481ed04ca098c29c857308be0bdc00e84ed0a12151c2a1825f0aa608cc4b28e991d8a345c1d1806900ae040c00382f914960d243354007801600240f6819d04ea1d5c0e381af019609d40038038819702b44ce83b710f6032c6bf81be800f09d405680070c420a0c13e83490d0a04fa01cc0ad0c420d2443d80f30d41007622f82f70a5201146d7800b001207b413282630ae618c4280825901da104400e81c51b7214a42808daf0a72152456f83f5015a15842b481bd094e020c03180f107461a8413a887b015a02f401c813e803b117c004800b008a0bdc29485730a0203b42088db904b218c46d781ed04ca098c0da81d50a920fd400e80ad0ac215a425386a0803b117c17b85290a02152456f83f5015a00740e48db91b5e14e4133887b00c603c41d18275027f1e2c2fc8a4505a235fc09f86511362057468d41b588be0024005804505ee14a42b9850101da096431881ed04c607540da8d3083ab36bc0e2c205147106d622f82f70a922b7c1fa81b5003b0d2400e81bd846a15a20dac1c91b7236bc29c826710f6018c07883a304ea1e2c52280f3815a1e2c2fc82d11afe20f432840ed8cda015c07640bd939a2daa022c00b011e00240f682650ae601146328439086e3344285837f0a06222c43f83d70ac1011600585bd072a1c8c00481ed04c614e407984ed0a12142c2a3854304be0674287881d0466257c080888d036a082452580bd069201140208a2f097906d628782d3033a0e540e48167034f15ac02f4167872a023c1fc82ab035e23dc00340f388be0bdc294800b0b7a0e54391800903da099413185730c62059c07f869300d2018c081805f035e020c07988b310d609041f4871682cf002422f82f70a5215cc280825903de18c4005808f08220e542de81c90e4607b413282630a7222340b3805f01e60814056854b0a1e2b7c1fa846905a2257c4598b8d041634520b3c181070a1c241ce85610dca0a4209fc7f50506199c68a40f3872a072429c856b103a152456f850f12be0b4405686c719d1013e4d38906807306f401c401d8ac20e04762400b801613e400482650ae6007442e88e7067e13bc2a784151c8a038414985cb0b360864242855b04c628dc24384cd038e17ec055833f05fe0384149855b08ba0cdc1b8836b009e01a41fc8ac4809f038403786550206210c12988df124900766df89991bc600466e088d0801700241328011003a002c6f1804f073218542c4859a809f002c00e80cf1ade36bc3ba400b803a0044004825b04ca098c2b980f310ba39142cd85890b1604fc170800910ba04fc7338e45133e067417f82ed10be0c740058d6f069203543b78167095e071c08680ad034e06b4027853b184612f44da404f8eae071c05689831686013c0a8827d04ae2f7a0d3c9f31846247a0b3c5bb1cd234741608209009f02b402781670422181c22081511622071458c4167821a257c0d38175097a16940b38ba7175a18141ab8ba882cf059c5c981f51349069e36385d282cf011412985d31b7a05d43bd404f821a02b44af84b70672300432f8dbd0b4a013c302815116722cd41ab8b308017217418e845d1cce39144cf819d05fe1b143b781670eae071c08680ad034e06d42ec89cb0016187c1b08175146200fc4da41b5835a14ec0da8a43130e25ac4d741b582aa130c50241ad888214ec4ee41a7821a12dc4f9886f02aa06b20b3c0c5015a15ec733819d0012093475d86690d12359c0dc898d034e1ed40da81d502aa059c57e41a7931a0434056895f09be06d40ea81a705a23a042e985db02ea169c4d8821f0e050756086895f158e21641688e130ba616fc0ba8a9b065e2bfa0dac4b7125a1af44a581ad8282254a09fc317060e217a079c01d0022002413285730b3616242c5813f01e616cc6b740f394d2242c4e781c913b2247410780f3021a00fc56882d10d0605544d5413f921600244ec859b04ba0cfc48e8219041e)) (q (ReplayFast.packedGroup 6 0x31c00d85590ae223ac21c84370b963bcc11f82a11af2324465c401b8b2214e4003826100063404391800104d6031c2de8395039200c4209801b0a0e02b402782090a56085411385010bce14242a18c91103a257c11f855300ba38b40d3405d8bea16f40e4888d190e0c241218cff069228ba027c00700ba065c2a983d7009e08fa02ec5bd0e46223472e8c650a1e0e540e4853901da14242a1881d05a615ac02f818907f200840cc81668063397421c401b800e09ac13080031a02000420884130a0e006c0cb83d701da142c362843d05ae24641d4401b800e09840a580038002001c130826b018e023c09986650006166c2c484590b660fec097807f0ee9000e04789cf000604cc20e8665004e001c2c88507015a006c018807f025e19e42d9823f08ae013e076856909ca14242a18349192212ca018c53912162764673891d041e1b7c0e240038e5e38a4086400189ea13f4276800704c209ac06380011b9e2a2c69b8ed100c6000c11c823d05fa00c4004831f0ac2126c2c4806500ce13fc003826b0b3628e426984a70c6500c627f84fd09da0c94018804f0b120e6c09c404f89fe13d427e8d4d08bd00c627f84fd084a38dc02e4003818e000469b806300aa13f427684f51c56001c13580310006013c049822f01f5024e2c484fd047e15840bd8411070610da001c0310006031c000800709ea13f42768ed1063e34dc02a806500ce2a2c6e78e2b09fe0984135859b1472024c11f849b0abe08b442b84d303e20a442558212812713fc27a84fd09da1e6c35f82128063000c06380011a6e018c27e800704c209ac018804f0b121482027c0c70002000c01acdcf0c4100c627684f509fa2a2c27f8ed1064a34dc02a80671b9e38ac00383530c1a19e41e6845f0c9638dc1c684b50892166a001c0c7000234dc03284f509fa13b45458dcf1c56001c1308829025e07c42d984ff09ea084c61984ad0c65000600382610006001400084fd1a9e08e413585890ac200240c7400589ea13f42768a0c8007001c13080c70002001468087230af6075c1ca80310b7a072401a817f032622cc021820b048215f414b805f021a37ec2f985f70bbe16b42ed85e9034a06a414282230006147466985050b5615ac2ff82d10c2100d6003826104d600040028d01006216f42c484fd009e0364716805f079e218408080fb1df611ac0358439086e318c01a404f800e0984000814b000900d669288ae80631644000400589ea13b404785891859000627e800704c209ac06380931a02013c11c823d02fa05fc2cd8193037a00242b08d4f0f16291419f834901e617e4022856905a200c40168001000a04d424e89b3006a25e42e389b6808b21ec35085f90f160b4452280450197032c05e4045808a36da0bec0070126013c6a7817c838b0724113864f049506f61cf8eda81e30e7c1c240d1822603c2027c00704c2024c68084f509da09ac063859b0a721c8c2de8395039203440bf88b30416064c11385e70bea37ec397810d078a013a0c9c33f0159034600382610126340413583950b7a0724391859b0a7213f405581930412079c0f58213044e012c2f385f5037a071406884110716117a0e2c5bd09ea13b41eb85b1009e069c40e40d1872a17d40de80ab0b7a07241308efb193a38b44af827907aa017c086862312da0fac0b0887101a106f62de888d190e090c67f8943027a05045354193800e09840498d0104d6166c0c9845f08720dec1b7826707aa18820c9c00704c2024c68084fd018e064c0cb855307ae08fc66a81af803e04020cbcc651939064e049800702fb09840a5cd010c41024e049812b811e038e6a7818e812713fc27a84fd09da001c130826b018e3994414812f03e208bc06a80cf0b6608242cd8539121627644e7823f111a07243ba833f02fe0cac51c8a69015a12446aa84bf04f225a42b483cd077a024c43d8d14818f09a4003405d8aa204e2004c4110f29001e0048265018e038414984ef09f2157400380090ae6038c0a5859104be01e46f08e8d1cb23a7402e88fd0256064c14b876e8297038c06384ef09f2157424284e7090e001c2cd8a591cb23a740338ece81c7098c00440c7818e099400440c7837a05f400380090ae6098c06386e713d20e642c5858910821922063c17d000e00242b98bc3029606f413181ed0b22162c6528819061e2abc03281970d3a06bc0318323063e1bac058876f0c420a5c07f80fb021a287c1d783d5018e07145168497038e19dc2d48ccb02ea16fc07186d0838b16ec631843708b21d143ee41bd801215cc2cd81bd1cba001c0de80090b36078c031817d000e00242b98bc306320c3c0a5862101fe0f5426c41bd8296001c00485731bee166c13181ed0132007c0f7840f000e052c2cd809b013205f421c86e70046019c208843d0a120a941d48c65043505f60a58007001215cc5e18263037a07b42c8858b151632940e281d51b5e2a640be806500c6065c34981af01fe04342a2867b1d3e072460680b10eb21a7461d86a3127223842b58a6282fb0024003814b037a162c0e281d51b5e098c2b98bc3012a34dc48d801f061a386c080882102fa062a0eac573178618820e2c009000e15cc5e182630296026c04c8063003e0fca0dfc013043506f600482630296001c2b98bc30b3627140f6801b037a142c15d8e5d1116) (q (ReplayFast.packedGroup 6 0x91c34788b48163121424580b0813f024c0278319013e2ac421c40cb89ce13bc2a5853901c200cc14984f709f207cc1348daf03f20c546ec86970ca223bc0a88878818f13e42ae84e701e5024e000804f88fe11f40274053890a121c3f08052809f165c0274071875e16a2029c4850fc5013e0388d4f00e2014c2398461049e164c027807d8b8623c2027c1a30ab6153c1ef80cb0aba370c46287d300fa013c227844d0d4d013e027831501c200cc112807d0b5215ac78c407180a6239c23984f70ab62a5421d842700e20e2447840718ab6153c1ef84ef09ee13e42ae8555090e122c478834f051e019c0368a831a39014e0298dbb08e60334084847301fa0bfc2ad854f07be013c02e847501961184070803309de15742aa848709123424720828f00da375402285d3103622044644053952a11cc230854f0ab6157406f87911b8610ec17f824f00a61d046e781f300ba3814104847501c20a4c038833113f217ac11140538f221214245805301da255c034875c80a711d402e8053007e024a029c0c70196038401980530c32038414989f900e1037e06f8117085611cc4788dcf04c604ca08bc47301fb38d447840df823e11cc2ad854f07be157406f835f01f9045627c848509ce081c79286d4821723d4474820d109503f607e839082131214245820101e103ce11f8ab681e308f40ce40ed81c20a4c2a7855b0aaa12142458f1b07f9034e27c855d14b10346214842b1be5017602e88db03862372027c883009d022604488b11199032e07082cb059a249a063ce071c1102f649d892b08ce2342058c2011aa90296066854f09de13dc2ad848709120f7c720834e813f226c13686ea812720ec41f813b1069022608b8115117101f646a88ab027a20c202ec8db11d9016627b848b091204b4337404f919a042c43940458086010443b403580b601541be403181aa0ed200ec01900ae03aa00dc49f0d61002602d80591b050006003826b0012166c00e800104c2006c22c83c50266353c35d401d80620024003826104d209ac000859b08ba116c09980350d7608f40998485090e13340228dcf162a08943e9801d112101160998390806b121424384cd01c20a4c1fc838511760e7c0c74031867e0024003826104d6166c22d8c70803b11a433f889e80130024003826104d209ac000855508ae04cc00e83c507aa1aec08c899901e6373c3758916803b0004003826b0012115c130813304d21574102890f047e31c46e7801c801300040038009003736ac13480e105261574273848b047e1d847128e7a801300042c88007062a117c13480e1006613bc2ae84e7090e12240048cd7040a243c2a5823f11ca390407889171b9e0112004c001000e098413484ef0aba139c24384890012243c2a5823f1c821d3c48b40098002153c2c8845f013e001c1308d01062a14e413480e1006613bc2ad84f90aba155424284870baa16e419f89110a5a08645f68009047a225c58a86d302ea1f7a004c91d13b2242c446896080070bac3404001818e001c1358003003600d40008571001210dc1d1856f0b3610fc47585cb06de373c32087a88013001c135856f0b3613a4475836f1d5e0aec6e783d50ee9000601a8007000608e4000826b006200242b085891cba166a01ac01b000e09ac06380350ae210e446988a9121a058409e884d1ada20ba01ac01b000e000c11e82390002098413580c70062002421c81bd087a104c1d185611a9e00d42c4859b0a0e319413a85890b3614e402785430eae017406580ad0d3201f4310834901a21e2c0ba84bd1c3215ac1218b0c80fb042409f80618ad62f3202ec05d00c209e405e4061815a1a640688ce901a5017602086cb0d1609ec01c40318036038c001401b800e09840018d4f1a021d3c3ba40038062000c00d856f000201742c586488063006c2b78003018e01742c882ff1b9e0004003826100fa3a7c2c58a99061a2a2c10c81c9181a00c41d5887d0eb201840448297031628f411b83cd0ce100c606380031b9e006c2b7807d0b1200c203ec01b0ade000c0038261076a16242d9405d8036031c0018dcf1d1a026c04c801f1c72018c07e8620809f23ac076401b818e000c6e78001000e0984135859b00361bac027830f06460c7c02e843708be0dfc0da8d9080bb02c4680859b19ce15c42088601199a03b429f85270fba2fb4310817507ae0f541e286d1144e2f3c4a88561021a287c0178e19194e15ac2fe404f9a0210e421e809b013215c4208802318ca019c076821b0a12372200dc00704d6166c000801b13a2001c06380031b9e09841da80d50ee9006e00080c70006373c003826b0b36339c746809b013239fc74f807d0036117c26c83d5031d006e60684251c6e38bc1c387dd149228f427040038002001c130826b0006006c2cd858b0b12013c02e84370126085409a80470abe08fc0bc80a5070504d6003826b04c2000c00d809300ba10e4000859b0b16162402780470ade1584116822f05de140418e80a510d9024e00380c7000209840018d0104d6006c2cd858b0b12013c02e8439086e16f42b78723069a0c742888089052e017c1d488af0abe12c411f40898eee15f202ec00704d6006c683404f9a0215bc0278439086e02243108049079e03644308561045a214a027c56f1a021164018cc9d0c41006e003800304d6) (ReplayFast.packedGroup 6 0x31c225813316f22dfc1808043132d032e226851f19921efc32d82eb0289031e13087628187033c6b7409993223aaa049c44d07dd013e3c089f70f4500e6027809308e6046421d85710072033c6f18099141e144c2b5809b81362c940ab81531431026e5328bea807300240ad8bc30071026603f89d281271f9404985930fd1002e2898365001614ec523895c8127013c239843b01260e1c06180c70132026c74680ca813720a404d80cb8ee202e2063c0c5019202e40638e8c819315ec4fe40c79c6a00c428983651b6214ec0058733148e30aa062c0a100f9030e21d868d04c2098c74680c4813738d41fb821300ca170204cc07d0186109c71a84f31ab5024e04d8099087615c4049409984c2098c04c80c581720a0439d409b887615c404d80938f9e1dc422780c50125026e21d868d00bb098c746805d0171026604d80650131031605c8e350062014a061c66300f902f60e58dbc80fb143c03e881c817306b425b40938012024a058c04312e1027e0b58159160901f629d8394809f10ec03e8473009e04641c383df07ba159c16e84d518b601a46cb404f801201f4239843b014a027c13080b1019e0014013804f025d02c608c8038814b03bc6f1838f18d9027e35281950b763aec068401b828e006c54f8a6f15d100e60a38a9f14de056401c407d8876027c228807d070e31940528553045e32641ef82dd01f601a46ac84d4814b1b0411f80a50bc2123c26a8e9b00d6348a052c5e10999028671a805280fb10ec04f807d04de0ad415e8299099901f6228868d04b6097420c84510d1a04b415a82f5057a01f433784cd158613540c68184813f118423985930e9610ec130826901420fec08f80091d1a009c21d84190ae2029404f807f0cf21be42b484a3094e0d3a04fcf05013d02963f487210096113c3e7409f801236d404f821301b61bf42528f0081430024086857100a62f0c4b4897100be143c2de83950e4602b40ac82d1039205945a8898506021a542e9409f847e1b04062821300de1bf42608c90813338d404c809b0426008405040938f322f0c025408981722a9203ec537069e1a2410a405d85061ca202cc159153d014e029805902ca05640b68a2080b3014c5158b5b02c22902029c05300b20e845a74059829a055c512405394562f2a027c07f008b39d4022404b94da276a021ce350086056a022c5171579010e07f8ddb020100f61b683208077036c25d401b829a057a008c1c912dd002602288d10022013c2aa8045003600744cc8181075e0024026891100920c54025803d008a0384019888511d2248449f810703820a1c24f82b30b45006e008805700b6013c02281f7080a006a008c053009e0114070829311a200440fb803b05fe23f444e88971b76229c48a83af008a038442d82af124100ee02288d100b201f4022805901c2014c00881f7023a00ec49f82cf11a20aa40278033090a122c47a88e300ba240c089808900ca073c09b88e90a72010c32881f301e1022602281f7090a122c11e819a80fb01143b68e3510450176022811480b30114029801103ee0114495811d0076234402780e100b202f46e6892100ba0c04314882c80bb03841438045125624fc16782a9090a121c3e382950c0a18741b14059808a24fc27784e70a96224201dc04511a20aa40708293090a121c2668f2705d23ca429c87150372074c481811300b21ba401d4059808a038416182cb124224ac6e6833b10b61bda01dc04511d2010c47a80e10066194468a81f31e4a35b40854011808a23441548053009e038414983850a4a1e141d7803b00de0b9447e8010807703840228f29127e0b3c01984870916040c08e811b10ca240c44280c9039a00ec12288c08023013c24280450f0a1f6429280111c9e000405e4053808a013c2aa8999090a1f64468893308ca000449d401b90920024026804b00920114243893f11d2248445e801a809f013c2408045009e234423b893b1bea216c0a98884809f16640274011808a23ec1fb8010809f121c24284cd0aaa01144cc8053127d0116022804f00b20134024854f0ab612141f2818111121aba02cc001009f13bc022804709ee01342398358808b15e402e80450126013c2a784ef090a139c24580b10a9603dc0448059047a03e40ce85b91222032a02cc045009e139c277805d012602c42a580f700b213e42428207162a060c27b855b084e170c03e815702b2211a03ec941120a15ac49a405d80b20114049804f09ee156c2ea88e7087201f42134059809e01142ae855b0126153c6dd8dc3104e017427784e700b2152c04f405981260294022c48b00b21214063819d04c2011407681cf09f213bc10a8093009e15e405885910346139c2a5805d0185031e022805901da073c27c84ef042a024c027857901621644273854b00ba098c0d180c390d22094223827080b315e427384ef008a013c04980b10a96017427c855d040e08fc0638a5900b223ca058c54f09de027e2c6859a80bb030c04f40458af21754049804f09ee156c02288e7087210f42138a9500b20ba46c181d3018d01162bc8f270aba02c40228e59047e034a022c0b10126121c24284cd0b2215e42ea84ef09f207cc1318045152a0ba46c181d1042a3814478404580ba121c24284cd0a721754049804f01c200cc2ad83690f22223447287df008a)))) (q (q (ReplayFast.packedGroup 6 0x26675588cf13e2054c04c415d821200020a7c0010725007600e8bc71cee2f2a0a5c94f12fa053c4d040fd81ce107a03ac3810ae20c0c288807480430bb46728c63159a03f42978020829309e405f40838a52020a021c469008503de33280f6828b13f40a540e788f6000a048c07b115221340a488d280f704ac050890d00f604ac0508dcf04d236bc433407b91520574443406f88c2000453c4021804201ac28882a11b4a339463187ef01a21352010c511054236946728c6300f63b7c03781fd133e0344010867b012901be150851119ca3694037807b85ce0dc4023406f8542144476f8dcf030210d46608ce505da01bc16e84c9030501be15085111dbe318c0c8806f1b4a3304023809100f6144476f8dcf05da051410d81b506a901be0c08511054236946608c6305da0e641cf817f0b960dbc29483551b9e039c1a9806f0d6602440c880e5047600ac15b88eb00ba16242b4417f8a220a846d28ce502fe060421a8511054233046728c631dbe039c33d8dcf05da38cc0c1c9bf06a5039e03180e7157e02520c0c511054236946728ccf0dd205fe17384d482fb05f40bf815302ae25f40508a1082ff1e6405089da82fb2f2c57f89a102d2028451a4177889e272205fc001022a014c0bd8723014202fc558857302ed05ee6a7801a82f305e4140827d0e5905e638c82830f1d05de383889882e7276448e816d0b41032609984430191057e3ea80238b1e1f5c0af802282c317bc2e7415f84ca1f52059c0b3176202d44d6414b89ea13b40608082828f11cc23f847d01d900f635a803c82270e1450d4017802e057a086c0170295042600b810881db005c0894097802e0432004c0170011000e00b800280f7005c101406f802e132a02dc01710a5016600b867280af005c3464055802e0a6a026c0170cf1012600b863a8057005c0154047802e01ba01ac0350e3601ea01aca7715fd007600e8c3108d230aa00ec4650f9900662b7856501da02dc21b4017802e011c024862102e617ea00bc017003222fc0b08047009200d40ad85fb0726007402d8e6b02f1005e00c804d00aa005c02c809702fa31dc00e81788033013402380490032005c02b846d02f5015e02681470092015c1ee81770d6e11343548c770d3d05de02b804d008e012404d8aad07620ecc0ab8a14828f0134024805707ba05840a38177089e111436641778d5a111c35b405b8092011c37b405780aa013400b817702fa0e4c02c805700b610120bec019002e011c024817b8262056a0bbc16100aa0134023805b1e223be20b0c1610bf605dc02680470a520bdc1ac4179808e01244658099028236820bbc16102e7105402380490ee905c65f5897515b5059e0a98a3482c3011c024815b0b3200020afc0db046204ba0a6cb0102ae054c50941178c96045a0a5c67900b9051e023804d117e3bb401a41458a223a4209fc64b06220d0209ec44517d504ee5eb8a5f029e2cca09cc94b1636285a09bc537194903260ba812316b50036064800c826b014c0bb801b1a9e259a058c0b107961e0a096c115000218da061c415018504761f4880a82370c1431240b18162328a08cc2e5030d045e1ac8845069d04563a3811504c21e8208ac24d0fbe163c3ee41138006120a03acd1300ea2022086c1e51445042e09181250f5904262378002820f0f641a8852f0ea501667898e7d1a11006e0a380590035034e06983351a09008e3be879e8007165c0014009804e008a001c47f00050016004800481fb00240cf40fb8012141a07cc009141503de0048f0081df002476840ed80121972075c0090699038600481ba81bf002476240d9801218c2069c0091ce103460048e5c819b00241e340cb801216ca063c0090689031600483d0816f00246c740b180120362050c0091785024e0048bda81070024041407d8012140202ec0090ac1000e2c98002807305044ac4003800600e421580de808705c40b983ec8073010c01c80030b3211340928d35019a336466488108087000c21987e88073000c21584330b321fa43ea812500721fcc07084dd0b3900e6092851f0f9d000e2c98002805305ac57e40038b32000a011c02300520bec31d400d8dea02da001c473001a00e400187e5087603dc71d835118da38d41c78d33051a01ac075807c801b00e42398003001a1fa43f2843b0d1a10ec20c8e3b069e183c29b852f00ca317402e400d81de10ea001c42907460e5c049813301da11cc02180a1001a1e1c3b8800281430ebc0998461102e1b743708d59018a014c62e8e3503720434056805f15aa180a049c47301260e5c1d18429018e02c4050844d01a5028605089708163002402185730f2e2004065873503d2097c13180c500a6326424683448087010c05840938852024c063c7fd0f92205c17580e08127048406380d101a5010e049804281ef38ec20c8027054603ce033860e81e30bdc75e40ef84c20292076c12502461eaa001c44d000500e62cc803880871fd42258800807300e421480430ffa1f2417580e10b26205a070c125089a358a021c039085211cc2c9804301bf1e1c069c2610ea1010e021837f024a03443e580c7026635643dd88150a3a12e427187110ec6065467c84cd1a9e15fa068c44d1992033632d862f0811032e3e581250196356440a40cb894218f4317840c8087049406587f50f96) (q (ReplayFast.packedGroup 6 0x297401b405f8256023c0ae8053025604d40f9808f014a10fc03781b712120e542de8723039205940ac898514fe19d405a810f032a065c2878143023a0a5c02f80dd05a2061c0c882771b79050e0c484430285065e17f831116a2094c19d8b52825736bc052843f00350296052817b12e102960008109025501be2168571014a06e40d1819700de06ee0508199011d06e6052857100a602840dbc147011d013e29c804e804306e4010407d80fa0082041c0830041045e29c8116835b32ac01040d381a600820d3ca3900410686673802081f703ec01040f981f200820cec5390339064e29c892e831b1124010418b89b60082068c0d10041060e29c87da82df341401041678a7213520b0c4c70041057e262802082b7151c01041518a8200820a6c53f004104f62868020825314e41be412386de008208ec5910041046e29c84cc82331664010410d8a720432027c057009d041617b818a82033a7450d40fd9b0a06da00fc0ff0202018c00f40f5871e03f2049c105012502760b5814c804b15c4012405581421dd201ec42b00aa00f2010c09d02b638e40c1809d02b6164c0c9844501ea00840a840f5813a056c2c98193030603d422d813d023a18b207ac09d02ce056a04ec18d04c2069a010c57d049a060c1f4811b004204f409180f502520eec156811902be077404e4119855a058408c81db013b173404e846c82c309cc07a81d919e602740d0816f02c20922094c44504e603d43128627102617442f8864d04aa05bc124815f03ae02740d08216823709cc22283b90252046a03ac53300e906660cc8837071e06b4080801a83731064484830b0b95030e03f80cf0186059c097401f803e029a0dac6211a021dd20d5c4ed09ca06aa051c0a3026d06a603f83fe82c706a45ac8a3f02c62fba0d4c9b9109d062e0d48422830314e40c0405780ae164c13080071a7105a60a38ec282cf015c1f14125845e08b4026828900b502ce3ac8e9d13b1015e2c9805704c2062a02bc1250166015c222817500022faa059c3e90249015e2b2800f197604942b280570b1202cc1fd84451b2902ce2c480570aca15bc0b340578b12154c0b4863900ae24240da80b300a506d62a9825f0c720de427f84ed0ac61594702813f065105a62b28169024b1594130812482d30fec0ba860882cf014c00d80a11b56023a03bc2ed064e01dc72b414d82d2059a09dc14d0275037628788ff12e1008601080dc830300840c041ad8042135a00cc021003106a601086da823b008408e41a780421e4a0d2c0210c69068e0108420833f00843c6419d80422fea0ccc02106d1065e0108c60832b00843fb41938042202a0c8c0210d8d0636010875e831700843aa4189804220320c3c0210f5d0616010872a830700843f9415f80421cc20adc021102d054601087b682870084400413d80421ff209ac02104dd04b6010873a824f00843b1412580421d3208cc0210e1904360108518821705ac4bb40f380422a12077c3fb0c7e31b201bca3f006e28a46a78a008123199404840cb8de600862cb8020809338ec15182df01e50096012801f0196012206ec793102d03360a0815502a2260471a8a1c8193054c4cd40c1963e2ed40a98c1e8177051c63440b3828a14cc77a40af85d20b9c076407993be01e40b68159146101e65278155176101be31f815a805f00bc0828dbc809f00842cd4023804629040578bb0804702ec05980771bfa2fba010c265004215ec02780230e1605d4223826b000e00845e5828104f61d92011c26b000e09940378393004501be135800704ca00843bf806f0862364c1c280c10de101be01082650efe111c1358007026603040af812516e9013e132826b004215ec037804f0e6e008413d84470b0219842cf82510b2a1ce2027c02104ca01bc3b58447009e0bfc135800704da1bb4046807913da1da42bc8e8d14e901be13280210af601bc0968133029101be01084471aba19842cf825104ca00840a1859504d61cfa027c265004215ec0378595009d0306140827b0ecd01be01082650efe0084223835d192a3322010c59700de163c09687f904ca1ec4010826d024e1c12037c5950042163c13280cd011a01bc060857501de037403780c10b1e0322077c2650b1e1ee401081f305fe15b4077851b09c603243ff40c1819a07cc010846105fe030471a8e8d0002014a060c0cd004202340ba89aa80df0304010835d019a02340f9846105fe09ac003857900de3a3473f8343181901be23089e305ee1b0c03784cf0231037608581330af22652060c26508c2030206cc07b00a503361358021019a11842c7800704da1bec20586370e0103362c7826d0e1d032621787e680eb0f6416c846c8043163c01087bd0b2e09ac01087c5000e01d431b87c080eb01d413284070191008613280210b2e101c060c001004704cc09a40218ada008c21a859704d6001c1c980210ff5008e01184310b2e000408a81751b260e1451d813d0fa101d613287b30f3a03043d6843100ea1e92060c59704d60994203813302161ec400381751905024e017899280fb14fc2a1807c810715cc19a80c101b2020a03cc4430ca6172462c4009819a0024086405599f6114c17b8571085614446ce8c7519c60d2c1b6832b1d1201e406e829f0126015472a81e71c0906060a3859a82ff34743ad80671735) (ReplayFast.packedGroup 6 0x31ec007811701c9001e1308006802300040094007800e00e403f80370062002c02380570ae609740508001003600b401583fb02fa00445e58b2d009605d43778de30d9e02340a78742802305f401080d101f600442228176805b0ebc003800b000200e42b980a10036097401b8031008e00ec0be802b00de0042015c02100f900460608011005602b401680c1007e36e4446804b096e03241698aff1536024c02080351b5220f43288440807f15ac5948bc702a630c201dc0070ae6028400d825b04ba1a6c0d4841901f603140784039806e00c40058007008e15cc12e8001002620e46a7831b00c639640258173007600e40108bc700fa018201bc04f0017001c01b845507f6051c023857304c200fc003803708aa0fec00581471a3a1dd2005c007028e098401b845507f6011c2b9800b007f018c644805513b1002e01b8007028e098401880471cb227646f18c77001500de0a38007006e004c6a7831b01da00c402380b28037098400d4037800e051c2b982610142006a015cbcd17fa30da00dc04700362762003c007007e063c6a780470eb1001e13080070005006e03f8de3019e351c098400b806207a42b98537014604dc075802b0352042419f807f0262033c30d85730c8e002c02480370035002e130800a805709840f485730006098c0f6825f1b9e04242a9855f0466023c29b82f906920d1c07480df00560a4402d811900d60a740ce40538002000a00dc2e3101e1c5403b84c1021a006a024c0a1067e21d2023c057008e0984093404785020984096404599d6044a01ec59308a631dc08c81811d1205a401e80bb008a03b408384011a3901163ad83fb002500f622980bb01de14dc63b803d023205a417b81811d12319c1c78049008a01fc3a4802b0062038408685310c8e06ac3098499015e059a022c4530ded010e5938153178900fe0848002803f04cc001401b82c2057c023401380ba00fa004c0090009000e0d980130036000c02c401b8036004c23e8162803705ec00d80a1011d006e0a3801380e2014c034805f106e24240228043003e001400d80131a9e02844b8827f06fe33e405b83db063a049404080c680e3011469c405f8026016600d8d4f011e02840b140458026014c05085510aa6010c00f801b1a9e01a40dd808f1572242418880dd029238e463d813e8087006c00980b0803f014c021801b003e035c31c4043808a010c1bf801b1a9e01a40f4825f00a6017c1e483a90cb214dc484831d00b10116009801b0162015c02980130142006c6a7804500be0cec06e406f82b6020a021c069106e0362009c53d008615cc034833b0026235c45681750e0d004e021856f0aae1534034827f07b601bc0098122808715bc27d84f10ae6006c03487890e0e22b4450827f075e0d3c1e488a5111e010c17f806f92120242034c2f70d220664211405f8b8a097c27a84ff03d205141a7405d80be0274508815715fd01160bc80be807f01bc3cc403980723ab4528403982da05645194029887e03040ac8028806f11dc08f403184d2098c002402f9b0a38e403a400b8232001a002c045001600140348031026a00dc01381330cca00cc20c80390096110401f87c302fa02d40648aff00822a6c00a807f088207cc5da81c9005e08243ad80a7017206fc038403f8062002c002803908820114025803700d204d40f98829015600ec33a8a35002a2a6c01f8bb5021e072435c8dbd173a082407e80f28077055c4fd8141129d00e60228005006204d40f98089007601740aa80391405017603c80ab135a29044e1820f00e607241118f2f0bc500ee022800b011200c401b8133000a00cc20c841700d204d401386650076017c06a809702b205b407987b51b0a0a5c39e856b1486046c3f8858700b9022604481590115022602280370f8601a40058133006200140198419026a009c332808901e6361414b852302fe026c74380cc813705c403889c30ad62fca045c0370f8601140058b41000a00c433a8133006610640348135004e19940b58977016a022c04cc29701e5022e0f98b07022201c4586853b05aa2c143ad833b041212f405e407181e63614291817f023614d44194045800e002e0028031006e002c23c80e702e604cc3a4833501e9002e01b8133006200140058477028e00ce4ec85a102e605ac3e1897e8017114c0764005806e04cc6f18c77000e00dc067812f010e378c3a48c890206018c03580051b4636bc0348031004e04cc37f83930cfa283c04d8129074602ac1b2813b039200cc166800b008a04e404d8175003a118c5034045832201c40224069806204d401b8829027a0464003808b1912033c6f1800500d203dc33e8207033605341d184928117029408c8007023a00c409a81f3006e20a40998665111a022c03f8099014e1d6c00680f905ee06b4054804b02fa07ec0d381b101922e3c00a85b71739026601b8135027a00c4414866519da062c0698c9f031a398a045c0a50232001c018813502de022c04c81750282061c0c282770295029608c8007023a04d409e8037004e048406a87c301ee025c0d081510636003400e81a48117022c02f8a06811731fc0254031806e19940508031011606d40be805f00df0dd4503405f813a05640b68a08806f017c01b81b30142014a01bc0010212024402f80a1000204243108daf0eb2))) (q (ReplayFast.packedGroup 4 0xc22a801b006202540d78620803700240a3802b011d002e00481470036002c047401b80c6019403380091186003c001845501fe1882007c0090017002c01080098002013c00180f30012007c013802e801303cc007875b0f86007c004801a801f03cc6a88565001e158c2a885530a6a00c401680330f86001400c801f018605d420c8009022219d45a0801b067612f4014823f0392184c01a80cb044238641608193004900ce2b780a0805b0004016805301e6015c01980cf1a9e1d24009402d80a6000407980990062015c0808018805700c46e740298052270a012c2c119260c440c14021807a04ca00cc019033d006e2fc8139004a199409980a10e92033c53484151291006600d80210031009604f80428033000c08a8133004e006401740218036116c4848707026601ec5148a5d16e5006e08a80010726007a00bc0171a2a2e8a00bce191a2a2e941218afa80130d6c00d845b06f20024010845b06f2002417887ed00ae15c463985851052009c03f80a1002e31ec09f82bf02fe0bcc0368a828013116c02b85710aca31941c3807f0011008622d83930042105c001401b80ae0d6c299845b07b2006400d402185ee116c022811480370bdc6cd8105083e1d242a8802480330bdc22d8533023a015c4808381085a00143a480db0032) (q (ReplayFast.packedGroup 3 0x24000800b000e04cc007866500260284002802700fe01340048003111a00a411f801902ea2d040e4800d0412005400b81c504e60a0401a86090f4e17843094017816a042c011401580062d0400586650026028433a817d002a2bfc05a8041002d0036007800b0cca004c0508029000e001403f8027009a08fc004801902ea2d040e4800d014e01440258a9b002a2bfc0548035088a024a007c00b000e0c6c3e18d0b010e0214003800b0cca002400181a1003203ec006801c8017000c08c805280130464001c00f000600240a380e28007000c00480210006002c00481470062011c72c89d88007002c0048147011e) (ReplayFast.packedGroup 0 0x1811d000e002c00080cf0e92353c00480108003))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok21160 : (runProg 6 (evenMask 217) (s21160,get4 s21160 0) p21160).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit112466.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H1_R1_H2_R1_H3_R1_H3_R1_H3_R1_H4_R1.H3 := by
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
  have Z6 := (m.upC 0 0 [1, 16] (by decide))
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z13 := (m.upC 0 0 [4, 16] (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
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
  have Z154 := (m.upC 3 0 [7, 35] (by decide))
  have Z157 := (m.upC 3 0 [19, 35] (by decide))
  have Z158 := (m.lowC 3 0 [2, 1, 7, 11, 19, 35] (by decide))
  have Z160 := (m.upC 3 1 [2, 7] (by decide))
  have Z161 := (m.upC 3 1 [2, 11] (by decide))
  have Z162 := (m.upC 3 1 [2, 19] (by decide))
  have Z163 := (m.upC 3 1 [2, 35] (by decide))
  have Z164 := (m.upC 3 1 [1, 7] (by decide))
  have Z165 := (m.upC 3 1 [1, 11] (by decide))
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
  have Z248 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z251 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z258 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z270 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z275 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z276 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z279 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z280 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z281 := (m.sepC 6 (by decide))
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
  have Z367 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z373 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z384 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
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
  have Z464 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z482 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z512 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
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
  have Z581 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z587 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z602 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z603 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z648 := (m.lowC 12 1 [13, 14, 8, 28, 44] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z650 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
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
  have Z721 := (m.upC 14 0 [12, 30, 46] (by decide))
  have Z722 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z723 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z724 := (m.upC 14 0 [10, 30, 46] (by decide))
  have Z725 := (m.upC 14 0 [6, 30, 46] (by decide))
  have Z731 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z759 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z760 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z762 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z851 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z854 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z894 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z944 := (m.upC 18 1 [19, 16, 22] (by decide))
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
  have Z1006 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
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
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1122 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1134 := (m.upC 22 0 [23, 18, 30] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1178 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1204 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1208 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1320 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1346 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1347 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1537 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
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
  have Z1575 := (m.lowC 30 0 [31, 28, 26, 22, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1636 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1645 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1648 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1694 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1700 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1738 := (m.lowC 33 0 [35, 37, 41, 49, 1] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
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
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1952 := (m.upC 37 1 [36, 39, 45] (by decide))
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
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2005 := (m.upC 38 1 [39, 36, 46] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2008 := (m.upC 38 1 [39, 34, 46] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2011 := (m.upC 38 1 [39, 46, 54] (by decide))
  have Z2012 := (m.upC 38 1 [39, 46, 6] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2014 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2018 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2023 := (m.upC 38 1 [46, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2026 := (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2051 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2060 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2062 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2065 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2066 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2123 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2163 := (m.upC 41 1 [40, 43, 45] (by decide))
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
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2216 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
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
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2322 := (m.upC 44 1 [45, 46, 40] (by decide))
  have Z2323 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2325 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2328 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2375 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2376 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2379 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2380 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2382 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2385 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2391 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2397 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2398 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2399 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2400 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2405 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2408 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2414 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2417 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2420 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2432 := (m.upC 46 1 [47, 42, 38] (by decide))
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
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2482 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2483 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2486 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2488 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2491 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2492 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2494 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2497 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2502 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2538 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2544 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2550 := (m.upC 48 1 [52, 56, 32] (by decide))
  have Z2551 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2598 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2599 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2609 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2610 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.upC 50 1 [51, 54, 58] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2647 := (m.upC 50 1 [51, 58, 34] (by decide))
  have Z2648 := (m.upC 50 1 [51, 58, 18] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2659 := (m.upC 50 1 [58, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2662 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2671 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2683 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2684 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2693 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2695 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2696 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2698 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2699 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2704 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2705 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2713 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2714 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2715 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2716 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2717 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2718 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2719 := (m.pinC 52 0 (by decide))
  have Z2720 := (m.pinC 52 1 (by decide))
  have Z2721 := (m.upC 52 0 [53, 54] (by decide))
  have Z2725 := (m.upC 52 0 [53, 20] (by decide))
  have Z2728 := (m.upC 52 0 [54, 36] (by decide))
  have Z2729 := (m.upC 52 0 [54, 20] (by decide))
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
  have Z2756 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2763 := (m.upC 53 0 [52, 37, 21] (by decide))
  have Z2780 := (m.upC 53 1 [52, 55, 49] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2784 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2785 := (m.upC 53 1 [52, 49, 37] (by decide))
  have Z2786 := (m.upC 53 1 [52, 49, 21] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2789 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2807 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2819 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2833 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2835 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2836 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2844 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2845 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2846 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2848 := (m.upC 54 1 [52, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2890 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2893 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2902 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2914 := (m.upC 56 0 [57, 58] (by decide))
  have Z2915 := (m.upC 56 0 [57, 60] (by decide))
  have Z2916 := (m.upC 56 0 [57, 48] (by decide))
  have Z2917 := (m.upC 56 0 [57, 40] (by decide))
  have Z2918 := (m.upC 56 0 [57, 24] (by decide))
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
  have Z3036 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3072 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3136 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3142 := (m.upC 60 1 [62, 56, 52] (by decide))
  have Z3148 := (m.upC 60 1 [56, 52, 44] (by decide))
  have Z3149 := (m.upC 60 1 [56, 52, 28] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3242 := (m.upC 62 1 [63, 58, 54] (by decide))
  have Z3243 := (m.upC 62 1 [63, 58, 46] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3583 := (m.bitC 27 2 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z4164 := (m.poolC true [21, 47] [2] 0 1 (by decide))
  have Z4219 := (m.poolC true [22, 42] [2] 0 0 (by decide))
  have Z4228 := (m.poolC true [22, 47] [2] 0 1 (by decide))
  have Z4232 := (m.poolC true [22, 49] [2] 0 1 (by decide))
  have Z4240 := (m.poolC true [22, 55] [2] 0 1 (by decide))
  have Z4252 := (m.poolC true [22, 62] [2] 0 1 (by decide))
  have Z4274 := (m.poolC true [25, 41] [1] 1 0 (by decide))
  have Z4306 := (m.poolC true [25, 61] [1] 1 0 (by decide))
  have Z4310 := (m.poolC true [25, 62] [1] 1 0 (by decide))
  have Z4330 := (m.poolC true [26, 41] [1] 1 0 (by decide))
  have Z4344 := (m.poolC true [26, 47] [2] 0 1 (by decide))
  have Z4346 := (m.poolC true [26, 49] [1] 1 0 (by decide))
  have Z4348 := (m.poolC true [26, 49] [2] 0 1 (by decide))
  have Z4354 := (m.poolC true [26, 55] [1] 1 0 (by decide))
  have Z4356 := (m.poolC true [26, 55] [2] 0 1 (by decide))
  have Z4362 := (m.poolC true [26, 61] [1] 1 0 (by decide))
  have Z4367 := (m.poolC true [26, 62] [2] 0 0 (by decide))
  have Z4368 := (m.poolC true [26, 62] [2] 0 1 (by decide))
  have Z4382 := (m.poolC true [28, 41] [1] 1 0 (by decide))
  have Z4395 := (m.poolC true [28, 47] [2] 0 0 (by decide))
  have Z4396 := (m.poolC true [28, 47] [2] 0 1 (by decide))
  have Z4398 := (m.poolC true [28, 49] [1] 1 0 (by decide))
  have Z4408 := (m.poolC true [28, 55] [2] 0 1 (by decide))
  have Z4414 := (m.poolC true [28, 61] [1] 1 0 (by decide))
  have Z4475 := (m.poolC true [37, 41] [2] 0 0 (by decide))
  have Z4480 := (m.poolC true [37, 42] [2] 0 1 (by decide))
  have Z4488 := (m.poolC true [37, 47] [2] 0 1 (by decide))
  have Z4490 := (m.poolC true [37, 49] [1] 1 0 (by decide))
  have Z4496 := (m.poolC true [37, 50] [2] 0 1 (by decide))
  have Z4556 := (m.poolC true [41, 42] [2] 0 1 (by decide))
  have Z4561 := (m.poolC true [41, 47] [1] 0 0 (by decide))
  have Z4563 := (m.poolC true [41, 47] [2] 0 0 (by decide))
  have Z4564 := (m.poolC true [41, 47] [2] 0 1 (by decide))
  have Z4591 := (m.poolC true [42, 44] [2] 0 0 (by decide))
  have Z4592 := (m.poolC true [42, 44] [2] 0 1 (by decide))
  have Z4593 := (m.poolC true [42, 47] [1] 0 0 (by decide))
  have Z4596 := (m.poolC true [42, 47] [2] 0 1 (by decide))
  have Z4600 := (m.poolC true [42, 49] [2] 0 1 (by decide))
  have Z4604 := (m.poolC true [42, 50] [2] 0 1 (by decide))
  have Z4614 := (m.poolC true [42, 61] [1] 1 0 (by decide))
  have Z4616 := (m.poolC true [42, 61] [2] 0 1 (by decide))
  have Z4620 := (m.poolC true [42, 62] [2] 0 1 (by decide))
  have Z4624 := (m.poolC true [44, 47] [2] 0 1 (by decide))
  have Z4626 := (m.poolC true [44, 49] [1] 1 0 (by decide))
  have Z4650 := (m.poolC true [47, 49] [1] 1 0 (by decide))
  have Z4656 := (m.poolC true [47, 50] [2] 0 1 (by decide))
  have Z4660 := (m.poolC true [47, 55] [2] 0 1 (by decide))
  have Z4665 := (m.poolC true [47, 61] [1] 0 0 (by decide))
  have Z4666 := (m.poolC true [47, 61] [1] 1 0 (by decide))
  have Z4667 := (m.poolC true [47, 61] [2] 0 0 (by decide))
  have Z4668 := (m.poolC true [47, 61] [2] 0 1 (by decide))
  have Z4671 := (m.poolC true [47, 62] [2] 0 0 (by decide))
  have Z4672 := (m.poolC true [47, 62] [2] 0 1 (by decide))
  have Z4676 := (m.poolC true [49, 50] [2] 0 1 (by decide))
  have Z4678 := (m.poolC true [49, 55] [1] 1 0 (by decide))
  have Z4680 := (m.poolC true [49, 55] [2] 0 1 (by decide))
  have Z4686 := (m.poolC true [49, 61] [1] 1 0 (by decide))
  have Z4704 := (m.poolC true [50, 61] [2] 0 1 (by decide))
  have Z4708 := (m.poolC true [50, 62] [2] 0 1 (by decide))
  have Z4716 := (m.poolC true [55, 61] [2] 0 1 (by decide))
  have Z4729 := (m.poolC true [61, 62] [1] 0 0 (by decide))
  have Z4730 := (m.poolC true [61, 62] [1] 1 0 (by decide))
  have Z4731 := (m.poolC true [61, 62] [2] 0 0 (by decide))
  have Z5058 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [21, 44, 61] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [21, 49, 61] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [21, 50, 61] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [22, 25, 62] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [22, 26, 28] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [22, 28, 47] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [22, 28, 55] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [22, 28, 62] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [22, 41, 42] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [22, 49, 62] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 61] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 61] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 61] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 61] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [26, 41, 44] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [26, 44, 55] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 61] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 55, 61] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 61] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [28, 50, 55] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 61, 62] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [37, 42, 61] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 61] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 61] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [41, 44, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [41, 49, 50] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [41, 49, 55] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 61] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 61] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 55, 61] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 61, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 61] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 55, 61] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [50, 55, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 61, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5958 := (m.poolC false [5, 9] [48] 1 0 (by decide))
  have Z5962 := (m.poolC false [5, 10] [48] 1 0 (by decide))
  have Z5966 := (m.poolC false [5, 12] [48] 1 0 (by decide))
  have Z5970 := (m.poolC false [5, 15] [48] 1 0 (by decide))
  have Z5982 := (m.poolC false [5, 23] [48] 1 0 (by decide))
  have Z5986 := (m.poolC false [5, 27] [48] 1 0 (by decide))
  have Z5994 := (m.poolC false [5, 30] [48] 1 0 (by decide))
  have Z5998 := (m.poolC false [5, 33] [48] 1 0 (by decide))
  have Z6006 := (m.poolC false [5, 39] [48] 1 0 (by decide))
  have Z6010 := (m.poolC false [5, 43] [48] 1 0 (by decide))
  have Z6014 := (m.poolC false [5, 45] [48] 1 0 (by decide))
  have Z6016 := (m.poolC false [5, 45] [60] 0 1 (by decide))
  have Z6018 := (m.poolC false [5, 46] [48] 1 0 (by decide))
  have Z6022 := (m.poolC false [5, 51] [48] 1 0 (by decide))
  have Z6030 := (m.poolC false [6, 9] [48] 1 0 (by decide))
  have Z6034 := (m.poolC false [6, 10] [48] 1 0 (by decide))
  have Z6036 := (m.poolC false [6, 10] [60] 0 1 (by decide))
  have Z6038 := (m.poolC false [6, 12] [48] 1 0 (by decide))
  have Z6040 := (m.poolC false [6, 12] [60] 0 1 (by decide))
  have Z6042 := (m.poolC false [6, 15] [48] 1 0 (by decide))
  have Z6044 := (m.poolC false [6, 15] [60] 0 1 (by decide))
  have Z6050 := (m.poolC false [6, 18] [48] 1 0 (by decide))
  have Z6054 := (m.poolC false [6, 23] [48] 1 0 (by decide))
  have Z6066 := (m.poolC false [6, 30] [48] 1 0 (by decide))
  have Z6070 := (m.poolC false [6, 33] [48] 1 0 (by decide))
  have Z6086 := (m.poolC false [6, 45] [48] 1 0 (by decide))
  have Z6088 := (m.poolC false [6, 45] [60] 0 1 (by decide))
  have Z6092 := (m.poolC false [6, 46] [60] 0 1 (by decide))
  have Z6106 := (m.poolC false [9, 12] [48] 1 0 (by decide))
  have Z6110 := (m.poolC false [9, 15] [48] 1 0 (by decide))
  have Z6122 := (m.poolC false [9, 23] [48] 1 0 (by decide))
  have Z6126 := (m.poolC false [9, 27] [48] 1 0 (by decide))
  have Z6134 := (m.poolC false [9, 30] [48] 1 0 (by decide))
  have Z6138 := (m.poolC false [9, 33] [48] 1 0 (by decide))
  have Z6142 := (m.poolC false [9, 34] [48] 1 0 (by decide))
  have Z6146 := (m.poolC false [9, 39] [48] 1 0 (by decide))
  have Z6148 := (m.poolC false [9, 39] [60] 0 1 (by decide))
  have Z6150 := (m.poolC false [9, 43] [48] 1 0 (by decide))
  have Z6154 := (m.poolC false [9, 45] [48] 1 0 (by decide))
  have Z6156 := (m.poolC false [9, 45] [60] 0 1 (by decide))
  have Z6158 := (m.poolC false [9, 46] [48] 1 0 (by decide))
  have Z6160 := (m.poolC false [9, 46] [60] 0 1 (by decide))
  have Z6162 := (m.poolC false [9, 51] [48] 1 0 (by decide))
  have Z6170 := (m.poolC false [10, 12] [48] 1 0 (by decide))
  have Z6172 := (m.poolC false [10, 12] [60] 0 1 (by decide))
  have Z6174 := (m.poolC false [10, 15] [48] 1 0 (by decide))
  have Z6176 := (m.poolC false [10, 15] [60] 0 1 (by decide))
  have Z6182 := (m.poolC false [10, 18] [48] 1 0 (by decide))
  have Z6186 := (m.poolC false [10, 23] [48] 1 0 (by decide))
  have Z6190 := (m.poolC false [10, 27] [48] 1 0 (by decide))
  have Z6202 := (m.poolC false [10, 33] [48] 1 0 (by decide))
  have Z6206 := (m.poolC false [10, 34] [48] 1 0 (by decide))
  have Z6210 := (m.poolC false [10, 39] [48] 1 0 (by decide))
  have Z6214 := (m.poolC false [10, 43] [48] 1 0 (by decide))
  have Z6218 := (m.poolC false [10, 45] [48] 1 0 (by decide))
  have Z6220 := (m.poolC false [10, 45] [60] 0 1 (by decide))
  have Z6222 := (m.poolC false [10, 46] [48] 1 0 (by decide))
  have Z6226 := (m.poolC false [10, 51] [48] 1 0 (by decide))
  have Z6234 := (m.poolC false [12, 15] [48] 1 0 (by decide))
  have Z6236 := (m.poolC false [12, 15] [60] 0 1 (by decide))
  have Z6238 := (m.poolC false [12, 17] [48] 1 0 (by decide))
  have Z6246 := (m.poolC false [12, 23] [48] 1 0 (by decide))
  have Z6250 := (m.poolC false [12, 27] [48] 1 0 (by decide))
  have Z6258 := (m.poolC false [12, 30] [48] 1 0 (by decide))
  have Z6260 := (m.poolC false [12, 30] [60] 0 1 (by decide))
  have Z6262 := (m.poolC false [12, 33] [48] 1 0 (by decide))
  have Z6266 := (m.poolC false [12, 34] [48] 1 0 (by decide))
  have Z6270 := (m.poolC false [12, 39] [48] 1 0 (by decide))
  have Z6272 := (m.poolC false [12, 39] [60] 0 1 (by decide))
  have Z6274 := (m.poolC false [12, 43] [48] 1 0 (by decide))
  have Z6276 := (m.poolC false [12, 43] [60] 0 1 (by decide))
  have Z6278 := (m.poolC false [12, 45] [48] 1 0 (by decide))
  have Z6280 := (m.poolC false [12, 45] [60] 0 1 (by decide))
  have Z6282 := (m.poolC false [12, 46] [48] 1 0 (by decide))
  have Z6284 := (m.poolC false [12, 46] [60] 0 1 (by decide))
  have Z6286 := (m.poolC false [12, 51] [48] 1 0 (by decide))
  have Z6294 := (m.poolC false [15, 17] [48] 1 0 (by decide))
  have Z6298 := (m.poolC false [15, 18] [48] 1 0 (by decide))
  have Z6302 := (m.poolC false [15, 23] [48] 1 0 (by decide))
  have Z6304 := (m.poolC false [15, 23] [60] 0 1 (by decide))
  have Z6306 := (m.poolC false [15, 27] [48] 1 0 (by decide))
  have Z6308 := (m.poolC false [15, 27] [60] 0 1 (by decide))
  have Z6314 := (m.poolC false [15, 30] [48] 1 0 (by decide))
  have Z6316 := (m.poolC false [15, 30] [60] 0 1 (by decide))
  have Z6318 := (m.poolC false [15, 33] [48] 1 0 (by decide))
  have Z6320 := (m.poolC false [15, 33] [60] 0 1 (by decide))
  have Z6322 := (m.poolC false [15, 34] [48] 1 0 (by decide))
  have Z6324 := (m.poolC false [15, 34] [60] 0 1 (by decide))
  have Z6326 := (m.poolC false [15, 39] [48] 1 0 (by decide))
  have Z6328 := (m.poolC false [15, 39] [60] 0 1 (by decide))
  have Z6330 := (m.poolC false [15, 43] [48] 1 0 (by decide))
  have Z6332 := (m.poolC false [15, 43] [60] 0 1 (by decide))
  have Z6334 := (m.poolC false [15, 45] [48] 1 0 (by decide))
  have Z6336 := (m.poolC false [15, 45] [60] 0 1 (by decide))
  have Z6338 := (m.poolC false [15, 46] [48] 1 0 (by decide))
  have Z6340 := (m.poolC false [15, 46] [60] 0 1 (by decide))
  have Z6342 := (m.poolC false [15, 51] [48] 1 0 (by decide))
  have Z6354 := (m.poolC false [17, 23] [48] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 27] [48] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 34] [48] 1 0 (by decide))
  have Z6378 := (m.poolC false [17, 39] [48] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 45] [48] 1 0 (by decide))
  have Z6414 := (m.poolC false [18, 30] [48] 1 0 (by decide))
  have Z6418 := (m.poolC false [18, 33] [48] 1 0 (by decide))
  have Z6434 := (m.poolC false [18, 45] [48] 1 0 (by decide))
  have Z6442 := (m.poolC false [18, 51] [48] 1 0 (by decide))
  have Z6450 := (m.poolC false [23, 27] [48] 1 0 (by decide))
  have Z6458 := (m.poolC false [23, 30] [48] 1 0 (by decide))
  have Z6462 := (m.poolC false [23, 33] [48] 1 0 (by decide))
  have Z6470 := (m.poolC false [23, 39] [48] 1 0 (by decide))
  have Z6478 := (m.poolC false [23, 45] [48] 1 0 (by decide))
  have Z6482 := (m.poolC false [23, 46] [48] 1 0 (by decide))
  have Z6486 := (m.poolC false [23, 51] [48] 1 0 (by decide))
  have Z6502 := (m.poolC false [27, 33] [48] 1 0 (by decide))
  have Z6506 := (m.poolC false [27, 34] [48] 1 0 (by decide))
  have Z6510 := (m.poolC false [27, 39] [48] 1 0 (by decide))
  have Z6514 := (m.poolC false [27, 43] [48] 1 0 (by decide))
  have Z6518 := (m.poolC false [27, 45] [48] 1 0 (by decide))
  have Z6522 := (m.poolC false [27, 46] [48] 1 0 (by decide))
  have Z6526 := (m.poolC false [27, 51] [48] 1 0 (by decide))
  have Z6570 := (m.poolC false [30, 33] [48] 1 0 (by decide))
  have Z6574 := (m.poolC false [30, 34] [48] 1 0 (by decide))
  have Z6588 := (m.poolC false [30, 45] [60] 0 1 (by decide))
  have Z6590 := (m.poolC false [30, 46] [48] 1 0 (by decide))
  have Z6592 := (m.poolC false [30, 46] [60] 0 1 (by decide))
  have Z6602 := (m.poolC false [33, 34] [48] 1 0 (by decide))
  have Z6606 := (m.poolC false [33, 39] [48] 1 0 (by decide))
  have Z6610 := (m.poolC false [33, 43] [48] 1 0 (by decide))
  have Z6614 := (m.poolC false [33, 45] [48] 1 0 (by decide))
  have Z6618 := (m.poolC false [33, 46] [48] 1 0 (by decide))
  have Z6622 := (m.poolC false [33, 51] [48] 1 0 (by decide))
  have Z6634 := (m.poolC false [34, 43] [48] 1 0 (by decide))
  have Z6638 := (m.poolC false [34, 45] [48] 1 0 (by decide))
  have Z6642 := (m.poolC false [34, 46] [48] 1 0 (by decide))
  have Z6646 := (m.poolC false [34, 51] [48] 1 0 (by decide))
  have Z6654 := (m.poolC false [39, 43] [48] 1 0 (by decide))
  have Z6656 := (m.poolC false [39, 43] [60] 0 1 (by decide))
  have Z6658 := (m.poolC false [39, 45] [48] 1 0 (by decide))
  have Z6660 := (m.poolC false [39, 45] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [39, 46] [60] 0 1 (by decide))
  have Z6666 := (m.poolC false [39, 51] [48] 1 0 (by decide))
  have Z6674 := (m.poolC false [43, 45] [48] 1 0 (by decide))
  have Z6678 := (m.poolC false [43, 46] [48] 1 0 (by decide))
  have Z6680 := (m.poolC false [43, 46] [60] 0 1 (by decide))
  have Z6682 := (m.poolC false [43, 51] [48] 1 0 (by decide))
  have Z6690 := (m.poolC false [45, 46] [48] 1 0 (by decide))
  have Z6692 := (m.poolC false [45, 46] [60] 0 1 (by decide))
  have Z6694 := (m.poolC false [45, 51] [48] 1 0 (by decide))
  have Z6702 := (m.poolC false [46, 51] [48] 1 0 (by decide))
  have Z6714 := (m.poolC false [5, 6, 10] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [5, 6, 18] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [5, 6, 27] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [5, 6, 30] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [5, 6, 34] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [5, 6, 43] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [5, 6, 45] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [5, 6, 46] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [5, 6, 51] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [5, 9, 30] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [5, 9, 45] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [5, 10, 12] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [5, 10, 15] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [5, 10, 18] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [5, 10, 30] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [5, 10, 45] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [5, 10, 46] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [5, 10, 51] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [5, 12, 15] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [5, 12, 23] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [5, 12, 45] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [5, 12, 46] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [5, 12, 51] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [5, 15, 45] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [5, 15, 46] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [5, 17, 30] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [5, 17, 45] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [5, 18, 30] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [5, 23, 30] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [5, 23, 46] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [5, 27, 30] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [5, 27, 45] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [5, 27, 46] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [5, 30, 33] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [5, 30, 39] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [5, 30, 43] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [5, 30, 45] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [5, 30, 46] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [5, 30, 51] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [5, 34, 45] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [5, 39, 45] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [5, 39, 46] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [5, 43, 45] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [5, 43, 46] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [5, 45, 46] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [5, 45, 51] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [6, 9, 10] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [6, 9, 15] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [6, 9, 17] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [6, 9, 18] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [6, 9, 27] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [6, 9, 30] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [6, 9, 39] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [6, 9, 43] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [6, 9, 45] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [6, 9, 46] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [6, 9, 51] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [6, 10, 12] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [6, 10, 15] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [6, 10, 18] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [6, 10, 23] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [6, 10, 27] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [6, 10, 30] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [6, 10, 33] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [6, 10, 34] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [6, 10, 39] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [6, 10, 43] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [6, 10, 45] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [6, 10, 46] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [6, 10, 51] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [6, 12, 15] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [6, 12, 18] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [6, 12, 30] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [6, 12, 43] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [6, 12, 45] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [6, 12, 46] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [6, 15, 17] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [6, 15, 18] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [6, 15, 27] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [6, 15, 30] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [6, 15, 33] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [6, 15, 34] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [6, 15, 43] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [6, 15, 45] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [6, 15, 46] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [6, 15, 51] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [6, 18, 34] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [6, 23, 30] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [6, 23, 34] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [6, 23, 46] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [6, 27, 30] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [6, 27, 34] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [6, 27, 46] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [6, 30, 39] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [6, 30, 43] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [6, 30, 45] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [6, 30, 46] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [6, 33, 46] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [6, 39, 45] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [6, 43, 45] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [6, 43, 46] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [6, 45, 46] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [6, 46, 51] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 10, 12] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 10, 30] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 45] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 10, 46] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [9, 12, 15] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [9, 12, 18] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 12, 23] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [9, 12, 30] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 12, 39] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [9, 12, 43] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 45] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [9, 12, 46] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [9, 12, 51] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 45] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 15, 46] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 17, 45] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [9, 18, 30] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [9, 23, 30] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 23, 45] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 27, 45] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [9, 27, 46] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [9, 30, 33] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [9, 30, 39] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [9, 30, 43] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 30, 45] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [9, 30, 46] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [9, 30, 51] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 34, 45] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 39, 45] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [9, 39, 46] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 43, 45] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [9, 43, 46] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 45, 46] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 45, 51] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [10, 12, 15] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [10, 12, 18] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [10, 12, 23] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [10, 12, 27] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [10, 12, 34] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [10, 12, 39] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [10, 12, 43] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [10, 12, 45] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [10, 12, 46] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [10, 12, 51] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [10, 15, 17] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [10, 15, 18] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [10, 15, 30] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [10, 15, 33] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 45] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [10, 15, 46] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7219 := (m.poolC false [10, 18, 33] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [10, 18, 39] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [10, 23, 30] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [10, 23, 46] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [10, 27, 30] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 27, 45] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [10, 30, 39] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 45] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [10, 30, 51] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [10, 33, 46] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 45] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [10, 39, 45] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [10, 39, 46] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [10, 43, 46] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 45, 46] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [10, 46, 51] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [12, 15, 18] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 23] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [12, 15, 33] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 45] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [12, 15, 46] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [12, 15, 51] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [12, 18, 30] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [12, 23, 30] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 23, 39] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [12, 23, 43] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [12, 23, 45] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [12, 23, 46] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [12, 27, 30] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [12, 27, 45] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [12, 30, 39] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [12, 30, 43] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [12, 30, 45] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 30, 46] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [12, 30, 51] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [12, 33, 46] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [12, 39, 43] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [12, 39, 45] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [12, 39, 46] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [12, 39, 51] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [12, 43, 45] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [12, 45, 46] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [12, 45, 51] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [12, 46, 51] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [15, 17, 30] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [15, 17, 33] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [15, 17, 34] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 45] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [15, 18, 30] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 18, 45] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [15, 23, 30] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [15, 23, 45] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [15, 23, 46] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 27, 45] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [15, 30, 33] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [15, 30, 34] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 30, 43] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 45] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 30, 46] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 30, 51] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 33, 45] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [15, 33, 46] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 34, 45] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 39, 45] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 39, 46] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 43, 45] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [15, 43, 46] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 45, 46] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 45, 51] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 46, 51] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 30] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 23, 45] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 27, 45] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 45, 51] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 30, 39] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [23, 27, 45] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 30, 46] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 39, 45] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 39, 46] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 43, 45] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [27, 30, 46] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [27, 39, 45] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [27, 43, 45] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [27, 45, 51] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [30, 39, 43] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [30, 39, 45] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [30, 39, 46] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [30, 39, 51] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 43, 45] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [30, 43, 46] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [30, 43, 51] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [30, 45, 46] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [30, 46, 51] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [34, 39, 45] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 43, 45] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [39, 43, 45] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [39, 45, 46] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [39, 45, 51] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [43, 45, 46] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [43, 45, 51] [] 0 0 (by decide))
  intro h14 h15 h46 h58 h60 h64 h78 h79 h91 h94 h96 h103 h124 h128
  have u14 := posOk (f:=f) (i:=14) ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mpr h14)
  have u15 := posOk (f:=f) (i:=15) ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mpr h15)
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := posOk (f:=f) (i:=58) ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mpr h58)
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := posOk (f:=f) (i:=94) ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mpr h94)
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u103 := posOk (f:=f) (i:=103) ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mpr h103)
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := posOk (f:=f) (i:=128) ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mpr h128)
  have u1 := Z1
  have u65 := Z2
  have u4 := Z141
  have u68 := Z142
  have u30 := (R u94 Z1500 94)
  have u32 := (R u96 Z1606 96)
  have u95 := (R u128 (R u96 (R u94 Z1636 94) 96) 128)
  have u92 := (R u128 (R u96 (R u94 Z1645 94) 96) 128)
  have u88 := (R u128 (R u96 (R u94 Z1647 94) 96) 128)
  have u80 := (R u128 (R u96 (R u94 Z1648 94) 96) 128)
  have u39 := (R u103 Z1977 103)
  have u53 := Z2719
  have u117 := Z2720
  have u57 := Z2912
  have u121 := Z2913
  have u59 := (R u58 (R u57 Z2914 57) 58)
  have u61 := (R u58 (R u57 Z2915 57) 58)
  have u49 := (R u58 (R u57 Z2916 57) 58)
  have u41 := (R u58 (R u57 Z2917 57) 58)
  have u25 := (R u58 (R u57 Z2918 57) 58)
  have u122 := (R u58 Z2946 58)
  have u62 := (R u60 (R u58 (R u57 Z2947 57) 58) 60)
  have u50 := (R u60 (R u58 (R u57 Z2948 57) 58) 60)
  have u42 := (R u60 (R u58 (R u57 Z2949 57) 58) 60)
  have u26 := (R u60 (R u58 (R u57 Z2950 57) 58) 60)
  have good : Claims4 f s21160 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),(R Z5837 u62 62),(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R u94 Z1119 94),(R Z6897 u46 46),(R u94 Z1119 94),(R u94 Z1119 94)⟩,⟨(R Z2292 u124 124),(R (R Z7518 u46 46) u92 92),(R Z2292 u124 124),(R Z2292 u124 124)⟩,Z3595⟩,⟨⟨(R u65 Z213 65),Z6210,(R u65 Z213 65),(R u65 Z213 65)⟩,⟨(R u15 Z1572 15),Z7055,(R u15 Z1572 15),(R u15 Z1572 15)⟩,(R u128 Z2497 128),(R Z4356 u91 91)⟩,⟨⟨(R (R Z545 u79 79) u91 91),(R Z6514 u92 92),(R (R Z545 u79 79) u91 91),(R (R Z545 u79 79) u91 91)⟩,⟨Z1937,(R Z7194 u80 80),Z1937,Z1937⟩,(R u117 Z2752 117),Z5171⟩,⟨⟨(R u65 Z851 65),Z6761,(R u65 Z851 65),(R u65 Z851 65)⟩,⟨(R u121 Z2115 121),Z7386,(R u121 Z2115 121),(R u121 Z2115 121)⟩,(R (R (R Z3234 u59 59) u61 61) u64 64),(R (R Z5469 u42 42) u91 91)⟩⟩,⟨⟨⟨(R u65 Z29 65),(R Z5982 u88 88),(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z1198,(R Z6917 u80 80),Z1198,Z1198⟩,⟨Z2344,(R (R Z7719 u46 46) u92 92),Z2344,Z2344⟩,Z3694⟩,⟨⟨Z310,Z6272,Z310,Z310⟩,⟨Z1755,(R Z7077 u80 80),Z1755,Z1755⟩,(R (R Z2635 u49 49) u59 59),(R Z4561 u42 42)⟩,⟨⟨Z599,(R Z6638 u46 46),Z599,Z599⟩,⟨Z1969,(R Z7242 u92 92),Z1969,Z1969⟩,(R u53 Z2817 53),(R Z5233 u62 62)⟩,⟨⟨Z917,(R (R Z6784 u80 80) u95 95),Z917,Z917⟩,⟨Z2177,(R Z7421 u80 80),Z2177,Z2177⟩,Z3341,(R Z5544 u42 42)⟩⟩,⟨⟨⟨(R u4 (R u1 Z90 1) 4),(R Z6044 u80 80),(R u4 (R u1 Z90 1) 4),(R u4 (R u1 Z90 1) 4)⟩,⟨Z1346,(R Z6943 u80 80),Z1346,Z1346⟩,⟨Z2404,Z7810,Z2404,Z2404⟩,Z3806⟩,⟨⟨(R u68 Z367 68),(R Z6318 u80 80),(R u68 Z367 68),(R u68 Z367 68)⟩,⟨Z1818,(R Z7125 u92 92),Z1818,Z1818⟩,Z2695,Z4660⟩,⟨⟨(R u14 Z663 14),Z6702,(R u14 Z663 14),(R u14 Z663 14)⟩,⟨(R u103 Z2013 103),Z7284,(R u103 Z2013 103),(R u103 Z2013 103)⟩,(R u128 Z2893 128),(R Z5339 u26 26)⟩,⟨⟨(R u4 Z980 4),(R Z6821 u88 88),(R u4 Z980 4),(R u4 Z980 4)⟩,⟨Z2220,(R (R Z7453 u80 80) u95 95),Z2220,Z2220⟩,Z3418,Z5686⟩⟩,⟨⟨⟨(R u68 Z167 68),Z6148,(R u68 Z167 68),(R u68 Z167 68)⟩,⟨(R u96 (R u94 Z1527 94) 96),(R Z7023 u46 46),(R u96 (R u94 Z1527 94) 96),(R u96 (R u94 Z1527 94) 96)⟩,Z2454,Z3885⟩,⟨⟨Z440,Z6378,Z440,Z440⟩,⟨(R u68 Z1859 68),(R Z7173 u80 80),(R u68 Z1859 68),(R u68 Z1859 68)⟩,(R u53 Z2735 53),(R Z4731 u62 62)⟩,⟨⟨(R u15 Z719 15),Z6735,(R u15 Z719 15),(R u15 Z719 15)⟩,⟨(R Z2052 u39 39),(R (R Z7334 u88 88) u95 95),(R Z2052 u39 39),(R Z2052 u39 39)⟩,(R (R u121 Z2945 121) u122 122),(R Z5414 u26 26)⟩,⟨⟨(R u117 Z1056 117),Z6869,(R u117 Z1056 117),(R u117 Z1056 117)⟩,⟨Z2239,(R Z7474 u80 80),Z2239,Z2239⟩,Z3531,(R (R Z5774 u42 42) u50 50)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z10 1),Z5843,(R u1 Z10 1),(R u1 Z10 1)⟩,⟨Z1129,(R Z6902 u80 80),Z1129,Z1129⟩,⟨(R (R (R Z2318 u41 41) u46 46) u61 61),(R Z7576 u88 88),(R (R (R Z2318 u41 41) u46 46) u61 61),(R (R (R Z2318 u41 41) u46 46) u61 61)⟩,Z3613⟩,⟨⟨Z225,Z6222,Z225,Z225⟩,⟨(R u65 Z1689 65),Z7061,(R u65 Z1689 65),(R u65 Z1689 65)⟩,(R u121 (R u117 Z2550 117) 121),(R Z4382 u42 42)⟩,⟨⟨(R u4 Z554 4),(R Z6570 u95 95),(R u4 Z554 4),(R u4 Z554 4)⟩,⟨Z1954,(R (R Z7198 u46 46) u80 80),Z1954,Z1954⟩,(R u117 Z2780 117),(R Z5182 u50 50)⟩,⟨⟨(R Z885 u26 26),(R Z6767 u88 88),(R Z885 u26 26),(R Z885 u26 26)⟩,⟨(R u121 Z2123 121),Z7395,(R u121 Z2123 121),(R u121 Z2123 121)⟩,(R u128 Z3243 128),(R Z5487 u91 91)⟩⟩,⟨⟨⟨(R u65 Z33 65),Z6006,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R Z1208 u32 32),(R Z6928 u46 46),(R Z1208 u32 32),(R Z1208 u32 32)⟩,⟨Z2375,(R (R Z7783 u46 46) u95 95),Z2375,Z2375⟩,Z3727⟩,⟨⟨Z334,(R Z6280 u46 46),Z334,Z334⟩,⟨Z1763,(R Z7084 u92 92),Z1763,Z1763⟩,Z2648,Z4592⟩,⟨⟨(R u15 Z615 15),Z6656,(R u15 Z615 15),(R u15 Z615 15)⟩,⟨Z1973,(R Z7260 u95 95),Z1973,Z1973⟩,(R u117 (R u103 Z2835 103) 117),(R (R Z5275 u42 42) u62 62)⟩,⟨⟨Z942,(R Z6788 u80 80),Z942,Z942⟩,⟨(R Z2186 u122 122),(R (R Z7427 u80 80) u88 88),(R Z2186 u122 122),(R Z2186 u122 122)⟩,Z3355,Z5559⟩⟩,⟨⟨⟨(R u68 (R u65 Z116 65) 68),Z6070,(R u68 (R u65 Z116 65) 68),(R u68 (R u65 Z116 65) 68)⟩,⟨(R (R Z1367 u25 25) u59 59),(R (R Z6973 u88 88) u95 95),(R (R Z1367 u25 25) u59 59),(R (R Z1367 u25 25) u59 59)⟩,⟨Z2413,(R Z7833 u46 46),Z2413,Z2413⟩,Z3829⟩,⟨⟨(R u1 Z389 1),(R Z6326 u80 80),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R u4 Z1828 4),(R (R Z7141 u46 46) u95 95),(R u4 Z1828 4),(R u4 Z1828 4)⟩,Z2704,(R Z4668 u62 62)⟩,⟨⟨(R u15 Z707 15),Z6718,(R u15 Z707 15),(R u15 Z707 15)⟩,⟨(R u103 Z2021 103),(R Z7294 u80 80),(R u103 Z2021 103),(R u103 Z2021 103)⟩,(R u128 Z2902 128),(R (R Z5378 u26 26) u42 42)⟩,⟨⟨(R u4 Z987 4),(R Z6826 u88 88),(R u4 Z987 4),(R u4 Z987 4)⟩,⟨Z2224,(R (R (R Z7457 u46 46) u80 80) u95 95),Z2224,Z2224⟩,Z3451,(R Z5703 u62 62)⟩⟩,⟨⟨⟨(R u68 Z171 68),Z6158,(R u68 Z171 68),(R u68 Z171 68)⟩,⟨(R u96 (R u94 Z1537 94) 96),Z7034,(R u96 (R u94 Z1537 94) 96),(R u96 (R u94 Z1537 94) 96)⟩,Z2472,Z4228⟩,⟨⟨(R Z487 u78 78),(R Z6434 u46 46),(R Z487 u78 78),(R Z487 u78 78)⟩,⟨(R u68 Z1864 68),(R Z7179 u95 95),(R u68 Z1864 68),(R u68 Z1864 68)⟩,(R u117 Z2739 117),(R Z5084 u26 26)⟩,⟨⟨(R u15 Z723 15),Z6740,(R u15 Z723 15),(R u15 Z723 15)⟩,⟨Z2056,(R Z7340 u88 88),Z2056,Z2056⟩,(R (R Z3050 u91 91) u124 124),(R Z5423 u91 91)⟩,⟨⟨(R u117 Z1064 117),(R Z6874 u46 46),(R u117 Z1064 117),(R u117 Z1064 117)⟩,⟨(R u60 Z2248 60),(R (R Z7479 u46 46) u80 80),(R u60 Z2248 60),(R u60 Z2248 60)⟩,Z3548,(R (R Z5788 u42 42) u62 62)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),(R Z5864 u62 62),(R u1 Z16 1),(R u1 Z16 1)⟩,⟨Z1167,(R Z6908 u95 95),Z1167,Z1167⟩,⟨Z2322,(R (R (R Z7639 u46 46) u88 88) u92 92),Z2322,Z2322⟩,Z3641⟩,⟨⟨Z258,Z6238,Z258,Z258⟩,⟨Z1706,Z7065,Z1706,Z1706⟩,Z2602,Z4408⟩,⟨⟨(R u4 Z561 4),(R Z6592 u95 95),(R u4 Z561 4),(R u4 Z561 4)⟩,⟨Z1961,(R Z7203 u88 88),Z1961,Z1961⟩,(R u117 Z2785 117),(R Z5192 u62 62)⟩,⟨⟨Z899,Z6773,Z899,Z899⟩,⟨Z2163,(R Z7403 u80 80),Z2163,Z2163⟩,(R u128 (R u96 Z3299 96) 128),(R (R Z5498 u50 50) u91 91)⟩⟩,⟨⟨⟨(R u4 (R u1 Z38 1) 4),Z6018,(R u4 (R u1 Z38 1) 4),(R u4 (R u1 Z38 1) 4)⟩,⟨(R u121 Z1279 121),(R (R Z6934 u80 80) u88 88),(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨Z2382,(R Z7788 u95 95),Z2382,Z2382⟩,Z3739⟩,⟨⟨(R u4 Z341 4),(R Z6294 u80 80),(R u4 Z341 4),(R u4 Z341 4)⟩,⟨(R Z1788 u39 39),(R Z7098 u95 95),(R Z1788 u39 39),(R Z1788 u39 39)⟩,Z2661,Z4604⟩,⟨⟨(R (R Z647 u78 78) u79 79),Z6666,(R (R Z647 u78 78) u79 79),(R (R Z647 u78 78) u79 79)⟩,⟨(R u103 Z2004 103),Z7266,(R u103 Z2004 103),(R u103 Z2004 103)⟩,(R u117 Z2845 117),(R Z5308 u62 62)⟩,⟨⟨Z966,(R Z6795 u92 92),Z966,Z966⟩,⟨Z2194,(R (R Z7431 u80 80) u88 88),Z2194,Z2194⟩,Z3375,Z5571⟩⟩,⟨⟨⟨(R u4 Z157 4),Z6106,(R u4 Z157 4),(R u4 Z157 4)⟩,⟨(R (R (R Z1470 u25 25) u30 30) u61 61),(R (R Z6983 u92 92) u95 95),(R (R (R Z1470 u25 25) u30 30) u61 61),(R (R (R Z1470 u25 25) u30 30) u61 61)⟩,⟨Z2428,(R Z7843 u46 46),Z2428,Z2428⟩,Z3866⟩,⟨⟨(R u65 Z421 65),(R (R Z6334 u46 46) u80 80),(R u65 Z421 65),(R u65 Z421 65)⟩,⟨(R u4 Z1836 4),(R Z7154 u46 46),(R u4 Z1836 4),(R u4 Z1836 4)⟩,Z2715,(R Z4678 u50 50)⟩,⟨⟨(R u15 Z711 15),Z6724,(R u15 Z711 15),(R u15 Z711 15)⟩,⟨(R u103 Z2025 103),(R Z7299 u80 80),(R u103 Z2025 103),(R u103 Z2025 103)⟩,(R u121 Z2937 121),(R (R Z5395 u26 26) u62 62)⟩,⟨⟨(R u68 Z1006 68),(R Z6836 u92 92),(R u68 Z1006 68),(R u68 Z1006 68)⟩,⟨Z2230,(R Z7462 u80 80),Z2230,Z2230⟩,Z3467,(R Z5760 u42 42)⟩⟩,⟨⟨⟨Z175,Z6172,Z175,Z175⟩,⟨Z1564,(R Z7044 u95 95),Z1564,Z1564⟩,Z2482,(R (R Z4274 u26 26) u42 42)⟩,⟨⟨(R Z492 u78 78),(R Z6462 u88 88),(R Z492 u78 78),(R Z492 u78 78)⟩,⟨(R u117 Z1905 117),(R Z7184 u46 46),(R u117 Z1905 117),(R u117 Z1905 117)⟩,(R u117 Z2743 117),(R (R Z5096 u50 50) u91 91)⟩,⟨⟨(R u15 (R u14 Z759 14) 15),Z6745,(R u15 (R u14 Z759 14) 15),(R u15 (R u14 Z759 14) 15)⟩,⟨(R u103 Z2060 103),(R Z7365 u95 95),(R u103 Z2060 103),(R u103 Z2060 103)⟩,(R u121 (R u117 Z3148 117) 121),(R (R Z5429 u62 62) u91 91)⟩,⟨⟨Z1070,Z6884,Z1070,Z1070⟩,⟨Z2270,(R (R Z7484 u46 46) u80 80),Z2270,Z2270⟩,Z3579,Z5801⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z5958,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R (R Z1179 u88 88) u95 95),Z6912,(R (R Z1179 u88 88) u95 95),(R (R Z1179 u88 88) u95 95)⟩,⟨Z2330,(R Z7675 u88 88),Z2330,Z2330⟩,Z3651⟩,⟨⟨(R Z279 u78 78),(R Z6260 u95 95),(R Z279 u78 78),(R Z279 u78 78)⟩,⟨Z1743,(R (R Z7071 u80 80) u92 92),Z1743,Z1743⟩,(R Z2610 u122 122),Z4488⟩,⟨⟨(R u68 Z574 68),(R Z6614 u46 46),(R u68 Z574 68),(R u68 Z574 68)⟩,⟨Z1965,(R (R Z7227 u88 88) u92 92),Z1965,Z1965⟩,Z2805,(R Z5215 u91 91)⟩,⟨⟨Z913,Z6777,Z913,Z913⟩,⟨Z2169,(R (R Z7411 u80 80) u88 88),Z2169,Z2169⟩,(R u128 (R u96 Z3310 96) 128),Z5525⟩⟩,⟨⟨⟨(R u68 (R u65 Z64 65) 68),Z6036,(R u68 (R u65 Z64 65) 68),(R u68 (R u65 Z64 65) 68)⟩,⟨(R u94 Z1320 94),(R Z6939 u80 80),(R u94 Z1320 94),(R u94 Z1320 94)⟩,⟨(R Z2398 u78 78),Z7798,(R Z2398 u78 78),(R Z2398 u78 78)⟩,Z3762⟩,⟨⟨(R u4 Z351 4),(R (R Z6306 u80 80) u92 92),(R u4 Z351 4),(R u4 Z351 4)⟩,⟨(R u103 Z1803 103),(R (R Z7114 u46 46) u88 88),(R u103 Z1803 103),(R u103 Z1803 103)⟩,(R u60 Z2671 60),Z4624⟩,⟨⟨(R Z651 u79 79),Z6682,(R Z651 u79 79),(R Z651 u79 79)⟩,⟨(R u103 Z2009 103),Z7278,(R u103 Z2009 103),(R u103 Z2009 103)⟩,Z2859,(R (R Z5323 u26 26) u91 91)⟩,⟨⟨Z970,Z6801,Z970,Z970⟩,⟨(R (R Z2212 u41 41) u59 59),(R (R Z7439 u80 80) u92 92),(R (R Z2212 u41 41) u59 59),(R (R Z2212 u41 41) u59 59)⟩,Z3412,Z5583⟩⟩,⟨⟨⟨(R u68 Z162 68),(R Z6134 u95 95),(R u68 Z162 68),(R u68 Z162 68)⟩,⟨(R u94 Z1478 94),(R Z7004 u95 95),(R u94 Z1478 94),(R u94 Z1478 94)⟩,Z2439,Z3881⟩,⟨⟨(R u65 Z428 65),(R Z6342 u80 80),(R u65 Z428 65),(R u65 Z428 65)⟩,⟨(R u68 Z1851 68),(R Z7163 u46 46),(R u68 Z1851 68),(R u68 Z1851 68)⟩,(R u53 Z2721 53),Z4708⟩,⟨⟨(R u15 Z715 15),Z6728,(R u15 Z715 15),(R u15 Z715 15)⟩,⟨(R u103 Z2029 103),(R (R Z7303 u46 46) u80 80),(R u103 Z2029 103),(R u103 Z2029 103)⟩,(R u121 Z2941 121),(R (R Z5407 u26 26) u50 50)⟩,⟨⟨(R u53 Z1027 53),(R (R Z6852 u46 46) u95 95),(R u53 Z1027 53),(R u53 Z1027 53)⟩,⟨Z2235,(R Z7466 u80 80),Z2235,Z2235⟩,Z3496,(R (R Z5768 u42 42) u50 50)⟩⟩,⟨⟨⟨(R u65 Z206 65),(R Z6186 u88 88),(R u65 Z206 65),(R u65 Z206 65)⟩,⟨Z1568,(R Z7049 u46 46),Z1568,Z1568⟩,(R u128 Z2488 128),(R Z4344 u91 91)⟩,⟨⟨Z523,(R Z6486 u88 88),Z523,Z523⟩,⟨(R u117 (R u103 Z1913 103) 117),(R Z7189 u80 80),(R u117 (R u103 Z1913 103) 117),(R u117 (R u103 Z1913 103) 117)⟩,(R u117 Z2748 117),(R (R Z5155 u42 42) u62 62)⟩,⟨⟨(R u65 Z840 65),Z6750,(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z2071,Z7374,Z2071,Z2071⟩,(R u128 (R u94 Z3200 94) 128),(R (R Z5452 u62 62) u91 91)⟩,⟨⟨(R Z1101 u30 30),(R Z6890 u92 92),(R Z1101 u30 30),(R Z1101 u30 30)⟩,⟨Z2281,(R (R Z7501 u88 88) u92 92),Z2281,Z2281⟩,Z3586,Z5822⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),(R Z5838 u50 50),(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R u94 Z1120 94),Z6898,(R u94 Z1120 94),(R u94 Z1120 94)⟩,⟨(R Z2293 u124 124),(R Z7520 u92 92),(R Z2293 u124 124),(R Z2293 u124 124)⟩,Z3596⟩,⟨⟨(R u65 Z214 65),Z6214,(R u65 Z214 65),(R u65 Z214 65)⟩,⟨(R u15 Z1573 15),(R Z7056 u88 88),(R u15 Z1573 15),(R u15 Z1573 15)⟩,(R Z2502 u80 80),(R (R Z4362 u62 62) u91 91)⟩,⟨⟨Z546,(R (R Z6518 u46 46) u92 92),Z546,Z546⟩,⟨(R Z1948 u46 46),(R Z7195 u80 80),(R Z1948 u46 46),(R Z1948 u46 46)⟩,(R u53 Z2756 53),(R Z5176 u62 62)⟩,⟨⟨(R u65 Z854 65),Z6762,(R u65 Z854 65),(R u65 Z854 65)⟩,⟨(R u121 Z2117 121),(R Z7388 u46 46),(R u121 Z2117 121),(R u121 Z2117 121)⟩,(R (R Z3235 u61 61) u64 64),(R Z5477 u91 91)⟩⟩,⟨⟨⟨(R u65 Z30 65),(R Z5986 u92 92),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R Z1203 u32 32),Z6919,(R Z1203 u32 32),(R Z1203 u32 32)⟩,⟨Z2345,(R (R Z7723 u46 46) u92 92),Z2345,Z2345⟩,Z3696⟩,⟨⟨(R u103 Z317 103),Z6274,(R u103 Z317 103),(R u103 Z317 103)⟩,⟨Z1760,(R (R Z7078 u46 46) u80 80),Z1760,Z1760⟩,Z2644,(R Z4563 u42 42)⟩,⟨⟨(R u15 (R u14 Z602 14) 15),Z6642,(R u15 (R u14 Z602 14) 15),(R u15 (R u14 Z602 14) 15)⟩,⟨Z1970,(R (R Z7244 u46 46) u92 92),Z1970,Z1970⟩,(R u53 Z2819 53),Z5234⟩,⟨⟨Z935,(R Z6785 u80 80),Z935,Z935⟩,⟨Z2180,(R (R (R Z7423 u80 80) u88 88) u92 92),Z2180,Z2180⟩,Z3351,(R Z5547 u42 42)⟩⟩,⟨⟨⟨(R u4 (R u1 Z91 1) 4),Z6050,(R u4 (R u1 Z91 1) 4),(R u4 (R u1 Z91 1) 4)⟩,⟨Z1347,(R Z6944 u80 80),Z1347,Z1347⟩,⟨(R u15 Z2405 15),(R Z7819 u46 46),(R u15 Z2405 15),(R u15 Z2405 15)⟩,Z3809⟩,⟨⟨(R u68 Z373 68),(R Z6320 u80 80),(R u68 Z373 68),(R u68 Z373 68)⟩,⟨(R u4 Z1822 4),(R Z7137 u95 95),(R u4 Z1822 4),(R u4 Z1822 4)⟩,Z2696,(R Z4665 u62 62)⟩,⟨⟨(R (R (R u14 Z676 14) u30 30) u46 46),Z6714,(R (R (R u14 Z676 14) u30 30) u46 46),(R (R (R u14 Z676 14) u30 30) u46 46)⟩,⟨(R u103 Z2014 103),Z7285,(R u103 Z2014 103),(R u103 Z2014 103)⟩,(R u128 Z2896 128),(R Z5356 u26 26)⟩,⟨⟨(R u4 Z982 4),(R Z6823 u88 88),(R u4 Z982 4),(R u4 Z982 4)⟩,⟨Z2221,(R (R Z7454 u80 80) u95 95),Z2221,Z2221⟩,Z3422,(R Z5691 u62 62)⟩⟩,⟨⟨⟨(R u68 Z168 68),Z6150,(R u68 Z168 68),(R u68 Z168 68)⟩,⟨(R u96 (R u94 Z1528 94) 96),(R Z7027 u46 46),(R u96 (R u94 Z1528 94) 96),(R u96 (R u94 Z1528 94) 96)⟩,Z2459,Z3886⟩,⟨⟨(R (R Z464 u26 26) u42 42),(R Z6386 u46 46),(R (R Z464 u26 26) u42 42),(R (R Z464 u26 26) u42 42)⟩,⟨(R u68 Z1860 68),Z7175,(R u68 Z1860 68),(R u68 Z1860 68)⟩,(R (R u53 (R Z2736 u49 49) 53) u61 61),(R Z5058 u91 91)⟩,⟨⟨(R u15 Z720 15),(R Z6736 u88 88),(R u15 Z720 15),(R u15 Z720 15)⟩,⟨(R Z2053 u39 39),(R Z7337 u88 88),(R Z2053 u39 39),(R Z2053 u39 39)⟩,(R u121 Z3036 121),(R (R Z5417 u26 26) u62 62)⟩,⟨⟨(R u117 Z1058 117),(R Z6870 u46 46),(R u117 Z1058 117),(R u117 Z1058 117)⟩,⟨Z2240,(R (R Z7475 u46 46) u80 80),Z2240,Z2240⟩,Z3545,(R (R Z5775 u42 42) u50 50)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),(R Z5848 u62 62),(R u1 Z11 1),(R u1 Z11 1)⟩,⟨Z1134,Z6904,Z1134,Z1134⟩,⟨(R (R Z2319 u46 46) u61 61),(R Z7582 u92 92),(R (R Z2319 u46 46) u61 61),(R (R Z2319 u46 46) u61 61)⟩,Z3620⟩,⟨⟨Z228,Z6226,Z228,Z228⟩,⟨(R u65 Z1692 65),Z7062,(R u65 Z1692 65),(R u65 Z1692 65)⟩,(R u121 (R u117 Z2551 117) 121),Z4395⟩,⟨⟨(R u4 Z555 4),(R Z6574 u95 95),(R u4 Z555 4),(R u4 Z555 4)⟩,⟨Z1955,(R Z7199 u80 80),Z1955,Z1955⟩,(R u117 Z2782 117),(R Z5185 u62 62)⟩,⟨⟨(R (R Z888 u26 26) u50 50),(R Z6768 u92 92),(R (R Z888 u26 26) u50 50),(R (R Z888 u26 26) u50 50)⟩,⟨(R u121 Z2125 121),(R (R Z7399 u80 80) u88 88),(R u121 Z2125 121),(R u121 Z2125 121)⟩,(R u128 Z3245 128),(R Z5490 u91 91)⟩⟩,⟨⟨⟨(R u65 Z34 65),Z6010,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R u121 Z1268 121),Z6929,(R u121 Z1268 121),(R u121 Z1268 121)⟩,⟨Z2376,(R Z7784 u95 95),Z2376,Z2376⟩,Z3729⟩,⟨⟨(R u4 Z335 4),Z6282,(R u4 Z335 4),(R u4 Z335 4)⟩,⟨Z1764,Z7087,Z1764,Z1764⟩,Z2649,Z4593⟩,⟨⟨Z644,(R Z6658 u46 46),Z644,Z644⟩,⟨Z1974,(R (R Z7261 u46 46) u95 95),Z1974,Z1974⟩,(R u117 Z2836 117),(R Z5296 u62 62)⟩,⟨⟨Z944,(R (R Z6789 u46 46) u80 80),Z944,Z944⟩,⟨(R Z2187 u122 122),(R (R Z7428 u80 80) u88 88),(R Z2187 u122 122),(R Z2187 u122 122)⟩,Z3357,(R Z5564 u62 62)⟩⟩,⟨⟨⟨(R u68 (R u65 Z117 65) 68),(R Z6086 u46 46),(R u68 (R u65 Z117 65) 68),(R u68 (R u65 Z117 65) 68)⟩,⟨(R (R Z1415 u26 26) u32 32),(R Z6975 u88 88),(R (R Z1415 u26 26) u32 32),(R (R Z1415 u26 26) u32 32)⟩,⟨(R u15 Z2414 15),Z7835,(R u15 Z2414 15),(R u15 Z2414 15)⟩,Z3830⟩,⟨⟨(R u1 Z398 1),(R Z6328 u80 80),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R u4 Z1831 4),(R Z7142 u95 95),(R u4 Z1831 4),(R u4 Z1831 4)⟩,Z2705,Z4671⟩,⟨⟨(R u15 Z708 15),(R Z6719 u88 88),(R u15 Z708 15),(R u15 Z708 15)⟩,⟨(R u103 Z2022 103),(R (R Z7295 u80 80) u88 88),(R u103 Z2022 103),(R u103 Z2022 103)⟩,(R Z2908 u88 88),(R (R (R Z5380 u26 26) u42 42) u62 62)⟩,⟨⟨(R u4 Z989 4),(R Z6827 u88 88),(R u4 Z989 4),(R u4 Z989 4)⟩,⟨Z2225,(R (R Z7458 u80 80) u95 95),Z2225,Z2225⟩,Z3456,(R Z5707 u62 62)⟩⟩,⟨⟨⟨(R u68 Z172 68),Z6160,(R u68 Z172 68),(R u68 Z172 68)⟩,⟨(R u96 (R u94 Z1539 94) 96),Z7037,(R u96 (R u94 Z1539 94) 96),(R u96 (R u94 Z1539 94) 96)⟩,(R (R Z2477 u46 46) u64 64),(R Z4232 u50 50)⟩,⟨⟨(R Z488 u78 78),Z6442,(R Z488 u78 78),(R Z488 u78 78)⟩,⟨(R u53 Z1879 53),Z7181,(R u53 Z1879 53),(R u53 Z1879 53)⟩,(R u117 Z2740 117),(R Z5087 u26 26)⟩,⟨⟨(R u15 Z724 15),Z6742,(R u15 Z724 15),(R u15 Z724 15)⟩,⟨(R u103 Z2057 103),(R (R Z7344 u92 92) u95 95),(R u103 Z2057 103),(R u103 Z2057 103)⟩,(R u60 Z3072 60),(R Z5424 u91 91)⟩,⟨⟨(R u117 Z1065 117),Z6875,(R u117 Z1065 117),(R u117 Z1065 117)⟩,⟨(R u60 Z2259 60),(R Z7480 u80 80),(R u60 Z2259 60),(R u60 Z2259 60)⟩,Z3550,Z5789⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z5865,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R (R Z1176 u88 88) u95 95),Z6909,(R (R Z1176 u88 88) u95 95),(R (R Z1176 u88 88) u95 95)⟩,⟨Z2323,(R (R Z7641 u88 88) u92 92),Z2323,Z2323⟩,Z3642⟩,⟨⟨Z270,(R Z6246 u88 88),Z270,Z270⟩,⟨Z1712,Z7066,Z1712,Z1712⟩,(R Z2607 u122 122),(R Z4414 u62 62)⟩,⟨⟨(R u4 Z563 4),Z6602,(R u4 Z563 4),(R u4 Z563 4)⟩,⟨Z1962,Z7219,Z1962,Z1962⟩,(R u117 Z2786 117),(R Z5207 u26 26)⟩,⟨⟨Z901,Z6774,Z901,Z901⟩,⟨Z2164,(R Z7404 u80 80),Z2164,Z2164⟩,(R u128 (R u96 Z3300 96) 128),(R (R Z5504 u62 62) u91 91)⟩⟩,⟨⟨⟨(R u4 (R u1 Z39 1) 4),Z6022,(R u4 (R u1 Z39 1) 4),(R u4 (R u1 Z39 1) 4)⟩,⟨(R u121 Z1280 121),(R (R Z6935 u80 80) u92 92),(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨Z2385,(R Z7789 u95 95),Z2385,Z2385⟩,Z3741⟩,⟨⟨(R u4 Z345 4),(R Z6298 u80 80),(R u4 Z345 4),(R u4 Z345 4)⟩,⟨Z1789,(R (R Z7109 u88 88) u95 95),Z1789,Z1789⟩,Z2662,(R Z4614 u62 62)⟩,⟨⟨(R (R Z648 u78 78) u79 79),(R Z6674 u46 46),(R (R Z648 u78 78) u79 79),(R (R Z648 u78 78) u79 79)⟩,⟨(R u103 Z2005 103),Z7269,(R u103 Z2005 103),(R u103 Z2005 103)⟩,(R u117 (R u103 Z2846 103) 117),Z5309⟩,⟨⟨(R Z967 u91 91),(R Z6797 u95 95),(R Z967 u91 91),(R Z967 u91 91)⟩,⟨Z2196,(R (R Z7432 u80 80) u88 88),Z2196,Z2196⟩,Z3380,(R Z5576 u50 50)⟩⟩,⟨⟨⟨(R u4 Z158 4),(R Z6110 u80 80),(R u4 Z158 4),(R u4 Z158 4)⟩,⟨(R (R Z1471 u30 30) u61 61),(R Z6985 u92 92),(R (R Z1471 u30 30) u61 61),(R (R Z1471 u30 30) u61 61)⟩,⟨(R u103 Z2429 103),(R Z7844 u46 46),(R u103 Z2429 103),(R u103 Z2429 103)⟩,Z3868⟩,⟨⟨(R u65 Z422 65),(R (R Z6336 u46 46) u80 80),(R u65 Z422 65),(R u65 Z422 65)⟩,⟨(R u4 Z1837 4),(R Z7159 u46 46),(R u4 Z1837 4),(R u4 Z1837 4)⟩,(R Z2716 u124 124),(R Z4680 u50 50)⟩,⟨⟨(R u15 Z712 15),Z6725,(R u15 Z712 15),(R u15 Z712 15)⟩,⟨(R u103 Z2026 103),(R Z7300 u80 80),(R u103 Z2026 103),(R u103 Z2026 103)⟩,(R u121 Z2938 121),(R Z5399 u26 26)⟩,⟨⟨(R u68 Z1012 68),(R Z6848 u95 95),(R u68 Z1012 68),(R u68 Z1012 68)⟩,⟨Z2232,(R Z7463 u80 80),Z2232,Z2232⟩,Z3488,(R Z5761 u42 42)⟩⟩,⟨⟨⟨(R u1 Z176 1),(R Z6174 u80 80),(R u1 Z176 1),(R u1 Z176 1)⟩,⟨(R u15 Z1565 15),Z7046,(R u15 Z1565 15),(R u15 Z1565 15)⟩,(R u128 Z2483 128),(R (R Z4306 u26 26) u62 62)⟩,⟨⟨Z493,(R Z6470 u88 88),Z493,Z493⟩,⟨(R u117 Z1907 117),Z7185,(R u117 Z1907 117),(R u117 Z1907 117)⟩,(R u117 Z2744 117),(R (R Z5100 u62 62) u91 91)⟩,⟨⟨(R u15 (R u14 Z760 14) 15),Z6746,(R u15 (R u14 Z760 14) 15),(R u15 (R u14 Z760 14) 15)⟩,⟨(R u103 Z2062 103),(R (R Z7366 u46 46) u95 95),(R u103 Z2062 103),(R u103 Z2062 103)⟩,(R u121 (R u117 Z3149 117) 121),(R Z5430 u91 91)⟩,⟨⟨Z1076,(R Z6886 u80 80),Z1076,Z1076⟩,⟨Z2272,(R Z7486 u80 80),Z2272,Z2272⟩,Z3581,(R Z5812 u62 62)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z5962,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R (R Z1180 u88 88) u95 95),(R Z6913 u46 46),(R (R Z1180 u88 88) u95 95),(R (R Z1180 u88 88) u95 95)⟩,⟨Z2334,(R (R Z7678 u46 46) u88 88),Z2334,Z2334⟩,Z3675⟩,⟨⟨(R Z280 u78 78),Z6262,(R Z280 u78 78),(R Z280 u78 78)⟩,⟨Z1744,(R (R Z7073 u80 80) u95 95),Z1744,Z1744⟩,(R Z2611 u122 122),(R Z4490 u50 50)⟩,⟨⟨(R u68 Z581 68),Z6618,(R u68 Z581 68),(R u68 Z581 68)⟩,⟨Z1966,(R (R Z7229 u88 88) u95 95),Z1966,Z1966⟩,Z2806,(R Z5221 u91 91)⟩,⟨⟨Z914,(R Z6780 u80 80),Z914,Z914⟩,⟨Z2171,(R (R Z7412 u80 80) u92 92),Z2171,Z2171⟩,(R u128 (R Z3311 u124 124) 128),(R Z5530 u62 62)⟩⟩,⟨⟨⟨(R u68 (R u65 Z65 65) 68),Z6038,(R u68 (R u65 Z65 65) 68),(R u68 (R u65 Z65 65) 68)⟩,⟨Z1322,(R Z6940 u80 80),Z1322,Z1322⟩,⟨(R Z2399 u78 78),Z7801,(R Z2399 u78 78),(R Z2399 u78 78)⟩,Z3763⟩,⟨⟨(R u4 Z352 4),(R (R Z6308 u80 80) u92 92),(R u4 Z352 4),(R u4 Z352 4)⟩,⟨Z1805,(R Z7116 u88 88),Z1805,Z1805⟩,(R u60 Z2683 60),(R Z4626 u50 50)⟩,⟨⟨(R u14 Z653 14),(R Z6690 u46 46),(R u14 Z653 14),(R u14 Z653 14)⟩,⟨(R u103 Z2010 103),(R Z7279 u46 46),(R u103 Z2010 103),(R u103 Z2010 103)⟩,Z2878,(R (R (R Z5325 u26 26) u62 62) u91 91)⟩,⟨⟨(R u4 Z973 4),(R Z6802 u46 46),(R u4 Z973 4),(R u4 Z973 4)⟩,⟨(R Z2214 u59 59),(R (R (R Z7440 u46 46) u80 80) u92 92),(R Z2214 u59 59),(R Z2214 u59 59)⟩,Z3413,(R Z5586 u62 62)⟩⟩,⟨⟨⟨(R u68 Z163 68),Z6138,(R u68 Z163 68),(R u68 Z163 68)⟩,⟨(R u94 Z1479 94),(R (R Z7005 u46 46) u95 95),(R u94 Z1479 94),(R u94 Z1479 94)⟩,(R u103 Z2441 103),Z3882⟩,⟨⟨(R u65 Z430 65),(R Z6354 u88 88),(R u65 Z430 65),(R u65 Z430 65)⟩,⟨(R u68 Z1853 68),Z7164,(R u68 Z1853 68),(R u68 Z1853 68)⟩,(R u53 Z2725 53),(R Z4716 u62 62)⟩,⟨⟨(R u15 Z716 15),Z6729,(R u15 Z716 15),(R u15 Z716 15)⟩,⟨Z2030,(R Z7304 u80 80),Z2030,Z2030⟩,(R u121 Z2942 121),(R (R Z5410 u26 26) u62 62)⟩,⟨⟨(R u53 Z1032 53),(R Z6853 u95 95),(R u53 Z1032 53),(R u53 Z1032 53)⟩,⟨Z2236,(R Z7468 u80 80),Z2236,Z2236⟩,Z3498,(R Z5770 u42 42)⟩⟩,⟨⟨⟨(R u65 Z207 65),(R Z6190 u92 92),(R u65 Z207 65),(R u65 Z207 65)⟩,⟨(R u15 Z1569 15),Z7050,(R u15 Z1569 15),(R u15 Z1569 15)⟩,Z2491,(R (R Z4346 u50 50) u91 91)⟩,⟨⟨(R (R Z540 u79 79) u91 91),(R Z6502 u92 92),(R (R Z540 u79 79) u91 91),(R (R Z540 u79 79) u91 91)⟩,⟨(R u117 Z1914 117),(R (R Z7190 u80 80) u88 88),(R u117 Z1914 117),(R u117 Z1914 117)⟩,(R u117 Z2749 117),(R Z5156 u42 42)⟩,⟨⟨(R u65 Z843 65),Z6751,(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z2072,Z7383,Z2072,Z2072⟩,Z3211,(R Z5453 u91 91)⟩,⟨⟨(R u94 Z1107 94),(R Z6892 u95 95),(R u94 Z1107 94),(R u94 Z1107 94)⟩,⟨(R Z2289 u124 124),(R (R Z7508 u46 46) u88 88),(R Z2289 u124 124),(R Z2289 u124 124)⟩,Z3589,(R Z5827 u50 50)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),(R Z5839 u50 50),(R u1 Z7 1),(R u1 Z7 1)⟩,⟨(R u94 Z1122 94),Z6899,(R u94 Z1122 94),(R u94 Z1122 94)⟩,⟨(R Z2294 u124 124),(R Z7562 u46 46),(R Z2294 u124 124),(R Z2294 u124 124)⟩,Z3606⟩,⟨⟨(R u65 Z218 65),(R Z6218 u46 46),(R u65 Z218 65),(R u65 Z218 65)⟩,⟨(R Z1575 u32 32),(R Z7057 u92 92),(R Z1575 u32 32),(R Z1575 u32 32)⟩,(R u121 (R u117 Z2538 117) 121),(R Z4367 u91 91)⟩,⟨⟨(R u4 Z548 4),(R Z6522 u92 92),(R u4 Z548 4),(R u4 Z548 4)⟩,⟨(R Z1949 u46 46),(R Z7196 u80 80),(R Z1949 u46 46),(R Z1949 u46 46)⟩,(R u53 Z2757 53),Z5177⟩,⟨⟨Z859,(R Z6764 u80 80),Z859,Z859⟩,⟨(R u121 Z2119 121),(R Z7392 u46 46),(R u121 Z2119 121),(R u121 Z2119 121)⟩,(R (R Z3237 u59 59) u61 61),(R Z5484 u91 91)⟩⟩,⟨⟨⟨(R u65 Z31 65),(R Z5994 u95 95),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R Z1204 u32 32),(R Z6923 u95 95),(R Z1204 u32 32),(R Z1204 u32 32)⟩,⟨Z2346,(R (R Z7728 u46 46) u92 92),Z2346,Z2346⟩,Z3718⟩,⟨⟨(R u103 Z323 103),Z6276,(R u103 Z323 103),(R u103 Z323 103)⟩,⟨Z1761,(R Z7079 u80 80),Z1761,Z1761⟩,Z2646,(R Z4564 u42 42)⟩,⟨⟨(R u15 (R u14 Z603 14) 15),Z6646,(R u15 (R u14 Z603 14) 15),(R u15 (R u14 Z603 14) 15)⟩,⟨Z1971,(R Z7245 u92 92),Z1971,Z1971⟩,(R u53 Z2821 53),(R Z5268 u42 42)⟩,⟨⟨Z938,(R Z6786 u80 80),Z938,Z938⟩,⟨(R Z2183 u122 122),(R (R (R Z7425 u80 80) u88 88) u95 95),(R Z2183 u122 122),(R Z2183 u122 122)⟩,Z3352,(R Z5550 u42 42)⟩⟩,⟨⟨⟨(R u4 (R u1 Z92 1) 4),(R Z6054 u88 88),(R u4 (R u1 Z92 1) 4),(R u4 (R u1 Z92 1) 4)⟩,⟨Z1349,Z6952,Z1349,Z1349⟩,⟨(R u15 Z2408 15),Z7821,(R u15 Z2408 15),(R u15 Z2408 15)⟩,Z3823⟩,⟨⟨(R (R Z384 u80 80) u88 88),(R Z6322 u80 80),(R (R Z384 u80 80) u88 88),(R (R Z384 u80 80) u88 88)⟩,⟨(R u4 Z1825 4),(R Z7139 u95 95),(R u4 Z1825 4),(R u4 Z1825 4)⟩,Z2698,(R Z4666 u62 62)⟩,⟨⟨(R (R (R u14 Z677 14) u30 30) u46 46),(R Z6716 u80 80),(R (R (R u14 Z677 14) u30 30) u46 46),(R (R (R u14 Z677 14) u30 30) u46 46)⟩,⟨(R u103 Z2016 103),(R Z7287 u46 46),(R u103 Z2016 103),(R u103 Z2016 103)⟩,Z2897,(R (R Z5373 u26 26) u42 42)⟩,⟨⟨(R u4 Z984 4),(R Z6824 u88 88),(R u4 Z984 4),(R u4 Z984 4)⟩,⟨Z2222,(R (R Z7455 u80 80) u95 95),Z2222,Z2222⟩,Z3427,Z5692⟩⟩,⟨⟨⟨(R u68 Z169 68),(R Z6154 u46 46),(R u68 Z169 68),(R u68 Z169 68)⟩,⟨(R u96 (R u94 Z1530 94) 96),Z7028,(R u96 (R u94 Z1530 94) 96),(R u96 (R u94 Z1530 94) 96)⟩,Z2461,Z4164⟩,⟨⟨Z476,(R Z6414 u95 95),Z476,Z476⟩,⟨(R u68 Z1862 68),(R Z7176 u88 88),(R u68 Z1862 68),(R u68 Z1862 68)⟩,(R u117 Z2737 117),(R (R Z5078 u26 26) u42 42)⟩,⟨⟨(R u15 Z721 15),(R Z6737 u92 92),(R u15 Z721 15),(R u15 Z721 15)⟩,⟨(R Z2054 u39 39),(R Z7338 u88 88),(R Z2054 u39 39),(R Z2054 u39 39)⟩,(R u121 Z3037 121),(R Z5419 u91 91)⟩,⟨⟨(R u117 Z1059 117),Z6871,(R u117 Z1059 117),(R u117 Z1059 117)⟩,⟨Z2241,(R Z7476 u80 80),Z2241,Z2241⟩,Z3546,(R (R Z5784 u42 42) u62 62)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),(R Z5852 u62 62),(R u1 Z13 1),(R u1 Z13 1)⟩,⟨Z1135,(R Z6905 u88 88),Z1135,Z1135⟩,⟨(R (R (R Z2320 u41 41) u46 46) u61 61),(R Z7586 u92 92),(R (R (R Z2320 u41 41) u46 46) u61 61),(R (R (R Z2320 u41 41) u46 46) u61 61)⟩,Z3633⟩,⟨⟨(R u14 Z248 14),(R Z6234 u80 80),(R u14 Z248 14),(R u14 Z248 14)⟩,⟨(R u65 Z1694 65),Z7063,(R u65 Z1694 65),(R u65 Z1694 65)⟩,Z2598,Z4396⟩,⟨⟨(R u4 Z557 4),(R (R Z6588 u46 46) u95 95),(R u4 Z557 4),(R u4 Z557 4)⟩,⟨Z1957,(R Z7200 u80 80),Z1957,Z1957⟩,(R u117 Z2783 117),(R Z5188 u62 62)⟩,⟨⟨Z894,(R Z6770 u95 95),Z894,Z894⟩,⟨(R u121 Z2126 121),(R (R Z7400 u80 80) u92 92),(R u121 Z2126 121),(R u121 Z2126 121)⟩,(R Z3263 u95 95),(R (R Z5492 u62 62) u91 91)⟩⟩,⟨⟨⟨(R u4 (R u1 Z36 1) 4),(R Z6014 u46 46),(R u4 (R u1 Z36 1) 4),(R u4 (R u1 Z36 1) 4)⟩,⟨(R u121 Z1270 121),(R Z6932 u80 80),(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨Z2379,(R Z7785 u95 95),Z2379,Z2379⟩,Z3733⟩,⟨⟨(R u4 Z339 4),Z6284,(R u4 Z339 4),(R u4 Z339 4)⟩,⟨Z1765,Z7089,Z1765,Z1765⟩,Z2659,Z4596⟩,⟨⟨Z645,(R Z6660 u46 46),Z645,Z645⟩,⟨Z1975,(R Z7262 u95 95),Z1975,Z1975⟩,(R u117 Z2843 117),Z5297⟩,⟨⟨Z956,(R Z6790 u80 80),Z956,Z956⟩,⟨(R Z2188 u122 122),(R (R Z7429 u80 80) u88 88),(R Z2188 u122 122),(R Z2188 u122 122)⟩,Z3359,Z5565⟩⟩,⟨⟨⟨(R u68 (R u65 Z118 65) 68),(R Z6088 u46 46),(R u68 (R u65 Z118 65) 68),(R u68 (R u65 Z118 65) 68)⟩,⟨Z1447,(R Z6976 u88 88),Z1447,Z1447⟩,⟨(R u15 Z2417 15),(R Z7837 u46 46),(R u15 Z2417 15),(R u15 Z2417 15)⟩,Z3854⟩,⟨⟨(R u65 Z415 65),(R Z6330 u80 80),(R u65 Z415 65),(R u65 Z415 65)⟩,⟨(R u4 Z1833 4),(R Z7143 u95 95),(R u4 Z1833 4),(R u4 Z1833 4)⟩,(R Z2713 u124 124),Z4672⟩,⟨⟨(R u15 Z709 15),(R Z6720 u92 92),(R u15 Z709 15),(R u15 Z709 15)⟩,⟨(R u103 Z2023 103),(R (R Z7296 u80 80) u92 92),(R u103 Z2023 103),(R u103 Z2023 103)⟩,(R u121 Z2935 121),(R (R Z5388 u26 26) u62 62)⟩,⟨⟨(R u4 Z990 4),(R (R Z6830 u92 92) u95 95),(R u4 Z990 4),(R u4 Z990 4)⟩,⟨Z2226,(R (R Z7459 u80 80) u95 95),Z2226,Z2226⟩,Z3462,(R Z5757 u42 42)⟩⟩,⟨⟨⟨(R u68 Z173 68),Z6162,(R u68 Z173 68),(R u68 Z173 68)⟩,⟨(R u96 (R u94 Z1541 94) 96),(R Z7038 u80 80),(R u96 (R u94 Z1541 94) 96),(R u96 (R u94 Z1541 94) 96)⟩,(R (R Z2478 u46 46) u64 64),Z4240⟩,⟨⟨Z490,(R (R Z6450 u88 88) u92 92),Z490,Z490⟩,⟨(R u117 (R u103 Z1900 103) 117),Z7182,(R u117 (R u103 Z1900 103) 117),(R u117 (R u103 Z1900 103) 117)⟩,(R u117 Z2741 117),(R Z5088 u91 91)⟩,⟨⟨(R u15 Z725 15),Z6743,(R u15 Z725 15),(R u15 Z725 15)⟩,⟨(R u103 Z2058 103),(R (R Z7349 u46 46) u92 92),(R u103 Z2058 103),(R u103 Z2058 103)⟩,(R u121 (R u117 Z3136 117) 121),(R (R Z5425 u50 50) u91 91)⟩,⟨⟨(R u117 Z1067 117),(R Z6878 u46 46),(R u117 Z1067 117),(R u117 Z1067 117)⟩,⟨(R Z2264 u42 42),(R Z7481 u80 80),(R Z2264 u42 42),(R Z2264 u42 42)⟩,Z3551,(R Z5794 u62 62)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R Z5868 u62 62),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R (R Z1177 u88 88) u95 95),Z6910,(R (R Z1177 u88 88) u95 95),(R (R Z1177 u88 88) u95 95)⟩,⟨Z2325,(R (R Z7657 u88 88) u95 95),Z2325,Z2325⟩,Z3644⟩,⟨⟨(R Z275 u78 78),(R Z6250 u92 92),(R Z275 u78 78),(R Z275 u78 78)⟩,⟨(R Z1734 u42 42),(R Z7069 u80 80),(R Z1734 u42 42),(R Z1734 u42 42)⟩,(R Z2608 u122 122),(R Z4475 u42 42)⟩,⟨⟨(R u4 Z564 4),Z6606,(R u4 Z564 4),(R u4 Z564 4)⟩,⟨Z1963,Z7220,Z1963,Z1963⟩,(R u117 Z2787 117),(R Z5208 u91 91)⟩,⟨⟨Z908,(R Z6775 u46 46),Z908,Z908⟩,⟨Z2166,(R Z7405 u80 80),Z2166,Z2166⟩,(R u128 (R u96 Z3305 96) 128),(R Z5505 u91 91)⟩⟩,⟨⟨⟨(R u68 (R u65 Z62 65) 68),Z6030,(R u68 (R u65 Z62 65) 68),(R u68 (R u65 Z62 65) 68)⟩,⟨(R Z1282 u91 91),(R (R Z6937 u80 80) u95 95),(R Z1282 u91 91),(R Z1282 u91 91)⟩,⟨Z2391,(R (R Z7791 u46 46) u95 95),Z2391,Z2391⟩,Z3756⟩,⟨⟨(R u4 Z346 4),(R (R Z6302 u80 80) u88 88),(R u4 Z346 4),(R u4 Z346 4)⟩,⟨(R u103 Z1796 103),(R Z7110 u88 88),(R u103 Z1796 103),(R u103 Z1796 103)⟩,Z2665,(R Z4616 u62 62)⟩,⟨⟨(R (R Z649 u78 78) u79 79),Z6678,(R (R Z649 u78 78) u79 79),(R (R Z649 u78 78) u79 79)⟩,⟨(R u103 Z2007 103),Z7272,(R u103 Z2007 103),(R u103 Z2007 103)⟩,(R u117 Z2847 117),(R Z5312 u62 62)⟩,⟨⟨(R Z968 u91 91),Z6798,(R Z968 u91 91),(R Z968 u91 91)⟩,⟨Z2198,(R (R (R Z7435 u80 80) u92 92) u95 95),Z2198,Z2198⟩,Z3382,Z5577⟩⟩,⟨⟨⟨(R u68 Z160 68),(R Z6122 u88 88),(R u68 Z160 68),(R u68 Z160 68)⟩,⟨(R (R (R Z1472 u25 25) u30 30) u61 61),(R Z6989 u92 92),(R (R (R Z1472 u25 25) u30 30) u61 61),(R (R (R Z1472 u25 25) u30 30) u61 61)⟩,(R u103 Z2432 103),Z3875⟩,⟨⟨(R u65 Z424 65),(R Z6338 u80 80),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R u4 Z1838 4),Z7160,(R u4 Z1838 4),(R u4 Z1838 4)⟩,(R Z2717 u124 124),(R (R Z4686 u50 50) u62 62)⟩,⟨⟨(R u15 Z713 15),Z6726,(R u15 Z713 15),(R u15 Z713 15)⟩,⟨(R u103 Z2027 103),(R Z7301 u80 80),(R u103 Z2027 103),(R u103 Z2027 103)⟩,(R u121 Z2939 121),(R (R Z5401 u26 26) u62 62)⟩,⟨⟨(R (R Z1018 u88 88) u92 92),(R Z6850 u95 95),(R (R Z1018 u88 88) u92 92),(R (R Z1018 u88 88) u92 92)⟩,⟨Z2233,(R (R Z7464 u46 46) u80 80),Z2233,Z2233⟩,Z3489,(R (R Z5766 u42 42) u62 62)⟩⟩,⟨⟨⟨(R u1 Z180 1),(R Z6176 u80 80),(R u1 Z180 1),(R u1 Z180 1)⟩,⟨Z1566,Z7047,Z1566,Z1566⟩,Z2485,(R Z4310 u26 26)⟩,⟨⟨(R u15 Z512 15),(R (R Z6478 u46 46) u88 88),(R u15 Z512 15),(R u15 Z512 15)⟩,⟨(R u117 (R u103 Z1909 103) 117),Z7186,(R u117 (R u103 Z1909 103) 117),(R u117 (R u103 Z1909 103) 117)⟩,(R u117 Z2745 117),(R Z5109 u50 50)⟩,⟨⟨(R u15 (R u14 Z762 14) 15),Z6748,(R u15 (R u14 Z762 14) 15),(R u15 (R u14 Z762 14) 15)⟩,⟨(R u103 Z2065 103),(R Z7367 u95 95),(R u103 Z2065 103),(R u103 Z2065 103)⟩,(R u128 Z3198 128),(R Z5447 u91 91)⟩,⟨⟨Z1088,Z6887,Z1088,Z1088⟩,⟨Z2273,(R Z7490 u92 92),Z2273,Z2273⟩,Z3583,(R Z5816 u62 62)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z5966,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R Z1181 u95 95),Z6914,(R Z1181 u95 95),(R Z1181 u95 95)⟩,⟨Z2336,(R (R Z7699 u92 92) u95 95),Z2336,Z2336⟩,Z3690⟩,⟨⟨Z281,Z6266,Z281,Z281⟩,⟨Z1746,(R Z7075 u80 80),Z1746,Z1746⟩,Z2613,Z4496⟩,⟨⟨(R u68 Z587 68),Z6622,(R u68 Z587 68),(R u68 Z587 68)⟩,⟨Z1967,(R Z7235 u88 88),Z1967,Z1967⟩,(R u53 Z2807 53),Z5228⟩,⟨⟨Z915,(R (R Z6781 u80 80) u88 88),Z915,Z915⟩,⟨Z2173,(R (R Z7414 u80 80) u95 95),Z2173,Z2173⟩,Z3331,Z5531⟩⟩,⟨⟨⟨Z88,Z6040,Z88,Z88⟩,⟨(R u94 Z1331 94),(R Z6941 u80 80),(R u94 Z1331 94),(R u94 Z1331 94)⟩,⟨(R Z2400 u78 78),Z7803,(R Z2400 u78 78),(R Z2400 u78 78)⟩,Z3786⟩,⟨⟨(R u4 Z353 4),(R (R Z6314 u80 80) u95 95),(R u4 Z353 4),(R u4 Z353 4)⟩,⟨(R u103 Z1808 103),(R Z7123 u92 92),(R u103 Z1808 103),(R u103 Z1808 103)⟩,(R u60 Z2684 60),(R Z4650 u50 50)⟩,⟨⟨(R u14 Z654 14),(R Z6692 u46 46),(R u14 Z654 14),(R u14 Z654 14)⟩,⟨(R u103 Z2011 103),Z7280,(R u103 Z2011 103),(R u103 Z2011 103)⟩,(R Z2880 u64 64),(R Z5333 u26 26)⟩,⟨⟨(R u4 Z976 4),(R Z6809 u95 95),(R u4 Z976 4),(R u4 Z976 4)⟩,⟨Z2216,(R (R Z7441 u80 80) u92 92),Z2216,Z2216⟩,Z3415,(R Z5671 u42 42)⟩⟩,⟨⟨⟨(R u68 Z164 68),Z6142,(R u68 Z164 68),(R u68 Z164 68)⟩,⟨(R u94 Z1481 94),(R Z7006 u95 95),(R u94 Z1481 94),(R u94 Z1481 94)⟩,(R u103 Z2444 103),Z3883⟩,⟨⟨(R u65 Z431 65),(R Z6358 u92 92),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨(R u68 Z1854 68),(R Z7167 u46 46),(R u68 Z1854 68),(R u68 Z1854 68)⟩,(R u53 Z2728 53),(R Z4729 u62 62)⟩,⟨⟨(R u15 Z717 15),(R Z6733 u80 80),(R u15 Z717 15),(R u15 Z717 15)⟩,⟨Z2044,(R Z7305 u80 80),Z2044,Z2044⟩,(R u121 Z2943 121),(R Z5411 u26 26)⟩,⟨⟨(R u53 Z1038 53),(R Z6854 u95 95),(R u53 Z1038 53),(R u53 Z1038 53)⟩,⟨Z2237,(R (R Z7470 u46 46) u80 80),Z2237,Z2237⟩,Z3501,(R (R Z5772 u42 42) u62 62)⟩⟩,⟨⟨⟨(R u65 Z208 65),Z6202,(R u65 Z208 65),(R u65 Z208 65)⟩,⟨(R u15 Z1570 15),Z7051,(R u15 Z1570 15),(R u15 Z1570 15)⟩,(R u128 Z2492 128),(R (R Z4348 u50 50) u91 91)⟩,⟨⟨(R Z543 u91 91),(R Z6506 u92 92),(R Z543 u91 91),(R Z543 u91 91)⟩,⟨(R u117 Z1917 117),(R (R Z7191 u80 80) u92 92),(R u117 Z1917 117),(R u117 Z1917 117)⟩,(R u117 Z2750 117),Z5158⟩,⟨⟨(R u65 Z845 65),(R Z6755 u95 95),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨Z2082,(R Z7384 u46 46),Z2082,Z2082⟩,(R (R (R Z3232 u59 59) u61 61) u64 64),(R (R Z5465 u42 42) u91 91)⟩,⟨⟨Z1108,Z6895,Z1108,Z1108⟩,⟨Z2290,(R Z7510 u88 88),Z2290,Z2290⟩,Z3591,(R Z5833 u62 62)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),(R (R Z5841 u50 50) u62 62),(R u1 Z8 1),(R u1 Z8 1)⟩,⟨(R Z1125 u88 88),Z6901,(R Z1125 u88 88),(R Z1125 u88 88)⟩,⟨Z2295,(R (R Z7567 u88 88) u92 92),Z2295,Z2295⟩,Z3610⟩,⟨⟨(R u65 Z219 65),(R Z6220 u46 46),(R u65 Z219 65),(R u65 Z219 65)⟩,⟨(R u1 Z1663 1),(R Z7059 u95 95),(R u1 Z1663 1),(R u1 Z1663 1)⟩,(R u121 (R u117 Z2544 117) 121),(R Z4368 u91 91)⟩,⟨⟨(R u4 Z551 4),(R Z6526 u92 92),(R u4 Z551 4),(R u4 Z551 4)⟩,⟨Z1952,(R Z7197 u80 80),Z1952,Z1952⟩,(R u53 Z2763 53),(R (R Z5181 u50 50) u62 62)⟩,⟨⟨Z864,Z6766,Z864,Z864⟩,⟨(R u121 Z2121 121),(R Z7393 u46 46),(R u121 Z2121 121),(R u121 Z2121 121)⟩,(R u128 Z3242 128),(R (R Z5486 u62 62) u91 91)⟩⟩,⟨⟨⟨(R u65 Z32 65),Z5998,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R Z1207 u32 32),Z6927,(R Z1207 u32 32),(R Z1207 u32 32)⟩,⟨Z2347,(R Z7782 u95 95),Z2347,Z2347⟩,Z3724⟩,⟨⟨(R Z328 u79 79),(R Z6278 u46 46),(R Z328 u79 79),(R Z328 u79 79)⟩,⟨Z1762,(R Z7080 u80 80),Z1762,Z1762⟩,Z2647,Z4591⟩,⟨⟨(R u14 Z609 14),Z6654,(R u14 Z609 14),(R u14 Z609 14)⟩,⟨Z1972,(R Z7259 u95 95),Z1972,Z1972⟩,(R u117 Z2833 117),(R Z5270 u42 42)⟩,⟨⟨Z941,(R Z6787 u80 80),Z941,Z941⟩,⟨(R Z2185 u122 122),(R (R Z7426 u80 80) u88 88),(R Z2185 u122 122),(R Z2185 u122 122)⟩,Z3353,Z5558⟩⟩,⟨⟨⟨(R u68 (R u65 Z115 65) 68),(R Z6066 u95 95),(R u68 (R u65 Z115 65) 68),(R u68 (R u65 Z115 65) 68)⟩,⟨Z1358,Z6964,Z1358,Z1358⟩,⟨(R u15 Z2411 15),(R Z7823 u46 46),(R u15 Z2411 15),(R u15 Z2411 15)⟩,Z3826⟩,⟨⟨Z387,(R Z6324 u80 80),Z387,Z387⟩,⟨(R u4 Z1827 4),(R Z7140 u95 95),(R u4 Z1827 4),(R u4 Z1827 4)⟩,Z2699,(R Z4667 u62 62)⟩,⟨⟨(R u15 Z706 15),Z6717,(R u15 Z706 15),(R u15 Z706 15)⟩,⟨(R u103 Z2018 103),Z7290,(R u103 Z2018 103),(R u103 Z2018 103)⟩,(R u128 Z2899 128),(R (R Z5375 u26 26) u42 42)⟩,⟨⟨(R u4 Z986 4),(R (R Z6825 u46 46) u88 88),(R u4 Z986 4),(R u4 Z986 4)⟩,⟨Z2223,(R (R Z7456 u80 80) u95 95),Z2223,Z2223⟩,Z3430,(R Z5693 u50 50)⟩⟩,⟨⟨⟨(R u68 Z170 68),(R Z6156 u46 46),(R u68 Z170 68),(R u68 Z170 68)⟩,⟨(R u94 Z1535 94),(R Z7031 u46 46),(R u94 Z1535 94),(R u94 Z1535 94)⟩,Z2463,Z4219⟩,⟨⟨Z482,Z6418,Z482,Z482⟩,⟨(R u68 Z1863 68),(R Z7177 u92 92),(R u68 Z1863 68),(R u68 Z1863 68)⟩,(R u117 Z2738 117),(R Z5080 u26 26)⟩,⟨⟨(R u15 Z722 15),(R Z6739 u95 95),(R u15 Z722 15),(R u15 Z722 15)⟩,⟨(R Z2055 u39 39),(R (R Z7339 u46 46) u88 88),(R Z2055 u39 39),(R Z2055 u39 39)⟩,(R u121 Z3039 121),(R (R Z5421 u42 42) u91 91)⟩,⟨⟨(R u117 Z1062 117),Z6872,(R u117 Z1062 117),(R u117 Z1062 117)⟩,⟨Z2242,(R Z7477 u80 80),Z2242,Z2242⟩,Z3547,(R Z5785 u42 42)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),(R Z5856 u50 50),(R u1 Z14 1),(R u1 Z14 1)⟩,⟨Z1137,(R Z6906 u92 92),Z1137,Z1137⟩,⟨(R (R Z2321 u41 41) u61 61),(R Z7599 u95 95),(R (R Z2321 u41 41) u61 61),(R (R Z2321 u41 41) u61 61)⟩,Z3635⟩,⟨⟨Z251,(R Z6236 u80 80),Z251,Z251⟩,⟨(R u65 Z1700 65),(R Z7064 u46 46),(R u65 Z1700 65),(R u65 Z1700 65)⟩,Z2599,(R Z4398 u50 50)⟩,⟨⟨(R u4 Z560 4),(R Z6590 u95 95),(R u4 Z560 4),(R u4 Z560 4)⟩,⟨Z1959,Z7202,Z1959,Z1959⟩,(R u117 Z2784 117),Z5189⟩,⟨⟨Z895,Z6772,Z895,Z895⟩,⟨(R u121 Z2128 121),(R (R Z7402 u80 80) u95 95),(R u121 Z2128 121),(R u121 Z2128 121)⟩,(R u128 (R u96 Z3294 96) 128),(R Z5493 u91 91)⟩⟩,⟨⟨⟨(R u4 (R u1 Z37 1) 4),(R Z6016 u46 46),(R u4 (R u1 Z37 1) 4),(R u4 (R u1 Z37 1) 4)⟩,⟨(R u121 Z1271 121),(R Z6933 u80 80),(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨Z2380,(R (R Z7787 u46 46) u95 95),Z2380,Z2380⟩,Z3735⟩,⟨⟨(R u4 Z340 4),Z6286,(R u4 Z340 4),(R u4 Z340 4)⟩,⟨(R Z1787 u39 39),(R Z7091 u46 46),(R Z1787 u39 39),(R Z1787 u39 39)⟩,Z2660,(R Z4600 u50 50)⟩,⟨⟨(R (R Z646 u78 78) u79 79),Z6664,(R (R Z646 u78 78) u79 79),(R (R Z646 u78 78) u79 79)⟩,⟨Z1976,(R Z7263 u95 95),Z1976,Z1976⟩,(R u117 (R u103 Z2844 103) 117),(R Z5302 u50 50)⟩,⟨⟨(R Z964 u91 91),(R Z6791 u80 80),(R Z964 u91 91),(R Z964 u91 91)⟩,⟨Z2189,(R (R (R Z7430 u46 46) u80 80) u88 88),Z2189,Z2189⟩,Z3373,(R Z5570 u62 62)⟩⟩,⟨⟨⟨(R u4 Z154 4),Z6092,(R u4 Z154 4),(R u4 Z154 4)⟩,⟨(R (R (R Z1469 u25 25) u30 30) u61 61),(R Z6979 u88 88),(R (R (R Z1469 u25 25) u30 30) u61 61),(R (R (R Z1469 u25 25) u30 30) u61 61)⟩,⟨(R u15 Z2420 15),(R Z7838 u46 46),(R u15 Z2420 15),(R u15 Z2420 15)⟩,Z3861⟩,⟨⟨(R u65 Z418 65),(R Z6332 u80 80),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R u4 Z1834 4),Z7146,(R u4 Z1834 4),(R u4 Z1834 4)⟩,(R Z2714 u124 124),(R Z4676 u50 50)⟩,⟨⟨(R u15 Z710 15),(R Z6722 u95 95),(R u15 Z710 15),(R u15 Z710 15)⟩,⟨(R u103 Z2024 103),(R (R Z7298 u80 80) u95 95),(R u103 Z2024 103),(R u103 Z2024 103)⟩,(R u121 Z2936 121),(R Z5393 u26 26)⟩,⟨⟨(R u68 Z999 68),(R (R Z6835 u46 46) u92 92),(R u68 Z999 68),(R u68 Z999 68)⟩,⟨Z2228,(R Z7461 u80 80),Z2228,Z2228⟩,Z3463,(R (R Z5759 u42 42) u62 62)⟩⟩,⟨⟨⟨(R u68 Z174 68),Z6170,(R u68 Z174 68),(R u68 Z174 68)⟩,⟨(R u94 (R Z1551 u78 78) 94),(R Z7042 u92 92),(R u94 (R Z1551 u78 78) 94),(R u94 (R Z1551 u78 78) 94)⟩,Z2481,Z4252⟩,⟨⟨(R Z491 u78 78),(R (R Z6458 u88 88) u95 95),(R Z491 u78 78),(R Z491 u78 78)⟩,⟨(R u117 Z1903 117),Z7183,(R u117 Z1903 117),(R u117 Z1903 117)⟩,(R u117 Z2742 117),(R Z5095 u91 91)⟩,⟨⟨(R u15 Z731 15),(R Z6744 u46 46),(R u15 Z731 15),(R u15 Z731 15)⟩,⟨(R u103 Z2059 103),(R Z7364 u95 95),(R u103 Z2059 103),(R u103 Z2059 103)⟩,(R u121 (R u117 Z3142 117) 121),(R Z5427 u91 91)⟩,⟨⟨(R u117 Z1069 117),(R Z6879 u46 46),(R u117 Z1069 117),(R u117 Z1069 117)⟩,⟨Z2269,(R (R Z7483 u46 46) u80 80),Z2269,Z2269⟩,Z3575,Z5795⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R Z5871 u62 62),(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R Z1178 u88 88),Z6911,(R Z1178 u88 88),(R Z1178 u88 88)⟩,⟨Z2328,(R (R Z7674 u46 46) u88 88),Z2328,Z2328⟩,Z3647⟩,⟨⟨(R Z276 u78 78),(R Z6258 u95 95),(R Z276 u78 78),(R Z276 u78 78)⟩,⟨(R (R Z1738 u42 42) u50 50),(R (R Z7070 u80 80) u88 88),(R (R Z1738 u42 42) u50 50),(R (R Z1738 u42 42) u50 50)⟩,Z2609,Z4480⟩,⟨⟨(R u4 Z566 4),Z6610,(R u4 Z566 4),(R u4 Z566 4)⟩,⟨Z1964,Z7221,Z1964,Z1964⟩,(R u117 Z2789 117),(R Z5213 u91 91)⟩,⟨⟨Z911,Z6776,Z911,Z911⟩,⟨Z2167,(R (R Z7407 u46 46) u80 80),Z2167,Z2167⟩,(R u128 (R u96 Z3306 96) 128),(R (R Z5508 u62 62) u91 91)⟩⟩,⟨⟨⟨(R u68 (R u65 Z63 65) 68),Z6034,(R u68 (R u65 Z63 65) 68),(R u68 (R u65 Z63 65) 68)⟩,⟨(R u94 Z1319 94),(R Z6938 u80 80),(R u94 Z1319 94),(R u94 Z1319 94)⟩,⟨(R Z2397 u78 78),(R Z7794 u95 95),(R Z2397 u78 78),(R Z2397 u78 78)⟩,Z3758⟩,⟨⟨(R u4 Z347 4),(R (R Z6304 u80 80) u88 88),(R u4 Z347 4),(R u4 Z347 4)⟩,⟨(R u103 Z1802 103),(R Z7112 u88 88),(R u103 Z1802 103),(R u103 Z1802 103)⟩,Z2666,Z4620⟩,⟨⟨(R Z650 u78 78),Z6680,(R Z650 u78 78),(R Z650 u78 78)⟩,⟨(R u103 Z2008 103),(R Z7274 u46 46),(R u103 Z2008 103),(R u103 Z2008 103)⟩,(R u117 (R u103 Z2848 103) 117),(R (R Z5320 u26 26) u91 91)⟩,⟨⟨(R Z969 u91 91),Z6799,(R Z969 u91 91),(R Z969 u91 91)⟩,⟨Z2207,(R (R Z7438 u80 80) u92 92),Z2207,Z2207⟩,Z3385,(R Z5582 u62 62)⟩⟩,⟨⟨⟨(R u68 Z161 68),(R Z6126 u92 92),(R u68 Z161 68),(R u68 Z161 68)⟩,⟨(R (R Z1473 u25 25) u61 61),(R Z7003 u95 95),(R (R Z1473 u25 25) u61 61),(R (R Z1473 u25 25) u61 61)⟩,(R u103 Z2438 103),Z3880⟩,⟨⟨(R u65 Z427 65),(R Z6340 u80 80),(R u65 Z427 65),(R u65 Z427 65)⟩,⟨(R u68 Z1848 68),Z7161,(R u68 Z1848 68),(R u68 Z1848 68)⟩,(R Z2718 u124 124),(R Z4704 u62 62)⟩,⟨⟨(R u15 Z714 15),(R Z6727 u46 46),(R u15 Z714 15),(R u15 Z714 15)⟩,⟨(R u103 Z2028 103),(R Z7302 u80 80),(R u103 Z2028 103),(R u103 Z2028 103)⟩,(R u121 Z2940 121),(R Z5402 u26 26)⟩,⟨⟨Z1023,(R Z6851 u95 95),Z1023,Z1023⟩,⟨Z2234,(R Z7465 u80 80),Z2234,Z2234⟩,Z3491,(R Z5767 u42 42)⟩⟩,⟨⟨⟨(R u65 Z202 65),Z6182,(R u65 Z202 65),(R u65 Z202 65)⟩,⟨(R u15 Z1567 15),Z7048,(R u15 Z1567 15),(R u15 Z1567 15)⟩,(R u128 Z2486 128),(R (R Z4330 u42 42) u91 91)⟩,⟨⟨Z517,(R Z6482 u88 88),Z517,Z517⟩,⟨(R u117 (R u103 Z1911 103) 117),(R Z7188 u80 80),(R u117 (R u103 Z1911 103) 117),(R u117 (R u103 Z1911 103) 117)⟩,(R u117 Z2747 117),Z5114⟩,⟨⟨(R u1 Z814 1),(R Z6749 u80 80),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R u103 Z2066 103),(R Z7368 u95 95),(R u103 Z2066 103),(R u103 Z2066 103)⟩,(R u128 (R u94 Z3199 94) 128),(R Z5450 u91 91)⟩,⟨⟨(R Z1100 u30 30),Z6888,(R Z1100 u30 30),(R Z1100 u30 30)⟩,⟨Z2275,(R Z7492 u95 95),Z2275,Z2275⟩,Z3585,(R Z5821 u62 62)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R Z5970 u80 80),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z1186,Z6915,Z1186,Z1186⟩,⟨Z2342,(R (R Z7702 u92 92) u95 95),Z2342,Z2342⟩,Z3691⟩,⟨⟨(R Z304 u39 39),Z6270,(R Z304 u39 39),(R Z304 u39 39)⟩,⟨Z1750,(R Z7076 u80 80),Z1750,Z1750⟩,Z2623,(R Z4556 u42 42)⟩,⟨⟨(R (R Z595 u80 80) u92 92),Z6634,(R (R Z595 u80 80) u92 92),(R (R Z595 u80 80) u92 92)⟩,⟨Z1968,(R (R Z7239 u92 92) u95 95),Z1968,Z1968⟩,(R u53 Z2808 53),Z5231⟩,⟨⟨Z916,(R (R Z6782 u80 80) u92 92),Z916,Z916⟩,⟨Z2175,(R (R Z7419 u46 46) u80 80),Z2175,Z2175⟩,Z3337,(R Z5543 u42 42)⟩⟩,⟨⟨⟨(R u4 (R u1 Z89 1) 4),(R Z6042 u80 80),(R u4 (R u1 Z89 1) 4),(R u4 (R u1 Z89 1) 4)⟩,⟨(R (R Z1338 u92 92) u122 122),(R (R Z6942 u46 46) u80 80),(R (R Z1338 u92 92) u122 122),(R (R Z1338 u92 92) u122 122)⟩,⟨Z2401,Z7806,Z2401,Z2401⟩,Z3789⟩,⟨⟨(R u68 Z361 68),(R (R Z6316 u80 80) u95 95),(R u68 Z361 68),(R u68 Z361 68)⟩,⟨Z1815,(R (R Z7124 u46 46) u92 92),Z1815,Z1815⟩,Z2693,Z4656⟩,⟨⟨(R u14 Z657 14),(R Z6694 u46 46),(R u14 Z657 14),(R u14 Z657 14)⟩,⟨(R u103 Z2012 103),Z7281,(R u103 Z2012 103),(R u103 Z2012 103)⟩,(R u128 Z2890 128),(R Z5336 u26 26)⟩,⟨⟨(R u4 Z978 4),(R (R Z6820 u88 88) u95 95),(R u4 Z978 4),(R u4 Z978 4)⟩,⟨Z2217,(R (R Z7442 u80 80) u92 92),Z2217,Z2217⟩,Z3417,(R Z5678 u62 62)⟩⟩,⟨⟨⟨(R u68 Z165 68),Z6146,(R u68 Z165 68),(R u68 Z165 68)⟩,⟨(R Z1499 u95 95),Z7013,(R Z1499 u95 95),(R Z1499 u95 95)⟩,(R Z2450 u79 79),Z3884⟩,⟨⟨Z436,Z6374,Z436,Z436⟩,⟨(R u68 Z1857 68),(R Z7168 u46 46),(R u68 Z1857 68),(R u68 Z1857 68)⟩,(R u53 Z2729 53),(R Z4730 u62 62)⟩,⟨⟨(R u15 Z718 15),Z6734,(R u15 Z718 15),(R u15 Z718 15)⟩,⟨(R Z2051 u39 39),(R Z7323 u95 95),(R Z2051 u39 39),(R Z2051 u39 39)⟩,(R u121 Z2944 121),(R (R Z5413 u26 26) u62 62)⟩,⟨⟨(R u117 Z1053 117),(R Z6865 u46 46),(R u117 Z1053 117),(R u117 Z1053 117)⟩,⟨Z2238,(R Z7472 u80 80),Z2238,Z2238⟩,Z3527,(R Z5773 u42 42)⟩⟩,⟨⟨⟨(R u65 Z212 65),Z6206,(R u65 Z212 65),(R u65 Z212 65)⟩,⟨Z1571,(R Z7053 u80 80),Z1571,Z1571⟩,(R u128 Z2494 128),(R Z4354 u91 91)⟩,⟨⟨(R (R Z544 u79 79) u91 91),(R Z6510 u92 92),(R (R Z544 u79 79) u91 91),(R (R Z544 u79 79) u91 91)⟩,⟨Z1924,(R (R Z7193 u80 80) u95 95),Z1924,Z1924⟩,(R u117 Z2751 117),(R Z5170 u62 62)⟩,⟨⟨(R u65 Z849 65),(R Z6760 u46 46),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R u121 Z2112 121),Z7385,(R u121 Z2112 121),(R u121 Z2112 121)⟩,(R (R (R Z3233 u59 59) u61 61) u64 64),(R (R Z5466 u42 42) u91 91)⟩,⟨⟨(R u94 Z1110 94),Z6896,(R u94 Z1110 94),(R u94 Z1110 94)⟩,⟨(R Z2291 u124 124),(R Z7516 u92 92),(R Z2291 u124 124),(R Z2291 u124 124)⟩,Z3594,Z5834⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p21160 ok21160)
