import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H2_R1_H2_R1_H4_R1_H3_R1_H1_R1_H3_R1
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
private def s32680 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 131950455947269) (lf 122058408460320) (lf 90117)) (node (lf 11745419427) (lf 8412697169198452523038) (lf 11745419427) (lf 11745419427)) (node (lf 7047028805) (lf 9371981942711529554020) (lf 7047028805) (lf 7047028805)) (node (lf 974899) (lf 1153011674090078222) (lf 974899) (lf 974899))) (node (node (lf 9597722763) (lf 1035926879268028468) (lf 999907980068044838) (lf 9597722763)) (node (lf 34637904994347) (lf 9298185929530488422446) (lf 34637904994347) (lf 34637904994347)) (node (lf 14698569875) (lf 1022405086409916438) (lf 14698569875) (lf 14698569875)) (node (lf 1139548161054703804) (lf 720657310414012436) (lf 1139548161054703804) (lf 1139548161054703804))) (node (node (lf 7748434236364146507923) (lf 131950321729614) (lf 140752388030520) (lf 7748434236364146507923)) (node (lf 99517816152213) (lf 918836584336949306) (lf 99517816152213) (lf 99517816152213)) (node (lf 130307497435301) (lf 124809469542470) (lf 130307497435301) (lf 130307497435301)) (node (lf 3195163) (lf 7305631311597431685142) (lf 3195163) (lf 3195163))) (node (node (lf 34636831121423) (lf 138546787581957) (lf 34636831121423) (lf 34636831121423)) (node (lf 1564735) (lf 8855473095452583051340) (lf 1564735) (lf 1564735)) (node (lf 1663147) (lf 999900281741705228) (lf 1663147) (lf 1663147)) (node (lf 3490135) (lf 7674593216869081333786) (lf 3490135) (lf 3490135)))) (node (node (node (lf 1204359) (lf 1035914784774340638) (lf 8560181050895361425440) (lf 1204359)) (node (lf 11342766245) (lf 9298239963929923944478) (lf 11342766245) (lf 11342766245)) (node (lf 51132727140421) (lf 1144052852273938552) (lf 51132727140421) (lf 51132727140421)) (node (lf 1728691) (lf 846777894545326094) (lf 1728691) (lf 1728691))) (node (node (lf 43432789811215) (lf 102263641718842) (lf 103365904924720) (lf 43432789811215)) (node (lf 105015240155279) (lf 8486340042399976734772) (lf 105015240155279) (lf 105015240155279)) (node (lf 12765696388745191374874) (lf 124807187529760) (lf 12765696388745191374874) (lf 12765696388745191374874)) (node (lf 9445881521099733975230) (lf 999895884231999508) (lf 9445881521099733975230) (lf 9445881521099733975230))) (node (node (lf 86871553228934) (lf 8926462038) (lf 17181687996) (lf 86871553228934)) (node (lf 12416508055) (lf 1035930175722405946) (lf 12416508055) (lf 12416508055)) (node (lf 9076870067985174806694) (lf 5903597691702104670220) (lf 9076870067985174806694) (lf 9076870067985174806694)) (node (lf 3227943) (lf 6789194535126662774806) (lf 3227943) (lf 3227943))) (node (node (lf 122606218076303) (lf 8043564129339985739806) (lf 122606218076303) (lf 122606218076303)) (node (lf 12819226783) (lf 1080983764853276750) (lf 12819226783) (lf 12819226783)) (node (lf 16980484301) (lf 1044957168736731148) (lf 16980484301) (lf 16980484301)) (node (lf 3457381) (lf 140750106083354) (lf 3457381) (lf 3457381)))) (node (node (node (lf 1220741) (lf 95666571952174) (lf 8560081973902582349860) (lf 1220741)) (node (lf 3959775243) (lf 837765193437495342) (lf 3959775243) (lf 3959775243)) (node (lf 44535523139599) (lf 1022399588314824718) (lf 44535523139599) (lf 44535523139599)) (node (lf 8523817079) (lf 8560145012202737745934) (lf 8523817079) (lf 8523817079))) (node (node (lf 1140973581) (lf 1144016568994218042) (lf 936845485690978352) (lf 1140973581)) (node (lf 7583703081) (lf 1026919677798498356) (lf 7583703081) (lf 7583703081)) (node (lf 140202699612319) (lf 140752723410980) (lf 140202699612319) (lf 140202699612319)) (node (lf 3514795) (lf 855765299235373076) (lf 3514795) (lf 3514795))) (node (node (lf 10671579275) (lf 1135026961925505114) (lf 7674737355146901635140) (lf 10671579275)) (node (lf 3825639449) (lf 1035930176930496570) (lf 3825639449) (lf 3825639449)) (node (lf 132506789404841) (lf 7674521151578461880332) (lf 132506789404841) (lf 132506789404841)) (node (lf 3391803) (lf 936852086653059094) (lf 3391803) (lf 3391803))) (node (node (lf 1319057) (lf 7527109338470707314718) (lf 1319057) (lf 1319057)) (node (lf 5033730115) (lf 119854821228630) (lf 5033730115) (lf 5033730115)) (node (lf 16175194287) (lf 7231799294908138962958) (lf 16175194287) (lf 16175194287)) (node (lf 3539313) (lf 6493992592248802672672) (lf 3539313) (lf 3539313)))) (node (node (node (lf 335889) (lf 1144009971790233646) (lf 8560226089090658467876) (lf 335889)) (node (lf 11879620749) (lf 981880382318821422) (lf 11879620749) (lf 11879620749)) (node (lf 12396716465226540187664) (lf 1022401787740766228) (lf 12396716465226540187664) (lf 12396716465226540187664)) (node (lf 1007707) (lf 5903633724897170210836) (lf 1007707) (lf 1007707))) (node (node (lf 14026940557) (lf 112159112495180) (lf 855785090444673080) (lf 14026940557)) (node (lf 12550840499) (lf 8486529193584326639668) (lf 12550840499) (lf 12550840499)) (node (lf 811075) (lf 936849884207251512) (lf 811075) (lf 811075)) (node (lf 3211535) (lf 6493947550754970746902) (lf 3211535) (lf 3211535))) (node (node (lf 12684845197) (lf 1080990363466727526) (lf 140752388145222) (lf 12684845197)) (node (lf 105016045559963) (lf 981896874993303628) (lf 105016045559963) (lf 105016045559963)) (node (lf 811051) (lf 846766899294666764) (lf 811051) (lf 811051)) (node (lf 3342663) (lf 1153035863883120662) (lf 3342663) (lf 3342663))) (node (node (lf 11342749859) (lf 918821193455861790) (lf 11342749859) (lf 11342749859)) (node (lf 1630279) (lf 1144052852273938518) (lf 1630279) (lf 1630279)) (node (lf 132507057660081) (lf 6125039686479826386958) (lf 132507057660081) (lf 132507057660081)) (node (lf 3416479) (lf 7674638256163890004000) (lf 3416479) (lf 3416479))))) (node (node (node (node (lf 548871) (lf 810734803405406238) (lf 855771896305139744) (lf 548871)) (node (lf 8486285992611741450374) (lf 9298140884738121613342) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 6107537483) (lf 1135032458745413732) (lf 6107537483) (lf 6107537483)) (node (lf 111830139851395718072385586) (lf 999890386271125518) (lf 111830139851395718072385586) (lf 111830139851395718072385586))) (node (node (lf 13624270987) (lf 98964099989509) (lf 1153035864956862502) (lf 13624270987)) (node (lf 34637904994319) (lf 9298194936729743179822) (lf 34637904994319) (lf 34637904994319)) (node (lf 2007237) (lf 1022425977131155478) (lf 2007237) (lf 2007237)) (node (lf 1720444884832141374) (lf 6493992585651732906004) (lf 1720444884832141374) (lf 1720444884832141374))) (node (node (lf 1243022085866012676) (lf 9060679758) (lf 122058542907454) (lf 1243022085866012676)) (node (lf 134702591025317) (lf 8855355991966666555450) (lf 134702591025317) (lf 134702591025317)) (node (lf 9003056068993060733092) (lf 1044959922079203408) (lf 9003056068993060733092) (lf 9003056068993060733092)) (node (lf 3178785) (lf 8560009908611962896406) (lf 3178785) (lf 3178785))) (node (node (lf 34636696838159) (lf 139646903238776) (lf 34636696838159) (lf 34636696838159)) (node (lf 4228243487) (lf 1080976068808933452) (lf 4228243487) (lf 4228243487)) (node (lf 8389533805) (lf 140750105968652) (lf 8389533805) (lf 8389533805)) (node (lf 3473755) (lf 7231916395095520575514) (lf 3473755) (lf 3473755)))) (node (node (node (lf 1335435) (lf 1134993976442454046) (lf 8560226086891635212320) (lf 1335435)) (node (lf 11879653541) (lf 9372080983420424912926) (lf 11879653541) (lf 11879653541)) (node (lf 51132458639373) (lf 1022405085738827788) (lf 51132458639373) (lf 51132458639373)) (node (lf 8121131109) (lf 999900281875922958) (lf 8121131109) (lf 8121131109))) (node (node (lf 81604190059559036492267526) (lf 1026922978682372154) (lf 7674701315354766327856) (lf 81604190059559036492267526)) (node (lf 105015105872015) (lf 9371783757939645825076) (lf 105015105872015) (lf 105015105872015)) (node (lf 122610245066907) (lf 137999447457824) (lf 122610245066907) (lf 122610245066907)) (node (lf 17249067249) (lf 7010591491709087449108) (lf 17249067249) (lf 17249067249))) (node (node (lf 2214797333) (lf 139646903238742) (lf 999907981678657598) (lf 2214797333)) (node (lf 12013854871) (lf 1144016568389910586) (lf 12013854871) (lf 12013854871)) (node (lf 66528037642343) (lf 1152999579327774732) (lf 66528037642343) (lf 66528037642343)) (node (lf 3408175) (lf 7674638250666331865110) (lf 3408175) (lf 3408175))) (node (node (lf 122608365592727) (lf 783713204634501150) (lf 122608365592727) (lf 122608365592727)) (node (lf 1144019321196232862) (lf 1080989262411497550) (lf 1144019321196232862) (lf 1144019321196232862)) (node (lf 7584211047) (lf 6493920524759159963662) (lf 7584211047) (lf 7584211047)) (node (lf 3457383) (lf 1153025968546758682) (lf 3457383) (lf 3457383)))) (node (node (node (lf 122887) (lf 1026916381478387758) (lf 1153022670682914852) (lf 122887)) (node (lf 1400971) (lf 8486340039101441851438) (lf 1400971) (lf 1400971)) (node (lf 12322920481182758551566) (lf 1022413881966198798) (lf 12322920481182758551566) (lf 12322920481182758551566)) (node (lf 8523800663) (lf 1153029266276384782) (lf 8523800663) (lf 8523800663))) (node (node (lf 2214731789) (lf 112159112216652) (lf 1044931877553274928) (lf 2214731789)) (node (lf 11879702673) (lf 1135006070466002996) (lf 11879702673) (lf 11879702673)) (node (lf 1826977) (lf 936839988602601510) (lf 1826977) (lf 1826977)) (node (lf 3211529) (lf 8560172037099036901396) (lf 3211529) (lf 3211529))) (node (node (lf 14698111123) (lf 1035953267681312868) (lf 999913479639531588) (lf 14698111123)) (node (lf 11511308765289616048152) (lf 9298239979323086733370) (lf 11511308765289616048152) (lf 11511308765289616048152)) (node (lf 128108541542568) (lf 6493947545257412608012) (lf 128108541542568) (lf 128108541542568)) (node (lf 3522875) (lf 855766398747000854) (lf 3522875) (lf 3522875))) (node (node (lf 11208532131) (lf 8412553054010376405022) (lf 11208532131) (lf 11208532131)) (node (lf 14161600707) (lf 125352379449430) (lf 14161600707) (lf 14161600707)) (node (lf 1144046262788341934) (lf 999881590177972238) (lf 1144046262788341934) (lf 1144046262788341934)) (node (lf 3473779) (lf 7305649331493499338784) (lf 3473779) (lf 3473779)))) (node (node (node (lf 79791760605869320014184452) (lf 918833285130780677) (lf 1153049058962374692) (lf 79791760605869320014184452)) (node (lf 12684927117) (lf 1135002771931119662) (lf 12684927117) (lf 12684927117)) (node (lf 16174948497) (lf 1022413882368851988) (lf 16174948497) (lf 16174948497)) (node (lf 2056411) (lf 6789077440436839301140) (lf 2056411) (lf 2056411))) (node (node (lf 1204243) (lf 1135019265209892940) (lf 7674728341350577111096) (lf 1204243)) (node (lf 1466531) (lf 9371972909123995729972) (lf 1466531) (lf 1466531)) (node (lf 1859779) (lf 124807321976894) (lf 1859779) (lf 1859779)) (node (lf 3178773) (lf 7305604289999667413014) (lf 3178773) (lf 3178773))) (node (node (lf 12684796045) (lf 1135033558995271782) (lf 140751447752784) (lf 12684796045)) (node (lf 9224227824150619963546) (lf 112158239801420) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 1941731) (lf 7674593209172499939340) (lf 1941731) (lf 1941731)) (node (lf 3440975) (lf 1044957169407819798) (lf 3440975) (lf 3440975))) (node (node (lf 15369314469) (lf 981871586225799198) (lf 15369314469) (lf 15369314469)) (node (lf 56630151012419) (lf 8855473103149164445786) (lf 56630151012419) (lf 56630151012419)) (node (lf 9445818464107210014928) (lf 7010483402019495477262) (lf 9445818464107210014928) (lf 9445818464107210014928)) (node (lf 3539325) (lf 1153018272367902752) (lf 3539325) (lf 3539325))))) (node (node (node (node (lf 286739) (lf 86870478929950) (lf 7305793446681575456800) (lf 286739)) (node (lf 3825541159) (lf 1026907584512950302) (lf 3825541159) (lf 3825541159)) (node (lf 6107521035) (lf 9298240003512342544486) (lf 6107521035) (lf 6107521035)) (node (lf 2007219) (lf 7010555459613533536270) (lf 2007219) (lf 2007219))) (node (node (lf 9887797105876965343236) (lf 1135006070465789957) (lf 7231952435987167510576) (lf 9887797105876965343236)) (node (lf 91277957943850287122169894) (lf 1135002771931463726) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (node (lf 134154513055892) (lf 1022408385213284378) (lf 134154513055892) (lf 134154513055892)) (node (lf 141304358953151) (lf 6494001592850987663380) (lf 141304358953151) (lf 141304358953151))) (node (node (lf 1482901) (lf 139647037456462) (lf 140750643232836) (lf 1482901)) (node (lf 9002839869819446395028) (lf 102260353384506) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 108203214782563847118798918) (lf 127558584352872) (lf 108203214782563847118798918) (lf 108203214782563847118798918)) (node (lf 3326241) (lf 846766899965755414) (lf 3326241) (lf 3326241))) (node (node (lf 88521357615255) (lf 1144052852743716988) (lf 88521357615255) (lf 88521357615255)) (node (lf 69823216705583) (lf 1144026463994839116) (lf 69823216705583) (lf 69823216705583)) (node (lf 8389501005) (lf 8560172032700990390284) (lf 8389501005) (lf 8389501005)) (node (lf 3244381) (lf 1153018271965249562) (lf 3244381) (lf 3244381)))) (node (node (node (lf 1597603) (lf 810743599364210734) (lf 140748226527264) (lf 1597603)) (node (lf 15637815465) (lf 810743596210094126) (lf 15637815465) (lf 15637815465)) (node (lf 114912724082829) (lf 1022418279878557708) (lf 114912724082829) (lf 114912724082829)) (node (lf 7852564533) (lf 103363623223310) (lf 7852564533) (lf 7852564533))) (node (node (lf 96216999387275) (lf 1080966174076698682) (lf 7674728336952530599984) (lf 96216999387275)) (node (lf 8781442908838841073806) (lf 8412634130898297126964) (lf 8781442908838841073806) (lf 8781442908838841073806)) (node (lf 1126021967331803290) (lf 140752723378208) (lf 1126021967331803290) (lf 1126021967331803290)) (node (lf 3195139) (lf 8560117993903508357140) (lf 3195139) (lf 3195139))) (node (node (lf 32437673615379) (lf 1035947770123173978) (lf 8560226103384309628990) (lf 32437673615379)) (node (lf 16577257623) (lf 9298140900131284402234) (lf 16577257623) (lf 16577257623)) (node (lf 66527500754985) (lf 6789068428839538032652) (lf 66527500754985) (lf 66527500754985)) (node (lf 3375413) (lf 1153018271696814102) (lf 3375413) (lf 3375413))) (node (node (lf 8191210140627843104918) (lf 7527082316872943042590) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 3825606689) (lf 1144040757645852750) (lf 3825606689) (lf 3825606689)) (node (lf 8523735143) (lf 1153002877996924942) (lf 8523735143) (lf 8523735143)) (node (lf 3457387) (lf 999913476820959258) (lf 3457387) (lf 3457387)))) (node (node (node (lf 1171591) (lf 1080959577006932014) (lf 7674701308757696561188) (lf 1171591)) (node (lf 12550758563) (lf 9371783754641110941742) (lf 12550758563) (lf 12550758563)) (node (lf 62127843434573) (lf 1022425976594284558) (lf 62127843434573) (lf 62127843434573)) (node (lf 2023655) (lf 999913476015652878) (lf 2023655) (lf 2023655))) (node (node (lf 5436088337) (lf 1026932874287022156) (lf 1153049059767681072) (lf 5436088337)) (node (lf 16174686377) (lf 98964100268084) (lf 16174686377) (lf 16174686377)) (node (lf 2105553) (lf 124807187660848) (lf 2105553) (lf 2105553)) (node (lf 3326217) (lf 999913476418306068) (lf 3326217) (lf 3326217))) (node (node (lf 120409073901723) (lf 125352379449349) (lf 140752388128836) (lf 120409073901723)) (node (lf 34638576050203) (lf 9372080998813587701818) (lf 34638576050203) (lf 34638576050203)) (node (lf 893027) (lf 846764700271378444) (lf 893027) (lf 893027)) (node (lf 3473729) (lf 7674737329858134196246) (lf 3473729) (lf 3473729))) (node (node (lf 12013887651) (lf 9297996769550045495326) (lf 12013887651) (lf 12013887651)) (node (lf 97926681079912863791333380) (lf 126451891093590) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 13577312605488510992464) (lf 6493947546356924235790) (lf 13577312605488510992464) (lf 13577312605488510992464)) (node (lf 3408249) (lf 8560027928508030550048) (lf 3408249) (lf 3408249)))) (node (node (node (lf 1384581) (lf 98964972617780) (lf 8560081975002093977638) (lf 1384581)) (node (lf 846773498378748044) (lf 95665565384750) (lf 846773498378748044) (lf 846773498378748044)) (node (lf 5839151171) (lf 1022425976996937748) (lf 5839151171) (lf 5839151171)) (node (lf 14020088513050675347548) (lf 6493947549655459119124) (lf 14020088513050675347548) (lf 14020088513050675347548))) (node (node (lf 1812127763) (lf 1144026464598868044) (lf 1153030368606601272) (lf 1812127763)) (node (lf 1482805) (lf 9371981916323250487348) (lf 1482805) (lf 1482805)) (node (lf 57731139018789) (lf 17181728956) (lf 57731139018789) (lf 57731139018789)) (node (lf 3293461) (lf 1153006177068728342) (lf 3293461) (lf 3293461))) (node (node (lf 103364428988556) (lf 131950321795184) (lf 17181687900) (lf 103364428988556)) (node (lf 12685107381) (lf 8855419052257054507084) (lf 12685107381) (lf 12685107381)) (node (lf 1958115) (lf 7674638245168773726220) (lf 1958115) (lf 1958115)) (node (lf 3178833) (lf 6789122479731647971354) (lf 3178833) (lf 3178833))) (node (node (lf 10846892702916925472774) (lf 86869472296990) (lf 10846892702916925472774) (lf 10846892702916925472774)) (node (lf 126457193447558) (lf 1080983765390327898) (lf 126457193447558) (lf 126457193447558)) (node (lf 9445818464106941382832) (lf 720654011879129102) (lf 9445818464106941382832) (lf 9445818464106941382832)) (node (lf 3441023) (lf 7674674284960909033504) (lf 3441023) (lf 3441023))))) (node (node (node (node (lf 1204357) (lf 981871586225405959) (lf 8560172043696106668064) (lf 1204357)) (node (lf 7046766629) (lf 1035914783767707678) (lf 7046766629) (lf 7046766629)) (node (lf 14698504387) (lf 9372081023002843512934) (lf 14698504387) (lf 14698504387)) (node (lf 2023603) (lf 792711605917188110) (lf 2023603) (lf 2023603))) (node (node (lf 13758472331) (lf 1144013270325116980) (lf 8560118009296671146032) (lf 13758472331)) (node (lf 105015240155307) (lf 837768491972378676) (lf 105015240155307) (lf 105015240155307)) (node (lf 12618104419007622332438) (lf 1044959918455324698) (lf 12618104419007622332438) (lf 12618104419007622332438)) (node (lf 140204310257855) (lf 846773496901402644) (lf 140204310257855) (lf 140204310257855))) (node (node (lf 10256524826167014998022) (lf 126452897726550) (lf 140751448539216) (lf 10256524826167014998022)) (node (lf 12416606359) (lf 102262635085882) (lf 12416606359) (lf 12416606359)) (node (lf 135805189808295) (lf 140753059471464) (lf 135805189808295) (lf 135805189808295)) (node (lf 3260709) (lf 6494001593950499291158) (lf 3260709) (lf 3260709))) (node (node (lf 87421577519247) (lf 6862972508620426952734) (lf 87421577519247) (lf 87421577519247)) (node (lf 12819325087) (lf 8053768270) (lf 12819325087) (lf 12819325087)) (node (lf 1974509) (lf 999913475881435148) (lf 1974509) (lf 1974509)) (node (lf 3514795) (lf 7674674281662374150170) (lf 3514795) (lf 3514795)))) (node (node (node (lf 172037) (lf 918829986595848197) (lf 7674593222366639472676) (lf 172037)) (node (lf 3154468899) (lf 810743598491795502) (lf 3154468899) (lf 3154468899)) (node (lf 936861435992506508) (lf 124809469067276) (lf 936861435992506508) (lf 936861435992506508)) (node (lf 2007269) (lf 7305766415188206534670) (lf 2007269) (lf 2007269))) (node (node (lf 783705509597364358) (lf 102263642062906) (lf 1153029268558086192) (lf 783705509597364358)) (node (lf 1450033) (lf 9298077846437966217268) (lf 1450033) (lf 1450033)) (node (lf 191323345494092) (lf 1022431475628900388) (lf 191323345494092) (lf 191323345494092)) (node (lf 3293443) (lf 1044938477575929876) (lf 3293443) (lf 3293443))) (node (node (lf 50031738707979) (lf 1080983766396960858) (lf 140750239793214) (lf 50031738707979)) (node (lf 1107986675349635222) (lf 1026922977675739194) (lf 1107986675349635222) (lf 1107986675349635222)) (node (lf 66528037642313) (lf 5903633720499123699724) (lf 66528037642313) (lf 66528037642313)) (node (lf 3211577) (lf 828744800982728726) (lf 3211577) (lf 3211577))) (node (node (lf 2214846489) (lf 8855247890182446678046) (lf 2214846489) (lf 2214846489)) (node (lf 1441185969377509408) (lf 138546787582030) (lf 1441185969377509408) (lf 1441185969377509408)) (node (lf 8523735087) (lf 6124994650483552600078) (lf 8523735087) (lf 8523735087)) (node (lf 3441009) (lf 140747823874074) (lf 3441009) (lf 3441009)))) (node (node (node (lf 139271) (lf 1135002771930857477) (lf 7674737337554715590692) (lf 139271)) (node (lf 12684976293) (lf 918829989548884014) (lf 12684976293) (lf 12684976293)) (node (lf 62127843418185) (lf 1044959917650018318) (lf 62127843418185) (lf 62127843418185)) (node (lf 1693419988264484920) (lf 140747018567694) (lf 1693419988264484920) (lf 1693419988264484920))) (node (node (lf 11879456911) (lf 1080976069681348684) (lf 122058408656952) (lf 11879456911)) (node (lf 3959857203) (lf 8855419039062914973748) (lf 3959857203) (lf 3959857203)) (node (lf 140752388227232) (lf 140752723509296) (lf 140752388227232) (lf 140752388227232)) (node (lf 3260685) (lf 140752387735572) (lf 3260685) (lf 3260685))) (node (node (lf 10805797005) (lf 1135032459483644004) (lf 1153035867104346182) (lf 10805797005)) (node (lf 11585104751532957843482) (lf 1080976068271784012) (lf 11585104751532957843482) (lf 11585104751532957843482)) (node (lf 909411) (lf 720652912367501324) (lf 909411) (lf 909411)) (node (lf 3227973) (lf 1153030366324899862) (lf 3227973) (lf 3227973))) (node (node (lf 10773348921001831055364) (lf 8043699237328807100446) (lf 10773348921001831055364) (lf 10773348921001831055364)) (node (lf 125907840311491) (lf 1135039055815114838) (lf 125907840311491) (lf 125907840311491)) (node (lf 13577312604388730732592) (lf 693632414114856974) (lf 13577312604388730732592) (lf 13577312604388730732592)) (node (lf 3187075) (lf 6789194540624220913696) (lf 3187075) (lf 3187075)))) (node (node (node (lf 1006739467) (lf 1026919680013271092) (lf 140750106181670) (lf 1006739467)) (node (lf 1062952877562298508) (lf 981880384332185646) (lf 1062952877562298508) (lf 1062952877562298508)) (node (lf 1794259) (lf 124809469132820) (lf 1794259) (lf 1794259)) (node (lf 14020088513050675347548) (lf 846764700808249364) (lf 14020088513050675347548) (lf 14020088513050675347548))) (node (node (lf 12013723795) (lf 125353251864654) (lf 1153035866164822072) (lf 12013723795)) (node (lf 11363716797751741530132) (lf 1135006070466347060) (lf 11363716797751741530132) (lf 11363716797751741530132)) (node (lf 130307766132933) (lf 124809469526084) (lf 130307766132933) (lf 130307766132933)) (node (lf 3227927) (lf 6789122477532624715798) (lf 3227927) (lf 3227927))) (node (node (lf 18144022454287) (lf 1144046255204073477) (lf 18144022454287) (lf 18144022454287)) (node (lf 1548469) (lf 8855464088253328293964) (lf 1548469) (lf 1548469)) (node (lf 1859787) (lf 1153018271025725452) (lf 1859787) (lf 1859787)) (node (lf 3342673) (lf 720660608948895770) (lf 3342673) (lf 3342673))) (node (node (lf 11342766243) (lf 1080950779504410654) (lf 11342766243) (lf 11342766243)) (node (lf 4899528773) (lf 1144034160576233562) (lf 4899528773) (lf 4899528773)) (node (lf 958547) (lf 6493992582353198022670) (lf 958547) (lf 958547)) (node (lf 98965106622469) (lf 1153022670414479392) (lf 98965106622469) (lf 98965106622469)))))) (node (node (node (node (node (lf 90119) (lf 9060679685) (lf 1044938478381236256) (lf 90119)) (node (lf 127005338427555) (lf 8486484145493424947230) (lf 127005338427555) (lf 127005338427555)) (node (lf 7047094345) (lf 1080989262948466788) (lf 7047094345) (lf 7047094345)) (node (lf 811091) (lf 7305658328797149446158) (lf 811091) (lf 811091))) (node (node (lf 10403029131) (lf 1035926879402246196) (lf 1153030367398641702) (lf 10403029131)) (node (lf 26941189349391) (lf 9371972905825460846638) (lf 26941189349391) (lf 26941189349391)) (node (lf 1728709) (lf 1022407285433204758) (lf 1728709) (lf 1728709)) (node (lf 2089087) (lf 999887088138846228) (lf 2089087) (lf 2089087))) (node (node (lf 1220629) (lf 131950455947342) (lf 1153049060304551992) (lf 1220629)) (node (lf 103916265447589) (lf 8043699252721969889338) (lf 103916265447589) (lf 103916265447589)) (node (lf 9003074085041039229124) (lf 1044959921408114758) (lf 9003074085041039229124) (lf 9003074085041039229124)) (node (lf 3408159) (lf 7674566193072293806102) (lf 3408159) (lf 3408159))) (node (node (lf 17044242358287) (lf 138547391594616) (lf 17044242358287) (lf 17044242358287)) (node (lf 4228341807) (lf 1035940072535146572) (lf 4228341807) (lf 4228341807)) (node (lf 9224444023323630321834) (lf 8560117989505461846028) (lf 9224444023323630321834) (lf 9224444023323630321834)) (node (lf 3359067) (lf 6789194537325686030362) (lf 3359067) (lf 3359067)))) (node (node (node (lf 1335431) (lf 1080950780913909790) (lf 1153030366995988512) (lf 1335431)) (node (lf 11879653543) (lf 9372026940224896368670) (lf 11879653543) (lf 11879653543)) (node (lf 44535388872717) (lf 1022395190134030348) (lf 44535388872717) (lf 44535388872717)) (node (lf 9224480056518695862450) (lf 7305739393590442262542) (lf 9224480056518695862450) (lf 9224480056518695862450))) (node (node (lf 43433863553039) (lf 102263641784378) (lf 122058408591408) (lf 43433863553039)) (node (lf 131404458762415) (lf 8855274923874838855732) (lf 131404458762415) (lf 131404458762415)) (node (lf 12765696388745191309338) (lf 1022421579755667488) (lf 12765696388745191309338) (lf 12765696388745191309338)) (node (lf 9445881521099197104318) (lf 8560081965106489327636) (lf 9445881521099197104318) (lf 9445881521099197104318))) (node (node (lf 1677910037) (lf 9060679766) (lf 140753059151976) (lf 1677910037)) (node (lf 16577405079) (lf 1080966172667199546) (lf 16577405079) (lf 16577405079)) (node (lf 1908841) (lf 6493893502061884063756) (lf 1908841) (lf 1908841)) (node (lf 3309863) (lf 846773497035620374) (lf 3309863) (lf 3309863))) (node (node (lf 122608365592731) (lf 8412499010814847860766) (lf 122608365592731) (lf 122608365592731)) (node (lf 17114325167) (lf 119854821228622) (lf 17114325167) (lf 17114325167)) (node (lf 2072813) (lf 140752387670028) (lf 2072813) (lf 2072813)) (node (lf 3359079) (lf 855768597770256410) (lf 3359079) (lf 3359079)))) (node (node (node (lf 1351813) (lf 95666437799982) (lf 7674674287159932289060) (lf 1351813)) (node (lf 1433771) (lf 837765193974366254) (lf 1433771) (lf 1433771)) (node (lf 44535523106831) (lf 1022401787338113038) (lf 44535523106831) (lf 44535523106831)) (node (lf 8121147495) (lf 1153025967741452302) (lf 8121147495) (lf 8121147495))) (node (node (lf 2214731791) (lf 112159112151116) (lf 999913478297354288) (lf 2214731791)) (node (lf 7583703057) (lf 1035926877187457076) (lf 7583703057) (lf 7583703057)) (node (lf 139652943790238) (lf 1022413883576811558) (lf 139652943790238) (lf 139652943790238)) (node (lf 3547567) (lf 999903580813508628) (lf 3547567) (lf 3547567))) (node (node (lf 12550660251) (lf 1144034161046044762) (lf 999907982081310788) (lf 12550660251)) (node (lf 8120639541) (lf 9298194943326812946490) (lf 8120639541) (lf 8120639541)) (node (lf 132506789388457) (lf 999881590043754508) (lf 132506789388457) (lf 132506789388457)) (node (lf 3440955) (lf 103364160094230) (lf 3440955) (lf 3440955))) (node (node (lf 1335331) (lf 837756397344473118) (lf 1335331) (lf 1335331)) (node (lf 13356277955) (lf 1135026961187029078) (lf 13356277955) (lf 13356277955)) (node (lf 17114718439) (lf 7305586271203111387150) (lf 17114718439) (lf 17114718439)) (node (lf 3359091) (lf 6789140497428692369440) (lf 3359091) (lf 3359091)))) (node (node (node (lf 598033) (lf 1144009971924451374) (lf 1153035864822644772) (lf 598033)) (node (lf 12685025421) (lf 1035923578652573742) (lf 12685025421) (lf 12685025421)) (node (lf 12396716465226405969936) (lf 1022405086275698708) (lf 12396716465226405969936) (lf 12396716465226405969936)) (node (lf 1007675) (lf 6051207677487115059220) (lf 1007675) (lf 1007675))) (node (node (lf 11879587985) (lf 112158239719431) (lf 999903583229427768) (lf 11879587985)) (node (lf 12148170915) (lf 8855464075059188760628) (lf 12148170915) (lf 12148170915)) (node (lf 811043) (lf 1022431476971077688) (lf 811043) (lf 811043)) (node (lf 3244303) (lf 6789095455934860443670) (lf 3244303) (lf 3244303))) (node (node (lf 10805747853) (lf 126452763656294) (lf 1153049061244076102) (lf 10805747853)) (node (lf 105015911276699) (lf 1026932871938097228) (lf 105015911276699) (lf 105015911276699)) (node (lf 614443) (lf 7231862344203410636812) (lf 614443) (lf 614443)) (node (lf 3440973) (lf 122055857766422) (lf 3440973) (lf 3440973))) (node (node (lf 12148056227) (lf 9298077834343338311710) (lf 12148056227) (lf 12148056227)) (node (lf 47834058006599) (lf 8486529214475047567450) (lf 47834058006599) (lf 47834058006599)) (node (lf 141303419314385) (lf 6493974567954688507918) (lf 141303419314385) (lf 141303419314385)) (node (lf 3441021) (lf 792721501521838112) (lf 3441021) (lf 3441021))))) (node (node (node (node (lf 155659) (lf 837756401169678366) (lf 999903581618815008) (lf 155659)) (node (lf 1384489) (lf 9371927861033094037534) (lf 1384489) (lf 1384489)) (node (lf 5302214723) (lf 1144039658134372452) (lf 5302214723) (lf 5302214723)) (node (lf 2023669) (lf 1153012773601722382) (lf 2023669) (lf 2023669))) (node (node (lf 11476885643) (lf 98964972961844) (lf 140748629180454) (lf 11476885643)) (node (lf 25841409253391) (lf 1080959576134516782) (lf 25841409253391) (lf 25841409253391)) (node (lf 1613973) (lf 1022431474689376278) (lf 1613973) (lf 1613973)) (node (lf 1720444884832075838) (lf 6789140490831622602772) (lf 1720444884832075838) (lf 1720444884832075838))) (node (node (lf 1243022086067363844) (lf 138547391594574) (lf 140750240579646) (lf 1243022086067363844)) (node (lf 6936804533563976614036) (lf 918836586618650682) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 9003074083391570215076) (lf 140752723771472) (lf 9003074083391570215076) (lf 9003074083391570215076)) (node (lf 3211553) (lf 1153009475603660822) (lf 3211553) (lf 3211553))) (node (node (lf 10551816850933027127318) (lf 139646433427463) (lf 10551816850933027127318) (lf 10551816850933027127318)) (node (lf 8523341871) (lf 9298239989218691383372) (lf 8523341871) (lf 8523341871)) (node (lf 7584194637) (lf 855760901188861964) (lf 7584194637) (lf 7584194637)) (node (lf 3490139) (lf 7674638252865355120666) (lf 3490139) (lf 3490139)))) (node (node (node (lf 1597579) (lf 1134993976576671774) (lf 1153035864554209312) (lf 1597579)) (node (lf 12416524453) (lf 6862999539014284247086) (lf 12416524453) (lf 12416524453)) (node (lf 100344827885064449117683724) (lf 1022407284762116108) (lf 100344827885064449117683724) (lf 100344827885064449117683724)) (node (lf 8121131061) (lf 8560117990604973473806) (lf 8121131061) (lf 8121131061))) (node (node (lf 81605370651179753903570950) (lf 1035930175722176517) (lf 855780692398161968) (lf 81605370651179753903570950)) (node (lf 131404458745999) (lf 918833285265195060) (lf 131404458745999) (lf 131404458745999)) (node (lf 122610245001371) (lf 124809469231136) (lf 122610245001371) (lf 122610245001371)) (node (lf 17249050865) (lf 7231952420594004721684) (lf 17249050865) (lf 17249050865))) (node (node (lf 3825410069) (lf 139647037456470) (lf 1153030369009254462) (lf 3825410069)) (node (lf 12819161239) (lf 8486484160886587736122) (lf 12819161239) (lf 12819161239)) (node (lf 62129454243913) (lf 5903624713299868942348) (lf 62129454243913) (lf 62129454243913)) (node (lf 3457327) (lf 792716003963699222) (lf 3457327) (lf 3457327))) (node (node (lf 122608365592719) (lf 9297942726354516951070) (lf 122608365592719) (lf 122608365592719)) (node (lf 4228325425) (lf 125352379449422) (lf 4228325425) (lf 4228325425)) (node (lf 8523751535) (lf 7674512145478718750734) (lf 8523751535) (lf 8523751535)) (node (lf 3506535) (lf 7674728324857902694426) (lf 3506535) (lf 3506535)))) (node (node (node (lf 188423) (lf 1035923578652311557) (lf 103365099618340) (lf 188423)) (node (lf 11745452195) (lf 8855274920576303972398) (lf 11745452195) (lf 11745452195)) (node (lf 12322920480632667160590) (lf 1022418280012775438) (lf 12322920480632667160590) (lf 12322920480632667160590)) (node (lf 7986798679) (lf 891790797719519246) (lf 7986798679) (lf 7986798679))) (node (node (lf 3288473613) (lf 112159246434380) (lf 140749300269104) (lf 3288473613)) (node (lf 16174686383) (lf 1144013269854961716) (lf 16174686383) (lf 16174686383)) (node (lf 17248805073) (lf 1022431475763118118) (lf 17248805073) (lf 17248805073)) (node (lf 3227913) (lf 7674737328758622568468) (lf 3227913) (lf 3227913))) (node (node (lf 12550627467) (lf 1080989262411497477) (lf 8560226106682844512324) (lf 12550627467)) (node (lf 12416622761) (lf 9372026955618059157562) (lf 12416622761) (lf 12416622761)) (node (lf 131957033582760) (lf 6051252709085342334988) (lf 131957033582760) (lf 131957033582760)) (node (lf 3350935) (lf 999903580947726358) (lf 3350935) (lf 3350935))) (node (node (lf 12013838499) (lf 8486340030305348829214) (lf 12013838499) (lf 12013838499)) (node (lf 8338874188302428700867) (lf 1135032458745249878) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 1974385) (lf 8559964868217642598414) (lf 1974385) (lf 1974385)) (node (lf 3539315) (lf 7674584212968361459744) (lf 3539315) (lf 3539315)))) (node (node (node (lf 1187975) (lf 918833288956182580) (lf 6789194543922755797030) (lf 1187975)) (node (lf 15906349221) (lf 1144009971320078382) (lf 15906349221) (lf 15906349221)) (node (lf 131955422757008) (lf 1022418280415428628) (lf 131955422757008) (lf 131955422757008)) (node (lf 2056379) (lf 7010438369321756573716) (lf 2056379) (lf 2056379))) (node (node (lf 1543675923) (lf 1135019264605519879) (lf 999906881764360248) (lf 1543675923)) (node (lf 1466515) (lf 8855473082258443518004) (lf 1466515) (lf 1466515)) (node (lf 1859747) (lf 124808529936464) (lf 1859747) (lf 1859747)) (node (lf 3195157) (lf 693636812161368086) (lf 3195157) (lf 3195157))) (node (node (lf 87971266199692) (lf 1144040758115811430) (lf 1044957173300133968) (lf 87971266199692)) (node (lf 9224218816401005428890) (lf 1135019264605601868) (lf 9224218816401005428890) (lf 9224218816401005428890)) (node (lf 2056429) (lf 6789194529629104635916) (lf 2056429) (lf 2056429)) (node (lf 3457359) (lf 140752387751958) (lf 3457359) (lf 3457359))) (node (node (lf 15369412773) (lf 1026907583170592798) (lf 15369412773) (lf 15369412773)) (node (lf 56630687948871) (lf 1035947769116541018) (lf 56630687948871) (lf 56630687948871)) (node (lf 9445818464107210014896) (lf 7231844330904412749838) (lf 9445818464107210014896) (lf 9445818464107210014896)) (node (lf 3359103) (lf 846777895753285664) (lf 3359103) (lf 3359103))))) (node (node (node (node (lf 548883) (lf 86870344777758) (lf 7674728328156437577760) (lf 548883)) (node (lf 7046766631) (lf 9298185920734395400222) (lf 7046766631) (lf 7046766631)) (node (lf 13758980291) (lf 9372026979807314968678) (lf 13758980291) (lf 13758980291)) (node (lf 2056439) (lf 7231916388498450808846) (lf 2056439) (lf 2056439))) (node (node (lf 1207006482650996740) (lf 1135006071070359604) (lf 7674674293757002055728) (lf 1207006482650996740)) (node (lf 91277957943850287122169870) (lf 1144009971320422446) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 47834326425623) (lf 1022418280818081818) (lf 47834326425623) (lf 47834326425623)) (node (lf 141304358887647) (lf 7231871355800711905300) (lf 141304358887647) (lf 141304358887647))) (node (node (lf 1237015) (lf 119855693643862) (lf 122059079778374) (lf 1237015)) (node (lf 9002857884217955877012) (lf 981886979388588090) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 108203214782563847118798886) (lf 17181687907) (lf 108203214782563847118798886) (lf 108203214782563847118798886)) (node (lf 3178789) (lf 7674584207470803320854) (lf 3178789) (lf 3178789))) (node (node (lf 88521357615247) (lf 1144052852273938439) (lf 88521357615247) (lf 88521357615247)) (node (lf 69823216705567) (lf 9372081008709192351820) (lf 69823216705567) (lf 69823216705567)) (node (lf 16175177957) (lf 1153029266142167052) (lf 16175177957) (lf 16175177957)) (node (lf 3277149) (lf 846777895350632474) (lf 3277149) (lf 3277149)))) (node (node (node (lf 7158066364012550996100) (lf 810743599498428462) (lf 1044957170078908448) (lf 7158066364012550996100)) (node (lf 15637881001) (lf 8412526041208705155118) (lf 15637881001) (lf 15637881001)) (node (lf 114912724033677) (lf 1022421578413490188) (lf 114912724033677) (lf 114912724033677)) (node (lf 16980549861) (lf 122058408312846) (lf 16980549861) (lf 16980549861))) (node (node (lf 96217938927759) (lf 1080966174210916410) (lf 882802290162434096) (lf 96217938927759)) (node (lf 8781505959783715651726) (lf 8486421107193269551156) (lf 8781505959783715651726) (lf 8781505959783715651726)) (node (lf 1126020317460381850) (lf 1022408385884373028) (lf 1126020317460381850) (lf 1126020317460381850)) (node (lf 3219847) (lf 1153022669609173012) (lf 3219847) (lf 3219847))) (node (node (lf 32437673615371) (lf 1080983764853276677) (lf 1153035866567475262) (lf 32437673615371)) (node (lf 855785096216887446) (lf 9371927876426256826426) (lf 855785096216887446) (lf 855785096216887446)) (node (lf 66528037642341) (lf 7010429357724455305228) (lf 66528037642341) (lf 66528037642341)) (node (lf 3424565) (lf 846777895082197014) (lf 3424565) (lf 3424565))) (node (node (lf 8191210140627843104910) (lf 810734799580200990) (lf 8191210140627843104910) (lf 8191210140627843104910)) (node (lf 175926021652528) (lf 131949449314382) (lf 175926021652528) (lf 175926021652528)) (node (lf 7449927759) (lf 5682272792713718054926) (lf 7449927759) (lf 7449927759)) (node (lf 3285391) (lf 8560226083593100328986) (lf 3285391) (lf 3285391)))) (node (node (node (lf 1237127) (lf 1080959577141149742) (lf 855774095328395300) (lf 1237127)) (node (lf 12550758539) (lf 918829986730311726) (lf 12550758539) (lf 12550758539)) (node (lf 44535523155985) (lf 936826794463068174) (lf 44535523155985) (lf 44535523155985)) (node (lf 1693419988264583272) (lf 8560226076996030562318) (lf 1693419988264583272) (lf 1693419988264583272))) (node (node (lf 5436219409) (lf 1035940071326973957) (lf 855787295641944120) (lf 5436219409)) (node (lf 16174686353) (lf 1135006070466068532) (lf 16174686353) (lf 16174686353)) (node (lf 1712289) (lf 936845486160740400) (lf 1712289) (lf 1712289)) (node (lf 3178765) (lf 1153035863748902932) (lf 3178765) (lf 3178765))) (node (node (lf 120409073868947) (lf 125353252028516) (lf 1153049061109858372) (lf 120409073868947)) (node (lf 32439015923739) (lf 112155958034508) (lf 32439015923739) (lf 32439015923739)) (node (lf 1007725) (lf 7231844329804901122060) (lf 1007725) (lf 1007725)) (node (lf 3522881) (lf 891795195766030358) (lf 3522881) (lf 3522881))) (node (node (lf 8338730055520019054755) (lf 9371783745845017919518) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 11953940559313576148996) (lf 1135033558256894038) (lf 11953940559313576148996) (lf 11953940559313576148996)) (node (lf 13577312605488510992432) (lf 7010456380421731205134) (lf 13577312605488510992432) (lf 13577312605488510992432)) (node (lf 3424633) (lf 6494001599448057430048) (lf 3424633) (lf 3424633)))) (node (node (node (lf 1384593) (lf 98965106835508) (lf 1153018272770555942) (lf 1384593)) (node (lf 1062952877965000868) (lf 1135002771931185198) (lf 1062952877965000868) (lf 1062952877965000868)) (node (lf 5839151123) (lf 936830092997951508) (lf 5839151123) (lf 5839151123)) (node (lf 1711436586065756268) (lf 7674539170375017906196) (lf 1711436586065756268) (lf 1711436586065756268))) (node (node (lf 10134659219) (lf 8926183502) (lf 936849883737489464) (lf 10134659219)) (node (lf 31339638579237) (lf 1080962874669400116) (lf 31339638579237) (lf 31339638579237)) (node (lf 107598678076773038304280644) (lf 17181925564) (lf 107598678076773038304280644) (lf 107598678076773038304280644)) (node (lf 3326229) (lf 6051252714582900473878) (lf 3326229) (lf 3326229))) (node (node (lf 103364831641740) (lf 131950456012912) (lf 140753058463836) (lf 103364831641740)) (node (lf 1548475) (lf 9298140910026889052236) (lf 1548475) (lf 1548475)) (node (lf 2056431) (lf 792710506405560332) (lf 2056431) (lf 2056431)) (node (lf 3211601) (lf 7010483408616565243930) (lf 3211601) (lf 3211601))) (node (node (lf 88859811084653856798556166) (lf 1134993975838097438) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 126457193447558) (lf 9298239996915272777818) (lf 126457193447558) (lf 126457193447558)) (node (lf 9445818463007429755056) (lf 999887087736193038) (lf 9445818463007429755056) (lf 9445818463007429755056)) (node (lf 3473791) (lf 828750298540867616) (lf 3473791) (lf 3473791))))) (node (node (node (node (lf 1335429) (lf 981871589245796382) (lf 7674737335355692335136) (lf 1335429)) (node (lf 3825606697) (lf 9298194927933650157598) (lf 3825606697) (lf 3825606697)) (node (lf 14698504331) (lf 1135039055815180400) (lf 14698504331) (lf 14698504331)) (node (lf 2056371) (lf 999895883829346318) (lf 2056371) (lf 2056371))) (node (node (lf 1187981) (lf 1144013270459334708) (lf 1153022671488221232) (lf 1187981)) (node (lf 97318524510351) (lf 837768492509249588) (lf 97318524510351) (lf 97318524510351)) (node (lf 1794139) (lf 1022408385615937568) (lf 1794139) (lf 1794139)) (node (lf 140203773386943) (lf 7010555462912068419604) (lf 140203773386943) (lf 140203773386943))) (node (node (lf 84023517438318590189256710) (lf 131950321729622) (lf 14899707996) (lf 84023517438318590189256710)) (node (lf 12819308711) (lf 1135009369000886330) (lf 12819308711) (lf 12819308711)) (node (lf 9076870068535266394310) (lf 140754334580840) (lf 9076870068535266394310) (lf 9076870068535266394310)) (node (lf 3309861) (lf 7305658333195195957270) (lf 3309861) (lf 3309861))) (node (node (lf 105014032031895) (lf 7527055295275178770462) (lf 105014032031895) (lf 105014032031895)) (node (lf 17114325179) (lf 138546787303502) (lf 17114325179) (lf 17114325179)) (node (lf 16980484325) (lf 8560226075896518934540) (lf 16980484325) (lf 16980484325)) (node (lf 3375461) (lf 999900282681229338) (lf 3375461) (lf 3375461)))) (node (node (node (lf 303109) (lf 918829990421299246) (lf 1153012775078117412) (lf 303109)) (node (lf 3959808043) (lf 9297969756748374245422) (lf 3959808043) (lf 3959808043)) (node (lf 1062963875027697804) (lf 1044959917515800588) (lf 1062963875027697804) (lf 1062963875027697804)) (node (lf 16443547829) (lf 7674701296663068655630) (lf 16443547829) (lf 16443547829))) (node (node (lf 783713206245908614) (lf 1135009369605242938) (lf 7674737344151785357360) (lf 783713206245908614)) (node (lf 3288719401) (lf 9371864822732938641460) (lf 3288719401) (lf 3288719401)) (node (lf 17114587355) (lf 936838890701586468) (lf 17114587355) (lf 17114587355)) (node (lf 3416479) (lf 140750106034196) (lf 3416479) (lf 3416479))) (node (node (lf 10404224882845061103626) (lf 119854821228549) (lf 1044957172092174398) (lf 10404224882845061103626)) (node (lf 1107989974287171734) (lf 9298185936127558189114) (lf 1107989974287171734) (lf 1107989974287171734)) (node (lf 66528037642281) (lf 6051207673089068548108) (lf 66528037642281) (lf 66528037642281)) (node (lf 3227961) (lf 999900282412793878) (lf 3227961) (lf 3227961))) (node (node (lf 2214846481) (lf 810734802398773278) (lf 2214846481) (lf 2214846481)) (node (lf 175925618933792) (lf 139646433427534) (lf 175925618933792) (lf 175925618933792)) (node (lf 7449731119) (lf 6493929531958414721038) (lf 7449731119) (lf 7449731119)) (node (lf 3457393) (lf 1044957169676255258) (lf 3457393) (lf 3457393)))) (node (node (node (lf 204807) (lf 1135002772535476270) (lf 999907979933827108) (lf 204807)) (node (lf 11476967565) (lf 9298077843139431333934) (lf 11476967565) (lf 11476967565)) (node (lf 62127843418129) (lf 140752723230734) (lf 62127843418129) (lf 62127843418129)) (node (lf 1693419988130267192) (lf 1044957168870948878) (lf 1693419988130267192) (lf 1693419988130267192))) (node (node (lf 14026940559) (lf 1080976068271767559) (lf 1044938479991849016) (lf 14026940559)) (node (lf 3959840803) (lf 981883682867068980) (lf 3959840803) (lf 3959840803)) (node (lf 1859683) (lf 140754334122032) (lf 1859683) (lf 1859683)) (node (lf 3293453) (lf 1153049057888632852) (lf 3293453) (lf 3293453))) (node (node (lf 12684894363) (lf 1144039658604183652) (lf 122059078991942) (lf 12684894363)) (node (lf 11585104749883086422042) (lf 112158239735884) (lf 11585104749883086422042) (lf 11585104749883086422042)) (node (lf 909387) (lf 999887087601975308) (lf 909387) (lf 909387)) (node (lf 3293509) (lf 936831192039817238) (lf 3293509) (lf 3293509))) (node (node (lf 88255274414891845003001860) (lf 8412634118803669221406) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 15369543875) (lf 1144046255204073558) (lf 15369543875) (lf 15369543875)) (node (lf 141303419363561) (lf 999883789201260558) (lf 141303419363561) (lf 141303419363561)) (node (lf 3219847) (lf 7010555469509138186272) (lf 3219847) (lf 3219847)))) (node (node (node (lf 1812045835) (lf 1026919677798285319) (lf 855775194840023078) (lf 1812045835)) (node (lf 1062952877964951692) (lf 9298140893534214635566) (lf 1062952877964951692) (lf 1062952877964951692)) (node (lf 1728707) (lf 1044959918052671508) (lf 1728707) (lf 1728707)) (node (lf 1153060609606975724) (lf 7231844334202947633172) (lf 1153060609606975724) (lf 1153060609606975724))) (node (node (lf 14161207443) (lf 125353386082382) (lf 1044936275599786040) (lf 14161207443)) (node (lf 11363716796102272647188) (lf 1144013269855305780) (lf 11363716796102272647188) (lf 11363716796102272647188)) (node (lf 130307766132901) (lf 1044959921273897028) (lf 130307766132901) (lf 130307766132901)) (node (lf 3277079) (lf 846764700942467094) (lf 3277079) (lf 3277079))) (node (node (lf 34636831121435) (lf 1144046255673950320) (lf 34636831121435) (lf 34636831121435)) (node (lf 16980091061) (lf 1026932873280389196) (lf 16980091061) (lf 16980091061)) (node (lf 1859755) (lf 846777894411108364) (lf 1859755) (lf 1859755)) (node (lf 3408215) (lf 999887088541499418) (lf 3408215) (lf 3408215))) (node (node (lf 11745435815) (lf 86869472362526) (lf 11745435815) (lf 11745435815)) (node (lf 5436416071) (lf 9372081016405773746266) (lf 5436416071) (lf 5436416071)) (node (lf 958515) (lf 6789140487533087719438) (lf 958515) (lf 958515)) (node (lf 119855827861509) (lf 882808891795603488) (lf 119855827861509) (lf 119855827861509)))))) (node (node (node (node (node (lf 155655) (lf 783713205641134110) (lf 140750106132512) (lf 155655)) (node (lf 15503515811) (lf 8855419026968287068190) (lf 15503515811) (lf 15503515811)) (node (lf 1663051) (lf 9298240002412830916708) (lf 1663051) (lf 1663051)) (node (lf 811059) (lf 7674593210272011567118) (lf 811059) (lf 811059))) (node (node (lf 10403045515) (lf 1080962875541815348) (lf 999913477626265638) (lf 10403045515)) (node (lf 34637904994343) (lf 8855473078959908634670) (lf 34637904994343) (lf 34637904994343)) (node (lf 1728661) (lf 1022408384944848918) (lf 1728661) (lf 1728661)) (node (lf 1720444884832141422) (lf 8560009907512451268628) (lf 1720444884832141422) (lf 1720444884832141422))) (node (node (lf 1243006692703223812) (lf 8053702661) (lf 936853188714823742) (lf 1243006692703223812)) (node (lf 103916265447573) (lf 8412634134196832010298) (lf 103916265447573) (lf 103916265447573)) (node (lf 9003074085041039229092) (lf 140752723689542) (lf 9003074085041039229092) (lf 9003074085041039229092)) (node (lf 3490079) (lf 720658409925640214) (lf 3490079) (lf 3490079))) (node (node (lf 34636696870935) (lf 138547525812344) (lf 34636696870935) (lf 34636696870935)) (node (lf 4228341791) (lf 9298194953222417596492) (lf 4228341791) (lf 4228341791)) (node (lf 1941613) (lf 1153022669072302092) (lf 1941613) (lf 1941613)) (node (lf 3391835) (lf 846773497304055834) (lf 3391835) (lf 3391835)))) (node (node (node (lf 1597575) (lf 1080950781048127518) (lf 936836689597956128) (lf 1597575)) (node (lf 12416524455) (lf 1134993975838441502) (lf 12416524455) (lf 12416524455)) (node (lf 59929625501773) (lf 1022398488668962828) (lf 59929625501773) (lf 59929625501773)) (node (lf 2007157) (lf 7674674275065304383502) (lf 2007157) (lf 2007157))) (node (node (lf 43432789794827) (lf 981886982408585274) (lf 140750106263600) (lf 43432789794827)) (node (lf 131403519221903) (lf 837768494790950964) (lf 131403519221903) (lf 131403519221903)) (node (lf 104576584816600607743361050) (lf 1022425977802244128) (lf 104576584816600607743361050) (lf 104576584816600607743361050)) (node (lf 9408965512754617893054) (lf 1153018271562596372) (lf 9408965512754617893054) (lf 9408965512754617893054))) (node (node (lf 2214797335) (lf 138547391594582) (lf 1153029269497610302) (lf 2214797335)) (node (lf 12819259559) (lf 102262635151418) (lf 12819259559) (lf 12819259559)) (node (lf 62129454243941) (lf 7674485122781442850828) (lf 62129454243941) (lf 62129454243941)) (node (lf 3326247) (lf 7010555464011580047382) (lf 3326247) (lf 3326247))) (node (node (lf 105014031999119) (lf 8486285987109820284958) (lf 105014031999119) (lf 105014031999119)) (node (lf 17114325151) (lf 1135026961187029070) (lf 17114325151) (lf 17114325151)) (node (lf 1941709) (lf 1153049057351761932) (lf 1941709) (lf 1941709)) (node (lf 3408231) (lf 999903581216161818) (lf 3408231) (lf 3408231)))) (node (node (node (lf 1613957) (lf 95666572017710) (lf 828752497564123172) (lf 1613957)) (node (lf 1400995) (lf 8043618181331607306286) (lf 1400995) (lf 1400995)) (node (lf 12322920481182758551622) (lf 1022407284896333838) (lf 12322920481182758551622) (lf 12322920481182758551622)) (node (lf 8121147479) (lf 7674728318260832927758) (lf 8121147479) (lf 8121147479))) (node (node (lf 3288473615) (lf 112159246368844) (lf 8560226095687728234544) (lf 3288473615)) (node (lf 11216124826914795094032) (lf 1080962874132250676) (lf 11216124826914795094032) (lf 11216124826914795094032)) (node (lf 1827025) (lf 124807187578918) (lf 1827025) (lf 1827025)) (node (lf 3383707) (lf 1153025968144105492) (lf 3383707) (lf 3383707))) (node (node (lf 14698143899) (lf 1144034161180262490) (lf 8560181070686570725444) (lf 14698143899)) (node (lf 8120639529) (lf 9371981919621785370682) (lf 8120639529) (lf 8120639529)) (node (lf 131957033582820) (lf 8559964867118130970636) (lf 131957033582820) (lf 131957033582820)) (node (lf 3473723) (lf 122058408378390) (lf 3473723) (lf 3473723))) (node (node (lf 2617548835) (lf 837756397881344030) (lf 2617548835) (lf 2617548835)) (node (lf 13624713411) (lf 1144034160575987798) (lf 13624713411) (lf 13624713411)) (node (lf 16040911023) (lf 7674521152677973508110) (lf 16040911023) (lf 16040911023)) (node (lf 3391859) (lf 846766900636844064) (lf 3391859) (lf 3391859)))) (node (node (node (lf 598041) (lf 837768495663366196) (lf 1044925280483508260) (lf 598041)) (node (lf 15906349233) (lf 1080959575597367342) (lf 15906349233) (lf 15906349233)) (node (lf 16174948557) (lf 1022407285298987028) (lf 16174948557) (lf 16174948557)) (node (lf 2072827) (lf 6124994653782087483412) (lf 2072827) (lf 2072827))) (node (node (lf 14027202705) (lf 112159246712908) (lf 8560145035292481929272) (lf 14027202705)) (node (lf 12148170899) (lf 1026919679140855860) (lf 12148170899) (lf 12148170899)) (node (lf 1876195) (lf 1044959920468590648) (lf 1876195) (lf 1876195)) (node (lf 3260687) (lf 7010456384819777716246) (lf 3260687) (lf 3260687))) (node (node (lf 12684894357) (lf 126452897874022) (lf 122059750080592) (lf 12684894357)) (node (lf 9224227824150620029098) (lf 1035940071327055948) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 109412288176133264657432618) (lf 7674584201973245181964) (lf 109412288176133264657432618) (lf 109412288176133264657432618)) (node (lf 3457357) (lf 1044917583902113814) (lf 3457357) (lf 3457357))) (node (node (lf 15369281699) (lf 9371864810638310735902) (lf 15369281699) (lf 15369281699)) (node (lf 56630151028807) (lf 8855464095949909688410) (lf 56630151028807) (lf 56630151028807)) (node (lf 141303419314353) (lf 6789122473134578204686) (lf 141303419314353) (lf 141303419314353)) (node (lf 3473789) (lf 999895885037305888) (lf 3473789) (lf 3473789))))) (node (node (node (node (lf 286731) (lf 918821194462494750) (lf 8560145022098342395936) (lf 286731)) (node (lf 2751782949) (lf 8486529181489698734110) (lf 2751782949) (lf 2751782949)) (node (lf 6107553867) (lf 9372081021903331885156) (lf 6107553867) (lf 6107553867)) (node (lf 2007267) (lf 6789194530728616263694) (lf 2007267) (lf 2007267))) (node (node (lf 13624369291) (lf 98964099989511) (lf 140752387883046) (lf 13624369291)) (node (lf 34637770743823) (lf 9298239972726016966702) (lf 34637770743823) (lf 34637770743823)) (node (lf 2007189) (lf 1044959918186889238) (lf 2007189) (lf 2007189)) (node (lf 14093884496544902529086) (lf 7231862348601457147924) (lf 14093884496544902529086) (lf 14093884496544902529086))) (node (node (lf 12147925139) (lf 138547525812302) (lf 936856487249707076) (lf 12147925139)) (node (lf 9002857885867424759972) (lf 9298077849736501100602) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 1892455) (lf 15235530844) (lf 1892455) (lf 1892455)) (node (lf 3244321) (lf 6493992586751244533782) (lf 3244321) (lf 3244321))) (node (node (lf 10551816850933027127310) (lf 139647037456504) (lf 10551816850933027127310) (lf 10551816850933027127310)) (node (lf 8523341855) (lf 9372026965513663807564) (lf 8523341855) (lf 8523341855)) (node (lf 8389501029) (lf 1153025967607234572) (lf 8389501029) (lf 8389501029)) (node (lf 3539291) (lf 999895884634652698) (lf 3539291) (lf 3539291)))) (node (node (node (lf 1335443) (lf 1144001175697211422) (lf 122056528855072) (lf 1335443)) (node (lf 15637749925) (lf 7527082325669036064814) (lf 15637749925) (lf 15637749925)) (node (lf 100344827939109294114947084) (lf 1022408384273760268) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 8389566565) (lf 1153022669206519822) (lf 8389566565) (lf 8389566565))) (node (node (lf 81605370723237347941498886) (lf 1035930177802911802) (lf 999903582692556848) (lf 81605370723237347941498886)) (node (lf 7010555477762724118670) (lf 918833285802065972) (lf 7010555477762724118670) (lf 7010555477762724118670)) (node (lf 1126021967331868874) (lf 138003608764448) (lf 1126021967331868874) (lf 1126021967331868874)) (node (lf 141304291885296) (lf 7674674278363839266836) (lf 141304291885296) (lf 141304291885296))) (node (node (lf 3825475609) (lf 1026940570734198874) (lf 936853182272372798) (lf 3825475609)) (node (lf 16577454247) (lf 8855419042361449857082) (lf 16577454247) (lf 16577454247)) (node (lf 62129454243881) (lf 6051198665889813790732) (lf 62129454243881) (lf 62129454243881)) (node (lf 3522863) (lf 999895884366217238) (lf 3522863) (lf 3522863))) (node (node (lf 7010483411371519295630) (lf 9371729702649489375262) (lf 7010483411371519295630) (lf 7010483411371519295630)) (node (lf 4228325409) (lf 1080990361923141710) (lf 4228325409) (lf 4228325409)) (node (lf 7584211023) (lf 999880490666328078) (lf 7584211023) (lf 7584211023)) (node (lf 3359083) (lf 8560172040397571784730) (lf 3359083) (lf 3359083)))) (node (node (node (lf 319495) (lf 1035923580733145134) (lf 1044938478649671716) (lf 319495)) (node (lf 12550791339) (lf 837765196256067630) (lf 12550791339) (lf 12550791339)) (node (lf 1712209) (lf 124807187382286) (lf 1712209) (lf 1712209)) (node (lf 17114783975) (lf 999907978457432078) (lf 17114783975) (lf 17114783975))) (node (node (lf 5435957261) (lf 981896878013235276) (lf 1044957171152650288) (lf 5435957261)) (node (lf 132503030849705) (lf 1026919677798563892) (lf 132503030849705) (lf 132503030849705)) (node (lf 14966988961) (lf 1044959919260631078) (lf 14966988961) (lf 14966988961)) (node (lf 3260681) (lf 999907978860085268) (lf 3260681) (lf 3260681))) (node (node (lf 14698111115) (lf 1080989263820882020) (lf 1153035866970128452) (lf 14698111115)) (node (lf 12416614568) (lf 1135009369001230394) (lf 12416614568) (lf 12416614568)) (node (lf 131957033566376) (lf 6493974566855176880140) (lf 131957033566376) (lf 131957033566376)) (node (lf 3375425) (lf 8560145016600784257046) (lf 3375425) (lf 3375425))) (node (node (lf 11476983971) (lf 8855274911780210950174) (lf 11476983971) (lf 11476983971)) (node (lf 1613893) (lf 1144039658134208598) (lf 1613893) (lf 1613893)) (node (lf 62129722499121) (lf 1153003977508569102) (lf 62129722499121) (lf 62129722499121)) (node (lf 3252619) (lf 738678305993293856) (lf 3252619) (lf 3252619)))) (node (node (node (lf 1384583) (lf 918833285130780679) (lf 792724800056721446) (lf 1384583)) (node (lf 15906152589) (lf 981880382318886958) (lf 15906152589) (lf 15906152589)) (node (lf 1728595) (lf 124807187431444) (lf 1728595) (lf 1728595)) (node (lf 2072701) (lf 7674521155976508391444) (lf 2072701) (lf 2072701))) (node (node (lf 1812111379) (lf 1135019265344110668) (lf 8560172056890246201400) (lf 1812111379)) (node (lf 12550824099) (lf 1035926878395613236) (lf 12550824099) (lf 12550824099)) (node (lf 1876069) (lf 15235530940) (lf 1876069) (lf 1876069)) (node (lf 3227925) (lf 999883789738131478) (lf 3227925) (lf 3227925))) (node (node (lf 103364831690900) (lf 1144040758250029158) (lf 140752388227152) (lf 103364831690900)) (node (lf 9224227823600260169882) (lf 1144026463994560588) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 1941707) (lf 846773496364531724) (lf 1941707) (lf 1941707)) (node (lf 3490127) (lf 1153049058022850582) (lf 3490127) (lf 3490127))) (node (node (lf 8412526037914533249156) (lf 1035914782559551518) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 98530627489893313900199942) (lf 9298194960918998990938) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 8892402629997261095088) (lf 7305631307199385174030) (lf 8892402629997261095088) (lf 8892402629997261095088)) (node (lf 3383707) (lf 7231952427191074488352) (lf 3383707) (lf 3383707))))) (node (node (node (node (lf 77978150488493595035746308) (lf 86870478995486) (lf 882793494069411872) (lf 77978150488493595035746308)) (node (lf 3288670245) (lf 9371972897029367824414) (lf 3288670245) (lf 3288670245)) (node (lf 14698520779) (lf 1135033558257041510) (lf 14698520779) (lf 14698520779)) (node (lf 2023651) (lf 7305703364793423233038) (lf 2023651) (lf 2023651))) (node (node (lf 9731940491) (lf 1135006070465789959) (lf 828759094633889840) (lf 9731940491)) (node (lf 91277957943850287122137102) (lf 9372080992216517935150) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (node (lf 1540295949585891398) (lf 1022425977399590938) (lf 1540295949585891398) (lf 1540295949585891398)) (node (lf 141304358887615) (lf 7674593213570546450452) (lf 141304358887615) (lf 141304358887615))) (node (node (lf 47830836387863) (lf 119855827861590) (lf 140750777450566) (lf 47830836387863)) (node (lf 9002857885867424645268) (lf 1035930175722340410) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 108203214782563297027211302) (lf 17181728990) (lf 108203214782563297027211302) (lf 108203214782563297027211302)) (node (lf 3195173) (lf 738672808435154966) (lf 3195173) (lf 3195173))) (node (node (lf 88521357582479) (lf 1144052852877934716) (lf 88521357582479) (lf 88521357582479)) (node (lf 69823216607263) (lf 126450683002958) (lf 69823216607263) (lf 69823216607263)) (node (lf 16980517101) (lf 999907978323214348) (lf 16980517101) (lf 16980517101)) (node (lf 3342685) (lf 7010591495007622332442) (lf 3342685) (lf 3342685)))) (node (node (node (lf 1089541) (lf 837765197128482862) (lf 140752387833888) (lf 1089541)) (node (lf 8560118009301034123428) (lf 8486313017503677579310) (lf 8560118009301034123428) (lf 8560118009301034123428)) (node (lf 130306155323533) (lf 1022425976460066828) (lf 130306155323533) (lf 130306155323533)) (node (lf 2072821) (lf 1044938477173276686) (lf 2072821) (lf 2072821))) (node (node (lf 6420178585566483398790) (lf 102262634921989) (lf 999906881227489328) (lf 6420178585566483398790)) (node (lf 8781505959783715618958) (lf 8855355988668131672116) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 68725718605901) (lf 124807187562532) (lf 68725718605901) (lf 68725718605901)) (node (lf 3227907) (lf 103364025876500) (lf 3227907) (lf 3227907))) (node (node (lf 50029859659787) (lf 1080983766262743130) (lf 122058542121022) (lf 50029859659787)) (node (lf 1107989974287270054) (lf 8486529196882861523002) (lf 1107989974287270054) (lf 1107989974287270054)) (node (lf 62129454227529) (lf 7674512144379207122956) (lf 62129454227529) (lf 62129454227529)) (node (lf 3473717) (lf 7231952421693516349462) (lf 3473717) (lf 3473717))) (node (node (lf 8191210140627843072142) (lf 810734800117071902) (lf 8191210140627843072142) (lf 8191210140627843072142)) (node (lf 175926021652512) (lf 1135039055815114830) (lf 175926021652512) (lf 175926021652512)) (node (lf 7449927727) (lf 5903633721598635327502) (lf 7449927727) (lf 7449927727)) (node (lf 3375473) (lf 1153035864151556122) (lf 3375473) (lf 3375473)))) (node (node (node (lf 1368199) (lf 95666438078510) (lf 7674728330355460833316) (lf 1368199)) (node (lf 12685025451) (lf 918829987267182638) (lf 12685025451) (lf 12685025451)) (node (lf 62127843434569) (lf 1022431474152505358) (lf 62127843434569) (lf 62127843434569)) (node (lf 13872496543863466164280) (lf 1153035863346249742) (lf 13872496543863466164280) (lf 13872496543863466164280))) (node (node (lf 9731956877) (lf 1035940073541779532) (lf 936852088934760504) (lf 9731956877)) (node (lf 1080961229026295952) (lf 1144013269855027252) (lf 1080961229026295952) (lf 1080961229026295952)) (node (lf 2105505) (lf 1022431476434206768) (lf 2105505) (lf 2105505)) (node (lf 3195149) (lf 140747421220884) (lf 3195149) (lf 3195149))) (node (node (lf 8043618172539877081226) (lf 125353386246244) (lf 999913479773749318) (lf 8043618172539877081226)) (node (lf 11585104751532957909034) (lf 1026932871938031692) (lf 11585104751532957909034) (lf 11585104751532957909034)) (node (lf 893003) (lf 7305631306099873546252) (lf 893003) (lf 893003)) (node (lf 3547567) (lf 999907978994302998) (lf 3547567) (lf 3547567))) (node (node (lf 1351717) (lf 918821190637289502) (lf 1351717) (lf 1351717)) (node (lf 11953940561512800755716) (lf 1144040757645852758) (lf 11953940561512800755716) (lf 11953940561512800755716)) (node (lf 13577312605488510795824) (lf 7231817309306648477710) (lf 13577312605488510795824) (lf 13577312605488510795824)) (node (lf 3449251) (lf 6789149504627947126816) (lf 3449251) (lf 3449251)))) (node (node (node (lf 92368641507460) (lf 98965106901044) (lf 8560118003799113007142) (lf 92368641507460)) (node (lf 1062946280492531852) (lf 1144009971320143918) (lf 1062946280492531852) (lf 1062946280492531852)) (node (lf 6107586627) (lf 1022431474555158548) (lf 6107586627) (lf 6107586627)) (node (lf 1711436586065756252) (lf 6493974571253223391252) (lf 1711436586065756252) (lf 1711436586065756252))) (node (node (lf 10403094675) (lf 9060401230) (lf 999913478834225208) (lf 10403094675)) (node (lf 31339638464533) (lf 9298239976024551850036) (lf 31339638464533) (lf 31339638464533)) (node (lf 107598678076773038304280612) (lf 936853182742134846) (lf 107598678076773038304280612) (lf 107598678076773038304280612)) (node (lf 3162391) (lf 6125039690877872898070) (lf 3162391) (lf 3162391))) (node (node (lf 1302559) (lf 1135039056419192944) (lf 140753059430504) (lf 1302559)) (node (lf 16980091067) (lf 9371927886321861476428) (lf 16980091067) (lf 16980091067)) (node (lf 1958091) (lf 999895883695128588) (lf 1958091) (lf 1958091)) (node (lf 3244369) (lf 7231844337501482516506) (lf 3244369) (lf 3244369))) (node (node (lf 10847144904496058220550) (lf 1144001175227056158) (lf 10847144904496058220550) (lf 10847144904496058220550)) (node (lf 15436669062) (lf 9372026973210245202010) (lf 15436669062) (lf 15436669062)) (node (lf 974965) (lf 8560009904213916385294) (lf 974965) (lf 974965)) (node (lf 3506559) (lf 999900283083882528) (lf 3506559) (lf 3506559))))) (node (node (node (node (lf 1597573) (lf 1026907585385365534) (lf 891800693324169248) (lf 1597573)) (node (lf 7046832169) (lf 9371981904228622581790) (lf 7046832169) (lf 7046832169)) (node (lf 981896882577490058) (lf 1144046255204139120) (lf 981896882577490058) (lf 981896882577490058)) (node (lf 1859795) (lf 8560081961807954444302) (lf 1859795) (lf 1859795))) (node (node (lf 1679501) (lf 918836583665713157) (lf 882808892869345328) (lf 1679501)) (node (lf 105015240155303) (lf 8043618184630142189620) (lf 105015240155303) (lf 105015240155303)) (node (lf 51133398278171) (lf 1022413883174158368) (lf 51133398278171) (lf 51133398278171)) (node (lf 9445881521099734106334) (lf 7231916391796985692180) (lf 9445881521099734106334) (lf 9445881521099734106334))) (node (node (lf 10256777027746147745798) (lf 131950455947350) (lf 17181409372) (lf 10256777027746147745798)) (node (lf 12819308695) (lf 1144016568389845050) (lf 12819308695) (lf 12819308695)) (node (lf 9076870068535266394278) (lf 5534662810227242549260) (lf 9076870068535266394278) (lf 9076870068535266394278)) (node (lf 3162407) (lf 999890386807996438) (lf 3162407) (lf 3162407))) (node (node (lf 122606218076311) (lf 783713201815928862) (lf 122606218076311) (lf 122606218076311)) (node (lf 140200551866543) (lf 139646433149006) (lf 140200551866543) (lf 140200551866543)) (node (lf 15906676941) (lf 1153035863212032012) (lf 15906676941) (lf 15906676941)) (node (lf 3391845) (lf 8560117997202043240474) (lf 3391845) (lf 3391845)))) (node (node (node (lf 565253) (lf 918829990555516974) (lf 6789194542823244169252) (lf 565253)) (node (lf 3154468875) (lf 9371756733043346669614) (lf 3154468875) (lf 3154468875)) (node (lf 1062962225558880396) (lf 140752723214348) (lf 1062962225558880396) (lf 1062962225558880396)) (node (lf 2007221) (lf 855762000700489742) (lf 2007221) (lf 2007221))) (node (node (lf 783713206178758790) (lf 1135009369739460666) (lf 999907980739133488) (lf 783713206178758790)) (node (lf 3288719377) (lf 98961818501172) (lf 3288719377) (lf 3288719377)) (node (lf 14967070879) (lf 124809469263908) (lf 14967070879) (lf 14967070879)) (node (lf 3449251) (lf 7231979442191768993812) (lf 3449251) (lf 3449251))) (node (node (lf 10404368998033136959498) (lf 119855693889626) (lf 140752388079678) (lf 10404368998033136959498)) (node (lf 1107989973884518550) (lf 9371972912422530613306) (lf 1107989973884518550) (lf 1107989973884518550)) (node (lf 132506789404901) (lf 6493929530858903093260) (lf 132506789404901) (lf 132506789404901)) (node (lf 3309881) (lf 8560117995003019984918) (lf 3309881) (lf 3309881))) (node (node (lf 1297054836638023696) (lf 9297969747952281223198) (lf 1297054836638023696) (lf 1297054836638023696)) (node (lf 1597507) (lf 1144052852273938510) (lf 1597507) (lf 1597507)) (node (lf 16175194343) (lf 6789077437138304417806) (lf 16175194343) (lf 16175194343)) (node (lf 3482023) (lf 140752387784730) (lf 3482023) (lf 3482023)))) (node (node (node (lf 335879) (lf 1135002771930857479) (lf 1153030367264423972) (lf 335879)) (node (lf 12684976269) (lf 9371864819434403758126) (lf 12684976269) (lf 12684976269)) (node (lf 12396576851988690042896) (lf 140754333843470) (lf 12396576851988690042896) (lf 12396576851988690042896)) (node (lf 1024123) (lf 140752387686414) (lf 1024123) (lf 1024123))) (node (node (lf 10805715085) (lf 1080976069815566412) (lf 140750106329144) (lf 10805715085)) (node (lf 3959840787) (lf 9298140896832749518900) (lf 3959840787) (lf 3959840787)) (node (lf 827491) (lf 124807187726392) (lf 827491) (lf 827491)) (node (lf 3326221) (lf 5903651740395191353366) (lf 3326221) (lf 3326221))) (node (node (lf 10403094669) (lf 1144039658738401380) (lf 140750776664134) (lf 10403094669)) (node (lf 94905178124557991190806554) (lf 1135019264605536332) (lf 94905178124557991190806554) (lf 94905178124557991190806554)) (node (lf 909355) (lf 8560009903114404757516) (lf 909355) (lf 909355)) (node (lf 3342661) (lf 999913476552523798) (lf 3342661) (lf 3342661))) (node (node (lf 10773348927598900822020) (lf 8486421095098641645598) (lf 10773348927598900822020) (lf 10773348927598900822020)) (node (lf 15369609413) (lf 138546787582038) (lf 15369609413) (lf 15369609413)) (node (lf 132507191877809) (lf 8559982882616152113166) (lf 132507191877809) (lf 132507191877809)) (node (lf 3375485) (lf 7231916398394055458848) (lf 3375485) (lf 3375485)))) (node (node (node (lf 1812062219) (lf 1026919680147488820) (lf 1153025969352065062) (lf 1812062219)) (node (lf 1433647) (lf 9371927869829187059758) (lf 1433647) (lf 1433647)) (node (lf 1728659) (lf 140752723279892) (lf 1728659) (lf 1728659)) (node (lf 9445872513900345131196) (lf 7305631310497920057364) (lf 9445872513900345131196) (lf 9445872513900345131196))) (node (node (lf 12013756563) (lf 126450682937349) (lf 140749837140024) (lf 12013756563)) (node (lf 11363716797751741415444) (lf 9372080995515052818484) (lf 11363716797751741415444) (lf 11363716797751741415444)) (node (lf 134705812644037) (lf 140752723673156) (lf 134705812644037) (lf 134705812644037)) (node (lf 3293463) (lf 7010483406417541988374) (lf 3293463) (lf 3293463))) (node (node (lf 18144022421519) (lf 1144046255204073479) (lf 18144022421519) (lf 18144022421519)) (node (lf 16980091061) (lf 9298185946023162839116) (lf 16980091061) (lf 16980091061)) (node (lf 2056395) (lf 7231952416195958210572) (lf 2056395) (lf 2056395)) (node (lf 3424599) (lf 1153009475872096282) (lf 3424599) (lf 3424599))) (node (node (lf 127005338443943) (lf 1134993975838162974) (lf 127005338443943) (lf 127005338443943)) (node (lf 7047028807) (lf 1035953266674679908) (lf 7047028807) (lf 7047028807)) (node (lf 974947) (lf 7674584203072756809742) (lf 974947) (lf 974947)) (node (lf 125353386082309) (lf 936852087324147744) (lf 125353386082309) (lf 125353386082309)))))) (node (node (node (node (node (lf 286727) (lf 810734803271188510) (lf 7674701306558673305632) (lf 286727)) (node (lf 15503581351) (lf 981871588239163422) (lf 15503581351) (lf 15503581351)) (node (lf 5302231115) (lf 9372026978707803340900) (lf 5302231115) (lf 5302231115)) (node (lf 679987) (lf 747675609643401230) (lf 679987) (lf 679987))) (node (node (lf 11476787339) (lf 1080962875676033076) (lf 8560226090190170095654) (lf 11476787339)) (node (lf 26941189316623) (lf 1035923579860729902) (lf 26941189316623) (lf 26941189316623)) (node (lf 14161584277) (lf 124807187447830) (lf 14161584277) (lf 14161584277)) (node (lf 14093884496544902529086) (lf 1153009475469443092) (lf 14093884496544902529086) (lf 14093884496544902529086))) (node (node (lf 10182836929063844724740) (lf 8926462030) (lf 104466221858878) (lf 10182836929063844724740)) (node (lf 101716973625493) (lf 8486421110491804434490) (lf 101716973625493) (lf 101716973625493)) (node (lf 8707908163813707907236) (lf 124809469624400) (lf 8707908163813707907236) (lf 8707908163813707907236)) (node (lf 3522847) (lf 999887088273063958) (lf 3522847) (lf 3522847))) (node (node (lf 34636696870927) (lf 139646433427461) (lf 34636696870927) (lf 34636696870927)) (node (lf 8523341883) (lf 9371981929517390020684) (lf 8523341883) (lf 8523341883)) (node (lf 7584194661) (lf 936852085981970444) (lf 7584194661) (lf 7584194661)) (node (lf 3440987) (lf 7010555466210603302938) (lf 3440987) (lf 3440987)))) (node (node (node (lf 1204363) (lf 86870479274014) (lf 999913477223612448) (lf 1204363)) (node (lf 15637749927) (lf 1144001175227400222) (lf 15637749927) (lf 15637749927)) (node (lf 51132727140365) (lf 1022399588180606988) (lf 51132727140365) (lf 51132727140365)) (node (lf 8389599349) (lf 828740402936217614) (lf 8389599349) (lf 8389599349))) (node (node (lf 43433863667727) (lf 1026922978548154426) (lf 7305766433879904206896) (lf 43433863667727)) (node (lf 105015105904783) (lf 9297996781644673400884) (lf 105015105904783) (lf 105015105904783)) (node (lf 12765696388194831515674) (lf 1022431475360464928) (lf 12765696388194831515674) (lf 12765696388194831515674)) (node (lf 17249067261) (lf 846777894947979284) (lf 17249067261) (lf 17249067261))) (node (node (lf 3825410071) (lf 138547525812310) (lf 891817185998585918) (lf 3825410071)) (node (lf 12819259543) (lf 1135009369000951866) (lf 12819259543) (lf 12819259543)) (node (lf 66527500755045) (lf 999877191997177868) (lf 66527500755045) (lf 66527500755045)) (node (lf 3359023) (lf 7231916392896497319958) (lf 3359023) (lf 3359023))) (node (node (lf 122606218043535) (lf 8855220868584682405918) (lf 122606218043535) (lf 122606218043535)) (node (lf 140200551768223) (lf 1144034160575987790) (lf 140200551768223) (lf 140200551768223)) (node (lf 1957999) (lf 5903624714399380570126) (lf 1957999) (lf 1957999)) (node (lf 3424615) (lf 8560145018799807512602) (lf 3424615) (lf 3424615)))) (node (node (node (lf 1105927) (lf 981880385338818606) (lf 8560118002699601379364) (lf 1105927)) (node (lf 1532075) (lf 8412553062806469427246) (lf 1532075) (lf 1532075)) (node (lf 100949364581849158054887438) (lf 1022408384407977998) (lf 100949364581849158054887438) (lf 100949364581849158054887438)) (node (lf 8523800679) (lf 999906878945787918) (lf 8523800679) (lf 8523800679))) (node (node (lf 5435957263) (lf 112155958018053) (lf 1153035865627951152) (lf 5435957263)) (node (lf 11879702697) (lf 98964100202548) (lf 11879702697) (lf 11879702697)) (node (lf 2105567) (lf 1022425978204897318) (lf 2105567) (lf 2105567)) (node (lf 3178761) (lf 7674728321559367811092) (lf 3178761) (lf 3178761))) (node (node (lf 12550627475) (lf 1035953265466703877) (lf 1153030369411907652) (lf 12550627475)) (node (lf 8120639513) (lf 1080966173204283450) (lf 8120639513) (lf 8120639513)) (node (lf 1080992019110461608) (lf 1153003977374351372) (lf 1080992019110461608) (lf 1080992019110461608)) (node (lf 3506491) (lf 140750106050582) (lf 3506491) (lf 3506491))) (node (node (lf 3422871587) (lf 8043618172535514284062) (lf 3422871587) (lf 3422871587)) (node (lf 13624729795) (lf 1080989262411497558) (lf 13624729795) (lf 13624729795)) (node (lf 17114718383) (lf 675618015605342222) (lf 17114718383) (lf 17114718383)) (node (lf 3424627) (lf 7231862355198526914592) (lf 3424627) (lf 3424627)))) (node (node (node (lf 598057) (lf 837768495797583924) (lf 140752387866660) (lf 598057)) (node (lf 15906250893) (lf 95665565319214) (lf 15906250893) (lf 15906250893)) (node (lf 14027432081) (lf 1022408384810631188) (lf 14027432081) (lf 14027432081)) (node (lf 2089211) (lf 6493929535256949604372) (lf 2089211) (lf 2089211))) (node (node (lf 7674638256168252850316) (lf 1135019264605519877) (lf 1153025970560024632) (lf 7674638256168252850316)) (node (lf 1532083) (lf 9298185932829023305780) (lf 1532083) (lf 1532083)) (node (lf 1892579) (lf 140752723574840) (lf 1892579) (lf 1892579)) (node (lf 3326223) (lf 7231817313704694988822) (lf 3326223) (lf 3326223))) (node (node (lf 12684894349) (lf 1135033558256893957) (lf 1044949469739319376) (lf 12684894349)) (node (lf 9224227824150620029082) (lf 1080976068271849548) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 1958125) (lf 8560027917512914272268) (lf 1958125) (lf 1958125)) (node (lf 3408207) (lf 140747555438614) (lf 3408207) (lf 3408207))) (node (node (lf 12148088997) (lf 86867190595614) (lf 12148088997) (lf 12148088997)) (node (lf 47834057990211) (lf 9371972930014716657754) (lf 47834057990211) (lf 47834057990211)) (node (lf 132506789224625) (lf 846764700405596174) (lf 132506789224625) (lf 132506789224625)) (node (lf 3506557) (lf 8560081971703559094304) (lf 3506557) (lf 3506557))))) (node (node (node (node (lf 548875) (lf 86866653331461) (lf 1153025968949411872) (lf 548875)) (node (lf 3288670247) (lf 8855464062964560855070) (lf 3288670247) (lf 3288670247)) (node (lf 6107521091) (lf 1080990362460094566) (lf 6107521091) (lf 6107521091)) (node (lf 2007251) (lf 846773496498749454) (lf 2007251) (lf 2007251))) (node (node (lf 1206973497100812292) (lf 98965107179572) (lf 7010591507102250238000) (lf 1206973497100812292)) (node (lf 34637770711055) (lf 9372026949020989390894) (lf 34637770711055) (lf 34637770711055)) (node (lf 16443285653) (lf 1022407285701640218) (lf 16443285653) (lf 16443285653)) (node (lf 141304358953183) (lf 7674584206371291693076) (lf 141304358953183) (lf 141304358953183))) (node (node (lf 1220755) (lf 139646903238734) (lf 122058945560644) (lf 1220755)) (node (lf 9002857885867424759956) (lf 9371864826031473524794) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 57731273252903) (lf 17181728860) (lf 57731273252903) (lf 57731273252903)) (node (lf 3277089) (lf 6789140491931134230550) (lf 3277089) (lf 3277089))) (node (node (lf 10551816850382935736334) (lf 1144052852273938437) (lf 10551816850382935736334) (lf 10551816850382935736334)) (node (lf 34638576082975) (lf 1135019264605880396) (lf 34638576082975) (lf 34638576082975)) (node (lf 7315693645) (lf 7674728317161321299980) (lf 7315693645) (lf 7315693645)) (node (lf 3195229) (lf 8560081968405024210970) (lf 3195229) (lf 3195229)))) (node (node (node (lf 1597587) (lf 1144001175831429150) (lf 1044923081460252704) (lf 1597587)) (node (lf 12416589993) (lf 810743595673223214) (lf 12416589993) (lf 12416589993)) (node (lf 100344827939107644646129676) (lf 1022413881831981068) (lf 100344827939107644646129676) (lf 100344827939107644646129676)) (node (lf 8389566517) (lf 936852086116188174) (lf 8389566517) (lf 8389566517))) (node (node (lf 87420906365067) (lf 1035930177937129530) (lf 1153025970023153712) (lf 87420906365067)) (node (lf 8781505959783715651750) (lf 8043699249423435006004) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 1126021967331868826) (lf 1044959918857977888) (lf 1126021967331868826) (lf 1126021967331868826)) (node (lf 3162371) (lf 999900282278576148) (lf 3162371) (lf 3162371))) (node (node (lf 1269787) (lf 1035947767908483077) (lf 999913479236878398) (lf 1269787)) (node (lf 16577454231) (lf 981886981401952314) (lf 16577454231) (lf 16577454231)) (node (lf 66527500755017) (lf 6493920523659648335884) (lf 66527500755017) (lf 66527500755017)) (node (lf 3244337) (lf 8560081966206000955414) (lf 3244337) (lf 3244337))) (node (node (lf 8191075032088930599054) (lf 6862999530218191224862) (lf 8191075032088930599054) (lf 8191075032088930599054)) (node (lf 4228259873) (lf 1135033558256894030) (lf 4228259873) (lf 4228259873)) (node (lf 7584210991) (lf 8559955861018387841038) (lf 7584210991) (lf 7584210991)) (node (lf 3391851) (lf 1153030366593335322) (lf 3391851) (lf 3391851)))) (node (node (node (lf 581639) (lf 1035923580867362862) (lf 140750106165284) (lf 581639)) (node (lf 11745452171) (lf 9297996778346138517550) (lf 11745452171) (lf 11745452171)) (node (lf 44535523156041) (lf 855762001170251790) (lf 44535523156041) (lf 44535523156041)) (node (lf 2089207) (lf 1153030365788028942) (lf 2089207) (lf 2089207))) (node (node (lf 3288604689) (lf 1026932874152804428) (lf 140752387964976) (lf 3288604689)) (node (lf 132503030849681) (lf 1080962874132316212) (lf 132503030849681) (lf 132503030849681)) (node (lf 17248805025) (lf 140752723427366) (lf 17248805025) (lf 17248805025)) (node (lf 3293449) (lf 1153030366190682132) (lf 3293449) (lf 3293449))) (node (node (lf 14698373275) (lf 1080989263955099748) (lf 140750642446404) (lf 14698373275)) (node (lf 1531963) (lf 1144016568390189114) (lf 1531963) (lf 1531963)) (node (lf 909421) (lf 6789122472035066576908) (lf 909421) (lf 909421)) (node (lf 3408193) (lf 1153025968278323222) (lf 3408193) (lf 3408193))) (node (node (lf 12013854883) (lf 837756400163045406) (lf 12013854883) (lf 12013854883)) (node (lf 11953832472922519257092) (lf 1080990361923141718) (lf 11953832472922519257092) (lf 11953832472922519257092)) (node (lf 62129454063665) (lf 5903651735997144842254) (lf 62129454063665) (lf 62129454063665)) (node (lf 3375481) (lf 999889287967440928) (lf 3375481) (lf 3375481)))) (node (node (node (lf 1187973) (lf 918833289090400308) (lf 999895885439959078) (lf 1187973)) (node (lf 15906349197) (lf 1080959575597432878) (lf 15906349197) (lf 15906349197)) (node (lf 6107619411) (lf 1022421578950361108) (lf 6107619411) (lf 6107619411)) (node (lf 68727329366109) (lf 999881590580625428) (lf 68727329366109) (lf 68727329366109))) (node (node (lf 5570207763) (lf 1144026464464650316) (lf 1153029269094957112) (lf 5570207763)) (node (lf 12550824083) (lf 9298194940028278063156) (lf 12550824083) (lf 12550824083)) (node (lf 64328477483045) (lf 127558584074344) (lf 64328477483045) (lf 64328477483045)) (node (lf 3277077) (lf 8559982887014198624278) (lf 3277077) (lf 3277077))) (node (node (lf 103364831690892) (lf 131949449314309) (lf 1153049061915164752) (lf 103364831690892)) (node (lf 12685107381) (lf 8412697194487219961932) (lf 12685107381) (lf 12685107381)) (node (lf 1941675) (lf 7231916387398939181068) (lf 1941675) (lf 1941675)) (node (lf 3539279) (lf 6493974574551758274586) (lf 3539279) (lf 3539279))) (node (node (lf 1368103) (lf 1080950779504345118) (lf 1368103) (lf 1368103)) (node (lf 13356253318) (lf 9371981937213971415130) (lf 13356253318) (lf 13356253318)) (node (lf 9445818464107209818288) (lf 7674566188674247294990) (lf 9445818464107209818288) (lf 9445818464107209818288)) (node (lf 3408255) (lf 7305739403486046912544) (lf 3408255) (lf 3408255))))) (node (node (node (node (lf 1138821) (lf 981871586225405957) (lf 999906880153747488) (lf 1138821)) (node (lf 3825541157) (lf 8855473070163815612446) (lf 3825541157) (lf 3825541157)) (node (lf 13758980235) (lf 1144040757646000230) (lf 13758980235) (lf 13758980235)) (node (lf 2023635) (lf 7674638246268285353998) (lf 2023635) (lf 2023635))) (node (node (lf 1155211) (lf 1135006071204577332) (lf 999900284157624368) (lf 1155211)) (node (lf 91277957943849737030778894) (lf 7527109350565335220276) (lf 91277957943849737030778894) (lf 91277957943849737030778894)) (node (lf 1540295949585891350) (lf 1022431474957811738) (lf 1540295949585891350) (lf 1540295949585891350)) (node (lf 141304358756543) (lf 6789194534027151147028) (lf 141304358756543) (lf 141304358756543))) (node (node (lf 47830836371475) (lf 125353386082390) (lf 122059750867024) (lf 47830836371475)) (node (lf 12819308723) (lf 1080966172667134010) (lf 12819308723) (lf 12819308723)) (node (lf 128108608413863) (lf 17181925598) (lf 128108608413863) (lf 128108608413863)) (node (lf 3227941) (lf 8560027923010472411158) (lf 3227941) (lf 3227941))) (node (node (lf 122608365609119) (lf 6641611579735509680158) (lf 122608365609119) (lf 122608365609119)) (node (lf 12819325103) (lf 131948912230478) (lf 12819325103) (lf 12819325103)) (node (lf 16175177933) (lf 1153030365653811212) (lf 16175177933) (lf 16175177933)) (node (lf 3318163) (lf 7231952423892539605018) (lf 3318163) (lf 3318163)))) (node (node (node (lf 106501) (lf 837765197262700590) (lf 1153049058693939232) (lf 106501)) (node (lf 1400875) (lf 8855247898978539700270) (lf 1400875) (lf 1400875)) (node (lf 1062963875027697860) (lf 1022431474018287628) (lf 1062963875027697860) (lf 1062963875027697860)) (node (lf 16980549813) (lf 140750105985038) (lf 16980549813) (lf 16980549813))) (node (node (lf 711647915559436422) (lf 102263507845178) (lf 8560172052492199690288) (lf 711647915559436422)) (node (lf 8781505959233624260750) (lf 918833288083767348) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 191321265094732) (lf 936838889090973732) (lf 191321265094732) (lf 191321265094732)) (node (lf 3260675) (lf 122058408362004) (lf 3260675) (lf 3260675))) (node (node (lf 50031738740763) (lf 1080983764853276679) (lf 1044939574134669374) (lf 50031738740763)) (node (lf 1107989974287270038) (lf 8855464078357723643962) (lf 1107989974287270038) (lf 1107989974287270038)) (node (lf 62129454227497) (lf 5682272791614206427148) (lf 62129454227497) (lf 62129454227497)) (node (lf 3522869) (lf 7674674279463350894614) (lf 3522869) (lf 3522869))) (node (node (lf 1318945) (lf 8043591150937750011934) (lf 1318945) (lf 1318945)) (node (lf 175926021586976) (lf 1144046255204073550) (lf 175926021586976) (lf 175926021586976)) (node (lf 8523735119) (lf 6051207674188580175886) (lf 8523735119) (lf 8523735119)) (node (lf 3408241) (lf 122056126201882) (lf 3408241) (lf 3408241)))) (node (node (node (lf 1630343) (lf 95666572296238) (lf 1153029267752779812) (lf 1630343)) (node (lf 11879669901) (lf 8855355985369596788782) (lf 11879669901) (lf 11879669901)) (node (lf 62127843434513) (lf 122055320952846) (lf 62127843434513) (lf 62127843434513)) (node (lf 1693419988264583224) (lf 122055320895502) (lf 1693419988264583224) (lf 1693419988264583224))) (node (node (lf 10805715087) (lf 1080976068271767557) (lf 103366441795640) (lf 10805715087)) (node (lf 1466419) (lf 8412697181293080428596) (lf 1466419) (lf 1466419)) (node (lf 17248690337) (lf 1044959919931719728) (lf 17248690337) (lf 17248690337)) (node (lf 3244301) (lf 1044957169273602068) (lf 3244301) (lf 3244301))) (node (node (lf 10805797013) (lf 1135032459349426276) (lf 8560226107782356140102) (lf 10805797013)) (node (lf 11585104751532957909018) (lf 1035940071326990412) (lf 11585104751532957909018) (lf 11585104751532957909018)) (node (lf 892971) (lf 7674566187574735667212) (lf 892971) (lf 892971)) (node (lf 3195205) (lf 8560181045397803286550) (lf 3195205) (lf 3195205))) (node (node (lf 10773132748219717271556) (lf 918821191174160414) (lf 10773132748219717271556) (lf 10773132748219717271556)) (node (lf 13758931139) (lf 131949449314390) (lf 13758931139) (lf 13758931139)) (node (lf 13577312605488242360368) (lf 7305604285601620901902) (lf 13577312605488242360368) (lf 13577312605488242360368)) (node (lf 3539321) (lf 8560036935707285307424) (lf 3539321) (lf 3539321)))) (node (node (node (lf 1138699) (lf 981883683873701940) (lf 1153022670817132582) (lf 1138699)) (node (lf 1062952877965000844) (lf 8855419035764380090414) (lf 1062952877965000844) (lf 1062952877965000844)) (node (lf 6107586579) (lf 124804502618132) (lf 6107586579) (lf 6107586579)) (node (lf 1711436586065690716) (lf 6789122476433113088020) (lf 1711436586065690716) (lf 1711436586065690716))) (node (node (lf 10403111059) (lf 119855827861582) (lf 8560226100085774745656) (lf 10403111059)) (node (lf 11363716797751741530148) (lf 9372026952319524274228) (lf 11363716797751741530148) (lf 11363716797751741530148)) (node (lf 107598678076771388835266596) (lf 1022431477776384068) (lf 107598678076771388835266596) (lf 107598678076771388835266596)) (node (lf 3211543) (lf 6493974572352735019030) (lf 3211543) (lf 3211543))) (node (node (lf 18144022454295) (lf 1135039056553410672) (lf 18144022454295) (lf 18144022454295)) (node (lf 16980091067) (lf 8486529206778466173004) (lf 16980091067) (lf 16980091067)) (node (lf 1958059) (lf 8560081960708442816524) (lf 1958059) (lf 1958059)) (node (lf 3260753) (lf 7305631313796454940698) (lf 3260753) (lf 3260753))) (node (node (lf 10847144907794593103878) (lf 981871586225864734) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 126457193447558) (lf 1135026961187274842) (lf 126457193447558) (lf 126457193447558)) (node (lf 958563) (lf 1153009475066789902) (lf 958563) (lf 958563)) (node (lf 3539327) (lf 8560118000500578123808) (lf 3539327) (lf 3539327))))) (node (node (node (node (lf 1138823) (lf 1026907585519583262) (lf 999907979665391648) (lf 1138823)) (node (lf 7046897705) (lf 1080950780041494558) (lf 7046897705) (lf 7046897705)) (node (lf 1679437) (lf 9372081028500401651824) (lf 1679437) (lf 1679437)) (node (lf 1859763) (lf 1153018271159943182) (lf 1859763) (lf 1859763))) (node (node (lf 1171471) (lf 918836587625283642) (lf 936852088397889584) (lf 1171471)) (node (lf 97318524477583) (lf 8412553066105004310580) (lf 97318524477583) (lf 97318524477583)) (node (lf 12765696388745191374922) (lf 1022418281220735008) (lf 12765696388745191374922) (lf 12765696388745191374922)) (node (lf 9445881521099734106302) (lf 7674638249566820237332) (lf 9445881521099734106302) (lf 9445881521099734106302))) (node (node (lf 10671546515) (lf 8053768197) (lf 127558248530024) (lf 10671546515)) (node (lf 16577454265) (lf 981886979388653626) (lf 16577454265) (lf 16577454265)) (node (lf 8781695141208057757862) (lf 5682236762817187397644) (lf 8781695141208057757862) (lf 8781695141208057757862)) (node (lf 3211559) (lf 1153012774138593302) (lf 3211559) (lf 3211559))) (node (node (lf 105014032031887) (lf 783713202352799774) (lf 105014032031887) (lf 105014032031887)) (node (lf 140200551866527) (lf 1035947767908483150) (lf 140200551866527) (lf 140200551866527)) (node (lf 1941733) (lf 140746884349964) (lf 1941733) (lf 1941733)) (node (lf 3424613) (lf 1153022670011826202) (lf 3424613) (lf 3424613)))) (node (node (node (lf 1155205) (lf 95666437734446) (lf 7674638258362913259556) (lf 1155205)) (node (lf 3959775267) (lf 7527109347266800336942) (lf 3959775267) (lf 3959775267)) (node (lf 1062963875027648652) (lf 1022398488803180558) (lf 1062963875027648652) (lf 1062963875027648652)) (node (lf 2023543) (lf 999903580410855438) (lf 2023543) (lf 2023543))) (node (node (lf 1187857) (lf 1144016568860000314) (lf 1153030368069730352) (lf 1187857)) (node (lf 7583703087) (lf 981883680853704756) (lf 7583703087) (lf 7583703087)) (node (lf 17114587295) (lf 1044959919126413348) (lf 17114587295) (lf 17114587295)) (node (lf 3482023) (lf 7674701299961603538964) (lf 3482023) (lf 3482023))) (node (node (lf 10671579283) (lf 119855828107354) (lf 1153049060707205182) (lf 10671579283)) (node (lf 1515577) (lf 8855473085556978401338) (lf 1515577) (lf 1515577)) (node (lf 128108608659625) (lf 6789077436038792790028) (lf 128108608659625) (lf 128108608659625)) (node (lf 3359035) (lf 1153022669743390742) (lf 3359035) (lf 3359035))) (node (node (lf 1319071) (lf 9371756724247253647390) (lf 1319071) (lf 1319071)) (node (lf 4765294659) (lf 1080983764853276758) (lf 4765294659) (lf 4765294659)) (node (lf 17114734831) (lf 7010438366023221690382) (lf 17114734831) (lf 17114734831)) (node (lf 3506545) (lf 1153049058291286042) (lf 3506545) (lf 3506545)))) (node (node (node (lf 204817) (lf 1135002772669693998) (lf 999913477492047908) (lf 204817)) (node (lf 12685025445) (lf 95663283617838) (lf 12685025445) (lf 12685025445)) (node (lf 101553901283135817486237712) (lf 1022399588717477908) (lf 101553901283135817486237712) (lf 101553901283135817486237712)) (node (lf 1040507) (lf 1153049057485979662) (lf 1040507) (lf 1040507))) (node (node (lf 11879456909) (lf 112158239719429) (lf 7674701319752812838968) (lf 11879456909)) (node (lf 1482931) (lf 9371927873127721943092) (lf 1482931) (lf 1482931)) (node (lf 843875) (lf 1022425979412856888) (lf 843875) (lf 843875)) (node (lf 3162383) (lf 6051225692985136201750) (lf 3162383) (lf 3162383))) (node (node (lf 12684845205) (lf 1080990361923141637) (lf 1044957172629045318) (lf 12684845205)) (node (lf 105016045559987) (lf 1144026463994495052) (lf 105016045559987) (lf 105016045559987)) (node (lf 811083) (lf 1153009474932572172) (lf 811083) (lf 811083)) (node (lf 3260743) (lf 8560226081394077073430) (lf 3260743) (lf 3260743))) (node (node (lf 10773348927599102173188) (lf 8855355976573503766558) (lf 10773348927599102173188) (lf 10773348927599102173188)) (node (lf 1026932878448541828) (lf 139646433427542) (lf 1026932878448541828) (lf 1026932878448541828)) (node (lf 132507057856721) (lf 1153006176531857422) (lf 132507057856721) (lf 132507057856721)) (node (lf 3391869) (lf 7305703374689027883040) (lf 3391869) (lf 3391869)))) (node (node (node (lf 5033385995) (lf 1035926877187244037) (lf 7674737338654227218470) (lf 5033385995)) (node (lf 26941189349415) (lf 8855464071760653877294) (lf 26941189349415) (lf 26941189349415)) (node (lf 14698569923) (lf 1022401787874983958) (lf 14698569923) (lf 14698569923)) (node (lf 1153060609606910140) (lf 7674566191972782178324) (lf 1153060609606910140) (lf 1153060609606910140))) (node (node (lf 14161240211) (lf 126452897726542) (lf 1044957171689521208) (lf 14161240211)) (node (lf 101716973740197) (lf 918836583800078394) (lf 101716973740197) (lf 101716973740197)) (node (lf 128108474179749) (lf 1022431477910601798) (lf 128108474179749) (lf 128108474179749)) (node (lf 3162395) (lf 7231844335302459260950) (lf 3162395) (lf 3162395))) (node (node (lf 34636831121431) (lf 1144046255808168048) (lf 34636831121431) (lf 34636831121431)) (node (lf 2072765) (lf 9371972922318135263308) (lf 2072765) (lf 2072765)) (node (lf 2056363) (lf 7674674273965792755724) (lf 2056363) (lf 2056363)) (node (lf 3473751) (lf 7674584209669826576410) (lf 3473751) (lf 3473751))) (node (node (lf 15503532199) (lf 1144001175227121694) (lf 15503532199) (lf 15503532199)) (node (lf 5436416069) (lf 9298194966416557129828) (lf 5436416069) (lf 5436416069)) (node (lf 974931) (lf 8560027918612425900046) (lf 974931) (lf 974931)) (node (lf 126452897726469) (lf 103364831182880) (lf 126452897726469) (lf 126452897726469)))))))
set_option maxRecDepth 524288 in
private def p32680 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x1eda91ed1830f6948ee3f687b4a46f48dc91cc5a315f148de204865f246548d61ba8680a4671fbc35d87850fd61b143ee84b50ce217e424f5231840e28e2917c5ab245b197c343521385ce19ac1cc824d2425486627286330b36141290ac3990e57091c173866b24250a46272859f23cd05460a8829115f61cac2b381510442486457c82230aee48542c88ab7244b027413a521da41a1faa90ac5670ae20544113822124322be4349829115f6485432e85a70d0e1d063f5872d8d8a1f7433946938c4a18b42828ae48523486457c8151044a088c0f785c315da171c51c85bf15e62b1c2bb8573111e193c1488381057e0e0c1c48aa513760b9c1b68337033a2b441fa83eb21790a462df8af30b12171c51c85a7057e0a44552839b215e1a4c85646c38d861cb2148c65d04760a4439387290d8a1aec3ee87410ce617ec1aa52198ace15dc0a8837f23dd485632381ff15d91cae1c581fb1471080e3ea87a6839f08ec148415183de48540e481511472080c2e085c7039e2bea2e4d2190a25073e5798aed0c8e137c2d386850fe21af43d385130a4a2b9431c921c82a3054456d8661242a073c0e485a70aee15cc0f785c915f6170c5638aed081a1cac34d922d244a08ec552837306c9489626f9225231b46342b2522d8b7e2bcc2e185890b0e2be457286332439489626f87a515a2192c911c3eb0a291cae90a8029039e054456d827d0b922bec44785c315da2b1c2d381ef0e5626ec05e80a7071238fc34a8e5c8e57193c26f8ac7074a1cac0898ad10c960fac23785150932481e3d487bd0efd1cae1a683368b931724563468d81be0b522e4c15115b648540e781c903de17243468af28d7f15943c487bd0f611a362de8aed0c8e19842d385770ae6159c911827305720e2c34692070fe6029c35f89bb0e560a4411d8aa507320d92911c64709be19841b98aa50722488a2e4c68304fa48542e582050b91488604e827882a348540a8820515d905460a8864b15a148762b8856724390546286815124422b942a59224a443488457c815115e6137c2d381ef0a4a18b4289922b8f461b143ee92298b12489e32e8672a44b48540e485710ace18e42824151a4422be432e84df242a073c2d381ef0b8216fc51c8afb158e0544911c68d0fe21af43d392230a29488626f81ef0b4e48540e792210a2a2b1c911c3eb15a105462bb857302a148863d386bd0fe248820a8c381072a0e444dd8aa502a20db2910c5a70aea15cc2b8856708f218d431184ad0cf61a3c57d86858cbe1a1290ec54b0a09485656892150b8a2bb42e38afb0c8e197c26f8ac70b4e07bc1f5921ca433197c90c521f8c6a19ea90ec51524331e9c35e87f10d094856447820914724854568521785ce484a90ac5c315f6197c56385bd15e6169c0f78649242a0e0434687f30d7e1cac90c89bb014e485a90cc3810732487290ac5c315f6192432f85bd15e6169c0f7921505ce2a9411d83910d1a1fcc35f872b243148562e18afb0c922b1c2de8af30b4e48544dd80a7072a485e15f9206a42b170c57d86490cbe16f457985a7242a1a343f787f30d761afc3c2872b242e4876552921b8476486615f8290a42f2b1c2e18afb0cbe15dc2b9836d02a204bc56d846f081a129a90ac5770ae60e44552921382860db2908c4a10cee483e3c1920d8fda1f72903c65f0d1a481c14a520b8f7a1caa904c65f04760e4414b868d240f1cac3de87f2a40b02f40138120a4071afc3f9868aa4031ecc36651ff85d6188c07d8336a3fb0f0c1f84315808608840e481ec86170c2c3088314a3f71bac8fcc7db0e1547de1708364a2f319448bc51f5a3ea3f6410f8fe6a3eb086c10e8ff6a3e7010403a51f18c7a0c3a8f5c05723d547be111822104e547a68f4901907fe40a2808d01107f60fe48095011a0360ffc80851eda3da40841fc9018a3db0ff42009010a3d70f1c1f751e98806100480951e78cd6091c2c151df8486477a8f2c055044a01d273cc15d02c239e28f1c2430b4a478620a8582a3bf171415851dd80ae01d28edd0370b9e40aa8ecc4e70cce193431147158fb61c528ebc00d0002075a8eac65d0e7e1d1c36286c10fba1e2c8e9c4a1094617e42aa8678831b0e3c053818ca3a3181c25251cfa39a19e43ee86c50e7e1f0c1aa85610c1147362a885570c120d543e387d50e85472e3f6873ea3931aec3f751c58c6a47128e3c6650d0147162d1866506fe1a02281c4e50a05470e23c84aea38319a420a84b2a37f04440b651bd8cbe16dc20686850bfe127a8ddc5a1230146e63fb83b70ea71b0c3a951b7826e0d728dac5a30d0146ce33b855706a946c60f591af89ca0f7428551ad8cd6091c1b551ab8cd646a61738364a34f197c8d351a18cbe468436287dd233a1d0435d87ef234f1a2434585f50a9e19ca8cec3570bf646728d2c7ef23471f843a051a18cbe1cfc3f583570c021a228cfc2d906a919f62d186350cf946761ac85570ce5466e32f87830f0a1b1435d87dd0fde19c42a78684a333091c1b45197826e08ec250860706b94656335812f2327091c8c8c373231f0b9c1b5518d8fc21eba8c5c6270b2219ca8c4c62b0686195a8c3c661026e0d628c2c74d23071fb43f551818c6a1a028bfc4b30c420daa8bec479096545ee259847f090200ca8bcc4e70b8a081c29043f7878e0fda8bbc64f0d49) (ReplayFast.packedGroup 6 0x15ac2b391810b462be433887dd0fda1cfc3c191d1137612fc901c3a522ed47463318385026e0a441ab856323a148062b5856722ed19c633185850ce218b42cf8ae4a31f04dc25151818d4e463a148c385230d0546900815115f22b6c8c0856d24022be432e815115b616142b38ac7081a2b442378291241e127a900c25315f6474e353926882a3094c57d84bb02a11aee26f922284a72b1c2db82530f0a1aec3f79270a353191c2d88684a323081c158517f81b202da250c5790c3a12ca1b4c3eb0a21094e1b98253025e197c0a78adb24c2129c2378ad084a7094c51c824d0cd60e5c1b44375845e0d32129c37322fe495c33584a104a645fc097838b0b72197c8e9868a84a7094c1ba918f95f2460625a86c58b4a2ada1bac5a304a719ac129918115f1094e1c58375137645fc25a8ab7231e094c09785b90cbe1a2c3f587ef0d8a1aec3cd8785013a12d455b843b087e10141e683dd094e2b942fc8603244216340ea84f6a31f16e432f918f24061daa129d17f02a2223c445856f0b020944129919115f212d455b814700660f5c2628436a32315bc935518f889a2b1c20680a7089145fe335918ea2fb10548be47af8cd61ebc1b5917f05da0bbc8d446ff8fb21bfa8bdd20100d11ebe335858104a2094c8bd43758f5e1fbc35d878507320b9c32f81510cd612f45638adb15a2103423784a7025e0dd239dc7cd0e751ebe2dc927086eb091c1b6415186ea05442bb866b23211ace116854a86eb0dd40a88143029626ec3d78afb0d660d841c6913c8f5f26ec44785c714722b1c05e80a71cb91ace1ba912082a305441cb837502a20934335913d24c6485c4dd4151a51a2bec51c81510d651af63d787e10ecd1ace1ba838b227905461cc928d15f628e42dc91c315b61acc93887f10d7a1df4947928d15f616e48e18adb24e21fc435e877d06ea0b9c568846f0c924a448468151158d4a46568811303de0ce424a81ef1a2a0f842908aed0a1e0d341199174a51f2b4432487388e7b1e5c39e473988de125a359cad113760dd4444832f063e0cb48808f6b211a084408a83490e721acc375810b1db244841b081651f7a05dc81a528d86ea19ac945c64f0d394a262cb85e8a50f18641b252858b561a123d8c7b10ac94a0e2df869ca5031704157527f88f212b28e1c14f238549f61f58e4ca4f70fac8b052798cba19243445263a4c60e343278afaa4c70e341c48afb24c628e21bac37515b6053c1ba91c315b51f7e35d87dea4ef11442ea51c38cd6470a1bad19506e9464e3359192a4eb1664232843aa4671984204859124654966126858286eb0dcc1ba521187ba10da31ac66d0d590dd63358375094318d457c437586ea484425081b70cda12d43568ab708ca165c04e927502e548460db86a90d4e484457c9259048e446c25a8ab7013a488413b817304520b542339275891610fa92cc66b0ace15bc93a925886eb0dd41b992771376484451c83890736135480552758cd618643488364a42319ac126839d0b8e0d9430c86a4a377169490843758cd646ec57c83750c6949ae3359180a3772bec8dd86610cda12d43568ab724ee26ec1c69275237249aa93ac59724e949de0a181bf1ef549d615c9273848e0dcc908c09d04ed46ee8dd8af909421aa457985890cc22b442379210a48b1fb43c144a1a3762be48e9866115f612843c186c50fba49c42a786768943198425184a10ab649128ddc6610cd61a9c3558afb15e616ac93887ef0d761e14251840923762ada938c68524df1924568526d8cbe1a2a935d267158d49a61bb866b0cf946d61bb866b0c6b18d48da51bb86ee46ea933c5b70d15463e123918ea4cb1f7c3f0874ea3a719743f587ef0d8a1aec3ee878523a5498e2e386a4a4c31034563525f8286491e1cc866b248d0d9e33582e707320d9a92ec47b08fa00ca92dd20d0e4d49661cd86a4852319c4316829115c9495e0a78adaa4ab4874929c65f0c8e16c4343451589be1452927c39d0d3d492e1d1869ea46b089c1108504a3df139c27582088f171b143d6856482a715943ee87ed0f5905460a98af30cd60544447923506e6091c148859923de0c542c1827309ce13ac16582088d831b043c5523595b615b42c09235005200c40e4924b083948d62b6866b249e2adc9288af90c6a48d2928c591246312d4918524f8b02223c445924d05de19ac0a3810f08fa0db41958100a463197c8e48671237b1f7436287830fd646f28e4c40d0b6e197c2fa85f90d0a1a4c24f44db8fc21e120a9c37323922be42c4815109b60c540e48291048e16ac1738152a353106c9274153880a197c335888f11160dac04691a902a62b6c919814724622ada0a9c08d02a6493e20c8032a49b105c918c4130065472626d83150d030dd4319859f0cd61a02349d1c90f09136e123924d156e162c2d5815103de136c349829123ce2b942d18af90c5a197c33987df239248c2349c1ef09b6493455b858b158e11442d5865f0ada48c43f586c50f6a1f742e885d50a460ae413983750d262be2926c5a524970dcc91045c98a4a144a26dc5ab09b613942738ae515da191c29285c8a493080c3f8524785ce0db28d4c65f0cd646a434552458bfe1a12921c4e909d600ca918c65f0d0a1a2c323838b24622bb2920c6490d091d963de8764a3530e048d446938d2619ca91fc7df0fc2)) (q (ReplayFast.packedGroup 6 0x1ecc3bb47598f661d7a35ac7cd0d691d563e687588e431f3439046ed8f9a1bb239bc7550e6d1c1e3aa87068f031e643c047058f321c123d8c7bd0f611e7e3de87ba8f2f1f543e947338faa1cca3cac7d50f3d1d2e3a587948ebb1d2c3ae47798e961de23b0c74b0ec11c8e3cb87228e371e5c38d46b18fb61ac23c7c7db0f1d1d5e3ed87568e031f6c38046af8fb21aba38ec7d90e3918263e586088da31f2430446cf8f861822034c6d100d11b2636780688d8f1b2403446b78d8e01a200ac6b700291ae635c80148d6b1ad400a46b18d6200522e4c5a909be1722973c393026e0d5c303865f06b2158c300855d245a1e163f787e10f0a129a933c65f24cd0d56331835486bb198c1ae43578cc60d5a1adc66306b519e632e86788cef197433b518b8cba462a251c6610945129e33084a6893f198424f44a58cc2129227ac4dd09e913de26e84f6a59b014497352b38cce4aca8bfc05122fd4abe27392aea4e7169493952838b2e4b3291dc057247546663359198a4c3090c930467d8cce4a0a332c6650cf948d62729234a3fb015c8fe52f98b6e49028fbc66b23ed082602a820887e3015c1f843ef80ae0fba1fac05707e90fde02b83f68d43199c350469f8cce1a7a351c6670d451a76333869c8d4b199c35251778cce45da258c669096112be33484ae86db19ac1b644ad8cd212b2259c669096549fe334927e83a713ac0e943cb89d20f2a05cc051017102f602880bc8a43139c290412180a6048205dc051017502d602880b4816f014405b450589ca1412284c4e50a11147e273851e8a3b139c28e451b89ce146a0f6c04303d90f7e02283de86cb19ac1b2436b8cd60daa283c4e50a0d142e272850a8cff199433f467b8cca19ea974c05125d14b8e32e92e2a5c31974970517d8cd245f296ac04325a94afe2cc92be894319a425051ef80aa47ba357c6af002949ae069926aa5ef0ec481b526b87f649aa97ac0b5010e4bce0448582a5e3397c0bc8fbe87e70fcc27483c90c454bbe80290dd07624292976c4bb08394bae2d88512a5d3036c973c089016d4b96126839705654b8e330866316614b86330865f17f54b7e88092dd876240d296dc6470c922f4a83ece43050e41f27e6d01509e23f3296cc24706e6056413b4fcf9f9e3a0c17a8ff4a5af39fc6d384431cf94b56036802303d93b367688dad08863b32969cdeb1dfe060c7ba4f799ef23c140c18df08e5b197439646738cba19ca968c62d0b1a489a967d04f1d760bd486e52cd807e0114232843ea59700fc02182788ceb197433a519f8476467a906c2550b051fae1cd92b28ce719cc90687ea8ed71ef43b5473f87160e1c41a472d8e5a1cfa964c7e90ea60eca92ac65d24aa19ca963c15502d54b1616c82f6a58709d42c0843ca54f00fc02192a6a5830b841b88312a57f00fc02182cb048609d295ec66304760d5414992bba4161d12393c7ed0e4d4ae61068ccca53f4a7c03452b785360a841b652b580d24a7c04952a7848e4a9a959c5bf0d3d4ac601f80430bd615dc13a52af8b7a1472824d103209213c487752ada3961d32955c47909211e9e3d387d50ed14aa61738334a54f0dcc13c52a5807e011421e47a18f7a1e8236fc0490fb21b7c05552a38b621442365c7cd0d9601a2388c779037a1d2c388526b88c249ac034527180d249c40eb51f98c5a163426e831103aa47e427a52a18f3e1f543f152938dbe1f6438481bc853b0a7410446f58fb21bd23e2c7e10f8a1822366c6cd00d11be60de92930df11bae3ed86eaa53f4a3436451f98f3e1f543f186728dab47e436a5291870e4a4294ec05300aa0cf294dc6310f8f1f543e38608a53311a403a52978e124a563ec86dea5271f3438652078c9612549038510a5230e0c54a528f8ee64a363ed86d4a517038c03a5287813609da938c7150d911b3636681050f661bba937c06908c649ae36587cd0ee91c5e3e6871692bb256c4ae8074a4d30b4c03a5185a30a0eca930c2cb24af1704159524f824e125a3a4c3590e92129a91dc3c907dd48e619e80f70241480e33484b1095e15d4901519986e6466290fc15b20110bbe17782ed2499463e33385c7249d1d263a487550f191eb6333864d0b861a7a2c2c23f03ad094e332921e82a305442c28373154905462c28aa504a62bec0a8856f0ad6159c1cd8783a50e1a7a3bec7d50ef916162c292388acb15942e8923b0f591af62d684510aca1af4222476d8f321db23a0d15109e2419a362c0e500e919c63aa87488b0b1b142d28ab70cc6161457d87410ce21f743f6878309762b6c25f8409231e26ea3a0c4b509762b6a2c2c59f15ca18b42cc8af30cc616142d5926f0e821a12362c6c515f64984934925715b549a62d29237a46e2ada930c6c515f6169455b847915b648de9288ac68f531ef43d446c582a21a2e2b58567251505460a8859915e505460a88afb0b56094c552865f0d8a0e1c34546c58d8a054457d926115b6161491b47eb8fd61cfc343c65f0d0e18041aa52638cbe19241c38686a4c311e42b6856b095a054457d84bd137616645798ac70b6e2b4432486850fe61ef43b585a5156e101c2288449088a029c1f083eb147245e4576415182a22b6c25d815115b615b42b5927ea4af15b42b584aca447472c3ee52178ba60ae415752038c2e1a928c0c56b0ace480a0a8c151154a) (ReplayFast.packedGroup 6 0x482a25c18327cd512617a81d68ec303ec07c86228027004c005844301560fb43b086e6a88f1714157443f81d6041a21cc43f0ada10e2388c0d10e2211720f9c50f03e5511601883df0c720794a21c59f0a095106068870d037a50fe0ba93e2a87b032401b812902161bbc36c917b2877000c04854398dea1c7408c81f102ea09f405a5437819200dc02580eb0d9950d62b78581087550262cb9408a8670efc1e754318b861a92a17c7cb05a950b61e7942b8eba1b729f2c07927ca02a2a14c64f074a1a82a13c6e1251a023aa12c5c7074e1a8aa11c64f0d3950862b3857508754e062d29380a83f193c350541da396506e3a683b4a8330ff436554178b1250563179226a82719442e282070a391d463cf8750a82315b42c082728c6f168c31b91c68677085c01d804b024e45ea199c33b0c320ccaa07c2330a991cf60e2805f00c21c8c39e871b03ea0d2429381daa81b120c2448622a817169421e540989f20f7a07ec0fd0c45501e01783eea80b03ac0825403849200caa00c6ed0e5d4ffe0e581eca7fb13fc2a646db80ca018c03381d70e361bc436d93f5820e002c047401180ca018c006801127e94fee38c81d8a7f30c8c18c8622a7ef1b5c04753f5811e4e7c08253f3838a07629f8c0ed02094fbe032806703b6042c9f6c71b0de14f9e03c93e6a7d74a34370425b8b3e160c12d8504a7d30b9401953e781564f96370928d01214f8e04080d5016d1a1e8c191cb0d0d4f8630f861506714f7e33193db27bb1ec43a287f30d0d4f6e2fe860527b348b49ebd1a506a94f5611481eca7a7011403a53d1841e07d29e7c7970ca94f3695084f2a79718041aa53c981e204629e3c0c501863f829e2c30506994f0e03e80aaa78303440638de2a77f00e401e803b1d194ef612182b0a777194429053b9838a07d29dbc64724a649243de53b5820200ca9d9c23b05254ec63cb87f0a73b0b9c9ce53af81ae02ea9d6c1070dd61bda9d5c5b9245937a60c18de8a7531ccc17c53a785ea353a9d2c21922f54e8e3138674a7430b9c1cd938b27194e7e36c86eea73b0e5c126836c8f071904344439d873a1e0a8eac13723a94e6e0668463251e02429ccc5910ced4e5e07b8120a72b091c1b98364a7271fd43f3926d0d12153c2fa8678a72304dc1c287daa71f08ec14851d5870a47529c6c64f07361a7a9c5c57706d94e262b1835c872b0e549c3c5b924d91f2e32785c70f951f561c7823b0fa94e161218276a707090c15953818486160a9bfc0c901254df62e3839d0d494dee0f58312a6f304448f85377881a16ec22553118c764c4297ec59125f94dd60f58504a36318e48d853738c5e19d29b8c0a70b760a4a9b7c6cf0fb94db636586e2a6d7103405385bb089147568ea83568f07171c1268782a6d3156434253678ac6129a9b2c09d26c704440b9536185c20c3a9afc38d24cd46b61b991aca6bb09ac2c1535b83d64d662cf850a8f5f053c3d75357882a4d2a9aac7970e854d4e2d2809d087d4d462c6862d0cf1021e04380bca3ef091c8fb534f882a49fa9a6c64d0b861a729a5c5a5013a10ea8cdd19b093e15542ad8679243a1a129a4c38d0d114d1e2a78684a68b460c24f855b0d094d0e90e9226a683171428d533f81b60aca99ec3c307dd4cee9139339a4460d5a99bc0a71c594cd62e1864d0a42146c113854ca66705dc7a75331a056408c2218df6a65f1d541ea532d89b6127a995c3cf0eba01a2994c62909e54c9e32987778eee1f3a992c7c50fdd0c3619f830ca647021405a53218fbe1f4298fc6290a4e19523d5c2330a951e06206846f0f4a1eac26d876d0f02129c225818309314c76364872303e14c6e1268364a6334bf4251531785b20d5a98ac08501794c4e96f90cea62307ac18647d3843e08443e9411d823a1bd435b530f8c72140a986c59d24214c2e04280b6a613105425653078b8e1a8a982c5910cf148e62ce92388b43168412953038b36094a980c62725ff164425a92eb25fb483c33c52fb81b602ea97ac76b0f114bae23792b7896a4ad6204849ea54737dc0bf8dcca4d708c42a3524b881a127a91cc63907ba140a910c23b06b948260be9022a40f08c42a552058ed247e63be8494a3af036405d51cf8a4e194a08bc115022e473635786b6a36f013c93551b3806e4ad28cfc65d23f11d2633187488d7b101c35e5197871e465a8cec65d239d39e632e91b28fdb014497a47eb89be481a3f0d29d2471154e2a991cc8fb719748ce43698c960da23c1c6670f051f662dc92088fab198c8db47d389be4baa3e6c6670fd51f2e333924a8f9319ac95b47c38cc6467a3dec4df25450a7602a829c8b0b00ec2c247bb80a648123d9c5a524411e8e10a91d68f3b056473c43598cc60d62279c4dd09e5144626f851083bb00ec0ee41d9807607620edc03b03b5075e01d81d687a300f41e843cf807a0f3a1e9c03d07a5023e01b808e812300dc0484093806e024a08ec04b0239046e025811a8233012c08c41078072041a054c049015102b602480ac8157012405541f3809a07ca0fac04d03e907c602681f083ef01340fb410b8072042a1eac03d07a9077e01d81de821300e40844105807204121f6c04f07d91a2632f86888a27137c28947998fc21e72367c7ed0d9d1dde3f687a2802b1ecc00a47198f661c6236cc7b30db11b963d986e48ebf))) (q (q (ReplayFast.packedGroup 6 0xf64124824500660b940868312aadb153c2ab93d8aad708bc03a55698b8a147aab3c5e72acb08c42a6542b8c721422247c0cd08460f54a158092890f121c2478622aac706649855561842613c49f9555f80ce0184049942b07a1557606d955b83424c2a27fc4ff03d955662cc85ec8db700f43aa86cb00120f3a008c0110db5555e17a810a8f271b643c95555a66a1512aa9c5670aee09ca0ecc06500c60762aa8c02507bd553e06d80b881170234045858281ff18e407f554d85c600caaa5c2d90c6e324c17c554986864b44990931eaa8f0a6c3f6c0d90fd9551691f85d4aa870afc2e942b58b2a094a156c2b50aee0ab2aa0c4df0b521e2a0a6c59b029954fe3fb926caa7b18bc2f9531b85ce4c6aa29c58728a554ee0538e54aa73189c2f955378b7a146aa9ac3eb0a4e1faa37fc6ff0dd14ae607592b8a80b048ca025533a51a544a07fc5930a0903f607f80fcaa63109ca96c0792a5954be2a291af8b3a46baa96c0c1012154ae0e281f0aa5300f41ff917a8dab1b5404854b780fa53d235bc03701a204940bb804b296e1adaa25c4272895549e0d393e2aa4b45ec38781bcaa471004365542d82ee06f213dc423285a53ba138c2710ade09eaa90c4ff0a91547e06b80b6aa3b52840f643238c160c8c187551b81d6048c3768104a9df0334a775519844e0cd2a8bc42701215456213951380f60242a88c47909654ae609192b8832306449cb550f8ec20482a86c327065e188a95cc1050dd21bd495c550b81d65382a84c199272d0c5e18f83170c45540694687572a01541e1ff909c905f11e4257482d905e20b403a550584660d32a81c485091a4fe2a80c429079e003c04854ff809e5062a7ec019004201d2184c017003e01d217fc30905fe188aa7dc3c507bd53e63e287a50a291c5e02783bf26550766033801103b21c5c38c86d70dde023c0058104a7e304a49f854f789fe0f7aa7ac443015553ce0c18287015153c60c193c28d9b00e43665323833e4c8aa77c423012152b62cc94ac8c6f0e0c3e1437b8c4e489a152c37b0c6d0a6e14d82a50b0506760ce9396a9db03b417a8106a9d701341fe850f0d9253a639181f48df3049407881770df20462a73c0fb0241076e10681c503b55396119822b0a09538e2cb843ca9c306f48fd8104a9bf0a7c10480290171537603e80a899d30eb46744cd199a20ec466e54db810a490aa69c57b29a55366028806b056e0b52a61d4c319b9535e0618c54a9ab460c34454d384f2531413b54d18b9e329a561c50f1585533e09192b981d6046267dc525170533de27284e715c22b942948ae2997f33dc67d83ff1a1132ce65992b9197d53363778104a997035404080b4a9930324a63c07b011d531627284eb27a952eea5d8aeca98731b417a8cb4996708641098cb299ef100c2008cf6a98300ec10c8403009a49c60e29270a94b529436354bf8192034461b53f58d961b1c36b86eb27e95296375810a860f0c1ca524cd78092311a666c0810171330e6618cd7041e3332661c21d0426330aa5cc0c900f652e2a5ec073069952ee2928af2a973023c36ac6d5037952de37a8118a96b139427394b384661522a52c4e509d65292649d1cb0e61323e6498c8f05ea318208dc125023552c6027804b191152be1168274a95b0b4c2f754ab89ce13a41f8549b8082526aa54c7ef23460d5a672cce50762335aa53c075045e08ac13a54a5845607b2a4fccb119ce0ec466c549d859617aaa4dc0f50106490a8e3c78d0ce20d5a0a6c633238d05260a68149006521ee2d586412459146631d93748663012c1988dcc87e7159c2b782b28663316c62e804d1c16013c72783310a3221ec28b83f306525034a5043f3809a382c1908e2d009a382ca4e83151c02316c62e804f1c9e0cc428c887b0a2e397c1948623281a12141f9487b809e393c0268e0b0662145c72f8519293a317462d86110c720c8418a8e2d1c02503424683f39c92526c6d84331a93a0134705805306620ca41908e2d009a382c0278e4f23fa39241f98639062a3804a528e5f09e221ec246949ea94b089c2a443f3809e393c62e83f2a9470c54a50c59f0a05527e17a8db0a93b18f40268e0b009e393c62e8c5b06620ca491d8622a9370bd4278887aa93318bc3168a3285db07b418a822d0a390946176825106c9525e285822d0a050f662ce83d90a1552562d2827889e718a42795493882a12c2a48c12f291f11bc253548d873645daa28d4510f9d522e25386c10fea4be22f9d3430d0917c62f985670be152262cb84650bd10da626f8368a41f483c2525487a642194a803cfe1200e0eac7f854858fca1e7c2e854838fbe489aa40c407088951fe2998652a8fb1fc43cb8652a7d3091412493e8a35f18e48d7547b8ca61dde3bb8510a8f348b42ae8354a8ef19543cb87b8a8eb0d0c96254738a66174aa38c53d0b7a17a2a37c7b10da151b69d8922ca8d70d0c16c87c50fa21952a34c4bb0d39519e1f592f90fe651963b58444a8c704dc98b52ada55a0ecaa30c6670c9e517e16f8622a8bb148c91c545b8d4e094a8d8c5a52361516620a841907bd0c363f987f10f421e5c27a865503aa0c32a2bc1eb0b3e09ca3ccc7990f6d4f3e9e787f089e714cc279545582221242a01c27b04ee078ca0154538a4a13caa28d1830d09513e91e8684a6eb167c9ba544d874a) (ReplayFast.packedGroup 6 0x552a6fc22329bd59fe1c79576acfb0b9c0a791acacf7072c31142eb85d20baab3bc38723411c4e021804106251abe1c593aa83af0b7416d86af0e26075ab35c65f2ced5356a6a87ce8943198c8d1966a8497128412584b2ab430e84ad052af8ca24abab3cc5ab0b124d0a2b0c7430ac159de2ac86090f8e19c42b0c7f128f115662b08558aceb06d40d8808501710f661ec87c2a4b3170492c55818b825602b39c6670b8e4962260c4c12cc155c61a1957086ef0ddc33f5671874a193c34f566f8c9e59b61d292b2acd758e43e25463870a518ab33c53d0bd911fe1bc9666849711fc240824b0b0559a671e8f4902fa4022b33c2cb2ccb090c8dd5663881a04dc1c28748acc30e948bb565f835a1a5c0d753ad81d6048c9d6565d86ee4c6ab2dd5e3087950762e1851a9e870afc7a147c187060d0ca0e86368e4f0e0c3db87b50f82468c39387530e01596615f9658aaeb0d0caba56598b5e1752b2bc0450086142a395c39f0e5559562e383a70d49594e2329356aca30e141c189acac9f0b7c988564d839209d2b25c4150875592629e9412ac8f1cdc3f456458a32179431d5643a39658e2b20c3a1242d172632585c8ac7f29f41038beeac7b0de4acd531186f24c42b1dc36b0c4558e62b0860506a958deb039094ac6b13c41e8563388065492b18c4030d9558be29183cd0a0558b60268049052958ae20387b0ac53060c72b56278b761ec2b12c5232825588e0979316ac43015402b8520ac3f160413a561da8562122380c2bf0b5e58149d98179076d1bde37b813b8e0204eab0dc12f2739581eb0390aaa51f4a3c22e561986e61ebab0bc1c90411585694980aaac2704bc0c746d580f6032436a561187560ec480453ada75a04628fdd1fb0379583e29486430ca958361c49570a91b0b9c1cd938b291956be1cd95aeac1716b42e955ed89be57b2b04c12f036e05b235cc7230d71566617495988497093c1258032ac0f0eb47f15605870608ec1ac560386f20274a1a91baac03554c2f655ff828a12f425754e589be16cc3d851f382c209d231dc3790c7607ac9bd931129ca09c404d91f285d70bac01955fda8262fbaafdc3a127c557e62d695eeabef191432a55f58762400aaf9c381076557c606886f8abdf11442e85493897a0514a49455f8abe1f1aaf6c64b0f8d546616f863b03d65462af0c1452bc14ab611d82bf255a0d52af5c5230a31562e171958aabd3170c326851cabcf198c3c3878d0f8e19c42b0835cabcb1b2ca20478187d61e041b4558b848a562aaf1c56d0b0209e2af0c4bb2405577e021803f04e157760aa80f502e5576e2e383a322ed576638681bc96fb162c2c38b7ca8e7161ca3955d3aba627441c189aaabaf00bc0aa55d581fa0552ae9c3850712293a9bdc63b26f557463219413183147862cb91e0ab9f029c7144f2b9fc638640be8f2aab9b101c21755cb82ba09e21e2c3c50839572651082bf135538ce7a2817d1c65571e7fa9573aae63ceaae2c09d02e547de1b791f6ab87103425352778b5a49daae0cc1b2b7f30142938c108f3314cc60a44f38b0e14cc27987990ba556f62b38575086d3d0e2d785d29c6338c47ff817d1e854c6e1cb931aab7701a43bc845cab6b14ccada47778eee1952adcc525183156de1039446ab6b14a460055b3855e45fc15b55b1a92e152c28155afa35615dc8bb5235a46a152c28255ad8b3e097c9038504aa3314142a587ab2a3156aea46857724bd56a61c69278ab4f0e34936532da48211bc99687eeab4b16642f755a385be078cacc55a1840e1944a0983350a460cfc32a559f9c5a0c746e640f381e60482acec5332a71566e04e81bf02dd5666125820103a5565e8bc923b23d612caacac55d2459564e2c6862d09e954e62d79538ab231664232809d0f6610ec0f1924c829356340a484af0962120420d8032ab1f08140e9558d88fe1064256540b882a0274a05558b83c6074aac4c2e12359561e2338074a79f14cc9e7887aab0b4e342bb954ca42f1714a0982070a46485aac1d34304931f742ae8248ab03090c2cc8582aaff04dc93686890aba156c2ff8748aafb0fbc8bc54958b6a1494a9c53d58b4a52549ea8276a37316e415f91b924d94c6620484b5263151dea3b85d2a6874d0c9165577a82a488c3e141178096045aa7cc4df29f1550e2be9576aa170494a85471787f21c5aa75c21329d5536603694d8a9c304a4a70425b89ca096a35ec58b0d79465e3319196821b0de4086448f87fe123aa9cc5892a85540632095388d6f03c435b544b818e512aa79c0c92a01519e03e94f2a85b0494a164013818e004aa1bc125286d4f6e2db94668ab315649ed55578256555aa76c12b29d952de06394b6a9eb031ca7a54df81b2537aabdc12902094f9e06093e683e7084c0f95449842e512298fc643263d5486116952089ff08b427f53fd845a4ff2279c58709e5534e2b494d286d316cc1b454718b2651c29e3c0c7278d4f0606993c08fa7191c3e947bd8c8e1ef214ec22305391f3632787ccaaf31aac15a433180920cc2666c0d5199950c63269430a6b718ec9ad557781fa02340aa5575857e55baab9c17d1c5155c615f92c9282d55361cd91aa86d70b94aa642efa49a0bbc0a3836aa8eb18aca3a556f87064ab431b538585964e121ecc6710fd219d2124d1cb06a9043631d81eb0f66)) (q (ReplayFast.packedGroup 6 0x4a1a4e5c08b2ba922be9cf9404915b48fcb2c48ab810a05520c5c18b2e51070e1a183b28317070c59f88ab16562c5423c866d031622b445786ad09764c24ac684ad160e160422889cb1542044431e97092da9272e2c494170fca1e7cb2c95db149122ae5a088ab2e662c1a455cb411156189c5a081c3167e2c8432295fe91572d040e18b3f0b120dea0e1c18b0d522d1490889cb071a55e45a18b151156499a0c5d6ff1686070c595818b09762d145908b1511564be259ac4431ec122ae45587ef0fbe5cf2455c591166a2c1a0e1c1c30316484424d84c283871f2c455812f162a070c3ee921113965bfc5a18a49262a029c72c84b5160e2cd4b9ec37b168122ae0c584c911561f7492296ff16865cf458392eb16415cf645587e50ed6027458a816b021e122c2d29211139622b44578439087a1134ac38581249a4dac0f08a49058e09d2a4bc63907ba10e4a4b9586966b16242c68b3f166a5c76232908d813a5c72455d6ff16864234455972b8b225c9e25a8676a11b5bfc5a1818b099a423458384b52e554236968809d2e3a2cd2455cb0703762a84317809d244e4b442c48b35167e0f740fbc4650871070e92281c3094e11bc59041c3881a2c520ddc379237d062e0c58b452422272c32787cb0cfa292459f8b15014e0afc72e91d7219d062e34196ff168648444e588ad115622bcb938b2b2b1a20bc58a85b7071a44f493683a90fe21fd413e87970e0a05240e18201211a07dc38f86eb031640d459083f1168206e40dd864922c2189ca758652831704bc0db81570316501476c573b9cba05f47b55727a422272c34196ff168622b4457838d22e244f425a83a9160e1694b938b3f08ca5ac42e085ef059a4a2ab93d211139616acad387ef0fbe505c55092d12e4d516e2d1945aae6f0d0c3158654ae6316dc99651b9871646e2908d1c524222d0ab93d1b116694846b988b4516425cdc3548b3f16821624322862724222c1c1bd95ff8fc61e5cb935211ae622d14b9b83a5097e484452485c70d4a185caff8b412e67189cb995211ae622d145a08627097e2c84b30857524222c1c97f927f16554846b988b45097e1aa459f8b410b1259842ba918124221edcb9cc7df06f548462c496592b3a11349088b34ae6f5cc45a29735897e50a2b98cb1516421924b988b350c5a16342db85f2ae674bfc5905731962a5cc458392512d762caab98c63907ba1674a4b88ad115e561c9a9572f8c821a12b96c6390a095cae9688b35115a22bc33a862f27d22a82b94d1c5168557feaff8b2aae4f51fcb6e8b34ae4b4ec492057238b6e46a43f9876b089549c61069270ae4301e4054571f808a014406c956aa52f05f4061942d252e5372873c3af21cd5c761ee843885df169412383730f6602741ee81e505de10f2b8dc63d06254d861b881110c7a4d82b8cc46f24955c5e0818490ae2b1e7c3a256fd8b2e5bf29f4c37902224d6cb84937b07b64fa2b89c0eb0d995c4612182cb06f2515ab87c4090f615c362ab9226a39b0e4c8e652598cd64962b1ac4012c69478633491e0a8cf0314a33401387f6004ab33c5932ccd5c2e32496b88a2b191c28a4b7d8b122df2ac7c2e92b1d19ee353867a861b18a418657098b3e0de4088935b03d609e49bd83db012e0daab83c0730a995c1629e9238ae0704a4366569d94e62a241f58a68aceb59d406c81b48cf712ecb81867b2d3a182c2ba9468ae0712ec2b3856d2e0351a430b84ac87c715d425640a5880e11442d68449088a028405283e2adff168c129541d8c9a5072b7ec4650bdd5bee0df84bf2d615be6116830aadef4a2cb58530989764c22b7ac55128295bce0538e58ade314a42938ae2acaf1a9c981459b8b36595ab77c53d0a0d5bb650d852914415bae0a281aeadd308ec1aa52778b1649da99cd3390ce95b9e1659558adcb0f0c1ef5389a346136c9c456e38c725282a4ec5990b825272b70c5ab0ba1478e33484e70b8a478ab33c5bd2ccd5b7e1ee940aadbb48e4b6dc5230ca558be2e8962f08554e269c484a689ff072427f56d98b6e2982b15c5912c555b5e26e858f2da15b561ef8490ada715d421e56d18cc616e411d87b085ef0bdc3a1547f8c5251fab67c7970ac15b3609781aead9708cc2f856bb828a5aeaabfc3cd09214b9e1bc8a3aa39b4b9c8d2957e87c70f8c8e656c9a45a494c2db8baead8f090c2e082cb055d5b1633887f70e8e1b04237922d2d87156c25356c18b820ac2b5fc52906d15af615c83b2ad7712f441756b98b6e48b2b5ac5b92d695ade2b685750bd55ad62db8a68ad6716f428f56b188ca1362b57c099082e10eab56c0a726ed5aaeab69342ad4f08ecb53569dad3a19eab54c5990bd55a9e1aa92230cf15a961159552ad4715d415842f78e660bdab50c5890cf15a7e029805103594ea69d487e2ad3b183c256569b84761e2ab4cc5290a215a5e3209284ad2b16ac9204c9399260beab49c2d90c824f661c885b904764f62179c4f505e61952159c58105655a4604f82b68abf04dc33187d52bce1d0c2af84a68f1716ec203878aac4f1034b13568f8ca254da8fcd1f90fe109de2bb8276ad1b1134224568b8b725402281c5930a055a262cc8274a8f3460c8e59478ad0f16dc34245158b621452ac1c2d92ada560ca0a568587224eaab41c23b06b54dbe16c936f28295a060b681730106) (q (ReplayFast.packedGroup 6 0x300e2e1864d2c412fc6313864508de015c02a85b724821fc43be8797092a194c1f5852303165acc91c8bd791664ec44544bb391422ecc40584bf097a23044518b3f11492ece2628bd7098e132402b805500a22fc472588a307d6062c5d993ba97e305f480e844320492f5e02b805100a63d4c7ad84431b8d2ece02885c52de620da5c4c5890c4e5d2c1bd4b47ac8e0bea579c09f2d191e4e3c984b69517240c4808032943f1a744b9c57524fd103e20784a692e301e4b0a496f875e442a15ec5810ade4a9211ec1ef2d2108e612383732a99045e11c8b47022e0af450f823d239a2fc211cd1b51836045cb62823d17e225cc4b8959524661fbc5c487df05de4e2208bcc1d04722d1c1cd81168473307415e8a1f047a2fc408b83a304722a2a3f0c23b2cc50af615e8c1d074a045a383c5b90ce50af68e28c1b242a2d1c1c39767057a2bcc31782d92cd619245eb42bd8d0647143568c1b06f244741bc81bf047a2fc425a936517110aee25a9304847b08f48e28c1a847b08f460e82bb176616dc5eb8649097a287c4b9897108f20af45a383932ed61fbc3ef91a125a204bc60191c109662e242c08591282a5c2457942bd92e625c4b0c42bb905e04bcb5d8a1f047a30740a78b47072656543f791a30fbe0aec3ed8c1a85774c5c1528af2847b12ecac6823d105e04bc23c867b183610545c485910aea12ec4b989710c9e1a94b1d838115e618bc91387dd23964c5c1cd8b46852b193ca34423d897649fa11cc23b17662f5c2379662822f193c341896f23322ecc3c4878d17ae482c3b587a90e0e586ca468b4705ce1f840f786bb181e081ca188a8b097e12ec2dd8a1f17e2029c1c4936b052a4ddc14b82bd05760fec1f38237047a08e408b961306d9586e341864f23321e243b58bd717661f2c350869f0f5a2a2c25f84bb0b4e303c50f8bf107d6029c206844aa91b1a0c8cc86c10fce1e3433886a71836586c25f977b0fb60e1450f47e1a91a12fc341864f23321b043f3866705ce0cf43f093a106da0484353857b0ec2306c968977ea91b1a0c327961b168e0b9ca46872b0fc15e0625d8148aeff18e4601577d881a5c6497a844aaef305e471f56c5ad8a0e2c54556c5871a484c50f5595a4ce2eca9c4d2d118050d7623796c527120d743f79594a33330748cc8b472ef2586cbbdc4bf0976287c09b8bf0ac37198c60e8bb30d4250c435286a7181e159c2d385c71836137c545823b07065dec3f287dd2c56472c5c496e9269e586c2fd8bf118061634b21577b8476303c26f866325a2300cb0d8b890b2258ac91387450bf65ba2bbcd199168e198c60e8bb32ef21a84a1886a50d4e303c2b385a70b8e306c26f8a8b047658143a286712c561fa45c492d11806586e31c83dd2b61466660e961b233204bcbbc977b0286287abbdca8b176605d41c480a7262a38fab0dd37d2c365de625d8bd717e22eccae1c46f2b855dde324922c8d77192c35d563b8c7a19a42bc841b2c754aee11d93712576461abbac47d24ba493404c843cac87198c91387e50fba590cb36415389ba16340a992d08e5b1cb41ad519d8c0617dc2fe860523395dce27b87950fc64b429e5c23b27955c5631b97151e854f5e27384e50a9119ce33997730bf64f5abb9d22d0bea19cabb8c6c10fea1e343389730aedf47ac290576d85b21f0c31782f6ad8738cc34b93619e8e05f471b51f7a306491423796c324811aee2d986baa33719242f9466b88de19248cd41e3ab12052c0a3924306de47dc170863d0cd64d84088831303c6497418b576b872648b2bb4c1d502060beabb3c6070bfe17e4b55c387049355b4b558249244d5d963ee9226aec7488cb74463b8b3e18eabb0c6a90cf954d62d9953480b71bb435a805b020d5d7e7168f3f02fa3fe2938c04d24e15d5e3319756aebb1aa495952898b7e4a22badc52706d1596e2d2965aaeb311bc09b84a6a44b16949125757826e1034b3687450f125d5638187d4aea712fcb2a47038c0e129a0c6c137081a063438184db2346129c3039220a8f719141f585b328f557be2d695eea70b16649c2569b8cc65a6a92dc415086d11062d784410092496a3dec5270f795d461c39254ae9f16dcba6c387268551ee293947aae9716ac32087e50fc61f743cf87972306174c32a83ab10f557be29995eeae935d2426884d320695d268b684d5204d1ce63be8738a68b49149a25747840e5b1ab9fc6412e7d5d162db85b914815cfe96887dd23065cfa9d8c6412d2e4ec4a3f5743a26a060472b57418c824d22b9fc3870d115cf696887dd2e67472c8c19731870e1572b94c5b9071649b290ed21d24d94f2e1c783588abb49b4344855d279559b611d9626abcf579c2534b418d522d02acdc6a92cd956463f98394827f0274232959b286a04fcac853dd8cbe16dc20393dcabff149450c55d5a43a4b429b6c5ab24d9496e11d82bf25a2496c14953098a4a0da23c0c64b0f0122b64569304a50f03942354441857e16bc32e858709ba0e0c11d92d10fca1f743f4920b0f3e1ec48e58753039e4eccb2c8f432c0a0ecc1db8213018e110429a93c3025a4db2908d60524460dea604c22d0a992d163c686c10ce21f9c9c84b43809e013428a4b418b7e51a259fc40d2e612cae1cf84bf0d412c863f2879f2a712c56294852518112c1e0c08e5895430afc93b4a498b32) (ReplayFast.packedGroup 6 0x30c2388c56919f25dfc2bc845d08760394022821f04261c4461891e518591c4667c977f083e4dfc0c946f1ae9633e2373c0c927e24e7ca89445d989a058406f826119f24b942458193008a11740688cd518ea32e464b8051053e5c7c9f88ccb19c61bc417a807504621cf4684445d989a058467c92e509165dfc20f81930e2231d46308ac3187e05e462086e7252a1de438481bd00ca1174ba5844318e131060c98cf90916139c8f791fd18e12b0e1308cf909161c4463292e518ea316c0c9829f2e3e319c635804d041a04b4a558c7107f65792388c0df19f2064c022871100a20204b8f924301d253840ba904b01691c46626816101be098467c92e503260114388956b1882310c1308cf90916037c022956b189a058464792e5192e187c306831109ce52ac03a82310446324464a8c9908862b0a621c0ed02f25382620c1930252312c6218c55188a085ca558c51009e0feca5b4711832604a4029805719de1c4407594e12b72584a388ccf92efe107c0c98c89188231fc1fd8710989b037c67c92e5032601146368cd12e3e55ac66a8053190e064c07594e102fa3132677c19319aa3154645817d2a1533761fd917a99af0ff48bd4cd199f2064c9728cd101a233aa668ccf918da064c09484eb09ca098424594c302161bac37692e509ce337414e8ceb19a2148c678926a99a3064c6778cf90916316c201962119a2510466b4c6d99f2122c6364cb399860984659553381b25b12a6bd5330d8d52ee06c955a983b307404854b1998e0c84a5854b781da1b329dac23327a54cfe2b8857b09ce13ac112820923ca0c6c072933e8e2305e438851ef82f252da67ec3b1186133de06780c9185d331e027804d198d335606894d699a3139c27586c71966337414e8cd08e23110c3884c5b807200ec63246d399aa0ec4671419589ce33dc0ca96150a662baa0c9ccf903261344bc241938da6064c658419589ce52ec67b419399f2064c2668d14832701142bc861d0c3e15a427584e909165dfc21d8c5b00a24f8c040819503264ed2631c57109ca15a4273854529b617ba369ccf90da6318c67c84d309ce47f42648cfc994b34242218d02990305948f74c6389ce47f46528443194e32ac27284e907be107c9728c292a5a1b5c376848b18c605aca02819d19011b4e67c84e70da65c4c8fe8ca4ae27134c8ccd78519f11b4e67c97870da6134c651c4d51a15327e0919712993713942738ca28da7139427384e9194e4b941ef8c29083e00dc03c80c101221b5c3699295015a09f464f919919360a1c64e8ca38bce49aa64fc6ed009232bc1fe848b18c650146408ca3193e04ac10f86ca99470c8464d828f063a328abc2c5792f095e1e2bc844d19f25e169a5977eaf070864366577f89ca13a41ef577b8b1a18b492a574b89ce47f266ccd1919b2342a972c4e509d24b9267ecd070886340267cccf9098e33f2b97cb73161a04dc4f15723809245eab79d615175147be08894d2853f088c14f91eead8b0a8499156918196531ab46c427012559ae03c808e99d303b4674564781a206f2b1dc2a123ad588602682130d8d586e08894c4801b0034047430f8c3e183412f830f298933a609481069893030c0678c4899bb33a466e56158a4e149408b561382fa310aadcc17702f23102acac05100aa0ada91fc5d3247e48a2aa4c5890b1a301a646cc85191a143c644553b99fe34242878cca999f3464667850f1a0954d621491b29983346467e84f11981536e11893d6a9a30d0cab7549384c633baa46c111069951f63219548a2b715ec2b4915aa713089c10453658c3a15ec30f856909d613a413a8169012e05849da5327844647ba678ccef0bca33c2981c16904e54b9621983dea59318743068490a4d3010c1149268a54b4b2496852098c2a187c27384eb066e0a749f051cfab7230328daccc119ce0bd463e5199844e47ba8b2c525182d33662e78cd8a2b705a413a504b8c2a187c150829f06693d6e65794d119393076005957a97e34bfc5ed4bb381ee536a289c6430c52149c993851291530bd4825489f8ade15dc2f5451f8b824b9228ad1a9249214520a6c8a10a3e55e45d9806b00ae01440a685a108d640720a6c51f2af222cc45188b9183a1a9c46092f927621fc44548797029a46241be88668a3f147c02880571766228445e88a3113e229445c8bf11ea7459472b844322b5227e5d9934f113d147e268844d00a22ecc44f88a100a65d248b88e5d1ed605f440594930a3e229244fc8bd113e4664460489f917a300c0c58f5b1166227c5d9806b00ae015403688a108a211ac8aa90850a1e3d4a7adcbb323323d6c4605199913e22842db85912a0222e280ed16d22c2110c72e4f5b8c9e5d827a9c54b22d5392e20393da983b190432188c11806062a60dc64128fa2f5a607c643239d2f5e2db972e85170a2c8c64bb3898a132426388a11766229425d84bd1182228c40588b9181e22f4981957917ad303e2db864900ae015431386850fe21e5c3298523181e22a49d8947b11665acc0c54c0f80ae014cb6f889f080e303c0c583eb2e4648247ac4c0f80ae015402894712ad222cc41b84512a752ece4508bb3098e147e45c805700aa01b4451846f17e222f4981957904a622a42a685672a6a147c0c54bf188de12d444f8bf11182300c0c583eb0b6654d43f5945d1151))))) (q (q (q (ReplayFast.packedGroup 6 0x4d044b148c3881212d49964741807e010c0228071118623848d7874112a5230e1be8043008a230c62088cf0b3650ac61f88e90a46236431385ab1193190446497250ca53106020803f006a0074021804500e246bc21c9283089a1344262854d129a0fbc6d1974922ea3b648a891610252032429d8716918700fc021804500e213b4461874188724a0c26884c50a9a1d048ba48c386fa190446187cf28fe4afc46c48c391920df48c192f911850476025811c985300fc0228da522a6108c8b7496ba57e24024a1c63926b124b649a853312590df661492bf06fa23bc4bd8989008646bc038854d188a243e01f80450872134426291748b47134421c437d98524afc4bd8071121e166c2a68989188a0df4a09896b0b52250c4ad86290b1600fc02182430b4609d415c834328ed0df6614889906fa243a4a1cc291312190ca09896a921f30a495f897b131226443138c45121e250c20484b505761f8c3ee8797248a3102622c06f0086011403885230a6650ac4ae4c4198522624313849f0bfe194a487cc29257e01040228479121e18e4248490f93122644313897b18825a843f2879f0b16256caf7890e988311e420f897b131201bc020803f008a01c4248863912b61534487846b0a6611448a584291b3530fe02180450c7230ee2c9850a9863137494d4c29987630a46188c3f0976576a61fc041007e006400b92c69877309cba94c3985722eca61ac041008a4aaa619c5890ced30c626495da985f164498c4c2d83063c1a615c621092130a6613918f098e4df2613c041008a309630586170921308e7b98de91df9307610c8be3880250da5d9c5a504e92e267e6902e958701e406094272e411f26990865a8c670e1c929459b8c66166a1bec37d0e251d6e1bf875a8e2718f416f87128eb7090c2d192ca8e7b015402986210c2e0cf2391c05500a216042ba82b68e3f54b4221928e8e23036c2354547844e145c2a346fd87623cea378d44927da53b2373c18729b9187e1c6838514a115ee0639528861f12142468622853f0bd475c41f38a662e220cad1490886450a031c05900c604040b181691941018e0318059032a134c2628caa832b033402c8ca3194d04662bc8569087904060c983cd2591018e61c8059099230a202cc0c900b252fc2628c3880b3034402c819504c633aa02cc0c300b252ac6288193032a326c62c84e504c23114278803f017e139c0318119188e143c4a4810080c7064c0618059295631441df8195193631641308c4509e200fc03180bf00a601d41118c470a1e07cc3ad83d283e7071403094e882330154080d56b2411016602c860d03260f34028949b0c3a124202cc051007e02049218195053e326c1308059017e187c08080b904fa1f2418794ab0af603a40c985790c3a139c63f8c83190a322464681c5077e07cc0c584b302321c7a2bdc1952a4e098c676430f832a326ca4941a5834a0a8405a4119832600f427284e7038a13c4358813917c50406a1f8081017e02e40408051007e490c30e861f0226040418780e900be0462187c19504fa05a414f826100c21bf43918cc52a5632d20caccf71892014401f80812486064c1e6861d0c1a043c2484193832633e48cc92e5032a33dc187977f083e15ec375845d280a30bc3738c27075e0c74619457b83260c3c0948cf923324b940ca8cf70de215ec2918039008a1c4499f8cc329621b1c1fe84d11a091c468cc8193036e0654268949e8dcf06540c98cfd185d15ee0c99199032a06dc27284e70af61b9ca4f85e30a891b9e2bd8193032a33922bdd199296a134468c445da51a1bac60e430f99f2139c8fe8cf909165dfc20f819318ee31c41878c75032a31a406783fb08ba118c3b9878f097219b42b4857107620ebc6358c6f18fa52d42f686ad0d2e31e222ec19519f2122c63484e509ce172c2e7854518f50c3e0c9819519f2122c634830f18f652d41d88c6a861f33e4245977f08ba31ac233830e88bb065467c848b18d20ec40c9430f87fa065467c848b18d208749728c250326013c067977f083e06dc022830f187e01448d9816b024a2ecc62f430f99f2122c02291e518ce143c612819518d25dfc20f85710af6139c04f952d050e0ac436b884f0e4201d40f9822b038a31920caccf909165dfc02285790ad2117421d80e51936065463d86f118e20c3c10f821318d64794633430f8326065467c848b061e31ac096845d184a032401b85692efe15e421d8c9b18f6039420f94ff0dae0eb4a96951318de30fcb628c60861f064c22e8cf90916065461280c9006e15a4bbf85790876326c63d80e5083e0114b8f956b187e014c02380572a5a317c63886d7024a50620caccf90ad2122cbbf857908ba10ec64d81930c3e183437380c9018630ec611971f061e0c446188c2b05ea11940ca46e78dce1b5c37681930252042c17894c50ad233e4245977f0af2117421d84d106ea46d2373ccf908ba139c39e87110dce47f461a46e78e7a1c440c98cf90ad25dfc2bc845d0876107c373952d19f2139c61691fd15863252616d4ab18a12b0e27391fd2aba340239eccf90ad25dfc2bc845d0876326c20f819318761b9ca968c9918b255746884711809e064c09480390ad233e4bbf857908ba10ec072841f008a0ff43888c9f0d8e1b34375800b021602441788c27298a014c615956b2aae) (ReplayFast.packedGroup 6 0x13cc13f89750b2202d4317865d0b7601bc20f846b006a005c00c80b900e20a346298447260a1f943ee962b2d360b544588e1707360a0471d428d84fe0df427989750b2202d432e806f083e11ac05388230b460a2414687130f161f74a0a471386fa0064037807105aa334a2d1c37d09e625d42c88035016a55dc39588b084ff01bc1be841f08d600d400b8019017213cc021845104fe168c65b8cbb1bfa029c4148713074a4142389c58b05120a3493b878b0f69168e1be85a3003201bc020807105aa0afc74f45a3816a0df400c806f00e20bd42cd82d5057e424a2cdc071069909fe2c580b50cba18bc13f9226888f00fc0228e450852349213fc4510b1616ec203806f06fa107c2358035002e006405c80b5003601c43f287dd0ed61e7c2ea85d10a46166c2238c5307c21e2ca0e827f041238122cdc4510b160104021828905060a1c3c58cc919ea31cc65b831b05ea338201ac03506fa25ec00c80b500de01c416a8035003221842798991282e1f748e5863712c622fa05ac06f003202d41be888510620afc03882d5006a226425f90cf09e6224c01f80451896168c438837d110a006441882bf00de01c416a84f31126162401f804510d611ac22890b11ae210a445640b586fa221400c8831057e01bc03882d5006a226400b80b5100e166c43880a71c3e1a5c70d459b803220c44038389002e01bc05a837d110a0afc03882d51c22029c438437d8e26222c279871311260df42c68c4886fb30a42798713003220c443283831126189c1be837b0fc61f743cb91cb2dd21804329437d8e26222c389852306fa21e401a88990a4e166c440471389e600d400c806f00e21c4c43089911026148c1be895d25a21f742cc91cb0c6e4a9c45f4813806a26244098c3f12b5204e279803513220d0c31792d10fc61e5c32a864512510df6021804506f91c4e0218045103a0df4038834d0e26204c40e884300360064104885512a6163442488b7070655da424c64f07364aa2421c01910aa16fc273896b0c9a146c4a992d10fba472c31b88b70b3247ac8f3481d803201c41a687131026215401f8043187e254c96887dd0b32472c31b88b7048e1f342f28274902718bc0388343103a13b496887e30f2e212429185490caa1914326801900de005c354959b108602e447993371025212640e8343008601143549048903b010c022881d06fa20741a185bf007e0114354948921de3614467842921f920761a1801900de005c03886a9187e21242a4864d2b3602e447c933710391c4e27989830686006442d8599185222ec354871325620ae4ab7471389e6260c00c885b185222ec31b87430a4624943cb862b068657da2cdc64d0b7e00741f7851a85ef0b6417b8636853f0a7c86d4195832a391a279c59b006a0064037803f00e25bfc35386ab10c2256c4c4897b05aa15342d782bf0a6613cc48790c91aee10a44774035803201bc038871305aa229c01a871312ea232415f893d184e00d44c180712bbe244c45d836f11260d341a1909a984f1c4c00c806f00e20b524a6c427216124f638986830d59248616c93d88e27232401a8921238a260caef859905724b2c38982471126534445d4921806a0dfc4908982925b19c4a9f49218b32232401a803f0086190448988bb048e0dbc13a889307161abc15c83432309244e32088c9006a4f6416c83791125232600c8035238a216a453c37f2bbd1cfe1c88c4c8e0f1f7c91440358e0e172c020803f006a0074021804500e21cfc45391af0872153422684d1098a5d241f7917520ce368c76c91510252458410c80c90e2d229e022873f0e0e16ac02188e10c4e23249d88523106b50ac467473f8e0e1cfc41a8625245120d639f87070b1216ac61a8835118648a4313893c906b30d4b9389128e7f1f748c1873f12424be4483473f8fba460cb4b87078e0e246c00c870710a216e44a68649118624d461389008e0f01040218c450c7a4b04622804526b616644a6859100321c1c41a88a70b720e2c31693430c8222da383c94d0b22006439f8379008a4d6c00c92cb125a08dc3838848988b3144623894d0b22489c3ee8c2918893146316862f1891311e6288019187e212496887dd2306311c00c864110a931461c3859900320e2c9538834929b25349418c3f119e006441d92d10fba460cb94494d9882010c46c8885235e25342c68c5b18a2190408b4c5b80320e2c4284c518c5e006442885b92685313611d87069897189c317888a989330fc43c496b8b2625aa623d22d0b6e20fa622d18300321cfc9c34c4186f21c4a614c599254d25ae02180452ddd258e1b995de92af472c8c183930ab9250e2628438925b010402195df06160ae419f92a48eb7461493647418b56174a283c04b193d0df62c9850683e716ac2c485f280331d6c4b1874106fa1a0c038801903e64afc356854d1286255c928892c928700fc02291531b4a10a48b9492d91f214cc4b541f3808601144a14019808601144a1875b12c61d041be86830032005c00d801d00e24afc356854d125a23e454581f3121524b6320841f00de11ac614892d184e255e4ab853312e9309e61a86250b6e16442f949638e820df402080451242258c4a9859b0c7230fc4c18491022e11e42d588c31279258e27692bf1242309c3a0837d003a01c408b854d120e0fbc203845127b6)) (q (ReplayFast.packedGroup 6 0x2b4a482d571153123f6ab889ae91bf17ec91448d3a38a27f21b7c2212c2d07fe0ff8541255d0b868e28be083d70dbcac4824705c24dec2cf81eb2b9522d6330970e900741a482e850f20751d8e070846a8cf30e1c91687ef23461f7c33a85fb1cf113de1c192ac885f234c08688b5130e10bc49d84bb2b1a247c48283f1006e00ec1f5911320b609a46ca442f91a610bc46f85a5013a200c469898918822542217c803006e00f42c884b5081210bc3b187650f2a1f9427b895112f622243178678916b191c47e893b120a31044a888032d0e49443f788df12f60bbc44488b5070e214247ec5b10c8e200c4b588b5070e310491689510fde214444485190a4624143ff891e91a747144c0487f806e00ec01e905704c2364a425c46905a617c2215c4070b16114421547ff86d2492497c410d821a47144b3410d9096234c6208947021a062c3ff82ee90971ffc4af810d031631044a3884b10fe18bc47e8591244e1f943b28c29096a24ba425c247006e00ec1b782e10a3207aca2b8d61209e08c4456868c821b23f44af884b0b7608ec1c18c41128e25d443f810d0bee17ec1aa874523622264469410d9882251c4af884b12ea21fc1c1823b11fa16ec3ff8c3f2c722d1c3f2889902192d1e62089470ffe2d1a61fcc41128e25d443f87ff0ce21fa45a3d2270b22043608688d292eb00ec01c862f0c6e0b64649495f807600e461f818b12ea21fc31782d9168e257a4bacc41128e090c4ba4c418b1a4b4495084f692eb1ffc4ba492f92d624ba61fc3732635257e317922725a248a42c8894712be5c744694c3589764d3a614c037007a573227bc03b007a18b427b4c2781de04125f5c0cb041e4a7cb484b218c960fac2d9840d08de48142224017802e4d924c8c0172f01262600b9496827f005c09f42ef802e0bba4c1c0172ded25ee00b93e892eb005cb8442eb802e0baa125c017049525ae00b961892c7005cac34149802e05224aec0172531043600b810c86d7005c1b547af802e1eba4adc017294d254e00b9402929b005c945493d802e493249ac01724b924a600b9242924b005c8f2491b802e4772019c017006501d600b80749227244c48d90c1084642ca48dc4291299244e6b98d71084235ba487c941124e24343c089689217023420e49078c3a55fc0c941e3802e078a480d21d245108262e385c304111b1600b86c491f34a8c0c481811e15016e01c805a88830e0c22041d78076075a42dc04f10b51176064845c80370b6400d41538cba054a1aec64906b923ce1c792ba831b0e3c0c648ef807649c2474c5872bdd2386314947a91b31984b36472b809e1caa146c451051915ee024857a919f18bc96248c98aea5dba45fc5b72ed51e062d98780910318a4440443f824610fa0d2c0d9034911d6106952a881f11d420748bb81825c8245bc63d28c11c061c78700861b18f4186455f871e157a0ebc2d903ad22c62cf9518915b164cb2248a78c7a467a44cc65d2c550f6631783d891271984b13488b8c825742442d6112c0d220632093ce90f315e4aa14717807a1c5a438c05529b121ae35496fa90cb005c118928a90c305e436a403f88461b6c36b80910006003c01f485b81a2337242ad005075a4372428c7df23460b64a0a855706a921362cf863907ba46bc0ea81e505f65c5c00b83dd2ee9210e32496aa8eff11bc24c93770ed61dfa41fd4e7067920ee7b38e5902fa40c241acf6703063962418c1791b8d20a62ba934a904704b432b481d80ae014c0be88139eaa110c7ae4807830205fc6e447bf9ca205f47ae47a780ae01448138df30886407a3c5c3dd0a911bc60e286f0862318f4188476da9ce4fe23acc76d0f7d1d4616a827d27c91cae1fe806e8dcb00dca6b43ed8186310a055c6e50eb202ac00783ec8e270efc1fc83d28b4701cc2a5459b8c8a16b41f585290a221e9c22244f38c82191c5f54447a24e38f4221912c86fb0ec41d690a686270324a8942e587fe100c8a242bd807200dc695428d880e16b4222428185120a1c83d427f9c32381c1428e3c816b471454a407180e2403c1d58ff880e30ec4873406f80764e92022c63d05ca0c4a021d24523964742020c01700a601d201fc03d08460ffc99540358ace15dc13c401d9a6e05f468f40198ea20eca00bcc41003a148c00b8043008a006441a801700320df446c801d0a66238200ec37d002e007400c88d8803b00d400b80b509e601044748019803201bc038837d05aa00fc021801c80832c84a0b4035803201bc038837d05aa005c01f8043107600762d282bd04e9006e31796a6802f006400b883f06fa24042d784f31216164405a8043008a505c15f87e50f3e174c29189072b3a50ac47c401780320df400b885108a216b4279885b0b22101c037841f08d600d405a801b008601c4020827f0fca1dac3cf84450ba20f84291801d283a0824426850f2071010605a80410086011482a8ec705ea166c874427f8b22505200ec0190086011429184f12c39005e01a80b506fa13cc13f89750c5e0a041468381088e005c25d891b25fe24d200bc06f06fa107c2358035002e006405c803f003a0114a1883f1032a108c6934447870200d41be80190036007403880a708860a3c41184bf286208241f89080851b09fc1be84f312ea164405a9577116201bc00c837d00e20b544b1428186fa) (ReplayFast.packedGroup 6 0x381e0618e549c0b4f1c9e08e169a3b34746e295171b8d37a625f81af1a8a06ca6f0c1111c0a4de26ecc3a50369348e06480c31a45374e7b78e711f163b849e0950a87db3f9c7518e1d07da3e3a6e8cc9b18e936867528f311af2325403c8e1e921f243c4154d99838201d26c2ce9b1fb60fb470845d9875a3e0a181c1110b960de4181940f05be4dea2ebc5d90a9e175a6bbca6714e229e44d48781150d35ce2c48627247d346e84d8fe9075a42ba67ece1f1fd23a9479880c302fa358a04ac09502d533a670f8fe91d4a0fb47c84303822218f49bc830b0c420c0a4b3cd5f1d0e325478540098012259c2e58ce9281e120c9ad4ced812a039a674c2df0012044431e85cb09224ff46ec457d8ad615f421d4cd5a5a218b49e647a38f5a1a7c2a285672b611db67568d7f1c4a33f479b46ed9d663cfc6c28cfd1c59179e15c92ee887f3ed481581771ec10c0e9fe8490849f43e41d8902a83b313540b941919cfe39cc0bd8ebe8213093c97982b081af03146f740118a96300c03a400985720444178834b01ae004463380090322173c76980ed02121bbc36c8cec83230bc46d28cd51db500260c885cf00220d2c004816722310646008800902ce448a06bc96700120d2c088815900220c0c2e7821d1da6367406581911ec2141c64a83fd0a6a01e48ac81d91caa015c83180d7045601d2181c2f11b4a3b6c065916f22e6109c04986d70dda10fc0c88f6c80231354004c34b0f460ae40048c6723b6033c4b3811105e200442e7821d1da633a437787190bce0c0c831876d1ec23384283476d875e0c7489945e786961e8c004811112ce3784008c2b918ce476c067863d05e23b6c68c8ce90dd61c2ca168d6302ea346c3b68f6c80130d2c3d191db019e259c08882f10bce00442e7821d1da63674094810b0dde1c649b1830320c6077c0048dd08023476c1788de9060600422f3c34b0f4605846f44011819e369476d8129058200242f3801120d11e8e3d181ba9a8b199ca2686910ec11e8e1a58967057204446e98e070f460bc40b983031ae6173c10e8d571cfe3c0c7e580cb1aee141a3d1c2b912ce0d2c6e98e070222351410e85cf019e0bc40b98303098e3684094810b0dde1b6438c87a30a0e14d46cc800d20bd1e8e6a08f130f46023a6d0c5cf1da135160678dd30696259c15c811105e2131c703916b1dae04a408582c10dde1b646a2850708b24dfc6d04d459a8a5a347b24e07aa12039c0204e0584565c6a6e9c1610696374c483c5cf098e445a17fc63d0222241c0b0869101fa0bfc23c95af074a5a02395c72b1d95374e0b084c7223d35ce6e98d731d0937f67d994c91b3537a68918de18b9e4462455c1a1115533de02a8cf69bb30de4b8d4dd3819e034c8144dd18a6a179a6dfc0491b8536566ae80cb1ae5364e06280cb1a410d2e1bc834a9aef14d40ec4d739fa23c246ae82150022141a6b1c12923f6042a6b0c3fd0a0d350e99e83ef0792124269bd6550171347e7b6817d1cbd33f603c8c9499f305f47b44cf786d600cc0e4971a99e305f47374cef80f205f46a1434b89a2131489040418696010266bc04f19ad33b62e782b91b3a5a446334ce59a72354c671c4010a0d338629a81de99bb058487d8d83192a4dfc87f8079084e38acaae90f692a305f44a84cd5819633524b3c2df12cd3356a6380ed0dae1bb40844cd39d0a141c7844cd1996a1b5a13dc3bf04f5332e02680491bc133266648ccb043a083c83a4ccb999241ac10990989993084410f821b20e1331683b820f2135330e109821f1fa932ee7eb82111fed32de1ff807904f532d610f963099470bd41308dfc9943425c87a85cf21fd1f2631383430f920dea64fcee51ee605f46e94c9b9936061c0bd81851b69326e611817902ee36fa616cc99185a05dc6e442a7854e021a64ccf7b185a37ca64bc125024639d264ac8af011d324e09586cc992332446498d9f0842364a649c423084e453a648d14d1b3a10a48b44c8f9c3e110c85f4c8d9a52110c6cb4c898462246a643c0c31c5d32161e58032990704dc92291cb26ce461a63fc63d09ce1944a2f4c7d89ca167c2c141dd881a16b40a940618b0215dc25d9700801b10fc37786d90e32077c0ee80610019179e01c93f4862703942f3846a80cb032436a831300ca4a3a19ed39d05ce09341d1864f0b8e0cf415782b701b2558a63dc65d26dd210e16c862f108531e69ed85cf0ffd31de92783b5024a125a616c179185931d66e88f6f02fa3b82639d05321c20bd47604c7182263de40bb817d1bb131be095812d1cc131b606c807498d746949b64c6980aa089c03a4a638b5e16b42d48a6298cf3e447da85cf1f7d31961f5977c98c315bc2b3959498bf00f401d80371ac5316e776817d1bb5314e15392e90b05314620496d68cdf15542fc866f093d31362918c4b8c825cda624c39107b112662378498988f11bc3f04c458736507a621cf6b063a4402620c2d906a930fea328788985346249aa931697c31f7433b4b478b8a09341cb8207273a56cc04282b693030b6461845038a7a140a4b3c37926f1016e1c3922d234a4c5a004c009000e0014001805b27ed1af626f83eb0d79257e02a81c902912546060929311751f0e543818b0f862bb24a3c60706ad1b861c19642827704ec370493b88120aec25a920e925f2c9c5ee8a732aea))) (q (q (ReplayFast.packedGroup 6 0x39ba66ec507007e3c9a457cdff0b9e381c79e88af19b9334e66983fb204100367378e9f218a3ca46b8800d207d1a5e22686971c0d3a5e04580329d2311340668e9a9ba3100401e80d1084206f4385870d0eae37443654e89a9463322743c3ff080642da740c0d11f0a4284791817708421b6caec4e6f842e087c8204e6ba1d23cdc87b8401043a141a671cf1320c2338c82a4e2f9992528c8234e2b9cea173c7424e1d889a334c2e78e9a8d2f034479080eb29c232840bf8697211d08667038cc31bfe034410c81611c3a173c86d4e1d9e4240f484c804b1cdd381e74b85cf1d6108666ff80d1198608642e78f3d1c5e3e7210cc0d11e4240f484c8f830096086420194b69bff3f642e78ff699c30ec484f433b9fc247d47818e7f20523f2c17a95570dde0b0c38c8ce1067535fe79b90f721d2410c6bf90f31f32012c09284010432032421486e4983b3cdc75690f721d2410c60e8d7e9bf7199c1308dff1b6a12146fd4dff84c2122c6fdc25f02e537d612b80df1b4e171c1638e1907460ada5f1c2f517c536f633394fb07be16142c18031044608222c2c66729f6160c34a833289df47a42838f02801b0bd4a02800d0dde161c27785250e322bbc0c585850e5936e6027804d1e35339602680491b710bfe22691e919a60bfc6618ce50a0e36f26f5d045043243ea6f2c12d2c8d34e609383411a7136f601f8efe9a97352c7e380cd007d354e6a995151ee936de10b821f1fa136d6a6282292cf654723aec04b1c0d0f5622691e91fe6353c7fb8de51f863fb421386d709e24cba034cc5f089a34948f480690d961d7436b8db51ab236dc1ea803f1a9535666ac803f20290f561ea8db79aa654c46f54d39889a10e47828d391e123bcc77f842709e22ac21eac4f108420f526d3c055044601d26b3c3ad1cd534fe7448f329a574e9c6a54971889a47a420183fb267a408215ecfeb05ea3f12037c06f1d020af46d38e611a5639dc7438e8480df031c0688da680bb0174201845512e20bd46c18f3d00de38aa4b8cd671bfe3c5c037c17d12e1017669d805d1a7e01bc79e82191e1d01bea0286ef1b6e38ac0378dfa9b6f1bac385817d037934fe10b821f1e2e38746ff4d3b8072141c22e82f51e7236f469f953100924a7a22ec507007234ec6db8f15084e012422e86c699a311346928cd1280a1bbc36c8db51eca37967f98d4f2a6237926dad02f1bea54c46ae4cd1889a34946688db49d130bd47884d318d2e55cc10b821f04be33e46ff4cbb841634c465d4e7d9a9a05dc69e4e7b9fd2387c0be8f309c8b3fa40bb8f309c3b05f495c48f991f2390c807817d1e9d384e21194ef007e1b5c29b932e996f32dc73d83bf1cf938362838df91c0f01246da40c1819a030472a4df9807252926f1ce751fa63f9c1098e9a9bc302140cf81549ba314dc1ea4dbb81a2381a665d1e9199632ec3634cb79cfe34ac73d8cb71b4d330e095812902463be265dccc3197535d66e8869718e935066dd8e1d1c1a37e470984010675325e74f90c52162424c64b8f289a5f049c01f452d8a7614dc2968bfc891f13c424749679bee357c03c896697c704b408586ef0db234bc04780791ca639146e2821f17c534be6cd8d8f192e3502636c05118d91cf674f8ea31a5e3a5c39e8e9c9a67082c6648d3180aa01d267ed0c5080242c264bc21f19c51cf6096821f080200fa17fce7f23d239dc7308d2b1d0a39ec0938f2c85c7326c64f818102fe36ca020cd31075a34ca004c04109a6010400484d50992433c02084c909aa0704181851906f204446ba82e3129a246c028916d22e239746d191611ece0334213871e85c70de4088809d04c23dca020c3790222172c0b9809d013611ac088837902da05cc8e285cb008201440f18e1903ce37846ba80452aa61864171822509b206849f1422580a205b435684c713221a940cf968080830de40888173013602740b683030a320024178804109b206741128f7304c233f2112c11106f200241788d7519f901061bc811102e6026c04e816d060614648e280090c7a172c35684c70cce01047b98075004a5b54310937905fe1cf2020c2f10416079c6ba830b1c0a08940208de31cce3a7c7518e911d12325ca604f738c7a5c6c3108f6f8922554403a4f679ece45bc1fe91589ecf100c1fd91629ecb100c10f85069e5b087c01f4eed85be37826bac229045e0c2a66bc0390252042c3778d750192433466b90bc9bdf37bc06480d11ae137be6a680cd1fc1378e7968fe71dee3f4c7e08507038a14d49f74d239a46378c0608d4c9a4b34947768dee9e5b358c73cce791e593bb606680c71a4137be6ab80c11bdd349606480d101863492738ce711d2d3b9684983ad21511a3e35686910d1e06c2768cd6301a2030c9d68dc49d7f3df46fb81831e15115e22d845713a93ace8628cd721753a6e7f08fe71dee100c2834cd1809200e469c8f091e0a3be4a98812b19a138ee71283ad1c753a1ea9884030096049c10f929e9cf305f470d4e739e420eb47924e71875a3a6a737c0eb08065e0a677ce5502fa3d824a8c12512a102b601c81291ac6042cae386e90dde4a540568e511a4e395c72d8427043e100ca1e40ad809233e4677817d043e02b47ae845522f5391e09681251cd138be0bb950a9c33014406a807498eb30b463a4e178cce04846a2864f23fd) (ReplayFast.packedGroup 6 0x170c4648582844b0894aaa4219843239ac75643c79932026cb2f86a709a2065402f80090b960f1c0b6848d1ffa3f9415f85cf134a17346348011045a4d642a291df194757244cb87c9135126962e795f51bfd0f1e333816904de09747418cc3134a52ac1fa83ef0b860f1c2c14c9f99c2435264dcfad0b9e3eaa2c2c58502d9308e40f84511041269674180d70eba40444d282c11fc92696366850701da3b72346d1e923ea0f4e70e84ee832b037c0ca8da706650656268805f238a098c1e98c9b1c6606521d3ccf91c69065606f8da70b963834af483f5190e05744778261277e50ac0048195074e1a3410584570e2a030c4d28ed11b551c569df8c8708ae06f48b5870b0e1a53fc38a914120fe558482c445781a206f4386870f0d96216c172419587ea23bc22b8075103e082c0ca882108a2308c0de916b2a461c3264dc5cb01be002402f91c51c1a0f4c131816d091a099c130850b2cbe037c6d3826309a257a47198b88990f012c6dc4b89903e20842289116904327844ee89db11c2275a40fc9f313da27c44d9947d13d50f4e06f85cb00be098c268826119760f4c7fe95db0d1a08c48f48efb19ba1ba60ae81c50dd1115e4108815104e2044470881e87a7172c02f80df1976369c133825704c6025c34a84d104c2199cb2f816d105e043c6fa868d00da08c44948583083a0ef480b83d31df6049c7fa43d399321d74ba4803d23d2115c665932b0eae10845c483d28e571cac7474c6f819e3812611c0d1190d269606880c31b56328c712479d98de31d237ecc231936373c0c48edc8de338ac73f405f813a017a2c2c2631d06035c6aa8e9a81af035c70242bd857a1e720e8c1d1058638120e8cd551bc5017e02f84c70b0a07440ba93e31c6507462c284c703a2122c241848900be134404d80090b961bc437e89a31ba51bf6a18826106ea099c90385051ede0b1c66686fd1ace39a237ecd3f1da11bc62c284c703a2122c02f84d100121bc437e89a3869a5a948bb46fd824a1bf40678dc48de30dd495c8ec3075a3a9a2c2c4c703a250c4245848900be134404d86a7001205840d885850de24f8c64f46f182ee05fc7d2458584de09a413186670b96161470985050b8e4f8c66982bf2b92265c4d489a528fa268a2c2cc69002254142a2820b044b13b472341d18916120c244805f09a2131c04b809b0d4e0f340c986670012172c34a86910c461bc40b680fd06c616140e882250e320e8c1d2814d1c66398e41388092aea20120e8c031039651140e896d509f209ca38cc36302921c6237ece2f1d3116161e6819304c20dd46d3825704ce161470685048de3026c1e681930cce098c0b0826904de0974709858318d20044a8294fb041613b47238e630dfa1bc2731c1771f1a0ec47cd4e4791de391c37880cf037a1c2c37587151cce39949f98e629ccf4fc46b18ee305ea3b7a378cee11e42399c78686f11e31391e72380cf037a1c2c375940507623aba723cea11c5f03aca7080d12185374e73983b1075e434a6e2c1bd0e161baca028e991b670ec41d78ea899a738140ef410b9a7e042a64fcc9b193e06046d94c6f8762571a477c1291c8d14fe6e285cf1b95077e7508dd301da538202fc48b0012172c02f84c70136334c9fe9505002232ec29f94310a8a47f427688ef2e92034c0ef48ef9df20eac77e453f813631a404b84c705720f340c984890906122c33386950d22188c29f816d28220d8c07e927f0e330e940aa453f898e0f340c9866704de09742c2858309da14fc1fb974901a6077c77c8e611de63c0477a8c6f05ea0fec47741df9d06141ca0283fb0dde3fbc7e4871905ea077a669c48b0906122402f84d1098e0ae41e681930cce0024717834d062e45dc105822b267a334caa94e2f8916122402f84d1098e026c2e58cbb1c5e50c48fe8cd31aaa034c7fe4cd38cce058470981b10b8e532c06b8c9919a63c0c95c8e7e9c5f122c241848900be134426394450d4e0f340c986670b961a5434886231c2605b41b180fd044a035c99e8cd32e91384e1e6819304d209bc12e850529f6160a6b0c6670d220d7c3114d5599a6406c7818e7f1ac240a2669c5cf19a5035e06980d680bf00242e5805f04160d3404d8cbb8416004465d41db813601d202fc4890906122c00485cb00be13446aa8e751dee3f8474d94050a0e4ff4a8286ef07f63f047ec87191fbe0bd4b7291fd09da145c0ed8fd29aab037c130826306ea3ff46aa8e0d846200426aac0df04ce05b40418da72bd214148fe8f6f19a60b1c20180b9038a3be4374c5071ced07160e28e611a7e31bc70641c58a0e1e7202fc48b0b9602fc02f84d11aaa4ff40088c6904623f4c73a8ef71c0a3f040e280eb280a0204a1c86e89aab134424484830916131c7f280bf04c2098c0b6808304ce14147b782c701723ff466ec0c71bcd1b6e1e783bd077e0fbc78040918db63374a9a400f807a012c093871726561b6c1de800f0dae02441f78d549b23087410a821b1c5d363e6c885cf1b1d360e2e78d829bcb173c8764d719d8e173c7644d3d99fa012c0018d3d1e523cbc7098f2699fb3a1c67e4d49825a244c744803d0db64cac38686d7001e35240488d709a9304b401f8d491cfa3792744cd6f0dca3e22697cd4d1fba3bdc8f48d2f1fc1337636b943a8e7b1134743873d0a0e337469e4e079d12)) (q (ReplayFast.packedGroup 6 0x2e24006801d02be54cc69283f50e7a042c886845d0e1609b403382170a5a53cc6cd445d9c6606f2136c70b0e1a4a3422e8cd104da1b2a39ec6a7074a13be7198c22803b172cab286950cce00240b78265003a1a5c27786dbacbe14d48b5401d8b96559421c801d041614b46368a0d2cbe308a00ec5cb2aca10e434a8667003a13be1d282a1854248243f6401d81a2597c1fa8c2305ca30b4ae3826f025a00fc00e400d800e122c2e585392aca13448f48485091a017c0048b8903a20034a998d2500d240946ab8ff11e06404c09383d588520242034c75d07aa34e4034400d8012001c24684850b9614e4ab28b8900be134424586a72e9207442e5956523d210e462f800d015a03646d3833b1a72003c026804b1de90cee7f68ff71f86123c6a7400f9ab21b1c94687571aa6108401f86db001e353a056d65f1932308a006c0cd1ab5001e34886a709a214e402f85cb03b2001c19d84ef0dfa05ac006872b015a082c664805500ea039c0cfc19f010a0aa405e472b992e0ec460e40ad91de05ac02ec73d076222ba006c16b025e0d8408086670012120c24484ad281a03f416b8b8923fa3784073800d1a660172006c6fd11de45ac3b682bd001a1cac0de405d91de017475085cf1dad017637e805d19ae0afc05646fd819e37ba19dc16b0b962f8c0cf833b0a9a01cc98540cb9bde034c0658d5686771bf466585cf06763fc25f1c5cb01ce32ec03784efaaaa151c99e87bf067101be69286fd00de35542418489171247f2003c6a70012017c0ec816b02021a5426885390cce172ca99826504aa160cab284ef19a6001c8f5933488bb012c02480031a39001e47785cb2aca54cc69283f708ba45ac1728be319f2571c69880071b5d2f8e8b58439074a308a22ec8ef1a4a14b42958cdd2b8e33940038be319c5001e69d845d000e37e2672ccf11b59117622e955727da5122670cc2b083933761d2853499a70d8434886950cce120c24484ad074a272a668c52d0a561b2a277ccd300df34940378cd120523fc410f84ee85ff34942e5854503a201bc17f84ee99a734942e5933d2aaa50740e88f0700de141c668852b205101be0378e7e807700e401d80371a59332e7e88ff71fce3a1417a8d94985700acaeb4bfda3ea37bc6978fd8971357a419291d8941b3eec0bb8f68934730b46ba8b890b9e1a5a256d4590959142e900850a8a7314e44d14929925228341618bfc941b24a437e8a0d02fe39ca5fec2c1075e3552506c6fd1d4238bc7394929925242b24d1d4310c72172c2cf923506651cae387821d0b9e1cac38586eb0e1a00e4a0294ff1ea124a689d85cf225d1bf68fa86f11fc23a446a645398c7214e424593588a731a4434a863909ca017c33385cb02d64d642cf83db281a141404582eb00da300c2a54535925228442948a0c85cb0fec172452b8a6a14e42958bfc842f37ac10b821f20c90b8e17186fc925314ccaff490784c24d623dfc61118550e9e0168154857b1efc81341d18b9615146db852d1fed042e092812d1e6d017e263805f0012042ca5e892506ea54141a695e9041608aca1586a709a216141fa82bd02ba05840e88c6f1bb2027438a8e79120e0e9a38acc230e290af60858009297a2494a8295e900be1a9c268858507ea0d34115942b041601b41ba8667012e0274b2f82bd18de31d434b8715091a121408781691252268a38ac715025204947364c75984630b463a85cf171333e46ee42bd801216141a6820b297a2494a8295e906ea199c7ad82bd091a12140b489a3862e268a2c2c64f0dd10af61fa8584832b058415e410b813a017c085819502ba3094374c0d5010234dc9f146979f6205dc7ae468f9f024ee47bf468d9bca4242136c3f922ad065608585cb238a06520efcef70b9e3c220e2cfe30b9e40ba0cac0d501024f8c05c868f2ea5042e02f819509a2077c0b081c51c66042a112d6e30629042e0ae88ef18de06f40b085cb044a042c04d8c6882171c2c37587090e3a1c3c1368011041608b4346810b0c721514286879d0d2e54a474a93b91d1d1a5e74993b91d1909b603985a30a9a19342e185210c72350a112c15d02c209b4637809b0d2e015403a822104491a5e47781bd0e161bac38695e919920fd4643869722d61ba46b88ecb007a53fa374d4051e811a5e0de870f2a52115c01c8d7084db23bc63781bd0e161bac38780090b9609b404d8011041608b40858e9d1b5215ec74f410ba80a042a136c8ef037a1c3c67e8c970d2e1ba45c4826d261e0c525c4d3bf1a8239bcb9146e991de57a466483f5190e3a8401c8456838b017c0ca84d103be057406b81fd02c2172c04d8cbb002208b47fe81c502c23fb477c83ff0dd107160b0815d038a0ffc7fd49a5857e2674228899a8d1b350c1e3d3592aa907f634686f083bf1a9c268819500be0024b2f882f01360f1c0ef816d091a38cc0fe479d80963392137cdd502fa3b9a0fec5cb03fa0044105826f07620afc7998e21252e3e4a137d09719c2541c3ce41fd8b96528413783f5123657a410581fd134a572415f94991336267c97f89a0934b33f43ce90931e42426484a9091009604946e8479d825a42747408ce084df50745c441df89a206541e3805f0f3a077a112c3b10431077e12e826f04d205a4637809b0cce172c0ef83b105820864634801100da005c11283f50c9a) (q (ReplayFast.packedGroup 6 0x188c2bb85a70a0a0b5c1948b7d05fe04bc0b0819904ea017c15c84ad0ba61ee43db87950406468c3ef81e501fa58141d38aa683cb505c0f2968309f7062c5938b3b26122c6a256cd25007614b429582bd07aa505c31787e50fc61f743cf8733239612b427782f902523344aec44ef875a0d0c1ab87c31672525452644ada82e1fa43a98d2500760eec1a0834308ba114496b91b31a5511765d58a6708822c621eac271074e1f943ee879f239658141e9c18b292a2a7a1d3d2d106f62b9217fc64f02d61ba46f442ed80060f340c984891c2d0b962c49485282d0af658a879917fd09c65198533147109b68548fe102f63e2a135c3cd032612246a2425183162c9c2e48b3a842f085cb02818b153e172454d421794664b4451d41fd825252da0e2c5d50f721edc3ca91a30fbe0714a0b81e52c0a062c5938b1b16422cc20f2ca811512077e3189452838b03f4b02818b153a2a645908a9a81fb28cc51d949928a628d202fc04f009a012470140038012000c02f80ad84560d3202fc4c700bd01be01483a680bf000c00485cb00de017ca1886b3044a0cca02fc06f0006017c33380090d2a1a4407e848d090a043c26881e5062a4b54056816f29a6188c0e593ff0e320bb41058229045a00ac03b808507e2032c3ce81b5038a115422e870b0e1a4a34365808f007a019a0e2c0cb17fa3ff46ff81c503be173c0938d5d2a6a4062056c0090cce000c34880fd091a121402f806f021e13440f284390d4e0c5434a815f04be096413593e1074a0ce42c181cb27fe0bb4039822d259a02b463a89a30db502b635380ac83cb1a4434a86670b96139431181cb03ca05bca5084fb045a152c0458c030e310796333869109ca188c34a825904d631f4ad88325119103f634a806f0006017c33385cb09a20764080816b04d6022c07e8c090b9605ac13581010cce022c07e800902d6097c06581fd062a332402e8c970762328202ec8ef00b903f631c95b103ca1244601893480df000c02f85cb09164ff40b9825f00de50c48fe84d1125101be02f848b02d605cc1e681930912120c00186670d2a1a446b083a500de12b413589ca80df000c2e593fd0012017c245817304be05ac1e681930912199c34880fd09063584a06832519920e94aed81cb0d2a0f741ed8501011600cc028806b029a398c235806f2b8e0ec473c40cb8dfa032a0dac52b05ca052e8ab83f92295042e1d69104812302fcaad8d2480d340648178d5d1e123fdc8f68127012101960278dbe802f330c73081271ced0036006817b02ee3c92006cf8702fe3b82001c4c70005001e1d783b121c9000e001800d0012017ca5e834d22ee01b4003400d8012017c001837504e200240019505297a2494af4834d041601b402f800d28560e94aed83750cce13443538439002e00740b5932300ca34941fa8715057a39e417285cf1dae33e4283853e80cb032c8f483d30de100762468485062d003633383cd090612240c994bd069a193c18b806d0d4a001e2b3857712b5000e02f800304e2003400185cb0a72001ca18854509a2017c00e86fd08aa0194395815f03621a5c29a8fb32972366a032c007001a0bfc02f853909a2001ca188003001a002400e85cb0a8a05ac032848d0a8e1154346401d8b96151400480cb03a22ff48f490172e92173c6ff81c51aba34e41ea400d8006172c29c800728621514268805f091647f44944003800e50c435384d10a72017c00485cb001a10e40348003028e052c1b98247272a0fd412880352bc621c43108c848007002402f853909a21a9c003800d087201a400e8c5f0b9650c42a282ff03b2578c087927f042e042c88681b504aa05d46c380c9037a1c2c386928d011e024c001842919a2459a0dac10b0b9650c42a281b51a4a11740aa83f50e1609b403b928d0a5a023c6cd4217842e31b412a82c72ce90bfe0af87bf184a0cda10bc439286206d427740698b9650c42a281b104aa0b8c61186da803b00342e58539000e50c42a284d103a2017c21c8009042e0bfc0af8ffd003a01a217fd4310d4e00240d88255015b02b4ba4425581b231b416380ba842f0034003943109a214e402f816b05fe007604280d918da0b1c05c400d891614e402f81d9000e13441328255001a003ea109176801b0f340c98dbc800f134429c805f000e1234242848b001a003c00e82168a8f3644296875d2131115639e810a842f1bf4353843916fa00242e5816f042e148c2a685452aaa151c105850d08aa1a5c08581bd0e121c7434794b91aca4ee46b4445588aa1166092812d1e75115622a83ff216a0ec487544558dfa115422c803f1b0111667cb8f350d6e35f222ac6fd08720ec44898d4911d6238c3e4886c842f1bf422a8d7f0d2e042c0de870b251a1d745c48459042d1d766c88e0688b314ac6fe44558e7a1a443338b8922b6188c032868d064a3322032ccfd0a560ffc22a8459141a019c0328c9a8e7b04940968f210b9e3cf2346c6fd042e1a3401f8d831ad5085e1d886fd1a7a3522033cd8f1add003e006805f000e003c00ec15f04e1003e29c800d000e122c02f800909a210e42e59749001e15342a295550a8e01cc00e83ef0056576c05c401dacbe3f9464c91df1349003e06591e923ea317c6ff81df1a72012c007400d80be1344003848b0872317c242848d0d4e14e400485cb2aca) (ReplayFast.packedGroup 6 0x7f60328c6707963d9c6378071069a082c24181fd08b90036633800d04f605ec2e7913289f7278c4d889c12aee266a27cd1692196173c8b9426fa5a609bc0bc81771b8113be0bc817b1c8512b675f848f1bbe05f4778448f82f205dc6e644839ec23b4c7b3850688bb173c76d4401849e431a1f6cf611da632546ce43d39c8a3e4217fc2ff1b410cee2838f6c85ff259c1d886ec84ff0bfc63888311ef109de13b827f067642aa1e5d1db1fd10eb67db81771ec50eae78281891be109ee13d8fa702ee3d321d3ccf91cb5066e0cd939686fb15a42bc843686770a3c836432986d647c2032c04b00c9012622b80492a490c266648c870d95019e01e803700cd0bfe6388eea85eb56346154209ac6e22141d790e08393072410442ed84ca4832161c12d0e2d0a7e2cf95b08507172c15f8ca285030ec46bd427b82f605fc7774277850209fa138cc9f1ff909b623c958d269e5b52135c25704ce160a12cc6670242193c3b04251a97a249210bc56704ed07b6299852916ed005e477801683cb09649ae41db8486021a0ecc4210e2d07162d2843a837319642fa865a8113022405e4007800e2b1a0ccc007156d06560ca83ab0762402a0cad0ad075a3f920c8ce732a16065201fc90b078a00fa001c4d500050506a7e830902a9047e31c944281fb12145c440778ada587a01fc47b0921001e2e596f10a662b82001c009000e000c19083750cce134426386a7297a54141a683190c9e0c74aed91772bd2082c11585670aee15d42b883f503a649fca06830f285610dc0da8b7d00ee04849cb80bb01d2017c01f80fd0a6a064413682c30d9a04a4ba4403f96fa00fc07ec3ed01530afc6bb81990f9206e203bd1770aea014c08f8077028205ac2c281b280ef00cc49a83ca800f131c003404988020ff48a0400f813605aa005d51d0c7207b2003c003000e07640078003000e513407b808e800f003c00185cb28621acc00580f302ea00242e5800f28621acc005848b044a121424681030006014c333864f2bb645dc8c08849066a36d42ba930f05ae47141fa83cb05d601dc0a08097036610f404f84d1000e401c0248ee4800f06d405480fd0b9e001a07ecb7d1226071407e883911ce25d444e40a98152173c8108d5d04f64062054cfdf1fba09ec6a6404987620ebc86f400b801e002400582250f7e309419a400b8202003c00184891c2e002c1ed8049011f05ac134816c8093014c33381410c9e0baca06400b801e002418a81010006122470b8175286247f4268864f05fe37eca848cc900be01248038c6f032a38ec01c812929c206f400587090e1a1c3c94a8cd11d6602a48988285210d012602f8cc9278201240ca8039025206f4386870f19a2216c8af4049a782017c66486f11bfe25c401c812b19261b1c365800b251a1b8c04780491a4205846f34049801653d480f400f8006003c02481d9821e5132024c049001e000c2e58101289a3514017863907de5552057c283158501260078003289a043c07b816b02da098c029832b046a076a01fd3c10a5a173c7508fe502521b3402780491c29003e00785cb286200fc2a286390a1500fe01f810f090a1234081800f285650c400180530cce002426886a7024205d432795db22ee460453185770aea15c421b83f524be0f2c3118b7d05d60b5c19481411bd2027c2c280af18be01d411a82b9038a03f42ea87b70fbe505c15e90f720523ecc6cd812d2971071653181c50ba61ee43db82030fbe0e9c5738ac915f22bbcbad8ad2838b0af413883a70fca482c3cf83d307064eca07ecb7d14c603f42e987b90f6e080c3ef941709f65c540ccca9114d22a0453988e1151103f615e94170c5e1f8c3ee873323960be41a1845d08a2296431b8b0a807f003c61286a50b8e169c2ba85670f7e50aca18800309a21a9c93f83f5086e06d401f8b7d28620fd435285c70aee159c0298009272a554c13a81610dd2026c0d980750242082c07480fd03320fb415f81b99aee28cc5178a3511c228c20ccc535033209c415f83891b0903f60d980fd07da001c7e740fd8a6a3f3c63781b9032a1b34027804906fa388a01fd42b16fa30943df800905724e54020812f007e0cd40f781990ba61ee43db820323461f7c10b404182d6098c0b6403fa72a0ae40979509272e05d419a81ef1b4e02fc04d80410baa00fc2e940418f721edc10191a30fbe505c12882d906b608ec5408a910a262a2201fc1b5277e14b407e8005008200fc755848f1d1500fe1d6812d007e3af2002c12929c2001422b40fd867632dc1a082f51a95003e8e285cb000609aca18800f240e03f4aa9917681fb172c001826b2862003c2a2920709f20bb41e681930912122c33380fd0c9e50320cacdb31ce103f630c86a50aee47cc17f400f85da56ac176800304d61224241848b09a2003c07e8195021743540858ffc832b002400795db2bc250c41e6819322ee460417f85770b4e1414097816104ea2df415c81c4801f0f340c980530cce0f5c00780990c9e0bac31140fd80061344004826b28620bb40ba83cd03261224241848b0cce576c07e81d902da193c8c086230a0a0b5c5be812f001206540cc90031d7203446b1419987aa0af20cac12f001206540cc829f2099066615e94170fca1f743cf91cb09de436207ed43123fa576c0ba83cd0326199c32791772302)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x555434f8cd9053a005cb0d8cd88017193c0028485091a122c2e5800d0006199c311815f097e132400587a30d360d8c615832507de00749dd920725dd002e0068005090a199c246862302be002c002848d0916142400684c5033a132425f80030cca00d434f838106c604443e58b7d1922017427d400b801a00142468485091613140ce86670c4613240488003060208940e58db500161e74af483cb00ce082c11583f508aa10fa02ed3612009005e6488cc1199e2dda002c003000a0b8c08085cb0006003400b84bf000a199c02e920704ae55943d685c30c9a31f431c84ab10f2241c1b1940c80bb005c264800d000a172c00181610136004411992ee807f1d2c379401780ba003425f84bb0322005ca0e83ef073630aa00bc0030662199c00680050976064434d803f020212fc0b084c50992020c0ce83f50136002406b825704ce0dd42c19005002e242c1e28dbb004a21fc03a820b2d86052a06bc3cb01ae02a41f6950b0a6a3db201fc0830c7200fc12d419180061eb426484bf001a00140ce819103cb23e429a8e5f206e3db476d80c32a15064608f851904d209840f480cb869a4bba02ec09d000b003400281a1000613ba002c005001a000c2e584bf00ba0c2426487ad02e60d8426283090c9a170c27386670872032c99e9554819710e42ce84fd2c96272a02ec4c5001a001426484bf02e610e425d805d0d320d84244887926950176001800d033a001420f84bf00ba132421c933d283a34947b388f90a6a45bc6d28e5f0e3e458a02ed239000900ee7b692b91db50016264800506fe05ca002c4bf001a117425d8c2b07de131400181910d361a6425d84bf1856242c2648173033a199c2e5800902020bb40f280cb091e55541ef83cb000a556c98a82a9297a332402e8218800b30ac073800504160502002c03b023e0f7c1e580cb07da02a400283028323000c25f800d032213be3e593148323117426481730012000c3d684bf001a12ec2e584c5033a34942779505240e23e40c8896689df1eb42e584ef1a4a23e4611830289df18e408f95ad03d2039c0a0448f8c72167c4e5445d89920dcc0b944579e6205fc857419180e2064221fc14b07db0f2c68f8e7b0b9e0d7a1e3c0c3019234a21afccef20550c0e72a8d9d00f20fb20a5c4572a4a01240a5400d86061314006848b26a50c262a5822d2a5d0c0e006809d099205aa091c12302563cfa171c7cb19990a9e0678d9285433db479885cf1ec109ee2e7913e821702740b540fd8ace5b4a06bcc6f01ad01a67078f8503063c8a006c00d099205b425f80f302de122c262800900061994085869b02da05bc00480030cca172c03484e7049e03f4977826f81be383207ec0030cca00240b7816d091603cc085848d01f901a624580f3021612342e58069053e1512034c00327c603cc245827b00d209ba13dc37519b2093a137d1190bce09ba085c0030b961eb408592070f564bba085d3e305c6042c1a6822b2856308c88c410ba7c60b8c2f3810b04df4294130942b184509760cc825c84cb39547da81831ec10746237855e833320d47dc4069ad863afa007c3cb18ce05dc21f83d30b9e3db2006c00d001e172c245848d00d2559412f935880d3003c246800300d203f43d64069801e0034088837502d2132425f80f3091a122c262800307ea0a9c8e2866704be0994a50819904f61a6c1508d2500d23ecc81481791ca501a6137827f08424bc40e880688333199c15e8c91030a066434d82a1282e5d7c3f283430f522d6c5b48b7b26122e0a153d1c52942207c6488820830b09447be8f0b030a403a13dc27b201a3c240c28f7c84bb14d48b9400d80065bfc006424f8cce193c00e869e801b12fc00785cb00060034245848d090a05a412e824f00e608b405b802b07de0f1a127c4bf0cce152c2a687ad0b86093c15391eb18f9097600184c90b96131400784bf01e612b40068485091a122c631866701ce31a4008822d0606097434c862306be4d642a291df192227844d8899b2aea270212ec5cb0f5a4d642a2400d898a003c25f84c904ba000c088800d297a1f2c05d400d801e1214246848b0006131425f84c904ba4f8c14180370196319c1e58cd901e6199c22a845d001a1a643118325171252841fa94c7036a0c2436b425d8006319c1e580f3091e31bc245848d022205a403380e704ba1174492822b2bd2142437c83f50a6a207c6e58f5708863d7a22ec2830796115422e425d8796246c9e2807508aa015412e445d99221b52141cd791b4a173c6ce425d99921004643845684a309447d4817f1de109460bd9332849f1eb432691d9064a1482054c0a91d4908d61a682fe801f003c2648040801f000cb7f800e8433093c64b400f898a003a0fed3e302d5003600683ca81533b6c2e78ed2801f13240b584bb097e002408080030b9607f434d80a900a6048412c831d065600bc31c83ef001e5554134823500e902a60b593e3095a02a429182190b9633a414185892b9108660b5800f04ba31a415840a982d64f8c25683cb18de33a405495e9283a4cf411283b104a20862054c7cb04d2047c5be8535015107f625f84c902d64f8c00481010006172c3d681fd0242096407486390a8a319c1e584ef08b9120e0bc8e4288bb172c2a283cb18de14d4a708eda83fb0fd40b593e30b9633a40fe87ab00e1) (ReplayFast.packedGroup 6 0x10343c296b886c71b04253433b9be6062478342d185a24c5a194c56d0aea17ba104c88504123fca192c1930852108461b430b8c820e1c16c96cf23110c262df95a486033d8cb148fb685ff3d647b6850f1e3d03de0378c2b01ee3a5a171c2e302fe05f471e42e39e9206046e342d18e861ccca3a42cf859a0b3c03a42c787060f62159c2d105a601d2153c3850706269a151c3870716266214ec65f0c8e4c948d440b381664e0a14cd4210bd90a161c196e884f74d442c688d90fc909be8e491bd0ce9099e16c864727b10976667894884b74b3414d4259aa5a4fac45d411b8df6046a12bc2990546160a12ad02d1ec605f472b424f8c220cd2125d07d050a0a247054235846a37b478081831eed08d611a8dd702fa3ba211ac17902ee370a117c1b518b63262112c37906290886b768a2484335cec81a41ed8b5624020f2c621107d03e61fd80f8839738cc80041c9819a5a320c8c4bf032106d60978c2c8337163466a414b841a4fca091c221039103f62c5962e81f7032437240f9819a1c7a072c39301c903d6ba1902c81d309ec89940e78712187a072cc6b06ad01c60388d1a81c3169496140dd9eaa3da42878f1c812337dc9f38d5e81070acc12540678c7e1904321864526822f52032c195212e438c1d78ff4800f07b4003405fa45e48f43a0404583d2047a006c0e7001900ee16482c700e900d606880c31ca100763248920802f513c2ea400b875a40b2003ccfb16f50016003809d00060014005801704a9001e003848b0b96000c002934d0016481c02f80170222043c11284d9007648e407280351b4e011400e815f2cb5011611492d50d8900769a680fd0d3a186420f801d00da08a42d28044803b0074033405fa85203ca01dc48b044a03f434e861909b203946d3942505aa169403682290076011407a81ae802f001c001800502ca4482005c00b013a000c0058005002e172c3b184d8802f002c0b180068017001c00580f30916000c002934d0b96005c18480fd247210e408c84d308ce093c032930b00bd019621c811901fa199c06e80bb25d24e0202fc0910105005e2e58003000a4d3400381cb00be044400580f309160194388846b297a005c06ed34d2dc60074041c5350469019600180050396136202fc5a304b1011621e858103a624f201dc0db0e2202e420b843c802f057c97740078076001c02f8017000600149a6941f289a066c017802701f60fc413081a5095e5bfc13180450082134c1ba864f0202052c312901d259e2aac55f8abd25fe2b2202fc017000e000c002806500be134c2198c250d42066c0854065800e172c3b1805f8006001426c801700ca05d43278003000a507c090869d000e1614195934d005e0fc402f80e9064e0c7408985cb02ce554c35980a91992000c002869d0ae2159c9a68667281a4c3c0da916d1c6e031c6498c4280cb000c00284d9002e014c0038005000650a409087cb188a507c18e802f004e059c1948003000a4d341fa93e3203a27c44ce89c32aea26ca01dc09d000d005e003809d00060014003803b002e172c235803b0006086201dc007013a001c06e80030b9600ec032822f285d01960018005269a172c01d87ab09a602a41fa916d1ece0024867834d0b9e034c105833a8077000c002800b000e00ec9a683f5006a172c0b3815904c2134c9a68665105e09bc80e811f061609749678ac9155612d455f403b800e059c0ac84d3000600149a685cb00761accaa994228077001c00593e3000600149a683f5015245b463380ed219e00ec2e7821b220500ee01c80651ece048c8b6803b08b61b3201dd01d2b76031c0698e1e802f038426c4007800a000c33380070076002c090864f01f2005c34e40678b9614d481b8e5f1b4a030c3a8403b8106002c0018005006a001c2e58003000a4d3418492390b424d3c04182b900ce002c26c81e5089a119c0b58173001204bc1b08141058e298c12d82570075024604892dd2b8d020e0038067000a000c26c800b08ce172c9a6830902d64c2c0418173247207941b085a5269e050403694230aee256c17f40678006001400380672845096e15e858907aa18bc06b425988d6136212bc3a7206500d6b1d930723ad001e01a80070006001412ac5cb044b4a1c26c4035800e002c01a8224846b440c97b90d0844b172c1128007000611ac03980bf01b6002411a42258006001c10cc00509b100d69cb816a800f000c002912106fe072c0058003000a4d342e5920700120ae40ad810109a606dc1b9825f04aa047c5be83f5000e09643e5941f09120e0401a4007a69a09748b6901d000e397c6d28fbf28963db2003d34d057a001ca0b87e90ea60edc1c0941e8397001400181cb0d16094a0e5c00500064d342e581cb0d66151400180050b3e09d42bb94228397000c3e5800b275e000c002934d07ea134c00484f90506433c8b6901d084e173c2e68b5d15561f245ad4191873e2cac35186192715052e33387612899035e2c495452451024673c8fe481070a9c691406789a6508201acc91203a2d745298aff2aee2aaa00ecc2d1f79005e2b8940d01f90036a578074801700140019428800b0034002815d00160014245894280170034002815d001a001407a80030016068498a84bb1156057c1ce400b8976001424585cb098a000c00584eb09ce13942b886152956)) (q (ReplayFast.packedGroup 6 0x472395cb6312f62ab230cc3eb09be198c237840d0f8a53e4a3787670c32154a2b2c4dd0a661592390c46f19051c7e68985388e330e1c5ba47158c92490423791f88e0718ac1a186be8dfb1f7409791f68a9b190c2a646f3801228ea378c1372ced02ae063844301551bb62c985050bd11b2e2c986ca8dd314b42f792e924c11b8e1c3887a8db708ec3ea860511691b4e1f5877e8d9708dc2bc42aba5f60aac365408981b64c2a003c0070111144e003851284af001c12b44fd800e13f2135c00704d510fe003843e81ef001c07b46cd800e543a176c00705d9042600381088d97001c629430f800e0c3a348c0072a05188e00389ca8c3f001c92c408b800e022a30ec0072ce5183600391e08bdf001cac04487800e121a14dc00705350c5e00383168b07001c45b4579800e160a2b8c0070c450fce5488a8d15125a741f9456987d65ab2278c56f0aee17a2274cc1507d62f72273c5c12dcd1396313857884bb097451144a18c860d14298865487e7190c1f9404380862f8224fccf72b15096e8eb800701b2096a1f9c5a92d310f3e4fd92f913e10df6a09818a864b0cac9de83a8860f171463e42c98c8219244fd42c38c82195212ec9e508a227d20c3c25d09423dec0c38df284bb12848054227800e54320f2c2ab075106061c08180832716e430f413f8b721a42059c2c9016500f62d7803c8233185c0f24101896a48cc94285f5081217fc97e849e81070fcc041408d806e2faa031c59d131101661bc813e80930234670403d8706486a003c0070202058c640400783260f34113805500ae1b3400384d1020200f420f8119196232cc02c830704b900f61138007098a012468684d1032600f42148c3d000e089c26886cd0ad215c4035805708d61bb42f540498d9a3442003c2270d9a064c1e685710ad20df400385e90de6131c16186db007b139427388e511aa149c4684007844e064c1e6837d00a6018c366805700aa011c028803d0de60b0c0038325084232cc6538c8b18aa04940be80488587014402b8193079a0df43668d0918b2108465288c4844f089c26884c51a29016602c81931a0a0b0c673422789ce13a41f882270de6064c1e6837d0ae215a41e78caf194e108400385e9098e32aa003c4e709ca001c5bc961517010f3e11386f303260f341be85710c3a13942b484e90c1a016436596d50bde172c2f69269059e4c9c1e78325084205a467543cf83260f3465f837d09ca139c1e78d0909e232e21e7c1930de21dd43aa83cf0da60efc68145ef80b2064c2f786db8842341a2f7c193079a32fc1be8d0709ca139c2f780071a2113c6278953b16ed1b4e6808193077e58d465e46cb80b2089c3798193098e1ba42b885690bd2064c1e68cbf06fa13942738d191a16001c2f7c19309ca139c21086f116f22e043ba96150eaa50cc68142278ae213942b484e729b615142f784c71956139c27483f127ae089c10584e709ca1514a6d94b30b961b6c3798193007a1b8c66386d308421bc43ba87550d960f3c09683bf19bd1bce68684c71a1d1bc621084628ddb0154130825c8dd3108468546e5845609ca12ec193079a13942738cc104b91b8e0c983f907fe33fa36dc059194e034c64e41e183c23542366c06d27ad141e0d480f286670dbc199432d87520cb49de448d8a0e33120c0c48d030205ec6ef40898112160a362c5f10b7a152235fc64128da195a35bc7210e5d092e12590af20e60a3c70f41cd839a5932352c51727111a765a7838315251a6e320834305b20e1ca3c941a8d2f062ca0997448d230e4449696e88d1f0f241f8453588de14d2280c5011ee1077e1e681de8d1b192c3228c168d17189c3178ad08cff46bc5e3461b87d6186a332c5b3047b0fac3b587a9089608f435d465b859619662e096fc856f16cc15b46258c4e2bec3178c208c4310342048afe85e70bccb9b945d148d0a7626f829c8a571034295461f84760e449ef45cd857a57022afc6270ca50ade1f584df08de492cbbe85cd0f12027c11b87a90abe0ada295d7710e0614aa30dc6bb0c330a3c9bb46158c824eaa308c7450509179e31385290c86521c91445e1a3960e0cb1c969a85e71e5c31585870a660bcc618427b89ba09ea059c5c501651766315946a88e3138423887c68b9f1b043f393988b9b103435f97188b9318bc61745a38a461ffa1aec2d906b915e6324858d0be5157e0f786ba8a9b162431385ab0be5151e334847918fd14fe317919a8a7318bc63d4535881a1e12296c5c105965692295c387295249b2284c5092001144ea06843c8a1715b42ba85e881d303a48574509a1b20ec485145078422086c83945058a8601d203dc07b00fa34a2280c501075e1762280cf8707623e5227ed2e90bc21774aa344fb8ada15d42f644f9a67a47aca7144ef8b2a19fa14cc597053113ae16f91f084af095c1d444a1894205ecbbc44a19f4a06046ed4217842e5562247c56f0aee17b2246cf7d1bee061c807428192de42920f0c2811ad9074e0f081d2875738fc7a5817d20150b8e17183ab2cd112162c6862d2ee5119e31782d90e590cde309861b066d1176237840d2915116e075970288ab0e44910443f8c7a517a219c17d1c4d0fb631583df8c82514432a43d58c5219521e2c2d909410eb63318980874f0e1c4e6439f8c5e07b21cec343275104ee078813a86ff) (ReplayFast.packedGroup 6 0x86447c8141095204f4716806d18ba0c7c21f834c833f4b5427680531b9a04940cf80571c9e068401b8331077e1c4c3ab86c72abe10a472c41a187f2067e2458e48827b014c6e680571c9e397402a8e0b0422049c198813d1caa0fec2648e591bee36ec22d8db109160764724413d898a3972082c2d5005d03ee2ee82ec81d704f437f8104810b0c9c1874031824a4f22017c02f033e3fa4096909b01f63cc40948ea519b61a42017c19f1fd200bc7c880eb01f63cc401793971f2100be01784c5219d00be0cf8fe9010a432c07d8f31218e1364068870d2c8e35e4384870b0e1e4a543ab875f034200bc0d481a7215e387c64786e707de4cf413e828f00620ef485c9073084215ec1ff83d10d4a118c29b90d0805f04849f1802f07de323a0d0c19f1fd2021486590c72c8e1c2494a870d1af2034426c80fb1e624f0c3b640fb81f6067e26490ce81f7433c2628fe9024a021486590c709b2591c384870b0dea4a3407d8f91033e387ca988d7902ba533c752419f810a049486596470e1e1d7c385878f01a206843bf93e31af2109c23180050986126c25b40fb9fd257c486340eb81d61d8c79840eb81d6057c14081a3219d03ae75292b9010b115c6bc819f02ea06dc07d83d31cf63cc4867955d218e1dfc042878500961d8407590cb084e46cc105948c81d7432c07d8f311d4a03ac22b8d79036e39ec86783d32aba431cabd86ef0db2072222bc0fb036e50fc73d419f81f63cc486781b71cf605d41e992ef08ae057c75280eb2aba431c3bf80850f0a012cb81819f09191dfe1fd83ff217e4cf485c476daa4e387a07dc1750ec21db43bf90cf215e06740908f91005e009c195817920e6123470f804d27c602dc1f78d7901b642fc86383fb01f6109c8654785817e02da3bfc76d063a42ba3b6c17b1f221d8e0ce90ce8ec304940948f3101e63a923aecae715ae12d455842338466246a07cced31b623b54767842701f11d564098dc8886710cc79c475186e6091c3d99273045236641b982470f6649cc114809d2b8a258c24584388e8347145c7473d8012045a39dc46929591cbe13f83611c611cb61b6815b23551cae420885f10c6211c928883c8e3b0344b19470d884e1b52370c07504665be235fc137081a5d52355c5290a4a2ce2297c823068e0ed21f2c3e50a5e4eda340d3552e6d19be1c192bc8c3311243b595908c23192c30c4215842a033c162940127e1179e8e58137070a251c641435384761b842fb85fb112618421a4c353094d0c5e3169228854b162cafc41f583aa233a0e7c0c301a211220c7c12d07620e1c93387ef10a2468c3f887970fe61dac905840d2ee259dc2db92510ab206f4384870d252a1c7439d818f08921114a6e96d1050a073c337860105b608440fa83490a1e194a0c7c12d037a1c3c3af870d0e761c2438e929507620e1c93387ef10a2468c3f9879f0f521dac90596770b6e15640c7844b29ba5b4414281cf0b12180416d821103ea118c288852f0691063e09683b107f6118c2c4960b0522087c1a4404980922dac0438b6d054a0e1c1c5818f16010a960248b6b062e0a94556431780922dac08f8b690d562d9c0438b6d10f61fc43cb87330c8218ac1a197371102148c5b192190d0207549628b00831f597452a411f80925bfc5b54087810e2c0402491d316d5021e0248b6b0cf62d840c789d70d4e231c3e58a55023a2d4a024cb69062e012435f8b0103d62db404389d70cda047c1c2837b0fba160caed846d0976320c5b0431780921afc336858d0b122d8c5b39711023d01265b4804916ce1afc5808aad05b207ac5b6808713ae232c2f3941716ca1f8c3ee873323960e14a3a931706aa075409b82372b1e26445b0404983d62db435f86670cda01242f7811e809301240f5864f16d901265568b69080a07ac5b686a90d7e2c0416c8667010e275c9598b4107022d84024813706ae1d1c33886c10fd2129c236837b0b1a2d8c31c831706863e7a35fc1eb16da1afc5b387058d521f3235fcb6900122ab4a0b87e30f2e1afc04389d70686583c5b28b472c1a295235fc62716d10a4631386412cf107ae04389d703d62c041c9866d1196047c8e68b61234204bc5a9959726be2d943f7977b10a21caa0f5c08713ae07ac5b192d10fba460c9af8b5283d72da4313808713ae0e340f58373155a4c6c1a18a550b721afa043c291155a021c1488aad242a2c040c78b6d070e19b408f870516ca5decb888b628e0b4854336811f07425d1a148d2151602063c5b6838710a21fbc9338b52831b0e4c4ab88510fba1fbc8d3411f960229545b5811f16c62da42c6838304760dec39f95770fca1f745b68aad0f3e472c2c1959d16ce16fc0c689d7052211e45b0411f94aa2c045b4811f0e0a5344556470596d22dac28c85230e0a2d9429e8b670b5e35ca382c5190a460b7c5b48b6b119616d46b98b67056618ea08fcb6b16022da452a82b9057e2d9c08f85230a7a2d943218705067e0d0cb278aac8e0b189c1c188cb0caa1f448d18851050a2ab416b863a823f0e0c28c8aad06865db40ea811e88ef468c3ef88df0509063e5b491c516d606342e185bf16ca179c5b3418d897e5982043c00916cd001e0438006823b10342dd80a7271e08ec1c7813711e606343a287470e92033c905876b0e0a11dc14b96ad26d6063c10783fb024a))) (q (q (ReplayFast.packedGroup 6 0x113e1c08909121a189c3c186410fe21fbc3cb87df25a223ec2278655067e5cdcb278872889f148c28587ef0fbe2434484930d23162312214c2e725390fe6413880d2602206a1f3c8dd12724c0448e43bf85b204fa1ded23912b10e561bb8964836b4b444aa4115a82e00244394011898e004206ec5232a7100d66018918802300d460186a90022000c4b0401180a2015c01a811500d601b43548011072a0ef48aa84031c9a031c02a90810426037402384d5000a407c4008125103a549206ec05700aa014c06e41158d52000c4814035a38a04540da83bf006a24ac92881eb1246189c3208bd70fe21fbc3cb87df0ca6148c91c92d1122d00d68e28115077e10341f392f90fde136ca4784d500a2015c02987550f4e00d437c43e7a38a0efc08a83f9131a191426a83e707d60ddc4b643e78f4e11bc206806b00ae0144029806d1c9a125440e877b105a136c1f343f9a38a1ab21f3d491035d06d61df8995081a0144029892725f211bc0da87ef1056136c0df96cd094d06d6206805100a64be423787ef09b6129c26a81b4822b47141df805700aa0144029811512825aec93f882b0aea13543d389270eaa05f472693bb038f0fac4b44115a38a0efc32e805700aa014402983e7128a1fec48a92f90c921fc43aa83f91036045426a87a7006a05f449f8c571c1239343138c1b092653ac0e387c687f3014402981bf035e04bc0a1967711490f9e02b91c5077e01447a9806b00da0f4c9a7882f029e13540a683f90fc61f743cb918307ce20b497c881487cf015c023805100a610a4478892b131a19141f386270cae157c3aa87a7089e109c229821f02fa116c693815d1d9910a61c9926687f34d3c1fc88f1231626321fcc3d1105d0f9e0288e51103a5d221e9c05100a606fcb7543d1825e053cb3b814c877f244448683bf11ee20bc097814f2cee22821dfc911077e240c47a83c7ad2a1fbc00487df282e21ca1dfc911121223d498088c50c820ddc47f91a90fe21e5c2af85230a4e48e447d43bd80aa01442878e09088642121cac05700a2457c72d844322d50dde02b805506d716f49dd423580ae01440298234820b172c035806d04fa0afc0824367876649948c543638d0218da19ec64510a21f448c44327864e0f52198c527263e0c9e19f88a6863f46c456c430f86f6505c004804285a313dc1d985fb0e0e1d3a14ac62b0c52002457342818c7a0dac2b84253897612c425785750c2e51a200cc4bb12e60a5425d86a9269e49fc2ba801917722e3c5a681170b161144aed84c1152228943939658803312ec93f8575269e1aa41298aa716922c6c58683430b161144aed84c1149e574cb2c82bf0031094e25d927f0aea20bc097934f0d52576c26095d304a60d0c168931703aa472c3a683b3057250440b0807684a72bd45648ab9147626f43938aa0843b16fc30641d9814e2a843ac81928343193c5a041938b5a101c2288448832316dc053861882a30ea433484150b4a095cb32414784761842052c1d900862be40a882528087010c56d96bb1376010c56d8147154a2224446838503222becbb385592cee083409781310ed61e7c5688ac72b5219243f887ef0fee1df43ef875318ee4b44572917d2a222adc20285750b224f740c9823f147202940d08116814b1144b709277051a08741f380a483430764447873b0a0a52720c8c04315b6076425d958d269a2b441f88ac724f62bb2021c1d903222becb9a81a1156e12d42c88147154a010c4dd41a1834226ec0c88afb10d6001408b41a1828e2a9409b85e70fba4e443a386c115a2570c5634191832228e40a38aa503b25d9c1c391cd137606fc1d08ad12272403c3249279096a59dc3f887f7156e1df43a9809d18ee1b546c64191828e2a9439f85910b12163455b81172e3a2b920a3c3730342051c1b389ba828f223c3d78adb02a207641bb8af9028e2bec0ba81908343223c3d78adb02a207641bb8af9028e2bec0a18191834248cc140414783b2051c56d84bb1889051e0ec958503b2051c0a18190828f07644dd93a103b20d843d68ad115da0c1455b8147158e0fd41f5912a860b4bac25a85ce85031d4455b414782a2223c1c48a39067a4e7430e8201028e24f2106c7450fe615720ecc1d9238a2be20ecc28115b6076457d820d246d069e20681a685030a040ec8afa85030c1414091c315490a0634191c50d5a2be41878ab70b222b1c56884d105010c3e9a78305860a083455b430589762bec5638ad10996471457c888f0b221ab4140896b15490a0632485b702a25d3439f862d14722b942e082cb2cce17b42d18aec841b471457c888f0ea22a9404e81d915f61ab4b9984650fba10e496883dd15c907663548003022d069e09b85e7070a1f743ed92290e8e17e41b141a193760e548d48a39168e2bb2042c32f0109067e1c68385161d05a61c29316827b086c10f85d28213403c2418fa881e3001c08480b680f75d8c913403780a6373471b8037027a37dc0cf8db102d2057c6ef84ad006201ec07886f6833f04f401b8e3700a6076425688f906c2053201bc037027b132472e40379c6e04f471680571c9e015470580531b9a0cc46fb8125034e0a040ec8db1060a05a40af8d291bbe06840188037033e1bec700820d22f50a061e380cf04c600ba0ecc053257237320d3c053069e01ac0368175095a) (ReplayFast.packedGroup 6 0x44262803100f20044035805100a601b410c892b105a26341e981af0286189c3228945025e2304237893b11e211944bf858900121c7c44d403189a60042009c93107d623da008c011006208d400980ab04c2028447880c1128a12d48b4845112210306035805700a201b4488901d097a0a3c41640a1802208d40188261002602ac05085ab001221bca0b87dd2306490408f40a1802200c411a8013018209840558051006e014c07c811b020223dc228814b014209940ac81570605046e07c85890236206c91888108237484c0a6838702020a4449f40f980125aec07c881110e60e341cf40f9ad7600242d5858900ae014480e828f101214fc40a40c184c202ac3368105001220cca0b87dd23061cac42096bb26be2012055c261020a014401b805700aa01e4b7f885f11da162c05582b923be0ab44b4890d0702494c22887f322b21e7c1ca95f88157015c48692770f6a460c8d4917912d102460c182fe80270044018823504c2004c03c841f020a014401b96ff26ae02749a58941121a0ad4202818f2a5a096436e935f03061d2c3f784db0972128a03cd6ff1329004e0088031046a09840828051006e015c011801310c64d4c488818f013a090c15a800907ba030403c8c9512a24f5407c81652661004e8468011006208d41308013071a4db400487ef0fbe505c18b887c80270044018823504c2107c0828051006e015c0298259057602744088d9d1b2e351c1e381bf07f602ac009811b01210aee04e82b580ae01446468d9c851f13240a5426184c25bfc4bb4261920601444bf803700ae16dc80e818f022e2f5c3f784db23461f7c48e8261104a06fc25e933112720f9c6dd8125081a230ca47809d08722184a85848b191a34d2130c18f00a200dc02b838d014e060c05188530fb60e5c4594235802200c414781b51806008400f800512c2098425d84bf09922474412815507d608d2130c261051f008400f8023004a0014545426180ae014480e41b58c9e0e6c2144141814e00da018c011006205040da81b912220e2c420872318c2187c1c388a08373193c95941b5806200448998141036a3b1402b912b07f6014401b80c70b9606e43ba84608373014ca8d8f4e836b00c4008913300ae44ac1fd8051006e014c7a781410b9606e40da848b224906e6063845f0ee21dcc94a928d29e254b47d4815d1b1906d62109138832f0e1c45e418f80a200dc02b8053031d0506018801100ae01440298037014605040c4818f966a3d620a0c18f00a200dc02b80a3051e065c40287cb0281065eb37818f00a200dc02b80a3051e06fcb4f81430a5a218c1c38836828301ac036882d100a1c8c630861f070e202a051d133088644aa023d75711b2203440a878925d500c600880a300620ad448640318062028c0cb801100a200dc02b901d0d32011cb37882b014e05048c7885e832f004415a89948283014401b806b00ae014c03684bb028209942218f5903063eba0c7c051006e015c02a908308864222051c031014624440088051006e01ac036818f105a029c2968862831f015c00880510062028c488901d032e068c02880111222015c9988dbb00a6063c7ac86f91f5d063e02880111b7600dc02984431ec21be47da40a38342028a0a5c05100ae4cc401b805306be05f42218f58814700440519289180601b404e878b0871028e60185bf0cce197400f8025083a028c49188f5010e245448c8627080e164415d87e529ca08dc2cc85788147014401b80570146231480e814b097e20320a5c0a70f9620f2051c01f004a1074028803700ae028c47b901d097e0fe405387cb108d028e2df8c030cce4c0497f92eb121225942fb862d0f1216cc44c86cb12a900c600882b50061011e00882b4806300440288037070201b422792670fe61fbc3d480310146063c023895906ee15240dc8968808f0e04036804702960ddc2a4414b8fbe015c02a96b325a22522023c7a90022014401b805700aa011c029806d0a1a0f943e9854905fe049c0dc87fd036a0e548ac80c7196a1b2436b871b0022014401b805722b2031c02a90830be2052c40182612cd6365a1cac4430a1e42220dac1b5276d06e629387bd036b110c8b7418f80620e0493387ef0fbe06d44c240a38702499c3fb87530fe21e5c2db80a3130a0e544aa862d0b1a014401b838100ae0154029806d0a1a191c2a485f105fe0ae4ba683b9117205f41cc882681470e0432080a30c4e0f7c29185f105721d6a051c05700aa25641ea931f0a465acc4b440318702499c3f88797002200c44c2818f014618ac44b89852bd606e20c7c33f0686593c44b4031802251c401889650c4e028c19f83432c9e220a051c5b700a200dc02b83df08ae148c2f8851906e900c61c092670fee1d4c0088051006e015c01880a308ae14b442b80a7104e01b41a68381073222e439f83b30b220ae4b0188e481470044051852d10ad028e008805100ae407401b80a7104e065c99881a30146191c2db8381031e4d0c39f862f11725624052418f904e16444729357127e0e640c788b880630e0493387f10f2e0044028803700ae01b429684530a4614641a6845700620d0c4194457a1f2110c878403180a200dc05180a700ae014c02a852305fe14c41c083e5203a011c093834310121fe40cb839922f64cc40a686fb006259da229c6470abd)) (q (ReplayFast.packedGroup 6 0x2e406a422399e6141c885869110a90356a70817b063a442a05cc0c901863624a938e368103020406a80b90446166438842238486088c1398235293a1c4211ac22d1c31088e66682cb0e210236026808c806708c40194031844600c20fcc5ab0b5a2ef20f5cc7f247645e20becd471a5205f46af41e38902007a0ebc38f081a04dcbab86030bee17f430295e683a75cdc990918a838f166426880c10bd906d696887dd239658143f187970fca1e8431683830b1a01ec11d85b50a4e12840a9819b2b2601fc1e081d6835f0b2c1219688832f119436296fc81df03bc07684a4802b0054a66419180122a620c7c5270a522cda021c62f0c4e1cf402141558b66539411b823c80b305545218a4d031e292cabc8a4f0c4e016452886a90b7e014c0c88a3f032e4bfc5224197822218f425d826c83230de408896fd291201f4ae24059949a063c5259579149e189c0aa8a4303222664b5d8a4525fe016451f4191949a063c5259579149e0554ba087ef0fbe014c9688a46831f00240aac1911496063c5288155148a28aca2d8a4f149a290c23786610c8a505c18287e50fc628fc3d0879705e506460c78a510d5216fc0c89671133106465268a2b06860554522818f14a21aa4abc8a4f0b7e290c3228305147e5bf4a4482b90a462904b9b87810fae062c3a995f30f590556526818f14a219ec52784bb1456290c322934f147e462c0aa87e2831f29345158a430c8a29045eb81838fe205563cb9188812f07e40e94035871a0e1c4e7402b8056009c04b803482a357740b7414d8b5e08ec2b2414b86862b3a0a4c38d074d050616f863d01e60c8c366413b826e0b648e3948e823f189c91596be82371904a6a855e822b08ec233401180220a02082c0110dc10406008875081f7004437640f98022141207bc01101ed032e00882ce81830044159403b802200ea006c0110019020e0088082815700446cc40a180224ed2048c01103c5021e008884c80fb004443240638022018a02cc01100b101e600882ee80eb00444c1406d80220baa035c0111159015e008896280ab004431d4053802225ea028c011029100de008895c806b00444a9403380224f4a018c01112990096008893c8043004449a401f802200ca00bc01100e9004e2d58016802300d401280110042119400f8013118a131441788f726022422009c035004a0044010801f006211342db92f90fe61dac048882f006e101c9288013088900de00f8091105e00d4008802108ca00c422688cd081a4f6c1bb88d480270ddc0094035804a00440108465003e00c4028805311ea012492889152d7620bc40a84cb099a12b2012d1c5006200943208984804b00440108465238a23b44868407006216dc22686850fe61dac222892706ee021a010c021238a00c40128977006a221c421891c806b0044035846b004a00848e28977022e00c4b9f91b1129d009601891c500420e1c004803505220094052403580620e1c01a80370ce21fdc43d8984806f002444b8031070e0044226806b00ae015431b8c4110be155cb7085232ad225a429283bd08d500d61c3879f041900962c480310b560044226805700aa18bc06b934305ca495415f86490a462464ab488448043471400f8025232601b41a680310d061ab400f8011089a22f443388b9116618bc1a185ab0042035a012d589001222ca010c051006e01540298f9f1e7e41dc03e81830041008e3208248804304eca33401fa38a00d400f8927025e00c400880230042119448e800910ea01e4317814303da0e3440a4023825e00c448a814f00f1008625a81ea803f02ac0a1814f006a04bc01880110042007c01180250142030447b84b523ee23143ee8465022a2a2a060c03125f21fcc3f7879f09b61f7c065948f0182206a065c0310b6e00442268555081a101c46684651272505cb2c85d510ee211c15c8371049a46ea060c03125f21fbc26d8011089a015ca4793db032224c48bc8846814320ac4a0890d071a0282055c0310c920244097801100a2014c05583d3018220ac0cb88bd121a22fc3f791a3262e225c1bc80cb09a60eaa065c031105622f4324890d117e1fcc3b585b70d0600442268057075205448bc88ed010e5202060c3d1006102ae018812f01560e1cb3b894101422432055c8a508ba2282050c5352e1502462628010810f071c4864079914659dc49340358022131401a4069899620ea023c4d722e100d68b884d1002100c600884d1006206d401a80790022113403483792e6a1f2c601805700aa01440298047010e16245318037020a20cc4278837100a18bc16c82e5070a4cec2918090810f5cd43e58021003e008c012805110a620940a08a8a80d300d43e5973500d22014082882480d301ac03687cb05aa5cd4010801f00a2014c0508155010e01a445982bf106d028625d9120810f008400f81551f4204dc49c8105108d011e00c8977128220ac45e885f121a0afc4794035acde068401a8021003e1f340aa40358f9a00d4327867c806b16fc008846500f2300c333801f004a133425d92ed014216642f782ed0bd6148c48780ab006a245404388f5108a228c26f8591008d02ae0288053095a0fe2050c16f04d646fc03680ca80f301e4008806b0b4211aa03cc67b2cae300c3338011003e009403684650b7e1654277841d0af2152407d889e8063) (q (ReplayFast.packedGroup 6 0x1f743f486010f2e472c3a9852f032a27bc8c38ba0832b01ec16e82db0c0a08ec33185bb2c861ec449b893300fe102c00a83791d6d05be09b87210fba0dec2ab8194824700242c1846d0132131caed80030d521a9c5108a8d08f22fcc3f08bb4813308e426395db00b2000c35486a702de04bc17a931501320afc11281b5286245dc0c58575036249fc1c4812304ea14a40538e41240e38420dac6a70d5208e400184c72bb60164112816f05ea4c5404c812f0c9e199c1c0869505660a7c0da8b19024630d40ec8b0a836b0e0415f8275047a029c045806d0ae218e40da8a9f0a66386cab28e5a836b029c1c09571036a2c9a14fc29f139d0ace1c09315025e183c23c8623024608f414fc8fd13a1048e5a68b2f014a2c64592840d0246505a11ec38104ea08f45939571153509d64828b1a847b029c0ec81b50b4a2a5a112c6a70d5208e400184c72bb601640b782f5262a002404cc64f0cce045c4e68b23162e0aec1c48e3f0d2a06d4551858308f202620dac3431c520c6c11e83ef24fa062a0b7c239098e576c02c80030c9e1aa43538667105e05bc0028117139a2d245918b2d162e2a8c02192ff06862c240c7818b0b8650c404e85a5000e573c18d823d277623241e1843c82df1a9c35482390006131caed805902de1a542c1864f0cce026616f8009022211ec23e8117139a2d245918b2d162e010c97f8b09031e062c11e831b040a4de41888021004a089404c859d0a25063e3c085232472063a0b7c5830c7a576ca189177240604640c5836f0ace06c491a83890a8a05bc0c7913a8247048c3ee41b1939e27444e689c5023e270a0b7c117165e2c643558b250f02273a091d245291d02b6085934b013a10e420b841305650196021922880bb0e14390846f2cc61f74b8640038d520014001812f074a0ad411c8065022e189c0df83a52bc2193cba984bf2cc202b4226816f00ba2c8c5378bcf2422190cb0285910b1a1d0c0248123178d01762d381b50362062c02e8b16836b299402e8a84836311bc908823b070606562aa874882df2efc53b8b2d24220e0c2c8858d067a2dc418f8be4815b045c25f96610aea193cba980ad17d22efc53b8ba1165a23849088be50b224c345b840ad822e189cb3085a7074a193c0568b17175a2e5c532864308de4844b02893b0b1a1d0c5ac8ba902471e5cb6e40ad822e189c20680ad164629bc5e7823b0706190c0a98c29178e22c456740ad881a191423784a70f0e1df43cb84970cae044cb3a819480cb00141d284bf0c9e5d4c35386a9056a08e45a48c11176a2a341c18bd907d60fd4894405d881a0fac61f948e800706fc1d295e1097e59842bb864f2ea6460415a81b30362027c2c2811302d6040c088805d057209d400181d504721aa43538117059e18ac1a182fd0e6a1ccc3d487e300ca0fccaa58b4880cb045c1a181d525a202b40f4834d00c902b659b8a7f07065db202ec6a9074a0ad425f9661230206fc0d98585047205bc32797532bc206c40b581110246040c04f85a705a201741ba825f240e0cd4b9682d70006045c14f862b015a0e7496840ad84721aa43538b490cde2a3202ec1bf097e0e940d985852cc205ac0888577230209d405684bf2cc21a9c11c81bf074a06cc2c286a90c9e5d4c0b59181056a048c2ba805d09a206d214fcb370cde29fa0dac43b000a122c08b829f12262e2c5c08a5716f2236c0da8b08824715dc09194df04e90b4608986a9014a000c167cacf158a2b645758a370c8a1b4a15dc9cd014e2c5a15ac4bf286106061b6816106c901de9a5809d00ed028628c80a126b504260c08108856701b42434197ad96065a151ca95014e2ef214dd1910751039e073965113a50a3e45490d685030f5c24842118436084483742798b3209e2132c0c12d510986324846f268a1f7433b854f0aaa4cb212cc34d06ea1b92127c6a92511093635496fc83af075c2df84c5048b0304ad241d7897e093412284090f96075c1278bb513e629a458d858b0b5e5d643c4878d0ce21b6a127c4bf0f96091412681d70812093c54689ab00b2574c09b97590f1a19c498b86f2849f12fc3e58245049a075c237824f000a2882127c1d90fc22d220ebcbd9173627f45398b270b16075a122c7cb009211bc122824d86e65612122cb5d13c6296c3f08b0c847b0fbc29042358612130a026c04f009a420a111c2bf05a106963148c0e80570de401540d5871a0a8a04bc245012d034633185d8818716c434b40838cd2020a040c597086d0176305824e804f009c06890050102088a013c0d1200a02040138f4701863aec025805d02ee05fc7d0910b2a6600bc11a845b01a240140138f4702ee3e8406a81a5223108d6107821b20f20c6c86e4223804e3d1c061950b1d7506961fd83ff222a4cf488840d5804e0174aae91208187030c068c4c92241030e89080271e8e4014092804b010244740618d89091613148888c9122320ffca9a94f30e161dcc0de846302ee017416080d11f41030e06190050102009c37c8f4681a352ec85240c382ba3e82040c0d1223233cc06780c9018642946c48e370102333421884350535009e89084c9004d02e6a038120804f40140ce8fa101aa437405c817502f205ec0908e372216009c0d283b1005d02e60ce8fa104463aec07690050172538206ac19d1f42088c75d80ed200a) (ReplayFast.packedGroup 6 0x188410287e50fba1dac3d492452eb6523c0c5812f0f9607fc02c96ad07c216641b58007065602ac2564205877216341bd8b0a83f7000cb9a4045808a005a04ac4c32d6101fe20e807f15be085459981fb062e2fe416f8111178a19141a88be725a21f8c3ee879723960cc41938bef0a4616f40ff86512a6e147417782052c0a04bc99e811106ba135404a891a86a301fc0298ade862f01fc1128ade842b01fc0488ade83f70c5c03fc07f02022dd420e8bf9178a16441bd87e3038b1e5c075c645231101fe20e862f166601fc2ab823b01d62fd4a0b87e30f2e2fe41a1960f05de148c3e440eb8b962ccc03f823b14fa155c16c841d0c5e2fe41a1837b0fc61f743f4873323961d4ca3a82f903aa06bc04e8b7501d60d5c1b38215076903ae599807f047629f45fc841d0aae0dec3f1873328ea07540d782cb046e1664139816702c20d0c178838106a25b1c28081fb069901fe599841d00fe1cd43a287e50c6e505c53e8bf517f251d48c581d50c1e2dd203fcb3305b21074317859d0f3e07140ea860d17ea1624a0b84670fc61f7439991cb119e0bec31b8c41068203b453e8381070a090c2d48bef2a8201fc075460d8f52183431b8c4114fa0e04b6381ef2c7e2e9c35d8bc48c1b0b6420e862f0c19071659982d9083a18bc0e28c410c1b1d0c33887e9244e4b442c88be716ea1ccc04341c58f3e2ccc1c0838314fa090c3088bf50b522fbc26f81c48b5310742c4860d242d071620e94170fba1624121862f0b3a16a4aa08405174e22645ba809d17660ae406b844d0389184653e841d035e5b1c04e963f174e2dd426f85b31131183e04e81ae8c1b16b45d345d18b7e091202bc5ad0f421e7c27a85d12c16075422682b900ed00962d2809d087a10e4012809700ad078e966955b2a21004633481e30021182e8e2892e8547471415141d7a38a075a0fcd1c503f10a568e282948c0747143ae4601a38a18922fed1c52d9113a68e284e88b9b47142e645f9a38a4a422fbd1c5239d08868e28220857b471415e45eba38a5cba2eed1c52b7d17668e296b48b9f471497345b5a38a57222d3d1c51115168e8e292da8b434714971459da38a4b822cad1c5112116168e2889483b347140ec4583a38a264a2bdd1c510b1159e8e28c0c8acb47144c74553a38a21722a4d1c511d514fe8e28a7a8a6f47145444535a38a28ea298d1c514e514ae8e28b1a8a4347145cd4513a38a27ca287d1c5159114368e289aa8a0b47145dc44f7a38a2f72277d1c5169913b68e28b268983471455344b7a38a2fda257d1c51411129e8e28b30894b47145e144a3a38a2fb224bd1c515e912568e28a28892747144e84491a38a286a246d1c51829122e8e28a90890f47146104483a38a2eba240d1c5144111b68e28a6888d747145e94463a38a2d4222fd1c51831115e8e28bd888a74714602444fa38a2ed221dd1c5151910de8e28bbc886b47145c94431a38a307a214d1c5169110868e28ba4883b47145fd4417a38a2fca205d1c518210fe68e28afc87e747144de43eda38a2b4a1f3d1c515b90f5e8e28aee87a747145ae43d1a38a2e2a1e3d1c514b50f0e8e289e2878347145b943bda38a2ae21dcd1c516190e9e8e28b84873b4714473439ba38a284a1ccd1c515cd0e5e8e28bca865b47145ff42e98c260aac196409785d2025a1cac2d90cba1fc43f787c70fbe5bd2147c28f1d690436217810d0a4e14a44a5421d88ca16fc1268231049d0186030821c86fb1cbc17143778b6e5754ad343658c5e0e2c0f6435d8c7a04440108490869318bc16c96aa866b0ac4afd82ae86470e0c1d9431f870e067c4e0431797ea002456f43118ac60d2217ed13d206a0ebc01740e7825e0bf206ac0d501cd09d613a89bf070a2aa2184c053181509962de80170a820992181c38d070a2d3a17fcfff0762435a17ec2d907260d5a17bc5230a4e0df2179c65f23064da436742efabfa29f2175cf3f1ff21be47cf42d5870e0e2c02c42d189b20ca403e850a859f51c40c540138c92004a15ac5230a520a7a13ac38704e90ace0df91be854f0d0c1f6429f86fa016213ac38d135d08f69cb80f302d5076600186ac824707442e58123000a18d2091c1d9024508961bc802683b347140ec8a25139e505c3ee91cb23060014b988a2683b30dcc01341d1a38a28920dac9cf06a61f2c4d441b182b6009a0a5c393026e0d72091c009014902661c783eb014e38e203dd7590d265dda01fc5b70a55006616c862b0f8d000e26395db000608e435486a7013201ec0028117054e048c01f8a2115ea00645ec82d90c562fcc32281d0807f189c01f89f9159e052cb3f82f70b2216340ea867f009100fe3138645036216442c6803f0f8226e40da822526aa4f2a01fc1b10b1a16443228627036e0764b0287430ce21ccc3cb87e9104619d411282d90686154c17c846f184e00fc25b4225956a5b7457141d9836216443228627025e06d416c834307b2154caa5846d093a040c257810b16e106d609789b9105e04dc56c41b186f64844abb87dd025e26e4390882f15b1048e5468a37067a29ba03dc099098e576c00186a900120a9c09186a90012045c2c18099098e576c001846d08f201ec4d38a6f02de29da03dc11100f616340ca81b10fc205bc5cb41b180a62f920cac053141d01ee11d862706f6484403d87e50fc6))))) (q (q (q (ReplayFast.packedGroup 6 0x124c004863707e504561d1806e81fb000c07e87cd092503f61a781150006068432780fd095d045600188d303a219142df94890a460184249865b037214341bc836307e503f60eb9760810f1204502835d04de288a009c0990b5a172c041849511a6021c1e1858b080e11440518bd700261fcc3b2876b0f3e064c474839b0c720afc06ecac30b3e03f2043c0090106125404c88d30c92172c0518bd70fe21e5c04393b10735021e1f9862b2db9020e04c85ad0b96020c05185892a01018e04e80628107021c0808082815f0264b6f8a0b13fe11bc91c8523143a0fac3f5408793a600244df89ff010602640578a0b001226fc2c494150fc6197416c862f08de57b450e87dd23961ccc3f28087142a18dc02b9625135902be2c494150fca1ea423c96df238228540979309022a28748f189ac810702642d685cb01ba0ac412e89e5001226fc31792ff141659f404182e5079a148c18b4083813200244df862f25fe282c20385890b5a274ca0a82d90fca1f743b2876b0f3e472c21585d505721124222809f015e0fac1aa835b143a0e04144812f135a17140414317adc6285429980a2859b26c492889b68563037404c92f90fde1f7c2c485cb06f6028a06ec09913fe012492889f7001226d4127967d1389032e16c8343262e0ed49f882f88133026411c89f501ba0e2c4ce8b4713da032c28989ef0a9a27c206ec0cb013208e44fa851313de0a444f840998a26032c4f78589101e270c04c89f5000601bc3e58381133a1104abb847713d626cc3db80dd0a31026606589ef1386026412785128197144c4f8862713ce191406589d523161f8c3cb86530a460b3406085f109f6131c93f82b0859b144c4f88627019627548c587e30f2e279c32286530a461f748c184c509a200dc18b81a124fe27d4b5b86af059a2672065c59708ca27c44f386450a260dac4fa83510d5e26742e080cb0bda148c2af8797059d0dae23280030ba10d463f787df0fe21e5c32085130c4e5b7496889ea862f144c4f8862705634bfc4f442538fd21fdc8d3424f870e04720b8c2d3149104162cc8053022218f4060960300560084b6a817101363dbc08281e72c0105c60b98171037e30aa010c11108f611f424f802084970e040374249871201620dcc0030b7e166404e8465049e5bf4b57807d02a1051e2dc81470cf21f742fa8674834b16dc931418fa5a24c840d2411d90a21fbc2ae9223234d019627b811d014a06e408b94170fba460c8e5806517be063cb988b248373063c592806517be13dc052868b03725cf45e441b9831e2c940328bdf09ee06e402485910e7e29c4b24975117a108ce323974c837301945ef818f164a0e1c0c78b2500ca2f7c27b82d90492191cb828bd0823b01945ef818f164a13dc1bc802703b20474538873f0b1a092a08ec18f164a01945ef838706f213dcb8893851792026cbbd8bd105be504c8bc823326f1019600187cb14e206e4097818f164a581433887e900ca16fcb3889fb123e068408e8bc080cb13dc0328116823b04745cc42518006094a125c591179246c402441b9800608940dc8253178106e627b868b014a06e4b9a89fa8373063c59282d909ee475409b83850bce12d499d8731009216340438bc8831f2e6411c8bdf09ee0404b3e804924a22f020a3c23b072216e434340a38246045a04cc009136501be00187cb00065cd400181b9000a01bc04c82b114090266037800500061eb405182b1177e29dc5f483eb014e051c9d782390131051e1fa8e4f20461eec98a8250814701bc00282b1174101be11c800500061eb433383b900de269c50b89ef13f227342dd84df081a051c1f5823b1372063c3b387a50896111430d844d01461a3c327843e831f10342dd8661231a16340ca406f80061eb400283b90936063c5d68a65162e0e3c09b83e31f52027c0379139096a2d641b5913f2712092c1a8831711f10dae29192392de5063e00187ad000a0ee4206818f00b229bc5a29758831f000c3d68005077216ec05383e303162c8c1b584b5023e063c08b43e3871e04dc72193151f510ee6240844f08ae10ec2058429081a15a497a975881330fd404c436b80b2062c15d8b1718ca2c8a04ccb2d177e281453b8ba101322fa21b3cb2d05b22b621aeca05096a277a1a8c0030992507a0a3c62f05b2051a18bc003283e0674177c0f300810ba60af80268563000c25d86a10d46185c1f14205a0622c1c89c40118cd217042cc85ef04860b2c29686e90832106c97482b105d20804008411f8772001c5878205023e270210ac007161e08144e083b9152e012432495a90fe21e5c8c48b0a840b5aec0bbcb0302ee0ee40038b0f161627041678215040a2a5a167c6410fc61fc49a3837a840b1e5c1024215800e2c3c1dc837900a62c140df92d100921bf48df4205800e2c3c5858641231105de0038b0f0772047e585864126921fc43f787970fbe4b44582805323122a5a003cb0b00920ee40038b090c9e05dc57f85c3023e062a0bbc3b9000e2c240018b0b0d3e0e040048a972ae20b3a003c64f040a2c142c985bf00062c2c02481fb1382199cbae8b4115fe0e0458186210f96016400380a7042a1d9c3b784db0ea6014ca478a9706860ed40bb959e859f1f2c02c4215a6d615a422682ce840b16fc0018b0b009207ec4e086670c9e5d745a08aff1606) (ReplayFast.packedGroup 6 0x4c72066c0cd273a10a2077d13d1cba06247b540e38bf201641c58462819b10c41c5843a81631adc162409b807a125203ec6510a3500ee243803b0c5a0c24300403b8056009c01d82d906f2029201dc48700fa489c3ee91cb0fca1ea43f1834f0076289c181827d26760d540978137026608fc03f80651776565c07d407d890e1624066811680770194b5d8bf9090e19741d0807d177600ec31680431816170406696492e3a305c5c884b5056d00ee1d096bb17f206fc24392ff172200ac262803b00e203f408b8009069a090c115922480fb06fc01d82fd005700ac0cb81d90056038c066848700fa2d3c31782d9282a1f943f187dd0f521ccc8e580b101fe03bc0f49317013604bc08340ff81fe150c0d7809b8136005a058c6390206043c17d81d52b3203fc61d85e50bc603e41ed81c1003e02c4676402b81c60764243807d169e302c31692d10fc61ccc01580a505b2166412182cb02ca040c17d81d5260606ba0b2c48718164b4403e8b4f0056029416c87dd23961f943d487e30c5a038c0ec80ef18824c5c11f8241025e019416582430b8209f45dd80fb03fe081c19a8107815605aa07dc4870cba262c4c38c170d1a1aec1b495ed08e2084c0f884730d7103be165824307025b1cadb81ef182e2eec35d80648057038c0ec8021822218f423f859904860b2c1bc8171005609cc01081e71edd038e0ec80cd090e01f45a78a930d3a55dc052811106f2014c60592d10fba1fa427591cb0ea60cfcb0296090769033624385910b1a2e44b8e8c0a80fb024403e967d00fd01f617380a5090e46b4080812f0b922e42030c5812d4500e6001806106f500ce05780110b2201d2018c03109a60ca426480330022009c0b3927513c217440b281b4806700c400884b50b22009c26985f122d2148c0b38d9f0846066c0e080f900ea2842018c1b700220ae40138165006603ec25a939908123b543ee87e9248a1d4c07783bb076e04ac1c0806f015e0d0c0b28ed5007201f4269816722e645a46cf8403019a041c01886eb2c42422a019c02708ca038c0b3927503ee00cc28540fb93c2038c01381650022134c26481b50b7e4d3407d89dd031e276a0dac9e50c82012476c82cf25721ce2057ca2700ca02bc50383cf0fde1f7c9688a112dbe27842c892270c5e065e02980a4815f098425a89e12e3a28442c680ae80eb02bc04c807506f61f748c18bd713fd02be04c807508de02bc1bd864526021f943f187dd0f52460cb4389e52e3a2854bad8a1d0202274c1a983ad135a26fc8bc957d0c7a04441e48280815f01d4513864924a216dc4f085f32e3a18b450840758cce16fc0378003015e1c14008840d06f61f7492281972602523c09781b5023e119410e824d00ea1a6405580ac836b000c00880af0e0a065c237864500de0e041bd87dd2396009c1a996390a7204541bc8996832f27141a987cb133d02be00180110e0a06d203cc23900c316342c8854f13ca2854b8280ae806b00440018a0b013216dca8085910b1a276403c8a008023026403080810b2200d4313801113ee19140cb89c703725d3c50541b9938e189c3e589a10b221784bb24197806a01840408011032e1f3450540118022065e2db85912a01004600881a113fd0046b3e81a113a611e433484070b22189c91387e50fba1dac3d491cb0bc226b40cb812f00220e0437441978966565c50e83eb0b660da42228523089a142a008c9d3262e00444df408180c200d42578599010216f4469803d092a026497c87f10f2e1fcc3b587ef0b6e101c33486410cbe065c1cd84dd0b1e18a48c682370af210641f781b92db617a20dcc03d092a4be43f8879708d206e431486412db506e6b5b8da72d65065e01e84950b6e51c429e844d088a0f84b47408191a600f424a809925f21fcc3d4876b0fde16dc20386690cbe124426f87ff1c960fac29386bb0a461134225839b09e2142c2c9857907ea17048ae850d084a0a2a030c03500c20f0c257859708ca1054b25866911a6026404096df0735020601e849525f21fcc3d4975b092216f413596fc80c300d403089d9010211942cb8035032e0264261933d1a2e136480e825b0cb24eba0cbc9f714161904232809925f21fc43cb855f0a4656f4a44408193b2119431385cb0b7e01bc12692892c76148c0cb81b903ae193404041d7813227dc3228523102e206450183f507d616cc3bb8e4f22b20d141a380c707fe49ba0dcc5bf049a1194037963b01324a24291914d1c92066c2218a01228e51c41fa4197879a066c1ee8a0080c3065c0dc859700c2119420a964b24b60f34013826308ca17c4291819b261a28520dcc197034227920cbc6832ca6009c320862706e60de418f811f2b0626c201ac1d1140e00d44f0806108ca105451383cf0fde1f7c968930d142100d650381a1004e289c0e885910cd2026420385b7032e273c01a873f27be16641bc89a9046e02942e082cb0a5a1ba431782ab24aa0a6c50c41978b6e07441b880a5059254f2040c0810872232406f8da681fb0ca49868196807b03f408a85b503721e7c240850d0b5e074401e9473073500f608a80fd03b206e490584810a1a075c29182212bd2170c0f7803d271a124a0ebc0fd022a07440dc879f0a1a12047a1858b0786045428680fd090204048d884932aea0fca0dcc745022a143407e84810472)) (q (ReplayFast.packedGroup 6 0x44e169800681db0b2c00340e988ca001a067c5cb0a8902a62348006812717a4003404d8be2001a025c6270c5e0292007c4d9079600bc06780930152003c7b3804b0542067463380ed29c205ec07482c106560134b81404b819e0b0402540938796024c17483cb054200bc06786f918cd024e0178507075e03a2007c4d923d60f2c01780cf000a003c150819d2a22319c07694e102ea130a007c3cb005e033c089950b280a003c0ba817f0dde03a436c802706c205841d482832826024c8fe8c90815f18bc1ca407b872601ea051c0af0145045e25e81e2822b181c18840f18c4e0a52066c38304450326324868c814f0b9c396404b8096116a04fc25b01e1013e2d884e4802b0bdc02c4007814e03340648007154608e457b4007819a013c0ba8015013e0454001823916460c1400380630b4a027459b8b1725a210343f287dd0ed649143e5948f00b204d415d96ad26d60fec226939b2d5e02f46944115819203345a58115232a027c3178c2f00290456064810117190336066804f070a045c00a8137013e2b3c31782d926724cec25a8114822f013c00a809f060a1c843ee92d102ce04ec2aa9414819b03340018224819b0324027801502f2179c3ee40a786f2029a064c04f002a027c1c680c924661a242ff80868193013c06480150936027c8e6817700c62cdc1bb8b1681930dcc053c1d9004d021e25a93930d824ad2027c04f242a021a027c04f162e021c0df80a7009e027c5db8b972cee210c09781bb1589029e0fd80878132013e00a849b013e076402780a71446021c013810106f227340a48118814f013c0ec80150936027c3418239139a029c1ae8063141e16341a98170814f013c4fc8239139a01bc1c0809f03b200548ce97190f12050c3e589a6809f076402784bf013e010c06480a7171a0124013837906e62ad44218214814f027c02180c9022e00542068063014e16dc5eb87ef0fbe0492053c015013e2f6c0669549020211bc32284dd1696009c29c80a6824b04040c740c9802a027c9288bf0809f07640df8015013e13642268043009e03248b884b5024903260df81d90192045a092d7351719032604e841f1a2e40d46d180c901264a3438581bd02520d1c0928ed922021a447b5404f822e076400a840d013e16dc5eb864124a240d43f987f10ed61e5c22281cf0abe195c411804f043e0ff48d995251b46027446b418f813e063c9688bc6831f005404f92410fde136ca47812f2c7a4b4459b884315c505e600a809f25a25cac0664171934e1f2c5114143802a027c13d88d9141e164403189de819b2e340318c06802b00540668bbf0286027c08b81d90c4e009c0b887dd031e0dc45964143813e2efc56c862f02e21f748c1818f165a08e45fa95a9028628120b8c09f25a2489c5f2859102e1033600a8bbf013e03343ee92d117ca018c0bc8b70819b460c0c78b2d04724e740668bf4831f472c8c1818f17ea4be45d0418f869e01bc00183a3004e29dc142837906cd05c60318b70802b00540b8809f22fa01242c88145172e2f6c2db9501022d05c604f812f028a2f6cb3b814f16450056b5d81452cfa05c45a5809f002a301caa492d10fc61e5c0c78af705be151c0888c130662045a0c7c09f25a21f748e58a23070a59fc98b8a8f025e565c08b947d18250056511838512fa25e404f865d00c62e342c8805315ee18bc16c967f282a214499d8a8f0fc61f743a787d1025e04c409987332396565c1aa81170d1a08fc1a1852f08e2005417c4171813e05240b889cd108626e42a38a172ef606520b8c09f2b521fbc3ef92d1031e05c48be8063025e59dc59b418f813e05e68c5811682e3027c3ef92d116122de4421805302cf2ad40318ae2828b193c00184bb143d046608e89b8822b16340248063178d033632486af14ed029e1bc8af6813f027c0978457089e033421880a708ba105a053c0a7029e027a066c239014f113c04f812f08ae10a405380cd082e1034a4786c10fea06940fd8430819b051404f40a7885212041c2844f08ae027c09780a70876033420b8c2b08de1034abe975908161e24325837f0862171c1d180ff84861992066c0a7087610a422781150cd2115c04f812f086219242db805b092e18f4ad18051095231fc20581170ffe17742919374814f115c22784290902311c20b81190862027c13e9315014e000c25d934d05ea102c1f8927c813f115c04f8431047201bc21483a3074a10ec240844f04a2311c20b409f819a115c324844f0b6e05e4240922d0fe61fc43b5877d031e10ec0b383a102e2112c04f81bf035a03fc0898499082d063e227818f085216dc22b8649019a48b43f791a30c6e125c0bc848106f20aca0c7c1790902091c92340cd8d060e1c0664179a326046421d8167085216dc22b8649071a48b43f791a30fe61dac0b8844b031e125c98b81790d36045a0c7c4570b6e19241c6922d0fde136c8c9842902e25d6420b87f30f52151c20583690a4614642e64171880e10341e8917d082d059e22b83e107d645e42054119885216dc22b8649071a48b43f791a309b61fcc3d4920b02ea1a0c13e8637014e1afc1d484970fb24ecc20b82df03de0ae402a86690232114c63f81172eb6102a07fc4bd01fd059646484b2820f176491640ff828a06ca07ec6410c920192057c0af03a103ee10780c5050e) (q (ReplayFast.packedGroup 6 0x12ac0ce800d00f20d7c0be883b084e1e4c0e4400f8992131c25e8011001e08f4256400f898e54442ba8245083612f408b917f017a01cc007959702fd003e26484c7001d01e608b93152976076c007807302fe0c1c107400d848a04940d680c1009a15dc98a800c80eb131c03a8161004d01d625e93e30992131c00884790cd2544403584ad021203cc113832f065618e40b280cf02da098c007406b8aea091202ec14f075100d601a84591fe9016e403833a809f018c08080a501e2013c1cc8a9f00b62ba461a806f159a2b5c1d28ac100ba0042027c04f00bf05e4013404f8b0e0294299806301e2040404e85a502f2013c99484f5079a075421e843928160384202844d0b420ae4ab385d70f6e1ed43ef9183244e1304287814d0b9e1f2c2d3968707f1013e2c385330f361e548c187b90fc6489c2608f430b9e1f2c37183f8807b090c8bc94130a2e02cc64494468073189c31584c0806b04b4093812b195a3c1c0428e82806744d472b81891ec500c61d4832b000d00560a482aa802716acab683b70766017c2ea812d027a1c72008c015002600440188239137d00c600a8013002259f401e8031059a0262018c1010021004e009801101460b9c9ca8381013200c42db87028063028c01880112cfa00f401a807900e9004e11c80118062004c01989d3139e00f400189c500224c04035811e806700f400a8013135e273c32082cf0f2e312c29180330fde1f7c968918b139248e408f40338d5e46a414f403182f2009c1b9803d002a004c4d794170fba460c3f18797139e00c4b9b82b50d5e55c412589d28063004c32289c4802b00240098091138a004c04889cf0062274c01e8015138e151c04c818b009e1ffcaf589c8802b0b7c00980910062274c4e78641007a4c04167811f02221e5c14189c90b1a0c9cb458014806300c40488013007a000c4e78075002100c60488013007a16342c889c92362047a009c03109a2131c01980130072028c0bc80c1010e025404e9435244a07dc1109421042a03ee27f93bb2a41021e01e8591010e03ea01cc03905e20de40a08f45275a044475b4087807a0e1cbb3811d010e26da07dc075141500e601885730072020a04ac03d13ca093c4d8408382f2071a01cc031006600f4291808313fe028c0bc86270c8a521c01c4083807a0e1c29180330236028a019c003006300c401e802700260de40378381006626dc4fb833d140d00ce018806f07021f2c01e80330106267c19e89a881070e0401e83d92aee12d42c4806b13c20cf40244033806200f401383790f96265c4da80a500664c044d8806b81d20a02019c03d0b120d4c04c403180d6004c01e802706f2020c01980a3004600c44d84083807a016c051406b807a004c505806b096a27940418031807a00c404a406b8026282c013837913fe00f44df93730fba4914b8c809880b70e1c148401380b6004c035405b80b600f4035858905b218bc125933b025e0942035c1a1049a016c01e862f01460d0c01189e523161f8c4ff87970c8a195a011c2d90c5e0e1c011405b807a03ec0d080a30c4e093403589bf136219042c8805b2e9901ae24d80110c7a0b7c0358111098e09b207dc009028a0d3c01e89bf04ea0a44091409b826a508a040c3e50fee1d4c3f887970fe61dac32084a10a5e02041f486b10d8e073c1db80d3018a1122040c7f70ea61fcc3d4876b0a221454222844b0e3a03ec1db403d813600f402dc5b7013100f60408491007a016c09781d10136151cb3e959707e6124cb49850c810300f424d809b11a6026497c87f30f52016c09781d12d7e0204263882e807b026c04c88d325f212bc3f88797007a1c541f083eb0922004c328809b03a21904112852302f6194c314839a80b7234c14387ef09b60a14144828711a6016c14a854707e50a5646982870512016c24987ef23461fc43cb809b03a20b6422a850d189a504a02dc7f30f520744248805b2d7e026202dc09b0b62124c0e8864100b60a541f9824d07360b7c1bc83c30a4e163c186429581360744320805b07e60a2e16f80a1a622015408980a0851359f446982870fde136c142c4af050a523a143c09b11a64be404c4285881a0262003d6c1000d0046008800680eb01d400340318062001a01ac035000d00e601c8006804300840034283ae3a001a140c5d1000d02060408006806700cc003407980f2001a04ac095000d0416082800683430684003427b89ce001a132c265000d04362e5810c84f30b44003427384f2001a122c245000d09762788006846b08d400341f783ee001a12dd689000d071e0e380068087172c021424daca6001a120d281000d0896a9b80068447142c003422189f2001a07cc0f9000d087e27e8006842f085c003421d89f6001a10ac299000d084e2478006841f172cb834207a4ae001a0ffd6a9000d0306060800683e3569400341e98b961aca0f3c84b000d078e281800683b3227c00341d78a3e001a0dcd49d000d06deb888006836b599c00341b3ad8e001a035c06b000d06beb248006835b17bc003419ba912001a01bc037000d065eaac8006832b5024003418fa4c2001a0bfc5cb0a9505ee29e800682f3172c0ec41778a82001a0b8c5e5000d059e2f180068293177c00341438bb6001a09dc5c1000d04d62df8006825316f400341258b32001a08cc597000d) (ReplayFast.packedGroup 6 0x25625a80212c7a013a037d21300034854002806f14d601bc0ba8095057e16bc2c4823b08ee0e0c06687290e9e1edc09e962d05260edc2ea85d3018e04b420181bd2a4a1c2400086de812b001458e406f82f2009c1bc82d50b1201bc39f811d145d01be013837900ba0d9454c405da42a0162029c42d15861122014c01503f2005401480b508c60024024c3f92aea121a014c02900420054b5d841d05c210dc228807b1642117a014c01505c2004423186630aca160c010858b00920e0401480b50476014c21b82a3080e064c3b3876f2346463436184e109c618149b8829724424f4409981310d71014e11d86630d7a10da014c01505c20084014845f086e101c228859b090d00a600a802122f20f84a098523086e00a41464049802a004423180210092014c21b82e100aa0a343b391a30cd20e1402e845f03d6565cb1183f880bb10dc146876904060b84b5f848680ab0f841f5917908bd014e00a82e108c60e140108015083a102423197590f1a19c409b835705b200241fc40498022198c05a823b071e00442c584370546101c22881930ece463467a92fb189d00860248021002a10d2024c04900f2047a024c34f002a014c008819f00422e44006804900de2dd2029c01500425aec5ba8b5f002a00845c880530706012419e8abb05be08ec31385bb081a590c0a9858901422dfa029c01500422974024801500425aec5ba846f172219141d08053007a2e1a029c01500422e44313865d09be01543e8805315760b641a1947d01a218245bf85230e6e18e40fa944280a7005401082df02220cc40298b7e80ab00540108b910c4e19743ef87c524524b4416b82d901da2dfc02a8aba804301e40104045871a0042010c049023e01140088021239a210cad487ef0fbe4b4404b800d155e0a2c5b740458092026432481bf2d7605d408f8021070e210c02e85570a9e15542c6956d0d0e19e491685fb05b60b743ee87ef23461f6c09781bb155e21b443480a50c0604e402280a9022606d455980810129011607c804480bb047c01083870c92017439f868914b25ce43f7409980ba047c010858900121cfc4218a2c80bb047c010805d00221bc408f802100ba00440c6839304a619c4b9887ef0fbe4b4404b800d155e06dc5b7409780421624187405d80ba06fcb5d811f00421a0c38c9677023a04bc0dd8aae80bb017403d8b57012b191c08f80212352012423780af15562d6cb9f805316a901ee1d0803c80bb0174024917907c216dc38a405d881a06fc02e804925f21fbc26d948f025e06ea02ec40d0742047c010804b0092192423792f903e61fcc057813b01fe2aca010c09500f60f1c02e83bd036e008202ec079023e01740088049029600341e0407b8092192402e801100f2047cb4287ef2346136c2dc8549073a00341e085eb00f6465c3ea840f08220b6c16e86b50f2212e204ac097078e02540248079003a047a04bc7410092017400896970fde468c3f987a900f2047c00483bd02960f041e996bf074e039cacb405d80ba026404a405d812e0e84121827d01da06cc1e995b703de017428a83a681331d043158079023e0b6404b83a104860124b5d83c108de192432f85ab2d2e0bcc14e87f10f6a0e9c00c8551242d025e1e380490c9201e408f96850fde468c31b83bd06f23bb4004803706f25aec082409580120ef2042c0f303f901ce025922680c30fb41f583d680bb0f8402483c707d645e41d34051827603b4192818e806b131c001400d80061314006402d8e820a9428240298eb20a92001c02d0052000c2698279036212c2016c4d5000500a6b3e800302f200540df80510052547c01a800302f206fc02880292a3e0044016812101dd00d61d495990402009c12f815b012d000e01a80510052000caa780952dd60044268821880075aec26c8003006a01440148095002202f4117805d00b500d603096bb00a200a405b80db09b2000c8bf958d012a49fc9a7882f02f2087401a94f72b3100d623c80350c7a515201ad27f0ada4d3c8e1958d005202dc1f780db017e01cc8bf93e3069a00d40af8c250f7e073419c4035a7c60044851808521b2443c8898035033e442201ac2a9006a084438b406180a25664b5d809512be00440e5825f00c249fa04ad6bb0129025e03084b0812b01440168120802b001400a408b870a0922037c46f02dd01060258674802b07ec11c80410029005e0bb80168083000c264809a802b02640458015000604d402084c503e100560088099011601bc2838015000612b200ac095013201bc00181a10cce58ec00a8234812b01bc0018135012a58ec0ff409580de000c04c8507012e022e0d0806f01321a6409a8667012a022c6158489032a188a045c08b0132028c0b981a11856131400181350cce07dc48582ed046902560458099098a000c09a86670129028e0458099098a000c09a86670146025611180950099028e26280a301be08c400b40a38342000c11a408b834205740af81510cce04d4092808a8133000c04d4097895a004204ac2ed04d605ca048c097002d021e13d80ba810b0784138842705fd016e02d83aa80f3024412383732a9a003a03ad2150021003e1238373001e049490a807504b259f41b980c10986142203ac2e7235a003c09280c125b1003e1b9805e801b01d426484c7097a0044334849b001e)))) (q (q (ReplayFast.packedGroup 6 0x118a02fc01508bd015e00a841c80ab00541fc4053802a2b2a027c01515e1012600a8aa8808b005459e4043802a2f3201ec015150500ee00a8ae8800f0c6c003402d84aa056c1804029807a0112009c0010c72004a00fc10f0122007a009c17b03c64cf4112400f8ad615cc049400180260004008838d001e002402581ec804b02742be80ac803b13048e683e6801f0024000801100260e34341800f00be0074291802510f614a43f987ef0fee482c8d18753005213041eb87012826173a014c38d10f61fdc3a987ef23461fc4399853b0a660d0c1d982bf056a18aca3a8c41019608fc9fd86ee804b0e3405284ef05b24734072813f096e083423c812f09161dac8e0941300421414274828c803b0e342d5801d004a0294277806505b21924072947908f204bc3da91c10059009643d87f30fe21e7c3cb8c4b009e0084152850e803b0e3493687f10f2e00748e683e7189612da00ec4ef18961302009c009002a01e4009801d1552505c3f2879f163a00941528aa1056a2d3a012c02100c62cf40108b1d282e1f94317858900ae14cc5a7401d803a00040088013001a01fc0d38aca803b000400883850026162403c862f05b2214499d87d1025e04dc03f8669000645f401084792a2215b420d841902f200a431c84c9003a0094b96806d0752148c2b8803b0c7e074a014c07f00061324a888001004a0ea4acb803b019e0fdc1a1960f00ce56d41ea8c00804b0044084808503090076a0b87e30e6618bc0ea82fb0206023a009c079000200441fc8463005200748be807f0026518a00ec0790002004423183f9025e05a4009d1cb0e9a1d0c39980010022118c1c28029090e55d41a19475013a02d41d981d5048630e2002c55b0ac60b641c3892d06a9000600480012d76001425f81f9003a014c02a838724da1fbc8d180250092004c02180630041010e009863900020024002805500a6010cb5d801d070e12fc0fc926d0fde468c01287f30f3e1dac3b2817508a203740c9401380020024002805500a65aec00e8387097e07e493687ef234600943f9879f0026008415e82a4804b158c2068c4107cd004e000800500aa168c25f81f900a60e1c93687ef23461fc400e81bf2d7600240ba804f262e04bc085810f00260cb423583ad08de128a009c38724da0b643f985a30fee1d4c3cf87a90f422d0c009839703be0092009c3870ffe31e4086801280ab014c1a7801d2d76001425f859d001200041fc807f05c200a416c840d08de012422f84df0c9601542b385f70b0e18c402b86d080ab001425f8001003a5aec03f840d0092014c1a78029247207a48d7401d8002007490a852a803b5aec0008421000a12fc21b81f90a4249043f791a30012143c16c838706aa158c037400580120004029800500aa00742878437077e11b200ec00100a60014b5d8009003a158c20683e700f601fa00ec053069e0014000805501c600240ba801d009214d42a9857b016a14dc16c92670c8e1fcc3fb879f0ea6004c63c853080ab000402980052d760024030842107ce01fc03d856300a901ee1c396bb0842310433887f724cd01860008053000a0024030850f086e0e1c037856318d63102037c00100de11bc290406f800a000421b83870012143c16c80490906191c2b085590cc600642824061881a0156024817900a60014004800107ea458403084e9061601541704053a42a5aec000852b094e10340fd804908c6062c8d487f30f5213b4b5f84ee809301ec00081fb003a002405a8535242a038c298805d0ab20b6432f86490ac25aec29f846f0032122a021c3830b4617f43f791a30c6e014c287401d802a010c00480010092143c290801d086d012600a8043001200041a7827d0c16014c0d2804880a70e0c11d87f30fde1e7c8d18aa1188201ba021c001242a14ac13e96bb0b5e00040ba921508c6038c27684a70c924be42378b3f0fe61fc43fb876b0f3e1df43a98aa109721e3c38591b918ee073c0de40018012010c91487e50f3e00042d6858900a601f404b803d03d901f691487dd230648548d491cb23065cc40c54053808648a43f2879f000216b4002858900a649dc2e9802100c601f4ada8c0b00c656d48b2407d808648a400085ad0b121f943cf85d301ae49dc010809d089a10e4a108523267a01f2029d6bb000a01fc02984b50042018c04e8101057e0ae404a8001081a010c91487e50ed616b40df80990486489418a83a1055e0ab457994208133103491487dd248a1f8c399805914ea2a0c16c948f03ba04bc11b810b2ed2489204bc2432c81014e15f800100865aec002807f24521f7492287e50f3e16b42c4971900a600840318a75179a090c02b85252c822f52029d6bb000a01fc0008043245210343f2876b0eca16b42c4817508a2014a04ac0432d76001403f804f00424bfc56a406f809e0082000d6bb000a000403f85ab0b1201bc04a92290fca1e7c90983a116260e1c3399255046e485c5cf40958c5e002455f406f807a00241cf8abe807b485416a400180de000400280950fc60024565862f0cba484c58e82d907422e7423795ed007a2ec204ad41700122b2a037c001074201bc04c803d012e1fbc3ef9417012a30ca04cc00104860e8403785ab0b1204bc04c87b70fde485c04b4099a3461f7ca0b92290bf606441c38356812f5a5458886331729) (ReplayFast.packedGroup 6 0x87415c8015008209bc3f487530386299c0a38b18802b001c00896bb002600ac9d187e90ea6070a007c00700225aec009862f0042164400792ff012a006c048400fa60a1f748c192510cd603f43578a5e8017008c53340078002002c0038175002e003c18e8321002a02a4013856f0afe15dc0ec809f0996135c01a807900b5009e0008007001e0c74005832102ea005412092fb04ee00dc115820b004e022c855907b20a638f423a80c50161009e0ba92fb014e00c407a40158002003c00582f1069a08ac00b821304b60004007800b05e2001c1a6822b063a0c8400b821304820c640ba81812996022c13b90ab226e44b483d90530806034c23a87250ef2118405c8446801f001c007817501e5003e000800f0016001c0ba8027002a075c044939c802b000400b8015037202249f184d702d5009e0168079004d00b6005800f06e600b2018c4cb040900b60ba808b010a42ac87083b12012133489a400f805a000400b800b001e084c018803305ce0db40ad82088067000400780170016022c0cb90ab21c244dc8968c731d820ec4094840306de09a4095921f20f6362c0468fa2806346ac013400f8002005c00581750426001c00780790061003e03c8001002e02bc0cb400b801e002a013c17501160214883400f800205d403c80ed0072022c03384cf2269002e0038175272e0bba003c007001e0bc41ba40078016001c01384cd00d1009e003800b008e0952003c0010016005c02680610002005c026800b000e0b8c2678032800f0004007800b002e084c003804d02ea021401384cf06f9009e0008017001e002c109800702ea02141b0911a800f000400382068017000400b800b05e2003ca5e8175010d002e0ba92fb0016000400b81b8801f00040078175002e009c027804d03724bea027c001001e05d4027821f2c760cda027c00102ea003c06c8017010d009e0078027001705d426584d70112002a013c027001e05d401a802d275e01f4005402d8002005c13d40278002003c0ba801704f64c52007c00f004e05d401c82e2801f009c0ba802d001e133c0198039800201e40768084805b000401384cd006e00b41808229009d003e0008175004e003c00b825d0072056c0cc403980020a3c0b18272801f000400b800f0446070409280790372099404d8332804f000400b8039004e1334267804c804f000400b8039005a0c040ac802709ae085a01cc2550002015c13f82e31e5605d400b883b076238c42658ca906c2087401c405788663fca027c157051d010e30a8b2e805f5c2c0364017801a005c291802f00aa14842db82a700c900be00080170a4600bc0328343009e1f242c68283008500be31780170a4600842c892270fc61f743cb924500ca074c62585ff256e01ba00bc2f1010201ac006802f00fa005c26c83132a0a4c4a00bc00100d60034017807d0042020417881c12a0a005c88083f501460d0c8b0805709d2141202bc62f0b224bfc03f80570be500be00082f1010206fc04b9505014202cc0f8802f080201c409480d307ea13640d581a905d6086c1d8834306824cc4811842f236d02ce00080c081430bc404080972a0a000406081bf00e2068c26c4097810201ac189802f037e0bc4262950525bd01ae00080e9010201ac9a54081812e148c010800d002618bc050864925fe01e404040a1801a004c0108523005619140e94097800205c40b3814305e201dc04e8439044203ea040c84303a62cba03dc4b500fd01b65d1861514c1019e05980852271018e04883230129013e31382c307be1f442a79482807306b40424025809e01ec16b95a0802701e40048013098213bc01c801d803a015432081832691007602a84a7002200740108025005201642dc8702804b0004204805502760e8407682430a5656dc5eb818b0fe61994276401d868600040748055269614ac2ba85b717ae0f7c3fb85230ea609ec0cb80292d79004e02a800900c6029432083e701320074008806705b60b7416b85fb002201541c385850b2a5dc41068783022a1fbc8d18359025e04e404085350b72143c03683d7000219440df805500260e64628802101d20092036c06d0f05020602a87830fe21e5c00886410b0a1654ad0850f07ae16dc036c40d0101019e0008055070e4f64ab6853502760e8428785b7081a4f7c106823707da03b40aa95b707ad018e02a830b013212dc0008055239a004416c8387000a04fc106848b02760e8428292670fde468c1aa8065046e155c0aa80ed2b6e1232030c27f099e0c0202fc7df25a22ce202bc5b70b622e7a02ac00100120154036862b00c61914006805708de01e403082d90cc6019c04b87d1078a1f1405084df035e017a04bc06300120154075806c80cf002402a806d0c56018c322800d00ae11bc03c806105b2198c04b84dd18621b3c3a187cf06865cdc31b931f0a46019ca09805e8127000407481191052024a02dc01100b603dc0c34051a5f22c7a004c079069600341bc80090209005600a80508063005401840b5802a038a015c015005501fe00a807e8167005406a40af802a0792051c0150191028600a85f88137005412b4099802a167204bc0150acd025600a8b288123005453a408f802a2b52042c015075101f600a84c280f7005451e406f802a2f12036c015090d019e00a80b480c700541704061802a)) (q (ReplayFast.packedGroup 5 0x15f410a81d5045a0f34a9080ab090a2b5c54f8ac1007e04bc32880ac800f000c00480a5001a462c3ee91832396001cb988a9c800f00240019251060a2af2002d2ff011d000e0008017000603a49a585750106002a001c00f00060014010800700f60152003c021001e000c0028079002e0bc400382d9003212d42c8873f00e61f7400a941309e60d2200ac01514f21904a3c4019801e000c0094007801e000c009800500f20084007800305e212d42c880730fba460c003400f8002001403c8017001e132c13d80190036008401a8013002a12d42c8807f2d16047402c401b8002007c00784cb26ae004c00e807f002e4d2c10e81130572104c20281252d5e006413d84cf068655bc141801b0079007e000800f09964d5c009801d00fe005c9a5821d0226104c20281252d5e006413d84cf00f20d0c14180450037007c968810b0fba1fa409792450ea6523c00d401d8002005c00784cb2696087415c801904f601e400e80c3068600a43ad401d8032003c26593570046004a00cc001002e003c265827b00f200ac00c93570026007416a811c803b000402c97290fde0a0c02f4019800a00ac01080350026005425a811d0059003e005800f0031002e04e800a803301540028021096a003403f400f8002005c0dc8005003a002c00c8001002e079c0dc800e803b000400b81e70372027400e800f801e0994010800500f2009c31784b50b2200b439f8233150d00b60068b2e804f01e4277848b04ce123200ec001013a005c0dc80050033006401084b50b225a2ca80800d2db1006600086410c56005c0dc8079016a041c3f887ef23460064006801c8033001403c80b50c82197c16c89212c7200641ab849d001a14fa00ac0b5096a0052007c5b70b72299a005c001002e03a4a10819a800f01fc0288b12800b00040028017000e134413d40078002005c0dc8005800a009c02a800701220b1c04a4007800a0154317800700225aec03f800f002e4bfc0498020800b001c0089215000a001c00896bb0016129458f814714d9002e002800b09da0efc298400ba6e609bc3ee9183000e004416a802d00160172016cc490c2a2c62002c00700225aec1788027000a0054016853f094e5a4c25b402d80821f748c1802e800b009c1308b3f0bb214ac002932c804f001c03a400f800e0044b5d8079001e01fc00a800700225aec00982f100821f748c1802707b2008c53c4027ad76010c02e4015805201fa007c079000e0044b5d801305e2003c00a802b00821f8c0e280950706024200dc00100f2005c074934b043a0ae403140158052003e0008079000e0044b5d8013002e0bc400780e92696) (q (ReplayFast.packedGroup 2 0x1e4024800500420a0c01d92d10fba002c2f38010801700040018009000e0014010828300764b443f187970fca1ea42c684dd014a01e4024800d00fe012c04c808f08de191402987c711b25d6c01240058006001c004800d00fe012c002400780f20004001800901660034003802101d20a0c04e80770872) (ReplayFast.packedGroup 0 0x34009800100060034003807f0012)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok32680 : (runProg 6 (evenMask 217) (s32680,get4 s32680 0) p32680).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit112466.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H2_R1_H2_R1_H4_R1_H3_R1_H1_R1_H3_R1.H3 := by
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
  have Z146 := (m.upC 3 0 [2, 19] (by decide))
  have Z152 := (m.upC 3 0 [7, 11] (by decide))
  have Z153 := (m.upC 3 0 [7, 19] (by decide))
  have Z154 := (m.upC 3 0 [7, 35] (by decide))
  have Z156 := (m.upC 3 0 [11, 35] (by decide))
  have Z157 := (m.upC 3 0 [19, 35] (by decide))
  have Z158 := (m.lowC 3 0 [2, 1, 7, 11, 19, 35] (by decide))
  have Z160 := (m.upC 3 1 [2, 7] (by decide))
  have Z162 := (m.upC 3 1 [2, 19] (by decide))
  have Z164 := (m.upC 3 1 [1, 7] (by decide))
  have Z166 := (m.upC 3 1 [1, 19] (by decide))
  have Z169 := (m.upC 3 1 [7, 19] (by decide))
  have Z174 := (m.lowC 3 1 [2, 1, 7, 11, 19, 35] (by decide))
  have Z175 := (m.sepC 4 (by decide))
  have Z176 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z180 := (m.upC 4 0 [5, 0, 12] (by decide))
  have Z186 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z193 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z202 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z206 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z212 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z213 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z214 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z218 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z219 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z249 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z250 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z254 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z256 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z262 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z263 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z268 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z274 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z281 := (m.sepC 6 (by decide))
  have Z290 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z291 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z296 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z301 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z302 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z303 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z304 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z309 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z310 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z315 := (m.upC 6 1 [7, 14, 22] (by decide))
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
  have Z379 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z384 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z396 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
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
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z485 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z500 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z506 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z531 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z551 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z554 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z557 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z560 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z563 := (m.upC 11 0 [15, 3, 27] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z611 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z613 := (m.upC 12 0 [14, 4, 28] (by decide))
  have Z614 := (m.upC 12 0 [14, 4, 44] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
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
  have Z641 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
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
  have Z705 := (m.sepC 14 (by decide))
  have Z706 := (m.upC 14 0 [15, 12, 10] (by decide))
  have Z707 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z708 := (m.upC 14 0 [15, 12, 30] (by decide))
  have Z710 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z711 := (m.upC 14 0 [15, 10, 30] (by decide))
  have Z713 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z716 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z717 := (m.upC 14 0 [12, 10, 30] (by decide))
  have Z719 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z722 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z728 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z729 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z731 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z732 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z733 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z736 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z741 := (m.upC 14 1 [15, 30, 46] (by decide))
  have Z742 := (m.upC 14 1 [12, 10, 6] (by decide))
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
  have Z753 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z754 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z755 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z756 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z764 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z766 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z825 := (m.upC 16 0 [18, 24, 0] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z851 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z854 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z889 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z890 := (m.lowC 17 0 [19, 21, 25, 1, 49] (by decide))
  have Z891 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z903 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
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
  have Z1036 := (m.upC 20 0 [22, 16, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1039 := (m.upC 20 0 [22, 4, 52] (by decide))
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
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1131 := (m.upC 22 0 [23, 20, 30] (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1134 := (m.upC 22 0 [23, 18, 30] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1143 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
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
  have Z1175 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1178 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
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
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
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
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1385 := (m.upC 26 1 [30, 18, 58] (by decide))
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
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1474 := (m.upC 28 1 [29, 30, 24] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1543 := (m.upC 29 1 [25, 21, 13] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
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
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1596 := (m.upC 30 1 [26, 22, 14] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1611 := (m.upC 31 0 [30, 27, 23] (by decide))
  have Z1612 := (m.upC 31 0 [30, 27, 15] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1700 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1738 := (m.lowC 33 0 [35, 37, 41, 49, 1] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1776 := (m.upC 34 0 [32, 38, 42] (by decide))
  have Z1777 := (m.upC 34 0 [32, 38, 50] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1816 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1837 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1874 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1883 := (m.upC 36 0 [38, 32, 52] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1888 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1891 := (m.upC 36 0 [44, 52, 4] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1907 := (m.upC 36 1 [37, 52, 4] (by decide))
  have Z1914 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1917 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1935 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1938 := (m.upC 37 0 [39, 45, 53] (by decide))
  have Z1939 := (m.upC 37 0 [39, 45, 5] (by decide))
  have Z1942 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1947 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1981 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2000 := (m.lowC 38 0 [39, 36, 34, 54, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2003 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2031 := (m.upC 39 0 [38, 37, 35] (by decide))
  have Z2033 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2034 := (m.upC 39 0 [38, 37, 7] (by decide))
  have Z2036 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2040 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2046 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2097 := (m.upC 40 0 [42, 32, 56] (by decide))
  have Z2099 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2100 := (m.upC 40 0 [44, 32, 56] (by decide))
  have Z2102 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2176 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2178 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2182 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2302 := (m.upC 44 0 [45, 40, 12] (by decide))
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
  have Z2356 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2370 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2374 := (m.lowC 45 0 [47, 41, 37, 61, 13] (by decide))
  have Z2430 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2431 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2437 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2443 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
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
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2524 := (m.upC 48 0 [52, 56, 32] (by decide))
  have Z2525 := (m.upC 48 0 [52, 56, 16] (by decide))
  have Z2538 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2544 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2550 := (m.upC 48 1 [52, 56, 32] (by decide))
  have Z2551 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2575 := (m.upC 49 0 [51, 57, 17] (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2598 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2599 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2600 := (m.upC 49 1 [51, 57, 33] (by decide))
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
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2659 := (m.upC 50 1 [58, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2662 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2667 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2668 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2671 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2672 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2673 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2674 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2675 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2677 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2678 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2679 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2683 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2684 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2693 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2696 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2699 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2705 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2713 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2715 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2716 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2717 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2718 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2719 := (m.pinC 52 0 (by decide))
  have Z2720 := (m.pinC 52 1 (by decide))
  have Z2721 := (m.upC 52 0 [53, 54] (by decide))
  have Z2722 := (m.upC 52 0 [53, 48] (by decide))
  have Z2723 := (m.upC 52 0 [53, 60] (by decide))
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
  have Z2836 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2845 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2890 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2902 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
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
  have Z2930 := (m.upC 56 1 [57, 58] (by decide))
  have Z2932 := (m.upC 56 1 [57, 48] (by decide))
  have Z2933 := (m.upC 56 1 [57, 40] (by decide))
  have Z2934 := (m.upC 56 1 [57, 24] (by decide))
  have Z2935 := (m.upC 56 1 [58, 60] (by decide))
  have Z2936 := (m.upC 56 1 [58, 48] (by decide))
  have Z2937 := (m.upC 56 1 [58, 40] (by decide))
  have Z2938 := (m.upC 56 1 [58, 24] (by decide))
  have Z2941 := (m.upC 56 1 [60, 24] (by decide))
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
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2980 := (m.upC 57 1 [56, 49, 41] (by decide))
  have Z2981 := (m.upC 57 1 [56, 49, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3000 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3001 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3002 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3010 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3013 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3036 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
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
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3243 := (m.upC 62 1 [63, 58, 46] (by decide))
  have Z3244 := (m.upC 62 1 [63, 58, 30] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3256 := (m.upC 62 1 [58, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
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
  have Z3378 := (m.bitC 5 4 (by decide))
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
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3583 := (m.bitC 27 2 (by decide))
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
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3743 := (m.bitC 45 1 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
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
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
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
  have Z3910 := (m.poolC true [25] [1, 2] 0 1 (by decide))
  have Z3942 := (m.poolC true [44] [1, 2] 0 1 (by decide))
  have Z3950 := (m.poolC true [49] [1, 2] 0 1 (by decide))
  have Z3954 := (m.poolC true [50] [1, 2] 0 1 (by decide))
  have Z3958 := (m.poolC true [55] [1, 2] 0 1 (by decide))
  have Z3962 := (m.poolC true [59] [1, 2] 0 1 (by decide))
  have Z4056 := (m.poolC true [14, 22] [2] 0 1 (by decide))
  have Z4058 := (m.poolC true [14, 25] [1] 1 0 (by decide))
  have Z4060 := (m.poolC true [14, 25] [2] 0 1 (by decide))
  have Z4068 := (m.poolC true [14, 28] [2] 0 1 (by decide))
  have Z4076 := (m.poolC true [14, 37] [2] 0 1 (by decide))
  have Z4077 := (m.poolC true [14, 38] [1] 0 0 (by decide))
  have Z4080 := (m.poolC true [14, 38] [2] 0 1 (by decide))
  have Z4086 := (m.poolC true [14, 42] [1] 1 0 (by decide))
  have Z4088 := (m.poolC true [14, 42] [2] 0 1 (by decide))
  have Z4089 := (m.poolC true [14, 44] [1] 0 0 (by decide))
  have Z4091 := (m.poolC true [14, 44] [2] 0 0 (by decide))
  have Z4092 := (m.poolC true [14, 44] [2] 0 1 (by decide))
  have Z4098 := (m.poolC true [14, 49] [1] 1 0 (by decide))
  have Z4100 := (m.poolC true [14, 49] [2] 0 1 (by decide))
  have Z4104 := (m.poolC true [14, 50] [2] 0 1 (by decide))
  have Z4106 := (m.poolC true [14, 55] [1] 1 0 (by decide))
  have Z4108 := (m.poolC true [14, 55] [2] 0 1 (by decide))
  have Z4112 := (m.poolC true [14, 59] [2] 0 1 (by decide))
  have Z4114 := (m.poolC true [14, 61] [1] 1 0 (by decide))
  have Z4116 := (m.poolC true [14, 61] [2] 0 1 (by decide))
  have Z4118 := (m.poolC true [14, 62] [1] 1 0 (by decide))
  have Z4120 := (m.poolC true [14, 62] [2] 0 1 (by decide))
  have Z4190 := (m.poolC true [22, 25] [1] 1 0 (by decide))
  have Z4192 := (m.poolC true [22, 25] [2] 0 1 (by decide))
  have Z4198 := (m.poolC true [22, 28] [1] 1 0 (by decide))
  have Z4200 := (m.poolC true [22, 28] [2] 0 1 (by decide))
  have Z4205 := (m.poolC true [22, 37] [1] 0 0 (by decide))
  have Z4206 := (m.poolC true [22, 37] [1] 1 0 (by decide))
  have Z4208 := (m.poolC true [22, 37] [2] 0 1 (by decide))
  have Z4210 := (m.poolC true [22, 38] [1] 1 0 (by decide))
  have Z4212 := (m.poolC true [22, 38] [2] 0 1 (by decide))
  have Z4218 := (m.poolC true [22, 42] [1] 1 0 (by decide))
  have Z4220 := (m.poolC true [22, 42] [2] 0 1 (by decide))
  have Z4224 := (m.poolC true [22, 44] [2] 0 1 (by decide))
  have Z4230 := (m.poolC true [22, 49] [1] 1 0 (by decide))
  have Z4233 := (m.poolC true [22, 50] [1] 0 0 (by decide))
  have Z4234 := (m.poolC true [22, 50] [1] 1 0 (by decide))
  have Z4236 := (m.poolC true [22, 50] [2] 0 1 (by decide))
  have Z4238 := (m.poolC true [22, 55] [1] 1 0 (by decide))
  have Z4240 := (m.poolC true [22, 55] [2] 0 1 (by decide))
  have Z4242 := (m.poolC true [22, 59] [1] 1 0 (by decide))
  have Z4244 := (m.poolC true [22, 59] [2] 0 1 (by decide))
  have Z4245 := (m.poolC true [22, 61] [1] 0 0 (by decide))
  have Z4246 := (m.poolC true [22, 61] [1] 1 0 (by decide))
  have Z4247 := (m.poolC true [22, 61] [2] 0 0 (by decide))
  have Z4248 := (m.poolC true [22, 61] [2] 0 1 (by decide))
  have Z4250 := (m.poolC true [22, 62] [1] 1 0 (by decide))
  have Z4252 := (m.poolC true [22, 62] [2] 0 1 (by decide))
  have Z4258 := (m.poolC true [25, 28] [1] 1 0 (by decide))
  have Z4260 := (m.poolC true [25, 28] [2] 0 1 (by decide))
  have Z4265 := (m.poolC true [25, 37] [1] 0 0 (by decide))
  have Z4266 := (m.poolC true [25, 37] [1] 1 0 (by decide))
  have Z4267 := (m.poolC true [25, 37] [2] 0 0 (by decide))
  have Z4268 := (m.poolC true [25, 37] [2] 0 1 (by decide))
  have Z4270 := (m.poolC true [25, 38] [1] 1 0 (by decide))
  have Z4272 := (m.poolC true [25, 38] [2] 0 1 (by decide))
  have Z4280 := (m.poolC true [25, 42] [2] 0 1 (by decide))
  have Z4284 := (m.poolC true [25, 44] [2] 0 1 (by decide))
  have Z4290 := (m.poolC true [25, 49] [1] 1 0 (by decide))
  have Z4291 := (m.poolC true [25, 49] [2] 0 0 (by decide))
  have Z4292 := (m.poolC true [25, 49] [2] 0 1 (by decide))
  have Z4293 := (m.poolC true [25, 50] [1] 0 0 (by decide))
  have Z4294 := (m.poolC true [25, 50] [1] 1 0 (by decide))
  have Z4296 := (m.poolC true [25, 50] [2] 0 1 (by decide))
  have Z4298 := (m.poolC true [25, 55] [1] 1 0 (by decide))
  have Z4300 := (m.poolC true [25, 55] [2] 0 1 (by decide))
  have Z4301 := (m.poolC true [25, 59] [1] 0 0 (by decide))
  have Z4302 := (m.poolC true [25, 59] [1] 1 0 (by decide))
  have Z4303 := (m.poolC true [25, 59] [2] 0 0 (by decide))
  have Z4304 := (m.poolC true [25, 59] [2] 0 1 (by decide))
  have Z4305 := (m.poolC true [25, 61] [1] 0 0 (by decide))
  have Z4306 := (m.poolC true [25, 61] [1] 1 0 (by decide))
  have Z4307 := (m.poolC true [25, 61] [2] 0 0 (by decide))
  have Z4308 := (m.poolC true [25, 61] [2] 0 1 (by decide))
  have Z4310 := (m.poolC true [25, 62] [1] 1 0 (by decide))
  have Z4312 := (m.poolC true [25, 62] [2] 0 1 (by decide))
  have Z4373 := (m.poolC true [28, 37] [1] 0 0 (by decide))
  have Z4376 := (m.poolC true [28, 37] [2] 0 1 (by decide))
  have Z4380 := (m.poolC true [28, 38] [2] 0 1 (by decide))
  have Z4388 := (m.poolC true [28, 42] [2] 0 1 (by decide))
  have Z4392 := (m.poolC true [28, 44] [2] 0 1 (by decide))
  have Z4398 := (m.poolC true [28, 49] [1] 1 0 (by decide))
  have Z4400 := (m.poolC true [28, 49] [2] 0 1 (by decide))
  have Z4401 := (m.poolC true [28, 50] [1] 0 0 (by decide))
  have Z4402 := (m.poolC true [28, 50] [1] 1 0 (by decide))
  have Z4404 := (m.poolC true [28, 50] [2] 0 1 (by decide))
  have Z4406 := (m.poolC true [28, 55] [1] 1 0 (by decide))
  have Z4408 := (m.poolC true [28, 55] [2] 0 1 (by decide))
  have Z4409 := (m.poolC true [28, 59] [1] 0 0 (by decide))
  have Z4410 := (m.poolC true [28, 59] [1] 1 0 (by decide))
  have Z4412 := (m.poolC true [28, 59] [2] 0 1 (by decide))
  have Z4414 := (m.poolC true [28, 61] [1] 1 0 (by decide))
  have Z4416 := (m.poolC true [28, 61] [2] 0 1 (by decide))
  have Z4418 := (m.poolC true [28, 62] [1] 1 0 (by decide))
  have Z4420 := (m.poolC true [28, 62] [2] 0 1 (by decide))
  have Z4470 := (m.poolC true [37, 38] [1] 1 0 (by decide))
  have Z4472 := (m.poolC true [37, 38] [2] 0 1 (by decide))
  have Z4477 := (m.poolC true [37, 42] [1] 0 0 (by decide))
  have Z4478 := (m.poolC true [37, 42] [1] 1 0 (by decide))
  have Z4480 := (m.poolC true [37, 42] [2] 0 1 (by decide))
  have Z4484 := (m.poolC true [37, 44] [2] 0 1 (by decide))
  have Z4490 := (m.poolC true [37, 49] [1] 1 0 (by decide))
  have Z4492 := (m.poolC true [37, 49] [2] 0 1 (by decide))
  have Z4493 := (m.poolC true [37, 50] [1] 0 0 (by decide))
  have Z4496 := (m.poolC true [37, 50] [2] 0 1 (by decide))
  have Z4497 := (m.poolC true [37, 55] [1] 0 0 (by decide))
  have Z4498 := (m.poolC true [37, 55] [1] 1 0 (by decide))
  have Z4499 := (m.poolC true [37, 55] [2] 0 0 (by decide))
  have Z4500 := (m.poolC true [37, 55] [2] 0 1 (by decide))
  have Z4501 := (m.poolC true [37, 59] [1] 0 0 (by decide))
  have Z4502 := (m.poolC true [37, 59] [1] 1 0 (by decide))
  have Z4503 := (m.poolC true [37, 59] [2] 0 0 (by decide))
  have Z4504 := (m.poolC true [37, 59] [2] 0 1 (by decide))
  have Z4505 := (m.poolC true [37, 61] [1] 0 0 (by decide))
  have Z4506 := (m.poolC true [37, 61] [1] 1 0 (by decide))
  have Z4507 := (m.poolC true [37, 61] [2] 0 0 (by decide))
  have Z4508 := (m.poolC true [37, 61] [2] 0 1 (by decide))
  have Z4510 := (m.poolC true [37, 62] [1] 1 0 (by decide))
  have Z4512 := (m.poolC true [37, 62] [2] 0 1 (by decide))
  have Z4518 := (m.poolC true [38, 42] [1] 1 0 (by decide))
  have Z4520 := (m.poolC true [38, 42] [2] 0 1 (by decide))
  have Z4524 := (m.poolC true [38, 44] [2] 0 1 (by decide))
  have Z4530 := (m.poolC true [38, 49] [1] 1 0 (by decide))
  have Z4532 := (m.poolC true [38, 49] [2] 0 1 (by decide))
  have Z4533 := (m.poolC true [38, 50] [1] 0 0 (by decide))
  have Z4536 := (m.poolC true [38, 50] [2] 0 1 (by decide))
  have Z4538 := (m.poolC true [38, 55] [1] 1 0 (by decide))
  have Z4540 := (m.poolC true [38, 55] [2] 0 1 (by decide))
  have Z4541 := (m.poolC true [38, 59] [1] 0 0 (by decide))
  have Z4542 := (m.poolC true [38, 59] [1] 1 0 (by decide))
  have Z4544 := (m.poolC true [38, 59] [2] 0 1 (by decide))
  have Z4546 := (m.poolC true [38, 61] [1] 1 0 (by decide))
  have Z4548 := (m.poolC true [38, 61] [2] 0 1 (by decide))
  have Z4550 := (m.poolC true [38, 62] [1] 1 0 (by decide))
  have Z4552 := (m.poolC true [38, 62] [2] 0 1 (by decide))
  have Z4590 := (m.poolC true [42, 44] [1] 1 0 (by decide))
  have Z4592 := (m.poolC true [42, 44] [2] 0 1 (by decide))
  have Z4600 := (m.poolC true [42, 49] [2] 0 1 (by decide))
  have Z4604 := (m.poolC true [42, 50] [2] 0 1 (by decide))
  have Z4606 := (m.poolC true [42, 55] [1] 1 0 (by decide))
  have Z4608 := (m.poolC true [42, 55] [2] 0 1 (by decide))
  have Z4609 := (m.poolC true [42, 59] [1] 0 0 (by decide))
  have Z4610 := (m.poolC true [42, 59] [1] 1 0 (by decide))
  have Z4612 := (m.poolC true [42, 59] [2] 0 1 (by decide))
  have Z4614 := (m.poolC true [42, 61] [1] 1 0 (by decide))
  have Z4616 := (m.poolC true [42, 61] [2] 0 1 (by decide))
  have Z4618 := (m.poolC true [42, 62] [1] 1 0 (by decide))
  have Z4620 := (m.poolC true [42, 62] [2] 0 1 (by decide))
  have Z4626 := (m.poolC true [44, 49] [1] 1 0 (by decide))
  have Z4629 := (m.poolC true [44, 50] [1] 0 0 (by decide))
  have Z4632 := (m.poolC true [44, 50] [2] 0 1 (by decide))
  have Z4633 := (m.poolC true [44, 55] [1] 0 0 (by decide))
  have Z4634 := (m.poolC true [44, 55] [1] 1 0 (by decide))
  have Z4635 := (m.poolC true [44, 55] [2] 0 0 (by decide))
  have Z4636 := (m.poolC true [44, 55] [2] 0 1 (by decide))
  have Z4637 := (m.poolC true [44, 59] [1] 0 0 (by decide))
  have Z4638 := (m.poolC true [44, 59] [1] 1 0 (by decide))
  have Z4640 := (m.poolC true [44, 59] [2] 0 1 (by decide))
  have Z4644 := (m.poolC true [44, 61] [2] 0 1 (by decide))
  have Z4646 := (m.poolC true [44, 62] [1] 1 0 (by decide))
  have Z4648 := (m.poolC true [44, 62] [2] 0 1 (by decide))
  have Z4673 := (m.poolC true [49, 50] [1] 0 0 (by decide))
  have Z4676 := (m.poolC true [49, 50] [2] 0 1 (by decide))
  have Z4677 := (m.poolC true [49, 55] [1] 0 0 (by decide))
  have Z4678 := (m.poolC true [49, 55] [1] 1 0 (by decide))
  have Z4680 := (m.poolC true [49, 55] [2] 0 1 (by decide))
  have Z4681 := (m.poolC true [49, 59] [1] 0 0 (by decide))
  have Z4682 := (m.poolC true [49, 59] [1] 1 0 (by decide))
  have Z4684 := (m.poolC true [49, 59] [2] 0 1 (by decide))
  have Z4686 := (m.poolC true [49, 61] [1] 1 0 (by decide))
  have Z4688 := (m.poolC true [49, 61] [2] 0 1 (by decide))
  have Z4690 := (m.poolC true [49, 62] [1] 1 0 (by decide))
  have Z4692 := (m.poolC true [49, 62] [2] 0 1 (by decide))
  have Z4693 := (m.poolC true [50, 55] [1] 0 0 (by decide))
  have Z4696 := (m.poolC true [50, 55] [2] 0 1 (by decide))
  have Z4698 := (m.poolC true [50, 59] [1] 1 0 (by decide))
  have Z4700 := (m.poolC true [50, 59] [2] 0 1 (by decide))
  have Z4701 := (m.poolC true [50, 61] [1] 0 0 (by decide))
  have Z4704 := (m.poolC true [50, 61] [2] 0 1 (by decide))
  have Z4706 := (m.poolC true [50, 62] [1] 1 0 (by decide))
  have Z4708 := (m.poolC true [50, 62] [2] 0 1 (by decide))
  have Z4709 := (m.poolC true [55, 59] [1] 0 0 (by decide))
  have Z4710 := (m.poolC true [55, 59] [1] 1 0 (by decide))
  have Z4712 := (m.poolC true [55, 59] [2] 0 1 (by decide))
  have Z4714 := (m.poolC true [55, 61] [1] 1 0 (by decide))
  have Z4716 := (m.poolC true [55, 61] [2] 0 1 (by decide))
  have Z4717 := (m.poolC true [55, 62] [1] 0 0 (by decide))
  have Z4718 := (m.poolC true [55, 62] [1] 1 0 (by decide))
  have Z4719 := (m.poolC true [55, 62] [2] 0 0 (by decide))
  have Z4720 := (m.poolC true [55, 62] [2] 0 1 (by decide))
  have Z4721 := (m.poolC true [59, 61] [1] 0 0 (by decide))
  have Z4722 := (m.poolC true [59, 61] [1] 1 0 (by decide))
  have Z4724 := (m.poolC true [59, 61] [2] 0 1 (by decide))
  have Z4725 := (m.poolC true [59, 62] [1] 0 0 (by decide))
  have Z4726 := (m.poolC true [59, 62] [1] 1 0 (by decide))
  have Z4727 := (m.poolC true [59, 62] [2] 0 0 (by decide))
  have Z4728 := (m.poolC true [59, 62] [2] 0 1 (by decide))
  have Z4729 := (m.poolC true [61, 62] [1] 0 0 (by decide))
  have Z4730 := (m.poolC true [61, 62] [1] 1 0 (by decide))
  have Z4731 := (m.poolC true [61, 62] [2] 0 0 (by decide))
  have Z4732 := (m.poolC true [61, 62] [2] 0 1 (by decide))
  have Z4921 := (m.poolC true [14, 22, 25] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [14, 22, 28] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [14, 22, 37] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [14, 22, 38] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [14, 22, 42] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [14, 22, 44] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [14, 22, 49] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [14, 22, 50] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [14, 22, 59] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [14, 25, 28] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [14, 25, 37] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [14, 25, 38] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [14, 25, 42] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [14, 25, 44] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [14, 25, 55] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [14, 25, 59] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [14, 25, 61] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [14, 25, 62] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [14, 28, 37] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [14, 28, 38] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [14, 28, 42] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [14, 28, 44] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [14, 28, 49] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [14, 28, 50] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [14, 28, 55] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [14, 28, 59] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [14, 28, 61] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [14, 28, 62] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [14, 37, 38] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [14, 37, 42] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [14, 37, 44] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [14, 37, 49] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [14, 37, 50] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [14, 37, 55] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [14, 37, 59] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [14, 38, 42] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [14, 38, 44] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [14, 38, 49] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [14, 38, 50] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [14, 38, 55] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [14, 38, 59] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [14, 38, 61] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [14, 38, 62] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [14, 42, 44] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [14, 42, 55] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [14, 42, 59] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [14, 42, 61] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [14, 42, 62] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [14, 44, 49] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [14, 44, 50] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [14, 44, 55] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [14, 44, 59] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [14, 44, 61] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [14, 44, 62] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [14, 49, 50] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [14, 49, 55] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [14, 49, 59] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [14, 49, 61] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [14, 49, 62] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [14, 50, 55] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [14, 50, 59] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [14, 50, 61] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [14, 50, 62] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [14, 55, 59] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [14, 59, 61] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [14, 59, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [22, 25, 28] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [22, 25, 37] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [22, 25, 38] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [22, 25, 42] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [22, 25, 49] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [22, 25, 50] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [22, 25, 55] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [22, 25, 59] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [22, 25, 62] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [22, 28, 37] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [22, 28, 38] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [22, 28, 42] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [22, 28, 44] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [22, 28, 49] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [22, 28, 50] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [22, 28, 55] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [22, 28, 59] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [22, 28, 62] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [22, 37, 38] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [22, 37, 42] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [22, 37, 55] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [22, 37, 59] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [22, 37, 62] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [22, 38, 42] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [22, 38, 44] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [22, 38, 50] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [22, 38, 55] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [22, 38, 62] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [22, 42, 44] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [22, 42, 59] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [22, 42, 61] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [22, 42, 62] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [22, 44, 55] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [22, 44, 59] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [22, 44, 61] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [22, 44, 62] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [22, 49, 55] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [22, 49, 61] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [22, 49, 62] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [22, 50, 55] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [22, 50, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [22, 50, 61] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [22, 59, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [25, 28, 38] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [25, 28, 42] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [25, 28, 49] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [25, 28, 50] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [25, 37, 38] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [25, 37, 49] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [25, 37, 50] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [25, 38, 42] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [25, 38, 44] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [25, 38, 49] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [25, 38, 50] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [25, 38, 55] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [25, 38, 59] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 38, 61] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [25, 38, 62] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [25, 42, 49] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 61] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [25, 44, 49] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 61] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [25, 49, 50] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [25, 49, 55] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 61] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [25, 50, 55] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 61] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [25, 59, 61] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [28, 37, 38] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [28, 37, 42] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [28, 37, 49] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [28, 37, 50] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [28, 38, 42] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [28, 38, 44] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [28, 38, 50] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 38, 55] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [28, 38, 59] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 38, 61] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [28, 38, 62] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [28, 42, 50] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [28, 42, 55] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 61] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [28, 44, 50] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 61] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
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
  have Z5584 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 61, 62] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [37, 38, 42] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [37, 38, 49] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [37, 38, 50] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [37, 38, 59] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [37, 38, 62] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [37, 42, 44] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [37, 42, 49] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [37, 42, 50] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [37, 42, 61] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [37, 44, 49] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [37, 44, 61] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [37, 49, 55] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [37, 49, 61] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [37, 49, 62] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [37, 50, 55] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [37, 50, 61] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [37, 50, 62] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [38, 42, 50] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [38, 42, 55] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [38, 42, 59] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [38, 42, 62] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [38, 44, 50] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [38, 44, 55] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [38, 44, 59] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [38, 44, 61] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [38, 44, 62] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [38, 49, 55] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [38, 49, 59] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [38, 50, 55] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [38, 50, 61] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [38, 50, 62] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [38, 55, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [38, 59, 61] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [38, 59, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 61] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [42, 49, 55] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 61] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [42, 49, 62] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [42, 50, 55] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 61] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [42, 50, 62] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 59, 61] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [44, 49, 50] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [44, 49, 55] [] 0 0 (by decide))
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
  have Z5867 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 61, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [5, 6] [48] 1 0 (by decide))
  have Z5958 := (m.poolC false [5, 9] [48] 1 0 (by decide))
  have Z5962 := (m.poolC false [5, 10] [48] 1 0 (by decide))
  have Z5970 := (m.poolC false [5, 15] [48] 1 0 (by decide))
  have Z5974 := (m.poolC false [5, 17] [48] 1 0 (by decide))
  have Z5978 := (m.poolC false [5, 18] [48] 1 0 (by decide))
  have Z5982 := (m.poolC false [5, 23] [48] 1 0 (by decide))
  have Z5986 := (m.poolC false [5, 27] [48] 1 0 (by decide))
  have Z5994 := (m.poolC false [5, 30] [48] 1 0 (by decide))
  have Z6002 := (m.poolC false [5, 34] [48] 1 0 (by decide))
  have Z6006 := (m.poolC false [5, 39] [48] 1 0 (by decide))
  have Z6018 := (m.poolC false [5, 46] [48] 1 0 (by decide))
  have Z6022 := (m.poolC false [5, 51] [48] 1 0 (by decide))
  have Z6026 := (m.poolC false [5, 63] [48] 1 0 (by decide))
  have Z6030 := (m.poolC false [6, 9] [48] 1 0 (by decide))
  have Z6034 := (m.poolC false [6, 10] [48] 1 0 (by decide))
  have Z6038 := (m.poolC false [6, 12] [48] 1 0 (by decide))
  have Z6046 := (m.poolC false [6, 17] [48] 1 0 (by decide))
  have Z6050 := (m.poolC false [6, 18] [48] 1 0 (by decide))
  have Z6054 := (m.poolC false [6, 23] [48] 1 0 (by decide))
  have Z6058 := (m.poolC false [6, 27] [48] 1 0 (by decide))
  have Z6062 := (m.poolC false [6, 29] [48] 1 0 (by decide))
  have Z6065 := (m.poolC false [6, 30] [48] 0 0 (by decide))
  have Z6074 := (m.poolC false [6, 34] [48] 1 0 (by decide))
  have Z6077 := (m.poolC false [6, 39] [48] 0 0 (by decide))
  have Z6078 := (m.poolC false [6, 39] [48] 1 0 (by decide))
  have Z6089 := (m.poolC false [6, 46] [48] 0 0 (by decide))
  have Z6094 := (m.poolC false [6, 51] [48] 1 0 (by decide))
  have Z6098 := (m.poolC false [6, 63] [48] 1 0 (by decide))
  have Z6100 := (m.poolC false [6, 63] [60] 0 1 (by decide))
  have Z6102 := (m.poolC false [9, 10] [48] 1 0 (by decide))
  have Z6106 := (m.poolC false [9, 12] [48] 1 0 (by decide))
  have Z6110 := (m.poolC false [9, 15] [48] 1 0 (by decide))
  have Z6114 := (m.poolC false [9, 17] [48] 1 0 (by decide))
  have Z6118 := (m.poolC false [9, 18] [48] 1 0 (by decide))
  have Z6122 := (m.poolC false [9, 23] [48] 1 0 (by decide))
  have Z6126 := (m.poolC false [9, 27] [48] 1 0 (by decide))
  have Z6130 := (m.poolC false [9, 29] [48] 1 0 (by decide))
  have Z6134 := (m.poolC false [9, 30] [48] 1 0 (by decide))
  have Z6142 := (m.poolC false [9, 34] [48] 1 0 (by decide))
  have Z6145 := (m.poolC false [9, 39] [48] 0 0 (by decide))
  have Z6146 := (m.poolC false [9, 39] [48] 1 0 (by decide))
  have Z6154 := (m.poolC false [9, 45] [48] 1 0 (by decide))
  have Z6158 := (m.poolC false [9, 46] [48] 1 0 (by decide))
  have Z6162 := (m.poolC false [9, 51] [48] 1 0 (by decide))
  have Z6166 := (m.poolC false [9, 63] [48] 1 0 (by decide))
  have Z6170 := (m.poolC false [10, 12] [48] 1 0 (by decide))
  have Z6174 := (m.poolC false [10, 15] [48] 1 0 (by decide))
  have Z6178 := (m.poolC false [10, 17] [48] 1 0 (by decide))
  have Z6182 := (m.poolC false [10, 18] [48] 1 0 (by decide))
  have Z6194 := (m.poolC false [10, 29] [48] 1 0 (by decide))
  have Z6206 := (m.poolC false [10, 34] [48] 1 0 (by decide))
  have Z6210 := (m.poolC false [10, 39] [48] 1 0 (by decide))
  have Z6226 := (m.poolC false [10, 51] [48] 1 0 (by decide))
  have Z6238 := (m.poolC false [12, 17] [48] 1 0 (by decide))
  have Z6242 := (m.poolC false [12, 18] [48] 1 0 (by decide))
  have Z6250 := (m.poolC false [12, 27] [48] 1 0 (by decide))
  have Z6266 := (m.poolC false [12, 34] [48] 1 0 (by decide))
  have Z6270 := (m.poolC false [12, 39] [48] 1 0 (by decide))
  have Z6286 := (m.poolC false [12, 51] [48] 1 0 (by decide))
  have Z6298 := (m.poolC false [15, 18] [48] 1 0 (by decide))
  have Z6302 := (m.poolC false [15, 23] [48] 1 0 (by decide))
  have Z6306 := (m.poolC false [15, 27] [48] 1 0 (by decide))
  have Z6310 := (m.poolC false [15, 29] [48] 1 0 (by decide))
  have Z6314 := (m.poolC false [15, 30] [48] 1 0 (by decide))
  have Z6322 := (m.poolC false [15, 34] [48] 1 0 (by decide))
  have Z6326 := (m.poolC false [15, 39] [48] 1 0 (by decide))
  have Z6336 := (m.poolC false [15, 45] [60] 0 1 (by decide))
  have Z6338 := (m.poolC false [15, 46] [48] 1 0 (by decide))
  have Z6340 := (m.poolC false [15, 46] [60] 0 1 (by decide))
  have Z6342 := (m.poolC false [15, 51] [48] 1 0 (by decide))
  have Z6346 := (m.poolC false [15, 63] [48] 1 0 (by decide))
  have Z6350 := (m.poolC false [17, 18] [48] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 29] [48] 1 0 (by decide))
  have Z6377 := (m.poolC false [17, 39] [48] 0 0 (by decide))
  have Z6378 := (m.poolC false [17, 39] [48] 1 0 (by decide))
  have Z6379 := (m.poolC false [17, 39] [60] 0 0 (by decide))
  have Z6390 := (m.poolC false [17, 46] [48] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 51] [48] 1 0 (by decide))
  have Z6398 := (m.poolC false [17, 63] [48] 1 0 (by decide))
  have Z6402 := (m.poolC false [18, 23] [48] 1 0 (by decide))
  have Z6410 := (m.poolC false [18, 29] [48] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 34] [48] 1 0 (by decide))
  have Z6425 := (m.poolC false [18, 39] [48] 0 0 (by decide))
  have Z6426 := (m.poolC false [18, 39] [48] 1 0 (by decide))
  have Z6442 := (m.poolC false [18, 51] [48] 1 0 (by decide))
  have Z6446 := (m.poolC false [18, 63] [48] 1 0 (by decide))
  have Z6454 := (m.poolC false [23, 29] [48] 1 0 (by decide))
  have Z6469 := (m.poolC false [23, 39] [48] 0 0 (by decide))
  have Z6470 := (m.poolC false [23, 39] [48] 1 0 (by decide))
  have Z6486 := (m.poolC false [23, 51] [48] 1 0 (by decide))
  have Z6490 := (m.poolC false [23, 63] [48] 1 0 (by decide))
  have Z6492 := (m.poolC false [23, 63] [60] 0 1 (by decide))
  have Z6494 := (m.poolC false [27, 29] [48] 1 0 (by decide))
  have Z6506 := (m.poolC false [27, 34] [48] 1 0 (by decide))
  have Z6509 := (m.poolC false [27, 39] [48] 0 0 (by decide))
  have Z6510 := (m.poolC false [27, 39] [48] 1 0 (by decide))
  have Z6526 := (m.poolC false [27, 51] [48] 1 0 (by decide))
  have Z6530 := (m.poolC false [27, 63] [48] 1 0 (by decide))
  have Z6534 := (m.poolC false [29, 30] [48] 1 0 (by decide))
  have Z6546 := (m.poolC false [29, 39] [48] 1 0 (by decide))
  have Z6558 := (m.poolC false [29, 46] [48] 1 0 (by decide))
  have Z6562 := (m.poolC false [29, 51] [48] 1 0 (by decide))
  have Z6566 := (m.poolC false [29, 63] [48] 1 0 (by decide))
  have Z6568 := (m.poolC false [29, 63] [60] 0 1 (by decide))
  have Z6577 := (m.poolC false [30, 39] [48] 0 0 (by decide))
  have Z6606 := (m.poolC false [33, 39] [48] 1 0 (by decide))
  have Z6618 := (m.poolC false [33, 46] [48] 1 0 (by decide))
  have Z6622 := (m.poolC false [33, 51] [48] 1 0 (by decide))
  have Z6626 := (m.poolC false [33, 63] [48] 1 0 (by decide))
  have Z6630 := (m.poolC false [34, 39] [48] 1 0 (by decide))
  have Z6642 := (m.poolC false [34, 46] [48] 1 0 (by decide))
  have Z6646 := (m.poolC false [34, 51] [48] 1 0 (by decide))
  have Z6650 := (m.poolC false [34, 63] [48] 1 0 (by decide))
  have Z6662 := (m.poolC false [39, 46] [48] 1 0 (by decide))
  have Z6666 := (m.poolC false [39, 51] [48] 1 0 (by decide))
  have Z6670 := (m.poolC false [39, 63] [48] 1 0 (by decide))
  have Z6690 := (m.poolC false [45, 46] [48] 1 0 (by decide))
  have Z6698 := (m.poolC false [45, 63] [48] 1 0 (by decide))
  have Z6702 := (m.poolC false [46, 51] [48] 1 0 (by decide))
  have Z6705 := (m.poolC false [46, 63] [48] 0 0 (by decide))
  have Z6706 := (m.poolC false [46, 63] [48] 1 0 (by decide))
  have Z6708 := (m.poolC false [46, 63] [60] 0 1 (by decide))
  have Z6710 := (m.poolC false [51, 63] [48] 1 0 (by decide))
  have Z6712 := (m.poolC false [51, 63] [60] 0 1 (by decide))
  have Z6714 := (m.poolC false [5, 6, 10] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [5, 6, 12] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [5, 6, 46] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [5, 6, 63] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [5, 9, 30] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [5, 10, 12] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [5, 10, 15] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [5, 10, 23] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [5, 10, 27] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [5, 10, 46] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [5, 10, 51] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [5, 10, 63] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [5, 12, 23] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [5, 15, 29] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [5, 15, 45] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [5, 15, 46] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [5, 18, 39] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [5, 23, 46] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [5, 27, 46] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [5, 27, 63] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [5, 29, 63] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [5, 30, 45] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [5, 30, 63] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [5, 34, 46] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [5, 34, 63] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [5, 39, 46] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [5, 45, 63] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [5, 46, 51] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [5, 46, 63] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [6, 9, 15] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [6, 9, 23] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [6, 9, 39] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [6, 9, 46] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [6, 9, 51] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [6, 9, 63] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [6, 10, 12] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [6, 10, 15] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [6, 10, 17] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [6, 10, 18] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [6, 10, 23] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [6, 10, 27] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [6, 10, 30] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [6, 10, 33] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [6, 10, 34] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [6, 10, 39] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [6, 10, 45] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [6, 10, 46] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [6, 10, 51] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [6, 10, 63] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [6, 12, 15] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [6, 12, 23] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [6, 12, 30] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [6, 12, 33] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [6, 12, 34] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [6, 12, 45] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [6, 12, 46] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [6, 12, 51] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [6, 12, 63] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [6, 15, 18] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [6, 15, 27] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [6, 15, 29] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [6, 15, 30] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [6, 15, 33] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [6, 15, 34] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [6, 15, 45] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [6, 15, 46] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [6, 15, 51] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [6, 17, 23] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [6, 17, 27] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [6, 18, 34] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [6, 18, 39] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [6, 18, 45] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [6, 18, 46] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [6, 18, 63] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [6, 23, 27] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [6, 23, 29] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [6, 23, 30] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [6, 23, 33] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [6, 23, 34] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [6, 23, 45] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [6, 23, 46] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [6, 23, 51] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [6, 27, 29] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [6, 27, 34] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [6, 27, 39] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [6, 27, 45] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [6, 27, 46] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [6, 27, 51] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [6, 27, 63] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [6, 29, 39] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [6, 29, 45] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [6, 29, 46] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [6, 29, 51] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [6, 29, 63] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [6, 30, 34] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [6, 30, 39] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [6, 30, 45] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [6, 30, 46] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [6, 30, 51] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [6, 30, 63] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [6, 33, 39] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [6, 33, 46] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [6, 33, 63] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [6, 34, 45] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [6, 34, 46] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [6, 34, 63] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [6, 39, 46] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [6, 39, 51] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [6, 45, 46] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [6, 45, 63] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [6, 46, 51] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [6, 46, 63] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [6, 51, 63] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [9, 10, 17] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 10, 18] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [9, 10, 23] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 10, 30] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 10, 46] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 12, 23] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 12, 39] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 29] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 45] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 15, 46] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [9, 18, 39] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [9, 23, 30] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [9, 23, 46] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [9, 27, 46] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 27, 63] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 29, 46] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 29, 63] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [9, 30, 33] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [9, 30, 39] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 30, 45] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [9, 30, 46] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 30, 63] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 34, 46] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [9, 34, 63] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [9, 39, 46] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 45, 63] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 46, 51] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 46, 63] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 51, 63] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [10, 12, 15] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [10, 12, 17] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [10, 12, 23] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [10, 12, 27] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [10, 12, 33] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [10, 12, 34] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [10, 12, 45] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [10, 12, 46] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [10, 12, 51] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [10, 12, 63] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [10, 15, 17] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [10, 15, 18] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 29] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [10, 15, 30] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [10, 15, 33] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 45] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [10, 15, 46] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [10, 15, 63] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [10, 17, 29] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [10, 17, 39] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [10, 17, 45] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [10, 18, 23] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [10, 18, 46] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [10, 18, 63] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [10, 23, 29] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [10, 23, 30] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [10, 23, 33] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [10, 23, 45] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [10, 23, 46] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [10, 23, 51] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [10, 23, 63] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [10, 27, 29] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [10, 27, 33] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 27, 45] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [10, 27, 63] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [10, 29, 39] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 29, 45] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 29, 46] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 29, 63] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 45] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [10, 30, 51] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [10, 30, 63] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 45] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [10, 34, 63] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [10, 39, 45] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [10, 39, 46] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [10, 39, 63] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 45, 46] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [10, 45, 51] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [10, 45, 63] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [10, 46, 51] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [10, 46, 63] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [10, 51, 63] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 23] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [12, 15, 33] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 45] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [12, 15, 46] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [12, 15, 63] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [12, 17, 39] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [12, 18, 39] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [12, 23, 27] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 23, 29] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [12, 23, 30] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [12, 23, 33] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 23, 39] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [12, 23, 46] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [12, 23, 51] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [12, 23, 63] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [12, 27, 29] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [12, 27, 30] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [12, 27, 33] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [12, 27, 39] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [12, 27, 46] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [12, 27, 51] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [12, 27, 63] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [12, 29, 63] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [12, 30, 45] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 30, 46] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [12, 30, 51] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [12, 30, 63] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [12, 33, 39] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [12, 33, 51] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [12, 34, 63] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [12, 39, 46] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [12, 39, 51] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [12, 39, 63] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [12, 45, 46] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [12, 45, 63] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [12, 46, 51] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [12, 46, 63] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [12, 51, 63] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 29] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [15, 17, 33] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [15, 17, 34] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 45] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [15, 17, 46] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [15, 23, 30] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [15, 23, 45] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [15, 23, 46] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [15, 23, 63] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 27, 29] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 27, 45] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 27, 63] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 29, 33] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 29, 39] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 29, 45] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 29, 46] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 29, 51] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 29, 63] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 45] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 30, 46] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 30, 51] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [15, 30, 63] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 33, 45] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [15, 33, 46] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 34, 45] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [15, 34, 46] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [15, 34, 63] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 39, 45] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 39, 46] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 45, 46] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 45, 51] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 45, 63] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 46, 51] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [15, 46, 63] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 51, 63] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 27, 45] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 29, 45] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 29, 63] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 30, 39] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 30, 45] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 33, 63] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [17, 34, 46] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 34, 63] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [17, 39, 46] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 45, 51] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [17, 46, 63] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [18, 23, 45] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [18, 23, 46] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 29, 63] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 30, 45] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 30, 63] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 34, 46] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 34, 63] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [18, 39, 46] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 39, 63] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 45, 63] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 46, 63] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [23, 27, 45] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [23, 27, 46] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 29, 39] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 29, 45] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [23, 29, 46] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 29, 63] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [23, 30, 34] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 30, 39] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 30, 45] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 30, 46] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 30, 63] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 33, 45] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [23, 33, 46] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [23, 34, 46] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 34, 63] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 39, 45] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 39, 46] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [23, 45, 51] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 45, 63] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [23, 46, 51] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 46, 63] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [27, 29, 30] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [27, 29, 39] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [27, 29, 45] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [27, 29, 46] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [27, 29, 63] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [27, 30, 45] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [27, 30, 46] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [27, 30, 63] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [27, 33, 46] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [27, 33, 63] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [27, 34, 63] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [27, 39, 45] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [27, 39, 46] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [27, 45, 51] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [27, 45, 63] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [27, 46, 51] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [27, 46, 63] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [27, 51, 63] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [29, 30, 39] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [29, 30, 45] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [29, 30, 46] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [29, 30, 63] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [29, 33, 39] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [29, 33, 46] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [29, 33, 63] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [29, 34, 46] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [29, 34, 63] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [29, 39, 46] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [29, 39, 63] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [29, 45, 46] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [29, 45, 63] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [29, 46, 51] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [29, 46, 63] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [29, 51, 63] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [30, 33, 63] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [30, 34, 45] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [30, 34, 46] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [30, 34, 63] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [30, 39, 45] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [30, 39, 46] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [30, 39, 51] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [30, 39, 63] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [30, 45, 46] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [30, 45, 51] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [30, 45, 63] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [30, 46, 51] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [30, 46, 63] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [30, 51, 63] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [33, 34, 46] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [33, 34, 63] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [33, 45, 63] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [33, 46, 63] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 45, 46] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [34, 45, 63] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [34, 46, 51] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [34, 46, 63] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [34, 51, 63] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [39, 45, 46] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [39, 45, 51] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [39, 45, 63] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [39, 46, 51] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [39, 46, 63] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [45, 46, 63] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [45, 51, 63] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [46, 51, 63] [] 0 0 (by decide))
  intro h30 h32 h47 h64 h78 h86 h91 h96 h103 h106 h108 h110 h112
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u47 := negOk (f:=f) (i:=47) (fun eq => h47 ((cell (p:=z) (x:=46) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u86 := posOk (f:=f) (i:=86) ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mpr h86)
  have u91 := posOk (f:=f) (i:=91) ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mpr h91)
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u110 := negOk (f:=f) (i:=110) (fun eq => h110 ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := posOk (f:=f) (i:=112) ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mpr h112)
  have u1 := Z1
  have u65 := Z2
  have u4 := Z141
  have u68 := Z142
  have u14 := (R u78 Z652 78)
  have u22 := (R u86 Z1076 86)
  have u27 := (R u91 Z1341 91)
  have u42 := (R u106 Z2136 106)
  have u44 := (R u108 Z2242 108)
  have u107 := (R u112 (R u108 (R u106 Z2269 106) 108) 112)
  have u100 := (R u112 (R u108 (R u106 Z2279 106) 108) 112)
  have u124 := (R u112 (R u108 (R u106 Z2280 106) 108) 112)
  have u76 := (R u112 (R u108 (R u106 Z2281 106) 108) 112)
  have u48 := (R u112 Z2454 112)
  have u53 := Z2719
  have u117 := Z2720
  have u57 := Z2912
  have u121 := Z2913
  have good : Claims4 f s32680 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z3958,(R (R Z7450 u30 30) u47 47),(R u1 Z4 1)⟩,⟨(R u91 Z954 91),Z5030,(R u91 Z954 91),(R u91 Z954 91)⟩,⟨(R u4 Z1834 4),Z5856,(R u4 Z1834 4),(R u4 Z1834 4)⟩,⟨(R u57 Z2922 57),(R Z6958 u64 64),(R u57 Z2922 57),(R u57 Z2922 57)⟩⟩,⟨⟨(R u65 Z202 65),Z4294,(R Z7615 u47 47),(R u65 Z202 65)⟩,⟨Z1131,Z5301,Z1131,Z1131⟩,⟨(R u121 Z2128 121),Z6174,(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨(R Z3209 u110 110),(R Z7078 u110 110),(R Z3209 u110 110),(R Z3209 u110 110)⟩⟩,⟨⟨Z436,(R Z4538 u103 103),(R (R Z7731 u47 47) u64 64),Z436⟩,⟨Z1322,(R Z5523 u107 107),Z1322,Z1322⟩,⟨Z2605,(R Z6642 u47 47),Z2605,Z2605⟩,⟨Z3443,Z7195,Z3443,Z3443⟩⟩,⟨⟨Z713,(R Z4721 u124 124),Z713,Z713⟩,⟨Z1553,Z5698,Z1553,Z1553⟩,⟨(R u117 Z2751 117),(R Z6836 u47 47),(R u117 Z2751 117),(R u117 Z2751 117)⟩,⟨Z3722,Z7326,Z3722,Z3722⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),Z4104,Z7472,(R u65 Z25 65)⟩,⟨(R u68 Z999 68),Z5052,(R u68 Z999 68),(R u68 Z999 68)⟩,⟨Z1935,(R Z5872 u124 124),Z1935,Z1935⟩,⟨(R u121 Z2944 121),(R Z6982 u30 30),(R u121 Z2944 121),(R u121 Z2944 121)⟩⟩,⟨⟨Z290,(R Z4380 u103 103),(R (R Z7648 u30 30) u110 110),Z290⟩,⟨Z1163,Z5335,Z1163,Z1163⟩,⟨(R Z2318 u47 47),(R Z6310 u30 30),(R Z2318 u47 47),(R Z2318 u47 47)⟩,⟨Z3260,(R Z7115 u47 47),Z3260,Z3260⟩⟩,⟨⟨(R (R Z541 u76 76) u107 107),(R (R Z4610 u107 107) u124 124),(R (R (R Z7767 u30 30) u47 47) u64 64),(R (R Z541 u76 76) u107 107)⟩,⟨(R u91 Z1375 91),(R Z5554 u107 107),(R u91 Z1375 91),(R u91 Z1375 91)⟩,⟨Z2665,Z6716,Z2665,Z2665⟩,⟨Z3501,Z7227,Z3501,Z3501⟩⟩,⟨⟨Z746,Z4929,Z746,Z746⟩,⟨(R u91 Z1596 91),(R Z5728 u103 103),(R u91 Z1596 91),(R u91 Z1596 91)⟩,⟨(R u117 Z2787 117),(R Z6881 u47 47),(R u117 Z2787 117),(R u117 Z2787 117)⟩,⟨Z3780,(R (R Z7361 u30 30) u64 64),Z3780,Z3780⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z63 65) 68),(R Z4212 u103 103),Z7510,(R u68 (R u65 Z63 65) 68)⟩,⟨(R u53 Z1043 53),(R Z5224 u103 103),(R u53 Z1043 53),(R u53 Z1043 53)⟩,⟨Z1981,Z6034,Z1981,Z1981⟩,⟨(R u57 Z3000 57),Z7007,(R u57 Z3000 57),(R u57 Z3000 57)⟩⟩,⟨⟨(R u4 Z335 4),Z4420,(R Z7674 u110 110),(R u4 Z335 4)⟩,⟨(R u32 Z1200 32),(R Z5367 u103 103),(R u32 Z1200 32),(R u32 Z1200 32)⟩,⟨Z2443,(R Z6398 u64 64),Z2443,Z2443⟩,⟨Z3337,(R Z7141 u110 110),Z3337,Z3337⟩⟩,⟨⟨(R u78 Z627 78),Z4644,Z7797,(R u78 Z627 78)⟩,⟨(R u32 Z1406 32),(R Z5578 u124 124),(R u32 Z1406 32),(R u32 Z1406 32)⟩,⟨Z2699,Z6758,Z2699,Z2699⟩,⟨Z3591,(R Z7251 u30 30),Z3591,Z3591⟩⟩,⟨⟨(R u112 (R u78 Z799 78) 112),Z4967,(R u112 (R u78 Z799 78) 112),(R u112 (R u78 Z799 78) 112)⟩,⟨(R u1 Z1666 1),(R (R Z5793 u107 107) u124 124),(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨(R u117 Z2836 117),Z6909,(R u117 Z2836 117),(R u117 Z2836 117)⟩,⟨Z3832,Z7399,Z3832,Z3832⟩⟩⟩,⟨⟨⟨(R u4 Z153 4),Z4250,Z7555,(R u4 Z153 4)⟩,⟨(R u86 Z1114 86),(R Z5260 u103 103),(R u86 Z1114 86),(R u86 Z1114 86)⟩,⟨(R Z2055 u48 48),Z6106,(R Z2055 u48 48),(R Z2055 u48 48)⟩,⟨(R u57 (R u53 Z3122 53) 57),Z7038,(R u57 (R u53 Z3122 53) 57),(R u57 (R u53 Z3122 53) 57)⟩⟩,⟨⟨(R u68 Z373 68),(R Z4502 u124 124),(R Z7701 u110 110),(R u68 Z373 68)⟩,⟨(R u121 Z1268 121),Z5403,(R u121 Z1268 121),(R u121 Z1268 121)⟩,⟨(R u57 (R u53 Z2524 53) 57),Z6509,(R u57 (R u53 Z2524 53) 57),(R u57 (R u53 Z2524 53) 57)⟩,⟨Z3384,Z7176,Z3384,Z3384⟩⟩,⟨⟨(R u78 Z686 78),Z4696,(R (R Z7831 u47 47) u64 64),(R u78 Z686 78)⟩,⟨Z1476,(R Z5672 u107 107),Z1476,Z1476⟩,⟨(R u53 Z2732 53),(R Z6796 u30 30),(R u53 Z2732 53),(R u53 Z2732 53)⟩,⟨Z3651,(R Z7282 u64 64),Z3651,Z3651⟩⟩,⟨⟨(R u86 Z891 86),(R Z4999 u124 124),(R u86 Z891 86),(R u86 Z891 86)⟩,⟨Z1765,(R Z5816 u107 107),Z1765,Z1765⟩,⟨Z2901,Z6933,Z2901,Z2901⟩,⟨Z3875,Z7428,Z3875,Z3875⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z4060,(R Z7457 u110 110),(R u1 Z11 1)⟩,⟨Z966,Z5034,Z966,Z966⟩,⟨(R u53 Z1879 53),(R Z5860 u124 124),(R u53 Z1879 53),(R u53 Z1879 53)⟩,⟨(R u57 Z2929 57),(R Z6968 u47 47),(R u57 Z2929 57),(R u57 Z2929 57)⟩⟩,⟨⟨(R u65 Z214 65),(R Z4301 u124 124),(R Z7622 u64 64),(R u65 Z214 65)⟩,⟨Z1137,Z5305,Z1137,Z1137⟩,⟨(R u108 (R u106 Z2176 106) 108),Z6206,(R u108 (R u106 Z2176 106) 108),(R u108 (R u106 Z2176 106) 108)⟩,⟨(R (R Z3234 u47 47) u64 64),Z7083,(R (R Z3234 u47 47) u64 64),(R (R Z3234 u47 47) u64 64)⟩⟩,⟨⟨(R (R Z465 u14 14) u42 42),(R (R Z4544 u103 103) u124 124),(R (R Z7738 u30 30) u47 47),(R (R Z465 u14 14) u42 42)⟩,⟨Z1329,Z5528,Z1329,Z1329⟩,⟨Z2610,Z6666,Z2610,Z2610⟩,⟨Z3469,Z7200,Z3469,Z3469⟩⟩,⟨⟨Z722,(R Z4726 u124 124),Z722,Z722⟩,⟨(R u32 Z1561 32),(R Z5702 u124 124),(R u32 Z1561 32),(R u32 Z1561 32)⟩,⟨(R u53 Z2755 53),(R (R Z6847 u30 30) u64 64),(R u53 Z2755 53),(R u53 Z2755 53)⟩,⟨Z3738,Z7335,Z3738,Z3738⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z4114,Z7477,(R u65 Z29 65)⟩,⟨(R u68 Z1008 68),Z5056,(R u68 Z1008 68),(R u68 Z1008 68)⟩,⟨Z1942,Z5970,Z1942,Z1942⟩,⟨(R u57 Z2948 57),(R Z6989 u47 47),(R u57 Z2948 57),(R u57 Z2948 57)⟩⟩,⟨⟨Z302,Z4400,Z7654,Z302⟩,⟨Z1172,Z5339,Z1172,Z1172⟩,⟨Z2334,(R Z6336 u110 110),Z2334,Z2334⟩,⟨(R u112 Z3298 112),Z7119,(R u112 Z3298 112),(R u112 Z3298 112)⟩⟩,⟨⟨(R u4 Z557 4),(R Z4618 u107 107),(R Z7779 u47 47),(R u4 Z557 4)⟩,⟨(R u91 Z1381 91),(R Z5558 u107 107),(R u91 Z1381 91),(R u91 Z1381 91)⟩,⟨Z2671,(R Z6730 u64 64),Z2671,Z2671⟩,⟨Z3538,Z7232,Z3538,Z3538⟩⟩,⟨⟨Z750,(R Z4934 u124 124),Z750,Z750⟩,⟨(R Z1603 u96 96),(R Z5739 u103 103),(R Z1603 u96 96),(R Z1603 u96 96)⟩,⟨(R u53 Z2807 53),Z6889,(R u53 Z2807 53),(R u53 Z2807 53)⟩,⟨Z3789,(R Z7369 u64 64),Z3789,Z3789⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z89 1) 4),Z4230,(R Z7521 u64 64),(R u4 (R u1 Z89 1) 4)⟩,⟨(R u117 (R u86 Z1059 86) 117),Z5230,(R u117 (R u86 Z1059 86) 117),(R u117 (R u86 Z1059 86) 117)⟩,⟨(R Z2001 u47 47),Z6054,(R Z2001 u47 47),(R Z2001 u47 47)⟩,⟨(R u57 Z3011 57),(R Z7015 u64 64),(R u57 Z3011 57),(R u57 Z3011 57)⟩⟩,⟨⟨(R u4 Z345 4),(R Z4478 u107 107),(R Z7683 u110 110),(R u4 Z345 4)⟩,⟨(R u86 Z1211 86),(R Z5371 u103 103),(R u86 Z1211 86),(R u86 Z1211 86)⟩,⟨(R u112 (R u108 Z2487 108) 112),Z6425,(R u112 (R u108 Z2487 108) 112),(R u112 (R u108 Z2487 108) 112)⟩,⟨Z3352,Z7150,Z3352,Z3352⟩⟩,⟨⟨(R u78 Z632 78),Z4676,(R Z7805 u47 47),(R u78 Z632 78)⟩,⟨(R Z1418 u27 27),Z5582,(R Z1418 u27 27),(R Z1418 u27 27)⟩,⟨(R (R Z2716 u100 100) u124 124),Z6767,(R (R Z2716 u100 100) u124 124),(R (R Z2716 u100 100) u124 124)⟩,⟨Z3596,(R Z7261 u110 110),Z3596,Z3596⟩⟩,⟨⟨(R u65 Z840 65),Z4973,(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R u65 Z1700 65),(R (R Z5804 u107 107) u124 124),(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨(R Z2857 u103 103),(R Z6914 u47 47),(R Z2857 u103 103),(R Z2857 u103 103)⟩,⟨Z3839,Z7404,Z3839,Z3839⟩⟩⟩,⟨⟨⟨(R u4 Z158 4),Z4265,(R Z7566 u64 64),(R u4 Z158 4)⟩,⟨(R u86 Z1119 86),(R Z5266 u103 103),(R u86 Z1119 86),(R u86 Z1119 86)⟩,⟨(R u112 Z2076 112),Z6122,(R u112 Z2076 112),(R u112 Z2076 112)⟩,⟨(R u121 (R u117 Z3148 117) 121),Z7042,(R u121 (R u117 Z3148 117) 121),(R u121 (R u117 Z3148 117) 121)⟩⟩,⟨⟨Z387,Z4506,Z7706,Z387⟩,⟨(R u121 (R u91 Z1276 91) 121),Z5407,(R u121 (R u91 Z1276 91) 121),(R u121 (R u91 Z1276 91) 121)⟩,⟨(R u121 (R u117 Z2550 117) 121),(R Z6534 u30 30),(R u121 (R u117 Z2550 117) 121),(R u121 (R u117 Z2550 117) 121)⟩,⟨Z3412,Z7181,Z3412,Z3412⟩⟩,⟨⟨(R u78 Z695 78),Z4704,(R (R Z7839 u64 64) u110 110),(R u78 Z695 78)⟩,⟨Z1497,(R (R Z5677 u107 107) u124 124),Z1497,Z1497⟩,⟨(R u117 Z2738 117),Z6812,(R u117 Z2738 117),(R u117 Z2738 117)⟩,⟨Z3683,(R Z7290 u47 47),Z3683,Z3683⟩⟩,⟨⟨(R u86 Z903 86),(R Z5004 u103 103),(R u86 Z903 86),(R u86 Z903 86)⟩,⟨Z1777,Z5828,Z1777,Z1777⟩,⟨Z2906,Z6937,Z2906,Z2906⟩,⟨Z3879,(R Z7433 u64 64),Z3879,Z3879⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),(R Z4080 u103 103),Z7461,(R u1 Z15 1)⟩,⟨(R u4 Z978 4),(R Z5044 u124 124),(R u4 Z978 4),(R u4 Z978 4)⟩,⟨(R u53 Z1891 53),Z5864,(R u53 Z1891 53),(R u53 Z1891 53)⟩,⟨(R u121 Z2934 121),Z6973,(R u121 Z2934 121),(R u121 Z2934 121)⟩⟩,⟨⟨(R Z250 u14 14),Z4305,Z7635,(R Z250 u14 14)⟩,⟨Z1151,(R Z5310 u124 124),Z1151,Z1151⟩,⟨(R (R u106 Z2187 106) u110 110),Z6242,(R (R u106 Z2187 106) u110 110),(R (R u106 Z2187 106) u110 110)⟩,⟨Z3244,Z7095,Z3244,Z3244⟩⟩,⟨⟨(R u106 (R u78 Z485 78) 106),(R Z4552 u103 103),(R (R Z7747 u30 30) u64 64),(R u106 (R u78 Z485 78) 106)⟩,⟨Z1338,(R (R Z5533 u103 103) u107 107),Z1338,Z1338⟩,⟨Z2634,(R Z6702 u47 47),Z2634,Z2634⟩,⟨Z3475,(R Z7205 u30 30),Z3475,Z3475⟩⟩,⟨⟨Z732,Z4730,Z732,Z732⟩,⟨Z1568,(R Z5706 u124 124),Z1568,Z1568⟩,⟨(R u53 Z2761 53),Z6861,(R u53 Z2761 53),(R u53 Z2761 53)⟩,⟨Z3745,(R Z7342 u64 64),Z3745,Z3745⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z4190,(R (R Z7485 u64 64) u110 110),(R u65 Z33 65)⟩,⟨(R u68 Z1015 68),(R Z5199 u107 107),(R u68 Z1015 68),(R u68 Z1015 68)⟩,⟨Z1954,Z5986,Z1954,Z1954⟩,⟨(R u57 Z2955 57),(R (R Z6997 u30 30) u110 110),(R u57 Z2955 57),(R u57 Z2955 57)⟩⟩,⟨⟨Z310,Z4406,Z7661,Z310⟩,⟨Z1178,Z5357,Z1178,Z1178⟩,⟨(R Z2345 u110 110),(R Z6346 u64 64),(R Z2345 u110 110),(R Z2345 u110 110)⟩,⟨Z3319,Z7126,Z3319,Z3319⟩⟩,⟨⟨Z611,Z4632,Z7785,Z611⟩,⟨(R u91 Z1387 91),Z5564,(R u91 Z1387 91),(R u91 Z1387 91)⟩,⟨Z2675,Z6737,Z2675,Z2675⟩,⟨Z3563,(R Z7237 u64 64),Z3563,Z3563⟩⟩,⟨⟨Z754,Z4940,Z754,Z754⟩,⟨(R u32 Z1623 32),(R Z5746 u103 103),(R u32 Z1623 32),(R u32 Z1623 32)⟩,⟨(R u53 Z2817 53),(R Z6900 u64 64),(R u53 Z2817 53),(R u53 Z2817 53)⟩,⟨Z3806,(R Z7385 u47 47),Z3806,Z3806⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z115 65) 68),Z4238,Z7533,(R u68 (R u65 Z115 65) 68)⟩,⟨(R u117 Z1067 117),Z5234,(R u117 Z1067 117),(R u117 Z1067 117)⟩,⟨Z2033,Z6074,Z2033,Z2033⟩,⟨(R u121 (R u91 Z3040 91) 121),(R Z7024 u47 47),(R u121 (R u91 Z3040 91) 121),(R u121 (R u91 Z3040 91) 121)⟩⟩,⟨⟨(R u4 Z352 4),Z4492,(R Z7687 u64 64),(R u4 Z352 4)⟩,⟨(R u86 Z1221 86),(R (R Z5387 u107 107) u124 124),(R u86 Z1221 86),(R u86 Z1221 86)⟩,⟨(R u112 (R u108 Z2497 108) 112),(R Z6454 u30 30),(R u112 (R u108 Z2497 108) 112),(R u112 (R u108 Z2497 108) 112)⟩,⟨Z3359,(R Z7160 u47 47),Z3359,Z3359⟩⟩,⟨⟨Z641,(R Z4681 u124 124),(R (R Z7816 u47 47) u64 64),Z641⟩,⟨Z1461,Z5586,Z1461,Z1461⟩,⟨(R u53 Z2722 53),(R Z6783 u30 30),(R u53 Z2722 53),(R u53 Z2722 53)⟩,⟨Z3617,Z7272,Z3617,Z3617⟩⟩,⟨⟨(R u65 Z854 65),Z4977,(R u65 Z854 65),(R u65 Z854 65)⟩,⟨Z1735,(R (R Z5808 u107 107) u124 124),Z1735,Z1735⟩,⟨(R Z2880 u64 64),Z6920,(R Z2880 u64 64),(R Z2880 u64 64)⟩,⟨Z3859,Z7409,Z3859,Z3859⟩⟩⟩,⟨⟨⟨(R u68 Z166 68),(R Z4270 u103 103),Z7576,(R u68 Z166 68)⟩,⟨(R u86 Z1123 86),(R (R Z5282 u107 107) u124 124),(R u86 Z1123 86),(R u86 Z1123 86)⟩,⟨(R u57 Z2097 57),Z6142,(R u57 Z2097 57),(R u57 Z2097 57)⟩,⟨(R Z3179 u64 64),Z7056,(R Z3179 u64 64),(R Z3179 u64 64)⟩⟩,⟨⟨(R u1 Z398 1),Z4512,(R Z7717 u64 64),(R u1 Z398 1)⟩,⟨Z1288,Z5411,Z1288,Z1288⟩,⟨Z2576,(R (R Z6566 u30 30) u64 64),Z2576,Z2576⟩,⟨Z3418,(R Z7187 u64 64),Z3418,Z3418⟩⟩,⟨⟨(R (R u78 Z703 78) u110 110),(R Z4710 u124 124),(R (R (R Z7850 u47 47) u64 64) u110 110),(R (R u78 Z703 78) u110 110)⟩,⟨(R u78 Z1532 78),Z5683,(R u78 Z1532 78),(R u78 Z1532 78)⟩,⟨(R u117 Z2742 117),Z6823,(R u117 Z2742 117),(R u117 Z2742 117)⟩,⟨Z3689,Z7296,Z3689,Z3689⟩⟩,⟨⟨(R Z938 u27 27),(R (R Z5009 u103 103) u124 124),(R Z938 u27 27),(R Z938 u27 27)⟩,⟨(R (R Z1814 u100 100) u103 103),(R Z5832 u124 124),(R (R Z1814 u100 100) u103 103),(R (R Z1814 u100 100) u103 103)⟩,⟨Z2910,(R Z6942 u110 110),Z2910,Z2910⟩,⟨Z3883,Z7438,Z3883,Z3883⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z4091,Z7466,(R u65 Z21 65)⟩,⟨(R u4 Z986 4),(R Z5048 u124 124),(R u4 Z986 4),(R u4 Z986 4)⟩,⟨(R u117 Z1914 117),Z5868,(R u117 Z1914 117),(R u117 Z1914 117)⟩,⟨(R u121 Z2938 121),(R Z6978 u110 110),(R u121 Z2938 121),(R u121 Z2938 121)⟩⟩,⟨⟨(R u78 Z263 78),Z4310,Z7641,(R u78 Z263 78)⟩,⟨Z1157,(R Z5329 u103 103),Z1157,Z1157⟩,⟨(R Z2215 u47 47),Z6286,(R Z2215 u47 47),(R Z2215 u47 47)⟩,⟨Z3256,(R Z7108 u30 30),Z3256,Z3256⟩⟩,⟨⟨(R Z514 u27 27),(R Z4604 u107 107),(R (R Z7758 u30 30) u64 64),(R Z514 u27 27)⟩,⟨(R u91 Z1370 91),(R (R Z5539 u103 103) u124 124),(R u91 Z1370 91),(R u91 Z1370 91)⟩,⟨Z2659,(R Z6710 u64 64),Z2659,Z2659⟩,⟨Z3493,Z7215,Z3493,Z3493⟩⟩,⟨⟨Z742,Z4923,Z742,Z742⟩,⟨(R u91 Z1591 91),(R (R (R Z5722 u103 103) u107 107) u124 124),(R u91 Z1591 91),(R u91 Z1591 91)⟩,⟨(R u117 (R u86 Z2783 86) 117),(R Z6871 u47 47),(R u117 (R u86 Z2783 86) 117),(R u117 (R u86 Z2783 86) 117)⟩,⟨Z3763,Z7347,Z3763,Z3763⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z37 1) 4),Z4205,Z7495,(R u4 (R u1 Z37 1) 4)⟩,⟨(R u53 Z1036 53),(R Z5205 u124 124),(R u53 Z1036 53),(R u53 Z1036 53)⟩,⟨(R Z1972 u110 110),(R Z6018 u47 47),(R Z1972 u110 110),(R Z1972 u110 110)⟩,⟨(R u121 (R u106 Z2980 106) 121),Z7002,(R u121 (R u106 Z2980 106) 121),(R u121 (R u106 Z2980 106) 121)⟩⟩,⟨⟨(R Z330 u103 103),(R Z4412 u124 124),(R Z7666 u64 64),(R Z330 u103 103)⟩,⟨Z1182,Z5361,Z1182,Z1182⟩,⟨(R (R (R Z2374 u14 14) u42 42) u48 48),Z6378,(R (R (R Z2374 u14 14) u42 42) u48 48),(R (R (R Z2374 u14 14) u42 42) u48 48)⟩,⟨Z3325,(R Z7135 u30 30),Z3325,Z3325⟩⟩,⟨⟨Z619,Z4636,(R (R Z7793 u64 64) u110 110),Z619⟩,⟨(R u91 Z1391 91),(R Z5574 u124 124),(R u91 Z1391 91),(R u91 Z1391 91)⟩,⟨Z2683,Z6749,Z2683,Z2683⟩,⟨Z3582,(R Z7244 u110 110),Z3582,Z3582⟩⟩,⟨⟨(R u32 Z764 32),Z4948,(R u32 Z764 32),(R u32 Z764 32)⟩,⟨(R (R u32 Z1631 32) u64 64),(R (R Z5750 u103 103) u124 124),(R (R u32 Z1631 32) u64 64),(R (R u32 Z1631 32) u64 64)⟩,⟨(R u53 Z2821 53),Z6904,(R u53 Z2821 53),(R u53 Z2821 53)⟩,⟨Z3828,(R (R Z7394 u64 64) u110 110),Z3828,Z3828⟩⟩⟩,⟨⟨⟨(R u4 Z144 4),Z4245,Z7546,(R u4 Z144 4)⟩,⟨(R u86 Z1107 86),(R Z5255 u124 124),(R u86 Z1107 86),(R u86 Z1107 86)⟩,⟨Z2042,Z6094,Z2042,Z2042⟩,⟨(R (R Z3077 u44 44) u64 64),(R (R Z7033 u64 64) u110 110),(R (R Z3077 u44 44) u64 64),(R (R Z3077 u44 44) u64 64)⟩⟩,⟨⟨(R u68 Z366 68),Z4498,(R (R Z7694 u30 30) u47 47),(R u68 Z366 68)⟩,⟨(R u57 Z1242 57),Z5393,(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨(R u112 (R Z2504 u110 110) 112),(R Z6490 u64 64),(R u112 (R Z2504 u110 110) 112),(R u112 (R Z2504 u110 110) 112)⟩,⟨Z3376,(R (R Z7171 u47 47) u64 64),Z3376,Z3376⟩⟩,⟨⟨(R u78 Z680 78),Z4688,(R Z7822 u64 64),(R u78 Z680 78)⟩,⟨(R Z1471 u30 30),(R Z5659 u103 103),(R Z1471 u30 30),(R Z1471 u30 30)⟩,⟨(R u53 Z2726 53),(R Z6789 u110 110),(R u53 Z2726 53),(R u53 Z2726 53)⟩,⟨Z3635,(R Z7277 u64 64),Z3635,Z3635⟩⟩,⟨⟨(R Z887 u22 22),Z4994,(R Z887 u22 22),(R Z887 u22 22)⟩,⟨Z1744,(R Z5812 u107 107),Z1744,Z1744⟩,⟨(R Z2885 u64 64),(R Z6928 u110 110),(R Z2885 u64 64),(R Z2885 u64 64)⟩,⟨Z3866,Z7423,Z3866,Z3866⟩⟩⟩,⟨⟨⟨(R u1 Z176 1),Z4290,(R (R Z7596 u30 30) u64 64),(R u1 Z176 1)⟩,⟨(R u86 Z1127 86),(R Z5289 u124 124),(R u86 Z1127 86),(R u86 Z1127 86)⟩,⟨(R u121 (R u106 Z2115 106) 121),(R Z6158 u47 47),(R u121 (R u106 Z2115 106) 121),(R u121 (R u106 Z2115 106) 121)⟩,⟨(R Z3183 u30 30),(R Z7072 u30 30),(R Z3183 u30 30),(R Z3183 u30 30)⟩⟩,⟨⟨(R u65 Z427 65),(R Z4530 u103 103),(R Z7722 u64 64),(R u65 Z427 65)⟩,⟨(R Z1311 u30 30),(R Z5415 u124 124),(R Z1311 u30 30),(R Z1311 u30 30)⟩,⟨Z2598,(R Z6618 u47 47),Z2598,Z2598⟩,⟨Z3425,Z7191,Z3425,Z3425⟩⟩,⟨⟨Z707,Z4717,Z707,Z707⟩,⟨(R u86 (R u78 Z1543 78) 86),Z5694,(R u86 (R u78 Z1543 78) 86),(R u86 (R u78 Z1543 78) 86)⟩,⟨(R u117 Z2747 117),(R Z6828 u64 64),(R u117 Z2747 117),(R u117 Z2747 117)⟩,⟨Z3696,(R Z7303 u110 110),Z3696,Z3696⟩⟩,⟨⟨(R u91 Z945 91),(R Z5025 u107 107),(R u91 Z945 91),(R u91 Z945 91)⟩,⟨(R u4 Z1822 4),(R Z5836 u124 124),(R u4 Z1822 4),(R u4 Z1822 4)⟩,⟨(R u57 Z2917 57),Z6947,(R u57 Z2917 57),(R u57 Z2917 57)⟩,⟨Z3910,(R Z7443 u64 64),Z3910,Z3910⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),(R Z3962 u124 124),(R Z7451 u30 30),(R u1 Z8 1)⟩,⟨Z956,Z5031,Z956,Z956⟩,⟨(R u4 Z1837 4),(R Z5857 u124 124),(R u4 Z1837 4),(R u4 Z1837 4)⟩,⟨(R u57 Z2926 57),Z6964,(R u57 Z2926 57),(R u57 Z2926 57)⟩⟩,⟨⟨(R u65 Z206 65),Z4296,(R Z7617 u64 64),(R u65 Z206 65)⟩,⟨Z1132,Z5302,Z1132,Z1132⟩,⟨(R u108 (R u106 Z2164 106) 108),Z6178,(R u108 (R u106 Z2164 106) 108),(R u108 (R u106 Z2164 106) 108)⟩,⟨Z3211,(R Z7079 u47 47),Z3211,Z3211⟩⟩,⟨⟨Z440,(R Z4540 u103 103),(R Z7732 u64 64),Z440⟩,⟨Z1325,Z5524,Z1325,Z1325⟩,⟨Z2607,Z6646,Z2607,Z2607⟩,⟨Z3462,Z7196,Z3462,Z3462⟩⟩,⟨⟨Z716,(R Z4722 u124 124),Z716,Z716⟩,⟨(R u32 Z1555 32),(R Z5699 u124 124),(R u32 Z1555 32),(R u32 Z1555 32)⟩,⟨(R u117 Z2752 117),Z6837,(R u117 Z2752 117),(R u117 Z2752 117)⟩,⟨Z3733,Z7332,Z3733,Z3733⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z4106,(R Z7473 u64 64),(R u65 Z26 65)⟩,⟨(R u68 Z1002 68),Z5053,(R u68 Z1002 68),(R u68 Z1002 68)⟩,⟨Z1937,Z5954,Z1937,Z1937⟩,⟨(R u121 Z2945 121),Z6985,(R u121 Z2945 121),(R u121 Z2945 121)⟩⟩,⟨⟨Z291,(R Z4388 u107 107),(R (R Z7649 u30 30) u47 47),Z291⟩,⟨Z1164,Z5336,Z1164,Z1164⟩,⟨(R Z2319 u47 47),Z6314,(R Z2319 u47 47),(R Z2319 u47 47)⟩,⟨Z3261,Z7116,Z3261,Z3261⟩⟩,⟨⟨(R u4 Z548 4),(R (R Z4612 u107 107) u124 124),(R (R Z7768 u30 30) u64 64),(R u4 Z548 4)⟩,⟨(R u91 Z1377 91),(R Z5555 u107 107),(R u91 Z1377 91),(R u91 Z1377 91)⟩,⟨Z2666,Z6719,Z2666,Z2666⟩,⟨Z3505,(R Z7228 u30 30),Z3505,Z3505⟩⟩,⟨⟨Z747,Z4931,Z747,Z747⟩,⟨(R u91 Z1597 91),(R (R Z5729 u103 103) u124 124),(R u91 Z1597 91),(R u91 Z1597 91)⟩,⟨(R u117 (R u86 Z2788 86) 117),(R (R Z6882 u47 47) u64 64),(R u117 (R u86 Z2788 86) 117),(R u117 (R u86 Z2788 86) 117)⟩,⟨Z3784,(R Z7366 u110 110),Z3784,Z3784⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z64 65) 68),(R Z4218 u107 107),Z7516,(R u68 (R u65 Z64 65) 68)⟩,⟨(R u117 (R u86 Z1053 86) 117),(R Z5226 u107 107),(R u117 (R u86 Z1053 86) 117),(R u117 (R u86 Z1053 86) 117)⟩,⟨Z1984,Z6038,Z1984,Z1984⟩,⟨(R u57 Z3001 57),(R Z7008 u64 64),(R u57 Z3001 57),(R u57 Z3001 57)⟩⟩,⟨⟨(R u4 Z339 4),(R Z4470 u103 103),(R Z7675 u47 47),(R u4 Z339 4)⟩,⟨(R u32 Z1202 32),(R Z5368 u103 103),(R u32 Z1202 32),(R u32 Z1202 32)⟩,⟨(R (R Z2453 u103 103) u107 107),Z6402,(R (R Z2453 u103 103) u107 107),(R (R Z2453 u103 103) u107 107)⟩,⟨Z3339,(R Z7142 u47 47),Z3339,Z3339⟩⟩,⟨⟨(R u78 Z628 78),Z4646,(R Z7800 u47 47),(R u78 Z628 78)⟩,⟨(R u32 Z1407 32),Z5579,(R u32 Z1407 32),(R u32 Z1407 32)⟩,⟨Z2705,(R Z6761 u47 47),Z2705,Z2705⟩,⟨Z3593,(R (R Z7253 u30 30) u110 110),Z3593,Z3593⟩⟩,⟨⟨Z811,(R Z4968 u103 103),Z811,Z811⟩,⟨(R u65 Z1689 65),(R Z5794 u107 107),(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨(R u117 Z2843 117),Z6910,(R u117 Z2843 117),(R u117 Z2843 117)⟩,⟨Z3833,Z7400,Z3833,Z3833⟩⟩⟩,⟨⟨⟨(R u4 Z154 4),Z4252,(R Z7556 u64 64),(R u4 Z154 4)⟩,⟨(R u86 Z1116 86),(R Z5263 u103 103),(R u86 Z1116 86),(R u86 Z1116 86)⟩,⟨(R Z2056 u48 48),Z6110,(R Z2056 u48 48),(R Z2056 u48 48)⟩,⟨(R u57 (R u53 Z3123 53) 57),Z7039,(R u57 (R u53 Z3123 53) 57),(R u57 (R u53 Z3123 53) 57)⟩⟩,⟨⟨(R u68 Z377 68),(R Z4503 u124 124),(R Z7702 u47 47),(R u68 Z377 68)⟩,⟨(R u121 Z1270 121),Z5404,(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨(R u57 (R u53 Z2525 53) 57),Z6510,(R u57 (R u53 Z2525 53) 57),(R u57 (R u53 Z2525 53) 57)⟩,⟨Z3385,Z7177,Z3385,Z3385⟩⟩,⟨⟨(R u78 Z689 78),(R Z4698 u124 124),(R Z7832 u64 64),(R u78 Z689 78)⟩,⟨Z1485,(R Z5674 u107 107),Z1485,Z1485⟩,⟨(R u53 Z2735 53),Z6798,(R u53 Z2735 53),(R u53 Z2735 53)⟩,⟨Z3674,(R (R Z7287 u47 47) u110 110),Z3674,Z3674⟩⟩,⟨⟨(R u86 Z895 86),Z5000,(R u86 Z895 86),(R u86 Z895 86)⟩,⟨Z1770,Z5823,Z1770,Z1770⟩,⟨Z2902,Z6934,Z2902,Z2902⟩,⟨Z3876,(R Z7430 u110 110),Z3876,Z3876⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z4068,(R Z7458 u47 47),(R u1 Z12 1)⟩,⟨Z970,Z5035,Z970,Z970⟩,⟨(R u53 Z1883 53),(R Z5861 u124 124),(R u53 Z1883 53),(R u53 Z1883 53)⟩,⟨(R u121 Z2930 121),(R Z6970 u64 64),(R u121 Z2930 121),(R u121 Z2930 121)⟩⟩,⟨⟨(R u65 Z218 65),(R Z4302 u124 124),(R (R Z7629 u64 64) u110 110),(R u65 Z218 65)⟩,⟨Z1141,(R Z5307 u124 124),Z1141,Z1141⟩,⟨(R u108 (R u106 Z2177 106) 108),Z6210,(R u108 (R u106 Z2177 106) 108),(R u108 (R u106 Z2177 106) 108)⟩,⟨(R (R Z3235 u47 47) u64 64),Z7084,(R (R Z3235 u47 47) u64 64),(R (R Z3235 u47 47) u64 64)⟩⟩,⟨⟨(R (R Z466 u14 14) u42 42),(R Z4546 u103 103),(R (R Z7740 u30 30) u64 64),(R (R Z466 u14 14) u42 42)⟩,⟨Z1335,(R Z5529 u124 124),Z1335,Z1335⟩,⟨Z2611,(R Z6670 u64 64),Z2611,Z2611⟩,⟨Z3470,(R Z7201 u64 64),Z3470,Z3470⟩⟩,⟨⟨(R Z728 u47 47),(R Z4727 u124 124),(R Z728 u47 47),(R Z728 u47 47)⟩,⟨(R u32 Z1562 32),Z5703,(R u32 Z1562 32),(R u32 Z1562 32)⟩,⟨(R u53 Z2756 53),(R Z6852 u110 110),(R u53 Z2756 53),(R u53 Z2756 53)⟩,⟨Z3739,Z7337,Z3739,Z3739⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z4116,(R Z7478 u64 64),(R u65 Z30 65)⟩,⟨(R u68 Z1010 68),Z5194,(R u68 Z1010 68),(R u68 Z1010 68)⟩,⟨Z1947,Z5974,Z1947,Z1947⟩,⟨(R u57 Z2950 57),Z6990,(R u57 Z2950 57),(R u57 Z2950 57)⟩⟩,⟨⟨Z303,Z4401,(R Z7656 u110 110),Z303⟩,⟨Z1175,(R Z5352 u103 103),Z1175,Z1175⟩,⟨Z2336,(R Z6338 u47 47),Z2336,Z2336⟩,⟨(R u112 Z3304 112),Z7120,(R u112 Z3304 112),(R u112 Z3304 112)⟩⟩,⟨⟨(R u4 Z560 4),(R Z4620 u107 107),(R Z7781 u64 64),(R u4 Z560 4)⟩,⟨(R u91 Z1384 91),Z5561,(R u91 Z1384 91),(R u91 Z1384 91)⟩,⟨Z2672,Z6733,Z2672,Z2672⟩,⟨Z3540,(R Z7234 u110 110),Z3540,Z3540⟩⟩,⟨⟨Z751,Z4935,Z751,Z751⟩,⟨(R u32 Z1611 32),(R (R Z5740 u103 103) u124 124),(R u32 Z1611 32),(R u32 Z1611 32)⟩,⟨(R u53 Z2808 53),Z6895,(R u53 Z2808 53),(R u53 Z2808 53)⟩,⟨Z3791,Z7371,Z3791,Z3791⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z90 1) 4),Z4233,(R (R Z7527 u30 30) u110 110),(R u4 (R u1 Z90 1) 4)⟩,⟨(R u117 Z1062 117),Z5231,(R u117 Z1062 117),(R u117 Z1062 117)⟩,⟨(R Z2003 u47 47),Z6058,(R Z2003 u47 47),(R Z2003 u47 47)⟩,⟨(R u57 Z3013 57),(R Z7018 u110 110),(R u57 Z3013 57),(R u57 Z3013 57)⟩⟩,⟨⟨(R u4 Z346 4),(R Z4480 u107 107),(R (R Z7684 u64 64) u110 110),(R u4 Z346 4)⟩,⟨(R u86 Z1212 86),(R Z5372 u103 103),(R u86 Z1212 86),(R u86 Z1212 86)⟩,⟨(R u112 Z2488 112),Z6426,(R u112 Z2488 112),(R u112 Z2488 112)⟩,⟨Z3353,Z7152,Z3353,Z3353⟩⟩,⟨⟨(R u78 Z633 78),Z4677,Z7806,(R u78 Z633 78)⟩,⟨(R u91 Z1422 91),Z5583,(R u91 Z1422 91),(R u91 Z1422 91)⟩,⟨(R (R Z2717 u100 100) u124 124),Z6779,(R (R Z2717 u100 100) u124 124),(R (R Z2717 u100 100) u124 124)⟩,⟨Z3613,(R Z7262 u47 47),Z3613,Z3613⟩⟩,⟨⟨(R u65 Z845 65),Z4974,(R u65 Z845 65),(R u65 Z845 65)⟩,⟨Z1706,(R Z5805 u107 107),Z1706,Z1706⟩,⟨Z2859,Z6915,Z2859,Z2859⟩,⟨Z3841,Z7405,Z3841,Z3841⟩⟩⟩,⟨⟨⟨(R u68 Z160 68),Z4266,Z7567,(R u68 Z160 68)⟩,⟨(R u86 Z1120 86),(R Z5267 u103 103),(R u86 Z1120 86),(R u86 Z1120 86)⟩,⟨(R (R Z2079 u100 100) u103 103),Z6126,(R (R Z2079 u100 100) u103 103),(R (R Z2079 u100 100) u103 103)⟩,⟨(R u121 (R u117 Z3149 117) 121),Z7044,(R u121 (R u117 Z3149 117) 121),(R u121 (R u117 Z3149 117) 121)⟩⟩,⟨⟨(R u1 Z389 1),Z4507,(R Z7709 u47 47),(R u1 Z389 1)⟩,⟨(R u121 (R u91 Z1277 91) 121),Z5408,(R u121 (R u91 Z1277 91) 121),(R u121 (R u91 Z1277 91) 121)⟩,⟨(R u121 (R u117 Z2551 117) 121),(R Z6546 u30 30),(R u121 (R u117 Z2551 117) 121),(R u121 (R u117 Z2551 117) 121)⟩,⟨Z3413,(R Z7184 u110 110),Z3413,Z3413⟩⟩,⟨⟨(R (R u78 Z700 78) u110 110),Z4706,(R Z7840 u47 47),(R (R u78 Z700 78) u110 110)⟩,⟨Z1498,(R Z5678 u107 107),Z1498,Z1498⟩,⟨(R u117 Z2739 117),Z6818,(R u117 Z2739 117),(R u117 Z2739 117)⟩,⟨Z3684,(R (R Z7291 u47 47) u64 64),Z3684,Z3684⟩⟩,⟨⟨(R u86 Z908 86),(R Z5006 u103 103),(R u86 Z908 86),(R u86 Z908 86)⟩,⟨Z1782,(R Z5829 u124 124),Z1782,Z1782⟩,⟨Z2907,Z6938,Z2907,Z2907⟩,⟨Z3880,(R Z7434 u30 30),Z3880,Z3880⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),(R Z4086 u107 107),Z7462,(R u1 Z16 1)⟩,⟨(R u4 Z980 4),Z5045,(R u4 Z980 4),(R u4 Z980 4)⟩,⟨(R u117 Z1903 117),Z5865,(R u117 Z1903 117),(R u117 Z1903 117)⟩,⟨(R u121 Z2935 121),Z6974,(R u121 Z2935 121),(R u121 Z2935 121)⟩⟩,⟨⟨(R (R Z254 u14 14) u22 22),Z4306,Z7637,(R (R Z254 u14 14) u22 22)⟩,⟨Z1153,(R Z5311 u124 124),Z1153,Z1153⟩,⟨Z2204,Z6250,Z2204,Z2204⟩,⟨Z3245,Z7099,Z3245,Z3245⟩⟩,⟨⟨Z493,(R Z4590 u107 107),(R (R Z7751 u30 30) u47 47),Z493⟩,⟨Z1339,(R Z5534 u103 103),Z1339,Z1339⟩,⟨Z2635,(R (R Z6705 u47 47) u64 64),Z2635,Z2635⟩,⟨Z3488,Z7209,Z3488,Z3488⟩⟩,⟨⟨Z733,Z4731,Z733,Z733⟩,⟨Z1569,Z5707,Z1569,Z1569⟩,⟨(R u117 Z2780 117),(R Z6862 u64 64),(R u117 Z2780 117),(R u117 Z2780 117)⟩,⟨Z3746,(R Z7343 u30 30),Z3746,Z3746⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z4192,(R Z7486 u47 47),(R u65 Z34 65)⟩,⟨(R u68 Z1016 68),Z5202,(R u68 Z1016 68),(R u68 Z1016 68)⟩,⟨Z1963,Z5994,Z1963,Z1963⟩,⟨(R u121 Z2977 121),(R (R Z6998 u30 30) u47 47),(R u121 Z2977 121),(R u121 Z2977 121)⟩⟩,⟨⟨Z315,Z4408,(R Z7663 u110 110),Z315⟩,⟨Z1179,Z5358,Z1179,Z1179⟩,⟨(R Z2346 u110 110),Z6350,(R Z2346 u110 110),(R Z2346 u110 110)⟩,⟨Z3320,(R Z7127 u64 64),Z3320,Z3320⟩⟩,⟨⟨Z613,Z4633,(R Z7786 u64 64),Z613⟩,⟨(R u91 Z1388 91),Z5565,(R u91 Z1388 91),(R u91 Z1388 91)⟩,⟨Z2677,Z6739,Z2677,Z2677⟩,⟨Z3566,(R Z7238 u30 30),Z3566,Z3566⟩⟩,⟨⟨Z755,(R Z4941 u103 103),Z755,Z755⟩,⟨(R (R u32 (R Z1628 u30 30) 32) u64 64),(R (R Z5747 u103 103) u124 124),(R (R u32 (R Z1628 u30 30) 32) u64 64),(R (R u32 (R Z1628 u30 30) 32) u64 64)⟩,⟨(R u53 Z2818 53),Z6901,(R u53 Z2818 53),(R u53 Z2818 53)⟩,⟨Z3823,Z7386,Z3823,Z3823⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z116 65) 68),Z4240,(R Z7535 u110 110),(R u68 (R u65 Z116 65) 68)⟩,⟨(R u117 Z1069 117),(R Z5247 u103 103),(R u117 Z1069 117),(R u117 Z1069 117)⟩,⟨Z2034,Z6077,Z2034,Z2034⟩,⟨(R (R Z3073 u44 44) u64 64),Z7025,(R (R Z3073 u44 44) u64 64),(R (R Z3073 u44 44) u64 64)⟩⟩,⟨⟨(R u4 Z353 4),Z4493,(R Z7688 u30 30),(R u4 Z353 4)⟩,⟨(R u86 Z1224 86),(R Z5388 u107 107),(R u86 Z1224 86),(R u86 Z1224 86)⟩,⟨(R u112 (R u108 Z2498 108) 112),Z6469,(R u112 (R u108 Z2498 108) 112),(R u112 (R u108 Z2498 108) 112)⟩,⟨Z3372,(R Z7162 u64 64),Z3372,Z3372⟩⟩,⟨⟨Z644,(R Z4682 u124 124),(R Z7817 u64 64),Z644⟩,⟨Z1464,(R (R Z5654 u103 103) u107 107),Z1464,Z1464⟩,⟨(R u53 Z2723 53),Z6785,(R u53 Z2723 53),(R u53 Z2723 53)⟩,⟨Z3619,(R Z7274 u110 110),Z3619,Z3619⟩⟩,⟨⟨Z859,Z4978,Z859,Z859⟩,⟨(R Z1736 u42 42),(R Z5809 u107 107),(R Z1736 u42 42),(R Z1736 u42 42)⟩,⟨(R Z2881 u64 64),Z6923,(R Z2881 u64 64),(R Z2881 u64 64)⟩,⟨Z3860,Z7411,Z3860,Z3860⟩⟩⟩,⟨⟨⟨(R u68 Z169 68),(R Z4272 u103 103),(R Z7577 u64 64),(R u68 Z169 68)⟩,⟨(R u86 Z1124 86),(R Z5283 u107 107),(R u86 Z1124 86),(R u86 Z1124 86)⟩,⟨(R u57 Z2099 57),Z6145,(R u57 Z2099 57),(R u57 Z2099 57)⟩,⟨(R (R Z3180 u30 30) u64 64),Z7062,(R (R Z3180 u30 30) u64 64),(R (R Z3180 u30 30) u64 64)⟩⟩,⟨⟨(R u65 Z415 65),(R (R Z4518 u103 103) u107 107),(R Z7719 u110 110),(R u65 Z415 65)⟩,⟨Z1290,(R Z5412 u124 124),Z1290,Z1290⟩,⟨Z2581,(R (R Z6568 u30 30) u64 64),Z2581,Z2581⟩,⟨Z3420,Z7188,Z3420,Z3420⟩⟩,⟨⟨(R (R u78 Z704 78) u110 110),(R Z4712 u124 124),(R (R Z7851 u64 64) u110 110),(R (R u78 Z704 78) u110 110)⟩,⟨(R u86 (R u78 Z1534 78) 86),Z5685,(R u86 (R u78 Z1534 78) 86),(R u86 (R u78 Z1534 78) 86)⟩,⟨(R u117 Z2743 117),(R Z6825 u110 110),(R u117 Z2743 117),(R u117 Z2743 117)⟩,⟨Z3690,Z7298,Z3690,Z3690⟩⟩,⟨⟨Z940,(R Z5010 u103 103),Z940,Z940⟩,⟨(R (R Z1815 u100 100) u107 107),Z5833,(R (R Z1815 u100 100) u107 107),(R (R Z1815 u100 100) u107 107)⟩,⟨Z2911,(R Z6943 u47 47),Z2911,Z2911⟩,⟨Z3884,(R Z7440 u110 110),Z3884,Z3884⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z4092,Z7468,(R u65 Z22 65)⟩,⟨(R u4 Z987 4),Z5049,(R u4 Z987 4),(R u4 Z987 4)⟩,⟨(R u117 Z1917 117),(R Z5869 u124 124),(R u117 Z1917 117),(R u117 Z1917 117)⟩,⟨(R u121 Z2941 121),(R Z6979 u47 47),(R u121 Z2941 121),(R u121 Z2941 121)⟩⟩,⟨⟨(R u86 (R u78 Z268 78) 86),Z4312,(R Z7642 u64 64),(R u86 (R u78 Z268 78) 86)⟩,⟨Z1158,(R Z5331 u107 107),Z1158,Z1158⟩,⟨Z2295,Z6298,Z2295,Z2295⟩,⟨Z3257,Z7109,Z3257,Z3257⟩⟩,⟨⟨Z515,(R Z4606 u107 107),(R (R (R Z7763 u30 30) u47 47) u110 110),Z515⟩,⟨(R u91 Z1372 91),(R Z5540 u103 103),(R u91 Z1372 91),(R u91 Z1372 91)⟩,⟨Z2660,(R Z6712 u64 64),Z2660,Z2660⟩,⟨Z3495,Z7220,Z3495,Z3495⟩⟩,⟨⟨Z743,Z4925,Z743,Z743⟩,⟨(R u91 Z1592 91),(R (R Z5723 u103 103) u107 107),(R u91 Z1592 91),(R u91 Z1592 91)⟩,⟨(R u117 Z2784 117),Z6872,(R u117 Z2784 117),(R u117 Z2784 117)⟩,⟨Z3775,(R Z7350 u47 47),Z3775,Z3775⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z38 1) 4),Z4206,(R Z7500 u64 64),(R u4 (R u1 Z38 1) 4)⟩,⟨(R u53 Z1038 53),Z5206,(R u53 Z1038 53),(R u53 Z1038 53)⟩,⟨(R Z1974 u110 110),Z6022,(R Z1974 u110 110),(R Z1974 u110 110)⟩,⟨(R u121 Z2981 121),Z7003,(R u121 Z2981 121),(R u121 Z2981 121)⟩⟩,⟨⟨(R Z332 u103 103),Z4414,Z7667,(R Z332 u103 103)⟩,⟨(R u32 Z1187 32),Z5362,(R u32 Z1187 32),(R u32 Z1187 32)⟩,⟨(R u112 Z2430 112),Z6379,(R u112 Z2430 112),(R u112 Z2430 112)⟩,⟨Z3331,(R (R Z7136 u30 30) u64 64),Z3331,Z3331⟩⟩,⟨⟨(R Z620 u14 14),(R Z4637 u124 124),(R Z7794 u47 47),(R Z620 u14 14)⟩,⟨(R u91 Z1392 91),Z5575,(R u91 Z1392 91),(R u91 Z1392 91)⟩,⟨Z2684,Z6750,Z2684,Z2684⟩,⟨Z3583,(R Z7245 u47 47),Z3583,Z3583⟩⟩,⟨⟨(R u32 Z766 32),(R Z4949 u124 124),(R u32 Z766 32),(R u32 Z766 32)⟩,⟨(R (R u32 (R Z1632 u30 30) 32) u64 64),(R (R Z5751 u103 103) u124 124),(R (R u32 (R Z1632 u30 30) 32) u64 64),(R (R u32 (R Z1632 u30 30) 32) u64 64)⟩,⟨(R u53 Z2822 53),Z6905,(R u53 Z2822 53),(R u53 Z2822 53)⟩,⟨Z3829,(R Z7395 u47 47),Z3829,Z3829⟩⟩⟩,⟨⟨⟨(R u4 Z145 4),Z4246,(R Z7549 u47 47),(R u4 Z145 4)⟩,⟨(R u86 Z1108 86),Z5256,(R u86 Z1108 86),(R u86 Z1108 86)⟩,⟨Z2046,(R Z6098 u64 64),Z2046,Z2046⟩,⟨(R (R Z3078 u44 44) u64 64),(R Z7034 u47 47),(R (R Z3078 u44 44) u64 64),(R (R Z3078 u44 44) u64 64)⟩⟩,⟨⟨(R u68 Z367 68),Z4499,(R Z7695 u30 30),(R u68 Z367 68)⟩,⟨(R u57 Z1253 57),(R Z5394 u124 124),(R u57 Z1253 57),(R u57 Z1253 57)⟩,⟨Z2507,(R Z6492 u64 64),Z2507,Z2507⟩,⟨Z3378,(R Z7172 u64 64),Z3378,Z3378⟩⟩,⟨⟨(R u78 Z681 78),Z4690,(R (R Z7827 u47 47) u110 110),(R u78 Z681 78)⟩,⟨(R Z1472 u30 30),(R (R Z5660 u103 103) u124 124),(R Z1472 u30 30),(R Z1472 u30 30)⟩,⟨(R u53 Z2728 53),(R Z6790 u47 47),(R u53 Z2728 53),(R u53 Z2728 53)⟩,⟨Z3639,(R Z7279 u110 110),Z3639,Z3639⟩⟩,⟨⟨Z888,Z4996,Z888,Z888⟩,⟨(R u106 Z1746 106),(R Z5813 u107 107),(R u106 Z1746 106),(R u106 Z1746 106)⟩,⟨Z2890,(R Z6929 u47 47),Z2890,Z2890⟩,⟨Z3868,Z7425,Z3868,Z3868⟩⟩⟩,⟨⟨⟨(R u1 Z180 1),Z4291,(R Z7601 u110 110),(R u1 Z180 1)⟩,⟨(R u86 Z1128 86),Z5290,(R u86 Z1128 86),(R u86 Z1128 86)⟩,⟨(R u121 (R u106 Z2117 106) 121),Z6162,(R u121 (R u106 Z2117 106) 121),(R u121 (R u106 Z2117 106) 121)⟩,⟨(R Z3205 u110 110),Z7074,(R Z3205 u110 110),(R Z3205 u110 110)⟩⟩,⟨⟨(R u65 Z428 65),(R Z4532 u103 103),(R Z7728 u110 110),(R u65 Z428 65)⟩,⟨(R Z1313 u30 30),(R Z5416 u124 124),(R Z1313 u30 30),(R Z1313 u30 30)⟩,⟨Z2599,Z6622,Z2599,Z2599⟩,⟨Z3427,(R Z7192 u30 30),Z3427,Z3427⟩⟩,⟨⟨Z708,Z4718,Z708,Z708⟩,⟨(R u86 Z1544 86),(R Z5695 u124 124),(R u86 Z1544 86),(R u86 Z1544 86)⟩,⟨(R u117 Z2748 117),(R Z6829 u30 30),(R u117 Z2748 117),(R u117 Z2748 117)⟩,⟨Z3718,(R Z7304 u47 47),Z3718,Z3718⟩⟩,⟨⟨(R u91 Z948 91),(R (R Z5026 u107 107) u124 124),(R u91 Z948 91),(R u91 Z948 91)⟩,⟨(R u4 Z1825 4),Z5837,(R u4 Z1825 4),(R u4 Z1825 4)⟩,⟨(R u57 Z2918 57),Z6948,(R u57 Z2918 57),(R u57 Z2918 57)⟩,⟨Z3942,(R Z7445 u30 30),Z3942,Z3942⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z4056,(R (R Z7452 u30 30) u64 64),(R u1 Z9 1)⟩,⟨(R u91 Z958 91),Z5032,(R u91 Z958 91),(R u91 Z958 91)⟩,⟨Z1871,Z5858,Z1871,Z1871⟩,⟨(R u57 Z2927 57),Z6965,(R u57 Z2927 57),(R u57 Z2927 57)⟩⟩,⟨⟨(R u65 Z212 65),Z4298,(R Z7620 u47 47),(R u65 Z212 65)⟩,⟨Z1134,Z5303,Z1134,Z1134⟩,⟨(R u108 (R u106 Z2166 106) 108),Z6182,(R u108 (R u106 Z2166 106) 108),(R u108 (R u106 Z2166 106) 108)⟩,⟨(R (R Z3232 u47 47) u64 64),Z7080,(R (R Z3232 u47 47) u64 64),(R (R Z3232 u47 47) u64 64)⟩⟩,⟨⟨(R (R Z462 u14 14) u42 42),(R (R Z4541 u103 103) u124 124),(R Z7735 u30 30),(R (R Z462 u14 14) u42 42)⟩,⟨Z1326,Z5526,Z1326,Z1326⟩,⟨Z2608,(R Z6650 u64 64),Z2608,Z2608⟩,⟨Z3465,(R Z7198 u110 110),Z3465,Z3465⟩⟩,⟨⟨Z717,(R Z4724 u124 124),Z717,Z717⟩,⟨(R u32 Z1556 32),Z5700,(R u32 Z1556 32),(R u32 Z1556 32)⟩,⟨Z2753,(R Z6838 u64 64),Z2753,Z2753⟩,⟨Z3735,(R Z7333 u30 30),Z3735,Z3735⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z4108,(R Z7475 u110 110),(R u65 Z27 65)⟩,⟨(R u68 Z1004 68),(R Z5054 u124 124),(R u68 Z1004 68),(R u68 Z1004 68)⟩,⟨Z1938,Z5958,Z1938,Z1938⟩,⟨Z2946,Z6986,Z2946,Z2946⟩⟩,⟨⟨Z296,Z4392,(R (R Z7651 u30 30) u64 64),Z296⟩,⟨Z1165,(R Z5337 u124 124),Z1165,Z1165⟩,⟨Z2320,Z6322,Z2320,Z2320⟩,⟨Z3263,(R Z7117 u64 64),Z3263,Z3263⟩⟩,⟨⟨(R u4 Z551 4),(R Z4614 u107 107),(R Z7775 u64 64),(R u4 Z551 4)⟩,⟨(R u91 Z1378 91),(R (R Z5556 u107 107) u124 124),(R u91 Z1378 91),(R u91 Z1378 91)⟩,⟨Z2667,Z6725,Z2667,Z2667⟩,⟨Z3506,Z7229,Z3506,Z3506⟩⟩,⟨⟨Z748,Z4932,Z748,Z748⟩,⟨(R u91 Z1598 91),(R Z5730 u103 103),(R u91 Z1598 91),(R u91 Z1598 91)⟩,⟨(R u117 (R u86 Z2789 86) 117),(R Z6883 u64 64),(R u117 (R u86 Z2789 86) 117),(R u117 (R u86 Z2789 86) 117)⟩,⟨Z3786,(R Z7367 u47 47),Z3786,Z3786⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z65 65) 68),(R Z4220 u107 107),(R Z7518 u110 110),(R u68 (R u65 Z65 65) 68)⟩,⟨(R u117 (R u86 Z1056 86) 117),Z5227,(R u117 (R u86 Z1056 86) 117),(R u117 (R u86 Z1056 86) 117)⟩,⟨(R Z1998 u47 47),Z6046,(R Z1998 u47 47),(R Z1998 u47 47)⟩,⟨(R u57 Z3002 57),Z7010,(R u57 Z3002 57),(R u57 Z3002 57)⟩⟩,⟨⟨(R u4 Z340 4),(R Z4472 u103 103),Z7676,(R u4 Z340 4)⟩,⟨(R Z1205 u22 22),(R Z5369 u103 103),(R Z1205 u22 22),(R Z1205 u22 22)⟩,⟨(R u112 (R u108 Z2485 108) 112),(R Z6410 u30 30),(R u112 (R u108 Z2485 108) 112),(R u112 (R u108 Z2485 108) 112)⟩,⟨Z3341,(R Z7144 u64 64),Z3341,Z3341⟩⟩,⟨⟨(R u78 Z629 78),Z4648,Z7801,(R u78 Z629 78)⟩,⟨(R u32 Z1412 32),Z5580,(R u32 Z1412 32),(R u32 Z1412 32)⟩,⟨(R (R Z2713 u100 100) u124 124),Z6762,(R (R Z2713 u100 100) u124 124),(R (R Z2713 u100 100) u124 124)⟩,⟨Z3594,(R (R Z7254 u30 30) u47 47),Z3594,Z3594⟩⟩,⟨⟨(R u1 Z814 1),(R Z4970 u107 107),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R u65 Z1692 65),(R Z5795 u107 107),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R u117 Z2845 117),Z6911,(R u117 Z2845 117),(R u117 Z2845 117)⟩,⟨Z3835,(R Z7401 u30 30),Z3835,Z3835⟩⟩⟩,⟨⟨⟨(R u4 Z156 4),Z4258,(R Z7562 u110 110),(R u4 Z156 4)⟩,⟨(R u86 Z1117 86),(R Z5264 u103 103),(R u86 Z1117 86),(R u86 Z1117 86)⟩,⟨(R u112 Z2070 112),Z6114,(R u112 Z2070 112),(R u112 Z2070 112)⟩,⟨(R u121 (R u117 Z3136 117) 121),Z7040,(R u121 (R u117 Z3136 117) 121),(R u121 (R u117 Z3136 117) 121)⟩⟩,⟨⟨(R u68 Z379 68),(R Z4504 u124 124),Z7703,(R u68 Z379 68)⟩,⟨(R u121 Z1271 121),(R Z5405 u124 124),(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨(R u121 (R u117 Z2538 117) 121),Z6526,(R u121 (R u117 Z2538 117) 121),(R u121 (R u117 Z2538 117) 121)⟩,⟨Z3386,Z7179,Z3386,Z3386⟩⟩,⟨⟨(R u78 Z690 78),(R Z4700 u124 124),(R (R Z7837 u47 47) u110 110),(R u78 Z690 78)⟩,⟨Z1495,(R Z5675 u107 107),Z1495,Z1495⟩,⟨(R u53 Z2736 53),Z6800,(R u53 Z2736 53),(R u53 Z2736 53)⟩,⟨Z3675,(R Z7288 u110 110),Z3675,Z3675⟩⟩,⟨⟨(R u86 Z897 86),Z5001,(R u86 Z897 86),(R u86 Z897 86)⟩,⟨Z1771,Z5824,Z1771,Z1771⟩,⟨Z2903,Z6935,Z2903,Z2903⟩,⟨Z3877,(R Z7431 u47 47),Z3877,Z3877⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z4076,Z7459,(R u1 Z13 1)⟩,⟨(R u4 Z973 4),Z5042,(R u4 Z973 4),(R u4 Z973 4)⟩,⟨(R u53 Z1885 53),Z5862,(R u53 Z1885 53),(R u53 Z1885 53)⟩,⟨(R u121 Z2932 121),Z6971,(R u121 Z2932 121),(R u121 Z2932 121)⟩⟩,⟨⟨(R u65 Z219 65),(R Z4303 u124 124),(R (R Z7631 u47 47) u64 64),(R u65 Z219 65)⟩,⟨Z1143,Z5308,Z1143,Z1143⟩,⟨(R u108 (R u106 Z2178 106) 108),Z6226,(R u108 (R u106 Z2178 106) 108),(R u108 (R u106 Z2178 106) 108)⟩,⟨(R Z3237 u47 47),Z7087,(R Z3237 u47 47),(R Z3237 u47 47)⟩⟩,⟨⟨(R u78 Z472 78),(R Z4548 u103 103),(R Z7742 u30 30),(R u78 Z472 78)⟩,⟨Z1336,Z5530,Z1336,Z1336⟩,⟨Z2613,(R (R Z6690 u47 47) u110 110),Z2613,Z2613⟩,⟨Z3471,Z7203,Z3471,Z3471⟩⟩,⟨⟨(R Z729 u47 47),(R Z4728 u124 124),(R Z729 u47 47),(R Z729 u47 47)⟩,⟨(R u32 Z1563 32),Z5704,(R u32 Z1563 32),(R u32 Z1563 32)⟩,⟨(R u53 Z2758 53),(R Z6855 u64 64),(R u53 Z2758 53),(R u53 Z2758 53)⟩,⟨Z3741,(R Z7340 u47 47),Z3741,Z3741⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z4118,(R (R Z7483 u47 47) u110 110),(R u65 Z31 65)⟩,⟨(R u68 Z1012 68),Z5196,(R u68 Z1012 68),(R u68 Z1012 68)⟩,⟨Z1948,Z5978,Z1948,Z1948⟩,⟨(R u57 Z2951 57),(R Z6991 u64 64),(R u57 Z2951 57),(R u57 Z2951 57)⟩⟩,⟨⟨Z304,Z4402,(R Z7657 u47 47),Z304⟩,⟨Z1176,(R Z5354 u107 107),Z1176,Z1176⟩,⟨(R Z2342 u110 110),(R Z6340 u47 47),(R Z2342 u110 110),(R Z2342 u110 110)⟩,⟨(R (R Z3312 u96 96) u124 124),Z7122,(R (R Z3312 u96 96) u124 124),(R (R Z3312 u96 96) u124 124)⟩⟩,⟨⟨(R u4 Z563 4),Z4626,(R Z7783 u110 110),(R u4 Z563 4)⟩,⟨(R u91 Z1385 91),Z5562,(R u91 Z1385 91),(R u91 Z1385 91)⟩,⟨Z2673,Z6734,Z2673,Z2673⟩,⟨Z3543,(R Z7235 u47 47),Z3543,Z3543⟩⟩,⟨⟨Z752,Z4936,Z752,Z752⟩,⟨(R u32 Z1612 32),(R Z5743 u103 103),(R u32 Z1612 32),(R u32 Z1612 32)⟩,⟨(R u53 Z2809 53),(R Z6898 u47 47),(R u53 Z2809 53),(R u53 Z2809 53)⟩,⟨Z3801,Z7375,Z3801,Z3801⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z91 1) 4),Z4234,(R Z7529 u30 30),(R u4 (R u1 Z91 1) 4)⟩,⟨(R u117 Z1064 117),(R Z5232 u124 124),(R u117 Z1064 117),(R u117 Z1064 117)⟩,⟨Z2030,(R Z6062 u30 30),Z2030,Z2030⟩,⟨(R u121 Z3036 121),(R Z7019 u47 47),(R u121 Z3036 121),(R u121 Z3036 121)⟩⟩,⟨⟨(R u4 Z347 4),Z4484,(R Z7685 u47 47),(R u4 Z347 4)⟩,⟨Z1215,(R Z5384 u107 107),Z1215,Z1215⟩,⟨(R u112 Z2489 112),Z6442,(R u112 Z2489 112),(R u112 Z2489 112)⟩,⟨Z3355,(R Z7155 u47 47),Z3355,Z3355⟩⟩,⟨⟨(R u78 Z634 78),Z4678,(R Z7807 u64 64),(R u78 Z634 78)⟩,⟨(R (R (R Z1446 u76 76) u96 96) u124 124),(R Z5584 u124 124),(R (R (R Z1446 u76 76) u96 96) u124 124),(R (R (R Z1446 u76 76) u96 96) u124 124)⟩,⟨(R (R Z2718 u100 100) u124 124),Z6781,(R (R Z2718 u100 100) u124 124),(R (R Z2718 u100 100) u124 124)⟩,⟨Z3614,Z7263,Z3614,Z3614⟩⟩,⟨⟨(R u65 Z849 65),Z4975,(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1712,(R Z5806 u107 107),Z1712,Z1712⟩,⟨Z2875,(R Z6916 u64 64),Z2875,Z2875⟩,⟨Z3854,(R Z7407 u110 110),Z3854,Z3854⟩⟩⟩,⟨⟨⟨(R u68 Z162 68),Z4267,(R Z7574 u110 110),(R u68 Z162 68)⟩,⟨(R u86 Z1121 86),(R Z5277 u107 107),(R u86 Z1121 86),(R u86 Z1121 86)⟩,⟨Z2083,(R Z6130 u30 30),Z2083,Z2083⟩,⟨Z3158,Z7047,Z3158,Z3158⟩⟩,⟨⟨(R u1 Z392 1),Z4508,Z7710,(R u1 Z392 1)⟩,⟨(R u121 Z1279 121),(R Z5409 u124 124),(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨Z2560,(R (R Z6558 u30 30) u47 47),Z2560,Z2560⟩,⟨Z3415,(R Z7185 u47 47),Z3415,Z3415⟩⟩,⟨⟨(R (R u78 Z701 78) u110 110),Z4708,(R (R Z7841 u47 47) u64 64),(R (R u78 Z701 78) u110 110)⟩,⟨Z1499,(R Z5679 u107 107),Z1499,Z1499⟩,⟨(R u117 Z2740 117),(R Z6819 u30 30),(R u117 Z2740 117),(R u117 Z2740 117)⟩,⟨Z3686,(R Z7292 u64 64),Z3686,Z3686⟩⟩,⟨⟨Z914,(R Z5007 u103 103),Z914,Z914⟩,⟨Z1787,Z5830,Z1787,Z1787⟩,⟨Z2908,Z6939,Z2908,Z2908⟩,⟨Z3881,Z7436,Z3881,Z3881⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R Z4088 u107 107),(R Z7464 u110 110),(R u1 Z18 1)⟩,⟨(R u4 Z982 4),Z5046,(R u4 Z982 4),(R u4 Z982 4)⟩,⟨(R u117 Z1905 117),(R Z5866 u124 124),(R u117 Z1905 117),(R u117 Z1905 117)⟩,⟨(R u121 Z2936 121),Z6975,(R u121 Z2936 121),(R u121 Z2936 121)⟩⟩,⟨⟨(R u78 Z256 78),Z4307,(R Z7639 u110 110),(R u78 Z256 78)⟩,⟨Z1154,Z5312,Z1154,Z1154⟩,⟨(R (R Z2210 u44 44) u47 47),Z6266,(R (R Z2210 u44 44) u47 47),(R (R Z2210 u44 44) u47 47)⟩,⟨Z3246,Z7101,Z3246,Z3246⟩⟩,⟨⟨Z500,(R Z4592 u107 107),(R (R Z7753 u30 30) u64 64),Z500⟩,⟨Z1340,(R Z5537 u103 103),Z1340,Z1340⟩,⟨Z2639,(R (R Z6706 u47 47) u64 64),Z2639,Z2639⟩,⟨Z3489,(R Z7211 u110 110),Z3489,Z3489⟩⟩,⟨⟨Z736,Z4732,Z736,Z736⟩,⟨Z1573,(R (R Z5720 u103 103) u107 107),Z1573,Z1573⟩,⟨(R u117 Z2781 117),(R Z6866 u47 47),(R u117 Z2781 117),(R u117 Z2781 117)⟩,⟨Z3749,Z7344,Z3749,Z3749⟩⟩⟩,⟨⟨⟨Z35,Z4198,(R (R Z7487 u47 47) u64 64),Z35⟩,⟨Z1018,Z5203,Z1018,Z1018⟩,⟨Z1966,Z6002,Z1966,Z1966⟩,⟨(R u121 (R u106 Z2978 106) 121),(R Z6999 u30 30),(R u121 (R u106 Z2978 106) 121),(R u121 (R u106 Z2978 106) 121)⟩⟩,⟨⟨Z328,(R Z4409 u124 124),(R Z7664 u47 47),Z328⟩,⟨Z1180,Z5359,Z1180,Z1180⟩,⟨Z2356,(R Z6362 u30 30),Z2356,Z2356⟩,⟨Z3321,(R (R Z7133 u30 30) u110 110),Z3321,Z3321⟩⟩,⟨⟨Z614,Z4634,(R (R Z7791 u47 47) u110 110),Z614⟩,⟨(R u91 Z1389 91),Z5572,(R u91 Z1389 91),(R u91 Z1389 91)⟩,⟨Z2678,Z6742,Z2678,Z2678⟩,⟨Z3568,Z7240,Z3568,Z3568⟩⟩,⟨⟨Z756,(R Z4943 u107 107),Z756,Z756⟩,⟨(R (R u32 (R Z1629 u30 30) 32) u64 64),(R Z5748 u103 103),(R (R u32 (R Z1629 u30 30) 32) u64 64),(R (R u32 (R Z1629 u30 30) 32) u64 64)⟩,⟨(R u53 Z2819 53),Z6902,(R u53 Z2819 53),(R u53 Z2819 53)⟩,⟨Z3826,(R Z7387 u64 64),Z3826,Z3826⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z117 65) 68),(R Z4242 u124 124),Z7540,(R u68 (R u65 Z117 65) 68)⟩,⟨(R u86 Z1104 86),(R Z5249 u107 107),(R u86 Z1104 86),(R u86 Z1104 86)⟩,⟨Z2036,Z6078,Z2036,Z2036⟩,⟨(R Z3074 u64 64),(R Z7026 u64 64),(R Z3074 u64 64),(R Z3074 u64 64)⟩⟩,⟨⟨(R u68 Z361 68),Z4496,(R Z7691 u30 30),(R u68 Z361 68)⟩,⟨(R Z1233 u96 96),(R Z5389 u107 107),(R Z1233 u96 96),(R Z1233 u96 96)⟩,⟨(R u112 (R u108 Z2499 108) 112),Z6470,(R u112 (R u108 Z2499 108) 112),(R u112 (R u108 Z2499 108) 112)⟩,⟨Z3373,(R (R Z7169 u64 64) u110 110),Z3373,Z3373⟩⟩,⟨⟨Z651,(R Z4684 u124 124),(R Z7820 u47 47),Z651⟩,⟨(R Z1469 u30 30),(R Z5657 u103 103),(R Z1469 u30 30),(R Z1469 u30 30)⟩,⟨(R u53 Z2724 53),Z6786,(R u53 Z2724 53),(R u53 Z2724 53)⟩,⟨Z3620,(R Z7275 u47 47),Z3620,Z3620⟩⟩,⟨⟨Z864,(R Z4991 u103 103),Z864,Z864⟩,⟨(R Z1738 u42 42),(R Z5810 u107 107),(R Z1738 u42 42),(R Z1738 u42 42)⟩,⟨(R Z2883 u64 64),Z6924,(R Z2883 u64 64),(R Z2883 u64 64)⟩,⟨Z3861,Z7412,Z3861,Z3861⟩⟩⟩,⟨⟨⟨(R (R (R u68 Z174 68) u76 76) u100 100),(R Z4280 u107 107),Z7586,(R (R (R u68 Z174 68) u76 76) u100 100)⟩,⟨(R u86 Z1125 86),(R Z5284 u107 107),(R u86 Z1125 86),(R u86 Z1125 86)⟩,⟨(R u57 Z2100 57),Z6146,(R u57 Z2100 57),(R u57 Z2100 57)⟩,⟨(R (R Z3181 u30 30) u64 64),Z7070,(R (R Z3181 u30 30) u64 64),(R (R Z3181 u30 30) u64 64)⟩⟩,⟨⟨(R u65 Z418 65),(R (R Z4520 u103 103) u107 107),(R Z7720 u47 47),(R u65 Z418 65)⟩,⟨Z1302,Z5413,Z1302,Z1302⟩,⟨Z2582,Z6577,Z2582,Z2582⟩,⟨Z3422,Z7189,Z3422,Z3422⟩⟩,⟨⟨Z705,Z4714,(R (R Z7852 u47 47) u64 64),Z705⟩,⟨(R u86 Z1535 86),Z5686,(R u86 Z1535 86),(R u86 Z1535 86)⟩,⟨(R u117 Z2744 117),(R Z6826 u47 47),(R u117 Z2744 117),(R u117 Z2744 117)⟩,⟨Z3691,Z7299,Z3691,Z3691⟩⟩,⟨⟨(R Z941 u27 27),(R Z5011 u103 103),(R Z941 u27 27),(R Z941 u27 27)⟩,⟨(R (R (R Z1816 u100 100) u103 103) u107 107),Z5834,(R (R (R Z1816 u100 100) u103 103) u107 107),(R (R (R Z1816 u100 100) u103 103) u107 107)⟩,⟨(R u57 Z2914 57),Z6944,(R u57 Z2914 57),(R u57 Z2914 57)⟩,⟨Z3885,(R Z7441 u47 47),Z3885,Z3885⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z4098,(R Z7470 u110 110),(R u65 Z23 65)⟩,⟨(R u4 Z989 4),Z5050,(R u4 Z989 4),(R u4 Z989 4)⟩,⟨(R Z1919 u103 103),(R Z5870 u124 124),(R Z1919 u103 103),(R Z1919 u103 103)⟩,⟨(R u121 Z2942 121),Z6980,(R u121 Z2942 121),(R u121 Z2942 121)⟩⟩,⟨⟨(R u86 (R u78 Z274 78) 86),Z4373,(R Z7644 u30 30),(R u86 (R u78 Z274 78) 86)⟩,⟨Z1160,Z5332,Z1160,Z1160⟩,⟨Z2302,Z6302,Z2302,Z2302⟩,⟨Z3258,Z7110,Z3258,Z3258⟩⟩,⟨⟨(R Z517 u27 27),(R Z4608 u107 107),(R (R (R Z7765 u30 30) u64 64) u110 110),(R Z517 u27 27)⟩,⟨(R u91 Z1373 91),(R Z5541 u103 103),(R u91 Z1373 91),(R u91 Z1373 91)⟩,⟨Z2661,Z6714,Z2661,Z2661⟩,⟨Z3498,(R Z7224 u47 47),Z3498,Z3498⟩⟩,⟨⟨Z744,(R Z4926 u103 103),Z744,Z744⟩,⟨Z1594,(R (R Z5724 u103 103) u107 107),Z1594,Z1594⟩,⟨(R u117 Z2785 117),(R Z6873 u64 64),(R u117 Z2785 117),(R u117 Z2785 117)⟩,⟨Z3776,Z7351,Z3776,Z3776⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z39 1) 4),Z4208,Z7501,(R u4 (R u1 Z39 1) 4)⟩,⟨(R u53 Z1039 53),Z5207,(R u53 Z1039 53),(R u53 Z1039 53)⟩,⟨(R Z1975 u110 110),(R Z6026 u64 64),(R Z1975 u110 110),(R Z1975 u110 110)⟩,⟨(R u121 (R u106 Z2982 106) 121),(R Z7005 u110 110),(R u121 (R u106 Z2982 106) 121),(R u121 (R u106 Z2982 106) 121)⟩⟩,⟨⟨(R Z333 u103 103),Z4416,(R Z7670 u47 47),(R Z333 u103 103)⟩,⟨(R u32 Z1190 32),(R (R Z5364 u103 103) u107 107),(R u32 Z1190 32),(R u32 Z1190 32)⟩,⟨(R u112 Z2431 112),(R Z6390 u47 47),(R u112 Z2431 112),(R u112 Z2431 112)⟩,⟨Z3333,Z7137,Z3333,Z3333⟩⟩,⟨⟨(R Z621 u14 14),(R Z4638 u124 124),(R (R Z7795 u47 47) u64 64),(R Z621 u14 14)⟩,⟨(R u91 Z1393 91),Z5576,(R u91 Z1393 91),(R u91 Z1393 91)⟩,⟨Z2693,Z6752,Z2693,Z2693⟩,⟨Z3586,Z7246,Z3586,Z3586⟩⟩,⟨⟨(R (R Z780 u14 14) u48 48),Z4950,(R (R Z780 u14 14) u48 48),(R (R Z780 u14 14) u48 48)⟩,⟨Z1659,(R Z5752 u103 103),Z1659,Z1659⟩,⟨(R u117 Z2833 117),Z6906,(R u117 Z2833 117),(R u117 Z2833 117)⟩,⟨Z3830,(R (R Z7396 u47 47) u64 64),Z3830,Z3830⟩⟩⟩,⟨⟨⟨(R u4 Z146 4),Z4247,(R Z7551 u64 64),(R u4 Z146 4)⟩,⟨(R u86 Z1110 86),Z5257,(R u86 Z1110 86),(R u86 Z1110 86)⟩,⟨(R Z2052 u48 48),(R Z6100 u64 64),(R Z2052 u48 48),(R Z2052 u48 48)⟩,⟨(R u57 (R u53 Z3110 53) 57),(R (R Z7035 u47 47) u64 64),(R u57 (R u53 Z3110 53) 57),(R u57 (R u53 Z3110 53) 57)⟩⟩,⟨⟨(R u68 Z371 68),Z4500,(R (R Z7696 u30 30) u64 64),(R u68 Z371 68)⟩,⟨(R u57 Z1254 57),Z5395,(R u57 Z1254 57),(R u57 Z1254 57)⟩,⟨(R u57 (R u53 Z2512 53) 57),(R Z6494 u30 30),(R u57 (R u53 Z2512 53) 57),(R u57 (R u53 Z2512 53) 57)⟩,⟨Z3380,Z7173,Z3380,Z3380⟩⟩,⟨⟨(R u78 Z683 78),Z4692,(R (R Z7829 u64 64) u110 110),(R u78 Z683 78)⟩,⟨Z1473,(R Z5661 u103 103),Z1473,Z1473⟩,⟨(R u53 Z2729 53),Z6791,(R u53 Z2729 53),(R u53 Z2729 53)⟩,⟨Z3641,(R Z7280 u47 47),Z3641,Z3641⟩⟩,⟨⟨(R Z889 u22 22),Z4997,(R Z889 u22 22),(R Z889 u22 22)⟩,⟨(R u106 Z1755 106),(R (R Z5814 u107 107) u124 124),(R u106 Z1755 106),(R u106 Z1755 106)⟩,⟨Z2895,Z6930,Z2895,Z2895⟩,⟨Z3873,Z7426,Z3873,Z3873⟩⟩⟩,⟨⟨⟨(R u1 Z186 1),Z4292,(R Z7604 u64 64),(R u1 Z186 1)⟩,⟨Z1129,Z5291,Z1129,Z1129⟩,⟨(R u121 (R u106 Z2119 106) 121),(R Z6166 u64 64),(R u121 (R u106 Z2119 106) 121),(R u121 (R u106 Z2119 106) 121)⟩,⟨Z3206,Z7075,Z3206,Z3206⟩⟩,⟨⟨(R u65 Z430 65),(R Z4533 u103 103),(R (R Z7729 u64 64) u110 110),(R u65 Z430 65)⟩,⟨(R Z1314 u30 30),Z5417,(R Z1314 u30 30),(R Z1314 u30 30)⟩,⟨Z2600,(R Z6626 u64 64),Z2600,Z2600⟩,⟨Z3428,Z7193,Z3428,Z3428⟩⟩,⟨⟨Z710,Z4719,Z710,Z710⟩,⟨(R u78 Z1545 78),Z5696,(R u78 Z1545 78),(R u78 Z1545 78)⟩,⟨(R u117 Z2749 117),Z6831,(R u117 Z2749 117),(R u117 Z2749 117)⟩,⟨Z3719,(R Z7306 u64 64),Z3719,Z3719⟩⟩,⟨⟨Z950,(R Z5027 u107 107),Z950,Z950⟩,⟨(R u4 Z1828 4),(R Z5854 u124 124),(R u4 Z1828 4),(R u4 Z1828 4)⟩,⟨(R u57 Z2920 57),Z6953,(R u57 Z2920 57),(R u57 Z2920 57)⟩,⟨Z3950,(R Z7447 u30 30),Z3950,Z3950⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z10 1),Z4058,Z7455,(R u1 Z10 1)⟩,⟨(R u91 Z961 91),(R Z5033 u124 124),(R u91 Z961 91),(R u91 Z961 91)⟩,⟨(R u53 Z1874 53),Z5859,(R u53 Z1874 53),(R u53 Z1874 53)⟩,⟨(R u57 Z2928 57),(R Z6967 u110 110),(R u57 Z2928 57),(R u57 Z2928 57)⟩⟩,⟨⟨(R u65 Z213 65),Z4300,Z7621,(R u65 Z213 65)⟩,⟨Z1135,(R Z5304 u124 124),Z1135,Z1135⟩,⟨(R u106 Z2171 106),(R Z6194 u30 30),(R u106 Z2171 106),(R u106 Z2171 106)⟩,⟨(R Z3233 u64 64),(R Z7081 u64 64),(R Z3233 u64 64),(R Z3233 u64 64)⟩⟩,⟨⟨(R Z464 u42 42),(R (R Z4542 u103 103) u124 124),(R (R Z7737 u30 30) u110 110),(R Z464 u42 42)⟩,⟨Z1328,Z5527,Z1328,Z1328⟩,⟨Z2609,(R Z6662 u47 47),Z2609,Z2609⟩,⟨Z3467,(R Z7199 u47 47),Z3467,Z3467⟩⟩,⟨⟨Z719,(R Z4725 u124 124),Z719,Z719⟩,⟨(R u32 Z1557 32),Z5701,(R u32 Z1557 32),(R u32 Z1557 32)⟩,⟨(R u53 Z2754 53),(R Z6842 u30 30),(R u53 Z2754 53),(R u53 Z2754 53)⟩,⟨Z3737,Z7334,Z3737,Z3737⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),(R Z4112 u124 124),(R Z7476 u47 47),(R u65 Z28 65)⟩,⟨(R u68 Z1006 68),(R Z5055 u124 124),(R u68 Z1006 68),(R u68 Z1006 68)⟩,⟨Z1939,Z5962,Z1939,Z1939⟩,⟨(R u57 Z2947 57),(R Z6988 u110 110),(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨Z301,Z4398,Z7653,Z301⟩,⟨Z1169,Z5338,Z1169,Z1169⟩,⟨(R Z2321 u47 47),Z6326,(R Z2321 u47 47),(R Z2321 u47 47)⟩,⟨(R u112 Z3293 112),(R Z7118 u30 30),(R u112 Z3293 112),(R u112 Z3293 112)⟩⟩,⟨⟨(R u4 Z554 4),(R Z4616 u107 107),(R Z7778 u110 110),(R u4 Z554 4)⟩,⟨(R u91 Z1379 91),(R Z5557 u107 107),(R u91 Z1379 91),(R u91 Z1379 91)⟩,⟨Z2668,(R Z6728 u47 47),Z2668,Z2668⟩,⟨Z3536,Z7230,Z3536,Z3536⟩⟩,⟨⟨Z749,Z4933,Z749,Z749⟩,⟨Z1599,(R Z5731 u103 103),Z1599,Z1599⟩,⟨Z2806,Z6886,Z2806,Z2806⟩,⟨Z3787,Z7368,Z3787,Z3787⟩⟩⟩,⟨⟨⟨Z88,Z4224,Z7520,Z88⟩,⟨(R u117 (R u86 Z1058 86) 117),Z5229,(R u117 (R u86 Z1058 86) 117),(R u117 (R u86 Z1058 86) 117)⟩,⟨Z2000,Z6050,Z2000,Z2000⟩,⟨(R u57 Z3010 57),(R Z7013 u47 47),(R u57 Z3010 57),(R u57 Z3010 57)⟩⟩,⟨⟨(R u4 Z341 4),(R Z4477 u107 107),(R Z7677 u64 64),(R u4 Z341 4)⟩,⟨(R u86 Z1209 86),(R (R Z5370 u103 103) u124 124),(R u86 Z1209 86),(R u86 Z1209 86)⟩,⟨(R u112 (R u108 Z2486 108) 112),Z6422,(R u112 (R u108 Z2486 108) 112),(R u112 (R u108 Z2486 108) 112)⟩,⟨Z3351,Z7146,Z3351,Z3351⟩⟩,⟨⟨(R u78 Z631 78),Z4673,(R Z7802 u64 64),(R u78 Z631 78)⟩,⟨(R u32 Z1413 32),(R Z5581 u124 124),(R u32 Z1413 32),(R u32 Z1413 32)⟩,⟨(R Z2715 u100 100),(R Z6763 u64 64),(R Z2715 u100 100),(R Z2715 u100 100)⟩,⟨Z3595,(R (R Z7256 u30 30) u64 64),Z3595,Z3595⟩⟩,⟨⟨(R u1 Z825 1),Z4971,(R u1 Z825 1),(R u1 Z825 1)⟩,⟨(R u65 Z1698 65),(R Z5803 u107 107),(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨(R u117 Z2847 117),(R Z6913 u110 110),(R u117 Z2847 117),(R u117 Z2847 117)⟩,⟨Z3837,Z7403,Z3837,Z3837⟩⟩⟩,⟨⟨⟨(R u4 Z157 4),Z4260,(R (R Z7565 u47 47) u64 64),(R u4 Z157 4)⟩,⟨(R u86 Z1118 86),(R (R Z5265 u103 103) u124 124),(R u86 Z1118 86),(R u86 Z1118 86)⟩,⟨(R u112 Z2071 112),Z6118,(R u112 Z2071 112),(R u112 Z2071 112)⟩,⟨(R u121 (R u117 Z3142 117) 121),Z7041,(R u121 (R u117 Z3142 117) 121),(R u121 (R u117 Z3142 117) 121)⟩⟩,⟨⟨Z384,Z4505,(R Z7704 u64 64),Z384⟩,⟨(R u121 (R u91 Z1274 91) 121),Z5406,(R u121 (R u91 Z1274 91) 121),(R u121 (R u91 Z1274 91) 121)⟩,⟨(R u121 (R u117 Z2544 117) 121),(R Z6530 u64 64),(R u121 (R u117 Z2544 117) 121),(R u121 (R u117 Z2544 117) 121)⟩,⟨Z3390,Z7180,Z3390,Z3390⟩⟩,⟨⟨(R u78 Z692 78),Z4701,(R Z7838 u110 110),(R u78 Z692 78)⟩,⟨Z1496,(R Z5676 u107 107),Z1496,Z1496⟩,⟨(R u117 Z2737 117),Z6804,(R u117 Z2737 117),(R u117 Z2737 117)⟩,⟨Z3682,(R (R Z7289 u64 64) u110 110),Z3682,Z3682⟩⟩,⟨⟨(R u86 Z901 86),(R (R Z5003 u103 103) u107 107),(R u86 Z901 86),(R u86 Z901 86)⟩,⟨Z1776,Z5827,Z1776,Z1776⟩,⟨Z2904,(R Z6936 u30 30),Z2904,Z2904⟩,⟨Z3878,Z7432,Z3878,Z3878⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),(R Z4077 u103 103),(R Z7460 u64 64),(R u1 Z14 1)⟩,⟨(R u4 Z976 4),Z5043,(R u4 Z976 4),(R u4 Z976 4)⟩,⟨(R u53 Z1888 53),(R Z5863 u124 124),(R u53 Z1888 53),(R u53 Z1888 53)⟩,⟨(R u121 Z2933 121),(R Z6972 u30 30),(R u121 Z2933 121),(R u121 Z2933 121)⟩⟩,⟨⟨(R (R Z249 u14 14) u22 22),(R Z4304 u124 124),Z7634,(R (R Z249 u14 14) u22 22)⟩,⟨Z1146,Z5309,Z1146,Z1146⟩,⟨(R u106 Z2182 106),Z6238,(R u106 Z2182 106),(R u106 Z2182 106)⟩,⟨Z3243,Z7089,Z3243,Z3243⟩⟩,⟨⟨(R u106 (R u78 Z473 78) 106),(R Z4550 u103 103),(R (R Z7745 u30 30) u47 47),(R u106 (R u78 Z473 78) 106)⟩,⟨Z1337,Z5531,Z1337,Z1337⟩,⟨Z2623,(R (R Z6698 u64 64) u110 110),Z2623,Z2623⟩,⟨Z3472,Z7204,Z3472,Z3472⟩⟩,⟨⟨(R Z731 u47 47),Z4729,(R Z731 u47 47),(R Z731 u47 47)⟩,⟨Z1567,(R Z5705 u124 124),Z1567,Z1567⟩,⟨(R u53 Z2759 53),Z6857,(R u53 Z2759 53),(R u53 Z2759 53)⟩,⟨Z3743,Z7341,Z3743,Z3743⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z4120,(R Z7484 u110 110),(R u65 Z32 65)⟩,⟨(R u68 Z1013 68),(R Z5197 u103 103),(R u68 Z1013 68),(R u68 Z1013 68)⟩,⟨Z1949,Z5982,Z1949,Z1949⟩,⟨(R u57 Z2953 57),(R Z6995 u30 30),(R u57 Z2953 57),(R u57 Z2953 57)⟩⟩,⟨⟨Z309,Z4404,(R Z7659 u64 64),Z309⟩,⟨Z1177,Z5355,Z1177,Z1177⟩,⟨(R Z2344 u110 110),Z6342,(R Z2344 u110 110),(R Z2344 u110 110)⟩,⟨Z3317,(R Z7125 u47 47),Z3317,Z3317⟩⟩,⟨⟨Z599,Z4629,(R Z7784 u47 47),Z599⟩,⟨(R u91 Z1386 91),(R Z5563 u124 124),(R u91 Z1386 91),(R u91 Z1386 91)⟩,⟨Z2674,Z6736,Z2674,Z2674⟩,⟨Z3547,Z7236,Z3547,Z3547⟩⟩,⟨⟨Z753,Z4938,Z753,Z753⟩,⟨(R u32 Z1614 32),(R Z5745 u103 103),(R u32 Z1614 32),(R u32 Z1614 32)⟩,⟨(R u53 Z2810 53),Z6899,(R u53 Z2810 53),(R u53 Z2810 53)⟩,⟨Z3803,(R Z7382 u64 64),Z3803,Z3803⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z92 1) 4),Z4236,(R (R Z7530 u30 30) u64 64),(R u4 (R u1 Z92 1) 4)⟩,⟨(R u117 Z1065 117),Z5233,(R u117 Z1065 117),(R u117 Z1065 117)⟩,⟨Z2031,Z6065,Z2031,Z2031⟩,⟨(R u121 (R u91 Z3038 91) 121),(R Z7021 u64 64),(R u121 (R u91 Z3038 91) 121),(R u121 (R u91 Z3038 91) 121)⟩⟩,⟨⟨(R u4 Z351 4),Z4490,(R (R Z7686 u47 47) u64 64),(R u4 Z351 4)⟩,⟨Z1218,(R Z5386 u107 107),Z1218,Z1218⟩,⟨(R u112 Z2490 112),(R Z6446 u64 64),(R u112 Z2490 112),(R u112 Z2490 112)⟩,⟨Z3357,(R Z7157 u64 64),Z3357,Z3357⟩⟩,⟨⟨(R u78 Z635 78),Z4680,(R (R Z7814 u64 64) u110 110),(R u78 Z635 78)⟩,⟨Z1447,(R Z5585 u124 124),Z1447,Z1447⟩,⟨(R u53 Z2721 53),Z6782,(R u53 Z2721 53),(R u53 Z2721 53)⟩,⟨Z3615,(R Z7264 u64 64),Z3615,Z3615⟩⟩,⟨⟨(R u65 Z851 65),(R Z4976 u124 124),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨(R Z1734 u42 42),(R Z5807 u107 107),(R Z1734 u42 42),(R Z1734 u42 42)⟩,⟨Z2878,Z6917,Z2878,Z2878⟩,⟨Z3858,(R Z7408 u47 47),Z3858,Z3858⟩⟩⟩,⟨⟨⟨(R u68 Z164 68),Z4268,(R Z7575 u47 47),(R u68 Z164 68)⟩,⟨(R u86 Z1122 86),(R Z5281 u107 107),(R u86 Z1122 86),(R u86 Z1122 86)⟩,⟨(R u57 Z2095 57),Z6134,(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨Z3175,(R Z7050 u47 47),Z3175,Z3175⟩⟩,⟨⟨(R u1 Z396 1),Z4510,(R Z7711 u64 64),(R u1 Z396 1)⟩,⟨(R u121 Z1280 121),Z5410,(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨Z2575,(R Z6562 u30 30),Z2575,Z2575⟩,⟨Z3417,Z7186,Z3417,Z3417⟩⟩,⟨⟨(R (R u78 Z702 78) u110 110),(R Z4709 u124 124),(R Z7842 u64 64),(R (R u78 Z702 78) u110 110)⟩,⟨(R u86 Z1531 86),Z5681,(R u86 Z1531 86),(R u86 Z1531 86)⟩,⟨(R u117 Z2741 117),Z6821,(R u117 Z2741 117),(R u117 Z2741 117)⟩,⟨Z3688,Z7295,Z3688,Z3688⟩⟩,⟨⟨Z917,(R Z5008 u103 103),Z917,Z917⟩,⟨(R (R (R Z1813 u100 100) u103 103) u107 107),Z5831,(R (R (R Z1813 u100 100) u103 103) u107 107),(R (R (R Z1813 u100 100) u103 103) u107 107)⟩,⟨Z2909,Z6940,Z2909,Z2909⟩,⟨Z3882,Z7437,Z3882,Z3882⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z4089,(R Z7465 u47 47),(R u65 Z20 65)⟩,⟨(R u4 Z984 4),Z5047,(R u4 Z984 4),(R u4 Z984 4)⟩,⟨(R u117 Z1907 117),(R Z5867 u124 124),(R u117 Z1907 117),(R u117 Z1907 117)⟩,⟨(R u121 Z2937 121),Z6976,(R u121 Z2937 121),(R u121 Z2937 121)⟩⟩,⟨⟨(R u86 (R u78 Z262 78) 86),Z4308,(R Z7640 u47 47),(R u86 (R u78 Z262 78) 86)⟩,⟨Z1155,Z5328,Z1155,Z1155⟩,⟨(R (R Z2212 u44 44) u47 47),Z6270,(R (R Z2212 u44 44) u47 47),(R (R Z2212 u44 44) u47 47)⟩,⟨Z3247,Z7107,Z3247,Z3247⟩⟩,⟨⟨Z506,(R Z4600 u107 107),(R (R Z7756 u30 30) u47 47),Z506⟩,⟨(R u91 Z1368 91),(R Z5538 u103 103),(R u91 Z1368 91),(R u91 Z1368 91)⟩,⟨Z2649,(R (R Z6708 u47 47) u64 64),Z2649,Z2649⟩,⟨Z3491,Z7213,Z3491,Z3491⟩⟩,⟨⟨Z741,Z4921,Z741,Z741⟩,⟨(R u91 Z1590 91),(R (R Z5721 u103 103) u107 107),(R u91 Z1590 91),(R u91 Z1590 91)⟩,⟨(R u117 Z2782 117),(R Z6868 u64 64),(R u117 Z2782 117),(R u117 Z2782 117)⟩,⟨Z3756,Z7345,Z3756,Z3756⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z36 1) 4),Z4200,(R Z7488 u64 64),(R u4 (R u1 Z36 1) 4)⟩,⟨Z1023,Z5204,Z1023,Z1023⟩,⟨(R Z1971 u110 110),Z6006,(R Z1971 u110 110),(R Z1971 u110 110)⟩,⟨(R u121 Z2979 121),(R (R Z7000 u30 30) u64 64),(R u121 Z2979 121),(R u121 Z2979 121)⟩⟩,⟨⟨(R Z329 u103 103),(R Z4410 u124 124),Z7665,(R Z329 u103 103)⟩,⟨Z1181,(R Z5360 u124 124),Z1181,Z1181⟩,⟨(R (R (R Z2370 u14 14) u42 42) u48 48),Z6377,(R (R (R Z2370 u14 14) u42 42) u48 48),(R (R (R Z2370 u14 14) u42 42) u48 48)⟩,⟨Z3323,(R (R Z7134 u30 30) u47 47),Z3323,Z3323⟩⟩,⟨⟨Z615,Z4635,(R Z7792 u110 110),Z615⟩,⟨(R u91 Z1390 91),Z5573,(R u91 Z1390 91),(R u91 Z1390 91)⟩,⟨Z2679,Z6748,Z2679,Z2679⟩,⟨Z3570,Z7242,Z3570,Z3570⟩⟩,⟨⟨Z758,Z4944,Z758,Z758⟩,⟨(R (R u32 (R Z1630 u30 30) 32) u64 64),(R Z5749 u103 103),(R (R u32 (R Z1630 u30 30) 32) u64 64),(R (R u32 (R Z1630 u30 30) 32) u64 64)⟩,⟨(R u53 Z2820 53),Z6903,(R u53 Z2820 53),(R u53 Z2820 53)⟩,⟨Z3827,(R (R Z7392 u47 47) u110 110),Z3827,Z3827⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z118 65) 68),(R Z4244 u124 124),(R Z7545 u64 64),(R u68 (R u65 Z118 65) 68)⟩,⟨(R u86 Z1105 86),Z5254,(R u86 Z1105 86),(R u86 Z1105 86)⟩,⟨Z2040,(R Z6089 u47 47),Z2040,Z2040⟩,⟨(R (R Z3075 u44 44) u64 64),(R (R Z7031 u47 47) u110 110),(R (R Z3075 u44 44) u64 64),(R (R Z3075 u44 44) u64 64)⟩⟩,⟨⟨(R u68 Z365 68),Z4497,(R (R Z7693 u30 30) u110 110),(R u68 Z365 68)⟩,⟨Z1235,Z5391,Z1235,Z1235⟩,⟨(R u112 Z2500 112),Z6486,(R u112 Z2500 112),(R u112 Z2500 112)⟩,⟨Z3375,(R Z7170 u47 47),Z3375,Z3375⟩⟩,⟨⟨(R u78 Z679 78),Z4686,Z7821,(R u78 Z679 78)⟩,⟨(R Z1470 u30 30),(R Z5658 u103 103),(R Z1470 u30 30),(R Z1470 u30 30)⟩,⟨(R u53 Z2725 53),Z6787,(R u53 Z2725 53),(R u53 Z2725 53)⟩,⟨Z3633,Z7276,Z3633,Z3633⟩⟩,⟨⟨(R Z885 u22 22),(R Z4993 u107 107),(R Z885 u22 22),(R Z885 u22 22)⟩,⟨(R u106 Z1743 106),(R (R Z5811 u107 107) u124 124),(R u106 Z1743 106),(R u106 Z1743 106)⟩,⟨(R Z2884 u64 64),Z6925,(R Z2884 u64 64),(R Z2884 u64 64)⟩,⟨Z3864,Z7421,Z3864,Z3864⟩⟩⟩,⟨⟨⟨Z175,Z4284,(R Z7587 u64 64),Z175⟩,⟨(R u86 Z1126 86),Z5288,(R u86 Z1126 86),(R u86 Z1126 86)⟩,⟨(R u57 Z2102 57),(R Z6154 u110 110),(R u57 Z2102 57),(R u57 Z2102 57)⟩,⟨(R (R Z3182 u30 30) u64 64),Z7071,(R (R Z3182 u30 30) u64 64),(R (R Z3182 u30 30) u64 64)⟩⟩,⟨⟨(R u65 Z424 65),(R Z4524 u103 103),Z7721,(R u65 Z424 65)⟩,⟨(R Z1310 u30 30),Z5414,(R Z1310 u30 30),(R Z1310 u30 30)⟩,⟨Z2585,Z6606,Z2585,Z2585⟩,⟨Z3424,Z7190,Z3424,Z3424⟩⟩,⟨⟨Z706,Z4716,Z706,Z706⟩,⟨(R u78 Z1536 78),Z5693,(R u78 Z1536 78),(R u78 Z1536 78)⟩,⟨(R u117 Z2745 117),Z6827,(R u117 Z2745 117),(R u117 Z2745 117)⟩,⟨Z3692,Z7300,Z3692,Z3692⟩⟩,⟨⟨(R Z943 u27 27),(R Z5021 u107 107),(R Z943 u27 27),(R Z943 u27 27)⟩,⟨(R (R Z1817 u103 103) u107 107),(R Z5835 u124 124),(R (R Z1817 u103 103) u107 107),(R (R Z1817 u103 103) u107 107)⟩,⟨(R u57 Z2916 57),(R Z6945 u64 64),(R u57 Z2916 57),(R u57 Z2916 57)⟩,⟨Z3886,Z7442,Z3886,Z3886⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z4100,(R Z7471 u47 47),(R u65 Z24 65)⟩,⟨(R u4 Z990 4),(R Z5051 u124 124),(R u4 Z990 4),(R u4 Z990 4)⟩,⟨Z1924,Z5871,Z1924,Z1924⟩,⟨(R u121 Z2943 121),(R Z6981 u64 64),(R u121 Z2943 121),(R u121 Z2943 121)⟩⟩,⟨⟨Z281,Z4376,(R Z7646 u30 30),Z281⟩,⟨Z1161,Z5334,Z1161,Z1161⟩,⟨(R Z2316 u47 47),Z6306,(R Z2316 u47 47),(R Z2316 u47 47)⟩,⟨Z3259,Z7112,Z3259,Z3259⟩⟩,⟨⟨(R u91 Z531 91),(R (R Z4609 u107 107) u124 124),(R (R Z7766 u30 30) u47 47),(R u91 Z531 91)⟩,⟨(R u91 Z1374 91),(R Z5551 u107 107),(R u91 Z1374 91),(R u91 Z1374 91)⟩,⟨Z2662,Z6715,Z2662,Z2662⟩,⟨Z3500,(R Z7226 u64 64),Z3500,Z3500⟩⟩,⟨⟨Z745,(R Z4928 u107 107),Z745,Z745⟩,⟨Z1595,(R Z5727 u103 103),Z1595,Z1595⟩,⟨(R u117 (R u86 Z2786 86) 117),(R (R Z6880 u64 64) u110 110),(R u117 (R u86 Z2786 86) 117),(R u117 (R u86 Z2786 86) 117)⟩,⟨Z3778,(R Z7352 u64 64),Z3778,Z3778⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z62 65) 68),(R Z4210 u103 103),Z7506,(R u68 (R u65 Z62 65) 68)⟩,⟨(R u53 Z1041 53),Z5223,(R u53 Z1041 53),(R u53 Z1041 53)⟩,⟨(R Z1976 u110 110),Z6030,(R Z1976 u110 110),(R Z1976 u110 110)⟩,⟨Z2999,(R Z7006 u47 47),Z2999,Z2999⟩⟩,⟨⟨Z334,Z4418,(R Z7672 u64 64),Z334⟩,⟨(R u32 Z1191 32),(R Z5365 u103 103),(R u32 Z1191 32),(R u32 Z1191 32)⟩,⟨(R u112 Z2437 112),Z6394,(R u112 Z2437 112),(R u112 Z2437 112)⟩,⟨Z3335,Z7139,Z3335,Z3335⟩⟩,⟨⟨(R u78 Z626 78),(R Z4640 u124 124),(R Z7796 u64 64),(R u78 Z626 78)⟩,⟨Z1394,Z5577,Z1394,Z1394⟩,⟨Z2696,Z6753,Z2696,Z2696⟩,⟨Z3589,(R Z7247 u64 64),Z3589,Z3589⟩⟩,⟨⟨(R u112 (R u78 Z788 78) 112),Z4951,(R u112 (R u78 Z788 78) 112),(R u112 (R u78 Z788 78) 112)⟩,⟨(R u1 Z1663 1),(R Z5792 u107 107),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R u117 Z2834 117),Z6908,(R u117 Z2834 117),(R u117 Z2834 117)⟩,⟨Z3831,(R Z7397 u64 64),Z3831,Z3831⟩⟩⟩,⟨⟨⟨(R u4 Z152 4),Z4248,(R Z7554 u47 47),(R u4 Z152 4)⟩,⟨(R u86 Z1113 86),(R (R Z5259 u103 103) u107 107),(R u86 Z1113 86),(R u86 Z1113 86)⟩,⟨Z2053,Z6102,Z2053,Z2053⟩,⟨(R u57 (R u53 Z3116 53) 57),(R Z7036 u64 64),(R u57 (R u53 Z3116 53) 57),(R u57 (R u53 Z3116 53) 57)⟩⟩,⟨⟨(R u68 Z372 68),(R Z4501 u124 124),Z7699,(R u68 Z372 68)⟩,⟨(R u121 (R u91 Z1265 91) 121),Z5396,(R u121 (R u91 Z1265 91) 121),(R u121 (R u91 Z1265 91) 121)⟩,⟨(R u57 (R u53 Z2518 53) 57),Z6506,(R u57 (R u53 Z2518 53) 57),(R u57 (R u53 Z2518 53) 57)⟩,⟨Z3382,Z7174,Z3382,Z3382⟩⟩,⟨⟨(R u78 Z684 78),Z4693,(R Z7830 u47 47),(R u78 Z684 78)⟩,⟨Z1474,(R Z5662 u103 103),Z1474,Z1474⟩,⟨(R u53 Z2731 53),(R Z6792 u64 64),(R u53 Z2731 53),(R u53 Z2731 53)⟩,⟨Z3647,Z7281,Z3647,Z3647⟩⟩,⟨⟨(R Z890 u22 22),Z4998,(R Z890 u22 22),(R Z890 u22 22)⟩,⟨(R Z1761 u100 100),(R (R Z5815 u107 107) u124 124),(R Z1761 u100 100),(R Z1761 u100 100)⟩,⟨Z2897,(R Z6931 u64 64),Z2897,Z2897⟩,⟨Z3874,Z7427,Z3874,Z3874⟩⟩⟩,⟨⟨⟨(R u1 Z193 1),Z4293,Z7612,(R u1 Z193 1)⟩,⟨Z1130,Z5299,Z1130,Z1130⟩,⟨(R u121 Z2126 121),Z6170,(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨(R Z3208 u110 110),Z7076,(R Z3208 u110 110),(R Z3208 u110 110)⟩⟩,⟨⟨(R u65 Z431 65),(R Z4536 u103 103),(R Z7730 u47 47),(R u65 Z431 65)⟩,⟨Z1316,(R Z5521 u103 103),Z1316,Z1316⟩,⟨Z2602,Z6630,Z2602,Z2602⟩,⟨Z3441,Z7194,Z3441,Z3441⟩⟩,⟨⟨Z711,Z4720,Z711,Z711⟩,⟨(R u86 (R u78 Z1546 78) 86),Z5697,(R u86 (R u78 Z1546 78) 86),(R u86 (R u78 Z1546 78) 86)⟩,⟨(R u117 Z2750 117),Z6833,(R u117 Z2750 117),(R u117 Z2750 117)⟩,⟨Z3721,Z7314,Z3721,Z3721⟩⟩,⟨⟨(R u91 Z952 91),(R Z5028 u107 107),(R u91 Z952 91),(R u91 Z952 91)⟩,⟨(R u4 Z1831 4),Z5855,(R u4 Z1831 4),(R u4 Z1831 4)⟩,⟨(R u57 Z2921 57),Z6957,(R u57 Z2921 57),(R u57 Z2921 57)⟩,⟨Z3954,(R (R Z7449 u30 30) u110 110),Z3954,Z3954⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p32680 ok32680)
