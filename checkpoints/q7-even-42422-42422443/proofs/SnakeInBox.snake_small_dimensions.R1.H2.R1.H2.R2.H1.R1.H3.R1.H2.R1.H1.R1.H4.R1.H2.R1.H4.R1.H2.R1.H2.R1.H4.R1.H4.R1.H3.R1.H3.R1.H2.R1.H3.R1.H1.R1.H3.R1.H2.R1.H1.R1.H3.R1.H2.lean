import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H2_R1_H3_R1_H1_R1_H3_R1_H2_R1_H1_R1_H3_R1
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
private def s29530 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 100064618266629) (lf 90117) (lf 90117)) (node (lf 1384489) (lf 8043591159733843034158) (lf 1384489) (lf 1384489)) (node (lf 62127843418129) (lf 124806381305888) (lf 62127843418129) (lf 62127843418129)) (node (lf 1657386792527724592) (lf 999881586956828694) (lf 1657386792527724592) (lf 1657386792527724592))) (node (node (lf 1646737) (lf 98961684070407) (lf 1646737) (lf 1646737)) (node (lf 450611) (lf 9298239976024551850036) (lf 450611) (lf 450611)) (node (lf 9076798002144061571270) (lf 1022424880169648188) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 1693419988264353848) (lf 122052099375136) (lf 1693419988264353848) (lf 1693419988264353848))) (node (node (lf 14161207443) (lf 136348502523988) (lf 14161207443) (lf 14161207443)) (node (lf 4228276251) (lf 1135024762163740756) (lf 4228276251) (lf 4228276251)) (node (lf 123710025195735) (lf 990868890009731084) (lf 123710025195735) (lf 123710025195735)) (node (lf 3244321) (lf 107763280150566) (lf 3244321) (lf 3244321))) (node (node (lf 10403111055) (lf 136351119769646) (lf 10403111055) (lf 10403111055)) (node (lf 1646665) (lf 124803965452300) (lf 1646665) (lf 1646665)) (node (lf 108807456308923179341512744) (lf 8117459183229922230286) (lf 108807456308923179341512744) (lf 108807456308923179341512744)) (node (lf 3227993) (lf 127555966140476) (lf 3227993) (lf 3227993)))) (node (node (node (lf 1597575) (lf 14362001413) (lf 1597575) (lf 1597575)) (node (lf 15637815465) (lf 1080959575597416494) (lf 15637815465) (lf 15637815465)) (node (lf 5839167571) (lf 1022413883442593828) (lf 5839167571) (lf 5839167571)) (node (lf 974899) (lf 114359276273686) (lf 974899) (lf 974899))) (node (node (lf 11476787339) (lf 963870381587218437) (lf 11476787339) (lf 11476787339)) (node (lf 11363446580124630417428) (lf 1008926175512969270) (lf 11363446580124630417428) (lf 11363446580124630417428)) (node (lf 136903762043033) (lf 16845881406) (lf 136903762043033) (lf 136903762043033)) (node (lf 1711436585126035516) (lf 14496235552) (lf 1711436585126035516) (lf 1711436585126035516))) (node (node (lf 12282175639) (lf 1135024762163740677) (lf 12282175639) (lf 12282175639)) (node (lf 516151) (lf 1117019159478976596) (lf 516151) (lf 516151)) (node (lf 843875) (lf 8191210129628363997196) (lf 843875) (lf 843875)) (node (lf 3309873) (lf 7969876242132420296752) (lf 3309873) (lf 3309873))) (node (node (lf 158331889188880) (lf 15033876534) (lf 158331889188880) (lf 158331889188880)) (node (lf 14564270277) (lf 1130512367651176462) (lf 14564270277) (lf 14564270277)) (node (lf 9150666052579048063176) (lf 855765297221861396) (lf 9150666052579048063176) (lf 9150666052579048063176)) (node (lf 3506533) (lf 8560181070686570725444) (lf 3506533) (lf 3506533)))) (node (node (node (lf 1105927) (lf 16107217008) (lf 1105927) (lf 1105927)) (node (lf 97318524510375) (lf 7527091336166825705524) (lf 97318524510375) (lf 97318524510375)) (node (lf 51133264076821) (lf 1022425978204897318) (lf 51133264076821) (lf 51133264076821)) (node (lf 1859763) (lf 103364428267546) (lf 1859763) (lf 1859763))) (node (node (lf 783705509597364358) (lf 963882479503720524) (lf 783705509597364358) (lf 783705509597364358)) (node (lf 31339772698647) (lf 1035940071327039564) (lf 31339772698647) (lf 31339772698647)) (node (lf 12765570287955624935450) (lf 990910671921840216) (lf 12765570287955624935450) (lf 12765570287955624935450)) (node (lf 3326211) (lf 936838887815708708) (lf 3326211) (lf 3326211))) (node (node (lf 5973155865) (lf 125359359058020) (lf 5973155865) (lf 5973155865)) (node (lf 5033730115) (lf 9298239994716249522262) (lf 5033730115) (lf 5033730115)) (node (lf 128108474179749) (lf 666610812324053006) (lf 128108474179749) (lf 128108474179749)) (node (lf 3473723) (lf 12751192120) (lf 3473723) (lf 3473723))) (node (node (lf 1351717) (lf 15301640276) (lf 1351717) (lf 1351717)) (node (lf 51132727140421) (lf 1022431474555158548) (lf 51132727140421) (lf 51132727140421)) (node (lf 1941707) (lf 891794094777892884) (lf 1941707) (lf 1941707)) (node (lf 3441009) (lf 120959567364166) (lf 3441009) (lf 3441009)))) (node (node (node (lf 598021) (lf 963865986695086126) (lf 598021) (lf 598021)) (node (lf 8781505959783715618958) (lf 8855401024664405458996) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 103367511432038939215151174) (lf 15235153968) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 974935) (lf 999889283538255904) (lf 974935) (lf 974935))) (node (node (lf 14026940557) (lf 117653516222469) (lf 14026940557) (lf 14026940557)) (node (lf 66524279136309) (lf 1080987069562355788) (lf 66524279136309) (lf 66524279136309)) (node (lf 123709890977997) (lf 7674485122781442850828) (lf 123709890977997) (lf 123709890977997)) (node (lf 3195157) (lf 8560280132286187012132) (lf 3195157) (lf 3195157))) (node (node (lf 10403094669) (lf 1117019160351539302) (lf 10403094669) (lf 10403094669)) (node (lf 918844288368394372) (lf 1080990369439416422) (lf 918844288368394372) (lf 918844288368394372)) (node (lf 135805189808295) (lf 990869989521358862) (lf 135805189808295) (lf 135805189808295)) (node (lf 3440975) (lf 14764703800) (lf 3440975) (lf 3440975))) (node (node (lf 88858040197222780681601030) (lf 138553095848026) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 8707800064226900869260) (lf 1022438071759241238) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 7315693645) (lf 7674737328758622568468) (lf 7315693645) (lf 7315693645)) (lf 3375485)))) (node (node (node (node (lf 548871) (lf 11678031918) (lf 548871) (lf 548871)) (node (lf 7046766631) (lf 1008906383766503470) (lf 7046766631) (lf 7046766631)) (node (lf 132506252353741) (lf 124807723647008) (lf 132506252353741) (lf 132506252353741)) (node (lf 132507057856721) (lf 8117315072439892623382) (lf 132507057856721) (lf 132507057856721))) (node (node (lf 7379454317793767374980) (lf 1026919680013271092) (lf 7379454317793767374980) (lf 7379454317793767374980)) (node (lf 12282388643) (lf 8855355989767643299894) (lf 12282388643) (lf 12282388643)) (node (lf 9076798002144061472918) (lf 1022439173821022268) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 136905708437736) (lf 12616957984) (lf 136905708437736) (lf 136905708437736))) (node (node (lf 10182981044251920580612) (lf 138547525812308) (lf 10182981044251920580612) (lf 10182981044251920580612)) (node (lf 1414164371881672730) (lf 1080983764853276756) (lf 1414164371881672730) (lf 1414164371881672730)) (node (lf 123160269373654) (lf 90169349013516) (lf 123160269373654) (lf 123160269373654)) (node (lf 3227941) (lf 118758396592166) (lf 3227941) (lf 3227941))) (node (node (lf 14966546575) (lf 12080283700) (lf 14966546575) (lf 14966546575)) (node (lf 7047028807) (lf 1022431474018287628) (lf 7047028807) (lf 7047028807)) (node (lf 136904835916005) (lf 118756785979406) (lf 136904835916005) (lf 136904835916005)) (node (lf 3391835) (lf 107764890763326) (lf 3391835) (lf 3391835)))) (node (node (node (lf 1335443) (lf 14630838362) (lf 1335443) (lf 1335443)) (node (lf 352267) (lf 9298122879135705120814) (lf 352267) (lf 352267)) (node (lf 6107586627) (lf 1130511269615927332) (lf 6107586627) (lf 6107586627)) (node (lf 2023669) (lf 122055857782806) (lf 2023669) (lf 2023669))) (node (node (lf 7453250302387237781643) (lf 981884780365135879) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 99517816152213) (lf 9150566945342316298294) (lf 99517816152213) (lf 99517816152213)) (node (lf 1008925627905540248) (lf 16845930564) (lf 1008925627905540248) (lf 1008925627905540248)) (node (lf 1139548161054572732) (lf 15570108448) (lf 1139548161054572732) (lf 1139548161054572732))) (node (node (lf 14429905047) (lf 1026940568519524357) (lf 14429905047) (lf 14429905047)) (node (lf 1564855) (lf 1135043453861691476) (lf 1564855) (lf 1564855)) (node (lf 1892579) (lf 8191237151226128269324) (lf 1892579) (lf 1892579)) (node (lf 3522869) (lf 8117504237917893689392) (lf 3522869) (lf 3522869))) (node (node (lf 158331889188880) (lf 138550679928886) (lf 158331889188880) (lf 158331889188880)) (node (lf 15638143177) (lf 1130525561790906382) (lf 15638143177) (lf 15638143177)) (node (lf 9150666052579047833768) (lf 999880487445200916) (lf 9150666052579047833768) (lf 9150666052579047833768)) (node (lf 3424615) (lf 114362363281476) (lf 3424615) (lf 3424615)))) (node (node (node (lf 581639) (lf 16912449541) (lf 581639) (lf 581639)) (node (lf 97318524477583) (lf 8486322028001467220020) (lf 97318524477583) (lf 97318524477583)) (node (lf 12544200349672429731860) (lf 1022438072832983078) (lf 12544200349672429731860) (lf 12544200349672429731860)) (node (lf 16712114405) (lf 108861986488346) (lf 16712114405) (lf 16712114405))) (node (node (lf 3288473615) (lf 123158993141765) (lf 3288473615) (lf 3288473615)) (node (lf 93696104730989123407855638) (lf 8043744298613848326220) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 122610245001371) (lf 14496325720) (lf 122610245001371) (lf 122610245001371)) (node (lf 3178761) (lf 103365099356196) (lf 3178761) (lf 3178761))) (node (node (lf 118757524684948) (lf 138553498501127) (lf 118757524684948) (lf 118757524684948)) (node (lf 14161584323) (lf 1080987070501879898) (lf 14161584323) (lf 14161584323)) (node (lf 8707908163813707907236) (lf 81373390077966) (lf 8707908163813707907236) (lf 8707908163813707907236)) (node (lf 3309885) (lf 13153894456) (lf 3309885) (lf 3309885))) (node (node (lf 125906229436579) (lf 16912449620) (lf 125906229436579) (lf 125906229436579)) (node (lf 100344827939109294114947140) (lf 1130525562193559572) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 1958091) (lf 9932570644) (lf 1958091) (lf 1958091)) (node (lf 3391859) (lf 118761215164496) (lf 3391859) (lf 3391859)))) (node (node (node (lf 598057) (lf 981880385338818606) (lf 598057) (lf 598057)) (node (lf 1369121227842846736) (lf 9298140896832749518900) (lf 1369121227842846736) (lf 1369121227842846736)) (node (lf 122610110882003) (lf 124807723647032) (lf 122610110882003) (lf 122610110882003)) (node (lf 7986667575) (lf 891803990382395424) (lf 7986667575) (lf 7986667575))) (node (node (lf 1543675923) (lf 15033073671) (lf 1543675923) (lf 1543675923)) (node (lf 66524279119897) (lf 9150611993433217990732) (lf 66524279119897) (lf 66524279119897)) (node (lf 14832853197) (lf 6051198665889813790732) (lf 14832853197) (lf 14832853197)) (node (lf 3326229) (lf 792724797640802342) (lf 3326229) (lf 3326229))) (node (node (lf 14832328845) (lf 1135039056553410672) (lf 14832328845) (lf 14832328845)) (node (lf 1026932878649892996) (lf 9298240002412830916708) (lf 1026932878649892996) (lf 1026932878649892996)) (node (lf 9076843046387410583718) (lf 8191093037137563779086) (lf 9076843046387410583718) (lf 9076843046387410583718)) (node (lf 3260753) (lf 104466221613116) (lf 3260753) (lf 3260753))) (node (node (lf 100617059377319) (lf 16644833400) (lf 100617059377319) (lf 100617059377319)) (node (lf 5436432399) (lf 16845553686) (lf 5436432399) (lf 5436432399)) (node (lf 16175177933) (lf 8191291198819703324692) (lf 16175177933) (lf 16175177933)) (lf 3473789)))) (node (node (node (node (lf 286739) (lf 12214902838) (lf 286739) (lf 286739)) (node (lf 3825606697) (lf 8043699246124900122670) (lf 3825606697) (lf 3825606697)) (node (lf 132506252353681) (lf 124809334456352) (lf 132506252353681) (lf 132506252353681)) (node (lf 1085498367919587536) (lf 990874387568066582) (lf 1085498367919587536) (lf 1085498367919587536))) (node (node (lf 2885787659) (lf 1116991672560844852) (lf 2885787659) (lf 2885787659)) (node (lf 31339638579237) (lf 123157516812342) (lf 31339638579237) (lf 31339638579237)) (node (lf 66526426865689) (lf 936853182742134846) (lf 66526426865689) (lf 66526426865689)) (node (lf 136905574121688) (lf 990899676335603744) (lf 136905574121688) (lf 136905574121688))) (node (node (lf 12147925139) (lf 123159664713814) (lf 12147925139) (lf 12147925139)) (node (lf 8389107765) (lf 126458870415444) (lf 8389107765) (lf 8389107765)) (node (lf 123709890961617) (lf 96766418878476) (lf 123709890961617) (lf 123709890961617)) (node (lf 3211559) (lf 127554489745446) (lf 3211559) (lf 3211559))) (node (node (lf 14966841495) (lf 125356405981236) (lf 14966841495) (lf 14966841495)) (node (lf 5973352521) (lf 1044959917515800588) (lf 5973352521) (lf 5973352521)) (node (lf 132506789404873) (lf 127552879132686) (lf 132506789404873) (lf 132506789404873)) (node (lf 3539291) (lf 8191327250706466537534) (lf 3539291) (lf 3539291)))) (node (node (node (lf 106501) (lf 15301640197) (lf 106501) (lf 106501)) (node (lf 1433647) (lf 9298140893534214635566) (lf 1433647) (lf 1433647)) (node (lf 14430134419) (lf 1022438072698765348) (lf 14430134419) (lf 14430134419)) (node (lf 2007219) (lf 7305649328194964455450) (lf 2007219) (lf 2007219))) (node (node (lf 1207006482650996740) (lf 1035927978913873974) (lf 1207006482650996740) (lf 1207006482650996740)) (node (lf 1098981675319574692) (lf 8486529194683838267446) (lf 1098981675319574692) (lf 1098981675319574692)) (node (lf 1117015867454455960) (lf 1022439174492110918) (lf 1117015867454455960) (lf 1117015867454455960)) (node (lf 25636552766) (lf 792723698129174564) (lf 25636552766) (lf 25636552766))) (node (node (lf 2214797335) (lf 1035947770123173978) (lf 2214797335) (lf 2214797335)) (node (lf 12752224432) (lf 8855419057754612645974) (lf 12752224432) (lf 12752224432)) (node (lf 57731139018789) (lf 8191291194421656813580) (lf 57731139018789) (lf 57731139018789)) (node (lf 3178809) (lf 120958090969136) (lf 3178809) (lf 3178809))) (node (node (lf 2885984291) (lf 15034056780) (lf 2885984291) (lf 2885984291)) (node (lf 745547) (lf 124804502126612) (lf 745547) (lf 745547)) (node (lf 892971) (lf 8560027921910960783380) (lf 892971) (lf 892971)) (node (lf 3260777) (lf 120959433146436) (lf 3260777) (lf 3260777)))) (node (node (node (lf 1630343) (lf 810743599364210734) (lf 1630343) (lf 1630343)) (node (lf 96218744414351) (lf 1008918478797242420) (lf 96218744414351) (lf 96218744414351)) (node (lf 52232775721031) (lf 15235072038) (lf 52232775721031) (lf 52232775721031)) (node (lf 16443547829) (lf 8191345245313766752282) (lf 16443547829) (lf 16443547829))) (node (node (lf 5435957261) (lf 1035940073541779532) (lf 5435957261) (lf 5435957261)) (node (lf 135801968320663) (lf 1008926176989364300) (lf 135801968320663) (lf 135801968320663)) (node (lf 9224362949183415074970) (lf 15235514460) (lf 9224362949183415074970) (lf 9224362949183415074970)) (node (lf 3293449) (lf 107763145932836) (lf 3293449) (lf 3293449))) (node (node (lf 1270064574753816586) (lf 1080989263820882020) (lf 1270064574753816586) (lf 1270064574753816586)) (node (lf 1613893) (lf 9298185953719744233562) (lf 1613893) (lf 1613893)) (node (lf 57731273252903) (lf 8117243010447808053262) (lf 57731273252903) (lf 57731273252903)) (node (lf 3227973) (lf 13288128568) (lf 3227973) (lf 3227973))) (node (node (lf 8412526037914533249156) (lf 131955757547606) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 114912724082829) (lf 124804636344342) (lf 114912724082829) (lf 114912724082829)) (node (lf 2056395) (lf 7969849205141493235732) (lf 2056395) (lf 2056395)) (node (lf 3252619) (lf 127557308317776) (lf 3252619) (lf 3252619)))) (node (node (node (lf 1384583) (lf 1035923580867362862) (lf 1384583) (lf 1384583)) (node (lf 11879702673) (lf 1135030263480287284) (lf 11879702673) (lf 11879702673)) (node (lf 135804653084887) (lf 124809065988152) (lf 135804653084887) (lf 135804653084887)) (node (lf 16577781975) (lf 936845484885409824) (lf 16577781975) (lf 16577781975))) (node (node (lf 3422740499) (lf 125351037140999) (lf 3422740499) (lf 3422740499)) (node (lf 11511308765289750265880) (lf 9298194953222417596492) (lf 11511308765289750265880) (lf 11511308765289750265880)) (node (lf 16980386013) (lf 81373255860236) (lf 16980386013) (lf 16980386013)) (node (lf 3277079) (lf 990883183661088806) (lf 3277079) (lf 3277079))) (node (node (lf 14832607381) (lf 98967723868206) (lf 14832607381) (lf 14832607381)) (node (lf 98531217821732469624815622) (lf 9298276037806919712880) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 66527500755045) (lf 7674638246268285353998) (lf 66527500755045) (lf 66527500755045)) (node (lf 3424597) (lf 8191246184813662093372) (lf 3424597) (lf 3424597))) (node (node (lf 127005338427555) (lf 136354743648356) (lf 127005338427555) (lf 127005338427555)) (node (lf 6375923727) (lf 1022425977399590938) (lf 6375923727) (lf 6375923727)) (node (lf 1135039063399366860) (lf 122055723565076) (lf 1135039063399366860) (lf 1135039063399366860)) (lf 3383707)))) (node (node (node (node (lf 1597573) (lf 688133) (lf 1597573) (lf 1597573)) (node (lf 11879653543) (lf 9298077843139431333934) (lf 11879653543) (lf 11879653543)) (node (lf 1080987069898653840) (lf 811040) (lf 1080987069898653840) (lf 1080987069898653840)) (node (lf 1085498367650955440) (lf 8191210135125922136086) (lf 1085498367650955440) (lf 1085498367650955440))) (node (node (lf 10403029131) (lf 918834388602028086) (lf 10403029131) (lf 10403029131)) (node (lf 31339638464533) (lf 1008923976489680950) (lf 31339638464533) (lf 31339638464533)) (node (lf 123709622509769) (lf 1130524465500487742) (lf 123709622509769) (lf 123709622509769)) (node (lf 208915598770268) (lf 990906273405468704) (lf 208915598770268) (lf 208915598770268))) (node (node (lf 10256632912558071889926) (lf 1026938371845161046) (lf 10256632912558071889926) (lf 10256632912558071889926)) (node (lf 2072765) (lf 1080989262411497556) (lf 2072765) (lf 2072765)) (node (lf 123709958095056) (lf 999876089398886412) (lf 123709958095056) (lf 123709958095056)) (node (lf 3457327) (lf 1044931877552980016) (lf 3457327) (lf 3457327))) (node (node (lf 122058542629014) (lf 112162400469046) (lf 122058542629014) (lf 122058542629014)) (node (lf 14027399367) (lf 124804099473422) (lf 14027399367) (lf 14027399367)) (node (lf 132506789388457) (lf 7674539170375017906196) (lf 132506789388457) (lf 132506789388457)) (node (lf 3375461) (lf 122058542137406) (lf 3375461) (lf 3375461)))) (node (node (node (lf 1155205) (lf 15435874309) (lf 1155205) (lf 1155205)) (node (lf 34637770711055) (lf 8486529190285791756334) (lf 34637770711055) (lf 34637770711055)) (node (lf 51133264076883) (lf 1022413883576811558) (lf 51133264076883) (lf 51133264076883)) (node (lf 2023603) (lf 8117360110635189665818) (lf 2023603) (lf 2023603))) (node (node (lf 1171471) (lf 1135007170581987382) (lf 1171471) (lf 1171471)) (node (lf 1098981675319459988) (lf 9298239977124063477814) (lf 1098981675319459988) (lf 1098981675319459988)) (node (lf 51133398278171) (lf 1022435876628267088) (lf 51133398278171) (lf 51133398278171)) (node (lf 3162371) (lf 8560081973902582349860) (lf 3162371) (lf 3162371))) (node (node (lf 3825410069) (lf 1135026961187028997) (lf 3825410069) (lf 3825410069)) (node (lf 1556656) (lf 1080987070233444438) (lf 1556656) (lf 1556656)) (node (lf 13134550210374361710628) (lf 8191345237617185357836) (lf 13134550210374361710628) (lf 13134550210374361710628)) (node (lf 3309881) (lf 12616958008) (lf 3309881) (lf 3309881))) (node (node (lf 12013838499) (lf 138552156323916) (lf 12013838499) (lf 12013838499)) (node (lf 13758980235) (lf 1022420479438716948) (lf 13758980235) (lf 13758980235)) (node (lf 1630362445313294378) (lf 7674638249566820237332) (lf 1630362445313294378) (lf 1630362445313294378)) (node (lf 3457387) (lf 8560226107782356140102) (lf 3457387) (lf 3457387)))) (node (node (node (lf 598023) (lf 918829990555516974) (lf 598023) (lf 598023)) (node (lf 131404458745999) (lf 123157382594612) (lf 131404458745999) (lf 131404458745999)) (node (lf 52232641470487) (lf 1022439173015715888) (lf 52232641470487) (lf 52232641470487)) (node (lf 8121147495) (lf 855774093314916384) (lf 8121147495) (lf 8121147495))) (node (node (lf 9731956877) (lf 1117004866834595916) (lf 9731956877) (lf 9731956877)) (node (lf 1107986125593821334) (lf 9150566957436944203852) (lf 1107986125593821334) (lf 1107986125593821334)) (node (lf 68725718605909) (lf 16846143582) (lf 68725718605909) (lf 68725718605909)) (node (lf 3162383) (lf 8117504231320823922724) (lf 3162383) (lf 3162383))) (node (node (lf 14698111123) (lf 1117018060974129252) (lf 14698111123) (lf 14698111123)) (node (lf 97926681079912863791333380) (lf 9298276025712291807322) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 135805324288199) (lf 738668406630514702) (lf 135805324288199) (lf 135805324288199)) (node (lf 3211591) (lf 990910671452045368) (lf 3211591) (lf 3211591))) (node (node (lf 30239724216359) (lf 125358956118106) (lf 30239724216359) (lf 30239724216359)) (node (lf 130306155323533) (lf 1022425977131155478) (lf 130306155323533) (lf 130306155323533)) (node (lf 7584194661) (lf 104463537258516) (lf 7584194661) (lf 7584194661)) (node (lf 3449251) (lf 8560289170271767347292) (lf 3449251) (lf 3449251)))) (node (node (node (lf 1384581) (lf 1116988374025961518) (lf 1384581) (lf 1384581)) (node (lf 1080961229026295952) (lf 9298185932829023305780) (lf 1080961229026295952) (lf 1080961229026295952)) (node (lf 135804250415255) (lf 127558583386168) (lf 135804250415255) (lf 135804250415255)) (node (lf 2039929) (lf 104457765847072) (lf 2039929) (lf 2039929))) (node (node (lf 12013707411) (lf 131948912214021) (lf 12013707411) (lf 12013707411)) (node (lf 4228358171) (lf 123159664312404) (lf 4228358171) (lf 4228358171)) (node (lf 6376087639) (lf 84671790792716) (lf 6376087639) (lf 6376087639)) (node (lf 3244315) (lf 103365233573926) (lf 3244315) (lf 3244315))) (node (node (lf 120958896783508) (lf 117659421818926) (lf 120958896783508) (lf 120958896783508)) (node (lf 1035937878814244998) (lf 1022401787203895308) (lf 1035937878814244998) (lf 1035937878814244998)) (node (lf 66527500738633) (lf 9529917454) (lf 66527500738633) (lf 66527500738633)) (node (lf 3424599) (lf 118759872987196) (lf 3424599) (lf 3424599))) (node (node (lf 8486285992611741450374) (lf 138554572243056) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 7583965261) (lf 15234973722) (lf 7583965261) (lf 7583965261)) (node (lf 1974385) (lf 84672461881366) (lf 1974385) (lf 1974385)) (lf 3506559))))) (node (node (node (node (node (lf 155653) (lf 9060384773) (lf 155653) (lf 155653)) (node (lf 2751782949) (lf 1008905284254859310) (lf 2751782949) (lf 2751782949)) (node (lf 12396716465226405969936) (lf 15234170912) (lf 12396716465226405969936) (lf 12396716465226405969936)) (node (lf 132507192074449) (lf 10066591766) (lf 132507192074449) (lf 132507192074449))) (node (node (lf 1384601) (lf 963869285364187188) (lf 1384601) (lf 1384601)) (node (lf 12282405043) (lf 918834385179476022) (lf 12282405043) (lf 12282405043)) (node (lf 8191327264458147414166) (lf 1022425979681292348) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 136905775456473) (lf 127550328602656) (lf 136905775456473) (lf 136905775456473))) (node (node (lf 7748434236364146507923) (lf 138546787287045) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 4228210715) (lf 123159932780628) (lf 4228210715) (lf 4228210715)) (node (lf 15101321435) (lf 9395503116) (lf 15101321435) (lf 15101321435)) (node (lf 3277089) (lf 8117459196424061763622) (lf 3277089) (lf 3277089))) (node (node (lf 12819062935) (lf 138550143057966) (lf 12819062935) (lf 12819062935)) (node (lf 4899528773) (lf 1022420478901846028) (lf 4899528773) (lf 4899528773)) (node (lf 108807751456828358694338600) (lf 108861181181966) (lf 108807751456828358694338600) (lf 108807751456828358694338600)) (node (lf 3277145) (lf 7969876249829001691198) (lf 3277145) (lf 3277145)))) (node (node (node (lf 1204363) (lf 14362386518) (lf 1204363) (lf 1204363)) (node (lf 1400875) (lf 1135002771931168814) (lf 1400875) (lf 1400875)) (node (lf 6107603027) (lf 124805576065060) (lf 6107603027) (lf 6107603027)) (node (lf 811059) (lf 118757322850326) (lf 811059) (lf 811059))) (node (node (lf 13624270987) (lf 963870384875814966) (lf 13624270987) (lf 13624270987)) (node (lf 11363464594523139899412) (lf 8412697182392592056374) (lf 11363464594523139899412) (lf 11363464594523139899412)) (node (lf 136904298930377) (lf 1022431477776384068) (lf 136904298930377) (lf 136904298930377)) (node (lf 1711436585126035516) (lf 999920069864292384) (lf 1711436585126035516) (lf 1711436585126035516))) (node (node (lf 14429659287) (lf 1135024762768031830) (lf 14429659287) (lf 14429659287)) (node (lf 516143) (lf 1135033558256894036) (lf 516143) (lf 516143)) (node (lf 811075) (lf 7305793435686459179020) (lf 811075) (lf 811075)) (node (lf 3375413) (lf 107763951239216) (lf 3375413) (lf 3375413))) (node (node (lf 158331889188880) (lf 125356540198966) (lf 158331889188880) (lf 158331889188880)) (node (lf 15638012101) (lf 1022431474152505358) (lf 15638012101) (lf 15638012101)) (node (lf 9150666052579048063144) (lf 891794094777696276) (lf 9150666052579048063144) (lf 9150666052579048063144)) (node (lf 3539301) (lf 108864805060676) (lf 3539301) (lf 3539301)))) (node (node (node (lf 122887) (lf 16107233392) (lf 122887) (lf 122887)) (node (lf 105015240155307) (lf 819754093865517108) (lf 105015240155307) (lf 105015240155307)) (node (lf 48933972254741) (lf 1130512369261789222) (lf 48933972254741) (lf 48933972254741)) (node (lf 1728691) (lf 7969849208440028119066) (lf 1728691) (lf 1728691))) (node (node (lf 1187857) (lf 981896874993221637) (lf 1187857) (lf 1187857)) (node (lf 30239992635415) (lf 1080976068271833164) (lf 30239992635415) (lf 30239992635415)) (node (lf 12765561280206010400794) (lf 1022438076188426328) (lf 12765561280206010400794) (lf 12765561280206010400794)) (node (lf 3416479) (lf 990882084149461028) (lf 3416479) (lf 3416479))) (node (node (lf 10268893333) (lf 126458870685798) (lf 10268893333) (lf 10268893333)) (node (lf 5570601027) (lf 9298276023513268551766) (lf 5570601027) (lf 5570601027)) (node (lf 134705543946405) (lf 666610813934665742) (lf 134705543946405) (lf 134705543946405)) (node (lf 3506491) (lf 936856480001851448) (lf 3506491) (lf 3506491))) (node (node (lf 10773132748219717271556) (lf 15435874388) (lf 10773132748219717271556) (lf 10773132748219717271556)) (node (lf 44535388872717) (lf 1022435872601735188) (lf 44535388872717) (lf 44535388872717)) (node (lf 1941675) (lf 936830091722686484) (lf 1941675) (lf 1941675)) (node (lf 3457393) (lf 8560289158177139441734) (lf 3457393) (lf 3457393)))) (node (node (node (lf 204817) (lf 963865986829303854) (lf 204817) (lf 204817)) (node (lf 8781505959233624260750) (lf 9298122882434240004148) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 103367511432038939215151126) (lf 16845766704) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 974903) (lf 1044925280483049504) (lf 974903) (lf 974903))) (node (node (lf 14027202705) (lf 117656804573268) (lf 14027202705) (lf 14027202705)) (node (lf 66524279136297) (lf 1135030265090900044) (lf 66524279136297) (lf 66524279136297)) (node (lf 139103322218715) (lf 78074720927756) (lf 139103322218715) (lf 139103322218715)) (node (lf 3227925) (lf 120957285662756) (lf 3227925) (lf 3227925))) (node (node (lf 12684845205) (lf 1117019160485757030) (lf 12684845205) (lf 12684845205)) (node (lf 8412634141899923931268) (lf 1135033564967960678) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 9076870068535266394310) (lf 999877188910317582) (lf 9076870068535266394310) (lf 9076870068535266394310)) (node (lf 3457359) (lf 1044957166320730168) (lf 3457359) (lf 3457359))) (node (node (lf 88859811084653856798556166) (lf 15302656100) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 8707854109071898132620) (lf 1022439171270885398) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 8389501005) (lf 8117459186528457113620) (lf 8389501005) (lf 8389501005)) (lf 3391869)))) (node (node (node (node (lf 155659) (lf 11678048302) (lf 155659) (lf 155659)) (node (lf 3288670245) (lf 9150404811357684154414) (lf 3288670245) (lf 3288670245)) (node (lf 123709085556881) (lf 124807857881120) (lf 123709085556881) (lf 123709085556881)) (node (lf 132507057856689) (lf 91269531746326) (lf 132507057856689) (lf 132507057856689))) (node (node (lf 1138699) (lf 1026919677798285319) (lf 1138699) (lf 1138699)) (node (lf 12282388627) (lf 9150503894947532996662) (lf 12282388627) (lf 12282388627)) (node (lf 9076798001593970114710) (lf 1044959920737026108) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 136905708437720) (lf 972881979022753824) (lf 136905708437720) (lf 136905708437720))) (node (node (lf 83418980840614172431630340) (lf 981902372551442437) (lf 83418980840614172431630340) (lf 83418980840614172431630340)) (node (lf 1414163271698956314) (lf 1117012562409111636) (lf 1414163271698956314) (lf 1414163271698956314)) (node (lf 123710025212121) (lf 91268860657676) (lf 123710025212121) (lf 123710025212121)) (node (lf 3260709) (lf 8191345251910836518950) (lf 3260709) (lf 3260709))) (node (node (lf 14966841499) (lf 117659824472116) (lf 14966841499) (lf 14966841499)) (node (lf 5436416069) (lf 1022435872064864268) (lf 5436416069) (lf 5436416069)) (node (lf 128108608659657) (lf 8191345238716696985614) (lf 128108608659657) (lf 128108608659657)) (node (lf 3440987) (lf 108864402407486) (lf 3440987) (lf 3440987)))) (node (node (node (lf 1597587) (lf 1835013) (lf 1597587) (lf 1597587)) (node (lf 11745452195) (lf 1008926174976098350) (lf 11745452195) (lf 11745452195)) (node (lf 6107586579) (lf 1022425978070679588) (lf 6107586579) (lf 6107586579)) (node (lf 2056437) (lf 127553416003606) (lf 2056437) (lf 2056437))) (node (node (lf 1155085) (lf 981884783385329718) (lf 1155085) (lf 1155085)) (node (lf 103915996881045) (lf 9298140897932261146678) (lf 103915996881045) (lf 103915996881045)) (node (lf 1117015867454570648) (lf 1022431477910601798) (lf 1117015867454570648) (lf 1117015867454570648)) (node (lf 1139548160517701820) (lf 7305658340891777351716) (lf 1139548160517701820) (lf 1139548160517701820))) (node (node (lf 7896026202252887867526) (lf 1026940570734198874) (lf 7896026202252887867526) (lf 7896026202252887867526)) (node (lf 1564847) (lf 1008926177660452950) (lf 1564847) (lf 1564847)) (node (lf 1859779) (lf 107761535320076) (lf 1859779) (lf 1859779)) (node (lf 3408183) (lf 114361021104176) (lf 3408183) (lf 3408183))) (node (node (lf 158331889188880) (lf 13690896460) (lf 158331889188880) (lf 158331889188880)) (node (lf 1663051) (lf 1044959917650018318) (lf 1663051) (lf 1663051)) (node (lf 9150666052578913616040) (lf 9932374036) (lf 9150666052578913616040) (lf 9150666052578913616040)) (node (lf 3457383) (lf 8117540277710028996676) (lf 3457383) (lf 3457383)))) (node (node (node (lf 1171591) (lf 16912523388) (lf 1171591) (lf 1171591)) (node (lf 131403519221927) (lf 8855256909476329340980) (lf 131403519221927) (lf 131403519221927)) (node (lf 12544182333624451366932) (lf 1022439172344627238) (lf 12544182333624451366932) (lf 12544182333624451366932)) (node (lf 16712114357) (lf 114359544709146) (lf 16712114357) (lf 16712114357))) (node (node (lf 5435957263) (lf 123158993141767) (lf 5435957263) (lf 5435957263)) (node (lf 93696104730988573316399126) (lf 1008923977966075980) (lf 93696104730988573316399126) (lf 93696104730988573316399126)) (node (lf 9224371956933029675210) (lf 15235481688) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 3211529) (lf 8117423166527531106340) (lf 3211529) (lf 3211529))) (node (node (lf 1269787) (lf 138553498591356) (lf 1269787) (lf 1269787)) (node (lf 13624729795) (lf 1135030266030424154) (lf 13624729795) (lf 13624729795)) (node (lf 9003056068993060733092) (lf 675618011578810382) (lf 9003056068993060733092) (lf 9003056068993060733092)) (node (lf 3350935) (lf 936857579513495608) (lf 3350935) (lf 3350935))) (node (node (lf 125906229469349) (lf 119861129461846) (lf 125906229469349) (lf 125906229469349)) (node (lf 100344827885064449117683724) (lf 15234924564) (lf 100344827885064449117683724) (lf 100344827885064449117683724)) (node (lf 1958059) (lf 8191201126827155750932) (lf 1958059) (lf 1958059)) (node (lf 3424627) (lf 8191345275000580702288) (lf 3424627) (lf 3424627)))) (node (node (node (lf 79791760605869320014184452) (lf 123156980359214) (lf 79791760605869320014184452) (lf 79791760605869320014184452)) (node (lf 11216124826914795094032) (lf 1026943872423198772) (lf 11216124826914795094032) (lf 11216124826914795094032)) (node (lf 119311441748167) (lf 124807857881144) (lf 119311441748167) (lf 119311441748167)) (node (lf 16712130791) (lf 990883183660941344) (lf 16712130791) (lf 16712130791))) (node (node (lf 1812111379) (lf 15033491540) (lf 1812111379) (lf 1812111379)) (node (lf 11511025036863824265240) (lf 9298185946023162839116) (lf 11511025036863824265240) (lf 11511025036863824265240)) (node (lf 16980353243) (lf 7231790286609372577804) (lf 16980353243) (lf 16980353243)) (node (lf 3162391) (lf 8560081975002093977638) (lf 3162391) (lf 3162391))) (node (node (lf 14832607387) (lf 1135043453861691397) (lf 14832607387) (lf 14832607387)) (node (lf 1630279) (lf 9298276031209849946212) (lf 1630279) (lf 1630279)) (node (lf 9076870067985174806694) (lf 90169483231246) (lf 9076870067985174806694) (lf 9076870067985174806694)) (node (lf 3342673) (lf 8117450201319434911804) (lf 3342673) (lf 3342673))) (node (node (lf 127005338443943) (lf 16913268860) (lf 127005338443943) (lf 127005338443943)) (node (lf 6376005703) (lf 124804904779802) (lf 6376005703) (lf 6376005703)) (node (lf 16980484325) (lf 114359142055956) (lf 16980484325) (lf 16980484325)) (lf 3506557)))) (node (node (node (node (lf 77978150488493595035746308) (lf 12214919222) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 7046832169) (lf 1008918478394589230) (lf 7046832169) (lf 7046832169)) (node (lf 1080987069898653896) (lf 124809468690464) (lf 1080987069898653896) (lf 1080987069898653896)) (node (lf 1085498367919587504) (lf 10066788374) (lf 1085498367919587504) (lf 1085498367919587504))) (node (node (lf 5033271307) (lf 1116991671687872519) (lf 5033271307) (lf 5033271307)) (node (lf 31339638579221) (lf 1080963973643927606) (lf 31339638579221) (lf 31339638579221)) (node (lf 12691760790363645214744) (lf 1022431477373730878) (lf 12691760790363645214744) (lf 12691760790363645214744)) (node (lf 2072827) (lf 1044942872669356064) (lf 2072827) (lf 2072827))) (node (node (lf 12147957909) (lf 1026938369496236037) (lf 12147957909) (lf 12147957909)) (node (lf 173731159187508) (lf 131956428636244) (lf 173731159187508) (lf 173731159187508)) (node (lf 1013431976714764496) (lf 882782497342423052) (lf 1013431976714764496) (lf 1013431976714764496)) (node (lf 3227943) (lf 936845484885475376) (lf 3227943) (lf 3227943))) (node (node (lf 14966841487) (lf 131953475846196) (lf 14966841487) (lf 14966841487)) (node (lf 7047094345) (lf 15234859020) (lf 7047094345) (lf 7047094345)) (node (lf 132506789404841) (lf 675621310113693716) (lf 132506789404841) (lf 132506789404841)) (node (lf 3277149) (lf 118760007204926) (lf 3277149) (lf 3277149)))) (node (node (node (lf 172037) (lf 15301910628) (lf 172037) (lf 172037)) (node (lf 26941189316623) (lf 1026943872020545582) (lf 26941189316623) (lf 26941189316623)) (node (lf 14698569923) (lf 1022439172210409508) (lf 14698569923) (lf 14698569923)) (node (lf 2056439) (lf 90170288537626) (lf 2056439) (lf 2056439))) (node (node (lf 13758472331) (lf 1080963973643681797) (lf 13758472331) (lf 13758472331)) (node (lf 1098981675319574676) (lf 9298185933928534933558) (lf 1098981675319574676) (lf 1098981675319574676)) (node (lf 1794139) (lf 1044959921408114758) (lf 1794139) (lf 1794139)) (node (lf 210014640521278) (lf 7305703376888051138596) (lf 210014640521278) (lf 210014640521278))) (node (node (lf 3825410071) (lf 1080983766262743130) (lf 3825410071) (lf 3825410071)) (node (lf 12752224432) (lf 9150566962934502342742) (lf 12752224432) (lf 12752224432)) (node (lf 13134568226422340206660) (lf 114358605185036) (lf 13134568226422340206660) (lf 13134568226422340206660)) (node (lf 3211577) (lf 122057602613296) (lf 3211577) (lf 3211577))) (node (node (lf 3422855203) (lf 125358016593996) (lf 3422855203) (lf 3422855203)) (node (lf 6107521035) (lf 1022407285298987028) (lf 6107521035) (lf 6107521035)) (node (lf 811083) (lf 90169885884436) (lf 811083) (lf 811083)) (node (lf 3309929) (lf 122058944790596) (lf 3309929) (lf 3309929)))) (node (node (node (lf 139271) (lf 819750798618968110) (lf 139271) (lf 139271)) (node (lf 105015105904783) (lf 8855355988668131672116) (lf 105015105904783) (lf 105015105904783)) (node (lf 52232775720983) (lf 16845684774) (lf 52232775720983) (lf 52232775720983)) (node (lf 1135043461982748852) (lf 120956614574106) (lf 1135043461982748852) (lf 1135043461982748852))) (node (node (lf 3288604689) (lf 1080976068271767557) (lf 3288604689) (lf 3288604689)) (node (lf 855784546461073558) (lf 8412697194487219961932) (lf 855784546461073558) (lf 855784546461073558)) (node (lf 9224371956382669815962) (lf 16846127196) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 3326217) (lf 7674737337554715590692) (lf 3326217) (lf 3326217))) (node (node (lf 1269907) (lf 1080989263955099748) (lf 1269907) (lf 1269907)) (node (lf 55531042021443) (lf 9150621008329054142554) (lf 55531042021443) (lf 55531042021443)) (node (lf 13208400238713586335814) (lf 82472901722126) (lf 13208400238713586335814) (lf 13208400238713586335814)) (node (lf 3260741) (lf 990906273405468728) (lf 3260741) (lf 3260741))) (node (node (lf 1026919682161262724) (lf 136353804124246) (lf 1026919682161262724) (lf 1026919682161262724)) (node (lf 121510062301381) (lf 1022407285433204758) (lf 121510062301381) (lf 121510062301381)) (node (lf 2056363) (lf 8117423157731438084116) (lf 2056363) (lf 2056363)) (node (lf 3375481) (lf 8191345279398627213400) (lf 3375481) (lf 3375481)))) (node (node (node (lf 1646727) (lf 1080959575597105157) (lf 1646727) (lf 1646727)) (node (lf 16174686383) (lf 8486529193584326639668) (lf 16174686383) (lf 16174686383)) (node (lf 122610110881943) (lf 124809334456376) (lf 122610110881943) (lf 122610110881943)) (node (lf 16577781943) (lf 990888681219162144) (lf 16577781943) (lf 16577781943))) (node (node (lf 3422773267) (lf 125353386082388) (lf 3422773267) (lf 3422773267)) (node (lf 11511308765289616048152) (lf 9150666036628746534988) (lf 11511308765289616048152) (lf 11511308765289616048152)) (node (lf 16980353229) (lf 7674521151578461880332) (lf 16980353229) (lf 16980353229)) (node (lf 3293463) (lf 1044926379994841126) (lf 3293463) (lf 3293463))) (node (node (lf 14832607373) (lf 100067235512366) (lf 14832607373) (lf 14832607373)) (node (lf 127008023060679) (lf 1022395190134030348) (lf 127008023060679) (lf 127008023060679)) (node (lf 66528037642343) (lf 8117360104038119899150) (lf 66528037642343) (lf 66528037642343)) (node (lf 3473749) (lf 108864268189756) (lf 3473749) (lf 3473749))) (node (node (lf 127005875298467) (lf 138553766936676) (lf 127005875298467) (lf 127005875298467)) (node (lf 1504253957957566534) (lf 1022431474957811738) (lf 1504253957957566534) (lf 1504253957957566534)) (node (lf 16175194343) (lf 127553281785876) (lf 16175194343) (lf 16175194343)) (lf 3408255)))) (node (node (node (node (lf 1138823) (lf 1089620) (lf 1138823) (lf 1138823)) (node (lf 15637749927) (lf 963865983540953134) (lf 15637749927) (lf 15637749927)) (node (lf 1080987069898621072) (lf 1859616) (lf 1080987069898621072) (lf 1080987069898621072)) (node (lf 1085497268139327664) (lf 107762206408726) (lf 1085497268139327664) (lf 1085497268139327664))) (node (node (lf 11476770955) (lf 100061195714565) (lf 11476770955) (lf 11476770955)) (node (lf 33538661720085) (lf 8486466144289054965814) (lf 33538661720085) (lf 33538661720085)) (node (lf 136904298930391) (lf 1130525565012131902) (lf 136904298930391) (lf 136904298930391)) (node (lf 208915598770236) (lf 1044949469739221024) (lf 208915598770236) (lf 208915598770236))) (node (node (lf 10256777027746147745798) (lf 1035945571099918422) (lf 10256777027746147745798) (lf 10256777027746147745798)) (node (lf 16980091061) (lf 1117018059967332436) (lf 16980091061) (lf 16980091061)) (node (lf 123709958062288) (lf 9395699724) (lf 123709958062288) (lf 123709958062288)) (node (lf 3211569) (lf 11811618864) (lf 3211569) (lf 3211569))) (node (node (lf 122058542629006) (lf 12214501430) (lf 122058542629006) (lf 122058542629006)) (node (lf 14564270279) (lf 1022408384407977998) (lf 14564270279) (lf 14564270279)) (node (lf 136904835899561) (lf 84672327663636) (lf 136904835899561) (lf 136904835899561)) (node (lf 3391845) (lf 127556100358206) (lf 3391845) (lf 3391845)))) (node (node (node (lf 1220741) (lf 15436128358) (lf 1220741) (lf 1220741)) (node (lf 11142112670088899674150) (lf 8855464071760653877294) (lf 11142112670088899674150) (lf 11142112670088899674150)) (node (lf 48933972369477) (lf 124805710282790) (lf 48933972369477) (lf 48933972369477)) (node (lf 2056419) (lf 96767358402586) (lf 2056419) (lf 2056419))) (node (node (lf 9961448974183116652550) (lf 1135007170716205110) (lf 9961448974183116652550) (lf 9961448974183116652550)) (node (lf 1499191) (lf 9298276005921082507318) (lf 1499191) (lf 1499191)) (node (lf 51133398212635) (lf 1044959922079203408) (lf 51133398212635) (lf 51133398212635)) (node (lf 3195139) (lf 96768029491236) (lf 3195139) (lf 3195139))) (node (node (lf 5972893717) (lf 1135026961791287386) (lf 5972893717) (lf 5972893717)) (node (lf 1540272) (lf 1135030265761988694) (lf 1540272) (lf 1540272)) (node (lf 13134568224772871192612) (lf 120955675049996) (lf 13134568224772871192612) (lf 13134568224772871192612)) (node (lf 3359035) (lf 990896377800671288) (lf 3359035) (lf 3359035))) (node (node (lf 11476983971) (lf 14362001492) (lf 11476983971) (lf 11476983971)) (node (lf 14698504387) (lf 855765299705135124) (lf 14698504387) (lf 14698504387)) (node (lf 1958125) (lf 8117360107336654782484) (lf 1958125) (lf 1958125)) (node (lf 3285391) (lf 114362497499206) (lf 3285391) (lf 3285391)))) (node (node (node (lf 139269) (lf 95663149137925) (lf 139269) (lf 139269)) (node (lf 7010555477762724118670) (lf 1135006070466052148) (lf 7010555477762724118670) (lf 7010555477762724118670)) (node (lf 47834326425623) (lf 1130525564072607792) (lf 47834326425623) (lf 47834326425623)) (node (lf 8121147479) (lf 891802890870751264) (lf 8121147479) (lf 8121147479))) (node (node (lf 11879456911) (lf 1135019264605519877) (lf 11879456911) (lf 11879456911)) (node (lf 1107989974220062870) (lf 9298140910026889052236) (lf 1107989974220062870) (lf 1107989974220062870)) (node (lf 68725718605901) (lf 15571116136) (lf 68725718605901) (lf 68725718605901)) (node (lf 3211535) (lf 8191291207615796346916) (lf 3211535) (lf 3211535))) (node (node (lf 14698111115) (lf 1135032459349426276) (lf 14698111115) (lf 14698111115)) (node (lf 97926681115943860034904068) (lf 1035953273654001764) (lf 97926681115943860034904068) (lf 97926681115943860034904068)) (node (lf 135805324288167) (lf 792711602964267022) (lf 135805324288167) (lf 135805324288167)) (node (lf 3342663) (lf 14496235576) (lf 3342663) (lf 3342663))) (node (node (lf 56628540153895) (lf 126458467762266) (lf 56628540153895) (lf 56628540153895)) (node (lf 121509793800333) (lf 1130512368188047382) (lf 121509793800333) (lf 121509793800333)) (node (lf 8389533805) (lf 8117450179329202356244) (lf 8389533805) (lf 8389533805)) (node (lf 3473785) (lf 122060555403356) (lf 3473785) (lf 3473785)))) (node (node (node (lf 1646725) (lf 1135002771930857477) (lf 1646725) (lf 1646725)) (node (lf 1466419) (lf 8855473082258443518004) (lf 1466419) (lf 1466419)) (node (lf 118211661586583) (lf 811064) (lf 118211661586583) (lf 118211661586583)) (node (lf 66527500640313) (lf 108856349229088) (lf 66527500640313) (lf 66527500640313))) (node (node (lf 14161191059) (lf 131950321729620) (lf 14161191059) (lf 14161191059)) (node (lf 4094058523) (lf 1026938369496236116) (lf 4094058523) (lf 4094058523)) (node (lf 6376087639) (lf 792710503452639244) (lf 6376087639) (lf 6376087639)) (node (lf 3277083) (lf 8117423167627042734118) (lf 3277083) (lf 3277083))) (node (node (lf 120958896783500) (lf 119858445107246) (lf 120958896783500) (lf 120958896783500)) (node (lf 8486466154191170060422) (lf 124803965255692) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 66528037642313) (lf 103363622961166) (lf 66528037642313) (lf 66528037642313)) (node (lf 3473751) (lf 8191345264005464424508) (lf 3473751) (lf 3473751))) (node (node (lf 8486322021408760414342) (lf 138555109113976) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 7583965257) (lf 16845586458) (lf 7583965257) (lf 7583965257)) (node (lf 62129454063665) (lf 82467130441750) (lf 62129454063665) (lf 62129454063665)) (lf 3539327))))) (node (node (node (node (node (lf 286725) (lf 131950455947269) (lf 286725) (lf 286725)) (node (lf 3288670247) (lf 9297969756748374245422) (lf 3288670247) (lf 3288670247)) (node (lf 123709085556937) (lf 124807186710560) (lf 123709085556937) (lf 123709085556937)) (node (lf 132507192074417) (lf 90170020102166) (lf 132507192074417) (lf 132507192074417))) (node (node (lf 1646745) (lf 123157383012404) (lf 1646745) (lf 1646745)) (node (lf 12148170915) (lf 8043699250522946633782) (lf 12148170915) (lf 12148170915)) (node (lf 9076798002144061571222) (lf 1022431477239513148) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 136905641238745) (lf 458784) (lf 136905641238745) (lf 136905641238745))) (node (node (lf 1220629) (lf 138547391594580) (lf 1220629) (lf 1220629)) (node (lf 1414164371881738282) (lf 1026940568519524436) (lf 1414164371881738282) (lf 1414164371881738282)) (node (lf 15101321431) (lf 7231862344203410636812) (lf 15101321431) (lf 15101321431)) (node (lf 3293473) (lf 108862791794726) (lf 3293473) (lf 3293473))) (node (node (lf 14966546583) (lf 100067638165556) (lf 14966546583) (lf 14966546583)) (node (lf 5436416071) (lf 1022421578413490188) (lf 5436416071) (lf 5436416071)) (node (lf 108807751488355205353373736) (lf 8117504219226196017166) (lf 108807751488355205353373736) (lf 108807751488355205353373736)) (node (lf 3342681) (lf 8117450202418946539582) (lf 3342681) (lf 3342681)))) (node (node (node (lf 1335435) (lf 14362402902) (lf 1335435) (lf 1335435)) (node (lf 385067) (lf 8043744282121173909550) (lf 385067) (lf 385067)) (node (lf 6107619411) (lf 1022420480512458788) (lf 6107619411) (lf 6107619411)) (node (lf 679987) (lf 8191345243114743496726) (lf 679987) (lf 679987))) (node (node (lf 11476885643) (lf 981884780365135877) (lf 11476885643) (lf 11476885643)) (node (lf 103915996995749) (lf 8486484158687564480566) (lf 103915996995749) (lf 103915996995749)) (node (lf 136904298930329) (lf 1044959921273897028) (lf 136904298930329) (lf 136904298930329)) (node (lf 1139548161054703836) (lf 14764703776) (lf 1139548161054703836) (lf 1139548161054703836))) (node (node (lf 12282159251) (lf 1135024762902249558) (lf 12282159251) (lf 12282159251)) (node (lf 4228309039) (lf 1117024657037197396) (lf 4228309039) (lf 4228309039)) (node (lf 811043) (lf 7969876222341210996748) (lf 811043) (lf 811043)) (node (lf 3391797) (lf 8117459201921619902512) (lf 3391797) (lf 3391797))) (node (node (lf 19327623192) (lf 131953610063926) (lf 19327623192) (lf 19327623192)) (node (lf 14564335817) (lf 1022435872199081998) (lf 14564335817) (lf 14564335817)) (node (lf 8855486620552901755048) (lf 936830091722489876) (lf 8855486620552901755048) (lf 8855486620552901755048)) (node (lf 3359079) (lf 8191291225207982391364) (lf 3359079) (lf 3359079)))) (node (node (node (lf 188423) (lf 16643981317) (lf 188423) (lf 188423)) (node (lf 97318524510351) (lf 8043600170231632674868) (lf 97318524510351) (lf 97318524510351)) (node (lf 51132995510293) (lf 1022431475763118118) (lf 51132995510293) (lf 51132995510293)) (node (lf 9224480056518695862450) (lf 104463939911706) (lf 9224480056518695862450) (lf 9224480056518695862450))) (node (node (lf 1140973581) (lf 981896877879017548) (lf 1140973581) (lf 1140973581)) (node (lf 34638307581975) (lf 1117004865827668044) (lf 34638307581975) (lf 34638307581975)) (node (lf 12765570287405265141786) (lf 1022439175700070488) (lf 12765570287405265141786) (lf 12765570287405265141786)) (node (lf 3514795) (lf 1044925280483213348) (lf 3514795) (lf 3514795))) (node (node (lf 14563877015) (lf 138553498501125) (lf 14563877015) (lf 14563877015)) (node (lf 13356277955) (lf 1026943874973335642) (lf 13356277955) (lf 13356277955)) (node (lf 9003074085041039229124) (lf 7674512145478718750734) (lf 9003074085041039229124) (lf 9003074085041039229124)) (node (lf 3522875) (lf 972885277557686328) (lf 3522875) (lf 3522875))) (node (node (lf 10773348921001831055364) (lf 16107044948) (lf 10773348921001831055364) (lf 10773348921001831055364)) (node (lf 51132727140365) (lf 1022438071625023508) (lf 51132727140365) (lf 51132727140365)) (node (lf 1958115) (lf 972858889278521364) (lf 1958115) (lf 1958115)) (node (lf 3482023) (lf 122059079008326) (lf 3482023) (lf 3482023)))) (node (node (node (lf 335889) (lf 981880382318559237) (lf 335889) (lf 335889)) (node (lf 1450033) (lf 1008926175378751540) (lf 1450033) (lf 1450033)) (node (lf 103367511432038939215052822) (lf 124807186710584) (lf 103367511432038939215052822) (lf 103367511432038939215052822)) (node (lf 7986798679) (lf 11006148640) (lf 7986798679) (lf 7986798679))) (node (node (lf 936845489248256140) (lf 119852807913477) (lf 936845489248256140) (lf 936845489248256140)) (node (lf 66524279136281) (lf 8486529206778466173004) (lf 66524279136281) (lf 66524279136281)) (node (lf 15101305051) (lf 5682263784414951669772) (lf 15101305051) (lf 15101305051)) (node (lf 3277077) (lf 122056797306916) (lf 3277077) (lf 3277077))) (node (node (lf 14832328853) (lf 1135033558995271782) (lf 14832328853) (lf 14832328853)) (node (lf 1026930679425286276) (lf 1135039062526099568) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 9076870068535266394278) (lf 9529720846) (lf 9076870068535266394278) (lf 9076870068535266394278)) (node (lf 3211601) (lf 14898937912) (lf 3211601) (lf 3211601))) (node (node (lf 88859811120682653817520134) (lf 15436873830) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 8707854107422429315212) (lf 1130525562327777302) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 16175177957) (lf 108861583835156) (lf 16175177957) (lf 16175177957)) (lf 3416479)))) (node (node (node (node (lf 286731) (lf 12080021509) (lf 286731) (lf 286731)) (node (lf 3825541157) (lf 9297978763947629002798) (lf 3825541157) (lf 3825541157)) (node (lf 132505178579089) (lf 124808529051680) (lf 132505178579089) (lf 132505178579089)) (node (lf 132507057660081) (lf 96767089967126) (lf 132507057660081) (lf 132507057660081))) (node (node (lf 1006739467) (lf 1035926879402246196) (lf 1006739467) (lf 1006739467)) (node (lf 819754100241744018) (lf 9298077847537477845046) (lf 819754100241744018) (lf 819754100241744018)) (node (lf 1777753) (lf 12617277500) (lf 1777753) (lf 1777753)) (node (lf 1121531563521933528) (lf 12751192096) (lf 1121531563521933528) (lf 1121531563521933528))) (node (node (lf 10182981059645284720644) (lf 981902375571374166) (lf 10182981059645284720644) (lf 10182981059645284720644)) (node (lf 1414164371210584090) (lf 1135026961187029076) (lf 1414164371210584090) (lf 1414164371210584090)) (node (lf 123710025212113) (lf 7674638245168773726220) (lf 123710025212113) (lf 123710025212113)) (node (lf 3309861) (lf 120957419880486) (lf 3309861) (lf 3309861))) (node (node (lf 12819030159) (lf 119858847760436) (lf 12819030159) (lf 12819030159)) (node (lf 5973286981) (lf 1022439170599796748) (lf 5973286981) (lf 5973286981)) (node (lf 128108608659625) (lf 120955809267726) (lf 128108608659625) (lf 128108608659625)) (node (lf 3473755) (lf 114361960628286) (lf 3473755) (lf 3473755)))) (node (node (node (lf 1597603) (lf 1835141) (lf 1597603) (lf 1597603)) (node (lf 11745452171) (lf 8486484154289517969454) (lf 11745452171) (lf 11745452171)) (node (lf 14698602707) (lf 1022431475628900388) (lf 14698602707) (lf 14698602707)) (node (lf 2007267) (lf 792718200034033690) (lf 2007267) (lf 2007267))) (node (node (lf 1206973497100812292) (lf 123157517230134) (lf 1206973497100812292) (lf 1206973497100812292)) (node (lf 134702322458773) (lf 1026943872557416502) (lf 134702322458773) (lf 134702322458773)) (node (lf 1117012018962432152) (lf 1022435875957178438) (lf 1117012018962432152) (lf 1117012018962432152)) (node (lf 9335178535360133824700) (lf 8560036937906308562980) (lf 9335178535360133824700) (lf 9335178535360133824700))) (node (node (lf 1253401) (lf 1026940570868416602) (lf 1253401) (lf 1253401)) (node (lf 12819292335) (lf 8412697199984778100822) (lf 12819292335) (lf 12819292335)) (node (lf 1859747) (lf 8117459182130410602508) (lf 1859747) (lf 1859747)) (node (lf 3424567) (lf 118759067680816) (lf 3424567) (lf 3424567))) (node (node (lf 1335331) (lf 117661435084876) (lf 1335331) (lf 1335331)) (node (lf 630859) (lf 15234875406) (lf 630859) (lf 630859)) (node (lf 893027) (lf 7231862348601457147924) (lf 893027) (lf 893027)) (node (lf 3178857) (lf 118760409858116) (lf 3178857) (lf 3178857)))) (node (node (node (lf 1237127) (lf 16912449543) (lf 1237127) (lf 1237127)) (node (lf 105015240155279) (lf 918833285667848244) (lf 105015240155279) (lf 105015240155279)) (node (lf 12544200348022960848916) (lf 1130525563401519142) (lf 12544200348022960848916) (lf 12544200348022960848916)) (node (lf 16980549861) (lf 8117540254620284813338) (lf 16980549861) (lf 16980549861))) (node (node (lf 2214731789) (lf 1026932871938015237) (lf 2214731789) (lf 2214731789)) (node (lf 100617327796375) (lf 8855401037858544992332) (lf 100617327796375) (lf 100617327796375)) (node (lf 9224371956933029675162) (lf 1044959922884509788) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 3227913) (lf 8560145024297365651492) (lf 3227913) (lf 3227913))) (node (node (lf 6107127827) (lf 1035953267547095140) (lf 6107127827) (lf 6107127827)) (node (lf 14161600707) (lf 8486529214475047567450) (lf 14161600707) (lf 14161600707)) (node (lf 9003074083391570215076) (lf 6124994650483552600078) (lf 9003074083391570215076) (lf 9003074083391570215076)) (node (lf 3547567) (lf 990900775847247928) (lf 3547567) (lf 3547567))) (node (node (lf 810740302977712260) (lf 15034138710) (lf 810740302977712260) (lf 810740302977712260)) (node (lf 100344827939109294114947084) (lf 16845537300) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 1859787) (lf 103364025614356) (lf 1859787) (lf 1859787)) (node (lf 3473779) (lf 120960238452816) (lf 3473779) (lf 3473779)))) (node (node (node (lf 1187975) (lf 1026916381478387758) (lf 1187975) (lf 1187975)) (node (lf 1369155862660448272) (lf 1035951071677956148) (lf 1369155862660448272) (lf 1369155862660448272)) (node (lf 119311441748119) (lf 138001997414456) (lf 119311441748119) (lf 119311441748119)) (node (lf 16712130775) (lf 999890383049900064) (lf 16712130775) (lf 16712130775))) (node (node (lf 3422724115) (lf 125351037140997) (lf 3422724115) (lf 3422724115)) (node (lf 11511308765289750364184) (lf 8855473095452583051340) (lf 11511308765289750364184) (lf 11511308765289750364184)) (node (lf 139103322218701) (lf 7969660049559096819724) (lf 139103322218701) (lf 139103322218701)) (node (lf 3211543) (lf 96768163708966) (lf 3211543) (lf 3211543))) (node (node (lf 12684796045) (lf 1135043454465704056) (lf 12684796045) (lf 12684796045)) (node (lf 5839069255) (lf 9298240003512342544486) (lf 5839069255) (lf 5839069255)) (node (lf 1908841) (lf 7305658328797149446158) (lf 1908841) (lf 1908841)) (node (lf 3375445) (lf 8191237177614407335996) (lf 3375445) (lf 3375445))) (node (node (lf 127005875314855) (lf 126459138850916) (lf 127005875314855) (lf 127005875314855)) (node (lf 5436399631) (lf 1022408385213284378) (lf 5436399631) (lf 5436399631)) (node (lf 15906676941) (lf 8191345242015231868948) (lf 15906676941) (lf 15906676941)) (lf 3539325)))) (node (node (node (node (lf 1204357) (lf 13691297868) (lf 1204357) (lf 1204357)) (node (lf 7046897705) (lf 8855355985369596788782) (lf 7046897705) (lf 7046897705)) (node (lf 1008921229187940496) (lf 138003608223776) (lf 1008921229187940496) (lf 1008921229187940496)) (node (lf 8892402629997261095088) (lf 103364159832086) (lf 8892402629997261095088) (lf 8892402629997261095088))) (node (node (lf 1812062219) (lf 1135006070465789957) (lf 1812062219) (lf 1812062219)) (node (lf 33538930286629) (lf 1135007169977679926) (lf 33538930286629) (lf 33538930286629)) (node (lf 12691900403601495359512) (lf 972881979761164350) (lf 12691900403601495359512) (lf 12691900403601495359512)) (node (lf 2056411) (lf 13153894432) (lf 2056411) (lf 2056411))) (node (node (lf 810731505810817156) (lf 1026938371710943318) (lf 810731505810817156) (lf 810731505810817156)) (node (lf 1548469) (lf 138553498501204) (lf 1548469) (lf 1548469)) (node (lf 1013431976714764496) (lf 936825693676175372) (lf 1013431976714764496) (lf 1013431976714764496)) (node (lf 3260711) (lf 990888681219227696) (lf 3260711) (lf 3260711))) (node (node (lf 104463940632718) (lf 136351522422836) (lf 104463940632718) (lf 104463940632718)) (node (lf 7047159881) (lf 16845471756) (lf 7047159881) (lf 7047159881)) (node (lf 136905372803301) (lf 675621311724306452) (lf 136905372803301) (lf 136905372803301)) (node (lf 3318163) (lf 8191345265104976052286) (lf 3318163) (lf 3318163)))) (node (node (node (lf 303109) (lf 15301640199) (lf 303109) (lf 303109)) (node (lf 34637904994319) (lf 1080987067549089838) (lf 34637904994319) (lf 34637904994319)) (node (lf 14698569875) (lf 1044959919126413348) (lf 14698569875) (lf 14698569875)) (node (lf 2023651) (lf 8117315074638915878938) (lf 2023651) (lf 2023651))) (node (node (lf 13758505101) (lf 1116992772072472630) (lf 13758505101) (lf 13758505101)) (node (lf 1098977826827436180) (lf 9150620988537844842550) (lf 1098977826827436180) (lf 1098977826827436180)) (node (lf 52233044189267) (lf 15235334214) (lf 52233044189267) (lf 52233044189267)) (node (lf 25636356158) (lf 7674638258362913259556) (lf 25636356158) (lf 25636356158))) (node (node (lf 5972893719) (lf 1117012563281772634) (lf 5972893719) (lf 5972893719)) (node (lf 1556668) (lf 9298140915524447191126) (lf 1556668) (lf 1556668)) (node (lf 13134568226422340206628) (lf 8117540246923703418892) (lf 13134568226422340206628) (lf 13134568226422340206628)) (node (lf 3227961) (lf 127555160834096) (lf 3227961) (lf 3227961))) (node (node (lf 11208532131) (lf 131955086458956) (lf 11208532131) (lf 11208532131)) (node (lf 13758980291) (lf 1022408384810631188) (lf 13758980291) (lf 13758980291)) (node (lf 811051) (lf 7674593213570546450452) (lf 811051) (lf 811051)) (node (lf 3359083) (lf 127556503011396) (lf 3359083) (lf 3359083)))) (node (node (node (lf 204807) (lf 819750798753185838) (lf 204807) (lf 204807)) (node (lf 105015105872015) (lf 9298077846437966217268) (lf 105015105872015) (lf 105015105872015)) (node (lf 48934106488855) (lf 124806381371440) (lf 48934106488855) (lf 48934106488855)) (node (lf 2023543) (lf 127553684439066) (lf 2023543) (lf 2023543))) (node (node (lf 5436088337) (lf 1080976069681348684) (lf 5436088337) (lf 5436088337)) (node (lf 1107989974220161190) (lf 8486484170782192386124) (lf 1107989974220161190) (lf 1107989974220161190)) (node (lf 1810525) (lf 14898978910) (lf 1810525) (lf 1810525)) (node (lf 3195149) (lf 8117459195324550135844) (lf 3195149) (lf 3195149))) (node (node (lf 1269899) (lf 1117018060839911524) (lf 1269899) (lf 1269899)) (node (lf 55531042086981) (lf 9298194960918998990938) (lf 55531042086981) (lf 55531042086981)) (node (lf 13208400238713586335782) (lf 8117261024846317568014) (lf 13208400238713586335782) (lf 13208400238713586335782)) (node (lf 3293509) (lf 999913472794427448) (lf 3293509) (lf 3293509))) (node (node (lf 1026919682362613892) (lf 138552827412566) (lf 1026919682362613892) (lf 1026919682362613892)) (node (lf 114912724033677) (lf 1022408384944848918) (lf 114912724033677) (lf 114912724033677)) (node (lf 9224444023323630321834) (lf 8191210134026410508308) (lf 9224444023323630321834) (lf 9224444023323630321834)) (node (lf 3408249) (lf 120960775323736) (lf 3408249) (lf 3408249)))) (node (node (node (lf 1187973) (lf 1080959577006932014) (lf 1187973) (lf 1187973)) (node (lf 16174686377) (lf 8855464075059188760628) (lf 16174686377) (lf 16174686377)) (node (lf 135804250415303) (lf 124809468690488) (lf 135804250415303) (lf 135804250415303)) (node (lf 16577650871) (lf 999895880608120864) (lf 16577650871) (lf 16577650871))) (node (node (lf 10134659219) (lf 126452763508820) (lf 10134659219) (lf 10134659219)) (node (lf 4228358195) (lf 9298239989218691383372) (lf 4228358195) (lf 4228358195)) (node (lf 1135030266232520908) (lf 82472767504396) (lf 1135030266232520908) (lf 1135030266232520908)) (node (lf 3326231) (lf 11140530214) (lf 3326231) (lf 3326231))) (node (node (lf 103364428988556) (lf 112161863598126) (lf 103364428988556) (lf 103364428988556)) (node (lf 127008023044291) (lf 1022398488668962828) (lf 127008023044291) (lf 127008023044291)) (node (lf 66528037642341) (lf 96766553096206) (lf 66528037642341) (lf 66528037642341)) (node (lf 3490133) (lf 8191291220809935880252) (lf 3490133) (lf 3490133))) (node (node (lf 127005875364007) (lf 138553901154406) (lf 127005875364007) (lf 127005875364007)) (node (lf 1712209) (lf 1022435873004388378) (lf 1712209) (lf 1712209)) (node (lf 16175194287) (lf 7674539171474529533974) (lf 16175194287) (lf 16175194287)) (lf 3441023)))) (node (node (node (node (lf 1204359) (lf 688135) (lf 1204359) (lf 1204359)) (node (lf 11879653541) (lf 981880382318870574) (lf 11879653541) (lf 11879653541)) (node (lf 8855446076609772716176) (lf 2056224) (lf 8855446076609772716176) (lf 8855446076609772716176)) (node (lf 974947) (lf 8117459187627968741398) (lf 974947) (lf 974947))) (node (node (lf 13624254603) (lf 100061195714567) (lf 13624254603) (lf 13624254603)) (node (lf 11363464596172608782372) (lf 8855401025763917086774) (lf 11363464596172608782372) (lf 11363464596172608782372)) (node (lf 123709622509721) (lf 12751495230) (lf 123709622509721) (lf 123709622509721)) (node (lf 208915598639164) (lf 13959299104) (lf 208915598639164) (lf 208915598639164))) (node (node (lf 84023517546404981246148614) (lf 1080981567373705302) (lf 84023517546404981246148614) (lf 84023517546404981246148614)) (node (lf 1564735) (lf 1135032458745249876) (lf 1564735) (lf 1564735)) (node (lf 123709823844560) (lf 103363488743436) (lf 123709823844560) (lf 123709823844560)) (node (lf 3244337) (lf 103365904662576) (lf 3244337) (lf 3244337))) (node (node (lf 122058542596238) (lf 117659958689846) (lf 122058542596238) (lf 122058542596238)) (node (lf 15638012103) (lf 1130494775464869902) (lf 15638012103) (lf 15638012103)) (node (lf 136905372803273) (lf 792714901499150356) (lf 136905372803273) (lf 136905372803273)) (node (lf 3424613) (lf 7674737355146901635140) (lf 3424613) (lf 3424613)))) (node (node (node (lf 1351813) (lf 15436144742) (lf 1351813) (lf 1351813)) (node (lf 11142112670088899674126) (lf 9298185929530488422446) (lf 11142112670088899674126) (lf 11142112670088899674126)) (node (lf 48933972369429) (lf 1022420480646676518) (lf 48933972369429) (lf 48933972369429)) (node (lf 2056371) (lf 990876586591322138) (lf 2056371) (lf 2056371))) (node (node (lf 11745239183) (lf 112155823800325) (lf 11745239183) (lf 11745239183)) (node (lf 34638441930791) (lf 123158993207372) (lf 34638441930791) (lf 34638441930791)) (node (lf 12765570287955625001034) (lf 15235416144) (lf 12765570287955625001034) (lf 12765570287955625001034)) (node (lf 3260675) (lf 846766893926121508) (lf 3260675) (lf 3260675))) (node (node (lf 3825475609) (lf 1135026961925505114) (lf 3825475609) (lf 3825475609)) (node (lf 1597507) (lf 9298185951520720978006) (lf 1597507) (lf 1597507)) (node (lf 134705812644037) (lf 122055186694156) (lf 134705812644037) (lf 134705812644037)) (node (lf 3391803) (lf 999903577189630008) (lf 3391803) (lf 3391803))) (node (node (lf 12013854883) (lf 14630469716) (lf 12013854883) (lf 12013854883)) (node (lf 14698504331) (lf 1130511268542185492) (lf 14698504331) (lf 14698504331)) (node (lf 1941731) (lf 96766955749396) (lf 1941731) (lf 1941731)) (node (lf 3375473) (lf 118760544075846) (lf 3375473) (lf 3375473)))) (node (node (node (lf 204805) (lf 95666572001326) (lf 204805) (lf 204805)) (node (lf 8781505959783715651750) (lf 8043744285419708792884) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 52232641372183) (lf 1044959919931719728) (lf 52232641372183) (lf 52232641372183)) (node (lf 8121147447) (lf 936838887815544864) (lf 8121147447) (lf 8121147447))) (node (node (lf 14026940559) (lf 1135019264605519879) (lf 14026940559) (lf 14026940559)) (node (lf 9076653868811560468630) (lf 1026943874033811532) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 68725718556749) (lf 639588115048153100) (lf 68725718556749) (lf 68725718556749)) (node (lf 3244303) (lf 114360215797796) (lf 3244303) (lf 3244303))) (node (node (lf 14698111123) (lf 1135032459483644004) (lf 14698111123) (lf 14698111123)) (node (lf 125907840311491) (lf 1080989269927788644) (lf 125907840311491) (lf 125907840311491)) (node (lf 128108608413863) (lf 78069083930638) (lf 128108608413863) (lf 128108608413863)) (node (lf 3457357) (lf 999920069864292408) (lf 3457357) (lf 3457357))) (node (node (lf 30239724199971) (lf 131956025983066) (lf 30239724199971) (lf 30239724199971)) (node (lf 8707854109071898132676) (lf 1022431474689376278) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 7584194637) (lf 8191237155624174780436) (lf 7584194637) (lf 7584194637)) (node (lf 3187075) (lf 127558113624156) (lf 3187075) (lf 3187075)))) (node (node (node (lf 1253521) (lf 1135002772669693998) (lf 1253521) (lf 1253521)) (node (lf 3691421747) (lf 9150620987438333214772) (lf 3691421747) (lf 3691421747)) (node (lf 122609976533143) (lf 1859640) (lf 122609976533143) (lf 122609976533143)) (node (lf 1693419988264484952) (lf 114354578456608) (lf 1693419988264484952) (lf 1693419988264484952))) (node (node (lf 10403111059) (lf 136347495596037) (lf 10403111059) (lf 10403111059)) (node (lf 4093992987) (lf 1035945568885194836) (lf 4093992987) (lf 4093992987)) (node (lf 778331) (lf 882782497342226444) (lf 778331) (lf 778331)) (node (lf 3178785) (lf 8191210143922015158310) (lf 3178785) (lf 3178785))) (node (node (lf 990895282450497676) (lf 15033810990) (lf 990895282450497676) (lf 990895282450497676)) (node (lf 1035945575462789254) (lf 1022407284762116108) (lf 1035945575462789254) (lf 1035945575462789254)) (node (lf 66528037642281) (lf 7305793436785970806798) (lf 66528037642281) (lf 66528037642281)) (node (lf 3178841) (lf 120958896275516) (lf 3178841) (lf 3178841))) (node (node (lf 8486322024707362447494) (lf 7527082325669036064814) (lf 8486322024707362447494) (lf 8486322024707362447494)) (node (lf 7583965201) (lf 124805575901216) (lf 7583965201) (lf 7583965201)) (node (lf 1657386792527921232) (lf 855766396733489174) (lf 1657386792527921232) (lf 1657386792527921232)) (lf 95666571689989))))) (node (node (node (node (node (lf 90119) (lf 138547525812229) (lf 90119) (lf 90119)) (node (lf 3825541159) (lf 8043600166933097791534) (lf 3825541159) (lf 3825541159)) (node (lf 132505178579145) (lf 104460248924192) (lf 132505178579145) (lf 132505178579145)) (node (lf 132507191877809) (lf 7305658333195195957270) (lf 132507191877809) (lf 132507191877809))) (node (node (lf 1646761) (lf 1026919677798285317) (lf 1646761) (lf 1646761)) (node (lf 12148170899) (lf 1008918478931460150) (lf 12148170899) (lf 12148170899)) (node (lf 9076770979996205891734) (lf 1022435875286089788) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 1121531563521933528) (lf 999902477677985824) (lf 1121531563521933528) (lf 1121531563521933528))) (node (node (lf 10182836929063844724740) (lf 138546787287047) (lf 10182836929063844724740) (lf 10182836929063844724740)) (node (lf 1414164371881738266) (lf 1035947767908483156) (lf 1414164371881738266) (lf 1414164371881738266)) (node (lf 14967070935) (lf 8191093036038052151308) (lf 14967070935) (lf 14967070935)) (node (lf 3195173) (lf 114360350015526) (lf 3195173) (lf 3195173))) (node (node (lf 12819062927) (lf 112162266251316) (lf 12819062927) (lf 12819062927)) (node (lf 5973286983) (lf 1022425976460066828) (lf 5973286983) (lf 5973286983)) (node (lf 132506789404901) (lf 114358739402766) (lf 132506789404901) (lf 132506789404901)) (node (lf 3359067) (lf 8191237178713918963774) (lf 3359067) (lf 3359067)))) (node (node (node (lf 1597579) (lf 14630821978) (lf 1597579) (lf 1597579)) (node (lf 352291) (lf 1008923975952810030) (lf 352291) (lf 352291)) (node (lf 5839151171) (lf 1022424878559035428) (lf 5839151171) (lf 5839151171)) (node (lf 1666396739890462770) (lf 120956346138646) (lf 1666396739890462770) (lf 1666396739890462770))) (node (node (lf 13624369291) (lf 981884783251111990) (lf 13624369291) (lf 13624369291)) (node (lf 103915996995733) (lf 8855419040162426601526) (lf 103915996995733) (lf 103915996995733)) (node (lf 1117015867454570696) (lf 15235317828) (lf 1117015867454570696) (lf 1117015867454570696)) (node (lf 1139548161054703804) (lf 14898937888) (lf 1139548161054703804) (lf 1139548161054703804))) (node (node (lf 14429642899) (lf 123159933149274) (lf 14429642899) (lf 14429642899)) (node (lf 12819292335) (lf 1135039055815114836) (lf 12819292335) (lf 12819292335)) (node (lf 1876195) (lf 8117450174931155845132) (lf 1876195) (lf 1876195)) (node (lf 3424565) (lf 108863462883376) (lf 3424565) (lf 3424565))) (node (node (lf 19327623184) (lf 136351656640566) (lf 19327623184) (lf 19327623184)) (node (lf 15638077641) (lf 1022439170734014478) (lf 15638077641) (lf 15638077641)) (node (lf 9150634525732254580904) (lf 990873288056242196) (lf 9150634525732254580904) (lf 9150634525732254580904)) (node (lf 3408231) (lf 8560226106682844512324) (lf 3408231) (lf 3408231)))) (node (node (node (lf 319495) (lf 16644087928) (lf 319495) (lf 319495)) (node (lf 105015240155303) (lf 1008906384169156660) (lf 105015240155303) (lf 105015240155303)) (node (lf 12544200349672429731908) (lf 1022435873809694758) (lf 12544200349672429731908) (lf 12544200349672429731908)) (node (lf 16980582645) (lf 8117459189826991996954) (lf 16980582645) (lf 16980582645))) (node (node (lf 2214731791) (lf 981896878013235276) (lf 2214731791) (lf 2214731791)) (node (lf 93696104730989123407855654) (lf 1135019264605585484) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 122610379350219) (lf 1044959922616074328) (lf 122610379350219) (lf 122610379350219)) (node (lf 3383707) (lf 11006312484) (lf 3383707) (lf 3383707))) (node (node (lf 14563877013) (lf 138553498574972) (lf 14563877013) (lf 14563877013)) (node (lf 13624713411) (lf 1035951074228093018) (lf 13624713411) (lf 13624713411)) (node (lf 9003074085041039229092) (lf 8191020979543525720078) (lf 9003074085041039229092) (lf 9003074085041039229092)) (node (lf 3195197) (lf 990899676335603768) (lf 3195197) (lf 3195197))) (node (node (lf 88255274414891845003001860) (lf 16643981396) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 51132458639373) (lf 1022439171136667668) (lf 51132458639373) (lf 51132458639373)) (node (lf 2056431) (lf 990873288056438804) (lf 2056431) (lf 2056431)) (node (lf 3359091) (lf 127556637229126) (lf 3359091) (lf 3359091)))) (node (node (node (lf 598033) (lf 981880385204600878) (lf 598033) (lf 598033)) (node (lf 62125695688745) (lf 8855419039062914973748) (lf 62125695688745) (lf 62125695688745)) (node (lf 103367511432038389123694614) (lf 124807320944696) (lf 103367511432038389123694614) (lf 103367511432038389123694614)) (node (lf 7986798647) (lf 855775192826560544) (lf 7986798647) (lf 7986798647))) (node (node (lf 1204243) (lf 15033475156) (lf 1204243) (lf 1204243)) (node (lf 66524279119913) (lf 8855464088253328293964) (lf 66524279119913) (lf 66524279119913)) (node (lf 139103053766861) (lf 666609712812425228) (lf 139103053766861) (lf 139103053766861)) (node (lf 3293461) (lf 127554355527716) (lf 3293461) (lf 3293461))) (node (node (lf 12684845197) (lf 1135039055815114757) (lf 12684845197) (lf 12684845197)) (node (lf 1026932878448541828) (lf 9298194966416557129828) (lf 1026932878448541828) (lf 1026932878448541828)) (node (lf 8781695141208057757862) (lf 7305649321597894688782) (lf 8781695141208057757862) (lf 8781695141208057757862)) (node (lf 3244369) (lf 15570108472) (lf 3244369) (lf 3244369))) (node (node (lf 88859811120685952419553286) (lf 16107962480) (lf 88859811120685952419553286) (lf 88859811120685952419553286)) (node (lf 8707854109071898083468) (lf 1044959918186889238) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 16980517101) (lf 8117504222524730900500) (lf 16980517101) (lf 16980517101)) (lf 3441021)))) (node (node (node (node (lf 548875) (lf 12080685108) (lf 548875) (lf 548875)) (node (lf 7046766629) (lf 918829987132964910) (lf 7046766629) (lf 7046766629)) (node (lf 132506252353737) (lf 124809065988128) (lf 132506252353737) (lf 132506252353737)) (node (lf 132506789224625) (lf 936831191234314262) (lf 132506789224625) (lf 132506789224625))) (node (node (lf 1812045835) (lf 1080962875541815348) (lf 1812045835) (lf 1812045835)) (node (lf 1482805) (lf 981884780365381686) (lf 1482805) (lf 1482805)) (node (lf 66526426882133) (lf 16845865020) (lf 66526426882133) (lf 66526426882133)) (node (lf 136905708339416) (lf 936856480001851424) (lf 136905708339416) (lf 136905708339416))) (node (node (lf 10268876947) (lf 123159664312327) (lf 10268876947) (lf 10268876947)) (node (lf 1548349) (lf 125359358771284) (lf 1548349) (lf 1548349)) (node (lf 123710025179345) (lf 8117360102938608271372) (lf 123710025179345) (lf 123710025179345)) (node (lf 3162407) (lf 122056931524646) (lf 3162407) (lf 3162407))) (node (node (lf 14966513807) (lf 15033860148) (lf 14966513807) (lf 14966513807)) (node (lf 7047028805) (lf 1130525561656688652) (lf 7047028805) (lf 7047028805)) (node (lf 136905372803303) (lf 122055320911886) (lf 136905372803303) (lf 136905372803303)) (node (lf 3490139) (lf 8117540274411494113342) (lf 3490139) (lf 3490139)))) (node (node (node (lf 7158066364012550996100) (lf 1835143) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 95668988559498) (lf 9150566940944269787182) (lf 95668988559498) (lf 95668988559498)) (node (lf 14430134467) (lf 1022435873675477028) (lf 14430134467) (lf 14430134467)) (node (lf 2007251) (lf 10335027226) (lf 2007251) (lf 2007251))) (node (node (lf 9887797105876965343236) (lf 1026920777309929477) (lf 9887797105876965343236) (lf 9887797105876965343236)) (node (lf 846776247694688404) (lf 1080987068085960758) (lf 846776247694688404) (lf 846776247694688404)) (node (lf 9150593986187843141784) (lf 1022438074980466758) (lf 9150593986187843141784) (lf 9150593986187843141784)) (node (lf 25636552798) (lf 91270471270436) (lf 25636552798) (lf 25636552798))) (node (node (lf 1677910037) (lf 1035947769988956250) (lf 1677910037) (lf 1677910037)) (node (lf 12819341489) (lf 8486484176279750525014) (lf 12819341489) (lf 12819341489)) (node (lf 1876069) (lf 108861046964236) (lf 1876069) (lf 1876069)) (node (lf 3473719) (lf 8191345257408394657840) (lf 3473719) (lf 3473719))) (node (node (lf 2617548835) (lf 119860458373196) (lf 2617548835) (lf 2617548835)) (node (lf 6107537483) (lf 16845488142) (lf 6107537483) (lf 6107537483)) (node (lf 893003) (lf 8117306064141126238228) (lf 893003) (lf 893003)) (node (lf 3228009) (lf 8191345268403510935620) (lf 3228009) (lf 3228009)))) (node (node (node (lf 1368199) (lf 16912539772) (lf 1368199) (lf 1368199)) (node (lf 131403519221903) (lf 8043699249423435006004) (lf 131403519221903) (lf 131403519221903)) (node (lf 1761367) (lf 1044959919260631078) (lf 1761367) (lf 1761367)) (node (lf 16980549813) (lf 118757591285786) (lf 16980549813) (lf 16980549813))) (node (node (lf 3288473613) (lf 1026932871938015239) (lf 3288473613) (lf 3288473613)) (node (lf 105015642742935) (lf 9298122895628379537484) (lf 105015642742935) (lf 105015642742935)) (node (lf 9224371956933029609626) (lf 14764761180) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 3260681) (lf 104464611000356) (lf 3260681) (lf 3260681))) (node (node (lf 6107127819) (lf 1035953267681312868) (lf 6107127819) (lf 6107127819)) (node (lf 8338874188302428700867) (lf 9150612001129799385178) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 1892455) (lf 7305586271203111387150) (lf 1892455) (lf 1892455)) (node (lf 3195205) (lf 999907975236206648) (lf 3195205) (lf 3195205))) (node (node (lf 1026913085091496068) (lf 125358687682646) (lf 1026913085091496068) (lf 1026913085091496068)) (node (lf 100344827939107644646129676) (lf 1022401787874983958) (lf 100344827939107644646129676) (lf 100344827939107644646129676)) (node (lf 1859755) (lf 7231979442191768993812) (lf 1859755) (lf 1859755)) (node (lf 3506547) (lf 122059750096976) (lf 3506547) (lf 3506547)))) (node (node (node (lf 1253511) (lf 1026916381612605486) (lf 1253511) (lf 1253511)) (node (lf 11879702697) (lf 1080987067951743028) (lf 11879702697) (lf 11879702697)) (node (lf 122610110881991) (lf 124808529051704) (lf 122610110881991) (lf 122610110881991)) (node (lf 16712130743) (lf 11140382752) (lf 16712130743) (lf 16712130743))) (node (node (lf 1812127763) (lf 125353251864660) (lf 1812127763) (lf 1812127763)) (node (lf 94300641405253634983526424) (lf 9150621000632472748108) (lf 94300641405253634983526424) (lf 94300641405253634983526424)) (node (lf 15101305037) (lf 8191020978444014092300) (lf 15101305037) (lf 15101305037)) (node (lf 3227927) (lf 936839987327336486) (lf 3227927) (lf 3227927))) (node (node (lf 14832279693) (lf 1135043454599921784) (lf 14832279693) (lf 14832279693)) (node (lf 6912925767) (lf 9298276032309361573990) (lf 6912925767) (lf 6912925767)) (node (lf 62129454243941) (lf 91268994875406) (lf 62129454243941) (lf 62129454243941)) (node (lf 3391829) (lf 107764756545596) (lf 3391829) (lf 3391829))) (node (node (lf 100617059360931) (lf 131956697071716) (lf 100617059360931) (lf 100617059360931)) (node (lf 6376005647) (lf 1022420479841370138) (lf 6376005647) (lf 6376005647)) (node (lf 16980484301) (lf 120956211920916) (lf 16980484301) (lf 16980484301)) (lf 3359103)))) (node (node (node (node (lf 1335429) (lf 13691314252) (lf 1335429) (lf 1335429)) (node (lf 11342766245) (lf 9150503890549486485550) (lf 11342766245) (lf 11342766245)) (node (lf 1080978823225868432) (lf 127558583386144) (lf 1080978823225868432) (lf 1080978823225868432)) (node (lf 1085498367919390896) (lf 8117423158830949711894) (lf 1085498367919390896) (lf 1085498367919390896))) (node (node (lf 9597722763) (lf 918834388467810358) (lf 9597722763) (lf 9597722763)) (node (lf 33538930286613) (lf 8043744286519220420662) (lf 33538930286613) (lf 33538930286613)) (node (lf 12691900403601361141784) (lf 990896378270679102) (lf 12691900403601361141784) (lf 12691900403601361141784)) (node (lf 2072701) (lf 13288128544) (lf 2072701) (lf 2072701))) (node (node (lf 1237015) (lf 1026938369496236039) (lf 1237015) (lf 1237015)) (node (lf 16980091061) (lf 1035953265466703956) (lf 16980091061) (lf 16980091061)) (node (lf 123709958095064) (lf 990868890009927692) (lf 123709958095064) (lf 123709958095064)) (node (lf 3309863) (lf 999895880608186416) (lf 3309863) (lf 3309863))) (node (node (lf 122056126677134) (lf 138550545711156) (lf 122056126677134) (lf 122056126677134)) (node (lf 13490512069) (lf 1130485979371716622) (lf 13490512069) (lf 13490512069)) (node (lf 132506789388489) (lf 82473304375316) (lf 132506789388489) (lf 132506789388489)) (node (lf 3514795) (lf 120959030493246) (lf 3514795) (lf 3514795)))) (node (node (node (lf 565253) (lf 15301927012) (lf 565253) (lf 565253)) (node (lf 34637770743823) (lf 1135030263077634094) (lf 34637770743823) (lf 34637770743823)) (node (lf 981902380672499858) (lf 15235055652) (lf 981902380672499858) (lf 981902380672499858)) (node (lf 2023635) (lf 91269800181786) (lf 2023635) (lf 2023635))) (node (node (lf 918813498284261508) (lf 1135007169977434117) (lf 918813498284261508) (lf 918813498284261508)) (node (lf 9002857884217955877012) (lf 9298194941127789690934) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 52233044189211) (lf 16845946950) (lf 52233044189211) (lf 52233044189211)) (node (lf 210014640521278) (lf 8117360116132747804708) (lf 210014640521278) (lf 210014640521278))) (node (node (lf 2214797333) (lf 1117012563415990362) (lf 2214797333) (lf 2214797333)) (node (lf 12752224432) (lf 1026943874704900182) (lf 12752224432) (lf 12752224432)) (node (lf 107598382910851810972958756) (lf 118756651761676) (lf 107598382910851810972958756) (lf 107598382910851810972958756)) (node (lf 3277113) (lf 999902477677985848) (lf 3277113) (lf 3277113))) (node (node (lf 11476967587) (lf 136353133035596) (lf 11476967587) (lf 11476967587)) (node (lf 14698520779) (lf 124804502323220) (lf 14698520779) (lf 14698520779)) (node (lf 614443) (lf 91269397528596) (lf 614443) (lf 614443)) (node (lf 3391851) (lf 8117504250012521594950) (lf 3391851) (lf 3391851)))) (node (node (node (lf 335879) (lf 918829990421299246) (lf 335879) (lf 335879)) (node (lf 131403384938639) (lf 963869282075836468) (lf 131403384938639) (lf 131403384938639)) (node (lf 52232641470535) (lf 1130512369932877872) (lf 52232641470535) (lf 52232641470535)) (node (lf 991351) (lf 90163711868960) (lf 991351) (lf 991351))) (node (node (lf 5436219409) (lf 1117004866700378188) (lf 5436219409) (lf 5436219409)) (node (lf 1107989974220161174) (lf 8855419052257054507084) (lf 1107989974220161174) (lf 1107989974220161174)) (node (lf 51133398294605) (lf 15235530846) (lf 51133398294605) (lf 51133398294605)) (node (lf 3244301) (lf 108862657576996) (lf 3244301) (lf 3244301))) (node (node (lf 1794203) (lf 1117018059967332359) (lf 1794203) (lf 1794203)) (node (lf 97926090784102505085681668) (lf 9298239996915272777818) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 13208400238163494748198) (lf 84671925010446) (lf 13208400238163494748198) (lf 13208400238163494748198)) (node (lf 3342661) (lf 13959299128) (lf 3342661) (lf 3342661))) (node (node (lf 1368103) (lf 15034171482) (lf 1368103) (lf 1368103)) (node (lf 121510062301325) (lf 124804636540950) (lf 121510062301325) (lf 121510062301325)) (node (lf 1941613) (lf 8560145015501272629268) (lf 1941613) (lf 1941613)) (node (lf 3424633) (lf 122060286967896) (lf 3424633) (lf 3424633)))) (node (node (node (lf 1253509) (lf 1080959577141149742) (lf 1253509) (lf 1253509)) (node (lf 16174686353) (lf 9150611980239078457396) (lf 16174686353) (lf 16174686353)) (node (lf 119311441649815) (lf 138003608223800) (lf 119311441649815) (lf 119311441649815)) (node (lf 1117028512710705334) (lf 11811553312) (lf 1117028512710705334) (lf 1117028512710705334))) (node (node (lf 10403094675) (lf 126452897726548) (lf 10403094675) (lf 10403094675)) (node (lf 4228358187) (lf 9298276018015710412876) (lf 4228358187) (lf 4228358187)) (node (lf 1826911) (lf 7674539165976971395084) (lf 1826911) (lf 1826911)) (node (lf 3162395) (lf 8191201136722760400934) (lf 3162395) (lf 3162395))) (node (node (lf 120956615032972) (lf 11677630510) (lf 120956615032972) (lf 120956615032972)) (node (lf 963880284776317062) (lf 1022399588180606988) (lf 963880284776317062) (lf 963880284776317062)) (node (lf 62129454227497) (lf 999877188910514190) (lf 62129454227497) (lf 62129454227497)) (node (lf 3408215) (lf 114361826410556) (lf 3408215) (lf 3408215))) (node (node (lf 6715398561535624495238) (lf 136355548954736) (lf 6715398561535624495238) (lf 6715398561535624495238)) (node (lf 5436448841) (lf 10335576090) (lf 5436448841) (lf 5436448841)) (node (lf 16040911023) (lf 8117261029244364079126) (lf 16040911023) (lf 16040911023)) (lf 3473791)))) (node (node (node (node (lf 1335431) (lf 1106004) (lf 1335431) (lf 1335431)) (node (lf 15637749925) (lf 123156979941422) (lf 15637749925) (lf 15637749925)) (node (lf 1728595) (lf 1022408385884373028) (lf 1728595) (lf 1728595)) (node (lf 974931) (lf 108861718052886) (lf 974931) (lf 974931))) (node (node (lf 10403045515) (lf 100064618512438) (lf 10403045515) (lf 10403045515)) (node (lf 11363464596172608782356) (lf 9298122883533751631926) (lf 11363464596172608782356) (lf 11363464596172608782356)) (node (lf 136903762043081) (lf 15235268670) (lf 136903762043081) (lf 136903762043081)) (node (lf 1711436585126035516) (lf 990910671452045344) (lf 1711436585126035516) (lf 1711436585126035516))) (node (node (lf 10256777044238889312262) (lf 1117010364392734806) (lf 10256777044238889312262) (lf 10256777044238889312262)) (node (lf 4228309039) (lf 1080990361923141716) (lf 4228309039) (lf 4228309039)) (node (lf 827491) (lf 7674701295563557027852) (lf 827491) (lf 827491)) (node (lf 3260721) (lf 104465416306736) (lf 3260721) (lf 3260721))) (node (node (lf 999903581216882830) (lf 119858981978166) (lf 999903581216882830) (lf 999903581216882830)) (node (lf 14027399365) (lf 1022425976594284558) (lf 14027399365) (lf 14027399365)) (node (lf 136905372803241) (lf 81367618813972) (lf 136905372803241) (lf 136905372803241)) (node (lf 3457381) (lf 8117459212916736180292) (lf 3457381) (lf 3457381)))) (node (node (node (lf 1613957) (lf 16107044869) (lf 1613957) (lf 1613957)) (node (lf 11142112670088899641358) (lf 9298276001523035996206) (lf 11142112670088899641358) (lf 11142112670088899641358)) (node (lf 51133264076869) (lf 1022421580158320678) (lf 51133264076869) (lf 51133264076869)) (node (lf 1859795) (lf 10335223834) (lf 1859795) (lf 1859795))) (node (node (lf 11745222795) (lf 112159246417996) (lf 11745222795) (lf 11745222795)) (node (lf 34638441930775) (lf 1026932871938080844) (lf 34638441930775) (lf 34638441930775)) (node (lf 12765570287955625000986) (lf 16846028880) (lf 12765570287955625000986) (lf 12765570287955625000986)) (node (lf 3293443) (lf 855774093315080228) (lf 3293443) (lf 3293443))) (node (node (lf 5972959257) (lf 125359359041636) (lf 5972959257) (lf 5972959257)) (node (lf 4765294659) (lf 9298194958719975735382) (lf 4765294659) (lf 4765294659)) (node (lf 134705812644005) (lf 127552744914956) (lf 134705812644005) (lf 134705812644005)) (node (lf 3440955) (lf 1044939574134423608) (lf 3440955) (lf 3440955))) (node (node (lf 8338730055520019054755) (lf 1835092) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 1679437) (lf 1022425976996937748) (lf 1679437) (lf 1679437)) (node (lf 2056429) (lf 882786895388934164) (lf 2056429) (lf 2056429)) (node (lf 3408241) (lf 8191345269503022563398) (lf 3408241) (lf 3408241)))) (node (node (node (lf 335877) (lf 963865983540641797) (lf 335877) (lf 335877)) (node (lf 8781442908838841073806) (lf 1008923976355463220) (lf 8781442908838841073806) (lf 8781442908838841073806)) (node (lf 65427317907479) (lf 11811971120) (lf 65427317907479) (lf 65427317907479)) (node (lf 974951) (lf 990882084149297184) (lf 974951) (lf 974951))) (node (node (lf 11879456909) (lf 1135019265344110668) (lf 11879456909) (lf 11879456909)) (node (lf 31339772813353) (lf 1035951073288568908) (lf 31339772813353) (lf 31339772813353)) (node (lf 1567303803656110156) (lf 6493893502061884063756) (lf 1567303803656110156) (lf 1567303803656110156)) (node (lf 3178773) (lf 8191345250811324891172) (lf 3178773) (lf 3178773))) (node (node (lf 14698111115) (lf 1080990363466727526) (lf 14698111115) (lf 14698111115)) (node (lf 125907840344261) (lf 1135032465456332900) (lf 125907840344261) (lf 125907840344261)) (node (lf 131407143297191) (lf 936826793187606542) (lf 131407143297191) (lf 131407143297191)) (node (lf 3490125) (lf 1044956066809086008) (lf 3490125) (lf 3490125))) (node (node (lf 56628540203047) (lf 136354072559706) (lf 56628540203047) (lf 56628540203047)) (node (lf 8117504253868195217548) (lf 1022435872735952918) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 8389501029) (lf 107762072190996) (lf 8389501029) (lf 8389501029)) (node (lf 3219847) (lf 127558247841886) (lf 3219847) (lf 3219847)))) (node (node (node (lf 1384593) (lf 918833288956182580) (lf 1384593) (lf 1384593)) (node (lf 434227) (lf 9150666023434607001652) (lf 434227) (lf 434227)) (node (lf 135804116066455) (lf 2056248) (lf 135804116066455) (lf 135804116066455)) (node (lf 1693419988264484920) (lf 120952453529632) (lf 1693419988264484920) (lf 1693419988264484920))) (node (node (lf 12013723795) (lf 136347495596039) (lf 12013723795) (lf 12013723795)) (node (lf 4228276267) (lf 1080981565829988436) (lf 4228276267) (lf 4228276267)) (node (lf 778327) (lf 936825693675978764) (lf 778327) (lf 778327)) (node (lf 3211553) (lf 7305793449980110340134) (lf 3211553) (lf 3211553))) (node (node (lf 120958896734348) (lf 125356003328046) (lf 120958896734348) (lf 120958896734348)) (node (lf 1035945575395639430) (lf 1022408384273760268) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 108807751488355205487820840) (lf 107761669537806) (lf 108807751488355205487820840) (lf 108807751488355205487820840)) (node (lf 3211609) (lf 122058407919676) (lf 3211609) (lf 3211609))) (node (node (lf 8486322024707295297670) (lf 810743596075876398) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 62127843418185) (lf 124805710135328) (lf 62127843418185) (lf 62127843418185)) (node (lf 1657386792527921200) (lf 990874387567869974) (lf 1657386792527921200) (lf 1657386792527921200)) (lf 98965106622469))))))
set_option maxRecDepth 524288 in
private def p29530 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x1f7436c4c9b834632663c08b2d8fa21c0249fc69512b51d96319862b0eca1a2a3bdc66508c21dec2a9476590da183c2c7859f0ada1e24297851f10de1a542e885f913d6129424d895b165a1d94330804f12ca24fc86e86b68ecb022406180df01b6336428583e306d2334c65f8b95175e32a401883c5011a0e2c20180af0eca2f363ef86d4965b249486a495b89fa13fc59a493f8c7a18cc18e832106460b541398a0c925b0c841918a0c9257008429784090a1e144446f836312120d5427e84d71f5d2456188880e8f1318cc315895b0f1121be31985c70c56167430883a50d0d1e2643787890c6618ac344859d191e245418889f2922b18f43158991056600ec41b90d5067521be3c4863d0c6618ac4368595191e1a2c63f814705662f3414b899090db18cc31586888f1318ac31986890d1643643c485c7122a21bc30b86330c561a2c344859f0b3a163c43648ef8daa1f7c376486f8b3a167c4778cd30a2221ba477c69511de436a437d0e110dd23be34a84d921c223ba48ac62b0c661a242c7859d0d16436403784a5094205145f486950a120df466c8cb709fa117459648ef925a24ac044486d861e1a5431e8633065e09cc43684a5094205145ad8b4514662cdc16b8b0f0cbe0c8c2108aad09b20a04808486d84ee21b4437c93f12820222436c69511de21b4191849b10de136464c84fb1232245486a48ef925a24ac86a486f91e623bc86a486d84e621bc43690d49933326c2858c988e0b1c840d587950e09438e38386caa1c31a54206841115ba42445a246cf8d9e04243dd86e4a09701ac8258782a1b72c1458784db08122afa3b3c06b08061b343e887668e131f4438450d98c6618ac4adc5950d111eae06e80888f13436c2e3869516a24364319862b0d161a242b6859f0b3a163c5b38789065e185a3c4c65f0a4225744ad84fd07621adc3fb87f30f8a1f943d58789217e2cf42508089163a10348388aeaa1bf135c58e50dd8fee432c85f50db9942436618e8323147a435e1398338a1ab09dc13a8088a15342a47f450d18612434426250d3885a0d341bb50d18e8a1d343c847798fb21de2867c0e3011143363a68744a1971f143d5505d864241723f7c7ef0e76432635886210609431e80787e0a18b0dbc65a50618a424182861c65f0d5d43062e6863f09a142fe1b78552a17b179c35350bb8746022285cc6fd0def1f7437b50b78e0642d6825806aa1671c0439ac7d10e691ce63ca8738a16315742d347b98bea185a2dcc7b90b713e4627186a90c5e132a3f1c4411f211b0e36187e2a15f0fe4300506f8bc641ba363c6c70fc21a6a84fd09f0ef11e1e3c386c70fc21a62856c7f10f0d42ae33186b2a09b01ac82682f2a15316bc34c50a78cc61aba255c2650661129e25380850955429633a812905b912262f1909c8907122431b8482a147198c850c3250d61427e3ec87f4a13b1a6484dd0692133197c35845578a42155a351c5e30d45425e10d82170a8d4256294852d03f11ed636387b50b71424e282851a8f1f09cc19b46c58d8a1e3a848c5e309b6423e27e86990fc21b1c3c387ef1ff9423620c84bca1171f943c45089877a0eec017508787720ed4017441988321e22842c56f0aa9420e83287f4a10314ac296802ea0ff10b428384d2a0fb198427f86aea0f71fa43aec7c50eb941e627685ef0d5541de2ff90758fc61f943df4ebf842a083c75f50739fca1ef2838c42309ae12f2837c7ef0d8e1f8426d8698a0db17b42ea506b8cea04a416b5069a0aa1fba833c643091541963ec87a8a0c71fd435747b78f6e16e2830c36f0aad1dee3d587c50ef5414e35b90530475417e2dc878d0f8a1ee282ec2810609416e1128281061941662108460a0af1e1c82ac7f10fc11c663e28718a0a71c643e287f6a0a303d408a504f85e201ac826c73720971eec3675049868a0de215cc03d042e06d40e842af855e18c415c5047809e086412381f6a08b04dc0758107034a410e37090418fbe1bfa81fc42d099940f606681a0a07703ec07c8644a0730a0c16b4fe38ce63f8a814c55d073a40a22afc5290abe175281bc651056540d60da81ce9d37014481b4e93a06a3a4c1c58e9aa06f0d2c1bb503587260e3c7474fe19fc20df4819c39707320f72814c04f205140c610882eaa05f0034000820d0385132626485d4a05b0edc2ea502b8fbe1c6a814c1fb005a0dea813c39908354096028839d0111408e75485fb1d391c1e3ef8706a043085c02781b503f5407e123901d809e08640fe501b880a022280cc6930bd6193435350178d2613c418c86470d5140561d38088a02719842109011a0221a843f086c70e761f1c18285b50c4d40462d685b10c4e0c1439fc7cb0fb21cfa0afc07d095105760ae815f005d403e3f8873aa01b0a04331830d20173fdc35850098242067220cc6c30fe5104e20980810831401e19182250d6a3fdc184500582521212801c5270a89400634a83b709a13ffe09481989ffb0ec4357861f09793fee34985ef076e1ab431784d09ff30d74017473d8e7a1b0c3f986b49fef1fcc7fac7e50e793fce31086b29fe309fc18245a9874616a27f7c7890d863fb63f986ae9fd716e43f987b78fca1eda7f4c42309b212f27f3c345072e19241b24fe58fe21fba7f1c5290bee07d42b54fe186960dfa2d1c225130116862d080870b45) (ReplayFast.packedGroup 6 0x1e163a587848ed71d2c3b5475b8e961d6a3cac7950f651d263ca87488e431e5439047178f2a1c5a386c7950e191aee3ef86ba8e9f1f7c3a747478fbe1d1a35cc7dd0d711c3e3ee870e8c4f1f3c31346d38f9a189a368c7c70c4d01ae369806a8d971b4403546c98d9601aa360c6c900d5004e36080128d7b1af400946bf8d7e004a35dc6bb00251d163a2874d0ff61ada842c521210914d628f85348a73147c29c45378a3e14da29dc51f0a75439e0289108869f14ac1a74c298a5230a2869c5e921cd171e34985c6a17b014486950978d2642f283fc527212d414601d9050a093014482450798d2641e281fc69520fd40d634a903ea053085c81a4ffb843640a20fbc04f03ed07e602781f883f7013c0fd41ff809e07fa1bdc05106f50dfe028837e86f301441bc437780a20dda1bec05106f907f602781fc839f00f40e744cf8d2a133a266c6950999134e34a84d289971a5426544d18d2a1342273c4e71ff51aa634986a8837f14b40df40c1809603022b5c5290ad504ae026812a816f00e405b4115807604522a3c5270a8d152e293854a8ad314a42b445678a52159a2b2c5290ac9158e2948562839b00f40e641d5807a07520e8c03d03a1074e01e81d286c700fc1b14361807e0d821b3c03f06cd0d9601f836486d300fc1b445498a4e15222a6c5270a991ab634986ac8d571a4c35546a78d261a9a352c6930d4915162f28544a1831a548605095809e42527f3c03f1fcd446e187833a8d731ae40095119862a0cea88bc0a30ba9445679a8f2d0cf63c6a889c37b0a560d3432251118c8a040c8874431885e10c4017510f8b9e17340549080a21b0b540c882d8a21705fc0bc8099016d44261a58378a20f18b431a86868487090c12082d4a20b012c027825ea207014424151018cbe1ada59fc65f0cc22cfa802c505200943fe27f8b3a995332a47da50fd8cda1214317868aa1f7048c250866d090612141cc834d06f11a4627e8b4a8d1f1a3c3148690a1f32f6c28e434f87360e841a74bdb89462f6a87bc1450d15398625084869b5319bc2cf86889b4739846d482991d0135066d28d4107da368a87ac04d009e0b72879c66f21e3048416b46c7807a00ec42586c721df0c3c1578914a13709cc63b46c78d8e09cc5de858f109620ec63b88110642426c01f854521d620ca63bc32706711b1e01d803d18ee1b1a444c5210cce43ba363c84b007e151448a86c710a222242ef87ef844a1fba62dc66f18b51b1e42589150d8d1fbe19187ee8d8f202419186c6a1df077c2aa46c7807e151440488331fe2177c36350ed8c5e11b434550eb8bbe1a6a870c52921c143a67648dcd05323ce2873c039007e10241f350e387623fa27f8c2251fe143862c7866b185141567c4902b83ae099411d4f898b1e17cc30947ef8d3641543f747638f8a1d8a39dc4fb0d5d1b1e363873a99533c042a88fa299430a343224c99807600f463bc315055d1c8e391829c8e7f1cfc3134c4f8406313a5cecb9d00d531b6318862918b70ca416a4c5786520ce2614c5f30ac92ef62fa82730c25251e33786888a8b149c2a2486d8fe63fd418247a98f521f643b045458c9216542a247899f363e242988ece8b8f171c01c803f10da1e242e88c29177a10241f284d5128e177c34a908f104d2ef640a884b0ada2ef440d479f8f8a1e7a614c5c7007200fc436856d0f1217441f0884b103620545dec5df007600f401f851f0c7a18ac1aa84dd0a662ef4614879d0fb21f9c350830f05360adc4074bc989fa1ada5c7c70303511b363e886cd00d521be03590e30385174e3ce87d90fcd171e3c4886d0ba62f242e3861710de1a54319862b21aa1a2c25084a5171d313612381f8988711bc23b819c97cb06a464c84948efb1df4375c7dd0dd52f6e25280889793163c2b6851f17911f263f287c90c4d2f26027804d0d2a18f4319862b0d160b645e48be917b60b0463f4bdb809e314a5e4c48d115622c427e88ad0936228c212836f0ef51d965f482c118a5174e3c4876510da21bc319862b0ba61a2a367c6cf00d52ea60d18b2d965a1bba370c7df0dc11b5636a902b04d92e861c68496973b2f343654b978e0206aa2e9c52f0d2a174c0708411081a0da427a8cd319522e541e38cd915a1174e307859f17921294287849b21b64094026804b0ba62f945cb83f117b5174e02585d31742310c5d445d3973a0134319863d009e0b642e385d30096097c6268c4318ee328462d4c4388ba310a626c04d0c6618f402782d90b8e174c025825f18ae32846364c438d2a13f44864b9d809e012c5ce8c4307e2313286ecb0309ba2b4266cc4db09b22af25e4cbc90b8e012c2e9804f04be0134319863d05b231fc6318be9175e314c650c2c10466215260ac0e902352f2634a808909422e3e2848cd909fa1a54495c4ff16551d96436858f0b3e1e2443785c70eca24ac30b493f96962b8c26b8b149257328419586330c561a2c34a892b21b6438486e80dd011204b42508147127e037434a80c1082a14240458097077e316c60a8bc9171e034c01980af21cb0684820d0410da9438686d8a36a1bb18cc315868b19421a5449590dd18a62ebc1198c62a1bb0ca40fe50db894a43662088088925724f4495894a9943328465fc31d06711cb63ec872c8f971f643e586268e4b1f9439247818fa21e0265bc6fd0db3)) (q (ReplayFast.packedGroup 6 0x17f2937c59f0d8e0222080c9bf13ae13644f540ff81fe0404936c6850d061912935c0c7034149a60959267820203fc32251af8b7617241f043e78b4a46bc2d543df87ce17041ef5265820e0bac931c7390dcd49061c1833f021249041ab52618aa2078a92fc0d5172d497664d8492a4b7144430b52598ca2153292bc75b0de94956793925387e235d2928c0e30839493e1eb841ca49b038420d524b823200440f0524984421a3a923c157099949161ce837ca48716ec2e483e2a4831d2c374523f8bf63f7a91ec08700fe106a908c5db242148ee1c486cca4730a0c90750678cea04a483390a4a46f19cc2fb81f50ac948d632786aca4670f441ec85d485b7083401a8045026642d2169c2db0c720b4a918c13b01d2115408e522f835e018c03287170e721c340f282ef0ae2071a916d0cb0da5482e06c920aa45715041b2522981d20422913c511095148960758108a44711f41bb52218dda1b84084521f801602ba90ec0e902121b7c37587c2a4370b040d781e4a4330d14626858906c91b6e5e686daa3c7041c8f1811aa42f0d141b046f981de054408d86ef0df14856320863505b1432630e85b90e821fdc864461d8c3a188c436c86d0d61484e10e81d0a42341dc34c520f8cde0b5285dc03f217548362a08368a417025c05b52098f3a19fa903c4fb2309481621284211619480e27d8b448e7f1cfc7f852018da21f4a8ffc0ef023147f606480c71ce147ee06a80cb1ab53c861c8838b1e4147e60198037006a36b28fbc3911975311e6568c470aa2331a8fac44102111e5636587950b0947ce2188484a3e3190c242423d844a08f2626c397189947be3ce87f4a3db06bc0e151eba0060d7c62651e98ada1a3a8f3d0690d39479608391e38dc21bb28f0c727053d477e10790b4a3bb17848dd51db869a10da8ecc3af079d475e32b86b2a3ab19bc8d251d383ea0b728c0c48d2301474613e87caa39f16dc1865037850640da8e6c3111fe11d2618987490d7d472e323868aa39319643e551c78c9e0c5c35351c5851207e28e1c2830561470606680b0a37f178c4da51bd8bbe27ba8ddc3550a7546e634c90690d651dbe224876f0fe546de24d91aaa36b1944801517d8c9245f28d9c5b3097946c63b78776a35f19ac2b551738c9245ca8d6c66b234946ae33691a4a35319248c54463891e118a8d3c5e320ad4696325868aa347148433387caa3430e4c8cfc0d5216f42dc0d0519d862a0cd28cdc087010612c257fc42508462bfa8ccc6e10d91465e03e84b0a32b0edc27484d0a3271dc43ce87cb08920a4c34051858cae46128c8c7f30d861a628c7c5df0d3144761db911ca31b138428c517d8cd645f28c5c5890d0d4626322918786920d828c2cfef097a16bc34c9183a0d21aba7f6c4d921523fb28c0c56d0d0d45fe2b6836b0ac545f62c49170a2f70c6435551799ea2115470951718ac615a42dd85f720fe45c40fb5177a0d21a6a8bac1b9039945ce33585890d1145c60da8546a2df0d141bb477386aa111c1e4875d0ee513b62769136a2db3a7474b83ed1ac945ae3a78358a2d3086c0fb5167888637c28b2c3570e9601aa8b1c5eb0c9a1a928b0c4050a39457e3ec867d22bb1e943e9515b9d423a5c22a8e0286bf17b41af9002a2b31f243f951578d8a189a89dc5eb227545561aa9070a2a7191c87d83a90d15454636187d4a29f0fd41f9514d8ae219fa8a5c4610ef21e2a390c7210d95130682b84c0a29309fc18351479d523a8433d8e84a28b15c47fec5e11ff941c626b90710fe1450e3f9908b0fe139867308fdea2831d3c1ab5057a0ae1a8289fc4ef0a3942a684586c3215144f632582b2a2771934801513989e21aa289bc5ef0d4944d62e086a4a2670c643545131863241e2896c6650fee44b43fa512f84e209bc044512da1961de42a984610ada1234347512b84fe0c32894c7750f41449e2f186988f0f178c26d8787224144962f786a6a24713cc2f786aaa243109426d911f875e12f288ec4e10995442610e81d4a1f7191c34450ed8442169286dc423217f0ec425e5071888e416e3b8878aa01b1b2c390826ca013140421684caa00b0c643534ffd86aa14ca7f0c5df0d413e46112830c9cc33d9433d8fd6989b0d141bd4c15891e19f23f8c3af20e11f9627785168fbf01bc87d477b8a421dea3eec40f21b51f6633290be8faf1a547c847d180a23f823e7c4fd1ff91f36190900c8f8f19d480247c58c6e43b23e1c04518291eee0278c4c8f6319b4730431f863e416a3d7c329201114ce28f8532820f00cc08345538a42154a0e2c0350389071e01a81c6838700d40e14359806e0d621abc03706ad02b601880ac815f00c405740b1806202c208ec0450239046e022811a823f011408f4119808a0462085c033021502ee02180ba83c7011c0f141e5808e07920f0c04703c10436019810c86b700dc1ad41e7808e079a084c03302110dc602483708aab14842aa476f8fca1dba3cdc7e50f351b463f886d08f4b1fc43d246bd8f761af23a9c7bb0ea51c563dd87148e171eec38547978f761ec238fc7bb0e3d1da63dd87688ea31f443d7474d8fa21d42389c7d10e251bbe3e886ee8dc71f4437147298e9a1ca23bac7970ee91d7e3cb875e8b731f142dc47b38f8a1f0a3cec7d90fad1c9e3ec87268ee31f643b847578fb21e723a5c74b0ead) (ReplayFast.packedGroup 6 0x105299cc3a109514cde06883c3015d4cd604780aea64b04dc992533382624cc65d4811aa65f0464178932d8e721bca579c12f24422bca995c5950bca184a859d0b305e14c9e3709326a6530e6c1bb53278dfe06aa992c0e920854c8e5e6874f078e0d5c00780aea477012491d4015802a00740445263a4c60432990c3c7015d4c7e02290b6a63b1f243d38556a44b012419f9164813b04dc912409b813602742ea531b874a051423984a8a63315041b1522b874648aa98bc23901754c5610b92d8a1bb01fc04380b7004e0d82367c0330d9d33661a48366927f336486e893e99b3336449f5313848a093c2ea524181d61114920531188aa046a987c0e107a2027405b530d81d60a64083530b8d964c2639c82eaa60f04c40778ba902310dfe1be837f0102009c060415f8102057a982c203035e071a90ec12f24394c0e06990b6a60317a41f252ff8142091406050438346410c084516f872e45ba80ac0e320294bf612481f9004a030297dc037071a42d297cc39f07a60d8297bc09501754bd622a8be68f3714d43cd87a685db04f417652f3813e4202978c04d009e4852632c15521012ece5d98c2318ca0a6c5db4ba3818e2e8a977c5fb18194bb65d8813b181d329631686a6962f15cc58b40b1878603440584ca3852e04e40834b21825e2bce074811894eb14a453a8b2106aa2bcc53bc56f15dd29d62ba857115da0d5458f4a738a4e14a45398a770ae629d2627cca3194a0e2c65d4c1f983e313c61a52eb827e04dc5e152e9819a484e04780ac9773149c296921294ff051c2584a7d94fe29f25d9d2e917720a545d952e9852e0a646124c1f841e082460f4ca387260e3c6514b89819a03545c452e787b60d9a5cdc04700862e6a972c0970181412e1cd904aa4e317649384b218a4e14a45928b1b963615bc5904ac1958a2b042b88abea5c7046c3be849294ff15bc53f52e1819a023c96fd0e5015931be6378b5b0aea2d82637c5710ae62d72634cc6f18d20f0c5c052dd8262046a96dc049008a2f62933ccdb199619ec63e524f8a4e14b410f81d0a227329c2218cca981330242218c0ea163149c2958364a09714a4295846f06f540c65e680ac998b0f4c1cf8362860f1fcc7fa83069963149c294807300e216925f2c0e1249d2e5e070841492af1674308492b89fa24aa47fcc0317fa0a645d848939962331422a8be29117149c2948687810a020c2d24583874e183c2b0c0e30835150e32686ac88ff195c3584055808a01546a9447ba096124a15cc6cb0e7240c202bc14508ee04aa02ac0491b0601546bc80570c9619440de8d8908f60e741cb8d91057235fa23dc6510c96011c6b780491b060b446bf847f1b220ae633d847b11fe35ac22182ad1a9106f60a28477073612b202bc0471ade35e402a80491b0641446a481bd1b12051423b839b095a3f9c32486851afe0ae402b8d90837b41446a48d7900aa01246c18543088635fc1cb81bc8a87011c6b78881053235ac15c853f0c92364433d88fe837b41446a480550092360c7f3834505a214f40de8d9088ff086c858447b8cf614c44ab42d1868a0d92166c7530f0506f602a8d790cf623fc4498443053235fc6b5854306c9015e6b582990a62222a02ac0471ade01246c18baf175a01540a28477073612b402b812b0056499c2b0837a80af013416882cd0d12157488940559aca011c6b780491b062ebc5d6805708f611fc32282cd037a01540fd81ff0432152e195833880ab01246c1844f1b12011c6b7855d1b22015433d8d7880b306a437f86e1020d0156029805500b22f9202bcd89008e35bc0248d8300a6015402b854b0a9e15742b086871b22160c15d8d790cf6245e17888f18e6a2e5a2c1cbad175e499c0248d8300a6015402c80571af219ec47f812b010a050c6a481a908861c046bf8751068a160c29783648a9736240238d6f0092360c5d78bad189a35fc96d92dd20423fec6b5854b1b2214c44788917091e255a96ec2d1059a19141a6837ea5b74b6c168868aa5b73fec34746878aba158434350518286414296cc1b503994b5e10c82210ad145a62b591690ac54b562a6821f20054b4e06f80e307c14b4630686070ba9067e026804b033d4b3e1db84e1099d4b3621284c4a59702242cf868ea59313f47f652c78cc61ac2962c3b709954b0e2f9858f0c21469e89084db234d4b068bb86aea57f4afc34784a3094a186e86a86198c3616ec30c52bf8a1e1a3a95ec5e9081218423ecc5210fb14aee3239096a5731a6495bd1510cf9457e290857322bd4ad63d287e0a56710b4240473b8cc21cea958c3f50ada17f2957c5750cf9459e7d991671fad4ab63fa879d0cf94aae2809034a5034a0429a52a98a02447238dc0cf04d202b45e6871aa54f1c9c3ce87cb053e10f434052a58ce2158a951c5870be61842950c49d0a354a7e2dc86d2a53b47bc358529ba30e0d841a28480a5331e7c3c645338a660f2494bc75f0f414a5610f81d4a5270e8c1b4529184fa1b42947c7f70ec60fca946c2830c894a2e2b682650bfd4a260da81f6a4e3195c2ba92710d614a1e3fb879f0a6a070415852858c720ac293dd27b0fed1efe3cd87bea41348243fa52838aea14ca940c79b0fa949fe7f286b0a4fb0a1c08882b2a4f71ecc2ff52798c6e1a3293bc3110d3549d683986aea4e715447ee5271a0e6))) (q (q (ReplayFast.packedGroup 6 0x18bc93c545f87261b32a2ec62f09a10f261aa83c8a8b715b41a89002a8b319ac2b147098e121b5c90954578cd24042a2ac67d08764a0aa29c56d246d514602780510ad51c560f087150de1513e04381f8a89b052ca1952a78cba09f4953544b836a07e2a24c5730cb2155265bccb703454d6604780cd26b1511e8f28118a88b03ac02cc13700b1510e0198037089951062b986590cfd507e290941e994300ac0168ca0a387192c8e1543f83de4fc29dcc651277150f605e80e4a877044415752978d7a1bc28ecd29723b1189e22387750c4d50e60ab8503099950de2109201280550d628092b2a3b3135c8ec54338a0a3ffaa18c02d06ba4232145c28b005d50be2db830aa85b0d54941542b86ca0f7a9bcc1f505a934562f79378982b196c60a4d139a2a0f0468945a98a8e1534110933d1fc616a2a14c0830b5544a6894844ca84f0fe42fe47bf8aea17641aa83f925061efc2fe54258a06055c96754238a06055c0cc819b20a250869058176a83f19943e5541d83ae0b52a0dc5210cb24b52a0cc48f0891505e07b8114a4bf0e841b04f5989ae50426e2c6cd24bd36fe6e28dbf1eb13d1626b83af1e89496692c94170a8d118e32d8462a8134dfca044405880a0d92a0bc3a306c1345e7a983c31a2d40b62f4902ca3a319748e8505f875a0f3a7fcc0df016d3d1682f94109b8b3d6422084451e8936fe6df843f1b892dc63288ff896db2dc45b4857116d950562ba8b6ea82711146e8541188460ebc261540f8b7650362e483dc868f0d1c1b3540b87420d92a04c1c905613fe62f690031ff2151aa03c1c9005d4fde84693f706c150161a38360a807196c2478680a803051c08a53ff80a20dd401751d38ce6474a7accf591b8e110c7a353fd8846130a9fdc04d009606729fbd08d010e0e8c9fb53f9a0fe07e29fbc1cd0a8d4fd632c85730aaa457433f52d588461f227fcc1c91ff142362a692d503991cbe39d842509f6423211dc2c704761c64397502b8be618548158c28a50b18a494253f383ea19cc16a528b8bee09749458564a11348dc7f1839d217a3a6c26842878c860a1c84484d2a7e3140c9f7c4e527db406c0ae84cd099e10d41de802ea03710cc1dd84ca91ef14a447b90808817102c80d53eb8bb215d43cf87b325060f042fe53e98aea4f9e904847ea7cb176423f93e38aea49ea9f0c5e713894f7e24d842d0f8d415682a90e0a7bb3f8c99f9236a7b715d49e852a9885a4aa2260c3af09b613023ebc6ab0b821f5a9ecc225064616e43a0878d061a189426153d582ae134a3cdc5d90ade1e6c9ea5177a2ee1ac286cc40f21b14f5e93b90c723994f562b78888a7a70cac19b4b178aea2c5a9e8c2e10cba19fa98ec521263949be2ce926ea323176c8c853bb8bb64eea9c4c13727110b361c682cca44b0e0c9125043826e410a932c13924c9402e331900aa73f05049cf5393872a4e4a999c0ef26654f3e32b92c0a647033499153cd8262068a9e5c13d24d547ae2f691eaa42f0e7c90b5071884641c2822c03320894e5e1109396a61b04e49865311826a4c429e4c13125c14bf606d92fca78f04dc084526184124982950c505254148661d19218a1531364854514d8cb245329e2c3a109594d1610f934483a3087c0e8537986364de298dc50f26354c661d19318a3db080c8f652838bb24a0a951c5e52545488e1cc9222a78708740e751fd819647f28fdc0d723f546fe2ed91bea37b176c8de53c18cbe15523e1c12f0f854efe32f85528f7708643dd5289842e4a2297fc0db25fd0156021805485a30e5c16852e581b24b929dec3a1216141761cc90e68b8f16fc2e35049872e4122814c03d2051402e190900b20b93fae2908feb213146468c892c6a6ff0a1c9bf53bba2ee4b1a9dcc59706bd4ede2758542a76b0edc27484cea76716c443653b18b2a19244a353af8ce615aa9d6c3a909614eae1b18027016d4ea610e81cca74f08842d553a58722035c36053a3874a12b29d0c39906f94d161d19344a73f19ec178539d810e02040e78025016d15a63388568a737011409a86cca36b07348da81cea73319242a3511781b6030497f9116a72f182c13c53958936120a906c3a3241907462a081d0a3eb03ac09d91f4a72708540a086cca72300dc3a686cd00120d5a9c7c001000605429c6cbcd26bd4e2e11992f6a71311148215387877e10529b1c0dd018140560709362814f088480a40a5814e02942ea5385877e4cf29c1c0e30442183c13c538187aa4cf29bfc285005d4df601681cea6f7037420a42cd859a0d5a9bcc4f324690f261d683c8a6ef191c27653758c5e18dc34547c5890619b43e28480a6e70e641bc42618016046212dc2610b96096a2c4c589246d4dc635486470c9e26522a1c5eb0a854dbe33782d6a6db163c347536b8c620b5a8afc665091e457a85dc5e90442183c85d83dc9bab176c93b47e38fc637529b4c2250f992bce0748af2a45304bc9145367979a4cd29b2c5e50a8d4d8e1ea80b6a6c30f149afc08d018a02ba9aec5ed0a8d4d6e01b838b21694d6687280aea6af0e6c0445355806203549a9c131263d4d461df9334a69f012485b534980564d229a6c08f266d4d2e04780d1173a4cda9a4c47706ed4d1e92b8370a68b15042d342cd859a124a9a1c3a306c94d061cc8376a67f0e741bb533d868a0e5c1b0533b87aa) (ReplayFast.packedGroup 6 0x2b72509c3231465232e18c854313c5232618c8a6b0a8613cc528948b2191188e24289d701da0a0c68a88c90652188a464cadd09ae0ebc3978b370f1f0ca4835430393ce03b432b848513ae232427988cb13c6147c26a83191e8a09fc96a87f308fe108c28f87cb0f161e3c1d785e128220c0c94f478f8f1e284a7a2c0ed090a195c4eb88c909e6422446589e30a3e1354211831914a20ebc2f0878f1e8a280a3c7c3270f1d422607688c909e6135424289d708460c64141864f212e0acc1588ae1020a0704465912916b9232e24294cf13ad232607683192992279a242c32901da13ac32b88cb063223242a1903704fe390c8dd83232112515435784f7090a107c92344858aea147c32b87c90da21f543cc867d182a50b424684851595422607684eb1466055c66c8b372112457c5ad51bb84fe03b42a185f908fe1fdc3f994550f662b742ee8c91075a0fe43db85fd044a51e4a4e4c9195ba17e420983f9192140de27583190a8629ac72187bf14a1232e07684eb063253244648a6f04fe150c5ae851f0cae390c57083550bc250bc4658b389c870c640ab84e6919313ac18c85430506193c46485c10562055c81484d10c6e514a465c421091e1b443cc876d0fa646ec22582992805232618d92348b5313dc35942898c4603b418c854309aa13cc52888c911961dbc50980ed0c9a425c2f58679066216a49d4931505120b54852867329651dbe13f84230cae11fc3fa87f30f3a1f2c84582e90b66148c2928c07098606940a6814f1c85188e07683190a8613542798657050640dc082876f299a5342180c62305fe0c02a68d06b15951dbe211848f0ede1ceaa67c0ed0632150c279864d212e195c57094cd89fa4322a2ac5750a3e195c3fb87f50f3e1e74a2a87ca9e8b0c8c17d430186023d12a64c5e70d5551ee81482d2a8a70a0c16a422d845a098a9fec5870c254b161d687b4a3930c54199519384e6096a74fc1f505a503b607689ea9d172cb408f4e4d86524672721c6bd0e0503b619480ec992b13a496244638bca400a076c67928f6129c9fe8c95233a3a2c4e680ed08c613a45098cc1a9622b7e3f08fe520f9118e0ab848f0842195c6608e4d1d3e118ca5887e70ee2464c822844888c7390c339846281db4ff432b867928f6129c64a919d139a3a2ca6484e9091e108415d8adf29621f9c3b8879d0892500c60a856d042a48dc0768cc9232503b6536926501da51aa56fc42114a20c4413f869d0fce1e748e48c1528a62b7aa64d3fd0cf251ec2538c95233a2734745848f1fa9418e32b86ae9d17135426e89cd02ae390c339908908c7118c509c3231425118e32b93b5232a13dc321846320c5390e7218a5115be09fc83e946b0fe9390e9da919509ee190c31b84631ba31fd483e4c958cf251ec253865727fa4674a6794cd0842123c64a94c909ee055c7218e8b033241446e8904523265242a66ca5f299a0c442f19176a99f19e4a3d84a727fa195c8ce84dd0922533652f8acb062209fc0ab9195083e5252a65c17b25ca066aa64c6571f1e32548dc86b309d2178c3fa919314a112462478f9285d312441748680a98b056c1de84d2a98315c49e0547ba7fa50be28381571ffd118e21087792982118a9fec32902024ff4a17842312564612a17c10127fa2cac210919d14ca0c4413f869d20261f9c191879d283e28aca3d8c14a7fb0ca433a94c5025240e40cc814b0202275c211918529160c4413f869d0fc242b4807942f27f9531e19186b0a98b19d427b812920720404a6284232309531653294c38cae0c448f386aea983045c16b42b984220ae28bfc65b091e10843bc879d08c245fc60a54bfa4ee263aa5ec79d0cb215cc8e484390cf912ae2b984ab0bfd52ee08982aea97317642dc52fd84324bf2a5bc21904f152d6316852720520ac25b2cae307f22d92a59cacb15c2457c56f44858cea10b40948507090952c626e912685170a241454cd982ae40d21a3c34719b2134aa57cf791f0219ec79c50358a0e40d292cd40724b152b6265816b09a552ae01e803b056d4f668a186b28fd71fac89350c99fde1fc217dc22527b2432417d929ea2530d542f09129237552a66f78fd508863ec2a53ca650502108ca4a54a5a592275aa51c4fd21b552863e5908b236551a67fa9468a93f13ec7f6549d946a15d451953f3865a4fca614c6731851526e2ba9283087e19f293fd27f0fc152661969038a92f106485f54958c3a524e3e594918fea1ac2a0dd09928361fca30ec5b50c39523e96a87f2a91b06740cc809f0181522e27e8a64a91305ac0b383e2a90f3de47b784431b9952161d084b0a907031c9835481891e2732a34d4690f9151fe0ab93b4a8fb0e7c1b4544781d204bca23547ba8a62d1aa3cc56d0ae648dc5ad5429a75a0ea4a1452918cba4a42a3bc28302260acaa1fc3a106d14a5e94b811aa80f00fc01e854ca4b3501c92c515588464552a0cc4212831067e2728503099a18dc3219463065a067ca1f82d4a8eb10842315473876216e28e4c521239151c634e87290fd910161f1840507c9515e2e68644a8470a04a2b4287850a0a1a967c15709ca140c9679422a8df4dfc322546d827e4b82a35c421283d51a62da86230609515e2109456a8cf0fd428a528b83e24a2aa32c53106b1518e01c803b02ed5186252849b02554ff626c93fca4f3)) (q (ReplayFast.packedGroup 6 0x151c0e48b7108624dfc0888153024e040a565c67d0bfa1234a334a3581660ee41f1486d8bda421c436802e9457055c0bc4a27828604aa501c4e519b125f6328927d0bda0f8c1ee80b306ba5024017494989ca055c28194ca90db0d741ee47b981da280a348c65124b116ce9d991768513108c1444543844a056a273c5f725490c7e00e8b6084471bf40d2415b860a431c35041598be6088a076c31f0632139c140815b01da150c21c90190cba056418e832b0b6611fca2a8b3715ba480c9ec45438502056418e8b4908fe515480c8b4489cf056c076831f0632532427994c909aa40641408b2b0cba056419589d70ede13ec5138acb166e08941d785e10a3e4a7a18fc15b01da0a04595865d02b20c744eb89eb0513136414840ed82b60a24273831f06320a040ac832b01da10e480c8159063a0a0432e85430b6728d45708b5c8a8711fca2a87f315ba422c26b94a288730c6489140ed82b20c740768b49145611fca2a87f7168a432c3d985430c9a17ac43684f3168e2b4433885dd087215b4a13431f850219740ac831d129225145a5842308fe0cac3fa87f3146e1f2c7fa831f0a46149464e44e782b60a2427383192032056419582810cba275c211897d21421fd43e5851f13c5139e140865d02b20c745a5842328362d8c19585f30ce228dc11290a10fee1fd438c87630f96147c2d98b5f0bca161c2b1902b06d61a448a74291a92616b493f86988513056c32e94a482b7056c32e81570f720a0481b8b3b06320a24273829113cd2cee33c84a702b20c7459d847f0842123c3fa8cc90f9540de66c84eb13d51ee60ad908913d50a464f187bf1361056e0ac815b0656055c0ac831d0502279c4be915f0bb64b1c8c893bb27ae1fd426a84dd0f720c3c4c789b1139a05e432885ed020a0a42721c3110c39056e0ac832b0cba056c4d894b10fc23f94850897c82b7056418e8157077e0edc8ca93b5207e18dc27b90ab0fea0a040ad89cd0be645fa648d3ff0ad5301e2ed869896c301bc08a4b5b80fa09e2570d0a10a3e523a556c04d00960652550d1e10fcd243e25884868873400c99e917085130c649db415981da2b8421c8aa10cae056418c8289155a150c27994cd150d0a260768ae102b20c644878aaf08722a8414484fd20c52b8621c865702b20c84570830f062e1874a534b398b1a162c0444ae182b246cc2a184d5064211fc3f9908b0872528c4eb4a6f8a4a29ba0d3c14d029e069a537c14d029e1af438181a5180d10e60ac831902b203b421c8a6f276e2ab2537c0ed121e10e4557815909d60c641448cd920fa2a62144c5750bb203b4a2a828904f6291c327928688730564537861d061e4edc21c461d85c20c8432b94910c3a4a9a21cca6f05c20c8448781591c8610e423f87f70fea1e7c3ce8ae1051251045ad443982b213ac4878281064229bc72182e10cae2ce423f828927ce1fd42b6872d0f3a0b1ca0186811922075c59b87cb0ad210ec21c933d1f092ce617082810cae2d7428f8cd9286e2ce2537c90f02b246cc5b0903714dd2d860ac8317276d2b865ae8ae1228a2d828d9c3210502243c8af48cb86420a0426584d109ee052c46586b2a2bf279c4f19129a8aa11fa487c0ed1342243c0ac908989d63d12595c42308422caa7c9c7f50d6d243e32b81590bce275c190828109fa243a7a2c319299129b60a293ac82b329b40ac41a78d7a069a64fc7e70fc21f2c85691b2993b05340a786bd1832069e38181a5834a018c0d34c958ae6154c1f585fc94db03b4519c3211341122656f9126845708ac945415982b229b2111c5e527f905664f581590cf2129ca408f9282b328cc50182230ce2056464e865d085a03b44f392c70bb651548c887f50fe6278c26e879d0f961b0c4d88439297e32547c9867d0ca211bc2b69170844705644f389e5258e176c3fa94bd2139056632e8c9f02b217cc7a284dd04450566216848909ba0562816c4e919b13d161118d15a4fe449a111c42d0d2a26c48ca902d0296088c3e6448993ca12240ac415b93ca05644e69099083e507c3fa41598d2a20bc41689e5136242648ca87f30296056c0ac8ff50f9a0c7c840822312fa17d48164a6d993a280c32e8a3313ae29ae211949294670a04501c0ed13411dbe3b790a6921f108c35b87f3211651a4a51830f09aa1aaa465cff70619232610d81fc90db077ca2447b989aa33623dac5730aa5106620c873a8edf1fd4a5087f28d5b3fdc23f46238a52168466d42a384fe0a8a255c32308fd121613987b88523123c21087710f3a0a44225430384fe195c180c323044a21b2148d45b18290a262ba85d90cae1fdc3fa94550f3e1e7429a82910cfd03b632b848513ae0c0c14480ed04fe0c02076c48513ae0c0c144865701da0c06a2a82ff89fa1aba076c48513ae0c0c1448623063a15d42ec80ed04f60c043b782ff09e6294217fc323063a15d42ec851f063209ec17f876f14a2280c2f786ad0c524de453683b10f6a1ef4255476f8632345432792870e765342311c5750cae11fc3fb87f50fe61e7c3ce908b250619f421f94a2851312144eb865701da232c2798a330c460c7424289d70cae533414446238652232c26a8657090a275c21180ed0c46232413f847f0fea1f2c2d987f3211612f427b84c302961cbc3b8944303321dbc094890e9197232c0764a33a99a) (ReplayFast.packedGroup 6 0x1d8c40c86bf0d761ae438b87590efe1d242be857b0ae6078c1b882c705ca1b041fe83f28e9311fc3fa879d0fee1ecc32e85fd0cfa4f9c1c882e50925137e148832108fe1fcc140865d25aa16d43e6814d029e14942918423292a0a243fa872d0e8e1e740d384df05c20ba4164940310924a5a26fc5250a46212426f4747808e011416544df909a1d2214fc29106260c8432e8281053e0a244e0881d10321d1a14fc3130642069c1408a6b225227ca148c29f06260c848c884d50bb611fc3f986c324ee4eec0d3829d05221fdc3d98989103a206c40f89bd157a052c17e817b255605e405589bb022213fc26f89c10ca21e4c4be89aa8f270c8423f87f70f661d8c3ae865d05760eb4a1383f91fd615b41f983cb13860dac1a89171200618dc2e088ca89bf464423f87f50f3a1fdc3cf865d27ca4fa49389283255e4fac06b82e505c64bec3c984de957b26f426a832108fe1fcc7fa87f50cba0a0418685b50f96107ca1c429f834e0a74148829e94d7069c4e4497d92fa02cc9588b708e8f0c8423f87f50f3a1fdc3cf865d0502147c9f293e924e24a0c95787cb01ae0b94171838d084a11ea355d1cf0989187628f85e10c4d0c4e18989c506261aac30e89bf034e0a74190865d0cf227248638311119a26ac4c484ef08122d749dc8a6b0a390c4e32e832105021aac211949505121874297829d179213f41d891430fea1fcc26a87270e5a1e743e5908b0a4a306426281a502961bfc0bc87070e8e041418982e127a20a84163820903890bee20482fa94d745ac51dc50509591aae0d3829d052226fc14e86790dce26f230ec61d0d5626fc0d3829d0642197451d89c1138a147c14089c914d61fd43f987cb0d86463c25c936913562d8c4bb4a6ba14e428427b8b5d1692283a51dc9c9119b136c68a46ab8c3a069c14e83210cba19e414087b9051240ac355851f14d518760d3829d052223344df81a7053a0a444e2851f034e0a74148865d0cf20a0451d85df157a1fdc3fa87f30f961b0c20f918f09aa187457589bc957b0a7455e4aeb844a189c1d588ca957b197433c90a10c3b1b9c30e4a3b834e0a7a466c1a7053a0a4433c8b050dce2c3a355caeb16d20d0e20484ef05f7146428e8505229a45ac256429f961a0a747ca41a7853a406419082fb08fe1fd43ce87f70f3e0a7c14e865d05021aac0d388cd0a3e4fa494192af0f960b941a18425059923365879079157d069e19082fb08fe1fcc7fa829f053a197414087b922524b5483c88cf119a16d429185251832069c18646ab86420bec23f87f50f3a1fcc14f829d0cba0a0407684f10d52193c8bf84d7199e4b5217dc29d20320bea313c2250b710bee14e82fb0c4e4f8435584f309e22af2313c29d0f7241e427894c913690bee14f829d0642197414082fb0c4e4f8435584f1137d273e32786a88c4f1ee426b93d9084613c427b8627091a145a17dc29d139e1ee417d84f10bae1aaa4e7cb0f09c62c6217dc29f075e0a74190865d0f72135c21184f1199e0bec7cb94c9065628ea14fc9cf053e0a741908b47203227625a3cb4727c9273e14f829d139e0a7c14e87b909e253244ee49cf96062c24271c4f129910a7e14f80ed81da26fa14fc29d0642197414084e320320a7ca6486ab0d5213dc28085c10c5e193c85388cb0fea16d43ce87cb139e27148bfd17f1381273e21089d12252273a8bfd3db131145ae0a3833522bf062c0bc514d8bd210241d483a1281a4af28a1cbc909fa525a89ac04d02464362815cbc909fa450a3ebc04d0096065a373c4e519b240aa30ecb4914390a7e27187d6853b0c3c19082810cba52443ce872d0e4e431c18083190c3a453417093d1053e0a7416482c7041244d43739228a26b06bc89a4a05862a28128a7c2730a95453618a899696c710245b1410ba332042a8a2c5730fb144d638b870d03c645340e251238dd64b7230ec31506320c3c30e8997218f19742d95089899a133c3179134a10f13fc35b5037865606622d9c281064216ca7caca03206d2b76281851885230a4456e9086969713845a547e38fc63e52843c7b9206f19e4815c4e50a06055c5a28517028e05e2721c5c10b92184a664c6710bee15925b1c5e909092d1628b93a30a312b761488a030f7120a619d904706690a461488b4513c116a607b94008acf102430c435d8be6159a148c3210cba1ee41ae89e1105227745a485a915ba15b41408321139625ec21090a105221fd426e941f135e276c5afc5f3257916a63e98b631fca16a45ae4add982a272a414c7b913ba2b7419d8829104e2d7a5b1c7d50fa61b0c7f294b1214228425b0c521245a22225afc27521b2158a56ec49d15b9158e28292a10a36126486a43738b2219c42f983730ac52d762778b4b881214625a4c27327a50d761478321050219743dc912908fe1fd43f987710d8627842ed94b106ba2d244e5857b0842123c3e585b50a4630643e69045034a112c8b586fe86bb0c848c884d508fe1fcc36194b10bb60a043fa879d0fee1ecc894835d135d2d2623f87f70f6617fc5a3c26506752d16721898c86bb19742828ad1159615b4414882706ba276259dd051032d189e28f83550c4d2cde0cb819906564b924bec3b712f91c7638e82689657055405f819a95c3054c093819895bb048c089814895a302cc0aa817a86bb17b4328900306ba)))) (q (q (q (ReplayFast.packedGroup 6 0x14d42fe838d041a06c41fe886e8f0f0bec32780f30f0e12342f58b148f0f03cc17d864f08762c348e8865715660bfc3fa879d0cfa15b42b88b2316be2c5221dc2fb01e6193c317908916290bee17d91d108761ee235cc0ed156d1ace0768aaa887718bc07990890c9e278217dc0f323a22acc325864f0c6210ec35984d50f7244fc35c831505f51ae65a0878f01da2ae2359d1d1097f195c7f790da88770ec439791d10f72193c26a8ab3091e1ccc07986570c9618c4314831505f603b455c832905ae045ca3a909f05fd06ce24687c70f71043646687b881e7474432b862f0366043421d80f31fda1abc3f986c3296203b44668a8481e710ec079914f23a2193c25f80ed141912fe21d91d11566193c32b851f01da0c8c54686b70bc21fdc1d68626887703cc8a791d10cae193c14786290652514c901833903ae0c3c132843b0766281221dd1d11566177c9e7410d81e606cc8a7864f0c5e043421d8a231436283c3c388cd143910ee8e886570c520d4c19494530672075c13283b386461aca1a9d1d1055b03b44cd410d81e606cc8e8865715661944327828f0c621e3c28283411d4e1abc3fa87f30f3a1b0c8c784d50a32145c0d2840f091a1bfc1b486810cfa1b847d9813d021a14c46f882ad1dc90d060768a94836706cc1a0864f16290d0655985df036603cc28f83410fee1fcc36190eb061e26ac1d686271692287a1a0d06323a106ce3dc91d081e7474407987b9036603cc58941b38c9e03cc8e886571566418c2ec85750fee1ecc2fe85ff04ca1ee48f7911b258103ce8e88ab30c9e2c943c990630bb215d43998b1f0fee1fcc0a0879f0f66422c94185350bfa17fc01b820d06822bd4a2a913f1ffa0d4c21d81b311ba2b6c25e84bf274a0ecc07986b895eb17642ba87b30bfa17fc06b879f25060e3401b8ac7120e2c3423d83af27d61cba1a0d1d1156615d42ec90630fee1ecc2ff82650fe61b0c32b828f2582463c187913f06620c741a0479395ea1e4c561909116111e4e8e88ab30cae1e4c8c1918e95eb474432b864f16ae2c9c8648af4a3df0fe4563513fa27e418a8dcd0c322831fd4829d06523a22acc3188629283a530238ec13d233118761d6861c8d67089482943418cae1acc3fb879f0bbe46e4076851f0e664f949f4927127d64a0c0a0821101ae0e449c883410e391cce32b906323de4aba1a0c62705d60d048a08732a50f28a491b8a9ea0d341a435a527f82d20f7292cc3210d6d282e1908a0aa4970894a394ac589b2136c5625235870a100a82bd0e309b2415a8f2c42306aa135c2264ff381d204bc8f24305875a16e43a087f71fe60c128ecc35523b24772904c4e50a3147468e8864b13d1480e1948334a3a3192c59291d113bd4806330949ea3a3192c4e38ab323a2478e2ef84d9211d47861909190a3a3192c32789faa39f15bc3ec51cb89ba3ff42e986a095671944559864b13e116ce33185b2956719444e087b90c5e233432b8ab30ca24b244ec51c7864e46ee318862926f146ce30585d4a33323c41754aa381da2a8a8a8d1512961465e2ed9449256a1a628bfc3a50ac12dae1d8872e95671944325864f16d6467419480ed156544fe3fb87f50f3e1e7489f4b258c5e233258fc6572412418a58dd0730d612c6658c8b250ae22c7a58bcb17163545ee5938b290aea2c728b8c5730ade2daa8b5c5950c3144fe32b949aa2531fc494c91dca18f0e6c1bd50bf87da388285dc4eb22f542be33086aea153055c80050a7827a42da850c66f0d154226281911ca10f179c352502b8d6a42a43f94feb843206ec12081f69fd330548f7873a8e271bbc389924a9f2b023405d4d158c8e1a925b4c1a3165a2c825a3cf2d1b7a110c791410b827603ac08545b78b6e0f323f5c6c50fd52ce621284f9217d16d62f485b495d70ebc2dc46238a4e188a56bc64129692af61c7946494d717b4a1849cf842a4e7a4bec0c92715233627294389197198484345578cbe155a426c66f239520762f391c68f9b523406d819c8f27136426e8ad68eff13c40ab850321111dbe1d284148eb3108c26c8c9f0d4216b42d787cb0f163fa23a4c40907c60f7c92183b526864af20f5c1eb199116d6204861686171e2c3c887cb219a16d418547478bd2184485d86168e5b14645a284b5810a12d2393c21d06750c3618d830c8d7f13c48b146ab89e23d1232ec157232917ae204913e862f193c18b86a88b6317aca0345498b0e152226fc07d082912ee0409196896b01f420b442b89e245ea214c3f50a350d8e28285168627147c90092ae861b13c44e742e582ae065a164c0e923c50b1e1128304853f1774857429d868a0d8a148cff521161aaa114c509032d078e06690b6834f17744dc414d81a61c1413640ed81da0a0432e8321062611fc3fa872d0e8e1e7439381a7053a0a4426f81e30296053c0a6822905c24f6c9e882c90d0215f42bd8227084a13eca4a91d10ede0c44291852509aa212435f81790e1a04140e282a0845308a426f8a6a8453078c0a584df05220c84189829d0cba4eec2ed9191119a0bf426a84bb1fd605ec0bc9463053e207c4c489ab1386044408980b3016a2ce45b84227826a4b8a0f1c28106420c4c23f87f31fea0c3411382290b6e16d42d8936909be0a443fa865d14d646443e584b5085610a4212865d08fe1fd439687470fee) (ReplayFast.packedGroup 6 0x1be625b845d0df1503629385290c1e43b2a04c5270a564d0aa03ccc308aa2f82226c42108994506294904897bf336c8a08cbc9127224c5ef845108a62f625efccad08ba2f7a9fec6db0159088e3758222a7d7033499944878c6a18fc0268051090d1a962de862d0d494fa61d28a7e98df149c2948c6ea7cb03d484052bd80964af21bdc5290a560dea249c4930f72125284ac219049242529f1c08f019e02b23eac7d50cf94f6e37f87070dc204e41068299020e00440e153d78a4e14b439953b98a1e132a299c5e10a654ede04680aca76717342de817307ba482a9d2c50f09514e7e0628f94a71703540d1537f808e0824364537987024a0c6275349840e0b040f0520781a61c14134517b8b8a16f4903934922f6184a9a4d3490b7a2ef42429357843641829a4c2730c6a18b43448c7725694c2631a862d21b61a22979c5710ade27da977c5ff20eb41d42b250058c5a16f480252e38c6a18b4344868b028e2c5288dc6350a4e14a4316911b0d114b1e294852d043207ea95ec03b0a5a14ac04f80f7005d4ad6294852d043607ea958c6412557149c296862d27860ac265bc0c7196e4bda953cbd517ce15445ec48f191e20bca952d2a5181547de8fb8395072632e28fbd1f7198d3316293852b19894a965ff8551182d30266048bb0a543336c6538531186d4a5e1c88402a5170ea4941c2210f0d309e6168b7d0786309a640cb8319020f0c64251278a4e14ac858836709de449a8e5c5df2395444e8898bcaa42b08cc5ff41f9843607e2610c20d04223082903c5290a5a09d413981f8a3df18d4316868aa3a30844069826ca39318d432085290a5a0b5c3dd9214994b16f465251c7853249928dcc035041a42da3c7c5cd0b7a1e3a860c52d0a564302617c299185d465e31a864105ae4854193917aa30730dc63e8299179545ee10d9094a2ef149c2949169810201fc2d250c182ba43028a0c5fb18c144fe293852d278544de60b92ef1801449e2e685270b7a14ac1cf83e306cd446e34583a921d943d693389f6a1e303f497950db8c6a149c294862d0b42086c34590d78752169285dc4bb21530e9420d5061874e1e1a829c0cd1fdf04dc0d04d8b8a0a120a3d5c3a50f552d7e2ed908e96af430c841855696831ee44f44b27805a07cc1bc48e78f72239a550caa10d412c962129206962b16742cf8088962718a43178a92961b105c2889086960f3f2c6c583ed1f7d2c0e025804d05c92bf66c383f11f752be67e78fc507da363a57ac66d09612b6e037807309512ae6037807309592ade32391369567163ca2c4a9f87364d2402b4a93809a01442454a9188a211547144a2180a24d5a0ffc52d03fe312a50fc4db224d1cb627285030e5928761909422938718dc3218909865243c2396d42519b21cb247ac4ef13d10a4627d842505221fcc35b437b87320dea46ec66520c1227607986950b9a0ef4a37486f8d2a515c269464b886610d42e0864a8fb7055c27590bb06321704a2e86a88f6f108c3e547938a3e52e23c7c0b307c91e1e29485270b4d1a6ea5885d323b915ae19092c68acb176c34d433386520cca1a5c56b0aca0d2c99f4733843e073a348c6250c3e194619187451f21193e079803d00760ad2325c3bd076e1a4229ac2830f1d13860768a9e8877038481344018be645a2086c10d07b906c62f48409076e13841ee410d82e60f82079d1d10c5e06c408680f286a70c3c87540f38c6203cc3c7840123a20bee076899e81e703cc27e91d105f603b47268a9685f713fc07942ad8cae45da0d8c353055a06c407984f723a22acc317843b05f6287a21dcb2506a50bee32b82fa86a726f41a980f30c6213ec3c789ba85f7531c2ef851f0fee1fcc361918f09aa132c1d58626855b474432783410c9e03cc318878f09fe2c020d8c0f309ee474432786310c5206c44828909162a03b454a832705aa07bc27e93ef161906c631480f3055a06c417d8631064e18a416a81d70576474455985df046203cc27b865721ae100421d8b090ae2414ca6091970f82432c26a87db1595100627e80f285f72c0c19384fb207204a457c41b1855a474407980ed03610ab615691d1164a0ae60768a90855b0ab407984f70c6218a419391c705aa43d40f782b911ea4fbc58842b9a2824262156d1d101da03cc18e84f70cae2acc147862f055a1fa43f3879f0f661e7417d8a91113a226c88e8a8321ae2a4c9f585df0aea484494192af0cfe17f41c6814108020ae217dc31d055a1f9c079823120a613fc29a42ad81e613dc559862f231e135492341b189fa2a3a079c2fb23a21ccc15683292372192c0798651062a0d0c17d91d103622acc2ef8657239209943c38a2127c61aba3c3c2fb238e270a399c73323a206c455985df0cae147c357924b0fed1cce8e880ed0ca218bc079908905f62acc3258a8f062a0d0c1948b09066246e4132843b06464f92328d1d103622acc32b86af0fe61b0c8c7864f09aa03cc080862f215114d6318878f15fa46ec50d443b943a2a3c8e38b0685f7474432b82fb0d5d0ff698486f285f718bc07991d1156606c43f986c30f7242248c7913f21d60c3c17d86571fda192c19a832906862a9a17dc0ed23a106c68e88ab30a3e1944325864f051e0bec483890308762c341d8878722f62c9c83185d90e662c7c3fb87f30f6e05043cf87b32506)) (q (ReplayFast.packedGroup 6 0x28ee01d803f1bda110c7d74a3992da241403c807700ea01ec374801912991d6e03c807700ea01ec3748019120a25b43ad893b129b1fc436287f920c51d6e45c875b00f201dc03a807b0dd2006401f894d078e3eb47d9884d0959253645c807900ee01d403d86e900322414272894d095a21347ed494d807600fca5448b9968224123adc905168201e403b807500f61ba400c896d120a00ec01c803f0eb6123c491884d19de110c694484d80f201dc03a807b0dd200644b68657120a1404864893a8eb701e403b807500f61ba400c8905007200fc3ad8d251a5241c4256850112751d6e03c807700ea01ec3748019120a00ec01c875b109a135c222893b19da33bc28084ac909b01dc01c807b1a7228ec69a475b807234dc01c850b1a791ba6374896c8eab147c3e5474b8bb61a7a260c5e309811c46275864722651bee1b790588dd303b445c46df8bbe20ca35dc08d018a4ff47ca437189e244ca00cc37101121aec094832d00323a7c1bc867502520cb427b848b0c8641aa35dc371011213fc411466789ca055c0bb464da2a230522d8c64d0b61193e141864e8abf126c426439781e60a0ca5543718096013427b832d03390a7606d94b681470e5c14e40a18182009c01280a10146157ca27837883d741240f5916e86b7032c9ad41538cce2d82092ca4f09b22932031c5c50b7a2c5430940539836004e0338367019a031c649806317122dcc633909517222dfc1bd8b87067e15440098b7700a62de4077812502a60dc492b92dc82a70dec5c3844f08ba11545c68b8b0a1e053e1d281470951049603180cd00262ddc5c480c716e6324c84a8b7f18ce2e441bd8b870aa21904294862d16ea44fc5c082b523922df414c82c11491014e1b3837b170e0cfc95e818916ea2e3422e93470f85004e066806319262e246338b91018e2dcc84a8b7f06f62e1c2a88053009643c4009405386ce149c294803d00a62532009c063019a031c5b98b7900262e0c17c818d1709014e2988b7c8027004c01d934300c6033464980c716e642545bf8b8918ce2e441bd8b870aa20d9c89f8b7d0a620cbc2938529170a02fc1918a38802703340318b791926031c5b9909516fe2e246338b9106f62e1c2a8804b06ce149c294913f16fa14c4009894d031a42045c2812506422ac2009c063019a324c0638b73212a2dfc5be81af06ce2e246338b9116ea03ac1bd8b870aa20cfc0298067006e022c00986bd0eb61bec0c7837102a213e45c6406399260354061836706a2149c29680392786053c58793b3185a025c642815317e6018c9a18bc1053641120a9c36706a217342de927f016d018e06a814f17ba088c06a814f19262c3c0258039012e42040739095188a018c08c82c51869053e0638bad029e012c01c809702a642020a7c04b0072025c8408c93212a319c29685272786014c0618c3f018208c435d837b029e0d6c61b414f81ce0d9c2e6863f0c822f3c0818bd317aa2f64953816f035e0cfc93084d1029e1c421bdc5290a564dca1adc3670d7614c404b8c93009600e484090950c6a18fc32085270a5218b49a1818f024e21bc1bd835b178e2ed43748bbe86b7025c31a80c301821904316863f10de0d9c2988231009600e484080e7212a149c29486df05360d6c6448c3d19061ba627e855116990d6e1b38531009600e404b908101ce42540318067018605cc05b83bf06b61d543a587170dd204242228c49195e06bc930435b86ce0d6c1ac8445067e32ba36fc06300ca041c36f86e50dee1c2c98281c717da312c00684fd02a11aee6498c6719b5053e1b380370a4e14a40d785310d76053c5a64c67874e503261fc097018603046498097009600e4840824d0446039c649909500c6046461f82c50582319a61fcc3f057e30ea38ac7150231324e0698c6098f30e146e24c7181d6410a637c385216931761c490b4986b324c617c24d25c9307e3708bf58dfe06921b3cca7277a329ca048366974b149c29681ce91eb0804293852d039e307a367d3670d910d9e6538c6f0a4e14ac5fa8ba506ce4b9c5c8468d81d61b3a1b3cca718de2fd45d286350c5a1a34293852b06ce0f6c5c58b810cf623d25fac5270a5a08045fa8215041e073c6114bf598f208441068c5d227e30d25d2cc1b18e2329c6378cc523ee2e9460d80cd0062329c29382d1269e32ca5d2cca718de33145d28c1b019a00c463891f722824d3c6354ba59836033401886350c5a1a346388ca718de149c2958bf5185e2f0c1b382d1077e32b491d86d7174930be33d89e9194e149c29584ef06cd2fd660d80ab0c6a18b43468c71194e31bc66291f722822fd433d912713d12fd66568215183603340188ca7009248ec36b80310d921b84293852d0a5642c41b38087077e02bc0058107039e30ba5d2c0af26be023c5d292bd17e94f9610a8c72929f149c29485750ae6253a9a1c04d27c931be65385270a564d0c653941118dd11ee22a847aa5eb01240238c40a20f501c6574c6f8b8a16f428e910713d218446378cdaa49f499c4f44c71827e2e8e09e8c70961f03545d14a7d962215c45874a5993d21ee452c4a7b998e4bd46594a738a5229cc53e92f30aea29ea113c0ef044d0aae155924e94fb14a453e8a72a83b171429385bd0a5216849418616a83732ec1f68cb2859304bc1644c6582a63192a08c39f2161) (ReplayFast.packedGroup 6 0xb04a234a49819e08145ce93e294771b940074063852e499200bc01700c528e600b92e29443005c6324a0b802e4d0a3d5c0170f5525b600b90c092c3005c58a489d802e22724aac0171441186e00b861a92a3005c89a494d802e32422b1c0170ac521b600b886c8517005c145493b802e4fba49ac01727fd24ce00b8b708817005c205492f802e4fb2143c017050d23de00b88f69247005c9f84915802e43620aec01702b9029e00b80a6921f005c96548fb802e4afa46bc01723e510c600b843091ab005c89748c5802e442a45ac0172221229e00b910e912f005c87c4891802e2f6a3eec0170fb9223e00b90d490ff005c8404879802e4092017c017005d022600b808888f704d423d486183be218243ac20504223bba433c32314151f4e9e892910fa5218646e90831195215e834856490a7005c1d290ce90a304cc08c484d87aa4372408c049102100f613f803c909703349e642918cc20a421e4c5e107910ae63dc82b88b570fe42d5435b80860d6a1a5c5c90695211e138943c83ff14a40ff48418bc24762007c12f001d0a760758ca28493092414e483b818e4bda419c0f328ed20b6079927c856303cc15842b781e60ada159c0f30565194e0798652904f051c34747498bd21d220cfc157033d208e32b93e6903700dc912481594ea0d9a01fc3452681003e0748106800f0f0c9c886d7015e001c007803e90230354637480f8786179a404c64700de014402680730c5218bc48747ed9a023a641e18e908f531fc494c8ffc856b03cc15a475b9936124a3a1c13f035501e62f4807521c214a42e38f89258601e47f58e9b25a11d0622e93328d9f00c436746df818e31c2363c13927b640f234fc38b006e035409e86c88d37033406a8d328d33154c3d483f28d2f0b4c8e282d68c9f195c32f8b528bcf033499a45b187160e4c7d045af806600c467345ab875a0fca2c8c20705820bc4996811e8b130e341ab455f806a477a2a4c1350235130e3a190cd0d8a1fb426185af0d3d150e00b808904421a22279c017014e1a22275c163032908de73e8d5d07da39ea11ac5e50b2a4e620bec2d70f760b6203dc2bf164101e62f485f3080e1644308403f806e0f0c1c59164807b0c442a1403b8bba08d411b829f258a1ef201ccfb10a623b8a00cc6472271005e00b8c990bce1624407884700320894180900b0cc22044411855f1059006600c8c99101e0a542a440198bce005c423864709e600f401f8ed100321a9c2f7881506aa206a00cc3190bcd005e03c801900f6179c2d886790b56195c64c8589002e00ec01e80390eb6203c2ba832306024f9c14a82971b6100e632b85e70b6200642c4803b00722544447851f064609fc18086b1061e1fcc7fa8f9111f6052c96a817d09d624ca2f3c0171095152601d803d1d8e0a6c6e4430184fe0c0200cc019108e005c425881b0d561ee200cc019002e4aec4254019802e212c18d85e7061e16244078323044a09fc7f883010e82195c32f8719108e415441d40178032005c2ed85890c9e1522333c3110fdd006600c88091022005c19286672775152648a87ee802f005c40d40758be62aca00bc697002e210403a86c70d3201d464c803f0a8a00ec40788330d360d546ef82991e9106c627e905680eb1b7c3278019104e06c432b865f10f222444b0807511ae52c43f0900f072d01d62f4854912aa478c03a8934904f1fcc7fa86c32962209c327801910ae0e5c43f48278fe61b0c32789150d3a2d0426a90d283631b7c41394c7003200fc42b92c90362219a413c6b1063a0c8ca5887e1215a006441388671fda48047ac84f710c2052c7ff482791aa13945a046df8032214c45a8657298e22d432b87f30d8652c444b92c900ea229a1cbc3232399005e00b839701da27da1cbc019002e21d401d803921461fcc36194b1072e463c87584d5061e05fa333c03b007a43ba00bc0170b11152601e803f0a91162600c8808802f005c85187f30d8652c433385890d2e1b1c2f48c9910fd06c60d88b408ccf428c33186df0cce211a36fd0a30fe61b0ca5886990d2e1b1a34cc5e91029199e3fa879d007600fc1708681091a1ee42728dbe802f199c00b869901da24d234cc6632591199e64c8663003221d44998667111d005e64c80790032005c15d81f70d2e438436385d70bd2209c21184d90d321f847f290a310a209f436f48278032219c49788c5064a137484e46df8cc613f464f4667864a09f4144458981da211a00cc667109a206c00c92c9104d0066331865f102220ec40d884d1246136400c85890dbe423a491c667104d1d5613f875491ab055ca31439792a2235432483968ccf20b401d80390ccd2416079868891cf108c8a1484d8032212c80b882c8eb7212c279c5b110650e5e01e803f0bda153203bc5e71a2901d601c803f076e13a49804019908e13cc00c830f01da24541cb88108033211c076881109e6211c32b807700ea01e403d80190eb6213445cc5db25812136423881510822d8c473475b80f201dc03a807b003213cc42386e98bc64f3a279c84b0dd2205401d8039063213cc0bf46e98dd2211c3ad80ed10211d6e40d807900ee01d403d80190eb6211c4a688268eb713ac01d8039063205fa374c07700ea00ec01f807900f624144b686e9003222e43ad848f1246213451c893b09ca28ec21f84411bb9))) (q (q (ReplayFast.packedGroup 6 0x467419c879f1322099441b869d0fc2403c1cb897f213609bc13889ef112247a490842f5803227cc17a89d909b2270217bd2e503290bd64f1801913e60bd4a1289b285eb13744e040198632278c00c9131136500664e0801913e2195c4f184f10f4a27641d7842309ae1e9c2158ccf1efa175c17a82f7253d1e9e26b8f968f4b1dfc4f140198032278a3d0c9a30f4227cc3cf85b28f470a140e747a18f42405c4f147a1934603b44f8479f86221e6e8ce899086130894191830887770eec44e47998ada15cc91b89ec8f2f1c9c0e74783862a44f23bed45112c50dd61ba8c5686930e8c1a483648eeb134407d81148ebf03ac8e3475781760ac414281f68e5303a46514725826a0e1c22a849283530afc0d48b2d10a11c5609a84950efa152236ec0d126691b4e07781508ba71ea48c0915481770a0c158400d840a1c4c36e80bb0016003438a45ab828e4ce22c9c2bf023d16160778453023515be19186b68aab1924344455387324dea29dc319257514e619583348893112408282b28a6f07249fc4513842e512a04dc09b016d14060f6859318510dd6484888e845b0e9c20e40bf865a04a47f181f50bee474c1ba828b017e08b224bc2c1260d115e0188035006e00cc6d78ce907b636b2151c001061e0c5422b82a31019115e18c8944854751c4151444d875e1cba225cee71dae154475743cf81c2105a1e5c037161e3daa1afc4f100ed0d4e3ec908320f90b0e1b784ff0ef50a8606f827880032c54000884880c340eca00405d8cda1a2a02dc4ef0a310016337868b0c621a3c62b8909014e146a000c845000a20e4000805b09fe13f44898a031251016e030805d115e197c92c87f511da197c02d865f20ca47a42a9406180ba22bc32f852106d60dbc489849b236e0f2c443892904fa13f4476805f8846455c871405d91da017c02e836b06de244c24d83cb054224a202fc4ff09fa244c9ef892880bb23b432f805b0d1e47542b688870aa61e9c39282a280b700dc019848d0936244c21090592362112a000c8390cbe211432483cf06de13fc83e87f72196154c2b689470002226c210912c800320e442283cf06de197c83e87f72196154c2b687f50ef21d8c27f8b5706a6192400280310066107c000805b0b56017445e88030bda0d7c8f590031a5e37941ea88271f7617ec79388d510b501763bc8421058651aa02dc05b00ba018402f858510e61d443cb87010f06113416281a906563a32000c84510720dbc32f907d0fee432c2a9856d000a000402d806100be00c42fc85450bca2ef42c28c4d0f5a34bc36c92e50176360a161c2c308cd113602e806108ce11942108496883f0c9443043cf90420d4e24d866d0c921a2a150c5d320b6438a002c0050542178458a896b14ea1e843af835311f90f2e33694348543001441c82a10796178453a87a10ebe0f3c55884d509ba2384472849b0cda402428092b320ba144a1e5c5e114ea1e843ba875f0f321e9441c8031006e107c1d68ab1239e1f641e584d50ada0fd428e84a50946200c30d88f8879f00c401b83af09b60f3a20fc03700661374226435389ba2ac2150c65f162a0d4c45b85e1006a00dc29d87a10eea107c1508902883f240c2f08037006a14ec01888411272140c3cc87a50d1e15b49df836b0f421dd47f2803700660c843e286b71242114422b844a86a72c5401a890323ba1e643d087a50eea0a84347856d0cde1a2c318855503ae316a150c0370066123424d844b08422482002c839162a21141a988db083e08c45b189670cbe176429b87990f461e943949085054214e445b8327000914e620f8b6312ce15bc2ec85370f321e949df865f1fca1e7c29083210d6e14e444a91b706de248229cc36b04fa1b4c22b892109361f12150cb15083e2d8c4b385d90a6e1e643d28505239e2482002c1d7000a017402f803500660aec91c81e1241e2254387827b0e620bc4150441f90f6107c27b853912ce176429b87991fca1d5a29cc87b083e13dc403850512421e6c29c87d88f3741943fa8756883f21ec01a841f1242126c40288b70f36259c204851a900b04a487e441f90f6107c49c84fb064620141948861116d201601880371a423e1c1ed83d50a311d5e1919100883f4aa44908503083e0c8c46545398ada23ea20fc7f50ee21fdc3cf8035006e00cc88e89030c5e107c31b844b230214e21a9c0370066177c53a87a10eea0d4c3ab88190ba62014246849b0896107c2109089121520162ef8a750f421dd427785d30f321e948b0852f1072201434785a5043620fc43988652552473c42f483f8d1e15b4444883f1166229495491cf114120fe3378c6d0d152016204851c8fcb102405a85eb11221294251859f0c351d5e2ef8a750f421dd43ab88bd0ba6139446147578bbe29d43d08775006e00cc45e85d31186140c28b848d0896107c46645d389b22aca1a9c5df14ea1d5c3f388390ba60d4c3f28b4911a51f962ef8a750eae1f043cc856f16a5174e41c8b630ba615bc41f45d396c6177c53a87570f821e647f285d3061e2d8440290c309ee2d34137827111221f925b0c30f16a717fc1328b4d9fca426418e8336854700d4019831105452c5680b88448a6f00d401b856f0a6d2c3e01880370066349c0b68dda9567108ca2145d38bbe43ac2e98a74956300c401b905e94eb00d401b853a949b) (ReplayFast.packedGroup 6 0x5bc47c4c9b808a38724d9c19b033203040a289b2944f16f42e683dc87cb16f42e683e48f470acc3d182ae8207190431f810281eb03d45134c99858200324c8c0451321324e2d88c3f216d32461d0940480fb020403e84ac970f05144b14b7996f22e1c758820f1e3132261108802990704f482647d58f921f52572c5750ae62b9258aca5f162931be1cd837c98cb176494092ae85eb0bd47664c5d862227ea625c137216d30fe1c783891f3930f609b813d1b8530d614c8f5297e72fcc6d24c299b723c4c14c8eb4834f176c0d34c15a2e250545b34bf39cfa0a6472e4917827a245a5edc049008e010c6b64bc1806600dc0188cea94eb29d45e04bd39f720e0c7d349918092264258acb151b2604cc6cf4b79970e2de25e7c5f90a52168489b4a7581a629d25e0ca7501ae033c67f4bbd806600d40188ce896e32dc410682151dc12ed615f82c51de121fe098813d1c1d040e081887e973b14ac6504b8f874a49325c5c0d5008a04c49ad8b8e96e701145b945b181aa068c38087030d9a20442d84b77806e03545bb4b75808a2dd24f8c0d313e10a2e038828a938327044f84a5f826e297a5c4c1311d1606824e0c0d713812e1e109820b04222df47624b85811a4b7a5c0d0310dfd2de65bc8b7d84024b644704b79841a085475c4b77871642da4ecc20d053227625bac049008e381a5b9c047008635325b0cb611d06083c72b4b719d86083c7af4b61841a08547314b49808a2d225adc04f043202225abc0431aa12d4e793844f22dd1e0e3c1863923492d360c28e3a9693010c6a54b1b81a2035468149f381aa27ca58ac139026e04bc6fd4b0f81aa3caa401c04b10052bce71d8d11101e3c8a476ce851d2a23b47178e9d027223f2559c2c515e52ac679984531c190bbe16082ee95372a6c7e883891f752a6e1c983851f8d29d653a80cd01aa343253accfb01a239c24f7c9ef1ab6031467d40cb94ea2a6c06880cb19b92a6e67f80c51abd29d606680d5018e338252fc13d02623652504c04b01b202224f9c0c71b0d27c68fe91fb1ae127be06680c719bd27b640386b693c735d473b8dbd0dbe38ea427c5fd100e2c6a2e8c5db109d16fe2df85d107c5276609c926305e527060648d5e9367008c09549a3826e4c9a4c8c0431a9d25fe06480cf19b925ce01180b6823b03a408e447b808a11ea4b5c3951f79259e0248c5c92c703f409547538dfe414a346c6e10d3d0d5e09b809d0d1a1b94004875306ad253609b90e4928b03349a84939808a00cc36089298dd612a422787c292430e6c23b8145095d244e1908323140d242e1e0924091fb0e2c9a548f98b7a17341f042a981e60aa432248ed8092011c73448e591ca3c541058ec291cb08341088eb691c323844728213040a3bca472c8e11dd2082478c48e1840e08541088eea91b73bd41028f1a91a706d482348c3a46602da45ec13d237122de0a2895491670854a2f48af843207da450cfe327ba45bc016908c801b08cc006489d913a228469d83c11a5522861e183c51f6122767d48d33078e3f3244dcd7507da3c9a44acaf907de0fac6c148879a920fb46f2487b841a084475d40078716001a439c12302912086251882090cb10948a58b3890c3126c84947ab80961eaa42fc1b703991c560778391044e1ee438a485b81c20e7c99d4845827e4972420c0e30c1e20fe1d38416906f1504814483581d24b72418c08316b5209e7658f3b0532374a410c4a511aa152a40cc36f0f921ddc82c45b78eba16da406ce8f078e33fa403c6630cbe198454d480585022902401c0db01111eb66e48dab1b3636dc24b8d968f37150494a47978e661e5c3cd82991bd20f146f6479b9eba0f147aa47979db60f1476f473399de346414c8d0688d70c64235471181b60ce22e9c04d009e0b4a2d2c04f043602220dcc28d27ee0d840dc446b8e2211ac323837113ad11ae901879b08d6169427e827f2032006428f86470d52174c27886630e661fc44df47338f161edc4df45d39336174c32a93d888d71694235898d08d61e6c39989890caa19b49ec84fb13151cce23590190032191c4c484fd0ba5169632383710c8e44944d8453b830e0cda29cca6509f6297a235c6470d4e170c2e085bb20321aa429d84f1105a11ac15891c3250a0abc14291a522a643ec0b2811302de12a419d8829044243b41f3894d10f2036c054446b8c8e1aa427890190a761ccc1598113067611ac87d868f0cda14e4254446ba032191c3998797005a0cec10e9029105a1c4435385bd0b7614ec34985a524da0ea421b846b07cd169680c833b043a14ec8d685a50a7314e43d247338c720a1439990fa8f4f14c400c47a58102021c13c47a19c76392c2fd8e548f3f0fbc6b2479b863a0cd23ccc037006a00c4682472186460c8450441b98372153233fce791cb20a646d0428d805600b4146467d832e40dc06045d7810e020c25442f59bae0a6479f42e986460c844b9401980320ca44d189e301da27c480b801905d2198c19489a285d327cc4e08019063a0ba44d1828105122764195897f21461fcc36194b1136650944f142e986520062134c3110b65006600c89f30bae27c44e082f50f421e6c32b8831106a0c44180869d12fe1fa43f387b30f3a0ba48a789ef237a1e6433f92110bfa19f417380d704d20e4439045d7803227cc17a89e30f42)) (q (ReplayFast.packedGroup 6 0x5cc07c80091242003423981711a5217ec65340f9801a05cc006816b14ea1e82004c93908e611dc00480f90ea73a9c74b83f11ac903e607c8ca6801317e452f84130bf2127c0068a5f17ca24e423b8473001237146eb400982e20f4c5e084770942002469f8df31f8e3ed409b804907064c0c10082670f561aec6c8474d979a1d4a004c3d302e20efc0b58bc11abe084c23b8d6d01a612849a78d6d1c9234bc7d185e7054e1b5c023800900aa1d3478287ab157a085c76b4a5f927211cc6948477001a05c40b985fb9536341c09b803314ea297c2fd8dac94bf3f441f58fc68bf7084c2fd934f1f7524e6006816b001a05c4250849f089e297c70185f9194e2f9449c8cfb1c5a36743e186ed179a31fc5ca9334927338bc68180cf0b5e340c6d58ea90f8604bc10986ed0de224e44b38bcd071e3a5c99a93851d29297e2fc8b0f14be31fe06190a894bf00340b885f9093e2c3c5f28a5e987f1bf437f86eb179a487c08d4b0f8f42034c5874a5f889e297c67a933319f1297e52f844f266604c40d086fd0dd61f0c6cd4a5f8bf237e452f8d4b172b0efc20947a1994e113c3d093331a492e3e077933091df1f0c4779334961b1bf437f86eb179a2c342f38df50f863662586ccf719e62be607792dc8d4b1a94367c0d119a10ffe1ff90b68d2717e485d40d192da24fa003c0d1000d0a2e141828a854719e41514585827e16122c9c1310b2517be101921a89db0e4c61f411d825e04721fdc4ed1619042e019810a854f033436740f98bf2371201cc18d0671003601c816d054e17bc1fd800d206a113c0808ea51bde394c67680f91abe03ac9d681a1028a1bf48918e2687f700e43498af913822e3c75280551f9a37bc7b08f311abe00cc10883fb216d2e3e00685ef206a040257cc49f007217e492646a98092010c6c045ef807205b401c85ef0d27152c97245efa2c611ac00685f9285242ec5a086a88b7f37ac7ab8edd27b63fba153c0390bf22e3a07dcf1505323ada07cc0d301aa3ca201cc0fb001a40d418c893f19a203ec0069035063224fc01c8ea514ea33fc5ca8147275a19b41d482a71b3e03e467381a30dfe2f3469d8e53113a4cd207cc147275a19b42348cd301f1155618a90508637012464d40fb80722e540a383df0b7e0e8485884b10cda2be207cc6850d2500e62fc84130bf237145ca800d206a0c6c1d28147096219b46dc8315280203ec07c802920a217e491e81cd007217bc9364039828e12c434486490aaa00e2153d05108da03cc15386450202334a349d26d054e01822f7c97f17d231fc09985ee86370e943498147096219b418d8db9a77a0f9269cc6490b361a22475c8eb129613644934ce7a30e4cf42454b95801a05da5c2c19508e6066a006c00d030e0ce243fcdf11a723d922f7cb95183a2e145d7400d82ae059c0068ce7156e17ba3cfc2b913d117be4bf85f9217617bc1ef8dc70f3e36e443f4ce7956e058c4bf8b150202339c75245919ec2389c2c88f0c801b003455bc1830671003655b84a1093e058c0b38b1508d603944e0800d020216946764dd7a4aa3cca682c1a1240e1bf410886d91a364e7c6bc42bf9e3e383415f8f1a801b34140064dbf9dda38342c88f1a956f058c2fc8413156e0efc85480c3093e49342278339030634140808dbe9a0b04046824dc783160ce26e2c0dd21512de65be8b789b7f369c6808d611bfe36fc3e14dc3871242da6dfd38d0dd936e61fc89b08da702543694db1857e0af47044daf87521a0c2564dad9e5636961f58f269a730a647724d299f9e48fc79945efa2c60e842f7943e99df33bc9af8d4695cb34a47e58d3907863eba145c28b22e929de5728a769a6313f427f8b32901b49ec35847ed901a1fb2689cd13078a0f1c7a14d299b4a34a41e08d309b4b0f141e38fa499fb16ec2e1825c901b33f44064d9f827a04c47084ae9843a2ba26cac1371b8d364e10e931522ea316a6aed2750c0117662ec801895d31e8c0ea4a7794ee2ba257ecd5d1f6d2be62aa8685062a01822aac9050aaa50040158364912b225457e8af89b0b08341038eae93df502c915855492ff25fc4f7479f9d3a1e7c7534d718a22104a682cd051c4d35b61c783891f45357e09b813d1b9135761f88d849ab70e941ef4cfd878a0f0467e4d5186ce42dc5bb83831955338e06380cd19c500e6080803900312ace78f8e0d1dda2acc6de403980723f726a6c1670669003673b8d651a9e380c0068e6e97a715546a645b18b6242dc6498bd29a9f3a1470182c11cdd35361ef8365120a00aca0045ef87be17bc8b183e3076a0d926a5c1a12082179a4f8c9f11e6923b64768d02916b18b4320863f116934de90a8b989a6b32c4081497f81a625fa693c131027a384a692ce2b1c1a17ec71049f19dda154479349c193e22702686c30d12e6045267fc4f519fd1aa635491fb1a191aa674e8e4b1bd627cc63846478c8e1aa2690c0df0a852fd65e68bf49a1b1e846538c711a0f36f46f985fb1bd534160988ce79a762e146c6487f90fe339a67fc93f19db33b47e6431b8c8e0c6c0304ced9e6217ec7ee4ceb9e6236f42228f2299d342e40a84ce79a662e146c34ce188d613d261aced9186a379a66fc21f22e933766ab8b8519f1333e06d8542998b4b940bb4ca7a04639da152c2a522e932660998c9899434ef45134c9f944e) (q (ReplayFast.packedGroup 6 0x2a6c2fd867902023a8c7e98f5d034a04fc380873505da0bcc15d8207042a08347858fd91dbe3fec810917d20512cb63c1868f06762c3e089859d111d2c360ab892b14da2a6c7bf49c393620fe44f3433182f60ca419889c29537142452f8a9b0f3e05ec19d937509a240041de8ff8953714241948a5f02f6270c1db8331877a3fe419849c382f213444e18e4d0ee929d6a3d80ba94db263c18889ea94bf055c28449d7a8263e0a4c3c29700b123be10a923a91db031c14b9444905f39447e98e250b723efa319c6330c7a0b5a3e7c60d0db516e60779310869719ac1a540938cde1a5a048c093012216e23d6c0f325191e263d2925087770ac49428643077613423a9c60f06751d2e57b80ed15191c46188898688331064262470582ae134236ec1151189137e04284de836f06dc10e91b48db7038404d41278b3a049a359c36706a230dc628918325424c1234dd1d101a61c12200c67108011a4e2e285bd283a18422fdcb41137d177e70f8e2b0aa2382a2dfcd530466382a2ddc38507163e7a2d7c5af1ce6033c68045af81a60334687458396fa2dc223cc6b316b107a60a39484821b0e949bd40f98742356a072c367071e0e0c659405f825207a416940178cea5262004c46b001100361da87ab0c2d002608685cd01f2127c336810d0c5a16f42e690b1001200348bd844f002e11cc029805f127e31246088be117120b04639405fa1620f943c7816d02ce040c02f832f1559005e24f810d2162171431f85bd094219b454985af1442005c30b8479172e0dec19c80e50915003627a800d00be160c34440f98a0e03e2086c82f00120434250849f111d16be19793fb111d166e1d584bc8b233f049398f0c879313641e4440d8cbe456486141278bd216544b0840d016a049a23cc5e9081a02d48d7861688e33f842ef924b0fd10f2634e87e1215a3f943e74365850209fc52243499fee15ba152c5df00310436235866d093e0a94004861922d615b4342810d13d626fc18789b123960062086d16b0b8e186418a85e90c2e1724086834906ca315c5ce42a588f2104c23885c707ea19b424f841500fe0a944df830f1362006426e83c920f63f82152c2350c921514152918888f30024816805f8bd23e2418a847113ae27944df898f09fa148432f827f00bd11c623589ea801300244f3446d84fe1d62216c36706a2313c60b8cbb17224d545f343e39a663a746f58f570d8e3b72004c3190011049e09383e287734d7c36d939e876b012c66742b987720302093c3b5285503e621694ac8013002407c812708e2482c2fc8249057211cc0c4850709ea24fc7138ea51ec2394c786869b092d0ae6093847100120cbc57083150bf20924227940108da06641698b1502d6055c49f82b90b2111b6004832f15c20c54a00920b0e22012c2368145025206040bb84f5298a030446a849f0f3d11c609380f908e100ee01d935e88e300241978c43170a055c0b5893f1b1a3f041f68fcc824f002409385f9049211c41cd849f00120cbc23c847305a61e7a23cc009065e419c3cf447180120cbc09385f904921c44025847103120604a4682d30b5d11c600480f9065e049c23c847308e217e40048249065e0b4c025859b25ca16be46a84a10f3d166e00483bf0b36051c0b88c8917a612c22cdc5f90492113c58a859b16361eb42fd8fef0dfa1bfc3758bcd0db9166e74e8b0d0d36068223cc7110096066423c81450252235464488030182087401384b11a72502c3908789003112ee2e485bb2911049e093846f08e60efc004832f01f2113c2758195162a059c0658693034245b2133c5db20ee1d2a093c12700120cbc0ce412781f2046e23b889481f317e48bf800881cb0134093818d114d003608684f4801300340b5800d02e6002407280f90752003453f82670a0e046c2cd426781ca0ce419584bb01f200340cb82670b3640fc1de80c08b370c6427a4267801203941d480f914fe046a07cc00914da03960068173001a05ac07c8039001a03e40b882670b5e1d4c23b804d001212841d485f91ae203942d280890402166c94988ed1b55099e07c803904cd0ffe7a58de105323b4a133c75301f211dc006817108e6013400484a1075217e46b880e50b4a02245ed82010b36087c9498d5f177a25fc2df83ff04cd1d4e07c847708e629d43a98a7501f211dc006817108e625fc1df889507a6099e6af8dd711de099c68248ef978201540d090b70dfe2f3452f83831afe23bc6954a75807203e252fce49266a34ba49cd3591a2103e6006816b01f12486596883491df4e3437f47a1843e0a9208dc3bf162a113c08d8e771a06033c2fd411b823638343a6cd1127d638ea08dc0d30e9a046c0d0474d81a6365c6fc8cf50e9a4cd208dc6fd0dd61f0c08d8c3f01de339207cc0f900111a4e37e86ff0dd62f34349935f187e354a349ccf10f8633d207cc00d02e22c540b985f9089e03e4209869307f21e8207ccb15094219e422783bf0f4203e44bf85fb03421bfc5e68cdd0bce4ccc67a40f9962a0ea406e87ab0b4a087c07c8dbf01a61eb40d086fd0dfe1bac5e687c31bf24cd467a47a194ea1a4c2fd81a10dfa1bfc3758bcd0dba365c61f8cf08dbb1f0c6fc86dd19e91a4e53a8e211d3a4ccc72545fb9b56340c71788ef1c0503e66d58e851c0639946a78299288d00260048693001a) (ReplayFast.packedGroup 6 0xd9c01b90b707062f646358bf1092e3102006c6350c5a1a242e291ef1216143c31d85bd0946129400486350b9e18b49eb8b8d04ba16d42cf800d0fba01349789105118213fc0ff425da7ae308432082b50a5214ac863836706a217142e685cf0a4e16f42968cb122ee436c97a8417080a1e3c0b38d35005e0974073825f176e2ec447f8d37088a27fa5dbc01311fa0d9c01b90b703560e0c37f8bbf0dc211149e3490b976e18ec28c85c50b7a185c8f7800927ae436c294852b218e4bd461080d7171a0ce40c58367006e064458a8d51181a2ec45f5890b18152e366088c73178a30c4695801327b606aa31dc1710c75002624d8008911723f485b463b8c6a18b434491ef1116144400493d702e605ac1d285110b9a18fc31d8c55295a24ac6198c1318ea2f1c3638b8c98ab144408684e90a11222e4458bb78c6a18b434448fd826e04f45db488ba3de23f40b5888a91fb171429385bd0a5244fc10f861721ad222e8f7888b0a5214ac47e8009218e22d6440868c8c7718d431d84a915b6051445a468d86ce306c65e8c3717962fe463e820d0d1a4c3247ec88b23de0ea431a862d094a142c1da8cbd19ae0fbc5d6488ba3de0ea42e285bd0c2e308444588fd001212a247ed30923de14a4295849b218e4bd40b988fc973f0d9c1a885271b7123f61b38037183632f45e58bf9172604dc47e4881973e425497a4205840e081462a410b981e2ec45f58c091102042a3d3c3670a4e1e9a6ebc0131802033c5bd4bc3802642da48cc43f088a2f0a06bc013181a035c60048c186ce149c46088e306aa246212ec5c50b9e4d8c0c6825c995b32b41b34b99981a302c1f68b989b7f0d9c01b86c9216e2f346068beb269a2dea643c50501e9080e5fe820317fd311661b820318a1308e602813f190d30866228c210416308a5d1cdbf1746303a5cfc04900862e7a65cc36707160e3465c4dc7887e2e8260bd2eb25d930261b3835118111e9e5fe87a7182d36fe0a0813f180531166108c5497ab011c0228bd4985b31141018c2c94fb01cc036841c94eb27a43dc8a7c8ce7154448d453794ea17940798a75017640e416986730a6d25064f489410ae2250a6dcd2a100311c5e03980710f0d17be5ff8bd100a60d9c01b92db0d961c5c95285ee97af2f5c601813317a12f5e098813d17ad36c630291b29b5b04cc09e8e028c7303cc31c828324d12c3610a8207041a3ab2264c6950991236e58688da964f0e646cf408181022c9a6d3c3d70825367e1eb8b96995b0e0c1c68cac9b3b00b41b04d99a0660de26cac85f20da07526b8c657253a1a026b6c1230329358e1c9838b1f69356e10682151dcd355606a935a9a971f1443c868e9a77188c8c18a729537338c54d8d029a6f34dc600495184ea254269cc49b21f934ce00490fc92a301344a885629a5f1214697479f8a2e1e7a697c6170c3217cc464455d842a083c75e41f98aba07e25dacbb51b623842695cd2b027a3652695ce7f0272369a2e4c5c91c792ad632b86631569235e241805111ad17266fb8d551c72172471a4ab58cbe2ad2694c383070e3eaa683d3151a492bf66838afc9a4b35847358dff1cfe17247394d0787d60fbc6c04d0581ba409a67fc1290652067267dce011cea3a0473685c91ac533c633a8cf099ef2654679c0ed13090ae615c83e0893f128424f808899e304a48f8906a99db087c0e64b958a122e525d3c509174d1bee33286fa8e7b03b452242c786461cf41634419884a1062395d07320f90c9627e84ff16610b2e0ef83250a4209f43308ced0f924c74395845d059533b6192827d23463e4a585ca9701da2cca547cb0b01da2a3a672c9b701da2662632c57518c90c1e18388ca881b14842064c15a2ba51025b6c66106912d3e33084fb27b113862708b42965330545b64963833a258c0cd473f88421cfa551caa3169d0dd61ba8c570652129425185d3111d0d061a08b288e7f09fc39f4a0d941a03b451f4cdda3ce418a5f0c32317c11f5613f87d4999f140c8c64cbb89fe0d22653c4210ea911c628f8470884f148c21387ca993718e43454c998616131263fc5950d1d31667bc8e1508a63dfa34cc36f0d31313e2b6835286eb19bc194868b0d1e174c318859d06e91ab619186ad0611310e210922c97c719ac8d4469da56e1a721a4c32306923fc25f0c8cb1fee0c225d3c92b1efd2e7679e8b9d1c3107fe63a8ba718b22f8c2e481fe97a71c847cc4b9d85823bf22e4c0c9193117062e085c90c212e564958f7a972303cc1598b858c721a225bec62f0c6e1a22596c41f10d52c3610382111dd92a6e67180c51ac923e61b3835111f121d673f8da70532397a325c0cf0422192a417c5990b2e02223e7c20b042221d498a8ec08f5b0e7c8c3464b8daa4f8a303c66f0f590e8e337868b0c620b62120c3a30b4906ee14182b2827706ec120822e820f04ec08344cf9ff200949d443bd8c0e1f3a176c2ed066311ac2fd42ed85da24ac58683308777066c0cb832901e90bb654d82ed1efd0cc60bd817915364ed459b833101e90bb65868179153629b414785fb0cf20eec7518fd31eba04fc0d286fd0e021bac39a82ed05e60aec103821501ea3c2c7ec8ffb105d0eee54d8b0d02f629b42fd8b2d0202133c26693b507760ef43259279016e40a41a5916896b31da494b4b0d82ae24ac586828f02ae)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x1ae243800d0e2e014402685270a5224744a9895f25e629ea003c5bd0c5a03440b886a701a2073c003800d00d64fa4633800d249d01ae068816f0c8218b431f806b0c6a03440b2886f000e23e427a40d181ae44fc068820482170d9c01b8c1b19b63144359801311fa0e3c383937e81a3001c06b8173021501ae0e7806b01a205bc0b8816518ce0cd45cf8bb9105a080a068c1cf00d60974633852d0a520cd43dd88f5227e0dec07288810322034212ec1cf227e05cc102cc1b18fa30dc5e586c7172507fe9338ba306ce00dc1a88c1b18fa336c95080131ab61e52035c06b040a3292035c205039e001c085816f02ca01ac5dc882d114e064c19a406b86ce0d4400381cf040a042c64f816502de01ac0069379006e1e9c00981ff2096129c440847323922f5c96382aa83ff19041588a6d191615740ff40d180a60344202406b801a190429385292516168494185f922f60e74085913f110205bc1588a6d00d5042e0068641227e0acc085406b980a004c035420582d6073c89f8171000e00345a088e90d19080e0c988a683a7081461c82111875073e19d817101af073c00380d7001a2e7c8cd8ba4839f001c00680d70752466c3c3410b9766296206bc5c50b7a042c06b800d0a52149c2d085c50b7a1d4c30b40d78b8a16f406b810b8c2622f206bc00d0b8a149c2de85290b42185c1bd81731bae003429485270b42305c2e285bd0c2e418410093570bf20d9c01b8cad25ea40346304007800e035c0858c670a2214a42968ba3066a1eec47a8c1b06f632b4440888481af05c4003810b0a22149c29680d706f632b4440827522f6073c60b888a82170cec0b880070a2200341b380370b8a16f460b80d7081e184c3c3935706f6080410f8cad25ea02a46eb86cd0e020cec003851106f632b460b816b0356042a06bc5111179001e06b88f90b8a001c00683670a4e16f429481d32516184466d8cbd172620541e1876a83a7171400385bd24b60cec00685290a4e1684296831503a62e7a06bc16f000e16f40b985c5001a1904293852d01524f0c94582b7111902a60b9833a800f1b3c003816501ae080c054913f0f4d02a610180130151080e65c800d0a4e14a42d092830bf245ec1ce913f11022e8c4498053040636fa035ccb906ce0d446408c2300d502a65d18cb90a3602a48e492c711ea2f546df41ff8f4e0d9c1a885271902308c1f288cf04bd035e003817102ca1b3c278800d0a4e0ad406b8b7b17d62f3c600864b1805035e5d180d7197206ac37f8bcd04ba07fc56b88e11b7e011c5bf8c3927c62fb20ffc5bd0b8a185400685270a5241445bc842d16520c4453940078d9e001c0ff48bd801a0d9c1a89113116b173c31142b5801a171429385bd0a52185c2d040078d9e00342e285bd056a44fc18a888d182e32e400683670a4e14a4a0e85a1073a17e48bd8881112630345bd8c090406001a449c36706a2004c0358c27117a31a2446c6111a750ad6293852d062a074c00685c50a4e16f429486170b422e7a085c641056a23fc08545cf801a149c2948b170b9d1b3e277817302de05a429385290a5a1b3c9e1920b066a1eec5cd868c91170d9c01b8c1b188a2f0a442c367006e2f0a3b5ca7715cd01ae035820303561c0c3b48403185901ae1b3803700d642dc3b584031819173e00685270a522c62054c5cd0b9e282c0c780a88d9f00342e285270b7a14a430b85a117be43d231dc893118117be21f8cca88f710fc23d44a192320d9a202c0e511ea2f5c60185ef17f90f961b38c250a62322a155c8f5216d097e1b38c8b17062fbc1c782a684bb0d9c6428b83101e2fba0ffca2102e9053e1068c82801b00340a78641255607fc8f7801d2802053c5dc81ff001a2ecc44281ff23de14a444680510936431444141ff829e18d4316868918ce00340ff92b104ba0d9c1a88a270b7a18b435386ce84bb053c31a862d0d12319c88d800d0b7a1a9c8f7836706a2173412e92d307c228e49378145016605a4081425d829e2ee40ff86350c5a1a24633800d0b7a1a9c8f785290a5a14ac12e84a1028e13d4863815d116909760a786350c5a1a248f783a9111e446a0ffc14f0c6a18b434491ef0752446c252888e829f003419d40d186ce00dc445400d86ce0d4431d81ff01a218d4316868923de002400681ff028e0ea4254400da3de07fc0a3800d0c6a18b40a78c6709e6241418f414f8a5214ac8f78009218e097c0ff81470c6a18b400684a3076a053c5cc81630b9e17340548a0b00a6220489f8bd723924b1c12e425f86ce0e0c1c58caa84bb0d9c01b8c45216d07fe006863b23de18d431681ff1942319c34441ff8c7647bc00481ff15b616f468a86ce83ff18d4316868923de00340a7863b02ee129431a862d09460ed4294852b0012431c440913f06ce00dc63385191732032c0c288fd23924b1c6228d50829f128c25286350c5a348400d8ff881a305b41f2400d81a247bc004800d029e0972068d1ef0c7609741d2800d00122b6c254814501a20d9c1a883e502ce1e3c08140d1a3de0024006863b15b616f468a80d103fd09760ff863b001a47bc1b38351144e00242358adb01a107fe31d8cd0801b18d4316868923de00340b185290a5600248638367006e0aac610816d1bae0c548288bd725b6465c95a81ff1802302c5f58b7b17fe0e0c52441ffa5b6) (ReplayFast.packedGroup 6 0xfe61e683290122139427784f109aa0fe4133842914322b3c57b8323092110a61d78429169e2d0c32b895b27b110a6397832314510fe619480050d1e0cd4337919d09ee1a2c2b6830f0c9227241fc8a19159e2db452a43f98fe210a43c88a3d14f20c8c8668ff0879b024418484f109aa15c44d4430989e22722133cac7089a2c02048c091061213944ee41f38a0a099c3e34091861207cc04842678c8619d4094832d1656170a0f9c4e509aa0ca460387e90fc2432c7f28267079a141467f87c7025219d4a19809f0c8610c424182dd06d6075c0f781f30aae193ca638a2c879b135427784e5180e1f847f283cd20fa2b221e6c4d504ce301c3f08fe50fd21ecc86585db09ca0f341fc8b330cae418ca138c950ada48dc59743f989aa06a21e6d07d166612ac512426786521a3c19a8c570ada0c3c132826683532b7c60340918612139427784d5180e1f847f280910ad62a12048c4d509ca176c236850509860cac5708b2b0462301c3f08fe50fd21ecc3ae856b075a0fe414f9427079a084c2b681a9154a1484048871a8987301c3f08fe50bb6244c8c8847f140e2aa433391b7148911b626a8c070fc23f94272856b20fa2a5a184c4ef09aa16842ae85c51586108c194846d159a141429a8cff0f8e04a433a943314a6027c32182dd02960c4446b84c3061207bc50a446d89f6198419a919d061e11b452945c58bc6423a2e1c43103de0b722dec0f50565168626a855d138a26942b8c3210846198c8a1455d89aa2d7a299ca0701da28ba214c3af06aa10a2296c3150f060cec3478113014d14ae21291428a53178400c44298f5214cc27b84288a4f027c9b144f990821a3a264c6650d3112fe487936d0fbd12f61909142800f001c26444a1800e36c2243c0071b2911ee00386388553001c154442d800e181a1dec0070779106600386da880f001c9344405800e230a04dc007013501860038060814b001c05243fb800e445a1f2c00726250f3e00392d081ff001c07f439d800e49b21bdc00724650d9e003903a86a3001c2ea42ef800e1912166c22522550ade27e84be856b099440642aba3d2222212fc5e9258509762e185cb0c2108ae18891ca8407432c9e089f483ff03b454441d381da2a9a0e7cc150cb21ed20dcc5210ae61f520d4c671045624d4273417d8c62326a086cd391a65042e27d8418820704c40d4405f865a017a00bc129002d004e09980128203143c08640e589b641bc35783af0c3e1fac25e40d78c6206e2068c13f0eb501ae1d283fa80a713e44324013840e0bba006c20d0ebd001e006852900d6001c02780510e2e004c95289428027001c006806b0a4e14a44a0800d000e1c5c02880e5009a014c027804106ce00dc5f381310555001e0358007001a0d9c1a8801301a2289c1d28a7f000e03441b383510f1e004c51383a500d6003425881451442040a009c06b001a149c2948a750026001c0358ccd12da40140804013800e01ac006836706a2149c294852b0b4203441df8a27080e319c9ab83791746074c4f487b9162232d419f881b06de004c1668c0e81a3001c352806b801a18d431f80d701a201ac287817c80d7003438b8051009a001c1b385270c5a121c0e7806b0812042c4608a7b03fe13741aa908712b907fe00e801b001a149c47b89010ae223ca035c1cf001a1c5c028804f009a0d9c31a85c500d623d40ff85cf129e10fc623877c83ff03940298367006e331c5f3847b1965073e243800d0e2e0144027804d000e14a46668c49195e441c33940d1801a035c38b85c50b7a1844068417d95262ae2085c051009a003438b8487118229ec027852911b2234412e848f188d034606b800706ce0d44513804d00a6003438b8051009e010401b80d10216080c1e088f5181a2f740988c928217012c028800d0e2e506c5d540d7a00a097c0ff81cf01a2035c2de85c50c260e9444786350c8214a42968147028a44fc0be92c70215035e00385cd0b7a14a429582b51b320ad42878635000e00341b383510c7e035c2228bcb028e4e8c245878f14150ad61d28367056a0f1c1e78b92856b0034101862284bf306c0ff81cf06f6143c009800d26ae4bd4830821f0402020c29485270b4218fc31a8367006e4e8c3a9848b062a414447e90b703560e0c6158c6b27b62efa101c00d0a52149c53b8ae725e62bb20ffc25f0b8a16f430880d1000e0d9c1a88a27001a07fc101862284bf073c006928b0569097600685270a522b02102c3c10805080e00685270a522ca42e7881509ba136456941ff800e25b20e7c203000e14740e7840f0bf20dec65685c50a4e16f4296820504ba1d4c3098881278607fa12ec0070a3a17e41bd8cad0b8a16f412e8613110244fc0ff425d82da001c28b851d06f632b40068367006e18d43208c6726ae4f5c6eb8ba31842443497a8885190e303c605847b17a108166568007001a0d9c01b85270a5230446578cc30026012409f90b70402169c9f28ccc8407001c28e81cf0812288406884a12842306c5d68bcb0dbe2fe20e7c36701a217bc06bc00d116903466688007800e0344006806f00e612c400380d1001a1c5c028804d0a4e14a42438911128229ea068c00700a2013400686350c7e13bc0688a93157218ea068c4ef001a001c38b8051009a01cc293850b0a1a1a4c243806b118229ec4a7881512b1)) (q (ReplayFast.packedGroup 6 0x3cac28c938b0dfe2f3437082591c7606246ba93611a2205840b38dbd1e3a12460748ca31e35096673b8f311e56146427b80d502964c1c12c84b90922035499993070cd2123462f83ed08c21ddc14087c8892335d428c811703260afa12cce770262022c795938b0dfa1bdc71d80d5260e14643698d7503260c8478f408b9c7603bc73b8f310a1e3ccc25b808b1a22212c0478ce88117143c08b8c630116094e0cc819725ca094c12c837a811739dc71d8f310a1e3ccc24880e1026202dc013808b26521be47934491889e088c57c439f873e3cc42488d1107aa058471d916f1e4e0e1c22a8227135a137426b9187280a51f426891631669124609f80cd0826068c71d86ff03122f349db8d7488273cc409f80cd03461bfc19b8f230dfa1bac0189359077e104c70680ef26664c445a94413892204fc0d18701031e015485b8f1b272621ec9068f34866f0e3421f932281473cc479680a302c236f42098d75018e0cda209c18903023ccc706845302690cde7968f31014605846de844102ce4c94706815983060cda051cf311e5a04fc68880cd03461bfc5e685d50b9e3ccc28b85ef1aea02349af932107e20efc79184131e4e028c0ac90488b9f062c2e74607889e11542f8d16f1e4d17be38087810302383439284531e4e30fc1df85528bab3cb409f8f31019a068c37f8bcd1e5614741c8936101a235d40c481811561173e7968f311a22033419b81631b7a11049928e0d030a145c4df45cb826236f42e58f33264a068c67586fd0dd620d42e6c44f08ba00fc79345cb874a143c7f785c592521bf20e8c02d03a1170e6de81611a2116861c8838507163cb47938f2308de45ba2cdc0c7031e35d2248c38d070e3c8c7938345244508b61168b0509ba2d42116c4db21bd07161df8221038a3c8c1e3920b1a2107161df8087045a07142978368845b088478d821f1d76020c03f8071010e1354385870d0dca0da4417822d092236f414c930d001e38ec0c08e0c89230884041925f0056446408a422d84423c6c09e821f1d7600d410d8eed008e080403f8f2d092208b4795839101aa1b2a0e2c221043e3aec10d8eed035e08040e2457182da0cea2aec68f1cc227a2104c20704123d9a238c50b012110a6307851c873b1374351425f8fe21e2c3b8912905364792093c49b024e1a3a0a9d1011645049e28281270b3e163c24d851b0fbe2452093c49b0a0a11c200ac40910c2171c204825f0aba15b42cf859d0ae2166c2f584a5091a13bc05a9425024e00545ae8021086e13dc1ce827b16c610a441e85a1121a228c471842302a516861b7877b0842207a214c87110c610a442e45718ae2166e2ae859509de1d222b8c66f0aba165420485c70fca0134010804f09de17ac5ae86852816174c16c940f050616d4030832f22bd157620484ef0a3a15c42f485c107ba0084a0586490aba1a222b8c567081213bc28e84a50946223a2aec66b0cda19bc4128813107a157440b85e9083e202c2fa8c4f0c21157640f806d00360efc05b866b107a19bc409866d104a008403983610a8a00641aa836f00a2013c0258d7d1dfe348c0ef86ba8aaf0f149ac406780ce068a266d0bd099914b637e86ff0db21bac37092f70f86003c91486690e7d13e604680cd25bd130e6b782c11aa512fe048851687f308641fc44bd93c20c444c6410981d211140844491907e1472238c04d220511b61c680d0889b072c11a44318bba509a214c5210cca310c3ec41b98cb206e21fcd2890ead0c261d8810a826b04d407487c30882488216ec499093a223a121c1870669080e121820301021294251850b0652315c19a82d502d6066a16ac66f076a0924636424b91aa31da121c4d50406020427784e50486478424d8c070fc23f9483e8b5f152d090e24d89a50cc6090c5848aff0979090e4ee8663064226d419293d88407080c2c7868f0406163c28884a3094a186a115c63105a9014e1b780528407080c25284a309361444447861b0ada0cec1878339063a45ac26a84ef09ca446415286a10fc23f941ba822b100e2f244de422b87f208aa101c3750123024418480810122139427884d5229e24b44d4866311ce2782048c09109ca13bc1018a8f138e03b48488a828407020404884d50406453c12182b710cd090e21184fd2286461433189a6840713940f9c2fb13bd024604084e509de13548a7809103e6146c296820283e7135427784e50102453c04881f30407080c1254091810213bc16e82430a36024463f830f07f30a940d8424389aa13bc04082dd0a0a090ca5186c50ff226b417488ca879b0ba48a1424389ee0ba4121858f11f50b7604084ef09aa0fe428d8411081e024425f8c7f061e0f3427e82dc87f3020427784d509ee141463f81f304ce0b741e6ca0f08e22afa16ec5e3234e1a8457d8a1b0c3a1fa2133c311131107ce18a81f2845726bc00c822b1319092e4bd8913007a2632121c80727b1080e2f189ae83e71e0c19d8b0f11f5024627c833a8103024404084f109ca2782040c09109ca13c427784d5079a020410181f304ce090c5b58ace8487256c3f886c50ff2418c39d8b4284070ca4002868f0cde315c27b817d0d1615b462d82430c5619248dd81d7049627242f8820306a2108c3c6859a81030f3419483f90a0a33fc3e381290cea50cc04f86430862120c16e80810181) (ReplayFast.packedGroup 6 0x47d42b88dbc83d34d6473b41e7877e0f5c1ed816f1e563c8c5a38dbd01aa3c841ab41e19cee079c3a1418f9cee088c78d80ef011621441608eed0436445434789e8826b0f5c1ed8f2b1aaa3c8a058c0a91e3601fc043808b1cee04f40f48d11026a3ccc05885531e564d641e181e08163022c6ba83ef016104d609a81e91a2239dc05482010116154c0c78f2b1c1a16849aa41359cee07a468880cd00623c6c09e820100aa42dc73b807f010e022c81e86ff179a105409a85e683d33c6c73b813d01520804043808b172e3cac06a938b0e06482c02a935b03c34cf4791413587ee3caa054ce771e4e012478d8201027a02a46888031019a04d463c8f2a826b021c038807f0106080478d8f27026a02a468880cd00620124045841d03c23cd441781e9070e0e0c796943f1e4507a60668031214d078678d813d009208046e140b1882a3caa054c0a91e3604f409a8f2703c202c40f441e19e3604f40f08e3b026a3c9c0248201010e022c2598b971e560e1406a938b216e1bf437b938e8163080403f808722c64eac05882171e4507a6798808b127d07860f081e59a22059c19d41e183ca3c9c09a8ab71c1a39dc0ab80a303c23cc4041807f010e022c06683c7078a3c8c79585cb083a07a40b192bb127d079655b8f2702d239dc6888e0d0116033412c8f33031607941294259819a383422e8253030e494a129ce0d057e2e220d7c739051e0baa09acf27035e04d473b8f1b027a0efc10081e71cee4d6468882171e46089c79583ed07d635d40c78f32842f012401b8383216d079e73b80c7007300e46ba41af835e0efc7938f1b18c638340998e7703c238ec0f38f3326b21d0468880d504a63caa0f3c3bf1cee078471d81e71aea064c19c41e79c1a031c9998e0d0116079622784550bae3cb20f0ce771c1a3c6c1008083010e022c05181e11e6606240c58d75057e031c48b8b890cf2113c25741e19cee028c78d813308ba07846ba81871e3e088c2c941e18106021c04580c724d6171461f85c2835f39dc0d78d1100620efc79380491e36080409e80cd03c23cac1e98f2307060a9c71d8165189636f20f0cf2700920e141538e3b1e4e226c1f581e4835f0efc79380491e3608041eb83db1e563c8c1c580371cee04f406a81af0d823aec44d83eb0e1e087c10b92e51e663bb44f882310326063c15f81e6835f3c9c19f80370716012478d8201010601fc043813d01aa1a7c360874f0e1e2af479a85a51dda06bc44d92e504623c6c100934903c2383415e818d1e3d08e60b08e3a844f022c42d41eb88a638ec0f2c1891e650716336868b1fce1f12047c2971e39022e04581591ced022e0458e0d011e04d655b8e3a811f023c04580391c19023e0478f31026a3cb40e2850f1e6612dc0a58e77011638346ba819b012a49ac1f886fd1e4e1bdc387847718de2a7c0a8854f05760b3c0088eed11b607920e2c08f1cee04d47968f3101163834795851901aa4e2c23986fd0dfe1c0c36c874f0ed206440c78f1f1aea226c97b932922de08c411c802d067a3c8c77683c106b60e2c1ac81f9080615dc79a41359cee023c0458e0d091a145c2cd81a30e021cd409a8dbd190e0aec28e8143030a06440c78e3b1e3e35d42098cb71a2208e40708eed1e36273c79a83a70b4904d6246808f1e62022c70684411cee145c2cd904301d62d32047c08f1ced02c606680c71a22482c6ba408f8116383401c808b1c1a01346ba80c7011e38ec058814320a20a3c09a8f2b0a22020404889150576080438e8f1a826b05bc09a850b07de3cca0acc13d1e3504d6688946d1e5902c66ba808f09de278c0588f2b07de226c799933d0a162d1a058c08b1c1a013428685111e6602445a383f1025217c2047c08b1c1a05ac0ac408b8116023c79585111e5a143479984531cee07140b2816f0e99023e058808b02de34440588e7701aa04c404581a30dfa1bfc3758bcd011e4cdc0578f23077e4cf479381eb1e661d0409a41eb811605942858e3b0b723cb2047c08b011e04d60b28e3a816339dc06a808b09aa04c462f8dbd01d204d468881a320861bf437f86eb179a1b8496e8b21001e108415d866904fa1b443b693b71aea012c048848d0162111a09acdbd01d239dc06a808b09aa317c0f58f2d0a163ccc09a944526664c1c821845908be09f4368876d088e2e2c16f8f1a826b04d404541eb9cee022c04f813582d238ea04fc48d1b7a03a406a93332086113c22a85f1168d022e7988e77011607ac287809f1e5a3c8c282916f073e3c9c6de8455026907ae12c851c813f00dc0458e7702620114798850f1e5a10fc1c6809f1aea031c99281a3216e36f437f8701066e1e046888ba102c238ec78d82e3260d027e045850f1e5a39dc08b8c630312037471d8413044e34442278455012e4b947938193274217dc04f8ab304a2101204fc16d27a5022e73b8f311e66145c28c808b013e3c8c0f58dbd02c2344442583c70dfe2f348e041eb8262307c084409f8b9a027c0e2c1a5124236f204fc4b91aea027c0988f31028e05843d58d11040200c4066884b0e0607ac793845d12ce30fc0e28f3483d741249b182d10b1a07aa25cc1311e62031c93586ff179a12e4688808d26be4c841df83f11e464cf479344b9826249ac37e86eb018e05846de93250f8633ac22e93811e4d096673b81311e62))) (q (q (ReplayFast.packedGroup 6 0x354c0288d8308aa3624227804f098635bc103813300de01cc0458737095a19e41784013809a354c0288d8308aa36242278ab900fe004c147804d009e008433c866f05b20c7c3188d490d120a6400d8d6b245635fa009c07f011e01346a980511b0611546c4844f009e35bc03f808b0e6e004c33c8ab8811701446c18d87009e013426188011aa635bc10381330115023e0268d5300a2360c22a8d89089e361c55c80511b0601340278d531ade081c09986790cde004c16c873705061ffc045401b9b0e01340278d5300a2360c6b78207026600dc00d80130e6e022e4088d648037013402782d90506006c010808b052a0a2c6b5408b9af6022c3d08d6a81170a6418f8d4880ff01446c1804d1aa611546c4807300de113c22e93a51b1d01a67f9811c80cf0a6c00740438dea1bac3c286fd00ce124a01cc08b1cee010c6ba80391c1a01fc79680691a22033404e8f2b011e38ec0c480a31e66114c04f855307a611b4791409f80fe3cb401c8e0d008635d40478e3b03123ccc2298e7700d23444066808b02823c9a047c0431aea02747958e7700d23444066808f179a01fc79680391c1a04c404580ef0bce0efc2a98f2717524c4204ec069011e2f3403f8f2d0072383473b808b013a38ec57986070e29027603f8f2d072239dc0348d11019a00e470680431aea022c0c48f3308a60342034c069013a3caa034c0431aea01a4227807f1e5a00e470684551e4e45bc791808f0e9e022c2a983d726820efc798833d087e162204ec069008635d403f8f2d007238342298f3303263c7c0c48e3b1cee027c0b682f91e3901a673b80391c1a04c404e86eb0dfa040c0218d7500d2027437a878500fe3cb401c8e0d0116154c3928f2680d3027437a878500fe3cb473b80391c1a04c404580691c761c5479582271e460e342494069813a1bd43c286f100fe3cb473b80391c1a04c4022808b014604d40348492813b00e470680a11ced023e01c8e0d1cee1bb4047809d01431f0c57c82391b790276376809d1e3e00e470680a1058a3bb404786ff00fe3cb473b8131008635d40458c6308aa3c9c972825104ae02a4081d38b1e5502a61bd8552814301fc7968e770072383409880431aea021c0f5811e813b01fc79680391c1a010c6ba8e77030e064c71d85851e65023e73b8d11019a1bfc047407f807238340218d7500fe022c63181031e561eac0a38dbd1e36027403d8b211e3e0b04776825501421f0c0c98f2708ba3cca050c0dd0aa634142f480a0813b00e47068dbd01d23c6c73b86ed0dd61b8437e8ca31e3a05440668d11044e059c71d80a90139054601c8e0d279a39da081c0391c1a05446de80e91cee03540218d7502b2061c0818f1e82b3056479980391c1a05446de80331cee035409880451c764f34983874126661c0415d8f27089e3c6c45984971e6a3fec77641598072383473b80d5008605646ba41519cee035401c8e0d008635d40a88f3302b306240c98e3b1e3e03bc081c1031e3505460218d7502a238ec0b1853a82a3051c73b80391c1a04c404581511a224fac9ac844f078616ac7914151808635d403f80d912aa369201cc043007102e622880d0815305cc67540438152010c71d8e77018e022c19c81830316383479980b902d6058c6de932519d62d041f880090be102e60218e3b0672060c70680b902ca36f40748f1d1cee031c4c38f1a81733c7473b80431c760ce40c18e0d026249ac37f86e1017205842488dbc817339dc0218e3b0672062c79981831c1a04c4798926b0dfe2f3405480c71a2205fc04683ef264202bc05c8f2b07e23c8c1df83a51e4e11d467340b9811605940b085ab1e623444791808d264102a673b8f2d027e49ac37f8bcd008638ec05180c702d24edc68840439cee010c7068131029602e40cb80c7011602a40d085090dfa12cc37b86d28153010c7068e770262031c2278b8e808739dc0ac8043015205bc68884f91ced02a602190511cee0ce40c88f3307de3cac0a1804d029601fc0458f31062e49ac37f8bcd07e23c9c1cc8089099a038449f89451a21010e73b80c71b7a268c73b8dbd018e3fbc6de8e77013a052c0218e0d01d6025405c86fd0dfe1bdc5e681510966063c18e819b03ba226c795931b168e089c05441dd811611f4284418f812a36f407586fd0dee054437f8bcd0086383473b808b1e3e064479983ef07e212dc7958f271e622c9c054d2e91a21010e6de80eb1cee04dc019814b0152025406380430172317c08b8195063a077437e86ff0e061bac3708af9010e19a42968281031e089414e823a83bb36f473b80c71fdd063e22781d903ba42d435e838106da0cf41bb8f2682830e1c06840b18582021a054ce7710761b6437e93cb1e35023e78d813d0341021e09891fe80ff0ce40438dbd1e3601fc7968141011e38ec0c1818b030e39dc7068f331aea114c0638ba91069021e03f808f1c7639dc0b280a280ff023c71d81e501523c6c05884771c1a04cc05480b108de3ccc23b8e0d089e023c71d808b1cee033412981871aea0fbc79580cd00fe021c81e9387187d02c604585d6811f39dc05883bf1e3604f449c818f1e36078470685710106021c0458dbd0962175c2278009011e0b220f0c18f0152022c23b85d6831f02c41df8f1b04023cb40a0818f1c1a39dc0f48d1103ce3cc40f086ff0dc2) (ReplayFast.packedGroup 6 0x233403881572412145c21a80250822518433e425b8a0a086a12cc4210a42199440c42578c524daa12ac3670229094e25a851c84a3186428e827704ea0132125c99b01da271a11cc277026908a60a28158844f4c0c8d086008027004c238421b802612fa05fc013017d080e009824a83d7004c16e408180260202048c0130121079e009820283cb004c24f41dd80260bb20c7c0131a4105760098820800b004c00241598026214a0a8c0130a85050600984f2826b004c4b041338026186a08ec0130e8d040e009856281e3004c43640c9802624ea054c0131265029e009840a8113004c497407380260a1a038c013124501be009891480db004c0ae406b8026029a034c01311f5014600988d4809f004c44b404d80262242025c0130fb90106009888e805f004c017401f8026022200ecb7d2771004e009801f0cc2007403581dd07ea013c02580410656096c13285d11ab90106009832b02a2210a009c01d002621f400e804112d201cc0ee806d082e007c19188cb0fe6422c3fb82250ec6007400f806b00d207741fa804b009a509449e83b1259a0fcc3c9814b026625740ca832922e60942020c01f003a0c8c46587f70ec601ac03481dd07ea102446f83ad07e607ac099810304a1004e009806903ba0104204801f0cc2014442c8503118e0c8c21281e72285014603480130082007c035805100de232c3f980a92116040c8908503115603b449b406f802601a42819091028101460ee80690026143c020801f0cc201ac028807500de01c42b780a9875a007c035806903ba0fd43fb87f30ec6422c1f991210a060792038c01f0cc201a442a850310d20c8426d852a802701a40ee80410812007c03583f500a2004c03a93fb063a01c442c887111960eb41b7928e80e3014403a806903ba102400f866100d61adc3fb87f30ec6422c03888d106ea107c44c4071803e01ac0ee83f5075a44841f98b0303c9004e009831d27f5004e03481dd0082102400f806b0026236446587f32116448458189368027007c330806b00a2013c025804d23ae004c1138ea71c523c3c7e28cd50fea031c9e6848d08b61e7437e86810f961bac16080f110a101be027804d07450106020887700da01c403782790071010600f866100d601a40ee83f500a2012c02685db0d5e1fdc3d986010bfa084c00980c900de1ff4020850f1d4e38a47e293cd0262259c3814041803e0144020804d22b602a485b836d12d502a6098813f1c4501be0258013003e01ac03481dd00a2013c02685bf04663c3c782850f08aa3c2200ec01d00d1007e034801d003e01a40548503121a249408e88630656054448e806f16bd04760ee80690152143c00f806b00960134191811d0296065419488a30cc603b42b7891f0fee1fcc8658ff50556473448d91ad1105047600f8225064601a40548503121a0ec4035869100fe4344451830f240502a600f80a880d7007c27b806b09f602a63eb814b27f60ca419588a326d2218a035c4f70096013410d819727f6052c194832b02b101a603588ad003e244403489270096013419082810522052c114406b8652174a034c1dd0bf604d44a1801f122202a40c788ad06562cb200fc23900d20144026801f0906077402593950a2201ac67f825080d30144026801f090607740258239272a14441298cff032e4fec0a5832b02b201a426c811d1201094e5018239809a007c0258cff032e4fec456814b06564da4435401f83ba01b403985050836007c282814b09ee062c0a88239064621aa11cc6b50fe63fd40a8804f047209ec14090a5115908e67c8880a803f012c0268505032a0c7419583290472252c28281dd00da01cc20d823900a2007c200850711d6094c33189272286108c4df4253915622c444f865f2591094645d80ed12dd08e60ee843910120c6484b8a7c844f01440268fd715223f12111c08f02ed086e27b8b0283d7014409380750266249209ac06d00a201cc10d406f921a04d4492406b80da07ac037806a843701d420d42179df20b0479c41e789b6136445f406f80de01cc28781e683d701b4039807726ee105a0f4c3112021022e2f0808a83cb0dbc498401d80de01b400e831909e20c3421c86dc83bb07ac0f2821709ee012c009805122da27cc09881a10dfa1b64375821b03d20ca4195822305820772111c13103421bf437593071712046442a866101e2194210dc2c504c24c5a10bc05100962252108c319066907ae025801300a2013485f8e1e83d33e341f68f8a83cf2c4c25641e58096004c028804f1e0a0fb478341e1a2da349c85b41dd9eae0fb47a8418f82ae2ab20acc8ab26d221a20a8c04f0096464a054c157015105061918868826b1364471413386de259208ec0ed113d040e028804f0be64eba054c3291559028e57e8b06814305ec2d4817e813f195c956847e813b0c5405d408f81c202da045c423075e1dca03fc2810cc61942034c4fd1fb5008601c91091cc9006e10882150bfd004e6bc804f009a354c2618013003600840348d488043006c009804f009a130c6b782071aa604cc01081611aca355c1fe8af88037007c038828f003607346b540219aca004c027804d0986354c6718b888037004c0268d5305320a546a48d7b02da058c6b28ce32666355a009c04d1aa601446c1806f00e6113c22a845d1b12363c9d28013009a)) (q (ReplayFast.packedGroup 6 0xdc72080431efa05bc68e805d27923852021c05d1c2a3de409889bf087e3dbc069804315f1034e7bc805d1c2a113c22a814e806f3a2404b800300ba385409881891af6068c37f8bcd02c24edc68e400b81a63dbc1d080030016143c7bb8e89012e051c02e8e150262323c01b8e412666068c2278701095a1cd433c80e101b21a1479c820b00c20a3c17940d99d12051c00580030a1e3ddc0698f6f01c20e8404b805d1c2a4ccc22784ad0262068c38180451f020e4c2af8ec913de2df401580d9022903861d0809700ba3854999844f095a19e409880451b5e0aac7c080010416468206cc3a1028e12b4079805d1c2a323c34482a924323b247b983850201034e744809700ba3854069844f2666390401bc161006d034e001800b0a1e3ddc2858f7d07820e2c7448097028e017470a8131006e0584720930703462e2c37f870304021d3c3b480d9040a3dcc19f83ed06b235ec2bb80e0806f000c005850f1eee142c7be8e89012e34740bd805d1c2a04c40d186ff179a4d840c48d7a8017051c02e8e151d1204c4005816502de390468e80cd27d6068c22786ff0b56084c5e68f6f101e3dda005cf3900163ddc0a3805d1c2a3a24098804501a612a42d5839b07523dbc7b98f81006e085417840d39d12002c7bb80d51efa017470a844f266639040b08d1d078a0462005c9bf16821ee40a3800300ba38547448131191e0e942548291089e11a479c800b280203dc720821f2665002e0a3828f01e60aa40a0803910f6034c47840039d123dfc001817f137e1ee44f4800b1efa191c073844f19b224fc1df80970233017470a813103464ccc61f8e4102c23472073c14709520e6c1d28f7307d63dda005c05d1c2a04c402281651c8205bc68e8031019a4fac0d18741260e113c3808f7301ce036436640039d12025c02e8e151efe04c40d186fd0dfe1bac5e68003089e11747b981c7260e0464720800b02ca05847be85191a3a4c8401f8f6e838f000c2278f7f00ba385422e8f73038e3a240988097008a039c85b80d9802203647c041c7806e00c47b78d1d007e05bc28c40e780223e041c783931ede00fc7bb40118576017470a8ffb042d000e02e8e151d1204c404b81a30e021cd437f8bcd0dfa1bac0bf814726662e2496e8e4101ce000c005801102ca05847be85191a3a4c841d28c3f1ede0efc92f81150f5a406c14781c7095a3ce4105867905e5071e1df933d1ee650fc80c852f24be00b437f87070e020174245849b0ce20b3c0ed923b038e3e049a28ec883b70aec10081db03f63be20bfc05d1c2a3a2462c817f0436025c153417f80ba31647bc8e8900ba385409880430a922be40058e4102c2347442580cd170103ae04b8e8881c328241d48f8081b3085479c4097819a025c68e405d867a3dfc02e80d901c20b4407584770a223dcc1f88d7b030205e2075ce8905a2087c02e80e1089e036419e8f790436145c04086750bd6103c94d8f6f290e0e3442240e181b23a2402e8dcd026e0cf47bf80eb030606047b48d7b018e0fbc1f88f771ee645bc1cc837d24d63dbc37e86d9069a2e1c2888f7d2712002c0bf931701c23be40f688b6869b086c28b80810242140403740eb81b23a2402e8dcd067a3dfc72080eb05a2087c82181790a22521c0ba84ef22de482c7b983f11af50b4619e8f7f1eee0fbc1a640d980ba3734744833d1efe0b441b38e4102ea05e407583751eee03541f583ef20863dcc6bd916f01b2521c2eb88b686eb373410f885b1b3e410c1d2948686cf0b440ab8ba685a304a40918e8900ba373409b8033067a3dfc4df87b913d20b4423b83671ee635ec1f58f77043e03743d58dc50346080409a870312ce3e02168c66d1b9a3de4a4384411efa0dd416890491fce462a1bacf7f1ee612041f5842f25f23dda10fcc8f01a603340638f1d1a3a35ec90592e507a20f641f241bd81aa0dd202ec143067a414407981bd043e03d410d805d0bf5087e19e8f7f025247542fd851b0dce145c0408d3100de02ec10f94ae837b414419e8f7f191e06f47b983f1069b35ec0c68334837b11dc0de9329153e0d342164375827e0e443ad4367867a3dfc1f88a9f1ee50d5e8b79486867b064419a420b9e72083410543378bf20202105c20b1d910c7e12387bb203e144c01480bb280102e61c380b8857f020428b4097818e35ec90580c71af6025c0698f1d01aa3ddc0618c8f07a20f6415f4317820a3ce409e8c8f051e43a418b8f6900f61bac37e93cd207a030c06a80d3018e34747bb8f1d1af60264127824508090c5e118813d262a3be416082070e261c049e680c7030e35ea105cf39040e085477c88371f01053e8b78f72820300d41d08e890202011418f83171eee16ac0a3850b095a3df433c820b1c8203dc08a8f39051e053a105c131008a00d42ab90b71a3a0804105801f01be3c7218bce89020237340e08316863f070474481010a1e16ac6e683179e7243a416d8a3a8203035406680c71eee34746bd83d502010bc606a8c7885db1c9c15842dd877e483216ccad909b22bda167c2cf137a13745aa42cf89ae136c59142c9843e15049be922a857f0f9406042ab8cd619c425642a785762e22148caf50951084e1d29226819f34647b18f171e9e033c109896685170134040804e8117135c28b8519091a0fd4045428789b22c92130c3750a06) (q (ReplayFast.packedGroup 6 0x18642b6858f0586028a06ccb35135a2c048aa8b3c81a7079c09384e512b5028e5aa8b6722aa2bc2049c51d00f30044048405d8a0a0afa019c5110101004662b800d801a17a403c8011012609dc02e827501b209cc2e38033065e05ac27480a30d1e181428483fb0335028e1398275001a01e4019832f002205ac274809304ee017406c8509136501b60748062801b09dc02e827501b2003426f805880433afc5868f3e801b034c03c801104ee017413a80d904e6099423580a3008208e41c08b7d0b821a3c12e834f12aa0e8427a80750a8a07f40ea91f901ce06fc03680f7065e05cc1f18b1b023204bc0a08e6f1d1a00847178e851b560af400641419abe42da097c049008e3c1208ccd8504123bd207bc0790065039e3188b84814709dc02e827501b211ac00884f5025a02140698079012609cc0198157065e05cc05185e50c1607541b4868f23f205140ca80c1004e00941bb81f701ed028e008827700ba09d406c846b00f200cc0b9832f09ea055c09680d309aa024c13985c7258607f415180a3029206640ca80e7098e0dfc97f85450942075407bc72116ea3e6c2768ebf01ee42dc8cf80cd1a3d03de73c8e671b4219fc5268dfc814701e4019832f04ee017413a80d908d6004427a815709aa09cc2e381450d1e18141fd819b09ee1c8405140d380f200440b8803280f30c5413a80f700f21a3c089823880f309dc02e827501b200440698ce104e6024c1fc90e1066a0c74246807909ee26fc4f687f50ef2279437d89cc821304bc08441078c7a11ea080c1e51a9503ae09e869a81c300541a140d380ba024c13b827501b2004401980f704e617a42748165022605bc28483bb008208e402c82b907421a3a051ca6d13d6268405187e11fca42aa051c6a31361026e2618d7880f3055c2e3827700f21a3c5be84d30ede170203cc27304ee181430583fb01360eec0ba403388d609dc13a805d01b2034a008c27704ea017406c809304e611ac0708011066a028c050807921c2040446281790bd203ac1218183025a2dcc515818b0fa224ac01983d5137e29b45ca8dcb088a3db2019ca6d12563dd46e58e871e6e3bdc7b880d50066081c63c410184ee051ca0080eb12e5028e008833504ee09d4070805d01b2024c23580f301ee051c2d58041047201644aa80eb0a8a1a24942939d02f6090c0ab818b127e028a07bc7a30b2a2e42008c0e10126017413b801101ee05140758973025503de1398011065e353417b40eb8bd209d402080590742503c4ab4079915e40740128079016d0046070809300ba00440bb8b87065e09dc13a80d904e6297c3e640e7810a0d84a1f802d275208d2008c32f01c209dc13a805d01b2024c139846b01ea051c2d5823900b225545be85c100ea058c0b6930109a2407449f8011113a2a1a070c27704ea017406c82730d1e1c8430581350c0a024c0ee832f26ea171c0708149137e039c0bb809b20024b94284819a81cf06140ab892b0fc5038619785c704e6050c0b183fb03290366026809108521a3a069ca6d0005024e13a827703ca1a3c09a8093066a034c0b1887281a7024c13b827503ca09cc347860b026a18142e383fb1ad9024e13b827503ca1a3c09a8093024643f2049c27704ea0794347813526ea024c0c887b0812709d413b81e50d1e171c139936d0b3a0de48738027005a08bc250405d86520cd418a827504e609dc02e81350b1e0484049405d88d60cd49d882bb04ea09dc4a3868f16fa095c01f8145009a0024828815912aa12a42e080750742017426a8705127e17a41ee405d84ea05140ac81d704ee255419a9109061e09cc06984f7030a14248ca805d01b20a9435087e92196273446e89e481b30c3c59f80d914aa0d2450c40d98a3e0c3c2f08a37044a0c8c182405d94260172069d2fd033605ac051409793520c444c2405d9bb23d04767800d1c89016603581590d1d010e35c8b6e80232ed4008403f8c5208aa01bc1472789004677d8bb51c2e0b0479d400f8cda0024345400381d6003c7bc805d1c2a000c6e680e9025e00cc6468011006e10f401f8f73070e010c37186ef0f024e6c0839231092a09f43e9929105c6083c39140438006373402e8e15025e1c040d18e88807f0044001800f006e521c7bc8dcd08823df499e83d31eee3a2427781bc806f017470a8003243a3732008ce890022017470a8003264a3732008c00f1ef2017470a84551ee6113c0018356801f017470a80031b9a04bc74480970022068c37e86ff0dd61b84590800f05be3ce2008c0371d12025c02e8e1500063734074812f008600447bb850f0a223dfc7be81a327121bf47b786eb0f86113c22e803f1ee50046744809700ba38540018dcd025e0e141c98f731f02068c37e86eb0f862c84227801080873a2404b805d1c2a000c6e6812f00664c7a01bc0431eee3a2406a8059006e390202cce8900863ddc06a805d1c2a4c1c02e8e151d12000c6e68f7701aa3ce41608ef9288a0a3c98a90e88087000c1d2804300b2367c0ba40598086000c0bc40439d12025c01bcf3900ba38540018dcd01d201649e690e9062e1bf43758b2105760b049448ef88017008c08a40038006017470a8e89026201140058f79006e3904021809726664c1c0d1844f08aa0aec38087031ee6004c3c08f7d22de3dbc6e392fb05c63ce2021ce890016) (ReplayFast.packedGroup 6 0x7b607689de80ff0c5c03f8282838b2b1456c84dd1379025e33691a506721f140e28d4d022a01ac1108879108e26fc39081ec8113140c044408b8116025a16cc08b05b10cc604584bc864f022c1a0431f81161d2a18cc08b08f10c5e0458a0c861b022c2704307811624b2182c08b16c90bde0458a6c834f022c0d342f18116317216fc08b250d0b460458a04859f022c49f42cb81164812162c08b167d0b0e04590fe857b022c4ad42b98116241a15bc08b14610aae04589fa8553022c57b42a781162cd2152c08b16a90a8e0458a808527022c5114291811629c2141c08b157509f60458a3e84c3022c571425f8116212212ec08b14c509660458a6884a7022c4cb4243811613d211cc08b14a908d604589b8845b022c4c1422b8116278210fc08b13a9085e04589ea8427022c4fa4211811627e2107c08b16a1082e0458b1c8413022c591420581162c020fec08b14b507ee04589c883ef022c48141f18116194a0f6c1ed03e23e142208dce83e3110c21f8dd283db275c7c740c5811a031436a80ac83cb079432d8cf704fe10840f685ad0f9637420f6ccf715be49da0f2ccf703ca09a49008aa883cb17ec0f2942519822a2a0f2c26919ed056628b81590a310786850832704ad06ce04581a9133a26a40d990af0fe61b0c4d0899b240252c44cf9425133106ce0d484ff133906a604589a903522684501899f09b2266a0d4c08b135206cc4d285db134206a44ce8a03211e267a0d4c08b135206cc0d489a4836706cc4d081e116c626620f0c08b03c2267424489a883c3022c4d089a91406267c0f09091133107864d08b63036726840d9899f03c2269c093899d0cc210941e641e1856e266a0d9c9a11406140c5a5821b09ca0324904815704c2009404781b302ed077669e83b91b1d010e045804280930124022846683b7151c2a68597280907460a284068117022c19841c78846109452b41b3828e4e8a045c319011502867b28e3f096e3d82045c4e320f213c4045846b061a147428c80a10a0a01f446281d11a19022e235808b0d7e00641b8862f09e20fd418681c703ba06cc0ed83bf09ae0d54a3e8fb083b71aac0ed41b38846195c00c85d90aea17f47f487c10f3a1d54957898b036633da0eec3f5042210ac18e927127c1076e21c89b483ab344c68b8f4683a3051c12941c78efe1afc0459131137a1aac00c89af0f7e27720deccc909ce07c449a41b78332066c8288cc480f3014c03c4189a48a0df4207861882ff126424e801e82f70a0c9f941659bd63ea42218fc882a709fc3e5414f87224e6a054c82d0151050610e930f05420ef41e7860d07aa06da09ac0331b4d01360268516826704dc5b440cf82c6033a045c46b13d211ac099808b138d04ce235813281170c6480c8019063213c49b884e30fb6406421c846b06aa277c26b808b09ee455412f848d1ed651f403a4133887226da097cd771a8e0a646b44107820e16f208ec49b0435017624d805c8233024428e40f78cee0bba06cc1d12631034e26e84db1379033e0b281dc8103051c02083a104ee02040b783a9019e09d40ac85c102ca0034253903f01a613d489d881d22121e64828837302e2032c1c08955066a0c7c5ed811903c1034e2f483e0819f02040b281eb0a160eea040c14700820ea41d0827502b209dc139800d0b820204051851901a6033c0b08163282e062c29b889d19c9034e0c8919d20a1033e0518275028e056428c850309ee07ac13b804107420ea42e0808112aa3d141c08273032a0cbc194817b016e009401188af022a0d74079846327860ac413d8119019e034c41c82cf1d4a389c4f9935281a71644654844b045a0f042988fd0819f26b44d580cf0cc23fb4210840d15a9028e00685fa8103503c08e4077801a0ce203ac0810a3900ae0228b56803b135403a802b002a26ac03b84db137a163c006801d26d901de01584d500ee272203ac4d500ee00ac03a8b23024e2c0462784d504a2135403b8127005601d45808b230cca00544d583f5075a0dbc27f84c907e615b43b087630d1e039c3bc90650fee123446e815308ca075c18e82c5241e2a5203ac075002200ac00a89ab09b626f428188cd04362df42cf804a80eb00ac00a89ab09b626f426a8adc8057003426a8339063a0cec1878011005601dc00a81270a96034c28b8519091a1044051911901ee01d41b59329153e009c33e814b025e26a44ad86630d6e036484f9058825f137426c89ad06ca0c1a07bc0f7135a033c21084d912f6049454282cb15a9034e008800d00d2152c2c780d2803b1864721801c81a7135403b8015024e140c07b89ad019e13645428a11083e2b52015c59500561a3a067c0cf135900ae0158595094a128c2878132819f2a3450c841f15e100ae33c80150a8a4cf403a80010bca08d42ca86490a5e135403b81270bf2034c015901b0a2e123428c804b0402113483f884d1b520874a009461265605dc2fa8527019e03de26b84dd059e2cd4518841f1555033e4bf933d16ea2c544d684ff19f606ac85b86ff0e021c0c5e687350ea2033c67782f305260db412c857f1f85034e92f85168147129409a8e4300a62df4265405386be049c00a848d09aa14440f380d309ca014c06c800d22d5014e24692050cc2028c4de89ab223e1e2c3bc846106d601d40298b2281474814246800d22d6))))) (q (q (q (ReplayFast.packedGroup 6 0xb0498285791c5502c69728d0a806b04f40d08703041a00d485b82db008e01540c68e0a81430cbca5d4057849a0154019803700ce083401a813d065e0abc85b838102260142019c033049a061c0618329031a064c02b88af004a19f202bc033031a09340c380cd01aa00dc033820d065e000c14a80a12706015c69f8cf51a1633e416080b0814304f47108e4b01423c1a02bcc2f0067031c1948037065e000c0338295153627cc5d7832b270636440598d6f0066354c04d8a4d245e35243798161010e355a019cbaf065602cc19781830066015a059d30f04323fac1e782a08067050c01940578322363c0c18d5706564e0c9878baf065e000c02b803302de1dd46c684b70661015e197943b05624a141578905020e01cc132816f0f3e015c2b481ca816302c491786f2806705d40bc83bd00661e945f240ad8e0e2f3414a902f0159019e197800300ce08641238757065222bc0dd8029012a00340688249054236cc671894d01650256178899480cf0ca47578037027a0cbc00181b3058238140c1818d032238cc0338d6b07763b949e58095018e0fbc06783f11dba037c76b80b908ee09d415f923c81a300344188114819f1bfc0678bcd015a3422067c20d00060a5437f8701179a1c1c39a80cf205e47b417581ad015a342c15d8828819f0a5410681c2817335ac0338ee502860fbc1f8801f1dba0e6476b40b39ad64edc68440a185820ff405840679c6635ac4768db2806f3a140508d1b006e061c0c581831af23d946938e13018e068437e86ff0dd61b841f88f5100ce20d40b08dc880cf113c0b081691b923d8408480ce806f0ca401b8e13031a06446bc8f6500ce0fc454f8f5080cf38fc01b8e13031a35e474280c703223d9403383290142346c7ad821b168202e41f78c711ea23d5c6e4843b0732050c02040379c7e019c1948e85065e000c18e8265022e011409880b3032635e40638cb703424c1c37e87030dd61bdc57c86d3089e19a4259828105fa142411d801303b205e401b8f5b22f24bec067d16f1e9100de28780371eae2ddc7a440b3822e028459b8d1a81433a1406680a10349019e7428067034a3a1468d80cd01431bfc5e69213015a38fc04681871af1019e0068e8506520cac197800301463b1c01a80b30402088410c80e70d1e2df47b38ef505da011c17b849b119a0cc40338dc902c205bc07a80a11a4e143c8d08f5680cf069437f86e1053641140338e3f0306384a059c32b001a0a82051c21d0541025e19a800906710216016802500524dcc9a081bd018100fe0f882ee805f00bc13982d0805f0c54151400f84a60d241164009814617ec01f84f7065e09944f3802f0012003c347817d0c9215b483585d90bfe1ef47f286af0cc606a2017c32f007e279c18a8085061e13dc1328509005e069c04b856d01660c146ae40b38c42198c33082c5058e0b7a04bc5ff0f7a3f943578661043d00be0ab86950cba13a41db862f0c8618dc21a843326ea2df42eb815f00c20ea413c815102ee43dc0598195005e0924122824f090e06fa042c265061e02142b285db09ee09943f487e10f663f942ff90af0ada2df404b829f1359025e32e8508810b176c18780090d1e15b497740839e1e011c7b28ea71e1e34f409e82070062078a01fc0a3010603441978315019e025c1248085007e17ec62d866f02ca0ed2042c12b01ea00a49d48085131e09a410b4085948e2a6427f887e8107020c0a28085019f0344197830f033a066412481571256085c16980cf155e0c845ce40cf9466215a042c32f01c9020e2fd8083010a034419780770d1e4dd40be90f31062033c0cd81990492093c0a180d90d0e0f9c1a5916f27aa26fc495916681b30cbc06880770d1e15b49ba8be314663e644959195058646fc4f389c3109d033e06880d9019e0522068c32f01a203e4091819881f303e419780d10336036c2fd9249020103e600485fa81cb09cc3e640d181a203660c0809681a304342fd4097865e066c0b380fd062a05ac0ab8163012e0344495831704862f4a068c315065e066c0b180fd02ae059c0b58097061e09cc13780d1170e03e4072931510be098c49584bb0aba036457289bf059e09845438a1d135903e64b180850ac1039607c80e512561e5c09740e5852214e453280e514a103e611883bf12560772068c27104de09cc18a80fd02ae059c0b580970576048410185fb02ca01646c98c5b01f2428434780d104820f7a18bc0a3131e04bc1df87890f2d04be09787331b462fd49af40f98cf20ea407c83a5059e032c4958ea31eba2dc448b4097830206140918cff0bf60cbc00480970d1d090e6c985fa8347087c188898a827f04fc0d18b590e0508fe2729425284105c6282819882cb05f41d480e681a30afc068824302d605c43248347137e270c0b240d1857e18bc92382cf137e03cc7528fcd1fb63f5406a80b9072203447e0844f08a645bc7139051295107b635a902b20de26aa0efd4b1143e26f20bac17507ae05e20e5c04303be072c18b41df956a0c8c0ef40438396010a0efc6b10fee1c6411f81df0351072e55a81a904960ba4140828903d90726103871c837703b4045411d8a0600440448519168a00949b187ae800b126c002811c822316dc3f440f196b600fa053c5ed037620cc05d81110392072c0538a3501e10a0e5708b2b0379) (ReplayFast.packedGroup 6 0x2ef49b2862b04ae0f3c4578cf70a32032c27b806500aa008437483068043003418a8003001205ac0b1804304ea011c022943f07420d8401693a926ca095c1398b15267a09dc01380c11322059c5de8c91045e18ac1e788af19ee032c33f82f50042018c85b406590ce19fc17a80210f2a018e8d0838907fd01160b18275001205ac18a8043008e07ac0b38003061e09cc006827702ae0554060819d0a1e01144ca805793a622744d582a9142e09fc19182d920250116001819d0a1e032c5e08b1503d60034022931527520b4c5b9802d19ee4ca402a87ed03aa0b9c2d84055935626b40f2831e808f05140c28158808b2f042fc819d162a143c06580450fda2d847498b490ece3a72022c0cb162a17e40d087030ed20f8c44e8d630805010e00482750a2e14740378185029100de0018334806b09cc00187cc80670ca412d4031861a0c641938b4f063d000e194803100660cbc0018145006e041c01a812a806f00c4019821d000608a40c8818d0235000e018819104360cbc001803705ee00c40c8821b065e0acc07a91ab0bf500de0188191043605f42fd403580524ea2018c037006a010c7058207008e380c02a8cf5019a00c41958dad0066087419780030342078c37f870107022f343708329008a354c9af83f7077e38849c18e2b11de0e3c70f92171c3501160c38803032637e414e8d97028e086c08982f680870cac0218032806b0cac019803500870ca49444035806e010c103821500ca00d4195805500663c4468593831e0e01146b793cd011a1bfc5e69337015e0b747804045806e010c103832b042a3c446298033043a036c13c93970c0a0fea021c03500aa00dc6d68033065e015c884902915d2010c1608d0b019a00c40228033043a4f340f186ff07022f3403193b71add018e089880280af00d41958055006e36b4019821d065e000c02b82790186038c03393cd0e021cd40314067808a36b415d82c12512342c783803116ee468478085411e21015e01a80450656015401b8dad00660874197800304ee010c15d82c12512342c01880cd279a078c37f83810dc2007c3948db7028e3c241c883951e0e4e0c7884043806a015401b8dad00862a6c8cc832f00ae000a021c037065e000c0c3804300c70bac02bc28f0652022a021c7310e6a1bac3808087207a33e201ac32b00aa00dc6d68033043a0cbc001803500ae036c0c382791c5e03bc021832910a2022c0d786f28087081c02190291cdd015e6818031006600dc54d805700c608541038ea91cde06d40fc916c80c7340c0188a9b00ae3a746b2808d008a00cc01b832f000601b46d580631d52019c1c2838b1d2e3a541a2922a80cf00c4364930b179a0a3c99b879b1d29018e74e8d031aca023454d8031006600dc2b683931166413c98586d7228e0a3c9af933701024ea41df8e950f4a367202bc0450066087401b832f0006038c9c182791d5208540368dab01023a848a38395209d01561958057006600dc197800301464b94033806305764a2404d80550eca028202ac0c70576003402a82c11e0e4f3437f87010dc21ca46db808102323c2441589e905c6053a02ac0551b5a382c1038e21254614bc2fc81ab16ee1c0470d87510a8238ac1c985812092177a031c03301464b94033800d00ae00dc197800300e6354c5f480c701424a8c2898e0b040e1c741478297099e365c040806280e700cc0518057006e019c039809902c202549c180a1202a18ac23140959b5a4a8c28989f3008a04cc9e68b891b6e37ac381844f040e4d6c6ef8c4d110d01ce0518095014227cc9838073026602046cd407393e64c1c72580a30bf201cc1478e4f099e0efc09f40a1a706050204acbaf29062fea039c9f325464c1c28981c91c6d019e006832f15d24f0c04080251ff2018e2f585fa80af00dc6d680331c0600d419580a325ca018c6b2805702c238bc07788510de61ce4033910920520a3c737820705d5019e01b88510de200cc021932f228e15049c18e9506b63a7202bc033014600dc19780570005018e0198037065e000c05192e50102015e6d58ae901d2018c021c215040e3aa473785870a2500d615d88d31a9d00ce01b832f000600cc7328295006a02ec1588285105239bc02b8d4f0306063471780431a062a6c38491ec808700d4197928500660abc05d82b1050a20a402b8d4f03220cac0c1818d1aca019c4828ea900e603d4737809504ea028423b8e9725ae154402140a1a28e0afc4f44095806a0cbc9428033055e02ec15882851052015c6a78191065606346b28067120a03d4150808112a2451c4f440679d4e050c03583ef1d39015e1978035017606ca01ac329006e0cbc00180331cca0a5460c831d04ca094c4c281bb012a00344c985db0ad61fdc38c87b30c020cac4b8862707d208f2019c037065e000c0338295006a00cc194820d027a0684380873519e60bca01ac0330652019c01b832f05620abc142882900ae00d41c081130081015e197832905620a14414863d250a03cc019803700ce08340018295027a028402b87a503421bfc3808707015a1cd417582f30cf200d405880b9260a02cc29785790322101c9d38d3f1fbe36441f783f11fa23f1c2b0813508ee0d8a05ccd0b054208847888393071e3c1c4268f00816719e416093050a5e15e49d38e2a81631e940c68c890162)) (q (ReplayFast.packedGroup 6 0x164068831104fe0b1c50b80890cae033c50840d19362034402c801713fa08d419181ec81ab195c33d80550666176c15a4059936213dc006805909fa293a02cc01712ea08d41888303136d005e4d8801709ee003427e89ae802f03544d88089019608d402c8ad920c61fdc3f990cb0d8602646ea80d9149e005c4d640d99baa4514527817b15a9035606580d5017e26b406c823481ab032c4d88059019608d406a8017135a036690089aa81ab08d406a899515de0c4432f88b90131035611a8657019f3fb44d540cb800608d4067826914a2000c11a80cf04d2032c068c089149d032e06783210cc608d400180cb051226aa067c00314822a1c06780891509033e11a8311079226aa056c42504fe054c166842714dd01660088c5702ba09bc03a80ad00b103263f98ff50599025603680948113140c0064071935608143958430801b280c00680c9004a01c4904936305c901c60068157206d003634a800d00e21394466862f0c8618dc28c8517028a07449d1832d03de483a006c0890d2a139446685150c5e18dc00681d081131394044802526c651fc0ab822300062cea066c0d309ae0c62065c27f1009031e7fc81768183082c3aa81fc817b03ec6dd40bb836603b415540b9891e3192059c62504f6112201dc03b273d008621b80f6800f001c01040b18312008202ac055004101e603c8020803b0074010407780ee008203ac5f900e9024e049802080a7014c010401180220082023c047004101060208020802b005401040af824e0082056c5f90969029684d802080af015c01040a38bf220c2050c5f90f49026e2da80208133453c0104095890a0082037c06f00410116022802080d301a4010408da4b60082025c04b0041022e2e38020810f161c01040858b320082041c595004102062c7802080ff1824010407b8c060082039c5f3004101b62f4802080cf167c010406588120082031c4110041017e207802080bb18640104057800e34ba02ac00718ad011e03c8250808b001c19c404381ba0212002c505000901060038566806f001c16a402180422712014c037067500864f380210422137426c84d513ba5094014800d03fe27da006c329001a140c0ab81990082067c4a4404182ae155411f40358652141467f805f19e202f40bf402193ce00844fb865704221cb401a92c903a500d64f3802113ee03b43968e4d0652010401a804302420cd40b58198808727dc3968e4d00820afc1948043095a0e0419a817302d60ce4192819b0492020a021c329286605ac90140359d4a069437e86eb006a2d1422781291c4e04c408f40418cae084427b8fed2986299a01ac3291f2e048419c833505a6389c7b0824900f613ac6f740218422079c010802980064b3c044850302ae0cac19480250052482415f936328c2065a010c00300ba08440f3802124060c3c4ee803504f60c943ac866113a100d662b83290cde000c484920f26de0864828805902b20a2c0c280df02ed0086108802114ce2a9c5988311143900861088423006a198427d8021149609fc1888758804313ec3308211050200843ac403584222a7453082810cc60c840f440318cc2329a010c31113250036281802080074464001919c80130e147a68ed50532378a003c007001a002427785fa805f0adc198830104b1002600385e904e6003413a827700060994017830f00120c54204805b199e040c28e8a3509ee03048a68041028a06540a581670e924a8c018869705a619540eb8315061e00d402183b312f625dc14389808087401c4bc4035806a0c8c1164035861e1d148a48252806333dc1749149219a1fec4f6402f800e003407085fa8043055c0cd4007800e00da007c6570cc2274a003c02f00420c3c139800f0086001c022909109fa09cc006821f0cc20d2413e829309ae00d408b8030808b26f411584dd073a1f84807839709122892003c00f000e0c540048273000613940db4043935a25d43308cba801f00bc0108315061e09cc00684f70086195c007834912e9003e32b86e9001d010e4e9866106922602018c21f16721e2c3bc947503f500be0038009000625440b84021800e000c0048315001a33dca198315001a26540048273005e00844c681c7006213f48c2403189b60492010c315004233da017c00d062a33dc00482730bf200bc0fe825d04720c8c5a782590043139408e40078006002418a830f04e6003413a814b02d6058c02181eb008e008430786050c160ea428c84f70062265467b863305a6095c052931502760d4400383ab03b6169c2ad82d704f601140e384c50cae0c2a022ca0117c22972018c0210c1e059c004816b0a3213dc2b68163062a010c0f5814b00060c3c139800d00c6011402a8057006213040ab8b0b0c9a26f2018c5030061015e28c84f70296055c02b82c9104e071403f40638042183c0b3800902d6146427b831502c6010c1d4860b0c0a09d402381eb0296000c1878273001a18cc1698257014a4c5409d8351000e0eac64881db0b4e156c16b827b00ae22744d589ad0842196c64c89ae808b00240b580210c1e146427b831502c6010c0f5814b061e09cc006830710ce055c02a84c1137a137466e402182c609d4004816b062a010c0238b1503d6059c001830f04e6003413b85f9008a0e8499e943f19220d842978027005a03049d4822f1322) (ReplayFast.packedGroup 6 0xb400f812d028a051c0c5819302ee00ac05b8027004a4cfc1b08ced0796239461a8875017a16ec981402d811e0004007802100fa1472010c08f0a0a1462008c0050131003e002808f002e001c03d807f00de0044246808d0a1e12740028029061e011418e80010ada00842f186a10fc23f94007869d1196274a010c08f000a003400382bd1e5e3a8c0758f5c8023023c002801100aa0242008ccd3011e001428b806f025a01fc03d8029061e01140008007051e10640088143021e058c00d80890066064c0158037079600844728035006202c49a0855923b6021c146803e8043001494a8cdf039a14fc043802d004100de047800500fe017ca3e87ad010e14f406b80f6806b00140038d611a0203147394031800a001c2d790b71a5234b49708e468037001402a4011811e001428b806f008a06440a44001800a023c003828f0cf202bc00e8015011600440418067010201e403b924500024a54472801b00c601ec03f804b00de10640268005000e16bc09681930132062c0c886a91192172469281ab216e4a4c37e8d290db23604792897d1e05006e002808f003a01e4003828f01064a54472867901020004057924500ce004404580150126013c94986850d0601840e880c31a5630d443a831b0b7642da00cc005000e32fa002c08f0112006c4de8019000a0224001801b00620a9c05c85db0b661fbc54b8035144900c600c80050112000c00d84210076096415e827f20fa10343fa82a5006200dc107403b81121984001801b09fe0cc445c401b8036023a01bd1730031006e00c8005006e087c1d884b30032001401b82bd0036000c330873b02161fd412984230ef201240a5827f0f96097c02c4037803613645af401b83f6006c84880168037010c0fd801900a20aec194800318ae099c0508d93014601ac00d8e85034a1bf437f86d9179a006463d8c570cde0ca401b8d790076346c05a80f1031d006e15d85db00ea39940389075003501d600c866f06520aec33c89d9041a01c460e8dab20a2095c12a4071803219e40d2813d216501ae00c86791d1a3d0476781a5027a08348594043808601460fd8003036609a44c44043811e00d600c815d0a961a3c0f08075024201aa017c005011d006604e82ab013a02ec726808f013a022400c80710652195c12c802f04fe00d4153848f08420c4c0dc820f054a48dc8dd81f51d3e0144450401980e20ca432b8e4d00863fa427d873b0ada43243fa80170ef251d408b82d304ae4c549ae80188087023c04e8043013e00d410f40518b1604840288cfc813f027411640438462027c726807100860ca432b808f04fe0c8c25580c90fea0c3c14b81a30f6e02cca1994171775027e04e8e4d04a501c604e80711c9a07f2038c0c7011e022404e8071014e1fd423f873b013d029e03880c701520ca40478089013a0af483187f31fea195c15c81f7137a0a4c19180ac80e30a3c06380bf01520ca432b808f0112027405387f504120b2c06091bb246e4f742b68a6b00e1029e054808f0112027405340c78152033205fc573015202741a982048153023c04e80c7006a0a4a021c043011e022404e80a9042648dc05f856d057a2c7a054c329011e022404e857327ea073c58f81d706d613dc83382bc814f0af48314043811e022402180a7018e033c05489bc818f0ca4047809d0a6a50cc0fe814b0646031a067c043019b027410240a9814e0ca4726809d0e761fd43f98ff504a60c8c212865709f61de4024825f0159029e021809d0525010e04e822d0652023c0538e4d064612ac11288231ae21fdc2b6848d091e0cdc054801701920c3c0d18ad1025219d42828d8b11ae0674021851a819312ac3f98ff506460ca4047809d1fe21ab4a26825c8167028c19940a98bba2bac26b8c96814f195c0478089013a0c8c6b8848f054e14d4017409f86460ada00cc575003102760668657013a1f847f282ff013e033405385730ada023c04480a9246e276a054c0b3011e02242ed87ef12f5027e06480cd013a1f847f2847f0642023c04489bd062a03340538575154615cc2b6809d0fc23f9483184f708fe0c7455288a9114a244c595828301522c2c00b80d3013d032606680a70ae615b404e87e11fca418c27b847f011e02242b589bd063a2a9448981e505062c2a053c0cd013a1f847f2906309ee1f9c3ce87e90f66195c04785db1596135405340b3811e0224059833081730c4452e40b39c9a0334047808905f5029e066809d0fc23f9483184f70fce1e743f487b30cae023c2ed92b901922b2a04fc0cd0cae02743f3879d0ee2123c05984210f96500ca0c81390fd21ecc2ed857b0afa089c60c409d811e03342b28c0701da02742ba809f014e39340d940a781120cc204fc4d5061e136450f8017036600640538266813b03342b280ed061e301c04e84d90366027c17c82670a6a0c244dd409d819a15940768c0709aa0c3c32b808f0112077c4de8017066206cc29a809d014e272c0e080b90031027e066882301aa027a066c08f00520c544ca83110112271c1e489de8197022404740c9891a0cda063c0c908fd025e06980cd064d023e0478329012d023e10b8003134209a44c7402382ee0054a30802301fe031c047805c80b314942918c9d17ed005e0658e4d002e032c11a80590022176c38887ef12e901664d88017046a))) (q (q (ReplayFast.packedGroup 4 0x9fc0ad8aa105c2168a004c005011e062c0098001000e0174044831d07ea010400b817902ee0c3c05580bb0bc609fc06986a10222056a000c08f0112001402a800f002e00240008096801f023c002800909aa00a400383bf00ca025404d80732486503c972816d2092003c11b801f026e30f46a183ed1b81007e0028007138206ac38187690042007c7a84021800a001c4e081ab0e061c7c1478f130f9e09b2007c08f000a001c03280950012135404d924325ca2704039940f20920a3c3cd802902da059c03683bf001e008409e81ab0e061c7c4438c290f9e3514135823300aa015c6da4021811e00141df806d00ca025400484d5000e026c92192e50052059c0b6828f281e1e6c03990491a82003e14c800f17e635641f68e5a801f001414c8139000e27040d587030ed2003c76e801f800a48d2007c005000e38c46b38eb3196e08cc755805500ad002604780050052001c147800f09de019404a809b00e6490ca0792e502da1e6c82486a9138234ac22b8875186a239400490b6801f00140008055017600140478017001e021429480550132022400f400f811e001400b8001001e139404c80550176178c00fc005008a0c74000801f007a14ca00fc029061e00040d8824a801f0014047800f00520c3c0228007051e147428c83a90042) (ReplayFast.packedGroup 3 0xe4075916c8017001c88c800104a5002618780288003001402a8000800f00140034001801a023c002800900021a3c03b828f00d2001c02380630016061c0c1802902c6014c00e8d0710e9003604780050012007400380010d1e014c014828f00d2011c031800b02ce16bc03b818302c62c542c18187000a06ac37f8bcd029a35cc9db8d0e8017001404784a500a6022c00590510045002e59b867d001605da004c005008a0014047801100520c3c0008009001a0c740208017012e02ec2f186a10fc2403c7f882ad130100260148005011e002408280890656000418e8041002e0c3c05d85e30366003c26d81f2801f)) (q (ReplayFast.packedGroup 2 0x1e00380030002023c002800b2122022400780110646029450040118002000c04780070016265404486570d621fcc36181de801f001c005808f0002000c4ca808921221cf2006c0070bc6002a003c0170002000c0478007000a005402084ef00ca025402d809b132a15b427b80732486503c58f904925ca) (q (ReplayFast.packedGroup 1 0x71c00080030036002c0068009000a00648a181b10cc6290a003c00b0012001400080030036003c52e8a45143a26f2002c007011e001400e400f805e) (ReplayFast.packedGroup 0 0x196001c001800f0002)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok29530 : (runProg 6 (evenMask 217) (s29530,get4 s29530 0) p29530).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit112466.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H2_R1_H3_R1_H1_R1_H3_R1_H2_R1_H1_R1_H3_R1.H2 := by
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
  have Z6 := (m.upC 0 0 [1, 16] (by decide))
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z13 := (m.upC 0 0 [4, 16] (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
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
  have Z147 := (m.upC 3 0 [2, 35] (by decide))
  have Z148 := (m.upC 3 0 [1, 7] (by decide))
  have Z149 := (m.upC 3 0 [1, 11] (by decide))
  have Z150 := (m.upC 3 0 [1, 19] (by decide))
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
  have Z175 := (m.sepC 4 (by decide))
  have Z176 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z180 := (m.upC 4 0 [5, 0, 12] (by decide))
  have Z181 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z182 := (m.upC 4 0 [5, 0, 36] (by decide))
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
  have Z254 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z263 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z269 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z277 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z281 := (m.sepC 6 (by decide))
  have Z302 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z315 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z321 := (m.upC 6 1 [4, 14, 22] (by decide))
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
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z367 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z372 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z373 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z379 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z384 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z395 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z401 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z404 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z421 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z422 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z427 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z428 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z464 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z466 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z467 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z478 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z526 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z531 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z532 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z543 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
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
  have Z618 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z619 := (m.upC 12 0 [4, 28, 44] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z626 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z627 := (m.upC 12 1 [13, 14, 4] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z634 := (m.upC 12 1 [13, 4, 44] (by decide))
  have Z638 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z640 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z684 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z685 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z686 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z687 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z688 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z695 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z696 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z697 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z698 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z700 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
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
  have Z757 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z781 := (m.lowC 15 0 [14, 13, 11, 31, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z784 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z819 := (m.upC 16 0 [17, 24, 0] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z851 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z905 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z928 := (m.upC 18 0 [16, 22, 26] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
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
  have Z1006 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1015 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1041 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1043 := (m.upC 20 0 [28, 4, 52] (by decide))
  have Z1062 := (m.upC 20 1 [22, 16, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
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
  have Z1162 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1163 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1172 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1178 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1208 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1291 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1300 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1320 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1334 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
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
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1387 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1396 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1409 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1410 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1417 := (m.lowC 27 0 [26, 25, 31, 11, 59] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1419 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
  have Z1420 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1448 := (m.upC 28 0 [29, 30, 24] (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1450 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1453 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1458 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1459 := (m.upC 28 0 [30, 24, 12] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1526 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1587 := (m.upC 30 1 [31, 22, 14] (by decide))
  have Z1596 := (m.upC 30 1 [26, 22, 14] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1668 := (m.upC 32 0 [33, 40, 0] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1694 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1700 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1720 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1738 := (m.lowC 33 0 [35, 37, 41, 49, 1] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1805 := (m.upC 34 1 [32, 42, 50] (by decide))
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
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1891 := (m.upC 36 0 [44, 52, 4] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1907 := (m.upC 36 1 [37, 52, 4] (by decide))
  have Z1914 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1917 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1935 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1939 := (m.upC 37 0 [39, 45, 5] (by decide))
  have Z1942 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1947 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1981 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1982 := (m.upC 38 0 [39, 34, 46] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1986 := (m.upC 38 0 [39, 46, 6] (by decide))
  have Z1995 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2031 := (m.upC 39 0 [38, 37, 35] (by decide))
  have Z2033 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2036 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2040 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2046 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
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
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2097 := (m.upC 40 0 [42, 32, 56] (by decide))
  have Z2100 := (m.upC 40 0 [44, 32, 56] (by decide))
  have Z2102 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2123 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2137 := (m.upC 41 0 [40, 43, 45] (by decide))
  have Z2138 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2140 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2147 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2149 := (m.upC 41 0 [43, 45, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2154 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2200 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2202 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2208 := (m.upC 42 0 [46, 58, 10] (by decide))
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
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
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
  have Z2295 := (m.sepC 44 (by decide))
  have Z2296 := (m.upC 44 0 [45, 46, 40] (by decide))
  have Z2299 := (m.upC 44 0 [45, 46, 12] (by decide))
  have Z2302 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2304 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2323 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2353 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2354 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2356 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2365 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2370 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2376 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2377 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2378 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2382 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2383 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2384 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2388 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2389 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2390 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2394 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2395 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2412 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2415 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2418 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2431 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2434 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2440 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2448 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2481 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2482 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2491 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2502 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2524 := (m.upC 48 0 [52, 56, 32] (by decide))
  have Z2525 := (m.upC 48 0 [52, 56, 16] (by decide))
  have Z2538 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2544 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2550 := (m.upC 48 1 [52, 56, 32] (by decide))
  have Z2551 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2583 := (m.lowC 49 0 [48, 51, 53, 33, 17] (by decide))
  have Z2584 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2600 := (m.upC 49 1 [51, 57, 33] (by decide))
  have Z2601 := (m.upC 49 1 [51, 57, 17] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2606 := (m.upC 49 1 [57, 33, 17] (by decide))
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
  have Z2647 := (m.upC 50 1 [51, 58, 34] (by decide))
  have Z2648 := (m.upC 50 1 [51, 58, 18] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2659 := (m.upC 50 1 [58, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2662 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2667 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2668 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2671 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2677 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2679 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2680 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2683 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2684 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2688 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2689 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2690 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2692 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2695 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2696 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2697 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2698 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2699 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2703 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2704 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2705 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2707 := (m.upC 51 1 [49, 59, 19] (by decide))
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
  have Z2722 := (m.upC 52 0 [53, 48] (by decide))
  have Z2724 := (m.upC 52 0 [53, 36] (by decide))
  have Z2725 := (m.upC 52 0 [53, 20] (by decide))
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
  have Z2784 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2785 := (m.upC 53 1 [52, 49, 37] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2820 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2833 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2836 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2845 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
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
  have Z3003 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3010 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3013 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3014 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3027 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3072 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3086 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3092 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3116 := (m.upC 60 0 [62, 56, 52] (by decide))
  have Z3136 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3148 := (m.upC 60 1 [56, 52, 44] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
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
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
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
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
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
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3473 := (m.bitC 15 4 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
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
  have Z3599 := (m.bitC 29 1 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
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
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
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
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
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
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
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
  have Z3910 := (m.poolC true [25] [1, 2] 0 1 (by decide))
  have Z3914 := (m.poolC true [26] [1, 2] 0 1 (by decide))
  have Z3934 := (m.poolC true [41] [1, 2] 0 1 (by decide))
  have Z3958 := (m.poolC true [55] [1, 2] 0 1 (by decide))
  have Z3966 := (m.poolC true [61] [1, 2] 0 1 (by decide))
  have Z4122 := (m.poolC true [21, 22] [1] 1 0 (by decide))
  have Z4124 := (m.poolC true [21, 22] [2] 0 1 (by decide))
  have Z4125 := (m.poolC true [21, 25] [1] 0 0 (by decide))
  have Z4126 := (m.poolC true [21, 25] [1] 1 0 (by decide))
  have Z4130 := (m.poolC true [21, 26] [1] 1 0 (by decide))
  have Z4132 := (m.poolC true [21, 26] [2] 0 1 (by decide))
  have Z4142 := (m.poolC true [21, 37] [1] 1 0 (by decide))
  have Z4144 := (m.poolC true [21, 37] [2] 0 1 (by decide))
  have Z4149 := (m.poolC true [21, 41] [1] 0 0 (by decide))
  have Z4150 := (m.poolC true [21, 41] [1] 1 0 (by decide))
  have Z4151 := (m.poolC true [21, 41] [2] 0 0 (by decide))
  have Z4152 := (m.poolC true [21, 41] [2] 0 1 (by decide))
  have Z4153 := (m.poolC true [21, 42] [1] 0 0 (by decide))
  have Z4154 := (m.poolC true [21, 42] [1] 1 0 (by decide))
  have Z4156 := (m.poolC true [21, 42] [2] 0 1 (by decide))
  have Z4158 := (m.poolC true [21, 44] [1] 1 0 (by decide))
  have Z4160 := (m.poolC true [21, 44] [2] 0 1 (by decide))
  have Z4161 := (m.poolC true [21, 47] [1] 0 0 (by decide))
  have Z4162 := (m.poolC true [21, 47] [1] 1 0 (by decide))
  have Z4164 := (m.poolC true [21, 47] [2] 0 1 (by decide))
  have Z4165 := (m.poolC true [21, 49] [1] 0 0 (by decide))
  have Z4166 := (m.poolC true [21, 49] [1] 1 0 (by decide))
  have Z4167 := (m.poolC true [21, 49] [2] 0 0 (by decide))
  have Z4168 := (m.poolC true [21, 49] [2] 0 1 (by decide))
  have Z4169 := (m.poolC true [21, 50] [1] 0 0 (by decide))
  have Z4170 := (m.poolC true [21, 50] [1] 1 0 (by decide))
  have Z4172 := (m.poolC true [21, 50] [2] 0 1 (by decide))
  have Z4173 := (m.poolC true [21, 55] [1] 0 0 (by decide))
  have Z4174 := (m.poolC true [21, 55] [1] 1 0 (by decide))
  have Z4176 := (m.poolC true [21, 55] [2] 0 1 (by decide))
  have Z4177 := (m.poolC true [21, 59] [1] 0 0 (by decide))
  have Z4178 := (m.poolC true [21, 59] [1] 1 0 (by decide))
  have Z4181 := (m.poolC true [21, 61] [1] 0 0 (by decide))
  have Z4182 := (m.poolC true [21, 61] [1] 1 0 (by decide))
  have Z4183 := (m.poolC true [21, 61] [2] 0 0 (by decide))
  have Z4184 := (m.poolC true [21, 61] [2] 0 1 (by decide))
  have Z4190 := (m.poolC true [22, 25] [1] 1 0 (by decide))
  have Z4194 := (m.poolC true [22, 26] [1] 1 0 (by decide))
  have Z4196 := (m.poolC true [22, 26] [2] 0 1 (by decide))
  have Z4206 := (m.poolC true [22, 37] [1] 1 0 (by decide))
  have Z4208 := (m.poolC true [22, 37] [2] 0 1 (by decide))
  have Z4213 := (m.poolC true [22, 41] [1] 0 0 (by decide))
  have Z4216 := (m.poolC true [22, 41] [2] 0 1 (by decide))
  have Z4217 := (m.poolC true [22, 42] [1] 0 0 (by decide))
  have Z4218 := (m.poolC true [22, 42] [1] 1 0 (by decide))
  have Z4220 := (m.poolC true [22, 42] [2] 0 1 (by decide))
  have Z4221 := (m.poolC true [22, 44] [1] 0 0 (by decide))
  have Z4222 := (m.poolC true [22, 44] [1] 1 0 (by decide))
  have Z4224 := (m.poolC true [22, 44] [2] 0 1 (by decide))
  have Z4228 := (m.poolC true [22, 47] [2] 0 1 (by decide))
  have Z4230 := (m.poolC true [22, 49] [1] 1 0 (by decide))
  have Z4232 := (m.poolC true [22, 49] [2] 0 1 (by decide))
  have Z4236 := (m.poolC true [22, 50] [2] 0 1 (by decide))
  have Z4237 := (m.poolC true [22, 55] [1] 0 0 (by decide))
  have Z4238 := (m.poolC true [22, 55] [1] 1 0 (by decide))
  have Z4240 := (m.poolC true [22, 55] [2] 0 1 (by decide))
  have Z4242 := (m.poolC true [22, 59] [1] 1 0 (by decide))
  have Z4245 := (m.poolC true [22, 61] [1] 0 0 (by decide))
  have Z4248 := (m.poolC true [22, 61] [2] 0 1 (by decide))
  have Z4266 := (m.poolC true [25, 37] [1] 1 0 (by decide))
  have Z4275 := (m.poolC true [25, 41] [2] 0 0 (by decide))
  have Z4280 := (m.poolC true [25, 42] [2] 0 1 (by decide))
  have Z4288 := (m.poolC true [25, 47] [2] 0 1 (by decide))
  have Z4289 := (m.poolC true [25, 49] [1] 0 0 (by decide))
  have Z4290 := (m.poolC true [25, 49] [1] 1 0 (by decide))
  have Z4291 := (m.poolC true [25, 49] [2] 0 0 (by decide))
  have Z4296 := (m.poolC true [25, 50] [2] 0 1 (by decide))
  have Z4298 := (m.poolC true [25, 55] [1] 1 0 (by decide))
  have Z4302 := (m.poolC true [25, 59] [1] 1 0 (by decide))
  have Z4303 := (m.poolC true [25, 59] [2] 0 0 (by decide))
  have Z4305 := (m.poolC true [25, 61] [1] 0 0 (by decide))
  have Z4322 := (m.poolC true [26, 37] [1] 1 0 (by decide))
  have Z4324 := (m.poolC true [26, 37] [2] 0 1 (by decide))
  have Z4329 := (m.poolC true [26, 41] [1] 0 0 (by decide))
  have Z4331 := (m.poolC true [26, 41] [2] 0 0 (by decide))
  have Z4332 := (m.poolC true [26, 41] [2] 0 1 (by decide))
  have Z4333 := (m.poolC true [26, 42] [1] 0 0 (by decide))
  have Z4336 := (m.poolC true [26, 42] [2] 0 1 (by decide))
  have Z4337 := (m.poolC true [26, 44] [1] 0 0 (by decide))
  have Z4338 := (m.poolC true [26, 44] [1] 1 0 (by decide))
  have Z4339 := (m.poolC true [26, 44] [2] 0 0 (by decide))
  have Z4340 := (m.poolC true [26, 44] [2] 0 1 (by decide))
  have Z4344 := (m.poolC true [26, 47] [2] 0 1 (by decide))
  have Z4345 := (m.poolC true [26, 49] [1] 0 0 (by decide))
  have Z4352 := (m.poolC true [26, 50] [2] 0 1 (by decide))
  have Z4353 := (m.poolC true [26, 55] [1] 0 0 (by decide))
  have Z4358 := (m.poolC true [26, 59] [1] 1 0 (by decide))
  have Z4361 := (m.poolC true [26, 61] [1] 0 0 (by decide))
  have Z4362 := (m.poolC true [26, 61] [1] 1 0 (by decide))
  have Z4364 := (m.poolC true [26, 61] [2] 0 1 (by decide))
  have Z4473 := (m.poolC true [37, 41] [1] 0 0 (by decide))
  have Z4476 := (m.poolC true [37, 41] [2] 0 1 (by decide))
  have Z4480 := (m.poolC true [37, 42] [2] 0 1 (by decide))
  have Z4481 := (m.poolC true [37, 44] [1] 0 0 (by decide))
  have Z4482 := (m.poolC true [37, 44] [1] 1 0 (by decide))
  have Z4484 := (m.poolC true [37, 44] [2] 0 1 (by decide))
  have Z4485 := (m.poolC true [37, 47] [1] 0 0 (by decide))
  have Z4487 := (m.poolC true [37, 47] [2] 0 0 (by decide))
  have Z4489 := (m.poolC true [37, 49] [1] 0 0 (by decide))
  have Z4491 := (m.poolC true [37, 49] [2] 0 0 (by decide))
  have Z4496 := (m.poolC true [37, 50] [2] 0 1 (by decide))
  have Z4497 := (m.poolC true [37, 55] [1] 0 0 (by decide))
  have Z4498 := (m.poolC true [37, 55] [1] 1 0 (by decide))
  have Z4502 := (m.poolC true [37, 59] [1] 1 0 (by decide))
  have Z4504 := (m.poolC true [37, 59] [2] 0 1 (by decide))
  have Z4505 := (m.poolC true [37, 61] [1] 0 0 (by decide))
  have Z4507 := (m.poolC true [37, 61] [2] 0 0 (by decide))
  have Z4508 := (m.poolC true [37, 61] [2] 0 1 (by decide))
  have Z4553 := (m.poolC true [41, 42] [1] 0 0 (by decide))
  have Z4556 := (m.poolC true [41, 42] [2] 0 1 (by decide))
  have Z4557 := (m.poolC true [41, 44] [1] 0 0 (by decide))
  have Z4562 := (m.poolC true [41, 47] [1] 1 0 (by decide))
  have Z4563 := (m.poolC true [41, 47] [2] 0 0 (by decide))
  have Z4564 := (m.poolC true [41, 47] [2] 0 1 (by decide))
  have Z4565 := (m.poolC true [41, 49] [1] 0 0 (by decide))
  have Z4566 := (m.poolC true [41, 49] [1] 1 0 (by decide))
  have Z4567 := (m.poolC true [41, 49] [2] 0 0 (by decide))
  have Z4568 := (m.poolC true [41, 49] [2] 0 1 (by decide))
  have Z4570 := (m.poolC true [41, 50] [1] 1 0 (by decide))
  have Z4572 := (m.poolC true [41, 50] [2] 0 1 (by decide))
  have Z4573 := (m.poolC true [41, 55] [1] 0 0 (by decide))
  have Z4574 := (m.poolC true [41, 55] [1] 1 0 (by decide))
  have Z4577 := (m.poolC true [41, 59] [1] 0 0 (by decide))
  have Z4579 := (m.poolC true [41, 59] [2] 0 0 (by decide))
  have Z4580 := (m.poolC true [41, 59] [2] 0 1 (by decide))
  have Z4581 := (m.poolC true [41, 61] [1] 0 0 (by decide))
  have Z4582 := (m.poolC true [41, 61] [1] 1 0 (by decide))
  have Z4583 := (m.poolC true [41, 61] [2] 0 0 (by decide))
  have Z4584 := (m.poolC true [41, 61] [2] 0 1 (by decide))
  have Z4589 := (m.poolC true [42, 44] [1] 0 0 (by decide))
  have Z4592 := (m.poolC true [42, 44] [2] 0 1 (by decide))
  have Z4595 := (m.poolC true [42, 47] [2] 0 0 (by decide))
  have Z4596 := (m.poolC true [42, 47] [2] 0 1 (by decide))
  have Z4597 := (m.poolC true [42, 49] [1] 0 0 (by decide))
  have Z4598 := (m.poolC true [42, 49] [1] 1 0 (by decide))
  have Z4599 := (m.poolC true [42, 49] [2] 0 0 (by decide))
  have Z4600 := (m.poolC true [42, 49] [2] 0 1 (by decide))
  have Z4604 := (m.poolC true [42, 50] [2] 0 1 (by decide))
  have Z4608 := (m.poolC true [42, 55] [2] 0 1 (by decide))
  have Z4612 := (m.poolC true [42, 59] [2] 0 1 (by decide))
  have Z4613 := (m.poolC true [42, 61] [1] 0 0 (by decide))
  have Z4614 := (m.poolC true [42, 61] [1] 1 0 (by decide))
  have Z4616 := (m.poolC true [42, 61] [2] 0 1 (by decide))
  have Z4624 := (m.poolC true [44, 47] [2] 0 1 (by decide))
  have Z4625 := (m.poolC true [44, 49] [1] 0 0 (by decide))
  have Z4626 := (m.poolC true [44, 49] [1] 1 0 (by decide))
  have Z4628 := (m.poolC true [44, 49] [2] 0 1 (by decide))
  have Z4630 := (m.poolC true [44, 50] [1] 1 0 (by decide))
  have Z4632 := (m.poolC true [44, 50] [2] 0 1 (by decide))
  have Z4634 := (m.poolC true [44, 55] [1] 1 0 (by decide))
  have Z4638 := (m.poolC true [44, 59] [1] 1 0 (by decide))
  have Z4640 := (m.poolC true [44, 59] [2] 0 1 (by decide))
  have Z4641 := (m.poolC true [44, 61] [1] 0 0 (by decide))
  have Z4642 := (m.poolC true [44, 61] [1] 1 0 (by decide))
  have Z4644 := (m.poolC true [44, 61] [2] 0 1 (by decide))
  have Z4650 := (m.poolC true [47, 49] [1] 1 0 (by decide))
  have Z4652 := (m.poolC true [47, 49] [2] 0 1 (by decide))
  have Z4656 := (m.poolC true [47, 50] [2] 0 1 (by decide))
  have Z4665 := (m.poolC true [47, 61] [1] 0 0 (by decide))
  have Z4666 := (m.poolC true [47, 61] [1] 1 0 (by decide))
  have Z4667 := (m.poolC true [47, 61] [2] 0 0 (by decide))
  have Z4668 := (m.poolC true [47, 61] [2] 0 1 (by decide))
  have Z4674 := (m.poolC true [49, 50] [1] 1 0 (by decide))
  have Z4676 := (m.poolC true [49, 50] [2] 0 1 (by decide))
  have Z4678 := (m.poolC true [49, 55] [1] 1 0 (by decide))
  have Z4680 := (m.poolC true [49, 55] [2] 0 1 (by decide))
  have Z4682 := (m.poolC true [49, 59] [1] 1 0 (by decide))
  have Z4683 := (m.poolC true [49, 59] [2] 0 0 (by decide))
  have Z4684 := (m.poolC true [49, 59] [2] 0 1 (by decide))
  have Z4686 := (m.poolC true [49, 61] [1] 1 0 (by decide))
  have Z4688 := (m.poolC true [49, 61] [2] 0 1 (by decide))
  have Z4696 := (m.poolC true [50, 55] [2] 0 1 (by decide))
  have Z4698 := (m.poolC true [50, 59] [1] 1 0 (by decide))
  have Z4700 := (m.poolC true [50, 59] [2] 0 1 (by decide))
  have Z4704 := (m.poolC true [50, 61] [2] 0 1 (by decide))
  have Z4713 := (m.poolC true [55, 61] [1] 0 0 (by decide))
  have Z4716 := (m.poolC true [55, 61] [2] 0 1 (by decide))
  have Z4721 := (m.poolC true [59, 61] [1] 0 0 (by decide))
  have Z4722 := (m.poolC true [59, 61] [1] 1 0 (by decide))
  have Z4724 := (m.poolC true [59, 61] [2] 0 1 (by decide))
  have Z5057 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [21, 22, 42] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [21, 22, 44] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [21, 22, 49] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [21, 22, 59] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [21, 41, 50] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [21, 42, 49] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [21, 44, 49] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [21, 44, 50] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [21, 44, 61] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [21, 47, 50] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [21, 49, 50] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [21, 49, 61] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [21, 50, 61] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [22, 25, 37] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [22, 25, 41] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [22, 25, 44] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [22, 26, 44] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [22, 37, 41] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [22, 37, 44] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [22, 37, 55] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [22, 37, 59] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [22, 41, 42] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [22, 41, 44] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [22, 42, 44] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [22, 42, 61] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [22, 44, 47] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [22, 44, 50] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [22, 44, 59] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [22, 44, 61] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [22, 47, 49] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [22, 49, 50] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [22, 49, 55] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [22, 49, 61] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [25, 26, 50] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 61] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 61] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [25, 47, 50] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [25, 49, 50] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [25, 49, 55] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 61] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [25, 50, 55] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [26, 37, 44] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [26, 41, 44] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 61] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 61] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [26, 44, 50] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [26, 44, 55] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 61] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 61] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 61] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 55, 61] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [37, 41, 49] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [37, 41, 50] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [37, 42, 44] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [37, 42, 61] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [37, 44, 49] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [37, 44, 50] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [37, 44, 61] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [37, 47, 50] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [37, 49, 55] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [37, 49, 61] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [37, 50, 55] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [37, 50, 61] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [41, 42, 50] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 61] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [41, 44, 49] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [41, 44, 50] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 61] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [41, 49, 50] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [41, 49, 55] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 61] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [41, 50, 55] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 61] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 59, 61] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [42, 44, 50] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 61] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 61] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 61] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 59, 61] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 61] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [44, 49, 50] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 61] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [44, 50, 59] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 61] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 55, 61] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [44, 59, 61] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 61] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 61] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 61] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 55, 61] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 59, 61] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 55, 61] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 59, 61] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [5, 6] [48] 1 0 (by decide))
  have Z5958 := (m.poolC false [5, 9] [48] 1 0 (by decide))
  have Z5962 := (m.poolC false [5, 10] [48] 1 0 (by decide))
  have Z5966 := (m.poolC false [5, 12] [48] 1 0 (by decide))
  have Z5970 := (m.poolC false [5, 15] [48] 1 0 (by decide))
  have Z5974 := (m.poolC false [5, 17] [48] 1 0 (by decide))
  have Z5978 := (m.poolC false [5, 18] [48] 1 0 (by decide))
  have Z5986 := (m.poolC false [5, 27] [48] 1 0 (by decide))
  have Z5990 := (m.poolC false [5, 29] [48] 1 0 (by decide))
  have Z5994 := (m.poolC false [5, 30] [48] 1 0 (by decide))
  have Z6002 := (m.poolC false [5, 34] [48] 1 0 (by decide))
  have Z6006 := (m.poolC false [5, 39] [48] 1 0 (by decide))
  have Z6010 := (m.poolC false [5, 43] [48] 1 0 (by decide))
  have Z6018 := (m.poolC false [5, 46] [48] 1 0 (by decide))
  have Z6020 := (m.poolC false [5, 46] [60] 0 1 (by decide))
  have Z6022 := (m.poolC false [5, 51] [48] 1 0 (by decide))
  have Z6026 := (m.poolC false [5, 63] [48] 1 0 (by decide))
  have Z6028 := (m.poolC false [5, 63] [60] 0 1 (by decide))
  have Z6036 := (m.poolC false [6, 10] [60] 0 1 (by decide))
  have Z6042 := (m.poolC false [6, 15] [48] 1 0 (by decide))
  have Z6050 := (m.poolC false [6, 18] [48] 1 0 (by decide))
  have Z6052 := (m.poolC false [6, 18] [60] 0 1 (by decide))
  have Z6074 := (m.poolC false [6, 34] [48] 1 0 (by decide))
  have Z6076 := (m.poolC false [6, 34] [60] 0 1 (by decide))
  have Z6078 := (m.poolC false [6, 39] [48] 1 0 (by decide))
  have Z6082 := (m.poolC false [6, 43] [48] 1 0 (by decide))
  have Z6090 := (m.poolC false [6, 46] [48] 1 0 (by decide))
  have Z6092 := (m.poolC false [6, 46] [60] 0 1 (by decide))
  have Z6094 := (m.poolC false [6, 51] [48] 1 0 (by decide))
  have Z6098 := (m.poolC false [6, 63] [48] 1 0 (by decide))
  have Z6100 := (m.poolC false [6, 63] [60] 0 1 (by decide))
  have Z6110 := (m.poolC false [9, 15] [48] 1 0 (by decide))
  have Z6114 := (m.poolC false [9, 17] [48] 1 0 (by decide))
  have Z6118 := (m.poolC false [9, 18] [48] 1 0 (by decide))
  have Z6126 := (m.poolC false [9, 27] [48] 1 0 (by decide))
  have Z6130 := (m.poolC false [9, 29] [48] 1 0 (by decide))
  have Z6133 := (m.poolC false [9, 30] [48] 0 0 (by decide))
  have Z6140 := (m.poolC false [9, 33] [60] 0 1 (by decide))
  have Z6142 := (m.poolC false [9, 34] [48] 1 0 (by decide))
  have Z6146 := (m.poolC false [9, 39] [48] 1 0 (by decide))
  have Z6150 := (m.poolC false [9, 43] [48] 1 0 (by decide))
  have Z6154 := (m.poolC false [9, 45] [48] 1 0 (by decide))
  have Z6158 := (m.poolC false [9, 46] [48] 1 0 (by decide))
  have Z6160 := (m.poolC false [9, 46] [60] 0 1 (by decide))
  have Z6166 := (m.poolC false [9, 63] [48] 1 0 (by decide))
  have Z6168 := (m.poolC false [9, 63] [60] 0 1 (by decide))
  have Z6170 := (m.poolC false [10, 12] [48] 1 0 (by decide))
  have Z6174 := (m.poolC false [10, 15] [48] 1 0 (by decide))
  have Z6178 := (m.poolC false [10, 17] [48] 1 0 (by decide))
  have Z6182 := (m.poolC false [10, 18] [48] 1 0 (by decide))
  have Z6190 := (m.poolC false [10, 27] [48] 1 0 (by decide))
  have Z6206 := (m.poolC false [10, 34] [48] 1 0 (by decide))
  have Z6208 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6210 := (m.poolC false [10, 39] [48] 1 0 (by decide))
  have Z6214 := (m.poolC false [10, 43] [48] 1 0 (by decide))
  have Z6218 := (m.poolC false [10, 45] [48] 1 0 (by decide))
  have Z6222 := (m.poolC false [10, 46] [48] 1 0 (by decide))
  have Z6224 := (m.poolC false [10, 46] [60] 0 1 (by decide))
  have Z6226 := (m.poolC false [10, 51] [48] 1 0 (by decide))
  have Z6232 := (m.poolC false [10, 63] [60] 0 1 (by decide))
  have Z6234 := (m.poolC false [12, 15] [48] 1 0 (by decide))
  have Z6242 := (m.poolC false [12, 18] [48] 1 0 (by decide))
  have Z6254 := (m.poolC false [12, 29] [48] 1 0 (by decide))
  have Z6266 := (m.poolC false [12, 34] [48] 1 0 (by decide))
  have Z6270 := (m.poolC false [12, 39] [48] 1 0 (by decide))
  have Z6274 := (m.poolC false [12, 43] [48] 1 0 (by decide))
  have Z6289 := (m.poolC false [12, 63] [48] 0 0 (by decide))
  have Z6290 := (m.poolC false [12, 63] [48] 1 0 (by decide))
  have Z6292 := (m.poolC false [12, 63] [60] 0 1 (by decide))
  have Z6294 := (m.poolC false [15, 17] [48] 1 0 (by decide))
  have Z6298 := (m.poolC false [15, 18] [48] 1 0 (by decide))
  have Z6302 := (m.poolC false [15, 23] [48] 1 0 (by decide))
  have Z6306 := (m.poolC false [15, 27] [48] 1 0 (by decide))
  have Z6310 := (m.poolC false [15, 29] [48] 1 0 (by decide))
  have Z6313 := (m.poolC false [15, 30] [48] 0 0 (by decide))
  have Z6318 := (m.poolC false [15, 33] [48] 1 0 (by decide))
  have Z6322 := (m.poolC false [15, 34] [48] 1 0 (by decide))
  have Z6326 := (m.poolC false [15, 39] [48] 1 0 (by decide))
  have Z6330 := (m.poolC false [15, 43] [48] 1 0 (by decide))
  have Z6334 := (m.poolC false [15, 45] [48] 1 0 (by decide))
  have Z6338 := (m.poolC false [15, 46] [48] 1 0 (by decide))
  have Z6340 := (m.poolC false [15, 46] [60] 0 1 (by decide))
  have Z6342 := (m.poolC false [15, 51] [48] 1 0 (by decide))
  have Z6345 := (m.poolC false [15, 63] [48] 0 0 (by decide))
  have Z6346 := (m.poolC false [15, 63] [48] 1 0 (by decide))
  have Z6348 := (m.poolC false [15, 63] [60] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [48] 1 0 (by decide))
  have Z6354 := (m.poolC false [17, 23] [48] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 27] [48] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 29] [48] 1 0 (by decide))
  have Z6370 := (m.poolC false [17, 33] [48] 1 0 (by decide))
  have Z6372 := (m.poolC false [17, 33] [60] 0 1 (by decide))
  have Z6374 := (m.poolC false [17, 34] [48] 1 0 (by decide))
  have Z6378 := (m.poolC false [17, 39] [48] 1 0 (by decide))
  have Z6382 := (m.poolC false [17, 43] [48] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 45] [48] 1 0 (by decide))
  have Z6390 := (m.poolC false [17, 46] [48] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 51] [48] 1 0 (by decide))
  have Z6398 := (m.poolC false [17, 63] [48] 1 0 (by decide))
  have Z6402 := (m.poolC false [18, 23] [48] 1 0 (by decide))
  have Z6406 := (m.poolC false [18, 27] [48] 1 0 (by decide))
  have Z6410 := (m.poolC false [18, 29] [48] 1 0 (by decide))
  have Z6414 := (m.poolC false [18, 30] [48] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 34] [48] 1 0 (by decide))
  have Z6424 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6426 := (m.poolC false [18, 39] [48] 1 0 (by decide))
  have Z6430 := (m.poolC false [18, 43] [48] 1 0 (by decide))
  have Z6434 := (m.poolC false [18, 45] [48] 1 0 (by decide))
  have Z6438 := (m.poolC false [18, 46] [48] 1 0 (by decide))
  have Z6440 := (m.poolC false [18, 46] [60] 0 1 (by decide))
  have Z6442 := (m.poolC false [18, 51] [48] 1 0 (by decide))
  have Z6446 := (m.poolC false [18, 63] [48] 1 0 (by decide))
  have Z6448 := (m.poolC false [18, 63] [60] 0 1 (by decide))
  have Z6450 := (m.poolC false [23, 27] [48] 1 0 (by decide))
  have Z6468 := (m.poolC false [23, 34] [60] 0 1 (by decide))
  have Z6482 := (m.poolC false [23, 46] [48] 1 0 (by decide))
  have Z6484 := (m.poolC false [23, 46] [60] 0 1 (by decide))
  have Z6486 := (m.poolC false [23, 51] [48] 1 0 (by decide))
  have Z6489 := (m.poolC false [23, 63] [48] 0 0 (by decide))
  have Z6490 := (m.poolC false [23, 63] [48] 1 0 (by decide))
  have Z6492 := (m.poolC false [23, 63] [60] 0 1 (by decide))
  have Z6494 := (m.poolC false [27, 29] [48] 1 0 (by decide))
  have Z6498 := (m.poolC false [27, 30] [48] 1 0 (by decide))
  have Z6502 := (m.poolC false [27, 33] [48] 1 0 (by decide))
  have Z6506 := (m.poolC false [27, 34] [48] 1 0 (by decide))
  have Z6508 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6510 := (m.poolC false [27, 39] [48] 1 0 (by decide))
  have Z6514 := (m.poolC false [27, 43] [48] 1 0 (by decide))
  have Z6518 := (m.poolC false [27, 45] [48] 1 0 (by decide))
  have Z6522 := (m.poolC false [27, 46] [48] 1 0 (by decide))
  have Z6524 := (m.poolC false [27, 46] [60] 0 1 (by decide))
  have Z6526 := (m.poolC false [27, 51] [48] 1 0 (by decide))
  have Z6529 := (m.poolC false [27, 63] [48] 0 0 (by decide))
  have Z6530 := (m.poolC false [27, 63] [48] 1 0 (by decide))
  have Z6532 := (m.poolC false [27, 63] [60] 0 1 (by decide))
  have Z6538 := (m.poolC false [29, 33] [48] 1 0 (by decide))
  have Z6542 := (m.poolC false [29, 34] [48] 1 0 (by decide))
  have Z6546 := (m.poolC false [29, 39] [48] 1 0 (by decide))
  have Z6550 := (m.poolC false [29, 43] [48] 1 0 (by decide))
  have Z6558 := (m.poolC false [29, 46] [48] 1 0 (by decide))
  have Z6562 := (m.poolC false [29, 51] [48] 1 0 (by decide))
  have Z6565 := (m.poolC false [29, 63] [48] 0 0 (by decide))
  have Z6568 := (m.poolC false [29, 63] [60] 0 1 (by decide))
  have Z6577 := (m.poolC false [30, 39] [48] 0 0 (by decide))
  have Z6578 := (m.poolC false [30, 39] [48] 1 0 (by decide))
  have Z6581 := (m.poolC false [30, 43] [48] 0 0 (by decide))
  have Z6585 := (m.poolC false [30, 45] [48] 0 0 (by decide))
  have Z6588 := (m.poolC false [30, 45] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [30, 46] [60] 0 1 (by decide))
  have Z6597 := (m.poolC false [30, 63] [48] 0 0 (by decide))
  have Z6598 := (m.poolC false [30, 63] [48] 1 0 (by decide))
  have Z6600 := (m.poolC false [30, 63] [60] 0 1 (by decide))
  have Z6606 := (m.poolC false [33, 39] [48] 1 0 (by decide))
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
  have Z6666 := (m.poolC false [39, 51] [48] 1 0 (by decide))
  have Z6670 := (m.poolC false [39, 63] [48] 1 0 (by decide))
  have Z6672 := (m.poolC false [39, 63] [60] 0 1 (by decide))
  have Z6673 := (m.poolC false [43, 45] [48] 0 0 (by decide))
  have Z6674 := (m.poolC false [43, 45] [48] 1 0 (by decide))
  have Z6678 := (m.poolC false [43, 46] [48] 1 0 (by decide))
  have Z6682 := (m.poolC false [43, 51] [48] 1 0 (by decide))
  have Z6685 := (m.poolC false [43, 63] [48] 0 0 (by decide))
  have Z6686 := (m.poolC false [43, 63] [48] 1 0 (by decide))
  have Z6694 := (m.poolC false [45, 51] [48] 1 0 (by decide))
  have Z6697 := (m.poolC false [45, 63] [48] 0 0 (by decide))
  have Z6698 := (m.poolC false [45, 63] [48] 1 0 (by decide))
  have Z6700 := (m.poolC false [45, 63] [60] 0 1 (by decide))
  have Z6705 := (m.poolC false [46, 63] [48] 0 0 (by decide))
  have Z6706 := (m.poolC false [46, 63] [48] 1 0 (by decide))
  have Z6708 := (m.poolC false [46, 63] [60] 0 1 (by decide))
  have Z6710 := (m.poolC false [51, 63] [48] 1 0 (by decide))
  have Z6716 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [5, 6, 63] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [5, 9, 63] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [5, 10, 63] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [5, 12, 63] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [5, 15, 45] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [5, 17, 46] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [5, 18, 63] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [5, 27, 45] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [5, 27, 46] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [5, 27, 63] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [5, 29, 63] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [5, 30, 39] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [5, 30, 46] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [5, 33, 46] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [5, 34, 45] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [5, 34, 63] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [5, 39, 46] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [5, 43, 45] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [5, 43, 63] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [5, 45, 46] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [5, 45, 63] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [5, 46, 63] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [6, 9, 15] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [6, 9, 27] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [6, 9, 39] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [6, 9, 46] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [6, 9, 63] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [6, 10, 15] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [6, 10, 18] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [6, 10, 34] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [6, 10, 45] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [6, 10, 63] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [6, 12, 45] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [6, 12, 63] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [6, 15, 17] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [6, 15, 27] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [6, 15, 45] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [6, 15, 46] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [6, 17, 46] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [6, 18, 34] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [6, 18, 63] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [6, 23, 45] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [6, 27, 46] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [6, 27, 63] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [6, 29, 63] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [6, 33, 34] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [6, 33, 63] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [6, 34, 45] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [6, 34, 63] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [6, 39, 45] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [6, 43, 63] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [6, 45, 46] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [6, 45, 63] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [6, 46, 63] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [6, 51, 63] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 10, 63] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 12, 39] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 12, 63] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 45] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 15, 46] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 17, 45] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [9, 17, 63] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [9, 18, 39] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [9, 18, 63] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 23, 45] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 27, 45] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 27, 63] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 29, 46] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 29, 63] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [9, 30, 33] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [9, 30, 43] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 30, 45] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [9, 30, 46] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [9, 30, 51] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 30, 63] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [9, 33, 46] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [9, 33, 63] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 34, 45] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [9, 34, 63] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 39, 45] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [9, 39, 46] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 45, 46] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 45, 63] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 46, 63] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 51, 63] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [10, 12, 39] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [10, 12, 45] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [10, 12, 63] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [10, 15, 30] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 45] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [10, 15, 46] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [10, 15, 63] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [10, 17, 63] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [10, 18, 45] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [10, 18, 63] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [10, 23, 63] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 27, 45] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [10, 27, 63] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 29, 63] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 45] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [10, 33, 63] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 45] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [10, 34, 63] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [10, 39, 63] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [10, 43, 63] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 45, 46] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [10, 45, 63] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [10, 46, 63] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [10, 51, 63] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 23] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [12, 15, 63] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [12, 17, 34] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [12, 17, 63] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [12, 18, 45] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [12, 18, 63] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [12, 23, 45] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [12, 23, 63] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [12, 27, 45] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [12, 27, 63] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [12, 29, 63] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [12, 30, 43] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [12, 30, 63] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [12, 34, 45] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [12, 34, 63] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [12, 39, 63] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [12, 43, 45] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [12, 43, 63] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [12, 45, 46] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [12, 45, 63] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [12, 51, 63] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [15, 17, 30] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [15, 17, 34] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 45] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [15, 17, 46] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [15, 18, 30] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 18, 34] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 18, 45] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [15, 18, 46] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [15, 18, 63] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [15, 23, 45] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [15, 23, 46] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [15, 23, 63] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 27, 45] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 27, 63] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 29, 46] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 29, 63] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 30, 43] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [15, 30, 63] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 33, 45] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [15, 33, 63] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [15, 34, 63] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 39, 45] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 43, 45] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 43, 63] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 45, 46] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 45, 63] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [15, 46, 63] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 51, 63] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 23, 45] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 27, 45] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 29, 63] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 30, 45] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 30, 51] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 30, 63] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 33, 63] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 34, 45] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 34, 63] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [17, 39, 45] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [17, 39, 46] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [17, 45, 46] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 45, 51] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 45, 63] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [17, 46, 63] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 27, 45] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 29, 46] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 29, 63] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 30, 45] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [18, 30, 46] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [18, 33, 63] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 34, 45] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 34, 63] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 39, 63] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [18, 43, 63] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 45, 46] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 45, 63] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 46, 63] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [18, 51, 63] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [23, 27, 45] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [23, 27, 46] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 29, 63] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 30, 63] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [23, 34, 45] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 34, 63] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 39, 45] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 43, 63] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [23, 45, 46] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 45, 63] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 46, 63] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [27, 29, 46] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [27, 29, 63] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [27, 30, 45] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [27, 30, 46] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [27, 30, 63] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [27, 33, 45] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [27, 33, 63] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [27, 34, 45] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [27, 34, 63] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [27, 39, 45] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [27, 39, 46] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [27, 43, 45] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [27, 43, 63] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [27, 45, 46] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [27, 45, 51] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [27, 45, 63] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [27, 46, 51] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [27, 46, 63] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [27, 51, 63] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [29, 30, 63] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [29, 33, 46] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [29, 33, 63] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [29, 34, 46] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [29, 34, 63] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [29, 39, 46] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [29, 39, 63] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [29, 43, 63] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [29, 45, 46] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [29, 45, 63] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [29, 46, 63] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [29, 51, 63] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [30, 33, 43] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [30, 33, 45] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [30, 33, 46] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [30, 33, 63] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [30, 34, 63] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [30, 39, 63] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 43, 45] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [30, 43, 46] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [30, 43, 63] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [30, 45, 46] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [30, 45, 63] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [30, 46, 63] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [30, 51, 63] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 45] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [33, 34, 63] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 43, 45] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [33, 43, 63] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [33, 45, 46] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [33, 45, 63] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [33, 46, 63] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [34, 39, 45] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [34, 43, 63] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 45, 46] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [34, 45, 63] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [34, 46, 51] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [34, 46, 63] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [34, 51, 63] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [39, 43, 63] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [39, 45, 46] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [39, 45, 63] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [39, 46, 63] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [43, 45, 46] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [43, 45, 63] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [43, 46, 63] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [45, 46, 51] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [45, 46, 63] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [45, 51, 63] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [46, 51, 63] [] 0 0 (by decide))
  intro h15 h22 h29 h39 h48 h58 h63 h64 h78 h79 h86 h92 h96 h103 h106 h128
  have u15 := negOk (f:=f) (i:=15) (fun eq => h15 ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mp eq))
  have u22 := negOk (f:=f) (i:=22) (fun eq => h22 ((cell (p:=z) (x:=21) (s:=0) (by decide) (by decide)).mp eq))
  have u29 := posOk (f:=f) (i:=29) ((cell (p:=z) (x:=28) (s:=0) (by decide) (by decide)).mpr h29)
  have u39 := posOk (f:=f) (i:=39) ((cell (p:=z) (x:=38) (s:=0) (by decide) (by decide)).mpr h39)
  have u48 := negOk (f:=f) (i:=48) (fun eq => h48 ((cell (p:=z) (x:=47) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u79 := posOk (f:=f) (i:=79) ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mpr h79)
  have u86 := negOk (f:=f) (i:=86) (fun eq => h86 ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mp eq))
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u4 := Z141
  have u68 := Z142
  have u14 := (R u78 Z652 78)
  have u80 := (R u96 (R u79 (R u78 Z787 78) 79) 96)
  have u93 := (R u29 Z1447 29)
  have u32 := (R u96 Z1606 96)
  have u53 := Z2719
  have u117 := Z2720
  have u55 := (R u63 (R u53 (R u39 Z2820 39) 53) 63)
  have u57 := Z2912
  have u121 := Z2913
  have u61 := (R u63 (R u57 (R u53 Z3116 53) 57) 63)
  have u127 := (R u63 Z3211 63)
  have good : Claims4 f s29530 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z3914,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨Z970,Z5200,Z970,Z970⟩,⟨Z2046,(R Z6302 u80 80),Z2046,Z2046⟩,⟨(R (R Z2883 u55 55) u64 64),(R Z7199 u80 80),(R (R Z2883 u55 55) u64 64),(R (R Z2883 u55 55) u64 64)⟩⟩,⟨⟨(R u68 Z170 68),(R Z4275 u106 106),(R u68 Z170 68),(R u68 Z170 68)⟩,⟨(R u57 (R u29 Z1248 29) 57),Z5413,(R u57 (R u29 Z1248 29) 57),(R u57 (R u29 Z1248 29) 57)⟩,⟨Z2236,Z6538,Z2236,Z2236⟩,⟨(R (R Z3075 u58 58) u64 64),(R (R Z7441 u80 80) u92 92),(R (R Z3075 u58 58) u64 64),(R (R Z3075 u58 58) u64 64)⟩⟩,⟨⟨(R u65 Z428 65),(R Z4580 u106 106),(R u65 Z428 65),(R u65 Z428 65)⟩,⟨(R u29 Z1459 29),(R Z5759 u106 106),(R u29 Z1459 29),(R u29 Z1459 29)⟩,⟨Z2428,(R Z6789 u80 80),Z2428,Z2428⟩,⟨Z3471,(R (R Z7611 u64 64) u128 128),Z3471,Z3471⟩⟩,⟨⟨(R u79 Z742 79),(R (R Z5070 u22 22) u86 86),(R u79 Z742 79),(R u79 Z742 79)⟩,⟨Z1818,(R Z5986 u92 92),Z1818,Z1818⟩,⟨Z2689,Z7018,Z2689,Z2689⟩,⟨Z3727,(R (R Z7768 u64 64) u128 128),Z3727,Z3727⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),(R (R Z4153 u22 22) u86 86),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R u68 Z1015 68),(R Z5273 u106 106),(R u68 Z1015 68),(R u68 Z1015 68)⟩,⟨(R u57 Z2086 57),Z6354,(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨(R u57 Z2922 57),(R (R Z7282 u64 64) u128 128),(R u57 Z2922 57),(R u57 Z2922 57)⟩⟩,⟨⟨(R u65 Z213 65),Z4333,(R u65 Z213 65),(R u65 Z213 65)⟩,⟨(R Z1312 u58 58),(R Z5481 u48 48),(R Z1312 u58 58),(R Z1312 u58 58)⟩,⟨Z2278,(R (R Z6600 u64 64) u128 128),Z2278,Z2278⟩,⟨(R (R Z3183 u58 58) u61 61),(R (R (R Z7482 u64 64) u80 80) u128 128),(R (R Z3183 u58 58) u61 61),(R (R Z3183 u58 58) u61 61)⟩⟩,⟨⟨(R u79 Z525 79),Z4613,(R u79 Z525 79),(R u79 Z525 79)⟩,⟨(R u63 (R u29 Z1566 29) 63),(R Z5780 u106 106),(R u63 (R u29 Z1566 29) 63),(R u63 (R u29 Z1566 29) 63)⟩,⟨(R u57 (R u53 Z2518 53) 57),Z6853,(R u57 (R u53 Z2518 53) 57),(R u57 (R u53 Z2518 53) 57)⟩,⟨Z3550,Z7662,Z3550,Z3550⟩⟩,⟨⟨(R (R (R Z779 u14 14) u15 15) u32 32),(R (R (R Z5095 u22 22) u48 48) u86 86),(R (R (R Z779 u14 14) u15 15) u32 32),(R (R (R Z779 u14 14) u15 15) u32 32)⟩,⟨(R u68 Z1859 68),Z6076,(R u68 Z1859 68),(R u68 Z1859 68)⟩,⟨Z2713,(R Z7073 u80 80),Z2713,Z2713⟩,⟨Z3782,Z7801,Z3782,Z3782⟩⟩⟩,⟨⟨⟨Z88,(R (R Z4174 u22 22) u86 86),Z88,Z88⟩,⟨Z1156,Z5315,Z1156,Z1156⟩,⟨Z2149,Z6422,Z2149,Z2149⟩,⟨(R u121 Z2943 121),(R (R Z7361 u64 64) u128 128),(R u121 Z2943 121),(R u121 Z2943 121)⟩⟩,⟨⟨(R Z330 u103 103),Z4480,(R Z330 u103 103),(R Z330 u103 103)⟩,⟨Z1349,(R Z5667 u106 106),Z1349,Z1349⟩,⟨(R Z2319 u61 61),Z6673,(R Z2319 u61 61),(R Z2319 u61 61)⟩,⟨Z3327,(R Z7516 u92 92),Z3327,Z3327⟩⟩,⟨⟨(R u4 Z566 4),(R Z4652 u48 48),(R u4 Z566 4),(R u4 Z566 4)⟩,⟨(R u1 Z1666 1),Z5812,(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨Z2602,(R Z6886 u80 80),Z2602,Z2602⟩,⟨Z3594,(R (R (R Z7704 u64 64) u92 92) u128 128),Z3594,Z3594⟩⟩,⟨⟨Z864,(R (R (R Z5151 u22 22) u86 86) u106 106),Z864,Z864⟩,⟨Z1935,Z6146,Z1935,Z1935⟩,⟨(R u117 Z2740 117),(R Z7121 u92 92),(R u117 Z2740 117),(R u117 Z2740 117)⟩,⟨Z3828,(R (R Z7829 u64 64) u128 128),Z3828,Z3828⟩⟩⟩,⟨⟨⟨(R u4 Z151 4),Z4218,(R u4 Z151 4),(R u4 Z151 4)⟩,⟨Z1180,Z5386,Z1180,Z1180⟩,⟨Z2210,(R (R Z6490 u64 64) u128 128),Z2210,Z2210⟩,⟨(R u63 (R u57 Z3011 57) 63),(R Z7408 u80 80),(R u63 (R u57 Z3011 57) 63),(R u63 (R u57 Z3011 57) 63)⟩⟩,⟨⟨(R u68 Z373 68),(R Z4553 u106 106),(R u68 Z373 68),(R u68 Z373 68)⟩,⟨Z1398,(R Z5689 u48 48),Z1398,Z1398⟩,⟨Z2376,Z6725,Z2376,Z2376⟩,⟨Z3413,Z7562,Z3413,Z3413⟩⟩,⟨⟨(R u78 Z683 78),Z4698,(R u78 Z683 78),(R u78 Z683 78)⟩,⟨(R Z1760 u106 106),(R Z5843 u48 48),(R Z1760 u106 106),(R Z1760 u106 106)⟩,⟨Z2659,(R Z6942 u80 80),Z2659,Z2659⟩,⟨Z3683,(R (R (R Z7729 u64 64) u92 92) u128 128),Z3683,Z3683⟩⟩,⟨⟨Z938,(R (R Z5170 u22 22) u86 86),Z938,Z938⟩,⟨Z1973,Z6218,Z1973,Z1973⟩,⟨(R u53 Z2759 53),Z7152,(R u53 Z2759 53),(R u53 Z2759 53)⟩,Z3873⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),(R (R Z4122 u22 22) u86 86),(R u1 Z11 1),(R u1 Z11 1)⟩,⟨(R u4 Z980 4),(R Z5215 u48 48),(R u4 Z980 4),(R u4 Z980 4)⟩,⟨Z2070,(R Z6318 u80 80),Z2070,Z2070⟩,⟨Z2897,Z7223,Z2897,Z2897⟩⟩,⟨⟨(R u68 Z174 68),Z4290,(R u68 Z174 68),(R u68 Z174 68)⟩,⟨(R u121 Z1276 121),Z5450,(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨Z2240,Z6558,Z2240,Z2240⟩,⟨(R (R Z3100 u92 92) u128 128),(R (R (R Z7452 u64 64) u80 80) u128 128),(R (R Z3100 u92 92) u128 128),(R (R Z3100 u92 92) u128 128)⟩⟩,⟨⟨(R Z462 u14 14),(R Z4584 u106 106),(R Z462 u14 14),(R Z462 u14 14)⟩,⟨(R (R u29 Z1471 29) u61 61),(R Z5764 u106 106),(R (R u29 Z1471 29) u61 61),(R (R u29 Z1471 29) u61 61)⟩,⟨(R (R Z2448 u103 103) u127 127),(R (R Z6805 u64 64) u128 128),(R (R Z2448 u103 103) u127 127),(R (R Z2448 u103 103) u127 127)⟩,⟨Z3491,(R (R Z7626 u64 64) u128 128),Z3491,Z3491⟩⟩,⟨⟨(R u79 Z746 79),(R (R (R Z5078 u22 22) u86 86) u106 106),(R u79 Z746 79),(R u79 Z746 79)⟩,⟨(R u4 Z1828 4),Z6006,(R u4 Z1828 4),(R u4 Z1828 4)⟩,⟨Z2694,(R (R Z7030 u64 64) u128 128),Z2694,Z2694⟩,⟨Z3735,(R (R Z7775 u64 64) u128 128),Z3735,Z3735⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),(R (R Z4160 u22 22) u86 86),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u53 (R u29 Z1043 29) 53),Z5283,(R u53 (R u29 Z1043 29) 53),(R u53 (R u29 Z1043 29) 53)⟩,⟨(R u57 Z2100 57),Z6372,(R u57 Z2100 57),(R u57 Z2100 57)⟩,⟨(R u121 Z2930 121),(R (R Z7291 u64 64) u128 128),(R u121 Z2930 121),(R u121 Z2930 121)⟩⟩,⟨⟨Z225,Z4339,Z225,Z225⟩,⟨Z1322,Z5485,Z1322,Z1322⟩,⟨(R Z2290 u106 106),(R (R Z6628 u64 64) u128 128),(R Z2290 u106 106),(R Z2290 u106 106)⟩,⟨(R Z3207 u128 128),(R (R (R Z7488 u64 64) u80 80) u128 128),(R Z3207 u128 128),(R Z3207 u128 128)⟩⟩,⟨⟨(R u79 Z538 79),Z4625,(R u79 Z538 79),(R u79 Z538 79)⟩,⟨(R u96 (R u79 Z1585 79) 96),(R Z5786 u106 106),(R u96 (R u79 Z1585 79) 96),(R u96 (R u79 Z1585 79) 96)⟩,⟨(R u121 (R u117 Z2544 117) 121),Z6860,(R u121 (R u117 Z2544 117) 121),(R u121 (R u117 Z2544 117) 121)⟩,⟨Z3570,Z7674,Z3570,Z3570⟩⟩,⟨⟨(R (R (R Z783 u15 15) u32 32) u48 48),(R (R Z5100 u22 22) u86 86),(R (R (R Z783 u15 15) u32 32) u48 48),(R (R (R Z783 u15 15) u32 32) u48 48)⟩,⟨(R u68 Z1864 68),Z6092,(R u68 Z1864 68),(R u68 Z1864 68)⟩,⟨Z2717,(R Z7079 u80 80),Z2717,Z2717⟩,⟨Z3787,(R (R Z7807 u64 64) u128 128),Z3787,Z3787⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z92 1) 4),(R (R Z4181 u22 22) u86 86),(R u4 (R u1 Z92 1) 4),(R u4 (R u1 Z92 1) 4)⟩,⟨Z1161,Z5322,Z1161,Z1161⟩,⟨(R Z2159 u58 58),Z6434,(R Z2159 u58 58),(R Z2159 u58 58)⟩,⟨(R u121 Z2974 121),(R (R Z7382 u64 64) u128 128),(R u121 Z2974 121),(R u121 Z2974 121)⟩⟩,⟨⟨(R u4 Z340 4),(R Z4485 u48 48),(R u4 Z340 4),(R u4 Z340 4)⟩,⟨Z1364,Z5672,Z1364,Z1364⟩,⟨Z2336,(R (R Z6685 u64 64) u128 128),Z2336,Z2336⟩,⟨Z3351,(R (R Z7530 u64 64) u128 128),Z3351,Z3351⟩⟩,⟨⟨(R (R Z595 u80 80) u92 92),(R Z4667 u48 48),(R (R Z595 u80 80) u92 92),(R (R Z595 u80 80) u92 92)⟩,⟨(R u65 Z1694 65),(R Z5819 u48 48),(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨Z2609,(R (R Z6900 u64 64) u128 128),Z2609,Z2609⟩,⟨Z3603,(R (R (R Z7711 u64 64) u92 92) u128 128),Z3603,Z3603⟩⟩,⟨⟨Z899,(R (R (R Z5155 u22 22) u86 86) u106 106),Z899,Z899⟩,⟨Z1945,Z6160,Z1945,Z1945⟩,⟨(R u117 Z2744 117),(R (R (R Z7127 u64 64) u92 92) u128 128),(R u117 Z2744 117),(R u117 Z2744 117)⟩,⟨Z3835,(R (R Z7836 u64 64) u128 128),Z3835,Z3835⟩⟩⟩,⟨⟨⟨(R u4 Z157 4),Z4224,(R u4 Z157 4),(R u4 Z157 4)⟩,⟨(R (R Z1203 u22 22) u32 32),Z5395,(R (R Z1203 u22 22) u32 32),(R (R Z1203 u22 22) u32 32)⟩,⟨Z2216,(R Z6502 u92 92),Z2216,Z2216⟩,⟨(R u57 Z3015 57),(R Z7416 u80 80),(R u57 Z3015 57),(R u57 Z3015 57)⟩⟩,⟨⟨(R u1 Z389 1),(R (R Z4563 u48 48) u106 106),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨Z1410,Z5695,Z1410,Z1410⟩,⟨(R u78 Z2383 78),Z6734,(R u78 Z2383 78),(R u78 Z2383 78)⟩,⟨Z3420,(R Z7567 u92 92),Z3420,Z3420⟩⟩,⟨⟨(R u78 Z687 78),Z4716,(R u78 Z687 78),(R u78 Z687 78)⟩,⟨(R Z1764 u106 106),Z5858,(R Z1764 u106 106),(R Z1764 u106 106)⟩,⟨Z2663,Z6956,Z2663,Z2663⟩,⟨Z3692,(R (R Z7740 u64 64) u128 128),Z3692,Z3692⟩⟩,⟨⟨Z948,(R (R (R Z5175 u22 22) u48 48) u86 86),Z948,Z948⟩,⟨(R u39 Z1981 39),(R (R Z6232 u64 64) u128 128),(R u39 Z1981 39),(R u39 Z1981 39)⟩,⟨(R u117 Z2782 117),Z7160,(R u117 Z2782 117),(R u117 Z2782 117)⟩,Z3877⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),(R (R Z4130 u22 22) u86 86),(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R u4 Z987 4),Z5250,(R u4 Z987 4),(R u4 Z987 4)⟩,⟨Z2076,(R Z6334 u80 80),Z2076,Z2076⟩,⟨(R Z2906 u128 128),(R Z7244 u92 92),(R Z2906 u128 128),(R Z2906 u128 128)⟩⟩,⟨⟨(R u1 Z181 1),Z4302,(R u1 Z181 1),(R u1 Z181 1)⟩,⟨Z1290,(R (R Z5466 u48 48) u106 106),Z1290,Z1290⟩,⟨Z2258,Z6577,Z2258,Z2258⟩,⟨(R (R Z3104 u92 92) u128 128),(R Z7464 u80 80),(R (R Z3104 u92 92) u128 128),(R (R Z3104 u92 92) u128 128)⟩⟩,⟨⟨(R u78 Z472 78),(R Z4596 u48 48),(R u78 Z472 78),(R u78 Z472 78)⟩,⟨(R u29 Z1507 29),(R (R Z5769 u48 48) u106 106),(R u29 Z1507 29),(R u29 Z1507 29)⟩,⟨Z2491,(R (R Z6828 u64 64) u128 128),Z2491,Z2491⟩,⟨Z3500,(R (R Z7632 u64 64) u128 128),Z3500,Z3500⟩⟩,⟨⟨(R u79 Z750 79),(R (R Z5082 u22 22) u86 86),(R u79 Z750 79),(R u79 Z750 79)⟩,⟨(R u4 Z1836 4),Z6022,(R u4 Z1836 4),(R u4 Z1836 4)⟩,⟨Z2698,(R (R Z7036 u64 64) u128 128),Z2698,Z2698⟩,⟨Z3741,Z7788,Z3741,Z3741⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z36 1) 4),(R (R Z4165 u22 22) u86 86),(R u4 (R u1 Z36 1) 4),(R u4 (R u1 Z36 1) 4)⟩,⟨Z1129,Z5290,Z1129,Z1129⟩,⟨(R u121 Z2125 121),Z6386,(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨(R u121 Z2934 121),Z7313,(R u121 Z2934 121),(R u121 Z2934 121)⟩⟩,⟨⟨(R (R Z254 u14 14) u22 22),Z4352,(R (R Z254 u14 14) u22 22),(R (R Z254 u14 14) u22 22)⟩,⟨(R Z1336 u92 92),Z5494,(R Z1336 u92 92),(R Z1336 u92 92)⟩,⟨(R Z2294 u106 106),Z6642,(R Z2294 u106 106),(R Z2294 u106 106)⟩,⟨(R (R u63 (R (R Z3233 u55 55) u61 61) 63) u64 64),(R Z7501 u92 92),(R (R u63 (R (R Z3233 u55 55) u61 61) 63) u64 64),(R (R u63 (R (R Z3233 u55 55) u61 61) 63) u64 64)⟩⟩,⟨⟨(R u4 Z551 4),Z4632,(R u4 Z551 4),(R u4 Z551 4)⟩,⟨(R u96 (R (R Z1653 u80 80) u92 92) 96),Z5792,(R u96 (R (R Z1653 u80 80) u92 92) 96),(R u96 (R (R Z1653 u80 80) u92 92) 96)⟩,⟨Z2576,Z6871,Z2576,Z2576⟩,⟨Z3581,(R (R Z7684 u64 64) u128 128),Z3581,Z3581⟩⟩,⟨⟨(R u1 Z817 1),(R (R (R Z5131 u22 22) u48 48) u86 86),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨(R u53 (R u39 Z1885 39) 53),(R Z6110 u80 80),(R u53 (R u39 Z1885 39) 53),(R u53 (R u39 Z1885 39) 53)⟩,⟨(R u53 Z2725 53),Z7093,(R u53 Z2725 53),(R u53 Z2725 53)⟩,⟨Z3797,(R (R Z7814 u64 64) u128 128),Z3797,Z3797⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z118 65) 68),Z4190,(R u68 (R u65 Z118 65) 68),(R u68 (R u65 Z118 65) 68)⟩,⟨Z1167,(R Z5356 u48 48),Z1167,Z1167⟩,⟨Z2194,(R (R Z6446 u64 64) u128 128),Z2194,Z2194⟩,⟨(R u121 Z2981 121),Z7392,(R u121 Z2981 121),(R u121 Z2981 121)⟩⟩,⟨⟨(R u4 Z347 4),Z4496,(R u4 Z347 4),(R u4 Z347 4)⟩,⟨Z1387,(R Z5680 u48 48),Z1387,Z1387⟩,⟨Z2346,(R (R Z6698 u64 64) u128 128),Z2346,Z2346⟩,⟨Z3357,(R (R Z7545 u64 64) u128 128),Z3357,Z3357⟩⟩,⟨⟨(R (R Z621 u14 14) u15 15),Z4678,(R (R Z621 u14 14) u15 15),(R (R Z621 u14 14) u15 15)⟩,⟨Z1712,Z5826,Z1712,Z1712⟩,⟨Z2623,Z6913,Z2623,Z2623⟩,⟨Z3635,(R (R (R Z7717 u64 64) u92 92) u128 128),Z3635,Z3635⟩⟩,⟨⟨Z914,(R (R Z5161 u22 22) u86 86),Z914,Z914⟩,⟨Z1954,(R Z6174 u80 80),Z1954,Z1954⟩,⟨(R u117 Z2749 117),Z7140,(R u117 Z2749 117),(R u117 Z2749 117)⟩,⟨Z3854,(R (R Z7842 u64 64) u128 128),Z3854,Z3854⟩⟩⟩,⟨⟨⟨(R u68 Z162 68),Z4236,(R u68 Z162 68),(R u68 Z162 68)⟩,⟨(R u96 Z1216 96),(R Z5401 u48 48),(R u96 Z1216 96),(R u96 Z1216 96)⟩,⟨Z2221,(R Z6514 u92 92),Z2221,Z2221⟩,⟨(R u121 Z3039 121),(R Z7428 u80 80),(R u121 Z3039 121),(R u121 Z3039 121)⟩⟩,⟨⟨(R u1 Z401 1),(R Z4567 u106 106),(R u1 Z401 1),(R u1 Z401 1)⟩,⟨(R Z1419 u32 32),Z5700,(R Z1419 u32 32),(R Z1419 u32 32)⟩,⟨(R u78 Z2390 78),(R (R Z6747 u64 64) u128 128),(R u78 Z2390 78),(R u78 Z2390 78)⟩,⟨Z3427,(R Z7584 u92 92),Z3427,Z3427⟩⟩,⟨⟨(R u78 Z697 78),(R (R Z5057 u22 22) u86 86),(R u78 Z697 78),(R u78 Z697 78)⟩,⟨Z1789,Z5869,Z1789,Z1789⟩,⟨Z2668,Z6976,Z2668,Z2668⟩,⟨Z3710,Z7751,Z3710,Z3710⟩⟩,⟨⟨Z956,(R (R Z5180 u22 22) u86 86),Z956,Z956⟩,⟨(R u39 Z1995 39),Z6266,(R u39 Z1995 39),(R u39 Z1995 39)⟩,⟨(R Z2805 u86 86),(R (R Z7171 u64 64) u128 128),(R Z2805 u86 86),(R Z2805 u86 86)⟩,Z3881⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R (R (R Z4149 u22 22) u86 86) u106 106),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u68 Z1002 68),Z5256,(R u68 Z1002 68),(R u68 Z1002 68)⟩,⟨(R Z2080 u103 103),(R (R (R Z6345 u64 64) u80 80) u128 128),(R Z2080 u103 103),(R Z2080 u103 103)⟩,⟨(R Z2910 u128 128),Z7262,(R Z2910 u128 128),(R Z2910 u128 128)⟩⟩,⟨⟨(R u65 Z206 65),Z4324,(R u65 Z206 65),(R u65 Z206 65)⟩,⟨Z1302,(R Z5474 u48 48),Z1302,Z1302⟩,⟨Z2273,Z6588,Z2273,Z2273⟩,⟨(R (R (R Z3179 u58 58) u61 61) u64 64),(R Z7475 u80 80),(R (R (R Z3179 u58 58) u61 61) u64 64),(R (R (R Z3179 u58 58) u61 61) u64 64)⟩⟩,⟨⟨(R Z514 u15 15),Z4600,(R Z514 u15 15),(R Z514 u15 15)⟩,⟨(R u96 (R u78 Z1542 78) 96),(R Z5775 u106 106),(R u96 (R u78 Z1542 78) 96),(R u96 (R u78 Z1542 78) 96)⟩,⟨(R (R Z2504 u80 80) u128 128),(R Z6836 u92 92),(R (R Z2504 u80 80) u128 128),(R (R Z2504 u80 80) u128 128)⟩,⟨Z3540,(R Z7641 u92 92),Z3540,Z3540⟩⟩,⟨⟨(R (R u79 Z754 79) u80 80),(R (R Z5090 u22 22) u86 86),(R (R u79 Z754 79) u80 80),(R (R u79 Z754 79) u80 80)⟩,⟨(R u68 Z1851 68),(R Z6042 u80 80),(R u68 Z1851 68),(R u68 Z1851 68)⟩,⟨Z2705,Z7062,Z2705,Z2705⟩,⟨Z3775,(R (R Z7795 u64 64) u128 128),Z3775,Z3775⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z62 65) 68),(R (R Z4169 u22 22) u86 86),(R u68 (R u65 Z62 65) 68),(R u68 (R u65 Z62 65) 68)⟩,⟨Z1146,Z5298,Z1146,Z1146⟩,⟨Z2137,Z6402,Z2137,Z2137⟩,⟨(R u121 Z2938 121),Z7339,(R u121 Z2938 121),(R u121 Z2938 121)⟩⟩,⟨⟨Z281,Z4362,Z281,Z281⟩,⟨(R Z1340 u92 92),Z5504,(R Z1340 u92 92),(R Z1340 u92 92)⟩,⟨Z2302,Z6654,Z2302,Z2302⟩,⟨Z3317,Z7510,Z3317,Z3317⟩⟩,⟨⟨(R u4 Z560 4),Z4641,(R u4 Z560 4),(R u4 Z560 4)⟩,⟨(R (R u96 (R (R Z1657 u80 80) u92 92) 96) u128 128),(R Z5798 u48 48),(R (R u96 (R (R Z1657 u80 80) u92 92) 96) u128 128),(R (R u96 (R (R Z1657 u80 80) u92 92) 96) u128 128)⟩,⟨(R Z2584 u58 58),Z6878,(R Z2584 u58 58),(R Z2584 u58 58)⟩,⟨Z3586,(R (R (R Z7696 u64 64) u92 92) u128 128),Z3586,Z3586⟩⟩,⟨⟨(R u65 Z845 65),(R (R Z5136 u22 22) u86 86),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨(R u117 Z1907 117),Z6130,(R u117 Z1907 117),(R u117 Z1907 117)⟩,⟨(R (R (R u53 Z2736 53) u55 55) u61 61),Z7112,(R (R (R u53 Z2736 53) u55 55) u61 61),(R (R (R u53 Z2736 53) u55 55) u61 61)⟩,⟨Z3806,Z7821,Z3806,Z3806⟩⟩⟩,⟨⟨⟨(R u4 Z147 4),Z4208,(R u4 Z147 4),(R u4 Z147 4)⟩,⟨Z1175,(R (R Z5375 u48 48) u106 106),Z1175,Z1175⟩,⟨Z2202,Z6482,Z2202,Z2202⟩,⟨(R u57 Z3001 57),(R Z7402 u80 80),(R u57 Z3001 57),(R u57 Z3001 57)⟩⟩,⟨⟨(R u68 Z361 68),Z4504,(R u68 Z361 68),(R u68 Z361 68)⟩,⟨(R Z1391 u92 92),Z5684,(R Z1391 u92 92),(R Z1391 u92 92)⟩,⟨Z2354,(R (R Z6708 u64 64) u128 128),Z2354,Z2354⟩,⟨Z3382,Z7553,Z3382,Z3382⟩⟩,⟨⟨(R u78 Z632 78),Z4684,(R u78 Z632 78),(R u78 Z632 78)⟩,⟨Z1735,Z5835,Z1735,Z1735⟩,⟨Z2647,(R Z6932 u80 80),Z2647,Z2647⟩,⟨Z3644,(R Z7723 u92 92),Z3644,Z3644⟩⟩,⟨⟨Z922,(R (R Z5166 u22 22) u86 86),Z922,Z922⟩,⟨Z1966,Z6206,Z1966,Z1966⟩,⟨(R u53 Z2754 53),(R (R Z7144 u64 64) u128 128),(R u53 Z2754 53),(R u53 Z2754 53)⟩,⟨Z3861,Z7849,Z3861,Z3861⟩⟩⟩,⟨⟨⟨(R u68 Z166 68),Z4242,(R u68 Z166 68),(R u68 Z166 68)⟩,⟨(R Z1231 u86 86),Z5406,(R Z1231 u86 86),(R Z1231 u86 86)⟩,⟨Z2225,(R Z6526 u92 92),Z2225,Z2225⟩,⟨Z3052,(R (R Z7435 u80 80) u92 92),Z3052,Z3052⟩⟩,⟨⟨(R u65 Z421 65),(R Z4573 u106 106),(R u65 Z421 65),(R u65 Z421 65)⟩,⟨(R u29 Z1450 29),(R (R Z5754 u48 48) u106 106),(R u29 Z1450 29),(R u29 Z1450 29)⟩,⟨(R u39 Z2412 39),(R (R Z6778 u64 64) u128 128),(R u39 Z2412 39),(R u39 Z2412 39)⟩,⟨Z3445,(R (R Z7596 u64 64) u128 128),Z3445,Z3445⟩⟩,⟨⟨(R (R u78 Z701 78) u80 80),(R (R Z5064 u22 22) u86 86),(R (R u78 Z701 78) u80 80),(R (R u78 Z701 78) u80 80)⟩,⟨(R Z1814 u103 103),Z5966,(R Z1814 u103 103),(R Z1814 u103 103)⟩,⟨Z2680,(R (R (R Z6991 u64 64) u92 92) u128 128),Z2680,Z2680⟩,⟨Z3719,(R (R Z7762 u64 64) u128 128),Z3719,Z3719⟩⟩,⟨⟨Z966,(R (R Z5188 u22 22) u86 86),Z966,Z966⟩,⟨(R u39 Z2033 39),(R (R Z6290 u64 64) u128 128),(R u39 Z2033 39),(R u39 Z2033 39)⟩,⟨Z2859,(R (R Z7187 u64 64) u128 128),Z2859,Z2859⟩,Z3885⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),(R Z3934 u106 106),(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R u4 Z973 4),(R Z5201 u48 48),(R u4 Z973 4),(R u4 Z973 4)⟩,⟨(R Z2056 u48 48),(R (R Z6306 u80 80) u92 92),(R Z2056 u48 48),(R Z2056 u48 48)⟩,⟨Z2891,(R (R (R Z7201 u64 64) u80 80) u128 128),Z2891,Z2891⟩⟩,⟨⟨(R u68 Z171 68),Z4280,(R u68 Z171 68),(R u68 Z171 68)⟩,⟨(R u121 Z1265 121),(R Z5444 u106 106),(R u121 Z1265 121),(R u121 Z1265 121)⟩,⟨Z2237,Z6542,Z2237,Z2237⟩,⟨Z3086,(R (R Z7442 u80 80) u92 92),Z3086,Z3086⟩⟩,⟨⟨Z436,(R Z4581 u106 106),Z436,Z436⟩,⟨(R u29 Z1461 29),(R (R Z5761 u48 48) u106 106),(R u29 Z1461 29),(R u29 Z1461 29)⟩,⟨(R u79 Z2431 79),(R (R (R Z6792 u64 64) u80 80) u128 128),(R u79 Z2431 79),(R u79 Z2431 79)⟩,⟨Z3472,Z7614,Z3472,Z3472⟩⟩,⟨⟨(R u79 Z743 79),(R (R Z5071 u22 22) u86 86),(R u79 Z743 79),(R u79 Z743 79)⟩,⟨(R u4 Z1822 4),Z5990,(R u4 Z1822 4),(R u4 Z1822 4)⟩,⟨Z2690,(R (R Z7021 u64 64) u128 128),Z2690,Z2690⟩,⟨Z3729,Z7771,Z3729,Z3729⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),(R (R Z4154 u22 22) u86 86),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z1023,(R Z5275 u106 106),Z1023,Z1023⟩,⟨(R u57 Z2089 57),(R Z6358 u92 92),(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨(R u57 Z2927 57),(R (R Z7286 u64 64) u128 128),(R u57 Z2927 57),(R u57 Z2927 57)⟩⟩,⟨⟨(R u65 Z214 65),Z4336,(R u65 Z214 65),(R u65 Z214 65)⟩,⟨(R Z1313 u58 58),Z5482,(R Z1313 u58 58),(R Z1313 u58 58)⟩,⟨Z2285,Z6606,Z2285,Z2285⟩,⟨(R (R Z3184 u58 58) u64 64),(R Z7483 u80 80),(R (R Z3184 u58 58) u64 64),(R (R Z3184 u58 58) u64 64)⟩⟩,⟨⟨(R u79 Z526 79),Z4614,(R u79 Z526 79),(R u79 Z526 79)⟩,⟨(R u63 (R u29 Z1568 29) 63),(R Z5781 u106 106),(R u63 (R u29 Z1568 29) 63),(R u63 (R u29 Z1568 29) 63)⟩,⟨(R u57 (R u53 Z2524 53) 57),Z6856,(R u57 (R u53 Z2524 53) 57),(R u57 (R u53 Z2524 53) 57)⟩,⟨Z3563,(R (R Z7666 u64 64) u128 128),Z3563,Z3563⟩⟩,⟨⟨(R (R (R Z780 u14 14) u15 15) u48 48),(R (R Z5096 u22 22) u86 86),(R (R (R Z780 u14 14) u15 15) u48 48),(R (R (R Z780 u14 14) u15 15) u48 48)⟩,⟨(R u68 Z1860 68),Z6078,(R u68 Z1860 68),(R u68 Z1860 68)⟩,⟨Z2714,(R Z7075 u80 80),Z2714,Z2714⟩,⟨Z3783,(R (R Z7802 u64 64) u128 128),Z3783,Z3783⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z89 1) 4),(R (R Z4176 u22 22) u86 86),(R u4 (R u1 Z89 1) 4),(R u4 (R u1 Z89 1) 4)⟩,⟨Z1157,(R Z5317 u106 106),Z1157,Z1157⟩,⟨Z2151,Z6424,Z2151,Z2151⟩,⟨(R u121 Z2944 121),Z7365,(R u121 Z2944 121),(R u121 Z2944 121)⟩⟩,⟨⟨Z334,Z4481,Z334,Z334⟩,⟨Z1355,(R Z5668 u106 106),Z1355,Z1355⟩,⟨(R Z2320 u61 61),Z6674,(R Z2320 u61 61),(R Z2320 u61 61)⟩,⟨Z3331,(R Z7518 u92 92),Z3331,Z3331⟩⟩,⟨⟨(R u68 Z574 68),(R Z4656 u48 48),(R u68 Z574 68),(R u68 Z574 68)⟩,⟨(R u1 Z1668 1),Z5814,(R u1 Z1668 1),(R u1 Z1668 1)⟩,⟨Z2606,(R Z6890 u92 92),Z2606,Z2606⟩,⟨Z3595,(R Z7706 u92 92),Z3595,Z3595⟩⟩,⟨⟨(R Z885 u22 22),(R (R (R Z5152 u22 22) u86 86) u106 106),(R Z885 u22 22),(R Z885 u22 22)⟩,⟨Z1937,Z6150,Z1937,Z1937⟩,⟨(R u117 Z2741 117),(R Z7122 u92 92),(R u117 Z2741 117),(R u117 Z2741 117)⟩,⟨Z3829,Z7830,Z3829,Z3829⟩⟩⟩,⟨⟨⟨(R u4 Z152 4),Z4220,(R u4 Z152 4),(R u4 Z152 4)⟩,⟨Z1181,Z5388,Z1181,Z1181⟩,⟨Z2212,(R (R Z6492 u64 64) u128 128),Z2212,Z2212⟩,⟨(R u63 (R u57 Z3012 57) 63),(R Z7409 u80 80),(R u63 (R u57 Z3012 57) 63),(R u63 (R u57 Z3012 57) 63)⟩⟩,⟨⟨(R u68 Z379 68),(R Z4556 u106 106),(R u68 Z379 68),(R u68 Z379 68)⟩,⟨Z1403,(R Z5691 u48 48),Z1403,Z1403⟩,⟨Z2377,(R (R Z6730 u64 64) u128 128),Z2377,Z2377⟩,⟨Z3415,(R (R Z7563 u64 64) u128 128),Z3415,Z3415⟩⟩,⟨⟨(R u78 Z684 78),Z4700,(R u78 Z684 78),(R u78 Z684 78)⟩,⟨Z1761,(R Z5845 u48 48),Z1761,Z1761⟩,⟨Z2660,(R Z6943 u80 80),Z2660,Z2660⟩,⟨Z3684,(R Z7730 u92 92),Z3684,Z3684⟩⟩,⟨⟨Z940,(R (R (R Z5172 u22 22) u48 48) u86 86),Z940,Z940⟩,⟨Z1974,Z6222,Z1974,Z1974⟩,⟨(R u53 Z2761 53),Z7154,(R u53 Z2761 53),(R u53 Z2761 53)⟩,Z3874⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),(R (R Z4124 u22 22) u86 86),(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R u4 Z982 4),Z5219,(R u4 Z982 4),(R u4 Z982 4)⟩,⟨Z2071,(R Z6322 u80 80),Z2071,Z2071⟩,⟨Z2898,(R (R Z7226 u64 64) u128 128),Z2898,Z2898⟩⟩,⟨⟨Z175,Z4291,Z175,Z175⟩,⟨(R u121 Z1277 121),Z5451,(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨Z2241,Z6562,Z2241,Z2241⟩,⟨(R (R Z3101 u92 92) u128 128),(R Z7456 u80 80),(R (R Z3101 u92 92) u128 128),(R (R Z3101 u92 92) u128 128)⟩⟩,⟨⟨Z464,Z4589,Z464,Z464⟩,⟨(R (R u29 Z1472 29) u61 61),(R Z5765 u106 106),(R (R u29 Z1472 29) u61 61),(R (R u29 Z1472 29) u61 61)⟩,⟨Z2481,(R (R Z6817 u64 64) u128 128),Z2481,Z2481⟩,⟨Z3493,Z7627,Z3493,Z3493⟩⟩,⟨⟨(R u79 Z747 79),(R (R Z5079 u22 22) u86 86),(R u79 Z747 79),(R u79 Z747 79)⟩,⟨(R u4 Z1831 4),Z6010,(R u4 Z1831 4),(R u4 Z1831 4)⟩,⟨Z2695,Z7031,Z2695,Z2695⟩,⟨Z3737,(R (R Z7781 u64 64) u128 128),Z3737,Z3737⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),(R (R (R Z4161 u22 22) u48 48) u86 86),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u117 Z1062 117),(R Z5285 u48 48),(R u117 Z1062 117),(R u117 Z1062 117)⟩,⟨(R u57 Z2102 57),Z6374,(R u57 Z2102 57),(R u57 Z2102 57)⟩,⟨(R u121 Z2931 121),(R (R Z7292 u64 64) u128 128),(R u121 Z2931 121),(R u121 Z2931 121)⟩⟩,⟨⟨Z228,Z4340,Z228,Z228⟩,⟨Z1331,Z5486,Z1331,Z1331⟩,⟨(R Z2291 u106 106),Z6630,(R Z2291 u106 106),(R Z2291 u106 106)⟩,⟨(R Z3208 u128 128),Z7494,(R Z3208 u128 128),(R Z3208 u128 128)⟩⟩,⟨⟨Z543,Z4626,Z543,Z543⟩,⟨(R u96 (R u79 Z1587 79) 96),(R Z5789 u48 48),(R u96 (R u79 Z1587 79) 96),(R u96 (R u79 Z1587 79) 96)⟩,⟨(R u121 (R u117 Z2550 117) 121),(R (R Z6862 u64 64) u128 128),(R u121 (R u117 Z2550 117) 121),(R u121 (R u117 Z2550 117) 121)⟩,⟨Z3574,(R (R Z7677 u64 64) u128 128),Z3574,Z3574⟩⟩,⟨⟨(R (R (R Z784 u14 14) u32 32) u48 48),(R (R (R Z5128 u22 22) u86 86) u106 106),(R (R (R Z784 u14 14) u32 32) u48 48),(R (R (R Z784 u14 14) u32 32) u48 48)⟩,⟨Z1871,Z6094,Z1871,Z1871⟩,⟨Z2718,(R (R (R Z7081 u64 64) u80 80) u128 128),Z2718,Z2718⟩,⟨Z3789,Z7808,Z3789,Z3789⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z115 65) 68),(R (R Z4182 u22 22) u86 86),(R u68 (R u65 Z115 65) 68),(R u68 (R u65 Z115 65) 68)⟩,⟨Z1162,Z5323,Z1162,Z1162⟩,⟨(R Z2160 u58 58),Z6438,(R Z2160 u58 58),(R Z2160 u58 58)⟩,⟨(R u121 Z2976 121),(R (R Z7387 u64 64) u128 128),(R u121 Z2976 121),(R u121 Z2976 121)⟩⟩,⟨⟨(R u4 Z341 4),(R Z4487 u48 48),(R u4 Z341 4),(R u4 Z341 4)⟩,⟨Z1367,(R Z5673 u48 48),Z1367,Z1367⟩,⟨Z2342,(R (R Z6686 u64 64) u128 128),Z2342,Z2342⟩,⟨Z3352,Z7535,Z3352,Z3352⟩⟩,⟨⟨Z599,(R Z4668 u48 48),Z599,Z599⟩,⟨(R u65 Z1698 65),(R Z5821 u48 48),(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨Z2610,(R Z6902 u80 80),Z2610,Z2610⟩,⟨Z3613,(R Z7712 u92 92),Z3613,Z3613⟩⟩,⟨⟨Z905,(R (R Z5157 u22 22) u86 86),Z905,Z905⟩,⟨Z1947,(R (R Z6166 u64 64) u128 128),Z1947,Z1947⟩,⟨(R u117 Z2745 117),Z7134,(R u117 Z2745 117),(R u117 Z2745 117)⟩,⟨Z3837,Z7837,Z3837,Z3837⟩⟩⟩,⟨⟨⟨(R u4 Z158 4),(R Z4228 u48 48),(R u4 Z158 4),(R u4 Z158 4)⟩,⟨(R Z1207 u32 32),(R Z5397 u48 48),(R Z1207 u32 32),(R Z1207 u32 32)⟩,⟨Z2217,(R Z6506 u92 92),Z2217,Z2217⟩,⟨(R u121 Z3027 121),(R Z7419 u80 80),(R u121 Z3027 121),(R u121 Z3027 121)⟩⟩,⟨⟨(R u1 Z392 1),(R (R Z4564 u48 48) u106 106),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨(R Z1415 u32 32),Z5696,(R Z1415 u32 32),(R Z1415 u32 32)⟩,⟨(R u78 Z2384 78),Z6740,(R u78 Z2384 78),(R u78 Z2384 78)⟩,⟨Z3422,Z7576,Z3422,Z3422⟩⟩,⟨⟨(R u78 Z688 78),Z4721,(R u78 Z688 78),(R u78 Z688 78)⟩,⟨Z1765,Z5860,Z1765,Z1765⟩,⟨Z2665,(R (R Z6958 u64 64) u128 128),Z2665,Z2665⟩,⟨Z3696,Z7744,Z3696,Z3696⟩⟩,⟨⟨Z950,(R (R (R Z5176 u22 22) u48 48) u86 86),Z950,Z950⟩,⟨(R u39 Z1982 39),(R Z6234 u80 80),(R u39 Z1982 39),(R u39 Z1982 39)⟩,⟨(R u117 Z2784 117),(R (R Z7162 u64 64) u128 128),(R u117 Z2784 117),(R u117 Z2784 117)⟩,Z3878⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R (R Z4132 u22 22) u86 86),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R u4 Z989 4),(R Z5251 u48 48),(R u4 Z989 4),(R u4 Z989 4)⟩,⟨(R Z2077 u103 103),(R Z6338 u80 80),(R Z2077 u103 103),(R Z2077 u103 103)⟩,⟨(R Z2907 u128 128),(R (R (R Z7247 u64 64) u92 92) u128 128),(R Z2907 u128 128),(R Z2907 u128 128)⟩⟩,⟨⟨(R u1 Z182 1),Z4303,(R u1 Z182 1),(R u1 Z182 1)⟩,⟨Z1291,(R Z5469 u106 106),Z1291,Z1291⟩,⟨(R Z2264 u48 48),Z6578,(R Z2264 u48 48),(R Z2264 u48 48)⟩,⟨(R u121 (R u117 Z3136 117) 121),(R Z7466 u80 80),(R u121 (R u117 Z3136 117) 121),(R u121 (R u117 Z3136 117) 121)⟩⟩,⟨⟨(R u78 Z478 78),Z4597,(R u78 Z478 78),(R u78 Z478 78)⟩,⟨(R (R (R Z1526 u14 14) u22 22) u32 32),(R (R Z5770 u48 48) u106 106),(R (R (R Z1526 u14 14) u22 22) u32 32),(R (R (R Z1526 u14 14) u22 22) u32 32)⟩,⟨(R Z2501 u128 128),(R Z6831 u92 92),(R Z2501 u128 128),(R Z2501 u128 128)⟩,⟨Z3501,(R Z7637 u92 92),Z3501,Z3501⟩⟩,⟨⟨(R u79 Z751 79),(R (R Z5084 u22 22) u86 86),(R u79 Z751 79),(R u79 Z751 79)⟩,⟨(R u4 Z1837 4),(R (R Z6026 u64 64) u128 128),(R u4 Z1837 4),(R u4 Z1837 4)⟩,⟨Z2699,(R Z7038 u80 80),Z2699,Z2699⟩,⟨Z3746,(R (R Z7790 u64 64) u128 128),Z3746,Z3746⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z37 1) 4),(R (R Z4166 u22 22) u86 86),(R u4 (R u1 Z37 1) 4),(R u4 (R u1 Z37 1) 4)⟩,⟨Z1135,(R Z5292 u48 48),Z1135,Z1135⟩,⟨(R u121 Z2126 121),Z6390,(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨(R u121 Z2935 121),(R (R Z7319 u64 64) u128 128),(R u121 Z2935 121),(R u121 Z2935 121)⟩⟩,⟨⟨(R u78 Z263 78),Z4353,(R u78 Z263 78),(R u78 Z263 78)⟩,⟨(R Z1337 u92 92),Z5497,(R Z1337 u92 92),(R Z1337 u92 92)⟩,⟨Z2295,Z6646,Z2295,Z2295⟩,⟨(R (R u63 (R Z3234 u61 61) 63) u64 64),Z7505,(R (R u63 (R Z3234 u61 61) 63) u64 64),(R (R u63 (R Z3234 u61 61) 63) u64 64)⟩⟩,⟨⟨(R u4 Z554 4),Z4634,(R u4 Z554 4),(R u4 Z554 4)⟩,⟨(R (R u96 (R Z1654 u92 92) 96) u128 128),Z5793,(R (R u96 (R Z1654 u92 92) 96) u128 128),(R (R u96 (R Z1654 u92 92) 96) u128 128)⟩,⟨(R Z2581 u58 58),(R (R Z6873 u64 64) u128 128),(R Z2581 u58 58),(R Z2581 u58 58)⟩,⟨Z3582,(R (R Z7686 u64 64) u128 128),Z3582,Z3582⟩⟩,⟨⟨(R u1 Z819 1),(R (R Z5132 u22 22) u86 86),(R u1 Z819 1),(R u1 Z819 1)⟩,⟨(R u53 Z1891 53),Z6114,(R u53 Z1891 53),(R u53 Z1891 53)⟩,⟨(R u53 Z2731 53),(R (R Z7094 u64 64) u128 128),(R u53 Z2731 53),(R u53 Z2731 53)⟩,⟨Z3799,(R (R Z7816 u64 64) u128 128),Z3799,Z3799⟩⟩⟩,⟨⟨⟨(R u4 Z144 4),Z4194,(R u4 Z144 4),(R u4 Z144 4)⟩,⟨Z1169,Z5359,Z1169,Z1169⟩,⟨Z2196,(R (R Z6448 u64 64) u128 128),Z2196,Z2196⟩,⟨(R Z2998 u106 106),(R (R Z7394 u64 64) u128 128),(R Z2998 u106 106),(R Z2998 u106 106)⟩⟩,⟨⟨(R u4 Z351 4),Z4497,(R u4 Z351 4),(R u4 Z351 4)⟩,⟨(R Z1388 u92 92),Z5681,(R Z1388 u92 92),(R Z1388 u92 92)⟩,⟨Z2347,(R (R Z6700 u64 64) u128 128),Z2347,Z2347⟩,⟨Z3359,Z7546,Z3359,Z3359⟩⟩,⟨⟨(R u79 (R u78 Z626 78) 79),Z4680,(R u79 (R u78 Z626 78) 79),(R u79 (R u78 Z626 78) 79)⟩,⟨Z1720,Z5829,Z1720,Z1720⟩,⟨(R Z2634 u55 55),(R (R Z6916 u64 64) u128 128),(R Z2634 u55 55),(R Z2634 u55 55)⟩,⟨Z3637,(R Z7719 u92 92),Z3637,Z3637⟩⟩,⟨⟨(R Z915 u86 86),(R (R Z5162 u22 22) u86 86),(R Z915 u86 86),(R Z915 u86 86)⟩,⟨Z1961,Z6178,Z1961,Z1961⟩,⟨(R u117 Z2750 117),Z7141,(R u117 Z2750 117),(R u117 Z2750 117)⟩,⟨Z3858,Z7843,Z3858,Z3858⟩⟩⟩,⟨⟨⟨(R u68 Z163 68),Z4237,(R u68 Z163 68),(R u68 Z163 68)⟩,⟨(R u96 Z1217 96),Z5403,(R u96 Z1217 96),(R u96 Z1217 96)⟩,⟨Z2222,(R Z6518 u92 92),Z2222,Z2222⟩,⟨(R u121 Z3040 121),(R Z7430 u80 80),(R u121 Z3040 121),(R u121 Z3040 121)⟩⟩,⟨⟨(R u1 Z404 1),(R Z4568 u106 106),(R u1 Z404 1),(R u1 Z404 1)⟩,⟨(R Z1420 u32 32),Z5702,(R Z1420 u32 32),(R Z1420 u32 32)⟩,⟨(R u78 Z2394 78),Z6758,(R u78 Z2394 78),(R u78 Z2394 78)⟩,⟨Z3428,(R Z7586 u92 92),Z3428,Z3428⟩⟩,⟨⟨(R u78 Z698 78),(R (R Z5058 u22 22) u86 86),(R u78 Z698 78),(R u78 Z698 78)⟩,⟨Z1799,Z5954,Z1799,Z1799⟩,⟨Z2671,Z6978,Z2671,Z2671⟩,⟨Z3712,(R (R Z7753 u64 64) u128 128),Z3712,Z3712⟩⟩,⟨⟨Z958,(R (R Z5181 u22 22) u86 86),Z958,Z958⟩,⟨(R (R u39 Z1998 39) u55 55),Z6270,(R (R u39 Z1998 39) u55 55),(R (R u39 Z1998 39) u55 55)⟩,⟨(R u117 Z2833 117),(R (R Z7172 u64 64) u128 128),(R u117 Z2833 117),(R u117 Z2833 117)⟩,Z3882⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R (R (R Z4150 u22 22) u86 86) u106 106),(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R u68 Z1006 68),(R Z5268 u106 106),(R u68 Z1006 68),(R u68 Z1006 68)⟩,⟨(R Z2081 u103 103),(R (R (R Z6346 u64 64) u80 80) u128 128),(R Z2081 u103 103),(R Z2081 u103 103)⟩,⟨(R Z2911 u128 128),(R (R Z7271 u64 64) u128 128),(R Z2911 u128 128),(R Z2911 u128 128)⟩⟩,⟨⟨(R u65 Z207 65),(R Z4329 u106 106),(R u65 Z207 65),(R u65 Z207 65)⟩,⟨Z1305,Z5476,Z1305,Z1305⟩,⟨Z2274,Z6592,Z2274,Z2274⟩,⟨(R (R (R Z3180 u58 58) u61 61) u64 64),(R Z7477 u80 80),(R (R (R Z3180 u58 58) u61 61) u64 64),(R (R (R Z3180 u58 58) u61 61) u64 64)⟩⟩,⟨⟨(R Z515 u15 15),Z4604,(R Z515 u15 15),(R Z515 u15 15)⟩,⟨(R u78 Z1545 78),(R Z5776 u106 106),(R u78 Z1545 78),(R u78 Z1545 78)⟩,⟨(R (R Z2505 u80 80) u128 128),(R (R (R Z6838 u64 64) u92 92) u128 128),(R (R Z2505 u80 80) u128 128),(R (R Z2505 u80 80) u128 128)⟩,⟨Z3546,(R (R (R Z7642 u64 64) u92 92) u128 128),Z3546,Z3546⟩⟩,⟨⟨(R (R u79 Z755 79) u80 80),(R (R (R Z5092 u22 22) u86 86) u106 106),(R (R u79 Z755 79) u80 80),(R (R u79 Z755 79) u80 80)⟩,⟨(R u68 Z1853 68),Z6050,(R u68 Z1853 68),(R u68 Z1853 68)⟩,⟨Z2707,(R (R Z7067 u64 64) u128 128),Z2707,Z2707⟩,⟨Z3776,(R (R Z7796 u64 64) u128 128),Z3776,Z3776⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z63 65) 68),(R (R Z4170 u22 22) u86 86),(R u68 (R u65 Z63 65) 68),(R u68 (R u65 Z63 65) 68)⟩,⟨(R Z1151 u55 55),Z5299,(R Z1151 u55 55),(R Z1151 u55 55)⟩,⟨Z2138,(R Z6406 u92 92),Z2138,Z2138⟩,⟨(R u121 Z2939 121),(R (R Z7342 u64 64) u128 128),(R u121 Z2939 121),(R u121 Z2939 121)⟩⟩,⟨⟨(R Z302 u15 15),Z4364,(R Z302 u15 15),(R Z302 u15 15)⟩,⟨Z1341,Z5506,Z1341,Z1341⟩,⟨Z2304,Z6666,Z2304,Z2304⟩,⟨Z3319,(R (R Z7511 u64 64) u128 128),Z3319,Z3319⟩⟩,⟨⟨(R u4 Z561 4),Z4642,(R u4 Z561 4),(R u4 Z561 4)⟩,⟨(R (R u96 (R (R Z1658 u80 80) u92 92) 96) u128 128),(R Z5800 u48 48),(R (R u96 (R (R Z1658 u80 80) u92 92) 96) u128 128),(R (R u96 (R (R Z1658 u80 80) u92 92) 96) u128 128)⟩,⟨(R Z2585 u58 58),(R (R Z6880 u64 64) u128 128),(R Z2585 u58 58),(R Z2585 u58 58)⟩,⟨Z3589,(R Z7701 u92 92),Z3589,Z3589⟩⟩,⟨⟨(R u65 Z849 65),(R (R (R Z5148 u22 22) u86 86) u106 106),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R u117 Z1914 117),Z6133,(R u117 Z1914 117),(R u117 Z1914 117)⟩,⟨(R u117 Z2737 117),Z7114,(R u117 Z2737 117),(R u117 Z2737 117)⟩,⟨Z3823,(R (R Z7822 u64 64) u128 128),Z3823,Z3823⟩⟩⟩,⟨⟨⟨(R u4 Z148 4),(R Z4213 u106 106),(R u4 Z148 4),(R u4 Z148 4)⟩,⟨Z1176,(R Z5380 u106 106),Z1176,Z1176⟩,⟨Z2204,Z6484,Z2204,Z2204⟩,⟨(R u57 Z3002 57),(R Z7404 u80 80),(R u57 Z3002 57),(R u57 Z3002 57)⟩⟩,⟨⟨(R u68 Z366 68),Z4505,(R u68 Z366 68),(R u68 Z366 68)⟩,⟨(R Z1392 u92 92),Z5685,(R Z1392 u92 92),(R Z1392 u92 92)⟩,⟨Z2356,(R (R Z6710 u64 64) u128 128),Z2356,Z2356⟩,⟨Z3384,Z7554,Z3384,Z3384⟩⟩,⟨⟨(R u78 Z634 78),Z4686,(R u78 Z634 78),(R u78 Z634 78)⟩,⟨Z1738,(R Z5838 u48 48),Z1738,Z1738⟩,⟨Z2648,(R Z6934 u80 80),Z2648,Z2648⟩,⟨Z3651,(R (R (R Z7726 u64 64) u92 92) u128 128),Z3651,Z3651⟩⟩,⟨⟨Z926,(R (R Z5167 u22 22) u86 86),Z926,Z926⟩,⟨Z1968,Z6208,Z1968,Z1968⟩,⟨(R u53 Z2755 53),Z7148,(R u53 Z2755 53),(R u53 Z2755 53)⟩,⟨Z3862,(R (R Z7850 u64 64) u128 128),Z3862,Z3862⟩⟩⟩,⟨⟨⟨(R u68 Z167 68),Z4245,(R u68 Z167 68),(R u68 Z167 68)⟩,⟨Z1235,Z5408,Z1235,Z1235⟩,⟨Z2230,(R (R (R Z6529 u64 64) u92 92) u128 128),Z2230,Z2230⟩,⟨Z3072,(R (R Z7437 u80 80) u92 92),Z3072,Z3072⟩⟩,⟨⟨(R u65 Z422 65),(R Z4574 u106 106),(R u65 Z422 65),(R u65 Z422 65)⟩,⟨(R u29 Z1453 29),(R Z5755 u106 106),(R u29 Z1453 29),(R u29 Z1453 29)⟩,⟨(R u63 Z2413 63),(R Z6781 u80 80),(R u63 Z2413 63),(R u63 Z2413 63)⟩,⟨Z3446,Z7601,Z3446,Z3446⟩⟩,⟨⟨(R (R u78 Z702 78) u80 80),(R (R Z5065 u22 22) u86 86),(R (R u78 Z702 78) u80 80),(R (R u78 Z702 78) u80 80)⟩,⟨Z1815,(R Z5970 u80 80),Z1815,Z1815⟩,⟨Z2683,(R (R Z7000 u64 64) u128 128),Z2683,Z2683⟩,⟨Z3721,Z7763,Z3721,Z3721⟩⟩,⟨⟨Z967,(R (R Z5190 u22 22) u86 86),Z967,Z967⟩,⟨(R u39 Z2036 39),(R (R Z6292 u64 64) u128 128),(R u39 Z2036 39),(R u39 Z2036 39)⟩,⟨Z2878,(R (R Z7191 u80 80) u92 92),Z2878,Z2878⟩,Z3886⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3958,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R u4 Z976 4),Z5206,(R u4 Z976 4),(R u4 Z976 4)⟩,⟨Z2067,(R Z6310 u80 80),Z2067,Z2067⟩,⟨Z2892,(R (R Z7214 u64 64) u128 128),Z2892,Z2892⟩⟩,⟨⟨(R u68 Z172 68),(R Z4288 u48 48),(R u68 Z172 68),(R u68 Z172 68)⟩,⟨(R u121 Z1270 121),Z5446,(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨Z2238,Z6546,Z2238,Z2238⟩,⟨Z3092,(R (R (R (R Z7443 u64 64) u80 80) u92 92) u128 128),Z3092,Z3092⟩⟩,⟨⟨Z440,(R Z4582 u106 106),Z440,Z440⟩,⟨(R (R u29 Z1469 29) u61 61),(R Z5762 u106 106),(R (R u29 Z1469 29) u61 61),(R (R u29 Z1469 29) u61 61)⟩,⟨(R u79 Z2434 79),Z6798,(R u79 Z2434 79),(R u79 Z2434 79)⟩,⟨Z3473,(R (R Z7617 u64 64) u128 128),Z3473,Z3473⟩⟩,⟨⟨(R u79 Z744 79),(R (R Z5073 u22 22) u86 86),(R u79 Z744 79),(R u79 Z744 79)⟩,⟨(R u4 Z1825 4),Z5994,(R u4 Z1825 4),(R u4 Z1825 4)⟩,⟨Z2692,Z7023,Z2692,Z2692⟩,⟨Z3732,Z7772,Z3732,Z3732⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),(R (R Z4156 u22 22) u86 86),(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R u53 (R u29 Z1038 29) 53),Z5277,(R u53 (R u29 Z1038 29) 53),(R u53 (R u29 Z1038 29) 53)⟩,⟨(R u57 Z2095 57),Z6362,(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨(R u57 Z2928 57),Z7287,(R u57 Z2928 57),(R u57 Z2928 57)⟩⟩,⟨⟨(R u65 Z218 65),Z4337,(R u65 Z218 65),(R u65 Z218 65)⟩,⟨Z1319,Z5483,Z1319,Z1319⟩,⟨Z2287,Z6622,Z2287,Z2287⟩,⟨(R Z3205 u128 128),(R (R (R Z7485 u64 64) u80 80) u128 128),(R Z3205 u128 128),(R Z3205 u128 128)⟩⟩,⟨⟨(R u79 Z531 79),Z4616,(R u79 Z531 79),(R u79 Z531 79)⟩,⟨(R u63 Z1571 63),(R Z5783 u106 106),(R u63 Z1571 63),(R u63 Z1571 63)⟩,⟨(R u57 (R u53 Z2525 53) 57),Z6858,(R u57 (R u53 Z2525 53) 57),(R u57 (R u53 Z2525 53) 57)⟩,⟨Z3564,Z7669,Z3564,Z3564⟩⟩,⟨⟨(R (R (R (R Z781 u14 14) u15 15) u32 32) u48 48),(R (R Z5098 u22 22) u86 86),(R (R (R (R Z781 u14 14) u15 15) u32 32) u48 48),(R (R (R (R Z781 u14 14) u15 15) u32 32) u48 48)⟩,⟨(R u68 Z1862 68),Z6082,(R u68 Z1862 68),(R u68 Z1862 68)⟩,⟨Z2715,(R Z7076 u80 80),Z2715,Z2715⟩,⟨Z3784,Z7805,Z3784,Z3784⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z90 1) 4),(R (R Z4177 u22 22) u86 86),(R u4 (R u1 Z90 1) 4),(R u4 (R u1 Z90 1) 4)⟩,⟨Z1158,Z5319,Z1158,Z1158⟩,⟨Z2154,Z6426,Z2154,Z2154⟩,⟨(R u121 Z2945 121),(R (R Z7369 u64 64) u128 128),(R u121 Z2945 121),(R u121 Z2945 121)⟩⟩,⟨⟨(R u4 Z335 4),Z4482,(R u4 Z335 4),(R u4 Z335 4)⟩,⟨Z1358,(R Z5669 u106 106),Z1358,Z1358⟩,⟨(R Z2321 u61 61),Z6678,(R Z2321 u61 61),(R Z2321 u61 61)⟩,⟨Z3337,(R Z7520 u92 92),Z3337,Z3337⟩⟩,⟨⟨(R u68 Z581 68),(R Z4665 u48 48),(R u68 Z581 68),(R u68 Z581 68)⟩,⟨(R u65 Z1689 65),(R Z5817 u48 48),(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨Z2607,Z6895,Z2607,Z2607⟩,⟨Z3596,(R Z7707 u92 92),Z3596,Z3596⟩⟩,⟨⟨(R Z887 u22 22),(R (R (R Z5153 u22 22) u86 86) u106 106),(R Z887 u22 22),(R Z887 u22 22)⟩,⟨Z1939,Z6154,Z1939,Z1939⟩,⟨(R u117 Z2742 117),(R Z7123 u92 92),(R u117 Z2742 117),(R u117 Z2742 117)⟩,⟨Z3830,(R (R Z7831 u64 64) u128 128),Z3830,Z3830⟩⟩⟩,⟨⟨⟨(R u4 Z153 4),Z4221,(R u4 Z153 4),(R u4 Z153 4)⟩,⟨Z1182,(R Z5390 u48 48),Z1182,Z1182⟩,⟨Z2214,(R Z6494 u92 92),Z2214,Z2214⟩,⟨(R u57 Z3013 57),(R (R (R Z7410 u64 64) u80 80) u128 128),(R u57 Z3013 57),(R u57 Z3013 57)⟩⟩,⟨⟨(R Z384 u80 80),(R Z4557 u106 106),(R Z384 u80 80),(R Z384 u80 80)⟩,⟨Z1404,Z5693,Z1404,Z1404⟩,⟨(R u78 Z2378 78),Z6732,(R u78 Z2378 78),(R u78 Z2378 78)⟩,⟨Z3417,(R (R Z7565 u64 64) u128 128),Z3417,Z3417⟩⟩,⟨⟨(R u78 Z685 78),Z4704,(R u78 Z685 78),(R u78 Z685 78)⟩,⟨(R Z1762 u106 106),(R Z5848 u48 48),(R Z1762 u106 106),(R Z1762 u106 106)⟩,⟨Z2661,(R (R (R Z6945 u64 64) u80 80) u128 128),Z2661,Z2661⟩,⟨Z3690,(R (R (R Z7731 u64 64) u92 92) u128 128),Z3690,Z3690⟩⟩,⟨⟨Z941,(R (R (R Z5173 u22 22) u48 48) u86 86),Z941,Z941⟩,⟨Z1975,Z6224,Z1975,Z1975⟩,⟨(R u117 Z2780 117),(R (R Z7157 u64 64) u128 128),(R u117 Z2780 117),(R u117 Z2780 117)⟩,Z3875⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),(R (R Z4125 u22 22) u86 86),(R u1 Z13 1),(R u1 Z13 1)⟩,⟨(R u4 Z984 4),Z5220,(R u4 Z984 4),(R u4 Z984 4)⟩,⟨Z2072,(R Z6326 u80 80),Z2072,Z2072⟩,⟨Z2901,(R (R Z7237 u64 64) u128 128),Z2901,Z2901⟩⟩,⟨⟨(R u1 Z176 1),Z4296,(R u1 Z176 1),(R u1 Z176 1)⟩,⟨(R Z1282 u93 93),Z5452,(R Z1282 u93 93),(R Z1282 u93 93)⟩,⟨Z2242,(R (R Z6565 u64 64) u128 128),Z2242,Z2242⟩,⟨(R Z3102 u92 92),(R (R (R Z7460 u64 64) u80 80) u128 128),(R Z3102 u92 92),(R Z3102 u92 92)⟩⟩,⟨⟨(R Z466 u14 14),Z4592,(R Z466 u14 14),(R Z466 u14 14)⟩,⟨(R (R u29 Z1473 29) u61 61),(R Z5766 u106 106),(R (R u29 Z1473 29) u61 61),(R (R u29 Z1473 29) u61 61)⟩,⟨Z2482,Z6823,Z2482,Z2482⟩,⟨Z3495,(R (R Z7629 u64 64) u128 128),Z3495,Z3495⟩⟩,⟨⟨(R u79 Z748 79),(R (R Z5080 u22 22) u86 86),(R u79 Z748 79),(R u79 Z748 79)⟩,⟨(R u4 Z1833 4),Z6018,(R u4 Z1833 4),(R u4 Z1833 4)⟩,⟨Z2696,(R (R Z7033 u64 64) u128 128),Z2696,Z2696⟩,⟨Z3738,(R (R Z7786 u64 64) u128 128),Z3738,Z3738⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),(R (R (R Z4162 u22 22) u48 48) u86 86),(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R u117 Z1065 117),Z5287,(R u117 Z1065 117),(R u117 Z1065 117)⟩,⟨(R u121 Z2121 121),Z6378,(R u121 Z2121 121),(R u121 Z2121 121)⟩,⟨(R u121 Z2932 121),(R Z7295 u80 80),(R u121 Z2932 121),(R u121 Z2932 121)⟩⟩,⟨⟨(R (R Z249 u14 14) u22 22),(R Z4344 u48 48),(R (R Z249 u14 14) u22 22),(R (R Z249 u14 14) u22 22)⟩,⟨Z1334,(R Z5488 u48 48),Z1334,Z1334⟩,⟨(R Z2292 u106 106),Z6634,(R Z2292 u106 106),(R Z2292 u106 106)⟩,⟨Z3209,Z7499,Z3209,Z3209⟩⟩,⟨⟨Z546,Z4628,Z546,Z546⟩,⟨(R u79 Z1596 79),Z5790,(R u79 Z1596 79),(R u79 Z1596 79)⟩,⟨(R u121 (R u117 Z2551 117) 121),Z6865,(R u121 (R u117 Z2551 117) 121),(R u121 (R u117 Z2551 117) 121)⟩,⟨Z3575,(R (R Z7681 u64 64) u128 128),Z3575,Z3575⟩⟩,⟨⟨Z811,(R (R Z5129 u22 22) u86 86),Z811,Z811⟩,⟨(R u53 (R u39 Z1874 39) 53),(R (R Z6098 u64 64) u128 128),(R u53 (R u39 Z1874 39) 53),(R u53 (R u39 Z1874 39) 53)⟩,⟨(R u53 Z2722 53),Z7087,(R u53 Z2722 53),(R u53 Z2722 53)⟩,⟨Z3793,(R (R Z7811 u64 64) u128 128),Z3793,Z3793⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z116 65) 68),(R (R Z4183 u22 22) u86 86),(R u68 (R u65 Z116 65) 68),(R u68 (R u65 Z116 65) 68)⟩,⟨Z1163,(R Z5353 u106 106),Z1163,Z1163⟩,⟨(R Z2161 u58 58),Z6440,(R Z2161 u58 58),(R Z2161 u58 58)⟩,⟨(R u121 Z2977 121),Z7388,(R u121 Z2977 121),(R u121 Z2977 121)⟩⟩,⟨⟨(R u4 Z345 4),Z4489,(R u4 Z345 4),(R u4 Z345 4)⟩,⟨Z1381,Z5676,Z1381,Z1381⟩,⟨Z2344,Z6694,Z2344,Z2344⟩,⟨Z3353,Z7537,Z3353,Z3353⟩⟩,⟨⟨(R u29 Z618 29),Z4674,(R u29 Z618 29),(R u29 Z618 29)⟩,⟨(R u65 Z1700 65),Z5823,(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨Z2611,Z6904,Z2611,Z2611⟩,⟨Z3620,(R Z7714 u92 92),Z3620,Z3620⟩⟩,⟨⟨(R Z911 u86 86),(R (R (R Z5158 u22 22) u48 48) u86 86),(R Z911 u86 86),(R Z911 u86 86)⟩,⟨Z1948,(R (R Z6168 u64 64) u128 128),Z1948,Z1948⟩,⟨(R u117 Z2747 117),(R (R Z7136 u64 64) u128 128),(R u117 Z2747 117),(R u117 Z2747 117)⟩,⟨Z3839,(R (R Z7839 u64 64) u128 128),Z3839,Z3839⟩⟩⟩,⟨⟨⟨(R u68 Z160 68),Z4230,(R u68 Z160 68),(R u68 Z160 68)⟩,⟨(R (R Z1208 u22 22) u32 32),(R Z5398 u48 48),(R (R Z1208 u22 22) u32 32),(R (R Z1208 u22 22) u32 32)⟩,⟨Z2219,(R Z6508 u92 92),Z2219,Z2219⟩,⟨(R u121 Z3028 121),(R Z7420 u80 80),(R u121 Z3028 121),(R u121 Z3028 121)⟩⟩,⟨⟨(R u1 Z395 1),(R Z4565 u106 106),(R u1 Z395 1),(R u1 Z395 1)⟩,⟨(R Z1417 u32 32),Z5698,(R Z1417 u32 32),(R Z1417 u32 32)⟩,⟨Z2388,Z6743,Z2388,Z2388⟩,⟨Z3424,(R (R Z7577 u64 64) u128 128),Z3424,Z3424⟩⟩,⟨⟨(R u78 Z695 78),Z4722,(R u78 Z695 78),(R u78 Z695 78)⟩,⟨(R u39 Z1770 39),Z5864,(R u39 Z1770 39),(R u39 Z1770 39)⟩,⟨Z2666,Z6964,Z2666,Z2666⟩,⟨Z3707,Z7745,Z3707,Z3707⟩⟩,⟨⟨Z952,(R (R Z5178 u22 22) u86 86),Z952,Z952⟩,⟨(R u39 Z1984 39),Z6242,(R u39 Z1984 39),(R u39 Z1984 39)⟩,⟨(R u117 Z2785 117),Z7167,(R u117 Z2785 117),(R u117 Z2785 117)⟩,Z3879⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R (R Z4142 u22 22) u86 86),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u4 Z990 4),Z5254,(R u4 Z990 4),(R u4 Z990 4)⟩,⟨(R Z2078 u103 103),(R Z6340 u80 80),(R Z2078 u103 103),(R Z2078 u103 103)⟩,⟨Z2908,(R (R Z7256 u64 64) u128 128),Z2908,Z2908⟩⟩,⟨⟨(R u1 Z186 1),Z4305,(R u1 Z186 1),(R u1 Z186 1)⟩,⟨Z1299,(R Z5471 u106 106),Z1299,Z1299⟩,⟨(R Z2267 u48 48),Z6581,(R Z2267 u48 48),(R Z2267 u48 48)⟩,⟨(R u121 (R u117 Z3148 117) 121),(R (R (R Z7467 u64 64) u80 80) u128 128),(R u121 (R u117 Z3148 117) 121),(R u121 (R u117 Z3148 117) 121)⟩⟩,⟨⟨(R Z490 u106 106),Z4598,(R Z490 u106 106),(R Z490 u106 106)⟩,⟨(R u96 (R u78 Z1538 78) 96),(R (R Z5772 u48 48) u106 106),(R u96 (R u78 Z1538 78) 96),(R u96 (R u78 Z1538 78) 96)⟩,⟨(R Z2502 u80 80),(R Z6833 u92 92),(R Z2502 u80 80),(R Z2502 u80 80)⟩,⟨Z3503,(R Z7639 u92 92),Z3503,Z3503⟩⟩,⟨⟨(R (R u79 Z752 79) u80 80),(R (R Z5085 u22 22) u86 86),(R (R u79 Z752 79) u80 80),(R (R u79 Z752 79) u80 80)⟩,⟨(R u4 Z1838 4),(R (R Z6028 u64 64) u128 128),(R u4 Z1838 4),(R u4 Z1838 4)⟩,⟨Z2703,(R Z7042 u92 92),Z2703,Z2703⟩,⟨Z3756,Z7791,Z3756,Z3756⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z38 1) 4),(R (R Z4167 u22 22) u86 86),(R u4 (R u1 Z38 1) 4),(R u4 (R u1 Z38 1) 4)⟩,⟨Z1137,(R Z5294 u48 48),Z1137,Z1137⟩,⟨(R u121 Z2128 121),Z6394,(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨(R u121 Z2936 121),Z7328,(R u121 Z2936 121),(R u121 Z2936 121)⟩⟩,⟨⟨(R u78 Z269 78),Z4358,(R u78 Z269 78),(R u78 Z269 78)⟩,⟨(R Z1338 u92 92),Z5500,(R Z1338 u92 92),(R Z1338 u92 92)⟩,⟨Z2296,(R (R Z6650 u64 64) u128 128),Z2296,Z2296⟩,⟨(R (R u63 (R (R Z3235 u55 55) u61 61) 63) u64 64),Z7506,(R (R u63 (R (R Z3235 u55 55) u61 61) 63) u64 64),(R (R u63 (R (R Z3235 u55 55) u61 61) 63) u64 64)⟩⟩,⟨⟨(R u4 Z555 4),Z4638,(R u4 Z555 4),(R u4 Z555 4)⟩,⟨(R (R u96 (R (R Z1655 u80 80) u92 92) 96) u128 128),Z5794,(R (R u96 (R (R Z1655 u80 80) u92 92) 96) u128 128),(R (R u96 (R (R Z1655 u80 80) u92 92) 96) u128 128)⟩,⟨(R Z2582 u58 58),Z6874,(R Z2582 u58 58),(R Z2582 u58 58)⟩,⟨Z3583,(R (R Z7687 u64 64) u128 128),Z3583,Z3583⟩⟩,⟨⟨(R u65 Z840 65),(R (R Z5134 u22 22) u86 86),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R u117 Z1903 117),Z6118,(R u117 Z1903 117),(R u117 Z1903 117)⟩,⟨(R u53 Z2732 53),Z7101,(R u53 Z2732 53),(R u53 Z2732 53)⟩,⟨Z3801,(R (R Z7817 u64 64) u128 128),Z3801,Z3801⟩⟩⟩,⟨⟨⟨(R u4 Z145 4),Z4196,(R u4 Z145 4),(R u4 Z145 4)⟩,⟨Z1172,Z5361,Z1172,Z1172⟩,⟨Z2198,(R Z6450 u92 92),Z2198,Z2198⟩,⟨Z2999,(R (R Z7397 u64 64) u128 128),Z2999,Z2999⟩⟩,⟨⟨(R u4 Z352 4),Z4498,(R u4 Z352 4),(R u4 Z352 4)⟩,⟨(R Z1389 u92 92),Z5682,(R Z1389 u92 92),(R Z1389 u92 92)⟩,⟨Z2348,(R (R Z6705 u64 64) u128 128),Z2348,Z2348⟩,⟨Z3373,Z7548,Z3373,Z3373⟩⟩,⟨⟨(R u79 (R u78 Z627 78) 79),Z4682,(R u79 (R u78 Z627 78) 79),(R u79 (R u78 Z627 78) 79)⟩,⟨Z1729,Z5830,Z1729,Z1729⟩,⟨(R Z2635 u55 55),Z6928,(R Z2635 u55 55),(R Z2635 u55 55)⟩,⟨Z3639,(R Z7720 u92 92),Z3639,Z3639⟩⟩,⟨⟨(R Z916 u86 86),(R (R Z5163 u22 22) u86 86),(R Z916 u86 86),(R Z916 u86 86)⟩,⟨Z1963,Z6182,Z1963,Z1963⟩,⟨(R u117 Z2752 117),Z7142,(R u117 Z2752 117),(R u117 Z2752 117)⟩,⟨Z3859,(R (R Z7845 u64 64) u128 128),Z3859,Z3859⟩⟩⟩,⟨⟨⟨(R u68 Z164 68),Z4238,(R u68 Z164 68),(R u68 Z164 68)⟩,⟨(R u96 Z1226 96),Z5404,(R u96 Z1226 96),(R u96 Z1226 96)⟩,⟨Z2223,(R Z6522 u92 92),Z2223,Z2223⟩,⟨(R u121 Z3041 121),(R Z7431 u80 80),(R u121 Z3041 121),(R u121 Z3041 121)⟩⟩,⟨⟨(R u65 Z415 65),(R Z4570 u106 106),(R u65 Z415 65),(R u65 Z415 65)⟩,⟨(R u29 Z1448 29),Z5703,(R u29 Z1448 29),(R u29 Z1448 29)⟩,⟨(R Z2395 u106 106),(R (R Z6763 u64 64) u128 128),(R Z2395 u106 106),(R Z2395 u106 106)⟩,⟨Z3430,(R (R (R Z7587 u64 64) u92 92) u128 128),Z3430,Z3430⟩⟩,⟨⟨(R (R u78 Z699 78) u80 80),(R (R Z5061 u22 22) u86 86),(R (R u78 Z699 78) u80 80),(R (R u78 Z699 78) u80 80)⟩,⟨Z1805,Z5958,Z1805,Z1805⟩,⟨Z2677,(R (R Z6981 u64 64) u128 128),Z2677,Z2677⟩,⟨Z3713,Z7756,Z3713,Z3713⟩⟩,⟨⟨Z961,(R (R Z5185 u22 22) u86 86),Z961,Z961⟩,⟨Z2030,Z6274,Z2030,Z2030⟩,⟨(R u117 Z2836 117),Z7182,(R u117 Z2836 117),(R u117 Z2836 117)⟩,Z3883⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R (R (R Z4151 u22 22) u86 86) u106 106),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u68 Z1008 68),(R Z5269 u106 106),(R u68 Z1008 68),(R u68 Z1008 68)⟩,⟨Z2082,(R (R (R Z6348 u64 64) u80 80) u128 128),Z2082,Z2082⟩,⟨(R u57 Z2920 57),Z7274,(R u57 Z2920 57),(R u57 Z2920 57)⟩⟩,⟨⟨(R u65 Z208 65),(R Z4331 u106 106),(R u65 Z208 65),(R u65 Z208 65)⟩,⟨(R Z1310 u58 58),Z5477,(R Z1310 u58 58),(R Z1310 u58 58)⟩,⟨Z2275,(R (R Z6597 u64 64) u128 128),Z2275,Z2275⟩,⟨(R (R (R Z3181 u58 58) u61 61) u64 64),(R (R (R Z7478 u64 64) u80 80) u128 128),(R (R (R Z3181 u58 58) u61 61) u64 64),(R (R (R Z3181 u58 58) u61 61) u64 64)⟩⟩,⟨⟨Z517,Z4608,Z517,Z517⟩,⟨Z1553,(R Z5777 u106 106),Z1553,Z1553⟩,⟨(R (R Z2506 u80 80) u128 128),(R (R Z6847 u64 64) u128 128),(R (R Z2506 u80 80) u128 128),(R (R Z2506 u80 80) u128 128)⟩,⟨Z3547,(R (R Z7651 u64 64) u128 128),Z3547,Z3547⟩⟩,⟨⟨(R (R u79 Z756 79) u80 80),(R (R Z5093 u22 22) u86 86),(R (R u79 Z756 79) u80 80),(R (R u79 Z756 79) u80 80)⟩,⟨(R u68 Z1854 68),Z6052,(R u68 Z1854 68),(R u68 Z1854 68)⟩,⟨Z2709,(R Z7070 u80 80),Z2709,Z2709⟩,⟨Z3778,Z7797,Z3778,Z3778⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z64 65) 68),(R (R Z4172 u22 22) u86 86),(R u68 (R u65 Z64 65) 68),(R u68 (R u65 Z64 65) 68)⟩,⟨(R Z1153 u55 55),Z5301,(R Z1153 u55 55),(R Z1153 u55 55)⟩,⟨Z2140,Z6410,Z2140,Z2140⟩,⟨(R u121 Z2941 121),(R Z7349 u92 92),(R u121 Z2941 121),(R u121 Z2941 121)⟩⟩,⟨⟨(R u79 Z315 79),(R Z4473 u106 106),(R u79 Z315 79),(R u79 Z315 79)⟩,⟨Z1346,(R (R Z5665 u48 48) u106 106),Z1346,Z1346⟩,⟨(R Z2316 u61 61),(R (R Z6670 u64 64) u128 128),(R Z2316 u61 61),(R Z2316 u61 61)⟩,⟨Z3323,(R Z7512 u92 92),Z3323,Z3323⟩⟩,⟨⟨(R u4 Z563 4),Z4644,(R u4 Z563 4),(R u4 Z563 4)⟩,⟨Z1659,Z5805,Z1659,Z1659⟩,⟨Z2600,(R (R Z6882 u64 64) u128 128),Z2600,Z2600⟩,⟨Z3591,(R Z7702 u92 92),Z3591,Z3591⟩⟩,⟨⟨(R u65 Z851 65),(R (R (R Z5149 u22 22) u86 86) u106 106),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨(R u117 Z1917 117),Z6140,(R u117 Z1917 117),(R u117 Z1917 117)⟩,⟨(R u117 Z2738 117),(R (R Z7117 u64 64) u128 128),(R u117 Z2738 117),(R u117 Z2738 117)⟩,⟨Z3826,(R (R Z7826 u64 64) u128 128),Z3826,Z3826⟩⟩⟩,⟨⟨⟨(R u4 Z149 4),(R Z4216 u106 106),(R u4 Z149 4),(R u4 Z149 4)⟩,⟨Z1177,Z5382,Z1177,Z1177⟩,⟨Z2207,Z6486,Z2207,Z2207⟩,⟨(R u57 Z3003 57),(R Z7405 u80 80),(R u57 Z3003 57),(R u57 Z3003 57)⟩⟩,⟨⟨(R u68 Z367 68),Z4507,(R u68 Z367 68),(R u68 Z367 68)⟩,⟨Z1393,(R Z5687 u48 48),Z1393,Z1393⟩,⟨Z2365,(R Z6716 u80 80),Z2365,Z2365⟩,⟨Z3385,(R (R Z7556 u64 64) u128 128),Z3385,Z3385⟩⟩,⟨⟨(R u79 Z638 79),Z4688,(R u79 Z638 79),(R u79 Z638 79)⟩,⟨Z1744,(R Z5839 u48 48),Z1744,Z1744⟩,⟨Z2649,(R (R Z6935 u80 80) u92 92),Z2649,Z2649⟩,⟨Z3675,(R Z7727 u92 92),Z3675,Z3675⟩⟩,⟨⟨Z928,(R (R Z5168 u22 22) u86 86),Z928,Z928⟩,⟨Z1971,Z6210,Z1971,Z1971⟩,⟨(R u53 Z2756 53),Z7149,(R u53 Z2756 53),(R u53 Z2756 53)⟩,⟨Z3866,(R (R Z7851 u64 64) u128 128),Z3866,Z3866⟩⟩⟩,⟨⟨⟨(R u68 Z168 68),Z4248,(R u68 Z168 68),(R u68 Z168 68)⟩,⟨(R u57 Z1239 57),Z5409,(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨Z2233,(R (R (R Z6530 u64 64) u92 92) u128 128),Z2233,Z2233⟩,⟨(R (R Z3073 u58 58) u64 64),(R (R Z7438 u80 80) u92 92),(R (R Z3073 u58 58) u64 64),(R (R Z3073 u58 58) u64 64)⟩⟩,⟨⟨(R u65 Z424 65),(R Z4577 u106 106),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R u29 Z1455 29),(R Z5756 u106 106),(R u29 Z1455 29),(R u29 Z1455 29)⟩,⟨(R u63 (R u39 Z2415 39) 63),(R Z6785 u80 80),(R u63 (R u39 Z2415 39) 63),(R u63 (R u39 Z2415 39) 63)⟩,⟨Z3469,Z7602,Z3469,Z3469⟩⟩,⟨⟨(R u78 Z703 78),(R (R (R Z5066 u22 22) u48 48) u86 86),(R u78 Z703 78),(R u78 Z703 78)⟩,⟨(R Z1816 u103 103),Z5974,(R Z1816 u103 103),(R Z1816 u103 103)⟩,⟨Z2684,Z7009,Z2684,Z2684⟩,⟨Z3725,(R (R Z7765 u64 64) u128 128),Z3725,Z3725⟩⟩,⟨⟨Z968,Z5196,Z968,Z968⟩,⟨(R u39 Z2040 39),(R Z6294 u80 80),(R u39 Z2040 39),(R u39 Z2040 39)⟩,⟨(R (R Z2880 u55 55) u64 64),(R Z7193 u80 80),(R (R Z2880 u55 55) u64 64),(R (R Z2880 u55 55) u64 64)⟩,Z3906⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3966,(R u1 Z8 1),(R u1 Z8 1)⟩,⟨(R u4 Z978 4),Z5214,(R u4 Z978 4),(R u4 Z978 4)⟩,⟨Z2068,(R Z6313 u80 80),Z2068,Z2068⟩,⟨Z2895,Z7220,Z2895,Z2895⟩⟩,⟨⟨(R u68 Z173 68),Z4289,(R u68 Z173 68),(R u68 Z173 68)⟩,⟨(R u121 Z1271 121),(R Z5447 u48 48),(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨Z2239,Z6550,Z2239,Z2239⟩,⟨(R Z3099 u128 128),(R Z7450 u80 80),(R Z3099 u128 128),(R Z3099 u128 128)⟩⟩,⟨⟨(R Z461 u14 14),(R Z4583 u106 106),(R Z461 u14 14),(R Z461 u14 14)⟩,⟨(R (R u29 Z1470 29) u61 61),(R Z5763 u106 106),(R (R u29 Z1470 29) u61 61),(R (R u29 Z1470 29) u61 61)⟩,⟨(R u79 Z2440 79),Z6803,(R u79 Z2440 79),(R u79 Z2440 79)⟩,⟨Z3489,(R (R Z7622 u64 64) u128 128),Z3489,Z3489⟩⟩,⟨⟨(R u79 Z745 79),(R (R Z5076 u22 22) u86 86),(R u79 Z745 79),(R u79 Z745 79)⟩,⟨(R u4 Z1827 4),Z6002,(R u4 Z1827 4),(R u4 Z1827 4)⟩,⟨Z2693,(R (R Z7026 u64 64) u128 128),Z2693,Z2693⟩,⟨Z3733,Z7773,Z3733,Z3733⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),(R (R Z4158 u22 22) u86 86),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R u53 (R u29 Z1041 29) 53),(R Z5278 u48 48),(R u53 (R u29 Z1041 29) 53),(R u53 (R u29 Z1041 29) 53)⟩,⟨(R u57 Z2097 57),Z6370,(R u57 Z2097 57),(R u57 Z2097 57)⟩,⟨(R (R (R u57 Z2929 57) u58 58) u61 61),(R (R Z7289 u64 64) u128 128),(R (R (R u57 Z2929 57) u58 58) u61 61),(R (R (R u57 Z2929 57) u58 58) u61 61)⟩⟩,⟨⟨(R u65 Z219 65),Z4338,(R u65 Z219 65),(R u65 Z219 65)⟩,⟨Z1320,Z5484,Z1320,Z1320⟩,⟨(R Z2289 u106 106),(R (R Z6626 u64 64) u128 128),(R Z2289 u106 106),(R Z2289 u106 106)⟩,⟨(R Z3206 u128 128),(R (R (R Z7487 u64 64) u80 80) u128 128),(R Z3206 u128 128),(R Z3206 u128 128)⟩⟩,⟨⟨(R u79 Z532 79),(R Z4624 u48 48),(R u79 Z532 79),(R u79 Z532 79)⟩,⟨(R u96 Z1584 96),(R Z5784 u106 106),(R u96 Z1584 96),(R u96 Z1584 96)⟩,⟨(R u121 (R u117 Z2538 117) 121),Z6859,(R u121 (R u117 Z2538 117) 121),(R u121 (R u117 Z2538 117) 121)⟩,⟨Z3566,(R (R Z7672 u64 64) u128 128),Z3566,Z3566⟩⟩,⟨⟨(R (R (R (R Z782 u14 14) u15 15) u32 32) u48 48),(R (R Z5099 u22 22) u86 86),(R (R (R (R Z782 u14 14) u15 15) u32 32) u48 48),(R (R (R (R Z782 u14 14) u15 15) u32 32) u48 48)⟩,⟨(R u68 Z1863 68),Z6090,(R u68 Z1863 68),(R u68 Z1863 68)⟩,⟨Z2716,(R Z7078 u80 80),Z2716,Z2716⟩,⟨Z3786,Z7806,Z3786,Z3786⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z91 1) 4),(R (R Z4178 u22 22) u86 86),(R u4 (R u1 Z91 1) 4),(R u4 (R u1 Z91 1) 4)⟩,⟨Z1160,(R Z5320 u48 48),Z1160,Z1160⟩,⟨(R Z2157 u58 58),Z6430,(R Z2157 u58 58),(R Z2157 u58 58)⟩,⟨(R u121 Z2973 121),Z7379,(R u121 Z2973 121),(R u121 Z2973 121)⟩⟩,⟨⟨(R u4 Z339 4),Z4484,(R u4 Z339 4),(R u4 Z339 4)⟩,⟨Z1363,(R Z5670 u106 106),Z1363,Z1363⟩,⟨Z2323,Z6682,Z2323,Z2323⟩,⟨Z3341,(R (R (R Z7521 u64 64) u92 92) u128 128),Z3341,Z3341⟩⟩,⟨⟨(R u68 Z587 68),(R Z4666 u48 48),(R u68 Z587 68),(R u68 Z587 68)⟩,⟨(R u65 Z1692 65),(R Z5818 u48 48),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨Z2608,Z6898,Z2608,Z2608⟩,⟨Z3599,(R Z7708 u92 92),Z3599,Z3599⟩⟩,⟨⟨Z888,(R (R (R Z5154 u22 22) u86 86) u106 106),Z888,Z888⟩,⟨Z1942,Z6158,Z1942,Z1942⟩,⟨(R u117 Z2743 117),(R Z7124 u92 92),(R u117 Z2743 117),(R u117 Z2743 117)⟩,⟨Z3833,(R (R Z7832 u64 64) u128 128),Z3833,Z3833⟩⟩⟩,⟨⟨⟨(R u4 Z154 4),Z4222,(R u4 Z154 4),(R u4 Z154 4)⟩,⟨Z1189,Z5393,Z1189,Z1189⟩,⟨Z2215,(R Z6498 u92 92),Z2215,Z2215⟩,⟨(R u57 Z3014 57),(R Z7414 u80 80),(R u57 Z3014 57),(R u57 Z3014 57)⟩⟩,⟨⟨Z387,(R (R Z4562 u48 48) u106 106),Z387,Z387⟩,⟨Z1409,Z5694,Z1409,Z1409⟩,⟨Z2382,(R Z6733 u80 80),Z2382,Z2382⟩,⟨Z3418,(R (R Z7566 u64 64) u128 128),Z3418,Z3418⟩⟩,⟨⟨(R u78 Z686 78),Z4713,(R u78 Z686 78),(R u78 Z686 78)⟩,⟨(R Z1763 u106 106),Z5855,(R Z1763 u106 106),(R Z1763 u106 106)⟩,⟨Z2662,Z6952,Z2662,Z2662⟩,⟨Z3691,(R (R (R Z7732 u64 64) u92 92) u128 128),Z3691,Z3691⟩⟩,⟨⟨Z942,(R (R (R Z5174 u22 22) u48 48) u86 86),Z942,Z942⟩,⟨Z1976,Z6226,Z1976,Z1976⟩,⟨(R u117 Z2781 117),Z7159,(R u117 Z2781 117),(R u117 Z2781 117)⟩,Z3876⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),(R (R Z4126 u22 22) u86 86),(R u1 Z14 1),(R u1 Z14 1)⟩,⟨(R u4 Z986 4),(R Z5248 u106 106),(R u4 Z986 4),(R u4 Z986 4)⟩,⟨Z2073,(R Z6330 u80 80),Z2073,Z2073⟩,⟨Z2904,(R Z7242 u92 92),Z2904,Z2904⟩⟩,⟨⟨(R u1 Z180 1),Z4298,(R u1 Z180 1),(R u1 Z180 1)⟩,⟨Z1288,(R Z5465 u106 106),Z1288,Z1288⟩,⟨Z2245,(R (R Z6568 u64 64) u128 128),Z2245,Z2245⟩,⟨(R (R Z3103 u92 92) u128 128),(R Z7462 u80 80),(R (R Z3103 u92 92) u128 128),(R (R Z3103 u92 92) u128 128)⟩⟩,⟨⟨(R u78 Z467 78),(R Z4595 u48 48),(R u78 Z467 78),(R u78 Z467 78)⟩,⟨Z1500,(R (R Z5768 u48 48) u106 106),Z1500,Z1500⟩,⟨Z2485,Z6825,Z2485,Z2485⟩,⟨Z3498,(R (R Z7631 u64 64) u128 128),Z3498,Z3498⟩⟩,⟨⟨(R u79 Z749 79),(R (R (R Z5081 u22 22) u48 48) u86 86),(R u79 Z749 79),(R u79 Z749 79)⟩,⟨(R u4 Z1834 4),Z6020,(R u4 Z1834 4),(R u4 Z1834 4)⟩,⟨Z2697,(R (R Z7035 u64 64) u128 128),Z2697,Z2697⟩,⟨Z3739,Z7787,Z3739,Z3739⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),(R (R (R Z4164 u22 22) u48 48) u86 86),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R (R Z1070 u86 86) u93 93),Z5289,(R (R Z1070 u86 86) u93 93),(R (R Z1070 u86 86) u93 93)⟩,⟨(R u121 Z2123 121),Z6382,(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨(R u121 Z2933 121),(R (R (R Z7306 u64 64) u80 80) u128 128),(R u121 Z2933 121),(R u121 Z2933 121)⟩⟩,⟨⟨(R Z250 u14 14),Z4345,(R Z250 u14 14),(R Z250 u14 14)⟩,⟨(R Z1335 u92 92),(R Z5490 u48 48),(R Z1335 u92 92),(R Z1335 u92 92)⟩,⟨Z2293,Z6638,Z2293,Z2293⟩,⟨(R (R u63 (R (R Z3232 u55 55) u61 61) 63) u64 64),(R (R Z7500 u64 64) u128 128),(R (R u63 (R (R Z3232 u55 55) u61 61) 63) u64 64),(R (R u63 (R (R Z3232 u55 55) u61 61) 63) u64 64)⟩⟩,⟨⟨(R u4 Z548 4),Z4630,(R u4 Z548 4),(R u4 Z548 4)⟩,⟨(R u96 Z1634 96),Z5791,(R u96 Z1634 96),(R u96 Z1634 96)⟩,⟨Z2560,(R (R Z6868 u64 64) u128 128),Z2560,Z2560⟩,⟨Z3577,Z7682,Z3577,Z3577⟩⟩,⟨⟨(R u1 Z814 1),(R (R Z5130 u22 22) u86 86),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R u53 Z1879 53),(R (R Z6100 u64 64) u128 128),(R u53 Z1879 53),(R u53 Z1879 53)⟩,⟨(R u53 Z2724 53),Z7091,(R u53 Z2724 53),(R u53 Z2724 53)⟩,⟨Z3795,Z7812,Z3795,Z3795⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z117 65) 68),(R (R Z4184 u22 22) u86 86),(R u68 (R u65 Z117 65) 68),(R u68 (R u65 Z117 65) 68)⟩,⟨Z1165,Z5355,Z1165,Z1165⟩,⟨Z2189,Z6442,Z2189,Z2189⟩,⟨(R u121 Z2979 121),(R (R Z7391 u64 64) u128 128),(R u121 Z2979 121),(R u121 Z2979 121)⟩⟩,⟨⟨(R u4 Z346 4),Z4491,(R u4 Z346 4),(R u4 Z346 4)⟩,⟨Z1384,Z5678,Z1384,Z1384⟩,⟨Z2345,(R (R Z6697 u64 64) u128 128),Z2345,Z2345⟩,⟨Z3355,(R (R Z7538 u64 64) u128 128),Z3355,Z3355⟩⟩,⟨⟨(R u29 Z619 29),Z4676,(R u29 Z619 29),(R u29 Z619 29)⟩,⟨Z1706,Z5825,Z1706,Z1706⟩,⟨Z2613,Z6910,Z2613,Z2613⟩,⟨Z3633,(R Z7715 u92 92),Z3633,Z3633⟩⟩,⟨⟨(R Z913 u86 86),(R (R Z5159 u22 22) u86 86),(R Z913 u86 86),(R Z913 u86 86)⟩,⟨Z1949,Z6170,Z1949,Z1949⟩,⟨(R u117 Z2748 117),Z7137,(R u117 Z2748 117),(R u117 Z2748 117)⟩,⟨Z3840,(R (R Z7841 u64 64) u128 128),Z3840,Z3840⟩⟩⟩,⟨⟨⟨(R u68 Z161 68),Z4232,(R u68 Z161 68),(R u68 Z161 68)⟩,⟨(R u96 Z1213 96),(R Z5399 u48 48),(R u96 Z1213 96),(R u96 Z1213 96)⟩,⟨Z2220,(R Z6510 u92 92),Z2220,Z2220⟩,⟨(R u121 Z3029 121),(R (R (R Z7422 u64 64) u80 80) u128 128),(R u121 Z3029 121),(R u121 Z3029 121)⟩⟩,⟨⟨(R u1 Z398 1),(R Z4566 u106 106),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨Z1418,Z5699,Z1418,Z1418⟩,⟨(R u78 Z2389 78),Z6745,(R u78 Z2389 78),(R u78 Z2389 78)⟩,⟨Z3425,(R Z7582 u92 92),Z3425,Z3425⟩⟩,⟨⟨(R u78 Z696 78),Z4724,(R u78 Z696 78),(R u78 Z696 78)⟩,⟨(R u39 Z1782 39),Z5866,(R u39 Z1782 39),(R u39 Z1782 39)⟩,⟨Z2667,(R (R Z6970 u64 64) u128 128),Z2667,Z2667⟩,⟨Z3708,(R (R Z7747 u64 64) u128 128),Z3708,Z3708⟩⟩,⟨⟨Z954,(R (R Z5179 u22 22) u86 86),Z954,Z954⟩,⟨(R u39 Z1986 39),Z6254,(R u39 Z1986 39),(R u39 Z1986 39)⟩,⟨(R u117 Z2787 117),(R (R Z7169 u64 64) u128 128),(R u117 Z2787 117),(R u117 Z2787 117)⟩,Z3880⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R (R Z4144 u22 22) u86 86),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u68 Z999 68),Z5255,(R u68 Z999 68),(R u68 Z999 68)⟩,⟨(R Z2079 u103 103),(R Z6342 u80 80),(R Z2079 u103 103),(R Z2079 u103 103)⟩,⟨(R Z2909 u128 128),Z7261,(R Z2909 u128 128),(R Z2909 u128 128)⟩⟩,⟨⟨(R u65 Z202 65),Z4322,(R u65 Z202 65),(R u65 Z202 65)⟩,⟨Z1300,Z5473,Z1300,Z1300⟩,⟨(R Z2268 u48 48),Z6585,(R Z2268 u48 48),(R Z2268 u48 48)⟩,⟨Z3158,(R (R (R Z7473 u64 64) u80 80) u128 128),Z3158,Z3158⟩⟩,⟨⟨Z493,Z4599,Z493,Z493⟩,⟨(R u96 Z1539 96),(R Z5774 u106 106),(R u96 Z1539 96),(R u96 Z1539 96)⟩,⟨(R (R Z2503 u80 80) u128 128),(R Z6835 u92 92),(R (R Z2503 u80 80) u128 128),(R (R Z2503 u80 80) u128 128)⟩,⟨Z3505,(R Z7640 u92 92),Z3505,Z3505⟩⟩,⟨⟨(R (R u79 Z753 79) u80 80),(R (R Z5086 u22 22) u86 86),(R (R u79 Z753 79) u80 80),(R (R u79 Z753 79) u80 80)⟩,⟨(R u68 Z1848 68),Z6036,(R u68 Z1848 68),(R u68 Z1848 68)⟩,⟨Z2704,(R (R Z7052 u64 64) u128 128),Z2704,Z2704⟩,⟨Z3763,(R (R Z7793 u64 64) u128 128),Z3763,Z3763⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z39 1) 4),(R (R Z4168 u22 22) u86 86),(R u4 (R u1 Z39 1) 4),(R u4 (R u1 Z39 1) 4)⟩,⟨Z1143,(R Z5296 u48 48),Z1143,Z1143⟩,⟨(R Z2131 u106 106),(R (R Z6398 u64 64) u128 128),(R Z2131 u106 106),(R Z2131 u106 106)⟩,⟨(R u121 Z2937 121),(R (R Z7331 u64 64) u128 128),(R u121 Z2937 121),(R u121 Z2937 121)⟩⟩,⟨⟨(R Z277 u86 86),Z4361,(R Z277 u86 86),(R Z277 u86 86)⟩,⟨Z1339,Z5501,Z1339,Z1339⟩,⟨Z2299,(R (R Z6652 u64 64) u128 128),Z2299,Z2299⟩,⟨(R u63 (R (R Z3237 u55 55) u61 61) 63),Z7508,(R u63 (R (R Z3237 u55 55) u61 61) 63),(R u63 (R (R Z3237 u55 55) u61 61) 63)⟩⟩,⟨⟨(R u4 Z557 4),Z4640,(R u4 Z557 4),(R u4 Z557 4)⟩,⟨(R (R u96 (R Z1656 u80 80) 96) u128 128),(R Z5796 u48 48),(R (R u96 (R Z1656 u80 80) 96) u128 128),(R (R u96 (R Z1656 u80 80) 96) u128 128)⟩,⟨Z2583,(R (R Z6877 u64 64) u128 128),Z2583,Z2583⟩,⟨Z3585,(R Z7694 u92 92),Z3585,Z3585⟩⟩,⟨⟨(R u65 Z843 65),(R (R Z5135 u22 22) u86 86),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R u117 Z1905 117),(R Z6126 u92 92),(R u117 Z1905 117),(R u117 Z1905 117)⟩,⟨(R u53 Z2735 53),(R (R Z7106 u64 64) u128 128),(R u53 Z2735 53),(R u53 Z2735 53)⟩,⟨Z3803,Z7819,Z3803,Z3803⟩⟩⟩,⟨⟨⟨(R u4 Z146 4),Z4206,(R u4 Z146 4),(R u4 Z146 4)⟩,⟨Z1174,(R Z5373 u106 106),Z1174,Z1174⟩,⟨Z2200,Z6468,Z2200,Z2200⟩,⟨(R u63 (R u57 Z3000 57) 63),(R (R Z7400 u80 80) u92 92),(R u63 (R u57 Z3000 57) 63),(R u63 (R u57 Z3000 57) 63)⟩⟩,⟨⟨(R u4 Z353 4),Z4502,(R u4 Z353 4),(R u4 Z353 4)⟩,⟨(R Z1390 u92 92),Z5683,(R Z1390 u92 92),(R Z1390 u92 92)⟩,⟨Z2353,(R (R Z6706 u64 64) u128 128),Z2353,Z2353⟩,⟨Z3375,(R (R Z7551 u64 64) u128 128),Z3375,Z3375⟩⟩,⟨⟨(R u79 (R u78 Z629 78) 79),Z4683,(R u79 (R u78 Z629 78) 79),(R u79 (R u78 Z629 78) 79)⟩,⟨Z1734,Z5833,Z1734,Z1734⟩,⟨(R Z2639 u55 55),(R (R Z6931 u64 64) u128 128),(R Z2639 u55 55),(R Z2639 u55 55)⟩,⟨Z3641,(R (R (R Z7722 u64 64) u92 92) u128 128),Z3641,Z3641⟩⟩,⟨⟨Z917,(R (R (R Z5165 u22 22) u48 48) u86 86),Z917,Z917⟩,⟨Z1965,(R Z6190 u92 92),Z1965,Z1965⟩,⟨Z2753,Z7143,Z2753,Z2753⟩,⟨Z3860,(R (R Z7847 u64 64) u128 128),Z3860,Z3860⟩⟩⟩,⟨⟨⟨(R u68 Z165 68),Z4240,(R u68 Z165 68),(R u68 Z165 68)⟩,⟨(R u96 Z1228 96),Z5405,(R u96 Z1228 96),(R u96 Z1228 96)⟩,⟨Z2224,(R Z6524 u92 92),Z2224,Z2224⟩,⟨(R Z3050 u127 127),(R (R (R Z7433 u64 64) u80 80) u128 128),(R Z3050 u127 127),(R Z3050 u127 127)⟩⟩,⟨⟨(R u65 Z418 65),(R Z4572 u106 106),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R u29 Z1449 29),Z5705,(R u29 Z1449 29),(R u29 Z1449 29)⟩,⟨Z2401,Z6773,Z2401,Z2401⟩,⟨Z3441,Z7594,Z3441,Z3441⟩⟩,⟨⟨(R (R u78 Z700 78) u80 80),(R (R (R Z5063 u22 22) u86 86) u106 106),(R (R u78 Z700 78) u80 80),(R (R u78 Z700 78) u80 80)⟩,⟨(R Z1813 u103 103),Z5962,(R Z1813 u103 103),(R Z1813 u103 103)⟩,⟨Z2679,(R Z6989 u92 92),Z2679,Z2679⟩,⟨Z3718,(R (R Z7758 u64 64) u128 128),Z3718,Z3718⟩⟩,⟨⟨Z964,(R (R Z5187 u22 22) u86 86),Z964,Z964⟩,⟨(R u39 Z2031 39),(R (R Z6289 u64 64) u128 128),(R u39 Z2031 39),(R u39 Z2031 39)⟩,⟨(R u117 Z2845 117),Z7184,(R u117 Z2845 117),(R u117 Z2845 117)⟩,Z3884⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R (R (R Z4152 u22 22) u86 86) u106 106),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R u68 Z1012 68),(R (R Z5270 u48 48) u106 106),(R u68 Z1012 68),(R u68 Z1012 68)⟩,⟨Z2083,Z6350,Z2083,Z2083⟩,⟨(R u57 Z2921 57),(R (R Z7277 u64 64) u128 128),(R u57 Z2921 57),(R u57 Z2921 57)⟩⟩,⟨⟨(R u65 Z212 65),(R Z4332 u106 106),(R u65 Z212 65),(R u65 Z212 65)⟩,⟨(R Z1311 u58 58),Z5479,(R Z1311 u58 58),(R Z1311 u58 58)⟩,⟨Z2276,(R (R Z6598 u64 64) u128 128),Z2276,Z2276⟩,⟨(R (R Z3182 u61 61) u64 64),(R Z7479 u80 80),(R (R Z3182 u61 61) u64 64),(R (R Z3182 u61 61) u64 64)⟩⟩,⟨⟨(R Z518 u15 15),Z4612,(R Z518 u15 15),(R Z518 u15 15)⟩,⟨(R u29 Z1564 29),(R Z5779 u106 106),(R u29 Z1564 29),(R u29 Z1564 29)⟩,⟨(R u57 (R u53 Z2512 53) 57),Z6850,(R u57 (R u53 Z2512 53) 57),(R u57 (R u53 Z2512 53) 57)⟩,⟨Z3548,(R (R Z7659 u64 64) u128 128),Z3548,Z3548⟩⟩,⟨⟨(R u79 Z757 79),(R (R Z5094 u22 22) u86 86),(R u79 Z757 79),(R u79 Z757 79)⟩,⟨(R u68 Z1857 68),Z6074,(R u68 Z1857 68),(R u68 Z1857 68)⟩,⟨Z2710,(R (R Z7071 u80 80) u92 92),Z2710,Z2710⟩,⟨Z3780,Z7799,Z3780,Z3780⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z65 65) 68),(R (R Z4173 u22 22) u86 86),(R u68 (R u65 Z65 65) 68),(R u68 (R u65 Z65 65) 68)⟩,⟨(R Z1154 u55 55),Z5310,(R Z1154 u55 55),(R Z1154 u55 55)⟩,⟨Z2147,Z6414,Z2147,Z2147⟩,⟨(R u121 Z2942 121),(R (R (R Z7352 u64 64) u92 92) u128 128),(R u121 Z2942 121),(R u121 Z2942 121)⟩⟩,⟨⟨(R u79 Z321 79),(R Z4476 u106 106),(R u79 Z321 79),(R u79 Z321 79)⟩,⟨Z1347,(R Z5666 u106 106),Z1347,Z1347⟩,⟨(R Z2318 u61 61),(R (R Z6672 u64 64) u128 128),(R Z2318 u61 61),(R Z2318 u61 61)⟩,⟨Z3325,(R Z7513 u92 92),Z3325,Z3325⟩⟩,⟨⟨(R u4 Z564 4),(R Z4650 u48 48),(R u4 Z564 4),(R u4 Z564 4)⟩,⟨(R u1 Z1663 1),Z5809,(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨Z2601,(R (R Z6883 u64 64) u128 128),Z2601,Z2601⟩,⟨Z3593,(R Z7703 u92 92),Z3593,Z3593⟩⟩,⟨⟨Z859,(R (R (R (R Z5150 u22 22) u48 48) u86 86) u106 106),Z859,Z859⟩,⟨Z1924,Z6142,Z1924,Z1924⟩,⟨(R u117 Z2739 117),(R Z7120 u92 92),(R u117 Z2739 117),(R u117 Z2739 117)⟩,⟨Z3827,Z7827,Z3827,Z3827⟩⟩⟩,⟨⟨⟨(R u4 Z150 4),Z4217,(R u4 Z150 4),(R u4 Z150 4)⟩,⟨Z1178,(R Z5383 u48 48),Z1178,Z1178⟩,⟨Z2208,(R (R Z6489 u64 64) u128 128),Z2208,Z2208⟩,⟨(R u63 (R u57 Z3010 57) 63),(R Z7407 u80 80),(R u63 (R u57 Z3010 57) 63),(R u63 (R u57 Z3010 57) 63)⟩⟩,⟨⟨(R u68 Z372 68),Z4508,(R u68 Z372 68),(R u68 Z372 68)⟩,⟨Z1396,(R Z5688 u48 48),Z1396,Z1396⟩,⟨(R (R Z2370 u14 14) u48 48),Z6719,(R (R Z2370 u14 14) u48 48),(R (R Z2370 u14 14) u48 48)⟩,⟨Z3412,Z7561,Z3412,Z3412⟩⟩,⟨⟨(R u79 Z640 79),Z4696,(R u79 Z640 79),(R u79 Z640 79)⟩,⟨Z1750,(R Z5841 u48 48),Z1750,Z1750⟩,⟨Z2658,(R Z6940 u80 80),Z2658,Z2658⟩,⟨Z3677,(R Z7728 u92 92),Z3677,Z3677⟩⟩,⟨⟨Z935,(R (R Z5169 u22 22) u86 86),Z935,Z935⟩,⟨Z1972,Z6214,Z1972,Z1972⟩,⟨(R u53 Z2758 53),(R (R Z7151 u64 64) u128 128),(R u53 Z2758 53),(R u53 Z2758 53)⟩,⟨Z3868,(R (R Z7852 u64 64) u128 128),Z3868,Z3868⟩⟩⟩,⟨⟨⟨(R u68 Z169 68),Z4266,(R u68 Z169 68),(R u68 Z169 68)⟩,⟨(R u57 (R u29 Z1242 29) 57),Z5412,(R u57 (R u29 Z1242 29) 57),(R u57 (R u29 Z1242 29) 57)⟩,⟨Z2235,(R (R (R Z6532 u64 64) u92 92) u128 128),Z2235,Z2235⟩,⟨(R (R Z3074 u58 58) u64 64),(R (R Z7440 u80 80) u92 92),(R (R Z3074 u58 58) u64 64),(R (R Z3074 u58 58) u64 64)⟩⟩,⟨⟨(R u65 Z427 65),(R Z4579 u106 106),(R u65 Z427 65),(R u65 Z427 65)⟩,⟨(R u29 Z1458 29),(R Z5757 u106 106),(R u29 Z1458 29),(R u29 Z1458 29)⟩,⟨(R u63 (R u39 Z2418 39) 63),(R Z6787 u80 80),(R u63 (R u39 Z2418 39) 63),(R u63 (R u39 Z2418 39) 63)⟩,⟨Z3470,Z7605,Z3470,Z3470⟩⟩,⟨⟨(R (R u78 Z704 78) u80 80),(R (R Z5067 u22 22) u86 86),(R (R u78 Z704 78) u80 80),(R (R u78 Z704 78) u80 80)⟩,⟨(R Z1817 u103 103),Z5978,(R Z1817 u103 103),(R Z1817 u103 103)⟩,⟨Z2688,(R (R Z7015 u64 64) u128 128),Z2688,Z2688⟩,⟨Z3726,(R (R Z7767 u64 64) u128 128),Z3726,Z3726⟩⟩,⟨⟨Z969,(R Z5198 u106 106),Z969,Z969⟩,⟨Z2042,(R Z6298 u80 80),Z2042,Z2042⟩,⟨(R (R Z2881 u55 55) u64 64),(R Z7198 u80 80),(R (R Z2881 u55 55) u64 64),(R (R Z2881 u55 55) u64 64)⟩,Z3910⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p29530 ok29530)
