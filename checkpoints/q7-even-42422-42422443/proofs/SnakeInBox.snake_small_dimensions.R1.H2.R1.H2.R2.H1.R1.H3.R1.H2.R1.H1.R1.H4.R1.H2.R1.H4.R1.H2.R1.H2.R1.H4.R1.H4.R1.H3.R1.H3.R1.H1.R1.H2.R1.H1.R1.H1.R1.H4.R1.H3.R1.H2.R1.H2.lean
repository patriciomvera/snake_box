import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H4_R1_H3_R1_H2_R1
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
private def s21604 : Store4 := (node (node (node (node (node (node (lf 548869) (lf 126452897808486) (lf 548869) (lf 548869)) (node (lf 3959775243) (lf 139646433361998) (lf 3959775243) (lf 3959775243)) (node (lf 118761350267028) (lf 96767358402586) (lf 118761350267028) (lf 118761350267028)) (lf 3195149)) (node (node (lf 10403029131) (lf 139646433083420) (lf 10403029131) (lf 10403029131)) (node (lf 33538661720085) (lf 1022405086409916438) (lf 33538661720085) (lf 33538661720085)) (node (lf 123710025179297) (lf 127554489745446) (lf 123710025179297) (lf 123710025179297)) (lf 3293511)) (node (node (lf 1237015) (lf 1008905279020384308) (lf 1237015) (lf 1237015)) (node (lf 12685090993) (lf 1022431477910601798) (lf 12685090993) (lf 12685090993)) (node (lf 614443) (lf 14899871824) (lf 614443) (lf 614443)) (lf 3539325)) (node (node (lf 53328528777241) (lf 1035953265466703926) (lf 53328528777241) (lf 53328528777241)) (node (lf 1663051) (lf 8560136005003482988558) (lf 1663051) (lf 1663051)) (lf 2056419) (lf 123154362794038))) (node (node (node (lf 1597579) (lf 1008901980485435420) (lf 1597579) (lf 1597579)) (node (lf 846773498378748044) (lf 1035951067114553440) (lf 846773498378748044) (lf 846773498378748044)) (node (lf 122609976533143) (lf 7674593220167616217120) (lf 122609976533143) (lf 122609976533143)) (lf 3227927)) (node (node (lf 96216999387275) (lf 126451354222620) (lf 96216999387275) (lf 96216999387275)) (node (lf 846777897163456660) (lf 1022413883174158368) (lf 846777897163456660) (lf 846777897163456660)) (node (lf 64328477483077) (lf 14899609648) (lf 64328477483077) (lf 64328477483077)) (lf 3227993)) (node (node (lf 5972893717) (lf 963869282075787316) (lf 5972893717) (lf 5972893717)) (node (lf 1613893) (lf 127558584352872) (lf 1613893) (lf 1613893)) (lf 1941613) (lf 102258473926661)) (node (node (lf 12013854883) (lf 963872580610670650) (lf 12013854883) (lf 12013854883)) (node (lf 130306155323533) (lf 84672327663636) (lf 130306155323533) (lf 130306155323533)) (lf 2089207) (lf 1035930175722176517))) (node (node (node (lf 581639) (lf 1144013269854748700) (lf 581639) (lf 581639)) (node (lf 97318524510351) (lf 1022401787203895308) (lf 97318524510351) (lf 97318524510351)) (node (lf 1777879) (lf 127554087092256) (lf 1777879) (lf 1777879)) (lf 3227941)) (node (node (lf 11879456911) (lf 7527109347266800336942) (lf 11879456911) (lf 11879456911)) (node (lf 1531963) (lf 124809335046180) (lf 1531963) (lf 1531963)) (node (lf 131407277777095) (lf 12616974396) (lf 131407277777095) (lf 131407277777095)) (lf 3359079)) (node (node (lf 3959660571) (lf 9371972909123995729972) (lf 3959660571) (lf 3959660571)) (node (lf 98531217785703672605851654) (lf 990895281510252556) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (lf 7584210991) (lf 139646432673797)) (node (node (lf 88859811120685952419553286) (lf 9371954898024021098554) (lf 88859811120685952419553286) (lf 88859811120685952419553286)) (node (lf 62127843434569) (lf 8560226080294565445652) (lf 62127843434569) (lf 62127843434569)) (lf 2089211) (lf 1144026464464650316))) (node (node (node (lf 1646727) (lf 102262098051100) (lf 1646727) (lf 1646727)) (node (lf 1450153) (lf 1022431474152505358) (lf 1450153) (lf 1450153)) (node (lf 138553499295948) (lf 999895885439959078) (lf 138553499295948) (lf 138553499295948)) (lf 3359035)) (node (node (lf 14161191059) (lf 1135002771931119662) (lf 14161191059) (lf 14161191059)) (node (lf 33539064504349) (lf 15235153968) (lf 33539064504349) (lf 33539064504349)) (node (lf 13282160193960214593576) (lf 122059749982270) (lf 13282160193960214593576) (lf 13282160193960214593576)) (lf 3359091)) (node (node (lf 10478020865789331144716) (lf 117653516173366) (lf 10478020865789331144716) (lf 10478020865789331144716)) (node (lf 5436416069) (lf 7674584203072756809742) (lf 5436416069) (lf 5436416069)) (lf 13577312605488242360368) (lf 98964972617780)) (node (node (lf 7046766629) (lf 1035940071998275660) (lf 7046766629) (lf 7046766629)) (node (lf 712787) (lf 10066837526) (lf 712787) (lf 712787)) (lf 140204511772910) (lf 117656670568534)))) (node (node (node (node (lf 286739) (lf 139646433361925) (lf 286739) (lf 286739)) (node (lf 1400971) (lf 9298167937122211463254) (lf 1400971) (lf 1400971)) (node (lf 48934106587159) (lf 999902481704517658) (lf 48934106587159) (lf 48934106587159)) (lf 3211535)) (node (node (lf 11476885643) (lf 117655261069340) (lf 11476885643) (lf 11476885643)) (node (lf 101716973740197) (lf 1022431474689376278) (lf 101716973740197) (lf 101716973740197)) (node (lf 123709890896033) (lf 999902483180912688) (lf 123709890896033) (lf 123709890896033)) (lf 3457357)) (node (node (lf 84023517546404981246148614) (lf 1144013269854765108) (lf 84023517546404981246148614) (lf 84023517546404981246148614)) (node (lf 103366442483872) (lf 1022435876628267088) (lf 103366442483872) (lf 103366442483872)) (node (lf 2056429) (lf 15571058792) (lf 2056429) (lf 2056429)) (lf 3441023)) (node (node (lf 1297089471455658008) (lf 1135033558256894006) (lf 1297089471455658008) (lf 1297089471455658008)) (node (lf 13758980291) (lf 1044913185855356942) (lf 13758980291) (lf 13758980291)) (lf 1728691) (lf 138546787041285))) (node (node (node (lf 7158066364012550996100) (lf 1135002771930857500) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 1062952877562298508) (lf 1144037459111051360) (lf 1062952877562298508) (lf 1062952877562298508)) (node (lf 8191327264458147414166) (lf 990895282852429856) (lf 8191327264458147414166) (lf 8191327264458147414166)) (lf 3162395)) (node (node (lf 1140973581) (lf 139646433361948) (lf 1140973581) (lf 1140973581)) (node (lf 34638307680279) (lf 1022431475360464928) (lf 34638307680279) (lf 34638307680279)) (node (lf 107598678076771388835266596) (lf 120958627594296) (lf 107598678076771388835266596) (lf 107598678076771388835266596)) (lf 3391835)) (node (node (lf 10268893333) (lf 1135006070466002996) (lf 10268893333) (lf 10268893333)) (node (lf 11953940561512800755716) (lf 999877191997177868) (lf 11953940561512800755716) (lf 11953940561512800755716)) (lf 8389501029) (lf 9060335644)) (node (node (lf 10773348921001831055364) (lf 102262098214970) (lf 10773348921001831055364) (lf 10773348921001831055364)) (node (lf 8707800064226900869260) (lf 7674593213570546450452) (lf 8707800064226900869260) (lf 8707800064226900869260)) (lf 17114783959) (lf 102263641997370))) (node (node (node (lf 1630343) (lf 117653515976732) (lf 1630343) (lf 1630343)) (node (lf 1071953480082866342) (lf 1022418279878557708) (lf 1071953480082866342) (lf 1071953480082866342)) (node (lf 15101272265) (lf 999895885305741348) (lf 15101272265) (lf 15101272265)) (lf 3227943)) (node (node (lf 14026940557) (lf 8412553062806469427246) (lf 14026940557) (lf 14026940557)) (node (lf 11584834534455804051498) (lf 1022413883576811558) (lf 11584834534455804051498) (lf 11584834534455804051498)) (node (lf 135805189808295) (lf 8560226102284798001212) (lf 135805189808295) (lf 135805189808295)) (lf 3506535)) (node (node (lf 12550627467) (lf 1144013269855240244) (lf 12550627467) (lf 12550627467)) (node (lf 127008023060679) (lf 108861046964236) (lf 127008023060679) (lf 127008023060679)) (lf 8523735119) (lf 95666571755566)) (node (node (lf 783718705347707014) (lf 9371972912422530613306) (lf 783718705347707014) (lf 783718705347707014)) (node (lf 62128917192721) (lf 14899380244) (lf 62128917192721) (lf 62128917192721)) (lf 1711436585663037500) (lf 125353251864654))) (node (node (node (lf 1253521) (lf 963882476215304220) (lf 1253521) (lf 1253521)) (node (lf 3959857203) (lf 1022405086275698708) (lf 3959857203) (lf 3959857203)) (node (lf 17114587351) (lf 103365233573926) (lf 17114587351) (lf 17114587351)) (lf 3506491)) (node (node (lf 12013756563) (lf 9298122879135705120814) (lf 12013756563) (lf 12013756563)) (node (lf 12685107381) (lf 15235219512) (lf 12685107381) (lf 12685107381)) (node (lf 15638241481) (lf 1802302) (lf 15638241481) (lf 15638241481)) (lf 3506547)) (node (node (lf 10805764239) (lf 138546787237942) (lf 10805764239) (lf 10805764239)) (node (lf 7047094345) (lf 990883187016384526) (lf 7047094345) (lf 7047094345)) (lf 958547) (lf 1035926879268028468)) (node (node (lf 11342766245) (lf 117655261069390) (lf 11342766245) (lf 11342766245)) (node (lf 14430134467) (lf 108861718052886) (lf 14430134467) (lf 14430134467)) (lf 3195139) (lf 1144031962022789206)))) (node (node (node (node (lf 1204357) (lf 1144052852273938437) (lf 1204357) (lf 1204357)) (node (lf 12550758563) (lf 9298194958719975735382) (lf 12550758563) (lf 12550758563)) (node (lf 12618104419007622332438) (lf 990906277566218266) (lf 12618104419007622332438) (lf 12618104419007622332438)) (lf 3178773)) (node (node (lf 81000833945388945089052676) (lf 1035951066443415580) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 103916265447589) (lf 1022405086678351898) (lf 103916265447589) (lf 103916265447589)) (node (lf 1013431976446263456) (lf 122057602351152) (lf 1013431976446263456) (lf 1013431976446263456)) (lf 3457359)) (node (node (lf 963853893275631750) (lf 8486340042399976734772) (lf 963853893275631750) (lf 963853893275631750)) (node (lf 12349472928) (lf 13959454800) (lf 12349472928) (lf 12349472928)) (lf 2056431) (lf 95666437472284)) (node (node (lf 1319057) (lf 918836583800078394) (lf 1319057) (lf 1319057)) (node (lf 12249124497688531386436) (lf 990906276760911886) (lf 12249124497688531386436) (lf 12249124497688531386436)) (lf 7852564533) (lf 139646903238710))) (node (node (node (lf 565253) (lf 918833285130780700) (lf 565253) (lf 565253)) (node (lf 26941189349391) (lf 9372081021903331885156) (lf 26941189349391) (lf 26941189349391)) (node (lf 1777753) (lf 7674728328156437577760) (lf 1777753) (lf 1777753)) (lf 3440925)) (node (node (lf 2214731789) (lf 7896017207143898185774) (lf 2214731789) (lf 2214731789)) (node (lf 1515577) (lf 1044959918857977888) (lf 1515577) (lf 1515577)) (node (lf 1062977070778040484) (lf 7674737348549831868472) (lf 1062977070778040484) (lf 1062977070778040484)) (lf 3539291)) (node (node (lf 10805780629) (lf 963869283820683316) (lf 10805780629) (lf 10805780629)) (node (lf 13758963909) (lf 990876589812301836) (lf 13758963909) (lf 13758963909)) (lf 1941733) (lf 125353251864604)) (node (node (lf 15369314469) (lf 8486466146488078221370) (lf 15369314469) (lf 15369314469)) (node (lf 44535523106831) (lf 999895884231999508) (lf 44535523106831) (lf 44535523106831)) (lf 16577667257) (lf 1144016568994218042))) (node (node (node (lf 335889) (lf 7516635164) (lf 335889) (lf 335889)) (node (lf 1071952929991475342) (lf 124809469067276) (lf 1071952929991475342) (lf 1071952929991475342)) (node (lf 1777817) (lf 936838887815757860) (lf 1777817) (lf 1777817)) (lf 3244337)) (node (node (lf 7674638256168252850316) (lf 9371783754641110941742) (lf 7674638256168252850316) (lf 7674638256168252850316)) (node (lf 11584834533905444192282) (lf 1022435873809694758) (lf 11584834533905444192282) (lf 11584834533905444192282)) (node (lf 9076870067985174806694) (lf 14765490236) (lf 9076870067985174806694) (lf 9076870067985174806694)) (lf 3457387)) (node (node (lf 33537319477275) (lf 963872580610506806) (lf 33537319477275) (lf 33537319477275)) (node (lf 8486466154191170060422) (lf 14899314700) (lf 8486466154191170060422) (lf 8486466154191170060422)) (lf 16040911023) (lf 1008901983103090734)) (node (node (lf 1035923583015338118) (lf 1135009369001164858) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 123709085556881) (lf 7674593214670058078230) (lf 123709085556881) (lf 123709085556881)) (lf 139105000063196) (lf 8926396494))) (node (node (node (lf 1646745) (lf 1135019264605519900) (lf 1646745) (lf 1646745)) (node (lf 12148170899) (lf 1022420479438716948) (lf 12148170899) (lf 12148170899)) (node (lf 193520556769360) (lf 7674728331454972461094) (lf 193520556769360) (lf 193520556769360)) (lf 3547567)) (node (node (lf 29139004497941) (lf 9298167915131978907694) (lf 29139004497941) (lf 29139004497941)) (node (lf 1548469) (lf 15235252284) (lf 1548469) (lf 1548469)) (node (lf 893027) (lf 999913479639531588) (lf 893027) (lf 893027)) (lf 3187075)) (node (node (lf 14966546575) (lf 1035945568885194806) (lf 14966546575) (lf 14966546575)) (node (lf 14564270279) (lf 990888684574605326) (lf 14564270279) (lf 14564270279)) (lf 974899) (lf 1135006071204577332)) (node (node (lf 11879653541) (lf 123152819290190) (lf 11879653541) (lf 11879653541)) (node (lf 14564352149) (lf 14765178902) (lf 14564352149) (lf 14564352149)) (lf 3514795) (lf 123152819290117)))) (node (node (node (node (lf 1204359) (lf 837765192095219740) (lf 1204359) (lf 1204359)) (node (lf 15906250917) (lf 9372081014206750490710) (lf 15906250917) (lf 15906250917)) (node (lf 122609976631495) (lf 127553684439066) (lf 122609976631495) (lf 122609976631495)) (lf 3293461)) (node (node (lf 918813498284261508) (lf 1035953265466703900) (lf 918813498284261508) (lf 918813498284261508)) (node (lf 846777897163571364) (lf 1022435873004388378) (lf 846777897163571364) (lf 846777897163571364)) (node (lf 1876195) (lf 990906279042613296) (lf 1876195) (lf 1876195)) (lf 3473751)) (node (node (lf 3825410071) (lf 918833285265195060) (lf 3825410071) (lf 3825410071)) (node (lf 13356277955) (lf 1044959922616074328) (lf 13356277955) (lf 13356277955)) (lf 1859755) (lf 98965106622492)) (node (node (lf 2617548835) (lf 8486421110491804434490) (lf 2617548835) (lf 2617548835)) (node (lf 130306155323589) (lf 7674521155976508391444) (lf 130306155323589) (lf 130306155323589)) (lf 8523800631) (lf 963872583764852794))) (node (node (node (lf 1613957) (lf 1026919677798285340) (lf 1613957) (lf 1613957)) (node (lf 34637770743823) (lf 1144052852273938544) (lf 34637770743823) (lf 34637770743823)) (node (lf 1549287205854838808) (lf 8560226086891635212320) (lf 1549287205854838808) (lf 1549287205854838808)) (lf 3244321)) (node (node (lf 5436088337) (lf 810743597954924590) (lf 5436088337) (lf 5436088337)) (node (lf 12416622761) (lf 1022420480512458788) (lf 12416622761) (lf 12416622761)) (node (lf 57731273252903) (lf 14765457464) (lf 57731273252903) (lf 57731273252903)) (lf 3490145)) (node (node (lf 14563942553) (lf 1008905280094470196) (lf 14563942553) (lf 14563942553)) (node (lf 8412634141899923931268) (lf 87970325725196) (lf 8412634141899923931268) (lf 8412634141899923931268)) (lf 1957999) (lf 138546786828293)) (node (node (lf 56628540203047) (lf 8412724206189379584058) (lf 56628540203047) (lf 56628540203047)) (node (lf 12322920480632667160590) (lf 120956211675156) (lf 12322920480632667160590) (lf 12322920480632667160590)) (lf 16510550200) (lf 1026932874152804428))) (node (node (node (lf 79791760605869320014184452) (lf 102259816349724) (lf 79791760605869320014184452) (lf 79791760605869320014184452)) (node (lf 1369155862660448272) (lf 1022401787338113038) (lf 1369155862660448272) (lf 1369155862660448272)) (node (lf 190221015138330) (lf 14765293604) (lf 190221015138330) (lf 190221015138330)) (lf 3424567)) (node (node (lf 1812127763) (lf 963865983540903982) (lf 1812127763) (lf 1812127763)) (node (lf 1126003273486385306) (lf 15235072038) (lf 1126003273486385306) (lf 1126003273486385306)) (node (lf 62129454243881) (lf 13153894462) (lf 62129454243881) (lf 62129454243881)) (lf 3408241)) (node (node (lf 18143888187405) (lf 102262098051126) (lf 18143888187405) (lf 18143888187405)) (node (lf 4899528773) (lf 7305586271203111387150) (lf 4899528773) (lf 4899528773)) (lf 62129454063665) (lf 1135002772535476270)) (node (node (lf 3825541159) (lf 112157702864972) (lf 3825541159) (lf 3825541159)) (node (lf 123159329734800) (lf 7674674279463350894614) (lf 123159329734800) (lf 123159329734800)) (lf 1720444884563640382) (lf 139646903238734))) (node (node (node (lf 1006739467) (lf 125351037091868) (lf 1006739467) (lf 1006739467)) (node (lf 1482805) (lf 124809469132820) (lf 1482805) (lf 1482805)) (node (lf 123710025212121) (lf 990906278371524646) (lf 123710025212121) (lf 123710025212121)) (lf 3293509)) (node (node (lf 10182836931263069331460) (lf 1135002771931398190) (lf 10182836931263069331460) (lf 10182836931263069331460)) (node (lf 69823216705591) (lf 15235514430) (lf 69823216705591) (lf 69823216705591)) (node (lf 909387) (lf 14899789894) (lf 909387) (lf 909387)) (lf 3416479)) (node (node (lf 122056529363086) (lf 1035951066443415606) (lf 122056529363086) (lf 122056529363086)) (node (lf 15638012101) (lf 7674674275065304383502) (lf 15638012101) (lf 15638012101)) (lf 13651122103079349665842) (lf 102263641554998)) (node (node (lf 15637815465) (lf 126451354222670) (lf 15637815465) (lf 15637815465)) (node (lf 14564237461) (lf 87971265249306) (lf 14564237461) (lf 14564237461)) (lf 3227913) (lf 1135030260460388448))))) (node (node (node (node (node (lf 155659) (lf 1135033558861054054) (lf 155659) (lf 155659)) (node (lf 1433771) (lf 1144052852273938510) (lf 1433771) (lf 1433771)) (node (lf 120960373522580) (lf 7674674281662374150170) (lf 120960373522580) (lf 120960373522580)) (lf 3244301)) (node (node (lf 11476770955) (lf 1008923970718318620) (lf 11476770955) (lf 11476770955)) (node (lf 93091568025198314593337364) (lf 1022407285433204758) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 123710025113761) (lf 7674674293757002055728) (lf 123710025113761) (lf 123710025113761)) (lf 3342663)) (node (node (lf 47832447000599) (lf 1035926877187260468) (lf 47832447000599) (lf 47832447000599)) (node (lf 12685090977) (lf 1022435875957178438) (lf 12685090977) (lf 12685090977)) (node (lf 13355938164704931299370) (lf 127557308317776) (lf 13355938164704931299370) (lf 13355938164704931299370)) (lf 3359103)) (node (node (lf 53328528777233) (lf 1135032458745249846) (lf 53328528777233) (lf 53328528777233)) (node (lf 5302231115) (lf 103363622961166) (lf 5302231115) (lf 5302231115)) (lf 2056371) (lf 125353251864630))) (node (node (node (lf 1335443) (lf 1026916379263352860) (lf 1335443) (lf 1335443)) (node (lf 1062952877965000868) (lf 9298194964217533874272) (lf 1062952877965000868) (lf 1062952877965000868)) (node (lf 135804653068439) (lf 91270202834976) (lf 135804653068439) (lf 135804653068439)) (lf 3277079)) (node (node (lf 11745239183) (lf 1135033558256893980) (lf 11745239183) (lf 11745239183)) (node (lf 34638441930791) (lf 1022420480244023328) (lf 34638441930791) (lf 34638441930791)) (node (lf 57731139018789) (lf 127555160834096) (lf 57731139018789) (lf 57731139018789)) (lf 3277145)) (node (node (lf 3825475609) (lf 1008905279020580916) (lf 3825475609) (lf 3825475609)) (node (lf 11953832472922519257092) (lf 1818723) (lf 11953832472922519257092) (lf 11953832472922519257092)) (lf 7584194661) (lf 102263641554972)) (node (node (lf 8338730055520019054755) (lf 1008908577555464250) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 121509793800333) (lf 8560009907512451268628) (lf 121509793800333) (lf 121509793800333)) (lf 2023655) (lf 1035930175722176519))) (node (node (node (lf 1171591) (lf 102258474139676) (lf 1171591) (lf 1171591)) (node (lf 97318524477583) (lf 1022405085738827788) (lf 97318524477583) (lf 97318524477583)) (node (lf 15101272279) (lf 7674593222366639472676) (lf 15101272279) (lf 15101272279)) (lf 3260709)) (node (node (lf 14026940559) (lf 837765193437495342) (lf 14026940559) (lf 14026940559)) (node (lf 34638710399019) (lf 124809469263908) (lf 34638710399019) (lf 34638710399019)) (node (lf 131407277777063) (lf 107764756545596) (lf 131407277777063) (lf 131407277777063)) (lf 3408231)) (node (node (lf 3959644171) (lf 1035926877858742324) (lf 3959644171) (lf 3959644171)) (node (lf 98531217821732469624815622) (lf 103363488743436) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (lf 8523735143) (lf 139646903238684)) (node (node (lf 96218610196643) (lf 8486529196882861523002) (lf 96218610196643) (lf 96218610196643)) (node (lf 62128917192783) (lf 114359142055956) (lf 62128917192783) (lf 62128917192783)) (lf 2056379) (lf 117656804573262))) (node (node (node (lf 1187973) (lf 1135009369000722460) (lf 1187973) (lf 1187973)) (node (lf 1450129) (lf 15234875406) (lf 1450129) (lf 1450129)) (node (lf 140202833862871) (lf 96768163708966) (lf 140202833862871) (lf 140202833862871)) (lf 3391803)) (node (node (lf 10403111059) (lf 8265105211006091182126) (lf 10403111059) (lf 10403111059)) (node (lf 68723570860085) (lf 16845766704) (lf 68723570860085) (lf 68723570860085)) (node (lf 15638257893) (lf 13959299134) (lf 15638257893) (lf 15638257893)) (lf 3391859)) (node (node (lf 10805797015) (lf 123151745400886) (lf 10805797015) (lf 10805797015)) (node (lf 5973286981) (lf 999889286759481358) (lf 5973286981) (lf 5973286981)) (lf 13577312604388730732592) (lf 963869285229969460)) (node (node (lf 3825606697) (lf 1144026463994773580) (lf 3825606697) (lf 3825606697)) (node (lf 1761491) (lf 7305793441184017317910) (lf 1761491) (lf 1761491)) (lf 140204511772894) (lf 117656804786262)))) (node (node (node (node (lf 548883) (lf 139646903238768) (lf 548883) (lf 548883)) (node (lf 11745452195) (lf 9371954913417183887446) (lf 11745452195) (lf 11745452195)) (node (lf 48934106488855) (lf 103364428267546) (lf 48934106488855) (lf 48934106488855)) (lf 3244303)) (node (node (lf 13624369291) (lf 1135024762163740700) (lf 13624369291) (lf 13624369291)) (node (lf 101716973740181) (lf 1022435872735952918) (lf 101716973740181) (lf 101716973740181)) (node (lf 123709622460577) (lf 103365904662576) (lf 123709622460577) (lf 123709622460577)) (lf 3359055)) (node (node (lf 10256777044238889312262) (lf 7527109350565335220276) (lf 10256777044238889312262) (lf 10256777044238889312262)) (node (lf 12617973936) (lf 124809335406672) (lf 12617973936) (lf 12617973936)) (node (lf 1941707) (lf 15571075176) (lf 1941707) (lf 1941707)) (lf 3473791)) (node (node (lf 1297089471455625232) (lf 138546787516470) (lf 1297089471455625232) (lf 1297089471455625232)) (node (lf 13758980235) (lf 9529966606) (lf 13758980235) (lf 13758980235)) (lf 1126035161941164210) (lf 138547391594550))) (node (node (node (lf 106501) (lf 1144009971319816220) (lf 106501) (lf 106501)) (node (lf 1062952877964951692) (lf 9372081019704308629600) (lf 1062952877964951692) (lf 1062952877964951692)) (node (lf 9076798002144061571222) (lf 103364830920736) (lf 9076798002144061571222) (lf 9076798002144061571222)) (lf 3195163)) (node (node (lf 2214731791) (lf 1144052852273938460) (lf 2214731791) (lf 2214731791)) (node (lf 34638307581975) (lf 1022435873407041568) (lf 34638307581975) (lf 34638307581975)) (node (lf 130307766132933) (lf 12348538936) (lf 130307766132933) (lf 130307766132933)) (lf 3440987)) (node (node (lf 10805780631) (lf 1144013269854961716) (lf 10805780631) (lf 10805780631)) (node (lf 13490495683) (lf 78074720927756) (lf 13490495683) (lf 13490495683)) (lf 8389501005) (lf 117656670355484)) (node (node (lf 88255274414891845003001860) (lf 1135009369000886330) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 8707854109071898132620) (lf 91269397528596) (lf 8707854109071898132620) (lf 8707854109071898132620)) (lf 16577781975) (lf 1135009369000722437))) (node (node (node (lf 139271) (lf 123151745204252) (lf 139271) (lf 139271)) (node (lf 8781442908838841073806) (lf 1022425976460066828) (lf 8781442908838841073806) (lf 8781442908838841073806)) (node (lf 1843417) (lf 96768029491236) (lf 1843417) (lf 1843417)) (lf 3260711)) (node (node (lf 11879587985) (lf 8486340039101441851438) (lf 11879587985) (lf 11879587985)) (node (lf 11584834534455804051482) (lf 1022425978204897318) (lf 11584834534455804051482) (lf 11584834534455804051482)) (node (lf 9076870068535266394310) (lf 114361826410556) (lf 9076870068535266394310) (lf 9076870068535266394310)) (lf 3309929)) (node (node (lf 102264984453258) (lf 9372080995515052818484) (lf 102264984453258) (lf 102264984453258)) (node (lf 127008023044291) (lf 990906276626694156) (lf 127008023044291) (lf 127008023044291)) (lf 8523735087) (lf 918829990421299246)) (node (node (lf 8486285992611741450374) (lf 1035930176393625658) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 101553310987325458780586000) (lf 127553281785876) (lf 101553310987325458780586000) (lf 101553310987325458780586000)) (lf 208915598835772) (lf 125353386082382))) (node (node (node (lf 1384593) (lf 1008918473160097820) (lf 1384593) (lf 1384593)) (node (lf 3959873587) (lf 1022407285298987028) (lf 3959873587) (lf 3959873587)) (node (lf 139653010940118) (lf 936839987327385638) (lf 139653010940118) (lf 139653010940118)) (lf 3522875)) (node (node (lf 14161240211) (lf 8412724199592309817390) (lf 14161240211) (lf 14161240211)) (node (lf 1548475) (lf 1022431477239513148) (lf 1548475) (lf 1548475)) (node (lf 15638241449) (lf 1818686) (lf 15638241449) (lf 15638241449)) (lf 3539315)) (node (node (lf 14966595735) (lf 139646433083446) (lf 14966595735) (lf 14966595735)) (node (lf 7047159881) (lf 999890386271125518) (lf 7047159881) (lf 7047159881)) (lf 958515) (lf 98964972896308)) (node (node (lf 11879653543) (lf 1135024762163740750) (lf 11879653543) (lf 11879653543)) (node (lf 14430134419) (lf 990906277297782806) (lf 14430134419) (lf 14430134419)) (lf 3260675) (lf 1144031961552699399)))) (node (node (node (node (lf 1335429) (lf 1144052852743716988) (lf 1335429) (lf 1335429)) (node (lf 12550758539) (lf 9371981935014948159574) (lf 12550758539) (lf 12550758539)) (node (lf 122610110881991) (lf 114359544709146) (lf 122610110881991) (lf 122610110881991)) (lf 3195157)) (node (node (lf 9887797112474236461060) (lf 123152819290140) (lf 9887797112474236461060) (lf 9887797112474236461060)) (node (lf 103916265447573) (lf 1022420479841370138) (lf 103916265447573) (lf 103916265447573)) (node (lf 1013430876934635680) (lf 11811668016) (lf 1013430876934635680) (lf 1013430876934635680)) (lf 3490127)) (node (node (lf 1253401) (lf 837768494254080052) (lf 1253401) (lf 1253401)) (node (lf 103366442483872) (lf 15235416144) (lf 103366442483872) (lf 103366442483872)) (lf 1958091) (lf 95666571690012)) (node (node (lf 1843361) (lf 7896125300132025040954) (lf 1843361) (lf 1843361)) (node (lf 12249124497688531386380) (lf 114358739402766) (lf 12249124497688531386380) (lf 12249124497688531386380)) (lf 2023543) (lf 918836587491065914))) (node (node (node (lf 1155205) (lf 98961281417244) (lf 1155205) (lf 1155205)) (node (lf 34637904994343) (lf 1135033558256975974) (lf 34637904994343) (lf 34637904994343)) (node (lf 53332287348809) (lf 107762877497376) (lf 53332287348809) (lf 53332287348809)) (lf 3522845)) (node (node (lf 3288473613) (lf 8264952088618760306734) (lf 3288473613) (lf 3288473613)) (node (lf 11511025036863824265240) (lf 15235022880) (lf 11511025036863824265240) (lf 11511025036863824265240)) (node (lf 1044961022799544484) (lf 108863999754296) (lf 1044961022799544484) (lf 1044961022799544484)) (lf 3318163)) (node (node (lf 12416393365) (lf 9298122882434240004148) (lf 12416393365) (lf 12416393365)) (node (lf 125907840344261) (lf 84671790792716) (lf 125907840344261) (lf 125907840344261)) (lf 16980484301) (lf 126452897726492)) (node (node (lf 15369412773) (lf 963872582355566650) (lf 15369412773) (lf 15369412773)) (node (lf 12322920481182758551622) (lf 96766955749396) (lf 12322920481182758551622) (lf 12322920481182758551622)) (lf 15638143161) (lf 112159246368844))) (node (node (node (lf 598033) (lf 138546787041308) (lf 598033) (lf 598033)) (node (lf 1450033) (lf 1044959917515800588) (lf 1450033) (lf 1450033)) (node (lf 23220338762) (lf 120957285416996) (lf 23220338762) (lf 23220338762)) (lf 3309873)) (node (node (lf 1204243) (lf 918829986730311726) (lf 1204243) (lf 1204243)) (node (lf 103916399648923) (lf 124809335062566) (lf 103916399648923) (lf 103916399648923)) (node (lf 1908841) (lf 14899707964) (lf 1908841) (lf 1908841)) (lf 3506539)) (node (node (lf 15944730714125) (lf 1008908577555300406) (lf 15944730714125) (lf 15944730714125)) (node (lf 1035945575462789254) (lf 127552744914956) (lf 1035945575462789254) (lf 1035945575462789254)) (lf 17114718383) (lf 1026916381478387758)) (node (node (lf 1384489) (lf 1144016568390123578) (lf 1384489) (lf 1384489)) (node (lf 123159329734856) (lf 91269531746326) (lf 123159329734856) (lf 123159329734856)) (lf 139105000063164) (lf 9060614222))) (node (node (node (lf 1646761) (lf 1144026463994478620) (lf 1646761) (lf 1646761)) (node (lf 12550824099) (lf 1022425976996937748) (lf 12550824099) (lf 12550824099)) (node (lf 193520556769312) (lf 7674737338654227218470) (lf 193520556769312) (lf 193520556769312)) (lf 3178821)) (node (node (lf 83417800140907063963435012) (lf 9371954891426951331886) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 16980091061) (lf 16845865020) (lf 16980091061) (lf 16980091061)) (node (lf 893003) (lf 114362363281476) (lf 893003) (lf 893003)) (lf 3219847)) (node (node (lf 14966513807) (lf 117655261069366) (lf 14966513807) (lf 14966513807)) (node (lf 15638012103) (lf 999895883829346318) (lf 15638012103) (lf 15638012103)) (lf 811091) (lf 1144013270325116980)) (node (node (lf 12416524453) (lf 1135030259721961550) (lf 12416524453) (lf 12416524453)) (node (lf 14832787605) (lf 14899396630) (lf 14832787605) (lf 14832787605)) (lf 3383707) (lf 123154228707424)))) (node (node (node (node (lf 1335431) (lf 918829986595848220) (lf 1335431) (lf 1335431)) (node (lf 12685025421) (lf 1026943867859796064) (lf 12685025421) (lf 12685025421)) (node (lf 122609976631447) (lf 6493992592248802672672) (lf 122609976631447) (lf 122609976631447)) (lf 3326229)) (node (node (lf 1171471) (lf 125351842578460) (lf 1171471) (lf 1171471)) (node (lf 846777897163571348) (lf 124809469181978) (lf 846777897163571348) (lf 846777897163571348)) (node (lf 1892579) (lf 114361021104176) (lf 1892579) (lf 1892579)) (lf 3490135)) (node (node (lf 5972893719) (lf 8265060178308352278580) (lf 5972893719) (lf 5972893719)) (node (lf 13624713411) (lf 15235481688) (lf 13624713411) (lf 13624713411)) (lf 2056363) (lf 3624108037)) (node (node (lf 11208532131) (lf 918836586081779770) (lf 11208532131) (lf 11208532131)) (node (lf 114912724033677) (lf 82473304375316) (lf 114912724033677) (lf 114912724033677)) (lf 7986798679) (lf 963872583899070522))) (node (node (node (lf 122887) (lf 1035926877187244060) (lf 122887) (lf 122887)) (node (lf 34637770711055) (lf 1022395190134030348) (lf 34637770711055) (lf 34637770711055)) (node (lf 1549291054346862616) (lf 114359947362336) (lf 1549291054346862616) (lf 1549291054346862616)) (lf 3277089)) (node (node (lf 5436219409) (lf 1008901980485500974) (lf 5436219409) (lf 5436219409)) (node (lf 1515701) (lf 936838889090973732) (lf 1515701) (lf 1515701)) (node (lf 108203214782563847118798918) (lf 14899675192) (lf 108203214782563847118798918) (lf 108203214782563847118798918)) (lf 3514795)) (node (node (lf 14564139161) (lf 9298167918430513791028) (lf 14564139161) (lf 14564139161)) (node (lf 1630279) (lf 91268860657676) (lf 1630279) (lf 1630279)) (lf 7584211047) (lf 138547391594524)) (node (node (lf 88858040197222780681601030) (lf 8486511182484352008250) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 1712209) (lf 9932619796) (lf 1712209) (lf 1712209)) (lf 135255501242552) (lf 1035940073407561804))) (node (node (node (lf 1187975) (lf 963872580610506780) (lf 1187975) (lf 1187975)) (node (lf 1450159) (lf 1022405085873045518) (lf 1450159) (lf 1450159)) (node (lf 15101305037) (lf 14899511332) (lf 15101305037) (lf 15101305037)) (lf 3178809)) (node (node (lf 10134659219) (lf 1008901980485697582) (lf 10134659219) (lf 10134659219)) (node (lf 9224218816401005428890) (lf 1022431476434206768) (lf 9224218816401005428890) (lf 9224218816401005428890)) (node (lf 62129454227529) (lf 122059078811710) (lf 62129454227529) (lf 62129454227529)) (lf 3441009)) (node (node (lf 33537319477269) (lf 1135009369000722486) (lf 33537319477269) (lf 33537319477269)) (node (lf 5436416071) (lf 7674521152677973508110) (lf 5436416071) (lf 5436416071)) (lf 13577312605488510992464) (lf 98959670804485)) (node (node (lf 7046766631) (lf 1144026463994495052) (lf 7046766631) (lf 7046766631)) (node (lf 123159329702032) (lf 101165136543766) (lf 123159329702032) (lf 123159329702032)) (lf 210015244697662) (lf 139647037456462))) (node (node (node (lf 1812045835) (lf 126450682937372) (lf 1812045835) (lf 1812045835)) (node (lf 33538930286629) (lf 1044959918052671508) (lf 33538930286629) (lf 33538930286629)) (node (lf 123710025212113) (lf 114360350015526) (lf 123710025212113) (lf 123710025212113)) (lf 3342661)) (node (node (lf 12147925139) (lf 837768490630168628) (lf 12147925139) (lf 12147925139)) (node (lf 69823216705583) (lf 1859646) (lf 69823216705583) (lf 69823216705583)) (node (lf 909355) (lf 118761215164496) (lf 909355) (lf 909355)) (lf 3441021)) (node (node (lf 122056529330318) (lf 123152819290166) (lf 122056529330318) (lf 122056529330318)) (node (lf 14564335817) (lf 999900281875922958) (lf 14564335817) (lf 14564335817)) (lf 2023651) (lf 112159112134710)) (node (node (lf 15637881001) (lf 1135033558256894030) (lf 15637881001) (lf 15637881001)) (node (lf 14832672917) (lf 91269800181786) (lf 14832672917) (lf 14832672917)) (lf 3260681) (lf 125353251962980))))) (node (node (node (node (node (lf 286731) (lf 138547391594608) (lf 286731) (lf 286731)) (node (lf 1400995) (lf 8486511197877514797142) (lf 1400995) (lf 1400995)) (node (lf 120960776175764) (lf 101165404979226) (lf 120960776175764) (lf 120960776175764)) (lf 3260685)) (node (node (lf 13624254603) (lf 1026938369496236060) (lf 13624254603) (lf 13624254603)) (node (lf 93091568025196665124454420) (lf 1022408384944848918) (lf 93091568025196665124454420) (lf 93091568025196665124454420)) (node (lf 123709890961617) (lf 999900284157624368) (lf 123709890961617) (lf 123709890961617)) (lf 3375437)) (node (node (lf 10256632912558071889926) (lf 98963563135028) (lf 10256632912558071889926) (lf 10256632912558071889926)) (node (lf 12685025441) (lf 124809469542470) (lf 12685025441) (lf 12685025441)) (node (lf 1958125) (lf 14899937368) (lf 1958125) (lf 1958125)) (lf 3383707)) (node (node (lf 1297054836503805968) (lf 1144039658134208566) (lf 1297054836503805968) (lf 1297054836503805968)) (node (lf 630859) (lf 120955809021966) (lf 630859) (lf 630859)) (lf 1859795) (lf 8926396470))) (node (node (node (lf 1597587) (lf 1035923578652311580) (lf 1597587) (lf 1597587)) (node (lf 1062946280492531852) (lf 9371981940512506298464) (lf 1062946280492531852) (lf 1062946280492531852)) (node (lf 135804116066455) (lf 990888685782564896) (lf 135804116066455) (lf 135804116066455)) (lf 3293463)) (node (node (lf 783705509597364358) (lf 1144040757645852700) (lf 783705509597364358) (lf 783705509597364358)) (node (lf 34638441930775) (lf 124805307678752) (lf 34638441930775) (lf 34638441930775)) (node (lf 107598678076773038304280644) (lf 103366441533496) (lf 107598678076773038304280644) (lf 107598678076773038304280644)) (lf 3342681)) (node (node (lf 5972959257) (lf 1035926877187457076) (lf 5972959257) (lf 5972959257)) (node (lf 97926681079912863791333380) (lf 1859806) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (lf 8389533805) (lf 112159112134684)) (node (node (lf 1351717) (lf 1026922976333381690) (lf 1351717) (lf 1351717)) (node (lf 8707854109071898132676) (lf 87970862596116) (lf 8707854109071898132676) (lf 8707854109071898132676)) (lf 2023639) (lf 102262098051077))) (node (node (node (lf 1237127) (lf 112155286749212) (lf 1237127) (lf 1237127)) (node (lf 131403519221927) (lf 1022407284762116108) (lf 131403519221927) (lf 131403519221927)) (node (lf 14564384969) (lf 91270471270436) (lf 14564384969) (lf 14564384969)) (lf 3309861)) (node (node (lf 10805715085) (lf 7896044228741662457902) (lf 10805715085) (lf 10805715085)) (node (lf 34638710399003) (lf 1044959919126413348) (lf 34638710399003) (lf 34638710399003)) (node (lf 135805324288167) (lf 108864268189756) (lf 135805324288167) (lf 135805324288167)) (lf 3424615)) (node (node (lf 10404224881745549475850) (lf 9298194940028278063156) (lf 10404224881745549475850) (lf 10404224881745549475850)) (node (lf 98531217821735768226848774) (lf 122055186432012) (lf 98531217821735768226848774) (lf 98531217821735768226848774)) (lf 7449927759) (lf 139646432673799)) (node (node (lf 127005338443943) (lf 1026922977138868282) (lf 127005338443943) (lf 127005338443943)) (node (lf 62127843434513) (lf 1044956069761974292) (lf 62127843434513) (lf 62127843434513)) (lf 2072701) (lf 123154228576334))) (node (node (node (lf 1384581) (lf 1144016568389681180) (lf 1384581) (lf 1384581)) (node (lf 1466419) (lf 16845488142) (lf 1466419) (lf 1466419)) (node (lf 15101321431) (lf 7674674288259443916838) (lf 15101321431) (lf 15101321431)) (lf 3440955)) (node (node (lf 12013723795) (lf 8412679163596036030510) (lf 12013723795) (lf 12013723795)) (node (lf 68723570860061) (lf 1022420481854636088) (lf 68723570860061) (lf 68723570860061)) (node (lf 15638257865) (lf 122060286918718) (lf 15638257865) (lf 15638257865)) (lf 3424627)) (node (node (lf 10805797007) (lf 125351037091894) (lf 10805797007) (lf 10805797007)) (node (lf 7047028805) (lf 8560027918612425900046) (lf 7047028805) (lf 7047028805)) (lf 974965) (lf 1008905281503756340)) (node (node (lf 7046832169) (lf 1026938369496236110) (lf 7046832169) (lf 7046832169)) (node (lf 1728707) (lf 7674728322658879438870) (lf 1728707) (lf 1728707)) (lf 140204511707358) (lf 1135024762768031830)))) (node (node (node (node (lf 77978150488493595035746308) (lf 139646433361927) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 12550791339) (lf 9371972927815693402198) (lf 12550791339) (lf 12550791339)) (node (lf 12618104419557713788998) (lf 10335272986) (lf 12618104419557713788998) (lf 12618104419557713788998)) (lf 3260687)) (node (node (lf 7453250302387237781643) (lf 1144031961552699420) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 103915996995733) (lf 124809334931478) (lf 103915996995733) (lf 103915996995733)) (node (lf 1013431976714764496) (lf 936845484885524528) (lf 1013431976714764496) (lf 1013431976714764496)) (lf 3408207)) (node (node (lf 14429659287) (lf 837768491972378676) (lf 14429659287) (lf 14429659287)) (node (lf 12617973920) (lf 124809469624400) (lf 12617973920) (lf 12617973920)) (lf 1941675) (lf 3506559)) (node (node (lf 10625756950164750401552) (lf 139646433361974) (lf 10625756950164750401552) (lf 10625756950164750401552)) (node (lf 1679437) (lf 999906878945787918) (lf 1679437) (lf 1679437)) (lf 8389566565) (lf 138546787041287))) (node (node (node (lf 172037) (lf 98959670804508) (lf 172037) (lf 172037)) (node (lf 1433647) (lf 1035953266137808996) (lf 1433647) (lf 1433647)) (node (lf 9076770979996205891734) (lf 122056528609312) (lf 9076770979996205891734) (lf 9076770979996205891734)) (lf 3277083)) (node (node (lf 3288473615) (lf 6862999539014284247086) (lf 3288473615) (lf 3288473615)) (node (lf 93696104730989123407855654) (lf 124809335013408) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 128108474179749) (lf 7674728341350577111096) (lf 128108474179749) (lf 128108474179749)) (lf 3473755)) (node (node (lf 12416393367) (lf 8265105214304626065460) (lf 12416393367) (lf 12416393367)) (node (lf 13758931139) (lf 990873291277369356) (lf 13758931139) (lf 13758931139)) (lf 16980484325) (lf 117656804573212)) (node (node (lf 12148056227) (lf 1144016568389845050) (lf 12148056227) (lf 12148056227)) (node (lf 8707854107422429315212) (lf 7674638249566820237332) (lf 8707854107422429315212) (lf 8707854107422429315212)) (lf 16577798361) (lf 1135009369605242938))) (node (node (node (lf 139269) (lf 125351036895260) (lf 139269) (lf 139269)) (node (lf 1071953480082866318) (lf 1022431474018287628) (lf 1071953480082866318) (lf 1071953480082866318)) (node (lf 15101272217) (lf 7674674287159932289060) (lf 15101272217) (lf 15101272217)) (lf 3309863)) (node (node (lf 14027071633) (lf 837765195719196718) (lf 14027071633) (lf 14027071633)) (node (lf 11584834534455803985946) (lf 936839988602601510) (lf 11584834534455803985946) (lf 11584834534455803985946)) (node (lf 9076870068535266394278) (lf 118759872987196) (lf 9076870068535266394278) (lf 9076870068535266394278)) (lf 3359083)) (node (node (lf 18143888236565) (lf 918836583665713206) (lf 18143888236565) (lf 18143888236565)) (node (lf 963880284776317062) (lf 114358605185036) (lf 963880284776317062) (lf 963880284776317062)) (lf 7449731119) (lf 95666437734446)) (node (node (lf 1035920284480454790) (lf 9298194943326812946490) (lf 1035920284480454790) (lf 1035920284480454790)) (node (lf 101553901350691461298454544) (lf 87970996813846) (lf 101553901350691461298454544) (lf 101553901350691461298454544)) (lf 208915598770236) (lf 126452763508814))) (node (node (node (lf 1646737) (lf 1026932871938015260) (lf 1646737) (lf 1646737)) (node (lf 12550840499) (lf 1022408384810631188) (lf 12550840499) (lf 12550840499)) (node (lf 1843297) (lf 120957419634726) (lf 1843297) (lf 1843297)) (lf 3309887)) (node (node (lf 7748434236364146507923) (lf 8486511175887282241582) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 16980091067) (lf 124809469460540) (lf 16980091067) (lf 16980091067)) (node (lf 1049465172316979368) (lf 15570108478) (lf 1049465172316979368) (lf 1049465172316979368)) (lf 3252619)) (node (node (lf 14966595727) (lf 1008923970718318646) (lf 14966595727) (lf 14966595727)) (node (lf 13490512069) (lf 8560036925811680657422) (lf 13490512069) (lf 13490512069)) (lf 974947) (lf 1135006070465789957)) (node (node (lf 12416524455) (lf 1144031961552699470) (lf 12416524455) (lf 12416524455)) (node (lf 14832836819) (lf 114359276273686) (lf 14832836819) (lf 14832836819)) (lf 3293443) (lf 1026943869403299936)))) (node (node (node (node (lf 1597573) (lf 810743593928343580) (lf 1597573) (lf 1597573)) (node (lf 11879669925) (lf 1135024762163953750) (lf 11879669925) (lf 11879669925)) (node (lf 122610110881943) (lf 14765211674) (lf 122610110881943) (lf 122610110881943)) (lf 3227925)) (node (node (lf 13758472331) (lf 1135030259721961500) (lf 13758472331) (lf 13758472331)) (node (lf 101716973625493) (lf 1022425977399590938) (lf 101716973625493) (lf 101716973625493)) (node (lf 827491) (lf 107763951239216) (lf 827491) (lf 827491)) (lf 3244369)) (node (node (lf 1677910037) (lf 9297996781644673400884) (lf 1677910037) (lf 1677910037)) (node (lf 1597507) (lf 124809335472216) (lf 1597507) (lf 1597507)) (lf 1958059) (lf 98959536390149)) (node (node (lf 15100813457) (lf 8265060181606887161914) (lf 15100813457) (lf 15100813457)) (node (lf 114912724082829) (lf 118756785979406) (lf 114912724082829) (lf 114912724082829)) (lf 8523800679) (lf 102263507501114))) (node (node (node (lf 1220741) (lf 963869282075574300) (lf 1220741) (lf 1220741)) (node (lf 26941189316623) (lf 1144040757645934694) (lf 26941189316623) (lf 26941189316623)) (node (lf 53332287348761) (lf 108862389141536) (lf 53332287348761) (lf 53332287348761)) (lf 3178785)) (node (node (lf 5435957261) (lf 8412526041208705155118) (lf 5435957261) (lf 5435957261)) (node (lf 1405154423445192728) (lf 1022408385884373028) (lf 1405154423445192728) (lf 1405154423445192728)) (node (lf 1062975421309026468) (lf 990906279579484216) (lf 1062975421309026468) (lf 1062975421309026468)) (lf 3375457)) (node (node (lf 14563877013) (lf 9371909858729212428340) (lf 14563877013) (lf 14563877013)) (node (lf 15369576645) (lf 990879888347234316) (lf 15369576645) (lf 15369576645)) (lf 2072813) (lf 8926396444)) (node (node (lf 8412526037914533249156) (lf 9298122885732774887482) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 100949364581849158054887438) (lf 101165002326036) (lf 100949364581849158054887438) (lf 100949364581849158054887438)) (lf 16510681304) (lf 963882479369502796))) (node (node (node (lf 335897) (lf 139646432886812) (lf 335897) (lf 335897)) (node (lf 1369121227842846736) (lf 15234859020) (lf 1369121227842846736) (lf 1369121227842846736)) (node (lf 23220338714) (lf 11006361636) (lf 23220338714) (lf 23220338714)) (lf 3424565)) (node (node (lf 1543675923) (lf 7896125293534955274286) (lf 1543675923) (lf 1543675923)) (node (lf 103916399583387) (lf 124809469280294) (lf 103916399583387) (lf 103916399583387)) (node (lf 62129454243941) (lf 127555966140476) (lf 62129454243941) (lf 62129454243941)) (lf 3285391)) (node (node (lf 33537051025429) (lf 1026922976333217846) (lf 33537051025429) (lf 33537051025429)) (node (lf 1035945575395639430) (lf 999880490666328078) (lf 1035945575395639430) (lf 1035945575395639430)) (lf 139654017630382) (lf 1035923580733145134)) (node (node (lf 2751782949) (lf 9372080998813587701818) (lf 2751782949) (lf 2751782949)) (node (lf 1008921229187940496) (lf 7674638250666331865110) (lf 1008921229187940496) (lf 1008921229187940496)) (lf 1139548160517701820) (lf 138547391594574))) (node (node (node (lf 7379454317793767374980) (lf 117653516173340) (lf 7379454317793767374980) (lf 7379454317793767374980)) (node (lf 12550824083) (lf 1022431474555158548) (lf 12550824083) (lf 12550824083)) (node (lf 193520556703776) (lf 999907980068044838) (lf 193520556703776) (lf 193520556703776)) (lf 3227973)) (node (node (lf 10182728842672787832836) (lf 1035923579323858990) (lf 10182728842672787832836) (lf 10182728842672787832836)) (node (lf 2072765) (lf 124807857881150) (lf 2072765) (lf 2072765)) (node (lf 892971) (lf 127556503011396) (lf 892971) (lf 892971)) (lf 3375485)) (node (node (lf 87971266216078) (lf 1135024762163740726) (lf 87971266216078) (lf 87971266216078)) (node (lf 14027399365) (lf 8560081961807954444302) (lf 14027399365) (lf 14027399365)) (lf 811059) (lf 1144013270459334708)) (node (node (lf 15637749925) (lf 1144037459110920270) (lf 15637749925) (lf 15637749925)) (node (lf 14832836805) (lf 990879889286758426) (lf 14832836805) (lf 14832836805)) (lf 3178761) (lf 123152819290119)))) (node (node (node (node (lf 1204363) (lf 95662746484764) (lf 1204363) (lf 1204363)) (node (lf 15906250893) (lf 9298185957018279116896) (lf 15906250893) (lf 15906250893)) (node (lf 118211661586583) (lf 7674584212968361459744) (lf 118211661586583) (lf 118211661586583)) (lf 3162391)) (node (node (lf 9961448974183116652550) (lf 1135032458745249820) (lf 9961448974183116652550) (lf 9961448974183116652550)) (node (lf 828761849185206420) (lf 1022407286104293408) (lf 828761849185206420) (lf 828761849185206420)) (node (lf 1859779) (lf 118759067680816) (lf 1859779) (lf 1859779)) (lf 3178841)) (node (node (lf 2214797333) (lf 918833287546896436) (lf 2214797333) (lf 2214797333)) (node (lf 13624729795) (lf 15235530972) (lf 13624729795) (lf 13624729795)) (lf 1663147) (lf 3624108039)) (node (node (lf 12013838499) (lf 9298077849736501100602) (lf 12013838499) (lf 12013838499)) (node (lf 130306960662733) (lf 7674539170375017906196) (lf 130306960662733) (lf 130306960662733)) (lf 7986798647) (lf 1008908580172857402))) (node (node (node (lf 188423) (lf 98963563118620) (lf 188423) (lf 188423)) (node (lf 91277957943850287122169894) (lf 1022398488668962828) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (node (lf 15101272279) (lf 14765260832) (lf 15101272279) (lf 15101272279)) (lf 3178789)) (node (node (lf 9731956877) (lf 95665028251694) (lf 9731956877) (lf 9731956877)) (node (lf 1515689) (lf 1022431475628900388) (lf 1515689) (lf 1515689)) (node (lf 108203214782563847118798886) (lf 936852081955291196) (lf 108203214782563847118798886) (lf 108203214782563847118798886)) (lf 3424613)) (node (node (lf 7969822190145161576596) (lf 9371954894725486215220) (lf 7969822190145161576596) (lf 7969822190145161576596)) (node (lf 56630687948871) (lf 999895883695128588) (lf 56630687948871) (lf 56630687948871)) (lf 8523751535) (lf 138546786828295)) (node (node (lf 88859811084653856798556166) (lf 1008908578629353530) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 53331750412365) (lf 107762072190996) (lf 53331750412365) (lf 53331750412365)) (lf 15571026104) (lf 112159112429644))) (node (node (node (lf 1253511) (lf 1008908577555300380) (lf 1253511) (lf 1253511)) (node (lf 11879702697) (lf 1022413881966198798) (lf 11879702697) (lf 11879702697)) (node (lf 16980386013) (lf 7674638259462424887334) (lf 16980386013) (lf 16980386013)) (lf 3277113)) (node (node (lf 10403094675) (lf 1035923578652573742) (lf 10403094675) (lf 10403094675)) (node (lf 1126002723126591642) (lf 124809469362224) (lf 1126002723126591642) (lf 1126002723126591642)) (node (lf 13282128667113555558440) (lf 13288128574) (lf 13282128667113555558440) (lf 13282128667113555558440)) (lf 3457393)) (node (node (lf 33537319477261) (lf 1144016568389681206) (lf 33537319477261) (lf 33537319477261)) (node (lf 5973286983) (lf 82472901722126) (lf 5973286983) (lf 5973286983)) (lf 13577312605488510992432) (lf 837768490630152197)) (node (node (lf 3288670245) (lf 9298122895628379537484) (lf 3288670245) (lf 3288670245)) (node (lf 1008921229187940496) (lf 103364159832086) (lf 1008921229187940496) (lf 1008921229187940496)) (lf 210015244632126) (lf 1008923973201428566))) (node (node (node (lf 1812062219) (lf 7516831772) (lf 1812062219) (lf 1812062219)) (node (lf 33538930286613) (lf 15234924564) (lf 33538930286613) (lf 33538930286613)) (node (lf 123710025212065) (lf 118758396592166) (lf 123710025212065) (lf 123710025212065)) (lf 3162439)) (node (node (lf 12147957909) (lf 98961281433652) (lf 12147957909) (lf 12147957909)) (node (lf 69823216672815) (lf 2056254) (lf 69823216672815) (lf 69823216672815)) (node (lf 811083) (lf 122060556337232) (lf 811083) (lf 811083)) (lf 3473789)) (node (node (lf 122056126677134) (lf 1135030259721961526) (lf 122056126677134) (lf 122056126677134)) (node (lf 15638077641) (lf 8560117990604973473806) (lf 15638077641) (lf 15638077641)) (lf 2023635) (lf 9060335670)) (node (node (lf 1400875) (lf 1144040757645852750) (lf 1400875) (lf 1400875)) (node (lf 120960776290500) (lf 990888685379911706) (lf 120960776290500) (lf 120960776290500)) (lf 3293449) (lf 1135032459349426276))))) (node (node (node (node (node (lf 548875) (lf 138547525812336) (lf 548875) (lf 548875)) (node (lf 1532075) (lf 1008923971792142422) (lf 1532075) (lf 1532075)) (node (lf 1761367) (lf 990895282449776666) (lf 1761367) (lf 1761367)) (lf 3162383)) (node (node (lf 10403045515) (lf 1035945568885194780) (lf 10403045515) (lf 10403045515)) (node (lf 103916265447603) (lf 1022425977131155478) (lf 103916265447603) (lf 103916265447603)) (node (lf 123709890961569) (lf 101166881374256) (lf 123709890961569) (lf 123709890961569)) (lf 3391821)) (node (node (lf 10256777027746147745798) (lf 1135006070465806388) (lf 10256777027746147745798) (lf 10256777027746147745798)) (node (lf 12416589985) (lf 15235334214) (lf 12416589985) (lf 12416589985)) (node (lf 1941731) (lf 1818844) (lf 1941731) (lf 1941731)) (lf 3408255)) (node (node (lf 10625756950164750401552) (lf 126451354222646) (lf 10625756950164750401552) (lf 10625756950164750401552)) (node (lf 647243) (lf 122055320649742) (lf 647243) (lf 647243)) (lf 1859763) (lf 9060614198))) (node (node (node (lf 1597603) (lf 95665028186140) (lf 1597603) (lf 1597603)) (node (lf 1062952877965000844) (lf 1135030259722092640) (lf 1062952877965000844) (lf 1062952877965000844)) (node (lf 9076798002144061571270) (lf 96767761055776) (lf 9076798002144061571270) (lf 9076798002144061571270)) (lf 3326231)) (node (node (lf 1187857) (lf 138546787516444) (lf 1187857) (lf 1187857)) (node (lf 31339772698647) (lf 1022425977802244128) (lf 31339772698647) (lf 31339772698647)) (node (lf 107598678076773038304280612) (lf 936849882932035640) (lf 107598678076773038304280612) (lf 107598678076773038304280612)) (lf 3359067)) (node (node (lf 5973155865) (lf 98963563331636) (lf 5973155865) (lf 5973155865)) (node (lf 11953940559313576148996) (lf 15571116136) (lf 11953940559313576148996) (lf 11953940559313576148996)) (lf 7584194637) (lf 112159246352412)) (node (node (lf 10773132748219717271556) (lf 1035930175722340410) (lf 10773132748219717271556) (lf 10773132748219717271556)) (node (lf 8117504253868195217548) (lf 90169885884436) (lf 8117504253868195217548) (lf 8117504253868195217548)) (lf 17114783975) (lf 102263507779642))) (node (node (node (lf 1368199) (lf 5234933788) (lf 1368199) (lf 1368199)) (node (lf 792729753094504590) (lf 1022408384273760268) (lf 792729753094504590) (lf 792729753094504590)) (node (lf 14564384921) (lf 7674638258362913259556) (lf 14564384921) (lf 14564384921)) (lf 3211559)) (node (node (lf 11879456909) (lf 8264979110216524578862) (lf 11879456909) (lf 11879456909)) (node (lf 34638576050203) (lf 15235055652) (lf 34638576050203) (lf 34638576050203)) (node (lf 128108608413863) (lf 990906279847919676) (lf 128108608413863) (lf 128108608413863)) (lf 3457383)) (node (node (lf 12550627475) (lf 1135006070466281524) (lf 12550627475) (lf 12550627475)) (node (lf 118210990497987) (lf 9395748876) (lf 118210990497987) (lf 118210990497987)) (lf 7449927727) (lf 139647037456412)) (node (node (lf 127005338427555) (lf 9298185936127558189114) (lf 127005338427555) (lf 127005338427555)) (node (lf 62128917192781) (lf 14765162516) (lf 62128917192781) (lf 62128917192781)) (lf 208915598835820) (lf 123154362794062))) (node (node (node (lf 1646725) (lf 112155421147164) (lf 1646725) (lf 1646725)) (node (lf 3691421747) (lf 1022401787740766228) (lf 3691421747) (lf 3691421747)) (node (lf 17114603743) (lf 101166210285606) (lf 17114603743) (lf 17114603743)) (lf 3473723)) (node (node (lf 14161207443) (lf 8486466139891008454702) (lf 14161207443) (lf 14161207443)) (node (lf 68723570810909) (lf 1022431476971077688) (lf 68723570810909) (lf 68723570810909)) (node (lf 15638257833) (lf 14496235582) (lf 15638257833) (lf 15638257833)) (lf 3473779)) (node (node (lf 14966595739) (lf 7516831798) (lf 14966595739) (lf 14966595739)) (node (lf 5973352521) (lf 7674593210272011567118) (lf 5973352521) (lf 5973352521)) (lf 958563) (lf 1026919680013271092)) (node (node (lf 7046897705) (lf 1035945568885194830) (lf 7046897705) (lf 7046897705)) (node (lf 1728659) (lf 7674737329858134196246) (lf 1728659) (lf 1728659)) (lf 1148555360443678942) (lf 1144031961552699397)))) (node (node (node (node (lf 1138821) (lf 139647037456496) (lf 1138821) (lf 1138821)) (node (lf 11745452171) (lf 1035945569556414550) (lf 11745452171) (lf 11745452171)) (node (lf 12618104419557713788950) (lf 108861986488346) (lf 12618104419557713788950) (lf 12618104419557713788950)) (lf 3326223)) (node (node (lf 9887580933094851559428) (lf 1026943867054456860) (lf 9887580933094851559428) (lf 9887580933094851559428)) (node (lf 99517816152213) (lf 1044959918186889238) (lf 99517816152213) (lf 99517816152213)) (node (lf 1013431976714764448) (lf 120958090723376) (lf 1013431976714764448) (lf 1013431976714764448)) (lf 3440975)) (node (node (lf 14429642899) (lf 8264979113515059462196) (lf 14429642899) (lf 14429642899)) (node (lf 12617908384) (lf 1044959922079203408) (lf 12617908384) (lf 12617908384)) (lf 1958115) (lf 3539327)) (node (node (lf 1319065) (lf 1144052852273938486) (lf 1319065) (lf 1319065)) (node (lf 44535388872717) (lf 108861181181966) (lf 44535388872717) (lf 44535388872717)) (lf 8389566517) (lf 138547525812278))) (node (node (node (lf 303109) (lf 837768490630152220) (lf 303109) (lf 303109)) (node (lf 26941189349415) (lf 1144039658134306916) (lf 26941189349415) (lf 26941189349415)) (node (lf 9076798002144061472918) (lf 10737926176) (lf 9076798002144061472918) (lf 9076798002144061472918)) (lf 3375389)) (node (node (lf 5435957263) (lf 810743595673223214) (lf 5435957263) (lf 5435957263)) (node (lf 93696104730989123407855638) (lf 124809469231136) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 1062977070778040516) (lf 107764488110136) (lf 1062977070778040516) (lf 1062977070778040516)) (lf 3490139)) (node (node (lf 14563877015) (lf 8486466143189543338036) (lf 14563877015) (lf 14563877015)) (node (lf 15369543875) (lf 81373255860236) (lf 15369543875) (lf 15369543875)) (lf 15906676941) (lf 123154362794012)) (node (node (lf 15369281699) (lf 8265105217603160948794) (lf 15369281699) (lf 15369281699)) (node (lf 8707854109071898083468) (lf 990888684977258516) (lf 8707854109071898083468) (lf 8707854109071898083468)) (lf 16577798329) (lf 1144016568860000314))) (node (node (node (lf 204817) (lf 126450682740764) (lf 204817) (lf 204817)) (node (lf 1071953480082833550) (lf 1022435872064864268) (lf 1071953480082833550) (lf 1071953480082833550)) (node (lf 1777865) (lf 103365099356196) (lf 1777865) (lf 1777865)) (lf 3457327)) (node (node (lf 14027202705) (lf 9297996778346138517550) (lf 14027202705) (lf 14027202705)) (node (lf 11584825526706189451290) (lf 1022431475763118118) (lf 11584825526706189451290) (lf 11584825526706189451290)) (node (lf 9076843046387410583718) (lf 122060556173372) (lf 9076843046387410583718) (lf 9076843046387410583718)) (lf 3391851)) (node (node (lf 18143888236557) (lf 102259816349750) (lf 18143888236557) (lf 18143888236557)) (node (lf 1035937878814244998) (lf 14765096972) (lf 1035937878814244998) (lf 1035937878814244998)) (lf 17114718439) (lf 963865986695086126)) (node (node (lf 1035923583082487942) (lf 9371981919621785370682) (lf 1035923583082487942) (lf 1035923583082487942)) (node (lf 123709085556937) (lf 7674584207470803320854) (lf 123709085556937) (lf 123709085556937)) (lf 1711436585663037500) (lf 126452897726542))) (node (node (node (lf 1384601) (lf 112157702848540) (lf 1384601) (lf 1384601)) (node (lf 12148170915) (lf 1022418280415428628) (lf 12148170915) (lf 12148170915)) (node (lf 53332287299617) (lf 11140579366) (lf 53332287299617) (lf 53332287299617)) (lf 3350935)) (node (node (lf 1220629) (lf 1008901981559586862) (lf 1220629) (lf 1220629)) (node (lf 12685107381) (lf 1044959920737026108) (lf 12685107381) (lf 12685107381)) (node (lf 909421) (lf 999907982081310788) (lf 909421) (lf 909421)) (lf 3449251)) (node (node (lf 14966546583) (lf 1026938369496236086) (lf 14966546583) (lf 14966546583)) (node (lf 14027399367) (lf 91268994875406) (lf 14027399367) (lf 14027399367)) (lf 974931) (lf 1135006071070359604)) (node (node (lf 15637749927) (lf 1035951066443415630) (lf 15637749927) (lf 15637749927)) (node (lf 14564352197) (lf 118757322850326) (lf 14564352197) (lf 14564352197)) (lf 3416479) (lf 1035951068658057312)))) (node (node (node (node (lf 1138823) (lf 95661135872028) (lf 1138823) (lf 1138823)) (node (lf 11879620749) (lf 1144031961552912470) (lf 11879620749) (lf 11879620749)) (node (lf 119311441649815) (lf 14899429402) (lf 119311441649815) (lf 119311441649815)) (lf 3277077)) (node (node (lf 13758505101) (lf 1144037459110920220) (lf 13758505101) (lf 13758505101)) (node (lf 103915996881045) (lf 1022431474957811738) (lf 103915996881045) (lf 103915996881045)) (node (lf 843875) (lf 108863462883376) (lf 843875) (lf 843875)) (lf 3424599)) (node (node (lf 2214797335) (lf 9371783757939645825076) (lf 2214797335) (lf 2214797335)) (node (lf 4765294659) (lf 124809469689944) (lf 4765294659) (lf 4765294659)) (lf 1859787) (lf 98964972404764)) (node (node (lf 1335331) (lf 8412634134196832010298) (lf 1335331) (lf 1335331)) (node (lf 121510062301381) (lf 14899331086) (lf 121510062301381) (lf 121510062301381)) (lf 8523800663) (lf 102263641718842))) (node (node (node (lf 1351813) (lf 1008905279020367900) (lf 1351813) (lf 1351813)) (node (lf 34637904994319) (lf 9372081023002843512934) (lf 34637904994319) (lf 34637904994319)) (node (lf 12691792317210438467608) (lf 990906277968871456) (lf 12691792317210438467608) (lf 12691792317210438467608)) (lf 3211553)) (node (node (lf 3288604689) (lf 8486313017503677579310) (lf 3288604689) (lf 3288604689)) (node (lf 1405154423310975000) (lf 1022418281489170468) (lf 1405154423310975000) (lf 1405154423310975000)) (node (lf 1892455) (lf 114361557975096) (lf 1892455) (lf 1892455)) (lf 3408225)) (node (node (lf 12416458905) (lf 8486511179185817124916) (lf 12416458905) (lf 12416458905)) (node (lf 15369609413) (lf 8560009903114404757516) (lf 15369609413) (lf 15369609413)) (lf 1941709) (lf 9060614172)) (node (node (lf 1368103) (lf 9371909862027747311674) (lf 1368103) (lf 1368103)) (node (lf 12322920481182758551566) (lf 103364025614356) (lf 12322920481182758551566) (lf 12322920481182758551566)) (lf 16510681272) (lf 1008918475643289676))) (node (node (node (lf 598057) (lf 918836583665713180) (lf 598057) (lf 598057)) (node (lf 11216124826914795094032) (lf 1022398488803180558) (lf 11216124826914795094032) (lf 11216124826914795094032)) (node (lf 23220273178) (lf 990906278237306916) (lf 23220273178) (lf 23220273178)) (lf 3522869)) (node (node (lf 1812111379) (lf 8265060175009817395246) (lf 1812111379) (lf 1812111379)) (node (lf 1126003273486450858) (lf 1044959919260631078) (lf 1126003273486450858) (lf 1126003273486450858)) (node (lf 57731273498665) (lf 122058944577598) (lf 57731273498665) (lf 57731273498665)) (lf 3375473)) (node (node (lf 33537051025421) (lf 1035930175722176566) (lf 33537051025421) (lf 33537051025421)) (node (lf 1646665) (lf 8559955861018387841038) (lf 1646665) (lf 1646665)) (lf 62129722695761) (lf 95666438012974)) (node (node (lf 3288670247) (lf 963882476215320652) (lf 3288670247) (lf 3288670247)) (node (lf 114912656949392) (lf 96767089967126) (lf 114912656949392) (lf 114912656949392)) (lf 210015244697710) (lf 138547525812302))) (node (node (node (lf 1138699) (lf 123151745400860) (lf 1138699) (lf 1138699)) (node (lf 837768498751226002) (lf 1022435872601735188) (lf 837768498751226002) (lf 837768498751226002)) (node (lf 1585320401054597152) (lf 108862791794726) (lf 1585320401054597152) (lf 1585320401054597152)) (lf 3260741)) (node (node (lf 10182836929063844724740) (lf 9298194936729743179822) (lf 10182836929063844724740) (lf 10182836929063844724740)) (node (lf 34638576148527) (lf 124808529051710) (lf 34638576148527) (lf 34638576148527)) (node (lf 909411) (lf 114362497499206) (lf 909411) (lf 909411)) (lf 3391869)) (node (node (lf 122056529363094) (lf 1026943867054456886) (lf 122056529363094) (lf 122056529363094)) (node (lf 14564270277) (lf 96766553096206) (lf 14564270277) (lf 14564270277)) (lf 679987) (lf 102258474139653)) (node (node (lf 12416589993) (lf 1135032458745249870) (lf 12416589993) (lf 12416589993)) (node (lf 14832836757) (lf 8560009910810986151962) (lf 14832836757) (lf 14832836757)) (lf 3211529) (lf 1135030260326170720)))) (node (node (node (node (lf 1335435) (lf 963865983540641820) (lf 1335435) (lf 1335435)) (node (lf 12684927117) (lf 9371972933313251541088) (lf 12684927117) (lf 12684927117)) (node (lf 135804653068487) (lf 90170691190816) (lf 135804653068487) (lf 135804653068487)) (lf 3211543)) (node (node (lf 9961593089371192508422) (lf 1144039658134208540) (lf 9961593089371192508422) (lf 9961593089371192508422)) (node (lf 846776247694688404) (lf 1022408385615937568) (lf 846776247694688404) (lf 846776247694688404)) (node (lf 1859747) (lf 14765391920) (lf 1859747) (lf 1859747)) (lf 3211609)) (node (node (lf 3825410069) (lf 9371864822732938641460) (lf 3825410069) (lf 3825410069)) (node (lf 8338874188302428700867) (lf 1859804) (lf 8338874188302428700867) (lf 8338874188302428700867)) (lf 9224444023323630321834) (lf 9060139036)) (node (node (lf 11476983971) (lf 9371864826031473524794) (lf 11476983971) (lf 11476983971)) (node (lf 121510062301325) (lf 990876590349172756) (lf 121510062301325) (lf 121510062301325)) (lf 7986667575) (lf 1026922978548154426))) (node (node (node (lf 319495) (lf 1135006070465789980) (lf 319495) (lf 319495)) (node (lf 97318524510375) (lf 1022399588180606988) (lf 97318524510375) (lf 97318524510375)) (node (lf 14564384969) (lf 14899478560) (lf 14564384969) (lf 14564384969)) (lf 3195173)) (node (node (lf 10805715087) (lf 1135002771930923054) (lf 10805715087) (lf 10805715087)) (node (lf 1515673) (lf 1022435873675477028) (lf 1515673) (lf 1515673)) (node (lf 108203214782563297027211302) (lf 122058407657532) (lf 108203214782563297027211302) (lf 108203214782563297027211302)) (lf 3457381)) (node (node (lf 1269787) (lf 1026919678603984948) (lf 1269787) (lf 1269787)) (node (lf 98530627489893313900199942) (lf 96766418878476) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (lf 7584211023) (lf 138547525812252)) (node (node (lf 88859811120682653817520134) (lf 9298167921729048674362) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 62127843434573) (lf 990906277163565076) (lf 62127843434573) (lf 62127843434573)) (lf 2072827) (lf 1135019265209892940))) (node (node (node (lf 1384583) (lf 1026922976333217820) (lf 1384583) (lf 1384583)) (node (lf 11879702673) (lf 936826794463068174) (lf 11879702673) (lf 11879702673)) (node (lf 16980353229) (lf 990888686185218086) (lf 16980353229) (lf 16980353229)) (lf 3309881)) (node (node (lf 12013707411) (lf 95665028448302) (lf 12013707411) (lf 12013707411)) (node (lf 1548349) (lf 1044959919931719728) (lf 1548349) (lf 1548349)) (node (lf 13282160193960348811304) (lf 120960238354494) (lf 13282160193960348811304) (lf 13282160193960348811304)) (lf 3482023)) (node (node (lf 33537050976269) (lf 963882476215304246) (lf 33537050976269) (lf 33537050976269)) (node (lf 7047028807) (lf 999883789201260558) (lf 7047028807) (lf 7047028807)) (lf 13577312605488510795824) (lf 918833288956182580)) (node (node (lf 3825541157) (lf 9371909871923351961676) (lf 3825541157) (lf 3825541157)) (node (lf 1728595) (lf 936831191234363414) (lf 1728595) (lf 1728595)) (lf 1720444884563640382) (lf 1026938371710943318))) (node (node (node (lf 9597722763) (lf 138546787237916) (lf 9597722763) (lf 9597722763)) (node (lf 31339638464533) (lf 1022401787874983958) (lf 31339638464533) (lf 31339638464533)) (node (lf 123710025179345) (lf 14765309990) (lf 123710025179345) (lf 123710025179345)) (lf 3260743)) (node (node (lf 810731505810817156) (lf 963869282075590708) (lf 810731505810817156) (lf 810731505810817156)) (node (lf 1432179320012849198) (lf 15235317828) (lf 1432179320012849198) (lf 1432179320012849198)) (node (lf 811051) (lf 14765654096) (lf 811051) (lf 811051)) (lf 3506557)) (node (node (lf 1318945) (lf 1144037459110920246) (lf 1318945) (lf 1318945)) (node (lf 15638143177) (lf 999902480899211278) (lf 15638143177) (lf 15638143177)) (lf 2023603) (lf 117656670355510)) (node (node (lf 3959808043) (lf 138546787516494) (lf 3959808043) (lf 3959808043)) (node (lf 120960776290452) (lf 999895884634652698) (lf 120960776290452) (lf 120960776290452)) (lf 3326217) (lf 1144039658604183652))))))
set_option maxRecDepth 524288 in
private def p21604 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0xe420245cf9b5a163429485ce9c8b163429485c89c87313c5db827f1949101622584049c83054c5484e3f806a00dc69d4e3d8c520512690c1ff1a41362e5d28b3902a62fe26a5c3e108a91c0e2e48d8b0e051a4636f86908cc3352c3304e37806a00dc71b4e3b84ee162a71cc1ff05ee0b22333c2bb05e20a82327c64f0ccd0b760ea8ad68483090416e46c58d8a1bbc3474e3785760a7271ac441084d1afe36f86be9c67112c2004e0f8dda17e402c43cd879a383c02c46bd8d7a1bbc37d4e31825a01d2378c69d0c3b1bc430e4e2f8d8e1ab270bc1371c2d1b8e37c86e30af138b620587c29c3b38743104e2b9c5203d434fc69f0c271bcc3094e2986c610ea713c639031935ee06a81068c0335ec30048bf92b622fc4c74e2584d209ac48346598dde1962711c5910dcb1bbc37285788d431bb43504e218c6a181e37886069c3f1a8470ec6ed0c711a662cd840d0d3212ea70dc6f30c01386609c8e17819601d245fc2fb117d38561bd85b49c2710ec2fdc0590bf61a8a707ce0f0bf138463508e0f8dda1a52320c60b0dda1902706c0c300e9382e09d80748d5f165c1f084550d5e1aec334870d059a382627d85de9a8f17046a3466b8cd619c43584e078b82169c2a785e09b1f16fc6c742d785ae178234bc6ef0d2d381635d86929c07033c03a4e018ce219aa363c6df0d8d37fe23385e49b270be46c947038e0619846fec5d90ae20b226fdcd410de937e637c86b68d171bd4382868a9b2f125c6cb4df78b2a150c2eb4db5867a12ea35cc6b91b6937d61bc80749be70f8422946298de218a26f8c63b1bdf17ec02c465f8d66197a207c3e1081d37b629e86a69bd717cc2eb42d78afe0b5a6f4c53d0bad379e09f8d189bcb117468346d18da2140a2f7c5ef0ded1aa61df855e8be71c0c38385f30bde1bd43548d959b2a378e27985cc9b4b0e142958da49bc30cdc1d246a78d721a9c6da4dc98b120ffa353c6a70bae17cc2b28dc89bbf1c143534db588ae115427c8db49bbb16642ed46b98e061c1c2f985ef0dea1aa46ee45f18be21ae26c1c0591b060ada6eec45708aa13cc2b485c69b5f14f46d74ddb88c2341a6ecc3e507ce00a2217c5c305b910a6217857d0851375e2a5859905fa17626eac5950a86176225fc497097d374e0f781e90961374624d849f03951b362f986cd0a05373e23284909b9b140c37a87050d99372e2f886ae9b931bd42e34dc78a5637166e185c71a6b1bd42f986a70e0634d26e1c3870a9215942b485d71b830f642294dbf8df21aa26d3c5250a7a369c2eb4dbd87160e2401443d987b21aa26ddc2071b73170c16b4db79b321c226dac56f0bad36ce24e849f005136c62cb85d68d131b7c3444daf8b32175a6d6c5f30e0617626d5c55d1b531bdc37c86d89b4f0e146d2c7070bde1aa438185f30dea171c2b484529b4714f42ec4da18dea17cc38185d69b3f06840e84d6b893214c46b54d9d9b161c0a6cdc5150a220bac16b4d998dde1b12367c6cf0a05365e19e84be8d331b1c36f86989a27344c2ef4d9588a615a42e54d9384d60b226c8c4f50a02157c11883b69b1f11742e8468588a60e4c35387050d0936363538d8b8e0a1bd2327c6df0c9d36260e485510399361e02381c90aa2354a6c2c2b500b2360e32e85fb8daa17ea6c0c319069d130e02384c3048a072a6bfc03703d2066c0da4189823a035c07981891afb184c6bdc6f30c6d35e6058818481c3038406f858a9aef09b416b4d758afe16242134d7386d60d9c61c4d71806a04cc03a4d6f898e0dcc20f4d6d808e080c10281ca9ad7170c103851e9ad304ec1bf8d66883f011c20f4c1b83ca078460d4d67808e07b403a4d6581ba03fa6b1c1e30565358606e813301fd107e0e6802706a1106620f84190b15357e1b783da9abb01241b980749ab731042ac8c3a9ab300cc06e829501fd355e04c8537044535561838c928c7f1bcc31f4d5383d2011c0cd81cc9aa3011c0f581ce8cfb1bc433e4d4f8b8216846a34d4d879e01d26a5c5f30b9f1bd42e74d498cc219a42f985f10dea1abc22a84570ad213cc2e74d478aa617826a2c2bd057e01d26a1c37d00e913c627884f50af20b2437286ef0cc9350638286609a7f09ac2cc82d11a7b349c2ec43d98bde1c1a1e9c3d300da0f62290c8a10a4204fc0a089cb1a33170c10382eb05b1148651a88a10a42272c68c82df05ca347451946638cc619a42f785f10e0e1abc2eb84f908ad346668c8d238ba628ca68ccd3f1a45344e69382cc8a4328d469e85f30dea344c2908a329a2728d468c86a90bde1c1c6894d3f85f2261a68cc5bf08ae0e1468c89e08ba716fc29a82f50ba534f63818d129a7709b414f4d39893212ba69bc6210dda182a69ac549070e34ce2eb856f08a534c615d829a9a5f0ddc2da4d1d8b7e14d42e945219a3a172c2e6858f0b1a14842958943145a2784696c1b31a57126419b84b49a53170c10382da9a47348c2f986f50b9615942b585db0596349e3838d258df2198a691c6610e060b2c2b885da9a4309a41644d1f8b7e174a2eac5bf0a6a175268ec2070b860b7c16b826d11420b9c4a14d1b8d4e1aa42f985ef0dea1c1c2e384ef0bad3466299845f0ba11b3e37c86ce8bcb17042f24d1784d60b3a68ac7050e05344e4c385990bae15244fc4d118be21c32687c31d06a934361c1833d0765) (q (ReplayFast.packedGroup 6 0x15d477bc5d91a4f349c1644ef583e206d26d5cdab0b8d37d601c8df49de701f404f4ef186ce2c3a777c5f70d6613821f4c3e90855069e0cc81a69ddb081c16c4eeb9b3a1732774c6130c3d3b9e0f08dee9dcb34a416c857f0a2a1782302c6050c2d3b866f78ee09dc7152c4774ee18d4610e276fc52b0b993b7638686ff0bba176c27785650b8d3b6e2188e8085db0bb468e4ed98a52271276bc2e31a413b561758dba85af0bb416b8d1e9da70bcc68f4ed189ea1732767c203049939862d08e609caf09b472b8d649d9b0e1c2a683b89d970b4c2c54ec98b8e36742ed4ec788863af26cdc4fd08a517962f185e50afe366a762c5a10bc53b0e03f80289d83168c26846af82821aba75fc25b061d3af62d28eb69cdb163c7364ebb87c610b275cc5a11d6d244e13589129b6b14ac6da4eb7857616e275ac5151d19346e2c78d1b0d713ace0d984b09d6336dc6d64eaf84da34a2109c21305b13ab60d984b49d5708347464ea985ce3a9e2c785ca8bfb17f437a4ea59bbe115a6f8cdf103093a8e0dc8c6e9227099c489451d8a3a089a750c0c50751251e750894705c22742750c2e705ca244a74fc1ed039d0b5e282850d05ad3a7603683389d3706cc74cc53109693a5e136858a9d2b1c1c2f785c69d2714a42c685c69d23081c7464e8f8422084c6ec4e8d85d23592745c4e30dd13a2627185b48ba3169c2a785d09d0f346c22984f309f236866d085c69d0b0aec2db4e839a2a114c27c85d69d03134c2da4e79803e09da6c0cd811cf2072273fcd9d0b9139f62a884ca9cf7168c27185b50b6e10c415e840d0676132c26785051b1239e60cd84b09cef0c641a64d0d9af60ef468686fe9ceb171c37a8ddf08a5083e1f183fc8143083c050824c9ce707bc0e44e7181c239be14580fe9cdb0b9c2e44e6b864619bc02c44af89d212ba199c52f066634e2734c6e30e0d399e0ca8d449ccb07ec2764e638ba6262a730c44b0b69397e126824f0416073272ec40d1cb71a5c35546538ca617da70bc13301fd378607080fe84af17dc32982569ba706cc14c4dd197c2102c6734db59b1a17226c8c5e90c11111e2d284470b71097e2978de084bb097c12e80749b1f154c2f24d7b8a56171a374c52f0dd1355e2d48d468da30ef436842cd83fe0b3269fc52b0e0a16fe6c685c6859b0b942e48dfb059914ce34886ac88bf14cc22f85be8a6b14d46c74d0d8be211c2382c3e10df30e1422946f38d220eda377c17f06211bb60fc84ec8dd70e1c22946e784c61b9a374c3371a711a3e347869708191b9e1308074879b01041e646e18a9a364234cc4970d3106260a681888dbf00cc6ab44af893212ba36ec59b1b690b5e2e082d68dab0be469f46d18a8a3432120c5c304811b0601e8d7a8d7707dc70b44a5892a1292079c02d01e512ee24b84ba835300bc0d441ab805e06aa0d3c02f034d0c960188324864700c4191432780620c9a047c02b011d02460158090812700ac0494109807a0422083c03d020d042e01e810a820b00f408240f7805a03da04ec03b0139027e01d809e837b00fc0de41bf807e06fa0ddc03f037503e601680f8865300c419441c1807e070207ac02d01e90d060208340868701041a1433f80820cfa1a2c041068912f624b84bc8d0f1be434345fd8e0a17f233fc7050d81003636a800c8cef1b5433b464b8daa192a321c6d50c85181636a86048c1b1b5430646758daa19fa338c6ed0ce9192637686488c431bb431046158dda185232bc6710cad18ce33886328d371aec34d46cb8dbe1b4233dc6df0db9195637786548cdf19bc33d46a58cde1a92341c66f0d051ace35986ca8cdb1acc33646538d66194a326c6b30c99191635986448bd31bcc2f4462b8de618aa2bcc6eb0af11b4e37485788bff1b9c2bc45fd8dc215e2281c6d30a0501662ff80588bef17f402c45f58bee01622f5c5f500b100362f5800c8bdb17b400645e98bd20032689c2fb0a9605040ff8d12894f125425344a9892a12a218ec0490639367e0238d9e898707ac2614d8783d2361a6c4c0471b11360624c8dd29aef01246c04d6f8a9236c26b2c5c31aed343e0248d0e9ac300d46b04d5983de35ba66dc0351ac9179e0998d588393011c0e441cb808e072a0e6c0470399074602381d086a301241a8435580920d521a7c049069d0d36024834c86a701241a945e38b82178a2f0c5c10bc117462e085e6839f011c0e74099806602620d1c49f03450c7e24e831e81ff00d407f40a580860292268c49b09a1044602281108963126425844b3893212ca267c49b099d133624d84cc8997126c26541b5806e06d219cc03906710b662e182d885b7170c16d44b5893212d22dfc5bf0ba1194601b8cda8bf3011c6e843cd81760f3212cc0590bf21bb43288258879b0d6c1e64e598b1603b43494e578a32084c108858b07d30fa41f580289c5730ac665846f19991a4e28c86929a2304840188e2a8d27145c0468db28bbf15241db85df1a221a4a18ec31d069d39562bd85b49ca7010c023824a9a5f11442dc4b8b971608d463744af9a5e12ba728cc01029e2cfa727c5a5088216e2726c3e30801392e0a681591661336e02f801b03692e1e5c38ce10762336a724cb5f16aa054c5944e47889e16d26fcc2bb054136b624b85470b3a36b237bcdf90ded36b60dc84bc9b0b047c6c24405806a) (ReplayFast.packedGroup 6 0x1a7e07a869f08713e961cd8098845703247d24221844214341154ff982123c5c1a14ff784f203da7facd3702093fce25b81cc9fe30564047c18d011e18da7f7c425086d3fb626381cc9fd7107c0da4fe9874602627cbcf9703093f9e06280989fcb35f40c24fe380f602427f0c1fb00e93f7e08c81e7020a3f7615a8fb98cbe1892562c1151f722b127edc0e302213f6603f80bd01313f5e06d812e9fab020436f43a180820e827e9c011003201d27e8c19d04ed3c8e007801700e90a26144858a811f386c04740f99e4603e27e7c03d1be10c6e18d8338897f1b8c36184be9f9b0a240da4f19823a3c62042c2931ac1020e04180850a3d3f2e25683389f9308ec04e4fc78762027a7e2c23501393ea60168fa89073217c41c82e311393f0e18b84b906813f062058106956b076455a4e1f830e387c21b4fbf8bee197c15941bf8c9a06fa7dec02f023600f41b58ee6835707540cc81aa9f770f8c22084009f733ba407a40018cea37bc000833e9f6f061c6be80f49cef0db473b4d43819e350a69cc2430396007c0524ae580620d8c6f74ab780fa0272537cfa31a7129ae5358ab715ca0a045374a61815629827dac55915513ece2c2832108013ec613e811f01e53ebe08a8ac581aa041255ac2a305650b7655a82dd15893eb614081a69f57049408e8a769f5337bc30b80f49deb00dc01982289573126424f8ef494e302ec0568a6094d72ae4538827b14d52ae613e827f15713e9e061807f1f4b0e7c04c4ab583c2076c55a4a939526056c0a88a66952729c40a68a92949b02c405c8a4c811f184c0474fa3802e016c04c4fa1852a3e5256fcb0f08de2c6256bc07f01492b265648adf03ae2b5a564c1e503b62b227cfcb0d08de2c5a7ceca7708de29d2688c14d01ae34427cdc1070de31bc421b4f99815237ba33bc1290ced3e5e25586349f2b126424f8f2a9f27045c0834f918132007407f4f8f8af6161424d849d069e10b27c6c2cf1f17140422c4f8983ea08927c3c6b30bed1c5e38b871900e91c46388871300e92c6e58d8b1308de2aca7c2c3971f070dd419c4efb806a3bea7c0c37501920e6c1ee4f119a4a0b2a329c0c91e21095632982549eff04ec03a81f703e6089270ac57b06fa3852795c1f303690f361d883cc9df7037469cc0811b652e561c3845694cb0df42fdc0cf07b5107601e841d16b913262fd8436883b29945318041007e2e3c5b7841d098e13242da85b7082e3caa20fc5311a71107601f8b6f00822e3c5328a63172a073401181a1083a107c088412f825e3bea5cac041171e01cc0378f7f172a105c1a8802502213dfe01f8b6f03da07bc21885bc8cef036c07f44258cee1a8a20ec41d084a162a7bec6390315107e038806f083d3dee0f681cc9ef3036c0948110916b163c2c688b49eef06d46bf81f50999084613982111b713dd609880fe9ce7134473984ca91a70f1c1e188d29ee714dc1144f718b4217827b7c0c7019e0ea2750c0cd1d413db6022804302f936866d088269ed716642ec4f698b56395a7b3c4411d793d9620083a307fd3a1e2cb83e11d0d36d66da87049ec739fc2eb4f6187c239d236ec4970db93d662bf8ed49ceb171c6c686ea9b431a646d0881f07c23d6441485251cea0e1c40e4da19b4220ac2348da1105616a42f14f599b423d6233fc67f0de93d7e37e867b0ab53d761e98d009c4f383c7134f5b8a62089a6d0c5d31052149429e85d310521a6440b85991b413d6616b882a9eaf176427d82c88bff1b2c2ff4f559c2e16e27a9c37906713d4627185ba9e9f0cf46b7870b1e9b1a441d94f4b8dd623266e586ff0b991a662e988290b1a208c464882b0b42163c40a856905763adc2db8e4f0862134c271881f104e209429d8699067a20727a4c33d0d31232646485650ad21be46e5870d1bd2209a464c81b11921c1c7a488290b1a208c7458df710493d2622f881a9193232440d4f4789a6094c2ae48c98bde232422f8828919323244134f4589a61ba27a1c2230452098c04c4d2d8a6e34b27a0c32d063d3cfe2bf82989e7b14942e64da7836614c411148c9919235ec2b28da69d5b0b942e648c99e7a149429e86a70b8e16342c788c91182050440d48c99e7e3ab419b88c89d5b14dc75688c9919205044114f3f915a050440a4f3d8a4a3a442e3858f1b8a22ba79dc4d509493ce629285c69e6f163c17185c89e6b1494799c58f0b8d3cc629b83a49e5f0cdc2014eb38a623aca72bc5c31cad3cb611d81ba9e5704b42d880e78222039607380e50b151a0e00580030762027c19f860f8d06183a794c20b038e3c9e2a882489e4b035407b4ec18a0a144c1d443af9d8213b21d3c3af0a160e9a791c65f0c31191632286789e4312e40de44ab8c3a04121ccc4ab07320ce278fc4c1069d3c76011801f02953c6e0ac80f49e33035c0a680f49e2f1a0c3134f15862e0c8a789c0cf07b93c461cf83dc9e1f03241ed4f0d820a00240dd4f0b86e60d4a784c5050a260eaa337c66f0c35342e2ac8d0a9b5714946d543a186be383a1cac3950742147a783c1df005e00f408c8dee87df0fbc2c540e981d20204169814a9e0b18543054f0381d2162a780c0d501e93bfe0ce81b49dfb0a3c07f41e983d20722047c0f30006023a77dc41702213be604080988c13386c3044dfd81e63ba408345759a2a35046fe456d8ada))) (q (ReplayFast.packedGroup 6 0x14946f487070e1a17bc2f88e930b8e11c44e1858f078e430448844f98a06273c4ab89b10b2e377c68a85d709f237ca281c5031399159e1e1852508e21bdc2e345038b4243144dd89571362353c2f088cb139614e44d383c30a4a0f841c386bd1cea1ab46e585670d2219ec3708502a18b43144e790c788ce3b12862c9a712ae26c4861c387217315246b2495792ae174c4e64957934e42e482b89cf21861bd468a85d70b32255a861cdc30b8e14944e550c19a5a266285fc1930886123a85ecf0907ea3b0285dc3e3088210aa85cc9cb0a7a15044e78d57119542de0f5819f047e0722786c6210c923c3285ac079013942ce0988cdaa163185c07b46bd87c21baa253c4a70d7a3a4a857c13f041940760f3901c9e9f02b47a7468386b61a0a83bc2f120ed3f362cb9086833b06747e650118b1e4042805c049201542ae15c90aaa133096c84c50ad91d223dc19e88e08ccb09ac3328e388997169c26544ff8d561ac43728e0109fe0b3a855c1f50541415603890aa9bff154c6ff452d8a5a4152855c06907ad42a629f83c30ab5415e2d490569c7309ac71c4dfd81aa37f2164c1ff05911aa629386a8a14f08140e450a586320ce27c5cd251b7e3e2a851c3c30abd428629e855a9f370be474a4f4782363e6a1e2c3c50765369e7598f471b4d40260a09008a00b066c80250298a260eb2331c26b0282198c814509f878e246282ed05d210d40a616884fb0a0240a284ec3210805426e1c3902aa133080c11150979aee10b284ac36b1c1d424e700870f0cd2372c1f085d909f21162848cd770801423e0a08f36a11b152449350878a9217626c9c26b05f2382c2e48d93210d422e5db8ba502a205745d08ef9165d085610a82190a3d42260ab8b38a05f096c81746d58a961b52126c51b04993d6e1038f5aa10f382c73f4d938dea13ec6a08d92a10b1984164508391e637ec49e508183ee35c283fcce917e20aac63f45fd892a17f4749507d808a010c0ba507784b641da332c1b90cca1964156507b9b7e1baa34dc5450d3541e609681109d2b14f474a50778406369a7c5cf8b05a1366e37d86f50dca377c6cd50758a9641ce6a583d987b236c2838c53d1b613f9e0408fe6a0df09a41424ef785f6152c0ff8ef68d9b15341c186cca0970e1c825506d9c3a042a835c515044d41a62a485d6a0cf1bfc754506583fe0b3a831c0a3048d34e60f58d389237246c49c83bf1245418601b8035053d417e749888ea0bb0f6437545798cca417227bc4f70af21b94700905d8e123d5a27bc4ff09ed416e0bd8177010e029282cc3730851415e23485e28997153c2655055807200dc25a50538b52109a365c4970a8a0e1c36546578b96195c380505189a63acc44f504f8a5e0ea2826c5a30995412e2a686caa093011c02484d08ea712cc3a950478376192c3114393870a0e4a822ce21030d40e624b90388bdb19342f64e3b804a009c71d5043877e404a820cd991b5940fe36d855ca07b14fc81e4f8d9bbe35047c6466d8cda189281ec3bf0ab540ee6ef8458a073166c372503789a63aca0d6c26f040a06b281ac03700660882819c20704da0bbc16d4f43870e1162354c53f0d513cde1c284589daf3d0c04082289b83141428983a4984b138c5fec5a309992ebe6128baf029a2ff21a5c049069600a2369c045008605ea34dc59f092e0cf425f86d305561a6c208420d841a10ba6b2cdb107c237026a6c20d1ac9129e294858d094d06b60d681a287a30f446a64e7f9cfe17626fdcf371bf63b5a818c4d51b5940be0c9830e897f125c25f4e958a4a3a527f7c3631fdd3ede08e8fb68d3f048434f400180820002342c3850d0934f62cc8d3c864f0d74193501d824e0ad27e2c36b20393d3e03e8fc48d0702bc341456d8a923d3a27bc4f70ad9062601681889ed714f47b54ffb815e3fea7e3c0af1f8d3f0e1b28fc29f83046c7e04fad83aa3eb2537c03314dd34e60608d389e37047478d4f1586ba3c52816c11b1e493c860ed8f20a03f0bac75f500583ea407a1ccc37d07310e2e1c590049f9b07cc7e64fcb86f23f2a7f6c1ef1fd9069e0ea81a69e3f0dcc78f46dd8a8a1b72360c1150d8120666d08818883b00ec20e4ad7817a2b5a18ec36f0639361e0cd8d869aef0db46bb4d3d85f234f46c94e959d2a3daa80bc271202d40ae0a08456a053115c1ec85d89c1713bc27a8ef68c8b262c4e882f711f110960fb8e0a864f046c18b840b064e109421c432986ca128c04c838d06521914810502786de0d4a812c07300e207240118110a04700f408d8e0ea043076c25181990351407e25681b4a03b079c0938e0ea03703241cf8ef8a033141428a82229a87030c052408b83f2350a044c08b0112147a7d2c0c91f49405e137802883d3066c0f4501581860f521c8c52b070a0e427f7cfef06453a5e2e18e96a0270e0c1c84da99b52157a808ce6d04ce17f2807c36f069d3fd677980d91fe9093e0018104848f093c28a8246a01b1c3c2ee500b9b660c642c58273005112a637e86bf09513cee2918f3aa0130b8416550078a4a3cda802c095011b082404646d583fe1b527c3c57d0b692b1606a8ac49e03045478044dd9f0e1372781c0eb1e05400e03c90029a5714bc695500381520242800c19903753ffe01883611bdd062e237818a9ffb0dc403a4ffb80fa3f1a7e7c1171f9d) (q (ReplayFast.packedGroup 6 0x1c46020803f15951a4e05c8a60879b03647a3412182420f3455944a583f635c2076c49f093a010c03f80290b0a161c0b4816501d90f36531825982da2c92090caff02420964252849b15fe35dc2bd850f0b0a0f3474e869307f2064c0b5842d15851a4e24d8d771d3a026c01c857b0b0a161c2c0816b02ce1c44521869300ba3962388c57b0b0a161c2c0805b018a3962349c5190b0e126c6bb8e9d02ce10bc34985850af605ac216809b007216045218e5900c2017c399872322221cb4388871f067a0bdc57a4a438b0a1a4c1ff857b093212741d190f31c8e0ce2349c49b1aee3a7424084411609185608a8dfc8c0729ac38c43cd95fe0dd425483cd220912a606683da894b126c6bb80390932127455383b115522abc1ba8f8521da0ce4521838d2006180c30a86a1094a0fe4555835d09522a04205811b087112a604d804501b605bc34944a58af6143c2c28a6907fe3c0423f8a81082a2b0a1e6c57b0932126c2458e650b71096657f8259163e0fd41fd90f31ca90966090849910f2174c43f858d0a52126c43d83cd05be172437e86bf04b212921e6c5d310fe126443c85190a0e12a4114425989aa21f2090caff222a0f345488a9b155a43b455480af00760fd41fd8aab21e629a46b98121156200b40aa8aa3043e086c5508c1b1f6a096254dca431c820fec55643cda22a2bfc1e68b1f07f62a6a590cb2721c62c4a54dcaff163e2c5c54d8b210a1e15ec716847d158538b653c815314a12c8658b83f50af61614213816b08592c5e24d8d7695372bfc58f8f85152e0fd454c809b007215ec2c285870b022a541d883fb153610b472c8e2d14fd2a6e0b58a9a879b2bfc24d8d77222a0f3457f8b1f08fa0e8c8604b058af6143c561c5e108d50f3657f90ed15362c14586911915da445c53c802d163a0fd41d190f3162e2c8409085d3043e086c2308ac315ba11b40ee8559079944660aa8a79222f0fec58e50ed893212741ba90eca22b44545924e9d961a0ec458245f98932127404083a31d3a3fa2071c04501c617e288ac167156543ce2c28499093a0de4879474985561d22761c0431d85444e18190ee8cbb036c6d9464b858a0aac42141bb82320a9c0dd82b50c961972860c5d308c112a60d284a89b2f126c24e8d968bf3127c24e80332181090e0f582430bf106ee0ec82a70375444628785190086011c128510f83ea088a870c57b0932126c87085b6a21b126c24f81eb0399442e0f781cca213441c4a5891705ca2102883d10705ce0b844ea510791560b8c4324a8f950a2a3c25c8a86a1eb126c24c86ec95f70aec7ca822295b32b6487a8afaa20b112c72a5101a2022a9a778cef106d60da45844ef19de22c627c2c499093a3e12881cb0f09722b3a880ca9f09722ac2583cb07164d12a6294858d09523a4a87fc49b093e3dea583cad909722c1a87ecb2715fe128c56350fb828e05246d950f98b0a38ca87bc5190a0e088a87ac23315c139067208159029e299a879cf65067143c60f781ca9c83390453450ef8af616e2876c39b067112f62cd84bca1d714ec29f89fca1d32b1c574827f14f9439e24c849b21cb01b403584ec9fc3126c24e8fe0a1c715645704fb595623ed45504f1b80063c6a870c5b906fe1bb286fc5b921bb0dfc27650d986f60f6a72bd0611cad3e2e058811d02b20612706c37b1c19341e7c587068f3b14946e244b18a62138c258479b888216d235bc6b7008601243cd87b10f2d1ade35b879d090a1e6c68347b19a0233e41d88b968d6f1adc3cb479b8f2e1ec43ce86b7886211043cd90d90d6d436e1c1856c8d6f1adc23850d987861ea235bc6b721af36fc35e50d58a9e169c82447b18f2e119c23287b121861e6a869c3871ac9402617390ce9b031f4c3e88028984b309429884e31b013ff60248ffc9c5f09a48044547870e37cc7178664847b151c11e47038a961c0a849c3870d7a14cc1dc4f8b9b7e2e52704c3e121263e2c16887071c113d0e1f08f429b2f0dbc1a846658b36365a2cec59d0cc9373624a85291b9a3912693c6f50b99198633082ce8e071c0c869856b1a4d434e2ec85650e05434617c8f6aa19f14942e450cd8e1a19a4135864f8b323d5a11ec2f71c7206e4327823ca1970cbc2014d978a8a365a864c53d1ec543162958e6ca1830204014408782ee021c0bd4f6984da41847b44a339c0e28ca85cc2e50b913f861b9834e9dbb32542518c4a9d4734546eb4e8385fa39fa71ecddf1d05379629190a8939f050435c49cd9b3a17724e5c1ff2095270e26a8daa937714f42ee49b189aa1b724d3c5291ce926662cc8d9292af0bf475149119c7a1842465c65d0565178e23385e28f47112c2dc47a186e20d422dfc52b0ade15942df86f88a07369476e85db1b9615bc37c44f986fa3f82219c4f9086513761c28d64886710cc26e8de5137513e627c8387134d13e626e89bb12ae26c423389cf2172269a26ec9a709ba255c4d883bd0e0a1ab46e58ddf0cf61c3435a8d6f08e2273c21885a10b6a134c4e58527215113764cc845f086743144dd89571362232c21984351222273486289bb0a06273c3d187a109f21ad436b86f508ea3a4c4e5853d0a4a157c2ad81e5016e1372488c9cd218a26ec27c86f51d26270c4e58525078e171c4cc858f066e3a6c48848cb939a43144dd8503139e255c4d885971396) (ReplayFast.packedGroup 6 0x11742c487430f82204c29584ab1b961bfc736877320c20b7c76f44ab9a9e423c79b90af0f5d122e1f089a688ff0f847a543cb87c214947a542dd85d606fa16dc5890801096622a845707c20e143da4243806a00dc33341bf84b640d20d4c36d21490626015803b1f3103ce0578ffe81db045c7cb40e39c3a061205ac3f10b1502466e28858809733c41d88cee801306a4025818900960b6c0048001064216141fe40098ba6012c0048053873e1182025c1a90012012c02980b5006603b2029c04b0352002401980ed21c20242025c1a90012012c02990e10615014e10d82590121012e0d4800900a6012c05ac307012329c452e80af15b5014e7d081a90012029c28c801d06060c1c36f404b8066127c24e8ec28013295400480b3015229740258aa102da2b72027cfb30001002602580f3001244341838a81153e0aac552400981e62954054804b0012090c1838a5a801303cc07183a1016a02446cb804b009e014c028800105ba0c1c5558a9f22022a9c18b840b06863fe43408009037d0b76079804b060e2a02079c0e3074202d430040918af61614048842c81c703cc52a40b594aa02d458980e305b7029c86c41a980962aca071ca550096038c079848b090a2ab2079c0b51625038e52a80b50af61614071842d0bf22c4a071ca550096038c07982db03522a042448a8c85b72aac2448b14835311b405980a90096013c02980010312296c5508aa70742090c18b840b22020d0c33e869d086d06262448b1e81e7295405a804b15522c2c23e8b0c81c7126c24e835481230dbc7c7404b80a6029c00080b1015602440258a4d14760e841218a53148e17e452583170972038c51f80f3148203640c483431e2e3e4a0c4c5f91496102c5288a4f08fe4362079c17114a1038e02580b1015628ec0b98a508097024405c804f000200cc10b804b0d26086c55e804300fe090c5758db3159e034c07984a3161e06a416e8a9705b619740718a7515ee1864140865f03122ad40b98ae70b663e7a16ec217157a3bec7d68a7485b702e40258a8901221a4c1218acf04362bac28c8587152e0b6c0a8864b15ed09061628842835302e40258091042e2af43498243159e010c019807f1b66034c10d804f0c7a190c30b80e31512090457b40e395d600cc07140f38172024410b804b157a1a4c1218acf008600cc03f8db301a6086c575804f15ee06a431e86430c2e090454480e381c619745498a75050203ca120c04f055612aa0d4c19900a206a2025c0ab14c6012c80d81711639050e2cc826b1c11012e021803300fe36cc04882430742085c02580a70b0e0b74052822d04820f2c2fc814309922b1a0a1c0d30002126c53f8a83150a2a1c5478199062e3c8421981430c8d17e624d849d201d13261e5807f012200cc32e81730bf229e403f80010946010c0198db301a6090c264828104362bb22fcc21b1525132602780f30c2e190c0d58ad4879702441d08b26828700040188199028617a21d0c37d21e90b76048807f008600cc6d9821701a608ac16e4345862e0cfa16ec0910486013c02880a715822b4c0cc80a5045a2be41558121a08e0412048c0b715c1000657f800107ea2c7a03bce1b0c26024202cc0b11e321814388405586be37ba000caff00020de424c849b1cca43ba000c6010002015458c81db21fe2b4202ac0010c020d14000805903b601dc3008aff163e3e1409082dd159e11bc02a42dda1fe1802047cd371f5d015602a805121fe29b452382dd1f2a09e47f8405980ee000402a80510c022bfc58f8f8502422b7c53d80591f2a09e41488aef02b60e840478a5287431804000834580b2085c87f8ac880ef00043008fa100b343fc16e400195fe2c7c1fd800114ee04847d5860114d20f2c57f8b1f1f0a2c2405c8ef114922a6402c85f9149d0166000812115fe2c7c7c28fab14ee2c2405c8a69005a2c6458183a10c7228f457f8b1f1f0a04840bf8b1a80032bfc58f8f8502420d14090800108de180457f8b1f1f0a3bc453483cb024a01dc01680590d4a29ac21c40919e36024203bc12100022bfc58f8f8507f63e72000c60115fe2c7c7c28ef114d20484000838d148a01dc1e5812505621a547094077963e2bfc7c28ef10c0229a424e849900020e341fd8a4509920ce403683cb024204942fc8fd9013201dc52b802d1492383c54a8a590c163f1a52bc12514e6299c52b8ffb1516182a264c3cb0242049457f8f8514d629d401684c8948b2bfc7c281210d263f64526400195fe2c7c7c28121068a2c7c57f8f851de2180453480010796048409282b1148a298434a8a550bea386c3888a9107f629ca548cf8507f629d453383b114ae05c453c4a6195fe3e141fd83a314ea29cc1d88fd914ad291658f8aff1f0a3bc43008a6907960484092802d1c2528f60ac818c8e23053c7f14695805a00bc0158a4514790f2e87f8710800304840928aff1f0a00045308a6b07961a54545c6a1087529ae090812515fe3e14580804108162c34544816f152e29241fd8a74949305345244a6195fe3e140908345814e1a4c526807f1fd1000609284370d3a19f400080b9016e1a4c5808adb068a090c8814001886e1a8c5308001160129a658b8afe9493035c7d446018af616ea049c601012529165228fa114911976022865c94c30d9c1e58e11086d290e09281171515)))) (q (q (ReplayFast.packedGroup 6 0x190c29b87a707520b8c0ff83811b99012e02587d1045e0f1c3e2820d0aea0bcc02587cd0fa2018c033838d07ae019427687c909aa100a117c5d300961f5429586190b1e06fc3a6806300ce0e341eb820d001e02940098065045e094c81a82df05d61e5413481ff210a08dc1198e070d0108be02585d30faa186411786d90bde08c2117c04b037e1d343e885410ba61f54295855e809706fc0258757077e14fc2e987590a560e0c0318067071a0f5c1068619002600dc032823904621bf4348867b0766156c19d84d3045e132c0e587550972310a11cc03919e508c62958f32845f06fc01b803909a6128c3a9404b841a18642e9822f100a163c11883bd0fe608e4349804b08c634fc3f0404b80c6019c1c683d7041a003c0df80a50066005401c85d1069e012c1c78b288d2708340df8013002a019403383b10476119c2e881cb069e31d211cc22f04620ef43f9820d006600e42338b45071e335a118c06300ce0e341eb800f037e02945c9822f0ba6201429586190b1e018c033838d07ae08c411c8b110d9a1bd46bd42318ba62014295806300ce0e341eb86191bf61e9c39a82e705d632f2117c06300ce0e341eb800f037e029401b83bf045e08c455d8b6118a20ed6293823704721aa436686d6846300d45e1861904fe32dc30c82811996174c01983030e762d340ac8c3a845f149c30c858f0b8e0efc293854d0706018c033838d07ae083400781bf014a004c03286fd0dea1a4433d855f0ab6134c11883b514be0cec36684cb045e1a060e58b6684630efc29381bf0026019411882350d9a0724566420d841a1f6434086f51bbe083401a80390d7a3eec3f44681841a202c2e988130c32163c80487428ccf1494325c2f71bf518663b5820d0ee6018c00a80670c321d9432587631c0e0f6c3b0834d0ed20f0c19e8cf68c97083482b87728c33186410685e30ee5186610685a10ee515d60df8013002a019c2ba423d83fe08f22d3c1b90cc9012e0258b8c8aeb153c2d385d108c60d3473944058b123b52106c5d3041a192c20280370f160bf462a420d880a192c01a8039041a094c81a82df05d60bc43d6876f0cba165c7dd87e4841b192c2a58405006a00dc106876f0c320aec3c587ad054207fc16f8d3c841b1014402864b037e004c03282f30ffa148c2ba81fd03fe1eb41758ef503921e2c2828dd70e161b1c33d9031041a200c2698bfc8aeb101440282f30ffa148c01a80390aea199c36b820d09462ef4140827f19860c046574575880a201417987fd0a46192c2a58035006e00e45d990351dba0a04175855d0f5a1b5c17d85748ccf10143258ea30f1519761348ef68c9710140df85d30eb1190e0198037040e0bac7b9463d85f618f2202c65d080a1bd468a86430c9637a232ec4050dea345432190711bae1dfc01a80391f75101620286430a4a00dc79c8e930b9a163c16f865d1a561d9c3988e3f1d5a1e7a32ec0390f723a6c3af4405880a190c29e865d20e206fc01a80391f76199a32ec3c70a4a1c2c383867b0bde157c2e6825305be40d2202c4050c8614f401a80391f7613743ee45f9878e33fa202c4050bf2197432185250a7a116c39287b50d4e165c6f5814105ce1e4c30c875e8cbb1a0432185250a7a13742fc8035007235ec2e6858f05be1d8c32e90608d031bd468a85f90c8614f40df84dd0ccf1d3c6eb877e8c8706fc3ab854b0c8600d401c8fbb09ba1f8232ec5891c65192e0df80350072165c7dd874e8c87090c01a803700721ef43b58d2b0a6e1fec294864b0c86165c7dd87e08c9706fc3ab82fd0f09190e2c781bf0eae152c6fd8e7f0f4e0b7c1038ef48c7b07fc3814619806a00dc1748d3a8a5b099c26442dd9bd209966ce8f3884b31c2c33d90a0841b14f42ae41bf806a00e41068fbb04b206fc29687df08be1ee41c2852d04ca359429e87fa84b300e401a8fbb04ca00dc3c1877f1a5609620dfc039041a00dc0df8e990ff906fe1328599041a0bcc16e81bf05e21e7c16f87670b1e364a179c039006e3a62106c619041a099401a80391f76101422d845d1d261f943df83851aca14f4402420d8c3208341328039006a3eec3bf8e930f16117c12cc77b070a359429e8784841b00e401a8fbb04ca08343ee8e930fee117c3db838505e5083631e87070e1a36fc2f88e930c86117c01c80351f76083439287050e55083601c80351f76096409f803302820834200843108e6191e0a7814d165d08361ef85890df208343c94643807200d47dd87e51b7e1af43ea463d84ca16642eb8de90a921f4230cc039006a3eec37a8d1504ca18643bf90710f09186637a8d411a2a09942cc863d05f209ac30c8f568c7b099401c80351f761bd468a82dd0f3235bc3ca461985be06fa302c53d0c0314947b145f9806a00e41f1843d080112ae29e84dc880700cc01c8b5319ea0e3c68142f39aca14f43f942659a9e1e4417987c11a9e00dc69587ff092a00e401a8fbb0fd2167c1f0845f10261634294874320221dcc71b8eab04ca1ebc6cd90b885e7353c01c80351f761fa425587051b961bfc355838d0f22167c1f080370e8617e43b98601080611841798df88c03353c01c80351f761fa41f087910b3e1c143558dcb0dfe1d0c2fc87730b1238da2fcc267218a204c29687ff0993125471144ab9a9e00e401a8fbb0fd20f842028e3308b6) (q (ReplayFast.packedGroup 6 0x9ac17c864e944b3ac46eb49cd87c610fc200400f8086003a4d3c5b107dd130e1b383cc86830ec47fd860f068112960248373094912b6272807483630e6c064837502623e947d18075004206c47c1431b824a387a10ac19b0986011c1bc84ad042a1d0c18d456d8ada15643c2497998a632a413f8bb88d2b050434a497182820b3c3358d4a92a306840e64909908a21cc17c885691930bdc42a481384d209ac484480b8b3216542cb8970900b030403a47e59e061f92043c0870295200e29e908c8fff11041f185a50cee37847f0842c8ffb0c847a980011c7519a63348dcb21351fee05f80c1062105f67b6817d02ee02fc03a47f7808e07bc03a47f387ee3d523f4ce8121411f9673c814a8fc323bc1df88da8fbf0f1c1de887c8fbb055c5a847d9912621ac1df88768fab0bf440c47d18b4a42ea3e6cc011826156460c47c98f921f3419e896d05f2282a3e6c96305f227d23e4c97905f228923e2c5a520b216d23e0c7c1138225fc17b88f28f831f0446382fd12a51f0617d82f911751efe0a090728f7b077c6c247bb9e463f4c0a547b989e6115a3dbc94d04ce242a3dac95d04ce245a0ddc19903751ebe2d289508ed334946df81412056115428087688f5b0c841ef83fc8f57163c171899887270e1429383c70726115a2a3c1b90a8d1bde23a86f70b991e9e2c583fd064200023d2cf4d0d591e7e0ad8b388eef09d40a38d288edb168470390df0b6d1dae2c68d3e8ebb14ac46487048eb7099483847219c7a1bd238ac26909910a4e149867681db02c40a780ec8d5307dc0f982208caf0a6413781c8872711d40a7839289a312642c5412185d21aa2002c13f1a95000e0eb8f0d0c16027400180050241133605490450c850ab6155841084a3168c15882bf057a0ab40db84d1099a094412480c10e5517761b7901485a309ac0a082d08bb7168c2728e468b8f174c38689bb0dfe195c2ed85dd0aca13bc2e3898a8caf1c346ee45ed807e17b433644c5898a354a319c191031e01d2318c0cf14ca0ccc1ed462f808602f425245319d6a3dc20b0c2eb0ba60b7c017802d05e214c40b087210eba163c3178e6d0df619543bb82848c5f14943d241618ba60bc429882df02c21c542c786570ed505862e982f10a620b7c0a0802b005a0584318862f0c6619546a087010ed63b4468b875a8a630b7c015802f005a1ce43d5876d04d205040b086310caa14c4142479b8a4a3bac838476b8b1e1daa3bbc2670eed1e660d783ad07f91e5622587938b4216e23c8c4d50f091e2e1ba83d68f0b1b746db8d6e8f07150c7a4477f8dba435c361477b8b1e099c25f477384a636aa3a6c58f1b691c4617e871087a30afc15e874d07a2124a3b7c5b306251dae017802d05c641ba3b4c577059d14c62b58569005600b40a081611f1a18ba177c531040e0bbc81981b31a5a3b5a3b3c13f08ad1d9608c82a50d8a3ee46b1476381b205123b0c1cf03a201cc013834e8d1f166c19e8545070e0f8434783b2801f003c706475f801e43ea3acc00f1ff90d2e007834a87a3003c1e84757801e405a212c00f08491d56007900a8117003c0454753801e3dfa3a7c00f1d1d0fa600783e884bb003c12e474d801e399a373c00f0dcd1d2e0078e188d77003c35d4743801e36f239dc00f1bb11cd60078d668e63003c6b4472b801e3572014c00f005101d600780748e2306e438847258b0a427400047118cca36dc7e64703839e3a7c0f785bc8daf12542c882670dc51b464e690ce8d9b003c1bd8e028d8b04640824077816201da076c0d901d906ee0ec81ba8d5309b472b46958b2e38222fec58d0bf90c8e1df832281e700ec079469385f24332340c58f2011167617b859c868b0d641a2420d84da083201ac371006919b60ea90008c8702a485a454187c615021e2c53f0789190629390428c33003c1bf81f91c3115d61c78380875b003c19b83e71bb236f404a83ac8a9b0f8c22083fe8a83012402284410b4a10b2299c7050a661b4227cc00f1a890cfe00784f8800f183433a809f000e0cfa265c5230a4a260a25dc11f04fe0aca259c1331cdd0bfe082866d05fd020e04c821d0105128e1f185a51c69105e25d84038d8a0eca1c0c0b10e210c8e1c1853f07650bce11b823518d9090e5b88b6904662e1211cc5a50f3508c612d8ecf048e361c80c422f976e05645a14229804200940a5420d85de0a620dfc3630645069e0d386411e9d04be0ad8fb080cf00bc7734013829e004a032c11b020d018e3348e011b961c046f184588097003c03a842503f216da01cc00f019e022c21285b6806f003c0228e30806b105c097802506a100ce1528fae802b2e4411d8c78802700ac0588fce8023141428a8228801f090c02581bf006a004c008800f002a1d2a009c037007212ca007c035002601940df820d1c0e072c019800e806b0834703806500ce0bcc276403399da08ec6404011841a381c008804b0066005600a820c80671eec26a87b8801f003c03181bf014a2e240098065037e083470381cb001e018c0528619006a00dc5b68b6516ae08cc140827f16ea2e041808b7c802b018c019803900ce3b147b885050a263b041d6847b07b5004610690c704621fec009800f002200546c081bf0eae1534031806707b608ba118c04b0f7a00dc695422f807200cc02587bd0ba620140df87570c32) (ReplayFast.packedGroup 6 0x18747d7810501b22e72159cbad14ee320c1598c8c89db2d9c6398c5d188631c463284ed1751175652e8bd517ca2f9c5cc8bd916b62f3c276c359015a1ef2239c17f09da175416384cb1506173437e86ff0cf617c42ae8473117608cc5c545d594ba206c5388bdb173606ec0578d8489db31145d58c6f18ce2f4c13f82b2878f1db410f8e9881830fd419b84ed03ea0302163c2ab054e32aa0ddcbe117a60a8c5ed40c18182316465c8c7f03762fc211ed0e5066e3a82064ca7b1d41012e187830d018e1092001c00308f24302001c44b089e11440258003047a03247898d4f0fb20c347038cdf057a354416388050029032600180c8847b000c21880c91e26032c18387b31c0e05ac34740c987a62a2a025c451089e112c2d0800300962a6406487fb0ede25e2025c451089e112c00185d50006353c2d0819107a6381c7728a8b04a61fec0258aad0d6e2a441e387f90fc20b9411e878095170c2c2d9897894f30a6407f4a499a3a118205acde1051602d2146c3d312f1000e00183f7000616842e0828c92f333fc64f85591a110a3609a8b1f0519246e09a85a10b821784287828c8ff7031c7d1804a8f9b3b74651475381e2309a307caa3187913465e38c3d029a305217ac0751fa613b400d827709a10bce5248bb28487139c03a41a788a2113c83e804b0621030617982431552323a001c5a11a8e11442278003008605b456b85e10a0a1454060807500961d4c11281f50b6d03062d08d4715ae112c05380c1034e16cc3fd41a787a61f3455382f508c22a2c5518a79177d000e228844f0c1e2ac42d98003062241f437340f19766053460040038c1e11442278ab10fee16cc22583d30b42351c16f84310bc205ac2e9854f05e20c14175868f08c22acc03a81f51236315c63c8b91177e2fac64c8a6d182202b40d380f10005246e3f0891b05e6090c554897895670f4c7d186b715662efc5a5815318212ace3f08a9114fe0bcc11e4ab1889e16842db830320fa13e2553cd5b184d1c9628780e68c1f0644228844b0b42170458280e702e90e9e1d383ed07ea183c2c543a78e4a0e9a54dc119154d2a6654c8a9b1682053c6034a9b82a22a6a557cd5312a20a721d2c5070a2e0e9253dc3f51e111a2e3a1868b14f5084e108877704252ab66088cc702ae2d2a554c23b18bd1d5e3ab829a954f0a9c0014aa582b21f6252ec03d14b92a8e7258b9f029e2cb2550c2e105ce256a54dc15d16612a666148b3502ae2fd2049c0931af12a5e41b889505c62172179c2f304852a2e3ec8baf0ab22a2a091c1231b052a560f589509527007c0da4a91878e1fba146c28d1bc112d624c83f90a3a12d2347c7d914da1a3a28ec13501c23bf405a450b8a161472547c50520d51f663ec87df0786219a545ca8b17462cdc0a98bf686a70dc41a943a787de0e9a546c1351bc10eae29b83aa9517392c5e24a899fb605ea543c53d21d52a0e4be83c312d129fe3c083c30ef929ee014873b063d29e652f8d7d1e3129de5d68c8304fe311a53ac5251ebe29ca524c11d149129ce2c790ce94cf3fac77f8a6694bb010452e4a7186b60d845f1491b92360f0c84f4a6d94da329c5ef82a718d529b65368bd905462f42536c2a505563192535c41f1afd154e2a98e5e94d3045c836818494cf127c2c547b3808e07ac03a43c7878e0f0c3d94a4f949e10b21eec1e707b9235e5718ae10b15201602188048aeb300459f85751929234e02380748ac707c40fb82a08ac3010c05e8074856f158c277856083530de418c81a909c60d3a07cc1e301f1047e2a8904881f3047c07c82b68fc3234c3f088d694c70e6c7e54a6180920db403a4a5f823a061252ec03b16b1296e0968fda80ab010402a47ed8fda13543f743dd86d6360a064c0c907b91d9606c876494b304740a68fe51e31295e3608ee91e0129560188e6a8c1f141c28b83a8851b0a3405a434587623fec3078344851f0a3c2c54a53830a388404e4a518eb20dfc73e4a4f82de109a526c1eb03910ace08a82a500663ee41594213842600a211ac5ab0859000e11a8002949708dc155800293df27bc4d188db0b3a258a234c5a10bc211a42a78352948f2ddc1d88c96909f077c0f18c4a90372d740b58b968d9f0aec3d1468b865a00a2161c58d1d910a26136828910860b0c40c82fd10ca216482b8e0710b6151c21942c384da0a2443085d310c614946a788650a7a0aec391826f0afe16dc75b837f058634bc12e42c39086353c43285990ba6218c391830b06220b7c0c782c310be16347b145e3878614fc1c383b30d163ce2299c6db21510a262bf82890bc6353c75c84310882381c34782f7104e208440e881f0a662092347c84710962144424884f0a670f0c34742c79042206c40e881f0a662092144c2f105110b0e27484e309d6442c83180748513291c17c8289112e0bdc4158a4b115241dc1188881113e026c0b681650a7e0f0c24a8523070e0edc34686cf05860b1c6044a4b948e0be417b8ebf10550a2652382f903260bc417b882b149621cc2c485870afe160c101853704b6088c14483089497291c17c82f71056064c178838d0b12161c2bf858304b60c2414482311fb20882523c8510ba6215442985251b8a211a522c28b1ac129061f08e5d0d7928fe2218dce8daf1b5c3834a3d891e123451dc137019a0cfa327cd411a2a))) (q (ReplayFast.packedGroup 6 0x8dc11d8c6082a72ffc59e8153176105f6073817c83471e0c49d89bb06fe04e40c887f70b5a25e41e3816502921f1c30c80750616091c27584e705aa0b4c1f8855506a6068c39d43c7827224ec4dd819106fe1e0c2e185ad12f23db4819861900ea1d7c54681f501ce0f1a3c1c93b13760dfc09c81910fee25e43c181650f8e186412387c119d51e0e49d89bb06fe04e40c884d312f210c47b6861900ea139c1a987c91452281c4f8852107c21e0a3e4ca8706160b7c2e987c9101726fc40589c08f9333ac3e48cf894df28a44498a07137a23bc2cb8d12937729c40b289bb12f204e453787c780921ec43e34a7192f23db44dd813914df0c2c52ec44f0dcd26ee1758979060a26ec0b285b70b460d4c52e41c38386091a52ec3ab145227c44de897b05f22e1a4ddcd19060a25e41d58c17112605044de49a785f21aba4bcc93b08d51fe63fc8896928f05044e0480b901637aa49dc0030862381c50389f11442246e2cd833d1481245e0548ff491f71d3c21747a78b0e16143d348eb80e201a41ed48bb977e32d413e8cc6903701ec03e8b2a90270de43fb45af8b5e162a362c2a50d8920160a18a2a845f2a5c11787fb952e0b94173890e8d530b943544143941226fc4be814102851fe644a888310ba212c449888f07c2165c1359071092a163473446d5937223ac36a89768fdb289c511872509aa28723f2c7e11c8d024e05880928fc315f41fe47558fb21d523efcc3d02b62f1a318c63107a51f3e883891705ca252a1eecaa111f50ebe4a3883d114e0b8c430425984b226ea0d1c1a3075d049e09383dc8f7b3adc2bf8d30863f441c420424b86ea0dbc18f41c7838e092a3dac1ed214d1e062cb859912d913de2c884f68edf14f48394205840a00a23b6cdc31d0d1d7e28c85870ebe10ba3b2cc1716a2054c5e44761812a1a2a3aac7df10dd1c964be8a23144a23c238bce01201916562ca8e691bed1bb64d589690daa2382368c9bf11e21b544be46b79b8634d42e5464389ea39b20acc159187d182680186090c851aa6292863c8d1f0a945da4159979205645a8465d8a4a37b232dc5251b523cf2323cb8b046608dc5b7434186b60d021acc31706b20d0a146c28d1765001e36080070c4517b631b8f8a8bab045c0c2410781b2038c083455381b23e4a2a7c53d0da1074674f81d084e7051c13944b390261ed206fc0df0965147629290a88977077c25d407782b201da28ac1151e49144e1f290ca80730dec01c44178a8a105a286c5c30ea913b682086da834707d40d144a986f612a21f6cbc907da32ea25acc9317ae0a946434473898e1d82234c5c31d950fc62e182d30ebe162a1f7c6c10c3a18d452f43c799762f241e383ed84fe316a1e3ccbb1942305c675876517e50eae6808d0b194109be282850d049107460f481d104de0a621d3c5970cb90ca63bb903301fd0bd600f819f0dbd0a1e15d8312845f26fc170893a817702bc05d8b76841b08bc61540c99b16191c0648ba0818314942938870816b0a1c63b404b82ba056c5974017890a0f4a001cec5002e0fdc001804b07f21684225844f1e1e37042f040038006005c06e81350b821684025808101fe29bc05a851d041a052a025c003002e012c2d9844f0b42170470385e10a0a145425a876d0dda3e22025c3f107f216842e0841f0b6e02142f086a90a1e00442c582951dfd005e225804b06f63c3c0258003002e16cc0604287854e2fa200bc5a10b6e0aec001804b06f617040b383d30bf62c142f0830f002e0b4c3f240178a1e269c2c583ed002d03060b38a650621012e143804b0b66000c0b380c106190a1e2d085e10ba642f42308286851b056459f4273829209cc01442878b42000c0b385e11e120e9a074c7d91625012e00182f50b42178414390bd0102174c2878e071a8e170472386e908a216dc15d82bd039e0a341d183ed14ce162c074830f0096031c1d583c706522f0461c815b19910ca61948ccb02b62f0a194cc31183a0ca461043c7878e0fbc66a815b17950fbe3f683c30f9613543e743c79882307c619832918450a3670381cf0bc2143c001816f0b8237041f780e9061e012c063828d07571c5c394873f0e5a14942c78f60851b0a3461b8cc702b62efa146d07f14fd0a1e2e98461050e11442d08e470ff60a32143c0030b42178428785050b820eac1f6858b0b6e118468f82d3050e1f921d5c2f5074f30f45a78cff154a2f1a17ac1670007119c00142b39c0e154a13bc14d02b6302a00dc01b1945097e29b83ab07ea0ea211ec15302aa2d0a0d3c537044d03260ac8b328183086c188401b98c612e464b40178a0a40a2001c003002e168400d85b3034d006e2d08451089e41f403a82bd0b6d000e22885a10b8203040018017003605d2060c7250bc1006e03584510b42003c05e90bd0bc1005e2d08451089e000c2e084690bc205ac0b685150a26143c2a780c11dca03241ed80170b660c2c0fc86ed1a5a097c1f682f4802f114422786e90b6e02d427c82bb060e006c00b80190ca209dc36f83a68193144c28280cd018a0322060c5a10bc2153c29c85130a0a29746a38451089e117c21882df12360c0c2db84d3047a0f6c3fb830501820ea40b083c703a613ac0fa847314da175427682b30cb6329c5bc8cad180632c4626823700fa036418b81990bd9196e08c82b50cb6) (q (ReplayFast.packedGroup 6 0x3aa46b7894085af0bb416b8a0112260b344d442ed85ce0b9448642d78a4a3cf437a8d1505ae41c44d642d78b3e09ac0a082cd0bfa0c244a042838dae35ba0d1c5a308961b3c2da84e30346256c4b4898f120e38944c18141070e165c170859105d9068e0d18283131a259c2cb85491bd50a0e2928f3d08fe1bd44b58d1520e1068e17283dc823f040c0d1811f11060b5c44988771c0e224419e859b112a14fc1f08d4f0a62208441b884b03721dea0d1c5d302060a0c08f81a31122353c410885d0f263ae442582b1045e1672081c5d302050ffe0a087b904910fc61f083ff0dd5088e746874f1d2d040e08f82230fea1fc450389f107c20e1c35e86ad0d561a44363869712f6167c7038a210a8a0cf433286dd1482424c1d9841103b60dac05781031c25088e111897d0506288c08f8a0913e60f846a788f10372199483d86c28507381c08f42238446047c0d185251c0e14c42d08d4f0b6a134c1f8892d050619fc73643f188ae1ab46e586c70dfe39b41f8445787c2114c35e84fd1246105c4b1445595ae05c40b680c88493172437a8ddf0282115c22a85010aee1982111c223023e068c75c4223823e08bc0d185a11a9e381c2da85b909a60ac44f784ad0492088c4de88ef12f6167451042498492243a256c9bf11e2288c2ce897c84471a0429286fd0d8e11fc141411f8ba6047c11184ad112e220c7559033104204fc83a44ad823e1fe2111c4ad1a32088a259c57f0b7112b608f855485db13fc22c4223823e22544498525023e225c4418895106e1fec2c785972192224a08fc11f05da088a20bc59f2021088e111811f0da2088c5158a0b0b1e0f844bf859f04ce366c75443ff9b96419a184c58f05ce172480886f509fa40ea113d10b0b69088e08f82ed023e3a4408f81a31a320bac0a38ed50b12088c1ff80ff1c2e063c1864223823e3b542c48d19027e0bac10381a308c2088c11384ad14120b9c49642278f8e1e042568a07141225b4496841711c5088e29b825b0462088c11381651eca179c18444ad8f8e41ca20bc5250b1e3a0a1f8c9370dba248a1d3c33d082d0b360a0897109f641ca165c1411e85047e2e9811e850725b44718dad140909462bd87a684932404459859d126d07f604d8246823f11ac08f41c589a628920bec2e50be5047e08f817d045e07144e082e5145507160e28a09144e26fc4be8a2321a21c2c36381fd20ee27cc4d88a1c83fb1fb481b8724838b0b944de89af0866071483b89a30f2226e20e2c2e50866254c3e088c7144a40dc2a7417d823e05f45048a2b144e26fc4be8a230b3e14f417c826b1a7a3bdc28088f104b627cc2b68c9082fb05f4505886b145105f60be81c5137a25ec4cc858f0b1a24e483b8a1a838b047c0e2853d101605f41d3858d20ee25dc17c81fc82fb1f040be81fd85e232fa0bec7c1059614940be9083138105f629287810f8e0b3473f87070b1e349448788b31c72240208fc17d023e0aec11781fd1452289c4de897b1272163c4cc41fd857608bc2a88249145626fc4be87810a7a389417c8d3d0af207f432c825084930aec11782bf0562168c0d183f1141627044bf84b3127a167c2c78a730df6195414180ef04923a2450f42498aa21c541ef825b04063b3c2008249014639dc409904c87e30aec11782bb038b0e9c2c7890f1202193c0a1c6f51e79047e0be85510b46047c0d1814304b6080c76784eb0492028c2dd818f038a12b20a1c1a31276050c5148a27137a25ec50d858d1331050e0d1893b02860fc42e78a0a828728ac4df897d05f2050a2e7c1a312760fc44e0897f143e09ac2cf84950b1a391437d83e10dc90fc629283a70b1a26e44bb864f1a4d0e9e29e87810c010b2e1178a6e82fb1aa41f882bb045e0e9c15e82bf0f82168c24d82cb15fa176c0be42cb845e1f0409f82ca87e31f040d1893b07e220142a7c2e5137a27044a989b90b1a3a521f8c1a312760fc43e088050a9e251a1f8c7c107e2173c4e08a29143e25fc292858d04d619840ff88f28b9f1e043e385cf0da91aa65038a09141626bc35488e2874f28a44de88ef074e24e249dc5a31ea121ae51583cb13e91e7e0af879e834724ec0d147f9912e220c44a889320e21c1c2f7853d10ba401c41b84dd10d634b43fc48fb8b3e09ac37247ef9b961bfc72247df976e30ac0a68c0a8f93394461345658afe039a2a7ca6f0f9215942cb854f135e0bec47147c99bd61f1e29e8ee28f07071479341a388d6068a2aac8831126155444b475189de1732368ce91127915c619d868a8aab04fc3b744eb85be0a1c11741a39d8a068a273c7df19a1133e6158277176e12a61fb8cd0881f07a462742cb85960fc2166cda31ed6165c4b642cb8a4a0b2c2e6856b0ae21bd468a8da311e60b344e043f18da228aa165c5cd0dea34546a082cb138226f47b5895287572a240bc41a388a20eac0d186d314b90eae0d183ab0b660c421d5c1a307e204ec15e817b001e0eaa0bdc17914b605ea1d5c1a3086212a40bb81010756281c51489f10b2e1af472d840e89530fc415d85d3027e0eac5038a29144e27c44bd89390b2e0f846a582670b1e4174355869b0d2e13245108e7b14350fc60d18310878f162447d41a3827206440d182bd0eb20c1c2d985b1089e1cd427c84cf00861fbc123801b0c8e1d420d1c4a903450b560568a9a85a7) (ReplayFast.packedGroup 6 0x1b246df8e05172a0edc09f809b1dca0c0c0ba4041813205ec0fe82b71ee214e40208ea90dea377c5ca909b027e34644d9404185ce163c29283c30bc61bdc32d804102fe094c0c08161061d0606173858f0a7e14941e185670cb6060453a42b7813227ac6a788d913d2381c34089e70dfa1bd437f86890d8e377c2f8839312c2275c8188dad1e8a27920fec17b03fa0b3404c8d4f1ee214e41c386bd0d5a1a4433d82b7146623e42a3898a856f381c2d0800307861c0c1db83b3013642b43238e81056d0b361f881fc850716842da41fd82f607f414189ab04d20b840a08d4b0d6238048328d4f11c10a0e3eb875f0b8216847628d4f1ee227fc47089691c0e14e400189fb0e061e4c2da82bf09a637846d684550d8636643238dbf0db615742798df283fb0b9c2c78ea90dea377c0fe828307fe26a2141c5251d521bd46ef82e70b1e0f841ff8df309fa105c4a741fd9d521bd46ef8de71a9505ee0bd81fd126205ec0fe8921126a1e7449941fd82f607f449490c3129507f60bd82830eda05ec0fe80990506252429f852507860b343e7847e859b1dd435e838708fe1ab416f86911dda1ddc10883b3029215c2141c92b124e41c43cd870705be0bb46df8eed027e1ae20fec17b03fa1db448f81fd01320ef4236846b077107f60fe892a830711842fc417b830605ec14182cd136a0b8450a897521a21da438342c985f61c5c16442cd813205ec754818305061bd468a82cd0a92175c2cc85930dfa163c4b9867b0a4a13aa166c2e70b1e12b44d0428382f6060c22b90c3059a26aa0bdc1830f9e05ec50c89b713da09a40a0840d2135060e0c1828307b227ac50a82eb1dda25d409f8d071b5d0f660c1828305ce1adc75486f51a2a27a46d7896085070a0c6b787071b7e0bac776813f17290ee61e9846119f90a0e22b89ff1bce1dba0c1c17b143227b41c38ea90dea377c1dc417b82f6060c51b8a03067a1514501809914720f0c1c387a50d79060e75486f51bbe1af44fe8a01092e14941f0841712d505ee04c817b14320f644f68a171d521bf433d858f0fce1fac29f8525078629d42b3855f03031bdc1b581e503060604770417b8506280c04c846d08d60e1c35e86ad1bbe1a4433d86b51472168c29f83c3076e11c423a809b086205fc0bd85bb1276134c6f28a3085073aa437a8ddf0d7a0a0a275d0a91db6159a141cea90dea377c173858f07c236d46f989db09e613f47458417050513a61f08d9a88b311641f0872089b33f6430742cd85c20b32258cc85189209fc5d844598ea237aa166c2690599115e2c78e86883f163c16e433389d20cca208c2bf0dcd0cd62748335083d10366a48dcb059e1bfc32143d994320b9c49a4351804e0d421e2c1d51c250f060c9901e87731d9c68c41fd9d0e163c48c880309b9026604e811f0132064c1758d191b760c34522845b09cd02660c982eb1a3236ec187830d02922914131809903f90b2e225845b1a560cdc3cc42ad8aa24132105c4970b29027608f8535013908066158b43029e302a0e3c20b038d07f6845879f0419068e5a78cd102be2f1a096c12d01cd050e11d8ecc813b047c863811f028602740d18a17143226dc4f68a13150e0b940a0844b0a4a0e1c79e86fd0dea1afc344867b1bbe11641ef856903fa277c22d83fd06420cdc79d8a0c83fb0efc320855b0642134c26a841f1419068e04e8143034627ac50889b51bee1c1c6df909a834702740a181a313661e744d041a388ae27a4507909b1b961c346ea82f912e502760a181a303fa28dc501881113aa28e419e85450b36125c1f0838705961ab435586910d8e1a5c1dc83b3078a1b7420684110aae0f0426c902313961b2c3058201013907f60d1814303fa274c1728a01146a0cf42a2859b101220341f083870d7a424c52086ad0d56372c34886c70d2e1bfc1d986dd0cca10447228369015e076c08d8eee83fb07f44d68433067a1af435686910d8e0c8c4d886dd133e3d144e441fd85ca149423f82e507c2050479e80630dea377c22c85011a2e25aa0d1c1a303fa27fc2a489d107b20b2a0fec11f0286068c54381fd21a626aa0feca870b2e175c3838dbf03fa0b2c16f8141205e1bb20fec5970bae1c1c6df82cb0b2e175c3838dbf07c2050422c85011a7a25a20d1c5970286068c21981fd135225641f0833d0d7a417435686ab0d8e1a5c156866483fb150c6d887071b7e1af46d887070bde1a0448684dd1d26264469689a48347050c17281a30962152427586bd0d5e1ab417c86c7130e199419e81b704b607f484944eb85ca165c68986af05f222f2258c2e5134e259a0d1ca870f7d050e08f81a3096226dc50c82e5142e050c4f6838702823a92258c4b113d615244da897505f216642ec87071a4a38bc1d68932896312c44d989e905ca1ada258c52508ae37144d0445785ca1adc172896105f216640a08456895b26644b041a38346047a22bc5250a7a368c73f87070ad63c421eec1b309610c261728308875b168c36743098c9e382c69342d78a6e0eb2141c96b130a1fbc35e41a387c2068c2cf85a30326112c36787a30bb616d415f84e305ae0c241c3828307ba0b7c170830f0ee21b9a141c59f13aa271c141891487bb050422c86ab1b961a4c518871512950c2650189ab125227dc17c826b05c213da16bc2d70d7a372c37f870d1d26))))) (q (q (q (ReplayFast.packedGroup 6 0x294a00cc07314a10026067837b0849000600080090af600642db83a106150006074800106420e9401c804f04a2063439787290e4e0ef458540e98012013c01c83f704a2161c24c80191a6203a2004c0090072011c128850f0a320c147298ad90e2503a63288602809f15ec2dc80198072017400c800904a20c0c15d8f950e3203fc112403983aa002407c813901d203341bd8075009e141c2bd85190072443c2db41d581f200242bd81d5043618642db421b809e03e418581d580120c1c2d9825100020c8424c8b2111360aec7ca90fc81f315ec2dc80e980120c1c02785190a0e2bea027c57b01d2013c2db40e981d200242d9861903aa03e458f418d8012120458e40f987ee03e2074d1130011013e18180098436438458f800907ee2c7c10d849f031a161c148829f042e126c7bd8507001207dc2d9813b04a20004190857b0a2e013c7b780e90751013e10d849f09363dec0fb80090b6604ec128857b009e033c074c0390eb20f12027c0090b66126c24f8f7b009e0a4c24e834f04a2126c58380e911410f1624d8b070e650a4e2278008852300242d98507031a086c55c8d1f04a20004190858709323b5457890fd107108965788a7d05022b1a10dc18d06260aec0c68f9521ed07562bd8499093613942db418d963e00241fb857b031a086c25e818d0af616dc0ea8008843706342bd85b7044a0a442e980010642145c283821b07521182148c44b00110896004818d03ab03e424c849b09c903e6128857b0b0a161c46b8a7d15d243a407c418d8936127400484410f4216cc0c6825100020c8424c90ff160e43f444c404f801211e45924009a1de2c7c027800903aa3e842bd85190a0e16d41d0822483ab08ac00e82bb1c2d00260278009163615ec2da84d31f42094424c849b0ba6225444788910b1a224c29d81d50ee643da0eac57b0b6a439c2528585052610b408f418d80020c842bd85850b0212640f9829114cd002687780090af6126424d85b51c2a3992004c57b0b72115c275846d05763e8400080310936127c33b800908fe3dec217818d15562a741e28a9e831b09440008031031a389c31c86a11c522afc0ea8ad088ff290c23f44eb80020d841b18b08897b0e842db4251804a09442bd8e8484a32c94128857b0a1e2b0c25e85b31c9d13960fa90dc868b102c1a244bd8af63adc012425184a22c9223fcaab02362a02217c03f007a2a12128c42f08f20942217c57b0b72115c099842f1d6e336a22bc001064243e2217c519076e161c21743b788da119404e42518b02112c12842e19e0a1452163d02d0cde3c5215bcce308de339a13bcee90a2906ee0dd82a509c9084e178802484032a3c110850b1ad606d20d4c0cd1abd05e663782c717c1057e3ef815f097a2e92064c06b00de3e42020c2770401009602080250192064423f82bd0fa208e42518373006d05261098149005105660b18d188193010422080c8828f3eec0d484a2819311fc0128147019235840ac40c9828e0324012867702ed051e0bc8fd90082051c22b4179804a11fc02085a5057e05e468c820705d60adc3698273061e293c1a386e682f3009402085a502f21f4402283b680a7174c0294147804a11fc33b8d6102ed01560ed805481a3051c1708fba804b00940b8816708fe35840208465057a0afc2e9854101a113660568a4a89a31b7c1104025808211fc012816b0322134420bc541082e176c27c44d188fe01040c8816b07c616942208239094a10b2012c5d30082009433b84d081a308e42a68fbb08c20cc41cb83a31bea1b9c06844d188ca032426883e308823d9423044178b4a0f8c7dd8441212d0096020802508ca05d426c844107c63d94064402582ea41f4020847f1c2e04cc1f180250046169411c8441085a1ffc1b984a5069e3c7c284851b0c5e1b9c0518c25082d136623084d889cb0aac633427784ee42245fc427782a20574599404ba036012a0afc27702aa2fe2025c20d00962ce40af8ba489870dd44e64087810e05da25ec151174112b647580fe88ff393c020447587c642446ba4471843e1d9222bc3e31ec911565e38c1502aa3342214c429193510ae3238c9318c608ec5bb4429992e2ddc64a834518010b5663482d51915105e7bb8224881b131c87843ff8cee1f421f8c2a51fbd0fae2cc8d1a84af00ec12b43e9885210ac2d5834e84af08dc12b427384e63b5215bc58907d60ada1ecc6a11ef90ee603880fe876f020478e83e9021e052a121c4e504850bd60cd82f4872707b46c442ed88de130a170c44107c6169452781490a190b361f1909120a50ade0408db9029507f61088f1c83033eec6bb84a282f711ac66940e79b3213cc29940418ba602640bd804101ce24844998e07125e16846a788b11262000c2da88ff09a613b428e40e7808205ec07389291c0e25142cd833d0d7a290435684310d8e1b740b0c5a11d01039e020817b0132039c70386bd0d5a1b1c33d8d4f02c222e44a185a7120905862d080031d021472073c04102f6249c70380030a4a3dc42878d4f115e3b142d089250a76170447e870303721e4c2da82bf09a6378425e84551b32191c81f404182f607f415b80990082353c47480e7136a09a41708141213619ac83240e79c0e28441c38a150786000c7b8850f0a72353c47485a10b8225d43c985b5057e134c0738dad0d86) (q (ReplayFast.packedGroup 6 0xfec17944e59946312c8108c948357321c0f981fb006a327c65181ab07463b720d5cc8703f600d414681f3189600bc035807300de1cd4631803f0482309c1b28c9b0172074c1b485f50c7e06ac13c80251be10da608b8125023a2f5c64e8fd717650d9601a807308f21392146cca308f20da41b28c9b1f02325201ac035190d06f659f8c27051a1f240ae8085191500d61208c27167e07cc625802f00d601cc037873518c606640fd81d3192600d45bb81bd17ae13de0b98ca0837b074c035807300de1cd40fd81f31896318c0cc802f0482309c59f8c93006a2ddc0588ca3022e06f464e8fbd0c4611a4278cc0109db05c465041bd822e2cfc05881fb194601ac039806f0e6a318c0f981d3037a2ecc146849f030906f6625802f007e0fe464a83650bea18fc81040358162318c01f8ca300f208ec7e4860b0c923cb40de82ab096e006c5eb8035193a049484a424189922f5c0f98c4b00d601cc037873518c60c0c6aa82b919160aac012882d05022ecc6b08c0106520902275cc9d07ee2eca272c653193d133613c8024899305ac65044bf86fa1fda23ccc9f099a11e45eb8045086213240884479993e11e464d847b194111e623c8c9d06ce13945bb84bf193e11b40888049192e102c3418f4688f311e464f44e5897e327c02184790221133664e847988f23282264c47d194112fe650847d193d12f67ec8b76893f18dc3098f0085130a2418f441386ce0d6c1b08c9d192e32542098e76893b0354783827f2161126e0fd872a89330be42cc866289230f8c2d28443069e3932240c8531156222c43f871111450306060849287b30f6421b447f858a1d8a234c0d90556041222ec2370071023e155808f1f910dfe1bf90ab00e9115e2308cfe888b110c231848e885f110c00142fb83d60bea20cc0e10fe510460018eb88613415c08f41438b36050a04cc30908da0264434430990d200942e989dd08c210444c982e505e20c246674411864621a2184c869004a0aec184899320660ba40b3830c861321a42e989dd05ca05046a488690ba62774172895f061238e44ef8d4f11a90c264af859905f209ac2e989dd061221a2202c5a507c60c7a0a1c33d092e0f841c386e3097e17fc346814309e10eae1d583c7862620ac40c86991d0e207c1e382e31ece20521e3c31310561a6440c8999102d0eae2e9882886270eac4109057103e207440b859f06250eae1e383ab103d0f1e1e390c710550f1e2cb88191b421a6440b828704d620741f090870e121a5c3729039092a209473d882287571c4c232819308860e16139848e86270e1c40f85a1104e000c1e18e070b6a209426983a685f707a432b420584120812165c47902210a46143882b11922192143c29310860bec40b4273889604420a3c4d32079044622e81108097012c0af41118182051c6ff847b20ae0a1c0618d4320b600741398110850f11ec1d5827388b641520e3c59b074d051e22d82cb038e22ac060847b028e09cc45341c78596030423d81c7071a0e7c61f8d0516a2049404941c7818211ec0e381479d7a051a0e3c2870596030423d81c7115222341f08873070a14ac43283bb08da220438286850a7e2c8c61f8d050d5a272c09284cd0de50a1e16580c108f60a1c748814784720ffc0a34287850e04f41894287850e0a42000c0010ac904b6000812c84470004111428f80020a3a1e2c00108d108560008214810700040414089800202221e0c0011d2d0ef60008de0872b000478140e5800203921bcc0010729038600080e08687000420c432b8002147a18fc0010b150b2e23680991d7a0092143c2bb0b7a0f1c174828701fa022a060c45b01810b2673a884684930c5c1a1422585ca0922060c31f018104f6292852b10dd03066e7813d01820fec1e082cb044a21c4445886307c21be46e5870d10a6165c17c908710fd089606083c1027a0892149c2f90fa908961fd82cb080a0a4c29e822505920b8c1e284dd10610b2e20282ca827b04f468c41c7838e0c4c27985251aca2222189cdc5077a21f2148c88d115621cc42a88410b3e0f84382858f04ce1aac81c86970992229473d889e827b04f424842738a7a0a4209ec0c107f605bc1758273027a0c3c1958410827b16f4189813d06f21b9a212c46d08ca0262202c2f10f790f1e17487bc878b216c1718834878311b46e78098829308440a443a593a637144d443239d220092060c0c1074a0a4e8638a3f10a222a4444859910fa0f8482e82fd05f2209c1e0886081830a4c1d280c108ca3b1c1ff40c187e60e8406083230a7a0a441decdc5009e219a191c88d115621cc44087051a7e0efc356858d1ef233ec6798bed0d220c9c19143a588da00947638098874317042d08e610f2a0d3e00081331ce216ba149c293063f119c24842c990ae137442d42939c9a0a4c719846d059215f475b813f01821014165853d0d4e0a42164c57d0b6a134c1ef83c705910b2e4558873111a0c7c3a68840859303041648909070a114c356867b207a2204027887e859330346738c2f19b234445dd429388da0262148c87109ba222a12acd471b410946356867b2079089679e86f51a2a37a48388599009e257a10dc1e504a907562c78daa838f14f42a4887c831b14dc16540718a960b2200cc071003103e622287c481d315440e3404f9b4a16fc6f440398156) (ReplayFast.packedGroup 6 0x3b1c178872d205e1ca41e38711075a1cca074cf6d01c61504236846a81c71cdc86a873300b6011c03090c70e5e353c38f83c703721ca41ed83c318f5037e29f90a2817b0094428408584120814070875680ff0d4c78585b480df07fc0a1403f88fa0b2a01ac2b7185d00be2208002803f127c52f400f8456194c00e83b8801b13047854007805e2ddc278802f16ee007c64d8007184e00d459f80b1001e386c0068c9d007e2f5c08b847901b2053c1c0838d0bba325c01dc0e31f81007e01a800f1c36003464e803f17ae001c613801f180215d41768407081639dc64b4035801a32740038c27006a326c237803a806b00bc5bb8035001a327401f8bd70816325c23c81fb0bb900ee23c803b006b00bc5bb8fd9001a32740038c27007e2f5c00f8c0105da090200fc02f00dd003e0178b77001e01fc31b800d193a001c613803f17ae045c64f822b193602e40c5400f8c6e001c613802f16ee2cfc058800f09da1f22007c007184e00fc00f400d800e309c01f8bd7022e00bc5bb8ca102e2021431b800d167e1f246bc400d805e2ddc0038c27001e326c650803f17ae05c460080d9022e021430f8105096a04ec649846918c618dc20980b9007a00d405e85610e620ddc6518c95006217d40f08c4b001a0612042cc9f07ee184c0178b77000e309c650817118023c645d9400f800e309c01f8bd7005e2ddc01a800f026a04ec5d98c8701aa324c25a80330c4a187c30e865f0c2618d425d812f1f16312c645821f167d00fe01784f716ed00be01f8c01010a001c6138c9f07ee2ecc01780ab01be101c650816f07de2f5a042c007061e037c203803f180232840b78bd7000e309c64e8125005e02ac0c28a690c6a12d430e80850d822eca06fcca1192600bc04d803508f211ac15983131c0e08ec0e78c628077101c08f402f807e30040178bd702de3282017c007184e327c01d8c9d07ee2ecc0ad802e807700fc6008007184e327c01d8c87037a406c64d8117015611e423783670206101c1ec403b800e309c08b802504f2327c01f8c01015600ec23c80df01d20fdc64e80f11936406c59f815d19160a5c42788cb15ca06aa078c11708de0d9c08184070de2042a074c0df004a09e45d982771f5d037e1588101096902ee2038106807f00fc09f809b000e2b8c0ba80bb01b6037c20290788177001c188403f827e001c61380ab17661d4c01f80518c2618dc52f403f9766001c78c8c26805f084c645401f8baa2f5a006c13f000e309c01280f102a20a5c645400789922f5c650816702da30045bb8c9301b20034631824704760aac003860b0c4219243628faf0cda321c5d98c4b052a006e01283aa800f13245eb8ca102da059c6008c93000e0034631801b193a2ddc11d8479156e029c05d90d91935006e1558b770476101c08d840b08d2325c31286230c9a183455b80510176070464d84b7204d0036003840709922f5c6508167180203640b68b77007a00d4023800d003e009c0cb80e90336312c1aa802f192e102c64e801b0c65007e02380350c660034116800709922f5c6508167180205b45bb803d003e32742058c9706de0dcc1b68c9b1946325405d8031156e182c7e28c8707263b3a00fcca102da00d40b38c0116ee0dec1bb83711936325464b83171fe60d0200dc07d06f60ddc64d8c951ff60c5c6c8400d801a327409c8047194205b45bb8167180200d40e784b7032218cc3ac837b06ee325c64d8c95062e0d02006cca102ce30040b68b7700fa13245eb80d9192600d400686230c5a1b1464387b503d2072400f81910606322c36f811d08fd0036003840709922f5c2058c97001a328c650816d006a00fc1b78c9b0176006a01fc0470c6500361b9840d098e0d42003cca102ce30040b68b7700fa13245eb80d91926001c64e80650c4618340068c9b01763fec7e48ab7192e318c11684731942059c60084c917ae03640038c9d00ca188c306816d16ee003464d80bb192601f47e48c63156e08b4651801b9f7a07a4625400d89922f5c6508167180203640038c9d00ca188c33a816d16ee01f401e8035007e0d5c1be837506de325464b8031062e092400684b70036065c0e6403f994203342648bd702ce300406c8007193a046c649816d16ee00d40c7863311a6318c123823b05561c4c0a082fe800f13245eb8ca102ce324c0b68b77006a04e40cc8007019a055a003cca102ce05b40cc8035000e01243194007994205b464d80bb09922f5c0b38b77192e10a401f835b000e0fe45d9419986f60ddc1b8842882af234c03a8c63048e08ec3a4411d82ae2cfa01ac03505620c440cc811d1801090664f839f193506660cc8c2709922f5c06c803503a62f5c08c82b1192612d47ee86c483f70e7c64f419982fe06620d5c3fb1929066601a82b10dde309a08ec167194101be2768b76807f291c0b68ca0806b01bc0358073190e1cd40f981fb18c6312c65181990482309c01a828d06ca326c0d58c97007e0e3464f83a3192a1f3418b83250cf219cc326867d1e423f0c1168ad7148d00fe64d81fb051a07cc625806b00e601bc39a8c63193e074c0358ef9180200fc092811d09d500fe05c802f007e17ac3038ffb097906ae6438241184e0d9464d80b903f600d414681f3189600bc035807300de1cd4631803f03a60da42fa863f193e06ac77c8c0109ca))) (q (ReplayFast.packedGroup 6 0x101c20a8ccd084233141ae8465063633047158cd10512003a055c0ab02e62e0a089cc2b15e6044c33b816f02e6133c7578041083a2e0c66683b70156049466883fb042a0fcc661803103e6090421186a3051e0c7c6f78c4f0516077c65241f39ef2044e0b7815e8167330c193803d19aa330c205811b06be02cc33e869d087102ce0598c8b06be00ac1ac84b70972135c6348ee11a7202a45c140b386be00ac05981e51dc101ce089811900b632940f9807284df02e40558cd119963e9c5c1424199a2101c6668111042a10dc715839f149108561ab83670ca6332a0f7c075209d03ee6528af303b2078c0f38c69191603ec66a407383da31a403980b5000e0ae40128cc104660eac137909881f7401410a827101f60a6a072c35d06c6331418c8cc281a73354262819b03de2bcc06980e517ba0f9c18f89510b663fb425b8ccd198a08be7e08f1708160d620c3c437030e101c081419f86323c7c1cc8fed098e067c18e832a81c707ac071422b92fa0b944a94205823e415c08ec84b045e0eac115811d20ee223a08ec893112e081442e90d10e0e17bc749811c845f081442e811d1126149444b863d05be14f4115884b21a20aec38587070cf617bc021905e8457081442e811d112614942e9822f04560eac184863d112d08ae120811d106e163c10285d3045e217411588968483355c08f422b9332212a102c11d11260c2444b8e91106e212c2cc841e832b10c475b4147a0ae08aa060c43d0409013e060838d056209d4158838d009e112c247848d032a0902027c29705660ac402780c10896149c232888d0e0a1ab4344867b20260c841fe81471f0d0ace15880c1071a0acc13a8465056642fc15842b38562112c2e9804f0182149c159888b1ade436c38588a30cf6168c3f442b39b8e013a14bc02f0b4216d414b85d3009e149c269903d0db636646a783ab10a636b470388a2852f3b14017804f0182149c1588e6109a640f436c8dbf0d0e0a5a158c5d301820e341e98456852f0e0c01f83910f5a114a146c467023d09de6ab831284eb005c01f8d0084830f5c3c5837d0fc9005e1e98017049d060e26a83a6809f09440278183048209ce221825d83260812120c241110214f426e887484830e3412083d310ee17e42e2846084830904027842f0ba20f8c1d082cc8483013c060838d0006060c120848d091e03341eb837d1cc109060e784891a01060e02780c1071a3d72027c5c5071a013c440802f048221d423183d3030621da120cd3f0b1e3ae441940c1871a1f641df80c11102119c1df80c1110209042f2885884830efc06088811b1e0eac423825d071a1f643338241106503061df825d095621d42e2838d0fb20eec2218193018109761df82518ba621fa08ec5d3112903f615d844b0f460eb422d87bd0b7a3cfc3f080fd21ca07d408e41b383662222115c003045506ce2e9888b0a4a06cc446800310b609441d58eb9106a192c42442519a9e22320d9c889036620d442d85d311161eac424422b88ce064c115848e82931ddc0a441b3909206cc44283dd1d6641dc44384d3144a0eaa0d9ce910ba6222c2c6885b1f362122021ce9b0366369c1978f3f0a36010a127c489022109261f38275063d090e466824311a2174c46785251b8a230a121c8c30486231c2e088cd085e39843ca824907c6118c24890530ba235da124c243118e39843ca88cd085e0924460845b08ce056a124c8c5119a090c46385d3119e149473084d304a21c12121c8cd078614fc2d0802f0ba63adc2da88cf115a134c2928f5f1e6909062178eb88457064c82b8003022102162e988628087010c042403f808600fa111c04306fd082602182ca840b010c1c240c180860302090c043024107ee02182048223010c08841cf808609ca0a4c0430291002602180088383010c51d41bd8086090a0d5c0430c650636021818c8333010c111418b808642020c2c0430ec105fe021875682bb010c345415b808628f20abc04307a1054602182d6829f010c36641438086186209ac043067d04be0218f688117010c045411d808637d2078c04304b903a602186e681c7010c3a540b580861aea03ac0430e85017e021873a8053010c014405b808601d2024c04309f1011e672846f19c101165f78bcd08de2fb2021c5d300860114762404381c6009402180470ef9010e021854101c6011c3e187db0fae167c16e879b0b1a0b943e582ef0f2d011e022812f0239010e0218049025e017c022c0e3004a0aec02d80e3004a150420890d50a82012402380450f0e03a405a8cb280b7038c0a1805b101e1e1c24c87a880c30f0c37b405b81c6018402d817f004a150408182bb01e2149409a82e51d5a1bdc37a83c314fe345486887da826b050c071854100c2040c0978047008a1de409a879681e3038c012806105761504078810280b7016c0a1c32301c503c60978047008a174c07888070fae04d61e18a6c80c31094071405f8f621f4a02ec3b11989016e02e805b0086011402f80610f7605d2097c12f01c610940c986d2825f016c03083da8097012c27340e98fc603a43e9411d8092010c3d8410b97a631dc2058c7c820f31a41538ca482030aac1278fc881e3174c3c740e9867a2002071c0e30ba61cfa071c0e30e8e1cdc29e852501d204fc35340e99a321c7c07187470e461eac07487190e5e) (q (ReplayFast.packedGroup 6 0x2edc06a811501ea2b1430886070c5205b45c18cc100fa010417b8762806700cc0b3800f17ba00245db80d5022a00ec07a86110c0e00cc116800b1996302c0448041815e2ada01dc033045a002c6658009176e003c5ee803b181600ac0b68025170609e41708ab68077059c019c00b1996003c5ee8009176e035408a8af3185602e452c8c0b0026083404080251a9a052c11483950b6205fa018c02d1f5237bc01286171fed00ae05c80af011230aa005c00b185600ac660400b8016302c1bd8cd10ca62d0c0048bb700b20e341e9402b86f6033409c805b0092074c0078bdd00122edc08a8ca500660a947ee402780122edc0078a5717b9002e2e98cd302ce30ac0058cd0803f003c5ee8009003e2eda009c05101e9002e0048bb7203611845a1838d00ee17b2004c00b001201046054009801e2f7406c800b0026332c066802700560dec0398049020a0024185402b8016004c665800f17ba33347e08cd3198a120c0d440098026332c005800f17ba0dec00480e3020d009e312865f004e3334005801319960334098837b00b6074c0078bdd00e6012465282b5054a3302013c00b0162003c5ee80d90016004c66580cd026201f4013804d015202b45a18c8b011600ac661837507363e9402d80c900423acc19c402b8026332c005813101163354312865f0c3e003c5ee802b18d200c4662836f016a3294153901c806312e4117402b8016004c66580cd0262003c5ee803d15e61ecc0f5836f198a0c5c11785e9096e065c0e58245047e0de4041402780fa003c5ee811b0c46183430f80d90016004c66580cd026200f455b822d004e322c0458cd51f7a313c0f8805b06ea0dbc6618cc500620c5c11780550bd212dc63481970395009e0078bdd02361834005801319960334098803d1e9e31a425f8cd506d607947de8ae50312313c66181b11685004e01d80791816004c053800b0196001c05f8b83018a2d0c01584a9199a0d9c04f806d076233141a6802700d602cc55b8f4f045a02ee0e48c688167002c00980c5168600ec03c8c0b014e032c00380bf170600ac2548ccd06ce027c1d88cc51cee330c1c7806d069a0c543058671037d027e0078bdd01b23bcc305862120463f040f281d7198a01ee66a8d5918d1004e254801319a233341b3800f17ba046c03c8c0b01b200ec01e83fb198600c40598b8300fa02bc1a280f30bd617dc66286230c0e1acc0328105013e334c20480bb00f633541e18cc109c2137c15484a10d3502ee0058131001e2f741b9872b094a1fdc0fc82d5194902ce005805d82da334a009ccd1199a01e4605800b0262003c5ee81d300ba2d0c1fd8cc3002633543958cc5068a02c6669808982da2e0a02eccd100ba0e3c1fd8cc280bb074c005800f17ba333408d8079181603640988cd302da33045c18089194a0fc41528cd5122e1cac02e408980160c1c003823703ba18246278295004901ee01f811e80f30104005403b801600ec020c16719a500ee605803b1986003c5ee80d9095233341b1811b080e019431386a50871002e00584a91999002e0058cc300770fec668401383ca07840208c8a801710c461580390016003c5ee811706420d8c0098c8b018e00ec03c8ca5026601ec24d8135198a38ac2058317079a3fbc605838d1df101ee66a81e103b6313c634829514d501e600581df0083085c6274013985602dc01d81e30026329201dc4310016044c0078bdd1856045c01e8ae50c4600ec7158cd12036302c32980d906de3f04662403b801e2f746158117007a2b94351863b06c6061a009c1e503ba075c6278c69052a034c70b400b801e2f746158117168602c466883f707f633346618363001638ac03c8c0b00820364044807b002600ec6624013800e409c00981e503ae33542638c688027003c0098bdc80f7022466883f7001638ac66683fb19860d8c6158b430162044c0078bdd022e00f4067807b081633141b78a65069a062c1ea8cd5062a32941c681e714a901ee0448b4300f2302c03d8c2b001e2f7406c80410aa6187c3158145058206ca044cb4300f2302c615800f17ba01040588117017501e666883f7001638ac1fd8ccd1686044c669800f17ba30ac08b8171170601e406e80891982117464580cf14ca02cc6af8cc481bb003c5ee8117001e2f740bd8cc103fa381c8138cc501662994885800709b231a2044cc2b0016003c6698cd101ba0fdc7158ccd168602c4015811317ba00f45798129198a0d0c5228ca5004a09e413683d3024e08a40a5839d19aa3c7c0444129801e0cec2d28eba801733441fd8cc31686044c005838d071e0f4c665400b99a20fdc66683fb19860d8c089800f17ba30ac08b82050206101c0058fee8227334c1048cd0815739dc661400b80163d1a01cc0b104de2d0a007c00f19a500de2438cd0801f05ac6158113001e04a40558ccd1c560c340b78c0b198205cc0928b8300fa117464581f7019e00dc01c822d0476409463440ab82de302c61580ab19a229641fb8bb6825305bc6058129176e035c61580ab02263eda094c00f1ef103ee65281df01f6313a007c00f176e10546668421198a0d74203811302de302c06b869e801f003c2118c2b0156044c2038415199a1084662835d025204940b781730636302c6608b831c56206c22e8c8b011616d2007c41b08462bcc61580ab0226) (ReplayFast.packedGroup 6 0x5a4118406580ce25dc032898520ae2594703896f00060f0c4c0838702c2071a033c065028e2612032c06500d61bd442685d300cd01ae426806b1bbe174c2d289830242273c4aa406b92de009483887070ba617bc033c98309963ab4748895480cb0094426405d85a62dac1198b7280b7091c21583aa80b339843ca846302b5008e012804a803b385c19a8023003a06d4268405780ae081c16c80c51faa3f9c1088e91004e3cac199804880af009c1038f5b044206746dc4047808e30b202ac11109250146174800c809b165c22c404b9066012c420883d009a20f4027845f106101363ce883e809720cc82b883d0006012c102828d04b9012e4168d4f0756415c41a883d078614fc703883b070e0cf420185a680830bac013403f9eb2095201ec871009e229a01dc47b00a500e61c48f40806f170c12440018b060002015c485049d009e185800b0619007e20b8e4e8027113c228805a8017002c183801e801700dc0128e910ba600dc0128279031e00ac182800b0026064c183822b04b6098407482fb06ae00e4172802712b900e63c68789131622fc01c402780160b944ac80270532374c0d28955094e1634269875b0f5e16da01bc18f00560c14005801303260c1c10288550e3a1c6c2e98853006e210c01982e304b60984074828705f621441ab803999562f84637811903b23efc1e4803b19c500de00988531a32214409f865c8057096c015816b02b2004c42a828719d500ce421882d05c6214a015c3050016058c0b5802500563b4c10e80328057064c095802502c605a40b58305060e00dc14d85630b0609c40d5825b0056000201bc0db032604ac0b1816902d60c14183825b01d200ac7bc40338fba305a015c02505f606b46ed838b02ba0d1c0144013860a0c1c009802b004a096c17d80191c9e3de2016c3e3087e0d2411a402b80260c14183802b02c642cc01b8018805700e40098131060a0ca4015830704b600b417d80328057004c09883070cee03fc00c8023005500ee045814f0b7900e6703801302620c1418390571ef200640f581cd152a354c0118a78803306ec0bc401380320c14183800b002600e40dd8163007605545fd82a3180900ee1838013007206ec0b18d19060e004c00f803e8073004c18290b7007600f46dc8039007f096c016c3ab052600b201ec1a1005500ee1828307004a00de12d82fa8027004c0b38cea802700dc00c830500160c1c655827d0326004c0188be10c2a101c01c846b19d500e6703825b1aa100de183803382f200c60b58cea8057096c526401f8b42007c3c94027896615fc00fc1430b6d006600c8bbb060e0a8c5da40199756007c18283070032009c5dd4019819604ac3d981eb02d6009417d829b155e160c2bf858900020d2400c8426804f009c015402d85ee2192015c3050016007c0b18ba1058a0c1c5da90b705b20a845d3827b105d009e12d81e8803f2eec5cd83070d1d004e60681551775003e22480e8801b002400580391855002e004805d170602bc0548ccb1686334c241805319a100260078bdd00122edc06a81150056002c666800f17ba009c2058cc5080e004c665836700122edc08a802d007a2bcc30b8def003e329424e81d903c6079c6278c69191633540cd84c7081a003410c8d0f047e0caa00fc00f17ba00f40048bb7005a04540058ccd0026332c1b386171bde009c2058cc5080e007c7158307000e07940eb807a804f002c666800f17ba00245db80d50062009c3084031801e2f740048bb7022a0354015c0f5099a03da013c61d00c9004e0078bdd00122edc06a8115004e30ac0258012804f007c236802703523312013c01f08da002c666800f17ba00245db80d5022a00f41ae840b0062009c066802b198600cc1e9838d099a0b1a019c00b199a003c5ee840b06ba00245db80d50d3d00ae1ba81d301f604dc02d402780122edc0078bdd0096295a00fc009003e009c6698033005605b40b8815e8067002c666800f17ba102c662840706c602aa015c009176e003c5ee8115004e2e0c00f84070016334c019802b194a12746278ccd005a00f4081803f0346085c00381e31c2500ce00484e70412040a015c00b199a003c5ee8027081633146698407003e00245db8115005a04dc081803f0906068c66580c5093633041838cd5000e15640f28256804f007c0058ccd001e2f740048bb701aa3d1c0058ccd001e2f740048bb701aa04541b3836306d60d740728ccb19863354662804b0382329401381090c3e184c0158e430a2900ae7e58a63072e068a013c00f17ba2bcc153819f18d1007e013800b199a003c5ee8009176e035408a803d080e102c66280f50c2e007c57280aa803f003c5ee8009176e035408a80f50c361a940058ccd00ae10ea005c00f17ba00245db80d5001611b400f8c2b00723edc005801f0012139c01f8cd2803f00dc005ccd30056059c0058ccb185602e401580330012007c273817107ea2e0c661800f17ba00245db8115007a009466081fd04f2145430886170c0e18747ff810103a602ea00fc00b199630ac05c801e8057002c6658009176e302c0158c2b01722962015cc0b0066002c665800f17ba00245db8115007a04e401d8455047a03141fa802b198605b401283611706330413c822300fa023c28a8cd518d2185c033840e8077302c0078bdd0012)))) (q (q (ReplayFast.packedGroup 6 0x1e82b8007008201142d98091804e018c1884045a0ae001c2d08e07000627e46918431011e3a144a1858f1a1a27846918e851286163c374848b1459001e2d085b509a616e403f808f007e415c2f085391a8e381c86385c11d6e0244096809d0466001c532800b008a0aac4c380bb03aa240a048c12d0e06042a03fd0570b42381c03f408fa18e0c2201fd0570b42351c70390c70122000c01f88ed11b605843bf403fa0ae024400185a10bc214e46a38e07007e090c04780ad016a3a0405440b5878602d445b82e31d0229d2056d05708220242054c3c3038e039c36e408f8b42351c01f824320ae024470388dd011e1044457409d9ba23372047c59b011e09a4803858f09d100fe7488025007d02462d08d471c0e23d446f891b1db61dfa03ec24b0bf501de00e800080e707ec0d340658a4a0bc401280a680c70c04727805985d6084c00040578016015a020c06300020164020406380b20094178802680b3064415e8012809319a4168404380fa018a018c141139e00666c68048800306cc018805910aa167c02a826b014e000415d804b0b1e22a42749006800322a400088a50b46176c69780c101d206441884001814e149442a853b00021b0c6cc85ef0db6401c02582f100863a4c44f4001814e149400083ab0c9636b481890510095000612d83111102000433281b7003100c603282bb05e209e401880af00aa02ac868870d0be21c2432c870b0cf61b1c17c826b015202fc2cb8059080e00f4128807700e6148c4d880ad0b4603f410280cb01be0f0c26981e509b616ec2188477016e048c7e782ae80ef41dc1ee809c80cb00c40578055015643443848597009600f412883e1070e1c54039818d01220f0c10240318b2e00c4032804b0066163c42385491ec614944284065806201dc4288d2d00ca16343ad4077806221142558850806301543d5804b006204f4069886f00ee1dac44d40d380aa1eac02582bb05e20be42cb853d1b461c2c384867b00860f8426e80d310d900c602a87ab00960be42cb8d2d01aa00c4161889a81ab01542cb82f91b461c1c2f78e9300aa1eac0258d2d0eda21e2069c4950b1a23ea02cc05501a616846a383ab1ee2381c29c80d510fa228402c891b032a012a06ac4070822012c13482e30b1e401c1e5887b0b3613a2069c251218e081470380ad015600f41e1838701a6071c7a2807281a7166c0c140918dd2138c269809081970f0c12c87850a4602b41ee807280631494018409d81960eaa048c1c7015901560488865013a081404280d3039e21840278003005a1e4c02a83cf02ad0216042809d040a034c0e78859088a21843ce886481a702740c982048183168c0de85b6813b02444328861052e00b40428859013a163c2c6804b1a5a217a04ec5251ec2019c13b81b2812302144308525012101de83b83dd1d660eac0e288a080c31494030406f9b7e17bc6ca405985c6163c134806e805f0c3c0b2842a805b253442b802d08662644017899f00ee0304173890b01aa1c1c2f7805920ee3acc0e28242805b00bc4cf809d10ae266c6d780770e0e17bc340890b01a600b206ac02f133e166483440d380ee163413240c1805e267c4c886b700ed0276017899f04860bf44cd8857005e267c03b8f6b0e0e17bc340890b00ee0f7402c409988ca030202cce93132d00be4cd8059132a353c121802f00ee242c2c780671321016603b842f013a3ae41f08059013100be0178eb880b300bc14180d30b4217041ef831f005e138c06a899508c6016420c847481ab134c48580d50dfa3aa442b40d3805e16842e0856907be034c11c84d30ffa083c20080e11eea073c4ca8f390dfa035633d851d1321034e1f08098813b02740a3899e813b253404e80991d8e08e448587b70b1e26442cc906904161c24219852d09c6265a04ec46d080e027442b40cf80f209ac73140cd9eca4302019c5d3006500f62e9803c8197174c24040c98ba64422063c5d3075d03162e98644817f174c39c40bb8ba6262205cc5d312e902d62e988f68167174c47440b18ba627aa057c5d310a502b62e988a28157174c45340a98ba61cf2053c5d31155027e2e98968811f174c470408b8ba62842044c5d31429020e2e989fe8103174c47c407b8ba628e203cc5d313a101de2e9899c80e7174c44e406d8ba6118421e8110801f113400740679e721bf433d86910a4a0f0c73a86e10ae6412a031c0d7122203d202ec0e11fa20c7a029c12506ba086a024c5cb0b9a15a42b584f500c60b3a018c529113500ae0158052805b41dc4cb401f8eaa081200ec0310002064400e816d004e03e4024401d806200040058191004e0aec012805b00920af415d801f005a35b400e40318606393a004c2bb004d00060b4800b00ce091c0b5803100ba0eac0128f6702d2002c0338247006205ac0c7800900ba0eac01280011ef20a7c181829c801305a40058067048e00c40b1816b1ef201741d580252066090c036800902a62ffc10f82c5191100261d58f7908e2090c00482c5182d0026056800880db2d7c72482c5043e2dfa033c06705e205ac0338303004619dc0368d5307d901b6005816902d600c403383030cee01b42a88ece80db008c01281e9075601b411b84b080db2dec5aa827f16c501ae288824c80cf019c005819100d607240f6802680d707a417a822080cf) (q (ReplayFast.packedGroup 5 0x80401483c50119007e69586e9066e005420085ad002206bc696802700e9005e69581af02a23cba00ac0110dd23a2c78580ef1a5a34ac26981a5000e063400a8017003e009c2d0802b131a1adc4b3402b800e163c13382850caa1bec7534027806e00860128000803f34ac0d78337030a12b40f740178dd2134c0088d2d1d16005400382e710fa005c3bf8888802f000c29040159262250c3bf8926802334b400885c307c61ba419b85a51f760ef41a78446802334b41f183371a5616947dd805d0b82001c0128023010a21443d588a8800f02ac008807b000e020c2d480251aae398c090808100f203140ff8048802302ac003801100f2009473182e91d5604bc0e8808112ae348a008c4991cc5001e7318011000e01ea008c0110112005404082fd0b8e372c0558025000b0014819401580223aac01280aa8023001c03d808900f20be406786950155001e0038088801f004400a800f004d005600887770292084400590c7002a01d400b807d0b1236ea00bc01104221ddc00a807502920cb4798401580221ddc0a4800b04b6431c1e9801f0756337c0108f5904220664025801701fe01a452680a50029005e6638bbf0a2622ec1408f2b18ad004600590570001002e01381f70016098c009400b8022002c0138ed51dda29146e440118016096c1488ce88017096c013800f00020a44005813b087e03a2005c00b0132047401a8017071a002c01a8c2f19ce33ac01d812501262d1a007c26302920f940fb8ed51dda291400790c100720cb416d813b0eb1003e005800f0221000e82b80070022000c0208091057600aa008d057000e00442d08eb70057009444440118b423adc82b8d471d8a381c0088703004a01640b6805a8023431c0318027057e0af42d08d471c0e1c0c00582531d6e001c82b85e10a72141413180e9095e009408f802b15ae029454980108057010c01580b113ce27942c689c2808702cc47388b513862392015c043005624bc01f808a80570f0c24b81b918de2dbc6118c7b18fa0ed40928c7f012600ac59d404391fe02e401fc58f00cd001e0228007011e00fc82b85a11a8e3b14703870300fe02740dc8c7d18de10d420582f717a63de40b7816b02e62eac5fd8c2316de0534021409d800e01fc19e80450b42351c7038703007e3adc47e809f001a018c04e842a813f027c1738846813b3b142d0816d000e01fc19e804520ae3adc47e8059013e05c4031800d1dca0b8c4a7407f808a16846a38e070e06001c01f8ec500fe337463b81b904762e3c0b88ad702da05cc6078b49186a03b45f44045a0ae0104022805980b20c3a022d0570082024409d844f01d1) (ReplayFast.packedGroup 4 0x3d646a380151d22006a00ac22d1d223b541758e071a32367c012802f05d6003a009c2eb00ad0046232827280170f9401c400780160c3a001c00720ae000a003c00307c6169400983c1002a0aec00c80070042226c00880271b8a007c4b389d905f2140a013c011027a001a010c0070a52009a00cc441000e0064290893b00420b9476c801e8043001c35b8031135100660038df70e0e05f46d285ef1d26008200ac3e30b4a0f044e98007140222a41c382e5028200648154013804a22a400980250051004e00384ef09e614ac2948013002a00ac0638d19000e04fc1f580bc80573a9c03786f50e0e377c6994029800e009e6e2887c80432714008802c803f0e940034017848e01ac4a88404800b154400e834914c203c405180a11e5201ac1a58395021e05d2001c003002e22a450b8025000e001400a875d05ca3a444e94005804a001c294858d1d26089437a89d31bbe001200bc007002e2224012801f006201444d9401f804a001c1728e911365005e0038e87009a163c16f8009004500564f18011145d004e48e893f002314bc6958337002234b400a81af002e116c00983e707ca017c03a81fb012a0ea431881a705d60082009c011002a34ac0d78d2d0dd207d419b852f08023a2c00985ad1e16025c01c801f04be3dbc0618021006e))) (q (ReplayFast.packedGroup 3 0x1d1405380651102163c037853f078601842f185670db2156c2af80b700a500361348071014e00fc4404005804a008c000800b00ee415c16f800f0756000c02783ff0882004400284c3040a0004023890906623eea002c5a50406096c006810d094606047dd87830009003e02a822d0522348470087010e1e000c53980a71ed602ba006c177010e08a407583e88017003401280550002008c171800f20ae032400c846504a20814001803d078600cc2d283870a920be42e38e0507c611041d9833b085a002c33b810f1eca01ca00cc025000201dc00783ff00220f8c3e884a30a9a11047dd810f00da033418c8072802b) (q (ReplayFast.packedGroup 2 0x3462000c0011d22009400a80050026001a002c2f105d6000e012802300020154134800b05be415c0028465040a018c0018441001a0eac007853d002202bc12885a505f2166434983c3070e382c12c85df1c0a0ecc269809b06760ab412380170386089a008c0550b1e149430287ab0ade0b22007c2df0e82) (ReplayFast.packedGroup 1 0x1000a002401240018002001c7b38002800f3a442e185a5003a024415f83bd01a2))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok21604 : (runProg 6 (evenMask 217) (s21604,get4 s21604 0) p21604).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit112466.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H4_R1_H3_R1_H2_R1.H2 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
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
  have Z144 := (m.upC 3 0 [2, 7] (by decide))
  have Z148 := (m.upC 3 0 [1, 7] (by decide))
  have Z152 := (m.upC 3 0 [7, 11] (by decide))
  have Z153 := (m.upC 3 0 [7, 19] (by decide))
  have Z154 := (m.upC 3 0 [7, 35] (by decide))
  have Z155 := (m.upC 3 0 [11, 19] (by decide))
  have Z157 := (m.upC 3 0 [19, 35] (by decide))
  have Z158 := (m.lowC 3 0 [2, 1, 7, 11, 19, 35] (by decide))
  have Z160 := (m.upC 3 1 [2, 7] (by decide))
  have Z161 := (m.upC 3 1 [2, 11] (by decide))
  have Z162 := (m.upC 3 1 [2, 19] (by decide))
  have Z163 := (m.upC 3 1 [2, 35] (by decide))
  have Z164 := (m.upC 3 1 [1, 7] (by decide))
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
  have Z218 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z219 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z225 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z249 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z250 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z254 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z264 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z270 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z276 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z281 := (m.sepC 6 (by decide))
  have Z302 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z303 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z310 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z315 := (m.upC 6 1 [7, 14, 22] (by decide))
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
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z464 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z466 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z482 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z526 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z532 := (m.upC 10 1 [8, 14, 42] (by decide))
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
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z619 := (m.upC 12 0 [4, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z637 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z639 := (m.upC 12 1 [14, 4, 28] (by decide))
  have Z650 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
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
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z705 := (m.sepC 14 (by decide))
  have Z732 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z733 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z735 := (m.upC 14 1 [15, 12, 46] (by decide))
  have Z736 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z738 := (m.upC 14 1 [15, 10, 46] (by decide))
  have Z740 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z744 := (m.upC 14 1 [12, 10, 46] (by decide))
  have Z746 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z749 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z752 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z754 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z755 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z756 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z757 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z773 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z781 := (m.lowC 15 0 [14, 13, 11, 31, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z784 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z792 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z851 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z903 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z944 := (m.upC 18 1 [19, 16, 22] (by decide))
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
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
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
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1116 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1118 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1134 := (m.upC 22 0 [23, 18, 30] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1143 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1162 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1178 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1208 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1300 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1315 := (m.upC 25 1 [24, 27, 29] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1320 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1346 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1347 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1353 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1419 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
  have Z1420 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1450 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1537 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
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
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1738 := (m.lowC 33 0 [35, 37, 41, 49, 1] (by decide))
  have Z1740 := (m.upC 33 1 [32, 35, 41] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1793 := (m.upC 34 1 [35, 32, 42] (by decide))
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
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1907 := (m.upC 36 1 [37, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1964 := (m.upC 37 1 [39, 45, 53] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2000 := (m.lowC 38 0 [39, 36, 34, 54, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2003 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2033 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2036 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2040 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2123 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2163 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2169 := (m.upC 41 1 [40, 45, 9] (by decide))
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
  have Z2193 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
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
  have Z2242 := (m.sepC 43 (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2282 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2284 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2385 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2386 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2391 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2398 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2433 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2434 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2437 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2446 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2448 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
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
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2538 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2544 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2550 := (m.upC 48 1 [52, 56, 32] (by decide))
  have Z2551 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2574 := (m.upC 49 0 [51, 57, 33] (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2598 := (m.upC 49 1 [51, 53, 33] (by decide))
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
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2648 := (m.upC 50 1 [51, 58, 18] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2659 := (m.upC 50 1 [58, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2667 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2670 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2673 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2678 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2690 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2691 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2692 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2700 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2701 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2706 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2707 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2715 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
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
  have Z2750 := (m.upC 52 1 [60, 20] (by decide))
  have Z2751 := (m.upC 52 1 [36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [53, 54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2754 := (m.upC 53 0 [52, 55, 49] (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2756 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2761 := (m.upC 53 0 [52, 61, 37] (by decide))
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
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2845 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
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
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2955 := (m.upC 57 0 [56, 49, 25] (by decide))
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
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
  have Z3036 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3086 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3088 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3122 := (m.upC 60 0 [56, 52, 44] (by decide))
  have Z3136 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3142 := (m.upC 60 1 [62, 56, 52] (by decide))
  have Z3149 := (m.upC 60 1 [56, 52, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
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
  have Z3376 := (m.bitC 5 3 (by decide))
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
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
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
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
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
  have Z3982 := (m.poolC true [13, 22] [1] 1 0 (by decide))
  have Z3984 := (m.poolC true [13, 22] [2] 0 1 (by decide))
  have Z3985 := (m.poolC true [13, 25] [1] 0 0 (by decide))
  have Z3986 := (m.poolC true [13, 25] [1] 1 0 (by decide))
  have Z3988 := (m.poolC true [13, 25] [2] 0 1 (by decide))
  have Z3989 := (m.poolC true [13, 26] [1] 0 0 (by decide))
  have Z3991 := (m.poolC true [13, 26] [2] 0 0 (by decide))
  have Z3992 := (m.poolC true [13, 26] [2] 0 1 (by decide))
  have Z3993 := (m.poolC true [13, 28] [1] 0 0 (by decide))
  have Z3996 := (m.poolC true [13, 28] [2] 0 1 (by decide))
  have Z4002 := (m.poolC true [13, 37] [1] 1 0 (by decide))
  have Z4004 := (m.poolC true [13, 37] [2] 0 1 (by decide))
  have Z4008 := (m.poolC true [13, 38] [2] 0 1 (by decide))
  have Z4014 := (m.poolC true [13, 42] [1] 1 0 (by decide))
  have Z4016 := (m.poolC true [13, 42] [2] 0 1 (by decide))
  have Z4024 := (m.poolC true [13, 47] [2] 0 1 (by decide))
  have Z4026 := (m.poolC true [13, 49] [1] 1 0 (by decide))
  have Z4032 := (m.poolC true [13, 50] [2] 0 1 (by decide))
  have Z4034 := (m.poolC true [13, 55] [1] 1 0 (by decide))
  have Z4036 := (m.poolC true [13, 55] [2] 0 1 (by decide))
  have Z4041 := (m.poolC true [13, 61] [1] 0 0 (by decide))
  have Z4042 := (m.poolC true [13, 61] [1] 1 0 (by decide))
  have Z4043 := (m.poolC true [13, 61] [2] 0 0 (by decide))
  have Z4044 := (m.poolC true [13, 61] [2] 0 1 (by decide))
  have Z4045 := (m.poolC true [13, 62] [1] 0 0 (by decide))
  have Z4046 := (m.poolC true [13, 62] [1] 1 0 (by decide))
  have Z4047 := (m.poolC true [13, 62] [2] 0 0 (by decide))
  have Z4048 := (m.poolC true [13, 62] [2] 0 1 (by decide))
  have Z4196 := (m.poolC true [22, 26] [2] 0 1 (by decide))
  have Z4206 := (m.poolC true [22, 37] [1] 1 0 (by decide))
  have Z4210 := (m.poolC true [22, 38] [1] 1 0 (by decide))
  have Z4218 := (m.poolC true [22, 42] [1] 1 0 (by decide))
  have Z4228 := (m.poolC true [22, 47] [2] 0 1 (by decide))
  have Z4230 := (m.poolC true [22, 49] [1] 1 0 (by decide))
  have Z4234 := (m.poolC true [22, 50] [1] 1 0 (by decide))
  have Z4238 := (m.poolC true [22, 55] [1] 1 0 (by decide))
  have Z4246 := (m.poolC true [22, 61] [1] 1 0 (by decide))
  have Z4253 := (m.poolC true [25, 26] [1] 0 0 (by decide))
  have Z4257 := (m.poolC true [25, 28] [1] 0 0 (by decide))
  have Z4266 := (m.poolC true [25, 37] [1] 1 0 (by decide))
  have Z4270 := (m.poolC true [25, 38] [1] 1 0 (by decide))
  have Z4278 := (m.poolC true [25, 42] [1] 1 0 (by decide))
  have Z4286 := (m.poolC true [25, 47] [1] 1 0 (by decide))
  have Z4290 := (m.poolC true [25, 49] [1] 1 0 (by decide))
  have Z4294 := (m.poolC true [25, 50] [1] 1 0 (by decide))
  have Z4298 := (m.poolC true [25, 55] [1] 1 0 (by decide))
  have Z4305 := (m.poolC true [25, 61] [1] 0 0 (by decide))
  have Z4306 := (m.poolC true [25, 61] [1] 1 0 (by decide))
  have Z4308 := (m.poolC true [25, 61] [2] 0 1 (by decide))
  have Z4310 := (m.poolC true [25, 62] [1] 1 0 (by decide))
  have Z4312 := (m.poolC true [25, 62] [2] 0 1 (by decide))
  have Z4313 := (m.poolC true [26, 28] [1] 0 0 (by decide))
  have Z4316 := (m.poolC true [26, 28] [2] 0 1 (by decide))
  have Z4322 := (m.poolC true [26, 37] [1] 1 0 (by decide))
  have Z4328 := (m.poolC true [26, 38] [2] 0 1 (by decide))
  have Z4334 := (m.poolC true [26, 42] [1] 1 0 (by decide))
  have Z4344 := (m.poolC true [26, 47] [2] 0 1 (by decide))
  have Z4346 := (m.poolC true [26, 49] [1] 1 0 (by decide))
  have Z4354 := (m.poolC true [26, 55] [1] 1 0 (by decide))
  have Z4356 := (m.poolC true [26, 55] [2] 0 1 (by decide))
  have Z4361 := (m.poolC true [26, 61] [1] 0 0 (by decide))
  have Z4362 := (m.poolC true [26, 61] [1] 1 0 (by decide))
  have Z4363 := (m.poolC true [26, 61] [2] 0 0 (by decide))
  have Z4364 := (m.poolC true [26, 61] [2] 0 1 (by decide))
  have Z4366 := (m.poolC true [26, 62] [1] 1 0 (by decide))
  have Z4374 := (m.poolC true [28, 37] [1] 1 0 (by decide))
  have Z4378 := (m.poolC true [28, 38] [1] 1 0 (by decide))
  have Z4380 := (m.poolC true [28, 38] [2] 0 1 (by decide))
  have Z4386 := (m.poolC true [28, 42] [1] 1 0 (by decide))
  have Z4388 := (m.poolC true [28, 42] [2] 0 1 (by decide))
  have Z4396 := (m.poolC true [28, 47] [2] 0 1 (by decide))
  have Z4398 := (m.poolC true [28, 49] [1] 1 0 (by decide))
  have Z4401 := (m.poolC true [28, 50] [1] 0 0 (by decide))
  have Z4403 := (m.poolC true [28, 50] [2] 0 0 (by decide))
  have Z4405 := (m.poolC true [28, 55] [1] 0 0 (by decide))
  have Z4406 := (m.poolC true [28, 55] [1] 1 0 (by decide))
  have Z4408 := (m.poolC true [28, 55] [2] 0 1 (by decide))
  have Z4413 := (m.poolC true [28, 61] [1] 0 0 (by decide))
  have Z4414 := (m.poolC true [28, 61] [1] 1 0 (by decide))
  have Z4418 := (m.poolC true [28, 62] [1] 1 0 (by decide))
  have Z4420 := (m.poolC true [28, 62] [2] 0 1 (by decide))
  have Z4472 := (m.poolC true [37, 38] [2] 0 1 (by decide))
  have Z4478 := (m.poolC true [37, 42] [1] 1 0 (by decide))
  have Z4486 := (m.poolC true [37, 47] [1] 1 0 (by decide))
  have Z4490 := (m.poolC true [37, 49] [1] 1 0 (by decide))
  have Z4494 := (m.poolC true [37, 50] [1] 1 0 (by decide))
  have Z4498 := (m.poolC true [37, 55] [1] 1 0 (by decide))
  have Z4506 := (m.poolC true [37, 61] [1] 1 0 (by decide))
  have Z4510 := (m.poolC true [37, 62] [1] 1 0 (by decide))
  have Z4520 := (m.poolC true [38, 42] [2] 0 1 (by decide))
  have Z4526 := (m.poolC true [38, 47] [1] 1 0 (by decide))
  have Z4528 := (m.poolC true [38, 47] [2] 0 1 (by decide))
  have Z4530 := (m.poolC true [38, 49] [1] 1 0 (by decide))
  have Z4532 := (m.poolC true [38, 49] [2] 0 1 (by decide))
  have Z4534 := (m.poolC true [38, 50] [1] 1 0 (by decide))
  have Z4536 := (m.poolC true [38, 50] [2] 0 1 (by decide))
  have Z4538 := (m.poolC true [38, 55] [1] 1 0 (by decide))
  have Z4540 := (m.poolC true [38, 55] [2] 0 1 (by decide))
  have Z4546 := (m.poolC true [38, 61] [1] 1 0 (by decide))
  have Z4548 := (m.poolC true [38, 61] [2] 0 1 (by decide))
  have Z4550 := (m.poolC true [38, 62] [1] 1 0 (by decide))
  have Z4552 := (m.poolC true [38, 62] [2] 0 1 (by decide))
  have Z4594 := (m.poolC true [42, 47] [1] 1 0 (by decide))
  have Z4598 := (m.poolC true [42, 49] [1] 1 0 (by decide))
  have Z4606 := (m.poolC true [42, 55] [1] 1 0 (by decide))
  have Z4608 := (m.poolC true [42, 55] [2] 0 1 (by decide))
  have Z4614 := (m.poolC true [42, 61] [1] 1 0 (by decide))
  have Z4617 := (m.poolC true [42, 62] [1] 0 0 (by decide))
  have Z4618 := (m.poolC true [42, 62] [1] 1 0 (by decide))
  have Z4619 := (m.poolC true [42, 62] [2] 0 0 (by decide))
  have Z4652 := (m.poolC true [47, 49] [2] 0 1 (by decide))
  have Z4656 := (m.poolC true [47, 50] [2] 0 1 (by decide))
  have Z4657 := (m.poolC true [47, 55] [1] 0 0 (by decide))
  have Z4658 := (m.poolC true [47, 55] [1] 1 0 (by decide))
  have Z4659 := (m.poolC true [47, 55] [2] 0 0 (by decide))
  have Z4666 := (m.poolC true [47, 61] [1] 1 0 (by decide))
  have Z4668 := (m.poolC true [47, 61] [2] 0 1 (by decide))
  have Z4678 := (m.poolC true [49, 55] [1] 1 0 (by decide))
  have Z4686 := (m.poolC true [49, 61] [1] 1 0 (by decide))
  have Z4690 := (m.poolC true [49, 62] [1] 1 0 (by decide))
  have Z4696 := (m.poolC true [50, 55] [2] 0 1 (by decide))
  have Z4702 := (m.poolC true [50, 61] [1] 1 0 (by decide))
  have Z4714 := (m.poolC true [55, 61] [1] 1 0 (by decide))
  have Z4716 := (m.poolC true [55, 61] [2] 0 1 (by decide))
  have Z4717 := (m.poolC true [55, 62] [1] 0 0 (by decide))
  have Z4718 := (m.poolC true [55, 62] [1] 1 0 (by decide))
  have Z4719 := (m.poolC true [55, 62] [2] 0 0 (by decide))
  have Z4720 := (m.poolC true [55, 62] [2] 0 1 (by decide))
  have Z4729 := (m.poolC true [61, 62] [1] 0 0 (by decide))
  have Z4730 := (m.poolC true [61, 62] [1] 1 0 (by decide))
  have Z4768 := (m.poolC true [13, 22, 25] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [13, 22, 26] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [13, 22, 28] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [13, 22, 38] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [13, 22, 42] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [13, 22, 49] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [13, 22, 50] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [13, 22, 62] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [13, 25, 38] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [13, 26, 38] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [13, 26, 49] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [13, 26, 50] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [13, 26, 61] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [13, 28, 38] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [13, 28, 42] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [13, 37, 49] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [13, 38, 42] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [13, 38, 49] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [13, 38, 50] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [13, 38, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [13, 38, 61] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [13, 38, 62] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [13, 42, 49] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [13, 42, 50] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [13, 42, 61] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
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
  have Z5199 := (m.poolC true [22, 25, 42] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [22, 25, 49] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [22, 25, 50] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [22, 25, 55] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [22, 28, 37] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [22, 28, 38] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [22, 28, 42] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [22, 28, 47] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [22, 28, 49] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [22, 28, 50] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [22, 28, 55] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [22, 28, 62] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [22, 37, 38] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [22, 37, 42] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [22, 38, 42] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [22, 38, 50] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [22, 38, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [22, 42, 49] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [22, 42, 50] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [22, 42, 61] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [22, 47, 49] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [22, 47, 50] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [22, 50, 55] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [22, 50, 61] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [25, 26, 38] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [25, 26, 50] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [25, 28, 38] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [25, 28, 50] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [25, 37, 38] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [25, 38, 42] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [25, 38, 50] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [25, 38, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 38, 61] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [25, 38, 62] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [25, 42, 50] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 61] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [25, 47, 50] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [25, 49, 55] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [25, 50, 55] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 61] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [26, 28, 38] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [26, 28, 42] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [26, 28, 50] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 61] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [26, 38, 42] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [26, 38, 47] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [26, 38, 49] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [26, 38, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 38, 61] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [26, 38, 62] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [26, 42, 49] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 61] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [26, 47, 50] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 61] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [26, 50, 55] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 61] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 55, 61] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [28, 37, 38] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [28, 37, 42] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [28, 37, 49] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [28, 37, 50] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [28, 38, 42] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [28, 38, 47] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [28, 38, 49] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [28, 38, 50] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 38, 55] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 38, 61] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [28, 38, 62] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [28, 42, 50] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [28, 42, 55] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 61] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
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
  have Z5654 := (m.poolC true [37, 38, 42] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [37, 38, 62] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [37, 42, 61] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [37, 50, 55] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [38, 42, 49] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [38, 42, 50] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [38, 42, 55] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [38, 42, 62] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [38, 47, 50] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [38, 47, 62] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [38, 49, 61] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [38, 50, 55] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [38, 50, 61] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [38, 50, 62] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [38, 55, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [42, 47, 50] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [42, 49, 62] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [42, 50, 55] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 61] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [42, 50, 62] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 61] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 61] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 55, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 61, 62] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 55, 61] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [50, 55, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 61, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [5, 6] [48] 1 0 (by decide))
  have Z5958 := (m.poolC false [5, 9] [48] 1 0 (by decide))
  have Z5962 := (m.poolC false [5, 10] [48] 1 0 (by decide))
  have Z5966 := (m.poolC false [5, 12] [48] 1 0 (by decide))
  have Z5970 := (m.poolC false [5, 15] [48] 1 0 (by decide))
  have Z5974 := (m.poolC false [5, 17] [48] 1 0 (by decide))
  have Z5978 := (m.poolC false [5, 18] [48] 1 0 (by decide))
  have Z5986 := (m.poolC false [5, 27] [48] 1 0 (by decide))
  have Z6002 := (m.poolC false [5, 34] [48] 1 0 (by decide))
  have Z6006 := (m.poolC false [5, 39] [48] 1 0 (by decide))
  have Z6010 := (m.poolC false [5, 43] [48] 1 0 (by decide))
  have Z6018 := (m.poolC false [5, 46] [48] 1 0 (by decide))
  have Z6022 := (m.poolC false [5, 51] [48] 1 0 (by decide))
  have Z6026 := (m.poolC false [5, 63] [48] 1 0 (by decide))
  have Z6030 := (m.poolC false [6, 9] [48] 1 0 (by decide))
  have Z6038 := (m.poolC false [6, 12] [48] 1 0 (by decide))
  have Z6042 := (m.poolC false [6, 15] [48] 1 0 (by decide))
  have Z6054 := (m.poolC false [6, 23] [48] 1 0 (by decide))
  have Z6077 := (m.poolC false [6, 39] [48] 0 0 (by decide))
  have Z6078 := (m.poolC false [6, 39] [48] 1 0 (by decide))
  have Z6098 := (m.poolC false [6, 63] [48] 1 0 (by decide))
  have Z6100 := (m.poolC false [6, 63] [60] 0 1 (by decide))
  have Z6106 := (m.poolC false [9, 12] [48] 1 0 (by decide))
  have Z6110 := (m.poolC false [9, 15] [48] 1 0 (by decide))
  have Z6114 := (m.poolC false [9, 17] [48] 1 0 (by decide))
  have Z6118 := (m.poolC false [9, 18] [48] 1 0 (by decide))
  have Z6126 := (m.poolC false [9, 27] [48] 1 0 (by decide))
  have Z6130 := (m.poolC false [9, 29] [48] 1 0 (by decide))
  have Z6142 := (m.poolC false [9, 34] [48] 1 0 (by decide))
  have Z6146 := (m.poolC false [9, 39] [48] 1 0 (by decide))
  have Z6150 := (m.poolC false [9, 43] [48] 1 0 (by decide))
  have Z6158 := (m.poolC false [9, 46] [48] 1 0 (by decide))
  have Z6162 := (m.poolC false [9, 51] [48] 1 0 (by decide))
  have Z6166 := (m.poolC false [9, 63] [48] 1 0 (by decide))
  have Z6170 := (m.poolC false [10, 12] [48] 1 0 (by decide))
  have Z6174 := (m.poolC false [10, 15] [48] 1 0 (by decide))
  have Z6178 := (m.poolC false [10, 17] [48] 1 0 (by decide))
  have Z6182 := (m.poolC false [10, 18] [48] 1 0 (by decide))
  have Z6206 := (m.poolC false [10, 34] [48] 1 0 (by decide))
  have Z6210 := (m.poolC false [10, 39] [48] 1 0 (by decide))
  have Z6214 := (m.poolC false [10, 43] [48] 1 0 (by decide))
  have Z6218 := (m.poolC false [10, 45] [48] 1 0 (by decide))
  have Z6226 := (m.poolC false [10, 51] [48] 1 0 (by decide))
  have Z6234 := (m.poolC false [12, 15] [48] 1 0 (by decide))
  have Z6254 := (m.poolC false [12, 29] [48] 1 0 (by decide))
  have Z6266 := (m.poolC false [12, 34] [48] 1 0 (by decide))
  have Z6270 := (m.poolC false [12, 39] [48] 1 0 (by decide))
  have Z6274 := (m.poolC false [12, 43] [48] 1 0 (by decide))
  have Z6282 := (m.poolC false [12, 46] [48] 1 0 (by decide))
  have Z6294 := (m.poolC false [15, 17] [48] 1 0 (by decide))
  have Z6298 := (m.poolC false [15, 18] [48] 1 0 (by decide))
  have Z6302 := (m.poolC false [15, 23] [48] 1 0 (by decide))
  have Z6310 := (m.poolC false [15, 29] [48] 1 0 (by decide))
  have Z6314 := (m.poolC false [15, 30] [48] 1 0 (by decide))
  have Z6322 := (m.poolC false [15, 34] [48] 1 0 (by decide))
  have Z6326 := (m.poolC false [15, 39] [48] 1 0 (by decide))
  have Z6330 := (m.poolC false [15, 43] [48] 1 0 (by decide))
  have Z6334 := (m.poolC false [15, 45] [48] 1 0 (by decide))
  have Z6338 := (m.poolC false [15, 46] [48] 1 0 (by decide))
  have Z6342 := (m.poolC false [15, 51] [48] 1 0 (by decide))
  have Z6346 := (m.poolC false [15, 63] [48] 1 0 (by decide))
  have Z6350 := (m.poolC false [17, 18] [48] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 27] [48] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 29] [48] 1 0 (by decide))
  have Z6377 := (m.poolC false [17, 39] [48] 0 0 (by decide))
  have Z6378 := (m.poolC false [17, 39] [48] 1 0 (by decide))
  have Z6382 := (m.poolC false [17, 43] [48] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 45] [48] 1 0 (by decide))
  have Z6390 := (m.poolC false [17, 46] [48] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 51] [48] 1 0 (by decide))
  have Z6398 := (m.poolC false [17, 63] [48] 1 0 (by decide))
  have Z6402 := (m.poolC false [18, 23] [48] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 34] [48] 1 0 (by decide))
  have Z6425 := (m.poolC false [18, 39] [48] 0 0 (by decide))
  have Z6426 := (m.poolC false [18, 39] [48] 1 0 (by decide))
  have Z6430 := (m.poolC false [18, 43] [48] 1 0 (by decide))
  have Z6434 := (m.poolC false [18, 45] [48] 1 0 (by decide))
  have Z6438 := (m.poolC false [18, 46] [48] 1 0 (by decide))
  have Z6442 := (m.poolC false [18, 51] [48] 1 0 (by decide))
  have Z6446 := (m.poolC false [18, 63] [48] 1 0 (by decide))
  have Z6470 := (m.poolC false [23, 39] [48] 1 0 (by decide))
  have Z6482 := (m.poolC false [23, 46] [48] 1 0 (by decide))
  have Z6486 := (m.poolC false [23, 51] [48] 1 0 (by decide))
  have Z6490 := (m.poolC false [23, 63] [48] 1 0 (by decide))
  have Z6492 := (m.poolC false [23, 63] [60] 0 1 (by decide))
  have Z6494 := (m.poolC false [27, 29] [48] 1 0 (by decide))
  have Z6510 := (m.poolC false [27, 39] [48] 1 0 (by decide))
  have Z6530 := (m.poolC false [27, 63] [48] 1 0 (by decide))
  have Z6546 := (m.poolC false [29, 39] [48] 1 0 (by decide))
  have Z6558 := (m.poolC false [29, 46] [48] 1 0 (by decide))
  have Z6562 := (m.poolC false [29, 51] [48] 1 0 (by decide))
  have Z6566 := (m.poolC false [29, 63] [48] 1 0 (by decide))
  have Z6568 := (m.poolC false [29, 63] [60] 0 1 (by decide))
  have Z6574 := (m.poolC false [30, 34] [48] 1 0 (by decide))
  have Z6578 := (m.poolC false [30, 39] [48] 1 0 (by decide))
  have Z6586 := (m.poolC false [30, 45] [48] 1 0 (by decide))
  have Z6598 := (m.poolC false [30, 63] [48] 1 0 (by decide))
  have Z6600 := (m.poolC false [30, 63] [60] 0 1 (by decide))
  have Z6626 := (m.poolC false [33, 63] [48] 1 0 (by decide))
  have Z6630 := (m.poolC false [34, 39] [48] 1 0 (by decide))
  have Z6634 := (m.poolC false [34, 43] [48] 1 0 (by decide))
  have Z6642 := (m.poolC false [34, 46] [48] 1 0 (by decide))
  have Z6650 := (m.poolC false [34, 63] [48] 1 0 (by decide))
  have Z6654 := (m.poolC false [39, 43] [48] 1 0 (by decide))
  have Z6658 := (m.poolC false [39, 45] [48] 1 0 (by decide))
  have Z6662 := (m.poolC false [39, 46] [48] 1 0 (by decide))
  have Z6666 := (m.poolC false [39, 51] [48] 1 0 (by decide))
  have Z6669 := (m.poolC false [39, 63] [48] 0 0 (by decide))
  have Z6670 := (m.poolC false [39, 63] [48] 1 0 (by decide))
  have Z6674 := (m.poolC false [43, 45] [48] 1 0 (by decide))
  have Z6678 := (m.poolC false [43, 46] [48] 1 0 (by decide))
  have Z6682 := (m.poolC false [43, 51] [48] 1 0 (by decide))
  have Z6686 := (m.poolC false [43, 63] [48] 1 0 (by decide))
  have Z6690 := (m.poolC false [45, 46] [48] 1 0 (by decide))
  have Z6698 := (m.poolC false [45, 63] [48] 1 0 (by decide))
  have Z6702 := (m.poolC false [46, 51] [48] 1 0 (by decide))
  have Z6705 := (m.poolC false [46, 63] [48] 0 0 (by decide))
  have Z6706 := (m.poolC false [46, 63] [48] 1 0 (by decide))
  have Z6710 := (m.poolC false [51, 63] [48] 1 0 (by decide))
  have Z6728 := (m.poolC false [5, 6, 46] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [5, 6, 63] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [5, 9, 45] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [5, 9, 63] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [5, 12, 45] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [5, 12, 63] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [5, 15, 45] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [5, 18, 63] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [5, 23, 46] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [5, 29, 63] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [5, 30, 46] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [5, 30, 63] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [5, 34, 63] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [5, 39, 45] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [5, 45, 63] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [5, 46, 63] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [6, 9, 46] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [6, 9, 51] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [6, 10, 34] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [6, 10, 39] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [6, 10, 63] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [6, 12, 46] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [6, 17, 46] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [6, 18, 39] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [6, 18, 45] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [6, 18, 46] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [6, 18, 51] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [6, 18, 63] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [6, 23, 45] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [6, 23, 46] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [6, 23, 51] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [6, 27, 39] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [6, 27, 46] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [6, 27, 51] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [6, 29, 46] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [6, 29, 51] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [6, 29, 63] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [6, 30, 45] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [6, 30, 46] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [6, 30, 51] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [6, 30, 63] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [6, 33, 46] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [6, 34, 63] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [6, 39, 45] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [6, 43, 63] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [6, 46, 63] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 10, 63] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 12, 39] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 45] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 12, 63] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [9, 17, 63] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [9, 18, 39] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [9, 18, 63] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 23, 45] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [9, 23, 46] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 27, 63] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 29, 63] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 30, 45] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 30, 63] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [9, 33, 63] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 39, 45] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 45, 51] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 45, 63] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 46, 63] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 51, 63] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [10, 15, 63] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [10, 17, 39] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [10, 18, 39] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [10, 18, 63] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [10, 23, 63] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [10, 27, 63] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 29, 63] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [10, 30, 39] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [10, 30, 63] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [10, 34, 63] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [10, 39, 45] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [10, 39, 63] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [10, 43, 63] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [10, 45, 63] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [10, 46, 63] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 45] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [12, 15, 51] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [12, 15, 63] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [12, 18, 63] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [12, 23, 45] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [12, 23, 46] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [12, 23, 63] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [12, 27, 39] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [12, 27, 63] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 29, 45] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [12, 29, 46] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [12, 29, 63] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [12, 30, 63] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [12, 34, 63] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [12, 39, 45] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [12, 39, 63] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [12, 45, 63] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [12, 46, 63] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [12, 51, 63] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [15, 18, 63] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [15, 23, 45] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [15, 23, 63] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 29, 45] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 29, 63] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 30, 46] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [15, 30, 63] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [15, 33, 63] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [15, 34, 63] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 39, 45] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 45, 63] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [15, 46, 63] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 51, 63] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 23, 46] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 29, 63] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 30, 39] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 30, 45] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 30, 63] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [17, 39, 45] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 45, 63] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [17, 46, 63] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [18, 23, 45] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [18, 23, 46] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 29, 63] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 30, 39] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 30, 45] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 30, 63] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 34, 46] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 34, 63] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [18, 39, 45] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 39, 63] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [18, 43, 63] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 45, 63] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [18, 51, 63] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [23, 27, 46] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [23, 29, 46] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 29, 63] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 30, 39] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 30, 45] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 30, 46] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 30, 63] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 34, 63] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 39, 45] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 43, 63] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 45, 63] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 46, 63] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [27, 29, 63] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [27, 30, 45] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [27, 30, 63] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [27, 33, 63] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [27, 34, 63] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [27, 39, 45] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [27, 45, 63] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [27, 46, 63] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [29, 30, 39] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [29, 30, 46] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [29, 30, 63] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [29, 33, 63] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [29, 34, 63] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [29, 39, 45] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [29, 39, 51] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [29, 39, 63] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [29, 43, 63] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [29, 45, 46] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [29, 45, 63] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [29, 46, 63] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [29, 51, 63] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [30, 33, 46] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [30, 33, 63] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [30, 34, 46] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [30, 34, 63] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [30, 39, 45] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [30, 39, 46] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [30, 39, 63] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [30, 43, 46] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [30, 43, 63] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [30, 45, 63] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [30, 46, 63] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [30, 51, 63] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [33, 34, 46] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [34, 46, 63] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [39, 43, 63] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [39, 45, 46] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [39, 45, 63] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [39, 46, 63] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [43, 46, 63] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [45, 46, 63] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [45, 51, 63] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [46, 51, 63] [] 0 0 (by decide))
  intro h45 h46 h47 h64 h78 h79 h86 h91 h95 h96 h103 h106 h109 h120 h124 h128
  have u45 := posOk (f:=f) (i:=45) ((cell (p:=z) (x:=44) (s:=0) (by decide) (by decide)).mpr h45)
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u47 := negOk (f:=f) (i:=47) (fun eq => h47 ((cell (p:=z) (x:=46) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u79 := posOk (f:=f) (i:=79) ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mpr h79)
  have u86 := posOk (f:=f) (i:=86) ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mpr h86)
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u109 := negOk (f:=f) (i:=109) (fun eq => h109 ((cell (p:=z) (x:=44) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u4 := Z141
  have u68 := Z142
  have u15 := (R u79 Z705 79)
  have u22 := (R u86 Z1076 86)
  have u32 := (R u96 Z1606 96)
  have u42 := (R u106 Z2136 106)
  have u53 := Z2719
  have u117 := Z2720
  have u57 := Z2912
  have u121 := Z2913
  have u122 := (R u124 (R u121 (R u106 Z2975 106) 121) 124)
  have u60 := (R u124 Z3052 124)
  have u61 := (R u57 (R u53 (R u45 Z3122 45) 53) 57)
  have good : Claims4 f s21604 := ⟨⟨⟨⟨⟨⟨(R u1 Z7 1),(R Z4696 u120 120),(R u1 Z7 1),(R u1 Z7 1)⟩,⟨(R u53 Z1043 53),(R (R Z5749 u103 103) u120 120),(R u53 Z1043 53),(R u53 Z1043 53)⟩,⟨(R (R u106 Z2186 106) u122 122),(R (R Z7342 u64 64) u128 128),(R (R u106 Z2186 106) u122 122),(R (R u106 Z2186 106) u122 122)⟩,Z3373⟩,⟨⟨(R u65 Z206 65),(R (R Z4858 u78 78) u103 103),(R u65 Z206 65),(R u65 Z206 65)⟩,⟨Z1305,Z6174,Z1305,Z1305⟩,⟨Z2487,(R (R Z7632 u64 64) u128 128),Z2487,Z2487⟩,Z3649⟩,⟨⟨Z493,(R Z5320 u91 91),Z493,Z493⟩,⟨(R u96 Z1643 96),Z6630,(R u96 Z1643 96),(R u96 Z1643 96)⟩,⟨(R u53 Z2735 53),(R (R (R Z7841 u47 47) u64 64) u128 128),(R u53 Z2735 53),(R u53 Z2735 53)⟩,Z3879⟩,⟨⟨Z771,(R Z5494 u91 91),Z771,Z771⟩,⟨Z1871,Z6999,Z1871,Z1871⟩,(R u121 Z2939 121),(R Z4344 u91 91)⟩⟩,⟨⟨⟨(R u65 Z30 65),(R Z4777 u78 78),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R u86 Z1123 86),(R Z5843 u120 120),(R u86 Z1123 86),(R u86 Z1123 86)⟩,⟨Z2233,Z7417,Z2233,Z2233⟩,Z3425⟩,⟨⟨Z310,(R (R Z4894 u78 78) u120 120),Z310,Z310⟩,⟨(R Z1340 u122 122),Z6302,(R Z1340 u122 122),(R Z1340 u122 122)⟩,⟨Z2574,(R (R (R Z7686 u47 47) u64 64) u128 128),Z2574,Z2574⟩,Z3727⟩,⟨⟨(R u4 Z561 4),(R Z5364 u103 103),(R u4 Z561 4),(R u4 Z561 4)⟩,⟨Z1712,(R Z6702 u47 47),Z1712,Z1712⟩,Z2753,(R Z3993 u78 78)⟩,⟨⟨(R u65 Z851 65),(R Z5533 u103 103),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨Z1966,(R (R Z7067 u64 64) u128 128),Z1966,Z1966⟩,(R u124 (R u121 Z3026 121) 124),Z4401⟩⟩,⟨⟨⟨(R u4 (R u1 Z92 1) 4),(R Z4798 u78 78),(R u4 (R u1 Z92 1) 4),(R u4 (R u1 Z92 1) 4)⟩,⟨Z1158,Z5966,Z1158,Z1158⟩,⟨(R u124 (R u106 Z2271 106) 124),(R (R Z7488 u64 64) u128 128),(R u124 (R u106 Z2271 106) 124),(R u124 (R u106 Z2271 106) 124)⟩,Z3491⟩,⟨⟨(R u68 Z366 68),Z5223,(R u68 Z366 68),(R u68 Z366 68)⟩,⟨Z1447,(R Z6386 u46 46),Z1447,Z1447⟩,⟨Z2645,(R (R (R Z7740 u64 64) u95 95) u128 128),Z2645,Z2645⟩,Z3784⟩,⟨⟨(R u45 Z609 45),Z5407,(R u45 Z609 45),(R u45 Z609 45)⟩,⟨Z1788,(R Z6844 u46 46),Z1788,Z1788⟩,(R u53 Z2810 53),(R Z4045 u78 78)⟩,⟨⟨Z942,Z5571,Z942,Z942⟩,⟨Z2036,Z7161,Z2036,Z2036⟩,(R u121 (R u117 Z3142 117) 121),Z4510⟩⟩,⟨⟨⟨(R u68 Z163 68),(R (R Z4822 u78 78) u120 120),(R u68 Z163 68),(R u68 Z163 68)⟩,⟨(R u96 (R u86 Z1219 86) 96),Z6078,(R u96 (R u86 Z1219 86) 96),(R u96 (R u86 Z1219 86) 96)⟩,⟨(R (R Z2398 u78 78) u109 109),(R Z7575 u47 47),(R (R Z2398 u78 78) u109 109),(R (R Z2398 u78 78) u109 109)⟩,Z3589⟩,⟨⟨(R u65 Z422 65),(R Z5266 u103 103),(R u65 Z422 65),(R u65 Z422 65)⟩,⟨Z1506,(R (R Z6490 u64 64) u128 128),Z1506,Z1506⟩,⟨(R Z2692 u60 60),(R (R Z7784 u47 47) u95 95),(R Z2692 u60 60),(R Z2692 u60 60)⟩,Z3833⟩,⟨⟨(R Z677 u46 46),(R (R Z5455 u91 91) u103 103),(R Z677 u46 46),(R Z677 u46 46)⟩,⟨(R u4 Z1831 4),Z6953,(R u4 Z1831 4),(R u4 Z1831 4)⟩,(R Z2884 u64 64),(R Z4270 u103 103)⟩,⟨⟨(R u4 Z986 4),(R Z5698 u120 120),(R u4 Z986 4),(R u4 Z986 4)⟩,⟨(R u57 (R u45 Z2095 45) 57),(R (R (R Z7264 u64 64) u95 95) u128 128),(R u57 (R u45 Z2095 45) 57),(R u57 (R u45 Z2095 45) 57)⟩,(R (R Z3259 u95 95) u128 128),(R Z4606 u120 120)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),(R Z4717 u120 120),(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R u117 (R u86 Z1059 86) 117),Z5800,(R u117 (R u86 Z1059 86) 117),(R u117 (R u86 Z1059 86) 117)⟩,⟨Z2193,(R Z7359 u47 47),Z2193,Z2193⟩,Z3384⟩,⟨⟨(R u65 Z218 65),(R (R Z4872 u78 78) u120 120),(R u65 Z218 65),(R u65 Z218 65)⟩,⟨Z1316,Z6210,Z1316,Z1316⟩,⟨Z2495,(R Z7649 u47 47),Z2495,Z2495⟩,Z3675⟩,⟨⟨Z517,(R Z5326 u91 91),Z517,Z517⟩,⟨(R u96 (R Z1653 u95 95) 96),Z6654,(R u96 (R Z1653 u95 95) 96),(R u96 (R Z1653 u95 95) 96)⟩,⟨(R u117 Z2739 117),(R (R (R Z7851 u46 46) u64 64) u128 128),(R u117 Z2739 117),(R u117 Z2739 117)⟩,Z3883⟩,⟨⟨(R (R Z781 u15 15) u32 32),(R Z5501 u91 91),(R (R Z781 u15 15) u32 32),(R (R Z781 u15 15) u32 32)⟩,⟨(R u117 Z1903 117),(R Z7007 u95 95),(R u117 Z1903 117),(R u117 Z1903 117)⟩,(R u121 Z2944 121),(R Z4361 u91 91)⟩⟩,⟨⟨⟨(R u65 Z34 65),(R Z4782 u78 78),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R u86 Z1127 86),(R Z5849 u120 120),(R u86 Z1127 86),(R u86 Z1127 86)⟩,⟨Z2237,(R Z7449 u46 46),Z2237,Z2237⟩,Z3441⟩,⟨⟨(R u4 Z335 4),(R (R Z4900 u78 78) u120 120),(R u4 Z335 4),(R u4 Z335 4)⟩,⟨Z1353,Z6326,Z1353,Z1353⟩,⟨Z2585,(R (R Z7701 u46 46) u95 95),Z2585,Z2585⟩,Z3735⟩,⟨⟨(R u68 Z574 68),(R Z5371 u103 103),(R u68 Z574 68),(R u68 Z574 68)⟩,⟨(R Z1738 u42 42),(R Z6728 u47 47),(R Z1738 u42 42),(R Z1738 u42 42)⟩,(R u53 Z2758 53),(R (R Z4008 u78 78) u103 103)⟩,⟨⟨(R Z887 u22 22),(R (R Z5538 u103 103) u120 120),(R Z887 u22 22),(R Z887 u22 22)⟩,⟨Z1973,Z7101,Z1973,Z1973⟩,(R u121 Z3037 121),(R Z4408 u120 120)⟩⟩,⟨⟨⟨(R u68 (R u65 Z118 65) 68),(R (R Z4804 u78 78) u91 91),(R u68 (R u65 Z118 65) 68),(R u68 (R u65 Z118 65) 68)⟩,⟨(R Z1177 u95 95),Z5986,(R Z1177 u95 95),(R Z1177 u95 95)⟩,⟨(R u106 Z2279 106),(R Z7509 u47 47),(R u106 Z2279 106),(R u106 Z2279 106)⟩,Z3501⟩,⟨⟨(R u68 Z373 68),Z5229,(R u68 Z373 68),(R u68 Z373 68)⟩,⟨(R Z1469 u61 61),Z6402,(R Z1469 u61 61),(R Z1469 u61 61)⟩,⟨Z2659,Z7757,Z2659,Z2659⟩,Z3791⟩,⟨⟨(R u79 Z639 79),(R Z5414 u120 120),(R u79 Z639 79),(R u79 Z639 79)⟩,⟨Z1799,(R (R Z6868 u64 64) u128 128),Z1799,Z1799⟩,(R u53 Z2820 53),(R Z4196 u91 91)⟩,⟨⟨(R Z964 u91 91),Z5576,(R Z964 u91 91),(R Z964 u91 91)⟩,⟨Z2050,(R (R (R Z7171 u47 47) u64 64) u128 128),Z2050,Z2050⟩,(R (R Z3180 u61 61) u64 64),(R Z4530 u103 103)⟩⟩,⟨⟨⟨(R u68 Z168 68),(R Z4840 u78 78),(R u68 Z168 68),(R u68 Z168 68)⟩,⟨(R u57 Z1242 57),Z6110,(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨(R u79 Z2446 79),(R (R Z7596 u64 64) u128 128),(R u79 Z2446 79),(R u79 Z2446 79)⟩,Z3595⟩,⟨⟨(R u65 Z430 65),Z5283,(R u65 Z430 65),(R u65 Z430 65)⟩,⟨(R u96 Z1527 96),(R (R Z6530 u64 64) u128 128),(R u96 Z1527 96),(R u96 Z1527 96)⟩,⟨(R u124 Z2706 124),(R (R (R (R Z7793 u46 46) u64 64) u95 95) u128 128),(R u124 Z2706 124),(R u124 Z2706 124)⟩,Z3840⟩,⟨⟨(R u79 Z736 79),(R (R Z5462 u91 91) u103 103),(R u79 Z736 79),(R u79 Z736 79)⟩,⟨(R u4 Z1837 4),(R Z6967 u46 46),(R u4 Z1837 4),(R u4 Z1837 4)⟩,(R u57 Z2917 57),Z4294⟩,⟨⟨(R u68 Z999 68),(R (R Z5721 u103 103) u120 120),(R u68 Z999 68),(R u68 Z999 68)⟩,⟨(R u121 Z2123 121),(R (R Z7277 u64 64) u128 128),(R u121 Z2123 121),(R u121 Z2123 121)⟩,Z3319,Z4618⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z4729,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u117 Z1067 117),Z5809,(R u117 Z1067 117),(R u117 Z1067 117)⟩,⟨(R Z2215 u47 47),(R Z7384 u46 46),(R Z2215 u47 47),(R Z2215 u47 47)⟩,Z3412⟩,⟨⟨Z250,(R Z4884 u78 78),Z250,Z250⟩,⟨Z1325,Z6234,Z1325,Z1325⟩,⟨(R Z2505 u128 128),(R (R Z7657 u47 47) u95 95),(R Z2505 u128 128),(R Z2505 u128 128)⟩,Z3684⟩,⟨⟨(R Z543 u91 91),Z5335,(R Z543 u91 91),(R Z543 u91 91)⟩,⟨(R (R u96 (R Z1657 u95 95) 96) u128 128),(R (R Z6669 u64 64) u128 128),(R (R u96 (R Z1657 u95 95) 96) u128 128),(R (R u96 (R Z1657 u95 95) 96) u128 128)⟩,(R u117 Z2743 117),(R Z3982 u78 78)⟩,⟨⟨(R u96 (R u79 Z792 79) 96),(R Z5521 u103 103),(R u96 (R u79 Z792 79) 96),(R u96 (R u79 Z792 79) 96)⟩,⟨(R Z1945 u46 46),(R Z7023 u46 46),(R Z1945 u46 46),(R Z1945 u46 46)⟩,(R u57 Z2955 57),(R Z4366 u91 91)⟩⟩,⟨⟨⟨(R u4 (R u1 Z39 1) 4),(R Z4787 u78 78),(R u4 (R u1 Z39 1) 4),(R u4 (R u1 Z39 1) 4)⟩,⟨Z1132,Z5862,Z1132,Z1132⟩,⟨Z2242,Z7462,Z2242,Z2242⟩,Z3454⟩,⟨⟨(R u4 Z345 4),Z5199,(R u4 Z345 4),(R u4 Z345 4)⟩,⟨Z1394,Z6342,Z1394,Z1394⟩,⟨(R Z2608 u122 122),Z7712,(R Z2608 u122 122),(R Z2608 u122 122)⟩,Z3741⟩,⟨⟨(R u68 Z583 68),(R Z5386 u120 120),(R u68 Z583 68),(R u68 Z583 68)⟩,⟨(R u106 Z1749 106),(R Z6775 u46 46),(R u106 Z1749 106),(R u106 Z1749 106)⟩,(R u117 (R u86 Z2786 86) 117),(R Z4026 u78 78)⟩,⟨⟨(R u86 Z903 86),Z5554,(R u86 Z903 86),(R u86 Z903 86)⟩,⟨Z1984,(R Z7115 u47 47),Z1984,Z1984⟩,(R u124 Z3088 124),Z4420⟩⟩,⟨⟨⟨(R u4 Z153 4),(R (R (R Z4809 u78 78) u91 91) u120 120),(R u4 Z153 4),(R u4 Z153 4)⟩,⟨(R Z1181 u95 95),(R Z6018 u47 47),(R Z1181 u95 95),(R Z1181 u95 95)⟩,⟨(R u124 (R u106 Z2284 106) 124),(R Z7533 u95 95),(R u124 (R u106 Z2284 106) 124),(R u124 (R u106 Z2284 106) 124)⟩,Z3547⟩,⟨⟨Z384,Z5234,Z384,Z384⟩,⟨(R Z1473 u61 61),Z6430,(R Z1473 u61 61),(R Z1473 u61 61)⟩,⟨Z2665,(R (R (R Z7765 u46 46) u64 64) u128 128),Z2665,Z2665⟩,Z3806⟩,⟨⟨Z655,(R Z5422 u91 91),Z655,Z655⟩,⟨Z1815,(R (R (R Z6882 u47 47) u64 64) u128 128),Z1815,Z1815⟩,(R u117 Z2845 117),Z4228⟩,⟨⟨(R Z969 u91 91),(R Z5582 u120 120),(R Z969 u91 91),(R Z969 u91 91)⟩,⟨Z2071,Z7221,Z2071,Z2071⟩,(R (R Z3205 u122 122) u128 128),(R (R Z4538 u103 103) u120 120)⟩⟩,⟨⟨⟨(R u68 Z172 68),(R Z4847 u78 78),(R u68 Z172 68),(R u68 Z172 68)⟩,⟨(R u121 Z1271 121),Z6130,(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨(R (R (R Z2475 u46 46) u47 47) u64 64),Z7606,(R (R (R Z2475 u46 46) u47 47) u64 64),(R (R (R Z2475 u46 46) u47 47) u64 64)⟩,Z3620⟩,⟨⟨Z452,Z5296,Z452,Z452⟩,⟨(R u96 (R u86 Z1537 86) 96),(R (R Z6566 u64 64) u128 128),(R u96 (R u86 Z1537 86) 96),(R u96 (R u86 Z1537 86) 96)⟩,⟨(R u53 Z2722 53),(R Z7805 u47 47),(R u53 Z2722 53),(R u53 Z2722 53)⟩,Z3866⟩,⟨⟨(R u79 Z746 79),(R Z5476 u91 91),(R u79 Z746 79),(R u79 Z746 79)⟩,⟨(R u68 Z1853 68),(R Z6978 u46 46),(R u68 Z1853 68),(R u68 Z1853 68)⟩,(R u57 Z2922 57),Z4308⟩,⟨⟨(R u68 Z1008 68),(R (R Z5734 u103 103) u120 120),(R u68 Z1008 68),(R u68 Z1008 68)⟩,⟨(R u106 Z2166 106),(R (R (R Z7289 u46 46) u64 64) u128 128),(R u106 Z2166 106),(R u106 Z2166 106)⟩,Z3337,(R Z4657 u120 120)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R Z4770 u78 78),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u86 Z1115 86),Z5816,(R u86 Z1115 86),(R u86 Z1115 86)⟩,⟨Z2226,(R (R Z7397 u64 64) u128 128),Z2226,Z2226⟩,Z3418⟩,⟨⟨(R Z276 u78 78),(R Z4889 u78 78),(R Z276 u78 78),(R Z276 u78 78)⟩,⟨(R Z1336 u122 122),Z6274,(R Z1336 u122 122),(R Z1336 u122 122)⟩,⟨(R u121 (R u117 Z2538 117) 121),(R Z7674 u46 46),(R u121 (R u117 Z2538 117) 121),(R u121 (R u117 Z2538 117) 121)⟩,Z3721⟩,⟨⟨(R u4 Z554 4),(R Z5352 u103 103),(R u4 Z554 4),(R u4 Z554 4)⟩,⟨(R u65 Z1689 65),Z6682,(R u65 Z1689 65),(R u65 Z1689 65)⟩,(R u117 Z2748 117),(R Z3988 u78 78)⟩,⟨⟨(R u1 Z814 1),Z5527,(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z1962,Z7047,Z1962,Z1962⟩,(R u57 Z3012 57),Z4386⟩⟩,⟨⟨⟨(R u68 (R u65 Z65 65) 68),(R Z4793 u78 78),(R u68 (R u65 Z65 65) 68),(R u68 (R u65 Z65 65) 68)⟩,⟨Z1143,(R Z5871 u120 120),Z1143,Z1143⟩,⟨(R (R Z2266 u42 42) u60 60),Z7477,(R (R Z2266 u42 42) u60 60),(R (R Z2266 u42 42) u60 60)⟩,Z3471⟩,⟨⟨(R u4 Z352 4),(R Z5204 u120 120),(R u4 Z352 4),(R u4 Z352 4)⟩,⟨(R u96 Z1431 96),Z6362,(R u96 Z1431 96),(R u96 Z1431 96)⟩,⟨Z2623,(R (R (R Z7729 u46 46) u64 64) u128 128),Z2623,Z2623⟩,Z3762⟩,⟨⟨(R u68 Z590 68),(R Z5399 u120 120),(R u68 Z590 68),(R u68 Z590 68)⟩,⟨Z1761,(R (R Z6792 u64 64) u128 128),Z1761,Z1761⟩,Z2806,(R Z4041 u78 78)⟩,⟨⟨Z935,Z5566,Z935,Z935⟩,⟨(R Z2003 u47 47),(R (R Z7141 u46 46) u95 95),(R Z2003 u47 47),(R Z2003 u47 47)⟩,(R (R u124 (R Z3101 u122 122) 124) u128 128),Z4490⟩⟩,⟨⟨⟨(R u4 Z158 4),(R (R Z4815 u78 78) u103 103),(R u4 Z158 4),(R u4 Z158 4)⟩,⟨(R (R Z1208 u22 22) u32 32),Z6038,(R (R Z1208 u22 22) u32 32),(R (R Z1208 u22 22) u32 32)⟩,⟨(R (R (R u45 Z2320 45) u46 46) u61 61),(R (R (R Z7563 u46 46) u64 64) u128 128),(R (R (R u45 Z2320 45) u46 46) u61 61),(R (R (R u45 Z2320 45) u46 46) u61 61)⟩,Z3575⟩,⟨⟨(R u1 Z398 1),(R Z5259 u103 103),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R Z1497 u95 95),(R (R Z6446 u64 64) u128 128),(R Z1497 u95 95),(R Z1497 u95 95)⟩,⟨Z2673,(R (R (R Z7775 u64 64) u95 95) u128 128),Z2673,Z2673⟩,Z3827⟩,⟨⟨Z663,(R (R Z5427 u91 91) u120 120),Z663,Z663⟩,⟨(R u4 Z1822 4),Z6910,(R u4 Z1822 4),(R u4 Z1822 4)⟩,Z2878,Z4246⟩,⟨⟨(R u4 Z978 4),(R (R Z5659 u103 103) u120 120),(R u4 Z978 4),(R u4 Z978 4)⟩,⟨(R (R Z2080 u103 103) u120 120),Z7242,(R (R Z2080 u103 103) u120 120),(R (R Z2080 u103 103) u120 120)⟩,(R (R Z3233 u61 61) u64 64),(R Z4550 u103 103)⟩⟩,⟨⟨⟨(R u1 Z176 1),(R (R Z4853 u78 78) u103 103),(R u1 Z176 1),(R u1 Z176 1)⟩,⟨Z1288,(R Z6158 u47 47),Z1288,Z1288⟩,⟨Z2481,(R Z7619 u46 46),Z2481,Z2481⟩,Z3639⟩,⟨⟨(R Z466 u42 42),(R Z5308 u120 120),(R Z466 u42 42),(R Z466 u42 42)⟩,⟨Z1566,(R (R Z6586 u46 46) u95 95),Z1566,Z1566⟩,⟨(R u53 Z2728 53),(R (R (R Z7831 u47 47) u64 64) u128 128),(R u53 Z2728 53),(R u53 Z2728 53)⟩,Z3875⟩,⟨⟨(R (R u79 Z755 79) u95 95),(R Z5489 u91 91),(R (R u79 Z755 79) u95 95),(R (R u79 Z755 79) u95 95)⟩,⟨(R u68 Z1860 68),Z6986,(R u68 Z1860 68),(R u68 Z1860 68)⟩,(R (R u57 Z2929 57) u61 61),(R Z4316 u91 91)⟩,⟨⟨(R u68 Z1015 68),(R (R Z5743 u103 103) u120 120),(R u68 Z1015 68),(R u68 Z1015 68)⟩,⟨(R u106 Z2177 106),(R (R Z7306 u64 64) u128 128),(R u106 Z2177 106),(R u106 Z2177 106)⟩,Z3353,Z4668⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z12 1),Z4702,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R u117 (R u86 Z1053 86) 117),(R Z5752 u103 103),(R u117 (R u86 Z1053 86) 117),(R u117 (R u86 Z1053 86) 117)⟩,⟨(R (R u106 Z2187 106) u122 122),Z7347,(R (R u106 Z2187 106) u122 122),(R (R u106 Z2187 106) u122 122)⟩,Z3375⟩,⟨⟨(R u65 Z207 65),(R Z4869 u78 78),(R u65 Z207 65),(R u65 Z207 65)⟩,⟨Z1311,Z6178,Z1311,Z1311⟩,⟨Z2489,Z7637,Z2489,Z2489⟩,Z3651⟩,⟨⟨Z503,(R Z5322 u91 91),Z503,Z503⟩,⟨(R u96 Z1644 96),Z6634,(R u96 Z1644 96),(R u96 Z1644 96)⟩,⟨(R (R u53 Z2736 53) u61 61),(R (R Z7842 u64 64) u128 128),(R (R u53 Z2736 53) u61 61),(R (R u53 Z2736 53) u61 61)⟩,Z3880⟩,⟨⟨Z773,(R Z5497 u91 91),Z773,Z773⟩,⟨(R u53 Z1874 53),(R (R Z7000 u64 64) u128 128),(R u53 Z1874 53),(R u53 Z1874 53)⟩,(R u121 Z2941 121),(R Z4346 u91 91)⟩⟩,⟨⟨⟨(R u65 Z31 65),(R Z4778 u78 78),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u86 Z1124 86),Z5845,(R u86 Z1124 86),(R u86 Z1124 86)⟩,⟨Z2234,(R (R Z7422 u64 64) u128 128),Z2234,Z2234⟩,Z3427⟩,⟨⟨(R u79 Z315 79),(R Z4896 u78 78),(R u79 Z315 79),(R u79 Z315 79)⟩,⟨Z1346,Z6310,Z1346,Z1346⟩,⟨Z2576,(R (R Z7687 u64 64) u128 128),Z2576,Z2576⟩,Z3729⟩,⟨⟨(R u4 Z563 4),(R Z5366 u103 103),(R u4 Z563 4),(R u4 Z563 4)⟩,⟨(R Z1734 u42 42),(R (R (R Z6705 u47 47) u64 64) u128 128),(R Z1734 u42 42),(R Z1734 u42 42)⟩,(R u53 Z2754 53),(R Z3996 u78 78)⟩,⟨⟨Z859,(R Z5535 u103 103),Z859,Z859⟩,⟨Z1968,Z7080,Z1968,Z1968⟩,(R u124 (R u121 Z3027 121) 124),Z4403⟩⟩,⟨⟨⟨(R u68 (R u65 Z115 65) 68),(R (R Z4799 u78 78) u91 91),(R u68 (R u65 Z115 65) 68),(R u68 (R u65 Z115 65) 68)⟩,⟨Z1161,Z5970,Z1161,Z1161⟩,⟨(R u124 Z2274 124),Z7495,(R u124 Z2274 124),(R u124 Z2274 124)⟩,Z3493⟩,⟨⟨(R u68 Z367 68),(R Z5224 u103 103),(R u68 Z367 68),(R u68 Z367 68)⟩,⟨Z1449,(R Z6390 u47 47),Z1449,Z1449⟩,⟨Z2646,(R (R Z7747 u64 64) u128 128),Z2646,Z2646⟩,Z3786⟩,⟨⟨(R u45 Z619 45),(R Z5408 u120 120),(R u45 Z619 45),(R u45 Z619 45)⟩,⟨Z1789,(R (R Z6847 u64 64) u128 128),Z1789,Z1789⟩,(R u53 Z2817 53),(R Z4046 u78 78)⟩,⟨⟨Z944,Z5572,Z944,Z944⟩,⟨Z2038,(R (R Z7162 u64 64) u128 128),Z2038,Z2038⟩,(R u121 (R u117 Z3149 117) 121),(R Z4520 u103 103)⟩⟩,⟨⟨⟨(R u68 Z164 68),(R Z4824 u78 78),(R u68 Z164 68),(R u68 Z164 68)⟩,⟨(R u96 (R u86 Z1222 86) 96),(R (R Z6098 u64 64) u128 128),(R u96 (R u86 Z1222 86) 96),(R u96 (R u86 Z1222 86) 96)⟩,⟨Z2433,(R (R Z7577 u64 64) u128 128),Z2433,Z2433⟩,Z3591⟩,⟨⟨(R u65 Z424 65),Z5278,(R u65 Z424 65),(R u65 Z424 65)⟩,⟨Z1507,(R (R Z6492 u64 64) u128 128),Z1507,Z1507⟩,⟨(R u124 Z2694 124),(R (R (R Z7786 u64 64) u95 95) u128 128),(R u124 Z2694 124),(R u124 Z2694 124)⟩,Z3835⟩,⟨⟨(R u79 Z732 79),(R (R Z5457 u91 91) u103 103),(R u79 Z732 79),(R u79 Z732 79)⟩,⟨(R u4 Z1833 4),(R Z6956 u47 47),(R u4 Z1833 4),(R u4 Z1833 4)⟩,(R Z2885 u64 64),Z4278⟩,⟨⟨(R u4 Z987 4),(R Z5704 u120 120),(R u4 Z987 4),(R u4 Z987 4)⟩,⟨(R u121 (R u106 Z2112 106) 121),Z7265,(R u121 (R u106 Z2112 106) 121),(R u121 (R u106 Z2112 106) 121)⟩,(R (R Z3260 u95 95) u128 128),(R Z4608 u120 120)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),(R Z4718 u120 120),(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R u117 Z1062 117),Z5801,(R u117 Z1062 117),(R u117 Z1062 117)⟩,⟨Z2198,(R (R Z7361 u64 64) u128 128),Z2198,Z2198⟩,Z3385⟩,⟨⟨(R u65 Z219 65),(R Z4874 u78 78),(R u65 Z219 65),(R u65 Z219 65)⟩,⟨Z1317,Z6214,Z1317,Z1317⟩,⟨Z2498,(R (R Z7651 u64 64) u128 128),Z2498,Z2498⟩,Z3680⟩,⟨⟨(R Z518 u15 15),Z5328,(R Z518 u15 15),(R Z518 u15 15)⟩,⟨(R (R u96 (R Z1654 u95 95) 96) u128 128),(R Z6658 u46 46),(R (R u96 (R Z1654 u95 95) 96) u128 128),(R (R u96 (R Z1654 u95 95) 96) u128 128)⟩,⟨(R u117 Z2740 117),(R (R (R Z7852 u47 47) u64 64) u128 128),(R u117 Z2740 117),(R u117 Z2740 117)⟩,Z3884⟩,⟨⟨(R (R Z783 u15 15) u32 32),(R (R Z5504 u91 91) u120 120),(R (R Z783 u15 15) u32 32),(R (R Z783 u15 15) u32 32)⟩,⟨(R u117 Z1907 117),(R (R (R Z7008 u64 64) u95 95) u128 128),(R u117 Z1907 117),(R u117 Z1907 117)⟩,(R (R u121 Z2945 121) u122 122),(R Z4362 u91 91)⟩⟩,⟨⟨⟨(R u4 (R u1 Z36 1) 4),(R Z4783 u78 78),(R u4 (R u1 Z36 1) 4),(R u4 (R u1 Z36 1) 4)⟩,⟨(R u86 Z1128 86),Z5852,(R u86 Z1128 86),(R u86 Z1128 86)⟩,⟨Z2238,(R (R Z7452 u64 64) u128 128),Z2238,Z2238⟩,Z3443⟩,⟨⟨(R u4 Z339 4),(R Z4903 u78 78),(R u4 Z339 4),(R u4 Z339 4)⟩,⟨Z1358,Z6330,Z1358,Z1358⟩,⟨Z2598,(R (R (R Z7704 u64 64) u95 95) u128 128),Z2598,Z2598⟩,Z3737⟩,⟨⟨(R u68 Z577 68),(R Z5372 u103 103),(R u68 Z577 68),(R u68 Z577 68)⟩,⟨(R u106 Z1740 106),(R (R Z6730 u64 64) u128 128),(R u106 Z1740 106),(R u106 Z1740 106)⟩,(R u53 Z2761 53),(R Z4014 u78 78)⟩,⟨⟨Z888,(R Z5540 u103 103),Z888,Z888⟩,⟨Z1974,(R (R Z7106 u64 64) u128 128),Z1974,Z1974⟩,(R u121 Z3039 121),Z4413⟩⟩,⟨⟨⟨(R u4 Z144 4),(R (R Z4806 u78 78) u91 91),(R u4 Z144 4),(R u4 Z144 4)⟩,⟨Z1178,Z6002,Z1178,Z1178⟩,⟨(R u124 (R u106 Z2280 106) 124),(R (R Z7511 u64 64) u128 128),(R u124 (R u106 Z2280 106) 124),(R u124 (R u106 Z2280 106) 124)⟩,Z3503⟩,⟨⟨(R u68 Z377 68),Z5230,(R u68 Z377 68),(R u68 Z377 68)⟩,⟨(R Z1470 u61 61),Z6422,(R Z1470 u61 61),(R Z1470 u61 61)⟩,⟨Z2660,(R (R Z7758 u64 64) u128 128),Z2660,Z2660⟩,Z3799⟩,⟨⟨(R (R Z650 u78 78) u109 109),Z5417,(R (R Z650 u78 78) u109 109),(R (R Z650 u78 78) u109 109)⟩,⟨Z1805,(R Z6870 u46 46),Z1805,Z1805⟩,(R u53 Z2821 53),Z4206⟩,⟨⟨Z966,(R Z5577 u120 120),Z966,Z966⟩,⟨Z2052,(R (R Z7172 u64 64) u128 128),Z2052,Z2052⟩,(R (R (R Z3181 u46 46) u61 61) u64 64),(R Z4532 u103 103)⟩⟩,⟨⟨⟨(R u68 Z169 68),(R Z4842 u78 78),(R u68 Z169 68),(R u68 Z169 68)⟩,⟨(R u57 Z1248 57),Z6114,(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨(R (R Z2448 u103 103) u109 109),(R Z7599 u95 95),(R (R Z2448 u103 103) u109 109),(R (R Z2448 u103 103) u109 109)⟩,Z3596⟩,⟨⟨(R u65 Z431 65),Z5292,(R u65 Z431 65),(R u65 Z431 65)⟩,⟨(R u96 (R u86 Z1528 86) 96),Z6546,(R u96 (R u86 Z1528 86) 96),(R u96 (R u86 Z1528 86) 96)⟩,⟨(R u124 Z2707 124),(R (R (R (R Z7795 u47 47) u64 64) u95 95) u128 128),(R u124 Z2707 124),(R u124 Z2707 124)⟩,Z3841⟩,⟨⟨(R u79 Z738 79),(R (R Z5463 u91 91) u103 103),(R u79 Z738 79),(R u79 Z738 79)⟩,⟨(R u4 Z1838 4),(R Z6968 u47 47),(R u4 Z1838 4),(R u4 Z1838 4)⟩,(R u57 Z2918 57),(R Z4298 u120 120)⟩,⟨⟨(R u68 Z1002 68),(R Z5723 u103 103),(R u68 Z1002 68),(R u68 Z1002 68)⟩,⟨(R u121 Z2125 121),(R Z7279 u46 46),(R u121 Z2125 121),(R u121 Z2125 121)⟩,Z3323,Z4619⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z4730,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u117 Z1069 117),Z5810,(R u117 Z1069 117),(R u117 Z1069 117)⟩,⟨Z2220,(R (R Z7387 u64 64) u128 128),Z2220,Z2220⟩,Z3413⟩,⟨⟨(R Z254 u22 22),(R (R Z4885 u78 78) u120 120),(R Z254 u22 22),(R Z254 u22 22)⟩,⟨Z1326,Z6254,Z1326,Z1326⟩,⟨(R Z2506 u128 128),(R (R (R Z7659 u64 64) u95 95) u128 128),(R Z2506 u128 128),(R Z2506 u128 128)⟩,Z3686⟩,⟨⟨Z546,(R Z5336 u120 120),Z546,Z546⟩,⟨(R (R u96 Z1658 96) u128 128),(R (R Z6670 u64 64) u128 128),(R (R u96 Z1658 96) u128 128),(R (R u96 Z1658 96) u128 128)⟩,(R u117 Z2744 117),(R Z3984 u78 78)⟩,⟨⟨(R u96 (R u79 Z794 79) 96),Z5523,(R u96 (R u79 Z794 79) 96),(R u96 (R u79 Z794 79) 96)⟩,⟨(R Z1948 u46 46),(R (R Z7026 u64 64) u128 128),(R Z1948 u46 46),(R Z1948 u46 46)⟩,Z2999,Z4374⟩⟩,⟨⟨⟨(R u68 (R u65 Z62 65) 68),(R (R Z4788 u78 78) u103 103),(R u68 (R u65 Z62 65) 68),(R u68 (R u65 Z62 65) 68)⟩,⟨Z1134,(R Z5864 u120 120),Z1134,Z1134⟩,⟨Z2247,(R (R Z7467 u64 64) u128 128),Z2247,Z2247⟩,Z3458⟩,⟨⟨(R u4 Z346 4),Z5201,(R u4 Z346 4),(R u4 Z346 4)⟩,⟨(R Z1415 u32 32),(R (R Z6346 u64 64) u128 128),(R Z1415 u32 32),(R Z1415 u32 32)⟩,⟨(R Z2610 u122 122),(R (R Z7717 u64 64) u128 128),(R Z2610 u122 122),(R Z2610 u122 122)⟩,Z3756⟩,⟨⟨(R u68 Z586 68),Z5388,(R u68 Z586 68),(R u68 Z586 68)⟩,⟨Z1750,(R (R Z6778 u64 64) u128 128),Z1750,Z1750⟩,(R u117 Z2787 117),(R Z4032 u78 78)⟩,⟨⟨(R u86 Z908 86),(R Z5555 u120 120),(R u86 Z908 86),(R u86 Z908 86)⟩,⟨(R Z1998 u47 47),(R (R Z7117 u64 64) u128 128),(R Z1998 u47 47),(R Z1998 u47 47)⟩,(R u124 Z3098 124),(R Z4472 u103 103)⟩⟩,⟨⟨⟨(R u4 Z154 4),(R (R Z4811 u78 78) u91 91),(R u4 Z154 4),(R u4 Z154 4)⟩,⟨Z1182,Z6022,Z1182,Z1182⟩,⟨(R (R (R (R u45 Z2316 45) u46 46) u47 47) u61 61),(R (R Z7535 u46 46) u95 95),(R (R (R (R u45 Z2316 45) u46 46) u47 47) u61 61),(R (R (R (R u45 Z2316 45) u46 46) u47 47) u61 61)⟩,Z3550⟩,⟨⟨Z387,(R Z5247 u103 103),Z387,Z387⟩,⟨Z1479,(R Z6434 u46 46),Z1479,Z1479⟩,⟨Z2666,(R (R (R Z7767 u47 47) u64 64) u128 128),Z2666,Z2666⟩,Z3808⟩,⟨⟨Z657,(R Z5424 u91 91),Z657,Z657⟩,⟨(R Z1816 u103 103),(R (R Z6883 u64 64) u128 128),(R Z1816 u103 103),(R Z1816 u103 103)⟩,(R u117 Z2847 117),Z4230⟩,⟨⟨Z970,(R Z5583 u120 120),Z970,Z970⟩,⟨(R (R Z2077 u103 103) u120 120),(R (R Z7226 u64 64) u128 128),(R (R Z2077 u103 103) u120 120),(R (R Z2077 u103 103) u120 120)⟩,(R (R Z3206 u122 122) u128 128),(R (R Z4540 u103 103) u120 120)⟩⟩,⟨⟨⟨(R u68 Z173 68),(R Z4848 u78 78),(R u68 Z173 68),(R u68 Z173 68)⟩,⟨(R u121 Z1279 121),Z6142,(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨(R (R (R Z2477 u46 46) u47 47) u64 64),Z7612,(R (R (R Z2477 u46 46) u47 47) u64 64),(R (R (R Z2477 u46 46) u47 47) u64 64)⟩,Z3632⟩,⟨⟨Z461,Z5297,Z461,Z461⟩,⟨(R u96 Z1539 96),(R (R Z6568 u64 64) u128 128),(R u96 Z1539 96),(R u96 Z1539 96)⟩,⟨(R u53 Z2724 53),(R (R Z7807 u64 64) u128 128),(R u53 Z2724 53),(R u53 Z2724 53)⟩,Z3868⟩,⟨⟨(R u79 Z749 79),(R (R Z5477 u91 91) u120 120),(R u79 Z749 79),(R u79 Z749 79)⟩,⟨(R u68 Z1854 68),(R Z6979 u47 47),(R u68 Z1854 68),(R u68 Z1854 68)⟩,(R u57 Z2926 57),Z4310⟩,⟨⟨(R u68 Z1010 68),(R Z5736 u103 103),(R u68 Z1010 68),(R u68 Z1010 68)⟩,⟨(R u106 Z2169 106),(R (R (R Z7291 u47 47) u64 64) u128 128),(R u106 Z2169 106),(R u106 Z2169 106)⟩,Z3341,(R Z4658 u120 120)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R Z4772 u78 78),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R u86 Z1116 86),(R Z5839 u120 120),(R u86 Z1116 86),(R u86 Z1116 86)⟩,⟨Z2228,Z7399,Z2228,Z2228⟩,Z3420⟩,⟨⟨Z281,(R (R Z4890 u78 78) u120 120),Z281,Z281⟩,⟨(R Z1337 u122 122),(R Z6282 u47 47),(R Z1337 u122 122),(R Z1337 u122 122)⟩,⟨(R u121 (R u117 Z2544 117) 121),(R (R Z7677 u64 64) u128 128),(R u121 (R u117 Z2544 117) 121),(R u121 (R u117 Z2544 117) 121)⟩,Z3722⟩,⟨⟨(R u4 Z555 4),Z5356,(R u4 Z555 4),(R u4 Z555 4)⟩,⟨(R u65 Z1692 65),(R (R Z6686 u64 64) u128 128),(R u65 Z1692 65),(R u65 Z1692 65)⟩,(R u117 Z2750 117),(R (R Z3989 u78 78) u91 91)⟩,⟨⟨(R u65 Z840 65),(R Z5528 u120 120),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z1963,(R (R Z7052 u64 64) u128 128),Z1963,Z1963⟩,(R u57 Z3013 57),Z4388⟩⟩,⟨⟨⟨(R u4 (R u1 Z89 1) 4),(R Z4794 u78 78),(R u4 (R u1 Z89 1) 4),(R u4 (R u1 Z89 1) 4)⟩,⟨Z1146,Z5954,Z1146,Z1146⟩,⟨(R (R Z2268 u42 42) u60 60),(R (R Z7478 u64 64) u128 128),(R (R Z2268 u42 42) u60 60),(R (R Z2268 u42 42) u60 60)⟩,Z3472⟩,⟨⟨(R u4 Z353 4),(R Z5215 u91 91),(R u4 Z353 4),(R u4 Z353 4)⟩,⟨(R u124 (R u96 Z1433 96) 124),Z6377,(R u124 (R u96 Z1433 96) 124),(R u124 (R u96 Z1433 96) 124)⟩,⟨Z2634,(R (R (R Z7731 u47 47) u64 64) u128 128),Z2634,Z2634⟩,Z3763⟩,⟨⟨(R u68 Z592 68),Z5401,(R u68 Z592 68),(R u68 Z592 68)⟩,⟨Z1765,(R (R Z6817 u64 64) u128 128),Z1765,Z1765⟩,(R u53 Z2807 53),(R Z4042 u78 78)⟩,⟨⟨Z938,Z5567,Z938,Z938⟩,⟨Z2030,(R (R (R Z7144 u64 64) u95 95) u128 128),Z2030,Z2030⟩,(R u124 (R Z3102 u122 122) 124),Z4494⟩⟩,⟨⟨⟨(R u68 Z160 68),(R Z4817 u78 78),(R u68 Z160 68),(R u68 Z160 68)⟩,⟨(R u96 (R u86 Z1210 86) 96),Z6042,(R u96 (R u86 Z1210 86) 96),(R u96 (R u86 Z1210 86) 96)⟩,⟨(R u106 Z2385 106),(R (R (R Z7565 u47 47) u64 64) u128 128),(R u106 Z2385 106),(R u106 Z2385 106)⟩,Z3581⟩,⟨⟨(R u65 Z415 65),(R Z5261 u103 103),(R u65 Z415 65),(R u65 Z415 65)⟩,⟨Z1498,Z6470,Z1498,Z1498⟩,⟨Z2678,(R (R Z7779 u47 47) u95 95),Z2678,Z2678⟩,Z3828⟩,⟨⟨Z664,(R Z5429 u91 91),Z664,Z664⟩,⟨(R u4 Z1825 4),Z6911,(R u4 Z1825 4),(R u4 Z1825 4)⟩,(R Z2880 u64 64),(R Z4253 u91 91)⟩,⟨⟨(R u4 Z980 4),(R Z5662 u103 103),(R u4 Z980 4),(R u4 Z980 4)⟩,⟨(R (R Z2081 u103 103) u120 120),(R (R Z7247 u64 64) u128 128),(R (R Z2081 u103 103) u120 120),(R (R Z2081 u103 103) u120 120)⟩,(R (R (R Z3234 u47 47) u61 61) u64 64),(R Z4552 u103 103)⟩⟩,⟨⟨⟨(R u1 Z180 1),(R (R Z4854 u78 78) u103 103),(R u1 Z180 1),(R u1 Z180 1)⟩,⟨Z1299,Z6162,Z1299,Z1299⟩,⟨Z2482,(R (R Z7622 u64 64) u128 128),Z2482,Z2482⟩,Z3641⟩,⟨⟨(R u106 Z476 106),(R Z5313 u91 91),(R u106 Z476 106),(R u106 Z476 106)⟩,⟨Z1568,(R (R (R Z6598 u64 64) u95 95) u128 128),Z1568,Z1568⟩,⟨(R u53 Z2729 53),(R (R Z7836 u64 64) u128 128),(R u53 Z2729 53),(R u53 Z2729 53)⟩,Z3876⟩,⟨⟨(R (R u79 Z756 79) u95 95),(R (R Z5490 u91 91) u120 120),(R (R u79 Z756 79) u95 95),(R (R u79 Z756 79) u95 95)⟩,⟨(R u68 Z1862 68),(R Z6989 u47 47),(R u68 Z1862 68),(R u68 Z1862 68)⟩,(R u121 Z2936 121),(R Z4322 u91 91)⟩,⟨⟨(R u68 Z1016 68),(R Z5745 u103 103),(R u68 Z1016 68),(R u68 Z1016 68)⟩,⟨(R u106 Z2180 106),(R (R Z7331 u64 64) u128 128),(R u106 Z2180 106),(R u106 Z2180 106)⟩,Z3355,(R Z4678 u120 120)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z13 1),(R Z4714 u120 120),(R u1 Z13 1),(R u1 Z13 1)⟩,⟨(R u117 (R u86 Z1056 86) 117),Z5797,(R u117 (R u86 Z1056 86) 117),(R u117 (R u86 Z1056 86) 117)⟩,⟨(R (R u106 Z2188 106) u122 122),(R (R Z7352 u64 64) u128 128),(R (R u106 Z2188 106) u122 122),(R (R u106 Z2188 106) u122 122)⟩,Z3376⟩,⟨⟨(R u65 Z208 65),(R Z4870 u78 78),(R u65 Z208 65),(R u65 Z208 65)⟩,⟨Z1313,Z6182,Z1313,Z1313⟩,⟨Z2491,(R Z7640 u47 47),Z2491,Z2491⟩,Z3671⟩,⟨⟨(R Z514 u15 15),(R (R Z5323 u91 91) u120 120),(R Z514 u15 15),(R Z514 u15 15)⟩,⟨(R u96 Z1646 96),(R Z6642 u47 47),(R u96 Z1646 96),(R u96 Z1646 96)⟩,⟨(R u117 Z2737 117),(R (R (R Z7847 u47 47) u64 64) u128 128),(R u117 Z2737 117),(R u117 Z2737 117)⟩,Z3881⟩,⟨⟨(R (R Z779 u15 15) u32 32),(R Z5498 u91 91),(R (R Z779 u15 15) u32 32),(R (R Z779 u15 15) u32 32)⟩,⟨(R u53 (R u45 Z1879 45) 53),(R (R Z7005 u46 46) u95 95),(R u53 (R u45 Z1879 45) 53),(R u53 (R u45 Z1879 45) 53)⟩,(R u121 Z2942 121),(R (R Z4354 u91 91) u120 120)⟩⟩,⟨⟨⟨(R u65 Z32 65),(R Z4779 u78 78),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u86 Z1125 86),Z5846,(R u86 Z1125 86),(R u86 Z1125 86)⟩,⟨Z2235,(R Z7430 u46 46),Z2235,Z2235⟩,Z3428⟩,⟨⟨(R Z330 u103 103),(R Z4897 u78 78),(R Z330 u103 103),(R Z330 u103 103)⟩,⟨Z1347,(R Z6314 u95 95),Z1347,Z1347⟩,⟨Z2581,(R (R Z7696 u64 64) u128 128),Z2581,Z2581⟩,Z3732⟩,⟨⟨(R u4 Z564 4),(R Z5368 u103 103),(R u4 Z564 4),(R u4 Z564 4)⟩,⟨Z1735,(R (R (R Z6706 u47 47) u64 64) u128 128),Z1735,Z1735⟩,(R u53 Z2755 53),(R Z4002 u78 78)⟩,⟨⟨Z864,(R Z5536 u103 103),Z864,Z864⟩,⟨Z1971,(R (R Z7081 u64 64) u128 128),Z1971,Z1971⟩,(R u124 (R u121 Z3028 121) 124),(R Z4405 u120 120)⟩⟩,⟨⟨⟨(R u68 (R u65 Z116 65) 68),(R (R Z4801 u78 78) u91 91),(R u68 (R u65 Z116 65) 68),(R u68 (R u65 Z116 65) 68)⟩,⟨Z1162,Z5974,Z1162,Z1162⟩,⟨(R u124 Z2276 124),(R (R Z7500 u64 64) u128 128),(R u124 Z2276 124),(R u124 Z2276 124)⟩,Z3495⟩,⟨⟨(R u68 Z371 68),Z5226,(R u68 Z371 68),(R u68 Z371 68)⟩,⟨Z1450,Z6394,Z1450,Z1450⟩,⟨Z2648,(R (R Z7753 u64 64) u128 128),Z2648,Z2648⟩,Z3787⟩,⟨⟨(R Z620 u15 15),Z5410,(R Z620 u15 15),(R Z620 u15 15)⟩,⟨Z1790,(R (R Z6853 u47 47) u95 95),Z1790,Z1790⟩,(R u53 Z2818 53),(R Z4047 u78 78)⟩,⟨⟨Z950,(R Z5573 u120 120),Z950,Z950⟩,⟨Z2040,(R Z7168 u46 46),Z2040,Z2040⟩,Z3158,(R Z4526 u103 103)⟩⟩,⟨⟨⟨(R u68 Z166 68),(R Z4825 u78 78),(R u68 Z166 68),(R u68 Z166 68)⟩,⟨Z1235,(R (R Z6100 u64 64) u128 128),Z1235,Z1235⟩,⟨(R u79 Z2434 79),Z7582,(R u79 Z2434 79),(R u79 Z2434 79)⟩,Z3593⟩,⟨⟨(R u65 Z427 65),Z5279,(R u65 Z427 65),(R u65 Z427 65)⟩,⟨Z1510,Z6494,Z1510,Z1510⟩,⟨(R u124 Z2700 124),(R (R Z7788 u47 47) u95 95),(R u124 Z2700 124),(R u124 Z2700 124)⟩,Z3837⟩,⟨⟨(R u79 Z733 79),(R (R Z5458 u91 91) u103 103),(R u79 Z733 79),(R u79 Z733 79)⟩,⟨(R u4 Z1834 4),Z6957,(R u4 Z1834 4),(R u4 Z1834 4)⟩,(R u57 Z2914 57),Z4286⟩,⟨⟨(R u4 Z989 4),(R Z5719 u103 103),(R u4 Z989 4),(R u4 Z989 4)⟩,⟨(R u121 (R u106 Z2117 106) 121),Z7266,(R u121 (R u106 Z2117 106) 121),(R u121 (R u106 Z2117 106) 121)⟩,(R (R Z3261 u95 95) u128 128),Z4614⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R Z4719 u120 120),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R u117 Z1064 117),Z5806,(R u117 Z1064 117),(R u117 Z1064 117)⟩,⟨(R Z2210 u47 47),(R (R (R Z7369 u64 64) u95 95) u128 128),(R Z2210 u47 47),(R Z2210 u47 47)⟩,Z3386⟩,⟨⟨Z225,(R Z4875 u78 78),Z225,Z225⟩,⟨Z1320,(R Z6218 u46 46),Z1320,Z1320⟩,⟨(R Z2501 u128 128),(R Z7654 u95 95),(R Z2501 u128 128),(R Z2501 u128 128)⟩,Z3682⟩,⟨⟨(R u79 Z526 79),(R Z5329 u103 103),(R u79 Z526 79),(R u79 Z526 79)⟩,⟨(R (R u96 (R Z1655 u95 95) 96) u128 128),(R Z6662 u47 47),(R (R u96 (R Z1655 u95 95) 96) u128 128),(R (R u96 (R Z1655 u95 95) 96) u128 128)⟩,(R u117 Z2741 117),Z3885⟩,⟨⟨(R Z784 u32 32),(R (R Z5505 u91 91) u120 120),(R Z784 u32 32),(R Z784 u32 32)⟩,⟨Z1924,(R Z7013 u47 47),Z1924,Z1924⟩,(R u57 Z2951 57),(R Z4363 u91 91)⟩⟩,⟨⟨⟨(R u4 (R u1 Z37 1) 4),(R (R Z4784 u78 78) u91 91),(R u4 (R u1 Z37 1) 4),(R u4 (R u1 Z37 1) 4)⟩,⟨Z1129,(R Z5853 u120 120),Z1129,Z1129⟩,⟨Z2239,(R (R Z7458 u47 47) u95 95),Z2239,Z2239⟩,Z3446⟩,⟨⟨(R u4 Z340 4),Z5194,(R u4 Z340 4),(R u4 Z340 4)⟩,⟨Z1363,(R Z6334 u46 46),Z1363,Z1363⟩,⟨Z2602,Z7706,Z2602,Z2602⟩,Z3738⟩,⟨⟨(R u68 Z580 68),Z5383,(R u68 Z580 68),(R u68 Z580 68)⟩,⟨(R u106 Z1743 106),(R Z6744 u46 46),(R u106 Z1743 106),(R u106 Z1743 106)⟩,(R u117 Z2784 117),(R Z4016 u78 78)⟩,⟨⟨(R u86 Z895 86),(R Z5541 u103 103),(R u86 Z895 86),(R u86 Z895 86)⟩,⟨Z1975,Z7112,Z1975,Z1975⟩,(R u124 Z3086 124),Z4414⟩⟩,⟨⟨⟨(R u4 Z148 4),(R (R Z4807 u78 78) u91 91),(R u4 Z148 4),(R u4 Z148 4)⟩,⟨(R Z1179 u95 95),Z6006,(R Z1179 u95 95),(R Z1179 u95 95)⟩,⟨(R u106 Z2281 106),Z7516,(R u106 Z2281 106),(R u106 Z2281 106)⟩,Z3505⟩,⟨⟨(R u68 Z378 68),(R Z5231 u120 120),(R u68 Z378 68),(R u68 Z378 68)⟩,⟨(R Z1471 u61 61),Z6425,(R Z1471 u61 61),(R Z1471 u61 61)⟩,⟨Z2661,(R (R Z7762 u64 64) u128 128),Z2661,Z2661⟩,Z3801⟩,⟨⟨Z653,(R Z5419 u91 91),Z653,Z653⟩,⟨(R Z1813 u103 103),(R (R Z6873 u64 64) u128 128),(R Z1813 u103 103),(R Z1813 u103 103)⟩,(R u53 Z2822 53),(R Z4210 u103 103)⟩,⟨⟨(R Z967 u91 91),Z5579,(R Z967 u91 91),(R Z967 u91 91)⟩,⟨Z2055,(R (R Z7201 u64 64) u128 128),Z2055,Z2055⟩,(R (R (R Z3182 u46 46) u61 61) u64 64),(R Z4534 u103 103)⟩⟩,⟨⟨⟨(R u68 Z170 68),(R Z4843 u78 78),(R u68 Z170 68),(R u68 Z170 68)⟩,⟨(R u121 Z1268 121),Z6118,(R u121 Z1268 121),(R u121 Z1268 121)⟩,⟨Z2454,(R (R Z7601 u46 46) u95 95),Z2454,Z2454⟩,Z3611⟩,⟨⟨Z436,Z5293,Z436,Z436⟩,⟨(R u96 Z1530 96),(R Z6558 u47 47),(R u96 Z1530 96),(R u96 Z1530 96)⟩,⟨(R Z2715 u120 120),(R (R (R Z7796 u64 64) u95 95) u128 128),(R Z2715 u120 120),(R Z2715 u120 120)⟩,Z3854⟩,⟨⟨(R u79 Z740 79),(R Z5474 u91 91),(R u79 Z740 79),(R u79 Z740 79)⟩,⟨(R u68 Z1848 68),Z6969,(R u68 Z1848 68),(R u68 Z1848 68)⟩,(R u57 Z2920 57),Z4305⟩,⟨⟨(R u68 Z1004 68),(R Z5724 u103 103),(R u68 Z1004 68),(R u68 Z1004 68)⟩,⟨(R u106 Z2163 106),(R (R Z7282 u64 64) u128 128),(R u106 Z2163 106),(R u106 Z2163 106)⟩,Z3325,Z4652⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R Z4768 u78 78),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u86 Z1103 86),(R Z5812 u120 120),(R u86 Z1103 86),(R u86 Z1103 86)⟩,⟨Z2222,(R (R (R Z7394 u46 46) u64 64) u128 128),Z2222,Z2222⟩,Z3415⟩,⟨⟨(R u86 Z264 86),(R Z4887 u78 78),(R u86 Z264 86),(R u86 Z264 86)⟩,⟨Z1328,Z6266,Z1328,Z1328⟩,⟨(R u57 (R u53 Z2512 53) 57),(R (R Z7666 u64 64) u128 128),(R u57 (R u53 Z2512 53) 57),(R u57 (R u53 Z2512 53) 57)⟩,Z3691⟩,⟨⟨(R u4 Z548 4),Z5338,(R u4 Z548 4),(R u4 Z548 4)⟩,⟨Z1659,(R Z6674 u46 46),Z1659,Z1659⟩,(R u117 Z2745 117),(R Z3985 u78 78)⟩,⟨⟨(R u96 Z804 96),Z5525,(R u96 Z804 96),(R u96 Z804 96)⟩,⟨Z1954,(R (R Z7030 u64 64) u128 128),Z1954,Z1954⟩,(R u57 Z3010 57),(R Z4378 u103 103)⟩⟩,⟨⟨⟨(R u68 (R u65 Z63 65) 68),(R Z4790 u78 78),(R u68 (R u65 Z63 65) 68),(R u68 (R u65 Z63 65) 68)⟩,⟨Z1135,(R Z5865 u120 120),Z1135,Z1135⟩,⟨Z2249,(R (R Z7473 u64 64) u128 128),Z2249,Z2249⟩,Z3469⟩,⟨⟨(R u4 Z347 4),Z5202,(R u4 Z347 4),(R u4 Z347 4)⟩,⟨(R (R Z1419 u32 32) u60 60),Z6350,(R (R Z1419 u32 32) u60 60),(R (R Z1419 u32 32) u60 60)⟩,⟨(R Z2611 u122 122),(R Z7719 u46 46),(R Z2611 u122 122),(R Z2611 u122 122)⟩,Z3758⟩,⟨⟨(R u68 Z587 68),Z5389,(R u68 Z587 68),(R u68 Z587 68)⟩,⟨(R u106 Z1752 106),(R Z6789 u46 46),(R u106 Z1752 106),(R u106 Z1752 106)⟩,(R u117 (R u86 Z2788 86) 117),(R (R Z4034 u78 78) u120 120)⟩,⟨⟨Z914,Z5557,Z914,Z914⟩,⟨Z2000,(R (R Z7127 u64 64) u128 128),Z2000,Z2000⟩,(R (R u124 (R Z3099 u122 122) 124) u128 128),Z4478⟩⟩,⟨⟨⟨(R u4 Z155 4),(R (R Z4812 u78 78) u91 91),(R u4 Z155 4),(R u4 Z155 4)⟩,⟨(R (R Z1203 u22 22) u32 32),(R (R Z6026 u64 64) u128 128),(R (R Z1203 u22 22) u32 32),(R (R Z1203 u22 22) u32 32)⟩,⟨(R (R (R (R u45 Z2318 45) u46 46) u47 47) u61 61),(R (R (R Z7538 u64 64) u95 95) u128 128),(R (R (R (R u45 Z2318 45) u46 46) u47 47) u61 61),(R (R (R (R u45 Z2318 45) u46 46) u47 47) u61 61)⟩,Z3566⟩,⟨⟨(R u1 Z389 1),Z5249,(R u1 Z389 1),(R u1 Z389 1)⟩,⟨Z1481,(R Z6438 u47 47),Z1481,Z1481⟩,⟨Z2667,(R (R Z7768 u64 64) u128 128),Z2667,Z2667⟩,Z3823⟩,⟨⟨Z658,(R Z5425 u91 91),Z658,Z658⟩,⟨(R Z1817 u103 103),(R Z6898 u47 47),(R Z1817 u103 103),(R Z1817 u103 103)⟩,(R (R Z2857 u103 103) u120 120),Z4234⟩,⟨⟨(R u4 Z973 4),Z5586,(R u4 Z973 4),(R u4 Z973 4)⟩,⟨(R Z2078 u103 103),Z7232,(R Z2078 u103 103),(R Z2078 u103 103)⟩,(R Z3209 u122 122),(R Z4546 u103 103)⟩⟩,⟨⟨⟨(R u68 Z174 68),(R (R Z4850 u78 78) u103 103),(R u68 Z174 68),(R u68 Z174 68)⟩,⟨(R u121 Z1280 121),Z6146,(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨(R (R (R Z2478 u46 46) u47 47) u64 64),(R Z7615 u47 47),(R (R (R Z2478 u46 46) u47 47) u64 64),(R (R (R Z2478 u46 46) u47 47) u64 64)⟩,Z3635⟩,⟨⟨(R Z462 u42 42),(R Z5303 u120 120),(R Z462 u42 42),(R Z462 u42 42)⟩,⟨(R u96 (R u86 Z1541 86) 96),(R Z6574 u95 95),(R u96 (R u86 Z1541 86) 96),(R u96 (R u86 Z1541 86) 96)⟩,⟨(R u53 Z2725 53),(R (R Z7817 u64 64) u128 128),(R u53 Z2725 53),(R u53 Z2725 53)⟩,Z3873⟩,⟨⟨(R (R u79 Z752 79) u95 95),(R Z5479 u91 91),(R (R u79 Z752 79) u95 95),(R (R u79 Z752 79) u95 95)⟩,⟨(R u68 Z1857 68),Z6980,(R u68 Z1857 68),(R u68 Z1857 68)⟩,(R u57 Z2927 57),Z4312⟩,⟨⟨(R u68 Z1012 68),(R Z5737 u103 103),(R u68 Z1012 68),(R u68 Z1012 68)⟩,⟨(R u106 Z2173 106),(R Z7303 u46 46),(R u106 Z2173 106),(R u106 Z2173 106)⟩,Z3351,(R Z4659 u120 120)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R (R Z4773 u78 78) u103 103),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u86 Z1118 86),Z5841,(R u86 Z1118 86),(R u86 Z1118 86)⟩,⟨Z2230,Z7405,Z2230,Z2230⟩,Z3422⟩,⟨⟨(R Z302 u15 15),(R Z4892 u78 78),(R Z302 u15 15),(R Z302 u15 15)⟩,⟨(R Z1338 u122 122),Z6294,(R Z1338 u122 122),(R Z1338 u122 122)⟩,⟨(R u121 (R u117 Z2550 117) 121),(R (R Z7681 u64 64) u128 128),(R u121 (R u117 Z2550 117) 121),(R u121 (R u117 Z2550 117) 121)⟩,Z3725⟩,⟨⟨(R u4 Z557 4),(R Z5359 u120 120),(R u4 Z557 4),(R u4 Z557 4)⟩,⟨(R u65 Z1698 65),(R (R Z6690 u46 46) u47 47),(R u65 Z1698 65),(R u65 Z1698 65)⟩,(R u117 Z2751 117),(R (R Z3991 u78 78) u91 91)⟩,⟨⟨(R u65 Z845 65),Z5530,(R u65 Z845 65),(R u65 Z845 65)⟩,⟨Z1964,Z7062,Z1964,Z1964⟩,(R u57 Z3014 57),Z4396⟩⟩,⟨⟨⟨(R u4 (R u1 Z90 1) 4),(R (R Z4795 u78 78) u120 120),(R u4 (R u1 Z90 1) 4),(R u4 (R u1 Z90 1) 4)⟩,⟨Z1151,Z5958,Z1151,Z1151⟩,⟨(R u106 Z2269 106),(R (R (R Z7485 u46 46) u64 64) u128 128),(R u106 Z2269 106),(R u106 Z2269 106)⟩,Z3488⟩,⟨⟨(R u68 Z361 68),(R (R Z5218 u91 91) u120 120),(R u68 Z361 68),(R u68 Z361 68)⟩,⟨(R u124 (R u96 Z1438 96) 124),Z6378,(R u124 (R u96 Z1438 96) 124),(R u124 (R u96 Z1438 96) 124)⟩,⟨Z2635,(R Z7735 u95 95),Z2635,Z2635⟩,Z3778⟩,⟨⟨Z595,Z5402,Z595,Z595⟩,⟨Z1782,(R Z6826 u47 47),Z1782,Z1782⟩,(R u53 Z2808 53),(R Z4043 u78 78)⟩,⟨⟨Z940,(R Z5568 u120 120),Z940,Z940⟩,⟨Z2032,(R (R Z7151 u64 64) u128 128),Z2032,Z2032⟩,(R (R u124 (R Z3104 u122 122) 124) u128 128),(R Z4498 u120 120)⟩⟩,⟨⟨⟨(R u68 Z161 68),(R Z4819 u78 78),(R u68 Z161 68),(R u68 Z161 68)⟩,⟨(R u96 Z1213 96),Z6054,(R u96 Z1213 96),(R u96 Z1213 96)⟩,⟨(R u106 Z2386 106),Z7572,(R u106 Z2386 106),(R u106 Z2386 106)⟩,Z3585⟩,⟨⟨(R u65 Z418 65),(R Z5263 u103 103),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R Z1499 u95 95),(R Z6482 u47 47),(R Z1499 u95 95),(R Z1499 u95 95)⟩,⟨(R Z2690 u60 60),(R (R (R Z7781 u64 64) u95 95) u128 128),(R Z2690 u60 60),(R Z2690 u60 60)⟩,Z3829⟩,⟨⟨Z666,(R Z5430 u91 91),Z666,Z666⟩,⟨(R u4 Z1827 4),(R (R Z6916 u64 64) u128 128),(R u4 Z1827 4),(R u4 Z1827 4)⟩,(R Z2881 u64 64),Z4257⟩,⟨⟨(R u4 Z982 4),Z5678,(R u4 Z982 4),(R u4 Z982 4)⟩,⟨(R Z2082 u120 120),(R (R Z7256 u64 64) u128 128),(R Z2082 u120 120),(R Z2082 u120 120)⟩,(R (R (R Z3235 u47 47) u61 61) u64 64),Z4594⟩⟩,⟨⟨⟨(R u1 Z186 1),(R (R (R Z4855 u78 78) u103 103) u120 120),(R u1 Z186 1),(R u1 Z186 1)⟩,⟨Z1300,(R (R Z6166 u64 64) u128 128),Z1300,Z1300⟩,⟨Z2484,(R (R Z7626 u64 64) u128 128),Z2484,Z2484⟩,Z3642⟩,⟨⟨(R u106 Z482 106),(R (R Z5316 u91 91) u103 103),(R u106 Z482 106),(R u106 Z482 106)⟩,⟨Z1571,(R (R (R Z6600 u64 64) u95 95) u128 128),Z1571,Z1571⟩,⟨(R u53 Z2731 53),(R (R Z7837 u46 46) u47 47),(R u53 Z2731 53),(R u53 Z2731 53)⟩,Z3877⟩,⟨⟨(R (R u79 Z757 79) u95 95),(R Z5492 u91 91),(R (R u79 Z757 79) u95 95),(R (R u79 Z757 79) u95 95)⟩,⟨(R u68 Z1863 68),Z6990,(R u68 Z1863 68),(R u68 Z1863 68)⟩,(R u121 Z2937 121),(R (R Z4328 u91 91) u103 103)⟩,⟨⟨Z1023,(R Z5746 u103 103),Z1023,Z1023⟩,⟨(R (R u106 Z2183 106) u122 122),(R Z7339 u46 46),(R (R u106 Z2183 106) u122 122),(R (R u106 Z2183 106) u122 122)⟩,Z3357,Z4686⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z14 1),(R Z4716 u120 120),(R u1 Z14 1),(R u1 Z14 1)⟩,⟨(R u117 (R u86 Z1058 86) 117),(R Z5798 u120 120),(R u117 (R u86 Z1058 86) 117),(R u117 (R u86 Z1058 86) 117)⟩,⟨Z2189,(R Z7358 u46 46),Z2189,Z2189⟩,Z3382⟩,⟨⟨(R u65 Z212 65),(R Z4871 u78 78),(R u65 Z212 65),(R u65 Z212 65)⟩,⟨Z1315,Z6206,Z1315,Z1315⟩,⟨Z2493,(R (R Z7642 u64 64) u128 128),Z2493,Z2493⟩,Z3672⟩,⟨⟨(R Z515 u15 15),(R Z5325 u91 91),(R Z515 u15 15),(R Z515 u15 15)⟩,⟨(R u96 Z1649 96),(R (R Z6650 u64 64) u128 128),(R u96 Z1649 96),(R u96 Z1649 96)⟩,⟨(R u117 Z2738 117),(R (R (R (R Z7850 u46 46) u47 47) u64 64) u128 128),(R u117 Z2738 117),(R u117 Z2738 117)⟩,Z3882⟩,⟨⟨(R Z780 u15 15),(R (R Z5499 u91 91) u120 120),(R Z780 u15 15),(R Z780 u15 15)⟩,⟨(R u53 (R u45 Z1885 45) 53),(R (R Z7006 u47 47) u95 95),(R u53 (R u45 Z1885 45) 53),(R u53 (R u45 Z1885 45) 53)⟩,(R u121 Z2943 121),(R (R Z4356 u91 91) u120 120)⟩⟩,⟨⟨⟨(R u65 Z33 65),(R (R Z4780 u78 78) u120 120),(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R u86 Z1126 86),(R Z5848 u120 120),(R u86 Z1126 86),(R u86 Z1126 86)⟩,⟨Z2236,(R (R Z7433 u64 64) u128 128),Z2236,Z2236⟩,Z3430⟩,⟨⟨Z334,(R (R Z4899 u78 78) u120 120),Z334,Z334⟩,⟨Z1349,Z6322,Z1349,Z1349⟩,⟨Z2582,(R Z7699 u95 95),Z2582,Z2582⟩,Z3733⟩,⟨⟨(R u4 Z566 4),(R (R Z5369 u103 103) u120 120),(R u4 Z566 4),(R u4 Z566 4)⟩,⟨(R Z1736 u42 42),(R (R Z6710 u64 64) u128 128),(R Z1736 u42 42),(R Z1736 u42 42)⟩,(R u53 Z2756 53),(R Z4004 u78 78)⟩,⟨⟨(R Z885 u22 22),(R Z5537 u103 103),(R Z885 u22 22),(R Z885 u22 22)⟩,⟨Z1972,(R (R Z7094 u64 64) u128 128),Z1972,Z1972⟩,(R u121 Z3036 121),(R Z4406 u120 120)⟩⟩,⟨⟨⟨(R u68 (R u65 Z117 65) 68),(R (R (R Z4802 u78 78) u91 91) u103 103),(R u68 (R u65 Z117 65) 68),(R u68 (R u65 Z117 65) 68)⟩,⟨(R Z1176 u95 95),Z5978,(R Z1176 u95 95),(R Z1176 u95 95)⟩,⟨(R u124 Z2278 124),Z7506,(R u124 Z2278 124),(R u124 Z2278 124)⟩,Z3500⟩,⟨⟨(R u68 Z372 68),Z5228,(R u68 Z372 68),(R u68 Z372 68)⟩,⟨Z1461,(R (R Z6398 u64 64) u128 128),Z1461,Z1461⟩,⟨Z2649,(R Z7755 u46 46),Z2649,Z2649⟩,Z3789⟩,⟨⟨(R u79 Z637 79),(R Z5413 u120 120),(R u79 Z637 79),(R u79 Z637 79)⟩,⟨Z1793,(R (R (R Z6855 u64 64) u95 95) u128 128),Z1793,Z1793⟩,(R u53 Z2819 53),(R Z4048 u78 78)⟩,⟨⟨Z956,Z5575,Z956,Z956⟩,⟨Z2044,(R (R (R Z7169 u46 46) u64 64) u128 128),Z2044,Z2044⟩,(R (R (R Z3179 u46 46) u61 61) u64 64),(R Z4528 u103 103)⟩⟩,⟨⟨⟨(R u68 Z167 68),(R (R Z4838 u78 78) u103 103),(R u68 Z167 68),(R u68 Z167 68)⟩,⟨(R u57 Z1239 57),Z6106,(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨(R u79 Z2437 79),(R (R Z7587 u64 64) u128 128),(R u79 Z2437 79),(R u79 Z2437 79)⟩,Z3594⟩,⟨⟨(R u65 Z428 65),Z5280,(R u65 Z428 65),(R u65 Z428 65)⟩,⟨Z1519,Z6510,Z1519,Z1519⟩,⟨(R u124 Z2701 124),(R (R (R Z7790 u64 64) u95 95) u128 128),(R u124 Z2701 124),(R u124 Z2701 124)⟩,Z3839⟩,⟨⟨(R u79 Z735 79),(R (R (R Z5460 u91 91) u103 103) u120 120),(R u79 Z735 79),(R u79 Z735 79)⟩,⟨(R u4 Z1836 4),Z6965,(R u4 Z1836 4),(R u4 Z1836 4)⟩,(R u57 Z2916 57),Z4290⟩,⟨⟨(R u4 Z990 4),(R Z5720 u103 103),(R u4 Z990 4),(R u4 Z990 4)⟩,⟨(R u121 (R u106 Z2119 106) 121),Z7272,(R u121 (R u106 Z2119 106) 121),(R u121 (R u106 Z2119 106) 121)⟩,(R Z3263 u95 95),Z4617⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R Z4720 u120 120),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R u117 Z1065 117),(R Z5807 u120 120),(R u117 Z1065 117),(R u117 Z1065 117)⟩,⟨(R Z2212 u47 47),(R (R Z7382 u64 64) u128 128),(R Z2212 u47 47),(R Z2212 u47 47)⟩,Z3390⟩,⟨⟨(R Z249 u22 22),(R Z4883 u78 78),(R Z249 u22 22),(R Z249 u22 22)⟩,⟨Z1322,Z6226,Z1322,Z1322⟩,⟨(R Z2503 u128 128),(R (R Z7656 u46 46) u95 95),(R Z2503 u128 128),(R Z2503 u128 128)⟩,Z3683⟩,⟨⟨(R u79 Z532 79),Z5333,(R u79 Z532 79),(R u79 Z532 79)⟩,⟨(R (R u96 (R Z1656 u95 95) 96) u128 128),Z6666,(R (R u96 (R Z1656 u95 95) 96) u128 128),(R (R u96 (R Z1656 u95 95) 96) u128 128)⟩,(R u117 Z2742 117),Z3886⟩,⟨⟨(R u96 (R u79 Z790 79) 96),(R Z5508 u91 91),(R u96 (R u79 Z790 79) 96),(R u96 (R u79 Z790 79) 96)⟩,⟨Z1937,(R (R Z7021 u64 64) u128 128),Z1937,Z1937⟩,(R u57 Z2953 57),(R Z4364 u91 91)⟩⟩,⟨⟨⟨(R u4 (R u1 Z38 1) 4),(R Z4785 u78 78),(R u4 (R u1 Z38 1) 4),(R u4 (R u1 Z38 1) 4)⟩,⟨Z1130,(R Z5859 u120 120),Z1130,Z1130⟩,⟨Z2240,(R (R (R Z7460 u64 64) u95 95) u128 128),Z2240,Z2240⟩,Z3451⟩,⟨⟨(R u4 Z341 4),(R Z5197 u103 103),(R u4 Z341 4),(R u4 Z341 4)⟩,⟨Z1364,(R Z6338 u47 47),Z1364,Z1364⟩,⟨(R Z2607 u122 122),(R (R Z7711 u64 64) u128 128),(R Z2607 u122 122),(R Z2607 u122 122)⟩,Z3739⟩,⟨⟨(R u68 Z581 68),Z5385,(R u68 Z581 68),(R u68 Z581 68)⟩,⟨(R u106 Z1746 106),(R (R Z6747 u64 64) u128 128),(R u106 Z1746 106),(R u106 Z1746 106)⟩,(R u117 Z2785 117),(R Z4024 u78 78)⟩,⟨⟨(R u86 Z897 86),Z5552,(R u86 Z897 86),(R u86 Z897 86)⟩,⟨Z1976,(R Z7114 u46 46),Z1976,Z1976⟩,(R u124 Z3087 124),Z4418⟩⟩,⟨⟨⟨(R u4 Z152 4),(R (R Z4808 u78 78) u91 91),(R u4 Z152 4),(R u4 Z152 4)⟩,⟨(R Z1180 u95 95),Z6010,(R Z1180 u95 95),(R Z1180 u95 95)⟩,⟨(R u124 (R u106 Z2282 106) 124),(R (R Z7530 u64 64) u128 128),(R u124 (R u106 Z2282 106) 124),(R u124 (R u106 Z2282 106) 124)⟩,Z3540⟩,⟨⟨(R u68 Z379 68),Z5233,(R u68 Z379 68),(R u68 Z379 68)⟩,⟨(R Z1472 u61 61),Z6426,(R Z1472 u61 61),(R Z1472 u61 61)⟩,⟨Z2663,(R (R Z7763 u46 46) u47 47),Z2663,Z2663⟩,Z3803⟩,⟨⟨Z654,(R (R Z5420 u91 91) u103 103),Z654,Z654⟩,⟨(R Z1814 u103 103),(R (R (R Z6880 u46 46) u64 64) u128 128),(R Z1814 u103 103),(R Z1814 u103 103)⟩,(R u117 Z2843 117),Z4218⟩,⟨⟨(R Z968 u91 91),Z5580,(R Z968 u91 91),(R Z968 u91 91)⟩,⟨Z2067,Z7209,Z2067,Z2067⟩,(R (R Z3183 u46 46) u61 61),(R Z4536 u103 103)⟩⟩,⟨⟨⟨(R u68 Z171 68),(R (R Z4845 u78 78) u120 120),(R u68 Z171 68),(R u68 Z171 68)⟩,⟨(R u121 Z1270 121),Z6126,(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨Z2472,(R (R (R Z7604 u64 64) u95 95) u128 128),Z2472,Z2472⟩,Z3613⟩,⟨⟨Z440,(R Z5294 u120 120),Z440,Z440⟩,⟨(R u86 Z1531 86),Z6562,(R u86 Z1531 86),(R u86 Z1531 86)⟩,⟨(R u53 Z2721 53),(R Z7800 u47 47),(R u53 Z2721 53),(R u53 Z2721 53)⟩,Z3861⟩,⟨⟨(R u79 Z744 79),(R Z5475 u91 91),(R u79 Z744 79),(R u79 Z744 79)⟩,⟨(R u68 Z1851 68),(R (R Z6970 u64 64) u128 128),(R u68 Z1851 68),(R u68 Z1851 68)⟩,(R u57 Z2921 57),Z4306⟩,⟨⟨(R u68 Z1006 68),(R Z5733 u103 103),(R u68 Z1006 68),(R u68 Z1006 68)⟩,⟨(R u106 Z2164 106),(R (R Z7286 u64 64) u128 128),(R u106 Z2164 106),(R u106 Z2164 106)⟩,Z3331,Z4656⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R (R Z4769 u78 78) u91 91),(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R u86 Z1114 86),(R Z5813 u120 120),(R u86 Z1114 86),(R u86 Z1114 86)⟩,⟨Z2224,(R (R (R Z7396 u47 47) u64 64) u128 128),Z2224,Z2224⟩,Z3417⟩,⟨⟨(R u86 Z270 86),(R Z4888 u78 78),(R u86 Z270 86),(R u86 Z270 86)⟩,⟨Z1331,Z6270,Z1331,Z1331⟩,⟨(R u57 (R u53 Z2518 53) 57),(R (R Z7672 u64 64) u128 128),(R u57 (R u53 Z2518 53) 57),(R u57 (R u53 Z2518 53) 57)⟩,Z3719⟩,⟨⟨(R u4 Z551 4),Z5339,(R u4 Z551 4),(R u4 Z551 4)⟩,⟨(R u1 Z1663 1),(R Z6678 u47 47),(R u1 Z1663 1),(R u1 Z1663 1)⟩,(R u117 Z2747 117),(R Z3986 u78 78)⟩,⟨⟨Z811,Z5526,Z811,Z811⟩,⟨Z1961,(R (R (R Z7035 u47 47) u64 64) u128 128),Z1961,Z1961⟩,(R u57 Z3011 57),(R Z4380 u103 103)⟩⟩,⟨⟨⟨(R u68 (R u65 Z64 65) 68),(R Z4792 u78 78),(R u68 (R u65 Z64 65) 68),(R u68 (R u65 Z64 65) 68)⟩,⟨Z1137,Z5868,Z1137,Z1137⟩,⟨(R Z2264 u42 42),(R Z7475 u46 46),(R Z2264 u42 42),(R Z2264 u42 42)⟩,Z3470⟩,⟨⟨(R u4 Z351 4),Z5203,(R u4 Z351 4),(R u4 Z351 4)⟩,⟨(R (R Z1420 u32 32) u60 60),Z6358,(R (R Z1420 u32 32) u60 60),(R (R Z1420 u32 32) u60 60)⟩,⟨Z2613,(R (R Z7722 u64 64) u128 128),Z2613,Z2613⟩,Z3759⟩,⟨⟨(R u68 Z589 68),Z5398,(R u68 Z589 68),(R u68 Z589 68)⟩,⟨(R u106 Z1755 106),Z6791,(R u106 Z1755 106),(R u106 Z1755 106)⟩,(R u117 (R u86 Z2789 86) 117),(R (R Z4036 u78 78) u120 120)⟩,⟨⟨Z917,Z5558,Z917,Z917⟩,⟨(R Z2001 u47 47),(R (R Z7136 u64 64) u128 128),(R Z2001 u47 47),(R Z2001 u47 47)⟩,(R (R u124 (R Z3100 u122 122) 124) u128 128),Z4486⟩⟩,⟨⟨⟨(R u4 Z157 4),(R Z4814 u78 78),(R u4 Z157 4),(R u4 Z157 4)⟩,⟨(R Z1207 u32 32),Z6030,(R Z1207 u32 32),(R Z1207 u32 32)⟩,⟨(R (R (R (R u45 Z2319 45) u46 46) u47 47) u61 61),(R Z7553 u46 46),(R (R (R (R u45 Z2319 45) u46 46) u47 47) u61 61),(R (R (R (R u45 Z2319 45) u46 46) u47 47) u61 61)⟩,Z3570⟩,⟨⟨(R u1 Z392 1),Z5251,(R u1 Z392 1),(R u1 Z392 1)⟩,⟨(R Z1495 u95 95),Z6442,(R Z1495 u95 95),(R Z1495 u95 95)⟩,⟨Z2670,(R (R Z7773 u47 47) u95 95),Z2670,Z2670⟩,Z3826⟩,⟨⟨Z660,(R Z5426 u91 91),Z660,Z660⟩,⟨Z1818,Z6899,Z1818,Z1818⟩,Z2871,(R Z4238 u120 120)⟩,⟨⟨(R u4 Z976 4),(R Z5654 u103 103),(R u4 Z976 4),(R u4 Z976 4)⟩,⟨(R (R Z2079 u103 103) u120 120),(R (R Z7237 u64 64) u128 128),(R (R Z2079 u103 103) u120 120),(R (R Z2079 u103 103) u120 120)⟩,(R (R (R Z3232 u47 47) u61 61) u64 64),(R Z4548 u103 103)⟩⟩,⟨⟨⟨Z175,(R (R Z4852 u78 78) u103 103),Z175,Z175⟩,⟨(R Z1282 u91 91),Z6150,(R Z1282 u91 91),(R Z1282 u91 91)⟩,⟨(R (R Z2479 u47 47) u64 64),(R (R Z7617 u64 64) u128 128),(R (R Z2479 u47 47) u64 64),(R (R Z2479 u47 47) u64 64)⟩,Z3637⟩,⟨⟨(R Z464 u42 42),Z5305,(R Z464 u42 42),(R Z464 u42 42)⟩,⟨Z1564,(R Z6578 u95 95),Z1564,Z1564⟩,⟨(R u53 Z2726 53),(R (R Z7822 u64 64) u128 128),(R u53 Z2726 53),(R u53 Z2726 53)⟩,Z3874⟩,⟨⟨(R (R u79 Z754 79) u95 95),(R Z5488 u91 91),(R (R u79 Z754 79) u95 95),(R (R u79 Z754 79) u95 95)⟩,⟨(R u68 Z1859 68),(R (R Z6981 u64 64) u128 128),(R u68 Z1859 68),(R u68 Z1859 68)⟩,(R u57 Z2928 57),(R Z4313 u91 91)⟩,⟨⟨(R u68 Z1013 68),(R Z5741 u103 103),(R u68 Z1013 68),(R u68 Z1013 68)⟩,⟨(R u106 Z2175 106),Z7305,(R u106 Z2175 106),(R u106 Z2175 106)⟩,Z3352,Z4666⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),(R Z4775 u78 78),(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R u86 Z1119 86),Z5842,(R u86 Z1119 86),(R u86 Z1119 86)⟩,⟨Z2232,(R (R Z7410 u64 64) u128 128),Z2232,Z2232⟩,Z3424⟩,⟨⟨(R Z303 u15 15),(R Z4893 u78 78),(R Z303 u15 15),(R Z303 u15 15)⟩,⟨(R Z1339 u122 122),Z6298,(R Z1339 u122 122),(R Z1339 u122 122)⟩,⟨(R u121 (R u117 Z2551 117) 121),(R (R (R Z7684 u46 46) u64 64) u128 128),(R u121 (R u117 Z2551 117) 121),(R u121 (R u117 Z2551 117) 121)⟩,Z3726⟩,⟨⟨(R u4 Z560 4),Z5362,(R u4 Z560 4),(R u4 Z560 4)⟩,⟨Z1706,(R (R (R Z6698 u46 46) u64 64) u128 128),Z1706,Z1706⟩,(R u117 Z2752 117),(R (R Z3992 u78 78) u91 91)⟩,⟨⟨(R u65 Z849 65),Z5531,(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1965,(R Z7064 u46 46),Z1965,Z1965⟩,(R u57 Z3015 57),Z4398⟩⟩,⟨⟨⟨(R u4 (R u1 Z91 1) 4),(R Z4797 u78 78),(R u4 (R u1 Z91 1) 4),(R u4 (R u1 Z91 1) 4)⟩,⟨Z1156,Z5962,Z1156,Z1156⟩,⟨(R u106 Z2270 106),(R (R (R Z7487 u47 47) u64 64) u128 128),(R u106 Z2270 106),(R u106 Z2270 106)⟩,Z3489⟩,⟨⟨(R u68 Z365 68),(R Z5220 u91 91),(R u68 Z365 68),(R u68 Z365 68)⟩,⟨(R u124 (R u96 Z1439 96) 124),Z6382,(R u124 (R u96 Z1439 96) 124),(R u124 (R u96 Z1439 96) 124)⟩,⟨Z2639,(R (R Z7738 u47 47) u95 95),Z2639,Z2639⟩,Z3780⟩,⟨⟨Z599,(R Z5404 u120 120),Z599,Z599⟩,⟨Z1787,(R (R Z6828 u64 64) u128 128),Z1787,Z1787⟩,(R u53 Z2809 53),(R Z4044 u78 78)⟩,⟨⟨Z941,Z5570,Z941,Z941⟩,⟨Z2033,(R Z7159 u46 46),Z2033,Z2033⟩,(R u121 (R u117 Z3136 117) 121),Z4506⟩⟩,⟨⟨⟨(R u68 Z162 68),(R Z4820 u78 78),(R u68 Z162 68),(R u68 Z162 68)⟩,⟨(R u96 Z1216 96),Z6077,(R u96 Z1216 96),(R u96 Z1216 96)⟩,⟨(R u106 Z2391 106),(R Z7574 u46 46),(R u106 Z2391 106),(R u106 Z2391 106)⟩,Z3586⟩,⟨⟨(R u65 Z421 65),(R (R Z5264 u103 103) u120 120),(R u65 Z421 65),(R u65 Z421 65)⟩,⟨Z1500,Z6486,Z1500,Z1500⟩,⟨(R Z2691 u60 60),(R (R Z7783 u46 46) u95 95),(R Z2691 u60 60),(R Z2691 u60 60)⟩,Z3830⟩,⟨⟨Z669,(R Z5445 u91 91),Z669,Z669⟩,⟨(R u4 Z1828 4),(R Z6929 u47 47),(R u4 Z1828 4),(R u4 Z1828 4)⟩,(R Z2883 u64 64),Z4266⟩,⟨⟨(R u4 Z984 4),Z5679,(R u4 Z984 4),(R u4 Z984 4)⟩,⟨Z2083,(R Z7259 u95 95),Z2083,Z2083⟩,(R (R Z3237 u47 47) u61 61),Z4598⟩⟩,⟨⟨⟨(R u65 Z202 65),(R (R Z4857 u78 78) u103 103),(R u65 Z202 65),(R u65 Z202 65)⟩,⟨Z1302,Z6170,Z1302,Z1302⟩,⟨Z2485,(R (R (R Z7629 u46 46) u64 64) u128 128),Z2485,Z2485⟩,Z3647⟩,⟨⟨(R Z487 u78 78),(R Z5318 u91 91),(R Z487 u78 78),(R Z487 u78 78)⟩,⟨(R (R Z1574 u15 15) u32 32),(R (R Z6626 u64 64) u128 128),(R (R Z1574 u15 15) u32 32),(R (R Z1574 u15 15) u32 32)⟩,⟨(R u53 Z2732 53),(R (R (R Z7839 u46 46) u64 64) u128 128),(R u53 Z2732 53),(R u53 Z2732 53)⟩,Z3878⟩,⟨⟨Z758,(R Z5493 u91 91),Z758,Z758⟩,⟨(R u68 Z1864 68),(R Z6998 u47 47),(R u68 Z1864 68),(R u68 Z1864 68)⟩,(R u121 Z2938 121),(R Z4334 u91 91)⟩,⟨⟨(R u53 Z1038 53),(R (R Z5748 u103 103) u120 120),(R u53 Z1038 53),(R u53 Z1038 53)⟩,⟨(R (R u106 Z2185 106) u122 122),(R Z7340 u47 47),(R (R u106 Z2185 106) u122 122),(R (R u106 Z2185 106) u122 122)⟩,Z3359,Z4690⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p21604 ok21604)
