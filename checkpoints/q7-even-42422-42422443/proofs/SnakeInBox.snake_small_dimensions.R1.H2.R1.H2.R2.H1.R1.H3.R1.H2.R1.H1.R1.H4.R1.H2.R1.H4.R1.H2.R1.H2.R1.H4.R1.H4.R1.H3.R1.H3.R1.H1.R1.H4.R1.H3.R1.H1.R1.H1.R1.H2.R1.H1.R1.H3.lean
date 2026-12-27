import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H1_R1_H4_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1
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
private def s26253 : Store4 := (node (node (node (node (node (node (lf 90119) (lf 139646903238684) (lf 90119) (lf 90119)) (node (lf 7046766631) (lf 963872580610506782) (lf 7046766631) (lf 7046766631)) (node (lf 8707800064226900869260) (lf 1022425978204897318) (lf 8707800064226900869260) (lf 8707800064226900869260)) (lf 15906709681)) (node (node (lf 1646761) (lf 98964972961844) (lf 1646761) (lf 1646761)) (node (lf 1369121227708629008) (lf 113257751363628) (lf 1369121227708629008) (lf 1369121227708629008)) (node (lf 16443482309) (lf 972854491232059404) (lf 16443482309) (lf 16443482309)) (lf 13872496543863466164280)) (node (node (lf 5570207763) (lf 138546787581959) (lf 5570207763) (lf 5570207763)) (node (lf 11584834533905444192282) (lf 9298077849736501100602) (lf 11584834533905444192282) (lf 11584834533905444192282)) (node (lf 139653010940118) (lf 990895282047123476) (lf 139653010940118) (lf 139653010940118)) (lf 3490077)) (node (node (lf 18143888236557) (lf 1008918473160097820) (lf 18143888236557) (lf 18143888236557)) (node (lf 127007486189767) (lf 1022408384273760268) (lf 127007486189767) (lf 127007486189767)) (node (lf 15638257865) (lf 11006361636) (lf 15638257865) (lf 15638257865)) (lf 3318163))) (node (node (node (lf 1204363) (lf 138547391594526) (lf 1204363) (lf 1204363)) (node (lf 15637881001) (lf 1008919572671741982) (lf 15637881001) (lf 15637881001)) (node (lf 122609439694991) (lf 2056254) (lf 122609439694991) (lf 122609439694991)) (lf 811091)) (node (node (lf 7453250302387237781643) (lf 963882479369502796) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 12550824083) (lf 8412526041208705155118) (lf 12550824083) (lf 12550824083)) (node (lf 135804653084887) (lf 675618013592076302) (lf 135804653084887) (lf 135804653084887)) (lf 2089087)) (node (node (lf 99516071190675) (lf 125351036698652) (lf 99516071190675) (lf 99516071190675)) (node (lf 33538661785629) (lf 9371981919621785370682) (lf 33538661785629) (lf 33538661785629)) (node (lf 123709890896033) (lf 87970996813846) (lf 123709890896033) (lf 123709890896033)) (lf 3309873)) (node (node (lf 34636831121431) (lf 1135024762163740700) (lf 34636831121431) (lf 34636831121431)) (node (lf 5436416069) (lf 1130491476929937422) (lf 5436416069) (lf 5436416069)) (node (lf 1941731) (lf 11811668016) (lf 1941731) (lf 1941731)) (lf 3457387))) (node (node (node (lf 122887) (lf 8926461996) (lf 122887) (lf 122887)) (node (lf 33538393350157) (lf 1144037459110920222) (lf 33538393350157) (lf 33538393350157)) (node (lf 114912858317001) (lf 5903597691702104670220) (lf 114912858317001) (lf 114912858317001)) (lf 1859795)) (node (node (lf 113811198713999) (lf 1026938371710943318) (lf 113811198713999) (lf 113811198713999)) (node (lf 9002839869819446395028) (lf 9298122879135705120814) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 1777753) (lf 91268994875406) (lf 1777753) (lf 1777753)) (lf 3482023)) (node (node (lf 2214797335) (lf 139646432804892) (lf 2214797335) (lf 2214797335)) (node (lf 12685090977) (lf 1035940072535146572) (lf 12685090977) (lf 12685090977)) (node (lf 107598678076773038304280612) (lf 90170288537626) (lf 107598678076773038304280612) (lf 107598678076773038304280612)) (lf 3195205)) (node (node (lf 123156108083344) (lf 95660598984734) (lf 123156108083344) (lf 123156108083344)) (node (lf 1663051) (lf 1022405086409916438) (lf 1663051) (lf 1663051)) (node (lf 7315693645) (lf 108864268189756) (lf 7315693645) (lf 7315693645)) (lf 3391869))) (node (node (node (lf 335897) (lf 1035923580867362862) (lf 335897) (lf 335897)) (node (lf 91277957943849737030778894) (lf 1008905279020367916) (lf 91277957943849737030778894) (lf 91277957943849737030778894)) (node (lf 679955) (lf 6493974566855176880140) (lf 679955) (lf 679955)) (lf 2007221)) (node (node (lf 5436219409) (lf 1035953267547095140) (lf 5436219409) (lf 5436219409)) (node (lf 1405154423310975000) (lf 963869284357554228) (lf 1405154423310975000) (lf 1405154423310975000)) (node (lf 1008925627905540248) (lf 14899331086) (lf 1008925627905540248) (lf 1008925627905540248)) (lf 3260687)) (node (node (lf 12416458905) (lf 1026919677798285340) (lf 12416458905) (lf 12416458905)) (node (lf 55530505150531) (lf 1035951067651424352) (lf 55530505150531) (lf 55530505150531)) (node (lf 131407277777095) (lf 882793492458749984) (lf 131407277777095) (lf 131407277777095)) (lf 3359063)) (node (node (lf 1026919682161262724) (lf 1008901980485435422) (lf 1026919682161262724) (lf 1026919682161262724)) (node (lf 12249124497688531386380) (lf 1022420480244023328) (lf 12249124497688531386380) (lf 12249124497688531386380)) (node (lf 8523735087) (lf 14899789894) (lf 8523735087) (lf 8523735087)) (lf 95666437472284)))) (node (node (node (node (lf 286731) (lf 98964972404766) (lf 286731) (lf 286731)) (node (lf 3825606697) (lf 102262634922014) (lf 3825606697) (lf 3825606697)) (node (lf 1695823) (lf 16845766704) (lf 1695823) (lf 1695823)) (lf 130857723297968)) (node (node (lf 1812045835) (lf 1135006071204577332) (lf 1812045835) (lf 1812045835)) (node (lf 1450153) (lf 123153356161068) (lf 1450153) (lf 1450153)) (node (lf 1098999269854691524) (lf 114358605185036) (lf 1098999269854691524) (lf 1098999269854691524)) (lf 2056379)) (node (node (lf 12013707411) (lf 1144052852273938437) (lf 12013707411) (lf 12013707411)) (node (lf 1126003273486450858) (lf 9298086856935755857978) (lf 1126003273486450858) (lf 1126003273486450858)) (node (lf 53332287299617) (lf 972858889278570516) (lf 53332287299617) (lf 53332287299617)) (lf 3244321)) (node (node (lf 33537051025421) (lf 1135019264605519900) (lf 33537051025421) (lf 33537051025421)) (node (lf 127008023044291) (lf 1022425976460066828) (lf 127008023044291) (lf 127008023044291)) (node (lf 1049465172316979368) (lf 990888686185218086) (lf 1049465172316979368) (lf 1049465172316979368)) (lf 3514795))) (node (node (node (lf 1597587) (lf 139647037456414) (lf 1597587) (lf 1597587)) (node (lf 3959791659) (lf 1135020364117164062) (lf 3959791659) (lf 3959791659)) (node (lf 8781650092566125297862) (lf 15235334214) (lf 8781650092566125297862) (lf 8781650092566125297862)) (lf 2023669)) (node (node (lf 81000833945388945089052676) (lf 112159112495180) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 31339638464533) (lf 7600896323561772761134) (lf 31339638464533) (lf 31339638464533)) (node (lf 122609976631447) (lf 5903651735997144842254) (lf 122609976631447) (lf 122609976631447)) (lf 210015244632126)) (node (node (lf 810731505810817156) (lf 139646432690204) (lf 810731505810817156) (lf 810731505810817156)) (node (lf 11658617006051033448476) (lf 7896134317226884448332) (lf 11658617006051033448476) (lf 11658617006051033448476)) (node (lf 1013431976714698912) (lf 120956345892886) (lf 1013431976714698912) (lf 1013431976714698912)) (lf 3309881)) (node (node (lf 34636696870927) (lf 123153356161052) (lf 34636696870927) (lf 34636696870927)) (node (lf 7047094345) (lf 1022431474152505358) (lf 7047094345) (lf 7047094345)) (node (lf 1958115) (lf 118759067680816) (lf 1958115) (lf 1958115)) (lf 3482023))) (node (node (node (lf 1171591) (lf 139646903238700) (lf 1171591) (lf 1171591)) (node (lf 90673421238059478307651620) (lf 1144039658134208542) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (node (lf 123709085573321) (lf 999877191997177868) (lf 123709085573321) (lf 123709085573321)) (lf 2007157)) (node (node (lf 927837190414786694) (lf 117656670634070) (lf 927837190414786694) (lf 927837190414786694)) (node (lf 12416508055) (lf 9298194936729743179822) (lf 12416508055) (lf 12416508055)) (node (lf 66526963769417) (lf 101164599672846) (lf 66526963769417) (lf 66526963769417)) (lf 3211529)) (node (node (lf 3825410069) (lf 963865983540641820) (lf 3825410069) (lf 3825410069)) (node (lf 12617973920) (lf 9372081008709192351820) (lf 12617973920) (lf 12617973920)) (node (lf 134705812644005) (lf 103364428267546) (lf 134705812644005) (lf 134705812644005)) (lf 3162439)) (node (node (lf 11476967587) (lf 113254932512798) (lf 11476967587) (lf 11476967587)) (node (lf 614411) (lf 15234940950) (lf 614411) (lf 614411)) (node (lf 7315497005) (lf 14899707964) (lf 7315497005) (lf 7315497005)) (lf 3506557))) (node (node (node (lf 1253511) (lf 1135002772535476270) (lf 1253511) (lf 1253511)) (node (lf 131403519221927) (lf 963872580610506796) (lf 131403519221927) (lf 131403519221927)) (node (lf 14430134467) (lf 87970325725196) (lf 14430134467) (lf 14430134467)) (lf 8121147479)) (node (node (lf 14026940559) (lf 1135032459349426276) (lf 14026940559) (lf 14026940559)) (node (lf 12416622761) (lf 1026919679140855860) (lf 12416622761) (lf 12416622761)) (node (lf 23220273178) (lf 990876590349172756) (lf 23220273178) (lf 23220273178)) (lf 3227925)) (node (node (lf 1269787) (lf 1144013269854748700) (lf 1269787) (lf 1269787)) (node (lf 13490495683) (lf 1135032458745413732) (lf 13490495683) (lf 13490495683)) (node (lf 135805189808295) (lf 122056528609312) (lf 135805189808295) (lf 135805189808295)) (lf 3178841)) (node (node (lf 88859811084653856798556166) (lf 1135002771930857502) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 114912724082829) (lf 1022435873407041568) (lf 114912724082829) (lf 114912724082829)) (node (lf 1958095) (lf 122060556402776) (lf 1958095) (lf 1958095)) (lf 98959536390151)))) (node (node (node (node (lf 77978150488493595035746308) (lf 117656670355486) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 11879653543) (lf 963882476215304222) (lf 11879653543) (lf 11879653543)) (node (lf 12322920481182758551566) (lf 1022424880169648188) (lf 12322920481182758551566) (lf 12322920481182758551566)) (lf 129757943038128)) (node (node (lf 10403029131) (lf 918836587625283642) (lf 10403029131) (lf 10403029131)) (node (lf 1482931) (lf 1135032458745249836) (lf 1482931) (lf 1482931)) (node (lf 1098999269451923604) (lf 14765096972) (lf 1098999269451923604) (lf 1098999269451923604)) (lf 208915598835772)) (node (node (lf 14161207443) (lf 2953035804) (lf 14161207443) (lf 14161207443)) (node (lf 1126002723126591642) (lf 8486511182484352008250) (lf 1126002723126591642) (lf 1126002723126591642)) (node (lf 123710025212121) (lf 14899380244) (lf 123710025212121) (lf 123710025212121)) (lf 3260711)) (node (node (lf 33537050976269) (lf 1035941170838618140) (lf 33537050976269) (lf 33537050976269)) (node (lf 8486466154191170060422) (lf 124809469067276) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 909411) (lf 990895283255083046) (lf 909411) (lf 909411)) (lf 3359079))) (node (node (node (lf 106501) (lf 98965106622508) (lf 106501) (lf 106501)) (node (lf 11745452171) (lf 1035945568885194782) (lf 11745452171) (lf 11745452171)) (node (lf 8781650092566125265038) (lf 1044959922616074328) (lf 8781650092566125265038) (lf 8781650092566125265038)) (lf 2007219)) (node (node (lf 918813498284261508) (lf 1008919575154917454) (lf 918813498284261508) (lf 918813498284261508)) (node (lf 99517816152213) (lf 9297996778346138517550) (lf 99517816152213) (lf 99517816152213)) (node (lf 135804653068439) (lf 720654009865863182) (lf 135804653068439) (lf 135804653068439)) (lf 140204511772894)) (node (node (lf 10256777027746147745798) (lf 112155286667292) (lf 10256777027746147745798) (lf 10256777027746147745798)) (node (lf 16980091061) (lf 8486466156383682871372) (lf 16980091061) (lf 16980091061)) (node (lf 843875) (lf 14899396630) (lf 843875) (lf 843875)) (lf 3473723)) (node (node (lf 18144022470673) (lf 1135032458745249820) (lf 18144022470673) (lf 18144022470673)) (node (lf 14564270279) (lf 1022401787740766228) (lf 14564270279) (lf 14564270279)) (node (lf 1859787) (lf 103366441533496) (lf 1859787) (lf 1859787)) (lf 3375481))) (node (node (node (lf 139271) (lf 837765197262700590) (lf 139271) (lf 139271)) (node (lf 1433647) (lf 138546787581982) (lf 1433647) (lf 1433647)) (node (lf 14027432137) (lf 999880490532110348) (lf 14027432137) (lf 14027432137)) (lf 8389566565)) (node (node (lf 2214731791) (lf 1144031962022789206) (lf 2214731791) (lf 2214731791)) (node (lf 16577257623) (lf 837768494790950964) (lf 16577257623) (lf 16577257623)) (node (lf 12691900407449987383320) (lf 122055320649742) (lf 12691900407449987383320) (lf 12691900407449987383320)) (lf 3326217)) (node (node (lf 5973155865) (lf 95665565057052) (lf 5973155865) (lf 5973155865)) (node (lf 1597507) (lf 9372081009808703979598) (lf 1597507) (lf 1597507)) (node (lf 9003074085041039229092) (lf 14765211674) (lf 9003074085041039229092) (lf 9003074085041039229092)) (lf 3375437)) (node (node (lf 1351717) (lf 126450682658846) (lf 1351717) (lf 1351717)) (node (lf 13893198019) (lf 1022420479841370138) (lf 13893198019) (lf 13893198019)) (node (lf 16980484325) (lf 1802302) (lf 16980484325) (lf 16980484325)) (lf 3408255))) (node (node (node (lf 1253509) (lf 1144009971924451374) (lf 1253509) (lf 1253509)) (node (lf 1071953480082866342) (lf 102262634922028) (lf 1071953480082866342) (lf 1071953480082866342)) (node (lf 14564352149) (lf 7969732107153134878732) (lf 14564352149) (lf 14564352149)) (lf 17114783975)) (node (node (lf 11879587985) (lf 126452763656294) (lf 11879587985) (lf 11879587985)) (node (lf 12416622761) (lf 9371981916323250487348) (lf 12416622761) (lf 12416622761)) (node (lf 16980386013) (lf 7231844334202947633172) (lf 16980386013) (lf 16980386013)) (lf 3211543)) (node (node (lf 3959676955) (lf 1008908577555300380) (lf 3959676955) (lf 3959676955)) (node (lf 15369609413) (lf 9372081023002843512934) (lf 15369609413) (lf 15369609413)) (node (lf 1908841) (lf 14899478560) (lf 1908841) (lf 1908841)) (lf 3293529)) (node (node (lf 127005338427555) (lf 1008905279020367902) (lf 127005338427555) (lf 127005338427555)) (node (lf 114912724033677) (lf 15235022880) (lf 114912724033677) (lf 114912724033677)) (node (lf 16040911023) (lf 15571075176) (lf 16040911023) (lf 16040911023)) (lf 117656670355484)))) (node (node (node (node (lf 1597573) (lf 126450682544135) (lf 1597573) (lf 1597573)) (node (lf 12416524453) (lf 112158239719454) (lf 12416524453) (lf 12416524453)) (node (lf 122609573945543) (lf 1044959920737026108) (lf 122609573945543) (lf 122609573945543)) (lf 958515)) (node (node (lf 11476787339) (lf 1135009369605242938) (lf 11476787339) (lf 11476787339)) (node (lf 1532083) (lf 1144040757645852716) (lf 1532083) (lf 1532083)) (node (lf 12618104419557713788998) (lf 81373390077966) (lf 12618104419557713788998) (lf 12618104419557713788998)) (lf 1139548161054703804)) (node (node (lf 1220629) (lf 112155286552604) (lf 1220629) (lf 1220629)) (node (lf 68723570860085) (lf 1026922977675739194) (lf 68723570860085) (lf 68723570860085)) (node (lf 123710025179297) (lf 720658407912374294) (lf 123710025179297) (lf 123710025179297)) (lf 3522861)) (node (node (lf 18144022454295) (lf 1008923970718318620) (lf 18144022454295) (lf 18144022454295)) (node (lf 4899528773) (lf 1130485979371716622) (lf 4899528773) (lf 4899528773)) (node (lf 811051) (lf 990893084902883376) (lf 811051) (lf 811051)) (lf 3342697))) (node (node (node (lf 1155205) (lf 113258623778860) (lf 1155205) (lf 1155205)) (node (lf 26941055131661) (lf 1026943867054456862) (lf 26941055131661) (lf 26941055131661)) (node (lf 53331750395977) (lf 127558584352872) (lf 53331750395977) (lf 53331750395977)) (lf 2023603)) (node (node (lf 43433863553039) (lf 1135020364721520718) (lf 43433863553039) (lf 43433863553039)) (node (lf 134702322458773) (lf 9298077843139431333934) (lf 134702322458773) (lf 134702322458773)) (node (lf 9076798002144061571222) (lf 87970459942926) (lf 9076798002144061571222) (lf 9076798002144061571222)) (lf 3227907)) (node (node (lf 14429642899) (lf 125351036813340) (lf 14429642899) (lf 14429642899)) (node (lf 69823216705567) (lf 1008918474770874444) (lf 69823216705567) (lf 69823216705567)) (node (lf 1859747) (lf 7969714100451206758426) (lf 1859747) (lf 1859747)) (lf 3309887)) (node (node (lf 10625756950164884619280) (lf 1144040757645852700) (lf 10625756950164884619280) (lf 10625756950164884619280)) (node (lf 15638012101) (lf 1044959918052671508) (lf 15638012101) (lf 15638012101)) (node (lf 1663147) (lf 14899675192) (lf 1663147) (lf 1663147)) (lf 3473785))) (node (node (node (lf 139269) (lf 963865986695086126) (lf 139269) (lf 139269)) (node (lf 34637770711055) (lf 95665565057068) (lf 34637770711055) (lf 34637770711055)) (node (lf 15101206673) (lf 990876589812301836) (lf 15101206673) (lf 15101206673)) (lf 2072821)) (node (node (lf 3288473613) (lf 123154228772960) (lf 3288473613) (lf 3288473613)) (node (lf 135252279607446) (lf 918833288083767348) (lf 135252279607446) (lf 135252279607446)) (node (lf 123709622509769) (lf 108861181181966) (lf 123709622509769) (lf 123709622509769)) (lf 3326221)) (node (node (lf 14563877015) (lf 918833285130780700) (lf 14563877015) (lf 14563877015)) (node (lf 13624729795) (lf 1144031961552978006) (lf 13624729795) (lf 13624729795)) (node (lf 57731273252903) (lf 96767761055776) (lf 57731273252903) (lf 57731273252903)) (lf 3178833)) (node (node (lf 125906229469349) (lf 810743593928343582) (lf 125906229469349) (lf 125906229469349)) (node (lf 42336231399437) (lf 1022407286104293408) (lf 42336231399437) (lf 42336231399437)) (node (lf 8523735143) (lf 8560262135479863541828) (lf 8523735143) (lf 8523735143)) (lf 3539327))) (node (node (node (lf 1384593) (lf 963869285229969460) (lf 1384593) (lf 1384593)) (node (lf 1450033) (lf 1026932871938015276) (lf 1450033) (lf 1450033)) (node (lf 14832836757) (lf 990895281510252556) (lf 14832836757) (lf 14832836757)) (lf 2023655)) (node (node (lf 1204243) (lf 1144040758115811430) (lf 1204243) (lf 1204243)) (node (lf 11584834534455804051498) (lf 7600977394952135344186) (lf 11584834534455804051498) (lf 11584834534455804051498)) (node (lf 140202833862871) (lf 90169885884436) (lf 140202833862871) (lf 140202833862871)) (lf 3326231)) (node (node (lf 12483518610) (lf 1135009369000722460) (lf 12483518610) (lf 12483518610)) (node (lf 98530627489893313900199942) (lf 1022399588180606988) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 66527500738601) (lf 990893084097576996) (lf 66527500738601) (lf 66527500738601)) (lf 3440987)) (node (node (lf 1384489) (lf 1135006070465789982) (lf 1384489) (lf 1384489)) (node (lf 121509793800333) (lf 1022431475628900388) (lf 121509793800333) (lf 121509793800333)) (lf 16040927441) (lf 126452897726492))))) (node (node (node (node (node (lf 155655) (lf 8925839390) (lf 155655) (lf 155655)) (node (lf 3288670245) (lf 1008908577555300382) (lf 3288670245) (lf 3288670245)) (node (lf 8707854109071898132620) (lf 15235072038) (lf 8707854109071898132620) (lf 8707854109071898132620)) (lf 15906513073)) (node (node (lf 7379454317793767374980) (lf 98964099989511) (lf 7379454317793767374980) (lf 7379454317793767374980)) (node (lf 11879702697) (lf 1135020364117164076) (lf 11879702697) (lf 11879702697)) (node (lf 14832672917) (lf 120955674804236) (lf 14832672917) (lf 14832672917)) (lf 13872496543863466033208)) (node (node (lf 1812127763) (lf 138547525812344) (lf 1812127763) (lf 1812127763)) (node (lf 103916399648923) (lf 9371864826031473524794) (lf 103916399648923) (lf 103916399648923)) (node (lf 139653010940110) (lf 103364025614356) (lf 139653010940110) (lf 139653010940110)) (lf 3522845)) (node (node (lf 33537319477275) (lf 1026932871938015260) (lf 33537319477275) (lf 33537319477275)) (node (lf 127008023060679) (lf 1022413881831981068) (lf 127008023060679) (lf 127008023060679)) (node (lf 15638257833) (lf 107763145932836) (lf 15638257833) (lf 15638257833)) (lf 3375457))) (node (node (node (lf 1335435) (lf 138547525812254) (lf 1335435) (lf 1335435)) (node (lf 1400875) (lf 1026933971449659422) (lf 1400875) (lf 1400875)) (node (lf 131406606491847) (lf 15235317828) (lf 131406606491847) (lf 131406606491847)) (lf 811059)) (node (node (lf 1155085) (lf 1008918475643289676) (lf 1155085) (lf 1155085)) (node (lf 1482805) (lf 810743598491795502) (lf 1482805) (lf 1482805)) (node (lf 122610110881943) (lf 990874390923231246) (lf 122610110881943) (lf 122610110881943)) (lf 210015244697710)) (node (node (lf 10268876947) (lf 126450682544156) (lf 10268876947) (lf 10268876947)) (node (lf 68723570810925) (lf 1135009369001230394) (lf 68723570810925) (lf 68723570810925)) (node (lf 123709622460577) (lf 90170020102166) (lf 123709622460577) (lf 123709622460577)) (lf 3473717)) (node (node (lf 34636831121423) (lf 1144031961552699420) (lf 34636831121423) (lf 34636831121423)) (node (lf 5973286981) (lf 1022413881966198798) (lf 5973286981) (lf 5973286981)) (node (lf 2056429) (lf 107763951239216) (lf 2056429) (lf 2056429)) (lf 3506539))) (node (node (node (lf 188423) (lf 9060679724) (lf 188423) (lf 188423)) (node (lf 59927477755949) (lf 1035953265466703902) (lf 59927477755949) (lf 59927477755949)) (node (lf 123709085573325) (lf 6051171644292049518604) (lf 123709085573325) (lf 123709085573325)) (lf 1859763)) (node (node (lf 783705509597364358) (lf 1026938371845161046) (lf 783705509597364358) (lf 783705509597364358)) (node (lf 9002857884217955877012) (lf 1008901982096457774) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 53332287348809) (lf 990888684574605326) (lf 53332287348809) (lf 53332287348809)) (lf 3514795)) (node (node (lf 3825410071) (lf 810743593928343580) (lf 3825410071) (lf 3825410071)) (node (lf 12685025441) (lf 9298194953222417596492) (lf 12685025441) (lf 12685025441)) (node (lf 107598678076771388835266596) (lf 96767358402586) (lf 107598678076771388835266596) (lf 107598678076771388835266596)) (lf 3227973)) (node (node (lf 1335331) (lf 98959536521246) (lf 1335331) (lf 1335331)) (node (lf 5302231115) (lf 1130491477466808342) (lf 5302231115) (lf 5302231115)) (node (lf 7315693613) (lf 114361826410556) (lf 7315693613) (lf 7315693613)) (lf 3416479))) (node (node (node (lf 598057) (lf 95666438078510) (lf 598057) (lf 598057)) (node (lf 97318524510375) (lf 98964099989548) (lf 97318524510375) (lf 97318524510375)) (node (lf 1761491) (lf 7231844329804901122060) (lf 1761491) (lf 1761491)) (lf 2023543)) (node (node (lf 9731956877) (lf 1035953267681312868) (lf 9731956877) (lf 9731956877)) (node (lf 1405189058262794264) (lf 1008905280631341108) (lf 1405189058262794264) (lf 1405189058262794264)) (node (lf 5570650139) (lf 127552879132686) (lf 5570650139) (lf 5570650139)) (lf 3326223)) (node (node (lf 14563942553) (lf 1035926877187244060) (lf 14563942553) (lf 14563942553)) (node (lf 55530505183301) (lf 1135030259722158176) (lf 55530505183301) (lf 55530505183301)) (node (lf 131407277777063) (lf 936836688792502304) (lf 131407277777063) (lf 131407277777063)) (lf 3408215)) (node (node (lf 1026919682362613892) (lf 1026916379263352862) (lf 1026919682362613892) (lf 1026919682362613892)) (node (lf 12249124496039062568972) (lf 1022424878290599968) (lf 12249124496039062568972) (lf 12249124496039062568972)) (node (lf 7449731119) (lf 8560262142076933308496) (lf 7449731119) (lf 7449731119)) (lf 95666571690012)))) (node (node (node (node (lf 548875) (lf 98965106622494) (lf 548875) (lf 548875)) (node (lf 7046832169) (lf 1135009369000722462) (lf 7046832169) (lf 7046832169)) (node (lf 44535523106831) (lf 1022435875017654328) (lf 44535523106831) (lf 44535523106831)) (lf 1071986469257216176)) (node (node (lf 2885787659) (lf 1144013270325116980) (lf 2885787659) (lf 2885787659)) (node (lf 1450129) (lf 1135030259721961516) (lf 1450129) (lf 1450129)) (node (lf 990910679371776148) (lf 8560262104693537964044) (lf 990910679371776148) (lf 990910679371776148)) (lf 2072701)) (node (node (lf 14161191059) (lf 1144052852743716988) (lf 14161191059) (lf 14161191059)) (node (lf 1126003273486450842) (lf 8486466146488078221370) (lf 1126003273486450842) (lf 1126003273486450842)) (node (lf 193520556769360) (lf 9932619796) (lf 193520556769360) (lf 193520556769360)) (lf 3277089)) (node (node (lf 18143888187405) (lf 1144026463994478620) (lf 18143888187405) (lf 18143888187405)) (node (lf 127008023109831) (lf 1022431474018287628) (lf 127008023109831) (lf 127008023109831)) (node (lf 909421) (lf 999895885439959078) (lf 909421) (lf 909421)) (lf 3424613))) (node (node (node (lf 1597603) (lf 95666437472300) (lf 1597603) (lf 1597603)) (node (lf 3959808043) (lf 1144027563506122782) (lf 3959808043) (lf 3959808043)) (node (lf 8191291231262545068174) (lf 1022435876628267088) (lf 8191291231262545068174) (lf 8191291231262545068174)) (lf 2056437)) (node (node (lf 81000834017446539126980612) (lf 1135019265209892940) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 33538661720085) (lf 7896044228741662457902) (lf 33538661720085) (lf 33538661720085)) (node (lf 118211661586583) (lf 693632412101591054) (lf 118211661586583) (lf 118211661586583)) (lf 1720444884563640382)) (node (node (lf 1237015) (lf 95660598984732) (lf 1237015) (lf 1237015)) (node (lf 12685107381) (lf 927853681478058060) (lf 12685107381) (lf 12685107381)) (node (lf 1013431976446263456) (lf 10066837526) (lf 1013431976446263456) (lf 1013431976446263456)) (lf 3326265)) (node (node (lf 34636696838159) (lf 1135030259721961500) (lf 34636696838159) (lf 34636696838159)) (node (lf 7047159881) (lf 138003608616974) (lf 7047159881) (lf 7047159881)) (node (lf 2056431) (lf 14765391920) (lf 2056431) (lf 2056431)) (lf 3359091))) (node (node (node (lf 1237127) (lf 139647037456428) (lf 1237127) (lf 1237127)) (node (lf 90673421238059478307651596) (lf 126451891093534) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 14027448521) (lf 78074720927756) (lf 14027448521) (lf 14027448521)) (lf 8389599349)) (node (node (lf 927837190347636870) (lf 117656804851798) (lf 927837190347636870) (lf 927837190347636870)) (node (lf 16577405095) (lf 1135002771931463726) (lf 16577405095) (lf 16577405095)) (node (lf 66526963769369) (lf 990895281644470286) (lf 66526963769369) (lf 66526963769369)) (lf 3227913)) (node (node (lf 5972893717) (lf 1008901980485435420) (lf 5972893717) (lf 5972893717)) (node (lf 12617908384) (lf 963883578008715342) (lf 12617908384) (lf 12617908384)) (node (lf 128108474179749) (lf 122056125956122) (lf 128108474179749) (lf 128108474179749)) (lf 3211591)) (node (node (lf 12013838499) (lf 117653515894814) (lf 12013838499) (lf 12013838499)) (node (lf 13893214411) (lf 16845553686) (lf 13893214411) (lf 13893214411)) (node (lf 1941733) (lf 127555966140476) (lf 1941733) (lf 1941733)) (lf 3539325))) (node (node (node (lf 1384583) (lf 1135002771930857479) (lf 1384583) (lf 1384583)) (node (lf 131403519221903) (lf 1008908577555300396) (lf 131403519221903) (lf 131403519221903)) (node (lf 14430134419) (lf 6936714439023520940044) (lf 14430134419) (lf 14430134419)) (lf 8523800679)) (node (node (lf 10805715085) (lf 1135032459483644004) (lf 10805715085) (lf 10805715085)) (node (lf 12416622745) (lf 9371972909123995729972) (lf 12416622745) (lf 12416622745)) (node (lf 190221015138330) (lf 999883789603913748) (lf 190221015138330) (lf 190221015138330)) (lf 3277077)) (node (node (lf 32437673631771) (lf 918836583665713180) (lf 32437673631771) (lf 32437673631771)) (node (lf 15369543875) (lf 1144039658134372452) (lf 15369543875) (lf 15369543875)) (node (lf 9076870068535266394310) (lf 10737926176) (lf 9076870068535266394310) (lf 9076870068535266394310)) (lf 3211609)) (node (node (lf 11745435815) (lf 1144009971319816222) (lf 11745435815) (lf 11745435815)) (node (lf 112713566560397) (lf 124809335013408) (lf 112713566560397) (lf 112713566560397)) (node (lf 1958063) (lf 14765719640) (lf 1958063) (lf 1958063)) (lf 98965106622492)))) (node (node (node (node (lf 1138821) (lf 117656804573214) (lf 1138821) (lf 1138821)) (node (lf 12416524455) (lf 1008918473160097822) (lf 12416524455) (lf 12416524455)) (node (lf 12322920480632667160590) (lf 1022425979681292348) (lf 12322920480632667160590) (lf 12322920480632667160590)) (lf 974965)) (node (node (lf 11476770955) (lf 927843786745823290) (lf 11476770955) (lf 11476770955)) (node (lf 12550840499) (lf 1144039658134208556) (lf 12550840499) (lf 12550840499)) (node (lf 1098999269854576788) (lf 14899314700) (lf 1098999269854576788) (lf 1098999269854576788)) (lf 208915598770236)) (node (node (lf 12013756563) (lf 95660598870044) (lf 12013756563) (lf 12013756563)) (node (lf 1548349) (lf 1008908579166224442) (lf 1548349) (lf 1548349)) (node (lf 123710025212113) (lf 5903651740395191353366) (lf 123710025212113) (lf 123710025212113)) (lf 3375405)) (node (node (lf 10478020867438799962124) (lf 113257751363612) (lf 10478020867438799962124) (lf 10478020867438799962124)) (node (lf 8486466157489772093574) (lf 1044959917515800588) (lf 8486466157489772093574) (lf 8486466157489772093574)) (node (lf 909387) (lf 103365233573926) (lf 909387) (lf 909387)) (lf 3424615))) (node (node (node (lf 172037) (lf 102263507337260) (lf 172037) (lf 172037)) (node (lf 12550758563) (lf 117655797940254) (lf 12550758563) (lf 12550758563)) (node (lf 8781650092016033906830) (lf 15235481688) (lf 8781650092016033906830) (lf 8781650092016033906830)) (lf 2056439)) (node (node (lf 112159649513604) (lf 1026933973664432206) (lf 112159649513604) (lf 112159649513604)) (node (lf 103916265447573) (lf 9371783754641110941742) (lf 103916265447573) (lf 103916265447573)) (node (lf 135804116066455) (lf 7674566188674247294990) (lf 135804116066455) (lf 135804116066455)) (lf 140204511707358)) (node (node (lf 10256777031044749778950) (lf 113254932512796) (lf 10256777031044749778950) (lf 10256777031044749778950)) (node (lf 138551150198964) (lf 963882478497087564) (lf 138551150198964) (lf 138551150198964)) (node (lf 1876195) (lf 720660606935629850) (lf 1876195) (lf 1876195)) (lf 3506491)) (node (node (lf 53328528793629) (lf 1144039658134208540) (lf 53328528793629) (lf 53328528793629)) (node (lf 15638012103) (lf 1022405086275698708) (lf 15638012103) (lf 15638012103)) (node (lf 1859755) (lf 12348538936) (lf 1859755) (lf 1859755)) (lf 3408249))) (node (node (node (lf 204807) (lf 918829990421299246) (lf 204807) (lf 204807)) (node (lf 34637904994343) (lf 139646433427486) (lf 34637904994343) (lf 34637904994343)) (node (lf 15101206733) (lf 81373255860236) (lf 15101206733) (lf 15101206733)) (lf 8389566517)) (node (node (lf 3288473615) (lf 1144031962157006934) (lf 3288473615) (lf 3288473615)) (node (lf 101167016493206) (lf 9297996781644673400884) (lf 101167016493206) (lf 101167016493206)) (node (lf 15101272279) (lf 9529966606) (lf 15101272279) (lf 15101272279)) (lf 3195149)) (node (node (lf 10268893333) (lf 1135002771930857500) (lf 10268893333) (lf 10268893333)) (node (lf 4765294659) (lf 1008923972329013334) (lf 4765294659) (lf 4765294659)) (node (lf 9003056068993060733092) (lf 14899429402) (lf 9003056068993060733092) (lf 9003056068993060733092)) (lf 3457357)) (node (node (lf 55528357437477) (lf 8053424158) (lf 55528357437477) (lf 55528357437477)) (node (lf 13893197963) (lf 124809334964250) (lf 13893197963) (lf 13893197963)) (node (lf 15906676941) (lf 1818686) (lf 15906676941) (lf 15906676941)) (lf 3441023))) (node (node (node (lf 1384581) (lf 837768495663366196) (lf 1384581) (lf 1384581)) (node (lf 1071953480082866318) (lf 1135009369000722476) (lf 1071953480082866318) (lf 1071953480082866318)) (node (lf 14832787653) (lf 90169349013516) (lf 14832787653) (lf 14832787653)) (lf 17114783959)) (node (node (lf 14027071633) (lf 126452897874022) (lf 14027071633) (lf 14027071633)) (node (lf 12416622745) (lf 1135006070466347060) (lf 12416622745) (lf 12416622745)) (node (lf 16980353229) (lf 7969714097152671875092) (lf 16980353229) (lf 16980353229)) (lf 3227927)) (node (node (lf 85231410240267290920763402) (lf 1026922976333217820) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 8412634141899923931268) (lf 1144052852273938552) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 66527500755045) (lf 91270471270436) (lf 66527500755045) (lf 66527500755045)) (lf 3342681)) (node (node (lf 15503515811) (lf 1026919677798285342) (lf 15503515811) (lf 15503515811)) (node (lf 121510062301325) (lf 16845635616) (lf 121510062301325) (lf 121510062301325)) (lf 17114718415) (lf 117656804573212)))) (node (node (node (node (lf 1138823) (lf 126452897726494) (lf 1138823) (lf 1138823)) (node (lf 15637749925) (lf 1135019264605519902) (lf 15637749925) (lf 15637749925)) (node (lf 114912858267791) (lf 15235252284) (lf 114912858267791) (lf 114912858267791)) (lf 974947)) (node (node (lf 13624270987) (lf 1135009369739460666) (lf 13624270987) (lf 13624270987)) (node (lf 1466531) (lf 138546787581996) (lf 1466531) (lf 1466531)) (node (lf 12618104419557713788950) (lf 5682272792713718054926) (lf 12618104419557713788950) (lf 12618104419557713788950)) (lf 1139548161054572732)) (node (node (lf 83417800140907063963435012) (lf 113254932398108) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 33539064438813) (lf 9298185936127558189114) (lf 33539064438813) (lf 33539064438813)) (node (lf 123710025113761) (lf 7969714098252183502870) (lf 123710025113761) (lf 123710025113761)) (lf 3457327)) (node (node (lf 18144022454287) (lf 1026938369496236060) (lf 18144022454287) (lf 18144022454287)) (node (lf 5436416071) (lf 1022401787338113038) (lf 5436416071) (lf 5436416071)) (node (lf 614443) (lf 101166881374256) (lf 614443) (lf 614443)) (lf 3359083))) (node (node (node (lf 1220741) (lf 117656670355500) (lf 1220741) (lf 1220741)) (node (lf 33538393350181) (lf 1035951066443415582) (lf 33538393350181) (lf 33538393350181)) (node (lf 101553310987325458780586000) (lf 1859806) (lf 101553310987325458780586000) (lf 101553310987325458780586000)) (lf 2056419)) (node (node (lf 43433863667727) (lf 1144027563976278094) (lf 43433863667727) (lf 43433863667727)) (node (lf 6936804533563976614036) (lf 927837188803641390) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 9076770979996205891734) (lf 90169483231246) (lf 9076770979996205891734) (lf 9076770979996205891734)) (lf 3326211)) (node (node (lf 963853893275631750) (lf 126450682658844) (lf 963853893275631750) (lf 963853893275631750)) (node (lf 69823216607263) (lf 9371954907919625748556) (lf 69823216607263) (lf 69823216607263)) (node (lf 1876069) (lf 990879889286758426) (lf 1876069) (lf 1876069)) (lf 3350935)) (node (node (lf 10625756950164750401552) (lf 138546787581980) (lf 10625756950164750401552) (lf 10625756950164750401552)) (node (lf 14564335817) (lf 16845537300) (lf 14564335817) (lf 14564335817)) (node (lf 9224444023323630321834) (lf 120958896029756) (lf 9224444023323630321834) (lf 9224444023323630321834)) (lf 3187075))) (node (node (node (lf 335877) (lf 963865986829303854) (lf 335877) (lf 335877)) (node (lf 61027123585039) (lf 1135002771930857516) (lf 61027123585039) (lf 61027123585039)) (node (lf 8265082710607389065360) (lf 999883789067042828) (lf 8265082710607389065360) (lf 8265082710607389065360)) (lf 16980549813)) (node (node (lf 5435957261) (lf 123154362990688) (lf 5435957261) (lf 5435957261)) (node (lf 135251876954262) (lf 9298077846437966217268) (lf 135251876954262) (lf 135251876954262)) (node (lf 123709622509721) (lf 114358739402766) (lf 123709622509721) (lf 123709622509721)) (lf 3162383)) (node (node (lf 10805780629) (lf 927840484519739420) (lf 10805780629) (lf 10805780629)) (node (lf 14161600707) (lf 9372081014206750490710) (lf 14161600707) (lf 14161600707)) (node (lf 108203214782563847118798918) (lf 7969822190140798730272) (lf 108203214782563847118798918) (lf 108203214782563847118798918)) (lf 3244369)) (node (node (lf 810740302977712260) (lf 837765192095219742) (lf 810740302977712260) (lf 810740302977712260)) (node (lf 44535388872717) (lf 1022408385615937568) (lf 44535388872717) (lf 44535388872717)) (node (lf 7449927759) (lf 14765555780) (lf 7449927759) (lf 7449927759)) (lf 138547391594503))) (node (node (node (lf 1646737) (lf 1026919680013271092) (lf 1646737) (lf 1646737)) (node (lf 26941189365801) (lf 112158239719468) (lf 26941189365801) (lf 26941189365801)) (node (lf 16443449541) (lf 103363488743436) (lf 16443449541) (lf 16443449541)) (lf 2023639)) (node (node (lf 1543675923) (lf 1144040758250029158) (lf 1543675923) (lf 1543675923)) (node (lf 11584834534455804051482) (lf 7896125300132025040954) (lf 11584834534455804051482) (lf 11584834534455804051482)) (node (lf 140202833862863) (lf 96766955749396) (lf 140202833862863) (lf 140202833862863)) (lf 3195163)) (node (node (lf 12483518602) (lf 1144016568389681180) (lf 12483518602) (lf 12483518602)) (node (lf 98531217785703672605851654) (lf 1022401787203895308) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 108807751456828358694338600) (lf 101166076067876) (lf 108807751456828358694338600) (lf 108807751456828358694338600)) (lf 3473755)) (node (node (lf 2751782949) (lf 1144013269854748702) (lf 2751782949) (lf 2751782949)) (node (lf 130305886822541) (lf 1044959919126413348) (lf 130305886822541) (lf 130305886822541)) (lf 16040927409) (lf 8926461980))))) (node (node (node (node (node (lf 548871) (lf 9060057118) (lf 548871) (lf 548871)) (node (lf 3825541157) (lf 1026922976333217822) (lf 3825541157) (lf 3825541157)) (node (lf 8707854107422429315212) (lf 1022431476434206768) (lf 8707854107422429315212) (lf 8707854107422429315212)) (lf 15638077617)) (node (node (lf 1138699) (lf 98965107179572) (lf 1138699) (lf 1138699)) (node (lf 11879702673) (lf 1026938369496236076) (lf 11879702673) (lf 11879702673)) (node (lf 16443482261) (lf 122055186432012) (lf 16443482261) (lf 16443482261)) (lf 2072827)) (node (node (lf 10134659219) (lf 139646903238776) (lf 10134659219) (lf 10134659219)) (node (lf 103916399583387) (lf 8486430117691059191866) (lf 103916399583387) (lf 103916399583387)) (node (lf 139652943757518) (lf 882786895388983316) (lf 139652943757518) (lf 139652943757518)) (lf 3178785)) (node (node (lf 15944730714125) (lf 1035940071326973980) (lf 15944730714125) (lf 15944730714125)) (node (lf 118211393151171) (lf 1022420478901846028) (lf 118211393151171) (lf 118211393151171)) (node (lf 15638241481) (lf 14765293604) (lf 15638241481) (lf 15638241481)) (lf 3408225))) (node (node (node (lf 1597579) (lf 139646903238686) (lf 1597579) (lf 1597579)) (node (lf 3154485291) (lf 1035941170838618142) (lf 3154485291) (lf 3154485291)) (node (lf 122609439662223) (lf 124809469542470) (lf 122609439662223) (lf 122609439662223)) (lf 679987)) (node (node (lf 42334217805837) (lf 1026932874152804428) (lf 42334217805837) (lf 42334217805837)) (node (lf 33538930286629) (lf 9297969756748374245422) (lf 33538930286629) (lf 33538930286629)) (node (lf 119311441649815) (lf 999881590177972238) (lf 119311441649815) (lf 119311441649815)) (lf 1720444884563640382)) (node (node (lf 12147925139) (lf 8053309468) (lf 12147925139) (lf 12147925139)) (node (lf 68723570810909) (lf 1144016568390189114) (lf 68723570810909) (lf 68723570810909)) (node (lf 1013431976714764496) (lf 96767089967126) (lf 1013431976714764496) (lf 1013431976714764496)) (lf 3227961)) (node (node (lf 17044242358287) (lf 1026943867054456860) (lf 17044242358287) (lf 17044242358287)) (node (lf 7047028805) (lf 1022420479036063758) (lf 7047028805) (lf 7047028805)) (node (lf 1941707) (lf 108863462883376) (lf 1941707) (lf 1941707)) (lf 3539307))) (node (node (node (lf 319495) (lf 138547391594540) (lf 319495) (lf 319495)) (node (lf 33538124849165) (lf 125352379449374) (lf 33538124849165) (lf 33538124849165)) (node (lf 14027448525) (lf 639588117061419020) (lf 14027448525) (lf 14027448525)) (lf 1728691)) (node (node (lf 927820697673220230) (lf 1035945570965700694) (lf 927820697673220230) (lf 927820697673220230)) (node (lf 9002857885867424645268) (lf 9298185929530488422446) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 66526963769431) (lf 999895883829346318) (lf 66526963769431) (lf 66526963769431)) (lf 3383707)) (node (node (lf 5972893719) (lf 837765192095219740) (lf 5972893719) (lf 5972893719)) (node (lf 12416589985) (lf 1135019264605880396) (lf 12416589985) (lf 12416589985)) (node (lf 130307766132933) (lf 846761396502233114) (lf 130307766132933) (lf 130307766132933)) (lf 3260741)) (node (node (lf 2617548835) (lf 102258474057758) (lf 2617548835) (lf 2617548835)) (node (lf 630859) (lf 124809469149206) (lf 630859) (lf 630859)) (node (lf 8389501005) (lf 118759872987196) (lf 8389501005) (lf 8389501005)) (lf 3441021))) (node (node (node (lf 79791760605869320014184452) (lf 95666572296238) (lf 79791760605869320014184452) (lf 79791760605869320014184452)) (node (lf 97318524510351) (lf 1135006070465789996) (lf 97318524510351) (lf 97318524510351)) (node (lf 1728707) (lf 7674566187574735667212) (lf 1728707) (lf 1728707)) (lf 8523817079)) (node (node (lf 10805715087) (lf 125353252028516) (lf 10805715087) (lf 10805715087)) (node (lf 11511308765289616048152) (lf 9298167918430513791028) (lf 11511308765289616048152) (lf 11511308765289616048152)) (node (lf 23220338762) (lf 5903633724897170210836) (lf 23220338762) (lf 23220338762)) (lf 3178773)) (node (node (lf 14564139161) (lf 98964099989532) (lf 14564139161) (lf 14564139161)) (node (lf 11953832472922519257092) (lf 1144037459111116896) (lf 11953832472922519257092) (lf 11953832472922519257092)) (node (lf 135805324288167) (lf 972865486348337184) (lf 135805324288167) (lf 135805324288167)) (lf 3424599)) (node (node (lf 1368103) (lf 1035923578652311582) (lf 1368103) (lf 1368103)) (node (lf 12249124497688531337228) (lf 1022425977802244128) (lf 12249124497688531337228) (lf 12249124497688531337228)) (node (lf 1958119) (lf 14765654096) (lf 1958119) (lf 1958119)) (lf 98959536390149)))) (node (node (node (node (lf 286739) (lf 102263641554974) (lf 286739) (lf 286739)) (node (lf 7046897705) (lf 1144016568389681182) (lf 7046897705) (lf 7046897705)) (node (lf 43435743043599) (lf 15235219512) (lf 43435743043599) (lf 43435743043599)) (lf 130857723101360)) (node (node (lf 1812062219) (lf 1144013270459334708) (lf 1812062219) (lf 1812062219)) (node (lf 1466419) (lf 1144037459110920236) (lf 1466419) (lf 1466419)) (node (lf 1098999269854691476) (lf 118756651761676) (lf 1098999269854691476) (lf 1098999269854691476)) (lf 208915598835820)) (node (node (lf 10403111059) (lf 1144052852273938439) (lf 10403111059) (lf 10403111059)) (node (lf 1126003273486385306) (lf 963872582892437562) (lf 1126003273486385306) (lf 1126003273486385306)) (node (lf 193520556769312) (lf 122060555845652) (lf 193520556769312) (lf 193520556769312)) (lf 3211559)) (node (node (lf 33537319477269) (lf 963883575726948380) (lf 33537319477269) (lf 33537319477269)) (node (lf 7896134315035445444742) (lf 1022435872064864268) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 893003) (lf 96768163708966) (lf 893003) (lf 893003)) (lf 3457381))) (node (node (node (lf 7158066364012550996100) (lf 95666571690028) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 11745452195) (lf 1008923970718318622) (lf 11745452195) (lf 11745452195)) (node (lf 8781587041621250719886) (lf 15235416144) (lf 8781587041621250719886) (lf 8781587041621250719886)) (lf 2007267)) (node (node (lf 112709673787531) (lf 1144026464464650316) (lf 112709673787531) (lf 112709673787531)) (node (lf 93091568025198314593337380) (lf 8264979110216524578862) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 135804653068487) (lf 999883789201260558) (lf 135804653068487) (lf 135804653068487)) (lf 1148555360443678942)) (node (node (lf 10256524826167014998022) (lf 98959536521244) (lf 10256524826167014998022) (lf 10256524826167014998022)) (node (lf 16980091067) (lf 9298086866831360507980) (lf 16980091067) (lf 16980091067)) (node (lf 1013430876934635680) (lf 122060555862038) (lf 1013430876934635680) (lf 1013430876934635680)) (lf 3359035)) (node (node (lf 1318945) (lf 1144037459110920220) (lf 1318945) (lf 1318945)) (node (lf 13490512069) (lf 15234875406) (lf 13490512069) (lf 13490512069)) (node (lf 1958091) (lf 14899609648) (lf 1958091) (lf 1958091)) (lf 3424627))) (node (node (node (lf 1368199) (lf 810743599364210734) (lf 1368199) (lf 1368199)) (node (lf 90673421238057828838834188) (lf 1135033558256893982) (lf 90673421238057828838834188) (lf 90673421238057828838834188)) (node (lf 15101206735) (lf 6051198665889813790732) (lf 15101206735) (lf 15101206735)) (lf 8121131109)) (node (node (lf 1187857) (lf 1135024762768031830) (lf 1187857) (lf 1187857)) (node (lf 16577405079) (lf 9372080992216517935150) (lf 16577405079) (lf 16577405079)) (node (lf 12691792317210438467608) (lf 103363622961166) (lf 12691792317210438467608) (lf 12691792317210438467608)) (lf 3260681)) (node (node (lf 3825475609) (lf 1026916379263352860) (lf 3825475609) (lf 3825475609)) (node (lf 12349472928) (lf 1008919574282502222) (lf 12349472928) (lf 12349472928)) (node (lf 130307497435301) (lf 10335272986) (lf 130307497435301) (lf 130307497435301)) (lf 3260743)) (node (node (lf 12013854883) (lf 123151745122334) (lf 12013854883) (lf 12013854883)) (node (lf 13758980291) (lf 1022405086678351898) (lf 13758980291) (lf 13758980291)) (node (lf 2072813) (lf 13959299134) (lf 2072813) (lf 2072813)) (lf 3359103))) (node (node (node (lf 1646727) (lf 1135002772669693998) (lf 1646727) (lf 1646727)) (node (lf 96218744414351) (lf 1026922976333217836) (lf 96218744414351) (lf 96218744414351)) (node (lf 14832836819) (lf 738667308863750156) (lf 14832836819) (lf 14832836819)) (lf 8523800663)) (node (node (lf 11879456909) (lf 1144039658604183652) (lf 11879456909) (lf 11879456909)) (node (lf 1515689) (lf 1035926878395613236) (lf 1515689) (lf 1515689)) (node (lf 190221015138330) (lf 84672327663636) (lf 190221015138330) (lf 190221015138330)) (lf 3326229)) (node (node (lf 2080612379) (lf 927843783054671900) (lf 2080612379) (lf 2080612379)) (node (lf 125907840344261) (lf 9372081021903331885156) (lf 125907840344261) (lf 125907840344261)) (node (lf 9076870068535266394278) (lf 122060555943968) (lf 9076870068535266394278) (lf 9076870068535266394278)) (lf 3227993)) (node (node (lf 15503532199) (lf 837768490630152222) (lf 15503532199) (lf 15503532199)) (node (lf 121509793849485) (lf 138003608764448) (lf 121509793849485) (lf 121509793849485)) (node (lf 17114718439) (lf 14899937368) (lf 17114718439) (lf 17114718439)) (lf 102263507337244)))) (node (node (node (node (lf 1204357) (lf 125353251864606) (lf 1204357) (lf 1204357)) (node (lf 15637749927) (lf 1026932871938015262) (lf 15637749927) (lf 15637749927)) (node (lf 122609573945547) (lf 1022431477239513148) (lf 122609573945547) (lf 122609573945547)) (lf 958563)) (node (node (lf 13624254603) (lf 927843786880041018) (lf 13624254603) (lf 13624254603)) (node (lf 12148170915) (lf 126451891093548) (lf 12148170915) (lf 12148170915)) (node (lf 1761367) (lf 5903624714399380570126) (lf 1761367) (lf 1761367)) (lf 1711436585663037500)) (node (node (lf 14161240211) (lf 98959536406556) (lf 14161240211) (lf 14161240211)) (node (lf 33539064504365) (lf 9298167921729048674362) (lf 33539064504365) (lf 33539064504365)) (node (lf 123710025212065) (lf 693636810148102166) (lf 123710025212065) (lf 123710025212065)) (lf 3440941)) (node (node (lf 10478020865789331144716) (lf 1135020364117164060) (lf 10478020865789331144716) (lf 10478020865789331144716)) (node (lf 8486466157489704943750) (lf 15234859020) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 909355) (lf 120957419634726) (lf 909355) (lf 909355)) (lf 3457383))) (node (node (node (lf 303109) (lf 102263641554988) (lf 303109) (lf 303109)) (node (lf 12550758539) (lf 1135024762163740702) (lf 12550758539) (lf 12550758539)) (node (lf 1712209) (lf 1859804) (lf 1712209) (lf 1712209)) (lf 2023651)) (node (node (lf 112159850864772) (lf 1035941172919189582) (lf 112159850864772) (lf 112159850864772)) (node (lf 101716973625493) (lf 7896125293534955274286) (lf 101716973625493) (lf 101716973625493)) (node (lf 9076798002144061571270) (lf 990879888481452046) (lf 9076798002144061571270) (lf 9076798002144061571270)) (lf 1148555360443678942)) (node (node (lf 10268893331) (lf 117653515894812) (lf 10268893331) (lf 10268893331)) (node (lf 34638576082975) (lf 9298122895628379537484) (lf 34638576082975) (lf 34638576082975)) (node (lf 1892579) (lf 7231844337501482516506) (lf 1892579) (lf 1892579)) (lf 3522875)) (node (node (lf 10625473221738958618640) (lf 126451891093532) (lf 10625473221738958618640) (lf 10625473221738958618640)) (node (lf 14027399365) (lf 1022420479438716948) (lf 14027399365) (lf 14027399365)) (node (lf 2056395) (lf 990910677626060856) (lf 2056395) (lf 2056395)) (lf 3424633))) (node (node (node (lf 335879) (lf 927837189676056622) (lf 335879) (lf 335879)) (node (lf 26941189316623) (lf 1144052852273938462) (lf 26941189316623) (lf 26941189316623)) (node (lf 14027432081) (lf 5903633720499123699724) (lf 14027432081) (lf 14027432081)) (lf 7852564533)) (node (node (lf 5435957263) (lf 1026943869269082208) (lf 5435957263) (lf 5435957263)) (node (lf 135252279705766) (lf 9371783757939645825076) (lf 135252279705766) (lf 135252279705766)) (node (lf 14564384969) (lf 107761669537806) (lf 14564384969) (lf 14564384969)) (lf 3244301)) (node (node (lf 10805780631) (lf 1144009971319816220) (lf 10805780631) (lf 10805780631)) (node (lf 13356277955) (lf 1035945570093285462) (lf 13356277955) (lf 13356277955)) (node (lf 9003074083391570215076) (lf 90170691190816) (lf 9003074083391570215076) (lf 9003074083391570215076)) (lf 3457359)) (node (node (lf 55528894341157) (lf 138546786959390) (lf 55528894341157) (lf 55528894341157)) (node (lf 927853687049044106) (lf 138003608715290) (lf 927853687049044106) (lf 927853687049044106)) (node (lf 16980484301) (lf 7969930296323065118788) (lf 16980484301) (lf 16980484301)) (lf 3473791))) (node (node (node (lf 1646725) (lf 918833288956182580) (lf 1646725) (lf 1646725)) (node (lf 1071953480082833550) (lf 1144016568389681196) (lf 1071953480082833550) (lf 1071953480082833550)) (node (lf 14832836805) (lf 7674638245168773726220) (lf 14832836805) (lf 14832836805)) (lf 2089207)) (node (node (lf 14027202705) (lf 1135033558861054054) (lf 14027202705) (lf 14027202705)) (node (lf 1531963) (lf 1144013269855305780) (lf 1531963) (lf 1531963)) (node (lf 138553499295948) (lf 990879888884105236) (lf 138553499295948) (lf 138553499295948)) (lf 3277079)) (node (node (lf 102264984453258) (lf 1035930175722176540) (lf 102264984453258) (lf 102264984453258)) (node (lf 1630279) (lf 1022395190134030348) (lf 1630279) (lf 1630279)) (node (lf 57731273498665) (lf 990888686051000356) (lf 57731273498665) (lf 57731273498665)) (lf 3359067)) (node (node (lf 15503581351) (lf 1035926877187244062) (lf 15503581351) (lf 15503581351)) (node (lf 130306155323533) (lf 1022420480512458788) (lf 130306155323533) (lf 130306155323533)) (lf 17114718383) (lf 125353251864604)))) (node (node (node (node (lf 1204359) (lf 8926461982) (lf 1204359) (lf 1204359)) (node (lf 12416589993) (lf 1144026463994478622) (lf 12416589993) (lf 12416589993)) (node (lf 122609573945487) (lf 16845865020) (lf 122609573945487) (lf 122609573945487)) (lf 974931)) (node (node (lf 11476885643) (lf 1144016568860000314) (lf 11476885643) (lf 11476885643)) (node (lf 1466515) (lf 139646433427500) (lf 1466515) (lf 1466515)) (node (lf 12618104419007622332438) (lf 5903633721598635327502) (lf 12618104419007622332438) (lf 12618104419007622332438)) (lf 1139548160517701820)) (node (node (lf 10182728842672787832836) (lf 117653515780124) (lf 10182728842672787832836) (lf 10182728842672787832836)) (node (lf 68723570860077) (lf 1035930176930496570) (lf 68723570860077) (lf 68723570860077)) (node (lf 123709890961617) (lf 990879889018322966) (lf 123709890961617) (lf 123709890961617)) (lf 3178801)) (node (node (lf 34636831121435) (lf 1035945568885194780) (lf 34636831121435) (lf 34636831121435)) (node (lf 5973286983) (lf 1130488178395004942) (lf 5973286983) (lf 5973286983)) (node (lf 13355938164704931299370) (lf 103365904662576) (lf 13355938164704931299370) (lf 13355938164704931299370)) (lf 3391851))) (node (node (node (lf 1351813) (lf 125353251864620) (lf 1351813) (lf 1351813)) (node (lf 26941055082509) (lf 123153356161054) (lf 26941055082509) (lf 26941055082509)) (node (lf 12396576851988690042896) (lf 2056414) (lf 12396576851988690042896) (lf 12396576851988690042896)) (lf 2056403)) (node (node (lf 81604190059559036492267526) (lf 1144027564110495822) (lf 81604190059559036492267526) (lf 81604190059559036492267526)) (node (lf 9002857885867424759972) (lf 9298086850338686091310) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 9076798002144061472918) (lf 990883187016384526) (lf 9076798002144061472918) (lf 9076798002144061472918)) (lf 3416479)) (node (node (lf 1253401) (lf 8053424156) (lf 1253401) (lf 1253401)) (node (lf 1432179320012783646) (lf 9298185946023162839116) (lf 1432179320012783646) (lf 1432179320012783646)) (node (lf 57731139018789) (lf 999887088541499418) (lf 57731139018789) (lf 57731139018789)) (lf 3547567)) (node (node (lf 15100813465) (lf 139646433427484) (lf 15100813465) (lf 15100813465)) (node (lf 15638077641) (lf 1022401787874983958) (lf 15638077641) (lf 15638077641)) (node (lf 1941613) (lf 12616974396) (lf 1941613) (lf 1941613)) (lf 3219847))) (node (node (node (lf 335889) (lf 1026916381478387758) (lf 335889) (lf 335889)) (node (lf 91277957943850287122169894) (lf 837768490630152236) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (node (lf 1728595) (lf 84671790792716) (lf 1728595) (lf 1728595)) (lf 2007269)) (node (node (lf 3288604689) (lf 1135030260326170720) (lf 3288604689) (lf 3288604689)) (node (lf 1515577) (lf 927840487338524724) (lf 1515577) (lf 1515577)) (node (lf 15101272265) (lf 118756785979406) (lf 15101272265) (lf 15101272265)) (lf 3211535)) (node (node (lf 12416393365) (lf 963869282075574300) (lf 12416393365) (lf 12416393365)) (node (lf 8338874188302428700867) (lf 1026943868396666976) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 108203214782563847118798886) (lf 990895282852429856) (lf 108203214782563847118798886) (lf 108203214782563847118798886)) (lf 3260753)) (node (node (lf 1026913085091496068) (lf 927837185984806942) (lf 1026913085091496068) (lf 1026913085091496068)) (node (lf 12249124497688531386436) (lf 1022413883174158368) (lf 12249124497688531386436) (lf 12249124497688531386436)) (node (lf 7449927727) (lf 122060556255302) (lf 7449927727) (lf 7449927727)) (lf 9059942428))) (node (node (node (lf 1384601) (lf 1026919677798285319) (lf 1384601) (lf 1384601)) (node (lf 11215841098488869093392) (lf 1135019264605519916) (lf 11215841098488869093392) (lf 11215841098488869093392)) (node (lf 14564237461) (lf 882782497342472204) (lf 14564237461) (lf 14564237461)) (lf 66527500640313)) (node (node (lf 1812111379) (lf 138546787581957) (lf 1812111379) (lf 1812111379)) (node (lf 11584834534455803985946) (lf 8486421110491804434490) (lf 11584834534455803985946) (lf 11584834534455803985946)) (node (lf 140202699579599) (lf 7969822183543728963604) (lf 140202699579599) (lf 140202699579599)) (lf 3244315)) (node (node (lf 102264984453258) (lf 927853678659469340) (lf 102264984453258) (lf 102264984453258)) (node (lf 98531217821732469624815622) (lf 1022405085738827788) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 13282196222757233557544) (lf 846766894060372004) (lf 13282196222757233557544) (lf 13282196222757233557544)) (lf 3490139)) (node (node (lf 3288670247) (lf 918836583665713182) (lf 3288670247) (lf 3288670247)) (node (lf 130306960629901) (lf 15235055652) (lf 130306960629901) (lf 130306960629901)) (lf 16040730801) (lf 9060679708))))) (node (node (node (node (node (lf 155659) (lf 95666571690014) (lf 155659) (lf 155659)) (node (lf 7046766629) (lf 1035930175722176542) (lf 7046766629) (lf 7046766629)) (node (lf 8707854109071898083468) (lf 124809335144496) (lf 8707854109071898083468) (lf 8707854109071898083468)) (lf 130857723298000)) (node (node (lf 1006739467) (lf 1135006071070359604) (lf 1006739467) (lf 1006739467)) (node (lf 1450159) (lf 117655797940268) (lf 1450159) (lf 1450159)) (node (lf 16443285653) (lf 9395748876) (lf 16443285653) (lf 16443285653)) (lf 2089211)) (node (node (lf 10403094675) (lf 139647037456504) (lf 10403094675) (lf 10403094675)) (node (lf 102816351084699) (lf 927843785873408058) (lf 102816351084699) (lf 102816351084699)) (node (lf 1843297) (lf 936830091722735636) (lf 1843297) (lf 1843297)) (lf 3211553)) (node (node (lf 33537051025429) (lf 112158239719452) (lf 33537051025429) (lf 33537051025429)) (node (lf 127007486173379) (lf 124803965501452) (lf 127007486173379) (lf 127007486173379)) (node (lf 15638241449) (lf 14899511332) (lf 15638241449) (lf 15638241449)) (lf 3490145))) (node (node (node (lf 1335443) (lf 139646432690183) (lf 1335443) (lf 1335443)) (node (lf 3020251171) (lf 113257751363614) (lf 3020251171) (lf 3020251171)) (node (lf 131406606491791) (lf 1044959921408114758) (lf 131406606491791) (lf 131406606491791)) (lf 13651122103079349665842)) (node (node (lf 80999653353768227677749252) (lf 1035940073407561804) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 33538930286613) (lf 7527109347266800336942) (lf 33538930286613) (lf 33538930286613)) (node (lf 122609976631495) (lf 82472901722126) (lf 122609976631495) (lf 122609976631495)) (lf 210015244697662)) (node (node (lf 12147957909) (lf 138546786844700) (lf 12147957909) (lf 12147957909)) (node (lf 68723570745373) (lf 9372080998813587701818) (lf 68723570745373) (lf 68723570745373)) (node (lf 1013431976714764448) (lf 103364159832086) (lf 1013431976714764448) (lf 1013431976714764448)) (lf 3277113)) (node (node (lf 34636696870935) (lf 1035951066443415580) (lf 34636696870935) (lf 34636696870935)) (node (lf 5973352521) (lf 1022425976594284558) (lf 5973352521) (lf 5973352521)) (node (lf 1941675) (lf 114361021104176) (lf 1941675) (lf 1941675)) (lf 3285391))) (node (node (node (lf 581639) (lf 138547525812268) (lf 581639) (lf 581639)) (node (lf 90671650296583557193433100) (lf 1135032458745249822) (lf 90671650296583557193433100) (lf 90671650296583557193433100)) (node (lf 114912858316945) (lf 7674485122781442850828) (lf 114912858316945) (lf 114912858316945)) (lf 9224480056518695862450)) (node (node (lf 7600842263877932630150) (lf 1035945571099918422) (lf 7600842263877932630150) (lf 7600842263877932630150)) (node (lf 12416606359) (lf 1035923579860729902) (lf 12416606359) (lf 12416606359)) (node (lf 66526426882073) (lf 96766553096206) (lf 66526426882073) (lf 66526426882073)) (lf 3178761)) (node (node (lf 2214797333) (lf 927837185984806940) (lf 2214797333) (lf 2214797333)) (node (lf 12617973936) (lf 1144026463994839116) (lf 12617973936) (lf 12617973936)) (node (lf 130307766132901) (lf 990895282449776666) (lf 130307766132901) (lf 130307766132901)) (lf 3342661)) (node (node (lf 11208532131) (lf 112155286667294) (lf 11208532131) (lf 11208532131)) (node (lf 647243) (lf 1044959918186889238) (lf 647243) (lf 647243)) (node (lf 8389500973) (lf 14765490236) (lf 8389500973) (lf 8389500973)) (lf 3473789))) (node (node (node (lf 1187975) (lf 1135002771930857477) (lf 1187975) (lf 1187975)) (node (lf 97318524477583) (lf 1144013269854748716) (lf 97318524477583) (lf 97318524477583)) (node (lf 1728659) (lf 990879888347234316) (lf 1728659) (lf 1728659)) (lf 8121147495)) (node (node (lf 11879456911) (lf 125352379449351) (lf 11879456911) (lf 11879456911)) (node (lf 1515701) (lf 9371954894725486215220) (lf 1515701) (lf 1515701)) (node (lf 23220338714) (lf 7969669061156398088212) (lf 23220338714) (lf 23220338714)) (lf 3195157)) (node (node (lf 7969822190145161576596) (lf 1135006070465789980) (lf 7969822190145161576596) (lf 7969822190145161576596)) (node (lf 11953940559313576148996) (lf 9298194966416557129828) (lf 11953940559313576148996) (lf 11953940559313576148996)) (node (lf 128108608413863) (lf 120957016981536) (lf 128108608413863) (lf 128108608413863)) (lf 3490135)) (node (node (lf 10846892702916925472774) (lf 95665565057054) (lf 10846892702916925472774) (lf 10846892702916925472774)) (node (lf 121510062301387) (lf 1022431475360464928) (lf 121510062301387) (lf 121510062301387)) (node (lf 2089199) (lf 14899871824) (lf 2089199) (lf 2089199)) (lf 98964972404764)))) (node (node (node (node (lf 548883) (lf 113258757996574) (lf 548883) (lf 548883)) (node (lf 11342766245) (lf 927853678659469342) (lf 11342766245) (lf 11342766245)) (node (lf 12322920481182758551622) (lf 16845832248) (lf 12322920481182758551622) (lf 12322920481182758551622)) (lf 130857454665904)) (node (node (lf 9597722763) (lf 918836587491065914) (lf 9597722763) (lf 9597722763)) (node (lf 3959857203) (lf 1035953265466703916) (lf 3959857203) (lf 3959857203)) (node (lf 1098997070428668052) (lf 122060555780108) (lf 1098997070428668052) (lf 1098997070428668052)) (lf 1711436585663037500)) (node (node (lf 12013723795) (lf 1144052852877934716) (lf 12013723795) (lf 12013723795)) (node (lf 9224218816401005428890) (lf 9298122885732774887482) (lf 9224218816401005428890) (lf 9224218816401005428890)) (node (lf 193520556703776) (lf 14765162516) (lf 193520556703776) (lf 193520556703776)) (lf 3227943)) (node (node (lf 33537319477261) (lf 1026933971449659420) (lf 33537319477261) (lf 33537319477261)) (node (lf 8486430125394151096454) (lf 124809334849548) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 892971) (lf 101166210285606) (lf 892971) (lf 892971)) (lf 3506533))) (node (node (node (lf 1089541) (lf 98964972404780) (lf 1089541) (lf 1089541)) (node (lf 12550791339) (lf 1026938369496236062) (lf 12550791339) (lf 12550791339)) (node (lf 8781650092566125297806) (lf 124809469689944) (lf 8781650092566125297806) (lf 8781650092566125297806)) (lf 2007251)) (node (node (lf 79174300680324) (lf 963883578881130574) (lf 79174300680324) (lf 79174300680324)) (node (lf 101716973740181) (lf 837765196256067630) (lf 101716973740181) (lf 101716973740181)) (node (lf 122609976533143) (lf 84671925010446) (lf 122609976533143) (lf 122609976533143)) (lf 140204511772910)) (node (node (lf 84023517438318590189256710) (lf 102258474057756) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (node (lf 139100906021045) (lf 9371873843126332932172) (lf 139100906021045) (lf 139100906021045)) (node (lf 827491) (lf 14765178902) (lf 827491) (lf 827491)) (lf 3391803)) (node (node (lf 18144022470681) (lf 125352379449372) (lf 18144022470681) (lf 18144022470681)) (node (lf 14027399367) (lf 16845488142) (lf 14027399367) (lf 14027399367)) (node (lf 1958059) (lf 127555160834096) (lf 1958059) (lf 1958059)) (lf 3252619))) (node (node (node (lf 1630343) (lf 837765197128482862) (lf 1630343) (lf 1630343)) (node (lf 90673421238059478307602444) (lf 1144040757645852702) (lf 90673421238059478307602444) (lf 90673421238059478307602444)) (node (lf 14027448465) (lf 990873291277369356) (lf 14027448465) (lf 14027448465)) (lf 8121131061)) (node (node (lf 1140973581) (lf 1135024762902249558) (lf 1140973581) (lf 1140973581)) (node (lf 12013854871) (lf 8264979113515059462196) (lf 12013854871) (lf 12013854871)) (node (lf 12691900403601495359512) (lf 120955809021966) (lf 12691900403601495359512) (lf 12691900403601495359512)) (lf 3293449)) (node (node (lf 5972959257) (lf 1035923578652311580) (lf 5972959257) (lf 5972959257)) (node (lf 103366442483872) (lf 1135020364117508174) (lf 103366442483872) (lf 103366442483872)) (node (lf 9003074085041039229124) (lf 122060555894810) (lf 9003074085041039229124) (lf 9003074085041039229124)) (lf 3342663)) (node (node (lf 12013887651) (lf 125351036813342) (lf 12013887651) (lf 12013887651)) (node (lf 13758980235) (lf 1130491477735243802) (lf 13758980235) (lf 13758980235)) (node (lf 1941709) (lf 14496235582) (lf 1941709) (lf 1941709)) (lf 3383707))) (node (node (node (lf 1187973) (lf 1144009971790233646) (lf 1187973) (lf 1187973)) (node (lf 792729753094504590) (lf 1035930175722176556) (lf 792729753094504590) (lf 792729753094504590)) (node (lf 14564352197) (lf 7231862344203410636812) (lf 14564352197) (lf 14564352197)) (lf 7986798679)) (node (node (lf 14026940557) (lf 1144039658738401380) (lf 14026940557) (lf 14026940557)) (node (lf 1515673) (lf 9298194940028278063156) (lf 1515673) (lf 1515673)) (node (lf 15101305037) (lf 6789122476433113088020) (lf 15101305037) (lf 15101305037)) (lf 3162391)) (node (node (lf 3959660571) (lf 963872580610506780) (lf 3959660571) (lf 3959660571)) (node (lf 15369576645) (lf 1135033558257041510) (lf 15369576645) (lf 15369576645)) (node (lf 9076870067985174806694) (lf 14765260832) (lf 9076870067985174806694) (lf 9076870067985174806694)) (lf 3277145)) (node (node (lf 11745419427) (lf 927840484519739422) (lf 11745419427) (lf 11745419427)) (node (lf 121510062301381) (lf 1044959918857977888) (lf 121510062301381) (lf 121510062301381)) (node (lf 16040911055) (lf 1818844) (lf 16040911055) (lf 16040911055)) (lf 113258623778844)))) (node (node (node (node (lf 1335429) (lf 126452763508766) (lf 1335429) (lf 1335429)) (node (lf 11879653541) (lf 1035940071326973982) (lf 11879653541) (lf 11879653541)) (node (lf 114912858300559) (lf 1022435875286089788) (lf 114912858300559) (lf 114912858300559)) (lf 958547)) (node (node (lf 10403045515) (lf 1026922978548154426) (lf 10403045515) (lf 10403045515)) (node (lf 12148170899) (lf 1135033558256893996) (lf 12148170899) (lf 12148170899)) (node (lf 48934106488855) (lf 999880490666328078) (lf 48934106488855) (lf 48934106488855)) (lf 1139548161054703836)) (node (node (lf 7748434236364146507923) (lf 102258473943068) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 33539064504349) (lf 9371954898024021098554) (lf 33539064504349) (lf 33539064504349)) (node (lf 123710025179345) (lf 84672461881366) (lf 123710025179345) (lf 123710025179345)) (lf 3457325)) (node (node (lf 10478020867438799912972) (lf 1144027563506122780) (lf 10478020867438799912972) (lf 10478020867438799912972)) (node (lf 1646665) (lf 1022399588314824718) (lf 1646665) (lf 1646665)) (node (lf 811083) (lf 14899527718) (lf 811083) (lf 811083)) (lf 3309929))) (node (node (node (lf 565253) (lf 112159112134700) (lf 565253) (lf 565253)) (node (lf 837765199679471754) (lf 1144031961552699422) (lf 837765199679471754) (lf 837765199679471754)) (node (lf 53331750412365) (lf 2056412) (lf 53331750412365) (lf 53331750412365)) (lf 2023635)) (node (node (lf 1171471) (lf 113258624122958) (lf 1171471) (lf 1171471)) (node (lf 103915996881045) (lf 918829989548884014) (lf 103915996881045) (lf 103915996881045)) (node (lf 8191327264458147414166) (lf 999887087736193038) (lf 8191327264458147414166) (lf 8191327264458147414166)) (lf 3195139)) (node (node (lf 14429659287) (lf 123151745122332) (lf 14429659287) (lf 14429659287)) (node (lf 69823216705583) (lf 9371909871923351961676) (lf 69823216705583) (lf 69823216705583)) (node (lf 1859779) (lf 7305631313796454940698) (lf 1859779) (lf 1859779)) (lf 3195197)) (node (node (lf 87046200935750735069642768) (lf 1135033558256893980) (lf 87046200935750735069642768) (lf 87046200935750735069642768)) (node (lf 14564270277) (lf 124809334915092) (lf 14564270277) (lf 14564270277)) (node (lf 2056363) (lf 14765457464) (lf 2056363) (lf 2056363)) (lf 3449251))) (node (node (node (lf 598023) (lf 927837189810274350) (lf 598023) (lf 598023)) (node (lf 34637904994319) (lf 1026916379263352876) (lf 34637904994319) (lf 34637904994319)) (node (lf 15101206729) (lf 6936669403027247153164) (lf 15101206729) (lf 15101206729)) (lf 16980549861)) (node (node (lf 2214731789) (lf 1035951068523839584) (lf 2214731789) (lf 2214731789)) (node (lf 135252279705750) (lf 7896125296833490157620) (lf 135252279705750) (lf 135252279705750)) (node (lf 14564384921) (lf 999907978457432078) (lf 14564384921) (lf 14564384921)) (lf 3260685)) (node (node (lf 12416393367) (lf 837768490630152220) (lf 12416393367) (lf 12416393367)) (node (lf 13624713411) (lf 1135024762164019286) (lf 13624713411) (lf 13624713411)) (node (lf 1892455) (lf 7674638256163890004000) (lf 1892455) (lf 1892455)) (lf 3490127)) (node (node (lf 125906229436579) (lf 139646432804894) (lf 125906229436579) (lf 125906229436579)) (node (lf 1679437) (lf 16845586458) (lf 1679437) (lf 1679437)) (node (lf 1957999) (lf 8560226106682844512324) (lf 1957999) (lf 1957999)) (lf 3506559))) (node (node (node (lf 1253521) (lf 927840488210939956) (lf 1253521) (lf 1253521)) (node (lf 1071952929991475342) (lf 963882476215304236) (lf 1071952929991475342) (lf 1071952929991475342)) (node (lf 16443482329) (lf 96766418878476) (lf 16443482329) (lf 16443482329)) (lf 16577781975)) (node (node (lf 7674638256168252850316) (lf 1135033558995271782) (lf 7674638256168252850316) (lf 7674638256168252850316)) (node (lf 34638710399003) (lf 9372080995515052818484) (lf 34638710399003) (lf 34638710399003)) (node (lf 123710025162959) (lf 87970862596116) (lf 123710025162959) (lf 123710025162959)) (lf 3293463)) (node (node (lf 10403070090) (lf 102262634922012) (lf 10403070090) (lf 10403070090)) (node (lf 56630687948871) (lf 1022398488668962828) (lf 56630687948871) (lf 56630687948871)) (node (lf 66527500754985) (lf 96768029491236) (lf 66527500754985) (lf 66527500754985)) (lf 3391835)) (node (node (lf 8486285992611741450374) (lf 98964099989534) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 130306960629957) (lf 1022424878559035428) (lf 130306960629957) (lf 130306960629957)) (lf 16040714415) (lf 125353386082332)))) (node (node (node (node (lf 1335431) (lf 9060679710) (lf 1335431) (lf 1335431)) (node (lf 15637815465) (lf 963883575726948382) (lf 15637815465) (lf 15637815465)) (node (lf 122609439695047) (lf 16846143550) (lf 122609439695047) (lf 122609439695047)) (lf 974899)) (node (node (lf 13624369291) (lf 927853682350473292) (lf 13624369291) (lf 13624369291)) (node (lf 12550824099) (lf 1144052852273938476) (lf 12550824099) (lf 12550824099)) (node (lf 122610110881991) (lf 6936651389728249266190) (lf 122610110881991) (lf 122610110881991)) (lf 9335178535360133824700)) (node (node (lf 10182836929063844724740) (lf 123151745007644) (lf 10182836929063844724740) (lf 10182836929063844724740)) (node (lf 68723570860061) (lf 9298194943326812946490) (lf 68723570860061) (lf 68723570860061)) (node (lf 123709890961569) (lf 999887088273063958) (lf 123709890961569) (lf 123709890961569)) (lf 3244337)) (node (node (lf 18144022421519) (lf 117655797940252) (lf 18144022421519) (lf 18144022421519)) (node (lf 7047028807) (lf 1022405085873045518) (lf 7047028807) (lf 7047028807)) (node (lf 1958125) (lf 120958090723376) (lf 1958125) (lf 1958125)) (lf 3441003))) (node (node (node (lf 1613957) (lf 126452763508780) (lf 1613957) (lf 1613957)) (node (lf 59926672416805) (lf 1135030259721961502) (lf 59926672416805) (lf 59926672416805)) (node (lf 12396644407632502259728) (lf 15571116136) (lf 12396644407632502259728) (lf 12396644407632502259728)) (lf 2056371)) (node (node (lf 81605370651179753903570950) (lf 1008923973201428566) (lf 81605370651179753903570950) (lf 81605370651179753903570950)) (node (lf 9002857885867424759956) (lf 963865985822670894) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 9076798001593970114710) (lf 999890386271125518) (lf 9076798001593970114710) (lf 9076798001593970114710)) (lf 3449251)) (node (node (lf 1677910037) (lf 138546786959388) (lf 1677910037) (lf 1677910037)) (node (lf 12685090993) (lf 9371972922318135263308) (lf 12685090993) (lf 12685090993)) (node (lf 107598678076773038304280644) (lf 87971265249306) (lf 107598678076773038304280644) (lf 107598678076773038304280644)) (lf 3178821)) (node (node (lf 15100813457) (lf 1144052852273938460) (lf 15100813457) (lf 15100813457)) (node (lf 15638143177) (lf 1130488178931875862) (lf 15638143177) (lf 15638143177)) (node (lf 8389501029) (lf 107764756545596) (lf 8389501029) (lf 8389501029)) (lf 3375485))) (node (node (node (lf 598033) (lf 1035923580733145134) (lf 598033) (lf 598033)) (node (lf 91277957943850287122169870) (lf 927840484519739436) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 712787) (lf 6051252709085342334988) (lf 712787) (lf 712787)) (lf 16443547829)) (node (node (lf 5436088337) (lf 1144037459580928096) (lf 5436088337) (lf 5436088337)) (node (lf 66524279119913) (lf 9298086853637220974644) (lf 66524279119913) (lf 66524279119913)) (node (lf 15101272217) (lf 14765113358) (lf 15101272217) (lf 15101272217)) (lf 3244303)) (node (node (lf 14563877013) (lf 1008905279020367900) (lf 14563877013) (lf 14563877013)) (node (lf 1613893) (lf 9371972933313251541088) (lf 1613893) (lf 1613893)) (node (lf 108203214782563297027211302) (lf 103364830920736) (lf 108203214782563297027211302) (lf 108203214782563297027211302)) (lf 3342673)) (node (node (lf 8412526037914533249156) (lf 963865983540641822) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 12248998395249496195084) (lf 1022418281220735008) (lf 12248998395249496195084) (lf 12248998395249496195084)) (node (lf 8523735119) (lf 14765572166) (lf 8523735119) (lf 8523735119)) (lf 8925839388))) (node (node (node (lf 1646745) (lf 98964099989509) (lf 1646745) (lf 1646745)) (node (lf 1369121227842846736) (lf 1144026463994478636) (lf 1369121227842846736) (lf 1369121227842846736)) (node (lf 16443449493) (lf 936825693676224524) (lf 16443449493) (lf 16443449493)) (lf 13872496543863466164312)) (node (node (lf 3422724115) (lf 138547391594616) (lf 3422724115) (lf 3422724115)) (node (lf 11584825526706189451290) (lf 918836586618650682) (lf 11584825526706189451290) (lf 11584825526706189451290)) (node (lf 123160269340878) (lf 101165002326036) (lf 123160269340878) (lf 123160269340878)) (lf 3375389)) (node (node (lf 18143888236565) (lf 963882476215304220) (lf 18143888236565) (lf 18143888236565)) (node (lf 118211393167559) (lf 1022407284762116108) (lf 118211393167559) (lf 118211393167559)) (node (lf 15638257893) (lf 103365099356196) (lf 15638257893) (lf 15638257893)) (lf 3539291)) (node (node (lf 3825541159) (lf 927843783054671902) (lf 3825541159) (lf 3825541159)) (node (lf 8707854109071898132676) (lf 1022420480646676518) (lf 8707854109071898132676) (lf 8707854109071898132676)) (lf 15906709713) (lf 138547391594524))))))
set_option maxRecDepth 524288 in
private def p26253 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x1df47484ec986e20ffa745c7871d163a42763c46309713b06318864509193a2e3ba86a30d8a184c7454ea78f9e1dd2748c4e909ce164c7534df58eee1f0476342e593ee0b946fa8dd285cb0cb41724e1180f601fc0e0487f871637da3c2c5df0d510b967088af313ee2b8c441887f1ba637d46b88ec106860d043e08dad1b721af43c282e48d67179c3594e1193ee3a4457147878f9a1f4436286bd0f7e1ddc76346c38d861e1a6fac6890e4e2a8c19d8af505323a646fa47278d123842172c2090a1e143407083a702a2019439382e49d8f13a4273858d0c2e1a32760c3131d813b0e7618a629d8b0cb470f4ec38b8e0c9c3498e8d0f7e1874362877509cd38163448e049d1b171c746446588ca119c0164ec194c612f62e38692896f1a246fa43d3897a18dc25b43d187a60f440164ebd8cd61764352455f8a62157a75dc5350bde0e2c33b856e9d73085410785509d5f14d429c81f69d573804351479b837a0bbc1a442438d8a1e6c2ce423f8b3a1efc3e7879a839b07345318243078e177c344823f1d563ae457985cd0b7614d43218aed061e19ac0b48eae9d57090c34485a71d722bcc32c86988efb1b0c3be42438486298a745c7bf0d19090e75c8eaa839b177c2dc8e8b039a090c35187cd0fa21b1435e87bf0eee3aec57983c70d123acc274869102d20c4c1874e8b9d162b641e385b91d7a13a42dc829902d20c4634483109d7f171475b4ebd8d121dd436287bf05320c24189832d14c62bcc2e486929d1716e4344888511020f341508a631d723a2c5794ebb878e1a24754832d061d3ae62e38eb79d661a3475ac7bf0d8a1dd43e68e349d670f1c2ef86130c2e1a8c758ce4909c90f3e3e18776879b0f3c1e6802c9d5f13a43518e499c921dda756c02902ed3aae1968af29d5305a42744e959d2a1f4a753c61d0d453a9629b853900593a8e344829906213a8633686a28ea71ea43a94e9f8ca21a3a74ec16d12c93a6e3e886bd0eee1f3436287bf0d1a185c2724e939ad6342c0c58c869d1b1a4c740c7bf04c31b1413046bf845e09ca130c7cd0d4508fe2f38af504c208fc551840d867627da11fc1eb047d09862cf85a9047e0854107826115e610342df86be8f273a143e6440d8b3e16a411f8215041e098457987930bce2bd420685d70d4a1f3436287bf0d1e298c19389648f271924328855115d11afe7498ae884c3298c11f82610bce2bd4206c66b03da2bb2130ce81047e083c10a8e8d15d2170c29785d703ca07ac0f68aa315da089474d8ad1066e098435587d10fa61af435f879d0f2617a42ce855f081a2b7274dc299065a3a6274ac7b70f2508fe11f85eb15453a2e1968308847f08fc740c5e715e91c6e1bb855e847f08fc2f48adc848719ac74a423f878e3a2c0e681c70bae07942f28aed0a6219ac5318225047e090c38d8ad09c831aac740825c8e37175c2d785ab065a0c4457981690b8e13a4360c59d0ef61ea43d04243862639044b2423f844a175c74c8ad1066e1aac3e887d50d7a1b043ce871b0b3a0974121823f1af93a662d785ab06113906115833702de39043554e4382de390a74bc4e50c2e1a4274ac1f315d93a4e32e85509d1b16a42cf8e8c9d2306cc4b24e8b8bd63a2a747c4f10cb21a5a746c6570aa11d4627283e10eea1f3c3a84e8b910a17940fb4e898d263a1e3ba8e858f9e1efa741c7a90e350986115833704c21aac740c71b0f521f52393c7270d9b1e9c3664e7f853a191c08882d69cfb0d541c74e7b809a158c13481f6858b00f410781c703bd0aee15d8631058939e637387bd0e0d39de06b81b4814f042c084864680b7017402d8089014d39d633d813a9ce70a4416b4e7180760a4414e81289bef19e46fb4e6f8a361832736c03b02ba020a735c1c703b939a633082be86b3107c1ac838c9ccf0e547338393072210641aa83fe9ccf0eb41d783fe872b107c1ca4e65820e04a2731c20905c13986083815d0251397e25684a70c8d397602783b30105396e08a8176815f00e40574e59868a36823a4c7bb0e911a5639687330d8a1b0c3df877d09ce13a430b858d0d29395e2fa86ae9cab0bfc729c62509d5394634285d10cae1a62727c3bd010538b619c8e2d1c9b386c3554e4b8f9e1cb23c1c7cf0f05392635e87d09c8f10dc1e183e09c8b10dc2874e178b92385a721c3370bc208ac3548e419c360bf2707c6591c1d150e29786550b86150a707c2990d120cb470786989c7f0a4c161454f8a66153a71ec6f30f5e1b7a71dc67b0c8d38e60e88279049138de336845f1c6538d62ef83c70d4618742724e338d4638c62c984e49c5f05b47034e2d867205ac18d822905f938ae0b883009c530a643234e279bf61e0a712c29306111a6e342869a9c4714cc1b885549c43194c2e383230d1d387e3448299061138760b58e199c321b143df86910c26186435382fb1c371f44397c7c30e5d386639687cd05f6187c3534e17814a093270ac28f05f1384e34286989c230a6411783089c1f169c184454383aa150a706c4370a15382e3ba87770d8a1af43df87d11c131a342c586a28eb31b6c3dd87589c0f0f142744e0585320c2a701c5e1044a1a94700c59d0fa21f0c3ce4dff8d0e1aca6fec17105f937ee3e787cc8d3f196434f4df98d861f5a6fbc5350be207d42b7439586b20e526fac6750d6937ce115822914b1) (q (ReplayFast.packedGroup 6 0x1e2e3db87b48e8f1edc3c5473b8e761d1a3cbc73b0f311dce39d87728ebf1cec3af474f8e761d3a3c0c7810f2d1ce63c087388e431e0439046b78f7a1ada3a0c7bd0e811cde3de87368df71ef437d46278f56189a2cec7a50b391b463d1859c8d9f1e7c2ce40658da20192364c6cf00c91b1e36480648d771b1c03240118d76004235cc6b900211ade35b80108f870ce40b882fb0c4a0bf42cd861f0b2a1a943bbc7d10f861ddc27545418a5e1502792c0491e493c363438f0c9dd701247754e9d8a6a3a72654c44519513c6e2e78f1a880f173c20346998d0a1a6279ac5f5096d1ab634386ac9ceb012c73a4e7b842239ea799c0ed015d3ae62998eb89cfb013c73e4f318bbe3a82712c6891c490e56027839486b3013c1ac4e6b841e39aa730c03b1cc1399601d8e649e5f024405741f7809a07da1c8c04f07210e3e027838e871b013c1c64393809e0e4a358c6870d611abe34386ae8d6b1a1c35a41dd807a0772059c03901650d7629b835c825300ec09440c78092031a065c049019515be29a856e8277012c09d40c980920322061c0490185031602480c4816300e405840b5807202d22a8c5330aa1154e29985528adb14d42b6456b8a6a15aa0edc03d03b5078e01e81e283bf00f40ef41e1807a07821b9c03f06e50c26344830886171a24185430d8d120c32187c689061d155629985548d3b1a1434e46978d0a1a5a20bc049082d3abe0268eae9e5b0c740b886951bf90906120823b18e53cae1cd8bbe9e53030c04c809b813616ea689c3910a6e0d6c3234c5598aa33940c28d129bf3191c08b8df888d716cc11a82330c8e11a6234846b00593c9e6af8dc30a1237126fcc5b30b6202847524757882a144c22d455d8bb21572355c5df08221aac6fc8756882f03a420b8f2581360312791c5c303aa0922564c5e10bb22b22790c463091d3c7e0bf818b18b132a62f483cb085d325e686818b191d32566548c41030a3252624ccad192e06146244f1d803600740bb4f1b8bd21114306472d8bd2113c30646c58d8a1cb278cc6510b7e1a3a391c7230e2f1ea438b4f179afe340c1548db0880f00e401f8453080d3c560c28bcc9e2717a422684309c2b08ac70a425d83ca09e412e4e8599ee31a40c28d3e9ac307546bf4d358bd211343064d058bca1822678c45f09cd1f363478e850f991d563d4875498fb34146b0818b18f9318e01d8039007e33c463181851a693b3e767872c9e2316bc3064f0f8bd211343034f0d8bce1aba74ec5e50ad92f3e2f582870c112f0e14c82d48f1b1ea43c6475d8bb2156a385c43f03721d743d3870a8d971ebc3658064977f10fc5d5ce9d00c92e763c587b70f891db621f875b0f5e1db42684b99977e2eac5ce84af03322e625dfc19f03362efc2578bd497432fb45e78ba1095e06945e147bb8ed21bbe3dd86ee9de705847794ef99df21bca785c76b0dcf1ef43734f09863229aa783ca671e0b0c6453a4f038eda1ebc780c70903751c9607d812e8e3f1c9438f4eff88b2020a77ec04b009a0b6a3d6c7b70f5a189a77dc7050db71eec36d4ef98f5e1c22369c7bd0da53bde0b18ef381e2020a76dc0f301051b3603286cd0edd3a7636587af0eb523be47688ef01053a3e07480829caf0594041417b8b2a1aaa0bcc17b004205e2442c28b0512020a276c2fd0e6a13b2249c2db05aa04340ab813a8917122c3178492879b0a8414f83cc8f071a1c72b47358e6a1cf43bf45ed8d0e19c42f686ae8eeb1e0c3ba42e58d0a3a3a0e6cef31dee0c4c4428ad1039a2bd417285bd0d261efc3e7877513ee3a741e38add09fa2b8422f8eda9d3b3a742744ef7910a2b440e68af51deb169c2d1859f1daf3b5c357449d8ef212743b2c7b70ec922164428ef38b9a2bca778c0f5010539560b78e549dd31cf439a4885910a298a3cac7a90f29221677487cf0f7e2212774c72d04520c742d1859f13ee3ba457a86750d5d3bb61e3871a9dd30ce46fe47cd8f9a1cb4771c6a50c3e0be2442c5bd0d260c74531471b88be139235ec17109d11036298871a839b3bb456e81cd1dc61ddc35e87d1081a2a8c11788851dde3ba457685f104ee09c4073809701893bb677187770d7a1f442068aa3045e17dc7778aed050e3bb2777c66b0bb21a8a776c1f504e13bae07380c49dc73b8c774c40d15463b9e1178ea29dcb0ddc2ad4ee382d23b8c5798e918f0e3a42771c40d15463b0e1178ec48d33173434c4df5895e0b6a206c965081a27dc2f0816d065a3b0c5794ae985323a623cec44508591a7e1dc8082881b27dc20685e10d521f4435e869f1bea2bca34fcee3081a178435487d10d7a1e74344869f0b7a17542e88ad914c62ba41e282250a5e1672771c40d0bc21aa43e886bd0eee27dc7718af309e62b6471789649dc710342f086a90fa21af44fb8df59d3a37d2770c70b1dbf1b3403247258f5e1c923b8c7710e531e043944edb9d3a139a763c45f09351ace2698ec685cb0b9434486b315ea3b6c551822f0bd60a1c13881cd15ba1134307860d042a16942e5842907663b762b385889db7374c34486b3081a2bd2362c6c50e253b6676986a29daf18e41844ed58bd618323d0c7a10b391ab633986ac8f831af43e04ed38f9a1f4436286bd0f7e1ddc74bce971da316343494e9b878a171474d4ecf8d8a1efc3474ecd845e16ea765c7870f92) (ReplayFast.packedGroup 6 0x3f1a83ac111021e191a839c08f01c602ba007c00f000e102c05f83790dc71d3c3714e7182a604a43308e751ce2191a0f8c22d03e241c62f88270a0df03ec08f506d8b3e16b420043ed87fa0fb42dd506b853e08cc187506987320d4c08e905506c9419e2d385b90805419607e817f02390186031806100ba3c0e78184cca09b0ee42e7904ca0c7172c2c450618a3a183282fc74f0df110c61a98364885710ac218505d8a1237b236cc3650e761b6282dc07709c10036096800d03cd41661d98392a0af18a431b848ca0ab1cec376505382c61382828c6750d61413e33c85f103ea15b223dc3e907ea16ea16cc205006a010c0a18ede85a70b6431c82d288df11bc23d8646a09b15141b9504b8226191a824c0fb02390ae61488646814f086c01380a7057215240ef5047859a0b1c3235045859e191a821c0fd030a0472820c419095e0e3281fc091016140f604e8176a077021c05f80a90da61b7208dc11b203204ba81cc29d005940de81486dea06b023c07180c49dc737ec7258ee2a0671a94818ce1b05f1405e1e89016a05f067c0a0902b02061b7c379812e8d3f00fc34f4bbf874e142406f8bbe893319a42628498a05b1984232848ea057023405f50298de604b23c0c6790add15f636487810af911a623484b8a04f191425c47af875a1eba5dccbb905562fea140c2090501409619384bca0471a2414c8e3aa04302940cb501f81d602d280ec0e50191406e2f781f30add406637386f0a02f17bc2dd5015812205da809c09702ed404607180b4a01f1784352500d834a32c2805c29905ad40261038edea00f0cb47025005845e1e0c31c8310a007192c3484fef85323fbc7f85001845e0c421f1c3c507c53ff676f8ffc9fff19943534ffd8ede133a7fdc66d0d4d3fe60fa82da9fef17143494ff5821a04ea718c61d1c613fce3eb87c90d521a9c2c586130d193fc633a86ae9fdf16bc1884dfd845637f2197c32f1c253fb60e8835f0aa93fae3328fbc9fd319843234fdf8efe1df477487d71fbd39062f08e409fcf17bc33b838b0ad53f960ea86550a813f8e3978e2a9f1f117c7c74fe186761a9a7efc3390d521a9c2ca861f06013f5e19d8fd69fbb0b9c7edc2911cd13f6630f86a49faf17843544fd585ce0cac1a44ef585ce0d2274cc32d1d323bd47094fd38cea1e0a7e8c0f103813f3e32d83311c253f3614d81f69f970cd41158e2a9f9305c417f4fc7852611ac7124fc58606191a7e1c3c50d793f0672484e89f7f0f442dd4fbd8d1a1e4c3534f858bde3e1232fc65f0a9d165e2cb84e48d6b023c01645f58bea1ad27ddc5c70d193dc63298f709eab17147aa4fb98ca63ede7058e909f6b1e1c35347b78bc61eda186c23506193ece0b883010b361af27d8c22f1f053ebe1928fad8ca61a427d5c0bb0bc6097a770cee103693ea639a84e89f4f192c7a44fa5878e02ec2f184109f4701e403e81c09d3318a43188e990d5d3e86246848b0cba0dca7cfc46309693e7674384e89bbb125c6ee4f9b8dce1b1a7ccc58d0d193e5e14782fe9f2b17dc2dd475786721d5a7c9c2930c8d2eae11482fe887b0ea41068bab08793e463be87d70d4d3e3e332864b1d013e363e0868c9f1716fc328868c9f1308cc11a84649f0f024c0574f85871610a27c1c32b1c493a0670584e50b1a164c740868c9c6737ec7194f81898219fa7bfc7930d1d072e0e581da9efb0d541c64f7b8332126a7bcc46309113dde0cc8d2a9eeb1f243464f73821a39d27b8c3250d1d3dbe0d98d709edb0d9439d80649ed71e9c216436d8ba60db42a74f69812e030a7b3c7c10f653d96014838e9ec719342b986808e431c843644f6184021b2a7afc15d02513d7611783089eb73d542744e4d867239343e140cb812e032a7acc0a7025137c6364872104fd1ed63da8df09eaf13bc2964f559d0e1a3a3bac1b302da1dd27a9c1310dde1aea7a8c4ef06e2118c269865d09113b2622183cb0ba613bc7644f4f812e03127a6c68f1d0e33c27a5c2850506020a6ffc5f51bfd1dd627387750a193d262e2868c9e8f174c32e83710a9d3d161968e509e87192c7a0c5c51de63cfe743868c9e7b03a40644f3b8eaa1dea79cc5d51c253cde2f986ac9e5b175427986969e5703cc0e04f29893e1382779c45f1dcb0f142724ed78ae20dd42ad4e67997206846534e55842e078a70ec3c709c90a06364872105012e86262867e973308ac18047cf833e35c23dec0e701911ede1128798885716b421547b59b7219f46f647af86aa0e423d5c0471e551ea61148f2c8f4f012479447a597322e823d1c3c51ca9124e77e84928f4319bc772479f8d0e3b5a3c8c04f1ccd1d5e18f8e1c87cf0f9c3ab455d8a621572392c0430e491d76298875c8f130874779453f8a5e14fa08dc0330235156e298855a86cb00dc1b24367806e0d9a055c031015502a601880a88263010c098412f808604ba099c043026504b6021812c823f00cc08f40bd808202f205fc041017d07a602281e883cf01140f3411d806604721bdc04706f50df6023837c86f3011c1bc46278f9e189a3b0c7cf0f211d363e787608e8b1e9c3a247118f4e1c4236bc7a70dad1b863d386e08e871e9c3a646b98f5e1ae239ec7af0e851c3e3d7870e8de71ebc37946e98f5e1ba238cc73d0e311c0e39e87028ecf1e243b347018f121c023ccc7a90f41))) (q (q (ReplayFast.packedGroup 6 0x4fc8628cd4a203021c06780bea1ff41d409d50fd84363972414c47108fe411a412c829104a020a291c3bb0a46138287dc015003a020a87cc0130036020a87bc04303323b8287ac35706e543ce1108588a0cb051c83250f185663982877c093012a16ea86fc4a321bd43b62a58372a1d7096405e50bb841e42ea874c40b017d439e0d28255017943960d2902a999300cc66450e38066052c1d38cc886f70d4c2ac837a8157021c1ed80aaa1c313c483d50df82b23fd286ec463097d436e01c80eb010543661cc835306f20d943a0874a9e6f13f479b50d78b963c3a132c26504d616ea127c497025d091e123858f049d435628a81c0858b152416250d382b2128c09d46c98d921ca41705009806a051402183ab201143460a5811d1e161332867c4a9022204ea866c4211e49432e10282e0a19310941c650c7884a3d3a862d019023909f606e827c880b116c2e78404a187026413280c6a17b06dc73c811ca08b0eb42128f7c9c9f03d4727502f84ce07dc01180c69dbb00dc1d18ede9cff023405e4d139252245c19b8912993332640c7818316f52f1e24b8bc699c7025c7524cdd81a240ba66dc6410c5a0d7c2474cd9827e335607d812c99933b7c375811c9983038c04780c291cf239c0da4c9997a206045c24ba981c2034c5d44c2f87e602c2612c037006a2fda5dacbb5031a060c5d84bb5976a05fc5e84b8b81ae037c5c54be38036019c0584bd3811e031a3ddc12f0f7613325e2c0cf1dbd2ede732806909550d6e0a9835a971f1b6c05e48e78e0a1bbc09641df8a6614e40ef48838a7a2f8a43ec141025d1fae31a86410a6a14dc25d84b908320e3a3f1cc3f186619f46064797883a40d23b8c7e70fd6020a3b5c7e10fc6020a395cc33185a14245f8472187de1c261da8372895700ec25546cd8c6a190c16b457b97d62e3c0c58181176e42cc5e9427d8d961c2210cc72104f9077e10c81de8ad330946178497178912ce10881f68957041c0488ea4890f1dfc77482fa88df0f1c27442cf87663b72001c0430006329a02bc6cd099901561718771099d014e2cf85a704e5000e5d68baf008a33040238cd9095615a42438567000612cc0298cdd059e07b423790bb0aa5014e259853b008a33041648cc9008e3364255856719c6155c029805700aa19f42bd87970e560b8a259c003008a33041648cc9175a2ebc0238cd9095615a424390750ace338c1628cbb0966337433e8883217a0aa40948c98896701146608003058a32ec5d68baf008e33642558569090e159c67182cf0c8e11bc23884b2890f011c66c8045198212ac2b38ce30ad2000c5d78bad0c62197416482c5199232ec2438cdd08de11fc259ccd509663262255c003008a33040238cd900962ebc5d682d1059e0b24664876b094a12ac66e865d058a336c65d848719c51dae66480451982011c66c87af19aa239c32e82c51976336c67184870a7a337443e847f0ed5336e10a8cda91cf011c66c87af199201146608baf1a2602041d883b319ba42ec6718cd51976154c4734cdb87661622243c65d11ce19f466a8883090e1dae1548c9886b704140944003808a33040238cd9175e2eb433090450cc20114660804719b22ebc5d680031cfe055c0ac835b199233742b3867d19c5000e33082a30006014c73f812719b632643b586e7023d39fe330804519822ebc5d682d1059239fc09d50c18656381266dc05300ae05540ac8cb919ba336c2684edd842a3b72473c67d0a7a239a3b7c7450edd12ce154853d10f912ae25584b30c8d411625584b320891c2638481b886b701fc1c8835b05a2411266dc0451982011c66c8baf175a142466d8ce1075e106482084af07260d6c2b49044a17f39d482250bd82a6055c64c82a9199142ee0e381da9e5b1964796449988be126285cc2990cf20b5a550c6530ca22a822b6c1df058a086c2b650b7853e08cc18450b58aaa086c2a750b382be3992857c0f301ea0d2a856c0ed01ea100283bc0e51ed13f1e30185fd0b75253e22f84ea896f179c25b426184c21ec24a6c21903c525262319022928f19dc7e3432f928e19844a489530b9a0cba4a4d0b3215a25248508955128e19843f087e31dde253c33b832b1f8d251e4a189511c1e254c8578e0f12a642844aa8665215a252483b8eef0d46253c2c585df128e3f9c2b8857f129a1a343e3878d0a82075449550b3a0ee1f443e08fbb125542c629a86771fd142be3e887c11c4224aa1fcc48f07f212327f4c4631fd142b685690a112a942b683b90ad2156254a856c32d215a42944a950ada0ee42ae336845f1d013d567aa8ef2a1533dfc35150a788be4272852c6590d311846442860f8c22167c30750a38b9e114c30347a18a621e82850c5e71fe1427e0aa813aa13b1a347438e1ca13719a42628f678d1a3d9c33f455b8ab619fc1ba84c109691d863b087bea1330e2c33b84b49e031b2c78050978786103a714c6891c5142563df90939bf63bba711c65d1c4542460fb82d48d3b13cc34e508f8b9a0b92846c57f0bca181a26dc4db0a551ab62f386aca1171e343bd50898436078a843c3b906e5420e7448e1ca0ef41dc8418950a10b1a1c33a82b8a107193c4a183310c9a39444a6469b86621a6a840c3c507b941fe11482f8a0ef41dc4a9507d8cf2191a83dc6590d3541e623184e0a0ef192c4a84fc78d12) (ReplayFast.packedGroup 6 0x484e2f2867723f315fc2b5456f8bca47e21c4c3890add484610e8e6ca41f08f4648520d82c207028bfc78b22fd45261919148a3f3172c8fc520b877a116a8ccc3c323313a862f08e4999e2392475052098b861b42903c2871e35165e35187d30b2e1f428dac6792369443e048910e9dab0a1c76a5205851e1994819c3370bc208ac8195203a29605d2900c7d71fc147fe3d6877909c947f673582d2a3f70a4417382d4a3f315fc30451b3878e46ca358c6750d5e1ac42f984fea3ef0a1c13751f58bc244b22a7c5cb0a9d47ce2e3912ca3e3177c35151ef8ae615728f6c5731fc9157e2ec855ea3d70cdc80751e98e4e42dc0fb51e78cea479619591351f063814086903ca2cf0c648b34dfd82e21a546fe502f842240ba8f1c0e5018937f619a8dfca0730a6c81c51e19b8a372c33e8db0a3bf465c30642c3807a00ec16151dd8cb60ae28bdc15322f5476e11a8ea2a3b315fc7f351d782e23f7c27345978f5a0f3c2cb51d58bd2111430551d39f2233c28e8c6791d391d6e222875b233d473e10781f6a39b14cc32b8e28a397392470e5167a2ce38528e4c5eb1d9944fe89f8f1aa38f35bc687818b1921471618285baa38715fc305519f8b9e11148cf4d67999e34a40cf8d66a38311148dfc3cb0801359601f803d0aa9342607287a6990332046b2818b1a1146f629885db078e1e628ddc57f209d38e62e5860b1c721542235c67b08d51d6e839842c8dd31ba43ad51b9a1de02ca8dbc0790b1146d62f7856aa0030a4c80051b38bc61e62388c04d009e15ba0f3c1e70e221bd28d8c5310f6d46be2e291ad878a0f828d5c1691dcd46a60e381f6a34f1304341425d8cf209728d2c7950f41468e29885db0f3146860fa82d4a33f0f2c201519d814a172412540b181da02c28cdcd0118f2062c6ae51998b921e621fdc1911ab90fae1f583fb0b75465e07680b49d5b0094756475fa1de3cca21dc0650ebe10ea1c4c04f071200b2109c21303ed1b0636084eaa32b03bc7974f6b8b5e16cc2dc8f6aa0e307d48384ff98cf23fe2775c2711dd609da8c9c0250189464614f916d06213ae675c81f6a31f07dc169518d8aaa42d40ed459d878a16743cc8ee90ef61e8a758cea108be3ac28c5c77d09d1462604880b284bb1794305825d1d39461e6c08245190d46160ab813aa30707d433c904f05aa46062b8917f85ba1a028bec22f1c4945ee082813aa2f316fc32885409f3b0f147ce8f8aa2ef05c47da517582da3a428b9c5cd1e1a18a470951718b8214bc0ea82250642090c3898e1689db05c435486a70b2a164c30e84eca2df38843c98fd6a2db008c01381769eb70f147ad516b878a4592180c5e104560cdc3cc87310ef6394c1805169814a0c8463547198e321f2a8a4cf7f0d493bfe22b8efea0ff0a3c18a907ea1ef050487b405582a2015280bc535202d444e1d19112a17b051c85e4f0b82963c2a5dfc14f177d11ae344846a8ea30f143a8476f873a1dba171c15105c540de0d29036a0fb3abc83e512d8cca44b2873c08d21cd003e06a800e9ce304147384edb80963b6a890c0d5224143a606a90e886f70e941bd4563842a158a127c145049d02ae06a80aaa05f039c817503b819e40ea218c39d086143b60a2906ea11b0efc8314f638cce3d8a79ec41d1e790e3e1d9838e8a47058c291502d824a40b2820c3b921d91e862ed87a0a037172c8464bd3875e41025c7c6792035251610b81dc8abb19ac2ae4725827e1c923aec66b0eb91c76069827f171e1c7234ec32f1289000e020800281c7038c5e945d58baa1a727bec3ad1ef939f61d68e7c9cd700f47354297852e45228b3cee90f961a421b6c58506d945960b784e8a2c73924352516187e618326facdf703ea37d28afc64b0d01395e10e8e56a2bb085c0ed476f828a0d4c24b83670ede133a861c0ef0169154e32e855287270ebc20c83928cbf3d3c2fb8f6885c719f417140c783b6197c0ee409b81ce031c861809aa2b713bc281438f8ace0e3a8acc0e9083a3d3a8abc5a5085d1cf62fb842c800b00dc39e86cb000a0d928aac0ed1e5d454e0738f688eb31d6421d515181de0fcc81f514f8dd6047a8a6c19b1cfd393e10f8e4ea297027c04e85baa23703bc88d5149852a00b28a3c49f09fd45162f483cb2287173c2dd50818b8a420276dc1551db5444e8898364a28319cc7864f938d123e4a89fc5cf079632a489ec26521cb039c3d343dd87860f7282dc3af071d40de8728103206d09d603d905a84df09d42d7826e8fb31f64354513b8cf612ea89cc31d12e144de0728f4ea26b0b9c7395133892e3702898c63105ad44be0758f2e8d3f173c10f86050d3e0ffa896c64b2151335607d8cd4a09304fc824512b9cea433c3235129895e04ea893c5cb0aa14496314848e822f0a7408b504b822a412a891c0872245388e2e98e22a247033c0545121811a43a288fc3af08360e3288ec42520693c2e08e8f0b099d446e1f880b0985f03bc61751198762058c24f851909c1432e15490caa05b008400e8015004e40b288bd05f06f94456151811ea0fb009c0fb829d20f9158e2b185eb03ed444e3b784cc83733be40dc5107830a441a888c3b30721443e07580b0a21b39e40da510b81d602ba15fc629059a0afa884c0db07b602a2883c089015144161108082a207050c106812d05c6431639486f699ab)) (q (ReplayFast.packedGroup 6 0x1f362f087cc96cb496c5d54b639d4e188470e4b618b8e45225aec5c7064e1a3a589c31f1c31104e1e38eed1e76104a588c7d115c70f3c237430d81863da41864a3d833633424d4c3af072119be33686a4881b19bc206446b947a2d8c4d48b11078a11ac589816f15c52ce618b816f1f2d2c467968b38847f14bc2df823f1e3128f651e89a895133b3c17f4a3d95122c443be8a3c95c7462c58843e584563ed21efc3e50b1a0f7a561c5350a661622544cac30b8e2a22561c46b16263e145b2846b162635f419b8ac315c62d8484a869295c746ec33c904f03ea2a245ae857123f63c6457187c70f1a3f926becb651ca217645b085e1158646ec5ae86511af939465b2846b162639443e6c7cd1d4218648184ea18d4a184c3e64e9f8bda07da728c22915112d3633a866106620b9c8fd82bd1ca239aa588ca890e662c445ae8b4d16c611ac58989a917570c742e382290e661f240b7868f0c320bfa5a6c46b16263f3c7288ae306260a3c4d48a8902de2eaa588cb110f921e3c2358b13169a2ce45448e9f16c60c7474c4e9fa4523f3c2b88fe515c53a662e08e9e969b2c44143846b16263c6c5a683c71d322a24297822924113a662ef85db16ca49345b04b998c321a3a588cac30fae1ccc2358b1321422d942f083371fb22e642358b1302de26a2235cb1108d6381246dc21b03b908ce14f8233062111ae1958ae3065a2d8c5448e210f7e37ec588846b1fde2d92235c46b11b5320e14c866105ce0cac15e4b539a4e067c6664b1196222d945448e9916c6320c59c89a916a60cac9478ae2947b4a2451e4b539d322d8c8f38ea1216e2d4c2e9837123193a86330865d16a5320e5888b651d320f5c2358a891352462427a8c82929319644a44d7d9efe236a5a9cb5d216e11ac5448ae303c20c8c0ea8d7c962311ac46d87d1079e05a474884e916c60f1459c832d0ba9236e3c286a90d4e3bbc5a685e10cda2d84561887f16a523667538dfb09d2139c2c9861d0d4910362ed840c88d74a3457182931f622b0c58881691f06198446d88d923ce11ac5b28ea116a54a3651e929116ca26a49468b6315123884949c7bf1d4e45d2948d28d16c62a244d4928f9c4228f43df8ea725114a3674c8b651d862b0c19d8a3ca51717147b8528982da13a427383c708be2d3479b8b52a50f02440164f919f2213a2942c3390d494a0e330803d00760b024a3c66105260b0c4a352438796490a940c1711f923f2e31284e69ca7394c7e54ba18cd22e82939c52f24e549fe0e48236a4fb05ac17f455b8cce156a8b0c32b02f1024e2d785cf01263ccc8b0527b86ea49e62b9875ca4ef17a421452758c9218c48c14e339d4e38ca385c14f01be1c2a939c5c30f6d486e173834ea42b3ec419751a5a436277a8d0ca0b1f6227a28b1c5e10d4544160b78e909fe719b44cf4fb5866a0bf27c2c31f13512e3e1c5922d1f0a2e3c09c83d09e7f46943bd4b218c6218a48d046018c0216ea2afc047008a157a58fc2e706992c46195830a95fb173c8e4460b8bd60a1c3054a6fa2c633c2503c1a319bd13ee27d9050845b0ec41c841ef83de08b413849758b8a18743098f3f1dc91bce3798afd220a2c44503897502f229bc0d9816d014a34fc80f8c5c963b3a6c7f986a70efa187477246f3940e25d40b68b1d0de62c843328f2d163e2c163258fb68de72c74503897502da2c143be87c90de63cb458f4b0589d2139c1e3845f16093dd63c38e911f6a1aa43be86130b163dd27a6c16d1e9944168829214a4e313dc8bd5105a4e22c7c50384ef12ea2bf40b685c5078a13a43be87c90d260c9c5374b0b877a4412582cb0b1e6e2c12938c4f1242b281c4ba8179242949be1e28eb0a4db17240528750a4d70f1c2ef8eb0a4d31994351470f8ae23f92379c64b0d1a171c53745518cba1542006c6f30e1e0032933c087017949961e285c9014a0f841d083e2a4c7056c7324f9b829603f47cd5261879611141ff525f804201dc0944f95845e3e5292ed179173a3e2a840c3a3074e420292dc77d22d549660b7846ea48b173c9225257878a1e62276c33909d947b62e191eca3931a248e451dd8d0a47721fdc18b07f54646119919085c7083417150e781a6439a007c39b001d426627b9098a387172c8e152558cda489a2afc66b0abd47062e791c09fcb170c7f24fcf8b9a3f3a929c5cf0c1149462bf8f46a49f0c5c18d8a66992f325c6b6524d8ce21e0a925c287068d49262e5857f248f19dc2f28fe70c12181c2b5828b0706116a922c4530c1916663bc877f0f5a3ba42cc82fea48711142145241862a2a7a34dc3cf0e35196e32d869a9acb17446b24c83814a320a91fc2f11cd91ab627c86ac823703ec08d523d84560be2916c677245948ee5ce868c86e70d541b952398bd210b291bc0d71dc148d62ef9198a12f10dc84b51c38bca470a4c1c5c50b7e260a7c0c65d1e8e0dc42b88f8109113efe2f48fbe8f7705143dd52338bc208ac3cc4fed9fda385a918c35f098212228e5d1cb244d4236110908ca45f13dc29244ed8f86386c276522588a648927cdcf9b023d426623184d3213148b61c584bea45717a42e784450c0d48a62e68bcea44f177c35252258b9e3b52911c677070612d2910c18918d1487e229860ea43b114c294521b93ba3f9c4f2521993fe3f9c50352178176334290ac16d1aa1) (ReplayFast.packedGroup 6 0x300c0e280110d6e1d3c386837b017207a2471ca4300be308c1af85330a6a14e45ba8be716fe490429b804d009e2e7c0698bdd128a18144418c0311c52dfe611805f14862dd45f39151020e2de61af862d20b52dd602f80d501c22e7c9648bdc8d6b2f9c06a80e1173e2f7475782da8a6f00e429c85370d691fae31a86410fd612ea521cb9501b630b452192c70d99290e02f8bf08fd70ebc3f5451782b60702202ccdb1845023e0ad90d480bf017c0668c2301ae03440478b8317162dd43028eaf17262e046038b8906a615645218b79175a2dec081819916fe10141be905f10f910166038b8918460d7c2d8849717222e3420e8517077611e42024b7f9706035c5218b7900be2e2c0688b75011e3abc5c086051726301c5c48559175a2dec0cc8b7f18460d4c02480cd16ee2e1c24b8b8d077648ea5d6d15917212e1e88b87249487035c5c1808f171618145c980d116ea3abc5c08c07171215645bf804919c6290a5bfcc230a6614d401e88e10a7a2dfa521c0d717062dec04786551706035c04780d116ea3abc5c08b7f18462e2c3028b930a7a301c5c485590a6614d45c3819d14852e0e0688b83175948ee72b86cc980f106c603505b8c821242603c5350a6e416a5e0c35306f12e0e91d808e83cf079c096408f81ba037c5e08b83180a023c6178c06837703740dd52cf873e3b7a611cc23186a1c8496783b9257938f671e8cd8a5a305fc07e8cc8a59f308c61a872125813a960258ea4986306649664b8381ba035c5c14c27892e015a600c047008a3002605c14d18152f1e6188bc7184d4b3608187baa597120c20152c99d5e4b2208dc13f02354b2631a864305b54b1e2d485a1177a0d14304471d810e1c72962cbff118d4abe28d92aea5870c7434752c18b52168430352bf840a015a95ec5a90b422edc306453f8ca216fc29f52bb82aa3fd295cc04b021a490295bc517256b03cc959c16303813fc67f88502a56303ac0e04e6582b639946be8178a55f056c79552ad8c6a1904025804f09751ad602486b4a547095c38e52a187761382752c1051d494a662d09298a53f0fcc86152998c5a1a5a782c0491e0926a629a853713514a1e07281c0a48314e429b8039250d3abe10882671d5d432e0a490caa477023c7994bc181a203745d14b258b5216845928bc1253e18225e0c5a1179e3b5410a9298972f2f040cc819b172d3c1e941888a97832f040d28b9e9e0b00ec29c8537012e041c0164c1782e205bc4944ad595aa2c9c9208af698232ee44a046b386b61aca601cc0317c91c8629985370e41300e5ed855917dd2ffe61f8c030ab230a25fdcc3f184614f45fe488391062fba5fccbb9153e250453ac31f14e92ee65dc8b27064e25ea5dcc31d063626fa0efc62d03be1a645fc92a304424a645dc4bf98b5216843048bfb15e12fde07690f9015d2efe1df8bb697672ecc5d8c18b03022ec25dec22125312ede10f8ac2855b2fe45bf83db17ed077e95182ad044216a42d985330b4214d4173858925322ef40ef807b07660efc6128bb91c3e2edc56a8bf5182a305c60980471daa183494f834517fe2f840fd8bbf0812102c0648ba4977316a42d0833f0c192ede95182e715ee077c2d985331c3e4a82156d2a3055a2edc60882e717f62ee460c4c11a5460ab42d982e717f6306470f8ad4976f4a8c5db8bfb8b52168419f8608976f4a8c15685b30c8614cc60c8c1103be2fec7828bb7061e2b5491d8af695ab3c1c191831d15a93c1615692a303be2fec60c85b31726091454f8a671c3e3c12608c2e725452ee60ef8bb915ed2ef6299853504422ef25c2cb8518220f6c60a4bbd877216225cdcbbd1736067c5e652ab842a07da954cfe51e2b1d1c3e28e2097673c545d952a784223aba952ce8716b94a8e578929aa5434a84593529b8c6a190c16a85a90a66168429a860d0c120ef410a8588964b14d429c8b24a5230a1c9484b2585120a1c0fb4a99850e0d32156c2ad15322bc631a864305120a1c75782d491f323e42b98904855b0ab454cc5710b4216a430442ad85ba4a8c299853504f20b9c19f8af125360ab4549832318350ab659285730de60ab454c4b25953a2c94156c32305594a8e2998b6d0a6a2dc42b98b729107220c5ec52a1a4762a7c18a8bf4a4772db40ea8a9e8a7f48ec29f529f842a3aba94ed11108591c8e31a864304ce0b5232ac5330a722512156c28f0caa08a40ea8f230e460ab2259c4b305a9338e0868ce2a51f14cc947529b85da16842d985a91c3e0cfc304860d25330ef45614af195ea2bac2b98af0a52f26f44d9857313714a562d385af0c114a462f586bea51f118c32e9022a127424c3d84e8f87763a3a946cb111fb14a266c38dad047a324a92dcd6f1bd614246f251578b3e455a5cece21173a47b2926c03b007200f467c8c7303163552907c323064e1dc2904cd85241e36aa8c5c7950ab938ee81c8e3aa293379c6f0840b19c143f61e787c11dca185c7a4503180da40c23cec5e9009e01241e5879ca06301a42704fd98bbe49a27dac7d10f823e2a7cbc5e90b4a10543034f85807a43f27bfc029071912fe025804f097d0a6e33d829b0c8d3cee13287a69d9f125c6984ea187960fc41aa842c9beb0a640fa8ee71ff237d416a8e5182ae3fd270cd0830c4246ca6bec32b1fba381470f81072079334618e8229066e)))) (q (q (ReplayFast.packedGroup 6 0x205a478c783116e19943fa853b08ba413c47888e11dde205a470c7d50fa61e343c588e091e322dc3fa853b0ae6205a470c64d007600fc7f2867f0982123c468c6610cb2221a45acee7053221fc0fa86790925205e03980750b1248a447a47f18f0622dc332801500261fc43be87d70d4e205c419883f82ee3b9a40bc7830672200a3f8c7df078a13a40b6880289231e0c3fa88b70c9a3afc7a08e9b1dde124441c883f10fe20ea248c78321fa1ecc45b86651d363bbc75f8491116a413c93a8571116512463fa87831f3a05a445b864d1d363bbc7a087f10922234418e84ed10fe205a468c7831dde204643f86f289231a2c43b822f062218c427a84908fe31fc440848b78fea21dc3c1846b1152234447f86511f161efc6fd88e1086e22dc7a08eef119221fc47848e18f0621dc3fa846b11a223fc4548f8b0f921b0c3df8ea70ca2170474889751f7a143c0ce881c91ab0e2c2c448d190ee22a43fa87fb1082029401c803d1f9e22040ea8c728feb1fd4466cb9311c91fd63fa8b9311a91fd65c987f49167199401d803f0c963e9c3e287bf0f163a9c33f84c1091e117477247f591a221dc0398075114a23342c4883d0072005400988b311d2196434c87f5065a029444b817d16f122ce3c1864b1f4e1f143df878b1bf62e847ec88c110fe22ca468c571119b00fc01e855311ca21dc45288cd245223a2466cfa70f7e37ec3c18eef209e238243bc7831e5a00f471188770ae2233446888f991d215cc82788f491a31e0c43b88cd007a388c46887830ae223e42df85731d6e413c45a48f98f0622cc46fc9451d6d234601c803f2381233601c803f2382227679688ff007a388c44e88e490ef1e0c796803d1c4600e401f91c110ee239447f889d916e16fc75b4877807200fc8e08f2d007a388c44e894510ee3adc4584877807a388c7968039007e470444e89450c961994466867f098221dc75b88b2919b192c7c687b290ef00f471189450c9600ec01f868d24ba1f143df878b1bf62e847ec88af1072118c0ea848f0cc221da44ec665007600fc46e88e9108a22e43268fd90faa1f4c3c6878b1fca19fc5d08887098223343308f20892301c401d803f00ea12423c1c783113a198432c888b173e242a44ec783120a2e4c476864d109200e401f88d1115a470445d83c711be242c5cf880111163eec3df8ea709d249640b490011139237e038803b007e01d484784f30923122c83c849091a31e0c5c988ed1486242c84788df078a21244828071007201cc03a8b7f0ef21dfc3b28ee91746118c46884e1098a12641ba8df71002162447c80a519152e8e34281df00e200ec01f8075091e13844a4867b1002227432391dd249e08a40b7828d05fd2dfe3c184e902d23b9c5bf889c94871e0c5c988ed078a2414326803b007e2e7c4458a4305860b741898e991eaa1f143df88d10f163a9c23184e5091e18748d34b9f8f062e4c47688491c421f1c3c68fe50ae2413c47c4b93807a00fc32e85cb0aa92e460ea91688f071e0c5c886371e192e465c88071007600fc03a848f228213825c8c6291e191fc601d803f00e2141c03a84e1091601bc0e0868b007a13d41eb8e230fe20054038813b007200ec0d98c5518c6141c00c807502da34cc69c8d3d035613fc64a8409219234dc5c1c49721b11fc601c803f0ff61fd43f8864b0b7e429c8e087ee8f0700ec01f87831bfe18a431b8b830a22123a5c6c6bd0b364a025c5c5c51eb52e260d28d1e970f19142484b83807600fc314863709212e06699900d1a31121e24384e696ff05bc4004b7982de31725bac14d19f9290e44582911e0d26a644b8657113125162df85c71079239e325909a80a7014c76a42438a5e090c3898f2291c702944004815807600fc269848a8ec321fc40b88210cf600ec01f84d308c6207424784b50cc219741ba8809102a49e418c87611e31195e32b8d6491070a4417392828587198414882c286e70eb41b947eb806201045e2474f875237c235ac21105a514de0cc814111cd11c677c81b486f711c423f864683d30dec35a90a112f625dc332853712de07a44b686a30e1b3bbc2f086f310fe1a7235ac7d10f8219747c589728a6f0dec850897b0c9242aa0f4c977214207a44bd437b8cb225e202ac055017342844bd405592ee02e44b7865912f219844ab8649122e3d04497896b22de01520f4c65d12e619644bc85bf0cc207a44ab40b98cba25cc32c89790b7e19943308957017225b40f4c5df225a0c8c49740b98cb225e4316862b213213dc2f486f3227e17644b58e9b0d450156912869c80232f2400886cc80a319f402a4011802205840288a43019a308c1af86410c5a02bc861801b00420fcc248848902520eec91f405180a202e40e2cb79184502e60288011019a308c1af86410c5a123c02fc16300bb147c0e040518022290c02e80cd00a2056c32185330a7218b429b812900be25141a182bc80bb0044521805d0a6e0d1402fcba917460354602405d94860334028c021015d004602f86350c861ad402f88e3179a040c008805f148600846178bea8023017c5e68a430072033429985390a6e2e7c069808d17ba25143028bd900a2004402789a9075e48ec3f540518a7214cc4a28c2306be18144418bcd0a6e2e5c9538ee7140a05bc49040119846017c5f2835317de014402e803717b6) (q (ReplayFast.packedGroup 6 0xb0c8c3833b08c20aac6bb8c73068a35540a38e770e0a1bbc66c8d23059235cc12c80c31975118601d8039007a33e41228c52854b00ec01e82a5054e33e2161c03b007a35ec1558cfe805f005c18982c307ba0d8401c803d230e0cec404401780aa005c0178407972623a21ecc28f206500be02a80171106221c3ed836107ba089401d8039005e00f40ea8f230e2a1d1c2a18fe5074a0f646bb8cf918e60cfc1a18d7b1b0249346aa8149041a0cec91b43d9807a35fa00bd0a506c2220c32b8055065a005c43d89a9051e1324819401786c217841ee822511060cb401c803d007e170c00b8461080e07541218c7307b2360a203c361044a17843f38873080e467200bc019002e004c1ee83610bc2089444185cd065a08dc34284910fce390c43944918b8600e401e803f03aa090c6bb8bfd07823f1c200446186c208942f08875111e3c8c203c3371dc61c4a1eec05507ba429442243dd80aa21147e7831306c220bc1968833051e40cc332884086c30d8400c805510d20cc416183618032213402a88690cae21741b081d510550d8600c805510d220ac00c8039007a0d842ea885322d21f821b0c01900e201bc00a8013007a01cc03a832d109e1dac0be816f1a8108ae19b822a847f0c8c2e2852f03aa3c542a18e210f8e1c5c230879880ab2e4c44183dd080e006402a884d105621741918e210f8e1e347f285711d7e3d5442a88591fce218c8f6885e80ab220c11f883d105e015478c87bf1bf6210440186651fc108fe44183dd080e171411f836106461244264c66511c912462f090a8847f01c4037807300ea483c20382250bc20f1411f446187b20932203c407106e00e401f91c110722e4c46f422b84561f32203c883080e0c8c2e3801908c222a48fa885288c338843df8dfb007200fc8e0889d1fb20c8c2e3801923ea2152203c5c7003201c4037807300ea213444085e1241e44b21eec64b0ca622021b0cb9310f5089e0f2918a811708bc838405b8ca23d5202ac3250fbd006601c803d00b6089c1b083dd0cc2197400c88d111d207542488899062a01541998c6a80ab02943ff401987ba19743308361044e016c00c8039007a1244199808b00aa225c5c8887281170f74330836100b601c4037807300ea022c5b2877081171e0c00c849106c20f74330822700b6172432484070f7e392c83f83390116118475f8b650fdd11863c184f70ec1101e710868f063a21ca045c3dd0c921e0c045805b1e921f1c3c68f8f0cba19841b088791182101c7f243dd844e0f74441888706c2118444c8491802a004c41f44618f060c54276882087bb0f74045805b11661e0a1eec01907ba101e01f803d0ae2154c113808b00b6101c7a188f8880f00fc01e85710aa6022c4608573209e23121eec03b007e118c269848e86c31e0c0458227108a0a1c00c8b9300b601cc03a8ebf10723e3c226883b0c1e42642c44227a11e0062045c05b00321e0c01d803f011613c447f87fb044e232423184d3091e19247a487bf1d4e45d440e42278cda117c74086511199022e46680190116423c47f408b80b6006440a88c90ca23d0202dc01900b6022c454405b8032016c0458b931149016e00c805b011713bc203405b8c9a14bc3c1866500b61304269808b0f7e423c41b88ab0b861a32045c8a10f0637ec3a6845f1d8e3bbc313812b114e0a347fc405b8c9a00ec01f848b09e222ac7c785bf0d1a228475b87c708c6227c3ca848f213213dc31488a724f612d200cc783007600fc039807510ee1fd429d88b70c9a0064451808b0ae2162441b822711563ed47ec889f06c23eec92e87c503aa1e2c43a8ba10cc2016a1b0c07100ea23c2113c877003201cc03a87f50a76022c41b85890ae2228c45b864d0f061994038803b007e1a2c32c822711c2123c7ec84e110fe227a113c66508ba118c71988a10f622e82045c8770032228c3fa88b70c9a1e0c332803b007e413c45385731dde1f4c7da878b115619fc5d086590982016e79088a080331fd42e088b70c9a1e0c332852f10ee004c00c83c500b6022c260822707aa22c42ef8fd91d7e1f543e988dd0bd617343cc878b0d0a088c33f85bb0ae614d446b422780e201d43fa88b700b6022c27084c10c9a1e0c33282270cfe1ec46fd836110fe235a1b0ceef0f05089e2b885731fce235a045c64d0f06022c45882271e923e3c3df88bf1bf621fc77788d6844f1e0c01d803f078a199446e8659091e11743228463117e3ac471985d90f62460c46b408b807600fc1e285df1d7e3ac446e8893117d016e1e287f50b8222dc297878304a200bc24887b9102e130426284c9099622bc2ef84371fb21f543e887d70ea61d543cc83cf0d86391c1ee840f0822022c77284e91c8a060406b8361008e453423086df0dba1ae436586d3044e016a457c03b007e22e445788938cb23c8240bc01310ee00643dc83d50f061fd445b8491007200543f888b910721fbc40b817d014a2de444948178b9a00f401f807300ea47245618bfa8fe338347138fd88f731fc424887f5116e19343c186650a7600ec01f807300ea205c2b885890f7219fc34084c105ba23d4590848e91eb1e0c332864523051ee63c188b70cca1fd4038803b007e01d43dc87b10f1a38cc7f2845d11a2123c478c87f09c1205e3f88783092223c4772877d0fae3bbc82787f50a76) (ReplayFast.packedGroup 6 0x1b0c722489f862e0f622eac89f14da24e48508a930baa273a44fd0a11526227c5488ec5200e16cc117816914ae17844508949150922868508e491525227e8508a931142227a14ac33902e23dd201cc3370071077614a81dc91470c7c15ed1050efa1f2415e45d5867205b45898fdf09da2a4418985d522d629e2450c7d1079e22844e744898c8e12241af8c22913f227c4e748a1a2ea24e244fcfd71dde295c54782778be208bc0fa8ee7116a3bac04b82768f9b1f34306489d8b8a3a2477947cb8bb23a323c7ce330f7d1e162bf854e8e9f00c406c8ede8e6703948634683861e41ac32182a110f110f606f86830cfe1f2c21e45918b2616448ff46d9a2120f6c36c461f8cca19ac52542bd8d261a442c586131db1079e0bd86a70d521df4718400d85220af2004c20b0e9d001e0fe800d0dbe02f4003800903cd121e251917a85fb0d1c10b82bc85f70894368417b9ba2121c3eb8fff1d7a1ccc3c785070b9a228c7e7865909e61a64189832d114205ec17d82fd161a1e1430f924685fb37cc0b782fc85f72b1c3798e1515d905ee34c832d06263f3c2e68ebd04a20a1c5e7857102f615bc45286f3113e189417d417b8d320cb47e788a1062605ec44e862502de0bea0bdcfcf0d320c4c196889d114205bc0bd48a58b9a2b1c2798ed5168226d421a926d1529121e3eb8ffb0fae3ffc3e484868f0b494492444879d7a1e1435386a90c26162c2f0868d090d228e3eb8ffa890f121c5b748a1927a259483f8976913f1bcc0b7896320fe24ea44ecb1915a23f94538461f95a229c42b88fe51631121e5ab8acb10fe2d3a0bdc48705fa187c0bd489982a21b22441c463027121ee2f485cd0c0d1c460eb8eb8841f083c8d4443383da160c8e841f390aa183209ccfe71d7608540f9838b0cf217bc388887b096a48b409c815907a2220c21943df814a1d4c38b8fed07bd225e094802703b50d76232835c87c717141f1489385420f42447c7a11d2a3cc2445c37719ad136e3298f548923172c27b844d1e1e34d42c2849109b621521f1c031006e0f8a1f2c31f07c9221e31282fe910b069c0a1883d218a398a009c0131d49220e0098e8e9103004c71d487b80262e3a308c0130c2121e60098fbe8713004c1c44877802640e243ac0131dfd21ce0098eda852f004c14b486f8026395a434c0131c9d218e0098f8890bf004c80b4469802611a242ec0131e9521660098df88f13004c3c44855802622121e8c01307a11196009846490a7004c72e402d802600b2041c0130105213e3448178909b051461348378bc220da424cc7b047a35fa1eac09f07a921167e98e9e9083004c1dd8ef0907f399c0d581a31a4120f60a1812c90774aec41cc4631ce11c2e1d3870a8caf058c32b4537820614da41bc66d14dd1d6e2f4875a8fdf16dc3f748338d123e52417c33f15e120ae2e392c2904305540e0481d82aa435214dc5390535205e2ef9284883703a420d481587322f02404c6752269200e1488b4c9003033c93347ff8cc23e4a15ec66105791fee14181eb04dd1fd63368f7a8eb70f2c3ad47ef8b4e3daa3f6c33922ed09f619d92168073194c8b3400b80260efc10f8ef6800b082413e400187b6001436a80a90002002c01c47e7a19e42fa162c66105891f866b88dd3034633823efc327064625a2088c2db05aa04448c243e582d60f923edcd2f034a337a3e7c1711fbe1af23e6c59f0b4a10b2317c6290c5e12ea3e5c14f029a1a0a3dcc1a3034232923d8cce10f9e34c23c1c3b906e216223b8d22b1e36087c22285e9079610a489f83b315851dae21384210b750b0633082c08ec3055c86790468d630a44358474d8b06341238ac4170192031422d80990bd6450a35cc01316151ac633d8fe88caf38442704379833204ba05fc6e10e8602fc00583788c7f0d4c1cc83668c4f446c617848a8837106c06245538d621402265c689052642c2264c67b0a0612d2248c013037a2212230c2d31f9a0b5a203c25704aa36521eeccc3197a094c66743cd802618fc1e68ecc86c3340c0c58c7a85870e8c1b24243828a050c6da403d830200f203ac145025d01ce3998ee90efa1f2c76884ea80e317ac037c22f04e100fe2c08606807b00c406b90f6807300dc1ed83a11ed9004e4418012803316e42004013807a0b0c1898243002601c4037807300ea428400c890b109220041128b9311de075401c88ad25161c6470b40398026212411282431216171c1218013121600e401f91c11176388470c87c68033004c00c90a110dd00f616190a1002601c4037807300ea00f45c988ee807b00f400988490486242c1918d608587004c850888a8487428412142a59b3a31dc1228d768487004c1218f2d1159090e0098fcf1116195c4768039007a21240ea88e318e50156330908480771734306402f8b86090a00bc1851a8500563308e3e802701541ee80131106221c00a801300aa1ffc038806f007a49346c290d51b0d00560ea84068027005c1ee836100aa00e47e7802f002608f463d832d0076075400a89a880770d8401c8873002b0cdc643401387ba005c0178fcf06c200f46bf832d002621cc19b8d80802700f46bf832d054a0cb401c803d18e600ec67c8015002606140be8d40854b0d843f692050ff500be01c803d0481005e1ee8017005e0c841b0801900de00e4009803d054a))) (q (q (ReplayFast.packedGroup 6 0x35c21ccc39908f2313266dcd53192606146884b3b9676029454646978b9a1a5a66bc5e90075314666b8ceb0302314266bc18b02fe316a668c5a90b424af43034ccf8672328e83f8e1b1ffd1c560748714833f328c0d0819f199d328e69481a3194532ee0f582d2972f173c65d4b77803a006c024804b02ee2ddc5cb87dc998744f421647a986721ea23eccee90fb132f62e791d4997741b43064cb59d663ad4348471d84ae1c72659c5bf0ba932ae80f8c90994f3c941324ca589ea30ba135c26b0f790e661cc8e84994306746e94c9d8c620b5200bc01719f5326e64d8c9d034e06a46534c9d995e06ac68b4c9b99a634ac0d28d4c97db1ac419948cd8b4616d42004399919a354a1bec35307320df25f5cbeb19f51c9639280bf0de92f560818471025d0de6081837890332f545f6455f904e157c40c4baf97ae2fcc5e58cdd175d295e6178a57238d32560869014991f4124645c6e515e31bbc5784c7f9ba234bc0d58cde98eb21dc16b400181b60002088c64502211c2e284870a96cb051c5b24c7382aa4a1a1bcc14106f11ad617686b498df04fc8374af1827e2bc2635c15b25612b1e0a38ac698cf17a49214c6580663e6a004c0e100110e2633b8388983f324c11e8d8697ab307c0ce8bd498c743bc0574c599a2231646dc4c618d123f1262cc2a91b0d2d3606d8b4c98ab41cc626459f8b3e169c1384c53828e04725d1cc53174633d40c18ce89747314c0c68ba298a734046ae817f1a8d313e6a78d0d02fe35b2626cc8f1a9e06046b64c479f0e0c42431c21703b90fee8aa83fa83c7218c75141dd83ba078a620c0e91ed130be6b78c91030235425eec0d901b6369a1b0c3611abd2416742890517ba33b2613c18f031a314a468c8d11aa5301e6a88d0f030a32425a9cb531abd301647085ba980709d47974bf186e643d42164bef9a4a06846d04beb831631da14fc29f00592ec65d88d6297cf05fc0c68d48973727e44e1831d13d9216631686430c8221625cbcb9717350906120891097cb06140c38c7a96eb17b45ba4bdd83163172003c0d3000d1f6e3ed8d50973335bc6e381831aa12e4e5cc8b931ab908b6012822c97b72f6c69f8d21034e35aa5bacfd316e92f6e5ed8d4d0342345a5edc19d1eed2f662108f3a978b066c6694bad84123b820e5c21b03952dee5bd8d6e880f343c6b7817f1aa10f7620383dd175a367a5e0cbc11222171c4934bc1924a247c48e88e7124d2ece68e81ab19692ec663f818b1a0d001e0a180068033169c00c4b99973231e40c08d469733060c5cc41dd9cd2077415d4bad84b236225d4d0bb03960b525d1c1871a752e7e14b8e6896f73c7c6748181189d2dde5d98b7d17622ddc0bf8b7a9733063c62c4b9398ce062469d4407880e0f721fdcb9307f633d25c9d19b031e063462743fb87f6319a5c0c17f17012e3e0af8f58839307240f04b8987a210b25c3c9c5063227521aec35d00592e060da8e7920c92dfe0a392d096832dfc06e8b4096ff2d0407080d918c92c4e0198035006231321d8c3b11e51095612a8b1296f318c45c34b758cea11825b7c04d0422020a41fc83f19a635ac0cf8d2a96cb237c5ba4b4d8dd61b5c883490b809a020a12ac2551216068c0d08c9a843b085c10e82ba96832d0406b80df18e92d0663080db1aad2c865908b4101b603546204b4198ca033c6594b2181ae037c0688c469633433c02a4b139a7e32e40d28d208297051c0a54b0b87e241020dac14703692bc607d8130909b010c426414b829604fc68d4ac78282053c6734a95808e4b3a442c10311092a4e2e792609523066466a4a8f89c21254542c7252032412253cc0371ed929be24b88c694db1bbc66c42fd85e20bf2371c6870a011b661d083530db11b6e2d085b108011b5620591210d971b8c40a40a981b61aec36586db0daa440421b80a894af213c41c42b18cc20ac43234a43948636641018d78948708141048d74939f363c0fe8d9a817b06d477d80bc9353415431f4975a32e02bc2e990ee928b19dc25d49399f8249a2449cf5d106642dc449490b9a2a34cc0cf8caa84ab09540d4819d034e327212acb8103360664650400784aa001a482c18102fe314a468c90511a2066465249059a7a234465b48ff828a40da47ccde519220f6c6ed4849998e102c6d242a5840a08246bb400187420002120c2a50482212200bc01718ed23d62e38225078e178c47a87990ef61f1c70e86171f7523d63108615213923c63c98fba85f30c7411485c717320be2450c8a11fb11f3e1e287ce91df198429a8679057123b60b080f30d710f3632183cc91d3171c66848e5820e4052471c14301f60a9c08f48e18392076a46fc14b029e054467742738b5616d4216409d812e027413948dd81ca43242129192907320e48bd48d787e2430a2a5c54b1cd523460cd8b88919b05fc68848c9982e2832462d2570fa923066a988bf9176247c0b78a02917705c40b689709173012c02682d2916f013410a8082916734440bf8d70800b053400248b188be49b2457c0e7069522b682e8de68a7b010c07d8f52848b091429e85d4915727140b6892e8b3b0c6c2ce48a9806e00d40188c6e850742ec0f1828304e105f687c90fb02f9229e85085028b3b08a42e4859c8afb14f41d2857c910f1cbc1e7816f22ca139c2cd8886914b114c7ab48a18fae) (ReplayFast.packedGroup 6 0x30748778c2300222edc5fa848919a21c8460c8c250fc615f21a7c451069e35040bc890516ea4832422c2ed0aa619ec42282da8d3705e422acc5d1b6911461a78d4102f211443398d9708a919ce2f385e90a0511567af801d02ba0ccc2e6803b0d721822228cf5f003a114403c84552142140c46a8d1d19ae13d45c944519ebe00740ae835b241a2e4c23c848509061a6427a8d010b9e2e5c22884ff0a061d343398d3e869f1a6c1a78d978666173439688a6869f1a6c1a78b75a1422356079860f1986039403c807b0a06140439692390b96235222ac4550b9e330c9658b96875342940bc83a88d3736ec4108fa316ea35046cb85031b764acc34d88210a02335c20c846322751a6e0bc83330d3536ee6cb8d411b21365e28b834c9b2b18a46ca4d9182f22412232c465177535068508d409ab718b48774d4781d648326a0c5031a823c6c80f4d418a060d2c1998cd71e36430a087c13b004e043c8484d3f88c604a47b284ba875313d452e83a8928b0e2c4a24d01a382120c8cf4cf39536298c6ba8a7a952b080454a4ced94ba358262ecc5d244234fa62ec183031e317263ac67b18e933969318d9e98d345446134be797ce061c69f4c2786c2309c634819119ed2fce0c18cec97770dc432e848e8943343c6a881871b8d11fe342847f08f24a64250417f97762f5c0bf8bf28e3b36ac66f8c910e3a374263cc4f5238d1a6e52e869a971f169c7884b658bd2455c3064ad39e5a38c2563c567255512862508b8e91cf34a47a3467d8cfa440a230c67b08c111a634491c482972b1c0a543d387a6013c23443a998f2239c6a3414b829635040a28ce4874b0ea46808de3074a37521d4c3a70751237e5b288df19e529765698d9714b933ce6ad8149029a33ca1d4c3a107523762680c3a30756375a64fc0430082327a5f0cc9917c1332e6c88dbb04b2332a631c3a700ad30160768c6291cf0614680469b8d36352210dd0890436174c602469b97ca340a126c1d50b8609322c6cba111ce1ecc2c6869a94bf0c9c52f47d9866e1f6491e4e3f8bc2089475548878636221a71dc6590d2d1e3e579832714c5162e2c5845f0f1d297618f8a5c9be717847464d99a03e38c4203458b8b163b62569cd971b322b4a6cbc321062e0c9453940079b2e36e467080071a61299e6f987df064a299a3acc40b0eb138c6059925f0169389e233907c9513008c5444ca98bd241cc654842e9c3714c42ee92569c2f00ac1c84e15814a46ba360c64b0ca62b8230dc225078e186c30e86211c02489a30dc3c71c3a472c3bd861b0f6d185630a86c096c7171c71082250f8e1efc5b191b29bf3171c3db4df58cf237d2201c4530b9e100a6f9caf706422a7a56fcadf06422a0a3d1c64b15ea194c5b94713845246743898ea71c961e8a2ccc3c50b3a0c6c2cc4ddfa38e42cc6174af9878e0f1457c430182de0f1418085998c2a16626dacd5f18f606046a44d9f9922371c0c88d0e9b330c5c18d8a649b2b18dc24743818b020e0233fc64b0cfd363e332866d1619362e3e2917f0699227e332889e8b33188430d86230b31362617383329b073f643c990029af71994807474d810621543a64d798efa1f248014bcf86660d222cdc16f0b3616342744a898ba62f3a2cdc68f0f7e3a9c0b784e909ce166c3128a888b3316642754d758ca62e2a6b9d0bb251135b605191c0979f0dc432e918c8eb303543ac902a8427084c16d41d183a2320a3d0c28f0c9e1662206c287081a1e840f285710b3e2f3a244c6350911339e3368ce687db19e40fa91fa87d704640ca4381870246d204ac0b5015e348c1f683eb0b9e02541ff4d679e5a465a6b2c2c904dd358e3af8f1a976b2ed45f04d619a06357c0bf8d488b17162c34948b39166354a686cd0d1b8d357623c8dc687a3095c12c8d8a86bb0f441ae4d579f2e48e2631c3fd18c535566e88d2f1b6e36ac4428d509a97033c81b4d41958e052c6794d3383fe08246c646db98460d7c36d44898c5a190c3208488915b22b46b84d298b0e16140414ca1994235c2625c089011a312a5cdc08d03524a8a572cae5173532e624583b51f4132b61dc88b6988b03640698c44947b32b40ce8a3c995b352c0d18cac97670a1c8a940b18162008c8ae4b879a7e32e40d48d6a962b374c0d08d3095cb2e1c18a8323141529865728a611a51189e0488626951705bc6a34a6195ca0c941938a6094d734cc5458327063e29aa545ca8b06362c520cfc19f1766359a69dc33b19d134e62b882609a6f0b9c8fe800c9a6726ac89c89369a53257c191893695cb2a2c4d5832115c92b3e5678d2906463c22567cae5159e0c745304d2995160c5458a4d2381de430c7c3847a9a4337ac69784971bbd14de06f85369a3f40f470f4d1d8896113c7364d1b8a0237ba68cc4970e49345e4bc8967062a24fa68acdc71ade063c6484d0d9ade06346874d078c5244c2682c8e9126933fe4df87df128129b6077903e8573198415c470594da1c1267ecd1319f30ce419d869c9967171c6594cf58b7643bc93f4cef85de0bb40414a5d864e2972675c31d0646255a674c64b1fd5098633282610d01339e2df90a899c7115422880828afb081c2be4777878e1ddc913436386c614fa66eccb70356347a661c5a50b5a1832626c5e9088a330c78d442fa0e602cc8618095085d062e6888c930316)) (q (ReplayFast.packedGroup 6 0x387c0bc401386b6004c31a85b10b66190c05082e70ebe3abc16a45398a7218d4321875f068a0b5a38fc53909de407a366c53906861d7a29cc5390d9a10141ad875f0caa10b229cc5350c6a190c2d085391daa0712366c7130a0e14ac39084050ebe195419f87110e463c1459086cd02a63fd424a84af0e3e308c01b8c3317fa4afc60647238e4210143af833f0a561b342d885b300260284073872324e20322390c4ef0e411d7e2d485a10c191c862d485a123bd09166118533183630fc5ca824517f91c7e38f8eaf18011006611835f0b621684200898114d62e12388c71118162fa238fc04700822e9a389cc2307420e8c615471182a2053c5ef4709943e3afc50846e399322f845be818917991b2618d87128c67024c0878ef48c030094888400d9ce600341698679239d17ee0bc903d1c490ec6087809307620a1c69b82e70b96198469b800d226a0b4c33c87108b570c6c1938a0a897b1e4c25e442d85ce0032087c10f0a6a16a421685ab104205547088fa31e5603c423f41258b52168409286088b6f01b40358ac28b6b19943e545ab8126043c31a9134885b043c41785a90b4218241a68125977a1832087c0930546049408785ab0b6a1a1c1a18341109e2f5c6108c09181e22145e588210dc6140c07280f3095e10b2220d2b309750b061488e7305820b4a087c12501260d0408784318cf60ae42548e72821f049428085ed0682024c7d18fd3021e2022210c5e708fd043e33a810e87ff0a94364423d990e360411e8da085c343b482a8430852f10842f4841d227a1832139c4b109521ffa0cfcdcd0a12373a0bfc07b0b1104960bf8845033e0a5c61b80930906049c23c81250d0e18cc2da85a30566456c1709129069a42b48fd8b6f08822334839827285c3102437184950c7a18cc25d8425175d0a5e049817f033e0a5c41c8809228a140a0cfc84501260cc40cf919719490b462fd8600833f024c168817f85c205fc343872102fe0b8404980b500ee2c64404417f81260cac0bc817f033d0b0633c91a905810fe62e585cf209a1c2430743b1963e024a14bc5af0b6e169c049871f0ebe0a5c168c2b306990a5e38f8f8700ee024c14b8b190126202414bc2970e3e3e1c03b85af0b6e169c8dc8d2320e61d7c049832b0cc20ec41fc8761219e16e42d785b70b4e0a4415c82d1058209bc67a43f98b5e16dc2d391b90cc244d431b83f8876301dc2dc85af076210b48ad42978e3e3e1c03b8093052e2c64049871f10120a5e2d385af0b6e348c2dc91b907fe3e1c033907321de024c3308503085a3a8414b8e5f0a0121168b080928e3f16dc049884505c220e440442e181260cac6c8427f841209fc38f82e0908b16dc049819f8d621402049c093033e16cc3218011062241cc31a85a90c8614d429c92b922aa1afc0e247af9a66273a2bdc32113f112265c381a3033a32ba049c57b033e1ebc244801101263a8a3d7c011033e1224059457b802215ec2448fee8e43179c2e78d230ebe1832059d1db01651abe24f92388af70044344819f0912366428185cf0bd2358a244c19f214246248aa8f1b0a05084e2428f58833f4284008819f04263812228c5cb2319084e0cf8011042638447d18343068208cc7738ea30d3621cc5c7421380220cb41098489067e1142244c011033e08cc1a68289050e24141ad869a88a3140c78d84f48427067c61741c584260b5a04fc09f02ed067e0cf86430b660044184832d0d120714150c4f50db616a431a83d70d5e308c28185010812106424a90d918510716150926303890a862bd8488833f00440cf8451054221121a7cadf064a297a150d16d1d5a3c7434486730e42173c3d7914b0a0600b41e58893054241dc1a748458022067c228916d1d5a3c7434486730e42173c8a5802d05420c242dc834b17660d3c3d7c5cf0bda45040af88a6869f140c280844523820d3c91c47219c1e13d238ec325064e270a34dc2d3217207da2becb8f1c3d11460cf8ce5033e34521a7c4811cbd067e0088305065a1a240cf845109e9067e850819f06863e8c708834f22b21ccc83b9137084e37dc23f434f833e0d041a18fa311aa45b441081db14860d3a0cfc011060a0cb418981690d1215f41ad81071cc242cc339901302ee027c8a585cf09ea067c34d834d1f8e496a34dca13147e35d44f8457d80220c141968689114e451463c45539ac22f9c5f98cf6821f0554087447f8c1e418c30643fd8046076a1a7cc7f0e39009e37388e2802305e41a78011068a0cfc22a834f00220cfc1a280ed07fa1a1c0139173016a3e1c0bc8a5d176a11468a288a6804f0d6c7af8027021221121fec34f01da004419f834502f2140c0578f87016a008c00d80211ebe2e8c1fe84510d0a3ce4316887888a305e467643a982de2822008c34f05120a2c008845108fe0d0c41092b30752173c453919f088a48ac8e086db0aa6140437185ed02bd154e3c18473128911fe0bc8011120a1146339834f051602bc05a85cf08a20d0c23f86851ab61a6223fc34314ba30741a1828b015e02d42e78c1b21dd114614580b50b9e02bc339834906661a1441790ee80230d3c143828906b6004419990a10aa6140c231846108fe25120afd1c107961ebc6264011869e0a2c28b86730d360d6c05780b520e62b4c01180210b9e0ccc52e915d0252327c03f813d02be) (ReplayFast.packedGroup 6 0x1f5c0d886651fc210fc18d842b14b510fe1898ab108570a1c90d41b196460c6c54d40ff82da14cc3bd87790efe1d4c3818ee90f862c8c5878b01163629cc6c7845f014a4994297864d0f5a49b40c98195036206bc07f811f0dd210fa1d2c42b074a124a24ec2e71531124e15684930c963e3c705859b1401124e5228a1900b628ca215c327063e29a47c78a70874b0e9480880b500ee04ec12a43a58b2224120e5c1cb16922a7c59383058d9209e458f41cb83c6072c3df8ea70b52096e202845f146d072e78c81cb0baa172459f41e3864e29d2054c5cb2036435c32e8d350aaa3b542c2820f10aa02a40f0ca5d06660782054c1270152123a0f0c5531c6236d20e5c68f1e32192c5b5414b82960e940e281cb0297052c0e2852b0a0a10248b691891faa07840f18a1b148e28d44ea89f9014a170422f81d50ea2317c3858c7083c705a40e2852b0a0a17a40f1830504b6183c1a685711cc2124c21582711bea079424e877b0a6713a467883c5166912763c687950aba2bbc5b38fe5152d10ae2b881691d260cec5608aa514b610ac562449396b62db454f8af7085733c48458fe484b7078c8b681e102d214ac28285e917660a1c144833f04b61a6c095917b021a2e241ba8e9306762b2c560866508be1274678425b96922db454f8af7159a0f140ea80a522e2310c12d8c6c83c714ac282857d05160a1c1448e1f0f36169c3f788531e1d052e0e2852b0a0a052c0f185391c0a0c4c24982ad085607140f181cb83963812249c5331439078e0a581c50a5614140b4916d23123f540f081e3055a124c18986350857183c69a834d0ae216f416e842b0f8e1f143c6878b22be274c5228fe513ed18d60008305062614ac0b481e322da07143448505050e0a2419f869b021a21e42de8ecb0855124e58289d3143229145c889f683c7287453387a317150716344852b0a0a07148b68ead0c81052e0a58e0503c60e965c78ea283c707140e5c52b0a0a0a2c1438289067e46440f182991d461a6c2d387ef22f63c3c167848f0c520b520e2c0010d1214ac28285e90b96435c32e90b50aaa3f540e588e10c6a16ea0a5c52b0a0a17a40b491891faa190c189830502960a1c76a82710c1e02741a685bd03ca15c472d8e61091e1924366868f0f8e1e542ae8df517163d34598414b8a561414344916d1d5a19043218303062605a420485070d060e943078d3516820d3411085bd1ca23984177814b038a0e0433c8083092603dc04b90131cb641f432486db06761b8a36dcc7d19020e8c36d41c5a55607140549124874b0004182831322da05a4344840917660a2419f8b210d3645ec08688df013e21e416885bd074a1b6c19d8aa10dc72e2c7a68ab48db72ec46408ce90ed91a0e0008305062614ac28286890f461b34144833f0d36043434188788d9b34d4341c5bd0cab1a3c3df8ea70b51190e1a4834b1ca22ecc41f4641800217a42e5901b21ae19748c68297222240b45c4463ba05a05da31ac5b9062114ce29986530ca22baa316ca670a673d542998b8a8c2b262c7c7897e8b6f192c4c58f41134516ce30b86148b6305b4678846f09d20f1459445a982da33c423784e9078a2cbc27b8b368b43279419b86f28b2345ec2c8459794a628747a18a368b2320fc5ed8569820e404a29cd02d065617ec860453582da2322299c16d146d12fe4c4926f134112ae3de800101ce329a215cf711e3227ca202cee51439031e2d380c68803465c48243fb92ee0cdc4a8430f8cca3fca156c6650cda28ca141c6650d01092e1258a3d1a7a06a465b424b947a35a2122c8b918e9077e2f087d88223355c21540a98c6e0442020c0410151074e2c88596817b034405e417d83920a0a092c6890d0501761ce884c80270fec5d14001986a00040338069002601740ef40138002019c00d801308f202bc5bb40138002004c0e98067003602bc0be812483bf000495685b7009e0134025853518662f245ff8a6f1851074e2db804f009618d432085330a6a12fc81885691196230c4638573187105f6009800100d2019c035806d0b66190c08786e3061205f2092d2ad0b6e013c02585330a6a1fcc3fe87f70ff215cc5e34013800216dc027804d009618d43208535002612fc092851d0ad24b12092c001002614ac23c84ef17c62dda009c513000201b466840019876074c092801300024a7c32a824482b303d41254013824a004c087800102b20cfc23c865518460d7c29987e317f626ba0acc1df02b20a86196817884970eec437415983a6049494f86350c760a2414384051082056479e885883bf074c94f80130541074e9608001824a18d43218001068a2c9416a4001824a168431680011c262edc1d98605177e1c4c00985b30c861cac20284ab061e29ac60a8c1317a2074c371840083a7465c83983d7174a22ec3ac4001824a18142998bbf0026308c1af810f0686195439589a50002359c279893713020ab40ea833112bd0006092801306862efc08786050a661cac202833f0e222694189857104f2308c25589ab0b7e3c643e3878d0e2e45e449b81d303be092c0008c2c83bf14cc4d285bf08d616541128229225a252c4b8900503bd0496092929a8957004c25586db09e9004e00985131875004e00985a90b4214e45df86068a73004c2d485a120c1004e2d9871f0a721b3420280130143))))) (q (q (q (ReplayFast.packedGroup 6 0x26244d0897908be3b943be87d723d6254c1d6828706d20dac5c7860f069a41c487944018fda25da0f1c0090166078a17dc5e107f1078e000848108e6408c17781e3131226841e2845f1dca1dec3be878d05f50fe6773832e85f70d7c7ea893f12ce17242a189b106d6406c1d689b7065e2b2429882fa83c70bbc1878fd50362192c0f187b30fa21a8c2f0832f050e183c8c0834c8363261c4cf89650362136a0f1c7c1079e078c7d3861485df268c4df898b1e8626f20e2c5a70b5e181a059d0a1016504d60b7859882231c742bd89d4816714ac08880090166120c2a98401163e0cca059c0090222120c0598904822300040bc8009090211cc8118ead038a14148b6884f0222406c09a414b8002052a09ac0010bd20dac2e590d706de0eb414b8d350b0e21540fb8b8905de04d416941119d5a421c3078bb302210e960b6830507f233cc2e3840d074a2caa1fccaa31aea2ada1d6c28707f23b520f0c3250f1d07161d6839120360dca0cacf3f1dd903fe19381e0801342842958009032a13dc0e289bf131226ec49389950cca0b3c07f8978859f05c4588881681ff249c344893f0b9210344a985eb1dce08bc143929101fe404c3078271020e0434167862f1e4107160e28321070300041c0840519d233f41438ed50696168c5f641c58702071421f8eb712f910fe21f86650c96382c7a487bf1bf61a8c2f08e9123560cba21fc925132624f494789af0ca210344a88ee71f6205a40d88b8a881b177c19d861a838b262c4cb89bd0c96250494781c512aa3b9c7d881690fbe2e2a0e2c9b31282178c112823f0a7225a20cac009032a26241e289a108be13943be87d7137e0c3c0e2897923d6254c143834d1b120d2a0e2c9a108be13943be87d70ef61e344df830f124e3f844a9893f038a3f5414389b112ce0fee387860e832b00240ca834e848f091c1fd83018c960c047ec87d10f823d2430a43fb861e267c0f1899308be1dec8e5879507f6103414389b508572e3c838434f86420c3c1c0834f050e183c2b884050c96362c3464405924a25dc3d4893c869f33f4674834e8703171c2e28930869f267c492897712a205c441b4321925226f44c5897b128205c4325831d17150c064c68f4312f9091e2db89bc832b00240ca41af916a0cba0cac505038a3f540ca8313035e0d241a5828b070233ba0d8c93d064625920d7c5e91c3e38141a585a70b723ab45d9929d1e1d06564c181b1032a1efc75381e3225a17842ec832f116a06ba0f1c9871de6267a0e5cceb125e0c6449641b1931626cc02d89a2835f26747798984832b3c64347865312c102a675f89fe801302a429584f7001206540d781b113aa16ac190853913f106c619389c71d7e27220d7ca55064e275a0cac195035e28a44ea8a1b0bbe06c44f482871daa183c2e58571148e14bc2ce8a0b23423b9c4fc81691fca422c23741b1878617242ef8301141614e494789f922e2291a0d7c1af0cca192c6c18e0b1392283c7488ee50b8e0f142cd81690c4238fc4ff8ee713b906be4e98a19144e171c2ef81af1daa172c522852f0ca216745c591ab141106be2ef83c313ce0c045048539251e27dc8b88a44832b28ac52a8a53143a192c1e385c50d1e2e2c3e387bf02d214d475384050c423b9c4f587b713ad002629584f703c6002423181af036219940ca831302da11bc3be87d7102e3f841a5828714b62ac4190853915490656541834f032a0c6c7d88b088363000454d81b106421a243588af2835f0c140008325063e0c9c5408a710f1e05b42378fb10ffe1df452c8663240106565968abd02da0f147e08fe08013072c123866500122cb453e816d08de177c716877b0efa2c043c687d71fc22ae46be928f1bea2b6c59e91ed1685002621f83c30bbe05b42378e4d0ef61dfc3be878d0ea61c5c3ca87030fae3f8400482871daa167c307834d0b96079416785710aba06bc0528195023210ac79041af94e637d454b400994b62ac44358867014a17246be928f07c2064c5528ac5035e0754004443f950605b41e280a509d21dfc3be87031dd21f5c0ca87c31fc204645848abd1e420a1c2f5822f04e21974307834d059e10ae164862e848f000454d8b45169e240447e816d078e11bc05285c90ef61dfc3c687530e2e1c0c77483e103261f0c0d78b230d121ac49478af3048e2da2004c0091fc9072e0e583058cca192c70591748397000423181cb165629ec0b6869508de1f0c3be8aff0f922d74324902283970c1476a825102da1a546ba87c3039a3ec40e54305874a0c1419d83eb82da2e2c30b861323950c1652c816d060a11ba1d2c5c515022aec0b683c50bc208942d98b8a83c714ac1d284f714ce078c5a88b49153e0f0c2e485a917721dec7d884cb159a46c45b841e380021984231902303c50e9627b83a507d62d445a48a9f121224341e185c90b5205b4052877b0efe1e343a987170e060f840ca8193023206bc79086610cba2bdc5b6824783aa3f9493980098012091a1f5c64b07d6171432a43eb94fe4a942d443a5953a2dcc5a385a902da0c165c580a50efe192438183eb1e41078618f89c483971274557414b84aa1d841a640ff800245b42e5865d231a452c31d40a9829605e429585050152078429585050812141c81681cb074a03fc50d89d5060a282a07fc2a302da03fc29983130efa) (q (ReplayFast.packedGroup 6 0x14446d6465f99f610ec6ac80df004a36ac26083a720e60c04663804f1b4a212468c459b874e1eea2a4c2b52175020604081f9071a0d4453c443b9b5609b628a8dac83f70f5c1ed910f18ed07be20c8f7c818b06b41a5402597de36b43818da90e12350c01285091b4e456406240258e0636a40128495095e369409d8cfb006607ec1ce8047028e07bc02b41fb81be035c0688da718ee1e5c66341ef804a12a43858c0903de366c3d7820d054a36bc1628137087d07be60485a9059219846c681fb040235dc6d78549129904ee60485b680ff03f48684025804a369c062841d1e7a3f4c282402d86aa2f4a012c70b02761c0c016802500fe031666381a31b4101fe6d483a70a12037c0ab8d9b22f633ec019807700fa01fc0a38c090186031420484251b4a37dc02381ef04da166c21d820d054a36bc2a385888877037c67d803308763c041eb901117d507be6d287af0f5500b6385813b00ee012c6d0819d0346350c66380970cbe3da40f7802c8e1704346a18709833a3682381cda1033a161e6a190df1b59051e604814f029a05040a38da91b3634942c38cfa8dd341cc66343fd98de0a8c1fe80ae855303ec16c82a9229d1b8e15488988db7088442946d1837e06f404146cd8de605bc0b889228d931134917449d8b9e17a478d849d1e6502f60d18257017917c62fb85f11cf91ac60d58e3d21d5072e52e81ca89bf137c26e88548d3f05c41e38e528d3b0c0429346358c6a465a004c5150a220022124c5c70b461c64124468f862a0f62341c57f1d3a42ec893446d88da1a0c8478b348d071a3c3418675166d1a3e3418f0d166d1a0e4bf868314ee171c5088b330c964a4c3474683864e29da331d2911daa105c29c4647863e1a541148bab05fe1df47e5446d92fe191c59a8a1109ea05b43318afb02f211b40878d4e8cc7191c27a8def12fe35f40494655851e08a493e46499fba16dc40446479666191c59b8fcf15ae28447078afb199e29da323c97f1006024c8284643866a0cec4bd441b850e3b546fb907103ea08c420d826e83e721d40f945378efa1b0c3b38cf10a1a142c29b8ec68c83188492b432f92a21a7449590a112aa0cbc30d89531f9e250c67e8ca28c573804934461b8d3a42844aa82951225184626084c8801b0b9c00645a38b8e1a3a2c2c30f134619a44de41e183c2313a246c62b0c7a123229ac4ef0796100c27783cb0b9e17a43ce8d35214603b434f84df037a2292236c31f1515072e0e58d16817f035420580be88a30c04269822c8867192c7b3442b82f2354c202cc170a6a25ea116c22d20a20f7e2888300873332846a94247850e10aa116c3010a3a1444277847708ea11e423684dd09be2154308840509be137442a8179045a2d944598246845b137c26e885519861844345901107320f7c69a92770b4608b403c8589069623bc199422d81061144219822c88a333bc2c280c2880b3f542029191069a114433c90f2873305e41cc82468b0b21741a644bfa0e63a4a22cc2071afd10062ef861a87bf172c86b8d350b0a21521d4c60d086a0f7a1b5c5310bba1b42180c4f100110b3e0b683a8815331a42a94009801202a4289905083c345ec46841b181d23d3a054c0a9036226fc00484ef08b2115c226899503c226ec3328927059e0dac4bc41e1889a26542ef84be836313bc0d880a90012144c0f0845908ae33bc5e78c3d0b3d07860f0844d06022494187840083c305e4494897b02e2354a0d8c0a90012116422b836b089a10d40f083011afa06c20f0c98b1252265c4d18ef30ef61df43aa87c91f4a485417740a989de078405480090a2605e46a9829782da05bc505400180020a5a139c00104e510c6000843085a30004168415f8002057a109c001042518ee0008d088437000410d4469800211a231ac00118090256000809485630004158462f8002348a15cc001057118b60008c608c2b000487f46078002295a2f1c00117b116ee00091b88b7300044ba45b7800220e22d9c001240516c600087e68b5300043b0459f80021ac22cec0011075166e000876a8b330004419459780022bf22c8c0010e290dee000837a8b0f0004414457d800222022bdc0011291155600088788a7300048e445338002452a295c00121c9026e000809a89b700048a2449d800243ba132c00104c9124e000904a89030004895447b80023f1a239c00120e910fe00090be880b0004714405580020152053c001014d0fae000847a87c300043d343ad8002397a1d2c0010b750da6000864683c302a4004845708b2144c1b5843519de07841a686050f6907865a28b5711622a6a054c4ef0012144c21a81e102f20da41d683e1074a05bc05489fc87c305b41828d3d0eae2bfc57c8b070b8a13a42ef877b0ea61d541f08411031e068c1f543ad8012144c0f08535074b05e46a941e180120da40f0845908ae0daa1c0c2f105e621d20f0c43507020784384845f1f1e286493689d283c30c1422c84571afa33bc0f0834d050e0e921c0c5970b621df43e48d7d0f462d743168a7e86d70a64677867b069a0b5416b813716dd0da6226800989de00221a7c5c71c7d0c8613b832e85df2504710896883c70c4c70240b385ba079433d8bc28013428405981e3001214ac27b82ef070226ec4bc8995124e199416742ef864226fa004c1e3001202cc177830f069e) (ReplayFast.packedGroup 6 0x24dc4b882291e5a26041e2818f117e3ea4715418fa14226b419c857b12e106363bd87d51c69060e23181478cf60da209dc4690b6504ce231923082371a142e68554818b31540f040459e1a0a1c9258dff012618cc33882f105e638447958420808301048508a40808327340228a0308d6031451f811b147201044f0891f064e192c2d187c70f1a1a2413b8a3b0bb247b467389f10b3e28b2020ca39139a247c193864b0b461f1c34485e1008227c41958fdd0b6e34da08dc9cd123e031451f832708d6171c08d91f513c1046e4e6891f018a28fc193846b0c96168c3e38795008a280c2e585390bd608bc9488287082e09c430591c303ca15c42ae8a3a818b01147078a02808308942e3891f064e08fc0208a12808b011451f846b0c960bd433288bf1f6d011679685cd0d0a2734509891f014a0c6c17a8179117e04d42eb85bb18ae043c62d40418a5e08943c687172366150c1268a2106be35b2012c9a90239005e0228f60801f00946ac80171a4a009c0078d43034e3682007cdad1b5600946ac80171a4a009c00791590081003e0128d59002e349408d8cfb027e003c0bc80c51b4a369c1cd813301ca41cc89b9077241a31dc2138fb1045e366c5ee8271055242ec6bb4133804a356400b8d250082009a08dc0c51b4a00946ac80171a4a4abc2b4848308f2369c6d18da9109207ec5c140c5804e00946ac80171a4a1ccc020ccc703563682013c0251ab2005c69280c51b520514021800f004e33ec0ad8c6b0a2e3cac63b80cd01ca369c0188cc7074e01046ce83411b36046c93181291a8600a407c8d4b107a19f420488490dea36bc1c787af0fd5046e15182b707fd010600780251ab2009c67d8c6b18ee0c4c02081891cca350a020c00f004a35640138cfb18d631dc28b80e5198e021c0628da902b63cac6d383a70062005c6928145123e09040208dab02360ad46cd87af041a071c6d7813b0dba1b4c384411b804a3564007815b1f46225a013c0251ab2003c0628da9002e34940998d9d004e31dc0c8891f0482046c15182a71b36483472c80cd01ca331c04386b12176363208dc11b098a2492013c1331b3a00946ac800f002e34946a38d9b01f620f401386f0826700946ac80171a4a03ec019800f1f4603146d483411b3619f441e88b91b5e1bdc37886f50e521b9c8658d77026601dc1fe80251ab2003c1a08017018a36a469280fb1b3619f46d7883d0dee1ca48658d771c223e8c6048c770306369c0c68147198d06360128d59002e349407d8d9b1b4220f437a86e10232021c06786b11002363412881c7041e17e42b2856f058215b20c1c0251ab20d0400b8d9b1a4a03ec6d0883d0dee1ca48658d770dea1b8437886e70e7203146d4867d1b5e00cc0a28043074e036c76f87af038e04ec66390431a8641dc128833d05ea05e209dc08721d220046d28251158d04ce37080251ab2003c7088fa3002e34940628da9028a010c79581c121b6369c06680e518ee0e9c6638edf010e43a440087af1b4a09440e38ac6818b00946ac80171a4a003c0b18dab018a366c79581c11b4e03940758cc718ee11e467d80fb107a1bd43709101031a36b2062c00f004a35646d5847919f6058c00b8d251c22351c1a08c771b3a064454740259b5604cc69280c5004a36a2099c0c51b5204cc2c3402588f233ec09d8c7701ae060c01281b4827741cc6d58cc70266350c0628da922a2369c6d6813b031b003c2049147109104ee0998d4322a2369c0628da9001e00946d684751b460e8486f8d2508f233ec0688c03092a127c3928da4826704ec06b80d1026504ee6d580c51b5211e409d4147830e36b209dccfb004a2e02099c6e918ed03160628183028e00940078c09027631dc06b818d123e16dc49284c51a4a04cc0a3802508e1063667d8313030636b4012800f123e2494262891d08c62a1469284b1031a314c83281011a8605e4316865909ce35e4493418d827631dc06b8183028e0094886413b83060094007891f0a1204ec6d341839b5a003c0c18c77031e0b1a0c1cdad001e06346a18183058d108e2b0842320b1063600788e519f6063416342f788e2093a0f4c3d703d106d638281b4859b12545ea42c7821e3672152c3b3158e159c70b41e986a20b0a0c3c41d0b21005e00780171b4e03cc410413ba53e36aa00bc00f104204ec67d81870682366c0a48da10862350c21a803302aa003c03d80e501d6144c6638c4b18ee005c0d4903b123e246c1eb83db0872368c020872d0bd20a942a68bf0830f10c46a18d9d1b420bdc1a3813b19f6061c70282c7059a055460481e908e612046d64431827633ec0aa800f256231dc41080e5198e10c46cd82c9068239646c6826f1b3a09640c8832e8863055400792b118ee20840728fa301b63dcc95d813b19f60b740018033181236b486f84311b5235dc152865f874e1b8a218c4311751144e20488491b5a44a42578f7e8a230ef445b400f801e36aa136c4631971003e00785111b51003e0078d2500961304136830088770434809400f9b56003c6d385131b59003e32f8da9074e1c0c663843b1ab200946d585070602013c6d28497001e1eea32fc65f08f236aa381c0490e06197a384d1090906368a381c43b1b5611e4180465f8876356406f8141004a141c67d865f17d606de38281b68cbf197c6d48dab0a23))) (q (q (ReplayFast.packedGroup 6 0x8fe8e88679214224a40e4832f1222063c49388e9122e08fc8f285cb2176154211fd0a1125224440e4832f031e249c474891723a2179411285e107021f1c38b89211cd6320c48a8323047e3c8c48c827924a507260c7892707021efc6fd90a11252072448d8fd91249072613081c912460b7c84c891c85bf063c49383810f7e3a9c7799225123109860e48923031e249c48885c7214224a475b891b209e21fc1bb4227831e249c84a83808393063c49383810f7e37ec8508eef1251063e8508929031e246c113832f1f9e245449286651fb21f5448882250d1e245c7a289210a5e170c8d9418f92223f3c48a81c9122e0a3c8508227031d07268508929044e0cbc2f089250cca1a8c3ea878d04c2248c2f78fcf1e8a248448a8ec50cf224440e481d51fca15c443d856b0832361a130cfcf1e8a2484492891523da2442113cfcf122a3b0c48b828f122208a418a90a11252423c0208925044e246c7ec87d10e5e0bfc0b487d30f16177c651864f0d0a17ac91482870ae200ec007826117420ef416f891d0b222e6c0a38ce0844f428484789290b9a48a41438cd70ae21cb420d844b0536248c54c8eef038205543ea822705a5057e6fb9183070e057a1c0c9250c963eec48843778ae22f02089c64b0b190046008811283bf00440ef436b8022137a1afc01107bd0d76008869c866b0044368411b8022046a004c01100110cb60088450863700441c041f3802207ca116c01104590c06008830082b300440ac4317802223b2172c01108c90b6e00888e6858f00443a642b7802234a2153c01124210a7e0088ce285370044677428d80222e7a092c011024909060088490846f00441e6400b8022002a0fdc0110d71076e008857c82eb00444a3415f802221da054c01110e9020e008886880db004442f406b80221e22034c01110a9019e0088082809f3e1c833404d8a6605da025c49d02bd012626286690a6d007e344859e803b02a4686401b82de191a000c0010a0100460ed81750036004428c851505360b9440940118022006c0ba82a703b6013c0248f13003e07ec42b801d10b5007e00d804f03b6012478981751026203c00ec35d0a464522008c01b00ce01a415381db2142013c024806b00da21c4469882500223c4c45e80bb058e090447d4011a14205d414f82a710e2076c008804d009214541ee834319960c9c425401b803a006c024804b02ee326c00f867b056d076e0348067038205d678e817506260904850801100d2019c024804b00d601b412a88251036207c2da880482eb3814146801f84824284008829f00d2019c035806d104a206c406881f0bb20c7c8f988048023004400f832d0d3218a43188efc803f4284481890f00920044948886d0bc2211c026801f009601ac411833b04820a6416d88b911ee18a433d82dd05ce233c44481db0cde193c3ea878d23da23ac69c91268023004442382a7002221b40ba82e7117105d614f801b11360c6c00e833302ea208c0b583351a890046153829f00d2019c00e801b003e012434285cd1f9e04a40ba80af046e4284120831706be203442886f306d6225405d8c49211e00421b5c225053e1e742f48891074a17241e0836b0efa38ba1afc29f06be2194403887110c219942ec8e2c86bf0a7c18d8377111a202c1af819e86ef0a7c18d8377120e207c47985e10cd639321bbc29f00d2019c035806d06ee227c4124377853e01a403380490096423c0e083b111a10c5e14f882d100a20d4421883110960c5c1afc5e10cca39321aec04f009637b47678de0867b19b48e942e5809e012c69042c7809e012444542c1844a386a15bc2991df90a9e026804923ed0a7e3ee829b8092012c78e8c9a851b012402582548483013c026822b8bca1e020e7c5c70456186a089c113053e05d20e6c5e10cdd067e0e78af3039a067c172846a833f067c0bc8ad113ee25940b5850703c3024c6a941cf839e428457a41cf92ca067c568831f039d067e0cf8aa312ca0784049905112ca27dc0498af503f70cec6e9419f9c1e2bcc4b281e113ee024c79a8af5033e1f441e7917483c307840fd8fd3154507ee4fb84fb15ba02ec3568ae10bda2bb41bb85db082507864b289f7039a2bd40b681e10f7e198c55181fb0fa20f3c703846f15b214d456e41fb9c1e2bcc4b289f71fc2184c5ae8a6283c327dc0b68ea711b2381c19d8ad9244a2a8a0e7ced3039d077e28a83de839f27dc2768ad1033f27dc7eb8eef154609dc576419181ca03c422785e900f201ec23f838b0f99052e2fb86be828f423c000407d833e35aa000c8a708c638ec3398001095a196434283ad08320dfc1c2849f095e0e2c2e6841f074a013c148807d039e21dc1188eb905a61a6419f8cd680fb13cc32c868506e6123c109807d0b1221ea000c4630cb21a140a386730b9a118c32c86390d32000470883431f4600ec39688730881000634285cd000238ec32c84fd052215ec0c8809302960a1c1978643036b35ac5e28d4c832313f431c828d0b9a13cc23186590d0a0a6c14e80930fba24a448b8925123224542aa8665078a193c0e98621036a06441188911031f0c540c741b58446118c25d8137087e3aec49185d91dde1f543cc85c91221064623a80930fba0d720c7c929122e077c19741839c1e060c850850102f223020c1c0410d0a15ec32c8183051a) (ReplayFast.packedGroup 6 0x2f9403fc0eb103901860308ccd002e36f41648d9304b20cbc1a2826e80c3005c072881d1b8d015e36c8dbe80a301440c740179abe005c1a48e511a9201441cf818e80a306746de40359b62081403f40179abe04141cf8495094612bc6e28dc1029e011c1ce80351a0600cc00b805718f60184028407f85ca35fa030cdc5073a011c6af814f1e4e01846af8dc51e4e36c4681814f001e0534104874f22b21bac8218d4880c336c468180331b8a18146e591e1041a3ff202bc0171b6200d46818033094637142578dc1073a011c6af814f092a04141cf80571e4e1e5c6e38ccd22a2352407e819b175a367430291e11e15015e6e2839d1abe053c24a8f02802f005c02b8c951a91015e02b80351a06128c6e284af1b820e7424a839f00fd015e60e85a90cc2005c01a84a31b8a12bc6e0839d008e357c0a78105073e3c9c3cb8dc7199a0fcc8a88d49011a015c1b6800e80af055c07781fb1b96340c05882bf1afd005e63d84a3073e0184793801700ae36f200bc157006a340c01984a31b8a12bc6e0839d1abe053c082839f22b236f41648ccd1b26068c04390eb017a1b7c6ce80170106372a030c39f0946371c180818280af357c6a4819d031d01460308056806b12c42548d5f020a307401a80510b5212146e34035983a00d46bf82b106b5041606f80d701a2370c63d8797199901466d884a31b8a12bc6e0839d008e357c0a78495073e041402b8f271b7a357c0a780570a0e36c460e80511dc2372c0d183bd059504160a98105183a07fc10682051b26372c6bf82c50b610e7e60e85b70aa6325461343878546024a1bec3a7022e2f4c6e1414d999a357c6d8814d001e021c1b6c0bd1b7901960a284971b7e372c1cf803100860db46ce83fd0c7e1dbc39f873b0e920df440a85570ab215dc2048d93070e01921fec0431b9636fc24b814506da3674260839f00620ff43a48769099e47842bc86bb01ae0d146af43fd86da36741cf803106fa20542ab85590ae615d42048d931ffa0e1e81780cf19990db61cf803101b2082c36386bb1ffa1d043a4863f0ae60df209ec13d0286019c1768db086ab03448398ccc85cb36c40ff820d1b26152c6e542dd808e000c8228dc085b7307406d80cf1b860b2e0c38ccc851b151c46d4117873a0e8c6e083551b7d029e6e582cb058a307424980a708e6119c08b410b82160a341a28db08217002c6e280f1058a085c60e815b020a041c0858f850106349c6a4907d1b82370c1338497199a326c36a428d85ba0084014828d217502be2908dc680ef2d34821406d879619741b88f471d920b6c036863d091e47042228ca920e60db491c80af093e1802036c06d00ee0dc48e08f8709b5075e2e9865d06e242d40eb8e2280db174c32e8371216a388c03681d791c2136a056c2ef137d01b61b885d31e8e197485a82e5237e41cc16d8e230796075c056807b077e0ecc7c38bbb0e7a01b431b91fa815b0dc42e98f470cba42d417291bf05b602b2172c3bd088e019a056cec900ce02b4172836d8ba646fc83983cb04ea1abc65442db8ba619741b890b506da47041c382db17ee1cb21c3c077024e2a24057437b849e417c24b837c85f316dc1bd84b88307060c85089ac830701040c1838705f225c423583fd06760cbc6be8277126e29842da89a687fb11ac1fe895f1ffe0e1c3e887c11c4224da1fec2f91afa25c217cc041067211ac7ff804106720e1c3e8872f0f820be449b406d9d72389c03643df86ea13221eec4ed031d08e62e98238879b26547f389b6870f060c4d5434f8c960e1c5d08571069e19a4262868d076314dc3e443878c961ecc1e787c11f321c6a1a7c5c50b7e262c7a389b282bf057c85089a2835f1784197415f869e24d44b789a1063a073c0af9225035e267a0afc9a112de11b41e6899b0a5e19441c3832f126a0a1c114831d0b461f1c91a898d0f8a1e2c4cf830f076217644ce90710462057a1e6c3cd0bc2176419791bb13390f364b7899f126a0ec62e2831d22590d3e4cf908f035f06bc1a78f2d08d90d3e1a7896f070b1f3c0c7434f9c1e06be33289a10c963a047db862109c605a40c7817112de06bc236834f131a078c65a434f8b9e08e4197834f126906be332864b1f6e063c0b8896f070a06bc4c643879a0a25ba0d7ce0f13423a6c7779269133a17840d7438593320f142ef928d1142063421b87550822066c0c743818a420c02124ccbd09b609e411182488203040407e84ea86ef48742948c9714da313a16fc2d31ee60b5211cc3cb0b3106ce11c91ac816b0cbc05a8aab08be2abc1c28aad098a1dd44ed40b587020ddc55880b5211e2ab205ac37715620cbc28381b315521a147e7809313b61dc47b78191016a145c0bc8cda83670ddc5588385155a0e1c16f832f0366276a16fcaaf1fb21f5c3618e4505bd0e1e1bb8e3b15610e161bb908f15610dde1bb8381a1422aca1bbcaaf065e0c144ed42df89e62a9a15fc20716fd0a46148866122f60afc30a41f38cf60ae203cc2e723f60b4c33d917a807f00fc2f282c700f207ca01fc5e508ae00fa130d1d70c4a0ce47d9423f971e0c5c94a4227a1262e820e8d0a113150726327866516c1063e8508929031e089c491418f83920cbc0c789271222171c1c087bf1bf61f1c3c690a1125208fc2b8857f124a24843258d7b1fca150468981d11229)) (q (ReplayFast.packedGroup 6 0x1d40bc850109fe17cc3cf82751f0d017600b8d27007a340c6a4805d011a357a02ecd49007a340c0b1805d00d64ac45f2405d802e0174693408f834236f2046c5531521021e0198cc91dbe024c375911480eb005c693803d1a0603ec09f8495093e04bc6e086f5073602fa028c051256a357a028c0751a920144014cd49007a340c01484a080eb00f403a92b50039020e00b8d27007a323c6814075a56a01d424a803d1a06005c6938a85002e2d4c8ac8dc880eb00f403a83bb20a6007203acdc922b2005c95b8b5300d700f4681801719aa349a032c3bd00c900f601e80751b864abc6e44059802e349c02c805d834e36f202cc0171a4e040c01e80751b8603cc02c805d077604f4096405d807a01d46e180f300ba056c00b8d271b8a093c6e48dc10a360ebc1c9841908b6173c1634059810e1bc400b8d27028a0164666806b1b7e0e8c37c87730e82040c03a8dc301060ef41d78dcb1b82125c1bd863f0ae6133a041c0171a4e051402c8ccd00d636fc1d1808d006e1bd401e80751b8603cc0ad804300ce020c0fc8ede811b01d46e180af0079020e041907318f5020e16d8dc880d701d46e1803d183a0ed46e4851b030d016600b8d27020600f403a8dc3011a023c02c80cf01a631ec6ce806b1b7e0fc480f406b80ea370c01e815b0106372c37b87290de2005c69380a71b2602ac6e083af00d60b8c6d840ab8ab20dea053c03d00ea370c079815b002e349c0218c1d16de08441d78dc106a60dec35b8557038607dc134826307d6430a047c08d002e349c0a286f50dc21bc4081803d00ea370c079815b008639fc128808f1b3a020c6e590091afe085c03383b5075e36fc6e0803706a60dec54a86b70aae364c0e181f6811f005c69381450dc200f403a8dc301e6056c02190e71b2614446e583ab04163b743f58dbf11ae31ea03ac05d007a005c69380751a92023c06680f101ca03ac0078ccd18f606946ae8dc5028a0e9c0588409081637047be8dbf014e1bc437a86d30dc21fac055827b1cfd029e03a8d49011e00f40728ccd1aba371400b8d27028a029a058c01711fe349a053c103034a04b2047cdc7007a023c6e4408988b2372a03ac0750079017601e805d00eb498c08385fa80bb372401e80891a9202c46e08dc7095a129c00b8d27020601746df8d5d1b8a0e8c0a28495007a056c60e8213014e19841588075075a35fc37a86f9055e1dcc6d884cf05b247840668853043e0d1a058cd4900ba36fc1a980171a4e040c6ae8dc50746051424a803d014e01d43dd837b0de21bd437c87410e861dcc1618367102a133c1eb8573081210dc6e58dc301e6482a053c03d002e349c0d2851701ca3332044c5151b8d00f601e80879aba371201ec03d1b7e01762418dc6807b13046af8dc9020a00f400b8d2702820e8c0438d9d01da01740448db102ba029c36d81fb1b823c9c24b83531862444c6a483d7207d029e6e58207040235fc2a48d92811300f40768c1d041a08140ff8dcb1afe364c0e38e7b0b7239aa043cd5f01ba017410480871b610176260803d0162372402e8f27253e371a02ec0171a4e00dc02e80411b8244745a940878416080c0fe8d7f1b260ad40538f5e807b372400b8d271abe050463d80d71b8e11e42418dc51b7e0e8c06f8f27010e352422a8103033202f4044803d05ee370201ec00f072600f410581fd1b96159c6c9403d802e00f46934089817a371c23c80df1e4e37142418dbf0746357c63d80d70162372400b8d270282010c07a8089092e370420c83af0c0a0e34153845b1b960d446d883d7041a29e2044c0bd18f6021c6a480891abe005c6938199020611541bc86f10df605cc17a815e817b31ec0438d491abe005c693819908aa035c0a082cc810f371c23c80df1e4e120c6df8dc5090a31ec0588dc9002e349c6af8141183a041c2b48ccd16a6021c07184ff01de36f405e8d9d01ea18140328dc1075e0eb41f3845b0b9e17f423d83070b65038e00b8d27083244cc07140ef9b9202c431940e38812106488086cb1b81037e058801701be02c422a818281bf15a45a98040816337241af8dc680ff07bc6df405781be015c6e1406181ae0d5463d405781ae034402b8c7b199a110c8084057983a037406b80d11b3a31ec666901101c60fa41fa8264802f005c6e4404797ca3522014d29f17c9005e00b815500c236c407780b10052146424390d31a0603e40a491191b82011c02b8dc3073603f403f8c7b01d6208207ecdb103fe08241068205006a364c6ce8dcb1afe042c6df407f81b6332202bc4a3254100a600b802900ae31ec06780db01b233346e18d9d083a09ac28d8ff080af005c03f8dc68053371460e802918f616dc0778d491a0603f40308db102a202c402b8dc1008e0e746648209040a00d46ce8d7f1b7e218c29d802480af03bc6a480fd002e03ac0308db102a202c40aa911d06fa000c66481f9041a214c6e5402980c236c46e2815101de02c46a4801702aa015c6e084af06fa44a48bd802901f2340c5e98dc300ee0f6c6df82dd006a332202bc0611b6237140a8839d0062011c02b8edf0dd603bc6a48c1d208616dc681405781de352404480b100c236c400b81550412083401a8d9d1b96015c0418dc281df043468f817880c330742d4863100c202c40868179207a0c22058c017183a16dc6818d490942) (ReplayFast.packedGroup 6 0x42249044085810638ec4b340838fa21f047c58e9b12c2075c4ac40818c961f4c3e8878b0f823e9c21e404b8b9e012a03cc1bd037e003415b860e80ef0f5c32d8077035a020403b81ad00f230ba040d18915a6101a03fc22900c21b14126407780ee01e40528d511c1e007203cc2a120f501de1eb8cab1add00d6199803480eb03242f483e080d71a1c324406594ce33fa031c84f0b65005e213801680b3197402c4061862a195202ec1df09e9011e28e8380807b0d1c0068348802f039c2f1400d8686005c00680f1068a011c35a8d0700ba145c7ed803d0395017685b87270d3501661b782b70a9d015e506831914a9014619c833b0169011e0aa800d1fa100fe7c38094807b0d0c34c402782f21282006c0270686438400681cb002d00d60e58010805318a464e40278686387c2d38299061642dc14381bd068a0a2401f802723d20b52013cf730cf2463a006c3450686009c0148661050e06f4078842d00f2085c485820f038e137433c800d0b6e45ec31e8f790706077c25a40298cc239a43228b790a3e123a013c0f1037a009c0148b6f00f100a6013834306de10b47358078804f0d0c1a282bb043a07741b78334804b16ac4ea4019a0e6354400c8dd0803b05bc4554019980e30bc61b8c910312016400c82a3056616dc1a18d548033062402c803102b603941ad81290a2e34bc01080f906860d0402181a70186009c6db820901b2050c41e86f51dbe0e5c65d83348023004400b80611abd005e0088019007a307400b8ccd01aa033c0698dc318f6367400e88d7091500762fe8634802f41cc0088c7b01b6370c60e8dc9083a146c70885908023014428380171a4e00f468180fb027e007400c8dc5002e349c01284971b8212540088dc31b920e9c01e8d03027e00cc0218c1d0dd63b7c0148db1055207fc104820d1afe364c6ce8dcb038e159c5638423051a0e5413183a48053005c6938043007a340c019813f003237140088dc3074e1bac76f86e50dde009424b8dc1092a01446e48f27068a003c1058dcb00ba3362012c0171a4e00f46818c8b002e349c01e8d03027e03ec0288507003b015c6e440119b92004400b8d27007a340c0128b53003a3352012c0510a0e00d40128dc1075e00646e280171a4e00f468180fb027e010c60e80f308b60f5c014849509863df41c6839306b236fc1a885e5010229e41b280670e7605843768db1023e08341518f170436372a014c0251b820ebc01a80510a0e03cc22d83d70022333400c80171a4e00f468180fb027e00a4542811d034a1bac6a486d72246189c63d402980a2141c07980171a4e00f468180fb027e010c0318087241a36c4104820d1b3a18146e54025806a004402885070032371400b8d27007a340c07d813f00860e7424b8dc9010e011c07980291b7e009403283d7070e0b82032c0f31c22116a012c0191b8a005c6938497073a00f468180fb027e3c2c834802507ae15e49058dca808f00f468180171a4e2d4c00e8a84806b004400b80191b8a349c01a8dc1092e1024666803d1a06011c3928b5301e63724028850701f604fc0218087005236fc40a874b0dce015e08e8387023d011e00c8dc5073a370401ac4191b9100460088dc880530ed4032401180a2141c00c8dc5183a00441cb83a7030e370a008c051003200a46e080471b863c9c01a809720ee05e475680111eb900d607280191b8a005c6938497007a340c09f80331a9241cc63d805700ea0ee46e5853d00d600d203ac057007a340c00b8d2700ca03ec09f8043030a3322032c1f9006a058403340478032371400b8d270a0e307420e9035030e31ec1da80648053014400c803d1a06005c6938029008e01d46af8f2722b235240cc8a8480eb014401484250a0e3074072911d0e66478c8668c7b203a352404c8075075e061a03ac0171a4e00f468180fb027e010c60e8dc31b8e015c2f883a507ee0dcc2a2854d0112332202bc0171a4e00f4681813f1b7e0f6c03b40478052109428380191b8a005c693803d1a0603ec09f8495208a36fc08e86eb0dae1d140238dc31e4e44748f18c7b010a4422023c0e9075e447c0f4845a8053006401480471e4d014600c8dc5007a005c693805100ea372424b8dc100ae011c8398360808f00f4681911d0e66011a014d1590051015e00b8ccd1a4e015c01e80511b9201fc02081df094244bc6cf407f807a005c5a98d0d06be010203ac05100c600646e280171a4e00f4681813f099a2bc43b440638032371400b8d27007a340c07d813f074e0e8c1d581171b8636fc6e5801d062e04c437886e700c63c5c6374063a0822c2c1f78d9e80a3020c00c8dc5002e349c01e8d0301f604fc02184951b92125c6e0811d0dd601448718edd00fe370a028c0171a4e00f468180fb027e047437687730032371424b8dc11b92125460e806309a201446af8cd500ea36c48f0820903fe0ecc6ce8d9306b20a9413182d080eb01746e5806b84160d146ce405d802e349c1d988dd199a015e0d58dbc80a3005c693803d1a0603ec02e90bc8033005c693803d1a0604fc00c850700a2357c02b806b036e0064028803d1a1a077c6e4406b80a2357c02ec017011e349a028c0190a32372200ccdc900a2017403581632562371c0bc8e0f09ea11d400c8e1e80d7005c6938d5f011e01446e1805d007a01ac1b09073199a)))) (q (q (q (ReplayFast.packedGroup 6 0x136173818f0682004402687271c1e33e4032404d80220b9c02640db891206d2069c5b7080d01de06980db09e201dc7968a1881b7067c06980351c1e29443298325196a3ebc8558a270f7e28cc06bcdfb21323bbc52540d3833e024c0698a510ca60c9465a90ab1da63bbc5138a331106292a069ce0f019f05e41678d528193024c0c740bd821e063a050c7c50fa6382204cc67b204e0b5a031c00d047e018c1a080a080c70d0400883411c0a42940e5404da1c2072a011ce611ebe04241854013801a004c04c836b0c65004e01182890516003404c86330a5a180c2298457218617f40548013054e0d24144800d013218cc011852d0152180c22990c30bfa004c02681210656018c6174013801a004c5bd833f109e059c086809f0275013600680990c66008c296845705160a9c1a48289001a026431980230a5a02a4091908f0bfa114c861860306661a240268c2e813337bc011c0990046003405e818a817f135c26a80688133003405e91551166008e011800d08f20c0402080bd115a003405e8099253e324c6a981811ae10266427800d08f20c040118041001a02f423c88ad0c0617f4083804c8047008c1439153001a02f43f04023801a02f412580bf001a02f4143828b01861ef401180210132046c27a881909b502fe006836b060102f60ef8632816714646f740ad860214b2044c0e101b23222042c4f100ed01ae03590a1128101ae0358049010a17541b88a93126624f4332925112763d1c2b8864b1fb2223c3e989350f16118c7c04085810a24bc044806a810b012404289330d120152042c5df127a49a43e887c11f1601ae796893e80ab12748cf404b829237c2024c0850092012c02a806b09de060c4de86890b3e0d3c4d1406b8092479c02ac04b0076012404284ef030613cc85089410fbe02b44de87c70f1a194c344806b13464a3c4d981d523da4aa44dc85710492413c4cb88f5065d012e27784f3009202144df80550d123c3425b8671009613fa02ac4f3010a45044df4049810a13bc0c184f3009226fc02a815f1376063c262866908be25e40b88cf10ef21d94763812b101200ec0e587a0815749cc197405589e6012404289bf00aa3cdc4ca405588c613cc0248085137e01542798049010a02ac4df405580aa072a055c3c712f224fc11486870b3e00ec053c28f011f063c35e87351f91012604284f3011e0122035c669098a0ec2024c049010a24bc4bd896d12ee171c32590a72282057a024c08509e601ac05389770c963eec3e484ef030625dc055804902bd02c626285368157021479b897a814f13cc042808f80d6063c046c229063a05c434a8b8d05fe1df430c87c9105501ae4a0893d125e063c046831300d6072a046c17120061a543df8ea7171902160468085011e171c055832f1d6e029c4bb8993015f1a2411784da814f171c75b86650c963e3c0538fb70bb205a4773896d1022057a055c5e10b8e3a2c0b480a712ee02ac30981e31d1902ae7dd87bf1bf63f5c0c740a78c9623c4934408f927a24bc332864b1f1e382c748893502d24a3c773818f196634ec197408d810a13cc4bc808d011e26ec3328597078246ac7c8408f89e6021449f808d065e26ec2f084f312f213bc0c181e70faa1e34344808f1342118c94781f3136200ec2e191ed1fca10042b883cc811f19940bd87670d86117c19e8eb1098a0f2424d850d0282040c3fa817320521bf2046c08f0119025629b87d6811f13cc4dd808512f21a2411785cf0bd6136c11b8995062205a4946408d865e021e19d818e810b021419c818e810b13bc0c1818f03ce1f44397817b0efa0982041cf8f12790206336858a8077020c01d8959010a259c0408957214225a4912832f11d224b201dc08512ce00ec4ad90a11d7e25a2042d08f0107067c0c190a112d200ec4ad85df1fb21f543e887d70eaa0f3c361808312b23bcc84b8ee51c1a25741ba845d0c21020e7968081214225a401d895b12ce072c65a40818076256c85089691c1e259c1e385df1d623adc4ae85bf251e258201dc08112ae00ec4ae90a112d20214041832f010e259c2798959078a3ac42ec88b512c5021e0408957214225a4043803b12ba117c042866d1c661efc3458f8b09ea08e44b04083a14225a401d895d010a178475883c512b213cc0478966810342844b4803b12ba117c8eb818e807742844b4803b031e02044ab8179052a051c4b34081831e021c8508969010a1a242bd896709ea0f2c2cb832f01063f5a01dd0a112d2021c0c184630272258c77787d70d8610243f287e9033e023426084d709aa142c21a808112ce17a4034803a81033bbc3eb86c30a1a142c3358080811b42844b4808708c604e44b18eef0fa20f3c3ea8795031e021433d84b506ea1d7493c857112c23d1c4ac84f51f8647344ab4087810a13c4046895d010e255c850896912ce42644b1866b0fda063a046c085033e42844b48f8f09e2259a043c08d214225a404a895d033e029c4b08f8b0f8e1f143ca878b010e258c8f780b31ec5029e04a824112b902568508969011f3e3c0cf408d9c1e259a044c295031d021661b8084810f42644ae819f1e8614d44ac4085a14225a4042808712ce067c9348f8f12ba06bc85089691dde21fc4b14087a14225a40428eef12c624b42f485cd1e5a067c2dd92690bc20cbc91482870afe) (ReplayFast.packedGroup 6 0x6bc55f8507034906be519813d035e1efc72583e5161a37ec7eb8b590cea47942838093096d06960d28b590cea17d40d9c10f22fa024a0d2c13d036a1a840d281b2815f06d4519813d150e0c9c057846d02da35d47d8819e836b2c34543801b027906ce5198b591dde3f5c0d98b54834b1f443e081a4836709dc55f41af827a06968128a868347197434141a1879e1f0474b419d9ade281c6e8419b9e92388403540bb94662afc05d8b4a833301b44cb415ba15611b2081caff21422c0c081896b060a27f2076d21d01da229203dcd2d1bba37a202fc05f00f6056c0df84e0831b04841a789bc80bf017c05992b2830f0acc0314185880e407c6034037830a45ec80887db030e407c002d0c31ade465c00790110006141c6f2852d08fa376c01b83a1000a36dc1598e30830f407c5cc418589a6430c01a4181980e30dc2db40ff9a0e0b4c656848e804b03fc012417b877e0594033403580121492000c00100690446000811082e70004608416180022fe20aec001052d0096000802482af00040e54065800201920a7c00115c905360008ace8293000456a4147800228d20a2c0011451050e00089e8827f00044dd413d80022d5a09cc00114a104d6000893e826300044d0412f800225e2096c001136d04ae0008994825300044c4412380022952090c001137d047e0008a0a823b0004526411b80020cca08bc00113f1042e0008a648213000450d410380022c0207ac00113a903560008a4680bb00044d840578002015c4fd40498002012402e40d1800213d426983008123334c06a8dcc80ef000427a4033820e05da014c9fb0646275a00cc6ad001200640bc8d53080a00040b782971d7e3adc4fe85bf1ea203d200cc0091bde011c01480010012379c6f78689092a141c26984ef1bda0c041d3803314a23f643e883cf08de05a400c40339d7e3adc2df8079142900a600080091bde011c6f38689081212542838a55006605a426984ef1bda0c041d38019a59a34c42db901f19b5002600084f70012141c00c884f00ee034428d85190052024464a859d1b3d024608180d0805303447568029012232541a08244805305e418180d1226e000c4278495020612a4258859d04e60da4031800d005236dc00790bb1bd602241048b1302a2318c6f24103a26e31fa068c0d10c0e471c2b4883e81a340d464a883e80ef000400c8179109e05a427c84f700ee2954514928d14a101de27c84f70f0e00cc7488eef0efa1f247d790251f16040c06889ef1fb201da068c66105260eb4068410389ee288c7ec8a4481a3484c4e8403394560f1c274877d0f9240944eb40198002042401980091a5e042c0008495021200240198d2f1aa2040c00c8cdf0a0e35bc068887d028206e2085cd5102061254283851b0a3237942cd8dea82130004019800900321f6a019c0010012034c28d800d001e128c25884a9092a141c084835b00c637940708deb1b6e0064687820902a2000c0198c62821330dc15c40d3986e034a000d08f000104163b18765079e1f4c71b40fd8b920b02035c06b126103ee8b68177021a0f4a07cc0931ba5033e29885d924ad00ae30783b30ace08541c7847f0056158a053c325031d023e0658cb0810b0b9c01e407f962a35c2039c6910d26185c30c858f00e60bfa030c28f0c9e1eb2017c033027e086200ec0f90003383c7e7800102f2024c6a98f2d003a00bc4598d711c620604649402f801a3e8c80f800f19b6307c0ad889680033cb4017832f0002029c03086651f9e00ec4988e0f0d1e25aa017c0011e5a24c403080011e5a3b0c4b580a71f9e021401d40018cb2383c00085d1014e01843328fcf0076193c1e2802f031e1f3c49785c91c7e0cbc91482871daa15fc00784350de6176477787d50ea606cc92b402f8c42188c0e94001814e018433280011c1e023c7e785cd00761a5c34c804706263b54197802f07b225ca017c5e10cca1704017893312da0f1403f402f8b8217841e1802f07b224ba017c52f044a1b3c017874704f20fea047c0a700c2000470786651f9e173401d864f011e14bc2e080cf126625b41e28e3f00fe0cbc2ec841b1321033e03080a70002383c35081830bbe3f643f887d5098213143aa815f212e118c1ef408f92e617544c7828f031a172411485df0c82074a000cfcf00c2383c000838512e5000601d8061211e1a840c781790b9a17a4000808f1b0e07543e7892e811f422472a8608810b333c0c7407f845214bc31540619f9e018401d8e0f214225ec067894104520c544bd803b051e0f140474061819e021407d90a1019e0f5c7078b170cb201047e785cd00262b9c9278a8d167601fc0308229026a2d7c39885d7075103ee7078fcf0a0e05e4850840503c1033e8508f2d211e07447e780931c1e10aa053cf2d1c1e033c49e89770452261c1e290a506260cc4053819e819f383c8478fcf0126033a07cc04909e90086010910a81eb05b40b78a0481df003400740ed89a61412074c5c91c0501660ec805900cd01d6344841701d214e403a40e38cc21a64076801f052600f417e82f306360a7c07140ed803e0a4c25b803d05fa42bc179831b00ce112c27f40e787a232fc1298cc481c713d468d40df85d20bac033404da0e60952011c04d05ce00ec1a0802321c200d2011c01105da0b9c70f802311c2037668582ab1b01)) (q (ReplayFast.packedGroup 6 0xa6a02fc013001a0c0400e404980260164006834905120a2c0bd8159038a387a018c03d00160d3200bc0e523b6030a005c0490d1200c4005800d021e017c00b85a717663a8a02fc01d0339012602490a10016043c4bd804900be4284005810f0241017e005810f009200c4850808d1281012602f80490016043c05c405f80620cfc006827906260cac009828700760cbc2f0833b1fae1f543e887171d061f04081813f026a19941128e411e46097c7d581e500ba02dc09582d30b96036c2f4810d00a7027c234404b84ee26d200bc0170955012618984ed006302f40054027907e437c06d400b8026063c006839917661f82003c027002a003400581631e5607047d180e5032200c40778007021e063c0248c7e800f014c0258dd319c234c40d580068097183c230802b0aca4372018c027094612940b180151e560704072800b01d603340778003187a324c6dc8dd31bce378467085b7006208241cd825700963442013c0150cad008e6e98ce1035634c200ac5190a3e37ba005c00b0a3e06fc1a090a100c6008c17880df02f613641db805f004e3e0c85b80c70029002e95a800b02c63f44307405180a20522005c00b047e0d041738e1f0001028e07980a28167428409140a381e203945b2403f87322f6c0ef80d2806f28746f78f43001228da002c64b006a19940c78fb702d22e642038005185d00d600680350b4a16b47378dee806b30dc01a80a30806063c01b8327138d00de0518a190c9602cc8508a1d215632d423686c9014100d6059800d031e00d42298a6d006e061201ac0eb0a4a00d480f803f1e360312051c0a30166035a051c3d7001a063c0518d9f221e1282051c3d7014632448878036814700441eb80a3031235440bc8ead24c6038c0af860f210e23e206bcdeb186e003400781ad06263fdc3e387c90ea61c041f1908101ae04640c785b71a5e061c81081970086090c6db80d90501035e6f58507078a3fdc3df8ea71a1e04043e3875321020f5c7038ef302d2061486840818102294c0a28047065a01e452285bf1f163adc3df80d701410206529818f008a020419389d282bf3f5419580e300f105764f68a052552271206ec0dd0021030614280c10295055e0ae818e828b063c0048dee803300640c7413da4d602860a2813d214228ac050818e827b287c09e8145214242ac515413d828a192c513412f9146063a050ca270cca192c050878b002604f43df8dfb1dde1a8c51285d70bc204bc4ee413d9f762722097c1f1230641c40fa829d04620e22082c41506ae0f5204ac9df04ee28c2041c93d1f1e24d2039ce8700e5016602c815e809b30bc069804c80b700f4011834a80b302e404a805b063a12f404a80830172016c474832f00b2000479883ed1322063c19c8ebc80b7016404a808300d63afc4994059812a01640358f431279016602c8535089a025400082a3010619b405c88e9063a0cbc143805b001e183c32585710b461f143c5867f0d02130426380ad04fe407c044409580b2020c05c813504520254095844d027a00341b580ac812b04d405c80590106025409485c90452177c798816d07861f5421a819b0f31025629a816a81074284090817300b226f4325849508563d5428285351315016605c80592142020c1ee81208107016424a90a10b0a02e404189bd127a073c855865300760fb43e589b4810742840c18f8f0319016685080b902c2016418e808280b3060c09f84c502ae0c4c7ee81272142058421684950b0a041402c828b04ea04bc09680951ddd04be330849524a2179433c87850afe470c09781ef0ad5041602e8e6b034a04b41158375020a12620d2c64d0ae6089a0b6c5df0cda02e409a8129045205b42e483c30faa1d548cc91a3081e14bc096837500ba179433c91f88337468c297812d203601720b6c0b9102e063a0b5d225065e0cdc09592550fa20f3c397869f031d04f622685e908be183492285bd0b9604a402e852f027a1dec772413d878a033c919812d048e0cba02dc0b9240e113476a85cb127a261c4d7831d00b504be03b8de88207194c0cd40b98172060c08184fb020604bc4bb864b0172060c4bd813d12d617147a08e9b19d2057c777881119f9040e09780b9030625b4850897b1d7e04f408140b9817225dc332816d12ee04bc0d2896b1f4e1efc6fd816b12ed06960978507034a25cc3288f8b21561efc0af8dfb1dde1bcc1c5801d0eb50696928806c82db04bc4b685df0d461f443e08eb31f7624ba0b5c12f0c9642ac934870d02bd04f64bb86650a6a25b48f887d5078e4894197892f025e171c1129273234625cc92886f28177454c3f0408f8012374a022c99f027a01141938a86808b28cc0228b0d02d604f434a8dfd0f862afc7e98b58808b04f404781ad008a11ac519822d00261a247ea86c1017605b45c5846d248a0154062c5e70a0902ee29380c521660dda047c04508d628cc8508b59011e4894236813d02da2e2c34a86c10f863ec4586408fa1422d64022846b146604f455f81a5035e2d2c05d833b036a023c11680c4836b407413e41af834a28cc8508b59157e0cec022846b0bd214d42368a87085e029464241a5946642845ac8abf06760114235813d03be14140b688d90dfe1efc0c980a3233e3fdc2364045946604f428381af157e0694586875716b237fc0878044834b) (ReplayFast.packedGroup 6 0x1d6a047c9410b8e26f429885570c9602347d8832f0d1a177411287c724ae46f40cc898a811b250405c808d0009009e01380ac81130a54002406b963a01aa03ac1df00da14b486f8d2f09a6016417a8d6f028209e4283834d03761c1c37387372092343c02982b521e20a8c6c2801104760ca2036d1590a36077c0ce800480d3471c42780050b6e20fa033c023000901860bc8016806b160c2c0806680530c442d385af045e18ea00bc069187a16dc00b802920e6336a014c0351aa5005e6e990a100b6354c0028061002e00a2030c061000901a66a980051ba6069c698406181720ce460b40179dce005a02dc3990009015e018805718e600c202bc00500524aec6a940539cc2498c1a64049866a0d32020c01300b500e63dc8cdc806f025c065872d018500d600280299ba606a467040258a060024282401ba44a262a00cc2d304ce20fa002d0a1003601d40028827031e006450e8013001e012432580371e92011c19687c90c1e01e40d680150e0215c4524925d0406275c80f80a5064e07548108089191a064c1b18c648033006c29a8024800b006c03a8049003214d4002801300360064226860f0ae234d42e585bd198617a429a807500921994325800f0a0e077c19690ab0d1a10cc0c78ca9085206f40df87c70f8a02241ba837310a63e143a987950f1622a40fc85830eba0a0c2af8a1713a205446318e14803301d400d80490c96028475f80250032056a012c01b09de00d200dc0291afa428401289d7141a006c03a4029804a428403a89fb0ca601045298039005228dc0898f410ae248ac50e4029a14200e40128029149e0324441403980ea009485089fb0ca602841e380390ef61f1c274869102d20c4c7028056807302840c7802521420f1c03a8029149e27ec7d780690f7e283475382771c3a275c4f586211bf100a6850802513f601d4529802908be28dc01c928f13ae2e74524403980a601d401290a113f6015c7d6802908be28dc22e8a530ca6018401c85710ae63d1c524406180ea009485089fb00ae3eb43df8e4b0f8a1e2c3e38795141a00a422f8a370cf6117452980130ca632f40c7857101262ce42ca855a80a701d401290a113f6015c7d687bf1d4e283450e916b031d00e63e2878b0f8e1e5433d90a10142140c2ed855a805300948508a530cce01d429889fb0052283402b806100a500a6850802514a6155c4fd807513ae00a42e38e2121061f1c3df80a10f1a3a9c8f68a49251e01b412d4025807235f40478095004a063a04ac0751afa06843e88eef0de60fb405a85e124d22822047c12f00e900e604a8075011e194c02090ab0166053c34881a10f7e1f4475381e71dde3a4401c86cd00ea194c0a786910f8e1e34050904f0ae215fc43f89cb1fca28ba01cc0750ca6053c34887c70f1a02842d080a7007227048d289df0ae247647f289e2814f028403a8a01243247642b8815c812b023c03a8095014e028204ac075011e063c7d787bf1bf63a9c192865321563a4477781691dce02fc05e8095139617841568e8c817f3bbc4f2861f22c502f60498882816701d4053c0a71969023e0478111031d023e0cf8075031e023c15e89ec811f01d433289c3011e37cc4ec408f80ea199413b87cb13e900d603a803501d9006e00d818e80eb02cc09c8665018e1a8c05e811f018a01d4009808f0ae2183a047c0f5017a047c3ea878d017e3f940694075817e063c03a8009008e37ba03ac08f031e01d40a180f5002602f408f82a305321a243eb86c3017e19ec04980d508c60be206ac041031e10d434480d5062216bc3178c510a1d03561518c41232a35cc073408f831e0a8c07c808f017d01d607a80bd023e09dc08e87d50f2a1e3409c80b31afa4a44009811700e247b40f280d50aba172c2b880750c15034e94780d4818f02fc05985e10bbe17640a180a110fe047205fc0bf02d202cc06385e102863b9c0ab40c7818e051c09e80b2818f031c08480b324de051a063c0b30272199435187d30eca051c09c90a10a6a0104280849906ea319a05fc147017e1f441e78cf0818b35f408b40bf816604e433280bf023e3bbc351811d0bc209dc0a140bf818e02fc17a80c5029d031e1478117018b02cc09c866523d6050c77783ed023902fe05981390cca02fc3bf8ee905fe165435140bf8166051c09c86650d46164c4a740bd8fa2063c44380f4813f0cac071409b86760732043c013243d0206110817a80fb0f142f086a90fa20f3c27286210c3a03a2039c2ef024101a61e3831f02de01cc8b2405f96c60cba029c7c51f5901460ef91c68093020409c401385120034024833f00160dac05686030bfa02a400980ad008e149c229805102ce122c246810d020a04ea028c127020e014c08d402d808a3d544c340138092002c144800d06d602b4054844d0bfa180c0098287005a049c0a9811b0d12026c12a818e805b0a1c009800d0092002c1b580ad0bfa0a2405480470a4e181419f81670916415c760802d0ad6014402c82330965014609b81668093003402480bf00d2021c02f9141010a0a1c7028011029a053c06d839900a23cf403e408788ae02b2034c08700d204dc024408780be004c0068bdb031d017e0249141001a0d240428013050e00ec1978e610022000403290b722ba021c06e404985160034850804900be346c056803d08ae))) (q (q (ReplayFast.packedGroup 6 0x4aec34d82d3042a183a005d0a11f620a64773800f0016006401280090182004400681bd002a018c93192bb19760b5c00e80488033002c3938ee7003e00147d8802d0cf61acc0198019065a006a019c00b1dce00b433d801501f6025c948402d80163b9c0028fb1005a00340de8015037e018c93192bb1976008c80583351e9e18dc22480ff0c1d00b6005801f1dce0014116801b22aa00cc3f0401b801e3b9c344802d0066325c2db801a80173b9c756800f04ee1c9c7d88689001606cc2f5929100e2027421d81eb02ee045401a803b1c22018c003913708fe0e4433192070bfe01dc3da807b015d00d633d824503b612e40318477006900ee7d88ee70e4e002c029800f036600b40c54035801e00143d890730ad2325a019c097001e00cc64b40318126003a00fcfb121423b9c0078011001a018c931912f003e10ec0aa8f730ff6052c5d4802525123164085401f8e4e001c7738fb124c6018c0068277053232ec16b801f1b2a415c03b83ef0f06183a00fcfb105323b9c03182d719761c9c0039263001a06f40df8335003b18dc6ca80ff076a183a008cfb10e4e3b9c00f801d0021007e00f8031001e3ec400f80931dce1c9c0028019007601fa00fcee70e4e001400c802d003e00d401c803b8876359201cc07f000900d6028800e805b003c8398c950035007e7738727000a0d3400cc00f00160cfc8aa8019238e10ec0ef87e0803b3ec40078ee721662394083830102ee025c034401b800a42840a58025007100460058052801f003c09f800f2142048400e812b0bbe00442819269002e1f440b48ae28023003c00e812b078e42840908665000a04d400f92270faa1f443aa83cf0022006c1978fa524e610d402e84d300f202b2008c00f02560f1c85081310a0a00444a7401b801e0074095801f2142003c0908665078e489c3ea878d0036003c8508121026a004c7d892910cc600ec05b85cb0d56017421a83fa803f006c002800f2142048419d832f00264a4433185eb045e09c4773808b1e9e06c430785cb03d605fa00ec00f00361a248508121000a007419d832f045e136c09483c50026022c09685d91dce05a449c401d801e4284090801b0d1204d400f8169002e00b4280801d1ffe1f5401a84db025201f41978ee7003500d600d8689001e42840908135044608bc19785e1006a017429785c324ae01540944035a51e006a016c01f02d2005c007801b000a42840908135089a13dc0ef8131005a00d42d3822f065e178404d87d51d06010402e8045025a03f402f8128808b003c8508121065e17842bf825c8083003c09a852f0b86495c29a8128806b003c85081210cca1a9c007813500361a2426d81290b92007c0b4802d089a428409087d50e2e033c096803500ba14bc17d9256806b17a42e5865d0afe04941898e38805b003c00d8135044a0fe200fc01b0d12007c1118034803f006c344801f00260104022801d005a1d6c549844509b6013c65e837f07160dc48db40458026134c27b844d015a005c83b8b648083006c344822f006b136c016c00f02520f1485081210cca3e4200fc00f2142048400d8689026a004c00f832f045e022c26d812d025214c42ec8ebd0b92231200fc00f0262428441b81208037001400790a1024204d400080b900b205e409f822902e2005c332801b025613dc00e87cf09da04a4189919f0eb6167c7ee907318d61e9200dc339244e1ddc3e886251fc5003e007801f00361a8400e8d1a802305a400b400f803e006c02c86a100820c4c195803b0ca6003c00a804b0b8e004419791f5005a14d428280348023012c2e38041003e0164195803b0ca60c4c00d9225005a44b42ec8011133a22744c2400f803e0164020832b00260014022832f0bd6198c948806f0b9641cc1a6817d00960b24007928900ea2f6a016c01f0059011600d86a1065a007c02c8041065600ec00285e106760c3c02586a503921f4402283cf1de6261c29a80ec8083006c350804080cb08fc70f405f8f221d6a008c005003e016400d8011065600ec8b783208097007c041801a803f006c00f8089017100d649e8993006a001400b8527226e4a44206832e806b001418081df081a06fc00b832f1e9e4a4200fc005003e00ec02f804b006a0cba025c01b0cd61994025405f803600147dc816907f200d600d833b22de01aa00dd0a1002626f432580651372006c04689411f761f2401a8677099600ec0d189b3255215c47f3808b00be265a01ac183137a268c2c280b0803701944dc85e5002649142b7898b13660f144a0801b006a00ec03992a90f8e15c4307844d132e022c05540358026027c7ea860f037a06fc01a401b800202e40b0801b000a37f41974065937a199c2ab89410b8e01944d99297255200ec330808f03060074089853f086604cc4d1408f928201944d98557252e4aa401d85c7137a192c009801b065e08940478997089a14d45c7898b1c361f1c4158f830171023e4a080651366155c94b92a9007626f432583c7032a49cc4d187c71056007c05c401b937a192c00d8fb10172058460b8b8a80cb250429880130b96023c00080730f8e019469a8997078e37e4331832e80cb023c03987bf1d4e1f1c03280010b9602541978539045e0f0414c8ea90621025600e87951282171c4de86670026177411280fd1c32262c4cb8cbd1dae) (ReplayFast.packedGroup 4 0x5664a86890b6e003c0058e928023043468f400b800a002c00a87e11afa0044018400b8036387c2d38ae900161a2429580150695006e00a8011001e043c01c800f0022043c00280150fc210ec007801106560054049805a802b004400a8d7d0061005600680150682019200ac01502aa0034008803d00ae001c00b81c11e560c0c7b980a305aa00ac7cf40158016005c83b80668023006c008800b0026005c00f832b00a600541a6835d0046183c043919518820072011c165002e00141108081211a02a401b87b1192a03da00ac011002e001400581bd20ee00547fa8022802b007c1958063002a06f40098011002e014c1818ead2322006c0058025021a39d416a92ab0c1e021c023826c804b007c19580630022005404c401f802600f4032834a8037007c00d80110016009418681bf115d009601280050d1206f403181750522008a012c7e10009007e00d80110682001400b87e1000a0d0421d807e803b001400787b1192e0344728401b8022005c002800b003641dc011803d0022005c005801b002a06f418192bb1ee60b540f6833508c6488a00dc00501760d32008c0110016077c7ea800f000a0134036852d004e33046ef4011801e002428d85152322001400781bf001a002c34482991afa018c0088c47005200660c08c9a8023)) (q (ReplayFast.packedGroup 3 0x4e002800302f1004608780050006077c0bc804c80170004003c005000735f40018017001e024c0018ea3046a003c14c803f002e077c00786890052442c00c40039afa002c00780f9000e35f400180631cc2003c00584bf107d000e00180130699000e00580030a423742001cd7d24c644bc006800705a642ec005800320ee09440f580ef066a34ac6c0823d1a16373407083970086080c0174003962600f40488002800f35f414c800b002a44bc931815500c60b7c85d8b130022001c21d80ef1ba231140238002800f35f485d806302aa002c63981c11e560334001c00701de36046e780031a1636cc6e682030cbd) (ReplayFast.packedGroup 1 0xf00160214001832b00020182001c00702350006087801300220d0400681df0012001400180010546355484f80210301))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok26253 : (runProg 6 (evenMask 217) (s26253,get4 s26253 0) p26253).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit112466.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H1_R1_H4_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1.H3 := by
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
  have Z145 := (m.upC 3 0 [2, 11] (by decide))
  have Z146 := (m.upC 3 0 [2, 19] (by decide))
  have Z147 := (m.upC 3 0 [2, 35] (by decide))
  have Z148 := (m.upC 3 0 [1, 7] (by decide))
  have Z150 := (m.upC 3 0 [1, 19] (by decide))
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
  have Z248 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z249 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z250 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z251 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z258 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z275 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z277 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z279 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z280 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z281 := (m.sepC 6 (by decide))
  have Z291 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z301 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z302 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z303 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z317 := (m.upC 6 1 [7, 22, 38] (by decide))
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
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z464 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z469 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z482 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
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
  have Z602 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z603 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z648 := (m.lowC 12 1 [13, 14, 8, 28, 44] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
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
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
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
  have Z758 := (m.sepC 15 (by decide))
  have Z759 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z760 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z762 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z784 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z803 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z851 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z854 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z905 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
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
  have Z1030 := (m.upC 20 0 [21, 16, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1062 := (m.upC 20 1 [22, 16, 52] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1090 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1091 := (m.upC 21 0 [23, 29, 53] (by decide))
  have Z1093 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1134 := (m.upC 22 0 [23, 18, 30] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1149 := (m.upC 22 0 [30, 6, 54] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1162 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1183 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1208 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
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
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1300 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1334 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1377 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1387 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1409 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1419 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
  have Z1420 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1450 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1505 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1517 := (m.upC 29 0 [25, 21, 13] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1567 := (m.upC 30 0 [28, 22, 14] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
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
  have Z1700 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1718 := (m.upC 33 0 [32, 37, 49] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1740 := (m.upC 33 1 [32, 35, 41] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1802 := (m.upC 34 1 [32, 38, 42] (by decide))
  have Z1803 := (m.upC 34 1 [32, 38, 50] (by decide))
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
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1891 := (m.upC 36 0 [44, 52, 4] (by decide))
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
  have Z1952 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1967 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1970 := (m.upC 37 1 [45, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2003 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2005 := (m.upC 38 1 [39, 36, 46] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2008 := (m.upC 38 1 [39, 34, 46] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2012 := (m.upC 38 1 [39, 46, 6] (by decide))
  have Z2014 := (m.upC 38 1 [36, 34, 46] (by decide))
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
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2060 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2062 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2066 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2102 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2123 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2163 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2167 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2173 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2174 := (m.upC 41 1 [43, 45, 57] (by decide))
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2176 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2178 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2179 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2181 := (m.upC 41 1 [45, 57, 9] (by decide))
  have Z2182 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2221 := (m.upC 42 1 [43, 46, 58] (by decide))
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
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2385 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2386 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2391 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2398 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2432 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2433 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2435 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2444 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2450 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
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
  have Z2598 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2599 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2601 := (m.upC 49 1 [51, 57, 17] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2605 := (m.upC 49 1 [53, 33, 17] (by decide))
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
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2668 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2670 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2675 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2681 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2690 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2692 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2698 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2699 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2704 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2705 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2716 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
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
  have Z2784 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2785 := (m.upC 53 1 [52, 49, 37] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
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
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3072 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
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
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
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
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3583 := (m.bitC 27 2 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
  have Z3587 := (m.bitC 27 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3599 := (m.bitC 29 1 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3730 := (m.bitC 43 4 (by decide))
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
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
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
  have Z3967 := (m.poolC true [61] [1, 2] 1 0 (by decide))
  have Z3976 := (m.poolC true [13, 14] [2] 0 1 (by decide))
  have Z3978 := (m.poolC true [13, 21] [1] 1 0 (by decide))
  have Z3982 := (m.poolC true [13, 22] [1] 1 0 (by decide))
  have Z3984 := (m.poolC true [13, 22] [2] 0 1 (by decide))
  have Z3985 := (m.poolC true [13, 25] [1] 0 0 (by decide))
  have Z3986 := (m.poolC true [13, 25] [1] 1 0 (by decide))
  have Z3987 := (m.poolC true [13, 25] [2] 0 0 (by decide))
  have Z3988 := (m.poolC true [13, 25] [2] 0 1 (by decide))
  have Z3994 := (m.poolC true [13, 28] [1] 1 0 (by decide))
  have Z4006 := (m.poolC true [13, 38] [1] 1 0 (by decide))
  have Z4014 := (m.poolC true [13, 42] [1] 1 0 (by decide))
  have Z4016 := (m.poolC true [13, 42] [2] 0 1 (by decide))
  have Z4026 := (m.poolC true [13, 49] [1] 1 0 (by decide))
  have Z4028 := (m.poolC true [13, 49] [2] 0 1 (by decide))
  have Z4032 := (m.poolC true [13, 50] [2] 0 1 (by decide))
  have Z4038 := (m.poolC true [13, 59] [1] 1 0 (by decide))
  have Z4040 := (m.poolC true [13, 59] [2] 0 1 (by decide))
  have Z4042 := (m.poolC true [13, 61] [1] 1 0 (by decide))
  have Z4046 := (m.poolC true [13, 62] [1] 1 0 (by decide))
  have Z4050 := (m.poolC true [14, 21] [1] 1 0 (by decide))
  have Z4052 := (m.poolC true [14, 21] [2] 0 1 (by decide))
  have Z4056 := (m.poolC true [14, 22] [2] 0 1 (by decide))
  have Z4058 := (m.poolC true [14, 25] [1] 1 0 (by decide))
  have Z4060 := (m.poolC true [14, 25] [2] 0 1 (by decide))
  have Z4068 := (m.poolC true [14, 28] [2] 0 1 (by decide))
  have Z4080 := (m.poolC true [14, 38] [2] 0 1 (by decide))
  have Z4086 := (m.poolC true [14, 42] [1] 1 0 (by decide))
  have Z4088 := (m.poolC true [14, 42] [2] 0 1 (by decide))
  have Z4098 := (m.poolC true [14, 49] [1] 1 0 (by decide))
  have Z4102 := (m.poolC true [14, 50] [1] 1 0 (by decide))
  have Z4103 := (m.poolC true [14, 50] [2] 0 0 (by decide))
  have Z4104 := (m.poolC true [14, 50] [2] 0 1 (by decide))
  have Z4110 := (m.poolC true [14, 59] [1] 1 0 (by decide))
  have Z4112 := (m.poolC true [14, 59] [2] 0 1 (by decide))
  have Z4114 := (m.poolC true [14, 61] [1] 1 0 (by decide))
  have Z4116 := (m.poolC true [14, 61] [2] 0 1 (by decide))
  have Z4118 := (m.poolC true [14, 62] [1] 1 0 (by decide))
  have Z4119 := (m.poolC true [14, 62] [2] 0 0 (by decide))
  have Z4120 := (m.poolC true [14, 62] [2] 0 1 (by decide))
  have Z4122 := (m.poolC true [21, 22] [1] 1 0 (by decide))
  have Z4124 := (m.poolC true [21, 22] [2] 0 1 (by decide))
  have Z4126 := (m.poolC true [21, 25] [1] 1 0 (by decide))
  have Z4128 := (m.poolC true [21, 25] [2] 0 1 (by decide))
  have Z4134 := (m.poolC true [21, 28] [1] 1 0 (by decide))
  have Z4136 := (m.poolC true [21, 28] [2] 0 1 (by decide))
  have Z4142 := (m.poolC true [21, 37] [1] 1 0 (by decide))
  have Z4146 := (m.poolC true [21, 38] [1] 1 0 (by decide))
  have Z4154 := (m.poolC true [21, 42] [1] 1 0 (by decide))
  have Z4166 := (m.poolC true [21, 49] [1] 1 0 (by decide))
  have Z4170 := (m.poolC true [21, 50] [1] 1 0 (by decide))
  have Z4178 := (m.poolC true [21, 59] [1] 1 0 (by decide))
  have Z4180 := (m.poolC true [21, 59] [2] 0 1 (by decide))
  have Z4182 := (m.poolC true [21, 61] [1] 1 0 (by decide))
  have Z4184 := (m.poolC true [21, 61] [2] 0 1 (by decide))
  have Z4186 := (m.poolC true [21, 62] [1] 1 0 (by decide))
  have Z4188 := (m.poolC true [21, 62] [2] 0 1 (by decide))
  have Z4190 := (m.poolC true [22, 25] [1] 1 0 (by decide))
  have Z4198 := (m.poolC true [22, 28] [1] 1 0 (by decide))
  have Z4200 := (m.poolC true [22, 28] [2] 0 1 (by decide))
  have Z4206 := (m.poolC true [22, 37] [1] 1 0 (by decide))
  have Z4210 := (m.poolC true [22, 38] [1] 1 0 (by decide))
  have Z4212 := (m.poolC true [22, 38] [2] 0 1 (by decide))
  have Z4218 := (m.poolC true [22, 42] [1] 1 0 (by decide))
  have Z4220 := (m.poolC true [22, 42] [2] 0 1 (by decide))
  have Z4230 := (m.poolC true [22, 49] [1] 1 0 (by decide))
  have Z4234 := (m.poolC true [22, 50] [1] 1 0 (by decide))
  have Z4236 := (m.poolC true [22, 50] [2] 0 1 (by decide))
  have Z4242 := (m.poolC true [22, 59] [1] 1 0 (by decide))
  have Z4244 := (m.poolC true [22, 59] [2] 0 1 (by decide))
  have Z4245 := (m.poolC true [22, 61] [1] 0 0 (by decide))
  have Z4246 := (m.poolC true [22, 61] [1] 1 0 (by decide))
  have Z4247 := (m.poolC true [22, 61] [2] 0 0 (by decide))
  have Z4248 := (m.poolC true [22, 61] [2] 0 1 (by decide))
  have Z4250 := (m.poolC true [22, 62] [1] 1 0 (by decide))
  have Z4252 := (m.poolC true [22, 62] [2] 0 1 (by decide))
  have Z4258 := (m.poolC true [25, 28] [1] 1 0 (by decide))
  have Z4266 := (m.poolC true [25, 37] [1] 1 0 (by decide))
  have Z4270 := (m.poolC true [25, 38] [1] 1 0 (by decide))
  have Z4278 := (m.poolC true [25, 42] [1] 1 0 (by decide))
  have Z4290 := (m.poolC true [25, 49] [1] 1 0 (by decide))
  have Z4291 := (m.poolC true [25, 49] [2] 0 0 (by decide))
  have Z4301 := (m.poolC true [25, 59] [1] 0 0 (by decide))
  have Z4302 := (m.poolC true [25, 59] [1] 1 0 (by decide))
  have Z4303 := (m.poolC true [25, 59] [2] 0 0 (by decide))
  have Z4304 := (m.poolC true [25, 59] [2] 0 1 (by decide))
  have Z4306 := (m.poolC true [25, 61] [1] 1 0 (by decide))
  have Z4308 := (m.poolC true [25, 61] [2] 0 1 (by decide))
  have Z4310 := (m.poolC true [25, 62] [1] 1 0 (by decide))
  have Z4312 := (m.poolC true [25, 62] [2] 0 1 (by decide))
  have Z4374 := (m.poolC true [28, 37] [1] 1 0 (by decide))
  have Z4376 := (m.poolC true [28, 37] [2] 0 1 (by decide))
  have Z4378 := (m.poolC true [28, 38] [1] 1 0 (by decide))
  have Z4380 := (m.poolC true [28, 38] [2] 0 1 (by decide))
  have Z4398 := (m.poolC true [28, 49] [1] 1 0 (by decide))
  have Z4414 := (m.poolC true [28, 61] [1] 1 0 (by decide))
  have Z4416 := (m.poolC true [28, 61] [2] 0 1 (by decide))
  have Z4418 := (m.poolC true [28, 62] [1] 1 0 (by decide))
  have Z4470 := (m.poolC true [37, 38] [1] 1 0 (by decide))
  have Z4478 := (m.poolC true [37, 42] [1] 1 0 (by decide))
  have Z4486 := (m.poolC true [37, 47] [1] 1 0 (by decide))
  have Z4490 := (m.poolC true [37, 49] [1] 1 0 (by decide))
  have Z4494 := (m.poolC true [37, 50] [1] 1 0 (by decide))
  have Z4502 := (m.poolC true [37, 59] [1] 1 0 (by decide))
  have Z4506 := (m.poolC true [37, 61] [1] 1 0 (by decide))
  have Z4510 := (m.poolC true [37, 62] [1] 1 0 (by decide))
  have Z4518 := (m.poolC true [38, 42] [1] 1 0 (by decide))
  have Z4526 := (m.poolC true [38, 47] [1] 1 0 (by decide))
  have Z4530 := (m.poolC true [38, 49] [1] 1 0 (by decide))
  have Z4534 := (m.poolC true [38, 50] [1] 1 0 (by decide))
  have Z4542 := (m.poolC true [38, 59] [1] 1 0 (by decide))
  have Z4546 := (m.poolC true [38, 61] [1] 1 0 (by decide))
  have Z4550 := (m.poolC true [38, 62] [1] 1 0 (by decide))
  have Z4552 := (m.poolC true [38, 62] [2] 0 1 (by decide))
  have Z4594 := (m.poolC true [42, 47] [1] 1 0 (by decide))
  have Z4598 := (m.poolC true [42, 49] [1] 1 0 (by decide))
  have Z4600 := (m.poolC true [42, 49] [2] 0 1 (by decide))
  have Z4602 := (m.poolC true [42, 50] [1] 1 0 (by decide))
  have Z4604 := (m.poolC true [42, 50] [2] 0 1 (by decide))
  have Z4610 := (m.poolC true [42, 59] [1] 1 0 (by decide))
  have Z4612 := (m.poolC true [42, 59] [2] 0 1 (by decide))
  have Z4614 := (m.poolC true [42, 61] [1] 1 0 (by decide))
  have Z4616 := (m.poolC true [42, 61] [2] 0 1 (by decide))
  have Z4618 := (m.poolC true [42, 62] [1] 1 0 (by decide))
  have Z4620 := (m.poolC true [42, 62] [2] 0 1 (by decide))
  have Z4650 := (m.poolC true [47, 49] [1] 1 0 (by decide))
  have Z4654 := (m.poolC true [47, 50] [1] 1 0 (by decide))
  have Z4662 := (m.poolC true [47, 59] [1] 1 0 (by decide))
  have Z4664 := (m.poolC true [47, 59] [2] 0 1 (by decide))
  have Z4666 := (m.poolC true [47, 61] [1] 1 0 (by decide))
  have Z4670 := (m.poolC true [47, 62] [1] 1 0 (by decide))
  have Z4674 := (m.poolC true [49, 50] [1] 1 0 (by decide))
  have Z4676 := (m.poolC true [49, 50] [2] 0 1 (by decide))
  have Z4682 := (m.poolC true [49, 59] [1] 1 0 (by decide))
  have Z4683 := (m.poolC true [49, 59] [2] 0 0 (by decide))
  have Z4686 := (m.poolC true [49, 61] [1] 1 0 (by decide))
  have Z4688 := (m.poolC true [49, 61] [2] 0 1 (by decide))
  have Z4690 := (m.poolC true [49, 62] [1] 1 0 (by decide))
  have Z4692 := (m.poolC true [49, 62] [2] 0 1 (by decide))
  have Z4698 := (m.poolC true [50, 59] [1] 1 0 (by decide))
  have Z4700 := (m.poolC true [50, 59] [2] 0 1 (by decide))
  have Z4702 := (m.poolC true [50, 61] [1] 1 0 (by decide))
  have Z4704 := (m.poolC true [50, 61] [2] 0 1 (by decide))
  have Z4706 := (m.poolC true [50, 62] [1] 1 0 (by decide))
  have Z4708 := (m.poolC true [50, 62] [2] 0 1 (by decide))
  have Z4721 := (m.poolC true [59, 61] [1] 0 0 (by decide))
  have Z4722 := (m.poolC true [59, 61] [1] 1 0 (by decide))
  have Z4723 := (m.poolC true [59, 61] [2] 0 0 (by decide))
  have Z4724 := (m.poolC true [59, 61] [2] 0 1 (by decide))
  have Z4726 := (m.poolC true [59, 62] [1] 1 0 (by decide))
  have Z4728 := (m.poolC true [59, 62] [2] 0 1 (by decide))
  have Z4729 := (m.poolC true [61, 62] [1] 0 0 (by decide))
  have Z4730 := (m.poolC true [61, 62] [1] 1 0 (by decide))
  have Z4731 := (m.poolC true [61, 62] [2] 0 0 (by decide))
  have Z4732 := (m.poolC true [61, 62] [2] 0 1 (by decide))
  have Z4733 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [13, 14, 22] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [13, 14, 25] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [13, 14, 28] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [13, 14, 37] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [13, 14, 38] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [13, 14, 49] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [13, 14, 50] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [13, 14, 59] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [13, 21, 38] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [13, 21, 50] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [13, 22, 25] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [13, 22, 28] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [13, 22, 38] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [13, 22, 42] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [13, 22, 49] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [13, 22, 50] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [13, 22, 59] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [13, 22, 62] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [13, 25, 38] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [13, 28, 38] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [13, 28, 42] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [13, 28, 50] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [13, 37, 49] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [13, 37, 50] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [13, 38, 42] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [13, 38, 49] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [13, 38, 50] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [13, 38, 59] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [13, 38, 61] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [13, 38, 62] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [13, 42, 49] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [13, 42, 50] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [13, 42, 61] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [13, 49, 61] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [13, 50, 61] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [13, 50, 62] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [14, 21, 25] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [14, 21, 28] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [14, 21, 38] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [14, 21, 42] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [14, 21, 49] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [14, 21, 50] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [14, 21, 59] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [14, 22, 25] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [14, 22, 28] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [14, 22, 38] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [14, 22, 42] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [14, 22, 49] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [14, 22, 50] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [14, 22, 59] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [14, 25, 28] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [14, 25, 38] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [14, 25, 49] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [14, 25, 50] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [14, 25, 59] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [14, 25, 61] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [14, 25, 62] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [14, 28, 37] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [14, 28, 38] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [14, 28, 42] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [14, 28, 47] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [14, 28, 49] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [14, 28, 50] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [14, 28, 59] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [14, 28, 61] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [14, 28, 62] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [14, 37, 38] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [14, 37, 42] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [14, 37, 47] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [14, 37, 49] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [14, 37, 50] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [14, 37, 59] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [14, 38, 42] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [14, 38, 47] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [14, 38, 49] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [14, 38, 50] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [14, 38, 59] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [14, 38, 61] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [14, 38, 62] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [14, 42, 47] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [14, 42, 49] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [14, 42, 50] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [14, 42, 59] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [14, 42, 61] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [14, 42, 62] [] 0 0 (by decide))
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
  have Z5067 := (m.poolC true [21, 22, 49] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [21, 22, 59] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [21, 25, 38] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [21, 28, 42] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [21, 28, 50] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [21, 38, 59] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [21, 38, 61] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [21, 42, 49] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [21, 49, 50] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [21, 49, 61] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [21, 50, 61] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [21, 50, 62] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [22, 25, 49] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [22, 25, 59] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [22, 28, 37] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [22, 28, 38] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [22, 28, 42] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [22, 28, 47] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [22, 28, 59] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [22, 28, 62] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [22, 37, 42] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [22, 37, 59] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [22, 42, 59] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [22, 42, 61] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [22, 49, 61] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [22, 50, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [22, 50, 61] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [25, 38, 59] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 38, 61] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 61] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [25, 59, 61] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [28, 37, 38] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [28, 37, 42] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [28, 37, 50] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [28, 38, 50] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [28, 38, 59] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 38, 61] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [28, 42, 50] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 61] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [28, 47, 50] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 61] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 61] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [28, 50, 62] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 61, 62] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [37, 38, 42] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [37, 38, 59] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [37, 38, 62] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [37, 42, 50] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [37, 42, 61] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [37, 49, 61] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [37, 49, 62] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [37, 50, 61] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [38, 42, 59] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [38, 59, 61] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 59, 61] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 61] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 59, 61] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 61, 62] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 59, 61] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [5, 6] [48] 1 0 (by decide))
  have Z5958 := (m.poolC false [5, 9] [48] 1 0 (by decide))
  have Z5962 := (m.poolC false [5, 10] [48] 1 0 (by decide))
  have Z5966 := (m.poolC false [5, 12] [48] 1 0 (by decide))
  have Z5970 := (m.poolC false [5, 15] [48] 1 0 (by decide))
  have Z5974 := (m.poolC false [5, 17] [48] 1 0 (by decide))
  have Z5978 := (m.poolC false [5, 18] [48] 1 0 (by decide))
  have Z5982 := (m.poolC false [5, 23] [48] 1 0 (by decide))
  have Z5990 := (m.poolC false [5, 29] [48] 1 0 (by decide))
  have Z5994 := (m.poolC false [5, 30] [48] 1 0 (by decide))
  have Z6002 := (m.poolC false [5, 34] [48] 1 0 (by decide))
  have Z6006 := (m.poolC false [5, 39] [48] 1 0 (by decide))
  have Z6010 := (m.poolC false [5, 43] [48] 1 0 (by decide))
  have Z6014 := (m.poolC false [5, 45] [48] 1 0 (by decide))
  have Z6018 := (m.poolC false [5, 46] [48] 1 0 (by decide))
  have Z6022 := (m.poolC false [5, 51] [48] 1 0 (by decide))
  have Z6026 := (m.poolC false [5, 63] [48] 1 0 (by decide))
  have Z6034 := (m.poolC false [6, 10] [48] 1 0 (by decide))
  have Z6036 := (m.poolC false [6, 10] [60] 0 1 (by decide))
  have Z6038 := (m.poolC false [6, 12] [48] 1 0 (by decide))
  have Z6040 := (m.poolC false [6, 12] [60] 0 1 (by decide))
  have Z6042 := (m.poolC false [6, 15] [48] 1 0 (by decide))
  have Z6044 := (m.poolC false [6, 15] [60] 0 1 (by decide))
  have Z6054 := (m.poolC false [6, 23] [48] 1 0 (by decide))
  have Z6062 := (m.poolC false [6, 29] [48] 1 0 (by decide))
  have Z6074 := (m.poolC false [6, 34] [48] 1 0 (by decide))
  have Z6078 := (m.poolC false [6, 39] [48] 1 0 (by decide))
  have Z6092 := (m.poolC false [6, 46] [60] 0 1 (by decide))
  have Z6098 := (m.poolC false [6, 63] [48] 1 0 (by decide))
  have Z6100 := (m.poolC false [6, 63] [60] 0 1 (by decide))
  have Z6106 := (m.poolC false [9, 12] [48] 1 0 (by decide))
  have Z6110 := (m.poolC false [9, 15] [48] 1 0 (by decide))
  have Z6130 := (m.poolC false [9, 29] [48] 1 0 (by decide))
  have Z6154 := (m.poolC false [9, 45] [48] 1 0 (by decide))
  have Z6162 := (m.poolC false [9, 51] [48] 1 0 (by decide))
  have Z6168 := (m.poolC false [9, 63] [60] 0 1 (by decide))
  have Z6170 := (m.poolC false [10, 12] [48] 1 0 (by decide))
  have Z6172 := (m.poolC false [10, 12] [60] 0 1 (by decide))
  have Z6174 := (m.poolC false [10, 15] [48] 1 0 (by decide))
  have Z6176 := (m.poolC false [10, 15] [60] 0 1 (by decide))
  have Z6222 := (m.poolC false [10, 46] [48] 1 0 (by decide))
  have Z6226 := (m.poolC false [10, 51] [48] 1 0 (by decide))
  have Z6230 := (m.poolC false [10, 63] [48] 1 0 (by decide))
  have Z6232 := (m.poolC false [10, 63] [60] 0 1 (by decide))
  have Z6234 := (m.poolC false [12, 15] [48] 1 0 (by decide))
  have Z6236 := (m.poolC false [12, 15] [60] 0 1 (by decide))
  have Z6254 := (m.poolC false [12, 29] [48] 1 0 (by decide))
  have Z6278 := (m.poolC false [12, 45] [48] 1 0 (by decide))
  have Z6284 := (m.poolC false [12, 46] [60] 0 1 (by decide))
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
  have Z6340 := (m.poolC false [15, 46] [60] 0 1 (by decide))
  have Z6342 := (m.poolC false [15, 51] [48] 1 0 (by decide))
  have Z6346 := (m.poolC false [15, 63] [48] 1 0 (by decide))
  have Z6348 := (m.poolC false [15, 63] [60] 0 1 (by decide))
  have Z6362 := (m.poolC false [17, 29] [48] 1 0 (by decide))
  have Z6370 := (m.poolC false [17, 33] [48] 1 0 (by decide))
  have Z6378 := (m.poolC false [17, 39] [48] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 51] [48] 1 0 (by decide))
  have Z6398 := (m.poolC false [17, 63] [48] 1 0 (by decide))
  have Z6410 := (m.poolC false [18, 29] [48] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 34] [48] 1 0 (by decide))
  have Z6446 := (m.poolC false [18, 63] [48] 1 0 (by decide))
  have Z6470 := (m.poolC false [23, 39] [48] 1 0 (by decide))
  have Z6478 := (m.poolC false [23, 45] [48] 1 0 (by decide))
  have Z6492 := (m.poolC false [23, 63] [60] 0 1 (by decide))
  have Z6514 := (m.poolC false [27, 43] [48] 1 0 (by decide))
  have Z6530 := (m.poolC false [27, 63] [48] 1 0 (by decide))
  have Z6532 := (m.poolC false [27, 63] [60] 0 1 (by decide))
  have Z6538 := (m.poolC false [29, 33] [48] 1 0 (by decide))
  have Z6542 := (m.poolC false [29, 34] [48] 1 0 (by decide))
  have Z6546 := (m.poolC false [29, 39] [48] 1 0 (by decide))
  have Z6550 := (m.poolC false [29, 43] [48] 1 0 (by decide))
  have Z6562 := (m.poolC false [29, 51] [48] 1 0 (by decide))
  have Z6566 := (m.poolC false [29, 63] [48] 1 0 (by decide))
  have Z6568 := (m.poolC false [29, 63] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [30, 46] [60] 0 1 (by decide))
  have Z6600 := (m.poolC false [30, 63] [60] 0 1 (by decide))
  have Z6626 := (m.poolC false [33, 63] [48] 1 0 (by decide))
  have Z6642 := (m.poolC false [34, 46] [48] 1 0 (by decide))
  have Z6646 := (m.poolC false [34, 51] [48] 1 0 (by decide))
  have Z6650 := (m.poolC false [34, 63] [48] 1 0 (by decide))
  have Z6654 := (m.poolC false [39, 43] [48] 1 0 (by decide))
  have Z6670 := (m.poolC false [39, 63] [48] 1 0 (by decide))
  have Z6678 := (m.poolC false [43, 46] [48] 1 0 (by decide))
  have Z6682 := (m.poolC false [43, 51] [48] 1 0 (by decide))
  have Z6686 := (m.poolC false [43, 63] [48] 1 0 (by decide))
  have Z6698 := (m.poolC false [45, 63] [48] 1 0 (by decide))
  have Z6700 := (m.poolC false [45, 63] [60] 0 1 (by decide))
  have Z6702 := (m.poolC false [46, 51] [48] 1 0 (by decide))
  have Z6706 := (m.poolC false [46, 63] [48] 1 0 (by decide))
  have Z6708 := (m.poolC false [46, 63] [60] 0 1 (by decide))
  have Z6710 := (m.poolC false [51, 63] [48] 1 0 (by decide))
  have Z6716 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [5, 6, 30] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [5, 6, 46] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [5, 6, 63] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [5, 9, 45] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [5, 9, 63] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [5, 10, 15] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [5, 12, 29] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [5, 12, 45] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [5, 12, 46] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [5, 12, 63] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [5, 15, 45] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [5, 17, 30] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [5, 29, 63] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [5, 30, 33] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [5, 30, 39] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [5, 30, 43] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [5, 30, 45] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [5, 30, 46] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [5, 30, 63] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [5, 43, 63] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [5, 45, 46] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [5, 45, 63] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [5, 46, 63] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [6, 9, 15] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [6, 9, 46] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [6, 9, 63] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [6, 10, 12] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [6, 10, 15] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [6, 10, 29] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [6, 10, 30] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [6, 10, 45] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [6, 10, 46] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [6, 10, 63] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [6, 12, 15] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [6, 12, 30] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [6, 12, 46] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [6, 12, 63] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [6, 15, 30] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [6, 15, 45] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [6, 15, 46] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [6, 18, 45] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [6, 18, 46] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [6, 18, 63] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [6, 23, 45] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [6, 23, 46] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [6, 27, 63] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [6, 29, 45] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [6, 29, 63] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [6, 30, 45] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [6, 30, 46] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [6, 30, 63] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [6, 33, 63] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [6, 34, 46] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [6, 34, 63] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [6, 43, 63] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [6, 45, 63] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [6, 46, 63] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [6, 51, 63] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 45] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [9, 12, 46] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 12, 63] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 45] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [9, 17, 63] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 27, 63] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 29, 63] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [9, 30, 33] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [9, 30, 39] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [9, 30, 43] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 30, 63] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 45, 46] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 45, 63] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 46, 63] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [10, 12, 15] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [10, 12, 63] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [10, 15, 30] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 45] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [10, 15, 46] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [10, 15, 63] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [10, 17, 63] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [10, 23, 63] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 29, 63] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 45] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [10, 30, 63] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 45, 46] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [10, 45, 63] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [10, 46, 63] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [12, 15, 33] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 45] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [12, 15, 46] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [12, 15, 63] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [12, 17, 63] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [12, 23, 63] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [12, 29, 30] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 29, 45] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [12, 29, 63] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 30, 46] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [12, 30, 63] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [12, 45, 46] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [12, 45, 63] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [12, 46, 63] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [15, 23, 63] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 29, 45] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 29, 63] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [15, 30, 33] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 30, 43] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 45] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 30, 46] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [15, 30, 63] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 45, 46] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 45, 63] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [15, 46, 63] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 23, 45] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 27, 45] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 29, 30] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 29, 63] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 30, 63] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 33, 63] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 45, 63] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [17, 46, 63] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [18, 23, 45] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [18, 23, 46] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 29, 45] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 29, 63] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 30, 45] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 46, 63] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [23, 27, 45] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 29, 63] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 30, 45] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 30, 63] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 34, 63] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 43, 63] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 45, 63] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 46, 63] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [27, 29, 63] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [27, 30, 63] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [27, 43, 45] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [27, 45, 63] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [27, 46, 63] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [29, 30, 45] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [29, 30, 63] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [29, 33, 63] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [29, 34, 63] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [29, 39, 63] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [29, 43, 63] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [29, 45, 63] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [29, 46, 63] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [29, 51, 63] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [30, 39, 63] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [30, 43, 63] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [30, 45, 63] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [30, 46, 63] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [33, 45, 63] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 45, 46] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [34, 45, 63] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [34, 46, 63] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [39, 45, 63] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [39, 46, 63] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [43, 45, 46] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [43, 45, 63] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [43, 46, 63] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [45, 46, 63] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [46, 51, 63] [] 0 0 (by decide))
  intro h45 h46 h47 h64 h78 h79 h86 h91 h95 h96 h106 h109 h120 h124 h128
  have u45 := posOk (f:=f) (i:=45) ((cell (p:=z) (x:=44) (s:=0) (by decide) (by decide)).mpr h45)
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u47 := negOk (f:=f) (i:=47) (fun eq => h47 ((cell (p:=z) (x:=46) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u86 := negOk (f:=f) (i:=86) (fun eq => h86 ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mp eq))
  have u91 := posOk (f:=f) (i:=91) ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mpr h91)
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u109 := negOk (f:=f) (i:=109) (fun eq => h109 ((cell (p:=z) (x:=44) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u4 := Z141
  have u68 := Z142
  have u27 := (R u91 Z1341 91)
  have u32 := (R u96 Z1606 96)
  have u42 := (R u106 Z2136 106)
  have u53 := Z2719
  have u117 := Z2720
  have u56 := (R u120 Z2859 120)
  have u57 := Z2912
  have u121 := Z2913
  have u61 := (R u57 (R u53 (R u45 Z3122 45) 53) 57)
  have good : Claims4 f s26253 := ⟨⟨⟨⟨⟨⟨(R u1 Z8 1),(R Z4046 u78 78),(R u1 Z8 1),(R u1 Z8 1)⟩,⟨(R u4 Z980 4),(R Z4970 u79 79),(R u4 Z980 4),(R u4 Z980 4)⟩,⟨Z1973,Z6422,Z1973,Z1973⟩,(R u120 Z2898 120)⟩,⟨⟨(R u68 Z173 68),(R Z4302 u124 124),(R u68 Z173 68),(R u68 Z173 68)⟩,⟨(R (R Z1208 u32 32) u56 56),(R (R Z5145 u86 86) u124 124),(R (R Z1208 u32 32) u56 56),(R (R Z1208 u32 32) u56 56)⟩,⟨(R u106 Z2179 106),(R Z6851 u95 95),(R u106 Z2179 106),(R u106 Z2179 106)⟩,(R Z3074 u64 64)⟩,⟨⟨(R u1 Z396 1),(R Z4723 u124 124),(R u1 Z396 1),(R u1 Z396 1)⟩,⟨(R Z1473 u61 61),Z5530,(R Z1473 u61 61),(R Z1473 u61 61)⟩,⟨(R (R Z2450 u79 79) u109 109),(R Z7133 u46 46),(R (R Z2450 u79 79) u109 109),(R (R Z2450 u79 79) u109 109)⟩,Z3456⟩,⟨⟨Z654,(R Z4842 u78 78),Z654,Z654⟩,⟨Z1797,Z5978,Z1797,Z1797⟩,⟨(R u120 Z2698 120),(R (R (R Z7538 u64 64) u95 95) u128 128),(R u120 Z2698 120),(R u120 Z2698 120)⟩,Z3756⟩⟩,⟨⟨⟨(R u65 Z28 65),(R Z4114 u79 79),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u68 Z1016 68),(R Z5005 u79 79),(R u68 Z1016 68),(R u68 Z1016 68)⟩,⟨Z2018,(R (R (R Z6600 u64 64) u95 95) u128 128),Z2018,Z2018⟩,(R u57 Z2926 57)⟩,⟨⟨Z225,Z4478,Z225,Z225⟩,⟨(R u121 Z1280 121),Z5202,(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨Z2221,(R Z6908 u95 95),Z2221,Z2221⟩,Z3211⟩,⟨⟨Z469,(R (R Z4745 u78 78) u79 79),Z469,Z469⟩,⟨Z1517,Z5580,Z1517,Z1517⟩,⟨Z2495,(R (R Z7201 u64 64) u128 128),Z2495,Z2495⟩,Z3550⟩,⟨⟨Z711,(R Z4874 u78 78),Z711,Z711⟩,⟨(R u4 Z1831 4),Z6044,(R u4 Z1831 4),(R u4 Z1831 4)⟩,⟨(R u117 Z2738 117),(R (R (R Z7659 u64 64) u95 95) u128 128),(R u117 Z2738 117),(R u117 Z2738 117)⟩,Z3806⟩⟩,⟨⟨⟨(R u4 (R u1 Z89 1) 4),(R (R Z4178 u86 86) u124 124),(R u4 (R u1 Z89 1) 4),(R u4 (R u1 Z89 1) 4)⟩,⟨Z1090,(R Z5041 u79 79),Z1090,Z1090⟩,⟨Z2057,Z6716,Z2057,Z2057⟩,(R u121 Z2942 121)⟩,⟨⟨Z317,Z4598,Z317,Z317⟩,⟨Z1338,Z5283,Z1338,Z1338⟩,⟨Z2242,(R (R Z6970 u64 64) u128 128),Z2242,Z2242⟩,Z3335⟩,⟨⟨(R u4 Z551 4),(R (R Z4767 u78 78) u86 86),(R u4 Z551 4),(R u4 Z551 4)⟩,⟨(R u96 Z1644 96),(R Z5699 u124 124),(R u96 Z1644 96),(R u96 Z1644 96)⟩,⟨Z2582,(R (R Z7319 u64 64) u128 128),Z2582,Z2582⟩,Z3633⟩,⟨⟨(R (R Z806 u78 78) u79 79),(R (R Z4904 u79 79) u86 86),(R (R Z806 u78 78) u79 79),(R (R Z806 u78 78) u79 79)⟩,⟨Z1871,Z6174,Z1871,Z1871⟩,⟨(R u53 Z2759 53),(R (R Z7753 u64 64) u128 128),(R u53 Z2759 53),(R u53 Z2759 53)⟩,Z3874⟩⟩,⟨⟨⟨(R u4 Z155 4),Z4236,(R u4 Z155 4),(R u4 Z155 4)⟩,⟨Z1155,(R Z5081 u86 86),Z1155,Z1155⟩,⟨(R u57 (R u45 Z2102 45) 57),Z6781,(R u57 (R u45 Z2102 45) 57),(R u57 (R u45 Z2102 45) 57)⟩,(R u121 (R u106 Z2982 106) 121)⟩,⟨⟨(R u4 Z353 4),Z4674,(R u4 Z353 4),(R u4 Z353 4)⟩,⟨(R (R Z1415 u27 27) u32 32),(R Z5387 u124 124),(R (R Z1415 u27 27) u32 32),(R (R Z1415 u27 27) u32 32)⟩,⟨(R Z2293 u124 124),(R (R (R Z7035 u47 47) u64 64) u128 128),(R Z2293 u124 124),(R Z2293 u124 124)⟩,Z3386⟩,⟨⟨(R u68 Z589 68),(R Z4793 u78 78),(R u68 Z589 68),(R u68 Z589 68)⟩,⟨Z1718,(R Z5844 u124 124),Z1718,Z1718⟩,⟨Z2645,(R Z7453 u95 95),Z2645,Z2645⟩,Z3716⟩,⟨⟨(R Z915 u86 86),(R Z4930 u79 79),(R Z915 u86 86),(R Z915 u86 86)⟩,⟨(R Z1948 u46 46),Z6310,(R Z1948 u46 46),(R Z1948 u46 46)⟩,⟨(R u53 Z2821 53),(R (R (R Z7831 u47 47) u64 64) u128 128),(R u53 Z2821 53),(R u53 Z2821 53)⟩,(R Z3982 u78 78)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),(R Z4058 u79 79),(R u1 Z13 1),(R u1 Z13 1)⟩,⟨(R u4 Z987 4),(R (R Z4976 u79 79) u124 124),(R u4 Z987 4),(R u4 Z987 4)⟩,⟨Z1977,(R (R Z6492 u64 64) u128 128),Z1977,Z1977⟩,(R (R u120 Z2907 120) u128 128)⟩,⟨⟨(R u1 Z180 1),Z4308,(R u1 Z180 1),(R u1 Z180 1)⟩,⟨(R u120 (R u96 Z1226 96) 120),(R (R Z5175 u86 86) u124 124),(R u120 (R u96 Z1226 96) 120),(R u120 (R u96 Z1226 96) 120)⟩,⟨(R u106 Z2183 106),(R (R Z6873 u64 64) u128 128),(R u106 Z2183 106),(R u106 Z2183 106)⟩,(R u121 (R u117 Z3149 117) 121)⟩,⟨⟨(R u65 Z421 65),Z4729,(R u65 Z421 65),(R u65 Z421 65)⟩,⟨(R Z1495 u95 95),Z5540,(R Z1495 u95 95),(R Z1495 u95 95)⟩,⟨Z2472,(R Z7140 u95 95),Z2472,Z2472⟩,Z3471⟩,⟨⟨Z660,(R Z4847 u78 78),Z660,Z660⟩,⟨Z1805,Z6002,Z1805,Z1805⟩,⟨(R Z2716 u124 124),(R Z7574 u46 46),(R Z2716 u124 124),(R Z2716 u124 124)⟩,Z3763⟩⟩,⟨⟨⟨(R u65 Z32 65),(R Z4120 u79 79),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u53 Z1032 53),(R Z5010 u79 79),(R u53 Z1032 53),(R u53 Z1032 53)⟩,⟨Z2024,(R (R Z6650 u64 64) u128 128),Z2024,Z2024⟩,(R u121 Z2930 121)⟩,⟨⟨Z250,(R Z4502 u124 124),Z250,Z250⟩,⟨Z1302,Z5224,Z1302,Z1302⟩,⟨Z2228,Z6917,Z2228,Z2228⟩,(R (R (R Z3235 u47 47) u61 61) u64 64)⟩,⟨⟨(R Z487 u78 78),(R (R Z4750 u78 78) u79 79),(R Z487 u78 78),(R Z487 u78 78)⟩,⟨(R Z1521 u32 32),Z5654,(R Z1521 u32 32),(R Z1521 u32 32)⟩,⟨(R Z2504 u128 128),(R (R Z7261 u46 46) u95 95),(R Z2504 u128 128),(R Z2504 u128 128)⟩,Z3586⟩,⟨⟨Z719,(R (R Z4886 u78 78) u124 124),Z719,Z719⟩,⟨(R u4 Z1837 4),Z6078,(R u4 Z1837 4),(R u4 Z1837 4)⟩,⟨(R u117 Z2742 117),(R (R Z7681 u64 64) u128 128),(R u117 Z2742 117),(R u117 Z2742 117)⟩,Z3830⟩⟩,⟨⟨⟨(R u68 (R u65 Z115 65) 68),(R Z4186 u86 86),(R u68 (R u65 Z115 65) 68),(R u68 (R u65 Z115 65) 68)⟩,⟨Z1098,(R Z5046 u79 79),Z1098,Z1098⟩,⟨Z2061,(R Z6728 u47 47),Z2061,Z2061⟩,Z2946⟩,⟨⟨(R Z332 u79 79),(R Z4610 u124 124),(R Z332 u79 79),(R Z332 u79 79)⟩,⟨(R u91 Z1375 91),Z5305,(R u91 Z1375 91),(R u91 Z1375 91)⟩,⟨Z2259,(R (R Z6991 u64 64) u128 128),Z2259,Z2259⟩,Z3352⟩,⟨⟨(R u4 Z560 4),(R Z4775 u78 78),(R u4 Z560 4),(R u4 Z560 4)⟩,⟨(R (R u96 (R Z1655 u95 95) 96) u128 128),Z5707,(R (R u96 (R Z1655 u95 95) 96) u128 128),(R (R u96 (R Z1655 u95 95) 96) u128 128)⟩,⟨Z2601,(R (R Z7361 u64 64) u128 128),Z2601,Z2601⟩,Z3642⟩,⟨⟨(R u65 Z843 65),(R (R Z4910 u79 79) u86 86),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R u53 (R u45 Z1891 45) 53),(R (R Z6230 u64 64) u128 128),(R u53 (R u45 Z1891 45) 53),(R u53 (R u45 Z1891 45) 53)⟩,⟨(R u53 Z2763 53),(R (R (R Z7767 u47 47) u64 64) u128 128),(R u53 Z2763 53),(R u53 Z2763 53)⟩,Z3878⟩⟩,⟨⟨⟨(R u68 Z161 68),Z4246,(R u68 Z161 68),(R u68 Z161 68)⟩,⟨Z1162,(R Z5106 u86 86),Z1162,Z1162⟩,⟨(R u121 Z2123 121),(R (R Z6792 u64 64) u128 128),(R u121 Z2123 121),(R u121 Z2123 121)⟩,(R u57 Z3002 57)⟩,⟨⟨(R u68 Z367 68),Z4686,(R u68 Z367 68),(R u68 Z367 68)⟩,⟨(R u91 Z1422 91),(R Z5405 u124 124),(R u91 Z1422 91),(R u91 Z1422 91)⟩,⟨(R (R (R (R u45 Z2319 45) u46 46) u47 47) u61 61),(R Z7064 u46 46),(R (R (R (R u45 Z2319 45) u46 46) u47 47) u61 61),(R (R (R (R u45 Z2319 45) u46 46) u47 47) u61 61)⟩,Z3415⟩,⟨⟨Z599,(R Z4798 u78 78),Z599,Z599⟩,⟨(R u106 Z1740 106),(R Z5860 u124 124),(R u106 Z1740 106),(R u106 Z1740 106)⟩,⟨Z2659,(R (R Z7458 u47 47) u95 95),Z2659,Z2659⟩,Z3725⟩,⟨⟨Z940,(R Z4935 u79 79),Z940,Z940⟩,⟨Z1954,Z6330,Z1954,Z1954⟩,⟨(R u120 (R u117 Z2835 117) 120),(R (R Z7843 u46 46) u47 47),(R u120 (R u117 Z2835 117) 120),(R u120 (R u117 Z2835 117) 120)⟩,(R Z3987 u78 78)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R Z4086 u79 79),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R u68 Z1002 68),(R Z4993 u79 79),(R u68 Z1002 68),(R u68 Z1002 68)⟩,⟨(R Z2001 u47 47),Z6538,(R Z2001 u47 47),(R Z2001 u47 47)⟩,(R (R u120 Z2911 120) u128 128)⟩,⟨⟨(R u65 Z206 65),Z4376,(R u65 Z206 65),(R u65 Z206 65)⟩,⟨(R u121 (R u91 Z1265 91) 121),(R Z5181 u86 86),(R u121 (R u91 Z1265 91) 121),(R u121 (R u91 Z1265 91) 121)⟩,⟨(R u106 Z2187 106),(R (R (R Z6880 u46 46) u64 64) u128 128),(R u106 Z2187 106),(R u106 Z2187 106)⟩,(R (R (R Z3181 u46 46) u61 61) u64 64)⟩,⟨⟨(R u65 Z428 65),(R (R (R Z4733 u78 78) u79 79) u86 86),(R u65 Z428 65),(R u65 Z428 65)⟩,⟨(R Z1499 u95 95),Z5567,(R Z1499 u95 95),(R Z1499 u95 95)⟩,⟨Z2481,(R (R (R Z7171 u47 47) u64 64) u128 128),Z2481,Z2481⟩,Z3503⟩,⟨⟨Z669,(R Z4854 u78 78),Z669,Z669⟩,⟨Z1815,(R Z6018 u47 47),Z1815,Z1815⟩,⟨(R u53 Z2726 53),(R Z7593 u46 46),(R u53 Z2726 53),(R u53 Z2726 53)⟩,Z3784⟩⟩,⟨⟨⟨(R u4 (R u1 Z36 1) 4),(R Z4128 u86 86),(R u4 (R u1 Z36 1) 4),(R u4 (R u1 Z36 1) 4)⟩,⟨(R u117 Z1065 117),(R Z5024 u79 79),(R u117 Z1065 117),(R u117 Z1065 117)⟩,⟨Z2028,Z6682,Z2028,Z2028⟩,(R u121 Z2934 121)⟩,⟨⟨(R Z277 u86 86),Z4526,(R Z277 u86 86),(R Z277 u86 86)⟩,⟨Z1322,Z5233,Z1322,Z1322⟩,⟨Z2234,(R Z6937 u95 95),Z2234,Z2234⟩,(R (R Z3260 u95 95) u128 128)⟩,⟨⟨(R Z517 u27 27),(R (R Z4756 u78 78) u86 86),(R Z517 u27 27),(R Z517 u27 27)⟩,⟨(R u96 Z1539 96),Z5675,(R u96 Z1539 96),(R u96 Z1539 96)⟩,⟨(R u57 (R u53 Z2518 53) 57),(R (R (R Z7291 u47 47) u64 64) u128 128),(R u57 (R u53 Z2518 53) 57),(R u57 (R u53 Z2518 53) 57)⟩,Z3594⟩,⟨⟨Z760,(R Z4892 u78 78),Z760,Z760⟩,⟨(R u68 Z1853 68),Z6106,(R u68 Z1853 68),(R u68 Z1853 68)⟩,⟨(R u117 Z2747 117),(R (R Z7696 u64 64) u128 128),(R u117 Z2747 117),(R u117 Z2747 117)⟩,Z3858⟩⟩,⟨⟨⟨(R u4 Z144 4),Z4200,(R u4 Z144 4),(R u4 Z144 4)⟩,⟨Z1129,(R (R Z5054 u79 79) u124 124),Z1129,Z1129⟩,⟨(R u120 Z2068 120),(R Z6745 u47 47),(R u120 Z2068 120),(R u120 Z2068 120)⟩,(R u57 Z2951 57)⟩,⟨⟨(R u4 Z339 4),Z4618,(R u4 Z339 4),(R u4 Z339 4)⟩,⟨(R u91 Z1387 91),(R Z5337 u124 124),(R u91 Z1387 91),(R u91 Z1387 91)⟩,⟨(R Z2268 u42 42),(R (R Z7006 u47 47) u95 95),(R Z2268 u42 42),(R Z2268 u42 42)⟩,Z3359⟩,⟨⟨(R u4 Z566 4),(R (R Z4781 u78 78) u124 124),(R u4 Z566 4),(R u4 Z566 4)⟩,⟨Z1659,Z5752,Z1659,Z1659⟩,⟨Z2608,(R (R (R Z7394 u46 46) u64 64) u128 128),Z2608,Z2608⟩,Z3671⟩,⟨⟨Z864,(R (R Z4916 u79 79) u86 86),Z864,Z864⟩,⟨(R u117 Z1909 117),Z6254,(R u117 Z1909 117),(R u117 Z1909 117)⟩,⟨(R u117 Z2784 117),(R (R (R (R Z7793 u46 46) u64 64) u95 95) u128 128),(R u117 Z2784 117),(R u117 Z2784 117)⟩,Z3882⟩⟩,⟨⟨⟨(R u68 Z165 68),Z4252,(R u68 Z165 68),(R u68 Z165 68)⟩,⟨(R Z1177 u95 95),(R (R Z5112 u86 86) u124 124),(R Z1177 u95 95),(R Z1177 u95 95)⟩,⟨(R u106 Z2166 106),Z6801,(R u106 Z2166 106),(R u106 Z2166 106)⟩,(R u121 Z3036 121)⟩,⟨⟨(R u68 Z377 68),(R Z4698 u124 124),(R u68 Z377 68),(R u68 Z377 68)⟩,⟨(R u96 Z1431 96),Z5411,(R u96 Z1431 96),(R u96 Z1431 96)⟩,⟨(R u106 Z2386 106),Z7074,(R u106 Z2386 106),(R u106 Z2386 106)⟩,Z3424⟩,⟨⟨(R u45 Z615 45),(R Z4819 u78 78),(R u45 Z615 45),(R u45 Z615 45)⟩,⟨(R u106 Z1755 106),Z5868,(R u106 Z1755 106),(R u106 Z1755 106)⟩,⟨Z2666,(R (R (R Z7487 u47 47) u64 64) u128 128),Z2666,Z2666⟩,Z3730⟩,⟨⟨Z956,(R Z4945 u79 79),Z956,Z956⟩,⟨Z1963,(R (R Z6346 u64 64) u128 128),Z1963,Z1963⟩,⟨(R u117 Z2845 117),(R (R (R Z7852 u47 47) u64 64) u128 128),(R u117 Z2845 117),(R u117 Z2845 117)⟩,(R Z4014 u78 78)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R Z4103 u79 79),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u68 Z1010 68),(R (R Z4999 u79 79) u124 124),(R u68 Z1010 68),(R u68 Z1010 68)⟩,⟨Z2008,Z6562,Z2008,Z2008⟩,(R u57 Z2918 57)⟩,⟨⟨(R u65 Z213 65),Z4414,(R u65 Z213 65),(R u65 Z213 65)⟩,⟨(R u121 (R u91 Z1274 91) 121),(R Z5186 u86 86),(R u121 (R u91 Z1274 91) 121),(R u121 (R u91 Z1274 91) 121)⟩,⟨(R Z2210 u47 47),(R (R Z6900 u64 64) u128 128),(R Z2210 u47 47),(R Z2210 u47 47)⟩,(R Z3206 u128 128)⟩,⟨⟨Z440,(R (R Z4739 u78 78) u79 79),Z440,Z440⟩,⟨Z1507,(R Z5574 u124 124),Z1507,Z1507⟩,⟨Z2487,(R Z7193 u95 95),Z2487,Z2487⟩,Z3534⟩,⟨⟨Z706,(R Z4869 u78 78),Z706,Z706⟩,⟨(R u4 Z1822 4),Z6036,(R u4 Z1822 4),(R u4 Z1822 4)⟩,⟨(R u53 Z2732 53),(R Z7639 u46 46),(R u53 Z2732 53),(R u53 Z2732 53)⟩,Z3800⟩⟩,⟨⟨⟨(R u68 (R u65 Z62 65) 68),(R Z4146 u86 86),(R u68 (R u65 Z62 65) 68),(R u68 (R u65 Z62 65) 68)⟩,⟨Z1079,(R Z5036 u79 79),Z1079,Z1079⟩,⟨Z2041,(R Z6702 u47 47),Z2041,Z2041⟩,(R u121 Z2938 121)⟩,⟨⟨Z291,Z4546,Z291,Z291⟩,⟨Z1334,Z5256,Z1334,Z1334⟩,⟨Z2238,(R (R Z6945 u64 64) u128 128),Z2238,Z2238⟩,Z3321⟩,⟨⟨(R u91 Z535 91),(R (R Z4762 u78 78) u86 86),(R u91 Z535 91),(R u91 Z535 91)⟩,⟨Z1569,(R Z5690 u124 124),Z1569,Z1569⟩,⟨(R u121 (R u117 Z2551 117) 121),Z7302,(R u121 (R u117 Z2551 117) 121),(R u121 (R u117 Z2551 117) 121)⟩,Z3611⟩,⟨⟨(R Z783 u32 32),(R Z4897 u78 78),(R Z783 u32 32),(R Z783 u32 32)⟩,⟨(R u68 Z1860 68),Z6162,(R u68 Z1860 68),(R u68 Z1860 68)⟩,⟨(R u117 Z2751 117),(R (R (R Z7731 u47 47) u64 64) u128 128),(R u117 Z2751 117),(R u117 Z2751 117)⟩,Z3862⟩⟩,⟨⟨⟨(R u4 Z148 4),Z4218,(R u4 Z148 4),(R u4 Z148 4)⟩,⟨Z1146,(R (R Z5070 u86 86) u124 124),Z1146,Z1146⟩,⟨(R u120 Z2076 120),(R Z6775 u46 46),(R u120 Z2076 120),(R u120 Z2076 120)⟩,(R u121 (R u106 Z2978 106) 121)⟩,⟨⟨(R u4 Z346 4),(R Z4662 u124 124),(R u4 Z346 4),(R u4 Z346 4)⟩,⟨(R (R u91 Z1392 91) u95 95),(R Z5360 u124 124),(R (R u91 Z1392 91) u95 95),(R (R u91 Z1392 91) u95 95)⟩,⟨Z2273,(R (R Z7021 u64 64) u128 128),Z2273,Z2273⟩,Z3380⟩,⟨⟨(R u68 Z581 68),(R Z4787 u78 78),(R u68 Z581 68),(R u68 Z581 68)⟩,⟨(R u65 Z1698 65),(R Z5815 u124 124),(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨Z2623,(R (R Z7433 u64 64) u128 128),Z2623,Z2623⟩,Z3689⟩,⟨⟨Z905,(R Z4921 u79 79),Z905,Z905⟩,⟨Z1931,Z6294,Z1931,Z1931⟩,⟨(R u53 Z2817 53),Z7810,(R u53 Z2817 53),(R u53 Z2817 53)⟩,Z3886⟩⟩,⟨⟨⟨(R u68 Z169 68),Z4278,(R u68 Z169 68),(R u68 Z169 68)⟩,⟨Z1182,(R Z5132 u86 86),Z1182,Z1182⟩,⟨(R u106 Z2175 106),(R Z6844 u46 46),(R u106 Z2175 106),(R u106 Z2175 106)⟩,(R u121 (R u91 Z3040 91) 121)⟩,⟨⟨Z387,Z4706,Z387,Z387⟩,⟨(R Z1469 u61 61),Z5521,(R Z1469 u61 61),(R Z1469 u61 61)⟩,⟨Z2433,(R (R Z7094 u64 64) u128 128),Z2433,Z2433⟩,Z3430⟩,⟨⟨(R (R (R Z648 u78 78) u79 79) u109 109),(R Z4824 u78 78),(R (R (R Z648 u78 78) u79 79) u109 109),(R (R (R Z648 u78 78) u79 79) u109 109)⟩,⟨Z1787,Z5962,Z1787,Z1787⟩,⟨Z2681,(R Z7518 u46 46),Z2681,Z2681⟩,Z3737⟩,⟨⟨Z970,(R Z4950 u79 79),Z970,Z970⟩,⟨Z1968,Z6378,Z1968,Z1968⟩,(R u120 Z2891 120),(R Z4032 u78 78)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),(R (R Z4050 u79 79) u86 86),(R u1 Z9 1),(R u1 Z9 1)⟩,⟨(R u4 Z982 4),(R Z4972 u79 79),(R u4 Z982 4),(R u4 Z982 4)⟩,⟨Z1974,(R (R Z6446 u64 64) u128 128),Z1974,Z1974⟩,(R u120 Z2901 120)⟩,⟨⟨(R u68 Z174 68),(R Z4303 u124 124),(R u68 Z174 68),(R u68 Z174 68)⟩,⟨(R u96 Z1213 96),(R Z5146 u86 86),(R u96 Z1213 96),(R u96 Z1213 96)⟩,⟨(R u106 Z2180 106),(R (R Z6852 u46 46) u95 95),(R u106 Z2180 106),(R u106 Z2180 106)⟩,(R Z3075 u64 64)⟩,⟨⟨(R u1 Z398 1),(R Z4724 u124 124),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨Z1479,Z5531,Z1479,Z1479⟩,⟨(R (R Z2451 u79 79) u109 109),(R (R Z7136 u64 64) u128 128),(R (R Z2451 u79 79) u109 109),(R (R Z2451 u79 79) u109 109)⟩,Z3458⟩,⟨⟨Z655,(R Z4843 u78 78),Z655,Z655⟩,⟨Z1799,Z5982,Z1799,Z1799⟩,⟨(R u120 Z2699 120),(R (R Z7545 u64 64) u128 128),(R u120 Z2699 120),(R u120 Z2699 120)⟩,Z3758⟩⟩,⟨⟨⟨(R u65 Z29 65),(R Z4116 u79 79),(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z1023,(R Z5006 u79 79),Z1023,Z1023⟩,⟨Z2020,(R (R Z6626 u64 64) u128 128),Z2020,Z2020⟩,(R u57 Z2927 57)⟩,⟨⟨Z228,Z4486,Z228,Z228⟩,⟨Z1288,(R Z5205 u124 124),Z1288,Z1288⟩,⟨Z2222,(R Z6913 u46 46),Z2222,Z2222⟩,(R (R (R Z3232 u47 47) u61 61) u64 64)⟩,⟨⟨(R u106 Z470 106),(R (R Z4746 u78 78) u79 79),(R u106 Z470 106),(R u106 Z470 106)⟩,⟨Z1518,(R Z5584 u124 124),Z1518,Z1518⟩,⟨Z2498,(R (R Z7214 u64 64) u128 128),Z2498,Z2498⟩,Z3568⟩,⟨⟨Z713,(R Z4875 u78 78),Z713,Z713⟩,⟨(R u4 Z1833 4),Z6054,(R u4 Z1833 4),(R u4 Z1833 4)⟩,⟨(R u117 Z2739 117),(R (R Z7666 u64 64) u128 128),(R u117 Z2739 117),(R u117 Z2739 117)⟩,Z3808⟩⟩,⟨⟨⟨(R u4 (R u1 Z90 1) 4),(R (R Z4180 u86 86) u124 124),(R u4 (R u1 Z90 1) 4),(R u4 (R u1 Z90 1) 4)⟩,⟨Z1091,(R Z5042 u79 79),Z1091,Z1091⟩,⟨Z2058,Z6717,Z2058,Z2058⟩,(R u121 Z2943 121)⟩,⟨⟨(R Z328 u79 79),Z4600,(R Z328 u79 79),(R Z328 u79 79)⟩,⟨Z1339,(R Z5295 u124 124),Z1339,Z1339⟩,⟨Z2247,(R Z6978 u46 46),Z2247,Z2247⟩,Z3337⟩,⟨⟨(R u4 Z554 4),(R Z4768 u78 78),(R u4 Z554 4),(R u4 Z554 4)⟩,⟨(R u96 Z1646 96),Z5700,(R u96 Z1646 96),(R u96 Z1646 96)⟩,⟨Z2585,(R (R Z7342 u64 64) u128 128),Z2585,Z2585⟩,Z3635⟩,⟨⟨Z811,(R (R Z4905 u79 79) u86 86),Z811,Z811⟩,⟨(R u53 Z1874 53),Z6176,(R u53 Z1874 53),(R u53 Z1874 53)⟩,⟨(R u53 Z2760 53),(R (R Z7758 u64 64) u128 128),(R u53 Z2760 53),(R u53 Z2760 53)⟩,Z3875⟩⟩,⟨⟨⟨(R u4 Z157 4),(R Z4242 u124 124),(R u4 Z157 4),(R u4 Z157 4)⟩,⟨Z1156,(R (R Z5085 u86 86) u124 124),Z1156,Z1156⟩,⟨(R u121 (R u106 Z2112 106) 121),Z6785,(R u121 (R u106 Z2112 106) 121),(R u121 (R u106 Z2112 106) 121)⟩,Z2999⟩,⟨⟨(R u68 Z361 68),Z4676,(R u68 Z361 68),(R u68 Z361 68)⟩,⟨(R (R Z1419 u27 27) u32 32),(R Z5400 u124 124),(R (R Z1419 u27 27) u32 32),(R (R Z1419 u27 27) u32 32)⟩,⟨(R u45 Z2313 45),(R (R Z7036 u64 64) u128 128),(R u45 Z2313 45),(R u45 Z2313 45)⟩,Z3390⟩,⟨⟨(R u68 Z590 68),(R Z4794 u78 78),(R u68 Z590 68),(R u68 Z590 68)⟩,⟨Z1724,(R Z5850 u124 124),Z1724,Z1724⟩,⟨Z2646,(R Z7455 u95 95),Z2646,Z2646⟩,Z3718⟩,⟨⟨(R Z916 u86 86),(R Z4931 u79 79),(R Z916 u86 86),(R Z916 u86 86)⟩,⟨(R Z1949 u46 46),Z6318,(R Z1949 u46 46),(R Z1949 u46 46)⟩,⟨(R u53 Z2822 53),Z7835,(R u53 Z2822 53),(R u53 Z2822 53)⟩,(R Z3984 u78 78)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),(R Z4060 u79 79),(R u1 Z14 1),(R u1 Z14 1)⟩,⟨(R u4 Z989 4),(R Z4977 u79 79),(R u4 Z989 4),(R u4 Z989 4)⟩,⟨Z1984,Z6514,Z1984,Z1984⟩,(R u120 Z2908 120)⟩,⟨⟨(R u1 Z181 1),Z4310,(R u1 Z181 1),(R u1 Z181 1)⟩,⟨(R u120 (R u96 Z1228 96) 120),(R Z5176 u86 86),(R u120 (R u96 Z1228 96) 120),(R u120 (R u96 Z1228 96) 120)⟩,⟨(R u106 Z2184 106),Z6876,(R u106 Z2184 106),(R u106 Z2184 106)⟩,Z3158⟩,⟨⟨(R u65 Z422 65),Z4730,(R u65 Z422 65),(R u65 Z422 65)⟩,⟨(R Z1496 u95 95),Z5554,(R Z1496 u95 95),(R Z1496 u95 95)⟩,⟨(R (R (R Z2475 u46 46) u47 47) u64 64),(R (R (R Z7144 u64 64) u95 95) u128 128),(R (R (R Z2475 u46 46) u47 47) u64 64),(R (R (R Z2475 u46 46) u47 47) u64 64)⟩,Z3472⟩,⟨⟨Z663,(R Z4848 u78 78),Z663,Z663⟩,⟨Z1808,Z6006,Z1808,Z1808⟩,⟨(R u53 Z2721 53),(R Z7575 u47 47),(R u53 Z2721 53),(R u53 Z2721 53)⟩,Z3778⟩⟩,⟨⟨⟨(R u65 Z33 65),(R Z4122 u86 86),(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R u53 Z1038 53),(R Z5011 u79 79),(R u53 Z1038 53),(R u53 Z1038 53)⟩,⟨Z2025,Z6654,Z2025,Z2025⟩,(R u121 Z2931 121)⟩,⟨⟨Z251,Z4506,Z251,Z251⟩,⟨Z1305,Z5226,Z1305,Z1305⟩,⟨Z2230,(R Z6923 u95 95),Z2230,Z2230⟩,(R (R Z3237 u47 47) u61 61)⟩,⟨⟨Z493,(R (R Z4751 u78 78) u86 86),Z493,Z493⟩,⟨(R u96 Z1527 96),(R Z5660 u124 124),(R u96 Z1527 96),(R u96 Z1527 96)⟩,⟨(R Z2505 u128 128),(R (R (R Z7264 u64 64) u95 95) u128 128),(R Z2505 u128 128),(R Z2505 u128 128)⟩,Z3587⟩,⟨⟨Z722,(R Z4887 u78 78),Z722,Z722⟩,⟨(R u4 Z1838 4),(R Z6092 u47 47),(R u4 Z1838 4),(R u4 Z1838 4)⟩,⟨(R u117 Z2743 117),(R (R (R Z7684 u46 46) u64 64) u128 128),(R u117 Z2743 117),(R u117 Z2743 117)⟩,Z3833⟩⟩,⟨⟨⟨(R u68 (R u65 Z116 65) 68),(R Z4188 u86 86),(R u68 (R u65 Z116 65) 68),(R u68 (R u65 Z116 65) 68)⟩,⟨Z1100,(R (R Z5048 u79 79) u124 124),Z1100,Z1100⟩,⟨(R u120 Z2062 120),(R (R Z6730 u64 64) u128 128),(R u120 Z2062 120),(R u120 Z2062 120)⟩,(R u57 Z2947 57)⟩,⟨⟨(R Z333 u79 79),(R Z4612 u124 124),(R Z333 u79 79),(R Z333 u79 79)⟩,⟨(R u91 Z1376 91),(R Z5310 u124 124),(R u91 Z1376 91),(R u91 Z1376 91)⟩,⟨Z2261,(R Z6997 u46 46),Z2261,Z2261⟩,Z3353⟩,⟨⟨(R u4 Z561 4),(R Z4777 u78 78),(R u4 Z561 4),(R u4 Z561 4)⟩,⟨(R (R u96 (R Z1656 u95 95) 96) u128 128),(R Z5722 u124 124),(R (R u96 (R Z1656 u95 95) 96) u128 128),(R (R u96 (R Z1656 u95 95) 96) u128 128)⟩,⟨Z2602,(R (R Z7367 u47 47) u95 95),Z2602,Z2602⟩,Z3644⟩,⟨⟨(R u65 Z845 65),(R (R Z4912 u79 79) u86 86),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨(R u117 Z1900 117),(R (R Z6232 u64 64) u128 128),(R u117 Z1900 117),(R u117 Z1900 117)⟩,⟨(R u120 (R u117 Z2780 117) 120),(R (R Z7768 u64 64) u128 128),(R u120 (R u117 Z2780 117) 120),(R u120 (R u117 Z2780 117) 120)⟩,Z3879⟩⟩,⟨⟨⟨(R u68 Z162 68),Z4247,(R u68 Z162 68),(R u68 Z162 68)⟩,⟨Z1165,(R Z5108 u86 86),Z1165,Z1165⟩,⟨(R u121 Z2125 121),Z6796,(R u121 Z2125 121),(R u121 Z2125 121)⟩,(R u57 Z3010 57)⟩,⟨⟨(R u68 Z371 68),Z4688,(R u68 Z371 68),(R u68 Z371 68)⟩,⟨(R u91 Z1423 91),Z5407,(R u91 Z1423 91),(R u91 Z1423 91)⟩,⟨(R (R (R u45 Z2320 45) u46 46) u61 61),(R Z7065 u47 47),(R (R (R u45 Z2320 45) u46 46) u61 61),(R (R (R u45 Z2320 45) u46 46) u61 61)⟩,Z3417⟩,⟨⟨Z602,(R Z4814 u78 78),Z602,Z602⟩,⟨(R u106 Z1746 106),(R Z5861 u124 124),(R u106 Z1746 106),(R u106 Z1746 106)⟩,⟨Z2660,(R (R (R Z7460 u64 64) u95 95) u128 128),Z2660,Z2660⟩,Z3726⟩,⟨⟨(R u91 Z948 91),(R Z4936 u79 79),(R u91 Z948 91),(R u91 Z948 91)⟩,⟨Z1957,(R Z6334 u46 46),Z1957,Z1957⟩,⟨(R u120 (R u117 Z2836 117) 120),(R (R (R Z7845 u46 46) u64 64) u128 128),(R u120 (R u117 Z2836 117) 120),(R u120 (R u117 Z2836 117) 120)⟩,(R Z3988 u78 78)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R Z4088 u79 79),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R u68 Z1004 68),(R Z4995 u79 79),(R u68 Z1004 68),(R u68 Z1004 68)⟩,⟨(R Z2003 u47 47),Z6542,(R Z2003 u47 47),(R Z2003 u47 47)⟩,(R u57 Z2914 57)⟩,⟨⟨(R u65 Z207 65),Z4378,(R u65 Z207 65),(R u65 Z207 65)⟩,⟨(R u121 Z1268 121),(R Z5182 u86 86),(R u121 Z1268 121),(R u121 Z1268 121)⟩,⟨(R u106 Z2188 106),(R (R (R Z6882 u47 47) u64 64) u128 128),(R u106 Z2188 106),(R u106 Z2188 106)⟩,(R (R (R Z3182 u46 46) u61 61) u64 64)⟩,⟨⟨(R u65 Z430 65),(R (R Z4734 u78 78) u79 79),(R u65 Z430 65),(R u65 Z430 65)⟩,⟨Z1500,(R Z5569 u124 124),Z1500,Z1500⟩,⟨Z2482,Z7173,Z2482,Z2482⟩,Z3527⟩,⟨⟨(R Z676 u46 46),(R (R Z4856 u78 78) u124 124),(R Z676 u46 46),(R Z676 u46 46)⟩,⟨Z1816,Z6022,Z1816,Z1816⟩,⟨(R u53 Z2728 53),(R (R Z7596 u64 64) u128 128),(R u53 Z2728 53),(R u53 Z2728 53)⟩,Z3787⟩⟩,⟨⟨⟨(R u4 (R u1 Z37 1) 4),(R Z4134 u86 86),(R u4 (R u1 Z37 1) 4),(R u4 (R u1 Z37 1) 4)⟩,⟨(R u117 Z1067 117),(R (R Z5026 u79 79) u124 124),(R u117 Z1067 117),(R u117 Z1067 117)⟩,⟨Z2029,(R (R Z6686 u64 64) u128 128),Z2029,Z2029⟩,(R u121 Z2935 121)⟩,⟨⟨(R (R Z279 u78 78) u86 86),Z4530,(R (R Z279 u78 78) u86 86),(R (R Z279 u78 78) u86 86)⟩,⟨Z1326,Z5234,Z1326,Z1326⟩,⟨Z2235,Z6940,Z2235,Z2235⟩,(R (R Z3261 u95 95) u128 128)⟩,⟨⟨(R Z518 u27 27),(R (R Z4757 u78 78) u86 86),(R Z518 u27 27),(R Z518 u27 27)⟩,⟨(R (R Z1551 u78 78) u86 86),(R Z5677 u124 124),(R (R Z1551 u78 78) u86 86),(R (R Z1551 u78 78) u86 86)⟩,⟨(R u121 (R u117 Z2538 117) 121),(R Z7298 u95 95),(R u121 (R u117 Z2538 117) 121),(R u121 (R u117 Z2538 117) 121)⟩,Z3595⟩,⟨⟨Z762,(R Z4893 u78 78),Z762,Z762⟩,⟨(R u68 Z1854 68),Z6110,(R u68 Z1854 68),(R u68 Z1854 68)⟩,⟨(R u117 Z2748 117),(R (R (R Z7704 u64 64) u95 95) u128 128),(R u117 Z2748 117),(R u117 Z2748 117)⟩,Z3859⟩⟩,⟨⟨⟨(R u4 Z145 4),Z4206,(R u4 Z145 4),(R u4 Z145 4)⟩,⟨Z1134,(R (R Z5055 u79 79) u124 124),Z1134,Z1134⟩,⟨(R u120 Z2070 120),(R (R Z6747 u64 64) u128 128),(R u120 Z2070 120),(R u120 Z2070 120)⟩,(R u57 Z2953 57)⟩,⟨⟨(R u4 Z340 4),Z4620,(R u4 Z340 4),(R u4 Z340 4)⟩,⟨(R (R u91 Z1388 91) u95 95),Z5338,(R (R u91 Z1388 91) u95 95),(R (R u91 Z1388 91) u95 95)⟩,⟨(R u106 Z2269 106),(R (R (R Z7008 u64 64) u95 95) u128 128),(R u106 Z2269 106),(R u106 Z2269 106)⟩,Z3373⟩,⟨⟨(R u68 Z574 68),(R Z4782 u78 78),(R u68 Z574 68),(R u68 Z574 68)⟩,⟨(R u1 Z1663 1),(R Z5799 u124 124),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨Z2610,(R (R (R Z7396 u47 47) u64 64) u128 128),Z2610,Z2610⟩,Z3675⟩,⟨⟨Z877,(R (R (R Z4918 u79 79) u86 86) u124 124),Z877,Z877⟩,⟨(R u117 Z1913 117),(R Z6278 u46 46),(R u117 Z1913 117),(R u117 Z1913 117)⟩,⟨(R u117 Z2785 117),(R (R (R (R Z7795 u47 47) u64 64) u95 95) u128 128),(R u117 Z2785 117),(R u117 Z2785 117)⟩,Z3883⟩⟩,⟨⟨⟨(R u68 Z166 68),Z4258,(R u68 Z166 68),(R u68 Z166 68)⟩,⟨(R Z1179 u95 95),(R Z5113 u86 86),(R Z1179 u95 95),(R Z1179 u95 95)⟩,⟨(R u106 Z2167 106),(R (R Z6805 u64 64) u128 128),(R u106 Z2167 106),(R u106 Z2167 106)⟩,(R u121 Z3037 121)⟩,⟨⟨(R u68 Z378 68),(R Z4700 u124 124),(R u68 Z378 68),(R u68 Z378 68)⟩,⟨(R u96 Z1432 96),(R Z5415 u124 124),(R u96 Z1432 96),(R u96 Z1432 96)⟩,⟨(R u106 Z2391 106),Z7077,(R u106 Z2391 106),(R u106 Z2391 106)⟩,Z3425⟩,⟨⟨Z620,(R Z4820 u78 78),Z620,Z620⟩,⟨Z1761,(R Z5872 u124 124),Z1761,Z1761⟩,⟨Z2668,(R (R Z7500 u64 64) u128 128),Z2668,Z2668⟩,Z3732⟩,⟨⟨(R u91 Z958 91),(R Z4946 u79 79),(R u91 Z958 91),(R u91 Z958 91)⟩,⟨Z1965,(R (R Z6348 u64 64) u128 128),Z1965,Z1965⟩,(R u117 Z2846 117),(R Z4016 u78 78)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R Z4104 u79 79),(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R u68 Z1012 68),(R Z5000 u79 79),(R u68 Z1012 68),(R u68 Z1012 68)⟩,⟨Z2010,(R (R Z6566 u64 64) u128 128),Z2010,Z2010⟩,(R u57 Z2920 57)⟩,⟨⟨(R u65 Z214 65),Z4416,(R u65 Z214 65),(R u65 Z214 65)⟩,⟨(R u121 (R u91 Z1276 91) 121),(R (R Z5190 u86 86) u124 124),(R u121 (R u91 Z1276 91) 121),(R u121 (R u91 Z1276 91) 121)⟩,⟨(R Z2212 u47 47),Z6901,(R Z2212 u47 47),(R Z2212 u47 47)⟩,(R Z3207 u128 128)⟩,⟨⟨Z461,(R (R Z4740 u78 78) u79 79),Z461,Z461⟩,⟨Z1508,Z5575,Z1508,Z1508⟩,⟨Z2489,Z7197,Z2489,Z2489⟩,Z3540⟩,⟨⟨Z707,(R Z4870 u78 78),Z707,Z707⟩,⟨(R u4 Z1825 4),Z6038,(R u4 Z1825 4),(R u4 Z1825 4)⟩,⟨(R u53 Z2735 53),(R (R Z7642 u64 64) u128 128),(R u53 Z2735 53),(R u53 Z2735 53)⟩,Z3801⟩⟩,⟨⟨⟨(R u68 (R u65 Z63 65) 68),(R Z4154 u86 86),(R u68 (R u65 Z63 65) 68),(R u68 (R u65 Z63 65) 68)⟩,⟨Z1087,(R Z5037 u79 79),Z1087,Z1087⟩,⟨Z2052,(R (R (R Z6706 u47 47) u64 64) u128 128),Z2052,Z2052⟩,(R u121 Z2939 121)⟩,⟨⟨Z301,Z4550,Z301,Z301⟩,⟨Z1335,(R Z5265 u124 124),Z1335,Z1335⟩,⟨Z2239,(R (R Z6958 u64 64) u128 128),Z2239,Z2239⟩,Z3327⟩,⟨⟨(R Z541 u79 79),(R (R Z4763 u78 78) u86 86),(R Z541 u79 79),(R Z541 u79 79)⟩,⟨Z1573,Z5692,Z1573,Z1573⟩,⟨Z2560,(R Z7303 u46 46),Z2560,Z2560⟩,Z3613⟩,⟨⟨(R Z784 u32 32),(R (R Z4901 u78 78) u124 124),(R Z784 u32 32),(R Z784 u32 32)⟩,⟨(R u68 Z1862 68),(R (R Z6168 u64 64) u128 128),(R u68 Z1862 68),(R u68 Z1862 68)⟩,⟨(R u117 Z2752 117),(R (R Z7737 u46 46) u95 95),(R u117 Z2752 117),(R u117 Z2752 117)⟩,Z3866⟩⟩,⟨⟨⟨(R u4 Z150 4),Z4220,(R u4 Z150 4),(R u4 Z150 4)⟩,⟨Z1149,(R Z5071 u86 86),Z1149,Z1149⟩,⟨Z2078,(R Z6776 u47 47),Z2078,Z2078⟩,(R u121 Z2979 121)⟩,⟨⟨(R u4 Z347 4),(R Z4664 u124 124),(R u4 Z347 4),(R u4 Z347 4)⟩,⟨(R (R u91 Z1393 91) u95 95),Z5361,(R (R u91 Z1393 91) u95 95),(R (R u91 Z1393 91) u95 95)⟩,⟨Z2275,(R (R Z7026 u64 64) u128 128),Z2275,Z2275⟩,Z3382⟩,⟨⟨(R u68 Z583 68),(R Z4788 u78 78),(R u68 Z583 68),(R u68 Z583 68)⟩,⟨(R u65 Z1700 65),Z5816,(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨Z2634,Z7439,Z2634,Z2634⟩,Z3691⟩,⟨⟨(R Z911 u86 86),(R Z4923 u79 79),(R Z911 u86 86),(R Z911 u86 86)⟩,⟨Z1937,Z6298,Z1937,Z1937⟩,⟨(R u53 Z2818 53),(R (R (R Z7814 u46 46) u64 64) u128 128),(R u53 Z2818 53),(R u53 Z2818 53)⟩,Z3967⟩⟩,⟨⟨⟨(R u68 Z170 68),Z4290,(R u68 Z170 68),(R u68 Z170 68)⟩,⟨Z1183,(R (R Z5135 u86 86) u124 124),Z1183,Z1183⟩,⟨(R u106 Z2176 106),(R (R Z6847 u64 64) u128 128),(R u106 Z2176 106),(R u106 Z2176 106)⟩,(R u121 (R u91 Z3041 91) 121)⟩,⟨⟨(R u1 Z389 1),Z4708,(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R Z1470 u61 61),Z5523,(R Z1470 u61 61),(R Z1470 u61 61)⟩,⟨Z2435,(R (R Z7117 u64 64) u128 128),Z2435,Z2435⟩,Z3443⟩,⟨⟨(R (R (R Z649 u78 78) u79 79) u109 109),(R Z4825 u78 78),(R (R (R Z649 u78 78) u79 79) u109 109),(R (R (R Z649 u78 78) u79 79) u109 109)⟩,⟨Z1788,Z5966,Z1788,Z1788⟩,⟨Z2690,(R (R Z7521 u64 64) u128 128),Z2690,Z2690⟩,Z3738⟩,⟨⟨(R u4 Z973 4),(R Z4951 u79 79),(R u4 Z973 4),(R u4 Z973 4)⟩,⟨Z1969,Z6394,Z1969,Z1969⟩,(R u120 Z2892 120),(R (R Z4038 u78 78) u124 124)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z11 1),(R (R Z4052 u79 79) u86 86),(R u1 Z11 1),(R u1 Z11 1)⟩,⟨(R u4 Z984 4),(R Z4973 u79 79),(R u4 Z984 4),(R u4 Z984 4)⟩,⟨Z1975,Z6470,Z1975,Z1975⟩,(R u120 Z2904 120)⟩,⟨⟨Z175,(R Z4304 u124 124),Z175,Z175⟩,⟨(R u96 Z1216 96),(R Z5159 u86 86),(R u96 Z1216 96),(R u96 Z1216 96)⟩,⟨(R u106 Z2181 106),(R (R Z6853 u47 47) u95 95),(R u106 Z2181 106),(R u106 Z2181 106)⟩,(R u121 (R u117 Z3136 117) 121)⟩,⟨⟨(R u65 Z415 65),(R Z4726 u124 124),(R u65 Z415 65),(R u65 Z415 65)⟩,⟨Z1481,Z5537,Z1481,Z1481⟩,⟨(R (R Z2453 u79 79) u109 109),(R Z7137 u95 95),(R (R Z2453 u79 79) u109 109),(R (R Z2453 u79 79) u109 109)⟩,Z3469⟩,⟨⟨Z657,(R Z4844 u78 78),Z657,Z657⟩,⟨Z1802,Z5990,Z1802,Z1802⟩,⟨(R u120 Z2704 120),(R (R (R Z7563 u46 46) u64 64) u128 128),(R u120 Z2704 120),(R u120 Z2704 120)⟩,Z3759⟩⟩,⟨⟨⟨(R u65 Z30 65),(R Z4118 u79 79),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R u53 Z1027 53),(R Z5007 u79 79),(R u53 Z1027 53),(R u53 Z1027 53)⟩,⟨Z2021,(R Z6642 u47 47),Z2021,Z2021⟩,(R u57 Z2928 57)⟩,⟨⟨Z248,Z4490,Z248,Z248⟩,⟨Z1299,Z5206,Z1299,Z1299⟩,⟨Z2224,(R Z6914 u47 47),Z2224,Z2224⟩,(R (R Z3233 u61 61) u64 64)⟩,⟨⟨(R u106 Z476 106),(R (R (R Z4748 u78 78) u79 79) u124 124),(R u106 Z476 106),(R u106 Z476 106)⟩,⟨Z1519,(R Z5585 u124 124),Z1519,Z1519⟩,⟨(R Z2501 u128 128),(R (R Z7237 u64 64) u128 128),(R Z2501 u128 128),(R Z2501 u128 128)⟩,Z3583⟩,⟨⟨Z716,(R Z4883 u78 78),Z716,Z716⟩,⟨(R u4 Z1834 4),Z6062,(R u4 Z1834 4),(R u4 Z1834 4)⟩,⟨(R u117 Z2740 117),(R (R Z7672 u64 64) u128 128),(R u117 Z2740 117),(R u117 Z2740 117)⟩,Z3809⟩⟩,⟨⟨⟨(R u4 (R u1 Z91 1) 4),(R Z4182 u86 86),(R u4 (R u1 Z91 1) 4),(R u4 (R u1 Z91 1) 4)⟩,⟨Z1093,(R (R Z5044 u79 79) u124 124),Z1093,Z1093⟩,⟨(R u120 Z2059 120),(R Z6722 u95 95),(R u120 Z2059 120),(R u120 Z2059 120)⟩,(R u121 Z2944 121)⟩,⟨⟨(R Z329 u79 79),Z4602,(R Z329 u79 79),(R Z329 u79 79)⟩,⟨Z1340,Z5301,Z1340,Z1340⟩,⟨Z2248,(R Z6979 u47 47),Z2248,Z2248⟩,Z3341⟩,⟨⟨(R u4 Z555 4),(R Z4770 u78 78),(R u4 Z555 4),(R u4 Z555 4)⟩,⟨(R u96 Z1649 96),(R Z5705 u124 124),(R u96 Z1649 96),(R u96 Z1649 96)⟩,⟨Z2598,(R Z7353 u95 95),Z2598,Z2598⟩,Z3637⟩,⟨⟨(R u1 Z814 1),(R (R Z4907 u79 79) u86 86),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R u53 (R u45 Z1879 45) 53),(R Z6222 u47 47),(R u53 (R u45 Z1879 45) 53),(R u53 (R u45 Z1879 45) 53)⟩,⟨(R u53 Z2761 53),(R (R Z7762 u64 64) u128 128),(R u53 Z2761 53),(R u53 Z2761 53)⟩,Z3876⟩⟩,⟨⟨⟨(R u4 Z158 4),(R Z4244 u124 124),(R u4 Z158 4),(R u4 Z158 4)⟩,⟨Z1158,(R Z5086 u86 86),Z1158,Z1158⟩,⟨(R u121 (R u106 Z2117 106) 121),Z6787,(R u121 (R u106 Z2117 106) 121),(R u121 (R u106 Z2117 106) 121)⟩,(R u57 Z3000 57)⟩,⟨⟨(R u68 Z365 68),(R Z4682 u124 124),(R u68 Z365 68),(R u68 Z365 68)⟩,⟨(R Z1420 u32 32),Z5401,(R Z1420 u32 32),(R Z1420 u32 32)⟩,⟨(R (R (R (R u45 Z2316 45) u46 46) u47 47) u61 61),Z7038,(R (R (R (R u45 Z2316 45) u46 46) u47 47) u61 61),(R (R (R (R u45 Z2316 45) u46 46) u47 47) u61 61)⟩,Z3412⟩,⟨⟨(R u68 Z592 68),(R (R Z4796 u78 78) u124 124),(R u68 Z592 68),(R u68 Z592 68)⟩,⟨(R Z1734 u42 42),(R Z5851 u124 124),(R Z1734 u42 42),(R Z1734 u42 42)⟩,⟨Z2648,(R Z7456 u95 95),Z2648,Z2648⟩,Z3719⟩,⟨⟨Z917,(R Z4932 u79 79),Z917,Z917⟩,⟨(R Z1950 u46 46),Z6322,(R Z1950 u46 46),(R Z1950 u46 46)⟩,⟨(R u120 (R u117 Z2833 117) 120),(R (R (R Z7839 u46 46) u64 64) u128 128),(R u120 (R u117 Z2833 117) 120),(R u120 (R u117 Z2833 117) 120)⟩,(R Z3985 u78 78)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),(R Z4068 u79 79),(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R u4 Z990 4),(R Z4978 u79 79),(R u4 Z990 4),(R u4 Z990 4)⟩,⟨Z1990,(R (R Z6530 u64 64) u128 128),Z1990,Z1990⟩,(R (R u120 Z2909 120) u128 128)⟩,⟨⟨(R u1 Z186 1),Z4312,(R u1 Z186 1),(R u1 Z186 1)⟩,⟨Z1235,(R Z5177 u86 86),Z1235,Z1235⟩,⟨(R u106 Z2185 106),(R (R Z6877 u64 64) u128 128),(R u106 Z2185 106),(R u106 Z2185 106)⟩,(R (R (R Z3179 u46 46) u61 61) u64 64)⟩,⟨⟨(R u65 Z424 65),Z4731,(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R Z1497 u95 95),(R Z5556 u124 124),(R Z1497 u95 95),(R Z1497 u95 95)⟩,⟨(R (R (R Z2477 u46 46) u47 47) u64 64),(R (R Z7167 u46 46) u47 47),(R (R (R Z2477 u46 46) u47 47) u64 64),(R (R (R Z2477 u46 46) u47 47) u64 64)⟩,Z3500⟩,⟨⟨Z664,(R Z4850 u78 78),Z664,Z664⟩,⟨Z1813,Z6010,Z1813,Z1813⟩,⟨(R u53 Z2724 53),(R (R Z7577 u64 64) u128 128),(R u53 Z2724 53),(R u53 Z2724 53)⟩,Z3780⟩⟩,⟨⟨⟨(R u65 Z34 65),(R Z4124 u86 86),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R u117 Z1062 117),(R Z5022 u79 79),(R u117 Z1062 117),(R u117 Z1062 117)⟩,⟨Z2026,(R (R Z6670 u64 64) u128 128),Z2026,Z2026⟩,(R u121 Z2932 121)⟩,⟨⟨Z258,Z4510,Z258,Z258⟩,⟨Z1310,Z5228,Z1310,Z1310⟩,⟨Z2232,(R Z6929 u47 47),Z2232,Z2232⟩,(R Z3258 u128 128)⟩,⟨⟨(R Z514 u27 27),(R (R Z4752 u78 78) u86 86),(R Z514 u27 27),(R Z514 u27 27)⟩,⟨(R u96 Z1530 96),Z5661,(R u96 Z1530 96),(R u96 Z1530 96)⟩,⟨(R Z2506 u128 128),(R (R Z7287 u46 46) u47 47),(R Z2506 u128 128),(R Z2506 u128 128)⟩,Z3589⟩,⟨⟨Z758,(R Z4888 u78 78),Z758,Z758⟩,⟨(R u68 Z1848 68),(R (R Z6098 u64 64) u128 128),(R u68 Z1848 68),(R u68 Z1848 68)⟩,⟨(R u117 Z2744 117),(R (R (R Z7686 u47 47) u64 64) u128 128),(R u117 Z2744 117),(R u117 Z2744 117)⟩,Z3837⟩⟩,⟨⟨⟨(R u68 (R u65 Z117 65) 68),Z4190,(R u68 (R u65 Z117 65) 68),(R u68 (R u65 Z117 65) 68)⟩,⟨Z1101,(R Z5049 u79 79),Z1101,Z1101⟩,⟨(R u120 Z2064 120),Z6734,(R u120 Z2064 120),(R u120 Z2064 120)⟩,(R u57 Z2948 57)⟩,⟨⟨Z334,Z4614,Z334,Z334⟩,⟨(R u91 Z1377 91),Z5312,(R u91 Z1377 91),(R u91 Z1377 91)⟩,⟨(R Z2264 u42 42),(R (R Z7000 u64 64) u128 128),(R Z2264 u42 42),(R Z2264 u42 42)⟩,Z3355⟩,⟨⟨(R u4 Z563 4),(R Z4778 u78 78),(R u4 Z563 4),(R u4 Z563 4)⟩,⟨(R (R u96 (R Z1657 u95 95) 96) u128 128),(R Z5735 u124 124),(R (R u96 (R Z1657 u95 95) 96) u128 128),(R (R u96 (R Z1657 u95 95) 96) u128 128)⟩,⟨Z2605,(R (R (R Z7369 u64 64) u95 95) u128 128),Z2605,Z2605⟩,Z3647⟩,⟨⟨(R u65 Z851 65),(R (R Z4914 u79 79) u86 86),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨(R u117 Z1903 117),Z6234,(R u117 Z1903 117),(R u117 Z1903 117)⟩,⟨(R u120 (R u117 Z2781 117) 120),(R (R (R Z7786 u64 64) u95 95) u128 128),(R u120 (R u117 Z2781 117) 120),(R u120 (R u117 Z2781 117) 120)⟩,Z3880⟩⟩,⟨⟨⟨(R u68 Z163 68),Z4248,(R u68 Z163 68),(R u68 Z163 68)⟩,⟨Z1167,(R Z5109 u86 86),Z1167,Z1167⟩,⟨(R u106 Z2163 106),(R Z6797 u95 95),(R u106 Z2163 106),(R u106 Z2163 106)⟩,(R u57 Z3011 57)⟩,⟨⟨(R u68 Z372 68),Z4690,(R u68 Z372 68),(R u68 Z372 68)⟩,⟨(R u96 (R u91 Z1425 91) 96),(R Z5409 u124 124),(R u96 (R u91 Z1425 91) 96),(R u96 (R u91 Z1425 91) 96)⟩,⟨(R (R (R u45 Z2321 45) u47 47) u61 61),(R (R Z7067 u64 64) u128 128),(R (R (R u45 Z2321 45) u47 47) u61 61),(R (R (R u45 Z2321 45) u47 47) u61 61)⟩,Z3420⟩,⟨⟨(R u45 Z603 45),(R Z4815 u78 78),(R u45 Z603 45),(R u45 Z603 45)⟩,⟨Z1750,Z5862,Z1750,Z1750⟩,⟨Z2661,(R (R Z7483 u46 46) u47 47),Z2661,Z2661⟩,Z3727⟩,⟨⟨(R u91 Z952 91),(R Z4938 u79 79),(R u91 Z952 91),(R u91 Z952 91)⟩,⟨Z1959,(R Z6340 u47 47),Z1959,Z1959⟩,⟨(R u117 Z2843 117),(R (R (R Z7847 u47 47) u64 64) u128 128),(R u117 Z2843 117),(R u117 Z2843 117)⟩,(R Z3994 u78 78)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R Z4098 u79 79),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u68 Z1006 68),(R Z4996 u79 79),(R u68 Z1006 68),(R u68 Z1006 68)⟩,⟨Z2005,Z6546,Z2005,Z2005⟩,(R u57 Z2916 57)⟩,⟨⟨(R u65 Z208 65),Z4380,(R u65 Z208 65),(R u65 Z208 65)⟩,⟨(R u121 Z1270 121),(R (R Z5184 u86 86) u124 124),(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨Z2189,Z6886,Z2189,Z2189⟩,(R (R Z3183 u46 46) u61 61)⟩,⟨⟨(R u65 Z431 65),(R (R Z4735 u78 78) u79 79),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨Z1505,Z5570,Z1505,Z1505⟩,⟨Z2484,(R Z7179 u95 95),Z2484,Z2484⟩,Z3530⟩,⟨⟨(R Z677 u46 46),(R Z4857 u78 78),(R Z677 u46 46),(R Z677 u46 46)⟩,⟨Z1817,(R (R Z6026 u64 64) u128 128),Z1817,Z1817⟩,⟨(R u53 Z2729 53),(R (R Z7601 u46 46) u95 95),(R u53 Z2729 53),(R u53 Z2729 53)⟩,Z3789⟩⟩,⟨⟨⟨(R u4 (R u1 Z38 1) 4),(R Z4136 u86 86),(R u4 (R u1 Z38 1) 4),(R u4 (R u1 Z38 1) 4)⟩,⟨(R u117 Z1069 117),(R Z5027 u79 79),(R u117 Z1069 117),(R u117 Z1069 117)⟩,⟨Z2030,(R (R (R Z6698 u46 46) u64 64) u128 128),Z2030,Z2030⟩,(R u121 Z2936 121)⟩,⟨⟨(R (R Z280 u78 78) u86 86),Z4534,(R (R Z280 u78 78) u86 86),(R (R Z280 u78 78) u86 86)⟩,⟨Z1328,Z5249,Z1328,Z1328⟩,⟨Z2236,(R Z6942 u46 46),Z2236,Z2236⟩,(R Z3263 u95 95)⟩,⟨⟨(R u91 Z522 91),(R (R Z4759 u78 78) u86 86),(R u91 Z522 91),(R u91 Z522 91)⟩,⟨Z1567,Z5678,Z1567,Z1567⟩,⟨(R u121 (R u117 Z2544 117) 121),Z7299,(R u121 (R u117 Z2544 117) 121),(R u121 (R u117 Z2544 117) 121)⟩,Z3596⟩,⟨⟨(R Z779 u32 32),(R (R Z4895 u78 78) u124 124),(R Z779 u32 32),(R Z779 u32 32)⟩,⟨(R u68 Z1857 68),Z6130,(R u68 Z1857 68),(R u68 Z1857 68)⟩,⟨(R u117 Z2749 117),(R Z7723 u46 46),(R u117 Z2749 117),(R u117 Z2749 117)⟩,Z3860⟩⟩,⟨⟨⟨(R u4 Z146 4),Z4210,(R u4 Z146 4),(R u4 Z146 4)⟩,⟨Z1135,(R Z5056 u79 79),Z1135,Z1135⟩,⟨(R u120 Z2072 120),Z6749,(R u120 Z2072 120),(R u120 Z2072 120)⟩,(R u57 Z2955 57)⟩,⟨⟨(R u4 Z341 4),Z4650,(R u4 Z341 4),(R u4 Z341 4)⟩,⟨(R (R u91 Z1389 91) u95 95),Z5339,(R (R u91 Z1389 91) u95 95),(R (R u91 Z1389 91) u95 95)⟩,⟨(R u106 Z2270 106),(R (R Z7015 u64 64) u128 128),(R u106 Z2270 106),(R u106 Z2270 106)⟩,Z3375⟩,⟨⟨(R u68 Z577 68),(R Z4783 u78 78),(R u68 Z577 68),(R u68 Z577 68)⟩,⟨(R u65 Z1689 65),(R Z5808 u124 124),(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨Z2611,(R (R Z7410 u64 64) u128 128),Z2611,Z2611⟩,Z3684⟩,⟨⟨Z882,(R (R Z4919 u79 79) u86 86),Z882,Z882⟩,⟨(R Z1919 u109 109),(R Z6284 u47 47),(R Z1919 u109 109),(R Z1919 u109 109)⟩,⟨(R u117 Z2787 117),Z7803,(R u117 Z2787 117),(R u117 Z2787 117)⟩,Z3884⟩⟩,⟨⟨⟨(R u68 Z167 68),Z4266,(R u68 Z167 68),(R u68 Z167 68)⟩,⟨(R Z1180 u95 95),(R Z5114 u86 86),(R Z1180 u95 95),(R Z1180 u95 95)⟩,⟨(R u106 Z2173 106),Z6823,(R u106 Z2173 106),(R u106 Z2173 106)⟩,(R u121 (R u91 Z3038 91) 121)⟩,⟨⟨(R u68 Z379 68),Z4702,(R u68 Z379 68),(R u68 Z379 68)⟩,⟨Z1447,(R Z5416 u124 124),Z1447,Z1447⟩,⟨(R (R Z2398 u78 78) u109 109),(R Z7078 u46 46),(R (R Z2398 u78 78) u109 109),(R (R Z2398 u78 78) u109 109)⟩,Z3427⟩,⟨⟨(R (R Z646 u78 78) u79 79),(R Z4821 u78 78),(R (R Z646 u78 78) u79 79),(R (R Z646 u78 78) u79 79)⟩,⟨Z1765,Z5954,Z1765,Z1765⟩,⟨Z2670,(R Z7508 u46 46),Z2670,Z2670⟩,Z3733⟩,⟨⟨(R u91 Z961 91),(R Z4947 u79 79),(R u91 Z961 91),(R u91 Z961 91)⟩,⟨Z1966,Z6362,Z1966,Z1966⟩,(R u117 Z2847 117),(R Z4026 u78 78)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R (R Z4110 u79 79) u124 124),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u68 Z1013 68),(R Z5001 u79 79),(R u68 Z1013 68),(R u68 Z1013 68)⟩,⟨Z2012,(R (R Z6568 u64 64) u128 128),Z2012,Z2012⟩,(R u57 Z2921 57)⟩,⟨⟨(R u65 Z218 65),Z4418,(R u65 Z218 65),(R u65 Z218 65)⟩,⟨(R u121 (R u91 Z1277 91) 121),(R (R Z5191 u86 86) u124 124),(R u121 (R u91 Z1277 91) 121),(R u121 (R u91 Z1277 91) 121)⟩,⟨(R Z2215 u47 47),Z6902,(R Z2215 u47 47),(R Z2215 u47 47)⟩,(R Z3208 u128 128)⟩,⟨⟨(R Z462 u42 42),(R (R Z4742 u78 78) u79 79),(R Z462 u42 42),(R Z462 u42 42)⟩,⟨Z1509,(R Z5578 u124 124),Z1509,Z1509⟩,⟨Z2491,(R Z7198 u46 46),Z2491,Z2491⟩,Z3545⟩,⟨⟨Z708,(R Z4871 u78 78),Z708,Z708⟩,⟨(R u4 Z1827 4),Z6040,(R u4 Z1827 4),(R u4 Z1827 4)⟩,⟨(R (R u53 Z2736 53) u61 61),(R (R Z7651 u64 64) u128 128),(R (R u53 Z2736 53) u61 61),(R (R u53 Z2736 53) u61 61)⟩,Z3803⟩⟩,⟨⟨⟨(R u68 (R u65 Z64 65) 68),(R Z4166 u86 86),(R u68 (R u65 Z64 65) 68),(R u68 (R u65 Z64 65) 68)⟩,⟨Z1088,(R (R Z5039 u79 79) u124 124),Z1088,Z1088⟩,⟨(R Z2053 u56 56),(R (R (R Z6708 u47 47) u64 64) u128 128),(R Z2053 u56 56),(R Z2053 u56 56)⟩,(R u121 Z2940 121)⟩,⟨⟨Z302,Z4552,Z302,Z302⟩,⟨Z1336,Z5266,Z1336,Z1336⟩,⟨Z2240,(R Z6967 u46 46),Z2240,Z2240⟩,Z3331⟩,⟨⟨Z546,(R (R (R Z4765 u78 78) u86 86) u124 124),Z546,Z546⟩,⟨(R (R Z1574 u27 27) u32 32),Z5696,(R (R Z1574 u27 27) u32 32),(R (R Z1574 u27 27) u32 32)⟩,⟨Z2576,(R Z7304 u47 47),Z2576,Z2576⟩,Z3620⟩,⟨⟨(R u96 Z803 96),(R (R Z4902 u78 78) u124 124),(R u96 Z803 96),(R u96 Z803 96)⟩,⟨(R u68 Z1863 68),Z6170,(R u68 Z1863 68),(R u68 Z1863 68)⟩,⟨Z2753,(R (R (R Z7740 u64 64) u95 95) u128 128),Z2753,Z2753⟩,Z3868⟩⟩,⟨⟨⟨(R u4 Z153 4),Z4230,(R u4 Z153 4),(R u4 Z153 4)⟩,⟨Z1151,(R Z5074 u86 86),Z1151,Z1151⟩,⟨Z2083,(R (R Z6778 u64 64) u128 128),Z2083,Z2083⟩,(R u121 (R u106 Z2980 106) 121)⟩,⟨⟨(R u4 Z351 4),Z4666,(R u4 Z351 4),(R u4 Z351 4)⟩,⟨Z1394,(R Z5370 u124 124),Z1394,Z1394⟩,⟨(R u106 Z2279 106),(R (R Z7030 u64 64) u128 128),(R u106 Z2279 106),(R u106 Z2279 106)⟩,Z3384⟩,⟨⟨(R u68 Z586 68),(R Z4790 u78 78),(R u68 Z586 68),(R u68 Z586 68)⟩,⟨Z1706,(R Z5840 u124 124),Z1706,Z1706⟩,⟨Z2635,(R Z7449 u46 46),Z2635,Z2635⟩,Z3692⟩,⟨⟨(R Z913 u86 86),(R Z4926 u79 79),(R Z913 u86 86),(R Z913 u86 86)⟩,⟨(R Z1945 u46 46),Z6302,(R Z1945 u46 46),(R Z1945 u46 46)⟩,⟨(R u53 Z2819 53),(R (R Z7827 u46 46) u47 47),(R u53 Z2819 53),(R u53 Z2819 53)⟩,(R (R Z3976 u78 78) u79 79)⟩⟩,⟨⟨⟨(R u68 Z171 68),Z4291,(R u68 Z171 68),(R u68 Z171 68)⟩,⟨(R Z1203 u32 32),(R Z5136 u86 86),(R Z1203 u32 32),(R Z1203 u32 32)⟩,⟨(R u106 Z2177 106),(R Z6848 u95 95),(R u106 Z2177 106),(R u106 Z2177 106)⟩,Z3072⟩,⟨⟨(R u1 Z392 1),(R Z4721 u124 124),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨(R Z1471 u61 61),Z5527,(R Z1471 u61 61),(R Z1471 u61 61)⟩,⟨Z2444,Z7123,Z2444,Z2444⟩,Z3445⟩,⟨⟨(R (R Z650 u78 78) u109 109),(R Z4838 u78 78),(R (R Z650 u78 78) u109 109),(R (R Z650 u78 78) u109 109)⟩,⟨Z1789,Z5970,Z1789,Z1789⟩,⟨(R Z2692 u56 56),(R Z7522 u95 95),(R Z2692 u56 56),(R Z2692 u56 56)⟩,Z3739⟩,⟨⟨(R u4 Z976 4),(R Z4967 u79 79),(R u4 Z976 4),(R u4 Z976 4)⟩,⟨Z1970,(R (R Z6398 u64 64) u128 128),Z1970,Z1970⟩,(R u120 Z2895 120),(R (R Z4040 u78 78) u124 124)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z12 1),(R Z4056 u79 79),(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R u4 Z986 4),(R Z4974 u79 79),(R u4 Z986 4),(R u4 Z986 4)⟩,⟨Z1976,(R Z6478 u46 46),Z1976,Z1976⟩,(R (R u120 Z2906 120) u128 128)⟩,⟨⟨(R u1 Z176 1),Z4306,(R u1 Z176 1),(R u1 Z176 1)⟩,⟨(R u120 (R u96 Z1217 96) 120),(R (R Z5162 u86 86) u124 124),(R u120 (R u96 Z1217 96) 120),(R u120 (R u96 Z1217 96) 120)⟩,⟨(R u106 Z2182 106),(R (R (R Z6855 u64 64) u95 95) u128 128),(R u106 Z2182 106),(R u106 Z2182 106)⟩,(R u121 (R u117 Z3142 117) 121)⟩,⟨⟨(R u65 Z418 65),(R Z4728 u124 124),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨Z1490,(R Z5539 u124 124),Z1490,Z1490⟩,⟨Z2454,(R Z7139 u95 95),Z2454,Z2454⟩,Z3470⟩,⟨⟨Z658,(R (R Z4846 u78 78) u124 124),Z658,Z658⟩,⟨Z1803,(R Z5994 u95 95),Z1803,Z1803⟩,⟨(R u120 Z2705 120),(R (R (R Z7565 u47 47) u64 64) u128 128),(R u120 Z2705 120),(R u120 Z2705 120)⟩,Z3762⟩⟩,⟨⟨⟨(R u65 Z31 65),(R Z4119 u79 79),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u53 Z1030 53),(R (R Z5009 u79 79) u124 124),(R u53 Z1030 53),(R u53 Z1030 53)⟩,⟨Z2023,Z6646,Z2023,Z2023⟩,(R (R u57 Z2929 57) u61 61)⟩,⟨⟨Z249,Z4494,Z249,Z249⟩,⟨Z1300,Z5223,Z1300,Z1300⟩,⟨Z2226,(R (R Z6916 u64 64) u128 128),Z2226,Z2226⟩,(R (R (R Z3234 u47 47) u61 61) u64 64)⟩,⟨⟨(R u106 Z482 106),(R (R Z4749 u78 78) u79 79),(R u106 Z482 106),(R u106 Z482 106)⟩,⟨Z1520,Z5586,Z1520,Z1520⟩,⟨(R Z2503 u128 128),(R (R Z7256 u64 64) u128 128),(R Z2503 u128 128),(R Z2503 u128 128)⟩,Z3585⟩,⟨⟨Z717,(R Z4884 u78 78),Z717,Z717⟩,⟨(R u4 Z1836 4),Z6074,(R u4 Z1836 4),(R u4 Z1836 4)⟩,⟨(R u117 Z2741 117),(R (R Z7677 u64 64) u128 128),(R u117 Z2741 117),(R u117 Z2741 117)⟩,Z3823⟩⟩,⟨⟨⟨(R u4 (R u1 Z92 1) 4),(R Z4184 u86 86),(R u4 (R u1 Z92 1) 4),(R u4 (R u1 Z92 1) 4)⟩,⟨Z1097,(R Z5045 u79 79),Z1097,Z1097⟩,⟨Z2060,Z6725,Z2060,Z2060⟩,(R u121 Z2945 121)⟩,⟨⟨Z330,Z4604,Z330,Z330⟩,⟨(R u91 Z1370 91),(R Z5304 u124 124),(R u91 Z1370 91),(R u91 Z1370 91)⟩,⟨Z2252,(R (R Z6981 u64 64) u128 128),Z2252,Z2252⟩,Z3351⟩,⟨⟨(R u4 Z557 4),(R Z4773 u78 78),(R u4 Z557 4),(R u4 Z557 4)⟩,⟨(R (R u96 (R Z1654 u95 95) 96) u128 128),(R Z5706 u124 124),(R (R u96 (R Z1654 u95 95) 96) u128 128),(R (R u96 (R Z1654 u95 95) 96) u128 128)⟩,⟨Z2599,(R Z7358 u46 46),Z2599,Z2599⟩,Z3641⟩,⟨⟨(R u65 Z840 65),(R (R Z4909 u79 79) u86 86),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R u53 (R u45 Z1885 45) 53),Z6226,(R u53 (R u45 Z1885 45) 53),(R u53 (R u45 Z1885 45) 53)⟩,⟨(R u53 Z2762 53),(R (R (R Z7765 u46 46) u64 64) u128 128),(R u53 Z2762 53),(R u53 Z2762 53)⟩,Z3877⟩⟩,⟨⟨⟨(R u68 Z160 68),Z4245,(R u68 Z160 68),(R u68 Z160 68)⟩,⟨Z1161,(R Z5087 u86 86),Z1161,Z1161⟩,⟨(R u121 (R u106 Z2119 106) 121),(R Z6789 u46 46),(R u121 (R u106 Z2119 106) 121),(R u121 (R u106 Z2119 106) 121)⟩,(R u57 Z3001 57)⟩,⟨⟨(R u68 Z366 68),(R Z4683 u124 124),(R u68 Z366 68),(R u68 Z366 68)⟩,⟨(R u96 (R u91 Z1421 91) 96),Z5402,(R u96 (R u91 Z1421 91) 96),(R u96 (R u91 Z1421 91) 96)⟩,⟨(R (R (R (R u45 Z2318 45) u46 46) u47 47) u61 61),Z7048,(R (R (R (R u45 Z2318 45) u46 46) u47 47) u61 61),(R (R (R (R u45 Z2318 45) u46 46) u47 47) u61 61)⟩,Z3413⟩,⟨⟨Z595,(R Z4797 u78 78),Z595,Z595⟩,⟨(R Z1736 u42 42),Z5855,(R Z1736 u42 42),(R Z1736 u42 42)⟩,⟨Z2649,(R (R Z7457 u46 46) u95 95),Z2649,Z2649⟩,Z3722⟩,⟨⟨(R Z938 u27 27),(R (R Z4934 u79 79) u124 124),(R Z938 u27 27),(R Z938 u27 27)⟩,⟨Z1952,Z6326,Z1952,Z1952⟩,⟨(R u120 (R u117 Z2834 117) 120),(R (R (R Z7841 u47 47) u64 64) u128 128),(R u120 (R u117 Z2834 117) 120),(R u120 (R u117 Z2834 117) 120)⟩,(R Z3986 u78 78)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),(R Z4080 u79 79),(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R u68 Z999 68),(R Z4991 u79 79),(R u68 Z999 68),(R u68 Z999 68)⟩,⟨(R Z1998 u47 47),(R (R Z6532 u64 64) u128 128),(R Z1998 u47 47),(R Z1998 u47 47)⟩,(R (R u120 Z2910 120) u128 128)⟩,⟨⟨(R u65 Z202 65),Z4374,(R u65 Z202 65),(R u65 Z202 65)⟩,⟨(R u57 Z1242 57),(R Z5178 u86 86),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨(R u106 Z2186 106),(R (R Z6878 u46 46) u47 47),(R u106 Z2186 106),(R u106 Z2186 106)⟩,(R (R Z3180 u61 61) u64 64)⟩,⟨⟨(R u65 Z427 65),Z4732,(R u65 Z427 65),(R u65 Z427 65)⟩,⟨Z1498,Z5557,Z1498,Z1498⟩,⟨(R (R (R Z2478 u46 46) u47 47) u64 64),(R (R (R Z7169 u46 46) u64 64) u128 128),(R (R (R Z2478 u46 46) u47 47) u64 64),(R (R (R Z2478 u46 46) u47 47) u64 64)⟩,Z3501⟩,⟨⟨Z666,(R Z4853 u78 78),Z666,Z666⟩,⟨Z1814,(R Z6014 u46 46),Z1814,Z1814⟩,⟨(R u53 Z2725 53),(R (R Z7587 u64 64) u128 128),(R u53 Z2725 53),(R u53 Z2725 53)⟩,Z3782⟩⟩,⟨⟨⟨Z35,(R Z4126 u86 86),Z35,Z35⟩,⟨(R u117 Z1064 117),(R Z5023 u79 79),(R u117 Z1064 117),(R u117 Z1064 117)⟩,⟨Z2027,(R Z6678 u47 47),Z2027,Z2027⟩,(R u121 Z2933 121)⟩,⟨⟨(R (R Z275 u78 78) u86 86),Z4518,(R (R Z275 u78 78) u86 86),(R (R Z275 u78 78) u86 86)⟩,⟨Z1317,(R Z5232 u124 124),Z1317,Z1317⟩,⟨Z2233,(R (R Z6931 u64 64) u128 128),Z2233,Z2233⟩,(R (R Z3259 u95 95) u128 128)⟩,⟨⟨Z515,(R (R Z4754 u78 78) u86 86),Z515,Z515⟩,⟨Z1533,Z5662,Z1533,Z1533⟩,⟨(R u57 (R u53 Z2512 53) 57),(R (R (R Z7289 u46 46) u64 64) u128 128),(R u57 (R u53 Z2512 53) 57),(R u57 (R u53 Z2512 53) 57)⟩,Z3591⟩,⟨⟨Z759,(R (R Z4891 u78 78) u124 124),Z759,Z759⟩,⟨(R u68 Z1851 68),(R (R Z6100 u64 64) u128 128),(R u68 Z1851 68),(R u68 Z1851 68)⟩,⟨(R u117 Z2745 117),(R (R Z7687 u64 64) u128 128),(R u117 Z2745 117),(R u117 Z2745 117)⟩,Z3854⟩⟩,⟨⟨⟨(R u68 (R u65 Z118 65) 68),Z4198,(R u68 (R u65 Z118 65) 68),(R u68 (R u65 Z118 65) 68)⟩,⟨Z1102,(R Z5050 u79 79),Z1102,Z1102⟩,⟨(R u120 Z2066 120),(R Z6744 u46 46),(R u120 Z2066 120),(R u120 Z2066 120)⟩,(R u57 Z2950 57)⟩,⟨⟨(R u4 Z335 4),Z4616,(R u4 Z335 4),(R u4 Z335 4)⟩,⟨(R u91 Z1381 91),Z5333,(R u91 Z1381 91),(R u91 Z1381 91)⟩,⟨(R Z2266 u42 42),(R (R Z7005 u46 46) u95 95),(R Z2266 u42 42),(R Z2266 u42 42)⟩,Z3357⟩,⟨⟨(R u4 Z564 4),(R Z4779 u78 78),(R u4 Z564 4),(R u4 Z564 4)⟩,⟨(R (R u96 Z1658 96) u128 128),(R Z5750 u124 124),(R (R u96 Z1658 96) u128 128),(R (R u96 Z1658 96) u128 128)⟩,⟨Z2607,(R (R Z7392 u46 46) u47 47),Z2607,Z2607⟩,Z3651⟩,⟨⟨(R u65 Z854 65),(R (R Z4915 u79 79) u86 86),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨(R u117 Z1907 117),Z6236,(R u117 Z1907 117),(R u117 Z1907 117)⟩,⟨(R u120 (R u117 Z2782 117) 120),(R (R (R Z7790 u64 64) u95 95) u128 128),(R u120 (R u117 Z2782 117) 120),(R u120 (R u117 Z2782 117) 120)⟩,Z3881⟩⟩,⟨⟨⟨(R u68 Z164 68),Z4250,(R u68 Z164 68),(R u68 Z164 68)⟩,⟨(R Z1176 u95 95),(R Z5110 u86 86),(R Z1176 u95 95),(R Z1176 u95 95)⟩,⟨(R u106 Z2164 106),Z6798,(R u106 Z2164 106),(R u106 Z2164 106)⟩,(R u57 Z3013 57)⟩,⟨⟨(R u68 Z373 68),Z4692,(R u68 Z373 68),(R u68 Z373 68)⟩,⟨(R u96 (R u91 Z1426 91) 96),Z5410,(R u96 (R u91 Z1426 91) 96),(R u96 (R u91 Z1426 91) 96)⟩,⟨(R u106 Z2385 106),Z7071,(R u106 Z2385 106),(R u106 Z2385 106)⟩,Z3422⟩,⟨⟨(R u45 Z609 45),(R Z4817 u78 78),(R u45 Z609 45),(R u45 Z609 45)⟩,⟨(R u106 Z1752 106),(R Z5866 u124 124),(R u106 Z1752 106),(R u106 Z1752 106)⟩,⟨Z2665,(R (R (R Z7485 u46 46) u64 64) u128 128),Z2665,Z2665⟩,Z3729⟩,⟨⟨(R u91 Z954 91),(R Z4941 u79 79),(R u91 Z954 91),(R u91 Z954 91)⟩,⟨Z1961,Z6342,Z1961,Z1961⟩,⟨(R u117 Z2844 117),(R (R (R (R Z7850 u46 46) u47 47) u64 64) u128 128),(R u117 Z2844 117),(R u117 Z2844 117)⟩,(R Z4006 u78 78)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R Z4102 u79 79),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u68 Z1008 68),(R Z4997 u79 79),(R u68 Z1008 68),(R u68 Z1008 68)⟩,⟨Z2007,Z6550,Z2007,Z2007⟩,(R u57 Z2917 57)⟩,⟨⟨(R u65 Z212 65),Z4398,(R u65 Z212 65),(R u65 Z212 65)⟩,⟨(R u121 Z1271 121),(R Z5185 u86 86),(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨Z2198,(R Z6898 u47 47),Z2198,Z2198⟩,(R Z3205 u128 128)⟩,⟨⟨Z436,(R (R Z4737 u78 78) u79 79),Z436,Z436⟩,⟨Z1506,Z5571,Z1506,Z1506⟩,⟨Z2485,(R (R Z7187 u64 64) u128 128),Z2485,Z2485⟩,Z3531⟩,⟨⟨(R Z678 u46 46),(R Z4858 u78 78),(R Z678 u46 46),(R Z678 u46 46)⟩,⟨Z1818,Z6034,Z1818,Z1818⟩,⟨(R u53 Z2731 53),(R (R (R Z7631 u47 47) u64 64) u128 128),(R u53 Z2731 53),(R u53 Z2731 53)⟩,Z3799⟩⟩,⟨⟨⟨(R u4 (R u1 Z39 1) 4),(R Z4142 u86 86),(R u4 (R u1 Z39 1) 4),(R u4 (R u1 Z39 1) 4)⟩,⟨(R Z1070 u86 86),(R Z5028 u79 79),(R Z1070 u86 86),(R Z1070 u86 86)⟩,⟨Z2032,(R (R (R Z6700 u46 46) u64 64) u128 128),Z2032,Z2032⟩,(R u121 Z2937 121)⟩,⟨⟨Z281,(R Z4542 u124 124),Z281,Z281⟩,⟨Z1331,(R Z5255 u124 124),Z1331,Z1331⟩,⟨Z2237,(R Z6943 u47 47),Z2237,Z2237⟩,Z3319⟩,⟨⟨(R u91 Z529 91),(R (R Z4761 u78 78) u86 86),(R u91 Z529 91),(R u91 Z529 91)⟩,⟨Z1568,Z5679,Z1568,Z1568⟩,⟨(R u121 (R u117 Z2550 117) 121),Z7300,(R u121 (R u117 Z2550 117) 121),(R u121 (R u117 Z2550 117) 121)⟩,Z3599⟩,⟨⟨Z780,(R Z4896 u78 78),Z780,Z780⟩,⟨(R u68 Z1859 68),(R Z6154 u46 46),(R u68 Z1859 68),(R u68 Z1859 68)⟩,⟨(R u117 Z2750 117),(R (R (R Z7729 u46 46) u64 64) u128 128),(R u117 Z2750 117),(R u117 Z2750 117)⟩,Z3861⟩⟩,⟨⟨⟨(R u4 Z147 4),Z4212,(R u4 Z147 4),(R u4 Z147 4)⟩,⟨Z1137,(R Z5067 u86 86),Z1137,Z1137⟩,⟨(R u120 Z2073 120),Z6769,(R u120 Z2073 120),(R u120 Z2073 120)⟩,(R u121 Z2977 121)⟩,⟨⟨(R u4 Z345 4),Z4654,(R u4 Z345 4),(R u4 Z345 4)⟩,⟨(R (R u91 Z1390 91) u95 95),Z5354,(R (R u91 Z1390 91) u95 95),(R (R u91 Z1390 91) u95 95)⟩,⟨(R u106 Z2272 106),(R Z7019 u47 47),(R u106 Z2272 106),(R u106 Z2272 106)⟩,Z3376⟩,⟨⟨(R u68 Z580 68),(R Z4785 u78 78),(R u68 Z580 68),(R u68 Z580 68)⟩,⟨(R u65 Z1692 65),(R Z5814 u124 124),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨Z2613,Z7428,Z2613,Z2613⟩,Z3686⟩,⟨⟨Z899,(R (R Z4920 u79 79) u86 86),Z899,Z899⟩,⟨Z1924,(R (R Z6292 u64 64) u128 128),Z1924,Z1924⟩,⟨Z2806,Z7806,Z2806,Z2806⟩,Z3885⟩⟩,⟨⟨⟨(R u68 Z168 68),Z4270,(R u68 Z168 68),(R u68 Z168 68)⟩,⟨(R Z1181 u95 95),(R Z5129 u86 86),(R Z1181 u95 95),(R Z1181 u95 95)⟩,⟨(R u106 Z2174 106),(R (R Z6828 u64 64) u128 128),(R u106 Z2174 106),(R u106 Z2174 106)⟩,(R u121 Z3039 121)⟩,⟨⟨Z384,Z4704,Z384,Z384⟩,⟨Z1450,Z5417,Z1450,Z1450⟩,⟨Z2432,(R (R Z7081 u64 64) u128 128),Z2432,Z2432⟩,Z3428⟩,⟨⟨(R (R (R Z647 u78 78) u79 79) u109 109),(R (R Z4823 u78 78) u124 124),(R (R (R Z647 u78 78) u79 79) u109 109),(R (R (R Z647 u78 78) u79 79) u109 109)⟩,⟨Z1782,Z5958,Z1782,Z1782⟩,⟨Z2675,(R (R Z7511 u64 64) u128 128),Z2675,Z2675⟩,Z3735⟩,⟨⟨Z966,(R (R Z4949 u79 79) u124 124),Z966,Z966⟩,⟨Z1967,Z6370,Z1967,Z1967⟩,(R u117 Z2848 117),(R Z4028 u78 78)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R (R Z4112 u79 79) u124 124),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R u68 Z1015 68),(R Z5003 u79 79),(R u68 Z1015 68),(R u68 Z1015 68)⟩,⟨Z2014,(R (R Z6592 u47 47) u95 95),Z2014,Z2014⟩,(R u57 Z2922 57)⟩,⟨⟨(R u65 Z219 65),Z4470,(R u65 Z219 65),(R u65 Z219 65)⟩,⟨(R u121 Z1279 121),(R Z5192 u86 86),(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨Z2220,Z6907,Z2220,Z2220⟩,Z3209⟩,⟨⟨(R Z464 u42 42),(R (R Z4744 u78 78) u79 79),(R Z464 u42 42),(R Z464 u42 42)⟩,⟨Z1510,Z5579,Z1510,Z1510⟩,⟨Z2493,(R Z7199 u47 47),Z2493,Z2493⟩,Z3547⟩,⟨⟨Z710,(R (R Z4873 u78 78) u124 124),Z710,Z710⟩,⟨(R u4 Z1828 4),Z6042,(R u4 Z1828 4),(R u4 Z1828 4)⟩,⟨(R u117 Z2737 117),(R (R Z7656 u46 46) u95 95),(R u117 Z2737 117),(R u117 Z2737 117)⟩,Z3805⟩⟩,⟨⟨⟨(R u68 (R u65 Z65 65) 68),(R Z4170 u86 86),(R u68 (R u65 Z65 65) 68),(R u68 (R u65 Z65 65) 68)⟩,⟨Z1089,(R Z5040 u79 79),Z1089,Z1089⟩,⟨(R Z2055 u56 56),(R (R Z6710 u64 64) u128 128),(R Z2055 u56 56),(R Z2055 u56 56)⟩,(R u121 Z2941 121)⟩,⟨⟨Z303,Z4594,Z303,Z303⟩,⟨Z1337,(R Z5282 u124 124),Z1337,Z1337⟩,⟨Z2241,(R Z6968 u47 47),Z2241,Z2241⟩,Z3333⟩,⟨⟨(R u4 Z548 4),(R (R Z4766 u78 78) u86 86),(R u4 Z548 4),(R u4 Z548 4)⟩,⟨(R u96 Z1643 96),Z5697,(R u96 Z1643 96),(R u96 Z1643 96)⟩,⟨Z2581,(R (R Z7306 u64 64) u128 128),Z2581,Z2581⟩,Z3632⟩,⟨⟨(R u96 Z804 96),(R Z4903 u78 78),(R u96 Z804 96),(R u96 Z804 96)⟩,⟨(R u68 Z1864 68),Z6172,(R u68 Z1864 68),(R u68 Z1864 68)⟩,⟨(R u53 Z2758 53),(R (R Z7747 u64 64) u128 128),(R u53 Z2758 53),(R u53 Z2758 53)⟩,Z3873⟩⟩,⟨⟨⟨(R u4 Z154 4),Z4234,(R u4 Z154 4),(R u4 Z154 4)⟩,⟨Z1153,(R Z5077 u86 86),Z1153,Z1153⟩,⟨(R u57 (R u45 Z2095 45) 57),Z6779,(R u57 (R u45 Z2095 45) 57),(R u57 (R u45 Z2095 45) 57)⟩,(R u121 Z2981 121)⟩,⟨⟨(R u4 Z352 4),Z4670,(R u4 Z352 4),(R u4 Z352 4)⟩,⟨Z1409,Z5371,Z1409,Z1409⟩,⟨(R u106 Z2281 106),(R (R (R Z7033 u46 46) u64 64) u128 128),(R u106 Z2281 106),(R u106 Z2281 106)⟩,Z3385⟩,⟨⟨(R u68 Z587 68),(R Z4792 u78 78),(R u68 Z587 68),(R u68 Z587 68)⟩,⟨Z1712,Z5842,Z1712,Z1712⟩,⟨Z2639,(R (R Z7452 u64 64) u128 128),Z2639,Z2639⟩,Z3696⟩,⟨⟨Z914,(R Z4928 u79 79),Z914,Z914⟩,⟨(R Z1946 u46 46),Z6306,(R Z1946 u46 46),(R Z1946 u46 46)⟩,⟨(R u53 Z2820 53),(R (R (R Z7829 u46 46) u64 64) u128 128),(R u53 Z2820 53),(R u53 Z2820 53)⟩,(R (R Z3978 u78 78) u86 86)⟩⟩,⟨⟨⟨(R u68 Z172 68),(R Z4301 u124 124),(R u68 Z172 68),(R u68 Z172 68)⟩,⟨(R (R Z1207 u32 32) u56 56),(R Z5137 u86 86),(R (R Z1207 u32 32) u56 56),(R (R Z1207 u32 32) u56 56)⟩,⟨(R u106 Z2178 106),(R Z6850 u95 95),(R u106 Z2178 106),(R u106 Z2178 106)⟩,(R Z3073 u64 64)⟩,⟨⟨(R u1 Z395 1),(R Z4722 u124 124),(R u1 Z395 1),(R u1 Z395 1)⟩,⟨(R Z1472 u61 61),(R Z5529 u124 124),(R Z1472 u61 61),(R Z1472 u61 61)⟩,⟨(R (R Z2449 u79 79) u109 109),(R (R Z7127 u64 64) u128 128),(R (R Z2449 u79 79) u109 109),(R (R Z2449 u79 79) u109 109)⟩,Z3451⟩,⟨⟨Z653,(R Z4840 u78 78),Z653,Z653⟩,⟨Z1796,Z5974,Z1796,Z1796⟩,⟨(R u120 Z2693 120),(R (R Z7530 u64 64) u128 128),(R u120 Z2693 120),(R u120 Z2693 120)⟩,Z3741⟩,⟨⟨(R u4 Z978 4),(R Z4968 u79 79),(R u4 Z978 4),(R u4 Z978 4)⟩,⟨Z1971,Z6410,Z1971,Z1971⟩,(R u120 Z2897 120),(R Z4042 u78 78)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p26253 ok26253)
