import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H2_R1_H2_R1_H4_R1_H3_R1_H1_R1_H1_R1_H3_R1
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
private def s35470 : Store4 := (node (node (node (node (node (node (lf 90119) (lf 3277083) (lf 846777896827027504) (lf 90119)) (node (lf 105014166282391) (lf 126452763508814) (lf 105014166282391) (lf 105014166282391)) (node (lf 69823216705567) (lf 9371927886321861476428) (lf 69823216705567) (lf 69823216705567)) (node (lf 107598678076771388835266596) (lf 7231862344203410636812) (lf 107598678076771388835266596) (lf 107598678076771388835266596))) (node (node (lf 1384593) (lf 3178841) (lf 1153029269497610302) (lf 1384593)) (node (lf 127005338427555) (lf 8486285987109820284958) (lf 127005338427555) (lf 127005338427555)) (node (lf 5973286983) (lf 1022407284762116108) (lf 5973286983) (lf 5973286983)) (node (lf 1958125) (lf 999900281875922958) (lf 1958125) (lf 1958125))) (node (node (lf 10805715087) (lf 9060335621) (lf 10805715087) (lf 10805715087)) (node (lf 34637904994347) (lf 7527109347266800336942) (lf 34637904994347) (lf 34637904994347)) (node (lf 62127843434573) (lf 140754333909014) (lf 62127843434573) (lf 62127843434573)) (node (lf 9445818463007429755056) (lf 999887088273063958) (lf 9445818463007429755056) (lf 9445818463007429755056))) (node (node (lf 10805780631) (lf 963869285229969460) (lf 10805780631) (lf 10805780631)) (node (lf 103916265447573) (lf 8855419039062914973748) (lf 103916265447573) (lf 103916265447573)) (node (lf 118211661586583) (lf 15235530940) (lf 118211661586583) (lf 118211661586583)) (node (lf 208914994790492) (lf 828750298540867616) (lf 208914994790492) (lf 208914994790492)))) (node (node (node (lf 1335431) (lf 3457327) (lf 1153030368069730352) (lf 1335431)) (node (lf 8191075032088930599054) (lf 1026938371845161046) (lf 8191075032088930599054) (lf 8191075032088930599054)) (node (lf 3825606689) (lf 1144031961552699470) (lf 3825606689) (lf 3825606689)) (node (lf 131407277777063) (lf 1153030365653811212) (lf 131407277777063) (lf 131407277777063))) (node (node (lf 10403029131) (lf 3514795) (lf 140752388128836) (lf 10403029131)) (node (lf 11879653543) (lf 8043618172535514284062) (lf 11879653543) (lf 11879653543)) (node (lf 15638077641) (lf 1022401787338113038) (lf 15638077641) (lf 15638077641)) (node (lf 7584194661) (lf 1153035863346249742) (lf 7584194661) (lf 7584194661))) (node (node (lf 10403094675) (lf 86866653331461) (lf 10403094675) (lf 10403094675)) (node (lf 131404458762415) (lf 981880382318821422) (lf 131404458762415) (lf 131404458762415)) (node (lf 131955422724240) (lf 1022425977802244128) (lf 131955422724240) (lf 131955422724240)) (node (lf 2007219) (lf 1153025968278323222) (lf 2007219) (lf 2007219))) (node (node (lf 10404224882845061103626) (lf 918836583665713159) (lf 10404224882845061103626) (lf 10404224882845061103626)) (node (lf 12819259559) (lf 8486421110491804434490) (lf 12819259559) (lf 12819259559)) (node (lf 14564384969) (lf 124809469542470) (lf 14564384969) (lf 14564384969)) (node (lf 9408965512754617893054) (lf 8560145022098342395936) (lf 9408965512754617893054) (lf 9408965512754617893054)))) (node (node (node (lf 1351813) (lf 3506491) (lf 7674728341350577111096) (lf 1351813)) (node (lf 2886000675) (lf 1144034161180262490) (lf 2886000675) (lf 2886000675)) (node (lf 55530505183301) (lf 8486529212276024311894) (lf 55530505183301) (lf 55530505183301)) (node (lf 62129454243913) (lf 7674521152677973508110) (lf 62129454243913) (lf 62129454243913))) (node (node (lf 13758472331) (lf 3457393) (lf 140751984623704) (lf 13758472331)) (node (lf 1400995) (lf 1026907583170592798) (lf 1400995) (lf 1400995)) (node (lf 51132727140421) (lf 140752723230734) (lf 51132727140421) (lf 51132727140421)) (node (lf 7584210991) (lf 1153009475469443092) (lf 7584210991) (lf 7584210991))) (node (node (lf 1220755) (lf 810743593928343557) (lf 1220755) (lf 1220755)) (node (lf 7583703081) (lf 9372026949020989390894) (lf 7583703081) (lf 7583703081)) (node (lf 14698569875) (lf 140752723410980) (lf 14698569875) (lf 14698569875)) (node (lf 958517) (lf 1153009475872096282) (lf 958517) (lf 958517))) (node (node (lf 12684894363) (lf 102262634921989) (lf 12684894363) (lf 12684894363)) (node (lf 8120639541) (lf 8412697184591615311930) (lf 8120639541) (lf 8120639541)) (node (lf 6241869901) (lf 17180680284) (lf 6241869901) (lf 6241869901)) (node (lf 3211529) (lf 122056528855072) (lf 3211529) (lf 3211529)))) (node (node (node (lf 204817) (lf 3342663) (lf 936853188714823742) (lf 204817)) (node (lf 125906229436579) (lf 131949449314311) (lf 125906229436579) (lf 125906229436579)) (node (lf 56630151012419) (lf 1144034160576233562) (lf 56630151012419) (lf 56630151012419)) (node (lf 1080992019110461608) (lf 7674566188674247294990) (lf 1080992019110461608) (lf 1080992019110461608))) (node (node (lf 711647915559436422) (lf 3391869) (lf 711647915559436422) (lf 711647915559436422)) (node (lf 15906250917) (lf 1026907584512950302) (lf 15906250917) (lf 15906250917)) (node (lf 1062963875027697804) (lf 140752723279892) (lf 1062963875027697804) (lf 1062963875027697804)) (node (lf 13577312605488510992432) (lf 1153040261795479572) (lf 13577312605488510992432) (lf 13577312605488510992432))) (node (node (lf 118208171532435) (lf 1035923580733145134) (lf 118208171532435) (lf 118208171532435)) (node (lf 12148170899) (lf 918833288083767348) (lf 12148170899) (lf 12148170899)) (node (lf 47834326425623) (lf 124809469362224) (lf 47834326425623) (lf 47834326425623)) (node (lf 2023655) (lf 6789149504627947126816) (lf 2023655) (lf 2023655))) (node (node (lf 18144022454287) (lf 1035940073541779532) (lf 18144022454287) (lf 18144022454287)) (node (lf 9224227824150620029082) (lf 981896874993238092) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 5973352481) (lf 7231790286609372577804) (lf 5973352481) (lf 5973352481)) (node (lf 3326223) (lf 6789194543922755797030) (lf 3326223) (lf 3326223))))) (node (node (node (node (lf 155659) (lf 3178789) (lf 8560118009296671146032) (lf 155659)) (node (lf 122608365609119) (lf 131948912164871) (lf 122608365609119) (lf 122608365609119)) (node (lf 17114325179) (lf 9371972922318135263308) (lf 17114325179) (lf 17114325179)) (node (lf 9003074085041039229124) (lf 999895883695128588) (lf 9003074085041039229124) (lf 9003074085041039229124))) (node (node (lf 1646761) (lf 3342681) (lf 999913479236878398) (lf 1646761)) (node (lf 1384489) (lf 6862999530218191224862) (lf 1384489) (lf 1384489)) (node (lf 7047028805) (lf 124807187365900) (lf 7047028805) (lf 7047028805)) (node (lf 1941675) (lf 122058408312846) (lf 1941675) (lf 1941675))) (node (node (lf 11879456909) (lf 783713199668314117) (lf 11879456909) (lf 11879456909)) (node (lf 25841409253391) (lf 8412553062806469427246) (lf 25841409253391) (lf 25841409253391)) (node (lf 5436465169) (lf 1022431474957811738) (lf 5436465169) (lf 5436465169)) (node (lf 958515) (lf 1153012774138593302) (lf 958515) (lf 958515))) (node (node (lf 12416393365) (lf 981883683873701940) (lf 12416393365) (lf 12416393365)) (node (lf 9002857885867424759956) (lf 1026919679140855860) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 8191327264458147414166) (lf 936853182742134846) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 210015244697662) (lf 855787294031331360) (lf 210015244697662) (lf 210015244697662)))) (node (node (node (lf 1597579) (lf 3260721) (lf 972874282710007856) (lf 1597579)) (node (lf 8191210140077751713934) (lf 117656804851798) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 1441185969377509408) (lf 1144034160575987790) (lf 1441185969377509408) (lf 1441185969377509408)) (node (lf 135805189808295) (lf 140746884349964) (lf 135805189808295) (lf 135805189808295))) (node (node (lf 11476787339) (lf 3359079) (lf 1153035867104346182) (lf 11476787339)) (node (lf 12416524453) (lf 837756400163045406) (lf 12416524453) (lf 12416524453)) (node (lf 6107537483) (lf 1022413881966198798) (lf 6107537483) (lf 6107537483)) (node (lf 7315693645) (lf 140747018567694) (lf 7315693645) (lf 7315693645))) (node (node (lf 12013723795) (lf 963857190736281630) (lf 12013723795) (lf 12013723795)) (node (lf 131403384938639) (lf 1144009971320078382) (lf 131403384938639) (lf 131403384938639)) (node (lf 5839151171) (lf 124809469231136) (lf 5839151171) (lf 5839151171)) (node (lf 2023603) (lf 936831192039817238) (lf 2023603) (lf 2023603))) (node (node (lf 12550660251) (lf 963872580610506757) (lf 12550660251) (lf 12550660251)) (node (lf 16577454247) (lf 963872580610670650) (lf 16577454247) (lf 16577454247)) (node (lf 1558296054712647754) (lf 124808529150032) (lf 1558296054712647754) (lf 1558296054712647754)) (node (lf 17249059056) (lf 1153029267484344352) (lf 17249059056) (lf 17249059056)))) (node (node (node (lf 188423) (lf 3408193) (lf 891813887463702584) (lf 188423)) (node (lf 12013854883) (lf 1080989262411497479) (lf 12013854883) (lf 12013854883)) (node (lf 11953940561512599404548) (lf 1080981566367072342) (lf 11953940561512599404548) (lf 11953940561512599404548)) (node (lf 62129454227529) (lf 1153003977508569102) (lf 62129454227529) (lf 62129454227529))) (node (node (lf 43433863553039) (lf 3506547) (lf 17181687900) (lf 43433863553039)) (node (lf 12550791339) (lf 1144001175227056158) (lf 12550791339) (lf 12550791339)) (node (lf 51132458639373) (lf 1022407285298987028) (lf 51132458639373) (lf 51132458639373)) (node (lf 8523735119) (lf 1153018271562596372) (lf 8523735119) (lf 8523735119))) (node (node (lf 12147957909) (lf 837765197128482862) (lf 12147957909) (lf 12147957909)) (node (lf 16174686383) (lf 7896044232040197341236) (lf 16174686383) (lf 16174686383)) (node (lf 16443449541) (lf 1022425978204897318) (lf 16443449541) (lf 16443449541)) (node (lf 2007221) (lf 7010591495007622332442) (lf 2007221) (lf 2007221))) (node (node (lf 10805747853) (lf 1144016568860000314) (lf 10805747853) (lf 10805747853)) (node (lf 11511308765289616048152) (lf 9371927876426256826426) (lf 11511308765289616048152) (lf 11511308765289616048152)) (node (lf 140202699612375) (lf 17181728990) (lf 140202699612375) (lf 140202699612375)) (node (lf 3326217) (lf 140752387833888) (lf 3326217) (lf 3326217)))) (node (node (node (lf 598041) (lf 3408207) (lf 122059079778374) (lf 598041)) (node (lf 8412526037914533249156) (lf 1144046255204073479) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 98531217785703672605851654) (lf 1080989262948466788) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 1080992018976014504) (lf 8560009904213916385294) (lf 1080992018976014504) (lf 1080992018976014504))) (node (node (lf 1187857) (lf 3506557) (lf 1187857) (lf 1187857)) (node (lf 12684927117) (lf 9371981904228622581790) (lf 12684927117) (lf 12684927117)) (node (lf 44535523106831) (lf 1022407285433204758) (lf 44535523106831) (lf 44535523106831)) (node (lf 132507192074449) (lf 1153049057888632852) (lf 132507192074449) (lf 132507192074449))) (node (node (lf 1253401) (lf 95665565057031) (lf 1253401) (lf 1253401)) (node (lf 12550824099) (lf 1026919677798498356) (lf 12550824099) (lf 12550824099)) (node (lf 12618104419557713690646) (lf 140754334122032) (lf 12618104419557713690646) (lf 12618104419557713690646)) (node (lf 13872496543863466164280) (lf 846773497706709024) (lf 13872496543863466164280) (lf 13872496543863466164280))) (node (node (lf 34636831121423) (lf 112159246712908) (lf 34636831121423) (lf 34636831121423)) (node (lf 12685107381) (lf 112158239735884) (lf 12685107381) (lf 12685107381)) (node (lf 193519952724000) (lf 1153006176397639692) (lf 193519952724000) (lf 193519952724000)) (node (lf 3277077) (lf 7969822193439333613606) (lf 3277077) (lf 3277077))))) (node (node (node (node (lf 548883) (lf 3309861) (lf 7674701315354766327856) (lf 548883)) (node (lf 105014032031887) (lf 8053702663) (lf 105014032031887) (lf 105014032031887)) (node (lf 12819226783) (lf 1080976068808933452) (lf 12819226783) (lf 12819226783)) (node (lf 9003074083391570215076) (lf 7674674273965792755724) (lf 9003074083391570215076) (lf 9003074083391570215076))) (node (node (lf 1812045835) (lf 3473755) (lf 122058542121022) (lf 1812045835)) (node (lf 7046766631) (lf 8043591150937750011934) (lf 7046766631) (lf 7046766631)) (node (lf 13490512069) (lf 1022431474018287628) (lf 13490512069) (lf 13490512069)) (node (lf 1958059) (lf 1153025967741452302) (lf 1958059) (lf 1958059))) (node (node (lf 14027202705) (lf 810734803271188510) (lf 14027202705) (lf 14027202705)) (node (lf 91277957943850287122169870) (lf 9371783754641110941742) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 7583965201) (lf 1022407286104293408) (lf 7583965201) (lf 7583965201)) (node (lf 811091) (lf 7674674279463350894614) (lf 811091) (lf 811091))) (node (node (lf 14564139161) (lf 1035926879268028468) (lf 14564139161) (lf 14564139161)) (node (lf 12819308723) (lf 9371981916323250487348) (lf 12819308723) (lf 12819308723)) (node (lf 9076798001593970114710) (lf 1022431477776384068) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 141304358756543) (lf 122058408460320) (lf 141304358756543) (lf 141304358756543)))) (node (node (node (lf 7158066364012550996100) (lf 3424565) (lf 1153049059767681072) (lf 7158066364012550996100)) (node (lf 270367) (lf 1026940570868416602) (lf 270367) (lf 270367)) (node (lf 13356277955) (lf 126451891093582) (lf 13356277955) (lf 13356277955)) (node (lf 9076843046387410583718) (lf 1153002877996924942) (lf 9076843046387410583718) (lf 9076843046387410583718))) (node (node (lf 7453250302387237781643) (lf 3309929) (lf 140752388145222) (lf 7453250302387237781643)) (node (lf 15637881001) (lf 8043699237328807100446) (lf 15637881001) (lf 15637881001)) (node (lf 6107521091) (lf 1022424877082640398) (lf 6107521091) (lf 6107521091)) (node (lf 1974509) (lf 5903633724897170210836) (lf 1974509) (lf 1974509))) (node (node (lf 7748434236364146507923) (lf 1026907585519583262) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 8781442908838841073806) (lf 8855401021365870575662) (lf 8781442908838841073806) (lf 8781442908838841073806)) (node (lf 1761491) (lf 1022408385884373028) (lf 1761491) (lf 1761491)) (node (lf 1859763) (lf 122055857766422) (lf 1859763) (lf 1859763))) (node (node (lf 12550627467) (lf 1026922978548154426) (lf 12550627467) (lf 12550627467)) (node (lf 1107989974287270054) (lf 1080966172667134010) (lf 1107989974287270054) (lf 1107989974287270054)) (node (lf 1558295504352788506) (lf 140751447810128) (lf 1558295504352788506) (lf 1558295504352788506)) (node (lf 3195139) (lf 999907979665391648) (lf 3195139) (lf 3195139)))) (node (node (node (lf 1237127) (lf 3195205) (lf 1153035866164822072) (lf 1237127)) (node (lf 55528894308389) (lf 1144039658604183652) (lf 55528894308389) (lf 55528894308389)) (node (lf 125907840311491) (lf 8855464095949909688410) (lf 125907840311491) (lf 125907840311491)) (node (lf 66528037642281) (lf 1153006176531857422) (lf 66528037642281) (lf 66528037642281))) (node (node (lf 81605370651179753903570950) (lf 3424633) (lf 81605370651179753903570950) (lf 81605370651179753903570950)) (node (lf 11879669925) (lf 963857189729648670) (lf 11879669925) (lf 11879669925)) (node (lf 114912724082885) (lf 124807187431444) (lf 114912724082885) (lf 114912724082885)) (node (lf 17114734831) (lf 8560117993903508357140) (lf 17114734831) (lf 17114734831))) (node (node (lf 47830836371475) (lf 918829990555516974) (lf 47830836371475) (lf 47830836371475)) (node (lf 1466419) (lf 8855274923874838855732) (lf 1466419) (lf 1466419)) (node (lf 134154915823812) (lf 124805710577702) (lf 134154915823812) (lf 134154915823812)) (node (lf 8121147479) (lf 1153035864151556122) (lf 8121147479) (lf 8121147479))) (node (node (lf 846764701211852940) (lf 112155421147143) (lf 846764701211852940) (lf 846764701211852940)) (node (lf 1531963) (lf 9371972912422530613306) (lf 1531963) (lf 1531963)) (node (lf 139652943790294) (lf 5903597691702104670220) (lf 139652943790294) (lf 139652943790294)) (node (lf 3260685) (lf 1153018272636338212) (lf 3260685) (lf 3260685)))) (node (node (node (lf 1253511) (lf 3539279) (lf 140751448539216) (lf 1253511)) (node (lf 10846892702916925472774) (lf 139647037456504) (lf 10846892702916925472774) (lf 10846892702916925472774)) (node (lf 963880284776317062) (lf 9372026979807314968678) (lf 963880284776317062) (lf 963880284776317062)) (node (lf 892971) (lf 7305658328797149446158) (lf 892971) (lf 892971))) (node (node (lf 5435957263) (lf 3408255) (lf 5435957263) (lf 5435957263)) (node (lf 846773498378748044) (lf 6862999539014284247086) (lf 846773498378748044) (lf 846773498378748044)) (node (lf 12322785372643846045710) (lf 1022424877619511318) (lf 12322785372643846045710) (lf 12322785372643846045710)) (node (lf 141303419314353) (lf 1153006177068728342) (lf 141303419314353) (lf 141303419314353))) (node (node (lf 5972893719) (lf 837768495663366196) (lf 5972893719) (lf 5972893719)) (node (lf 11363446580124630417428) (lf 1144013269854961716) (lf 11363446580124630417428) (lf 11363446580124630417428)) (node (lf 119311441748119) (lf 1022435875017654328) (lf 119311441748119) (lf 119311441748119)) (node (lf 2089211) (lf 792721501521838112) (lf 2089211) (lf 2089211))) (node (node (lf 34636696838159) (lf 1144026464598868044) (lf 34636696838159) (lf 34636696838159)) (node (lf 4228341807) (lf 8486466156383682871372) (lf 4228341807) (lf 4228341807)) (node (lf 1876195) (lf 6789122472035066576908) (lf 1876195) (lf 1876195)) (node (lf 3211543) (lf 140750106181670) (lf 3211543) (lf 3211543))))) (node (node (node (node (lf 1335429) (lf 3260711) (lf 8560172052492199690288) (lf 1335429)) (node (lf 122606218043535) (lf 981902375437156438) (lf 122606218043535) (lf 122606218043535)) (node (lf 1144019321196232862) (lf 1026938369496236110) (lf 1144019321196232862) (lf 1144019321196232862)) (node (lf 108203214782563847118798918) (lf 1153025967607234572) (lf 108203214782563847118798918) (lf 108203214782563847118798918))) (node (node (lf 2885804043) (lf 3375457) (lf 8560181070686570725444) (lf 2885804043)) (node (lf 3825606697) (lf 9371756724247253647390) (lf 3825606697) (lf 3825606697)) (node (lf 14027399365) (lf 1044959917515800588) (lf 14027399365) (lf 14027399365)) (node (lf 2056363) (lf 1153030365788028942) (lf 2056363) (lf 2056363))) (node (node (lf 1812111379) (lf 837756396002066439) (lf 1812111379) (lf 1812111379)) (node (lf 105015240155303) (lf 8486421103894734667822) (lf 105015240155303) (lf 105015240155303)) (node (lf 131955422757064) (lf 124807187529760) (lf 131955422757064) (lf 131955422757064)) (node (lf 2023669) (lf 122058408378390) (lf 2023669) (lf 2023669))) (node (node (lf 32437673615371) (lf 98964099989511) (lf 32437673615371) (lf 32437673615371)) (node (lf 16577454265) (lf 918836583800078394) (lf 16577454265) (lf 16577454265)) (node (lf 5973401625) (lf 140752723673156) (lf 5973401625) (lf 5973401625)) (node (lf 9445881521099734106334) (lf 7674701306558673305632) (lf 9445881521099734106334) (lf 9445881521099734106334)))) (node (node (node (lf 303109) (lf 3359035) (lf 140750106329144) (lf 303109)) (node (lf 10805829777) (lf 1080983766396960858) (lf 10805829777) (lf 10805829777)) (node (lf 14161633475) (lf 8412697199984778100822) (lf 14161633475) (lf 14161633475)) (node (lf 66527500755045) (lf 6789077437138304417806) (lf 66527500755045) (lf 66527500755045))) (node (node (lf 1207006482449645572) (lf 3285391) (lf 122059750080592) (lf 1207006482449645572)) (node (lf 3959775267) (lf 918821193455861790) (lf 3959775267) (lf 3959775267)) (node (lf 14698504387) (lf 1022435872199081998) (lf 14698504387) (lf 14698504387)) (node (lf 1957999) (lf 6789122476433113088020) (lf 1957999) (lf 1957999))) (node (node (lf 1243022085866012676) (lf 86870345056286) (lf 1243022085866012676) (lf 1243022085866012676)) (node (lf 1450033) (lf 981880384332185646) (lf 1450033) (lf 1450033)) (node (lf 14698602707) (lf 1022431475628900388) (lf 14698602707) (lf 14698602707)) (node (lf 991349) (lf 1153049058022850582) (lf 991349) (lf 991349))) (node (node (lf 102815008776331) (lf 1080966172666970117) (lf 102815008776331) (lf 102815008776331)) (node (lf 1107989973884518550) (lf 8412679170193105797178) (lf 1107989973884518550) (lf 1107989973884518550)) (node (lf 1126021967331868826) (lf 1044959922616074328) (lf 1126021967331868826) (lf 1126021967331868826)) (node (lf 3514795) (lf 936836689597956128) (lf 3514795) (lf 3514795)))) (node (node (node (lf 204807) (lf 3342661) (lf 140749837140024) (lf 204807)) (node (lf 10773348927599102173188) (lf 1144040758115811430) (lf 10773348927599102173188) (lf 10773348927599102173188)) (node (lf 8412634141899923931268) (lf 1035947769116541018) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 128108608659657) (lf 6789122473134578204686) (lf 128108608659657) (lf 128108608659657))) (node (node (lf 96216999387275) (lf 3539321) (lf 96216999387275) (lf 96216999387275)) (node (lf 11476967565) (lf 981871588239163422) (lf 11476967565) (lf 11476967565)) (node (lf 114912724033677) (lf 1022431474555158548) (lf 114912724033677) (lf 114912724033677)) (node (lf 17114718383) (lf 7674728321559367811092) (lf 17114718383) (lf 17114718383))) (node (node (lf 10256777031044749778950) (lf 963865986829303854) (lf 10256777031044749778950) (lf 10256777031044749778950)) (node (lf 3959840787) (lf 8043699249423435006004) (lf 3959840787) (lf 3959840787)) (node (lf 134154513055892) (lf 124807187660848) (lf 134154513055892) (lf 134154513055892)) (node (lf 17114783975) (lf 1153049058291286042) (lf 17114783975) (lf 17114783975))) (node (node (lf 103364428988556) (lf 981896878013235276) (lf 103364428988556) (lf 103364428988556)) (node (lf 1414164371814563866) (lf 1080966173204283450) (lf 1414164371814563866) (lf 1414164371814563866)) (node (lf 139652943757470) (lf 1152999579327774732) (lf 139652943757470) (lf 139652943757470)) (node (lf 3211535) (lf 7674728330355460833316) (lf 3211535) (lf 3211535)))) (node (node (node (lf 1253509) (lf 3359063) (lf 14899707996) (lf 1253509)) (node (lf 10847144907794593103878) (lf 783713201815928862) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 1035945575395639430) (lf 1022398488668962828) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 811083) (lf 7674638246268285353998) (lf 811083) (lf 811083))) (node (node (lf 3288604689) (lf 3539327) (lf 3288604689) (lf 3288604689)) (node (lf 1062952877562298508) (lf 8043591159733843034158) (lf 1062952877562298508) (lf 1062952877562298508)) (node (lf 12322920480632667160590) (lf 124804636835862) (lf 12322920480632667160590) (lf 12322920480632667160590)) (node (lf 9445818464107210014896) (lf 7010483406417541988374) (lf 9445818464107210014896) (lf 9445818464107210014896))) (node (node (lf 3825475609) (lf 918833289090400308) (lf 3825475609) (lf 3825475609)) (node (lf 103916265447603) (lf 8855401024664405458996) (lf 103916265447603) (lf 103916265447603)) (node (lf 135804250415303) (lf 140754334187576) (lf 135804250415303) (lf 135804250415303)) (node (lf 208914994790492) (lf 7010591498306157215776) (lf 208914994790492) (lf 208914994790492))) (node (node (lf 88521357615247) (lf 119852807864327) (lf 88521357615247) (lf 88521357615247)) (node (lf 8523341871) (lf 8412697194487219961932) (lf 8523341871) (lf 8523341871)) (node (lf 1876069) (lf 7674566187574735667212) (lf 1876069) (lf 1876069)) (node (lf 3326231) (lf 1153035864956862502) (lf 3326231) (lf 3326231)))))) (node (node (node (node (node (lf 155655) (lf 3408159) (lf 7674674293757002055728) (lf 155655)) (node (lf 122606352326807) (lf 126452897726542) (lf 122606352326807) (lf 122606352326807)) (node (lf 69823216607263) (lf 8486529206778466173004) (lf 69823216607263) (lf 69823216607263)) (node (lf 130307766132933) (lf 6789149493632830849036) (lf 130307766132933) (lf 130307766132933))) (node (node (lf 1646737) (lf 3211609) (lf 1153030369009254462) (lf 1646737)) (node (lf 15503515811) (lf 8855220868584682405918) (lf 15503515811) (lf 15503515811)) (node (lf 7047028807) (lf 1022408384273760268) (lf 7047028807) (lf 7047028807)) (node (lf 1941731) (lf 8560117990604973473806) (lf 1941731) (lf 1941731))) (node (node (lf 11879456911) (lf 117656670355463) (lf 11879456911) (lf 11879456911)) (node (lf 26941189349391) (lf 837765193437495342) (lf 26941189349391) (lf 26941189349391)) (node (lf 5436465225) (lf 1022405086678351898) (lf 5436465225) (lf 5436465225)) (node (lf 974965) (lf 8560009908611962896406) (lf 974965) (lf 974965))) (node (node (lf 12416393367) (lf 963869285364187188) (lf 12416393367) (lf 12416393367)) (node (lf 101716973625493) (lf 981883682867068980) (lf 101716973625493) (lf 101716973625493)) (node (lf 122609976533143) (lf 127558584074344) (lf 122609976533143) (lf 122609976533143)) (node (lf 2089087) (lf 999900283083882528) (lf 2089087) (lf 2089087)))) (node (node (node (lf 1597575) (lf 3506479) (lf 7969930285327948841008) (lf 1597575)) (node (lf 8191210140627843104918) (lf 1035945571099918422) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 175926021652528) (lf 1035947767908483150) (lf 175926021652528) (lf 175926021652528)) (node (lf 135805324288199) (lf 8560226075896518934540) (lf 135805324288199) (lf 135805324288199))) (node (node (lf 11476770955) (lf 3391845) (lf 1153049061109858372) (lf 11476770955)) (node (lf 12416524455) (lf 8412553054010376405022) (lf 12416524455) (lf 12416524455)) (node (lf 15638143177) (lf 1022405085873045518) (lf 15638143177) (lf 15638143177)) (node (lf 925805) (lf 972855591012335630) (lf 925805) (lf 925805))) (node (node (lf 12013707411) (lf 86870344712222) (lf 12013707411) (lf 12013707411)) (node (lf 131403519221903) (lf 1035923578652573742) (lf 131403519221903) (lf 131403519221903)) (node (lf 1080978823225868432) (lf 1022431475360464928) (lf 1080978823225868432) (lf 1080978823225868432)) (node (lf 2056439) (lf 1153029266813255702) (lf 2056439) (lf 2056439))) (node (node (lf 10404368998033136959498) (lf 918836587625283642) (lf 10404368998033136959498) (lf 10404368998033136959498)) (node (lf 12819259543) (lf 8855355991966666555450) (lf 12819259543) (lf 12819259543)) (node (lf 14564384921) (lf 1044959921408114758) (lf 14564384921) (lf 14564384921)) (node (lf 17249059056) (lf 1153025968949411872) (lf 17249059056) (lf 17249059056)))) (node (node (node (lf 1613957) (lf 3522875) (lf 999906881764360248) (lf 1613957)) (node (lf 11208532131) (lf 1035953267547095140) (lf 11208532131) (lf 11208532131)) (node (lf 11953832472922519257092) (lf 1026938370838528086) (lf 11953832472922519257092) (lf 11953832472922519257092)) (node (lf 66527500755017) (lf 7969669057857863204878) (lf 66527500755017) (lf 66527500755017))) (node (node (lf 1187981) (lf 3482023) (lf 140752388292696) (lf 1187981)) (node (lf 1532075) (lf 1035914782559551518) (lf 1532075) (lf 1532075)) (node (lf 44535388872717) (lf 140754333843470) (lf 44535388872717) (lf 44535388872717)) (node (lf 8523735143) (lf 6493992585651732906004) (lf 8523735143) (lf 8523735143))) (node (node (lf 12147925139) (lf 810743599364210734) (lf 12147925139) (lf 12147925139)) (node (lf 7583703057) (lf 1144009971320422446) (lf 7583703057) (lf 7583703057)) (node (lf 14564352197) (lf 1022413883576811558) (lf 14564352197) (lf 14564352197)) (node (lf 7852564533) (lf 6789194537325686030362) (lf 7852564533) (lf 7852564533))) (node (node (lf 10403094669) (lf 102263507845178) (lf 10403094669) (lf 10403094669)) (node (lf 66524279119913) (lf 8486484160886587736122) (lf 66524279119913) (lf 66524279119913)) (node (lf 761947) (lf 17181728860) (lf 761947) (lf 761947)) (node (lf 3227913) (lf 1044923081460252704) (lf 3227913) (lf 3227913)))) (node (node (node (lf 335889) (lf 3375437) (lf 972881985733853246) (lf 335889)) (node (lf 12148088997) (lf 131950456012912) (lf 12148088997) (lf 12148088997)) (node (lf 56630687883331) (lf 8855473108646722584676) (lf 56630687883331) (lf 56630687883331)) (node (lf 8855486620552901755048) (lf 7969714093854136991758) (lf 8855486620552901755048) (lf 8855486620552901755048))) (node (node (lf 783705509597364358) (lf 3416479) (lf 783705509597364358) (lf 783705509597364358)) (node (lf 12685025421) (lf 9371972897029367824414) (lf 12685025421) (lf 12685025421)) (node (lf 1062962225558880396) (lf 140754333892628) (lf 1062962225558880396) (lf 1062962225558880396)) (node (lf 13577312605488510795824) (lf 122055723548692) (lf 13577312605488510795824) (lf 13577312605488510795824))) (node (node (lf 14429642899) (lf 1035923580867362862) (lf 14429642899) (lf 14429642899)) (node (lf 1532083) (lf 9371864822732938641460) (lf 1532083) (lf 1532083)) (node (lf 65426780905495) (lf 1044959919931719728) (lf 65426780905495) (lf 65426780905495)) (node (lf 2023639) (lf 7010510433512864399392) (lf 2023639) (lf 2023639))) (node (node (lf 34636831121435) (lf 1080976069681348684) (lf 34636831121435) (lf 34636831121435)) (node (lf 9224218816401005428890) (lf 1026932871938031692) (lf 9224218816401005428890) (lf 9224218816401005428890)) (node (lf 193520221225040) (lf 1153002877862707212) (lf 193520221225040) (lf 193520221225040)) (node (lf 3178773) (lf 792724800056721446) (lf 3178773) (lf 3178773))))) (node (node (node (node (lf 286731) (lf 3195173) (lf 1153022671488221232) (lf 286731)) (node (lf 87421577519247) (lf 131950455947342) (lf 87421577519247) (lf 87421577519247)) (node (lf 105015911243935) (lf 8855473095452583051340) (lf 105015911243935) (lf 105015911243935)) (node (lf 9003074085041039229092) (lf 1153018271025725452) (lf 9003074085041039229092) (lf 9003074085041039229092))) (node (node (lf 7379454317793767374980) (lf 3359067) (lf 1153035866567475262) (lf 7379454317793767374980)) (node (lf 2751782949) (lf 7527082316872943042590) (lf 2751782949) (lf 2751782949)) (node (lf 5973352521) (lf 1022421578413490188) (lf 5973352521) (lf 5973352521)) (node (lf 1958115) (lf 140750105985038) (lf 1958115) (lf 1958115))) (node (node (lf 14026940557) (lf 783713199668314119) (lf 14026940557) (lf 14026940557)) (node (lf 34637770743823) (lf 8486340039101441851438) (lf 34637770743823) (lf 34637770743823)) (node (lf 7583965261) (lf 124804905271322) (lf 7583965261) (lf 7583965261)) (node (lf 974947) (lf 7010555464011580047382) (lf 974947) (lf 974947))) (node (node (lf 14563877013) (lf 1026919677798285317) (lf 14563877013) (lf 14563877013)) (node (lf 9002839869819446395028) (lf 9371972909123995729972) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 9076798002144061571222) (lf 1022431477373730878) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 210015244632126) (lf 936852087324147744) (lf 210015244632126) (lf 210015244632126)))) (node (node (node (lf 1335443) (lf 3309873) (lf 1153040263674527792) (lf 1335443)) (node (lf 1318945) (lf 1144031962022789206) (lf 1318945) (lf 1318945)) (node (lf 175925618933792) (lf 1035953265466703950) (lf 175925618933792) (lf 175925618933792)) (node (lf 9076870068535266394310) (lf 140752387670028) (lf 9076870068535266394310) (lf 9076870068535266394310))) (node (node (lf 13624270987) (lf 3424615) (lf 1153040265150922822) (lf 13624270987)) (node (lf 15637749925) (lf 9371783745845017919518) (lf 15637749925) (lf 15637749925)) (node (lf 5302214723) (lf 1022418280012775438) (lf 5302214723) (lf 5302214723)) (node (lf 893005) (lf 1044957168870948878) (lf 893005) (lf 893005))) (node (node (lf 14161207443) (lf 981871589111578654) (lf 14161207443) (lf 14161207443)) (node (lf 131404458745999) (lf 8043744282121173909550) (lf 131404458745999) (lf 131404458745999)) (node (lf 5839151123) (lf 1044959918857977888) (lf 5839151123) (lf 5839151123)) (node (lf 2056419) (lf 999913476552523798) (lf 2056419) (lf 2056419))) (node (node (lf 14698143899) (lf 963872580610506759) (lf 14698143899) (lf 14698143899)) (node (lf 16577454231) (lf 981886979388588090) (lf 16577454231) (lf 16577454231)) (node (lf 1558296054712647706) (lf 122059750137936) (lf 1558296054712647706) (lf 1558296054712647706)) (node (lf 17249059056) (lf 7674737335355692335136) (lf 17249059056) (lf 17249059056)))) (node (node (node (lf 319495) (lf 3522881) (lf 8560181064089500958776) (lf 319495)) (node (lf 8338730055520019054755) (lf 125353252028516) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 11953940561512800755716) (lf 9372026971011221946454) (lf 11953940561512800755716) (lf 11953940561512800755716)) (node (lf 66527500738633) (lf 5903651735997144842254) (lf 66527500738633) (lf 66527500738633))) (node (node (lf 25840603750411) (lf 3252619) (lf 140753058463836) (lf 25840603750411)) (node (lf 11745452171) (lf 8043744273325080887326) (lf 11745452171) (lf 11745452171)) (node (lf 100344827939109294114947140) (lf 1022408384810631188) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 8523735087) (lf 7231952420594004721684) (lf 8523735087) (lf 8523735087))) (node (node (lf 1482901) (lf 837765192095219719) (lf 1482901) (lf 1482901)) (node (lf 16174686377) (lf 8043618184630142189620) (lf 16174686377) (lf 16174686377)) (node (lf 14564237461) (lf 936839988602601510) (lf 14564237461) (lf 14564237461)) (node (lf 2023543) (lf 140750106083354) (lf 2023543) (lf 2023543))) (node (node (lf 12684894357) (lf 1144016568994218042) (lf 12684894357) (lf 12684894357)) (node (lf 12416622761) (lf 8486529196882861523002) (lf 12416622761) (lf 12416622761)) (node (lf 122610245099679) (lf 17181925598) (lf 122610245099679) (lf 122610245099679)) (node (lf 3178765) (lf 1153049058693939232) (lf 3178765) (lf 3178765)))) (node (node (node (lf 598057) (lf 3440975) (lf 140750777450566) (lf 598057)) (node (lf 1368103) (lf 1144046255808168048) (lf 1368103) (lf 1368103)) (node (lf 98531217821732469624815622) (lf 9372026978707803340900) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 909421) (lf 1153009475066789902) (lf 909421) (lf 909421))) (node (node (lf 1140973581) (lf 3539325) (lf 1140973581) (lf 1140973581)) (node (lf 15906349221) (lf 1080950780041494558) (lf 15906349221) (lf 15906349221)) (node (lf 43435743043599) (lf 1022408384944848918) (lf 43435743043599) (lf 43435743043599)) (node (lf 141303419363537) (lf 5903651740395191353366) (lf 141303419363537) (lf 141303419363537))) (node (node (lf 1677910037) (lf 95666572296238) (lf 1677910037) (lf 1677910037)) (node (lf 12550824083) (lf 1035926877187457076) (lf 12550824083) (lf 12550824083)) (node (lf 12618104419007622332438) (lf 124807187726392) (lf 12618104419007622332438) (lf 12618104419007622332438)) (node (lf 13872496543863466033208) (lf 7010555469509138186272) (lf 13872496543863466033208) (lf 13872496543863466033208))) (node (node (lf 17044242358287) (lf 1144026463994478597) (lf 17044242358287) (lf 17044242358287)) (node (lf 1548475) (lf 1144026463994495052) (lf 1548475) (lf 1548475)) (node (lf 827491) (lf 6051252709085342334988) (lf 827491) (lf 827491)) (node (lf 3293461) (lf 828753597075750950) (lf 3293461) (lf 3293461))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3162407) (lf 855780692398161968) (lf 77978150488493595035746308)) (node (lf 122606218076303) (lf 9060679758) (lf 122606218076303) (lf 122606218076303)) (node (lf 17114325167) (lf 9372026965513663807564) (lf 17114325167) (lf 17114325167)) (node (lf 1892455) (lf 8560117989505461846028) (lf 1892455) (lf 1892455))) (node (node (lf 2885787659) (lf 3490139) (lf 140750239793214) (lf 2885787659)) (node (lf 3288670245) (lf 8486313008707584557086) (lf 3288670245) (lf 3288670245)) (node (lf 14027399367) (lf 1022435872064864268) (lf 14027399367) (lf 14027399367)) (node (lf 1859787) (lf 7674728318260832927758) (lf 1859787) (lf 1859787))) (node (node (lf 7674638256168252850316) (lf 810734797835190279) (lf 7674638256168252850316) (lf 7674638256168252850316)) (node (lf 91277957943849737030778894) (lf 918829986730311726) (lf 91277957943849737030778894) (lf 91277957943849737030778894)) (node (lf 101553901283135817486237712) (lf 1022408385615937568) (lf 101553901283135817486237712) (lf 101553901283135817486237712)) (node (lf 811059) (lf 999900282412793878) (lf 811059) (lf 811059))) (node (node (lf 7969822190145161576596) (lf 1035926879402246196) (lf 7969822190145161576596) (lf 7969822190145161576596)) (node (lf 12416606359) (lf 1080962874669400116) (lf 12416606359) (lf 12416606359)) (node (lf 1777753) (lf 124807723843652) (lf 1777753) (lf 1777753)) (node (lf 140204310388959) (lf 140750106132512) (lf 140204310388959) (lf 140204310388959)))) (node (node (node (lf 1089541) (lf 3473717) (lf 855787295641944120) (lf 1089541)) (node (lf 270361) (lf 1035947770123173978) (lf 270361) (lf 270361)) (node (lf 13624713411) (lf 1144040757645852750) (lf 13624713411) (lf 13624713411)) (node (lf 9076870067985174806694) (lf 5682272792713718054926) (lf 9076870067985174806694) (lf 9076870067985174806694))) (node (node (lf 1155085) (lf 3359083) (lf 1153049061244076102) (lf 1155085)) (node (lf 1400875) (lf 8412634118803669221406) (lf 1400875) (lf 1400875)) (node (lf 13758980291) (lf 1022425976594284558) (lf 13758980291) (lf 13758980291)) (node (lf 15906676941) (lf 6789077440436839301140) (lf 15906676941) (lf 15906676941))) (node (node (lf 1220629) (lf 1035914784774340638) (lf 1220629) (lf 1220629)) (node (lf 8781505959783715651726) (lf 963865985822670894) (lf 8781505959783715651726) (lf 8781505959783715651726)) (node (lf 1794259) (lf 1022413883442593828) (lf 1794259) (lf 1794259)) (node (lf 1728691) (lf 140747555438614) (lf 1728691) (lf 1728691))) (node (node (lf 14698111115) (lf 1026922978682372154) (lf 14698111115) (lf 14698111115)) (node (lf 1107989974287270038) (lf 102262635085882) (lf 1107989974287270038) (lf 1107989974287270038)) (node (lf 122610245001371) (lf 140752723771472) (lf 122610245001371) (lf 122610245001371)) (node (lf 3227907) (lf 8560181050895361425440) (lf 3227907) (lf 3227907)))) (node (node (node (lf 1368199) (lf 3227973) (lf 8560262128882793775160) (lf 1368199)) (node (lf 10773132748219717271556) (lf 1144039658738401380) (lf 10773132748219717271556) (lf 10773132748219717271556)) (node (lf 15369543875) (lf 1026940569861783642) (lf 15369543875) (lf 15369543875)) (node (lf 108807456308923179341512744) (lf 6051252710184853962766) (lf 108807456308923179341512744) (lf 108807456308923179341512744))) (node (node (lf 81605370723237347941498886) (lf 3449251) (lf 81605370723237347941498886) (lf 81605370723237347941498886)) (node (lf 12685025451) (lf 8412697169198452523038) (lf 12685025451) (lf 12685025451)) (node (lf 114912724082829) (lf 1022424877485293588) (lf 114912724082829) (lf 114912724082829)) (node (lf 16175194287) (lf 1153022669609173012) (lf 16175194287) (lf 16175194287))) (node (node (lf 10256524826167014998022) (lf 95666437734446) (lf 10256524826167014998022) (lf 10256524826167014998022)) (node (lf 3959857203) (lf 837768494790950964) (lf 3959857203) (lf 3959857203)) (node (lf 118761350267028) (lf 1044959919260631078) (lf 118761350267028) (lf 118761350267028)) (node (lf 8523800679) (lf 1153040262198132762) (lf 8523800679) (lf 8523800679))) (node (node (lf 87971266199692) (lf 112159246368844) (lf 87971266199692) (lf 87971266199692)) (node (lf 34638576050203) (lf 8855473085556978401338) (lf 34638576050203) (lf 34638576050203)) (node (lf 122610177982622) (lf 6051171644292049518604) (lf 122610177982622) (lf 122610177982622)) (node (lf 3293453) (lf 8560118002699601379364) (lf 3293453) (lf 3293453)))) (node (node (node (lf 1384583) (lf 3178833) (lf 118759873019992) (lf 1384583)) (node (lf 88859811084653856798556166) (lf 6641611579735509680158) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 1035937878814244998) (lf 1144040757646000230) (lf 1035937878814244998) (lf 1035937878814244998)) (node (lf 909411) (lf 7674593210272011567118) (lf 909411) (lf 909411))) (node (node (lf 2214731789) (lf 3441023) (lf 2214731789) (lf 2214731789)) (node (lf 1062952877965000868) (lf 7527082325669036064814) (lf 1062952877965000868) (lf 1062952877965000868)) (node (lf 100949364581849158054887438) (lf 1022425977131155478) (lf 100949364581849158054887438) (lf 100949364581849158054887438)) (node (lf 132506789224625) (lf 6493974572352735019030) (lf 132506789224625) (lf 132506789224625))) (node (node (lf 2214797333) (lf 837768495797583924) (lf 2214797333) (lf 2214797333)) (node (lf 11363716797751741530148) (lf 8043744285419708792884) (lf 11363716797751741530148) (lf 11363716797751741530148)) (node (lf 122610110881991) (lf 124806918537272) (lf 122610110881991) (lf 122610110881991)) (node (lf 2056411) (lf 999895885037305888) (lf 2056411) (lf 2056411))) (node (node (lf 10551816850933027127310) (lf 117656670355534) (lf 10551816850933027127310) (lf 10551816850933027127310)) (node (lf 4228341791) (lf 8855401037858544992332) (lf 4228341791) (lf 4228341791)) (node (lf 1892579) (lf 7010483400919983849484) (lf 1892579) (lf 1892579)) (node (lf 3227927) (lf 1153025969352065062) (lf 3227927) (lf 3227927))))) (node (node (node (node (lf 1597573) (lf 3309863) (lf 1153029268558086192) (lf 1597573)) (node (lf 122608365592727) (lf 981902375571374166) (lf 122608365592727) (lf 122608365592727)) (node (lf 4228325425) (lf 1035945568885194830) (lf 4228325425) (lf 4228325425)) (node (lf 108203214782563847118798886) (lf 7674728317161321299980) (lf 108203214782563847118798886) (lf 108203214782563847118798886))) (node (node (lf 2885902347) (lf 3408225) (lf 8560226106682844512324) (lf 2885902347)) (node (lf 7046832169) (lf 7527109338470707314718) (lf 7046832169) (lf 7046832169)) (node (lf 14564270277) (lf 140752723214348) (lf 14564270277) (lf 14564270277)) (node (lf 1663147) (lf 7969930266636251168782) (lf 1663147) (lf 1663147))) (node (node (lf 1812127763) (lf 837756401169678366) (lf 1812127763) (lf 1812127763)) (node (lf 97318524477583) (lf 8855355985369596788782) (lf 97318524477583) (lf 97318524477583)) (node (lf 114912656949392) (lf 1022421579755667488) (lf 114912656949392) (lf 114912656949392)) (node (lf 2056437) (lf 140750106050582) (lf 2056437) (lf 2056437))) (node (node (lf 50031738740763) (lf 98965107179572) (lf 50031738740763) (lf 50031738740763)) (node (lf 12416508055) (lf 7896125300132025040954) (lf 12416508055) (lf 12416508055)) (node (lf 8120901705) (lf 1022431477910601798) (lf 8120901705) (lf 8120901705)) (node (lf 9445881521099734106302) (lf 7969849211738563002400) (lf 9445881521099734106302) (lf 9445881521099734106302)))) (node (node (node (lf 565253) (lf 3391803) (lf 7674701319752812838968) (lf 565253)) (node (lf 88521290481808) (lf 119855693889626) (lf 88521290481808) (lf 88521290481808)) (node (lf 8338874188302428700867) (lf 8486484176279750525014) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 57731273498697) (lf 846759202847375374) (lf 57731273498697) (lf 57731273498697))) (node (node (lf 1207006482650996740) (lf 3375473) (lf 140751447752784) (lf 1207006482650996740)) (node (lf 3959775243) (lf 9371864810638310735902) (lf 3959775243) (lf 3959775243)) (node (lf 14698504331) (lf 124804099964942) (lf 14698504331) (lf 14698504331)) (node (lf 7584211047) (lf 7010483405318030360596) (lf 7584211047) (lf 7584211047))) (node (node (lf 1243022086067363844) (lf 86870479274014) (lf 1243022086067363844) (lf 1243022086067363844)) (node (lf 3288719401) (lf 9371927869829187059758) (lf 3288719401) (lf 3288719401)) (node (lf 14430134467) (lf 1022435873675477028) (lf 14430134467) (lf 14430134467)) (node (lf 8121131109) (lf 6789122479731647971354) (lf 8121131109) (lf 8121131109))) (node (node (lf 8043618172539877081226) (lf 1080966174076698682) (lf 8043618172539877081226) (lf 8043618172539877081226)) (node (lf 1515577) (lf 8486466146488078221370) (lf 1515577) (lf 1515577)) (node (lf 1126021967331803290) (lf 140751984681048) (lf 1126021967331803290) (lf 1126021967331803290)) (node (lf 3547567) (lf 999913477223612448) (lf 3547567) (lf 3547567)))) (node (node (node (lf 335879) (lf 3162439) (lf 1044957171689521208) (lf 335879)) (node (lf 11342749859) (lf 1144040758250029158) (lf 11342749859) (lf 11342749859)) (node (lf 1630279) (lf 9371981937213971415130) (lf 1630279) (lf 1630279)) (node (lf 132506789404873) (lf 846764700405596174) (lf 132506789404873) (lf 132506789404873))) (node (node (lf 96217938927759) (lf 3187075) (lf 96217938927759) (lf 96217938927759)) (node (lf 12684976269) (lf 9371927861033094037534) (lf 12684976269) (lf 12684976269)) (node (lf 130306155323533) (lf 124804502618132) (lf 130306155323533) (lf 130306155323533)) (node (lf 1974385) (lf 999906879348441108) (lf 1974385) (lf 1974385))) (node (node (lf 10256777031044682629126) (lf 981880385204600878) (lf 10256777031044682629126) (lf 10256777031044682629126)) (node (lf 1482931) (lf 8412634130898297126964) (lf 1482931) (lf 1482931)) (node (lf 134154915709076) (lf 936845486160740400) (lf 134154915709076) (lf 134154915709076)) (node (lf 17114783959) (lf 6493992592248802672672) (lf 17114783959) (lf 17114783959))) (node (node (lf 103364831641740) (lf 1026932874152804428) (lf 103364831641740) (lf 103364831641740)) (node (lf 1414162721943142426) (lf 9372026955618059157562) (lf 1414162721943142426) (lf 1414162721943142426)) (node (lf 6241853521) (lf 5903624713299868942348) (lf 6241853521) (lf 6241853521)) (node (lf 3244303) (lf 1153030367264423972) (lf 3244303) (lf 3244303)))) (node (node (node (lf 1384581) (lf 3408215) (lf 17181409372) (lf 1384581)) (node (lf 11342766243) (lf 7895990176750040891422) (lf 11342766243) (lf 11342766243)) (node (lf 1646665) (lf 1022399588180606988) (lf 1646665) (lf 1646665)) (node (lf 811051) (lf 1153018271159943182) (lf 811051) (lf 811051))) (node (node (lf 5436088337) (lf 86870478536709) (lf 5436088337) (lf 5436088337)) (node (lf 1062952877964951692) (lf 8412526041208705155118) (lf 1062952877964951692) (lf 1062952877964951692)) (node (lf 1712209) (lf 124809469149206) (lf 1712209) (lf 1712209)) (node (lf 8892402629997261095088) (lf 7674566193072293806102) (lf 8892402629997261095088) (lf 8892402629997261095088))) (node (node (lf 5972959257) (lf 98961281417221) (lf 5972959257) (lf 5972959257)) (node (lf 103915996995749) (lf 963869284357554228) (lf 103915996995749) (lf 103915996995749)) (node (lf 119311441649815) (lf 124807724630084) (lf 119311441649815) (lf 119311441649815)) (node (lf 25502318700) (lf 7231952427191074488352) (lf 25502318700) (lf 25502318700))) (node (node (lf 105014166282395) (lf 119855827861582) (lf 105014166282395) (lf 105014166282395)) (node (lf 8523341855) (lf 8486484170782192386124) (lf 8523341855) (lf 8523341855)) (node (lf 57731139018789) (lf 999887087601975308) (lf 57731139018789) (lf 57731139018789)) (node (lf 3162395) (lf 1153040263003439142) (lf 3162395) (lf 3162395)))))) (node (node (node (node (node (lf 286727) (lf 3490079) (lf 828759094633889840) (lf 286727)) (node (lf 105014166282383) (lf 131948912164869) (lf 105014166282383) (lf 105014166282383)) (node (lf 12819325103) (lf 8855464088253328293964) (lf 12819325103) (lf 12819325103)) (node (lf 134705812644005) (lf 7231916387398939181068) (lf 134705812644005) (lf 134705812644005))) (node (node (lf 1384601) (lf 3227993) (lf 7969930293024530235454) (lf 1384601)) (node (lf 15503581351) (lf 783713204634501150) (lf 15503581351) (lf 15503581351)) (node (lf 5436416069) (lf 1022413881831981068) (lf 5436416069) (lf 5436416069)) (node (lf 2056429) (lf 1153022669206519822) (lf 2056429) (lf 2056429))) (node (node (lf 14026940559) (lf 125353386082309) (lf 14026940559) (lf 14026940559)) (node (lf 26941189316623) (lf 7896044228741662457902) (lf 26941189316623) (lf 26941189316623)) (node (lf 62127843434569) (lf 1022424877887946778) (lf 62127843434569) (lf 62127843434569)) (node (lf 958563) (lf 1153009475603660822) (lf 958563) (lf 958563))) (node (node (lf 14563877015) (lf 981883683739484212) (lf 14563877015) (lf 14563877015)) (node (lf 6936804533563976614036) (lf 9371927873127721943092) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 135804116066455) (lf 17181728956) (lf 135804116066455) (lf 135804116066455)) (node (lf 210015244697710) (lf 8560118000500578123808) (lf 210015244697710) (lf 210015244697710)))) (node (node (node (lf 1204363) (lf 3522863) (lf 936845485690978352) (lf 1204363)) (node (lf 8191210140627843104910) (lf 117655797940229) (lf 8191210140627843104910) (lf 8191210140627843104910)) (node (lf 175926021652512) (lf 1080983764853276750) (lf 175926021652512) (lf 175926021652512)) (node (lf 128108608413863) (lf 1153035863212032012) (lf 128108608413863) (lf 128108608413863))) (node (node (lf 13624254603) (lf 3424613) (lf 999913479773749318) (lf 13624254603)) (node (lf 15637749927) (lf 8486340030305348829214) (lf 15637749927) (lf 15637749927)) (node (lf 1663051) (lf 1022407284896333838) (lf 1663051) (lf 1663051)) (node (lf 7584194637) (lf 1153040261392826382) (lf 7584194637) (lf 7584194637))) (node (node (lf 14161191059) (lf 86866653331463) (lf 14161191059) (lf 14161191059)) (node (lf 105015105904783) (lf 1080959575597367342) (lf 105015105904783) (lf 105015105904783)) (node (lf 1728595) (lf 1022435873407041568) (lf 1728595) (lf 1728595)) (node (lf 2023651) (lf 999907978994302998) (lf 2023651) (lf 2023651))) (node (node (lf 10671579283) (lf 102259816349703) (lf 10671579283) (lf 10671579283)) (node (lf 12013854871) (lf 918836586618650682) (lf 12013854871) (lf 12013854871)) (node (lf 119311374549144) (lf 140752723689542) (lf 119311374549144) (lf 119311374549144)) (node (lf 17249059056) (lf 7305793446681575456800) (lf 17249059056) (lf 17249059056)))) (node (node (node (lf 1105927) (lf 3350935) (lf 8560172056890246201400) (lf 1105927)) (node (lf 12013838499) (lf 1035953267681312868) (lf 12013838499) (lf 12013838499)) (node (lf 97926681079912863791333380) (lf 8855473100950141190230) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 66527500754985) (lf 675618015605342222) (lf 66527500754985) (lf 66527500754985))) (node (node (lf 1679501) (lf 3359091) (lf 1153049062452035672) (lf 1679501)) (node (lf 1400971) (lf 1080950779504345118) (lf 1400971) (lf 1400971)) (node (lf 51132727140365) (lf 1022399588717477908) (lf 51132727140365) (lf 51132727140365)) (node (lf 7449927759) (lf 6789140490831622602772) (lf 7449927759) (lf 7449927759))) (node (node (lf 12147957909) (lf 810743599498428462) (lf 12147957909) (lf 12147957909)) (node (lf 11216124826914795094032) (lf 7527109350565335220276) (lf 11216124826914795094032) (lf 11216124826914795094032)) (node (lf 14564352149) (lf 124807187578918) (lf 14564352149) (lf 14564352149)) (node (lf 2007269) (lf 7010555466210603302938) (lf 2007269) (lf 2007269))) (node (node (lf 12684845205) (lf 102262634921991) (lf 12684845205) (lf 12684845205)) (node (lf 8120639529) (lf 8855419042361449857082) (lf 8120639529) (lf 8120639529)) (node (lf 6241869901) (lf 17181925468) (lf 6241869901) (lf 6241869901)) (node (lf 3260681) (lf 140748226527264) (lf 3260681) (lf 3260681)))) (node (node (node (lf 598033) (lf 3457357) (lf 140750240579646) (lf 598033)) (node (lf 15369314469) (lf 1144046255204073477) (lf 15369314469) (lf 15369314469)) (node (lf 56630687948871) (lf 1035953266674679908) (lf 56630687948871) (lf 56630687948871)) (node (lf 1049465172316979368) (lf 720654011879129102) (lf 1049465172316979368) (lf 1049465172316979368))) (node (node (lf 783713206245908614) (lf 3441021) (lf 783713206245908614) (lf 783713206245908614)) (node (lf 15906349233) (lf 8855473070163815612446) (lf 15906349233) (lf 15906349233)) (node (lf 1062963875027648652) (lf 1022401787874983958) (lf 1062963875027648652) (lf 1062963875027648652)) (node (lf 13577312605488242360368) (lf 140747421220884) (lf 13577312605488242360368) (lf 13577312605488242360368))) (node (node (lf 14429708439) (lf 1080959577006932014) (lf 14429708439) (lf 14429708439)) (node (lf 1466531) (lf 963869282075787316) (lf 1466531) (lf 1466531)) (node (lf 12618104419557713788998) (lf 140749300326448) (lf 12618104419557713788998) (lf 12618104419557713788998)) (node (lf 66527500640313) (lf 999890387479085088) (lf 66527500640313) (lf 66527500640313))) (node (node (lf 18144022421519) (lf 1080976069815566412) (lf 18144022421519) (lf 18144022421519)) (node (lf 9224227823600260169882) (lf 1035940071326990412) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 193520221224992) (lf 5903633720499123699724) (lf 193520221224992) (lf 193520221224992)) (node (lf 3195157) (lf 8560081975002093977638) (lf 3195157) (lf 3195157))))) (node (node (node (node (lf 548875) (lf 3227941) (lf 855787295105073200) (lf 548875)) (node (lf 105014032031895) (lf 8053702661) (lf 105014032031895) (lf 105014032031895)) (node (lf 140200551866543) (lf 1035940072535146572) (lf 140200551866543) (lf 140200551866543)) (node (lf 8707908163813707907236) (lf 7231952416195958210572) (lf 8707908163813707907236) (lf 8707908163813707907236))) (node (node (lf 1138699) (lf 3391835) (lf 972881979291402302) (lf 1138699)) (node (lf 3288670247) (lf 810734799580200990) (lf 3288670247) (lf 3288670247)) (node (lf 7047094345) (lf 1022424876948422668) (lf 7047094345) (lf 7047094345)) (node (lf 2056431) (lf 7674701296663068655630) (lf 2056431) (lf 2056431))) (node (node (lf 11879587985) (lf 783713205641134110) (lf 11879587985) (lf 11879587985)) (node (lf 34637770711055) (lf 8855274920576303972398) (lf 34637770711055) (lf 34637770711055)) (node (lf 5436448785) (lf 1044959918455324698) (lf 5436448785) (lf 5436448785)) (node (lf 974931) (lf 1153018271696814102) (lf 974931) (lf 974931))) (node (node (lf 12416458905) (lf 1026919680013271092) (lf 12416458905) (lf 12416458905)) (node (lf 9002857884217955877012) (lf 8855473082258443518004) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 9076770979996205891734) (lf 140754334236734) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 141304358953183) (lf 972880884343177248) (lf 141304358953183) (lf 141304358953183)))) (node (node (node (lf 1597587) (lf 3375413) (lf 140749300269104) (lf 1597587)) (node (lf 2214846489) (lf 1144031962157006934) (lf 2214846489) (lf 2214846489)) (node (lf 1597507) (lf 125352379449422) (lf 1597507) (lf 1597507)) (node (lf 9076870068535266394278) (lf 1153049057351761932) (lf 9076870068535266394278) (lf 9076870068535266394278))) (node (node (lf 11476885643) (lf 3457383) (lf 122059078991942) (lf 11476885643)) (node (lf 12416589993) (lf 918821190637289502) (lf 12416589993) (lf 12416589993)) (node (lf 6107553867) (lf 124807187382286) (lf 6107553867) (lf 6107553867)) (node (lf 16175177957) (lf 140752387686414) (lf 16175177957) (lf 16175177957))) (node (node (lf 12013756563) (lf 981871589245796382) (lf 12013756563) (lf 12013756563)) (node (lf 7010555477762724118670) (lf 8412679163596036030510) (lf 7010555477762724118670) (lf 7010555477762724118670)) (node (lf 6107586627) (lf 140752723378208) (lf 6107586627) (lf 6107586627)) (node (lf 2056403) (lf 1153035863883120662) (lf 2056403) (lf 2056403))) (node (node (lf 12550627475) (lf 963872583899070522) (lf 12550627475) (lf 12550627475)) (node (lf 16577257623) (lf 1026922976333381690) (lf 16577257623) (lf 16577257623)) (node (lf 1558296054712582170) (lf 124809469624400) (lf 1558296054712582170) (lf 1558296054712582170)) (node (lf 2105584) (lf 7969885240535582031904) (lf 2105584) (lf 2105584)))) (node (node (node (lf 581639) (lf 3547567) (lf 1153030368606601272) (lf 581639)) (node (lf 1351717) (lf 125352379449351) (lf 1351717) (lf 1351717)) (node (lf 13490495683) (lf 1144031961552978006) (lf 13490495683) (lf 13490495683)) (node (lf 66527500738601) (lf 7010456380421731205134) (lf 66527500738601) (lf 66527500738601))) (node (node (lf 43433863667727) (lf 3375481) (lf 140753059430504) (lf 43433863667727)) (node (lf 12550758563) (lf 8412679154799943008286) (lf 12550758563) (lf 12550758563)) (node (lf 100344827939109294114947084) (lf 1022413882368851988) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 7449731119) (lf 828743701471100948) (lf 7449731119) (lf 7449731119))) (node (node (lf 1237015) (lf 837765197262700590) (lf 1237015) (lf 1237015)) (node (lf 16174686353) (lf 8412553066105004310580) (lf 16174686353) (lf 16174686353)) (node (lf 16443449493) (lf 1022431475763118118) (lf 16443449493) (lf 16443449493)) (node (lf 8523817079) (lf 1153025968546758682) (lf 8523817079) (lf 8523817079))) (node (node (lf 12684894349) (lf 112155421147141) (lf 12684894349) (lf 12684894349)) (node (lf 12416622745) (lf 8855464078357723643962) (lf 12416622745) (lf 12416622745)) (node (lf 140202699612319) (lf 140753059471464) (lf 140202699612319) (lf 140202699612319)) (node (lf 3195149) (lf 7674593222366639472676) (lf 3195149) (lf 3195149)))) (node (node (node (lf 79791760605869320014184452) (lf 3457359) (lf 972891881338503248) (lf 79791760605869320014184452)) (node (lf 56628003282983) (lf 139646903238776) (lf 56628003282983) (lf 56628003282983)) (node (lf 127008023060679) (lf 1144039658134372452) (lf 127008023060679) (lf 127008023060679)) (node (lf 893027) (lf 6789140487533087719438) (lf 893027) (lf 893027))) (node (node (lf 2214731791) (lf 3359103) (lf 2214731791) (lf 2214731791)) (node (lf 15906152589) (lf 9372026940224896368670) (lf 15906152589) (lf 15906152589)) (node (lf 61028197523471) (lf 1022418280549646358) (lf 61028197523471) (lf 61028197523471)) (node (lf 132507191877809) (lf 7010456384819777716246) (lf 132507191877809) (lf 132507191877809))) (node (node (lf 2214797335) (lf 1144009971790233646) (lf 2214797335) (lf 2214797335)) (node (lf 1482805) (lf 1080962874132250676) (lf 1482805) (lf 1482805)) (node (lf 122610110882003) (lf 936849884207251512) (lf 122610110882003) (lf 122610110882003)) (node (lf 113643491687329514818043960) (lf 7674638256163890004000) (lf 113643491687329514818043960) (lf 113643491687329514818043960))) (node (node (lf 34636696870935) (lf 1144026464464650316) (lf 34636696870935) (lf 34636696870935)) (node (lf 1548469) (lf 8043744298613848326220) (lf 1548469) (lf 1548469)) (node (lf 843875) (lf 6125039685380314759180) (lf 843875) (lf 843875)) (node (lf 3326229) (lf 8560118003799113007142) (lf 3326229) (lf 3326229))))) (node (node (node (node (lf 1138821) (lf 3211559) (lf 1153025970023153712) (lf 1138821)) (node (lf 122608365592731) (lf 139646903238734) (lf 122608365592731) (lf 122608365592731)) (node (lf 17114325151) (lf 1144026463994839116) (lf 17114325151) (lf 17114325151)) (node (lf 57731273252903) (lf 1153022669072302092) (lf 57731273252903) (lf 57731273252903))) (node (node (lf 5033271307) (lf 3539291) (lf 140752388079678) (lf 5033271307)) (node (lf 3825541157) (lf 8855247890182446678046) (lf 3825541157) (lf 3825541157)) (node (lf 14564270279) (lf 124803965747212) (lf 14564270279) (lf 14564270279)) (node (lf 1859755) (lf 1153029266276384782) (lf 1859755) (lf 1859755))) (node (node (lf 1204243) (lf 810734803405406238) (lf 1204243) (lf 1204243)) (node (lf 105015240155307) (lf 7896125293534955274286) (lf 105015240155307) (lf 105015240155307)) (node (lf 132505178579145) (lf 1022413883174158368) (lf 132505178579145) (lf 132505178579145)) (node (lf 679987) (lf 1153022669743390742) (lf 679987) (lf 679987))) (node (node (lf 1269787) (lf 1080962875541815348) (lf 1269787) (lf 1269787)) (node (lf 12819308711) (lf 9372026952319524274228) (lf 12819308711) (lf 12819308711)) (node (lf 5973401673) (lf 124809469526084) (lf 5973401673) (lf 5973401673)) (node (lf 140204310257855) (lf 7231979448788838760480) (lf 140204310257855) (lf 140204310257855)))) (node (node (node (lf 106501) (lf 3522869) (lf 936852088934760504) (lf 106501)) (node (lf 270353) (lf 1080983764853276677) (lf 270353) (lf 270353)) (node (lf 13624729795) (lf 131949449314382) (lf 13624729795) (lf 13624729795)) (node (lf 1908841) (lf 5903633721598635327502) (lf 1908841) (lf 1908841))) (node (node (lf 1206973497100812292) (lf 3391851) (lf 972891874896052304) (lf 1206973497100812292)) (node (lf 3154468899) (lf 8486421095098641645598) (lf 3154468899) (lf 3154468899)) (node (lf 14698520779) (lf 936826794463068174) (lf 14698520779) (lf 14698520779)) (node (lf 1941733) (lf 1153003977911222292) (lf 1941733) (lf 1941733))) (node (node (lf 1243006692703223812) (lf 1080950780913909790) (lf 1243006692703223812) (lf 1243006692703223812)) (node (lf 8781505959783715618958) (lf 8412697177994545545262) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 1728707) (lf 124807187562532) (lf 1728707) (lf 1728707)) (node (lf 9224480056518695862450) (lf 1044957169407819798) (lf 9224480056518695862450) (lf 9224480056518695862450))) (node (node (lf 14698373275) (lf 1035930177802911802) (lf 14698373275) (lf 14698373275)) (node (lf 1107986675349635222) (lf 1144016568389845050) (lf 1107986675349635222) (lf 1107986675349635222)) (node (lf 120410684874907) (lf 140754334384208) (lf 120410684874907) (lf 120410684874907)) (node (lf 3260675) (lf 1153030366995988512) (lf 3260675) (lf 3260675)))) (node (node (node (lf 1630343) (lf 3260741) (lf 1153040264211398712) (lf 1630343)) (node (lf 10773348921001831055364) (lf 1080990361923141639) (lf 10773348921001831055364) (lf 10773348921001831055364)) (node (lf 13758963909) (lf 9371972930014716657754) (lf 13758963909) (lf 13758963909)) (node (lf 108807751488355205487591464) (lf 6125039686479826386958) (lf 108807751488355205487591464) (lf 108807751488355205487591464))) (node (node (lf 81605370723245044590043142) (lf 3473785) (lf 81605370723245044590043142) (lf 81605370723245044590043142)) (node (lf 11879669901) (lf 8486484145493424947230) (lf 11879669901) (lf 11879669901)) (node (lf 112713566560397) (lf 1022425976996937748) (lf 112713566560397) (lf 112713566560397)) (node (lf 17114718439) (lf 140750106034196) (lf 17114718439) (lf 17114718439))) (node (node (lf 84023517438318590189256710) (lf 95666571952174) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (node (lf 3557187603) (lf 918833285265195060) (lf 3557187603) (lf 3557187603)) (node (lf 134154915823764) (lf 140752723427366) (lf 134154915823764) (lf 134154915823764)) (node (lf 8523800663) (lf 140747823874074) (lf 8523800663) (lf 8523800663))) (node (node (lf 103364831690900) (lf 963882476215304199) (lf 103364831690900) (lf 103364831690900)) (node (lf 1414164371814629418) (lf 1035930176930496570) (lf 1414164371814629418) (lf 1414164371814629418)) (node (lf 1144036915530088606) (lf 6493893502061884063756) (lf 1144036915530088606) (lf 1144036915530088606)) (node (lf 3326221) (lf 140750106165284) (lf 3326221) (lf 3326221)))) (node (node (node (lf 1646727) (lf 3211601) (lf 122060287737944) (lf 1646727)) (node (lf 10847144904496058220550) (lf 6862972508620426952734) (lf 10847144904496058220550) (lf 10847144904496058220550)) (node (lf 8486466154191170060422) (lf 1144046255204139120) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 909387) (lf 1153012773601722382) (lf 909387) (lf 909387))) (node (node (lf 3288473613) (lf 3473791) (lf 3288473613) (lf 3288473613)) (node (lf 1062946280492531852) (lf 810743595673223214) (lf 1062946280492531852) (lf 1062946280492531852)) (node (lf 12322920481182758551566) (lf 1022431474689376278) (lf 12322920481182758551566) (lf 12322920481182758551566)) (node (lf 141303419117745) (lf 6789122477532624715798) (lf 141303419117745) (lf 141303419117745))) (node (node (lf 3825410069) (lf 918833285130780677) (lf 3825410069) (lf 3825410069)) (node (lf 11363716797751741530132) (lf 8412679166894570913844) (lf 11363716797751741530132) (lf 11363716797751741530132)) (node (lf 135804653084887) (lf 1044959920468590648) (lf 135804653084887) (lf 135804653084887)) (node (lf 2056379) (lf 1153018272367902752) (lf 2056379) (lf 2056379))) (node (node (lf 10551816850933027094542) (lf 117656804573262) (lf 10551816850933027094542) (lf 10551816850933027094542)) (node (lf 8523341883) (lf 963882478497087564) (lf 8523341883) (lf 8523341883)) (node (lf 1859779) (lf 7231844329804901122060) (lf 1859779) (lf 1859779)) (node (lf 3277079) (lf 891803991859052582) (lf 3277079) (lf 3277079))))) (node (node (node (node (lf 1138823) (lf 3244331) (lf 891809489417191472) (lf 1138823)) (node (lf 122608365592719) (lf 1026938371710943318) (lf 122608365592719) (lf 122608365592719)) (node (lf 4228325409) (lf 1080981565829988430) (lf 4228325409) (lf 4228325409)) (node (lf 108203214782563297027211302) (lf 8560172032700990390284) (lf 108203214782563297027211302) (lf 108203214782563297027211302))) (node (node (lf 5033385995) (lf 3440993) (lf 1153035866970128452) (lf 5033385995)) (node (lf 7046897705) (lf 837756397344473118) (lf 7046897705) (lf 7046897705)) (node (lf 15638012101) (lf 1022398488803180558) (lf 15638012101) (lf 15638012101)) (node (lf 9224444023323630321834) (lf 936826793993306126) (lf 9224444023323630321834) (lf 9224444023323630321834))) (node (node (lf 3422740499) (lf 918821190502694917) (lf 3422740499) (lf 3422740499)) (node (lf 131403519221927) (lf 9371864819434403758126) (lf 131403519221927) (lf 131403519221927)) (node (lf 1080978823225868432) (lf 1130507970812559392) (lf 1080978823225868432) (lf 1080978823225868432)) (node (lf 2007267) (lf 7674701301061115166742) (lf 2007267) (lf 2007267))) (node (node (lf 50031738707987) (lf 1144013270325116980) (lf 50031738707987) (lf 50031738707987)) (node (lf 16577405095) (lf 8043699252721969889338) (lf 16577405095) (lf 16577405095)) (node (lf 8120901657) (lf 1022435875957178438) (lf 8120901657) (lf 8120901657)) (node (lf 9445881521099733975230) (lf 855771896305139744) (lf 9445881521099733975230) (lf 9445881521099733975230)))) (node (node (node (lf 1155205) (lf 3440955) (lf 855785090444673080) (lf 1155205)) (node (lf 1335331) (lf 119855828107354) (lf 1335331) (lf 1335331)) (node (lf 1613893) (lf 8855419057754612645974) (lf 1613893) (lf 1613893)) (node (lf 57731273498665) (lf 7010438366023221690382) (lf 57731273498665) (lf 57731273498665))) (node (node (lf 1155211) (lf 3408241) (lf 140752388227152) (lf 1155211)) (node (lf 10994520702000933650442) (lf 963857187447881758) (lf 10994520702000933650442) (lf 10994520702000933650442)) (node (lf 981896882577490058) (lf 124809469083662) (lf 981896882577490058) (lf 981896882577490058)) (node (lf 8523751535) (lf 720657310414012436) (lf 8523751535) (lf 8523751535))) (node (node (lf 10268876947) (lf 1144001175697211422) (lf 10268876947) (lf 10268876947)) (node (lf 3288719377) (lf 8486529190285791756334) (lf 3288719377) (lf 3288719377)) (node (lf 14430134419) (lf 124805576359972) (lf 14430134419) (lf 14430134419)) (node (lf 8121131061) (lf 7010483408616565243930) (lf 8121131061) (lf 8121131061))) (node (node (lf 10805797013) (lf 1080966172666970119) (lf 10805797013) (lf 10805797013)) (node (lf 3825639465) (lf 8855401027962940342330) (lf 3825639465) (lf 3825639465)) (node (lf 1126020317460381850) (lf 15235530844) (lf 1126020317460381850) (lf 1126020317460381850)) (node (lf 3383707) (lf 1153035864554209312) (lf 3383707) (lf 3383707)))) (node (node (node (lf 598023) (lf 3211591) (lf 140752388030520) (lf 598023)) (node (lf 12148056227) (lf 131949449314309) (lf 12148056227) (lf 12148056227)) (node (lf 47834058006599) (lf 1080983765390327898) (lf 47834058006599) (lf 47834058006599)) (node (lf 132506789404841) (lf 7010483402019495477262) (lf 132506789404841) (lf 132506789404841))) (node (node (lf 96217938911371) (lf 3219847) (lf 96217938911371) (lf 96217938911371)) (node (lf 12685025445) (lf 8486529181489698734110) (lf 12685025445) (lf 12685025445)) (node (lf 1062963875027697860) (lf 124809469132820) (lf 1062963875027697860) (lf 1062963875027697860)) (node (lf 62129454063665) (lf 1153030366190682132) (lf 62129454063665) (lf 62129454063665))) (node (node (lf 14429659287) (lf 981880385338818606) (lf 14429659287) (lf 14429659287)) (node (lf 12550840499) (lf 8486421107193269551156) (lf 12550840499) (lf 12550840499)) (node (lf 1761367) (lf 1022431476434206768) (lf 1761367) (lf 1761367)) (node (lf 2089207) (lf 6789140497428692369440) (lf 2089207) (lf 2089207))) (node (node (lf 1302559) (lf 1026932874287022156) (lf 1302559) (lf 1302559)) (node (lf 105015911276699) (lf 1144016568390189114) (lf 105015911276699) (lf 105015911276699)) (node (lf 6241853473) (lf 6051198665889813790732) (lf 6241853473) (lf 6241853473)) (node (lf 3260687) (lf 1153035864822644772) (lf 3260687) (lf 3260687)))) (node (node (node (lf 1646725) (lf 3424599) (lf 17181687996) (lf 1646725)) (node (lf 11745435815) (lf 8043564129339985739806) (lf 11745435815) (lf 11745435815)) (node (lf 4899528773) (lf 1022401787203895308) (lf 4899528773) (lf 4899528773)) (node (lf 614443) (lf 7010591488410552565774) (lf 614443) (lf 614443))) (node (node (lf 5436219409) (lf 98965106622469) (lf 5436219409) (lf 5436219409)) (node (lf 1433647) (lf 8855247898978539700270) (lf 1433647) (lf 1433647)) (node (lf 44535523156041) (lf 1044959918186889238) (lf 44535523156041) (lf 44535523156041)) (node (lf 9445818464107209818288) (lf 7969714098252183502870) (lf 9445818464107209818288) (lf 9445818464107209818288))) (node (node (lf 5973155865) (lf 98964972617780) (lf 5973155865) (lf 5973155865)) (node (lf 99517816152213) (lf 8412697181293080428596) (lf 99517816152213) (lf 99517816152213)) (node (lf 135804250415255) (lf 124808529936464) (lf 135804250415255) (lf 135804250415255)) (node (lf 25502318684) (lf 7305739403486046912544) (lf 25502318684) (lf 25502318684))) (node (node (lf 122606352326811) (lf 125353251864654) (lf 122606352326811) (lf 122606352326811)) (node (lf 34638576082975) (lf 8855419052257054507084) (lf 34638576082975) (lf 34638576082975)) (node (lf 107598678076773038304280644) (lf 8560009903114404757516) (lf 107598678076773038304280644) (lf 107598678076773038304280644)) (node (lf 3195163) (lf 140748629180454) (lf 3195163) (lf 3195163)))))) (node (node (node (node (node (lf 548871) (lf 3522847) (lf 999900284157624368) (lf 548871)) (node (lf 122606352326799) (lf 131950321729614) (lf 122606352326799) (lf 122606352326799)) (node (lf 12819325087) (lf 1026932873280389196) (lf 12819325087) (lf 12819325087)) (node (lf 128108474179749) (lf 7674638245168773726220) (lf 128108474179749) (lf 128108474179749))) (node (node (lf 1646745) (lf 3277145) (lf 936853182272372798) (lf 1646745)) (node (lf 8486285992611741450374) (lf 9371729702649489375262) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 5973286981) (lf 1022418279878557708) (lf 5973286981) (lf 5973286981)) (node (lf 1941707) (lf 855787292823371790) (lf 1941707) (lf 1941707))) (node (node (lf 10805715085) (lf 126452897726469) (lf 10805715085) (lf 10805715085)) (node (lf 34637904994319) (lf 8043618181331607306286) (lf 34637904994319) (lf 34637904994319)) (node (lf 7583965263) (lf 1022425977399590938) (lf 7583965263) (lf 7583965263)) (node (lf 958547) (lf 7305658333195195957270) (lf 958547) (lf 958547))) (node (node (lf 10805780629) (lf 981883680853491719) (lf 10805780629) (lf 10805780629)) (node (lf 9002857885867424759972) (lf 8855464075059188760628) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 9076798002144061571270) (lf 17181925564) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 1720444884563640382) (lf 1153022670414479392) (lf 1720444884563640382) (lf 1720444884563640382)))) (node (node (node (lf 1335435) (lf 3244337) (lf 1153035865627951152) (lf 1335435)) (node (lf 8191210140627843072142) (lf 117655797940231) (lf 8191210140627843072142) (lf 8191210140627843072142)) (node (lf 175926021586976) (lf 119854821228622) (lf 175926021586976) (lf 175926021586976)) (node (lf 131407143297191) (lf 1153040261258608652) (lf 131407143297191) (lf 131407143297191))) (node (node (lf 10403045515) (lf 3457381) (lf 8560226107782356140102) (lf 10403045515)) (node (lf 11879653541) (lf 8855274911780210950174) (lf 11879653541) (lf 11879653541)) (node (lf 5302231115) (lf 1022408384407977998) (lf 5302231115) (lf 5302231115)) (node (lf 893029) (lf 122055320895502) (lf 893029) (lf 893029))) (node (node (lf 10403111059) (lf 86870478929950) (lf 10403111059) (lf 10403111059)) (node (lf 105015105872015) (lf 95665565319214) (lf 105015105872015) (lf 105015105872015)) (node (lf 6107619411) (lf 124805307924512) (lf 6107619411) (lf 6107619411)) (node (lf 2023635) (lf 1153030366324899862) (lf 2023635) (lf 2023635))) (node (node (lf 10671579275) (lf 102263641718842) (lf 10671579275) (lf 10671579275)) (node (lf 12819161239) (lf 9371864826031473524794) (lf 12819161239) (lf 12819161239)) (node (lf 1794139) (lf 1022435876628267088) (lf 1794139) (lf 1794139)) (node (lf 2105598) (lf 8560172043696106668064) (lf 2105598) (lf 2105598)))) (node (node (node (lf 122887) (lf 3375425) (lf 7969885253729721565240) (lf 122887)) (node (lf 11476983971) (lf 1080989263820882020) (lf 11476983971) (lf 11476983971)) (node (lf 11953940559313576148996) (lf 1035945570093285462) (lf 11953940559313576148996) (lf 11953940559313576148996)) (node (lf 66528037642341) (lf 999881590177972238) (lf 66528037642341) (lf 66528037642341))) (node (node (lf 1171471) (lf 3424627) (lf 127558247841884) (lf 1171471)) (node (lf 11745452195) (lf 86869472296990) (lf 11745452195) (lf 11745452195)) (node (lf 59929625468997) (lf 1022405086275698708) (lf 59929625468997) (lf 59929625468997)) (node (lf 7449927727) (lf 7231916391796985692180) (lf 7449927727) (lf 7449927727))) (node (node (lf 1253525) (lf 837765192095219717) (lf 1253525) (lf 1253525)) (node (lf 11879702697) (lf 837768491972378676) (lf 11879702697) (lf 11879702697)) (node (lf 14161584277) (lf 1022424878693253158) (lf 14161584277) (lf 14161584277)) (node (lf 16443547829) (lf 1153018271965249562) (lf 16443547829) (lf 16443547829))) (node (node (lf 12684845197) (lf 102263642062906) (lf 12684845197) (lf 12684845197)) (node (lf 8120639513) (lf 981886981401952314) (lf 8120639513) (lf 8120639513)) (node (lf 761933) (lf 127558584352872) (lf 761933) (lf 761933)) (node (lf 3293449) (lf 1044957170078908448) (lf 3293449) (lf 3293449)))) (node (node (node (lf 335897) (lf 3359055) (lf 140750643232836) (lf 335897)) (node (lf 15369412773) (lf 1144046255673950320) (lf 15369412773) (lf 15369412773)) (node (lf 98530627489893313900199942) (lf 9371981942711529554020) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 1080992019110232232) (lf 999887087736193038) (lf 1080992019110232232) (lf 1080992019110232232))) (node (node (lf 783713206178758790) (lf 3473789) (lf 783713206178758790) (lf 783713206178758790)) (node (lf 15906250893) (lf 1035914783767707678) (lf 15906250893) (lf 15906250893)) (node (lf 44535523139599) (lf 1022405086409916438) (lf 44535523139599) (lf 44535523139599)) (node (lf 13577312604388730732592) (lf 140752387735572) (lf 13577312604388730732592) (lf 13577312604388730732592))) (node (node (lf 7895918115861830975622) (lf 95666438078510) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 1466515) (lf 981883680853704756) (lf 1466515) (lf 1466515)) (node (lf 12618104419557713788950) (lf 140752723509296) (lf 12618104419557713788950) (lf 12618104419557713788950)) (node (lf 13872496543863466164312) (lf 6789194540624220913696) (lf 13872496543863466164312) (lf 13872496543863466164312))) (node (node (lf 34636831121431) (lf 112159112495180) (lf 34636831121431) (lf 34636831121431)) (node (lf 12685107381) (lf 1080976068271784012) (lf 12685107381) (lf 12685107381)) (node (lf 193520221159456) (lf 1153003977374351372) (lf 193520221159456) (lf 193520221159456)) (node (lf 3227925) (lf 1153018272770555942) (lf 3227925) (lf 3227925))))) (node (node (node (node (lf 286739) (lf 3260709) (lf 140750106263600) (lf 286739)) (node (lf 122606218076311) (lf 8926462030) (lf 122606218076311) (lf 122606218076311)) (node (lf 140200551866527) (lf 9371981929517390020684) (lf 140200551866527) (lf 140200551866527)) (node (lf 9003056068993060733092) (lf 7305739392490930634764) (lf 9003056068993060733092) (lf 9003056068993060733092))) (node (node (lf 1006739467) (lf 3440987) (lf 1153040264614051902) (lf 1006739467)) (node (lf 3825541159) (lf 7896017198347805163550) (lf 3825541159) (lf 3825541159)) (node (lf 7047159881) (lf 1022425976460066828) (lf 7047159881) (lf 7047159881)) (node (lf 1958091) (lf 855762000700489742) (lf 1958091) (lf 1958091))) (node (node (lf 14027071633) (lf 810734797835190277) (lf 14027071633) (lf 14027071633)) (node (lf 91277957943850287122169894) (lf 837765196256067630) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (node (lf 7583965257) (lf 140752723329050) (lf 7583965257) (lf 7583965257)) (node (lf 974899) (lf 7010591492808599076886) (lf 974899) (lf 974899))) (node (node (lf 14563942553) (lf 1026919677798285319) (lf 14563942553) (lf 14563942553)) (node (lf 9002857885867424645268) (lf 1035926878395613236) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 9076798002144061472918) (lf 1022425980218163268) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 141304358887647) (lf 103364831182880) (lf 141304358887647) (lf 141304358887647)))) (node (node (node (lf 1597603) (lf 3391797) (lf 140752387964976) (lf 1597603)) (node (lf 2214846481) (lf 1026940570734198874) (lf 2214846481) (lf 2214846481)) (node (lf 4765294659) (lf 1080990361923141710) (lf 4765294659) (lf 4765294659)) (node (lf 8781695141208057757862) (lf 5903624714399380570126) (lf 8781695141208057757862) (lf 8781695141208057757862))) (node (node (lf 13624369291) (lf 3211625) (lf 140750776664134) (lf 13624369291)) (node (lf 15637815465) (lf 7896125284738862252062) (lf 15637815465) (lf 15637815465)) (node (lf 5302214667) (lf 1022421578547707918) (lf 5302214667) (lf 5302214667)) (node (lf 16175177933) (lf 1153049057485979662) (lf 16175177933) (lf 16175177933))) (node (node (lf 14161240211) (lf 1026907585385365534) (lf 14161240211) (lf 14161240211)) (node (lf 8781505959783715651750) (lf 8486466139891008454702) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 6107586579) (lf 140754333990944) (lf 6107586579) (lf 6107586579)) (node (lf 1859795) (lf 1153040261929697302) (lf 1859795) (lf 1859795))) (node (node (lf 14698111123) (lf 981886982408585274) (lf 14698111123) (lf 14698111123)) (node (lf 855785096216887446) (lf 1035930175722340410) (lf 855785096216887446) (lf 855785096216887446)) (node (lf 12765561280206010400794) (lf 1044959922079203408) (lf 12765561280206010400794) (lf 12765561280206010400794)) (node (lf 3162371) (lf 891800693324169248) (lf 3162371) (lf 3162371)))) (node (node (node (lf 1171591) (lf 3178821) (lf 999913478834225208) (lf 1171591)) (node (lf 55528894275619) (lf 125353386246244) (lf 55528894275619) (lf 55528894275619)) (node (lf 13758931139) (lf 8486529214475047567450) (lf 13758931139) (lf 13758931139)) (node (lf 66528037642313) (lf 999883789201260558) (lf 66528037642313) (lf 66528037642313))) (node (node (lf 81604190059559036492267526) (lf 3408249) (lf 81604190059559036492267526) (lf 81604190059559036492267526)) (node (lf 12550758539) (lf 8855401012569777553438) (lf 12550758539) (lf 12550758539)) (node (lf 100344827939107644646129676) (lf 1022418280415428628) (lf 100344827939107644646129676) (lf 100344827939107644646129676)) (node (lf 16175194343) (lf 999900282278576148) (lf 16175194343) (lf 16175194343))) (node (node (lf 47830836387863) (lf 918829990421299246) (lf 47830836387863) (lf 47830836387863)) (node (lf 1080961229026295952) (lf 8486340042399976734772) (lf 1080961229026295952) (lf 1080961229026295952)) (node (lf 16443285653) (lf 1022435873809694758) (lf 16443285653) (lf 16443285653)) (node (lf 8121147495) (lf 999913476820959258) (lf 8121147495) (lf 8121147495))) (node (node (lf 12684796045) (lf 112159112151116) (lf 12684796045) (lf 12684796045)) (node (lf 101716906541208) (lf 1026922977675739194) (lf 101716906541208) (lf 101716906541208)) (node (lf 140202699579551) (lf 140754334580840) (lf 140202699579551) (lf 140202699579551)) (node (lf 3244301) (lf 1153012775078117412) (lf 3244301) (lf 3244301)))) (node (node (node (lf 1187975) (lf 3490127) (lf 114361826508880) (lf 1187975)) (node (lf 56628003266595) (lf 139646433427463) (lf 56628003266595) (lf 56628003266595)) (node (lf 127008023044291) (lf 1080990362460094566) (lf 127008023044291) (lf 127008023044291)) (node (lf 893003) (lf 1153011674090078222) (lf 893003) (lf 893003))) (node (node (lf 3288473615) (lf 3383707) (lf 3288473615) (lf 3288473615)) (node (lf 15906349197) (lf 1144001175227400222) (lf 15906349197) (lf 15906349197)) (node (lf 12322920481182758551622) (lf 1022421579084578838) (lf 12322920481182758551622) (lf 12322920481182758551622)) (node (lf 141303419314385) (lf 999883789738131478) (lf 141303419314385) (lf 141303419314385))) (node (node (lf 3825410071) (lf 1144009971924451374) (lf 3825410071) (lf 3825410071)) (node (lf 31339638464533) (lf 98964100202548) (lf 31339638464533) (lf 31339638464533)) (node (lf 119311441748167) (lf 1022431476971077688) (lf 119311441748167) (lf 119311441748167)) (node (lf 13872496542763149099064) (lf 7969786161343779700768) (lf 13872496542763149099064) (lf 13872496542763149099064))) (node (node (lf 34636696870927) (lf 1144026463994478599) (lf 34636696870927) (lf 34636696870927)) (node (lf 1564735) (lf 8412679180088710447180) (lf 1564735) (lf 1564735)) (node (lf 811075) (lf 6493974566855176880140) (lf 811075) (lf 811075)) (node (lf 3162391) (lf 1153022670817132582) (lf 3162391) (lf 3162391))))) (node (node (node (node (lf 1204357) (lf 3227943) (lf 7305793455477668479024) (lf 1204357)) (node (lf 105014031999119) (lf 139647037456462) (lf 105014031999119) (lf 105014031999119)) (node (lf 140200551768223) (lf 981902372551442510) (lf 140200551768223) (lf 140200551768223)) (node (lf 65427854647335) (lf 140750105968652) (lf 65427854647335) (lf 65427854647335))) (node (node (lf 1812062219) (lf 3318163) (lf 891820484533469252) (lf 1812062219)) (node (lf 7046766629) (lf 810734802398773278) (lf 7046766629) (lf 7046766629)) (node (lf 15638012103) (lf 124809469067276) (lf 15638012103) (lf 15638012103)) (node (lf 2056395) (lf 891790797719519246) (lf 2056395) (lf 2056395))) (node (node (lf 1543675923) (lf 837756396002066437) (lf 1543675923) (lf 1543675923)) (node (lf 97318524510351) (lf 8043699246124900122670) (lf 97318524510351) (lf 97318524510351)) (node (lf 132505178579089) (lf 1022418281220735008) (lf 132505178579089) (lf 132505178579089)) (node (lf 13651122103079349665842) (lf 855787293360242710) (lf 13651122103079349665842) (lf 13651122103079349665842))) (node (node (lf 32437673615379) (lf 98964972961844) (lf 32437673615379) (lf 32437673615379)) (node (lf 12819308695) (lf 1144013269855305780) (lf 12819308695) (lf 12819308695)) (node (lf 8120901719) (lf 1044959921273897028) (lf 8120901719) (lf 8120901719)) (node (lf 140203773386943) (lf 7305766425083811184672) (lf 140203773386943) (lf 140203773386943)))) (node (node (node (lf 172037) (lf 3309881) (lf 1044938479991849016) (lf 172037)) (node (lf 10805829785) (lf 1080983764853276679) (lf 10805829785) (lf 10805829785)) (node (lf 14161600707) (lf 139646433427534) (lf 14161600707) (lf 14161600707)) (node (lf 62129454243941) (lf 6493929531958414721038) (lf 62129454243941) (lf 62129454243941))) (node (node (lf 9887797105876965343236) (lf 3457387) (lf 1153040265822011472) (lf 9887797105876965343236)) (node (lf 3959808043) (lf 8855355976573503766558) (lf 3959808043) (lf 3959808043)) (node (lf 13758980235) (lf 1022431474152505358) (lf 13758980235) (lf 13758980235)) (node (lf 1941709) (lf 1153006176934510612) (lf 1941709) (lf 1941709))) (node (node (lf 10182836929063844724740) (lf 1080950781048127518) (lf 10182836929063844724740) (lf 10182836929063844724740)) (node (lf 8781505959233624260750) (lf 8855419035764380090414) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 1728659) (lf 936838889090973732) (lf 1728659) (lf 1728659)) (node (lf 2007157) (lf 140752387751958) (lf 2007157) (lf 2007157))) (node (node (lf 102815008776339) (lf 1035930177937129530) (lf 102815008776339) (lf 102815008776339)) (node (lf 1107989974287171734) (lf 8043744288718243676218) (lf 1107989974287171734) (lf 1107989974287171734)) (node (lf 1126021967331868874) (lf 124809066020952) (lf 1126021967331868874) (lf 1126021967331868874)) (node (lf 3416479) (lf 7969930276531855818784) (lf 3416479) (lf 3416479)))) (node (node (node (lf 139271) (lf 3293509) (lf 1044936275599786040) (lf 139271)) (node (lf 88255274414891845003001860) (lf 126452897874022) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 15369609413) (lf 8855473103149164445786) (lf 15369609413) (lf 15369609413)) (node (lf 132506789404901) (lf 6493974567954688507918) (lf 132506789404901) (lf 132506789404901))) (node (node (lf 81605370723245044522893318) (lf 3506553) (lf 81605370723245044522893318) (lf 81605370723245044522893318)) (node (lf 12684976293) (lf 8855419026968287068190) (lf 12684976293) (lf 12684976293)) (node (lf 130306155323589) (lf 936830092997951508) (lf 130306155323589) (lf 130306155323589)) (node (lf 16040911023) (lf 1153025968144105492) (lf 16040911023) (lf 16040911023))) (node (node (lf 10256777027746147745798) (lf 963865983540641799) (lf 10256777027746147745798) (lf 10256777027746147745798)) (node (lf 3959840803) (lf 7896125296833490157620) (lf 3959840803) (lf 3959840803)) (node (lf 1098997070428668052) (lf 1022418282294476848) (lf 1098997070428668052) (lf 1098997070428668052)) (node (lf 7986798679) (lf 140752387784730) (lf 7986798679) (lf 7986798679))) (node (node (lf 103364831690892) (lf 963882479503720524) (lf 103364831690892) (lf 103364831690892)) (node (lf 1414164371814629402) (lf 9371981919621785370682) (lf 1414164371814629402) (lf 1414164371814629402)) (node (lf 139652943790238) (lf 7674485122781442850828) (lf 139652943790238) (lf 139652943790238)) (node (lf 3162383) (lf 1153025969217847332) (lf 3162383) (lf 3162383)))) (node (node (node (lf 1187973) (lf 3244369) (lf 140751985410136) (lf 1187973)) (node (lf 10847144907794660253702) (lf 7527055295275178770462) (lf 10847144907794660253702) (lf 10847144907794660253702)) (node (lf 1035945575462789254) (lf 1022395190134030348) (lf 1035945575462789254) (lf 1035945575462789254)) (node (lf 909355) (lf 7010555459613533536270) (lf 909355) (lf 909355))) (node (node (lf 5435957261) (lf 3506559) (lf 5435957261) (lf 5435957261)) (node (lf 1062952877965000844) (lf 7896017207143898185774) (lf 1062952877965000844) (lf 1062952877965000844)) (node (lf 12322920481182758518798) (lf 1022435872735952918) (lf 12322920481182758518798) (lf 12322920481182758518798)) (node (lf 9445818464107210014928) (lf 846764700942467094) (lf 9445818464107210014928) (lf 9445818464107210014928))) (node (node (lf 5972893717) (lf 918833285130780679) (lf 5972893717) (lf 5972893717)) (node (lf 11363716796102272647188) (lf 8486466143189543338036) (lf 11363716796102272647188) (lf 11363716796102272647188)) (node (lf 122610110881943) (lf 140752723574840) (lf 122610110881943) (lf 122610110881943)) (node (lf 7852630109) (lf 846777895753285664) (lf 7852630109) (lf 7852630109))) (node (node (lf 88521357615255) (lf 119852807864325) (lf 88521357615255) (lf 88521357615255)) (node (lf 4228243487) (lf 9371909871923351961676) (lf 4228243487) (lf 4228243487)) (node (lf 1859747) (lf 7305631306099873546252) (lf 1859747) (lf 1859747)) (node (lf 3293463) (lf 1153030367398641702) (lf 3293463) (lf 3293463))))) (node (node (node (node (lf 1204359) (lf 3440943) (lf 8560181059691454447664) (lf 1204359)) (node (lf 7010483411371519295630) (lf 1026938369496236039) (lf 7010483411371519295630) (lf 7010483411371519295630)) (node (lf 4228259873) (lf 117655797940302) (lf 4228259873) (lf 4228259873)) (node (lf 131407277777095) (lf 1153029266142167052) (lf 131407277777095) (lf 131407277777095))) (node (node (lf 9597722763) (lf 3490145) (lf 140750642446404) (lf 9597722763)) (node (lf 11342766245) (lf 7896044219945569435678) (lf 11342766245) (lf 11342766245)) (node (lf 14564335817) (lf 1022399588314824718) (lf 14564335817) (lf 14564335817)) (node (lf 1941613) (lf 999913476015652878) (lf 1941613) (lf 1941613))) (node (node (lf 10134659219) (lf 918821194462494750) (lf 10134659219) (lf 10134659219)) (node (lf 105015240155279) (lf 963865983540903982) (lf 105015240155279) (lf 105015240155279)) (node (lf 131955422757008) (lf 1022424878290599968) (lf 131955422757008) (lf 131955422757008)) (node (lf 2007251) (lf 855766398747000854) (lf 2007251) (lf 2007251))) (node (node (lf 50031738707979) (lf 918836583665713157) (lf 50031738707979) (lf 50031738707979)) (node (lf 16577405079) (lf 8412634134196832010298) (lf 16577405079) (lf 16577405079)) (node (lf 12691900403601495359512) (lf 124807858061382) (lf 12691900403601495359512) (lf 12691900403601495359512)) (node (lf 9445881521099197104318) (lf 999903581618815008) (lf 9445881521099197104318) (lf 9445881521099197104318)))) (node (node (node (lf 1220741) (lf 3473723) (lf 1153025970560024632) (lf 1220741)) (node (lf 2617548835) (lf 1144034161046044762) (lf 2617548835) (lf 2617548835)) (node (lf 55530236715075) (lf 981902374564741206) (lf 55530236715075) (lf 55530236715075)) (node (lf 66528037642343) (lf 7305586271203111387150) (lf 66528037642343) (lf 66528037642343))) (node (node (lf 13758472331) (lf 3441009) (lf 1153049061915164752) (lf 13758472331)) (node (lf 1433771) (lf 981871586225799198) (lf 1433771) (lf 1433771)) (node (lf 1679437) (lf 1044959917650018318) (lf 1679437) (lf 1679437)) (node (lf 7584211023) (lf 8560009907512451268628) (lf 7584211023) (lf 7584211023))) (node (node (lf 12147925139) (lf 1144001175831429150) (lf 12147925139) (lf 12147925139)) (node (lf 7583703087) (lf 1080959576134516782) (lf 7583703087) (lf 7583703087)) (node (lf 14698569923) (lf 1044959919126413348) (lf 14698569923) (lf 14698569923)) (node (lf 958565) (lf 999887088541499418) (lf 958565) (lf 958565))) (node (node (lf 10805797005) (lf 1080966174210916410) (lf 10805797005) (lf 10805797005)) (node (lf 3825639449) (lf 963872582892437562) (lf 3825639449) (lf 3825639449)) (node (lf 9224371956382669815962) (lf 127558583386204) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 3178761) (lf 1153040262600785952) (lf 3178761) (lf 3178761)))) (node (node (node (lf 598021) (lf 3260743) (lf 1153049060304551992) (lf 598021)) (node (lf 15369281699) (lf 131950321795184) (lf 15369281699) (lf 15369281699)) (node (lf 56630151028807) (lf 9372026973210245202010) (lf 56630151028807) (lf 56630151028807)) (node (lf 1080992019110461640) (lf 7305631307199385174030) (lf 1080992019110461640) (lf 1080992019110461640))) (node (node (lf 6420178585566483398790) (lf 3375485) (lf 6420178585566483398790) (lf 6420178585566483398790)) (node (lf 11879620749) (lf 8855464062964560855070) (lf 11879620749) (lf 11879620749)) (node (lf 936861435992506508) (lf 1044959918052671508) (lf 936861435992506508) (lf 936861435992506508)) (node (lf 13577312605488510992464) (lf 1153035863748902932) (lf 13577312605488510992464) (lf 13577312605488510992464))) (node (node (lf 10671546515) (lf 1026916381478387758) (lf 10671546515) (lf 10671546515)) (node (lf 12148170915) (lf 8855355988668131672116) (lf 12148170915) (lf 12148170915)) (node (lf 48934106488855) (lf 124806381666352) (lf 48934106488855) (lf 48934106488855)) (node (lf 16577781975) (lf 7010501426313609642016) (lf 16577781975) (lf 16577781975))) (node (node (lf 18144022454295) (lf 1035940073407561804) (lf 18144022454295) (lf 18144022454295)) (node (lf 9224227824150620029098) (lf 963882476215320652) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 6241787937) (lf 6493920523659648335884) (lf 6241787937) (lf 6241787937)) (node (lf 3293455) (lf 1153049058962374692) (lf 3293455) (lf 3293455)))) (node (node (node (lf 1253521) (lf 3473751) (lf 140753059151976) (lf 1253521)) (node (lf 11745419427) (lf 8412499010814847860766) (lf 11745419427) (lf 11745419427)) (node (lf 5436416071) (lf 1022405085738827788) (lf 5436416071) (lf 5436416071)) (node (lf 13355938164704931299370) (lf 7231952417295469838350) (lf 13355938164704931299370) (lf 13355938164704931299370))) (node (node (lf 9731956877) (lf 98964972404743) (lf 9731956877) (lf 9731956877)) (node (lf 26941189349415) (lf 810743598491795502) (lf 26941189349415) (lf 26941189349415)) (node (lf 5436465229) (lf 140752723296278) (lf 5436465229) (lf 5436465229)) (node (lf 9445818464106941382832) (lf 720658409925640214) (lf 9445818464106941382832) (lf 9445818464106941382832))) (node (node (lf 10268893333) (lf 98965106835508) (lf 10268893333) (lf 10268893333)) (node (lf 103916265447589) (lf 8486484157588052852788) (lf 103916265447589) (lf 103916265447589)) (node (lf 122609976631447) (lf 124809066807384) (lf 122609976631447) (lf 122609976631447)) (node (lf 25502253148) (lf 7674674284960909033504) (lf 25502253148) (lf 25502253148))) (node (node (lf 88521357582479) (lf 125353386082382) (lf 88521357582479) (lf 88521357582479)) (node (lf 69823216705583) (lf 981896877006602316) (lf 69823216705583) (lf 69823216705583)) (node (lf 107598678076773038304280612) (lf 1153009474932572172) (lf 107598678076773038304280612) (lf 107598678076773038304280612)) (node (lf 3244315) (lf 140752387883046) (lf 3244315) (lf 3244315)))))))
set_option maxRecDepth 524288 in
private def p35470 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x210e36983328e3f0f6442185b08ab714e421b84708aa7154c38f855aa42b47b42de869d0a8214fc1629213858200c2908c10f0476021c290436b86d60da48ce51b18ee21b648d848439086213444a520f8ee21d6436a879aa41b043411d487d91a621f2905d09d0bf63f72437c8a110dd48264268842a3f31adc5b086b123f2171c5b0851916de481e27f90baa40b127c2c448ad918622b2476c8ed1072480e3c392018e1e0f528ffd11d11bd47f63708339065d44d61f9819b23ee0f5c33e9134a3f7149c2d451f98d621eb28fbc3f321c147d6471889aa3e7237c433c8ef10cd18762f6861ca3e31d4c3618784a3df040c07051ed8d261cbc2de51eb8672109a8f4c4650c31479e2278030a33f0ab41e750d9893a022a86bc4b521ad43563ba90d507c643641b4836b233d1fee46d87faa2d345a403650d58eea1a6c16682cf21a947961558666916b22d44718868906f225c41b51e38a4e159a8f0c6af0ded222e35e888aa3bf1af43c248b7916e19fa8eec6d10f31476e29985b6a3b31d6c3cc51d78eaa1e228eac775036a16ec2dc869b0e660f923dbc7b711c1474e28086e2a3a30d8c8c050ed8eea43b28c3c4a90d56461a3dec7bd239f237c3bd51cd85921a728e5d19d0d39465622b84dc9117227c4459194a37706a48dd51c98e421ccc2aa513d8d6e44f28e3c2c307d644f606282f69117222c3c287bd0e0644f28e2c8ef111546562d685ab0cea46528e1c6c90f15470644f8b82a27323844718848913f23b447887bd0f6e237c44691388f731ee444f51bf819a3a9a8dec1a9232f101c3ba9196a3771dd41b1840707c146e629a8537006146de3ba840f0f41163e3b18165077116262c787270b1146d68be91b38ea61b0c3c351b1881a1e6a8d7c4130f3546b62f985f7050d22ce3de88b30cfd46ae33f88df11de22ca449c7b9112546a635585c50ef346943bc91a791be1ef444588ed2241469625686c90e061c1c3c291a38a3e16a28d0c8e31119467e25d84b90061467625b84b30061147e28f888ca33702bc21c812f006146668bd88f2a32f0d8c1f251958e1a1e128c9c5f50bee00c28c8c7550f09463e4738865918621928c6c8e111c622f28c5d0dd11754626298858ca30f23c43db888d11da1ef446f85c50ef21c1c2d4516f86c61dd420382c922dd4616203918385860d8c3ba916ea3031d8c0b283b2a2ff031417a517da2d623b2412c7330b211eee3dd8824a2f7234c4555179856e0c3a875d0eb0cfd1876232861ca2ef031417c51758ce219f4371830309e945ce29c87630b9605942c8517183220f3a8b7c1a907c945b6445916b91de237a410c8c3104145a645c87c4a2cf0d9c39a812b076545962188472863b014c310831d050d0e3e020829f048609a21c2c3850e420e3a8b1c5390b71048e09281230e6945861ae83dea2bf1d8c0b350d386b60eca7dbc76121a53eb62b685750e693eae7d58fad08fe3eda7d5c48109163eaa8aec03f0312022a313c5f30c4e1a728adc7490711455e02a9156a2b33e5c2418fa09f4f455434e877303753e967d28fb308fa3e9a7d2c48309123e928abc43508e1434686884770922124c26e51558eea0b0c34e5147857e451a8a9c0530546022a8a8c5b30d39453e15f86b7229b12d434e514b892614828a4c6ef0a45451e36b8330a28b015424b808aa2873f2c36e8fbca2833f1c3c88fcaa27f1284377866690172374405485b831a08ea41dc8db10b5200e41d88e3100544f646f8780a27720e442087bd0f72237c44991398b5616b438391378cde1e020f9c3fd019a07ca89ac7150b5d44ce250808aa26319b43c0912f91be1ef441c88c507aa19ec38b466d8cda19c438b83d5118e234c41e512d8a721dcc2df84b908e544764778838a21744642f1451f8f6e23c228cc5190106147a87cc4ff094e1332631c4ff0bcd31161ff86cb056e1e2c88283d8985f05942c54b8da1f22b946388b8d11be1ef444588ed188a315c2e19121185d31163b98c44971b44745c6910b0e6e1cfc63185f10d6a099c3088457181644ae35591298b8e1dfa88ec741221531160d5911d0b7214e462246098be21822893c7f311961f6a892c7630e69448e3b984b50b79448636484ad0f0a447e38685a8a23b172c622cc45185e446e3aa86c90f0943e687c8c6e90971eec4255119a1ba226288bc77f222b19c41ea510b8efa170c8858c56a227099c888c5f108ae1842887c77505860f8a886c77506c60f7a885c77d0ef6171c34f86a71816318c0628457096a138a880d1010f7a237c87d883b0f6e442647891078f121e2c381866b0ef543ee1eb870921f54416478910391c620ea880c83911da0f5c3878788a1ff0d4c1ea50fd89fe178a87ccc710e9a1ce487c85c30b8e315c6058773096a14cc2de8195036a2f4c200878911da23c43de87b711be20ec87dc3d90ce21dea87ccc710e9a43dc46f87bd11da0fec3c450f78e721df287ac49d0ccd43ce445888d0f7a1edc46f88f10ef243c63358784a1df1dd40ca90ed85860fac1b183e2a1d7238c45a50e98e72439e355877aa1cb165c3a890e38e7a0f043b550e183360f6286fc84721bb23bc47650db82960e2286cc5bd0e660f8a86bc5330b7943562de853f0a8200c2869c5f30dae0a1431950d1886a11e2867c75d0f411986253846509dd197e32f80890cc1) (ReplayFast.packedGroup 6 0x476295ac2311f894ace3558780a4531acc91452b18b2e42aa957d16d0ef9198627f8660a55b1ce4955c6ab0b8a4a2c954d16d0f014a9e08280e4a54b165c86152a383c2179a94ec5730b494a363dc85e2a517149c935c5c524af12a42d4524b9cd6079c72452458462179291fc2af0cc548ce25685a8a4531d1490ac4570c1147a62cb8766a35f0abc333517782060392823cffb0c2a42aa7f4cfe90c2a411a8bac43108e9452631c876682a3053c0a887af0f69394e01a8e52a25b1dcc90a50d18d9a45d2477c04f2539238e3ab91e891bb127c8a448db80aa4342469c05522591986362866091a317b494648cb8ee249aa464c771235d23163ba924a9187012491948c18bda491245cc77124ad22de029923e91630ab491448a98d6e45da451c49f0a3517f62f585fc8c3317b430c42558072095212bc03904ad094e01c8252889300ec224444580761112221c03b0885111e01d8446817300d405c40b5806a02d205bc035016d02ee01a80ba82af01240ab4155809205520adc04902b50566024815882a701240a94137806e04da067c047019d034e02380d281a3011c06840d7808e035a06ac04701a909ce025827284eb012c13a4271809609c213cc04b04f104ee01b813a889700ec22542598072096213bc04b04ed04e601b8138826b00dc09a4469809a11a2235c04d08d5119e02684668c3717b430d48a191c6228a3e3c8ef0f8d21e647788a890bf23bc43c40139172004a42ac8b910a9206645c8818901f22e440747d191721f42414c8b910511f7645c87dc90a722e442f47b391961eca426c8cb10a5205e46588168fe7232c3f947e791961f9a41ac84d1069201e4268806900b228440248a5918622da44bc8c31181222646988d09063234c418485991a62292422c84510b12186422888890a32114430482b912e22c240ec8971055206e44b881a9023225c40847b191ba1ec2409c8dd10a11ff646e87fc8f5f236c3d747c991b6204a38bc8c90e2d1f1e4628716857b207415e406d8f9201b23e0c7c700d91efe3e0806c8f6b1efc03640138f6a004a3d9c7b300251ec63d88012911b10040cd83d70e2a0f6433e870f0cee1e1c47888e3111a16c22ffc5eb0bfd18062f58600a513013c944527f8bea49fa92dc77124b547be02791eea38f1adc8e3455b80aa156a90bc2bf242d47763b891dca3b31dc48ec515f80a2457a18ec2a10639459602a9164a2c71dcc8b151618eea458289fc2b1227d0a1e029828688eb015423a447980aa11e2239c05508e511c602a847088ef015423b479d8ee21e723cdc7710f351e7e3b8879e8f331dc43cc47a18ee21e82867c771219d16ee3b985ba8b731dcc2dc43e58eea0f922dfc7730b7d16de3b985b68b7b1dcc2de51db8ee6476a125c5f7049510ee2fa843a81c7013c07140e7809e039a319c5f30c65059e028816681cb013c07240df809e037a070c04f01c1182e2f8860a8c1f17c430746318be618c2317c5f30c5d18b62f9862c8c5717cc3154269808209a222cc04308b10f7e3ba83de87c31dd41f043e38eea0f8a306c5f10c1918462f88610a4c3013c94550d78ee6435a8fac04123e947b63589260a35b1dcc8f648b580a646b233fc8b50cfd1ebe3d78012a54303e407e8f7ea53f10847e5529d81be02a494dc0ab0d394a6675781e11eb14a5e23a85f5086e1cd294ac73502624a4229dc53b0a7a00c2949cf9320e2178483b52918d2a1a4c0589192a45b48b41d8528f9f2640e4210900ea51b1b0c30d528b820a4a2605580e0a50f013c0298330a50b0d8c203858ea507129c27f84f4a50341742108fc8a4ff125424d843aa3eb01cc010826891c347d4470527d8e7e1a9c3bd527b85860bd293ccfd51daa0dbc81c527780f201dc11d5275807a010417c50dfa1be1092939c2b721fd49c6169869ca4df37ac4d8526d8d9e1be2935c40924b545ae29385aa91db1dec8b588ec90db230c436483987f20fd44a447bd8f7a20e2934c8eb1096108a8dad1b50ef5499e1a98372a4cb0bd434d84e29bd700f40208deaa4c70d741f4838ca4c300f40208349057e0bd292fc6910df949761458d52a46b48d4036524b862e0c7c1f24e5380da48d405d4deb8586492a6e9cdeb007a01046e980f31ca537ae01e80411bd5496e368879aa4b31a4417a4deb81da03ac6f552578b9e477292ac04100863d747c285fb1ef5494e88e8846a4a300fc0218558a49f14cc2ac48ab9156234c435524d86c60ec2925c3eb05f149261188fc8a48f00f402184e2914f230c45352458d8618623e1c8cb0f8601b243bc87700d9202e036880b04a5490e39f86a70bd60e2c1268d790bfd490645288d311c948fe18c82868fdf236c3f75229831a48a291ec5c30ef148ee2af89f48f8b1f140365239860a157c4ac47e591ba1f9291bc06d016a48d63e687c09af3229446988e50ef534be6bc8d69084234ba919c11702a948c602880530771231e46988c70e2d20be471882e910b232c44247d791b61f5a917c8750f9b23743e6522d84360ed2915c18f245304340455227821e022a518c7cd11ba1fc2517ca31145e022a912c06d04aa202e40587c08e371cb438d85548f8b1f1409a88b90fd121de3e188cb10ed488e1fc895ea443013c19b480d9196203290fca5114a6022a90ec1050115486e86f8422a433064404552178692)) (q (ReplayFast.packedGroup 6 0x1a40328d1b1a3a152c2a18549282e3aec08b80b51df21f3c3f3813b06de3de4a17c39f07261cd2a16c3a50e6950ae032806b282e003c12a941b901a50663e780b4a82f187c7cd806900ca152c75d940f816a3e7e9d381348c3f122c7cc940f020a3974a0b848b1f32503c0858df3020a397404781111ed602047cf8ef9090e3e5402184811f2e10c402a848f1f4201a4032847b1a36347425f84d109ae11c4239855d0ebe184c30f86250d3a3d8ca1280b7047a003c11f87cf1ebe1fcc303826902aa0b143a481eb0a6200c439a812d1e79503e7cf8ef9090e3e542408f97086201542458f99091e3e84a01806900d611ec68d8d1d21b20a9415582af1ec63d7c7b5823f283212fc26c84d109ae37cca078e5d08e211cc2ae86130c3e09d434e881b01521fdc07081dd02b1503e032806b060a023ca078270a83310c4a0d5417891e3e842438f9509023e5c218847b08b2181c7af85f909163e6403584732832184c31281111ec63dac11f8305282d50a611f8254a84f046409a541784e6505c12a542580ca01ac182808f284709cca07c0b70f9a20527cfc4811f2e11ec2438f9508623e7c2c18470a80711eca018f9b09163e6403f848f281d508675d836f04ad507e46187f1283b1f9409a541b88b2506623986570a39095e034806b04ae505409d54178f922022a0ac8110fd54fee04793faa8271f343ec54119d7601a403284bf09b237cc0478135274e02daa01c5a300fe11eca048f9928063e54244940fa80a3e82a06c13727660552a01c47b0b4650247cc940b0b4650247cc847b260645640428457280619a2a05c07f0a35502623d847f090a3e5c9818f94a80f0d8401854058a42500e3778fa2a7a74f4c3ed53fb81a24fec3ec54018236068c0aa87f30ffd4ffe23d847f09163e5c7cd843108e24ff62b98f9ea7f71f3405b53f983464fde3fd87caa7eb027c07f80e0a407437488e9202a7e71cc439283b4a7e31e1c9f7d10507a94fb61538268a7d7043442d53e983ca05b49eb811b0fb61fcc0aa50d9808643629f3c5390b154f964448768a7c71d442cb8564a7c31d248dc8556a7bf19ac3c353dd8236054a9edc0ef01da3db29ecc18907020f3a9ebc09701a14f5607d80f11cad4f4e3f98152a7a30afc19853cf8ec218ca9e6cd9d1a9e18546dc53cb90221f029e4cf712052178481253c78ea646cc8cc88c0a78b1ccc2c553c3826200c29e0c2b7062145d62489174a77f2224479480387fa0adc0f9880307b14ef6118878b2232179a9ddc7b70ef94ee63ba836322494e8e1b193a2a76f040407253b5826e4ece3f287f0a7631b2c3c353af83d639729d6c83106e94eae27f8bf290c7219c431537185924dc29d4c29722d14e9e3e887e8a74b01fc1a753a3880a0b241f2539fa2d24e7a9d0c74d0f114e7e443859ea73b0a141dc538b83364e2a917d22f016d4e6e355877ea733049c0b353978e1a19d42d4539586c60f7e16183eb07bd4e4e3c185d6a72323dc474938f8f161e2433587030f014e360cd83f321f54e2e1f99352a7132ec427f8ba2a6d31d349b453878e921cd29c2c4a30cd14e0e20193818d961e2a464c75d0db223229bfc365050d4d8e9b183daa6fb0afc17b537b857e0cca9bcc2bf0d394dde07980baa6eb1b6420687a0a6e7099c1c6537187d245821f0c3e907c14dbe0a5915aa6db12b436684f8a6d71d0487352cd8e8e4b329b4c78122fa1e2233cc6790b514d9e133860a87c30d741f05365913e1e229b1c67d0b594d863a4814b0aad444e3a29112a6bf1d043be535d91121daa9adc0cd0d9a0c423e3c7c711bd4d663e187daa6af03343669282a6ab1a6c17b5353a2760f5a9a8c08304754d3e3a4814b0aa94d362aa85530e8a11622d8c67d0b614d2e2988554a69345b42d653479e62157c85653458296076a9a1c7b911ad4d0603f8522a67f0d741c4533d87f6470a887c3eb221d4cee27d85e685d70bac34e532d8d92470c27f932d25054ce613393378d6a184286ac1b521a94cd625a9314a6671e2488c85e4a66315640c7849b0b494cbe16183dea65b07a42f3532b86ba1cd2994c8e10bc94c9e246829d10ef21dc28953258e9a1ce498953238d4e1cfc3c053218152039a98fc2c322c14c7616682cf23714c6e12e82f2a63312d48ed53178eb21b543cc53158d6e03142705313a1e616a433786750f0245f43c253118b2e1792987c63508b618aa986c8930b554c2e2c98766a61314cc2a85307a2fa1dea982c10506654c0e2188470a60314cc963921508ae128c2d2818b0ab14bfe2e390e709fe4bf694688e8a40f171c90351e782960d7c8f38558a5f71dec97cd1ff07ad4bde47487b924894bd636a8759092a128c31552f38daa1d64319862b054a19a2978c1df1e41036616580d906654bbe7de92ed9f6a13a4735515f824e457a975c443108a01b2974c73b0bf921e643c88cca5cf3efc7da855f1e091c5e4498716a5cb029c06f52e38f6e233a970c2b10cc54b7e39d86390ed14b761588666a5b70fa41f152d98f82206c13852d78aca21f444752d585920f7a969d2a90b594b461a983d6a59f029c07352158d664852966c267070d4b2e4098442a5930a7414788d0a58f14cc22b8550a58b1ec43ec52c382ae4b063f787b4a57f1d1430451958d66465295ec0a723dd4aee05380e0a57312d42db52b78db2) (ReplayFast.packedGroup 6 0x516e22187d5908a1f52a2cc66728af02142d254118db61484a088518a8ab1d7420a879ca8a7044429150c580fe1692823d047218951460858520a74b02149d2544f82a6003c138544d8222512e24f8520a89304142905447a87204d2a22c33f2059510e3ec87cd0169510629981ab0b714a0694092050db651040c7940301060224251823b286250f41a7902ea8834a0485e90c30bb64322a1fc7190e4e1552a1ec6d9082e1e7aa1dc6810d1e13829bcc6b726f150e642287eca807063c2d252b782ee509a940d2810eba1e72940c6db082a4842902c6db0eb61e7494092b72422043c10085210926481295bd0bd28060cfc8ec868f256e141c2859315162550de88e8847084950d60e682f4a86342f4a15c6dd2199489601c86410c6e4892940cfc92502509685e85df21914a069408fc8a84302240408520a503500c11886db0a320d0c19f875b0f3a50442908493093e16241cb9280a823042ca109411011e38aaa10c1051d59504608584bf019e1f643e680bb1c55500e95b86db28064ffc8175403a56e1b6c81794031f924adc3ad879d021a0d3c04284150475500e817823504621b6ca01834f05120a84a02540989061f0aa02c235046642f47ff850b0a1e012c729907d05c638aaa01c109020642f47158ead0a0e142c9fd53ff822214849fec089069d45663518f978e821dea412c76302ca20942c74f958ec21b5c142862c9ec7134c26d869c876f014c0bf827d01150ebe1db8729075d37ce158938491bb05dc08b855f02ad18ee3b283c884af150c2a48734802300447b5825702223e6424293ff1f29095e0088f6b08f6095c7ca8489090a3e847cc86f30a41187e35b84e284af00447b594030086095c7cc847f091a3e5c7d082af2289095e02180111ed6187c7cd940308f6095c15786f3011601440278ef91cba152c75d81172822148a12bd15911ba12fc0088f6b08f6010ca01805501160a9c7af82a11ec608fc1568f79284a37cc7d0861f1f3601a4032806b0a963aec1b78257027618ec3f187e90f921f4413980b705fa023404780e31cb923760088f6b08f6010ca01805501160a9c7af82a11ec608fc1568f790862187c7cd84590a9617e4a104011a7fa3e5c23f8f99002237cc23e8f9509b2042ca12861f1f3623747d153fd8c3e3e6ca028f9927fa5022a02c0111be65094085847b2809509623d8fa1091a12247cc8f950216508e26c851aa83704d468ec7e70fb5017609687348023004402e4827822e04d202ed1591f4212247ca847b00ba4c0a311c2c50061017630f93fd1f35004602e8f5f0082187c7cd940308f60aac00887450a921d243328f951f3a47d4134838f0c261214264808b047a3d8c7cc81052849004602e8f5f0556187c7cd940308f6346c68e80111f2e11f47ca85430c0e188c39a8245104e09a2311c6650ebe1692008c61f1f3611ec00886230af211da008c61f1f3611ec68d8d1d0022508ca0d8734a84710dc2b78470a83701747af882786f63e22224c7e7104d004602e8f5f0556187c7cd8d1b1a3a00447ca85430c0e1cd402fc24504d1004602e8f5f0556500c020914500be3aec2428f99020a3974a0d82690bf2023c0348065016a1f3c3f3884d026a004422484c91f39506e047805d1ebe187c7cd806500d611ec68d8d1d005e08f412182451ec61cd4182856f1f3a11d42648613284511063028268887f181c334405f80ba3d7c020861f1f36500c032806b08f6152c7ca8f9d091211f424284c91f423e5c7cc82ab228a041472e808f016e1f3c40b884d00be184c3128f63060a09da02fd4370bf21124216847280bb50d47ca847d1f2e50aca0d84411d7650c41528f63047e187c7cd806500be0174035847b1f3a132405d87cf101a205c12a843f1f12071479e80910f66046c77c857b04ea184c23b543588823aec30f854b1f3550c601f861f1f36500c8a28f9708fa152c7ca47d380d20194035825310221fac3e99417826e002405a4441a856506ca019431281e11047cb847d1f2a4364028804f1df2397408b808f282d503e03480650016003ca074441a83650aca018055286243647ca847b0116005c00d861f1f3601a4032806b286a1fa409a813b0012045c08c836f016a3be479e8f790f9e15ec406816708ea0e6c12a820b0c263d8c2209425a84a3972a1ac06500d61f4440780bb08820952a18c06900d60a941588f631ef208fc1b7813b282a094aa15d41b0c3e3e6c034806500d611ec7d0915909123e54218854b1d7650ac3e780b50176002400584bf026a11643f485f9101e0952a15c61f1f3612247ca854b1d76010ca01806900d611ec3f38817026a04ec004800f06de50ac7bc863b22a609d47b1541ba8363e848ac848d09123e647ca81051cba023c30f8f9b08f6152ca0b8ebb022e3be42bd9302a83750c47ca84851f32041472e808f00ca506c04094311f2a12147cc81051cba50d4007847d1f2e01ac23d82550bf21104a1b86130c4a50947b1543781021992a1ac08f08fa3e5c032806b08f602d43e787d30f96203440e943504aa08f411f8f630c4a0a1c17e83450db6199aa1ac47d1f2e019402f805d00d611ec2fc843f0f5e08f411f8f630c4a0a1c33182fd0db60d12a18d4310012023c72e81051f32187c7cd806900ca152c75d8f9d026a1314a19c7e90fa202eaa18c61f1f36))) (q (q (ReplayFast.packedGroup 6 0x54d611f881104a554ce02584830c2a1f04a98c81b04e954be01c81710092123c9d4457f8afe04ac0b35351831e4d44a01471785620aa4305411d8236047438b85aeaa5b148428d952b8d5e138a981c491260544ce0889132aa530c6c143802701c5549e01d848722d1549604b80ce9ab335642108d6aaa47029c8c953e981da4fa2a8bc6952a2d5486028951f80a64fcaa8ec04f00de0cdc1a7551baa0a35aaa8cc0ed196d545e17c950905ed545636e8d22aa2705aca88c11702a5540e0af9290981b18dc606525daa06365c2428dae9a6334c492e8d3eaa1f1fa409a550d81e6542e04880b4aa1317c42fb93ecaa0f03f40778cb6aa0b33441b78d349a630a5c1488d30aa0712342448d90901708fc40554ffa9fe1efaa80c0f301f63242a0bc7c30f7e1f3c3f29416a9ff1f9409d54fd863e0d3aa7dc3831331354e04f80e29a87350c6b1828d1aa5350e14d82911a85536e24a94daa9f3020403f83cea9ef021c04483cea91f1a84a4754f581d645a2a79c7ef02a553c62f885f30562199404383ce933317c42fb8998a9df17ec68f54ed82da0552a75c8550fe953a6026804919e5539e0c194e58e4a1cbc2f985f508e61632a71c3c116b55386a7085e10bbe36daa70cda90bba369aa6fc5f10bee0aac13454dd85560bd2a6dc5f30bea15cc23a54d989321162a6bc34b05621be22c2c03f0b09535669f8cdf06de35d2a68c5cf285b127c8628520a6cf126408584d90a4535de2f885f300ea01cc3314cc39a4e35cc2108d5e94df064404582ad05520bd2526c10b0a35266615482688e871d0c2fd837292d3345c688836f198d18ee6968d770842359a314c3490df1161609080a12325160625086f328b90eb60d981af00610e963a3936680b701247248cc11986012c73a804d1d320eb4314863b0c4a016c2c08ea5074a095ca694581809639d41cd8e85075a0e9c748920f0b09016e02d804b1cea0e6c7428cc11986013474c83ad0c5218ec3128eaf071e39bc2c08ea5149a1d944cc836f1c62151ca164581809639d402d838f1cde3304661804d1d320eb4314863b0c4a3abc1d2873504ae15142c0463b809a3a640258e75075a1894757862900b6330c66087210e8a0e6c1c78e851cde29bc75282570a9a160674a89691c610eb602d804b1cea013474c8051198633041d683a507363a1431d857b0b023a943a2838f29a239bc5378eae8c773a140258e75009a3a648ba8e9529aa1d141c78e6f29a23abc53785fb1d4a263c2a6863aa9a30a94a6854d5809a3a648ba8e85009639d46619297092a125c7528a4d071e534e35a8608949b3abc74a8e6f0c1e2932a68c4970cc929be3a28a4d0eca3a544cc854f0c770dbc718405b809639d40268e99198633043a4805b074a160202dc05b0e92012c73a804d1d32330c66083ad074a1cd429a847080b7052c0268e99092e3abc24a8ea506da012c73a800300b2016c71881370fd620dc1cd863b1d0929363b285fb1499221e42a888692d30dbc2fd898e8b0b012c73a804d1d3218941428eaf0eca29bc1fc89688b0316042c28734a99f39ec2108e84a7c7149c9f154cd8c220aac30454cb8a16141c58954c98d6e0be2a43c73b290d531e08384e090570404972422980a2013c11446558caa20ac3f554c5896a16eaa61c409219d51f6a3e88cca98317cc3af93878a624e1aa5fc7550a4e1c02a5ed3070f0952e629394b8a62710743b547018b864c4a37fc7010d021bfa471c5ed11c5396e0f88e5aa97706040b354b98b8652de3c0916d246552d63a885c30b2e1e04a59d2e30ecd4a8e28384ad0d7e1a8c2e1878111ce237c474886d238a1ee427a92a30b59489614b9224a96317243d054af9eda3e6420d8f7ea95b239c44b86dea957191c3b354a991e622243b3540785820b14a0351118e8a4442a53c76710f21862a52c889117d528e1e09266a943195c36786f6a93f4efc3c3549d893a1162a4dc5c32466526644988e90efd494e9298422a92f1dc43ae949586b61cd2a49c63506721b82a48c7610e69523e35e874d0c8e462c3c351138d6e444aa46c4b509721162a45c2670d6a0bca450c8a11179485622b92150aa6156425194898a621692a43c6470bf952160c79483821e08ea09fc361027e0e22311c2fb05ee097431154818a664d3aa3fc14b070951f686e8784a8f706d486b54798c2a432aa3bc4570ab151d60da94738a72448a9b3c6b526cd462e8c586dea8e310540b3546f83d64feaa36c30d04e151ae1b78252825304ac09487348fc321443f05461a8c21ed2272c1850af6059a26fc117026d0da6272868709bd0b361b482cd07c551a623e842f026a50e422142738c2a09caa33c6b50c1551960ee93f4a8c7000405b54618fde1f240a9827103ba0bf406f545f81e600d402481170f8950c6344869b09c1504625186650c22199ca02c6ad0cc94a0642887f8a40b1b543d0481d8f8220741a2479fa62e48149408fc904621e7ca02902f067e107c84a88c9082a29ec5408a790a0e119485e8493216150163cf808901061b6c464834e8f3f4a047e49205262e1b6ca0890bd0bc2430ca2c85a5219a50c4042807f032240bc1a7905d0db20a743cf83192809504636d9411205e51760888520a44b012c01c823f244a09cc3e488090f6a192412a5411a5023f2411a8231067e5042a12d4251f91) (ReplayFast.packedGroup 6 0x468e8c885272345595e35886fca6370b0498d564f86b60974b2756558306059aa49c6d7065e524c3165653823e059ab28c6472bcd593e163827f049559367ca8fb7092e156e2ad91570b794f7e353873f0bfd211e3a687391092211c3db90dd27be1deaaf3c6c12bcd16ee29f83ad0b7216ec2a0964b897600c2b24c283049514fe29f84b90b6d187e25a80c50c3d591e12e824aac8b06a4b21c35d221d47f636b8f95050a18d48fe562f91be19dcb175641857e1ac434e471f83361e2c3c486770cea1c3438f563f9f6e3e54a64c49708e14fb635b94c927da0bda969c4a90b8a4b4ab1ed3070f0d58ee7cb91ff24e505460248150823b14bc08e40af8d2e02baa9ac2952a69220e0bb8882aabf11f4aaf5533852254caa8ec0732a3948563a29214a52f015494b48878902221ab08c48f2c21579e35195e6a18b07ac86255a185225682ad9c0f12b65507645a941c91bb120446e55d78e9a575aadbc11b2b6d56d607895b4aaab025caaa546f81d651baa2fc16d28bd50461589410a8b3128ca2c43b7807e0eda980c745260158860b89620ac1305d4b04522780a2489aa9dc1752a7556e607895b8aaaf03c4aab4621854a1882a9ec1712a79553e078954eaa53040ca9454d78d62535ab1cc17302694fee07593fa84e70a44139546b852a51aa96fc74f25bd56ae15595aaac33125cb0c56138556584a220c2ab088158de0c7956eabab12dcaea53e182864f82abdc17f2af510fe155843ea90f1a84a4355178d06545a471c6c511c5528635694a0a7b703c49ed53d581fa4f52964c75325914b1e3a292c691a31d4c46848c382d6230a460c753118122e63ad88b8916f0a8445b48cb8eba232a02dc04700b5354e07f8d52a40b1d6490253398e8e4ce28b2c49122c902be02e80af03753a060f28e80ac6b102488655fb86c257eaa51d19d06d606b41f152138e7a528a228c0c50be212d489684e30d3a06bc0d984512425494e1f892532a854df61a4937cac674824475877cac6308e411b808aac5f44741ea53f18cd619c49f8562d862619f427c5219855a4862b15c2af0cd1221e0b8842f0abe111c443859eac53122c07e87b4ac4f1d1430748af902622bab12c49308ed56ae24e95aaac47151c2a78734ac43157c08d8156ac3f1d7c318561d84324a9ab0dc04902e21f0a3eac2910bf650a2035c06b00c602ec3ea844486530b2c194929aac3318942395617820a585610992baac27181c1345611853a583e0be87c2ac1b1ac437d560b807621343e1800708851f4ea0787d2ac130dbc09d5607897e146a979d2f30cbd58160f09524ac071a0434882f284ab01a40328254ac03008c22c5133855e44caaffc0af015a1a72ae4c7452b9157f60878522abf70d7c01855f9820a146aafbc6af0d3957d635584a90b8a132a913c181244d57ce3ad925aa6571dd499555f18db2105c3cd55ef878249f497192deabdb443c8aa81b1035a464a477c10311dd57ae25384caabd3463437155e7867e1b82af2c49308e54316aa9811b27a50cd604190c4865b0cd4348832c86231b0418855e38bda1aec45955e18b7616f429c85d8abbf097c12555dd86c64b52aedc1012575576629c85c90b6d575e39c94bcabab030416280b0aba71b3c31555d18b9a1e72ae7c7fb0fc5544608b9510ab9b05ac41355cb8f9a5652ae4c6ad0c15571e0428081047504be3ed952480bb04bc02e55c5898a570e04795c2a2231acc88855a1861a5682ae1c0eb016d57061b3813085b30b6434e55bf847e09c2adec42f08fa110aaddc495011556e604b9556ab6f00d407d816d03be0124a79d4f30f6956d6262946eab6707bcaab55b184324fd2ad7c20727e956b636d8518ab43185413b5491892a063c94e545b8986516caa642fb89465242178c2f10d120beaaa3c0470f894f86012801f002e00ac9f048dd885e568446e5491831e551aa0ec02b050e0d9ca4846218c420a1c36986669107167ca0e8882ab57181c33255a9892611c2ad3c1912ae1569625185a4ab47040407055a18fe2204c223559fa9a609a2a9cc7492a71566e0c7959aab3b045c0b5855d283d566e0809599840e08eaaa6c0f72a99565e07b84c52b2b024405b55938562022aac8c5330b79563e0c7958d820208eaac5c5a70ba556260c7823aaa2305aca88558783ee4e62ac2c1fd0475560e04780eb01a156060948166aaff06448a95511826a1f8c3f79510aafb1254238557b823e085c0b3557987320e4439a557785564512abac5330b7155ce49f893d011555c615883ceaadf127c2d2556d8a8a1534a175409809a5022ab5c017003e022aab4c015003a022aaa5c20f2a95559e26480b6a91301fc0419488aacb127c087851aaac710cc22c5561893e15cc238555f809a10bc975425580d6503c12a880d101e1f3c3f480b5001204d2aaec2b10cc9556e0b994268147028c052869caa9715dcaa55559861a033aaabc4e901a155560f58305019d554e0f593d68f8b00dc3e25551806e05dc24587c4a5cb0844972554f811e553626180b6aa9706149cc55498a621642aa3c03d020e022a917c48501e2130c047922f0a25551624f852290bb11f421784670886204c42e554387e249caaa0c7390ef50c5e18b83230d3954fe1079398aa7b157c0aa553b82320dbc09b443f893a10faa9cc605071d54de0c2857702cd)) (q (ReplayFast.packedGroup 6 0x5f0635a83ed02964ce413382f926e6114c05e95faaf7f1abc37c57bd8cae48a2bddc6af0da603141a482bf05ea0da4ad5960caf7305cc3e257b786925b42b70c7592dc15ed68d091faaf67191cbd557b18cae1832bd7c4ff2bd552ae44b97aaa94b1a8432394ab294a5eaabd6c89b0bc55eae35f85070dbd5ea635d86de8cff129c33f57a78daa18b4b70826b08b60c4c27b886f10455e6604b9798af4b13ecb49540d822e5032bd1c2b707a9474e35291d2ad071afc2839682a5f34be43be57a186925832bcfc43108b15e763a294d2af37416482885df1f0d18a635886d30c515e660f59400af2f0cd428d57958a0e1b8abc9c50b0d4a1b8a8a7c7730be61b5c8a756f98d9e5be2bc8c4570c3d5e3e3a2922908ae18d49858550a20b1d242a8855508aa4412bc6c2432c255ade35596b6af1711642ac57898d1e138abb4d76910795e1e21e85930aa152ae39d94aaaf0b141c2858be2af07142c5aa57818936156228fc51f2ef944160a4808a911b10f42ac471f911a441438f577f857e1b4c1a4832eaefb1b243c3577b8d0e1a3c37c42e185a20b8434e462f8d9e18ba236c65b0ebe1b3c236862a958b1af43648ac4aef3116c2775777817e12dc27057758d320ccabb9c0cd26d95dc69f8963caed70adcbb5576f8d9e1d7c32b862aaedb1ac437c576b87aa47fc3c0574f8d9e5d3a450c64711415da64188372aecf59ac31957638d025d8abb2c6a30f015d8ea1d84e32ec3126429053ada75a2392a6bc2a92c06535a987c4a70dbe4c3c277575f854a0cb233cc8e511be231c8e2867885030b1c14056298f5e58a2ba7c6ad2e9d5d76250851aaeb70adcba657598e9a477a8c8c6bd23215d5e2f9865f1b995d561a98376aea7031c19b5751a9621a3caec574f8cae1be2ba6c6cd094e22ca30dc6350c355ad625696b4ae971d743cec5d30f395d2634882f6ae8f13ec27a46098d5a1822ba2c6b105e9592e29f964b0b6d16fe0d984bb0b7d5d0e13f965eae831ac417b47c786a61f1c7cb573f8eba5ca2a94c2a12a515cf61fe963aae770d8c887c1b5221d5ce63b1853902ca172c2c557378b9259dab9ac2450e695a3e1b2968eae5706acb95573387ea4402b98d5d90d1e4762b97d07720fe1d9481c572d8eb61cd2b95c5cb22c50dee1bd8734ae531e74b2987a0ae4f1a6c2de5725808200fc1c657238b9a59dab90c6d929631d6ca5856538da21eb27b5c17f2ca53c2e1fc93b09cef3dac78581e51ced20261ac83570f5e2024129571f8d5658eab8ec1b527455c6e14f8286ae331af4351963cae2f1dcc369914e8a3f147c9195633ac6649cab8ac1c709c1473636991ccac831b4cb2057139f8a5c4682c842120595c3e22d96e0ae1b12d4aec570b8b9a5bc29fec08327f95c263b886d9229d5c1e75281e51e5d5c163ae84152ba15c0e2e7879cae031df489c8424a3b317248ec56ff882a5bf63ae879aadf71d7420a925aadf3195c37d51b78eb6173c8db56f787da5bcab40c5cd2d014b561ae83e925a95bd67478f1f03ca3e72b79c349057e44f2b78c415219d5bbe20a96ed8b9e433a811c5df20455a8608b816b2d415bae0a68566add3236421556e78456074ab72c2c32c694b5620692d4adc70d6c0a283cd07115b8636a862aacdb0cfcb36543787e20f04a1b9542adb31d6c36c96d8adbf0cfcb6f56d98b9e5b62b6fc6c10dc55b7611581d0adb71d6c2c35183881e460ab6cc4170f41089e20a81650b9e089ab6bc0c303b55b561f983f1150d5b4e1ad92ccada30afc9bd965f27ea5b3e12182f4ad9b17b436284ad11495b2e0b1853d02615b2632b8f94ad8f20d447556c58306467ab61c3a50de21c5a1f0c1a907c15b0688e867aad7f10448fe56bd96760a1462d52cd87da4b3233dc67b0e260f52a49c14d04d60ee2140c281292540167b89004ad7700f401f81d2a5b70d7496d56b9891a1f0ab5bc4a7114909d640b8274ad6b1b34452569da7ae05e4b4e56b380a6015431956b18d360bd2b57d62712bd206613888190fe95ab619f86c12d2e4f040f08426ad5706d4b215013832a4e8a7b8cf7120255aa612183b4ad4f090c14356a588124c7a1efc40907bd5a8e20d84211f395a869da8152ad3f18fc3a78768ad3b12349ac56478bda591ab4dc5012bd55a66208939c9ee310747b8569787e20adc1ec569581b6044ab49c3ed018a50c489e56918bda1b1445247478a721cd238bc3ed0e8e4ce41d2826726e64b3438b849d05e2030c8ae568f86ce00c2b46c7610c615a2e2d7867d07b15a2635f9486ad0f1d8414283b4ad0b0e5419956838d42191c36f54878a021b7a450d48711421b7ab40c1ab2989591e3ab88c686bf0d7cb23567f8daa1d64316567d84be0bcab23c2c12c8d59ee343869b05f159e6020803d05e159de36c8413219d59d601681baace701740dd53738e8e4dca9b8c40b26e14536357914cace3070c17c4f8384ba0be2789c1c307060bc2219c43309793a2678c81e51d113a067c18e811e254c7e1f3931ea3a71afc8e9566f8d021a3c26e48d990962362b36c6c10dc1577620295dcacd701542378030acd30a8c14356678d1e16fab32c18502cd4e763b0939cacc718fc633566180a2013c113565f865e47bc19b54cda99a199c30450f58c1643d430851bda9861a448de565d87f6475ab2dc2c908160f92b2cc3fb0f15) (q (ReplayFast.packedGroup 6 0x49f29f7c5f30be21992476c8ed303e1c249f7581f8f0e1c0c476581da41e0a1ac0dc6a30ef55da644988f7112a4824c0044358c6618b421a94c89e2f0d4c93987412ed112ce2598bca9d0f3a1c7c481e51e2d4c7e74487910c3b3c6c0f28e8a87d3114c2ac438d8d8a18720d8d643036206b48c983e7263e0d743a4877507d2052c1c6825d237255e2c0cc0a100611d1e3b98746b02f1b6c3d558158e2a1c34383962f87ea4fc69f897712c5e1deabefc749008200fc1c54c638c66318c3164efda3fe5e8a38bc6b50e2d1ece73181f11df901663f387b300b204dab16c6cd019a58b2405c04b1015478636891e0a2ff066cbef46a98d6e45fa33fc5eb0d5219fc94154a78ea2119436294a6b0273e747e287911f81604646f927ca3d31d448f454878d7e521a9bec6b126f9603e11885e8ad0f5a1c20c580d8dee1be4088851ab017406c2fd8fd0b01307e4aed48d3ae7245cc24a88d2918318e4460580787ea46d2c02c3f52c79529e31c94a6a90f191ca435727850a5dfa96dc1b52e4e4b6ac01d27d11be447486e980187ea4802bfec6cb07f21e2abfdd17d0f1548063c587890cee4802a49d4930ad55f9615b96b4afbf16ac38a938aaf53020c043823aaf0f1ac4b0186fca76b045c0b593b4acfb18dc5735667a2fa49f2af3c6bd0f154f069d2920ca66718dcbd45179867e1b0435085eb07e20adc93e88e711be23ac4108897114a4474425917927825b7cb3696970846109c14880f109ce19249eb817926b146a6b8585cd2ccd468eb4b91ff2a81318e24b82ab0cd12f5e474938c97ab5dfc358834904fa1be437e84a10cc92f2e35791cc978712b48d14bbb832a43ea5d7c6bf0d822ca25d0c8e7112e579a5a7c08702cd2c2e11883fb26652a960f48ea8936f0b04b3e49b5892a11d23a5c23118c5135e4da89b709ae1d04bef44d789ae2c2c5e1874b17424c645ea874d0ea22f5c2e48bba8e97135c35c8aa504621aac2e390e711d6212c8d4874b0d722a941188749169e2f541e0874d084a2f5c1f798012e51135e35c8aa50462135c5d097870e8a2f2c35485c7175e13fcbfd578789ae2e8435c8aa504621aac2e390e7235346a4bc381bd038a3e3abc3cb0b17865ff4bc351a996162f0cbfe97e489af2c2c5e193193006115c5e591a909ae115c5e58b0b17861ae4552823124fa23a43dc85e92ff313ec99a44d788ae2f2c4db8b0b1786435c4da844f075a10f435c8aa5046214cc2c98555037a070c0e286a724fa3e3c47385db114e3e2c30084d7049a0b0417c51a98d722a941188b0b17861d245a78bd507821a9cbfc954117ae23942e4888923522eeac01cb0b0c3e2f0ac00cbd50e6e2c2c5e185c917765f4c5d757ff889e187abc3c8e90f72239c43285330b7a12942f1978709955f9647487b90a6615542c985e2a5531aac2e0870d0e064aa493553918b82461c9c8878911261c349354b0b97aa2c2c5d097ff2fca226abffc6b9154a08c45858ba10b82179cbfec4ff175d5fee39f878111c2179ab39d5ff2ce52c2e2e18b0aaff30fec5e9d0df27412c2ebfc8b0b0d722a941188bd311ca237c47488eb111247143dc884b248a179c27d97fb169e1d045ea87ad07821abc368842b06721bec5d7863524661c343b457fb8b264d3c2988bbb0b2e2f52bfccbd716161ae45528baf267a23c43db8bd2afef072c2aa4b0b8d72169c86485d70d722a941188fc511922c2abfad3a72b992c2e5d786b9154a2c2c06693b71d515fce2cb90c0afe3029c0dd4bd3a6462f2c91484572fe21e043518bd3018a1bbc1b457f18e722f52bf7c4e91e59564e2509592afdb3ab40f28f368e7b0f0439e8768a3471b248d151a98b2e438a35cd7ed17421ae446f90e917a91ae68d48bd70d722eec86e911b175d5fb68d48bd70d722eecbf58bc3297e1d0439f8b4f22262f2abf5c1ab21ad46a68d4973f882a5cfa8d4cbd50e721ae45dd91a90b9a2ebc5e192af2f9946a62e385c323522e82bf1c52729355f7e39f8b4f280e2f2a8d4d6811785219e3a687848d732f544338bd70d721d343c288f10f6e23cc444873923522e8429897df0b962f0c2e193232fc55f7e39c97df0d4e5f8a8d4d1a917ae219e43386d12ddd46a65d791a92e562f0abf4c7450c155f9e2e19322afcb1edc87457e1867e109a6d5c7b70efd219e20a8baf17a65f845d085190d4a129c2e78baf0a0e5b6458586b92dbe22ec43390891b5613d418588b2afc31a8cbf057e3af1e2f2abf0c5cf175e141c5ea86b90e725f7c47388970dbe18d4323922917955f7e3c085c326322f0abeec7070f011ae635c97dd16161b2cb778bd6afbb5b645eb86c9175d202e145880aa89f1fcc40b944eafb7023c06757d98936010c0278103243140fe20f903eafaf1abcbeac7a70df15f4e2cb92fea947004c40081a086d71abcb2d873106d64732454c6b705860fac45480c508ae097ca5184e2afa31d241c657cf87760fa61f4814b267f1d2499f57cd8a4e48caafac487091657d2be5c1330ab15f0644b883ea80f0fb40a593392f824dcc2299406af93045c3e257c7857e0d241f6948aaf8b4b8c93e471f88021c7aa6bc34b29ad5d5e2f89756a39b1dd48e6514d8ee64532ad9c0972b6555560779554adf31ab4b7c577d8eaa5df2b81c75b2e0559261b29648af87128c96e5461809651828f3c72123cd) (ReplayFast.packedGroup 6 0x54849d6935b2a0b5484392873106920d2c17188b52d8e0ec29adc24d0be6539c34a87310be21a0c38e83871ad62e44a82811f26b60be294bd2972759539e52c863914d94a5e31a8c678d061a2cbea4a538c6a4eb434586832faa1e9c52985f3308a4eb431a86830d161bdc6c28111055a1cbc38e82dd27b235042fd8d990086126490c855494a74eb431a86830d161e9c37b82ad0be217cc2fb8c6714a6369430a8d550c520a1a529c5f114a6294408882ad0e4a1cc439585f30e3a124c90f921929ce4a5ac22ca5b0c7229c2c21c72f0e3a1552934d26924f9610639287310be617dc1d988b727e553bea778d10b07f07240de9290ad8f1c9434a87310d060bd4c1e834906960ed420c96c702be085c948583d8d2a1a0c17a8349069622d2c1ac5c30b8e30028d5c6930d0646aabfcc5f70bea5fe2c14c2192a6d609e397871d0aa1598e07f808aa75b1ea42f885f30cbe4eb4b318dccb04b0a9445a56638be6598abfcc3ad23595e9e0e28141039e4a42b31d6630c8e18dc63956638be217ccb318c6caea71b746b35747abda1062b63c7250e6217cc2fb8287076260b420c56298e4a1cc418f831b076156ee398871d07da0e2434a868305ee07246ac8d18aa2b34aca8a8d14aaef1a2c34987310d0657b2a91c201047552ae397871d2953126c2aa53e582e603cc3e191690f9e1fa405a93b9801258e29d6c5f118d617cc63883d90c721e94bab535b817a464a9a1c1272a450f0e1e187be90df1b4c43752b98be24ae2992c4a127dd2e465cb8b8b0c722e428bfc6890d221be2574c63f15d10b3e8bf82cea57314c43a293b8a43b127c90e528da7ca23923bcc6a30ef14a167e290c10bc242ea923d093083e3f128e8c5df0bba42da8bfc079250a101c8e882a32c8a0f3a167d285080e4744151876306c648c40b29645035253dca7c965b07ca58c416780e3043d45269d68780a24b5a3c89250b98a4e4c927dcc6ab0e7218fca5692b29f5f42e475384e9215931be85e90b109d23ab24e5c07100ea16944e5805500a214c46374c758a724ae2637c7630b2131a63ad8539103d31760388075186a1692624c4ff15d530d63ad8531103d2bae2e18aeb2f59272e4e589a697b347c426b4aeba3421edc9358707305d272e4e3873900e201d42d289c715d6164c97f89a3245218d45ec89cb18231d34a54886697b318d44e38a5f0b92173c26b89af12361d3c2e1876726864912575c9b30e7e0154029859315d6272c53089c70e9a219c47988890ece18d431c961f09ad2bae4d98aeb09f6297c26b873f00e201d42c989c70b4a1d3c31c85c90ece26bc46b85c325192bae4d985930e7e271c57588e511be222486e88671396297c26b8bbb8e9e4522433c6c910cd2bae4d9873f25fe268c99185c3266a26ba531c6a723e218dca5588f494c301c403a85a494bf1b543ac96b294bb4a647e5487f83ca3ebc2748fb890e35b1c1bb486f8d620d2490b86fd018e5d1a411c0412aed207e02880550b211eee5058a07006119fe3b183650e6919662af8f368ad705c4a004503883e419227bc0552b7512be34d8689248d0f661ec8bd914be5cec62e43d994be31741ec8c750f4612bc5758401304a23c488187b709ee2eec86b44f7986a304428c9206895f12bc52f972b18b912be25788f10f6e297c62e982924fa171c6349301182112be1ec8c751892446c61a43d98f5a298cba983d9107a21f441f886d104245fc57583fd056e297c62e8a6114ba31243ae8c350d9a03349ad93570626304413584af18de1b54319845b2ff213da257c28d019a1b343ab846504de12ba1ecd17f15d60ff415b82fd14be31742b58c6f0eb21b548ec8c350d9a03341ec8c110a32129c27f867f25065e9c634886910e219643dd831304d618cc238802901ce32d4281456ba2fe2bac61a97530ad621fc436935707b230422b5d17f15d630d415b83fd103e09b4137886f10464d6c06686c70bda298452e8c490eae1194257886907b2304425385038d5643aa1ecd17f15d60ff415b8a5f18ba435c0ca83d8895f13dc27c85030a1212bc25581510ad615a429585992c5121be5758c35019a1b1c52e880510de5d4c624875708ca13dc27c85030a1212bc255815103ea17842b4575394be5cc462e481f95d6297c62e8c35019a1b1c189881f22f60e34b988c48a2ff297cb828c5c972709acba94b3f830654fa52fca5f1726170c3d698273052237c8e2911d30662f648bf954315d62cfcc1a943cb0670b0c1f59634b04f31d4c19982707ea2f62c1dd49b30731c44b5a58378a4e591ac19cc75304a45f4c144a5f87da297c0ca964317b2066c57598330b861eb4c14907d11be471486e982518ea60d62e78c492f9a30d2c19ca5f032a590c5ec83f507e21eb463a8a6391922cfa52fca5f14c6170cc1985ad112623a4991940718d160ce2568c34b0631b2c476582f8b8a4acac16c3b1041a0ed2c14c77f30521df2c15c7592be160a63a08b930e7e31a435591131821609ec1383f9167d609e1fd916f15d560968e18c3491a346cc8cc88d0871b1d5c1c645b9a35a1dcc2dc85bd097212ec2ec968f0eba1cd2c11c6d530430a0c9e7581f87e24052b60c537237246748d5c0bf09c544c63bd88e711be5b04bf247bd8bd61a9c8d5927c87b71ef41ed47138e221c14385871322612166300885911ca))))) (q (q (q (ReplayFast.packedGroup 6 0x17cc33192e105120aac6438c810072582491f8c7930e7152c649586f8be217d424e961188b2583e34993148de717c42f986f2ab0f043c42d523f8902583a68dc5f10be617d469184991a8e116463f84bf006a023c07580b70f9e1f2c3eb80d305fa346cc128d13060a3454379c6f3247d346e3f380471a56120cac38d250a96331cae68ce71a36345c0ba829d0f85346e1cd8d13061a0e5c68d55878906205c023872f0e3a164cb0885551a2e53ec68882972c36339c1cb839b1a36568468954e7a9ce349cac389069b6f36dc2af8cf8ab0f031c27d95873031615e0639818ab0f1a4cc2b54e78d26031c27d890729ce561cc0c9857839260fe98a94a98e5e17c42fa871d29521162c0cc6930be21a0c2fa84e108b201d4a559753828260faac3cd032b0e13ec34985f10d0617d427084590936176c6925587838e3462a73c69309f61cbc0ca85bd0b8e170c98a8be0a8231e442eb53f38aee174a6cbc1812a453656353873f2369364e2f991649b1f3734ba98db29af71e6c2e84d478be217d424c94e694a70ffc5294d1f9b5a13a46d04d058302561a678c051024e6062669c4951afd241e483982699631c943978c8d80a201542c649079af615746ca85f329b615dc6c794e919e2323402780531962351c6698d1f02da61bc0768d931b2e120c30a8291120e24cc3da98730fde34146ccc11b02a9364e6468d9180e601d49f74cd3991a014c6a3807300ea36546c994db1b1e615c66986930e5e17cc0de85bd30f218549f78d96991b615c669814b191a347c0e481cb2a2d3236c2b8cd3007e05048c9808d029635ec6ca857719e2364c2ae816d30de3664682811b280205543f887cd1b22323407985c1016d36466bd8d950aee33c40b6855d30de615c669814b007e05048c98d991a0a046c0aa87f50fba46ac2d094db1b1e027c65895b9149a36426ccd85719a607140e195169af73654c2b8cd30e4a1cc46bd8f6b30ee0ee49f998751b3217529f9cd95304e536c6c798771a8e1c74c2b8cd31af63dac9f994fb0be650446cb861519e2013c03789331962079442d8d1eb0f3170c51958779af6365402985d330eb615c669803f2ff135ee6ca985719a600fc34986951af601440bf811f2a7e08648c99875016135ee67898731af63412c39cd9530ae334c01f87250e6204840d382152462464a6bdd85719a661cc0e58d7ab0e7615c669987330eb073c6bd587383ba347c6c9816d0236323404880f302a61fc43e687fd016e17040d154538dea514ac38c18b2add61bec2b8cd303be0794682982d196161b65738ad108ca2b1ac35c11f232560a608f9828b0d31c9439785d70ba208642c658678296545ac16c04f305961963e6950ab03317dc2fa803d3031618e150831b1169618614d9408a5cb0c7c972585f81ea542ac2ec7e52ab5616e04780b4b08f0464c23585982025852c2bc13326b536663c88d98b0ab07fc11d5853863e45dac28c04b05221efac27c14b2a11613600580b487131cc438e82dd07125422c25c16f2189612615786f10cc5611e0b98136b08b069c8c94ca981da03e4654583f807e60fac1ec03f2f4d60de31c863707b148860278053066d1b86370918d303506de0db80530d161a542059221036f1cc40db57dfafbe2672c16c03f0bee17d4053812100615f5635186a718d55d1e6758cfd0c2a33cab2dcd2919ba325ca2f8cfa9b37596c6cd5521aa4234826dcc483090236e2b63c0f51ca5596e6d786151a99548668986151a5535566e68d550c2a36920dbc1b72cb535062648e52837337346cc85fb1a8106de0db81b9232553c6102885aa4a7128c929463b8d161a0c37c86fd0c764c961589324a4a70abc9f74b918782494a529c7a71722294c6e64b9197220ac42f985f10cca128caf6952129e1360e1718d82abdb17c42f982b1093a1992a90c72f26c1436e1bf82f69723436c5c887a70c7554163a795eea75b1a5434182f49b0b0a941434b9194a64eb46c283eb172148b625193ee97231cc439293ad17220b8cc1e83b107de0d24c2086930e5e17cca8284192fbe267452c896d139248b40b2874124e60d4c2db8a2b107a60dc51f5435854222d286dd3ad0be617dca1a90db2a4136166c186f11b095486a1a9841172254849d687250d161a4c34a87310d060ec410096c72e8e106493a95ecae8f4eb41a49434ad8f61041009521039a0704876841923da5b1aa1ac68317221a54a1a82f2ab770cc420c5435972250d2abbc295053234ca633c6a72c752e469d68b912a12537c6334b91808254849d687250d161a4c39886832b7661041538349116a0ec45c881652e8d50d634a86832869539e26c8458a6b71cbc38e8558a52f367c2ef8d9aa1b70a841a482869aff17cc2fa857b08e935ae0869522972317cc2fb88b73082548439287310e3a542416e82df0712047c7b5957b305a4a42529c635275a319c94b85f121b64eb45298a5118da548434586930e621a0c5c887651ad60b74af6950497234eb42f885f31ae235fc1e082dd2a0a0f9c5c852978be2436c9d6863514a661040c2929726b60d3490f535b8d161a0c24f87a70ded4a5e1a593aca1b7294c94b87310e3a4d6ca8482dd21b54d6e9ad8d3514a64a5c2f994e7275a541452985f329ce5484abb535b94a654849ad85f329ce55da9adc24d14a64a5c2f9984129ce) (ReplayFast.packedGroup 6 0x31fc07b8d8b110a05d40bb8d172fb23492442c8851a22618c689823f009634ac14b803900861efc3f29105284e340a882d8631a26040c02785f70bea029c9a1803119ce0454a304d8b9492295644293ac9493331c2f885f5149205dc6c58d249493348c52480fd1a2a0b8c68c4a499a56221468882971a461234524804f0bea17dc021809f006204543e28cc694931cbc38e804d0092348467384911afe1552442cd2b009e010c34586930be21a0c2f985f70bea2214691848d220a345c14e93c3198e0e24a5481751a2a545437d84e101fa027c01881150f8a2954c1b8a48a787441468b8d2b110a152cc168d250eca4f0c16f82dd03ad4f0e34586832a2a1bec1ec51059a562214a7d8693307d34a602780430d2617c434185f50936064422c966309c1221602780430e5e17c42fa8499020a116444282a91332022c0c89104910b345c14e85f322ca3484241804d0be217d424c8459097e351c63f88850a96331c1c481752d8e3452442c5f10bea126422c84bf1a8e31fc39785f30e3a34942aa848f02fa1d94c168d0321ae024405c87cf110a167c2ae8d2922ea34842e9855f0432339a0b0c0d302c234b28aec2b122b94b866a384990de631fc68a80f50be217d422c84bf0a964c946638d1702ea02ec3e787e702760db4a6f8968a47f1164913c6930d06043ca634d7b8bee17d4027809f00621cbc39881ff03f204c268fc49d01ab1a4c39785f10d0617d438e80d482c3241c0b08d7b1982126408785f10bea1164397871d0aaa061c2f991650086013c68f8dc89af705842f99165031e043cb1b8d7b1981364e2f9804f00a632cc65f8cbb194e1854c3c4d7b8e4a1cbc11d820703fe16420b0c0430d261cbc39886830bee17d40b0854b29521384660804f27ea027c0ff81f92785058666081010e5e1c740b081870aa9058611d82071b91035622c855503921382069c90701a6058406a4d1f8e4a1a2c397823b01ae080c10491230b1a35ea450c6a11141058648380c702c22da4397871d0aaa17cc8b28d1f00861a4c2f886830bea126c22c84e1037e364a6cdcdaf09d2368a6c9c72f0e621a4c2de8d9302621a0c27081070bee17d4bbb80312b121c9439882092461362e24d961082c3241c6c5872f0e3a15540b0810f031e351c2f991651b3608ec0ee923f03b207f4913523f80e617c42fb923f07da09a291fc72f0e3a1554087818f0476014c39287312a3e4c94698923f04120ee291fc04719f6325c6d08cdd1b8e03ac24187dea44f33eca888cdc9b4f05aca064d9b8e5e1c742aa818f018e010c39287310e564a5406bc0d70475058624c810f031e351c0b081f704750586028818f018e010c948940302c208ea6c9c20327e5362e4838d471a9b072cc334d1b829609a206ac5f322ca34842748d231a5217c42fa849908b212fc6a38c7f2b861f3c3f3872f0e3a0354663855503a65734aa58ce681ab351c63f80eb006a126402185f10bee152c0a58d2509020354673961b051209a468893ef052e34aa06ac14b018e014468d40d3920e17cc06980d522ca348268dd7a72a2d035648385f10bea035424c8d4708b212fc6c98c8f27f607740878d1b19e6060411d4d1bab861f3c3f3946f2b9a341c0de8cd4990f0154392872f0e621cac38e9291028215546bf929481af0694c2240d5920e031c5b49857018a52a2069c0c7120e539c68d80d501a6035c5b4c1c93031035e06a80d31b5e120c22d868b018e1a542f98cd901ae362c5b48c871b36353419b830d1645321e1cd8cf503e254425b4cd8b1ade2da420d8d5c96d335bc66c8daf0e6217c42f9871d071234e41c5836f16d62da431c8b6e81af336439885f30bee1c7406b88b71b36321c6b783891a720e2c1b78b6a990f17cc5018043295622c206bcdaf008e031c34586830df63574a83829b01ae1f7c1cb8cf481af36bc14d86930be21a0c2fa80d70936063c22c84e10fbe041ca918cf481af35bc6d785f10be6369c3b28c31306e30b2069c72f0be217d438e8499021e116425f80d327f6077406b95890aa9035e0c380d30be217d424c8459097e4fec0ee948281a7351c0238c990906035c64280ef0536034c643818103ee520a643cd4718f606f463c87df82d65f22069c0ef0932351c0218c7d01a631ec0f595530fb61f9c3f9960881a731f404b829b01de120c0878047018e014491381812522045408f8c790f8a05d464391530552320c6408305047e034c139881b0fbd035e6a38c990932031c021923f18fa025c97080d700c203443ed87e70fe6582463d8051252222c408f8c8702ea31e206bcd4718fa4b8402185f301ae0bf4a1a8c830c2a0c34645982504022b0ac12cc7d25c2031c392872f0e621cac2f9871d192e0824499920d030e4a5291fcd47247e07f464b40d79a8e031c0218c7d25c2025c06b87db0fce1fccb048c7b00a24a4408a811f026a31e2970c10f03de07ac6458d9718f548fe087982481ab127406a80eb01de61bc6a386f3190903562f885f5093a116425f923f0f9e1f6cae1986f021e351c3798c8525c2034c06a809703ba31f4c12c72f0e3a08ec0de960f831e1552970c2fd060a6094641523f8be217d424e8459097e011c97081dd27f6583c6a3923f0dde326ab04d5cd023631e4a9e9872a5c317c424e85f330de043c11d80850cc948fe3f385f1093a)) (q (ReplayFast.packedGroup 6 0x56525b4c90700ce152c06b96e701a504f6341890700ce152ca54869301ae1384088849b027a3722331c663120e019c24d86830a9652a434980d709c21bcc08880d30086536caa58b6918ee32fc6598c9f0906517c14e8291195655fc6534b698cc6241c033849b0d06152ca54869301ae138408884bf16d23344ae187cf0fce1484ae686f519fd3346a888c7a96d3034c0768173006e241c033849b0d06152ca54869301ae138437984bf0be617dc0f281e918f61cac67e8cef2b8622dc3e6985119d5198e341890700ce152ca54869301ae1384088849b19c204f637a852081af241c033854b01a6351c06b8cdb0213177c66c40d781ae071c4838d4700ce034c084813d0bbe32ec6858dbd2ab6536c3f192970fae036209ec0d3120e351c084813d02e6035c0e382df00ce126c69c8cb71a12011c6d68db329b6198c94b8daf052e120c3f5410981a605cc06b81c70212241c6a380670936152c021872f0e62013c04f98632326045409881851afe022c5b4929705120abc66e87c508fe120c6d740d782120b7c4838d4700ce126c0218cd101ae5f6490c805500a6011402880d3027a4a5c6be80d30bbe11fc69e8cf91aa20a2c3ef40d781a633440b9890700ce152c16f80d72a3604ec3f48cdd19da177c69e8d731b7a0a54a6d8d9f009a11fc8b44ced920e351c6be4ce7890645a266ec23501a5334648380670a963342663cd4305be34c24ccc6950d0634cc86d8998995b449ca894ca382064b92643d5cb0f7d25a60819614916b4ee405b47eb82321f121dbc29b05260a6469f94fb1ae909c60058270865f1a2c34a85f30bee0a8c1439153072a04449824275853a0a5c6b794fb1a710586028986a81b30784adc406781a6241c0338d4729c1019e033872f269e537c483849d0d0617c42fa84590d261384379869505e9019e069890700861c9439787310be61c744b484991a8e15540a380d900a2058403380e901f203cc0458c77190a4594c3182ad076258a4abd961d0b0d019e483804312d2351c397871d093215540a080d90bea17dc0288031011a17c422c84bf01a617cc197806702f622d464994fb0736459405b8d3b1a9e4f343e7823f04e90cbe483804312d21cbc38e8555028e050406c816100a25fe49a780d319460cbcc168c86865f17d42fb890700860144018808d0be2126422c84bf0e5e1c742aa8d4701a61c9434586950e6217cc948810522ca022c66382890fd63dac2c3961d076e0ec4156832e8fd717c410c8cdd071e1fac656804d1b3a17746cf4cdd8e4a1cc41d894fb0fd62da4656c7bf0f9a02dc64b4ca380a2241c0a08d4700861c9439785f319464a448b2957b0b0e58742099868994760b40e28cac82c3241c4b4872f0e3a155406c8051269e351c063983d2a2d0366483896909321cbc38e85550282051c9a785f10bea11646a380430d2a17dc67380c701b247d4bd393ec81b3034c2f98907093253948ba8cc7194653a46a38cdd120e351c3f580d301da17c42fa849908b212fc021868b0bee023cae187cf0f961f0c3eb82891a62058402982fd0062022c067811101b20794abb839519d9339e4b4872f0e3a15540a0814701a6241c6a384990be653948ba8cc719ba321c06980f3006a17cc483849929ca45d4a7485f10bea116425f8d47008617dc02781050062022c046828919cd33de07c80f31909339e65187bf0f9a02dc66ecc930bba3252663cdb91b3a123c6d14ca382f605b467b4c879972177465d4b69809a012c6a44a499b6e367a4b4d4e101a522d60bd81791ae11fae01c80351901058614488b51a6104f607d951881af00dc01c8cc881ab10846b740d3920e058409e80d501a6035c3f581cb03921cbc9a79516910b131472947ebb086035e080818f01ae08ea395ccfd090633ca06bc18f009e010c080849b01160a242a594a90d261a0c2f981ff040e35ec270916529d2148437a8da119f6371c66e8c971ac2120c07a87de81a7035409e80d3120e1fac06b872f0e3a583a06bc885193a08ec0ee80d700a2544464f40d7910a08ec02187250e5e1cc4395871d01ae25a40e69503252925a6a5480430e5e1cc40ec80bf232604c41018cbc910b17c42fa8083247d1fae0218b69037a46b40e484992ea6321c6c940d5827a058448380d50fd62da4ba986ef1aed1fae48380d3027a0354c21849d2bda17d42f884590be6063c9138665054a08ec3f5820919791fae392873107610356483849d0be217d422c813d00861a4c34181010fd60354442818f09c235ec11d4885920e04f43f58d1e81ab12742a580d48fd704f40808161120e12740a1c6ef0a4104f60b080d3120e1cbc38e8ca3110a04f4af6814325c21552331c5f10be661220a1c90702c2034c651813d110a12749f78d17198e05d42fa85f1093a116402780430d261a0c2fb82a50556344c688896909c2027c0188115026e54d43f5413d8be217d4442849d08b2013c02186930d0617dc2a58d250cc6348c270848b01fe027c0188115023e04f40a18ce721b2537c0b88289054a0abc6888d131a2a00e411f80fd28c1198e2fa85f1110a152c692849d08b212fc2f98d470dde459489f86f318fe198c6908d171a2a0a24026848102fa5b1a442c88514921bd452ac499289129266a38a54910b22142a58d251a46176c69348859a56348c2468cc71492) (q (ReplayFast.packedGroup 6 0x9ce2a2854d0e69035602b80d501b207240e78d1881ab058413980d501ee03d46ae80eb196e618c02b8d2301d21c94398832f29e20ee2197c0d501ee03d4c208d5c84e703a4033843d0d2609ca18fc6930d06138a0b0c067087a609a09ec49508e5035606a80d980ce10f49ad40d581aa324464b80f118ee015c63f818701d2566206ac05718fe019c21e86930e5e1a0c38e84e32aca154202bc06501d2019c07980ed01aa015ca808c77027a618c64c8c830e56323c217861501b231ec0b08c7d0236077c18f846b250253b218fc72b191e019c21e86930abe324c139c49f2a590586b0b8c9681b303cc02b80d52a0204f464c80ed18ee618c641872b191e18540b0804f268603620b0c0670be217cc02081611485036602b80f301b232220b0c5fb1901036606c803f02c2015c07980d501da31dcc318c832a0204f464c872b191e185403385f10be60b7464085fb04e6085c1178adc84e731f4392868b0d2a1cc42f885f319160f940f184d715ba086406e87a114a62cf206cc0f300ae31f406a96dd05ba015c07980d501da31dcc318c831902019ca80813d193217ec3958c8f0c2a17c42f980d91916078c56e8219192d036618f961d192d015e07d805701aa0b8c6be40578bee03542f882df01da019c2f9813d00ae32fc65285fb0e5632cc06c8cb9065e014c45b8caf0cc633c41cd8ca1195609cc0f18765185a2b8423281651885198e6578cb9196608ac03387250e5e17c464f858d0abe23740f38c9d159a161410f432f81da015c06c872b1966019c06a813d197e0b7c65285fb01d2329c30a8273055a1a2c34a8cc10dea0d3c19b84130f4909ce65c8cbf0be217cc655876518c9036607680570e5632cc03380d5027a32fc2f882df194a17ec01e80e90be6127c1978273194e185452280d8865f127c03380ed00ae1cac659842f01aa04f465f82df194a17ec01e806501d201440c2808b0542329c30a832f10ae111a197c23f00c654c2139c05301b34864c20405780ae1c74033843d009e1614397855880af013c01e809f23260354c31813d05be015c074873101b2038c17e88c50cc61cac379811500ce1a4c39785f319ca33a46758cf32e8e08fc217827309ae16f419788148e5717cc2fa95e48de70354ad882e31b01198e06a813d1b050cbe033803b0be217cc11f85fb0f62067c627413d89421bca06cd465013e03a406c80e2821310bc23340d9813e013c01e91930e5e1cc40a6813101b20454030c06102a5036606a82fd039e618c16f80630fee206c6a295bf1a69035e40c815281ab33dc654804f007a027c8c980d380ce10f4397871d02821562033c90701a6035c0338cf71a8e0cba033c0d3120e019c2a580d50d0652a434984e1021205cc06b84bf0be217dc09e872b0512036466c8663116a1f3c3f3813b2b9a0db45b48269071234c4a6a839b19f9198e14d829d052e26646ab40d98d06241c033854b29521a4c27080d7190a0a6c06c413d81aa042448380670a9652a425f80d3027a336464b94db191d04f6069890700ce152c06a86630fe21a0ca54869309c2042425f85f3027a31e408b95cd03ca1fa4a7687d10aba570c8ba8c8e98f3241c033849b18f236846bf8cfa98f3536c679954b1a0d1cae069890700ce152c06a86630d0652a434984e1021205cc01b84bf009a116c3df848301b2336445a87cf0fce57345b483891a1a371caa5872a96d3372467f954b1a1d22d6069890700ce152ca5484bf0d061a4c270937701b10e262f885f3116903662f885f3193622d464c40d581a6042406b890700ce126c6a383891afe33c494b8c79009a556c3f480d90bbe03546ae40d9920e019c08480d31a8e0e246788c792ab61fa433187d9093635fc94b804d030a01440b98037008636a423f80d922d232ec14496628713241c6a380d3021205cc01b80d700ce2da43f483891b52357c67c80491b7a536c94b847f22d20a6c14c8dbf2bda35ca1c4c9071a8e2da43f480d301ae019c2ef8d5d19ea36b402494db252e035606a80d3021205cc01b89072bda36bc1c48ce696d304240698b690bbe573467a4b698212573467c4663920e019c08480d30fca556c2a594a9097e198cae68b691a8e31e46788cf50bbe33e263cc0d31a12177c6854b6980ce31f463d954b192d22d6377865e8cc71f343f288b48713035c03389070d161a542f985f70512350c6949685050d0cbe06b80d301f603e46ae4109920e17cc8b2890700ce152c0698cdb19aa042406980d7120e019c2a58ccd065e337c9928421199d0cbe48380670a96351c63c803501a6013406b8ccd01f252a425f849b00860a6c2418663199e064419783891996041464e95c3060a1f3c3e587c30fae08b4bed466381ae241c033854b199a108406943898906035c48380670a96333414d8d4718f2034c02680f9295212fc1158043071232740278e5303a605b49a18cc48713241c033854b0936064402191531996185463c80d7199a52a425f868b0d2a17cc06395c3060a0cc43e78963102e022c13982a9047e332209ec067120e17cc1c49165027a341a1c4ccb329b632f209ec5f322ca585c6d040d7920e019c24d86830a9652a434980d709c21bcc069822b008617cc09e804f22ca618cbec83891a622da4b0b93431b8e3684241965a827b04f43318b6899b303ccaad8cd1a74e) (ReplayFast.packedGroup 6 0x23ac45388311112212c1aa86350cca1da49ef85fd0ede1c34387875104a2121c1ba81770d721bbc481842508560fbc90280df0b9e17344f9949b1431037e00b807900ee00cc00a80df047639649508047060e2072481c033120600f42f08e10920703cc9f28001000602d49d396388d7349f4475884b007a00cc70a9317241e0fbc212945f27ca3c5402689030b0641321aac3c1003649f4472888925be237c88e88310e82005c03c8077007e00f401980150082010c35c80df047649541aa8fd31c2641147688e830ede0944023848727c90d561e0803f007a00cc021864d0c960d547658e0d1cfe05cc0798047011e48da1aac64b0c9a0f0401f80410bf61d0c7628e6d1ba60d540b995468d73005c49589612a86460c35c401b8082010c4a4860d12920f04368801700f2006400d807b00fa24bc495828714865bbc23a85a5143a165c7f49052925f005c4af807900ee08ec49783f704623de421288492206550c20489b09293005c4a48c7912bd252603c807d1292169463d494987821b44b7786db002e01e403b803d002a010c06f823b1292323c49782311ef63e1c6f88e590dde03349178f7e929301ec03e8c790cc924ae3ac86d1003601f431596ef08e120661ff8ca48aaf206436d878300ee01f42ab84bf0a461e8c41cc5c70a1642ea2abc557007e010c2a98593103224ac4f387450e9a276ca5289ce8aaf010c03b88190db600f403e8556903320e41ec87391032439c46f90dd10ce281a41cc03f0082256c3a4926312b6010c99c86b110321aac00b8839129226c436583f90e7e58f43a689c290732064355801710720fb40219339002e49d451d82b33062257a4adc98512b62064355877b11be325c64d49858e7e1d04650495b92b6005c63c895f24fa237c86e8c9d002e1d344b3495b87ea1ac400b83f91bd6252240cc731148e206463c89db002e253c93e88df21ba5ff240cc98518f2283c353881907f2005c4ad4a0f802e488a4c2c6b1130a19ac3538ca1002e31e44af878b11e2440c649926e930b283c4be923d10322612507c741141e4c1c64f4a0f8e9a283a523c7310082278c4ca9111148e1a9c6548ca70e9a0f62654c01707f22592653c741002e2594365963c92b7254c91e895a994b0adcc184a0f941e279a650cc791319323e3568c8e993f005c9d88c9d8f0e1b244a94c9ba1ba005c41c93808e630fb43984c978d6237aa649c3ff24e5323e02080432f61322e1f596789913477c642d17d2ec931fe88e90dd0802480251dc03f008259e41c28339077649a2500d21b0f1527f615f91fc8fbf01243ef49df8e7e439a40cc03d008612d4a95460d8d5a183200bc07b00fa27f42fc801723da19a200bc819140227f451d80170e9a3e544ef863918fe47c2640c049258528064fe8a3b190218e431a801721d2237c86e88671401320e433917d21d132064fe85f91032005c3c1807700f601f48f686690a461eac01e80431c5a428c26190be98ff1cec01f804311e622243b385930aa531ee01f80430aa5296687e911910cd28fe1e08f869477005c3c1881913fa47b44f385f900ee0104021807b00fa0f6433485230f46142c90590be93fb010402189fd1476292a4fec041008627f451dc745266d285628594ac93fb206400b89db21d2237c86e886713f928067ca8a00941f01048888a4b0d4e01dc01e804300fa283c91e8a3b096a27b6a968368903347b403e8077007a010c2abc52106d1005e01f804100f601f400b8a6d23da299c63d855713da444452886690e7620644958749133a1e8c7748fdf06de4a3493e4819802e29b43a78f9514b1155e00b803f008620644ce87490aae493c51f45579032005c8f68a6714da1ce463d84a90b8a60bc47288df1112471488f899d0e9200fc02187670ed2164c1dd85570e665f7a40cc01723da299c536873918f601ec03e8a15147e12a42e2982f11ca237c44491c510321d1452886690b523e5438695ef14b131ee03c80770082010c03d807d0c6a191cb13921e9033005c5368739007e010c2d485250e1a206250ac01723da00fc0218533142a1d142ac4a1594da1ce45338c7b2eca239c44b86a514a2521c50a4c7b8a6612fc5338a6d00ee00fc01e804300f601f42ac874514a219a450a851d0c8e140484d84c91c4524ae03c803f008601f4495925098f30104021874512731ab4308401780f200fc021807d002e24ae2988c789247165c3a8876a802f494463f801700f200fc021807d0e8a31ec49c892b124624bc2e186a72646239c44b97b323da24d263fc03f0086154c03c807d2e6e169263ec5310ab131eeb6c8c798b4a154a63bc5c71b55313e351877e985b1aac9694b6983d63c0200bc0172ced10363998558802f077401f80430aa649dc206807900fa16940ee8017002a17240dd96ba881b1b6403c8077007e005c00a804300fa0b24206855316d24dd4a9b85a50a6203842ac83330e421d248cf83b296d300fc0218b3d8e321c9c2ac4acd9e7a4ebc77c4a538d6e0bd24ccc6630fe9241e3ad93e691bb1ce4a5a48c5811e03aca2197da916b4b8c3b7485788e6164240cd30b0aad20563b1874906b61d1a3d2c40106a65dc2398c74906b65c92395c05300a21ccc39383b88e3b014c027869b0d1e0cda379c4912f3d198e01a804729e90f96a3594152a750cbe1fd83f31621)))) (q (q (ReplayFast.packedGroup 6 0x25944c28991133a1d044ca86c90f4b25f44f4874d0f4a4ae44d14997932a26444c28965009e01444a985d9132e26c6794887f1d39265e4cb899d92fa25e24cbc50700aa1d0499a89e52ede27848f893bb11e126564c8899712c926464c2804f00a2171c27f8f291d3a21fc48a874121ce237c86e8867127521fe038806f00aa21fa4c2c5f112ca26142e38995124e26444a94995930a171c4ca896500e201bc02a804f00a2267427f8f291d3a21fe11d887e933b269c2009101032a578434d807107da522c0a5920d03a926164b2898512fa274a4c2c965130a265e4be891e930b2594038806f130a17c440a499592ca26544ce89d3132e247c4c0c07100de26024cec5f112ca015402885c7133a249c40a85d913ea42b479887550abe2c2a4cec5c712ca254c4cbc5d90a724b6a4cac965096a06d4af04991902a17624c6c55f214926162ec898192a625844adc23b12b525f625a919492e305ec0bc876a92db14e402a805126121c642c649658bae25924b3c07100de08ea4b2c07100de08ec4b2892713f608c42e18fc092cb254c4ad895f12c3013c02885df1d3e0794795495f8b8624b24adc055009e3eec73384e91f61254e02a804f1f5d253e24e84570cc925261d1873487171d241c54943a9f208ea2bfc5c71535060e0c1857f285d24f6b3b875d04320ee249ac01522ce472a497c4e314aa1382481c35b1205197632e926c9257498407280e10a42146c05486d32bed244600a959292071d8c9c34077890601da47fc035190d119e0ef8154801b1f7442980d1001a119a455c42f08fa111a3b7c03501d61ed2398d74b0ba91b7e3ba835d29811ae63b185870b1a05942eb466788ca4f8a30cc0830102199a306c7510d7e119431f85fb8c3222ac27745af875e4dfc1d94557a86250ec1b482f50c0e583228ec49f28a512be079959487cb12142469098860300dc01a8dda85ff1afc44b886d0a024c3a129c4132e4d030624c855280fb01f47d1841b1f0d01f6210903e80f7121c22140798d6e0b1406082f480ef00e49d4404183ee576a01fc17102a900f64209209112623ac2d780338cde1dfa00dce591ec20c147b340178396071410f40158e62005401e89cf0036278c00b894f0d4600cc8ac88e7112e141cb6f403d802e01dc03d801b069e00f4020803e80872e848ac403f8d6e12bc17a40198e825daa00ac017002a254c00d8a070d821aac0199159067e239c44b850b0dc5005600b801b002a259428086bf0d56129c03b807d097e147412980330032010403d803f26d6239c436889709de1b7c22d863505fe5b8414389610c2a3f3201fc043006601047ec803f1db20dbc03c904085ff005c02080430c6a17ecb57401589fe006c17f86ab00661d04366807700fa12fc28e8253002a005c071807b0aae32d41f292b311ce237cb5b975b069e26ec73c840906023a322abc2ff00361aac019874100ee01f425f851d019a24d42ab830706161834ba688df21cd183600d801700ee01ec1a78d5a8aaf006c3558253006658ec8c189ba80f301e403d83ce85ff1a94019874105fe1dea1f2c03d00863a4c2648dd685ff140435286cd094e01dc03e801b097e14741298015002e038c019801900f6239c46f886d112e1b8c36f863507ca13cc65a845b2e9a5b8417f82871ce50f9628086a5007e01041838303060a5d346a58d8919ae34dc1ca836f1ad90d563a0976484a7155c00d8a67002e00cc03b807b069e155c00b896d22b2237c88e954319162722128c6a32e79037e0f481f11de500ce00d8995002e250c19f807700f60d3c03e897d0a42141c3d690268037006c4cb801b07ca037c1aa86f10672006c00b8943192e25c41f8873904a223fc2ab899d0066550447388e511be23ac4538889223a212c65097a30846109c9ef85fd0e1e0d5c1e383c504a65bec3b388111222121c11787c086ab006c00b8943192e25c41f8873904a223fc019835506760cf4306954111ce239446f88a711124474bd1870f06ae1da43b383c719424f7c2fe8253090e4f2a306c01b07c90d5600d835507cb1a9c6504355992e006c00b894312e20fc439c825111fe00fc01e80330082010caa091a311ce239446f88eb114e222488e884b2f46108c213870f06ae0f1c1e2876706aa3b1c7618ddf090e094c07993ca86ab094400d83e527be328206fc01b01be2634be2801b132e037c4c6873f04a2155c4ce86d1002e250c03c807723d22604b77891104760fdc11891411f41094600d8997003618d406f898d0aae267400b89430c722644b3f96e1125609ac22d891107ee49f4473882110da58b44be401b8aae005c03c807700f601f400d896d04a218d406f921f24fa237c358911d2a8637ac4e442518aae29b41288c7914a109462ab83c10e82005c4b6927d11ca237c3588889223a1da4aa18751139228ac12882cf067224f41fb926884a300f4020927a81bf0104021860c8037010402180df0c1a01ec03c83cf0036037c1288019002e0a1c4b38a4b0d4e0d544e183f12c750d563ae84092499094600b89670da201f42f98c8f0eb218ac525927d11be4474aa189c30d62455420494c306c6455c2c183b281bf005c03d8079079e006c4b3803d008231e4525927d11be1ac488e954313860b0c46586f105e9006e3a086db00f601f41e0801b0bf21a9c93e88e711ca) (ReplayFast.packedGroup 6 0x57c4a2a8415040616ba6afc8c521f1357622780309ab7141c35f84ad0b8613bc8f99764917f22fcbd54d578a4e4b5cbe645b18336471488e85b121c1353e3a485f30ec252526a5c18d021e24426a4c5f10d6a1a721bdc74906f5351e2e095c29a8b0fc490497a2802b013c00a4d438e421ccc2a8446989d256cc3f084688c0f00dca0b431d82161264a1141438942050a170c243063a014c24e860705c231ecab14d3f824e595269ec55f022e220a498c3530e8224c269dcce50bc92da60f08b689a73040c0454d3780a2014c1d74d3580a60a940454b238d821afc35d8b229a674e24698c50b0a0e2e62694cf471ea21b747ac4d258d121a049104d23807600e401a8e009a430c1c6744d1f9ef23d7c1b78eba9a333bbc0f28e4e864b0c94930869c8eef19bc38387770b5134563a6873c9a2712e425d80309a230654aba4d0f99265f42686c89b0e9534262e694409a0f06acac848e18bce23843bf4cfb8b8a33ea681c6d70592101414293a32cbe029c19b4cff810e4d021c5c2ab05620e2a67dc6ab29324a2a642cc85232133de32b860899eb0fb49b74cf199e233cc63c81a7017a0762679d7810aa933c665a96d7011501662e8907c800f0b04aef40058ec61d848ba4003855a0aa41784001800e0014001800100b25062677c4590e8a1552676c03501ea45a2675c0492c4212049604ce983de2312672c0fb0ed61d9c4b8932699c3046c0f581a291ef4c3447b40d791ee1e243c58893272d002e146944f0fb6033c004800b01ad337e2bb8cdd84063daa66dc2092419336624995f899af15cc2e848f791ee23a42e1938e99ab1c541eb4ccf87e244c2666c7093035332e14f96a6999344ecb4b44e7a24e560a1f3c3e72c860b0c1ae93730d6a099cb38430f8e260adc35186c1067e1dfc47388df11d6208444b88a5223a212c188830f2dbe59b4b4b89e7084e108c07884e705225a72662c0c52cf64c5265cc7411971218ebd788630cc1133e35584ce99833f7c7ed86151f9d1e1e1fa878711e2440c3db877d0e12445a65ed18f0f0132ee47191992235133e01a803b095217142674cb9807200dcbaa46018d4e49f4920803900761cfc300406183d6046c3eb87ef00c2549200ac015243906de00a81b6996f0054bfc4cb5802a58c227bc01509ed32ce00a91248b7300542dc436b802a0daa454c015115132be00a940699570054bb34ca9802a5a3a653c0152c95329600a966a8b7700542dd4ca1802a57ea64fc0152431114600a8450993b005486a43ad802a0eb264dc015226529be00a8a6e8c4700543114c97802a4c7229dc0150a75324e00a91e6991f00548cd4c8b802a48aa458c0151161321e00a912c98f700548ce4c79802a46e2634c0152325304600a9152975f00548a24031802a00c2045c015011522360b789948e5f1cbc446806697431dc4b9641b1802a06c2585d7fb303529b636c86d5050d299e464981c94c7492c0f881e91e0929660b7815280b300dc02c49e38d62278a404c0391011250e0c6894280330d4c00c480b8072202a52ac73b294d01de026807694a31d049334a4b820253c221ac68f086919fe2fb867e91a7172c46944df82d6137a13fc6d904fd042623e8108948f0a2cadf49078b92241a521c0ed2c0912ce2fa84b294771af45d74a2b81d65f6a50ec3672d9528663a496e2941f1d24995413f8e9204fa503c749292d0e1e3a48386905707e441549f38b9231a2220c7490881279e1fe96ac93c71b4cbdb480986a620224efc0272da1276e3479762939f1ab4b6149c98e92490a4e1c7412c6526ee1f68f1293635a8c7b840af8d2602ba4cec4a12539265601d955e9323014ca8e498d8d4a5a6a157c01509460abc91549859f9242540f48eac92db3e4c20e903892cb1edc8818353222a3e5a4b0c4130db24dea49fc6b50e8a115c888824d04be0ddcbe5893d802a115cb6049318eaa58ba13fc365082a0b1c13f893d066d04ae1dc83b102565952453cf331d5207947e2487f9e6607ac75447a58ebe5aca2fec5fd127e285c4c2899d13e117f63d28965004601d44b0887f0bfa247c22c88a712a617644b6859314b224ea453c5c7123d17f63d2887f126225844b285fd126e298c49988a712b7176498c48a780aa014c03980750cd2587a2fec7a510fe24c4353873f12ca12d44b0805500a61abc26e843d1276219c47a88a70bfa18d431c862f126521fe4b2933512c2263428389910f4a2594011807513ba11644f2887f12b626542ec495b80aa013c0288f2509d2391a43fc99112c2263428389e500ea1e94011845913ba2594038806f10fe177c4ca895a90ff01c4037804f10fe08ec1188e64932b0154029896d13d2164c39d8c110c6a18e431789e0931b26c403a87a50046267422c8995132225844b2805503ca07c48e188f70f7217a42c9896d0bb226344eb49b180a21e9c796499da66a25924cbc1e903e23bea4cac04f12c23a7c2ec8965267a23dc3dc80550a7201443b1858d0b26603a4c8c961130b13fc2e3804f00a226c24b0c7a512ca249c4ff896111e21edc4ef897c8f4b25944c287a5124e25fc3a0896111e21edc873897da66a274a4b0c055270647c45018fb712a91e964c289650d9226444ca8997133a1d044b085df0f4a01c4037895b8bb2256a4b0c997132a01c4037897d0bb2258411d8fba92fb)) (q (ReplayFast.packedGroup 6 0x1d2409c969308b201d40418cf1047504e612e814b07da07643a4920d05a207ec678899100ea50ec22c400180ee063c1f6874902961cbc0008ef909be3b2409c81d91c1607dc11d81011cda1f4c78141f780023be426f81391c16052c1f681d91d9201dc0fc81f71e0504e60a5800101763be426f8ec90a4601dc0c783a507da1d241b681bf020e34a411d83850232097409c8cf10fc6013c3eb8e0689bf148c77c8077031e02ec1d283ed02961d2436d810d069e483427b82bf0a6e07640fc81fd03f60e1412e8cf100ea008c4c8943b08b2137a1c2c3ed029633141c2453787da052c06282df0709148e1f68f3480ef02ec1d283ed02961b6c0ed80c501860d7caa2807686bf02f406283ed02964d3c2a985350a6e148c22c807506bd01de1f6814b03b6030c06280bb074a1b6c3d68f7107da02ec000814b06da098c09d8f251ce63dd48138fd120423b24818817301f601da7b8c38505be0fb4000900e870b1d24be883850e6606442ac8cf32c02022a7afcf5f217e120c8544f5f891a11fc8594f599e86052c2a98499021e1b6c2904f43821e1b6ca254e7981d603dc73c4f039e061f3c3f395cd1e193cfe246829d0fbd3cf673d93fb1c153cd61ad813a9e4b0a9c15683849e0739ec81395c52059381e0c784f7047607748138e7b2b7240826f7cdef01e603ec7034def9bde03dc7b64dd59baa395c0758dee9baf375c7928f029e53142c2838aac9e273c4c7304f2581ee03c46e84f039bf203ac7304dd781e603ec0768dd69ae7400c20e90109adb35cc6b64e4d9e8239ac0f58f049bcb011c01b8de51e063bfc77a95c502ea3932789c9971f313beeae2848d009205bc14e92349de73a840f28f2c9d6705e40b68eb29ddf03b47504eeda7b64f5473c4edd9b26191cbc24df39be6408c8144df38bc21774812413b82963bec9b74077827601dc3f44dd581e603b46ea46e79d923c347058d7d011e39ea248c41d1e8502ee0a586db07da02ec2488df306b64dca372c6e70cd61b92370c6a30e721b82749d00b1eea107480a4e839eea393e8168e158bbe409a248c14b0e924dbc1c287330921150e6ff8ec11afa3c12000c0011cda1b6c70a8e4f1be6150c99c4e4f80021b6c1f680ba9c2b0d6c000814b0e921b6c2ac843f1dd938061ad8eec9b9f170c4704db78d0a1a5c2704d3f9da63c5470a8ec31d09181e0b78eb489bf42848588ead217a38ac2178db689b33d447de81df1e59124621f855886ff41442108fbc86630b2c94d833084b303bc73040bb82964d3c2a98733087e5f42000c33902960db426c80bb1df234a400082590dba3b7c08c81390fd21f44749425986da38b47278ee88003096436e8ef909b200040e6907084b33be400081cd20fd095602a8491011502ee7368001031a13640a58749037e1cbc77c80bb0dba0a6c76f8e251b6a03d412c8f2d0fbe35f423d84830c92023c85482551d4201547ee81010552022a05dc7490e5e0db47168ee901ea42fc8658dcf098a02ec3e787e709be3ce412cc9031a09000626c8ef906720004694914301f239b40a5836d04b21b7414d8edf308e1fa4407860706fe3f7469f8f2d1d061f7a69fc41f072e422a303c4d91df23bbc12ccd3f2285000626c8ef9228603e4736814b06da380430386dd05363b7c712817302761fa4407934506fe3f7412c80011db9181e8a1836d1de60dfc3034e0189b23be40e38ef29a7f42fc2ef90ca8fa7552c69f8e011205181e07c8e2d1dd205cc1a080010c0e1f4c7ef4efb85525f4277cc6db0f593bce83f8eef8dba41c2291c0530a453bb61f697d09dbb19243034ed982f6123c91a4e3f808e38fa768c0ef01ea374226cc3ed09b1055e08b81569d973b842ee8ee49d8b3ce40f28eae9d87023c6be4d0f83ca3cd2291cca10062090cbe8435f86be02f463c44d99cda052c36d8ec3031a043c26c81d91d8a127c608852310b607ec0fe81a7034a58dc2988ecb00e60aa46874ecb89ee2092763cee91c8e3ce2762c14b021e5d842a944d9821e3b140a5934f0aa614d424c84d9074a1162761c14b0db6076c0858ec31d8b127c06285229d87052c0ed934f0aa61ccc29a849909b24dcc22c4ce7809a339a749c6dd06723894c2f8d289d07192412c4e7f821e1482739c0550296076c0ea873302961d24050855908623282727c0f51c9d39b61ad8cf49c9f542c08c87cf0fce04e2726cdab0f9d391eace85a49c7b230c9d995cc9c4712542bd8e11830a1692706c03b25d538066e587710f4d37ae714909f1eaa0244217945a8fc31e443d343ab87560e8c139410989d256e43f081089ba7374c6f5829b051a3fb26f5cdd31fc20a448044dd3851e0a7414c8fe49b733fbc146900a9b6f1214047945a9b5b50e44554dab853a5ae26d0c4930c553676803904f0dba416a6c9c3d91b17142c2838be8916b1ce41e088b52a8136267768f3d03ca39326c1cd8303de078c0f68e349b072b340f081df1c79002e182800a929315c44a44b699b022da40ef8e469b033cfc5b48e669aff08149db4d7dafea02d2674c30d19d135ee0ba87c4898735ec2618e290982387a261c4c3098a427a6bdd09d1c4a132485d47998f3208243cd4d779cf613a48104d759bb213a47104d739c6213a476e4d21a04e3894750908b1a423d426b8c29505323f426b6ced31c623adcc258eb49ac3) (q (ReplayFast.packedGroup 6 0x5e74716887f0f2538b671690a29dd3436470290a29d6300ac84d81d503161694ad2854b0db633fc0008ef91d62105c9fe8ee89d633f3c77c979d1b133ac46c490bea0833bac2e19040a137500c97a901f066a000477c8fcf2b12080c104840ea0073ca48384ee9a0e2532c19f900e9c673a847a881eb1e5921fe43f8f549c5b4c7c7264e059dfe34a40ef84d91c661b7479c4deb8f323d0478281ed1f4535866f590ae9a3b174c7bf959100ee1a1c79492bf156b193c85f47938c9e432a015c79300551e760b384c3095d059e7058e2d0dba3892015c33500563dfc0b3802b1ed63be436d8cff0316569469485a525ea152c0e581cf1dfe429c2618f2915722ad431f90be80573be40b3818b0b4a4bd480f802b305208749ec840f919216ba015c1670db633fc2a5818b2b4a073c70281cb1df2052c0ee854d203e4f6402d802b002e105c207909929a63472015d01f27b200acb7f868124b11e663cc8f4d03ce3bc23ccc1e325e11e4e77c86db1192400a305c79d1d91059e36d8ef902ce3ebc30586d92005182ea01833509362cf43cc958882cf1b6c67f81670e321c9c6799403167a1d643c9877128b2182c0e94cff893e33fc2d2479d9dd21b7476f41e183c23a420b3cd61066a3be43ce9589000203647e790e12b22426c74190fd21aa06140b383a72b4a1d1421a90daa1fb3ca41bf50e19ac2174a86dceff1bde4a623cec79b0f3a1a3cac84d619ac21b6c28c80011f9e105477c807d1d05358680f8ef900021e64a0186d529ee358286cd0bb205a1b7486550d59c9a429c72881e51de142cec05903086230cfc18850ada1765114a6550a783c2077c72450a38b8e170c558509ba7ea074c0808f7e9ebf3cb476f8f5f0fbd42661bf9026a0b73cb476f8d7d1c49413e76084211da538ce7198f468dcf413c3735053867e171c4a8504f83ee108469f4effa2863dd271dc1e703d238ea755ceff03e23992687cd0f1d5541160b7800a816312dc05850418c7e2fea758c72f1d6140fe341869309b93da620d8f68a07b31ec6ae8fc2a07732848ad462785aa0b9c31350358f2201da814c1db03b240960c795849c7f012471f4e05807600d47025005a00a26c420f903c94db090c5365023a8960da2172c2e524e102ee97a80ba86f70dec02f4167830a059a80fc08928ad406635a94cc9f9f06447e74eb19d623e2a80bc5330a7e4c64bc5501185aa0b9c34e41678ee2059c3ae8128a013281ca7c50078d0e4d52759c6812e910fa663c83e889bf191c31f8c0288ef3acc26f42eb892a11da16bc2d705d5116624d8458a0074e949fe85a49fdf0afc9904fed8ee259fcb7091570c4d138635b84e09fd302ac07343e98e8a0fa40184fe5aad655a40dd4fe18e8a519a7edc5c316b10bb663d931485b30bb416c4fd98d0e5ac27e9c33f29953f3ea7b85a49f9b0614a7b81650b493f0e0188c79087530ae323863f0a0e30aa775c5c30b8e2ffa1d8c0c3022500ae0c295a50b4a022424d8eeb1f8600aca3883b09f87567c3a28268876309143ae83b09ae752bc6b98421083e40ea7d9c30311893ebe0e982e303a93d3e35194ad22b11fae0b987ea9d633ac481a4e71809a012c0238e709e07064415483ce9d73009c7a74df9894647926f0c037007600d46f0405fab3e017c7814def8462193a320cdef1bf10f9632083e5214e11f484d4eb1883a4182746c1e703ca3a3271fc04d1c7d137e26f8eb102de3ae27d0c2990fbd3dfe2e992892b213dee28397829c37128c33492f3010a19226f2c5cf0b9206ea1a3c10302760d1c07143019bca0c02702ce1b1c093dc62648e1c9ebb0844053832701cd37be07c8dee9bf337bc07e80f51bf1377620683b498cb00dc01c80351bb92b760149674959b1a8c45a464f9eba2b8431f8adc8c93125494e43e588fe0f92320c6490c9e1904632407780ee2b327aec6472cf93d6616f9336881b1c842064f4f805606ea788c16d02f23c422d7c75d0b5d3c7654883c115b13bb67a781df1e553baebce838e9c8338d41d749979c82265c78e4ebf80923afa725cac3158e2a34a828ac09b0703e47764acd959a360c72581f11dd5096612c8eec9d6705cc759460b887a019c17482ef05b6182cab1869c9e7f0a4c14c8f5c84b303f412c4e1dac163cfc6a04e1b9c3a1b7470d4f3f8f9e518a79acf35203211f480f4f358912120c80b4f2588fe3eca783d5ff00613c0e2fb87349df712249e587d49d7f01340258f069c6b014c150808a9bb7143c3ef43019c6a3af41808e2f1d62376c75c8efb1d7d38d607880fb1c5d379627d8dd71bca57343f487d11c6a3cfc7c08df12b8a396271acfc31cd257146fe4de589f6375c6f28e349c7339f40f38e389ddf04040c098549dbb39ec7a381eb1e1939ce7ba8e7b03ca3c32719cf7503be3c32703c50b0a0e274a531ca631d223e8c0f28f209b131cbc83f4d399dce544479b4d1d8db6532c69991792f0933c607b80eb1d41331601b94fe93233b4c20e8ed68fa73474521472f8db63b722a1c30d118914de07d8eee8a471214a2d44df82ea05cc0b58ef4870b3894c2d8ea086bf0d6cbe841f79cd637fc04785428277013c69c413980a6022a05dd1572dc101de6c18d8903d2079c719400180ee3d6403b80bb074a0fb40a586db00024d3c2a9835f0e6614d409d97d126de063412e83ed0296) (ReplayFast.packedGroup 6 0x300c32084c30ae62234b888e1519fe34bc3198d3502265a5410e8fd31ae534be36b8fd3213133fe36d8cff0d6a197a50ec5771cf11b761e0979a8d2f017c59e822480bf1b6c28c86db1eb60594112820b0a6215342a5831f0db62ad43d681cb0422127c69782210aea15cc7d69421074218cc7ac90190cbe017a1eec6850d2e138a112c2251df216842d1820b03ba1b7411c8a1d07ba07fc69c43dd82ca0f72690cfd31a410f7610585a30b423be411286dd0472287436d95fd07b936763058cd11c8e3cb250ec6db2bfa07742bb8209040e3e8488a8ecd05ce022c7e9975f19a11b761128ef90b42168c0ee86db1ce628740ff82e70dba445250ec5a30b423be411285311ce6082c79e8369089e15246db943101b202c450e8229196528767399431041602c42d185a11df208942988e4d097e367479e83690a92287279ec4bf03ba1b6c2b98577040e3cf417386dd8dba3ea26cec6db010203a49c28d2902ce182c04880b70f9e1f9ca1390db02ea080c6ce4e739e86089250ec53104021d8c50e881f2a9239cc373808a9f433aa471490ad05fa2312112c20b03a5084610f85770449082e0e28fa1041607e477c821103ba447a7d4cd891d8d3e860e381c503823be47d08fa9041a3d9a7d4cef905f13e8677c81c503fa552c17c44e79c523b947548f3309ce230a79ed0271aee3cf27b9c2151d2701f47494f6780fa3dcc86590149eb70414a254f598d6e4992670c09719c13cfe88c8f3e911b3e1c7ba8f051f6a3ea414c888c9e7f39ac9fd8dfe9da338547ba4cd18c1634a40b390db284e131407b8cd09cf342f4a15902e8a0b3ab49fd8e2a85cf0b9c76f43dd9cf23b9c715905d1e6e40bc85e850507ba3e82766c053065a414c88a4ec598de39e679b8e2b1eae432475695b5217939ce02a803118f210c42ac4e4d8e8a51da70dd4210a3248a41344c0d9e7e3d6c14a8f6689bf137c6064dd58a964d9c0e9426584ca3f826c4c6b706d250c421f82f4815f044c0574d5582e63b32689cd132b2109260298249207934767e48f5703be3cda687c1cf251d30366068c0699ff128ca66865e9807436477f85df213126de8518f29217522de087944a8fbf128c8d74795820e5622392c0f101fa39ea373c25b1a39189e6878fc68c3b417c94f90308c1f03d407b9026881f1f7c6bd8f1487bb03d473c42f985f21b9a1bec6a32bd2606a17cced11ba90b560b9816d1d69091626190511dbe42a484e817528d100ae01580bb9df21e7a057d4dd011500ae01580af038602ec82280ae817700ac05781c3005602ec19a9614817702bc36d8cff0056062caa58ef9017617342d295a525ea06f412285f10c4d091601580af017617340de818b0b4a4bd4ad2854d0a961b6c67f954b1df209143078626848b02bc0c580bb0b4a151401585b324fe29843b8875d0a8a153439a8245075902ee057854b0db633fc77c82d50bee17cc2f8868b0e4a536c65b879b1b1e22dc05d984f1b1d0b563ae80af0a8a153401587710e6a071405785450a9a152c015818b1df21dc480f95a50ba608543cd86810d224afc17c805f86fa017a0dcc61d1f2502ee26181b91aaa300a057cef9081e429c06c86db1df200ac05d87950946103c3b889b7235e0b54b15920f0daa1d646a487450b6602bc7ac83dd04ad26de05d802b081e1b6c0e380a101b21dc45308e1b28b21d1435a875900ba26dc1f44795842a483ca2c46519c9a3ce2173d5111e5902ee05d80c5081d02ee06c8d890056103caa586db19fe071c0df86510f2e02ec2d981af05ce3be4739900285cf028416a82e68c4f4494313864f0e5e3bca313cec51e5242fa05dc40f005606fc77c86db19fe3624aa587710f2a02ecb70967f0c4e44b23cac6db19fe19443b8802b081e028453087951ebe36240df8ef9038e41fc6f7883920823f127afc0d90e8a01747af4651881e00ac0df81c70db633fc6c4954b1df2483c1758f930a6e19426c4c40f018a3be4015821514c2407c36d94d103fa103c05081c7034a00047af91711b113d7e7f0825f07d1103e36d942d081e3d7c8704fcb9d8a3f2a7afc40f1df21b6c19a89db2dfd32de25192f2881f00047e7909b081e1e5c8938a61066a1b6c67f802b2a963be43b885d3257616cc65b90291bae0b94373465194c63ca485490bf1ebe1944c36440f9df2483c000901f0056552c207512da1b239cc85151278002407c015954b1df20854907840f9f9e103a892cfcb0e5e3ef288fc07d222944666ff8fc5098a3ef2739ceff1d8a39cc36e8ef2a22f03b40798dd8a22b3c34882d5111d910b9e1738fa6a1c343842704ef39de63ef282dcea11c4a023c82d50e1896a174a86dc16b02ea3c52716ce2d2061432e20e900aa14f23246a95045b0e22cf62a58368805700ac86b8b3d0ba53b4607c8ed0967b105401586db29a23be48228b3d0936500c6c14b3dacde2cf43cd42f78d6e0bda822c54b2cde5bfa7bfcf391d633c34726c6dd1e5938b67f386152041360e06281d29a3b1adc16082f4956b1a04bc442599b06096252ed0271ff241447968a5d1d41002e077800a94bb03bc822487f8ffa068a3c9c64f1bde3932015c02b213607547588f6b0316169497a95a5066a152c36d8cff1df234743c995911efe1a1c95f887f09b22ad243fcf290e5e29723c9d01f066a3be436d8ee929fa)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x2b40e582e70a22364c21f8d6d2a223c52056c6db0f5a5cac2d1805f0002467c1718dd7068e152c05684c31fb61b7477543478db634fc82d843f1b250bb60ee86db0f5a07fc08681cd039638d490a80af1d8e139c17386311856141c2e18c2683ff0b8c59e8fae8277017c09d861d0db61eb428294248277141409d805f0c82072c0ee86db0f5a168c2d081ff0afa1d7c3ef90bd1d8e0b747f0872e83ff16842d1805f0c82043471a81cb0002467c298881f055e322c0b2859104ca1bcc6ee413b8b461684282805f0276071c0e081a70c16152422783470db612fc3d6850503fe15e42be8c6f08d107fe282864e8277168c29885a10a0a017c36d8641021a07340e58e3513b60da4a189215089e58ac3c9804f027607fc153880f0e5204c412582ec901f18b442b47938db61eb428287930af215f476247938a0a50c40588369089e1524327cdb70a62207c65946418db61eb4a124323864645da30ec18f2419139e75490af217613a4273461983c64252305c1c706d1180e34786812e29143e7de92ed1e7d0c86351888a862b0c54190869c8a0b1b6ca26805e89b33f0479881e51d4d11a60ee8221038e1412233d3290efd0f7623f846886f70dec1d5c3ab03da07bc72443ab9ca207c4778437b9d223c840f58f4c85f310bc23e846a85af20ec235424991fe34646c0400d918600343fa42458f9a12ba116c11b08cd01e61b68da680bf1b6c77c80790be617c402f865f1b1d017e03c8067087a3be402f86db093e08b40e6831f2bf908b603385f10be61b6c6b38dc31a5a5d5c14d80570c9e08b42e38dc9132a15cc6d24167afda3f22057d43b242a19a432f82a50c6502b685d90af08fe358203ec5730aea168c2d0922916d218c4b70862b0bae1a3455a81b3035e092412b407982ce017c2bb80ad1df2388c03c807d039a091436d857d0002569c9fa8e8321fa372c4c289490e8a197c65b8fb707d61062056c1670aee061403c8e230afa15c402886db048a0b5c0e08127038a02b42db85bb0d1e3f64c108df8815b168402f86db015a19a432f8081054a18cc3408691257602ba056c74525721564bf881bb0c0602b405742d782ce15dc03c824500fa388c77c805f0db60b5cac79589010218649c293171f6e4ae420c8d21205d0b5e00095a703a6372c1d58f66848b3be403c8a1d02cd01f60b38079018a15f42b8805106d236dc2a481290cfe0bb203cc6db0a3203140b381850db6388c02f8245038a01e490a8b0a80f3059c36d805f1c4615dc122812700fa000436d83eb1d7206ec70d8078848b52142b880511baa074c1ee8ab5023e153433f903d18f60b5c03c41679df2017c17c837b02ce0734ac795890396070400080e929f2091471986db1b2610fc69f42459e520b9a0b3c37b05f23be402f81670946168c00095a7048a071c0e784d927ea435226cc4d91e66391c77244d9a1fa3b42122c0012b4e18d477c805f09b20714b898ef92b4e190436d82450bbe3c147ba8f871d820a646ed443f87823dea122d5a71e5a409c8288e251f7a3b7c14c90bd022e5734a2f85730fd20914407843f1fba503ca3544d98c8200042c981d30a96130c30584d91a3a15cc446850f0bbe3582305cab9159a2a2a0b3c2f91df23dfc2d085a30c3a0be41bd8ef91efe017c2ae81670c163ba42d38eff02da34a470280912801182e0e2860b2b9a1f8c3f7815686f70be477c805f0db60dec0e6958f031e56240e581c10b42000404094f9242a4e1486c8d9d19a238ca1bdc2f90db60dec0628d8886f70be477c8f7f0b42168c1bd861d838e073c7028e470c150dee25f864106d2059c2a5860b2866573217cc05f0db6521428c849f0db60be40e785310a9605042a683dd06f62c2c35991112046138ca66806f18f61d7cb9a437b893e0be4914854d0a96052c29881c5039e3be402f86db0a4250847ad94f90c3a1e4c1ee875f06f63d625b4c64f1d8d0be60008d83038e127c77c86db0a423d6ca7c82f8961750849c24a6d8d7a2c2a095c7330255278e01389e2926b3a247c848ff832a2da2233c16d08cd1eae35197aa8edf011c3b7415782d6055a3cec28b28511a5e0c08d6a853f0a7c53646519a6e24d22fdc6d317a9114635a84508aaf1ccc64945438d6a155a1f2c6c50bf50dfe07988fe865f1d048a442278d763ee2111c75f1955085e2468f2481bf39dc06f8e3703ce395a105c5432029044e1fb832e80bf044c02f81cf039607141c081910db64f64a7b8fcd2ae253e4039828905520a8c2988ef90a96153469196272842190477f8d8f1a520da43ce87cd041655e411185732c3e3afc1f284c30f7e137c0b68f3884171a1434c8a6e82271b6c02f87ad0b42044c0c881dd041600047e695710c16391c7588ec684171b6c7ad411380be064477c80011f9a55c410585a103ba044c88a420b9e86017c36d820b042e00042d0819103ba3f34ab88eff21b2182c72385df1e5908966718da71a01085e00086db00be53e4a25420b844e1eaa03ecc750a31017e02f81cf00be073403e41138c1639e472385770ca101f677c97131df2044c2d085a304163b440ee807d209e085c7238f0508423c52105c20b1df2044c02f82111da20dfc06284111fa5044e36d805f0b42514202fc2250396017c77c8165022615d4a12411380be1a5c112854b1df215340c585a1284a) (ReplayFast.packedGroup 6 0x15402980510be636fc6a88d9f14923cea4eec5f10be627a44f0863913b9302e027805500ce10f481f8d911b5e32fc2608d9b13a5137e2f985f109be3014c1b8c0a8223044424f8c9e9ed30ac49ec4f67855a4f627adc5c30b8e27627a4c0d90bee17d47a2c1411e8702f40184f3f893e019c21e86932a5a143c037983c870f0aac1c34f3da1a651fc1d787612e353cee30a8a229e73123cb0d4f31854a0ed2794c21b1ed53c963688ed09e3f14cc9988e789e331d748694e3789d238da788d08b0bc2423a46ec73911b9155663c8554875310641d493d09b731dcc8a84d299b1236e20f1cd2903d2078c7284f0b8bae51cc2ec4f099fd21a726fccdf907653c1e087914a9dff165c7224ee9a0f641dc2ed90709da31bfca0286fc9d9b14cc9a64d2f9a5e423a763c6fd0dfe1b3c3324ec5a69a12742a94ebf80be00aa75ec763076913de298954909ee162a75cc74d293e1daa758d17f2e893aae1488ce68c0f436c3034ea7852a0a747ef4ea384363a4a748d1171b0637fa744d027204239ec80d81091e8d3616344925e848f091cb6744d58c4a3612219c4d50865355674481791aa93a267c081751d790bbe16d82ef0d393a0e3b18165278a460229dc2c10a7539e629985549cef41d42af8f189ce7126473f4a3f947e0f62732c5cd0f5a50f214fc29f0771395e0398071079e34da45fd17b0cde22fa205c7330a4a11943ab887d22f6102a722ce4517be142c60e4e458a0e4eaa46ec63f2eca46343d54879a3d22374467866f2f691db63a888e310f21db2721c63508b65b8426b415f82be5702720c5270cf132263a68739191138de23f88768923124479d4e3387720ecca7b8c1098e700bc23a4b938eae1d4463944f98e721d045bd438d8d8a119443688ad09f22e4c1c64e1baf825b7a188c2b707e20c42294c7390ecd00f6c0a83f5007a43ec8b685289c0b1b2c3c3493d8e9a4ec2463c83f05cd19ee88e83f10cf65d6a304c6b7127907fe2f581fe8bdf1d14304452999aa5a2a205d49307190dae2f78529118d0c3e1f8830e836f06dc2058bcb0e3a0daa6fec741185937e6b3483b89be712ec25c871d00610bfe35282fe87cb11941f24def8d9e1d8432d960d0926574a6f6c7730a66353a3e3c7410f8d37761ad83b89bb71ce4a5990f69bab062c3244dc9831616926dbc6d30692595a00cc3f1003136ce343868f0ded35b66b685189b4b03ac8624d9d9f7e363e847841d20a9362614782991fcd360e88b80eb1cd5360614c829b206d0996379826504a935b6b8493fe9ad7021c03f85208007000c1788d6787060f3a30cc6191f91358604880971bb112466b0841f092135867a284211e913576343868f0df502c616580b09a7f4c0c8ab952a9a5f422c2ed909299170d6c8ad47b399161eca696ceb32c1934a67a08e6b03de3e8a691c04d008e397a690cf891ed23dda281c503201d347612d824a8af315e475596f490b31a9c39f88589a331d041a983da99ff0a74a044cb7996e3a8a668d0c11e66157c8574cb79d3a17847324c759bda31d46fe4cab8d6e401c89e84e3058a0b046ae4c039be64f246018f6c985712d428c4c038bb63dba04acc2b1806176c2ee8f988127025404988a499271d24a4a4c8b83ce07a47214c758c2a37da615cc03210a177c7cd4c03a11a421c2f08f9c97ab1ce49b44b698e9a51f43b44b3d8e761da2585c31d0aa52876a4e94d90df5230e4618a1c911b223483c4add87ea2a9a566c74114d925264a4928491ff23fc8644a1da0e63e3c2f0906e9257021ca0548c3918617742ef906c90bb217449549db858200c24dbd08f0bba3e8a4a4d1d11f7e176c7de492b8f4e41ea47fcfc90bba430a461cf8d0bb63e2a446cf910bba41d2445c5d1219121763d390770bba3e4a279c4ff09e5215e343868f0df9207e1fc90df1e15203e4d890051f011f7e03384c9098232423c9d4e3180d1dde033843d018a0c7a397c411075d1b76082892a8c9f06448cf46419e4e3ce430a8f088c5742c486686151ffd049e75c8add024e3c1a305c4830912425a301c5c70b862c5a2bec4a3093e1bea2bcc57903ce079474745799e3e07a472245499e56079c844450f893e57e2282c4a3093e1bfa26ed09f10ba42ba234c067091211f46d1444fa0b21074849443fa15e51e47fe434d87e2270a1a5c34b069a022a019c5c300650d1e11883238d56171c27f88e086030fd41fc8a7485db1dfc3bb877c8277170c09d40db8da6036c9bd4033b02a0fd406b976911e216a43db803285cf0fc4bd141ffa6461a9cbf288e6827746948d3877c815f23c406b405f80be1a4c341850500ce10f426e85f10db61eb4bab872f1b6502b6944831680fb570ca098a2a80bf1b6c3d6850500be04ec2ba80ad00fa013cc2991ef257a0c8c3cd8027004a344c2eb407d80be141409d80ad0c3a15dc2d18001233e1b6c3d6855d03fe071c0e28dd7068e071402f81c70c3a15cc2ba85770b4600048cf85a10a0a1b6c3019215015e01f43158ef31f9637bc18041ff8c3a00048cf86db0f5a43540ff8f291f7a3a847a88f2d1e22025ca0085a7136d07fe30e81fe815b15dc2d1805f0002467c2d080ad0206087472040ad83ba15cc2bb86db0f5a157405681c7038a070428784e70bbe0b9a056d72b03ba15cc2ba85770b46017c000919f0db61eb42d0855d05da)) (q (ReplayFast.packedGroup 6 0x2d5c3a482970e2e1b1c44f8bed0a6600040a58773195e15646798bf3291a181a44fcbf7155e0fec2e1803301ae227c8098b9a8d8f2d5c5c886c68e2f0a5c5fb8b570e2e4dc45cd803319662fb238bd6450d8d0a5e38b8b15052e1b1a58ac717155e2d5c36383ed082632fa38bcb5725aa2c5438b86d12d560f9cb2186b117da2fbc0ca84df0b864c8c252934896af2fc45fb983316ae2e6c3638297155e08c41f98965109210941e08bf4852f232414b8bf497e32d5c3a08bf117360d4c1fa93f10e9a2fd25f8c3eb0586461455783632bba0f8c8878b15032a2fb49c18bdf8b86227a5c8c9d703611c5e5fa8bf30d820cfc39c8e4506f91b862048fa28d8f2e6c58a86c717de2fd4353873f07e20adcaa088192c76239c46f8bf716ae225c88e85572ca22fcc3688cc7155e47dc2998bec8d8f2c545cd8bf517be1b1c5c88b568d8f2fd41d286350d8e2fc432b8bf30d821b82363c3a52672127431a835b17ea275c36386e117e64b3438b83cd06952f7e5cd8bf5162a0ce419f8bf317be18d432b8bf10e9e330c1dd83c12da62d5a661c73907e2275c3b488cf220625941738b5706a21c5a5efc3f1074a2d5c1e08f17049a3f824ead1030f6e33341734297852e460c5cd429793aa1ce46698b150db25c2c5ef8bed198612b42e18b57196243dc1a983c10e1a14bc47288e9106222243dc921306ea438c3b481770b360a5c3e28509046a179a669c7392ca6331e5ef875d07e21dc4b858bed095a32c42e18525138627745ab4cc38aae2f7c29284ad196132fe6618cc703ba08c47c48cbf077608ac5fa8cc703ba561c42d873920c20cd421290631092176c9dd4cc3998e07741188cc2998f0fcc1fb8b9b2bba2c52661cf8917ea2d5c1e08943206532fe09f94bb1e3129269908a48996706ac3a489d7029614ccac8855919e632bcab14cb18b864abc2d44c9f8a662772098c6a32971048e091813090e31d048ac835310e122ce35f88b284af0f0475c4005891611fc242902b2042406c00282569933435c0d797ff13b70b144ed4c9582e2045ca0f4ba18d562e82649d6a11dcd186630c8f5699231aac3538c0498d31b2c1fc8a00862b0c5437e46ad8d62137a195c6ad0655302e35586a717f12f2e3039261242d0c46187804706212e8633d88de968739dc8344ae98a625b6a1f2c75707c90cae1598468864b4a9c195832494c3041495d405780ae36e2524c0571e110bbe02b82ee941f015c6b64a0780ae40424eec0571925049e02b8126862b015c18a493980ae5602172c05705c9240e02b900885b3015c16c433180ae0cc2192c05706490b8602b82e08307015c0c148ef80ae240a328c0570ca1205602b8bca8dbb015c36e47df80ae50ba3c9c057174109ce02b82728eef015c40a474780ae55b239ac05719651a7602b87468d2b015cb39469380ae4732345c0572e2d1a2602b95fe8d07015cb84465f80ae23ba31dc0572299181e02b96408653015c19445f780ae588a2fac057141d028e02b80a2862f015c18b405d80ae01722f9c0572af117c602b93868253015c094458580ae4de22abc057140d095e02b82568a3b015c7b1412380ae048a279c0571f59137e02b915488d7015c7d3446980ae1a72228c0570e6910ce06384f484c31d241308938880710bc23543fd8d121a4437b43b78da65e821c4c1e91e1d064e2008403161d05260a4819282071af4bfd8c4e815b45dc02b810301590d865a183fd17b90c7e5748aee85af0e9c9e8841883c70fbc0f142ab894e13ca13ac5c3178505863b98450827b0eec303412b8166360a06dc34901b50366393812a814b029421940d382e233aa034c3610aad019e2408d3c80af015c06c81c91a99015e2f9805700a601546c880671a4e54842e3877713c1019e3bb806900ae034c037807500ce10f434989dd027a54b43ef413d80ae01a406c81c3235a3d6a034c057149201a406ac55d14c1034e02b8d9100aa014406a806f00a601d4033843d0d2636fc67e8da3181605b428d952d097e331c4ca40699b220154234805101aa014c0228067007633e46a88d9f1b7e05b4148842f0c2a0b5c3da405780ce10f402b91ab01a631a202bcf4900ae03640a581612a2e3cfc06c4057863e01a406c814b02c2062c31a8067087a1a2c2f886831e921f7c26f86fb233e542402b94ef0f26345a02bc7df00ce122402b85df04ea32446b781791c3901a618f816100ce17dc2fa80d9027a61c41558d2b00ae0504018808d0712326426480b70f9e21340348dcd1b8e1474a6d85771ac611a4a7483b71a8101a6033806902da110c67e842f19a6368a1c4c5f70bea3d0a155c161027a17c42f992530cbe0e2431d413d82c2036434a86830bee17d409e8d2b24a648b41558141006202f417a413d81b2019c21e85f30bee17d42c2925d1b5e0504018808d017a3264a2d842f027a368a2c2c0d90be217cc92984a3245a557415593ad039e356218fc16100ce00ec21e8d2700ae03640c58c9f1b7e122464a903f063e127cc38810b0b0a15740458d0b051232c467c804902da4b041164cb18aee36f264ac16101b217dc2fa8c95197e3d146584cbf8a3a370a658c0d9275a53ec6614c9580ce058406c8c9f1b7e12242fb85f51b520504018808d1b7a536c6cf842f28b602f464a4c9f8be217cc92984a32aba330a524ccb11b22) (q (ReplayFast.packedGroup 6 0x1fd40a94061801a15740028f0d0abe4084030903102e240bc0fe8f47023608241038e7b009607740688493204e1c94a978fd1048607e2068c11b0412077406881f994ce054c0adc7f10ffa17442d38ce081a300bc141847480c3125c26a862518e5003681781fd1e8e07740028f0d02360034815803f0fe2018481382071cf61fd43ee80970e4a034427f81f8810b012c65a406183ba0014786902f03fa3d1c08d800d205600fc3fa88530fba1fc43f282071cf6025c024804b00c211ec25084990926406c810803b085e100c00986131c5a08f414382fd1456103c7054061a05e043c0ee80051e1a07f47a3811b001a40ac01f87f10a3612fc0fc400d800a3c3481781fd1e8e046c1049015040e39ec115804b03ba35a42c9818f010a003427d810f011604e47f3832d061a2564030815b0bd215d42b687e31a6e163c4ee87f7113a0eec1a88945103620c4ae68a4706e100360ee902f03fa081c042804b001a015465a400da05e081c8138725000a3c340fe8e7b03ba4084744823f08fe00345f64085893e126c24a8e888097117478680851e8e077402581bd2209012e02583bb010a3d1c7ba928f01a70714666408581a6020404481dd041611140428f75000a3c3425781c9091a455c2a589ec891b15cc8174085888a082c0ca80d3010a0204246822b205a074c70a854b205e2ad48a5899d2f7d12be04280891c8e3b22246c0c50415111602583bb091a3c340028444891b012c815820b097e0eec27e8f75091a1f343f284af1c164adc6878ec8891b012c08d81dd091913f608d81dd03f212363f88a5883f31f343f2840f1c16570c0fc440f83924adc764437faab63b22105c37f04163dd21bfc37f03f307e473d437f80960014786816f016e0a24040808903ba342c7058a591b4a1fc43fa87cd0cc6146cae184fd204d034e2bd8f7506fe40bc01a804b204215ec7ba848d1e8e0014786811b0c1e1fd43ee840f051207741038e7b01d656e406990272aca40aa307c0051e1a077452c457b881e082e04080890416146c813448d891a15ea207c40f08bb001402583bb088b3a8c817440fa042111481781dd00960eec25f902d1e1a05bc7ba857b1e8e103c73d821d1d25103e786828901da103c11687f11c2a1f344ca84af20360c74705440f9e1a046c02682890abe40ac4ca901b0c1e152c3f18ec90fae103c22e93d68af7012c1dd8f73205d11162228f47091b07f4817444583f239ec78684bf0096077408d8a590fe21f34ae1837f9a16382a11fcd7703f3081c817404ba01607e47ba804b1c9d082e2ef902c8097402c158820b047e07e47ba82a91fa200e40408089010a30447f3804b05120c7480d90b3149a514425f84db0db65efc816865d0da6354c73d80ed06fe579446d842d088a1774409902b0f7e15ec0b68f0c86ff40c48108e2d085e194c4578444847f40c42468489204e0c7480d420ba01607e47ba8081011202146088fe700960ac48188e0b041608fc817821b042a3c347a3837f091e12242418cc686ff0a2404080892b6e0dfcb039026847f3dd40b683971e19082e0fc8f751c160aa47e88081011202146088fe7047e0a240ee9015041639ec6698f0d043240ba669c1dd05120204044808518220ac41548fd11fce08fc0fc8f751c1640541058e7b01e640c40b68cfd205654bc3fa93dd19a63d1a67ec16d029a382c07982b120620204044808518223f9c1548289222a3f4401c804b0a963bec80d4bed8a963b22398d50d1c15082e0798fe7011e55643ed881728d907e60408089010a30447f381dd0e6207e40df81fb1cf6082c7054731810202240428c111fce3d1c80781cb039a3b247058091205e00147868207041239ec80a80eb17d902de0028f0d0236045c67e8f46800b35047648037030235a4777805b1cf602dc1008d97290603a40838397204e382c8058175205a0e9c1d195c51a521f3c00287c2816f3bbc73d80b7040640ba05bc0c7202a350476481810476520c08390271c1635347a3811903de40b426280b727f640bc2d38d770b061cc26a6c1c1201d35060e5900e9a7b568c73d4d35861a3f9c1cd8e929a57128469a4d27853a339a68bc089051211c42168e0c9a1707348074cfd837a3b2267ccf9f2b89183e2a595cd1d9102de3078091098a4fe405b4ceba05633562ee902c99a7084c8174ccf842a40ba666cec904625442663d02b2042406c64ec57326052ebe07480e08ae335a40bd817902da05cc815900b1e1a3b247b5839f072615342b8845091530ac45d742cd998e22a41f582cd0352327483e96e50bad331e1f596e50f4d330e2ed90c2997f021c9064cb384563bcc2f09706995b33c47294bf788aa0da2454c2c307d6031445493ec97eb0fd44f48bf717ea1d543c4893111e22d843db927d195e301a5fbc3f517ee23c4656877712ca2d82656c03317fd2fde1fa91c317d12fce00083d897e30fdcbf04bef8db21e6a138c7d70f9209c40674bed83e232b4aac4b9b806e00e4438890e9723126430f851893cf606c47388df11d6208488e884b13cd2d5e4b883c708492c5622f8643278d112614980f9068a1124aad4aaf9e1653124ebd11d0b63066c1f98cd50b61231e15b8ccf0e0a1c24b5a88c6913f34046d3814b19c51c5e07680fb09e91b1e39c874d2e3115662008c7f12ca237c884429793ae) (ReplayFast.packedGroup 6 0x3d321c9c1d503b20e06083823a86ff323439a436f8726162a140c5330aad088e77e877a81ab326431d40bf8ec647f41428fb70dae0a04165846f044632a40b1939c816302fc058406b80d60354122c1dd12cd03560358e8b00a239240e595111c6101ae74580d51d0a015474c80531cea0144724805b1cd605b41b783a106fe38c41c081cf038a3764728824500c200d403587f51cde0a2c8b443a1a22e03e4171800486ff0144a888e4886df08c473542779b5a04d2035d1f50bf20144724816d00d63a542a581579d521774752406b80aa3a64122803500b610bc45588130f7e01ac2648ea882570b7c0ed40d580a2392406a8157025607e4718424588fa120474a854b1d4904ae0a5815701aa014c0288e75051e39240b783bb00aa3a64038806f00e6260c1d787630a62163427b854b1d2a3aa423e82451bb23dc407a812b19b60012122c1cf1d15055e1228e6f02ae0ba4745415786da00841228e6f01aa014c0288e75051e39240b780551d32016c6ec803504ee38c40ab87f51d160b7400280f519da339c23e8eaf2c263a5213bc2771cd6072c74542779d16091473783bb05ba533a122c0d500a239240b7836f1c623a2c0e581cf038a39ac6ec8e5121aa3aa46b0822d28021fc42e0824481ab014472480551d32157c06a8ea484e708244b3423f869e00120fcd3b502ad02de1478c80801b122c0be87c0800b08fc00681f91eea09cc00280b71dba04040c3823a84e707e47ba8005016e08fc76e902f04e656bc70542739d9207e47ba8005016e08fc7a38edd020200346b49589205a08ec81592b7010e1fa436e87d12b2e409a11fd02f03f23dd40028f0d037a06fc7648e0b047e39ec04780eb1af908fe0fc8f75001a40b4ac796172056176c81340b783f23dd40028f0d047e40ac0b880b704e63b24817837f205a0f747a381bf30b2382c1d0827687bb07e47ba80051e1a08fc8158171016e09cc76481350fc61fec1bf855d205e00342e985a7034633840468d3c8747068cae7813486ff09cc76481f91eea08fc8158005192a3c32139c1f91eea00340c3837f04e50e860fc8f75021e0014786855d0abe4084249930322ae54b21bfd02d047e176c815423fa05a07e47ba818f001a520c1bf81f91eea003411f9027205e13141d08573074639ec6bb93fa874707e47ba800d2b1d0e860fc8f7506fe003419a885a85d7483c175437fa01e07e47ba80051e1a402c0b781f91eea063c00681cb039a520cac78ec91c1602dc13bd02719f239ea139d483204d08fe705810710b507e666a902b010a3d1c118902f2a963c3488280851e8e3354815822b1ad20714281928f0a9a15142f940d38316457c1d1827281a3127c0628a4c810b021466a902b205a385424f8cd5205603440ca854b2036151481680d31cf6025c0068e15205e07e47b58f0d2b16338440085d30fa2448cab38a4d1c1507e6816902f19aa40ac068854b2036034c73d8097001a15c4118855d0aee15cc786902102360554a00842f08fa1fc42e092ca81a7393c66a902b001a35a424f86dc81a33b2408c955b0fc61fbc3fd902d19aa40ac118800d1ad2385424f902f0dba39ec04b81a30b4e174c2bb823e810b03cc705800d01da39ec04f8bae80973364ad484bf085a01ea006c0d1001a3dd4727800d010a39ec025801503223a4c0428e7b043a40ba042c0851e8e333c0428f4701a63c34107902e81a702147a3800d1eea034c28140d1801a33ac7ba4085810a052c0fc4085801a3dd41bf80851e1a0654063822101a2056e0ee841502b60182068c195018e003404282210b9e3c3408d809703ba3dd42ae822d0fe21ff40d0837f01a205b4bcc85cb03f2012c1ee928f20161d8c15b8f0d0aba08b43f887cd27d212b436687f502da0fbc0768d650a6209dc1a883a107aa362441f886d2d6a100c2a585732036408481684c71329100e81586b90bc25de213bd00b1e1a05b407680471ad217dc2288277203615346b8952720550f760c483ce810b02141bfc0d1032a031c00690151a6a087a0fcc0d1012e0774764811906fe3c340fc87e30ff640bc0d0821b303d0dfe764800d1eea0dfcc2e87f086ff00347ba81dd00c109de1748730847f0184786420b8fce556a0fcc00d06fe3dd2068c00d1eea290c0ee87db0fe6018478687e701a20fbc749837f001a3dd46b4874719d503460ee800d1eea290c3ed87f300c23c3480a8085843640ba030c16d27b900360ee80051e1a00343ed87f32a263504764400d83ba0014786902f040e07f47a38209202a00340308fe7010a40ac0c78e7b061a1574a9287252ade409a042ce7b061a15740b8855f27ba40843fb87f510361f74a9280630e4a09dc81386132c490186029804b196a018417e800d000a3c3481781fd1e8e046c1038e7b03ba021481581710abe408424990270e4a4f4ca924085a05e081c03088c9001a15740fe8f471cf6025c0028f0d0236077424f8495204e4084adc85d10fb2169c43f406180a640bc1049015040e39ec0fe8f470096018481581f9050e184c042849f0936125406841f980c240ac029800d0aba0014786902f03fa3d1c08d82071cf6012402581dd005e08f41218fd100720a0c4da9021196a025c24f849b204e406cadc842f258903468109027203610bc1ee4061a05e07f47a380051e1a046c0ee817100c2)))) (q (q (ReplayFast.packedGroup 6 0x1d3c08e80b7009e01ac038805500e6032447783ce8657013c035805509d242ba184c04f00aa4bbc03580511de607942748f26845301c490680cb009e01444fd89270b86229a0a8c0cb02a2478452f8073018a253c1b4415194be1b443b8801d004612f40a88a2913ea0a5c50d8a230e72129c355982f11ce5a4415986b108d1054652f804f00d601540a889e913a627644f0875118de11948548229123e08247ad92ef0bc2355a114c0cd119225420a8c01d004612f452f805502a227ec519846509fe42a20a8c6d114be1dc495692ab2516284c52b87050e7e224436296b70656293a030c0cb07de18ac8e188f511e201840a8822907de01cc03a83090852163433244298f6e0154029862f24fa2912184c8ad0196013c035805500a60114028807300ea184c58a92c90cca19040b78429120a0c2435c90a901e236ac3e087cf1022032c027806b00aa42a407880531fee1bfc3ce8cc105be616c71046b989d218547fc430986124f1a214c63911820c2627490be845301841f791c311e21edc93e8a4e82a30fbc8e188f910961b240a88229149e1cfc353804f00d60fbc02a805300a201cc03a86130ea6199437f86410672601421489c703ca101c49d415187de1ce45b486350dfe0ce45004061819652840308a570e7205441dd83c12da6264a0a8c6c9009e01ac038805516d2032431a86ff074a467a030c061019605446db896a82a3032c027805518de01ac066893b042a1d4c36483ef02a258f440c8741138e590c02b415192761aac4f49335147a101c01989c680c30fbc8e188f3111223d4065804f00d601c402a80731b6e054431a83a5079e032403083c11289032682884e920990186027806b0192033402a805100a618d4320864507de2c5463780450eca05bc82383c1122a23f4104840722d24bbc4e587f500c25cca0a8c0cb1b6e2c5439c87530bda22b4364804f00d61da465d93c70a5223441dd92c902fa13a42c981510e7a0c220a8c05300a205444ac43098196013c0358053008a014406680c90612297440596b71fba32b416f8e248c571e0c1f78a130e724e843a688f311e222243db927d13fe18ac3b483bb0e7a5b4c4bf462ba942280c02a80530c6a10fc02a80530c6a18ac2fe85c30b8e08544fd90d713a51976027806b00aa01448578f3321763d547e284e927d1032e06587a68ca75fac2fe460f86c648c22fbd3951235118eb9991f117be26ba137c5db0f65032e065878d0f221dc469b807100e60f3c39589dc84db14c464642498f22395a114c58d14ad054675e87630e663232065c7a7009e01442fb8229124e259c12480cb134e06d44fd85c309b1032e028804f124e092400f801d07a206ec4f989f5009e015452f8a031202014c028967712aa08c47dd8f011eca3ec4733826f04da11fc23180f101960542114c5f70f4e30d44fa91bd134e183c02a80510b8608a40ca916b112a224c8e2920911d22264329966104564d1c2f2465387de43ea307cd0913f517de3d385f72e7e297c02a8981125a24cc4f9892908ca429427f9319123d17de2e189528453105411444018802470a2c7c7190e421d24719458d80aa014c36793ce8b0f013c028807721aa1f84124423f8db601bc03982fd067e08fa2bdd2fd0efd15c635f97948a8b12b438487151961150ea1f934b0aa6161c3a286f28a772c1458392ad1601140e5d28bbf19f62f1a27ec423227243a227bc965119e4392263c4c71679135631c92df098f0eec4e443c9a1fe0f22257c7491942114224dc6b708d20b1429d448d8b86390223dc5c3138511d670d9542888b1afc253850109e9050e35586c90b8e439c47388df11d2219443690dd0f7243e494191c3265a1e14462830b0e165d3206ac2bf06924df49fa884280af03545a981431706015c2228a97046211d40ca9733172e11ec90488eb24fa2e245b7973106464c045b044758462050c5c18b6f0646435c5b0444582862e0c0d584452fd62d849cd88df21ba447423a8b970b9a55d223ac0d530022d4a222c1431706171c222414382862e5c06a8b5300ae11d454b848d16f622e4b6c8b6f07b22bfc35188c6891b170c24683d9189e237c8e297cd16dd123602b8143172e11d4b7d8a9688f703545a980572d2e232457f447581aa2d4c22ec19b13ae237c9c685c32275050e06a803316a503561f580d52bba2bfa06ac99b01aa2e5c36583f902862a5c22e8b8327220b345b0445d8f1623c43db912b088b5fac5b04143972e266c9c190ed059a06540da8eeb2381035606a9183152d035602b823107ee1b840ee82fd00ae03541ec833f2782001206ac8cb00af03545a983eb2376266c06a8b53059a2d8402b8b9701aa60cc5a9405781aa2d4c02b8b83230e111206ac0571706170c0a18a97033644ec06a414396de050c57f87a70f5a1b4402b8b8308ba5bbc5bd445d895a170c29397cd196222543848d4482871eb43d380571706105cb6c8b7b19f6149c5b08b6f29361a9c5c480c50692036c91481430a85035689a889317ad015e5b7805716c213fc35585c708ba2a5c11888e080af4c644cd80d50f46435c8fc878f1932015a06ac99b0f4e1b4406a445d9a121e9a222ca97270647c457f8d03171d103e1fd83f3174d100e7898e8d132d0f761189436875f2f1c1e08b4a86ff1d8c1bf43a19e223e8a0f0cfa303c2) (ReplayFast.packedGroup 6 0x1e4462e85890192161c5a1892881930fb4038806f00e601d47f289bb0b6a5f4416c81da8133196485840858eb609b2022d7eb12b5008e0118a5f009e01ac03084fb00de0154029805100ea01144f9875b0a62148428d8c8d1172164c0428ffd1e6642bc2f1889d113622248d087b7264602640648a031426185c30a8528819313ac91985ad0e0e1c340f58933127618543b3409980e201bc0398075146628f451786170e725e3a042c04f00d601c4037805100e601d42e1895f13f603344ae91b1290a3f9486a4045810a297c030807100de01d451185a514521ce404c852113ea1b4402285c3143651ec96390d70c7652044d68a21032a0acc4c183530d4e0f6a022c4bf009e01ac02a8053008a01440398ffd1e6642bc21f90c108c2117c2c0894f02e2001484f80ef051a383204cc06100de01d428d408580c202642ae80712ade021205bc06f00ea148204cc55d00c201c4ab785c300aa014404c8f271e5e17747828a5f00c201c403780750a3602dcb4094828133170c52f804f00d601840378075013215842b1855f1b76148428d86d1016e51ec96394810c760acc064846509d613b43de8a448193269c4ff897f0d4e1f1a05bca3308ca27ea04cc05500a242ac2ee859721624b9c122893b0b9a28f2042c05500a23342011c0851482170c6e2806109f6007401180b70e8a032451685310132164c1bf4099945a29c439c85c3013218d402a8aeb0bc627c444e889b08ae22248d084dd0ece1c3491940c9810a29042e1855d111502de2e1807100ea29c405b8a2d0b4a5fca05bc07300ea026433486650dd21e9204cc05500a6587c21f8a5a810b018403780750a42146cbf58a17009e01ac038806f00e601d4ab980cd0d1625ba030c07100de0154027807300ea032c0308085023a026450b8c6f0a0e02dc0a885cb019255ca0a8c055215208a40388075145a157c2d290b6816f032c030808500aa013c04c8a1718de0474283823f00d629042eb81dd118a3894062815113e102660658061010a047404c80b713f6170c6448a12816f02dc0658061010a047404c80c5009e015425f823f00d631bc1a785d703ba01f205bc0cb00c2021408e823f016e09e44e940b781323d6c0658061010a04743bc824113b102660658061010a047411f82bd01324cd44a84099810a194c0658061010a047415e897d016e0154027823f00d6381c6d890a909d6026468385fc81331af4027806b00a61a3c9e883390d46026437142bd81960184042811d047e090413cc6a50d7a015402989550a163fe4854827906721b8c45d90dd1f6e47c450142798d7a014c0279147065a280c1f791b30c2a462a120c0cb00c2021408e86a5047e013c035805500a602dc25385011b6242a404c91d32d120ba431a86152d1a258a04cc6bd117a22ec87590dd01320904af391f104f20fd440b82bc85d3032c030808500aa013c637811d0a0202dc11486a5047e01ac029833906860cb41f782732bce0c2497788f5118a05b444b834f20e25a2417492251fb90d3e02a804f1aea38920a8c5c121750476535801f003a008401187bb023a04ec51c92072fd6279208ec07100de032449b408580c2032c0428151069e282c3cf851309820472289c5cf124d1306038806f0476173c015805500a209cc79090832476423a1a7c28b00e201bc00f801d009e01440ee823b1416059c86a8de5023b00ac4a44085819605440428055009e01ac1848c6f04e60472042c0cb00c2054402a804f00d60474260804f00aa31bc13992ef045202dc2838085047e2324486408580aa42a4027806b00de01cc10a85cf082e3d44015834f010a48e485b44c1882a24da145c75d0812183a0a8c3ef0e56155c72b4061819601840a8828b0982285c1fc89550e3a349434983f5134d13063ae925a87c3052c76b428b80c2032c8458055210611fc027806b01e2014c7f980511e42054436d804507c23b5c01b816b0982144c71b8875051a0a2c3e680051fae570c16f8e188983171c84943e180c2032c8458055210611fc027806b00a23c840a886db09820f84840854b1a5d1306078851310e621d43eb87cd2aa6570c7a681c31c310f8626090928453013c035805500a208a20a8c06101960154027805100d604740a881f104535fbc793415182a202dc027806b00aa047418683e1121a232411443e1adf602dc027806b00aa047418683e118dd10a64b783f512990f8603880730ba20cac4b783f5129a34dc1f083ce865706ac38e959082a302dc027806b00aa047418695f302a208a6038806f00e601d4ab9890d0e3a349434983f512350546af980b7009e01ac02a811d061a31bc2e58db712de257401982cf1299047684584e92105032611d8308816f013c035805500a63fdc2748ff880c3018405b8a170196013c035807100de01cc03a80c92ae603346db896e81930154065804f00c202dc50b8c6f04120854064855d0b9629042e1865c8193032c03880750b4a252205bc0cb016e34244f9807300ea297c79280c913ea01c402a804f00a2249c90685a519664b9a064c9f314be01c402a804f00ea31bc2e6920d0b4a0c2449d89291266119495840b780e6032c03a8a5f1e4a1dc4038805500a6013c02881511172483411492ef0a6e0c24496893312be0cac8548f2d1ff2117c119893b0bda12b447d855d0e72)) (q (ReplayFast.packedGroup 6 0x43a42e3850b11ce237c11390dd09ae1d7c581886716221b5417f43c38a62147c58383c32fce23ac42588e90f72237c8e288e51112239c43685c30a422c443688b0f0e7213c429b8b0324661c342f3876909f613fc31a8b010d5e1bec19c842a8a6f14842aa8b1089e31554587894b128e4b7c26b8b03095a48cc38685ad0ed61da44b8859b0bc218d432696e108b613c452180ed26b1147e2908b110da214e4a5883ef0a6e23ac4258555084a08c428f4555961e0f042ab8af08a6f2c3c874970d16010f0e5878b090a6e239444488e90f72155458085610b3616742c986ab11be471447388650b861ce44a589470a622c0cbd784ff246643e421e85e70e1a14b407985ef26c2111c31a8af110260f0c3b4456198922c0a2aac53711ca222458787390a625ef426b874f2f1d14de2e190f7161d148658787390e9a148458387010a4a1554584853711e6461c444978f160115562908b070d4e48f45814521961e1d3439c85390a6e23cc47888890f6e43a4580978f0a4114de58788671605148693e8b088a3f342453a427b84f6347216dc2db2861001e12f80072c9209ec87a40bd87f60fd4554408585823e0a014c029004a02f4042451387e61092280c187241913b61fd8adc89d72a0c54a9543154d13760c0920c89a324aca4144c188323cf215ac76313b9026e04d82b7056a528a257c1812905126e0d588d2891b0594b4c446384620fcc21289651091118635183f1061e0cfc4ea8849117a109c2ef96de88bf5f14872443fa3d24efc8f8442998fe6042203c45300610fa6035858487c3170c39c887887b7149491943ad82f64e7a005c00b095d0eae005849a817f002c05f42cd80160b321bfc00b19310d3e00589da8223002c088434b8016352a196c00b0aa90cae0058caa824f002c093432180160d2a184c00b1a250bee0058f5e85d3002c81d42d980163f0a15ec00b07d10abe005903c8517002c30441b1801606c213cc00b127d09ce00582ae84db002c488425780164572124c00b1969091600587348483002c2dc423f801632a2114c00b194d058600589ce82a3002c657411d801616ea065c00b02c1032600582fa816f002c1d640998016326a045c00b14dd0216005862280eb002c64b4069801601a2039c00b191d01c600588b080df002c643406b801631ea030c00b18f100c6005803080ab002c04540538bba176c73040518b3208cc2f2404f8a0e238201ed4ad2a81008e368846880431a84999401f8132430a00ed10b0f09002e005801d003e1e0c030807100e61e9c1e780231cae0fbc0278021122a00f449d4021803a014c028872f00aa015c01089450e9a381202ac01d00aa24c44b288f1274228a401991731479013e0058e5707de018400f801d0f061e9c011807300e20f3c0298051009e1cbc203894d12e6271c365893d0e821d341e0825711e21edc40f85dd21ed013e876891a807b1d041a9874d27e100862e185c71312435c4bc400b80c2007c00e87830f4e008c010800b0e9a1d544e38a2900661ddc51e402380e2013c02881dd29064352005c02300420074038800b0066170c9c889c717aa268c353814b242a26ca005c01d06b61e0c3d380b700d6014c02883b5077600f40118021001601ba035c36d00e2014403a85a50aba052c11285f080170074005893b147a5ce40428a288017013c035805300a2211c2118425046603242ee8f2f00163fea064c7870cd62f52037c9cb00dd02de01e835b073233d2042c07100c255bc00e87832e6602dc95280850bb102dea408a3c810b013c0358051254a165c1398fbf02b63cba01ec023003a013c3c187a706da007c028837b1e425a841f04023803a1e0c3d3835b0042007c027805107de0eac918876307f20fd421480851236271c4d690b9065626ba010d643003f00f40118021016e007c8e380859396170c037d481135d007e00f803d0046008405b819500c201c403783ed018a0214268814b03b6154c11d81a913950216030858100a6015431786ed003a1ab44e584d72902118a010c023007a007400f80b7010a00844d3894d02765ff44d788f12f221edc93e89b280430314030802105860fac8e393ed0b0248a205bcf5b036a171c4d14085857e0d243699286807b02140d481ab032a007401e9733135d00f601e832108c626fc2c684d6810b02dc042801d0f06175c0ca80c9003902de038806f03ba08ec0ee801d0f0601540278051016e06d42bc83ef08323edc00e806109f64ef436486c3140502de04281dd27260072042c04f00a2021426c8245010b01c40378085016e42440fd823a816f02140e0801d016e06ac0d483ef00aa014c1fa89af104a269c5e189ac816f0fe41fa890d2bba246a042c01d010a02dc1f783f50bed02de0428195003a02dc49680c9836a5ccc48d40b7832a007447b870d26c9021600e805500a259840d581a907de008c4e589af0b1226b43aa85270a3e269a011c1952e66007600e87a7004500761458023003a007e05b8060803b0074b9f80c904910076064801d0492317200ec06f0192018403a8085003a146c1249318803b01c4037823b14be007c00e81bb0b0e24cc48d8915127624b4494895f0e7243dc3a7835309190326064805300a21d7420a8ddc8193018437a83ed0dd61dc4038806f00aa014c028823b0eba155c1ad872b076a) (q (ReplayFast.packedGroup 6 0x5560678109022b06f47a5410983ba033c0c3800f1e3603fe0f5958d1d1503e60df8f4a81eb0724067d07d1f2603fc83b818b0a96419c83d85df20e2033c244847d20fe267483540cf81fe41dc0c580cf1f2641ec2ef90710216127c02a82890a96419c01d907d013e003c78d816d009201b442280f5097e56f4221906b085a558207ac0ff20ee3e4c83d85df20e2127c52680cf9f2641ec06785dd20ed033e83e818b0a96419c7c9907b0bbe41c470b84c903ae585c74595c30f9e2134ade864920d5027e07d90711b0e03e407980ed201e385c745809f1aa6134c26d8316801f003c83e40c98392385a020c28d1fe100961a08346801f03d41018181001e40e40208cdf2a6e3b5408a8175292241ac02680c920e211fc01280cf0f2a385a012d039051e0a6414e8295005a3fc4807907f1faa009483340cf81ee1f12064c5772add010607a8ee9040612ba007c39b1fe20e5c83280411d16003c7a581ef012e0c3407a820302aa033c3ed88170212016c6748e1703923b5408c80c920fe09c43f192b72b4241dc711906a82ab03bc9f5900e81933b541a582b1019241c483b80f12aa1042607a82031b0e060c3a48181052255c483f400f80823a2c02d80f50406361c0c1874903023414aa581bd037e160c1cd90771daa385c8358ff102ee12040078289079d003e075876f0f8a1f24007946c808303d402082031b0e060c3a4818127ea0764b62800281eb3e4c08480f520ed0426084954b03a904fe2108004821304246c38f2920ca1d1c4b6402da0720a540168fd482531f3c42695bc821315dc83b80ff9f2603d62ee907a80f3046c02481df01f653ca033c1710abe419c83f8483006a012407a900f00ce22ac443884f108a20ec17c86130c2a19147f880ff00d9019e024907f20ce157c0b880f5201e164c2178483006a042441d88810b3e5cbc32687b501e63e4c03c8066821303d48078483006a0be430986150c7218f47f8939f01ff54a40758e8a81eb120c01a80f505361efc3da939f102620ec455863905f101e60b8906727d607740de907b1e96132408d844329d60552033c0ff0abe3b5403393eb055a0f3c0ee807880cf164cb97806681ff164c0c681872e5e019c76a40e382d205bc0b5805520723b541548108813f027c07f80e3025218a428c412981fe5d72016d0391b0e0a3c14c829d1fe2403c016907e824b4c0c83541219b0e03dc07590711d16047e10386dc82133f541518ff1056241fc0448071000a00e414481bd03923d2c70b80f530be1f3c40687d520ce153c0848f1b0a963ce483b41099b0e151a016d78d027e0b82012d539054e361c086827320ee00b476a8025207206341ca88a920ca41ac1ce805d02523d2c78d855f03da01e41e7402d84e641dc0869539054e361c0c3811f0242049441180991e363d2ca0e906b20e20c6c18c855f1d160dec084402584e641dc0be83bb090e0454012802d04860a9c76a82e904d20b7c2fc8e170896132483d444ba88e112a2a3c5470fbd150e36d94208a7714c42a1450daa7a4a042af82f88a07042c02a44738a62162c2c885a108e512de2568527196112ce3d6920e894f1d841b3845080eb102403a910c803b171c00e870325fd11be25386bf0d4a21944368897114a13349418fb30ae10cde1df823308490a1636b82851f6e123419b846f01ba08fa254d13723f5111e39e92e321d110fe062977f071e10120dbc1a9036d10161a482bf2e890b2625688b2835b0fc41114031902a12cc16493a30da6101425b81ad2e8600c2009c0132a1d0d1ec3287be80a7014c74d85df1cc50686b3b81a1087e0d1c5d9443f887e17240d0877121d223ac42588e90f72237c8e288e51112171c3558231068e179c2f289a51756143495492570e2a14bc28188ef168d068621f96d90b8e1aac554873921d2239c46f8865238a59dc2e48a9d154214c425384ff189243e4af594b70b5a164c2ce8091087a1c5429781a126c21ffc54487e70782509c197443f887e111c2549723153d12a621f8bbf21d223a43dc85c70e962ea2223d677087e2edc2548bbf21d223a43dc88df238a239444488e710ca26ac4d485c70d564aa492b85ad0a4a14b429785d31752077427f8c4921f257ac2f385930b361674048843d046a06849b087ff169221343e1873d0c9a111a281c3c10e7a10ac197829b2aa1002e29c85bf001510fe281843f19f6171c5e38aa10b2e4bdc87445038db214ec2ae84bf087e140a29dd0e90a6e237c8e2928b2e162eaa29bc7392fa514863a0873917e6015a21fc43f176610fc6848347155110fe684843f0a425cdc5d445219a1210fc87488e90f72171cb9b874b153d10fe87488e90f721ce42e3859725fe491454e42ff85fe2c145878521162210fc57890e5119a437488d8b02887f0bfc582852116220f0c3b98b0f0a661ce46a784d7087e18d431c83a5161114861e18b0f05fe2c142908af121ca117c4678b090f6e4c048748b008a430a041e1451fa34213c63db82ed8b860bb21e1c2ff160a2c1c2938b0f0e7214ec2e183e10c6a48a458486a7296e2c0a17fc3c3161a1a8c587873905fe2c1c2e1878111ce237c44b90dd2eb22c4458185c30e72356c46e8e430f550bfe2988b0f07862c3439c82ff16025c345888b030e9a5d6447a88f3112e2224b41978f16110bfe58783c3161a) (ReplayFast.packedGroup 6 0x1e8c00740f1a452115c359919509c61284a28405380a632da071d13b0b62237a069c633299218b2067c0830102043c0868ec681931d242f98c8a813f042c136400b8ee6002a04cd6f7087d0236062832a80f7104414240798e762eea014c3ed005101c639683aa80cf0834069406587f60c02031c2c104f5012e3518c9080931c9c20540038312000a01dc19306c100b60b68078801f00b4007809f1f25003e01680e920fa003c74582072c2a012a007c04120ee003c78d80490abe41ac2ae802d00ca018c01d8ed502d603c40779071201e124c783962500e2160436d8613104e41fcb978654809300b40078f1b0092019c74580eb03d603e470b4067b01201240ee804ba7ea00ec0ec4049801e01ec78d402d80823ba4025800f1e3600ec76a8099005a41ac249804120ee003c78d803b1daa045c0b580491b0e043c783851b0d5e12fc033855d0b2a4c0c238962522ae419c21686cf1a2e3834221846900aa21140c687ed207204dc14c927905a2403a033c02d20d6124c087851b097e012c745800f1e3600ec76a811702d638f409a81eb0fd23d2c3e895c3019100b6025804120ee003c78d803b1daa045c0b580490902157c3e28067021e00b4833804120ee003c78d855f090200ec76a811702d6220ca348277097e1934bae907e80cf00ec76a800f1e3606e471e404b809641f2016c4990059012e020804b20d6019c774402d851200b40c6805480cf010483b800f1e36157c6c396171e96023410393f50dba385c24c84a100cd023601d8ed5001e3c6c0678f928097010401d8ed5001e3c6c025808d1f264a4cb0b8f4b019f077c71e408d9b0e081c04684930db902360208ee88097010483b800f1e3600ec76a811702d615749819067026a1fa43e88855009641c494995af040e568c70b808d2a9903260df8e16808341f40679071001e3c6c01d8ed5022e05ac02080c901c620ac0df8e8b1c2e33e483d40e38192010400780fb03ba4b3c0dc40c9801e3c6c01d8ed51e96038c0648f9281c73d2c02080fb001e3c6c0f581ed1d1635fc832404185fa00ec76a800f1e36038c7c980411e9603260ef951080830bf407a80c901c63e4c0078f1b0426010407d40c981c6032207dc03b1daa003ca888f1a81ef1f4caad40e381c6003c78d803b1daa045c0b5959b1d1603dc0ee81fd1e96506ca9240f780763b540078f1b2b12041c7618e168083079c020906481eb038c0679071001e3c6c01d8ed5022e05ac02487c508fe12148358c9d20cd038e067907101f63e4c067907101d203c4ac482071d15033e067803b03aa52140c7849f001e3c6c01d8ed503ba391a067d07d019e043c81240cfac2e03260078f1b00763b5404cc1b92a2101ee01d8e3d1da900ee0678115019e03d4838810f030e00ec0ee823a8077003c78d811b007601ec04c906680f701ec0078f1b0a9641dca9e81248133033c01d800f1e36046c07a9071021e41f404c9077093e038c0a9409981ea41c406781c91c2e41ec264810f00f6061c0078f1b009205c4a9e848720d6124c02a81211a2d00ee07a9071019e1fc43e6803b20ee127c2a5906720f6072470b809101fe559a01dc7f1001e3c6c0b880991d1603dc83384870ff22184409811b01ea41c401d84a1092641fc835855f0a1a22ac31c859e8077003c78d817101323a2c07b9067090e00ec3fa80cf01ea41c4087818700920154064828922d1032606780c901ff048483e40f781ea41c40678d870932047c83e4099819e026407580c88133025c0078f1b02e21fd43ee87f10236033c07a9071021e061c024952505fa03dc807809920fe54bc7ea82a700aa1264249906720d600ec217850d1d561ec43098ff1047a0a1a07bc00f1e3605c43ee80cf01ea41c408781872aaa3fc4695907f091e0a6c33180c881eb01ec067816f1e9603d40748101020e3a2c70b80f720ee03fc274906b2606419c08487f10f9a553a084c16f1e9603d406781011d1603dc83b800f1e3605c40f593dc81ff003c78d8171218903de0b78f4b019e03d408081071ac2385c74584fb00f6003c78d854b20ce130ca3784e90a4641ac216957c81eb41f483d80f71d1603c40b78f4b012e03fc0078f1b0a96419c08480f51c2e559c9fb8ce08213033c07b8e8b02de3d2c0078f1b0b4e0424ada80c88213033c07f80f71d1601ec27485d30ba241ac10482ea81ef03fc0078f1b02de3d2c08d84fb00f6033c83d907d040e07242a58e1720ce0da4261809101ee1214aa682970f961f343fd81090346169c8514109819e072470b8035030e003c78d8049029e07b43df90650512336c5258055000a128c6c040ff89f63ba2020d853064e0104002407b819e06f483e800f1e363d2c08d81550272419c2ae80cf030e01ec83581c91c2e024408481dd01fd042683d9077001e3c6c01f87f11dd21f3424981212acd01ee7a5800f02aa04e4833842f1e36046c83b855d019e072483d8e170212132401f94eb00f5055609c9067019e168483d907d0ae641ac0de81c91e96385c04884c9024204a609495668273152c83e80f51c2e41dc2ae80cf02aa3ba408a8499001e3c6c0b88d870236024401f87f10fea1f343ee81390dba41ec7458d472f3104e60678187040e0824745906501d628acaac83071fe2403c08682a10272095424c906b2aae41c20b7c1bd019d))))) (q (q (q (ReplayFast.packedGroup 6 0x216a03fcc931e6d01d613386b101460fb403a85d9013e322c3d3807f019e216a03fc7a70da601fc20c801d2129027e12e80750da6028c34883ed07063dac79e809f083201fe3d3807e813f061c0e4920d2e8101d61f680a304ba1ac41ad809f0eea0b0c997807507c6137c3d3807310ae01fc28080c8813f0fb4051825d04ce1ac41ad87a703a2027c6458f6b098217ec1a486291b6e0364250826c81b31c8c19283a8813f074405187a707da0974358836d079a0e0c04f8419003a036476b8d8d073e3c84130965727d6197c0aa96a084c33c8476b95871f465a8453187992c2e425204fd37d0c52027c6db40d986b61d2420c801d2cd237e46c680d90fbd074605187a707da1ac43b081d1079a0e0c13083210cb6368437b426183a20f343b087a70d621d241b686fd1bde561c09c810b020a17649be8dcb0832007449c8f2114c65a8476b41d18ec20d6c6458f6b2d0e434a051c3ed0aae07443ae877104ba1d2450c893921a60e0c05181db04ba1ac4906802900c1074636885570eba0974133826307da286405181d12906483411d8d2d051e020c64582610cc9074612e875d0aae5a943b886d107da028c3588749029614cc34a81d081471b443b886b101460182147c1410eba10547b581c903960bc40018291200e1dc414795c71a350a461b296a8851f097c6a482c5069e1d14030845326a21542031c36500c50a1e9db8e7c847f1b24b339658836f0bf40ee823107ee604c9db8e8f28223aa20c9c5c32eca239c44b886d0d46141ca5b90d1307100c60db8030831b48a437797ba82bf3bfc6c9412f80f6079a096c3f5081e2a6a07dc50709ea13bc07d812e822706940a0815e820f1b6408940bd9a42063420e8421201901a65fa8c1480771a6c34784bb09725d0c11f8df30a82114200ec065020d002e00e803b00d2002c39f874100ae0a540a88c6c8017439c46f911d017a2ecc0058c36817b439c47388650b8e1aacbd7843d0aa6164c97f401d8076171c034972b0ee6007405e90e711ce237c474886d21ba1ee49968bb30ab223bc02b40bd8e820a6a00ecac709fe1b240a1801d0e6e164c73c40698d565cac29881b525b655d402b85c90e821dec2e388e711be23a443690dd0f7201a4bfe80bd2e3a2a1205ed32d27462c9a034caef0e9630da01dd72b0076237c86e806928ea06d455c8be92aea172499e8c1480d300ec46f911d21ba5cac3b9812d21ae4c64b868195036602f43a48069051d02f646f911d21ba015c05e8bb315522f748f891c30326453c26b40bda5a202f41438aee825b2ae45f48ba508023054005c5c92ea2458c00583ef032a4b4402b403bae561dcc298803b1cf231f4148845308ae2ae4b9d8ba502a2015c8ac855907b230543ad85c922c616fc02e812d05f6195c239429b8eee015a14ac5c9001500ee390910f0e8a5cac01d927d179d00ee3a480570e8a3e5c8ac86a707b22b84603868b21ae5c3401d8195220231b2148d72b0ee614c463e8cf3291a405caec85bd051e06cc0da82910eee015c93e8ae10ab22f3a148cc1518da01a43538f9700ad0a3e2798e7882df1c6c0b7428787f60fcc5ee4285a2061edc17387090ef909ee53192cf1bd509be201809504de15e213bc577066909c6b1f84d6825b04b4b32417f82fe3bd472c81f11ef109b6aae8f310cc909a624e92f284c30e5406984370c65079e1fa83f90785069e3698314825b04b40f340b1834e0374058425ba7323dac0e9402f8dfe125c31282a52c323b440178620845312d407840bf8db614841148aef04b61a8c3c088df21ba239c44b8c8515a21af48f897fd2bce2b9c54283ef017d096e2e185c715b22ae486b947b032a5ccc5544229800208a42838ac68453015c8ac88e7112e1b6c3d686a32dbe08a212bc3ed001d09561f5800e84532324542412d8e660d940968228800f0b041b2800684870bcc1d8825b00a9083699e8c2483cf1d8c34e41e58e7219b4897954083c7068417f400b8eb614fc00541e18ee223ba0efc15118a107560a88ade82df07540e981cf02de154a0dcc521303500f6351803c831b3484819841f2001060e14d873c82ff38e40f2838882df0294177416b83225692004c0092831054eb9f87a682931b6c9fe41458e920de4228412b9dda3cac2a481e519463a7a07dc57130c25eaa050c68d2ee902261e096e921c901fe03a812b011201fc04380fb1b0a054c09c814881130d7403a80fb0dfe0224095835d00ea36141f186ff10ae0f9c35896572f0e3acc98d86cf2b56028433293e1092e0b62044c089010205141c5412b829604aa0a2c05504ae0e1a095c0fb0a0a0d7403a8d8522c21bfc3a4877522b60e2c0c88055291217ca07dc14b06ba04acbe84075828a01d407d885c828b5914087948310b6051203ac75d06ba1d243ba807508a105563d38a6282a745841cb817f267d05160a2933e81f7127c1ae814b22b60644be882a900aa042c08880fa82730f2c1e68054826f078c0f041258d56218a03dc07b091a3edc16382cb06ce3292090c14b0d5e115c9148e4d04c21bbcbbb8060823f1a8c25686bf0f56141c2b897cd09ea13bc2f185e7053603bc24183ac822f14c43c941158db635aa089c2cb06620ca41994109a6323b32083c1132daa2aaa07fc73306dd03ee16197412dca03d207cc4891ee1008e3b8802281eb) (ReplayFast.packedGroup 6 0x239429287070a5e14b44328831185a5ebcafa819f087a4e7c9b08057077a029206dc11f0f5a1abc0378ad10b86307c1528b33082e12b43688771018a5bdc90b834901b65dfcb3b84f90432091c3c68cb107d214941b38e33028e5702152c177177e0fc44e188c703fe015c0d4c6ab1886444c14b406f82ee2efc037845d187d01be08f87ad0da2307c1188323052e12d4357806e823f095c08f8c3f183e5c1456882310646435c14b411f89f2015c5138a2503522b4460f82a70b8621a444d88bd0efa237c8e2811f2df60f620d4c177177e0d4c9c5819b07e6275c2e292fb105a0a5c3538279188505de1f596e5054a05dc61f85c30baa1e9c8644177854a30fc0d491832c8605da152d833036a0a9446f90dd189a5ff49d18b32855b0adc1ff86cb2405013e1ec86a3009d0a9e3db91a124fa0bb46218c3f260244ac14b42a5ac8613e487382cd052d05de27c85c302ee237c3be4177989a170c8e290dd2242307a052ca27144a0dcc1ba80a5002608cc0bb85e4814b09341278c430d62181c2028745014a1842150c71108dd0a6e05f83d8852b3f14552909284fb1ddc2ab85d8829f01ac271412d81122e9c13e8a9b030604b43bb82972cba23c43db814f24fa2e7a0a7c183025a1ddc14b814f17460a541d2412d84fa2a6c0448ba7025a4cf45cc412d84fa2a6c1188b4501122e9c09688f9109610941e08ba484fb02245d3827d0e9a2e9213ec089174e09f43c288f10f6e49f45cf8ba504fa02245d3878511e622240c1814f17460a6c3bb83a5052e0a5631a8657052a135a14dc183168a5cac8728296852b02245d38cbb17310a3e05b830884fb02245d386c9173109c63a688e511e643c4aa0426787da09820c1c1831739097627888f0830702245d3813b1731053e0448ba7174a1d3439c86bd0d4652f2044c75d01122e62098c5c3248a226c8d087b7095102265d28183052e165c0988a9b0462053c12e889d0bd213ec6998267168a117c0448b9f06725be2133cba503060a5c0f58b9d0a661dc44ee425d83060a5c5d2814f03d62e7444490e51bda2d120a7c183052e2e940f58b9d0ee2135c0a783c1193e2d120a7c183052e2e942cb8a55173e11940988a9b04621d4439c89a10ed61db446788cd11ae18d43218645105e217c3dc85650ad217a438a852b029e14241d287c506ea2d12122c8c905fd060e5d28245173a04c454d85c3046214c40c182ff07ee155c39c8b4507825c020c1c2fd048a2e7412e8131153614c45cc85570462170c39c899f13422d141e0877d11ca237c47488eb111247143dc884b246649142f3842b0e1a167424585090306207212ec739048a2e740988a9b25462e62122c131048a2e8c01595d8848b1d6c0988a9b0b9208c436894b107de2e9429c87710b7e27745a283c1084a21243db927d173e14fc3a28244826304c46848b9c826304c414b8b99174a07ae2e185272466223c43e83e127c6199c72141318b9e04c436896f082632e9439c8ba3173207ac098829683d71ce4b6c819305fd00ae36d84b50d1e097401581e303d62e6212ec6db0d1e07ac54e402b896a09740158b9883d7099c0f5402b8db630ac25a8d3304ba171c1388ba9005642d42cb8bb284e31b6c34782678f5a476212ec4bb05fa039c36d8c2b096a34cc0f580cd0b923a7a0f5cc2b096a34cc25d81eb052e2a7c2e381a103c603340738e9c83d712d469984b9094a07ac17f81e3174a183413841eb985612d469981eb017e14dc54d41eb89760bf407380cd0f5a3a8204ec7a7013a095c5c2409d813a05be1f58260813b1d045e4809d056619c433b82b7167605bc62f915911ce239444b888918c20f04b4f8c5b2d7e118c56d416f8db62f2404e82b7167619c41a9874118c20f04aa088e511be23ac418911d1096484c1ba824d080a0314600816f07ae13f4224842482df2f2404e82b716763184338954111ca20c4909824d080a0d2415986b105e607340e3874107820d4c1ba81330da60db41f783d32efe124413e917102dd02765e4809d106620fc473954322b22cec62f8c61242643a4126825d180102765e483530e82225c133824d051e317c35191591a32239446f8831223a29441bb954321fe0efc08c8b3b07de0fcc15f81eb18b6578c04e83a2851f22b4147954321fe2cec1f786d306925dfc13596bd0bda30a436296b718023184beb874f0c350a3e1a98741051d099e5e483530e82099c87f828f907a4824475877b24fa1aac62a8c0104db20c413c4267912e2f241f783f116760afc1338c5f03d6316c2f6826c83d71a8c0f591fc84db456446f86a3057e1d0435d95e3094a30a4b5b8c01018a294c19c837d09f61382133cb3b080a5dfc06296bd185230042f686c52d6d0976062840483d71afc6144059866a01620e4cf571e6e07ac756405984ba072c0c385a5203e052c1e781c92b4a58dcac4826300b21e9c97a973f19ba34b41a485ae80b3061cad281cb04c658dc0de8db307fa564402c86b10045098e3d6800e84bb072c12e82618f4e003a12ec4152b1108a6b0182f12f0e535cbb684a10a05074634481d882ab2ed40aa86bf0db6170c28385c717922e9c1148bd1114210f430f4155976a1a8c39c976511ce219444b96832f562f4431a9229174e263406cc43d2f39033e251819100a903260b28f3281470d9408e409f8412)) (q (ReplayFast.packedGroup 6 0x7965af80f1170d0226c1985330aae022454a81e504ca2adc29b83d884cb03c41458ade811360cc299855704ca2ec45a88231064602240788bcd0517117c1ec426584620994139c2730a66155c19187ad1192003c57e8b1b08c6435c1dd81c1147d09ce17d8b2484cb14cc2ab823b16da0f741ec423b8646200c0ca90d707b250dc5af4229919e1edc11490e7182508a646690dd119e1edc88d90e717cd07b63d4800f00662d04aa181ec84170a641e482b7103907c610593a3168107b61f68b94818339fc45b80c0831f1adc2708e7309c503c60788175a222097c1458e4c81e30504888825f00d603c20b5d0e507b1054e1619196823f39a472a8e2f1ba2396472f8175023d04e64db8294823f00d467f95330f9e6132004c7c3001100460088ebb1a3e348c6068cc481df0a34077830525b1043e0078bef1662574461e82e924120fb41f58b792a862ef2086c50707ca22fc471410196b22fe422f8bfe819f49f48ac8b8a8143298caa58136813f1bdc24c980c80ff3d5c0f68f368097425475681f11e6d01060258041093e01fca01809f0f5a1e9c37596ec813f010445b8041093e043c0c78055055204441a5809f039a3ac204fc055055208a2025d4850083028402583ed0081012e4a180a1019e01fcb81809f0776063c11c81010c9e0f3c7e686ff0ec60aa41518e330a423f840c7859304c2073402f81cb1fb20f64206931504ca012cb0f877b171a23943a7935c8203033c11c85a10271033e7e783ed04c2028403f96fd0eba51541018fcf019e0d6c14f40cf80b238047e740a180fe063c3d687a7023e1b4411d96ed00b23f3ca0192f506b61d74b788203040e0ee41f6921719960d7a04fc0bd013e01fcbe1920f0562033c080816b04e6569c47786df1b1a028411c801c813f05ac13995a711de1a1434686fc80ff043419a805926a23f3c04f8d9703ba0db40a9807e821b0c6c041808129f20924086431b86520c9c1f783bb031e164c115823b082a1e9c13081cd00be0fb432783cf05523ac418d43298ebe0c9c1ca967f0c6218b413084950ade1a043468691039a0514a7c808a864f157425195a7017a0e5c1b6813911de01040868d011ed207746d38ce286370f645c687390e9e109446c876a821b04343a48a4b07220e641ca9351291217d42f881170d1a1a64add43198f5a001218bc2a91acd02f6158811f019d000e0ed800301790c06355867b239d0bee3d688c883e70fb40f942f38b9214ecaba81bd038a2232142c6a3197a263213ec27d03ca0a1455f85c30efa237c1b182f307be2b22142d73b03c909f60f2873f0e822b041f38a8c83cb0bec5648771153a0c0455e8ac70eba079453c96770ba614cc13e8a8d21ca117c4678ac10f6e4c048748aac83cb2af43a88739124a24841f88317151a2774292853303ca2afc2e9835706b2170c1748cc919620a14425819f0962233c0a58b5700263b8a18bc3f109ed0c0654e830105f62b241f88a7907de5c8455f82e9106a147c467877111de2a343a088c9158e1eb4909824d062e32c4386873d0c6a3e54ae48e4a862f2a7417d8ac90ee20c041f88a7911921eb4252860686030bec5648a9d0ee20c043a0835306320c5c55f43198b924c64aba8aad032a171c97c431792ca212456383c108460ce42e182e9138620d453c921312c2232415f824d27ea5d143d6431586a60f0496884252ab60dd217dca9d07ea00cc55f82fb0ee60294180c8ef15190bee3c18abd0bb21d5498c8789155a23c43558c7685e7437488e91f12ffa60045618a791a062a72178c51f006623c45ec40af8a3e02ba032c065084a2f4c4248aa912ca015a177c6ab0b8e119a175c8eb11f2441a174c89511d60bb2170c6d124b61bf41f791ea846b08d428885e685b31dfc475884b11ca22241e0873d21c61094197848f0c9a08d43f542d187ea0292165c74d0e721aac89488e90f72237c86e88e51112171c98891d70b2e4c4a153c3f12e3d0a962e38fda848f052c3a4853319e6520450c87770b49082e2768bda83e71dc43a4875d14321a541c941d1810a155a038c53d00d601c2042c0c5010a052c0e88060837321a4277845b15d106de2e191a10f6e5f7491941a9819a06da0bbc20b0f9d047ea4489030f4d036e5d090e880f349f497180788187285487340a592ca23c490091ff220d01ce3d6825480df01cc02b80a507b2456446f90dd223a01bc626817730022efa052c177177e01bc626805709f20294c018c42814b05dc5df806f189a029414b86ab10322cccb649807188d02960378c4d02ee2efc1fa8177177e01bc626835327e21d4cbde8c4680e701bc6268177177e0fb400787ad00e62ccc40c86a7035101ce0bb8bbf00de31341fa83ed2f8e4df462180c31b2a311c1ad8a191f2a3edc454936e80df01bc90488eb24fa310c06d815109f101be05287ad00de06543b88177177e047cb4b80571666155cb2780730c0d047e05287ad00de06540bb8bbf2a864b4459983ef07e659dc90b821315a1036e93e90e70efa310c14b85c3260230fa052c06f02ee2efc4648b33032a5a5c90488eb014a1b4442088052dfe2b4411881f3183d02960dc83d880df01bc56880a51a1230fa052c11f0f5a05dc5df8771144e28942d385c3183e1514153889b054a2ccc06d82970d560c8c624939b293608cc11a859311ce) (q (ReplayFast.packedGroup 6 0x30636d80c0813f1b6c0c7400d813e0032170c2e100190c6636d831886f3572400640d581aa0032027c6db009d06360c6800c80eb01d40064031806200321bbc3b70019057e36d815e84d31b6c134402f805e00321b7cec700190486090800c8047008c006436b8db6318a1b1c6db096503d636d80f486c35d1400640078db6001a1afc6db0a41026604c800c86bb101400643598db62e420d3c1a700190d5e5e5800c869f1b6c732434b9b0a00321a4ceb100190d1eba0800c868b574c00643339b660032198cd3f00190cae36d8a0e8653357400643278db630aa190c85700190c6ea95800c862f210c0064313943a0032182c57d00190bee190800c85df141400642ebacae0032167c6db28b90b1e67b800c856b5dec00642b18db624ba156c8150019094e129800c855345fc00642a788da0032151c86f00190a7e314800c8537278c00642958d1600320b0c16100190a4eba7800c851b5b24006428bade60032141d6f7001909ce31d800c84d7181c0064265abe60032131d60d0019097636d93fe84ab1b6c9d2423f8db646ba11dd217001908be8ee800c84531b6c908420d8cae0032105c6f1001907de377800c83e31b4c00641ed8da200320f2c6b10019077e357800c83ab0d2400641898dea00320c1c517001905ae28a800c82a71bf400641318df60032097c6f90019049639c874100ad043e1e383bf00ad042635185071b9d041e00686c1053609f439c8507067e0df207fc5c7024903c629f8108800f1ad40034027858e009a069c771020d022639480fe80e7062418b405183ba38f201bce9103ed004e01b8012804f009cba1400d8112034c039805101e20fdc0068bdb05f60bfa006c05103ba0fdc069807330662d040f895dd0382014400687a90b864ad2078c0d300e603c45a89833172903c6069807301e22f6c3d4825481e31d0408788eb109623a43dc80d300a203c42ae812f0462491421284270bce0efc1de83c101fa122cc1989b9137a4e7a097c5c30019043e00685c30ef903c6c19874100a200344dc89bd177a170c28f8231026233ec9af88491136109421385e70b2a166446f83bd01fa4714be6887681a7014422e800c81130fb4131407380a200341fd939100a201cc00685a70e3e060c0788bcd047e2ec2028c0510112034c06bc5cf2e7d034e0698051011200340878b9501ae23c48c387b72fce0792087c00d00a202241ec80d30b86059416787390f5215740878bdb06a64d7c47288df1062447490981ed0782093403d8375171a38f4a828f1518d653dc96e8fe0821f00342e183d90e721d34879825d01af00342e182cf0b4e035c8f8812f1719034e028853106da1ea4044855d02ca227c15a40af8ec630ba044c00d0b86014429882e9241202241f780af15da10242ab841309d50226006827d02762bb43ad82e9241214c42ab8a9530662a9caa18a830f5a2fba028c051159e003467d8ab701e22b7c353873f297209f2028c05107b202242cb800d255a1d4429387390b8612dc658851f14122814337889b119e34ec2bd40898f5a1d7420a810e80a31ea400685a70b86222a006c00d00a25cac04487ad2e610226044973b01a605ac5ed815308c505ae1fd823105d6212c212815387820f62069c777172a2d4463f842911be0a2c0f240898eee2a540448aed01a64ae41ec8adf0d4e2b14aeb40d3954e13b405240898eee2a542e4967730664c645418aa7054e2ada028c00d0ec601cc5e280510112317c20a85cf2e5101460068073178a2b5c1f9853100a223c40698557041a317a069c073178a0fcc028884917021d0406988e511be20c488e83d92a860fcc1e09213062a144c21182930fd208bc4148344811308a446f90dd055a2cdc03d91f118ad00360448c3d04522394444816b011200340ca822911be447461e83d90f5a07545e2969702a6232459b41d58452239444487392f9e248a0a9d73318bd034e93e877b18a21aac0ea400d8112054cc198bc50452034c3db80890452237c88e88491136233c00640518f6e259493e81df170100360448ad7046230f451a8a3707e610942138339001a2ff41ec859721ca17a4bd28b80801b0a6435585c705de23840289311091603f400688370415034e46f911d11ce208447281530eba30f420a8c2530662f1411d85350092315c36a963f01a62cdc13582830d9a0b9c15b83f10626018438480c7060257545fe423b91ca22242ab816b82d62e020a9cc3d18be08a446f90dd223a5974c008ad702a62f12114d27d225631440eac0f117f9022604481d5159e08a486b82970b8e4e6c47487b90e963072114c19503aa2b3c2998231036a2ef4b998c4b0aae307411d827283ab06ac29990d723521ea428c8c1d240e0a5a044c0891a125fac07a83d90a4208a41f690e5172a2d7c6418b6c81130224b9d81d517b6099463597d524fa2394444828d172a0d6c6f6814b18e213541ec428da4fa237c88e8aed07e65cf49688b41032a59341ec950518e1099657683f314d229940788c130d5605445ca874106a65cf47cb896525f62d0447288df1092233c0ca8197033220c488e964d07aa0f645c982b907822d5c1b5801306e907562768265154e24c454a8ded15ca36540ea4265acba23c43db927d0516099486b80f1032a5ccc5e6428ba1d20f62132c7b724fa2e8c602893102a2) (ReplayFast.packedGroup 6 0x2a82070c02500ca2aac0428a891552032cb8690f71542239446f8889238a1cf4386923304f9034e0618635004a0194555808515122aa409686ab088e22d438687510b262a7c13e949b05e62a82061c02505fe0194555808515122aa41e08125017e030c47388e511d621b441888891096439454f8117154617aca8284d7153a5b84366845b01a604b4b5b82ab06060c2c21140d3804a01945558aa9010a2a2406188e5106204941e080bf1112439454f81171546541426b96e108b62a7435385eb11be4714473886d05fe2464065970d154248cc25696b526da1c3438a85ad06160b62065c5c32e1a2a82061c025155249f487b8aa3245215fa032c085004a2a2455482711112345431a874d21c61e0c1e080bf0f4e0a7c17f8065083231a411585dd248d02fe77c800f07d602140128a8922b2237c86e80bf15562aa4433827c817f3be404280251512456447388970d46232417f833f0ae209f2042c02503622aa439c808515561e9c1ad80bf153e0b2ca5f812d04e22a84bc88889029637b455184d509ad02fe0d880250eee23bc55085c31b8902160d8802515520784042954111d21ee446f91c511ca222443e8739004a06c448b8a9f0ea2248c8f48597078a155c29285331542170c9f1916b09064c442bd802d0acd02160d880250d4e1aac5519113025900f60f182ff0d0604b2012c03d0f4e00f477c877103ca07b40618557004a00a61f68084804b02fc0128ad90e7200a453e8ab1060209f2014c0c30aae07943b8802503aa09ac0148439050612f2061c0bf004a00f456c877115223c740618a7d0826094c1ab8ad506ee54143a7863515a6111c0c68ab081870fc44e1963b1e2e428c353824d22222b4a05fc5c30a3e0ba446788352412032c061827d095a151405f890b14e61d049af8cb111be1c34297852d238a4d8c0cf810703ca2a141e0921321c61cf41ba824d0b3a18d400997e9049e29fa05fc0cb024a00f405f878f0f22009c15f827d0a8a12b406580c305d2482428f88cf0b861dc43be8cb111be149438691c526c6041c0ea835704760ddc9fa863506ba11040f2802704fa1d743b880d301c2568c4818d730ca213fc545873d1571041e256851f117a226c43485c30d462e6c11a86bf0212035611980fa819700f405f82e924121e441ad83ed0aae149477c816104fa032c2a282e6819709f406a949b0d4e29fa05fc03d2cee02fc1ad85570a4a030c13e949b0d4e1a8c0b08a7e81870ba490480c2817f0ba490480bf01870b9c2a2827c817f00f413e8ef92cee29cc3a0890b03da433c54283ef017d00f6061800f004a0fb401e974b07de032c5488acb09ee2b62065c0c3004a00f4ba583ef1192032c0838a7b09ee2a12083c3ef08f5032e0618025007a003c1f688c90eba29cc06586a3118e09f2065c5d3045d00f600783ed018609f4464875d0ee20094092803d03ca09940f68a4907de016c065854505d202fc90482e71509032e5488a7d06a6550c4e1963b107a428c353883104f22b4a05fc5c3095a15149a9851f05d232c40cf819d109220d4904852d07aa0b9c15c890914e61ebc3f18314807b09f428386bf017e041c01e8a7d0c6a18fc6ad970f1501030e012825701860dec56d40c387ea00cc0528a9080770fd4363402587a2050c01d915911be4474aa180250186007454386c7017d030e01d8025028609f48ac88e7112e1eac16886351f2a0c7a012c03b004a3be44644025828600ec8ac88df223a550c4728831197223ac42588e7112e219435183530e82242c06592fb21fe065433b867d066e009486b8a76804b1a8c2e3850b2f26030c26584cd06860092065d15911be4474aa188e51062239c44b86a306a61d0413e85712f56106c31a8a51049a032c53b85c7050a10f43a1962714fd032e19c837f0d5100ee0a1824703da00ec14a83ef07e252c45428a7b04fa14dc22f8a77019629fa14ac03b0eba1dcc14a85330622171c53b963b0d4e2acc3a28ab908a213dc05185c9052d0c464b288cf06a61d041b689c325f20654aba85c9062d00ee3ae841303aa00ea14ac1ed04e5091e0a183530e820f441238295155e00740ca82d125f61a9cbc88ae2848f050c1e88247003a25944788311238609f2188cabb2e3e2a1a123c74104fa0b4455d86ab21ce171c47388e510ca20c487c80b306ba09349098aee8287050c123838907162a2c2e3831100ad0e2e54c8295155e29cc0ca8c448713015c0f6827d04e62a2c06d853714e65cdc547427386fe09ca123c3ed048d0c4654c874d07121e1a0a1c1430b8e0004489890f1516118486b8a73032a1a0cb998a988287313c47381430ce61af436083908287313c473889710421a8c0a196df062213ec28593351239050e1c581430e7202fa1c5cc4f11ce225c35183ef07ea0004539838b057e17b48fe8a928287313c46f911d11ce1c4c0a1819507ae1c3cb8c83908287313c4738143190a0e46000838b94e62a643418a8b04fa3dec23741438002050a1b0cef9001d050e5398a8f2e6e51cc54c827d02862a2a012c48900490c5e5398a8521ca29ea098c7391245045e1bc8745049a045c1a8837280770afc3b9826b03e20c5c0f2835702624fd44ef803b08820d821c4c6c904f90e1e218918887070cb40308141080e15421bdc5a70b86175c864418f8db64f02083c6db020d)))) (q (q (ReplayFast.packedGroup 6 0x18c0f6877111de174c867406787b6155a031c02500b2019c0368025046207b43b8811703ca0bfc52483f700e22d2c5d583c1019a018c4a18e5c80e300941fb82310b860ba44258425078242440d48b4680db019c012805903da045c5e38bb305fe433c2e181a880cf009402c81ed0ee2045c14d81a1025a1d7486785d300bb075415f835701320fa403886a906ee181402e836702c6048a031c2871ef101660108ef930661a8caa088eb109608c45f8824480a72bd4118832300762bca027c4fb266a3dea004c77d11d223ac3dc884b0011011e01685e2804703ec9b1402180360094c198021178e2ecc1af92a28043006c01280210b86066c05f402180461d6c00d80250d46309c35f8507008e3bac00080571f2e09447a788e7167218d444b86d9245215c462983390042316415f80e30d51011e00d80250462013a011c01b0ba602ea00dc01b0046316461380d700de043431a863718a648a45ff80d901fd008e00d983300465b6402985c3008d014e029859300ab1a8c2e181b70a0e5eb2029c4ad2db22c8c2e786a3036e141c0dc4023b066170c77c80231192011a011c6a30045011e5068bb314220c3c593402fafc633ec5f44023afc601ba00dc41506c500463d38ef900050036092877c801308c499d82e080071d7400187710a661d1422880091a1200343a2853304820d9c1b281b30b6602dc1c182bd24fe3722006c0030ee214cc3a280a308a100263b8853300061d1422885c90145000e0f6827303da0a0400485cd004a000c006801b00461dc42d9802f04d607940d781b308d60c4c22682c11fde1724981853300b2584c008879105d624ac18e9399046200da008c1af0b9a00942e481ed0f3607dc12c80112a7e2cfca9b81691186014c6018095038e011c0f4830718ca3eac606881c802307dc12c84030af2037c13785df0b4a02f40b480550836004202cc1e503da098c09796e11256146c3c893990102240c2d74023801207b4001800d003616cc3b88023005f0b9450381da8047002400185530b9214cc19a88a3001a006caa5840d0b66008c93f843b0b4a06441d983b50f2200ba02ac1ed02fe1e441754023816e079416080228037173401285c903da435cac881d30d0e12e49fa8faf0626154c1828335203e384428d903506dd003600485cd0b92000c14081ed26a247242a9800d1286006c68283b28037435cac886870972523465f8312801b000c00485c90b9a07b49a885530a661e4400d90d72b221a1c25c8ec50019006e0e080c30013000c29993191a1255d48ed853f001207040df801b2f524d3200dc61d200d00260f682810f4255d40d7853f023a476c6849319000614cc02c806708b21394c119677259e103434d83a704960614b3285a1072e1a1c00481c705be2934121400989ca39c4b32855d030a168411e80551bc2018c33282fb01d2374c004811f1f4a006c03687c310a21f3cc2d8c751bea0be46fb401b9aaa043c8218f7d1f0a3d8400d8df10992185458c4009801205cc0bc8ece80133784738800900ee431c30580831fea3a5c077901c810754cc2108fe280ef412482b95331fd500266e98de100123b3c03b80831ee23b6a03bc4211bbd00266e98e7100ee00242108e088013020c0048d7a8107108479a4077a08601dc07c8f7108fa412a03bce0f1c2654cc7014067a69a14ec5a74055acca16840c2806300a901660f682810f4208bc8ed869b0d0e3424012811d2aea000c02c81c700ce01dca7c94f7011603c203bc4d923b61a6c343853f08ee3a04148964905ea11cc23c81890416189c14e80770bbe04aa03bcdd71c7e3eec6fd82171109019e20992ce80b300940ed93f51269000e02c8d09028e009403b81c3038a019c08e85c92a7e000a033c1ed00b201dc0e28771010652c42e480ad00ce2232056c5330ee2241c2a6867e810714cc02c8077038a34247b580830b6e070c0128003815a034c4b48002815b14cc02c8077038a34247b58083018616da041cd09004a07b42d987a1126a4aec6518a611eba020c0408329086a199203bcd09028201640f687712b2255d41848687097617247b580770f22058203bc02500ee039c05689de82c33dac012877121aa057634380ad029d016614081ed030e06f486b8d092b2255d49068687097217241898f6b00b2350c906948312860c843c883b280ff1e9c012807f2129053e930832081431e9c05041439ffe42541868eac822f0b0c1f5963502dd021e3b18531010e168c0a3815d0aa60e1c9a640a7814e476c0dd4107818a0bdc04682c1058a50c40a0832d03b2076c0d29484807703841668107169a015c01d8b8b1df2263c4c5846111922bea083c6a100ae191c39c80c5020e4ba42ff843d049a0da47ac84fb06721b9445e87b70ef5041e3508d7881c70e3c1b540e1818a1adc0ba911108ae050412f814e81a73a1c71d8e5b1ded032e84a81ef1d59030e3c8800e817f038c627408597562c844fb89f908c1019609689cd13a211845894025804a05bcc198025804a021454f80651556030c17e8aa9007a2a840f5827c810b00940328aab0186068409682fd017e07b43b8808515122aa41e0812504fa032c87b88e511be20c48e2803d057e2a8491980e10e2a18d41b98377049a14741ae40c3804a2aa40428a89018618d406980e1153e117c1f08aa32602) (ReplayFast.packedGroup 6 0x16aa008c0d70011001e00380112e7604b2003c01b000e60d40168035005e009201ac01b000e0044096823107ee2c749d195dd03821e9c7e2402d8036001c01688eb109623a43dc88df238a3004008812d13d627bc0178025248a08c421384250bce0a640be80fd091600dc01a8b6307824e7a01bd0ef22d500be0088058805b006c003935f24fa00bc5b140118036001c60a802d004a00d40088b62806b006c133402d8036001c60a802d07e200d414b84f704ce2d8a01ac007003600b401a972b180100d600d8261000e0fc42e189c3006900b600d8007005a2c72017c151181100b600d8007182a1044130802d052e00bc60081ab07da56445f5964d16c6129434d868f181e43941c688d4806b0fb45b1402f8036001c60a802d052e1ce425b8bea805b006c3d38007182a104403d8c0f09362fac3629835180212b446e851f10d20a8a00dc009003607b4016802f00b6170c00d803517d25f3444988e902a2003201ac51f119e226c2e1873921ee1d442cb931111be178c8e297cd006d00be0168009003607b40018be117fe105406b8297005e235446791030f6e5504337811702a204b45ac9543162e0a3415f838d17f500be06b82970006439401a402d8012006c001802d18162fe45ff95410e7e105406b88e5052e21f444481010ea2165c491855707761494b758f18805b00242e1802d180e2f8c87b84ad01ae237c14b91c523f500b6004801b03da00b414b91b72db20174096402da4fa23a43dc88df238a239443e86a70c02170c017916b0ea2165c016803c80bb49f447487b911be4474472888910fa1a9c30085c3001201745f48b1323460fc44e197a301ae2d541a8870f052e052c2638597005b4c44325864d0af600b48f1405d8e7e002400d81ed096e016eb77829680370024c19812d0d46006c03296d9069e105c14b8be10b86149c3bf851f11ca237c45e91c523f619d402d800116a9016e351874106a6591c4fe8be48037342400d805d303623a43dc88df223a4714472883111ce225c43681dd306604b400086bf0d46016c65c954306a62c5c3018109095a4d8c11a80d480bb60cc09687410002016e57982a512ee25d4187401b8d460d3c00d87070e820004a4d8b588037606c47288892db20a5c1a784b700022d64872801a800f045c003403582a22d62003c12d07ea04b4052800700b62d7401a8d9516b500d602d812d006a0a5c3b180a500ae4e8447887b70e8a015c3a68125001a4fc47ed83510d39016e3a4812d014a00d414b878300b623bc0a587a719c6018c0fc8d0102c654dc9a54007825a029401a82970f060174003877711de052c3d385d700c707740b28224800f00d414b8531025a02943c18057274223d444b8b5500c6605c3d58507291e3224ad686351b6a2d6c7ed979d0e8a001c22984a7051d018e09680a5006a0a5c02b93a111e21edc3c182a7010e0bec3d3829324fa2d6a02ec783006a0a5c09680a500b62d54052813b220234445ac405b91de1e9c6e54035825a029401a8b550f0604b43aa878911e6222402d4035825a5df447988890f0600d402dc14b00d21ce449183bb07da322a01ac275006a04b4052977d11e21edc479888916b2015c09291e90c6a02943c187a704c2440493e819516b656447f082dd056900d6bbe88f10f6e1a8c000803480b3461409640539bc601446f3404f8ee21b642c2403d8b2e376a01bc9cd13a23392015c02b083100d6092877a805707c40ea82d70475009e3a8852925c65502007c3c116910026004877111de0d6c000814b07da01d4be8400980560024007802507e608c4013812508ba00d402b8b6715f2200c01b819903be038401e8b7d078a0cec934403d818a0adc366898701c22df435387bd0446129425584e3101210f442c4035804a11741f9846312ca0f044348b39184e4d5cb1d8bff0d4e03846294027804a08c401581ed001e00241f9877108ba1d7420996770ba600d40138037078225947758c271a1a2ffa01bcb6706462d62013d6770ba607b420980270eba1dc402e4035804e009422e823108c62d9c191805d16b100ae0078009004a3be401088c9024a279c02980118782118a007c0090502009411880030022003c75f802507e61dc43cf85c9005614cc01b95ad02be3ef48458943038207340e597f70f2e4144ac88f511c4a3b7c2a98745021e1a1c0cb8035026a4c0c134841314921fa485490bf19e2349a01bc4b521ae4cd406286b7056207040e2811504b600da015c0111f7e08a44a190b7266a415402783c11b15002600480030002000cc19802b00221dc4007803d1d7e0bf419f8319065645dc0a4818f04aa0b9416e82e3266a375c02d919f0daa34c411f90511fba3ef485b83851d4e42fc01c8ed880131dc4012805903da018c033812508121d7420982ff03ca292400488490f6e147c93e90e7178203840964009804a08c420483ef084a0ebc1f780250462109c19e833b084a043c09281e50812170c28f800d0012226c46f94110bca179c8e2848b00da0f044e289c117665f349cf406da37e2d1a033c0630812018c012823100b207b43b8806d11de019c5d58323025a052c0ef81f280cf170c28f90f71136237c98891c500ce2ea2036c3ef0ee22f1c5d9841311de170c174851f05fe01bc403886911360334bb985e50abe07d2031c02500b2)) (q (ReplayFast.packedGroup 6 0xd639c801100461dec47288890002000c5958923004f0eec7364023800207b43b8869f0d56001c010c3ed03a1004e0f0801180220494009802300420d4c0138035007a170c25b8527001a19e43ab8c30807b0d4c00080031672016c1f89543138620f41368eea806b0d4c000800300be439446791030f6e20bcaa190f704f2180a013c001000600240138c17006a170c1a64027800201bc0018027165630ec1809505000e038461c4027800201bc2568cb10a3e0ba438688cf106a482439e92132a8618d41268b2f06f254145964021804600040928003004e2bdc5b98b650b860c04010803c804f000402b80230026000c3a88597004e2bd44bd8b6716d6170c28f852707c2332443d889b0ace190c32280472621009e00080570006013c00380130b2e049425b8b7f00f203845be40238002008c02b800903ba0bf400981250006013400382a50d56439c473886510da013c5bb802716c9013e67d853716cd008e0098001024a000c0118009009a001c67d90e711ce2394436888921ca31643308c2680470d4c000800300de0f0400480230d4e541493e8c3b1836239c472804d0b86526c43288311112001c38697af0e861cf2011c00100de00241e0846305fa000c02680070d56171c87388e711ca237c432886d106222248e29213049a008c61d8c17004f1b146af928280470d4c2e3800100de0f04355832f1bfa4aa4935819d0e7a438c29686350b3a0de46208a1f1832008cb66401380aa01640008003004e004c5958b7318720fc46334013804e01740048059024a170c87b88e511be20c444491c5223a00f41e083532426550c1ba9363006a255c5968119033e48cc127870d0a5a438c2ce8012807b2d9457b81ff16e9009e02e875900020494013851f0079009e02c805d00be165c000800316ce2df429b86a7000e009c31a804e80bf165c3a880010006117c87188cf2342440c3db954305da2cd202ec05900020494001805700de0d4c02a805b05d212dc9049543164d016e6298b390d4e06b202cc75900021d1402140558002094a027c75900020d140628032809300040f696fd0aae0484024800710d61982026c27f0002077c46d80b1055e01840894043841a0b1c9818344807b165c3a8887b119e4f8c3b3845b0c6a0d1201dc54b00170da4005403985f6023201bc16b17ed00ce981833102d60da2016c0c50dcd006620a80088017130c0034001800200cc00c802500160fec0164033800e0064012800b07f6171c081402d94da1d0401d400b8002002a011c2b90576004a005c0190012045cc0b80f50032002c1bd809c8017002c00395ad1071002e35b80c501c200ec99a90d706fe01141ac82cf019e071417a88e500160934418921302a900860708006803300041af981b11ce225c00c86bf006e1a8c0108023006600b45364023b036237c86e918523e2447486e980109ad00861af8019004200dc0ee8023013900ce15f96be8047606c46f91c511ca20c447388970d4615c43d5949b0b8601540848d5b06860d0438a852f0046123c210804d2f72001c1ba803a803300dc0108019013a1af435180330072606c473889722de10445d583f511da46d415991fd184500e63a0800116cd00ce0168001159a2d9a016d18503cd0066351802d0b861dfc4738897007200cc360833f2f26006201cd16f0d46170c3bf88e7112e0afc01c86bd2d7e0bc201cc021005a2ed2019d18505fd006600c8006805b0004010802d00662dc2016c02122b20d4c46f911d05ce00b40198b28805b00848ac88e511121d040198c3721ca0f04b4f8c2100f630ca010c0010d46077401e8007005a1afc283804f11ce239446f886d112e20c48e285712dbe0ce41a180210b8648cc08484ad0b5a1c54119842109ea03ec06380f7007225841b889408043000401e800706c2013c01686b7018a3afc0218020809f456401d40438b9e5b643ad86a311ce225c2b8833900b10086010802d0a0e1afc01e8007000260cc01b86a316e62edc3a0915908ea0df44738b2b067221b40278961094a10ca010c001007a001c01b803b22b2239444490e5004100b60169833007a001c01b804280b35bbc20a8e8302ca022434886d50772332c17a40438032021201ec0bb0a161a8c2e3877f11ce225cb6f886d10ca00dc0ee85cf0af63be401082270b2e00f458f982b183500f687c88c5088900debf580370a16001a01bcd09302e5fac0d5802f2b220c9c85d402f8b8e001a016c6d91df25bfa011c50b054248ca00dceef019500661b08117000200ec06286b70b860d5447388970e82038425f86a300320bfc0c996df008613ec31a82db06d2006c5d68455001218dc06b8fed09ad0066000803b018a170c1aa88e51062237c88e91c511ce225c43684bf0d4611741a98cb90032006c011802d005d008e01286a30b8619dc33e91fb006a042402a871702f6008a01ac0d7163d00be2e1800100760d5446f911d21fe0fbc22e80250d4600648e280c5097e006c017943b262a5bb425285a923f61c441648b1e805f000401d835511ca20c43a0825d0d5209344389267026603044d8402d818a000401d82b30d3650c416990ff013e04542a183ef079e203a00dc8df238a239c35185c30b4e605c51d8e291b82024c05c87cf0fe643242e8805f21820dec2ae81dd019205c401f8d990a5e) (q (ReplayFast.packedGroup 6 0x1e9c71e8eca8027000c005800d00121e9c00085cb035614ccbf58d070972006c7d78ec505de5e5c19040118006002c007800d001207743d395111d81002e007800d0012002c00187a71f8a07740098dff0022071400a8f411f0e046c0488a590fe21f343fe81a30b8202e2009c1cf0021002e001800b039e0982005c003002e003400487a703ae004c00a800b0aba006400e400b80061e9c0048017001a075c00a8013001600760ab821d0046367200ac0011ed201cc7b383488017000c0098017001e1e9c000854b0316002c24f814105f6001400a8e511bb208b4518985e802b127c082850f002a54b4016806a8027000c00b8009001a003c0a680c7043e1e9c009855d0032056c7aa85dd1ea50066c38803a8027000c3d3800f002e006400481dd002500660b68e291bd2177411697991c4e1fc42e08dd50a96204c71095bd1c3d004e0768012802f000c0e282608027023c0b680b50f9e1fcc0ac400f8006003400487a7001e004c10780171e0a3ad40e18de71e66023c00c40138006003c00687a700263c1400e8f330bbe177479680d11e5d0076001800f0f4e004c75a8ef1001a3c146f380911e66006607985dd1e5e37542a58f271e46132409440138006003400487a70002086410d8019002600740b285d10042363c011c5dd089d00860eb81d300023da47b382b52b21007600187a7001200347e281650ba201140174013800600043d38009001a086410d8019003a3b040e78012803b000c00087a70012003410c821b0032004c0e78eca8027000c42e400f800600243d38013002e003c00187a7001208640068e6b0002086c00c8156801f000c3d380090026005c0068f05001e000c3d380090026003478280171de2379c0bb800300261e9c0068f050012005ca868ef0802f083c1098e488027000c00680090f4e004c10a820f1e0a3c8420f80051e66000c3d3800d1e0a177c2ee8f2d1e5e044420e8f148027000c0638133001a00243d380010026005c00c8b0b1291006e7d782b48033000c10f8211030a1744ad2956f0666341a00bc133001a074a009c0030266003400487a704363c140e9800f80063bc408c813305aa3ccc2ef85dd1e5a3cbc18e810b1146127c79184bf28d23c9c66b85730ab5003600180090406081c10481dd0f4e00342e8855d001e005c0098f211c7a3b5a00bce4900a238c2009c00300021e9c11b81fd0406157400981dd002e3ccc75a80191e5e010478a841b0b420bec00240198006046404b87a7256e1f8c3f487fb0fa2068c6a38261039a379a00bc0030f4e07f4101855d0026025c0ee811b04c2073400b80190ad600fc3f887cd003638a407580b4803732546a38de2803338f477040178aba080c103823703ba01042b980171dca139c24f8e46802f046c0ee8e3d00a63b4c52c813d0fe25e643e68d4680273bc40288eb6801f000c0e58260801b002410182070412002411b82390b1e000cb958261002e3c7a004c1170006004c007800d00121dcc01287a7000200640ae826b0832007407292a704f609dc1d040198006009400090d5005604da009c003001e00340048773004a1e9c00081b5036616cc1358419003a039c0508138801f000c0078003001200342ec85390f4e000455784d10022072c0e695e1001612e419083330c3a1274677401180060982006c00d001255d4001800f83820982006c003001200943d38001001a26140b3800f036a00aa007d5750011003600180090f4e00040069853029e56440da81af014d0036012861923aa06bc95e814f014d002600780030bae00943d380010032004c00680090096070425784dd06960d1a006c0030f4e175c00c8dcb004a000400881df00361a3c0108023039200c40064023800212bc34b81528043000c010401b8006006c010c1170831006e001800103be1e9c6e58025055a069c00684af0391006600187a70bae372c00093b71dde6024ad180a903e201fc055801103be11a2008c0030f4e175c6e58001000e134485e801100324edcc29814f034d006600187a7002638ac26290c88027000c01287a7070206fc0c081c8802300040f2400f80061e9c2eb924900490036001800103e200943d381df024e00340e08167064a5092006c0010515002600180250f4e01fc30c801b1ead000e08b8009000207b4b77800f0002000c008800d0b8e078c00481dd0d564e6c47388e510ca22240098cfb099e26ac037873917520064a4d4013978e04c45db400f8022002400680010006009c1d780d70d5633ec0078012803330b4297852d006900360038009022e0084008800103da000c0068bc7169603845e0845f2dde2eda006c02103ba004400085c3001a239c47288df1112471406b8019004600a44d489ab17520384256923301322ee42d6852f0a5a0bfc3538035813660ea014d0e52f9a2d1a011c06f2f9a2eca010c00103be07b43b88020802701bcbf18bb280230024008800103da1dc400985c30aae1494014939b22da495a009c0130046105c008800104fe155c03080dd0475008e00887490002000c011806f1672309c3ae80190aae00d439f8c530086012462c4035800207b43b883010053001c0ef802880470044011814b0e92000400187390ef6239446f88eb11124474425803507e20b9c1a883ed22b60eec4918423182e0ce406d8107000d) (ReplayFast.packedGroup 4 0xc00680b3001600243d38001001e001c01b803321920014a1290bd2806330a002c0030f4e02cc0008037097e07740c18013218623fc11b8249051200540028eef1e6e007c64a80111dcd001684a8ead00fa0c1c0a18e350009005685890c30902077410081fb040a3cdc00f8f571d5a05c44cc8d988027000c3d380b303ba00647088d38800f000c00587a7000e171c864400f8006003400580090f4e0004298855d1b9602cc0b280af1e6e0144773854b02821534850867f21921324003806b0635003600187a7001a003c6ff800300161e9c47f80d12849003e001800e8023072c0a08038801f002c3d38e2b039a0982006c00d000608ac00580090f4e509447f849f1e6e0594708400d8006002c3d3800d001e070c715400f80061e9c005800d001e000c115800b0f4e509447f80d103b5003e0e38e2a801b000c0a6822b00161e9c130800d0006002c00482210f4e509447f81d3018a143a006c1cf1c55002e001800f001a00240ee87a70016004400985d1002a15d42b685a10b46391c6718ee50bbe3b7c00b874918fa0c740e981db042a05144c84017800600240ee8e470f4e000400b8ed31e06467ca7c957105521aa428d401780020bec09f40158006004c2e8855d0022002c007800903ba)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok35470 : (runProg 6 (evenMask 217) (s35470,get4 s35470 0) p35470).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit112466.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H2_R1_H2_R1_H4_R1_H3_R1_H1_R1_H1_R1_H3_R1.H2 := by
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
  have Z147 := (m.upC 3 0 [2, 35] (by decide))
  have Z151 := (m.upC 3 0 [1, 35] (by decide))
  have Z152 := (m.upC 3 0 [7, 11] (by decide))
  have Z153 := (m.upC 3 0 [7, 19] (by decide))
  have Z154 := (m.upC 3 0 [7, 35] (by decide))
  have Z155 := (m.upC 3 0 [11, 19] (by decide))
  have Z156 := (m.upC 3 0 [11, 35] (by decide))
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
  have Z187 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z192 := (m.upC 4 0 [0, 12, 20] (by decide))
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
  have Z249 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z250 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z253 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z254 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z262 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z263 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z264 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z268 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z274 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z281 := (m.sepC 6 (by decide))
  have Z291 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z295 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z301 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z302 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z303 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z304 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z306 := (m.lowC 6 0 [7, 2, 14, 22, 38] (by decide))
  have Z307 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z310 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z315 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z321 := (m.upC 6 1 [4, 14, 22] (by decide))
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
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z401 := (m.upC 8 0 [10, 0, 24] (by decide))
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
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z464 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z465 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z466 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z478 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z482 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z485 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z500 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z506 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z532 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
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
  have Z611 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z613 := (m.upC 12 0 [14, 4, 28] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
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
  have Z639 := (m.upC 12 1 [14, 4, 28] (by decide))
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
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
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
  have Z729 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z730 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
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
  have Z758 := (m.sepC 15 (by decide))
  have Z765 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z766 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z778 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z786 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z851 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z890 := (m.lowC 17 0 [19, 21, 25, 1, 49] (by decide))
  have Z891 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z903 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z930 := (m.upC 18 0 [16, 22, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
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
  have Z1036 := (m.upC 20 0 [22, 16, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1041 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1043 := (m.upC 20 0 [28, 4, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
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
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1143 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1157 := (m.upC 22 1 [23, 20, 30] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1160 := (m.upC 22 1 [23, 18, 30] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1162 := (m.upC 22 1 [23, 18, 54] (by decide))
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
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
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
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1309 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1315 := (m.upC 25 1 [24, 27, 29] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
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
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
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
  have Z1405 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1409 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1543 := (m.upC 29 1 [25, 21, 13] (by decide))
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
  have Z1593 := (m.upC 30 1 [28, 22, 14] (by decide))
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
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1700 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1715 := (m.upC 33 0 [32, 35, 49] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1738 := (m.lowC 33 0 [35, 37, 41, 49, 1] (by decide))
  have Z1740 := (m.upC 33 1 [32, 35, 41] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1777 := (m.upC 34 0 [32, 38, 50] (by decide))
  have Z1779 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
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
  have Z1883 := (m.upC 36 0 [38, 32, 52] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1887 := (m.upC 36 0 [38, 52, 4] (by decide))
  have Z1888 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1907 := (m.upC 36 1 [37, 52, 4] (by decide))
  have Z1914 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1917 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1935 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1939 := (m.upC 37 0 [39, 45, 5] (by decide))
  have Z1941 := (m.upC 37 0 [33, 45, 53] (by decide))
  have Z1942 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1981 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1999 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2000 := (m.lowC 38 0 [39, 36, 34, 54, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2003 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2031 := (m.upC 39 0 [38, 37, 35] (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2033 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2036 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2039 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2045 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2097 := (m.upC 40 0 [42, 32, 56] (by decide))
  have Z2099 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2100 := (m.upC 40 0 [44, 32, 56] (by decide))
  have Z2102 := (m.upC 40 0 [44, 56, 8] (by decide))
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
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2176 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2178 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2182 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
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
  have Z2228 := (m.upC 42 1 [40, 46, 10] (by decide))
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
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2350 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2351 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2356 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2362 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2439 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2440 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2443 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2446 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2448 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2450 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2465 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2467 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2469 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2524 := (m.upC 48 0 [52, 56, 32] (by decide))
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
  have Z2601 := (m.upC 49 1 [51, 57, 17] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2609 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2610 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2633 := (m.upC 50 0 [58, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2639 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2647 := (m.upC 50 1 [51, 58, 34] (by decide))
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
  have Z2669 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2670 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2671 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2672 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2674 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2675 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2677 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2678 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2680 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2681 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2683 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2684 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2689 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2691 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2695 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2698 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2699 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2713 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2714 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2715 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2716 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2717 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2718 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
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
  have Z2754 := (m.upC 53 0 [52, 55, 49] (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2756 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2759 := (m.upC 53 0 [52, 49, 37] (by decide))
  have Z2761 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2780 := (m.upC 53 1 [52, 55, 49] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2785 := (m.upC 53 1 [52, 49, 37] (by decide))
  have Z2786 := (m.upC 53 1 [52, 49, 21] (by decide))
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
  have Z2859 := (m.sepC 55 (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2893 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2902 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2905 := (m.upC 55 1 [63, 39, 23] (by decide))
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
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3110 := (m.upC 60 0 [61, 56, 52] (by decide))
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
  have Z3211 := (m.sepC 62 (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3243 := (m.upC 62 1 [63, 58, 46] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3254 := (m.upC 62 1 [58, 54, 46] (by decide))
  have Z3256 := (m.upC 62 1 [58, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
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
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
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
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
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
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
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
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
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
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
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
  have Z3898 := (m.poolC true [14] [1, 2] 0 1 (by decide))
  have Z3910 := (m.poolC true [25] [1, 2] 0 1 (by decide))
  have Z3911 := (m.poolC true [25] [1, 2] 1 0 (by decide))
  have Z3930 := (m.poolC true [38] [1, 2] 0 1 (by decide))
  have Z3939 := (m.poolC true [42] [1, 2] 1 0 (by decide))
  have Z3950 := (m.poolC true [49] [1, 2] 0 1 (by decide))
  have Z3954 := (m.poolC true [50] [1, 2] 0 1 (by decide))
  have Z4053 := (m.poolC true [14, 22] [1] 0 0 (by decide))
  have Z4055 := (m.poolC true [14, 22] [2] 0 0 (by decide))
  have Z4056 := (m.poolC true [14, 22] [2] 0 1 (by decide))
  have Z4057 := (m.poolC true [14, 25] [1] 0 0 (by decide))
  have Z4058 := (m.poolC true [14, 25] [1] 1 0 (by decide))
  have Z4059 := (m.poolC true [14, 25] [2] 0 0 (by decide))
  have Z4060 := (m.poolC true [14, 25] [2] 0 1 (by decide))
  have Z4065 := (m.poolC true [14, 28] [1] 0 0 (by decide))
  have Z4067 := (m.poolC true [14, 28] [2] 0 0 (by decide))
  have Z4068 := (m.poolC true [14, 28] [2] 0 1 (by decide))
  have Z4073 := (m.poolC true [14, 37] [1] 0 0 (by decide))
  have Z4076 := (m.poolC true [14, 37] [2] 0 1 (by decide))
  have Z4077 := (m.poolC true [14, 38] [1] 0 0 (by decide))
  have Z4078 := (m.poolC true [14, 38] [1] 1 0 (by decide))
  have Z4079 := (m.poolC true [14, 38] [2] 0 0 (by decide))
  have Z4080 := (m.poolC true [14, 38] [2] 0 1 (by decide))
  have Z4088 := (m.poolC true [14, 42] [2] 0 1 (by decide))
  have Z4090 := (m.poolC true [14, 44] [1] 1 0 (by decide))
  have Z4092 := (m.poolC true [14, 44] [2] 0 1 (by decide))
  have Z4098 := (m.poolC true [14, 49] [1] 1 0 (by decide))
  have Z4100 := (m.poolC true [14, 49] [2] 0 1 (by decide))
  have Z4104 := (m.poolC true [14, 50] [2] 0 1 (by decide))
  have Z4106 := (m.poolC true [14, 55] [1] 1 0 (by decide))
  have Z4108 := (m.poolC true [14, 55] [2] 0 1 (by decide))
  have Z4110 := (m.poolC true [14, 59] [1] 1 0 (by decide))
  have Z4112 := (m.poolC true [14, 59] [2] 0 1 (by decide))
  have Z4118 := (m.poolC true [14, 62] [1] 1 0 (by decide))
  have Z4120 := (m.poolC true [14, 62] [2] 0 1 (by decide))
  have Z4189 := (m.poolC true [22, 25] [1] 0 0 (by decide))
  have Z4190 := (m.poolC true [22, 25] [1] 1 0 (by decide))
  have Z4192 := (m.poolC true [22, 25] [2] 0 1 (by decide))
  have Z4197 := (m.poolC true [22, 28] [1] 0 0 (by decide))
  have Z4198 := (m.poolC true [22, 28] [1] 1 0 (by decide))
  have Z4199 := (m.poolC true [22, 28] [2] 0 0 (by decide))
  have Z4200 := (m.poolC true [22, 28] [2] 0 1 (by decide))
  have Z4206 := (m.poolC true [22, 37] [1] 1 0 (by decide))
  have Z4208 := (m.poolC true [22, 37] [2] 0 1 (by decide))
  have Z4210 := (m.poolC true [22, 38] [1] 1 0 (by decide))
  have Z4212 := (m.poolC true [22, 38] [2] 0 1 (by decide))
  have Z4219 := (m.poolC true [22, 42] [2] 0 0 (by decide))
  have Z4220 := (m.poolC true [22, 42] [2] 0 1 (by decide))
  have Z4222 := (m.poolC true [22, 44] [1] 1 0 (by decide))
  have Z4224 := (m.poolC true [22, 44] [2] 0 1 (by decide))
  have Z4230 := (m.poolC true [22, 49] [1] 1 0 (by decide))
  have Z4234 := (m.poolC true [22, 50] [1] 1 0 (by decide))
  have Z4236 := (m.poolC true [22, 50] [2] 0 1 (by decide))
  have Z4238 := (m.poolC true [22, 55] [1] 1 0 (by decide))
  have Z4242 := (m.poolC true [22, 59] [1] 1 0 (by decide))
  have Z4243 := (m.poolC true [22, 59] [2] 0 0 (by decide))
  have Z4244 := (m.poolC true [22, 59] [2] 0 1 (by decide))
  have Z4250 := (m.poolC true [22, 62] [1] 1 0 (by decide))
  have Z4252 := (m.poolC true [22, 62] [2] 0 1 (by decide))
  have Z4258 := (m.poolC true [25, 28] [1] 1 0 (by decide))
  have Z4260 := (m.poolC true [25, 28] [2] 0 1 (by decide))
  have Z4265 := (m.poolC true [25, 37] [1] 0 0 (by decide))
  have Z4267 := (m.poolC true [25, 37] [2] 0 0 (by decide))
  have Z4268 := (m.poolC true [25, 37] [2] 0 1 (by decide))
  have Z4269 := (m.poolC true [25, 38] [1] 0 0 (by decide))
  have Z4270 := (m.poolC true [25, 38] [1] 1 0 (by decide))
  have Z4272 := (m.poolC true [25, 38] [2] 0 1 (by decide))
  have Z4278 := (m.poolC true [25, 42] [1] 1 0 (by decide))
  have Z4280 := (m.poolC true [25, 42] [2] 0 1 (by decide))
  have Z4282 := (m.poolC true [25, 44] [1] 1 0 (by decide))
  have Z4283 := (m.poolC true [25, 44] [2] 0 0 (by decide))
  have Z4284 := (m.poolC true [25, 44] [2] 0 1 (by decide))
  have Z4289 := (m.poolC true [25, 49] [1] 0 0 (by decide))
  have Z4290 := (m.poolC true [25, 49] [1] 1 0 (by decide))
  have Z4291 := (m.poolC true [25, 49] [2] 0 0 (by decide))
  have Z4294 := (m.poolC true [25, 50] [1] 1 0 (by decide))
  have Z4296 := (m.poolC true [25, 50] [2] 0 1 (by decide))
  have Z4298 := (m.poolC true [25, 55] [1] 1 0 (by decide))
  have Z4302 := (m.poolC true [25, 59] [1] 1 0 (by decide))
  have Z4303 := (m.poolC true [25, 59] [2] 0 0 (by decide))
  have Z4304 := (m.poolC true [25, 59] [2] 0 1 (by decide))
  have Z4310 := (m.poolC true [25, 62] [1] 1 0 (by decide))
  have Z4373 := (m.poolC true [28, 37] [1] 0 0 (by decide))
  have Z4375 := (m.poolC true [28, 37] [2] 0 0 (by decide))
  have Z4376 := (m.poolC true [28, 37] [2] 0 1 (by decide))
  have Z4379 := (m.poolC true [28, 38] [2] 0 0 (by decide))
  have Z4380 := (m.poolC true [28, 38] [2] 0 1 (by decide))
  have Z4385 := (m.poolC true [28, 42] [1] 0 0 (by decide))
  have Z4387 := (m.poolC true [28, 42] [2] 0 0 (by decide))
  have Z4388 := (m.poolC true [28, 42] [2] 0 1 (by decide))
  have Z4392 := (m.poolC true [28, 44] [2] 0 1 (by decide))
  have Z4398 := (m.poolC true [28, 49] [1] 1 0 (by decide))
  have Z4400 := (m.poolC true [28, 49] [2] 0 1 (by decide))
  have Z4402 := (m.poolC true [28, 50] [1] 1 0 (by decide))
  have Z4404 := (m.poolC true [28, 50] [2] 0 1 (by decide))
  have Z4405 := (m.poolC true [28, 55] [1] 0 0 (by decide))
  have Z4406 := (m.poolC true [28, 55] [1] 1 0 (by decide))
  have Z4407 := (m.poolC true [28, 55] [2] 0 0 (by decide))
  have Z4408 := (m.poolC true [28, 55] [2] 0 1 (by decide))
  have Z4409 := (m.poolC true [28, 59] [1] 0 0 (by decide))
  have Z4410 := (m.poolC true [28, 59] [1] 1 0 (by decide))
  have Z4411 := (m.poolC true [28, 59] [2] 0 0 (by decide))
  have Z4412 := (m.poolC true [28, 59] [2] 0 1 (by decide))
  have Z4418 := (m.poolC true [28, 62] [1] 1 0 (by decide))
  have Z4420 := (m.poolC true [28, 62] [2] 0 1 (by decide))
  have Z4469 := (m.poolC true [37, 38] [1] 0 0 (by decide))
  have Z4470 := (m.poolC true [37, 38] [1] 1 0 (by decide))
  have Z4471 := (m.poolC true [37, 38] [2] 0 0 (by decide))
  have Z4472 := (m.poolC true [37, 38] [2] 0 1 (by decide))
  have Z4479 := (m.poolC true [37, 42] [2] 0 0 (by decide))
  have Z4480 := (m.poolC true [37, 42] [2] 0 1 (by decide))
  have Z4484 := (m.poolC true [37, 44] [2] 0 1 (by decide))
  have Z4490 := (m.poolC true [37, 49] [1] 1 0 (by decide))
  have Z4492 := (m.poolC true [37, 49] [2] 0 1 (by decide))
  have Z4494 := (m.poolC true [37, 50] [1] 1 0 (by decide))
  have Z4496 := (m.poolC true [37, 50] [2] 0 1 (by decide))
  have Z4498 := (m.poolC true [37, 55] [1] 1 0 (by decide))
  have Z4500 := (m.poolC true [37, 55] [2] 0 1 (by decide))
  have Z4502 := (m.poolC true [37, 59] [1] 1 0 (by decide))
  have Z4504 := (m.poolC true [37, 59] [2] 0 1 (by decide))
  have Z4509 := (m.poolC true [37, 62] [1] 0 0 (by decide))
  have Z4510 := (m.poolC true [37, 62] [1] 1 0 (by decide))
  have Z4511 := (m.poolC true [37, 62] [2] 0 0 (by decide))
  have Z4512 := (m.poolC true [37, 62] [2] 0 1 (by decide))
  have Z4518 := (m.poolC true [38, 42] [1] 1 0 (by decide))
  have Z4520 := (m.poolC true [38, 42] [2] 0 1 (by decide))
  have Z4521 := (m.poolC true [38, 44] [1] 0 0 (by decide))
  have Z4523 := (m.poolC true [38, 44] [2] 0 0 (by decide))
  have Z4524 := (m.poolC true [38, 44] [2] 0 1 (by decide))
  have Z4530 := (m.poolC true [38, 49] [1] 1 0 (by decide))
  have Z4532 := (m.poolC true [38, 49] [2] 0 1 (by decide))
  have Z4534 := (m.poolC true [38, 50] [1] 1 0 (by decide))
  have Z4536 := (m.poolC true [38, 50] [2] 0 1 (by decide))
  have Z4537 := (m.poolC true [38, 55] [1] 0 0 (by decide))
  have Z4538 := (m.poolC true [38, 55] [1] 1 0 (by decide))
  have Z4539 := (m.poolC true [38, 55] [2] 0 0 (by decide))
  have Z4540 := (m.poolC true [38, 55] [2] 0 1 (by decide))
  have Z4541 := (m.poolC true [38, 59] [1] 0 0 (by decide))
  have Z4542 := (m.poolC true [38, 59] [1] 1 0 (by decide))
  have Z4543 := (m.poolC true [38, 59] [2] 0 0 (by decide))
  have Z4544 := (m.poolC true [38, 59] [2] 0 1 (by decide))
  have Z4550 := (m.poolC true [38, 62] [1] 1 0 (by decide))
  have Z4552 := (m.poolC true [38, 62] [2] 0 1 (by decide))
  have Z4590 := (m.poolC true [42, 44] [1] 1 0 (by decide))
  have Z4592 := (m.poolC true [42, 44] [2] 0 1 (by decide))
  have Z4598 := (m.poolC true [42, 49] [1] 1 0 (by decide))
  have Z4599 := (m.poolC true [42, 49] [2] 0 0 (by decide))
  have Z4600 := (m.poolC true [42, 49] [2] 0 1 (by decide))
  have Z4604 := (m.poolC true [42, 50] [2] 0 1 (by decide))
  have Z4609 := (m.poolC true [42, 59] [1] 0 0 (by decide))
  have Z4611 := (m.poolC true [42, 59] [2] 0 0 (by decide))
  have Z4612 := (m.poolC true [42, 59] [2] 0 1 (by decide))
  have Z4618 := (m.poolC true [42, 62] [1] 1 0 (by decide))
  have Z4620 := (m.poolC true [42, 62] [2] 0 1 (by decide))
  have Z4626 := (m.poolC true [44, 49] [1] 1 0 (by decide))
  have Z4628 := (m.poolC true [44, 49] [2] 0 1 (by decide))
  have Z4632 := (m.poolC true [44, 50] [2] 0 1 (by decide))
  have Z4633 := (m.poolC true [44, 55] [1] 0 0 (by decide))
  have Z4635 := (m.poolC true [44, 55] [2] 0 0 (by decide))
  have Z4636 := (m.poolC true [44, 55] [2] 0 1 (by decide))
  have Z4638 := (m.poolC true [44, 59] [1] 1 0 (by decide))
  have Z4640 := (m.poolC true [44, 59] [2] 0 1 (by decide))
  have Z4646 := (m.poolC true [44, 62] [1] 1 0 (by decide))
  have Z4648 := (m.poolC true [44, 62] [2] 0 1 (by decide))
  have Z4674 := (m.poolC true [49, 50] [1] 1 0 (by decide))
  have Z4676 := (m.poolC true [49, 50] [2] 0 1 (by decide))
  have Z4678 := (m.poolC true [49, 55] [1] 1 0 (by decide))
  have Z4679 := (m.poolC true [49, 55] [2] 0 0 (by decide))
  have Z4682 := (m.poolC true [49, 59] [1] 1 0 (by decide))
  have Z4683 := (m.poolC true [49, 59] [2] 0 0 (by decide))
  have Z4684 := (m.poolC true [49, 59] [2] 0 1 (by decide))
  have Z4690 := (m.poolC true [49, 62] [1] 1 0 (by decide))
  have Z4692 := (m.poolC true [49, 62] [2] 0 1 (by decide))
  have Z4695 := (m.poolC true [50, 55] [2] 0 0 (by decide))
  have Z4700 := (m.poolC true [50, 59] [2] 0 1 (by decide))
  have Z4706 := (m.poolC true [50, 62] [1] 1 0 (by decide))
  have Z4708 := (m.poolC true [50, 62] [2] 0 1 (by decide))
  have Z4709 := (m.poolC true [55, 59] [1] 0 0 (by decide))
  have Z4710 := (m.poolC true [55, 59] [1] 1 0 (by decide))
  have Z4711 := (m.poolC true [55, 59] [2] 0 0 (by decide))
  have Z4712 := (m.poolC true [55, 59] [2] 0 1 (by decide))
  have Z4717 := (m.poolC true [55, 62] [1] 0 0 (by decide))
  have Z4718 := (m.poolC true [55, 62] [1] 1 0 (by decide))
  have Z4719 := (m.poolC true [55, 62] [2] 0 0 (by decide))
  have Z4720 := (m.poolC true [55, 62] [2] 0 1 (by decide))
  have Z4726 := (m.poolC true [59, 62] [1] 1 0 (by decide))
  have Z4727 := (m.poolC true [59, 62] [2] 0 0 (by decide))
  have Z4728 := (m.poolC true [59, 62] [2] 0 1 (by decide))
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
  have Z4936 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [14, 25, 28] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [14, 25, 37] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [14, 25, 38] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [14, 25, 42] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [14, 25, 44] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [14, 25, 50] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [14, 25, 55] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [14, 25, 59] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [14, 25, 62] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [14, 28, 37] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [14, 28, 38] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [14, 28, 42] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [14, 28, 44] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [14, 28, 49] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [14, 28, 50] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [14, 28, 55] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [14, 28, 59] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [14, 28, 62] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [14, 37, 38] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [14, 37, 42] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [14, 37, 44] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [14, 37, 49] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [14, 37, 50] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [14, 37, 55] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [14, 37, 59] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [14, 38, 42] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [14, 38, 44] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [14, 38, 49] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [14, 38, 50] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [14, 38, 55] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [14, 38, 59] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [14, 38, 62] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [14, 42, 44] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [14, 42, 49] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [14, 42, 55] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [14, 42, 59] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [14, 44, 49] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [14, 44, 50] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [14, 44, 55] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [14, 44, 59] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [14, 44, 62] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [14, 49, 50] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [14, 49, 55] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [14, 49, 59] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [14, 49, 62] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [14, 50, 55] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [14, 50, 59] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [14, 50, 62] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [14, 55, 59] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [14, 59, 62] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [22, 25, 28] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [22, 25, 37] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [22, 25, 38] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [22, 25, 42] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [22, 25, 44] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [22, 25, 49] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [22, 25, 55] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [22, 25, 59] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [22, 28, 37] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [22, 28, 38] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [22, 28, 42] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [22, 28, 44] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [22, 28, 49] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [22, 28, 50] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [22, 28, 55] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [22, 28, 59] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [22, 28, 62] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [22, 37, 38] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [22, 37, 42] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [22, 37, 44] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [22, 37, 50] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [22, 37, 55] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [22, 37, 62] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [22, 38, 42] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [22, 38, 44] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [22, 38, 50] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [22, 38, 55] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [22, 38, 62] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [22, 42, 44] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [22, 42, 49] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [22, 42, 50] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [22, 42, 59] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [22, 44, 49] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [22, 44, 55] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [22, 44, 59] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [22, 44, 62] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [22, 49, 50] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [22, 59, 62] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [25, 28, 38] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [25, 28, 42] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [25, 28, 49] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [25, 28, 50] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [25, 37, 38] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [25, 37, 49] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [25, 37, 50] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [25, 38, 42] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [25, 38, 44] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [25, 38, 49] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [25, 38, 50] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [25, 38, 55] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [25, 38, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [25, 38, 62] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [25, 42, 49] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [25, 42, 50] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [25, 44, 49] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [25, 44, 50] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [25, 49, 55] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [25, 50, 55] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [28, 37, 38] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [28, 37, 42] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [28, 37, 49] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [28, 37, 50] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [28, 38, 42] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [28, 38, 44] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [28, 38, 49] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [28, 38, 50] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 38, 55] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [28, 38, 59] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [28, 38, 62] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [28, 42, 49] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [28, 42, 50] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [28, 42, 55] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [28, 44, 49] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [28, 44, 50] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [28, 49, 50] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [28, 49, 55] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [28, 50, 55] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [28, 50, 62] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [37, 38, 42] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [37, 38, 44] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [37, 38, 49] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [37, 38, 50] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [37, 38, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [37, 38, 62] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [37, 42, 44] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [37, 42, 49] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [37, 42, 50] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [37, 44, 49] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [37, 44, 50] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [37, 49, 55] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [37, 49, 62] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [37, 50, 55] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [37, 50, 62] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [38, 42, 44] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [38, 42, 49] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [38, 42, 50] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [38, 42, 55] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [38, 42, 59] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [38, 42, 62] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [38, 44, 50] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [38, 44, 55] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [38, 44, 59] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [38, 44, 62] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [38, 49, 50] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [38, 49, 59] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [38, 50, 55] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [38, 50, 59] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [38, 50, 62] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [38, 59, 62] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [42, 44, 50] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [42, 50, 55] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [44, 49, 50] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [44, 49, 55] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [44, 50, 55] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [44, 50, 59] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 55, 62] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [50, 55, 62] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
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
  have Z6006 := (m.poolC false [5, 39] [48] 1 0 (by decide))
  have Z6010 := (m.poolC false [5, 43] [48] 1 0 (by decide))
  have Z6014 := (m.poolC false [5, 45] [48] 1 0 (by decide))
  have Z6018 := (m.poolC false [5, 46] [48] 1 0 (by decide))
  have Z6022 := (m.poolC false [5, 51] [48] 1 0 (by decide))
  have Z6026 := (m.poolC false [5, 63] [48] 1 0 (by decide))
  have Z6030 := (m.poolC false [6, 9] [48] 1 0 (by decide))
  have Z6034 := (m.poolC false [6, 10] [48] 1 0 (by decide))
  have Z6038 := (m.poolC false [6, 12] [48] 1 0 (by decide))
  have Z6042 := (m.poolC false [6, 15] [48] 1 0 (by decide))
  have Z6046 := (m.poolC false [6, 17] [48] 1 0 (by decide))
  have Z6050 := (m.poolC false [6, 18] [48] 1 0 (by decide))
  have Z6054 := (m.poolC false [6, 23] [48] 1 0 (by decide))
  have Z6058 := (m.poolC false [6, 27] [48] 1 0 (by decide))
  have Z6062 := (m.poolC false [6, 29] [48] 1 0 (by decide))
  have Z6066 := (m.poolC false [6, 30] [48] 1 0 (by decide))
  have Z6070 := (m.poolC false [6, 33] [48] 1 0 (by decide))
  have Z6074 := (m.poolC false [6, 34] [48] 1 0 (by decide))
  have Z6077 := (m.poolC false [6, 39] [48] 0 0 (by decide))
  have Z6078 := (m.poolC false [6, 39] [48] 1 0 (by decide))
  have Z6082 := (m.poolC false [6, 43] [48] 1 0 (by decide))
  have Z6086 := (m.poolC false [6, 45] [48] 1 0 (by decide))
  have Z6090 := (m.poolC false [6, 46] [48] 1 0 (by decide))
  have Z6094 := (m.poolC false [6, 51] [48] 1 0 (by decide))
  have Z6098 := (m.poolC false [6, 63] [48] 1 0 (by decide))
  have Z6100 := (m.poolC false [6, 63] [60] 0 1 (by decide))
  have Z6102 := (m.poolC false [9, 10] [48] 1 0 (by decide))
  have Z6110 := (m.poolC false [9, 15] [48] 1 0 (by decide))
  have Z6114 := (m.poolC false [9, 17] [48] 1 0 (by decide))
  have Z6118 := (m.poolC false [9, 18] [48] 1 0 (by decide))
  have Z6122 := (m.poolC false [9, 23] [48] 1 0 (by decide))
  have Z6126 := (m.poolC false [9, 27] [48] 1 0 (by decide))
  have Z6130 := (m.poolC false [9, 29] [48] 1 0 (by decide))
  have Z6138 := (m.poolC false [9, 33] [48] 1 0 (by decide))
  have Z6142 := (m.poolC false [9, 34] [48] 1 0 (by decide))
  have Z6145 := (m.poolC false [9, 39] [48] 0 0 (by decide))
  have Z6146 := (m.poolC false [9, 39] [48] 1 0 (by decide))
  have Z6154 := (m.poolC false [9, 45] [48] 1 0 (by decide))
  have Z6158 := (m.poolC false [9, 46] [48] 1 0 (by decide))
  have Z6162 := (m.poolC false [9, 51] [48] 1 0 (by decide))
  have Z6166 := (m.poolC false [9, 63] [48] 1 0 (by decide))
  have Z6168 := (m.poolC false [9, 63] [60] 0 1 (by decide))
  have Z6170 := (m.poolC false [10, 12] [48] 1 0 (by decide))
  have Z6174 := (m.poolC false [10, 15] [48] 1 0 (by decide))
  have Z6178 := (m.poolC false [10, 17] [48] 1 0 (by decide))
  have Z6182 := (m.poolC false [10, 18] [48] 1 0 (by decide))
  have Z6190 := (m.poolC false [10, 27] [48] 1 0 (by decide))
  have Z6198 := (m.poolC false [10, 30] [48] 1 0 (by decide))
  have Z6202 := (m.poolC false [10, 33] [48] 1 0 (by decide))
  have Z6206 := (m.poolC false [10, 34] [48] 1 0 (by decide))
  have Z6210 := (m.poolC false [10, 39] [48] 1 0 (by decide))
  have Z6214 := (m.poolC false [10, 43] [48] 1 0 (by decide))
  have Z6218 := (m.poolC false [10, 45] [48] 1 0 (by decide))
  have Z6222 := (m.poolC false [10, 46] [48] 1 0 (by decide))
  have Z6226 := (m.poolC false [10, 51] [48] 1 0 (by decide))
  have Z6230 := (m.poolC false [10, 63] [48] 1 0 (by decide))
  have Z6232 := (m.poolC false [10, 63] [60] 0 1 (by decide))
  have Z6234 := (m.poolC false [12, 15] [48] 1 0 (by decide))
  have Z6262 := (m.poolC false [12, 33] [48] 1 0 (by decide))
  have Z6266 := (m.poolC false [12, 34] [48] 1 0 (by decide))
  have Z6270 := (m.poolC false [12, 39] [48] 1 0 (by decide))
  have Z6278 := (m.poolC false [12, 45] [48] 1 0 (by decide))
  have Z6286 := (m.poolC false [12, 51] [48] 1 0 (by decide))
  have Z6290 := (m.poolC false [12, 63] [48] 1 0 (by decide))
  have Z6294 := (m.poolC false [15, 17] [48] 1 0 (by decide))
  have Z6298 := (m.poolC false [15, 18] [48] 1 0 (by decide))
  have Z6302 := (m.poolC false [15, 23] [48] 1 0 (by decide))
  have Z6306 := (m.poolC false [15, 27] [48] 1 0 (by decide))
  have Z6310 := (m.poolC false [15, 29] [48] 1 0 (by decide))
  have Z6314 := (m.poolC false [15, 30] [48] 1 0 (by decide))
  have Z6316 := (m.poolC false [15, 30] [60] 0 1 (by decide))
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
  have Z6362 := (m.poolC false [17, 29] [48] 1 0 (by decide))
  have Z6377 := (m.poolC false [17, 39] [48] 0 0 (by decide))
  have Z6378 := (m.poolC false [17, 39] [48] 1 0 (by decide))
  have Z6382 := (m.poolC false [17, 43] [48] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 45] [48] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 51] [48] 1 0 (by decide))
  have Z6398 := (m.poolC false [17, 63] [48] 1 0 (by decide))
  have Z6402 := (m.poolC false [18, 23] [48] 1 0 (by decide))
  have Z6410 := (m.poolC false [18, 29] [48] 1 0 (by decide))
  have Z6418 := (m.poolC false [18, 33] [48] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 34] [48] 1 0 (by decide))
  have Z6425 := (m.poolC false [18, 39] [48] 0 0 (by decide))
  have Z6426 := (m.poolC false [18, 39] [48] 1 0 (by decide))
  have Z6430 := (m.poolC false [18, 43] [48] 1 0 (by decide))
  have Z6434 := (m.poolC false [18, 45] [48] 1 0 (by decide))
  have Z6442 := (m.poolC false [18, 51] [48] 1 0 (by decide))
  have Z6446 := (m.poolC false [18, 63] [48] 1 0 (by decide))
  have Z6450 := (m.poolC false [23, 27] [48] 1 0 (by decide))
  have Z6454 := (m.poolC false [23, 29] [48] 1 0 (by decide))
  have Z6469 := (m.poolC false [23, 39] [48] 0 0 (by decide))
  have Z6470 := (m.poolC false [23, 39] [48] 1 0 (by decide))
  have Z6478 := (m.poolC false [23, 45] [48] 1 0 (by decide))
  have Z6482 := (m.poolC false [23, 46] [48] 1 0 (by decide))
  have Z6486 := (m.poolC false [23, 51] [48] 1 0 (by decide))
  have Z6489 := (m.poolC false [23, 63] [48] 0 0 (by decide))
  have Z6490 := (m.poolC false [23, 63] [48] 1 0 (by decide))
  have Z6492 := (m.poolC false [23, 63] [60] 0 1 (by decide))
  have Z6494 := (m.poolC false [27, 29] [48] 1 0 (by decide))
  have Z6509 := (m.poolC false [27, 39] [48] 0 0 (by decide))
  have Z6510 := (m.poolC false [27, 39] [48] 1 0 (by decide))
  have Z6514 := (m.poolC false [27, 43] [48] 1 0 (by decide))
  have Z6518 := (m.poolC false [27, 45] [48] 1 0 (by decide))
  have Z6526 := (m.poolC false [27, 51] [48] 1 0 (by decide))
  have Z6530 := (m.poolC false [27, 63] [48] 1 0 (by decide))
  have Z6532 := (m.poolC false [27, 63] [60] 0 1 (by decide))
  have Z6538 := (m.poolC false [29, 33] [48] 1 0 (by decide))
  have Z6546 := (m.poolC false [29, 39] [48] 1 0 (by decide))
  have Z6550 := (m.poolC false [29, 43] [48] 1 0 (by decide))
  have Z6558 := (m.poolC false [29, 46] [48] 1 0 (by decide))
  have Z6562 := (m.poolC false [29, 51] [48] 1 0 (by decide))
  have Z6566 := (m.poolC false [29, 63] [48] 1 0 (by decide))
  have Z6568 := (m.poolC false [29, 63] [60] 0 1 (by decide))
  have Z6577 := (m.poolC false [30, 39] [48] 0 0 (by decide))
  have Z6578 := (m.poolC false [30, 39] [48] 1 0 (by decide))
  have Z6600 := (m.poolC false [30, 63] [60] 0 1 (by decide))
  have Z6602 := (m.poolC false [33, 34] [48] 1 0 (by decide))
  have Z6606 := (m.poolC false [33, 39] [48] 1 0 (by decide))
  have Z6614 := (m.poolC false [33, 45] [48] 1 0 (by decide))
  have Z6618 := (m.poolC false [33, 46] [48] 1 0 (by decide))
  have Z6622 := (m.poolC false [33, 51] [48] 1 0 (by decide))
  have Z6626 := (m.poolC false [33, 63] [48] 1 0 (by decide))
  have Z6630 := (m.poolC false [34, 39] [48] 1 0 (by decide))
  have Z6634 := (m.poolC false [34, 43] [48] 1 0 (by decide))
  have Z6638 := (m.poolC false [34, 45] [48] 1 0 (by decide))
  have Z6642 := (m.poolC false [34, 46] [48] 1 0 (by decide))
  have Z6646 := (m.poolC false [34, 51] [48] 1 0 (by decide))
  have Z6650 := (m.poolC false [34, 63] [48] 1 0 (by decide))
  have Z6654 := (m.poolC false [39, 43] [48] 1 0 (by decide))
  have Z6658 := (m.poolC false [39, 45] [48] 1 0 (by decide))
  have Z6661 := (m.poolC false [39, 46] [48] 0 0 (by decide))
  have Z6662 := (m.poolC false [39, 46] [48] 1 0 (by decide))
  have Z6666 := (m.poolC false [39, 51] [48] 1 0 (by decide))
  have Z6669 := (m.poolC false [39, 63] [48] 0 0 (by decide))
  have Z6670 := (m.poolC false [39, 63] [48] 1 0 (by decide))
  have Z6672 := (m.poolC false [39, 63] [60] 0 1 (by decide))
  have Z6674 := (m.poolC false [43, 45] [48] 1 0 (by decide))
  have Z6682 := (m.poolC false [43, 51] [48] 1 0 (by decide))
  have Z6685 := (m.poolC false [43, 63] [48] 0 0 (by decide))
  have Z6690 := (m.poolC false [45, 46] [48] 1 0 (by decide))
  have Z6694 := (m.poolC false [45, 51] [48] 1 0 (by decide))
  have Z6697 := (m.poolC false [45, 63] [48] 0 0 (by decide))
  have Z6698 := (m.poolC false [45, 63] [48] 1 0 (by decide))
  have Z6700 := (m.poolC false [45, 63] [60] 0 1 (by decide))
  have Z6702 := (m.poolC false [46, 51] [48] 1 0 (by decide))
  have Z6706 := (m.poolC false [46, 63] [48] 1 0 (by decide))
  have Z6708 := (m.poolC false [46, 63] [60] 0 1 (by decide))
  have Z6710 := (m.poolC false [51, 63] [48] 1 0 (by decide))
  have Z6712 := (m.poolC false [51, 63] [60] 0 1 (by decide))
  have Z6716 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [5, 6, 63] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [5, 9, 63] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [5, 10, 15] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [5, 10, 63] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [5, 12, 63] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [5, 15, 46] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [5, 23, 46] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [5, 27, 63] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [5, 29, 63] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [5, 30, 63] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [5, 34, 63] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [5, 43, 63] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [5, 45, 63] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [5, 46, 63] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [6, 9, 15] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [6, 9, 63] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [6, 10, 12] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [6, 10, 15] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [6, 10, 23] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [6, 10, 27] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [6, 10, 29] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [6, 10, 30] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [6, 10, 34] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [6, 10, 39] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [6, 10, 43] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [6, 10, 45] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [6, 10, 46] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [6, 10, 63] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [6, 12, 15] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [6, 12, 30] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [6, 12, 46] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [6, 12, 63] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [6, 15, 17] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [6, 15, 18] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [6, 15, 27] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [6, 15, 29] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [6, 15, 30] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [6, 15, 34] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [6, 15, 43] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [6, 15, 45] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [6, 15, 46] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [6, 15, 51] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [6, 17, 27] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [6, 18, 34] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [6, 18, 39] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [6, 18, 63] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [6, 23, 30] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [6, 27, 30] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [6, 27, 33] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [6, 27, 46] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [6, 27, 51] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [6, 27, 63] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [6, 29, 30] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [6, 29, 46] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [6, 29, 63] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [6, 30, 39] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [6, 30, 45] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [6, 30, 63] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [6, 33, 39] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [6, 33, 63] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [6, 34, 45] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [6, 34, 63] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [6, 39, 43] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [6, 39, 45] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [6, 39, 46] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [6, 43, 45] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [6, 43, 63] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [6, 45, 46] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [6, 45, 63] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [6, 46, 51] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [6, 46, 63] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [6, 51, 63] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 10, 63] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 12, 63] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 45] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 27, 45] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [9, 27, 46] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 27, 63] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 29, 63] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 30, 63] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [9, 33, 46] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [9, 34, 63] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 43, 63] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 45, 46] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 45, 63] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 46, 63] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 51, 63] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [10, 12, 15] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [10, 12, 46] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [10, 12, 63] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 29] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [10, 15, 30] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 45] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [10, 15, 46] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [10, 15, 63] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [10, 18, 63] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [10, 23, 30] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [10, 23, 63] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [10, 27, 30] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [10, 27, 63] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 29, 30] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 29, 46] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 29, 63] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [10, 30, 39] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 45] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [10, 30, 63] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [10, 33, 63] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [10, 34, 63] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [10, 39, 45] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [10, 39, 46] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [10, 39, 63] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [10, 43, 63] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 45, 46] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [10, 45, 63] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [10, 46, 51] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [10, 46, 63] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [10, 51, 63] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [12, 15, 46] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [12, 15, 63] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [12, 23, 27] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [12, 23, 30] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [12, 23, 63] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [12, 27, 30] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [12, 29, 63] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [12, 30, 63] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [12, 39, 46] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [12, 39, 63] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [12, 43, 63] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [12, 45, 63] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [12, 46, 63] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [12, 51, 63] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [15, 17, 30] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [15, 18, 30] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [15, 18, 46] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 23, 29] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [15, 23, 30] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [15, 23, 45] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [15, 23, 46] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [15, 23, 63] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 27, 29] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 27, 45] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 27, 63] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 29, 30] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 29, 39] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 29, 43] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 29, 45] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 29, 46] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 29, 63] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [15, 30, 33] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [15, 30, 34] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 30, 43] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 45] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 30, 46] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 30, 51] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [15, 30, 63] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [15, 33, 63] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 34, 45] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [15, 34, 46] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [15, 34, 63] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 39, 45] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 39, 46] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 43, 63] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 45, 46] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 45, 51] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 45, 63] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 46, 51] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [15, 46, 63] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 51, 63] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 29, 63] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 30, 63] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 34, 63] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [18, 23, 45] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 27, 45] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 29, 63] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 30, 63] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 34, 45] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 34, 63] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 39, 63] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [18, 43, 63] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 45, 63] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 46, 63] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 27, 29] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [23, 27, 45] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [23, 27, 46] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 29, 30] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 29, 63] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 30, 39] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 30, 45] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 30, 63] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [23, 34, 45] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 34, 63] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 39, 45] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 43, 45] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 43, 63] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 45, 63] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 46, 63] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [27, 29, 30] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [27, 29, 39] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [27, 29, 63] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [27, 30, 45] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [27, 30, 63] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [27, 33, 46] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [27, 34, 45] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [27, 34, 63] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [27, 39, 46] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [27, 43, 63] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [27, 45, 51] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [27, 45, 63] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [27, 46, 51] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [27, 46, 63] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [27, 51, 63] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [29, 30, 39] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [29, 30, 43] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [29, 30, 63] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [29, 33, 63] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [29, 34, 46] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [29, 34, 63] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [29, 39, 43] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [29, 39, 45] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [29, 39, 63] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [29, 43, 45] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [29, 43, 46] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [29, 43, 63] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [29, 45, 46] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [29, 45, 63] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [29, 46, 63] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [29, 51, 63] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [30, 33, 63] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [30, 34, 63] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [30, 39, 43] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [30, 39, 45] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [30, 39, 46] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [30, 39, 63] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 43, 45] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [30, 43, 63] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [30, 45, 46] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [30, 45, 63] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [30, 46, 63] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 45] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [33, 45, 63] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [33, 46, 63] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [34, 43, 63] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 45, 46] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [34, 45, 63] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [34, 46, 63] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [34, 51, 63] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [39, 43, 45] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [39, 43, 63] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [39, 45, 46] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [39, 45, 63] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [39, 46, 63] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [43, 45, 63] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [43, 46, 63] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [43, 51, 63] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [45, 46, 51] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [45, 46, 63] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [45, 51, 63] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [46, 51, 63] [] 0 0 (by decide))
  intro h30 h32 h47 h48 h62 h64 h78 h86 h91 h96 h103 h106 h110 h112 h124
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u47 := negOk (f:=f) (i:=47) (fun eq => h47 ((cell (p:=z) (x:=46) (s:=0) (by decide) (by decide)).mp eq))
  have u48 := posOk (f:=f) (i:=48) ((cell (p:=z) (x:=47) (s:=0) (by decide) (by decide)).mpr h48)
  have u62 := posOk (f:=f) (i:=62) ((cell (p:=z) (x:=61) (s:=0) (by decide) (by decide)).mpr h62)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u86 := posOk (f:=f) (i:=86) ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mpr h86)
  have u91 := posOk (f:=f) (i:=91) ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mpr h91)
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u110 := negOk (f:=f) (i:=110) (fun eq => h110 ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u4 := Z141
  have u68 := Z142
  have u14 := (R u78 Z652 78)
  have u22 := (R u86 Z1076 86)
  have u27 := (R u91 Z1341 91)
  have u42 := (R u106 Z2136 106)
  have u53 := Z2719
  have u117 := Z2720
  have u57 := Z2912
  have u121 := Z2913
  have u61 := (R u62 (R u57 (R u53 Z3110 53) 57) 62)
  have u126 := (R u62 Z3158 62)
  have good : Claims4 f s35470 := ⟨⟨⟨⟨⟨⟨(R u1 Z8 1),Z3446,(R Z7633 u30 30),(R u1 Z8 1)⟩,⟨Z737,(R Z4534 u103 103),Z737,Z737⟩,⟨Z1569,Z5686,Z1569,Z1569⟩,⟨Z2585,Z6798,Z2585,Z2585⟩⟩,⟨⟨(R u68 Z169 68),Z3725,(R Z7775 u64 64),(R u68 Z169 68)⟩,⟨Z956,Z4932,Z956,Z956⟩,⟨(R u4 Z1827 4),Z5974,(R u4 Z1827 4),(R u4 Z1827 4)⟩,⟨(R u117 Z2737 117),(R Z6989 u47 47),(R u117 Z2737 117),(R u117 Z2737 117)⟩⟩,⟨⟨(R u68 Z365 68),(R Z3930 u103 103),(R u68 Z365 68),(R u68 Z365 68)⟩,⟨Z1131,Z5223,Z1131,Z1131⟩,⟨Z2033,(R Z6232 u64 64),Z2033,Z2033⟩,⟨Z2911,(R Z7199 u47 47),Z2911,Z2911⟩⟩,⟨⟨(R u68 Z577 68),Z4278,(R u68 Z577 68),(R u68 Z577 68)⟩,⟨Z1326,Z5393,Z1326,Z1326⟩,⟨Z2230,(R (R Z6558 u30 30) u47 47),Z2230,Z2230⟩,⟨(R u62 (R (R Z3183 u30 30) u61 61) 62),(R Z7440 u110 110),(R u62 (R (R Z3183 u30 30) u61 61) 62),(R u62 (R (R Z3183 u30 30) u61 61) 62)⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3540,(R Z7672 u64 64),(R u65 Z26 65)⟩,⟨Z753,Z4600,Z753,Z753⟩,⟨(R u32 Z1623 32),(R Z5724 u103 103),(R u32 Z1623 32),(R u32 Z1623 32)⟩,⟨Z2646,(R Z6868 u64 64),Z2646,Z2646⟩⟩,⟨⟨(R u65 Z206 65),Z3763,(R (R Z7816 u47 47) u64 64),(R u65 Z206 65)⟩,⟨(R u68 Z1002 68),Z4971,(R u68 Z1002 68),(R u68 Z1002 68)⟩,⟨(R u68 Z1863 68),Z6038,(R u68 Z1863 68),(R u68 Z1863 68)⟩,⟨(R u53 Z2754 53),(R Z7026 u64 64),(R u53 Z2754 53),(R u53 Z2754 53)⟩⟩,⟨⟨(R u65 Z418 65),(R Z4077 u103 103),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨Z1164,(R Z5260 u103 103),Z1164,Z1164⟩,⟨(R (R Z2081 u103 103) u112 112),Z6322,(R (R Z2081 u103 103) u112 112),(R (R Z2081 u103 103) u112 112)⟩,⟨(R u121 Z2934 121),(R Z7264 u64 64),(R u121 Z2934 121),(R u121 Z2934 121)⟩⟩,⟨⟨(R Z620 u14 14),Z4375,(R Z620 u14 14),(R Z620 u14 14)⟩,⟨(R u91 Z1378 91),Z5527,(R u91 Z1378 91),(R u91 Z1378 91)⟩,⟨(R u106 Z2270 106),(R Z6642 u47 47),(R u106 Z2270 106),(R u106 Z2270 106)⟩,⟨Z3263,Z7459,Z3263,Z3263⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z64 65) 68),Z3595,Z7706,(R u68 (R u65 Z64 65) 68)⟩,⟨(R u1 Z823 1),Z4648,(R u1 Z823 1),(R u1 Z823 1)⟩,⟨Z1724,Z5802,Z1724,Z1724⟩,⟨Z2672,Z6911,Z2672,Z2672⟩⟩,⟨⟨(R u86 Z264 86),Z3829,(R (R Z7845 u64 64) u110 110),(R u86 Z264 86)⟩,⟨(R u117 (R u86 Z1056 86) 117),(R Z5006 u103 103),(R u117 (R u86 Z1056 86) 117),(R u117 (R u86 Z1056 86) 117)⟩,⟨Z1935,(R Z6098 u64 64),Z1935,Z1935⟩,⟨(R u53 Z2810 53),(R Z7081 u64 64),(R u53 Z2810 53),(R u53 Z2810 53)⟩⟩,⟨⟨(R u106 (R u78 Z473 78) 106),Z4189,(R u106 (R u78 Z473 78) 106),(R u106 (R u78 Z473 78) 106)⟩,⟨(R u32 Z1200 32),Z5309,(R u32 Z1200 32),(R u32 Z1200 32)⟩,⟨(R u121 Z2128 121),(R Z6398 u64 64),(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨(R u62 (R u57 Z2953 57) 62),(R Z7306 u64 64),(R u62 (R u57 Z2953 57) 62),(R u62 (R u57 Z2953 57) 62)⟩⟩,⟨⟨(R u78 Z681 78),(R Z4409 u124 124),(R u78 Z681 78),(R u78 Z681 78)⟩,⟨(R u32 Z1407 32),Z5560,(R u32 Z1407 32),(R u32 Z1407 32)⟩,⟨(R u48 Z2350 48),(R (R Z6697 u64 64) u110 110),(R u48 Z2350 48),(R u48 Z2350 48)⟩,⟨Z3352,(R (R Z7483 u47 47) u110 110),Z3352,Z3352⟩⟩⟩,⟨⟨⟨(R u4 Z152 4),Z3651,(R Z7735 u30 30),(R u4 Z152 4)⟩,⟨Z899,(R Z4711 u124 124),Z899,Z899⟩,⟨Z1777,(R Z5836 u124 124),Z1777,Z1777⟩,⟨(R Z2714 u124 124),Z6940,(R Z2714 u124 124),(R Z2714 u124 124)⟩⟩,⟨⟨(R Z329 u103 103),Z3874,(R Z329 u103 103),(R Z329 u103 103)⟩,⟨(R u86 Z1115 86),(R Z5044 u124 124),(R u86 Z1115 86),(R u86 Z1115 86)⟩,⟨(R Z1974 u110 110),(R Z6166 u64 64),(R Z1974 u110 110),(R Z1974 u110 110)⟩,⟨(R Z2881 u64 64),(R Z7166 u64 64),(R Z2881 u64 64),(R Z2881 u64 64)⟩⟩,⟨⟨Z532,Z4234,Z532,Z532⟩,⟨(R u121 Z1271 121),(R Z5360 u124 124),(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨Z2204,(R Z6482 u47 47),Z2204,Z2204⟩,⟨(R u121 (R u91 Z3040 91) 121),Z7412,(R u121 (R u91 Z3040 91) 121),(R u121 (R u91 Z3040 91) 121)⟩⟩,⟨⟨Z707,Z4496,Z707,Z707⟩,⟨Z1496,(R Z5655 u103 103),Z1496,Z1496⟩,⟨(R u48 Z2472 48),Z6740,(R u48 Z2472 48),(R u48 Z2472 48)⟩,⟨Z3390,Z7567,Z3390,Z3390⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3488,Z7641,(R u1 Z12 1)⟩,⟨Z741,(R Z4539 u103 103),Z741,Z741⟩,⟨(R u91 Z1592 91),Z5697,(R u91 Z1592 91),(R u91 Z1592 91)⟩,⟨Z2607,(R Z6826 u47 47),Z2607,Z2607⟩⟩,⟨⟨(R u68 Z173 68),Z3732,(R Z7784 u47 47),(R u68 Z173 68)⟩,⟨Z970,Z4938,Z970,Z970⟩,⟨(R u4 Z1834 4),(R Z5990 u30 30),(R u4 Z1834 4),(R u4 Z1834 4)⟩,⟨(R u117 Z2741 117),(R (R Z6998 u30 30) u47 47),(R u117 Z2741 117),(R u117 Z2741 117)⟩⟩,⟨⟨(R u68 Z372 68),Z4053,(R u68 Z372 68),(R u68 Z372 68)⟩,⟨Z1141,Z5229,Z1141,Z1141⟩,⟨(R u48 Z2039 48),Z6270,(R u48 Z2039 48),(R u48 Z2039 48)⟩,⟨(R u57 Z2918 57),(R Z7226 u64 64),(R u57 Z2918 57),(R u57 Z2918 57)⟩⟩,⟨⟨(R u68 Z586 68),Z4284,(R u68 Z586 68),(R u68 Z586 68)⟩,⟨Z1337,(R Z5405 u124 124),Z1337,Z1337⟩,⟨Z2237,Z6577,Z2237,Z2237⟩,⟨(R (R (R Z3234 u47 47) u61 61) u64 64),(R Z7444 u30 30),(R (R (R Z3234 u47 47) u61 61) u64 64),(R (R (R Z3234 u47 47) u61 61) u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3548,(R Z7678 u110 110),(R u65 Z30 65)⟩,⟨Z757,(R Z4612 u124 124),Z757,Z757⟩,⟨(R (R u32 Z1631 32) u64 64),(R Z5731 u103 103),(R (R u32 Z1631 32) u64 64),(R (R u32 Z1631 32) u64 64)⟩,⟨Z2659,(R (R Z6880 u64 64) u110 110),Z2659,Z2659⟩⟩,⟨⟨(R u65 Z213 65),Z3784,(R Z7822 u64 64),(R u65 Z213 65)⟩,⟨(R u68 Z1010 68),(R Z4976 u124 124),(R u68 Z1010 68),(R u68 Z1010 68)⟩,⟨(R u53 Z1879 53),Z6054,(R u53 Z1879 53),(R u53 Z1879 53)⟩,⟨(R u53 Z2759 53),(R (R Z7033 u64 64) u110 110),(R u53 Z2759 53),(R u53 Z2759 53)⟩⟩,⟨⟨(R u65 Z427 65),Z4088,(R u65 Z427 65),(R u65 Z427 65)⟩,⟨Z1174,(R Z5267 u103 103),Z1174,Z1174⟩,⟨(R u57 Z2097 57),(R Z6338 u47 47),(R u57 Z2097 57),(R u57 Z2097 57)⟩,⟨(R u121 Z2938 121),(R Z7279 u110 110),(R u121 Z2938 121),(R u121 Z2938 121)⟩⟩,⟨⟨(R u78 Z628 78),Z4385,(R u78 Z628 78),(R u78 Z628 78)⟩,⟨(R u91 Z1385 91),(R Z5533 u103 103),(R u91 Z1385 91),(R u91 Z1385 91)⟩,⟨(R (R Z2316 u47 47) u61 61),(R Z6658 u110 110),(R (R Z2316 u47 47) u61 61),(R (R Z2316 u47 47) u61 61)⟩,⟨(R (R (R Z3314 u96 96) u112 112) u126 126),(R Z7467 u64 64),(R (R (R Z3314 u96 96) u112 112) u126 126),(R (R (R Z3314 u96 96) u112 112) u126 126)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z90 1) 4),Z3615,(R Z7714 u110 110),(R u4 (R u1 Z90 1) 4)⟩,⟨(R u65 Z851 65),Z4679,(R u65 Z851 65),(R u65 Z851 65)⟩,⟨(R Z1737 u42 42),(R Z5811 u124 124),(R Z1737 u42 42),(R Z1737 u42 42)⟩,⟨Z2678,(R Z6916 u64 64),Z2678,Z2678⟩⟩,⟨⟨Z291,Z3840,(R (R (R Z7850 u47 47) u64 64) u110 110),Z291⟩,⟨(R u117 Z1064 117),(R Z5011 u103 103),(R u117 Z1064 117),(R u117 Z1064 117)⟩,⟨Z1942,Z6114,Z1942,Z1942⟩,⟨(R u53 Z2820 53),(R Z7117 u64 64),(R u53 Z2820 53),(R u53 Z2820 53)⟩⟩,⟨⟨(R u106 Z482 106),Z4198,(R u106 Z482 106),(R u106 Z482 106)⟩,⟨(R u86 Z1212 86),Z5331,(R u86 Z1212 86),(R u86 Z1212 86)⟩,⟨(R u106 Z2176 106),Z6422,(R u106 Z2176 106),(R u106 Z2176 106)⟩,⟨(R u121 (R u106 Z2982 106) 121),Z7344,(R u121 (R u106 Z2982 106) 121),(R u121 (R u106 Z2982 106) 121)⟩⟩,⟨⟨(R u78 Z689 78),Z4418,(R u78 Z689 78),(R u78 Z689 78)⟩,⟨(R Z1418 u27 27),Z5565,(R Z1418 u27 27),(R Z1418 u27 27)⟩,⟨Z2439,(R (R Z6706 u47 47) u64 64),Z2439,Z2439⟩,⟨Z3359,(R (R Z7487 u47 47) u64 64),Z3359,Z3359⟩⟩⟩,⟨⟨⟨(R u4 Z156 4),Z3682,(R (R Z7751 u30 30) u47 47),(R u4 Z156 4)⟩,⟨Z914,Z4719,Z914,Z914⟩,⟨Z1788,(R Z5857 u124 124),Z1788,Z1788⟩,⟨(R Z2718 u124 124),Z6944,(R Z2718 u124 124),(R Z2718 u124 124)⟩⟩,⟨⟨Z334,Z3878,Z334,Z334⟩,⟨(R u86 Z1119 86),Z5050,(R u86 Z1119 86),(R u86 Z1119 86)⟩,⟨Z1984,Z6178,Z1984,Z1984⟩,⟨Z2891,(R Z7172 u64 64),Z2891,Z2891⟩⟩,⟨⟨Z546,(R Z4243 u124 124),Z546,Z546⟩,⟨(R u121 Z1279 121),(R Z5367 u103 103),(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨(R Z2214 u47 47),(R Z6492 u64 64),(R Z2214 u47 47),(R Z2214 u47 47)⟩,⟨(R Z3074 u64 64),(R Z7424 u30 30),(R Z3074 u64 64),(R Z3074 u64 64)⟩⟩,⟨⟨Z713,(R Z4504 u124 124),Z713,Z713⟩,⟨(R u78 Z1532 78),(R (R Z5660 u103 103) u124 124),(R u78 Z1532 78),(R u78 Z1532 78)⟩,⟨(R (R u48 (R Z2479 u47 47) 48) u64 64),(R Z6778 u64 64),(R (R u48 (R Z2479 u47 47) 48) u64 64),(R (R u48 (R Z2479 u47 47) 48) u64 64)⟩,⟨Z3417,Z7583,Z3417,Z3417⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3495,Z7654,(R u1 Z16 1)⟩,⟨Z745,(R (R Z4543 u103 103) u124 124),Z745,Z745⟩,⟨(R u91 Z1596 91),(R Z5702 u124 124),(R u91 Z1596 91),(R u91 Z1596 91)⟩,⟨Z2611,Z6833,Z2611,Z2611⟩⟩,⟨⟨(R u1 Z180 1),Z3738,(R (R Z7791 u47 47) u110 110),(R u1 Z180 1)⟩,⟨(R u4 Z980 4),Z4944,(R u4 Z980 4),(R u4 Z980 4)⟩,⟨(R u68 Z1848 68),Z6006,(R u68 Z1848 68),(R u68 Z1848 68)⟩,⟨(R u117 Z2745 117),(R Z7008 u64 64),(R u117 Z2745 117),(R u117 Z2745 117)⟩⟩,⟨⟨(R u68 Z379 68),Z4058,(R u68 Z379 68),(R u68 Z379 68)⟩,⟨Z1153,Z5234,Z1153,Z1153⟩,⟨(R u48 Z2050 48),Z6294,(R u48 Z2050 48),(R u48 Z2050 48)⟩,⟨(R u57 Z2926 57),Z7242,(R u57 Z2926 57),(R u57 Z2926 57)⟩⟩,⟨⟨(R u68 Z592 68),Z4294,(R u68 Z592 68),(R u68 Z592 68)⟩,⟨(R u91 Z1368 91),Z5411,(R u91 Z1368 91),(R u91 Z1368 91)⟩,⟨Z2241,Z6606,Z2241,Z2241⟩,⟨Z3247,(R (R Z7450 u30 30) u47 47),Z3247,Z3247⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3566,(R Z7687 u64 64),(R u65 Z34 65)⟩,⟨(R u48 (R u32 Z768 32) 48),Z4628,(R u48 (R u32 Z768 32) 48),(R u48 (R u32 Z768 32) 48)⟩,⟨(R u65 Z1689 65),(R (R Z5744 u103 103) u124 124),(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨Z2663,(R Z6900 u64 64),Z2663,Z2663⟩⟩,⟨⟨Z225,Z3799,(R (R Z7831 u47 47) u64 64),Z225⟩,⟨(R u68 Z1016 68),Z4994,(R u68 Z1016 68),(R u68 Z1016 68)⟩,⟨(R u53 Z1888 53),Z6070,(R u53 Z1888 53),(R u53 Z1888 53)⟩,⟨(R u117 (R u86 Z2783 86) 117),Z7038,(R u117 (R u86 Z2783 86) 117),(R u117 (R u86 Z2783 86) 117)⟩⟩,⟨⟨Z436,Z4100,Z436,Z436⟩,⟨Z1178,Z5281,Z1178,Z1178⟩,⟨(R u121 (R u106 Z2112 106) 121),Z6350,(R u121 (R u106 Z2112 106) 121),(R u121 (R u106 Z2112 106) 121)⟩,⟨(R u121 Z2943 121),(R (R Z7287 u47 47) u110 110),(R u121 Z2943 121),(R u121 Z2943 121)⟩⟩,⟨⟨(R u78 Z633 78),Z4398,(R u78 Z633 78),(R u78 Z633 78)⟩,⟨(R u91 Z1389 91),(R Z5538 u103 103),(R u91 Z1389 91),(R u91 Z1389 91)⟩,⟨(R (R Z2321 u47 47) u61 61),(R Z6669 u64 64),(R (R Z2321 u47 47) u61 61),(R (R Z2321 u47 47) u61 61)⟩,⟨Z3319,(R Z7471 u47 47),Z3319,Z3319⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z116 65) 68),Z3633,(R Z7722 u64 64),(R u68 (R u65 Z116 65) 68)⟩,⟨Z879,Z4690,Z879,Z879⟩,⟨Z1744,Z5824,Z1744,Z1744⟩,⟨Z2684,(R Z6931 u64 64),Z2684,Z2684⟩⟩,⟨⟨Z303,Z3860,Z303,Z303⟩,⟨(R u86 Z1103 86),(R Z5026 u124 124),(R u86 Z1103 86),(R u86 Z1103 86)⟩,⟨Z1951,(R Z6130 u30 30),Z1951,Z1951⟩,⟨(R u117 Z2834 117),Z7126,(R u117 Z2834 117),(R u117 Z2834 117)⟩⟩,⟨⟨Z506,Z4208,Z506,Z506⟩,⟨Z1235,Z5336,Z1235,Z1235⟩,⟨(R (R u106 Z2183 106) u110 110),(R Z6434 u110 110),(R (R u106 Z2183 106) u110 110),(R (R u106 Z2183 106) u110 110)⟩,⟨(R u57 Z3002 57),(R Z7387 u64 64),(R u57 Z3002 57),(R u57 Z3002 57)⟩⟩,⟨⟨(R u78 Z699 78),(R Z4471 u103 103),(R u78 Z699 78),(R u78 Z699 78)⟩,⟨Z1447,Z5576,Z1447,Z1447⟩,⟨(R (R Z2448 u103 103) u112 112),Z6716,(R (R Z2448 u103 103) u112 112),(R (R Z2448 u103 103) u112 112)⟩,⟨Z3376,(R Z7511 u64 64),Z3376,Z3376⟩⟩⟩,⟨⟨⟨(R u68 Z161 68),Z3688,(R (R Z7758 u30 30) u64 64),(R u68 Z161 68)⟩,⟨(R Z938 u27 27),(R Z4728 u124 124),(R Z938 u27 27),(R Z938 u27 27)⟩,⟨(R Z1813 u103 103),Z5865,(R Z1813 u103 103),(R Z1813 u103 103)⟩,⟨(R u53 Z2725 53),Z6964,(R u53 Z2725 53),(R u53 Z2725 53)⟩⟩,⟨⟨(R u4 Z341 4),Z3882,(R u4 Z341 4),(R u4 Z341 4)⟩,⟨(R u86 Z1123 86),Z5194,(R u86 Z1123 86),(R u86 Z1123 86)⟩,⟨(R Z1999 u47 47),Z6202,(R Z1999 u47 47),(R Z1999 u47 47)⟩,⟨Z2903,(R Z7187 u64 64),Z2903,Z2903⟩⟩,⟨⟨(R u4 Z555 4),Z4258,(R u4 Z555 4),(R u4 Z555 4)⟩,⟨(R Z1309 u30 30),(R Z5372 u103 103),(R Z1309 u30 30),(R Z1309 u30 30)⟩,⟨Z2219,Z6514,Z2219,Z2219⟩,⟨(R u121 (R u117 Z3142 117) 121),(R Z7430 u110 110),(R u121 (R u117 Z3142 117) 121),(R u121 (R u117 Z3142 117) 121)⟩⟩,⟨⟨Z722,Z4512,Z722,Z722⟩,⟨(R u32 Z1555 32),Z5675,(R u32 Z1555 32),(R u32 Z1555 32)⟩,⟨(R u121 (R u117 Z2538 117) 121),Z6782,(R u121 (R u117 Z2538 117) 121),(R u121 (R u117 Z2538 117) 121)⟩,⟨Z3424,(R (R Z7596 u30 30) u64 64),Z3424,Z3424⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3503,Z7665,(R u65 Z22 65)⟩,⟨Z749,Z4590,Z749,Z749⟩,⟨(R Z1603 u96 96),(R Z5719 u103 103),(R Z1603 u96 96),(R Z1603 u96 96)⟩,⟨Z2634,(R Z6855 u64 64),Z2634,Z2634⟩⟩,⟨⟨(R u1 Z187 1),Z3758,Z7801,(R u1 Z187 1)⟩,⟨(R u4 Z987 4),Z4951,(R u4 Z987 4),(R u4 Z987 4)⟩,⟨(R u68 Z1857 68),Z6022,(R u68 Z1857 68),(R u68 Z1857 68)⟩,⟨(R u117 Z2750 117),(R Z7021 u64 64),(R u117 Z2750 117),(R u117 Z2750 117)⟩⟩,⟨⟨(R u1 Z392 1),Z4067,(R u1 Z392 1),(R u1 Z392 1)⟩,⟨Z1160,Z5253,Z1160,Z1160⟩,⟨(R (R Z2077 u103 103) u112 112),(R Z6310 u30 30),(R (R Z2077 u103 103) u112 112),(R (R Z2077 u103 103) u112 112)⟩,⟨(R u121 Z2930 121),(R (R Z7254 u30 30) u47 47),(R u121 Z2930 121),(R u121 Z2930 121)⟩⟩,⟨⟨Z613,(R Z4303 u124 124),Z613,Z613⟩,⟨(R u91 Z1374 91),(R Z5521 u103 103),(R u91 Z1374 91),(R u91 Z1374 91)⟩,⟨(R u48 Z2249 48),(R Z6626 u64 64),(R u48 Z2249 48),(R u48 Z2249 48)⟩,⟨Z3258,Z7455,Z3258,Z3258⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z38 1) 4),Z3589,(R (R Z7696 u30 30) u64 64),(R u4 (R u1 Z38 1) 4)⟩,⟨(R u78 Z786 78),Z4636,(R u78 Z786 78),(R u78 Z786 78)⟩,⟨(R u65 Z1703 65),Z5790,(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨Z2668,Z6906,Z2668,Z2668⟩⟩,⟨⟨(R (R Z253 u14 14) u22 22),Z3823,(R (R Z7837 u47 47) u110 110),(R (R Z253 u14 14) u22 22)⟩,⟨(R u53 Z1041 53),(R Z4999 u124 124),(R u53 Z1041 53),(R u53 Z1041 53)⟩,⟨(R u117 Z1914 117),Z6082,(R u117 Z1914 117),(R u117 Z1914 117)⟩,⟨Z2806,Z7071,Z2806,Z2806⟩⟩,⟨⟨(R (R Z465 u14 14) u42 42),(R Z4110 u124 124),(R (R Z465 u14 14) u42 42),(R (R Z465 u14 14) u42 42)⟩,⟨Z1182,(R Z5289 u124 124),Z1182,Z1182⟩,⟨(R u121 Z2121 121),Z6378,(R u121 Z2121 121),(R u121 Z2121 121)⟩,⟨(R u62 (R u57 Z2947 57) 62),(R Z7292 u64 64),(R u62 (R u57 Z2947 57) 62),(R u62 (R u57 Z2947 57) 62)⟩⟩,⟨⟨Z639,Z4405,Z639,Z639⟩,⟨(R u91 Z1393 91),Z5553,(R u91 Z1393 91),(R u91 Z1393 91)⟩,⟨(R Z2344 u110 110),Z6682,(R Z2344 u110 110),(R Z2344 u110 110)⟩,⟨Z3337,(R Z7475 u110 110),Z3337,Z3337⟩⟩⟩,⟨⟨⟨(R u4 Z145 4),Z3641,(R (R Z7729 u64 64) u110 110),(R u4 Z145 4)⟩,⟨(R Z890 u22 22),Z4706,(R Z890 u22 22),(R Z890 u22 22)⟩,⟨Z1761,(R Z5829 u124 124),Z1761,Z1761⟩,⟨Z2695,Z6935,Z2695,Z2695⟩⟩,⟨⟨Z310,Z3864,Z310,Z310⟩,⟨(R u86 Z1108 86),(R Z5033 u124 124),(R u86 Z1108 86),(R u86 Z1108 86)⟩,⟨Z1963,Z6146,Z1963,Z1963⟩,⟨(R u117 Z2847 117),Z7146,(R u117 Z2847 117),(R u117 Z2847 117)⟩⟩,⟨⟨(R Z518 u27 27),Z4220,(R Z518 u27 27),(R Z518 u27 27)⟩,⟨(R u57 Z1254 57),Z5355,(R u57 Z1254 57),(R u57 Z1254 57)⟩,⟨(R (R u106 Z2187 106) u110 110),(R Z6454 u30 30),(R (R u106 Z2187 106) u110 110),(R (R u106 Z2187 106) u110 110)⟩,⟨(R u121 Z3036 121),(R Z7397 u64 64),(R u121 Z3036 121),(R u121 Z3036 121)⟩⟩,⟨⟨(R (R u78 Z703 78) u110 110),Z4484,(R (R u78 Z703 78) u110 110),(R (R u78 Z703 78) u110 110)⟩,⟨(R (R Z1471 u30 30) u61 61),(R Z5581 u124 124),(R (R Z1471 u30 30) u61 61),(R (R Z1471 u30 30) u61 61)⟩,⟨(R (R Z2452 u103 103) u112 112),(R Z6730 u64 64),(R (R Z2452 u103 103) u112 112),(R (R Z2452 u103 103) u112 112)⟩,⟨Z3384,Z7540,Z3384,Z3384⟩⟩⟩,⟨⟨⟨(R u68 Z165 68),Z3716,(R (R (R Z7763 u30 30) u47 47) u110 110),(R u68 Z165 68)⟩,⟨(R Z943 u27 27),(R Z4926 u103 103),(R Z943 u27 27),(R Z943 u27 27)⟩,⟨(R Z1817 u103 103),Z5958,(R Z1817 u103 103),(R Z1817 u103 103)⟩,⟨(R u53 Z2731 53),Z6976,(R u53 Z2731 53),(R u53 Z2731 53)⟩⟩,⟨⟨(R u4 Z351 4),Z3886,(R u4 Z351 4),(R u4 Z351 4)⟩,⟨(R u86 Z1127 86),Z5200,(R u86 Z1127 86),(R u86 Z1127 86)⟩,⟨(R Z2003 u47 47),(R Z6218 u110 110),(R Z2003 u47 47),(R Z2003 u47 47)⟩,⟨Z2907,Z7193,Z2907,Z2907⟩⟩,⟨⟨(R u4 Z563 4),Z4268,(R u4 Z563 4),(R u4 Z563 4)⟩,⟨Z1315,Z5386,Z1315,Z1315⟩,⟨Z2223,(R Z6532 u64 64),Z2223,Z2223⟩,⟨(R (R u62 (R Z3179 u61 61) 62) u64 64),Z7435,(R (R u62 (R Z3179 u61 61) 62) u64 64),(R (R u62 (R Z3179 u61 61) 62) u64 64)⟩⟩,⟨⟨Z733,(R Z4523 u103 103),Z733,Z733⟩,⟨(R u32 Z1562 32),Z5681,(R u32 Z1562 32),(R u32 Z1562 32)⟩,⟨Z2560,Z6787,Z2560,Z2560⟩,⟨Z3430,(R Z7622 u64 64),Z3430,Z3430⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3462,Z7637,(R u1 Z9 1)⟩,⟨Z738,(R Z4536 u103 103),Z738,Z738⟩,⟨Z1573,Z5693,Z1573,Z1573⟩,⟨Z2598,Z6807,Z2598,Z2598⟩⟩,⟨⟨(R u68 Z170 68),Z3726,(R Z7781 u64 64),(R u68 Z170 68)⟩,⟨(R u91 Z958 91),Z4933,(R u91 Z958 91),(R u91 Z958 91)⟩,⟨(R u4 Z1828 4),Z5978,(R u4 Z1828 4),(R u4 Z1828 4)⟩,⟨(R u117 Z2738 117),Z6990,(R u117 Z2738 117),(R u117 Z2738 117)⟩⟩,⟨⟨(R u68 Z366 68),Z3939,(R u68 Z366 68),(R u68 Z366 68)⟩,⟨Z1132,(R Z5224 u103 103),Z1132,Z1132⟩,⟨(R u48 Z2035 48),Z6234,(R u48 Z2035 48),(R u48 Z2035 48)⟩,⟨(R u57 Z2914 57),Z7200,(R u57 Z2914 57),(R u57 Z2914 57)⟩⟩,⟨⟨(R u68 Z580 68),Z4280,(R u68 Z580 68),(R u68 Z580 68)⟩,⟨Z1328,(R Z5394 u124 124),Z1328,Z1328⟩,⟨Z2233,(R Z6562 u30 30),Z2233,Z2233⟩,⟨Z3211,(R Z7441 u47 47),Z3211,Z3211⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3542,Z7673,(R u65 Z27 65)⟩,⟨Z754,Z4604,Z754,Z754⟩,⟨(R (R u32 (R Z1628 u30 30) 32) u64 64),(R Z5727 u103 103),(R (R u32 (R Z1628 u30 30) 32) u64 64),(R (R u32 (R Z1628 u30 30) 32) u64 64)⟩,⟨Z2647,Z6872,Z2647,Z2647⟩⟩,⟨⟨(R u65 Z207 65),Z3776,(R Z7817 u64 64),(R u65 Z207 65)⟩,⟨(R u68 Z1004 68),Z4973,(R u68 Z1004 68),(R u68 Z1004 68)⟩,⟨(R u68 Z1864 68),Z6042,(R u68 Z1864 68),(R u68 Z1864 68)⟩,⟨(R u62 (R u53 Z2755 53) 62),(R Z7027 u110 110),(R u62 (R u53 Z2755 53) 62),(R u62 (R u53 Z2755 53) 62)⟩⟩,⟨⟨(R u65 Z421 65),(R Z4078 u103 103),(R u65 Z421 65),(R u65 Z421 65)⟩,⟨Z1165,(R Z5263 u103 103),Z1165,Z1165⟩,⟨(R Z2082 u112 112),Z6326,(R Z2082 u112 112),(R Z2082 u112 112)⟩,⟨(R u121 Z2935 121),(R Z7271 u64 64),(R u121 Z2935 121),(R u121 Z2935 121)⟩⟩,⟨⟨(R Z621 u14 14),Z4376,(R Z621 u14 14),(R Z621 u14 14)⟩,⟨(R u91 Z1379 91),Z5528,(R u91 Z1379 91),(R u91 Z1379 91)⟩,⟨(R u106 Z2272 106),Z6646,(R u106 Z2272 106),(R u106 Z2272 106)⟩,⟨(R (R (R Z3311 u112 112) u124 124) u126 126),(R Z7460 u64 64),(R (R (R Z3311 u112 112) u124 124) u126 126),(R (R (R Z3311 u112 112) u124 124) u126 126)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z65 65) 68),Z3596,(R Z7709 u47 47),(R u68 (R u65 Z65 65) 68)⟩,⟨(R u65 Z840 65),Z4674,(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R Z1734 u42 42),(R Z5804 u124 124),(R Z1734 u42 42),(R Z1734 u42 42)⟩,⟨Z2674,Z6912,Z2674,Z2674⟩⟩,⟨⟨(R u86 (R u78 Z268 78) 86),Z3830,(R (R Z7847 u47 47) u64 64),(R u86 (R u78 Z268 78) 86)⟩,⟨(R u117 (R u86 Z1058 86) 117),(R Z5007 u103 103),(R u117 (R u86 Z1058 86) 117),(R u117 (R u86 Z1058 86) 117)⟩,⟨Z1937,(R Z6100 u64 64),Z1937,Z1937⟩,⟨(R u53 Z2817 53),Z7083,(R u53 Z2817 53),(R u53 Z2817 53)⟩⟩,⟨⟨(R u106 Z476 106),Z4190,(R u106 Z476 106),(R u106 Z476 106)⟩,⟨(R u32 Z1202 32),(R Z5311 u124 124),(R u32 Z1202 32),(R u32 Z1202 32)⟩,⟨(R u106 Z2164 106),Z6402,(R u106 Z2164 106),(R u106 Z2164 106)⟩,⟨(R u57 Z2955 57),Z7332,(R u57 Z2955 57),(R u57 Z2955 57)⟩⟩,⟨⟨(R u78 Z683 78),(R Z4410 u124 124),(R u78 Z683 78),(R u78 Z683 78)⟩,⟨Z1409,Z5561,Z1409,Z1409⟩,⟨(R u62 (R u48 Z2351 48) 62),(R (R Z6698 u64 64) u110 110),(R u62 (R u48 Z2351 48) 62),(R u62 (R u48 Z2351 48) 62)⟩,⟨Z3353,(R Z7484 u110 110),Z3353,Z3353⟩⟩⟩,⟨⟨⟨(R u4 Z153 4),Z3671,(R Z7736 u30 30),(R u4 Z153 4)⟩,⟨(R u86 Z901 86),(R Z4712 u124 124),(R u86 Z901 86),(R u86 Z901 86)⟩,⟨Z1779,Z5853,Z1779,Z1779⟩,⟨Z2715,Z6941,Z2715,Z2715⟩⟩,⟨⟨(R Z330 u103 103),Z3875,(R Z330 u103 103),(R Z330 u103 103)⟩,⟨(R u86 Z1116 86),Z5046,(R u86 Z1116 86),(R u86 Z1116 86)⟩,⟨(R Z1975 u110 110),(R Z6168 u64 64),(R Z1975 u110 110),(R Z1975 u110 110)⟩,⟨(R Z2883 u64 64),(R (R Z7167 u47 47) u110 110),(R Z2883 u64 64),(R Z2883 u64 64)⟩⟩,⟨⟨(R u91 Z535 91),Z4236,(R u91 Z535 91),(R u91 Z535 91)⟩,⟨(R u121 (R u91 Z1274 91) 121),Z5362,(R u121 (R u91 Z1274 91) 121),(R u121 (R u91 Z1274 91) 121)⟩,⟨Z2209,Z6486,Z2209,Z2209⟩,⟨(R u121 (R u91 Z3041 91) 121),Z7414,(R u121 (R u91 Z3041 91) 121),(R u121 (R u91 Z3041 91) 121)⟩⟩,⟨⟨Z708,Z4498,Z708,Z708⟩,⟨Z1498,(R Z5657 u103 103),Z1498,Z1498⟩,⟨(R (R u48 (R Z2475 u47 47) 48) u64 64),(R Z6747 u64 64),(R (R u48 (R Z2475 u47 47) 48) u64 64),(R (R u48 (R Z2475 u47 47) 48) u64 64)⟩,⟨Z3412,(R Z7574 u110 110),Z3412,Z3412⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3489,(R Z7642 u64 64),(R u1 Z13 1)⟩,⟨Z742,(R Z4540 u103 103),Z742,Z742⟩,⟨Z1593,Z5698,Z1593,Z1593⟩,⟨Z2608,(R Z6828 u64 64),Z2608,Z2608⟩⟩,⟨⟨(R u68 Z174 68),Z3733,(R Z7786 u64 64),(R u68 Z174 68)⟩,⟨(R u4 Z973 4),Z4940,(R u4 Z973 4),(R u4 Z973 4)⟩,⟨(R u4 Z1836 4),Z5994,(R u4 Z1836 4),(R u4 Z1836 4)⟩,⟨(R u117 Z2742 117),(R (R Z7000 u30 30) u64 64),(R u117 Z2742 117),(R u117 Z2742 117)⟩⟩,⟨⟨(R u68 Z373 68),Z4055,(R u68 Z373 68),(R u68 Z373 68)⟩,⟨Z1143,Z5230,Z1143,Z1143⟩,⟨(R u48 Z2044 48),(R Z6278 u110 110),(R u48 Z2044 48),(R u48 Z2044 48)⟩,⟨(R u57 Z2920 57),Z7229,(R u57 Z2920 57),(R u57 Z2920 57)⟩⟩,⟨⟨(R u68 Z587 68),Z4289,(R u68 Z587 68),(R u68 Z587 68)⟩,⟨Z1338,Z5407,Z1338,Z1338⟩,⟨Z2238,Z6578,Z2238,Z2238⟩,⟨(R (R (R Z3235 u47 47) u61 61) u64 64),(R Z7447 u30 30),(R (R (R Z3235 u47 47) u61 61) u64 64),(R (R (R Z3235 u47 47) u61 61) u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3550,(R Z7681 u64 64),(R u65 Z31 65)⟩,⟨Z758,Z4618,Z758,Z758⟩,⟨(R (R u32 (R Z1632 u30 30) 32) u64 64),(R Z5738 u103 103),(R (R u32 (R Z1632 u30 30) 32) u64 64),(R (R u32 (R Z1632 u30 30) 32) u64 64)⟩,⟨Z2660,(R (R Z6882 u47 47) u64 64),Z2660,Z2660⟩⟩,⟨⟨(R u65 Z214 65),Z3787,(R Z7826 u64 64),(R u65 Z214 65)⟩,⟨(R u68 Z1012 68),Z4978,(R u68 Z1012 68),(R u68 Z1012 68)⟩,⟨(R u53 Z1883 53),Z6058,(R u53 Z1883 53),(R u53 Z1883 53)⟩,⟨(R u62 (R u53 Z2761 53) 62),(R Z7034 u47 47),(R u62 (R u53 Z2761 53) 62),(R u62 (R u53 Z2761 53) 62)⟩⟩,⟨⟨(R u65 Z428 65),Z4090,(R u65 Z428 65),(R u65 Z428 65)⟩,⟨Z1175,Z5277,Z1175,Z1175⟩,⟨(R u57 Z2099 57),Z6342,(R u57 Z2099 57),(R u57 Z2099 57)⟩,⟨(R u121 Z2939 121),(R Z7280 u47 47),(R u121 Z2939 121),(R u121 Z2939 121)⟩⟩,⟨⟨(R u78 Z629 78),Z4387,(R u78 Z629 78),(R u78 Z629 78)⟩,⟨(R u91 Z1386 91),(R Z5534 u103 103),(R u91 Z1386 91),(R u91 Z1386 91)⟩,⟨(R (R Z2318 u47 47) u61 61),(R Z6661 u47 47),(R (R Z2318 u47 47) u61 61),(R (R Z2318 u47 47) u61 61)⟩,⟨(R (R (R Z3315 u96 96) u112 112) u124 124),Z7468,(R (R (R Z3315 u96 96) u112 112) u124 124),(R (R (R Z3315 u96 96) u112 112) u124 124)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z91 1) 4),Z3619,Z7716,(R u4 (R u1 Z91 1) 4)⟩,⟨Z859,(R Z4682 u124 124),Z859,Z859⟩,⟨(R Z1738 u42 42),Z5813,(R Z1738 u42 42),(R Z1738 u42 42)⟩,⟨Z2680,Z6917,Z2680,Z2680⟩⟩,⟨⟨Z295,Z3854,(R (R Z7851 u64 64) u110 110),Z295⟩,⟨(R u117 Z1065 117),Z5021,(R u117 Z1065 117),(R u117 Z1065 117)⟩,⟨Z1945,Z6118,Z1945,Z1945⟩,⟨(R u53 Z2821 53),Z7120,(R u53 Z2821 53),(R u53 Z2821 53)⟩⟩,⟨⟨(R u106 (R u78 Z485 78) 106),Z4199,(R u106 (R u78 Z485 78) 106),(R u106 (R u78 Z485 78) 106)⟩,⟨(R u86 Z1221 86),Z5332,(R u86 Z1221 86),(R u86 Z1221 86)⟩,⟨(R u106 Z2177 106),Z6425,(R u106 Z2177 106),(R u106 Z2177 106)⟩,⟨Z2999,(R (R Z7361 u30 30) u64 64),Z2999,Z2999⟩⟩,⟨⟨(R u78 Z690 78),Z4420,(R u78 Z690 78),(R u78 Z690 78)⟩,⟨(R u91 Z1422 91),Z5572,(R u91 Z1422 91),(R u91 Z1422 91)⟩,⟨Z2440,(R (R Z6708 u47 47) u64 64),Z2440,Z2440⟩,⟨Z3372,(R Z7488 u64 64),Z3372,Z3372⟩⟩⟩,⟨⟨⟨(R u4 Z157 4),Z3683,(R (R Z7753 u30 30) u64 64),(R u4 Z157 4)⟩,⟨Z917,Z4720,Z917,Z917⟩,⟨Z1789,Z5859,Z1789,Z1789⟩,⟨(R u53 Z2721 53),(R Z6945 u64 64),(R u53 Z2721 53),(R u53 Z2721 53)⟩⟩,⟨⟨(R u4 Z335 4),Z3879,(R u4 Z335 4),(R u4 Z335 4)⟩,⟨(R u86 Z1120 86),(R Z5051 u124 124),(R u86 Z1120 86),(R u86 Z1120 86)⟩,⟨Z1990,Z6182,Z1990,Z1990⟩,⟨Z2893,Z7173,Z2893,Z2893⟩⟩,⟨⟨(R u4 Z548 4),(R Z4244 u124 124),(R u4 Z548 4),(R u4 Z548 4)⟩,⟨(R u121 Z1280 121),(R Z5368 u103 103),(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨(R Z2215 u47 47),(R Z6494 u30 30),(R Z2215 u47 47),(R Z2215 u47 47)⟩,⟨(R Z3075 u64 64),Z7425,(R Z3075 u64 64),(R Z3075 u64 64)⟩⟩,⟨⟨Z716,Z4509,Z716,Z716⟩,⟨(R u86 (R u78 Z1534 78) 86),(R Z5662 u103 103),(R u86 (R u78 Z1534 78) 86),(R u86 (R u78 Z1534 78) 86)⟩,⟨(R u57 (R u53 Z2512 53) 57),Z6779,(R u57 (R u53 Z2512 53) 57),(R u57 (R u53 Z2512 53) 57)⟩,⟨Z3418,(R Z7584 u110 110),Z3418,Z3418⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3498,(R Z7656 u110 110),(R u1 Z18 1)⟩,⟨Z746,(R (R Z4544 u103 103) u124 124),Z746,Z746⟩,⟨(R u91 Z1597 91),Z5704,(R u91 Z1597 91),(R u91 Z1597 91)⟩,⟨Z2613,Z6837,Z2613,Z2613⟩⟩,⟨⟨(R u1 Z181 1),Z3739,(R (R Z7793 u64 64) u110 110),(R u1 Z181 1)⟩,⟨(R u4 Z982 4),Z4947,(R u4 Z982 4),(R u4 Z982 4)⟩,⟨(R u68 Z1851 68),Z6010,(R u68 Z1851 68),(R u68 Z1851 68)⟩,⟨(R u117 Z2747 117),Z7010,(R u117 Z2747 117),(R u117 Z2747 117)⟩⟩,⟨⟨Z384,Z4059,Z384,Z384⟩,⟨Z1155,(R Z5247 u103 103),Z1155,Z1155⟩,⟨Z2053,Z6298,Z2053,Z2053⟩,⟨(R u57 Z2927 57),(R Z7245 u47 47),(R u57 Z2927 57),(R u57 Z2927 57)⟩⟩,⟨⟨Z595,Z4296,Z595,Z595⟩,⟨(R u91 Z1370 91),(R Z5412 u124 124),(R u91 Z1370 91),(R u91 Z1370 91)⟩,⟨Z2242,(R Z6614 u110 110),Z2242,Z2242⟩,⟨Z3254,(R (R Z7452 u30 30) u64 64),Z3254,Z3254⟩⟩⟩,⟨⟨⟨Z35,Z3568,(R Z7688 u30 30),Z35⟩,⟨(R u48 (R u32 Z777 32) 48),Z4632,(R u48 (R u32 Z777 32) 48),(R u48 (R u32 Z777 32) 48)⟩,⟨(R u65 Z1692 65),(R Z5746 u103 103),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨Z2665,Z6901,Z2665,Z2665⟩⟩,⟨⟨Z228,Z3801,(R Z7832 u64 64),Z228⟩,⟨Z1023,Z4996,Z1023,Z1023⟩,⟨(R u117 Z1903 117),Z6074,(R u117 Z1903 117),(R u117 Z1903 117)⟩,⟨(R u117 Z2785 117),Z7042,(R u117 Z2785 117),(R u117 Z2785 117)⟩⟩,⟨⟨Z440,Z4104,Z440,Z440⟩,⟨Z1179,(R Z5282 u124 124),Z1179,Z1179⟩,⟨(R u121 (R u106 Z2115 106) 121),Z6354,(R u121 (R u106 Z2115 106) 121),(R u121 (R u106 Z2115 106) 121)⟩,⟨(R u121 Z2944 121),(R (R Z7289 u64 64) u110 110),(R u121 Z2944 121),(R u121 Z2944 121)⟩⟩,⟨⟨(R u78 Z634 78),Z4400,(R u78 Z634 78),(R u78 Z634 78)⟩,⟨(R u91 Z1390 91),(R (R Z5539 u103 103) u124 124),(R u91 Z1390 91),(R u91 Z1390 91)⟩,⟨Z2336,(R Z6670 u64 64),Z2336,Z2336⟩,⟨Z3321,Z7472,Z3321,Z3321⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z117 65) 68),Z3635,Z7725,(R u68 (R u65 Z117 65) 68)⟩,⟨(R Z885 u22 22),Z4692,(R Z885 u22 22),(R Z885 u22 22)⟩,⟨(R u106 Z1746 106),(R Z5825 u124 124),(R u106 Z1746 106),(R u106 Z1746 106)⟩,⟨Z2689,Z6932,Z2689,Z2689⟩⟩,⟨⟨Z304,Z3861,Z304,Z304⟩,⟨(R u86 Z1104 86),Z5030,(R u86 Z1104 86),(R u86 Z1104 86)⟩,⟨Z1954,Z6138,Z1954,Z1954⟩,⟨(R u117 Z2836 117),(R Z7127 u64 64),(R u117 Z2836 117),(R u117 Z2836 117)⟩⟩,⟨⟨(R Z514 u27 27),(R Z4210 u103 103),(R Z514 u27 27),(R Z514 u27 27)⟩,⟨(R u57 Z1242 57),(R Z5337 u124 124),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨(R (R u106 Z2184 106) u110 110),Z6442,(R (R u106 Z2184 106) u110 110),(R (R u106 Z2184 106) u110 110)⟩,⟨(R u57 Z3010 57),(R Z7391 u64 64),(R u57 Z3010 57),(R u57 Z3010 57)⟩⟩,⟨⟨(R (R u78 Z700 78) u110 110),(R Z4472 u103 103),(R (R u78 Z700 78) u110 110),(R (R u78 Z700 78) u110 110)⟩,⟨Z1461,Z5577,Z1461,Z1461⟩,⟨(R (R Z2449 u103 103) u112 112),Z6717,(R (R Z2449 u103 103) u112 112),(R (R Z2449 u103 103) u112 112)⟩,⟨Z3378,Z7520,Z3378,Z3378⟩⟩⟩,⟨⟨⟨(R u68 Z162 68),Z3689,(R (R Z7759 u30 30) u110 110),(R u68 Z162 68)⟩,⟨Z940,Z4921,Z940,Z940⟩,⟨(R Z1814 u103 103),(R Z5867 u124 124),(R Z1814 u103 103),(R Z1814 u103 103)⟩,⟨(R u53 Z2726 53),Z6965,(R u53 Z2726 53),(R u53 Z2726 53)⟩⟩,⟨⟨(R u4 Z345 4),Z3883,(R u4 Z345 4),(R u4 Z345 4)⟩,⟨(R u86 Z1124 86),Z5196,(R u86 Z1124 86),(R u86 Z1124 86)⟩,⟨Z2000,Z6206,Z2000,Z2000⟩,⟨Z2904,Z7190,Z2904,Z2904⟩⟩,⟨⟨(R u4 Z557 4),Z4260,(R u4 Z557 4),(R u4 Z557 4)⟩,⟨(R Z1310 u30 30),Z5382,(R Z1310 u30 30),(R Z1310 u30 30)⟩,⟨Z2220,(R Z6518 u110 110),Z2220,Z2220⟩,⟨(R u121 (R u117 Z3148 117) 121),(R Z7431 u47 47),(R u121 (R u117 Z3148 117) 121),(R u121 (R u117 Z3148 117) 121)⟩⟩,⟨⟨(R Z729 u47 47),(R Z4518 u103 103),(R Z729 u47 47),(R Z729 u47 47)⟩,⟨(R u32 Z1556 32),Z5676,(R u32 Z1556 32),(R u32 Z1556 32)⟩,⟨(R u121 (R u117 Z2544 117) 121),Z6784,(R u121 (R u117 Z2544 117) 121),(R u121 (R u117 Z2544 117) 121)⟩,⟨Z3425,(R Z7604 u64 64),Z3425,Z3425⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3505,(R Z7666 u64 64),(R u65 Z23 65)⟩,⟨Z750,Z4592,Z750,Z750⟩,⟨(R u32 Z1611 32),(R Z5720 u103 103),(R u32 Z1611 32),(R u32 Z1611 32)⟩,⟨Z2635,Z6857,Z2635,Z2635⟩⟩,⟨⟨(R u1 Z192 1),Z3759,Z7806,(R u1 Z192 1)⟩,⟨(R u4 Z989 4),Z4967,(R u4 Z989 4),(R u4 Z989 4)⟩,⟨(R u68 Z1859 68),(R Z6026 u64 64),(R u68 Z1859 68),(R u68 Z1859 68)⟩,⟨(R u117 Z2751 117),Z7022,(R u117 Z2751 117),(R u117 Z2751 117)⟩⟩,⟨⟨(R u1 Z398 1),Z4068,(R u1 Z398 1),(R u1 Z398 1)⟩,⟨Z1161,Z5254,Z1161,Z1161⟩,⟨(R (R Z2078 u103 103) u112 112),Z6314,(R (R Z2078 u103 103) u112 112),(R (R Z2078 u103 103) u112 112)⟩,⟨(R u121 Z2931 121),(R (R Z7256 u30 30) u64 64),(R u121 Z2931 121),(R u121 Z2931 121)⟩⟩,⟨⟨Z615,(R Z4304 u124 124),Z615,Z615⟩,⟨(R u91 Z1375 91),Z5523,(R u91 Z1375 91),(R u91 Z1375 91)⟩,⟨(R u48 Z2259 48),Z6630,(R u48 Z2259 48),(R u48 Z2259 48)⟩,⟨Z3259,Z7456,Z3259,Z3259⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z39 1) 4),Z3591,Z7699,(R u4 (R u1 Z39 1) 4)⟩,⟨(R (R Z809 u96 96) u112 112),(R Z4638 u124 124),(R (R Z809 u96 96) u112 112),(R (R Z809 u96 96) u112 112)⟩,⟨Z1706,Z5791,Z1706,Z1706⟩,⟨Z2669,(R Z6907 u30 30),Z2669,Z2669⟩⟩,⟨⟨(R (R Z254 u14 14) u22 22),Z3826,(R (R Z7839 u64 64) u110 110),(R (R Z254 u14 14) u22 22)⟩,⟨(R u53 Z1043 53),Z5001,(R u53 Z1043 53),(R u53 Z1043 53)⟩,⟨(R u117 Z1917 117),(R Z6086 u110 110),(R u117 Z1917 117),(R u117 Z1917 117)⟩,⟨(R u53 Z2807 53),Z7073,(R u53 Z2807 53),(R u53 Z2807 53)⟩⟩,⟨⟨(R (R Z466 u14 14) u42 42),(R Z4112 u124 124),(R (R Z466 u14 14) u42 42),(R (R Z466 u14 14) u42 42)⟩,⟨(R u32 Z1187 32),Z5291,(R u32 Z1187 32),(R u32 Z1187 32)⟩,⟨(R u121 Z2123 121),Z6382,(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨(R u57 Z2948 57),Z7296,(R u57 Z2948 57),(R u57 Z2948 57)⟩⟩,⟨⟨Z651,Z4406,Z651,Z651⟩,⟨Z1394,Z5554,Z1394,Z1394⟩,⟨(R Z2345 u110 110),(R Z6685 u64 64),(R Z2345 u110 110),(R Z2345 u110 110)⟩,⟨Z3339,(R Z7476 u47 47),Z3339,Z3339⟩⟩⟩,⟨⟨⟨(R u4 Z146 4),Z3642,(R Z7730 u47 47),(R u4 Z146 4)⟩,⟨(R u86 Z891 86),Z4708,(R u86 Z891 86),(R u86 Z891 86)⟩,⟨Z1765,Z5831,Z1765,Z1765⟩,⟨Z2698,(R Z6936 u30 30),Z2698,Z2698⟩⟩,⟨⟨Z315,Z3866,Z315,Z315⟩,⟨(R u86 Z1110 86),Z5035,(R u86 Z1110 86),(R u86 Z1110 86)⟩,⟨Z1966,(R Z6154 u110 110),Z1966,Z1966⟩,⟨Z2859,(R Z7149 u47 47),Z2859,Z2859⟩⟩,⟨⟨(R Z519 u27 27),Z4222,(R Z519 u27 27),(R Z519 u27 27)⟩,⟨(R u121 (R u91 Z1265 91) 121),Z5357,(R u121 (R u91 Z1265 91) 121),(R u121 (R u91 Z1265 91) 121)⟩,⟨(R (R u106 Z2188 106) u110 110),Z6469,(R (R u106 Z2188 106) u110 110),(R (R u106 Z2188 106) u110 110)⟩,⟨(R u121 Z3037 121),Z7399,(R u121 Z3037 121),(R u121 Z3037 121)⟩⟩,⟨⟨(R (R u78 Z704 78) u110 110),Z4490,(R (R u78 Z704 78) u110 110),(R (R u78 Z704 78) u110 110)⟩,⟨(R (R Z1472 u30 30) u61 61),Z5583,(R (R Z1472 u30 30) u61 61),(R (R Z1472 u30 30) u61 61)⟩,⟨(R u48 Z2465 48),Z6733,(R u48 Z2465 48),(R u48 Z2465 48)⟩,⟨Z3385,(R Z7551 u64 64),Z3385,Z3385⟩⟩⟩,⟨⟨⟨(R u68 Z166 68),Z3718,(R (R (R Z7765 u30 30) u64 64) u110 110),(R u68 Z166 68)⟩,⟨(R u91 Z945 91),Z4928,(R u91 Z945 91),(R u91 Z945 91)⟩,⟨Z1818,Z5962,Z1818,Z1818⟩,⟨(R u53 Z2732 53),(R Z6981 u64 64),(R u53 Z2732 53),(R u53 Z2732 53)⟩⟩,⟨⟨(R u4 Z352 4),Z3898,(R u4 Z352 4),(R u4 Z352 4)⟩,⟨(R u86 Z1128 86),Z5202,(R u86 Z1128 86),(R u86 Z1128 86)⟩,⟨Z2030,(R Z6222 u47 47),Z2030,Z2030⟩,⟨Z2908,Z7196,Z2908,Z2908⟩⟩,⟨⟨(R u4 Z564 4),(R Z4269 u103 103),(R u4 Z564 4),(R u4 Z564 4)⟩,⟨Z1319,(R Z5387 u124 124),Z1319,Z1319⟩,⟨Z2224,(R Z6538 u30 30),Z2224,Z2224⟩,⟨(R (R u62 (R (R Z3180 u30 30) u61 61) 62) u64 64),Z7436,(R (R u62 (R (R Z3180 u30 30) u61 61) 62) u64 64),(R (R u62 (R (R Z3180 u30 30) u61 61) 62) u64 64)⟩⟩,⟨⟨Z734,(R Z4524 u103 103),Z734,Z734⟩,⟨(R u32 Z1563 32),Z5682,(R u32 Z1563 32),(R u32 Z1563 32)⟩,⟨Z2576,(R Z6790 u47 47),Z2576,Z2576⟩,⟨Z3441,(R Z7626 u64 64),Z3441,Z3441⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z10 1),Z3465,(R Z7639 u110 110),(R u1 Z10 1)⟩,⟨Z739,(R Z4537 u103 103),Z739,Z739⟩,⟨(R u91 Z1590 91),Z5694,(R u91 Z1590 91),(R u91 Z1590 91)⟩,⟨Z2601,Z6821,Z2601,Z2601⟩⟩,⟨⟨(R u68 Z171 68),Z3727,Z7782,(R u68 Z171 68)⟩,⟨(R u91 Z961 91),(R Z4934 u124 124),(R u91 Z961 91),(R u91 Z961 91)⟩,⟨(R u4 Z1831 4),Z5982,(R u4 Z1831 4),(R u4 Z1831 4)⟩,⟨(R u117 Z2739 117),(R Z6991 u64 64),(R u117 Z2739 117),(R u117 Z2739 117)⟩⟩,⟨⟨(R u68 Z367 68),Z3950,(R u68 Z367 68),(R u68 Z367 68)⟩,⟨Z1135,Z5226,Z1135,Z1135⟩,⟨Z2036,Z6262,Z2036,Z2036⟩,⟨(R u57 Z2916 57),(R Z7201 u64 64),(R u57 Z2916 57),(R u57 Z2916 57)⟩⟩,⟨⟨(R u68 Z581 68),Z4282,(R u68 Z581 68),(R u68 Z581 68)⟩,⟨Z1335,Z5396,Z1335,Z1335⟩,⟨Z2235,(R (R Z6566 u30 30) u64 64),Z2235,Z2235⟩,⟨(R (R (R Z3232 u47 47) u61 61) u64 64),Z7442,(R (R (R Z3232 u47 47) u61 61) u64 64),(R (R (R Z3232 u47 47) u61 61) u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3543,(R Z7674 u110 110),(R u65 Z28 65)⟩,⟨Z755,(R Z4609 u124 124),Z755,Z755⟩,⟨(R (R u32 (R Z1629 u30 30) 32) u64 64),(R Z5728 u103 103),(R (R u32 (R Z1629 u30 30) 32) u64 64),(R (R u32 (R Z1629 u30 30) 32) u64 64)⟩,⟨Z2649,(R Z6873 u64 64),Z2649,Z2649⟩⟩,⟨⟨(R u65 Z208 65),Z3778,(R Z7820 u47 47),(R u65 Z208 65)⟩,⟨(R u68 Z1006 68),Z4974,(R u68 Z1006 68),(R u68 Z1006 68)⟩,⟨Z1871,Z6046,Z1871,Z1871⟩,⟨(R u53 Z2756 53),(R Z7030 u64 64),(R u53 Z2756 53),(R u53 Z2756 53)⟩⟩,⟨⟨(R u65 Z422 65),(R Z4079 u103 103),(R u65 Z422 65),(R u65 Z422 65)⟩,⟨Z1169,(R Z5264 u103 103),Z1169,Z1169⟩,⟨Z2083,Z6330,Z2083,Z2083⟩,⟨(R u121 Z2936 121),(R Z7275 u47 47),(R u121 Z2936 121),(R u121 Z2936 121)⟩⟩,⟨⟨(R u78 Z626 78),(R Z4379 u103 103),(R u78 Z626 78),(R u78 Z626 78)⟩,⟨(R u91 Z1381 91),(R Z5529 u124 124),(R u91 Z1381 91),(R u91 Z1381 91)⟩,⟨(R (R Z2293 u112 112) u124 124),(R Z6650 u64 64),(R (R Z2293 u112 112) u124 124),(R (R Z2293 u112 112) u124 124)⟩,⟨(R (R (R Z3312 u96 96) u124 124) u126 126),Z7461,(R (R (R Z3312 u96 96) u124 124) u126 126),(R (R (R Z3312 u96 96) u124 124) u126 126)⟩⟩⟩,⟨⟨⟨Z88,Z3613,Z7710,Z88⟩,⟨(R u65 Z845 65),Z4676,(R u65 Z845 65),(R u65 Z845 65)⟩,⟨Z1735,Z5807,Z1735,Z1735⟩,⟨Z2675,(R Z6913 u110 110),Z2675,Z2675⟩⟩,⟨⟨(R u86 (R u78 Z274 78) 86),Z3833,(R Z7848 u64 64),(R u86 (R u78 Z274 78) 86)⟩,⟨(R u117 (R u86 Z1059 86) 117),(R Z5008 u103 103),(R u117 (R u86 Z1059 86) 117),(R u117 (R u86 Z1059 86) 117)⟩,⟨Z1939,Z6102,Z1939,Z1939⟩,⟨(R u53 Z2818 53),Z7084,(R u53 Z2818 53),(R u53 Z2818 53)⟩⟩,⟨⟨(R u78 Z478 78),Z4192,(R u78 Z478 78),(R u78 Z478 78)⟩,⟨(R Z1205 u22 22),Z5328,(R Z1205 u22 22),(R Z1205 u22 22)⟩,⟨(R u106 Z2166 106),(R Z6410 u30 30),(R u106 Z2166 106),(R u106 Z2166 106)⟩,⟨(R u121 (R u106 Z2980 106) 121),Z7334,(R u121 (R u106 Z2980 106) 121),(R u121 (R u106 Z2980 106) 121)⟩⟩,⟨⟨(R u78 Z684 78),(R Z4411 u124 124),(R u78 Z684 78),(R u78 Z684 78)⟩,⟨(R u32 Z1412 32),Z5562,(R u32 Z1412 32),(R u32 Z1412 32)⟩,⟨(R u62 Z2356 62),(R (R Z6700 u64 64) u110 110),(R u62 Z2356 62),(R u62 Z2356 62)⟩,⟨Z3355,(R (R Z7485 u64 64) u110 110),Z3355,Z3355⟩⟩⟩,⟨⟨⟨(R u4 Z154 4),Z3675,(R (R Z7740 u30 30) u64 64),(R u4 Z154 4)⟩,⟨(R u86 Z903 86),Z4717,(R u86 Z903 86),(R u86 Z903 86)⟩,⟨Z1782,(R Z5854 u124 124),Z1782,Z1782⟩,⟨(R Z2716 u124 124),(R Z6942 u110 110),(R Z2716 u124 124),(R Z2716 u124 124)⟩⟩,⟨⟨(R Z332 u103 103),Z3876,(R Z332 u103 103),(R Z332 u103 103)⟩,⟨(R u86 Z1117 86),Z5047,(R u86 Z1117 86),(R u86 Z1117 86)⟩,⟨(R Z1976 u110 110),Z6170,(R Z1976 u110 110),(R Z1976 u110 110)⟩,⟨(R Z2884 u64 64),(R (R Z7169 u64 64) u110 110),(R Z2884 u64 64),(R Z2884 u64 64)⟩⟩,⟨⟨(R u91 Z538 91),Z4238,(R u91 Z538 91),(R u91 Z538 91)⟩,⟨(R u121 (R u91 Z1276 91) 121),(R Z5364 u103 103),(R u121 (R u91 Z1276 91) 121),(R u121 (R u91 Z1276 91) 121)⟩,⟨(R Z2210 u47 47),(R Z6489 u64 64),(R Z2210 u47 47),(R Z2210 u47 47)⟩,⟨Z3072,(R Z7420 u47 47),Z3072,Z3072⟩⟩,⟨⟨Z710,Z4500,Z710,Z710⟩,⟨Z1499,(R Z5658 u103 103),Z1499,Z1499⟩,⟨(R (R u48 (R Z2477 u47 47) 48) u64 64),Z6749,(R (R u48 (R Z2477 u47 47) 48) u64 64),(R (R u48 (R Z2477 u47 47) 48) u64 64)⟩,⟨Z3413,Z7576,Z3413,Z3413⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3491,(R Z7643 u30 30),(R u1 Z14 1)⟩,⟨Z743,(R (R Z4541 u103 103) u124 124),Z743,Z743⟩,⟨Z1594,(R Z5699 u124 124),Z1594,Z1594⟩,⟨Z2609,Z6831,Z2609,Z2609⟩⟩,⟨⟨Z175,Z3735,(R Z7787 u110 110),Z175⟩,⟨(R u4 Z976 4),(R Z4941 u103 103),(R u4 Z976 4),(R u4 Z976 4)⟩,⟨(R u4 Z1837 4),Z5998,(R u4 Z1837 4),(R u4 Z1837 4)⟩,⟨(R u117 Z2743 117),Z7003,(R u117 Z2743 117),(R u117 Z2743 117)⟩⟩,⟨⟨(R u68 Z377 68),Z4056,(R u68 Z377 68),(R u68 Z377 68)⟩,⟨Z1146,Z5231,Z1146,Z1146⟩,⟨(R u48 Z2045 48),Z6286,(R u48 Z2045 48),(R u48 Z2045 48)⟩,⟨(R u57 Z2921 57),(R Z7237 u64 64),(R u57 Z2921 57),(R u57 Z2921 57)⟩⟩,⟨⟨(R u68 Z589 68),Z4290,(R u68 Z589 68),(R u68 Z589 68)⟩,⟨Z1339,Z5408,Z1339,Z1339⟩,⟨Z2239,(R Z6600 u64 64),Z2239,Z2239⟩,⟨Z3243,(R Z7448 u30 30),Z3243,Z3243⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3563,(R (R Z7684 u64 64) u110 110),(R u65 Z32 65)⟩,⟨(R u48 Z765 48),Z4620,(R u48 Z765 48),(R u48 Z765 48)⟩,⟨Z1659,(R (R Z5740 u103 103) u124 124),Z1659,Z1659⟩,⟨Z2661,(R Z6883 u64 64),Z2661,Z2661⟩⟩,⟨⟨(R u65 Z218 65),Z3789,(R (R Z7827 u47 47) u110 110),(R u65 Z218 65)⟩,⟨(R u68 Z1013 68),(R Z4991 u103 103),(R u68 Z1013 68),(R u68 Z1013 68)⟩,⟨(R u53 Z1885 53),(R Z6062 u30 30),(R u53 Z1885 53),(R u53 Z1885 53)⟩,⟨(R u117 Z2780 117),(R (R Z7035 u47 47) u64 64),(R u117 Z2780 117),(R u117 Z2780 117)⟩⟩,⟨⟨(R u65 Z430 65),Z4092,(R u65 Z430 65),(R u65 Z430 65)⟩,⟨Z1176,Z5279,Z1176,Z1176⟩,⟨(R u57 Z2100 57),(R Z6346 u64 64),(R u57 Z2100 57),(R u57 Z2100 57)⟩,⟨(R u121 Z2940 121),(R Z7282 u64 64),(R u121 Z2940 121),(R u121 Z2940 121)⟩⟩,⟨⟨(R u78 Z631 78),Z4388,(R u78 Z631 78),(R u78 Z631 78)⟩,⟨(R u91 Z1387 91),(R Z5536 u103 103),(R u91 Z1387 91),(R u91 Z1387 91)⟩,⟨(R (R Z2319 u47 47) u61 61),(R Z6662 u47 47),(R (R Z2319 u47 47) u61 61),(R (R Z2319 u47 47) u61 61)⟩,⟨(R (R (R (R Z3316 u96 96) u112 112) u124 124) u126 126),Z7469,(R (R (R (R Z3316 u96 96) u112 112) u124 124) u126 126),(R (R (R (R Z3316 u96 96) u112 112) u124 124) u126 126)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z92 1) 4),Z3620,(R Z7717 u64 64),(R u4 (R u1 Z92 1) 4)⟩,⟨Z864,(R Z4683 u124 124),Z864,Z864⟩,⟨(R u106 Z1740 106),(R Z5815 u124 124),(R u106 Z1740 106),(R u106 Z1740 106)⟩,⟨Z2681,Z6923,Z2681,Z2681⟩⟩,⟨⟨Z301,Z3858,(R (R Z7852 u47 47) u64 64),Z301⟩,⟨(R u117 Z1067 117),Z5023,(R u117 Z1067 117),(R u117 Z1067 117)⟩,⟨Z1948,Z6122,Z1948,Z1948⟩,⟨(R u53 Z2822 53),(R Z7124 u110 110),(R u53 Z2822 53),(R u53 Z2822 53)⟩⟩,⟨⟨Z493,Z4200,Z493,Z493⟩,⟨(R u86 Z1224 86),Z5334,(R u86 Z1224 86),(R u86 Z1224 86)⟩,⟨(R u106 Z2178 106),Z6426,(R u106 Z2178 106),(R u106 Z2178 106)⟩,⟨(R u57 Z3000 57),(R Z7369 u64 64),(R u57 Z3000 57),(R u57 Z3000 57)⟩⟩,⟨⟨(R u78 Z692 78),(R Z4469 u103 103),(R u78 Z692 78),(R u78 Z692 78)⟩,⟨(R u91 Z1423 91),Z5573,(R u91 Z1423 91),(R u91 Z1423 91)⟩,⟨Z2443,(R Z6710 u64 64),Z2443,Z2443⟩,⟨Z3373,Z7495,Z3373,Z3373⟩⟩⟩,⟨⟨⟨(R u4 Z158 4),Z3684,(R Z7754 u30 30),(R u4 Z158 4)⟩,⟨Z924,(R Z4726 u124 124),Z924,Z924⟩,⟨Z1799,(R Z5861 u124 124),Z1799,Z1799⟩,⟨(R u53 Z2722 53),Z6948,(R u53 Z2722 53),(R u53 Z2722 53)⟩⟩,⟨⟨(R u4 Z339 4),Z3880,(R u4 Z339 4),(R u4 Z339 4)⟩,⟨(R u86 Z1121 86),Z5053,(R u86 Z1121 86),(R u86 Z1121 86)⟩,⟨Z1996,Z6190,Z1996,Z1996⟩,⟨Z2895,Z7179,Z2895,Z2895⟩⟩,⟨⟨(R u4 Z551 4),Z4250,(R u4 Z551 4),(R u4 Z551 4)⟩,⟨Z1288,(R Z5369 u103 103),Z1288,Z1288⟩,⟨Z2216,Z6509,Z2216,Z2216⟩,⟨Z3076,Z7428,Z3076,Z3076⟩⟩,⟨⟨Z717,Z4510,Z717,Z717⟩,⟨(R u86 (R u78 Z1543 78) 86),Z5672,(R u86 (R u78 Z1543 78) 86),(R u86 (R u78 Z1543 78) 86)⟩,⟨(R u57 (R u53 Z2518 53) 57),Z6780,(R u57 (R u53 Z2518 53) 57),(R u57 (R u53 Z2518 53) 57)⟩,⟨Z3420,Z7586,Z3420,Z3420⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3500,(R Z7659 u64 64),(R u65 Z20 65)⟩,⟨Z747,(R Z4550 u103 103),Z747,Z747⟩,⟨(R u91 Z1598 91),(R Z5706 u124 124),(R u91 Z1598 91),(R u91 Z1598 91)⟩,⟨Z2623,(R Z6838 u64 64),Z2623,Z2623⟩⟩,⟨⟨(R u1 Z182 1),Z3741,(R (R Z7795 u47 47) u64 64),(R u1 Z182 1)⟩,⟨(R u4 Z984 4),Z4948,(R u4 Z984 4),(R u4 Z984 4)⟩,⟨(R u68 Z1853 68),(R Z6014 u110 110),(R u68 Z1853 68),(R u68 Z1853 68)⟩,⟨(R u117 Z2748 117),(R Z7015 u64 64),(R u117 Z2748 117),(R u117 Z2748 117)⟩⟩,⟨⟨Z387,Z4060,Z387,Z387⟩,⟨Z1157,Z5249,Z1157,Z1157⟩,⟨Z2068,Z6302,Z2068,Z2068⟩,⟨(R u57 Z2928 57),(R Z7247 u64 64),(R u57 Z2928 57),(R u57 Z2928 57)⟩⟩,⟨⟨Z599,Z4298,Z599,Z599⟩,⟨(R u91 Z1372 91),Z5414,(R u91 Z1372 91),(R u91 Z1372 91)⟩,⟨(R u48 Z2247 48),(R Z6618 u47 47),(R u48 Z2247 48),(R u48 Z2247 48)⟩,⟨Z3256,Z7453,Z3256,Z3256⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z36 1) 4),Z3570,(R Z7691 u30 30),(R u4 (R u1 Z36 1) 4)⟩,⟨(R u48 (R u32 Z778 32) 48),Z4633,(R u48 (R u32 Z778 32) 48),(R u48 (R u32 Z778 32) 48)⟩,⟨(R u65 Z1698 65),(R (R Z5747 u103 103) u124 124),(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨Z2666,Z6902,Z2666,Z2666⟩⟩,⟨⟨(R (R Z249 u14 14) u22 22),Z3803,(R Z7833 u110 110),(R (R Z249 u14 14) u22 22)⟩,⟨(R u53 Z1036 53),Z4997,(R u53 Z1036 53),(R u53 Z1036 53)⟩,⟨(R u117 Z1905 117),Z6077,(R u117 Z1905 117),(R u117 Z1905 117)⟩,⟨(R u117 (R u86 Z2786 86) 117),(R Z7052 u64 64),(R u117 (R u86 Z2786 86) 117),(R u117 (R u86 Z2786 86) 117)⟩⟩,⟨⟨(R (R Z462 u14 14) u42 42),Z4106,(R (R Z462 u14 14) u42 42),(R (R Z462 u14 14) u42 42)⟩,⟨Z1180,Z5286,Z1180,Z1180⟩,⟨(R u121 (R u106 Z2117 106) 121),(R Z6362 u30 30),(R u121 (R u106 Z2117 106) 121),(R u121 (R u106 Z2117 106) 121)⟩,⟨(R u121 Z2945 121),(R Z7290 u47 47),(R u121 Z2945 121),(R u121 Z2945 121)⟩⟩,⟨⟨(R u78 Z635 78),Z4402,(R u78 Z635 78),(R u78 Z635 78)⟩,⟨(R u91 Z1391 91),(R Z5541 u103 103),(R u91 Z1391 91),(R u91 Z1391 91)⟩,⟨Z2339,(R Z6672 u64 64),Z2339,Z2339⟩,⟨Z3323,(R Z7473 u64 64),Z3323,Z3323⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z118 65) 68),Z3637,(R Z7726 u64 64),(R u68 (R u65 Z118 65) 68)⟩,⟨(R Z887 u22 22),Z4695,(R Z887 u22 22),(R Z887 u22 22)⟩,⟨(R u106 Z1749 106),Z5827,(R u106 Z1749 106),(R u106 Z1749 106)⟩,⟨Z2691,Z6933,Z2691,Z2691⟩⟩,⟨⟨Z306,Z3862,Z306,Z306⟩,⟨(R u86 Z1105 86),Z5031,(R u86 Z1105 86),(R u86 Z1105 86)⟩,⟨Z1957,Z6142,Z1957,Z1957⟩,⟨(R u117 Z2843 117),(R (R Z7136 u30 30) u64 64),(R u117 Z2843 117),(R u117 Z2843 117)⟩⟩,⟨⟨Z515,(R Z4212 u103 103),Z515,Z515⟩,⟨(R u57 Z1245 57),(R Z5352 u103 103),(R u57 Z1245 57),(R u57 Z1245 57)⟩,⟨(R (R u106 Z2185 106) u110 110),(R Z6446 u64 64),(R (R u106 Z2185 106) u110 110),(R (R u106 Z2185 106) u110 110)⟩,⟨(R u57 Z3011 57),(R (R Z7394 u64 64) u110 110),(R u57 Z3011 57),(R u57 Z3011 57)⟩⟩,⟨⟨(R (R u78 Z701 78) u110 110),Z4479,(R (R u78 Z701 78) u110 110),(R (R u78 Z701 78) u110 110)⟩,⟨(R (R Z1469 u30 30) u61 61),(R Z5578 u124 124),(R (R Z1469 u30 30) u61 61),(R (R Z1469 u30 30) u61 61)⟩,⟨(R Z2450 u112 112),Z6719,(R Z2450 u112 112),(R Z2450 u112 112)⟩,⟨Z3380,(R (R Z7530 u30 30) u64 64),Z3380,Z3380⟩⟩⟩,⟨⟨⟨(R u68 Z163 68),Z3690,(R (R Z7760 u30 30) u47 47),(R u68 Z163 68)⟩,⟨(R Z941 u27 27),Z4923,(R Z941 u27 27),(R Z941 u27 27)⟩,⟨Z1815,(R Z5870 u124 124),Z1815,Z1815⟩,⟨(R u53 Z2728 53),(R Z6970 u64 64),(R u53 Z2728 53),(R u53 Z2728 53)⟩⟩,⟨⟨(R u4 Z346 4),Z3884,(R u4 Z346 4),(R u4 Z346 4)⟩,⟨(R u86 Z1125 86),(R Z5197 u103 103),(R u86 Z1125 86),(R u86 Z1125 86)⟩,⟨(R Z2001 u47 47),Z6210,(R Z2001 u47 47),(R Z2001 u47 47)⟩,⟨Z2905,Z7191,Z2905,Z2905⟩⟩,⟨⟨(R u4 Z560 4),Z4265,(R u4 Z560 4),(R u4 Z560 4)⟩,⟨(R Z1311 u30 30),Z5384,(R Z1311 u30 30),(R Z1311 u30 30)⟩,⟨Z2221,Z6526,Z2221,Z2221⟩,⟨(R u121 (R u117 Z3149 117) 121),(R Z7433 u64 64),(R u121 (R u117 Z3149 117) 121),(R u121 (R u117 Z3149 117) 121)⟩⟩,⟨⟨(R Z730 u47 47),(R Z4520 u103 103),(R Z730 u47 47),(R Z730 u47 47)⟩,⟨(R u32 Z1557 32),(R Z5677 u124 124),(R u32 Z1557 32),(R u32 Z1557 32)⟩,⟨(R u121 (R u117 Z2550 117) 121),Z6785,(R u121 (R u117 Z2550 117) 121),(R u121 (R u117 Z2550 117) 121)⟩,⟨Z3427,(R Z7614 u110 110),Z3427,Z3427⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3521,(R Z7669 u110 110),(R u65 Z24 65)⟩,⟨Z751,Z4598,Z751,Z751⟩,⟨(R u32 Z1612 32),(R Z5721 u103 103),(R u32 Z1612 32),(R u32 Z1612 32)⟩,⟨Z2639,Z6861,Z2639,Z2639⟩⟩,⟨⟨(R u1 Z193 1),Z3760,(R Z7807 u64 64),(R u1 Z193 1)⟩,⟨(R u4 Z990 4),(R Z4968 u103 103),(R u4 Z990 4),(R u4 Z990 4)⟩,⟨(R u68 Z1860 68),Z6030,(R u68 Z1860 68),(R u68 Z1860 68)⟩,⟨(R u117 Z2752 117),(R Z7023 u110 110),(R u117 Z2752 117),(R u117 Z2752 117)⟩⟩,⟨⟨(R u1 Z401 1),Z4073,(R u1 Z401 1),(R u1 Z401 1)⟩,⟨Z1162,Z5257,Z1162,Z1162⟩,⟨(R Z2079 u103 103),Z6316,(R Z2079 u103 103),(R Z2079 u103 103)⟩,⟨(R u121 Z2932 121),Z7259,(R u121 Z2932 121),(R u121 Z2932 121)⟩⟩,⟨⟨Z618,Z4310,Z618,Z618⟩,⟨(R u91 Z1376 91),Z5524,(R u91 Z1376 91),(R u91 Z1376 91)⟩,⟨(R u48 Z2261 48),Z6634,(R u48 Z2261 48),(R u48 Z2261 48)⟩,⟨Z3260,(R Z7457 u110 110),Z3260,Z3260⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z62 65) 68),Z3593,(R Z7701 u110 110),(R u68 (R u65 Z62 65) 68)⟩,⟨Z811,(R Z4640 u124 124),Z811,Z811⟩,⟨Z1712,Z5792,Z1712,Z1712⟩,⟨Z2670,Z6908,Z2670,Z2670⟩⟩,⟨⟨(R u86 (R u78 Z262 78) 86),Z3827,(R (R Z7841 u47 47) u64 64),(R u86 (R u78 Z262 78) 86)⟩,⟨(R Z1044 u22 22),(R Z5003 u103 103),(R Z1044 u22 22),(R Z1044 u22 22)⟩,⟨(R Z1919 u103 103),(R Z6090 u47 47),(R Z1919 u103 103),(R Z1919 u103 103)⟩,⟨(R u53 Z2808 53),(R Z7078 u110 110),(R u53 Z2808 53),(R u53 Z2808 53)⟩⟩,⟨⟨(R u106 Z470 106),Z4118,(R u106 Z470 106),(R u106 Z470 106)⟩,⟨(R u32 Z1190 32),Z5298,(R u32 Z1190 32),(R u32 Z1190 32)⟩,⟨(R u121 Z2125 121),(R Z6386 u110 110),(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨(R u57 Z2950 57),Z7298,(R u57 Z2950 57),(R u57 Z2950 57)⟩⟩,⟨⟨(R u78 Z679 78),Z4407,(R u78 Z679 78),(R u78 Z679 78)⟩,⟨(R u32 Z1405 32),Z5555,(R u32 Z1405 32),(R u32 Z1405 32)⟩,⟨(R Z2346 u110 110),(R (R Z6690 u47 47) u110 110),(R Z2346 u110 110),(R Z2346 u110 110)⟩,⟨Z3341,(R Z7478 u64 64),Z3341,Z3341⟩⟩⟩,⟨⟨⟨(R u4 Z147 4),Z3644,(R (R Z7731 u47 47) u64 64),(R u4 Z147 4)⟩,⟨(R u86 Z895 86),(R Z4709 u124 124),(R u86 Z895 86),(R u86 Z895 86)⟩,⟨Z1770,(R Z5832 u124 124),Z1770,Z1770⟩,⟨Z2699,Z6937,Z2699,Z2699⟩⟩,⟨⟨Z321,Z3868,Z321,Z321⟩,⟨(R u86 Z1113 86),Z5042,(R u86 Z1113 86),(R u86 Z1113 86)⟩,⟨(R Z1971 u110 110),(R Z6158 u47 47),(R Z1971 u110 110),(R Z1971 u110 110)⟩,⟨Z2878,(R Z7157 u64 64),Z2878,Z2878⟩⟩,⟨⟨(R u91 Z529 91),Z4224,(R u91 Z529 91),(R u91 Z529 91)⟩,⟨(R u121 Z1268 121),Z5358,(R u121 Z1268 121),(R u121 Z1268 121)⟩,⟨Z2189,Z6470,Z2189,Z2189⟩,⟨(R u121 (R u91 Z3038 91) 121),Z7400,(R u121 (R u91 Z3038 91) 121),(R u121 (R u91 Z3038 91) 121)⟩⟩,⟨⟨Z705,Z4492,Z705,Z705⟩,⟨Z1485,(R Z5585 u124 124),Z1485,Z1485⟩,⟨(R u48 Z2467 48),Z6734,(R u48 Z2467 48),(R u48 Z2467 48)⟩,⟨Z3386,(R Z7556 u64 64),Z3386,Z3386⟩⟩⟩,⟨⟨⟨(R u68 Z167 68),Z3719,(R (R (R Z7767 u30 30) u47 47) u64 64),(R u68 Z167 68)⟩,⟨(R u91 Z948 91),Z4929,(R u91 Z948 91),(R u91 Z948 91)⟩,⟨(R u4 Z1822 4),Z5966,(R u4 Z1822 4),(R u4 Z1822 4)⟩,⟨(R u53 Z2735 53),Z6983,(R u53 Z2735 53),(R u53 Z2735 53)⟩⟩,⟨⟨(R u4 Z353 4),Z3910,(R u4 Z353 4),(R u4 Z353 4)⟩,⟨Z1129,Z5204,Z1129,Z1129⟩,⟨Z2031,Z6226,Z2031,Z2031⟩,⟨Z2909,Z7197,Z2909,Z2909⟩⟩,⟨⟨(R u4 Z566 4),(R Z4270 u103 103),(R u4 Z566 4),(R u4 Z566 4)⟩,⟨Z1322,Z5391,Z1322,Z1322⟩,⟨Z2225,(R Z6546 u30 30),Z2225,Z2225⟩,⟨(R (R u62 (R (R Z3181 u30 30) u61 61) 62) u64 64),Z7437,(R (R u62 (R (R Z3181 u30 30) u61 61) 62) u64 64),(R (R u62 (R (R Z3181 u30 30) u61 61) 62) u64 64)⟩⟩,⟨⟨Z735,(R Z4530 u103 103),Z735,Z735⟩,⟨Z1567,Z5683,Z1567,Z1567⟩,⟨Z2581,Z6791,Z2581,Z2581⟩,⟨Z3443,(R (R Z7629 u64 64) u110 110),Z3443,Z3443⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z11 1),Z3467,(R Z7640 u47 47),(R u1 Z11 1)⟩,⟨Z740,(R Z4538 u103 103),Z740,Z740⟩,⟨(R u91 Z1591 91),(R Z5695 u124 124),(R u91 Z1591 91),(R u91 Z1591 91)⟩,⟨Z2602,Z6823,Z2602,Z2602⟩⟩,⟨⟨(R u68 Z172 68),Z3729,(R Z7783 u110 110),(R u68 Z172 68)⟩,⟨Z966,Z4936,Z966,Z966⟩,⟨(R u4 Z1833 4),Z5986,(R u4 Z1833 4),(R u4 Z1833 4)⟩,⟨(R u117 Z2740 117),(R Z6992 u30 30),(R u117 Z2740 117),(R u117 Z2740 117)⟩⟩,⟨⟨(R u68 Z371 68),Z3954,(R u68 Z371 68),(R u68 Z371 68)⟩,⟨Z1137,Z5227,Z1137,Z1137⟩,⟨(R u48 Z2038 48),Z6266,(R u48 Z2038 48),(R u48 Z2038 48)⟩,⟨(R u57 Z2917 57),Z7220,(R u57 Z2917 57),(R u57 Z2917 57)⟩⟩,⟨⟨(R u68 Z583 68),Z4283,(R u68 Z583 68),(R u68 Z583 68)⟩,⟨Z1336,Z5404,Z1336,Z1336⟩,⟨Z2236,(R (R Z6568 u30 30) u64 64),Z2236,Z2236⟩,⟨(R (R Z3233 u61 61) u64 64),(R Z7443 u64 64),(R (R Z3233 u61 61) u64 64),(R (R Z3233 u61 61) u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3547,(R Z7677 u64 64),(R u65 Z29 65)⟩,⟨Z756,(R Z4611 u124 124),Z756,Z756⟩,⟨(R (R u32 (R Z1630 u30 30) 32) u64 64),(R (R Z5729 u103 103) u124 124),(R (R u32 (R Z1630 u30 30) 32) u64 64),(R (R u32 (R Z1630 u30 30) 32) u64 64)⟩,⟨Z2658,(R Z6877 u64 64),Z2658,Z2658⟩⟩,⟨⟨(R u65 Z212 65),Z3780,Z7821,(R u65 Z212 65)⟩,⟨(R u68 Z1008 68),Z4975,(R u68 Z1008 68),(R u68 Z1008 68)⟩,⟨(R u53 Z1874 53),Z6050,(R u53 Z1874 53),(R u53 Z1874 53)⟩,⟨(R u62 (R u53 Z2758 53) 62),(R (R Z7031 u47 47) u110 110),(R u62 (R u53 Z2758 53) 62),(R u62 (R u53 Z2758 53) 62)⟩⟩,⟨⟨(R u65 Z424 65),(R Z4080 u103 103),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨Z1172,(R (R Z5265 u103 103) u124 124),Z1172,Z1172⟩,⟨(R u57 Z2095 57),(R Z6334 u110 110),(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨(R u121 Z2937 121),(R Z7277 u64 64),(R u121 Z2937 121),(R u121 Z2937 121)⟩⟩,⟨⟨(R u78 Z627 78),(R Z4380 u103 103),(R u78 Z627 78),(R u78 Z627 78)⟩,⟨(R u91 Z1384 91),Z5531,(R u91 Z1384 91),(R u91 Z1384 91)⟩,⟨Z2295,Z6654,Z2295,Z2295⟩,⟨(R (R (R (R Z3313 u96 96) u112 112) u124 124) u126 126),Z7466,(R (R (R (R Z3313 u96 96) u112 112) u124 124) u126 126),(R (R (R (R Z3313 u96 96) u112 112) u124 124) u126 126)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z89 1) 4),Z3614,Z7713,(R u4 (R u1 Z89 1) 4)⟩,⟨(R u65 Z849 65),Z4678,(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R Z1736 u42 42),(R Z5808 u124 124),(R Z1736 u42 42),(R Z1736 u42 42)⟩,⟨Z2677,(R Z6914 u47 47),Z2677,Z2677⟩⟩,⟨⟨Z281,Z3837,(R (R Z7849 u47 47) u110 110),Z281⟩,⟨(R u117 Z1062 117),(R (R Z5009 u103 103) u124 124),(R u117 Z1062 117),(R u117 Z1062 117)⟩,⟨Z1941,Z6110,Z1941,Z1941⟩,⟨(R u53 Z2819 53),Z7110,(R u53 Z2819 53),(R u53 Z2819 53)⟩⟩,⟨⟨(R u106 (R u78 Z479 78) 106),Z4197,(R u106 (R u78 Z479 78) 106),(R u106 (R u78 Z479 78) 106)⟩,⟨(R u86 Z1209 86),(R Z5329 u103 103),(R u86 Z1209 86),(R u86 Z1209 86)⟩,⟨(R u106 Z2171 106),Z6418,(R u106 Z2171 106),(R u106 Z2171 106)⟩,⟨(R u121 Z2981 121),(R Z7342 u64 64),(R u121 Z2981 121),(R u121 Z2981 121)⟩⟩,⟨⟨(R u78 Z686 78),(R Z4412 u124 124),(R u78 Z686 78),(R u78 Z686 78)⟩,⟨(R u32 Z1413 32),(R Z5563 u124 124),(R u32 Z1413 32),(R u32 Z1413 32)⟩,⟨(R u62 (R u48 Z2362 48) 62),(R Z6702 u47 47),(R u62 (R u48 Z2362 48) 62),(R u62 (R u48 Z2362 48) 62)⟩,⟨Z3357,(R Z7486 u47 47),Z3357,Z3357⟩⟩⟩,⟨⟨⟨(R u4 Z155 4),Z3680,(R (R Z7747 u30 30) u64 64),(R u4 Z155 4)⟩,⟨(R u86 Z908 86),Z4718,(R u86 Z908 86),(R u86 Z908 86)⟩,⟨Z1787,Z5856,Z1787,Z1787⟩,⟨(R Z2717 u124 124),(R Z6943 u47 47),(R Z2717 u124 124),(R Z2717 u124 124)⟩⟩,⟨⟨(R Z333 u103 103),Z3877,(R Z333 u103 103),(R Z333 u103 103)⟩,⟨(R u86 Z1118 86),(R Z5048 u124 124),(R u86 Z1118 86),(R u86 Z1118 86)⟩,⟨Z1981,Z6174,Z1981,Z1981⟩,⟨(R Z2885 u64 64),(R (R Z7171 u47 47) u64 64),(R Z2885 u64 64),(R Z2885 u64 64)⟩⟩,⟨⟨Z541,(R Z4242 u124 124),Z541,Z541⟩,⟨(R u121 (R u91 Z1277 91) 121),(R Z5365 u103 103),(R u121 (R u91 Z1277 91) 121),(R u121 (R u91 Z1277 91) 121)⟩,⟨(R Z2212 u47 47),(R Z6490 u64 64),(R Z2212 u47 47),(R Z2212 u47 47)⟩,⟨(R Z3073 u64 64),Z7423,(R Z3073 u64 64),(R Z3073 u64 64)⟩⟩,⟨⟨Z711,(R Z4502 u124 124),Z711,Z711⟩,⟨(R u86 Z1531 86),(R Z5659 u103 103),(R u86 Z1531 86),(R u86 Z1531 86)⟩,⟨(R (R u48 (R Z2478 u47 47) 48) u64 64),(R Z6763 u64 64),(R (R u48 (R Z2478 u47 47) 48) u64 64),(R (R u48 (R Z2478 u47 47) 48) u64 64)⟩,⟨Z3415,(R Z7577 u64 64),Z3415,Z3415⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3493,(R (R Z7651 u30 30) u64 64),(R u1 Z15 1)⟩,⟨Z744,(R (R Z4542 u103 103) u124 124),Z744,Z744⟩,⟨Z1595,Z5701,Z1595,Z1595⟩,⟨Z2610,Z6832,Z2610,Z2610⟩⟩,⟨⟨(R u1 Z176 1),Z3737,(R Z7790 u64 64),(R u1 Z176 1)⟩,⟨(R u4 Z978 4),Z4943,(R u4 Z978 4),(R u4 Z978 4)⟩,⟨(R u4 Z1838 4),Z6002,(R u4 Z1838 4),(R u4 Z1838 4)⟩,⟨(R u117 Z2744 117),(R Z7005 u110 110),(R u117 Z2744 117),(R u117 Z2744 117)⟩⟩,⟨⟨(R u68 Z378 68),Z4057,(R u68 Z378 68),(R u68 Z378 68)⟩,⟨Z1151,(R Z5232 u124 124),Z1151,Z1151⟩,⟨(R u48 Z2047 48),(R Z6290 u64 64),(R u48 Z2047 48),(R u48 Z2047 48)⟩,⟨(R u57 Z2922 57),Z7239,(R u57 Z2922 57),(R u57 Z2922 57)⟩⟩,⟨⟨(R u68 Z590 68),Z4291,(R u68 Z590 68),(R u68 Z590 68)⟩,⟨Z1340,(R Z5409 u124 124),Z1340,Z1340⟩,⟨Z2240,Z6602,Z2240,Z2240⟩,⟨Z3245,(R (R Z7449 u30 30) u110 110),Z3245,Z3245⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3564,(R (R Z7686 u47 47) u64 64),(R u65 Z33 65)⟩,⟨(R u32 Z766 32),Z4626,(R u32 Z766 32),(R u32 Z766 32)⟩,⟨(R u1 Z1663 1),(R Z5743 u103 103),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨Z2662,Z6886,Z2662,Z2662⟩⟩,⟨⟨(R u65 Z219 65),Z3794,(R (R Z7829 u64 64) u110 110),(R u65 Z219 65)⟩,⟨(R u68 Z1015 68),Z4993,(R u68 Z1015 68),(R u68 Z1015 68)⟩,⟨(R u53 Z1887 53),Z6066,(R u53 Z1887 53),(R u53 Z1887 53)⟩,⟨(R u117 Z2782 117),(R Z7036 u64 64),(R u117 Z2782 117),(R u117 Z2782 117)⟩⟩,⟨⟨(R u65 Z431 65),Z4098,(R u65 Z431 65),(R u65 Z431 65)⟩,⟨Z1177,Z5280,Z1177,Z1177⟩,⟨(R u57 Z2102 57),(R Z6348 u64 64),(R u57 Z2102 57),(R u57 Z2102 57)⟩,⟨(R u121 Z2942 121),(R Z7286 u64 64),(R u121 Z2942 121),(R u121 Z2942 121)⟩⟩,⟨⟨(R u78 Z632 78),Z4392,(R u78 Z632 78),(R u78 Z632 78)⟩,⟨(R u91 Z1388 91),(R Z5537 u103 103),(R u91 Z1388 91),(R u91 Z1388 91)⟩,⟨(R Z2320 u61 61),Z6666,(R Z2320 u61 61),(R Z2320 u61 61)⟩,⟨Z3317,(R Z7470 u110 110),Z3317,Z3317⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z115 65) 68),Z3632,(R Z7720 u47 47),(R u68 (R u65 Z115 65) 68)⟩,⟨Z873,(R Z4684 u124 124),Z873,Z873⟩,⟨(R u106 Z1743 106),Z5823,(R u106 Z1743 106),(R u106 Z1743 106)⟩,⟨Z2683,(R Z6929 u47 47),Z2683,Z2683⟩⟩,⟨⟨Z302,Z3859,Z302,Z302⟩,⟨(R u117 Z1069 117),Z5025,(R u117 Z1069 117),(R u117 Z1069 117)⟩,⟨Z1949,Z6126,Z1949,Z1949⟩,⟨(R u117 Z2833 117),(R Z7125 u47 47),(R u117 Z2833 117),(R u117 Z2833 117)⟩⟩,⟨⟨Z500,Z4206,Z500,Z500⟩,⟨(R Z1233 u96 96),Z5335,(R Z1233 u96 96),(R Z1233 u96 96)⟩,⟨(R u106 Z2182 106),Z6430,(R u106 Z2182 106),(R u106 Z2182 106)⟩,⟨(R u57 Z3001 57),(R Z7385 u47 47),(R u57 Z3001 57),(R u57 Z3001 57)⟩⟩,⟨⟨(R u78 Z695 78),(R Z4470 u103 103),(R u78 Z695 78),(R u78 Z695 78)⟩,⟨(R (R Z1446 u96 96) u124 124),(R Z5574 u124 124),(R (R Z1446 u96 96) u124 124),(R (R Z1446 u96 96) u124 124)⟩,⟨Z2446,(R Z6712 u64 64),Z2446,Z2446⟩,⟨Z3375,(R Z7500 u64 64),Z3375,Z3375⟩⟩⟩,⟨⟨⟨(R u68 Z160 68),Z3686,(R (R Z7755 u30 30) u110 110),(R u68 Z160 68)⟩,⟨Z930,(R Z4727 u124 124),Z930,Z930⟩,⟨Z1805,(R Z5863 u124 124),Z1805,Z1805⟩,⟨(R u53 Z2724 53),(R Z6958 u64 64),(R u53 Z2724 53),(R u53 Z2724 53)⟩⟩,⟨⟨(R u4 Z340 4),Z3881,(R u4 Z340 4),(R u4 Z340 4)⟩,⟨(R u86 Z1122 86),(R Z5055 u124 124),(R u86 Z1122 86),(R u86 Z1122 86)⟩,⟨(R Z1998 u47 47),Z6198,(R Z1998 u47 47),(R Z1998 u47 47)⟩,⟨Z2902,(R Z7185 u47 47),Z2902,Z2902⟩⟩,⟨⟨(R u4 Z554 4),Z4252,(R u4 Z554 4),(R u4 Z554 4)⟩,⟨Z1302,(R (R Z5370 u103 103) u124 124),Z1302,Z1302⟩,⟨Z2217,Z6510,Z2217,Z2217⟩,⟨(R Z3078 u64 64),Z7429,(R Z3078 u64 64),(R Z3078 u64 64)⟩⟩,⟨⟨Z719,Z4511,Z719,Z719⟩,⟨Z1553,Z5674,Z1553,Z1553⟩,⟨(R u57 (R u53 Z2524 53) 57),Z6781,(R u57 (R u53 Z2524 53) 57),(R u57 (R u53 Z2524 53) 57)⟩,⟨Z3422,(R Z7587 u64 64),Z3422,Z3422⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3501,Z7660,(R u65 Z21 65)⟩,⟨Z748,(R Z4552 u103 103),Z748,Z748⟩,⟨Z1599,(R Z5717 u103 103),Z1599,Z1599⟩,⟨Z2633,(R (R Z6847 u30 30) u64 64),Z2633,Z2633⟩⟩,⟨⟨(R u1 Z186 1),Z3756,(R Z7799 u110 110),(R u1 Z186 1)⟩,⟨(R u4 Z986 4),(R Z4949 u124 124),(R u4 Z986 4),(R u4 Z986 4)⟩,⟨(R u68 Z1854 68),(R Z6018 u47 47),(R u68 Z1854 68),(R u68 Z1854 68)⟩,⟨(R u117 Z2749 117),(R Z7018 u110 110),(R u117 Z2749 117),(R u117 Z2749 117)⟩⟩,⟨⟨(R u1 Z389 1),Z4065,(R u1 Z389 1),(R u1 Z389 1)⟩,⟨Z1158,Z5250,Z1158,Z1158⟩,⟨Z2072,Z6306,Z2072,Z2072⟩,⟨(R (R u57 Z2929 57) u61 61),(R Z7248 u30 30),(R (R u57 Z2929 57) u61 61),(R (R u57 Z2929 57) u61 61)⟩⟩,⟨⟨Z611,(R Z4302 u124 124),Z611,Z611⟩,⟨(R u91 Z1373 91),(R Z5416 u124 124),(R u91 Z1373 91),(R u91 Z1373 91)⟩,⟨(R u48 Z2248 48),Z6622,(R u48 Z2248 48),(R u48 Z2248 48)⟩,⟨Z3257,Z7454,Z3257,Z3257⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z37 1) 4),Z3586,(R Z7695 u30 30),(R u4 (R u1 Z37 1) 4)⟩,⟨(R u78 Z785 78),Z4635,(R u78 Z785 78),(R u78 Z785 78)⟩,⟨(R u65 Z1700 65),(R (R Z5751 u103 103) u124 124),(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨Z2667,Z6905,Z2667,Z2667⟩⟩,⟨⟨(R Z250 u14 14),Z3806,(R Z7836 u64 64),(R Z250 u14 14)⟩,⟨(R u53 Z1038 53),Z4998,(R u53 Z1038 53),(R u53 Z1038 53)⟩,⟨(R u117 Z1907 117),Z6078,(R u117 Z1907 117),(R u117 Z1907 117)⟩,⟨(R u117 (R u86 Z2789 86) 117),(R Z7067 u64 64),(R u117 (R u86 Z2789 86) 117),(R u117 (R u86 Z2789 86) 117)⟩⟩,⟨⟨(R Z464 u42 42),Z4108,(R Z464 u42 42),(R Z464 u42 42)⟩,⟨Z1181,Z5288,Z1181,Z1181⟩,⟨(R u121 (R u106 Z2119 106) 121),Z6377,(R u121 (R u106 Z2119 106) 121),(R u121 (R u106 Z2119 106) 121)⟩,⟨Z2946,(R (R Z7291 u47 47) u64 64),Z2946,Z2946⟩⟩,⟨⟨Z637,Z4404,Z637,Z637⟩,⟨(R u91 Z1392 91),Z5551,(R u91 Z1392 91),(R u91 Z1392 91)⟩,⟨(R Z2342 u110 110),(R Z6674 u110 110),(R Z2342 u110 110),(R Z2342 u110 110)⟩,⟨Z3331,Z7474,Z3331,Z3331⟩⟩⟩,⟨⟨⟨(R u4 Z144 4),Z3639,(R Z7728 u110 110),(R u4 Z144 4)⟩,⟨Z888,(R Z4700 u124 124),Z888,Z888⟩,⟨(R u106 Z1755 106),Z5828,(R u106 Z1755 106),(R u106 Z1755 106)⟩,⟨Z2693,Z6934,Z2693,Z2693⟩⟩,⟨⟨Z307,Z3863,Z307,Z307⟩,⟨(R u86 Z1107 86),Z5032,(R u86 Z1107 86),(R u86 Z1107 86)⟩,⟨Z1962,Z6145,Z1962,Z1962⟩,⟨(R u117 Z2845 117),(R Z7144 u64 64),(R u117 Z2845 117),(R u117 Z2845 117)⟩⟩,⟨⟨(R Z517 u27 27),Z4219,(R Z517 u27 27),(R Z517 u27 27)⟩,⟨(R u57 Z1253 57),Z5354,(R u57 Z1253 57),(R u57 Z1253 57)⟩,⟨(R u106 Z2186 106),Z6450,(R u106 Z2186 106),(R u106 Z2186 106)⟩,⟨(R u57 Z3013 57),(R (R Z7396 u47 47) u64 64),(R u57 Z3013 57),(R u57 Z3013 57)⟩⟩,⟨⟨(R (R u78 Z702 78) u110 110),Z4480,(R (R u78 Z702 78) u110 110),(R (R u78 Z702 78) u110 110)⟩,⟨(R (R Z1470 u30 30) u61 61),Z5580,(R (R Z1470 u30 30) u61 61),(R (R Z1470 u30 30) u61 61)⟩,⟨(R (R Z2451 u103 103) u112 112),Z6725,(R (R Z2451 u103 103) u112 112),(R (R Z2451 u103 103) u112 112)⟩,⟨Z3382,(R Z7538 u64 64),Z3382,Z3382⟩⟩⟩,⟨⟨⟨(R u68 Z164 68),Z3691,(R (R Z7762 u30 30) u64 64),(R u68 Z164 68)⟩,⟨(R Z942 u27 27),Z4925,(R Z942 u27 27),(R Z942 u27 27)⟩,⟨(R Z1816 u103 103),Z5954,(R Z1816 u103 103),(R Z1816 u103 103)⟩,⟨(R u53 Z2729 53),Z6973,(R u53 Z2729 53),(R u53 Z2729 53)⟩⟩,⟨⟨(R u4 Z347 4),Z3885,(R u4 Z347 4),(R u4 Z347 4)⟩,⟨(R u86 Z1126 86),Z5199,(R u86 Z1126 86),(R u86 Z1126 86)⟩,⟨(R Z2002 u47 47),Z6214,(R Z2002 u47 47),(R Z2002 u47 47)⟩,⟨Z2906,(R Z7192 u30 30),Z2906,Z2906⟩⟩,⟨⟨(R u4 Z561 4),Z4267,(R u4 Z561 4),(R u4 Z561 4)⟩,⟨(R Z1313 u30 30),Z5385,(R Z1313 u30 30),(R Z1313 u30 30)⟩,⟨Z2222,(R Z6530 u64 64),Z2222,Z2222⟩,⟨(R u62 Z3175 62),(R Z7434 u30 30),(R u62 Z3175 62),(R u62 Z3175 62)⟩⟩,⟨⟨Z732,(R Z4521 u103 103),Z732,Z732⟩,⟨(R u32 Z1561 32),Z5679,(R u32 Z1561 32),(R u32 Z1561 32)⟩,⟨(R u121 (R u117 Z2551 117) 121),Z6786,(R u121 (R u117 Z2551 117) 121),(R u121 (R u117 Z2551 117) 121)⟩,⟨Z3428,(R Z7617 u64 64),Z3428,Z3428⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3539,Z7671,(R u65 Z25 65)⟩,⟨Z752,Z4599,Z752,Z752⟩,⟨(R u32 Z1614 32),(R (R Z5722 u103 103) u124 124),(R u32 Z1614 32),(R u32 Z1614 32)⟩,⟨Z2645,(R Z6862 u64 64),Z2645,Z2645⟩⟩,⟨⟨(R u65 Z202 65),Z3762,(R (R Z7814 u64 64) u110 110),(R u65 Z202 65)⟩,⟨(R u68 Z999 68),Z4970,(R u68 Z999 68),(R u68 Z999 68)⟩,⟨(R u68 Z1862 68),Z6034,(R u68 Z1862 68),(R u68 Z1862 68)⟩,⟨Z2753,(R Z7024 u47 47),Z2753,Z2753⟩⟩,⟨⟨(R u65 Z415 65),Z4076,(R u65 Z415 65),(R u65 Z415 65)⟩,⟨Z1163,(R Z5259 u103 103),Z1163,Z1163⟩,⟨(R (R Z2080 u103 103) u112 112),Z6318,(R (R Z2080 u103 103) u112 112),(R (R Z2080 u103 103) u112 112)⟩,⟨(R u121 Z2933 121),(R Z7261 u110 110),(R u121 Z2933 121),(R u121 Z2933 121)⟩⟩,⟨⟨Z619,Z4373,Z619,Z619⟩,⟨(R u91 Z1377 91),Z5526,(R u91 Z1377 91),(R u91 Z1377 91)⟩,⟨(R Z2266 u42 42),(R Z6638 u110 110),(R Z2266 u42 42),(R Z2266 u42 42)⟩,⟨Z3261,(R Z7458 u47 47),Z3261,Z3261⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z63 65) 68),Z3594,(R Z7704 u64 64),(R u68 (R u65 Z63 65) 68)⟩,⟨(R u1 Z814 1),Z4646,(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z1715,(R Z5793 u124 124),Z1715,Z1715⟩,⟨Z2671,Z6910,Z2671,Z2671⟩⟩,⟨⟨(R u78 Z263 78),Z3828,(R Z7842 u64 64),(R u78 Z263 78)⟩,⟨(R u117 (R u86 Z1053 86) 117),(R Z5004 u103 103),(R u117 (R u86 Z1053 86) 117),(R u117 (R u86 Z1053 86) 117)⟩,⟨Z1924,Z6094,Z1924,Z1924⟩,⟨(R u53 Z2809 53),Z7080,(R u53 Z2809 53),(R u53 Z2809 53)⟩⟩,⟨⟨(R u78 Z472 78),Z4120,(R u78 Z472 78),(R u78 Z472 78)⟩,⟨(R u32 Z1191 32),(R Z5307 u124 124),(R u32 Z1191 32),(R u32 Z1191 32)⟩,⟨(R u121 Z2126 121),Z6394,(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨(R u62 (R u57 Z2951 57) 62),(R Z7304 u47 47),(R u62 (R u57 Z2951 57) 62),(R u62 (R u57 Z2951 57) 62)⟩⟩,⟨⟨(R u78 Z680 78),Z4408,(R u78 Z680 78),(R u78 Z680 78)⟩,⟨(R u32 Z1406 32),(R Z5556 u124 124),(R u32 Z1406 32),(R u32 Z1406 32)⟩,⟨Z2347,(R Z6694 u110 110),Z2347,Z2347⟩,⟨Z3351,(R Z7482 u64 64),Z3351,Z3351⟩⟩⟩,⟨⟨⟨(R u4 Z151 4),Z3647,(R Z7732 u64 64),(R u4 Z151 4)⟩,⟨(R u86 Z897 86),(R Z4710 u124 124),(R u86 Z897 86),(R u86 Z897 86)⟩,⟨Z1771,Z5834,Z1771,Z1771⟩,⟨(R Z2713 u124 124),Z6939,(R Z2713 u124 124),(R Z2713 u124 124)⟩⟩,⟨⟨Z328,Z3873,Z328,Z328⟩,⟨(R u86 Z1114 86),Z5043,(R u86 Z1114 86),(R u86 Z1114 86)⟩,⟨(R Z1972 u110 110),Z6162,(R Z1972 u110 110),(R Z1972 u110 110)⟩,⟨(R Z2880 u64 64),(R Z7162 u64 64),(R Z2880 u64 64),(R Z2880 u64 64)⟩⟩,⟨⟨(R u91 Z531 91),Z4230,(R u91 Z531 91),(R u91 Z531 91)⟩,⟨(R u121 Z1270 121),Z5359,(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨Z2198,(R Z6478 u110 110),Z2198,Z2198⟩,⟨(R u121 Z3039 121),Z7402,(R u121 Z3039 121),(R u121 Z3039 121)⟩⟩,⟨⟨Z706,Z4494,Z706,Z706⟩,⟨Z1495,(R Z5654 u103 103),Z1495,Z1495⟩,⟨(R u48 Z2469 48),Z6736,(R u48 Z2469 48),(R u48 Z2469 48)⟩,⟨Z3388,(R Z7566 u64 64),Z3388,Z3388⟩⟩⟩,⟨⟨⟨(R u68 Z168 68),Z3721,(R (R Z7768 u30 30) u64 64),(R u68 Z168 68)⟩,⟨(R u91 Z954 91),Z4931,(R u91 Z954 91),(R u91 Z954 91)⟩,⟨(R u4 Z1825 4),Z5970,(R u4 Z1825 4),(R u4 Z1825 4)⟩,⟨(R (R u53 Z2736 53) u61 61),Z6984,(R (R u53 Z2736 53) u61 61),(R (R u53 Z2736 53) u61 61)⟩⟩,⟨⟨(R u68 Z361 68),Z3911,(R u68 Z361 68),(R u68 Z361 68)⟩,⟨Z1130,(R Z5205 u124 124),Z1130,Z1130⟩,⟨(R u48 Z2032 48),(R Z6230 u64 64),(R u48 Z2032 48),(R u48 Z2032 48)⟩,⟨Z2910,(R Z7198 u110 110),Z2910,Z2910⟩⟩,⟨⟨(R u68 Z574 68),(R Z4272 u103 103),(R u68 Z574 68),(R u68 Z574 68)⟩,⟨Z1325,Z5392,Z1325,Z1325⟩,⟨Z2228,(R Z6550 u30 30),Z2228,Z2228⟩,⟨(R (R u62 (R (R Z3182 u30 30) u61 61) 62) u64 64),Z7438,(R (R u62 (R (R Z3182 u30 30) u61 61) 62) u64 64),(R (R u62 (R (R Z3182 u30 30) u61 61) 62) u64 64)⟩⟩,⟨⟨Z736,(R Z4532 u103 103),Z736,Z736⟩,⟨Z1568,(R Z5684 u124 124),Z1568,Z1568⟩,⟨Z2582,(R Z6792 u64 64),Z2582,Z2582⟩,⟨Z3445,(R (R Z7631 u47 47) u64 64),Z3445,Z3445⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p35470 ok35470)
