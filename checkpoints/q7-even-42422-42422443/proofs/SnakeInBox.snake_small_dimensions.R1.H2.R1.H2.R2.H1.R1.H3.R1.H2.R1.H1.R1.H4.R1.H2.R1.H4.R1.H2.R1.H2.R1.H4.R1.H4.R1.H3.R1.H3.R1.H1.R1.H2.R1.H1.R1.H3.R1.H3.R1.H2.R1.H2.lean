import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H1_R1_H2_R1_H1_R1_H3_R1_H3_R1_H2_R1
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
private def s28033 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 136348368306206) (lf 155653) (lf 155653)) (node (lf 8486285992611741450374) (lf 954865387127128108) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 13893198019) (lf 124809468690492) (lf 13893198019) (lf 13893198019)) (node (lf 7449927727) (lf 108863462883376) (lf 7449927727) (lf 7449927727))) (node (node (lf 1006739467) (lf 1144013269854748677) (lf 1006739467) (lf 1006739467)) (node (lf 97318524510351) (lf 837768490630168628) (lf 97318524510351) (lf 97318524510351)) (node (lf 8855378520966094717072) (lf 114358605185036) (lf 8855378520966094717072) (lf 8855378520966094717072)) (lf 8523800679)) (node (node (lf 10403111059) (lf 14362001413) (lf 10403111059) (lf 10403111059)) (node (lf 31339772796967) (lf 16644669560) (lf 31339772796967) (lf 31339772796967)) (node (lf 136904298930389) (lf 7010483405318030360596) (lf 136904298930389) (lf 136904298930389)) (lf 3195173)) (node (node (lf 499739) (lf 1080962874132037662) (lf 499739) (lf 499739)) (node (lf 12819308721) (lf 16845488142) (lf 12819308721) (lf 12819308721)) (node (lf 16577781927) (lf 91269800181786) (lf 16577781927) (lf 16577781927)) (lf 3408231))) (node (node (node (lf 1204363) (lf 1035922481221517356) (lf 1204363) (lf 1204363)) (node (lf 12416524453) (lf 14228488236) (lf 12416524453) (lf 12416524453)) (node (lf 52232238784583) (lf 15235416144) (lf 52232238784583) (lf 52232238784583)) (node (lf 1657386792662171696) (lf 114361557975096) (lf 1657386792662171696) (lf 1657386792662171696))) (node (node (lf 112711552835723) (lf 131950321729590) (lf 112711552835723) (lf 112711552835723)) (node (lf 11215841098488869093392) (lf 136351522422836) (lf 11215841098488869093392) (lf 11215841098488869093392)) (node (lf 1098997070630109380) (lf 82472901722126) (lf 1098997070630109380) (lf 1098997070630109380)) (lf 13872496543863466033208)) (node (node (lf 954862087250813060) (lf 16643981317) (lf 954862087250813060) (lf 954862087250813060)) (node (lf 12416622761) (lf 15302557796) (lf 12416622761) (lf 12416622761)) (node (lf 69825364353055) (lf 8191210134026410508308) (lf 69825364353055) (lf 69825364353055)) (lf 3424565)) (node (node (lf 34636831121431) (lf 1080966172666970142) (lf 34636831121431) (lf 34636831121431)) (node (lf 14161600707) (lf 1022425977131155478) (lf 14161600707) (lf 14161600707)) (node (lf 16712081609) (lf 114359544709146) (lf 16712081609) (lf 16712081609)) (lf 3252619))) (node (node (node (lf 188423) (lf 963865983540641797) (lf 188423) (lf 188423)) (node (lf 12550758563) (lf 116559909929006) (lf 12550758563) (lf 12550758563)) (node (lf 122609439695047) (lf 81373255860236) (lf 122609439695047) (lf 122609439695047)) (node (lf 2007267) (lf 114361960628286) (lf 2007267) (lf 2007267))) (node (node (lf 7600842263877932630150) (lf 1116994971095728186) (lf 7600842263877932630150) (lf 7600842263877932630150)) (node (lf 8855234388183685070992) (lf 16107044918) (lf 8855234388183685070992) (lf 8855234388183685070992)) (node (lf 119311441748167) (lf 8191147080333092323342) (lf 119311441748167) (lf 119311441748167)) (lf 140204310257855)) (node (node (lf 5972893717) (lf 1144040758250029158) (lf 5972893717) (lf 5972893717)) (node (lf 105015911211163) (lf 16644833400) (lf 105015911211163) (lf 105015911211163)) (node (lf 123709622460577) (lf 738672806287671318) (lf 123709622460577) (lf 123709622460577)) (lf 3547567)) (node (node (lf 86441664369572614550798350) (lf 15435874334) (lf 86441664369572614550798350) (lf 86441664369572614550798350)) (node (lf 56630151028807) (lf 15234973722) (lf 56630151028807) (lf 56630151028807)) (node (lf 1941707) (lf 828752495416639524) (lf 1941707) (lf 1941707)) (lf 3441023))) (node (node (node (lf 1106053) (lf 98964972421172) (lf 1106053) (lf 1106053)) (node (lf 130303739076749) (lf 1026932876904267822) (lf 130303739076749) (lf 130303739076749)) (node (lf 123709085573325) (lf 87970325725196) (lf 123709085573325) (lf 123709085573325)) (lf 8121131109)) (node (node (lf 11879456911) (lf 963883579015348302) (lf 11879456911) (lf 11879456911)) (node (lf 93091568025198314593337380) (lf 1008923976758116410) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 9076798002144061472918) (lf 8191327224318187470862) (lf 9076798002144061472918) (lf 9076798002144061472918)) (lf 3162383)) (node (node (lf 3959676955) (lf 95661135872030) (lf 3959676955) (lf 3959676955)) (node (lf 1564735) (lf 1022405085738827788) (lf 1564735) (lf 1564735)) (node (lf 15906676933) (lf 7969849206241004863510) (lf 15906676933) (lf 15906676933)) (lf 3473751)) (node (node (lf 88253503491431971867082756) (lf 9371729710346070769708) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 5973286981) (lf 1022421580158320678) (lf 5973286981) (lf 5973286981)) (node (lf 893029) (lf 11140562982) (lf 893029) (lf 893029)) (lf 102263507337246)))) (node (node (node (node (lf 155659) (lf 810742499852582956) (lf 155659) (lf 155659)) (node (lf 1384489) (lf 8855274919476792344620) (lf 1384489) (lf 1384489)) (node (lf 112713566560397) (lf 1130525565012131902) (lf 112713566560397) (lf 112713566560397)) (node (lf 16175194343) (lf 122057602613296) (lf 16175194343) (lf 16175194343))) (node (node (lf 11476770955) (lf 13690650629) (lf 11476770955) (lf 11476770955)) (node (lf 105015240155279) (lf 918836590645035060) (lf 105015240155279) (lf 105015240155279)) (node (lf 14430150867) (lf 5682263785514463297550) (lf 14430150867) (lf 14430150867)) (lf 7986798647)) (node (node (lf 14161240211) (lf 1035945570965700694) (lf 14161240211) (lf 14161240211)) (node (lf 34638307581975) (lf 117661569302606) (lf 34638307581975) (lf 34638307581975)) (node (lf 136904298930377) (lf 6789149498030877360148) (lf 136904298930377) (lf 136904298930377)) (lf 3260711)) (node (node (lf 4093911053) (lf 117653515976734) (lf 4093911053) (lf 4093911053)) (node (lf 104465954111648) (lf 1022418280415428628) (lf 104465954111648) (lf 104465954111648)) (node (lf 16711999717) (lf 828746997858500634) (lf 16711999717) (lf 16711999717)) (lf 3457387))) (node (node (node (lf 1597587) (lf 1144008872278605868) (lf 1597587) (lf 1597587)) (node (lf 1515689) (lf 125355869110316) (lf 1515689) (lf 1515689)) (node (lf 52232104501263) (lf 16846094424) (lf 52232104501263) (lf 52232104501263)) (node (lf 16175177937) (lf 882809985133166652) (lf 16175177937) (lf 16175177937))) (node (node (lf 7527046280383705464964) (lf 139646903238710) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 11879702701) (lf 116560715268150) (lf 11879702701) (lf 11879702701)) (node (lf 1098995421161226388) (lf 7010456380421731205134) (lf 1098995421161226388) (lf 1098995421161226388)) (lf 16712114361)) (node (node (lf 84023517438318590189256710) (lf 17046757502) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (node (lf 136901614280857) (lf 17047388286) (lf 136901614280857) (lf 136901614280857)) (node (lf 140202833862871) (lf 8191291198819703324692) (lf 140202833862871) (lf 140202833862871)) (lf 3424567)) (node (node (lf 52231030448159) (lf 15034056734) (lf 52231030448159) (lf 52231030448159)) (node (lf 11953940559313576148996) (lf 15234940950) (lf 11953940559313576148996) (lf 11953940559313576148996)) (node (lf 1080990369708572840) (lf 96767761055776) (lf 1080990369708572840) (lf 1080990369708572840)) (lf 3449251))) (node (node (node (lf 1237127) (lf 11678048302) (lf 1237127) (lf 1237127)) (node (lf 33538393350181) (lf 918836590242381870) (lf 33538393350181) (lf 33538393350181)) (node (lf 131406606491791) (lf 6789077436038792790028) (lf 131406606491791) (lf 131406606491791)) (node (lf 2023651) (lf 114362363281476) (lf 2023651) (lf 2023651))) (node (node (lf 1140973581) (lf 14228750469) (lf 1140973581) (lf 1140973581)) (node (lf 3959873587) (lf 1144039658134208566) (lf 3959873587) (lf 3959873587)) (node (lf 135804250415303) (lf 7674674275065304383502) (lf 135804250415303) (lf 135804250415303)) (lf 1148555360443547838)) (node (node (lf 10268893333) (lf 783720896249823262) (lf 10268893333) (lf 10268893333)) (node (lf 1126002723126591642) (lf 131956831289446) (lf 1126002723126591642) (lf 1126002723126591642)) (node (lf 1013431976446263456) (lf 8191102048734865047574) (lf 1013431976446263456) (lf 1013431976446263456)) (lf 3342661)) (node (node (lf 15100813457) (lf 125359358771230) (lf 15100813457) (lf 15100813457)) (node (lf 127008023044291) (lf 1022425977802244128) (lf 127008023044291) (lf 127008023044291)) (node (lf 1958091) (lf 999889283538452516) (lf 1958091) (lf 1958091)) (lf 95666571689989))) (node (node (node (lf 1646727) (lf 116560313229364) (lf 1646727) (lf 1646727)) (node (lf 1062946280693907596) (lf 1080980470479323182) (lf 1062946280693907596) (lf 1062946280693907596)) (node (lf 132505178595529) (lf 7010510422517748121612) (lf 132505178595529) (lf 132505178595529)) (lf 7852564533)) (node (node (lf 14026940557) (lf 1080977169192976462) (lf 14026940557) (lf 14026940557)) (node (lf 101716973740197) (lf 126456320278586) (lf 101716973740197) (lf 101716973740197)) (node (lf 12691900403601495359512) (lf 6124994653782087483412) (lf 12691900403601495359512) (lf 12691900403601495359512)) (lf 3326223)) (node (node (lf 12483518602) (lf 123156979630110) (lf 12483518602) (lf 12483518602)) (node (lf 34638576082975) (lf 1022439170599796748) (lf 34638576082975) (lf 34638576082975)) (node (lf 15369543845) (lf 114359276273686) (lf 15369543845) (lf 15369543845)) (lf 3277145)) (node (node (lf 99517413531813) (lf 98967589650476) (lf 99517413531813) (lf 99517413531813)) (node (lf 14564270279) (lf 15235072038) (lf 14564270279) (lf 14564270279)) (node (lf 16175177933) (lf 108862791794726) (lf 16175177933) (lf 16175177933)) (lf 14228168734)))) (node (node (node (node (lf 548883) (lf 112161729847340) (lf 548883) (lf 548883)) (node (lf 3288670245) (lf 963882481986748460) (lf 3288670245) (lf 3288670245)) (node (lf 130305886822541) (lf 16845930564) (lf 130305886822541) (lf 130305886822541)) (node (lf 17114718439) (lf 12348522552) (lf 17114718439) (lf 17114718439))) (node (node (lf 13624270987) (lf 442373) (lf 13624270987) (lf 13624270987)) (node (lf 131404458745999) (lf 8412553066105004310580) (lf 131404458745999) (lf 131404458745999)) (node (lf 14430134419) (lf 8191020979543525720078) (lf 14430134419) (lf 14430134419)) (lf 16712130775)) (node (node (lf 99516071190675) (lf 1144031962157006934) (lf 99516071190675) (lf 99516071190675)) (node (lf 93696104730988573316399126) (lf 126457662455886) (lf 93696104730988573316399126) (lf 93696104730988573316399126)) (node (lf 9150593986187843240088) (lf 96766955749396) (lf 9150593986187843240088) (lf 9150593986187843240088)) (lf 3408175)) (node (node (lf 172045) (lf 139646432886814) (lf 172045) (lf 172045)) (node (lf 104465954111648) (lf 1022439171136667668) (lf 104465954111648) (lf 104465954111648)) (node (lf 16175128745) (lf 999883785980313626) (lf 16175128745) (lf 16175128745)) (lf 3441009))) (node (node (node (lf 172037) (lf 95666571755566) (lf 172037) (lf 172037)) (node (lf 3959808043) (lf 8855473077860397006892) (lf 3959808043) (lf 3959808043)) (node (lf 122609573945547) (lf 7010402336126691033100) (lf 122609573945547) (lf 122609573945547)) (node (lf 1085498367919390896) (lf 999903577189630012) (lf 1085498367919390896) (lf 1085498367919390896))) (node (node (lf 43433863667727) (lf 116560715882554) (lf 43433863667727) (lf 43433863667727)) (node (lf 11879702673) (lf 1144016568389681206) (lf 11879702673) (lf 11879702673)) (node (lf 48934106587159) (lf 7010483402019495477262) (lf 48934106587159) (lf 48934106587159)) (lf 2056379)) (node (node (lf 963853893275631750) (lf 139653010219134) (lf 963853893275631750) (lf 963853893275631750)) (node (lf 1531963) (lf 125358687682646) (lf 1531963) (lf 1531963)) (node (lf 123160269340878) (lf 7010456384819777716246) (lf 123160269340878) (lf 123160269340878)) (lf 3277113)) (node (node (lf 34636696870927) (lf 1736734) (lf 34636696870927) (lf 34636696870927)) (node (lf 125908377182403) (lf 1022407285701640218) (lf 125908377182403) (lf 125908377182403)) (node (lf 909421) (lf 10737909792) (lf 909421) (lf 909421)) (lf 3391869))) (node (node (node (lf 598023) (lf 1080959575597105157) (lf 598023) (lf 598023)) (node (lf 90673421238059478307651620) (lf 102266258800686) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (node (lf 8781650092566125297806) (lf 5903651734897633214476) (lf 8781650092566125297806) (lf 8781650092566125297806)) (node (lf 2056403) (lf 122059079008326) (lf 2056403) (lf 2056403))) (node (node (lf 2214731789) (lf 1671303) (lf 2214731789) (lf 2214731789)) (node (lf 12550824099) (lf 954876383183093818) (lf 12550824099) (lf 12550824099)) (node (lf 135804653068487) (lf 999877188910546958) (lf 135804653068487) (lf 135804653068487)) (lf 3482023)) (node (node (lf 10805780629) (lf 112161729118238) (lf 10805780629) (lf 10805780629)) (node (lf 4094124085) (lf 1080990369439416422) (lf 4094124085) (lf 4094124085)) (node (lf 1876195) (lf 828744798835245078) (lf 1876195) (lf 1876195)) (lf 3342663)) (node (node (lf 11476967587) (lf 1080990361923141662) (lf 11476967587) (lf 11476967587)) (node (lf 8486466154191170060422) (lf 1022408385884373028) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 2056395) (lf 118758262374436) (lf 2056395) (lf 2056395)) (lf 117656804573189))) (node (node (node (lf 1646725) (lf 12080685108) (lf 1646725) (lf 1646725)) (node (lf 34637904994343) (lf 131953073193006) (lf 34637904994343) (lf 34637904994343)) (node (lf 123709085556937) (lf 8191183108030599725068) (lf 123709085556937) (lf 123709085556937)) (lf 16443547861)) (node (node (lf 7674638256168252850316) (lf 1736709) (lf 7674638256168252850316) (lf 7674638256168252850316)) (node (lf 134702591025317) (lf 1026943872825851962) (lf 134702591025317) (lf 134702591025317)) (node (lf 136903762043093) (lf 82473304375316) (lf 136903762043093) (lf 136903762043093)) (lf 3211543)) (node (node (lf 2214813709) (lf 98959670804510) (lf 2214813709) (lf 2214813709)) (node (lf 69823216672815) (lf 1022401787338113038) (lf 69823216672815) (lf 69823216672815)) (node (lf 65427854647335) (lf 720660606801412122) (lf 65427854647335) (lf 65427854647335)) (lf 3277151)) (node (node (lf 8412490009117514285188) (lf 9371756731943835041836) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 1646789) (lf 16845766704) (lf 1646789) (lf 1646789)) (node (lf 15906480301) (lf 122056931524646) (lf 15906480301) (lf 15906480301)) (lf 245765)))) (node (node (node (node (lf 1597573) (lf 963864887183458348) (lf 1597573) (lf 1597573)) (node (lf 11879653543) (lf 1080976072298594348) (lf 11879653543) (lf 11879653543)) (node (lf 1062963875027697804) (lf 15235334214) (lf 1062963875027697804) (lf 1062963875027697804)) (node (lf 17114718383) (lf 8191237175415384080440) (lf 17114718383) (lf 17114718383))) (node (node (lf 1155085) (lf 15033491510) (lf 1155085) (lf 1155085)) (node (lf 8781505959783715651726) (lf 113261777895476) (lf 8781505959783715651726) (lf 8781505959783715651726)) (node (lf 117112149942421) (lf 6124994650483552600078) (lf 117112149942421) (lf 117112149942421)) (lf 1144050661371723990)) (node (node (lf 810731505810817156) (lf 15301927012) (lf 810731505810817156) (lf 810731505810817156)) (node (lf 11511025036863824265240) (lf 8855473096552094679118) (lf 11511025036863824265240) (lf 11511025036863824265240)) (node (lf 1826911) (lf 101165002326036) (lf 1826911) (lf 1826911)) (lf 3260721)) (node (node (lf 18144022454287) (lf 963872580610506782) (lf 18144022454287) (lf 18144022454287)) (node (lf 13356277955) (lf 1022405086409916438) (lf 13356277955) (lf 13356277955)) (node (lf 16175112393) (lf 107762474844186) (lf 16175112393) (lf 16175112393)) (lf 3391859))) (node (node (node (lf 1220741) (lf 112161864065070) (lf 1220741) (lf 1220741)) (node (lf 11611234443) (lf 98967723868206) (lf 11611234443) (lf 11611234443)) (node (lf 114912858267791) (lf 5903624713299868942348) (lf 114912858267791) (lf 114912858267791)) (node (lf 679987) (lf 13959299132) (lf 679987) (lf 679987))) (node (node (lf 113811198713999) (lf 1026922978682372154) (lf 113811198713999) (lf 113811198713999)) (node (lf 11879686289) (lf 1736758) (lf 11879686289) (lf 11879686289)) (node (lf 47834326425623) (lf 90169483231246) (lf 47834326425623) (lf 47834326425623)) (lf 1720444884563640382)) (node (node (lf 1677910037) (lf 1144039658604183652) (lf 1677910037) (lf 1677910037)) (node (lf 11584825526706189451290) (lf 8855473100950141190230) (lf 11584825526706189451290) (lf 11584825526706189451290)) (node (lf 139652943757518) (lf 7010483406417541988374) (lf 139652943757518) (lf 139652943757518)) (lf 3440955)) (node (node (lf 52228882882575) (lf 1035945568885194782) (lf 52228882882575) (lf 52228882882575)) (node (lf 7822338331541218279556) (lf 1022431474957811738) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 13355938164704931299370) (lf 747687702123823140) (lf 13355938164704931299370) (lf 13355938164704931299370)) (lf 3539325))) (node (node (node (lf 204817) (lf 1116988374025961518) (lf 204817) (lf 204817)) (node (lf 95119232770189) (lf 9150422825756193669166) (lf 95119232770189) (lf 95119232770189)) (node (lf 62127843434513) (lf 84671790792716) (lf 62127843434513) (lf 62127843434513)) (lf 1728691)) (node (node (lf 5436088337) (lf 131955086631024) (lf 5436088337) (lf 5436088337)) (node (lf 33538930286629) (lf 1080980471284629562) (lf 33538930286629) (lf 33538930286629)) (node (lf 9076798002144061571270) (lf 107761669537806) (lf 9076798002144061571270) (lf 9076798002144061571270)) (lf 3260681)) (node (node (lf 14563942553) (lf 1080958476085461022) (lf 14563942553) (lf 14563942553)) (node (lf 4094074925) (lf 9372063008604333998182) (lf 4094074925) (lf 4094074925)) (node (lf 1876069) (lf 855766396733718550) (lf 1876069) (lf 1876069)) (lf 3211601)) (node (node (lf 8338730055520019054755) (lf 6641611587432091074604) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 4899528773) (lf 1022424878559035428) (lf 4899528773) (lf 4899528773)) (node (lf 1941613) (lf 7010591501604692099110) (lf 1941613) (lf 1941613)) (lf 95666571690014))) (node (node (node (lf 1384601) (lf 1035926879268028468) (lf 1384601) (lf 1384601)) (node (lf 91277957943850287122169894) (lf 9371972905825460846638) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (node (lf 132505178579089) (lf 9395732492) (lf 132505178579089) (lf 132505178579089)) (lf 8523817079)) (node (node (lf 10134659219) (lf 126458065363046) (lf 10134659219) (lf 10134659219)) (node (lf 1098979476296319124) (lf 1736908) (lf 1098979476296319124) (lf 1098979476296319124)) (node (lf 123709622509721) (lf 8191048004439824875540) (lf 123709622509721) (lf 123709622509721)) (lf 3408159)) (node (node (lf 4093861909) (lf 12080021534) (lf 4093861909) (lf 4093861909)) (node (lf 17114325179) (lf 1022431474152505358) (lf 17114325179) (lf 17114325179)) (node (lf 16577847527) (lf 90170288537626) (lf 16577847527) (lf 16577847527)) (lf 3391845)) (node (node (lf 1368103) (lf 963864884029079596) (lf 1368103) (lf 1368103)) (node (lf 1663051) (lf 15235219512) (lf 1663051) (lf 1663051)) (node (lf 7584211023) (lf 11811651632) (lf 7584211023) (lf 7584211023)) (lf 126452763508766))))) (node (node (node (node (node (lf 548869) (lf 139646903238686) (lf 548869) (lf 548869)) (node (lf 1035920284480454790) (lf 7896044227642150830124) (lf 1035920284480454790) (lf 1035920284480454790)) (node (lf 13893197963) (lf 1859644) (lf 13893197963) (lf 13893197963)) (node (lf 8523735119) (lf 114361021104176) (lf 8523735119) (lf 8523735119))) (node (node (lf 1812062219) (lf 1144013270325116980) (lf 1812062219) (lf 1812062219)) (node (lf 105015240155303) (lf 112162266071092) (lf 105015240155303) (lf 105015240155303)) (node (lf 8855446076609906933904) (lf 118756651761676) (lf 8855446076609906933904) (lf 8855446076609906933904)) (lf 8523800663)) (node (node (lf 12013723795) (lf 14362402902) (lf 12013723795) (lf 12013723795)) (node (lf 34638441930791) (lf 17047322750) (lf 34638441930791) (lf 34638441930791)) (node (lf 123709622493337) (lf 8191075026037589147668) (lf 123709622493337) (lf 123709622493337)) (lf 3260709)) (node (node (lf 2214764557) (lf 1144013269854748702) (lf 2214764557) (lf 2214764557)) (node (lf 12819308705) (lf 1022401787740766228) (lf 12819308705) (lf 12819308705)) (node (lf 15503777959) (lf 792718200839471130) (lf 15503777959) (lf 15503777959)) (lf 3424615))) (node (node (node (lf 1335435) (lf 1080958476085460997) (lf 1335435) (lf 1335435)) (node (lf 1384613) (lf 1117009267364134956) (lf 1384613) (lf 1384613)) (node (lf 44535523106831) (lf 16846028880) (lf 44535523106831) (lf 44535523106831)) (node (lf 13577312605488510795824) (lf 8191327247407931654200) (lf 13577312605488510795824) (lf 13577312605488510795824))) (node (node (lf 112711552868493) (lf 136347495350277) (lf 112711552868493) (lf 112711552868493)) (node (lf 11216124826914795094032) (lf 139650057355316) (lf 11216124826914795094032) (lf 11216124826914795094032)) (node (lf 972894631594852500) (lf 5903651735997144842254) (lf 972894631594852500) (lf 972894631594852500)) (lf 16712130777)) (node (node (lf 1237015) (lf 16644087928) (lf 1237015) (lf 1237015)) (node (lf 12416622745) (lf 15436775526) (lf 12416622745) (lf 12416622745)) (node (lf 1576312102153994270) (lf 104463537258516) (lf 1576312102153994270) (lf 1576312102153994270)) (lf 3473717)) (node (node (lf 52229017165847) (lf 1116994970222805022) (lf 52229017165847) (lf 52229017165847)) (node (lf 8338874188302428700867) (lf 1022431474689376278) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 16712081577) (lf 118757591285786) (lf 16712081577) (lf 16712081577)) (lf 3375481))) (node (node (node (lf 319495) (lf 963865986695086126) (lf 319495) (lf 319495)) (node (lf 12550758539) (lf 11677384750) (lf 12550758539) (lf 12550758539)) (node (lf 122609439694991) (lf 5682272791614206427148) (lf 122609439694991) (lf 122609439694991)) (node (lf 2007251) (lf 118760007204926) (lf 2007251) (lf 2007251))) (node (node (lf 927837190414786694) (lf 1144016568389681157) (lf 927837190414786694) (lf 927837190414786694)) (node (lf 1466419) (lf 16643981366) (lf 1466419) (lf 1466419)) (node (lf 122610110881991) (lf 96766553096206) (lf 122610110881991) (lf 122610110881991)) (lf 140203773386943)) (node (node (lf 3825475609) (lf 1144046255204073477) (lf 3825475609) (lf 3825475609)) (node (lf 1126004372998078634) (lf 17047486590) (lf 1126004372998078634) (lf 1126004372998078634)) (node (lf 123709958062288) (lf 90170020102166) (lf 123709958062288) (lf 123709958062288)) (lf 3195205)) (node (node (lf 86441664369572064459407374) (lf 16107044894) (lf 86441664369572064459407374) (lf 86441664369572064459407374)) (node (lf 56630687948871) (lf 16845586458) (lf 56630687948871) (lf 56630687948871)) (node (lf 1941675) (lf 7674674287159932289060) (lf 1941675) (lf 1941675)) (lf 3473791))) (node (node (node (lf 1187975) (lf 837768495663366196) (lf 1187975) (lf 1187975)) (node (lf 792728653582860428) (lf 954876382377787438) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 132505178595533) (lf 6125057699778824273932) (lf 132505178595533) (lf 132505178595533)) (lf 8121131061)) (node (node (lf 14026940559) (lf 13825064965) (lf 14026940559) (lf 14026940559)) (node (lf 93091568007182266614972436) (lf 8412679170193105797178) (lf 93091568007182266614972436) (lf 93091568007182266614972436)) (node (lf 9076798001593970114710) (lf 118756785979406) (lf 9076798001593970114710) (lf 9076798001593970114710)) (lf 3244303)) (node (node (lf 102264984453258) (lf 837765192095219742) (lf 102264984453258) (lf 102264984453258)) (node (lf 34638576148527) (lf 1022418279878557708) (lf 34638576148527) (lf 34638576148527)) (node (lf 15906676901) (lf 8191210135125922136086) (lf 15906676901) (lf 15906676901)) (lf 3178841)) (node (node (lf 99517413499043) (lf 810742494550982700) (lf 99517413499043) (lf 99517413499043)) (node (lf 5973352521) (lf 1022425978204897318) (lf 5973352521) (lf 5973352521)) (node (lf 7315693613) (lf 7674701309857208188966) (lf 7315693613) (lf 7315693613)) (lf 102263641554974)))) (node (node (node (node (lf 286731) (lf 94566925910060) (lf 286731) (lf 286731)) (node (lf 2751782949) (lf 9150422824656682041388) (lf 2751782949) (lf 2751782949)) (node (lf 130306155323589) (lf 15235268670) (lf 130306155323589) (lf 130306155323589)) (node (lf 17114734831) (lf 855785088431390776) (lf 17114734831) (lf 17114734831))) (node (node (lf 13624254603) (lf 13691297846) (lf 13624254603) (lf 13624254603)) (node (lf 131403519221903) (lf 7600896326860307644468) (lf 131403519221903) (lf 131403519221903)) (node (lf 14295916739) (lf 5903624714399380570126) (lf 14295916739) (lf 14295916739)) (lf 7986667575)) (node (node (lf 7748434236364146507923) (lf 1080981567239487574) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 93696104730989123407855654) (lf 1008923978100293710) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 136904298930329) (lf 7010510426915794632724) (lf 136904298930329) (lf 136904298930329)) (lf 3391789)) (node (node (lf 270349) (lf 442398) (lf 270349) (lf 270349)) (node (lf 12752191664) (lf 124804502355988) (lf 12752191664) (lf 12752191664)) (node (lf 15504023753) (lf 8191183115727181119514) (lf 15504023753) (lf 15504023753)) (lf 3285391))) (node (node (node (lf 1597603) (lf 810743599364210734) (lf 1597603) (lf 1597603)) (node (lf 1400875) (lf 131952938975276) (lf 1400875) (lf 1400875)) (node (lf 100949364644900102929465414) (lf 16846143582) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (node (lf 16175177905) (lf 891817184522125372) (lf 16175177905) (lf 16175177905))) (node (node (lf 918828891447050372) (lf 139647037456438) (lf 918828891447050372) (lf 918828891447050372)) (node (lf 97318524526737) (lf 12482723894) (lf 97318524526737) (lf 97318524526737)) (node (lf 1098997070629994644) (lf 8191048001141289992206) (lf 1098997070629994644) (lf 1098997070629994644)) (lf 16711884985)) (node (node (lf 84023517546404981246148614) (lf 126458870669414) (lf 84023517546404981246148614) (lf 84023517546404981246148614)) (node (lf 16711622825) (lf 1080990368634110054) (lf 16711622825) (lf 16711622825)) (node (lf 140202833862863) (lf 122055723565076) (lf 140202833862863) (lf 140202833862863)) (lf 3473719)) (node (node (lf 17044242358287) (lf 963883575726948382) (lf 17044242358287) (lf 17044242358287)) (node (lf 1459221259681832964) (lf 16845553686) (lf 1459221259681832964) (lf 1459221259681832964)) (node (lf 1117019166727536808) (lf 101165807632416) (lf 1117019166727536808) (lf 1117019166727536808)) (lf 3187075))) (node (node (node (lf 1368199) (lf 123156980342830) (lf 1368199) (lf 1368199)) (node (lf 26941055082509) (lf 7600896323561772761134) (lf 26941055082509) (lf 26941055082509)) (node (lf 8781650092566125297862) (lf 7010438364923710062604) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 2023635) (lf 118760409858116) (lf 2023635) (lf 2023635))) (node (node (lf 2214731791) (lf 117661435486294) (lf 2214731791) (lf 2214731791)) (node (lf 12550840499) (lf 1144050653250650166) (lf 12550840499) (lf 12550840499)) (node (lf 119311441649815) (lf 8191183109130111352846) (lf 119311441649815) (lf 119311441649815)) (lf 1148555359906676926)) (node (node (lf 10805780631) (lf 810742494416699422) (lf 10805780631) (lf 10805780631)) (node (lf 9224227823600260169882) (lf 136355548954736) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 123709555343520) (lf 91269531746326) (lf 123709555343520) (lf 123709555343520)) (lf 3211591)) (node (node (lf 123156108083344) (lf 126458870415390) (lf 123156108083344) (lf 123156108083344)) (node (lf 127008023109831) (lf 1130525562998865952) (lf 127008023109831) (lf 127008023109831)) (node (lf 1958059) (lf 11006345252) (lf 1958059) (lf 1958059)) (lf 9060139013))) (node (node (node (lf 1187973) (lf 116560312565767) (lf 1187973) (lf 1187973)) (node (lf 1062944631225090188) (lf 117659421818926) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 132506252353743) (lf 7010555458514021908492) (lf 132506252353743) (lf 132506252353743)) (lf 16712114405)) (node (node (lf 11879587985) (lf 1080977169327194190) (lf 11879587985) (lf 11879587985)) (node (lf 101716973740181) (lf 131953878499386) (lf 101716973740181) (lf 101716973740181)) (node (lf 1549304248486395928) (lf 6789077440436839301140) (lf 1549304248486395928) (lf 1549304248486395928)) (lf 3195157)) (node (node (lf 102264984453258) (lf 1080959575597105182) (lf 102264984453258) (lf 102264984453258)) (node (lf 69823216705583) (lf 15234859020) (lf 69823216705583) (lf 69823216705583)) (node (lf 9003074083391570215076) (lf 8191327228716233981974) (lf 9003074083391570215076) (lf 9003074083391570215076)) (lf 3293529)) (node (node (lf 125906229469349) (lf 1008905284120641580) (lf 125906229469349) (lf 125906229469349)) (node (lf 1646791) (lf 16845684774) (lf 1646791) (lf 1646791)) (node (lf 16175177901) (lf 114360350015526) (lf 16175177901) (lf 16175177901)) (lf 117653515780101)))) (node (node (node (node (lf 1138821) (lf 927836090164428844) (lf 1138821) (lf 1138821)) (node (lf 3825541157) (lf 13691617324) (lf 3825541157) (lf 3825541157)) (node (lf 1062963875027697860) (lf 1022431477910601798) (lf 1062963875027697860) (lf 1062963875027697860)) (node (lf 16040911055) (lf 7674701319752812838968) (lf 16040911055) (lf 16040911055))) (node (node (lf 11476885643) (lf 1089590) (lf 11476885643) (lf 11476885643)) (node (lf 7010555477762724118670) (lf 8855274923874838855732) (lf 7010555477762724118670) (lf 7010555477762724118670)) (node (lf 963886882651390098) (lf 81373390077966) (lf 963886882651390098) (lf 963886882651390098)) (lf 17114783975)) (node (node (lf 117108257235091) (lf 1835141) (lf 117108257235091) (lf 117108257235091)) (node (lf 1515577) (lf 131955220676686) (lf 1515577) (lf 1515577)) (node (lf 9150562459341049888920) (lf 828743699323617300) (lf 9150562459341049888920) (lf 9150562459341049888920)) (lf 3440943)) (node (node (lf 499733) (lf 112162668757022) (lf 499733) (lf 499733)) (node (lf 12349472928) (lf 15234924564) (lf 12349472928) (lf 12349472928)) (node (lf 16711999689) (lf 10335256602) (lf 16711999689) (lf 16711999689)) (lf 3457393))) (node (node (node (lf 303109) (lf 837765197128482862) (lf 303109) (lf 303109)) (node (lf 11745468587) (lf 9371981911925203976236) (lf 11745468587) (lf 11745468587)) (node (lf 114912858300559) (lf 8190993956846249820172) (lf 114912858300559) (lf 114912858300559)) (node (lf 974965) (lf 12751192124) (lf 974965) (lf 974965))) (node (node (lf 81604190059559036492267526) (lf 963872583899070522) (lf 81604190059559036492267526) (lf 81604190059559036492267526)) (node (lf 16174686383) (lf 1671222) (lf 16174686383) (lf 16174686383)) (node (lf 52232775721031) (lf 8191075022739054264334) (lf 52232775721031) (lf 52232775721031)) (lf 208914994790460)) (node (node (lf 963853893275631750) (lf 1035953267547095140) (lf 963853893275631750) (lf 963853893275631750)) (node (lf 34638710399003) (lf 131955757547606) (lf 34638710399003) (lf 34638710399003)) (node (lf 139653010940118) (lf 8191048005539336503318) (lf 139653010940118) (lf 139653010940118)) (lf 3309881)) (node (node (lf 52228882915343) (lf 139652204838942) (lf 52228882915343) (lf 52228882915343)) (node (lf 117111747322053) (lf 124804905009178) (lf 117111747322053) (lf 117111747322053)) (node (lf 892971) (lf 8191210140623480274976) (lf 892971) (lf 892971)) (lf 3416479))) (node (node (node (lf 139269) (lf 1080959577006932014) (lf 139269) (lf 139269)) (node (lf 90673421238059478307651596) (lf 1008908582789791790) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 8781650092566125265038) (lf 693631312455745548) (lf 8781650092566125265038) (lf 8781650092566125265038)) (node (lf 2056371) (lf 122059750096976) (lf 2056371) (lf 2056371))) (node (node (lf 3288473613) (lf 15034056837) (lf 3288473613) (lf 3288473613)) (node (lf 12550824083) (lf 8855364999165921312826) (lf 12550824083) (lf 12550824083)) (node (lf 122609976533143) (lf 9529950222) (lf 122609976533143) (lf 122609976533143)) (lf 3547567)) (node (node (lf 12416393365) (lf 11543085086) (lf 12416393365) (lf 12416393365)) (node (lf 4094124077) (lf 1144040764222718054) (lf 4094124077) (lf 4094124077)) (node (lf 1892579) (lf 7674674279463350894614) (lf 1892579) (lf 1892579)) (lf 3440975)) (node (node (lf 12013838499) (lf 1117019159478976542) (lf 12013838499) (lf 12013838499)) (node (lf 8486466157489772093574) (lf 1022418281489170468) (lf 8486466157489772093574) (lf 8486466157489772093574)) (node (lf 2056363) (lf 8191147093527231856678) (lf 2056363) (lf 2056363)) (lf 131950455947269))) (node (node (node (lf 1253521) (lf 123157382996020) (lf 1253521) (lf 1253521)) (node (lf 26941189316623) (lf 136351119769646) (lf 26941189316623) (lf 26941189316623)) (node (lf 132505178579145) (lf 101164465455116) (lf 132505178579145) (lf 132505178579145)) (lf 16443547829)) (node (node (lf 1204243) (lf 1736837) (lf 1204243) (lf 1204243)) (node (lf 134702322458773) (lf 1080987068354396218) (lf 134702322458773) (lf 134702322458773)) (node (lf 119311441764505) (lf 5903651739295679725588) (lf 119311441764505) (lf 119311441764505)) (lf 3227927)) (node (node (lf 4093911067) (lf 837768490630152222) (lf 4093911067) (lf 4093911067)) (node (lf 69823216672799) (lf 1130488178395004942) (lf 69823216672799) (lf 69823216672799)) (node (lf 13208400242012121219142) (lf 7010483408616565243930) (lf 13208400242012121219142) (lf 13208400242012121219142)) (lf 3318163)) (node (node (lf 8412526037914533249156) (lf 837764092583657516) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 14564335817) (lf 101161714024504) (lf 14564335817) (lf 14564335817)) (node (lf 1957999) (lf 101166881374256) (lf 1957999) (lf 1957999)) (lf 1089566)))) (node (node (node (node (lf 1138823) (lf 963864887317676076) (lf 1138823) (lf 1138823)) (node (lf 12416524455) (lf 1117004869317623852) (lf 12416524455) (lf 12416524455)) (node (lf 1062962225558880396) (lf 16845946950) (lf 1062962225558880396) (lf 1062962225558880396)) (node (lf 16040714415) (lf 7674737348549831868472) (lf 16040714415) (lf 16040714415))) (node (node (lf 3020038157) (lf 125353251864630) (lf 3020038157) (lf 3020038157)) (node (lf 8781505959783715618958) (lf 14228553780) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 119311307415701) (lf 675618013457858574) (lf 119311307415701) (lf 119311307415701)) (lf 2039929)) (node (node (lf 954846693886673028) (lf 15435874309) (lf 954846693886673028) (lf 954846693886673028)) (node (lf 94300641405253634983526424) (lf 9372026966613175435342) (lf 94300641405253634983526424) (lf 94300641405253634983526424)) (node (lf 69825364418639) (lf 855765297222090772) (lf 69825364418639) (lf 69825364418639)) (lf 3309873)) (node (node (lf 34636831121435) (lf 12482723870) (lf 34636831121435) (lf 34636831121435)) (node (lf 13624713411) (lf 1022408384944848918) (lf 13624713411) (lf 13624713411)) (node (lf 16175112361) (lf 8191246166121964421146) (lf 16175112361) (lf 16175112361)) (lf 3424627))) (node (node (node (lf 1351813) (lf 927837189810274350) (lf 1351813) (lf 1351813)) (node (lf 11745452195) (lf 9150395804158429397038) (lf 11745452195) (lf 11745452195)) (node (lf 131406606508239) (lf 666609714691473420) (lf 131406606508239) (lf 131406606508239)) (node (lf 13651122103079349665842) (lf 14496235580) (lf 13651122103079349665842) (lf 13651122103079349665842))) (node (node (lf 113811198697611) (lf 1035930177802911802) (lf 113811198697611) (lf 113811198697611)) (node (lf 16174686381) (lf 131955623329846) (lf 16174686381) (lf 16174686381)) (node (lf 52232641372183) (lf 747675607495917582) (lf 52232641372183) (lf 52232641372183)) (lf 1720444884563509310)) (node (node (lf 3825410071) (lf 1144039658738401380) (lf 3825410071) (lf 3825410071)) (node (lf 11584834533905444192282) (lf 9372026971011221946454) (lf 11584834533905444192282) (lf 11584834533905444192282)) (node (lf 123710025179345) (lf 8191075027137100775446) (lf 123710025179345) (lf 123710025179345)) (lf 3473723)) (node (node (lf 52231030431767) (lf 1080981565829988382) (lf 52231030431767) (lf 52231030431767)) (node (lf 8412634141899923931268) (lf 1022435873004388378) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 1958125) (lf 7010510435711887654948) (lf 1958125) (lf 1958125)) (lf 3359103))) (node (node (node (lf 335889) (lf 1144009971319816197) (lf 335889) (lf 335889)) (node (lf 97318390243469) (lf 9371783754641110941742) (lf 97318390243469) (lf 97318390243469)) (node (lf 1513254010252492816) (lf 720652910220017676) (lf 1513254010252492816) (lf 1513254010252492816)) (lf 9224480056518695862450)) (node (node (lf 5436219409) (lf 136353133035525) (lf 5436219409) (lf 5436219409)) (node (lf 33538930286613) (lf 1117009268303659066) (lf 33538930286613) (lf 33538930286613)) (node (lf 8191327264458147414166) (lf 8191246159524894654478) (lf 8191327264458147414166) (lf 8191327264458147414166)) (lf 3293449)) (node (node (lf 14564139161) (lf 1116987273641295902) (lf 14564139161) (lf 14564139161)) (node (lf 4094074925) (lf 1022398488668962828) (lf 4094074925) (lf 4094074925)) (node (lf 13134604257418382426180) (lf 999881586957058070) (lf 13134604257418382426180) (lf 13134604257418382426180)) (lf 3244369)) (node (node (lf 1351717) (lf 6862972516317008347180) (lf 1351717) (lf 1351717)) (node (lf 5436416071) (lf 1022431475628900388) (lf 5436416071) (lf 5436416071)) (node (lf 7584194661) (lf 7674674288259443916838) (lf 7584194661) (lf 7584194661)) (lf 98964972404766))) (node (node (node (lf 1646745) (lf 1080962874132037637) (lf 1646745) (lf 1646745)) (node (lf 91277957943850287122137102) (lf 9371981913024715604014) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (node (lf 132506252353737) (lf 8191210129628363997196) (lf 132506252353737) (lf 132506252353737)) (lf 8121147495)) (node (node (lf 10403094675) (lf 131955623329797) (lf 10403094675) (lf 10403094675)) (node (lf 9002839869819446395028) (lf 14362968150) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 136903762043081) (lf 84672327663636) (lf 136903762043081) (lf 136903762043081)) (lf 3490079)) (node (node (lf 221205) (lf 123157382332446) (lf 221205) (lf 221205)) (node (lf 17114325167) (lf 1022435872199081998) (lf 17114325167) (lf 17114325167)) (node (lf 16040911047) (lf 747682204565684250) (lf 16040911047) (lf 16040911047)) (lf 3424613)) (node (node (lf 56628540203047) (lf 11543167020) (lf 56628540203047) (lf 56628540203047)) (node (lf 13893214411) (lf 16845832248) (lf 13893214411) (lf 13893214411)) (node (lf 7584210991) (lf 8191210149419573297200) (lf 7584210991) (lf 7584210991)) (lf 126452897726494))))) (node (node (node (node (node (lf 155655) (lf 139647037456414) (lf 155655) (lf 155655)) (node (lf 1035923583082487942) (lf 1008908582655574060) (lf 1035923583082487942) (lf 1035923583082487942)) (node (lf 927853687049044106) (lf 2056252) (lf 927853687049044106) (lf 927853687049044106)) (node (lf 8523735087) (lf 8191327243009885143088) (lf 8523735087) (lf 8523735087))) (node (node (lf 9597722763) (lf 102263507337270) (lf 9597722763) (lf 9597722763)) (node (lf 97318524477583) (lf 116560312582196) (lf 97318524477583) (lf 97318524477583)) (node (lf 8855446076609772716176) (lf 122055186694156) (lf 8855446076609772716176) (lf 8855446076609772716176)) (lf 8523800631)) (node (node (lf 14161207443) (lf 123159664697430) (lf 14161207443) (lf 14161207443)) (node (lf 34638441930775) (lf 126458871251046) (lf 34638441930775) (lf 34638441930775)) (node (lf 136903762026697) (lf 87970862596116) (lf 136903762026697) (lf 136903762026697)) (lf 3162407)) (node (node (lf 4093911061) (lf 102258474139678) (lf 4093911061) (lf 4093911061)) (node (lf 12819243169) (lf 1022405086275698708) (lf 12819243169) (lf 12819243169)) (node (lf 9076870067985174806694) (lf 7010555466210603302938) (lf 9076870067985174806694) (lf 9076870067985174806694)) (lf 3457383))) (node (node (node (lf 1597579) (lf 1080958477495304236) (lf 1597579) (lf 1597579)) (node (lf 12416589993) (lf 117659287601196) (lf 12416589993) (lf 12416589993)) (node (lf 52232238784527) (lf 1022439175700070488) (lf 52232238784527) (lf 52232238784527)) (node (lf 16175194289) (lf 118759604551736) (lf 16175194289) (lf 16175194289))) (node (node (lf 774698310208405636) (lf 136348368306230) (lf 774698310208405636) (lf 774698310208405636)) (node (lf 11216124826914660876304) (lf 1144037462735044660) (lf 11216124826914660876304) (lf 11216124826914660876304)) (node (lf 1098997070630109332) (lf 6125012664882062114830) (lf 1098997070630109332) (lf 1098997070630109332)) (lf 16712130745)) (node (node (lf 47832447049751) (lf 17046683653) (lf 47832447049751) (lf 47832447049751)) (node (lf 16711622837) (lf 16107864176) (lf 16711622837) (lf 16711622837)) (node (lf 1576329145188204574) (lf 107762072190996) (lf 1576329145188204574) (lf 1576329145188204574)) (lf 3522869)) (node (node (lf 34636831121423) (lf 1144016568389681182) (lf 34636831121423) (lf 34636831121423)) (node (lf 1613893) (lf 1022435872735952918) (lf 1613893) (lf 1613893)) (node (lf 1117024664420122824) (lf 122056126218266) (lf 1117024664420122824) (lf 1117024664420122824)) (lf 3408249))) (node (node (node (lf 581639) (lf 963865986829303854) (lf 581639) (lf 581639)) (node (lf 6862972516324592599178) (lf 123156979695662) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 131406606491847) (lf 5903633720499123699724) (lf 131406606491847) (lf 131406606491847)) (node (lf 2007219) (lf 122058542137406) (lf 2007219) (lf 2007219))) (node (node (lf 927837190347636870) (lf 1144016568860000314) (lf 927837190347636870) (lf 927837190347636870)) (node (lf 3691421747) (lf 17046683702) (lf 3691421747) (lf 3691421747)) (node (lf 135804653084887) (lf 7010591488410552565774) (lf 135804653084887) (lf 135804653084887)) (lf 1148555360443678942)) (node (node (lf 5972959257) (lf 1144046255673950320) (lf 5972959257) (lf 5972959257)) (node (lf 1126004372998078618) (lf 131956697071716) (lf 1126004372998078618) (lf 1126004372998078618)) (node (lf 123709958062240) (lf 747680005542428694) (lf 123709958062240) (lf 123709958062240)) (lf 3227973)) (node (node (lf 1318945) (lf 16643981342) (lf 1318945) (lf 1318945)) (node (lf 98530627489893313900199942) (lf 1022418281220735008) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 1958115) (lf 101166076067876) (lf 1958115) (lf 1958115)) (lf 3506559))) (node (node (node (lf 1253511) (lf 112162266718260) (lf 1253511) (lf 1253511)) (node (lf 1062946280693907620) (lf 14228504622) (lf 1062946280693907620) (lf 1062946280693907620)) (node (lf 114912858316945) (lf 90169349013516) (lf 114912858316945) (lf 114912858316945)) (lf 958565)) (node (node (lf 10805715085) (lf 13825531982) (lf 10805715085) (lf 10805715085)) (node (lf 93091568025196665124454420) (lf 8855401027962940342330) (lf 93091568025196665124454420) (lf 93091568025196665124454420)) (node (lf 1777753) (lf 122055320911886) (lf 1777753) (lf 1777753)) (lf 3260687)) (node (node (lf 10403070090) (lf 116559909863454) (lf 10403070090) (lf 10403070090)) (node (lf 34638576148511) (lf 124803965485068) (lf 34638576148511) (lf 34638576148511)) (node (lf 16443547845) (lf 104463671476246) (lf 16443547845) (lf 16443547845)) (lf 3211609)) (node (node (lf 125905692565667) (lf 6862999537914772619308) (lf 125905692565667) (lf 125905692565667)) (node (lf 13490512069) (lf 1022431475763118118) (lf 13490512069) (lf 13490512069)) (node (lf 892973) (lf 8191210143922015158310) (lf 892973) (lf 892973)) (lf 13691297822)))) (node (node (node (node (lf 548875) (lf 94567060127788) (lf 548875) (lf 548875)) (node (lf 3288670247) (lf 9371783753541599313964) (lf 3288670247) (lf 3288670247)) (node (lf 114912724033677) (lf 16845881406) (lf 114912724033677) (lf 114912724033677)) (node (lf 16175194319) (lf 891813885987225656) (lf 16175194319) (lf 16175194319))) (node (node (lf 10403045515) (lf 14228168758) (lf 10403045515) (lf 10403045515)) (node (lf 105015105904783) (lf 102266661453876) (lf 105015105904783) (lf 105015105904783)) (node (lf 14295916691) (lf 6124985643284297842702) (lf 14295916691) (lf 14295916691)) (lf 17114800375)) (node (node (lf 1220629) (lf 1080981567373705302) (lf 1220629) (lf 1220629)) (node (lf 93696104730989123407855638) (lf 15034073166) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 9150593986187843240136) (lf 91269397528596) (lf 9150593986187843240136) (lf 9150593986187843240136)) (lf 3522861)) (node (node (lf 499745) (lf 15032827934) (lf 499745) (lf 499745)) (node (lf 12752191648) (lf 1022425976996937748) (lf 12752191648) (lf 12752191648)) (node (lf 16712081639) (lf 101165404979226) (lf 16712081639) (lf 16712081639)) (lf 3375473))) (node (node (node (lf 7158066364012550996100) (lf 95661135872005) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 3154485291) (lf 139649520484396) (lf 3154485291) (lf 3154485291)) (node (lf 100949364644899552838074382) (lf 5903597691702104670220) (lf 100949364644899552838074382) (lf 100949364644899552838074382)) (node (lf 132507057660081) (lf 936853181466918972) (lf 132507057660081) (lf 132507057660081))) (node (node (lf 918828891648401540) (lf 112162669371450) (lf 918828891648401540) (lf 918828891648401540)) (node (lf 132503030849709) (lf 123157785034806) (lf 132503030849709) (lf 132503030849709)) (node (lf 1761367) (lf 84671925010446) (lf 1761367) (lf 1761367)) (lf 1121531563521802424)) (node (node (lf 118207768879251) (lf 131956428808304) (lf 118207768879251) (lf 118207768879251)) (node (lf 16711622809) (lf 1144046260975550576) (lf 16711622809) (lf 16711622809)) (node (lf 140202699579599) (lf 5903651740395191353366) (lf 140202699579599) (lf 140202699579599)) (lf 3522871)) (node (node (lf 34636696870935) (lf 13825064990) (lf 34636696870935) (lf 34636696870935)) (node (lf 117111747289283) (lf 1022405086678351898) (lf 117111747289283) (lf 117111747289283)) (node (lf 1117024664419893416) (lf 855771894291857440) (lf 1117024664419893416) (lf 1117024664419893416)) (lf 3219847))) (node (node (node (lf 1630343) (lf 1026916381478387758) (lf 1630343) (lf 1630343)) (node (lf 33538393350157) (lf 954865387261345838) (lf 33538393350157) (lf 33538393350157)) (node (lf 8191291231262545068174) (lf 8191029985643268849676) (lf 8191291231262545068174) (lf 8191291231262545068174)) (node (lf 2023603) (lf 114362497499206) (lf 2023603) (lf 2023603))) (node (node (lf 3288473615) (lf 1671173) (lf 3288473615) (lf 3288473615)) (node (lf 12148170915) (lf 116561924276282) (lf 12148170915) (lf 12148170915)) (node (lf 135804250415255) (lf 101164599672846) (lf 135804250415255) (lf 135804250415255)) (lf 9408965512754617893054)) (node (node (lf 12416393367) (lf 94561624227870) (lf 12416393367) (lf 12416393367)) (node (lf 33539064504365) (lf 139654083887216) (lf 33539064504365) (lf 33539064504365)) (node (lf 827491) (lf 8191147084731138834454) (lf 827491) (lf 827491)) (lf 3227975)) (node (node (lf 2617548835) (lf 131956428636190) (lf 2617548835) (lf 2617548835)) (node (lf 7896134315035445444742) (lf 15235022880) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 1859787) (lf 104464611000356) (lf 1859787) (lf 1859787)) (lf 113258757996549))) (node (node (node (lf 1253509) (lf 963869282075574277) (lf 1253509) (lf 1253509)) (node (lf 1062946280693858444) (lf 15033810990) (lf 1062946280693858444) (lf 1062946280693858444)) (node (lf 123709085573265) (lf 96766418878476) (lf 123709085573265) (lf 123709085573265)) (lf 16712114389)) (node (node (lf 14027071633) (lf 1117005966346223694) (lf 14027071633) (lf 14027071633)) (node (lf 99517816152213) (lf 136351925076026) (lf 99517816152213) (lf 99517816152213)) (node (lf 123709622509781) (lf 7010438369321756573716) (lf 123709622509781) (lf 123709622509781)) (lf 3277077)) (node (node (lf 102264984453258) (lf 1116988373152940062) (lf 102264984453258) (lf 102264984453258)) (node (lf 69823216705567) (lf 16845471756) (lf 69823216705567) (lf 69823216705567)) (node (lf 1892455) (lf 118757322850326) (lf 1892455) (lf 1892455)) (lf 3342681)) (node (node (lf 125906229502117) (lf 8412526040109193527340) (lf 125906229502117) (lf 125906229502117)) (node (lf 14027399365) (lf 124806381404208) (lf 14027399365) (lf 14027399365)) (node (lf 15906676941) (lf 8191327237512327004198) (lf 15906676941) (lf 15906676941)) (lf 117653515780103)))) (node (node (node (node (lf 1204357) (lf 116559776358444) (lf 1204357) (lf 1204357)) (node (lf 3825606697) (lf 123158993928236) (lf 3825606697) (lf 3825606697)) (node (lf 936861435992506508) (lf 1022435875957178438) (lf 936861435992506508) (lf 936861435992506508)) (node (lf 16040911023) (lf 8191210153817619808312) (lf 16040911023) (lf 16040911023))) (node (node (lf 13624369291) (lf 1105974) (lf 13624369291) (lf 13624369291)) (node (lf 8781505959783715651750) (lf 9371783757939645825076) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 119311307530437) (lf 5682272792713718054926) (lf 119311307530437) (lf 119311307530437)) (lf 17114783959)) (node (node (lf 117110136283283) (lf 15301640197) (lf 117110136283283) (lf 117110136283283)) (node (lf 31339772813353) (lf 136353267253326) (lf 31339772813353) (lf 31339772813353)) (node (lf 9150593986187843141784) (lf 7010591491709087449108) (lf 9150593986187843141784) (lf 9150593986187843141784)) (lf 3457327)) (node (node (lf 499725) (lf 927843783054671902) (lf 499725) (lf 499725)) (node (lf 1597507) (lf 16845537300) (lf 1597507) (lf 1597507)) (node (lf 16711999657) (lf 8191210137324945391642) (lf 16711999657) (lf 16711999657)) (lf 3482023))) (node (node (node (lf 565253) (lf 837765197262700590) (lf 565253) (lf 565253)) (node (lf 11611234467) (lf 810743594062610478) (lf 11611234467) (lf 11611234467)) (node (lf 122609573945543) (lf 78074720927756) (lf 122609573945543) (lf 122609573945543)) (node (lf 958515) (lf 13153894460) (lf 958515) (lf 958515))) (node (node (lf 81605370651179753903570950) (lf 123157785649210) (lf 81605370651179753903570950) (lf 81605370651179753903570950)) (node (lf 132503030849681) (lf 15034056758) (lf 132503030849681) (lf 132503030849681)) (node (lf 52232775720983) (lf 87970459942926) (lf 52232775720983) (lf 52232775720983)) (lf 2089087)) (node (node (lf 117657945956486) (lf 1080989263820882020) (lf 117657945956486) (lf 117657945956486)) (node (lf 11584834534455804051498) (lf 136353804124246) (lf 11584834534455804051498) (lf 11584834534455804051498)) (node (lf 139653010940110) (lf 84672461881366) (lf 139653010940110) (lf 139653010940110)) (lf 3359035)) (node (node (lf 52231030431771) (lf 14362001438) (lf 52231030431771) (lf 52231030431771)) (node (lf 125907840344261) (lf 1130507970409906202) (lf 125907840344261) (lf 125907840344261)) (node (lf 909355) (lf 104464342564896) (lf 909355) (lf 909355)) (lf 3441021))) (node (node (node (lf 204805) (lf 1080959577141149742) (lf 204805) (lf 204805)) (node (lf 97318390292645) (lf 8412553062806469427246) (lf 97318390292645) (lf 97318390292645)) (node (lf 8781650092016033906830) (lf 7010456379322219577356) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 1859795) (lf 122060286967896) (lf 1859795) (lf 1859795))) (node (node (lf 5435957261) (lf 125358016864356) (lf 5435957261) (lf 5435957261)) (node (lf 837768498751226002) (lf 14228602938) (lf 837768498751226002) (lf 837768498751226002)) (node (lf 135804653068439) (lf 8191210130727875624974) (lf 135804653068439) (lf 135804653068439)) (lf 3383707)) (node (node (lf 14563877013) (lf 123156845395998) (lf 14563877013) (lf 14563877013)) (node (lf 4094124077) (lf 9371981942711529554020) (lf 4094124077) (lf 4094124077)) (node (lf 1859779) (lf 8191183113528157863958) (lf 1859779) (lf 1859779)) (lf 3457359)) (node (node (lf 11476983971) (lf 1144046255204073502) (lf 11476983971) (lf 11476983971)) (node (lf 8486466157489704943750) (lf 124805576097828) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 1663147) (lf 96768163708966) (lf 1663147) (lf 1663147)) (lf 94566925828126))) (node (node (node (lf 1384593) (lf 1026919680013271092) (lf 1384593) (lf 1384593)) (node (lf 34637904994319) (lf 139649654702126) (lf 34637904994319) (lf 34637904994319)) (node (lf 132506252353741) (lf 855760899175579660) (lf 132506252353741) (lf 132506252353741)) (lf 16443416757)) (node (node (lf 1543675923) (lf 15034122373) (lf 1543675923) (lf 1543675923)) (node (lf 828761849185206420) (lf 1144037463137697850) (lf 828761849185206420) (lf 828761849185206420)) (node (lf 123709622509769) (lf 693635710502256660) (lf 123709622509769) (lf 123709622509769)) (lf 3277079)) (node (node (lf 270363) (lf 927840484519739422) (lf 270363) (lf 270363)) (node (lf 69823216607263) (lf 1022405085873045518) (lf 69823216607263) (lf 69823216607263)) (node (lf 13208400242012121219110) (lf 8191075029336124031002) (lf 13208400242012121219110) (lf 13208400242012121219110)) (lf 3514795)) (node (node (lf 8412526040113556504708) (lf 112161729200172) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 1712329) (lf 124806918275128) (lf 1712329) (lf 1712329)) (node (lf 7584211047) (lf 855780690384879664) (lf 7584211047) (lf 7584211047)) (lf 1105950)))) (node (node (node (node (lf 1204359) (lf 11543814188) (lf 1204359) (lf 1204359)) (node (lf 1384615) (lf 1144026467081895980) (lf 1384615) (lf 1384615)) (node (lf 1062963875027648652) (lf 1022435876628267088) (lf 1062963875027648652) (lf 1062963875027648652)) (node (lf 1974385) (lf 8191246182614638837816) (lf 1974385) (lf 1974385))) (node (node (lf 9887652990688889487364) (lf 126452763508790) (lf 9887652990688889487364) (lf 9887652990688889487364)) (node (lf 1450033) (lf 117659824472116) (lf 1450033) (lf 1450033)) (node (lf 134704738771093) (lf 7010438366023221690382) (lf 134704738771093) (lf 134704738771093)) (lf 1693419988264583256)) (node (node (lf 7822230218758660702340) (lf 15436144742) (lf 7822230218758660702340) (lf 7822230218758660702340)) (node (lf 11511308765289750265880) (lf 14363033686) (lf 11511308765289750265880) (lf 11511308765289750265880)) (node (lf 52232641437727) (lf 936830091722719252) (lf 52232641437727) (lf 52232641437727)) (lf 3375413)) (node (node (lf 52229017165851) (lf 123157785034782) (lf 52229017165851) (lf 52229017165851)) (node (lf 14161584323) (lf 124804636573718) (lf 14161584323) (lf 14161584323)) (node (lf 16711983305) (lf 108861986488346) (lf 16711983305) (lf 16711983305)) (lf 3473779))) (node (node (node (lf 1613957) (lf 116559910576174) (lf 1613957) (lf 1613957)) (node (lf 12550791339) (lf 9371756733043346669614) (lf 12550791339) (lf 12550791339)) (node (lf 122609573945487) (lf 7010429357724455305228) (lf 122609573945487) (lf 122609573945487)) (node (lf 2023669) (lf 14898937916) (lf 2023669) (lf 2023669))) (node (node (lf 783705509597364358) (lf 1080966174076698682) (lf 783705509597364358) (lf 783705509597364358)) (node (lf 16174686377) (lf 14362001462) (lf 16174686377) (lf 16174686377)) (node (lf 103367511432038389123694614) (lf 7010510423617259749390) (lf 103367511432038389123694614) (lf 103367511432038389123694614)) (lf 1720444884026638398)) (node (node (lf 5972893719) (lf 1080990363332509798) (lf 5972893719) (lf 5972893719)) (node (lf 105015911276715) (lf 15436873830) (lf 105015911276715) (lf 105015911276715)) (node (lf 123710025179297) (lf 87970996813846) (lf 123710025179297) (lf 123710025179297)) (lf 3522875)) (node (node (lf 52231030431759) (lf 1835038) (lf 52231030431759) (lf 52231030431759)) (node (lf 8412670170696942895236) (lf 1022439171539320858) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 1941731) (lf 91270471270436) (lf 1941731) (lf 1941731)) (lf 3383707))) (node (node (node (lf 598033) (lf 1144009971790233646) (lf 598033) (lf 598033)) (node (lf 130304007577765) (lf 116561924177966) (lf 130304007577765) (lf 130304007577765)) (node (lf 12396716465226540187664) (lf 7010483400919983849484) (lf 12396716465226540187664) (lf 12396716465226540187664)) (lf 2007157)) (node (node (lf 9731956877) (lf 136353133142136) (lf 9731956877) (lf 9731956877)) (node (lf 31339638464533) (lf 1144030866067931194) (lf 31339638464533) (lf 31339638464533)) (node (lf 9076798002144061571222) (lf 108861181181966) (lf 9076798002144061571222) (lf 9076798002144061571222)) (lf 3326217)) (node (node (lf 7969822190145161576596) (lf 1144008871808172062) (lf 7969822190145161576596) (lf 7969822190145161576596)) (node (lf 499765) (lf 1022399588180606988) (lf 499765) (lf 499765)) (node (lf 13134604257418382426148) (lf 10066821142) (lf 13134604257418382426148) (lf 13134604257418382426148)) (lf 3260753)) (node (node (lf 55528357437477) (lf 918829993038299180) (lf 55528357437477) (lf 55528357437477)) (node (lf 5973286983) (lf 15235055652) (lf 5973286983) (lf 5973286983)) (node (lf 925805) (lf 101166210285606) (lf 925805) (lf 925805)) (lf 8925921310))) (node (node (node (lf 1646761) (lf 1080962875541815348) (lf 1646761) (lf 1646761)) (node (lf 91277957943849737030778894) (lf 9372026949020989390894) (lf 91277957943849737030778894) (lf 91277957943849737030778894)) (node (lf 132506252353681) (lf 104463000387596) (lf 132506252353681) (lf 132506252353681)) (lf 8121147479)) (node (node (lf 12013707411) (lf 131955623501936) (lf 12013707411) (lf 12013707411)) (node (lf 1098977826827436180) (lf 1835212) (lf 1098977826827436180) (lf 1098977826827436180)) (node (lf 136903762043033) (lf 6125039689778361270292) (lf 136903762043033) (lf 136903762043033)) (lf 3522847)) (node (node (lf 4093861901) (lf 1026919677798285342) (lf 4093861901) (lf 4093861901)) (node (lf 140200551866543) (lf 1130525561790906382) (lf 140200551866543) (lf 140200551866543)) (node (lf 16040911015) (lf 7010510430214329516058) (lf 16040911015) (lf 16040911015)) (lf 3457381)) (node (node (lf 88858040197222780681601030) (lf 1144008871808253996) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 13758980291) (lf 124808529051708) (lf 13758980291) (lf 13758980291)) (node (lf 8523735143) (lf 104465416306736) (lf 8523735143) (lf 8523735143)) (lf 131948911771653))))) (node (node (node (node (node (lf 548871) (lf 783720902088310828) (lf 548871) (lf 548871)) (node (lf 1035923583015338118) (lf 8412553061706957799468) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 114912724082829) (lf 1022431477373730878) (lf 114912724082829) (lf 114912724082829)) (node (lf 7449731119) (lf 118759067680816) (lf 7449731119) (lf 7449731119))) (node (node (lf 10403029131) (lf 102263641554998) (lf 10403029131) (lf 10403029131)) (node (lf 131403519221927) (lf 1144013269854765108) (lf 131403519221927) (lf 131403519221927)) (node (lf 1728595) (lf 5534689832924518449166) (lf 1728595) (lf 1728595)) (lf 7986798679)) (node (node (lf 12013756563) (lf 123159664713814) (lf 12013756563) (lf 12013756563)) (node (lf 31339772698647) (lf 14228766798) (lf 31339772698647) (lf 31339772698647)) (node (lf 136903762026649) (lf 7674584206371291693076) (lf 136903762026649) (lf 136903762026649)) (lf 3227943)) (node (node (lf 270357) (lf 14227521566) (lf 270357) (lf 270357)) (node (lf 12416589985) (lf 1022407285298987028) (lf 12416589985) (lf 12416589985)) (node (lf 16175128805) (lf 96767358402586) (lf 16175128805) (lf 16175128805)) (lf 3539303))) (node (node (node (lf 1335443) (lf 1116987274514333740) (lf 1335443) (lf 1335443)) (node (lf 1450153) (lf 8855401020266358947884) (lf 1450153) (lf 1450153)) (node (lf 43435743043599) (lf 15235481688) (lf 43435743043599) (lf 43435743043599)) (node (lf 132507191877809) (lf 122058139484216) (lf 132507191877809) (lf 132507191877809))) (node (node (lf 918813498284261508) (lf 139646432886789) (lf 918813498284261508) (lf 918813498284261508)) (node (lf 97318524526761) (lf 9371981916323250487348) (lf 97318524526761) (lf 97318524526761)) (node (lf 9002984002601856041108) (lf 693632411967373326) (lf 9002984002601856041108) (lf 9002984002601856041108)) (lf 16712114393)) (node (node (lf 84022336846697872777953286) (lf 17046741118) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 136901614280873) (lf 16644735096) (lf 136901614280873) (lf 136901614280873)) (node (lf 123710025162959) (lf 8191246162823429537812) (lf 123710025162959) (lf 123710025162959)) (lf 3408183)) (node (node (lf 52229017165839) (lf 1671198) (lf 52229017165839) (lf 52229017165839)) (node (lf 1459205866317692932) (lf 1022439171270885398) (lf 1459205866317692932) (lf 1459205866317692932)) (node (lf 1117024664420122792) (lf 91270202834976) (lf 1117024664420122792) (lf 1117024664420122792)) (lf 3424633))) (node (node (node (lf 1171591) (lf 11677319173) (lf 1171591) (lf 1171591)) (node (lf 1417261) (lf 1144009971319881774) (lf 1417261) (lf 1417261)) (node (lf 122609439662223) (lf 6124994649384040972300) (lf 122609439662223) (lf 122609439662223)) (node (lf 2056439) (lf 7674737355146901635140) (lf 2056439) (lf 2056439))) (node (node (lf 1187857) (lf 113263388975182) (lf 1187857) (lf 1187857)) (node (lf 3959857203) (lf 139653010145334) (lf 3959857203) (lf 3959857203)) (node (lf 122610110881943) (lf 7305739393590442262542) (lf 122610110881943) (lf 122610110881943)) (lf 1148555360443678910)) (node (node (lf 5973155865) (lf 1144050653720461432) (lf 5973155865) (lf 5973155865)) (node (lf 1126004372998013082) (lf 136354743648356) (lf 1126004372998013082) (lf 1126004372998013082)) (node (lf 123709957996704) (lf 7674593214670058078230) (lf 123709957996704) (lf 123709957996704)) (lf 3260741)) (node (node (lf 15100813465) (lf 17046683678) (lf 15100813465) (lf 15100813465)) (node (lf 127007486173379) (lf 124805307662368) (lf 127007486173379) (lf 127007486173379)) (node (lf 2056431) (lf 936838887815741476) (lf 2056431) (lf 2056431)) (lf 3539327))) (node (node (node (lf 1384583) (lf 927840488210939956) (lf 1384583) (lf 1384583)) (node (lf 8707655931444491223180) (lf 123159530815534) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 123709085573321) (lf 747674507984289804) (lf 123709085573321) (lf 123709085573321)) (lf 958517)) (node (node (lf 11879456909) (lf 123159127842894) (lf 11879456909) (lf 11879456909)) (node (lf 93091568025198314593222676) (lf 15033909306) (lf 93091568025198314593222676) (lf 93091568025198314593222676)) (node (lf 1549287205854838808) (lf 5903633724897170210836) (lf 1549287205854838808) (lf 1549287205854838808)) (lf 3293455)) (node (node (lf 12483518610) (lf 11677319198) (lf 12483518610) (lf 12483518610)) (node (lf 69823216705591) (lf 1022431474018287628) (lf 69823216705591) (lf 69823216705591)) (node (lf 16443547813) (lf 108861718052886) (lf 16443547813) (lf 16443547813)) (lf 3227993)) (node (node (lf 125906229436579) (lf 7896017206044386557996) (lf 125906229436579) (lf 125906229436579)) (node (lf 14027399367) (lf 1022435873809694758) (lf 14027399367) (lf 14027399367)) (node (lf 16175177957) (lf 104464745218086) (lf 16175177957) (lf 16175177957)) (lf 113258757996574)))) (node (node (node (node (lf 286739) (lf 837764097616855084) (lf 286739) (lf 286739)) (node (lf 3825541159) (lf 927853684967718956) (lf 3825541159) (lf 3825541159)) (node (lf 130306155323533) (lf 15235317828) (lf 130306155323533) (lf 130306155323533)) (node (lf 16175194287) (lf 936849882932019256) (lf 16175194287) (lf 16175194287))) (node (node (lf 11476787339) (lf 117653515976709) (lf 11476787339) (lf 11476787339)) (node (lf 131403384938639) (lf 1008908583192444980) (lf 131403384938639) (lf 131403384938639)) (node (lf 14430134467) (lf 7010429358823966933006) (lf 14430134467) (lf 14430134467)) (lf 16712130791)) (node (node (lf 10182836929063844724740) (lf 1144031962022789206) (lf 10182836929063844724740) (lf 10182836929063844724740)) (node (lf 93696104730989123407757334) (lf 125358150811726) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 8265118743802991411352) (lf 7010555462912068419604) (lf 8265118743802991411352) (lf 8265118743802991411352)) (lf 3359023)) (node (node (lf 4093812749) (lf 136347495350302) (lf 4093812749) (lf 4093812749)) (node (lf 12752126112) (lf 1022431474555158548) (lf 12752126112) (lf 12752126112)) (node (lf 16175128777) (lf 855768595756974106) (lf 16175128777) (lf 16175128777)) (lf 3408241))) (node (node (node (lf 106501) (lf 95666437537838) (lf 106501) (lf 106501)) (node (lf 3959791659) (lf 1144037462198173740) (lf 3959791659) (lf 3959791659)) (node (lf 114912858300615) (lf 6124958620587021942796) (lf 114912858300615) (lf 114912858300615)) (node (lf 16174948529) (lf 972881979022753852) (lf 16174948529) (lf 16174948529))) (node (node (lf 1171471) (lf 927843786745823290) (lf 1171471) (lf 1171471)) (node (lf 11879702697) (lf 1026922976333217846) (lf 11879702697) (lf 11879702697)) (node (lf 48934106587207) (lf 720654009731645454) (lf 48934106587207) (lf 48934106587207)) (lf 2089211)) (node (node (lf 83573018345606) (lf 139653010202750) (lf 83573018345606) (lf 83573018345606)) (node (lf 1116994424494424216) (lf 15034138710) (lf 1116994424494424216) (lf 1116994424494424216)) (node (lf 1144037465621446862) (lf 693636810013884438) (lf 1144037465621446862) (lf 1144037465621446862)) (lf 3211577)) (node (node (lf 52228882915351) (lf 1080977167783411742) (lf 52228882915351) (lf 52228882915351)) (node (lf 125907840311491) (lf 1130491477735243802) (lf 125907840311491) (lf 125907840311491)) (node (lf 1117024664285675688) (lf 999887084515196960) (lf 1117024664285675688) (lf 1117024664285675688)) (lf 3375485))) (node (node (node (lf 204807) (lf 1035923580733145134) (lf 204807) (lf 204807)) (node (lf 33538124849165) (lf 7896044228741662457902) (lf 33538124849165) (lf 33538124849165)) (node (lf 8781587041621250719886) (lf 82472767504396) (lf 8781587041621250719886) (lf 8781587041621250719886)) (node (lf 2056419) (lf 118760544075846) (lf 2056419) (lf 2056419))) (node (node (lf 5435957263) (lf 1671301) (lf 5435957263) (lf 5435957263)) (node (lf 12148170899) (lf 123158994042938) (lf 12148170899) (lf 12148170899)) (node (lf 118211661586583) (lf 855761998687207438) (lf 118211661586583) (lf 118211661586583)) (lf 3416479)) (node (node (lf 14563877015) (lf 837764092583575582) (lf 14563877015) (lf 14563877015)) (node (lf 4094124085) (lf 1144039664711090276) (lf 4094124085) (lf 4094124085)) (node (lf 843875) (lf 96767089967126) (lf 843875) (lf 843875)) (lf 3260743)) (node (node (lf 11208532131) (lf 139653010145310) (lf 11208532131) (lf 11208532131)) (node (lf 8486430125394151096454) (lf 16845635616) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 1859755) (lf 114360215797796) (lf 1859755) (lf 1859755)) (lf 14228185093))) (node (node (node (lf 1384581) (lf 12080021509) (lf 1384581) (lf 1384581)) (node (lf 1433647) (lf 125356003328046) (lf 1433647) (lf 1433647)) (node (lf 132505178595473) (lf 828739301277106188) (lf 132505178595473) (lf 132505178595473)) (lf 16712114357)) (node (node (lf 14027202705) (lf 1144027564110495822) (lf 14027202705) (lf 14027202705)) (node (lf 101716973625493) (lf 139650460008506) (lf 101716973625493) (lf 101716973625493)) (node (lf 119311441764553) (lf 8191029990041315360788) (lf 119311441764553) (lf 119311441764553)) (lf 3162391)) (node (node (lf 2214813717) (lf 1144009971319816222) (lf 2214813717) (lf 2214813717)) (node (lf 34638307647519) (lf 1022399588314824718) (lf 34638307647519) (lf 34638307647519)) (node (lf 61029808136231) (lf 122055857782806) (lf 61029808136231) (lf 61029808136231)) (lf 3244383)) (node (node (lf 6641602578041397330052) (lf 8855247897879028072492) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 14564270277) (lf 15235153968) (lf 14564270277) (lf 14564270277)) (node (lf 15906676909) (lf 118758396592166) (lf 15906676909) (lf 15906676909)) (lf 117656804573214)))) (node (node (node (node (lf 1335429) (lf 963864884028997637) (lf 1335429) (lf 1335429)) (node (lf 11342766245) (lf 1035940076024807468) (lf 11342766245) (lf 11342766245)) (node (lf 8707800064226900869260) (lf 1022439174492110918) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 17114718415) (lf 104465953177656) (lf 17114718415) (lf 17114718415))) (node (node (lf 7453250302387237781643) (lf 15033475126) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 8781442908838841073806) (lf 13691682868) (lf 8781442908838841073806) (lf 8781442908838841073806)) (node (lf 119311307530389) (lf 5903633721598635327502) (lf 119311307530389) (lf 119311307530389)) (lf 16577781975)) (node (node (lf 117110136316053) (lf 15301910628) (lf 117110136316053) (lf 117110136316053)) (node (lf 66524279136309) (lf 139651802185806) (lf 66524279136309) (lf 66524279136309)) (node (lf 9150593986187708924056) (lf 7674674278363839266836) (lf 9150593986187708924056) (lf 9150593986187708924056)) (lf 3522863)) (node (node (lf 18144022454295) (lf 116560715268126) (lf 18144022454295) (lf 18144022454295)) (node (lf 4765294659) (lf 1022401787874983958) (lf 4765294659) (lf 4765294659)) (node (lf 16712081637) (lf 104463939911706) (lf 16712081637) (lf 16712081637)) (lf 3359091))) (node (node (node (lf 1155205) (lf 112161863352325) (lf 1155205) (lf 1155205)) (node (lf 12550774955) (lf 6862999539014284247086) (lf 12550774955) (lf 12550774955)) (node (lf 131405666967751) (lf 5682263784414951669772) (lf 131405666967751) (lf 131405666967751)) (node (lf 974899) (lf 13288128572) (lf 974899) (lf 974899))) (node (node (lf 81605370723245044590043142) (lf 1026922978548154426) (lf 81605370723245044590043142) (lf 81605370723245044590043142)) (node (lf 11879686313) (lf 13825065014) (lf 11879686313) (lf 11879686313)) (node (lf 48934106488855) (lf 6125057700878335901710) (lf 48934106488855) (lf 48934106488855)) (lf 1720444884563640414)) (node (node (lf 117657878806662) (lf 1117018060839911524) (lf 117657878806662) (lf 117657878806662)) (node (lf 11584834534455804051482) (lf 139652339056726) (lf 11584834534455804051482) (lf 11584834534455804051482)) (node (lf 1144037465621446862) (lf 720658407778156566) (lf 1144037465621446862) (lf 1144037465621446862)) (lf 3391803)) (node (node (lf 34636696838159) (lf 123159664312350) (lf 34636696838159) (lf 34636696838159)) (node (lf 125908377247941) (lf 1022425977399590938) (lf 125908377247941) (lf 125908377247941)) (node (lf 614443) (lf 122056528871456) (lf 614443) (lf 614443)) (lf 3473789))) (node (node (node (lf 598021) (lf 1116988373152940037) (lf 598021) (lf 598021)) (node (lf 97318390292621) (lf 8855274920576303972398) (lf 97318390292621) (lf 97318390292621)) (node (lf 1712209) (lf 8191048000041778364428) (lf 1712209) (lf 1712209)) (lf 1859763)) (node (node (lf 3288604689) (lf 126457528492134) (lf 3288604689) (lf 3288604689)) (node (lf 1482805) (lf 123159530913850) (lf 1482805) (lf 1482805)) (node (lf 135804116066455) (lf 104463134605326) (lf 135804116066455) (lf 135804116066455)) (lf 3211529)) (node (node (lf 12416458905) (lf 1035922479140667422) (lf 12416458905) (lf 12416458905)) (node (lf 499771) (lf 9372026979807314968678) (lf 499771) (lf 499771)) (node (lf 1859747) (lf 101165136543766) (lf 1859747) (lf 1859747)) (lf 3178833)) (node (node (lf 12013854883) (lf 1144050653250650142) (lf 12013854883) (lf 12013854883)) (node (lf 1646665) (lf 1022421580024102948) (lf 1646665) (lf 1646665)) (node (lf 9224444023323630321834) (lf 828753594928267302) (lf 9224444023323630321834) (lf 9224444023323630321834)) (lf 95666437472286))) (node (node (node (lf 1646737) (lf 1026919680147488820) (lf 1646737) (lf 1646737)) (node (lf 34637770711055) (lf 1144037462332391470) (lf 34637770711055) (lf 34637770711055)) (node (lf 123709085556881) (lf 999876089398919180) (lf 123709085556881) (lf 123709085556881)) (lf 2023543)) (node (node (lf 1812127763) (lf 125358553735268) (lf 1812127763) (lf 1812127763)) (node (lf 1098979476296319140) (lf 13826097230) (lf 1098979476296319140) (lf 1098979476296319140)) (node (lf 136904298930391) (lf 7010456383720266088468) (lf 136904298930391) (lf 136904298930391)) (lf 3293463)) (node (node (lf 1812111373) (lf 963869282075574302) (lf 1812111373) (lf 1812111373)) (node (lf 12819325103) (lf 124804099702798) (lf 12819325103) (lf 12819325103)) (node (lf 108203214782563297027211302) (lf 87971265249306) (lf 108203214782563297027211302) (lf 108203214782563297027211302)) (lf 3375461)) (node (node (lf 8412526040113757855876) (lf 116559775711276) (lf 8412526040113757855876) (lf 8412526040113757855876)) (node (lf 1777865) (lf 1022431476971077688) (lf 1777865) (lf 1777865)) (node (lf 8523751535) (lf 999895880608219184) (lf 8523751535) (lf 8523751535)) (lf 125353251864606)))) (node (node (node (node (lf 1597575) (lf 1026915281966759980) (lf 1597575) (lf 1597575)) (node (lf 11879653541) (lf 8855364991469339918380) (lf 11879653541) (lf 11879653541)) (node (lf 1695823) (lf 1022439175163199568) (lf 1695823) (lf 1695823)) (node (lf 1657386792662171728) (lf 8191291218610912624696) (lf 1657386792662171728) (lf 1657386792662171728))) (node (node (lf 112709673787531) (lf 131948911968261) (lf 112709673787531) (lf 112709673787531)) (node (lf 62125695688749) (lf 131953475846196) (lf 62125695688749) (lf 62125695688749)) (node (lf 134704470204565) (lf 8191029986742780477454) (lf 134704470204565) (lf 134704470204565)) (lf 1693419988264583224)) (node (node (lf 954862087049461892) (lf 16107233392) (lf 954862087049461892) (lf 954862087049461892)) (node (lf 11511308765289616048152) (lf 1835220) (lf 11511308765289616048152) (lf 11511308765289616048152)) (node (lf 69825364418591) (lf 9932603412) (lf 69825364418591) (lf 69825364418591)) (lf 3391797)) (node (node (lf 18144022421519) (lf 1026922976333217822) (lf 18144022421519) (lf 18144022421519)) (node (lf 13624729795) (lf 1130507970141470742) (lf 13624729795) (lf 13624729795)) (node (lf 16711983273) (lf 8191291202118238208026) (lf 16711983273) (lf 16711983273)) (lf 3539315))) (node (node (node (lf 122887) (lf 116559910592558) (lf 122887) (lf 122887)) (node (lf 11745452171) (lf 837765192095285294) (lf 11745452171) (lf 11745452171)) (node (lf 131405666967695) (lf 8191020978444014092300) (lf 131405666967695) (lf 131405666967695)) (node (lf 2056437) (lf 108864402407486) (lf 2056437) (lf 2056437))) (node (node (lf 927820697673220230) (lf 1116994970222804997) (lf 927820697673220230) (lf 927820697673220230)) (node (lf 16174686353) (lf 1835062) (lf 16174686353) (lf 16174686353)) (node (lf 122610110882003) (lf 91268994875406) (lf 122610110882003) (lf 122610110882003)) (lf 14093884494345342271550)) (node (node (lf 3825410069) (lf 1144040758115811430) (lf 3825410069) (lf 3825410069)) (node (lf 105015911276699) (lf 16107962480) (lf 105015911276699) (lf 105015911276699)) (node (lf 123710025113761) (lf 6125057705276382412822) (lf 123710025113761) (lf 123710025113761)) (lf 3350935)) (node (node (lf 86441664369572614550798358) (lf 15301640222) (lf 86441664369572614550798358) (lf 86441664369572614550798358)) (node (lf 8412670172895966150788) (lf 1130525562596212762) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 2056429) (lf 96768029491236) (lf 2056429) (lf 2056429)) (lf 3408255))) (node (node (node (lf 79791760605869320014184452) (lf 1144009971924451374) (lf 79791760605869320014184452) (lf 79791760605869320014184452)) (node (lf 130304007577741) (lf 13691633710) (lf 130304007577741) (lf 130304007577741)) (node (lf 1513271052884049936) (lf 8191075021639542636556) (lf 1513271052884049936) (lf 1513271052884049936)) (lf 991349)) (node (node (lf 10805715087) (lf 139651668025470) (lf 10805715087) (lf 10805715087)) (node (lf 33538661720085) (lf 117660227125306) (lf 33538661720085) (lf 33538661720085)) (node (lf 9076770979996205891734) (lf 114358739402766) (lf 9076770979996205891734) (lf 9076770979996205891734)) (lf 3195149)) (node (node (lf 1269787) (lf 810743593928343582) (lf 1269787) (lf 1269787)) (node (lf 499757) (lf 1022401787203895308) (lf 499757) (lf 499757)) (node (lf 107598678076771388835266596) (lf 7674701301061115166742) (lf 107598678076771388835266596) (lf 107598678076771388835266596)) (lf 3342673)) (node (node (lf 55528894341157) (lf 95669054717996) (lf 55528894341157) (lf 55528894341157)) (node (lf 5436416069) (lf 124805710315558) (lf 5436416069) (lf 5436416069)) (node (lf 7584194605) (lf 855775192826740774) (lf 7584194605) (lf 7584194605)) (lf 9060139038))) (node (node (node (lf 7379454317793767374980) (lf 1116991671687872517) (lf 7379454317793767374980) (lf 7379454317793767374980)) (node (lf 97318524510375) (lf 9372062977818008420398) (lf 97318524510375) (lf 97318524510375)) (node (lf 8265082710607389065360) (lf 108861046964236) (lf 8265082710607389065360) (lf 8265082710607389065360)) (lf 8121147447)) (node (node (lf 14161191059) (lf 139652204896382) (lf 14161191059) (lf 14161191059)) (node (lf 1098979476296204436) (lf 16107798640) (lf 1098979476296204436) (lf 1098979476296204436)) (node (lf 123709622493385) (lf 720657308266528788) (lf 123709622493385) (lf 123709622493385)) (lf 3178789)) (node (node (lf 221197) (lf 1035926877187244062) (lf 221197) (lf 221197)) (node (lf 139650796044462) (lf 15234875406) (lf 139650796044462) (lf 139650796044462)) (node (lf 16577781959) (lf 8191102050933888303130) (lf 16577781959) (lf 16577781959)) (lf 3359079)) (node (node (lf 783718705347707014) (lf 7600896322462261133356) (lf 783718705347707014) (lf 783718705347707014)) (node (lf 13758980235) (lf 124809065988156) (lf 13758980235) (lf 13758980235)) (node (lf 7449927759) (lf 107763951239216) (lf 7449927759) (lf 7449927759)) (lf 131950321729566))))))
set_option maxRecDepth 524288 in
private def p28033 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x11762fe8572863b3d6431f86470b42168c2e38a910c6221dc44a89190b1a1564329864f0ba6187434d8c23179e036422e86ab057e01fc27e814f02aa2e54018876718360f6c17c82bb056607dc18e8e8303b11c0602f870103c12eae3bd87a90f691d9e5ca803101b20f44015839918220f7c159831d975601045fd814304022fac183820f06391176611863f0c8e24645e780d90d3630a41f1814508ba1d6c3d0876709d53d6620f8a91112a171c31885a10d5e191c31f82bf1e6e39f435684fd0a163d6248cc9ed12321ab27b0c7630ddf1eac3774f5b8a1601fa48cc157123122562e385d1008e013422788950d563d6c7b18f608f331ecc3cc863a9ec7308c60d842317013d863288049009a191c26f88e1185212dc60d4f5b80922eaa44ac049112a2eac7ad830717f53d6e0258bea9523168454886470c7e3d6c356862f1cfa30a45f886510c8e174c2e38049008e012c0268bab17022fac14b8c1b09be09cc25b88448dd71eb43754a9181d203b45484f5f86a228127aec9f106a228327adcf5b08fa11e457e46e78e361dcc3734f5b8d5618bc2d18f5b00fe05640aa8bcf030e2e527adc5c7008e174c025829700922fec5f88bab17022fac183827310613d662978c2b0d5e3d5e5a18f55961a146c5974f53829e04ba7a8c3d108a93d3e23e807e9e9b1ea43944f4b8f521e6c31d471f8f661c7a7a4c7a10ecd1b863d586e09e8f3b2c39d4a91979e062c5b646df8f5a1b7a4f6c159123303ac03f48b986aa0d4440448778b2e16844f688b90d62301415f8876917327b42e985c70d6218c4602887701d209a4192835712322a4243bc32510ee39f445b835110e921de45c835110ed281e076807e93db27b42d185a1180a0d5c2e386b1117222dc7a3807f0c6203b41c949ed8ca6191c358863f0b2e301419686ad17f605640aa82f9172a0b6c548839306aa0aec4f6491986b6281a48bc919122e01fa7a3c8b9116e3cda380c7010dad3d1676587229e87398439346d980be1b643b44f4187c60514275845f1e7f1d9c3d0875a927724e449d807e9e7b038c03f4f3b82b601fa0b4c2b30721059e0b4802102cd3ce627b84dc9e6f0afc15e807e895708440f044a38946190c2554f3587420e642504f3385a60b4476f4f318d5e1a4c30886c69e371a2c78d4f059e0a1b1a797c7410e793cb615482949e570aa414c4f298e563b2e3ca87848b7316e4765873a9d930d9c7644f2785920d9419a4f258f761cd435c863706693c8e73987ae9e43188414e82949e3f0f0c60c4ecd8a9e3b3278ec6810bfa1ada78dc12506213c661e185729e2f02340b24f1582ea061c67b4f13876e106a788c463089d3c3e1fd84129e1b0fc403f4f0b8db2017a784c2230b591dae3b587338ee61cca77bc4ed1ded3c1e2c185aa9e0b19341a14f038bee1ada780c60f0c613bfe30586c48f631a5436246cf8d9e1ec236ac6d50f5e1aca77ec6b1047a0ddc1a34efb847a175a77cc3b708253bde24484dc9deb191432c84a49de701dc03d81ca9de3182c3654eef8d0a1aea288c101026d1436286807b0a213bb6245848d00591386358869506f21b2226dc4e10c96136a775c6050d0a0dc435c4ee9880610040164ee78da23b9634085fd0d7115de2a785769dc7154c30983cb0d2e1612770c5530aae080276fc3ff07fa00b276ec02902c93b6e76887c09db315542ab802c9daf1a0c28d86b69d9f1ec43d9878e8e1f395c3c645df8bbe3b3c310870f0f7a1e323c4c5f11d411cde2fb86b88e2f17b42eb47118aa217bc75046d19d8e1eea213c54f0e6e1cec36786d10e221e043c4827d0aee109c2dc46d38da61c5a76ac5751da71c4c768c7a90f053b3e116829f04f13b361e185769d871afc76182789d971e543c44ec985920cd219dc23105920cea763c7bd0f5d3b163ca87149d871c543ca87c282630314061802100e604c2760c1ff0c2a080a75fc04b03fe1854744431d863a017c39886d98f161b622bec399079d0a1e025857d050e080217fc03b042e073c0f942f585ea191417f42838096086414181fe9d7b03fc07e865a9d770b2c1a14eb9807219b433781209d6f0f9c21b84809d6b193432c84d89d6714fc31844bf897e131432d4eb18072054c03f4eaf8b060fac74a4ead839e07c2755c04d073e0fec1e64ea98bda17a42d44ea788820e7c1e64ea39d463a941e983d1086a0e642094ea587ca0f9c2094ea38882169a750c6b1046e175a74fc6131d3b0fec2eb4e9b806e098420780a89d2b012c74a4e9981f6046274bc0fb02a6046274ac20300560f42749c3e7086a120a748c04d07d601fa747c5530d5e1a4c32d4e8d81f60bbc08c4e8b814a029c2f88264814b00dc05247018f5a1c02742c04b1d093a2610b804b039e080a743c2831d053a16101801700fd3a0e025821904093a06357868d1cfd1be6238807e83870cec0e187370f661be273fc61906f61b1a73ec32b065a01fa73dc68506e61afa73cc3f500fd39de07c811e9ceb01cc2874e738f7a1cd2738c6b1046e0d1a737c2cb05f939b637987a10dc539ae19282f8837f04940df4e6983da399e2a883b70ad5399633385e506b61aca35ec6bb0d7a18cc2d886b29cc71efc730c7b30e6d397e16383349cbb0fc42d64e5b84ca0e0417b4e598dc21eac3ab4e578f7a1eea2d3c39f07a916962d2807d0b4d) (ReplayFast.packedGroup 6 0xd843cd87bb8cca15342f28863117623143f088b5110a077c2fe846b0aba22bc3bb85210f7a1eec73d47f79cae1dda213c5e50cca109c3cdc22f0f06220c43c87978bfa3b1a3c1c22f03be0b1c3c18f74884f00ec21388628f0b01c4037806b00da01842c687291d023b544048821101e20a4333880b0e6b0d9c77385971f0a207a394c2b30c1e08f41bb8e850529018601c803b1846018238ac36b06c622a2386c80b100e0d8c40742518a9e18043448812845720844058807101e153c300868903f608c46084061863a09442cb87f900c23de4115882b10ea218c44185e1090f199411885b884570c740308f7904a21fe42cb866704561794243884d116e24e411685b986d61fda243c31d04a21fe4030822b1ef2077c24385b9106621741b387968b731c342dc4487863a09443fc8061045620bc18e8f79090e16e601d842783be3732115cf7904a2165c115884d116e24e41b586050b1a397c499873b0a9e1a043ca87850aea07ec44d422b8cce3de4128803700761784213858d0b72201c419885d109e0aec13383670bfa08ac76345b984a216e4386c36306e223122dcc251006e00ec3944427905e3de41288427090f22141b588a8884f17843338f7904a200dc01d85b90e2a181415d826704563b1c128888480c30c7412887f90b2e0d84386858d00c220ac43a886310f2153411882c910320cd2030c31d04a21fe4386858d06c2165c484831d04a21fe43868427058a199c2c68361007200f42a680611066213c11783350d121ce43d4879b090d018618e82510ff21c3421381df002e1794333806100de07fc1b0892b1cbe1cd43de8f749257077c2c6803b185222ea213c58d06c209442cb84271213213445b89331cbe234e2a7881983f61a243008f890e75109e01b803b007a109c40382bb04ce17547b4442786c2094401b803b084e1ca62dc87150576099c11585cb0c62206423a8728903318142f086671d8e22d2409c1fb0ae9109e2c682510d1a3bfc2138f6f0e531e7c46444278bc20b141b088b50462397c39c87a90e52234c41087d503f61a2430084271e36204c296881891a700dc01d803d0576099c2ea841b11a51fe601b803b183622e4431835b101d1fde3028ec68f3f00e401e8f708e2b199c2cb8807101e207c72f85e10da91c363fb88968b73165c49c858d0b7224fa128cf6d00c201bc00b81ff0b1a00ec01b8f7b0b2e1c547bc82510e1a1e7c1ad882b110621e41b881fb1b76093c634479f807200ec4038829101220841b881fb1b760b7c685470d80c201bc00b81ff006e00ec38687f90d0a1e7c415887510f2181411683710a9a07ec6dd8c69049615d476982788f3f0184037801703fe1e7c426893306e207ec6ef479f83be0b14333868500c201bc00b81ff00761e5c1b8879f05c20c0c6de479f8a9a00e401e87250e821e7c243c63b090e20f433684a88ff300ec42e8883127224fc0ef81fb1b760dbc401470d807200dc403882910420dc40fd8c690322342a128c03b006e3dec44d8861105e202c2f081df045a0d6c3868251105e0184037801703fe00ec3cb82711b791c3638687410f7239923fbcf6f11151e5e01d8dcc8e2b0184037801700da07fc2c6803b006e3dec2cb806b002a004c1b08379017a04bc7c088930d0a1c543cb835b10561f6c43c8605045a07ec3fb8d3f196e318c0dc824d1d851fde11686050492093c7618c47037230ba3cbc01300d6018405e80390076201c40487d5104207ec6de82d905be34246468ce90706067c67e47158b2e00ec01b8f7b0b1a0de47c083610f2e213443a881f0fee24cc11682c503f6399430286850f6e1ed43d787950f521ef438a87290f7609f47c183108f2f165c037801700c201b401d80371ef607fc2c683791f021a1400a812f0bc219947c6879710563e2c43c47978d0a0d8401d82c503be1fe46dc8f7d109e18143cb86911a8224223cbc6650bc215347ba87bd0f2e1eec31d86bf090e146428f89091e7224aa7bec2c50d0a0d8401d85fd03f63df434888431a8304946a04f7d8cca17842a68f750f7a1e5c3dd863b0d7e121c28c851f10863ce442547f980761f5c7be87f89f1b19942f086850b1a201c4108f8b8c0a07ec359854d0f6e3e263ca87850ae93e1e3328f858bc21aca7c1c1b90d7d3e06030806f002e07fc01d885d110624e44548829127e3dfe1ad81df1efb07ec6dc4f7b857608dc1334f798d1a2e527bbc1250f521ca41864f758a9a1ddc2ae4dc19b8235041838db89ee7372c68f82dd1c213dc628084a29edf00dc01e847508393db601c803b0cde39ba7b5c60d08d6114a72fc2311cbd3da620d88389ecf0a7413c4f258c1a11ac3184ec78d663b1c79247558f2a1d5262dcc5318b605dc6b84c5382de060c62945b98bc2153401b803d0b720fe420d88de8dab1b5439a44c18982196a2dcc8c510ba08c416383350c0216e2548c03900762a427b2c54103950b5616a865a9ec708c41b183349eb31f1c772477d807200ec611472385c21df43ca87229dab00dc01d82ad0466099a614c1fb1b79308e19282f498370aec1364c118aea3d1c19a4bfb8b9618c25f5cec50e7509ee300868903f63b5413d4b958c161b1a3c1c7bd0e6a0cd23a9c7830f521d4a18ec31d006e00f42e8841b119d2a4619282fa912b13c426c48778f2a1df23b3c501094d)) (q (ReplayFast.packedGroup 6 0x39ae3378e6a9fdb17541344feb829e04d27f4c35d06ae2a4a7f3c07500f2072a7f2c63d0c8a1b1c7f1c5cb06853f8630c823d0f293f7e1ae835f13dd3f760ab8fdb839601d41974fd9891212927ebc3ad09413f560b083369fa70b2c17c4fd1829604ba7e7c37b0d993f360f68fcb8bde15aa7e4c3791f853f1e11b83429f8b0b2c32d4fc3846e3a9a7e0c2411f7f090c7764fbd811202927ddc1e304c93ee634986110d893e0e1bb8f829f6f1d043ad4fb589ca1a727d9c6d10d653ec60e981ee9f5f0e641e64fad8d663c8c19b4fab816233327d4c6110d26161410e85ae9f4f12242504fa5832e35927d1c21d03fd3e8675e82eb02311cfe1d3873f00bd3e7e3d6844e8f471d743d14f9d8eda1a727cdc31305ed3e6604680bc9f2f19b428286ac9f2b04047c9c14d025d3e4623685489f1f072473e4f8d845216a27c5c6610d3d3e2611485ac84770a6414d823b04051c6e38d86da9f0b054c08c4f83847a0d0a7c0c08d01893df62a883b7094e3dee75e81189ef311842a34f7583da0bda60dc69100f213f460d86ac9ee30edc24484ed0ce212827b7c4611edb0fec77cc5ed1df13da604680be9eb711841fd844a9eb318647a9c68d0d893d4615882af00fd3d061bd8f398c321b2a78cc6951b793c1607180c29dff185c3d84ef181da072a773c4c30a293b8630b852b0d893b5e65a81a119413a8e10f81f69d1b089c2d44e8b85720adc03f4d27805204ba629c101025d30a626d84d9092204ba60dc66b0b5121d611385ac90331a343dec6170d891ece07080c2889b1724226470d87320f42115c70d04551eb60238d268f57154443a47a9803620622efc29f0bbd1e9e01b8e8a84f7153c13d47a181b23d023cec6871e311e563578f048f270134751478b8a9e30a23c2c18518a511762a7845c8eff17ac60d477b8bd63dea3bcc6910f0912ae01984aa82630124098433b86c60cea2adc1531d1915362a6855a8ae7153c2b941e1806607821d3c035074d0ea601a83a8813b00bc04e412b808204aa094c0410251049e0208126821f00c408740b3807e02ca05ac03f016902de01f80b683fb010c0fe43ab806a0eaa1e2c04507891c2e3d9870a8eeb1ecc3bc475d8f7a1dfa3a3c78b0e8d1c263c587088e071e2c38147198f161c62372c78b0dc91d3e3c5875c8e9b1e2c3a747458f421d12383c7a10e0d1bce3d086f28e831e843a6472d8e821cb2392c7410e491bf63a086fc8df71dd437d47738f2a1e4a3b6c7a90f4d1c863d487208e931ea43bd473f8e7e1d223afc73f0ed91d4639f875e8e871cfc3a8471b8ee61c6a382c7ad0e851b763d587048c771e7431d405f8dba017a36dc6db00bd1b5e36b805e8aeb153c2ba455d8a9a15722afc54d0abd24e60268938927f013449f492b808e24aa76ac0491ea53b4e3578f78972b1abc5ca4a918cde2a423c1c4630f051b562f486d49d8717a47b74ec18d5e3bc275fc6af1dfd1ec635787b0850f08641434ebb842e3afa757c04b1d8115f6026857c8a2301242884ead8c063b5a753c6b11d753a6e0268ea69d33085c7564e9780723a5a73fc21d1d5d39de01c8e989b9b03a474d4dbd8d5e39fa0ffc04b03fd080602582008407012c10142078096081a1e8c04d07a10f5602683d4879f01341e743cd809a0f321e9c04d07a5169e02685a68d931abc36446c78d5e1b1a365c6af0d951b1635786c48d9b1abc3664205809608120f8c03b03e10d2e358834a815700dc05540a7806e029a0ecc55703b10e8e2aa83a2823f00e408f411b8072046a08cc0390231030602380c0818b011c06245858aa616126ddc0391ced04ce0248132826f012409b4135809204d2061c047018502f602380bc817f011c05f40a9806e02a2056c0370159047601c811c825f01240974121807204820f7c03b03dd07de01d81f683e700ec0f941f5807607d21ddc03d07750ee601e83b8877f00f41df43bd807a0ef21a1c6b106850d163588344868f1ac41a343498d620d222b5c5510ad530460238c109a83012c7704c65849a09246324d3f86f2059a694c3fb0831349e05e808f19fb02442eb4cb79b02369c0cc8cbe98c7173c12182410cb6311e2478491005930a62fe85749823038c219892a927f10bc49cc39f079d24ae04880be9213011c0258296918b013426d48758aae173c0f9826690c719b428386ac90bb335c1398de690431a4433684f10d59206601284031ea1204e24484a68ecf19b43b347f98d521a9c0ae47bb8a961e6e2848f5a8f2f053c0a686ac8f0b13f426f47838c1a1cf61fd84508e6b34a464884231a4d1ca600d801d02c91b5630684630c61109e306846f0c610186038806f007600e4035806d00c21634394842718461fe2213c07100de01ac03680610566183c318858d0e523a0476a8597084e19bc54886590e6a1b5445b889b126624e411783671d921cf43a08f588dab17947408783045e1e1436a8ec911251b5633286d48f0b00e401e84a911fd1e0e038806f00d601b439488b508ea22b239ac5971042203c40f88291016199439a442780e201bc035806d00c216343948e810b2e1e142f28427116e21d444d8933127208bc33383670f2d109e035806f00da163403882b30c1e18c43948e810f361eec493878310c20d9c21347838cca17943c1836711251e6e33285e50b1a0acc30786311d02) (ReplayFast.packedGroup 6 0x33745c08b7f00a2080c01381d7000a133c74a8132800b011466e8051000a19b433883eb0b550146021821d197d013e07c8118800b44c40228cdd226a001466c8565226d00166dd8c93008a337489784cb19c612b48988043197e001443583a90ab20bfc65c82dd199a1aa48574005800e0014027805105ae043c3768747074d36ee89a804519ba44c40218cbf1b7619bc339821d1e0d44de1cc83bca26b01141f58cdc8753001c027805109ce0ea4899c7470ed1135e082812e899f133c26b865aa263010c65f804519ba2e045bf912f099e135c32d810503ae44c41018079025d44c60228cdd0086160c65f512f808632fc0228e7f19b93a5603d80791d2944b610d8202a25703e40a48132a253073c0f7512781ce0292892c2d104820d0a891cfa30b094486111856aa23f17c4135511d82aa39da88dc6610a99446634690e29bef03b4077838e9b9331dc6e4824b1bed445e07380ef082d44562f484792227039420c511181be3e62887c3791d8144362d0910b8b4601fa884c6850d71441e34b9018a20b009c0f951038bc22982880c5530d2e40c287fc60b21c540c62449030a1fb3ecc35b479d8a9e1e7287dc52b0d9543e634a86c8a1ef0f2c87584e30b0a3b5410e802703fd43d61bc8f30a1e7053409a50f18eba1eba877c073025d43b61bc9010a1d70f2c34b84d8a1d31b3c35950e78bde09a2872c2d90ab93a7e2a98e9ea1c70de436350e1874a15327cecf9d0f81437e79787c70d71399e3388e668f4b1e9434e50dd859e3af417e50db8d3e43663b68790a1af182c3d850d5a0ae1ae2869c52b1f7143462958818a19f122c861c3f10775409e11783349f7f099413582b9014d3e6e32c90b31f7e0d22734c4611e1d29ce2f88e68949329247c3835f06ba0d5c5328a510ab218747cd8a39059619d45368a5f14e6277c28083250d5a402417b864b03d2409c2504f9b8cca17742fb86791472277c16586751f8e29841b086b8837f0dcc0df4a618f861f0443b876d0aba1a7c0ed8f9a9493299453090c306be0d741ab8a3714aa276c33a81ed0bde15ac1db8a48a18f193417b50c38bba1acc32e865f0cce28e45368a5f14e629bc1db85010942192c7fe4ff3a1861f0a530c5dd14c21acc32e865f0cce28e45378ff314c9396e1658e5a9fe7297c1db85ed0ad600ec0f38a6d109229cc28084a10946123408b8edf218d29861af835d147229bc5308ff314c9396e73782f702a6046a530c673059627745308fc7046e17bc72d4ff38ce60edc2f68ff313bd43360f685ef04c91dd63ba878ea0c341843e050cb8912145251dc65f0cce28ea3d2c7750f49432643b902ca18f17b4209841b01d2167c2ce807ea18b09b413481e3047200b2861c7730c41298653081ed13b9430633383510d6542fe1db84a8a17b2934520c3671481406635890188e5b09440fd87870e5a0c4285dc5a300c201fa7b2c0ed1ec9416e35386a30cb504b60138021025a416a85ccebd216141161e883cd1d564112082c1050206196a80ec08501ba0294053906d017a0fec30d901c8e871d0c37450b782c6401c05e50b581ea043a805c5bb0b92105a20ec5a9201616ba20ac41d0b821052859c2d104820d22858c151023542be0a6821b065d1b7636e81fd04de02f2205c56108160eea856c57f09920f42855c5c30baa1062854c027004605aa841c3f10bd2420a754c5e70b553a76339856a88a70fac2c18ea91d3a0f3a226c44d08a5429e30886cca14b16b4851c0790a2942860398514a13f03a4241509da1121212007c127001e07f284dc3eb07a51cf630b873ca13318f432584a4a12f16ec2e48418a03b17c480e509582b21452849c6ab0b5942460808ed4a11f040c1a4508d8b821754132508b86420e22844c407081e175a843c2130066010409d8f0aa10b10e4060463b9d9618ea841c561077542062b483bca0ff041c32d507d83a607ca2b3c2ed02310bce11180271d7a0bcc2b381f2a0f7085c0ff50798ad216ba83bc49b023541d607d811aa0e71b943b85071810e029a837c09302c941b604280dd017d41ae35c90699cc60cd2833c08901d2029a832c21f03e5418e77490449e1b00f478650618eda1a7a82fc6751dda129a82ec0830169416e62384dca0b3193432c84dc8e1b0f9438650578eda1f020f0c1cd03c1415612d81f0a0a700f401b8416a0a30554090504f82b2143c03b81caa09b0b4c1a4504b81ca02b2824c14b0269411e06f80c2a08b184c2eb5043810e0592820c6050d7d40fe0d58cb0a07b0d141a3864d0b961b1a81dc23d069540e633c86baa06f0424249802502c93f861be8fe0a06b04040995033858a0c32818c6750cb540be039811aa05b076c2ae502b87ee16ba814c1df0cd21572777c3731ddd409e1d985a8a04b0d4472f502381d6072a810c23304d1407e1198298a03b08cc2eb501b83da0bf280cc2cb18c63a9a80bcee90bad3dd63398f74a02b318c1a4501389ee400a7f1c6c90d9619347f150118d1a1b227e7c6191f9d403e058827aa01b15a42d4500b8d1e1612804c68f1ff9401e1bb8ff0a00b0ddc154838ea0071a447fe50018c0639ea7ffc68d1ffb19bc19286ac9ff705240974ff985960d2276dcedb04a13ca634481fb04a23ca41854ff785960d127fac243068d39a63388e689fe707b42b54ff1847a3a9a7f7c399094d))) (q (q (ReplayFast.packedGroup 6 0x39b2041c0830a49471e33c91c6a2f7020c8bd41bf8a3e06fa096c06d02593fee07c8ffaa14b0fdc852472d8d121cb260dc07b18351eae2de87aa8bbf17ec2ef522585924892911c611244544262fb9108940f0124503517d819e45f28b4c13d22d1078610581e08ed300dc3b44f6582a23d92915c13d2169424e11490929f1719ec7c551ad844646b2914c43d1e09480e111920288170fd4205443787d610da8f6c3f523d946560ac9194a0bf045482f51838442460a83bc15520ed41e61119078a2ff0fc48bf51a9843a46a288dc5db223545762de915c8f3b17fc3ce50ad87ee42b282ac21f20a9400629090008f171a043c5445d8d0211722adc0390ab5483e06e920ea2eb02148ba522782a241d2002c03f000944de1f29136a2a703748a950a78d26429a7e6c6731f993ebe1f28fae927f0f9c49f431d8b7e0c7275dc1cf1d7515f61f2857c9d3300ec74c50df86ce437c7645225845e0d9c19a52238d26448a8f4c2cf23d148867d99108a0d71a3475f479586f21e522d8c5b10b6641aa90fc3f70a2d3cee1128f3aa43b087c0f7521b87ea18bc90cc2270b5d485e07480aca42b0fcc289521387ce10d41e952119e6e16b28d6c3f12359483e042906d241b186c05e40518966483402884e6a41b12cc21083c4851f08fc1478cfca417038c21e8f68a4131704228520789ee136a902c61b089d480e2b481f2a403109422d51ff82360484010919103d20292003c007074d47f607391cca3f703847cc51f99cb2116a8fbcfa90b4947d600f83bca3e716ec2e58264986f089c61b51f1812a024c2eb51ef81de089c31782c0886f15ec21b83cea3db18bc43a51b381d246ca8f5c21d040547a6166802ca3cf17c42eb51e5805607c283dc1cf20f5478e30683fb1e8717a42eb4a078296281a188c2c906223d0c19a5133a2660e9a7e2c6b11f89478616682cf1dd1477e2f483fb0f06477614091db81c21eb28ecc6430c961ab28ebc3e7079d2c5e4e38b370a3a2c5a850c4a3094219d473b4e6da2f203dc736429b80ee4282149c29b0b960a4a0ebc2330552075c13446fd9c7a064c69541bf8dfa06fa73dc2cb1cd51bf637e87c71cf5470e8e18412a3ab0de47f247c58a3e1f1237dc5550aa20ef20e0c6fb0381474e2ed854ca3a3037c7b447c59dde06fc37dc6fb0f89473e07291cd810e02928e5c5e9044e18bc7868412a393177486051c78cbe43f28e2c239012d470e2f880a5082947061ef8397084220128cec3b9233a0e6c225507f821241fa8dfc5a51ccf17b473351bd84b2175a8ddd089014d46e61f4807ea2fb020c8be51b781be46428dac44720d946ce20680a6a36310f407180be8c530fd42f786290b5d09b61fb91ae84c7098c2e1826ca0bf008400e8015004e417a736ce6d024d46be0ac9170a35b15a42d551ab80420292899d13309cd46a62c18202a34f0fc41de51a587d60f428d1c15b0d560fdc28951a181ca029a8cfc0e5014946761cc83e5077141ce1f7850e8a4b033c21280b520e614928b7c6950a5a45ba399c22900fd1bde39986f6a337020406480b4a333021406e80a6900b12ec1e2475784463a42370c45b0eb61d5c3a286e1074e003405a4803900a200c03f51978c2e1b2a8cac3f30a8214528c9c0870f4d464600a801d00fd463e009801b00fd461e8c3811a85e33af408d42e985e20ba432d518d87b6108422d518b87360eea8c4c119230f3ae475e5185808a0e5c39f518385d207ca8c0c2290b5545de044808b0bad131e26391768ed713ac3b5831ea2ff15a41dd508187e24202894c217225145f621180b4a2f706ac13980b2a2f306ac82e507781f641da8bbc14f206945d606e80a4a2e712242715171806e039403f4433886610fc2eb474b87b20e5c1e283a70e0a1d2a8b7c6170d9945b632f86b29dff14b477f516b873a0efa140c2810516175a8b4c4b70251459e03c807b0b0616b283cc3f120f11b6e36d8733063139d603b8e74a2cb111c7b45163891213c433684a69cf3120c23f85e9083530de0778e788f0b1e1461b817318751da68ab8768a2bb173c8ae4bd3970e2f4c5fa82df17112de60658b78a2bb09ac8ae826883c30b7c0f0516181ba021405e4b6397ea06245b1515f807600dc135515b8b9e195c2a885570c8209a4132886b22b545762a8855720c9456e17c81f29717052407c811a970f456c5c582d9170d456e16d82dd17a92f6601a803317b11c060e68700a2b345640c28173170545665c5816f17652d9e06880d916cd455e00d8063014d45568a0811aa2a7021406050d9a1b2188289ac3e92269454637a8128a29f18bc7c64ba78b8a173422b844b174e2e84210914d89662c228a5c1510241452609e84b5228f04a47b084e6a28b03ec08f51439cee0194435404f8292013a8a0c021014d44fe0108118a27b192432a85530aaa137c26e8435079d44ee2a885572273088c0f951358aa6155426183d0a2630fb41dd486b807221aa897c3ed01d2103424243378f7e398419b50af8aa2154c03480670b512d6e0c3818b16b53ede10182949e0f1c6c1504e9585fe0a526ddc22103e52e0660b8c25096e2e9a435c0fb0ed3021c76c474780f601e42d446d98bee19e435c40058082001465044cb8db2139a1d4cfb708b5075e2dd85c3053101463a68768800b01140218cdd197e160c0218cbf008a) (ReplayFast.packedGroup 6 0x142968c5e926994a962a892d0813b1ac404e43af8bda0eba736c0cf1cd9020e0d98082a2f703348bd412d80ca04b2875c52721d539e67618e78a30717a495250298bc640a2849c3f72125440e0e9918294c3199488146618cc22982989c2a926254d3e03a85ae8e47178c81481df0e453d1e7b18f4725b11d8616487611ec525be1b2896e87fb11d420c841507fa469a9a6c4750c614d2e1f78512a69317a48e58630a68f04946b24fd580f63f529a2c1d5040d4d0e23a93418c16494a99fc21f07254cf68bb82bb224d4cee15d8fcd03da43348f9877f047246cc9294fd580e6120275ac2c906ca3f5226bc6af0d2a196c2718eb5029e135a7b1c2c91ec54ce629490d6a66f08c419a53098d2e4c2299ac39907754cce306844ea66317dc30f532f8eda48b27dac671076e3ed425050178c1a405a996c13d228d4c6633a84a1094a0ecc98c532b894a12a427f83baa653073c9015327857617ac792530b86ae4c2a992c5c9083548b6331922ca64705844e1531fa2364c7c1d284e509414c860ca818d18b94c7e330869ca63b19842ae531b87de12a298cc11700fd4c5e1d284a8a62b13b42938542a62708cc132530388ea4c0a988c4dd0d2e15f2987c57d094d4c362768544a61719fc32f85b0a1d7122427690eaa6130f2c2714ec988ea2be22dad2530b223d3a2d8c2c906ce16c435985b51d914c1e1198296a60b01d4039832ea60717a4780425584aa09742eb530184664a142f5860f1e02099448482231e9d4bfe1c9828307194bf623a8546a5f70acc1bf52f98ba60a62873c23721cd4bde34b84dca0670c5c8194ec98b623eca2dac7af0b6a39cc76445df83f6177a97ac1611f594bce30691de9f570c5c7d552f1820604da977c5c9052d4bb62fb92009cf317a401e8037254a39e2975c5bb25d53cae30c8f2aa5d7425c20d83ed09054ba603982c0a5cf0b2c17e80fb1cb54b960ab81caa5c70d6c82950df807a00dc20d48d3845e437a3b0c1fb0e723d3418545778aee1d8219dc8d306754b86149821d04754b7e1ad8fb2a5bb3a2414a47a58f4a446a96dc21d04094b660fd8574a5af19e478152d585661b52969c3cb09b54b462a985a4a343021c8d052cf86ea1ae2780c2b31e014b368f88162866f05841b683370d714b2e7398776a5931b1c36486170a614b1e1598292a58b172c13452c38c06148435b52c19f6a43aa95fc5eb04d14af6154826920da407a2dcc355045e17942dc52bb86d248c295cc0df017d4ade34a865aa56b08bc79152b3807600e417e52b187961a5c30991228d9b19343664b2f8a3e2cba957c6050d714a6e231929b254d4ab62fb85dd1f653bee4de8b430a422c3204ec60f1df5020604080c9013948e63079238a557137426d848f079d477e8ef86d4a55338f466981b91ab9414e0588cd29cf301c401e803700d639e482952a78bd2118c69452a588c64a8e1fd84169a1f47c46874c51831e3142933d26722454a86943841aa53f1a5426c529d81be1eb2392c7250f714a6e8ba844e899f013462384cf02154a0e20c928308354a662f68416a52f19ac92c5295809601342c247098baa099a0fec1fd0e121bd2949c5f50c4115d62fa867b0ae91a7e33d869e85ab00a401582d4875f00ac1d79258a523021c0b5528f877a1052946c02102354a2e03d80790b5d495610d8292a46b49542c250d98bb6436491a41d9859a0762944c61724f5076611a81d8a50f17042ea826aa4f70fec93d5285807600dc1315281a5023a726c2c0251b094a0e23883bca5030fc41dc501b88c234a26c2c02902d9343e83f816c99cf19cc80d4c6b9a1e36140bb8c6a995f32bc69b81b91b5d0e6e1cd840498bf317c6ad81a71935317e0d1819f19a131166738d030372322a616cc5f185a06e4622527f82a641d293ec2371ff11e8e0fd87a2a4f711842285279847a0d1a93bc4090822175a93ad177014d3efe7df808704d51dd63ba8620a4e7039c05652718b761724209526f87de0ef2936c5fb0c413b760128edca4d7017c3a8845aa4d3055408e5267809a0f24016526581d24732931c45708291e363ae878c8c370a54149861b1ed13e7e2e585cf0baa3e7a930c095010e106292fd07f02c9497689085ac8f4719ec2fa85750f461a7a92dce5d0ad549662b5912103dd15de7658576a4af021c05550c98cc2176c7f986d9053a1f0c8648264a4ab0fac2d75253857649462f586309d8b3b1439550c78c7a431a7ddc2351f75261e1b3836d130d157643b87730aba0924310524f999a43cc650524d811e0d22925c19919a54926879813502920be2923c5e10cca1572922c02d009a488a793c02b0742488a0ecc1e303b11be623b86f89e471acc7918f26a48717ac920c23704c948fe91990b2a47b08a42d74ff38bee176c7f986d8a4771a343635239846617ac2eb523787d60f32368c6b30da23bba91ac6692459070630285210162070435f50658be2447c8328268a467008c0138164a1b7436c3104fb39f661ae27a7c47b1e9d48c68608f232049409e163834d204d48be15482bb14d148b618b92218cfe1a7a908c22724211dae0a3876aa13b03a484e50bb8b4242ea229c21d08a5418e2a99062a02b1ac480a4f7d8ce23df2900c5dd244144ce1f09132a30b0f648c2515b8b7a456a631c6b118c5437e34290de9cdb0f8c90045258356)) (q (ReplayFast.packedGroup 6 0x19a435585530aae08a410185c50b7a18c4792902d0e4628bc2a980491156250442f913d03f624445f38b9b096e2f8a517c20b0aa215542d086690b8a4b441dd85bd0c6211f411486551d6239f43b388fe8e4719a42e285bd041618c423e85cf12120cb485d466997aa17145a985cf0aa6155c1148203052a2b1c2a88b4f04160c4c32b832505522a941a18a2f058a19a47ae872297b315442a983f5229d2d4e10585530aae08a41018bd5064a44ec5a94bd184e22fba5a9c6570aa2154c5a98b4f14ee2b1c55281fb17c22f441b181df15ea3f1c5174bd584160c4c2e785510b7a0c941c0913b04ca2d3c5638aa5145e0b14334835b0e45082e2a985510b4a08a49d385ab07ee0f5c30e93bf0aae080c2e285cf0cae16f4929863126ee0e1c1c083430416117e1af83571419082e5ec8bc717fe2ff45ea8bdf028a0364021820b00be1d4422f5029a0524b2c81353c7a31e02929e2c3f72783089c8344f5da7823d729e1c5cf0b7a0aec13253c186b60d5454a53bf8aa2154c11483f10b552dc65cb8b71033e2eb29dec07700ea41a29ddc40d07754ee624d93b4a6c30fdc20e4a7b8bf617d453d454d8f221d2432a86410cca4d842a653b780ee01d42d4502d8aa6155481653b587de1bea9d9c21f03e12f760ef8bdca763173432a85510b7a155432083ed07de106425283bea75f154c2a885a50c9219041c993ad8d5a0fdc74653ab87ee16a29d4c3f309054e9e1fa9068a03318fc9599018a74b14a436453a3a74635dc0bf8c60a74705d40c58c58a7434e84682818b18814e860c393a09e7b0fcc79e53a1832231829cfc5e522d94e767c38b209b9f380c6e7824b190148262dd9208a33b0fc48ce539b88c21132726ccdf08523932729ce531ca2108c67253998c2e0fec22a4f118c1a013402383fb1e211ade30186b6a72f18443499294a72b0d749bf475780761d5a9c9c46108294e462f88e6883830dd40e0538f896612dc6b74eb7814e02b42f59176885f0f9c75b8481085e175a9c6c2eb220146e602691b8a1bf17542e190dea7174c141c44ec586ea391213ecf1b1d8a09f20e1c2c903854a860f192a084f3180413c53898c0a3b1a64dc0b119354e1e0c18c749feb02f47cc8ff4a70b066466a5383a0920e420b4c37b02d10c4609283109d9b1a1c76646bf8d021afa834c5530aa216aa763cec7270618d483453838d7218cc763522586aa48929bfc5dd0d652fae2c2839f246d09e61b18f6303f62fac13c4f2d84663cb29bbc22303e14c06168824106954b3e6ae819f19a52f5e0ef8bd69d9b17fc766504d823e451482647958c161e52796c6191e59339e93e82cb19ce3dd4539927ea587021c01652c18c7e00ec01c82faa20f18fc16592b3220d4a860f3924f9d3248be9b98584a19333346ab819f1b551c0602187008ceb17c4950463f8c7a18fc6de867514ca19d44d890c90cea2b5411893770bc219d432e8ab906ae3c8a8eac0b1024a493a864d1d50c7f19d431f8b28a05b0fac1e74b2b8c0215ca534c257224d299e2ea84128ce707fc19092fe8c7f4dfc31f86790cea29a452e8b1f157226c47758a670f861f04765876d04a219cc5914a6994d219d45324ad18c0a4b3a534d37f0cea29a4566d30b157129a633a900715a9299e2908b0694bb26c428f8b1c949b1834225470388ea152a339c527258119be22b854a8b6b182494285b48c7f19d49bb937f0cf218fc1ab86728c7f1c0c9bf93770c7e19d45008a4d0cde2b62526c5e125ae17dc3e188770ee6446c923861f0c420e940ed8457053a2b344c3d08d107f17c4209466f8c7e19d456b89970e0628049bf93770bc219e432e85eb057619bc79281c9038e2b4498092c3149a030c3e180b110ee339429f902c8e074ddc2f0863f0cea1974381899706be1b445544703a6fe4ddc33c867506aa19ce7c387af1cae261c35d463fa6fe4ddc2f086790cea197480386731f8608dc1b086bb0f8621dc31f8a67107e1c0c534922f0bd6490c134866f205a07a40e3847b22e11c0e86485f114b918fe9bb937f0cf219cc7e183610d761efc3678f870f863b2c93e815f046e19d49c1863f13621c0c583463fa6fe4ddc2f890c90cea190431f91e316562aec0fd878aa70719d457c4b2ba6fe4ddc33a86410c7e17c48648e9f23c62caa339c6750ce62882381c18d038119ce803937f26ee178433a8a650c0a0d7c8e345b186aa16c2337c6730cde190c320863f0c7a0aec942839305d20c84191870323e63d3c23d92950b554e06272854aa05b0aec81687038bd647cc31845778e061cc225ec57709794dfe3378675164d18de1ab81611f6618dc7d641c3824a070a9bec0ef09014dee1e39122a6f31a142d853778ce619d4590537586f62e52960c65d0c864b029b9c3eb044616ba87bc61321ed48d683d81e924694dc631585d6a6df1864363536d82761b6a830c67920c24b5a9b5c50126d319b435653678c2e112a9b2c44b26c70fa41e85361874a12829afc2bb257d05b6046816ca6bb14047ff535b8ce20edc20a91210df11cce1fa8732a6b333940cf8d6e8eab1a0c78146b78cf21ada383c48909e2137213fc21903aa09fc0ff442d8eaa10b2380c20b0e01003e3798707001d4d5e09a812f0d2204129aac1511ced4d4e169834a821f1bb4087535187f6118c209534d804201cc08c405187ba) (ReplayFast.packedGroup 6 0x1e403286fb0dd34c64374475181ca00f432485c50aa216f42a9855507e2469c3b4891902a2072c7598f8d26d61692374c6550c820ecc252815123220462259cc0f0a9a29fc5878b15277212cc32a864909b217342e280af089e1ba46098c151592396473646e98dd2453460e46e98366033c8be86e90ea24632259c6550c9213642e685c5015e113c5dd8bb70966150c5854b15981e2c3c2a68a7f162a2e0c0c98bb2962b06cc0bd8b8f171a033c1ed91f922f92c3e5de8b0f02f62e42587cbbd182e153460f83db019e192432a8a7f2772136461291f91593033c8bc912b174d29fe2a68c210aa6107c2be842318311e962e285510b7a154c2d293c10c6115362a8855507da4eea271c0af181e17142e685530a9a2b245a98b63010e46cc228857d14fe19245b18a0d0caa154c60785c50b9a02bc04391b308a215f427180e5014e2da458787a50d8a082a587cb91032630023d2c6830d6a154c607857d16ba05649da84e50b9a17142a88b61161e2394280866526922c543d28b1296d317142e680af08a22c225b1cb9303222daa5b0c20b0c9219542a9857d09c63d5253fca7f183e108c60b4b5d97022d7425984b517412d7660a84bb17492d660a5903496a715345c28193178d2836024810114192b262a68c0f0caa15442aa864115920fb437d83bb094a10345a98b55970a06445b04b538a762d3e0768b1182b2072a564c54d181e19542a88641179a2b2489a84a5226d2b265888b4f1de62b2437d4b4f8caa190429e84a50df601a49d88a0d02022ea2588cac90df64ed41eb8c191842033c211845b0eb63d24613813d096e139a564c6550aa215543208ac9077612942e685bd0a7a056420c8acb81ca072a48cc0eb0c92190411393c1123201940e5838726d52b2632a8641154f0fbc25247698caa15442aa8641094a469a2a6cc0f0a9a2a9c3b485510aaa2b2456583ba95934ee405785c50b9a0f9422786490b8a19540b390e30a723fec26f4769954e03ec565876915912b2e07d85bd24c20592553c5510aaa0fb41dd840d154e2b265b4819518012a9e553853f17992a9e53c8aa6954b05440e5454d8a9a1ca4435454d981e4ee42a885bd0aa6155455283ed0df60eec564901b08ea15f422b85510aa62b2c5898b11161e176c2fa854d0c3d2b2e2148c189593154c564857d161a10a453c8bc895930fb42a88555077614649dc80af0c9217142e686550aa61154232870d09ba05240e58aa796c206545e34aa58a32173460780af0b8a16f42a98451083215f457b8a7f884a10a46094a7d861220c253dc15507e6145253cc1511de128ce07c8ed8945f4a3405249e1808e2782506c5570aaa00dc96149fd84320a146a048ab85123e623bac2290d564e9a334ca0d032e06645b7420b84162fe445586690606154c2ab877514fd25063108ecf26fd1dd63348361041617142e785510aa61dd414a82b3145e1692455ca330cd20d842a985571156081c4a08a46915719a41b085c50b9e1dd414a46698cd229e453d86490c82082c35683f71156154456485cf0cae16f42a9839302b229f44fe85a894fb17142de863101da42ea53dca790aa219a4564820b0b8a173c32b85bd0c824a9431893a713fb088c13282f713fa2f745434a798cd228ce45488ab0416192432b85510aae190451986ad145e089c2d082bb057e01fc0f8815505ee2f4c5434a338c82154410586570aae300c95282bb057a27f40f8835b05ee2a1a517c6490aa2154c32093ac941b2e640d58b7493c300e42ab8555011a03ec016485f82c2271a3bac5530aae47aa334c6690416195c320885f173a1dd47fd82f88eeb1dd4551485f84162fd42a98557060e217a3bac5530aae1dd442fd1eb17bd1dd61058bf505ae15442ab8307173a1dd40978079029207cc5c3477585ae082c5fa80f922762e1a334c7750cd2195c42f8f8312230d741ab8a9490bf0d7451e47758cd2082c32b864105ee217c3ba835712220d7c4f049118cae3e0c1af8a0c8eeb154c320820b0cae0bdc74481db05f24b042e285cf0b7a155c2aa81e90eea09a48ad834912220a5c042802d022a0d5c56e491186ae296a3bac5510aa60a7415482bb14f229f42f08a7b0ee9217e2a98e890b8a173c2a8855700ce011c42f81f105520a5a3bac775248d19a62a9855704de081c5f48911145e07ec2a9826f0cd2082c2e7865707260d248888a3317da09cc5bb4a338416195c2a9864106ba0d7c5538a3305ee07a48ad4911945e09bc10586490b9e195c2a98641154a19a40fd8acb070a0d245a98307169e244435693af21220aec5ce835f14652d4e5fa8bc5030a2d8c4358b88969f154c32b85cf0692082c3208307062e2a9c7e98ffb10d62e745cc818916b92a962a9855714fd28be55285530aae09bc1038a2f17d12b2e2a9855116aa173c32b85571d4e3f1c5538a3303ea2f5a552c357180529fe1038be8945f2ba40fd8a5a92832fa45e88c0a92232d6456581fb14fd1c8e2a98557225919a6455894103f6217a105c91104160c9489d85510aa61c8c7c683f50cd21aac2e785bd04ca28bc7ae8c02945f173c32b83430706152a488c723041615442a98f8d07ea19a435583870a951c8e10586ab0b7a1c8c5ec8911065a0afc85d49118c9217142e686550aa60124023804d1282113c26f88ef1e3e2442391c20b0b42)))) (q (q (q (ReplayFast.packedGroup 6 0x21a4333848726fe1ebc72b87151dd62232412c037007608dc88f481d8e2a23223bdc36b16d11c5648984870c3a00ec03780710f3e2e3446745b18b6220ba243c7e9006e00ec2438715104a207441c8865102221f41b5877a90fb23245bf88d50bc21fa441c8037007648c43bdc77b1159207643e881c91af1fa4425487d806e00ec9438e78904b1c54243803b11fa236443e88251cce17c449a85e111ae1fa442983711141235e3f48853246222f411b915e8e2b121c38a88d696d308c49c44715807200dc01d877f05ea1c5440548d7890e00e401d88a105ea1c561928b68890f1fa401d88d7090e23f442988d91cce24d433285b9171e22f2243cb9116fe1fa45c78487109a20cc41786650b61121e5bf85e50d6a181411684871d8622d438a83551d8d121e46a848711592e4631f87e9107a232447c88f70cca2e3c2dc88b091af17943f48b970d0a235c429887d06e2181446ec66725bd235e03787e9002e07fc01d88dd0b1a165c03085e91072219446a8f7f11ad237646e8b911cca2e6699787b491bb23747618b40972f22844898ec3119d2e464328ec310e522e601c803b184622e25c7c0390076242e31f8e6e91d31fa400b88e912164ac449e49338b2e16344994b698c7e00e401b803b16d24c2c737880f0efe22f25b4c03700762d2c3bf882696c319ac47c49238a7610522d8c6850b6123e601d803d0bda15aa479c5f70c41234e01d803d16d11fa63f48b8f12451fa63f4892311e601b4035803b007a01bc038888d11ee165c335858911fa15ac74285dd0bee16ec2e185ef102a234c4348e6506b6199c3db92ed0ee60d8479048d391e6401c458835f11a51fa601b803b0fd2244c47c8f871192437c88f835f102923e63cf89228fd3244c5b08313124600e401e8b910f5e395c479888d0d0a23e435c83730fd123e649188f30bee17f447e858d11f12e463b3864b26d52d864918b61171f1e7c4894b61911a2d8433288f30f5e39cc5c78869244a401c4584b8f8f6a1c840ef82c506b20b82491cb9717221ed43b68923171e22349168868972f23cc4918b8f200e22c4985888c9723248c32f8b91172717941af86b297232e3c5b0cb6110292e3e48988cf007601bc0388e671d8616ba5c6ce670b5d2e260368039007a01c425190cb09512dfe01d803d0ce2249e2f3856a91e723cc5bf892696cb2d9420d4b7f96fe36f25c3c1b3035634ea5c2ccb3035e325a5c1c039007a18fc9608b818cb212a25bfc039007a2dee31e864b09512de632c84a696eb35cc81f8d3896df22d477088ae96d319ac7e54b678be2099a5b2c3fb09052d8e61d8cff02e233d2449c5e10bca207a438c89310e20c5c4914b6185524a125a7c039007a13b42514a0d941a1fbc28d87e6941b147c29088e093fb1fd429088e493c30f9499a47a184e60a8237fc07500f244fc05242f1a0a218fc17846fb892e127432d46dd8bee178433c8f030f86471c830887721c9155e05783a50caa19042508b1e83c3007408c41458b9a16f420d405b828a016c5538b6680b7051406c8b4f0df6011c4fe8bfd17ca016c36e85570aa241545ed886b171e078412391fc8dbb03645a789e080b703645a78557028a154482a8bdb0df627f45f281cd010a016c06386ff0f422e8c36e8b61060e301c1c08bf68f4300dc50687a122b12d8602d80c706121b725afc5530aaa475a5a7c145154f0fd455341fd872e0f12093c1fd024d051606b8bee815f02bc0c38c0f028a4ee45c94a8187b63c2a455c0e1115528ce0708f68828b02bc0c5814516d515361148f0c828b02bc607854d028a03640c68bfc8ed305d43b448e7810a45d415680bc8f4301245194769831a2eca0a2cc0f0ed202bc2a6855311ce05143d0804d0afa1c34435841f095a24644f0c175177124661f1845b1e7e139a3d0c0af11ce303c1f887690a9a246460987a100ce21ac0ba8bb69233239c60783f10ed202bc2a681c50c92195448c89e10f422ee4506886b09be2e8c25b854b120d27861ee8045028a019c104822310d62ec401984cb095a12dc8958b96923305d405747a18aa2154c83485a90d3618743d048e78aa2155460783f107761da4057854d038a239c43581751775239e60e8047009a42bc7888b7b182a108c2a588e68ea312dc26546fb81b22de2374c0f726590efe1a98a80815f02bc1df8bcc89c708a475843bf981e1bec2a88555077e3bcc3748b4f07750efe2718b7f0a861d442de86410b9a19542a8855508320efc48c932a8df7303c1f686fb0caa138c32084a50a9a2dfc48cc9e112312d3e2e685bd01da444a271c4e3162b15045a744e3a772138c9da85c50b9a16f42a9841916a614f4276870d08962c525a9c0e516212c568368b7e890f178c1aa8486961f14fc53c46e98dd2072a586c6490aa2154c32084750a8216947c686ac954f15442a98aa6961715045884aa78c5e3a3253fc5290395138e32a85510aaa19041df8aa7077502be27180af175a06045e340af89c602bc48cc919030205fc5b2491996be06545d946e9807a19542a8855500f601e4032807302b21bec37483ba896714fc77840af815e303c2e285cd0aa2154c2aa80e50a9a12cc2be83e50e1a11441dd8527226a24640e544b389c612cc53f8c0e959317f487e4a7f8b9a15342e280af089e29fc3a8853d1619246601e865500f6) (ReplayFast.packedGroup 6 0x1a4444a43398d620b2c88042f780ee01d42d642538ae61d4c215422b8cbe2c9a100c51b0a4226d20e9c66d094904ce0aa849705e10306246816480e30aa480f82931d7647ca036cd1f030631e2035c63f05ed01860719084807b273c4c68367133900ee31f82cf05f900e609e8128806f098c13481d103e50066009822700fd005e31f838105ea0be410f81d303e1005601a83df0e7d004e00b8357002e00dc1898019090e3e1c3da87af0eda39cc00980151f1600e401d8715115100ee00b80191f0e1ebc73980150f6a1db401b83130cca488201cc7e9109e3d8c44e4015802a1fa442c8f631149004e00980150c7e2e2447a4017802e004c31f8039007a4acc32c84a9116100de009803b00720bd200cc017002618fc00c88b711f222b200cc013007200dc01d803d00e200647e682f50efe0c9491e401980da004c01d803d00d6006474e881f06aa226c7b1873b1e5e1dcc3dc916d126e018409989348033004c31f8019103e23e4408401980d601b4118801306aa03041928a91058600642fd829f0c421e3c730870b067205fc129401980260d54036820106c63d8c79787b90d6600645c188f681830d5403680c10f1e04cc10083631ec63cbc3dc86b30cbe006449b42019136179c45041338bf60a7c31040c19cc21b3c7b186b30cbe2292037c52b079901b6009863f0fd2213447c883880d7004c01d803d0bb23a744494019807600f40098e9d0bce18d432f933716961cec2c48ecb1142094449e4017971e004a00ac77d002716c40098f310456005c01e806f00e216a42d6867d247616ec94b4013802a01bc03685b100320cbc3ea8379002601ac3f481330182080432e88af11823eac3f0465d8e42177400a87d50ec2080200ac06f00da16c400c832f04021f541628015025e0de41b08721002601ac3f481330182216451d87d71066177418b83511f5a33340d58d5680331fa400c884b0b620de439082010cba1f9440488ac8cbb01ac038813304560064241865c80331f542d883790e4204cc00c87dd0f3e1f6a3eec07104561fa4037883916c216a23edc2010ffe22c23eac5b106f21c8410087e9105e1f7440488848f4716ec992472184561e8c09985b100de01c439080190b511c86115813300d601c424187208f4708ac46c803b1cce23f2390c03d006e08ac20a88d88cfb01bc03888d30b5916c624385b1125d197601b803d082916c624382010b621ed43b688ff0cce121c01c803d0f3e2d3c2518947121e139433e869c8b63121c115894504020b8633393948267121c099892f090e04cc01b803d2726237a099c7e905c204cc3ed885885c304cc32e85b1053a080414f85dd05c2185c3f9923a85c3177430b82e111824aec40042e1a2324a1441341338f4608042d8829d0fd201b400a87d50fae0de4942916f100e04cc421835b1cca1ed439082010cc61a6c3f4806d006e01bc197882f058a0c5c09282e1049631223eac65d00261fa403580bd0f4616c414e829f06f24a143ea869b04021fa4036801700de07fc197880b062e0dbc40748098bba4aea3d1c65d0bba080433187e910120b143d188330fae0d441b292f48f47177440483170cc61e8c3b088bb0d263b8445a48098fd220bc44292bb0fb91ffe2ee876186c648c232ec809045619745a587e910a616c420f820100da01ac009801700de02f43ff81ff11420cbc16283170cfe203c1bc88bd06a240943b087391eee23a2407ccc504e63762404c22b0fd2214c3ff836f1141197611590d1125916c6100822b0fd216c432e885306f2228445e835104f224f43498ee11259197610085b10cba1f6c2ee87f386c248c4346841f06f22dba3edd0d111ad19762ee85b106c2080433387e90cba1f6c1bc87d7105e20cc162835125e91f6e2ee83610cce48c42fd8379110a0c5c33f90da8cbb0d843f4885924620de446045b18c2e43ec8b787f3120a01b400a81330fd2212c44b836f268d080643985b10fd220ac243888300d6004c00b806f1dc2030443380190fb6080443c80b110c207ec65f45b18456121c441806f00e21a4c34685ac80331fa400b801900e21972115c80900c217a443280610b7600dc01d877f0456121c45c835b101e4464414422b80c217a444582c50fd2163403085bb006e00ec3bf84870b6220a488c822a8b6301bc3f4801703fe01842dd8597090e01b40358037007601c42d8893b1266213488c81fb116e319c6dc824b04f1202601b803b0efe01b4037883d065e2184404835f00de1fa400b81ff00da00547088de1060e04bc6ae486983be370241ec06f00da0cbc00a801302ca0d744388039006e31bc68981771b11209618b8e10903b37e440acc6d049e36fa13cc23104f11dee0fd8ecc8e2b1fa400b801900e2434c32ec6110d263ee429483cd224516e60c88c6c8b63077c01d8dca890f1c5440e865d090e20543bd85b10b720a7c41288848b631dec40a8715103a19743f485b110651dee38a87e9107a205424385dd10d222141ab877a90d31c5440e865d090e17dc01b803b06e22094900829d04c6203c98588b9104d197632e866511f223da412c81d090e17742fb8037007a3bac3e1877324c6188a40ac81d104a1fa45c7881510d220ac1ad887c90d3121c40e8825171e205438a85dd0bee2234434868506e2237240ac715102921f638a87e9107a)) (q (ReplayFast.packedGroup 6 0x1a4427b8c2880a7014447189211236000c028891500a6015628088f080a7165c340866f11f63c0c3e187730bba014c02a8057006600d4998845b0eb63d242758e4b0ad23742337cf6f1199157e44a8f9085c700cc0188313064a0b8c43740518006245448d85fd0d02248402883c31d5a1f0c765857285c7199c44040519202014439987ce80a313dc34890130b2e19ac356831300a21674196832b0bfa01fc44a82e3006a02bc01780311e3a14642a480e918822db475e8f8485c717743e187730cde187a028c0330062227c43d8667058a0b8c38e8e5720021ff2001c8570fa6208c2f0855f0eee1d7448d8035015e23c42808889000611d42a581c9038e22b439987d10f923c443e5877b0f99000e01a80af0bc2157c3bb8749111214043c8875d1cae156448d800300aa00cc41b87c910a220b443f85f50d1220849b5857310821a342d4885b04460142444c66d0a0201ec1d984a1094619443258ffd2311220616282e290ff0cb419588950df2152a41bc91b0c021404001805500663e342d4825110424dac111889f111e19dc3468b2b114e01463aa861f00a23742411c7d3106e17842af87770eba246c12888888fa7233448d93031d0217842af87490f221ddc46f88810fa6250c43f82a906be208a43fce571dca0d8443f838f071611c444a48819d0217d430f862108ae0a7443f835d06ae220480388c290ff1d7472b8ee50f163c741b081f90a320e3c1c582930a86072419580470f35215e46d891b0bc2157c3a487b50eee1d7445f887f11d2228c42b48e9a6060b845a548bf8bc2157c3a487b51f0e22fc4748856917f401c45f48e9923617842af87770eba228a45fc357117d228e12888a291cf17bc11b927d03da339c7df48df8bc23e1c5d5855f806600d4332855e91bb03ec0b1401380263cf246cc0132219235e00991b891ab004c9ad48d380264c62467c013202d23260099266899f004c26746f980261be2460c013248922f60098f4e9177004c50348b98026478245bc01323d122d60098f3a9163004c90848af802630da456c013221522a60098fc0914b004c7cd48a18026418a44ec0132029226e0098c46912f004c7a8489580263e3a449c01318c51eae00987aa911b004c74547bb80261eea3cdc0130f35222e0098f32910b004c79b487d80263ba240ac0131dbd1d460098eec8e33004c748402d802600b203fc01300fd1c063588166854b04f43a8424b870a0e0c1258e6b10720bd432682cd059e3ff40ac82230b42165c9bb85eb054a463c0b142a58026018c0728d852189092e07d816507060e14009808d0046021c15285e70bd64ddc8638ffd1eca16340129227104246943be81510036443406385a3040641dc2de813310662d6416b824b0e3221f4380888318ca2052441c35713fd21f66b48e211c92380c09d8215100d1c061ed8423194233346618cb9186a32fc09d824d0e011c660ca8c7e854b008c07d82a3110601ac1658166854709a411c823702c5092e6fc887d1c22085434d82d70c3a22147fd91a11aba31e409d80d3063e1cc438c82a3054a09bc12591111b96334c139907b1bc1221670882150d360b5c30e8d1f1cd60bd409f82cd063e1cc411185970e3207c412382a52342034c63c487d802638446fc82d70bd21b548e88cd310fa39ac41c82f5059a0b3c0b18d850036021c86288838b2e4dda43ec0cd042a1a6c30e8ffb0b2e357409d831f0e621c6415182a504e6091c6f091cf1d3221e663c824b1b9521ce32a9317015d21c635792b690cf3b5c0db81a51a79219609e84b7084624623f2c4250372116c72c919a83870d940e145b5857616d22f1c5e326391f7607d87e4808b01143ee43c582b20f12178c15505e1218616590188e0300cc380481f8c1a207a408c5d3102104ce328813290b30fd458648538296072a427c5c917d52136867916a83fb0f640fe484b859601aa421c695274920f61bd8f2c8fef0dec3fb48398c7e3f4a419c63f1f890bf631f82fc85f318fc17c473389121cca417c2bb248520ae31f8a608cc318fc33045db84664af22aec5db0ab920a68f8816487fb17a41fe48278b924baa40fc3fb253520462e18f9e901f18fc924480b8d2e43da404c63f25cd201e01a9184900318fc86e47ff8c7e396a3fbc2331e551fce00983f7044e27b23f4c0fb1e2d1f960a88e77200e058a3f0c25b23f91f7606c8a80801b06e409c80f5097600348a847db8fb636d46db81bd19691f6e3ed8e45034a33923edc1a9034e335a2d9c6cf1cc20b1c86085b306691f5e1ab8eb48fab004c1db848d1dda3b7c050841a8f434b5c3fb911a8f3f122427881d28efb16ec2e0844e8ea7183c78082b30b86242238dc20d0e361e823a6c63d0c86137a399c04d009213c434884de8e4306940d08c9e8e2b11847ad844d241e425a385c6d508c617a41fd860d0aaa154c05791a5074a113c8c1911711cd1bee00986d5044e118c30683fb0f06112c8ef80e107d63a4432086550c9241a427e879709b9112608090ef1f31110e22484430bad0bee31f82fa829b0534097813509aa041233ec7b30892476a32ec0131cf911fe60880c3017e120c23f808f0c1e3d0a2d8c0130e650f167798514816b055437d82f0801b1b943a680b5001a0f12290c11b005201d403e81eb23fe4a3a243d217014e097c8bb442b8912) (ReplayFast.packedGroup 6 0x2f6e357925e97b322dc17c4bd7860e00225eac15520e92abe03e8aae97a701a4032851285f70b3417d4bd180ee01cc2894bc987ee16b4557c0790a2525169d4841692872abc20a47858f0a250c4a28c5119e5201e03e90a28287050c4034bc791722e8a5e2c5ef24b9240689a8900977b028405191c29777021c0604bb98ce2154424d85670ad52ede12b825f0bad2ec62de85cf04d1159e0aa8ebd0ace02d25d6d1c3014d2eae2e08fec975316ec9624ba787d20f4a5d2c3ef07752e8e0aa8f7a9743429c30c92dc973717c420c408f8046023c7db4b979aa2382c1848dd684c309848de47098b821c225c8c351129d2e3e016875107452e365c78b8d1a3a0b746e34b8f971a0b6c16c8d06971b370c68b82df1c1d2e261fb8f08970f130c14d8e92970b0fdc2d791f700f2299a557c3f3155d100622683e908012e06046845096eb056c110832e94cf0fa477348738c8221ca4e4c9c91c26357c1838de2939327246a983031a8d272618283091bb524f686c89c8927724f449d49958c8a2e024bac99506a225d22aac5c314cd0b562aa82d4807f010401f44018c2e1144226840107a110a62148e1a8477186411d493b96ea24ec65181b71a592e0e0cb81a1034636525bfc22714c12da68f8802c94ab27841cc9044807f010c01f8c9883d729540f589e08ce741ec5b4867290cf219c66b8db5033e35925b7c3f113c210720a0c13f028238925b6c63f0b76171c174856a96d30b3417e4b659b7a1b2436385bb0cf92cae06c8b2a927b24ec49e81a503423252523c86d148d2d8e0f4832105e90c6e183831a96c3087c11282f4969f35dc65a81ab1a792cbe02380dd00fd2cae0658cde961b0fdc28a49418bba197c4a04ab187e20e644f08589079d2abe5b28484952304ec6784a838d5e18448f888c0950308fc67e829694c316b49cb807e94b710348bf4a55809a0f9403f4a4181ee06bc8a4472f81ea04aa1d0c3a109510a9602082a4863f069c0cf8cee800f00d418f872f0e621c140038f0a947f09c413a8c8c9477134c09b4a358bd24d4239fc0350e7d281e0ac90728f130c843c44743884645f43a181fc93db18fc176865a939f37741068df2931b49cc05285ed22ed25be10c81fe8def1bdc18c4785928606243c249478d2e137a4a2c17902fa30e24a1cc5b16c524f66988d73033e32a249dc93b0362066c0d68c9692772dd40cc819719390026139800891f324dc47c8197033a327a49bc93711f22e1249bcca31a5a06e46ba400d87b6108400648799ca610942108cdc903b207463288788a4b34646498cfb19e2343409d8524926b0c949b54933875a00b213ec1fb0a3a0f0c13e492f8b4a0fac2be925c925b0654630492582f63412490c52b232d246e2a285431233055c07685b0922b08cc395c5510bde175a303cedb1dd516de24484ef094d10b607d904284fb02c43038f1b04fa1cac2db842c8027011c009480587b62012489c25903a307440f7490f8c8a19642504909872e0e9a482c5c70ba2113a480c5cd0b8a113a049c08d01260a6247fc56923ca45fa240c0ef0c5e0fd42404287839e0a1c02583f10ad23a6412a8815231523f60ac850e91f72b0418b8b4a91f306645c348f780f24ba20c1ccf71ae6060c62a48f5a4ae03c2423c2c7108d23c654182c9151123a60bb81711a011496183852491c714cc29886172475237e6958da511b705bc6db48cd937a230e0b08ae6906f20dc5a148bf917e30fc0bd8c56917f05fc0c88cf8916b184c22748ad86d62902453c04b043a01fa236c0e1071d119e236846700fd20de59789bc8fe31fc462e8dad031e34023f8c837030a1fc2444c325218e0bd41788ffc807b00f41b68888914727c41b9894a913f01dc03e82c08e0f1a4438348919b923194704488991122b1a447c1bb1a6922261b28af49103220451a837512e122061b8837312bd21ee42d8ab106ea2612437ca5b12c60dcc51f486d86ce25ba42dc36b06c60da44c8485793fa2c5a122c02500560912428caaf03f62952423c2c513e521061468c110bad1c2e51b837512e51bee37d870b25e520de9c38d1a905b0b340f848238392071c46c48178cb612841d280ae8ffb07c4190933e8fe334040c48c3c8fa70c5c33f86a08fa3088c11482fa856b11bc15a80b90efa18c21ded31b09490e761f8839d07791f3e112822104c51b8e03582cd03fd0ee620683b88b6703a412c84e9a2ee46ea093c0df22c902ce09e84e91ec200e2007c3510b65002e2a8866b0cb50026106800f0dc602cc004800b024d1f2645a92548f2f0dac820478987161e0e10f806a8d7f08f41bb82988bfb17f435f477b8f06458495345818b023a223bbc3b1022a00b23aec119004e07ba3a4c0ab015a0084817471f8bda1ac42eb878904860ebc016471d86be205a340c3791da519be0f287d50941157e336850105c71a343564057864e3ac202ac0e90901014e6278c83096e31fa028c0e70581000e490800300a22454492859d0cd6246c01a80af21a2014c471868d1d0219ac02a8fff0d5a1fc4189884700ae1e743c088910e3e0b8a02bc88f06de015a275c3c30a3a336a02bc88f10da0b1479440538d1a434435784f70a524aac3cb935680a324840018051122a014c28c88e300ae1fc428f890080af19ac27b86910d5a16742cf832d00ae01342af871880af))) (q (q (ReplayFast.packedGroup 6 0x1424209801f23e61e9c9e380250b3e49ba00fd0810446007c1364a33813e025c3469011070603940ac81cb26d62be243cc8791c9a394a503cc1d001127e64fc8be71a0927e60c38bde93eb08843d349c983ca15aa4a8c3f30a82427a4a2c0cf01b6330a004c9f5001124de14d80e90a8d131e1bc8fe2813f027c04b861d098e100e7dc8900813f3fac04b8fb9098e3d0404f83bd126e465a1dec617232a100406f80bd004a100c9b2409fa742025c7dc861d098e2f2404b809f070a1b243258fb90c7a131c30e83bd10e9027e04b84c7013e1874441cfb91791027e04f8883126f0de413349239a7a36dc0dc8cb49107027c1c7426782ce165204fc0971f722e9c7a084c70c3a465482383c509fe2e24849826706f22f8c04f8263255220744418e5310f214745c689e6813f098c2ee809e84cf18747dc85ad043a1b2c2dd85cb04ce269c57b8e5310f214744e48dcf13f115862b085a491f3034c06a8e0280db01b46d848f180520eea460c87915ed0d4e4a88353132520165b88de88a4b108440244c7812e20648088379098e18747a9852517c217242dd88c11cea281c4a248c18a82425a423c93711f2209e69a81a31b49149657c84c7812e14046098f530c3a20647dc85c90b76106c46088268153277440e884711e1025e04b80a901f6410c26380a902aa2e1c2928513242a2fd2292c49b1246149250bc3f3082928460aa8c0b0725283e419816693eb35a46f583071c41277640e8a11141e25444fa8a1704fa27723d2d2cf1b6114362cf856b05da3ec2141c2ed044641f2054c61d012e1e945198b8517a202a48e68bc90c222abc1fb90690d5e2f1c6018166815318743d28b8517921a4c3088f31155e40ac286852b17a2025c51980870d5e02a45ed82570e561014427802b05052f6e5c291a30f4a0fdc5fb8392970b187404b87a5146621cc5ed89010d262e148214bc78be220a25c2c3f70d5e00a483f8671170a01bc5e34bdb8f4a025c519861d10e6021c838807505ee40ac349867117b530560b28c03820e2ff61bc8fc697eb0fbc20a4a338f4a28cc9d04bc787ee47da263c4c702ce025a519c53d0789131e57e853d06f214ac04b84c7246628cc43389a694673cc47b48a331f0201d430c823d1f6d1e9604b87a50a762e1c5e380870d1a14045f286af0d4e497a5f3c18d1a3d2f7e0c98db0978f2f1c3d24b878f4a14ec5c39097178f140457c4b87812e44640b34b7f8196034461a4b71860e359a460c3b7276d124e7938492900f0b4401647a5812e1a3469f92c884fb0dbc13e40978c3a305404b852b0a7a14ec403815511821b045b883f70f4a24042898bdf082a2dfc357815507ee144c24e84970cb62e8c175839296e31abc2808be505e124966d58d3d060e369a460c097100e305446089249287126c9a549258c3a3cc4480c3f7179216b411191be91831abc346850124761714178423b9e6208ea403c0970a7a165209fc139027e355a3b0c94b06aa25ca04bc097163d149653d849b0829103e092872c813f20744a68949129e1d844a54097982a14c430b86af18721b0404b8bfd013e055453d849b093a299c5e38bdd203a105204fc09717fa0a6c60a853107f6185c357861d013e0fcc5c38515029e1494897840f10e62654492848d0215149604b83c50f09027e04b8807013e14943578bf52039149604f8097078a30e460a853107f6185c357861d1202113c533815b06f60e4c47b825723cd027e04b8c150a620fec30e8b85076e4a6204bcc390d82305429883fb0c2e1abc30e8525013e10d421e8a7908ca025c20788c1022a0f1c5dc849b0a0a2494033804b26c1249684e91771f7a08d45c748c18d5e141c1e391888cd319a45b843c78ed22f3204bc49b0a0e14143368943028a170c2f691891d7a02d404b82cd171e229c0339360813f126c28385050cda0fec30b86af082a2f745de85551eda45d48c48ebd016a113c166804d1cfe0f1c6038297013d14962838c150a62149423281cb0b2b2f9c2ca4525982a14c42928c468b2b24946bb43c780ea165460180a4813f1c642d4809f078e2302623ce810a0e14141fd86170f0a4584227804d180e1aac1c945258a0e30e460a853107f6185c20f81cb07063fac06380e501be113c73f8525187630fe6c9819518b130ee0bb817918f130e630e8f3125921a348524c378be209a2004ce031bd638846b48cdf019a04ec0044c2786120c1c70b4c259aca352c1818d5698470c940354b7f81ce2dfa610d161169d307e0d58d92982b305457c4c1d99be36840d58d68982b2bf427f85030a7a30549d18c17a2ae22349394c15872643cc9d19199169e269a609c50115f9303e14487b29817462417580b4980f039c00c4c03804a4d8a600cc011aee34f40d68db4980330046cb81a11a6930060cd8fa497fb01a4032851497ef14f484a4bed8332335a5a7cb4f17da32b40cf8d3497eb18742a9855127552fbe1118fb097db06640cb8ca097d716247444be98b2a01fa5f3c187031a05d467a4bc79202113c5e380b4970320cc5d1487da4661ca40b2887d17012f5e09d8bd68153021c0544be5a76a2f7204bc3ff012d02fe73380bf1df12f8e17a82f920f226525f0c1670f0902fe894884e811f023c05f4bdf9f5e0edc7d44bdd8b7a1734209482d905a0be2499c81512662e3a416c82d05e9) (ReplayFast.packedGroup 6 0x60c4748c5d02de30f269bcd9302ea36c2696c0231759346e70a8d63060e37925ebc0cd17ad31ae6c78d1b02ee31d21d0d3630e1a0e82138c27118d532666b881af1a6d1aa664c86a91b6534866828d73037634b268ec20f042a37525bfcb7f019232d268bc3eb22ce229a5d8cbb113da098a689c6410cae195440b4d0d80f601cc2414d07a4f23fd264fcd0719aa06b464f4915922a08cc74a459b8b36166403f433da1660cf4121810b00592e465c88da498233044316862723b9341e0d88cd4972334ac0bc8e3c8ec32e443b04c998d52326266accd51b2a06ac6b1487b86de21ea67accf503364e1267acd95034a32aa354ccf5170634cc0d48d308d4b1aa4352865a9a0b06bc0da8d3899ff35dc65a81b11b6933d60cd81971ac531de72281a11add2e461ad8b9087670c7c64843ad8aae20dc299840319ea14cc57e83ad0c7e48fc58f83b301f622a4046851119fd22a63a88fd700590ece31f84a31072242c25283b3076e0c8419188a90ea207c44468087186d0eb657e8cf50a6648fc58f83ad274203ec40a906f1a0a27ac63b4d058be23c4c83243ad885a021c67a923f163e2bf429984a3075a00b408086b1203a33fe3d489bc99fb08dc9af419f99aa358c0cf8db299eb20dc0b38533080531de6d7818b18ed33be07a932c99cf1f043b687c310ee198432c931e93d70d741af89ea940b0d7c1ab8a0499b70d5c1ae8a8e96872d045a18ae726162afa4e4c5ef139126760c58db0807b00f457a899d06e62ab265cc2e50e4b1c943594cb199620d6c7af4cb1951e0d544f5428384b60a0a657c0ef195d32960748ca5242d32be2438bb7194b3ef48444c999aea06b469d4c978c961282496c18d125932360749070990701dc9a74a4794120d6c549486f948e21ba63fcffd0c9a39aa1d1c3ed07ce0e8a637c35f13c931a62e1829698cf062c6d64c658bc243f2193c329064d015e02b8f8498c711e4239807e98c308d40164c5f88c6478c95385cb04ae49425fac5a117e9316e65981b71a752cb69858b2c98a317042e48630985f3654690817718f528fe5e2900b1a1d24de050893284eb42243184271947e24dc1388275185d24de49b8c30947f28fc0bb8c5104e209d46524c51995209cc6be4a3f947e342c1398c8e9893324c1398d0c988f18241fb85aa88ff038c23f4c398c1649425b4d0a91b0a04045b44c178c1e4b82609cca104e6352a605c15507de126c28b4a1787de285a601c047009a113219ad337066a08bc4a44bf78bd218c2193c32700fd1e5e731879697eb165c8fa88d897cf24ac140428b85161eca5f1c3051a312f860d98cb097bf21b41b8886e90bb21741388275197d2f6e0dd81bd19412f466918c7d02ee365a5e4cbc917a206b40d88ca097a332b40db8d349793335c6b281ab1b2d2f162df85d1082d2df61fd892a96e7248c5df81a716e5248e0cc819d16f91ea63d4892297732f0c0da8c0c971b316462781ad18f91ea63d49358970f04048214b8598be32ba436c36310d90ad630782b496e304e485a40a981ca02a247fc52b25111cbe09c872e90570544565471b844623fa1dcc3ed077104ce32581328c6f07b491a44cf804e133a021c0430e350db61b686368bff19ec41542538bfe094a00ac0d500291b7633186dc91931a5c4644aaf979e2f0c0ce8c2a94f7369c6a5819f197d28ce1ba836d10dd28462788b1e88ab171c2e884548dcf03b424142a1882a2bf205bc0cd016e1b9c15047098be21c2420d493784e631a2480cd2302f6365a460cd2b03223212441c04d005a1d441cc84a88e6f19c485f470f8e6e1c3c4794827a3324e448ba47bd8b76170c14a42ab94260a7c52f42a785560a9c03f4403880606040c68d74880736bc0ba8d9082d703ec88e82cb02d50a0e10f8282880347f49d043bd92c621b44b04283905a07da04fc02303aa1e9a04bce711f7a0d1a02ac3bd1aee34f40d78db6803f0a0c00f809700aa3d0420187bd0c92185c40c8fb90d5e458449b840107e629ec230809e8807015404b919706f2059c14193a2877b209c0cb819d1add0a0e02a809710323ee47a083bc80ab0a0c02a861d012e3ee446040558506015430e8097110502a68a090b080ab0154141861d012e100a02ac0970152240430e8a1107e60152480c0a9003e127424d8283012e3ee40aa861d159613fc480904b178a169246ec08711b9281e0c08df881530a0c04b8fb90c3a240404b8f41003e127424d82831f7218741fb8b890b4a424c5038bc50b761b143658379218e02a2508c54715f9281e1fb925d0b4927761aa827885070a0c04b8f530b8a16ec346801f1f721abc178861d0a0a2ee47464283812e3d4c357801f0d1a17141418a1102aa2b2c8c38c0b26d5143619283928507025c7a9801f0b8a1a3435782f1012e3d4c7ac85cb0b761abc00f868d0b8a09a47dc849b093a125c3d1865b0586143414189dc803f3fac00f48c187ee21d23d4c1a70346328204fd01d013d007e04b88c1003e165204fc7a9014d007e00f8097070a3ee4808809f0c3a0f144808159182e13fc57c401f812e007c7dc89518c3a424a460c4c702cd007e30e801f012e3ee448080971f723d0400f83bd174e465404f916101ca056483883f7114e2304503401f9466025c7a985c90b9616ec30e809f1032254480883830d1a03940ac81cb26d6)) (q (ReplayFast.packedGroup 6 0x12fc176908d04ca02245c74edf9db6060c01b89f516860b2c93e83490b960224652912717f53b6e5e081829db30aec8fe4ed782ce41bc7534ecfa642319c63a4ecd80d2019c83442fba0f60bec0ff4ec78c1622d2761c58711693ace8d285910e313ac662893328c4b18949b84e4b984a0c14737436986de0da45564d1d857e166a27ec3e309f933fe0108136982b03ec9d04bcf8ea212924facbc302ea2f3a01bce4b13ea195c2e78037069230542a98551239a01d403b85aa982b27d4952913b2785273e05783a524ae49945ee41a59a3a273a0cdccff034a066c65649f58182392c01b86b1203a27d472346e78c6249442f4925688131ac49328c8d046e4222060c0371c963ac48e78087182a00dc3588e4b1d623bcc8d080e51cc63b0c763901d1c9646848e785f11d66102401b80e51cc62b2c0ac814b1fce3bcc04386b1163e03043734ec788764222761c0371c963ac40728e6323421ac43ca91e30a693ace78785349d63392c5e0c42d13f12dae5b58bcd02e22f02748c027023d392e72f8e4b006e3a440a88ef102a20464169834921562bf2754c0eb05811c465d487109d2b3b8c299471184c62eac38881f2931f263c33f868513ad263e4c78679132110c630685d7086218c2748ce4b27452d6e04a816496ab2d6c5aa4e8b81da3a4a744c35d06be252a725ce6d030724b40c14db989462c7a613cde7184e3592488c07b00fa0cba1b5c91106d637aa4c0c8fb130122d675486308dcf16b42d786e70af61caa373c947116a14da21dc43b0dcd264e1ae835712e525761ab89928e17333c6ac81ab1b1d0dae1b5835d0e15256e31881f78c1216aa01bc03703ee0e1c13382251d1107de146803703ee1c5e0758aa483ef0e3401b8167070a165401b838502ce4e8c0278037070a059c38b917503ed1c5e01b83850552458438b40dd870a165201bc95b006e03740b38fdd0f09256e01b81531fb6037474844198c16183429a403781ba00dc20c81671c95106620c895b006e2bf4039812100ea1d747338c82883303744ad8afd08f217a4628841892b73a5406e8e5e929b01ec3ae4709929e25744a6930b12b500de57e80dd006e17c41c98bab01da106201bc70901ba00da3d5c63d1b7100de2f8839304d23f9c58881cb047208d401b8065163e1d4472c47099d16037474a807500e61eac09081191d3a009c24680fd0a6221c424f86710e113a2e14685330a6a03747454e9d8be211946944e9581ba2a94748c16727453a2e1c98ba904c62eac7f3815103963bc408c80df089e009c26881f31d1617bc2e9826890e721cc58f4e8d81ca4b924fac82b009e07da334c669137903760b380dd1056391a146c1671c8d03760b38595071e0e4c7c2815300421c5c06e9161051a27d41974717809e059c0fbcb4f137907460e8871703ed3a2e8ae82f304c53a260a9832e9d0b2ea45d5844e936725944d9837106d62612384c1f30e1139f6244917311ae1372350c67921aa1a82508c4f714212e0624e8b809cf31e7c58f4a91827e2a42692c031006a3492737c3091bb936ae6d5818d1c2139b69aa8e5f9cbe06540c98c409c8f391c0c0819319f5398e11b8fbc9cbf31e40c88d1e9c8f364c0bd8d1e972f391c5cb8d59060e377a72dc4891a2e3fbc26d4c819c7232040be8da09cb30edc33884a69ca7343408c4187830e36a26eac85d1bfa375413b8cc29c9b1a448ec84de9c97120c6f94bfb8b862fea724c821163d391e5cb830506063512712c121023e01cc8d5439b88120e6a68ac4c51745342668b8fd889d303a4274412d8d22013c383812c99d733ac68483091a29388624484de9c371ac4920913b04c1124624882d30215209e20a9271104e49ea68bc63d0c8613725dec415102a2ef2680cd7302f63402260c4c9098131be2118b068873038c21c4be99a2e160c17b448386ba31ba21cc439090513f61ee83e11c8d13ee27e84fb00fd0d662c98be8869f0d3c1ac89f2813f073c04f4e1589124c3c94f4e1387c6132a096c121023e4144096448387ce120a021c0cd0085346668c8d8d02ee31ca6f9cdf31b25383e0a88f7a806f17c401b4df39876347a6edcba71bb51f4e33187d29b87370c5754c6f86ae31ba6f5c35d06ae28da4f8c35f06ba27c228dcb130a362cca62ecd7302fe3172055c0ab269a02b26f2c0230042357c08f4de3a262150a6e8cb371ba229aa6edcf3507a9279e1ae835f13cd34ae0c28d2a9bb311d42f484189baf183c9684dd19dd62af2337c66d0a02399c1db866e93d30d7c1ae89e89b9f185414c4dc985724e2a6e3d3a1223a4e8a566cacd164d370e9858ac09b7b31f40c88d229b73192c2534dad8cbe1a724a0c88d0a191a7e7338fb503ca1f5233dc679255d15d62c8807e8ae73a941e94459803e15121e0c5dd0cbe19ec9bf89410f6e1ed476587730eda15d42b9861f0d3e1a7410683c108b2051c2654d958d1e24d26bec7bf0d9e29223eac5f10fa92a361ab8a8c8f1b1e349494d5f8bda357a6b8ce770fe135a632686ac9ac7122c7eb4d5f876e19c492c4d53819e47e482e4d479c76357425a8e3c84a70f0c1294d138c92344a6a0d3b70b521c641fa844c9a7f02b40528ca524ee17a40458412988f311c3184a6782aa299a5c0c6b1170134ee32e8392933b183c474c2ad24a11e5e1b587971cbd060e4ce8c7882df) (ReplayFast.packedGroup 6 0x2d2a0d0cc550342310a5e5c52b0a91248e7cc87a890e70aec1c947fd90e6248c5e5462584021ff2148cf050522210202dc05b0c49030602d80c089d3016c27441d180b607425eac05b253900ee02d803a8863016c21844c180b613025c0c05b17012f3602d8d14978f016c7074bb780b63dea5d9c05b1a7d2ebe02d8c1093db016c4f64ba380b6317a5cec05b195d2e0e02d8bb696ff016c6524a3f80b628fa5bbc05b25992da602d8b6884eb016c13a4b7380b649d25b6c05b178d283e02d8a0e94ab016c52a4b6580b62d92130c05b04c1159e02d856696d7016c5b64b5f80b62e8a541c05b1505263602d898c9503016c540484180b62102143c05b050d222602d88888b67016c2d9471f80b61c7a0a6c05b029919f602d867c890f016c243444380b6110a12ac05b04a911fe02d847e90e3016c438413380b604ca05ac05b01690bc602d82f096bb016c75b442f80b610ba5aac05b26ad2cb602d8d0e89af016c26b48cf80b6233a04ec05b0139133e02d84ce9613016c8f84ac980b648e2147c05b051d2aee02d91e29067016c4194ab180b645da219c05b08650a0602d8280954f016c8c44a9180b641fa174c05b05d1299e02d91869467016c818410580b60412400c05b1001275e02d901c939f016c85c499180b6416a229c05b08a50bce02d82f29313016c84447ad80b61eb24a0c05b1d7912fe02d84be91bf016c750482980b620a22ebc05b0bad196e02d865a91ab1774998487396e62eba435c5570f912196190832311791d9e3b38b4a905f07ec53d463586ae0d7c50543b1876207c2319d253105e18248d644df80b6149c3488821029a2ac426f436d824a07ec6a2433786ae0db43198635066d18e61b99108878f18e41e34859859209f2413ccc5197a0c1c64e480f86be203a40bc231045a253a407c357129d1ff6584851f13591f9628888668f93045c0ae477586e6290a3b4c98b06e2259a3b3cdc316991d260928d5c825b404c09646a580b6054c7d086a487670ecc62247438f66016c0708be68e471a144c446e795762cb456c466f811a42da334c6b51465195e5a78c0f1801195664c819d034634ba290c6a90a4234845c18d308c9f260c4eb8317132119260d48d208c83216c4c241b18c8206c40da81a9037a328a0d8c64119ea35d40d88cb28c8319043248be11ae519260ce81a71951190667a8db28b9b19146b4419b86c2066a2e2c461104d169e2f8866e8ae7169c2b945bd82be327a200c07d0801155e978880e887714fc21d455381463a722a8c313152114860ce8d04897b02645bf40af827602ba1cdc08b073502fe7b680be880712b48ea407980f21482200c0670f9107d63fe81f4878f1a1c25e431b81aa1f92152c0cf10c905161ee82a4828717b446a40b388021652057c20f0635016e05780b300b6155c58840b38c9e344c58f80af816602bc1d28bdd08ea100a059c6410166016c2a083c680b702cc7668bcd015e0e940a1814500b621ac3b4405b80b621ca0a1cafd00b72f342e280b30aa615442d285bd0b9a4f147928b5f274e08243ba805b015e30640a18bf88b8b02cc2e683c78b8a15442de8553278a0f1a320c64f1a262be22e7c46b0a7117362a5864f1a263b24201455781664ef2201c0b325490f1e31885a483c301940f042958d0e2b22105c4d3026902ce05982950416056477885568417060c1058295078e21ac201873317a9100e1e38657080614343f08c228807082c05985c5228617342018f53106d173610585570166013c298843d0cd1155e05980af074a2f7457e4485844601aa231c4b70e850a560598556841721cc059c0af074a17342de80b30416140420d8af88417082c23186490c9e19046898ee712361ab2105c0b3015e0e942e685bd083619543b38af8816702bc1d285cd01661404285820b0236008414a80e50a822eb214ac0b30a02142c105846317aa3b9c8288509052a2f940748941145d0a565c59199108e26c2105c0b3052a082c23185090a16151c64687290df2301c0b389cf0b8a173432b85bd0fa2386a14ac0b30a0202bc1d2854114cd082e23188df08c6140427b80af074a17142de8f5304162be41008e69160d02ce0598087015e0e942e6881701ca468442c8bac8167118c34d86490b8a19542e785bd0c821ab4114881701ca055c38c84d9070e1c8c7fe8383209244ec14a8b5d04ca45844f393c717fe2ecc5ce8b7707ae03dc0d580b288c7118c373848516d51b9e55380af074a2d5437385010a7641445ea8bdd0e912d5605783a50caa1d9c373853b14cf2f7457c46e794ce118c3734749a4fa1d22553c16714cf118c1e348178c92171432785510aa61904689854b0d5a0fd45538f8d25a22be2373c6490b8a15442a986410a961ab41fa8aa7191a4b447c644858c9e2d5424285011a251216324864117aa11ce93f86ac88c714f43208649015e0e9429f8bdd0caa195c327881715f110260348063090900ee0c18edf0c161abc01d80e71d6e17a499e403b80763b7c3058bf715f900ee58f80371dbe1abc3058183194a03a475b840d1f9a4224119847308c602842f58fbb0076165431f81150a623e9c4648a6700ce16aa01dc0370c1600ec204860b1db21b9a01dc0870c161abc46e929100761f8437392651b9a16ca773c01d00ca046a533c0371f76045431f8a671816))))) (q (q (q (q (ReplayFast.packedGroup 6 0x3a8c1bc837b070216345748e870d1a318415e82bf0d5e077c2d080dd1ff606740d38eff1c9a24e402d83ce81bb0afc03787e30702236434686ad070a1fe4037837906f6163457483610246091428880dc848b0a7477f836d048a25ca1b6c2c50e5a2942122ca37201e2a2a0efc4fb1fd606740d3ca8f034e0d6c50041a79b82069c0ef89db06da280a0d3c85115c604946a2419d929e267c4b9876110d101be1bd8379070a01bc0ce8ae9048a069a1d4cffb169d09167dc803b0d26182c7dc844704161fea11ac6930c161abc2c2884f0b1e0f3402dc24500b5069e1bc89a3033a2ba4349806f057a0afc15d860b07020dec0d382190b0a161c38c882d022e265a0d3c9730ec220920cec06f05760dec1bc856d1d0e06744b181fb101e37820cec06f057e0dec1bc8385046a4ce40ce8a4f024a069c4918feb0a89069e1bd8379149e15b41c2852b0416292c32b83c31b0a0f546b3419d846a15b4743806f0c161f8c1c0837b06f20e1435781fb033a14ac3d981a715d908d62b68e8700de0aec1bd8379046a296450581fb06be378211ac2350ada3a1c03782bb07020dec1bc838514a607ec3008ddd062e0ea41168c5f0e263b4412843a99406279409285571a9508d603783850076435a0d3c56d1d0e0aec1c0838503f6377465b8cbf14f60c5c0588ffb16d22a2c2f3801680df0e041bd8379070a0a74371806f1d0e2ba411a84170d1206740fd8a5914ae17742fa86210f2215143b683a8833b369c6f8819d034e36044dd8cbe882f0a745798b4114a609562ee878c846b01bc1bd8235113e21d211ac37900de0e141bd83810dc647b411a85290a56152c00f8858846b0e141bc837b07021f8c371806f1d0e1b0c3578255046a19f42f785a4846b2ba411a813500f621d212acae90d5e3bfc3d98255046b08d453d42558f662ba42d285ef16d232dc11ac1fb14a5082e7fd8529105d047e21a91d680df0e141bc837b07021b8c40086930c223ee4223811f113e23dc11a86930c223ee42c2820b169e01bc65887a480df3614294806e846b08d497f411f844e0e141bc837b07021b8c34986111f72111c15c811f0bde4a2c38c9223046b009c09790a9169d047e1c2837906f60e0437188010d2618447dc84470d5e20d408f8be907d6486411a8255082e2e0c5588441073e101220bcfb9082e3fec51d81010f09105e3d290c914f60c1c6a182d9151109561f586af04aa3a6c2948ace846b089c15c871907d61a4c3088fb90fc60e041c286af046a105c12a81e51d56205426984c305e6057220bc6930c221f8c1bc86af250e09ac20b856507322cb45fc894101b908d63578b8304b63aac7338529163d047e1bd82b90d26184435792230b0a009c11a907b04d6047c03d8b7316da046406e411f86f641ec11a826b0d5e0ae490c8b73004e399c5b6811f01b920d630886af07ea486c33a922303ca08d4274826a8ceb0ae43088fb90d5e10d4749937d0a523aac7d78b8304aa19d2400c6930c223ee422386af0c7e08642c283eb2432221c17a880100d63fec16689250bde20d2492c88705ea3fec34982190c22089c7dc844700a21e948648a7b124a0c1c0c48c4e906b15ac1cc8834910f086434986110b0a0fac90c82271f72111c0f692a10ac601449d0863f0d261abc4f689411ff63c9c41aca83169d1b8e4d189a10cbe20d43c8878f265e1b3c4b9937f043227e47fd818d1249086610c86e2906b0a744b185dd24d91e363c692d8905f14442ca47fb82ce2d3a223c7b301c202f4223802322451f8e1bd8379070a0124023804b272e1fec57488350fc620bc44347fb86ae0dec1c2829d1912011c02487fb0f4a1f62644c7df00920e1402387a48ff74e5c023804904f21e943fd4c6190c63e5c44243a989ca36b20fec3db075207f262fc38d07260d847b348c580922312621c6910a6530b625c84af1ad912c672784b11acd04de08281369853007c7ff4c19a08e152a607c37911c643b2537c5e5256929ae348866d0912196a343c8bd110a18c2188c2310d0e07ec1884a5585de046c014928093bf31cc0be8d8c8dc741ec3714873864a21ca4eac85d1bf923fe1c388668d671794359487b90f621bc4ea4715832a063461645d982a2052c684455d88c24c541fd846111fe105438a8f6f17fe2e6c80d85d914aa146453a8a6f14e229ac4ef86650bee1a0c3aa90fd0aba1f0a52ac46111fe10542a18f7908a2126c8888e468e2b14ac9b390d31dfe1c32228cf6f08c20fec38a845124123a942e385cb14aa49c247fd16111fe2ffc6078a70982310b41a44c0f9486259c53a8d7d0c712ffe1fd8dd907f617a47888f2501ce472c28181c70e052fe611c8c6095df2bbc6818c8b036633ca577caef1922066467c4aef834e0674644485f90be2bba5fbcbfb052d2f2e9cd920d1eb52c5e10d861a93770e3445583929247248c02a486f90de2d3243dc86f10f626ea4d2c51d162521ee28f89c290b32bac5998b1316922164538486f8a3e2cca354ce451b6a068c6b2464990de216c43d89a48a431aa432485208c4b189458b48df8bd6237a3bac46b179516662f385871e4a166445847698ed20dd43ba49b38cd226ca5f3c46b08fa11ec2408d3a94c730a41f391d71a4e4aaa2fdc5f90bf6298a5f2c67f20652f86348889b10652f768f78392959b2b3456a46e78dce) (ReplayFast.packedGroup 6 0x105e1fe8da8880b10d47d742dd85ba31b21fec18d1bf10e767fd8d1085bb275c661410f81ea421c16e810e86db10b416a8d1086b7281c6c3433582ca059c0838fc685ab064c6fc42c384521c6213cccd919be0f7c484426b84d6332c70f84231c3909ae1358cc708423322135c425085109563628624846b07240e3807e845b18bc2a5419980b6165c34884f700320c74336936b091206644f084df08550666244866d0d2213dc352881280b72be400cc01900b611d418e81990d221a8c11a822d0a721522116c22d104508d62f483fb0c1a1b545588b83224d08b600c81990d221a8c23a8f110a72150a0ccc23503320954244822c84ab066423a854b046a016c23a858d063a039412a852704d649c42aa92d105762eca135c5970afa2fd41ce814b0ef1095611a8199118a208a11ac5e908ea16340cc85430f260c7411a8ba3103d08d623a81990a86006429c422d863a19b49b586a50949066602d85a30b42142c27b8019033246bc60386d50a724bf20ccc01900b6168c2d0850b165e13dc23a8f110a722394026887881bb01245a7405b88ea3764628805b00df1a3400b8b9480b711d402d85010a8617a4694806f0e6614e2037c05b0a02208c381405b8b2e0ff200cc68d0c162e54968801781ba26c406e805b002e0e041bd8379070a0a741b0806f03323ee400c822d04d608d4410825484d73ee414e906b04ab1d8413542359f720a7447b889f026a0f4c161855f0a8a0cd43b0801f04f225aa116c01903320dec03787b301ba016c3f18381070a0a7415d82b9045a0b5411a835b05c6095216ac5450a0613fc44642358c7a1b142f986710cda0b52116c2b705720aec00c81991f7201bc06e805b07020de41c2829d104208b43d885f3046a19c416ac9cd12f624f45a0423589121a5435782d509ae0f3c2be807b0b6e3fec73e401983323ee403780dd00b6005c1c0837b06f21abc00c8695104228cc167823505720adc13d834d825e39f213dc63f09e6045c70a4235853a0d8411a401984f606647dc80dd00b6005c3f1838106f60e1414e83610032151400f850309fe25ac4e8888d0699006614e82c30572006412acfb9168227344b4825513950d6e7dc801f27522e9c43c89ae80331a344318f9700310d364ee895885873ee44e6896912aa177c4e5427b83323ee406e805b002e0dec1bc829d06c20aec8358235901e09aa0ccc7e307020e14360827b18c20664294803a833308d413d87e300de14c415e8381070a066443588bd0a9508d613d86c10fc60e0463082bb0d8601bc06e805b002e0dec1bc8385053a0d843b0834d04d60aec63082c30d5e08d497f827f0056008c2eb853103321c0c202434d8c5609ea19ac2c91372274c4ab897f0d160c5c3319027069a35445f98e0d0e7212e47a5427b80de03743f1837b070a09ec19a89c306b60db4298440f997e0c1c650436d803e0fd42a5435b803e223429891ef0a950cd606e8529137909ee360838110c609ec16184f30c7e045c7ec42c38a5200da13dc37b0d820e0443186c300de03741bc83851386007c4358037003e23dc2a58fd50be2099c357811316ee4e8c12b84e884d70b2419a8f2f0f7209ac13c89d3273e255a135c96d273e2522037c7e3070a01bc13581990ee909ae03787e307020374135838500761abc37d89a880df03744e1838500de03744de426b9dfe1a342af866d18c20b8c00f89cc848b41ac59f422d8a524c320e1cab10149069e7fd85948333140c27f888482bb02c40e140dd802e0d5c1bd8379070a057477f87b31b62334c0cc80dc82bb0dec1c28db102ba22ac6c981971aba038467f80bc82bb36c49258d930a221e9206ec1671b25016e00b837b070a037415d8abf00b61ecc4c58a4313f6057455b40dd957e2b0406e87e3034e007c27c852909ea3ee445841df820a3b520d3c37b070a2b0403780dd06f2151436186c10a52152c0d386af23de04dc4c582b70cae18a459641a7870a152c22b8ac100de177400b837b053a0d8431f81a70ce217ec311878f001e2a6a0d3c0dd070a486c2a540dd8fc60e041bd83850d5e1a3406e8ac1157e01bc10585450d5a152c0ef86c30cd6089c24084710be216a433a841d20f609fc4c4826a81bb1a3415d82bf057a318406e8b1e82bb0d54829406f9dfe14ac22c401786f2005c555405b88d614ac2a3401787020dec1bc838500de016c00b815d11ee069c86887b303be13dc105813515ca268452b8a0915262b4c092835b1935077e5ee854a834f077c3d9822d034e208456b422d9342295c5048a9325c62b4a0efceff03bd069e34681a6841713dc00f415d802e016c037868d0fc60e041bd8379070a0ae415b822d0f364dac35687bb0cd622bc1fa87470a8a082c33a815d1d22488a116ce4903bf1a3457981a7803e1ab40cec66d163d005e02d806f0fc60de47ff8227002e0ae427d879b0339005e03783810d1a3ffc02d8379002e4dac809801f15b1005e03783811ffe016c1bd88f706f20e1414e836103be0be400b82c30b122ba40d3801f1342295c2078ae4834f3bfc0d3825114a5069e3c386d314a607ec0d341df8d1a3ffc357819d1042299a0d3c60104f6317c1168817016227fa0cec01f15e5016e03787e307020dec1c282bb057e0af42cb80dd00b63ffc416815511b103765ee87ba80b70aec3f1806f0b2e)) (q (ReplayFast.packedGroup 6 0x58e022801f02c5116602480470f520194031804d008e072c2a0844d10f2231a223c729108d058e486885508fe23aa025c1b71a650116266804500322342022c44709721fd41c2804b070606940088047009a13340b1853f18a24ccc3a9853d1092011c02280cd009a012c02480b1182609cc3e68de9028a37ba0b1c4470972133422c85410ea6139402680471ed60d840b1887911de23b441d86791b5a415c33d445980c61fd4266804d0036011c02484db08b211d405392a906ae0d7c25888b319fa206a258c04d0092014e0ca805288b3013426680471ed6058c026804909b6011c43c88ef11c2283424c4447899a12e402680470092116426f853d0a7e111c26887ef008a12c413b84e889a3111c26684b909be14fc29e84d106ea01340238049008a13a67218e411aca0a9471f44478972134422c8447038a011c02487d9108a2f240af87c51061137e26884590972111c266804d008e3dac50684e91d8a20ec26f884489d3134422c804d099a011c7b58a0d09721fbc3f384df8932465443c44d182c624a222cc0630972019422384cd02c6013400e801b008e01240338069008a1344293853f02ca2f243ec87e710061f7c1b8845889a3133425c804d008e012426d8f6b0a8221e447244cd8972019403181ca897b02d417c44b98e5212e225dc699106512e606e87f4887b1a445088ffc82c7019403180470092058c21e81cb0e522d3a21ec9bd02c71fd400d801d02ca011c0248b4f272e058c305806700d214fc29e843d0d821f8c1c188b525a24da457c416382c63b0430587e325a223420b1c06500c6072c023804902c6211c4de4163803a006c8878162896b182c2eb44b1809a012c0248d4b1bd212dc6f74499809a012472a938f1ca1122e61684b088ff02c4026804709d5116e02680490a52481a22cce41084638fa22ac60f17ed112e058836f104d111e0258047258d11164d9864888873a5429a4441808e01240228d6f0356369221ec04700921ca45e4414f89da2312083c72901bb011c06e40e1820e201c0b140b98cf23e7436c40138d2e184c7719295043a0fdc00984f9087a119c03f8f6b08960384628401387ee3b8c10e86970c264a542209309029e01fc009844d0172202a009c4412612053c221921f0d2e184c94a83f71dc6087403f846f002640ac22a867103bd110e3098ee3043a1104984814f0d4e110c009845503bd110e22585d116a911062448b1e887b0fdc771821d0d2e184c94a84f721d63d6c27c902b08ce01fc225844d233a170405c880b20f6190c2b5443987f610e2204c047009a300c9cc8408887317c42eb442b8bda4972214cfcd1eea0c8472e441d8d5e18641bd87f704660aa42ed84431742099220bc4db1a2e12249888fa6869b01dc03d807d06990ff6334864887b736d45f68d9687ab037c55243ab9ab6065c6d7439f908e3fec57741859aea36440c2818919f2315c7fd89d7108d077e0ef84cd1fd509e6278801e83c30b2c61140d382963fec09782cf05f102be2a58547097e468a04dc63d192d01166698045031a32d2022c045199a012c65f804919420e1c1c1801119ae0a4c42e8a7c808b02bc04d8c9300923284022804b081e1cbc09d8cbf041e1bda04dc39f015e012c024840f197e083c650804d19ba006c0028c35005e3b9c0f0827926da034c008838519a605f404d8cad066a203213cc02f015e012c024840f197e083c650813b000a12f436d41e187b20f7466c849b19c502be0578278808b01140f0827999260b6c66941e1808a02be16b81e0808b0124650804d19ba12ec67284b719c612b4025840f197e083c09d806500d200143e583ab19be0f6c02287310dda02bc34d8bd30a2a14f45b88cb519262cac24d86d70e0a09e2022c04d19ba337c0258049081e1f2c65084bb19ca12dc6718cbf041e04ec0228cb50a7a22621d5c04b0092103c650804d19ba12ec67284b719c614ec44c439f885a334c0c08cac873b275c9d142d5887a48a41bd8534802337e41fe8da900220b54688882b032a31b21b6c57b088a426a1adc4970cb50186042840708722b2403042dd887a11fa0eec26317522eac48a4101953a147c55140118022353c080839c830f0fd4453410182f6361c0c380111a9e02ee0808fd08023004420b4081804a0e7c5d6401186b6077405d82dd198602046ff80111c06489c83b84991c0e150c1528e011f5e134420e40bb8022380c16e8945198602046ff8041083e02ec68890771c0e10b4394813d07c631b401782a524d6380410483e504690b76888808d0fba34445f889d70b71020604081dd9a2202ee0c8836d18d902060088e03074a01040a8922701f64d5431f80bb1c1214f48508e071f4e10b40b39233091604f478b8c6d198625141528e010102107c1ea90f50a7102061ef803508b649ac3ad875904121d1436f83ab010215640ee824703e236fa05dc0111c060f7c3f48cc3128a06e421286e0802314fc2a08e091c0e04f425a84291bfe0f8416e8d1101764cb40089132885310a4688817b1b0e10ac2dc442986b610a40768151073201342a0853f17e24d5448d840b0eae10dc58488b700d510ae20691a0885314fc70485411c0e38041ee82dd1a2202ec09184db096a26d205dc1b9035e330c6c3911123a202ec3ee42dd896a2fc467781b903220b7220eca0f26a9) (ReplayFast.packedGroup 6 0x1a5458f848914da3f3c01b883315cd0f1e1e38b410b0f3a0453643c786ae26f432f937f157e1ebc7398eb4878743c435942a7854e08cc2f88c3704ca028c0f4806484fb09f4092851d07860f1a285c6ad0446142c11a814f07251386192850126d6365463f90c70136045c9db822308b507de00c81f725a1124e828914b0a95116622c813688a31464228862488b33fac7fd9098886b1234169865a820304044bc441d894a213425143f9a0861fc218bc3b30617064c5c242539e2a3402117c22f0c861162117c61326f508ae68b84350e99082e1fa9252823b250408e40b1816228020fcc58f0c1215d403a8622816327dc9858a22801f2c7c55c800f016208ac51085e500362b5411783551e4626c2058c00f045602c4592801b15aa0d5c9bf87af1ce61f5c4d840b181622ca49a18af8801f006c0078ad5059202c45948e8121a2404c7ff8a6513622c1c58e820b04fa2c942c68b228163006c56a8b1f1572003c5669013163a26c42ab8167024a0d5c0b08d2e812717ec5fd401b81260b2c00d8e6b15722e2c1298a2106be2c7c80989b10e922c7200dc0b11652006c5328ab906e22c9c115867b04a61efc51086cf172502c6049801b14ca0de47e48ea703f22ae4510934516460d7c0fd8ddf06de26c2049ca9b06ba024c594923f06162c9c1bc89b11536006c5328ab9062e0dbc70593051fea333c0588b0712422c7a185c3791362006c53291190c2e184481e8b071f022c8c1038ab9016207ec65d409393622a6c00d8a650c0a0dd41ae866704a628842f280931f65094e20e8af881271a1455c401b80363f84594401b93622ae41b98093164a401c1bb8efd1f062a6c76e801b010e02340eb866713d24bb2049c09305a63e0a049c60f06ee3bf4159809302c907e680382cb0c7e1ac41bc86931d1e3fdc27c8a910925003e54d866715aa0d440078b290d0a2b341b38b1f255a2c940cc81f914ca29743cb41f983320d9c3428a9b0b2e2c8452e81f9205228820fcc2b30c1e066458e831d0bd623a45648f250b1a115c1fc8b0704a62c8a007ca9b06a213840078a65204a1cec7978ecb0f72472459282511646161c9ce400f8cce0d441648e81164e19fc18b800f0e4e0c2c0fc883d144229bc4d844e186ca26c220ecb1f0c662ca47e48633165217c455c8a9b058a26c427083791242107458e8b071e62299413e8b228c672ae43508a9b0cce0d744d8837325da2c9415d8475003218cc628883e8d431a848038a648d4349f440481e911ce2c843328fc306c2181436180fb107239ec189838306462c9c26893810d411b0e93e8edd1012078c47385f100d20594043928289c314a427040138796004a351c5cb0b86038c3d6469f86ee401c154807113ae077234cc23724fa242c216911e8d134c0c3bd456d8a021a3c2c9856d26d51a1e34880e08ceb18fc6734669802e18c2070c4890cda2084352879e8037006c070466380361a7a11ac01b0469197600d88608caf006c5f3464380362fe2315c01b17c1166600d85988c53006c432462380361a1a310c01b1a3917ee00d89188beb006c5e7435980360d622f9c01b1779169e00d85a68aeb006c2ba433d80360cf22cdc01b0b35177e00d88a880af006c02b45db803624da193c01b064d0eb600d83ac8ba3006c63142a780360a9a2e0c01b17b116e600d8c068b6f006c5c745b5803624ca233c01b08cd16c600d88228afb006c3bb454d803615322b6c01b10fd15ae00d871e8acb006c3ea4559803646ba2aac01b0fe5152600d85b089c7006c27144fb8036236227cc01b220d13ae00d85b48287006c0a144e98036234a26fc01b119d134600d86f8899b006c45e44b9803622e2258c01b22e109b600d826c8933006c457447f8036229222dc01b1e19116600d88a0888f006c44e44418036226a204c01b112d0f0600d889482c7006c449414f80362232083c01b0f35037600d888a80ff006c442406980362052033c01b0ea100b600d802c80cb006c03f406380361972026ca911dad012673190aa808f175422740458a6a136a00ec5f90781006e3fa872900ca018c00d81cb01b9006e083801d003601147738162808b011c0a7853d008a0134024806700d2102429c84890e66251c2d644098812053c031806514fe240a204c047029e018c0328045003a019c03484ad0a72102408c935d14c1102600d801d02c705947234047829e149c295853f008e01343be89030a320114032806300ce01a448f89290eaa23443e18e691ede21dc1d289170cca474a0a7c063009a006c024814f09b611042048bcb02c6232a204c06500c6011c02481cb088d058e0b18441009a018c00d840917962342204c441009a01240a784db008a1024483851f126111060268049029e136c22089030a3a2392220c01b003a059422041638932053e22c804500ca018c026801d0036011c024806700d2059442381cb1796053c9cb8f41123a058c22d8a60829f013400d845900c601940248047003a059442381cb179615040a7847f13fa24a223fcee7008e006c00e8165009a12c46cd8d9f18de32aa0a7c04d0036116403180650092011c00e8165108e072c5e58541029e215c23f8da509630134023817b0e6a239223fc06900ca018c03384590092011c42381cb0a8211fc9e38501008a007408c8a730b5d11fe20a849b117d))) (q (q (ReplayFast.packedGroup 6 0x17e1408d5d008238ec09e83e3054a38dc79a83d1079a107c106926a80b3102c22b801502a20a0402c8d470a8626dc0e580df25510166205842d18f238f407d922726aa0a046ae849b1c6a0f7c18d8cd301be19ba00ac40b00b2005402f93550762489a02fcd9300b238d400a8e3b07c203cc21b401580b238d406c84c31c6e0e5c02f849d180a12fc26284ed050235745e6856705d6372c708813b0426102c1408d5d00822c3c4158e39002a31e206cc05f09da102c06c83a719a5036602f80591c6a13b406c8d9302e638e41ef8e3d093a12b41408d5d180a109418d874b18f238dc043816a81b3017c71e82811aba06bc27689bc80bf016471a84ad08160a046ae92271b2603641f483f31c6e38e41ec8e3d035e017c8e040d9980a0bc420592271b26016471a84ad02a20a046ae84c5099205bc71e8e370a8206bc1cb8e390a4a017e21087410ede148a02cc4ad08160a046ae805f02e2364c07b80d90a8214f471c8e3d035e047c2648e370842148c3b787710de61d3c09480592319047e02f8c0509360bc206ccc050816017c24d83ef02a20f3a02fc0d90502017c26d840b105631e40bf8d93244e1c1c20b83cb15fa0edc95385a481b30a0402f84db07ca0e642058c0501b231e40728543081a0ee48d9904b20ce0eec20b8023004217bc26f842e81b303640bf8d9281b3102c0a8828100be136c2a180ed26aa489c20b8ef708c207ac2fd90c680bf0a046ae8e3b027a12b42058041023e31e4017805f0a7e38e406a8e1301b20e1c008817f0422364c2ad8dca80bf047c63c84ad00be26f20b9ca790815017e71d82811aba05cc6c981ab035a334c02f8e3282e700bc1408d5d027a102c0209355161e38e438b80d51c26004406c821105de372a02fc40b02e600bc1408d5d027a0104273838507061d7c16a88f901b2017a0b9cc0507ae0f8c0b98e38886f05fc63c411f9c76047c079c437095a0a046ae86e9265a364c0799042886f0a046ae8c0513ae334c2168c1e823f102c072815107ae0f8c1ee81d700ca38e471b811f0a7e1644897420d841a160c6f0440b8816060a202c4051c69102e2168d3687b3301426282f0879f05bc178416b82d61302068c1d500c9032e06880cb18f10a067fd828113f10f1e61d8d9285030a040af8286876318fc7d343a781be2c42143cffb1c8d0a0605d8d9281b3384410982871b95035e5c393a08197301406c80d7019638e46fc8cd3233245d42f8840704ae10cc1409152869b01a494c42879c22301410782151bc237e4143802906990dd61f4853d098623f21b4c2cf00d50d369949081050e0b3c08a82f885bb158c9bb41d787ba0f8471b83991c690756190933f00d506c61cb83d9074d06761fa846500c901ce03981171bca02920cbc5ed0ce20edc89083fb08363c3c51a80e9014a0fd49e380230b5a141c94b8117094500ae01583b0831310348cc41738a7e0b720b8c49b244d05be28786910a2d04be1cc8437081646a42c181d5127e175a070c22708b5026604c932118cd00f6070816f007a20ac62a81951b1d00f60b88173137a04bc0c489d7059a00f4471418981c233dc0c88c5482e305cc0b789bd025e06720b7c0e102de3fec129416f937a35cc097893b13ae062c62a40e1937a03840c4816f1ff636d40cb8171189503860c48173137a04bc070819d829606745aa40e181c2037c55281b1187a05e463541b182fa31aa0c4c189137a04bc4eb8fe71de612c40a58bc8831326f409789d704a63fec415893a82e726f40d8803703ae3fdc2ab818902c22b8455681251ab205f40bc8173189633b44158d38831326f40978d8f069a275c62a8189031e35cc1ea8cf6869b06c401b81d70aae03820d8c9bd069a0da41ba81b11fce3bcc0a584b1185e365c0d98c8f02ef05dc618412f8d6204ba1bac9bd069a0dd40b78fe71de6052c8db8fd086eb275c35888cd17690da6166837506d230244eb8c2e86eb2ed44eb8bd086d306bc6768b9f02ee275c625434d9ff6148455280df059b335413dc27b036606bc64e427b995206e469841d796822c7c4de8519006e09ec7fd811518023fec0628ff7137a1c5c4158aa501be1c2c502835703ae2eac8e2826303da2ea457a8af105da078c46490390bfe2ba213dc0370c7e2c7c244803d0b2a037c58884a4807b00f42ca414d8cda0534410426f84de0dcc1b78a7684df29141ba8ac6807b2c7c01e8ef31fce031433680e109a6052c45d8b55120a14d2070cbc9137900f64de8b1f006e00f426a8bc8807b3fdc062803d0c7e12244de80e10cb604be4618bb481c326f41678fd1179103163578695137a0f1c13780e1163e1224062812f04f600dc41983691186363c50282cd032633da166cd8f1ff60b346b9893b0312458462a42cd8e2e20ac5d8427b818a43e2097c6950912059c419803721f103161bc8167137a230c0708b1f09120f1c13786950d5e005c062852d006e28cc166812f1fce411c0ff8e4710562ec45028d831af609cc653412f806e18fc4de8393029a0bac6108784818b3bfc34a83c704de3afc00b816701c22c7c2448b41137a1abc3028cdb140a18fc51984d7059e0d347dc827b079e04bc01280c5108e3f9c2588ba90f6118167dc8b3d167e2afc7a38ae681c31a5435780e1163d0f1e53683c70d2a4dd459f4587a00e00da1e3c587078e) (ReplayFast.packedGroup 6 0x5ca0d8c2b7012203ac1c281731cbe473c04b41ad868a0b4c7e8417986d605ba0b9c483001905be6cb81791a45053e63e818f1a45047e0d98cd68123047c0e38387029e02420b5cc7b186206e46254091823e071c075838701220aec15e859b01e502460b583851fee02441c3811f01ee071c0b741718932150a0b7c0eb02de111406989b1059a02f4010811b17a105be0b882f516c20a0c0f682c082d70e14048838701ee047c0e380eb0d923cc48088ec10d96193486385bb0b920be43c4811b058200a4214825b25062be2048c38701a603dc10c811f038e0e140b58ff702de02440b989211362062655c844b160d05ce06980eb02e626c2048c53f01d6458405e809100422be408d8dd917362d84160417387fa04a40c98195030233dc62a8171823628bc12d836882df0e140b5838701a603dc08f81c701d605bc08d8021017a2f244b2416f9c8e05ae1c3811f038e41d417a87e11cbd053e83a883902cd04e65b28bc8825f19241fe8bdf06ae2612094c3fd0e15047e1c28555023e243c3c48235070e18fc25091d90252045476b847f0ca201ac04d8fa71ff603dc10c81c701d6001c097847b05762e542a185390b322ffc9d98023017a2f241a9412f913e076412e812f0a7e19f42f98bc912b904be1fa85428253265417c41279dea0be208fc0eb038e0382087c3071bcd03de0e38409023e0e1407b82a905660e1c094800d032a13fc7f8863f01d603840938fa70946043c0b389a72256412c5c64129838e102408f84ff01d60e1c9b580e10135049e07085a5121e026c30a924f00d5047e15481c7081203dc157838701e62be4087c4710bda0ed420984150116467a07bc2a9001a120c77e80f5a39e39b2079c82d0236009c9d9836881b30d7c51440cb86ae0d7c50440c9876e3be42f6912109a1031e4a085db139d020e21f88410d4610ca040c155128501b629e854126c901869918aea80bb0fdc453405981be05447fb811900420b4c81d80bc806305841b98aaa802b083c0e682d9095615dc18c400d802a001c0658db0800f00540638c0500da334c06780c9019a38e463c8df9000e14fc00680311de610ea018cb7f090e095c4c4400d8c4e2d742038b9c800f0054036805d001a38ec1408d5d000e347c07a81391a8e4aa48a34015801a38ec00382811aba30140188d47096e38dc030801500b2001c68f91b5024e0f1a030c00d1c760a046ae84b71c6e351c25683e307c2018200ac031095a00341408d47002a334c71d8d5d096e38dc0038d1f0272010460280831c22043c6e580810356364c72f91a1239e1f842f8825900221e4c74f82151f5e38d439f8395246d02060038d1f0502357409c803119a612b40068d47002a020c708810f1b9638ec25b8e37180a26f429f8e471cbe03948d091cf0fc217c412c80110f263a7c5eb8faf1bc2020493884528107003471d82811aba00c425b8e37000e055c72f80e5058500c60068e3b050235740038d1f01ea0364018932d00da334c3d281b7010501b60038c0500d900c606c800d1c760a046ae80071a3e04e40188041099638440068e3b050235740038d1f0272139c3b187650dde1bac3978315245503660068e3b050235740038d1f01ea04e41f183e107ba075c71c8e351c6e27e42fd8e1101b204ac37886eb01e63dcc5b840f394b6397a06cc2811aba3014183812f1bc1020e1c18e3280c3101471c400d802a01841408007180a14f400692a900db275c72f400d80c214f471e85411c7205641408d5d000e347c6028e471cbe03944eb91cf19a6091c067800d084a38dc1f488d7029e082400880b704e608746f04061802a05640038acb1cbd01664eb806c802b27e4003c0150816001c53c8e38802b016420580071c722c3c00a82810a82351c4da40598816001c71c80391b262c3c14087e9255100e620580071c720a046ae8039035e06ac0d68e3d19a638cc29f82d480730a046ae80f70816001c71c80ed00b22c2c20580071c7203b400a81510502357471d803922d2351c71b853f07ce484c2ba8e8a80b3016471d840b000e2c5471c40598de2016466980831c6a0f8403080071c72102c1408d5d0a7e290471e40618e0a001c71c8c0502fe31e48ba919900c206c471b4083800e38e40c4843680b31bd420580071c72054402c84991bf101661408d5d0dca102c0038e3901da05448bd81871bc1001e0038d9308160164072843680b3036466980071b260a046ae81ab002a016471e80830d6a26f40078451134d016602c840b0a7a001c6c9817f105631e206cc0071b2630140bf89d718f1017e0d5846280b3001c6c98437000e364c1408d5d180a01644eb8cd3035626c202cc457081638ec0a880590c7e127c08c8021175a102c0a881190042029c1fd80290502357400a8c0513ae334c15292371c6d016600a80071c760f8c6c982811aba30144eb8cd303561ba425b8e371e6a354c20f9236800f102c9aa922701f618fc02c8007154a14f402f8c79010e46848e788dd0bbe078c34c405f800e03ec205805926aa19bc66980cf154a14f471d83e30502357409e92270c7e00540a88041005e0a9471b8f3507d601941e68209083e49aa003c40b00b2489c9aa863f05ae00541408d5d00ee031c07580df01ca00446698c79005e017c24d853d1c6a0f141ef869b064a384409d8215000d)) (q (ReplayFast.packedGroup 6 0x1714938825481d7128c0ac8fe71de63bc42ac82a080b72bec28f89a680af16c42a5847d08f6018a00cc5b101d6016c280831d0032152c23e847b0b2e0c9c336841d02a62a9c02b88f1013503ae02d936b0a0242642d18281099a054407583928503016c2d8827e81d7016c280936b213218bc13f80eb02a213ea0ccc5b103320cb419584cd2346152a13fc5010a95070e0568411038504064da8b37106e0a0443d85f70bba0cdc56f800d06be0d7413f81010506401c1658b31157a37443428661001e138459a428391ce00341ae81008503189441b85190d122bea13fc953145a147c5124277876e17b477c841b07ea427a039ce67076e17dc33c92d70cbe1f0c3e087730eda187c34e8fb508ae13942468ef9082a128c034807303ce0462116d1290459099634a90fe814318fc6b185f10c7e3eec05082390c8604542fa40a18be23eec132826903d20284051806709d109762c48196849f071c0e4859a845b48dc2c242198bd63c9461c8538842716041798f848423152c4de41fd8a7e00da061c0c30c1a1eb20b0c05f0a1901be340806f03fa16c42d18acf03fa16c476983830d1a182c02f85e9042218c2037c1fd0b623b4c1c1868d0c16017c109806f045a08640fe85b10b1a058419d8b0480df07f42d8806f156908b60fe85b113790866740806f14bd084e2f486310b4608462e88863163d07f6007806f15fa01bc28086570a9501be02f860b0bd218c423c85a100c61a342d185d110c6006458f405f80de017a080c6b50201035606a81fc841b0e0447f420986de0c420b7c01702dd07ae0ac85d883c704cc5c041d780ea10020d8c6b1086906b61c580070719064e2cb8ec2831f1d1c6a0417986820cf20b7c6af16c9052e034856a8273008426740f38b662dfa060c40f1999017e15f82bd00be03dc06082bb02720554079905082730aec00380b28253165c41640f78a0a141c032405f800e0afc15e80f700be0eb207bc1070459030615f80c080bf0afc02f80c18b42018a02fc82103322c7a024c5e90825001e0608049070e0e140038fe3036205bc01b400782ce0304024838501d6072c0a58aa50d5e001c02f903d02f204a431e813901ed04a602f8007070a030481e8049070e03ac0e5814b154a05e40d682bb1de63cc40c980370d9643e48cb828b1a1a0f4c0944179870a030481e8f31000e017c1c382f505f219340c48b9503da1d1a0b7c387031e054441c40f792e20d444c240c1800e017c02480eb070a2a940608189055204bc0b3816e818303ac0248aa501ee001c02f8387070a20e40f182a91f8e39c47fa8179018207ac0eb835d150d07ae70b8d651c8a348c66b81b905b625c20f1c38701d60124552883913d6001a0ebc35d110106b61a783bf13c5063e1c38385224a401c7e182cb0f1201ac7548621276506261ab835f13e5043e5f58e9881e7165c079405f80be054402490228123392c613405f870e0e14048805f224a03840038c2704fe25bc1a382a9239e053a070c0bb0359017e02f82a90566024402480eb070a072c77980e10d364a2c43a8615000e30344c6814e81c3017c15480e1021e05ca070c05f055218d4006405f81220e1c1c28e17001a024402f8049070e0e141ab80e105b62a3a070c21901a60382087c55518fd02460758387070a043c0488189001a063c05d8fd10042040c05e83451bba3634666833304ee29420c7c385070e043c0488189031d06c67f281938aaa0b8a0c7ce6f1aad06264b78e83224a3cc4090cbdf0c91024600682a9021e0e1c04880d31072355c1848ddd050a33340db880e81230aa4087805f070e048416f8dc5012248746ee802706123f446ab41798aaa1732090c2a9070e0e140bc86b50242228c8928efd243a473c6e2824f18e505e61c381790092355c1848ddd050a33340db89831e823a0401b410f80be0e1c1c28305021e0aa400682db02f2062441c91251dfa3f8490e91cf1146350c1278c4e8313043c154800d00be0b6c1c38179060a06248e7818f189d06261c3805f001a0b6c0878179060a0624154880e83130e1c1c28c25050a2f220bcc0bb2092034c77e8f19024304841b98365152904864b983671305043e02f810f05b60032087c303060a0e1c1c2810f10724494440896f02f20dbc090898282f328f4090d03d0176352a087c387070a04841b1886d06ca3cc44af8e83021d04861c3838514a20dbc4b98219021f034c612405f80be03de02480eb10a5024683d82a92251017e1c28d2319e20e1c5f1404981d60e1c1c281c701ee024402f8121021e14fc0bc912512de012405d800d03262ae467581891a160c1c6764189860a0c0c6744049868e012457c4179801a017c04880f7070e0e140bc892110863cc43d990491d0637ac0c4899282f30034048805f02ce071c09080f7070a05e20b8cfbd1765043e0e3855502e103fe043833481c3043c6b2405f8122071c0758387070a06c411a84ff03ae046407f80e100be157c79884a1013619c45ca85a482532f2443c897480bf03ac0d881c70e32126407083850122075c9aa811901fa0d1407b8021017a009c0ff804f046a13fc1c3805f1792264a02fcb97025226144b0885b199e35646c78e2f1c5238b402f8e2a83af06c411a84ff038e03ac07084a2839b19145bc41b18122071c1c282b703624d5408c80fd068a) (ReplayFast.packedGroup 6 0x88c11a40d18b9e14ca02fc04505960de488781ad0f1237dc191862900ca11a4298404584ca086c06882cb0692011423e846f00be314c58f8535082d011602f82cb01a20d24629821b008a0c840ea8839161e489c778846b082d011602f82cb01a20d24629821b099a01941f384690089034602f82cb0baa090c11b82410882034407782130c4201940f883a300d60bf4016838101f63fda068c2cb00be09a41fa80d101da0e0c242806481a30b2c02f80d103aa1332068c2cb00be18fc0b183f50d2e088403a80d0844308dc16585c304820fd431f82430442086c2e88393230209ac17e89270afa2952135c2ef0e3636e2068c2cb00be0342134c05f04d21334778838e84d3017c03a908b039618a40d6405f84360c8c41c815100be0e4a0a4c2cb06923e540a48838848f1ac426f8233848600b2110c221065220e40a88160844313ec076816084370fcc165821b05f2056c17e822100ca03b44fc421b82aa086c2e884cd15f908962ea8243048216da10dc2cb1eca0752109c2250f05083e4eb8b4e83ef03945b941dd8a9a3f320e7c39d169d066e0cd83da82f7151c4de4173891221c2031c15700c5050611481f6827f08fc540828f053104260bf817b188103fe13d81bb037a06d464a40e19baa02444b040978b7631a2031c38300c6025c04fc0ff239d025e736806380c603942fd854d012e02148cc8b7d1759025e03180e50a9a04242fd84b10706001c09f809701c247cc938904a812f001c1c1809f0526018c07280970282003204fc06301ca04242588007013e0cbc2c9912c827f018c08484b10706001c489813f05fe073c2c582070532171c1098e46827f018c0728383012e001c09f800d052605061b589d51bd504fe1c1806301ca15342fd8109096204fc91d859d0b9234b40f9413f82120cba070d23b1221018e0318383000e030c006848304c604fc83d8deb0282037c6ea40638282037c084832f00c60e0c003800d02e639c40708bc91d1105ce2418deb04c62ea483d923b06d609c20a0c109065e018c1c1800700ca05cc0ee800d02822ea4738923b06d62f420eecf850b3a44120b9c00704c600340a0c38302810426084800d0436088403a83831cda1c0400391cf2326275c11b823303b90426195821b00ea0e0c0038173012e04248b0800d03bb37546f54173865e4c141c187cf001a05062418e8901c2341c5e441098706001c110821b0f7a4c4c0b9406382120e0c0038167047a0774197814100c60a4a0eec075162d05060038383027e037c0a081090c3608f40b94109800e0e0c09f810882830cbc0038383027e018c0b9413f846609a42df81dc82133bf40b940b783fe3abc35f4063800e0e0c89281ff040608f46e780df0b260192004c003046e044400480b701ca464c08491251f8606b46dd859d00c5042600182370222002405b8383085a47640e98003046e044400480b701ca464c111833f085a39ac91f81f30b3a08d458f40b7868e0d241c185cc801308dc00483490c9a49f4358864500872f1c72340098006039411b91930446000c07282372326083c8d086b113ae02ec0888247035a0ddc83d842d107209ac013810903e6396458f81c7046a13441eb83b5007e003400881a51a4a09b406680430282002421280b724d604fc62440439c4e37c42a8804284db33340608c9305b62a120a0c03f019a06e46788c1302823c1a135d0430005083e0ab838304423f0c19741118006039411b8111041e0e0c7388fc316ea464a107c1590006039411b820f2482212c3d391930be217bc012802106922e9408c899515f1083e001818f844609b2088c1590006039411b81110692464c5658223020d0446355864d0c8a044428085090a1649042f88af882232d4c001c2630446439c001923f03e5035603a871080070a0c2868283064a0b2c31f86b1000612f43564003a4fa401c88882831cf6489c0a88ffb04c60a9419281e905ae044411b92bf186e2ea487382470d1e000c77985a88007208434d81c9046a14040018b6f0eae063c1fa83d70c4a083c1358e1d1c3e38646aa8c711c4612dc06a420f841e1dac6b58ded19c2381409d8042841f08541078dd285070a0c157883904c607a411b82850c9a0d2461b90e70726489c76e8afd046a13fc6f1809a80b7016c58142af84c6088c91f8710850b0abc14242bba6aa0e4a157c237257e2ea48738263200e18dc2d242a5a00e41ea151d269093a0d6a145c35d00190a1613190e7175208dc95f82ff245e1692141c26321ce08dc88183430692156c1c193a082232ea41bc811085031c545c241a3988a0c7c64381a3076504463668fc681873a5c7c280fd068902ce35784b480ff017c15d8007016605541fb807e80bf0aec15e805f000e030c01d854b0c5a11d490b8627099a0a14140811105050a1600393a085030af4003805f018600ec2a584cd0c4e11d415d92170c5a0a040898283a7461c044144281800e017c061803b0a960aec23a9217228a4e8a061c0070a8a0a0458f82b305760afc05983ad09120a0c02789eb137a345c26d84dd170a3e9c1cc86472106030a141c0070a8a0a0458f83ad09120aec15e82bf09d249cc0c14281802e3b0212ad1fb0fb506163fe818511b60e7a0a9c0fb11ba0a8a075c0eb09462dec2768e470a7a150412a81530df909568d08e5e82a7)))) (q (q (q (ReplayFast.packedGroup 6 0x7ec300827c814f275c04693a1022a059204bcc85049a2852036cf57003e091201ac03500ee054403681c90a2901b601a806d0a02126c07680e5054101b601a81c91ce9016e6d28d6f0356339201acaa502a2001c02d8541006a06b403182ef00be0fbc4c380a6806b1504003805b070601b401a849b010201e4083406d82a20e0c003805b0a8201b4053806500f2126c20a818f02a2001c02d8541070601b4053806500f2126c20a80a507fe104c93886ff0a7a431c0f186c506fe057c04b4079a162452c03c8368814f13fc5178a1680db054403683f700c901b60a8800700b617c42a0807d00da0a9c989914b042e126c938930680db001c2f8853d0222054c1c1854106fe1abc00f8fb904661cf42b9806100da452c7f4850104ca3622036c5f10c7e3eec0f48263218e031a02dc05b2342009457e405b814e05445888b15070614f457c84ff00ca02a45fd935f0b22088c02d88911425016e57d853d162a31440a8805b1d7e182c86389a702321474014806d15ed02a60a88b11014e2be427f80650a020d8411180a904c6207450c40a984c6139400f881d1436287432f80b8814f06b4042c0630642056a01acb7d082a02148e14025804a07ac57c4025a33244ac012822d015215145a7817b02aa03a48aa4025a2564664006818d030235dc69a904b01ca0544259853d0152029c0038da11b46009401082390022036c08c89a7219a2f241c18d8d042a430c4878d9900d600d43ab81451b3908b60f5912b233200344d381811b4a34d40dc8cac83d713b4000822d0a8a03b490b906703d6029c0128021023218fc7d383ed2262019411390cc84d33fec084426591f62a7a0e9c5011776074a130c185050210b418b416ba24a07fc1308e311bf6346c0b5824d13f5098613082651ab635346a48d55049a0c0c4fd4265836e33046658cd1049a0c144fd4261989a06dc61942418792251a119c60b0cd1056e1fb815b00c908b60008542838719541d58d90838309bc4de419182a220ac81192be806714a477f8fb900661a540e38a630a8500ce27685410d2a1abc1bc80330519057e0ac805c82572fec0448a68819f3c1460c4071a41647442a54039978224b2000c00102ce1c0400d84ed09121a1c01c863f05960ce42528fa701f610b48378ea703060e0c8d6806a8073033c000870102ce006c34380390a3201c45508b010cce0d747b88b470bc21b4456140718a4e033c0008167003600e4919815f0cf200340c6835d13d22a6454b823703823dc451c906520da01c2067c52905162a8a01cc0010e02269c4d884ed0d0e08b401c8eda800314a400089c7000226c427689a71ee2146406793a30e06152c2068fa70c7e19b44df89c312f21b744e240cf800226c427689a7001a00e61af835d12a625e400380a08067124c858863f128100061438527095a0004002cc3f0212060401c4001a0da00145e48b4f0a7e14f40728c1d070606446d18bc31b1a34d465683e3028e001c0088215019e00d401980011b3235e41cd84e70ec61bbc09583071b023aec13081c2819f033c709419183020032084c10919f6064462c422d8a52149c28c89a7136227144e389ad1ee219e432f860318ca26fa110c0630d224daa080c6b5020107562ce81d483f319c40fc408381060a4210dd30104660d2a109c37f035907e673383af045907d69b490e1013504fe5d78f05027e46c2080c51f020107562cf82348377271c4d8898f134e27144c5930b133617dc32f85dd03761da47d986b90f821db41ae89790cea26fc1af866312a506ee4e2865f200e25e41ae8b9926fd01c61bb80708353001c004405184b601420cec19d18ee36da0cec1bb035234f20c9c0bb212215120b9c3f501da01920b1c0e51cbd012e2de82cd009632aa06bcffb01ad05860ad86ab1619052645690bd06e22aa209fc60f027d03be2e392f8815f09dc0ce8ef8813b0d5c006402b808a00ac04e807f17f6052405783230f9102be0158045015d02760158045013a02be2a58b1e813b0114015854b015e0b2c03a809d01de0ce41d640ef808a00ac2a581610c7e16ac1f880ee813b00ac165804500fe2fec1a48c510bce166c3188427013a3e04078808702c60be417e81e70ad2019c3d58b6a82c70b2c022807f17f63042057c04500fe2fec1bc8ea680eb01f403a81930fa100ae0b0804500fe0b2c31f83f7015e00ac0aa8497032601d40b18e8f1d8d058e165804500fe00ac5fd834901f63c5c165804500fe00ac5fd83492122058c165804517f60d2435880b50c7e12fc0b9419380ca138c24241738a723b748568eb082c7151c4de842d050100ae057807f07ee0584165804518a218fc35882f90fa2056c032802b053612fc2608173149a3bec6db8d2b001900ae02285470596011403f87d1005602bc27683f705fa0db49298193247e07d2015d0070ce6011403f8bfb0f2a02bc27682cb0fa20fdc17c815b02c2151c015864b0a7218342c288b480570b2c3e882fd0c7e12ec25481f909d600ac84140af87ee058416580450c7e1ac40b182f902b602bc90f416382aa487c0aa8513097e151a099c13308e503be1d68fa7163d017e191832100c9011602281ad1bee0c8c2a4404581de011402f821b02c60e0c1d6416381de011402f821b107229e41d640ef808a017c068821b059611ec314854500d6) (ReplayFast.packedGroup 6 0x144003814f274616540068017027e035c154837f000e053c9d1800d0b2a014409f80d704ae097c15482b7029201fc0a6801706c20a7435890b324fa0d247fd86450c9a03f45a78b5f138a26043278ff301b2496c733822f0902084206cc35d12f9035e073807f002e0d8414e8fbd015a399c06c83770692035c16586fe80a3001c0a793a30292165403f800d04b6014477e83a9101d04fe003814f27460524073859500fe00341c0882122562d3c0b0813f04b6014477e880e82c30e047448993056e08dc1a480f70b9904fe08b806b027e16e206cc45f019618d47f980d881630e04035865300fe005c44480b0829f001c4fc800d000e10b4496414d8702001c6d5414985124582028c21f00a102c604e814d0dce2b742ee814d15b62aa433f829d001a0d7c05882a902921c3a0a6c7ff10120da41c08ff682430484346801d2591048600e89bd087a0484346814d071e05bc433414d80c606b2090d0110d5e053400e8b1e81df43cc9c14013906e3bec00992d281d74b940d640b793ae070c3c289d7032a1fa40c08c58810b493405e406d82421904077403581be3f4401080bc803f01e40368531016e01e41e2904f0cda01b47f581590396039406f8fe71de200d400380850a66059c037801f1d0234640308ac101d60bec7f48df281d703ac7f480cb03b20be425c82cf238a220c74240eb9a5e0c1c6bd40b780da01e41e28c0f0a6501b603c83c5209e19b40ac81cb01ca3bc401a806d21da02dc41b80eb0d1e184c0d8887d117d03ae0ac8ef10396037c22683c5209e19b401a83a0816f02dc03c89bc816f01e48278035016e125407540b7806a056403c8ef10396037c07283c5209e01b48768f571fce001c04288bf15fa1ac47f59233016e20e484b873721560a5c0f98b6713220cfc0b5406d82ce01b2088ce4519ca06dc6b7406d80f20f140ac81cb01ca3f9c01a8085029e04447dc806f1e8220647f5820500c22b040368d7f1b160c1c699414f803e044641b88be80f301e400784ed006a0a32053c1bd195901e60a784f5046a13b42a08085014e01e457c40a7800e0444053414f800e044401a80a6817337cc45f89f11d12147c4f340a78172391a042c0a703920212097d161179103be1fe83bc814f08a40ad80df07ee056425886ab0a2e05842aa83830336424c1978339001a3cc434b848901de0ba49c6881d04c6053c4fd80a70e1103be60680ef025d066e11481590d560fdc2aa83830962024c00692bf065e3a9c5024199838e3aca0c7c32500c506162ea92ee815300644d380a9030a063c2938688831f27144e3867908ea197c4d6818f25fa152c28c84e51f3a1ada0c7c00725a2183c30489671382181c4c5418588ea17a44e28185031e26b431285391f5e30ac2a388790e86375c823418f88ea17a436a82271a52039c22d818f0a96140c007418f800e1b520c2ca35136a271c33c8475135a14e475687c10eda36b427285428283314477c814082d306b4031838e822314f40884073937a26b42fc89a7138e05a40c28201031e1d5434187c30f821efc3b686cf0ada271403982e10bba471c3b9887712fa1e842f1924711aa23cc1d2894b03b6115c14e898680e7197c2ee866300e5063e2ee89770e46199c1ae90fc830b05a44de8d95037505a64da89c7135a3ab43e18ecb0f3a27020a9c379003904fe1fb85cc8263067435441078f721f1c35e4033803a14a427680330a89038616e863081af01fc16040a786e6117a02bc0570a02066204fc0a300c9026633883b7139215942504091830a035c130408f9bea02648fe8c7480fb000401b40778c7e077a038c37d003b007404f8f391e62248435782b300ee305c098853f027e46c40b487bd004644b200ec00f013e3ce400e853d09fe140c070840900e2075c11d4071813e3ce400e853d001e2484357906d1b8e029c9d1401d813e0074560936f0c7a1abc421800f08b2192c30c923b1e62128472e83f11f120874048401d813e4dbc31e8f3910862484798800f0d5e116432586192476007c250801d033601c460080df257224ac11f85610bad0076421801f013e4dbc31e89211e62003c6ed86af08b2041c33b86192476271400e848b133627044d6898b0cbe153c3ce82c90c7500764dc87ed13561fac4cc8357003901de04f86191e62248403b807d011e08ea098c09f0c3248ec79886311d8e08743de40e188120e4204fc8431242027c5ca80e1033604c47c090471801038604f80a98c1601fc0a9409f813e3cc44218921158202a44e1409f9086007c070818f0a8a027c9d1418f9086007c0d58f31001a40f440781c9038e06b403181dd1ffe1692070cedb1242210c00f80cf0356001c0b380e100c63f0c0c740e1800e210c5ac8f312466081c070409f9086007c0f4854b013e210c00f81e90a9606ac003818f1c8e00940d689b10142018a0f4c53f1db614fc0f1c00d030206346bb41ab9086007c49080cf1e62031c0a2851103361b1c2e581ab224a001c1038dd51486024475380628357210c00f8921019e059c063419b9086031c0838166831f259c008829f12a505ee7ca93531f2502a65998a71162602a45a44165805639da0afc379020d054e96889a6828b1f940cd4107820e19345fe834320de03ec01c41078c9a0d12063c19b20922f2201cc00d007202e68e78e5e8153)) (q (ReplayFast.packedGroup 6 0x82e993802280df01bc01142098432008a103c24f004504a60948022840b082c01142018c3a13820fdc8df004507e6758802283d721cc01141e788aa008a0f2c629004501fe03f802283bf267401141dd8832008a0edd2fb004500ee01d802283b310c401141d7988e008a0e8cbfb004505c60b880228387314401141bd8c3a320a0dbccfd004506c69af8022806700cc01141aba4a2008a0ced2d50045066e30e88f6832f18749db418d8b62008a0b7c2b5004505ae30e82f682c3092c011415fa682008a0aecb5d0045056e30e937282a74b44011414fa676008a0a6d3390045052e981802282933c040114143a54e008a09fcac90045048e929802282432aec01141198c3a41e208ad1150045044e30e8c1a821b109c011410b8efe008a083c6d50045041618e802281fb3afc01140f98c3a16b207bc591004503a62c7802281cf183c01140e38c1a008a06ec60b0045035e2f58022819717a401140c98bce008a062c2ad004502fe23a8022816318742d740af88fa008a051c0a312ce29243d78e570c72290a051c09914e9013635880370c7e013204cc0cb0146057c1bc809902a6057c1bc86c90a62028e0af83790cba054c01b86c8813f0e0c00f86ac802b092400a40999dc24b2203dc6b10d3d01b61fe806c8037006c56a4075891e0902030c22902b500ce2f4827480472cfc03a8aeb158200cc3b38023166600741bd8a710462270c1ab806104122d248698b13134a057203ac02316662b040a98b4d138621ec77787bf0d9e035c04f407187e201d48064033938600cc038835715d500ce0388aeb158200cc5a68373004621bc03d8f2f020d01ee3eb8ac080e3003c03880990cca01ea04cc313158200cc5a68373004621bc0078b3f0a022ccc092868b26d617343478b490a9e17f43e187bf1d96094422e878b14e20c0411e83770f320d2c25785111ac101c65608033169a0dcc011886f166604943458071169217f43e08f4d061a0c3c16281fb153e401c5384071967e003c280868f00e2164c9b5832d0782152c195846680e31a3c5608033169a0dcc0118b3f16660494345800f162640043e08f4d061a0b1449a8a9e8067003c59f850100462ccc560855f21a20c4c589803315d601c453880cf080500ce59f800f0abe0c4c00e836100462ccc56081250d160b2418687271cc21f5a011c00f004600cc0624023958202645a5867f00462a7c1ae89c3001e12245a68373013e1ed43d78f4d0eda395c5f287d30d763b9409184e50a324bdc5a440998046003c2788b3f000208842a240239386008c007848910660ce416590070cee1a543488b4914e22d345a58ad10bfe1efc5a286cf11ce026404f4023801e008c0198b3e80472bac0078ac1169a1d9c1ab93790cca1e7c57f80231689027e0078f8700f72d1403d8afe81330d7c515408781620e4a03dc02300f6399c0f285650e6d01ee0118067010e399c11183b7167e2dec25185010a062e2426880be8047399c111802300f609742a980f7013101ee0118e67044601ec2d6861307f6019c04f81d10d6202bc006409f8046399c111807b0aa601940aa809880f7008c03383b71cce17b403d83f50b164a8c0cb8259023239dc07e80a28047008c04f83f70131028e1a480e6813f399c01181e504460edc3388b3f0aca12840aa809f0285008e59f8e670446019c0518087129a399c11183b70b5a008c04d81550eb9008e733822303de008c1db81f9017e1e8c23b80a48147019c0438e670446028c28d8b3f0b4e07bc0138f850abe2d32051c0870b12426c2ce80671cce088c1db86710192169c06e80f9022603ec03280a301d21a3420a852f02e6038c42389cc81d303ec4a081b10d5e14bc0308bbe81bb399c0f283b70bb6394c1a640cb86f20482064c0671fbe28ac0338a9f0bca0324733822300ce07bc013912917de1624086808703b619c433380cb01ba0c4c39282e681bb426c074852f16a2199c2f28e651be239443db87af0ae215bc7658e5721fa037459d40e98d62057c15182e28197199c2c48067010e032c3c087bf1f0a157c06e8b3b1e3a2ce206ec0dd16360a5458c40dd8f3a3ab45ab40cb8cce43a2064c58900ce021c05780c915d22a4c5728a0915a61e7433383c2819316240868067010e399c0ed80c9153e17940868e6703b6199c1638cb8819327bc5188a1f144e199c16382e51e8a1e72057ca4706a20d544f740899cce079c1db85ed0ce228fc1a68bc5059e1234082810a80cf399c0f38223076e17b4057873709461944246806707ee01a477c841b01d2022407b80651712140c74f8d0c815f399c0f382230ce2045408b8069019202ba043ce6704460edc2f6867101961ac406e82cb14e6079c19c8a6b032e16b45c4892f07ea417c11285b5069a021c1a440dd81961ac424483b70ce2037434891630b122a9c3528c1a81bb032c2448e6704460edc33880dd094e04fc32686970b5a01ec3ae8e77046e0d2209fc3b7091219c406e84a7009e1ac47be81b10cb6388403d82d1085615ec0a540dd8d6212247338223076e17b433884ef09e62e2403286970cb603747d891170146439a065c0cb01cf3fa400640cb94e6032c00640d980ea05ca06bc18d03021f12058c0170359014641c837e802f0034003814f0b2a4e8c0a48051002e2e2c0588b4f1c4a095c8268992802f) (ReplayFast.packedGroup 6 0xcfc91986b10006019403480170376098c111871080d3000464691a1085a074c81b89910a9501960dd809904020d0491986b108724e4400b920323e5016e00b801d040206ec3588341024200040688edd0412495c1bb80bd274207248888023804607e202ac073009704445ed8cd70372359201ac1a7039d00c60b38014803b02640a6801d01ba1abc0b381bb002a18fc29586c1026e00d429e853f070601fc1bd815f0392071c0a980cf02e200c496d909b001a06244ef8c81100a103c2118af6806b06ec0b38035010e165417580b4806b152c05780bf02ba4e8a018c0f701d20192010c387012500560378021037600d40348073002a016c0d781b30062328400689d702fa313a01ac01500e6016c0da81af006200d44eb8d651ff62f4201ac01500e6016c0da811e804301bc02a81c9002a01cc02d81b503660084738803500963fec0468c8f1f7a05da01ac02100de0054039805b036a06bc01a8d64804301bc02a81c9038e01cc00a805b035e06cc01880211ff6328403586450c9a0b2c5db402180de0e0c003822500aa131c0e4807900e6005402d81af036600c441c80211942275c0359059017100860378383000e08947e88021233e09a202dc05b1ff62e4202dc00d00e6016c00a817d0062275c64240159b4a01cc00a8075111e365a03ac073002a01d46cb80a71b4901d600a806f006a06ec31f80311ff6001c02a81c900f203bc7e88fd90042040c09c92b917962be201ac035047a0232035c377010900560378383000e01540e481c700f2150c6d18d8d002200340a3818702e6088c6c08d79002a0c1c1438d3480632f0c01886b103761abc037805510be194c328864700e601e40e381c9070601ac61581010eae1362018c6b10d5e01cc03a8c09177e00c442f4075977201ca037c073155e01542a2807300de211c03b81bb00aa151c03a8feb1daa13dc010800315f211dc0528dc680eb13b47f5406f80de3fec03a406f93ae4e8202ac28700a901a61c180d280ab01d402a81bb163e01a47788b15022e055c093406980ea3bcc7f38b1f00e601ec03483d501221c1c0378088812301cc07c805b1f72004a044c83700b501a658f8055037601d47f38ef300d20e0c05882f905ea1934048801f16221c1c0de808915f9024663f8090816315644158c7f05f20bd4048c119039901ee03a8069000e07440e1805500f6032c57e407b829202cc1bf406980ea01cc02581ad01be4b9202ac07300aa01ec0488b1f0e0e000c7f38ef3070642cc05b8b151622156406a849110722bf46af80690162045206acc0b054102de03d8091002e2c7c383848925ee41641a480b702a22a94778816b03a102de2448e5b02f1024658f8073045a012c06f83d51622124472d9059043501ee358807300f602dc423407b813220dc039805b07aa2e4203ac05500e501be0378c29013206ea025c0ff0095017e03988370a66017c0cf40439dba48fc10b8efa80071ac403d80430a32005c00189d700e6024411b808700ea089c423407580ea0244043930500f6010c28c807306ee3e54491407b8122010c28c80751ce201cc03d8dc91f321f6a048c0430a3206a2046c0bb26a63f42021c075008608dc03d801705723fd4085404380ea01cc3588043006e0232021c0730d62010c046c0090006275c048404381320004021820b0a71010e021809900ea08dc04680bd9d2e0aea046c00113f2397c0fe80e52342464c2f881191e1e14e2021c08d000201d411b86b10692191432692f100e6010c5a7408d80ea08dc35889d717560234859818a811b01ec046923f00ea1ac44eb80d50179042e0b481ad000e01cc0bd886681fb4e84027828081e701cc43389d7182a3c5a03ad00724fa08dc75380170132239c03a88391096021c11280fb085a2c3c8888b5b036e2ea4100815b089d01d611b8ea707063b6c93e405f8e42316a014c1bb00fe035c7798fe7032200a4746821305ea0be40f686530432087c0794029832206ec03f80d71f763f9c0ff8ef30362042c5d485d3047207b45ea81ab01da22ec58a805f0426170417c80291b0a19340eb80fd0b5608bc03a853083af01cc1bf806d0e1609c41ab8a50835701fc5d481aa832301fc0a881911de2172c0d5414f81ae01fc0a78087045207940eb854a845b14840394227a11e3e4a112c009010d06861ae835f13b1062e5d482630e5644e2091c7db00e5020e06b808303be048c0718f8082eb062c0ba81a08443275c084421380de084a0ddc1bb0019087e06e8212840314d4000853883eb1a3413c936883770d74546412da2963ae425040a983022f0a039c073013200341ab899a80e7271c4d889bd015207d40398001037604b43cf41bb837602a20fac9bd1362269c7b789bf015207d41708979040206ea0fac7b710ee19944de89a708c226c405485dd043e07d44e2421f8f5e395c3db887722364b5c1d285190b8907d6280827f031e07d2054c0a9137908761928e7b03c248fc043922724fa4dda0ecc1d90a69066603f80e302a501c630e807080cf187403340238332008a054c0a9004505060a0802281c3038401140498092008a0b2c165004506460c88022825704ac011421992b6008a049c0930045006600c802280af015c0114045808a008a10bc247004502ce05980228423166c011402b8056008a068c0d10045))) (q (q (ReplayFast.packedGroup 6 0x944eb80c70706363410a800f01420624092871d0995008e00f800b0a8e01e42a1401f801601cc00f853f001200c200fc0730016007c2a2806b005d007e005853b1db60052005c00b0132007a005c073004600240058b4280473b6c0f1400b8046002c04481ba804f14cc00a400b8046021c3588023006e0c940278e970015008e01b8151000e3ae40c7802300e63f9c4158009037600fc1bf8039004e208404f8581218d009e08d802706d2080c08790090d1e40842df82f0807f054475c86af0d1a07d44e7403980e600240dd803702a23bc41ea8023031e001c1bf818502ce00542998201200620841ba9204806f01cc01b8009031e00e40dd82f90c7e1934724809e806f2c7c13380990b2a01cc00d833f1cf61ac4535853303761ac49d089d7006d00e6039800902ce005473c88e2806f01cc07e8b87006b0c2c0d1402f93ea00d2016c00900e5007e04e8ae6802f006c039401386ee006a005c1cf00e5002600d83830016212c004800313d20032005c00b0026005491981c9038e0024001801704224dda00bc01b0706005c1bb907b034a0034008800b0026005405d9111007e002400191cf067e072403c81c7003e33946f88e27190a35bc4608e55019a09cc09d802f049a02f43ab811901b213f4783401f81460a7c60989fb03720302009c01f02a220ac7fd801b001600240018017013200547f38ef3246602f483a8ef101f607c400a92331dba00b404a8ef90006004400680970026032402140138022019c04b801301f1007e00d837707060264028800b0012000c00a8fe7246607ba005c0090006002c8e780bb00360e0c1bb8099003e003407a883910962c3c0a8907b006e3f9c7798038806f01e40e480010eae046420a805315f5007e004800b00360e0c00f884b00b600da00fc01b001600240018017003e00dc022923303ba038200fc0090006081c91f937680170024001801b002e0264859800b008e14fc100801f01c6038200fc0470002072400580090006006c0e2801706ee0264008800d1c8e007c176819503020d247de8c58808f006c1bb800b20f600241c18017013200dc7f38ef3059620e41a481511de2074401cc44301f1002e00d80090706212c03e801b0706212c0048003038a005c1bb809900160044006801f93e2279c0d085f703020a7c025400b803e006c1c1884b002e1ac400581d106921914326865900722f1c25240398036005c04c8201020e2be2005c01b0706212c0fe80098012005401c80990a6601ec00d8383013200e429988210d220024358800b02b21a9c08e8e468017026401c85330d2214d4004801b0706005c1bb85cd0d5a0d242e1800b03a20434429822a80171ac429986910b9a476400590b31f46110c0898197039500e600d800921660e0c1bb8099038e01e40e481d523b2173400a820106920d6429f8001046e20449bb870d03c204b47234009808e00240e481c7003601e41ac818d03aa0cfc01c81e11ffa0874038809a80734d5403280388013011c00d81d5002e0024919937703c203d2025c1bf13f5011e00d8017009607849aa8341008d012e7798fe7247e006c1c1801706ee0264025805103e607bc33580090e22156462186ac8097006c19f838326aa489c0a8816100f6007c8ec900900e24282023c1632326397a00dc0470046006c1c7403da2c24e8200dc04700aa00f404c807f224a006c8038ea71f8647ec12180b10c56017a00dc07f007a006c025804d1f8e0b4c0d68e9707f101360cd91fd1ae1012e01e801b200a0212023c055007a011c00381ad1f2a0834098858723f5011e1c7804700aa02340d6404780b200f402a838f0176026407680df009605ac02680370af21a5c2bf8ea7008e14da02cc05501d60e3a02ac05900aa00f40008063000e47ec03b4085a3fa3b3a031c0631f8605a2031c03d0036018c8e6800d032a31f2031c1c9071d016601e801b014a0a7400382a905624734990808e80ab0154048803c80ab00f400d86b100aa275c3f48dbc80ab021401ec01b007a2f2402a86b113ae01640ba8c5c80ab1ac4110403d807a02bc7fd801b2092094a01ec03d0037006c05380990381006e00d8063002a02ec03183610036029c00a911100a9018e00d854506c2006c00a809300c6029c4a880b481270d8403f81ad071e05a40498ea680c702dc00d80a706c2018c7fa81c908d9018e091807300c613e42ab804a816f006c00a8073014e0d8405a91110096006c00a8361014e02ec05ac07304aa0e42058cf9518a6066c1c4401b8036029c1b086b1000201cc0a28035089203ca00dc3610036008e0c781ac8037000c00080730a7e001c05380990662080405891111dba008c008801b05561da42ae836f1589008e0e48007004502c60e3800106c204d403980a7025e01cc5e48059021102be0008014814f029c1548007200e0d840d68efd06c247f406193a0814f0d84052d00702d102460c9813080c301fc0308086811b01fc049838325ca3a9c9824089864a021a042c0bb009501ee35886910c7e0b2c4198a33088e04cc73d406f8d0e2c7a030c54b07ee468c030814111e901ae035853f00de27e400b850d017901ae29f89f90a7e0034496806b191901be29f89f90a7e482c03740778fca01ca03ad3a100df01cc7fd886680d711dc0c188dd00d3000c8e640658376) (ReplayFast.packedGroup 4 0x467c065808b016600340c4845f06e62404004837f0296067429a400b800e06ec01685948007000c2e585d30012002c5bf812a8017002c9d140038016000c2ea85cb001207ec0f581ba8017000c00385d50b96002400581fb001d002e0058011805a06ea005c00b00120632005c0091fce0084094400383c6000c00580048007001c0018595001f06ec5b185cb0012003c1028234801f174c2ea8009027e00a2005c0e51f79001e005800f1056002400e800f02a2002c00a80070966000400881990a71004600480150002039410480ac801f002c004800f002a000400c8011003e008c004807f0386152c0158081009202aa011cffb00e6002c007801f22ea24ec0048011002a000400e837f03b6052c0f380ad1cfe05bc100401f80120064001814f037500460f48014801f003c0138009002a00ec58f8009020a1a1a007c00b0d5e01cc7fd820e801700240058143002a00440078151000e2a9477881c30229003e00a85350d5e003a008c009003a0802007c015001200ec037853080172bf400a80011ff601cc0058c4f02fe34d2005cab3024a2bea004c00913f2002c21681830013002c039800902cd002e0058023003e01cc017853d0002391c039802f000e004400481bb209200340548181032a34d46d08da318b2010409e80db07c6)) (q (ReplayFast.packedGroup 3 0x76c03581e701e2152c0aa805c800f0004002c003001205940aa854500d6152a000c0010006002403f839300564e8402b930500d1000600481bb000a07ac0004005801206ec0a78001800600c4035800127420024001917500c1000e00480050006002c006814f002a0014005927d0012000c00e80070a7e077c1bf806d120100360048003031a078a001c1e30022002400281e3000649f40144003801a078c004800501ae000c07380c5036200cc0fb400d801e003457e400f8d62078c00280090051003635881bb0ca6078c0028003000e00240628c371d1a0be2002c005002a01cc001800b1ff2001c00481e32096) (q (ReplayFast.packedGroup 2 0x20c7ca81d90069001600280090006005c01583410e0201cc000808700fe02f47ca80072742495c0ee8032800f00044f58b84800b00240018017005601cc45580bd002600f2000c003000203ec002800711ba05b403a400780e6006c002c003000203ec003800502d9001e00080030012001c46e803106fe) (ReplayFast.packedGroup 1 0x1800501320002002c02d0007059c0014001800a002406b8003002e00ac1a0870100e60004043807f017a)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok28033 : (runProg 6 (evenMask 217) (s28033,get4 s28033 0) p28033).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit112466.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H1_R1_H2_R1_H1_R1_H3_R1_H3_R1_H2_R1.H2 := by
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
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z13 := (m.upC 0 0 [4, 16] (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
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
  have Z145 := (m.upC 3 0 [2, 11] (by decide))
  have Z147 := (m.upC 3 0 [2, 35] (by decide))
  have Z148 := (m.upC 3 0 [1, 7] (by decide))
  have Z149 := (m.upC 3 0 [1, 11] (by decide))
  have Z151 := (m.upC 3 0 [1, 35] (by decide))
  have Z152 := (m.upC 3 0 [7, 11] (by decide))
  have Z153 := (m.upC 3 0 [7, 19] (by decide))
  have Z154 := (m.upC 3 0 [7, 35] (by decide))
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
  have Z176 := (m.upC 4 0 [5, 6, 0] (by decide))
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
  have Z242 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z251 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z258 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z264 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z270 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z275 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z276 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z277 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z279 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z280 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z281 := (m.sepC 6 (by decide))
  have Z301 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z302 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z303 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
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
  have Z469 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z482 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z512 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z543 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z554 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z555 := (m.upC 11 0 [10, 3, 43] (by decide))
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
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z648 := (m.lowC 12 1 [13, 14, 8, 28, 44] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z650 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z655 := (m.upC 13 0 [12, 15, 29] (by decide))
  have Z656 := (m.upC 13 0 [12, 15, 45] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z658 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z659 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z660 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z661 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z662 := (m.upC 13 0 [12, 29, 45] (by decide))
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
  have Z728 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z729 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z731 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z803 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z851 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z905 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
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
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1090 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1093 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1118 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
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
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1160 := (m.upC 22 1 [23, 18, 30] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1162 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1163 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1178 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1208 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1211 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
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
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1334 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1346 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1347 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1396 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1419 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
  have Z1420 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1450 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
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
  have Z1553 := (m.sepC 30 (by decide))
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
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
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
  have Z1694 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1700 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1738 := (m.lowC 33 0 [35, 37, 41, 49, 1] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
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
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1833 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1836 := (m.upC 35 0 [39, 43, 3] (by decide))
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
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1907 := (m.upC 36 1 [37, 52, 4] (by decide))
  have Z1909 := (m.upC 36 1 [38, 32, 52] (by decide))
  have Z1913 := (m.upC 36 1 [38, 52, 4] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1982 := (m.upC 38 0 [39, 34, 46] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1986 := (m.upC 38 0 [39, 46, 6] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1995 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2003 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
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
  have Z2040 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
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
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2123 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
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
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2193 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2216 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2221 := (m.upC 42 1 [43, 46, 58] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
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
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2282 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2284 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2358 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2364 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2367 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2368 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2418 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2419 := (m.upC 46 0 [42, 38, 14] (by decide))
  have Z2420 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2421 := (m.upC 46 0 [38, 62, 14] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2425 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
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
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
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
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2598 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2599 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2600 := (m.upC 49 1 [51, 57, 33] (by decide))
  have Z2601 := (m.upC 49 1 [51, 57, 17] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2633 := (m.upC 50 0 [58, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2639 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2644 := (m.upC 50 1 [51, 54, 58] (by decide))
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2647 := (m.upC 50 1 [51, 58, 34] (by decide))
  have Z2648 := (m.upC 50 1 [51, 58, 18] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2693 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2695 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2697 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2698 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2699 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2700 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2701 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2703 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2704 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2705 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2706 := (m.upC 51 1 [49, 59, 35] (by decide))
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
  have Z2721 := (m.upC 52 0 [53, 54] (by decide))
  have Z2725 := (m.upC 52 0 [53, 20] (by decide))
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
  have Z2753 := (m.sepC 53 (by decide))
  have Z2754 := (m.upC 53 0 [52, 55, 49] (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2760 := (m.upC 53 0 [52, 49, 21] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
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
  have Z2835 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2836 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2844 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2845 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2846 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2848 := (m.upC 54 1 [52, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2914 := (m.upC 56 0 [57, 58] (by decide))
  have Z2918 := (m.upC 56 0 [57, 24] (by decide))
  have Z2922 := (m.upC 56 0 [58, 24] (by decide))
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
  have Z2974 := (m.upC 57 1 [56, 59, 49] (by decide))
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2980 := (m.upC 57 1 [56, 49, 41] (by decide))
  have Z2981 := (m.upC 57 1 [56, 49, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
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
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3086 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3092 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3093 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3110 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3142 := (m.upC 60 1 [62, 56, 52] (by decide))
  have Z3149 := (m.upC 60 1 [56, 52, 28] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3256 := (m.upC 62 1 [58, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3730 := (m.bitC 43 4 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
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
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3906 := (m.poolC true [22] [1, 2] 0 1 (by decide))
  have Z3914 := (m.poolC true [26] [1, 2] 0 1 (by decide))
  have Z3930 := (m.poolC true [38] [1, 2] 0 1 (by decide))
  have Z3934 := (m.poolC true [41] [1, 2] 0 1 (by decide))
  have Z3938 := (m.poolC true [42] [1, 2] 0 1 (by decide))
  have Z3958 := (m.poolC true [55] [1, 2] 0 1 (by decide))
  have Z4050 := (m.poolC true [14, 21] [1] 1 0 (by decide))
  have Z4054 := (m.poolC true [14, 22] [1] 1 0 (by decide))
  have Z4056 := (m.poolC true [14, 22] [2] 0 1 (by decide))
  have Z4058 := (m.poolC true [14, 25] [1] 1 0 (by decide))
  have Z4062 := (m.poolC true [14, 26] [1] 1 0 (by decide))
  have Z4064 := (m.poolC true [14, 26] [2] 0 1 (by decide))
  have Z4066 := (m.poolC true [14, 28] [1] 1 0 (by decide))
  have Z4068 := (m.poolC true [14, 28] [2] 0 1 (by decide))
  have Z4074 := (m.poolC true [14, 37] [1] 1 0 (by decide))
  have Z4080 := (m.poolC true [14, 38] [2] 0 1 (by decide))
  have Z4082 := (m.poolC true [14, 41] [1] 1 0 (by decide))
  have Z4085 := (m.poolC true [14, 42] [1] 0 0 (by decide))
  have Z4087 := (m.poolC true [14, 42] [2] 0 0 (by decide))
  have Z4088 := (m.poolC true [14, 42] [2] 0 1 (by decide))
  have Z4089 := (m.poolC true [14, 44] [1] 0 0 (by decide))
  have Z4090 := (m.poolC true [14, 44] [1] 1 0 (by decide))
  have Z4092 := (m.poolC true [14, 44] [2] 0 1 (by decide))
  have Z4098 := (m.poolC true [14, 49] [1] 1 0 (by decide))
  have Z4102 := (m.poolC true [14, 50] [1] 1 0 (by decide))
  have Z4104 := (m.poolC true [14, 50] [2] 0 1 (by decide))
  have Z4105 := (m.poolC true [14, 55] [1] 0 0 (by decide))
  have Z4106 := (m.poolC true [14, 55] [1] 1 0 (by decide))
  have Z4110 := (m.poolC true [14, 59] [1] 1 0 (by decide))
  have Z4118 := (m.poolC true [14, 62] [1] 1 0 (by decide))
  have Z4120 := (m.poolC true [14, 62] [2] 0 1 (by decide))
  have Z4122 := (m.poolC true [21, 22] [1] 1 0 (by decide))
  have Z4126 := (m.poolC true [21, 25] [1] 1 0 (by decide))
  have Z4130 := (m.poolC true [21, 26] [1] 1 0 (by decide))
  have Z4132 := (m.poolC true [21, 26] [2] 0 1 (by decide))
  have Z4134 := (m.poolC true [21, 28] [1] 1 0 (by decide))
  have Z4142 := (m.poolC true [21, 37] [1] 1 0 (by decide))
  have Z4146 := (m.poolC true [21, 38] [1] 1 0 (by decide))
  have Z4150 := (m.poolC true [21, 41] [1] 1 0 (by decide))
  have Z4153 := (m.poolC true [21, 42] [1] 0 0 (by decide))
  have Z4154 := (m.poolC true [21, 42] [1] 1 0 (by decide))
  have Z4156 := (m.poolC true [21, 42] [2] 0 1 (by decide))
  have Z4158 := (m.poolC true [21, 44] [1] 1 0 (by decide))
  have Z4166 := (m.poolC true [21, 49] [1] 1 0 (by decide))
  have Z4170 := (m.poolC true [21, 50] [1] 1 0 (by decide))
  have Z4173 := (m.poolC true [21, 55] [1] 0 0 (by decide))
  have Z4174 := (m.poolC true [21, 55] [1] 1 0 (by decide))
  have Z4178 := (m.poolC true [21, 59] [1] 1 0 (by decide))
  have Z4186 := (m.poolC true [21, 62] [1] 1 0 (by decide))
  have Z4190 := (m.poolC true [22, 25] [1] 1 0 (by decide))
  have Z4193 := (m.poolC true [22, 26] [1] 0 0 (by decide))
  have Z4194 := (m.poolC true [22, 26] [1] 1 0 (by decide))
  have Z4196 := (m.poolC true [22, 26] [2] 0 1 (by decide))
  have Z4198 := (m.poolC true [22, 28] [1] 1 0 (by decide))
  have Z4200 := (m.poolC true [22, 28] [2] 0 1 (by decide))
  have Z4205 := (m.poolC true [22, 37] [1] 0 0 (by decide))
  have Z4206 := (m.poolC true [22, 37] [1] 1 0 (by decide))
  have Z4212 := (m.poolC true [22, 38] [2] 0 1 (by decide))
  have Z4214 := (m.poolC true [22, 41] [1] 1 0 (by decide))
  have Z4216 := (m.poolC true [22, 41] [2] 0 1 (by decide))
  have Z4217 := (m.poolC true [22, 42] [1] 0 0 (by decide))
  have Z4218 := (m.poolC true [22, 42] [1] 1 0 (by decide))
  have Z4220 := (m.poolC true [22, 42] [2] 0 1 (by decide))
  have Z4221 := (m.poolC true [22, 44] [1] 0 0 (by decide))
  have Z4224 := (m.poolC true [22, 44] [2] 0 1 (by decide))
  have Z4226 := (m.poolC true [22, 47] [1] 1 0 (by decide))
  have Z4230 := (m.poolC true [22, 49] [1] 1 0 (by decide))
  have Z4234 := (m.poolC true [22, 50] [1] 1 0 (by decide))
  have Z4237 := (m.poolC true [22, 55] [1] 0 0 (by decide))
  have Z4238 := (m.poolC true [22, 55] [1] 1 0 (by decide))
  have Z4240 := (m.poolC true [22, 55] [2] 0 1 (by decide))
  have Z4241 := (m.poolC true [22, 59] [1] 0 0 (by decide))
  have Z4242 := (m.poolC true [22, 59] [1] 1 0 (by decide))
  have Z4249 := (m.poolC true [22, 62] [1] 0 0 (by decide))
  have Z4250 := (m.poolC true [22, 62] [1] 1 0 (by decide))
  have Z4252 := (m.poolC true [22, 62] [2] 0 1 (by decide))
  have Z4254 := (m.poolC true [25, 26] [1] 1 0 (by decide))
  have Z4258 := (m.poolC true [25, 28] [1] 1 0 (by decide))
  have Z4266 := (m.poolC true [25, 37] [1] 1 0 (by decide))
  have Z4270 := (m.poolC true [25, 38] [1] 1 0 (by decide))
  have Z4274 := (m.poolC true [25, 41] [1] 1 0 (by decide))
  have Z4275 := (m.poolC true [25, 41] [2] 0 0 (by decide))
  have Z4277 := (m.poolC true [25, 42] [1] 0 0 (by decide))
  have Z4281 := (m.poolC true [25, 44] [1] 0 0 (by decide))
  have Z4282 := (m.poolC true [25, 44] [1] 1 0 (by decide))
  have Z4286 := (m.poolC true [25, 47] [1] 1 0 (by decide))
  have Z4290 := (m.poolC true [25, 49] [1] 1 0 (by decide))
  have Z4292 := (m.poolC true [25, 49] [2] 0 1 (by decide))
  have Z4294 := (m.poolC true [25, 50] [1] 1 0 (by decide))
  have Z4297 := (m.poolC true [25, 55] [1] 0 0 (by decide))
  have Z4298 := (m.poolC true [25, 55] [1] 1 0 (by decide))
  have Z4301 := (m.poolC true [25, 59] [1] 0 0 (by decide))
  have Z4309 := (m.poolC true [25, 62] [1] 0 0 (by decide))
  have Z4310 := (m.poolC true [25, 62] [1] 1 0 (by decide))
  have Z4314 := (m.poolC true [26, 28] [1] 1 0 (by decide))
  have Z4316 := (m.poolC true [26, 28] [2] 0 1 (by decide))
  have Z4321 := (m.poolC true [26, 37] [1] 0 0 (by decide))
  have Z4322 := (m.poolC true [26, 37] [1] 1 0 (by decide))
  have Z4330 := (m.poolC true [26, 41] [1] 1 0 (by decide))
  have Z4333 := (m.poolC true [26, 42] [1] 0 0 (by decide))
  have Z4337 := (m.poolC true [26, 44] [1] 0 0 (by decide))
  have Z4338 := (m.poolC true [26, 44] [1] 1 0 (by decide))
  have Z4340 := (m.poolC true [26, 44] [2] 0 1 (by decide))
  have Z4342 := (m.poolC true [26, 47] [1] 1 0 (by decide))
  have Z4344 := (m.poolC true [26, 47] [2] 0 1 (by decide))
  have Z4346 := (m.poolC true [26, 49] [1] 1 0 (by decide))
  have Z4350 := (m.poolC true [26, 50] [1] 1 0 (by decide))
  have Z4353 := (m.poolC true [26, 55] [1] 0 0 (by decide))
  have Z4354 := (m.poolC true [26, 55] [1] 1 0 (by decide))
  have Z4357 := (m.poolC true [26, 59] [1] 0 0 (by decide))
  have Z4358 := (m.poolC true [26, 59] [1] 1 0 (by decide))
  have Z4365 := (m.poolC true [26, 62] [1] 0 0 (by decide))
  have Z4366 := (m.poolC true [26, 62] [1] 1 0 (by decide))
  have Z4368 := (m.poolC true [26, 62] [2] 0 1 (by decide))
  have Z4374 := (m.poolC true [28, 37] [1] 1 0 (by decide))
  have Z4378 := (m.poolC true [28, 38] [1] 1 0 (by decide))
  have Z4382 := (m.poolC true [28, 41] [1] 1 0 (by decide))
  have Z4388 := (m.poolC true [28, 42] [2] 0 1 (by decide))
  have Z4394 := (m.poolC true [28, 47] [1] 1 0 (by decide))
  have Z4398 := (m.poolC true [28, 49] [1] 1 0 (by decide))
  have Z4400 := (m.poolC true [28, 49] [2] 0 1 (by decide))
  have Z4402 := (m.poolC true [28, 50] [1] 1 0 (by decide))
  have Z4406 := (m.poolC true [28, 55] [1] 1 0 (by decide))
  have Z4409 := (m.poolC true [28, 59] [1] 0 0 (by decide))
  have Z4410 := (m.poolC true [28, 59] [1] 1 0 (by decide))
  have Z4417 := (m.poolC true [28, 62] [1] 0 0 (by decide))
  have Z4418 := (m.poolC true [28, 62] [1] 1 0 (by decide))
  have Z4472 := (m.poolC true [37, 38] [2] 0 1 (by decide))
  have Z4474 := (m.poolC true [37, 41] [1] 1 0 (by decide))
  have Z4480 := (m.poolC true [37, 42] [2] 0 1 (by decide))
  have Z4481 := (m.poolC true [37, 44] [1] 0 0 (by decide))
  have Z4482 := (m.poolC true [37, 44] [1] 1 0 (by decide))
  have Z4484 := (m.poolC true [37, 44] [2] 0 1 (by decide))
  have Z4486 := (m.poolC true [37, 47] [1] 1 0 (by decide))
  have Z4490 := (m.poolC true [37, 49] [1] 1 0 (by decide))
  have Z4494 := (m.poolC true [37, 50] [1] 1 0 (by decide))
  have Z4498 := (m.poolC true [37, 55] [1] 1 0 (by decide))
  have Z4501 := (m.poolC true [37, 59] [1] 0 0 (by decide))
  have Z4502 := (m.poolC true [37, 59] [1] 1 0 (by decide))
  have Z4510 := (m.poolC true [37, 62] [1] 1 0 (by decide))
  have Z4520 := (m.poolC true [38, 42] [2] 0 1 (by decide))
  have Z4521 := (m.poolC true [38, 44] [1] 0 0 (by decide))
  have Z4524 := (m.poolC true [38, 44] [2] 0 1 (by decide))
  have Z4528 := (m.poolC true [38, 47] [2] 0 1 (by decide))
  have Z4538 := (m.poolC true [38, 55] [1] 1 0 (by decide))
  have Z4540 := (m.poolC true [38, 55] [2] 0 1 (by decide))
  have Z4544 := (m.poolC true [38, 59] [2] 0 1 (by decide))
  have Z4552 := (m.poolC true [38, 62] [2] 0 1 (by decide))
  have Z4557 := (m.poolC true [41, 44] [1] 0 0 (by decide))
  have Z4558 := (m.poolC true [41, 44] [1] 1 0 (by decide))
  have Z4562 := (m.poolC true [41, 47] [1] 1 0 (by decide))
  have Z4566 := (m.poolC true [41, 49] [1] 1 0 (by decide))
  have Z4570 := (m.poolC true [41, 50] [1] 1 0 (by decide))
  have Z4573 := (m.poolC true [41, 55] [1] 0 0 (by decide))
  have Z4574 := (m.poolC true [41, 55] [1] 1 0 (by decide))
  have Z4586 := (m.poolC true [41, 62] [1] 1 0 (by decide))
  have Z4589 := (m.poolC true [42, 44] [1] 0 0 (by decide))
  have Z4592 := (m.poolC true [42, 44] [2] 0 1 (by decide))
  have Z4594 := (m.poolC true [42, 47] [1] 1 0 (by decide))
  have Z4596 := (m.poolC true [42, 47] [2] 0 1 (by decide))
  have Z4602 := (m.poolC true [42, 50] [1] 1 0 (by decide))
  have Z4606 := (m.poolC true [42, 55] [1] 1 0 (by decide))
  have Z4608 := (m.poolC true [42, 55] [2] 0 1 (by decide))
  have Z4618 := (m.poolC true [42, 62] [1] 1 0 (by decide))
  have Z4620 := (m.poolC true [42, 62] [2] 0 1 (by decide))
  have Z4622 := (m.poolC true [44, 47] [1] 1 0 (by decide))
  have Z4625 := (m.poolC true [44, 49] [1] 0 0 (by decide))
  have Z4626 := (m.poolC true [44, 49] [1] 1 0 (by decide))
  have Z4628 := (m.poolC true [44, 49] [2] 0 1 (by decide))
  have Z4629 := (m.poolC true [44, 50] [1] 0 0 (by decide))
  have Z4632 := (m.poolC true [44, 50] [2] 0 1 (by decide))
  have Z4636 := (m.poolC true [44, 55] [2] 0 1 (by decide))
  have Z4637 := (m.poolC true [44, 59] [1] 0 0 (by decide))
  have Z4638 := (m.poolC true [44, 59] [1] 1 0 (by decide))
  have Z4645 := (m.poolC true [44, 62] [1] 0 0 (by decide))
  have Z4646 := (m.poolC true [44, 62] [1] 1 0 (by decide))
  have Z4648 := (m.poolC true [44, 62] [2] 0 1 (by decide))
  have Z4654 := (m.poolC true [47, 50] [1] 1 0 (by decide))
  have Z4658 := (m.poolC true [47, 55] [1] 1 0 (by decide))
  have Z4670 := (m.poolC true [47, 62] [1] 1 0 (by decide))
  have Z4672 := (m.poolC true [47, 62] [2] 0 1 (by decide))
  have Z4674 := (m.poolC true [49, 50] [1] 1 0 (by decide))
  have Z4678 := (m.poolC true [49, 55] [1] 1 0 (by decide))
  have Z4682 := (m.poolC true [49, 59] [1] 1 0 (by decide))
  have Z4690 := (m.poolC true [49, 62] [1] 1 0 (by decide))
  have Z4692 := (m.poolC true [49, 62] [2] 0 1 (by decide))
  have Z4694 := (m.poolC true [50, 55] [1] 1 0 (by decide))
  have Z4706 := (m.poolC true [50, 62] [1] 1 0 (by decide))
  have Z4708 := (m.poolC true [50, 62] [2] 0 1 (by decide))
  have Z4717 := (m.poolC true [55, 62] [1] 0 0 (by decide))
  have Z4718 := (m.poolC true [55, 62] [1] 1 0 (by decide))
  have Z4726 := (m.poolC true [59, 62] [1] 1 0 (by decide))
  have Z4904 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [14, 21, 25] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [14, 21, 26] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [14, 21, 28] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [14, 21, 44] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [14, 21, 50] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [14, 21, 59] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [14, 22, 25] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [14, 22, 26] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [14, 22, 28] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [14, 22, 41] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [14, 22, 44] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [14, 22, 59] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [14, 25, 26] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [14, 25, 28] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [14, 25, 38] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [14, 25, 42] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [14, 25, 44] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [14, 25, 49] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [14, 25, 50] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [14, 25, 55] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [14, 25, 62] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [14, 26, 28] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [14, 26, 41] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [14, 26, 42] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [14, 26, 44] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [14, 26, 59] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [14, 28, 37] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [14, 28, 38] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [14, 28, 41] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [14, 28, 42] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [14, 28, 44] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [14, 28, 47] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [14, 28, 49] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [14, 28, 55] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [14, 28, 59] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [14, 28, 62] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [14, 37, 44] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [14, 37, 47] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [14, 38, 42] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [14, 38, 44] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [14, 38, 55] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [14, 41, 44] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [14, 41, 62] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [14, 42, 44] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [14, 42, 47] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [14, 42, 50] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [14, 42, 55] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [14, 44, 47] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [14, 44, 49] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [14, 44, 50] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [14, 44, 55] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [14, 44, 59] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [14, 44, 62] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [14, 47, 49] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [14, 47, 50] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [14, 47, 55] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [14, 50, 55] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [14, 50, 59] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [14, 59, 62] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [21, 22, 28] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [21, 22, 44] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [21, 28, 38] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [21, 28, 42] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [21, 37, 50] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [21, 44, 49] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [21, 50, 55] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [21, 50, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [22, 25, 26] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [22, 25, 28] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [22, 25, 44] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [22, 25, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [22, 25, 62] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [22, 26, 28] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [22, 26, 44] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [22, 28, 37] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [22, 28, 38] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [22, 28, 41] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [22, 28, 42] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [22, 28, 44] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [22, 28, 47] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [22, 28, 49] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [22, 28, 55] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [22, 28, 59] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [22, 28, 62] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [22, 37, 41] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [22, 37, 44] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [22, 37, 49] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [22, 38, 41] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [22, 41, 44] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [22, 42, 44] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [22, 44, 47] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [22, 44, 49] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [22, 44, 55] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [22, 44, 59] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [22, 44, 62] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [22, 49, 62] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [22, 50, 62] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [22, 59, 62] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [25, 28, 38] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [25, 28, 49] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [25, 38, 44] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [26, 37, 44] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [26, 38, 44] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [26, 41, 44] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [26, 44, 55] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [28, 38, 41] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 38, 55] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [28, 42, 49] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [28, 42, 55] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [28, 44, 50] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [37, 38, 44] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [37, 42, 44] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [37, 47, 50] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [38, 41, 44] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [38, 42, 44] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [38, 44, 47] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [38, 44, 49] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [38, 44, 50] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [38, 44, 55] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [38, 44, 59] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [38, 44, 62] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [38, 50, 55] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [38, 55, 62] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [41, 44, 49] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [41, 44, 50] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [41, 44, 62] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [41, 50, 55] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [42, 50, 55] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [44, 49, 55] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [44, 50, 55] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [50, 55, 62] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5958 := (m.poolC false [5, 9] [48] 1 0 (by decide))
  have Z5962 := (m.poolC false [5, 10] [48] 1 0 (by decide))
  have Z5966 := (m.poolC false [5, 12] [48] 1 0 (by decide))
  have Z5970 := (m.poolC false [5, 15] [48] 1 0 (by decide))
  have Z5986 := (m.poolC false [5, 27] [48] 1 0 (by decide))
  have Z5990 := (m.poolC false [5, 29] [48] 1 0 (by decide))
  have Z6006 := (m.poolC false [5, 39] [48] 1 0 (by decide))
  have Z6018 := (m.poolC false [5, 46] [48] 1 0 (by decide))
  have Z6026 := (m.poolC false [5, 63] [48] 1 0 (by decide))
  have Z6028 := (m.poolC false [5, 63] [60] 0 1 (by decide))
  have Z6034 := (m.poolC false [6, 10] [48] 1 0 (by decide))
  have Z6038 := (m.poolC false [6, 12] [48] 1 0 (by decide))
  have Z6040 := (m.poolC false [6, 12] [60] 0 1 (by decide))
  have Z6042 := (m.poolC false [6, 15] [48] 1 0 (by decide))
  have Z6062 := (m.poolC false [6, 29] [48] 1 0 (by decide))
  have Z6078 := (m.poolC false [6, 39] [48] 1 0 (by decide))
  have Z6082 := (m.poolC false [6, 43] [48] 1 0 (by decide))
  have Z6092 := (m.poolC false [6, 46] [60] 0 1 (by decide))
  have Z6098 := (m.poolC false [6, 63] [48] 1 0 (by decide))
  have Z6100 := (m.poolC false [6, 63] [60] 0 1 (by decide))
  have Z6106 := (m.poolC false [9, 12] [48] 1 0 (by decide))
  have Z6110 := (m.poolC false [9, 15] [48] 1 0 (by decide))
  have Z6114 := (m.poolC false [9, 17] [48] 1 0 (by decide))
  have Z6126 := (m.poolC false [9, 27] [48] 1 0 (by decide))
  have Z6130 := (m.poolC false [9, 29] [48] 1 0 (by decide))
  have Z6142 := (m.poolC false [9, 34] [48] 1 0 (by decide))
  have Z6146 := (m.poolC false [9, 39] [48] 1 0 (by decide))
  have Z6158 := (m.poolC false [9, 46] [48] 1 0 (by decide))
  have Z6166 := (m.poolC false [9, 63] [48] 1 0 (by decide))
  have Z6168 := (m.poolC false [9, 63] [60] 0 1 (by decide))
  have Z6170 := (m.poolC false [10, 12] [48] 1 0 (by decide))
  have Z6174 := (m.poolC false [10, 15] [48] 1 0 (by decide))
  have Z6182 := (m.poolC false [10, 18] [48] 1 0 (by decide))
  have Z6194 := (m.poolC false [10, 29] [48] 1 0 (by decide))
  have Z6200 := (m.poolC false [10, 30] [60] 0 1 (by decide))
  have Z6206 := (m.poolC false [10, 34] [48] 1 0 (by decide))
  have Z6210 := (m.poolC false [10, 39] [48] 1 0 (by decide))
  have Z6214 := (m.poolC false [10, 43] [48] 1 0 (by decide))
  have Z6222 := (m.poolC false [10, 46] [48] 1 0 (by decide))
  have Z6230 := (m.poolC false [10, 63] [48] 1 0 (by decide))
  have Z6232 := (m.poolC false [10, 63] [60] 0 1 (by decide))
  have Z6234 := (m.poolC false [12, 15] [48] 1 0 (by decide))
  have Z6236 := (m.poolC false [12, 15] [60] 0 1 (by decide))
  have Z6238 := (m.poolC false [12, 17] [48] 1 0 (by decide))
  have Z6254 := (m.poolC false [12, 29] [48] 1 0 (by decide))
  have Z6260 := (m.poolC false [12, 30] [60] 0 1 (by decide))
  have Z6266 := (m.poolC false [12, 34] [48] 1 0 (by decide))
  have Z6270 := (m.poolC false [12, 39] [48] 1 0 (by decide))
  have Z6274 := (m.poolC false [12, 43] [48] 1 0 (by decide))
  have Z6282 := (m.poolC false [12, 46] [48] 1 0 (by decide))
  have Z6284 := (m.poolC false [12, 46] [60] 0 1 (by decide))
  have Z6290 := (m.poolC false [12, 63] [48] 1 0 (by decide))
  have Z6292 := (m.poolC false [12, 63] [60] 0 1 (by decide))
  have Z6306 := (m.poolC false [15, 27] [48] 1 0 (by decide))
  have Z6310 := (m.poolC false [15, 29] [48] 1 0 (by decide))
  have Z6322 := (m.poolC false [15, 34] [48] 1 0 (by decide))
  have Z6340 := (m.poolC false [15, 46] [60] 0 1 (by decide))
  have Z6346 := (m.poolC false [15, 63] [48] 1 0 (by decide))
  have Z6348 := (m.poolC false [15, 63] [60] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [48] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 27] [48] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 29] [48] 1 0 (by decide))
  have Z6366 := (m.poolC false [17, 30] [48] 1 0 (by decide))
  have Z6370 := (m.poolC false [17, 33] [48] 1 0 (by decide))
  have Z6378 := (m.poolC false [17, 39] [48] 1 0 (by decide))
  have Z6398 := (m.poolC false [17, 63] [48] 1 0 (by decide))
  have Z6410 := (m.poolC false [18, 29] [48] 1 0 (by decide))
  have Z6414 := (m.poolC false [18, 30] [48] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 34] [48] 1 0 (by decide))
  have Z6426 := (m.poolC false [18, 39] [48] 1 0 (by decide))
  have Z6430 := (m.poolC false [18, 43] [48] 1 0 (by decide))
  have Z6446 := (m.poolC false [18, 63] [48] 1 0 (by decide))
  have Z6448 := (m.poolC false [18, 63] [60] 0 1 (by decide))
  have Z6454 := (m.poolC false [23, 29] [48] 1 0 (by decide))
  have Z6490 := (m.poolC false [23, 63] [48] 1 0 (by decide))
  have Z6492 := (m.poolC false [23, 63] [60] 0 1 (by decide))
  have Z6493 := (m.poolC false [27, 29] [48] 0 0 (by decide))
  have Z6494 := (m.poolC false [27, 29] [48] 1 0 (by decide))
  have Z6510 := (m.poolC false [27, 39] [48] 1 0 (by decide))
  have Z6530 := (m.poolC false [27, 63] [48] 1 0 (by decide))
  have Z6532 := (m.poolC false [27, 63] [60] 0 1 (by decide))
  have Z6546 := (m.poolC false [29, 39] [48] 1 0 (by decide))
  have Z6550 := (m.poolC false [29, 43] [48] 1 0 (by decide))
  have Z6558 := (m.poolC false [29, 46] [48] 1 0 (by decide))
  have Z6566 := (m.poolC false [29, 63] [48] 1 0 (by decide))
  have Z6568 := (m.poolC false [29, 63] [60] 0 1 (by decide))
  have Z6578 := (m.poolC false [30, 39] [48] 1 0 (by decide))
  have Z6592 := (m.poolC false [30, 46] [60] 0 1 (by decide))
  have Z6598 := (m.poolC false [30, 63] [48] 1 0 (by decide))
  have Z6600 := (m.poolC false [30, 63] [60] 0 1 (by decide))
  have Z6626 := (m.poolC false [33, 63] [48] 1 0 (by decide))
  have Z6628 := (m.poolC false [33, 63] [60] 0 1 (by decide))
  have Z6630 := (m.poolC false [34, 39] [48] 1 0 (by decide))
  have Z6634 := (m.poolC false [34, 43] [48] 1 0 (by decide))
  have Z6642 := (m.poolC false [34, 46] [48] 1 0 (by decide))
  have Z6650 := (m.poolC false [34, 63] [48] 1 0 (by decide))
  have Z6652 := (m.poolC false [34, 63] [60] 0 1 (by decide))
  have Z6654 := (m.poolC false [39, 43] [48] 1 0 (by decide))
  have Z6662 := (m.poolC false [39, 46] [48] 1 0 (by decide))
  have Z6670 := (m.poolC false [39, 63] [48] 1 0 (by decide))
  have Z6672 := (m.poolC false [39, 63] [60] 0 1 (by decide))
  have Z6678 := (m.poolC false [43, 46] [48] 1 0 (by decide))
  have Z6686 := (m.poolC false [43, 63] [48] 1 0 (by decide))
  have Z6688 := (m.poolC false [43, 63] [60] 0 1 (by decide))
  have Z6708 := (m.poolC false [46, 63] [60] 0 1 (by decide))
  have Z6716 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [5, 6, 18] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [5, 6, 30] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [5, 6, 46] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [5, 6, 63] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [5, 9, 30] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [5, 9, 63] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [5, 10, 12] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [5, 10, 15] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [5, 10, 18] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [5, 10, 27] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [5, 10, 30] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [5, 10, 46] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [5, 10, 63] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [5, 12, 15] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [5, 12, 29] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [5, 12, 46] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [5, 12, 63] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [5, 15, 29] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [5, 15, 46] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [5, 18, 29] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [5, 18, 30] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [5, 23, 30] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [5, 27, 46] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [5, 27, 63] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [5, 29, 30] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [5, 29, 46] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [5, 29, 63] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [5, 30, 46] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [5, 30, 63] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [5, 34, 63] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [5, 43, 63] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [5, 46, 63] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [6, 9, 10] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [6, 9, 12] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [6, 9, 15] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [6, 9, 18] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [6, 9, 30] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [6, 9, 46] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [6, 9, 63] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [6, 10, 12] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [6, 10, 15] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [6, 10, 18] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [6, 10, 29] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [6, 10, 30] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [6, 10, 46] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [6, 10, 63] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [6, 12, 15] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [6, 12, 18] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [6, 12, 29] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [6, 12, 30] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [6, 12, 46] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [6, 12, 63] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [6, 15, 29] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [6, 15, 30] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [6, 15, 46] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [6, 18, 29] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [6, 18, 30] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [6, 18, 63] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [6, 23, 46] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [6, 27, 30] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [6, 27, 34] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [6, 27, 39] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [6, 27, 46] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [6, 27, 63] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [6, 29, 30] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [6, 29, 46] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [6, 29, 63] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [6, 30, 46] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [6, 30, 63] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [6, 33, 63] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [6, 34, 46] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [6, 34, 63] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [6, 43, 46] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [6, 43, 63] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [6, 46, 63] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 10, 18] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 10, 30] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 10, 46] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 10, 63] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [9, 12, 15] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 29] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [9, 12, 30] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [9, 12, 46] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 12, 63] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 29] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 15, 46] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [9, 18, 30] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [9, 18, 63] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [9, 23, 30] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 27, 63] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 29, 30] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 29, 63] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [9, 30, 46] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 30, 63] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [9, 33, 63] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 34, 46] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [9, 39, 46] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 46, 63] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [10, 12, 15] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [10, 12, 29] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [10, 12, 46] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [10, 12, 63] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 29] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [10, 15, 30] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [10, 15, 46] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [10, 15, 63] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [10, 17, 29] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [10, 17, 63] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 29] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [10, 18, 39] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [10, 18, 46] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [10, 18, 63] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [10, 23, 46] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [10, 23, 63] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [10, 27, 29] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [10, 27, 63] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 29, 30] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 29, 46] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 29, 63] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [10, 30, 39] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [10, 30, 63] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [10, 34, 63] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [10, 39, 63] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [10, 43, 46] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [10, 43, 63] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [10, 46, 63] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 29] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [12, 15, 46] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [12, 15, 63] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [12, 17, 63] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 29] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [12, 18, 30] [] 0 0 (by decide))
  have Z7329 := (m.poolC false [12, 18, 46] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [12, 18, 63] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 23, 29] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [12, 23, 30] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [12, 23, 63] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [12, 27, 29] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [12, 27, 46] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [12, 27, 63] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [12, 29, 30] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [12, 29, 46] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [12, 29, 63] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 30, 46] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [12, 30, 63] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [12, 33, 63] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [12, 34, 46] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [12, 34, 63] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [12, 39, 46] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [12, 39, 63] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [12, 43, 63] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [12, 46, 63] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [15, 18, 63] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [15, 23, 63] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 27, 63] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 29, 30] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 29, 46] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 29, 63] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 30, 46] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [15, 30, 63] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [15, 46, 63] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 30] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 29, 46] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 29, 63] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 30, 63] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [17, 43, 63] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [18, 23, 46] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 29, 30] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 29, 63] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 30, 39] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [18, 30, 46] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 30, 63] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 34, 63] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 39, 63] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [18, 43, 46] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [18, 43, 63] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 46, 63] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 29, 30] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [23, 29, 46] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 29, 63] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 30, 46] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 30, 63] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 34, 63] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [23, 43, 46] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 43, 63] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 46, 63] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [27, 29, 30] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [27, 29, 34] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [27, 29, 39] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [27, 29, 63] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [27, 30, 46] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [27, 30, 63] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [27, 33, 46] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [27, 39, 46] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [27, 43, 63] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [27, 46, 63] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [29, 30, 33] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [29, 30, 34] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [29, 30, 39] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [29, 30, 43] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [29, 30, 46] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [29, 30, 63] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [29, 33, 63] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [29, 34, 63] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [29, 39, 63] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [29, 43, 63] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [29, 46, 63] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [30, 34, 63] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [30, 39, 63] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [30, 43, 63] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [30, 46, 63] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [33, 43, 63] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [34, 43, 63] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [34, 46, 63] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [39, 46, 63] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [43, 46, 63] [] 0 0 (by decide))
  intro h14 h46 h62 h64 h78 h79 h91 h94 h96 h109 h116 h126 h128
  have u14 := posOk (f:=f) (i:=14) ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mpr h14)
  have u46 := posOk (f:=f) (i:=46) ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mpr h46)
  have u62 := posOk (f:=f) (i:=62) ((cell (p:=z) (x:=61) (s:=0) (by decide) (by decide)).mpr h62)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u109 := negOk (f:=f) (i:=109) (fun eq => h109 ((cell (p:=z) (x:=44) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := posOk (f:=f) (i:=116) ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mpr h116)
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u4 := Z141
  have u68 := Z142
  have u32 := (R u96 Z1606 96)
  have u110 := (R u46 Z2348 46)
  have u45 := (R u62 (R u46 (R u14 Z2358 14) 46) 62)
  have u48 := (R u62 (R u46 (R u14 Z2364 14) 46) 62)
  have u42 := (R u62 (R u46 (R u14 Z2367 14) 46) 62)
  have u38 := (R u62 (R u46 (R u14 Z2368 14) 46) 62)
  have u52 := (R u116 Z2666 116)
  have u53 := Z2719
  have u117 := Z2720
  have u57 := Z2912
  have u121 := Z2913
  have u61 := (R u62 (R u57 (R u53 Z3110 53) 57) 62)
  have good : Claims4 f s28033 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),(R Z4110 u79 79),(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z966,(R Z5105 u42 42),Z966,Z966⟩,⟨(R u117 Z1909 117),(R Z6558 u94 94),(R u117 Z1909 117),(R u117 Z1909 117)⟩,⟨(R u53 Z2819 53),(R (R Z7672 u64 64) u128 128),(R u53 Z2819 53),(R u53 Z2819 53)⟩⟩,⟨⟨(R u1 Z176 1),Z4309,(R u1 Z176 1),(R u1 Z176 1)⟩,⟨Z1158,(R Z5313 u91 91),Z1158,Z1158⟩,⟨Z2079,(R (R Z6873 u64 64) u128 128),Z2079,Z2079⟩,(R u57 Z3010 57)⟩,⟨⟨(R u65 Z424 65),(R (R Z4589 u45 45) u109 109),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨Z1343,(R (R (R Z5684 u38 38) u45 45) u109 109),Z1343,Z1343⟩,⟨Z2280,Z7073,Z2280,Z2280⟩,Z3489⟩,⟨⟨(R u46 (R u14 Z662 14) 46),(R Z4948 u79 79),(R u46 (R u14 Z662 14) 46),(R u46 (R u14 Z662 14) 46)⟩,⟨(R u96 Z1637 96),(R (R Z6100 u64 64) u128 128),(R u96 Z1637 96),(R u96 Z1637 96)⟩,⟨(R u116 Z2648 116),(R (R Z7331 u64 64) u128 128),(R u116 Z2648 116),(R u116 Z2648 116)⟩,Z3786⟩⟩,⟨⟨⟨(R u65 Z28 65),Z4170,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u68 Z1010 68),(R (R (R Z5149 u42 42) u45 45) u109 109),(R u68 Z1010 68),(R u68 Z1010 68)⟩,⟨Z1982,(R (R Z6670 u64 64) u128 128),Z1982,Z1982⟩,⟨(R (R Z2881 u52 52) u64 64),(R (R Z7722 u64 64) u128 128),(R (R Z2881 u52 52) u64 64),(R (R Z2881 u52 52) u64 64)⟩⟩,⟨⟨Z264,(R Z4354 u91 91),Z264,Z264⟩,⟨(R Z1203 u32 32),(R (R Z5394 u45 45) u109 109),(R Z1203 u32 32),(R Z1203 u32 32)⟩,⟨(R Z2183 u110 110),(R (R Z6916 u64 64) u128 128),(R Z2183 u110 110),(R Z2183 u110 110)⟩,(R Z3075 u64 64)⟩,⟨⟨(R Z492 u78 78),(R (R Z4637 u45 45) u109 109),(R Z492 u78 78),(R Z492 u78 78)⟩,⟨(R u96 Z1431 96),(R (R (R Z5762 u42 42) u45 45) u109 109),(R u96 Z1431 96),(R u96 Z1431 96)⟩,⟨Z2421,Z7142,Z2421,Z2421⟩,Z3566⟩,⟨⟨Z711,(R Z4975 u79 79),Z711,Z711⟩,⟨(R u65 Z1700 65),Z6206,(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨(R u116 Z2709 116),(R (R Z7387 u64 64) u128 128),(R u116 Z2709 116),(R u116 Z2709 116)⟩,Z3854⟩⟩,⟨⟨⟨(R u4 (R u1 Z90 1) 4),Z4217,(R u4 (R u1 Z90 1) 4),(R u4 (R u1 Z90 1) 4)⟩,⟨(R u117 Z1067 117),(R (R Z5212 u42 42) u91 91),(R u117 Z1067 117),(R u117 Z1067 117)⟩,⟨Z2014,(R (R Z6747 u64 64) u128 128),Z2014,Z2014⟩,⟨(R u121 Z2932 121),(R (R Z7786 u64 64) u128 128),(R u121 Z2932 121),(R u121 Z2932 121)⟩⟩,⟨⟨Z330,Z4410,Z330,Z330⟩,⟨Z1231,(R (R (R Z5484 u45 45) u91 91) u109 109),Z1231,Z1231⟩,⟨Z2217,Z6979,Z2217,Z2217⟩,Z3256⟩,⟨⟨(R u4 Z561 4),Z4708,(R u4 Z561 4),(R u4 Z561 4)⟩,⟨Z1487,(R (R (R Z5820 u45 45) u48 48) u109 109),Z1487,Z1487⟩,⟨Z2498,(R Z7205 u94 94),Z2498,Z2498⟩,Z3620⟩,⟨⟨Z729,(R (R (R Z5031 u45 45) u79 79) u109 109),Z729,Z729⟩,⟨Z1771,(R (R Z6290 u64 64) u128 128),Z1771,Z1771⟩,⟨(R u117 Z2740 117),(R Z7512 u94 94),(R u117 Z2740 117),(R u117 Z2740 117)⟩,Z3883⟩⟩,⟨⟨⟨(R u68 Z159 68),(R Z4254 u91 91),(R u68 Z159 68),(R u68 Z159 68)⟩,⟨Z1121,(R Z5252 u38 38),Z1121,Z1121⟩,⟨Z2058,(R (R Z6792 u64 64) u128 128),Z2058,Z2058⟩,(R u57 Z2948 57)⟩,⟨⟨(R u68 Z366 68),Z4520,(R u68 Z366 68),(R u68 Z366 68)⟩,⟨Z1310,(R Z5552 u48 48),Z1310,Z1310⟩,⟨Z2240,Z7028,Z2240,Z2240⟩,Z3382⟩,⟨⟨(R u14 Z602 14),(R (R Z4922 u79 79) u91 91),(R u14 Z602 14),(R u14 Z602 14)⟩,⟨Z1553,Z5970,Z1553,Z1553⟩,⟨(R u116 Z2598 116),Z7260,(R u116 Z2598 116),(R u116 Z2598 116)⟩,Z3721⟩,⟨⟨Z885,Z5072,Z885,Z885⟩,⟨(R u4 Z1833 4),Z6414,(R u4 Z1833 4),(R u4 Z1833 4)⟩,⟨(R u62 (R u53 Z2758 53) 62),(R (R (R Z7596 u64 64) u94 94) u128 128),(R u62 (R u53 Z2758 53) 62),(R u62 (R u53 Z2758 53) 62)⟩,(R Z4066 u79 79)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z4126,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨Z970,Z5111,Z970,Z970⟩,⟨Z1957,Z6592,Z1957,Z1957⟩,⟨(R u117 Z2833 117),(R (R Z7686 u64 64) u128 128),(R u117 Z2833 117),(R u117 Z2833 117)⟩⟩,⟨⟨(R u65 Z207 65),(R (R Z4321 u38 38) u91 91),(R u65 Z207 65),(R u65 Z207 65)⟩,⟨Z1163,(R Z5328 u38 38),Z1163,Z1163⟩,⟨(R u121 Z2112 121),Z6885,(R u121 Z2112 121),(R u121 Z2112 121)⟩,(R u57 Z3014 57)⟩,⟨⟨(R u65 Z431 65),Z4602,(R u65 Z431 65),(R u65 Z431 65)⟩,⟨Z1358,(R (R Z5717 u45 45) u109 109),Z1358,Z1358⟩,⟨Z2285,Z7096,Z2285,Z2285⟩,Z3503⟩,⟨⟨(R u14 Z666 14),(R (R Z4957 u79 79) u91 91),(R u14 Z666 14),(R u14 Z666 14)⟩,⟨(R u96 (R Z1653 u94 94) 96),Z6126,(R u96 (R Z1653 u94 94) 96),(R u96 (R Z1653 u94 94) 96)⟩,⟨(R u116 Z2694 116),(R Z7343 u94 94),(R u116 Z2694 116),(R u116 Z2694 116)⟩,Z3806⟩⟩,⟨⟨⟨(R u65 Z32 65),Z4186,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u116 (R u68 Z1016 68) 116),(R (R Z5166 u45 45) u109 109),(R u116 (R u68 Z1016 68) 116),(R u116 (R u68 Z1016 68) 116)⟩,⟨Z1995,(R (R Z6688 u64 64) u128 128),Z1995,Z1995⟩,⟨(R u116 Z2897 116),(R Z7733 u94 94),(R u116 Z2897 116),(R u116 Z2897 116)⟩⟩,⟨⟨Z277,(R Z4366 u91 91),Z277,Z277⟩,⟨(R u96 Z1210 96),(R (R Z5421 u42 42) u91 91),(R u96 Z1210 96),(R u96 Z1210 96)⟩,⟨(R Z2187 u110 110),Z6923,(R Z2187 u110 110),(R Z2187 u110 110)⟩,(R u116 Z3093 116)⟩,⟨⟨Z515,(R (R Z4648 u45 45) u109 109),Z515,Z515⟩,⟨Z1436,(R (R (R Z5767 u42 42) u45 45) u109 109),Z1436,Z1436⟩,⟨Z2433,Z7160,Z2433,Z2433⟩,Z3575⟩,⟨⟨Z715,(R (R (R Z4995 u38 38) u48 48) u79 79),Z715,Z715⟩,⟨(R Z1736 u42 42),(R (R Z6230 u64 64) u128 128),(R Z1736 u42 42),(R Z1736 u42 42)⟩,⟨(R u116 Z2715 116),(R (R Z7433 u64 64) u128 128),(R u116 Z2715 116),(R u116 Z2715 116)⟩,Z3861⟩⟩,⟨⟨⟨(R u68 (R u65 Z116 65) 68),(R (R Z4224 u45 45) u109 109),(R u68 (R u65 Z116 65) 68),(R u68 (R u65 Z116 65) 68)⟩,⟨Z1087,(R Z5223 u38 38),Z1087,Z1087⟩,⟨Z2023,Z6753,Z2023,Z2023⟩,⟨(R u121 Z2936 121),(R (R Z7807 u64 64) u128 128),(R u121 Z2936 121),(R u121 Z2936 121)⟩⟩,⟨⟨(R u4 Z335 4),(R (R Z4474 u38 38) u42 42),(R u4 Z335 4),(R u4 Z335 4)⟩,⟨(R u57 Z1248 57),(R Z5498 u91 91),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨Z2223,Z6986,Z2223,Z2223⟩,(R Z3260 u128 128)⟩,⟨⟨(R u68 Z574 68),(R Z4904 u79 79),(R u68 Z574 68),(R u68 Z574 68)⟩,⟨(R Z1498 u94 94),(R (R Z5828 u45 45) u109 109),(R Z1498 u94 94),(R Z1498 u94 94)⟩,⟨(R Z2505 u128 128),Z7224,(R Z2505 u128 128),(R Z2505 u128 128)⟩,Z3641⟩,⟨⟨(R u96 Z804 96),(R (R Z5036 u48 48) u79 79),(R u96 Z804 96),(R u96 Z804 96)⟩,⟨Z1805,Z6322,Z1805,Z1805⟩,⟨(R u117 Z2744 117),(R Z7528 u94 94),(R u117 Z2744 117),(R u117 Z2744 117)⟩,Z3906⟩⟩,⟨⟨⟨(R u68 Z163 68),(R Z4274 u42 42),(R u68 Z163 68),(R u68 Z163 68)⟩,⟨(R Z1126 u94 94),(R Z5273 u42 42),(R Z1126 u94 94),(R Z1126 u94 94)⟩,⟨Z2062,Z6809,Z2062,Z2062⟩,(R u57 Z2955 57)⟩,⟨⟨(R u68 Z373 68),Z4538,(R u68 Z373 68),(R u68 Z373 68)⟩,⟨Z1316,(R (R Z5561 u45 45) u109 109),Z1316,Z1316⟩,⟨(R Z2267 u48 48),Z7040,(R Z2267 u48 48),(R Z2267 u48 48)⟩,Z3390⟩,⟨⟨(R (R (R Z649 u78 78) u79 79) u109 109),(R (R Z4930 u48 48) u79 79),(R (R (R Z649 u78 78) u79 79) u109 109),(R (R (R Z649 u78 78) u79 79) u109 109)⟩,⟨Z1567,Z6018,Z1567,Z1567⟩,⟨(R u116 Z2602 116),(R (R Z7282 u64 64) u128 128),(R u116 Z2602 116),(R u116 Z2602 116)⟩,Z3729⟩,⟨⟨Z901,(R (R Z5080 u45 45) u109 109),Z901,Z901⟩,⟨(R u68 Z1853 68),(R (R Z6446 u64 64) u128 128),(R u68 Z1853 68),(R u68 Z1853 68)⟩,⟨(R u117 Z2782 117),(R (R Z7617 u64 64) u128 128),(R u117 Z2782 117),(R u117 Z2782 117)⟩,(R (R Z4082 u42 42) u79 79)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),(R Z4142 u38 38),(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R u4 Z982 4),(R Z5129 u38 38),(R u4 Z982 4),(R u4 Z982 4)⟩,⟨Z1969,(R (R Z6628 u64 64) u128 128),Z1969,Z1969⟩,⟨(R u117 Z2843 117),(R (R (R Z7696 u64 64) u94 94) u128 128),(R u117 Z2843 117),(R u117 Z2843 117)⟩⟩,⟨⟨(R u65 Z214 65),(R (R (R Z4337 u45 45) u91 91) u109 109),(R u65 Z214 65),(R u65 Z214 65)⟩,⟨Z1175,Z5334,Z1175,Z1175⟩,⟨(R u121 Z2125 121),Z6898,(R u121 Z2125 121),(R u121 Z2125 121)⟩,(R u121 Z3028 121)⟩,⟨⟨Z469,Z4620,Z469,Z469⟩,⟨Z1367,(R (R Z5727 u45 45) u109 109),Z1367,Z1367⟩,⟨Z2291,(R (R Z7117 u64 64) u128 128),Z2291,Z2291⟩,Z3538⟩,⟨⟨(R u46 (R u14 Z670 14) 46),(R (R Z4965 u79 79) u91 91),(R u46 (R u14 Z670 14) 46),(R u46 (R u14 Z670 14) 46)⟩,⟨(R (R u96 Z1657 96) u128 128),Z6158,(R (R u96 Z1657 96) u128 128),(R (R u96 Z1657 96) u128 128)⟩,⟨(R u116 Z2699 116),(R Z7359 u94 94),(R u116 Z2699 116),(R u116 Z2699 116)⟩,Z3828⟩⟩,⟨⟨⟨(R u4 (R u1 Z37 1) 4),(R Z4196 u91 91),(R u4 (R u1 Z37 1) 4),(R u4 (R u1 Z37 1) 4)⟩,⟨(R u53 Z1038 53),Z5183,(R u53 Z1038 53),(R u53 Z1038 53)⟩,⟨Z2005,Z6722,Z2005,Z2005⟩,⟨(R Z2909 u128 128),(R Z7738 u94 94),(R Z2909 u128 128),(R Z2909 u128 128)⟩⟩,⟨⟨Z301,(R Z4382 u42 42),Z301,Z301⟩,⟨(R u96 Z1216 96),(R Z5430 u91 91),(R u96 Z1216 96),(R u96 Z1216 96)⟩,⟨Z2193,Z6937,Z2193,Z2193⟩,(R u121 (R u117 Z3149 117) 121)⟩,⟨⟨(R Z541 u79 79),(R Z4672 u48 48),(R Z541 u79 79),(R Z541 u79 79)⟩,⟨Z1447,(R (R Z5790 u45 45) u109 109),Z1447,Z1447⟩,⟨(R (R Z2449 u79 79) u109 109),Z7179,(R (R Z2449 u79 79) u109 109),(R (R Z2449 u79 79) u109 109)⟩,Z3585⟩,⟨⟨Z719,(R (R (R (R Z5013 u42 42) u45 45) u79 79) u109 109),Z719,Z719⟩,⟨Z1746,Z6238,Z1746,Z1746⟩,⟨(R u53 Z2721 53),(R (R (R Z7452 u64 64) u94 94) u128 128),(R u53 Z2721 53),(R u53 Z2721 53)⟩,Z3874⟩⟩,⟨⟨⟨(R u4 Z147 4),Z4237,(R u4 Z147 4),(R u4 Z147 4)⟩,⟨Z1098,(R (R Z5227 u45 45) u109 109),Z1098,Z1098⟩,⟨Z2027,Z6764,Z2027,Z2027⟩,⟨(R u121 Z2940 121),(R (R Z7831 u64 64) u128 128),(R u121 Z2940 121),(R u121 Z2940 121)⟩⟩,⟨⟨(R u4 Z345 4),(R (R (R Z4484 u38 38) u45 45) u109 109),(R u4 Z345 4),(R u4 Z345 4)⟩,⟨(R u121 Z1279 121),(R Z5532 u42 42),(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨Z2232,(R Z6998 u94 94),Z2232,Z2232⟩,Z3335⟩,⟨⟨(R u68 Z583 68),(R (R Z4909 u38 38) u79 79),(R u68 Z583 68),(R u68 Z583 68)⟩,⟨(R u62 Z1507 62),(R Z5843 u48 48),(R u62 Z1507 62),(R u62 Z1507 62)⟩,⟨(R u121 (R u117 Z2538 117) 121),(R Z7238 u94 94),(R u121 (R u117 Z2538 117) 121),(R u121 (R u117 Z2538 117) 121)⟩,Z3651⟩,⟨⟨(R u65 Z843 65),(R Z5047 u79 79),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z1815,Z6350,Z1815,Z1815⟩,⟨(R u117 Z2749 117),(R (R Z7560 u64 64) u128 128),(R u117 Z2749 117),(R u117 Z2749 117)⟩,Z3938⟩⟩,⟨⟨⟨(R u68 Z167 68),(R (R Z4282 u45 45) u109 109),(R u68 Z167 68),(R u68 Z167 68)⟩,⟨Z1134,(R (R Z5288 u45 45) u109 109),Z1134,Z1134⟩,⟨Z2067,Z6836,Z2067,Z2067⟩,(R u121 Z2980 121)⟩,⟨⟨Z384,(R (R (R Z4557 u42 42) u45 45) u109 109),Z384,Z384⟩,⟨Z1329,(R Z5566 u48 48),Z1329,Z1329⟩,⟨Z2271,(R (R Z7052 u64 64) u128 128),Z2271,Z2271⟩,Z3424⟩,⟨⟨(R u14 Z654 14),(R (R Z4937 u79 79) u91 91),(R u14 Z654 14),(R u14 Z654 14)⟩,⟨Z1571,Z6038,Z1571,Z1571⟩,⟨Z2633,(R Z7297 u94 94),Z2633,Z2633⟩,Z3754⟩,⟨⟨Z913,Z5087,Z913,Z913⟩,⟨(R u116 (R u68 Z1860 68) 116),(R (R Z6492 u64 64) u128 128),(R u116 (R u68 Z1860 68) 116),(R u116 (R u68 Z1860 68) 116)⟩,⟨(R u117 Z2789 117),(R (R Z7631 u64 64) u128 128),(R u117 Z2789 117),(R u117 Z2789 117)⟩,(R (R (R Z4089 u45 45) u79 79) u109 109)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z4154,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u68 Z1002 68),(R Z5134 u38 38),(R u68 Z1002 68),(R u68 Z1002 68)⟩,⟨(R Z1974 u110 110),(R (R Z6650 u64 64) u128 128),(R Z1974 u110 110),(R Z1974 u110 110)⟩,⟨(R u117 Z2847 117),Z7709,(R u117 Z2847 117),(R u117 Z2847 117)⟩⟩,⟨⟨Z228,(R (R Z4344 u48 48) u91 91),Z228,Z228⟩,⟨Z1179,(R (R Z5365 u45 45) u109 109),Z1179,Z1179⟩,⟨Z2171,Z6904,Z2171,Z2171⟩,(R Z3050 u91 91)⟩,⟨⟨(R Z487 u78 78),(R (R Z4628 u45 45) u109 109),(R Z487 u78 78),(R Z487 u78 78)⟩,⟨(R Z1415 u32 32),Z5743,(R Z1415 u32 32),(R Z1415 u32 32)⟩,⟨Z2401,(R (R Z7127 u64 64) u128 128),Z2401,Z2401⟩,Z3548⟩,⟨⟨Z707,(R Z4970 u79 79),Z707,Z707⟩,⟨(R u65 Z1689 65),Z6174,(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨(R u116 Z2704 116),(R (R Z7376 u64 64) u128 128),(R u116 Z2704 116),(R u116 Z2704 116)⟩,Z3835⟩⟩,⟨⟨⟨(R u68 (R u65 Z63 65) 68),(R Z4206 u38 38),(R u68 (R u65 Z63 65) 68),(R u68 (R u65 Z63 65) 68)⟩,⟨(R u117 Z1059 117),(R (R Z5200 u45 45) u109 109),(R u117 Z1059 117),(R u117 Z1059 117)⟩,⟨Z2010,Z6733,Z2010,Z2010⟩,⟨(R u57 Z2928 57),(R (R (R Z7758 u64 64) u94 94) u128 128),(R u57 Z2928 57),(R u57 Z2928 57)⟩⟩,⟨⟨Z317,Z4400,Z317,Z317⟩,⟨(R u96 Z1222 96),(R (R (R (R Z5465 u42 42) u45 45) u91 91) u109 109),(R u96 Z1222 96),(R u96 Z1222 96)⟩,⟨Z2204,(R (R Z6958 u64 64) u128 128),Z2204,Z2204⟩,(R (R Z3233 u61 61) u64 64)⟩,⟨⟨(R u4 Z548 4),Z4690,(R u4 Z548 4),(R u4 Z548 4)⟩,⟨(R Z1472 u61 61),Z5807,(R Z1472 u61 61),(R Z1472 u61 61)⟩,⟨(R (R Z2453 u79 79) u109 109),Z7193,(R (R Z2453 u79 79) u109 109),(R (R Z2453 u79 79) u109 109)⟩,Z3593⟩,⟨⟨Z723,(R Z5024 u79 79),Z723,Z723⟩,⟨Z1760,Z6270,Z1760,Z1760⟩,⟨(R (R u53 Z2736 53) u61 61),(R Z7491 u94 94),(R (R u53 Z2736 53) u61 61),(R (R u53 Z2736 53) u61 61)⟩,Z3879⟩⟩,⟨⟨⟨(R u4 Z152 4),Z4242,(R u4 Z152 4),(R u4 Z152 4)⟩,⟨Z1108,Z5232,Z1108,Z1108⟩,⟨Z2040,(R (R Z6778 u64 64) u128 128),Z2040,Z2040⟩,(R u121 Z2944 121)⟩,⟨⟨(R u4 Z352 4),(R Z4498 u38 38),(R u4 Z352 4),(R u4 Z352 4)⟩,⟨Z1299,(R Z5547 u42 42),Z1299,Z1299⟩,⟨Z2236,(R (R Z7015 u64 64) u128 128),Z2236,Z2236⟩,Z3355⟩,⟨⟨(R u68 Z590 68),(R Z4917 u79 79),(R u68 Z590 68),(R u68 Z590 68)⟩,⟨(R u14 Z1517 14),Z5867,(R u14 Z1517 14),(R u14 Z1517 14)⟩,⟨Z2560,(R Z7248 u94 94),Z2560,Z2560⟩,Z3690⟩,⟨⟨Z859,Z5057,Z859,Z859⟩,⟨(R u4 Z1822 4),Z6370,(R u4 Z1822 4),(R u4 Z1822 4)⟩,⟨Z2753,Z7579,Z2753,Z2753⟩,(R Z4056 u79 79)⟩⟩,⟨⟨⟨(R u68 Z171 68),Z4294,(R u68 Z171 68),(R u68 Z171 68)⟩,⟨Z1151,Z5302,Z1151,Z1151⟩,⟨Z2072,(R (R (R Z6847 u64 64) u94 94) u128 128),Z2072,Z2072⟩,(R u57 Z3000 57)⟩,⟨⟨(R u65 Z415 65),(R Z4570 u42 42),(R u65 Z415 65),(R u65 Z415 65)⟩,⟨(R Z1337 u94 94),(R (R (R (R Z5664 u38 38) u42 42) u45 45) u109 109),(R Z1337 u94 94),(R Z1337 u94 94)⟩,⟨Z2275,Z7065,Z2275,Z2275⟩,Z3462⟩,⟨⟨(R u14 Z658 14),(R (R (R Z4944 u45 45) u79 79) u109 109),(R u14 Z658 14),(R u14 Z658 14)⟩,⟨(R u96 Z1583 96),Z6078,(R u96 Z1583 96),(R u96 Z1583 96)⟩,⟨(R u116 Z2644 116),(R (R Z7319 u64 64) u128 128),(R u116 Z2644 116),(R u116 Z2644 116)⟩,Z3776⟩,⟨⟨Z917,(R Z5093 u91 91),Z917,Z917⟩,⟨Z1871,(R (R Z6530 u64 64) u128 128),Z1871,Z1871⟩,⟨(R u53 Z2809 53),(R (R (R Z7651 u64 64) u94 94) u128 128),(R u53 Z2809 53),(R u53 Z2809 53)⟩,(R Z4102 u79 79)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),(R Z4118 u79 79),(R u1 Z7 1),(R u1 Z7 1)⟩,⟨(R Z967 u91 91),Z5106,(R Z967 u91 91),(R Z967 u91 91)⟩,⟨(R u117 Z1913 117),(R (R (R Z6566 u64 64) u94 94) u128 128),(R u117 Z1913 117),(R u117 Z1913 117)⟩,⟨(R u53 Z2820 53),(R (R Z7677 u64 64) u128 128),(R u53 Z2820 53),(R u53 Z2820 53)⟩⟩,⟨⟨(R u1 Z186 1),Z4310,(R u1 Z186 1),(R u1 Z186 1)⟩,⟨Z1160,(R (R Z5315 u38 38) u91 91),Z1160,Z1160⟩,⟨Z2081,(R (R Z6877 u64 64) u128 128),Z2081,Z2081⟩,(R u57 Z3011 57)⟩,⟨⟨(R u65 Z427 65),(R (R Z4592 u45 45) u109 109),(R u65 Z427 65),(R u65 Z427 65)⟩,⟨Z1346,(R (R (R Z5686 u38 38) u45 45) u109 109),Z1346,Z1346⟩,⟨Z2281,Z7079,Z2281,Z2281⟩,Z3493⟩,⟨⟨(R u14 Z663 14),(R Z4951 u79 79),(R u14 Z663 14),(R u14 Z663 14)⟩,⟨(R u96 Z1638 96),Z6106,(R u96 Z1638 96),(R u96 Z1638 96)⟩,⟨(R u116 Z2649 116),(R Z7333 u94 94),(R u116 Z2649 116),(R u116 Z2649 116)⟩,Z3787⟩⟩,⟨⟨⟨(R u65 Z29 65),Z4173,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R u116 (R u68 Z1012 68) 116),(R Z5154 u42 42),(R u116 (R u68 Z1012 68) 116),(R u116 (R u68 Z1012 68) 116)⟩,⟨Z1984,(R (R Z6672 u64 64) u128 128),Z1984,Z1984⟩,⟨(R Z2883 u64 64),Z7724,(R Z2883 u64 64),(R Z2883 u64 64)⟩⟩,⟨⟨Z270,(R Z4357 u91 91),Z270,Z270⟩,⟨(R Z1207 u32 32),(R (R Z5396 u45 45) u109 109),(R Z1207 u32 32),(R Z1207 u32 32)⟩,⟨(R Z2184 u110 110),Z6917,(R Z2184 u110 110),(R Z2184 u110 110)⟩,(R u116 Z3086 116)⟩,⟨⟨Z493,(R (R Z4638 u45 45) u109 109),Z493,Z493⟩,⟨(R u96 Z1432 96),(R (R (R Z5763 u42 42) u45 45) u109 109),(R u96 Z1432 96),(R u96 Z1432 96)⟩,⟨(R (R Z2423 u45 45) u48 48),(R (R Z7144 u64 64) u128 128),(R (R Z2423 u45 45) u48 48),(R (R Z2423 u45 45) u48 48)⟩,Z3568⟩,⟨⟨Z712,(R Z4976 u79 79),Z712,Z712⟩,⟨Z1706,Z6210,Z1706,Z1706⟩,⟨(R u116 Z2710 116),(R (R Z7391 u64 64) u128 128),(R u116 Z2710 116),(R u116 Z2710 116)⟩,Z3858⟩⟩,⟨⟨⟨(R u4 (R u1 Z91 1) 4),Z4218,(R u4 (R u1 Z91 1) 4),(R u4 (R u1 Z91 1) 4)⟩,⟨(R u117 Z1069 117),(R (R (R Z5214 u45 45) u91 91) u109 109),(R u117 Z1069 117),(R u117 Z1069 117)⟩,⟨Z2018,Z6748,Z2018,Z2018⟩,⟨(R u121 Z2933 121),(R (R Z7790 u64 64) u128 128),(R u121 Z2933 121),(R u121 Z2933 121)⟩⟩,⟨⟨(R Z332 u79 79),Z4417,(R Z332 u79 79),(R Z332 u79 79)⟩,⟨Z1235,(R (R (R Z5485 u45 45) u91 91) u109 109),Z1235,Z1235⟩,⟨Z2220,(R (R Z6981 u64 64) u128 128),Z2220,Z2220⟩,Z3257⟩,⟨⟨(R u4 Z563 4),Z4717,(R u4 Z563 4),(R u4 Z563 4)⟩,⟨(R Z1495 u94 94),(R (R (R Z5822 u45 45) u48 48) u109 109),(R Z1495 u94 94),(R Z1495 u94 94)⟩,⟨(R (R Z2501 u110 110) u128 128),(R (R Z7214 u64 64) u128 128),(R (R Z2501 u110 110) u128 128),(R (R Z2501 u110 110) u128 128)⟩,Z3633⟩,⟨⟨Z731,(R (R (R Z5032 u45 45) u79 79) u109 109),Z731,Z731⟩,⟨Z1782,(R (R Z6292 u64 64) u128 128),Z1782,Z1782⟩,⟨(R u117 Z2741 117),Z7516,(R u117 Z2741 117),(R u117 Z2741 117)⟩,Z3884⟩⟩,⟨⟨⟨(R u68 Z160 68),Z4258,(R u68 Z160 68),(R u68 Z160 68)⟩,⟨(R Z1123 u94 94),(R Z5258 u42 42),(R Z1123 u94 94),(R Z1123 u94 94)⟩,⟨Z2059,Z6793,Z2059,Z2059⟩,(R u57 Z2950 57)⟩,⟨⟨(R u68 Z367 68),(R (R Z4521 u45 45) u109 109),(R u68 Z367 68),(R u68 Z367 68)⟩,⟨Z1312,Z5553,Z1312,Z1312⟩,⟨Z2241,(R (R Z7030 u64 64) u128 128),Z2241,Z2241⟩,Z3385⟩,⟨⟨(R (R Z646 u78 78) u79 79),(R Z4923 u79 79),(R (R Z646 u78 78) u79 79),(R (R Z646 u78 78) u79 79)⟩,⟨Z1564,Z5986,Z1564,Z1564⟩,⟨(R u116 Z2599 116),Z7262,(R u116 Z2599 116),(R u116 Z2599 116)⟩,Z3725⟩,⟨⟨Z895,(R Z5073 u91 91),Z895,Z895⟩,⟨(R u4 Z1836 4),Z6422,(R u4 Z1836 4),(R u4 Z1836 4)⟩,⟨(R u53 Z2760 53),Z7599,(R u53 Z2760 53),(R u53 Z2760 53)⟩,(R Z4068 u79 79)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),(R Z4130 u91 91),(R u1 Z13 1),(R u1 Z13 1)⟩,⟨(R u4 Z973 4),Z5112,(R u4 Z973 4),(R u4 Z973 4)⟩,⟨Z1962,(R (R Z6598 u64 64) u128 128),Z1962,Z1962⟩,⟨(R u117 Z2834 117),(R Z7688 u94 94),(R u117 Z2834 117),(R u117 Z2834 117)⟩⟩,⟨⟨(R u65 Z208 65),(R (R Z4322 u38 38) u91 91),(R u65 Z208 65),(R u65 Z208 65)⟩,⟨Z1165,Z5329,Z1165,Z1165⟩,⟨(R u121 Z2117 121),Z6886,(R u121 Z2117 121),(R u121 Z2117 121)⟩,(R u57 Z3015 57)⟩,⟨⟨Z436,Z4606,Z436,Z436⟩,⟨Z1363,(R Z5718 u48 48),Z1363,Z1363⟩,⟨Z2287,Z7098,Z2287,Z2287⟩,Z3528⟩,⟨⟨(R u46 (R u14 Z667 14) 46),(R (R (R (R Z4958 u45 45) u79 79) u91 91) u109 109),(R u46 (R u14 Z667 14) 46),(R u46 (R u14 Z667 14) 46)⟩,⟨(R (R u96 (R Z1654 u94 94) 96) u128 128),(R Z6130 u94 94),(R (R u96 (R Z1654 u94 94) 96) u128 128),(R (R u96 (R Z1654 u94 94) 96) u128 128)⟩,⟨(R u116 Z2695 116),Z7350,(R u116 Z2695 116),(R u116 Z2695 116)⟩,Z3823⟩⟩,⟨⟨⟨(R u65 Z33 65),Z4190,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z1023,(R (R Z5168 u45 45) u109 109),Z1023,Z1023⟩,⟨Z1998,(R (R Z6708 u64 64) u128 128),Z1998,Z1998⟩,⟨(R u116 Z2898 116),(R Z7734 u94 94),(R u116 Z2898 116),(R u116 Z2898 116)⟩⟩,⟨⟨(R Z279 u78 78),(R Z4368 u91 91),(R Z279 u78 78),(R Z279 u78 78)⟩,⟨Z1211,(R (R (R Z5423 u45 45) u91 91) u109 109),Z1211,Z1211⟩,⟨(R Z2188 u110 110),Z6929,(R Z2188 u110 110),(R Z2188 u110 110)⟩,(R u116 Z3098 116)⟩,⟨⟨Z517,(R Z4654 u48 48),Z517,Z517⟩,⟨(R u96 Z1438 96),(R Z5779 u42 42),(R u96 Z1438 96),(R u96 Z1438 96)⟩,⟨Z2435,(R (R Z7171 u64 64) u128 128),Z2435,Z2435⟩,Z3577⟩,⟨⟨Z716,(R Z5003 u79 79),Z716,Z716⟩,⟨(R (R Z1738 u38 38) u42 42),(R (R Z6232 u64 64) u128 128),(R (R Z1738 u38 38) u42 42),(R (R Z1738 u38 38) u42 42)⟩,⟨(R u116 Z2716 116),(R (R Z7443 u64 64) u128 128),(R u116 Z2716 116),(R u116 Z2716 116)⟩,Z3866⟩⟩,⟨⟨⟨(R u68 (R u65 Z117 65) 68),(R Z4226 u48 48),(R u68 (R u65 Z117 65) 68),(R u68 (R u65 Z117 65) 68)⟩,⟨Z1088,Z5224,Z1088,Z1088⟩,⟨Z2024,Z6755,Z2024,Z2024⟩,⟨(R u121 Z2937 121),(R (R Z7811 u64 64) u128 128),(R u121 Z2937 121),(R u121 Z2937 121)⟩⟩,⟨⟨(R u4 Z339 4),(R Z4480 u38 38),(R u4 Z339 4),(R u4 Z339 4)⟩,⟨(R u121 Z1268 121),(R Z5507 u91 91),(R u121 Z1268 121),(R u121 Z1268 121)⟩,⟨Z2224,Z6989,Z2224,Z2224⟩,(R Z3261 u128 128)⟩,⟨⟨(R u68 Z577 68),(R Z4905 u79 79),(R u68 Z577 68),(R u68 Z577 68)⟩,⟨Z1499,(R (R Z5832 u45 45) u109 109),Z1499,Z1499⟩,⟨(R (R Z2506 u110 110) u128 128),(R (R Z7226 u64 64) u128 128),(R (R Z2506 u110 110) u128 128),(R (R Z2506 u110 110) u128 128)⟩,Z3644⟩,⟨⟨(R (R Z806 u78 78) u79 79),(R (R Z5037 u48 48) u79 79),(R (R Z806 u78 78) u79 79),(R (R Z806 u78 78) u79 79)⟩,⟨Z1808,Z6340,Z1808,Z1808⟩,⟨(R u117 Z2745 117),(R (R (R Z7530 u64 64) u94 94) u128 128),(R u117 Z2745 117),(R u117 Z2745 117)⟩,(R Z3914 u91 91)⟩⟩,⟨⟨⟨(R u68 Z164 68),(R Z4275 u42 42),(R u68 Z164 68),(R u68 Z164 68)⟩,⟨(R Z1127 u94 94),(R (R Z5277 u45 45) u109 109),(R Z1127 u94 94),(R Z1127 u94 94)⟩,⟨Z2064,Z6820,Z2064,Z2064⟩,(R u121 Z2974 121)⟩,⟨⟨(R u68 Z377 68),Z4540,(R u68 Z377 68),(R u68 Z377 68)⟩,⟨Z1317,(R (R Z5562 u45 45) u109 109),Z1317,Z1317⟩,⟨(R (R Z2268 u42 42) u48 48),Z7042,(R (R Z2268 u42 42) u48 48),(R (R Z2268 u42 42) u48 48)⟩,Z3413⟩,⟨⟨(R (R Z650 u78 78) u109 109),(R Z4933 u79 79),(R (R Z650 u78 78) u109 109),(R (R Z650 u78 78) u109 109)⟩,⟨Z1568,(R (R Z6026 u64 64) u128 128),Z1568,Z1568⟩,⟨Z2611,Z7284,Z2611,Z2611⟩,Z3730⟩,⟨⟨Z905,(R Z5081 u48 48),Z905,Z905⟩,⟨(R u116 (R u68 Z1854 68) 116),(R (R Z6448 u64 64) u128 128),(R u116 (R u68 Z1854 68) 116),(R u116 (R u68 Z1854 68) 116)⟩,⟨(R u117 Z2783 117),(R (R Z7622 u64 64) u128 128),(R u117 Z2783 117),(R u117 Z2783 117)⟩,(R Z4085 u79 79)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z4146,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R u4 Z984 4),(R (R (R Z5130 u38 38) u45 45) u109 109),(R u4 Z984 4),(R u4 Z984 4)⟩,⟨(R Z1971 u110 110),Z6630,(R Z1971 u110 110),(R Z1971 u110 110)⟩,⟨(R u117 Z2844 117),Z7699,(R u117 Z2844 117),(R u117 Z2844 117)⟩⟩,⟨⟨(R u65 Z218 65),(R (R (R Z4338 u45 45) u91 91) u109 109),(R u65 Z218 65),(R u65 Z218 65)⟩,⟨Z1176,Z5336,Z1176,Z1176⟩,⟨(R Z2131 u109 109),(R (R Z6900 u64 64) u128 128),(R Z2131 u109 109),(R Z2131 u109 109)⟩,(R u121 Z3036 121)⟩,⟨⟨Z470,(R (R (R Z4622 u45 45) u48 48) u109 109),Z470,Z470⟩,⟨Z1394,(R (R Z5728 u45 45) u109 109),Z1394,Z1394⟩,⟨Z2292,(R Z7118 u94 94),Z2292,Z2292⟩,Z3539⟩,⟨⟨(R u46 (R u14 Z671 14) 46),(R (R Z4967 u38 38) u79 79),(R u46 (R u14 Z671 14) 46),(R u46 (R u14 Z671 14) 46)⟩,⟨(R (R u96 (R Z1658 u94 94) 96) u128 128),(R (R Z6166 u64 64) u128 128),(R (R u96 (R Z1658 u94 94) 96) u128 128),(R (R u96 (R Z1658 u94 94) 96) u128 128)⟩,⟨(R u116 Z2700 116),(R (R (R Z7361 u64 64) u94 94) u128 128),(R u116 Z2700 116),(R u116 Z2700 116)⟩,Z3829⟩⟩,⟨⟨⟨(R u4 (R u1 Z38 1) 4),Z4198,(R u4 (R u1 Z38 1) 4),(R u4 (R u1 Z38 1) 4)⟩,⟨(R u117 Z1053 117),Z5186,(R u117 Z1053 117),(R u117 Z1053 117)⟩,⟨Z2007,Z6728,Z2007,Z2007⟩,⟨(R u57 Z2914 57),(R (R (R Z7740 u64 64) u94 94) u128 128),(R u57 Z2914 57),(R u57 Z2914 57)⟩⟩,⟨⟨Z302,Z4388,Z302,Z302⟩,⟨(R u96 Z1217 96),(R (R (R (R Z5446 u38 38) u45 45) u91 91) u109 109),(R u96 Z1217 96),(R u96 Z1217 96)⟩,⟨Z2194,Z6943,Z2194,Z2194⟩,(R (R u62 (R Z3180 u61 61) 62) u64 64)⟩,⟨⟨(R Z543 u91 91),Z4674,(R Z543 u91 91),(R Z543 u91 91)⟩,⟨Z1450,(R (R Z5792 u45 45) u109 109),Z1450,Z1450⟩,⟨(R (R Z2450 u79 79) u109 109),Z7185,(R (R Z2450 u79 79) u109 109),(R (R Z2450 u79 79) u109 109)⟩,Z3586⟩,⟨⟨Z720,(R (R Z5020 u42 42) u79 79),Z720,Z720⟩,⟨Z1749,(R Z6254 u94 94),Z1749,Z1749⟩,⟨(R u53 Z2725 53),Z7458,(R u53 Z2725 53),(R u53 Z2725 53)⟩,Z3875⟩⟩,⟨⟨⟨(R u4 Z148 4),Z4238,(R u4 Z148 4),(R u4 Z148 4)⟩,⟨Z1100,(R Z5228 u48 48),Z1100,Z1100⟩,⟨Z2028,(R Z6769 u94 94),Z2028,Z2028⟩,⟨(R u121 Z2941 121),(R (R Z7841 u64 64) u128 128),(R u121 Z2941 121),(R u121 Z2941 121)⟩⟩,⟨⟨(R u4 Z346 4),(R (R Z4486 u38 38) u48 48),(R u4 Z346 4),(R u4 Z346 4)⟩,⟨(R u121 Z1280 121),Z5538,(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨Z2233,(R (R (R Z7000 u64 64) u94 94) u128 128),Z2233,Z2233⟩,Z3339⟩,⟨⟨(R u68 Z586 68),(R (R (R Z4913 u45 45) u79 79) u109 109),(R u68 Z586 68),(R u68 Z586 68)⟩,⟨(R u14 Z1508 14),(R Z5846 u48 48),(R u14 Z1508 14),(R u14 Z1508 14)⟩,⟨(R u121 (R u117 Z2544 117) 121),Z7242,(R u121 (R u117 Z2544 117) 121),(R u121 (R u117 Z2544 117) 121)⟩,Z3683⟩,⟨⟨(R u65 Z845 65),(R Z5048 u79 79),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨Z1816,Z6358,Z1816,Z1816⟩,⟨(R u117 Z2750 117),Z7575,(R u117 Z2750 117),(R u117 Z2750 117)⟩,Z3958⟩⟩,⟨⟨⟨(R u68 Z168 68),(R Z4286 u48 48),(R u68 Z168 68),(R u68 Z168 68)⟩,⟨Z1135,(R (R Z5289 u45 45) u109 109),Z1135,Z1135⟩,⟨Z2068,(R (R Z6838 u64 64) u128 128),Z2068,Z2068⟩,(R u121 Z2981 121)⟩,⟨⟨Z387,(R (R (R Z4558 u42 42) u45 45) u109 109),Z387,Z387⟩,⟨Z1334,(R Z5568 u48 48),Z1334,Z1334⟩,⟨Z2272,Z7053,Z2272,Z2272⟩,Z3425⟩,⟨⟨(R u14 Z655 14),(R Z4938 u79 79),(R u14 Z655 14),(R u14 Z655 14)⟩,⟨Z1572,Z6040,Z1572,Z1572⟩,⟨(R Z2634 u52 52),Z7298,(R Z2634 u52 52),(R Z2634 u52 52)⟩,Z3756⟩,⟨⟨Z914,(R Z5088 u91 91),Z914,Z914⟩,⟨(R u68 Z1862 68),(R Z6493 u94 94),(R u68 Z1862 68),(R u68 Z1862 68)⟩,⟨Z2806,(R (R Z7642 u64 64) u128 128),Z2806,Z2806⟩,(R (R (R Z4090 u45 45) u79 79) u109 109)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z4156,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R u68 Z1004 68),(R Z5135 u38 38),(R u68 Z1004 68),(R u68 Z1004 68)⟩,⟨(R Z1975 u110 110),(R (R Z6652 u64 64) u128 128),(R Z1975 u110 110),(R Z1975 u110 110)⟩,⟨(R u117 Z2848 117),Z7712,(R u117 Z2848 117),(R u117 Z2848 117)⟩⟩,⟨⟨(R u14 Z242 14),(R Z4346 u91 91),(R u14 Z242 14),(R u14 Z242 14)⟩,⟨Z1180,(R (R (R Z5374 u42 42) u45 45) u109 109),Z1180,Z1180⟩,⟨Z2177,(R Z6907 u94 94),Z2177,Z2177⟩,Z3052⟩,⟨⟨(R Z488 u78 78),(R (R Z4629 u45 45) u109 109),(R Z488 u78 78),(R Z488 u78 78)⟩,⟨Z1418,Z5749,Z1418,Z1418⟩,⟨Z2418,(R Z7128 u94 94),Z2418,Z2418⟩,Z3550⟩,⟨⟨Z708,(R (R (R Z4971 u45 45) u79 79) u109 109),Z708,Z708⟩,⟨(R u65 Z1692 65),Z6182,(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R u116 Z2705 116),Z7380,(R u116 Z2705 116),(R u116 Z2705 116)⟩,Z3837⟩⟩,⟨⟨⟨(R u68 (R u65 Z64 65) 68),Z4212,(R u68 (R u65 Z64 65) 68),(R u68 (R u65 Z64 65) 68)⟩,⟨(R u117 Z1062 117),Z5205,(R u117 Z1062 117),(R u117 Z1062 117)⟩,⟨Z2011,(R Z6738 u94 94),Z2011,Z2011⟩,⟨(R (R u57 Z2929 57) u61 61),(R (R (R Z7762 u64 64) u94 94) u128 128),(R (R u57 Z2929 57) u61 61),(R (R u57 Z2929 57) u61 61)⟩⟩,⟨⟨Z323,Z4402,Z323,Z323⟩,⟨(R u96 Z1223 96),(R (R Z5469 u42 42) u91 91),(R u96 Z1223 96),(R u96 Z1223 96)⟩,⟨Z2207,(R Z6961 u94 94),Z2207,Z2207⟩,(R (R Z3234 u61 61) u64 64)⟩,⟨⟨(R u4 Z554 4),Z4692,(R u4 Z554 4),(R u4 Z554 4)⟩,⟨(R Z1473 u61 61),Z5813,(R Z1473 u61 61),(R Z1473 u61 61)⟩,⟨Z2485,Z7199,Z2485,Z2485⟩,Z3594⟩,⟨⟨Z724,(R Z5025 u79 79),Z724,Z724⟩,⟨Z1761,Z6274,Z1761,Z1761⟩,⟨(R u117 Z2737 117),Z7492,(R u117 Z2737 117),(R u117 Z2737 117)⟩,Z3880⟩⟩,⟨⟨⟨(R u4 Z153 4),Z4249,(R u4 Z153 4),(R u4 Z153 4)⟩,⟨Z1114,Z5234,Z1114,Z1114⟩,⟨(R (R Z2052 u38 38) u48 48),(R Z6783 u94 94),(R (R Z2052 u38 38) u48 48),(R (R Z2052 u38 38) u48 48)⟩,(R u121 Z2945 121)⟩,⟨⟨(R u4 Z353 4),(R Z4501 u38 38),(R u4 Z353 4),(R u4 Z353 4)⟩,⟨Z1300,(R Z5548 u42 42),Z1300,Z1300⟩,⟨Z2237,Z7019,Z2237,Z2237⟩,Z3357⟩,⟨⟨(R u68 Z592 68),(R Z4918 u79 79),(R u68 Z592 68),(R u68 Z592 68)⟩,⟨(R u62 Z1518 62),Z5958,(R u62 Z1518 62),(R u62 Z1518 62)⟩,⟨(R Z2581 u52 52),(R Z7254 u94 94),(R Z2581 u52 52),(R Z2581 u52 52)⟩,Z3691⟩,⟨⟨Z864,Z5059,Z864,Z864⟩,⟨(R u4 Z1825 4),Z6378,(R u4 Z1825 4),(R u4 Z1825 4)⟩,⟨(R u53 Z2754 53),Z7582,(R u53 Z2754 53),(R u53 Z2754 53)⟩,(R Z4058 u79 79)⟩⟩,⟨⟨⟨(R u68 Z172 68),Z4297,(R u68 Z172 68),(R u68 Z172 68)⟩,⟨Z1154,Z5306,Z1154,Z1154⟩,⟨Z2073,Z6853,Z2073,Z2073⟩,(R u57 Z3001 57)⟩,⟨⟨(R u65 Z418 65),(R Z4573 u42 42),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨Z1338,(R (R (R Z5672 u38 38) u45 45) u109 109),Z1338,Z1338⟩,⟨Z2276,(R (R Z7067 u64 64) u128 128),Z2276,Z2276⟩,Z3465⟩,⟨⟨(R u46 (R u14 Z659 14) 46),(R (R Z4945 u48 48) u79 79),(R u46 (R u14 Z659 14) 46),(R u46 (R u14 Z659 14) 46)⟩,⟨(R u96 Z1588 96),Z6082,(R u96 Z1588 96),(R u96 Z1588 96)⟩,⟨(R u116 Z2645 116),(R Z7322 u94 94),(R u116 Z2645 116),(R u116 Z2645 116)⟩,Z3778⟩,⟨⟨Z935,(R (R (R Z5094 u45 45) u91 91) u109 109),Z935,Z935⟩,⟨(R u117 Z1900 117),(R (R Z6532 u64 64) u128 128),(R u117 Z1900 117),(R u117 Z1900 117)⟩,⟨(R u53 Z2810 53),Z7657,(R u53 Z2810 53),(R u53 Z2810 53)⟩,(R Z4104 u79 79)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),(R Z4120 u79 79),(R u1 Z9 1),(R u1 Z9 1)⟩,⟨(R Z968 u91 91),(R Z5108 u48 48),(R Z968 u91 91),(R Z968 u91 91)⟩,⟨(R Z1919 u109 109),(R (R (R Z6568 u64 64) u94 94) u128 128),(R Z1919 u109 109),(R Z1919 u109 109)⟩,⟨(R u53 Z2821 53),Z7679,(R u53 Z2821 53),(R u53 Z2821 53)⟩⟩,⟨⟨(R u65 Z202 65),(R Z4314 u91 91),(R u65 Z202 65),(R u65 Z202 65)⟩,⟨Z1161,(R (R Z5317 u42 42) u91 91),Z1161,Z1161⟩,⟨Z2082,(R (R Z6882 u64 64) u128 128),Z2082,Z2082⟩,(R u57 Z3012 57)⟩,⟨⟨(R u65 Z428 65),(R Z4594 u48 48),(R u65 Z428 65),(R u65 Z428 65)⟩,⟨Z1347,(R (R Z5688 u38 38) u48 48),Z1347,Z1347⟩,⟨Z2282,(R (R Z7081 u64 64) u128 128),Z2282,Z2282⟩,Z3498⟩,⟨⟨(R u14 Z664 14),(R (R Z4952 u79 79) u91 91),(R u14 Z664 14),(R u14 Z664 14)⟩,⟨(R u96 Z1640 96),Z6110,(R u96 Z1640 96),(R u96 Z1640 96)⟩,⟨Z2665,Z7334,Z2665,Z2665⟩,Z3789⟩⟩,⟨⟨⟨(R u65 Z30 65),Z4174,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R u68 Z1013 68),(R (R Z5157 u45 45) u109 109),(R u68 Z1013 68),(R u68 Z1013 68)⟩,⟨Z1986,Z6678,Z1986,Z1986⟩,⟨(R u116 Z2892 116),(R (R Z7726 u64 64) u128 128),(R u116 Z2892 116),(R u116 Z2892 116)⟩⟩,⟨⟨(R Z275 u78 78),(R Z4358 u91 91),(R Z275 u78 78),(R Z275 u78 78)⟩,⟨(R Z1208 u32 32),(R Z5402 u48 48),(R Z1208 u32 32),(R Z1208 u32 32)⟩,⟨(R Z2185 u110 110),Z6919,(R Z2185 u110 110),(R Z2185 u110 110)⟩,(R u116 Z3087 116)⟩,⟨⟨Z512,(R (R Z4645 u45 45) u109 109),Z512,Z512⟩,⟨(R u96 Z1433 96),(R (R (R Z5764 u42 42) u45 45) u109 109),(R u96 Z1433 96),(R u96 Z1433 96)⟩,⟨(R (R Z2425 u45 45) u48 48),(R (R Z7151 u64 64) u128 128),(R (R Z2425 u45 45) u48 48),(R (R Z2425 u45 45) u48 48)⟩,Z3570⟩,⟨⟨Z713,(R Z4978 u79 79),Z713,Z713⟩,⟨Z1712,Z6214,Z1712,Z1712⟩,⟨(R u116 Z2713 116),(R (R Z7396 u64 64) u128 128),(R u116 Z2713 116),(R u116 Z2713 116)⟩,Z3859⟩⟩,⟨⟨⟨(R u4 (R u1 Z92 1) 4),Z4220,(R u4 (R u1 Z92 1) 4),(R u4 (R u1 Z92 1) 4)⟩,⟨Z1070,(R (R Z5215 u48 48) u91 91),Z1070,Z1070⟩,⟨Z2020,Z6749,Z2020,Z2020⟩,⟨(R u121 Z2934 121),(R (R Z7795 u64 64) u128 128),(R u121 Z2934 121),(R u121 Z2934 121)⟩⟩,⟨⟨(R Z333 u79 79),Z4418,(R Z333 u79 79),(R Z333 u79 79)⟩,⟨(R u57 Z1239 57),(R (R (R Z5487 u45 45) u91 91) u109 109),(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨Z2221,Z6983,Z2221,Z2221⟩,(R Z3258 u128 128)⟩,⟨⟨(R u4 Z564 4),Z4718,(R u4 Z564 4),(R u4 Z564 4)⟩,⟨(R Z1496 u94 94),(R (R Z5824 u45 45) u109 109),(R Z1496 u94 94),(R Z1496 u94 94)⟩,⟨(R (R Z2503 u110 110) u128 128),(R Z7217 u94 94),(R (R Z2503 u110 110) u128 128),(R (R Z2503 u110 110) u128 128)⟩,Z3635⟩,⟨⟨Z758,(R (R (R Z5033 u45 45) u79 79) u109 109),Z758,Z758⟩,⟨Z1787,Z6306,Z1787,Z1787⟩,⟨(R u117 Z2742 117),(R (R Z7521 u64 64) u128 128),(R u117 Z2742 117),(R u117 Z2742 117)⟩,Z3885⟩⟩,⟨⟨⟨(R u68 Z161 68),(R Z4266 u38 38),(R u68 Z161 68),(R u68 Z161 68)⟩,⟨(R Z1124 u94 94),(R (R (R Z5269 u42 42) u45 45) u109 109),(R Z1124 u94 94),(R Z1124 u94 94)⟩,⟨Z2060,(R (R Z6805 u64 64) u128 128),Z2060,Z2060⟩,(R u62 (R u57 Z2951 57) 62)⟩,⟨⟨(R u68 Z371 68),(R (R Z4524 u45 45) u109 109),(R u68 Z371 68),(R u68 Z371 68)⟩,⟨Z1313,Z5555,Z1313,Z1313⟩,⟨Z2242,(R (R Z7035 u64 64) u128 128),Z2242,Z2242⟩,Z3386⟩,⟨⟨(R (R (R Z647 u78 78) u79 79) u109 109),(R (R Z4927 u42 42) u79 79),(R (R (R Z647 u78 78) u79 79) u109 109),(R (R (R Z647 u78 78) u79 79) u109 109)⟩,⟨Z1565,(R Z5990 u94 94),Z1565,Z1565⟩,⟨(R u116 Z2600 116),(R (R Z7264 u64 64) u128 128),(R u116 Z2600 116),(R u116 Z2600 116)⟩,Z3726⟩,⟨⟨Z897,Z5074,Z897,Z897⟩,⟨(R u68 Z1848 68),Z6426,(R u68 Z1848 68),(R u68 Z1848 68)⟩,⟨(R u62 (R u53 Z2762 53) 62),Z7602,(R u62 (R u53 Z2762 53) 62),(R u62 (R u53 Z2762 53) 62)⟩,(R (R Z4074 u38 38) u79 79)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),(R Z4132 u91 91),(R u1 Z14 1),(R u1 Z14 1)⟩,⟨(R u4 Z976 4),Z5114,(R u4 Z976 4),(R u4 Z976 4)⟩,⟨Z1963,(R (R Z6600 u64 64) u128 128),Z1963,Z1963⟩,⟨(R u117 Z2835 117),(R Z7690 u94 94),(R u117 Z2835 117),(R u117 Z2835 117)⟩⟩,⟨⟨(R u65 Z212 65),(R (R Z4330 u42 42) u91 91),(R u65 Z212 65),(R u65 Z212 65)⟩,⟨Z1169,(R (R Z5332 u45 45) u109 109),Z1169,Z1169⟩,⟨(R u121 Z2119 121),Z6888,(R u121 Z2119 121),(R u121 Z2119 121)⟩,(R u121 Z3026 121)⟩,⟨⟨Z440,Z4608,Z440,Z440⟩,⟨Z1364,(R (R (R Z5725 u45 45) u48 48) u109 109),Z1364,Z1364⟩,⟨Z2289,(R (R Z7106 u64 64) u128 128),Z2289,Z2289⟩,Z3534⟩,⟨⟨(R u46 (R u14 Z668 14) 46),(R (R (R Z4959 u48 48) u79 79) u91 91),(R u46 (R u14 Z668 14) 46),(R u46 (R u14 Z668 14) 46)⟩,⟨(R (R u96 (R Z1655 u94 94) 96) u128 128),Z6142,(R (R u96 (R Z1655 u94 94) 96) u128 128),(R (R u96 (R Z1655 u94 94) 96) u128 128)⟩,⟨(R u116 Z2697 116),(R (R Z7352 u64 64) u128 128),(R u116 Z2697 116),(R u116 Z2697 116)⟩,Z3826⟩⟩,⟨⟨⟨(R u65 Z34 65),(R Z4193 u91 91),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R u53 Z1027 53),(R (R Z5171 u45 45) u109 109),(R u53 Z1027 53),(R u53 Z1027 53)⟩,⟨Z2003,Z6716,Z2003,Z2003⟩,⟨Z2901,(R Z7735 u94 94),Z2901,Z2901⟩⟩,⟨⟨(R Z280 u78 78),(R Z4374 u38 38),(R Z280 u78 78),(R Z280 u78 78)⟩,⟨Z1212,(R (R Z5424 u48 48) u91 91),Z1212,Z1212⟩,⟨Z2189,(R (R Z6931 u64 64) u128 128),Z2189,Z2189⟩,(R Z3101 u128 128)⟩,⟨⟨Z523,(R Z4658 u48 48),Z523,Z523⟩,⟨(R u96 Z1439 96),(R Z5785 u42 42),(R u96 Z1439 96),(R u96 Z1439 96)⟩,⟨Z2444,Z7173,Z2444,Z2444⟩,Z3579⟩,⟨⟨Z717,(R (R (R Z5004 u45 45) u79 79) u109 109),Z717,Z717⟩,⟨Z1743,Z6234,Z1743,Z1743⟩,⟨(R u116 Z2717 116),(R Z7444 u94 94),(R u116 Z2717 116),(R u116 Z2717 116)⟩,Z3868⟩⟩,⟨⟨⟨(R u68 (R u65 Z118 65) 68),Z4230,(R u68 (R u65 Z118 65) 68),(R u68 (R u65 Z118 65) 68)⟩,⟨Z1090,(R Z5225 u42 42),Z1090,Z1090⟩,⟨Z2025,Z6761,Z2025,Z2025⟩,⟨(R u121 Z2938 121),(R (R Z7822 u64 64) u128 128),(R u121 Z2938 121),(R u121 Z2938 121)⟩⟩,⟨⟨(R u4 Z340 4),(R (R (R Z4481 u38 38) u45 45) u109 109),(R u4 Z340 4),(R u4 Z340 4)⟩,⟨(R u121 Z1270 121),(R (R Z5522 u38 38) u42 42),(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨Z2225,(R (R Z6991 u64 64) u128 128),Z2225,Z2225⟩,Z3263⟩,⟨⟨(R u68 Z580 68),(R (R Z4906 u79 79) u91 91),(R u68 Z580 68),(R u68 Z580 68)⟩,⟨Z1505,(R (R Z5834 u45 45) u109 109),Z1505,Z1505⟩,⟨(R u57 (R u53 Z2512 53) 57),Z7235,(R u57 (R u53 Z2512 53) 57),(R u57 (R u53 Z2512 53) 57)⟩,Z3645⟩,⟨⟨(R u1 Z814 1),(R (R Z5038 u48 48) u79 79),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z1813,(R (R Z6346 u64 64) u128 128),Z1813,Z1813⟩,⟨(R u117 Z2747 117),(R (R Z7538 u64 64) u128 128),(R u117 Z2747 117),(R u117 Z2747 117)⟩,Z3930⟩⟩,⟨⟨⟨(R u68 Z165 68),Z4277,(R u68 Z165 68),(R u68 Z165 68)⟩,⟨(R Z1128 u94 94),(R (R (R Z5285 u45 45) u48 48) u109 109),(R Z1128 u94 94),(R Z1128 u94 94)⟩,⟨Z2065,(R (R Z6828 u64 64) u128 128),Z2065,Z2065⟩,(R u121 Z2975 121)⟩,⟨⟨(R u68 Z378 68),Z4544,(R u68 Z378 68),(R u68 Z378 68)⟩,⟨Z1322,(R (R Z5563 u45 45) u109 109),Z1322,Z1322⟩,⟨Z2269,Z7044,Z2269,Z2269⟩,Z3417⟩,⟨⟨(R (R Z651 u79 79) u109 109),(R Z4934 u79 79),(R (R Z651 u79 79) u109 109),(R (R Z651 u79 79) u109 109)⟩,⟨Z1569,(R (R Z6028 u64 64) u128 128),Z1569,Z1569⟩,⟨Z2613,(R (R Z7286 u64 64) u128 128),Z2613,Z2613⟩,Z3732⟩,⟨⟨Z908,Z5082,Z908,Z908⟩,⟨(R u68 Z1857 68),(R Z6454 u94 94),(R u68 Z1857 68),(R u68 Z1857 68)⟩,⟨(R u117 Z2785 117),Z7624,(R u117 Z2785 117),(R u117 Z2785 117)⟩,(R Z4087 u79 79)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R Z4150 u42 42),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u4 Z987 4),(R (R Z5131 u38 38) u48 48),(R u4 Z987 4),(R u4 Z987 4)⟩,⟨(R Z1972 u110 110),Z6634,(R Z1972 u110 110),(R Z1972 u110 110)⟩,⟨(R u117 Z2845 117),Z7702,(R u117 Z2845 117),(R u117 Z2845 117)⟩⟩,⟨⟨(R u65 Z219 65),(R (R (R Z4340 u45 45) u91 91) u109 109),(R u65 Z219 65),(R u65 Z219 65)⟩,⟨Z1177,Z5339,Z1177,Z1177⟩,⟨Z2164,Z6901,Z2164,Z2164⟩,(R u121 Z3037 121)⟩,⟨⟨Z476,(R (R Z4625 u45 45) u109 109),Z476,Z476⟩,⟨Z1396,(R (R Z5729 u45 45) u109 109),Z1396,Z1396⟩,⟨Z2293,Z7119,Z2293,Z2293⟩,Z3540⟩,⟨⟨(R u46 (R u14 Z672 14) 46),(R Z4968 u79 79),(R u46 (R u14 Z672 14) 46),(R u46 (R u14 Z672 14) 46)⟩,⟨Z1659,(R (R Z6168 u64 64) u128 128),Z1659,Z1659⟩,⟨(R u116 Z2701 116),Z7367,(R u116 Z2701 116),(R u116 Z2701 116)⟩,Z3830⟩⟩,⟨⟨⟨(R u4 (R u1 Z39 1) 4),Z4200,(R u4 (R u1 Z39 1) 4),(R u4 (R u1 Z39 1) 4)⟩,⟨(R u117 Z1056 117),(R Z5193 u91 91),(R u117 Z1056 117),(R u117 Z1056 117)⟩,⟨Z2008,(R (R Z6730 u64 64) u128 128),Z2008,Z2008⟩,⟨(R u57 Z2918 57),(R (R (R Z7747 u64 64) u94 94) u128 128),(R u57 Z2918 57),(R u57 Z2918 57)⟩⟩,⟨⟨Z303,(R Z4394 u48 48),Z303,Z303⟩,⟨Z1218,(R (R (R Z5447 u38 38) u48 48) u91 91),Z1218,Z1218⟩,⟨Z2196,(R (R Z6945 u64 64) u128 128),Z2196,Z2196⟩,Z3211⟩,⟨⟨(R (R Z544 u79 79) u91 91),Z4678,(R (R Z544 u79 79) u91 91),(R (R Z544 u79 79) u91 91)⟩,⟨(R Z1469 u61 61),(R (R Z5793 u45 45) u109 109),(R Z1469 u61 61),(R Z1469 u61 61)⟩,⟨(R (R Z2451 u79 79) u109 109),(R (R Z7187 u64 64) u128 128),(R (R Z2451 u79 79) u109 109),(R (R Z2451 u79 79) u109 109)⟩,Z3589⟩,⟨⟨Z721,(R (R (R Z5021 u45 45) u79 79) u109 109),Z721,Z721⟩,⟨Z1750,Z6260,Z1750,Z1750⟩,⟨(R u53 Z2729 53),(R (R Z7460 u64 64) u128 128),(R u53 Z2729 53),(R u53 Z2729 53)⟩,Z3876⟩⟩,⟨⟨⟨(R u4 Z149 4),Z4240,(R u4 Z149 4),(R u4 Z149 4)⟩,⟨Z1103,Z5229,Z1103,Z1103⟩,⟨Z2029,Z6770,Z2029,Z2029⟩,⟨(R u121 Z2942 121),(R (R Z7847 u64 64) u128 128),(R u121 Z2942 121),(R u121 Z2942 121)⟩⟩,⟨⟨(R u4 Z347 4),(R Z4490 u38 38),(R u4 Z347 4),(R u4 Z347 4)⟩,⟨(R Z1282 u91 91),(R (R (R Z5543 u42 42) u45 45) u109 109),(R Z1282 u91 91),(R Z1282 u91 91)⟩,⟨Z2234,Z7006,Z2234,Z2234⟩,Z3341⟩,⟨⟨(R u68 Z587 68),(R (R Z4914 u48 48) u79 79),(R u68 Z587 68),(R u68 Z587 68)⟩,⟨(R u62 Z1509 62),Z5856,(R u62 Z1509 62),(R u62 Z1509 62)⟩,⟨(R u121 (R u117 Z2550 117) 121),Z7245,(R u121 (R u117 Z2550 117) 121),(R u121 (R u117 Z2550 117) 121)⟩,Z3684⟩,⟨⟨(R u65 Z849 65),(R Z5053 u79 79),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1817,(R Z6362 u94 94),Z1817,Z1817⟩,⟨(R u117 Z2751 117),(R (R Z7577 u64 64) u128 128),(R u117 Z2751 117),(R u117 Z2751 117)⟩,(R Z4050 u79 79)⟩⟩,⟨⟨⟨(R u68 Z169 68),Z4290,(R u68 Z169 68),(R u68 Z169 68)⟩,⟨Z1137,(R (R Z5291 u45 45) u109 109),Z1137,Z1137⟩,⟨Z2070,(R Z6839 u94 94),Z2070,Z2070⟩,(R u121 Z2982 121)⟩,⟨⟨(R u1 Z389 1),(R (R Z4562 u42 42) u48 48),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R Z1335 u94 94),(R Z5571 u48 48),(R Z1335 u94 94),(R Z1335 u94 94)⟩,⟨Z2273,(R Z7058 u94 94),Z2273,Z2273⟩,Z3427⟩,⟨⟨(R u46 (R u14 Z656 14) 46),(R Z4941 u79 79),(R u46 (R u14 Z656 14) 46),(R u46 (R u14 Z656 14) 46)⟩,⟨Z1573,Z6042,Z1573,Z1573⟩,⟨(R Z2635 u52 52),Z7304,(R Z2635 u52 52),(R Z2635 u52 52)⟩,Z3763⟩,⟨⟨Z915,(R (R Z5090 u38 38) u91 91),Z915,Z915⟩,⟨(R u116 (R u68 Z1863 68) 116),(R Z6494 u94 94),(R u116 (R u68 Z1863 68) 116),(R u116 (R u68 Z1863 68) 116)⟩,⟨(R u53 Z2807 53),(R Z7643 u94 94),(R u53 Z2807 53),(R u53 Z2807 53)⟩,(R (R (R Z4092 u45 45) u79 79) u109 109)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R (R Z4158 u45 45) u109 109),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u116 (R u68 Z1006 68) 116),(R Z5137 u38 38),(R u116 (R u68 Z1006 68) 116),(R u116 (R u68 Z1006 68) 116)⟩,⟨(R Z1976 u110 110),Z6654,(R Z1976 u110 110),(R Z1976 u110 110)⟩,⟨Z2859,Z7715,Z2859,Z2859⟩⟩,⟨⟨(R Z251 u38 38),(R Z4350 u91 91),(R Z251 u38 38),(R Z251 u38 38)⟩,⟨Z1182,(R (R Z5382 u45 45) u109 109),Z1182,Z1182⟩,⟨Z2178,Z6908,Z2178,Z2178⟩,(R (R Z3073 u52 52) u64 64)⟩,⟨⟨Z490,(R (R Z4632 u45 45) u109 109),Z490,Z490⟩,⟨(R Z1419 u32 32),(R (R (R Z5753 u42 42) u45 45) u109 109),(R Z1419 u32 32),(R Z1419 u32 32)⟩,⟨Z2419,(R Z7131 u94 94),Z2419,Z2419⟩,Z3563⟩,⟨⟨Z709,(R (R Z4972 u48 48) u79 79),Z709,Z709⟩,⟨(R u65 Z1694 65),(R Z6194 u94 94),(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨(R u116 Z2706 116),(R (R Z7382 u64 64) u128 128),(R u116 Z2706 116),(R u116 Z2706 116)⟩,Z3839⟩⟩,⟨⟨⟨(R u68 (R u65 Z65 65) 68),(R Z4214 u42 42),(R u68 (R u65 Z65 65) 68),(R u68 (R u65 Z65 65) 68)⟩,⟨(R u117 Z1064 117),Z5207,(R u117 Z1064 117),(R u117 Z1064 117)⟩,⟨Z2012,Z6739,Z2012,Z2012⟩,⟨(R u121 Z2930 121),(R (R (R Z7767 u64 64) u94 94) u128 128),(R u121 Z2930 121),(R u121 Z2930 121)⟩⟩,⟨⟨(R Z328 u79 79),Z4406,(R Z328 u79 79),(R Z328 u79 79)⟩,⟨(R u96 Z1226 96),(R (R (R Z5473 u45 45) u91 91) u109 109),(R u96 Z1226 96),(R u96 Z1226 96)⟩,⟨Z2215,Z6962,Z2215,Z2215⟩,(R (R Z3235 u61 61) u64 64)⟩,⟨⟨(R u4 Z555 4),Z4694,(R u4 Z555 4),(R u4 Z555 4)⟩,⟨Z1484,(R (R (R Z5818 u45 45) u48 48) u109 109),Z1484,Z1484⟩,⟨Z2487,(R (R Z7201 u64 64) u128 128),Z2487,Z2487⟩,Z3596⟩,⟨⟨Z725,(R (R (R (R Z5029 u45 45) u48 48) u79 79) u109 109),Z725,Z725⟩,⟨Z1762,Z6282,Z1762,Z1762⟩,⟨(R u117 Z2738 117),(R (R Z7500 u64 64) u128 128),(R u117 Z2738 117),(R u117 Z2738 117)⟩,Z3881⟩⟩,⟨⟨⟨(R u4 Z154 4),Z4250,(R u4 Z154 4),(R u4 Z154 4)⟩,⟨Z1115,(R (R Z5248 u38 38) u42 42),Z1115,Z1115⟩,⟨(R Z2055 u48 48),Z6784,(R Z2055 u48 48),(R Z2055 u48 48)⟩,Z2946⟩,⟨⟨(R u68 Z361 68),(R Z4502 u38 38),(R u68 Z361 68),(R u68 Z361 68)⟩,⟨Z1302,(R Z5550 u42 42),Z1302,Z1302⟩,⟨Z2238,(R (R Z7021 u64 64) u128 128),Z2238,Z2238⟩,Z3359⟩,⟨⟨Z595,(R Z4920 u79 79),Z595,Z595⟩,⟨(R u62 (R u14 Z1519 14) 62),Z5962,(R u62 (R u14 Z1519 14) 62),(R u62 (R u14 Z1519 14) 62)⟩,⟨(R Z2582 u52 52),(R (R (R Z7256 u64 64) u94 94) u128 128),(R Z2582 u52 52),(R Z2582 u52 52)⟩,Z3692⟩,⟨⟨Z877,(R Z5061 u38 38),Z877,Z877⟩,⟨(R u4 Z1827 4),(R (R Z6398 u64 64) u128 128),(R u4 Z1827 4),(R u4 Z1827 4)⟩,⟨(R u62 (R u53 Z2755 53) 62),(R (R Z7587 u64 64) u128 128),(R u62 (R u53 Z2755 53) 62),(R u62 (R u53 Z2755 53) 62)⟩,(R (R Z4062 u79 79) u91 91)⟩⟩,⟨⟨⟨(R u68 Z173 68),Z4298,(R u68 Z173 68),(R u68 Z173 68)⟩,⟨Z1155,Z5309,Z1155,Z1155⟩,⟨Z2076,(R (R Z6855 u64 64) u128 128),Z2076,Z2076⟩,(R u57 Z3002 57)⟩,⟨⟨(R u65 Z421 65),(R Z4574 u42 42),(R u65 Z421 65),(R u65 Z421 65)⟩,⟨(R Z1339 u94 94),(R (R (R (R Z5680 u38 38) u45 45) u48 48) u109 109),(R Z1339 u94 94),(R Z1339 u94 94)⟩,⟨Z2278,Z7069,Z2278,Z2278⟩,Z3467⟩,⟨⟨(R u14 Z660 14),(R Z4946 u79 79),(R u14 Z660 14),(R u14 Z660 14)⟩,⟨Z1594,Z6092,Z1594,Z1594⟩,⟨(R u116 Z2646 116),Z7323,(R u116 Z2646 116),(R u116 Z2646 116)⟩,Z3780⟩,⟨⟨Z938,(R Z5101 u91 91),Z938,Z938⟩,⟨(R u117 Z1903 117),(R Z6546 u94 94),(R u117 Z1903 117),(R u117 Z1903 117)⟩,⟨(R u53 Z2817 53),(R (R Z7659 u64 64) u128 128),(R u53 Z2817 53),(R u53 Z2817 53)⟩,(R Z4105 u79 79)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z11 1),Z4122,(R u1 Z11 1),(R u1 Z11 1)⟩,⟨(R Z969 u91 91),Z5109,(R Z969 u91 91),(R Z969 u91 91)⟩,⟨Z1954,Z6578,Z1954,Z1954⟩,⟨(R u53 Z2822 53),(R (R Z7681 u64 64) u128 128),(R u53 Z2822 53),(R u53 Z2822 53)⟩⟩,⟨⟨(R u65 Z206 65),(R Z4316 u91 91),(R u65 Z206 65),(R u65 Z206 65)⟩,⟨Z1162,(R Z5326 u91 91),Z1162,Z1162⟩,⟨Z2083,Z6884,Z2083,Z2083⟩,(R u57 Z3013 57)⟩,⟨⟨(R u65 Z430 65),(R Z4596 u48 48),(R u65 Z430 65),(R u65 Z430 65)⟩,⟨Z1349,(R (R (R Z5709 u42 42) u45 45) u109 109),Z1349,Z1349⟩,⟨Z2284,Z7089,Z2284,Z2284⟩,Z3501⟩,⟨⟨(R u46 (R u14 Z665 14) 46),(R (R (R Z4956 u42 42) u79 79) u91 91),(R u46 (R u14 Z665 14) 46),(R u46 (R u14 Z665 14) 46)⟩,⟨(R u96 Z1649 96),Z6114,(R u96 Z1649 96),(R u96 Z1649 96)⟩,⟨(R u116 Z2693 116),(R (R Z7342 u64 64) u128 128),(R u116 Z2693 116),(R u116 Z2693 116)⟩,Z3792⟩⟩,⟨⟨⟨(R u65 Z31 65),Z4178,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u116 (R u68 Z1015 68) 116),Z5161,(R u116 (R u68 Z1015 68) 116),(R u116 (R u68 Z1015 68) 116)⟩,⟨Z1990,(R (R Z6686 u64 64) u128 128),Z1990,Z1990⟩,⟨Z2895,(R (R Z7731 u64 64) u128 128),Z2895,Z2895⟩⟩,⟨⟨(R Z276 u78 78),(R Z4365 u91 91),(R Z276 u78 78),(R Z276 u78 78)⟩,⟨Z1209,Z5411,Z1209,Z1209⟩,⟨Z2186,(R Z6922 u94 94),Z2186,Z2186⟩,(R u116 Z3092 116)⟩,⟨⟨Z514,(R (R Z4646 u45 45) u109 109),Z514,Z514⟩,⟨Z1435,(R (R (R Z5765 u42 42) u45 45) u109 109),Z1435,Z1435⟩,⟨Z2432,Z7155,Z2432,Z2432⟩,Z3574⟩,⟨⟨Z714,(R (R (R (R Z4994 u38 38) u45 45) u79 79) u109 109),Z714,Z714⟩,⟨(R (R Z1734 u38 38) u42 42),Z6222,(R (R Z1734 u38 38) u42 42),(R (R Z1734 u38 38) u42 42)⟩,⟨(R u116 Z2714 116),(R (R Z7422 u64 64) u128 128),(R u116 Z2714 116),(R u116 Z2714 116)⟩,Z3860⟩⟩,⟨⟨⟨(R u68 (R u65 Z115 65) 68),(R (R Z4221 u45 45) u109 109),(R u68 (R u65 Z115 65) 68),(R u68 (R u65 Z115 65) 68)⟩,⟨Z1076,(R Z5221 u91 91),Z1076,Z1076⟩,⟨Z2021,Z6751,Z2021,Z2021⟩,⟨(R u121 Z2935 121),Z7797,(R u121 Z2935 121),(R u121 Z2935 121)⟩⟩,⟨⟨Z334,(R Z4472 u38 38),Z334,Z334⟩,⟨(R u57 Z1242 57),(R (R Z5493 u48 48) u91 91),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨Z2222,Z6985,Z2222,Z2222⟩,(R Z3259 u128 128)⟩,⟨⟨(R u4 Z566 4),Z4726,(R u4 Z566 4),(R u4 Z566 4)⟩,⟨(R Z1497 u94 94),(R (R Z5825 u45 45) u109 109),(R Z1497 u94 94),(R Z1497 u94 94)⟩,⟨(R (R Z2504 u110 110) u128 128),Z7221,(R (R Z2504 u110 110) u128 128),(R (R Z2504 u110 110) u128 128)⟩,Z3637⟩,⟨⟨(R u96 Z803 96),(R (R (R Z5035 u45 45) u79 79) u109 109),(R u96 Z803 96),(R u96 Z803 96)⟩,⟨Z1803,(R Z6310 u94 94),Z1803,Z1803⟩,⟨(R u117 Z2743 117),(R Z7525 u94 94),(R u117 Z2743 117),(R u117 Z2743 117)⟩,Z3886⟩⟩,⟨⟨⟨(R u68 Z162 68),Z4270,(R u68 Z162 68),(R u68 Z162 68)⟩,⟨Z1125,(R (R Z5270 u42 42) u48 48),Z1125,Z1125⟩,⟨Z2061,(R Z6808 u94 94),Z2061,Z2061⟩,(R u62 (R u57 Z2953 57) 62)⟩,⟨⟨(R u68 Z372 68),(R Z4528 u48 48),(R u68 Z372 68),(R u68 Z372 68)⟩,⟨Z1314,(R (R (R Z5559 u45 45) u48 48) u109 109),Z1314,Z1314⟩,⟨(R (R Z2264 u42 42) u48 48),Z7038,(R (R Z2264 u42 42) u48 48),(R (R Z2264 u42 42) u48 48)⟩,Z3388⟩,⟨⟨(R (R (R Z648 u78 78) u79 79) u109 109),(R (R (R Z4929 u45 45) u79 79) u109 109),(R (R (R Z648 u78 78) u79 79) u109 109),(R (R (R Z648 u78 78) u79 79) u109 109)⟩,⟨Z1566,Z6006,Z1566,Z1566⟩,⟨(R u116 Z2601 116),(R (R Z7277 u64 64) u128 128),(R u116 Z2601 116),(R u116 Z2601 116)⟩,Z3727⟩,⟨⟨Z899,Z5079,Z899,Z899⟩,⟨(R u68 Z1851 68),Z6430,(R u68 Z1851 68),(R u68 Z1851 68)⟩,⟨(R u117 Z2780 117),(R (R Z7604 u64 64) u128 128),(R u117 Z2780 117),(R u117 Z2780 117)⟩,(R Z4080 u79 79)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z4134,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R u4 Z978 4),(R Z5127 u38 38),(R u4 Z978 4),(R u4 Z978 4)⟩,⟨Z1966,(R (R Z6626 u64 64) u128 128),Z1966,Z1966⟩,⟨(R u117 Z2836 117),(R Z7691 u94 94),(R u117 Z2836 117),(R u117 Z2836 117)⟩⟩,⟨⟨(R u65 Z213 65),(R Z4333 u91 91),(R u65 Z213 65),(R u65 Z213 65)⟩,⟨Z1174,(R Z5333 u48 48),Z1174,Z1174⟩,⟨(R u121 Z2123 121),Z6892,(R u121 Z2123 121),(R u121 Z2123 121)⟩,(R u121 Z3027 121)⟩,⟨⟨(R Z464 u42 42),Z4618,(R Z464 u42 42),(R Z464 u42 42)⟩,⟨Z1366,(R (R Z5726 u45 45) u109 109),Z1366,Z1366⟩,⟨Z2290,Z7109,Z2290,Z2290⟩,Z3536⟩,⟨⟨(R u14 Z669 14),(R (R Z4963 u79 79) u91 91),(R u14 Z669 14),(R u14 Z669 14)⟩,⟨(R (R u96 (R Z1656 u94 94) 96) u128 128),Z6146,(R (R u96 (R Z1656 u94 94) 96) u128 128),(R (R u96 (R Z1656 u94 94) 96) u128 128)⟩,⟨(R u116 Z2698 116),(R Z7353 u94 94),(R u116 Z2698 116),(R u116 Z2698 116)⟩,Z3827⟩⟩,⟨⟨⟨(R u4 (R u1 Z36 1) 4),(R Z4194 u91 91),(R u4 (R u1 Z36 1) 4),(R u4 (R u1 Z36 1) 4)⟩,⟨(R u53 Z1032 53),(R Z5177 u48 48),(R u53 Z1032 53),(R u53 Z1032 53)⟩,⟨Z2004,Z6718,Z2004,Z2004⟩,⟨(R u116 Z2904 116),(R Z7736 u94 94),(R u116 Z2904 116),(R u116 Z2904 116)⟩⟩,⟨⟨Z281,Z4378,Z281,Z281⟩,⟨(R u96 Z1213 96),(R Z5425 u91 91),(R u96 Z1213 96),(R u96 Z1213 96)⟩,⟨Z2191,(R Z6936 u94 94),Z2191,Z2191⟩,(R u121 (R u117 Z3142 117) 121)⟩,⟨⟨(R (R Z540 u79 79) u91 91),(R Z4670 u48 48),(R (R Z540 u79 79) u91 91),(R (R Z540 u79 79) u91 91)⟩,⟨(R Z1444 u91 91),(R (R (R Z5789 u45 45) u48 48) u109 109),(R Z1444 u91 91),(R Z1444 u91 91)⟩,⟨(R Z2448 u109 109),(R Z7178 u94 94),(R Z2448 u109 109),(R Z2448 u109 109)⟩,Z3582⟩,⟨⟨Z718,(R Z5008 u79 79),Z718,Z718⟩,⟨Z1744,Z6236,Z1744,Z1744⟩,⟨(R u116 Z2718 116),(R Z7450 u94 94),(R u116 Z2718 116),(R u116 Z2718 116)⟩,Z3873⟩⟩,⟨⟨⟨(R u4 Z145 4),Z4234,(R u4 Z145 4),(R u4 Z145 4)⟩,⟨Z1093,Z5226,Z1093,Z1093⟩,⟨Z2026,(R (R Z6763 u64 64) u128 128),Z2026,Z2026⟩,⟨(R u121 Z2939 121),(R (R Z7826 u64 64) u128 128),(R u121 Z2939 121),(R u121 Z2939 121)⟩⟩,⟨⟨(R u4 Z341 4),(R (R (R Z4482 u38 38) u45 45) u109 109),(R u4 Z341 4),(R u4 Z341 4)⟩,⟨(R u121 Z1271 121),(R (R Z5525 u38 38) u48 48),(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨Z2230,(R Z6992 u94 94),Z2230,Z2230⟩,Z3331⟩,⟨⟨(R u68 Z581 68),(R Z4907 u79 79),(R u68 Z581 68),(R u68 Z581 68)⟩,⟨(R u14 Z1506 14),(R Z5842 u48 48),(R u14 Z1506 14),(R u14 Z1506 14)⟩,⟨(R u57 (R u53 Z2518 53) 57),(R (R Z7237 u64 64) u128 128),(R u57 (R u53 Z2518 53) 57),(R u57 (R u53 Z2518 53) 57)⟩,Z3647⟩,⟨⟨(R u65 Z840 65),(R (R Z5041 u48 48) u79 79),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z1814,(R (R Z6348 u64 64) u128 128),Z1814,Z1814⟩,⟨(R u117 Z2748 117),(R (R Z7556 u64 64) u128 128),(R u117 Z2748 117),(R u117 Z2748 117)⟩,(R Z3934 u42 42)⟩⟩,⟨⟨⟨(R u68 Z166 68),(R (R Z4281 u45 45) u109 109),(R u68 Z166 68),(R u68 Z166 68)⟩,⟨Z1129,(R (R Z5286 u45 45) u109 109),Z1129,Z1129⟩,⟨Z2066,(R Z6829 u94 94),Z2066,Z2066⟩,(R u121 Z2976 121)⟩,⟨⟨(R u68 Z379 68),Z4552,(R u68 Z379 68),(R u68 Z379 68)⟩,⟨Z1328,(R (R Z5565 u45 45) u109 109),Z1328,Z1328⟩,⟨Z2270,Z7050,Z2270,Z2270⟩,Z3422⟩,⟨⟨(R u14 Z653 14),(R Z4936 u79 79),(R u14 Z653 14),(R u14 Z653 14)⟩,⟨Z1570,Z6034,Z1570,Z1570⟩,⟨Z2632,(R (R Z7291 u64 64) u128 128),Z2632,Z2632⟩,Z3753⟩,⟨⟨Z911,Z5084,Z911,Z911⟩,⟨(R u68 Z1859 68),(R (R Z6490 u64 64) u128 128),(R u68 Z1859 68),(R u68 Z1859 68)⟩,⟨(R u117 Z2786 117),(R (R Z7626 u64 64) u128 128),(R u117 Z2786 117),(R u117 Z2786 117)⟩,(R Z4088 u79 79)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z4153,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u68 Z999 68),(R Z5133 u38 38),(R u68 Z999 68),(R u68 Z999 68)⟩,⟨Z1973,Z6642,Z1973,Z1973⟩,⟨(R u117 Z2846 117),(R (R Z7704 u64 64) u128 128),(R u117 Z2846 117),(R u117 Z2846 117)⟩⟩,⟨⟨Z225,(R (R Z4342 u48 48) u91 91),Z225,Z225⟩,⟨Z1178,(R (R (R Z5355 u38 38) u45 45) u109 109),Z1178,Z1178⟩,⟨Z2166,Z6902,Z2166,Z2166⟩,(R u121 Z3039 121)⟩,⟨⟨Z482,(R (R Z4626 u45 45) u109 109),Z482,Z482⟩,⟨Z1398,(R (R Z5731 u45 45) u109 109),Z1398,Z1398⟩,⟨Z2294,Z7122,Z2294,Z2294⟩,Z3543⟩,⟨⟨Z706,(R (R Z4969 u42 42) u79 79),Z706,Z706⟩,⟨(R u1 Z1663 1),Z6170,(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R u116 Z2703 116),(R (R Z7369 u64 64) u128 128),(R u116 Z2703 116),(R u116 Z2703 116)⟩,Z3833⟩⟩,⟨⟨⟨(R u68 (R u65 Z62 65) 68),(R Z4205 u38 38),(R u68 (R u65 Z62 65) 68),(R u68 (R u65 Z62 65) 68)⟩,⟨(R u117 Z1058 117),Z5194,(R u117 Z1058 117),(R u117 Z1058 117)⟩,⟨Z2009,Z6732,Z2009,Z2009⟩,⟨(R u57 Z2922 57),(R (R (R Z7753 u64 64) u94 94) u128 128),(R u57 Z2922 57),(R u57 Z2922 57)⟩⟩,⟨⟨Z306,Z4398,Z306,Z306⟩,⟨(R u96 Z1219 96),(R (R (R Z5456 u45 45) u91 91) u109 109),(R u96 Z1219 96),(R u96 Z1219 96)⟩,⟨Z2198,Z6946,Z2198,Z2198⟩,(R (R Z3232 u61 61) u64 64)⟩,⟨⟨(R (R Z545 u79 79) u91 91),Z4682,(R (R Z545 u79 79) u91 91),(R (R Z545 u79 79) u91 91)⟩,⟨(R Z1470 u61 61),(R (R Z5795 u45 45) u109 109),(R Z1470 u61 61),(R Z1470 u61 61)⟩,⟨(R Z2452 u79 79),(R Z7192 u94 94),(R Z2452 u79 79),(R Z2452 u79 79)⟩,Z3591⟩,⟨⟨Z722,(R (R Z5022 u48 48) u79 79),Z722,Z722⟩,⟨Z1755,Z6266,Z1755,Z1755⟩,⟨(R u53 Z2735 53),(R (R Z7487 u64 64) u128 128),(R u53 Z2735 53),(R u53 Z2735 53)⟩,Z3877⟩⟩,⟨⟨⟨(R u4 Z151 4),Z4241,(R u4 Z151 4),(R u4 Z151 4)⟩,⟨Z1105,Z5231,Z1105,Z1105⟩,⟨Z2030,Z6776,Z2030,Z2030⟩,(R u121 Z2943 121)⟩,⟨⟨(R u4 Z351 4),(R Z4494 u38 38),(R u4 Z351 4),(R u4 Z351 4)⟩,⟨Z1288,(R (R Z5544 u42 42) u48 48),Z1288,Z1288⟩,⟨Z2235,(R (R Z7008 u64 64) u128 128),Z2235,Z2235⟩,Z3352⟩,⟨⟨(R u68 Z589 68),(R Z4916 u79 79),(R u68 Z589 68),(R u68 Z589 68)⟩,⟨(R u62 (R u14 Z1510 14) 62),Z5865,(R u62 (R u14 Z1510 14) 62),(R u62 (R u14 Z1510 14) 62)⟩,⟨(R u121 (R u117 Z2551 117) 121),(R (R Z7247 u64 64) u128 128),(R u121 (R u117 Z2551 117) 121),(R u121 (R u117 Z2551 117) 121)⟩,Z3689⟩,⟨⟨(R u65 Z851 65),(R Z5055 u79 79),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨Z1818,Z6366,Z1818,Z1818⟩,⟨(R u117 Z2752 117),(R Z7578 u94 94),(R u117 Z2752 117),(R u117 Z2752 117)⟩,(R Z4054 u79 79)⟩⟩,⟨⟨⟨(R u68 Z170 68),Z4292,(R u68 Z170 68),(R u68 Z170 68)⟩,⟨Z1146,(R Z5297 u48 48),Z1146,Z1146⟩,⟨Z2071,(R Z6845 u94 94),Z2071,Z2071⟩,Z2999⟩,⟨⟨(R u1 Z398 1),(R Z4566 u42 42),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R Z1336 u94 94),(R (R (R Z5655 u38 38) u45 45) u109 109),(R Z1336 u94 94),(R Z1336 u94 94)⟩,⟨Z2274,Z7059,Z2274,Z2274⟩,Z3428⟩,⟨⟨(R u14 Z657 14),(R Z4943 u79 79),(R u14 Z657 14),(R u14 Z657 14)⟩,⟨(R u96 Z1581 96),(R Z6062 u94 94),(R u96 Z1581 96),(R u96 Z1581 96)⟩,⟨Z2639,(R (R Z7306 u64 64) u128 128),Z2639,Z2639⟩,Z3775⟩,⟨⟨Z916,(R (R Z5092 u42 42) u91 91),Z916,Z916⟩,⟨(R u116 (R u68 Z1864 68) 116),Z6510,(R u116 (R u68 Z1864 68) 116),(R u116 (R u68 Z1864 68) 116)⟩,⟨(R u53 Z2808 53),(R Z7649 u94 94),(R u53 Z2808 53),(R u53 Z2808 53)⟩,(R Z4098 u79 79)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z4166,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R u68 Z1008 68),Z5144,(R u68 Z1008 68),(R u68 Z1008 68)⟩,⟨Z1977,Z6662,Z1977,Z1977⟩,⟨(R (R Z2880 u52 52) u64 64),Z7720,(R (R Z2880 u52 52) u64 64),(R (R Z2880 u52 52) u64 64)⟩⟩,⟨⟨Z258,(R Z4353 u91 91),Z258,Z258⟩,⟨Z1186,(R (R Z5393 u45 45) u109 109),Z1186,Z1186⟩,⟨Z2182,Z6914,Z2182,Z2182⟩,(R (R Z3074 u52 52) u64 64)⟩,⟨⟨(R Z491 u78 78),(R (R Z4636 u45 45) u109 109),(R Z491 u78 78),(R Z491 u78 78)⟩,⟨(R Z1420 u32 32),(R (R (R (R Z5761 u42 42) u45 45) u48 48) u109 109),(R Z1420 u32 32),(R Z1420 u32 32)⟩,⟨Z2420,(R (R (R Z7136 u64 64) u94 94) u128 128),Z2420,Z2420⟩,Z3564⟩,⟨⟨Z710,(R Z4973 u79 79),Z710,Z710⟩,⟨(R u65 Z1698 65),Z6200,(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨(R u116 Z2707 116),Z7385,(R u116 Z2707 116),(R u116 Z2707 116)⟩,Z3841⟩⟩,⟨⟨⟨(R u4 (R u1 Z89 1) 4),(R Z4216 u42 42),(R u4 (R u1 Z89 1) 4),(R u4 (R u1 Z89 1) 4)⟩,⟨(R u117 Z1065 117),(R Z5208 u91 91),(R u117 Z1065 117),(R u117 Z1065 117)⟩,⟨Z2013,Z6745,Z2013,Z2013⟩,⟨(R u121 Z2931 121),(R (R Z7781 u64 64) u128 128),(R u121 Z2931 121),(R u121 Z2931 121)⟩⟩,⟨⟨(R Z329 u79 79),Z4409,(R Z329 u79 79),(R Z329 u79 79)⟩,⟨(R u96 Z1228 96),(R (R (R (R Z5481 u45 45) u48 48) u91 91) u109 109),(R u96 Z1228 96),(R u96 Z1228 96)⟩,⟨Z2216,(R (R Z6970 u64 64) u128 128),Z2216,Z2216⟩,(R Z3237 u61 61)⟩,⟨⟨(R u4 Z560 4),Z4706,(R u4 Z560 4),(R u4 Z560 4)⟩,⟨Z1485,(R (R (R Z5819 u45 45) u48 48) u109 109),Z1485,Z1485⟩,⟨Z2489,Z7202,Z2489,Z2489⟩,Z3613⟩,⟨⟨Z728,(R (R (R Z5030 u45 45) u79 79) u109 109),Z728,Z728⟩,⟨Z1763,Z6284,Z1763,Z1763⟩,⟨(R u117 Z2739 117),(R (R Z7511 u64 64) u128 128),(R u117 Z2739 117),(R u117 Z2739 117)⟩,Z3882⟩⟩,⟨⟨⟨(R u4 Z158 4),Z4252,(R u4 Z158 4),(R u4 Z158 4)⟩,⟨Z1118,(R (R (R Z5250 u38 38) u45 45) u109 109),Z1118,Z1118⟩,⟨(R (R Z2056 u38 38) u48 48),Z6790,(R (R Z2056 u38 38) u48 48),(R (R Z2056 u38 38) u48 48)⟩,(R u62 (R u57 Z2947 57) 62)⟩,⟨⟨(R u68 Z365 68),(R Z4510 u38 38),(R u68 Z365 68),(R u68 Z365 68)⟩,⟨Z1305,(R (R Z5551 u45 45) u109 109),Z1305,Z1305⟩,⟨Z2239,(R (R Z7026 u64 64) u128 128),Z2239,Z2239⟩,Z3373⟩,⟨⟨Z599,(R Z4921 u79 79),Z599,Z599⟩,⟨(R u62 (R u14 Z1520 14) 62),Z5966,(R u62 (R u14 Z1520 14) 62),(R u62 (R u14 Z1520 14) 62)⟩,⟨Z2585,Z7259,Z2585,Z2585⟩,Z3696⟩,⟨⟨Z882,(R (R Z5065 u45 45) u109 109),Z882,Z882⟩,⟨(R u4 Z1831 4),(R Z6410 u94 94),(R u4 Z1831 4),(R u4 Z1831 4)⟩,⟨(R u53 Z2757 53),(R Z7588 u94 94),(R u53 Z2757 53),(R u53 Z2757 53)⟩,(R (R Z4064 u79 79) u91 91)⟩⟩,⟨⟨⟨(R u68 Z174 68),Z4301,(R u68 Z174 68),(R u68 Z174 68)⟩,⟨Z1156,Z5311,Z1156,Z1156⟩,⟨Z2078,(R (R Z6868 u64 64) u128 128),Z2078,Z2078⟩,(R u57 Z3003 57)⟩,⟨⟨(R u65 Z422 65),(R Z4586 u42 42),(R u65 Z422 65),(R u65 Z422 65)⟩,⟨(R Z1340 u94 94),(R (R (R Z5683 u38 38) u45 45) u109 109),(R Z1340 u94 94),(R Z1340 u94 94)⟩,⟨Z2279,(R Z7072 u94 94),Z2279,Z2279⟩,Z3488⟩,⟨⟨(R u46 (R u14 Z661 14) 46),(R Z4947 u79 79),(R u46 (R u14 Z661 14) 46),(R u46 (R u14 Z661 14) 46)⟩,⟨(R (R Z1605 u79 79) u91 91),(R (R Z6098 u64 64) u128 128),(R (R Z1605 u79 79) u91 91),(R (R Z1605 u79 79) u91 91)⟩,⟨(R u116 Z2647 116),Z7329,(R u116 Z2647 116),(R u116 Z2647 116)⟩,Z3784⟩,⟨⟨(R Z964 u91 91),Z5104,(R Z964 u91 91),(R Z964 u91 91)⟩,⟨(R u117 Z1907 117),(R Z6550 u94 94),(R u117 Z1907 117),(R u117 Z1907 117)⟩,⟨(R u53 Z2818 53),(R (R Z7666 u64 64) u128 128),(R u53 Z2818 53),(R u53 Z2818 53)⟩,(R Z4106 u79 79)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p28033 ok28033)
