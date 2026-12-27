import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H1_R1_H2_R1_H3_R1_H3_R1_H1_R1_H2_R1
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
private def s40005 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 3260721) (lf 1044939577489866778) (lf 90117)) (node (lf 11745452195) (lf 1144034160575987740) (lf 11745452195) (lf 11745452195)) (node (lf 1794251) (lf 981896874993221686) (lf 1794251) (lf 1794251)) (node (lf 1117024664621220008) (lf 127558584139844) (lf 1117024664621220008) (lf 1117024664621220008))) (node (node (lf 1155085) (lf 3473761) (lf 999920074293493792) (lf 1155085)) (node (lf 62125695688749) (lf 15435874358) (lf 62125695688749) (lf 62125695688749)) (node (lf 14027432081) (lf 9371954913417183887446) (lf 14027432081) (lf 14027432081)) (node (lf 13577312605488510795824) (lf 7674584201973245181964) (lf 13577312605488510795824) (lf 13577312605488510795824))) (node (node (lf 12080840850) (lf 138546786828293) (lf 7674692308155511570480) (lf 12080840850)) (node (lf 16711622837) (lf 9297942734051098345516) (lf 16711622837) (lf 16711622837)) (node (lf 9076770979996205891734) (lf 1022424877082640398) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 17114800375) (lf 6936714440123032567822) (lf 17114800375) (lf 17114800375))) (node (node (lf 11476967587) (lf 14630469660) (lf 1044949475510583358) (lf 11476967587)) (node (lf 12819243169) (lf 8043699246124900122670) (lf 12819243169) (lf 12819243169)) (node (lf 140202699612375) (lf 127558583844896) (lf 140202699612375) (lf 140202699612375)) (node (lf 16980582641) (lf 7231916392896497319958) (lf 16980582641) (lf 16980582641)))) (node (node (node (lf 1597579) (lf 3506491) (lf 1044925284241145888) (lf 1597579)) (node (lf 97318390292621) (lf 1135043453861691420) (lf 97318390292621) (lf 97318390292621)) (node (lf 130306155323589) (lf 1117012562409111606) (lf 130306155323589) (lf 130306155323589)) (node (lf 1941675) (lf 1130525566756962392) (lf 1941675) (lf 1941675))) (node (node (lf 112161729937549) (lf 3457387) (lf 7969840206738331500580) (lf 112161729937549)) (node (lf 16174686353) (lf 119860458373196) (lf 16174686353) (lf 16174686353)) (node (lf 1794259) (lf 9371981937213971415130) (lf 1794259) (lf 1794259)) (node (lf 974965) (lf 990888684440387596) (lf 974965) (lf 974965))) (node (node (lf 5972959257) (lf 14362402902) (lf 999920075367235632) (lf 5972959257)) (node (lf 105015911276699) (lf 9297996777246626889772) (lf 105015911276699) (lf 105015911276699)) (node (lf 15101272279) (lf 1022420479572934678) (lf 15101272279) (lf 15101272279)) (node (lf 16712114409) (lf 7674692289463813898254) (lf 16712114409) (lf 16712114409))) (node (node (lf 94569275629730) (lf 1080958476085461020) (lf 127558114476112) (lf 94569275629730)) (node (lf 5033746499) (lf 1008901980754280494) (lf 5033746499) (lf 5033746499)) (node (lf 15101321433) (lf 1130507971215212582) (lf 15101321433) (lf 15101321433)) (node (lf 3178761) (lf 7231979443291280621590) (lf 3178761) (lf 3178761)))) (node (node (node (lf 204817) (lf 3227975) (lf 1044931881311010848) (lf 204817)) (node (lf 8707709976289488486540) (lf 139649520484396) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 14027415695) (lf 9371864826031473524794) (lf 14027415695) (lf 14027415695)) (node (lf 8389501029) (lf 5682272791614206427148) (lf 8389501029) (lf 8389501029))) (node (node (lf 5435957261) (lf 3424633) (lf 6936804525309719674918) (lf 5435957261)) (node (lf 11363716799950764785700) (lf 14630551642) (lf 11363716799950764785700) (lf 11363716799950764785700)) (node (lf 2007257) (lf 9372026979807314968678) (lf 2007257) (lf 2007257)) (node (lf 2023635) (lf 990896381021896716) (lf 2023635) (lf 2023635))) (node (node (lf 10404369013426299748362) (lf 16912539772) (lf 990910677626060856) (lf 10404369013426299748362)) (node (lf 68723570810909) (lf 9371927868729675431980) (lf 68723570810909) (lf 68723570810909)) (node (lf 104576584825607806998102042) (lf 1022418280818081818) (lf 104576584825607806998102042) (lf 104576584825607806998102042)) (node (lf 1711436586065756268) (lf 1044957168870866958) (lf 1711436586065756268) (lf 1711436586065756268))) (node (node (lf 1035923583082487942) (lf 918833285130780700) (lf 1035923583082487942) (lf 1035923583082487942)) (node (lf 127008023060679) (lf 837768490630168628) (lf 127008023060679) (lf 127008023060679)) (node (lf 1892579) (lf 138003474677808) (lf 1892579) (lf 1892579)) (node (lf 3293455) (lf 6493974574551758274586) (lf 3293455) (lf 3293455)))) (node (node (node (lf 1138699) (lf 3195219) (lf 7305766425083811184672) (lf 1138699)) (node (lf 97318524510351) (lf 112162266251316) (lf 97318524510351) (lf 97318524510351)) (node (lf 1071978771065159822) (lf 981896875664425036) (lf 1071978771065159822) (lf 1071978771065159822)) (node (lf 7584210991) (lf 7969687071156861091852) (lf 7584210991) (lf 7584210991))) (node (node (lf 1812127763) (lf 3473791) (lf 990906278371524646) (lf 1812127763)) (node (lf 34638307680295) (lf 17046683748) (lf 34638307680295) (lf 34638307680295)) (node (lf 52232641372183) (lf 1022424876948422668) (lf 52232641372183) (lf 52232641372183)) (node (lf 2040053) (lf 6124994650483552600078) (lf 2040053) (lf 2040053))) (node (node (lf 1279055281468424204) (lf 981896874993221639) (lf 8191246184813662093372) (lf 1279055281468424204)) (node (lf 34638576148527) (lf 810743597149618222) (lf 34638576148527) (lf 34638576148527)) (node (lf 139103053766861) (lf 1130500274231050272) (lf 139103053766861) (lf 139103053766861)) (node (lf 14093884496544902398014) (lf 990879889018322966) (lf 14093884496544902398014) (lf 14093884496544902398014))) (node (node (lf 12416589993) (lf 1135009369000722460) (lf 12416589993) (lf 12416589993)) (node (lf 15638012103) (lf 8855419039062914973748) (lf 15638012103) (lf 15638012103)) (node (lf 135805189808295) (lf 1022435875286089788) (lf 135805189808295) (lf 135805189808295)) (node (lf 3178789) (lf 7969786158045244817434) (lf 3178789) (lf 3178789))))) (node (node (node (node (lf 548871) (lf 3522869) (lf 1044949473094664218) (lf 548871)) (node (lf 12550758539) (lf 1135030259721961500) (lf 12550758539) (lf 12550758539)) (node (lf 1679437) (lf 1117004865827602486) (lf 1679437) (lf 1679437)) (node (lf 892971) (lf 1022439174492110918) (lf 892971) (lf 892971))) (node (node (lf 80999653353768227677749252) (lf 3391845) (lf 1044926384021225508) (lf 80999653353768227677749252)) (node (lf 11216124826914795094032) (lf 17046683702) (lf 11216124826914795094032) (lf 11216124826914795094032)) (node (lf 132505178579145) (lf 9150621006130030886998) (lf 132505178579145) (lf 132505178579145)) (node (lf 132507192074449) (lf 6789149493632830849036) (lf 132507192074449) (lf 132507192074449))) (node (node (lf 84023517546404981246148614) (lf 11677319173) (lf 1044938479454617648) (lf 84023517546404981246148614)) (node (lf 1531963) (lf 8043591158634331406380) (lf 1531963) (lf 1531963)) (node (lf 53332287348809) (lf 1130522263255973902) (lf 53332287348809) (lf 53332287348809)) (node (lf 17114783959) (lf 990883187016384526) (lf 17114783959) (lf 17114783959))) (node (node (lf 12013887651) (lf 16107044892) (lf 999920076306759742) (lf 12013887651)) (node (lf 1548473) (lf 8043744282121173909550) (lf 1548473) (lf 1548473)) (node (lf 1843297) (lf 1022420480512458788) (lf 1843297) (lf 1843297)) (node (lf 16712081633) (lf 1044931880639922198) (lf 16712081633) (lf 16712081633)))) (node (node (node (lf 873787397950750854) (lf 3244349) (lf 7010510433512864399392) (lf 873787397950750854)) (node (lf 103915728511141) (lf 98967589650476) (lf 103915728511141) (lf 103915728511141)) (node (lf 130306155323533) (lf 1144037459110920246) (lf 130306155323533) (lf 130306155323533)) (node (lf 1958059) (lf 15571116252) (lf 1958059) (lf 1958059))) (node (node (lf 1215997189231337478) (lf 3441009) (lf 8191210142822503530532) (lf 1215997189231337478)) (node (lf 3959857203) (lf 136353133035596) (lf 3959857203) (lf 3959857203)) (node (lf 14430134467) (lf 9372081016405773746266) (lf 14430134467) (lf 14430134467)) (node (lf 974931) (lf 7674674273965792755724) (lf 974931) (lf 974931))) (node (node (lf 14563877015) (lf 15033491552) (lf 7674692312553558081592) (lf 14563877015)) (node (lf 9224227824150619963546) (lf 9150503889449974857772) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 123709622509769) (lf 1022425977131155478) (lf 123709622509769) (lf 123709622509769)) (node (lf 16712016057) (lf 1044938477172916238) (lf 16712016057) (lf 16712016057))) (node (node (lf 1368103) (lf 810743593928343580) (lf 1044957173836922968) (lf 1368103)) (node (lf 8338874188302428700867) (lf 1080959575597547566) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 123709890961617) (lf 1022435873809694758) (lf 123709890961617) (lf 123709890961617)) (node (lf 3293449) (lf 8191210135125922136086) (lf 3293449) (lf 3293449)))) (node (node (node (lf 79791760605869320014184452) (lf 3375437) (lf 7674674284960909033504) (lf 79791760605869320014184452)) (node (lf 26941189349415) (lf 112161863598126) (lf 26941189349415) (lf 26941189349415)) (node (lf 14966988943) (lf 9371927876426256826426) (lf 14966988943) (lf 14966988943)) (node (lf 8389500973) (lf 6493929530858903093260) (lf 8389500973) (lf 8389500973))) (node (node (lf 9731956877) (lf 3219847) (lf 990893084231794726) (lf 9731956877)) (node (lf 12685058227) (lf 138553095848026) (lf 12685058227) (lf 12685058227)) (node (lf 2007237) (lf 1022399588180606988) (lf 2007237) (lf 2007237)) (node (lf 2056371) (lf 7969885229540465754124) (lf 2056371) (lf 2056371))) (node (node (lf 119857170497674) (lf 810742494416699399) (lf 127558114279480) (lf 119857170497674)) (node (lf 12685107381) (lf 9371954890327439704108) (lf 12685107381) (lf 12685107381)) (node (lf 121510733439131) (lf 1022424877887946778) (lf 121510733439131) (lf 121510733439131)) (node (lf 14020088513050675347516) (lf 7969687076654419230742) (lf 14020088513050675347516) (lf 14020088513050675347516))) (node (node (lf 3288670247) (lf 1035926877187244060) (lf 3288670247) (lf 3288670247)) (node (lf 15503909063) (lf 7527109350565335220276) (lf 15503909063) (lf 15503909063)) (node (lf 13134604257418382426180) (lf 1130507972423172152) (lf 13134604257418382426180) (lf 13134604257418382426180)) (node (lf 3277079) (lf 990879889286758426) (lf 3277079) (lf 3277079)))) (node (node (node (lf 5033287691) (lf 3277145) (lf 8191210140623480274976) (lf 5033287691)) (node (lf 105015105904807) (lf 12080414772) (lf 105015105904807) (lf 105015105904807)) (node (lf 62127843418185) (lf 9298167931624653324364) (lf 62127843418185) (lf 62127843418185)) (node (lf 16175194343) (lf 6493974566855176880140) (lf 16175194343) (lf 16175194343))) (node (node (lf 1269907) (lf 229383) (lf 8191327237512327004198) (lf 1269907)) (node (lf 93696104730988573316399126) (lf 139653412798566) (lf 93696104730988573316399126) (lf 93696104730988573316399126)) (node (lf 122610110881991) (lf 124809334849548) (lf 122610110881991) (lf 122610110881991)) (node (lf 2007221) (lf 7969669057857863204878) (lf 2007221) (lf 2007221))) (node (node (lf 1297054836503805968) (lf 123154362826848) (lf 1044949475376365628) (lf 1297054836503805968)) (node (lf 1432213954964701238) (lf 1008901980485500974) (lf 1432213954964701238) (lf 1432213954964701238)) (node (lf 1135030266232520908) (lf 1130506871300915232) (lf 1135030266232520908) (lf 1135030266232520908)) (node (lf 17114783967) (lf 7231862349700968775702) (lf 17114783967) (lf 17114783967))) (node (node (lf 1400875) (lf 112156897542172) (lf 1400875) (lf 1400875)) (node (lf 15638077641) (lf 8855446060660679245876) (lf 15638077641) (lf 15638077641)) (node (lf 9076843046387410583718) (lf 138003474776124) (lf 9076843046387410583718) (lf 9076843046387410583718)) (node (lf 3162407) (lf 7674674281662374150170) (lf 3162407) (lf 3162407))))) (node (node (node (node (lf 286739) (lf 3211577) (lf 127558114033690) (lf 286739)) (node (lf 33538393350181) (lf 136347495727132) (lf 33538393350181) (lf 33538393350181)) (node (lf 12249124497688531386436) (lf 117654455762998) (lf 12249124497688531386436) (lf 12249124497688531386436)) (node (lf 811083) (lf 124809335406672) (lf 811083) (lf 811083))) (node (node (lf 95117487743115) (lf 3539301) (lf 990888686051000356) (lf 95117487743115)) (node (lf 11879702697) (lf 123157785346106) (lf 11879702697) (lf 11879702697)) (node (lf 132506252353681) (lf 9298276023513268551766) (lf 132506252353681) (lf 132506252353681)) (node (lf 132507057856721) (lf 990883186882166796) (lf 132507057856721) (lf 132507057856721))) (node (node (lf 963853893275631750) (lf 442373) (lf 1044942877501194288) (lf 963853893275631750)) (node (lf 94905178124558541550600218) (lf 9297969755648862617644) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 66526426882073) (lf 1022401787874983958) (lf 66526426882073) (lf 66526426882073)) (node (lf 66528305946681) (lf 7010555459613533536270) (lf 66528305946681) (lf 66528305946681))) (node (node (lf 55528357437477) (lf 783720896249823260) (lf 1044953873959813188) (lf 55528357437477)) (node (lf 12416589985) (lf 9298122879135705120814) (lf 12416589985) (lf 12416589985)) (node (lf 53332287299617) (lf 1022435873675477028) (lf 53332287299617) (lf 53332287299617)) (node (lf 1144052860462170336) (lf 990893083158052886) (lf 1144052860462170336) (lf 1144052860462170336)))) (node (node (node (lf 122887) (lf 3309887) (lf 6789194540624220913696) (lf 122887)) (node (lf 130304007577741) (lf 117659287601196) (lf 130304007577741) (lf 130304007577741)) (node (lf 8707854109071898132676) (lf 1144040757645852726) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 2056363) (lf 6051171644292049518604) (lf 2056363) (lf 2056363))) (node (node (lf 783705509597364358) (lf 3359091) (lf 999920074561929252) (lf 783705509597364358)) (node (lf 12148170899) (lf 123159664394326) (lf 12148170899) (lf 12148170899)) (node (lf 1777875) (lf 9298194964217533874272) (lf 1777875) (lf 1777875)) (node (lf 679987) (lf 7305757406889440149516) (lf 679987) (lf 679987))) (node (node (lf 14563942553) (lf 15435874311) (lf 7674701319752812838968) (lf 14563942553)) (node (lf 33539064504365) (lf 963864884968865836) (lf 33539064504365) (lf 33539064504365)) (node (lf 9150593986187843141784) (lf 138003474464790) (lf 9150593986187843141784) (lf 9150593986187843141784)) (node (lf 1040507) (lf 1044942875219492878) (lf 1040507) (lf 1040507))) (node (node (lf 88858040197222780681601030) (lf 1008901980485435420) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 11953940559313576148996) (lf 8855473078959908634670) (lf 11953940559313576148996) (lf 11953940559313576148996)) (node (lf 15101304993) (lf 1022420481317765168) (lf 15101304993) (lf 15101304993)) (node (lf 3244301) (lf 990906277297782806) (lf 3244301) (lf 3244301)))) (node (node (node (lf 1646727) (lf 3490125) (lf 1044936279357587488) (lf 1646727)) (node (lf 34637904994319) (lf 11677761582) (lf 34637904994319) (lf 34637904994319)) (node (lf 14966939791) (lf 9371954898024021098554) (lf 14966939791) (lf 14966939791)) (node (lf 16175177901) (lf 7231799293808627335180) (lf 16175177901) (lf 16175177901))) (node (node (lf 10805715085) (lf 3441021) (lf 7969840207837843128358) (lf 10805715085)) (node (lf 12685058213) (lf 131956428636256) (lf 12685058213) (lf 12685058213)) (node (lf 48934106587207) (lf 1022408384273760268) (lf 48934106587207) (lf 48934106587207)) (node (lf 9224480056518695862450) (lf 990910674673270796) (lf 9224480056518695862450) (lf 9224480056518695862450))) (node (node (lf 981886983751221386) (lf 95666572132398) (lf 990896384243122236) (lf 981886983751221386)) (node (lf 139100906021045) (lf 8855473077860397006892) (lf 139100906021045) (lf 139100906021045)) (node (lf 9224371956933029675210) (lf 124809334964250) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 16980484317) (lf 6493974572352735019030) (lf 16980484317) (lf 16980484317))) (node (node (lf 3825606697) (lf 1144013269854748700) (lf 3825606697) (lf 3825606697)) (node (lf 5436416071) (lf 9297996781644673400884) (lf 5436416071) (lf 5436416071)) (node (lf 13208400242012121219142) (lf 124809335210040) (lf 13208400242012121219142) (lf 13208400242012121219142)) (node (lf 3244315) (lf 6936723453919357091866) (lf 3244315) (lf 3244315)))) (node (node (node (lf 11476770955) (lf 3440987) (lf 990899680899006496) (lf 11476770955)) (node (lf 131403384938639) (lf 138550545711156) (lf 131403384938639) (lf 131403384938639)) (node (lf 62128917192721) (lf 1135019264605716556) (lf 62128917192721) (lf 62128917192721)) (node (lf 1958119) (lf 7969714092754625363980) (lf 1958119) (lf 1958119))) (node (node (lf 12013723795) (lf 112159246352412) (lf 6936804530807277813808) (lf 12013723795)) (node (lf 66524279136281) (lf 138555109113976) (lf 66524279136281) (lf 66524279136281)) (node (lf 119311441649815) (lf 1022399588314824718) (lf 119311441649815) (lf 119311441649815)) (node (lf 8121147479) (lf 6125039686479826386958) (lf 8121147479) (lf 8121147479))) (node (node (lf 15100813465) (lf 1144040758250029158) (lf 127558114312252) (lf 15100813465)) (node (lf 17114325167) (lf 7527109347266800336942) (lf 17114325167) (lf 17114325167)) (node (lf 69825498701911) (lf 1022431475360464928) (lf 69825498701911) (lf 69825498701911)) (node (lf 9408965512754617893054) (lf 7305658333195195957270) (lf 9408965512754617893054) (lf 9408965512754617893054))) (node (node (lf 3020251147) (lf 1135019264605519900) (lf 3020251147) (lf 3020251147)) (node (lf 6107537483) (lf 9298276004821570879540) (lf 6107537483) (lf 6107537483)) (node (lf 132506789404841) (lf 1022435875420307518) (lf 132506789404841) (lf 132506789404841)) (node (lf 3391789) (lf 7969840201240773361690) (lf 3391789) (lf 3391789))))) (node (node (node (node (lf 1204359) (lf 3359035) (lf 6789140497428692369440) (lf 1204359)) (node (lf 90673421238059478307651620) (lf 1135033558256893980) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (node (lf 114912724082829) (lf 1135024762163740726) (lf 114912724082829) (lf 114912724082829)) (node (lf 1958125) (lf 127558584238160) (lf 1958125) (lf 1958125))) (node (node (lf 94567664820362) (lf 3457383) (lf 990893084097576996) (lf 94567664820362)) (node (lf 132503030833321) (lf 136351925076026) (lf 132503030833321) (lf 132503030833321)) (node (lf 6107586627) (lf 9371954915616207143002) (lf 6107586627) (lf 6107586627)) (node (lf 16175145137) (lf 6936768482219049484300) (lf 16175145137) (lf 16175145137))) (node (node (lf 2214797335) (lf 13690830853) (lf 8191291214212866113584) (lf 2214797335)) (node (lf 103916399648939) (lf 1144008871808253996) (lf 103916399648939) (lf 103916399648939)) (node (lf 12691900407449987498008) (lf 1022408384944848918) (lf 12691900407449987498008) (lf 12691900407449987498008)) (node (lf 16712130793) (lf 8191147080333092323342) (lf 16712130793) (lf 16712130793))) (node (node (lf 99517145063587) (lf 918828887084204060) (lf 999920076843630662) (lf 99517145063587)) (node (lf 855787295642878112) (lf 8855419035764380090414) (lf 855787295642878112) (lf 855787295642878112)) (node (lf 123710025212121) (lf 1022413883576811558) (lf 123710025212121) (lf 123710025212121)) (node (lf 3326211) (lf 7674692293861860409366) (lf 3326211) (lf 3326211)))) (node (node (node (lf 1171591) (lf 3227973) (lf 7674638256163890004000) (lf 1171591)) (node (lf 130304812884109) (lf 126455380754476) (lf 130304812884109) (lf 130304812884109)) (node (lf 8707854107422429315212) (lf 1144052852273938486) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 7584194661) (lf 7010402336126691033100) (lf 7584194661) (lf 7584194661))) (node (node (lf 3288473615) (lf 3539315) (lf 7969786164642314584102) (lf 3288473615)) (node (lf 1482805) (lf 136353804124246) (lf 1482805) (lf 1482805)) (node (lf 16443482329) (lf 1144040757645852772) (lf 16443482329) (lf 16443482329)) (node (lf 2007251) (lf 8191201122429109239820) (lf 2007251) (lf 2007251))) (node (node (lf 32437539397643) (lf 16643981319) (lf 7969930289725995352120) (lf 32437539397643)) (node (lf 68723570860077) (lf 9298122878036193493036) (lf 68723570860077) (lf 68723570860077)) (node (lf 12765696389844703002698) (lf 1022407285701640218) (lf 12765696389844703002698) (lf 12765696389844703002698)) (node (lf 2089211) (lf 990910674807488526) (lf 2089211) (lf 2089211))) (node (node (lf 127005338427555) (lf 1135002771930857500) (lf 127005338427555) (lf 127005338427555)) (node (lf 1630279) (lf 9372026949020989390894) (lf 1630279) (lf 1630279)) (node (lf 15101206689) (lf 1022425978875985968) (lf 15101206689) (lf 15101206689)) (node (lf 3162383) (lf 1044953870872805398) (lf 3162383) (lf 3162383)))) (node (node (node (lf 1384601) (lf 3244369) (lf 990895282852429856) (lf 1384601)) (node (lf 91277957943850287122169894) (lf 138550143057966) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (node (lf 16040845455) (lf 9372080998813587701818) (lf 16040845455) (lf 16040845455)) (node (lf 1135039063399170220) (lf 6493947545257412608012) (lf 1135039063399170220) (lf 1135039063399170220))) (node (node (lf 14027071633) (lf 3359103) (lf 990896382766727206) (lf 14027071633)) (node (lf 31339772796951) (lf 15435874404) (lf 31339772796951) (lf 31339772796951)) (node (lf 52232775720983) (lf 846753702403866636) (lf 52232775720983) (lf 52232775720983)) (node (lf 8121131061) (lf 1044957168736649228) (lf 8121131061) (lf 8121131061))) (node (node (lf 33537319477261) (lf 123154362794038) (lf 7969876248729490063420) (lf 33537319477261)) (node (lf 16980091053) (lf 810743594062610478) (lf 16980091053) (lf 16980091053)) (node (lf 15101305051) (lf 1022407286104293408) (lf 15101305051) (lf 15101305051)) (node (lf 2089087) (lf 7231844335302459260950) (lf 2089087) (lf 2089087))) (node (node (lf 15637749927) (lf 138546787041308) (lf 15637749927) (lf 15637749927)) (node (lf 5973352521) (lf 8265105214304626065460) (lf 5973352521) (lf 5973352521)) (node (lf 135805726957799) (lf 1022424880169648188) (lf 135805726957799) (lf 135805726957799)) (node (lf 3178785) (lf 6789194537325686030362) (lf 3178785) (lf 3178785)))) (node (node (node (lf 13624270987) (lf 3277151) (lf 1044943975939096608) (lf 13624270987)) (node (lf 8781505959783715651726) (lf 14362001462) (lf 8781505959783715651726) (lf 8781505959783715651726)) (node (lf 101553901350691461164236816) (lf 9372062994310682837068) (lf 101553901350691461164236816) (lf 101553901350691461164236816)) (node (lf 1958063) (lf 6936714439023520940044) (lf 1958063) (lf 1958063))) (node (node (lf 12147957907) (lf 123154362794012) (lf 1044936280431329328) (lf 12147957907)) (node (lf 11511308765289750265880) (lf 7527055302971760164908) (lf 11511308765289750265880) (lf 11511308765289750265880)) (node (lf 135804653068439) (lf 1022413881966198798) (lf 135804653068439) (lf 135804653068439)) (node (lf 8523800631) (lf 7674566188674247294990) (lf 8523800631) (lf 8523800631))) (node (node (lf 2617548835) (lf 442396) (lf 1044943977952362558) (lf 2617548835)) (node (lf 1564861) (lf 837765194913890350) (lf 1564861) (lf 1564861)) (node (lf 15101321435) (lf 124809335013408) (lf 15101321435) (lf 15101321435)) (node (lf 17114800353) (lf 8191102048734865047574) (lf 17114800353) (lf 17114800353))) (node (node (lf 11745468587) (lf 1144031961552699420) (lf 11745468587) (lf 11745468587)) (node (lf 13758980291) (lf 1008908577555300406) (lf 13758980291) (lf 13758980291)) (node (lf 1117024664621465768) (lf 1022431477776384068) (lf 1117024664621465768) (lf 1117024664621465768)) (node (lf 3457327) (lf 7674701303260138422298) (lf 3457327) (lf 3457327)))))) (node (node (node (node (node (lf 155653) (lf 3309873) (lf 990899680496353306) (lf 155653)) (node (lf 12550791339) (lf 123152013983772) (lf 12550791339) (lf 12550791339)) (node (lf 1663115) (lf 1008918473160097846) (lf 1663115) (lf 1663115)) (node (lf 909421) (lf 1022431477910601798) (lf 909421) (lf 909421))) (node (node (lf 24740957888523) (lf 3490145) (lf 127558114082848) (lf 24740957888523)) (node (lf 62125695672361) (lf 16107044918) (lf 62125695672361) (lf 62125695672361)) (node (lf 16174948553) (lf 1080981565830103126) (lf 16174948553) (lf 16174948553)) (node (lf 1657386792661942320) (lf 7969732107153134878732) (lf 1657386792661942320) (lf 1657386792661942320))) (node (node (lf 1237015) (lf 138546786828295) (lf 7969840213335401267248) (lf 1237015)) (node (lf 16711622825) (lf 9371729710346070769708) (lf 16711622825) (lf 16711622825)) (node (lf 9076798002144061472918) (lf 1022425976594284558) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 16712130791) (lf 6936723447322287325198) (lf 16712130791) (lf 16712130791))) (node (node (lf 12013838499) (lf 15033171996) (lf 990910678028714046) (lf 12013838499)) (node (lf 1564849) (lf 918829988206706734) (lf 1564849) (lf 1564849)) (node (lf 17114587355) (lf 1022408385884373028) (lf 17114587355) (lf 17114587355)) (node (lf 2072825) (lf 7674638250666331865110) (lf 2072825) (lf 2072825)))) (node (node (node (lf 1335443) (lf 3522875) (lf 6494001599448057430048) (lf 1335443)) (node (lf 103915460059301) (lf 1144050653250650140) (lf 103915460059301) (lf 103915460059301)) (node (lf 114912724033677) (lf 1144034160575987766) (lf 114912724033677) (lf 114912724033677)) (node (lf 1958115) (lf 127558584303704) (lf 1958115) (lf 1958115))) (node (node (lf 1171471) (lf 3285391) (lf 8191201135623248773156) (lf 1171471)) (node (lf 8855234388183685070992) (lf 123158993305676) (lf 8855234388183685070992) (lf 8855234388183685070992)) (node (lf 1728707) (lf 9298239996915272777818) (lf 1728707) (lf 1728707)) (node (lf 958547) (lf 8191147079233580695564) (lf 958547) (lf 958547))) (node (node (lf 5973155865) (lf 14630838362) (lf 127558114213936) (lf 5973155865)) (node (lf 105015911211163) (lf 9371783753541599313964) (lf 105015911211163) (lf 105015911211163)) (node (lf 14564384969) (lf 1022421579084578838) (lf 14564384969) (lf 14564384969)) (node (lf 16712114393) (lf 7969840194643703595022) (lf 16712114393) (lf 16712114393))) (node (node (lf 98967322140834) (lf 1116987273641295900) (lf 1044957173300052048) (lf 98967322140834)) (node (lf 13356277955) (lf 8486511175887282241582) (lf 13356277955) (lf 13356277955)) (node (lf 15101321425) (lf 1022424878693253158) (lf 15101321425) (lf 15101321425)) (node (lf 3211529) (lf 7674701301061115166742) (lf 3211529) (lf 3211529)))) (node (node (node (lf 335889) (lf 3260743) (lf 6936804522011184791584) (lf 335889)) (node (lf 8707709974640019669132) (lf 98967723868206) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 14966988999) (lf 8043744288718243676218) (lf 14966988999) (lf 14966988999)) (node (lf 7315693645) (lf 5903633720499123699724) (lf 7315693645) (lf 7315693645))) (node (node (lf 3288604689) (lf 3449251) (lf 7010591501604692099110) (lf 3288604689)) (node (lf 101716973740197) (lf 126458467762266) (lf 101716973740197) (lf 101716973740197)) (node (lf 16443482309) (lf 9372063008604333998182) (lf 16443482309) (lf 16443482309)) (node (lf 2023603) (lf 8191210129628363997196) (lf 2023603) (lf 2023603))) (node (node (lf 120409073868947) (lf 17046683653) (lf 8191327247407931654200) (lf 120409073868947)) (node (lf 68723570745373) (lf 8486511174787770613804) (lf 68723570745373) (lf 68723570745373)) (node (lf 122610379350227) (lf 1022420479841370138) (lf 122610379350227) (lf 122610379350227)) (node (lf 14020088513050675347516) (lf 5903651740395191353366) (lf 14020088513050675347516) (lf 14020088513050675347516))) (node (node (lf 1035923583015338118) (lf 981883680853491740) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 14430036163) (lf 981883680853508148) (lf 14430036163) (lf 14430036163)) (node (lf 1859779) (lf 127558583975984) (lf 1859779) (lf 1859779)) (node (lf 3162391) (lf 6789122479731647971354) (lf 3162391) (lf 3162391)))) (node (node (node (lf 1006739467) (lf 3424599) (lf 7674701306558673305632) (lf 1006739467)) (node (lf 97318524477583) (lf 117659824472116) (lf 97318524477583) (lf 97318524477583)) (node (lf 1071978771065127054) (lf 9150566957436944203852) (lf 1071978771065127054) (lf 1071978771065127054)) (node (lf 8523735143) (lf 990876589812301836) (lf 8523735143) (lf 8523735143))) (node (node (lf 5570224147) (lf 3506559) (lf 8191291208715307974694) (lf 5570224147)) (node (lf 34638307680279) (lf 131956831289446) (lf 34638307680279) (lf 34638307680279)) (node (lf 103367511432038939215151126) (lf 1022425976460066828) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 16712114357) (lf 6493929531958414721038) (lf 16712114357) (lf 16712114357))) (node (node (lf 1318945) (lf 1008923970718318597) (lf 7969930291925018607676) (lf 1318945)) (node (lf 69823216705591) (lf 9371756733043346669614) (lf 69823216705591) (lf 69823216705591)) (node (lf 15101305037) (lf 1022418281220735008) (lf 15101305037) (lf 15101305037)) (node (lf 14093884496544365527102) (lf 8191075027137100775446) (lf 14093884496544365527102) (lf 14093884496544365527102))) (node (node (lf 15637815465) (lf 1144016568389681180) (lf 15637815465) (lf 15637815465)) (node (lf 14027399365) (lf 9298140896832749518900) (lf 14027399365) (lf 14027399365)) (node (lf 9076870068535266394310) (lf 1130522266342981692) (lf 9076870068535266394310) (lf 9076870068535266394310)) (node (lf 3195173) (lf 990888685379911706) (lf 3195173) (lf 3195173))))) (node (node (node (node (lf 155659) (lf 3424567) (lf 990910675612794906) (lf 155659)) (node (lf 6862972516324592599178) (lf 1144037459110920220) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 44535388921925) (lf 1144026463994478646) (lf 44535388921925) (lf 44535388921925)) (node (lf 909411) (lf 127558584156230) (lf 909411) (lf 909411))) (node (node (lf 81000833945388945089052676) (lf 3424613) (lf 6936768495413189017636) (lf 81000833945388945089052676)) (node (lf 11216124826914660876304) (lf 112162668904506) (lf 11216124826914660876304) (lf 11216124826914660876304)) (node (lf 132506252353741) (lf 9298194958719975735382) (lf 132506252353741) (lf 132506252353741)) (node (lf 16175194321) (lf 6936723446222775697420) (lf 16175194321) (lf 16175194321))) (node (node (lf 10256777044238889312262) (lf 11678048302) (lf 990896383437815856) (lf 10256777044238889312262)) (node (lf 34638710399003) (lf 8264952087519248678956) (lf 34638710399003) (lf 34638710399003)) (node (lf 66526963769431) (lf 124809334865934) (lf 66526963769431) (lf 66526963769431)) (node (lf 16577781975) (lf 8191102044336818536462) (lf 16577781975) (lf 16577781975))) (node (node (lf 8338730055520019054755) (lf 16643981340) (lf 127558114328638) (lf 8338730055520019054755)) (node (lf 12685025441) (lf 963865984480493614) (lf 12685025441) (lf 12685025441)) (node (lf 53332690018385) (lf 1022424878559035428) (lf 53332690018385) (lf 53332690018385)) (node (lf 2040049) (lf 6936804516513626652694) (lf 2040049) (lf 2040049)))) (node (node (node (lf 106501) (lf 3277117) (lf 7969741125347505913888) (lf 106501)) (node (lf 97318390243469) (lf 11543167020) (lf 97318390243469) (lf 97318390243469)) (node (lf 121509793800333) (lf 139646433263670) (lf 121509793800333) (lf 121509793800333)) (node (lf 1859787) (lf 127558584352862) (lf 1859787) (lf 1859787))) (node (node (lf 96216999387275) (lf 3457393) (lf 7674728330355460833316) (lf 96216999387275)) (node (lf 3959873587) (lf 138552156323916) (lf 3959873587) (lf 3959873587)) (node (lf 14430134419) (lf 1035951066443448416) (lf 14430134419) (lf 14430134419)) (node (lf 974899) (lf 7969822179145682452492) (lf 974899) (lf 974899))) (node (node (lf 1319065) (lf 819205) (lf 7969840217733447778360) (lf 1319065)) (node (lf 9224218816401005428890) (lf 9298077842039919706156) (lf 9224218816401005428890) (lf 9224218816401005428890)) (node (lf 136904298930391) (lf 1022431474689376278) (lf 136904298930391) (lf 136904298930391)) (node (lf 16711884985) (lf 7969849201842958352398) (lf 16711884985) (lf 16711884985))) (node (node (lf 56628540153895) (lf 837765192095219740) (lf 127558248792158) (lf 56628540153895)) (node (lf 1613893) (lf 1116988373153382446) (lf 1613893) (lf 1613893)) (node (lf 15101305049) (lf 124809335062566) (lf 15101305049) (lf 15101305049)) (node (lf 3326217) (lf 990900779739562006) (lf 3326217) (lf 3326217)))) (node (node (node (lf 1187975) (lf 3391821) (lf 7969822190140798730272) (lf 1187975)) (node (lf 34637904994347) (lf 117659421818926) (lf 34637904994347) (lf 34637904994347)) (node (lf 16040730767) (lf 1008908577824047162) (lf 16040730767) (lf 16040730767)) (node (lf 7315497005) (lf 6789077436038792790028) (lf 7315497005) (lf 7315497005))) (node (node (lf 10805715087) (lf 3375485) (lf 1044936279760240678) (lf 10805715087)) (node (lf 12148170917) (lf 139652607492186) (lf 12148170917) (lf 12148170917)) (node (lf 1098999269854691524) (lf 1022401787203895308) (lf 1098999269854691524) (lf 1098999269854691524)) (node (lf 1859795) (lf 990906276626694156) (lf 1859795) (lf 1859795))) (node (node (lf 119859250946194) (lf 981879282806915079) (lf 1044957171689439288) (lf 119859250946194)) (node (lf 12685107373) (lf 1080958476085919788) (lf 12685107373) (lf 12685107373)) (node (lf 121510733373595) (lf 1022425977399590938) (lf 121510733373595) (lf 121510733373595)) (node (lf 16980549869) (lf 990876590483390486) (lf 16980549869) (lf 16980549869))) (node (node (lf 3825541159) (lf 1080962874132037660) (lf 3825541159) (lf 3825541159)) (node (lf 8486466154191170060422) (lf 7896044232040197341236) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 13134604257418382426148) (lf 1022424879901212728) (lf 13134604257418382426148) (lf 13134604257418382426148)) (node (lf 3293463) (lf 1044923084815204378) (lf 3293463) (lf 3293463)))) (node (node (node (lf 5033385995) (lf 3342681) (lf 1044939577892519968) (lf 5033385995)) (node (lf 96218744414351) (lf 126455917625396) (lf 96218744414351) (lf 96218744414351)) (node (lf 62128917192781) (lf 9371954907919625748556) (lf 62128917192781) (lf 62128917192781)) (node (lf 1974511) (lf 6789122472035066576908) (lf 1974511) (lf 1974511))) (node (node (lf 1466515) (lf 1105948) (lf 999920074696146982) (lf 1466515)) (node (lf 1515577) (lf 136355548954736) (lf 1515577) (lf 1515577)) (node (lf 135804653084887) (lf 138003474382860) (lf 135804653084887) (lf 135804653084887)) (node (lf 2023543) (lf 990874390923231246) (lf 2023543) (lf 2023543))) (node (node (lf 10625756950164750401552) (lf 1035951068658057312) (lf 990910677894496316) (lf 10625756950164750401552)) (node (lf 1432213954964701230) (lf 1116988373153005614) (lf 1432213954964701230) (lf 1432213954964701230)) (node (lf 1826911) (lf 1022421579755667488) (lf 1826911) (lf 1826911)) (node (lf 17114783935) (lf 990882088041611286) (lf 17114783935) (lf 17114783935))) (node (node (lf 3154485291) (lf 1035940071326973980) (lf 3154485291) (lf 3154485291)) (node (lf 15638143177) (lf 9298167918430513791028) (lf 15638143177) (lf 15638143177)) (node (lf 9076870067985174806694) (lf 127558584074300) (lf 9076870067985174806694) (lf 9076870067985174806694)) (node (lf 3227943) (lf 7969822186842263846938) (lf 3227943) (lf 3227943))))) (node (node (node (node (lf 548883) (lf 3227961) (lf 1044957169676173338) (lf 548883)) (node (lf 26941055082509) (lf 138546787418140) (lf 26941055082509) (lf 26941055082509)) (node (lf 12249124497688531386380) (lf 1035945568885194806) (lf 12249124497688531386380) (lf 12249124497688531386380)) (node (lf 811051) (lf 138003474939984) (lf 811051) (lf 811051))) (node (node (lf 112709673787531) (lf 3359079) (lf 8191147092427720228900) (lf 112709673787531)) (node (lf 11879702673) (lf 12483067962) (lf 11879702673) (lf 11879702673)) (node (lf 8855446076609772716176) (lf 9372062999808240975958) (lf 8855446076609772716176) (lf 8855446076609772716176)) (node (lf 16175177937) (lf 8191102043237306908684) (lf 16175177937) (lf 16175177937))) (node (node (lf 117657945956486) (lf 442375) (lf 1044943977012838448) (lf 117657945956486)) (node (lf 94905178115550791936065562) (lf 9371756731943835041836) (lf 94905178115550791936065562) (lf 94905178115550791936065562)) (node (lf 66526963769417) (lf 1022405086409916438) (lf 66526963769417) (lf 66526963769417)) (node (lf 1693419988264583256) (lf 7674638246268285353998) (lf 1693419988264583256) (lf 1693419988264583256))) (node (node (lf 55528894341157) (lf 810742494416699420) (lf 990906280519008326) (lf 55528894341157)) (node (lf 1515697) (lf 9371909855430677545006) (lf 1515697) (lf 1515697)) (node (lf 1585320401457315920) (lf 124809335046180) (lf 1585320401457315920) (lf 1585320401457315920)) (node (lf 3162371) (lf 1044936278686498838) (lf 3162371) (lf 3162371)))) (node (node (node (lf 188423) (lf 3350935) (lf 6936768493214165762080) (lf 188423)) (node (lf 103915460010125) (lf 119858310889516) (lf 103915460010125) (lf 103915460010125)) (node (lf 8117504253868195217548) (lf 1144046255204073526) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 1663147) (lf 6124958620587021942796) (lf 1663147) (lf 1663147))) (node (node (lf 1187857) (lf 3391859) (lf 127558114115620) (lf 1187857)) (node (lf 12550824099) (lf 14362116182) (lf 12550824099) (lf 12550824099)) (node (lf 1810643) (lf 9371981940512506298464) (lf 1810643) (lf 1810643)) (node (lf 111830139851395718072385586) (lf 7674692288364302270476) (lf 111830139851395718072385586) (lf 111830139851395718072385586))) (node (node (lf 14564139161) (lf 15436144742) (lf 990896383974686776) (lf 14564139161)) (node (lf 33539064504349) (lf 8486466138791496826924) (lf 33539064504349) (lf 33539064504349)) (node (lf 1794139) (lf 1022439171270885398) (lf 1794139) (lf 1794139)) (node (lf 1007707) (lf 1044943974731137038) (lf 1007707) (lf 1007707))) (node (node (lf 88859811084653856798556166) (lf 95664222879772) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 13758931139) (lf 9298194936729743179822) (lf 13758931139) (lf 13758931139)) (node (lf 15101272273) (lf 1130506872374657072) (lf 15101272273) (lf 15101272273)) (node (lf 3260685) (lf 8191291199919214952470) (lf 3260685) (lf 3260685)))) (node (node (node (lf 1253521) (lf 3539277) (lf 7010609512704666730528) (lf 1253521)) (node (lf 61027123601455) (lf 126455514972206) (lf 61027123601455) (lf 61027123601455)) (node (lf 16040845511) (lf 1144016568390025274) (lf 16040845511) (lf 16040845511)) (node (lf 16980484301) (lf 7969669056758351577100) (lf 16980484301) (lf 16980484301))) (node (node (lf 11879456909) (lf 3473789) (lf 990895283255083046) (lf 11879456909)) (node (lf 16443154597) (lf 136354475212896) (lf 16443154597) (lf 16443154597)) (node (lf 48934106587159) (lf 1022413881831981068) (lf 48934106587159) (lf 48934106587159)) (node (lf 2007157) (lf 1044953870201716748) (lf 2007157) (lf 2007157))) (node (node (lf 18143888236557) (lf 1135002771930857477) (lf 8191210156016643063868) (lf 18143888236557)) (node (lf 139100906021037) (lf 9371981911925203976236) (lf 139100906021037) (lf 139100906021037)) (node (lf 9224371956933029675162) (lf 138003474497562) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 16980484285) (lf 6789122477532624715798) (lf 16980484285) (lf 16980484285))) (node (node (lf 11342766245) (lf 102258474139676) (lf 11342766245) (lf 11342766245)) (node (lf 5973286983) (lf 9371783757939645825076) (lf 5973286983) (lf 5973286983)) (node (lf 13208400242012121219110) (lf 138003474743352) (lf 13208400242012121219110) (lf 13208400242012121219110)) (node (lf 3391773) (lf 7010510430214329516058) (lf 3391773) (lf 3391773)))) (node (node (node (lf 13624254603) (lf 3473755) (lf 1044942876427452448) (lf 13624254603)) (node (lf 7010555477762724118670) (lf 139650057355316) (lf 7010555477762724118670) (lf 7010555477762724118670)) (node (lf 12396644407632368042000) (lf 1144026463994675276) (lf 12396644407632368042000) (lf 12396644407632368042000)) (node (lf 16040911023) (lf 990879888347234316) (lf 16040911023) (lf 16040911023))) (node (node (lf 14161207443) (lf 117656804573212) (lf 7010591507102250238000) (lf 14161207443)) (node (lf 66524279119913) (lf 139654620758136) (lf 66524279119913) (lf 66524279119913)) (node (lf 122609976631495) (lf 1022405085873045518) (lf 122609976631495) (lf 122609976631495)) (node (lf 8121147447) (lf 6493974567954688507918) (lf 8121147447) (lf 8121147447))) (node (node (lf 15100813457) (lf 11543085084) (lf 1044957171957874748) (lf 15100813457)) (node (lf 140200551866543) (lf 7896044228741662457902) (lf 140200551866543) (lf 140200551866543)) (node (lf 69825364451415) (lf 1130517866417356832) (lf 69825364451415) (lf 69825364451415)) (node (lf 17114833145) (lf 7674593214670058078230) (lf 17114833145) (lf 17114833145))) (node (node (lf 3959808043) (lf 981902372551442460) (lf 3959808043) (lf 3959808043)) (node (lf 6107521091) (lf 9372080995515052818484) (lf 6107521091) (lf 6107521091)) (node (lf 136904835915977) (lf 138003474792510) (lf 136904835915977) (lf 136904835915977)) (node (lf 3440941) (lf 990895282449776666) (lf 3440941) (lf 3440941))))) (node (node (node (node (lf 1597575) (lf 3391803) (lf 7010501426313609642016) (lf 1597575)) (node (lf 90673421238059478307651596) (lf 1144040757645852700) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 112713566560397) (lf 1144031961552699446) (lf 112713566560397) (lf 112713566560397)) (node (lf 1941731) (lf 124809335472216) (lf 1941731) (lf 1941731))) (node (node (lf 112159850864778) (lf 3539303) (lf 1044936279626022948) (lf 112159850864778)) (node (lf 11879686289) (lf 138550948364346) (lf 11879686289) (lf 11879686289)) (node (lf 6107586579) (lf 1135026961187111002) (lf 6107586579) (lf 6107586579)) (node (lf 132506789224625) (lf 7010555458514021908492) (lf 132506789224625) (lf 132506789224625))) (node (node (lf 3825410071) (lf 13691314252) (lf 1044949474571059248) (lf 3825410071)) (node (lf 103916399648923) (lf 7527109346167288709164) (lf 103916399648923) (lf 103916399648923)) (node (lf 12691900403601495359512) (lf 1022413882503069718) (lf 12691900403601495359512) (lf 12691900403601495359512)) (node (lf 16712130777) (lf 1044931880103051278) (lf 16712130777) (lf 16712130777))) (node (node (lf 99517413499043) (lf 963864884028997660) (lf 990910679236673616) (lf 99517413499043)) (node (lf 1597507) (lf 9150566940944269787182) (lf 1597507) (lf 1597507)) (node (lf 123710025212113) (lf 1022418281623388198) (lf 123710025212113) (lf 123710025212113)) (node (lf 3416479) (lf 7969840199041750106134) (lf 3416479) (lf 3416479)))) (node (node (node (lf 1237127) (lf 3342661) (lf 7969786161343779700768) (lf 1237127)) (node (lf 6936768500368374268044) (lf 131952938975276) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 8707854109071898083468) (lf 8043699252721969889338) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 8389533805) (lf 7674485122781442850828) (lf 8389533805) (lf 8389533805))) (node (node (lf 5435957263) (lf 3252619) (lf 990888686185218086) (lf 5435957263)) (node (lf 33538930286629) (lf 138552827412566) (lf 33538930286629) (lf 33538930286629)) (node (lf 1810649) (lf 1144046255204073572) (lf 1810649) (lf 1810649)) (node (lf 2007219) (lf 1044938477038698508) (lf 2007219) (lf 2007219))) (node (node (lf 50031738724379) (lf 16644104312) (lf 990906279579484216) (lf 50031738724379)) (node (lf 68723570860061) (lf 9371909854331165917228) (lf 68723570860061) (lf 68723570860061)) (node (lf 12765696389844703002650) (lf 1022408385213284378) (lf 12765696389844703002650) (lf 12765696389844703002650)) (node (lf 2056411) (lf 8191327224318187470862) (lf 2056411) (lf 2056411))) (node (node (lf 783718705347707014) (lf 1144009971319816220) (lf 783718705347707014) (lf 783718705347707014)) (node (lf 12027664485213765386246) (lf 9298276001523035996206) (lf 12027664485213765386246) (lf 12027664485213765386246)) (node (lf 8302034753247350751392) (lf 1022431476434206768) (lf 8302034753247350751392) (lf 8302034753247350751392)) (node (lf 3211535) (lf 999920073622405142) (lf 3211535) (lf 3211535)))) (node (node (node (lf 1646745) (lf 3260753) (lf 8191201133424225517600) (lf 1646745)) (node (lf 91277957880799342247591950) (lf 139649654702126) (lf 91277957880799342247591950) (lf 91277957880799342247591950)) (node (lf 1071978771065159878) (lf 8265105227498765598796) (lf 1071978771065159878) (lf 1071978771065159878)) (node (lf 1957999) (lf 6789095450437302304780) (lf 1957999) (lf 1957999))) (node (node (lf 14027202705) (lf 3383707) (lf 8191210143922015158310) (lf 14027202705)) (node (lf 34638441930791) (lf 16107044964) (lf 34638441930791) (lf 34638441930791)) (node (lf 48934106488855) (lf 1022420478901846028) (lf 48934106488855) (lf 48934106488855)) (node (lf 8389566565) (lf 5682272792713718054926) (lf 8389566565) (lf 8389566565))) (node (node (lf 1279039888305635340) (lf 139646432886789) (lf 1044942878306500668) (lf 1279039888305635340)) (node (lf 139100905971885) (lf 6862999539014284247086) (lf 139100905971885) (lf 139100905971885)) (node (lf 123709890977997) (lf 1022408385615937568) (lf 123709890977997) (lf 123709890977997)) (node (lf 69826438225983) (lf 7305631311597431685142) (lf 69826438225983) (lf 69826438225983))) (node (node (lf 11879653541) (lf 139646432886812) (lf 11879653541) (lf 11879653541)) (node (lf 13490512069) (lf 9298122882434240004148) (lf 13490512069) (lf 13490512069)) (node (lf 135805324288199) (lf 1022425979681292348) (lf 135805324288199) (lf 135805324288199)) (node (lf 3211553) (lf 6936768489915630878746) (lf 3211553) (lf 3211553)))) (node (node (node (lf 11476885643) (lf 3318163) (lf 990906277968871456) (lf 11476885643)) (node (lf 8781505959783715618958) (lf 14630469686) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 14027432137) (lf 1008923970986836054) (lf 14027432137) (lf 14027432137)) (node (lf 1974385) (lf 7010501415318493364236) (lf 1974385) (lf 1974385))) (node (node (lf 1253523) (lf 9060515868) (lf 7010609521500759752752) (lf 1253523)) (node (lf 11511308765289616048152) (lf 7895990184446622285868) (lf 11511308765289616048152) (lf 11511308765289616048152)) (node (lf 9076798002144061571270) (lf 1130500273023090702) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 7986798679) (lf 7969714093854136991758) (lf 7986798679) (lf 7986798679))) (node (node (lf 2886000675) (lf 12482723868) (lf 7969930293024530235454) (lf 2886000675)) (node (lf 12819308721) (lf 9150422825756193669166) (lf 12819308721) (lf 12819308721)) (node (lf 15101321431) (lf 138003474546720) (lf 15101321431) (lf 15101321431)) (node (lf 2089209) (lf 1044926383081701398) (lf 2089209) (lf 2089209))) (node (node (lf 11611234467) (lf 1008926169741606940) (lf 11611234467) (lf 11611234467)) (node (lf 14698520779) (lf 1116994970222805046) (lf 14698520779) (lf 14698520779)) (node (lf 1080992019110232232) (lf 1022435875822960708) (lf 1080992019110232232) (lf 1080992019110232232)) (node (lf 3178801) (lf 7969849208440028119066) (lf 3178801) (lf 3178801)))))) (node (node (node (node (node (lf 548869) (lf 3424565) (lf 990900780007997466) (lf 548869)) (node (lf 11745452171) (lf 1035951066443415580) (lf 11745452171) (lf 11745452171)) (node (lf 14698504387) (lf 112156897542198) (lf 14698504387) (lf 14698504387)) (node (lf 893027) (lf 1022435875957178438) (lf 893027) (lf 893027))) (node (node (lf 42333143965709) (lf 3514795) (lf 1044957170078826528) (lf 42333143965709)) (node (lf 62125695672337) (lf 16643981366) (lf 62125695672337) (lf 62125695672337)) (node (lf 16175079633) (lf 1117010363385938006) (lf 16175079633) (lf 16175079633)) (node (lf 1657386792527724592) (lf 990882087370522636) (lf 1657386792527724592) (lf 1657386792527724592))) (node (node (lf 10256632912558071889926) (lf 138547525812252) (lf 990895283926171696) (lf 10256632912558071889926)) (node (lf 16711622809) (lf 6862999537914772619308) (lf 16711622809) (lf 16711622809)) (node (lf 9076798001593970114710) (lf 1022431474152505358) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 16712130775) (lf 7305658328797149446158) (lf 16712130775) (lf 16712130775))) (node (node (lf 11476983971) (lf 819228) (lf 8191327250706466537534) (lf 11476983971)) (node (lf 1564833) (lf 9150503890549486485550) (lf 1564833) (lf 1564833)) (node (lf 17114587351) (lf 1022413883442593828) (lf 17114587351) (lf 17114587351)) (node (lf 2072817) (lf 7969786155846221561878) (lf 2072817) (lf 2072817)))) (node (node (node (lf 1597587) (lf 3178813) (lf 6789149504627947126816) (lf 1597587)) (node (lf 95119232770189) (lf 1144052852273938460) (lf 95119232770189) (lf 95119232770189)) (node (lf 130306960662733) (lf 123152013983798) (lf 130306960662733) (lf 130306960662733)) (node (lf 2056431) (lf 124809469722718) (lf 2056431) (lf 2056431))) (node (node (lf 1215980696489771014) (lf 3375473) (lf 1044938478649311268) (lf 1215980696489771014)) (node (lf 1466419) (lf 126457528238156) (lf 1466419) (lf 1466419)) (node (lf 1728659) (lf 9372026973210245202010) (lf 1728659) (lf 1728659)) (node (lf 958515) (lf 6936804511016068513804) (lf 958515) (lf 958515))) (node (node (lf 1253527) (lf 15033171973) (lf 1044957171152568368) (lf 1253527)) (node (lf 9224227824150620029098) (lf 8043699245025388494892) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 16711885015) (lf 1130507970141470742) (lf 16711885015) (lf 16711885015)) (node (lf 16712114361) (lf 990895281644470286) (lf 16712114361) (lf 16712114361))) (node (node (lf 98967590576290) (lf 1135001672419213340) (lf 999920078051590232) (lf 98967590576290)) (node (lf 13624713411) (lf 9298167915131978907694) (lf 13624713411) (lf 13624713411)) (node (lf 123710025113761) (lf 1022425978204897318) (lf 123710025113761) (lf 123710025113761)) (node (lf 3227913) (lf 7969849206241004863510) (lf 3227913) (lf 3227913)))) (node (node (node (lf 598033) (lf 3342663) (lf 7010591498306157215776) (lf 598033)) (node (lf 8707709976289488437388) (lf 11677384750) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 14027382927) (lf 8265105217603160948794) (lf 14027382927) (lf 14027382927)) (node (lf 7315693613) (lf 6051207673089068548108) (lf 7315693613) (lf 7315693613))) (node (node (lf 5436088337) (lf 3473785) (lf 7674674288259443916838) (lf 5436088337)) (node (lf 12416622771) (lf 131956025983066) (lf 12416622771) (lf 12416622771)) (node (lf 1810629) (lf 9372081023002843512934) (lf 1810629) (lf 1810629)) (node (lf 2056419) (lf 990899679556829196) (lf 2056419) (lf 2056419))) (node (node (lf 120409073868939) (lf 17046683655) (lf 1044953873154506808) (lf 120409073868939)) (node (lf 11658900734477227950124) (lf 8855446056262632734764) (lf 11658900734477227950124) (lf 11658900734477227950124)) (node (lf 122610379350219) (lf 1130506870898262042) (lf 122610379350219) (lf 122610379350219)) (node (lf 1711436586065756220) (lf 6125012669280108625942) (lf 1711436586065756220) (lf 1711436586065756220))) (node (node (lf 1384489) (lf 1008905279020367900) (lf 1384489) (lf 1384489)) (node (lf 15503777987) (lf 1008905279020384308) (lf 15503777987) (lf 15503777987)) (node (lf 1859747) (lf 1022420481854636088) (lf 1859747) (lf 1859747)) (node (lf 3211543) (lf 7674566195271317061658) (lf 3211543) (lf 3211543)))) (node (node (node (lf 1812045835) (lf 3178841) (lf 7969849211738563002400) (lf 1812045835)) (node (lf 105015240155279) (lf 119858847760436) (lf 105015240155279) (lf 105015240155279)) (node (lf 1071978770662473870) (lf 1008918473428697164) (lf 1071978770662473870) (lf 1071978770662473870)) (node (lf 7449927727) (lf 6051252709085342334988) (lf 7449927727) (lf 7449927727))) (node (node (lf 5570256915) (lf 3539327) (lf 1044949473899970598) (lf 5570256915)) (node (lf 34638307581975) (lf 136354877866086) (lf 34638307581975) (lf 34638307581975)) (node (lf 122610110882003) (lf 1022431474018287628) (lf 122610110882003) (lf 122610110882003)) (node (lf 2072821) (lf 6936651389728249266190) (lf 2072821) (lf 2072821))) (node (node (lf 53328528777241) (lf 1008923973335646294) (lf 990906279847919676) (lf 53328528777241)) (node (lf 69823216705583) (lf 837765192095285294) (lf 69823216705583) (lf 69823216705583)) (node (lf 139103322218701) (lf 1130504672277626912) (lf 139103322218701) (lf 139103322218701)) (node (lf 115457101795695841518534718) (lf 1044923084546768918) (lf 115457101795695841518534718) (lf 115457101795695841518534718))) (node (node (lf 15637881001) (lf 981896874993221660) (lf 15637881001) (lf 15637881001)) (node (lf 15638012101) (lf 9371927873127721943092) (lf 15638012101) (lf 15638012101)) (node (lf 9076870068535266394278) (lf 120958896332860) (lf 9076870068535266394278) (lf 9076870068535266394278)) (node (lf 3227941) (lf 6936804518712649908250) (lf 3227941) (lf 3227941))))) (node (node (node (node (lf 286731) (lf 3522871) (lf 8191327230915257237530) (lf 286731)) (node (lf 1417261) (lf 126450683117596) (lf 1417261) (lf 1417261)) (node (lf 42336231399437) (lf 981902372551442486) (lf 42336231399437) (lf 42336231399437)) (node (lf 909387) (lf 1022435876628267088) (lf 909387) (lf 909387))) (node (node (lf 81000834017446539126980612) (lf 3457381) (lf 7010555471708161441828) (lf 81000834017446539126980612)) (node (lf 11879702701) (lf 117660227125306) (lf 11879702701) (lf 11879702701)) (node (lf 132505178579089) (lf 9298239994716249522262) (lf 132505178579089) (lf 132505178579089)) (node (lf 16175194289) (lf 7010510422517748121612) (lf 16175194289) (lf 16175194289))) (node (node (lf 118207768879251) (lf 12080021511) (lf 8191210149419573297200) (lf 118207768879251)) (node (lf 94905178124558541550665770) (lf 8855247897879028072492) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (node (lf 53332287348761) (lf 138003474399246) (lf 53332287348761) (lf 53332287348761)) (node (lf 1144050661371723990) (lf 6789194530728616263694) (lf 1144050661371723990) (lf 1144050661371723990))) (node (node (lf 1351717) (lf 16912449564) (lf 7674737355146901635140) (lf 1351717)) (node (lf 1548465) (lf 8855401021365870575662) (lf 1548465) (lf 1548465)) (node (lf 53332690018337) (lf 1022425978070679588) (lf 53332690018337) (lf 53332690018337)) (node (lf 2040033) (lf 7674674279463350894614) (lf 2040033) (lf 2040033)))) (node (node (node (lf 303109) (lf 3309885) (lf 990883188224344096) (lf 303109)) (node (lf 130304007577765) (lf 102266124582956) (lf 130304007577765) (lf 130304007577765)) (node (lf 130305886822541) (lf 1117019159478976566) (lf 130305886822541) (lf 130305886822541)) (node (lf 1859755) (lf 5534662810227242549260) (lf 1859755) (lf 1859755))) (node (node (lf 11745239183) (lf 3482023) (lf 7969876235535350530084) (lf 11745239183)) (node (lf 12550840499) (lf 139651667968076) (lf 12550840499) (lf 12550840499)) (node (lf 14698569923) (lf 1080987063388242016) (lf 14698569923) (lf 14698569923)) (node (lf 811091) (lf 990893082486964236) (lf 811091) (lf 811091))) (node (node (lf 1515673) (lf 819207) (lf 990895284463042616) (lf 1515673)) (node (lf 9224227823600260169882) (lf 8043744281021662281772) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 123709622509721) (lf 1022435872735952918) (lf 123709622509721) (lf 123709622509721)) (node (lf 9187586568371679461560) (lf 990896381156114446) (lf 9187586568371679461560) (lf 9187586568371679461560))) (node (node (lf 56628540137507) (lf 918829986595848220) (lf 56628540137507) (lf 56628540137507)) (node (lf 55530505150531) (lf 1135002771931299886) (lf 55530505150531) (lf 55530505150531)) (node (lf 15101305041) (lf 127558583894054) (lf 15101305041) (lf 15101305041)) (node (lf 3178765) (lf 1044943975268007958) (lf 3178765) (lf 3178765)))) (node (node (node (lf 1253511) (lf 3440973) (lf 990893083829141536) (lf 1253511)) (node (lf 34637904994343) (lf 119858445107246) (lf 34637904994343) (lf 34637904994343)) (node (lf 14966939847) (lf 8855446063959214129210) (lf 14966939847) (lf 14966939847)) (node (lf 16980517101) (lf 6936651388628737638412) (lf 16980517101) (lf 16980517101))) (node (node (lf 11879456911) (lf 3391869) (lf 7010609516003201613862) (lf 11879456911)) (node (lf 12685090997) (lf 15033204832) (lf 12685090997) (lf 12685090997)) (node (lf 1761367) (lf 1022405085738827788) (lf 1761367) (lf 1761367)) (node (lf 1859763) (lf 8191291194421656813580) (lf 1859763) (lf 1859763))) (node (node (lf 119859250946186) (lf 1035922479140667399) (lf 7674701321951836094524) (lf 119859250946186)) (node (lf 16980091067) (lf 1135001672419672108) (lf 16980091067) (lf 16980091067)) (node (lf 122610245066907) (lf 1022431474957811738) (lf 122610245066907) (lf 122610245066907)) (node (lf 16980549853) (lf 6051252714582900473878) (lf 16980549853) (lf 16980549853))) (node (node (lf 3288670245) (lf 1116991671687872540) (lf 3288670245) (lf 3288670245)) (node (lf 1646665) (lf 8043618184630142189620) (lf 1646665) (lf 1646665)) (node (lf 107598678076771388835266596) (lf 1022431476971077688) (lf 107598678076771388835266596) (lf 107598678076771388835266596)) (node (lf 3162395) (lf 990882088310046746) (lf 3162395) (lf 3162395)))) (node (node (node (lf 9597722763) (lf 3359067) (lf 7305793446681575456800) (lf 9597722763)) (node (lf 105015105904783) (lf 131953475846196) (lf 105015105904783) (lf 105015105904783)) (node (lf 62127843418129) (lf 1035940071327170636) (lf 62127843418129) (lf 62127843418129)) (node (lf 16175194287) (lf 7010483400919983849484) (lf 16175194287) (lf 16175194287))) (node (node (lf 1728659) (lf 95666571690012) (lf 127558114132006) (lf 1728659)) (node (lf 66524279136309) (lf 138554572243056) (lf 66524279136309) (lf 66524279136309)) (node (lf 122610110881943) (lf 1022439170599796748) (lf 122610110881943) (lf 122610110881943)) (node (lf 8523817079) (lf 5903651735997144842254) (lf 8523817079) (lf 8523817079))) (node (node (lf 1297089471455625232) (lf 1135030260460388448) (lf 8191327249606954909756) (lf 1297089471455625232)) (node (lf 12819325103) (lf 1135002771930923054) (lf 12819325103) (lf 12819325103)) (node (lf 53332690034775) (lf 1022424878290599968) (lf 53332690034775) (lf 53332690034775)) (node (lf 17114718431) (lf 6936723451720333836310) (lf 17114718431) (lf 17114718431))) (node (node (lf 3020251171) (lf 1080976068271767580) (lf 3020251171) (lf 3020251171)) (node (lf 1663051) (lf 9371954894725486215220) (lf 1663051) (lf 1663051)) (node (lf 136905372803303) (lf 1022424880303865918) (lf 136905372803303) (lf 136905372803303)) (node (lf 3309863) (lf 990893083426488346) (lf 3309863) (lf 3309863))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3277113) (lf 6125057710773940551712) (lf 77978150488493595035746308)) (node (lf 33538393350157) (lf 139646433263644) (lf 33538393350157) (lf 33538393350157)) (node (lf 12249124496039062568972) (lf 1080981565829988406) (lf 12249124496039062568972) (lf 12249124496039062568972)) (node (lf 614443) (lf 1022439175163199568) (lf 614443) (lf 614443))) (node (node (lf 112711552835723) (lf 3408231) (lf 1044931881579446308) (lf 112711552835723)) (node (lf 16174686383) (lf 126456320278586) (lf 16174686383) (lf 16174686383)) (node (lf 1728595) (lf 1008926170010091610) (lf 1728595) (lf 1728595)) (node (lf 16175177905) (lf 1044926382410612748) (lf 16175177905) (lf 16175177905))) (node (node (lf 117657878806662) (lf 1105974) (lf 7969930285327948841008) (lf 117657878806662)) (node (lf 94905178124557991190806554) (lf 918828887084285996) (lf 94905178124557991190806554) (lf 94905178124557991190806554)) (node (lf 12691900407449987498056) (lf 1130491477466808342) (lf 12691900407449987498056) (lf 12691900407449987498056)) (node (lf 1693419988264583224) (lf 7969786151448175050766) (lf 1693419988264583224) (lf 1693419988264583224))) (node (node (lf 88253503491431971867082756) (lf 94561624227868) (lf 1044949476047454278) (lf 88253503491431971867082756)) (node (lf 1515681) (lf 8265123225404600696878) (lf 1515681) (lf 1515681)) (node (lf 1585320401457315872) (lf 138003474579492) (lf 1585320401457315872) (lf 1585320401457315872)) (node (lf 3195139) (lf 7010609507207108591638) (lf 3195139) (lf 3195139)))) (node (node (node (lf 319495) (lf 3547567) (lf 7010555469509138186272) (lf 319495)) (node (lf 130304812884133) (lf 123156845821996) (lf 130304812884133) (lf 130304812884133)) (node (lf 8707800064226900869260) (lf 1135043453861691446) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 9224444023323630321834) (lf 6493893502061884063756) (lf 9224444023323630321834) (lf 9224444023323630321834))) (node (node (lf 1140973581) (lf 3424627) (lf 1044957170347261988) (lf 1140973581)) (node (lf 12550824083) (lf 126458199326806) (lf 12550824083) (lf 12550824083)) (node (lf 1728709) (lf 9372026976508780085344) (lf 1728709) (lf 1728709)) (node (lf 2023669) (lf 7969840193544191967244) (lf 2023669) (lf 2023669))) (node (node (lf 1269787) (lf 16107233392) (lf 8191210153817619808312) (lf 1269787)) (node (lf 68723570860085) (lf 8855401020266358947884) (lf 68723570860085) (lf 68723570860085)) (node (lf 52232909905947) (lf 127558583762966) (lf 52232909905947) (lf 52232909905947)) (node (lf 1007675) (lf 990906276760911886) (lf 1007675) (lf 1007675))) (node (node (lf 88859811120685952419553286) (lf 1080959575597105180) (lf 88859811120685952419553286) (lf 88859811120685952419553286)) (node (lf 13758963909) (lf 9371981913024715604014) (lf 13758963909) (lf 13758963909)) (node (lf 123709622460577) (lf 1130507971886301232) (lf 123709622460577) (lf 123709622460577)) (node (lf 3293453) (lf 990910675344359446) (lf 3293453) (lf 3293453)))) (node (node (node (lf 1384593) (lf 3178833) (lf 7674692299359418548256) (lf 1384593)) (node (lf 34637770711055) (lf 131953073193006) (lf 34637770711055) (lf 34637770711055)) (node (lf 14966907023) (lf 9372026955618059157562) (lf 14966907023) (lf 14966907023)) (node (lf 16980484269) (lf 990874390789013516) (lf 16980484269) (lf 16980484269))) (node (node (lf 14026940557) (lf 3506557) (lf 8191201136722760400934) (lf 14026940557)) (node (lf 9002857885867424759972) (lf 138553498501216) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 52232775721031) (lf 828739303894351884) (lf 52232775721031) (lf 52232775721031)) (node (lf 8389599349) (lf 999920072951316492) (lf 8389599349) (lf 8389599349))) (node (node (lf 33537319477275) (lf 1135002771930857479) (lf 1044939579771568188) (lf 33537319477275)) (node (lf 12685058221) (lf 9298276000423524368428) (lf 12685058221) (lf 12685058221)) (node (lf 9224362949183415074970) (lf 1022439171539320858) (lf 9224362949183415074970) (lf 9224362949183415074970)) (node (lf 16980353213) (lf 6936696430122569564182) (lf 16980353213) (lf 16980353213))) (node (node (lf 11879653543) (lf 112155286749212) (lf 11879653543) (lf 11879653543)) (node (lf 5436416069) (lf 918833286741590068) (lf 5436416069) (lf 5436416069)) (node (lf 13208400238163494748198) (lf 127558584041528) (lf 13208400238163494748198) (lf 13208400238163494748198)) (node (lf 3490077) (lf 7969741122048971030554) (lf 3490077) (lf 3490077)))) (node (node (node (lf 10403045515) (lf 3490139) (lf 7674737335355692335136) (lf 10403045515)) (node (lf 8781505959783715651750) (lf 12482723894) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 12396716465226405969936) (lf 9150621000632472748108) (lf 12396716465226405969936) (lf 12396716465226405969936)) (node (lf 2089199) (lf 1044923083875680268) (lf 2089199) (lf 2089199))) (node (node (lf 12013756563) (lf 123151744991237) (lf 7969822198936891752496) (lf 12013756563)) (node (lf 66524279119897) (lf 139654889193596) (lf 66524279119897) (lf 66524279119897)) (node (lf 135804653068487) (lf 1130491476929937422) (lf 135804653068487) (lf 135804653068487)) (node (lf 8523800679) (lf 6789122473134578204686) (lf 8523800679) (lf 8523800679))) (node (node (lf 123156108083344) (lf 11677319196) (lf 1044942878440718398) (lf 123156108083344)) (node (lf 139650796044462) (lf 8043618181331607306286) (lf 139650796044462) (lf 139650796044462)) (node (lf 1576312652513886294) (lf 1022435873407041568) (lf 1576312652513886294) (lf 1576312652513886294)) (node (lf 17114833121) (lf 7969741119849947774998) (lf 17114833121) (lf 17114833121))) (node (node (lf 3959775267) (lf 1008923970718318620) (lf 3959775267) (lf 3959775267)) (node (lf 12175256454401242972170) (lf 963872580610506806) (lf 12175256454401242972170) (lf 12175256454401242972170)) (node (lf 136904835915945) (lf 127558584090686) (lf 136904835915945) (lf 136904835915945)) (node (lf 3457325) (lf 8191201130125690634266) (lf 3457325) (lf 3457325))))) (node (node (node (node (lf 1204363) (lf 3440955) (lf 7231862355198526914592) (lf 1204363)) (node (lf 90673421238057828838834188) (lf 1135039055815114780) (lf 90673421238057828838834188) (lf 90673421238057828838834188)) (node (lf 121509793849485) (lf 1008926169741606966) (lf 121509793849485) (lf 121509793849485)) (node (lf 2056429) (lf 138003475005528) (lf 2056429) (lf 2056429))) (node (node (lf 918828891648401546) (lf 3359083) (lf 7010609514903689986084) (lf 918828891648401546)) (node (lf 16174686381) (lf 139650460008506) (lf 16174686381) (lf 16174686381)) (node (lf 12470404365078690807826) (lf 1144034160576069722) (lf 12470404365078690807826) (lf 12470404365078690807826)) (node (lf 16174948529) (lf 7674638245168773726220) (lf 16174948529) (lf 16174948529))) (node (node (lf 5972893719) (lf 14362001413) (lf 990910677089189936) (lf 5972893719)) (node (lf 103916399583387) (lf 8264979109117012951084) (lf 103916399583387) (lf 103916399583387)) (node (lf 103972048137830297584074776) (lf 1130500273559961622) (lf 103972048137830297584074776) (lf 103972048137830297584074776)) (node (lf 16712130745) (lf 7010591488410552565774) (lf 16712130745) (lf 16712130745))) (node (node (lf 99517413531813) (lf 1008900880973791260) (lf 1044953874765119568) (lf 99517413531813)) (node (lf 4765294659) (lf 9298140893534214635566) (lf 4765294659) (lf 4765294659)) (node (lf 15101321437) (lf 1022420480646676518) (lf 15101321437) (lf 15101321437)) (node (lf 3514795) (lf 990895282181341206) (lf 3514795) (lf 3514795)))) (node (node (node (lf 1368199) (lf 3162439) (lf 990888685782564896) (lf 1368199)) (node (lf 8707709976289488486564) (lf 136350985551916) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 14027415751) (lf 8265060181606887161914) (lf 14027415751) (lf 14027415751)) (node (lf 7584194637) (lf 7969633027961332547596) (lf 7584194637) (lf 7584194637))) (node (node (lf 2214731789) (lf 3375481) (lf 8191147093527231856678) (lf 2214731789)) (node (lf 93091568025198314593337380) (lf 139652339056726) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 16443449541) (lf 1144050653250650212) (lf 16443449541) (lf 16443449541)) (node (lf 2056439) (lf 7674701295563557027852) (lf 2056439) (lf 2056439))) (node (node (lf 10404224881745549475850) (lf 16912449541) (lf 8191291218610912624696) (lf 10404224881745549475850)) (node (lf 33538661785629) (lf 8265123224305089069100) (lf 33538661785629) (lf 33538661785629)) (node (lf 12765696389844702937114) (lf 1022413882771505178) (lf 12765696389844702937114) (lf 12765696389844702937114)) (node (lf 2056379) (lf 999920073085534222) (lf 2056379) (lf 2056379))) (node (node (lf 8486285992611741450374) (lf 98959670804508) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 14430052551) (lf 9372062977818008420398) (lf 14430052551) (lf 14430052551)) (node (lf 827491) (lf 1022435874480783408) (lf 827491) (lf 827491)) (node (lf 3244303) (lf 127558114000918) (lf 3244303) (lf 3244303)))) (node (node (node (lf 1646761) (lf 3293521) (lf 1044938478380875808) (lf 1646761)) (node (lf 91277957943850287122169870) (lf 12080037940) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 999913480043151502) (lf 9150548943038434689100) (lf 999913480043151502) (lf 999913480043151502)) (node (lf 7584211047) (lf 6936669403027247153164) (lf 7584211047) (lf 7584211047))) (node (node (lf 7674638256168252850316) (lf 3408255) (lf 7674728331454972461094) (lf 7674638256168252850316)) (node (lf 34638441930775) (lf 16643981412) (lf 34638441930775) (lf 34638441930775)) (node (lf 52232641470535) (lf 846753704014479372) (lf 52232641470535) (lf 52232641470535)) (node (lf 8389566517) (lf 5903633721598635327502) (lf 8389566517) (lf 8389566517))) (node (node (lf 1279055281669775386) (lf 139646432886791) (lf 7969885255928744820796) (lf 1279055281669775386)) (node (lf 1135011022429913260) (lf 7527082325669036064814) (lf 1135011022429913260) (lf 1135011022429913260)) (node (lf 14832853197) (lf 1130494776672829472) (lf 14832853197) (lf 14832853197)) (node (lf 14093884496544902529118) (lf 7674566193072293806102) (lf 14093884496544902529118) (lf 14093884496544902529118))) (node (node (lf 12416524453) (lf 1008908577555300380) (lf 12416524453) (lf 12416524453)) (node (lf 14027399367) (lf 9371909858729212428340) (lf 14027399367) (lf 14027399367)) (node (lf 135805324288167) (lf 1022431477239513148) (lf 135805324288167) (lf 135805324288167)) (node (lf 3244321) (lf 7231916395095520575514) (lf 3244321) (lf 3244321)))) (node (node (node (lf 13624369291) (lf 3375457) (lf 1044949473497317408) (lf 13624369291)) (node (lf 8781505959233624260750) (lf 15033172022) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 15101206733) (lf 8855446079352376918102) (lf 15101206733) (lf 15101206733)) (node (lf 1657386792662171728) (lf 7231862344203410636812) (lf 1657386792662171728) (lf 1657386792662171728))) (node (node (lf 1482899) (lf 126452897726492) (lf 7231970450385677025328) (lf 1482899)) (node (lf 12416622761) (lf 8043564137036567134252) (lf 12416622761) (lf 12416622761)) (node (lf 8191327264458147414166) (lf 1022418280012775438) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 7986798647) (lf 990879888481452046) (lf 7986798647) (lf 7986798647))) (node (node (lf 3422871587) (lf 13690830876) (lf 990906279982137406) (lf 3422871587)) (node (lf 12819308705) (lf 9297996778346138517550) (lf 12819308705) (lf 12819308705)) (node (lf 17114603743) (lf 1022439171941974048) (lf 17114603743) (lf 17114603743)) (node (lf 2089201) (lf 6789194535126662774806) (lf 2089201) (lf 2089201))) (node (node (lf 12550774955) (lf 119853479051292) (lf 12550774955) (lf 12550774955)) (node (lf 13758980235) (lf 1135009369000722486) (lf 13758980235) (lf 13758980235)) (node (lf 1117020816129196200) (lf 124809335308356) (lf 1117020816129196200) (lf 1117020816129196200)) (node (lf 3211569) (lf 990896381961420826) (lf 3211569) (lf 3211569)))))) (node (node (node (node (node (lf 90119) (lf 3473717) (lf 990906277566218266) (lf 90119)) (node (lf 12550758563) (lf 1080987063388209180) (lf 12550758563) (lf 12550758563)) (node (lf 14698504331) (lf 1080976068271767606) (lf 14698504331) (lf 14698504331)) (node (lf 893003) (lf 124809335324742) (lf 893003) (lf 893003))) (node (node (lf 42334217805837) (lf 3375461) (lf 6789149506826970382372) (lf 42334217805837)) (node (lf 11215841098488869093392) (lf 16912449590) (lf 11215841098488869093392) (lf 11215841098488869093392)) (node (lf 16174948497) (lf 1144031961552814166) (lf 16174948497) (lf 16174948497)) (node (lf 16175194345) (lf 8191093036038052151308) (lf 16175194345) (lf 16175194345))) (node (node (lf 10256777027746147745798) (lf 11543830572) (lf 8191201142220318539824) (lf 10256777027746147745798)) (node (lf 1116994424494424216) (lf 7896017206044386557996) (lf 1116994424494424216) (lf 1116994424494424216)) (node (lf 1777753) (lf 1022435872199081998) (lf 1777753) (lf 1777753)) (node (lf 17114783975) (lf 7969741115451901263886) (lf 17114783975) (lf 17114783975))) (node (node (lf 12013854883) (lf 15435874332) (lf 1044953873557159998) (lf 12013854883)) (node (lf 12685090977) (lf 9371864819434403758126) (lf 12685090977) (lf 12685090977)) (node (lf 1144037465621479638) (lf 1022418281489170468) (lf 1144037465621479638) (lf 1144037465621479638)) (node (lf 2072801) (lf 990888685111476246) (lf 2072801) (lf 2072801)))) (node (node (node (lf 1597603) (lf 3195197) (lf 6936723457217891975200) (lf 1597603)) (node (lf 103915460059277) (lf 95669054717996) (lf 103915460059277) (lf 103915460059277)) (node (lf 121510062301325) (lf 1135030259721961526) (lf 121510062301325) (lf 121510062301325)) (node (lf 1958091) (lf 138003609256030) (lf 1958091) (lf 1958091))) (node (node (lf 9961448974183116652550) (lf 3408241) (lf 990896382632509476) (lf 9961448974183116652550)) (node (lf 3691421747) (lf 131955086458956) (lf 3691421747) (lf 3691421747)) (node (lf 14698602707) (lf 9372063002007264231514) (lf 14698602707) (lf 14698602707)) (node (lf 974947) (lf 7010591487311040937996) (lf 974947) (lf 974947))) (node (node (lf 10805780631) (lf 15033171975) (lf 7010609525898806263864) (lf 10805780631)) (node (lf 9224227824150620029082) (lf 8265060173910305767468) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 14564384921) (lf 1022424877619511318) (lf 14564384921) (lf 14564384921)) (node (lf 16712016089) (lf 8191201123528620867598) (lf 16712016089) (lf 16712016089))) (node (node (lf 98967590600869) (lf 1144008871808172060) (lf 127558114541656) (lf 98967590600869)) (node (lf 14161600707) (lf 9371954891426951331886) (lf 14161600707) (lf 14161600707)) (node (lf 15101321377) (lf 1022431475763118118) (lf 15101321377) (lf 15101321377)) (node (lf 3260681) (lf 990896381692985366) (lf 3260681) (lf 3260681)))) (node (node (node (lf 598041) (lf 3342667) (lf 7231952427191074488352) (lf 598041)) (node (lf 1433647) (lf 102266258800686) (lf 1433647) (lf 1433647)) (node (lf 16040845521) (lf 8265123232001670463546) (lf 16040845521) (lf 16040845521)) (node (lf 8389501005) (lf 6124994649384040972300) (lf 8389501005) (lf 8389501005))) (node (node (lf 5436219409) (lf 3187075) (lf 7969822193439333613606) (lf 5436219409)) (node (lf 103915996995749) (lf 136354072559706) (lf 103915996995749) (lf 103915996995749)) (node (lf 2007261) (lf 1022395190134030348) (lf 2007261) (lf 2007261)) (node (lf 2056403) (lf 1044942875085275148) (lf 2056403) (lf 2056403))) (node (node (lf 102264984453258) (lf 17046757502) (lf 999920075904106552) (lf 102264984453258)) (node (lf 11658900734476825231388) (lf 9298167914032467279916) (lf 11658900734476825231388) (lf 11658900734476825231388)) (node (lf 122610379350171) (lf 855768598240018458) (lf 122610379350171) (lf 122610379350171)) (node (lf 1711436586065690684) (lf 7010456384819777716246) (lf 1711436586065690684) (lf 1711436586065690684))) (node (node (lf 2751782949) (lf 98962757812252) (lf 2751782949) (lf 2751782949)) (node (lf 127008023044291) (lf 1144013269854765108) (lf 127008023044291) (lf 127008023044291)) (node (lf 64328208785445) (lf 1022421581366280248) (lf 64328208785445) (lf 64328208785445)) (node (lf 3227927) (lf 7969714100451206758426) (lf 3227927) (lf 3227927)))) (node (node (node (lf 1812062219) (lf 3227993) (lf 990896382364074016) (lf 1812062219)) (node (lf 131403519221903) (lf 123157382692916) (lf 131403519221903) (lf 131403519221903)) (node (lf 1712209) (lf 8855446073854818779212) (lf 1712209) (lf 1712209)) (node (lf 8523735087) (lf 6125039685380314759180) (lf 8523735087) (lf 8523735087))) (node (node (lf 1237139) (lf 229381) (lf 990910676418101286) (lf 1237139)) (node (lf 93696104730989123407855654) (lf 138553901154406) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 119311441748167) (lf 1022435872064864268) (lf 119311441748167) (lf 119311441748167)) (node (lf 16980549813) (lf 7305586271203111387150) (lf 16980549813) (lf 16980549813))) (node (node (lf 53328528777233) (lf 1117010364392734806) (lf 8191291220809935880252) (lf 53328528777233)) (node (lf 69823216672815) (lf 918829986595913774) (lf 69823216672815) (lf 69823216672815)) (node (lf 16980353229) (lf 1022420480244023328) (lf 16980353229) (lf 16980353229)) (node (lf 17114783983) (lf 6125057705276382412822) (lf 17114783983) (lf 17114783983))) (node (node (lf 8560118009301034123428) (lf 1008918473160097820) (lf 8560118009301034123428) (lf 8560118009301034123428)) (node (lf 14564335817) (lf 1008905279289163828) (lf 14564335817) (lf 14564335817)) (node (lf 8781695141208057757862) (lf 124809335242812) (lf 8781695141208057757862) (lf 8781695141208057757862)) (node (lf 3326245) (lf 7010591495007622332442) (lf 3326245) (lf 3326245))))) (node (node (node (node (lf 548875) (lf 3178809) (lf 999920073890840602) (lf 548875)) (node (lf 26941055131661) (lf 131948912345116) (lf 26941055131661) (lf 26941055131661)) (node (lf 44535388872717) (lf 1008923970718318646) (lf 44535388872717) (lf 44535388872717)) (node (lf 909355) (lf 1130522267685158992) (lf 909355) (lf 909355))) (node (node (lf 81000834017453136398098436) (lf 3506533) (lf 7969786163542802956324) (lf 81000834017453136398098436)) (node (lf 132503030849709) (lf 119859250413626) (lf 132503030849709) (lf 132503030849709)) (node (lf 132506252353737) (lf 9372026971011221946454) (lf 132506252353737) (lf 132506252353737)) (node (lf 16175177961) (lf 7969741114352389636108) (lf 16175177961) (lf 16175177961))) (node (node (lf 83573018345606) (lf 12080701492) (lf 1044939578966261808) (lf 83573018345606)) (node (lf 94905178124558541550665754) (lf 9150395803058917769260) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 66526426882121) (lf 127558583697422) (lf 66526426882121) (lf 66526426882121)) (node (lf 2039929) (lf 6936768483318561112078) (lf 2039929) (lf 2039929))) (node (node (lf 55528357404707) (lf 17046683676) (lf 1044949475913236548) (lf 55528357404707)) (node (lf 1548449) (lf 9150548926545760272430) (lf 1548449) (lf 1548449)) (node (lf 53332689952801) (lf 1022431475628900388) (lf 53332689952801) (lf 53332689952801)) (node (lf 1974497) (lf 7969822184643240591382) (lf 1974497) (lf 1974497)))) (node (node (node (lf 565253) (lf 3162431) (lf 1044926383752790048) (lf 565253)) (node (lf 103915728511117) (lf 112161729380396) (lf 103915728511117) (lf 103915728511117)) (node (lf 130306960629901) (lf 1135033558256894006) (lf 130306960629901) (lf 130306960629901)) (node (lf 2056395) (lf 5903597691702104670220) (lf 2056395) (lf 2056395))) (node (node (lf 11745222795) (lf 3539313) (lf 990899681167441956) (lf 11745222795)) (node (lf 12148170915) (lf 119861129461846) (lf 12148170915) (lf 12148170915)) (node (lf 14698569875) (lf 1144037459110953056) (lf 14698569875) (lf 14698569875)) (node (lf 811059) (lf 7010609501709550452748) (lf 811059) (lf 811059))) (node (node (lf 1777817) (lf 1106020) (lf 1044938479991488568) (lf 1777817)) (node (lf 1548349) (lf 8265105209906579554348) (lf 1548349) (lf 1548349)) (node (lf 136903762043033) (lf 124809334931478) (lf 136903762043033) (lf 136903762043033)) (node (lf 1024123) (lf 8191210130727875624974) (lf 1024123) (lf 1024123))) (node (node (lf 56628540203047) (lf 981880382318559260) (lf 56628540203047) (lf 56628540203047)) (node (lf 11953832472922519257092) (lf 1144009971320258606) (lf 11953832472922519257092) (lf 11953832472922519257092)) (node (lf 123709890896033) (lf 1022418282294476848) (lf 123709890896033) (lf 123709890896033)) (node (lf 3195149) (lf 7969930271034297679894) (lf 3195149) (lf 3195149)))) (node (node (node (lf 1384583) (lf 3457357) (lf 8191183119025716002848) (lf 1384583)) (node (lf 26941189316623) (lf 123156980039726) (lf 26941189316623) (lf 26941189316623)) (node (lf 13624729743) (lf 9298167921729048674362) (lf 13624729743) (lf 13624729743)) (node (lf 16175177933) (lf 7010438364923710062604) (lf 16175177933) (lf 16175177933))) (node (node (lf 14026940559) (lf 3416479) (lf 7674692302657953431590) (lf 14026940559)) (node (lf 12416622757) (lf 126458870415456) (lf 12416622757) (lf 12416622757)) (node (lf 52232775721043) (lf 1022407284762116108) (lf 52232775721043) (lf 52232775721043)) (node (lf 1728691) (lf 1044949472155140108) (lf 1728691) (lf 1728691))) (node (node (lf 981886983751221386) (lf 963865983540641799) (lf 7969849227131725791292) (lf 981886983751221386)) (node (lf 103916399665325) (lf 1144008871808630828) (lf 103916399665325) (lf 103916399665325)) (node (lf 122610245001371) (lf 1022435873004388378) (lf 122610245001371) (lf 122610245001371)) (node (lf 16980549821) (lf 6125039690877872898070) (lf 16980549821) (lf 16980549821))) (node (node (lf 3825541157) (lf 1135006070465789980) (lf 3825541157) (lf 3825541157)) (node (lf 4899528773) (lf 8264979113515059462196) (lf 4899528773) (lf 4899528773)) (node (lf 1892455) (lf 1022435875017654328) (lf 1892455) (lf 1892455)) (node (lf 3195163) (lf 6789149501329412243482) (lf 3195163) (lf 3195163)))) (node (node (node (lf 10403029131) (lf 3391835) (lf 7674728328156437577760) (lf 10403029131)) (node (lf 105015105872015) (lf 136351522422836) (lf 105015105872015) (lf 105015105872015)) (node (lf 62128917192777) (lf 1117004865827799116) (lf 62128917192777) (lf 62128917192777)) (node (lf 17114718439) (lf 7674566187574735667212) (lf 17114718439) (lf 17114718439))) (node (node (lf 10403111059) (lf 112155286536199) (lf 1044957170481479718) (lf 10403111059)) (node (lf 66524279136297) (lf 139654083887216) (lf 66524279136297) (lf 66524279136297)) (node (lf 135804250415303) (lf 127558583681036) (lf 135804250415303) (lf 135804250415303)) (node (lf 8121147495) (lf 990876589946519566) (lf 8121147495) (lf 8121147495))) (node (node (lf 10625756950164750401552) (lf 1144037459715145824) (lf 999920076172542012) (lf 10625756950164750401552)) (node (lf 17114325179) (lf 1144009971319881774) (lf 17114325179) (lf 17114325179)) (node (lf 69825498701915) (lf 1022425977802244128) (lf 69825498701915) (lf 69825498701915)) (node (lf 17114587327) (lf 7231871356900223533078) (lf 17114587327) (lf 17114587327))) (node (node (lf 3959791659) (lf 1117004865827602460) (lf 3959791659) (lf 3959791659)) (node (lf 5167996995) (lf 9371981916323250487348) (lf 5167996995) (lf 5167996995)) (node (lf 132506789404873) (lf 1022431477373730878) (lf 132506789404873) (lf 132506789404873)) (node (lf 3375405) (lf 7674692296060883664922) (lf 3375405) (lf 3375405))))) (node (node (node (node (lf 1138823) (lf 3309881) (lf 6493992592248802672672) (lf 1138823)) (node (lf 33538124849165) (lf 1117019159478976540) (lf 33538124849165) (lf 33538124849165)) (node (lf 121510062301387) (lf 1117010363385823286) (lf 121510062301387) (lf 121510062301387)) (node (lf 109412288176133264657432618) (lf 1130525566220091472) (lf 109412288176133264657432618) (lf 109412288176133264657432618))) (node (node (lf 112711552868493) (lf 3424615) (lf 6936804524210208047140) (lf 112711552868493)) (node (lf 11879686313) (lf 131953878499386) (lf 11879686313) (lf 11879686313)) (node (lf 6107619411) (lf 8855446081551400173658) (lf 6107619411) (lf 6107619411)) (node (lf 16175145169) (lf 6789194529629104635916) (lf 16175145169) (lf 16175145169))) (node (node (lf 1253401) (lf 12483354682) (lf 990906279042613296) (lf 1253401)) (node (lf 105016045559963) (lf 1008900880973873196) (lf 105016045559963) (lf 105016045559963)) (node (lf 12691792317210438467608) (lf 1022407285433204758) (lf 12691792317210438467608) (lf 12691792317210438467608)) (node (lf 13872496543863466033208) (lf 990888684574605326) (lf 13872496543863466033208) (lf 13872496543863466033208))) (node (node (lf 95119098552483) (lf 837764092583575580) (lf 990910678565584966) (lf 95119098552483)) (node (lf 1450145) (lf 981880382990008366) (lf 1450145) (lf 1450145)) (node (lf 1585320401457250336) (lf 127558583877668) (lf 1585320401457250336) (lf 1585320401457250336)) (node (lf 3260675) (lf 7305757412386998288406) (lf 3260675) (lf 3260675)))) (node (node (node (lf 581639) (lf 3195205) (lf 7305703374689027883040) (lf 581639)) (node (lf 130303739076749) (lf 11543543852) (lf 130303739076749) (lf 130303739076749)) (node (lf 8707854109071898132620) (lf 1144050653250650166) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 1941613) (lf 6936615359831718608908) (lf 1941613) (lf 1941613))) (node (node (lf 2214731791) (lf 3506547) (lf 6936768496512700645414) (lf 2214731791)) (node (lf 837768498751226002) (lf 131955757547606) (lf 837768498751226002) (lf 837768498751226002)) (node (lf 14832836805) (lf 9372081019704308629600) (lf 14832836805) (lf 14832836805)) (node (lf 2007267) (lf 990895281510252556) (lf 2007267) (lf 2007267))) (node (node (lf 32437539397651) (lf 16643981317) (lf 1044942878038065208) (lf 32437539397651)) (node (lf 33539064438813) (lf 9150548925446248644652) (lf 33539064438813) (lf 33539064438813)) (node (lf 50033349713947) (lf 1022405086678351898) (lf 50033349713947) (lf 50033349713947)) (node (lf 2072827) (lf 1044949472289357838) (lf 2072827) (lf 2072827))) (node (node (lf 127005338443943) (lf 1116988373152940060) (lf 127005338443943) (lf 127005338443943)) (node (lf 112163609419970) (lf 9298239972726016966702) (lf 112163609419970) (lf 112163609419970)) (node (lf 15101272225) (lf 1022424879364341808) (lf 15101272225) (lf 15101272225)) (node (lf 3326221) (lf 8191327228716233981974) (lf 3326221) (lf 3326221)))) (node (node (node (lf 1646737) (lf 3211601) (lf 7969840204539308245024) (lf 1646737)) (node (lf 91276186993368266130636814) (lf 136351119769646) (lf 91276186993368266130636814) (lf 91276186993368266130636814)) (node (lf 16040648847) (lf 9372062984415078187066) (lf 16040648847) (lf 16040648847)) (node (lf 15906480301) (lf 8191029985643268849676) (lf 15906480301) (lf 15906480301))) (node (node (lf 11879587985) (lf 3539325) (lf 7674701309857208188966) (lf 11879587985)) (node (lf 31339772796967) (lf 139653010145376) (lf 31339772796967) (lf 31339772796967)) (node (lf 65427317923927) (lf 1022418279878557708) (lf 65427317923927) (lf 65427317923927)) (node (lf 8121131109) (lf 127558113918988) (lf 8121131109) (lf 8121131109))) (node (node (lf 33537051025421) (lf 1144009971924451374) (lf 7674728343549600366652) (lf 33537051025421)) (node (lf 16980091061) (lf 9372080991117006307372) (lf 16980091061) (lf 16980091061)) (node (lf 9224371956382669815962) (lf 127558583795738) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 9335178535360133824700) (lf 7010483406417541988374) (lf 9335178535360133824700) (lf 9335178535360133824700))) (node (node (lf 12416524455) (lf 123151745204252) (lf 12416524455) (lf 12416524455)) (node (lf 5973286981) (lf 8043744285419708792884) (lf 5973286981) (lf 5973286981)) (node (lf 108203214782563297027211302) (lf 1022421581634715708) (lf 108203214782563297027211302) (lf 108203214782563297027211302)) (node (lf 3522845) (lf 990883187821690906) (lf 3522845) (lf 3522845)))) (node (node (node (lf 11476787339) (lf 3539291) (lf 990900780410650656) (lf 11476787339)) (node (lf 8781442908838841073806) (lf 13690830902) (lf 8781442908838841073806) (lf 8781442908838841073806)) (node (lf 12396716473473078722576) (lf 9372026965513663807564) (lf 12396716473473078722576) (lf 12396716473473078722576)) (node (lf 17114718383) (lf 6789140486433576091660) (lf 17114718383) (lf 17114718383))) (node (node (lf 14161240211) (lf 123151744991239) (lf 990893084902883376) (lf 14161240211)) (node (lf 11511025036863824265240) (lf 783720896786710572) (lf 11511025036863824265240) (lf 11511025036863824265240)) (node (lf 122609976533143) (lf 1022408384407977998) (lf 122609976533143) (lf 122609976533143)) (node (lf 8523800663) (lf 6936696425724523053070) (lf 8523800663) (lf 8523800663))) (node (node (lf 1335331) (lf 12080021532) (lf 8191246185913173721150) (lf 1335331)) (node (lf 12819341473) (lf 8264979110216524578862) (lf 12819341473) (lf 12819341473)) (node (lf 1576329145255452758) (lf 1130522264463933472) (lf 1576329145255452758) (lf 1576329145255452758)) (node (lf 2089213) (lf 990883187553255446) (lf 2089213) (lf 2089213))) (node (node (lf 3959775243) (lf 117654455762972) (lf 3959775243) (lf 3959775243)) (node (lf 1679563) (lf 981886979388424246) (lf 1679563) (lf 1679563)) (node (lf 1117024664621465800) (lf 1022425980218163268) (lf 1117024664621465800) (lf 1117024664621465800)) (node (lf 3522861) (lf 1044938477978222618) (lf 3522861) (lf 3522861))))) (node (node (node (node (lf 1335435) (lf 3473723) (lf 990882088712699936) (lf 1335435)) (node (lf 97318390292645) (lf 1144046255204073500) (lf 97318390292645) (lf 97318390292645)) (node (lf 121510062301381) (lf 119853479051318) (lf 121510062301381) (lf 121510062301381)) (node (lf 1941707) (lf 1022439175700070488) (lf 1941707) (lf 1941707))) (node (node (lf 112161729912970) (lf 3391851) (lf 7674692301558441803812) (lf 112161729912970)) (node (lf 16174686377) (lf 117661435084876) (lf 16174686377) (lf 16174686377)) (node (lf 1761491) (lf 9150621008329054142554) (lf 1761491) (lf 1761491)) (node (lf 8892402629997261095088) (lf 7969786150348663422988) (lf 8892402629997261095088) (lf 8892402629997261095088))) (node (node (lf 3825475609) (lf 14362001415) (lf 8191327243009885143088) (lf 3825475609)) (node (lf 105015911276715) (lf 9150422824656682041388) (lf 105015911276715) (lf 105015911276715)) (node (lf 12691900407449987383320) (lf 1022418280549646358) (lf 12691900407449987383320) (lf 12691900407449987383320)) (node (lf 136905775456441) (lf 7969822180245194080270) (lf 136905775456441) (lf 136905775456441))) (node (node (lf 810742502202319010) (lf 1035922479140667420) (lf 999920077514719312) (lf 810742502202319010)) (node (lf 5570601027) (lf 9371927869829187059758) (lf 5570601027) (lf 5570601027)) (node (lf 123710025212065) (lf 1022421580158320678) (lf 123710025212065) (lf 123710025212065)) (node (lf 3383707) (lf 8191201127926667378710) (lf 3383707) (lf 3383707)))) (node (node (node (lf 1630343) (lf 3211591) (lf 8191147090228696973344) (lf 1630343)) (node (lf 8707655931444491223180) (lf 138550008840236) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 14966989003) (lf 8855355991966666555450) (lf 14966989003) (lf 14966989003)) (node (lf 7584194605) (lf 8190993956846249820172) (lf 7584194605) (lf 7584194605))) (node (node (lf 3288473613) (lf 3408249) (lf 1044931881713664038) (lf 3288473613)) (node (lf 11363716799950966136882) (lf 123159932829786) (lf 11363716799950966136882) (lf 11363716799950966136882)) (node (lf 1777861) (lf 9298240003512342544486) (lf 1777861) (lf 1777861)) (node (lf 2023651) (lf 7969849200743446724620) (lf 2023651) (lf 2023651))) (node (node (lf 10404368996933625331722) (lf 16912449543) (lf 1044949475107930168) (lf 10404368996933625331722)) (node (lf 68723570810925) (lf 9298140892434703007788) (lf 68723570810925) (lf 68723570810925)) (node (lf 12765696388194831515674) (lf 1130500273828397082) (lf 12765696388194831515674) (lf 12765696388194831515674)) (node (lf 2072701) (lf 127558113935374) (lf 2072701) (lf 2072701))) (node (node (lf 1035920284480454790) (lf 837768490630152220) (lf 1035920284480454790) (lf 1035920284480454790)) (node (lf 15503794375) (lf 9372080992216517935150) (lf 15503794375) (lf 15503794375)) (node (lf 843875) (lf 124809335144496) (lf 843875) (lf 843875)) (node (lf 3260687) (lf 1044957169407737878) (lf 3260687) (lf 3260687)))) (node (node (node (lf 900812294652559494) (lf 3162451) (lf 7231979448788838760480) (lf 900812294652559494)) (node (lf 91277957943850287122137102) (lf 102266661453876) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (node (lf 1071971074081079438) (lf 8265123241897275113548) (lf 1071971074081079438) (lf 1071971074081079438)) (node (lf 8523751535) (lf 7674539165976971395084) (lf 8523751535) (lf 8523751535))) (node (node (lf 1204243) (lf 3441023) (lf 7969930279830390702118) (lf 1204243)) (node (lf 31339772698647) (lf 16912449636) (lf 31339772698647) (lf 31339772698647)) (node (lf 52232641470487) (lf 1130506869958737932) (lf 52232641470487) (lf 52232641470487)) (node (lf 7852564533) (lf 6051207674188580175886) (lf 7852564533) (lf 7852564533))) (node (node (lf 10478020867438799962124) (lf 139647037456438) (lf 990900782289698876) (lf 10478020867438799962124)) (node (lf 1564735) (lf 7896017207143898185774) (lf 1564735) (lf 1564735)) (node (lf 16980353243) (lf 1022413883174158368) (lf 16980353243) (lf 16980353243)) (node (lf 14093884496544902529086) (lf 7969714098252183502870) (lf 14093884496544902529086) (lf 14093884496544902529086))) (node (node (lf 15637749925) (lf 1080966172666970140) (lf 15637749925) (lf 15637749925)) (node (lf 14564270279) (lf 8265123228703135580212) (lf 14564270279) (lf 14564270279)) (node (lf 128108608413863) (lf 1130517868296405052) (lf 128108608413863) (lf 128108608413863)) (node (lf 3277089) (lf 7674638252865355120666) (lf 3277089) (lf 3277089)))) (node (node (node (lf 7453250302387237781643) (lf 3408225) (lf 990910676015448096) (lf 7453250302387237781643)) (node (lf 1450033) (lf 819254) (lf 1450033) (lf 1450033)) (node (lf 16174948557) (lf 9298167937122211463254) (lf 16174948557) (lf 16174948557)) (node (lf 1657386792662171696) (lf 7305649320498383061004) (lf 1657386792662171696) (lf 1657386792662171696))) (node (node (lf 1482905) (lf 136348502523932) (lf 7305757426680649449520) (lf 1482905)) (node (lf 12416622745) (lf 783720899873718316) (lf 12416622745) (lf 12416622745)) (node (lf 9076798002144061571222) (lf 1130507969604599822) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 7986667575) (lf 1044923084009897998) (lf 7986667575) (lf 7986667575))) (node (node (lf 11208532131) (lf 14362001436) (lf 8191291221909447508030) (lf 11208532131)) (node (lf 1564857) (lf 9371783754641110941742) (lf 1564857) (lf 1564857)) (node (lf 14967070935) (lf 1130525562998865952) (lf 14967070935) (lf 14967070935)) (node (lf 2089185) (lf 6936768487716607623190) (lf 2089185) (lf 2089185))) (node (node (lf 11611234443) (lf 1080983764853276700) (lf 11611234443) (lf 11611234443)) (node (lf 1663171) (lf 1144016568389681206) (lf 1663171) (lf 1663171)) (node (lf 9150666052579047833768) (lf 1022439174357893188) (lf 9150666052579047833768) (lf 9150666052579047833768)) (node (lf 3244337) (lf 8191210137324945391642) (lf 3244337) (lf 3244337)))))))
set_option maxRecDepth 524288 in
private def p40005 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x202e461880aa61b1b7c45ac8c3116a1aca433c8bb10cd4c2e3ec87b9918e1ee2984c8bb0fb94c1e1b08c3890af215c982c8c90f5d4c0e16f923aa6030d8c5b6c36516d94bfe06c805ea5fb1f8c3d152fb8a3e1e9e02487a710d14bd697a87a4a5f30f6409085910a3e11e497bc86725eb22ec42c47e591761f920a6c0cf00bd052e0a6801d02954bce150829f00bd4bc614792ef8cda09e2976c1cd03294bae39d867508021dc43608550a5d307fc0fd8028a5cf0e9c1d184caa5cb0ad4159927aa4d31cd41b18882913b07bc0fa819490c7230c43145f9894217e230bc6170cfa49a444e43058e6a04ec18252e3906a208a970c28d04e94b7e1468278913322b444c52558c2e495440f52518e6a0d8c92848d98792178a3afc8d910321cc43af86ab06194b768f688caa5b7125c2b68538a5b349c431a52d78dea198c3ae52d58c561b2c2aa52d3880218d2939c74124e54b4635d82b309964b3e1d98028a59b19e431a52cb88fe117a964c3f708614b1e1f2805ea58b0fec250855d0aa946c639e91af065646c415982b525011f3646387cca5871f7c960c7a7009146be39e8633040e08248d752bf8fba204e45d8812902f21ec40b52ad8a424ab295ec5df0bf91e7e3cf87eea577197c43652b990de1d7295bc65f0eb922864508616a56b194493ec4012529494e3368274919b1cf436782b3056a49f42ab479b8f362332437c73311b223743cf879b119621bc92986070e8d499639983f10c8e4992959c73d04060db419452b1840618d2957c73d04060dcc33b87710d860cb2436c7330e8221b493952ad893e13fa922c73d04060dcc33b83250d861dc2436c86d0eba1e7c3509244a557236c43652738e6614f429d860d24e5479639e8145080e479495447638e621d8a954c73d0412051419552a780ae016c0ba51db8e7a476a952c66b2445220e37c87608e831cbc46c88dd0f3e1e6c465886f0e811e763ce88828e8314f429d86070d461d02951c0ef02294a8632f86f90eb94a7e3ac8790a53b055c76152898c924a243ae529b8946129401452998e7a0dbc3b845038146118227ec5030d8213f294bc6670e621be41b3875ea52b19ac31a529388060ffc01452918e621d0492c928f8e621bd4331875e8baf16fc2eb528d8b8219c41e4870b0bd54a2e1fb9266a51349643a352878b8217140de52858f3e227430b48758f3a21d2941c8cf10dd4a06203927ca4ff01f40a1927d880a00a293dc3fd07f200a28f3d1e710dd49e60128148a4ef0d4c32a823ca4eb225c46f52738d521d72938c5c30b8a00a2427c8ad109d49be33f926d919a233c453526ba36a2292934c8db1149499e32b9222a4cb23743cd886f11b21e7c46587410d4614e2931c65f24c31cc43af525f830e070a92ec20304f1496e051845ea4b3490446c48979186225a12cc1eb0502096292bc6290c4a0d341925255915a2282929c7330a721a8c3a2525185560c32927c1f305560c52926c129021d492e31d92498e5e1d023aec7310eb9491e233867ca48b232c3a0524390da490646d88ca8ff322b43fc523f837619cc0df523d807a06ec33991faa4770be402488150f4f228c3d3523983a605fc0d15237845e026291ac8c90fb548ce05e8168a46303b407586d0a45f0ab4192522d8cda028404c864f00e6081431a522b8d861b3c27d44e589ca13ac3685041a08207448285229825a017a905c5df07c2482a83cc17f034141d619c91c4a0df488c31a873b02a141b683683d1079e41ba836d07507aa41b2839d079079e41ca913c185041548961ed83dd0861488e39e81fd0c69488633883f70c6940560e481cd2029482e01e920aa43f03a4080521d83a20bda90dc14702920c8c90cc54f0c69485e0749215825a0402909c73b0132026c908c1f90cae483e1fd8634a3fb47f4143520d80ae0154025920b837e009c1e544f389ea13cc36852098d2e124a903c03f07c2017a902c4a10291480e2e087390e0e1b42900c0e9059e04028ffc0990136195c11e51fd8ffa1f8e46487e2a3f7074c01e817f037d47e601e81d5038147de0078007000201241dd87a1107b231c41e47498f3e232c3a451f58e5e2064410879f0f3a232c43a853b0a7a1a8c3038748860b0c4c358853e86070c0c182805ea3e70fa402f51f1894215648e7c73b0af2473a8f7c67908c947b646d8818a3d71cc415586f9062a47243af51e9a3aa164a8f3c79b11b947963678556a35b46b42ab51e3878600a28f0c73d03fa0d2c194481b8e62206c410879b0f3a237443a875d0c1a14f28e1c64b2385477e32a83590481477639883650cce07cc3b191c9062146fe2de86df0c8a46fa8edc32706521aec3108756a3b31f1c45d87bca3af1cec1fd8554a3ab46d443e51d3833a017a8e8c73b094e15fc8e7c4010aa1473639d84a70afe10042ab51cb8dba192419f8742a38b1cc48e2879f11961d1435086a50ec20c3c8e4c8dd238f233c40d51c58e62206446c830f0d561d828e1c08704394706154830ca37f064c2e651bd8e6221b4437879f0f36232c46e87410c061d7242ac7b9118e21528ddc7310ec223743cd886f07e2192c8dc86ad0a7146e6398866703d61d7c44fc61711ba233c44f51b785560c4a8dac8db11b146ce3728756a3631554367832aa35f15548d6c4ad095e00a22fcc55f0aa117de2fb805d0bf1) (ReplayFast.packedGroup 6 0x4e2a9e0d1bd0a72181c30693c0a79749643ae4835906a21629e4d249278f180c3ae53c5a36a14e4306875ca78721d429d53c18eba4efe46e879b24914ef62838712a777128426553b9a4b21d0a994d32911a94ede3a192dd061d4ed6337870707be0fac2f153b38cde1c1c2f585e303b218029d8c49f099502ae10280ab04f14ebe1db84caa75b07640dd53aba50614e29d4c3b908b54e9e1a08742a74b0ebc41d8048a7471b5c2e453a1918e117a9cfc713273b216c45e539b89420ed42ae84caa7330bac16a484790ea211a9cbc07501614e563cd88bea7271b5c38a539183ca17fa9c7c27904f608040df538d90061e8a9c5c20306494e069c0853ca7130aa41875387856e007c0a35385a46204029c1c7a310060a229c0d2430e854dfe3248742a6fb072c45b537b82124de63e18798a6ef03bc0a3537588fa0fdc22d537385260a4402f537187e222829b7c55d26db12842a8536b8c8e49229b1c1f326c54da6323932326cf490c924536386761d0c9b0d2dd06214d4606c8174a68313a429853298f3a164a991c497261f0fc429c455b8ab6154297cc1e30bf54bb614d829700bd4b6e077810ea5a30fc429e52898f46200c145524f89fa13ec255810ea483142c38951eb83e60c528e0c1e30bfd1176313845ca36f0e8c1e551ad856a4b4246dc03726c5233e015932891931cbc94448c780724d82461c017261d0c161f8830491831cec8d648bb818a4be245cc36323d522de2df935091631cec9a048ad8e6a4702455c5bf26452066328881891471cc4920489d805a2272450c73325b5224e01692ec84b3198412c488b86c2493a441c731110517562df85d486231cd418845c98b7a17222e8c5bf0ba106560168194875f00bc1d743b1805e0ec2046c02b011902260158088811700ac045408f8056023a084c0330211041e0198106821700cc085410580660412053c031014d02a601880a8836700d40d941b1806a06c20dac0350369222639a91b6877700dc1dd47618e621d823f8c8cf0fe11f4e46787d29097233c4254885919e22223d5c8db0f55216e46d88928f2f228c3cb47b391461eca400c8a310011efe45187be9087228c42d48419146210a41cc8bb10711fae45d87ea8f8f22ec3e3483591762102406c8351019202641a88088fef20d43fb47d7906a1f5a428c88510a11f5644287d490f722b4450486b915a22aa430c8c31181201646188049067230c44543f590660fd241dc8331075217e419886a908b20cc422483190f620c2416c87b1059200e43d88028fdb21ec3f647a991921ea23cac8c90f2920de4648836904f232441347cf91921f3a24ec8c709391e4e4638792905f231c41747e9918e1fa2359c8b90d65211e45b86b28f5722c4359449d90be12723d4c86109390fd642383f480931eac02447a38f5201223d0c7a300911e663d08048802b1e6400a47978f2e00523cac7950029208e411883511ca1d929b2c65d0ba716fc2e9430d8e6a0c3218ac73506290c3e39a830e86271cd418947478e5e1d1a3b2c7310ec914f6399853c8a831ccc2a045398e6614e229dc7330a7514fe399853e8b9716f42e545cd8b7a1732926c03b24994d1623f9344a5e307e497852eb8b064baa92fc03d24bd48f60e9923ca47f00f491f523781a648da8d9c737236549de0fe9276a54700ec951522f8e7a48ba83cc1d320f1482e0ec920aa40304b490041bb807a06ea0dec03d037906fe01e81be838700f40e143cb807e0f2a3b8c7390ee1070601e81c08aa71cec2a9432d8e7a0cb22abc73b0aad154639d85508aab1cec2aa45f98e7617e20c5c5c503150ea62e183a88bd717042f541118076044208ac03b0229044e01d8112816300e4058410f8076043a2f4c5c10bd1179e2e085e68bcb17042f245e38b82178a192c73d06490c9e39e832686531cf4194432b8e7a0caa8e5c72f23951d5e39b875699531cbc65452c58e764b1296ac73b25a94a1e01e92868f271e4c00a536387a24c829b0c0b100ee4d7e03c8634a6bb151c0a5535b8796170c1d386d0a6b318b410482070da24d5e25484ab00514d56316862b00fe49c29a9d0b721e20b7c7bf53518cc6174a9a7c039007a09da9a6c645032608629a5cad50ade2b22654c7330e6232a246cc7050cd617042f688d8a69300fc27e53478b8a18b40d1823e9767199c3318bb2a61f0084201930ea68b19ac9a1c3f708c14d06370933f89421b4299ec01700320522446c823106a22323a4c72f0e914cee96b9339a36a221a99bc5bf0cca1bf40d785d290330a74122475f8e5e1d7a3cfc79f10314cd636d86410e871cbc3a147f5915a1fd23a2c72f0e8947060f991c0a483125c2b9853a8ebf1d0c920875ea66715cc3ae47498e922062273c4e70da14cc639a81f306c20c32446c8e5251d201e15e888d115a201a997c88b11861fca996c1931b114cae0e38daca62b4c54024532980924c5404753278a4a13ea992c8ad1119029601880a4a647198c2e8447788ee05b442d88a30fbd1e9645d87a500914c8623b92f5a5ea012297ec04925fa065298fc88b1186234298ec8650f87231c3e148b3919e22cc359531b82d64c2698487c6a6330cd458e531796260cd45915315a60a1e8a989c7dd02dd4c46401887b0f8148d640987fe8f5f48d43d7530f87961192248c49100bd2db65fe8b6d1871)) (q (ReplayFast.packedGroup 6 0x172c38a89a9910a22fa476d32528b522be8da92608e831d049b586db14a11d0631d8741065e1d1a436c7f7115d1d063a08af90c7621b457f88ed15fa492436d8b7891db1b8447689ab135e26cc9cd855d09424b1499a84cb2a3e0cd41d980e90cae26a418080ff25da548404b809500be00a40cb82af05a954861228241033607fc0144aff96e226b457ec33b0e8d21b63a0863b0cbe15bc43692490db62de409d89b28e8318ec3a092490db61b745b0495190d619fa3a0c63b0e8e2be431d832f12ea0d0c92486a10db60ab4370830105aa03fca90835f12a215bc3a0495197060ab457e832315fe195c0ce8951172e4e6c02f92ed012e090257ec32b03fa2bf23a0c741026a0cac0fe8a26aa43514c57f51d589962e26360872c95f318ec57c924b2a421d1a5afd1b50eb92d7636e83350e852be6a93835f0a4a141c31d952917122d7457c936b0e8e1b6c1978975245e0d0c0fe8afe95f31d1c1af832f12ea48bc1a181fd15f12d7632f8b5f16ba1bdc2b8952323aa1d725c4c5250a0e18ec32f874724921a8436d84bb17121d74471879d0b26119ca92552ba4d61d72a94c63b0dba4922a93c5070a4a12ec5c4865f0ec6238c3ce95230c761d1c92485930db6119c5c19525897e0fdc4d984310686195c57f552388d6164aa90c6db13660cec5bc4b898ad615c42b793fb1711547e4d5833913212bf657c92c515f9226e935867c901b226c40682e8aa3b124ca4ec0cf08c90436011801d021a5272a8dc0b702d1546691083ca81e703cc07886d0aa2f01b40648099013602c4a8ac3f70cf253baa89c2012a2306e43398274a7df008c9f75431828e507c058443b8bf650c430044338876187c219550f885e107431a550d8566081c195550b818a542642c8472aa0f1fa40d882470161541601580c10f31540e21083b6aa03176c27783ca8d230fa424986898d221a2431a446380a6026a22ec45d08c553fe33787708f6f0ebc41d87b6a9fb016429854fb81b6124aa7cc0530a6153de2138492a9eb106424954f3820a00440d8536f87f64dba9a1c675268553c630c8627086d53be32b944aa9db03bc926526f8c7649baa75c61f0c6608f2a74c2fd0731539e32a84298dce1d5a20cc419085218d2a72c1cf005a00cc08d92c0a9c716cc24954e18b6614c2a6fc3a3076d537607a86d0a9b71b44a6cc1830345535e165810085a7077c011923105a6068aa6ac1d30375532e0ef8600a0bf417ca659064a9a71ec404654d180aa121c2fd54cb8976419a830c7bf10f1417e1eb905f07b2418c1e683d320c20e8ca6583b6a99f01bc04d54cd80f60522a65c41f20cd1f4603180a6827f038409f81070f8e1f42353c6a70d5e532693094c7a3920c32a62c07101aa026aa61c1db034549be9379248a8ff4a4ca3f54c18ade1d02a5fc119295603843de88458f8e041a009d2c100921f24422810900260eeaa5ec3d90b22031499054bb894e13faa5cc8610e2952de2b993e0a2c745b48b1858f20ad52d63019260a9671eac45e54b1a63e1722a57c0e1020952b605c80b7207152ae03380a4a953031405d8ef2a94f1f1c08241b5839206d2a52cd2b09b23852a51c6ef0daa1c5446288bf11321e6c2e886030e85528681e949fa23a164488b549da6ae13faa4dc6f5251e49d445551b787b646daa4cc1fb0c69525e43088dea92b05e40ca549384560682a48c13b26c5523e36d9290a91b0d0ca45c6490e8d1b8e39e82ad0dc60cac31686d0a91307f419454878d760caaa42d2590e8d520e0df8276a9030344050547f8ce218d2a3ec06f029151ee03a8148a8f3032405054778cce1d92a3ac805057d51ce36a8744a8e3080c196546f87e2105228dd2c10a3551b65f48cad03262d12a35c6ed0ec1146e434851a90af215c04654698c8e1d1aa33c0ef02215196354860d0a71518e3b187610c061a8492454618dda50f2a2fc6e90da1517637c8a82a8b706342e554598ce21c2c1e485e2a8af0fac300545583261b7c2e5545386964f9aa28c6ef11695096a128312a89f07e4120544d83f209e2a25c1f90c6951260c982bc969719043248b4aa88f19dc1b98770a88b13cc22f544386361b42a20d2930c6950fe3ff881305f550f692492590ec150ee1fb93d18ce24f42a1cc6110a7150de33a8770a86b01b401453ed8cee4fb2a19c649249150c638185ea9763199c5d8541f86da507a9d3c6dd274d50be15386dd285146f68de9272a85b0494087542ba4ea4cdaa14c5bf0dfa22d2a13c2ad064d1d063a08760a84b185429e542384120ca2a10c49d0f31507e10193cea83b0d04a0dc6dd0e8950660fc828d0481505e08a92a301e20c9aa0ac7ab1195504e16c8716a5874b0c0b454118f4a1ef2a07c6d526d550363198240a8170aac187540981a210d2a03c1d70381501602a805902e94b660a2814306464b62a01c60b0eb9500626d9198a7ff0e0c19253fd8766132a9fdc4a127e94fe60298492a7ef0e3413a53f5880215429f9c3830ee14fc611a8634a7df049c08753ed86e21dc29f5c36f27b54fa61a188c8a35b1284962855d028a46b29f3c1fd06494f9615686d0a5eb4bd423a53e390ea238c3b053e18dda1b549e053df8c824f7636d9248a7b707f49e753d9840e4f5e104929aa7ab01c404c53d3833608f22adc3fb0ab54f461e4845aa79f0d2491753cd86da) (q (ReplayFast.packedGroup 6 0x59be22e83f708b653c4b28c6792ca159b62c29446a9cf0d6ca73426184c2099c31a566b89b6041ab34c2130119599e2cf8174accb1e8cb31c81705ed59860e782dd05ed597e00f80b0800b21049608005077547ce06d91f2acbb00bc1eb92c0acb7019c0535659931e25ec1b289748f671e0c3d9563dac7a05640aa8ccaacaf18b42e2932b0136015406981a30479595626d8d34910b172c4428894ac9b33942c88ce69be337c42c88deeac83388c2c68e2aac5b01d493854bf816e52fab0dcd4f0b223532995c62d2655542605b8d04a657090cb1c8240937f103c060808e905738041ea8e18832b4cac6cb401180220652413c6990bed1ece32a83590c5a083439f961b2c5a588c3d99509137e08f4b208dd5023e37ac6e18d5703a2030cb268d352c9e0d1c415882710021f6c143951b048e343cb29c0c92ca301b4058564f8572569ab26c11f0b8203840b487d90f86041416f91fb1b5959061ac9642937f0d643d996232c5a590cb0d87b32c46375414b89beaa131eccb11962d06b25424b20963d9a86054c66d55098caa0d6431682430482076c3d996232c3658f23d9c3590c5a19543d995090486076c12055098caa0d643d980550d6e1d5c2b394cea7ff1e94a8447b38caa1adc1ac87570f66012c9ff94cf0ac24cf29ffc019002e195435b83590eae18b436682410abe4ffc0a747b3ab7219541ac96232c5a18b42e2820d0486068c15c80e924e201843d9964b9bd659260ac8ceeac8f37140ac8cd68f6737ac39f834710561ecc67780bd0111591631695b90481590e6f5964182aa355ab1fcdc502aa3502b1ecdd5137f0d64b11962d2c36083439f86cd0c5a0cac2e28deb1aae58f40d18d97057626fc1c1830b1be958f66f586cd0b8a1adc15c82d5068e524c4158cef0f6658ee05e8ddb80ca02226a5cddb02aa352ab1cc5c5298558de1cb8d80ac6b031c05c8d04ac5b1e1cb1683972c6958be366862d064a37ac6e18df51b5a355c12682db2c5d58d632a862d06b20904b19c0d12c6304ac0ba562f86162d92b16c5c10f0a17dc6c0562b85be349ab14d289006e35bab13c5ad29ed58966ee85911bc1588e2e087850bed5886213809aac3f00bc0168d8aa5fb05e497e561d817a0314672561b8caa0d6431695f5072608f2b0cc0b70f4a585e3de80a4ac2b005c025809aabeb0b3cafa4cf7806a00c467b5543aa8619fab09cd812c2338642c88e22ac1f38641ec8e22ac1b370c0e48dacabaf00d46d64e1f87be575a70ace151aea35f42c58d709c2b387c706858d1c29387e2c8858f1c3d582e3e48106ac13093c68755318c7254c2b03c1192b4e34b2b02c11d09b2580e0839601a63a145aaffd21f009a56e2ad3c1252b4d57f63dc80a6abf71ebc0b555f98fb257de3e18104abeb1714ade55f39b9a372c2078cd6abe3007404d55ef8232041aaf6c037006634a2af5c0c3251157a604d95e7803a0402af2c6bf0d96140422184feabc717042e281beabc338442c88e1aabbf1714aeec1df0345118e0378462abb704ecaecc56d092e14eaaebc5c10b8613a41e555d5a60a0222ae9c41f2ba30f8c1db55cf85be344aae6c3e301aa108c24955cb91ba471c18748ad8b82014402785fa911b0d9444688acab9335e467481532b1a3542a7bc0d529ed571e9c68286ab8b06bc4eb55c3a47209d2ae0c3dd08c956fe01f8464ab7b07740d14d339c12387c26d8d32ab77190c1d683ef082956e607495b780de49c2adac5c12b67016c02c85faab6321dc971830eab5f197c3769260988b15cc2b78c449887310c2b88c46a57b0f8495e47a78f4e145a41ac83508e556b63d18817243956ae30c862104f156a60c382b6ab4f039c08052bd83b24af2ad2c40108c1568e0eb81beab43039c08a559f82fe067aacec0d30131566e12a90b6ab330acc1038324ab2f04ac08055958bd64eb42f1558fab1e4b12ac9c657048556460a29422ab1f0ab48d6958d825e487a851ceb92146084c883558b8e3a1c94368540981b25022ac4c69d0731561e0659396919b1b3c46655858c66081c10488c0ab071be49304b5f96be22f2ac0c1dd034d55fe01181a2aafb1704385945f893e517aabdc6f7092e4f0241dd3b90eb9005641d8014aaf31b3c2a1854d235e0cb2abbd2430a7d55d6378850b2ae74924ab8d3950e2555be2e887130772141c27d556d87925164aad85050bd649340ec956b804606eaab4c3b908ce116aab3c85b1195559619583790659558e469886b0cf95586029810eaabf1c242c092998cea4a62466c557080e2332aaec4a709f5556e1e4870b09f54cce37b9332aab315348d853138f4a4c4aaabc567236555560378328aaa7157c8d952218b824882aa8c8610e25553e97188e524c1553605f82870112552e98287fcaa9326a43895547a4c2183c18655458e2a550e43088a8aa834a143f7553f90a2223aa9ec2a70f5554ee1f283b6aa73197ca9bc63d08d619f2a9ac1ef061954ce13f867eaa63197c376889b24c154be11e82430536026a9ebc6cf2a1a4f5c19553dd88fa4b223a0c63b27ba1d02a96c1df0bf54e6647088df264a21842e58715031a4e62a93c6c305a9549631d8746aa47254447054b981aa02623a0c7410c76492436a94b8aa3f1b0c19554b997561e345d047418c761d0492486d50db62eaa57fc885114d2be6a5c88de9357) (ReplayFast.packedGroup 6 0x4b8c46b8744ae0304ec29e56ff8a7a479c3b2566b8c061824a64451987d21a6c28ac1e30c01011e28a80470a3159761ec80c70f3117a606a80a089930f942fe44b5896a1324368410989b60384084400b805e00dc08e96fd2cba1ef43e480a7001659aa009c70b0bd1001601b84db0026001400187c902115bf6019811d0f495bee0ec85dd0e3217f2b7cc66b0d3e5bde30f8460adeb19e422f483982461e921d7c6510d3d002601788390f4a00241d756f381a643fab78c0cd272d5bbe314863308c95bb606a8427299d200630c862904791f7e40087dea3e7078c8f956eb80fa01ec31a56e981b6078c34d82a2adcf036424956c181aa5b02b72c09300515b8e1578028a9ab05fca6a56e18cd60fdc3278634adbf2304b6ec1430051104632383f108214bfe09392fea7cb1cf49f256db855e0ac494956d984c25b5e06688c6adab49b434056d3a74e0a9ca0a56d189961ba490f51d9a95603848ec54f98f721f0c052800b020909ee02b94f884e709ec314827284bb198412e52858b7e197494246e7a45e1b9cb67c6210ead5b360fc828d2b560902b65c8dd238e502ab64c4af0aa15b163878790ad7f0ce44ee56b9a4e21b841d186d12d370acc014569991a64c942e656958c721722afbc29525dd53760108025095a051c2aa541186660c3a883c0d121ff01bc04c50fd8c762d726d9c6d51075210604a81ff00fd1efe0f988b8897b55f40804457a58221a428e40ed81da039c7bf40ed81da0474b4c444fabee203a076c0ed2d310eeeb3d83ca85a703dca6e40ed81da2102122c063089d03b607684d9220e136c87f83bb088644041ec84551e1e5afc019810305a6037ca5587bd0f8e1e94082802d211607740e9935281db03b412290330b7250141dd444f816a022a076d10101da046c87883bb03ca4422076d69b004a03ac07684bd01d23f6c01983bb00aa0b4c06f801d1b6236cca0890fd020e1f243e187bf25820014a8294ab005a43fc74c809901363c3c8458457089e10b4b05c2250c695046b4d803305a6037cb56960a848b0914420c0e91fb5091606f95ef0f922104a5f8f0f2822440412280452d2a5b2487e56b582f206c2b50c41901355a562249695220d0916a0891010066046406f95ef0f9252fc78782d32d9243f401792c1079e0912a08c0330232037caf787c928220b4c062931b0b22440c88296a12d5b00bc1ea92c0a8230eec02a82d3003a00940a98e99220a03ac07696ad013643f4213802f2202031425e92c087775a641dd90332d6a3c3c05b80e71efe04640748fdb00660b4c88284c521fa00bc1eb9410ad6b5b1488080cf2d6a3a64b5c9696ad6b5b1488096cd22065b2487e80e71efe0eec819811901d23f6c01982d301be02f40a996cb02d659743e4966b2d6a43fab66c019025e0f9c02f56cbad9243f401780e71efe0eec819811900660b4c3ee87df0f4a59741e69103025e5a2ab64c4c5220957eeafd808aad8f0f7c02f56c5a212009407580ed097a0eec81980c501ce3dfc08c803305a6037cb6387990f865b1487f966b2d335a6488156c7804600b484580fd03455b161f080df05a603a47ed80e71efe0eec819802501d603b425e96bd1d32031408c801900461ee43e181052d6e4d4c91494ab01923c3a25ec3cd07a2442425e90fead7b054c01580c52ce30464b4244bd9b6236cc1ea83d921fa12f488143bb81da03ac00c80251b6236cc09596c522020eecb4596711d325af41ea83d907a2442487e910321fe12f625e95010da15af60748fdb01ce3dfc0658f0f00ca00ac059803305a602943de91050f4a047425d910287770eec8818057025616dc0ba43bb879a015cb6291010256039c7bf83bb21fe0f6c87e96bd09b2441c0ba859f22095af601780e71efe047401982d301be041c3e4969b25810eeeb629101077643f41f291088777039c7bf84db079a0e741dd802f01ce3dfc08e803305a636c46d996bcad8b04ac06c91050b5e05d2b61c5a502e95b06211809aad5b5ab4882569b9b6236cc060969aad7f110c22a910101763c3aa08d4112955588606a9620ad7b1e64a82969b81765a6ab5dc423076d091622290fe847708ec3108244ad375a6c74c43bb907a0eeab5cc427220942de3e4884107750b4eb5c90f12212073c84581cb216e07140118db11b665aec16951d9a3b20412b5cd109038a36c46d9812d01fa5ae43708306ad7717740df56b9825a48c438f8306ad6f177c0df56b58b2216348808443220d5ace984816cad630e741dd56af87c20f2ab56c42b013557e6afc8168ad57034404d56a98dd248e2b53c0c1081e022ab52c7090b0a50da98dc1192636041ab51c4a10aa95a8625b90fcad3f205c3e5569d80c602d405252bf82d24afc17c569baa2e3c3ab4cc4bb22095a5e03680c901355a5622290ff073a13841dd569383be481ab48c4a10aa55a3e4a3805ead1b01bc8ff568b8032017ab44c183056d5a1e00b805ead0b00cc96143a5874a0edab41c1010dc248c2b40c7050e060f2ab3fc037073a4e92904c3e90b5a4822161c2c3034559f60f285fcacf719c42f248db839e00b408f80c511b559e61669214acef0b3490b567580e201cc31a559f83a6567ab39c0c9013159c6068805e90af0f5405d840f00c6215c23a54e38882112c31a483f87ce538a41bc3cf073a0eec1d78837107d)))) (q (q (ReplayFast.packedGroup 6 0x60d68e48314b0671c2c1e4955b29db53b428258318c1e0c52c17c1d9038160b60d797aea96b1cbc45988b511ba2344a5a582b8dda4ada451c8a323cf479c99958298cbe4cca9a6d6eb029d1abe19b81ef0c7e1aba997d32f2699609e1408dc2b04b01bcb5557f18ca65fc2c11c333066e2c2aa64c3650cce07cca645821add6051ac0fd1e70a75210e4218472b03b18cc13c581b862660668f68886a6134c2408558178c520902c0ac651047d52d6a5a9248ae635cbcb988550b027194412058118cc6175ac07c57315616036324943ca6c34d843a255ad83a256b2a0ac2a9282a2d72c05c1d50545602635b907905a9601e7569805813e5d0c0398554b0071c2436842c7858e1b42c00c56b28795ffe2c19436affb0f2438586712b295fee1e49594913f198c44f57f98cce1242bfbc32d2feb1b0c3b857f3835e175abf8c5610ead5fbe335847f0d3d1a9e39886a6afdb199c93057a9a5aa5ea42aa57eb88fe5f24bee48af915e232abf4c73b0cda4842359c81d2fd11a9e35386b3116a4b8cbf4c8df2a8d1a9e30986a6afcf4d2c65b52b18cda4ac2b90c66d2e415f9639c867725615f8e0a2814324e15f862a886c10ee15f7e18e8634af5312b425797a90c695f76327847f2f015f6e23f97d987ee10d2bebd379020d5dfeb75977eafab0f1caca57d386a64f9abe8c373271554f6379953c8cdf19bc2f1544b8caa1ecca2557cf8cc2550abe6c3fb086d51462df9450af97202446b57c9ace6117abe3d675013d5f1634f80550bf95f0e31586d0af8311f42dd46af8d5e0c4ab9ac2af2e695efe23385ba89af135c45a4b898d722e22bdec67908c11ed640b87b4af771c0c2f157b98d761b0c39645eb807a00fc2f557b78c6608fabdac65d0cfd5ece1f88412af6306bc12c417f82fe06f2bd7c65d0dde174abd6c60d082557ee03280bd02a657eabd5c6ef0e295e4e2df9792af5308141008028af4f101c20296e30052066c16a57a58c8a1722bd1c0871d6d5e8629f861506214b4e33c92d2af3f01bc0a7579d8cf2116abcdc86d0d015e6602d80590c015e5e31f81931356172c3558806af2b5c3457fcaff0cf9184629f861111695d3e09d8acaae9b07e4ba7974d247a08f2ba0c5e52e8217aabc9c6fb11695e460818504aa8718e4aa19592af1f19bc38385e4af1b07a443d578b8cea5dc2bc4c61f0c66090abb8c3f72ee15e1e10081b903155e160108025028d31c631e863918e15e0e23e978187ee10dabbfc2d302a11abe357887aaefb187c34f520f8c9e483abbdc0870c96086abbcc1db03415ddeb9694ceaeeb07f4156834f06555dce0d79748aee311f4230558584060ca2466d585119a0caabb7cae7150e06bc52c441b883610b431a576d86e651c27f4cfe91d52054c824576b9fda41340a98eac935718e44d5576987e214fabb3d67501355d96a97806f04855d8e31c970d2ec32bfc33f575f81a60282baec6190c4e10c2badc3ab2e195b3eb67832aaeb3198433f57578e061792819ce99206549e60109278aeab3f040ab8e689d333a640a98fda878f00fc1e38028aea7035487f485b90b622929d0c6290c5a18cc9d0575180fa01bc21b574f84825a5c139574d84825a5ca26524d8d9e0c6c2aa522ba4564934282574b85665c7c19657498dde19742e9939d0e295d1eac288cd06594eae99984970ae64eac46e574590ea14f2ba1c06f013d23b636b86392a4656bc13f88e111da08f2ba0c3e10c01549e35a9526a7a707ec9e9573fa64a21ac2e582110cfd5cf6101922eae770634b9b57398c1e4982b9bc6410db6172ab9ac6cf05624a042ab573388024b62b98c40700515cbe25684050aa15cb61fd9266ae571944b94c1fd04795c9eb8f950cae4b2be4ad755238cbe18e4a9195aeae4707ac9a6572183f2194431a55938dbe5c12952c65108024a92a61c6572b26530c120571f803e008c0a4538187e24e02aa0c28103d6550410d5545aa8a19fab8ec01f03f654bab8dc6450dbe5c144d494549cf3021c19e8e78aaab027c0389554910b18e44429336ae330d9cb8bd705292e56ba9dcc33f03d60a048e5934d0fef1fdc46b4491a7724982247c48f092154d615483312a695c1617686f30e29002e1e9800aa9eb0354a7a547f8b8251fa96cc73d25b1227e398889ea77f18ec9df567f8c765c12002c3d30009598e0e79662acc30f3cb3f56458c365912a5ec12129794d6639e9358a6b700fc9ad554f8df2553a98dc0e1263536ce08c9660988b1bb46d94c43988a310ab2bc61b2cad546e08f951aae2b039ca1655598a865562353c60b0d4d4d1e30d9346ae130aacb8457078cde5c1aac1c65f2b05042608e8108a5ff00ec97f5713817652aab34c0bf2cd15c4605d80a4a9bb1014a6e56078242581ab87c6ef2725540e0ef84c890830f8ca8146e786a21b9a1fec3fd10810b0e0ee82c2ad6f0764b5b566d8e1259b2a4ac1c729295c3631c93a2a657186c995563b82a658eaa80c3eb2a015c2e05a87d0a927076ca4954ad817652b2a54c0c729514df637a937c969718ec5a548b78dea22da455c6f51155222e39a888aabfb02e414495fd0ff559460649650ace701b4b3954ff8e0e53faaabc6532aad48f60bf923caa9f0d8caa79250ae1307bc1b1830cae0f1c1caca489f8b7e227c94753bfa77e560ab71c2b12dc55c169dc9582ae07) (q (ReplayFast.packedGroup 6 0x7cc93488e1264a26d414e823d031a283c2e589b2941f0a74336934f2c8a5fa24dac657141e26d4146945ba8b608f2c00c64113d15e36ae5833b1302572c19d86d511de0d8c37991fd0c8226124ffc9ff141e5c9632091fc9387572c19a833b0daa23bc1b186f305562704b9289c307f6181424a98350aa21824c005725ab960cd419d86d506c61bcc8fe8641138d5c5e93081353061580e0998398a88319aca2048b3b09a22cc47051fd8ade50f24f2c6d506c64efa477c39f0eb21c3c4f2867b11de1e42481c11d2c05240601a803305d123be1b189e518be5c5c47789e5073e47f4481890114260d8cad788df10c2238499286f305561cd42de86d72a465c94a98970d311222d406382f105de0f5c24b87a6a8231ba426583b517c147f61b1839f02760aacad788dd238e50443df83150c2a07d4304820d2506238499286f30a7e1a8c56f95232e4a54c42e580c705de47f4449571786c6279462f89e5073e26341b195af11ba471c1cf984b147d23be1b189e518be279447783632b5e237c43088e1264a0e7c3798ac90dd212842ac988b15bd23be47786d906c65c5a477c39f11dd5ce6c3f88dea82304eca084c5f8daa4efa4f2cc5f13ca572c19d8988ae3b08f4120819b00524a04037855498bf27943c795cb0676260a4f2c9e518bd1f9e2de86430fcd317e1cf8aec93cb0e7c3c78ad492c304d496248efa3e22f8a45cd43d26d6181429a88cb236a47b4b9c48b383e61f9c1f69834913b0ce4ae547e78e6a199c0f9887a873f0afc1b195573122197cad788e1264a21ac3f3889d116654c4b86846b005e23bc1cf48b3aa6e27a244ec7870fce260a42fc19b2e391f9e4b08363312256bc46e91c711be218447093250cbe1bcc1558735027632fc45c830f0c12184c19989e50dae5c94a98988911660bc417785cb07b2125c44e851710be1f9a4f2c787159925861b198912b5e2384435865f057e1e1caab988d12c227eca9b89e492c30d8cc4895af11c24c9415f9557311a317cbc695312e1a11ac0178961073d5e3662f8363312256bc470886b0cbe0afcaab988d2a6e318262fc363312256bc46e91c730962384992865f057e1e1caab988d0e6a2cf462f86550c7a32542de95312f1a5c32c48c785131262443c3878506c61bcc1558cbf15a16246c46878515895266a4c97fc8a6f1ab429b988f8e6a07bc31f887a873f0d8cad788e1264a237c37982ab0e6a16f436b95232e4a54c4b8688b5018e0bc4177846f073e4e9265fc13b0ade206c65f446988d211b43d3588d857e1bcc3c286e50942157c8d9861f0caa17e4c1a856b03de49a447088df264a218451d8a3731175c34c4483ab0a0e132abc6c40b2f1a23b2c44c6d70e25512e39b944ab10f5c841ba56ff8dae5cfa65fc3150c1e1854b7f4be181fe017a586c6d70c86172a4d0cbe1161a0ccc4d04be186620cdc4e548e583f208f215fc8e517c20cbcae582bf197d621636c9704b06719e4a264b3f8a16164a472c32f167e572c2c482bf2e124b8c472926926960afc59f832f2b9607bcaa786632e124b8c47297e7a4d231a62b8856b080212842ab8abb30662b9a59fc2bf065e2f84ae58b3f17d60cbc3ac8355168e2824b8492e311ca49a4bf3970925c62394934856b10421f54250840126de155c6348135010e058259fc32f2b962f8415f8b3f197f28fc1aa8a70967f0cbcb8492e311ca49a42b581ef2a9e198c32f91f12b960afc59f8573310a127c290955b0f1e32fac42c78f19192cfe197820d2b960afc3c78b3eb10307e4336828f04e9572e37986d509212f8636c98809613127c35346b38abe5a42353c5212ab50afe197835906ae0afc36c86a70942621215fc35706b20cbc15f98810d4f0d8c15587870f0a1a9c0f797092a9e4b8c32f88e517d22f842b792688d4f2c244c98b0d0276572cad742bf865e1bcc1b182ab0d4e12543598805310a0bb415f58858abe0d5c1ac86f3310a07bc5145885880260d2c41c46b2a61620619786f306c60aac359987f90c25c12c3dc13b2ed1184609d8610a4a30f242824fe58cd6193c23f838d0d3d2cfe59f8ca303de61ea248c2ab06c659ac3a1925109213a96752904302a63f92c3ec1f904ed61ee32f954eb0f35a5c13b587780aa014c18343c18e160f0427d422d843e08b431a5739ae720c52c3ac6690bcd1efe33387beb0e75ff45295871a8b22a52bdfc7130cfa141cbdf586fa83e2952c36c33d30d707ac140977aa81704d4a054491acd61242928c8cb0c1e47b492858698a9e4b62a25c6792895619e10a81591339619609d8abeb0c70cdcbbd57fb8eb25b12a5ac8dd115f1e6c9ef47498e165fea078c0f10229182e3a4830c8c0b52d4302860b115e4922b3fc65f2cfd618640282bca5bf19dc96f585f85da5d22c2ec58329fd616e3bb8ad4b0b30a04937585780a60a8ac2ad4050731614e39e96e0b0a30f0c1d4584f856a050c1935475a8ea2342c26c3672fd9612e19b9708ae9b0a34ba6583586c60aac2a885550ad604d4c1a8760b09307bcaa7481d835e207440582e6b08f008c0a358458de6225c43097af05b61c52c21c4a70afe60cc8e6543991a2232c45a92ab287160fe46988d111322184c1f584181e60452c1fd7ab05b65ebac1ec823062960ee8fd823cb07309cc0ec938ea77f197c9df5837a3f609d2aa4d5492e19) (ReplayFast.packedGroup 6 0x14ea457c8af114d635e96e9334b1ab0634a8d52418de24902c69c055016163460c0820aaadf1bbcab754b38c8252cc2e458cf86920dd2c66c6330861632e3be8a82b0b31984c2c58c9b086292ac63c8d311a2226443088b705b65c3ac62c0e514f5630e8da9296a96b52d494b58c18cd6116ac5fc0c70182086a9e2d2ab278962f61f893aa88ef04840628476b1770d9c4bc58b98786116ac5bc0e9028d276607289d8b16b039454354978dda60aca4b9888b1672a6ca0f8a58b16304ec2b79272b15f0d943b14b7b8296533c0fe824096d72dac1b18b7aaf230ba41dc9790b15b197c3b158ab947a4fac54c5595878a5652c54c5833145629e1b797fe89231be4248520f8cda483ac52c135314710042ab54cb87c2532aba0d4590d2e4f42ab6c6712ad90676a6a819d2e81628601b803524d1627e31d9290b13b192451b589b91321742c4cc36f279e18a43b8589786920c9ac4ac66d052a1a7ac49c6ef0c7655caab3c63b2f5e559c924589194b20a0451f4af98dda2be4c15588da4d64982c3fc67508b54dde03a9376b0f30f7c1e5586181d201d40a3584d853a604ac1ad38303a21c529b3c6470d521a849b3930e82a301d40a858318ae2604637b92b6b0131b74a1e5807894215642a853c18dee4f02c00c57326d15fee1ac9552a7974f2ca0757e98c6a062415b57e7893e149427f57db803e008c0a757c18e021dc297ec1c725f953ce3e387eb29e55eb6114959e8227044c087870501e55e361a98a12ae970fc4325808708260f54a3757398256487ab92c3f708fe10c2b8ec409010e601ab8bc09f2e8608241955705803a014c08048478e664dc424b8846ada71a34b3a4807867a201ab5cc3c50e1958668e5833f0326618446852cd84064b32ae5d7ad0cf9563e30a8412aaf701cc04f554b85ae5142a8dd73729674c7c9ef441187ae0f64208549990060a1aa2dc13b07e25ecc29e858f02bd515633681f9051e61e4120542187e221ea3cac4990f294ef63669808a5631cf495852118e7648429ccc2072e95483e39d920e8037006cac753318ade55ea086c04d02194b4e0aa951a961315ec58452698dea6042928c64f2fb531c631d8c70997f1914a2a42c383060b0a651c0312c31326e36b939898d31b74b694be3807e5ae25d9c0812f652cae14688e4943b0154300439f873e5c3a403c64528aa064c4034a138caa46ca4d4c64528aa26a4b87481d8556207445c4a0f8046082a337c7070cdd21de1b08a5a8c2721c443b88b525c6184c1894a0d86622d5a4ffc58327e927f60c281c293ef15844f8c6530851228694188a093cb0d8452a442986ae10a24e1c3712d4926e643f8592936b4b7445c49af8eee2632480c65d0cf923c61b08b6291df4f7cab3933691730aac998489d8af65f02412c5bd296662223f3c1f306191efe38592508e9317e424ec61f23650e7e4d48b0c868f07ec0dd40e5873e23bc2c48749068e039444e43ef8cd6117a1d6c46b0c7a1a021a3c39f0e920d8c072928f2fce23ba072c39f11ba471c0728749147e612c4c642f18cbe19f2177c63d16550afeaa5828681cb1d24477839f06c61bcc15580e5131a32fc56440e591721d24477839f06c61bcc39d80e52b5e4984934984d0cb62ecc2b88bb7080217045c886512931039639a82ab11be0bbc36b86f30b7a22d424a80e507f6195c470932511721d241cf82bf06c64b142ae8135306a1efc0f4860911da2edc14e945a85df1d241cf8ade81cb0afc478829d0ca20aac379836311be202c48088dd238e218447093250a6622e4106874911de0e7c39a8adf0b7a1b5c45a97050e2a1c4c17882ef0a26142c0728aab0dae2c34321818d005a172411e823b075a07a40ff8315013604dc059942081cb0aac4dc89f129921efc3f3834701ca0fbc24e882491731d244778589073e26d444e82ab0de60d8c1cf88ef0e9226d44fe86d70b7a0a340fc82bf0e6a237c4d78861117222d424a89e50cae23b44fb81f90cda4d3c32b823d033a090404b89c3277a50424fecc9b197e284a4fbcca3197e28724dac74911de0e7c1b189b524d24a3c63449b5857e23bc2c4839f0eb21c3c4f2855d136a1e424f6c73b0b8219cc90849e591c24c943a488ef073e0afc4f686510e1e1d644f249ed851a07e411e818d15562c3456f49e58b121e424d7c6d92e7122e65f18cbf139d22ce39d92d2913b4d2c9344749913a1d24ae5833b12e51d26ae5833b0daa0d8c37982ab0e9222cc45c8647300122e62008605092a50f4924856b1196155c8da91ed2e2d22ce3a4855d11651d2615583630de61b544598605092a2794ae5833b11de16241cf82bf0ad2195c45c89ff053a4f4c4e189af309a238446e88990f364f7c4fe856f2af627dc99b8a0d0cd21d224d7c9af2e4a26ca4e1c65727a619b40fc934f047a09040ce8097012a10ac213841d0d3e03f401480ff240e0ea245cc335067625da459d5cb06761b541b186f3055622cc32388b926d650f430288cb0ad612548da91ed24c2183c18a81350aa626024dac29d07f6195c39d866d03f24d3c50797a891e323bc2c4839f2ff522ceae5833b136a23c44f289ed2f1a12844e182bf0de60c244f485bd0c825c7445989acae3b194414e84a103f2537407e971c936b5e3425089e52b960cec36a82bf0de6195c1fd92c526de60d42b581e90c12))) (q (ReplayFast.packedGroup 6 0x658e1b08a95035e2dfa591c6cd071218b41bf83250c460e4cc498275072a2c8c2e08dad1bd6370c6c08df512e209345bf8b6f06160b946ab8d3501de49c40379649137565862bd92adab4e4ab2cafd5a71a69574e2e195d2ad33190436d969927bd624e2e085c52b452d5e2e085c30afe0f2a4b8c95f12e206bc4ab4b238e522c8a478c8f117a52d3e61c8bc7066a2ffa591c5c10b8a07940df86230c5a1b342fb85fd3126653402d83cd07d60c1c3c2838907260e541bf832504ea2c8c3c285c1059e65445a74b238b8217dc33d85c5041a63ac591995d2c492d3e5ab8b4f16a62c0c4778b189647657ccae8b57134e0cec591595db2ba31641a189e2b2bf587c6b38de11bba36246ce8121018a00d40e39320b2bb0ce419b8a24b03332fcc0c9534b2b7034cb438098b2b30fac0f198feb2af1714bbc59559b1e333c2078d8ab2a7357c1088d66b29f1e6c99a5317b29e4c5aca8c62d0c360a7411e594f867e0ce45e9594d8b820794264594b99b637642078ddcae1f4e54b87594983b206f2ca3cd591ac60aec6b3594587d663faca1c1d5250d2c4e30d862d047a2c4c6e1594180ae0154c7f593f9b1236c41098cdab27b36fcc9dcd93042633a266bcdaf1b0e084c66b5939839e07446c24b138d6e1b3416a8dd51b2e37ac15d82111625474e07391d2aa431afc35b86970e5913c62e085c309e20f2a8e9d2710c36170ca90809123a564de19f932cac4b58946b3524790d6491a5dac6610cba2ed2c9ac4bb1c5164ce1aa81a0b263076494359118b8258b602b80550bf520be32e86db24dd08a62e282292ef1096e077962c84af047c91d82f9016e030c407825704b620bc0f98368a73f1bbc36b939f0ba553462e094d0ac1358246d6589387d263fac37c55d258a0fec32784310872123487f57cb8a4614020a6c3e702995bde30c96f6a8eb51d43a154b7892e52dabe0c6470daa558c9b557318296051c250801f2e615e4636a9892adaf1004c8855a58cea0fdc23249b993724a0c3cd930f0d464daa965c66b007e00e41fb92caa8671bbc389541387be0f9c22d53dd8cd6100439d869f2dae117a99fc5ed2f7549a61a098f6a4570d04a0e920daf960b02764cec90ad610042fc8aeca1bf00ec01f85049d93483476490df152d478e3c68aeaa1bf2bbc49a91cd028a050c9388989094e15ac54191e32456437c536926925d723743cd8f06a4d34a5cc3750dfa83a234443090dea4571c1445851e38566478c85c520d9d922bbc8f88ab70ae22b4286fd88515d542e6361922a9f5f0a3411f4fa58cae4f727d0c6f5035e4a5c1b388e111be2264405979124d13b2654b836f1d913e16938873b0dd24cfa764ca972d4a3b227bac58b20c53c1e9ef8ada9d9364c43bf856b29fe19d4a1b92eb08025f0436086eb0d7e155c5418aeb156e2b8c4c4850b0b7e3e847ba82e509c2137c7838ec92b4a4e5c92297e50eaa18dc576941f0e5e31a45364ec99f4a50dc36084010aae262433a86bf0d864bacb768f8508ca3b24a0993969f0b0f749b784929e0f2bac55b850b080215ac02b805504f63e1424080cf01b654749c7920d14aa3c1c12890b89f0b10042b595a508b6032c906902b0b1e437a7bac56b0cea5f0457599310efe50dc36084010aae2adc28594ff25463dd402b805504f617fc7dc4f759f4215ac33a97c115d664c497594370d8210042ab8ab70a162624a7f8ae325462a0c35f86c31f4a3ebcb768e53282629549cb81af1dd23dd412891f91f09504ebf28425154e514c0438a3a9f5f19d42b595a51f5e4e5c2c79245071e3d7a7d2d4370d8210042ab86bf0d8619d4975855f26de20fca2995a5272e1964bf24fa18ad619d4be08aeb32621dfc97594370d8210042ab8ab70a164a8ca098fa5096e09ec9b78fa1299e20fc5538e4f081e3e8aa09c56b0cea5f045759931286e2adc28594ff15c62a0c37586c309be1ddca298aed14761cbc36a943311a22184a099792b2631dfc568592f8d8250da130c261118d64b62a3858687e70fcc2a0592b813602843289674b2530b14abe56c7807e5b1ac93d877073164961fb83b330a1648e542836714ad6486563856f15e5625e1569896b23f19543ab591d8802155c36093ecb23703d40a4425f87ee11f422f425784be183c12b480d901a175ac8cc33903de0d943afc6670ebd521e32a835303fa521c3ab59178c920d0c3a1591586864cd2c89c33b2389508e05893972845644633a8464b21f183c3b2590d91964aacbb457fb8caa5feabcdc63d0cc20a04bcd977ab2171c2c2ff590987ba0f2ac83c27f04e55f0e39d97c30aad641637a8764903b1bf440e590391961d1ac80c0d5241163fe2e085fcb1fb191cbd958c3b186232aa63d325197d1d7e3af98fd0d4a531ac7ed2610d421d7ac7dc3392e1163e61b19582b1ef18ec3a155478df2551ac7ac3390c9207bc41088d502761d0c3528312b1e71fd44698746b1e354d497188d7239563960fc98e4b1df079418358ed8dd253540dd81d705a963ae0ef81a0b1d30acc103832cb1cf59d491b4ea79d4e054c822535381da50b49a953c1892e15cc9e053a78c8e4e9ac72c67725c14f8e9f1853ca91f1904a4758e38d621aa41b2882323d54b763a192dd062545ee2c7917ab1c31bc438958df86f25a92c6ec36f2d494bf601a92fcb1b70cec30558d98d62) (q (ReplayFast.packedGroup 6 0xaec6f54877816e030c67c42578cbe198c5a841119646255c12b81111436577c44a8b6312ba2b841af86230c5a29cc54e819310ee4b845204a1b92ae044412b8b23143525c6311862d16c64fda4aec5c502221b344ab835f0c5a0c941a581a504ae2c8c5398ae11482064c44a45d5807200f413e411182220b444ae85c10b8a070c316895706be4f3c12b85d505b60b7468c803b12e233146ce497184ae255c1b08a9c8bab25742e0895704ae17140e18b2312b617044ae85c503862c8c6cd862d12ae0d7c9e7825732c604442ea98eb06aa367c6e241118c5a255c1af93cf0b8217144ae81c316461b342ea82570d6e0b541aa88951862366ccb181c705ca25c45d78b03177e347c32080e7024a0444938806118362ef43c68525174e373c1c6838f115e30e46b18bb50b2219f260dc5c112ba17140e18b231862366c4b886cd0d6e255c12b82e51a3e039c938806105aa18b41af93cf06aa658c5818c1b112a071c38785f70cf60e3461ccdaf19ae57f4b398cfc9863255c12b85c10b8a25740e182dd05b65c5468c4c1b9646255c2e085c512ba070c4ad825692bb255c1af8b230c4618b436685c10b8a1adc123895d269e09d413c81bf23f62d8c0e282d506aa4c5cb39838f04ae255c5918dc3112a355c6778d8100ca084c0a9954c92bb255c1af8b23051a0e344ae4b138cfe49b4c7b4a1b9baa0b74caf495d8c4618b436686b7277a0b54cab82748bab1ecc12b8957164617042ea87850f060d5c2fb93bd12b7375416d8dac912b361c6cb82db16c6360a2eac5c50f66069412b8957164617043c287830bee375416d8dad2b9e2c4c3aa8e2884af2c8c36686b704ae22543d98b1932ae0e345f782d50baa2ffc1988bc6912b30e412b838d17de2ffc44a8c33053a2c64cab83390ba9225612b8bef071a1704618889516de19946158c390c8209fc59186cd0d6e19fc45488a710661e6cb9b9335031a0b545a7489584ae2c8c36686b7051a2c64cab838d17de0b545a785d598562c8c36686b705aa4cb212bc2570b8230c44ad895d18562c8c2e28a1b18721b6c44a8c330f1630dc3778dd51b8635040d481c323f6091cb23832f071e4cd46c088d311a2047c061889910c260d42ea83d30e25225650d8c3904ae17046188b230d7e1adc6a088950dde1bec61b8c1b0a4a1cb26a0c2571b86255c1af86230c5a09d46d6824d16dd22562e08c310cba30ac0d491fb0ba6591c44a832f329d286e12b895706be2c8c311862d0b821ecc3c28b191866370c1408b6f04ea47ec6cb8a1b1625095e2e0825718721e143c185f684af095caa8495f8b821e343c785f684af30ac36d86410c46255c1af862d16c609d45b785c118621994197838f266a234c46893250ff2226443588612e6e172412b878f0f161a5c6148c370dde1c4c2e9824d1b7616446af42578b8230c43328b6312b625744ab8b23186617dc33f867d0e1e073412683d51b36095c6ad495796461afc35b8d4112ae64d439649578b82255c6188d410f1630cc32e8c2b0f1a30a4ba78c3912be1c9cada92472aa20e0c1cb91f31be337c46b55551b04e591a923c641065e0de41c793351ad637c492388d29a83255c615974f18721b6c2e08c31186e1bbc6a088270bee1e3c34b8c29304e591c1978379071e4cd46b58def11a21644aa8564798562c8c31686cd0c361adcb23532da65a2f1ac13d8d5185535064ab8c2b2e9e30e46fa837931aa3502ba7c9570c3617042e286b70f661e143c38783163217dc6148df506f20e0c1c28d410eae37ac6e18d810342085402e84bb19de589cb085647847a0b5458c9937178d286e61587b306ae2c640c98bc692af255c1c68a1aab9f17042e281d5037d33466688d629a4334846cc53178b8a170c03a80e900512fce1bc82789437286c4ab837917e5371eba7898e97e7188c3168bf304e9286e50d8a5a8c1707bc3054d2185be346a5f9cdf516c717042e281d9037d255e4ab8b6297a71f640b44b638b8217145b18d9d037e07646f54b639646371416f97151a41255e4ab8a1b0d9a371c5b193cd13c7278c5f98bd3067627424f1c9e306820ccc62c49e3944a0cd44f14b63977e2d8c1a089ba941b4c5c62c8a0d17e535065918d409b8f2c8c2e085c50f661e140d287830bee35066fa83831625255e50d8b230d9a1adc16a8957198b33144c78d41066e29026a0ca5b0d9a4f3454e4cc58d6e2c8c36682d5031a18b43d98cc52c8a0cac4c78dc715e934ee69d8d1105be35026e3c33b2a36314a6cfcbbf16fe0cec4dd4cc58f66170413f828d053a2ebc5df8bb90c822ed466249578b8247ec311862d0b8a013c01c895703420a3413b4d239b8e367c16f8d2299a3573c6ad4cc5aec25cda5a9cd632b72591a50dca1b0b82171412381c316a633140d78d9f07060e141bc8d5b19a2314c4778c5899a336746cc862d0d9a0cacc1398d719a208540ac89a6b1af56e402590feb04f1b34316832b0c3609044a395b8998b17045744bef8c5a1b341c1838d06492d4e2e085c5048e070c3d987850f0617dc6d68df5035e0e0c5a998271981286e59186cd0b821adc6628a1b0f661e143c18b5317de33042fb835705aa0a04cab8dc2998b0c242e085c5048e070c0d7996494370aac2e08cb9198a286cc6b87e697df170465c8b5330322fba50dc5c10676286acb2c3751b3d) (ReplayFast.packedGroup 6 0x50446d83e91b45236eb238dfb0f9e37e42c8898290bb1a74a7d47cf9bfa1f3c0a08855008e1afc35b85471a92217425d895d1ada05540a98dd919c2109c06a967911b5257625d86bf0d6e0364acb83010aba236e904872c90bb011c42a85471a921f3c00e962119c2054c0ab93f71ad91f3e3e78d6d02562174456c0d102e9217602388551bfa151c6a487cf1ada33840ab93f68f9f37f4023814110aa151c6a481551bb221740a98ce11bf2031438785c50b861f3c6fd812107b238043948dcb115a349c01d80e72b4e00a4168806d0a3e362cb0f8d0110d2073c01892c0915b048407088ad0a2e4c74af748ad8b82170c26684db2d5e37da42ecdf90b2237ec3e7c7271c01050663f8d6d02822b4c3e7885d1bf11f3e0a08ad318fe35b40238855115a044446d87cf1b964cb46fe854729a235243c8815502a619ec34e8dd919c236dc1bc84272c425a5c6f680611a0223d612895fc91b715ac2e08a1725ae23743cd885d1bf237f450893df14421ecc2b087550bd2268c6ec983519c121762c896471bf51f3e0a08dfd1316011c42a85471a9231fc4ae8d6c828321540a08039262e4b5425d8141008e11246fd8e0118fe35b46fc859110ba03143e78df707a604840a080370b82209c6db878511b6280c47a8a0926260734b4c48db8cf637e401c93171a9205546ec838925c2372c46d8d8a8f9f21540238b5707c238020a0cc7f1ada340405b88ad0222215429980470afe5684693811902823524c968dfc8f7704bc1f385308283038403394ab23b21eec07287cf028131fe42a80470c4618ac0958175254e03640658b5708bd22b6023858310ab22b442a85c10ef631fa456c77d10ab22b4387885510bb170463f48558f0a37f4315861b097615a46fd847f1bf237146fe84bb1bf615a423f8df907b218ac30d84350812380433d88ad0e1e170442e8dcb2cfa01441f095b91a9248ec68080bb2e26215423c523b80da48ec618c0e724e121766fe84bb1bf615a423f8df907b218ac30d84350812380433d88ad0c4617042e18123186236dc06381d108f2216442e88671006145c14584cd041a5abcbe448ad915a1e2c93a537d88625a5c22f5275915a1e14569862b0c3637f425d85691bf611fc6fc8dc58b2250246b648ad8b8231fc456811124ea6444ada8dc502ea35b293ad6471b471afc31686cd0d6e1cb4180989307120dfc90b95a71b4637641958ded1a92349c4e9c30b05ca274a6e2c0470ad6170439387291bf6372c091964f1bf20f64062859111ee23d49898a0526fa49d496b48ad915a371435f86b70e5a591e25d8dfc9b8b04b46e2962b8602487a6e2cd491b8a25760aa895ca477141c02386bf0d9614042c348adab6a644445686230c56170439387291bf6372c091964f1bf20f64b158db725f20f841cb8d6d08be37e40629647262e609c6a4923b02aa073c6ec82291b1558ae6fc804703a2031cb158d01304e48ec01b84551bed609e015961f19c2577c03680fd24e158ae6fc80c703a2188c31580a3006248ecb0f969308bd48ee3d1923b102e0bec5b182b91b46569cb15564f824656d445680470b820fa422191f3265a17ec6fb8db7089207640ef803707a634046d1961f01721e8c91d881705be0becb278d26ac2f1a5c2fb5409825650240ba54d18f66534467098d72c2e3522b43c4270bd153460ac94d0ac2f0554a68c7551bb1011e6fe8dff304e011c25d8dfb0b1a35b462dc12b26a115d606a842701421ecc2b440479bfe609c25d8dfb18b61afc36586cd0d6e011c29997c32dda338483085751a01418601c931698b7133426a98d51bed15d66ff969d20c215d2023c4bb304e37fc35f86cb18b613fc86f84fb024a039c1de9271008e159cb0b968729a23802b0bc0550f0a124a023c4bb0d961afc6ff982718b613ec2228d0121be13fc073927100c213346fd8569084e4d1467080b52c2e170443380470e1e31fe2fb8e0098b737ecc6a8df709aa27d463d8c5b18fe15a42139909165e657c0c69698b2bf31ec32086db0c5a186c121832f29621d0ac84cc7b0c821b6ca58991698b727d43d985670bd2316c67058d58b82170cc844c5b965e021c62d5827b04e37e46ff858b31a9609e311862b304e35b40958175019611826cfc0e11b3e041aca7c0cb02e964de073803b24e2188c315806d08c1609ec13993582426352c13cdf9018a05b43ee8867304e635625d8dfab06b085c10a8d8b32ae36dac13cdf907b2145ca16cdff099a367cad08d26a46f031425d8dfb02420f640b687dd1026219cc1382b9285a372c91b95f51b16587c3d2851f0a2e071c38784d51b46380495e8df6b04f569c6938d9f0a2d50b609085c10b8a50b40e281cb037e368aa16c0e905ee38045b18da305be50b4693574f8b6235b2b23c035006234046d1955183aa098c94354f3ad2e338261cc3cd07b20f4461c8dfa8113019405f8088a7ef0e3c6ec4993842e264a996c5c1038a07447008db70d360fa42fd52e18b8a63ac1aa95dea48f09949cb5237806a624c6d14dc5872a35b26cfc4cd0b82170c26c84e11bf661e46fb4d418056599267ed7151a4d331605494f30f7930e62788df698631c3c60dc5c1104d2ed6119967296a301b491b4b4d83c61a642fd4b2383960b7c0d84a1b84fa573c13c495d871237624abc6df0dba2d3244acdd51b2e))))) (q (q (q (ReplayFast.packedGroup 6 0x2cc17295068083010402288ba90ef02dc23c887711e6343a43bc87700da11e447984731a69099613280b091e70fa46a4487780da00e493880df2c4221da45dd0b7020d21de0818041008a011c22484451a02381c083839d216d11e606180c510ee37646dd806d2c4236fa15fc5c10b8a07140df960c814718ac3118478808f011c25f80a2832b1714b069493032905be066924681cf624c6d240a3808e13140738e29014605bc02388bb07c6054c6a890611a16018c0ac8de72cee374405e85c3076e10246a48b6325c236fc6d599391b26093c10982bf2cd1039e0738ce88fa31704b0b42458b8230c4c7f416f81ce33a405180e71176011c1f18e291a9237645b182450242170c1db84090b821a5c2fd85f7038a077c0b7858d1b7e36ac6c98e25006a084c22188cf07a6381a0b7c62d0c3608fc38785c3008e0f8c1db85c10fa205bc23e8a048fa336646c182130f1a26720b7c02b0146376409085c3008e0f8c1db84090c3600d497d83d302de1f44bc195c48fa3170c1f183b70c4618b430d84452f0609dc4d8416f9b723634109816f011f1ebc047410d821a23ca3d6c1cd03a2365cafa8dd4848b170c02388bb07c60edc20480e70146339c05e82450f5a1ee47118d491b7a30e468380bd16c636a412787d0987322ec02383e31c46170c1db840901ce339c05180bd048a4c143ed8039019e30e408b8d6d1a2307949634c39a466028a618d5210bf50916045824500ca341c8308d4e9177011c2e1861b01ce18ac21b83b707ca38a2073c0a3008e349c07380c51c21039e0738e2888f300fc22f4473807630c2073c04707ca039c02c95b50f1663fa073c5c3008e0f941db84090146349caf085c11c36048407391b7099a38440b5c3d908e64bdc28b40e79c0e386c2e1804707ca0edc20480a31a4e578435f86cb0b82039c23c98ff0bf605ac6a68c392b72140469584db0f12259223cc3d3006e048402781c503be56e469c802d0f4e133426d95a11a21039e70d83d3006e028c09085c3008e0f941db84091a4e578407381551c22379c9708d93005a05ac0e287a7099a5684694416b8b8263fc2fd870f0cf622ea073c13507a600dc05181210b86011c1f283b70812349c2e085c508f2345cc7f85fb0e1e19ec0b5803b01ce5b949634d17838a077c6fb8d8e88f30f4c01b80a30242170c02383e5076e10242e08df90cf611e445d88590e1e219c2fe95030a2e071426684db0f4a56840168d169bf30f4c09085c10bee1c3c28f88672a1537de016931282d722ec6a68e0302d634aa6f6c1c71b311f7e3ef82869bb3030c05e8cd29b9f048408c8d2c9b97136c3d34da5806e00d46d24d6d824234ee08f8dce96630714943819490ab0314a84410d9c46595470540a3808e21540518b31019604342db8d6c821b0e3c08680cb00721afc311862b0d961b3430d85c10b861adc0ba85b90b4e0e5c1ca845b07b646dc1db84ff086e6584b3991d305a92f2e09d8d3a9663131402340a39662028c6874b318146011c59884c51a152cc6023885516622f2a608c78b0bf52f2e065803907ca236c2e183b70c5618b430d812b098a4b1c21b967303be0e3c11e4b3190aa011c1f288db1b961afc31186cb0c5a186c2e095d31a4e1a5c22285fb0bee11240ec81df0e4e13ec11f95a120c233843c18b3119ae2f2c6468c191a420a045c8838504e92f2e66b8bcb182264ec6904bcb8c5a1b3435b86db2f4a20cc468933523960cbc19c832b05aa2f2a598cb3119fa2ce26e5c7293299215642a80469b8b07949144db786964f326d1c6392f29367e0e48215049e55326c5c0632bf916962d28c5a9adb04340ba4d498b82352241cc3d31071352634d92f89a671e3c0ba4d299c36136c69740a3808e028c42ac4c51af1028e42a80471a521314051410d8d96170c02d8059009a014c0988d33076d028e05186230c56170c086845f07c603641db8d6d026235226b6c0a30c56188c086845f01b25b0c232410d8c561afc30d85c10b8600fc1ed91b726aa0edc21b847d0902110c0ba8131021934a605180470c4618ac2e085c301a2349c69483db236e11841db857b1c3e10ac0ba8d498d9601640268d33a8220ed4095968b020134a631580471a4e188c92d4d278b860f8cb5d4d019c4a381c2708d2e99fb1b6ca594ce19a6631fe63f84d509b234a263fce0509c234b261cc03b01de56da5abc13102e92d3631686cd070a0e3c1924a118c4618ac22f48db8b822d32432c59d0eaa15a242ac047098a215443288db1af203a4262862b0c36170c095921f14220edc21b975131ae051c50bc38527b528462d392a692bb5c5428048db898a3892432c4c51c4a168c62d8d7890ab011c26285c31af2215409580d907c60edc23e817490ab15ac31580a30f9f188c23044f187be13c20b5c4db2635011e6fe80472e9e011c0b585ad1bf105ae0b58d49008e16242ce92371bfd05ae023859d326a011c25d8dfb0f9e158c2d6803b01ce49c403080470b1237e4a168c39018a145c43288670f721f74b88816b1a02054ca7947cf9bfe64d402385891a4e367c3e187d90b5a37e4062816c82831afc365803b007e140209fc0392869011e0238c7f1ad9011e67e96471bf6048402388551bfa151c6a487cf0a6615fc0a08b571bee136c4fa813f0b2201840328df92c4233820a0d6470f9e) (q (ReplayFast.packedGroup 6 0x7e496f400f85a25eb2004c40f00121ec40458007001e46faa64d6a90bbe4d6a4e8c343067e27429b0c33b26c14cee3cd91c705522d74304830c928f630c9b546d3afc64b522e4c039007e11744a3933b0b0e00fc01c840108be19ac32d96f52a0e012c00b89291242242c49a86f730622384992886b2a6e246c2188437075617244a094f30da61a94bf8832f2992245c1a98098a9e7100401c803f2a0e117c32d866b126a60c4470886b2a6e246c21883ab264a5a5449745c98c7624bc36d85c8a677251c01c803f2a0e11742b591d12676246c491954d29e625049b39560aa9b248c48d86ed2ac255344a05561a4ca4b5c3ae89330cb65422aa6d1b32a060d3448b550b869a46caa84c70b0bd54cee24f94df07ee00fc01c845f0ce2541c21883ab2596251c22e856b125e24d4499893b26765c3299cd82b26725c32a83c6190c3e117a9c6c1c9271a0e42a81c0e5122953ce3c1893aa9bf00fc01d85250e0a1402a68c47d26ea1174b2894f0a98f081cb6e54bb81de55849cb54b388b2114431a5495842a055c0445449a54e14c2a1ac40f2cd150b61ea802f018a047c3d05409805602d43cc53f780de151c0a45327893e1c1499353818e7a0ab4abe537b80ae01542ff4c9f8dda1bd464f533f8e3a1c94169485d87ce2172461c07511854cbe17c932dad3e042a78bc251049e4362784cf171e1209347965205894a481298ec46b26e215b4955887d167d4c6e146944d04e648f440053178c7e07ac1408218a61b0a9c1768dfe869f1ba41a782d4a5ef047408d9140a50f1b0c36790df30a200a293acad714fa0d8c54851d382a6474a937c6870bb217da92dc11d020d496610280af00fd491e41092e310ea235c29f86070e8d48ee1018274a46f0dfca2951d3805602f4b3851bf805e103c1ea93a4a21f18643148242a1871b5493750b79de60954811479f83d60cdcbbd879f11713c6e78d910f04aa42fa849c63308693c7614097229c373c7412790c29c07125c29f4e01a72a62126ffc6df2891211e37888469bfb1d548264dfb855253226fcc54b029d37de19a875f86ca1d7a6f7c4430bc5377637b8ddc881b0cfc32385bd032637bc8df91cb11a61fd4206887a9bdf20cc46891ca881b103410e4de78cd24cfa3afc1f30ebd37762b8875c9bb30a9c6654dbda56e36e692c924a9b53238443582f09b4f197c33f4d99a3964c7c8df4d9385ba39126c6c6db26d535b6a6388d29ad7197c31d883a9a9312842ac85549a73197cc5e4d2980664dea693c1932a35345e35492b69a0311acab14cf18ade60aa671d2510f21334619f8c44999716f49864cc9832639e2663c215212530e628586f1311130c628586f10e2d2fd6323938096a356c429d49d38cae08fa4d8c709297522ee36a957490ef160ca3d460b8c92182a42accbf06624cba3f0c5b720151f7e01e80390c66189c13e45a5819a602a23cc7df02d90f6e1ed94de8723093c143438b80aa0164af38098870f0464afc417989621304368404584424f52021c58326dd010613280431a26010469580c7072e346a020c04504ca010c689804101661afc36586cd0d6e05e4b76842729021ecc2b484792f8505e60218d2e808b09940218d130082011c1d5862b0c3616e469580bb19e25a5c2d884308087010c02285b902f10dee02383ab0d6e1b2c2654179808a316c02140458082010c02281790166007430d862b008e0eac04d8431025616c40ba417982561b342e286b7027e04040bc949307160b52022c0430082011409f839102f358d467c80bb1b750116afa8043008202cc316801d070e0e448ff404380820994059804707561afc31586cb0c5a1b3430d85c502f2169469b837b1ae202ec0638cf31abe00e403695512d2e59cca498b511ab610c41068d670656010c25d8d750fc207849148d81008a0f846b58d6f0a020c2c17284db17e91f866b3994719a22f0419d89bc86f70994020837b04ca1f8402045a584ca010442a85a51ae12156132887682f309940bc88551ae221de05d906119e52156020817904ca1696b768d7882f3010413281790b4a1f8609f8cf3017221522d2c17904ca01041bdc01d2c4235e20bcc2651a6e0104059862d0d9a35c405d80c719e6357caa8967316a2356c3d98d67065601146b582e506162ff2021c2651ab255446ad81790d9a1adc15c82d5292a1f84021837b1ad504fe2e285c3027d010602085a510ee02fc1328d5f016658c243bc87711e60994b1b4877808203041328d71017e0e5c6dd45a5808209942d288770b6a16a46bc4877818209942db8d708b4b1afc36585a50af613fa2d2c0410b4a02fc13285b910ab357c4798d808b4b169402080c104ca188c3158d711c22167c22d45a5808203042e085c331aa5abc70c40418082338c1328ccd10aa331c05c85a490ab0994666844511750106664804110aa331c05d80b919ca21dc669485584ca333442a88bb99ca031c2d2c39719a501060208ce5018e334c1328397199911e6095966680830994666804108f20ee4311862b0ad61192020c047073a33248308ccb01c2010223cc5a519d9099605e847904ca587443bc8f319dd21562228ce309c21124676426590ee215401c806d2b7211cc06288771a5611e442a95511b4e2d446ee80b30c5a1b346a6832b02aa01144e98dee808b01b413240438086) (ReplayFast.packedGroup 6 0x17442688712873f1e1c3bb8643155a1e143bb839f15dd214e33297f2873f0d343bb89bb0f06214c1cf941f2e4e2bcc56b89db03fa4f6cbba838323be03f4a3e49db8c7a0fc4399846b263a296c3308a41050207ac3408abd114a5ff49428ae8873f0e7c3bb8a72935703a40a448858dae20cc43085cb0e2a063417582d490a71ddc4dd8aca909b07f48ef48479866302c2358c2890133aa40ac90488e2f0bb437987168faf18f42358684873f1e0c15c89bb0eee0d343eb8655073e327465e8c2b0db20bb43218c730f0e201c65787852d6248e465d8baf263a5dcc643928d1971190e1a69556873f1f5c15c834d0dbe0e7caab86430f0a2baa321c777069a195463c96b1177a201c0c6878715a6190c61b89bb194e07f42358661110a330c404884f10d65ecc340808104fe477a404d23915a631e44399371251a324a1cfc7d70eee0e7c404878518652026403818d0eee1b7c32a834d0c72172c41988a90f0e555c61496b118162dbc23586610cf90e7e3eb839f031a201e93b865503fa0d34404439f8de60bb44d587d7100e0bb415386df0caa07f415c834d073e49dc404d5572eca0e0c8f0439fa47216f43bb834d0f0e555c3c28c77196a211c1cf8c8f251a3302403c6f305da20240c689bb0eee1e14403480993761ddcaba9277194a09fc14697cf173d1f5e4dd877711221f5c64e8ca714020cf44044807935632923ebc8910eee276c4038cbd05da1bcc36c8777142a0cf43eb878519751f5e31f8777069a1e1caab8caf18e611ac1f880872d765ecc5d7884d1092214c959886125561f5c09a87170a7a057e2c6815e900f276c399889105721ddc1a685bd0326555c3c2880718f2288c57583f1067a021ca248bbd06da5664aaa81a51cf1201e37982ed03260a9c4d58807143d276e3bb8c2b11221ddc1a686450f0e30a4aab8c0b0f0a276c1f88c33010e11ac65f953faa7e104a448c7771481202665f889110124c3461149bb93761ddc1a6855f0f0a1e0c25097fb2aae554c30f85552e86553450a89a714465c6c4ed554d94820cf4bd18c7318f20cf4b548c7718160bb4aa656bb83d65e6ab5ac7770f062bcab58c36d2e9926eeb5884090eee0d3425097fb0f0a157caa9861f0c6e1554ba18a730f060d343bb941f055a1b9c1bf838305aa0634b5a89a7144628544dd8a1f0cc20a04bb08b0cad6b296c52080871d420a0457756b18eee2ab43bb89f714e55aa619e80870abe3ada1d8c6530caa0ec42f4875122c90ec63a88eb6802b00541d853f980b64fe2b50c63d08d624026dccdb93061332e9e288ca97630aa46654b5b8cc6197c5d847e5842658ea006c0b90ffe1fec3f287b91126003405348f191e20d8c1b38b5a868f07e41a341e183c2077411d547785aa0abc0dd422581aa0894b3a96a0a6f300ac05f92c0821300cc08483d326f1145e08e83d309b6145aa32c32b2a1a1b3415a9440a8c7165c0a997b2a6770cd499d44698246074423447b7ad4e103c3db53c38d5615bc9e1545d8ade1aac3b0876310ea5192662c1c9198930d616e810a985f0d94a3b4b5184060db413c46ab8ade238c3b0856f11c662b45a886ab28b92d4647188d50ade518a355c6ab186a1e14471856f0ec2220c37b8b508d571e142b788e30d56220c6174c358f0a30d218ac2ab02760c5261ac56f11c651ac46a8c34862304ec4718821061e1ac418856998d620c3a61ac7610ec6220c3508603249230d25a8c8d918311aae331990486232d4418886ab321d4d169a296532fb94d8609d9360aaef0fc4abb936aad170fa424956798c8e0d0cc7991c2acd346dc22f566785025d62a10c73328410fe61fc83a8acc30404011819e9d8f00ac0178ec6a4571b7491554858c765214c18546f8c8e51ba999c663266539fe03781469c8b00ac0168e7f1d06136c7225655856a4a4aa37c02b005e51ba98fc6b1062517363209335263e00b401786db0b994c5608d82dd08ea5a7c90e438781860e1a044c0bf03924c5404456518e7a1cec0a54dcb823a372ab27c1c903a24312b23c215251138c610a82111c613a0610a82111d012fee12081ff03fa051a3dac7b505f52dae5b5836706ca2fea45ed88529e622f2b1bc6410dae4f7cc639290ac6b1ce4c01561d8d920ad415981fd2881586613d883e90b31b2c36086c70d72610223ac11b0209023603180b50f621ef442c808d014e0a0423a447787b211daaa0c6452dfd51263309540826304c4a24439181720e421c3c0e1070d1036397840c907300dc41c50b98d9e42e2b0bc6d530b14bf601692fcac1b1b74b0c48078dbe201aa2ac65128a955863359560a74318c49d054c780f6531a966c73d259909161f4824490ab07bc42a55f9824e05d2934c6dd24d1578633398e2aacf1b54ab3481d86c22072aeec3cf2d610d3e156834ea4df1c649375259880649622d2c2630b49574e0e396b4936316044d843f389320fca254c4a930a157162549924ab6f160cb6b55b186e26392045c37101154f9637493e485ab1ba416a54df893e537aacbc6e92bb955d614e834b2e55326e3748c9a8d5f1cd435755418c7e5502ab6c6392e7d31a63978c68a4375bac90d54398e6650e2ab0c3f72fd54e8631093a0aa9b1b64bcb55498e1655b2a9ec6d72a9153ce36c953c93571b5c4d552df8db25c62002c11d000946fe01796608117))) (q (ReplayFast.packedGroup 6 0x63da95fc11f257d3c1601b803500623c12c6bc1a329b2635a779cef332493b9e01b8ee6b26b112471a58e5ab523e3287cc1c5038242fa84dd09b21f2426cc724f938232047c7c9592d806a00cc7a74ef381863bcac92cef3018e02fc7375905b20a4682c8cc3210da164162c791aaa68311741ef9904a26301d423050d787be4d02862c3f708bd408681091489f47297453a8a2b10aa29fa7c6cf8d22623e8c16f90d69f1b43147c682db1ee5431616e82e52189432616e82e52191643e16e82e52049444e1f39112b19b1884c664bd380ce2f4ac84c1d1039240927b4c02f005a3da2770c0331dc1061e0c38028b20b19d4230845d07fe0f2aa8cc02f018a54627b8c0331ee13c4e0618f12b1e70b6c7a758c3abaa3c4a984c119261205a2b92c1cd03a24062aeac0c72e49444eb528530a13707340e898c32135029e0319233014e1f6c14095d4a22344441e79112b1cb630c84a4fad806e00cc7d658e383060694c6bc5c50da1630e91c90bea12b073c84a551987aa4c4aa04d4090f725c2a859c3db074654627b8c037006a3dc2770c03500623b82810c1cf21653e0e0e790209dbb00cc76e4f819f02103c7c1588dad3a52ac72c58658b1e164488f54ad840207e40d04edd80623b7277cccb916dd3bce77980bd018a3a72779ce69018240e271ace351de602d47344e3b9c763be406080bb1c5d3be673780b51df138ee05e80c5016e38eaa54c0390192017a789d4ad29523c4a71ac0bd016e38d2342c3eb0a611a0e34286030d052c4e31d86d51625616632f82f12d966232c2bc2af05625b8c1e383a8a9634cd436d94b0b0a30b7cb32535f840a4d7c13b543fa87e0a1ab92c0b91df1581607096048a3f164428f5315a34216448d34ee780623b9a985c0b9017e38ba6e5c0331b951cae851872b0a620dfcb5250a386021e425e9c0a50f722f4a710d3f9021d385e06a84929c1f038498a4d778c9e5c926b9d30b1c1e35cc6bd84bb1aed28062b8856d1401383e7078e170b22388425d8e269c1f16342c798510976383a5ebcbd7214561462c78e12a61704ac98553a5805e4e92985c62f0c4a11842c4994e9f8f1ce439d85869aff186c31584349aef35fc2c58d769ce339c40ab8fc6a1ef1ba416586d0a19719e41ba5099806a00c47785091a12243dc0e69098a123073c0e89090a17f36cc85f81c9219542fe87c8db38396074485f4811a05e072c82840a782d24c2c053480f84c607540dd4011839e0b746d9880f10221f0c3f1801102095a7eb4f82f6b0830ad485c583594ee0d9c524582788d62aa2c0cc98b010e28f2ba7d74f14d9603e3858500b01762b4c159922b007547422d57f385da06bc173565586da4f3496695992ca95c4e53a971312f133161278cc49ddb01940318eec80130f5400449f38ade27cabf5c1af2acd5f9e93d8434afc70f8c24957cf86aa5d324d7d7cf135e263c1b18978935f5f3cbf397eb2fc626babf5c77d13115f9e4ba836112f15f8e1af86c30cee1dc44bc877b13161bccbf196a512fd5f8e4c586d50ad61b0c152924b2ffe260424b9438af9f0ab44bd57c9858a485aab7c65d2add5eb693d9266aa8f47b48da82ab06c6551a163c6e9058d5e963249918af4707bc19c954ea85750ac94b547d81d251f228ec11d09b614720a6c03902995e6e1f194faaf2f1aec36784caaf2b1894317845eaec301d403d8278800300cca7c80a500021e62bacc03f07c23712ba8d10701d204ac90f93db1cfd50563979414ae9f2a0c1768aeaae8b0164c2b5463a8c618d2a2dc01f28b52bde57b8a2cae7f061c0df572394ce2a4451a98191599323e9ad8c8f07955c6609d8a96ae2704ec53d57119b8e2a725efc759165a2f7ab7fc2a905562f1ab76c05d09255b9602d810097bf2f7c59e56dd93ea15cc4fd4b2dadba15bc2b88b2cadbb2d042b68b3aadaf008c08056cb8df21bd437b8c12a7870aa49e14c0b86c20d94605451f87b2147a8ecc2dd23b15b0e4c1986515213a1e6608e8715ad5aa61fb954d8ce2117aa31c1890416516e00e82b6a7870a9c5fc5371807a076402f531f8ade31dc46e92d6862304ec199974506213a0642792830f3a287a0c1c183034939e6a368e789c6f3a0471b4bdf8ae62cba5ecc0cf272e0db40a54bd797b215bc2b88bd697b32f7c2b98bd8a1472fb45f2856d17b93a1ec078abe998f428c6638211042e3a8a663ccc71d0d1e7e140879ea13f015c02e82a29e031c14bf34ea995060d9c52a4e7d8426290271bd09f04263aca718c2131d6937ee7188f01042638da660ccc1159615b455e4cc18ae215bc55745d58c4218642ea4b0394ba0d9c5214af795ee2c0a65ec02f005a00ac73e4b7796ee31446148361174d2dde65e8b7706ce2fe265ec36506c62da265dccb514e932e61b18a5a996b0d941b08a88994f04ec4514595ab3e069c148827482c7058c2ca42e78df20b9a652c1cd25112fde43a87d517ed324e09d93c2991f009401382b697ef021c325945a979b2f341538bf6963309b4220863496072c641b08b0295ef0d941b18af698ef471c941813b2e0214ec30a931e86a31ba415683512d9d31ce30386a30a7130ce36e8335092130ae1998dfa943f0fc431e846b28c614f250ac1890c69276e00f8055037526ee1f88540912f1b4426583ab008d190eb6598f889a31bc444b886128a2) (q (ReplayFast.packedGroup 6 0xdccc949959346265c0728994b37f0944cdec0b901524c4414347cf8c561f3aa21c73d2885406e7368213203566ee16e82db1eed66e61278e8caa3b547404c581d8d921b3470f51dd95ea29648ee8a9aaf53161cb92c4012d45489e33c981d2de9405ec0e97a895ff2bfc2e54bdf97be2cb45a44c578e4e515a61bd725202e073c8184bbd84d6489a5b5cb6b177a315c1b08c36977b2dac5de59b780aa0682cd8d6532d2e59cc1fb944aadbb498c9358da69c4b3894cd88e272a2d2e06b4b8fa52ce52c9630c862104e928065928281170127ce4f98a0b140227e24f9d6dd140227cacdad16f201e055484059b3823e04647c8400d801a0a1acd8ced5201e054c84059afa3c24f5419659adaaae647ca3c59ab85ba4afa83ac98d12f625cc83a898e9ccb084410a8e64b35337a40aa8d52b34f53540e182af05a966961fb95070861668e074958d055a053acd0c32106e9667e3a787230f2165865238cb914894a0694096a296e32ddc2359961170e0d8c5b84187807e59ec1e28186907f036441f599d8cbe5b2ca95d52b0d01665631c863f146d663e5398a2914e2297cbd28a42a3bb4774cc0c33b066e28fab34d1e127aa0ca2a78c3f729e259a4219596d819e4e5a58fc33f163d5cc6cb69730b2f74bb4ace594d8ad264d62508556ad9301bc0a596c9028d6466627833317d52c6658c88c6b20b456c2078ebaa61728bc19b8a8a9c6b4c2c71a58c39cd638bc72199871ccd5fde9f2814a8da71b4cc8c5581859e5602bbbc3db074a117ab37c06f1cfe5ddc0a4538786960d549c35619a72e117aad4c1850375547632b82270c69516e5388a290672297aa09c3f72de94ed632e866114a54d06c9a930b81864c2a371d3d70dc5480e32b8240a26307ec11f4f139e26630a1a3c34729aa08fa85dd117217602e479a4cc581723312889c30105a942ae017802d21554386ad482b7031209da85dd0e1222d3b5e80881531dad3e4e0a98eca9e2f130470f4f0980a20134298426188a209824ffc3e7092526e6a2d88b087bf3c5c78490bb22150bbe3bd999505dd0eee8df8e0a85df65ec3bf877b29fa09ec3bb867507be19ec09795a1097e12ec8988531329a5b1c4ff83cd276a26e4abd941308ba59bc319862b07760bbc8898f9329ae480a7c9c37107120e34c1b8ec72c324084c828f9293731dec3bf812f0a62014425d89ff04f653f4b63994d22621304cbd87770cea0f7c39c85070ad61dbc3b493412ce65474bfb9981137265a2bfbce291c3d580e25098a2a407262c4c1897f11762632898c4bb13fe12c4260812f0cea03a490f9131267a5c7c93c8149055a4a4c03a920330f2117a9a0d97f08be580c0bc52afa7ca65a2898c9ff02951daeb8f933d02924a4c89843bba55e19d4bfb80b10ed6008400f80790376504c1dd845aa22719d439c9341118e02c430f8021282661e488957f78ee21afc39c92af2fee18844635979a20a663c81e49ff894227fa7c9cef321063e4ccbc816caaf759cc33a8461268655eaccdd72f24f143867d8913b21c23cd4cccc11b330d424e3109092b32f0ab4b8b551d897e665aa6bd4d72a3a3adc0a98ff2aa3b0554a8e5997886666562d987bab32700cc7d552cf94560a0452244398c3618ac21c527ba4f64b3ccaf5991a0f645940ac8ecab31f0564750598d9c1e441250dc62d143542ee12a90bab317151c2b4598983f62302609c6f10de61bbc609598785be3312cc2d6c31fe5660e1bc87709dcf00cc773597d806e00cc7ad59798fba3eb43d25713a17e3dc43d25619a0ce3f247b0904d05ba5c4a1efc4bb07bd256e4ad966497fb0ccc1a08bfca9fb0174a7e5603adb665a270fc179059265a21efc77f0cea387cb01877b025e1eec29883df282611741fb9696ac07387c33a8739025e1dec13d87bb0a620f7ca09845d0c3e18acb01940d051a231ab01c6751c3e04bc3bd8531282618ac30f87bb07be11749da805d04f61ce41aa8101004606fcad888c6aa3b056473154d7a0b239cc0ab8fc8811f023c919537d938a282419a89dca22719d4a8e987e9c3f19d433d877b29ae444c30d862b008e387c1d587bb26f9444e3b7997b0cea1ce4a8b960307ee195c31a822704420e6409990d72226117ab01c27b2c32026c201967508be08e4118960321ad535e3bd94d707ee1eeccb354d78eee1dec2c187690ede65ec39c84c1025e14c402e94d732f20e24cbe54d7825e435cca6867b2c3209ec2b5838d051a4e84a6b80b1003a0404b7899818a0e26e40bc996b135e462a4dcc9b92c7a35e2a6bd97f2a0e535c121597d87320d549a399689e2f3c5c78449b9b2fa26e2cbfce1f142165f64be846b130526e64c0898312fa26e44c64ef1849a0944778597b8b6e1dec0985979847665bca6b597780de4812cbac1d52e7d3f1630d862d048539be73781571f8965ce316823cb2e308841188634b2df186c3168240a9af04bc91894d702f165b600b8146b2d7420c76b815922e1503630f940cb02f1864c0b53f184464fc2cb4c12f270960dea7f8677306d659e32b8436b2cb06040d25127a24e19bacb1d29308bd65865b3846b16d1449e27494fe9f173e2c89382e52181582e11b960aaf6f187cbdb4b55945a0cd451f4b1f96aa0cd458f595f80524a6c1d4594d8e4e1a12c9dc58f22dd0bbe31d863f05dd649631d95630dba) (ReplayFast.packedGroup 6 0x7040c5549fa9f21f62847ceab1ca60b7c7474e839d063a7c10b908ea30744ac86882df1f353a0e10a82111d053c568c180c3016e3c528c1d03b01723bea891d1830b1a419a876cfbb05ca43aa77ccef9148d2f1e58188f1178d41d608d8f5e994b2d6c3b14a23a7f261dcb768306934f427ca7d4553a24645248768f3f330e3ef2246c553254a46c439d986f0aa646c424692a5233e04d4ba189a73322288c2c890752b423d8408e8033332239cc06083d90cf632949e5c69932d53296739802b073265e4ac08215194a407a83ad1b12e8619ac83a9732944762d40ac907e934f154c8d8848d14464a948cf8785134e2632511c36d052a507c4e8d2170731269e3c5813512ea4f2c4d389f91446274428586e9316a41fc9dd8215293e1a5434c83db27b94f2e6e2856b0f16199c4be897f13161bdc9e5448d8aa64fec221878b090e120c335848ca3bb080c1b695f6891b1a4c8d884a1028661a4246958898775b4cace4b1fb1a2082c0c482d4960b0bfc17e8488941f0f8c1ee83a893b31924ce645538942154c32791d713b25f34506c0e91cfd27861a18b0493b311fc2a9c55313c237142a799f50e7619ac4ec82950d2a283a4ecd9f513c230ec3358dc50ad61e144ec919f141a5d84c5b4a0d8cd61e2c39d835f23ba4eec37480e9141a2c7cc1051ddaf0a19accf7953a93b367d425098050cd61e2c3c2873b13b203a4c1090758d1e65aa507d6eb0c6a283cc104c3baf0a19ac6e2854f026a15ac3c584a10f0a1cec51093bb2da21ba4074812d30420e641af8c3b233e2c7c5064c3b9b8a15ac8ee907494430edc1ed80572c31278634e855333ea4fec61d866d2b8127664f089d91441570639d80e90d26608261dd9fd0dd24eec1f180ff0a9e1cec335848718765702cfec54f0e7619ac90b95c187321a4c89895c12dd6283acfdd18322fa164483359f9a6022a6a58fc63728c22c7c53754618daa5182cfbc3c532bd2d7e3768b5f0e29089639d85511b8a189c11294eab3eb194439d866b3372154acf9ccb715e154eea9d95d10d3d595eb2b806f265567c65a28b3d165e34e459351e78cbe479c2a055c18cd6486a70bd1b30c9a555c30f861932fe570470b4bb18e6a2ec2451c65f114558b6b16968ab3df03a41ed94dd028e574403a9506b3db10042aa586fb0de5b841d994c6b3d71b849dd4c458c8e311297bd9b325ee3d82cf4d7b905a9679e139820ab3cb45ac82c858d22dd467e8b590590b2245926e2cdc5233e16342c7919a9b8b41fc840858b20f5123690a92291b8a4f940eb98750e191226246848900bd467e8cf85912349154e25097a90aa50896112940cb37303a4c1052b58e764ad25e9c0b717a562d6768974320154c1e3458418984f309c6274df78c8e37da898c68b22614a563289294996f62d454d4bcb95922a6c5e58a8698b32efc9838c58996735ec0a98cea989715a425b925098770bf402f4ba7987603946004a25995e312c0728c2493b32764512481d98a22fb46148cb3103a2e9a613cc27196d3cce6278c51152a2fe4b1b8c4a9c73039453e4e339416275c07289dc9817302c12682511c65302ecdc8e38970f2e1c6058c408583237c402819305813cc679883cf1e6544c63498634858f0adc1639130b3c75edc11f81ff32bd677e32499deb3c30fac1f3869eb3bf07bc96e59ddb3ba40f405f8e72b3bb030c05e8ea0a0434084acf90beb3b7011c1e78e0a8453188c30d85c5045263ac34f59d98be2516240ec2ed1039309e0728c26b3af00e401f845cb3ab0ad418c9440b3a74a4c23059d186321b423f3c7e7061a07bc51359cf952e0d9452a501ba03640d2639c74718e61d12bbec66b2efa116abf7c64f2fdd2f0e15582a91785362e1288d8a911b22345d259cd8c8228dac23c01f308d672e2b78ac4ad7b011c1d5882b1b0238646778d572d7a34d2ce4d73f04f965d633b820332ea09f295dc63b25755b5631d96d52a49671e32f865d15d167161b08a94b3874b5c54056a999720d9c523462f8c3a18bc21a568987925aa2163c2c72d113e067c08e48b35b4a4cbce51278a4a449c33d8755333f637c3c8587f823205a2a5cc0e12bdd518e1fb987e92632514c50893099631b24a31488d996e313c5f5888d1961449e89385250b8219ec2fb8e28a24f4744c6f91270a4a52e2893d8df071e449c292867b0f22667c39b8359069a052c70f84eb09de1174cd396731dad669e4c5898f12f603944bc5127a24e14941bc96a5297319ec2fb870b0f22667c39b8e1ea24f149433d8379224e5a943c8512788ce0de4a5c85071316669c3bb9127131a5e444c359a79306263cce086ed23d24adaa5cc527071e0d641ab834d0296040400e94b91daf3b5c841561d8d9a5872004c0c1001111de2c88476b03b1aecc0e597f8dca66b2a03d407334d52c632094b08a3f048428f451d87a6147265cc361197137e603e8df8accf18fcb33439183920e425dec07717795e2ecbf87ceabab15f4bc54a1b8c46286a84ac1d12129217606195d4895316cc42e425b8072096a1ffc3ff095125463308950ae3b0834b8e538d806a4e327d7c1f91f5d572e31e95ca904b1b5c41254758dba51d2be0c65d2f815f5638597d4af4f1ba4bd34be38e7a2f8ace0c981131e15bc4c15019a032084c7354ce982a633a2cc9d44302955476b3a951c932f)))) (q (q (ReplayFast.packedGroup 6 0x2f049cb4bebaba25f8c5e0c02700aa068a596d411013527ce4e2833f1339266e5a38a09067a2faa28cc14321fe014c02a97430e7601bc8d696d1034e4f341d9842d298e00a4910953a87c7014c90f43a595222b5c56a8a352f4a293a110c3a504420cfc98c43a597d62f3c19c8b0a84432d1c1988c4e811f0884047878318e267946e283a507c6535c5b889f3234a284c4cd8215178214648d543e39c2e37121d2cc711b8a679404787850442389c5b883a51c6203a48d9955714265e5c30f862107c62cb2718d9e5210205648d28dc50f0a1e0caab8a1323665e5c4cd861f0c4203a41f1c21507c62f021d2cdc50f0a0e921f1c38329f6269c19283dd02a247ba1d2c3e32aae46cc24983db074a1864a4e4e2798e2371470b808e9c3b20c43e04e1385ba0012688c11d1a210006a7c80010f321ef400194a691cf035447385e89337268c285899a9a23048c7a94bfd805e00b480e4bd99e2a40ec77d904b1ebe66648154b05823e04647c743879d0642847189102811f5684047422597fa3ce2047c08f04420e1c63883830726089466099b51f76451c16e8978935f26bc70948e7a7aa10621c3c08f044231c4cf288e7044a3304cda8bc1201e42047dd898f06160e1c4bd83672b0a25d2473cc71011e08841bf8bc1198266d484091a51f76451c4bf88e7018614240e8967093bf66a46bd49af8b223872053cd771a225fba047d2a3044231c4cf28dc528fa277c20480a7044a2c14ac4879116e2023c0ac8cc12101023e97b870f13e63eec84091a51c4e451c05e82dd3356023c98481cf0396083426d91ab216243ac8cc83e90e3253244d7959e960b485c58290a2814f029ccf249df844231c46e2947d33ca277c053cb711b8a03a41bf838317b24bdccee8bc12ca233040a494cd21023cf403e913102b2029c4c449df9cfe56241cc93f913be1e4273fd21721460bf4241c483090e48a2638c2210b0d310633d879097fb3cd42c88efc9783448488e858d20792dc676a8ed10b1a39ca047c0bd011d2d6636084ca941f0d948f549df8dc25e6c8f991d4893b1274b5147af89424b14c02448da4661ebcb1d4221ae4a0884246837f07f21b9c90b49b98f06669a4d0c2c30475123624682210f221ae61809216844b448c8c44221891a08843c182250d720e644d081430dce5b9428a931493430fe4110474b9342277a35cc6b906da0fe235ccdc50a9a153c3c183750642108639d955723661b949dd88972b3a18641ed870d272e28840298a1d004e487cc7685e687f3555c8d986e533de4eea112c22504420e64246840107f205140a19599005212b4507955729f5089624684010442108411284010bf20c84200844725b2194c3a58291a7f24eec148921f2fc6009ccdb82d4844b647c32a86b924460e0c2238224884308841fcd7850523555c37295d1277508861fc8421073237142a7848d0f22088414881450286566401489b92de25d14370921f25ce48bc314845e8e431c844ba49b9a71659548d686588e4362ec4c74291891a08841fc8dc5233e1e44210839933f615343908293052219e4bc2873b0dc203a40a3982100ea1964a83939b28225a044dc4721adda657457b442187f21cec24687911b8a1534c34848d04420fe41c1873b06ea1e4433c86e101d239fc0a3982100f601d432c950704ee53c42f0920b0e590fe6200936d0e4212341108b59088615341fc842096cb5ccc57743f9828a050cb2a959907f21962210c7210732123422387910e7667ac074979b084260825acc7910732036cb7482a32e8a5ee40ed8b4f85aa487a1fcc02908420fe2390c40126da1234390836d0f225e14223873b33d603a4ae8842124351c86246840104424db41ba81430f221cec223921b0cb21084cf544af969e2ff45e0836516b1088624684af2d9237142a799fb233e1e441cc828d052e0a6c39d92a318e21c8432b9967086208841f2922125f11c863c887210e761c64169854d2cde4e5c2a794cf16ca05149ed959929b600a4887845f240e0f14ad94b65ab822d944d7999116e211ac65a9835188131c6cfd919f07320a3414b827f2f72514c6389967045667a45b24c71b3f657046e2856b16ca31c4374872d0e065864b6956c9891a12bcb64936f091a12bcb6483fb0e7662da5e0cbfd178162de32b844724ce66e2b64c79107325e6ccf544af891a12bcc5b8dc50e7654542a6879133425b22c5bc48d095e1e441c18dc50a9a62dc39d998704760b2cb645987891a12bc3c88dc50a9a03a439d98691cfd62de074810133d65b9402c8053076e533cc5ac0272a5961a619096c9a62a59be39087190da154b60d1823aa8cf09040fc83748da70cec1a08a5e895f1b4c1c1848d0f22195c1fd94670a9a12bc5c48bfb07d20354b64966f2e5219c4a9654678e761b4c32b83fb0aa2111cc34951506e936a66d498aca6830354a6746d3b16a123420093f90e7612849b686e133d61124a33979b2b9a57449a0823b29ba0db436994d50e32154e97b8552b16b12343c84a1d80ae2872c37d6cb0eb92d965e38b6518b20cd454e4b65b3f25aa419a8b64ae672a0c1b18a96ada707045c3846b2da55bb6cfc8af72d520ce45b2ccbb16c95b4e7c68a88ac336674afbc46b30695706ce78aeeab3b46cc37293bb07b6541aac0c5911cc94c5698a9082a9b71c840ef94daaa77) (q (ReplayFast.packedGroup 6 0x10de245864f086d47ae5ed833d167147563398278a3930a6cc9345e583761792060c0c127fd086e31f828103d6086a60bc6ad30f52c4637686f9182d17d69808c588be70ccc19b8b10877f19c41df85f32f7506de0db85f52ead458636a87128c231b5437882a90c2250728aec6ed18553e5e8b0915d09b23e5a8d6c8dd0f3651ca8d5c3630df20aac19d915ea3331b544a3474191ba1e6c3a0461191964aac468872f092e18428afd5472cd6640a7d5c4d909aa3eaa85ed1ed255642f489ac13b2d325e82891c13b0a76181c29e511da23a559a42dd82d10b6599a268d7ab05ae1342890d3cf27b24f9288ed54b2f5514ee3a188cb255604ec29e853b0c2a1ac496e50d790b619f285ecb9511723072850c6ff18d11cd636e8bf48947128c9fe46138e6a184a840c3591425418e24b987a979b1afc5e6505fa66a62743a150598dba505280ec67724753e4e050809911ce543c20d864f00e610c27c7c6d52ae251ca79ec12f33c214c2403d453100e4f6ca6c4f39aa0e3c5609790d69df741ec741cf93200d33a66748d789cff1cf49574d51ab923c5a674cce91aa139e61a994889cdb0744a1f4e3386a6647a617c6030e8d283e61791c9141d379697188d72a49367e9659614995f44d46578fa89aff4dbca67809b00e664d2657c2df21b532b605c999884ab094412a90bc993348fc0554c81b20a45a23a4c55f0e9131f6949995e893b157c24e4c7b8db64f02638cc9902763142313c32d06b90fee39d861f0c4e0fecbb34c6b89b213547ad4c6780c6367a467c02b03a208544674c4f842a4e32626cac9151e0cd45324c03808e0eac6bf4555aaf215525f4d96f21ee08ea5e6c6b70d9a1b2c44b4bc383a244ba5d8d585284510e602383ab08712d560fc95c2919f031c467846b25112d1635b86bf0e592cbe0e8964696170604bbc406780ce23d2510c61f0c4e1a7a505c29128b5233e06381d1119d27ee1f2937093eb0f648d049f387a645e24f8c24d0392571a4ebc4271ae6543a34dc2952de1036e06d869b2d1526eec0b83ae93431884314869e8a2f64b4736905f1eae411483190290a2e00ac06093028a2f40a40e59044887700ac73a44218e761004cc4929487f30b7423a429196aa0cc419f8a9a811f0dec034c0690522023c3a48e86811f023c148806907f21d241cf87852aae10eccda87850f062b4c1cf9557142667c409a916f15a260ac32f88e111ba5504941842087f31e0c56987852aae1d241fc99b5141610ee4fa8a0713ce34e44fd43f99c660fe48b7442198f6325421d8c64852310841488e86884301a40478517084201a4047908113424dbc4eb49a1a10226844dd89d7a2de51f44eb49bb81d245bc0a2972f005226ecba189d79daa05644c149bb833655d4851834e934342048b7899b03fa487c02994cf1daa1464c26815912ea281c5048a0b13ea279c4e289d706ce18f437b98089337266c58589f2908707f4c26451986da0a349e689a10731108603484210a325a447434519811e10840348517b36a260a210c29102950fe6840815901d25e7c76a429180d24fea054c0e92e6101a6047806907f202a42c387830f0a153c2a68a130a2e1ba44f882ad283e1b9c1bf82910841145e5098143028a15341cf878315a61e142b5955723661b949dd85192dca18dc1ed921f00b2014c9fc81a70c02541c058836d0a2e1504cb58a028a2f210c5a243f9811e01a43c18ad30f0a15ac50983f9093a555c8d986e50a2e18dc5108c5119322d244dd8a0a94431bb4cf88a21305623749418a25192a31ec9918c64944b237c43088e1264a326c367988a9443281c6268c9713770cdc3f9c13b1fe5145e509878315a61e14aab91b30dca18dc3f98c511932282c09d85168fe71fcc04094d71c651fce39886ed0fe6197cc1588e111be2374992886b10c24a0c5128c030b7a1b5cb86988b0cfa125420588b50a722f0c5e647f3989a31f464b8be9168a32b4a368497066207bc5d887f304390fe603483f90b0d210e5038be91cf2319a2a0c6d70cbe60ac57c88e105d621aca9983988a2f32046288c9917da31ac65786f1092e0fc45d888710a8110ee24b89ba815346c42c34069af524a8c047843b00d21154b398449015245ac82c8f9d22ca3adc8af83d9018a136c28b89f5165e21a404388428153260c5108ad480d34a8c21d808f15ae2b544c18ab1146a1cc41a1916b20b237947ce8f25024202dc26d816d22be1f6422187b922ca5a7405480a508ee01a4a244b0b93360d041a18b0a94430d0c51a44d398e2134c1a1833b1639134e5a38337189d10ee26996510b0e545c2a7845908aa01d40479861254a260c51093db283e05bc058823b00ae0154a6a843b32d5288603a83e314420a3405844d3a546023c2b585871d064a9426993db06be2b5c56a8a7d15a22b3436d93be89a7161c9528efb22d637947ce8e7f15ae2b544c18ab114ce2b4437c84d30c7631a277dcad513060d045334e83826a023c93a8ad715aa260cc898a909c634df471899189cff45ac82c812120b23e7479280b7293e05b2718d37d06760d045e74e2785460e62601cc3d18d603946014e17ae8a0e62638ca092d7e26725f5c69507312f061c982d4944307f495a81430476605c5fd926724722f04510836d16492f06cf5879083c30e640f0830694430f6c5f5845f1442) (ReplayFast.packedGroup 6 0x5fbc1d792f8a09b1e44335849f1f2a1a5c823850108aa0ef41e4839906ea17f40ec987d0715411e33586bd0d7e13d4a8b90c532553e566cf866b2fde028404d8651075e007c00e80712bca110ca2086bd0a013e2e9ac832c9e1f23c47874f6dad8e13fa76fcb25256139061ed86c30a0138b62608e7e82cf059c0b297d68acb159432997829ac307f49ea4c519eda3e2c7ca82df21992d1e26280e91bf210d25a1c1c103860164b6b41b38392093c1c881b30fd61ffa4b5d63712d52c5e51b8b1716922d1cb1b8b4281073144041821311ea3b7a628ce2d00ce39025b4cb7715a62da446591b5217a51ac6284cf599ea358281ec7370f663f860698fe0a06f127c9d350358a020f6c2654f6d9f160b7416d8f6ca0471314bec4f439e8605640aa8e409e87390c0ab8f429fe700bc01690ae9fc30114bb34fdf8bbe65227e1d0bb1f86415a7e8c4eb32d13bf681e8efd337e419a792d0c933763e426c5d12d220a3c9475b81d11b153f0ea5082250b223ed48738cad22813bbe7778fec9f8344b47f681571d593e6e34588e69efb4bc49ea92ee9ed33c947f991512122019a61ad2af03a2677482a828b0ffe1f1c61a8f519ec239540a98f4a9cd70e1472fc37929ad215e42b8e5f174511e606184789cbf3bbc0aa905690af44b482681551fd92026404885702b211dc75548579cd63bd48189047042a215a616c6ed0df230b272dcf9b2251309e72d8c271cd5396e0aa81591cb5135e8138f552256135a613c1571f852da65699473184d17d65bb85f50b2d23c61268e5e90ff1cf45b49728895f2dac47884ae90fb09ccc4096728beb21f443f8b6b236a1b542fa48f185da23c274cce991d3b048c08e8f7c9d331e643e181071f113a2e09698ee9bf732f471a8ee10f4a41743ff8e9905160a246fd824f1d16054c7e84d6587ae456a5e2ce9d1fbe054c81c488d978a4f0c4464d5d9fc2054c74f4d15a06e39a481a903120763d447e0902300560b6c0e58d11021122ee8b1938d117533d668a8cf51aca32b46ae484585164a243ff8003108a3da2799cd1102ca2f625b4d5df2c1520765698e31178a2074799915d16d150462c8939a8c4f0de431353c3a78648aa863c03127b141ce0e481d1218d316639e97de96db19ec83992891ac2357c8984a218c9e288421a487f90fe21f43cd91b50e8a17d65b685f518b24a5c5be53d984a24e0a83fc11b20fd4cbe31583faa39365ec1cc5191887a13f28c7c227047218d25c0c4332eba2e04bb8510b93ea469a777cf4b1dde3f8c6568fd680030b740004c2d8dea30b2796d10b1e5a44cc7d38cad21b141fe16e932ea0ab3ff4741d06702a63b0240dd76b25ee206ccfd8c2920aa164474150559f9239cc83b8f6100564152614d00b17f33b440a9907e90372b4c5e282ed162e3074614881b17f14636aab8a1325f1460632a86532e8545661ec83d1232d139e27784e6a25732b477b50579dfa40b47b0904d195a40f27f8c44509f93f56213962127f2579a7b7d5572e853d9e2c5903a979f2f3c1cc98772cd13c0e781912b2339001e01a8033000e3d9c7238f73286a3dba781c3d922b127867ea81531d1d17ce2f98b2113c134460908d1098ab415c7818ff0963b2f14c11833d16392e1e7fc81571d79211e5c38b77108e11ac62a836117710b1e16386d0a2b30f548c8515787a60f5c8c6512b87ae463a791cf23220544a61eb91569dcb00cc0188ee49f370f641ea9158979f0e64c3b8f9b21fd2f165698bed178a03945e74f49a11e054c7fd8fd505ca3d2228bc517321e3d4ec798f52a203460471b8af69f33533c8e497429e4358f46b34ba5a2523e648808ba51e4130d608d8c34a0ab0b740844f9ba7b2514a791d12b1f363c8c65690d09e07054c75a4e6f9d663fbc0a990548c5f300c31792309cbf09447814dfd9bfa39bc0aa81591cbd37f67598fef02a637f29fec7050e4e56cc9038500a7b30b0cb94516d8f6645b2869c04f0051433e0ef819e974b32b48674ba39e4a434c7ce4b69974a2da45d182ed29454e9ead384bb09fd4e6e1ec87a6a71b16342c59054a6fb5664bed532381724e328b6c1fd0caa605ca0686349f3f45b426d8f9e9e1f566c7875319898e4c22022c0d3008a543a984c12b270941ee09596829bfb41ec3aa905489af37f482144cf899e135a8b3c1930c8a087282dc1fd28c931de63b88dc8e2f464c26d8fb08dbf142c38b42c18dbe0b0245dd1670b22416a450d241117622fc30388a0a6071df457551ef831a55d28f5c2812da9184e19986129d03125c2b694389bc71b6438b4ccb9bca22e240dc6ed10352fc637686d51b792c3e5f88343161d30be61784971995278619d89e08c27125c154813b0c25206e19e81ef055204ec40d83129193199c4644c2f985e4ae26efc24f33792f468f791ea8be72c842f98bd096430cf41998341164135a647088dd1d02238a26ac4d509c23e6a309c6132bb12bfe31c8afe99bf35a46a28de302a6164466f84271bbd4c067928f9d225a434e8828cad21a5479e24b91e6a5f3027cb8280a0a55f40f47f181531d413f7635d97d29cb35d540aa81591cb13f6672c8fdd081e3f7a74bce971fb2054c818523fa5065da2914cc9105da3062661c02707952c4637b8b108df71bec3788cc2a41764349d351f38daa492a8f7c34106862c1a245c6d5322d))) (q (ReplayFast.packedGroup 6 0x3661cc812d060d029e2c280a701b62d5c06580d901a213a42758395070a0e5c1c78a110bfe5e5413087910dca4c22130c67b0f0a312c2f98d8b22a1036e2c280da824f2d54acf40db814e4a9ca0280db04c2049cafc84f909ee4bfc0658a1108a517fec0b940d08bd114e39b810f0dca03ca130c0a704c20c46065963084c3029c06d8785072e0e141309633071e4a9cb7394050ad6127c09584af0dca04042ff8025004603ac0df82730e9e59841db83112202446a188cc3508a6211c30a83108e9f1cdc3d99817281a5112130c38f2aad036e0538395070a0e5c1c7879101b6569c13044af8792603a130c66b280a052c24f812b02ea4d4408080cb004608ac2b48fc104c20f240df938f1e5a12bc5d1426187de603c913940d037a17cc5d1422ba4a21314bee40db8f2219ac053839701a257e406d86930d2e579423f8f950d8e5d9a06dc0d12bf24a9ca029047093e419c7ca40a78296029c39b87850eee08acad3849f01b60e4c1c4837f025a535caab84c50ea212ec5118dfd04c21154c0785010d7e52cc74581e103d2114e61a99c708a632042358b1c88a72ab45458a772616553a130c37f0eee1e141c494d70976485407584c52aae1b941c9873701ba37f41309759084613ca130c12d093e569c2668501244e1bac6718e8b03c2211cb91917522f211ac41b40db814e08ac3bb87850e6e036c1bc838d06b21d543a9874f07fe052c957976b03a2569c2b5826108921154779881a87ff13ac6a842618296569c24f84cb04c2110cc0785f71dad09862b5978107b638d40a592af2ed60744ad3881a81b7029c115814b29ae12ec3a8849f2b4e1cdc65880db019a115422c82610d7e140206dccb104fe029caab877704561e140a594d70976127cad3856b07fe119c06d844328b214043758c35338e1a0c45291b5256e29cc5448af32a862b821ffccb10706052c053822b2b4e1ddca6b84c507fe555c3c284bb0e9a1d4424f87370ad637f469f8d25007e114c22683bd0792347492c937301f6286c0148a1509e534960a5980f186a347433c8d2524ea11ac6dacaad1552368654580e514ed347661a909f108e470468e4d3faaae127cad387370f665b3469f84f508a6113427992312fd134fe0a5980f186a211c2fb8d1c9963029c3bb822b0296535c25d8751093e569c39b83991962115428086bf296609b41ba4cb1814e1ddc0a5822b093e1e14a6b84bb2b4e0e641af856b1962119c21f8443301e0dd4a258c35332a36a45398a8915d22bcc5708a4105da26a2658c22b014e1ddc0a5878529ae0e643a687511bfa519c865835f0296555c39b856b1a4a13d422683c90bee108c279923121c232c2211d63d1b0108ae053822b21021b943bb8785231a4be41c58423224e30d2211c49f0996108c1da8601262a49d4b91422b814e1e140a58fd50455349622f83ed062330d4692846b15ae2a4455f831114cd34965568aa114c20c445454c3595d62a0c57780e5152d08ae2b3822b10af485400e88568457159c97c87b3098a12ecad387510eaa1b9424f99b10eee1e1439b8c350706034c81e828d0456026c2298671003a018428085f702021bac781811719c634745b58bc7108e42ac79b907d227e0bcc6514847a4ea57dc4234d1da00241ac0aa915499c72bbc52a8a6d18562a5a61ad2f90732432cbb3805500a604049c2837500461c2c0fc9482814f052c0538c350712338a61ac0a7029630d41c68ce3a9ae15a426292511a1130d605384cd0296338cbb594d706ba569c106999f1cd619ec61a4ce3814e10acccf84c18ad21314928442b8ad20e64262876f19c5029e21583890982029c684c5850f2133ee0a585f311ce413267ac01d2429211690a84c7004603ac36895bd32e5029e21583931b3e211490a812d003a029c42bd8770135029e1fb97ef014e11fc6bb81e5019213241e483ee908b569c24f8569084e5fbc85790470a020ef41e4967c8857215cc6f842a903b052c7e196c31ddd10ae42b835d071a0de43c8842b09d613a440e80c901aa5e2cbca8f16903b148c2938d9f0cd60e341bc805f33b2207434b937110fa594cbc583ef2f2a0fdcc95481d84660e341bc97ef03ce5a5c04d92f1003e070a215c7910cd60d74197849f0856207402a80c901aa4bc41d795a70ad621141e481c119e92116c07982f19e920763c888450d2e569c823849f0a0211541e492f1103933d67e18b68903b0ee495e8fc31039211624f95a71f2910ae3c8867b0cd60d7424f8865083a10ac21397ef012e411cad3835d012e08e4119820d065e13340a58501077211541de83c9257a60e440e8f130bfa3b8479981c511ca547467a8cff16d633eccdf88450a26342267dccfb1a7e52fc68e4cff9b6a33fc6e48da1195a3492472c1111be25aa45408a75263e29ea42bc85709831614291852709d21e446cf92f311ca032406a978b2f2a13047e848e59b3e017c47284bf020235dcaf848e58cd615a420e8427085e5fbc22f81df2ce62394b2948578b0a215a826d19f330901160a58569008a337eb218d8090af052c2b5879110ae1a7434a80d3053a0a5405085f316d2467c66f96251875215e3c895a7093e413402b805500a6032406a9057215e0404011885720cf419c280485782961c2c0df8856a15f0354064805500ae15a420e83ef20cf0f242fe50578cd6) (q (ReplayFast.packedGroup 6 0x12ec2a2956b036a1a1c34798ff0c6906d665e82b722aa44bc7818b6b178e23c417a9382834f002c3c8867b037a569c39d81a700b207140808023036a0d742f9839929ae40cc79084bb0a8a13141638d11034a0dd421c8697226209a40f341b5834e016408080df003a071402a800b0f2219ec0de95a70e76083432881b506f2074cbdb8faf047e5a8c058862d097613142638e35270a32f427a85f103ce1784773822305161ffc3fd87c70f721ff41e692888ffb3cc4cdf94ab13e63fea111cee71c6a444411185618f4a1e643de87c3311a3c4478683f91dc513d639d805909ea4e121e6cd11160a2292111cd11160a40ea0e9c32f00b2040400e81c500aa1e44ad3873b031a088c0ef81d3310202c42b084bb0a8a0f342e0866927e1158696a92b4879b3b8471a87913102083433d888d1e6611341e6804704620f5c9448dc2879b4ad43c841b5a8ce0e620d3c00b0f2219ec0de95a70e7606d41ae85f30732535c8198f210976151426282c71a22069c15b83cd06ea10e489882690c2110e61238cbd1cb610e41378006879b40cc15b8cbd2b4e535c25d82c71a223c843c8867b06ea091c1e6843904de001c1369130800f32f4779828927061ff49828006887338d47729382879b0f342fe8d64868f19ac34f85fd00ae0f849d042b783a2073484b41b5801612843c881bd08720e640da84bb33d906d63c88651056e06d40fc8faf2a22068a0dac791056e4d1c250856133da1cec2a284c5098e19a49a393f1197a194431a81ff0b9e083433d95a7068e169406f92310dd618444d085db1de6206c423907305161ffc3e387eb114a27847a481b5151229d46158a5c914b412c83283f91ebd211e6ae8d1490373dc47798d110e9e206c23b964f22ae4a2240dd90920da4a223a7cef3178a11dc68a46118d2e110cc3a45cd9342176c1f745a582020134cfb8028856f12843c885a533da0adc075934709421cec26386d109eb15fc38642b7a68e1944250873b02020adc0269281098a131c36881a30e1a13d4cf145a5a68e15860fd92b4889b24ac2e6893c887319441bc9466844f06f4005873b044e194c2b097cd08724b1407484473041089e0de800b0e761e4432782272b1a151c0748bcd2f9a1a2cc104227a58a002a0dec00b141a06f4bfd8452837b002c50684530f2211341bc8233044e169430881bd0c5f015402c95e88c23283422982270b824ad20deca0d037a5c922ffc3df1f86293a0deca0d08a61e443288545098a06f402b80d50bfa19ac34f41bd8f222834229969725e2194433d820d2c66569c39d809b0042007c00e8061037a0404770805b022e17f484d857f0cd64a541e5869f2c3e0104ced8b6d2512328c67c45a5941a4b12229d2c525f11136226805500b2040496295f0889b1944b1983990e7611342e0866908a65d9c02981010046068ca75988688a727b41ba444dac660e64962837508471944a2a81f93075029e0538a9881af035cb1843fd9e92412a163cc551ce205640aa8e6084c3412c0a98eaa8473606455442319aea353c0a98ce6831328b45208a2b01ca28f206dc6570902408cbc040a782762b1a022cdab1a5e342c6568dd08017029c2c38fc70eee1df43b4800b071e0e5c02292a7025605d49a881010196009406d85c10796284206dc12b0202501406485f3254e4c6430091708193008ca964045ac66002e05385870efa1ddc064800b07260e3413f80a70b0e1dbc3b687690efa1ddc7e3814b008a535c2b484c52b4e0fdc06d84492fb2195c2f985a518a23e8a06dc14b29ae12cc26284c701b617cc790938524621b4402d804d2e8a4964bcc81890886109450a927a8313117c0c38c8e81b74cac32b83fd270a48c4368822d04865f640268189088631f2022c00b008a59cc1469652808b002c069838d014e161c3b7876d0efa1ddc7e3814b01b602649ea838b003a0a8c080979904fa0114af18cfa81b7036c2e085f719bd036e11880d31f8e5d9c1fb99708017029c2c3877d0eee002c064c2ef15d62adc06d8aec8017029c2c3877701920e2400582612b4e11242c3876f0ed23f1c11c86b70d96011c60183ab10ca132a130d5a7014e161c3bb877d0ed21dbc064838900160d7404582610b823f1c11cc14b04725dac82a8f5105ba29e452e8a87150a29d43088a7a84c33f1c1ae820d058e186c3168261047e577c87c8d0f337e37d2163c14b168608e4bb5905507be66ec522423986ba15a426384b30cae48c4163400b814e161c3bb80c906ba08341c4877d1f8e089c11c800b2d2e594c22484552a2e488412380470bee426c01795a72c1e57b402082612b8e3444b038d7484c317dc6e1400b814e161c3bb80c906ba0e243b7876d0efa022c1ae8239044e3f1c2c3800b0b8248848c79767089a014cb6b9706801717dcad3835d0466002c5a181e6801743e41ae81c1044e3f1c06c8443087e463c02380411c16388c69a8dc31a1e582400540d982963c4c40e85692a1e388c69a8d0f1aae37546fa8d1123b1032605385870ede1da43bb8fc702960e6406494d70ad2131c2629215025a4e1431787d10845032605385870ede1db406c967300da0324b298b5503f247fa06cc0a70b0e1dbc3b48fc701b1036e5368a970c222b1206cc14b0732485400e84a501b201540e281e50716026c1068657108a3bf48b881552021) (ReplayFast.packedGroup 6 0xeea07bc38f024d0236000800b169a002c1b680010d6e1afc365873d062e4cacc7185c1008e0eac0ad836f0a8e05742fb8b310b0e4cf408885c5038600bc09a856b17de0dfc07b8d8116a6238446e8265023e21ac3e995a72b1a418477095e510561e94b24808c82bb49441d1415b8016000439e8385024f57245e640f7994a602c7544001ae720002076c343146d02961fd83a2800302942a3933d01da002c07b812702b600043a89655243e016440397448003002c07680a50a8e049c0ad815d072600020aed6f128f60ad49c54001801603b4052854701ee049c0ad998b2e3e4cf439e87910ed21db4ad380e9243e563426384c5096613d4bd6805b022e1b440c197450a2a091c7818e3b02ba266c1da84171dba41447b28eff20d63e0c000441782b2164476943b5a0fa0564767415d9dca44bc75d8f29214a073ca04415b824e03b44e8412787060294005836f064603b407b873d0f22049c3a894b2824f0dfc2b5800b01da029407b836f0f220e7c1af854706da5c7c2c397fd16b6127c190873d0dca1b44375876511ba1f4c470886b038613cc78284f909ca555c71a884d034a17dc26681352136487c262811727f232f47819713011a049ccca815d2dba38d41da815b1dfe313c81743b582b25044769415db32a0bc2093d74f101102362fb8f0302ba058409399951b4e45a47948c810119049e5d284771e4503de2a3971f24f24cf439e866b0746193cb758029056a03bc07b83fb064a18cc1da869b0efa161c23f9251024e0fba1dac54707321df49288587096e0ed4bf784af2cf90fee39e83232dc10e8e3c2998a85370d041a18a28814b5ce4076800b2b4e487cac6804d07f6105c4e880a50eee5e34aab86e500d25d149d8849f1c824e2a052c00b01da0fec20b89d109ea487c02d80e90f221cd428a88772b1a487cba2938b2f2e0eac12395990eb2013407483091c7665d433783a30052018414d99fb044a0dac70e80a48e6b002c07683fb0f221db420b89d109ea566490f804d00b2016cac680e90a32514cb7881bb2f2e1454bc796a5001656648db996289eb566490f804d00b2016c074844927f2110c223955724f64a2c3c882092e8a4eccce48324882f002c07683fb243e014c026805b2b1a0db49cb876f0f2201a4aab91b30dca4fe430c977727610fee076800b07f64f2c4e843fbab1a487c026877d00d2210c074873d07060db419183fb082e6642261c6870d1e486a20bc0e907f6487c02993971c6a127c33d811700b2016cac692172b4e19acb70857f095e486c93c971f16861a3c0cf902122163b841db8cbd1f864c821fdc68b0d26486a076c38f01d9049e26184f281db002c1a680ed024e0fec26384b333261da43c843fba43e016409380e9029251ec90b95a72e3e03b40058317063a0d34197873d071a1e443b682792dd606ec31b8f2d07be291452c8a4333760f36153947483c32b4c5278ad52c2e28d20dec425082e3162093c0ed00160d340f040ed8cf6002c18e834d06960cbc09a873d0ad603a490f92172b1a0164093971f0cd651ec0a4819f00c201f4b75864f331606f41c6913101da4244a5083fb11ea08920decabf15462b5439a8a66824f002c18e873d0a9e0e343be913101da151c0da83cd1de6487c08b80532b1a485cad3867b00160c5c1a6834b065e15ac8859021037a4e5c22a8247312a19b459289970afe049c27a94a1270600b40158e8489eb4c847228962837b477498a8ad3149e2a8c56a81bd15ad0fee005831723150f36779921f022e563490b95a700160c5c1a5917d079a115484d8fb1233644ec7099192879b45f4779867b1f62466c7658f352042445c01989f500564f6214dcad514ce28d46cc8acc83cb10fc89841d7816215fc13d41bd8cce3112076c6870d1e316206bd04505be40a2064c01f002e00740ff94408017002c07681bd093a002c06480ed037a07940f080d703ae114c16386990d3a0a543be87850be639bccc792c509ea2b545488a4f154637dc56b41e581920a7400580ed037a12740f041d78976075ca6b829b0f5d06f6076800b243e5634bc2935d0a9a016c0f2955703790796064800b0e7603a4ac6935d179a07843468695304107862c1879083af12eca6b92d507f65a8a076c38d0193002c07680c9242e4b1442b40c981da002c39d83950712485c90a812d29ae157c26381d70ed24e14064963d03ca36020ebc0ed242e0e541c494d709760b1c0058545242a0074011855f025a0dfc39d879103c20c1c74585f303ae45547909275079a39bc27ac59120b90f3622499e722610bd68a6847720a5032606493850be63c82076c00b0b0603b215bd07d1d9e054c804428b8ede0e62113c3cf07ae38120f3d5570f21074e0e6908680c723d403380631cc106d632797cc8187030cae340ed81da03a40a3807b00161cecac68547179a487c026805b0a9a5e14b9c82270afe01a40da8791037b1b949d741b58f0a4ad41ae41a79a222c1483a904a81db03b400581a70eaa5c920d3c0ed093a002a076c7910cf606f400581a7071e50141c2812b2c62040406580c90be6598407681b5098a3da20dad40502561e441c7810126a258c405980cb0192598402592a70e7606d4977866d04e656ac31689a1202e5bec98c41b58be603b43c8867b1ed2008c00e820b2b4e3b94076867b0e76)))))) (q (q (q (q (ReplayFast.packedGroup 6 0xd2c97c436980160d2c0f080010e7a545c1c7879107120de41c68f9b0b920da432792c90cd63f94b7083f72a3a0f948d780550b0e5a242fe43698b9263a48ee80a1013e0154029801d00e615540dd810f0b0e17fc27483ee84a71b0cc0e42238e7a5d4c9a081fd08310786000806f00161cf40f0940501a260948838d610696088c1b4854727ee543cb8f82b504a6495a1b4c34b323e0e147ee425383460e048ff4223801600040f091070696609432b80d11ac222b4026806f04460dbc9f380f525ca1db483742238f22002c00081e101a23584c29982483c3000400581e1069a3dbc00082230a8e51f2111c1e12f1a002a0f0c00100161cf4a8b81e10f220dbc3b682232de643fc92e805500a661dc96d839904a65a9439e9743063a543c87f95172de64974ba9827b0bfd094e0dd85832731088e1a593e71f3203d4046926683c3000400581e104465d0cb7990ff30ee0fec1cc42238002002c39e81fd0446662c335950e8447002c0008651053a07845e795a706fe002c39e800103fa088c3be86510496545c8ee957529aa0a740f0836909d61c2c12943698002002c39e9575053a07f4111866b0ca20ebc90d80232b2e0b4a129cfc314fa2b545338253149e2b3c0d783412181088e983934083c3002c000873d063a0d2cb70974281070784568400181061b34000800b0c5a5592041c00100161cf420b808306d20e3c041c0010016105c8f080830e7a088c95983270d761b0c15a9385242a385a111c0010016105cc7480830e7a0d343c88769071a0e243b683cd04065db492e82750d760ad49c28059037e114411184f52ed5088e1e6808300160d343c8838d082e1db492e873d0ed20004bb686bb270a1144c7495a7040609d402c81bf022e0ad41238f170eb2088c1b584f5898a49642d244d78b223af40a98ff888b341947fd81531d7d0dae1c68309255e0744224905533ba3d4477d8c2906d60b741ec883112221e8a1e6c0830002002c20b91e1065e0d343c88389079a1da439e838d31d2116474b808300160d343c883890002105cc74873d0ed24784197838d079a1164bb598910c7612cc26386d1054a51d4514828114851166ad3845908f601640dd815b148a2a1454392cf0cc22c4a0adc15b05ba0b6c7238f4502a63d3a0adc15b05be3a3481481531fa511ee263938488b34abc82a8f5105ba4b3a1e6caed150628ec536974f0c920f3220bc3850016020c1b7836d06be000439e856b06f25434a6b95a709760b1c3c8838306fe1d343a8839f109a0c5c20b81a52e9e094ccca8da907b211ac2c88c370902031c23d8459118e287482e8fcb02ae39d2240ce59206511ee68884d731863d0c732802b1dda5bf4a694417968606ec02c93850abe1c2c2c3426184c23faa041c77d01050ffe542850b14f1094e1298a7c87773d247af82dd20c9094e56982ed14cd020e005800101061cf4129838506d30c9c35d86c32611094e3c280830002535c1298319a39a1302129c0830002535c25d82c72b4e1e1400592b3108654342b585870a8a094cac8984f098a48542d28b4301ee0c6462881d284a7020c00094d709760b1c3c2800b2566210c2b5835f06fe0c5c07b82530633266c5e8850b161e0d045784317984e3a92171c11b02463d7a125d27d0b0d088e489890d05da24e20adcf571c9e054c7a340f781ee1bcc37c8af281ef2a143768a888107569c1c4838d06f2002c1a6834b071e0cbc33d80010e7a0c242b58083099a473426092af07fe5dac0e8905525ee3d44cee82dd20fe042c3e5880310620a241b482470dda088a041d5a70002002c1bc98e907120e341a6834b071e0cbc33d873d0b0e100404186210c9e1a4c347832d0d761b0c15a981d249a4e142628059009a045c07b925923ba115463e40f78002002cc7481a5197a3c0c84d81bb2cf6092c00380f702ba0934744902502a63f3a07bc15b01ed092e7798bc50496115477092f50ac23e040708fd884973dc468a94bd108d056e65e8ef30ad6001c125815b04465b2c37d4223824e074c176836714e503de2b582532d96304c57940838b0e100433595a70002002c1bc98e907120e341a6834b071e0cbc33d873d0ad64ac431a820906325a8c25d8543062e057407b89a11fca112422184c7098a1b4484d86eb0e1a6594226812703a6169406f8223076a0eec04182e3081a2c0cc1a83670c9651d452c440d957a142c56b43bb9482289c5148a2f147e255c4a343b580c63c7a07bc4bb2b4e19ec34b90cf275a131c7f486d10dd61c342ed84c501ee40c423b90f481ef32f47b88fe901ee074c1fe881b297a406218bc58700160004200866b0e7a18d4b51854306324ac41a6834b062e0cbc2b584c70da21bac09381d305da2c0c53943178b0e002c00084010cd61cf431a96a30a860c64958834d06960cbc2b58316874717343864317898e1b443758253824e074c1768a2914d229cc53886450dae50f20e9ca4515122a1c4648a2a8307406c944415d9d4e3f9a0adc15b04a62a7c5188abb15661034531415b929e4e0a093ca5715e628f44648af081ef07240e9408d80fa153c0a4400180160004366862d011a0c941c7808d00021b34316800b064a0d3439e80f73316300c2248547008e0eac928838d0b8217dc1c4909b267a38d42048443090211ec0938059243d049e023805f022e) (ReplayFast.packedGroup 6 0x3c0c01882510f4a40443de965a84c30004b8a82b90a29019e0da800105a20b341ab80b706f20e3413087390e761e442b4867b1af6354c6e090911be6019c0a98d0d28f233aa130c38d06f206d400082d105920b34031834906ae02dc19784f9096615a425d8545098a0982171c02f005a42ac5fe85912159098600086e90da21da43c891310ad65c5413096730142027c9778057004201841c0844d1e060e941718f130cf61bac8e683ef0796178415b8ee1217e3ccc8798e1b27050b8e78186e9089a15ac36886eb212a0b8c9778127239a0adc0e9818907f641946518f2a84c31da43c89131239a098215bd2ef0831098665e8ef30ed21e4433d824b0d1e3c0c15b83bb02ba3fa474b8459076a11541308477203265f4688928888b330dc2c89144876b0ed46888477218e3bd21ddcef30cf6000415c856b212a0b8c22c83bb08aa3eb4b3282dd1f1259949c18cb506ce2a721ddd2ef07de1bac093870d15ee074c2f083fb0775116622c84d720d50ade49382b724ea057215bcef3212a0b8c99082b689f30e341bc81b500020b441668063016e1ba427c876d0ed2387c15c97150a2a59cc050809f0bd209e44ed85fe8a2b4abcbb590550a9e3d4227cc38d06f206d400082d105920b340318357016e1ba415c879109f2424428a454f8236383c7e48e631f9a084c00845158cf65c542c3866b09e613940f285152ce6541cbe34515a5ee265c957976b20aa677477d851522b2249499045159ea23bec6148e0f0b223f2227cc401036a5a8a27ac29f091106d6000834905921ba40a596510a9a1b443b480e9011a5944000834902964d74506806306ae13d43c89131036913d600083570f225944000834901d2018c374814b011a4d74c30913107de0f6c78a93ba84973f1c12544c9adc215a225ac24b0e1a1864347845520f2179a218c1cb039e42221e6c3d7226d0dae6d991112cc90da61ec9156830b18c427286290c423cf2031c6290c6218840008349016e1ba403198e72ce6239c9ea97c7059228340c284b30da21da402a80570c6600041ab8791134217f42ed954c830b18cc318862108620dac0c287690969061631986290c6251142c34063871a00041a4847b06d2018c318971505a20b241668357016e1ba415c877d0ed2387c36884b32ed64abc0e882e3030a2ef41e6815b05ee205c7a890550066383c53e8a8512221e8c289900a830b18c4b8a82e308f6000437486d109664abc0e8818504e6056c9678a82830b18c400086e90da200f40c284c9040a4a6a264c1850c62000437486d1096627f49d6820b2e0e018425a8443197a420c78180831946089223dc6290c621884cdc445382a63a42228caeb0a162ada1feca8313ca2a5a1b4c76f00c718cc31486310c4200041a48357016e0cbc3748369059a0b2416884b32e2a1b4437584bb06f2018cb6c87910cf60ff401c935d0002112418c80ad13421c342f785f117c10ff65de935d0ad611240c481d302b63e341fe8e9708ee4062217c15b2b59018e1bc80010dd218c41b482c909760d5c25986d10dd65c54166834926ba02dc197856b071a1e44031827303a6056c20b815c80c74d7418c8185007a4d7431980010ad6018c10283a3098a110c07e995e883b0744144923505ed018e375806302ba10660e98417ad5232e454e40638dd6049c33d863307460624ad481d308ce07141fd845900c635742fa43fb8e22103465b96a93019018e22c806305ba3ba21f2c26906e90b8e08f82e2879b112477943698c62000437482b906d20b3416497152ed60dac2c384cd09ca3d4497b8379071a415495782dd265a48721b5c6332d450da631486310c4200041a499b883cf63ac4d040b786aa0002006c0b704a200320f0d25908aa657a005c73b24310006005800103c2170430d86cd0c5a188c1b4832b064a0dacb8b96f321fe5d4c02b80550bfa1a7c3b781e686d7078431686cd00160da4192832b0c4618ac30d80010f66595c3b783830f2221fcbf7436980160d340f0862d0d9a0004005836906de57fc196436986d20784311862d0d9a186c2e0800100162fbc3c8862721fe5d4c02b97c486d30d2c00541e186d60da400081e10717555c97c41e1801607841b583690e7a521ca4481fd06561b0c1c1927708f60164a6c436b86d20d34005436986d60784000800b06d20dbc8f09669079a55521b4c36b03c2002c1b480010f221cf4a8b83e52d0e4be4229838b083a10bc2c3866b07de5a241de85fd1fc21a7a1f2c4bb2b4e1cf40fe86510656092c36186cf0a0200fcb0e43af81a20e14b34433d867a29c21c0c6870d1e59d21b5c36b06d20004005873d06964be425984c70eda1da4ce8950e86d70da4000836b085e109c20e81e100161cf4a8b834b06f21e44c7484530b0e131c1f792cb33aa13ca1b4c36903c200040058381075e0dbcb3483cd80ae012c029809301a261dc8e443af87020784000800b0e7a545c3c896e11b3e19ac23f8d7707ee35848d7845f00aa0a842c383c90992415a1c0c36903c2000400583af06de0e0c1c043afa3c255521c0c00b03c20da400096150e7a1e44335992b01aa415c347905b25f10da60f0800100160da41c783890eda1da41c6836b2b4e1cf4a8b836f24ba0d2c47398e9070201540dd8f170bfd0e0639e836f06964f54cd7841b303a5e5a1b5c00b0002)) (q (ReplayFast.packedGroup 6 0x1a4a6b84bb058e0b3c26280fd1032625c24087850cf615ac2c38545029e060c4d0869f030a56aca8885d503c1061688081270b22399457b906a8307116433d80010f0a01a4001989707321df4167881929ae12ec1638007029e161c2a2870d0dd6131465e80fd090215ac34785db0bba092caa683691ee201dc01c995f0402049c7a1811d03062bdcac08e3683073bcc26b90150305049e17a812703a65aa4206414fa4ea134c17a400788b201a4a6b87850632001a052c33706862a6a003c45900d2535c3c283b508b2000c00083990efa0b14a7480690dd2535c25986d108f600f4241400388b2000403480a506fe000c15697752a1a0cac0f382d480071164034848106fe0c5c0e894d709760b1c688877d014a3bcc26280010dd21e1433d80070596053c4dd8a211e0615a483c873b030a133427983751ee2091c14493830ffe00bc015800308761f1caf78e50830b116400086e90f0a01a4a6b84b3098a12ec05280070596053c51085690e761b444dd907913421df4386866906ea12d413b414f88b201a4a6b8785063201a400080a508b2535c25d84c5000e1a3c16584b306fe1df422c94d700021ba43c2837508563f1c125826d0a8a0e8c368400789020dfc18b81d1058e34443be87850cf60ae416a86c9000e3c0c1ba8cbd1de60b1c240824708724e0c0198f42800f535c343868f0982535c33d85450c6a0dd424081d11de60b1c1238269087210740038f4305be0f5c1ec90dc814b116403494d7098a000407e86e90966029439e82ad2eea507c1b793e52a1a0cacc76863304120dfc23d82d509e60684027995e814b116403494d70f0a130400080a50596116403494d70d261a2c3be84c501fa1ba4259873b0a8a1b44898814f03021cec368870b09e647ec1d4837526be434ca56414f8efa0f9423d40a588b201a41bf831729ae12ec1638d110efa1314000878509660ae440c82d52a4e1b240528501085632f424081d10d2e535c33d8545088a44c41ba8e35048e09a41448ee1029e1ffc9c184d31026144c17d40a588b201a4a6b8785098200041bf845905aa0abc364806929ae131465e952709020c5c0e8869709760b1c688868b0efa03f43c2867b0a8a44c46f784430149053e6b28dfa814b0dd4123826d040a31f471a8ee7014a4e0c284851312cd01a63c2806901bb08accc540a595a625b44b7896912d6256203dc64f01d2053c5a38017091101a60008459014a0984917807b0dd20e641628185283e1df409694e901d2533490293bb27ca0f7c2e489a100d2037496343df80021164a74922f283e56a4184877d0f0a112423d938107be296c5228a533166295c25ed63714a111ee308870c883335ec6f4815919d5098622c80a507321df4000812d058a53a40749651011a11ec0a3913100ea0984977841903af0f7c5228a4714b6039452b40a581d211640529651098665aa034c45900ea51ec0eb857f00d111de78a83ee84c303a40a380750b9211640478f3904c10296052935c88b30e3c022444d8afe5682217c051009e63fa20dc2df18490f1e1e38d630236344a1e3c119023e347a022d715008903660a58083ad86355a022c38d0089018e54185c10b8a070c1fe8d22808b020c022800106920d541ab8063008e0eac315861b05720de41c487910b0a160c0a583c705a2036450d9673086a219428a40d9829617042fb90f901b259ccb5e40d98b8a17040e185f70c4618b4362881d0ad2036460143c78b8a0ae4bc594fd2ce6068425d85148453011c1d586cb26ba5b42041c04500020d5c684844908ce0114000834906aa0d5c03186230c5a17042e2832f0ad60de413c81c30f22160c1c4814b1796020c5a5874711a62354435879d0b2611449da867c82bb1644b0d815319c901160ae800106920d541ab80630d8a15fc0a5804509da13dc5e683192ce65a1c5084045871a018c1bc877d00020d5c0ae857f0692052c1c483550c46186c19782b90ad60114114869f12e22da4112967309821452112c5c12f162392022c6230c5a17042e2844908fe09e443281c3008a36fa0aed5a1071a018c1bc877d0222000458880410b0e19ec1a4835506ae011c01783ab0c4618b430d85c10b8a170c19782b907120f1c96a815d04521a7c5b196af097636945089673046234443a783d7103610bc66b415d8ad61124b438279056e05740e18224878f018c00083490c46186c2e085c3078e1a7cb57986114210f1e03186bf00020d249ae86cb0d9a1b1437487bb112d018e1c78062856309cc01e86e90e1647540dc820526ae603c36882b1078d10660e081bb004612f21fdc6e90b9219ac1fd967509e60f0cb7143fb8cd65584be343bb80164d32130c47b049508960ad81d2836b2b4c5518ad715aa191ca3040b787e24f8a033c2730bc2489a031c0b700020d5c1a48063059a019c0da8225098a09821dac73b0981098639c8791071a0de4197856b1f8e494423f8fe52ce65e5427b92bd19fe03dc15b422580020d5c39c8791071a0de4312861d059a3f1cbf7847f1aee5e04ab084bf2ce613dc1e48279305e17fa0dac06700020b2403183570dd206d425986d10ed25b843c841b5871a0de403381b500020b44166806306ae02dc37497152dc21e443b687691c3e0984b3988e7083609e478999a521224bdc2ff8ff301064af4a5099fb044a) (q (ReplayFast.packedGroup 6 0x340a14cc04707aa0f5c7064277a80a0682031c06304c312ec112c7271c51020e6d88d3d02aa357a031c06304c20e54031c6230b8217142e18063010603a48308225168a1f3c12283e9009e00a446197152bc908c6023802f07ae088c28d42258d72020e04180630f1a1c3c35f862b0d9618b436686b72f8608c467481270eaa15a46018389168a09140e281d9044a11cc03f844509f65682112c04707ae1afc36585c10b8613fc02081852d5e33840ae408380c6188c315808320c256fcadc408380c61b140418b45036a09b45e641b5b26e1afc311862b0d9617042e184ff2d5e116a041c6cd0d6e1b2c03186bf2f861e341bd85750e520e24031878d1c2a18b4366832b0d6e1b2c35f97c30105018e3c686cd00c6026c0da8b45044a0dec114998b1806548412295b504d3077c5a742298d9a17143d9878131d656d45a74225836a2d1403182252a4256d490f834904510896031809b0f1a011c1d5862b0d8a186c21a8bcd03a71d54cc541b58d72018a0c1c1831ae90576023802f0a3604840da409b81d21b149fb8bcc80c75c541348b450136049c9708ce90eaa15ac3c6870f0c5a1b3430d85c10ef61e2c1c6837902222d8c4b8823f065a2d6c031999502ba119caf2867d24d661ba0aec62d0d9a0cb408883c7024e0cbc67482310ad6011c1d5862b0c36170421a85690afe5b2c1d281d302ba145a04dc6c5179a09a45a286cd0b8a026c3d9875531d60b541c5409b813609a45a2878b2b6a64443bd826d0d9a089416a969301fa04fc5084225ab6a64443c686cb0c5a186c2e095df2b4e040400e809923fe54bc0f192c527fa161a04dc62d0d9a09a41bc832d071a0cbc5a2878b32221dec136856b0f1a188c04d83552ce6028413c92c5044a0e9204dc62d0d9a0de4196832f168a1e2cada99110ef604443c685c12b4e040400e8b6312e2026c96288e517965b0c93a91c5152109b6213990084d30dec1348389024d09a63c686bf0c461b2c31686cd0d8a186c3c1989306020e4c3bd838906fe33d4422832b04ea58842f99625074909865a2824b8f1a170495394051821088e09181211ac5082e6be8d5502a633b20f3d9391b5d078631585c50b860514b6f41d79aea06d608e8d12830b00d40198d188307339c0ac8de0829f07340e48d82824f58f47908ccd02ae34da055c37d0649024e028804b092502368c0875680f716440ac908e80d35c54001c77d0005019e5208a39285628aa001c08d0006116400086e900ce1cf415697750656545cb8b86290c664b14473858709e60fba033c003000201ec03380690e6e1cec7e38569084e0a7414f96732f2a0ef407f995a80d3019c0a7800280cf01ec00184590002019c39b86bd0d8e1b2439d8fc70ad2109cbf7809305fa0bfc03494a908aa5f2a034d68900d25e52049c2d50976077c257850100d30ef42fe40678006545c03d84590002019c24f806929d2024c336887d1efa4e3c13c80ab007a55f41588633096e615a049c00300f61164034809300021e14a8b806729d215fc2b484c90c9e5a241a340938d16049a034c00100ce116437487850006545c03d808d0ad60dd4336812703ae48b402581830ad2024ca0995c500d1060e1ba922d00aa015ca8b866d024e3c4c123835f099a1e140c1867b258a027c010801f00c20edc0d0837f070212ec78181b503120b8c05281e117860614afe8d11160a3bda0f0cfdb2116440c8788f7f01c2073c74c41d7ae4207e42a284c8824f0354213992a80cf116400086e90f0a000ca8b807b011a19ec2b585870a8a150c962866b3256035413d83ef03ae0e6407b82c50da20e8c3868067256a062405282b7024e453a0ebd92b01aa0f6c13d80b300aa015ca8b81830cf60d7c1ba82472e42027c010801f040a0f2c13b81a10bbe3c0c1bf81b503120b8c052905d02ca44240c2cbc32705060e01980311dca3b740aa8eda80f70234001845913be01ec0a7c0d3053a4f543358f9280f7023422c89df08b2000404697a901fa000ca8b814f06ea0e64a749929038201ea0a7d7a92a2e1ba4336814f0b92060c916805507f61884a83827709e60f24b9f41838ca24f4c9499720829f19b406a88e72a2a64aa046c0010dd2053c39e82ad00060234272947d0a9a03a49fb806f27625b042e481832de6034c14c8b2c8307000c0a780e927ee01bc00086e9011a1cf415684e527625b042e4938109e651f422c941f280e060c900972b2e860ecc93d94c70315060e0008003029e1ba404684592702507ca0380e927ee01bc39e82ad09ca4ec4b6095170732130c7898552811b03a404693f70e7a545c22c866b1b3e088c23b808e829f2834001407b90fa075a034d6e309e5001e0a594cd245d000e3be8003072611643c2806929ae0c6422c806900021e14a6b800709760b1c0018317312e0a7414a807b29aa056c1ff83a480f7116403480010f0a535c003958909760b1c0018317312e0a7414a829f0cf651dc0ad83ff029d01a60038003053e1164000878500d2060ccc58547098a424c07f922f00f5060e001839308b20004001829d052a001c20c80e917d61a340c182d52ef22c2cacc83ba83075bac15782ad04160eea034c69d0005001e1c1800388b201a4a6b878506321164000800307320b1403486e929ae12cc7e386d108b2000c3be800107321c3433486eb000e) (ReplayFast.packedGroup 6 0x96cad386cd01120adecab8bc08113049cad386cd0b8a022411182d5277a63ac15b40898c5a1b341958127006257d4c49808912be1dfc6e1811107f6265203fcfc52bea088c12d8fc52bea1704018996f104e11cc315862d024e01fcaa882b7846209b60238e19001233ba130c59d04d2167414c858912be388c6ab8e2b2c0a34d2125c59d0ac6092a031d71500c616744af838d04c209a683087ce84c30afcb5e425b84b61f3a031d5b9071a1674c9b80630712167412584090d961afc27f81d703ce0d1c14c8589008e00bc31186cd0d8a17042e186b726ea5abc9ad805d2bc606143cc93ff1aae1f0c6b88d2b1c1a5294a5c424bad2e1f3a119c3390c1500c61308233168a092c018424597ae2f7c1988c4284670e5401842259b7e36ac1278d0a806300c411284bb006108c66ea81cb1b5908a62e089c71392273c41789ca844327044e589c508d638620e3d28902bb084410a8cce80c717141198062813700dc705406385a20692030c6bf0d961b142e286b73266635a018c6c5056e2d140188061013609140318bcc81371b3402c826880c700c415b8b4500c208a483080e90f1a018c02383ab0c56186c04d84351c76662c70a88f7077606341e340618d8a2f3415b8b4500621e3431685c100c20914a9080592c5a487c2ae8379279e052a030c2b70eaa00c483080e904461e340318047075618ac30d809b086a38eccc58e150776279c0ae806082d30994989403186f60adc5a280630c5a1b3430d8031065605a412288f304da07640ef824101120adc3668b45048a077c16a88f32a42119c03185c12b4e1d2caf2999507321dec1af9859022105a631686cd00620cac15b8b4500c6011c1d5862b0c36171416588db07c20884b1281c7086a0e040b498eb05aa0e0c6f882311ae234dcca3840f06162f22118c047075618ac30d84352c360f7c1b4830b042e073caf98b1a82d30e04023829902d235c469b8d6f00ca0e743db4169841a0e0413283a3260a1f6c111816883c70ac4aa88da4838f088415b8b450596236c1f08699322256d40f1803100c61c3c36685c529260b54ad38101008257b400e95cf0132071c6ba82e31ade344c26d8230838f0f7c17a81cf038e366a17ac22301210886165862d0d9a00c419582b704462d143c685c506320f94c7582d50f06088417a43e58f1a0adc018862d0d9a0cac165831900c61ecc7e2818d0777280ca8d8a0886332d1434c827f00c61b342e085c52926280c50289dd140e0b5431c865d138a19fc42a88af133a1ecc50442cb853218b43668031056e088c5a280630c3617141659625063209041c098eb05aa079c1b48d711ac6651c6ac99531abe252446743698532586c8e995a707c90c6601882cb2c4a0adc31686cd06562d142e2831931d60b541c58a0a86330b2c15b803104462d14031862d0c3608f4aef81df05720c6409fc13f1ac607446af413fabbe586c07e813f17a60da218cc20d068e0a6415b8223168a018c3878047005e02446b18d5f05f650fc40a8247258264c401a8d5a81230a64023802f2ce20f94239812500da024490382b125850b2e01882b70f1a018c2e08a03140a1e0c1cc877b14120d7ca47811080630adc5a282230f1a018c023862d0d9a186c2e0832f25c21d540188467048a5484479826d009e0714b1683b5047e102431382cb01fa46fc9aa8449088a3824702858d1add0b2e504899d140a281c324948b0cba558a018c38d006105760e795f280630adc3aa8b4525c2088c3c680630e1e011c31686cd068e079c0ae8627057200c407e8061070200246b88d8f1b9a35346dd87b50fc9018603188f711f20b2c030927080631b3415b862d0eaa057431382b9168a4b840f383470532088c031870f008e00bcb39831906d200c4960881507760a64023802f00624b0a18cc6cd056e18b43aa815d0c4e0ae45a292e103ce0d1c14c82230f1a018c3878047005e23dc960881506320eee17d8d62863323dc14c83ba82bb0d5414c8347056e2d1497081e706321c3c2e085c32b4e10346ba8d130066057426684db2d5e35ba206d5a70532018c023802f2ce20f9669585911a590c661aa8047005e0adc111878d00c623dc96088690b822d1438785c32b4e0eec6ba831908ae1334b5743bb808e00bc98942b7825a58ac1bd83bb2bea0f941c48fc50e5237ac31686cd06561e0c15b43fb8422365a15bc30114150226023802f1bc2350c15b8cdb1b1236c46ce83d7042600d404443ef9f8a2674269993e87cb588400e830124290eee1dd90610b821714ad18cf701d259dcafa878d00c6026c71d83c70e52584a1e3cfc5008e0eac315861b086a1e3403185c50b86279c50188f9133a6554ca580290322085c0308ccd19ce0484165409bab72026c70a88f887770eec394862d0d9a0e2419587832c220f1a1efcd910b22363a1e3c78d1bd60c0471843bb8e5236021dac2651abe02fc66643a3808e376c4df8d4c87035934666436999e634142c88d06868f09946b880c71abd089e1138046863335d4689851d1add0bd602383ab1ace652c66d95fb1a850b8e6ac81c71ab50b2e14c80630e1e011c01787a125f64c1470696a719cd0b167e28047075618ac30d8435329636244f489c10326266215bcd67024237820f3c1e7327207346c341d79b9e075a111c2231a7635d2158c0370062)))) (q (q (ReplayFast.packedGroup 6 0x1b34316807f0082018c00487b3006e0e14192877702220e542af86bf1c5637ac16a9037048901fe02087550f6601fcb4384bb006e00240318089012359046c040899b86360467798671bd501fe25d803700c636040308088806f00dc02040618eaa0106031804102564d4406c804100fe002403186230c561b2c366861b0b8a300c34f85690aae5014b9c8061034202441ca82d480c30d54cb7404180fe0ed40048047005e1afc365862d0d9a1b1430d85c10b8a1adc06c804104820184afa81a120f201740e284bb04465c5427f818526b638acced8c7f0f3220f4aee8e0a80c301fc316861b0082090406c800900c61afc3118d811bd601843b8836f09a612ecb20406180fe18b430d82411b8637ac0ae800900c600c42e084bb2c822c5c569404181b201fc00480630d7e188c36586cd0c36171435b80910d3e12ec3be8389044604fc1688061206e069402c98d5243e676c02097c31d0e082a09fc0630c360364004809109761df41bc807f0c5a08fc6c0813f0692130431586cb0c5a155c83092ef2c820e9209fc00900c6024403f862d0d9a0d7431381e10981036603f800900c600c431586cb0fa2300c2b482690aad01fe031963300c61b3435b86cb00121afcadc97c3097601fc01886230c36385409f869f0f221dc41b780d8827f00240da40e7870a0c9206ec0310d7e188c04dd3f30f21024601886bf0c46660c3c8407f81aa01fa041c031328101fe0048063084e35fc2b4400980120e5c04d809100121b3403f808301ba1ecccab968707260b546f58d97112a264c67740dd8106002403f809b0122039c06e99570976110c0f180dd2c720ae411199db008e00bc1c1828d1b0237546fa994304ca08c44ad40dd84fe1a7409f408380fe00240188063013618b436685c50002039c16a9493024e020c192935c8107092c06e407f8122002402383ab1056020c07384bb04463604ae782312bae584403f413f8d9a0b5444a822881cf0e4c00440838136002403180310d9a000404187b3056d020e03180310002026c00486cd0b8a020c09394931781026e1c6800881230024036c03118350026031809102564d4400487b300c601b43aa80910136186c01886230b8a1a7c1ca8c0301ce00040d288950441039e00487b300c61d5404883950d9a171413b82d48137555ca4040918012018c03680910f0a1eccb4383b5088612ec3aa856b008e00bc3bb8111013603746e18deb1c4637546778e0b1aae1eb441c87b12929037622184bb0d7e1b2c2a3895d0b0d026e01880470b820bacafa8d811b8637ac0ae8a3704ae365c67785c702b22d7c4d1409180c60024036875509763604044c0892c8656e4b254089808e370c70c8e232c221eb409088f72a3101b600480378062588a004c063006e04ac9a8800900da00dc0318083072a0e14311862d280a578c13a85c10b8a070cb178dd4801301b401b806300621f4404184bb006217042fb83950c5a1b3419587d1008e186c2e29633048263ac16a81e70002569c162877d022226540ae83871b763a740048cd280db0e3c01bc4bb03a6018c01886230c36171401b8089029e088c33d869f0886089c0369687076a02440d281a120f20ae40e295890efa026c06e862d0d9a0cac1ba409b9b4a011c01783ab048e4e0cb8a8daf1a420daa048c047005e079c04d8dc3038e37aa036c61b0c461a7c33d8047005e0eac315862d0b820834cb7823d2c4256e4213806d0562108c07380911abe33cc05c8b6c81cf17040e2817f032902461328047005e57ac3d28db11b5e34f467c87dd25a5022601b81d3006218b430d85c105d657d411e8d8101125a1c6e18deb02ba28dc04889a51346267cb8793de812337acb248d808113018c01886230c5a1b3430d869f0f221dbc1928deb2c22134a041c0632b72096a01bc1d300c600c4023802f0d9a17042e285f70fa20a641a38089044600dc04198eb05aa079cad38b6302d2061496199468107088c01885c10bee018ccb799512b7206340ef83bb027e00c42e085fd07c208341a382990bee19ec023802f012258a46af4037806217042fb867b008e00bc36685c500020b54c7581df041a17f4b2283e10106039c01b928903a258fc6b140e79a9635ba044c0310b8217dc3be81110fa20a6433d81d30ad6018c31686cd0c3657d4b3e837f047a0f8419280e704c208ac60183ef0ad20e04b1282bf25ae238444c88b703520224145844d03ad0afe54a899f06722862145c047005e00246b88dbb1c6e57aa130c0310fa2074c031822b024e096e601998a845718b401895f503a61704b3e83e10c3608f43e896731421074e25d806304b600c422c86230c36098434f8443044e0e2411180412d0e0a2c11581d285170ed41118227008e00bc31686cd0c4e0b4404d81e725863602020c3890c36188c34f867b008e00bc1d5862b0c5a08341aa95a721360104af68b6d25125a1468d426180c6096c01884590fa209843be83790c5a1b341968031334d09860318047075618ac30d81d32b7210d212dc03108b2011c1d585c10bee370c6c087ad0712375408f825b1056110cced425b84ca011c01788e92585092e1b7935c82d300c42e089cf139a271c4e489bd0efa58dc088414f85161e42031c5ad0b56018a044c14f1bda361203fc047005e05a2031c5b100c6092c130859d00fe) (q (ReplayFast.packedGroup 6 0x9b60e38ae884d3295494b8a8284cb1ba41568f8a84c30cec29d40078ac6001a12dc86131122b0212bc67533a5092e5618ac500822b1a122ca8d01ca29e211fc34114da29bc5398a5d1606317a118c36714f108ae14d833d147d08a6c428a648447078c57a40218042009c20288c083ef1004bce41f1868607c20fad47328d231e20f8c33b1459001e3c7800680db19440fe806c836b06d456341ed9b8e39720f1c3431481078653d83671499071e36a924b11a22184469886b0c765e44ab397c12f6a5eac01a81c908da07b2003c00715da001c2ac8ac50efe1e340038aeb0daa2a9c577864726d652dc55b849f0af6556c5718a8315d61b545779291318e2b6a003c78d000e26342ac89810ab2262c3bf86d52496232c8da88d112fa263c0f180d92b5e127c2b5955b038d065624d879480831b5492588d110c21cbc32e84d12acd005637781d6800f1e342ac859d0efe001c5648ca903c2127c57a8aab2ab667cc54383090c7a197c49e893f15e22b9ca1585bf14b262cc1b68a7103ea621445e9453118a126c24c8a3f264a213c00a9420800f1dfc3c685590082001c5638acb036a15643bf8acb032a2b1a003c77f0ab22b1c5578acb0daa1bc492588d1119621848da926306be001c0dad8c5151d001e0038a6514f6564c56040418ab21dfc2ce878d0b12010424f81b50daa492c46888cb236a07c4376926303ee556c552984514ed07de24f877f0b3a0654aad86d52496234c427946f07e21bb446591b524c6197c8f688d110c221ac44c863b126206dc5408a752f22559cbe097b52f5604ec357841108da048c4f841958dda1b5492588cb236a498c1af859d0ab2001c0fa9453032a080c9c5832d071a03a40fb8148832b127c0ca41f78cf25d820cac6ed0daa492c46591b524c6234c43587f511a218ecaad819483eb1b0c81b4195832a5ed4c2292ce83e3010455681f503e25c420fac3f11286251436a924b119647b495584cd2aee14f424d849903e22a7419d830503ea07dc3cb88790aed07c636a924b11a22184469889903e2001c5398a892b262b820f8c49f06da296c544982d2ab62ba20dac49f0efe2aa4579955b15ca06d454c813b02ea07c20dac49f1552556c57286f50b7e03641f8863b036a04d429a8223000e29bc6348a84844718ec1af837906da627c44f8a57150a1a940f4951f1f4106d62df865f126e24e4554863b03e20d7c0038a6f24d2482c469849b09324c944279421002a28f48f081b5324507c637a989f24c61a8c91f88dc83db048c9cd401587e2021cba58cbf03e207b400a8414808332a411186d52496234c46587f5236a01045889263296e1b5492588d110c208a4546836314f108a61af8007044f298c53c95931565010695582230daa2af4556849720c655dc54e81350082001c8f08a731482021cc368a5b256605fc544818307123354a794041826a18ec1c1837906da296c544822714e6060c1538040844f5dd40a78a41044b0a04240422395522bcc69c8ab883c32bd432f81e0844303a4a3d400781fa0d240039896843f5c54780420b80121cf49f29384835706ac2e941e79c863d742078f5883c726044be898d12fe263c2b980d883c32b2455d98bd1555075e32e85d083a701d4a1841c792f261144c341b7b1f2611454a417f81425d7c02a817e836b0db4a0f834b1f32047a0caca6b14722a94c368a52830f1004bde4185919a0de4ba3418394e62bcc1768a8882ff5a5c04f80a104e6007c64c417595320d8c5424169b05660445c7415d8dda1c520a7d775332d050620091e505664a1a09fc47d170104ce2b991e6824f675ccd640db81ea4e1a044c2a70111004608c801080ff0cdc03f4097812e036a08fc34b0a310446328961c821b0d2c42141098ce606da06ec21f161503669329367256d028e1568f8481371a94c70409182661caa044c3672fe5020ecb2859480ff21445fb406d8e7a5192031c11d0211011e1e98dca80830d04a3a40378d86061a018c34b2d6100260048e29006e0104018808316ad00c60208009025e38a40048d7904ca00c402383ab0b8265642fb808307d6018c6df867b2cfa4dc40e281df1ba236ac08f807f1aee01b203fc009008e0f3c1ea8e071c2211142788d0b195a34ba036c0091b5600d46df8047005e4a249c1820d327a51e4112406380626512020c6c500122f3201bc78f006217042fb8e29001300dc020800900c301340258174808312ec02087b3001200dc036804b002e026403180608083002401b804100db00c4217803f00761afc36590df1e1233840488964808301b4004801700825884031406d801200c42e0890511fe23ec47e80610daa4f7c37785072ae1018e01b8009006211640938547267901860a08031085e00fc01d810c8083002401c80a2806f188c00480390c5600fc2ce8464801300dc1cb8061008212ec01b80090d7e1b3403187b332ae01b41c9968704460b54715903731aa573c0f199db046236041328047005e1e943ee92c302da16340c1406d806e018c3d9995700c2010425d86cd00da088c16a838b1b02573c1188deb19de0564136406d872600da031c0370012018c01886bf0c4601b434e809a80db018425d80370012018c70a80dd0efa2fbc1c18295053a134c5bb8dd680c30e3401b404180da00de02087b300fe018c2e2827700c2) (ReplayFast.packedGroup 6 0x1566074807523e20522217c42f2e7108862a382208a3316448a1448b8b1e163489c43758502254218ac66121ae60b2182c13b19261aac35486b110ea5c0430a860d307908fe1b186f90d5621d4b8086150c1a208c18a4173950a06bc52b417182e605c402f4223952a04ec4c341f59f6644f416f90e283ab075411f41ed87a2103c41a95dc82d34acc9e6828d06da5d84c8d416395960fc4399839f0f0a2a740a5971115de18f4544944b14b60dd428c888b0cc207cc6a3925480e72bcc520822300e60d241ab8a9d15ea07bc24588cb255647b41828acb1512222409a840100ff352422c993480e7088c520840915e6058ca4099972e86027c54e807303de05a457a848b11964aac8f68305159601fc6a48069326905a60b1878500fd058e57981631482021c111864b073e0ab4a0f8af514b61b540f5874311a623543fa87d52386063416a8161026a0dfcc4b416381ee2a24520808704462a7415581630f0a1e1c5778ad708d60ec4aa9814b03d9058e52081ef010e088c66c8cdd0c962bcc57a86d50e863adc46888cb11aa22d48f6879d092a0c4c09a8dc70ab22b5c3c891cd31462af42b581690a16058a03fcaef1512088c5208409332e5d0c54e879f03de0aac52d817f06be0c3441092e311ae01fc0fa8af480ff12743c38acb00fe2b5a111ca4104460cdc2d2c39f153916661a597288b2b0cfc6ff42198c924dfc3fb82188aef00ec9a44575affa3a1a079c0f30229159696b88ab0ad64ea22aad91f146d153e32e8b128a2306a413f901c8a071bb464d95ae886f0ab464d442d800e16ea215c33b23ea07bcc7a831310ea636212ec28104b90ece1b386f92ff10ebe38286e1093e09ca1bbc5bd0c2d0cd61578502847f5354a3b41698f1601a205dc6dd066a43f4154920c80e30ddc8f8856308fa0fdc3c780712f06659c2198565075602ec3bf878d047e0ebc2b583b302d225d21d9cb9717322e7c99c8b9a82d305a467e8bae82d305a451343afa3e25bdc1d784bf0b750ebe1c7838502e6561c5d88574847f11f42b180712f060ddc2bd8521113a5bdc1c7838502e6561c5d88a4682d30d0c437816914a902ee23e856300e210cc1d585650f1e10245d68bb7086e25544a985890f1a1dfc5dd8bbf0dae1bb4a9e970d0cbe4c946d19763118a0f6414182850e2a048c9ff40718f1e47c423e858908121e343bf8787075e594c215856b0b4e01c45d68953173a25545db8bbf17222eec2a786390cbe60a436b8af90a1e1444470932510d6172c33e867f039e21749ff4071875e0ddc4ba87870efe594c215856b23e21e3c2ba878d0ac611f405d98cd00e2358410383b300962874014842d01fa08fc8b8442d875607f419783492962155205dc3af06ee1e1c3bf9653085616848f885750ac602ecbcb947d2ac902ee1d783770b121e1c3bf9653085616842d391f10f1e15d439e878d0ac611f420483ab085a48842fb80bb19fa2e5a05dd0831e7e46848d38cfd024202ec0b58baf296e2eaa1d7c3770f0e47c42b1847d0af6148409f85bb07560ebc5bc8cfd16f90ebe1c7947d075d10ae2b1847d07ee534423096f7244a1894314842b2eb915d65ba8b7916fa2dfc63d8b728aab27645d78ba9146e2eac5b0865f19a1153e5d68bb71776525c5df437786ee1e1c52c443788fa0fdccb3856516010dde1bb878f14a90dde21b8a5b0cbe0ddcbd18a4486ef197c21b854f061247c42b1814b0aaa0ddcb2c854d194e292c1c785618a4222722aac13b12e90dde2a7830923e2158c0a585550ae625d4525854d0a4222741bb8ffc8aab158cc56991311c226444d993250f1a3e94bad89b6886f158c23e83f70ef25754b299967086610dc1d5855514aa0ce452b86d520be234c992970d14a1155667e8a368a9f47c4526454d86761fca2a2cef1216d150e36a95728a6b1664003451db0f207da28ccef9196a2a72158c651056112ae09a93e283734a4cc5c8028824f12ac0dc81268a2f5de416a450383360b5212ec1e90c5218cc281825c8a2b19848f540078f0e001a27dcf9709ab13547cf44f9af0a008227bc36d0cf248ea279c13b1535002e445881f1042508443a8c168013002400541bd801206f2278c0091dbd032600480c883cb00240f244ed80121a22001c009000501a6004806889cf002427344e5801238b226bc00920f5134e0048fd089a300249c244c9801239fa261c009224110860048420898300244eb44b7801243da25ac009241d126e0048c3a89330024b3744818012239a23dc009226111de004929488e7002478b446d8012562a22bc00930411136004944288870024bb3443980122c62217c0092fed10ae00490b2884f0024b054423801265a220ec0092ca91066004933e882b0024966422d801208b2208c0092c6905e60048178881b00249ee41138012044a202c0092efd0fee004928a87df0024b7543e580125f921efc00924210f1e00495148777002445943b580125c821d2c00925490e8e004972c873b0024b70438b80124f921c0c0092ce90dee00494e285a70024169436b8012517a079c00901e50da60049516868f0024a7a433d801253ba18cc0090d210bd600488c685c7002445842cb801248c2162c00924590afe0049266856f002427942b18012488a14dc00920dd0a6600492128517002490d4277801218d2139c0090da1))) (q (ReplayFast.packedGroup 6 0x18e448046898b66168c2bb466f80e65ea2332d1e90eb919360fc828f0cda4d3a322c03f007645dc7d484db23090f961b983e48c6b142c2a145d38236174a316c57b33ad17562bc99d687cb1f7c2ea83e48c5715f4ceb4625807e00e486245418c721502311d3290e8d18763c589888c371bf442940f581ea5a6c0a345ebb1222bb2295c78f0a5504a6a2c83eb251a076438586710bd6127c3df812900be186c22e80ad2a91186e24f87bf0252516430d870b0ce217ac1f5928d03b2017c24394568c371c9ca2c4617af325162295d459251a07642959456813b035404e460b8b1e3d9a2fac9b50e89149e33285268bc30fdc2f041fb8cae07ec13b45ef807200fcceb95a50125178632b82768b3f0cec4da8afc8aeb07bc19c8de5061914ee37f8e808a6b1ba416592e88a4f1bf40d7880c8a2b2d749ca8de288430d0c28a441fa36e107ca3140c98ca21cec06484208a030aac37c8a0e89a7167c29a44af8ade21cc4708d170a71030620780c0887f19e45a84423ae2a108c27f42bf83a219fa0dac78700e5058e988970a80e71e1415f8567056e15ac8e684af0eee1e0c22c8001043230d46da846b0f0603dc2b5863d036a2b2cb88807325a2058c955843f09a621245d944d3a81a0e5c6fe41b5a56e35a40da44af84321e0c3bb898912fa262c4c7982b06a323841a3c86b2a710afe15f8777056e1e0c22c99a6857f1b943ab95570c9a0afc2748523068e12bc41f8350868f1b943ab864d0c42186439b997f068d12be15f8777056e535c29299a686a31b943ab86190c3e117c293994e857f1b943ab864d0c3e1864aab8777056e127c9d883db057e5c5428084af0e0a0d4422f83110bee4c5410c4351a7f24d44a6b99a6857f555c1ed86e50eae1934cbf95cd2a0d0ade3bb834d056e0ab41a885670ad61e0c3c2839f25660004390821912ea2624c5688e110d654e44f789d525be270215bc3510ace15ac24f86e50e6e09cc1d782b70dd61c2c1a6832b2a1a0c9c31981fd0412080c3c2839f06be2d6c1bf876511c221ac26993a101265f8ccaf80fd057d134e1cf87850ace01540d082d5057f000410c8975057e26221a8c6e506a20d34b67435186a21b9439b86c3069a555cb8a84d30a750d1e1a395068a77127c81a42bfacce54e44cc42bd8992257210cca7d043215ac15e89830aea2b4c000853b15ae0394c158a9111c21cf4156941f1132293cc168367159e55f42c384010ce21784bfd82bf15aa466455145e1857a28d41409523159914ee4c182190aea00045698a7d057a24a429d8a9106de4faca0f84c3146a293c383885b159d14ee2ba985b13060864569856b057a18ec36a833b0a76160c55f45758ef61e0c56a8a7d043215ac15e898315ae197c37c875d11ba1e6c2ba8a9106764cd456645758f0629f456b86f90aea1cec4c18ad5057a197c10c856b0eba23743cd926914ce238444c8929283e0d242ff8a4f2ab212dc3819337159d15d64c18ad5057a2b5c32f82190ad61d7446e879b24d2299c9418929157e161c93992b90e0a04d4b61832f0dc5086615e89830aea2b5410c8a91067617845278ccb14f917864c1857515aa0864548833b057a178451a85ef15ae197cc248a7c8bdf15d456a82bd0ef64fb41b894ff15a629f43848acf00822ac22f0c57515aa17d41aa8acd0db617bc39c83710bc117be2ba8ad5159a1b6c4c1821915220cec2f782bc8beb260c2ba8ad504322a4419d82bd14ce1b742fa83710bdd17d6533857515aa1b744c1821915220cec15e8a7d0bde1decad894ff15a606a4c2f8ace8bc30a340fc89830aea2b5410c8a9106760af42f7931b306e0da411d42198e7a08641a585e1149e0db4a0f828d263656641b4811f280a54b22f0c57515aa178456b8a7d252e23743cd93df1599178610c8a7d069615d456a82bd06de49143bd94ff149e2b4cbf58ace843315d456a82bd130628d41a1821915ae0dbc3bd94ff15a62b3c32e8b132ace09fc14081a9203a293a10cc57515aa28d42f08ad30bea293c10c860b14cd086615e828103d615d456a8983068617fc0c6931704321fbc3508a7d236a0d9c931460b857a4ee456645f5857a15d456a8983146a507c533926911a64c9465f8acc8bc30af42ba87590cf65b122bac78315a61ddc56b85e1069a1d24b939557154629f42fa8a350aea507c533971b159915d653e8abf057a2b5c3768a4f06ce216c8dd8575159d17d63c1834d2aae2b4c15e865503fa00c45668a4f06ce23b22f0c78315a61ddc2f08ad68153157c05486b28be315240a442bd857a2b5c3be8ad0857b2b443c585f115a22b4c15e85e19c722a4215ecacd14fa178415e94b5149d0af64c182bd0682185a15ecad30dae4cd44688805283e299c17682a723de0af22f8cad1130628d42f88a910c162b4c3c28ad506861b549bf88d1100a2b342fa8a4f14fa4c3430bd41f14cd17d651a898306861b542fa937e8c171e2c56845ff86920ab488945f5919646d494b8a7c8be328d42f88ad513060cdc53e970925c6235ca4545f18f0638e456945ef94fa49d4b3f8ad682670fc409945e18f0a2b520eed21503ba55fa2efc6b516b11776b00810a8bb70f64a8245d383960b7c69445cd87b2048c3d145c78f861f6491945c589b2042a164c2c904e5170e08c94ae8b830f847ef85df198516ee11d981716a9) (q (ReplayFast.packedGroup 6 0x1dfc10c877b131630e44bf8585138625d44bc9337093e55244c340f58daa2282001c00301e914d600185348193000c0644171800605c20dcc003037113e600184f880db000c03640218006008212bc00304ad0616001818484cb000c13244f5800613d2261c0030985120e0018482811f000c0474489800612222cdc00332bd1076001841c8223000c088457d8006531a051c003014515de00197468a7b000c466453180065e9a28cc0032e69123e001848e89f7000cb6d448b80065b7a22ec00327ad111e001955887cb000ca3f43b380064d5a1bac00326e50c0e00192d88547000c9ac425f80064bb2124c00325e5089600191b083af000c949417b800649fa06bc0032535026600188c08053000c014405f8006017a049c003060501cec32911480c30184c8780d680c33d4c7ab4051b0ca4462027c48b0a3244f2026c04d230a16448bf404d8b1a45ea025c003098a03f4bf3403fabb214f41f88a9e807300e43bb8a8680731cfc01f8a790b0a00e201fc73f00721dec54286d50c76492446888610afa00f69208218807325e4543872f1222244c33a8039150200ec01e4039807200f63bd8a84807300f452294ff06be2a1c01c8a7b0c761b541b7949114e900f638393ec80771b5431d924911a22184469886b113216fc32e95672f221bbcbda97ab00320afc33e812307da597443d87e9049205ec0d840398ef610042c1936d2c0604d4543863b150a1b5492488d110c2234c44c85830a9200e438498432ade2a0201cca870c762a1436a924911a621ac44c84010b0619d453c86f100322a04a7f835f06de0dc453a93631489006632e81d72ad219f200bc2e30ad1004e31f8374801340fc3059038800700e401f800908ba000c3bb8003002e004c00485c90abe161a001c941007600644758013002e08644908003126a0134025804f00a25a3c2c394850a8e0cec1a083430c8a245a01dc03f00721db4adb8019002e002431285688033004c00b8219000624d449080090b920bbc326876d08d6189448d401780120134025804f00a2005c315968e802f15ac0098009000600fc01c89351242197c37b85d512461d74c5e88e112364c9412f85632eba0eac49796950db61e1c4a04013802600243164013a9be0024009858533ad004e001804d009600fc01e804f00a200ec49d968f2a06245c48a801706be0db4ad7890b11c22264c1680131265005e00b893b009a013c02580512d1e540c48b891511d600fc00c8061126650ac485973d2716000485c4061800600fc01e804f00a2004e3008012802f000c47584590aee449c49a4009801202640308019002e024c2bf814900e5024e00480030132024c32980610dca15dc49a91270ace1d5a030c06101331e1c00440618006002404985670006024c00486532a1624840018935009a013c025805100c25a3c47582193062237494180090126006400b8147122e159caed89230942475a030c00900c21dd400185ee80c323ac00480030afa024c3b984592aad002604c803b009a013c025805100c25a3c32f8009124611f448d98bd0d12248204cd1f1001101863bf80088077000c49a4009800624d4025805100760184004846711d6013401e8039009e2504b4789170c76197c19d875f2daa641c4854061800623ac01f80390bde56dc2c289350432250448b8923124218ecaed924315f900ee001809308ce23ac01d83e50cea24d44a0890b07f61084483403b88ce00ec197800311d601340258039009e01441a5893512825a3c483865f08425b54485827f087d00ee001804b0012013c030803b27b6507c8518e268077000c475804d009600f401c803b009e0144487893512825a3c48a86dd068218ec62883b3072610fc4854009800608940498099267a4dbc0018935044a0134027804b00a200fc01c88eb01324cf4adb968f0032005c0a383232ca2024c1af856b088e62b400485e111ba194c483879b128264544974225813247c499e4099870a013400c81010132089400187872102159c0494225844a245c001893511d602641aa805112820ceca9288d3264a0dfc1c185312c4e08ec0c69737125d02661bc88eb0096005c04c822529ae12ec00188eb122e241c19b82a30ad6166c04995570aba2504491842b827610aa151c03f007613f427d8920844b000c475804d0096006400b804f126a0db448581012eea0d2404c89070546089234fc77b0001193601f803b0e2e466a001c78f00c2000a298c03d007200ec98040038a624cf4001803f007219ac20084648c6b1c341c540038f1e14c431a869f007e23ac01d80031bce15ac00c8017028e24cc1d286f50cc64fa448346358efa0134025804f00a25a3a298c77d0c6a14c43c7896e8c6b245434f88eb007218d44838343291a232c8da9547252e245c8ee890a8c6b1a7c326890b252e23743cd93df125d14c63be869f11d60134025804f00a218d4298835f0f165a3c48a893b251e1b5407288dd2522245c3cd8649283a19164839775121d14c63c5803900762454026804f009601443be968f0b1223ac01f80031276039448b853130825bbc196453192761624026803d0076014449085310ae2142c3228fb705ca43a231ac69f0efa0134025803f009e0144b478933122a379c33495090df224ec49789210c8218d234fc78512811a6e32f952a8d23) (ReplayFast.packedGroup 6 0x213c01f834d2aae0a5c1af83832a6221341eb80812b963192017c34d2e4e1e0c1cf878702d61ddc2c38e870f0a00fc2fb95570dca1cfc39b802f0caa0d4c0fe82970e1a070c1af837f01e643bc476914b1f7e0f5c20d402fa2e660ac46f886111c221ac376865f061266546d380c7005e28dc1088215216a3b64ccb81a4805f21ac44c93250dae4e8c9c998892a82172c01783d5057e048c15d834525fa20a4bd7894d0f4906d63c1839f0f0e197c0b587770b0e3a1c3c2803f0bee0d34aab83090e7e166464f86010eba238446f932510d6218456382b70dae4e8c9c998890b9645cc6d3867d005e0afcab682bb068a031c4a5882d0b9905ae01f8783073e30b41a695570f0e1ddc1ad865f02d62b4cc90875d11c222644358add0c722b4c61695391b4e302463a827f28564d945c281a909ed05ae3c1839f0f0e0d6c32f803f185a05ac0da875d11c2237c44c886107ae32ac612982d310a2e84a0f8be687af1e0c1cf8c2d0cbe1d7446f886111c221ac1a695572a723014636942b310a2e0ca0f8bd4856f3184a9c8c94836b0af4560416b86b606d424f834d2aae1e143c3839f02d615ac15e840b279a4acc33c86c3056a1dac71084fe82d70d6c31c86d70f060e7c3c3865f007e30b426687850bee0d34a4b875d26722be409188e111ba00bc1eb886b250619f46d382bf2e2a031cb9384230386102c15b843702d50ade26682b720263efc87780e10ba505ae1eb813501d25ce41f992d1029205ac9d280750b224262205c39f03c2102a211c36d283e4accb9c854086b700fc3c1839f185a1e141ad8787063e2b8c211941f15d61b5c331974f16bd108e3c2839f0cc62a0c754876511c2226499b8a5486b71e1456d431f857a672c64b41b5836a13ac1a684ef0a461e14aab8787097646cc30c861f300506d639b86e50a0e00fc3c1839f185a127c1a695570f0a1e1c139838b05660ad418f90b90ad600040da81d706420a5ca3d82191312197c95b866511c2119c23587f9113221acb7a9835135a1abc4f5431f8e6e1b9424f838b09d2108a15ec56f043100fe01f86e5093e1c2c1e482bc807f0d3437287850f0e1e0c3bb86b3063e46cc30c803f2d9e54348ed92b30d860e1404794fd18ae179201fc1350eee1e1c2c38e870dca38cc3c1839f16220d34aab8785011a5c9c0d2835b085e197c3ae88dd2506182c10c803f158e28cc532971b1581182e588865f0eba238c3ce88dd2506237c43088e1109e182c4518c1d183e30e4610460b981e2a7c50f8c0c885f42c48b78ed5042e28ea18fc34d2e4e10bc305834d085e117435997270ea21b9439b86b704e60c7c15a83e4885f1acc3a8834d0dca1cdc93c8673085e0d7c1c186b7064209cc169997717f61ad2339d3cd0ce60fbc001442f869a0a5c37287850d720c9436186cf0416485c2178e168c170d34193958506521b0c15a82090c1600a235cc0e929991ade361834d06be0e0c35a81fd109a51f419546b58eee1e1c2c38e87069a5c9caab8785073e1e0c0d29717198e28dc10c8a3d1476620c51746b38d660ab43728787069a1e0c3bb86e71c660e141bf808f05aa53f4b9381a08d671acc1a6972701d21d4435a93cf0c66082401484c5078a166a35ac34d2e4e1cdc19180e907c91ace1a69727055a0cac3198209098a03f42cd86b1878a00a2357c6af16525ec460446afb05a599c58a462f8f0e08622ccc34d2aae195414b972707061664426947d2eea18bc0d142978caa0d34aab88071cf2015414b8b7a881756bc47093250dda0d342de86390dae548ca98970d0b9609fc0c692770f0e555c500846b08162e548dc8b3c8c2f1c2c2c283c90252185c92746ab8aba4742344c741306119360a2848a8c8b297c0728a5c8c5b0ccc9c4462b83f20eea305c6712b29100e0ff840304ed180631e863918c10dde33081f306ed17263548538809f013c82590490b16413a21cc0cf087104a61e481288b5b0f648ca433f8c52188406782f4806317244c7833f13120d6c4c6803112e6182c46591ed11a621ac992966712ea25e4c7d897b283e25dc65f89848b5715c4300433f8b92263c19f897506b6263430588cb236a16b219fc03112e60d6c4c6860b119647b42e4898f12f263ec4bd88d1100a507c4bb89850f160cfc986898a80630d6c4c6860b119646d42e4898f12f200c494b897480630d6c4c689790b92263c30588cb236a18ac4bd83632b06262432899a7006207e43c485aa8c571cf41ad898d0c16232c8da85c9131e0d2c4bc929712ea18961b6941f051a4c6c1b485ba8c3b199cc5745ada52e25e2018c03113160d6c4c685c9131e182c46591b512f24a8430e403186b626342e4898f0c16232c8da870f0dda60ac3ae89890cb6199c3288975334e0fec018435b8b92263c312897506b625dc3c1898b12f24b7c2d645ab8b9216aa312c6250b9226e2312c62512e60d4e1a9820306da0a348ef99b1263518961ad89770f06262c4c2971b12f116b63c289888b570eecce0435b8c4a25cc1ad86550b92263c3c287831312262ccd3941f03fa261439088ec8b3b16742d685b10b5610b2312c5c9131e1e143c189891316669ca0f89750e420a04a9189848c174f7c4c246018f1a08622f7d2c5028a006c00145d58dd228922e4c777131a1df43bd8989131618ec36a9249130a234443088d31132))))) (q (q (q (ReplayFast.packedGroup 6 0x93401f9259148900fe02280111fc600140078fd71ffa5c547a582e50392398c05f80cb025658c4058867904ea18cc1008047200e00fc08080290dd2169c2db92e708b500feb8a8f4b007e046c1ca8fec807f03ac06f80251aa600fc1ec83d12022402c802950102f1011e2da8445029a402a01fc03326f21f240824011872e0012007c0cb018a032cb188e630fc25c547a580cb025658c47f180bf0b72401c2c4901126e227ec1f0811d2005001601f804529ae003c1668fed05a23f340e782b91f92354cb8a8f4b1cc6011c8038063000a402c23980111fc60334062c2630162007c4074011839e02f408c80330056084cb32801107a23ff4802901104de13bc2e04063808a011c803803f29ae003c1668fed05a23f340e782b91cc63f2405e97151e9600cc01582dd1ffa09bc062801f02ee02c406692af0426018c449900b0fc612fca169002818b01149d69010808f00fc02294d7001e0b347f682d11f9a073cb8a8f4b019e111402382dd1ffa09bc058801f03865c1cc674047819e0014805812f07d6404201fc04529ae003c1668fed05a23f3415c8e631f925c547a5811900663f5c16f803f2016011c8038449088a403c80284e10216598c3e54047808e0f5425f9002808f073c05e8d40807f3d2c7eb82df039e00167318fc9017a3d2c08c803300560014802844508aa401c80780c50b89003e0228e631f9202f4a6b97151e9600ac01f801d242a04047f6812f2016003c0ab8fd705be011a0abc03f003a040402c801f24b206ea0a6c0052009011e0318005200e1114802400f8396073c0e88fd71f9a003c7f1403f808a398c7e480bd2e2a3d2c015803f242a04047f68053025e02c48058047039607447eb82631fc5011e03190070892111480790050b1a011a031c11900660f642c880470f4e401426c8455201d00fe022803f0892401c7e48063201616441ec80df2e2a3d2c22a900509b6240a08ed00509b607b2031c045007e535c6a984730b421c6c22c403f81be01147318fc9017a5c548078063008a12fc80194d71aa611cc06f97151e963f2408c80331cc600ac38d811d007e16242c79007088a1eec80284cd079e059a01fd0031cc600ac10c85b3007e401a08ed4d7008a354c239871b097e400c0978e63038a05348038433081e2aa453082f304a5018e8078f4b1f920464805858d09b25acc92d4045808a018c72f40b3889610e2031c385008b5c540598045071e17340708e8302fa2fe408e815707125dac03182dd07f239cc3e587c3102e1f6417c870f04d605b41c699dc84d7162422c8b7082af055c129c3892ed505f602280b3071e0e24bb58157008a02cc1c78cb30b9a3a0c1c699dd255e094c09780e12ed60fe470787cb0f920ae4401810102fa091c138826b05120a1c10686272b3e1d4c3c385d304ee0864a728213088211bc765417d803a634cab5406381660e3402280b3071e1734019976b0236038474183f902ae054c3e185db1df600ac16e99dd00c6111483b4157839e07442e9800f255d03161ec87c90f864b042ed80c51ce502cea6b80cb025602cc7e097150a8205f408d81010a6a58c43c3801d0b12169c2dc85b7072e02c42d781570b762c848a8916f22ca0b741eb417d857202cc022815704c60752059c39529ad01160598395008a02ccb8a817d05720e5c0abcfc10a82148c0ab998d22a104b609690d882fb0e3c059412d9e4a3e9c16f913281670114a6b82cd2ed60b442e981cf05725c542e6815b0b320bda022d5a7089e535c22985cd006a0384022805b00b2045c097812d17f25dac0ad81cb08ea1f2c3e487c3102e0e343ec89112ed64abccee965d25820be477d85130e1e143c10c816d14f21e3c2d1908332164ab2022d5a7089e17340708453006a535c08080450166033c0668efb255e07241c4976b0236056c08289110f921f0cb56965d17f212fc2ee4045803a113ca6b95a70162091c1c485cd01c2114ca6b976b02b611d452e87cb0fda574c591817d24562a1c1a687870f0629d4022813b2d2229ea227d5a7019604ac29a9631020216242d385b90b6e0e3c3c38397072a00742d7854101620474592944f0be645bc8b28c5107ad0bde76097151f4e055c8a882cd2266046c16890a7039e0ae4070844f05ed114e229902c8bbb41c40a98ec48ba7407c0a98e848b9b39540a98f608b5f3b440ab916a8a83150472a43eb87d64dc22ccc0e105ba046cb4f83f88a83055c7ce44f389e62b2229ac0cb0256625c080801d056a51c405845239caa3a847318ec11c1e3ab227bc003279913ae06581d289d35734a7b84ca895f43a479d8fb7223e32b48a144a58cf64fe221bc58d043110be13196f088471cf493a441b911625d2205c36f09850fce30e95e1303d0b2e165921487af0f6426c85dc86b704d4c9a43538cea0fea1a2c63919350afe3188534857716bc003428f851e07e4c0a42b794e6064c520429794e6349c52041b58cf205a61a58168834b15ec353416b894a0ad413940f387ee1052060c347095d00fe1ea80c0805f0d6c3c1839f0f0e197c0b5803f069a555c0da802f15a603cc31c98270cbe069462e8c7511364cca0d2c65f07e24eac2578c8910d62402079cc85317a31ba017c39f0f0e197c0b587771d0e60ac470886b005e03cccca867c81e705ac3bb87871d0e0e7cc1588e110d6) (q (ReplayFast.packedGroup 6 0xd4019992d122601ec7b9419db2da086471a8ee1217e069c018819b033a00ac0d1969d0f7a204c17d83cd0f49068e77f81590b1a3c9a0cec19d0346377c734858d1d45068e749858d1ccd0676717858d1c7d066e0d38bd91e4605648478e9f1ca638f46628e8e82f30ab41c58017093e023a0bbc2ad0e7a056e38d8178824308ec0908157022e034c0fe815b0d860c941959817281a066c074941f02ee604c0b38385033905de03a996d02ee00a4b5c845a833b38d4b8a823b281a605c3c8859d08ca1184a6585b30aa505de03a996d317200a2090c1fd02b6034cc09824102ce1e440908176831709c455641778d860cacb9c958d3336177c420842c82b7056c06981fd3026059ca06823b02ee487c02c87912a5a601cb934177aa1a0cac22e81a30d7601641054163a29644947df90ef195a3d020adc0d303fa604c0b3981704764f6ca0f819d0bee1e442ce838532d600c20abd41f29a905368f2848b0a925cba090c59d0f21045e0fe823b05860dfc19240dd80aa62d2069d81706de02febfa93e681735664c234045a3a2023a010c78f04320e5c3c5878f00d20a74010838d0d3a1a5434c868d07060e4c14a829f054235cc6e281d9025e535cb6383ef081a04bc90f937d3346145a010c78500420e5c25d800704321e2c05a829d04561a741c688ba804302e42ce821909760084ad0869d0f0a0e5c3c580b5052a0a746b9838d07260e0c0ec8317284e075405f40218f160e5c05a80b90f0a167425d8219052a0a7414f82a101fe03f42598249078200842b484f51ae65c541c683930706076402291f9064e0c5c05fc0bf1175008607f8249078203f43c28295053a0a841cb8d7f0aae008428c97150c66101c01491f909fa062c21e82cf05a222ec0278383064e02fe0ad80c4817359441cb84bb000e08641cb84bb01d21e2c05a8295053a0e341c983830d1a1a543c2869d117608ac05c82ad245e037416a40b987de2c7c6fc8276816b134c034404d8302634401480e9312d006e02690651eea41a2006c00d024234c400683691caa08940a281431f3a566401484ad2e5e006cb7891cf2e7a4e2c361803102b2000426b8f60803708940a281432b3200a4b978fa71a6200341b48e551f3a02fc7b0815907325f2490b938b09861da4390400d844a05140a18d311dd602e47d395990052006c018800d27ce4f6c35d86c3016a13440a684a308c5006e1128145028602e4acc80291f3a02fc7b0803102b23954b7980d3299e006c9f340b9870600c40068157041a3bac7c380b9044a0c8c0a28385243e3d84029811706da05dc99791ff02c606ca0abc225070a3d840a2814301463bac1b6817702ae0e8c9378fbc82ef3e747c38e550476056463394d51eed055e1c28f6102ae0dfccd941579dd63e1c1bf8225299e015402b81450286028c15c80b9064614c41a7823703624db2090cf9d1a620da472a803102b20e147b0400d844a3e1c7ce800d042a3954ba190ff00a608447b583091dd60d0c90f955720f23ddc12798b2801b08947ce80bf1ec2003409099b300623ed40ac816502ae395410c8fbd0e3e43fc3c78a1c801b3bac7c38225017e3d840bb9201242e3dac15c837f001a3e9a0bbc225017e3d840188f91044a3bac7c380b91f3a056472a90ff2e86015c02a8053243e17bc15c82d5034241e40bb41b1841a03a46989765051648047c8923d1eee093c73681b10bb23ef20d9d2011f22487c02d8059034648e40bbc1771eee06cc12785cf1cda06c638785fd1f79058e9008f9103a234c415c921f2b1a01647da81a3247205dc7bb81b3049e0e442e787ff0fd6219c0d882ed1f7a147cad984ed1f6102feb9c80e909d60e3c7ce83971f0e3bac05f81cd1f2102fe1c28fa71dd60944ba88e55071e3e7410a80bf03a2058a05ac20d1caa02d47c3823b04a24804b858f910f820744a4c41cd872e3e1c05c920106fa3dac7d39751039a08441288e5502c7058c1434271953e15cc550426f9c9a3ac426d8eb484d71bb42ea982a84c70d8c15586f922bd094e37b8c2e848f17bc171423f8efe0862117d0db221a093c79741dd859e07720f6c3630c85076634a849a839f594422b41c98dae50ca0d5c17b0c9905f62b7830482db15bc11f416b8dfa06aa0b3c73d22d9055e25884e4829b12c4264412d89a6662a095c3d30b5904a6318833e823b1cf40b5410b8252556a082c5a905750406a2c928d03b20f24094867108ca09bc0dd870b249e014cb2f40eb817e2cba006c1cd0019037e19d91228197410c7aa82df204d03165438a75067228aa052ca990f062a6a031cf250259011e9f391e12b22000a022c6cf0d863db485c403f814a28fa008c6d30061003e3768365235a5fb2002c03f071e003c0029673007e08bc1b48dc1176a36540e69653048e1cec39c820d1af65684698811908f2162466085871c49003e00283691aa61cf439d803f001e11242bd96c308b214944d7838f1af5003e00283690e72003c6f986c70d7a01142828445002235cc9568422808b0014b39803f06aa569a008c2b9000a59cc01f822f059a354c0088dc0807f0014b39800f29125a5c32b83692ca666c439d8d531be637a41468b2b09e637041a086d32e2a0b3c008cd311c1e374a007c00506d20e141bc89de800b00141c28045000a003c7eb80111fc65c547a58ffd05ca) (ReplayFast.packedGroup 6 0x144c99190e482cf0494040846b0c7a1ddc13f87d7114e212cbd98aca81af19541ab97fb29ce1ba439b910f2f12090c11d81ff072e0e4c06b9527057e03fc26284050752097c1ee8dfc82c71b5c235814d15fe2c34040866110664c9445488c50fae30e413f944f1725055e64e931d190d053631e814c80170d5cbfd8655024a11ac31e8777073e02940058b2b051a513c0c6808115c2053636b8aff161a1834a9f400b8c7a053464e8c5314fe2ebc09d81f30cc2002a0a6c46b0c7a055c5ff8c23029a2dba0abc40910be11ac31e97fd14b60c546508a95029b1ccc1f88376825f04ac3bb8a410caa0d643bb8125073e02943c1955314265c440a58a9d15961624000846b08124c745398abd0666127c7f7810b1fee4dec904412b8eee2bba092c77715c204943bb85a4824b1ddc3c28aad15de194c1cf80a50f061b942b395570f0e4204214832f071a04ac2998125025e127c89384cb07565c34443888f23da1f5401896ff0a6604ec189814b1fc605841078a40824b260c5a48c71024a2fb2095c03100024dbc0958b40825f04bc28589f916762f7409d8124825f14cc7438dc70296161c80690132f321a12095cbe51b8e04961548cbf03de0cc4c0d40a5814a00c2069c56f1ad1029605280d32d6a1e0c3c28aeb0f0e2b4c3bb8aa901ee0d4493140a58f06029453796b502ea507cc9140d3ad6a1e0c0528a6f0f0e2b4c4fb802f158e2a640b68a84814b1e0c3c38ad30eee1cfc15c800101a600bc053814b32420292069c7870f060ae400080d3069a1d22069c7830f0a1ddc069813515d62a64579833303da2a12069c7870eee034a090cba718c5047eb1b8a9482033ffc94e9152813b15ec1e4852b2ffa13f49f7842c80fb1a1c347827680b3192c8dc404d8efa01643c582ad283e1a2c34b807d070a0e549ed922f05aa082402684c329aa1c341e285e680fb1e3c34986970d3a1a2ca0f877d00b20ab439e810105aa562421c95a129aa01f404e8e8702c501f608095890efa01f43c78059011e1a4c345811f030a152c181411fa83e0ab408082d529aa1df402c878b088e184431a410185fa120a04ec4850b0d01663be82ad013a0cac02c807d0e7a4b6c080409d8d3a1e3c314873d03fa120404e87850646473423f85691cd600c204ec059023e123c24486e9040604a415682a30e16081cc7681fd04121e2c03e93510f0a1a5c04e8219006201a4090812522aa461c83581590b1a3b0a092c5451e1e05646058f1a8243294c52c8a4514ae12f452d411f80b2015469994e8822f0954785824d1e3103e62248ff080b30bfc03e82ad0e7a0b5409280f900b20604080c47b03ca464202cc68b00b2075c15881a080fb0f9c097807d090e017a077c2df1d2101f6156812f0f161ba439e807d0c66082410380ef01fa12fc2cd40ef87ce139ca70407d855a0cac074873d05fa0b5423d819900fa05ec0a440e781ce1e1c53780e701de2a64299814b15e204041ae859d0a9903be299802f15e2507446591b50dba4f0455c88d3068214cc542929714ae0db49cc81170cc603ba08bc6dd27822ae42bd811704fe0e5c14a8aeb2daa119c21685290a5a0dd208bc67904060db444c8ab9087e09d405781a90766042c45b8ae482032bc4a0e88cb236a14cc0808a85252e06d452b410195e20d0454c8263150903be5848ae481cf29bc3ac82bd0002039c57886dd068250749e0886f25ae232c55c8ae50216125407b93c481cf14cc39f802f0296029c052c0a5201e0ccc3aa8ff481bb127c20840d38abe19bcb4840d1a6c200c2055c001006101ee46888df279101beaab83b680b707f402d801701a207f4b46807b00b2065c4568017304a01bc06881fd015649e400180e681574cbc0a6855a80f7005c06881fd2d1a0e149ed94d927cd016e1c28328806b3eec87582df228d005e00b807b006a048439e97272a5a0164391871b09a1005ea06936d02421e3429e807b0476005c19094d90586615200bc035024207f40b392030e36005a01ac23b01a6016c090873d01ba02ac1908385006a0ebc95140ab847656649ed80ab27cd037611d81fd2a1a5dd419580abaa5a077cbdc405b824207f402d80dd01565ee407340ab847607f406e82c30155037602d812103fa604c901811717125ee419580dd0e0a13fc077878d1c410376090981700b608ec08b8b8902025d5c0fe97b90656604c901940d025601ec08f996d08ca0f741e580dd092504ae3c68120820348e48fd87030715034e161923680b708ec0ef83e903fa604c2fd812101a6480c0b3940d00f65364192805b02e25b9a02dc78d0e06005c080808e806b0e6419081210f1a034c0fe98132406059ca06823b006a077c38c8017011e13f41f093d10bf500d6090811f047601ec91c98172eae2e2401a805b033600c202dc121281a605c9cb805700aa116ca9680272d0213fc1e5403582421e3410c81fd024208ec03d923907321e340b392030256055c01a90bf1de60c840d3870f1b8a005c90f805b00b254b401396810876146c635908482af42fc779870f043222ec027858d0b223b340fa8159257d04ae78183db025500d601a80331ef501ee090870f01a607f490181670476083415c97750602507c0ab9715142e1e340bb81790e321c1404784c5033a3c0c77990bf034e00c410c88bb009e0bec40a8ec72582))) (q (ReplayFast.packedGroup 6 0x1c4cb508283050a0e84035853707a6048c1fa804881cf002c5648acb151e098c53d40e581ca039c74d82111cf5039e10b82152119039684e90fb04263aba039c03302366142005c787001500b61f684aa80130024016858d00e5035e33a85e081a7034c95040bf8cea160c0a381cf00ea230cb7b83dd2b6d023e156815b011d029e0858ae4806f00dc2f140238e6246d4a0187aa803b008c00e82d30131003e39f867b001e2b2c8f88790814b507c52d409f868200c2007c08b0daa18ec92488cb236a56bc4688861001e027c0f08a7b283e08a204fc08b0daa18ec92488cb236a60acad788d110c2027c053941f014a089a053c0a7014a08c2053c0a51495027e050873f1881003e018808b0daa18ec92488cb236a60ac2b595af11a2234c44c872f013e029cc218931036e244453a8a810676003c01d80a98cf22912053c08b048a02962b891f10431027e54798f914f5022e05480310116000404f87690ede02942618a98814b02fc51e80a515e200c4045809f0ede1da42b5842b014d02fe0528af1015200c40458001013e039ca9288cb25561dbc3b4856b27b62a6456e86db01be029ebff8ac6813f02a40528c4081170294578809f01162bcc07b80d71b79022e0528af10062022c51e948d11a622643fa83430c762a140538a57084261ac2cf846715522a64a31836f077253fc30d8ae4814f2a140528af10062022c51e948d119647b44698343013e4fb43838ae50b7e19740538a6f283e2a640f7842b311e222456383ed06b5029e0528af10062022c51e948d11a64c9465f8adc81171ce404f8031014a2bc431d80a915a6029c9f68371051a022c0fc8707306e0da4572823b13a619741978355155229bc2359924814f2a1452b859f15324fac1b7834b27ce29bca7f925f06822b940b990d4813f03945798031150a029c0778a9906de027c1a58675017d027e0728af300622a1405380ef15320dbcb528a85014a2bc439780a714de0a9c018926911a21b740728af301de2a641b794ff15ca50a424a85bf01522b4c55c82ef0ada133c26f8ac70cea628c20097e1028a1574951809f0472394a077c0a515e229bc93488d31132234415386dd0c761cbc2cf8a5727da1bac383870915ca2ae432e979309ba1742053ca8501ca2bcc0528af1006218ec0739525119647b40778355069228f454c81ef0b3e222452b8135323a029a077c0a515e200c40728af301ce54944698899150a18ec0778a990b3e295c9f686eb0e0e1c245728ab905de568432e84d50ba103be0528af101ce02a456993eb283e0dbcc4c8a3d14ae53fc384842115ca501c177858b02e64342073c343067662aa072c0a5015219ec94f40a981521e1c57840a98152035e36d8adc815300c43bf8af30152035c1a480e723e22b1a06bc0a90efe2bcc54280d7283e648c9df40d78efe02a407b8a85006218ec2ce8af30cbe29bc0738341158e59fc41d822506be15acacc999b035502a6018877f15e62a6419d8491150902862ce91d0811b1d143a386a30d4a1824923831280df045c117405180161e42022c6e9059100be2c8858f235100b6028903e801b0b4c2f8838a801701bc017800d014a002c3ac87831b4208640188001008a02940058645005a29d4176800b2aae4dbc2b38a8f071215bc8a3402d8062002c3ac8783014a0394aab936f06b229ec016818880df00c4052802f001a002c04680e504321d643c180010f0a30d403780a9151d02360468219006200343c18001014a002c017806f015229ea046c785150501163c28c34805f00bc3c1800d00620d340008748801b0114018802f0f0a0d5ca0f86e92fe202845418aa7055a157cbfd84a1093a1b9c0468a3b06fe021c16a971d2e2a5354077800c81430114052800b00621ba41ab802f2fe2507c156855f2aa65fec3a486e70c6e5c5c2b58385070609accbc855505022942022c00b0f0a1e0c1ab80a50062555c02280e50432035c6038125162a18fc01680a102410496052800b01ca0d5caab80310caa5fec600856f027605f41f9835f2e9a2d9a06bc0a5001603943c28a83014a002c072803106ae18f40378a7b0143157c3a4856b04d629fa037c0d319e101161ab955700160294376806f008a30f462383f10eb25b0c93a82bd27c501be1ab86e900161d643c1855f2aa612743a486190c3e0284a6e806f011e09ec3dd8f1501fa074c22f406f8abe4a9c098806f277502862af91d0808b0d5caab803100161e140528045151e5c6461f83f10ade1bb4b9993e2808b2a3c1ab95570062002c0528cf101a62a2a016c3370ade31dc678400b806218bc3c2877715de002c0928777014a11ac043802d029a2b82016c12508d6002c043820d0b121ddc204802d0142157c06b8ecb1d4212a41c683970089035e2f4975f222d0286016812508d6002c2c487830422028400084010bf10286092800b010e0d5c1d89552805b0e7c09287770016035c2358087041a10243c1802d06ae0adc570402d8422083401680a10bd228748b440d788d6021c32587d7114e212c3f897b30826312430a9862805b06341088e371d6e3aec50e9208801704942c4877708120e7c05287830e6e04ac235812f06ae224432a885f2ff6002c0ab8163031a00b459580d72d2e059c400823d0702110ca6296ab00aa09ec50e907d233a3cdc88d81bb02ca) (q (ReplayFast.packedGroup 6 0x19843bd85830b0a06c40d281cd0de6142c399849702ca18e4412867f054a0aac1098177033905560cd982d048902fe11f81550efa066405f846b02f2207c1238031033a0fdc33a801b036e1ce410781fb0cae100c0da888b026a08542c18098848f006c0db819d117206d20aac8730062007c33a858906de0554b5297ff026a0734aec81a482ab007c3b8877b312e00020a9c49f0215045e0d4928d022d02fe05f856b103e00c40a98155033a006c0db81b5111604d4b014155833a006c12381b682a702fc0bd81a50ada63740e640bf817e067400f98a7034a1ccc05f819d110221cc2cb824902f20fc498792d10d5a04d400d81b70efa0664018815302aa0dbc8f0944902e5092605f819d003e00c41b784c306a605f43be8199003606dc33081ed02e6002c31f81650d0221b478e40bf817e0c2440f801b036e00c4123c215111606d205fc8810b26141c3bd81b1167e0734b8a89b080371df40cc801b02f202fc00f877f06e659b410c97ff039a069498e8244817f270c00d81790efa06640e683710efe08643bd81b1263a06942c1960329fe03a405f401b8efe006c4e181cc8037006c02181a48037092400d9447048e1a7c0184249833a091c0be82190ef606c437886d90c2600c2123c2190062507c0ce95db10e221843bd81b118720592122c77b0361087e2bd821e84871c0c12342418f1a003a11ed3df15c108b639e86e9055a0ebc06e800e845746ac018420d807e00c20eec22d084e005a0ead2d7039723743cd941d006104ee3a287470d424f1a046c13b3162490c04641c382aa085c24641c181fa00a20dfd69706d211fc6b941bd8ae6094a0ddc86b113219ec33a85850c2e2a5400cc6ef003106ce680936a83030f0c85c417b8b06018a04ec36f003e0272039c1cb00e50276000943680df160cc9798a880c7007c94c4061a5061e6c639405d84c200c2020d59302c9009e0458aea804b0cec018401f8efe006e10c801f00361c1c3808a85036a2a04bc898ca803f006c380870907fd006e1b7817b013a1c1c38087090d82006c3b4877d003e4a8cccd93f527320094ad180270ada092a013d0ed2311009603181bf00ba53f41e5822a803f0dbc00d86c30e0e5db419398e903860e24b8a806280371da4361817706de05ec04e87070e021c243be801b065e007cbb6857702c627640128467032e188c2b68a4d158a2b0c18a8ac6804b1b0c196976d268618cc31087070e12594c20f8434803f006c1a4836f0efa1b0c0bb817b013a1c1c38087090e720c741c78389003e19dc1c6827904ea009402094fd037e009c28e93988083013cba7808b00820bb45354025863a06f40b3837a803f006c38492a3071e0d241b7877d013a1c1c3808767071a007c03080250b1e3e340de93f9243d00960cb802500de12bc1778a54804b0f8c9cb401f8382070c02e8055004e007c9cc80b10796152c232401b8e0e1b0c9e6836f064a27f431986290c421c24a0b83272b321df40bb817b013a1c0439c8181004a06ec12b957b08b6508cac396f1236e015413d937b2fb2068400d819703663ee401782e5205506ee93c84670902157462d84bb134e0e640ee81b3832e0e1c51d8a2f147a5f0451c41978a16022c2284181864a0824193857d135505ee3be86c302ee0dbc383870102f619dc10197d1283e0e3413a81a9033206c40cd817d2f5e4e74c42417b8e0e1c040cc81b1033605cc42d81b682ef0dbca29409d847e05dc38387010e121b0c1b794530efa02745158b3716662cd436a863b2fd62becbe8941f065e2c1c7008742813b1c1c3848ab502ee00c4a4688d310d61c24375817b03021974b3396a1013a2e2a0c0c17b02ee00c43be948d11a622643848c15266e2e320bdc17b02ee1df4361836f0e1219dc10197d1071a09d40d49567156d05ee3808709157105de38087090d8606cc1b7945302ee08f40bd86d9041a065c3be8180832f1c1c384819703aa1c040d986eb0cba18fcbb997492a8a14440dd423d8e121b0c1b7945302ee1c1c0cb81d50e0206cca0f81bb0efa216c0c04237ad4249b46c6409da7be33f44698837313501ae035809c823f610c08f42318ade36f2117c6d5249660fc9df422b84563ed47d58fba845708ac8d284e1232d08ae7d59400845363a4ac28329064e18a410482b52fa907c62cf8030807f07c401f4227a7be492c6414131860204c2111c72f285d002e005822a842b002c27940c58016031201fc00b007d084e00585ea8423002cca6420f80166602106c00b2451081e0058c4c83ff002c50541f5801667ca0f6c00b312104b6005812c83cb002c1484091801602420f0c00b2145077e00598b283b3002c9a541d5801630620e6c00b157506ee0058b90836f002c52c41b580162a1a0d9c00b192106c60058af0834b002c56441a380162bd20cec00b1535066e0058ae68333002c57641978016322a0c0c00b191905f60058a7082f7002c5ed417980162aaa0bbc00b167105ce0058a3e82cf002c32c416580162b7a0b1c00b0ad1056e94b8a7482af0ad401441318e3a1c94098414d8016278a098c73b059504be8cf8547117504ae1118ac2824f002c620412581164c0a090d2a310b2628a08bc00b2edd03be9ef8ac080d7069494683c90af6049a024c86110d6226432481ef25ba1cbc32e86ef0a9e4a14a2880152f56) (ReplayFast.packedGroup 6 0x158c2b0404383ea0552019c349009900be1f886670ec6237494185390d5a1aa402c401d808a2fa2006c77f0ef60272001c00d0efe00343c68aeb00662a5c57780030a662a0c0218ab716122b8c0178a6d2e9e007452a867902d228ec4d48ada805f00cc0178a9680870664006878d15d61b5457793c1000500fe2b7941b00c2232c46e92ab0b921d72006c03f000614cc00681a32d4a0d7c2b5870903324fb41b7877b14aa2a5c57581f30daa0342006c19900060864027806111ba00fc021874511964aac0068aef28ba4b5c939835f15c604d45b2803f0e16066413291e114da28ec6938ada801b0034c6e8a96801b0664001874511964aac006404f843200fc02888cb009e2bbc0cc8053004a2a5a029c199003e027c53640519e0e0662027c32f0332000c95591b524e6517496b813506160d7c5718229152d010e0218198807f06640018219156e00fc577933100871b6c56d403f800614cc3bd817715d5000e0218ac50942066401f8aeb0daa000c541805100a600c4027924911a2232c43091ed156e2a5c2288c3105560cec2cf98a90b06295409a93ed11120c3c383860f05b62b8c9cf8ada80a7014401f8c3480a3010c0cc803f15d61b540018a83009e014492488d1119621848da8ab715de1b7c134941f14d901460bd8ac4809f013c10c40438332191c553804f007e01440218ac4803f007c205404fa3e22b1201fcac5007e2a0c0cc84a10ef62bbc027941f07162954381836715c6523c56d404f94da066401883410ef62bbc37083091d921cec107941d0e06090c465811d05c646d41598269040600ac0b383e4807f1dec54b803395de2a0c1158198803b4a5c46f880b0112478a001cac5150615fc001801d186a000c00e8b650142610c57191cd26de1cec38286e105c63c049938113054a040c9bb83b927f2149c0c3949b177100768e680030142129c02887050dc20b8c226803280074744050858126de1c249f68401239a19d400189b125b652ec9fc84608007557c050877b15d6473409a86750802066410c858109f21b5438493ed07fa1cec28384b901ba00741528003039e01d431b84612492119c46588d523da1e742c98ec9276e0cec20d4033856a1c14253857f217247945f18140805f2bbc0cc941f25d609a2015c34b0c4900862c28152801b037c0184009804200c2003c369065e015c03180070b3a12ec1638009001a00ac0059897007d00362ce8219065e0da40668bb1007e0a3401780b10b1601dc03c82110cae035c1bd8215170d00261c18063065e001c2ce802b00160024006402b86d25034c0b8211067a195c04b82f4801b018c003859d001a058c2008210801b0cbc1bf8063007e0da4a069817066a0cf490186570252012a004c3690a7a0ab40b1832b098a18840599092800f018c197807501d226ac0a3854b0a92001ccb68445098a0ea427b400780c6015c1978009001a02e403a89ab0a92152c25d800701d2051c02a8399242e5f2423681e1245e13142cd89a10d0e00a2006c07501d20cbc0a396f12e7a0a34005400980c601d44d585490a96015c25d80e9028e00acb8a836902de0c8419180650162014c90f84c5098e003400f82b91de6001c019832f06fe069c16a94d500121c3c24c90bf1e06086402782fb102a3b1c960400980a219ec03e82191e063bcc004804f01d63b1c0398e9480cb0cbc03a80e9028e0c849e6406380ae0cbc1b494d700ea03a49fd8148805700ac02bc3110ab216c4002402bae2a0da4031802b1c86395425d8007086e394a015c3692e2a3d0c03a80e90292051c031832f02b23d8425d80071ebe00ac90b92012f923d349b784c5042e015c7ae81e70b162c9c9f3816f002d015e06781d280570564b8a83691e863d8425d8f5f000e01d407481490a9600ac0a38063034e0194067996d088a131407c8203077665f47ad8c6b1eb210941e98a9f2bba0c64042883d00ae1e62032c1591ec212ec7af800700c63d742c5821880c7395c0ac8f6280af0da47a1832f00c610bc02b8811086205647254063a082056472481d11c95015e03a8149028e05bcb7881db080202e4133973d03ba067a02ac07501d208840318146805300a40dc83c5074e18d2017d7152ca60194cb696f1272e0e6402b805500a604c41838399017a08543bf877d29fe08649c88091210a00bc8d140bd9d8641a48a9815900610196b2980f51f523b0c7ff90690202454c1098119017a0194070987f03861f643ed90a90f9a4c14a6a813d2c7632bc1988339059e05f207ac2150efe1df4a7f877b002608641fe8027007201bcb52823f2fd6293407a8a4a847f67145294215882e32eccb042139f523b0c7ff9069020204642e385c2841f2b8c57792d711ba1e6c99a8ada83f706d4544948514f1068e18f8aee82ef08640098ab701ea2b120a8ca5b14961a240db4131826210640a841558026068a075c0330056046c075410d821a51f4bba40bf8672677a00dc293015a10fa009c0bf11321df40cc801b036e06d40aa81770efe086405f886b0efa066400d81b70cc253fc3bd837906de0e0c0ce8013034a4dbca9b81788027006c0db81f3017e1df40cc801302e606c40b280bf10d64c943be8199003606dc33085bd0c721b5ca10867d0b9605e4233818d2686594c11d4177836a1dfc10c80bf10d61df40cc801b036e)))) (q (q (ReplayFast.packedGroup 6 0xe3421f80af06da080c39e870f00021b543ac8127017a2984016832d026a00bc0a18a65057a2fd2017c00702920eec042808901d229a4b1b8a6b2a261ac2016c2b3056a0c6c0eb8211000900a60039473119646d494b8a430cf20db43878759083a049c9e692b3010a024415a9761006e29a4b1b8a6a803f00ac52e92971485004e15481e50625001e0aa81b50df2001c0218097033a0d8c93188e110d61e3410c80130062007c0be8155036a1be40038043012e06741b1926311ba471c3c6821902da18b44b081a4803f05540da86f9000e010c04b819d06c6498c46e91c70f1a08641808031309605b40b981a506aa0cd400f865726de4b142b581352f0a14040e081b7012a506200fc007033a05540da86f90086025c1b1926311c221ac3c68219002754e40bc400782ca004c014817d0612077c0da800702f2007c46f886111c2226404b81b10dae4cdc0cd9381039a016401e4029836a001c0bc8013003e237c43080970059007e0388155252e03cc0db4013800e05e439e81b502aa004c3c681b1003e05f40149297036e0f1c0b9971b02c900a60be88df10c2010200fc0130f1a06c41848155036a1be415681df06920d9cbf6834502c9004e0da800702f200a4009817d005e05540ec92a111be218447093250e7a57140b2959303620ebc159801f006632fc0b9403384120d2c04a94c2805f07340aa81b50052076495088df002605f439886f9034a125c6ec8164802705540da802903b24a844708899000e05e439e8309283e077c00981fd0cae4cdc910819a8053001c0bc80290ad64dba014c1550cbe06d437c875d005206d41a4817d054e0d2c0b9832f05820592014c1550cbe06d437c875d11c2001c0bc8029002617bc9e6402982aa197c0da86f90eba238444c800702f21cf40fe802b0cae48840db81b5266e066a009c1b710d6599c0b94007802600a40c2856b0af208640aa8007036a0d449504029800e05540d283f10052030410c4029834a0554003865f021a004c2048029283e0db495991e102fe0cbc0188173010e00ba014c155036a06dc1b386f92fda23843fc8013000e15ec08b825902e60d2c0fe950d06565ff415286c30d9e3e840cd40138062001c0aa81350026069420481b52e3e00a4a0f836d0056002c0bf8173010e00bc10c81d901a500be0be81b50b3a1e3475b81b107120bb4756402982aa069409981cd036a1be40db83672fda01b447088992ffa066cc16821f0361004e003863d02aa06d437c8143028a00a4009802b036e0d9cbf688e1113200bc0be82ad0146059499b850302ad00be0aa81b5036e0d9c37c97ed11c221ac003802f0f1a54e410c402f82aa06d41b386f92fda237c430802d808206c2009c007002600b48f88126805b00c40b9808708125d0c0148143000e004c0aa878d043211ac016812d005e002c7598eb9094a15c40878f01039900be003846b0c7a1cf40aa81b50df20ab4a0f83af03da07342b8869a805b00c439e8ecb1d6e129400591d126a2023a014c031000e1024197834b06920c740b99743010e00a43c6821908d65aec0db8057077500a60be81b5002606c417681270b3a0e24756400782aa06d437c809700b203740db83672fda23743e9802d02e600bc01880870802001c197807f026a0582003c155036a03740db836700b200b40b9802f012e002420480072a1a02d4a409405070a0684072400780b203740db8155036a0d9c0168173005e00c42008077010e102404b8013000e050c0a297432b323b04757812d001600cc0148112805f05540d281d9005d02d61128185016a00c2003c385005a05cc0aa81b501ba06dc1b386f92fda23743e98059012e002439e8135064601b4200803100fa03d404380690172001c0b0406d82aa06940ec80b6805b05540da80dd036e0d9c37c80590e7a0d2c0fe80cd00da03ac0d281d9005903760ac80dd1b6d0566018817306da080c03c800904ea507cacf8101081251e40da8097036205f41768165010e064c66483891ced055e0cd870303610436c5e81cc80a719ec0294003821a000a0a3c1bf0005050633d8226827b19ec0cb40338066000a026c04d000501f603e8002816b02d400141318cf613a2094c28f000503260648002823b4d140014119a4a6000a004c0090005044ec60800280db01b4001411189e2000a034c0690005040e4d080028203477400140f9896a000a07ac47b000503ae23b800281d35df400140e18cf627fa06ec1110005035eaba800281a35d0400140cf876a000a066c3a5000502f61ce800281735be400140b391b2000a058d2f1000502861628002813b17b400140978f16000a048c695000502263498002810b1a3c00140798cda000a03bc66b000501d6334800280e7194400140718c9e000a032c77d0005018e33d85f680b31e3c00140578cf6059a02ac6d50dba29ba029c00300a6015402c81b700ae018c2b5849f021608642b5936f14a6292411b8a5080c701445ca40598006014c02a80570142293202bc56f057a24240db84cd00e22c24524821f14a6071c0454053801a296c0db8a4b0b56003402b853300a63a1c038818a80af000c006800e80ab003452d40538a66014c74386d5004d014e52d9801149501462b78a4c803f0acc0ab400d8062007c00640378d8600da015c73d0055009e3c78026809f) (q (ReplayFast.packedGroup 6 0xcbc53a8a990daa01ec419820d000e1d640398a930c82518420b973b1655004615e806111ba04ea005c7590022006c005820701cd002e10c800b002200a40168037000e1b743a288d110c2004c53a9843151a1b7c04b8a988027002c1548007043230cc0088029005a00cc01b86dd0e8a232c8f691b50802610c53c86f70ae23774011860f092a004c09a85570062025c0004037800e1d64a429843151a30cc0fd4033800e002c10c802d00521d640198c33006e610c0fd40378052610c003800b006630cc53c80970432001c005803305521b740168745119647b48da8ddd0c1e0c4c09a80ab019100ce003800b0dba08640168745119646d439d8029002200cc54580370802610c0678a8d148e199c6ee4037868e234a019c011000e002c36e802d0e8a232c8da802913da056c523402d800e027c0054029802200b40ff8029000e002c36e87590e8a232c8da928f042a0864014800700161b74008802d03fe1d1446591b525ae00cc200873b0ad6198c6ee86f50b7e19e401e82770c6e00dc5468a310552416405f8495314900de10c800700160044014802d03fe198c36e8745119646d46ee92d7006600f4200873b251e0d7c2b588d31132006c3ac91cd007e07dc01b8705001e03d201fc6790dea198c3ac83b9077a175c0d4827504fa00241c6839706ea1114093852f117500f620080070dba1d1446591b5251e4b5c2b591ed11a6226437a866303d208041028099026a004c5168a8d007a0ee42eb8a7505b60b84b068a92807b001c36e8745119646d496b856b08020804102809914ea00dc3828a992c6e2a4a01bc4a729da5572019c011005a07fc00d875901cd00b600d8011000e002c0168a8f186629ea016c029000e002c0ea80290dea16fc008800b0432001c2b58571080200b406491cd0aae18ec546849520b100b609a8219080215c439d80290022001c00587590062507446591b5251e00b454691d1006e15740198a8a806f033c10a4033800e08dc549402d800e002c018941d119647b446980110da610042b5873b18660aa418981e901d64dbc10c834714ed00a6008800700162a546198a80803708640058011000e1b7415e801b2492232c8da945d005a05d400382bd27c2125410c800b00220af40168029000e1b7400d9249119646d496b92ab24e64cc4299803102560234000810b1519007e00f8006805b00a4003802d005f0234018402d800e1b7400d9249119646d496b9331151a2a5405992a114e900a604f8006803f2fc4045401b800e180c303809f007d0046008800700161b7410c87590062507446888cb10c24aac8da801f252e006c743858711064a841af8029155e1b7c04b8ac6805300c439e8219000e4cc49398a4b026a080c08092b3017a00b4196401b8432001c0058031283a232c8da801f252e1be495588d3264a004400d873d0dba00bc01482bd24e65174118813506be63a4c398203020202f40b18004805f001c0058031283a232c8da88d3264a004400d92d7057a00a65198cbf1581007e003800b006250744699325003e006e008800700161b7410c834b003629ec15e933114f200c4b93802b068221bcbfe99c280371be40fe834b00221cf4003800b0dba006c01883411ad6025c05e800102c645ba00dc011000e002c10c802b00a2072c94b4011800e002c36e821900620d04a0e88cb236a0044015801b0df24a5c06680531ad5006e0158a450cce377453c801b06964a3c96b835f0ad6011c9f3984f03010046003800b0062507446993250022007e5158cbf14fd006ec218a808023001c0058031283a232c8da83410dba1be494b8011006635ac96b875d0cb60d7c0038219283a2344402873d0052080c00d80f90106028401b801f056a050c196401f81f200bc2bf801e806f0a9c0038219283a234443086dd0dbe00dc01e960d012e2b7201ec097147900de26682dd012e000411c81211cad00a6003941d11a2218436e80290dbe00da019c007001600c4a0e88cb236a4a5c4688805068200cc513805314a24c3401bc09714ad00ce10c840100220d7c2b5875b000e002c018941d119646d437c88d111a6226410184150066088c24a8551006e002408c81a90bae0ee404481f6806f19e4200803700ad00ce00d835f0ad615dc0a286790532100420a8203028615c4003941d11a22014017936f00ad00be1af80070682002407c81192b3e007cc218ad914724c342538097014d007e1538007153e04545188ab3010e16540c98d9280230864003800b0062507446591b5252e1be415388d110160d0436e92610ec24efc94786050cb615ac2b884950802628c014836d00220c6c00f4029b192294a00fc0090df20a9c299873d0222020c0d482e905ce046c07182ed020e1f143d4839b03565e1c55a83af15c9004639e801104060db403e91548023294c0688a4a8017001c0058a4314ba4a5c46e879b27be29a2005c01f000e004400f80310056002a00fc00714d21b6c00f8a5f0922297200fc219000e29a499a88cb236a00a4537802f0066299400f820311a6226433c83bb012e1004c18805714c6610c8e88a6b006f10942b24033800e08645349335119646d436d802914de0af499892d714c629ac05992a114b900be521800714ba4a5c46e879b266a29a2014c64514ba001c0189473119646d494b8a430052) (ReplayFast.packedGroup 6 0xc2403c8219000e002c579947311a2218436a9241157a473407e81ce802b001c04b8af300620ceca3988d30fea213c54486d50bea296c18482ab1286251430f863700e601c40448a41155a2b840f780bf0466021cb3c95bb2ef604d4b888139026e0d7c0c68191031e1e4c03f817f1c6e1fecc5f828880270194008c01500720064008808b0036304c00a80070432007409e91f3000e022c00988d0803b022c0068739000e1b5431d8a8d123a247c55a82ab0cba5fac0188a4b03660cec57e8a9f11a6234446583c7009228c200dc019002a0034003801101161b5410c863b003a492c00d801f29fe00e42b5802100ba2a3200fc015003a006c003801101161b54925801904320dc401888cb2556003400f8a752bb629e200fc00d000e18ec010801f1519008604586f311a2218400386d5027a026c740401f8b3e292a00ec0150032004410c803130ba00e4006808b000e18ec8f988d1119621848f6801d0b3e2a3461c8a92803b160c1b8835f001a001c52396030676502a00dc019000e004404586d50432492c53d8aaf11a21bcc09e825a8033005400680070022022c36a872f249623444308019138600e4010911d000e18ec52981f11529006600a80210dd2005424a8411000e004404586d52496234c01c886b1132003404580070c7619d42c289c309f606ec00c81f114a50056003801101161b5410c863b00161cbc54489451286003c07b91f311a6234444c886b10c2006c266801d15d2671cab397ab2f2200540b5867d035a048c16b851308e247dca2881950f410076008800b1512001c00780f70036022c8f986d50c761c2c00e801f287212541c5805d1539007e008800b1512001c00780f7003615ac0a9401d8022002c5448007001e03dc00d82ab27022a7200dc08b0432001c8f988d110c2218c29986d500162af4743813d092e3a0461882d909c5004600380110ef6002c10c803100362a7455e823d11964aacaed8acb0802128439d88d310d62a2431d859f02a219e419d83010dd2568407f801f0e060efc0848273096e011400e837500be0abc05680230e4e5adcb7a8ae108ce04c4a8d8683047639f413740238e061cb425d9170803f002c008877b043200c400d8a9d157a001c11e88cb2556576c56591ed06762a24574801f06aa29040f78889026a4b14556823715c1007e00580110ef62ba4ad082190062006c54e8abd000e08f446592ab2bb62b2c4698899151218ec2cf81510cf21bfc4a189450602007c00e81a926c90076250873b000e00c419d82ab18a20d7c1c18575148200741b4987c803f0cec31d859f05560c04a9387190e3647ec8c18c510a1214341af8383070a15d485f93530186032a00dc00b00221dec5448abd0dfe001c156941f0bfe296ca6a801b05c61c0c11e8ae911a606bc44c9364803756843bd800b283e296c55e8301000e1ba47438587006a03fc25984bb041608f438188d315d222640d7861b1ef2136c87440118ef60044382800b153a1cf4156836a80231dec008800700162a2456582ab093e00c46e3823d0676234c4658899255647b4a1283130ad6183c30a810b264e14fc57483b90d521742008c219000e002c3bd823d11a621ac8e898430aba2ba4b508aac8017002c0038025000e006c31d800b0022086400f803123562bf4469886b2a721aac53b401f8432001c005801b290a001c01891ab14f1006e00d800b0022086400f8097150a1d64184800714fe1b6c0118189018a4dfc46888cb11aa21848da87d523a2610c8e6855d150204d40188a7703924b5c043815e8047008c003401f8036002c0088007003e008e0398025000e29fc320875f0c56291200fc21900160c2400d8097000e29e40628a8514fe4cd436a88d110c2490200dc00b0456001a005c01100160864003801b0062007c0118029252e23743cd93df291a033451b40298432002c008801b0692007c250838b0dd6507c156800714a219049ef88d1012e221452b4023803e12841c586eb000e025c5428a7f06920ab432093df110a234200fc533000e08b400f8a791b721b6c53f401f8eb2507c2998007045a0544250838b001e1c0c0038367277e1b6ca158ad88037004410c800714ea1be400d863b0cbe2a4c36d8dbd036615ac9b78a8a8037025c0088a751532006c003811f1525006e54c8219151a142c2b880070daa29d437c807b002721848b040118036004c0058219000e007c15e81bd00c2004446e88cb28ba4b5c955835f24e604d4c4b8a75151a2a5437c92a1093e61c41e4809d15323e3c2839715301d007e0038a8f14f6507c526929711ba1e6c99a8ac08037001c00d822b14f5006e0098219005e001a009c007004a086400380130036007c53a86f915261b6c1188096803f002c009801b057a08640038097257604d4c4b977506be517446e879b27be001c07680308037002c00d80068027002c003801300372a3c53d941f149a4a5c46e879b01dd004e197800b0432001c15e801300362a64a5b8a8c8037001c3ac80f7283e006c09a91bd29821b54c91401b800e1d6407b8023003e01341568009312e5434195810306fe63ac16a40138eb203dc00380130036008ebba93db026a0d7ca60401b800e1d6407b938100361b6c36a8adc8037507c0038759237a04d4c4b835f23fa19240338a268027001c00f875901ee))) (q (ReplayFast.packedGroup 6 0xfc49b490631c0615ac54e813500160d24a0f82ad312e5dd40048a5b06560d7c520810504b9002e002803100062ab455e8007000247c456584970b7a191c53990a11511002601880030692625c0a78e6a800700c40028001000e158c001863b00122af48f88acb08fa125c570823d0db6234c46587f5255600342b582610a722a7430a800b07563e942198a4101020d0c8b3821b014a29ca005c003000e0014000823d11a64c940058ae0801b000c0038005000208f4469932515c2158c006813e8013000c0008563000a001c2bd8ae1047a234c9928009001b0eac005d70d0f1a2bca004c5212762177c37492ac800b000c32f80070c7600042c480050812158c23e800b001215eca1d804f29a21e341ca83bd004e018c09f81710dda0eac0e290c30a8646848a48cfd018e0f64091892d12564ffa005c0070002090400140098002000c0038009305223743cd93df296e1e3456e40098006001c55986db02822acc00080050ac6000c00488cb236a234c992970d30560eac2b5813e800b00042ce8001000a00263c68026800b001c0048005153e00048f894b71541001600489190002000c2bd8b09043e2a9400280268013000400180070f1a003c000878d004e1bb400386d50006197c31d80d926d615ac46988d110d62184bdf800700021624001878d004e1b549b588d3113216e4005806b12620022005c003000e000401386d53002162448f80098daa4dac469884f28de2344430886b30021bb431d8da705e2150c234815c800b1bb400391f3119646d493188d310d6226431d872f314208bcbd797b500760934054400380b2000600280010ef60492000c005001a000c00081ff0432001c36a800914ba297c51482ab26fe07bc05f88cb026a47b418688b906be290c4e1806f14c614ec5324009800e1b5410c8001000a00340018009001629d451582a9239602fc09a96a514f21bc4740806f14f5002e001800500020864004800d03fe004c00596a50021002e005800706c2289c32485150a165a945254013800e1b54002800d000600040ff87450432001400089c3000e1b5446888610dbe28c46b68ab28023001c36a80128017001c36a800d0016270c0088013945a2a348e593950dbd004600386d5267622fc36f98f11461002e15380070daa002cb8187e6801700340038a2d1c02472a004c00d03fe01941af80070daa0034c7b88d1119621848f6988514ea54d45154001800a003400180070012015401886d300020194045800b0116001c8f988d110c200e4c42808a8017001c8f988d31132003452e8a5f0bea290c1b895b129fe06a4bd78a6a80131dec002c003001600145708297000d0016002800b1512000c539800900261cec15380070dba002c10c803106825074469884f00222a742fa8a5b051a2cac11d88010c6e01cc32b808106d25134556835f08d6563cc6d4011800e00c4a0e88d311321b74005801101ae002c0158a5b0cc2001c31d8015043100460158a5b03fa1cec00840138006002c5398a89054e001c0c68012802b06cc5564013a45600c2004c0050006002c5398a89000e1b74197834b153a17d452d81f9001208d41dd4009800e000c0058a7315120d2c54e832f0dba17d452d867900162a24003834b153a0cbc0018a730dba17d452d81f9071a00141ef8bf300162ab4544800706962a74197800314e61b7410c80310bea296ca0e88d310d6001439d853306d204a4007846b15c21a4457487030212610c17180f101b6580c05683bf0892024c02f837901f66392002c003001629cc54482a7000e1b7410c8acb00120cbc1c6801306962a74018814b2e221d142fa88cb0a76296c95591ed157a19e40fc9425226a15ac1af849f021660cc13a800523f6058c26089d28027002c52080070006004c5394009800e002c0018a7315120a9c004809715e6060c00a8a412c1a2b8200ac007001629cc36e8015155a01dc1fd8a9d029a17d400b8a5a802b001c700940e80130864003800b15962a240018a732a52234c465884f23da002454e814d1172296c00a828d002e2ab423598fd010208ec0c680ba802f0f1cb2897111a890056005800314e6001ca948a4114e635b4570400980160024520800b14e6001c009cd2715c1002639e800b14e6001ca9488d50f3a232c95588d310d6226442781fd00620d040158a5b001200462f08671266e2ba2004c00b0056296c330821915962ab40b18a1f08d60eb42b5916504fe016c00b99e501aa0382001c0130022002c003809715e603dc36a801b11a2218400a800b0026002454e80070022507c0018349055a2a2416a971529aa0064018945303c6314200dc23d000d00661c28349055a4aa4005941f14b6025c0038019016a03f4191803106862904039853105362b8403a88ef15d100661a48097019608641a4804d016a04bc01884bb00d264ec8b24003800e002c009801100122a74a0f8a5b012e2bcc36a80f7069201341568a8900625c9cc768003148219241a181eb291a234c46887f510c2005416a9715031a31448e1821d070a2ab4040806900e2012c08e401585d61c52004c0070016004c008809715e61b541848a890556002410c8031067651cc2fa88cb14b64aac8f6801500322b2cb8880df226a0c4c05f856b06be07a452080b106aa5f3c0a392028033001c01880970676) (q (ReplayFast.packedGroup 1 0xc0048ae08007001c0028003155a250c0008589099a087c584826d004d002600386db006200140018aad047a232c95588d30ff2000455e91f11596) (ReplayFast.packedGroup 0 0x21dfc0008059000a)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok40005 : (runProg 6 (evenMask 217) (s40005,get4 s40005 0) p40005).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit112466.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H1_R1_H2_R1_H3_R1_H3_R1_H1_R1_H2_R1.H3 := by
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
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z13 := (m.upC 0 0 [4, 16] (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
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
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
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
  have Z152 := (m.upC 3 0 [7, 11] (by decide))
  have Z153 := (m.upC 3 0 [7, 19] (by decide))
  have Z154 := (m.upC 3 0 [7, 35] (by decide))
  have Z156 := (m.upC 3 0 [11, 35] (by decide))
  have Z158 := (m.lowC 3 0 [2, 1, 7, 11, 19, 35] (by decide))
  have Z160 := (m.upC 3 1 [2, 7] (by decide))
  have Z161 := (m.upC 3 1 [2, 11] (by decide))
  have Z162 := (m.upC 3 1 [2, 19] (by decide))
  have Z163 := (m.upC 3 1 [2, 35] (by decide))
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
  have Z188 := (m.upC 4 0 [6, 0, 36] (by decide))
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
  have Z236 := (m.upC 5 0 [4, 13, 21] (by decide))
  have Z243 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z248 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z249 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z250 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z251 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z254 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z257 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z258 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z264 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z270 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z275 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z276 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z277 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z279 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z280 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z281 := (m.sepC 6 (by decide))
  have Z303 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z304 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z306 := (m.lowC 6 0 [7, 2, 14, 22, 38] (by decide))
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
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z402 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z405 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z421 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z422 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z427 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z428 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z430 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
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
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z543 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z551 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z554 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z555 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z563 := (m.upC 11 0 [15, 3, 27] (by decide))
  have Z564 := (m.upC 11 0 [15, 3, 43] (by decide))
  have Z566 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z577 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z581 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z583 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z586 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z587 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z590 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z592 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z605 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z607 := (m.upC 12 0 [13, 4, 28] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z648 := (m.lowC 12 1 [13, 14, 8, 28, 44] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z650 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z655 := (m.upC 13 0 [12, 15, 29] (by decide))
  have Z660 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z666 := (m.upC 13 0 [15, 5, 29] (by decide))
  have Z674 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z773 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z784 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z803 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z825 := (m.upC 16 0 [18, 24, 0] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z851 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z854 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z871 := (m.upC 17 0 [16, 21, 49] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z891 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z892 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z932 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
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
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1030 := (m.upC 20 0 [21, 16, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1033 := (m.upC 20 0 [21, 4, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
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
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1090 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1093 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1116 := (m.upC 21 1 [23, 29, 5] (by decide))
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
  have Z1134 := (m.upC 22 0 [23, 18, 30] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1138 := (m.upC 22 0 [23, 30, 54] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1150 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1152 := (m.lowC 22 0 [23, 20, 18, 6, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1163 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1166 := (m.upC 22 1 [20, 18, 30] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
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
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1208 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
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
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1320 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1334 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1344 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1346 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1347 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1352 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1353 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1409 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1410 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1419 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
  have Z1420 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1450 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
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
  have Z1522 := (m.lowC 29 0 [28, 31, 25, 21, 61] (by decide))
  have Z1526 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1537 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1576 := (m.lowC 30 0 [31, 28, 26, 14, 62] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1636 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1639 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1645 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1648 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1651 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1668 := (m.upC 32 0 [33, 40, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1700 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1718 := (m.upC 33 0 [32, 37, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1802 := (m.upC 34 1 [32, 38, 42] (by decide))
  have Z1803 := (m.upC 34 1 [32, 38, 50] (by decide))
  have Z1805 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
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
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1862 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1877 := (m.upC 36 0 [37, 32, 52] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1888 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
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
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1952 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1964 := (m.upC 37 1 [39, 45, 53] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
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
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2011 := (m.upC 38 1 [39, 46, 54] (by decide))
  have Z2012 := (m.upC 38 1 [39, 46, 6] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2014 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2018 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2020 := (m.upC 38 1 [34, 46, 54] (by decide))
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
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2046 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2060 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2062 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2066 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2100 := (m.upC 40 0 [44, 32, 56] (by decide))
  have Z2102 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2105 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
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
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2169 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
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
  have Z2189 := (m.sepC 42 (by decide))
  have Z2190 := (m.upC 42 0 [43, 40, 46] (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2193 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2195 := (m.upC 42 0 [43, 46, 58] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2200 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2202 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2216 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2221 := (m.upC 42 1 [43, 46, 58] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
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
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2263 := (m.lowC 43 0 [42, 41, 47, 35, 59] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2265 := (m.lowC 43 0 [42, 41, 47, 59, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2308 := (m.upC 44 0 [46, 40, 12] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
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
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2375 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2376 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2379 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2380 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2382 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2385 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2388 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2391 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2398 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2426 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2432 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2435 := (m.upC 46 1 [47, 38, 62] (by decide))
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
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2482 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2483 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2484 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2486 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2488 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2490 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2491 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2492 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2494 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2495 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2496 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2497 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2499 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2500 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2502 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2544 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2550 := (m.upC 48 1 [52, 56, 32] (by decide))
  have Z2551 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2580 := (m.upC 49 0 [57, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2637 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2639 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2644 := (m.upC 50 1 [51, 54, 58] (by decide))
  have Z2647 := (m.upC 50 1 [51, 58, 34] (by decide))
  have Z2648 := (m.upC 50 1 [51, 58, 18] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2659 := (m.upC 50 1 [58, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2662 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2697 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2698 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2699 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2700 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2701 := (m.upC 51 1 [50, 59, 19] (by decide))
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
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2759 := (m.upC 53 0 [52, 49, 37] (by decide))
  have Z2760 := (m.upC 53 0 [52, 49, 21] (by decide))
  have Z2761 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2763 := (m.upC 53 0 [52, 37, 21] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2789 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2807 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2810 := (m.upC 54 0 [55, 52, 22] (by decide))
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
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2890 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2893 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2894 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2902 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2905 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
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
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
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
  have Z3068 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3083 := (m.upC 59 1 [58, 63, 51] (by decide))
  have Z3084 := (m.upC 59 1 [58, 63, 43] (by decide))
  have Z3085 := (m.upC 59 1 [58, 63, 27] (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3089 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3090 := (m.upC 59 1 [57, 63, 43] (by decide))
  have Z3091 := (m.upC 59 1 [57, 63, 27] (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3110 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3116 := (m.upC 60 0 [62, 56, 52] (by decide))
  have Z3122 := (m.upC 60 0 [56, 52, 44] (by decide))
  have Z3123 := (m.upC 60 0 [56, 52, 28] (by decide))
  have Z3136 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3142 := (m.upC 60 1 [62, 56, 52] (by decide))
  have Z3148 := (m.upC 60 1 [56, 52, 44] (by decide))
  have Z3149 := (m.upC 60 1 [56, 52, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3195 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3196 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3197 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3242 := (m.upC 62 1 [63, 58, 54] (by decide))
  have Z3243 := (m.upC 62 1 [63, 58, 46] (by decide))
  have Z3244 := (m.upC 62 1 [63, 58, 30] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3308 := (m.upC 63 1 [59, 55, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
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
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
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
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3599 := (m.bitC 29 1 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3679 := (m.bitC 37 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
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
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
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
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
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
  have Z3973 := (m.poolC true [13, 14] [1] 0 0 (by decide))
  have Z3975 := (m.poolC true [13, 14] [2] 0 0 (by decide))
  have Z3976 := (m.poolC true [13, 14] [2] 0 1 (by decide))
  have Z3984 := (m.poolC true [13, 22] [2] 0 1 (by decide))
  have Z4003 := (m.poolC true [13, 37] [2] 0 0 (by decide))
  have Z4004 := (m.poolC true [13, 37] [2] 0 1 (by decide))
  have Z4016 := (m.poolC true [13, 42] [2] 0 1 (by decide))
  have Z4021 := (m.poolC true [13, 47] [1] 0 0 (by decide))
  have Z4023 := (m.poolC true [13, 47] [2] 0 0 (by decide))
  have Z4024 := (m.poolC true [13, 47] [2] 0 1 (by decide))
  have Z4028 := (m.poolC true [13, 49] [2] 0 1 (by decide))
  have Z4032 := (m.poolC true [13, 50] [2] 0 1 (by decide))
  have Z4040 := (m.poolC true [13, 59] [2] 0 1 (by decide))
  have Z4041 := (m.poolC true [13, 61] [1] 0 0 (by decide))
  have Z4043 := (m.poolC true [13, 61] [2] 0 0 (by decide))
  have Z4044 := (m.poolC true [13, 61] [2] 0 1 (by decide))
  have Z4052 := (m.poolC true [14, 21] [2] 0 1 (by decide))
  have Z4053 := (m.poolC true [14, 22] [1] 0 0 (by decide))
  have Z4056 := (m.poolC true [14, 22] [2] 0 1 (by decide))
  have Z4059 := (m.poolC true [14, 25] [2] 0 0 (by decide))
  have Z4060 := (m.poolC true [14, 25] [2] 0 1 (by decide))
  have Z4061 := (m.poolC true [14, 26] [1] 0 0 (by decide))
  have Z4063 := (m.poolC true [14, 26] [2] 0 0 (by decide))
  have Z4064 := (m.poolC true [14, 26] [2] 0 1 (by decide))
  have Z4068 := (m.poolC true [14, 28] [2] 0 1 (by decide))
  have Z4073 := (m.poolC true [14, 37] [1] 0 0 (by decide))
  have Z4076 := (m.poolC true [14, 37] [2] 0 1 (by decide))
  have Z4085 := (m.poolC true [14, 42] [1] 0 0 (by decide))
  have Z4087 := (m.poolC true [14, 42] [2] 0 0 (by decide))
  have Z4088 := (m.poolC true [14, 42] [2] 0 1 (by decide))
  have Z4092 := (m.poolC true [14, 44] [2] 0 1 (by decide))
  have Z4093 := (m.poolC true [14, 47] [1] 0 0 (by decide))
  have Z4095 := (m.poolC true [14, 47] [2] 0 0 (by decide))
  have Z4096 := (m.poolC true [14, 47] [2] 0 1 (by decide))
  have Z4097 := (m.poolC true [14, 49] [1] 0 0 (by decide))
  have Z4099 := (m.poolC true [14, 49] [2] 0 0 (by decide))
  have Z4100 := (m.poolC true [14, 49] [2] 0 1 (by decide))
  have Z4103 := (m.poolC true [14, 50] [2] 0 0 (by decide))
  have Z4104 := (m.poolC true [14, 50] [2] 0 1 (by decide))
  have Z4108 := (m.poolC true [14, 55] [2] 0 1 (by decide))
  have Z4109 := (m.poolC true [14, 59] [1] 0 0 (by decide))
  have Z4111 := (m.poolC true [14, 59] [2] 0 0 (by decide))
  have Z4112 := (m.poolC true [14, 59] [2] 0 1 (by decide))
  have Z4113 := (m.poolC true [14, 61] [1] 0 0 (by decide))
  have Z4115 := (m.poolC true [14, 61] [2] 0 0 (by decide))
  have Z4116 := (m.poolC true [14, 61] [2] 0 1 (by decide))
  have Z4117 := (m.poolC true [14, 62] [1] 0 0 (by decide))
  have Z4119 := (m.poolC true [14, 62] [2] 0 0 (by decide))
  have Z4120 := (m.poolC true [14, 62] [2] 0 1 (by decide))
  have Z4127 := (m.poolC true [21, 25] [2] 0 0 (by decide))
  have Z4159 := (m.poolC true [21, 44] [2] 0 0 (by decide))
  have Z4171 := (m.poolC true [21, 50] [2] 0 0 (by decide))
  have Z4219 := (m.poolC true [22, 42] [2] 0 0 (by decide))
  have Z4232 := (m.poolC true [22, 49] [2] 0 1 (by decide))
  have Z4245 := (m.poolC true [22, 61] [1] 0 0 (by decide))
  have Z4247 := (m.poolC true [22, 61] [2] 0 0 (by decide))
  have Z4252 := (m.poolC true [22, 62] [2] 0 1 (by decide))
  have Z4344 := (m.poolC true [26, 47] [2] 0 1 (by decide))
  have Z4365 := (m.poolC true [26, 62] [1] 0 0 (by decide))
  have Z4367 := (m.poolC true [26, 62] [2] 0 0 (by decide))
  have Z4368 := (m.poolC true [26, 62] [2] 0 1 (by decide))
  have Z4483 := (m.poolC true [37, 44] [2] 0 0 (by decide))
  have Z4593 := (m.poolC true [42, 47] [1] 0 0 (by decide))
  have Z4596 := (m.poolC true [42, 47] [2] 0 1 (by decide))
  have Z4612 := (m.poolC true [42, 59] [2] 0 1 (by decide))
  have Z4652 := (m.poolC true [47, 49] [2] 0 1 (by decide))
  have Z4656 := (m.poolC true [47, 50] [2] 0 1 (by decide))
  have Z4668 := (m.poolC true [47, 61] [2] 0 1 (by decide))
  have Z4672 := (m.poolC true [47, 62] [2] 0 1 (by decide))
  have Z4708 := (m.poolC true [50, 62] [2] 0 1 (by decide))
  have Z4733 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [13, 14, 22] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [13, 14, 25] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [13, 14, 26] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [13, 14, 28] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [13, 14, 37] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [13, 14, 44] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [13, 14, 49] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [13, 14, 50] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [13, 14, 55] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [13, 14, 59] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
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
  have Z4776 := (m.poolC true [13, 22, 44] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [13, 22, 49] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [13, 22, 59] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [13, 22, 62] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [13, 26, 61] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [13, 37, 49] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [13, 37, 50] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [13, 42, 49] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [13, 44, 49] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [13, 49, 61] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [13, 50, 61] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [13, 50, 62] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [14, 21, 25] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [14, 21, 26] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [14, 21, 28] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [14, 21, 42] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [14, 21, 44] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [14, 21, 49] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [14, 21, 50] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [14, 21, 59] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [14, 22, 25] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [14, 22, 26] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [14, 22, 28] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [14, 22, 37] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [14, 22, 42] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [14, 22, 44] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [14, 22, 49] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [14, 22, 50] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [14, 22, 59] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [14, 25, 26] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [14, 25, 28] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [14, 25, 37] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [14, 25, 42] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [14, 25, 44] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [14, 25, 49] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [14, 25, 50] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [14, 25, 55] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [14, 25, 59] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [14, 25, 61] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [14, 25, 62] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [14, 26, 28] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [14, 26, 37] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [14, 26, 42] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [14, 26, 44] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [14, 26, 49] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [14, 26, 50] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [14, 26, 55] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [14, 26, 59] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [14, 26, 61] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [14, 28, 37] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [14, 28, 42] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [14, 28, 44] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [14, 28, 47] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [14, 28, 49] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [14, 28, 50] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [14, 28, 55] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [14, 28, 59] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [14, 28, 61] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [14, 28, 62] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [14, 37, 42] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [14, 37, 44] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [14, 37, 47] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [14, 37, 50] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [14, 37, 55] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [14, 37, 59] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [14, 42, 44] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [14, 42, 47] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [14, 42, 49] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [14, 42, 50] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [14, 42, 55] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [14, 42, 59] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [14, 42, 61] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [14, 42, 62] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [14, 44, 47] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [14, 44, 49] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [14, 44, 50] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [14, 44, 55] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [14, 44, 59] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [14, 44, 61] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [14, 44, 62] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [14, 47, 49] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [14, 47, 50] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [14, 47, 55] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [14, 47, 59] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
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
  have Z5058 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [21, 22, 42] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [21, 22, 44] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [21, 22, 49] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [21, 42, 49] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [21, 42, 50] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [21, 44, 61] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [21, 47, 50] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [21, 49, 61] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [21, 50, 55] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [21, 50, 62] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [22, 25, 26] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [22, 25, 28] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [22, 25, 37] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [22, 25, 42] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [22, 25, 49] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [22, 25, 62] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [22, 26, 28] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [22, 26, 37] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [22, 28, 37] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [22, 28, 42] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [22, 28, 44] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [22, 28, 47] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [22, 28, 49] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [22, 28, 59] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [22, 28, 62] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [22, 37, 44] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [22, 37, 49] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [22, 37, 59] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [22, 37, 62] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [22, 42, 44] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [22, 42, 49] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [22, 42, 59] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [22, 42, 61] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [22, 42, 62] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [22, 44, 47] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [22, 44, 49] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [22, 44, 55] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [22, 44, 59] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [22, 44, 61] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [22, 44, 62] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [22, 47, 49] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [22, 47, 50] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [22, 49, 55] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [22, 49, 59] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [22, 49, 61] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [22, 49, 62] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [22, 50, 55] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [22, 50, 61] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [22, 50, 62] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [22, 59, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [25, 28, 42] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [25, 37, 49] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 61] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 61] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [25, 59, 61] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [26, 28, 42] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 61] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [26, 37, 44] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [26, 37, 49] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [26, 42, 49] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 61] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 61] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 61, 62] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [37, 44, 49] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [37, 49, 61] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [37, 49, 62] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [42, 49, 55] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [42, 49, 62] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 61] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 59, 61] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 61] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [44, 50, 59] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 55, 61] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 61, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 61] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 55, 62] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 55, 61] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [50, 55, 62] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 61, 62] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [5, 6] [48] 1 0 (by decide))
  have Z5962 := (m.poolC false [5, 10] [48] 1 0 (by decide))
  have Z5966 := (m.poolC false [5, 12] [48] 1 0 (by decide))
  have Z5970 := (m.poolC false [5, 15] [48] 1 0 (by decide))
  have Z5974 := (m.poolC false [5, 17] [48] 1 0 (by decide))
  have Z5978 := (m.poolC false [5, 18] [48] 1 0 (by decide))
  have Z5982 := (m.poolC false [5, 23] [48] 1 0 (by decide))
  have Z5985 := (m.poolC false [5, 27] [48] 0 0 (by decide))
  have Z5986 := (m.poolC false [5, 27] [48] 1 0 (by decide))
  have Z5989 := (m.poolC false [5, 29] [48] 0 0 (by decide))
  have Z5990 := (m.poolC false [5, 29] [48] 1 0 (by decide))
  have Z5991 := (m.poolC false [5, 29] [60] 0 0 (by decide))
  have Z5992 := (m.poolC false [5, 29] [60] 0 1 (by decide))
  have Z5998 := (m.poolC false [5, 33] [48] 1 0 (by decide))
  have Z6002 := (m.poolC false [5, 34] [48] 1 0 (by decide))
  have Z6006 := (m.poolC false [5, 39] [48] 1 0 (by decide))
  have Z6010 := (m.poolC false [5, 43] [48] 1 0 (by decide))
  have Z6014 := (m.poolC false [5, 45] [48] 1 0 (by decide))
  have Z6016 := (m.poolC false [5, 45] [60] 0 1 (by decide))
  have Z6018 := (m.poolC false [5, 46] [48] 1 0 (by decide))
  have Z6022 := (m.poolC false [5, 51] [48] 1 0 (by decide))
  have Z6034 := (m.poolC false [6, 10] [48] 1 0 (by decide))
  have Z6042 := (m.poolC false [6, 15] [48] 1 0 (by decide))
  have Z6044 := (m.poolC false [6, 15] [60] 0 1 (by decide))
  have Z6050 := (m.poolC false [6, 18] [48] 1 0 (by decide))
  have Z6054 := (m.poolC false [6, 23] [48] 1 0 (by decide))
  have Z6056 := (m.poolC false [6, 23] [60] 0 1 (by decide))
  have Z6058 := (m.poolC false [6, 27] [48] 1 0 (by decide))
  have Z6068 := (m.poolC false [6, 30] [60] 0 1 (by decide))
  have Z6070 := (m.poolC false [6, 33] [48] 1 0 (by decide))
  have Z6074 := (m.poolC false [6, 34] [48] 1 0 (by decide))
  have Z6078 := (m.poolC false [6, 39] [48] 1 0 (by decide))
  have Z6082 := (m.poolC false [6, 43] [48] 1 0 (by decide))
  have Z6084 := (m.poolC false [6, 43] [60] 0 1 (by decide))
  have Z6086 := (m.poolC false [6, 45] [48] 1 0 (by decide))
  have Z6088 := (m.poolC false [6, 45] [60] 0 1 (by decide))
  have Z6094 := (m.poolC false [6, 51] [48] 1 0 (by decide))
  have Z6170 := (m.poolC false [10, 12] [48] 1 0 (by decide))
  have Z6174 := (m.poolC false [10, 15] [48] 1 0 (by decide))
  have Z6176 := (m.poolC false [10, 15] [60] 0 1 (by decide))
  have Z6178 := (m.poolC false [10, 17] [48] 1 0 (by decide))
  have Z6182 := (m.poolC false [10, 18] [48] 1 0 (by decide))
  have Z6186 := (m.poolC false [10, 23] [48] 1 0 (by decide))
  have Z6188 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6190 := (m.poolC false [10, 27] [48] 1 0 (by decide))
  have Z6194 := (m.poolC false [10, 29] [48] 1 0 (by decide))
  have Z6198 := (m.poolC false [10, 30] [48] 1 0 (by decide))
  have Z6200 := (m.poolC false [10, 30] [60] 0 1 (by decide))
  have Z6202 := (m.poolC false [10, 33] [48] 1 0 (by decide))
  have Z6206 := (m.poolC false [10, 34] [48] 1 0 (by decide))
  have Z6210 := (m.poolC false [10, 39] [48] 1 0 (by decide))
  have Z6214 := (m.poolC false [10, 43] [48] 1 0 (by decide))
  have Z6218 := (m.poolC false [10, 45] [48] 1 0 (by decide))
  have Z6220 := (m.poolC false [10, 45] [60] 0 1 (by decide))
  have Z6222 := (m.poolC false [10, 46] [48] 1 0 (by decide))
  have Z6226 := (m.poolC false [10, 51] [48] 1 0 (by decide))
  have Z6234 := (m.poolC false [12, 15] [48] 1 0 (by decide))
  have Z6238 := (m.poolC false [12, 17] [48] 1 0 (by decide))
  have Z6242 := (m.poolC false [12, 18] [48] 1 0 (by decide))
  have Z6246 := (m.poolC false [12, 23] [48] 1 0 (by decide))
  have Z6248 := (m.poolC false [12, 23] [60] 0 1 (by decide))
  have Z6250 := (m.poolC false [12, 27] [48] 1 0 (by decide))
  have Z6254 := (m.poolC false [12, 29] [48] 1 0 (by decide))
  have Z6256 := (m.poolC false [12, 29] [60] 0 1 (by decide))
  have Z6257 := (m.poolC false [12, 30] [48] 0 0 (by decide))
  have Z6262 := (m.poolC false [12, 33] [48] 1 0 (by decide))
  have Z6266 := (m.poolC false [12, 34] [48] 1 0 (by decide))
  have Z6270 := (m.poolC false [12, 39] [48] 1 0 (by decide))
  have Z6274 := (m.poolC false [12, 43] [48] 1 0 (by decide))
  have Z6278 := (m.poolC false [12, 45] [48] 1 0 (by decide))
  have Z6280 := (m.poolC false [12, 45] [60] 0 1 (by decide))
  have Z6282 := (m.poolC false [12, 46] [48] 1 0 (by decide))
  have Z6286 := (m.poolC false [12, 51] [48] 1 0 (by decide))
  have Z6294 := (m.poolC false [15, 17] [48] 1 0 (by decide))
  have Z6298 := (m.poolC false [15, 18] [48] 1 0 (by decide))
  have Z6300 := (m.poolC false [15, 18] [60] 0 1 (by decide))
  have Z6302 := (m.poolC false [15, 23] [48] 1 0 (by decide))
  have Z6304 := (m.poolC false [15, 23] [60] 0 1 (by decide))
  have Z6306 := (m.poolC false [15, 27] [48] 1 0 (by decide))
  have Z6308 := (m.poolC false [15, 27] [60] 0 1 (by decide))
  have Z6310 := (m.poolC false [15, 29] [48] 1 0 (by decide))
  have Z6312 := (m.poolC false [15, 29] [60] 0 1 (by decide))
  have Z6314 := (m.poolC false [15, 30] [48] 1 0 (by decide))
  have Z6318 := (m.poolC false [15, 33] [48] 1 0 (by decide))
  have Z6322 := (m.poolC false [15, 34] [48] 1 0 (by decide))
  have Z6326 := (m.poolC false [15, 39] [48] 1 0 (by decide))
  have Z6328 := (m.poolC false [15, 39] [60] 0 1 (by decide))
  have Z6330 := (m.poolC false [15, 43] [48] 1 0 (by decide))
  have Z6332 := (m.poolC false [15, 43] [60] 0 1 (by decide))
  have Z6334 := (m.poolC false [15, 45] [48] 1 0 (by decide))
  have Z6336 := (m.poolC false [15, 45] [60] 0 1 (by decide))
  have Z6338 := (m.poolC false [15, 46] [48] 1 0 (by decide))
  have Z6340 := (m.poolC false [15, 46] [60] 0 1 (by decide))
  have Z6342 := (m.poolC false [15, 51] [48] 1 0 (by decide))
  have Z6350 := (m.poolC false [17, 18] [48] 1 0 (by decide))
  have Z6354 := (m.poolC false [17, 23] [48] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 27] [48] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 29] [48] 1 0 (by decide))
  have Z6370 := (m.poolC false [17, 33] [48] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 34] [48] 1 0 (by decide))
  have Z6378 := (m.poolC false [17, 39] [48] 1 0 (by decide))
  have Z6382 := (m.poolC false [17, 43] [48] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 45] [48] 1 0 (by decide))
  have Z6388 := (m.poolC false [17, 45] [60] 0 1 (by decide))
  have Z6394 := (m.poolC false [17, 51] [48] 1 0 (by decide))
  have Z6402 := (m.poolC false [18, 23] [48] 1 0 (by decide))
  have Z6406 := (m.poolC false [18, 27] [48] 1 0 (by decide))
  have Z6410 := (m.poolC false [18, 29] [48] 1 0 (by decide))
  have Z6414 := (m.poolC false [18, 30] [48] 1 0 (by decide))
  have Z6416 := (m.poolC false [18, 30] [60] 0 1 (by decide))
  have Z6418 := (m.poolC false [18, 33] [48] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 34] [48] 1 0 (by decide))
  have Z6426 := (m.poolC false [18, 39] [48] 1 0 (by decide))
  have Z6430 := (m.poolC false [18, 43] [48] 1 0 (by decide))
  have Z6434 := (m.poolC false [18, 45] [48] 1 0 (by decide))
  have Z6442 := (m.poolC false [18, 51] [48] 1 0 (by decide))
  have Z6450 := (m.poolC false [23, 27] [48] 1 0 (by decide))
  have Z6454 := (m.poolC false [23, 29] [48] 1 0 (by decide))
  have Z6456 := (m.poolC false [23, 29] [60] 0 1 (by decide))
  have Z6460 := (m.poolC false [23, 30] [60] 0 1 (by decide))
  have Z6462 := (m.poolC false [23, 33] [48] 1 0 (by decide))
  have Z6466 := (m.poolC false [23, 34] [48] 1 0 (by decide))
  have Z6470 := (m.poolC false [23, 39] [48] 1 0 (by decide))
  have Z6474 := (m.poolC false [23, 43] [48] 1 0 (by decide))
  have Z6478 := (m.poolC false [23, 45] [48] 1 0 (by decide))
  have Z6480 := (m.poolC false [23, 45] [60] 0 1 (by decide))
  have Z6486 := (m.poolC false [23, 51] [48] 1 0 (by decide))
  have Z6494 := (m.poolC false [27, 29] [48] 1 0 (by decide))
  have Z6498 := (m.poolC false [27, 30] [48] 1 0 (by decide))
  have Z6500 := (m.poolC false [27, 30] [60] 0 1 (by decide))
  have Z6502 := (m.poolC false [27, 33] [48] 1 0 (by decide))
  have Z6510 := (m.poolC false [27, 39] [48] 1 0 (by decide))
  have Z6514 := (m.poolC false [27, 43] [48] 1 0 (by decide))
  have Z6518 := (m.poolC false [27, 45] [48] 1 0 (by decide))
  have Z6520 := (m.poolC false [27, 45] [60] 0 1 (by decide))
  have Z6526 := (m.poolC false [27, 51] [48] 1 0 (by decide))
  have Z6534 := (m.poolC false [29, 30] [48] 1 0 (by decide))
  have Z6538 := (m.poolC false [29, 33] [48] 1 0 (by decide))
  have Z6542 := (m.poolC false [29, 34] [48] 1 0 (by decide))
  have Z6546 := (m.poolC false [29, 39] [48] 1 0 (by decide))
  have Z6548 := (m.poolC false [29, 39] [60] 0 1 (by decide))
  have Z6550 := (m.poolC false [29, 43] [48] 1 0 (by decide))
  have Z6552 := (m.poolC false [29, 43] [60] 0 1 (by decide))
  have Z6553 := (m.poolC false [29, 45] [48] 0 0 (by decide))
  have Z6554 := (m.poolC false [29, 45] [48] 1 0 (by decide))
  have Z6556 := (m.poolC false [29, 45] [60] 0 1 (by decide))
  have Z6562 := (m.poolC false [29, 51] [48] 1 0 (by decide))
  have Z6570 := (m.poolC false [30, 33] [48] 1 0 (by decide))
  have Z6578 := (m.poolC false [30, 39] [48] 1 0 (by decide))
  have Z6582 := (m.poolC false [30, 43] [48] 1 0 (by decide))
  have Z6588 := (m.poolC false [30, 45] [60] 0 1 (by decide))
  have Z6594 := (m.poolC false [30, 51] [48] 1 0 (by decide))
  have Z6602 := (m.poolC false [33, 34] [48] 1 0 (by decide))
  have Z6606 := (m.poolC false [33, 39] [48] 1 0 (by decide))
  have Z6610 := (m.poolC false [33, 43] [48] 1 0 (by decide))
  have Z6614 := (m.poolC false [33, 45] [48] 1 0 (by decide))
  have Z6618 := (m.poolC false [33, 46] [48] 1 0 (by decide))
  have Z6622 := (m.poolC false [33, 51] [48] 1 0 (by decide))
  have Z6630 := (m.poolC false [34, 39] [48] 1 0 (by decide))
  have Z6634 := (m.poolC false [34, 43] [48] 1 0 (by decide))
  have Z6638 := (m.poolC false [34, 45] [48] 1 0 (by decide))
  have Z6642 := (m.poolC false [34, 46] [48] 1 0 (by decide))
  have Z6646 := (m.poolC false [34, 51] [48] 1 0 (by decide))
  have Z6654 := (m.poolC false [39, 43] [48] 1 0 (by decide))
  have Z6656 := (m.poolC false [39, 43] [60] 0 1 (by decide))
  have Z6658 := (m.poolC false [39, 45] [48] 1 0 (by decide))
  have Z6660 := (m.poolC false [39, 45] [60] 0 1 (by decide))
  have Z6662 := (m.poolC false [39, 46] [48] 1 0 (by decide))
  have Z6664 := (m.poolC false [39, 46] [60] 0 1 (by decide))
  have Z6666 := (m.poolC false [39, 51] [48] 1 0 (by decide))
  have Z6674 := (m.poolC false [43, 45] [48] 1 0 (by decide))
  have Z6676 := (m.poolC false [43, 45] [60] 0 1 (by decide))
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
  have Z6721 := (m.poolC false [5, 6, 29] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [5, 6, 30] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [5, 6, 43] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [5, 6, 46] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [5, 10, 12] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [5, 10, 15] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [5, 10, 18] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [5, 10, 23] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [5, 10, 27] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [5, 10, 29] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [5, 10, 30] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [5, 10, 33] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [5, 10, 43] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [5, 10, 45] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [5, 10, 46] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [5, 12, 23] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [5, 12, 29] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [5, 12, 45] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [5, 15, 45] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [5, 17, 30] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [5, 17, 45] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [5, 17, 46] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [5, 18, 29] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [5, 18, 30] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [5, 18, 43] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [5, 18, 45] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [5, 18, 46] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [5, 23, 30] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [5, 23, 46] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [5, 27, 30] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [5, 27, 45] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [5, 29, 30] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [5, 29, 34] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [5, 29, 43] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [5, 29, 46] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [5, 30, 39] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [5, 30, 43] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [5, 30, 45] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [5, 30, 46] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [5, 39, 45] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [5, 39, 46] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [5, 43, 45] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [5, 45, 46] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [5, 45, 51] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [5, 46, 51] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [6, 10, 12] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [6, 10, 15] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [6, 10, 17] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [6, 10, 18] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [6, 10, 23] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [6, 10, 29] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [6, 10, 34] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [6, 10, 43] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [6, 10, 45] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [6, 12, 15] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [6, 12, 45] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [6, 15, 18] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [6, 15, 27] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [6, 15, 29] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [6, 15, 43] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [6, 15, 45] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [6, 15, 51] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [6, 17, 29] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [6, 18, 29] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [6, 18, 34] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [6, 18, 43] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [6, 18, 45] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [6, 18, 46] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [6, 23, 27] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [6, 23, 29] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [6, 23, 30] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [6, 23, 43] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [6, 23, 45] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [6, 23, 46] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [6, 23, 51] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [6, 27, 30] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [6, 27, 43] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [6, 29, 39] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [6, 29, 43] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [6, 29, 45] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [6, 29, 46] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [6, 29, 51] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [6, 30, 43] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [6, 30, 45] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [6, 30, 46] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [6, 33, 51] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [6, 34, 51] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [6, 39, 45] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [6, 39, 51] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [6, 43, 45] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [6, 43, 46] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [6, 45, 46] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [6, 45, 51] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [6, 46, 51] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [10, 12, 15] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [10, 12, 18] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [10, 12, 43] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [10, 12, 45] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [10, 15, 17] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [10, 15, 18] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 29] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [10, 15, 30] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [10, 15, 33] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 45] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [10, 15, 46] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [10, 17, 33] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [10, 17, 45] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 29] [] 0 0 (by decide))
  have Z7219 := (m.poolC false [10, 18, 33] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [10, 18, 39] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [10, 18, 43] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [10, 18, 45] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [10, 18, 46] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [10, 18, 51] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [10, 23, 29] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [10, 23, 33] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [10, 23, 45] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [10, 23, 51] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [10, 27, 29] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 27, 45] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 29, 30] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 29, 34] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [10, 29, 39] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 29, 43] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 29, 45] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 29, 46] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [10, 30, 33] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [10, 30, 39] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 45] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 45] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [10, 39, 45] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [10, 39, 46] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [10, 43, 45] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [10, 43, 46] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 45, 46] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [10, 45, 51] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [10, 46, 51] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 23] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 45] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [12, 15, 51] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [12, 17, 45] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 29] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [12, 18, 30] [] 0 0 (by decide))
  have Z7327 := (m.poolC false [12, 18, 43] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [12, 18, 45] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [12, 23, 27] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 23, 29] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [12, 23, 33] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 23, 39] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [12, 23, 43] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [12, 23, 45] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [12, 27, 29] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [12, 27, 30] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [12, 27, 39] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [12, 27, 43] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [12, 27, 45] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 29, 39] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 29, 43] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 29, 45] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [12, 29, 46] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [12, 29, 51] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [12, 30, 39] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [12, 30, 43] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [12, 30, 45] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 30, 46] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [12, 30, 51] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [12, 33, 45] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [12, 34, 45] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [12, 39, 45] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [12, 39, 51] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [12, 43, 45] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [12, 43, 46] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [12, 45, 46] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [12, 45, 51] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [12, 46, 51] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [15, 17, 30] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [15, 17, 33] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 45] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 29] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [15, 18, 30] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [15, 18, 43] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 18, 45] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 23, 29] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [15, 23, 30] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [15, 23, 45] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [15, 23, 46] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 27, 29] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 27, 45] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 29, 30] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 29, 39] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 29, 43] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 29, 45] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 29, 46] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 29, 51] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [15, 30, 33] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [15, 30, 34] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 30, 43] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 45] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 30, 46] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 30, 51] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 33, 45] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 34, 45] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 39, 45] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 43, 45] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 45, 46] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 45, 51] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 46, 51] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 23, 45] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 23, 46] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 27, 45] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 29, 30] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 29, 43] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 29, 46] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 30, 45] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 30, 46] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 33, 45] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [17, 45, 46] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 45, 51] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [17, 46, 51] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 23, 29] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [18, 23, 45] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [18, 23, 46] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 27, 45] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 29, 30] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 29, 39] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 29, 43] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 29, 45] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 29, 46] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 30, 39] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 30, 45] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [18, 30, 46] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [18, 39, 45] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [18, 39, 46] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [18, 43, 45] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [18, 43, 46] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 45, 46] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 45, 51] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [18, 46, 51] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 27, 29] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [23, 27, 45] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 29, 30] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [23, 29, 34] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 29, 39] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 29, 43] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 29, 45] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [23, 29, 46] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [23, 29, 51] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 30, 45] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 30, 46] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [23, 30, 51] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 39, 45] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 39, 46] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 43, 45] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [23, 43, 46] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [23, 45, 46] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [23, 45, 51] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [23, 46, 51] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [27, 29, 30] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [27, 29, 39] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [27, 29, 43] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [27, 29, 45] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [27, 30, 45] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [27, 30, 46] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [27, 39, 45] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [27, 39, 46] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [27, 43, 45] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [27, 45, 46] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [27, 45, 51] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [27, 46, 51] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [29, 30, 39] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [29, 30, 43] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [29, 30, 45] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [29, 30, 46] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [29, 30, 51] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [29, 33, 39] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [29, 33, 43] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [29, 34, 43] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [29, 34, 45] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [29, 34, 46] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [29, 39, 43] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [29, 39, 45] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [29, 39, 46] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [29, 39, 51] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [29, 43, 45] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [29, 43, 46] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [29, 45, 46] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [29, 45, 51] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [29, 46, 51] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [30, 33, 51] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [30, 34, 46] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [30, 34, 51] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [30, 39, 43] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [30, 39, 45] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [30, 39, 46] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [30, 39, 51] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 43, 45] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [30, 43, 46] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [30, 43, 51] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [30, 45, 46] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [30, 45, 51] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [34, 39, 45] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 43, 45] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 45, 46] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [39, 43, 45] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [39, 45, 46] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [39, 45, 51] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [39, 46, 51] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [43, 45, 46] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [43, 45, 51] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [43, 46, 51] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [45, 46, 51] [] 0 0 (by decide))
  intro h15 h46 h52 h64 h74 h78 h79 h91 h96 h103 h106 h114 h128
  have u15 := negOk (f:=f) (i:=15) (fun eq => h15 ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mp eq))
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u74 := posOk (f:=f) (i:=74) ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mpr h74)
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u103 := posOk (f:=f) (i:=103) ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mpr h103)
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u114 := negOk (f:=f) (i:=114) (fun eq => h114 ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := posOk (f:=f) (i:=128) ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mpr h128)
  have u1 := Z1
  have u65 := Z2
  have u4 := Z141
  have u68 := Z142
  have u10 := (R u74 Z440 74)
  have u32 := (R u96 Z1606 96)
  have u39 := (R u103 Z1977 103)
  have u42 := (R u106 Z2136 106)
  have u53 := Z2719
  have u117 := Z2720
  have u57 := Z2912
  have u121 := Z2913
  have u66 := (R u74 (R u68 (R u65 Z63 65) 68) 74)
  have good : Claims4 f s40005 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z3548,(R Z7368 u52 52),(R u1 Z4 1)⟩,⟨(R u117 Z1062 117),(R Z4882 u78 78),(R u117 Z1062 117),(R u117 Z1062 117)⟩,⟨(R u117 (R u103 Z1911 103) 117),(R Z5446 u91 91),(R u117 (R u103 Z1911 103) 117),(R u117 (R u103 Z1911 103) 117)⟩,⟨(R Z2718 u114 114),(R Z6622 u52 52),(R Z2718 u114 114),(R Z2718 u114 114)⟩⟩,⟨⟨Z228,Z3761,(R Z7483 u46 46),Z228⟩,⟨Z1186,(R (R (R Z4961 u15 15) u79 79) u91 91),Z1186,Z1186⟩,⟨(R u103 Z2060 103),Z5801,(R u103 Z2060 103),(R u103 Z2060 103)⟩,⟨(R Z2883 u64 64),Z6800,(R Z2883 u64 64),(R Z2883 u64 64)⟩⟩,⟨⟨(R (R u74 (R Z487 u66 66) 74) u78 78),(R Z4041 u78 78),Z7646,(R (R u74 (R Z487 u66 66) 74) u78 78)⟩,⟨(R u96 Z1433 96),Z5071,(R u96 Z1433 96),(R u96 Z1433 96)⟩,⟨Z2239,Z6070,Z2239,Z2239⟩,⟨(R u121 Z3026 121),Z6949,(R u121 Z3026 121),(R u121 Z3026 121)⟩⟩,⟨⟨(R u65 Z843 65),(R (R (R Z4743 u15 15) u78 78) u79 79),(R Z7785 u52 52),(R u65 Z843 65)⟩,⟨(R u96 Z1640 96),Z5250,(R u96 Z1640 96),(R u96 Z1640 96)⟩,⟨Z2439,(R Z6342 u52 52),Z2439,Z2439⟩,⟨(R u128 Z3301 128),Z7230,(R u128 Z3301 128),(R u128 Z3301 128)⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3595,(R Z7409 u52 52),(R u65 Z30 65)⟩,⟨Z1105,(R Z4901 u78 78),Z1105,Z1105⟩,⟨Z1962,(R Z5485 u91 91),Z1962,Z1962⟩,⟨(R u117 Z2741 117),Z6680,(R u117 Z2741 117),(R u117 Z2741 117)⟩⟩,⟨⟨(R (R Z280 u66 66) u78 78),Z3806,Z7526,(R (R Z280 u66 66) u78 78)⟩,⟨(R u96 Z1228 96),(R (R Z4994 u15 15) u79 79),(R u96 Z1228 96),(R u96 Z1228 96)⟩,⟨(R u121 (R u106 Z2115 106) 121),Z5831,(R u121 (R u106 Z2115 106) 121),(R u121 (R u106 Z2115 106) 121)⟩,⟨(R u57 Z2914 57),(R Z6825 u46 46),(R u57 Z2914 57),(R u57 Z2914 57)⟩⟩,⟨⟨(R u4 Z564 4),(R (R Z4088 u15 15) u79 79),(R Z7682 u46 46),(R u4 Z564 4)⟩,⟨Z1485,Z5113,Z1485,Z1485⟩,⟨(R u106 Z2269 106),Z6194,(R u106 Z2269 106),(R u106 Z2269 106)⟩,⟨(R u128 Z3089 128),Z6995,(R u128 Z3089 128),(R u128 Z3089 128)⟩⟩,⟨⟨(R (R Z913 u66 66) u114 114),(R Z4764 u78 78),(R (R Z7838 u46 46) u52 52),(R (R Z913 u66 66) u114 114)⟩,⟨(R u1 Z1672 1),(R Z5292 u114 114),(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨(R u128 Z2486 128),Z6416,(R u128 Z2486 128),(R u128 Z2486 128)⟩,⟨Z3351,Z7257,Z3351,Z3351⟩⟩⟩,⟨⟨⟨(R u4 Z152 4),Z3645,(R Z7432 u52 52),(R u4 Z152 4)⟩,⟨Z1126,(R (R Z4920 u15 15) u79 79),Z1126,Z1126⟩,⟨(R u103 Z2007 103),Z5531,(R u103 Z2007 103),(R u103 Z2007 103)⟩,⟨(R u53 Z2758 53),Z6748,(R u53 Z2758 53),(R u53 Z2758 53)⟩⟩,⟨⟨(R u4 Z347 4),Z3860,Z7578,(R u4 Z347 4)⟩,⟨(R Z1313 u10 10),(R (R (R Z5030 u15 15) u79 79) u114 114),(R Z1313 u10 10),(R Z1313 u10 10)⟩,⟨(R u106 (R u74 Z2178 74) 106),Z5865,(R u106 (R u74 Z2178 74) 106),(R u106 (R u74 Z2178 74) 106)⟩,⟨(R u121 Z2937 121),(R Z6852 u46 46),(R u121 Z2937 121),(R u121 Z2937 121)⟩⟩,⟨⟨(R Z625 u15 15),(R (R Z4116 u15 15) u79 79),(R Z7723 u46 46),(R Z625 u15 15)⟩,⟨Z1519,Z5171,Z1519,Z1519⟩,⟨Z2321,Z6250,Z2321,Z2321⟩,⟨(R (R Z3179 u46 46) u64 64),(R Z7034 u52 52),(R (R Z3179 u46 46) u64 64),(R (R Z3179 u46 46) u64 64)⟩⟩,⟨⟨(R Z968 u91 91),(R Z4787 u78 78),(R Z968 u91 91),(R Z968 u91 91)⟩,⟨Z1799,(R Z5313 u91 91),Z1799,Z1799⟩,⟨(R u121 (R u117 Z2544 117) 121),(R Z6480 u46 46),(R u121 (R u117 Z2544 117) 121),(R u121 (R u117 Z2544 117) 121)⟩,⟨Z3388,Z7295,Z3388,Z3388⟩⟩⟩,⟨⟨⟨Z175,Z3699,Z7454,Z175⟩,⟨Z1158,(R (R Z4940 u15 15) u79 79),Z1158,Z1158⟩,⟨(R u103 Z2027 103),(R Z5681 u114 114),(R u103 Z2027 103),(R u103 Z2027 103)⟩,⟨(R u53 Z2810 53),Z6774,(R u53 Z2810 53),(R u53 Z2810 53)⟩⟩,⟨⟨(R u1 Z398 1),Z3884,(R Z7619 u46 46),(R u1 Z398 1)⟩,⟨Z1352,(R (R (R Z5046 u15 15) u79 79) u114 114),Z1352,Z1352⟩,⟨Z2207,Z5998,Z2207,Z2207⟩,⟨(R u121 (R u106 Z2975 106) 121),Z6904,(R u121 (R u106 Z2975 106) 121),(R u121 (R u106 Z2975 106) 121)⟩⟩,⟨⟨(R (R Z677 u10 10) u46 46),Z4483,Z7751,(R (R Z677 u10 10) u46 46)⟩,⟨Z1564,(R Z5202 u114 114),Z1564,Z1564⟩,⟨Z2382,Z6304,Z2382,Z2382⟩,⟨(R Z3234 u64 64),(R Z7198 u46 46),(R Z3234 u64 64),(R Z3234 u64 64)⟩⟩,⟨⟨(R u68 Z1013 68),(R Z4824 u78 78),(R u68 Z1013 68),(R u68 Z1013 68)⟩,⟨(R u68 Z1854 68),Z5393,(R u68 Z1854 68),(R u68 Z1854 68)⟩,⟨Z2659,Z6550,Z2659,Z2659⟩,⟨Z3488,Z7338,Z3488,Z3488⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z3570,(R Z7386 u52 52),(R u1 Z11 1)⟩,⟨(R u117 Z1069 117),(R Z4887 u78 78),(R u117 Z1069 117),(R u117 Z1069 117)⟩,⟨Z1924,(R Z5451 u91 91),Z1924,Z1924⟩,⟨(R u53 Z2725 53),Z6642,(R u53 Z2725 53),(R u53 Z2725 53)⟩⟩,⟨⟨Z249,Z3776,(R Z7499 u52 52),Z249⟩,⟨(R Z1207 u32 32),(R (R (R Z4965 u15 15) u79 79) u91 91),(R Z1207 u32 32),(R Z1207 u32 32)⟩,⟨Z2068,Z5808,Z2068,Z2068⟩,⟨Z2891,Z6807,Z2891,Z2891⟩⟩,⟨⟨Z517,(R (R Z4053 u15 15) u79 79),(R Z7650 u52 52),Z517⟩,⟨Z1447,Z5080,Z1447,Z1447⟩,⟨Z2247,Z6084,Z2247,Z2247⟩,⟨(R u121 Z3037 121),(R Z6967 u46 46),(R u121 Z3037 121),(R u121 Z3037 121)⟩⟩,⟨⟨(R u65 Z854 65),(R (R (R Z4747 u15 15) u78 78) u79 79),(R Z7791 u46 46),(R u65 Z854 65)⟩,⟨(R u128 (R u96 Z1645 96) 128),Z5277,(R u128 (R u96 Z1645 96) 128),(R u128 (R u96 Z1645 96) 128)⟩,⟨Z2454,Z6362,Z2454,Z2454⟩,⟨(R u128 Z3307 128),(R Z7236 u52 52),(R u128 Z3307 128),(R u128 Z3307 128)⟩⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u66 66),Z3601,Z7414,(R (R u65 Z34 65) u66 66)⟩,⟨Z1113,(R (R Z4905 u15 15) u79 79),Z1113,Z1113⟩,⟨Z1966,(R Z5493 u91 91),Z1966,Z1966⟩,⟨(R u117 Z2745 117),(R (R Z6694 u46 46) u52 52),(R u117 Z2745 117),(R u117 Z2745 117)⟩⟩,⟨⟨(R (R Z306 u15 15) u39 39),Z3828,Z7536,(R (R Z306 u15 15) u39 39)⟩,⟨(R u57 Z1242 57),(R (R Z4999 u15 15) u79 79),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨(R u121 Z2123 121),Z5837,(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨(R u57 Z2921 57),Z6833,(R u57 Z2921 57),(R u57 Z2921 57)⟩⟩,⟨⟨(R u68 Z581 68),(R (R Z4096 u15 15) u79 79),Z7691,(R u68 Z581 68)⟩,⟨Z1497,Z5135,Z1497,Z1497⟩,⟨Z2273,Z6206,Z2273,Z2273⟩,⟨(R u128 Z3096 128),(R Z6999 u52 52),(R u128 Z3096 128),(R u128 Z3096 128)⟩⟩,⟨⟨Z917,(R Z4768 u78 78),(R Z7846 u52 52),Z917⟩,⟨Z1706,(R Z5299 u114 114),Z1706,Z1706⟩,⟨Z2491,Z6430,Z2491,Z2491⟩,⟨Z3357,Z7262,Z3357,Z3357⟩⟩⟩,⟨⟨⟨(R u4 Z158 4),Z3671,Z7438,(R u4 Z158 4)⟩,⟨Z1130,(R (R Z4925 u15 15) u79 79),Z1130,Z1130⟩,⟨(R u103 Z2012 103),Z5565,(R u103 Z2012 103),(R u103 Z2012 103)⟩,⟨(R u53 Z2762 53),Z6752,(R u53 Z2762 53),(R u53 Z2762 53)⟩⟩,⟨⟨(R u68 Z361 68),Z3868,(R Z7584 u46 46),(R u68 Z361 68)⟩,⟨(R u74 Z1320 74),(R (R Z5034 u15 15) u79 79),(R u74 Z1320 74),(R u74 Z1320 74)⟩,⟨(R u106 (R u74 Z2182 74) 106),Z5962,(R u106 (R u74 Z2182 74) 106),(R u106 (R u74 Z2182 74) 106)⟩,⟨(R u121 Z2941 121),Z6864,(R u121 Z2941 121),(R u121 Z2941 121)⟩⟩,⟨⟨(R (R Z647 u78 78) u79 79),Z4127,(R (R Z7728 u46 46) u52 52),(R (R Z647 u78 78) u79 79)⟩,⟨(R u96 Z1527 96),Z5177,(R u96 Z1527 96),(R u96 Z1527 96)⟩,⟨Z2328,Z6262,Z2328,Z2328⟩,⟨(R Z3183 u46 46),Z7183,(R Z3183 u46 46),(R Z3183 u46 46)⟩⟩,⟨⟨(R u4 Z976 4),(R Z4794 u78 78),(R u4 Z976 4),(R u4 Z976 4)⟩,⟨(R u103 Z1808 103),Z5328,(R u103 Z1808 103),(R u103 Z1808 103)⟩,⟨(R Z2581 u52 52),Z6500,(R Z2581 u52 52),(R Z2581 u52 52)⟩,⟨Z3427,(R Z7303 u46 46),Z3427,Z3427⟩⟩⟩,⟨⟨⟨(R u1 Z188 1),Z3729,Z7458,(R u1 Z188 1)⟩,⟨Z1166,(R (R (R Z4946 u15 15) u79 79) u114 114),Z1166,Z1166⟩,⟨Z2042,Z5691,Z2042,Z2042⟩,⟨(R u117 Z2833 117),Z6781,(R u117 Z2833 117),(R u117 Z2833 117)⟩⟩,⟨⟨(R u74 (R u65 Z418 65) 74),(R (R (R Z3975 u15 15) u78 78) u79 79),Z7624,(R u74 (R u65 Z418 65) 74)⟩,⟨Z1367,(R (R Z5050 u15 15) u79 79),Z1367,Z1367⟩,⟨Z2220,(R Z6014 u46 46),Z2220,Z2220⟩,⟨(R u121 (R u106 Z2982 106) 121),Z6912,(R u121 (R u106 Z2982 106) 121),(R u121 (R u106 Z2982 106) 121)⟩⟩,⟨⟨(R (R Z779 u15 15) u32 32),(R Z4652 u114 114),(R Z7757 u52 52),(R (R Z779 u15 15) u32 32)⟩,⟨(R (R Z1576 u15 15) u32 32),(R Z5215 u91 91),(R (R Z1576 u15 15) u32 32),(R (R Z1576 u15 15) u32 32)⟩,⟨(R Z2398 u78 78),Z6312,(R Z2398 u78 78),(R Z2398 u78 78)⟩,⟨(R u128 Z3243 128),Z7207,(R u128 Z3243 128),(R u128 Z3243 128)⟩⟩,⟨⟨Z1023,(R (R Z4843 u78 78) u114 114),Z1023,Z1023⟩,⟨(R u68 Z1863 68),Z5399,(R u68 Z1863 68),(R u68 Z1863 68)⟩,⟨Z2663,(R Z6556 u46 46),Z2663,Z2663⟩,⟨Z3498,Z7347,Z3498,Z3498⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3582,(R (R Z7393 u46 46) u52 52),(R u1 Z15 1)⟩,⟨Z1087,(R (R Z4891 u78 78) u114 114),Z1087,Z1087⟩,⟨(R Z1945 u46 46),(R (R Z5475 u91 91) u114 114),(R Z1945 u46 46),(R Z1945 u46 46)⟩,⟨(R u53 Z2731 53),(R Z6658 u46 46),(R u53 Z2731 53),(R u53 Z2731 53)⟩⟩,⟨⟨Z257,Z3783,(R Z7508 u46 46),Z257⟩,⟨(R u96 Z1213 96),(R (R Z4972 u15 15) u79 79),(R u96 Z1213 96),(R u96 Z1213 96)⟩,⟨Z2076,Z5814,Z2076,Z2076⟩,⟨Z2897,(R Z6814 u46 46),Z2897,Z2897⟩⟩,⟨⟨(R Z543 u91 91),(R (R (R Z4061 u15 15) u79 79) u91 91),(R Z7665 u52 52),(R Z543 u91 91)⟩,⟨Z1471,Z5086,Z1471,Z1471⟩,⟨Z2252,Z6170,Z2252,Z2252⟩,⟨Z3068,Z6973,Z3068,Z3068⟩⟩,⟨⟨Z877,(R Z4751 u78 78),(R Z7810 u52 52),Z877⟩,⟨(R u96 Z1649 96),Z5283,(R u96 Z1649 96),(R u96 Z1649 96)⟩,⟨Z2472,Z6382,Z2472,Z2472⟩,⟨(R u128 Z3311 128),(R Z7244 u46 46),(R u128 Z3311 128),(R u128 Z3311 128)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z89 1) 4),Z3611,Z7423,(R u4 (R u1 Z89 1) 4)⟩,⟨Z1118,(R (R Z4912 u15 15) u79 79),Z1118,Z1118⟩,⟨Z1971,(R Z5502 u91 91),Z1971,Z1971⟩,⟨(R u117 Z2750 117),Z6717,(R u117 Z2750 117),(R u117 Z2750 117)⟩⟩,⟨⟨(R Z328 u79 79),Z3833,(R Z7561 u46 46),(R Z328 u79 79)⟩,⟨(R u121 Z1271 121),(R (R Z5022 u15 15) u79 79),(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨(R u106 (R u74 Z2166 74) 106),Z5845,(R u106 (R u74 Z2166 74) 106),(R u106 (R u74 Z2166 74) 106)⟩,⟨(R u57 Z2928 57),Z6841,(R u57 Z2928 57),(R u57 Z2928 57)⟩⟩,⟨⟨(R u68 Z590 68),(R (R Z4103 u15 15) u79 79),Z7699,(R u68 Z590 68)⟩,⟨Z1505,(R Z5159 u114 114),Z1505,Z1505⟩,⟨Z2293,(R Z6220 u46 46),Z2293,Z2293⟩,⟨(R u57 (R u53 Z3116 53) 57),(R Z7014 u52 52),(R u57 (R u53 Z3116 53) 57),(R u57 (R u53 Z3116 53) 57)⟩⟩,⟨⟨Z938,(R Z4777 u78 78),Z938,Z938⟩,⟨(R Z1736 u42 42),Z5303,(R Z1736 u42 42),(R Z1736 u42 42)⟩,⟨(R u128 Z2496 128),Z6454,(R u128 Z2496 128),(R u128 Z2496 128)⟩,⟨Z3375,(R Z7279 u46 46),Z3375,Z3375⟩⟩⟩,⟨⟨⟨(R u68 Z163 68),Z3677,(R Z7442 u52 52),(R u68 Z163 68)⟩,⟨Z1137,(R (R (R Z4931 u15 15) u79 79) u114 114),Z1137,Z1137⟩,⟨(R u103 Z2018 103),Z5571,(R u103 Z2018 103),(R u103 Z2018 103)⟩,⟨(R u117 Z2783 117),Z6756,(R u117 Z2783 117),(R u117 Z2783 117)⟩⟩,⟨⟨(R u68 Z371 68),Z3876,Z7592,(R u68 Z371 68)⟩,⟨(R u74 Z1331 74),(R (R Z5038 u15 15) u79 79),(R u74 Z1331 74),(R u74 Z1331 74)⟩,⟨Z2191,Z5978,Z2191,Z2191⟩,⟨(R u121 Z2945 121),(R Z6874 u46 46),(R u121 Z2945 121),(R u121 Z2945 121)⟩⟩,⟨⟨(R Z651 u79 79),(R Z4232 u114 114),(R Z7737 u46 46),(R Z651 u79 79)⟩,⟨Z1533,Z5183,Z1533,Z1533⟩,⟨Z2342,(R Z6278 u46 46),Z2342,Z2342⟩,⟨(R u128 Z3198 128),Z7190,(R u128 Z3198 128),(R u128 Z3198 128)⟩⟩,⟨⟨(R u4 Z987 4),(R Z4798 u78 78),(R u4 Z987 4),(R u4 Z987 4)⟩,⟨(R u4 Z1825 4),Z5338,(R u4 Z1825 4),(R u4 Z1825 4)⟩,⟨(R Z2634 u52 52),(R Z6518 u46 46),(R Z2634 u52 52),(R Z2634 u52 52)⟩,⟨Z3445,Z7322,Z3445,Z3445⟩⟩⟩,⟨⟨⟨(R u65 Z207 65),Z3737,(R Z7464 u46 46),(R u65 Z207 65)⟩,⟨Z1174,(R (R Z4950 u15 15) u79 79),Z1174,Z1174⟩,⟨Z2050,(R Z5696 u114 114),Z2050,Z2050⟩,⟨(R u117 (R u103 Z2844 103) 117),Z6788,(R u117 (R u103 Z2844 103) 117),(R u117 (R u103 Z2844 103) 117)⟩⟩,⟨⟨(R u65 Z427 65),(R Z4004 u78 78),Z7633,(R u65 Z427 65)⟩,⟨Z1404,(R (R Z5054 u15 15) u79 79),Z1404,Z1404⟩,⟨Z2224,Z6034,Z2224,Z2224⟩,⟨(R u57 Z3002 57),Z6933,(R u57 Z3002 57),(R u57 Z3002 57)⟩⟩,⟨⟨(R u96 Z803 96),Z4708,(R (R Z7764 u46 46) u52 52),(R u96 Z803 96)⟩,⟨(R u96 Z1588 96),Z5223,(R u96 Z1588 96),(R u96 Z1588 96)⟩,⟨Z2407,Z6326,Z2407,Z2407⟩,⟨Z3263,Z7220,Z3263,Z3263⟩⟩,⟨⟨(R u53 Z1033 53),(R Z4847 u78 78),(R u53 Z1033 53),(R u53 Z1033 53)⟩,⟨(R u53 Z1879 53),Z5415,(R u53 Z1879 53),(R u53 Z1879 53)⟩,⟨Z2699,Z6582,Z2699,Z2699⟩,⟨Z3528,Z7357,Z3528,Z3528⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3589,Z7400,(R u65 Z25 65)⟩,⟨Z1098,(R Z4896 u78 78),Z1098,Z1098⟩,⟨Z1954,(R Z5479 u91 91),Z1954,Z1954⟩,⟨(R u117 Z2737 117),(R Z6666 u52 52),(R u117 Z2737 117),(R u117 Z2737 117)⟩⟩,⟨⟨(R (R Z275 u66 66) u78 78),Z3789,(R Z7518 u46 46),(R (R Z275 u66 66) u78 78)⟩,⟨Z1221,(R (R Z4976 u15 15) u79 79),Z1221,Z1221⟩,⟨(R u57 Z2100 57),Z5822,(R u57 Z2100 57),(R u57 Z2100 57)⟩,⟨(R u128 Z2903 128),Z6819,(R u128 Z2903 128),(R u128 Z2903 128)⟩⟩,⟨⟨(R u4 Z551 4),(R (R Z4073 u15 15) u79 79),Z7675,(R u4 Z551 4)⟩,⟨Z1478,(R Z5101 u91 91),Z1478,Z1478⟩,⟨(R Z2265 u42 42),Z6182,(R Z2265 u42 42),(R Z2265 u42 42)⟩,⟨(R u128 Z3083 128),Z6979,(R u128 Z3083 128),(R u128 Z3083 128)⟩⟩,⟨⟨Z892,(R Z4756 u78 78),(R Z7827 u46 46),Z892⟩,⟨(R u96 Z1653 96),Z5288,(R u96 Z1653 96),(R u96 Z1653 96)⟩,⟨Z2481,Z6402,Z2481,Z2481⟩,⟨Z3327,Z7251,Z3327,Z3327⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z115 65) 68),Z3635,Z7428,(R u68 (R u65 Z115 65) 68)⟩,⟨Z1122,(R (R Z4916 u15 15) u79 79),Z1122,Z1122⟩,⟨Z1975,(R Z5508 u91 91),Z1975,Z1975⟩,⟨(R u53 Z2754 53),Z6722,(R u53 Z2754 53),(R u53 Z2754 53)⟩⟩,⟨⟨(R u4 Z340 4),Z3841,Z7573,(R u4 Z340 4)⟩,⟨Z1288,(R (R Z5026 u15 15) u79 79),Z1288,Z1288⟩,⟨(R u106 Z2174 106),(R Z5856 u114 114),(R u106 Z2174 106),(R u106 Z2174 106)⟩,⟨(R u121 Z2933 121),Z6845,(R u121 Z2933 121),(R u121 Z2933 121)⟩⟩,⟨⟨Z607,(R (R Z4111 u15 15) u79 79),Z7718,Z607⟩,⟨Z1509,Z5163,Z1509,Z1509⟩,⟨(R Z2316 u46 46),Z6238,(R Z2316 u46 46),(R Z2316 u46 46)⟩,⟨(R u121 (R u117 Z3142 117) 121),(R Z7027 u46 46),(R u121 (R u117 Z3142 117) 121),(R u121 (R u117 Z3142 117) 121)⟩⟩,⟨⟨Z956,(R Z4782 u78 78),Z956,Z956⟩,⟨Z1765,Z5309,Z1765,Z1765⟩,⟨(R u128 Z2500 128),Z6466,(R u128 Z2500 128),(R u128 Z2500 128)⟩,⟨Z3382,(R Z7285 u52 52),Z3382,Z3382⟩⟩⟩,⟨⟨⟨(R u68 Z171 68),Z3691,(R Z7449 u46 46),(R u68 Z171 68)⟩,⟨Z1151,(R (R Z4935 u15 15) u79 79),Z1151,Z1151⟩,⟨(R u103 Z2023 103),Z5586,(R u103 Z2023 103),(R u103 Z2023 103)⟩,⟨(R Z2805 u114 114),Z6767,(R Z2805 u114 114),(R Z2805 u114 114)⟩⟩,⟨⟨(R u68 Z378 68),Z3880,(R Z7601 u46 46),(R u68 Z378 68)⟩,⟨Z1344,(R (R (R Z5042 u15 15) u79 79) u114 114),Z1344,Z1344⟩,⟨Z2196,Z5989,Z2196,Z2196⟩,⟨(R u57 Z2950 57),(R Z6881 u52 52),(R u57 Z2950 57),(R u57 Z2950 57)⟩⟩,⟨⟨Z666,(R Z4344 u91 91),Z7743,Z666⟩,⟨(R u96 Z1541 96),(R Z5193 u91 91),(R u96 Z1541 96),(R u96 Z1541 96)⟩,⟨(R u106 Z2375 106),Z6294,(R u106 Z2375 106),(R u106 Z2375 106)⟩,⟨Z3211,Z7194,Z3211,Z3211⟩⟩,⟨⟨(R u68 Z1006 68),(R (R Z4811 u78 78) u91 91),(R u68 Z1006 68),(R u68 Z1006 68)⟩,⟨(R u4 Z1836 4),Z5383,(R u4 Z1836 4),(R u4 Z1836 4)⟩,⟨Z2644,Z6538,Z2644,Z2644⟩,⟨Z3469,Z7332,Z3469,Z3469⟩⟩⟩,⟨⟨⟨(R u65 Z214 65),Z3754,(R Z7472 u52 52),(R u65 Z214 65)⟩,⟨Z1179,(R (R (R Z4957 u15 15) u79 79) u91 91),Z1179,Z1179⟩,⟨Z2056,Z5706,Z2056,Z2056⟩,⟨(R u117 (R u103 Z2848 103) 117),Z6796,(R u117 (R u103 Z2848 103) 117),(R u117 (R u103 Z2848 103) 117)⟩⟩,⟨⟨(R u74 Z469 74),(R Z4024 u78 78),(R Z7641 u52 52),(R u74 Z469 74)⟩,⟨(R Z1419 u32 32),Z5061,(R Z1419 u32 32),(R Z1419 u32 32)⟩,⟨Z2234,Z6054,Z2234,Z2234⟩,⟨(R u57 Z3012 57),Z6940,(R u57 Z3012 57),(R u57 Z3012 57)⟩⟩,⟨⟨(R u1 Z814 1),(R (R (R (R Z4736 u15 15) u78 78) u79 79) u91 91),(R Z7780 u52 52),(R u1 Z814 1)⟩,⟨(R u128 (R u96 Z1636 96) 128),(R Z5229 u114 114),(R u128 (R u96 Z1636 96) 128),(R u128 (R u96 Z1636 96) 128)⟩,⟨(R u103 Z2429 103),(R Z6334 u46 46),(R u103 Z2429 103),(R u103 Z2429 103)⟩,⟨(R u128 Z3296 128),Z7224,(R u128 Z3296 128),(R u128 Z3296 128)⟩⟩,⟨⟨(R u117 Z1053 117),(R Z4875 u78 78),(R u117 Z1053 117),(R u117 Z1053 117)⟩,⟨(R u117 Z1903 117),(R Z5424 u91 91),(R u117 Z1903 117),(R u117 Z1903 117)⟩,⟨(R Z2714 u114 114),Z6606,(R Z2714 u114 114),(R Z2714 u114 114)⟩,⟨Z3540,Z7364,Z3540,Z3540⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3550,(R Z7373 u46 46),(R u1 Z5 1)⟩,⟨(R u117 Z1064 117),(R (R Z4883 u78 78) u114 114),(R u117 Z1064 117),(R u117 Z1064 117)⟩,⟨(R u117 (R u103 Z1913 103) 117),(R Z5447 u91 91),(R u117 (R u103 Z1913 103) 117),(R u117 (R u103 Z1913 103) 117)⟩,⟨(R u53 Z2721 53),Z6630,(R u53 Z2721 53),(R u53 Z2721 53)⟩⟩,⟨⟨Z236,Z3762,(R (R Z7484 u46 46) u52 52),Z236⟩,⟨Z1195,(R (R (R Z4962 u15 15) u79 79) u91 91),Z1195,Z1195⟩,⟨(R u103 Z2062 103),(R Z5803 u114 114),(R u103 Z2062 103),(R u103 Z2062 103)⟩,⟨(R (R Z2884 u52 52) u64 64),Z6801,(R (R Z2884 u52 52) u64 64),(R (R Z2884 u52 52) u64 64)⟩⟩,⟨⟨Z493,(R Z4043 u78 78),Z7647,Z493⟩,⟨(R u96 Z1438 96),Z5072,(R u96 Z1438 96),(R u96 Z1438 96)⟩,⟨Z2240,Z6074,Z2240,Z2240⟩,⟨(R u121 Z3027 121),Z6961,(R u121 Z3027 121),(R u121 Z3027 121)⟩⟩,⟨⟨(R u65 Z845 65),(R (R (R Z4744 u15 15) u78 78) u79 79),(R Z7787 u46 46),(R u65 Z845 65)⟩,⟨(R u128 (R u96 Z1641 96) 128),(R Z5252 u114 114),(R u128 (R u96 Z1641 96) 128),(R u128 (R u96 Z1641 96) 128)⟩,⟨(R u103 Z2441 103),Z6350,(R u103 Z2441 103),(R u103 Z2441 103)⟩,⟨(R u128 (R u96 Z3303 96) 128),Z7232,(R u128 (R u96 Z3303 96) 128),(R u128 (R u96 Z3303 96) 128)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3596,Z7411,(R u65 Z31 65)⟩,⟨Z1107,(R Z4902 u78 78),Z1107,Z1107⟩,⟨Z1963,(R Z5487 u91 91),Z1963,Z1963⟩,⟨(R u117 Z2742 117),(R Z6682 u52 52),(R u117 Z2742 117),(R u117 Z2742 117)⟩⟩,⟨⟨Z281,Z3823,Z7528,Z281⟩,⟨Z1231,(R (R Z4995 u15 15) u79 79),Z1231,Z1231⟩,⟨(R u121 (R u106 Z2117 106) 121),Z5833,(R u121 (R u106 Z2117 106) 121),(R u121 (R u106 Z2117 106) 121)⟩,⟨(R u57 Z2917 57),Z6826,(R u57 Z2917 57),(R u57 Z2917 57)⟩⟩,⟨⟨(R u4 Z566 4),(R (R Z4092 u15 15) u79 79),(R (R Z7683 u46 46) u52 52),(R u4 Z566 4)⟩,⟨Z1487,Z5114,Z1487,Z1487⟩,⟨(R u106 Z2270 106),Z6198,(R u106 Z2270 106),(R u106 Z2270 106)⟩,⟨(R u128 Z3090 128),Z6996,(R u128 Z3090 128),(R u128 Z3090 128)⟩⟩,⟨⟨(R (R Z914 u66 66) u114 114),(R Z4765 u78 78),(R Z7840 u52 52),(R (R Z914 u66 66) u114 114)⟩,⟨(R u65 Z1689 65),Z5293,(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨(R u128 Z2488 128),Z6418,(R u128 Z2488 128),(R u128 Z2488 128)⟩,⟨Z3352,Z7259,Z3352,Z3352⟩⟩⟩,⟨⟨⟨(R u4 Z153 4),Z3647,Z7434,(R u4 Z153 4)⟩,⟨Z1127,(R (R Z4921 u15 15) u79 79),Z1127,Z1127⟩,⟨(R u103 Z2008 103),Z5551,(R u103 Z2008 103),(R u103 Z2008 103)⟩,⟨(R u53 Z2759 53),Z6749,(R u53 Z2759 53),(R u53 Z2759 53)⟩⟩,⟨⟨(R u4 Z351 4),Z3861,Z7579,(R u4 Z351 4)⟩,⟨Z1316,(R (R Z5031 u15 15) u79 79),Z1316,Z1316⟩,⟨(R u106 Z2179 106),Z5867,(R u106 Z2179 106),(R u106 Z2179 106)⟩,⟨(R u121 Z2938 121),Z6853,(R u121 Z2938 121),(R u121 Z2938 121)⟩⟩,⟨⟨Z644,(R (R Z4117 u15 15) u79 79),Z7724,Z644⟩,⟨Z1520,Z5173,Z1520,Z1520⟩,⟨Z2322,Z6254,Z2322,Z2322⟩,⟨(R Z3180 u64 64),Z7173,(R Z3180 u64 64),(R Z3180 u64 64)⟩⟩,⟨⟨(R Z969 u91 91),(R Z4791 u78 78),(R Z969 u91 91),(R Z969 u91 91)⟩,⟨(R u103 Z1802 103),(R Z5319 u91 91),(R u103 Z1802 103),(R u103 Z1802 103)⟩,⟨(R u121 (R u117 Z2550 117) 121),(R Z6486 u52 52),(R u121 (R u117 Z2550 117) 121),(R u121 (R u117 Z2550 117) 121)⟩,⟨Z3422,Z7296,Z3422,Z3422⟩⟩⟩,⟨⟨⟨(R u1 Z176 1),Z3719,Z7455,(R u1 Z176 1)⟩,⟨Z1161,(R (R Z4943 u15 15) u79 79),Z1161,Z1161⟩,⟨(R u103 Z2028 103),Z5684,(R u103 Z2028 103),(R u103 Z2028 103)⟩,⟨(R u53 Z2817 53),(R Z6775 u46 46),(R u53 Z2817 53),(R u53 Z2817 53)⟩⟩,⟨⟨(R u1 Z402 1),Z3885,Z7620,(R u1 Z402 1)⟩,⟨Z1353,(R (R Z5047 u15 15) u79 79),Z1353,Z1353⟩,⟨Z2212,Z6002,Z2212,Z2212⟩,⟨(R u121 Z2976 121),Z6905,(R u121 Z2976 121),(R u121 Z2976 121)⟩⟩,⟨⟨Z758,Z4593,Z7754,Z758⟩,⟨Z1566,Z5207,Z1566,Z1566⟩,⟨(R u106 Z2385 106),Z6306,(R u106 Z2385 106),(R u106 Z2385 106)⟩,⟨(R Z3235 u64 64),Z7199,(R Z3235 u64 64),(R Z3235 u64 64)⟩⟩,⟨⟨(R u68 Z1015 68),(R Z4825 u78 78),(R u68 Z1015 68),(R u68 Z1015 68)⟩,⟨(R u68 Z1857 68),Z5395,(R u68 Z1857 68),(R u68 Z1857 68)⟩,⟨Z2660,Z6552,Z2660,Z2660⟩,⟨Z3489,(R Z7339 u46 46),Z3489,Z3489⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3575,(R Z7388 u46 46),(R u1 Z12 1)⟩,⟨Z1070,(R Z4888 u78 78),Z1070,Z1070⟩,⟨Z1925,(R Z5453 u91 91),Z1925,Z1925⟩,⟨(R u53 Z2726 53),(R Z6646 u52 52),(R u53 Z2726 53),(R u53 Z2726 53)⟩⟩,⟨⟨Z250,Z3778,Z7502,Z250⟩,⟨(R Z1208 u32 32),(R (R Z4967 u15 15) u79 79),(R Z1208 u32 32),(R Z1208 u32 32)⟩,⟨Z2070,Z5809,Z2070,Z2070⟩,⟨(R u128 Z2893 128),Z6808,(R u128 Z2893 128),(R u128 Z2893 128)⟩⟩,⟨⟨(R Z518 u15 15),(R (R Z4056 u15 15) u79 79),(R Z7656 u46 46),(R Z518 u15 15)⟩,⟨Z1450,Z5081,Z1450,Z1450⟩,⟨Z2248,(R Z6086 u46 46),Z2248,Z2248⟩,⟨(R u121 Z3039 121),Z6968,(R u121 Z3039 121),(R u121 Z3039 121)⟩⟩,⟨⟨Z859,(R (R (R Z4748 u15 15) u78 78) u79 79),(R (R Z7792 u46 46) u52 52),Z859⟩,⟨(R u96 Z1646 96),(R Z5279 u114 114),(R u96 Z1646 96),(R u96 Z1646 96)⟩,⟨Z2459,Z6370,Z2459,Z2459⟩,⟨(R u128 (R u96 Z3308 96) 128),Z7238,(R u128 (R u96 Z3308 96) 128),(R u128 (R u96 Z3308 96) 128)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z36 1) 4),Z3602,Z7418,(R u4 (R u1 Z36 1) 4)⟩,⟨Z1114,(R (R (R Z4906 u15 15) u79 79) u91 91),Z1114,Z1114⟩,⟨Z1968,(R (R Z5498 u91 91) u114 114),Z1968,Z1968⟩,⟨(R u117 Z2747 117),(R Z6702 u52 52),(R u117 Z2747 117),(R u117 Z2747 117)⟩⟩,⟨⟨Z310,Z3829,Z7540,Z310⟩,⟨(R u57 Z1248 57),(R (R Z5000 u15 15) u79 79),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨(R u121 Z2125 121),(R Z5838 u114 114),(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨(R u57 Z2922 57),Z6834,(R u57 Z2922 57),(R u57 Z2922 57)⟩⟩,⟨⟨(R u74 (R u68 Z583 68) 74),(R (R (R Z4097 u15 15) u79 79) u114 114),Z7692,(R u74 (R u68 Z583 68) 74)⟩,⟨Z1498,Z5136,Z1498,Z1498⟩,⟨Z2274,Z6210,Z2274,Z2274⟩,⟨(R u128 Z3097 128),Z7004,(R u128 Z3097 128),(R u128 Z3097 128)⟩⟩,⟨⟨Z926,(R Z4770 u78 78),(R (R Z7849 u46 46) u52 52),Z926⟩,⟨Z1712,(R Z5300 u114 114),Z1712,Z1712⟩,⟨(R u128 Z2492 128),(R Z6434 u46 46),(R u128 Z2492 128),(R u128 Z2492 128)⟩,⟨Z3359,(R Z7274 u46 46),Z3359,Z3359⟩⟩⟩,⟨⟨⟨(R u68 Z160 68),Z3672,Z7439,(R u68 Z160 68)⟩,⟨Z1131,(R (R Z4928 u15 15) u79 79),Z1131,Z1131⟩,⟨(R u103 Z2013 103),(R Z5566 u114 114),(R u103 Z2013 103),(R u103 Z2013 103)⟩,⟨(R u53 Z2763 53),Z6753,(R u53 Z2763 53),(R u53 Z2763 53)⟩⟩,⟨⟨(R u68 Z365 68),Z3873,(R Z7586 u52 52),(R u68 Z365 68)⟩,⟨(R u74 Z1322 74),(R (R Z5035 u15 15) u79 79),(R u74 Z1322 74),(R u74 Z1322 74)⟩,⟨(R u106 Z2183 106),Z5966,(R u106 Z2183 106),(R u106 Z2183 106)⟩,⟨(R u121 Z2942 121),(R Z6870 u46 46),(R u121 Z2942 121),(R u121 Z2942 121)⟩⟩,⟨⟨(R (R Z648 u78 78) u79 79),Z4159,(R Z7730 u52 52),(R (R Z648 u78 78) u79 79)⟩,⟨(R u96 Z1528 96),(R Z5179 u114 114),(R u96 Z1528 96),(R u96 Z1528 96)⟩,⟨Z2330,Z6266,Z2330,Z2330⟩,⟨(R u128 Z3195 128),(R Z7184 u46 46),(R u128 Z3195 128),(R u128 Z3195 128)⟩⟩,⟨⟨(R u4 Z978 4),(R Z4795 u78 78),(R u4 Z978 4),(R u4 Z978 4)⟩,⟨Z1815,Z5331,Z1815,Z1815⟩,⟨(R Z2582 u52 52),Z6502,(R Z2582 u52 52),(R Z2582 u52 52)⟩,⟨Z3428,(R Z7305 u52 52),Z3428,Z3428⟩⟩⟩,⟨⟨⟨(R u1 Z193 1),Z3732,(R Z7459 u52 52),(R u1 Z193 1)⟩,⟨Z1167,(R (R Z4947 u15 15) u79 79),Z1167,Z1167⟩,⟨Z2044,Z5692,Z2044,Z2044⟩,⟨(R u117 (R u103 Z2835 103) 117),Z6782,(R u117 (R u103 Z2835 103) 117),(R u117 (R u103 Z2835 103) 117)⟩⟩,⟨⟨(R u74 (R u65 Z421 65) 74),(R (R (R Z3976 u15 15) u78 78) u79 79),(R Z7627 u46 46),(R u74 (R u65 Z421 65) 74)⟩,⟨Z1394,(R (R Z5051 u15 15) u79 79),Z1394,Z1394⟩,⟨Z2221,(R Z6016 u46 46),Z2221,Z2221⟩,⟨Z2999,(R Z6913 u46 46),Z2999,Z2999⟩⟩,⟨⟨(R Z780 u15 15),Z4656,(R Z7759 u46 46),(R Z780 u15 15)⟩,⟨(R (R Z1577 u15 15) u32 32),(R Z5219 u91 91),(R (R Z1577 u15 15) u32 32),(R (R Z1577 u15 15) u32 32)⟩,⟨Z2401,Z6314,Z2401,Z2401⟩,⟨(R u128 Z3244 128),(R Z7211 u46 46),(R u128 Z3244 128),(R u128 Z3244 128)⟩⟩,⟨⟨(R u53 Z1027 53),(R Z4844 u78 78),(R u53 Z1027 53),(R u53 Z1027 53)⟩,⟨(R u68 Z1864 68),Z5401,(R u68 Z1864 68),(R u68 Z1864 68)⟩,⟨Z2665,(R Z6562 u52 52),Z2665,Z2665⟩,⟨Z3501,Z7348,Z3501,Z3501⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3583,(R Z7395 u52 52),(R u1 Z16 1)⟩,⟨Z1088,(R (R Z4892 u78 78) u114 114),Z1088,Z1088⟩,⟨(R Z1948 u46 46),(R Z5476 u91 91),(R Z1948 u46 46),(R Z1948 u46 46)⟩,⟨(R u53 Z2732 53),(R Z6660 u46 46),(R u53 Z2732 53),(R u53 Z2732 53)⟩⟩,⟨⟨Z258,Z3784,Z7509,Z258⟩,⟨(R u96 Z1216 96),(R (R (R Z4973 u15 15) u79 79) u114 114),(R u96 Z1216 96),(R u96 Z1216 96)⟩,⟨Z2082,Z5815,Z2082,Z2082⟩,⟨(R u128 Z2899 128),Z6815,(R u128 Z2899 128),(R u128 Z2899 128)⟩⟩,⟨⟨(R (R Z544 u79 79) u91 91),(R (R (R Z4063 u15 15) u79 79) u91 91),(R Z7671 u52 52),(R (R Z544 u79 79) u91 91)⟩,⟨Z1472,Z5087,Z1472,Z1472⟩,⟨Z2259,Z6174,Z2259,Z2259⟩,⟨(R (R Z3073 u52 52) u64 64),Z6976,(R (R Z3073 u52 52) u64 64),(R (R Z3073 u52 52) u64 64)⟩⟩,⟨⟨Z882,(R Z4752 u78 78),(R Z7819 u46 46),Z882⟩,⟨(R u128 (R u96 Z1650 96) 128),Z5284,(R u128 (R u96 Z1650 96) 128),(R u128 (R u96 Z1650 96) 128)⟩,⟨(R (R Z2475 u46 46) u64 64),(R Z6386 u46 46),(R (R Z2475 u46 46) u64 64),(R (R Z2475 u46 46) u64 64)⟩,⟨Z3317,(R Z7246 u52 52),Z3317,Z3317⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z90 1) 4),Z3613,Z7424,(R u4 (R u1 Z90 1) 4)⟩,⟨Z1119,(R (R Z4913 u15 15) u79 79),Z1119,Z1119⟩,⟨Z1972,(R Z5505 u91 91),Z1972,Z1972⟩,⟨(R u117 Z2751 117),Z6718,(R u117 Z2751 117),(R u117 Z2751 117)⟩⟩,⟨⟨Z334,Z3835,(R (R Z7562 u46 46) u52 52),Z334⟩,⟨(R u121 Z1279 121),(R (R (R Z5023 u15 15) u79 79) u114 114),(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨(R u106 (R u74 Z2169 74) 106),Z5846,(R u106 (R u74 Z2169 74) 106),(R u106 (R u74 Z2169 74) 106)⟩,⟨(R u57 Z2929 57),Z6842,(R u57 Z2929 57),(R u57 Z2929 57)⟩⟩,⟨⟨(R u68 Z592 68),(R (R Z4104 u15 15) u79 79),(R Z7701 u46 46),(R u68 Z592 68)⟩,⟨Z1506,Z5160,Z1506,Z1506⟩,⟨Z2295,Z6222,Z2295,Z2295⟩,⟨(R u57 (R u53 Z3122 53) 57),(R Z7020 u52 52),(R u57 (R u53 Z3122 53) 57),(R u57 (R u53 Z3122 53) 57)⟩⟩,⟨⟨Z940,(R (R Z4778 u78 78) u114 114),Z940,Z940⟩,⟨(R u106 Z1743 106),Z5305,(R u106 Z1743 106),(R u106 Z1743 106)⟩,⟨(R u128 Z2497 128),Z6456,(R u128 Z2497 128),(R u128 Z2497 128)⟩,⟨Z3376,Z7280,Z3376,Z3376⟩⟩⟩,⟨⟨⟨(R u68 Z168 68),Z3679,Z7444,(R u68 Z168 68)⟩,⟨Z1138,(R (R Z4932 u15 15) u79 79),Z1138,Z1138⟩,⟨(R u103 Z2020 103),(R Z5576 u114 114),(R u103 Z2020 103),(R u103 Z2020 103)⟩,⟨(R u117 Z2787 117),Z6759,(R u117 Z2787 117),(R u117 Z2787 117)⟩⟩,⟨⟨(R u68 Z372 68),Z3877,(R Z7593 u46 46),(R u68 Z372 68)⟩,⟨(R u74 Z1334 74),(R (R Z5039 u15 15) u79 79),(R u74 Z1334 74),(R u74 Z1334 74)⟩,⟨Z2193,Z5982,Z2193,Z2193⟩,⟨Z2946,(R Z6876 u52 52),Z2946,Z2946⟩⟩,⟨⟨Z654,Z4245,Z7738,Z654⟩,⟨Z1535,Z5186,Z1535,Z1535⟩,⟨Z2344,(R Z6280 u46 46),Z2344,Z2344⟩,⟨(R u128 Z3199 128),Z7191,(R u128 Z3199 128),(R u128 Z3199 128)⟩⟩,⟨⟨(R u68 Z999 68),(R (R Z4799 u78 78) u91 91),(R u68 Z999 68),(R u68 Z999 68)⟩,⟨(R u4 Z1827 4),Z5339,(R u4 Z1827 4),(R u4 Z1827 4)⟩,⟨(R Z2635 u52 52),(R Z6520 u46 46),(R Z2635 u52 52),(R Z2635 u52 52)⟩,⟨Z3452,Z7323,Z3452,Z3452⟩⟩⟩,⟨⟨⟨(R u65 Z208 65),Z3738,(R Z7466 u52 52),(R u65 Z208 65)⟩,⟨Z1176,(R (R Z4951 u15 15) u79 79),Z1176,Z1176⟩,⟨(R Z2052 u39 39),(R Z5697 u114 114),(R Z2052 u39 39),(R Z2052 u39 39)⟩,⟨(R u117 Z2845 117),(R Z6789 u46 46),(R u117 Z2845 117),(R u117 Z2845 117)⟩⟩,⟨⟨(R u65 Z428 65),(R Z4016 u78 78),Z7634,(R u65 Z428 65)⟩,⟨Z1409,(R (R Z5055 u15 15) u79 79),Z1409,Z1409⟩,⟨Z2226,Z6042,Z2226,Z2226⟩,⟨(R u57 Z3003 57),Z6934,(R u57 Z3003 57),(R u57 Z3003 57)⟩⟩,⟨⟨(R u96 Z804 96),(R (R (R Z4733 u15 15) u78 78) u79 79),(R Z7766 u52 52),(R u96 Z804 96)⟩,⟨Z1594,Z5226,Z1594,Z1594⟩,⟨Z2413,Z6328,Z2413,Z2413⟩,⟨(R u128 Z3291 128),Z7221,(R u128 Z3291 128),(R u128 Z3291 128)⟩⟩,⟨⟨(R u53 Z1038 53),(R Z4868 u78 78),(R u53 Z1038 53),(R u53 Z1038 53)⟩,⟨(R u53 Z1888 53),Z5417,(R u53 Z1888 53),(R u53 Z1888 53)⟩,⟨Z2700,(R Z6588 u46 46),Z2700,Z2700⟩,⟨Z3530,(R Z7358 u46 46),Z3530,Z3530⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3591,Z7402,(R u65 Z27 65)⟩,⟨Z1100,(R Z4897 u78 78),Z1100,Z1100⟩,⟨Z1957,(R Z5480 u91 91),Z1957,Z1957⟩,⟨(R u117 Z2738 117),(R Z6674 u46 46),(R u117 Z2738 117),(R u117 Z2738 117)⟩⟩,⟨⟨(R (R Z276 u66 66) u78 78),Z3792,(R Z7520 u52 52),(R (R Z276 u66 66) u78 78)⟩,⟨(R u96 Z1222 96),(R (R Z4977 u15 15) u79 79),(R u96 Z1222 96),(R u96 Z1222 96)⟩,⟨(R u57 Z2102 57),(R Z5826 u114 114),(R u57 Z2102 57),(R u57 Z2102 57)⟩,⟨Z2904,Z6820,Z2904,Z2904⟩⟩,⟨⟨(R u4 Z554 4),(R (R Z4076 u15 15) u79 79),(R Z7676 u52 52),(R u4 Z554 4)⟩,⟨Z1479,Z5103,Z1479,Z1479⟩,⟨(R Z2266 u42 42),Z6186,(R Z2266 u42 42),(R Z2266 u42 42)⟩,⟨(R u128 Z3084 128),(R Z6980 u52 52),(R u128 Z3084 128),(R u128 Z3084 128)⟩⟩,⟨⟨Z895,(R Z4759 u78 78),(R Z7833 u46 46),Z895⟩,⟨Z1659,Z5289,Z1659,Z1659⟩,⟨Z2482,Z6406,Z2482,Z2482⟩,⟨Z3331,Z7252,Z3331,Z3331⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z116 65) 68),Z3641,Z7429,(R u68 (R u65 Z116 65) 68)⟩,⟨Z1123,(R (R Z4917 u15 15) u79 79),Z1123,Z1123⟩,⟨Z1976,Z5524,Z1976,Z1976⟩,⟨(R u53 Z2755 53),Z6725,(R u53 Z2755 53),(R u53 Z2755 53)⟩⟩,⟨⟨(R u4 Z341 4),Z3854,(R Z7574 u46 46),(R u4 Z341 4)⟩,⟨Z1299,(R (R Z5027 u15 15) u79 79),Z1299,Z1299⟩,⟨(R u106 (R u74 Z2175 74) 106),(R Z5859 u114 114),(R u106 (R u74 Z2175 74) 106),(R u106 (R u74 Z2175 74) 106)⟩,⟨(R u121 Z2934 121),(R Z6846 u52 52),(R u121 Z2934 121),(R u121 Z2934 121)⟩⟩,⟨⟨Z609,(R (R Z4112 u15 15) u79 79),(R Z7719 u46 46),Z609⟩,⟨Z1510,Z5164,Z1510,Z1510⟩,⟨(R Z2318 u46 46),Z6242,(R Z2318 u46 46),(R Z2318 u46 46)⟩,⟨(R u121 (R u117 Z3148 117) 121),Z7028,(R u121 (R u117 Z3148 117) 121),(R u121 (R u117 Z3148 117) 121)⟩⟩,⟨⟨(R Z964 u91 91),(R Z4783 u78 78),(R Z964 u91 91),(R Z964 u91 91)⟩,⟨(R Z1787 u39 39),Z5310,(R Z1787 u39 39),(R Z1787 u39 39)⟩,⟨Z2502,Z6470,Z2502,Z2502⟩,⟨Z3384,(R Z7287 u46 46),Z3384,Z3384⟩⟩⟩,⟨⟨⟨(R u68 Z172 68),Z3692,Z7450,(R u68 Z172 68)⟩,⟨Z1152,(R (R Z4936 u15 15) u79 79),Z1152,Z1152⟩,⟨(R u103 Z2024 103),Z5673,(R u103 Z2024 103),(R u103 Z2024 103)⟩,⟨Z2806,Z6768,Z2806,Z2806⟩⟩,⟨⟨(R u68 Z379 68),Z3881,Z7602,(R u68 Z379 68)⟩,⟨Z1346,(R (R (R Z5043 u15 15) u79 79) u114 114),Z1346,Z1346⟩,⟨Z2198,Z5990,Z2198,Z2198⟩,⟨(R u57 Z2951 57),Z6901,(R u57 Z2951 57),(R u57 Z2951 57)⟩⟩,⟨⟨(R (R Z674 u10 10) u46 46),(R Z4365 u91 91),(R Z7746 u52 52),(R (R Z674 u10 10) u46 46)⟩,⟨Z1544,Z5194,Z1544,Z1544⟩,⟨Z2376,Z6298,Z2376,Z2376⟩,⟨Z3231,Z7195,Z3231,Z3231⟩⟩,⟨⟨(R u68 Z1008 68),(R (R Z4812 u78 78) u91 91),(R u68 Z1008 68),(R u68 Z1008 68)⟩,⟨(R u68 Z1848 68),Z5388,(R u68 Z1848 68),(R u68 Z1848 68)⟩,⟨Z2647,Z6542,Z2647,Z2647⟩,⟨Z3470,Z7333,Z3470,Z3470⟩⟩⟩,⟨⟨⟨(R u65 Z218 65),Z3756,(R Z7475 u46 46),(R u65 Z218 65)⟩,⟨Z1180,(R (R (R Z4958 u15 15) u79 79) u91 91),Z1180,Z1180⟩,⟨(R u103 Z2057 103),(R Z5796 u114 114),(R u103 Z2057 103),(R u103 Z2057 103)⟩,⟨Z2859,Z6797,Z2859,Z2859⟩⟩,⟨⟨(R u106 (R u74 Z470 74) 106),(R (R Z4028 u78 78) u114 114),Z7643,(R u106 (R u74 Z470 74) 106)⟩,⟨(R Z1420 u32 32),Z5064,(R Z1420 u32 32),(R Z1420 u32 32)⟩,⟨Z2236,Z6056,Z2236,Z2236⟩,⟨(R u57 Z3013 57),Z6941,(R u57 Z3013 57),(R u57 Z3013 57)⟩⟩,⟨⟨(R u1 Z823 1),(R (R (R Z4737 u15 15) u78 78) u79 79),Z7782,(R u1 Z823 1)⟩,⟨(R u96 Z1637 96),Z5232,(R u96 Z1637 96),(R u96 Z1637 96)⟩,⟨(R u103 Z2432 103),(R Z6336 u46 46),(R u103 Z2432 103),(R u103 Z2432 103)⟩,⟨(R u128 (R u96 Z3297 96) 128),(R Z7225 u52 52),(R u128 (R u96 Z3297 96) 128),(R u128 (R u96 Z3297 96) 128)⟩⟩,⟨⟨(R u117 Z1056 117),(R Z4876 u78 78),(R u117 Z1056 117),(R u117 Z1056 117)⟩,⟨(R u117 Z1905 117),(R Z5428 u91 91),(R u117 Z1905 117),(R u117 Z1905 117)⟩,⟨(R Z2715 u114 114),Z6610,(R Z2715 u114 114),(R Z2715 u114 114)⟩,⟨Z3545,Z7365,Z3545,Z3545⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3566,(R Z7379 u46 46),(R u1 Z7 1)⟩,⟨(R u117 Z1065 117),(R Z4884 u78 78),(R u117 Z1065 117),(R u117 Z1065 117)⟩,⟨(R u117 Z1914 117),(R (R Z5448 u91 91) u114 114),(R u117 Z1914 117),(R u117 Z1914 117)⟩,⟨(R u53 Z2722 53),Z6634,(R u53 Z2722 53),(R u53 Z2722 53)⟩⟩,⟨⟨Z243,Z3763,(R Z7486 u52 52),Z243⟩,⟨Z1198,(R (R (R Z4963 u15 15) u79 79) u91 91),Z1198,Z1198⟩,⟨(R u103 Z2064 103),(R Z5804 u114 114),(R u103 Z2064 103),(R u103 Z2064 103)⟩,⟨(R (R Z2885 u52 52) u64 64),(R Z6802 u46 46),(R (R Z2885 u52 52) u64 64),(R (R Z2885 u52 52) u64 64)⟩⟩,⟨⟨(R Z514 u15 15),(R Z4044 u78 78),(R Z7648 u46 46),(R Z514 u15 15)⟩,⟨(R u96 Z1439 96),Z5074,(R u96 Z1439 96),(R u96 Z1439 96)⟩,⟨Z2241,Z6078,Z2241,Z2241⟩,⟨(R u121 Z3028 121),Z6964,(R u121 Z3028 121),(R u121 Z3028 121)⟩⟩,⟨⟨(R u65 Z849 65),(R (R (R (R Z4745 u15 15) u78 78) u79 79) u114 114),Z7788,(R u65 Z849 65)⟩,⟨(R u128 (R u96 Z1642 96) 128),Z5255,(R u128 (R u96 Z1642 96) 128),(R u128 (R u96 Z1642 96) 128)⟩,⟨(R u103 Z2444 103),Z6354,(R u103 Z2444 103),(R u103 Z2444 103)⟩,⟨(R u128 (R u96 Z3305 96) 128),Z7233,(R u128 (R u96 Z3305 96) 128),(R u128 (R u96 Z3305 96) 128)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3598,Z7412,(R u65 Z32 65)⟩,⟨Z1108,(R Z4903 u78 78),Z1108,Z1108⟩,⟨Z1964,(R (R Z5488 u91 91) u114 114),Z1964,Z1964⟩,⟨(R u117 Z2743 117),(R Z6690 u46 46),(R u117 Z2743 117),(R u117 Z2743 117)⟩⟩,⟨⟨(R (R Z303 u15 15) u39 39),Z3826,(R Z7529 u52 52),(R (R Z303 u15 15) u39 39)⟩,⟨Z1235,(R (R Z4997 u15 15) u79 79),Z1235,Z1235⟩,⟨(R u121 (R u106 Z2119 106) 121),Z5834,(R u121 (R u106 Z2119 106) 121),(R u121 (R u106 Z2119 106) 121)⟩,⟨(R u57 Z2918 57),Z6829,(R u57 Z2918 57),(R u57 Z2918 57)⟩⟩,⟨⟨(R u74 (R u68 Z574 68) 74),(R (R Z4093 u15 15) u79 79),(R Z7685 u52 52),(R u74 (R u68 Z574 68) 74)⟩,⟨Z1495,Z5130,Z1495,Z1495⟩,⟨(R u106 Z2271 106),Z6200,(R u106 Z2271 106),(R u106 Z2271 106)⟩,⟨(R u128 Z3091 128),(R Z6997 u46 46),(R u128 Z3091 128),(R u128 Z3091 128)⟩⟩,⟨⟨(R (R Z915 u66 66) u114 114),(R Z4766 u78 78),(R Z7843 u46 46),(R (R Z915 u66 66) u114 114)⟩,⟨(R u65 Z1692 65),Z5296,(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨Z2489,Z6422,Z2489,Z2489⟩,⟨Z3353,Z7260,Z3353,Z3353⟩⟩⟩,⟨⟨⟨(R u4 Z154 4),Z3651,Z7435,(R u4 Z154 4)⟩,⟨Z1128,(R (R (R Z4922 u15 15) u79 79) u91 91),Z1128,Z1128⟩,⟨(R u103 Z2010 103),Z5552,(R u103 Z2010 103),(R u103 Z2010 103)⟩,⟨(R u53 Z2760 53),Z6750,(R u53 Z2760 53),(R u53 Z2760 53)⟩⟩,⟨⟨(R u4 Z352 4),Z3862,Z7582,(R u4 Z352 4)⟩,⟨(R u74 Z1317 74),(R (R Z5032 u15 15) u79 79),(R u74 Z1317 74),(R u74 Z1317 74)⟩,⟨(R u106 (R u74 Z2180 74) 106),Z5868,(R u106 (R u74 Z2180 74) 106),(R u106 (R u74 Z2180 74) 106)⟩,⟨(R u121 Z2939 121),(R Z6859 u46 46),(R u121 Z2939 121),(R u121 Z2939 121)⟩⟩,⟨⟨Z645,(R (R Z4119 u15 15) u79 79),(R Z7725 u52 52),Z645⟩,⟨(R Z1522 u32 32),Z5174,(R Z1522 u32 32),(R Z1522 u32 32)⟩,⟨Z2323,Z6256,Z2323,Z2323⟩,⟨(R (R Z3181 u46 46) u64 64),Z7175,(R (R Z3181 u46 46) u64 64),(R (R Z3181 u46 46) u64 64)⟩⟩,⟨⟨Z970,(R Z4792 u78 78),Z970,Z970⟩,⟨(R u103 Z1803 103),(R Z5320 u91 91),(R u103 Z1803 103),(R u103 Z1803 103)⟩,⟨(R u121 (R u117 Z2551 117) 121),Z6494,(R u121 (R u117 Z2551 117) 121),(R u121 (R u117 Z2551 117) 121)⟩,⟨Z3424,Z7301,Z3424,Z3424⟩⟩⟩,⟨⟨⟨(R u1 Z180 1),Z3725,Z7456,(R u1 Z180 1)⟩,⟨Z1163,(R (R Z4944 u15 15) u79 79),Z1163,Z1163⟩,⟨(R u103 Z2029 103),(R Z5687 u114 114),(R u103 Z2029 103),(R u103 Z2029 103)⟩,⟨(R u53 Z2819 53),Z6779,(R u53 Z2819 53),(R u53 Z2819 53)⟩⟩,⟨⟨(R u1 Z405 1),Z3886,(R Z7621 u52 52),(R u1 Z405 1)⟩,⟨Z1358,(R (R Z5048 u15 15) u79 79),Z1358,Z1358⟩,⟨Z2216,Z6006,Z2216,Z2216⟩,⟨(R u121 (R u106 Z2978 106) 121),Z6907,(R u121 (R u106 Z2978 106) 121),(R u121 (R u106 Z2978 106) 121)⟩⟩,⟨⟨Z771,Z4596,(R Z7755 u46 46),Z771⟩,⟨Z1568,(R Z5208 u91 91),Z1568,Z1568⟩,⟨Z2388,Z6308,Z2388,Z2388⟩,⟨Z3237,(R Z7200 u52 52),Z3237,Z3237⟩⟩,⟨⟨(R u68 Z1016 68),(R Z4841 u78 78),(R u68 Z1016 68),(R u68 Z1016 68)⟩,⟨(R u68 Z1860 68),Z5396,(R u68 Z1860 68),(R u68 Z1860 68)⟩,⟨Z2661,(R Z6553 u46 46),Z2661,Z2661⟩,⟨Z3491,Z7343,Z3491,Z3491⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3579,Z7389,(R u1 Z13 1)⟩,⟨Z1076,(R (R Z4889 u78 78) u114 114),Z1076,Z1076⟩,⟨Z1931,(R Z5473 u91 91),Z1931,Z1931⟩,⟨(R u53 Z2728 53),Z6654,(R u53 Z2728 53),(R u53 Z2728 53)⟩⟩,⟨⟨Z251,Z3780,Z7503,Z251⟩,⟨(R u96 Z1210 96),(R (R Z4970 u15 15) u79 79),(R u96 Z1210 96),(R u96 Z1210 96)⟩,⟨Z2072,Z5812,Z2072,Z2072⟩,⟨(R u128 Z2894 128),Z6809,(R u128 Z2894 128),(R u128 Z2894 128)⟩⟩,⟨⟨Z523,(R (R Z4059 u15 15) u79 79),Z7657,Z523⟩,⟨Z1469,Z5084,Z1469,Z1469⟩,⟨Z2249,(R Z6088 u46 46),Z2249,Z2249⟩,⟨(R Z3050 u91 91),Z6971,(R Z3050 u91 91),(R Z3050 u91 91)⟩⟩,⟨⟨Z864,(R (R (R Z4749 u15 15) u78 78) u79 79),Z7797,Z864⟩,⟨(R u128 (R u96 Z1647 96) 128),Z5281,(R u128 (R u96 Z1647 96) 128),(R u128 (R u96 Z1647 96) 128)⟩,⟨Z2461,Z6374,Z2461,Z2461⟩,⟨(R u128 (R u96 Z3309 96) 128),Z7242,(R u128 (R u96 Z3309 96) 128),(R u128 (R u96 Z3309 96) 128)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z38 1) 4),Z3603,(R Z7419 u46 46),(R u4 (R u1 Z38 1) 4)⟩,⟨Z1115,(R (R Z4907 u15 15) u79 79),Z1115,Z1115⟩,⟨Z1969,(R Z5500 u91 91),Z1969,Z1969⟩,⟨(R u117 Z2748 117),Z6714,(R u117 Z2748 117),(R u117 Z2748 117)⟩⟩,⟨⟨(R u103 Z317 103),Z3830,Z7541,(R u103 Z317 103)⟩,⟨(R u121 Z1268 121),(R (R Z5001 u15 15) u79 79),(R u121 Z1268 121),(R u121 Z1268 121)⟩,⟨(R u121 Z2126 121),(R Z5839 u114 114),(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨(R u57 Z2926 57),(R Z6835 u46 46),(R u57 Z2926 57),(R u57 Z2926 57)⟩⟩,⟨⟨(R u74 (R u68 Z586 68) 74),(R (R (R Z4099 u15 15) u79 79) u114 114),(R Z7693 u46 46),(R u74 (R u68 Z586 68) 74)⟩,⟨Z1499,Z5157,Z1499,Z1499⟩,⟨Z2275,Z6214,Z2275,Z2275⟩,⟨Z3102,(R Z7005 u46 46),Z3102,Z3102⟩⟩,⟨⟨Z932,(R Z4772 u78 78),Z932,Z932⟩,⟨Z1718,(R Z5301 u114 114),Z1718,Z1718⟩,⟨(R u128 Z2494 128),(R Z6442 u52 52),(R u128 Z2494 128),(R u128 Z2494 128)⟩,⟨Z3372,(R Z7276 u52 52),Z3372,Z3372⟩⟩⟩,⟨⟨⟨(R u68 Z161 68),Z3674,(R Z7440 u46 46),(R u68 Z161 68)⟩,⟨Z1134,(R (R Z4929 u15 15) u79 79),Z1134,Z1134⟩,⟨(R u103 Z2014 103),Z5568,(R u103 Z2014 103),(R u103 Z2014 103)⟩,⟨(R u117 Z2781 117),Z6754,(R u117 Z2781 117),(R u117 Z2781 117)⟩⟩,⟨⟨(R u68 Z366 68),Z3874,Z7588,(R u68 Z366 68)⟩,⟨(R u74 Z1326 74),(R (R (R Z5036 u15 15) u79 79) u114 114),(R u74 Z1326 74),(R u74 Z1326 74)⟩,⟨Z2189,Z5970,Z2189,Z2189⟩,⟨(R u121 Z2943 121),Z6871,(R u121 Z2943 121),(R u121 Z2943 121)⟩⟩,⟨⟨(R (R Z649 u78 78) u79 79),Z4171,Z7735,(R (R Z649 u78 78) u79 79)⟩,⟨(R u96 Z1530 96),(R Z5181 u114 114),(R u96 Z1530 96),(R u96 Z1530 96)⟩,⟨Z2334,Z6270,Z2334,Z2334⟩,⟨(R u128 Z3196 128),Z7188,(R u128 Z3196 128),(R u128 Z3196 128)⟩⟩,⟨⟨(R u4 Z982 4),(R Z4796 u78 78),(R u4 Z982 4),(R u4 Z982 4)⟩,⟨Z1818,Z5332,Z1818,Z1818⟩,⟨Z2585,Z6510,Z2585,Z2585⟩,⟨Z3441,(R Z7316 u46 46),Z3441,Z3441⟩⟩⟩,⟨⟨⟨(R u65 Z202 65),Z3733,Z7461,(R u65 Z202 65)⟩,⟨Z1169,(R (R Z4948 u15 15) u79 79),Z1169,Z1169⟩,⟨Z2046,(R Z5693 u114 114),Z2046,Z2046⟩,⟨(R u117 Z2836 117),Z6784,(R u117 Z2836 117),(R u117 Z2836 117)⟩⟩,⟨⟨(R u74 (R u65 Z422 65) 74),(R Z3984 u78 78),(R (R Z7628 u46 46) u52 52),(R u74 (R u65 Z422 65) 74)⟩,⟨Z1398,(R (R Z5052 u15 15) u79 79),Z1398,Z1398⟩,⟨Z2222,Z6018,Z2222,Z2222⟩,⟨(R u57 Z3000 57),Z6917,(R u57 Z3000 57),(R u57 Z3000 57)⟩⟩,⟨⟨(R (R Z783 u15 15) u32 32),Z4668,Z7760,(R (R Z783 u15 15) u32 32)⟩,⟨(R u96 Z1581 96),(R Z5220 u91 91),(R u96 Z1581 96),(R u96 Z1581 96)⟩,⟨Z2402,Z6318,Z2402,Z2402⟩,⟨(R u128 Z3245 128),Z7217,(R u128 Z3245 128),(R u128 Z3245 128)⟩⟩,⟨⟨(R u53 Z1030 53),(R Z4845 u78 78),(R u53 Z1030 53),(R u53 Z1030 53)⟩,⟨Z1871,Z5402,Z1871,Z1871⟩,⟨Z2697,Z6570,Z2697,Z2697⟩,⟨Z3505,(R Z7349 u46 46),Z3505,Z3505⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3585,Z7398,(R u1 Z18 1)⟩,⟨Z1090,(R (R Z4893 u78 78) u114 114),Z1090,Z1090⟩,⟨(R Z1949 u46 46),(R Z5477 u91 91),(R Z1949 u46 46),(R Z1949 u46 46)⟩,⟨(R u53 Z2735 53),Z6662,(R u53 Z2735 53),(R u53 Z2735 53)⟩⟩,⟨⟨Z264,Z3786,(R Z7510 u52 52),Z264⟩,⟨(R u96 Z1217 96),(R (R Z4974 u15 15) u79 79),(R u96 Z1217 96),(R u96 Z1217 96)⟩,⟨Z2083,(R Z5817 u114 114),Z2083,Z2083⟩,⟨(R u128 Z2900 128),(R Z6816 u52 52),(R u128 Z2900 128),(R u128 Z2900 128)⟩⟩,⟨⟨(R (R Z545 u79 79) u91 91),(R (R (R Z4064 u15 15) u79 79) u91 91),Z7673,(R (R Z545 u79 79) u91 91)⟩,⟨Z1473,(R Z5090 u91 91),Z1473,Z1473⟩,⟨(R Z2263 u42 42),Z6176,(R Z2263 u42 42),(R Z2263 u42 42)⟩,⟨(R (R Z3074 u52 52) u64 64),Z6977,(R (R Z3074 u52 52) u64 64),(R (R Z3074 u52 52) u64 64)⟩⟩,⟨⟨Z885,(R (R Z4753 u78 78) u91 91),(R Z7821 u52 52),Z885⟩,⟨(R u128 (R u96 Z1651 96) 128),Z5285,(R u128 (R u96 Z1651 96) 128),(R u128 (R u96 Z1651 96) 128)⟩,⟨(R (R Z2477 u46 46) u64 64),(R Z6388 u46 46),(R (R Z2477 u46 46) u64 64),(R (R Z2477 u46 46) u64 64)⟩,⟨Z3319,Z7248,Z3319,Z3319⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z91 1) 4),Z3620,Z7425,(R u4 (R u1 Z91 1) 4)⟩,⟨Z1120,(R (R Z4914 u15 15) u79 79),Z1120,Z1120⟩,⟨Z1973,(R Z5506 u91 91),Z1973,Z1973⟩,⟨(R u117 Z2752 117),Z6719,(R u117 Z2752 117),(R u117 Z2752 117)⟩⟩,⟨⟨(R u4 Z335 4),Z3837,(R Z7564 u52 52),(R u4 Z335 4)⟩,⟨(R u121 Z1280 121),(R (R Z5024 u15 15) u79 79),(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨(R u106 (R u74 Z2171 74) 106),Z5849,(R u106 (R u74 Z2171 74) 106),(R u106 (R u74 Z2171 74) 106)⟩,⟨(R u121 Z2930 121),Z6843,(R u121 Z2930 121),(R u121 Z2930 121)⟩⟩,⟨⟨Z599,(R (R Z4108 u15 15) u79 79),Z7702,Z599⟩,⟨Z1507,Z5161,Z1507,Z1507⟩,⟨Z2308,(R Z6226 u52 52),Z2308,Z2308⟩,⟨(R u57 (R u53 Z3123 53) 57),(R Z7023 u46 46),(R u57 (R u53 Z3123 53) 57),(R u57 (R u53 Z3123 53) 57)⟩⟩,⟨⟨Z942,(R Z4780 u78 78),Z942,Z942⟩,⟨(R u106 Z1749 106),Z5306,(R u106 Z1749 106),(R u106 Z1749 106)⟩,⟨Z2498,Z6460,Z2498,Z2498⟩,⟨Z3378,(R Z7283 u46 46),Z3378,Z3378⟩⟩⟩,⟨⟨⟨(R u68 Z169 68),Z3689,Z7447,(R u68 Z169 68)⟩,⟨Z1146,(R (R Z4933 u15 15) u79 79),Z1146,Z1146⟩,⟨(R u103 Z2021 103),Z5583,(R u103 Z2021 103),(R u103 Z2021 103)⟩,⟨(R u117 Z2788 117),(R Z6760 u46 46),(R u117 Z2788 117),(R u117 Z2788 117)⟩⟩,⟨⟨(R u68 Z373 68),Z3878,Z7594,(R u68 Z373 68)⟩,⟨Z1336,(R (R Z5040 u15 15) u79 79),Z1336,Z1336⟩,⟨Z2194,Z5985,Z2194,Z2194⟩,⟨(R u57 Z2947 57),(R Z6878 u46 46),(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨Z655,Z4247,(R Z7739 u52 52),Z655⟩,⟨(R u96 Z1537 96),Z5190,(R u96 Z1537 96),(R u96 Z1537 96)⟩,⟨Z2346,Z6282,Z2346,Z2346⟩,⟨(R u128 Z3200 128),Z7192,(R u128 Z3200 128),(R u128 Z3200 128)⟩⟩,⟨⟨(R u68 Z1002 68),(R (R Z4801 u78 78) u91 91),(R u68 Z1002 68),(R u68 Z1002 68)⟩,⟨(R u4 Z1831 4),(R Z5357 u114 114),(R u4 Z1831 4),(R u4 Z1831 4)⟩,⟨(R Z2637 u52 52),(R Z6526 u52 52),(R Z2637 u52 52),(R Z2637 u52 52)⟩,⟨Z3456,Z7327,Z3456,Z3456⟩⟩⟩,⟨⟨⟨(R u65 Z212 65),Z3739,Z7468,(R u65 Z212 65)⟩,⟨Z1177,(R (R (R Z4952 u15 15) u79 79) u91 91),Z1177,Z1177⟩,⟨(R Z2053 u39 39),Z5699,(R Z2053 u39 39),(R Z2053 u39 39)⟩,⟨(R u117 (R u103 Z2846 103) 117),(R Z6791 u52 52),(R u117 (R u103 Z2846 103) 117),(R u117 (R u103 Z2846 103) 117)⟩⟩,⟨⟨(R u65 Z430 65),(R Z4021 u78 78),Z7638,(R u65 Z430 65)⟩,⟨Z1410,(R (R Z5056 u15 15) u79 79),Z1410,Z1410⟩,⟨Z2232,Z6044,Z2232,Z2232⟩,⟨(R u57 Z3010 57),Z6935,(R u57 Z3010 57),(R u57 Z3010 57)⟩⟩,⟨⟨(R (R Z806 u78 78) u79 79),(R (R (R Z4734 u15 15) u78 78) u79 79),(R Z7774 u52 52),(R (R Z806 u78 78) u79 79)⟩,⟨(R (R Z1605 u79 79) u91 91),Z5227,(R (R Z1605 u79 79) u91 91),(R (R Z1605 u79 79) u91 91)⟩,⟨(R (R Z2423 u15 15) u39 39),Z6330,(R (R Z2423 u15 15) u39 39),(R (R Z2423 u15 15) u39 39)⟩,⟨(R u128 Z3293 128),Z7222,(R u128 Z3293 128),(R u128 Z3293 128)⟩⟩,⟨⟨(R u53 Z1041 53),(R Z4869 u78 78),(R u53 Z1041 53),(R u53 Z1041 53)⟩,⟨(R Z1893 u39 39),(R Z5422 u91 91),(R Z1893 u39 39),(R Z1893 u39 39)⟩,⟨Z2701,(R Z6594 u52 52),Z2701,Z2701⟩,⟨Z3531,Z7359,Z3531,Z3531⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3593,Z7403,(R u65 Z28 65)⟩,⟨Z1101,(R Z4899 u78 78),Z1101,Z1101⟩,⟨Z1959,(R Z5481 u91 91),Z1959,Z1959⟩,⟨(R u117 Z2739 117),(R Z6676 u46 46),(R u117 Z2739 117),(R u117 Z2739 117)⟩⟩,⟨⟨(R Z277 u66 66),Z3801,Z7522,(R Z277 u66 66)⟩,⟨(R u96 Z1223 96),(R (R Z4978 u15 15) u79 79),(R u96 Z1223 96),(R u96 Z1223 96)⟩,⟨(R Z2105 u42 42),(R Z5827 u114 114),(R Z2105 u42 42),(R Z2105 u42 42)⟩,⟨(R u128 Z2905 128),Z6823,(R u128 Z2905 128),(R u128 Z2905 128)⟩⟩,⟨⟨(R u4 Z555 4),(R (R Z4085 u15 15) u79 79),(R Z7678 u46 46),(R u4 Z555 4)⟩,⟨Z1481,Z5108,Z1481,Z1481⟩,⟨Z2267,Z6188,Z2267,Z2267⟩,⟨(R u128 Z3085 128),Z6983,(R u128 Z3085 128),(R u128 Z3085 128)⟩⟩,⟨⟨Z901,(R Z4761 u78 78),(R Z7835 u52 52),Z901⟩,⟨(R u1 Z1663 1),Z5290,(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R u128 Z2483 128),Z6410,(R u128 Z2483 128),(R u128 Z2483 128)⟩,⟨Z3337,(R Z7253 u46 46),Z3337,Z3337⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z117 65) 68),Z3642,(R Z7430 u46 46),(R u68 (R u65 Z117 65) 68)⟩,⟨Z1124,(R (R Z4918 u15 15) u79 79),Z1124,Z1124⟩,⟨(R u103 Z2004 103),Z5525,(R u103 Z2004 103),(R u103 Z2004 103)⟩,⟨(R u53 Z2756 53),Z6726,(R u53 Z2756 53),(R u53 Z2756 53)⟩⟩,⟨⟨(R u4 Z345 4),Z3858,Z7575,(R u4 Z345 4)⟩,⟨Z1310,(R (R Z5028 u15 15) u79 79),Z1310,Z1310⟩,⟨(R u106 Z2176 106),(R Z5861 u114 114),(R u106 Z2176 106),(R u106 Z2176 106)⟩,⟨(R u121 Z2935 121),Z6850,(R u121 Z2935 121),(R u121 Z2935 121)⟩⟩,⟨⟨(R Z620 u15 15),(R (R Z4113 u15 15) u79 79),Z7720,(R Z620 u15 15)⟩,⟨Z1517,Z5165,Z1517,Z1517⟩,⟨(R Z2319 u46 46),Z6246,(R Z2319 u46 46),(R Z2319 u46 46)⟩,⟨(R u121 (R u117 Z3149 117) 121),(R Z7031 u46 46),(R u121 (R u117 Z3149 117) 121),(R u121 (R u117 Z3149 117) 121)⟩⟩,⟨⟨Z966,(R (R Z4784 u78 78) u91 91),Z966,Z966⟩,⟨(R u103 Z1796 103),Z5311,(R u103 Z1796 103),(R u103 Z1796 103)⟩,⟨(R u57 (R u53 Z2512 53) 57),Z6474,(R u57 (R u53 Z2512 53) 57),(R u57 (R u53 Z2512 53) 57)⟩,⟨Z3385,(R (R Z7288 u46 46) u52 52),Z3385,Z3385⟩⟩⟩,⟨⟨⟨(R u68 Z173 68),Z3694,(R Z7451 u52 52),(R u68 Z173 68)⟩,⟨Z1153,(R (R (R Z4937 u15 15) u79 79) u91 91),Z1153,Z1153⟩,⟨(R u103 Z2025 103),Z5677,(R u103 Z2025 103),(R u103 Z2025 103)⟩,⟨(R u53 Z2807 53),Z6769,(R u53 Z2807 53),(R u53 Z2807 53)⟩⟩,⟨⟨Z384,Z3882,Z7606,Z384⟩,⟨Z1347,(R (R (R Z5044 u15 15) u79 79) u114 114),Z1347,Z1347⟩,⟨Z2200,Z5991,Z2200,Z2200⟩,⟨(R u57 Z2953 57),Z6902,(R u57 Z2953 57),(R u57 Z2953 57)⟩⟩,⟨⟨(R (R Z675 u10 10) u46 46),(R Z4367 u91 91),Z7749,(R (R Z675 u10 10) u46 46)⟩,⟨(R Z1551 u78 78),Z5196,(R Z1551 u78 78),(R Z1551 u78 78)⟩,⟨(R u106 Z2379 106),Z6300,(R u106 Z2379 106),(R u106 Z2379 106)⟩,⟨(R Z3232 u64 64),Z7196,(R Z3232 u64 64),(R Z3232 u64 64)⟩⟩,⟨⟨(R u68 Z1010 68),(R Z4819 u78 78),(R u68 Z1010 68),(R u68 Z1010 68)⟩,⟨(R u68 Z1851 68),Z5389,(R u68 Z1851 68),(R u68 Z1851 68)⟩,⟨Z2648,Z6546,Z2648,Z2648⟩,⟨Z3471,Z7335,Z3471,Z3471⟩⟩⟩,⟨⟨⟨(R u65 Z219 65),Z3758,(R Z7477 u52 52),(R u65 Z219 65)⟩,⟨Z1181,(R (R (R Z4959 u15 15) u79 79) u91 91),Z1181,Z1181⟩,⟨(R u103 Z2058 103),Z5798,(R u103 Z2058 103),(R u103 Z2058 103)⟩,⟨(R (R Z2880 u52 52) u64 64),Z6798,(R (R Z2880 u52 52) u64 64),(R (R Z2880 u52 52) u64 64)⟩⟩,⟨⟨(R u106 (R u74 Z476 74) 106),(R Z4032 u78 78),Z7644,(R u106 (R u74 Z476 74) 106)⟩,⟨(R u96 Z1431 96),Z5065,(R u96 Z1431 96),(R u96 Z1431 96)⟩,⟨Z2237,Z6058,Z2237,Z2237⟩,⟨(R u57 Z3014 57),(R Z6942 u46 46),(R u57 Z3014 57),(R u57 Z3014 57)⟩⟩,⟨⟨(R u1 Z825 1),(R (R (R Z4739 u15 15) u78 78) u79 79),(R Z7783 u46 46),(R u1 Z825 1)⟩,⟨(R u96 Z1638 96),Z5233,(R u96 Z1638 96),(R u96 Z1638 96)⟩,⟨(R u103 Z2435 103),Z6338,(R u103 Z2435 103),(R u103 Z2435 103)⟩,⟨(R u128 (R u96 Z3299 96) 128),Z7227,(R u128 (R u96 Z3299 96) 128),(R u128 (R u96 Z3299 96) 128)⟩⟩,⟨⟨(R u117 Z1058 117),(R (R Z4877 u78 78) u114 114),(R u117 Z1058 117),(R u117 Z1058 117)⟩,⟨(R u117 Z1907 117),(R Z5429 u91 91),(R u117 Z1907 117),(R u117 Z1907 117)⟩,⟨(R Z2716 u114 114),(R Z6614 u46 46),(R Z2716 u114 114),(R Z2716 u114 114)⟩,⟨Z3546,(R Z7366 u46 46),Z3546,Z3546⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3568,(R Z7384 u46 46),(R u1 Z8 1)⟩,⟨(R u117 Z1067 117),(R Z4885 u78 78),(R u117 Z1067 117),(R u117 Z1067 117)⟩,⟨(R u117 Z1917 117),(R Z5450 u91 91),(R u117 Z1917 117),(R u117 Z1917 117)⟩,⟨(R u53 Z2724 53),(R Z6638 u46 46),(R u53 Z2724 53),(R u53 Z2724 53)⟩⟩,⟨⟨Z248,Z3775,Z7490,Z248⟩,⟨(R Z1203 u32 32),(R (R (R Z4964 u15 15) u79 79) u91 91),(R Z1203 u32 32),(R Z1203 u32 32)⟩,⟨(R u103 Z2066 103),(R Z5806 u114 114),(R u103 Z2066 103),(R u103 Z2066 103)⟩,⟨(R u128 Z2890 128),Z6803,(R u128 Z2890 128),(R u128 Z2890 128)⟩⟩,⟨⟨(R Z515 u15 15),(R (R Z4052 u15 15) u79 79),Z7649,(R Z515 u15 15)⟩,⟨(R Z1444 u91 91),Z5079,(R Z1444 u91 91),(R Z1444 u91 91)⟩,⟨Z2242,Z6082,Z2242,Z2242⟩,⟨(R u121 Z3036 121),Z6966,(R u121 Z3036 121),(R u121 Z3036 121)⟩⟩,⟨⟨(R u65 Z851 65),(R (R (R Z4746 u15 15) u78 78) u79 79),(R Z7789 u52 52),(R u65 Z851 65)⟩,⟨(R u96 Z1644 96),Z5257,(R u96 Z1644 96),(R u96 Z1644 96)⟩,⟨(R Z2450 u79 79),Z6358,(R Z2450 u79 79),(R Z2450 u79 79)⟩,⟨(R u128 (R u96 Z3306 96) 128),(R Z7234 u46 46),(R u128 (R u96 Z3306 96) 128),(R u128 (R u96 Z3306 96) 128)⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3599,Z7413,(R u65 Z33 65)⟩,⟨Z1110,(R (R Z4904 u15 15) u79 79),Z1110,Z1110⟩,⟨Z1965,(R Z5492 u91 91),Z1965,Z1965⟩,⟨(R u117 Z2744 117),(R Z6692 u46 46),(R u117 Z2744 117),(R u117 Z2744 117)⟩⟩,⟨⟨(R Z304 u39 39),Z3827,(R Z7535 u46 46),(R Z304 u39 39)⟩,⟨(R u57 Z1239 57),(R (R Z4998 u15 15) u79 79),(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨(R u121 Z2121 121),Z5836,(R u121 Z2121 121),(R u121 Z2121 121)⟩,⟨(R u57 Z2920 57),Z6830,(R u57 Z2920 57),(R u57 Z2920 57)⟩⟩,⟨⟨(R u68 Z577 68),(R (R Z4095 u15 15) u79 79),Z7688,(R u68 Z577 68)⟩,⟨Z1496,Z5131,Z1496,Z1496⟩,⟨(R u106 Z2272 106),Z6202,(R u106 Z2272 106),(R u106 Z2272 106)⟩,⟨(R u128 Z3095 128),Z6998,(R u128 Z3095 128),(R u128 Z3095 128)⟩⟩,⟨⟨(R (R Z916 u66 66) u114 114),(R Z4767 u78 78),(R (R Z7844 u46 46) u52 52),(R (R Z916 u66 66) u114 114)⟩,⟨(R u65 Z1700 65),Z5297,(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨(R u128 Z2490 128),Z6426,(R u128 Z2490 128),(R u128 Z2490 128)⟩,⟨Z3355,(R Z7261 u46 46),Z3355,Z3355⟩⟩⟩,⟨⟨⟨(R u4 Z156 4),Z3670,Z7436,(R u4 Z156 4)⟩,⟨Z1129,(R (R Z4923 u15 15) u79 79),Z1129,Z1129⟩,⟨(R u103 Z2011 103),Z5559,(R u103 Z2011 103),(R u103 Z2011 103)⟩,⟨(R u53 Z2761 53),Z6751,(R u53 Z2761 53),(R u53 Z2761 53)⟩⟩,⟨⟨(R u4 Z353 4),Z3866,Z7583,(R u4 Z353 4)⟩,⟨Z1319,(R (R Z5033 u15 15) u79 79),Z1319,Z1319⟩,⟨(R u106 (R u74 Z2181 74) 106),Z5954,(R u106 (R u74 Z2181 74) 106),(R u106 (R u74 Z2181 74) 106)⟩,⟨(R u121 Z2940 121),(R Z6861 u52 52),(R u121 Z2940 121),(R u121 Z2940 121)⟩⟩,⟨⟨(R (R Z646 u78 78) u79 79),(R (R Z4120 u15 15) u79 79),(R Z7727 u46 46),(R (R Z646 u78 78) u79 79)⟩,⟨(R Z1526 u32 32),Z5176,(R Z1526 u32 32),(R Z1526 u32 32)⟩,⟨Z2325,Z6257,Z2325,Z2325⟩,⟨(R (R Z3182 u46 46) u64 64),Z7179,(R (R Z3182 u46 46) u64 64),(R (R Z3182 u46 46) u64 64)⟩⟩,⟨⟨(R u4 Z973 4),(R (R Z4793 u78 78) u114 114),(R u4 Z973 4),(R u4 Z973 4)⟩,⟨Z1805,(R Z5326 u91 91),Z1805,Z1805⟩,⟨Z2580,Z6498,Z2580,Z2580⟩,⟨Z3425,Z7302,Z3425,Z3425⟩⟩⟩,⟨⟨⟨(R u1 Z186 1),Z3727,(R Z7457 u46 46),(R u1 Z186 1)⟩,⟨Z1165,(R (R Z4945 u15 15) u79 79),Z1165,Z1165⟩,⟨Z2030,Z5689,Z2030,Z2030⟩,⟨(R u53 Z2821 53),Z6780,(R u53 Z2821 53),(R u53 Z2821 53)⟩⟩,⟨⟨(R u74 (R u65 Z415 65) 74),(R (R (R Z3973 u15 15) u78 78) u79 79),(R Z7623 u46 46),(R u74 (R u65 Z415 65) 74)⟩,⟨Z1363,(R (R Z5049 u15 15) u79 79),Z1363,Z1363⟩,⟨Z2217,Z6010,Z2217,Z2217⟩,⟨(R u121 Z2979 121),Z6910,(R u121 Z2979 121),(R u121 Z2979 121)⟩⟩,⟨⟨Z773,Z4612,Z7756,Z773⟩,⟨Z1571,(R Z5210 u91 91),Z1571,Z1571⟩,⟨(R u106 Z2391 106),Z6310,(R u106 Z2391 106),(R u106 Z2391 106)⟩,⟨(R u128 Z3242 128),Z7202,(R u128 Z3242 128),(R u128 Z3242 128)⟩⟩,⟨⟨Z1018,(R Z4842 u78 78),Z1018,Z1018⟩,⟨(R u68 Z1862 68),(R Z5397 u114 114),(R u68 Z1862 68),(R u68 Z1862 68)⟩,⟨Z2662,(R Z6554 u46 46),Z2662,Z2662⟩,⟨Z3496,Z7344,Z3496,Z3496⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3581,(R Z7392 u46 46),(R u1 Z14 1)⟩,⟨Z1079,(R (R Z4890 u78 78) u114 114),Z1079,Z1079⟩,⟨Z1937,(R Z5474 u91 91),Z1937,Z1937⟩,⟨(R u53 Z2729 53),Z6656,(R u53 Z2729 53),(R u53 Z2729 53)⟩⟩,⟨⟨Z254,Z3782,Z7507,Z254⟩,⟨Z1212,(R (R Z4971 u15 15) u79 79),Z1212,Z1212⟩,⟨Z2073,Z5813,Z2073,Z2073⟩,⟨(R u128 Z2896 128),Z6813,(R u128 Z2896 128),(R u128 Z2896 128)⟩⟩,⟨⟨(R (R Z540 u79 79) u91 91),(R (R Z4060 u15 15) u79 79),(R Z7658 u52 52),(R (R Z540 u79 79) u91 91)⟩,⟨Z1470,Z5085,Z1470,Z1470⟩,⟨Z2250,(R Z6094 u52 52),Z2250,Z2250⟩,⟨Z3052,Z6972,Z3052,Z3052⟩⟩,⟨⟨Z871,(R (R (R Z4750 u15 15) u78 78) u79 79),(R Z7806 u52 52),Z871⟩,⟨(R u128 (R u96 Z1648 96) 128),Z5282,(R u128 (R u96 Z1648 96) 128),(R u128 (R u96 Z1648 96) 128)⟩,⟨Z2463,Z6378,Z2463,Z2463⟩,⟨(R u128 (R u96 Z3310 96) 128),Z7243,(R u128 (R u96 Z3310 96) 128),(R u128 (R u96 Z3310 96) 128)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z39 1) 4),Z3606,(R Z7421 u52 52),(R u4 (R u1 Z39 1) 4)⟩,⟨Z1116,(R (R Z4909 u15 15) u79 79),Z1116,Z1116⟩,⟨Z1970,(R Z5501 u91 91),Z1970,Z1970⟩,⟨(R u117 Z2749 117),Z6716,(R u117 Z2749 117),(R u117 Z2749 117)⟩⟩,⟨⟨(R u103 Z323 103),Z3832,(R Z7542 u46 46),(R u103 Z323 103)⟩,⟨(R u121 Z1270 121),(R (R Z5021 u15 15) u79 79),(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨(R u121 Z2128 121),(R Z5842 u114 114),(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨(R u57 Z2927 57),Z6839,(R u57 Z2927 57),(R u57 Z2927 57)⟩⟩,⟨⟨(R u74 (R u68 Z587 68) 74),(R (R (R Z4100 u15 15) u79 79) u114 114),(R Z7695 u52 52),(R u74 (R u68 Z587 68) 74)⟩,⟨Z1500,Z5158,Z1500,Z1500⟩,⟨Z2278,(R Z6218 u46 46),Z2278,Z2278⟩,⟨(R u57 (R u53 Z3110 53) 57),Z7006,(R u57 (R u53 Z3110 53) 57),(R u57 (R u53 Z3110 53) 57)⟩⟩,⟨⟨Z935,(R Z4776 u78 78),Z935,Z935⟩,⟨(R Z1734 u42 42),(R Z5302 u114 114),(R Z1734 u42 42),(R Z1734 u42 42)⟩,⟨Z2495,Z6450,Z2495,Z2495⟩,⟨Z3373,Z7278,Z3373,Z3373⟩⟩⟩,⟨⟨⟨(R u68 Z162 68),Z3675,Z7441,(R u68 Z162 68)⟩,⟨Z1135,(R (R Z4930 u15 15) u79 79),Z1135,Z1135⟩,⟨(R u103 Z2016 103),Z5570,(R u103 Z2016 103),(R u103 Z2016 103)⟩,⟨(R u117 Z2782 117),Z6755,(R u117 Z2782 117),(R u117 Z2782 117)⟩⟩,⟨⟨(R u68 Z367 68),Z3875,Z7591,(R u68 Z367 68)⟩,⟨(R u74 Z1328 74),(R (R Z5037 u15 15) u79 79),(R u74 Z1328 74),(R u74 Z1328 74)⟩,⟨Z2190,Z5974,Z2190,Z2190⟩,⟨(R u121 Z2944 121),(R Z6872 u52 52),(R u121 Z2944 121),(R u121 Z2944 121)⟩⟩,⟨⟨(R Z650 u78 78),Z4219,Z7736,(R Z650 u78 78)⟩,⟨Z1531,(R Z5182 u114 114),Z1531,Z1531⟩,⟨Z2336,Z6274,Z2336,Z2336⟩,⟨(R u128 Z3197 128),Z7189,(R u128 Z3197 128),(R u128 Z3197 128)⟩⟩,⟨⟨(R u4 Z984 4),(R Z4797 u78 78),(R u4 Z984 4),(R u4 Z984 4)⟩,⟨(R u4 Z1822 4),Z5333,(R u4 Z1822 4),(R u4 Z1822 4)⟩,⟨Z2613,Z6514,Z2613,Z2613⟩,⟨Z3443,Z7321,Z3443,Z3443⟩⟩⟩,⟨⟨⟨(R u65 Z206 65),Z3735,Z7462,(R u65 Z206 65)⟩,⟨Z1172,(R (R Z4949 u15 15) u79 79),Z1172,Z1172⟩,⟨Z2047,(R Z5695 u114 114),Z2047,Z2047⟩,⟨(R u117 Z2843 117),Z6787,(R u117 Z2843 117),(R u117 Z2843 117)⟩⟩,⟨⟨(R u65 Z424 65),(R Z4003 u78 78),(R Z7630 u52 52),(R u65 Z424 65)⟩,⟨Z1403,(R (R Z5053 u15 15) u79 79),Z1403,Z1403⟩,⟨Z2223,(R Z6022 u52 52),Z2223,Z2223⟩,⟨(R u57 Z3001 57),(R Z6928 u46 46),(R u57 Z3001 57),(R u57 Z3001 57)⟩⟩,⟨⟨(R Z784 u32 32),Z4672,(R Z7763 u46 46),(R Z784 u32 32)⟩,⟨(R u96 Z1583 96),(R Z5221 u91 91),(R u96 Z1583 96),(R u96 Z1583 96)⟩,⟨Z2404,Z6322,Z2404,Z2404⟩,⟨(R u128 Z3247 128),Z7219,(R u128 Z3247 128),(R u128 Z3247 128)⟩⟩,⟨⟨(R u53 Z1032 53),(R Z4846 u78 78),(R u53 Z1032 53),(R u53 Z1032 53)⟩,⟨(R u53 Z1877 53),Z5411,(R u53 Z1877 53),(R u53 Z1877 53)⟩,⟨Z2698,Z6578,Z2698,Z2698⟩,⟨Z3527,Z7356,Z3527,Z3527⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3586,Z7399,(R u65 Z24 65)⟩,⟨Z1093,(R Z4895 u78 78),Z1093,Z1093⟩,⟨Z1952,(R Z5478 u91 91),Z1952,Z1952⟩,⟨(R u53 Z2736 53),Z6664,(R u53 Z2736 53),(R u53 Z2736 53)⟩⟩,⟨⟨Z270,Z3787,Z7512,Z270⟩,⟨(R u96 Z1219 96),(R (R Z4975 u15 15) u79 79),(R u96 Z1219 96),(R u96 Z1219 96)⟩,⟨(R u57 Z2095 57),Z5819,(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨(R u128 Z2902 128),Z6818,(R u128 Z2902 128),(R u128 Z2902 128)⟩⟩,⟨⟨Z546,(R (R Z4068 u15 15) u79 79),(R Z7674 u46 46),Z546⟩,⟨Z1476,(R Z5095 u91 91),Z1476,Z1476⟩,⟨(R Z2264 u42 42),Z6178,(R Z2264 u42 42),(R Z2264 u42 42)⟩,⟨(R Z3075 u64 64),(R Z6978 u46 46),(R Z3075 u64 64),(R Z3075 u64 64)⟩⟩,⟨⟨Z891,(R Z4754 u78 78),(R Z7823 u46 46),Z891⟩,⟨(R u128 (R u96 Z1652 96) 128),(R Z5286 u114 114),(R u128 (R u96 Z1652 96) 128),(R u128 (R u96 Z1652 96) 128)⟩,⟨(R (R Z2478 u46 46) u64 64),(R Z6394 u52 52),(R (R Z2478 u46 46) u64 64),(R (R Z2478 u46 46) u64 64)⟩,⟨Z3323,Z7250,Z3323,Z3323⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z92 1) 4),Z3633,Z7427,(R u4 (R u1 Z92 1) 4)⟩,⟨Z1121,(R (R (R Z4915 u15 15) u79 79) u114 114),Z1121,Z1121⟩,⟨Z1974,(R Z5507 u91 91),Z1974,Z1974⟩,⟨Z2753,Z6721,Z2753,Z2753⟩⟩,⟨⟨(R u4 Z339 4),Z3840,Z7568,(R u4 Z339 4)⟩,⟨(R Z1282 u91 91),(R (R Z5025 u15 15) u79 79),(R Z1282 u91 91),(R Z1282 u91 91)⟩,⟨(R u106 Z2173 106),Z5852,(R u106 Z2173 106),(R u106 Z2173 106)⟩,⟨(R u121 Z2932 121),(R Z6844 u46 46),(R u121 Z2932 121),(R u121 Z2932 121)⟩⟩,⟨⟨Z605,(R (R Z4109 u15 15) u79 79),(R Z7710 u52 52),Z605⟩,⟨Z1508,Z5162,Z1508,Z1508⟩,⟨Z2313,Z6234,Z2313,Z2313⟩,⟨(R u121 (R u117 Z3136 117) 121),(R Z7025 u52 52),(R u121 (R u117 Z3136 117) 121),(R u121 (R u117 Z3136 117) 121)⟩⟩,⟨⟨Z950,(R Z4781 u78 78),Z950,Z950⟩,⟨(R (R Z1761 u66 66) u114 114),Z5308,(R (R Z1761 u66 66) u114 114),(R (R Z1761 u66 66) u114 114)⟩,⟨(R u128 Z2499 128),Z6462,(R u128 Z2499 128),(R u128 Z2499 128)⟩,⟨Z3380,Z7284,Z3380,Z3380⟩⟩⟩,⟨⟨⟨(R u68 Z170 68),Z3690,Z7448,(R u68 Z170 68)⟩,⟨Z1150,(R (R Z4934 u15 15) u79 79),Z1150,Z1150⟩,⟨(R u103 Z2022 103),Z5585,(R u103 Z2022 103),(R u103 Z2022 103)⟩,⟨(R u117 Z2789 117),Z6761,(R u117 Z2789 117),(R u117 Z2789 117)⟩⟩,⟨⟨(R u68 Z377 68),Z3879,Z7599,(R u68 Z377 68)⟩,⟨Z1343,(R (R Z5041 u15 15) u79 79),Z1343,Z1343⟩,⟨Z2195,Z5986,Z2195,Z2195⟩,⟨(R u57 Z2948 57),(R (R Z6879 u46 46) u52 52),(R u57 Z2948 57),(R u57 Z2948 57)⟩⟩,⟨⟨Z660,Z4252,Z7742,Z660⟩,⟨(R u96 Z1539 96),Z5192,(R u96 Z1539 96),(R u96 Z1539 96)⟩,⟨Z2347,(R Z6286 u52 52),Z2347,Z2347⟩,⟨Z3209,Z7193,Z3209,Z3209⟩⟩,⟨⟨(R u68 Z1004 68),(R (R Z4806 u78 78) u91 91),(R u68 Z1004 68),(R u68 Z1004 68)⟩,⟨(R u4 Z1833 4),Z5382,(R u4 Z1833 4),(R u4 Z1833 4)⟩,⟨Z2639,Z6534,Z2639,Z2639⟩,⟨Z3458,(R Z7328 u46 46),Z3458,Z3458⟩⟩⟩,⟨⟨⟨(R u65 Z213 65),Z3741,(R Z7470 u46 46),(R u65 Z213 65)⟩,⟨Z1178,(R (R (R Z4954 u15 15) u79 79) u91 91),Z1178,Z1178⟩,⟨(R Z2055 u39 39),Z5704,(R Z2055 u39 39),(R Z2055 u39 39)⟩,⟨(R u117 Z2847 117),Z6795,(R u117 Z2847 117),(R u117 Z2847 117)⟩⟩,⟨⟨(R u65 Z431 65),(R Z4023 u78 78),(R Z7639 u46 46),(R u65 Z431 65)⟩,⟨(R Z1415 u32 32),(R Z5058 u91 91),(R Z1415 u32 32),(R Z1415 u32 32)⟩,⟨Z2233,Z6050,Z2233,Z2233⟩,⟨(R u57 Z3011 57),Z6936,(R u57 Z3011 57),(R u57 Z3011 57)⟩⟩,⟨⟨Z811,(R (R (R Z4735 u15 15) u78 78) u79 79),Z7779,Z811⟩,⟨(R u96 Z1635 96),Z5228,(R u96 Z1635 96),(R u96 Z1635 96)⟩,⟨(R (R Z2426 u15 15) u39 39),Z6332,(R (R Z2426 u15 15) u39 39),(R (R Z2426 u15 15) u39 39)⟩,⟨(R u128 (R u96 Z3294 96) 128),(R Z7223 u46 46),(R u128 (R u96 Z3294 96) 128),(R u128 (R u96 Z3294 96) 128)⟩⟩,⟨⟨(R u53 Z1043 53),(R (R Z4870 u78 78) u114 114),(R u53 Z1043 53),(R u53 Z1043 53)⟩,⟨(R u117 (R u103 Z1900 103) 117),(R Z5423 u91 91),(R u117 (R u103 Z1900 103) 117),(R u117 (R u103 Z1900 103) 117)⟩,⟨(R Z2713 u114 114),Z6602,(R Z2713 u114 114),(R Z2713 u114 114)⟩,⟨Z3534,(R Z7360 u52 52),Z3534,Z3534⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z3594,(R Z7407 u46 46),(R u65 Z29 65)⟩,⟨Z1103,(R Z4900 u78 78),Z1103,Z1103⟩,⟨Z1961,(R (R Z5482 u91 91) u114 114),Z1961,Z1961⟩,⟨(R u117 Z2740 117),Z6678,(R u117 Z2740 117),(R u117 Z2740 117)⟩⟩,⟨⟨(R (R Z279 u66 66) u78 78),Z3803,Z7525,(R (R Z279 u66 66) u78 78)⟩,⟨(R u96 Z1226 96),(R (R Z4993 u15 15) u79 79),(R u96 Z1226 96),(R u96 Z1226 96)⟩,⟨(R u121 (R u106 Z2112 106) 121),Z5829,(R u121 (R u106 Z2112 106) 121),(R u121 (R u106 Z2112 106) 121)⟩,⟨Z2908,Z6824,Z2908,Z2908⟩⟩,⟨⟨(R u4 Z563 4),(R (R Z4087 u15 15) u79 79),Z7679,(R u4 Z563 4)⟩,⟨Z1484,Z5112,Z1484,Z1484⟩,⟨(R Z2268 u42 42),Z6190,(R Z2268 u42 42),(R Z2268 u42 42)⟩,⟨Z3087,Z6987,Z3087,Z3087⟩⟩,⟨⟨(R Z911 u66 66),(R Z4763 u78 78),(R Z7837 u46 46),(R Z911 u66 66)⟩,⟨(R u1 Z1668 1),Z5291,(R u1 Z1668 1),(R u1 Z1668 1)⟩,⟨Z2484,Z6414,Z2484,Z2484⟩,⟨Z3341,Z7254,Z3341,Z3341⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z118 65) 68),Z3644,Z7431,(R u68 (R u65 Z118 65) 68)⟩,⟨Z1125,(R (R Z4919 u15 15) u79 79),Z1125,Z1125⟩,⟨(R u103 Z2005 103),Z5528,(R u103 Z2005 103),(R u103 Z2005 103)⟩,⟨(R u53 Z2757 53),Z6728,(R u53 Z2757 53),(R u53 Z2757 53)⟩⟩,⟨⟨(R u4 Z346 4),Z3859,(R Z7576 u52 52),(R u4 Z346 4)⟩,⟨(R Z1311 u10 10),(R (R Z5029 u15 15) u79 79),(R Z1311 u10 10),(R Z1311 u10 10)⟩,⟨(R u106 (R u74 Z2177 74) 106),Z5864,(R u106 (R u74 Z2177 74) 106),(R u106 (R u74 Z2177 74) 106)⟩,⟨(R u121 Z2936 121),Z6851,(R u121 Z2936 121),(R u121 Z2936 121)⟩⟩,⟨⟨(R Z621 u15 15),(R (R Z4115 u15 15) u79 79),(R Z7721 u52 52),(R Z621 u15 15)⟩,⟨Z1518,Z5170,Z1518,Z1518⟩,⟨(R Z2320 u46 46),Z6248,(R Z2320 u46 46),(R Z2320 u46 46)⟩,⟨Z3158,(R (R Z7032 u46 46) u52 52),Z3158,Z3158⟩⟩,⟨⟨(R Z967 u91 91),(R Z4785 u78 78),(R Z967 u91 91),(R Z967 u91 91)⟩,⟨(R u103 Z1797 103),Z5312,(R u103 Z1797 103),(R u103 Z1797 103)⟩,⟨(R u57 (R u53 Z2518 53) 57),(R Z6478 u46 46),(R u57 (R u53 Z2518 53) 57),(R u57 (R u53 Z2518 53) 57)⟩,⟨Z3386,(R Z7290 u52 52),Z3386,Z3386⟩⟩⟩,⟨⟨⟨(R u68 (R Z174 u66 66) 68),Z3697,Z7453,(R u68 (R Z174 u66 66) 68)⟩,⟨Z1154,(R (R Z4938 u15 15) u79 79),Z1154,Z1154⟩,⟨(R u103 Z2026 103),Z5680,(R u103 Z2026 103),(R u103 Z2026 103)⟩,⟨(R u53 Z2808 53),Z6773,(R u53 Z2808 53),(R u53 Z2808 53)⟩⟩,⟨⟨Z387,Z3883,Z7618,Z387⟩,⟨Z1349,(R (R (R Z5045 u15 15) u79 79) u114 114),Z1349,Z1349⟩,⟨Z2202,Z5992,Z2202,Z2202⟩,⟨(R u57 Z2955 57),Z6903,(R u57 Z2955 57),(R u57 Z2955 57)⟩⟩,⟨⟨(R Z676 u46 46),(R Z4368 u91 91),(R Z7750 u46 46),(R Z676 u46 46)⟩,⟨Z1553,Z5199,Z1553,Z1553⟩,⟨(R u106 Z2380 106),Z6302,(R u106 Z2380 106),(R u106 Z2380 106)⟩,⟨(R Z3233 u64 64),Z7197,(R Z3233 u64 64),(R Z3233 u64 64)⟩⟩,⟨⟨(R u68 Z1012 68),(R Z4822 u78 78),(R u68 Z1012 68),(R u68 Z1012 68)⟩,⟨(R u68 Z1853 68),Z5390,(R u68 Z1853 68),(R u68 Z1853 68)⟩,⟨Z2649,Z6548,Z2649,Z2649⟩,⟨Z3472,Z7337,Z3472,Z3472⟩⟩⟩,⟨⟨⟨Z225,Z3759,(R Z7479 u46 46),Z225⟩,⟨Z1182,(R (R (R (R Z4960 u15 15) u79 79) u91 91) u114 114),Z1182,Z1182⟩,⟨(R u103 Z2059 103),Z5800,(R u103 Z2059 103),(R u103 Z2059 103)⟩,⟨(R (R Z2881 u52 52) u64 64),Z6799,(R (R Z2881 u52 52) u64 64),(R (R Z2881 u52 52) u64 64)⟩⟩,⟨⟨(R u106 (R u74 Z482 74) 106),(R Z4040 u78 78),Z7645,(R u106 (R u74 Z482 74) 106)⟩,⟨(R u96 Z1432 96),(R Z5067 u114 114),(R u96 Z1432 96),(R u96 Z1432 96)⟩,⟨Z2238,Z6068,Z2238,Z2238⟩,⟨(R u57 Z3015 57),(R Z6944 u52 52),(R u57 Z3015 57),(R u57 Z3015 57)⟩⟩,⟨⟨(R u65 Z840 65),(R (R (R Z4742 u15 15) u78 78) u79 79),Z7784,(R u65 Z840 65)⟩,⟨(R u128 (R u96 Z1639 96) 128),Z5234,(R u128 (R u96 Z1639 96) 128),(R u128 (R u96 Z1639 96) 128)⟩,⟨(R u103 Z2438 103),Z6340,(R u103 Z2438 103),(R u103 Z2438 103)⟩,⟨(R u128 (R u96 Z3300 96) 128),Z7228,(R u128 (R u96 Z3300 96) 128),(R u128 (R u96 Z3300 96) 128)⟩⟩,⟨⟨(R u117 Z1059 117),(R Z4879 u78 78),(R u117 Z1059 117),(R u117 Z1059 117)⟩,⟨(R u117 (R u103 Z1909 103) 117),(R Z5430 u91 91),(R u117 (R u103 Z1909 103) 117),(R u117 (R u103 Z1909 103) 117)⟩,⟨Z2717,Z6618,Z2717,Z2717⟩,⟨Z3547,Z7367,Z3547,Z3547⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p40005 ok40005)
