import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H2_R1_H1_R1_H3_R1_H3_R1_H2_R1_H1_R1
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
private def s26114 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 14227767303) (lf 155653) (lf 155653)) (node (lf 11611234443) (lf 8486529207877977800782) (lf 11611234443) (lf 11611234443)) (node (lf 131406606491791) (lf 7674521152677973508110) (lf 131406606491791) (lf 131406606491791)) (node (lf 16443416757) (lf 999913477626265638) (lf 16443416757) (lf 16443416757))) (node (node (lf 1646745) (lf 126450683084805) (lf 1646745) (lf 1646745)) (node (lf 11215841098488869093392) (lf 140752723279892) (lf 11215841098488869093392) (lf 11215841098488869093392)) (node (lf 9076798002144061571270) (lf 7010483405318030360596) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 3514795) (lf 7969930297422576746566) (lf 3514795) (lf 3514795))) (node (node (lf 945853788350218387) (lf 113261777895476) (lf 945853788350218387) (lf 945853788350218387)) (node (lf 34638710399003) (lf 1130506871703568422) (lf 34638710399003) (lf 34638710399003)) (node (lf 1099004218327990436) (lf 855766399552307222) (lf 1099004218327990436) (lf 1099004218327990436)) (lf 3490125)) (node (node (lf 1318945) (lf 7896134307331279798330) (lf 1318945) (lf 1318945)) (node (lf 1026937276495052932) (lf 1022435876628267088) (lf 1026937276495052932) (lf 1026937276495052932)) (node (lf 2089199) (lf 7674638256163890004000) (lf 2089199) (lf 2089199)) (lf 3441023))) (node (node (node (lf 1597575) (lf 15435874309) (lf 1597575) (lf 1597575)) (node (lf 90673421238057828838834188) (lf 124805308178464) (lf 90673421238057828838834188) (lf 90673421238057828838834188)) (node (lf 5839167571) (lf 6789122473134578204686) (lf 5839167571) (lf 5839167571)) (node (lf 16577667257) (lf 1153029268558086192) (lf 16577667257) (lf 16577667257))) (node (node (lf 9887797121270329483268) (lf 837764092583657516) (lf 9887797121270329483268) (lf 9887797121270329483268)) (node (lf 3691405347) (lf 138003608682518) (lf 3691405347) (lf 3691405347)) (node (lf 14564384921) (lf 999907978860085268) (lf 14564384921) (lf 14564384921)) (lf 3227925)) (node (node (lf 963853893275631750) (lf 8412670159695316156468) (lf 963853893275631750) (lf 963853893275631750)) (node (lf 33539064504365) (lf 1022425978875985968) (lf 33539064504365) (lf 33539064504365)) (node (lf 1621353596925313064) (lf 828750296124751898) (lf 1621353596925313064) (lf 1621353596925313064)) (lf 3227993)) (node (node (lf 88255274414891845003001860) (lf 14630469708) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 8486466157489704943750) (lf 6051198665889813790732) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 140753462198480) (lf 999913477223612448) (lf 140753462198480) (lf 140753462198480)) (lf 954858787440328750))) (node (node (node (lf 1105927) (lf 125353386082380) (lf 1105927) (lf 1105927)) (node (lf 6936768500368374268044) (lf 1022435872064864268) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 48933972254741) (lf 1153018271159943182) (lf 48933972254741) (lf 48933972254741)) (node (lf 2072827) (lf 1153040264211398712) (lf 2072827) (lf 2072827))) (node (node (lf 1187857) (lf 7896161321232462676012) (lf 1187857) (lf 1187857)) (node (lf 93091568025196665124454420) (lf 1022408385615937568) (lf 93091568025196665124454420) (lf 93091568025196665124454420)) (node (lf 2072795) (lf 140747554897942) (lf 2072795) (lf 2072795)) (lf 3457325)) (node (node (lf 10805780631) (lf 13825065014) (lf 10805780631) (lf 10805780631)) (node (lf 69823216705591) (lf 1130512370738184252) (lf 69823216705591) (lf 69823216705591)) (node (lf 1941675) (lf 140749299908634) (lf 1941675) (lf 1941675)) (lf 3457381)) (node (node (lf 88858040197222780681601030) (lf 126458065109076) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 14564270277) (lf 7010501415318493364236) (lf 14564270277) (lf 14564270277)) (node (lf 111830139851395718072385586) (lf 792723701350400036) (lf 111830139851395718072385586) (lf 111830139851395718072385586)) (lf 102263507337270))) (node (node (node (lf 335897) (lf 1144030862645379156) (lf 335897) (lf 335897)) (node (lf 105015240155303) (lf 124804502077460) (lf 105015240155303) (lf 105015240155303)) (node (lf 9002984002601856041108) (lf 1153040261392826382) (lf 9002984002601856041108) (lf 9002984002601856041108)) (node (lf 14093884496544902529086) (lf 999906882167013438) (lf 14093884496544902529086) (lf 14093884496544902529086))) (node (node (lf 11879456909) (lf 126455514972206) (lf 11879456909) (lf 11879456909)) (node (lf 9002857885867424645268) (lf 1022413883442593828) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 1859683) (lf 7010510428015306260502) (lf 1859683) (lf 1859683)) (lf 3391803)) (node (node (lf 1548449) (lf 1135024762163740726) (lf 1548449) (lf 1548449)) (node (lf 13356277955) (lf 124807321288766) (lf 13356277955) (lf 13356277955)) (node (lf 8389500973) (lf 122060286918682) (lf 8389500973) (lf 8389500973)) (lf 3506547)) (node (node (lf 3825606697) (lf 17046683744) (lf 3825606697) (lf 3825606697)) (node (lf 12249124497688531386380) (lf 999907978323214348) (lf 12249124497688531386380) (lf 12249124497688531386380)) (node (lf 9224480056518695862450) (lf 792724800862027814) (lf 9224480056518695862450) (lf 9224480056518695862450)) (lf 102263507484730)))) (node (node (node (node (lf 548871) (lf 14630469637) (lf 548871) (lf 548871)) (node (lf 12550758563) (lf 1144030862041153620) (lf 12550758563) (lf 12550758563)) (node (lf 8781650092566125297806) (lf 720654007852548110) (lf 8781650092566125297806) (lf 8781650092566125297806)) (node (lf 8523800631) (lf 828759095439196208) (lf 8523800631) (lf 8523800631))) (node (node (lf 1006739467) (lf 139646433230853) (lf 1006739467) (lf 1006739467)) (node (lf 97318524526761) (lf 1022408384944848918) (lf 97318524526761) (lf 97318524526761)) (node (lf 9076798002144061472918) (lf 7231862348601457147924) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 3211529) (lf 999917877820325958) (lf 3211529) (lf 3211529))) (node (node (lf 83418980840614172431630340) (lf 12080382004) (lf 83418980840614172431630340) (lf 83418980840614172431630340)) (node (lf 94905178115550791936065562) (lf 1022425978204897318) (lf 94905178115550791936065562) (lf 94905178115550791936065562)) (node (lf 108203214782563847118798886) (lf 882787997316579350) (lf 108203214782563847118798886) (lf 108203214782563847118798886)) (lf 3490127)) (node (node (lf 2617548835) (lf 9298113878533520130106) (lf 2617548835) (lf 2617548835)) (node (lf 98530627489893313900199942) (lf 140752723771472) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 16040911055) (lf 7010609512704666730528) (lf 16040911055) (lf 16040911055)) (lf 1105925))) (node (node (node (lf 1335443) (lf 16912523388) (lf 1335443) (lf 1335443)) (node (lf 97318390292621) (lf 1022399588180606988) (lf 97318390292621) (lf 97318390292621)) (node (lf 14698586323) (lf 7674566188674247294990) (lf 14698586323) (lf 14698586323)) (node (lf 17248755897) (lf 1153035865627951152) (lf 17248755897) (lf 17248755897))) (node (node (lf 774698310208405636) (lf 11543347244) (lf 774698310208405636) (lf 774698310208405636)) (node (lf 12550824099) (lf 124806918242330) (lf 12550824099) (lf 12550824099)) (node (lf 1794139) (lf 140752387735572) (lf 1794139) (lf 1794139)) (lf 3162391)) (node (node (lf 1253401) (lf 9371909858729212428340) (lf 1253401) (lf 1253401)) (node (lf 103916399665325) (lf 124806381764656) (lf 103916399665325) (lf 103916399665325)) (node (lf 892971) (lf 936836688792256538) (lf 892971) (lf 892971)) (lf 3391835)) (node (node (lf 125905692565667) (lf 17046683724) (lf 125905692565667) (lf 125905692565667)) (node (lf 5973286983) (lf 675616911664529420) (lf 5973286983) (lf 5973286983)) (node (lf 140753461969072) (lf 972865487422292000) (lf 140753461969072) (lf 140753461969072)) (lf 12080685108))) (node (node (node (lf 581639) (lf 113258758144078) (lf 581639) (lf 581639)) (node (lf 8707709974640019669132) (lf 140752723214348) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 12544308434414017740820) (lf 1153024868229808142) (lf 12544308434414017740820) (lf 12544308434414017740820)) (node (lf 2072701) (lf 7674701321951836094524) (lf 2072701) (lf 2072701))) (node (node (lf 5435957263) (lf 8412526041208705155118) (lf 5435957263) (lf 5435957263)) (node (lf 103915996995749) (lf 855771896774901792) (lf 103915996995749) (lf 103915996995749)) (node (lf 140202699612375) (lf 7010483406417541988374) (lf 140202699612375) (lf 140202699612375)) (lf 3211569)) (node (node (lf 12416393365) (lf 786486) (lf 12416393365) (lf 12416393365)) (node (lf 4228309039) (lf 138001326604348) (lf 4228309039) (lf 4228309039)) (node (lf 1958059) (lf 140750105313306) (lf 1958059) (lf 1958059)) (lf 3457383)) (node (node (lf 8486285992611741450374) (lf 14362083414) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 5302231115) (lf 6936768482219049484300) (lf 5302231115) (lf 5302231115)) (node (lf 2007251) (lf 7010609514903689986084) (lf 2007251) (lf 2007251)) (lf 8926101558))) (node (node (node (lf 1187975) (lf 1035945571099918422) (lf 1187975) (lf 1187975)) (node (lf 131403519221903) (lf 1022413882368851988) (lf 131403519221903) (lf 131403519221903)) (node (lf 12618104419557713788950) (lf 675621309711040532) (lf 12618104419557713788950) (lf 12618104419557713788950)) (node (lf 141304358756543) (lf 1153035866567475262) (lf 141304358756543) (lf 141304358756543))) (node (node (lf 14027202705) (lf 9371900848231422787630) (lf 14027202705) (lf 14027202705)) (node (lf 93696104730989123407855654) (lf 1022424878559035428) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 1876195) (lf 7010555464011580047382) (lf 1876195) (lf 1876195)) (lf 3522875)) (node (node (lf 1548429) (lf 1135033558256894006) (lf 1548429) (lf 1548429)) (node (lf 14161600707) (lf 1022435875822960708) (lf 14161600707) (lf 14161600707)) (node (lf 1941677) (lf 17181687834) (lf 1941677) (lf 1941677)) (lf 3187075)) (node (node (lf 11879653543) (lf 139653412798566) (lf 11879653543) (lf 11879653543)) (node (lf 12322920481182758551622) (lf 666610811921399822) (lf 12322920481182758551622) (lf 12322920481182758551622)) (node (lf 8389566517) (lf 828753597881057318) (lf 8389566517) (lf 8389566517)) (lf 102261024309253)))) (node (node (node (node (lf 77978150488493595035746308) (lf 786437) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 26941055131661) (lf 8486529212276024311894) (lf 26941055131661) (lf 26941055131661)) (node (lf 53331750412365) (lf 855761998686928910) (lf 53331750412365) (lf 53331750412365)) (node (lf 2089207) (lf 7305757426680649449520) (lf 2089207) (lf 2089207))) (node (node (lf 13624254603) (lf 1144039658738401380) (lf 13624254603) (lf 13624254603)) (node (lf 11879702673) (lf 855766399216762902) (lf 11879702673) (lf 11879702673)) (node (lf 53332287332425) (lf 6936768486617095995412) (lf 53332287332425) (lf 53332287332425)) (node (lf 3326217) (lf 122059750178896) (lf 3326217) (lf 3326217))) (node (node (lf 117110136283283) (lf 139650057355316) (lf 117110136283283) (lf 117110136283283)) (node (lf 103916399648939) (lf 122056931762214) (lf 103916399648939) (lf 103916399648939)) (node (lf 1108016365720846534) (lf 936831192845123606) (lf 1108016365720846534) (lf 1108016365720846534)) (lf 3375445)) (node (node (lf 11476983971) (lf 1135009369001033786) (lf 11476983971) (lf 11476983971)) (node (lf 127007486189767) (lf 140752723837016) (lf 127007486189767) (lf 127007486189767)) (node (lf 16040714415) (lf 7231979448788838760480) (lf 16040714415) (lf 16040714415)) (lf 954857687928700972))) (node (node (node (lf 106501) (lf 17046741118) (lf 106501) (lf 106501)) (node (lf 97318390243469) (lf 1022408384273760268) (lf 97318390243469) (lf 97318390243469)) (node (lf 14430134467) (lf 1153011674090078222) (lf 14430134467) (lf 14430134467)) (node (lf 135256306548920) (lf 140749300367408) (lf 135256306548920) (lf 135256306548920))) (node (node (lf 81605370723237347941498886) (lf 119858310889516) (lf 81605370723237347941498886) (lf 81605370723237347941498886)) (node (lf 33538661834789) (lf 124807857881114) (lf 33538661834789) (lf 33538661834789)) (node (lf 12765696388194831515674) (lf 828744798566563862) (lf 12765696388194831515674) (lf 12765696388194831515674)) (lf 3244315)) (node (node (lf 5972893719) (lf 12482723894) (lf 5972893719) (lf 5972893719)) (node (lf 16980091067) (lf 1022424879901212728) (lf 16980091067) (lf 16980091067)) (node (lf 811083) (lf 140748226035738) (lf 811083) (lf 811083)) (lf 3539291)) (node (node (lf 6641602578041397330052) (lf 125358150811726) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 7047028805) (lf 720652908340920332) (lf 7047028805) (lf 7047028805)) (node (lf 958547) (lf 7010510435711887654948) (lf 958547) (lf 958547)) (lf 981883683739484212))) (node (node (node (lf 1630343) (lf 963886877550231636) (lf 1630343) (lf 1630343)) (node (lf 26941189316623) (lf 1022405085873045518) (lf 26941189316623) (lf 26941189316623)) (node (lf 14295916741) (lf 1153025967741452302) (lf 14295916741) (lf 14295916741)) (node (lf 1711436586065690684) (lf 1153025970828460092) (lf 1711436586065690684) (lf 1711436586065690684))) (node (node (lf 3288604689) (lf 102266258800686) (lf 3288604689) (lf 3288604689)) (node (lf 134702591025317) (lf 1022425977802244128) (lf 134702591025317) (lf 134702591025317)) (node (lf 122610177982670) (lf 999887088273063958) (lf 122610177982670) (lf 122610177982670)) (lf 3375413)) (node (node (lf 14564139161) (lf 17046683702) (lf 14564139161) (lf 14564139161)) (node (lf 140200551866543) (lf 1130512370872401982) (lf 140200551866543) (lf 140200551866543)) (node (lf 2056363) (lf 122058541875226) (lf 2056363) (lf 2056363)) (lf 3391851)) (node (node (lf 1384489) (lf 14630518874) (lf 1384489) (lf 1384489)) (node (lf 14698537163) (lf 1153018271025725452) (lf 14698537163) (lf 14698537163)) (node (lf 2023635) (lf 1153025969217847332) (lf 2023635) (lf 2023635)) (lf 125353251864630))) (node (node (node (lf 1187973) (lf 119855827910746) (lf 1187973) (lf 1187973)) (node (lf 131403384938639) (lf 1130507970007253012) (lf 131403384938639) (lf 131403384938639)) (node (lf 135804653084887) (lf 7010438369321756573716) (lf 135804653084887) (lf 135804653084887)) (node (lf 9445881521099733975230) (lf 999907982081310788) (lf 9445881521099733975230) (lf 9445881521099733975230))) (node (node (lf 3422724115) (lf 963869282075590708) (lf 3422724115) (lf 3422724115)) (node (lf 31339772813337) (lf 124809469263908) (lf 31339772813337) (lf 31339772813337)) (node (lf 1876069) (lf 7010609507207108591638) (lf 1876069) (lf 1876069)) (lf 3260741)) (node (node (lf 4228128795) (lf 117660227125306) (lf 4228128795) (lf 4228128795)) (node (lf 55531042086981) (lf 140754334285892) (lf 55531042086981) (lf 55531042086981)) (node (lf 1957999) (lf 7231862355198526914592) (lf 1957999) (lf 1957999)) (lf 3416479)) (node (node (lf 12416589993) (lf 1144030862041055308) (lf 12416589993) (lf 12416589993)) (node (lf 122609573945543) (lf 675618011176157198) (lf 122609573945543) (lf 122609573945543)) (node (lf 2072821) (lf 1153024869840420902) (lf 2072821) (lf 2072821)) (lf 1089612)))) (node (node (node (node (lf 1597573) (lf 15301640197) (lf 1597573) (lf 1597573)) (node (lf 33538393350157) (lf 1144039658134208608) (lf 33538393350157) (lf 33538393350157)) (node (lf 14027448521) (lf 122055320354830) (lf 14027448521) (lf 14027448521)) (node (lf 17114783959) (lf 846773493948710960) (lf 17114783959) (lf 17114783959))) (node (node (lf 1155085) (lf 95669054717996) (lf 1155085) (lf 1155085)) (node (lf 1466419) (lf 1022431474689376278) (lf 1466419) (lf 1466419)) (node (lf 12691792317210438467608) (lf 999902481301864468) (lf 12691792317210438467608) (lf 12691792317210438467608)) (lf 3326221)) (node (node (lf 7822230218758660702340) (lf 1144013269854945332) (lf 7822230218758660702340) (lf 7822230218758660702340)) (node (lf 1126004373065261226) (lf 140754334040102) (lf 1126004373065261226) (lf 1126004373065261226)) (node (lf 57731273498697) (lf 1153040261929697302) (lf 57731273498697) (lf 57731273498697)) (lf 3408215)) (node (node (lf 1351717) (lf 9372080998813587701818) (lf 1351717) (lf 1351717)) (node (lf 7896134315035445444742) (lf 17181925598) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 17248919761) (lf 855771897110446112) (lf 17248919761) (lf 17248919761)) (lf 837765197128482862))) (node (node (node (lf 1155205) (lf 117656804573260) (lf 1155205) (lf 1155205)) (node (lf 130304007577741) (lf 1022421578413490188) (lf 130304007577741) (lf 130304007577741)) (node (lf 1744981) (lf 1153012773601722382) (lf 1744981) (lf 1744981)) (node (lf 1024123) (lf 999903583229427768) (lf 1024123) (lf 1024123))) (node (node (lf 927820697673220230) (lf 139649520484396) (lf 927820697673220230) (lf 927820697673220230)) (node (lf 33538930286613) (lf 16846143514) (lf 33538930286613) (lf 33538930286613)) (node (lf 14698569931) (lf 936831191234068502) (lf 14698569931) (lf 14698569931)) (lf 3227941)) (node (node (lf 3825475609) (lf 102261024309302) (lf 3825475609) (lf 3825475609)) (node (lf 1135011022429913260) (lf 124806918635576) (lf 1135011022429913260) (lf 1135011022429913260)) (node (lf 1958125) (lf 122056931065882) (lf 1958125) (lf 1958125)) (lf 3490145)) (node (node (lf 8412526040113757855876) (lf 117661971955796) (lf 8412526040113757855876) (lf 8412526040113757855876)) (node (lf 13490512069) (lf 7010483400919983849484) (lf 13490512069) (lf 13490512069)) (node (lf 974899) (lf 6789194542823244169252) (lf 974899) (lf 974899)) (lf 1026919680147488820))) (node (node (node (lf 598023) (lf 1026937269984591879) (lf 598023) (lf 598023)) (node (lf 91277957943850287122169870) (lf 1022425976594284558) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 14564368533) (lf 1153030365788028942) (lf 14564368533) (lf 14564368533)) (node (lf 16980484285) (lf 999917877149237308) (lf 16980484285) (lf 16980484285))) (node (node (lf 10805715087) (lf 116559910174766) (lf 10805715087) (lf 10805715087)) (node (lf 9002857885867424759972) (lf 138003608764448) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 53332287299617) (lf 7305649325995941199894) (lf 53332287299617) (lf 53332287299617)) (lf 3473719)) (node (node (lf 12684894357) (lf 963886874261880886) (lf 12684894357) (lf 12684894357)) (node (lf 139650796044462) (lf 1022435875420307518) (lf 139650796044462) (lf 139650796044462)) (node (lf 8389501029) (lf 122059078811674) (lf 8389501029) (lf 8389501029)) (lf 3482023)) (node (node (lf 7046766631) (lf 139652607492186) (lf 7046766631) (lf 7046766631)) (node (lf 981897982089117834) (lf 7231979437793722482700) (lf 981897982089117834) (lf 981897982089117834)) (node (lf 2056371) (lf 1153040262869221412) (lf 2056371) (lf 2056371)) (lf 139647037456438))) (node (node (node (lf 1253521) (lf 1135026961791287386) (lf 1253521) (lf 1253521)) (node (lf 8781505959783715651726) (lf 1022435872601735188) (lf 8781505959783715651726) (lf 8781505959783715651726)) (node (lf 118211661586583) (lf 720657306387431444) (lf 118211661586583) (lf 118211661586583)) (node (lf 2105599) (lf 936856481612562500) (lf 2105599) (lf 2105599))) (node (node (lf 12013707411) (lf 837768493180338228) (lf 12013707411) (lf 12013707411)) (node (lf 12416622761) (lf 140754334023716) (lf 12416622761) (lf 12416622761)) (node (lf 107598678076771388835266596) (lf 7231979443291280621590) (lf 107598678076771388835266596) (lf 107598678076771388835266596)) (lf 3293511)) (node (node (lf 1812127759) (lf 126456320278586) (lf 1812127759) (lf 1812127759)) (node (lf 125908377215173) (lf 138003609075782) (lf 125908377215173) (lf 125908377215173)) (node (lf 8523735119) (lf 999890387479085088) (lf 8523735119) (lf 8523735119)) (lf 3539325)) (node (node (lf 3959808043) (lf 139646433230924) (lf 3959808043) (lf 3959808043)) (node (lf 113813078204559) (lf 6789077437138304417806) (lf 113813078204559) (lf 113813078204559)) (node (lf 16980549861) (lf 1153025969352065062) (lf 16980549861) (lf 16980549861)) (lf 13825064967))))) (node (node (node (node (node (lf 90119) (lf 14228185172) (lf 90119) (lf 90119)) (node (lf 11745452195) (lf 9298185947122674466894) (lf 11745452195) (lf 11745452195)) (node (lf 8781650092566125297862) (lf 7969669057857863204878) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 2023543) (lf 999917875672842278) (lf 2023543) (lf 2023543))) (node (node (lf 1646761) (lf 126452897726560) (lf 1646761) (lf 1646761)) (node (lf 11215841098488869093392) (lf 124804636295190) (lf 11215841098488869093392) (lf 11215841098488869093392)) (node (lf 8191327264458147414166) (lf 7969714097152671875092) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 3547567) (lf 999913479773749318) (lf 3547567) (lf 3547567))) (node (node (lf 1220629) (lf 116560312827956) (lf 1220629) (lf 1220629)) (node (lf 94905178124558541550665770) (lf 1022421580158320678) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (node (lf 9003074083391570215076) (lf 1153025968278323222) (lf 9003074083391570215076) (lf 9003074083391570215076)) (lf 3408207)) (node (node (lf 6509830161) (lf 8412643141396086767674) (lf 6509830161) (lf 6509830161)) (node (lf 1026937276696404100) (lf 124809469624400) (lf 1026937276696404100) (lf 1026937276696404100)) (node (lf 1958095) (lf 999895885037305888) (lf 1958095) (lf 1958095)) (lf 3473791))) (node (node (node (lf 1204363) (lf 15436128358) (lf 1204363) (lf 1204363)) (node (lf 90673421238059478307602444) (lf 124807187226684) (lf 90673421238059478307602444) (lf 90673421238059478307602444)) (node (lf 6107603027) (lf 6936696425724523053070) (lf 6107603027) (lf 6107603027)) (node (lf 17248985305) (lf 999907980739133488) (lf 17248985305) (lf 17248985305))) (node (node (lf 9731940491) (lf 11543167020) (lf 9731940491) (lf 9731940491)) (node (lf 12550840499) (lf 124804636934166) (lf 12550840499) (lf 12550840499)) (node (lf 14564368585) (lf 999913476418306068) (lf 14564368585) (lf 14564368585)) (lf 3277077)) (node (node (lf 963853893275631750) (lf 9371900851529957670964) (lf 963853893275631750) (lf 963853893275631750)) (node (lf 68723570860085) (lf 1022431476434206768) (lf 68723570860085) (lf 68723570860085)) (node (lf 909421) (lf 846764694902669338) (lf 909421) (lf 909421)) (lf 3277145)) (node (node (lf 95119098552483) (lf 786508) (lf 95119098552483) (lf 95119098552483)) (node (lf 1646665) (lf 6936642381429482881036) (lf 1646665) (lf 1646665)) (node (lf 140753462198448) (lf 936836690403262496) (lf 140753462198448) (lf 140753462198448)) (lf 95666572099630))) (node (node (node (lf 122887) (lf 138547391594572) (lf 122887) (lf 122887)) (node (lf 8707709976289488486564) (lf 124809469067276) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 64327135043605) (lf 1153022669206519822) (lf 64327135043605) (lf 64327135043605)) (node (lf 2089211) (lf 140752388030520) (lf 2089211) (lf 2089211))) (node (node (lf 1140973581) (lf 9298122878036193493036) (lf 1140973581) (lf 1140973581)) (node (lf 103916265447603) (lf 1022413883174158368) (lf 103916265447603) (lf 103916265447603)) (node (lf 2072789) (lf 6051252714582900473878) (lf 2072789) (lf 2072789)) (lf 3408175)) (node (node (lf 12416393367) (lf 14227767350) (lf 12416393367) (lf 12416393367)) (node (lf 4228341807) (lf 1022431477239513148) (lf 4228341807) (lf 4228341807)) (node (lf 1958115) (lf 122058139172890) (lf 1958115) (lf 1958115)) (lf 3506533)) (node (node (lf 127005338443943) (lf 138552693194836) (lf 127005338443943) (lf 127005338443943)) (node (lf 14564335817) (lf 7231862344203410636812) (lf 14564335817) (lf 14564335817)) (node (lf 2023669) (lf 1153018272636338212) (lf 2023669) (lf 2023669)) (lf 1089590))) (node (node (node (lf 598057) (lf 981902375571374166) (lf 598057) (lf 598057)) (node (lf 97318524477583) (lf 1022405086275698708) (lf 97318524477583) (lf 97318524477583)) (node (lf 1761367) (lf 122055320993806) (lf 1761367) (lf 1761367)) (node (lf 1720444884832141374) (lf 1153029269497610302) (lf 1720444884832141374) (lf 1720444884832141374))) (node (node (lf 14026940557) (lf 138550143057966) (lf 14026940557) (lf 14026940557)) (node (lf 31339772796967) (lf 1022418281489170468) (lf 31339772796967) (lf 31339772796967)) (node (lf 827491) (lf 7305658333195195957270) (lf 827491) (lf 827491)) (lf 3440955)) (node (node (lf 12684796045) (lf 1026940568519524406) (lf 12684796045) (lf 12684796045)) (node (lf 13624713411) (lf 138001460822078) (lf 13624713411) (lf 13624713411)) (node (lf 7315497005) (lf 118754235842586) (lf 7315497005) (lf 7315497005)) (lf 3539315)) (node (node (lf 7046832169) (lf 138553766936676) (lf 7046832169) (lf 7046832169)) (node (lf 12249124496039062568972) (lf 999917873928011788) (lf 12249124496039062568972) (lf 12249124496039062568972)) (node (lf 2007157) (lf 1153018272770555942) (lf 2007157) (lf 2007157)) (lf 954865384510095418)))) (node (node (node (node (lf 155659) (lf 14630821978) (lf 155659) (lf 155659)) (node (lf 12550758539) (lf 9371981933915436531796) (lf 12550758539) (lf 12550758539)) (node (lf 8781650092566125265038) (lf 792711602964217870) (lf 8781650092566125265038) (lf 8781650092566125265038)) (node (lf 7986798679) (lf 1153022671488221232) (lf 7986798679) (lf 7986798679))) (node (node (lf 1812045835) (lf 139647037456480) (lf 1812045835) (lf 1812045835)) (node (lf 97318524526737) (lf 1022413882503069718) (lf 97318524526737) (lf 97318524526737)) (node (lf 9076798001593970114710) (lf 999889287162134548) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 3227913) (lf 122059079090246) (lf 3227913) (lf 3227913))) (node (node (lf 10182981059645284720644) (lf 125356405981236) (lf 10182981059645284720644) (lf 10182981059645284720644)) (node (lf 94905178124557991190806554) (lf 1022431475763118118) (lf 94905178124557991190806554) (lf 94905178124557991190806554)) (node (lf 108203214782563297027211302) (lf 999907978994302998) (lf 108203214782563297027211302) (lf 108203214782563297027211302)) (lf 3539279)) (node (node (lf 11208532131) (lf 9298140900131284402234) (lf 11208532131) (lf 11208532131)) (node (lf 98531217785703672605851654) (lf 124809469689944) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 16040911023) (lf 999902482107170848) (lf 16040911023) (lf 16040911023)) (lf 11543814188))) (node (node (node (lf 1597587) (lf 16912449543) (lf 1597587) (lf 1597587)) (node (lf 103915460059301) (lf 124803965206540) (lf 103915460059301) (lf 103915460059301)) (node (lf 14295916739) (lf 7969714093854136991758) (lf 14295916739) (lf 14295916739)) (node (lf 140753999134936) (lf 999917876343930928) (lf 140753999134936) (lf 140753999134936))) (node (node (lf 1171471) (lf 113261241024556) (lf 1171471) (lf 1171471)) (node (lf 12550824083) (lf 124807186710554) (lf 12550824083) (lf 12550824083)) (node (lf 1558312547387064394) (lf 720658405899059222) (lf 1558312547387064394) (lf 1558312547387064394)) (lf 3211543)) (node (node (lf 1677910037) (lf 1144013269855109172) (lf 1677910037) (lf 1677910037)) (node (lf 12685107381) (lf 140754334122032) (lf 12685107381) (lf 12685107381)) (node (lf 909411) (lf 972865486348091418) (lf 909411) (lf 909411)) (lf 3440987)) (node (node (lf 125906229436579) (lf 116562057658446) (lf 125906229436579) (lf 125906229436579)) (node (lf 7047028807) (lf 5903633720499123699724) (lf 7047028807) (lf 7047028807)) (node (lf 140753327751344) (lf 1153040262600785952) (lf 140753327751344) (lf 140753327751344)) (lf 12080021511))) (node (node (node (lf 1171591) (lf 1035941173053407310) (lf 1171591) (lf 1171591)) (node (lf 8707709976289488437388) (lf 140754333827084) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 12544308436063486509076) (lf 7674701296663068655630) (lf 12544308436063486509076) (lf 12544308436063486509076)) (node (lf 1711436586065756268) (lf 7969849227131725791292) (lf 1711436586065756268) (lf 1711436586065756268))) (node (node (lf 2214731789) (lf 11677384750) (lf 2214731789) (lf 2214731789)) (node (lf 103916265447589) (lf 1022421579755667488) (lf 103916265447589) (lf 103916265447589)) (node (lf 140202699612367) (lf 7231844335302459260950) (lf 140202699612367) (lf 140202699612367)) (lf 3244337)) (node (node (lf 14563877013) (lf 15301640246) (lf 14563877013) (lf 14563877013)) (node (lf 69823216672815) (lf 140752723607612) (lf 69823216672815) (lf 69823216672815)) (node (lf 1859787) (lf 882809985133166618) (lf 1859787) (lf 1859787)) (lf 3211625)) (node (node (lf 1035920284480454790) (lf 126458199326806) (lf 1035920284480454790) (lf 1035920284480454790)) (node (lf 6107537483) (lf 7010555458514021908492) (lf 6107537483) (lf 6107537483)) (node (lf 2007219) (lf 999902482375606308) (lf 2007219) (lf 2007219)) (lf 117656670355510))) (node (node (node (lf 1253511) (lf 1135024762768031830) (lf 1253511) (lf 1253511)) (node (lf 96218744414351) (lf 1022418280415428628) (lf 96218744414351) (lf 96218744414351)) (node (lf 12618104419007622332438) (lf 5903633724897170210836) (lf 12618104419007622332438) (lf 12618104419007622332438)) (node (lf 140204310257855) (lf 999917877283455038) (lf 140204310257855) (lf 140204310257855))) (node (node (lf 1204243) (lf 1144009971320225838) (lf 1204243) (lf 1204243)) (node (lf 93696104730989123407855638) (lf 1022425978070679588) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 1892579) (lf 999895884366217238) (lf 1892579) (lf 1892579)) (lf 3350935)) (node (node (lf 103364831641740) (lf 12482871354) (lf 103364831641740) (lf 103364831641740)) (node (lf 14161633475) (lf 124809469526084) (lf 14161633475) (lf 14161633475)) (node (lf 16980484325) (lf 6125057710773940551712) (lf 16980484325) (lf 16980484325)) (lf 3219847)) (node (node (lf 12416524455) (lf 139654889193596) (lf 12416524455) (lf 12416524455)) (node (lf 12322920481182758551566) (lf 5903624714399380570126) (lf 12322920481182758551566) (lf 12322920481182758551566)) (node (lf 7852564565) (lf 1153022670817132582) (lf 7852564565) (lf 7852564565)) (lf 1026922978548154426)))) (node (node (node (node (lf 1138821) (lf 1089632) (lf 1138821) (lf 1138821)) (node (lf 24741897609229) (lf 9298185951520720978006) (lf 24741897609229) (lf 24741897609229)) (node (lf 12396576851988690042896) (lf 882783596853805070) (lf 12396576851988690042896) (lf 12396576851988690042896)) (node (lf 2023655) (lf 7674692308155511570480) (lf 2023655) (lf 2023655))) (node (node (lf 11476787339) (lf 1135033558995271782) (lf 11476787339) (lf 11476787339)) (node (lf 11879686313) (lf 1022421579084578838) (lf 11879686313) (lf 11879686313)) (node (lf 53332287332377) (lf 1153018271562596372) (lf 53332287332377) (lf 53332287332377)) (node (lf 3195149) (lf 140752388227152) (lf 3195149) (lf 3195149))) (node (node (lf 12147957909) (lf 927840484519936052) (lf 12147957909) (lf 12147957909)) (node (lf 105015911276715) (lf 138003608813606) (lf 105015911276715) (lf 105015911276715)) (node (lf 1108016365720846502) (lf 1153035863883120662) (lf 1108016365720846502) (lf 1108016365720846502)) (lf 3424597)) (node (node (lf 12013854883) (lf 1144016568389992506) (lf 12013854883) (lf 12013854883)) (node (lf 127008023060679) (lf 140754334449752) (lf 127008023060679) (lf 127008023060679)) (node (lf 17248936145) (lf 7674701306558673305632) (lf 17248936145) (lf 17248936145)) (lf 954857688062918700))) (node (node (node (lf 172037) (lf 17046683655) (lf 172037) (lf 172037)) (node (lf 130304007577765) (lf 1022413881831981068) (lf 130304007577765) (lf 130304007577765)) (node (lf 14430134419) (lf 6936723447322287325198) (lf 14430134419) (lf 14430134419)) (node (lf 140753998905528) (lf 7010609525898806263864) (lf 140753998905528) (lf 140753998905528))) (node (node (lf 113811198713999) (lf 11543511084) (lf 113811198713999) (lf 113811198713999)) (node (lf 33538661834773) (lf 124808529051674) (lf 33538661834773) (lf 33538661834773)) (node (lf 12765696388194831515674) (lf 846759197344481302) (lf 12765696388194831515674) (lf 12765696388194831515674)) (lf 3211553)) (node (node (lf 2214797333) (lf 927843783054671926) (lf 2214797333) (lf 2214797333)) (node (lf 12685058221) (lf 1022431476971077688) (lf 12685058221) (lf 12685058221)) (node (lf 811051) (lf 792723697592205338) (lf 811051) (lf 811051)) (lf 3318163)) (node (node (lf 8412490009117514285188) (lf 126457662455886) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 5973352521) (lf 855760899175301132) (lf 5973352521) (lf 5973352521)) (node (lf 958515) (lf 999890387747520548) (lf 958515) (lf 958515)) (lf 981883683873701940))) (node (node (node (lf 139271) (lf 981901276059746388) (lf 139271) (lf 139271)) (node (lf 34637904994319) (lf 1022413881966198798) (lf 34637904994319) (lf 34637904994319)) (node (lf 14295916693) (lf 999906878945787918) (lf 14295916693) (lf 14295916693)) (node (lf 14020088513050675347516) (lf 1153029269363392572) (lf 14020088513050675347516) (lf 14020088513050675347516))) (node (node (lf 5436088337) (lf 8043618181331607306286) (lf 5436088337) (lf 5436088337)) (node (lf 134702591025301) (lf 1022431475360464928) (lf 134702591025301) (lf 134702591025301)) (node (lf 139652943790294) (lf 720658410730946582) (lf 139652943790294) (lf 139652943790294)) (lf 3424565)) (node (node (lf 6107389979) (lf 117653516156982) (lf 6107389979) (lf 6107389979)) (node (lf 12819316910) (lf 1022431477373730878) (lf 12819316910) (lf 12819316910)) (node (lf 1663147) (lf 104460584468506) (lf 1663147) (lf 1663147)) (lf 3457387)) (node (node (lf 2751782949) (lf 125358956118106) (lf 2751782949) (lf 2751782949)) (node (lf 13893197963) (lf 7010609501709550452748) (lf 13893197963) (lf 13893197963)) (node (lf 2023603) (lf 1153029267752779812) (lf 2023603) (lf 2023603)) (lf 126452897726518))) (node (node (node (lf 1253509) (lf 1026940570734198874) (lf 1253509) (lf 1253509)) (node (lf 7010555477762724118670) (lf 1022424877485293588) (lf 7010555477762724118670) (lf 7010555477762724118670)) (node (lf 122610110881943) (lf 7969669061156398088212) (lf 122610110881943) (lf 122610110881943)) (node (lf 9408965512754617893054) (lf 1153030369411907652) (lf 9408965512754617893054) (lf 9408965512754617893054))) (node (node (lf 5570207763) (lf 1135006070465806388) (lf 5570207763) (lf 5570207763)) (node (lf 11511025036863824265240) (lf 138003608797220) (lf 11511025036863824265240) (lf 11511025036863824265240)) (node (lf 57731139018789) (lf 7969840199041750106134) (lf 57731139018789) (lf 57731139018789)) (lf 3342661)) (node (node (lf 2214780943) (lf 119859250413626) (lf 2214780943) (lf 2214780943)) (node (lf 97926090784102505085681668) (lf 1022431477910601798) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 8523735143) (lf 999889287967440928) (lf 8523735143) (lf 8523735143)) (lf 3441021)) (node (node (lf 1400875) (lf 1026938369496236108) (lf 1400875) (lf 1400875)) (node (lf 114912858267791) (lf 5903633721598635327502) (lf 114912858267791) (lf 114912858267791)) (node (lf 2007269) (lf 7231979452087373643814) (lf 2007269) (lf 2007269)) (lf 622599)))) (node (node (node (node (lf 1138823) (lf 15301910628) (lf 1138823) (lf 1138823)) (node (lf 33538124849165) (lf 1144052852273938528) (lf 33538124849165) (lf 33538124849165)) (node (lf 14027448465) (lf 140747018027022) (lf 14027448465) (lf 14027448465)) (node (lf 16577781975) (lf 1153024870511509552) (lf 16577781975) (lf 16577781975))) (node (node (lf 42334217707533) (lf 98967589650476) (lf 42334217707533) (lf 42334217707533)) (node (lf 3691421747) (lf 972859989528608790) (lf 3691421747) (lf 3691421747)) (node (lf 12691792317210304249880) (lf 1153024868632461332) (lf 12691792317210304249880) (lf 12691792317210304249880)) (lf 3244303)) (node (node (lf 5838921751) (lf 8486430114392524308532) (lf 5838921751) (lf 5838921751)) (node (lf 1126003273486450858) (lf 1022420481317765168) (lf 1126003273486450858) (lf 1126003273486450858)) (node (lf 57731273498665) (lf 122055857864726) (lf 57731273498665) (lf 57731273498665)) (lf 3424599)) (node (node (lf 55528894341157) (lf 13825065036) (lf 55528894341157) (lf 55528894341157)) (node (lf 8486430125394151096454) (lf 17181728872) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 17248919729) (lf 1153025968949411872) (lf 17248919729) (lf 17248919729)) (lf 11678031918))) (node (node (node (lf 1220741) (lf 119855827861580) (lf 1220741) (lf 1220741)) (node (lf 103915460010125) (lf 1022424876948422668) (lf 103915460010125) (lf 103915460010125)) (node (lf 48933972369477) (lf 6936768483318561112078) (lf 48933972369477) (lf 48933972369477)) (node (lf 1040507) (lf 999907981276004408) (lf 1040507) (lf 1040507))) (node (node (lf 7600842263877932630150) (lf 927836086473424940) (lf 7600842263877932630150) (lf 7600842263877932630150)) (node (lf 31339638464533) (lf 15234564122) (lf 31339638464533) (lf 31339638464533)) (node (lf 1126021967331868874) (lf 972859988789903382) (lf 1126021967331868874) (lf 1126021967331868874)) (lf 3260709)) (node (node (lf 5972959257) (lf 1026922976333217846) (lf 5972959257) (lf 5972959257)) (node (lf 1564735) (lf 1022421581634715708) (lf 1564735) (lf 1564735)) (node (lf 1941731) (lf 846773490995822618) (lf 1941731) (lf 1941731)) (lf 3514795)) (node (node (lf 1368103) (lf 119860995244116) (lf 1368103) (lf 1368103)) (node (lf 14027399367) (lf 7231844329804901122060) (lf 14027399367) (lf 14027399367)) (node (lf 811091) (lf 6936768495413189017636) (lf 811091) (lf 811091)) (lf 1035926877187244039))) (node (node (node (lf 204817) (lf 1035944471588290644) (lf 204817) (lf 204817)) (node (lf 91277957943849737030778894) (lf 1022431474152505358) (lf 91277957943849737030778894) (lf 91277957943849737030778894)) (node (lf 134704738771141) (lf 999913476015652878) (lf 134704738771141) (lf 134704738771141)) (node (lf 9445872513900345131196) (lf 1153040264479834172) (lf 9445872513900345131196) (lf 9445872513900345131196))) (node (node (lf 11879456911) (lf 119858445107246) (lf 11879456911) (lf 11879456911)) (node (lf 9002857885867424759956) (lf 124805308022816) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 193520556769360) (lf 7674584207470803320854) (lf 193520556769360) (lf 193520556769360)) (lf 3277113)) (node (node (lf 1319061) (lf 1144030862041055286) (lf 1319061) (lf 1319061)) (node (lf 17047216302) (lf 1130522266477199422) (lf 17047216302) (lf 17047216302)) (node (lf 7315693645) (lf 122059749982234) (lf 7315693645) (lf 7315693645)) (lf 3359091)) (node (node (lf 3288670245) (lf 15301640288) (lf 3288670245) (lf 3288670245)) (node (lf 42336231399437) (lf 7969849200743446724620) (lf 42336231399437) (lf 42336231399437)) (node (lf 1859795) (lf 6789194543922755797030) (lf 1859795) (lf 1859795)) (lf 12483338298))) (node (node (node (lf 1384593) (lf 1135026961925505114) (lf 1384593) (lf 1384593)) (node (lf 8781505959783715618958) (lf 124809469132820) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 122609976533143) (lf 738671705165348884) (lf 122609976533143) (lf 122609976533143)) (node (lf 2105597) (lf 999917877686108228) (lf 2105597) (lf 2105597))) (node (node (lf 14161191059) (lf 9297996781644673400884) (lf 14161191059) (lf 14161191059)) (node (lf 12416622745) (lf 1022413883576811558) (lf 12416622745) (lf 12416622745)) (node (lf 130307497435301) (lf 7674701301061115166742) (lf 130307497435301) (lf 130307497435301)) (lf 3342663)) (node (node (lf 4228079639) (lf 138550948364346) (lf 4228079639) (lf 4228079639)) (node (lf 954873085387358340) (lf 124807858159686) (lf 954873085387358340) (lf 954873085387358340)) (node (lf 8523735087) (lf 747685506053357600) (lf 8523735087) (lf 8523735087)) (lf 3359103)) (node (node (lf 11745468587) (lf 9371900865823608832078) (lf 11745468587) (lf 11745468587)) (node (lf 122609439694991) (lf 6936651389728249266190) (lf 122609439694991) (lf 122609439694991)) (node (lf 16980549813) (lf 999906880556400678) (lf 16980549813) (lf 16980549813)) (lf 13825531982))))) (node (node (node (node (node (lf 155655) (lf 14362001413) (lf 155655) (lf 155655)) (node (lf 12550791339) (lf 9298194954321929224270) (lf 12550791339) (lf 12550791339)) (node (lf 8191291231262545068174) (lf 999881590177972238) (lf 8191291231262545068174) (lf 8191291231262545068174)) (node (lf 8523800679) (lf 6936804530807277813808) (lf 8523800679) (lf 8523800679))) (node (node (lf 7379454317793767374980) (lf 138546787385349) (lf 7379454317793767374980) (lf 7379454317793767374980)) (node (lf 1369121227842846736) (lf 1022405086409916438) (lf 1369121227842846736) (lf 1369121227842846736)) (node (lf 9076798002144061571222) (lf 999887088138846228) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 3383707) (lf 936857581124190278) (lf 3383707) (lf 3383707))) (node (node (lf 10182836929063844724740) (lf 117659824472116) (lf 10182836929063844724740) (lf 10182836929063844724740)) (node (lf 94905178124558541550665754) (lf 1130507971215212582) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 1892455) (lf 7969876227838769135638) (lf 1892455) (lf 1892455)) (lf 3440975)) (node (node (lf 1297089471455625232) (lf 9298086856935755857978) (lf 1297089471455625232) (lf 1297089471455625232)) (node (lf 1630279) (lf 138003609157712) (lf 1630279) (lf 1630279)) (node (lf 1958063) (lf 1153018272367902752) (lf 1958063) (lf 1958063)) (lf 3506559))) (node (node (node (lf 1335435) (lf 15436144742) (lf 1335435) (lf 1335435)) (node (lf 97318390292645) (lf 1022395190134030348) (lf 97318390292645) (lf 97318390292645)) (node (lf 6107619411) (lf 7010483402019495477262) (lf 6107619411) (lf 6107619411)) (node (lf 17248985273) (lf 1153030368069730352) (lf 17248985273) (lf 17248985273))) (node (node (lf 11610988683) (lf 102266124582956) (lf 11610988683) (lf 11610988683)) (node (lf 12148170915) (lf 124805307432986) (lf 12148170915) (lf 12148170915)) (node (lf 14564368537) (lf 999917874464882708) (lf 14564368537) (lf 14564368537)) (lf 3293461)) (node (node (lf 117657945956486) (lf 8043744285419708792884) (lf 117657945956486) (lf 117657945956486)) (node (lf 68723570860077) (lf 1022435874480783408) (lf 68723570860077) (lf 68723570860077)) (node (lf 893027) (lf 855771894291628058) (lf 893027) (lf 893027)) (lf 3342681)) (node (node (lf 125905424130211) (lf 15301640268) (lf 125905424130211) (lf 125905424130211)) (node (lf 4899528773) (lf 7010429357724455305228) (lf 4899528773) (lf 4899528773)) (node (lf 130857723101360) (lf 1153035864554209312) (lf 130857723101360) (lf 130857723101360)) (lf 1144009971924451374))) (node (node (node (lf 188423) (lf 138547525812300) (lf 188423) (lf 188423)) (node (lf 8707655931444491223180) (lf 138003608600588) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 12544308436063486623812) (lf 7010609502809062080526) (lf 12544308436063486623812) (lf 12544308436063486623812)) (node (lf 2056411) (lf 7231979464182001549372) (lf 2056411) (lf 2056411))) (node (node (lf 2214731791) (lf 1144008871808598060) (lf 2214731791) (lf 2214731791)) (node (lf 101716973740197) (lf 1022418281220735008) (lf 101716973740197) (lf 101716973740197)) (node (lf 16913219796) (lf 6789122477532624715798) (lf 16913219796) (lf 16913219796)) (lf 3457327)) (node (node (lf 14563877015) (lf 14362001462) (lf 14563877015) (lf 14563877015)) (node (lf 69823216705583) (lf 1022435875286089788) (lf 69823216705583) (lf 69823216705583)) (node (lf 2056431) (lf 855787287454646298) (lf 2056431) (lf 2056431)) (lf 3408231)) (node (node (lf 127005338427555) (lf 139652204838996) (lf 127005338427555) (lf 127005338427555)) (node (lf 972891882211819716) (lf 999889286625263628) (lf 972891882211819716) (lf 972891882211819716)) (node (lf 2056437) (lf 999900283352317988) (lf 2056437) (lf 2056437)) (lf 442375))) (node (node (node (lf 79791760605869320014184452) (lf 117656804655190) (lf 79791760605869320014184452) (lf 79791760605869320014184452)) (node (lf 105015240155279) (lf 1022407285298987028) (lf 105015240155279) (lf 105015240155279)) (node (lf 48934106488855) (lf 140752387686414) (lf 48934106488855) (lf 48934106488855)) (node (lf 1720444884832075838) (lf 999907981678657598) (lf 1720444884832075838) (lf 1720444884832075838))) (node (node (lf 11879587985) (lf 139649654702126) (lf 11879587985) (lf 11879587985)) (node (lf 34638441930775) (lf 1022420480512458788) (lf 34638441930775) (lf 34638441930775)) (node (lf 843875) (lf 999890386807996438) (lf 843875) (lf 843875)) (lf 3473723)) (node (node (lf 1220749) (lf 1035947767908483126) (lf 1220749) (lf 1220749)) (node (lf 14161584323) (lf 1022425980218163268) (lf 14161584323) (lf 14161584323)) (node (lf 1941733) (lf 140751984590874) (lf 1941733) (lf 1941733)) (lf 3252619)) (node (node (lf 7046897705) (lf 139653278580836) (lf 7046897705) (lf 7046897705)) (node (lf 1695823) (lf 140752387670028) (lf 1695823) (lf 1695823)) (node (lf 8389566565) (lf 7010591501604692099110) (lf 8389566565) (lf 8389566565)) (lf 954865384644313146)))) (node (node (node (node (lf 548875) (lf 14630469639) (lf 548875) (lf 548875)) (node (lf 6862972516324592599178) (lf 9372081013107238862932) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 8781650092016033906830) (lf 828740400520052750) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 7986798647) (lf 7010609521500759752752) (lf 7986798647) (lf 7986798647))) (node (node (lf 9597722763) (lf 1135032459483644004) (lf 9597722763) (lf 9597722763)) (node (lf 11879702701) (lf 1022418280549646358) (lf 11879702701) (lf 11879702701)) (node (lf 1777753) (lf 7010510426915794632724) (lf 1777753) (lf 1777753)) (node (lf 3260681) (lf 999917878491414608) (lf 3260681) (lf 3260681))) (node (node (lf 12147925139) (lf 126455917625396) (lf 12147925139) (lf 12147925139)) (node (lf 105016045559987) (lf 1022435873809694758) (lf 105016045559987) (lf 105016045559987)) (node (lf 131407143297191) (lf 1153030366324899862) (lf 131407143297191) (lf 131407143297191)) (lf 3211601)) (node (node (lf 11476967587) (lf 9371927876426256826426) (lf 11476967587) (lf 11476967587)) (node (lf 98531217821732469624815622) (lf 138003609223256) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 17114718415) (lf 846764697855688736) (lf 17114718415) (lf 17114718415)) (lf 11543085063))) (node (node (node (lf 1597603) (lf 16912539772) (lf 1597603) (lf 1597603)) (node (lf 95119232770189) (lf 1022405085738827788) (lf 95119232770189) (lf 95119232770189)) (node (lf 14295916691) (lf 999887087736193038) (lf 14295916691) (lf 14295916691)) (node (lf 140753999134904) (lf 1153040263674527792) (lf 140753999134904) (lf 140753999134904))) (node (node (lf 3154239499) (lf 116559775957036) (lf 3154239499) (lf 3154239499)) (node (lf 837768498751226002) (lf 124807320944666) (lf 837768498751226002) (lf 837768498751226002)) (node (lf 1558312547387064346) (lf 738672804676976662) (lf 1558312547387064346) (lf 1558312547387064346)) (lf 3277079)) (node (node (lf 2214797335) (lf 9371972909123995729972) (lf 2214797335) (lf 2214797335)) (node (lf 139100906021045) (lf 1022420481854636088) (lf 139100906021045) (lf 139100906021045)) (node (lf 909387) (lf 122056528363546) (lf 909387) (lf 909387)) (lf 3473755)) (node (node (lf 99517413531813) (lf 119860592590926) (lf 99517413531813) (lf 99517413531813)) (node (lf 5436416069) (lf 7010438364923710062604) (lf 5436416069) (lf 5436416069)) (node (lf 974965) (lf 122056528953376) (lf 974965) (lf 974965)) (lf 12080701492))) (node (node (node (lf 1237127) (lf 1135020364855738446) (lf 1237127) (lf 1237127)) (node (lf 1433647) (lf 1022399588314824718) (lf 1433647) (lf 1433647)) (node (lf 14564368595) (lf 7969849201842958352398) (lf 14564368595) (lf 14564368595)) (node (lf 14020088513050675347516) (lf 999903583497863228) (lf 14020088513050675347516) (lf 14020088513050675347516))) (node (node (lf 3288473613) (lf 981880382318624814) (lf 3288473613) (lf 3288473613)) (node (lf 103916265447573) (lf 1130507970812559392) (lf 103916265447573) (lf 103916265447573)) (node (lf 140202699579599) (lf 7674566193072293806102) (lf 140202699579599) (lf 140202699579599)) (lf 3260721)) (node (node (lf 12416458905) (lf 15435874358) (lf 12416458905) (lf 12416458905)) (node (lf 8523341879) (lf 140754334220348) (lf 8523341879) (lf 8523341879)) (node (lf 1859755) (lf 936853181466918938) (lf 1859755) (lf 1859755)) (lf 3309929)) (node (node (lf 1035923583082487942) (lf 138552827412566) (lf 1035923583082487942) (lf 1035923583082487942)) (node (lf 6107553867) (lf 7674638245168773726220) (lf 6107553867) (lf 6107553867)) (node (lf 2056439) (lf 1153024869706203172) (lf 2056439) (lf 2056439)) (lf 119855693643830))) (node (node (node (lf 1384583) (lf 1135024762902249558) (lf 1384583) (lf 1384583)) (node (lf 105015105904783) (lf 1022420479438716948) (lf 105015105904783) (lf 105015105904783)) (node (lf 122610110882003) (lf 6051207677487115059220) (lf 122610110882003) (lf 122610110882003)) (node (lf 9445881521099734106334) (lf 1153040264614051902) (lf 9445881521099734106334) (lf 9445881521099734106334))) (node (node (lf 1543675923) (lf 12080037940) (lf 1543675923) (lf 1543675923)) (node (lf 93696104730988573316399126) (lf 1022431475628900388) (lf 93696104730988573316399126) (lf 93696104730988573316399126)) (node (lf 1859779) (lf 1153018271696814102) (lf 1859779) (lf 1859779)) (lf 3547567)) (node (node (lf 2214813719) (lf 113262180548666) (lf 2214813719) (lf 2214813719)) (node (lf 8338874188302428700867) (lf 124807723941956) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 15906676909) (lf 6493992592248802672672) (lf 15906676909) (lf 15906676909)) (lf 3375485)) (node (node (lf 11879653541) (lf 1026933971449659468) (lf 11879653541) (lf 11879653541)) (node (lf 122609573945547) (lf 999880490666328078) (lf 122609573945547) (lf 122609573945547)) (node (lf 7852564533) (lf 7010609516003201613862) (lf 7852564533) (lf 7852564533)) (lf 1144016568389681159)))) (node (node (node (node (lf 1204357) (lf 786439) (lf 1204357) (lf 1204357)) (node (lf 33538393350181) (lf 1144034160576036954) (lf 33538393350181) (lf 33538393350181)) (node (lf 12396644407632502259728) (lf 936826793187557390) (lf 12396644407632502259728) (lf 12396644407632502259728)) (node (lf 2023639) (lf 7969840213335401267248) (lf 2023639) (lf 2023639))) (node (node (lf 13624270987) (lf 1144040758250029158) (lf 13624270987) (lf 13624270987)) (node (lf 11879686289) (lf 1022424877619511318) (lf 11879686289) (lf 11879686289)) (node (lf 103971162662587912732344344) (lf 7010609506107596963860) (lf 103971162662587912732344344) (lf 103971162662587912732344344)) (node (lf 3244301) (lf 122060287049816) (lf 3244301) (lf 3244301))) (node (node (lf 14295441557) (lf 963869282075770932) (lf 14295441557) (lf 14295441557)) (node (lf 9224227824150620029098) (lf 124805710676006) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 1108012517094375590) (lf 999917874599100438) (lf 1108012517094375590) (lf 1108012517094375590)) (lf 3473749)) (node (node (lf 12013887651) (lf 9298185936127558189114) (lf 12013887651) (lf 12013887651)) (node (lf 118211393151171) (lf 15235530856) (lf 118211393151171) (lf 118211393151171)) (node (lf 17248936113) (lf 7969849211738563002400) (lf 17248936113) (lf 17248936113)) (lf 1026915281966759980))) (node (node (node (lf 303109) (lf 17046757502) (lf 303109) (lf 303109)) (node (lf 103915728511117) (lf 1022418279878557708) (lf 103915728511117) (lf 103915728511117)) (node (lf 14698569923) (lf 7010510423617259749390) (lf 14698569923) (lf 14698569923)) (node (lf 140753864687800) (lf 999902483717783608) (lf 140753864687800) (lf 140753864687800))) (node (node (lf 113811198697611) (lf 125355869110316) (lf 113811198697611) (lf 113811198697611)) (node (lf 29140480991253) (lf 124809065988122) (lf 29140480991253) (lf 29140480991253)) (node (lf 14967070931) (lf 855766396733440022) (lf 14967070931) (lf 14967070931)) (lf 3244321)) (node (node (lf 3825410069) (lf 954865381221548086) (lf 3825410069) (lf 3825410069)) (node (lf 16980091061) (lf 124809469427768) (lf 16980091061) (lf 16980091061)) (node (lf 614443) (lf 972867685371379738) (lf 614443) (lf 614443)) (lf 3375457)) (node (node (lf 8412526037914533249156) (lf 138552290541646) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 7047094345) (lf 122055186137100) (lf 7047094345) (lf 7047094345)) (node (lf 974947) (lf 747687705076613156) (lf 974947) (lf 974947)) (lf 1026919680013271092))) (node (node (node (lf 204807) (lf 116557293027412) (lf 204807) (lf 204807)) (node (lf 34637770711055) (lf 1022420479036063758) (lf 34637770711055) (lf 34637770711055)) (node (lf 14564368581) (lf 1153029266276384782) (lf 14564368581) (lf 14564368581)) (node (lf 1711436585663037500) (lf 1153030368875036732) (lf 1711436585663037500) (lf 1711436585663037500))) (node (node (lf 5436219409) (lf 11677564974) (lf 5436219409) (lf 5436219409)) (node (lf 103915996881045) (lf 1022435873407041568) (lf 103915996881045) (lf 103915996881045)) (node (lf 139652943790286) (lf 1153009475603660822) (lf 139652943790286) (lf 139652943790286)) (lf 3408183)) (node (node (lf 10404369013426299748362) (lf 963883575726948406) (lf 10404369013426299748362) (lf 10404369013426299748362)) (node (lf 139650796044462) (lf 1130517868430622782) (lf 139650796044462) (lf 139650796044462)) (node (lf 9224444023323630321834) (lf 140750239547418) (lf 9224444023323630321834) (lf 9224444023323630321834)) (lf 3506539)) (node (node (lf 3288670247) (lf 126458467762266) (lf 3288670247) (lf 3288670247)) (node (lf 14698504387) (lf 999902480764993548) (lf 14698504387) (lf 14698504387)) (node (lf 2056419) (lf 999907979933827108) (lf 2056419) (lf 2056419)) (lf 138547391594550))) (node (node (node (lf 1384581) (lf 1026940570868416602) (lf 1384581) (lf 1384581)) (node (lf 8781505959783715651750) (lf 1022425976996937748) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 119311441649815) (lf 999881590580625428) (lf 119311441649815) (lf 119311441649815)) (node (lf 17249067261) (lf 7969930296323065118788) (lf 17249067261) (lf 17249067261))) (node (node (lf 1812127763) (lf 102266661453876) (lf 1812127763) (lf 1812127763)) (node (lf 1405154423445192728) (lf 124805576458276) (lf 1405154423445192728) (lf 1405154423445192728)) (node (lf 107598678076773038304280644) (lf 999902481436082198) (lf 107598678076773038304280644) (lf 107598678076773038304280644)) (lf 3162439)) (node (node (lf 4228128791) (lf 12483035194) (lf 4228128791) (lf 4228128791)) (node (lf 97926681115941660810297348) (lf 1022435875957178438) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 7449927759) (lf 738678306798600224) (lf 7449927759) (lf 7449927759)) (lf 3473789)) (node (node (lf 3154485291) (lf 1026940568519524428) (lf 3154485291) (lf 3154485291)) (node (lf 122609573945487) (lf 6124994650483552600078) (lf 122609573945487) (lf 122609573945487)) (node (lf 2007253) (lf 999903582021468198) (lf 2007253) (lf 2007253)) (lf 1105996)))) (node (node (node (node (lf 1204359) (lf 15301640199) (lf 1204359) (lf 1204359)) (node (lf 90671650296583557193433100) (lf 9371981942711529554020) (lf 90671650296583557193433100) (lf 90671650296583557193433100)) (node (lf 114912791167120) (lf 6051252710184853962766) (lf 114912791167120) (lf 114912791167120)) (node (lf 17249001689) (lf 999903582692556848) (lf 17249001689) (lf 17249001689))) (node (node (lf 9887652990688889487364) (lf 810742496027377708) (lf 9887652990688889487364) (lf 9887652990688889487364)) (node (lf 3959857203) (lf 1022435872735952918) (lf 3959857203) (lf 3959857203)) (node (lf 14564384981) (lf 999903580813508628) (lf 14564384981) (lf 14564384981)) (lf 3178773)) (node (node (lf 84023517546404981246148614) (lf 9298086853637220974644) (lf 84023517546404981246148614) (lf 84023517546404981246148614)) (node (lf 1126004372998078634) (lf 1130506872374657072) (lf 1126004372998078634) (lf 1126004372998078634)) (node (lf 13282128667113555558440) (lf 140752387751958) (lf 13282128667113555558440) (lf 13282128667113555558440)) (lf 3490135)) (node (node (lf 88253503491431971867082756) (lf 14227767372) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 8486466154191170060422) (lf 17181925480) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 15906513073) (lf 999907979665391648) (lf 15906513073) (lf 15906513073)) (lf 11677319175))) (node (node (node (lf 1351813) (lf 9060483148) (lf 1351813) (lf 1351813)) (node (lf 130304812884133) (lf 1022425976460066828) (lf 130304812884133) (lf 130304812884133)) (node (lf 46734814781461) (lf 7010555459613533536270) (lf 46734814781461) (lf 46734814781461)) (node (lf 1007707) (lf 999913478834225208) (lf 1007707) (lf 1007707))) (node (node (lf 927837190414786694) (lf 8412643133699505373228) (lf 927837190414786694) (lf 927837190414786694)) (node (lf 33538661720085) (lf 17181728794) (lf 33538661720085) (lf 33538661720085)) (node (lf 16980336853) (lf 122055857225750) (lf 16980336853) (lf 16980336853)) (lf 3309861)) (node (node (lf 5973155865) (lf 1135009369000722486) (lf 5973155865) (lf 5973155865)) (node (lf 34638576148527) (lf 1022424880169648188) (lf 34638576148527) (lf 34638576148527)) (node (lf 2056429) (lf 855780690384781338) (lf 2056429) (lf 2056429)) (lf 3375461)) (node (node (lf 56628540153895) (lf 14227865684) (lf 56628540153895) (lf 56628540153895)) (node (lf 14564270279) (lf 7674566187574735667212) (lf 14564270279) (lf 14564270279)) (node (lf 811059) (lf 7010555471708161441828) (lf 811059) (lf 811059)) (lf 1144013269854748677))) (node (node (node (lf 335889) (lf 1135023663390621780) (lf 335889) (lf 335889)) (node (lf 105015240155307) (lf 140752723230734) (lf 105015240155307) (lf 105015240155307)) (node (lf 119311307415701) (lf 1153035863346249742) (lf 119311307415701) (lf 119311307415701)) (node (lf 2089087) (lf 140752388063292) (lf 2089087) (lf 2089087))) (node (node (lf 14026940559) (lf 11677728814) (lf 14026940559) (lf 14026940559)) (node (lf 9002839869819446395028) (lf 140752723378208) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 193520556769312) (lf 7969732112650693017622) (lf 193520556769312) (lf 193520556769312)) (lf 3309881)) (node (node (lf 12684894349) (lf 981902372551442486) (lf 12684894349) (lf 12684894349)) (node (lf 1597507) (lf 124809469476926) (lf 1597507) (lf 1597507)) (node (lf 7315693613) (lf 114356189265946) (lf 7315693613) (lf 7315693613)) (lf 3391859)) (node (node (lf 3825541157) (lf 15435874400) (lf 3825541157) (lf 3825541157)) (node (lf 44535388872717) (lf 999903580276637708) (lf 44535388872717) (lf 44535388872717)) (node (lf 1859763) (lf 6936768496512700645414) (lf 1859763) (lf 1859763)) (lf 12482723847))) (node (node (node (lf 1646737) (lf 1144034161180262490) (lf 1646737) (lf 1646737)) (node (lf 8781505959233624260750) (lf 138003608666132) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 135804653068439) (lf 122055723008020) (lf 135804653068439) (lf 135804653068439)) (node (lf 3227907) (lf 972885278631592004) (lf 3227907) (lf 3227907))) (node (node (lf 12013723795) (lf 9371783757939645825076) (lf 12013723795) (lf 12013723795)) (node (lf 101716906541208) (lf 1022418281623388198) (lf 101716906541208) (lf 101716906541208)) (node (lf 1099008066820260036) (lf 7969849206241004863510) (lf 1099008066820260036) (lf 1099008066820260036)) (lf 3375437)) (node (node (lf 4228079631) (lf 139650460008506) (lf 4228079631) (lf 4228079631)) (node (lf 1026930679425286276) (lf 140752723689542) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 7449731119) (lf 6936768493214165762080) (lf 7449731119) (lf 7449731119)) (lf 3383707)) (node (node (lf 11611234467) (lf 8412679181188222074958) (lf 11611234467) (lf 11611234467)) (node (lf 122609439662223) (lf 7010438366023221690382) (lf 122609439662223) (lf 122609439662223)) (node (lf 16443547861) (lf 1153029267886997542) (lf 16443547861) (lf 16443547861)) (lf 14227767301))))) (node (node (node (node (node (lf 286727) (lf 14362386518) (lf 286727) (lf 286727)) (node (lf 11745452171) (lf 9298140914424935563348) (lf 11745452171) (lf 11745452171)) (node (lf 8781587041621250719886) (lf 1153003977508569102) (lf 8781587041621250719886) (lf 8781587041621250719886)) (node (lf 8523800663) (lf 999900284157624368) (lf 8523800663) (lf 8523800663))) (node (node (lf 1138699) (lf 138547525812320) (lf 1138699) (lf 1138699)) (node (lf 1369121227708629008) (lf 1022407285433204758) (lf 1369121227708629008) (lf 1369121227708629008)) (node (lf 9076770979996205891734) (lf 720657311219318804) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 3178761) (lf 1153035867104346182) (lf 3178761) (lf 3178761))) (node (node (lf 10182981044251920580612) (lf 119858847760436) (lf 10182981044251920580612) (lf 10182981044251920580612)) (node (lf 94905178124558541550600218) (lf 1022424878693253158) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 57731273252903) (lf 999906879482658838) (lf 57731273252903) (lf 57731273252903)) (lf 3457359)) (node (node (lf 10805772432) (lf 7896161328929044070458) (lf 10805772432) (lf 10805772432)) (node (lf 56630687948871) (lf 124808529248336) (lf 56630687948871) (lf 56630687948871)) (node (lf 17114718439) (lf 999900283083882528) (lf 17114718439) (lf 17114718439)) (lf 3539327))) (node (node (node (lf 1597579) (lf 16912449541) (lf 1597579) (lf 1597579)) (node (lf 103915728511147) (lf 1022398488668962828) (lf 103915728511147) (lf 103915728511147)) (node (lf 14430150867) (lf 7231844330904412749838) (lf 14430150867) (lf 14430150867)) (node (lf 16443449529) (lf 999913478297354288) (lf 16443449529) (lf 16443449529))) (node (node (lf 11611021453) (lf 7600896322462261133356) (lf 11611021453) (lf 11611021453)) (node (lf 12148170899) (lf 124805575901210) (lf 12148170899) (lf 12148170899)) (node (lf 977398781112287384) (lf 1153040261795479572) (lf 977398781112287384) (lf 977398781112287384)) (lf 3326229)) (node (node (lf 117657878806662) (lf 8412679166894570913844) (lf 117657878806662) (lf 117657878806662)) (node (lf 68723570810925) (lf 124809469362224) (lf 68723570810925) (lf 68723570810925)) (node (lf 893003) (lf 882793492458504218) (lf 893003) (lf 893003)) (lf 3359067)) (node (node (lf 99517413499043) (lf 16912449612) (lf 99517413499043) (lf 99517413499043)) (node (lf 5436416071) (lf 1153002877862707212) (lf 5436416071) (lf 5436416071)) (node (lf 1153052362329948336) (lf 999917875270189088) (lf 1153052362329948336) (lf 1153052362329948336)) (lf 98959670804487))) (node (node (node (lf 319495) (lf 139647037456460) (lf 319495) (lf 319495)) (node (lf 8707709976289488486540) (lf 124803965845516) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 12544182333624451366932) (lf 999902480899211278) (lf 12544182333624451366932) (lf 12544182333624451366932)) (node (lf 2056379) (lf 7305766440476973973564) (lf 2056379) (lf 2056379))) (node (node (lf 3288473615) (lf 98967723868206) (lf 3288473615) (lf 3288473615)) (node (lf 101716973740181) (lf 1022420480244023328) (lf 101716973740181) (lf 101716973740181)) (node (lf 122610245099727) (lf 6936696430122569564182) (lf 122610245099727) (lf 122610245099727)) (lf 3522863)) (node (node (lf 10805780629) (lf 14630469686) (lf 10805780629) (lf 10805780629)) (node (lf 8523341883) (lf 124807187071036) (lf 8523341883) (lf 8523341883)) (node (lf 1958091) (lf 122058407641114) (lf 1958091) (lf 1958091)) (lf 3424615)) (node (node (lf 783718705347707014) (lf 119861129461846) (lf 783718705347707014) (lf 783718705347707014)) (node (lf 1663051) (lf 999890386136907788) (lf 1663051) (lf 1663051)) (node (lf 2007267) (lf 828752498369429540) (lf 2007267) (lf 2007267)) (lf 1105974))) (node (node (node (lf 1106053) (lf 1026938371845161046) (lf 1106053) (lf 1106053)) (node (lf 131404458762415) (lf 1022408384810631188) (lf 131404458762415) (lf 131404458762415)) (node (lf 12618104419557713788998) (lf 140747018665998) (lf 12618104419557713788998) (lf 12618104419557713788998)) (node (lf 14093884496544902529086) (lf 999913479236878398) (lf 14093884496544902529086) (lf 14093884496544902529086))) (node (node (lf 14027071633) (lf 8486430111093989425198) (lf 14027071633) (lf 14027071633)) (node (lf 31339772698647) (lf 1022421580024102948) (lf 31339772698647) (lf 31339772698647)) (node (lf 811043) (lf 6936768487716607623190) (lf 811043) (lf 811043)) (lf 3506491)) (node (node (lf 1548437) (lf 1144039658134208566) (lf 1548437) (lf 1548437)) (node (lf 13624729795) (lf 1022431477776384068) (lf 13624729795) (lf 13624729795)) (node (lf 2072813) (lf 14899019802) (lf 2072813) (lf 2072813)) (lf 3449251)) (node (node (lf 11342766245) (lf 138553901154406) (lf 11342766245) (lf 11342766245)) (node (lf 44535523106831) (lf 5534689832924518449166) (lf 44535523106831) (lf 44535523106831)) (node (lf 8389566549) (lf 999900283486535718) (lf 8389566549) (lf 8389566549)) (lf 981886982274367546)))) (node (node (node (node (lf 548883) (lf 14630838362) (lf 548883) (lf 548883)) (node (lf 1417261) (lf 8412697199984778100822) (lf 1417261) (lf 1417261)) (node (lf 1712209) (lf 846754799297970190) (lf 1712209) (lf 1712209)) (node (lf 7986667575) (lf 7231970450385677025328) (lf 7986667575) (lf 7986667575))) (node (node (lf 11476770955) (lf 1144039658604183652) (lf 11476770955) (lf 11476770955)) (node (lf 11879702697) (lf 1022420479572934678) (lf 11879702697) (lf 11879702697)) (node (lf 53332287348821) (lf 999890386673778708) (lf 53332287348821) (lf 53332287348821)) (node (lf 3293449) (lf 972891875701358672) (lf 3293449) (lf 3293449))) (node (node (lf 14295408787) (lf 138550545711156) (lf 14295408787) (lf 14295408787)) (node (lf 105016045559979) (lf 122056931565606) (lf 105016045559979) (lf 105016045559979)) (node (lf 135805189808295) (lf 999913476552523798) (lf 135805189808295) (lf 135805189808295)) (lf 3244369)) (node (node (lf 12013838499) (lf 1026922976333529146) (lf 12013838499) (lf 12013838499)) (node (lf 98531217821735768226848774) (lf 124809066119256) (lf 98531217821735768226848774) (lf 98531217821735768226848774)) (node (lf 17114718383) (lf 1153024869437767712) (lf 17114718383) (lf 17114718383)) (lf 11543830572))) (node (node (node (lf 7158066364012550996100) (lf 17046683653) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 103915728511141) (lf 1022407284762116108) (lf 103915728511141) (lf 103915728511141)) (node (lf 14698602707) (lf 1153009475066789902) (lf 14698602707) (lf 14698602707)) (node (lf 1153056760913395896) (lf 140752387964976) (lf 1153056760913395896) (lf 1153056760913395896))) (node (node (lf 5301985295) (lf 117659287601196) (lf 5301985295) (lf 5301985295)) (node (lf 1482805) (lf 124807723647002) (lf 1482805) (lf 1482805)) (node (lf 1558312547386998810) (lf 792716001010728982) (lf 1558312547386998810) (lf 1558312547386998810)) (lf 3162395)) (node (node (lf 3825410071) (lf 9372080995515052818484) (lf 3825410071) (lf 3825410071)) (node (lf 12685107373) (lf 1022421581366280248) (lf 12685107373) (lf 12685107373)) (node (lf 909355) (lf 87967909806106) (lf 909355) (lf 909355)) (lf 3490139)) (node (node (lf 125906229502117) (lf 13825212494) (lf 125906229502117) (lf 125906229502117)) (node (lf 5973286981) (lf 999881590043754508) (lf 5973286981) (lf 5973286981)) (node (lf 958563) (lf 140752387833888) (lf 958563) (lf 958563)) (lf 954862085975212084))) (node (node (node (lf 1368199) (lf 1144027564110495822) (lf 1368199) (lf 1368199)) (node (lf 34637904994343) (lf 124804099424270) (lf 34637904994343) (lf 34637904994343)) (node (lf 119311307530437) (lf 999903580410855438) (lf 119311307530437) (lf 119311307530437)) (node (lf 1711436586065756220) (lf 855787290273235004) (lf 1711436586065756220) (lf 1711436586065756220))) (node (node (lf 5435957261) (lf 1135002771930923054) (lf 5435957261) (lf 5435957261)) (node (lf 101716973625493) (lf 1022424878290599968) (lf 101716973625493) (lf 101716973625493)) (node (lf 1144036915530088654) (lf 7969714098252183502870) (lf 1144036915530088654) (lf 1144036915530088654)) (lf 3309873)) (node (node (lf 14563942553) (lf 16912449590) (lf 14563942553) (lf 14563942553)) (node (lf 8523341871) (lf 1022424880303865918) (lf 8523341871) (lf 8523341871)) (node (lf 2056395) (lf 972881979022753818) (lf 2056395) (lf 2056395)) (lf 3359083)) (node (node (lf 1035923583015338118) (lf 139652339056726) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 13893198019) (lf 999895883695128588) (lf 13893198019) (lf 13893198019)) (node (lf 2023651) (lf 999903581887250468) (lf 2023651) (lf 2023651)) (lf 119855827861558))) (node (node (node (lf 1646727) (lf 1144031962157006934) (lf 1646727) (lf 1646727)) (node (lf 105015105872015) (lf 1022421578950361108) (lf 105015105872015) (lf 105015105872015)) (node (lf 122610110881991) (lf 6936651393026784149524) (lf 122610110881991) (lf 122610110881991)) (node (lf 9445881521099734106302) (lf 140752388079678) (lf 9445881521099734106302) (lf 9445881521099734106302))) (node (node (lf 1812111379) (lf 954862082686631988) (lf 1812111379) (lf 1812111379)) (node (lf 1515577) (lf 1022435873675477028) (lf 1515577) (lf 1515577)) (node (lf 1859747) (lf 999900282412793878) (lf 1859747) (lf 1859747)) (lf 3227973)) (node (node (lf 2214813711) (lf 116560715481146) (lf 2214813711) (lf 2214813711)) (node (lf 1613893) (lf 140752723673156) (lf 1613893) (lf 1613893)) (node (lf 16980484269) (lf 7010501426313609642016) (lf 16980484269) (lf 16980484269)) (lf 3391869)) (node (node (lf 12416524453) (lf 1135020364117164108) (lf 12416524453) (lf 12416524453)) (node (lf 114912858300559) (lf 1153002877996924942) (lf 114912858300559) (lf 114912858300559)) (node (lf 7852433461) (lf 999902482509824038) (lf 7852433461) (lf 7852433461)) (lf 622597)))) (node (node (node (node (lf 1335429) (lf 1106016) (lf 1335429) (lf 1335429)) (node (lf 26941055082509) (lf 9372081016405773746266) (lf 26941055082509) (lf 26941055082509)) (node (lf 12396644407632368042000) (lf 972855590743392270) (lf 12396644407632368042000) (lf 12396644407632368042000)) (node (lf 17114783975) (lf 999902483180912688) (lf 17114783975) (lf 17114783975))) (node (node (lf 909820592747806859) (lf 1144052852877934716) (lf 909820592747806859) (lf 909820592747806859)) (node (lf 797232803100295312) (lf 1022425977131155478) (lf 797232803100295312) (lf 797232803100295312)) (node (lf 12691760790363645214744) (lf 7969840197942238478356) (lf 12691760790363645214744) (lf 12691760790363645214744)) (node (lf 3260685) (lf 140752388292696) (lf 3260685) (lf 3260685))) (node (node (lf 14295670933) (lf 1026919677798481972) (lf 14295670933) (lf 14295670933)) (node (lf 1126004373065261234) (lf 140752723427366) (lf 1126004373065261234) (lf 1126004373065261234)) (node (lf 9076870067985174806694) (lf 972859989864153110) (lf 9076870067985174806694) (lf 9076870067985174806694)) (lf 3490133)) (node (node (lf 8338730055520019054755) (lf 9371972912422530613306) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 127008023109831) (lf 16846143592) (lf 127008023109831) (lf 127008023109831)) (node (lf 16040730801) (lf 999903581618815008) (lf 16040730801) (lf 16040730801)) (lf 1026915279751708679))) (node (node (node (lf 565253) (lf 116557292929100) (lf 565253) (lf 565253)) (node (lf 130304812916909) (lf 1022420478901846028) (lf 130304812916909) (lf 130304812916909)) (node (lf 14698569875) (lf 999890386271125518) (lf 14698569875) (lf 14698569875)) (node (lf 2056315) (lf 1153024871048380472) (lf 2056315) (lf 2056315))) (node (node (lf 783705509597364358) (lf 138550008840236) (lf 783705509597364358) (lf 783705509597364358)) (node (lf 33538930286629) (lf 15235530778) (lf 33538930286629) (lf 33538930286629)) (node (lf 14967070923) (lf 882787994900316182) (lf 14967070923) (lf 14967070923)) (lf 3195173)) (node (node (lf 5972893717) (lf 981886979388424246) (lf 5972893717) (lf 5972893717)) (node (lf 16980091053) (lf 138003608961080) (lf 16980091053) (lf 16980091053)) (node (lf 109412288176133264657432618) (lf 122056796831770) (lf 109412288176133264657432618) (lf 109412288176133264657432618)) (lf 3408225)) (node (node (lf 8412526040113556504708) (lf 139651802185806) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 7047159881) (lf 6493974566855176880140) (lf 7047159881) (lf 7047159881)) (node (lf 974931) (lf 1153012775078117412) (lf 974931) (lf 974931)) (lf 1026919677798285319))) (node (node (node (lf 335879) (lf 1026937272199315540) (lf 335879) (lf 335879)) (node (lf 91277957943850287122169894) (lf 1022424877082640398) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (node (lf 16443449557) (lf 999907978457432078) (lf 16443449557) (lf 16443449557)) (node (lf 17249050813) (lf 1153035866433257532) (lf 17249050813) (lf 17249050813))) (node (node (lf 9731956877) (lf 113261375242286) (lf 9731956877) (lf 9731956877)) (node (lf 6936804533563976614036) (lf 124809469231136) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 139652943757518) (lf 6125057705276382412822) (lf 139652943757518) (lf 139652943757518)) (lf 3424567)) (node (node (lf 10805747853) (lf 1135020364117164086) (lf 10805747853) (lf 10805747853)) (node (lf 17047216314) (lf 972881979761164350) (lf 17047216314) (lf 17047216314)) (node (lf 1941613) (lf 107759119400986) (lf 1941613) (lf 1941613)) (lf 3285391)) (node (node (lf 3825541159) (lf 138553095848026) (lf 3825541159) (lf 3825541159)) (node (lf 14698504331) (lf 1153024868095590412) (lf 14698504331) (lf 14698504331)) (node (lf 2056403) (lf 999917875538624548) (lf 2056403) (lf 2056403)) (lf 138547525812278))) (node (node (node (lf 1646725) (lf 1035947770123173978) (lf 1646725) (lf 1646725)) (node (lf 8781442908838841073806) (lf 1022431474555158548) (lf 8781442908838841073806) (lf 8781442908838841073806)) (node (lf 135804250415255) (lf 675621314945531924) (lf 135804250415255) (lf 135804250415255)) (node (lf 17249067261) (lf 999913479639531588) (lf 17249067261) (lf 17249067261))) (node (node (lf 10134659219) (lf 7600896326860307644468) (lf 10134659219) (lf 10134659219)) (node (lf 1405154423310975000) (lf 140752723410980) (lf 1405154423310975000) (lf 1405154423310975000)) (node (lf 107598678076773038304280612) (lf 1153024868766679062) (lf 107598678076773038304280612) (lf 107598678076773038304280612)) (lf 3260743)) (node (node (lf 4228128783) (lf 125356808634426) (lf 4228128783) (lf 4228128783)) (node (lf 125908377182403) (lf 124809469542470) (lf 125908377182403) (lf 125908377182403)) (node (lf 7449927727) (lf 7010510433512864399392) (lf 7449927727) (lf 7449927727)) (lf 3506557)) (node (node (lf 3959791659) (lf 125351037239372) (lf 3959791659) (lf 3959791659)) (node (lf 131405666967695) (lf 6493929531958414721038) (lf 131405666967695) (lf 131405666967695)) (node (lf 2007221) (lf 855775195645329446) (lf 2007221) (lf 2007221)) (lf 13825064965)))) (node (node (node (node (lf 1335431) (lf 15301927012) (lf 1335431) (lf 1335431)) (node (lf 90673421238059478307651620) (lf 9372081021903331885156) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (node (lf 1728595) (lf 6493974567954688507918) (lf 1728595) (lf 1728595)) (node (lf 17249001657) (lf 1153025970023153712) (lf 17249001657) (lf 17249001657))) (node (node (lf 9887797105876965343236) (lf 7600869300864496861228) (lf 9887797105876965343236) (lf 9887797105876965343236)) (node (lf 3959873587) (lf 124809469149206) (lf 3959873587) (lf 3959873587)) (node (lf 14564384969) (lf 999906879348441108) (lf 14564384969) (lf 14564384969)) (lf 3195157)) (node (node (lf 83573018345606) (lf 9371873829932193398836) (lf 83573018345606) (lf 83573018345606)) (node (lf 1548349) (lf 1022424879364341808) (lf 1548349) (lf 1548349)) (node (lf 1621353597059530792) (lf 738678302235164698) (lf 1621353597059530792) (lf 1621353597059530792)) (lf 3211609)) (node (node (lf 88255274378863047984037892) (lf 14362001484) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 8486466157489772093574) (lf 5460875833932270125068) (lf 8486466157489772093574) (lf 8486466157489772093574)) (node (lf 17248690353) (lf 7969930276531855818784) (lf 17248690353) (lf 17248690353)) (lf 11678048302))) (node (node (node (lf 1613957) (lf 125351037075463) (lf 1613957) (lf 1613957)) (node (lf 130303739076749) (lf 1022431474018287628) (lf 130303739076749) (lf 130303739076749)) (node (lf 64327403610181) (lf 7674638246268285353998) (lf 64327403610181) (lf 64327403610181)) (node (lf 1007675) (lf 999917876880801848) (lf 1007675) (lf 1007675))) (node (node (lf 927837190347636870) (lf 9298086849239174463532) (lf 927837190347636870) (lf 927837190347636870)) (node (lf 93091568025198314593337380) (lf 1022407286104293408) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 1794261) (lf 82470351618070) (lf 1794261) (lf 1794261)) (lf 3309863)) (node (node (lf 10268893333) (lf 622646) (lf 10268893333) (lf 10268893333)) (node (lf 4228341815) (lf 1022425979681292348) (lf 4228341815) (lf 4228341815)) (node (lf 1941707) (lf 122057602236442) (lf 1941707) (lf 1941707)) (lf 3424613)) (node (node (lf 56628540203047) (lf 125358553464916) (lf 56628540203047) (lf 56628540203047)) (node (lf 14027399365) (lf 999887087601975308) (lf 14027399365) (lf 14027399365)) (node (lf 679987) (lf 999895885305741348) (lf 679987) (lf 679987)) (lf 1144013269854748679))) (node (node (node (lf 598033) (lf 1144030862511161428) (lf 598033) (lf 598033)) (node (lf 97318524510351) (lf 140754333843470) (lf 97318524510351) (lf 97318524510351)) (node (lf 14295802005) (lf 999917874062229518) (lf 14295802005) (lf 14295802005)) (node (lf 1720444884832141422) (lf 140750105673788) (lf 1720444884832141422) (lf 1720444884832141422))) (node (node (lf 10805715085) (lf 125356003328046) (lf 10805715085) (lf 10805715085)) (node (lf 9002857884217955877012) (lf 1022408385884373028) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 193520556703776) (lf 999889287296352278) (lf 193520556703776) (lf 193520556703776)) (lf 3359035)) (node (node (lf 1319053) (lf 1035945568885194806) (lf 1319053) (lf 1319053)) (node (lf 4765294659) (lf 138003609010238) (lf 4765294659) (lf 4765294659)) (node (lf 8389501005) (lf 140751447654426) (lf 8389501005) (lf 8389501005)) (lf 3424627)) (node (node (lf 7046766629) (lf 16912449632) (lf 7046766629) (lf 7046766629)) (node (lf 12249124497688531386436) (lf 1153025967607234572) (lf 12249124497688531386436) (lf 12249124497688531386436)) (node (lf 1728691) (lf 999895885439959078) (lf 1728691) (lf 1728691)) (lf 12483354682))) (node (node (node (lf 1384601) (lf 125353386082400) (lf 1384601) (lf 1384601)) (node (lf 1450033) (lf 124804502716436) (lf 1450033) (lf 1450033)) (node (lf 135804116066455) (lf 81370839990292) (lf 135804116066455) (lf 135804116066455)) (node (lf 3416479) (lf 140750642544708) (lf 3416479) (lf 3416479))) (node (node (lf 14161207443) (lf 12080218164) (lf 14161207443) (lf 14161207443)) (node (lf 1531963) (lf 1022420480646676518) (lf 1531963) (lf 1531963)) (node (lf 1099008066820260004) (lf 999903580947726358) (lf 1099008066820260004) (lf 1099008066820260004)) (lf 3457357)) (node (node (lf 4228046863) (lf 1144016568389828666) (lf 4228046863) (lf 4228046863)) (node (lf 8412670170696942895236) (lf 140754334302278) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 1958119) (lf 7010555469509138186272) (lf 1958119) (lf 1958119)) (lf 3408255)) (node (node (lf 12550774955) (lf 1144027563506270286) (lf 12550774955) (lf 12550774955)) (node (lf 131405532684431) (lf 7231799294908138962958) (lf 131405532684431) (lf 131405532684431)) (node (lf 16443547829) (lf 999907980068044838) (lf 16443547829) (lf 16443547829)) (lf 14228168788))))))
set_option maxRecDepth 524288 in
private def p26114 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x233e072808490eb0d044a7463786820d14467419f833e3e6c2ea85cd0a8a17142d185a10c5a21d40f880e90c6e2be40428ef900a2144c58088928c6f18dc57cc03d007e2e7457c84f316e118de07485c50b9a18b443a863696032e7458c850716fd18de2a285d50b9a3be428981f1010a190c31b8647106a1f7c41285730c0a2c041468f910f1e0cec0fb83250f8e3b4c78c4b018c8620d432387df0f3e0d141aa87c7037e2c120cfcf9b0baa17342a286470b8a067c43a8f950b46168427e862d09fe07c4074803f010a3be40288513105a1f7c4128b01064a0c8c3c781af0f592c065a48b010a0e2d027cacf9b0a8a3e547cc81f10b453e6e2e685450b8a16841e1862a9f3321d40cf8f9d13c6191c5a68f99052a3e6a7cec875033e15442a286470b4e278c5a68f9901c6091c7cdc977064a22d27ccc81b103e02127cbc0e701093e562e685c50c593e4e053824690eb17342e2862b02a218b20cfc5c50b9a067c316487390ea21cc0424f8b9dda1a221c1c03f07051a3634681070eae1a8a785c49b1497019478587228d6f1adc3454721876604ec26c849b0e1f105c39086b78eca1c3a0cfcf8b0b9a15142e285a30b4218ac0f880e9078605445ce8f93041e08d41178a4b15f200c40ef8f950a421d2c3b586b7033e062458c881b1df13e561d583b116fe2dc4028803f01093e4e0f882971122206c7c8c5510a8a3be4042804b04f92246321864706ad1ae63b286b8911f223c44880849f1717542a286470b8a3e2c2d184ff045e0ce27c7c16904893e360a880849f1717542e685f70c5a0b2c27f4f89851a3e1e2c282789f0b3a942f385270c9512ce1838f8109653e0e217836907313ab61978eac9e7b190c2c78f3c9f031ba437687309eff18fc1a087389ec3183c7b04f7d81ca061a38dc7670e353dee0a881f11ef303a40424f778dda1ba27bac7590e913c6631f83411e313dce31f829f067e0c0a7b8c3970a213dbe3bd86df0cc318ec33085b906053db676b876c9ed710942554f698c7e054c2574f678ee21cda7b2c6050ae6197a7b1c0db01713d8608d82ec9e531a1479446af8ed21aba7afcf0b00c91d463a887710e051b7639986dc9ebb109423447538ea614da7adc5810cd93d662b48f5787a23d1a7aac6190cd93cb632385df05520aac79684ba8cff19fc3b74f238c7a0f2c2af8f229ea708142aa4f518c8e08141a8858f0ce6174c18e4f459e8a1c6a393c77d0e4d3ca631e84af095a14b479446658c7619927a7c64704160c6a7a6c5790cc93d2e2c18d7a8e73182433146858c721dec3bf86850cfe1db43948f4a8d031a0439c4f4b895e12b429385b10c9512262478468885710ac216802e890712242e884829e9315ec31d8609069619827a3c5830aa93d163b387809e870f4c1e7802e9e8318ec32586c71e7f18ec30285730cc1142e272850a8cab157c2f386549e7b0d443374f3b83ce13fa79cc4eb09de07223a7c6850e9e14da79bc5370eda1df43a7472f8d021cba79ac55f0c763ccc3258ec78eda1a14393877b1d8d3cce1e685790c7616b42d8865f1d9e12aa798c7710e513cbe1eb8f2d87aa00ba795c65f1d9f3b3c39447478e8e1e02794c5b70cbd3c9e27684ef005d3c96303865e8dff1d6437f4f238efe19fc394877b0d0a1db432585b109553c8631d86609e3f13a42fc856b09fd1b1e788877a8d071a0c36347478ece1d1a78ec1f904ad3a9e75385369e3714dc39687590ea53c6614f83029e2f1084233465f8c76197a78ac7270efa1bf2789c7271e231df43b646c58eb21b12787c6c50eb21e0a090c0bf017a008c03c81209e1b071c2c581ca8db703dc08c42f585ea019436d8f0b8eae1a32784c36107350b8601e81e7031606d216bc2d70b960b82783c76b0d6503ee07d80f90bc13c1615183149b53174c2ef84809b4711b423885e09b3f368c6d483b51b3d368e1db83b31b453c0e01d814901093c06275850d0aa93bfe0c581b29dfb17dc16d4efb89d213b41be4d7b8c8e07fc2aa4d6b9ad635ec0e98d749ad707640ef8d6a9def013c77b4d6d83c6077c6b64ef9809e07ac0424ef7839600b41ce4ef589d6190c30b85e09de70b442f981b49de30bf4777c5f705bd055e0ab815d05bd3bb63b586b69dcf013c7734ee983ce3ba2775c14d030d3ba6027818b03953b961308ee49dcf072c00b80849dcb013c0f481cc8deb1da437a4ee38c723b7c25783050e4e16cc770c6850eda194a76fc6390dbe1b9c34286810eda1cbc25684af0b62149c3294edd8c8215ac2fc865a9db718ec304834d0ccd1b8e3af87670dc53b6603c84a68eab1c0429b86810ea93b5e3be86de9dab18ec14f860906163b4e75c86609da33b0426d4ecf8cfe1dfa766c41107920f8274dce9b09753ace27185ed0aba3aca765c2a305bd3b2627484fc9d8f18ec2bc83cd0cbe16dc2554ec5878218aa761c15306153b0674f87349d7f191421784c707a212ea75ec5e90ac20c9c3264ebb8c76198c33285ad0a46193275cc77f1d6f1dc43704eb5853a0c0a759c19b09f13ac620884da9d5f18ec39387290d0a19fc3b6877f0c96148c32f4ead83fe0c62755c63b0af607d43308ea98a6e1dfc753c7710ea13a9631e842309553a8e1b083b90be617d41bf4ea18c7a054c1834e9f8efa1dea74ec6810f093a6e21a8437005d3a661e4838707d1) (q (ReplayFast.packedGroup 6 0x13c0e541cf809e073a1cec05107390e8602883a0873701441cd439980a20e621cfc051073d19c632186708cdf190c337466d8c8619b2339c6430ce5073602781cc836700f40d9431d8c8e0c7225dc6450975065e277819686db13b41b640bb809602ea05fc04b017d145e2758516824701340914127809a049a092c04d024902f602580bc816f012c05b40b9809602e2054c0390151046601d8118823f013408f44ff89d213fa280c4e90a01145627585148a2713ac289451189d614420d8c03d036106e601e81b8836b00f40da41b7807a06da1bec03f06f90dee01f837a870300fc1c0437f807e0dfa18ac64706290c5e32383168633191c18c431b8c8e0c6a75ec6391d79140e27485028cb7190432d4fb580963ed250bc639142d328601e8ca09f6715947d24f398ad23eca77dc04f1e713a8e01f8efa8ea300fc75145378ea214da7e7c3a708293f3605b80931f9702542aa4fc980ca041434f868886d30e7427683690bc13f0e2f081011f6d10c62a6820b041217842188433005d3ee66c78e5709b2396a7dbc54d1f6d39ce09b80371ce53ede2a580971e4d3a766ee8e0505ce339a384c02b00460f62333c63b0af20fac3338e9d0e113ed606e83ef1ecd3e661b3839a9ee3171c2e7862a9ecf025405c4f0f8af602bc76d8f0f04b53cf62f9862a942f18f431d8a169e2318542c184eb1ee118d631a848380a2120a73fc3c908220faa6f2c2951bc937f66fe8e7e89fb17cc76284fc9dcf18542fa849d0c5d2dc601383d316e118d630a8483090a0da41cd46338c66170c31a4ee1828a050c3174df38c5618b40a882fc885317d421485e0994735cc64282bb1b0d3286036801f03692fb66518bed07ce3282613cc27199605e46934de58b06106c2d34dd18b0610642d04db783ee0d0478c86e90dda3ee236fc6390dbd36c674f873c8a1313942bb860d0a1133662ac8cd78bca07e4646c34519191dbe7b3876e8a1306fc2844c8d8af62bf631c8f10950f04d417a46d18da20afc177862c8e9317942ac864d8c72193236cc4eb1f85005e4148639007e3e940cf80171f661b6440d87a90f1615642f287c31f8e1f6c0fb83250e921dec41886df1e311dee3088fa88e930a7c7d9878b064a07dc01f8fa5103617942ac863906763e6236cc0171f6620a401f8fa5007a0abc40d878b064e066c7da80170db220c4370c6111e791b6636c8017007e3e9440d8fb30f16066c3e1803d069a374236cc073055e01d44148017007e3e9440d8fb30f16066c17e87c30ab217a4038801500ce00f403b811f0dc21b642758ae3150e3b9c1738ade8dc300540398067023e1f0c2718071003200f403a80770c2618544118ee7073a201c2b9811b19ae336476d85070f061d0427b46d9802e20a401f8fa510363ecc3c587c3064e15642f486390db2208c2b98edb1dc21dea360c7590d811b662c2851304c23dba329cdcd19360aec71b4017905218e401f8fa5007600f400b85c709d6177437086d910361e6c3ed88230f5215642f282df05ba1f0c18f82ef067a0a7c0df860d0ca60ba436b87728e8b0f3475246e180ce01d400b8f3909d601c401c803d0f36208c36c87a91f6e0ca43e182970f1606fc57d8a31042e2b7a36cc01709d6208c3cd806700ea3ce4039803b007a0abc3e182fd037e2bf453382bb15bd005e01f8fa50076019c00b803d00ea067c6468de50cba36dc40d879b0fb61ea4271857b03f20d140e387c306aa3f0c304829f104606fc6f98db109e614243a287490ee21d6437086d91e320ba418f82ef05ad3f1e1958fb69f8b160c2d14fb7807600f42fb8eca9bcb3f1c6dbc03b007a1ea42fb8fb6991b00fc7d28067002e01d40e38fc31f8a36dc32e8073055e01d417e8067002e071c01d803d06aa1e6c3ed87c310460d140df8c8c9b6f36dc40d4c8d9bca323415d8db09b6f1f0c3cd8823037e019c03a8017038e00f47d1878b033636da7e2c07300e2061c0cf8fc51f8f20c430883531f51193e31c864e9d6b07e475a4fc580ea01c40cf8fa3052e20c43088f5b0b023ea42d3801300323ef41878555096e0fb41ec4fc38c263e9a7e0c2270aa9095e7b781bb04fe095a7b7c57f0b453c463268f111edd3efe7df8e4e8e0f1d643834fbf89e639127dec03b007205aa7ccc3030dbf3b8436f4e7388823e626fecdfd0a0e39ca7ddc2ad0bc13ee63c38f3e9f4700e401e8fa29f6f0a8c19582de9f6b0ce46e64fb3807200f414681fb04893ec636286e48dc71b8c2e04faf83362b927d6c1d316293e467c880649f57097c132831c9f4707fc7d14fa98b0219ba7d3c57f0a2521e625f88789f4b13a42f984fc9f470cbc1244fa1893a12023a0c7590e813e7e321864704ca0d627cec34d12611a2e3b2868b00c9105620a86b78d6e01927c5c0651f16067239fc73f0ece1dca3b4c26103911aa63b486a89f3719143218f9a919f0534467475d8ee21d742e048a59f3a2294191889a9f3b0c9419388f48d1b1a340324f999f32041c3b5c71f0d3f1dac34f4f9b899e2de27ccc3af09353e56032809d1f232c643444f078d6a0612769c49d09892e760278b1296ff051408f46939e0e1a4a5b8c39d081918de31b89ea91e70a7414f88f28daf1d9c36b4b498bda1d7e3b3875f0b812d061ab827490eb21d44bd470d8e1a2c663b5869296030b9c17a4af9829e) (ReplayFast.packedGroup 6 0x437606380c51b01307e06980c9183d32260198037006a322286dc26f06b543661d98b86a1af2dd45868507171d435634486ed0a41434e04680b69d4b0ee475250d183120672867c2310365433626c8e72a197099406d8296a19313640768e72a18f182483f4ec18cca3b0426f46b786361adc18b50c582820492861c0d9017943062bd8f20984b05e461250bf8bf60cb4151865b0a820c6a85ec1df1ebd3fb62f38feca11b156c84650bb8d2e1a8a85cc3cb07c542de7af8723092d42d62f8862aa167181c33150b18abe1942857c5b7215b14b425550ab840a0c72854c7850eee19943318523214f16b432550a582360baa851c1f91d41428630085e0a13b1cc43978f770f0a427227bc19b0bda13da84fc34d0e6542761a386650cc614bc2dc830aa1330d3c84c509b86461d5a84cc57b0cc9425e2f3864ea12b07ec123509382a60c22848c4230959423e2c783510ce542361b884f8a11706bc16f503786560a8c81b90889e0b0cac78250898656419a843c48d0c5542162d88fdea0db0a7c19f906ca1070f2c7b450819e86155283fc64b0d8e198a815c589205541f62ff8ec89e7717cc79d507b8a6212aa83cc08d005d41de2b0864aa0eb184c28b50738ae641a43c08edaa0e315e476d506f8abe3fba836c7310e5e3ddc3c287630a5e3b6a835c1af09fd41a6272860d0ebd419e1518316a0cb1a1433150638c02045c230506184160c6282fc153061614d47b4505d84fe0966057857d04b1416e0b6817119f91496292864aa0b31a3c3b65057853e3d826fcc1bf1bf11c76057857d1cfd11a638e84688913046c30784210911415608d860f1eb9414e0a28124a0a307ac0e6504f8a56197a826cf13095d412e15182da9ff30cbc7fc423d847a1552824c141023d40ee2bc8f4d082240ec73f50478d3e1a1a822c1af0ada140a821c5e71fbe3c4c74c504183ee0a74184503f8b22155281ec421088940ee0bb84dea0730a8c2f0503786361ade102835a88271adc20950358ab217943255033812602fa818c209205f082c215502d834e090a80fc423203d3cee3098f3aa0570e5c20150298bc2409e1b2837a9d5f3abc25585270a5a192c363865ea04b17bc3af501f8bce1dc475784ab0efe407a7a2cf4508d1408e32585230cbd408674f84ab203f14b432f50198e5e12b279dc5110a2a14e42c58f3b2032071a80ec6c70c99406e0c781b0a033062c27f501786c20e6280acfdf08223f567ea8776a02705b423450118ab6123c2f584210e2b0dc422283df0dfe1c5238ec71d0d21403e0b68d02a01b1ddc325500b82920bf2804cf310955401e31585f705f940162f38fdea0070dcc3758064a0031d743bf4fff8e5e1a427f4c56b1fd13dae1b88f6a9ffb03dc08f4ffb8286047a7fcc1ff06353fde195831a8d7f07c417e41c18d121afc0e04ff584f209ec10181ca9fe70d1c37487289fe31a24367828489eb156c27a4f6b9ed63a627f7cf130c993fb62b0864c8ee33cc433f87709fd70dc424784210bd611127f4c5f91d913f9e308866c9fcb10447414fe3888a3f8638b87429fbf157c325475b88221d6a7eec55f1fa63f6e789864a9fb3037405e4fd78b1a3d527eac68109b53f4e2128fcf879612aa7e6c1ed03713eae2f8862c9f0b0f342554f6b888a1bcc3954f0f879612ba143c6890d9e0a1a779c55f1e8113d61b884f49dab07e41854ec38c22163433647058e0a1c6c2334eb581b602f2202c54708093a961b0839c9d370d6c7374e9987963a92368c5ed0da12dc60248fce896718fc25948cf80963f323bec01b16e11dc631c8f848ed3191474d476786923c3a27ec4e909f91c8606987208ecb07bc77947638c7e3b0a3b0c3411da91d6e2ba8e988853191421447598c8e3eaa3abc63f1d691d4e02787688e9b07c4467473b8c7a3daa39cc14305f9048602681208e6718ec39c43078c7e0c1a27ac4e309e904160198104834300d40d0419d806a06721b9c03706e50dd601b8374813b00c404e409f8062027a050c03101410476022811c821300cc08440b1808602c20e0c0470381042e019810a820f00cc083438b80920e2a1c6c04907190e260248388871f01241c746638c76198a347c77d0d1d1bc63ab86f08d771d5c35d46978eae1a5a366c7570d991bde3ab86f680231d9400846ef8eca1bba350c7650d411c7639d871c8e2f1cec38b47018e761c02389c7590ea51b4e3b386d28de71d9c38946eb8dd61bca392c6eb0e491bee37586fa8ddb1ccc3a646cf8e661b3a35fc7330d7d1af639986bc8b831d8c2e046918ec21702347c75b0b81019634880648d131a3c03246878d12019233ec68700c9004633e80108dd31ba437687871e411ca61a38153060a16fc31d83070a6a16e42978f210efe1dc439484b09e9b18ec7a643038c7e0c0a185c63f06150c1631f8304861318fc184464b8c72192a328c6390ca112be31e84ae895718f425544ad8c7a12b2258c63d096113de27184f689f3138c27c4f9980a23e627b3c04b1ecd37962b48de496ff01345bf477b8c861dea7d4c6431f513d8e0258f629f4f13ac7d3419f8c82067a7c1c0511f053ab63238eac9f1307ec7c44f5b8c863d6a7aac6431ea93c360278f0c9e7713a479d46db80761b6a784c0511e113f462bc8f249e0b191c7824eff83ce3bfa0e3c04f038d072602781c88397))) (q (q (ReplayFast.packedGroup 6 0x1782005cb190015478e1e180e7083947861b1837ca3bf1854309839ca3bb0b140da42d382320b1c16985e0a3b704cc87b408f811e02442aa51d98786051423984a6a3af00cc0c286b30d6a1a7c3458005020d456e0f3915a8d1b00cc34651d5806604dc1d9868c87ef0d7c283838a87df0fbc1fb85548ce716343394fd7899a3f5a1b2c365070109a61fc83ff0aa9097e12f82690aa9474e07782bb0209088e03c80810839087610e8529044547460a2847302451dae01681b4892b041c3b58494a39f0fec7b351cd87fa0e6276cc07d1db1472e0e98189034147260f784fea38f109c24e85f508c147161dc83fd202d470e13181c9004a02ea8e0c037075e3d7a8dfca670a0e29d28dec465154546ee51f84d9148146be5ac84d916a52ad655a84d915652c062a691ae95272d8451c8b2f16062a4c0f28031019604e458051b99f3a25f419f89509f3b0d1c7ce51b792ea0d044a451b583e21ce28d9c2b715c62cb415e8a6aa363031452d51af849243a412351ad94c604dc56a456f866e15bc2e391ab8cf6196a8d4c5cf0b8e18c2050c3dd019e02828d3c15f1549469615c8135020946460808f26a31b46345b683ad170d3eb68c88fad15e9468e15e90d0a34304ec0998a78a1a7035c869519f807a00e4124519d8196466e045809ca1d313a427790e8a33303540638a5aa32f0b9c47742b7a32e29b415b8a64a32f0ae415d8ae4a32b2b1456382b914c5464e5a184d9168946460ef81d915bd463e01b803515d146361da83b116cd3e2e0c48f8aa30f461c343518b8196034c51f51898d161a1c34a800b8d3e002a8c3c69f0215461622f8380a30700cc01b8a72a3030b3c554517f970e13645c7517d811a02ea57dcafb1652075458a4afb83c6076457d5157877a455a5c5cad7170613645c5517b94f2136453b517994de11045a751779206242c1b888fe955313a42778c5494c32aa455382bb14c145d61f9839aa2e713cc567517181a20a1a8b7c5cf0bb613ac2768487090a0fc41cd516d8a6a12c28b5c3f521dd459627484ed08aa0dfa8b1c6ed0d11455e27584ed08de0e725c8cb911712136456e5113877e0df2835cae309e62cc2633c1cb04e93186170827498b3038c20e4c5583de06d2621c28d0b450c163988f77060930e62ff906a8f6f01143db8c0694bf292c24a48598a72150413c46f7892e1bdc39147b794be2974024804718b230e442c850f0f6e18ac3168475222530c6170915b17df15b47644859808e30e40248c5914be297442c81cb0052064c3db916922ca048a3dbc5f50f6d21660248c59010601fc42c8c6108ea0e74015812290b3011c61c81eb091a18ca3dbc04918b21edc23d8c648de31bc439147b7a2c6011c61c8c670f6e31845f780810106048c01480f710b2072a5f7c7b718c2319c09391630092316401580f7073a21665f7804918b2011c61c850d0b8617dc3a885f322ae3154618844109e621623dbc04918b2011c61c8c6722c6051409180f70bee1d4431385f317de315462182e118620aec27987b6a2c7011c61c804918b2297c52e9163028a11d41de81230056080c287839ca2d311e423f85e0a2c7012462c916308fe18aa8b1c0471872012462c91630a1e297452f91678406049a8b1c04722c630e28b2c08100fe3bda8b1d163028618ca8b1c123005218cc8b0c1eb0395457e07b813f02454576287862a8db704fc36d481d8f561e340cd881ca2b7062c0d8515984aa3772464c5e90bca23228abc2e10a250c56154820906292f565ea8dcb042e385a8aac61f0c4a17828a9c59d0b2e1552796c5df1e5945462a9820904161da28a7c1ef037145362bf85a0a29713ac30d90a1884e42828a4c607084a3aba837d06f1fa516ae80e865e8b5316ac29c85a8a28f050409151458c963c4c7c251438536183c34751418ae219ba89fc029038d44f60a181249e5b12ec1eb8f2c9e0f1a2c783513b8ada091a1f4c3c907d144e674f8f64a1e307f410090f0a26f07b414b46c9819a0a0404e8b190d9144d6790852f060544ce30d8510a2631d04396512f8e021d0a762cec5070544b62e8862aa2571cbc3bb8650a25307dc181502f8bbe4434817831aa24f0f541be5125835e15b41215123829e44860738186a23f0a9c08682daa23b1744318511b9d3e197a88cc5e906461932835c56d20d5445e2f3864aa22b0aec0ce51138286189c31091118246080e07f80fd0bc1071610181c50b1609d287dc14521f5443e22080ed0211443615482090635442e08282f385e61b743524e97874a0d7c083910b06e5102e01880cf0cf91016202840a8d9f01240228d0a8b0f161c33942838d121b3c14146eb89b23a5a34cc3730dd61a62803c3c301060204803510b8dd61a9a884c3ab0d15441e29f85530485441609f8ffca207077401a8045025e3d7a880c13701da119408e445b894e17d430985e0889f113c22d85e0a1bf035c86f50ff831e06d287ec1e7038d002e082800b013943ee23a8122a1f31a5404e50f781de041a87ac3f108f60e62879c69f020d1af635e86a4a1e30a9c01740b1811202c2877c08d01ae02e22dece9f1dae19822dac5b50b7a43b679090eb9d720c0a874c1ed0369439e300811705b60b7c872c1ef0365438e0728eea882b0ecc26c80d308294386452890f116e0c844bd50df811a02a22dcc5b90605) (ReplayFast.packedGroup 6 0x8c3558c3b01720f9470c8507071e1be4376851e8d571aac9028d7c97932dc467380f719222c6c58e8137026a38549078e0496e3487452fcd7d0d570074300c07f00f6061a0dec22d0aa9007600e80f71a76339c0de816d1af9116e1de808485cb188431380fa837b056c00ec11101d6007400a8c911c32481c0de8e15076e0b9452f860102821aac70980e72426021470783bb0882116c70846ab85ca18040a081bd1c2a324435584411c1e2dc402480431c2230ec1dc80d923d12dc664880eb05ca34ec30081bd1c2a481c70c83b70222297c0198f5f0d4604141578687163200a40af8bc90116027410781b11b760aec39c8e048d570b94300814114be38640de8e15076e481c648811101d6007400a868d020e012402180030d46384461d869701b202141dc8e0f23fa47ca300ca5f05ca38640de8e15240e32440758d7d0c02384c26c86ab1ce6383a355c3b7022203ac355868d0092010c7088c3b1c2e11ec8e246ab89b200cc08880230d5601f41dc8e111dea2dc2300c16b1922297c70c81bd1c2a0edc903811101d6008c0718fc91c1e11043468049008638443008c3a9f93324408880eb00560efc901868d0092010c62c91f51c213a7606980c50196384c61d916b1791297e06082e5003a005452f8085028235f406980c50196384c61d8bc922d6385a52fca5f0102008c74e8bc90182385c8b58c3b018a487a74ec0c1018630ec05c83f51c2d297e70980d3019e47cc6be440b87760fcc1cc42e59c3206f470a83b7240e324408880eb0056339c02282e51c1e1104346840b08c6119470b8e1124520eec70980cf01922f2461d876587fa43ba205c3b721e50b9667380451c3206f470a83b7240e3244019811108160b946be876514be488a3b2c3b70d5601140198111077e384c06984d91e0d1aae01592028817011408880eb0056118c2328e171c220ee4914922a85cb0b9470c81bd1c2a481c6488e1107720edc075802b240643ca172cce7008a38640de8e15076e481c648811101d600ac17291010d561aa434f810702be2f242058e13077e480a172c2e523e51bd637d806485cb00a470c920919ce06f470a920719221d940e386f5019e030c7098c3b242609bc0a68e0d05ca381237ac045245a0edc0198111004619f437a838f07ca4864905476599ce011470c81bd1c2a0edc9038c91006604440758e9d0eca484c17e8e13055e033c7e452098a0a141c904522d876e0444075802b00fa0304915d2030d19297e06984d914bd48a61cc83f1239a384c0648c3aa44f03743005223a446384a912c3ef21dd488e01192051c2e30ec910c3f52423037405c41bd837a35f49088ce7243b05b469d5211828a385c239812488af188c30e8202837b481c70c8c91003a00540a781bd1c26115c67392211c2248741e092111c1d488622b8ce7029e007400a83bd243b021406c92191875115e0a7802b16362c7407f80fd243a38441de8456a43b38640de8e13076a053c9038c91022203ac00e8015005601249088e0f0782021406092158d1a10e41bd5211809234ec1da80330222057c5e4920d8116033c7c891fca40f32440958137026a339c70a914b1c0906f61e181bca2972c6c58e920e9deb0f941f3920a8ecb05040a68e9c8c030fcc05c450f820a092e35286dd05ed090612085410495116e024868c88af11d422d839c837b053c07391e8822304449088e048223074408882fd037a052464841bd9c32077c6dd802903a204440da87650bfa485c1bc921505fa05346be8e15240e385a088c1d1005238640ec8ddd0396077c6dd801d002a008c3b2842b087201840758b1b163a0abc153860102220b448a58ef51922143c0848e110d3a06f422b8e14837b4834673806300c206f41f284d71c2d443e07590f3892e43cc38f47658eca07440148e19221e07646ee86130395486e0c2800b0d65443e0e88e1903b237740e58f0d0a211d960e880291c32077c6dd87650be617dc0da476583a200a470c81d91bba072c30981df1b762c6c58e80fb243632440e880291c3207646ee81cb0c26071c0ef8dbb0eca2c6c58e82af05a210cc69d910f242a3852887d20d19ce018c030921d00fa0ee41dd8e0f1c26110488786a70e4a126c26c921f830e35f290ed20d19ce074401591e9073202cc0bc8c3a8ecb0bec0e88015005238640ef8dbb0eca486e9009216a43305e469d521783622fbc0da52158c52386a906c1d1242238140a1920d05f9484e00e8015077e3e5a908c1e51c31483e31086270405483670c920d01fe2c6c58e81df03ca36ec702861305a148360e880291c320764904520b817230ea0dec1d10d521bd4075802908ca04741c78505037a48260e58ddca40f04dc015920301d6041c34f86b300ba061426c8e13240e482420e520787ea481a904c0dd240f30ec902c16f1a75480e21c844106f6383a900c36107720dea8ffc3c1094d47f606783dd013d47ee045809e8ce718642668672a3df0e9c1c4445788ae053c69d91ef19ce05e48fb8c3aa3f3053c8fbc0d9030d47d61f98c3aa3e7057c5e451f183d60bf28f7c457029e04928f6c5650b45115e6be8e1708ae12fc2698d3b1c2e2c6c58e816d02e2339c706866b028a44423bdc6790ef547ae1de8398a213012488451e9802a007404251e7831e0ab28f2c01300360212168c2d1058a)) (q (ReplayFast.packedGroup 6 0x3f409352a98ad2168a36fc6df06053dce1928f72a54f1b4c15f4f0383e23c0a82cc4e320b240d294dc39506d91bd637a91ee8dd307dc374507b8ee61db43af872720f545b68b6830a9edb07dc192929b1eda0c0a952c9e1069a252292bc63f03ee492e1e4924a8b833dfc3c0875f0a561702371c15324ae12c429a85310dc61d8a92bc33f053e054c92b45c18c7a197c3c085c10efd4a8e0158029245943b61a2857b03f243b22fdc5fb066a196a919c1531d421b9c7bb872f0ef248ca338c66f0ce2163426852338c9a149c91952a1884636aa764c5651d914a7e2b48244a53b0f5c25d450b8ae6142a646c32503ee1584646529b864a3fb23abc3230ead442e077910aa38707a48e1529981b202e2851c34321454a5e91f836509754a562a983d507ae467c0174f7383ee3dca0d5c50303554a4e16485e0a5230efc2015205807a00ec16f51f58af6407284ec57f21393cae7958e98a13b47d47644dab82a642742564d658e5e3a6268cc1bf0a1517063af8f3120f514ce31d85328b6b36ac68c816d1ac914ce29985c10ebe3ddc3c091348a6714cc2da4757a40a1d5a7a9c5851ea54a3e72d8e530882326a90cc58524314a360f482969eab13247aa528b9f024242944c3bf070527de2af89f6a50f053c0c3528587820e0a3aac7551791140e01f803d0a0506ae0d584fea50702a40b54f6b88463daa940c069005d49fe3798444a4fb052408c527b840a3fda93cd0df02d549de2c2835aa4eb033c8c452738a961782938c6150bee0a8c2188ff69e5f0a94797526f9c221782936c2ef0c6144762e4911c9fef0a8c7fb526b86e22f22852c60f214945e68bc8b58a4d3184c288526186e24982933c5cb0ba618c228bc04f00a2145a0e4c083039149960778104a4c700cc01b8448a48f054c923525989ca49627ddc02b005a3eea7f0cfe109f1498622490b9020602640b5525f8c3e0b4a348c4450e2e1a4292ec42f0bc1496e29a8306a48716441e88554a3e747cc92152598c161d7a0d3c2a5034d495e31f872b0e621d7c7bb8533061549561e0837a834f07f40d3508b8bfe422a929c53f0b49494603f8079052d493e1e483e2a49b0384054524b8ac61c4a924c1f1052d0d8e1b183d8a48f108c1e684b0a48b081418c5151a2a23cb418d52418bd60dc492092438846490a7ffc29b1ffd490e1e584b0a48344c427c523f86c60e0291ec6130a2506ae0d5802ea45b3b24916837aa4770d8c1bd52398be63cec9008500a46f052c08c5235828a048a919c423096148c613a8f6304f936a66d48b7f091548be01380b8a45b020c0d884fea4574544796831ca0133c9421290090efd48a62b485a6a05b07f48164f2f8bbe0a9c79784baa09b0f2c8269034834f069c0cb522385463fe27b9c64d1eda3dca90fc56903fe090a90ec58503f60a342b4827505c2090a901c76d0a5e480a12bc2570db148660fd85690aa912ce0a986650cc614bc29685b70965484e32686c7213d483e75e920b8d8e42627a5c56907a23d2a80ed01d1e41426e88c8f6d213544a614e83212251475e09991d69d5318ec75450f3826e43ca169c14905a5442e09a910a882b04ec20a50738c7641ca218c64708610da602883688dd31824374437587520dd281ec5e7207916d629585b49ed717ac7b55209853e482283ec13120f935f60268d7ca3a704d48e943f787620fda8d1c1d32345470e06d91c2a22b077488a51dd87ea3f628bec1ef23b943460e990d0960314ec58050f5877643d2058c0c30161433e0f690cea1bb032486e4c1f81aa307a3a9c1e90ea540e606b90388f6f010c3db516581ae45f230bc3c122c9161e30b8586a08b17fc82250178772405a0cfc53d033d3c261dc8f089dff00f477f46e986821ba478c520983ee0d041814ea989ca3aa479f4e11854e384224ac1370929481e1469094a40b3ddc3bc864e9a77184469d52039dae0c0a8fad2010a2147ce7c08308a297148c29490ec9f1b07c47c6510f86fa009c05446f183da06c21bac13106be11941ba86f1092d44062fe8500a1fb0eec1f8839ea0fb119407a811ca07302348778591016d3f2e041807d0462433c01280a89f93186c28a4f97836241f40d94ef58be613fa74ec20704e23f2a746c5830b4a386629f84089c2f16442034e15827a1a2a377c5690b490dce01b86ef0d1600241b946938d260612709c61509153846152802e9c1f062c87e4e0587ea377606e841c9b77157c1e583de9afb05047cb4d3b8cf23d6a673c6472071324612f8c5f81b6233a5e4c3c907bd09ee1dd839a84e709ec2a4827296e31e1c3324b1d8eea1d0427c4a5f89da13a41bf46f98402025a355cc5f1d1a0f9c744444f8afe14421c7c47b024504467af87230931007600e811108c62dc4673807f0249044670c844f1c2a2dc467380f719220074041802b2406113c70a81111c220e3c5e48b7119ce03dc8878c90889f04447088b7119ce03dc648801d010600ac58d8b1d229611d47028399073a477c2c482030a261d442f985f703ce383c6dd84f30576249a1c7cb7119ce03f400e807f010600ac58d8b1d1c320edc1d88e151c1e11d425391df089d044608883ab1c31044670b8b7119ce03dc6488bc9003a0e3c6ee81e71b7607ac7028d3b23a62dc467380f7192200cc088804917921a8c7af8e9d14bd0e3e00e807b0222) (ReplayFast.packedGroup 6 0x1bbc9a682429507176c2e384610292418c17e40a3a68e052499582fd007613bc27481b3014620d404240a3968e2bd40868a8301464dea9a3cb8f16da176c2e387d9a68e29fa3d2c7d9112a06fc3d2537ba6ba291a9bccb9b16de13cc57b537786e226a29bad17315b54a9e95388e4a6e7418c4e25371968a2cf42208a6ca67f4cfc592536f8a9a177418d536d960e0f7451852a7a54e25429b5c44113894da61fa84d6a6cf050c8f48ffa867b25f419e8950a6cb13a42779332a6c72bb451783dd15d14d864f5935fa5b225f29aec21b11714d6e041837c9d9b150c29d85a493f73b344fd5359946e2cf41ee8b42a50328b45618217157d2a0e27784ed00e24a02527ca83149e05cc5525357814a09229aac9110bba4b64193897d1ff222e29a9c3a70d194d4645289eaa69f0dbc230534d807a153429d8247035a038c042534b95c213cc58f534989d613b423a839c95bf2b7c2798b0694bf117452f4faf864e3eba9a3c44108c227129a2d0ab067145ce8b98abea327464c56353438a9a14ec122828d05263bea9a0c13b1e0d4cfe5348441163d4cf60cd88b8a67713ac4f44a5f8782297a0b1c4e913c9043e08781631f6d4ce61988978a66f13cc4f2533589d213bc117933383da06ca7c8cacf14762abc06581331f214cc60b38460a65f15042a485a28e8f0f2c1e6899a8a173d943a3850a9c3314e470c532d893a18aa995c2cd05f910361e8840ca6531044967d2cf25eb3cc433f9085a10a3f3a92dc3bd0786100a62fc58307a219142d28c5f080d3a9e2b08ea69e330ef487d8475073300ac1cc448b809a01442454da98ba636a2543c25f119d1ffe3ff88030109116e028845a857f17ac273421f8efe3adc3c086d30f061b043a0855d03ee0a7419085ed033613dc78c821f057e4bd416084f90762078c5435057a4b63b8a754c57303ee158c7544787a2721db22c6c33f20ad14be0b78c4e881b1634206430b884a1e1c8b6830b0efe14bc790532787760e72939c6071e4149be2d9864ca04b17dc322854b07ae49ba7d8c64524e612ea299c4210c0e14ca750c423204909660fc82591f623a8279bc4e30ab23cdc3a453258eda1942991d0050e7e4232875c7750e8213da57ecafd264616cc87553239e4216b457e51358c1244d2990c5670bf54c7e15482090639497667b81731891480e322925ca03b452c80e92030c990046350801100aa04121f1c4e307c51ae67aa84c48503076c14086cb0d721a2c003819ca63b011c7c5531b82a6424c2df84ac8a6f138c2ad85371cfd4c6619288b8a40f15a490353178ee6401298ac5a10b4603a420e53138b06100a97ac221019a087a810c72720413b3e3a28ecf25e90e5e4a083971289446e3b6857b22354c461ca8402a61f3c8c84f530d868e16e2957c325255d084e29a82129d4f07d475345b98cca198c29785b8a617110464a53099fde1d121f1c3710ab60f8a983c07d260b02040c34fbf8f064262330cfbf1b9113d631d857907921c4c37287830cc10f8e208875487bf0f2c211855b06e218ec27191311d323dac396872b0e821bfc38986f309ea0f8c1ef85730892077c1da80cf026e147a2e0c6090b814c0e303901e88d31084247863f053e046c3078468a4c3108c930530189964bf297fc609255d4bf61e884baa5f71dbc32752f98092011c28552f78d8e425a928d2511ef94bd62bc865ea5d70f3497552f38bea18ba8b1c5f322c5084e10983e2a5e310441e49010a2c716043088f928a3f458c28f51319d3244c484652ef880642a61de839ca0cb18543184fdb82b611822dbc55f0b6e16b47ed8fcea01b3c8c85486630e5e16dc7e74f938aca47b479e84fd0b423dee7bd862c9e5315a47c946858d0a3ca483286650e5e16b4291900ca5db31940b98d1ca5d715e480452e99db21b0a27fc5fd09fd4b9e14d85ef0eb94b96213849d09093e2e0e98f8a85cb128c1728118a5c7036c62f858301794b86092811f0c2a080a96fc3c1007e012c06d8f8ca5bb38b464984411c414ace09b80ef25654a9e0df89e8a1e33af4193819b254e1dca81fc205207d3e467c8919c835f0ccc08b9045035e422c1bb90f0a5b703b434652d986462442259c34709653d4e3238f52a487191492152bd8aca4af2846c5eb2119142e302850a89eb17ac27a44f78aba13da8bec18f22f906be2b68333022e41140d7824921160ddc0528e10a5af04cc34652d58ab64b4a361c3c30839096e361825a9ee715847b945038ad6140a969c37125a11d561e48754a5a310445e452cf8e6e136a29bc3c90a6d1b8e19f86e2a59b07e418152cb851a0d52964c28d04ed4b1e14686eea58b40d44e952c386c20df28b6ceb71e6245b2621c5690b0a310a960c583080d4afe10c86c887d310441f452bd8afe1692840c58321014aee31f857b03f21c4a2e0c29f0c7e108c2e04eab87963aaa836d06d095d12ce3948eb909654ae67908f3f0af2281295bc1fb0b0a0a3413a47879eee1e1c373872f084a3c8429684b0a56b161413b52b3a08e0422957c29f0682452c32692af20391a460fd82768467089411985548727186c2bf83930a21139e27183710d210a8627382a10d1d44ee0ff913aa56302bc62745ff83fe0a5a0d5c5650bfe06aa80ed14b20394abe3b6852f1dae3c62899c57f22654ab614f830a8dc70a7c31e86e2a557)))) (q (q (ReplayFast.packedGroup 6 0x7a40e5415982b22d843de835682b305643dec85f027e0cac48841598146217c3de813f0e3e173c27485c71222223c50589e5141a18c44fd8158941b028c2e784e90b8e27949a58a5f0c61056652f815922e5282e05185dd0b8e223c16e4a09821601241d5904693f703440f180a30b9e177427484eb0b8e24444f489e5105e20cc44785190c620b747f88a5f027241aa4adca8502f2294242fc4e713d6256c09f831f09d2217c19789fa92b7256c15785cf0146171c31885e90c720a6c09f831f0e3e13a427584ef13d22794417883312fa146c28c85590e920cbc3ba8773036e0adc3a086d320d22b8c57084f905820bc421e8ff1138a030406884a5030e2afa4fdc9e5117243ac3a449f1893a27124b3c08b0d91223e2a1854d09d6223a4adc2ff10bf0abc273813f06721ef42a1854d09d6217c447cee91681217e2a6853b1f1d1b7e0fb86de8f7b1c7c47244e7827e195c05185cf1f5504fe38f933b09ce04fc59d42b792224cf44f2413f814617742e382b7151e04fc88282da827f04fc48842b7827e028c59685dd09d213ac27785c7008a0b9c0978aff0396073c1378ee51dd2074452a8b1b05b22d1c06387bd125a14647f8413f814613ac277813f15fe072c0e7826f1dd201fc52a91b31ffa2a3c0bc8aaa827f028c59682af09d213bc1738a8f10be047c03f813f036a0ada42fc2af01462cb42e784e909de171c07b82b7036a2d1c0418507167e4d2431844e789ce217c2b7891111720c849b7897c90bf4d544f544e7a676183427489e5014617742e382db0b9e18c4246936f022e25f44e2863f053e17ac42f84c11352276421184e690bf028c2ee85c705b6045c4e284e913ca217c16c488995122a8c2838a968e3f093427592a709d613bc12681cf06b62c0a0b1c08101060bf2084d0d709361c7c34f8109237e29fa051c16301462224040808305fa15bc2ee84e909de13b419a90e70701222675180a28f4b1e945b9474b8e962b420b1c0a30c2e028c27484ed02c614861dc837c859b0b341db83b517010b3686c8b8e82c74cec21f90d7059a0ea4024843f02c63eb405185430bba14ec3ec85a50f4a07c42908ea30102131421c845f1de205843a5813b09b2034c24d888914951f6627484ed22251e965c3850716151d2e560850715b5148605184e909da12fc1c042cd814613a42768381014613a4276935b014613a4276837d0872058c5758035087e2c240238b7b076e3eb405185dd01020efc17e8b73055e117c7788a7502d228f455880cf2565058e0f784ef09d206cc2b7819901460dbc0b189eb034315642f28b1d2069028e0d080a305430b2c55440a389d2028c4f2410f87620edc5b440a389d6028c21f8adf0342043c29082a1059914860a4932a821f028c21f8adf09d6043c166c43b0a0e27a2087c5430a7607c42d285a300ea01b404180a3087e2b7c0d084eb09da18a4150839d07360b348b783f3021e1b6a21fc4eb09de4582150c4eb13d20a842ed85c7034218a423080a3087e14640ec80470a96131425d816902c245cc290808101060eec17e82af066627848d085db0b8e11848c18ab522f603bc08289c5117226a4351889501363d7a290c4eb09da0e74263839a887f195c0d0411188ca044221dcb6509e62baa150c1a10a76150c2d193350b4203a40f885cf200e13a47b8815126f2223a0d0c5cf0b8e1e9431580a30a9a1774274853b0cf61f640a4918103420bf40f8824306364d4459e933715c906863ec918103421e942ed9372834319ec3d280a309d213ac4ad83b113e2288c5728b4503be13cc21d843f143a259c50f85210c9e18343a587730eda3bb483482a1053606824f8c95b0fb2028c2a6853b13e2167c12188b902ca27ec10c821b15c127c64f8816513f713a499b8a2e93e3153429d8099049222e410d93631351256e3ec854d0a762ba459e816504924d7451d47d98f4a028c2ed85dd09d2171c23087d905be27149b889e511d22ba453982bd122123a62798aef088229923ecc5db0f4a171c23080a309d213ac2778ee9155207bc15781b30fb2167c867828d231a27ec505895b11d227c40df936d161527ee44a8a0913f629ca504c20f230627ec5838b6916ce011c0ec813724e927ee9bb8162912b28ec5208441144d1f662a1853b0b4a13bc27481ef0366153412380e301321e9433d816315520bec01e85db0b8e118444a87d91411225633d816310bf06644f5932313511f66506886113e2156481a80850eea106437f89fa8f4b150c29d86290f4a0f0c2d047a582a2028c2a1853b09d613bc27685c70c5216842d1865b03e203a40e591e923ca005c017845b112a2c5c2838b7c81472e6c3148b6d0bb6171c5c787a50146020442f932b0fb1217e3d280a301020bf45c78b6d10be2a0c7c582cf25913e2e27584ef03962c542a6853b04860a34953485f968e1e9405180810bba13a427781b315ea3bc445c821b02ca291a3d2c54d0a7607bc0f88af516521e945a38243042a22e23d2cb6d171e1e940b392c88f4b176c2e3933081472db45c783af006e13ac27781cb162a011c051820f15061e948cf934705fa4cac15782cb14fe2bd409b84411f16217c0608084a33f13ac27781cb162a1e948cf934782924b269b58a7ea33f467c17e47a58a861534275804b25921e928cfc53b0a9a467c2a18085052a) (q (ReplayFast.packedGroup 6 0x185c8d446a582564b6a1c5c0e702f2222451440f387523852078c7d915a5003e0ab800f09d213b41c0400f8d4a055c207854b070a150c055840709d213ac27784ed06fa020c00780f11401003e27484ed02ae103c2a583850a8602ac20386a506fa020c22f8a63098610e430b8adb15aa2884064804309d613bc0078a0501e3072c3a5400f826e00cc1d385e5206a06843b981df23aa019400780f301e21bec1c5925923dd1a9635281568e3f0c9432646dd88421122352c54b070a150c055840f080e0324021803f0a9a1774274853b09de13b40af861702c2056c04b831b07020df4261806f0102020c01780eb09c23df412344e18872177427484eb09de06cc87384e10d4a2bbc8ea81cb1f591a963528b45168e077c8ea44e1944e29b4532821b09c222fc19188a68d4b0af4270c8f7123a0c9444f4297842a43420abc15714e6441414b42f78b9e176c0268051090d0a5e54a815714e6056c525423b809641e20e9c4eb09da4c9a0abc1d302ae2cc408181e103ba2c7c16d8ae883a7074c0ab8b31026a0a5c54a80ed0d4a28ec11d810509c20bda11dc157166213a427782af05760ae45748b3d047606da352c297152a03b40e98b6702ae2cc409a81030a8614ec06782f7020a0aec57482db0b490bde0228157166204d4019885f0d450a5e0e98b670d4a0bdc351829702ae2cc409a803309d213bc38f8b1f0dba2ba455780ef020a0abc15c82e1036e2cf45838b6d041e08ec50f8a3b1632139a36ec2f70d46055c36e8b308e3f055c598810305b62ba436ed1d3155d1a960ab8b3101aa034c58f8a0d159d0bde0e984e105ed14660f4850f84c63bea17bc03303a62d9c14b8157166204d47af8047160e055c59884e905ee0b8457482bb0f550bde08185dd09d6171c77482dc852f0e8c1d983a712b62da20e9caaf01de055c59881d3055e0a5c09a850e83a72abc0778157166204d417b81050d4a1b7414b815703a62cc2273c08b019a027217bcaaf02ae2cc414b8135020600cc2e785db0bba175427484eb09de13b42e382bb05722ba459e803d05b606d465081b705c208ec58f808316da083c5838a3b019a011c8cd86950d1644244fd8b6522ea3f0a14bc1e516d9074e09a82f68383091419c415783822b3c0ab8b19155e0a5c51d81d321c62c7a0e9c0cd03a6466a0e0caaf052e28ec0e08157163246740e98b1f0b3e2dba14bcaaf052e139c58f85190e3e03bc0ab869f020a0abc15e8aa915d114660a681c101c600e40ab8eed026e04ac5b48a9507863be46be8b0703de2ba40ae8b3d042a468a273c1c1007203bc0ab869f03e2139c082813702562da454a83c31af9139e27784e9219e2ba415e871e852f2b3c557829702de295a14bc1c122d62daa0e0c033087e2c1c02384e103822c7c0ea8297159e04cc273824d04a2295c8698297087e2c1c0e08b1f03aa011c8c680331476074c7c844e7a31a3fc214bc1c1163e055c2708b190a3229340e9c4e909de083c10b90e515d107060ab8eed087e2c1c2708b190382295c0e98a3b01120a5c567809d041e4d945058ae8852f070452b816f155d074e0e08a5703a62abc0ae816f159d074e27784e9219e2ba40ab869f167a0af40af8aaf159e03bc27341c182ae138434f804b14a62ba45118acf0266070401c808d1e4e03ac0b48b3d057a04120e0c033087e2c1c2708a5315d2074c8c6804714462b3c09981c1041e3e420e0cae903a6036c0f88297219609345a781c10ef60d340514a5383e2055c58c84e909de06cc867820f147629368cd8aae9447055c776843f160e2ba40af8a3b1417058459e821b234513865b380cf01a628ec0af8ace82af10fc2708a3b00722c1c0ab8a950256297c019804714161a1c08185db0bba288c58f80c714ae012c0469190941713ac27683a3231a2db41d58b6507360fc45b544e1960e055c54a812b14be011c01985cf0bba175427585c7149a282c0408151029a2da456780cb0d0e46341d4916f09c129360608687231a03740738a529417055c5268a9482af2dbc5838157163e07540a1804700662db44fd8a0b0d0e03040688187159d282e09b862916d1055e5b781f102862c1c023803314162db417e862903b22da409b868702ae167c5b341578bba13a427785c701a6033c5678a3b219e055a52fc1d916d9294e52b8173159d29360c38a4b959e05b45574a239446295c06d8aaf02da3bac5674a2382e6438c5674a1f808e07643434a1d829e3df2506cf7d05de173c2e3814f0c6107060238ae9231e06240e04a0b96da27ee1d1810f0756256e9a48b64911f0394444c141030d0b6e2ee85c7266a0b6c874485fa31a3d7a38fc15d167914660af8a3a89cf04cc08244e186d22d92178c0c501a2294a15bc54d0a764d5a10ec95b02da05bc52640a381460cec4a8854d0bba0cfc18e897c82b3085c36440a38146254209fd1af1595028e38f88e502b2139c09f885f106213ac4f4860d09d227944f585e50ab218e441987bd266a09fc18f80a30b9e177427085c70e921dd43b987410d82167c146828f052218c47d688b9111e146444482dd12220adc14d8a6115c613e45768a65043a1d7c17880ef087a033c34648898296297c882845b15be41ac1738888911f028c2ee84e90b8e2ce457a8b15056e0b9c16e91051545217e05185cf0b8e18b23dec4eb09de) (ReplayFast.packedGroup 6 0x25478081c907350b7e0218c05008e33943678aa1153e09ac74e8269017109ee88a86bd23a508ee1da8ff08213239404dc34711a1017e73b83e71ce1016e044805f00b6057c542405b80be059402f808900b600041b785db0bba13a42778101013604245318a5101da031c56190cf0f7a2afc9ba8ac102d22b1c15e81050d7a472a084c15f00bd026e01c84ef09da08ea02fc08900b600041b785db0a9a14ec2e3805f019a042413d80c903a60b7c5908ac315162c942328fdb02b60584534933f048e03b474b809b11810b7e13d81090192074c04480c100020dbc27484eb05be1ef47758a8515aa2b6c3a58ad108ca28448b99335230205aa16fc109235103262e785db0192121a13dc10900be033406180cf01120304000836f0bb617742e38ad31532296c5918b810a322c2c7758b3305ce061c0a3846114ee0b6c16e844115da0aec47741098212017c067808904f62b4a084c0c1250e042213dc14f05bd042602f80cd01122b0c2cf8adc81930eec8b7405f80be28f45218a29145603040bd81791472289413d83fd147e02f406a82651465017e0848089145a0324512805f147e0354519851914620bc45138a2900020dbc2ed85dd0b8e05340a782db146a22542308a2f05ba0aec8cb42f1811228b416fc0c1030d017e5218089145a0324512810900be0fd45148a2701da00041b791e3112a290423290f28193032451f8089145a0e2c51541098112056c5164089819602245158089019604240628a2523160b7c0b88a3885bf09948ee8a428113042406980c105be02240468ab305e205c45a943898b9e171c2cf862a85bf042406282df0b3e297213dc3f304f50c2e304829f06150b7e046810905be3d8a13dc4eb09da09ea16fc08d07ea0b7a178c265016d0b7e08480c1156e05c405b826516b9055e1af83888213034406982f1113e2c8c8b58b268003055c30b800080c3032c8ed800ba17647ea000d1a90002002c5c781d9087e2c32005c0012352125c005405d89d213bc57d90cf1f59002e000810903b20b7c8d481570fb2002c0308b0b09b20172030c43f23510176030805d03a213a4277843f14ce28c47d68aa903660abc107921a82130b7c000806100ba07448d481570fb2002c27484ef22fe29fc0848aa903660abc10786b52436291a35ad1a90002125e08484e909de433c21f8afa85bf00048d49181021310fc7d6400182ae13a4276918500021d4c5ba81090016055c3ec8b8101a62e3c8d08a790066442435a41098016055c3ec80011702034c8d482cd09d213b48c291a122f60e041be84390772256c48e8ab4800346a40ab87d90016177427484ef09da171c00084d9021203448c58b23230a433c0b4837d05be058a084c00b000213648d481570fb20b343a9895b027613a42768109006601943928381087222f424b4109801600040ab87d909d213b48c2917a800346a40ab87d9059a1d4c00584e909da0e043d2800112b604ec21c82ef11ee3c2a000c1570fb20b343a987a509d213b41c0845f087246a4005813b09d605a4261936f23ae29b44c18001110a1fa44408323087e04224c1c95b26811e960ab87d9001613ac06980d101122c8c28c87a513b91ad635a8185001523de0198035006223dc513495b887e1a5a45ec00b0276055c3ec8b7300922acc48e88bd14ed1d4e3a98156923b03bc346491b83c6076c0f08af523022ce247bca2f230228d245ec46308ca457c54c48a780920ea4783489f81a2032c519485f827604b454e46bba06e0d5a34bc049008e2c22290c8a513bd143e0a9904c833b074477d8fac8113034c8d8400f971e46f45bd400b8d2e055c044800f14a21f640ce800a846b19e41ab419d89d213b48c2400b95b62b4c1da8a63033a28b40678ecd001604d409b8ac525be2b52005c00b157e1464560804715b6077c01a84e909da1a1c34f8aa5113e43da0ceca63033a04dc30b8ad4833b012c27684ef007e023401780eb14c62b4c56d800b157e077c2ee850f01aa2b0c28c8ac10312434c3ac8235020a1a8c35d819d041e437a11aca63157e0abc15e8ac7046a19ec19c450f8a1e012c27684ef007e023401780eb14c62b6c56983b500162afc0ef84e9070210e4346450f89d213b4024852115a1002e42f8adb0fb22b4c1da84e909de13b40f78aa9230206cc15782cb14c600cc30b8ad5026e002c867838106fa2b0c21c83b9234e03540f18ad100924aca005c033041e0ed42a6853b145a091c067800b143e143c5604089801e2b740ab8a5d01b24c14751400f82ae003c044869782ae13a4276930706f9138619981b281e315741928cd6811313ac1f28f0915a20f9c078400f82ae003c044875315a102260ab87d902ae056c0af808884ab280c45e832513050226055875314ea152c2a1840704aa0324021803f09d213b451e808906fa01bc04183c116ea04dc0b08fb715624dbc07583810872130c87b84e10d46083c34b809c8ea713a4276852084ab13a4276852116e5003e0ab800f01e2056c3ec8b870756152c1c285430156101c2a684eb0ea62d4c76687bd0f4a2c2c13e825511cd1d4e53b854b0a8602ac20385dd09d613bc2e388a70ea61e948718b3305b62bb416e82bb1235229e5c3804301562c8c8cc81e310be185c5c08137114e1a943468a9901d63fea453c4e909da227e21c838090bf))) (q (q (ReplayFast.packedGroup 6 0x1fa62ed85d10bae17248b347e780260f0c7bc4011806600423f1c63d1d4103c606580f081e7012407947e191d200023edc6391d4d09661a182588fb3177c6d447d5806a4c723e8c55b24d5084e29482128f9b17a487847cb8bce4c223d2c5e50f491f0e323903e81370d3c04d471f8ac21c7a3e0c55b2481005e09580168cef03bc8d24157874a055a00cc67700311036265840c8f6b17dc82547af8bee339a3d4c5f7223d0b662fb82d88ef3109c3bc4191808a06423d2c63920b11e8631e907a8f37181c80947998bce48ca3abc34f25610dce2f48756820b14fc94a409f8aca427200bc0ed020900361ee83730d2a027c001800d002d0cb61ee832c8f2f19fc75b829d223214a41814795802612d491547918c36145a3c5c051009a10bc3a9477980a2013424e87538c2a121a3a4c051009a10bc70946f59a160f9c68746e582ee05d460246c180d601a40c3469384be4b8a0c4c18904f50b762fb82dc8a6b11cc829450d8c4a187c10144e781b23baa258c143023e049423e82028897086427342c783d6052416382fc888f0124249848f0de90f6e21386151f410cb606591fa865318542fa932c84f3004c2e985df09164a6c017425782861ce42fb92e0844300d485e40f18d26467203bc44b0b62111a03ac6e71eee1cbc3bc84b10a4e1942038c01300e101ce0098f7a80e33e34316403f8b1648f48ad92388073159477a4017806e0f741d690028027005c009803910620d4c3bd40179f8e1ea4078882900260884418803f1f66206c3f880f10cf2005c2b4807300e201d403b87970ffd08862fa8013106201d433c86111be50736894819b1dae1b42078c03b066a03c20d5c57d015e14da078c0f10c2219d42f880751be503c6009883080bf4b5478a8744807b017c62940198ace16042d14015879a3c6c3a24013802620a400a831f0075005633d80190ea615ec01e87a9002a0cb43ed86e90f8500f60e6881b003200f40cd8dcd01e20cc43ed40f18ace1d4c00c81f50af60d1489480f10dca18143628257104503c614e90ec80cf0cc401d40198032004c414803b8ace17c48d54019802620a419b878a802b159c2fb91aa802700fc7d9875300761e2c0098279002a143475e876d1d3e3d243e84015802a0c9c3d4401583ea15ec3f882790c761d2479b877507961d0400a83db1d6614d43d740158e921dd436087f103ea157c110819b0f51004e01c879b00761fc40098fc70abe15ec00a87950fd607d419287b4802b09e401d87f100263f1c00a878b0bca138c2af8c8d0f8212fc304834b1d561f9a00ac0390f421e4442b80f10fc5004e0338015002600640d5403b807600f43cc85f70f4a0ca476547a58f3215a413c87a50fb600fc82287f10abe00e440d8cd70f351e962fb864900e601c401d803d007e01d403b831f240a0b5c2ef80170c5211843ff47998fe2157c3cc87530f4a426c3d447a58f4a1f6a3ccc0390f320d143cd47998ad200e43e58fa30f3116ae30385aa8f970d2c3e147c98afe49a23dac34515f91ec61928afc8a1b1ebc28687b484f309e43e147a58ad23e8a3cbc6cf0f1509e601c82790f351d4e01c879a84f309e47a4473f8536140a369c5e70abe3fbc74c46cf86e21cfa280d0970eda0b0676b8e9f261900e679c803884f31b1c80287f080730b0413c80390f161f0c369850110521b3c30492ae8da717ac2f3881b039a20a2280c2c1087b19ec99042c1807a00fc3d48f390582206c2f9850085831e2c0cd82c1105209e401e803f0fe20dc433d8dd285831e2c0cd84e304f200e419387490eea1dcc3b687410da63acc3e185ef0c76182414d868f087a0b0239fcebd0e7e3aca1efc5eb07bd09e613c881b007e3eca367cfc70fb51a9602286a48717184c315427984f21b3c1c5474b9e623f3a367c6cf206a130c3ea46cf8d9e1dfc81a84c310f200fc01d91c710d63cc47e988428dbf17947ef4279871609e43b68e9f0d9f427c01c4279807e00ec8e3876d0e4e1f2c3e48fd3097e1f32139c2791e1a09ca35ec3cb201114d625f87b08a1b00f401f91008a07138c5a44305843236fa01cc305106200ec01c85030a1a0c7c0b5450d897e143429a86b586a21dea29ac80b0a6a054c3ed461782e205bc62545359dbe14d4397877721621fc229ac4af095a0f2c3f0450d898620a2281c07300e2061a256cf690a6a4c6a234c17919a1110e6928c2519910c16418838b060a19e437087da860b19e417f80730b1e0c1403b8f55094e110a182c6110b1e01cc03886790dc219bc19d81871f7a0c7c40587c30fb6108c14f8153060a12b2221c073002a048c3ed87c3100e204c08d803b007e123c54d8c731a0a110c2344497870e3c5a1c5c07700e601d403887fe85e3158436f42df86e23aca0e6c5f90a0506460c886cf0aca07341c58d0f008e339417881910aca3bfc66f82df175e0f7441f84f31a350e2e0238ce505e206442b28eff19be0b7c5d786cf077616749618ceb1a36341c10b84f30f2d0bc62b4819085bf06442b4804321be30120e6cd0703930ee49614191808630140238ce50322036c06e81c904e216920e4c043180a064406e80db00f6011c67286cf039a14342d24191808630140238ce50d9e2a8454f82df039209a40c881c70d9e011c6728aa10086301416f81c907fe0fcc0f485a4839302ec01380250126) (ReplayFast.packedGroup 6 0x16ec389872d0eea3e142d890768b7716ec2d7914486070c940fb856124de0c0a371c4250dc522562f98894900b19e444f47718c262012185c153061515b60fd84e90ada1552332c94508461dc484b877f0eda199439390ac928b0d3480f9303212e18143b687270e8a25044a28f1112991ec60fb87b094a73b5c74f829f068244d2526c5f7252508b61168a4b831a06c2523c54b0a86101a113c227046e09a2520cbbb042e35c251fc033231128f606c91cd07fa48ba51dc0e3077e107251cc46501da43ca51ac14f094d11a60b78468942300945084a2b8326072a514cd4318fa0aec69b495f8c121814303895e941f0a745074a279a9635341ee8bb2944b036c0424a178c0a3fca508c0230559137639a84dc941f0a6c49c4a0b868214c2501c1532516424a4fdc1c925220e0a4fac48d24fd073614e8321039927ce96a837113f525960fb92ac92c7471c0e483da925b17ac2f7892c92bb2f54182c305042a086c5e74305860a2f124a9c0af0ccd1bae3758e92924f086c27988b4924b185497249178c2a18aa3dfc037006a00c45e142e98c120ba23ddc7bb25f21efa48ac4552509232665e817318311fc6041807f094d1fae27983b121a909b61368fb50aa912ae29385b1095508267fb832b0412439a3f1c5e906464bfa342c34702a61a120d9c2a503651ee63f1872a8edf0a8c3f546bd817e02f4012807b038d004e1ea80128b57137c3b786508aef01e417e45338aee3462295cc990576372a289c3711fc64232235c5ef053a14ca159c5e51fb90ac615884c3056627aa229c55f22563f4a159c2b30562114425f89d913523f4c3978777206a0ad67d989e48567109c4e782b1884e12fc501895305620acc30389150b6e2492159c2b112a612fc483841f084e1144501895305623abc2f282b505663ecc49342b588a23ecc48b42b3883e280c810876d1d5e179422889530562157c35e8f230ca215ec331831f06763ecc3dc88c90fe2487445242b1940612fc2618a1708a2109c20f82b10566181c15a85b71f6627ca15acfb3141d0ace2f48eaf05663f7c3b9876d1d3e197c295875f05363ecc4b142b39f6627d2158ca0312a612fc21384530ba2107c50890350eda3a7c27885e91d5e1e9414d89c71eca11ac32f857112ca144c17084d305660ac415a8c988567322c1598dca88d740d43b68e9f1eca15642f4907f0f4a0a6c75787730e360c7c0b085ab0ae22594288838508d605ec0ba84d31a59254e5018427083e12fc50585ad0c12181c4a98fdf0eda1c9c7e7895c9423181c4e385b7133d282e2ef8a0308a212fc50589a11f66157c4e985e5206a41fc3b6833b1d3e197c2bd88db2156251c7bf89729417107c75785e50bbe114c2288a1114160ccc8458f231296488c7bf8a249423107c75785e520421db42e88a0b0abe3c8c328865f1eca0c7c2b88a11144a1fc428b8824944b3ecc4bb4a119efe0c944514a0b9f662692501c4c31406269a281c29d0a05280e25f84c3083e280c3978fcf13ad280e21384c30f0a273430386630cbe3d942b884c313ce0cec2e885df0986145c43a883f0639004616581b08013002400380050006004487c4a0181da46924c1c31b221a177415588848f2f0c8c3cb49698cea3f5a34cd1fd07ba1a6247bc4e90be61782417d0190b71209e6b285b8903316e433186650e5e42ba408d0871ed508ee0f1823a88bb052c22e91fe8ffb0d1486047f783da0b62298c6090b721cbc31d8423095614b42988f2125ce1dfa373c5f30c5919661dd83f31bb916e63fb87fd0cb2195c18f87851e7e1b9c33186650b72180c2b89339100b17c47b7914d0a2e18ac039c3c300e51ff601d87f78f0a1ddc3fe880510223d3433186650b5a148c32587f690231e1485948058f0a1cca233c48d08cd1ff63c287330f0a19943c287770a461ff485386628ffb1e1479f89688fef258478889568fdf184c7b786dd1be51cf619884c4811f023c05446dd83d23e9a25ec61d141501de4108077104e19ec01d8031006605a4501407780ee201425e87ef0abe1cf437f87750db91cf64c18ebf0fed1b762af84bf222e1ff225ec8090fde23dc37e86ff0e4e1dd4842407780ee206401a87ef1402209c25e908d09861ff225ec7ef0e7a1c9c7e984c1101101de3c488110dba209c03b882f0cea227a03bc0770ffa15cc25e88090d7a1fba03bc48f142200dc01980768dbb289440487ef0dba12fc3fe4a258fde23dc78a8fd2944718443174a2183de0bf2508d1390e2113f627e9026941b046c7a28eda941703ec91b4a058bd241ba501c167174d1b762f386dd0de64c5a500c035006e068236ec03700661b724fdd12f1d65260e0188037249d23de01880370abe42e2477c96b064623fa474c1ef04ad230635180168027004c812445b8026116a45ec0132455227e0099162912b004c7c941af802606ba442c01321012206009915090f3004c938486b80263cba42bc0131c21210e0098f8c907f004c818483180263cb2218c013086120a60098fc29047004c7db481b80262be23a6c0130e99204e0098f428857004c215480b80263c9a3b4c0130ed1201e0098ef8805f004c0174085802602123ffc58124ed1d6600985d905560aa40ff90808d270814323923104fa09d404a859b0eb217743494757849a3f643ab47f1802640ba3f5c32b05b1)) (q (ReplayFast.packedGroup 6 0x23243894bcd9dfe0ccc1704bc59d7e131255ccab915b12f0e9768dae972f356c0b88e668eb317743ac400d819e00323abc3e50ead291e8288b9686170d041854009819600223b8c5670ee110265238408823b04ac08e4545826615125dec3bf06f500460f780109777156c9304281806a0a02172c08105c92ede01992b28477035411d4b5d96ba2adc0b88ad69767085c69b4ba7987a2fdc0bd8c0a95732d7c0b88ab8867b181479541098212026c19e4aeb86221552204c54b0a8610220eecaeb03b92e866858d1b0a0e33925cfc5f50c590bd61d382f48017033c0054b9d827204b46774b999732034c0688e269733360c06a8da085172fa40458b9e85130a2c1448084972f383c0e782a505b12e3e6d78d6902da34723bed0df0efa02a232dc5f10cb52e1e13688ce94b7296c6d64b85819a033c7144b319662360a5c0d25d1b1d2df642b8eee880f07248f084069543292c27d8554949f277c4d789d10f9626f2504c5c70bba176c414421d843a293a44fc89f1411234e5508b7d02de234a5becc1502da30025a9cb53197230540bf8d4c96a72df45a98c0096fb05f40bc8cfa85a718b407d82d296e722cc193890896df099475a4b6d81c201c25b5cb6b1a6233540bd8d9a96d72dac6aa817519812dae0b8900e950f0fec5434b69847a406a5b3cc2715fb2bf40b7816d17fd2d9606d807096a705ec6254b4f8592406a592cb251aa605b46804b499b2633340bd8d2896830f0c25342d79ece12ea0d9cefd03660b5a080c5dd0bb6040259fc1fd0ed12cf68d99176959701bc03584a695272a4c5654b3b9db24a1a59cc4bb09892cde1e0923a96670f442624b3199d605b469f4b2987ea110a11bc2371f812bd601380b9088507760ee8af51b72077c7044b2582e205d465f4a47a2ae291a124c53b0a9a0922591c22904721552590cee9220d2c7e29d854d048d2c761de839e847b08ac11e4b1783f640ca52bc33f14ad2c562c78276962700940498c66847f23b419388a2837b08fc0de491d82662472579d21721fe2bca584c1eb14552a6654c8b08961b05b46a54b0b961605c40b68ce8961734f40ba8cae83bb2bd40ee4a9981a22a62584ca9901aa03345de4ae1806600d40188ba094b7359c0b68d1a94674dd494088b4901700041208a3316362ca44938ae08887296c22141018202202a583c4ed1f752bfe0bd8d2295c701145714afd982605cc65b4ae9881210141e7839c952b0114574489f81a22a52221c443113e30240bf8caa9413282454a4af982da05d46a84a0981aa282257ac1e303b607845758dc683bb2bac0ee4af389de1782575c1d11862299a0eec1dd03ca3702085c1dd0576042a574c049008e338a571c04700862fd255ac04515692b3e5678d4095a32b4469e817f195d2b4e6208d4102f233b2568c17d02f233a2567cd8502da33b2560c4d91c552a762fb862a948b2a745224ab580862fca558c033230d2abe2e9862e954b357c6d2816f18b92a866948c2902f2333254fccbb02ea353a50fca1f1bc528960258a24943f0ed450f4a9d953a05bc0b68be6953b31ac0bc8bea94b7227c52d817702ea2fc254dc5f705f218c254cca990196034c5e64a99976e033c6c04a97952e2a640b9816d18352a66660816f180d2a5e6988c2f02f23352473c50711cd2a5686e8c1f187d2a0e1e5906c94ff078408545178b16145a53ecd9b1aaa05bc62845d78266175a522cbe918f205cc6344a09818e30a2469c173197121a65158ee91ddd201e01981e301a204cc5044641809e190208ec0ed0239190642b802f03163bba2ebc1370256333a2a2c12d027631ca29ec4f30a23085c45a409d8432027222bc26f1c1d048e22b8122849705048fb410b826a092c08542f3826a0bcc08543b98a220ee45c284d9171a14f48298aa08a230ee42888b8509b22e3423a8aa10a7b05b455c43b987722b62288c51107722e64322864115b22e145bc8049074e18a459b8139172e079426280d30872116453e891d157114461dc8ad9170a13645c643b98bae17342a785450b8a2e144698a83087229fc29e83a31fb60ee42018f9b0a2201245c68b9702be056c55c8a4514fa03bc06781370d1a077c0ec8af31dd22c4a29ec54511a629fc29e85cd0a9e15142e280e50c620534403874d0db20134025805108123e6c5ce8b8d172e2a84283846510d129fe0a78a7e9517053c8ff4a7f9efa29fa541c6450c821312469ca7f11a63df253fc5450a7b14f42d248d38bae17340a0814f0909233646689370696234a466c341068a233253cc3ad241929de321864509a51a661d6835f0d3129d6118924c94e7224412b4a6794ce29cc0f181d51bd129ce5338ddb03b23822533c1d703ca07846f04a639bd6075470541e984c607a40e34a61884228363038a0c8fb30aac3ec482f884620ba52fc61b090d29766118d2302f2331a52dccb51a4a05cc6084a578692234244fc89f02fa05c40bd8bf2913f110c0b7816d17f911a6389846902da3012389cd2d08d230b2336ceeb030e053c317446d913e1c4c0a686750c2217c432081870986057c0b080d90cb614e429d853f0a8219b404b862b00d201ec76c8da308da11bc1b6885705f9227e26186750c22227a4a2cc4107ce389244fc5f102c23b74762400d875a0032389c6750be2184431645bb8ac207d431c83cd0afa) (ReplayFast.packedGroup 6 0x171c19885dd093a127c24686b9045e2d94414847306ae2d72117c0a309d60c7c6128713105d01c624f80190a9612847698be908e6131c0b085430a76087470285a51d6a0a3c512401980e2130403887d1045e0cbc24e8289137a127414480710fa21854217822f0f5e127c00c864504b2277c15ac8b31212268c36789da84b300e40f68b4e845f127c2508019051212741178259137908be18f828d045e0a4c3d18039110e1f7c4458cd910fd096614480710c2a0ce42fb9203053209644ba88b317d63db2038c07106620a2424e89bd0512205c00c849f09420a2424e831f05260ad433c8fd713be22cc2b08a4e856b0a244e8848d051227a418f8a151436231421185e71fda1dcc379844506de3ecc50c837113f1096614489de80e3096423980710c2a19ec00c849f0be22d9450e407184b20a2400c84a1093a185424f831f056a19e47d484cd067601c444387df10e2215442487990a521f2a038c6791f520a4c19c85f700e20a441a942b58512096423787c9063e1cd44f0427f9eee2dc212cc2890c2a34ec00c827f093e0ad42f8867b0ace2d9436e81610f2201c45d3829104b21b9c2024259863e1cd44c98a1513fe09644754791809a012c23447359846274215ac289093a26f41448d3b063e2ff44f0428985120cc415a42898e6a127415a8bc50f22191c00c84b70512188c2ca859b15d6368a144c735093a2f143c884730032185450e804b01b63ad45b782888f230ad430a849f0e922fa4418853f0a8e480c31193148e7b0aac18888848e6b0ad424e873c8dcf11d423446dd8942185436e857f0f221f9c8a644b38822234a15ac2b50c2a19e47d48019094234ec7be84731fae2dbc54b42b5856a0cdc15a84c109660ad400c8615093e17c433d8567093a0c7c19a81690fde1b9c9428fcd0f7e1cd4417ca1713751cd6246849d0d721c4c458880d13aa274c483821f868e087a389c347104e20ba35cc96f183e25ca259c2b50c2a127c24e848d0cf60c7c19a89c50dce12cc45c891113b226a40fb829d02a647ca259c98d12fe3dac4cb43e387963aa215ac0190942127c18f82b507c60a3435c43e3856a127418f848d07c61cd415a831f0966425c3b68e9f058213d684f893089670ce430a83e30c8a10bc5268039093a0c7c43a897b116e278c0fb84e30aba2f144d384f513690f8e24e83e3184e26ea1f1c49d09660c7c84b876d05820c7c1f144b3863e1c4c50384b313111c4e4bd89d710ea1c4a15ac2b513e11cc6147829101091ae61178293007220b43ef879f19b2207a1f1c97b12e6301c80f896d0c0a3c444bc429385260a54042401980320cc41f1849d0b0219e435c401987c6006439847d1899234ea398c3e30b0219e42d18d3b0cf218543218569067217dc6d182c30c590f8e1f184c10e620f8c24e848d0fa226f430a842f0f5e2f144e189ab12062fdc4ce47d18e6212744de83e30e6227c4246831f093a1cd64b782c10e6a3afc4d58eb1133916ae2af84110b551cc61f184c10e62127418f89e113be179c4d18bc50abe26bc326876d1d3e41c44a44731856a0f8c21784a1093a185424f831f091a2f1439887d1212e2fd43b6840f1d3e140484f8f6517d211bc3e4894c8fa31ebc48789a7136a191419788b713e6278c2f98fb311ee2d3c9709255061a01ec0b08af48e631cc484b87750eda1ddc3838e9f05821a044b6903b12d51cc64bd89b5134e104426d82c10e69140629f85470b490ad624e831f13d6179c5e289a9136e157c208864d0eea1bfc3e882b525a10f8e24e83e30a021cc4198849d13760c7c24e89c3182626ac78889c118122672398c3e3066212741f185010e620c7c4eb90970eda3a7c60ad09f128d1cc624e83e30a020c7c3328c150e623c444f3833d134d30563a2872f0f0a41c44a74501938a0c7c1988c14856b0dbc15a43e3893a0f8c2808c29184a159c33d8f6f063e285e4b78a17138130a624e89bb093a309e4b786851385308e4ba89dd142f15cc50b450187c614046118c258ace19ec7b7897313aa0d1c79f877f1d6e0cd419b8907225222c2611c3e30a02127430a849f0cf6123419b86e72542307e4b58f6b12ed27a618f866513bd140618f89e912e614044eb49e9863e199443a8827134d1cc633289b487c712744e2849d0c2a127c60f85670cf60f8c7e289b687c719ec2b38f6f063e25f44f089d913d2491c3988f77214623942c291ed07c6279260fc31f182b27ac369c9d90da626a2255c6510956193a609c9bb180e270a608c58324a6100a605c63b0c0a40047b2433d8ae60cf2604cf231ec91d5617c808487c727144d483710ab6139431f857508221d541f181f9188623921f1c9a90c7e271445c86e703ee0f8c4f24c079e663b1c3274bfd93be25d42f392ff12912fde2f4901497eb3f5484b46e7833e17cc2b28b4f23921b9a5f9c55911692d3e01c85f31f662d3c8144abb89b62aec39a85b10b5a408210fc21f1e7d2aee97d84da95472b6c55d816d1545097e7b3825e97d746dc4f04b6580962d9250eca1d152d0a26250849f00e20a242e585f726892fa621784ba97ab05c4737425d84ba099c2aa4ba78c2a01ca568c32f06b123264648ad102f605f46034ad1983605fc66048c998a2340c0bc8d54871b2b445d3435f86be0e941c6482f934226a44ce896b0e27054c417446988d2))))) (q (q (q (ReplayFast.packedGroup 6 0xb2c8b0835704ea026c5738b611606011c3f5400f981a000401b836f06560404554806f009a0104027805100d20bdc41c8fad074a1074007806507ca435456f83f7087504062a1854d0bba0c743348101087e0b34041835b1c0a09da080c5cf0baa03249b48a0881433b340f884e909de219c5c880a102d6433c33d85dd1dde464c2a6831b21c20adc08081431de104062ee8eef0a9a0c6c54281008143219c5c88b8b1d9a07c4000836f0cae05a461080a1009a050c166867901460d5c09f809b0e620f1423d8124859b0cac39c40a1a66a10fc7d682cd157e000401b805b15122a8c3438b1915b602841078339055e1fac86a8aef14ca2a9c3f08bb6814300048cd80a1156530868dd8a2c95b707c42a685dd065e0c74865821c95ab00041b7853b09de07bc7cb4867981a0004274898c8383153429d8aa9038120e600084e9107221441b88866874b0e940004a8f8a9a177418d86db21c22b1c555816d151d2b162ee8eef0a9a14ec12190e0950b1f7c3d683231059217e42f8a8494b301240218a58957f46848d64a51818e2942546cabf158e28b44938ada950b2b540988a849513011c0228a88846308c489b4281842e0a022d3c5a7158a04bc54245a7825a04e454643fb87f6160c1fa8c910b4d306e73484d91cd92cfe53b8c2094c7159477f41d783ae298a0bbcb3f02ee05c460d4c2189a63d5c26b4bf98b0615541f685a685130a245fc8c2102f233125fcc16f02da2fe2634c6470bfe166c2aa4b7587da0a3a57fcb7518d22bfc6634c6b804a006c0118201110908de2ca823697df172c5f7917c981f32cc0b98c0e98d305d40b88cb296eb3624678816d1a890e961d283af16e9319e89f811e98c33c7c7f481b1005a0dea62ec2bb0501315e6228cf102f23512629cec9036d313605b8442985716042c184d48b87170c615456d8ada456a61dc4310639093e1278c3a8e1f0ecc3878c4c987b18542f8865b003218ba609c5831c32169a2ebc615093a30f2129c427090d093e127825284a337b47068251188915162a285d6890b170c2e484848baf175c609813118d531466298c511d1e0ec473a4c5387660eb41da8e7c98a30ebc1db8e78986700cc01b8c9e97f7128424f80848e8b01140218bfa84a7094c619460d8c1a1d12627c1eb1e1931361d9849887b7471c78483da9877456461d457780f615da09bc13718dd1ee60a884a6892f182c24b44dda04213723b8c67b0afe1dc23a2c7b90e8909fe1a2827f259930c661889ea8f4310943d04c3f8aca16824dcc425084626e261ec5f50c6130c6471834b129d30be2af88a8981713946054c298bee23ea2c4c5f718510e462c4839124d130ae2e884608387070c91e49fba47e27ea614c7550c5d309e2f385e9120530962c4923c9847058c3194c1f8072300c31945ff840a17fa4fcc585051a48a23fec7fd1d7227e2295c52b1c69305e29f85470b412a7e2e485d10c5914462888e0c8b9b173454f8d96982715142eb8c8283af075c0f08de2981b171c2ed934f0001302608a811705f92e8e01980311745300e0f781b0969331ac0bd8c7895d72bac5a44bfd939a25c4191890491d723ac4e14a25944a34ac6ca817b199d2fce5f98bfd19fa05e46264bfd82f605f46014be597ca2dc40bd8c048adb15b40fd8c6097ef078436446eb8dd636ba288c6611b9214445e94bf5831a4cca50bca1717ea36525eacbd51b5d2fd650b8d2b02fa30aa225c44b1ad12fce60b8d4f02fe32ea2cecfb50b3a165c6484be99b4e05c4735444b889638ba5f2c17d16e1112e5f28ca91cba390c33b90bb08952f16022804318052e9e0738eea970701240218c5696f717d47ed45cd953e17325b8cc4f1aa205e467f4b659cd634540bd8d6096bb04c409b8c7095f309741ac440ba44e009c205452f95f205c42974af99aa205dc60c4a9f953e2be465e4b4f8a8215242d24a7594ea08c401286f0967f34c4617817d1b352c8e30f862515eb050c8884aeb95d605c40b68cfa95d735340ba8cb8956f497c07c9154953f05c40b68cfe949f05bc0b68bfa8f2319141e88b3f0f21290e0708b23011d289682d8a9e942f285c6a78a1d82de313250bc17102ee305a50acc4f19fe05cc6cb4a078c12179483f49f78ab227da3b5c3830702020c3b544f39cf63a542798dd693ff079488445cd9a5a05ec66845c58b8a173431849f9868a3b5237dc3ab1d010fde37d83f69243179c2f285e9124127c64af907e93d30efc1dd836c932f15845f949938a8209da4c6c9db137a0dc44d145038c7e140a4bfc9071fa623fa475c8ad064a25ba0d4c1a900710c0e75b867f06051d5617d875491a7499c16c40e38b26038a462c035113b010c3f5c1df0fd507f60fe802e90ab19147ac40e38b32038c04748499e664522417c907064e22c2414c48f0d55205e7e9872f0b711f2e4ef8975064624223d1cc2d02fe33423ccc0dd0d850a3e2c9828e8f2315a47a347358a7e151c2d34713a2663ba2373c1e303b607546da46dd8576085c44e46b98b0248a2147c5990aa90a266588c0d02e6348212cc0d101962f3a117c3c31c0901c600083b1074a2dea030c00114862b5c53d8ab717060f740304019803201c4025804d02c20872038c071098201c400c85430a76195c117849f12d24c52117c16702c201c432b81690032176c30a84e90baa) (q (ReplayFast.packedGroup 6 0x10a600088ce882f000421440fb800203ea204c0011af50fde0008554878b00042f043a58c2a16221a4c34912a10e262fb82a318750d8e2a085490b410cb60938125004601e405c42f78b0a4b1a178c8db0696251a16dc027005a0f543b442cd80660a0a15dc5650b4902762b481ff01390ade2f485e512150a866938d2907ba2ec214bcbab199a0f74665427f996e0f745d4425f935241344f242499d6a000406d825e848f02e42344245806a3722117c001054645543da4225869a253a10eca9716de2daa0f3c1e70a5e34b40be8c2c83cf14bc6cb41dd8b962aba0e9c34d1195070e1a3896e80bb0eb402e4177867605da0e0c57b04fd019624f8064836f15a43ac419d81220d8a0c4c58b038504fe1128bf4821f17ac5dd410d874e111a064c5850d25028e5898ff4814300cc53c4035806a1faa04ec647130502262b087b080e70ea451c4065890a245a030c5eb0a2501761ee80cf23fa1c3420b405b842a1f5201bc0e90786210a007c32505e1000600780012246016a000c03726de003c02d814f1efa003c0af815b0a9a1774274853b09de091c02e8efd036e000408690e080bb153429d82470c522b54087405b80b646a2000c5dd1dfa2c04000836f163629b45728a3726b21b74596405b801e05347be800f02be00dc0ad854d0bba14ec1238ad51dde15dc775403782c2003e007804d00960872007c00f0112052c039806500c217740b2803705b21ea40f6936510461f9c06d8bfb08b6457c02e800106de463403285190a9a01842ee831b00ca01cc04e8679051a4b2c0c480a2806f018401d8089001e116436d8065013a05942cf806500e61ef454490e91f5a169c02d8061027e2c042a685dd0636000401b836f231a1a2c34a90e100022d0c51b832d1555022604e80650b3e01cc030810d001e00041b7918d00e6019403080c90872471c25184a526de13ac27690a900ba0b6c8d985dd05ba0a4c39890e1158e29b40ce808901422ac2064c0650bba0184000807305b603220c4c09b152502762e785c70c5a01ce039800f00c218a48c081650492043a039c06100ca13a427785dd00e63bbc867809c80e70194039800e821f00042748b4b173629244938af680e7054435f4071962a0d4a032c0610076003c03284eb09da00041b7810f08b2471c85480710b8e18a403085dd1dfa077421c84e909de01cc0db81b51942079c1078b1f0d2e19e40518189014a00bc0759195000200dc04480a125ae0a1c5344189921e242c48284bf0bca45244834073801e019431480610bba043c22c8efd1d9a103c246854d0a7646cc1218679014601cc48784bf26de229455d8906821f018401d85dd001e3b342e785db0b8e13147d891d9045e0872086c56f0002177427484ef1dfa06dc8d984c322ed032677e84e916790276030816a80e713a448489df13b63ebc45940658a76150c2d1406182ce173c2e3806500c201cc2cf862c80e701cc27584ed001e0064854806509d213bc04e8bcd15f61a5c06487f1087204340db82af172a2b5c5938b77100e29ea086c071041e000401b8ad7164e02848b840c980020dbc2e785db0baa13a427785c709c22bca04ec10d0cae003c030807300320194064843915e22c9c59a809d14f501ce086800f00c2006433c8169078608bc0878072821b173c2e380650c5903260b483c30a96176c039822f167101862e785c700ca18b433c80651d9a173c2e3862d001e006432b854b0bb6028c0b4810d00c20324087c4bf09a504362ee82db05ba153418e8339041e4d0c146809b14de2c0c5738aad03122cba064c7f109ae1024865826515a1018625d84c508720182050c133027229aa039c5cf0baa129c56581451411019600782a10c52173c27584ed0b8e02841e1843f00321ee47d690a90872256c038816900ca01cc026805b01922b72032cfad00020dbc2a684e90a7601941228a3301932a0448e8abc8143003c150862909d613b400c90a912b605a421f8fad000200dc56e8b8915022af4524813314f1027615d8a7e801f003c8d4405d94b2146434b400f801e059c01d809d001e02840b2918102ce09247b884e90b3e202c02e854d0bba0c6c870409d801e02840b38165230209247b884e90b3e202c02e891b00ca13ac27782af021a4584882885f000200dc27784ed01922a240e983a50d0e087458c8eed009600bc043809d145e0a5c518410192ea22cc19289de814302840079181000213a40878c2102ce464c124813f22fe249c080410f800213a408784c31319043e00791810142059c087813f849200042748a8c821f028400781672302092400084e9021e045c4c6410f8a9a177418d800106de14845478b4526b22d0c21c872082032bbc26c8aec81430594007405d800213a451b8ae50a7a2d1a007c00f0076003c2e785c70cae18aa007c0a1181a003c0b584c5071217742e385db0b9e3ec40508f710cf20174044916b14a22b0a02ec0a30a9a177418d800106de173c2a185db0baa13a427584ef0b8e04040f78af3055e45841ab805d04ea026c8bc8b6116062d645568a6f021e011c5db4101957e000401b854d0a76090c56290df15ca295444e8b46801f02841c4816901422afc7b8806502d230342e785db0bba171c2628fb10cf2003a032c08915860334516400f8146000401b85430a9a13ac277800f0382) (ReplayFast.packedGroup 6 0x6ac04c83230b8212fc4b745c1950a0264191850f26be1f2c4b688ef100a1f444bb92f117f9143e04c83230a1e17a44b688ef0b4e1f2a1f5c579015e0faa2d3cfdf0eea1db43bb87071d3e1a0481d450f87a2026419190e10c8a13ac28788d087c307ec146920721de3e1a04cd0e1121e23d408589070c8a02641e884eb118e0f8496c850f897e309c477920b1fbd0f8604c810b120e06ae2658d3a81331f2c47f890108220f2404c89110216241c322890f0c7223d43d690e1100a1f4448589052022240c2fa83e1118e07e40d543e18cf21dec2c08569063e481c4fc87ef014e169a04cc9010216241c322890f21c20c7c32e85790f9628dc46384eb240e23bc1e380990abe10441f086fd0dfe3a7c3ba865f0b5a3f7a085c8f502a6243c28789010b8210e434e8685120a24443218619099a24942fa88cf04063fec8f391051a8634dc0858c7c8a1f143c48745c1921e23d461389030d3e4b642e088ec8d3f19e44878c271fae1a7c482469d921e1a7448585e50d3f3f7447f469da1c2243c25488f511de25fc1e58fdd0e5a16bc37f869d1b760dbc7d9469d8abe1eb42078583100a4b6437792bb051a231a287c50f11fd1a6e2fa84590c5519de58e862a8a874b54485447d88460f2c38a447782a6420c7c0896487e3306c6cd43ad9f02420a06fc0df030d0e6667a816d1b15057688285cc825b44140b54103945e11dc8294017857a005a058c1031b0a04b40588ad301b2051c0c3412d820636140588ad319da35040bd8e1f09ce382c7178c93025a2f440ae876521a6386c712826f1402378c34e82e70d5241f48fc8e2c825b040c6c281611926040c6c280b115a633b42738e0b1c36280434e86a30d5204b408e8463020636140588ced1a8238bc56980d923f2061c716808120fa28f4712412d820636140588ad319da35040bd8e1f09ce382c71782e71bc609bc8ee8e0f1c522e146e1812d22050dfe0a286270a41060e0a48a20816335040a0824b111201f48908e290732056c6498b2b0c02095c70581351882037c5e880c1006603bc0c180b1049a058470d91a50d3e38c46338a1e8307056c6498b2b0c02095c70581350d361a841bf818287330f944a28e2f071e11ec1cc437f9656499433b82bd1c16150c6e1418382c2386a099c3f1202d040e0c08103159d04b61d983a7075a38b47128e2107fa11bc80b41039c5e3504526837f08f6389423181331ff623dc524816f188238b41d48049020604b40c184d908fa2472096ce2d075203bc081812d092a229c23ed2dd08fa38a247bce0b03ca38c2453c0d30066229a23ec3f507030efc6ee437f824e04ce5268e2d0056008c07580f71a8205bc0b88c411c3e04cc1bf83f507fa38a471284d900920e0489e8125192638b40408079016e09bc0eb91d508720dec96e43819c5a0ecc07b8c9301d600ac595846308fa1254101843925ba17cc1c0437f9a8205bc62080f7192603fc07e80eb004600ac5268e2d165602e403e807901ba38a426c83b3024a118c23e849508724b7447b837e949b14d471741338182034c05c83f51c5104b6096813319da29268828c929487434c7da84eb21bd1bd637a8c049473136471f4a37922223b47a4877f0cfe23fc7ef8703897e309a287c90925ea1c0c79a89110f5a1c7446388050cf21b84485850f11e919361ad87ff04ed08c62af89210c9900f601e8bed08821aaa070c0e1046128ce00c906494634584318458b8b22162c78445478a8e12dc7f34a2f84062dfa241c04d090528b67fd92669417080c0934a0986b63ab21f5c3eb0e0e3efa501c3370075263630a852e9307059c16e495b8be6185479d846f0c55254e49f803b066a0cc426184c111fe25ac4ce8a0b1341246e1a5860923e9245e1a3879786460b043cb876d0efe3aea3c8d0330f2202fa474d14b14a64c92467c6150bea109c1e248a583ee0a741908a02913b0b1c2ea48858fbe20b4192878e83fb08040fe486792e60c94458485f8ac230ba42ad31912f9210e60b925a90732f546b4482383be3732405c58315d1201e81388f68fd70c8c48347e18ad210222d3c353063e22942b4828d09d6169c59086908fab204c988802e8f87050c8f847bd89d63ed47c444fd89fa23da3d8c32b0f6918be258862e8f5f3b842904791812a0fda0d2c039183e18cc0d2816318c11d6608d894e8e7b0d3c4a944478bfe111a1fdc1531dc5000600083fa8e430004635470d80022dd236ec001167d08de00082368db70004634469780022fe2349c00115e91a1e0008a428caf00043c845e180022be22cec0010b3917760008b22851f000414745db800221522eac00122a9173e0008ab681c7000407145c780021cf212ec00104b9169e0008b868b470004543458980022da22b7c00115410b4e00082d28aab000488841bd800206f211ec001047915360008a4c82470004091454b800229ca136c00104d9089e00082268a870004474408f8002023a25ec0010979095e000825689630004258450d8002143229ec0010f8508ce00082328a77000462f452f8002480a172c00105c9148600092e08a330004971451380022212277c0011ea513b6000924289d7000490c44e980023d2a270c0010f5d0fbe00083ee84d30004134449f80024892168c00105a1111e0009152887f00048b4443b80024282101c0010405))) (q (q (ReplayFast.packedGroup 6 0x6e00d85ee83fb006c0fe447d80361f5204ec01b01390b6e00d82da806f006c01b43a580360e92235c01b17f510c600d8f028857006c3aa440d8036171a1f1c01b0e610a4e00d8292878f006c5b6438980362df21a5c01b11290cde00d88bc836f006c0db433580361e52174c01b0fcd004e00d801285c7006c40241af803606ba159c01b0a250a1e00d8880820b006c082427d803621e2106c01b10d505fe00d883e818f006c418409b803610c2042c01b103501be00d874c80db006c409406b803610aa028c01b0ed100be00d802e809f006c042404d80360e22025cac11c4d010651c8e3c804339ac26c8e66803f05fc65e401b8036130c00d80210cba13043e3804105fe0d04025801f14060f8a025c021003613043e380410682159c324806b00da00ec33d831f066a0bf461e82e3104e1ecc23588628083008400d87c710061f7c020833106760d2c922879e8083008426087f5104e203a01eced10cbd006e416801f00361eb441285e90fea1f1c010834d1de5007e02887c8803701bc00d801f00420cec241809a803f007c2b8801b00de008401e882d0fbe1f1c04486090f1e3c843bf867f0b2e0ccc025401f803601bc010882d0f8e0834412801f1e7e0ccc3bf867f0082012e892881f0dbe1fd2020c021041a209432e803d009e012c2cf804106ae09f2020c7c7009e0d546fc879e80371f1c03780210cba006c0fd83550136083c2a4804f0082012c02686090f121e7c3ef857b1e920a7c3c18781041a1b147ba86d7104a14240df853307563c7461a8ce105d2031c0f1812f050d0836028804f20e9006e00d87c700de008400fc8850f1e1f7c6db88248037006c00f806f0a2e0832037c02105463fe47fb820500de12fc416878f0f3e200c2b091170eda3a7c7a487c680df422419d8021105a203c80687f4804320d433c802080d3156c23e4021807a01a40378835083a01440258fd7081a00842628acb0d050086010803d09860144025840d1fae103c30885f5210e01ac034806d00de0cdc15984db0e6e3cc433f848b1fa60f1c43d448b908a40d442042b3910e21c441e82b310fd0cde436886510c64b3c4cf402180a2012c206856500420cdc22a8fb2866f184479e40218042131201ec03d00d601a4025804d030e2a5a010c5fb003e008476e85f9066e48b21e3d03510e500f601e83c70c921a4424b86c109160cec02887c90042012c026806f097e0dec7d9869d096e4b0426b878b091a1a7c42784b3108d1a7e40185e70fea3bcc80a884a8d3b222c44189bd13ee179c7a04691807a19a424bc06b00d2061c025804d0885122e26987790989120e027804b0b0a09f21f1c861106e216c3f2879307c6214a1e3c03d00a2012c33d88870cf21f2444b88931eca1e0c3bf87071e620f1c42e877910da21143ad8fd3109a21ec1e892c0878f225c02887c91126221c1e3886d087201443e488931eca1e0c37f85730c0a0084037884506f63cac7d9887b111a131c96a884c878f3d943c0871b0ae60144025848f092e213496083c707a2402443d42e392a6211201ec6790cf61a4401e82e3090621240258051009a1bd4212888b1f0a1cb439786ff0eee40d42458439108e157c20892d126520dd4741448b9116118c0358051009601bc253882910c1120e33d803d05c61a44245888b10de120c2469329108d122e33d803d05c61a442458f35133d122e01e867b0d220b8c028804f1e6618547e4848b083e3abc30486050fa50b8e34882e310ba225c76786090fad0b8e34882e30ef221b2171d2eb112d00f633d82e310f612fc348803d10b90b8e171869d0ef21d24429469d85c61a744de84bf10e11a76348804b00a2013434e84bf10fa218c41d86f51fa210443c28e830d021194758469d80d60144025804d00de214425386ab0dea20dc2328fe485c71a440358051009601bc21c85e70d5200f443e82e310c6129c41442e380a2013c24186150c52122c7e4869d083e21dc605869f0f9e37fc1718e3a807b10e4010806f06f61d24037806b0872129c028804b009a00f435cc15b08d11aa6348888b10e21d244328fd10efe19fc802883c8d3f013c0258507186e0f9c700469d80a2012c7458c6307ce3a4228bc6130a2d1a460258051080a1fea341c6110cea42d232bc299053630a41e246378392471a2f7c5f710ae0f1229bcfeb1285069e19981a71e22291a1d0c60f0f410b664c182d884db014416d83a0813302643e540af8af649ca04cc09921c215a418f86450bde02bc0fd87bd0b0a481c146824304da28ec348850f9f660b82057c0990bde143c41685c1044644844d389b50c7e238c7ec81f9068615f4057871d0a6e1c1c4f18783100a238c2be936106b249cc79f875708862ff44f3847b226517be287882d121e43842b485c10c8a0f44390865709d6132c471936106b218dc2f740998a1e43842e089a70d3a26d420880990b0215a4322869f11c61e440fc80af0e3a0d0c62d8c4b0e1619a4341905d0d711a7e33c89f88d3b06ac04cd0e10a1e170432293610d3a0f4404c84eb0c6e238c1ac85ef8af6143c2e0829d0c7e3afc5fe84bf0c0e49cc4e187fd0f0217bc210848f0e361d7c3cd8ac916762d5a34ec50f26c226d4870869d10ea10441e4864506ae399c25b84eb07d6238a34ec50f134d18660a682fc8b8325ec287c50f26be) (ReplayFast.packedGroup 6 0x35240bc817b189239447be84e704de02c471b8df103ae0354173868d020e0bcc1d180850d45034e05081571cae00345c0800d19ee03cc64d8d8f01a60934076812b020e1a8c0ba86cd1ca2099413780b11be2075414240a1801a33dc05080eb81d6363a050c14f0872055c72b800d19ee03cc64d80ed025600cc022815f1a922f5c0bc817b019e39746248e510cae3df42738e55016238dc1d381e10cde3d7c0508dcd0d5a118c22b811c810b003467b80f3193604ac01980451c6e194c04280b101aa07847af83b51cbd055e1e18d49001a33dc0bc82291cb904f64118e5e81e7056c07941338266394a079cd8f1a9200340b68cf681d705b46a4400d801a3972065c0cb1b1d034680b8ea50ea2457461240cb819603445eb400d8a6a0032050c0cf01421a3472984391515003600680eb01e62f5c06785171cad03ae0758bd701e7057c00640eb82fa38dc72d813d1a9200340a080f31caa11ec0ab838f22be00ac0758c9b21ea395c0ef800b07ba394c33b86830d19077e21c9201251d03ce6a4803102fa38dc72d813d00920ea40ef80f31ebe1a2434a86a30dda466c10782210872441464d928f23a649946e682af0ed6456c72f84f11be2141c28e422182fa38dc72d813d075200c402481df1ebe1a8c6a4800d21ee19220efc68302fb00340ef817d1ca1077e300854a82fb077c624817d1a91077e125800c818b394c9478698801b077c8af8d8f001a14d47dc8d4902de31248b5816a801b077c89e82391caa077c6c780c51c6e04e41af8e5b02ae0dd41fe91c5081643bc8af8e53251e395c5eb822100ae00321bac2391caa0d7c72d81571b1e077c06287b722be08821afc2391caa35241de81df1b1e05bc8e885c1189108e629a81df22be396c1d48d8f0092077c062913d0443326c0198d8f1cb604ec3418f0683bf077c239863283bf35240ef8b4d0962441464d84731cb611ec72a83a90092363c09d8463018a03bc24a8439251e17dc24c87230be6397c3b582211b99077e5a684b10bee04b48828c9b08e6396c23d8e55075201246c780c51f72397c6a480ef03be02c40f192d71ff610e4947802b1779077e72f8c9b0c1629d494781df1b99031606980cb018a395c5eb916b189108a67028c4882af0ecc1d790f51cad030e7298375008a397c729846502620eac37b82291c360eac018835f02ae1414283851b07ca37c485b91c301863122114c3ab006203340f190b681a32d3406980d1018a395c70d8c4921be08a411c849e88af0b9c22b8df08d0738dc0f28e5e8cef01243db91c51ca919be64d81991c6e194c88188c08caf0ef42378a348c93056c64d42cf859e402a1d7c3a9075e39541b08e528017002c87b408583da0212306c1e301a21a92305c1f1077e03a49b345ed993a31f40bd8c74822304ac0198045075204422e0c02b239916b62fa84b11dcd165e9858e448893025425d42bd89c20d5a01ec03d0b5a4052044c34701110986130923c84630a340fd929e802b18f400a4069938a165c0348a0313d501a64d4806908463a641b885ed09e21cb4395872f0e821bcc3bb908d08920af411845978b2e26a2087c2df0e861c0438b810e8b2f271403488b90b1f066c898440f865e487a034c923123224ac034848d091e24a430a9043125e17c433d862a80d32464495805f123e13c44968069081e410c49785670b0619ec2d0442d885a0aac1e2439f8cf20e7c7eb89710b1e3f9c1cf84cb12e6165c1cf858f0c2219bc19d8fe70c1a182c24685c1094a128c1f185a90c5a4cbc1fa91f11629182e212838b144625e4177860b1262046c47a829b05d61d2c36a460d8c2218ac1cf8611091a170425284a307c616a431685f9883610aa2e0c42505c6163c7f3839f0996192482a874b0e31165e2f185f11fba25ea1cfc58f0b2e3d541cf8979031218443378fe70db21f2413085a904460eec02784bf0a26129c2bb86328b2f0e7c4bc81890b1e3f9c308864309a2256c2cb85c10ee226144c58991132a017c4c445c192b6109c2fa8ee7093a12c452f81c90d36471a2cbc4d112b6165c21385f51dce12742588a5f039230248e3439f8b1e3f9c1cf85c109a20ca42cb45c192f617041cf89730c220b8c2618977102225ba1cfc39f0b1e17e22e0c39f0b1e17042fccf5512e117062fa85f10bee172427286110c86165c49e89851312195c47d860d1315165e4b7904312e50e7e305839f0b2e17dc2f885f50be623e44c889bd131e283c21087a48b2f118c28286110c86282c33b896d070e343408d8938873f118c2c78fe70c22190c268839f12da17dc23184110bf218b43158223200e12fc253439f8b2e118c2c78fe709a214142e0896d08220e1c1cf8c4321fa0ce472a439f88c614141c38e87073e2c7461145f988c6141450586770bf1165e231858f0b2e3f9a2fccd131d0e0e1c2fc4649926e24d47b5893a8bf3046c49944458bd63f84222420184020f4c1fb45ef80de05aa257d091095e0f2c4ce41df83be24722e3c0fb02d516fe11191208b2f1304268457189a6135423d92c0808301046c34533882215e401e451782824482289c7c90c2617dc1c5862d08de1fc476c82fb08b514266d585bf068e417a26dc77b18860d4a259c5810fc1096612c8d83019a2efa24bc3b3076e3a12245c5490a8203742144123828a048a241c0fb24f9)) (q (ReplayFast.packedGroup 6 0x25a4486865b12020cc400a81f711e9125601d843d11fd11de38c871b1e621e0439d852d1e490c86501832088db11b41a1c43d068511b6260803b087a241c2618903091e23fc7b581a5834a242a1a4c99d12de04cc4a1434380762422190c6130929087e25c801283a70d240e941d786b614f41ab41cd86ae173201ec4110af200f2087cff9096e031a00ac4e50aea005201dc4c3007619d430885f1140612b410f81cd092e043c4b484c10ce2075c458410f821e12b40e684971406130445889a1137627cc4d641cd843e12b450181cd116a22944df41cd843e0a7431f810f0be200ec33a86111406138c1a1874708da07dc190855d03360734368833b22821d3a236c8a9115a017c45543438952087c17f85f1007619d43088a0312d219c419d81cd0685087e25685f1007619d43088a0308da087c45a88a9102222b2236c4c100ce25ca10fc21f00ce25aa10fc4ad00ce25dc2c7896e821f0abc4de810f034a276a087c4c113a200ec4d18a03116611b40cd810f0f820cc40a989748077130424d84ad093e00ec406880913a6019c3b88973043e275201dc49f093612b4033803b09860c7c23b896f093225da24dc4ad140622d426088b100ce19ec261849a895b0abc0d244958ad612549008fa4893f0abc034c4c113b2130c0d280688937280c1a1c8a9068622b224cc19b226225aa24bc4c113a5125628a915b1e3d0696501803b0cf63ecc26181a500321fc41e08c6089170d049048eb90e6511ee31d8e9f209e1a3a1a1c4230be218f474c881122621cac301819b0e7e140c1a1406980d2279223bc1530e523e04257434394062282184c34312610b5e06c82d680eb193c32885b10b6614a403a8308873f0e7c1a94251873e2342127c24f04a1007e5f28b71003e30621d4c5850b4a1bbc53183a888e7434c14690de88cb32148828cd088af17dc16183c48097012c6c14349869e0d220e9c1d311c90c06295830114510f5e1eb802e88532e5c6d040e1806e16a407090bf206e0ba418bc2a31e9e17dc3238317063644341438553044219ac1e240e185463bbc18d820501c205aa159c2b120c5082e3ac89cc82fb191c7da80dd09de05f2089c6470566082c0174037806e026e17d81130f6900de04d82f9006e18cc33c9036813700ec15185f70c8e026c467898d0989026e04d8d3b206d0ba608b84c481370a8c2fb864705d2013c20c809a85d30a8c2fb86470836026e26884b5078a184426b40378546026c77e80370c5210b204dc2a30296026c21482e88137026c151861d085b4cbc18d409b9fee0a8c08b814b0bee026c5a0442983e21fda206c0e9226d05de0bb8a7c88171e1c802438788421d6c1c3848f0e0910063b9878120450fee38886f31d3e1dcc81143cb974a11045ec43bf9f3e432c13285690a310ef6107915a875f201c1c143a98a72264a08cc15f02310e3e0a68a2086f3184c774410d98a20724086411983fe090489d831b05560a8c87f917d00fe1804933816b08b2046217accc71756332c6698927198500860108d96819f033c17a43759fee1afa1b6cd91161a33e2149c29325510d7e54f84ba86bb07dc19281531dbe12b4184872f0b661ddc38f42f39dbe1db439384ac84f320643bf8eb70b721cbc284423986820a7c30488e88467181c21290210eda19442918527201108be01c82bb031a08cc3784229867243840054221896a01420efd2890b51075e19d81cc82fb02f42c1842882af10d41b6413d8abe0f2c1fd4133867e11da08ec647045d04462ec840c81a7100406940a18bfa0282062c2c9018904361d48496820f154424540f38c8e10b2075c2410a21034e06d85a281a315bc0dc406d80da09e2065c6470a4103162ec85888187188c25e40b18946129402740a186f23b22049c34d067e23f2042c6790651018e1318eb4801b333c2208cca8017002c065800d19ee018c0588c4880c7057c0058b4d17ae033c0668e570b3a386a005c00b189200340588cf6801739740428e5b00160e8c1d98e051cad002e0318085012639540508e571f7203646a480c507ca057c5eb80c30016018c0428e5b01e6326c0068cf701a603b40958033008a1a34068835d0219031606c8085001a33dc0798c9b253243bc013808717ae031406180d101a70744341814d009d0346076812b008a4852061c0d9260902860428e5b001a33dc07983f521de38145eb83bf251e030a049c00d19ee03ac1fe80d90eca4a648e78bd72186352404980a107763812050c00d19ee03cc64d80ed025601145a68e570016162c1fb9201039210e427d813d0d19002e042800d19ee03cc64d812b1ca64a3c1ee800a80c7003467b80eb1a92018c72a80851cb603cc64d800d19ee04440bc868309ce3122031c06301e602140ef80851cb6003467b80f3193603b424a83b71cbd018e0428e5b001a33dc0798c9b01da04ac02284631cba119472a80a1020e1a8c03191d5238204cc72b4063801a33dc0798c9b01da04ac05081070d4e1c940428e5b00c6126a058c1791a9102860428e5b001a33dc2328e5508c603cc068928e810b39740068cf71a9202140b68d8e810b352404280a102ae395c0a7800d19ee03cc64d80ed025601140bc8c4921a6430c7be84e717ae0ff40588e37019e39540f09352810b02840ab8e57001a33dc0798c9b01da04ac02280d3029e) (ReplayFast.packedGroup 6 0x544bd40eb802a26d206ac0151331033600a89ea8193005419c40bd802a243a043c0150989017600a88c2806b005445f4017802a284a008c015138500362bb81630839001633c8645002e00d400280cd01d618943228017096200d4002862905de12d498f85d5096e15dc0b182990622135c775828f08c6110c5128aeb21de02f405c84eb019213bc0138087002207ac51591f1058e098c2b2837d097e2b842828129153203540068411137a4a941b6805d01750036512899d0e1e13640068b49190100365128441001a0db40bd8d2681ab00543fc80d5117627b448987cd13dd035654c8aeb076603e407a8b0b01aa2c9207ac2a11ada03d207cc3b3082a147c15080f5852e05ec6cc40eb8c4a191400b84b1006a0bfc00284a90c3e18a41f283d109d212fc24180eb066a4c7c2ea816102d200440b18311055604442218545144a2b8401c83830e1a166c1fe810d15d62a640ab87c9005e2c240438a9501f219f420984150d5e0a8414b80f502a903e63738b0b1ad503ae3228005006a005c066c30d096a175200bc6790c4a191407c803b002e03ec01a800508d20c342ea84b90c3e14bc18790db0db20a3c989816306d1005e3228035000a03e418685d50c4a00ec07d846909720cbc86f80ef14b6187c20b84830a5e0c3c3148b6f1662041486d81910db209b414780cd03c600c42a282ff0952005c06a90d5174213c48a79297032e014404380ed01d62eca082d08f0aee02f207dc161000903e619b803481df2efc5d7816d176903b60668f94806b0054312861f000a0ce401a80ed086e07f40778a210d7e05a494f40ef829a1914076842f0bba08d425a85cc81db00540028577067219142ea8a1101da05340a180ef01f2110c2e6922105ed03e61ab93010cd2091a076c015000a0ce4312861f02c612fc32285d501da2fbc50885770a4205840b4823101df0d4c62640ed806a0dea05dc3cb17b502a651091f1032d01be155802e8087078c0ea8df6806b191421a8b06803b0074679812b192d00760988136800b03e43128629003a02ec0378b4f05fe058c2bb8645050e443418c84b11dd61ffc0024017876a0edc37d400589521bbc15d80a902ca437c8878c03010e151444f8c51002e03b40778b67006a2ad40028bc4806b151401a8cdd19b6330c0218c6c81df2fc465688c5196d03b62a2804501d603b468f80351a4d03b60228afd006a34d463d8045088200d43068d3281d7011464480f502aa1ac4345816d1ad9005e075801718fe34bc6ae8d572192358a00bc0f502aa1ac4350816d1b1a321c00b8d7481d7334c65f8d1118ee342468b804381de4332002c045008600145f38c01219a2ffa06ac1e30a3d02ee2bb859503e21b6c25b828680df00742bb8eeb050e12d432284bf032900762bb80f90cf2191430f86250c5202ec07d8203003a3bac2e3401d802a02640b185770c8a00742ca859b00de023c9658afe803b005401180290132058c2bb8501003a03ac1aa81091c92393c7258cf1192a0ecc06a81e316ba011401990d509e2315433084bf070503ae32284eb015102ee2bb80f901761614075802501da4b1c05440ed846a03ac05d825d020a481c2c280f90576071413a914f03d628ac076410582c615dc21885ee81db065c0f591f1201605340b540eb802a097405d85850132058c33c86450c3e0ab42ea8417075e10d41988fb3005e0fdc62a859b06ae3e1c04691b901d502ee00a825d0132058c07c86790c8a187c312862906aa04247248e4f1c960ecc0768e0d01aa078c05d82ad0baa14bc21a869319e2011409881050dde0aec1be8c03048a3912082c5830afe313c7c18ded1c8e141c410851e8177393c72481630aee00b401281050306160c2bf80bb20a20e6c6228ded049e391c1f388e683070aec054837d229e03aa082c0251c9e38340f18e4901aa392c1d981630aee083c2b486ef0bb6090c0d1857f01760e3c0c18ee926ce1d142a28c95049e0b32076c0150cf20d5404c86290212392c07c8e4904ba058c2bb86450d7e16542cd843100de49240a183f7192a3624678810501da13640d491271ce6391212ec01501f22d3c35f814302c601bc04c86790c8a09741aa8afe84bb154c2a0825d15fd03e600a86450b32164c1a48679174e03e404c840909de0d6c25f833501c606562e7816a81f30dac33c8ba70c4a187c32286930b32164c1a483f707ae46e41ab8cf101f2175425a80d681f30d5c8dc8645032a03e45218d4502f231121ebc36b0cf22e9c312861f0c8a1a4c2cc834909de0d6c57f436b82c615dc75f841c81f30ab407c816a8693058c1e885770839035e0f385cd220a05ac55c847301ae40e404680a914861bba1a1c121017e10bc224433186d610dc1eb4321802a277a0f0c01513ad076e0f081db1b8908a600a88ea8437005442a89ea8427005411441a5802a2732034c3c907d5019e3a8863080bf017c0338bcb042a2f02033c21b043236f202fcdc91c1a085c5e9403b8286148200ac015140600ec21e889a802b005426084c31376019c1a44015802a159c33d85fb098200ec4834015887a00ec00a8495034a108c7e7872b0de61cb47ba86ff0cba17ac1b8913124c6084c1ef87710f7500561a1849508da005401d890500d2242c02f89691201005624a856308da01a401d8905007615ac21c83210cea)))) (q (q (ReplayFast.packedGroup 6 0x1246ff84751c06380426c80471af2001c0179165178e0644055834302e2011c58780550f3a04dc3fc80f1101a15f41e681f4805f001c0c88093008e35e401d802f1be900ee023800721de2f1c1328ddf0076011c7a8824d161e2c44001805710661f143fc86c90af241c4108878324961fca01dc04704ca377c00390ef178e00ec69c8047049a015c4b3820f0432085c6f78db30fba04dc06484bf055e0b2c16a88011bce323c2f38f73221500ee023803a8127092c94c403b807634e2017c1711a71001e0238007005e34e2003c191000e09bc05b402f805e0b1c01dc7dd02a62032003c02f0092001c7328d59007619cc8dc403b8092064486282e8800f00bc0c883f3000e04948629053010201fc77b85870041001e1fc83f30322441401780070ce640ac23a8ee9007600a407e81e922c20b7401080b502c2024c6a88e4d193a387471c8dcf042a09ea049c191220a0c0404987a6816b011c02489790a161fb201dc3f3032211d4339802f209200868dc8021102900be0c8803b016a081406d826f263e0c7415592ab005e0e543ec40db807608142c880b50322011c0248dff07e6036c98f831d055611f495540db807608143238049008e37fc13485571fee0cec7a887c5026e1eac41985e9218d00ee01d8191016e058406d40b781ee02dc0128023039e3c4409340f780f601e463340db8322089c869803b061e191c02380491bfe34e45e383ff07e60fe4134818500f601e406d8ddf04ae011c69c8191000e379c08f802901ee323c168824f1b650b46323823d0f6206c20c2c0471c0235e40c890d3178e01246ff800300a6015405b80231ff643ec70184d905a2377c0c280f10d66085c58c8db323fa37ec27d81c885a3166c31942278322011c16882271bea34e40b88d78844f00ec17d822706220fcc6d08d8307f20ffc3f085a50aca1e3486f87f303923bfc5df83dd14810c4601d82fb044e0fcc1ff81911d5a42248ad87c30f560c440b8816714510c466e782bb1039089e32380db044e4a3217dc1910092356473282d105d305c46ce42d181b202dc125c0232091035e13792448077092c0c880d70076434c096403b8322011c7a8826f220a40dc6478def0f5600ec15c8de68497092c0c842cf804602da166c7dd068e20ca140c05300aa01645df8d8319460a046b942c783223afc3f492fc855b265c325419b817a05540cd81828493108c303848f09b9034e0698248854b006431941bd82ce170a071c1bd01c509ce6b4817b1a39039e0738272851f18a4145c14f04eb061c07380e50b5107be0f782ce84e7039406c8c1284db29745278c0e84c715e41f4425d86560c5a12dc2951e5109563088643044603a42cf841d0d863d6c04183bb088e12dc04384d10e12047c129410b8216241a127c21704f502560128095047a06c2123c5af0a490916040807909420e92120c57b0dd108fe1d68762846b07e41a2857b0b790896798867f095508865b9832083eb07d43ed825a841b058418d420782ee431446440e1865603820eccbe91ac100ee1a882050c8e46d489e8ffb0f8600ec31380230866143430a864d0b52489c9108480831b18c4002862a821335a468e817918c9030611f812a8177081481940ada46a1554015854f25dd016e2d486bf0c6500ce1ad8f04805b19e400284d509a63c4404b83e50c3e189431486bb009a46e401684e707fa00cc1298086806712c48828ffb16aa2d445668b6314e22d6c0148049006628c420a81d9160900b626a8097185600b4258854f0ae100b617d80970886061c7be807d0576021c20382b2800b016c0028333097e02b401686450c3e087c25a82d10b9e05ac05380a50856006c4f48569018202ec121405b897e00b400286450c3e02b425a84570b9e05ac0718679005a191405684b50b9e18a4312861f000a04242a2845702d6437c2ea84e1043e02ec060818d00b60402084c6450961016e0c6864505a20a9427082f9055e081c44f83550212071c10682211b3e35fc6b7805b1aed088650e84d90c2d08366a78d4d09b23492103c2a505f20af4139418d8c8a115c27082070b0a06342d2420786aa04246c48d4502de31120c6c2bd10b103062ca859b0d0d02ee2a085490d0e2d3a056c0050c3e00b43228625041a14bc34980510cf2073204bc4190bf101c686f846880a30cac14340438732351a016c61f000a087c02186250c3e001417d802d0c8a009400d80290a4212d40ad8f7d09ce058488683890c82063411a8b7100e20d5a021c00505f6191430f80df030e3df42738ba700fa030425f816102b6025c028804304821be411082d0812f047425a828680a30d5c1a9866900a2081c04b4043846a191400282fb0c4a148417c82af0c3e18a4833822518ae04045b88b53071a2fcc25a83b309260b44570805f169e00e41398383038e02ec571804301da0a0c51f80ad051508d6002833b20ce19e48dc42258452315a00ac01505d1082e00a820a840700549b04099802a02620fec0151665042e00a810a83d7005411241e3802a4ae2080c0150201075600a8c30838b005487041a9802a1f2a0d1c01504a9065e00a88f2832b005443a4183802a278a0aac015116d050e00a89a6826f0054415412b802a253a094c01512c1044600a88e2821b00544c24105802a279a07dc015143503e600a895681eb) (q (ReplayFast.packedGroup 6 0x1d20f4c1db06760d340f48f65248a0c7c4a68c0704660e5c3e441e98efe089418f924483b7403404840898cf227640f08c150f021dfc36b867f03b6241c0f48973068e022418189d511621b6404e81bb128e16344e341e98cf2276460a877f0cfe076c93d890683b707842f48fdf012102262b983470112245c79f88b1120e1dfc61c867f258907660b89040839712fc00841ad834a3f4c0f04143867e04aa09ec1a5091e0042048c09102850276199813c812302444d4809d12d600844d0835d115219e426d409d8122027435a89a8813b268c04e8091135200844d0409d91aa024404e89a9115206762c084b30ad234ec33c92a90b420fb412a409d8b76083c04889a91336027481a82e31349027604889a9127e18e43b9876d0e3634ec17184cd134a267c27185e5084a0e848a18489053223fc104899c8123197404e835b012206b40a188a911aa483c84488fe813b02440d68143040a22a449f909f0efe19fc75e8ff711fd02460d6832f03fe096c32e80f10ad2191c0e584eb051a42540489107206e027475680b9033a143c32641cb8cba28240d640418bce181c2108040835b24fc4b58143035a1f8c47f41ad927e25ac0a181ad064a08e20d6c341028622a461c89a50bca1564863413d83f615a41468243035a40b412d846b027a072c1ab92b6827b17dc1c986d9085604f20e7c3911e22129a069c59b01a50716309818c835713ac11585db017d06160ed8ff0827f04fc5a7413d8c620de4469413b982e0d7a099c56506f904c63e48613070a119c0c6412985120ae452240dd81ba0d62034c0eb028601a408840dd86ae3e2202ed1eb2239012e8af86b8805f0174025860f005e178c371404b8256054c3bd833b00960bfc19284db114501767eb877b05fe0d4c761833b0c86267c06e805d0251037617f877b067604f419284db115d017614f8133047e01740f980dc805f10940a9877b06760a7c8b686d50e3242940179054823f04ec09882f480c70c8c03140218cf2008408f863282b3088c092414982c2002a010c1591a761324265811f0cf21dec3088353153a44f4006857713f23bac02d81490041056669d877b0cf2132c2c0835104ba00342bb85470fc249242d441578052072a08fc679023d04d625a83c4823f12fc2c08f5503563b64361811f0b51008604c80c9004205aa08fc581097e3d5469d81ab1db24a1c29a821c817714fc069811e80cf007c03385cc80e73a948f0840280cf03640c3814701023bac94392670bda04d40338073017646e209ac0d91dd64a1c88e813516f6021a039d11d026a33fc5b280671cca01cc21c8086829709cc737413983924c4a09bc5c90bbe17442138368826b4bf416b412f8b9a4aac18e41218b3205f208fcfb50e69041e06481c51c9902ee18e85490aa602ec1028107080503fe07f8a14823328b4467410b851a08c495b82bb05c1033e7b383d9256a0d9c389407794ce064403b810b1c0e33ac7118e27179e377c17380ce81ef03dc5ce8d8682170a143658ff102163a4474189ff1c79042e11d83a71d15040e18288b3116a22ac0aa88a90bca405207fc6e50f4502a607e846080df01bc5d38b8e80df224433c83570c3e1894002806f01520c4c5d385cc81530f140bf808680df189430f85930b32025c1f783f707a60f3c03783c50152053423440a9879e0f4c0378005015201ac04340fd8562021a07bc139025e04d423240f18ad2282408784ee81bb15a41468696814319143de82f6809f02842b2804f09fe07b42d240db8c0e123c23b8f5c81af0d6c133826080cf0d848ef806680df0aa403740b78532172c93687cc816b049c88283da815f04940938079059d02ae979808681470cbc08c409b868e09e2049c5831085018e04c810a80b3097481b40578656026a02ac34f015d014e1ea81568007000c5c1404b9dbe0c1c294905680931b4c0664047856a0c82020c4010c7211ec3af876d048d00ee97b909e805f0bbc2468a22804343bc136401b8c0e04a2004c14b08b5001e52b83091195000e003802f0d7a00bc1378271049a0084003806321de064400180570092441419680091cca2d7c71c8e1d17ba327423c847f257e011c7268dcf0a9a15b47da850080130644882802f04de09c4004800700c6006c824811f010201fc03c80b90146161c30d803b0082377421484d9102901060178271049a0084003806321de06440248d9d15b20a0423c854d0129006e0c89105005e09bc135824d00420024246800700c643bc001802b0052008c07e80ff01724a6418e807b01ba072c21485870c362fac02584d900820ee45df828117ee006c1de402180121234017800703223fec35e8029004603f4135826f22c202e494c831d0b0e0374010404780a6015402c821718b90026004802f000e018c87781910006015c02486bd049a011c78c8e2b17c6024c0ac8dd681270644003804900ae000c01790ef00c6002435e824d008e3c647158be322b6083c36440479c462f84364820f042e456c6ea4009805e001c03190ef032201242fb91050d7a0934137800916f2040c74440098bee0abc0c8800300ae3c647158ca517c64afc72c8093008e0a9c16482c320920a046eb82170011024e86281d8808f11d45c6843e8077035c166402f800e00bc86180470322001c0178d391fb204840238d790322) (ReplayFast.packedGroup 6 0xe72018c05316761fc42c1802f0c46187401884d314ee0f44091805b1f66013c03086ef00e21aec061407180e2437c5b3816904da06cc094917680e305ac1ab830d0269018659d8053005e134c53b81230b060f4402d804f0b32075a02dc7f10c3a0f0422e9285075e00e415d80e3018a05aa027c58316520244377844321be016c150804f02f60a5a02dcaeb00b601840b8827e80c30db41ee8bac80b705d40b68a2680a72cec76c87f1005e166c02984d314ee034c36e83d1024617fc2f0844280a7167c59d87f1005e014c03383bf08d1014e2c186230c3a05140e780ac809f36445dc83dd1b25012e048808700621fc4025856500723ecc59b845d009e0f042538145204e00bc59d8ed90b0619141fb80531872023c8dc835700b605ac2a6861d0002110a02dc20b19fd014e322822d01a208f40b5404f8b06191c00f84e90f62292c1fb404b805e12340c183710ab6012c04384e9206e06940cd84210889012e018848d01ea00bc31f80cd034a10843038061057e066414c829d05b202f2018c6290061010e1908387034900c60a8828f00623ecc02183630b52305c0f88ed90f72116c3e4804b051e054402185a900b6189c310808700a6013a02dc0e10d7d014e01781f1033e0bf43498457096a0732027c7b9005e067c3138621051e05ac17282d301c212d434981cc8097021c048816502d23f2c1ba800b00a607c404c8869071202940468101249208a470b8aa50822068c4d983711bf9010e0a88b40805f00bc3bd403182a247fa017c02f0086012c1a9402f808600c43088679153a008433c86e109b6093469d84d101220944017805b0c220b8c02789bb00e219543b986f3138e3fac4e940718042078202dc86703c1013e25284a307c616a404b8b9e808719e402186e109b6084a021c6790c2200841a98027003e180430c80aa806334ec33c802109a20244021804b00620e7a025c67900420d44051802705460cac928842c808702444a482e3008618f419089c913b6242415b860f084a3f4c2718ffe808700844e84031805e2742015c60109a234ec0158031206e1862015c0e5005500c62688d3b02b618043d880a302c2057c88681b112ba22e445588af25d622c2015c01f004e3bac30085ff24ce0832013c0870007028c02784d11a7601cc1ad8043202e1f240138071009e134469d807306b6010c80b87c9004e000c23440278bea02d4065802b0e12020409984ee8007028c00f804f09a234ec039804308be405c001835b049a1ffc3238b6f065a09642a28381004e01f404183a3017216a481b927901de2cc404a80df00620612013c073003e013c2688d3b0ffe2dbc02183810576117c1be802701720cb42a2825906b609bc80b87c9049a40dc2bb8076808701cc2fa804f09a234ec051801f00b60d6c1268fb305661184882804b02ce05945b7826f0086443435b80ef04b22cc410c8c530ba600c434d8121116a064462886e701ed01ce02784d10b9a01be19681e680b734ec158404f803e02c4269804f00b60ac42fa815d08c1016e027801f00de02c4269805b02ba191c097807301c20cac08e40738b06154c117813880b7007c05882b0809f007c03780b109a6013c1ad80b305223a32027c01f00de02c426985f5009e0d6c31880d724ce016c7528c1104ca101202dc1bd0d6d013e051801f00de02c4269913d0322160c1ad824d040a016c06b80a9022e402c08a81ef02c60dd40e8804f0efa2e6459880730f7e31440b3895d116a03de141811f09e502a606b864706b6007c06f80a881af0d6c06b86d904de3a3206fc61f02c60acc22882bc8153160c2fa880b04ca0aec6088073026e118202dc5830bea007c0708c3f0716016c0b18073022a02a2058c5f5016101be2fa801f00de02c630886790c5501be00f84d30162037c2cf8633227a01bc07f40df8162134c06f84690b0617d4323835b14160494093820504ee184c03f815681bf134c0f340b189a617d400f812102fa150431586330ba644f4037831c803f007c3bd905309a6019a049c82f03c1007e00f8647012619e430e86230246134c058814f22463df48fc8e8c8163028c269808708d2437c32380fd08b207fa049c01f0516024c20c80b11c0a414c54b40b1803e024c69d841b08320a2c2c180a3010e129422c80b108aa0d6c8298103186607440c4824d00de1df407b825901be19640c88a5b16623fc41d583b11ce1037e82984688127007c1048d3b0126021c25280df06b5082626986110412021c2fa84a3078e16a2104c4d305161844323808708b211342fa81ff82d60c341e2401f803e021c25281ff1efa448c2d441ff803e13448298b8e82070f8c1ad40df87c616a200fc08709a2191c09180df0b9a47e400f40df8cf2134432381230c46187405181ff063e037c234845924f1037e311861d0cf247e489184a501be3df405181ff091a0d6c3ff83a90576040a0ffc64705620f141868cf51a8e010c0bc91f9188d06de01c85650b063f142068c3e833b0c844e48909140a2742067c5ad010d028e0ce8ff9036e13547fc81b70ba6172c0ff832f04b615a43238a09051a13bc903840f01463d9c0528469019e282a101c4fd1f6507660ec912883eb09f405e41f383a63a6a03ac0750d0a13d40f6cf23012101d64be835d1172054c03a82031872097a03ac15305e6))) (q (q (ReplayFast.packedGroup 6 0x9c0618020804f021c2fa80570086009c10280c301ce08342e9866c80af160c04385f5033e15a402b80c509d60a346e8811501b247b48f040438086002c04080c302c220e2021c00300ea219a001c0430096160c0cf80cf091a000c30a834b023617d407084270c5e1a6c31b87528237010c02580031e22024405681e1020a0cf400840038086021c02180c30096033c246811b0006039c775816103ba035208dc0ad03d6020473740cf808602b40f080cf0122021c07081a503d6205a070c5f5033e18543d78924819f010c0f0804b0186033c2388583093a0d2c00881831ed60242067c0430186012c07080cf1bca01ec2c186150696066c0dc8dd8819f010c061811b1726033a08dc5b501c202f477581871c82051c65382b90291016e3bf8f3100b5038608780e1015a046c04dc09b01e9046e02181e0821f09d40a6814f0c65012e05c80648087043c056800f017a17dc25f801100863afc0d2813d009610841c580a1820a04ac2b98a0c808712fc0088091021e02f4056800f00ca03ac289857908220f2408284e50c0a010c30a842f00b2037c09580f520e21cf43c1811124ae02840aa410f8256043c10782af0236060c2b285f302121fbc25f80ad020a15cc0d2800f002204f4530411b821e003c048811b0e861c5c25f80111fd627cc0d28ebf01d5046e08782df0395043e0aa82af015a03c404c80f5053a0704621811081b30364230410b80ce02b42af91170ee61bcc0598feb014904260cf85f30072159430a8329040618b40c782c5239206c2081c0f10145031624e80c5094a015a062c0c500c9006e304801a8203248415640ff8abe4034303907f12e6219c2f287eb1872274a058c195028602c207ec8cd01dd03ee0478067014a02ac4f980a8804300840f9409d8042027207bc02103a903c601080f08067008401940ef80422762074c0210435039601091b881c700840e940df80420af2024c0210091037601086dc81b3008415840d7804240da06ac0210d6d034601084d6819b00844a840cb80420d62062c021099d030e01084d28173008426a40b5804225f2059c021139d02c601080d4815b008406640ab80422442054c0211171029601089e480cf00844e2406580ca042401080a502c2056c0af806500ce2dbc273844a814b01945c740958042019a032c065033e029444781410e6a02a40438095097502a62fa8520814b019400786eb014a021c24e9052814b019400786eb033e0dfc09d4065814a01941e1912300323164096806507863774891846880cb02940558065015102ae11180a50c2a067c29085c909020eec20e80e90c2a17242fa8481015614fc7b78f98815712ec04340a9890a0e2c31a40a58b7e02a40ac8087014a172494e921117850296054808702b202942348fb5225a12ea054c02102b212fc2df802706ae019a052d123078637740f392e90042448c25f802706ad025e01080dd02ed025632285c90ba210bc2aa408d80420d6a040c02106ad01d6010807480ab008402a83270ac2003c0488ebd0eea1db43bb87071d3e3b5c3408081011a023c2d581d912f9023e01089b6811b17a448b9213207624ca040c0550122003c75e87770d021db474f87750e0e0c9c2b085e90102484c042d03b1281020602a8ebd0eea1bfc193856100ef00840078091136e16ac968818106de3ecc4f292d3138a12fc01084d5004e2494882896280ab17a40078055008e0242038c16108d10156157800f012217a402a800d80420d5c14683e11f124adc8778231179a3ba495e800d0f7a1e642e240558b0a011c03b80a2808f008445585a7117100fe20f90050ee627d488e402b80420d5c322858503f602743de8f890bb643bc085400f8056008495280210642003c48485e913c2015425f89bd010201c4078885f008e00fc7a089dc810300844f08609129101c6010800f121225d414e81a9064217a480e89e0801f008402a927b12ea17dc4f08321068e12fc4de85e700e2263404e8299001e22ca038c021097e26f44e4842113c2181c19085e700aa49ec4ba83470bee191431c894906ae046c14f907313ba184c0988a0b0e322a443ae405592922374042802106b623744f08071139201543c086d7069e3d842c6829b12ea42244844071804223744f08071010201644ba894903f202343b38ebf135d02364a488dd010b06ec0df86d913b901b62b486450b060804263806d097e27ea040c02113c223741a78321121202041b9897481030084484807113c2237419080f1241e22ca03bc10f0fc101c6010832113a2278446e81ed2131015e2b485831ba20a4a015c071005601c403b80a304420674048402b804201dc01384d30656015c01b81871efa0364746802a80ef01dc4e8897513920c2c4a4407180e226f403b8321010202340518221010902360d480858cca2742040c27d13a2108c6d5897480ef00844f04071893a252421385f50c2a274403886470146138446788b3055202440398077261e0c8203bc02101f624ac05b8a1880e700e4601906480e325d44e8802102a6024454189e080c342c47898fce805f17f403040218042021401740619d92405c227405b835a0242010c021010d014e2af892120fd013e59485cc806300bc018905300ce00bc027859903fa075a027c03100a6160c280925b010e304401782db01ae) (ReplayFast.packedGroup 6 0x444245802b02a9005e04c81e0801301d404d8002800f001c004800300b6427c0954007802e00040048003000e006405189c70112236c45886070af6197c3bf867f1d7a241c08b832b023a05fc01940198122001c00480030002271c044801901fe009a00cc08901f9001e04880030b6e3c8c32f857b201a3d94003801903d2238200cc0090002000c8068007003e191c19d85b7002e17d43e486130db2006431881c90036036420f889c80370184757831f20c20c5403584e1056d006630985f501e61b642b28fb3007200bc1bb818b0225001e004800d000d005e0018091002e00644dc8f23208616dc7578f650bc617944e089bf0c26027a00cc009002e024400180011376271c04488db200a181c88d40178012000c0078091034a00440f080db049205d440b400d800201d40444009812212fc00b800d0abe002400181c3003202641148c391286281c4df4019a1621db474f82c12166261a00bc4bf001a01640788017040a00642b28fb30be64a8c27780dd09da049c91d828700e201f47b34019801e000c08087730eda1bcc74f8056802f000c0788059097e0034062808d0aca3ecc01c85f325460cdc98f92010362049c068853b0c02013a006c1cb0013002400680810fd212d404a40098872003401085df0012000c19a8ff90676024406a831f002d003601080090032026421c8001000a191400780e501020034018801b02b64bf4862816102be00747258e4f1a8a315c6788e3317a62e8c248859703ca022c06980450ed6017c0768e0c803710e4000803107a20204004801b07a2160c04c864500462bfc11b804f0ddd008e04c80c915fd006e004864522be049c092802300f2006c27580c92505006e092807f024e00a4048800f0006020405781c7142e1b6402a400d81020394004809901a2041c94e8e4d001a02fc038816100dd006621c8001000a00640639267000200c406840198122002421c80031ff2035418f8019040a0c7419d8017802e00ec029894b1146181c0254017801e000c00d801680333fe40078091001210e400180c5003603dc00bc6630f061e043a0871b002e066c8464009800200140108009065649ec019876f006e04fa004c001001e10e401080910bee000c00480e50062006433187810efe1bcc38d867f200a071400b8feb0049005e4a58489002d0066301818c80130004322803f0872008404885f7000a000c02187c90c261b6400983c5006a064c0c68299038e123476c800909d606cc18f80410036011c00c4041801e401401e80410eda255452989808087191401f8021012217dc001863b12be010c2f5855b06e201240cc8051078a0a640c6848d057e10840124051800200142e982d88093068427c80b11b62078a01fc43900020014024803f223a00c497440498ba2087a01fc4b5007d010e00780030092123c00b89fd0bce169a01fc02108720d940488001000a0144021805d00ca17ac1b8803f0162398202ec4350002001402e80312239019600780030f924c4c0248055891e0092024c003129618244d880478a66003a021c051010100d63f88a9a804302447d9836f0872000c90087c9004200960d2840b13950086001895f001e123c21080210142000a010c5e707f640f200cc10d01f2122c01a400b8bce3bca001c0ad000603bc00580210c8e028c054801901560c9c04880491fba019c05985f5093a185446782a9016e01cc052401980320242010c00301de01d40564019800603bc00580ad1fbe3f743b680b30e4e09f484180b4801702b42d885e50bce17a40528067015606bc048806101ae03a2001c00b012202b47ef87730e36006475f80cd001e02cc24480028033023c0058091015a003c2af8fdf0eea1bfc25f92d100ce0dbc1b88fb30149002e05685e7000712fc0334001800201940688615004210bc322810f000617dc12280df0a422daa001c10f001e000401084bf0006019406886150c8a010c0058019008e3cf403d805504260a540538097162e02ec94f81b5004a06aa02ac00100ca034430a800f0006008425f80430016006479e809121621dd437f807700aa030a03bc091001e000400190b10eee1a043b68e9f0eea1c1c37f855f00ee40ec84c88d68087024404c804302060422023c001021e008403280d1085e185400c82a5008e107404183bb0e72121a061c9010a86240a023c5a9236a0872021c9211fbe1ddc340876d1d3e1dd438380990206011c07d832720762402000c0430102008475f8043001e030c000817716d60fd482980e507e100060108ebf00860f44322800109d6084c25f80030122157c0b0800b045203a428985e71f3a27c2061cebf25fa052c41c8437228d00060218021000e032c00084c71cdd000602180cb000e39bc02180cb000e008425f80910c8a003c06180cf0002477486985691cd22f7c1ee8e63122a077c92883f0819f032c10340c38042010c06586450aca00041034043804212fc0018091001e13a402c8043018606dc062c1010eda3a7c84c88c711be2364367889881873afc2748091036e042a021c02100b23afc27484bf0122003c00183d10a7a159408087730eda1bcc74f804300af427c4a588a30a6e012e4ac86cf11e1010e01084bf001e0f4429e85651d7e042c04840218096021c1948020804f42c4229876d01de25cc11a88da8043)) (q (ReplayFast.packedGroup 4 0x24475f8059020603044a090b10d8e3d32004c12b001e000c003800501223afc02c8609213e1e0c3c087850e821bfc38386d70d0200242b180bd01d60a6c2bc841104c639fc1c287c9020a2f2426f836f02e63ecc17681830a0e13da004c00502060552002c007000a039475f8017000a000c00a81db002e219c001800d12e6251c46d82411161001600485f7000e0014519800b000b020407280090002001417c80b916be095c00c400b81ca005c00485f7000e18542eb86310f5212345bf801b0bbe006400984bb08de1f240078003012200f44d9800b1355006604080188037020400485f7000e263400cc0b90129005e00080070012005c75f80b10102006404386150bae10ec0168b5e8033000400380090bb20a9c00c849d0bae046401689248033005c0038ebf010d005600485f70002001c30a8333187202740d38015000a14bc3d4806c802b002461c8001000e021c00a85d7005a258a00bc091000e002400b809d0122000c00780eb082201a200bc00f000602c407a80eb025605540fb85790792104430487611d8205bc33340098012006400b809912e5005e00c80170006001c000801b000a175c4b7803b1261006e00c800912e5006600b8003068e018c3cb82c10eda42c447f4017800603d40048017000e065c0e081e10256) (ReplayFast.packedGroup 3 0x40048007000a185400580890006023402640038006002400580010112236c0068005020622c42b08907012617a448d89468017003400581db00050036002800703ea000c095909f0f021b5c005800903c216e43978609000e001408186470c2a0abc14d8531002217d424e85d701e6233c51682ef0aee0244154892504a60bac7758f0f00e6300c05c83fd02da05e40cd8c1c8017000c0f58001000a000c004800b03d2038a005c08905e1002600280070006003c02c8ebf0122002425f81eb069a309c7ef87750eda1ddc3838e9f0d020212004c0050122016400180090abe002c38190c6801700240018007000a))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok26114 : (runProg 6 (evenMask 217) (s26114,get4 s26114 0) p26114).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit112466.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H2_R1_H1_R1_H3_R1_H3_R1_H2_R1_H1_R1.H2 := by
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
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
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
  have Z202 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z207 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z208 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z213 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z214 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z225 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z228 := (m.sepC 5 (by decide))
  have Z244 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z249 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z250 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z254 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z256 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z262 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z268 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z277 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z281 := (m.sepC 6 (by decide))
  have Z295 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z301 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z304 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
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
  have Z396 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z421 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z422 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z427 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z428 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z464 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z466 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z478 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z485 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z512 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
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
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z624 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z690 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z691 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z692 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z693 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z694 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z695 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z696 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z697 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z698 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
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
  have Z758 := (m.sepC 15 (by decide))
  have Z767 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z784 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z851 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z854 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z891 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z894 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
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
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1010 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1013 := (m.upC 19 1 [23, 27, 3] (by decide))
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
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1090 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1093 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1116 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1117 := (m.upC 21 1 [23, 29, 53] (by decide))
  have Z1118 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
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
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1157 := (m.upC 22 1 [23, 20, 30] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1160 := (m.upC 22 1 [23, 18, 30] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1163 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1164 := (m.upC 22 1 [23, 30, 54] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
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
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1208 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1211 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1250 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1294 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1300 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1315 := (m.upC 25 1 [24, 27, 29] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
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
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1347 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1419 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
  have Z1420 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1450 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1474 := (m.upC 28 1 [29, 30, 24] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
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
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1543 := (m.upC 29 1 [25, 21, 13] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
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
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1694 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1700 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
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
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1862 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1874 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1909 := (m.upC 36 1 [38, 32, 52] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1913 := (m.upC 36 1 [38, 52, 4] (by decide))
  have Z1914 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1917 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2005 := (m.upC 38 1 [39, 36, 46] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2008 := (m.upC 38 1 [39, 34, 46] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2012 := (m.upC 38 1 [39, 46, 6] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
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
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2062 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2066 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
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
  have Z2138 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2150 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2163 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2167 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2169 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2173 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2174 := (m.upC 41 1 [43, 45, 57] (by decide))
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2176 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2216 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2221 := (m.upC 42 1 [43, 46, 58] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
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
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2255 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2282 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2284 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2322 := (m.upC 44 1 [45, 46, 40] (by decide))
  have Z2323 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2380 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2381 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2384 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2393 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2395 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2438 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2439 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2441 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2444 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2448 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2450 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2525 := (m.upC 48 0 [52, 56, 16] (by decide))
  have Z2538 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2544 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2550 := (m.upC 48 1 [52, 56, 32] (by decide))
  have Z2551 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2605 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2610 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2639 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2659 := (m.upC 50 1 [58, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2669 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2670 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2690 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2691 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2692 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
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
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2784 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2786 := (m.upC 53 1 [52, 49, 21] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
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
  have Z2893 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2894 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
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
  have Z2941 := (m.upC 56 1 [60, 24] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2951 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2954 := (m.upC 57 0 [56, 49, 41] (by decide))
  have Z2955 := (m.upC 57 0 [56, 49, 25] (by decide))
  have Z2956 := (m.upC 57 0 [56, 41, 25] (by decide))
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2974 := (m.upC 57 1 [56, 59, 49] (by decide))
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2977 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2980 := (m.upC 57 1 [56, 49, 41] (by decide))
  have Z2981 := (m.upC 57 1 [56, 49, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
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
  have Z3084 := (m.upC 59 1 [58, 63, 43] (by decide))
  have Z3085 := (m.upC 59 1 [58, 63, 27] (by decide))
  have Z3088 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3090 := (m.upC 59 1 [57, 63, 43] (by decide))
  have Z3091 := (m.upC 59 1 [57, 63, 27] (by decide))
  have Z3094 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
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
  have Z3148 := (m.upC 60 1 [56, 52, 44] (by decide))
  have Z3149 := (m.upC 60 1 [56, 52, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3256 := (m.upC 62 1 [58, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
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
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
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
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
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
  have Z3922 := (m.poolC true [31] [1, 2] 0 1 (by decide))
  have Z4138 := (m.poolC true [21, 31] [1] 1 0 (by decide))
  have Z4139 := (m.poolC true [21, 31] [2] 0 0 (by decide))
  have Z4140 := (m.poolC true [21, 31] [2] 0 1 (by decide))
  have Z4150 := (m.poolC true [21, 41] [1] 1 0 (by decide))
  have Z4152 := (m.poolC true [21, 41] [2] 0 1 (by decide))
  have Z4166 := (m.poolC true [21, 49] [1] 1 0 (by decide))
  have Z4167 := (m.poolC true [21, 49] [2] 0 0 (by decide))
  have Z4198 := (m.poolC true [22, 28] [1] 1 0 (by decide))
  have Z4202 := (m.poolC true [22, 31] [1] 1 0 (by decide))
  have Z4203 := (m.poolC true [22, 31] [2] 0 0 (by decide))
  have Z4204 := (m.poolC true [22, 31] [2] 0 1 (by decide))
  have Z4214 := (m.poolC true [22, 41] [1] 1 0 (by decide))
  have Z4228 := (m.poolC true [22, 47] [2] 0 1 (by decide))
  have Z4252 := (m.poolC true [22, 62] [2] 0 1 (by decide))
  have Z4255 := (m.poolC true [25, 26] [2] 0 0 (by decide))
  have Z4262 := (m.poolC true [25, 31] [1] 1 0 (by decide))
  have Z4263 := (m.poolC true [25, 31] [2] 0 0 (by decide))
  have Z4264 := (m.poolC true [25, 31] [2] 0 1 (by decide))
  have Z4274 := (m.poolC true [25, 41] [1] 1 0 (by decide))
  have Z4282 := (m.poolC true [25, 44] [1] 1 0 (by decide))
  have Z4284 := (m.poolC true [25, 44] [2] 0 1 (by decide))
  have Z4290 := (m.poolC true [25, 49] [1] 1 0 (by decide))
  have Z4291 := (m.poolC true [25, 49] [2] 0 0 (by decide))
  have Z4292 := (m.poolC true [25, 49] [2] 0 1 (by decide))
  have Z4295 := (m.poolC true [25, 50] [2] 0 0 (by decide))
  have Z4309 := (m.poolC true [25, 62] [1] 0 0 (by decide))
  have Z4311 := (m.poolC true [25, 62] [2] 0 0 (by decide))
  have Z4314 := (m.poolC true [26, 28] [1] 1 0 (by decide))
  have Z4318 := (m.poolC true [26, 31] [1] 1 0 (by decide))
  have Z4319 := (m.poolC true [26, 31] [2] 0 0 (by decide))
  have Z4320 := (m.poolC true [26, 31] [2] 0 1 (by decide))
  have Z4322 := (m.poolC true [26, 37] [1] 1 0 (by decide))
  have Z4334 := (m.poolC true [26, 42] [1] 1 0 (by decide))
  have Z4338 := (m.poolC true [26, 44] [1] 1 0 (by decide))
  have Z4340 := (m.poolC true [26, 44] [2] 0 1 (by decide))
  have Z4346 := (m.poolC true [26, 49] [1] 1 0 (by decide))
  have Z4352 := (m.poolC true [26, 50] [2] 0 1 (by decide))
  have Z4362 := (m.poolC true [26, 61] [1] 1 0 (by decide))
  have Z4364 := (m.poolC true [26, 61] [2] 0 1 (by decide))
  have Z4368 := (m.poolC true [26, 62] [2] 0 1 (by decide))
  have Z4370 := (m.poolC true [28, 31] [1] 1 0 (by decide))
  have Z4371 := (m.poolC true [28, 31] [2] 0 0 (by decide))
  have Z4372 := (m.poolC true [28, 31] [2] 0 1 (by decide))
  have Z4374 := (m.poolC true [28, 37] [1] 1 0 (by decide))
  have Z4382 := (m.poolC true [28, 41] [1] 1 0 (by decide))
  have Z4384 := (m.poolC true [28, 41] [2] 0 1 (by decide))
  have Z4390 := (m.poolC true [28, 44] [1] 1 0 (by decide))
  have Z4393 := (m.poolC true [28, 47] [1] 0 0 (by decide))
  have Z4398 := (m.poolC true [28, 49] [1] 1 0 (by decide))
  have Z4419 := (m.poolC true [28, 62] [2] 0 0 (by decide))
  have Z4421 := (m.poolC true [31, 37] [1] 0 0 (by decide))
  have Z4422 := (m.poolC true [31, 37] [1] 1 0 (by decide))
  have Z4423 := (m.poolC true [31, 37] [2] 0 0 (by decide))
  have Z4424 := (m.poolC true [31, 37] [2] 0 1 (by decide))
  have Z4425 := (m.poolC true [31, 38] [1] 0 0 (by decide))
  have Z4427 := (m.poolC true [31, 38] [2] 0 0 (by decide))
  have Z4428 := (m.poolC true [31, 38] [2] 0 1 (by decide))
  have Z4429 := (m.poolC true [31, 41] [1] 0 0 (by decide))
  have Z4430 := (m.poolC true [31, 41] [1] 1 0 (by decide))
  have Z4431 := (m.poolC true [31, 41] [2] 0 0 (by decide))
  have Z4432 := (m.poolC true [31, 41] [2] 0 1 (by decide))
  have Z4433 := (m.poolC true [31, 42] [1] 0 0 (by decide))
  have Z4434 := (m.poolC true [31, 42] [1] 1 0 (by decide))
  have Z4437 := (m.poolC true [31, 44] [1] 0 0 (by decide))
  have Z4438 := (m.poolC true [31, 44] [1] 1 0 (by decide))
  have Z4439 := (m.poolC true [31, 44] [2] 0 0 (by decide))
  have Z4440 := (m.poolC true [31, 44] [2] 0 1 (by decide))
  have Z4441 := (m.poolC true [31, 47] [1] 0 0 (by decide))
  have Z4442 := (m.poolC true [31, 47] [1] 1 0 (by decide))
  have Z4443 := (m.poolC true [31, 47] [2] 0 0 (by decide))
  have Z4444 := (m.poolC true [31, 47] [2] 0 1 (by decide))
  have Z4445 := (m.poolC true [31, 49] [1] 0 0 (by decide))
  have Z4446 := (m.poolC true [31, 49] [1] 1 0 (by decide))
  have Z4447 := (m.poolC true [31, 49] [2] 0 0 (by decide))
  have Z4448 := (m.poolC true [31, 49] [2] 0 1 (by decide))
  have Z4449 := (m.poolC true [31, 50] [1] 0 0 (by decide))
  have Z4450 := (m.poolC true [31, 50] [1] 1 0 (by decide))
  have Z4452 := (m.poolC true [31, 50] [2] 0 1 (by decide))
  have Z4461 := (m.poolC true [31, 61] [1] 0 0 (by decide))
  have Z4462 := (m.poolC true [31, 61] [1] 1 0 (by decide))
  have Z4463 := (m.poolC true [31, 61] [2] 0 0 (by decide))
  have Z4464 := (m.poolC true [31, 61] [2] 0 1 (by decide))
  have Z4465 := (m.poolC true [31, 62] [1] 0 0 (by decide))
  have Z4466 := (m.poolC true [31, 62] [1] 1 0 (by decide))
  have Z4467 := (m.poolC true [31, 62] [2] 0 0 (by decide))
  have Z4468 := (m.poolC true [31, 62] [2] 0 1 (by decide))
  have Z4476 := (m.poolC true [37, 41] [2] 0 1 (by decide))
  have Z4480 := (m.poolC true [37, 42] [2] 0 1 (by decide))
  have Z4484 := (m.poolC true [37, 44] [2] 0 1 (by decide))
  have Z4488 := (m.poolC true [37, 47] [2] 0 1 (by decide))
  have Z4491 := (m.poolC true [37, 49] [2] 0 0 (by decide))
  have Z4492 := (m.poolC true [37, 49] [2] 0 1 (by decide))
  have Z4506 := (m.poolC true [37, 61] [1] 1 0 (by decide))
  have Z4508 := (m.poolC true [37, 61] [2] 0 1 (by decide))
  have Z4512 := (m.poolC true [37, 62] [2] 0 1 (by decide))
  have Z4528 := (m.poolC true [38, 47] [2] 0 1 (by decide))
  have Z4536 := (m.poolC true [38, 50] [2] 0 1 (by decide))
  have Z4548 := (m.poolC true [38, 61] [2] 0 1 (by decide))
  have Z4552 := (m.poolC true [38, 62] [2] 0 1 (by decide))
  have Z4556 := (m.poolC true [41, 42] [2] 0 1 (by decide))
  have Z4560 := (m.poolC true [41, 44] [2] 0 1 (by decide))
  have Z4564 := (m.poolC true [41, 47] [2] 0 1 (by decide))
  have Z4566 := (m.poolC true [41, 49] [1] 1 0 (by decide))
  have Z4567 := (m.poolC true [41, 49] [2] 0 0 (by decide))
  have Z4572 := (m.poolC true [41, 50] [2] 0 1 (by decide))
  have Z4584 := (m.poolC true [41, 61] [2] 0 1 (by decide))
  have Z4586 := (m.poolC true [41, 62] [1] 1 0 (by decide))
  have Z4588 := (m.poolC true [41, 62] [2] 0 1 (by decide))
  have Z4592 := (m.poolC true [42, 44] [2] 0 1 (by decide))
  have Z4596 := (m.poolC true [42, 47] [2] 0 1 (by decide))
  have Z4600 := (m.poolC true [42, 49] [2] 0 1 (by decide))
  have Z4604 := (m.poolC true [42, 50] [2] 0 1 (by decide))
  have Z4614 := (m.poolC true [42, 61] [1] 1 0 (by decide))
  have Z4616 := (m.poolC true [42, 61] [2] 0 1 (by decide))
  have Z4620 := (m.poolC true [42, 62] [2] 0 1 (by decide))
  have Z4624 := (m.poolC true [44, 47] [2] 0 1 (by decide))
  have Z4626 := (m.poolC true [44, 49] [1] 1 0 (by decide))
  have Z4628 := (m.poolC true [44, 49] [2] 0 1 (by decide))
  have Z4632 := (m.poolC true [44, 50] [2] 0 1 (by decide))
  have Z4642 := (m.poolC true [44, 61] [1] 1 0 (by decide))
  have Z4644 := (m.poolC true [44, 61] [2] 0 1 (by decide))
  have Z4648 := (m.poolC true [44, 62] [2] 0 1 (by decide))
  have Z4652 := (m.poolC true [47, 49] [2] 0 1 (by decide))
  have Z4653 := (m.poolC true [47, 50] [1] 0 0 (by decide))
  have Z4656 := (m.poolC true [47, 50] [2] 0 1 (by decide))
  have Z4665 := (m.poolC true [47, 61] [1] 0 0 (by decide))
  have Z4668 := (m.poolC true [47, 61] [2] 0 1 (by decide))
  have Z4669 := (m.poolC true [47, 62] [1] 0 0 (by decide))
  have Z4672 := (m.poolC true [47, 62] [2] 0 1 (by decide))
  have Z4688 := (m.poolC true [49, 61] [2] 0 1 (by decide))
  have Z4690 := (m.poolC true [49, 62] [1] 1 0 (by decide))
  have Z4692 := (m.poolC true [49, 62] [2] 0 1 (by decide))
  have Z4704 := (m.poolC true [50, 61] [2] 0 1 (by decide))
  have Z4708 := (m.poolC true [50, 62] [2] 0 1 (by decide))
  have Z4732 := (m.poolC true [61, 62] [2] 0 1 (by decide))
  have Z5060 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [21, 25, 38] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [21, 28, 38] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [21, 31, 38] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [21, 38, 49] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [21, 38, 61] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [22, 25, 49] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [22, 26, 44] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [22, 28, 31] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [22, 28, 44] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [22, 31, 38] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [22, 31, 44] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [22, 31, 49] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [22, 31, 50] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [22, 31, 62] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [22, 38, 50] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [22, 41, 62] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [25, 28, 38] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [25, 31, 38] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [25, 31, 50] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [25, 37, 38] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [25, 37, 49] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [25, 38, 50] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 38, 61] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [25, 38, 62] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [25, 42, 49] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [26, 28, 38] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 61] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [26, 31, 38] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [26, 31, 50] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [26, 38, 42] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 38, 61] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 61] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [26, 44, 50] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 61] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [28, 31, 38] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [28, 31, 42] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [28, 31, 49] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [28, 31, 50] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [28, 38, 42] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [28, 38, 49] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 38, 61] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [28, 41, 42] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 61] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 61] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 61] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 61, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [31, 37, 49] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [31, 38, 44] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [31, 38, 49] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [31, 38, 50] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [31, 38, 62] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [31, 41, 49] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [31, 41, 50] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [31, 42, 50] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [31, 42, 61] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [31, 44, 50] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 61] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [31, 44, 62] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [31, 47, 50] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [31, 49, 61] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [31, 49, 62] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [31, 50, 61] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [31, 50, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [31, 61, 62] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [37, 38, 49] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [37, 42, 49] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [37, 44, 49] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [38, 41, 62] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [38, 42, 49] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [38, 47, 62] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [38, 49, 50] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [38, 49, 61] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [38, 50, 61] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 61] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [41, 50, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 61] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 61, 62] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 61, 62] [] 0 0 (by decide))
  have Z5895 := (m.poolC false [15] [48, 60] 1 0 (by decide))
  have Z5915 := (m.poolC false [29] [48, 60] 1 0 (by decide))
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
  have Z6018 := (m.poolC false [5, 46] [48] 1 0 (by decide))
  have Z6020 := (m.poolC false [5, 46] [60] 0 1 (by decide))
  have Z6022 := (m.poolC false [5, 51] [48] 1 0 (by decide))
  have Z6026 := (m.poolC false [5, 63] [48] 1 0 (by decide))
  have Z6028 := (m.poolC false [5, 63] [60] 0 1 (by decide))
  have Z6034 := (m.poolC false [6, 10] [48] 1 0 (by decide))
  have Z6038 := (m.poolC false [6, 12] [48] 1 0 (by decide))
  have Z6042 := (m.poolC false [6, 15] [48] 1 0 (by decide))
  have Z6054 := (m.poolC false [6, 23] [48] 1 0 (by decide))
  have Z6062 := (m.poolC false [6, 29] [48] 1 0 (by decide))
  have Z6070 := (m.poolC false [6, 33] [48] 1 0 (by decide))
  have Z6074 := (m.poolC false [6, 34] [48] 1 0 (by decide))
  have Z6078 := (m.poolC false [6, 39] [48] 1 0 (by decide))
  have Z6098 := (m.poolC false [6, 63] [48] 1 0 (by decide))
  have Z6100 := (m.poolC false [6, 63] [60] 0 1 (by decide))
  have Z6106 := (m.poolC false [9, 12] [48] 1 0 (by decide))
  have Z6110 := (m.poolC false [9, 15] [48] 1 0 (by decide))
  have Z6114 := (m.poolC false [9, 17] [48] 1 0 (by decide))
  have Z6118 := (m.poolC false [9, 18] [48] 1 0 (by decide))
  have Z6122 := (m.poolC false [9, 23] [48] 1 0 (by decide))
  have Z6126 := (m.poolC false [9, 27] [48] 1 0 (by decide))
  have Z6130 := (m.poolC false [9, 29] [48] 1 0 (by decide))
  have Z6134 := (m.poolC false [9, 30] [48] 1 0 (by decide))
  have Z6136 := (m.poolC false [9, 30] [60] 0 1 (by decide))
  have Z6138 := (m.poolC false [9, 33] [48] 1 0 (by decide))
  have Z6142 := (m.poolC false [9, 34] [48] 1 0 (by decide))
  have Z6146 := (m.poolC false [9, 39] [48] 1 0 (by decide))
  have Z6150 := (m.poolC false [9, 43] [48] 1 0 (by decide))
  have Z6158 := (m.poolC false [9, 46] [48] 1 0 (by decide))
  have Z6160 := (m.poolC false [9, 46] [60] 0 1 (by decide))
  have Z6162 := (m.poolC false [9, 51] [48] 1 0 (by decide))
  have Z6166 := (m.poolC false [9, 63] [48] 1 0 (by decide))
  have Z6170 := (m.poolC false [10, 12] [48] 1 0 (by decide))
  have Z6174 := (m.poolC false [10, 15] [48] 1 0 (by decide))
  have Z6178 := (m.poolC false [10, 17] [48] 1 0 (by decide))
  have Z6182 := (m.poolC false [10, 18] [48] 1 0 (by decide))
  have Z6186 := (m.poolC false [10, 23] [48] 1 0 (by decide))
  have Z6190 := (m.poolC false [10, 27] [48] 1 0 (by decide))
  have Z6194 := (m.poolC false [10, 29] [48] 1 0 (by decide))
  have Z6197 := (m.poolC false [10, 30] [48] 0 0 (by decide))
  have Z6198 := (m.poolC false [10, 30] [48] 1 0 (by decide))
  have Z6202 := (m.poolC false [10, 33] [48] 1 0 (by decide))
  have Z6206 := (m.poolC false [10, 34] [48] 1 0 (by decide))
  have Z6210 := (m.poolC false [10, 39] [48] 1 0 (by decide))
  have Z6213 := (m.poolC false [10, 43] [48] 0 0 (by decide))
  have Z6214 := (m.poolC false [10, 43] [48] 1 0 (by decide))
  have Z6222 := (m.poolC false [10, 46] [48] 1 0 (by decide))
  have Z6224 := (m.poolC false [10, 46] [60] 0 1 (by decide))
  have Z6226 := (m.poolC false [10, 51] [48] 1 0 (by decide))
  have Z6234 := (m.poolC false [12, 15] [48] 1 0 (by decide))
  have Z6238 := (m.poolC false [12, 17] [48] 1 0 (by decide))
  have Z6250 := (m.poolC false [12, 27] [48] 1 0 (by decide))
  have Z6254 := (m.poolC false [12, 29] [48] 1 0 (by decide))
  have Z6258 := (m.poolC false [12, 30] [48] 1 0 (by decide))
  have Z6262 := (m.poolC false [12, 33] [48] 1 0 (by decide))
  have Z6266 := (m.poolC false [12, 34] [48] 1 0 (by decide))
  have Z6270 := (m.poolC false [12, 39] [48] 1 0 (by decide))
  have Z6274 := (m.poolC false [12, 43] [48] 1 0 (by decide))
  have Z6282 := (m.poolC false [12, 46] [48] 1 0 (by decide))
  have Z6284 := (m.poolC false [12, 46] [60] 0 1 (by decide))
  have Z6286 := (m.poolC false [12, 51] [48] 1 0 (by decide))
  have Z6290 := (m.poolC false [12, 63] [48] 1 0 (by decide))
  have Z6294 := (m.poolC false [15, 17] [48] 1 0 (by decide))
  have Z6298 := (m.poolC false [15, 18] [48] 1 0 (by decide))
  have Z6302 := (m.poolC false [15, 23] [48] 1 0 (by decide))
  have Z6306 := (m.poolC false [15, 27] [48] 1 0 (by decide))
  have Z6310 := (m.poolC false [15, 29] [48] 1 0 (by decide))
  have Z6313 := (m.poolC false [15, 30] [48] 0 0 (by decide))
  have Z6314 := (m.poolC false [15, 30] [48] 1 0 (by decide))
  have Z6316 := (m.poolC false [15, 30] [60] 0 1 (by decide))
  have Z6318 := (m.poolC false [15, 33] [48] 1 0 (by decide))
  have Z6322 := (m.poolC false [15, 34] [48] 1 0 (by decide))
  have Z6326 := (m.poolC false [15, 39] [48] 1 0 (by decide))
  have Z6330 := (m.poolC false [15, 43] [48] 1 0 (by decide))
  have Z6338 := (m.poolC false [15, 46] [48] 1 0 (by decide))
  have Z6340 := (m.poolC false [15, 46] [60] 0 1 (by decide))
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
  have Z6382 := (m.poolC false [17, 43] [48] 1 0 (by decide))
  have Z6390 := (m.poolC false [17, 46] [48] 1 0 (by decide))
  have Z6392 := (m.poolC false [17, 46] [60] 0 1 (by decide))
  have Z6394 := (m.poolC false [17, 51] [48] 1 0 (by decide))
  have Z6398 := (m.poolC false [17, 63] [48] 1 0 (by decide))
  have Z6400 := (m.poolC false [17, 63] [60] 0 1 (by decide))
  have Z6402 := (m.poolC false [18, 23] [48] 1 0 (by decide))
  have Z6406 := (m.poolC false [18, 27] [48] 1 0 (by decide))
  have Z6410 := (m.poolC false [18, 29] [48] 1 0 (by decide))
  have Z6412 := (m.poolC false [18, 29] [60] 0 1 (by decide))
  have Z6414 := (m.poolC false [18, 30] [48] 1 0 (by decide))
  have Z6416 := (m.poolC false [18, 30] [60] 0 1 (by decide))
  have Z6418 := (m.poolC false [18, 33] [48] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 34] [48] 1 0 (by decide))
  have Z6426 := (m.poolC false [18, 39] [48] 1 0 (by decide))
  have Z6430 := (m.poolC false [18, 43] [48] 1 0 (by decide))
  have Z6437 := (m.poolC false [18, 46] [48] 0 0 (by decide))
  have Z6439 := (m.poolC false [18, 46] [60] 0 0 (by decide))
  have Z6440 := (m.poolC false [18, 46] [60] 0 1 (by decide))
  have Z6442 := (m.poolC false [18, 51] [48] 1 0 (by decide))
  have Z6446 := (m.poolC false [18, 63] [48] 1 0 (by decide))
  have Z6448 := (m.poolC false [18, 63] [60] 0 1 (by decide))
  have Z6454 := (m.poolC false [23, 29] [48] 1 0 (by decide))
  have Z6456 := (m.poolC false [23, 29] [60] 0 1 (by decide))
  have Z6462 := (m.poolC false [23, 33] [48] 1 0 (by decide))
  have Z6466 := (m.poolC false [23, 34] [48] 1 0 (by decide))
  have Z6470 := (m.poolC false [23, 39] [48] 1 0 (by decide))
  have Z6474 := (m.poolC false [23, 43] [48] 1 0 (by decide))
  have Z6482 := (m.poolC false [23, 46] [48] 1 0 (by decide))
  have Z6486 := (m.poolC false [23, 51] [48] 1 0 (by decide))
  have Z6492 := (m.poolC false [23, 63] [60] 0 1 (by decide))
  have Z6494 := (m.poolC false [27, 29] [48] 1 0 (by decide))
  have Z6498 := (m.poolC false [27, 30] [48] 1 0 (by decide))
  have Z6502 := (m.poolC false [27, 33] [48] 1 0 (by decide))
  have Z6510 := (m.poolC false [27, 39] [48] 1 0 (by decide))
  have Z6522 := (m.poolC false [27, 46] [48] 1 0 (by decide))
  have Z6524 := (m.poolC false [27, 46] [60] 0 1 (by decide))
  have Z6526 := (m.poolC false [27, 51] [48] 1 0 (by decide))
  have Z6534 := (m.poolC false [29, 30] [48] 1 0 (by decide))
  have Z6538 := (m.poolC false [29, 33] [48] 1 0 (by decide))
  have Z6542 := (m.poolC false [29, 34] [48] 1 0 (by decide))
  have Z6544 := (m.poolC false [29, 34] [60] 0 1 (by decide))
  have Z6546 := (m.poolC false [29, 39] [48] 1 0 (by decide))
  have Z6550 := (m.poolC false [29, 43] [48] 1 0 (by decide))
  have Z6562 := (m.poolC false [29, 51] [48] 1 0 (by decide))
  have Z6564 := (m.poolC false [29, 51] [60] 0 1 (by decide))
  have Z6566 := (m.poolC false [29, 63] [48] 1 0 (by decide))
  have Z6568 := (m.poolC false [29, 63] [60] 0 1 (by decide))
  have Z6570 := (m.poolC false [30, 33] [48] 1 0 (by decide))
  have Z6576 := (m.poolC false [30, 34] [60] 0 1 (by decide))
  have Z6578 := (m.poolC false [30, 39] [48] 1 0 (by decide))
  have Z6580 := (m.poolC false [30, 39] [60] 0 1 (by decide))
  have Z6581 := (m.poolC false [30, 43] [48] 0 0 (by decide))
  have Z6582 := (m.poolC false [30, 43] [48] 1 0 (by decide))
  have Z6584 := (m.poolC false [30, 43] [60] 0 1 (by decide))
  have Z6590 := (m.poolC false [30, 46] [48] 1 0 (by decide))
  have Z6592 := (m.poolC false [30, 46] [60] 0 1 (by decide))
  have Z6594 := (m.poolC false [30, 51] [48] 1 0 (by decide))
  have Z6596 := (m.poolC false [30, 51] [60] 0 1 (by decide))
  have Z6602 := (m.poolC false [33, 34] [48] 1 0 (by decide))
  have Z6606 := (m.poolC false [33, 39] [48] 1 0 (by decide))
  have Z6610 := (m.poolC false [33, 43] [48] 1 0 (by decide))
  have Z6618 := (m.poolC false [33, 46] [48] 1 0 (by decide))
  have Z6622 := (m.poolC false [33, 51] [48] 1 0 (by decide))
  have Z6626 := (m.poolC false [33, 63] [48] 1 0 (by decide))
  have Z6628 := (m.poolC false [33, 63] [60] 0 1 (by decide))
  have Z6630 := (m.poolC false [34, 39] [48] 1 0 (by decide))
  have Z6634 := (m.poolC false [34, 43] [48] 1 0 (by decide))
  have Z6642 := (m.poolC false [34, 46] [48] 1 0 (by decide))
  have Z6644 := (m.poolC false [34, 46] [60] 0 1 (by decide))
  have Z6646 := (m.poolC false [34, 51] [48] 1 0 (by decide))
  have Z6650 := (m.poolC false [34, 63] [48] 1 0 (by decide))
  have Z6652 := (m.poolC false [34, 63] [60] 0 1 (by decide))
  have Z6654 := (m.poolC false [39, 43] [48] 1 0 (by decide))
  have Z6662 := (m.poolC false [39, 46] [48] 1 0 (by decide))
  have Z6664 := (m.poolC false [39, 46] [60] 0 1 (by decide))
  have Z6666 := (m.poolC false [39, 51] [48] 1 0 (by decide))
  have Z6670 := (m.poolC false [39, 63] [48] 1 0 (by decide))
  have Z6678 := (m.poolC false [43, 46] [48] 1 0 (by decide))
  have Z6680 := (m.poolC false [43, 46] [60] 0 1 (by decide))
  have Z6682 := (m.poolC false [43, 51] [48] 1 0 (by decide))
  have Z6686 := (m.poolC false [43, 63] [48] 1 0 (by decide))
  have Z6688 := (m.poolC false [43, 63] [60] 0 1 (by decide))
  have Z6702 := (m.poolC false [46, 51] [48] 1 0 (by decide))
  have Z6704 := (m.poolC false [46, 51] [60] 0 1 (by decide))
  have Z6708 := (m.poolC false [46, 63] [60] 0 1 (by decide))
  have Z6710 := (m.poolC false [51, 63] [48] 1 0 (by decide))
  have Z6712 := (m.poolC false [51, 63] [60] 0 1 (by decide))
  have Z6713 := (m.poolC false [5, 6, 9] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [5, 9, 30] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [5, 9, 63] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [5, 10, 12] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [5, 10, 15] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [5, 10, 30] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [5, 10, 46] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [5, 12, 15] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [5, 12, 46] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [5, 15, 46] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [5, 17, 30] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [5, 17, 46] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [5, 18, 46] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [5, 23, 30] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [5, 23, 46] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [5, 29, 30] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [5, 29, 46] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [5, 29, 63] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [5, 30, 33] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [5, 30, 43] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [5, 30, 46] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [5, 30, 63] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [5, 34, 46] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [5, 43, 46] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [5, 46, 63] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [6, 9, 10] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [6, 9, 12] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [6, 9, 15] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [6, 9, 46] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [6, 9, 63] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [6, 10, 12] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [6, 10, 15] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [6, 10, 18] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [6, 10, 23] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [6, 10, 27] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [6, 10, 29] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [6, 10, 30] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [6, 10, 33] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [6, 10, 39] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [6, 10, 43] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [6, 10, 46] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [6, 10, 63] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [6, 12, 15] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [6, 12, 23] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [6, 12, 27] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [6, 12, 29] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [6, 12, 30] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [6, 12, 33] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [6, 12, 39] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [6, 12, 43] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [6, 12, 46] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [6, 12, 63] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [6, 15, 17] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [6, 15, 27] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [6, 15, 29] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [6, 15, 30] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [6, 15, 33] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [6, 15, 43] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [6, 15, 46] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [6, 18, 29] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [6, 18, 30] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [6, 18, 46] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [6, 18, 63] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [6, 23, 29] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [6, 23, 30] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [6, 27, 63] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [6, 29, 30] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [6, 29, 46] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [6, 29, 63] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [6, 30, 39] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [6, 30, 43] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [6, 30, 46] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [6, 30, 63] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [6, 33, 46] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [6, 33, 63] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [6, 34, 46] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [6, 34, 63] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [6, 39, 46] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [6, 43, 46] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [6, 43, 63] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [6, 46, 51] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [6, 46, 63] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [6, 51, 63] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 10, 12] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [9, 10, 17] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 29] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 10, 30] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 10, 46] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [9, 12, 15] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [9, 12, 17] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [9, 12, 46] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [9, 12, 51] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 15, 46] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [9, 17, 46] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [9, 18, 30] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [9, 18, 46] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 29, 30] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 29, 43] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 29, 46] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 29, 63] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [9, 30, 46] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [9, 33, 46] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 34, 46] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [9, 39, 46] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [9, 43, 46] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 43, 63] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 46, 63] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [10, 12, 15] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [10, 12, 17] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [10, 12, 23] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [10, 12, 27] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [10, 12, 29] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [10, 12, 33] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [10, 12, 39] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [10, 12, 43] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [10, 12, 46] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [10, 12, 51] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [10, 12, 63] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [10, 15, 17] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 29] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [10, 15, 30] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [10, 15, 33] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [10, 15, 46] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [10, 15, 63] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [10, 17, 39] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [10, 17, 43] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [10, 17, 46] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [10, 18, 30] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [10, 18, 46] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [10, 23, 29] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [10, 23, 30] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [10, 23, 46] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [10, 23, 63] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 29, 30] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 29, 43] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 29, 46] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 29, 63] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [10, 30, 33] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [10, 30, 39] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [10, 30, 51] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [10, 30, 63] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [10, 33, 43] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [10, 33, 46] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [10, 34, 63] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [10, 39, 46] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [10, 39, 63] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [10, 43, 46] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [10, 43, 63] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [10, 46, 51] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [10, 46, 63] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [12, 15, 17] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 29] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [12, 15, 33] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [12, 15, 46] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [12, 15, 51] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [12, 15, 63] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [12, 17, 23] [] 0 0 (by decide))
  have Z7315 := (m.poolC false [12, 17, 43] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [12, 17, 46] [] 0 0 (by decide))
  have Z7329 := (m.poolC false [12, 18, 46] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 23, 29] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [12, 23, 30] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [12, 23, 46] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [12, 23, 63] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [12, 27, 46] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [12, 29, 30] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [12, 29, 46] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [12, 29, 63] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [12, 30, 33] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [12, 30, 39] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [12, 30, 43] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 30, 46] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [12, 30, 51] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [12, 30, 63] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [12, 33, 51] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [12, 34, 46] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [12, 39, 46] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [12, 39, 51] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [12, 39, 63] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [12, 43, 46] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [12, 43, 51] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [12, 43, 63] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [12, 46, 51] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [12, 46, 63] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [15, 17, 30] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [15, 17, 33] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [15, 17, 46] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [15, 18, 30] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [15, 18, 46] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 23, 29] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [15, 23, 30] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [15, 23, 46] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [15, 23, 63] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 29, 30] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 29, 46] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 29, 51] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 29, 63] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [15, 30, 33] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 30, 43] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 30, 46] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 30, 51] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [15, 30, 63] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [15, 34, 46] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 39, 46] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [15, 43, 46] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 43, 63] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 46, 51] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [15, 46, 63] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 30] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 18, 46] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 23, 46] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [17, 27, 46] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 29, 30] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 29, 46] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 29, 63] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 30, 46] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 30, 63] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 33, 63] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [17, 34, 46] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [17, 43, 46] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [17, 43, 63] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 23, 29] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [18, 23, 46] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 29, 30] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 29, 46] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 29, 63] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [18, 30, 33] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [18, 30, 46] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 30, 51] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 30, 63] [] 0 0 (by decide))
  have Z7609 := (m.poolC false [18, 33, 46] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [18, 33, 63] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 34, 46] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [18, 39, 46] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [18, 43, 46] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 27, 29] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [23, 27, 46] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 29, 30] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [23, 29, 34] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 29, 39] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 29, 43] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [23, 29, 46] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [23, 29, 51] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 29, 63] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 30, 46] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 30, 63] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [23, 34, 46] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 34, 63] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 39, 46] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [23, 43, 46] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 43, 63] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 46, 63] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [27, 29, 30] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [27, 29, 46] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [27, 29, 63] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [27, 30, 46] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [27, 39, 46] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [27, 43, 63] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [27, 46, 63] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [29, 30, 33] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [29, 30, 34] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [29, 30, 39] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [29, 30, 43] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [29, 30, 46] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [29, 30, 51] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [29, 30, 63] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [29, 33, 63] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [29, 34, 63] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [29, 39, 63] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [29, 43, 46] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [29, 43, 63] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [29, 46, 63] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [29, 51, 63] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [30, 33, 46] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [30, 33, 63] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [30, 34, 46] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [30, 39, 46] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [30, 39, 63] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [30, 43, 46] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [30, 43, 63] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [30, 46, 63] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [33, 34, 46] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [33, 34, 63] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [33, 43, 46] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [34, 46, 51] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [39, 43, 46] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [39, 46, 51] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [39, 46, 63] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [43, 46, 51] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [43, 46, 63] [] 0 0 (by decide))
  intro h15 h32 h47 h64 h77 h78 h91 h96 h102 h110 h112 h116 h120 h124
  have u15 := posOk (f:=f) (i:=15) ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mpr h15)
  have u32 := negOk (f:=f) (i:=32) (fun eq => h32 ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mp eq))
  have u47 := negOk (f:=f) (i:=47) (fun eq => h47 ((cell (p:=z) (x:=46) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u77 := negOk (f:=f) (i:=77) (fun eq => h77 ((cell (p:=z) (x:=12) (s:=1) (by decide) (by decide)).mp eq))
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u110 := posOk (f:=f) (i:=110) ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mpr h110)
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
  have u1 := Z1
  have u65 := Z2
  have u4 := Z141
  have u68 := Z142
  have u14 := (R u78 Z652 78)
  have u79 := (R u15 Z705 15)
  have u46 := (R u110 Z2348 110)
  have u53 := Z2719
  have u117 := Z2720
  have u56 := (R u120 Z2859 120)
  have u57 := Z2912
  have u121 := Z2913
  have u60 := (R u124 Z3052 124)
  have good : Claims4 f s26114 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),(R (R Z4431 u32 32) u96 96),(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R u117 Z1059 117),Z5738,(R u117 Z1059 117),(R u117 Z1059 117)⟩,⟨Z2023,Z6911,Z2023,Z2023⟩,⟨(R u121 Z2982 121),(R Z7620 u47 47),(R u121 Z2982 121),(R u121 Z2982 121)⟩⟩,⟨⟨(R u68 Z172 68),(R Z4653 u112 112),(R u68 Z172 68),(R u68 Z172 68)⟩,⟨(R Z1203 u32 32),(R Z6166 u64 64),(R Z1203 u32 32),(R Z1203 u32 32)⟩,⟨Z2236,Z7073,Z2236,Z2236⟩,⟨Z3337,Z7818,Z3337,Z3337⟩⟩,⟨⟨(R Z436 u77 77),(R (R Z5341 u32 32) u96 96),(R Z436 u77 77),(R Z436 u77 77)⟩,⟨Z1450,Z6412,Z1450,Z1450⟩,⟨(R Z2610 u116 116),(R Z7263 u116 116),(R Z2610 u116 116),(R Z2610 u116 116)⟩,Z3677⟩,⟨⟨Z758,Z5533,Z758,Z758⟩,⟨(R Z1763 u102 102),Z6654,(R Z1763 u102 102),(R Z1763 u102 102)⟩,⟨(R u120 (R u117 Z2834 117) 120),Z7428,(R u120 (R u117 Z2834 117) 120),(R u120 (R u117 Z2834 117) 120)⟩,Z3883⟩⟩,⟨⟨⟨(R u65 Z27 65),(R (R Z4449 u32 32) u96 96),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z1101,Z5895,Z1101,Z1101⟩,⟨(R u57 Z2086 57),Z6935,(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨(R u124 Z3088 124),(R Z7666 u64 64),(R u124 Z3088 124),(R u124 Z3088 124)⟩⟩,⟨⟨(R Z254 u14 14),(R Z5088 u91 91),(R Z254 u14 14),(R Z254 u14 14)⟩,⟨(R u57 Z1250 57),(R Z6224 u47 47),(R u57 Z1250 57),(R u57 Z1250 57)⟩,⟨(R u124 Z2278 124),(R Z7155 u47 47),(R u124 Z2278 124),(R u124 Z2278 124)⟩,Z3415⟩,⟨⟨(R Z541 u79 79),Z5376,(R Z541 u79 79),(R Z541 u79 79)⟩,⟨Z1505,Z6466,Z1505,Z1505⟩,⟨(R (R Z2692 u56 56) u60 60),(R Z7296 u77 77),(R (R Z2692 u56 56) u60 60),(R (R Z2692 u56 56) u60 60)⟩,Z3727⟩,⟨⟨Z888,(R (R (R Z5590 u32 32) u96 96) u102 102),Z888,Z888⟩,⟨Z1817,Z6734,Z1817,Z1817⟩,⟨(R u120 (R Z2906 u116 116) 120),(R Z7476 u47 47),(R u120 (R Z2906 u116 116) 120),(R u120 (R Z2906 u116 116) 120)⟩,Z4214⟩⟩,⟨⟨⟨Z88,(R Z4492 u102 102),Z88,Z88⟩,⟨Z1123,Z6010,Z1123,Z1123⟩,⟨Z2151,(R Z6981 u64 64),Z2151,Z2151⟩,⟨(R u121 (R u117 Z3136 117) 121),(R Z7726 u64 64),(R u121 (R u117 Z3136 117) 121),(R u121 (R u117 Z3136 117) 121)⟩⟩,⟨⟨Z334,Z5148,Z334,Z334⟩,⟨Z1313,Z6298,Z1313,Z1313⟩,⟨(R u110 (R u78 Z2384 78) 110),(R (R Z7187 u64 64) u77 77),(R u110 (R u78 Z2384 78) 110),(R u110 (R u78 Z2384 78) 110)⟩,Z3531⟩,⟨⟨(R u68 Z577 68),(R (R (R Z5432 u32 32) u91 91) u96 96),(R u68 Z577 68),(R u68 Z577 68)⟩,⟨Z1566,Z6544,Z1566,Z1566⟩,⟨(R u117 Z2741 117),(R (R Z7342 u64 64) u77 77),(R u117 Z2741 117),(R u117 Z2741 117)⟩,Z3780⟩,⟨⟨Z938,(R (R Z5612 u32 32) u96 96),Z938,Z938⟩,⟨(R u68 Z1859 68),Z6797,(R u68 Z1859 68),(R u68 Z1859 68)⟩,⟨(R u57 Z2929 57),(R Z7510 u116 116),(R u57 Z2929 57),(R u57 Z2929 57)⟩,(R Z4314 u91 91)⟩⟩,⟨⟨⟨(R u4 Z155 4),Z4588,(R u4 Z155 4),(R u4 Z155 4)⟩,⟨Z1160,(R Z6106 u77 77),Z1160,Z1160⟩,⟨Z2186,(R Z7030 u64 64),Z2186,Z2186⟩,⟨(R Z3233 u64 64),(R Z7773 u47 47),(R Z3233 u64 64),(R Z3233 u64 64)⟩⟩,⟨⟨(R u68 Z372 68),(R (R Z5242 u32 32) u96 96),(R u68 Z372 68),(R u68 Z372 68)⟩,⟨Z1340,Z6354,Z1340,Z1340⟩,⟨Z2507,Z7218,Z2507,Z2507⟩,Z3591⟩,⟨⟨(R u110 (R u78 Z694 78) 110),(R Z5479 u91 91),(R u110 (R u78 Z694 78) 110),(R u110 (R u78 Z694 78) 110)⟩,⟨(R u65 Z1689 65),(R Z6594 u116 116),(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨(R u53 Z2762 53),(R (R Z7389 u47 47) u77 77),(R u53 Z2762 53),(R u53 Z2762 53)⟩,Z3840⟩,⟨⟨(R u4 Z987 4),(R (R (R Z5637 u32 32) u96 96) u112 112),(R u4 Z987 4),(R u4 Z987 4)⟩,⟨(R Z1948 u46 46),(R Z6866 u47 47),(R Z1948 u46 46),(R Z1948 u46 46)⟩,⟨(R u121 Z2945 121),(R Z7576 u116 116),(R u121 Z2945 121),(R u121 Z2945 121)⟩,(R Z4374 u102 102)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),(R (R Z4437 u32 32) u96 96),(R u1 Z11 1),(R u1 Z11 1)⟩,⟨(R u117 Z1067 117),(R Z5773 u112 112),(R u117 Z1067 117),(R u117 Z1067 117)⟩,⟨Z2027,(R Z6917 u77 77),Z2027,Z2027⟩,⟨(R u57 Z3012 57),(R Z7641 u116 116),(R u57 Z3012 57),(R u57 Z3012 57)⟩⟩,⟨⟨(R u1 Z176 1),(R Z4669 u112 112),(R u1 Z176 1),(R u1 Z176 1)⟩,⟨Z1209,Z6182,Z1209,Z1209⟩,⟨Z2240,Z7087,Z2240,Z2240⟩,⟨Z3352,(R Z7824 u47 47),Z3352,Z3352⟩⟩,⟨⟨Z464,(R (R (R Z5345 u32 32) u96 96) u112 112),Z464,Z464⟩,⟨Z1472,Z6422,Z1472,Z1472⟩,⟨Z2635,(R Z7270 u116 116),Z2635,Z2635⟩,Z3686⟩,⟨⟨(R u1 Z814 1),Z5549,(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z1787,(R Z6670 u64 64),Z1787,Z1787⟩,⟨(R u117 Z2844 117),Z7444,(R u117 Z2844 117),(R u117 Z2844 117)⟩,(R (R Z3922 u32 32) u96 96)⟩⟩,⟨⟨⟨(R u65 Z31 65),(R (R Z4462 u32 32) u96 96),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z1105,Z5962,Z1105,Z1105⟩,⟨(R u121 Z2115 121),Z6940,(R u121 Z2115 121),(R u121 Z2115 121)⟩,⟨(R u124 Z3097 124),(R Z7677 u64 64),(R u124 Z3097 124),(R u124 Z3097 124)⟩⟩,⟨⟨(R Z277 u102 102),(R (R (R Z5115 u32 32) u96 96) u102 102),(R Z277 u102 102),(R Z277 u102 102)⟩,⟨(R u121 Z1279 121),(R Z6250 u77 77),(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨Z2295,(R (R Z7171 u47 47) u64 64),Z2295,Z2295⟩,Z3422⟩,⟨⟨Z546,Z5389,Z546,Z546⟩,⟨Z1531,(R Z6486 u116 116),Z1531,Z1531⟩,⟨(R u53 Z2725 53),(R Z7301 u77 77),(R u53 Z2725 53),(R u53 Z2725 53)⟩,Z3735⟩,⟨⟨Z897,(R (R (R Z5597 u32 32) u96 96) u102 102),Z897,Z897⟩,⟨(R u4 Z1827 4),(R Z6748 u77 77),(R u4 Z1827 4),(R u4 Z1827 4)⟩,⟨(R u120 (R Z2910 u116 116) 120),(R Z7481 u116 116),(R u120 (R Z2910 u116 116) 120),(R u120 (R Z2910 u116 116) 120)⟩,(R (R Z4262 u32 32) u96 96)⟩⟩,⟨⟨⟨(R u4 (R u1 Z92 1) 4),(R Z4528 u112 112),(R u4 (R u1 Z92 1) 4),(R u4 (R u1 Z92 1) 4)⟩,⟨Z1127,(R Z6026 u64 64),Z1127,Z1127⟩,⟨(R Z2161 u46 46),(R Z7000 u64 64),(R Z2161 u46 46),(R Z2161 u46 46)⟩,⟨Z3158,Z7735,Z3158,Z3158⟩⟩,⟨⟨(R u4 Z341 4),Z5202,(R u4 Z341 4),(R u4 Z341 4)⟩,⟨Z1319,Z6313,Z1319,Z1319⟩,⟨Z2439,Z7193,Z2439,Z2439⟩,Z3546⟩,⟨⟨(R u68 Z586 68),(R (R (R (R Z5436 u32 32) u91 91) u96 96) u112 112),(R u68 Z586 68),(R u68 Z586 68)⟩,⟨(R u15 Z1570 15),(R Z6564 u116 116),(R u15 Z1570 15),(R u15 Z1570 15)⟩,⟨(R u117 Z2745 117),(R (R Z7361 u64 64) u77 77),(R u117 Z2745 117),(R u117 Z2745 117)⟩,Z3789⟩,⟨⟨Z966,(R (R (R Z5618 u32 32) u96 96) u112 112),Z966,Z966⟩,⟨(R u53 Z1874 53),Z6819,(R u53 Z1874 53),(R u53 Z1874 53)⟩,⟨(R u121 Z2933 121),Z7522,(R u121 Z2933 121),(R u121 Z2933 121)⟩,(R (R Z4322 u91 91) u102 102)⟩⟩,⟨⟨⟨(R u68 Z160 68),Z4604,(R u68 Z160 68),(R u68 Z160 68)⟩,⟨Z1165,Z6122,Z1165,Z1165⟩,⟨(R Z2212 u47 47),(R Z7037 u77 77),(R Z2212 u47 47),(R Z2212 u47 47)⟩,⟨Z3247,(R Z7786 u64 64),Z3247,Z3247⟩⟩,⟨⟨(R u68 Z379 68),Z5276,(R u68 Z379 68),(R u68 Z379 68)⟩,⟨Z1363,Z6370,Z1363,Z1363⟩,⟨(R u121 (R u117 Z2538 117) 121),Z7229,(R u121 (R u117 Z2538 117) 121),(R u121 (R u117 Z2538 117) 121)⟩,Z3596⟩,⟨⟨(R u110 (R u78 Z698 78) 110),(R Z5501 u91 91),(R u110 (R u78 Z698 78) 110),(R u110 (R u78 Z698 78) 110)⟩,⟨(R u65 Z1700 65),Z6610,(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨(R u120 (R u117 Z2783 117) 120),(R (R (R Z7396 u47 47) u64 64) u77 77),(R u120 (R u117 Z2783 117) 120),(R u120 (R u117 Z2783 117) 120)⟩,Z3866⟩,⟨⟨(R u68 Z1002 68),(R (R Z5646 u32 32) u96 96),(R u68 Z1002 68),(R u68 Z1002 68)⟩,⟨(R Z1998 u47 47),(R Z6885 u77 77),(R Z1998 u47 47),(R Z1998 u47 47)⟩,⟨(R u57 Z2953 57),(R Z7586 u116 116),(R u57 Z2953 57),(R u57 Z2953 57)⟩,(R Z4393 u112 112)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R (R (R Z4441 u32 32) u96 96) u112 112),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z1079,Z5802,Z1079,Z1079⟩,⟨Z2032,(R Z6923 u77 77),Z2032,Z2032⟩,⟨(R u124 (R u121 Z3026 121) 124),Z7645,(R u124 (R u121 Z3026 121) 124),(R u124 (R u121 Z3026 121) 124)⟩⟩,⟨⟨(R u65 Z208 65),Z4692,(R u65 Z208 65),(R u65 Z208 65)⟩,⟨(R u120 Z1218 120),Z6197,(R u120 Z1218 120),(R u120 Z1218 120)⟩,⟨Z2253,Z7108,Z2253,Z2253⟩,⟨Z3359,(R (R Z7840 u47 47) u116 116),Z3359,Z3359⟩⟩,⟨⟨Z476,(R (R Z5351 u32 32) u96 96),Z476,Z476⟩,⟨Z1478,(R Z6439 u47 47),Z1478,Z1478⟩,⟨(R Z2660 u116 116),(R Z7281 u116 116),(R Z2660 u116 116),(R Z2660 u116 116)⟩,Z3707⟩,⟨⟨(R u65 Z849 65),(R Z5570 u112 112),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1797,(R Z6686 u64 64),Z1797,Z1797⟩,⟨(R u117 Z2848 117),Z7453,(R u117 Z2848 117),(R u117 Z2848 117)⟩,Z4150⟩⟩,⟨⟨⟨(R u4 (R u1 Z36 1) 4),(R (R Z4466 u32 32) u96 96),(R u4 (R u1 Z36 1) 4),(R u4 (R u1 Z36 1) 4)⟩,⟨Z1114,Z5978,Z1114,Z1114⟩,⟨(R u121 Z2123 121),(R Z6958 u64 64),(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨(R u124 (R Z3102 u116 116) 124),(R (R Z7687 u64 64) u116 116),(R u124 (R Z3102 u116 116) 124),(R u124 (R Z3102 u116 116) 124)⟩⟩,⟨⟨Z304,(R (R Z5119 u32 32) u96 96),Z304,Z304⟩,⟨Z1293,(R Z6266 u77 77),Z1293,Z1293⟩,⟨(R Z2320 u46 46),(R Z7177 u77 77),(R Z2320 u46 46),(R Z2320 u46 46)⟩,Z3445⟩,⟨⟨(R u4 Z555 4),(R (R (R Z5418 u32 32) u91 91) u96 96),(R u4 Z555 4),(R u4 Z555 4)⟩,⟨(R u78 Z1536 78),Z6502,(R u78 Z1536 78),(R u78 Z1536 78)⟩,⟨(R u53 Z2731 53),(R (R Z7306 u64 64) u77 77),(R u53 Z2731 53),(R u53 Z2731 53)⟩,Z3741⟩,⟨⟨Z911,(R (R Z5602 u32 32) u96 96),Z911,Z911⟩,⟨(R u4 Z1834 4),(R Z6764 u77 77),(R u4 Z1834 4),(R u4 Z1834 4)⟩,⟨(R u57 Z2917 57),Z7492,(R u57 Z2917 57),(R u57 Z2917 57)⟩,Z4282⟩⟩,⟨⟨⟨(R u68 (R u65 Z118 65) 68),Z4556,(R u68 (R u65 Z118 65) 68),(R u68 (R u65 Z118 65) 68)⟩,⟨Z1135,Z6042,Z1135,Z1135⟩,⟨(R u110 Z2167 110),(R Z7008 u64 64),(R u110 Z2167 110),(R u110 Z2167 110)⟩,⟨(R (R Z3182 u46 46) u64 64),(R Z7740 u64 64),(R (R Z3182 u46 46) u64 64),(R (R Z3182 u46 46) u64 64)⟩⟩,⟨⟨(R u4 Z351 4),(R (R Z5222 u32 32) u96 96),(R u4 Z351 4),(R u4 Z351 4)⟩,⟨Z1329,Z6322,Z1329,Z1329⟩,⟨(R (R Z2449 u79 79) u112 112),(R Z7199 u47 47),(R (R Z2449 u79 79) u112 112),(R (R Z2449 u79 79) u112 112)⟩,Z3563⟩,⟨⟨(R u68 Z592 68),(R (R (R Z5442 u32 32) u91 91) u96 96),(R u68 Z592 68),(R u68 Z592 68)⟩,⟨Z1594,Z6576,Z1594,Z1594⟩,⟨(R u117 Z2750 117),(R (R Z7367 u47 47) u77 77),(R u117 Z2750 117),(R u117 Z2750 117)⟩,Z3803⟩,⟨⟨Z970,(R (R (R Z5625 u32 32) u96 96) u112 112),Z970,Z970⟩,⟨(R u117 Z1911 117),(R Z6828 u64 64),(R u117 Z1911 117),(R u117 Z1911 117)⟩,⟨(R u121 Z2937 121),(R Z7538 u64 64),(R u121 Z2937 121),(R u121 Z2937 121)⟩,(R Z4346 u91 91)⟩⟩,⟨⟨⟨(R u68 Z164 68),(R Z4624 u112 112),(R u68 Z164 68),(R u68 Z164 68)⟩,⟨Z1174,Z6136,Z1174,Z1174⟩,⟨Z2221,Z7044,Z2221,Z2221⟩,⟨Z3260,(R Z7800 u47 47),Z3260,Z3260⟩⟩,⟨⟨(R u1 Z395 1),(R Z5318 u91 91),(R u1 Z395 1),(R u1 Z395 1)⟩,⟨Z1397,(R Z6390 u47 47),Z1397,Z1397⟩,⟨Z2560,Z7248,Z2560,Z2560⟩,Z3637⟩,⟨⟨(R u15 Z708 15),(R (R Z5512 u32 32) u96 96),(R u15 Z708 15),(R u15 Z708 15)⟩,⟨Z1729,(R Z6628 u64 64),Z1729,Z1729⟩,⟨Z2806,Z7403,Z2806,Z2806⟩,Z3875⟩,⟨⟨(R u68 Z1013 68),(R Z5671 u102 102),(R u68 Z1013 68),(R u68 Z1013 68)⟩,⟨Z2008,(R Z6901 u77 77),Z2008,Z2008⟩,⟨(R u124 (R u121 Z2973 121) 124),(R Z7596 u64 64),(R u124 (R u121 Z2973 121) 124),(R u124 (R u121 Z2973 121) 124)⟩,(R (R (R Z4422 u32 32) u96 96) u102 102)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R (R Z4445 u32 32) u96 96),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z1090,(R Z5842 u112 112),Z1090,Z1090⟩,⟨(R u120 Z2062 120),(R (R Z6929 u47 47) u77 77),(R u120 Z2062 120),(R u120 Z2062 120)⟩,⟨(R u121 Z3037 121),(R Z7650 u116 116),(R u121 Z3037 121),(R u121 Z3037 121)⟩⟩,⟨⟨Z228,(R (R Z5060 u32 32) u96 96),Z228,Z228⟩,⟨Z1235,Z6210,Z1235,Z1235⟩,⟨(R Z2267 u60 60),(R Z7134 u47 47),(R Z2267 u60 60),(R Z2267 u60 60)⟩,Z3380⟩,⟨⟨Z490,(R Z5362 u102 102),Z490,Z490⟩,⟨(R Z1497 u77 77),(R Z6448 u64 64),(R Z1497 u77 77),(R Z1497 u77 77)⟩,⟨Z2669,(R Z7286 u64 64),Z2669,Z2669⟩,Z3718⟩,⟨⟨Z864,Z5586,Z864,Z864⟩,⟨Z1813,(R (R Z6708 u47 47) u64 64),Z1813,Z1813⟩,⟨(R u120 Z2899 120),(R Z7459 u116 116),(R u120 Z2899 120),(R u120 Z2899 120)⟩,Z4198⟩⟩,⟨⟨⟨(R u68 (R u65 Z62 65) 68),(R Z4480 u102 102),(R u68 (R u65 Z62 65) 68),(R u68 (R u65 Z62 65) 68)⟩,⟨Z1118,Z5994,Z1118,Z1118⟩,⟨Z2136,(R Z6970 u64 64),Z2136,Z2136⟩,⟨(R u57 (R u53 Z3110 53) 57),(R Z7702 u47 47),(R u57 (R u53 Z3110 53) 57),(R u57 (R u53 Z3110 53) 57)⟩⟩,⟨⟨(R Z329 u79 79),(R (R Z5126 u32 32) u96 96),(R Z329 u79 79),(R Z329 u79 79)⟩,⟨Z1300,(R (R Z6284 u47 47) u77 77),Z1300,Z1300⟩,⟨(R u110 Z2326 110),(R Z7182 u77 77),(R u110 Z2326 110),(R u110 Z2326 110)⟩,Z3491⟩,⟨⟨(R u4 Z563 4),(R (R Z5424 u91 91) u112 112),(R u4 Z563 4),(R u4 Z563 4)⟩,⟨(R Z1548 u96 96),(R Z6526 u116 116),(R Z1548 u96 96),(R Z1548 u96 96)⟩,⟨(R u117 Z2737 117),(R (R Z7329 u47 47) u77 77),(R u117 Z2737 117),(R u117 Z2737 117)⟩,Z3762⟩,⟨⟨Z916,(R (R Z5608 u32 32) u96 96),Z916,Z916⟩,⟨(R u68 Z1848 68),Z6784,(R u68 Z1848 68),(R u68 Z1848 68)⟩,⟨(R u57 Z2922 57),Z7501,(R u57 Z2922 57),(R u57 Z2922 57)⟩,Z4292⟩⟩,⟨⟨⟨(R u4 Z147 4),Z4567,(R u4 Z147 4),(R u4 Z147 4)⟩,⟨Z1153,Z6074,Z1153,Z1153⟩,⟨(R u110 Z2175 110),(R Z7021 u64 64),(R u110 Z2175 110),(R u110 Z2175 110)⟩,⟨(R u110 Z3204 110),(R Z7760 u47 47),(R u110 Z3204 110),(R u110 Z3204 110)⟩⟩,⟨⟨(R u68 Z365 68),(R (R Z5237 u32 32) u96 96),(R u68 Z365 68),(R u68 Z365 68)⟩,⟨Z1336,(R Z6340 u47 47),Z1336,Z1336⟩,⟨Z2472,Z7208,Z2472,Z2472⟩,Z3577⟩,⟨⟨(R u78 Z690 78),(R Z5464 u91 91),(R u78 Z690 78),(R u78 Z690 78)⟩,⟨(R (R Z1603 u79 79) u96 96),Z6582,(R (R Z1603 u79 79) u96 96),(R (R Z1603 u79 79) u96 96)⟩,⟨(R u53 Z2758 53),(R (R Z7380 u47 47) u77 77),(R u53 Z2758 53),(R u53 Z2758 53)⟩,Z3830⟩,⟨⟨(R u4 Z980 4),(R (R Z5631 u32 32) u96 96),(R u4 Z980 4),(R u4 Z980 4)⟩,⟨(R Z1919 u102 102),Z6848,(R Z1919 u102 102),(R Z1919 u102 102)⟩,⟨(R u121 Z2941 121),(R Z7560 u64 64),(R u121 Z2941 121),(R u121 Z2941 121)⟩,(R Z4368 u91 91)⟩⟩,⟨⟨⟨(R u68 Z168 68),Z4642,(R u68 Z168 68),(R u68 Z168 68)⟩,⟨Z1179,Z6150,Z1179,Z1179⟩,⟨Z2230,(R Z7053 u77 77),Z2230,Z2230⟩,⟨(R u124 (R u120 Z3295 120) 124),(R Z7806 u116 116),(R u124 (R u120 Z3295 120) 124),(R u124 (R u120 Z3295 120) 124)⟩⟩,⟨⟨(R u65 Z421 65),(R Z5333 u112 112),(R u65 Z421 65),(R u65 Z421 65)⟩,⟨(R u124 Z1435 124),(R Z6400 u64 64),(R u124 Z1435 124),(R u124 Z1435 124)⟩,⟨Z2585,Z7257,Z2585,Z2585⟩,Z3649⟩,⟨⟨(R u15 Z716 15),(R (R Z5516 u32 32) u96 96),(R u15 Z716 15),(R u15 Z716 15)⟩,⟨Z1752,(R Z6644 u47 47),Z1752,Z1752⟩,⟨(R u53 Z2820 53),(R Z7420 u47 47),(R u53 Z2820 53),(R u53 Z2820 53)⟩,Z3879⟩,⟨⟨(R u53 Z1038 53),(R (R Z5692 u102 102) u112 112),(R u53 Z1038 53),(R u53 Z1038 53)⟩,⟨Z2016,Z6906,Z2016,Z2016⟩,⟨(R u121 Z2977 121),(R Z7604 u64 64),(R u121 Z2977 121),(R u121 Z2977 121)⟩,(R (R Z4427 u32 32) u96 96)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),(R (R Z4432 u32 32) u96 96),(R u1 Z8 1),(R u1 Z8 1)⟩,⟨(R u117 Z1062 117),Z5741,(R u117 Z1062 117),(R u117 Z1062 117)⟩,⟨Z2024,Z6912,Z2024,Z2024⟩,⟨Z2999,(R Z7624 u47 47),Z2999,Z2999⟩⟩,⟨⟨(R u68 Z173 68),(R Z4656 u112 112),(R u68 Z173 68),(R u68 Z173 68)⟩,⟨(R Z1205 u56 56),(R Z6170 u77 77),(R Z1205 u56 56),(R Z1205 u56 56)⟩,⟨Z2237,Z7077,Z2237,Z2237⟩,⟨Z3339,(R Z7820 u47 47),Z3339,Z3339⟩⟩,⟨⟨Z440,(R (R Z5342 u32 32) u96 96),Z440,Z440⟩,⟨Z1469,Z6414,Z1469,Z1469⟩,⟨Z2611,(R Z7264 u64 64),Z2611,Z2611⟩,Z3682⟩,⟨⟨(R u15 Z767 15),Z5536,(R u15 Z767 15),(R u15 Z767 15)⟩,⟨(R Z1764 u102 102),(R Z6662 u47 47),(R Z1764 u102 102),(R Z1764 u102 102)⟩,⟨(R u120 (R u117 Z2835 117) 120),(R Z7431 u47 47),(R u120 (R u117 Z2835 117) 120),(R u120 (R u117 Z2835 117) 120)⟩,Z3884⟩⟩,⟨⟨⟨(R u65 Z28 65),(R (R Z4450 u32 32) u96 96),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z1102,Z5915,Z1102,Z1102⟩,⟨(R u57 Z2089 57),Z6936,(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨(R u124 Z3090 124),(R Z7670 u47 47),(R u124 Z3090 124),(R u124 Z3090 124)⟩⟩,⟨⟨(R u78 Z256 78),(R (R (R Z5089 u32 32) u91 91) u96 96),(R u78 Z256 78),(R u78 Z256 78)⟩,⟨(R u121 Z1268 121),(R Z6226 u116 116),(R u121 Z1268 121),(R u121 Z1268 121)⟩,⟨(R u124 Z2282 124),(R Z7160 u47 47),(R u124 Z2282 124),(R u124 Z2282 124)⟩,Z3417⟩,⟨⟨(R Z543 u91 91),Z5381,(R Z543 u91 91),(R Z543 u91 91)⟩,⟨Z1507,Z6470,Z1507,Z1507⟩,⟨(R u53 Z2721 53),(R Z7297 u77 77),(R u53 Z2721 53),(R u53 Z2721 53)⟩,Z3729⟩,⟨⟨Z891,(R (R (R (R Z5591 u32 32) u96 96) u102 102) u112 112),Z891,Z891⟩,⟨Z1818,Z6738,Z1818,Z1818⟩,⟨(R u120 (R Z2907 u116 116) 120),(R Z7477 u116 116),(R u120 (R Z2907 u116 116) 120),(R u120 (R Z2907 u116 116) 120)⟩,(R Z4228 u112 112)⟩⟩,⟨⟨⟨(R u4 (R u1 Z89 1) 4),(R Z4506 u102 102),(R u4 (R u1 Z89 1) 4),(R u4 (R u1 Z89 1) 4)⟩,⟨Z1124,(R Z6018 u47 47),Z1124,Z1124⟩,⟨Z2156,(R Z6991 u64 64),Z2156,Z2156⟩,⟨(R u121 (R u117 Z3142 117) 121),(R (R Z7731 u47 47) u64 64),(R u121 (R u117 Z3142 117) 121),(R u121 (R u117 Z3142 117) 121)⟩⟩,⟨⟨(R u4 Z335 4),Z5163,(R u4 Z335 4),(R u4 Z335 4)⟩,⟨Z1315,Z6302,Z1315,Z1315⟩,⟨(R u110 (R u78 Z2393 78) 110),Z7188,(R u110 (R u78 Z2393 78) 110),(R u110 (R u78 Z2393 78) 110)⟩,Z3538⟩,⟨⟨(R u68 Z580 68),(R (R (R Z5433 u32 32) u91 91) u96 96),(R u68 Z580 68),(R u68 Z580 68)⟩,⟨(R u15 Z1567 15),Z6546,(R u15 Z1567 15),(R u15 Z1567 15)⟩,⟨(R u117 Z2742 117),(R (R Z7350 u47 47) u77 77),(R u117 Z2742 117),(R u117 Z2742 117)⟩,Z3782⟩,⟨⟨Z950,(R (R Z5615 u32 32) u96 96),Z950,Z950⟩,⟨(R u68 Z1862 68),Z6798,(R u68 Z1862 68),(R u68 Z1862 68)⟩,⟨(R u121 Z2930 121),(R Z7511 u64 64),(R u121 Z2930 121),(R u121 Z2930 121)⟩,(R (R (R Z4318 u32 32) u91 91) u96 96)⟩⟩,⟨⟨⟨(R u4 Z157 4),Z4592,(R u4 Z157 4),(R u4 Z157 4)⟩,⟨Z1161,Z6110,Z1161,Z1161⟩,⟨Z2189,(R (R Z7034 u47 47) u116 116),Z2189,Z2189⟩,⟨(R (R Z3234 u47 47) u64 64),(R Z7775 u64 64),(R (R Z3234 u47 47) u64 64),(R (R Z3234 u47 47) u64 64)⟩⟩,⟨⟨(R u68 Z373 68),(R (R Z5245 u32 32) u96 96),(R u68 Z373 68),(R u68 Z373 68)⟩,⟨Z1343,Z6358,Z1343,Z1343⟩,⟨(R u57 (R u53 Z2512 53) 57),Z7220,(R u57 (R u53 Z2512 53) 57),(R u57 (R u53 Z2512 53) 57)⟩,Z3593⟩,⟨⟨(R u78 Z695 78),(R Z5482 u91 91),(R u78 Z695 78),(R u78 Z695 78)⟩,⟨(R u65 Z1692 65),(R Z6596 u116 116),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R u53 Z2763 53),(R (R Z7390 u77 77) u116 116),(R u53 Z2763 53),(R u53 Z2763 53)⟩,Z3841⟩,⟨⟨(R u4 Z989 4),(R (R Z5641 u32 32) u96 96),(R u4 Z989 4),(R u4 Z989 4)⟩,⟨(R Z1949 u46 46),(R Z6875 u47 47),(R Z1949 u46 46),(R Z1949 u46 46)⟩,⟨Z2946,(R Z7577 u64 64),Z2946,Z2946⟩,Z4382⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),(R (R Z4438 u32 32) u96 96),(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R u117 Z1069 117),Z5782,(R u117 Z1069 117),(R u117 Z1069 117)⟩,⟨Z2028,(R Z6920 u77 77),Z2028,Z2028⟩,⟨(R u57 Z3013 57),(R Z7642 u64 64),(R u57 Z3013 57),(R u57 Z3013 57)⟩⟩,⟨⟨(R u1 Z180 1),(R Z4672 u112 112),(R u1 Z180 1),(R u1 Z180 1)⟩,⟨Z1211,Z6186,Z1211,Z1211⟩,⟨Z2241,(R Z7092 u47 47),Z2241,Z2241⟩,⟨Z3353,(R (R Z7830 u47 47) u116 116),Z3353,Z3353⟩⟩,⟨⟨(R Z466 u14 14),(R (R Z5346 u32 32) u96 96),(R Z466 u14 14),(R Z466 u14 14)⟩,⟨Z1473,Z6426,Z1473,Z1473⟩,⟨Z2639,(R Z7275 u47 47),Z2639,Z2639⟩,Z3688⟩,⟨⟨(R u65 Z840 65),Z5564,(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z1788,(R Z6678 u47 47),Z1788,Z1788⟩,⟨(R u117 Z2845 117),(R Z7450 u47 47),(R u117 Z2845 117),(R u117 Z2845 117)⟩,(R (R Z4138 u32 32) u96 96)⟩⟩,⟨⟨⟨(R u65 Z32 65),(R (R Z4463 u32 32) u96 96),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z1107,(R Z5966 u77 77),Z1107,Z1107⟩,⟨(R u121 Z2117 121),Z6941,(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨(R u124 (R Z3099 u116 116) 124),(R Z7679 u47 47),(R u124 (R Z3099 u116 116) 124),(R u124 (R Z3099 u116 116) 124)⟩⟩,⟨⟨Z281,(R (R Z5116 u32 32) u96 96),Z281,Z281⟩,⟨(R u121 Z1280 121),(R Z6254 u77 77),(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨(R (R Z2316 u46 46) u47 47),(R Z7173 u77 77),(R (R Z2316 u46 46) u47 47),(R (R Z2316 u46 46) u47 47)⟩,Z3424⟩,⟨⟨(R u4 Z548 4),(R Z5402 u112 112),(R u4 Z548 4),(R u4 Z548 4)⟩,⟨(R u78 Z1532 78),(R Z6492 u64 64),(R u78 Z1532 78),(R u78 Z1532 78)⟩,⟨(R u53 Z2726 53),(R Z7302 u77 77),(R u53 Z2726 53),(R u53 Z2726 53)⟩,Z3737⟩,⟨⟨Z899,(R (R Z5598 u32 32) u96 96),Z899,Z899⟩,⟨(R u4 Z1828 4),Z6749,(R u4 Z1828 4),(R u4 Z1828 4)⟩,⟨(R u120 (R Z2911 u116 116) 120),(R Z7482 u64 64),(R u120 (R Z2911 u116 116) 120),(R u120 (R Z2911 u116 116) 120)⟩,(R (R Z4263 u32 32) u96 96)⟩⟩,⟨⟨⟨(R u68 (R u65 Z115 65) 68),Z4536,(R u68 (R u65 Z115 65) 68),(R u68 (R u65 Z115 65) 68)⟩,⟨Z1128,(R Z6028 u64 64),Z1128,Z1128⟩,⟨(R Z2162 u46 46),Z7003,(R Z2162 u46 46),(R Z2162 u46 46)⟩,⟨(R (R Z3179 u46 46) u64 64),Z7736,(R (R Z3179 u46 46) u64 64),(R (R Z3179 u46 46) u64 64)⟩⟩,⟨⟨(R u4 Z345 4),(R (R (R Z5209 u32 32) u91 91) u96 96),(R u4 Z345 4),(R u4 Z345 4)⟩,⟨Z1325,Z6314,Z1325,Z1325⟩,⟨Z2441,Z7194,Z2441,Z2441⟩,Z3547⟩,⟨⟨(R u68 Z587 68),(R (R (R Z5437 u32 32) u91 91) u96 96),(R u68 Z587 68),(R u68 Z587 68)⟩,⟨Z1571,(R Z6566 u64 64),Z1571,Z1571⟩,⟨(R u117 Z2747 117),(R Z7362 u77 77),(R u117 Z2747 117),(R u117 Z2747 117)⟩,Z3794⟩,⟨⟨(R Z967 u91 91),(R (R Z5620 u32 32) u96 96),(R Z967 u91 91),(R Z967 u91 91)⟩,⟨(R u53 Z1879 53),Z6820,(R u53 Z1879 53),(R u53 Z1879 53)⟩,⟨(R u121 Z2934 121),(R Z7528 u47 47),(R u121 Z2934 121),(R u121 Z2934 121)⟩,(R Z4334 u91 91)⟩⟩,⟨⟨⟨(R u68 Z161 68),Z4614,(R u68 Z161 68),(R u68 Z161 68)⟩,⟨Z1167,Z6126,Z1167,Z1167⟩,⟨(R Z2215 u47 47),Z7038,(R Z2215 u47 47),(R Z2215 u47 47)⟩,⟨Z3256,(R Z7788 u47 47),Z3256,Z3256⟩⟩,⟨⟨Z387,(R Z5297 u112 112),Z387,Z387⟩,⟨Z1364,Z6374,Z1364,Z1364⟩,⟨(R u121 (R u117 Z2544 117) 121),(R Z7235 u47 47),(R u121 (R u117 Z2544 117) 121),(R u121 (R u117 Z2544 117) 121)⟩,Z3613⟩,⟨⟨(R u78 (R Z699 u77 77) 78),(R (R (R Z5509 u32 32) u96 96) u102 102),(R u78 (R Z699 u77 77) 78),(R u78 (R Z699 u77 77) 78)⟩,⟨(R u65 Z1703 65),(R Z6618 u47 47),(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨(R u117 Z2784 117),Z7398,(R u117 Z2784 117),(R u117 Z2784 117)⟩,Z3868⟩,⟨⟨(R u68 Z1004 68),(R (R Z5652 u32 32) u96 96),(R u68 Z1004 68),(R u68 Z1004 68)⟩,⟨(R Z2001 u47 47),Z6886,(R Z2001 u47 47),(R Z2001 u47 47)⟩,⟨(R u57 Z2954 57),(R Z7587 u64 64),(R u57 Z2954 57),(R u57 Z2954 57)⟩,Z4398⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R (R (R Z4442 u32 32) u96 96) u112 112),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z1082,Z5805,Z1082,Z1082⟩,⟨(R Z2053 u56 56),(R Z6924 u77 77),(R Z2053 u56 56),(R Z2053 u56 56)⟩,⟨(R u124 (R u121 Z3027 121) 124),Z7646,(R u124 (R u121 Z3027 121) 124),(R u124 (R u121 Z3027 121) 124)⟩⟩,⟨⟨(R u65 Z213 65),Z4704,(R u65 Z213 65),(R u65 Z213 65)⟩,⟨(R u120 Z1221 120),Z6198,(R u120 Z1221 120),(R u120 Z1221 120)⟩,⟨Z2255,(R Z7117 u64 64),Z2255,Z2255⟩,⟨Z3373,(R (R Z7841 u47 47) u64 64),Z3373,Z3373⟩⟩,⟨⟨(R u78 Z478 78),(R Z5352 u102 102),(R u78 Z478 78),(R u78 Z478 78)⟩,⟨Z1484,(R Z6440 u47 47),Z1484,Z1484⟩,⟨(R Z2661 u116 116),(R Z7282 u64 64),(R Z2661 u116 116),(R Z2661 u116 116)⟩,Z3710⟩,⟨⟨(R u65 Z851 65),(R Z5571 u112 112),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨Z1799,(R Z6688 u64 64),Z1799,Z1799⟩,⟨(R u120 Z2893 120),Z7455,(R u120 Z2893 120),(R u120 Z2893 120)⟩,Z4152⟩⟩,⟨⟨⟨(R u4 (R u1 Z37 1) 4),(R (R Z4467 u32 32) u96 96),(R u4 (R u1 Z37 1) 4),(R u4 (R u1 Z37 1) 4)⟩,⟨Z1115,Z5982,Z1115,Z1115⟩,⟨(R u121 Z2125 121),Z6961,(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨(R u124 (R Z3103 u116 116) 124),Z7688,(R u124 (R Z3103 u116 116) 124),(R u124 (R Z3103 u116 116) 124)⟩⟩,⟨⟨Z317,(R (R (R Z5120 u32 32) u96 96) u112 112),Z317,Z317⟩,⟨Z1294,(R Z6270 u77 77),Z1294,Z1294⟩,⟨(R Z2321 u47 47),(R Z7178 u77 77),(R Z2321 u47 47),(R Z2321 u47 47)⟩,Z3470⟩,⟨⟨(R u4 Z557 4),(R Z5420 u91 91),(R u4 Z557 4),(R u4 Z557 4)⟩,⟨(R u78 Z1543 78),Z6510,(R u78 Z1543 78),(R u78 Z1543 78)⟩,⟨(R u53 Z2732 53),(R Z7308 u77 77),(R u53 Z2732 53),(R u53 Z2732 53)⟩,Z3756⟩,⟨⟨Z913,(R (R Z5603 u32 32) u96 96),Z913,Z913⟩,⟨(R u4 Z1836 4),(R Z6770 u77 77),(R u4 Z1836 4),(R u4 Z1836 4)⟩,⟨(R u57 Z2918 57),(R Z7498 u47 47),(R u57 Z2918 57),(R u57 Z2918 57)⟩,Z4284⟩⟩,⟨⟨⟨(R u4 Z144 4),Z4560,(R u4 Z144 4),(R u4 Z144 4)⟩,⟨Z1137,Z6054,Z1137,Z1137⟩,⟨(R u110 Z2169 110),(R Z7013 u47 47),(R u110 Z2169 110),(R u110 Z2169 110)⟩,⟨(R Z3183 u46 46),(R Z7747 u64 64),(R Z3183 u46 46),(R Z3183 u46 46)⟩⟩,⟨⟨(R u4 Z352 4),Z5227,(R u4 Z352 4),(R u4 Z352 4)⟩,⟨Z1330,Z6326,Z1330,Z1330⟩,⟨(R (R Z2450 u79 79) u112 112),(R Z7200 u116 116),(R (R Z2450 u79 79) u112 112),(R (R Z2450 u79 79) u112 112)⟩,Z3566⟩,⟨⟨(R u15 Z615 15),(R (R Z5445 u91 91) u102 102),(R u15 Z615 15),(R u15 Z615 15)⟩,⟨(R (R (R Z1600 u79 79) u91 91) u96 96),Z6578,(R (R (R Z1600 u79 79) u91 91) u96 96),(R (R (R Z1600 u79 79) u91 91) u96 96)⟩,⟨(R u117 Z2751 117),(R (R Z7368 u77 77) u116 116),(R u117 Z2751 117),(R u117 Z2751 117)⟩,Z3806⟩,⟨⟨(R u4 Z973 4),(R (R Z5626 u32 32) u96 96),(R u4 Z973 4),(R u4 Z973 4)⟩,⟨(R u117 Z1913 117),Z6839,(R u117 Z1913 117),(R u117 Z1913 117)⟩,⟨(R u121 Z2938 121),(R Z7545 u64 64),(R u121 Z2938 121),(R u121 Z2938 121)⟩,(R Z4352 u91 91)⟩⟩,⟨⟨⟨(R u68 Z165 68),Z4626,(R u68 Z165 68),(R u68 Z165 68)⟩,⟨Z1176,Z6138,Z1176,Z1176⟩,⟨Z2222,Z7048,Z2222,Z2222⟩,⟨Z3263,(R Z7802 u64 64),Z3263,Z3263⟩⟩,⟨⟨(R u1 Z396 1),(R Z5325 u91 91),(R u1 Z396 1),(R u1 Z396 1)⟩,⟨(R Z1415 u32 32),(R Z6392 u47 47),(R Z1415 u32 32),(R Z1415 u32 32)⟩,⟨Z2576,Z7252,Z2576,Z2576⟩,Z3641⟩,⟨⟨(R u15 Z710 15),(R (R Z5513 u32 32) u96 96),(R u15 Z710 15),(R u15 Z710 15)⟩,⟨Z1734,Z6630,Z1734,Z1734⟩,⟨(R u53 Z2817 53),(R Z7408 u47 47),(R u53 Z2817 53),(R u53 Z2817 53)⟩,Z3876⟩,⟨⟨Z1023,(R Z5674 u102 102),Z1023,Z1023⟩,⟨Z2010,Z6902,Z2010,Z2010⟩,⟨(R u124 (R u121 Z2974 121) 124),Z7597,(R u124 (R u121 Z2974 121) 124),(R u124 (R u121 Z2974 121) 124)⟩,(R (R (R Z4423 u32 32) u96 96) u102 102)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R (R Z4446 u32 32) u96 96),(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z1093,(R Z5852 u112 112),Z1093,Z1093⟩,⟨(R u120 Z2066 120),(R (R Z6931 u64 64) u77 77),(R u120 Z2066 120),(R u120 Z2066 120)⟩,⟨(R u121 Z3039 121),(R Z7651 u64 64),(R u121 Z3039 121),(R u121 Z3039 121)⟩⟩,⟨⟨Z244,(R (R Z5075 u32 32) u96 96),Z244,Z244⟩,⟨(R u57 Z1239 57),Z6213,(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨(R Z2268 u60 60),(R Z7136 u64 64),(R Z2268 u60 60),(R Z2268 u60 60)⟩,Z3385⟩,⟨⟨(R u15 Z512 15),Z5368,(R u15 Z512 15),(R u15 Z512 15)⟩,⟨(R Z1498 u77 77),Z6454,(R Z1498 u77 77),(R Z1498 u77 77)⟩,⟨Z2670,(R (R Z7290 u47 47) u116 116),Z2670,Z2670⟩,Z3719⟩,⟨⟨Z882,(R (R (R Z5587 u32 32) u96 96) u102 102),Z882,Z882⟩,⟨Z1814,(R (R Z6710 u64 64) u116 116),Z1814,Z1814⟩,⟨(R u120 Z2900 120),(R Z7460 u64 64),(R u120 Z2900 120),(R u120 Z2900 120)⟩,(R (R Z4202 u32 32) u96 96)⟩⟩,⟨⟨⟨(R u68 (R u65 Z63 65) 68),(R Z4484 u102 102),(R u68 (R u65 Z63 65) 68),(R u68 (R u65 Z63 65) 68)⟩,⟨Z1119,Z5998,Z1119,Z1119⟩,⟨Z2138,Z6972,Z2138,Z2138⟩,⟨(R u57 (R u53 Z3116 53) 57),(R Z7715 u47 47),(R u57 (R u53 Z3116 53) 57),(R u57 (R u53 Z3116 53) 57)⟩⟩,⟨⟨Z330,(R Z5127 u102 102),Z330,Z330⟩,⟨Z1302,(R (R Z6286 u77 77) u116 116),Z1302,Z1302⟩,⟨(R Z2347 u77 77),(R Z7183 u77 77),(R Z2347 u77 77),(R Z2347 u77 77)⟩,Z3493⟩,⟨⟨(R u4 Z564 4),(R Z5425 u91 91),(R u4 Z564 4),(R u4 Z564 4)⟩,⟨Z1553,Z6534,Z1553,Z1553⟩,⟨(R u117 Z2738 117),(R Z7333 u77 77),(R u117 Z2738 117),(R u117 Z2738 117)⟩,Z3763⟩,⟨⟨Z917,(R (R Z5609 u32 32) u96 96),Z917,Z917⟩,⟨(R u68 Z1851 68),Z6785,(R u68 Z1851 68),(R u68 Z1851 68)⟩,⟨(R u57 Z2926 57),Z7502,(R u57 Z2926 57),(R u57 Z2926 57)⟩,Z4295⟩⟩,⟨⟨⟨(R u4 Z152 4),Z4572,(R u4 Z152 4),(R u4 Z152 4)⟩,⟨Z1155,Z6078,Z1155,Z1155⟩,⟨Z2176,(R Z7024 u47 47),Z2176,Z2176⟩,⟨Z3206,(R Z7762 u64 64),Z3206,Z3206⟩⟩,⟨⟨(R u68 Z366 68),(R (R Z5239 u32 32) u96 96),(R u68 Z366 68),(R u68 Z366 68)⟩,⟨Z1337,(R Z6342 u116 116),Z1337,Z1337⟩,⟨(R (R (R Z2475 u46 46) u47 47) u64 64),Z7209,(R (R (R Z2475 u46 46) u47 47) u64 64),(R (R (R Z2475 u46 46) u47 47) u64 64)⟩,Z3585⟩,⟨⟨(R u110 (R u78 Z691 78) 110),(R Z5472 u91 91),(R u110 (R u78 Z691 78) 110),(R u110 (R u78 Z691 78) 110)⟩,⟨(R (R (R Z1604 u79 79) u91 91) u96 96),Z6584,(R (R (R Z1604 u79 79) u91 91) u96 96),(R (R (R Z1604 u79 79) u91 91) u96 96)⟩,⟨(R u53 Z2759 53),(R (R Z7385 u47 47) u77 77),(R u53 Z2759 53),(R u53 Z2759 53)⟩,Z3833⟩,⟨⟨(R u4 Z982 4),(R (R (R Z5632 u32 32) u96 96) u112 112),(R u4 Z982 4),(R u4 Z982 4)⟩,⟨Z1931,Z6851,Z1931,Z1931⟩,⟨(R u121 Z2942 121),Z7567,(R u121 Z2942 121),(R u121 Z2942 121)⟩,(R (R Z4370 u32 32) u96 96)⟩⟩,⟨⟨⟨(R u68 Z169 68),Z4644,(R u68 Z169 68),(R u68 Z169 68)⟩,⟨Z1180,(R Z6158 u47 47),Z1180,Z1180⟩,⟨Z2233,(R Z7054 u77 77),Z2233,Z2233⟩,⟨(R u124 (R u120 Z3301 120) 124),(R Z7809 u47 47),(R u124 (R u120 Z3301 120) 124),(R u124 (R u120 Z3301 120) 124)⟩⟩,⟨⟨(R u65 Z422 65),Z5338,(R u65 Z422 65),(R u65 Z422 65)⟩,⟨(R u124 Z1436 124),Z6402,(R u124 Z1436 124),(R u124 Z1436 124)⟩,⟨Z2605,Z7259,Z2605,Z2605⟩,Z3651⟩,⟨⟨(R u15 Z717 15),(R (R Z5519 u32 32) u96 96),(R u15 Z717 15),(R u15 Z717 15)⟩,⟨(R Z1760 u102 102),(R Z6646 u116 116),(R Z1760 u102 102),(R Z1760 u102 102)⟩,⟨(R u53 Z2821 53),(R Z7421 u116 116),(R u53 Z2821 53),(R u53 Z2821 53)⟩,Z3880⟩,⟨⟨(R u117 Z1053 117),Z5716,(R u117 Z1053 117),(R u117 Z1053 117)⟩,⟨Z2018,Z6907,Z2018,Z2018⟩,⟨(R u121 Z2979 121),(R Z7609 u47 47),(R u121 Z2979 121),(R u121 Z2979 121)⟩,(R (R Z4428 u32 32) u96 96)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),(R (R Z4433 u32 32) u96 96),(R u1 Z9 1),(R u1 Z9 1)⟩,⟨(R u117 Z1064 117),Z5745,(R u117 Z1064 117),(R u117 Z1064 117)⟩,⟨Z2025,(R Z6914 u47 47),Z2025,Z2025⟩,⟨(R u57 Z3010 57),Z7633,(R u57 Z3010 57),(R u57 Z3010 57)⟩⟩,⟨⟨(R u68 Z174 68),(R Z4665 u112 112),(R u68 Z174 68),(R u68 Z174 68)⟩,⟨(R (R Z1207 u32 32) u56 56),Z6174,(R (R Z1207 u32 32) u56 56),(R (R Z1207 u32 32) u56 56)⟩,⟨Z2238,(R Z7079 u47 47),Z2238,Z2238⟩,⟨Z3341,(R Z7821 u116 116),Z3341,Z3341⟩⟩,⟨⟨(R Z461 u14 14),(R (R Z5343 u32 32) u96 96),(R Z461 u14 14),(R Z461 u14 14)⟩,⟨Z1470,Z6416,Z1470,Z1470⟩,⟨Z2613,Z7267,Z2613,Z2613⟩,Z3683⟩,⟨⟨(R (R Z784 u14 14) u32 32),Z5540,(R (R Z784 u14 14) u32 32),(R (R Z784 u14 14) u32 32)⟩,⟨Z1765,(R Z6664 u47 47),Z1765,Z1765⟩,⟨(R u120 (R u117 Z2836 117) 120),(R Z7433 u64 64),(R u120 (R u117 Z2836 117) 120),(R u120 (R u117 Z2836 117) 120)⟩,Z3885⟩⟩,⟨⟨⟨(R u65 Z29 65),(R (R Z4452 u32 32) u96 96),(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z1103,Z5954,Z1103,Z1103⟩,⟨(R u57 Z2095 57),Z6937,(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨(R u124 Z3091 124),(R Z7672 u64 64),(R u124 Z3091 124),(R u124 Z3091 124)⟩⟩,⟨⟨(R u78 Z262 78),(R (R Z5102 u32 32) u96 96),(R u78 Z262 78),(R u78 Z262 78)⟩,⟨(R u121 Z1270 121),(R Z6234 u77 77),(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨(R u124 Z2284 124),(R Z7164 u47 47),(R u124 Z2284 124),(R u124 Z2284 124)⟩,Z3418⟩,⟨⟨(R (R Z544 u79 79) u91 91),Z5382,(R (R Z544 u79 79) u91 91),(R (R Z544 u79 79) u91 91)⟩,⟨Z1509,Z6474,Z1509,Z1509⟩,⟨(R u53 Z2722 53),(R Z7298 u77 77),(R u53 Z2722 53),(R u53 Z2722 53)⟩,Z3732⟩,⟨⟨Z894,(R (R (R Z5592 u32 32) u96 96) u102 102),Z894,Z894⟩,⟨(R u4 Z1822 4),Z6739,(R u4 Z1822 4),(R u4 Z1822 4)⟩,⟨(R u120 (R Z2908 u116 116) 120),(R Z7478 u64 64),(R u120 (R Z2908 u116 116) 120),(R u120 (R Z2908 u116 116) 120)⟩,Z4252⟩⟩,⟨⟨⟨(R u4 (R u1 Z90 1) 4),(R Z4508 u102 102),(R u4 (R u1 Z90 1) 4),(R u4 (R u1 Z90 1) 4)⟩,⟨Z1125,(R Z6020 u47 47),Z1125,Z1125⟩,⟨(R Z2157 u46 46),Z6992,(R Z2157 u46 46),(R Z2157 u46 46)⟩,⟨(R u121 (R u117 Z3148 117) 121),Z7733,(R u121 (R u117 Z3148 117) 121),(R u121 (R u117 Z3148 117) 121)⟩⟩,⟨⟨(R u4 Z339 4),(R Z5177 u112 112),(R u4 Z339 4),(R u4 Z339 4)⟩,⟨Z1316,Z6306,Z1316,Z1316⟩,⟨(R (R u110 (R Z2395 u102 102) 110) u112 112),Z7191,(R (R u110 (R Z2395 u102 102) 110) u112 112),(R (R u110 (R Z2395 u102 102) 110) u112 112)⟩,Z3540⟩,⟨⟨(R u68 Z581 68),(R (R (R Z5434 u32 32) u91 91) u96 96),(R u68 Z581 68),(R u68 Z581 68)⟩,⟨Z1568,Z6550,Z1568,Z1568⟩,⟨(R u117 Z2743 117),(R Z7353 u77 77),(R u117 Z2743 117),(R u117 Z2743 117)⟩,Z3786⟩,⟨⟨Z956,(R (R Z5616 u32 32) u96 96),Z956,Z956⟩,⟨(R Z1865 u116 116),(R Z6803 u47 47),(R Z1865 u116 116),(R Z1865 u116 116)⟩,⟨(R u121 Z2931 121),(R Z7519 u47 47),(R u121 Z2931 121),(R u121 Z2931 121)⟩,(R (R (R Z4319 u32 32) u91 91) u96 96)⟩⟩,⟨⟨⟨(R u4 Z158 4),(R Z4596 u112 112),(R u4 Z158 4),(R u4 Z158 4)⟩,⟨Z1163,Z6114,Z1163,Z1163⟩,⟨Z2198,(R (R Z7035 u47 47) u64 64),Z2198,Z2198⟩,⟨(R (R Z3235 u47 47) u64 64),(R Z7779 u47 47),(R (R Z3235 u47 47) u64 64),(R (R Z3235 u47 47) u64 64)⟩⟩,⟨⟨(R u68 Z377 68),(R (R Z5246 u32 32) u96 96),(R u68 Z377 68),(R u68 Z377 68)⟩,⟨Z1347,Z6362,Z1347,Z1347⟩,⟨(R u57 (R u53 Z2518 53) 57),(R Z7224 u47 47),(R u57 (R u53 Z2518 53) 57),(R u57 (R u53 Z2518 53) 57)⟩,Z3594⟩,⟨⟨(R u110 (R u78 Z696 78) 110),(R Z5483 u91 91),(R u110 (R u78 Z696 78) 110),(R u110 (R u78 Z696 78) 110)⟩,⟨(R u65 Z1694 65),Z6602,(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨(R u120 (R u117 Z2780 117) 120),(R (R Z7391 u64 64) u77 77),(R u120 (R u117 Z2780 117) 120),(R u120 (R u117 Z2780 117) 120)⟩,Z3854⟩,⟨⟨(R u4 Z990 4),(R (R Z5642 u32 32) u96 96),(R u4 Z990 4),(R u4 Z990 4)⟩,⟨Z1977,(R (R Z6882 u47 47) u64 64),Z1977,Z1977⟩,⟨(R u57 Z2951 57),Z7579,(R u57 Z2951 57),(R u57 Z2951 57)⟩,Z4384⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),(R (R Z4439 u32 32) u96 96),(R u1 Z14 1),(R u1 Z14 1)⟩,⟨Z1070,Z5788,Z1070,Z1070⟩,⟨Z2029,(R Z6921 u77 77),Z2029,Z2029⟩,⟨(R u57 Z3014 57),Z7643,(R u57 Z3014 57),(R u57 Z3014 57)⟩⟩,⟨⟨(R u65 Z202 65),Z4688,(R u65 Z202 65),(R u65 Z202 65)⟩,⟨(R u120 Z1212 120),Z6190,(R u120 Z1212 120),(R u120 Z1212 120)⟩,⟨Z2242,Z7098,Z2242,Z2242⟩,⟨Z3355,(R Z7834 u47 47),Z3355,Z3355⟩⟩,⟨⟨(R u78 Z472 78),(R (R Z5347 u32 32) u96 96),(R u78 Z472 78),(R u78 Z472 78)⟩,⟨Z1474,Z6430,Z1474,Z1474⟩,⟨Z2658,(R Z7277 u64 64),Z2658,Z2658⟩,Z3690⟩,⟨⟨(R u65 Z843 65),Z5565,(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z1789,(R Z6680 u47 47),Z1789,Z1789⟩,⟨(R u117 Z2846 117),(R Z7451 u116 116),(R u117 Z2846 117),(R u117 Z2846 117)⟩,(R (R Z4139 u32 32) u96 96)⟩⟩,⟨⟨⟨(R u65 Z33 65),(R (R Z4464 u32 32) u96 96),(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z1108,Z5970,Z1108,Z1108⟩,⟨(R u121 Z2119 121),(R Z6943 u47 47),(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨(R u124 (R Z3100 u116 116) 124),(R Z7681 u64 64),(R u124 (R Z3100 u116 116) 124),(R u124 (R Z3100 u116 116) 124)⟩⟩,⟨⟨(R u15 Z295 15),(R (R Z5117 u32 32) u96 96),(R u15 Z295 15),(R u15 Z295 15)⟩,⟨(R Z1282 u91 91),(R Z6258 u77 77),(R Z1282 u91 91),(R Z1282 u91 91)⟩,⟨(R (R Z2318 u46 46) u47 47),(R Z7174 u77 77),(R (R Z2318 u46 46) u47 47),(R (R Z2318 u46 46) u47 47)⟩,Z3427⟩,⟨⟨(R u4 Z551 4),Z5407,(R u4 Z551 4),(R u4 Z551 4)⟩,⟨Z1533,Z6494,Z1533,Z1533⟩,⟨(R u53 Z2728 53),(R (R Z7304 u47 47) u77 77),(R u53 Z2728 53),(R u53 Z2728 53)⟩,Z3738⟩,⟨⟨Z901,(R (R Z5600 u32 32) u96 96),Z901,Z901⟩,⟨(R u4 Z1831 4),Z6755,(R u4 Z1831 4),(R u4 Z1831 4)⟩,⟨(R u57 Z2914 57),(R (R Z7486 u47 47) u116 116),(R u57 Z2914 57),(R u57 Z2914 57)⟩,(R (R Z4264 u32 32) u96 96)⟩⟩,⟨⟨⟨(R u68 (R u65 Z116 65) 68),Z4548,(R u68 (R u65 Z116 65) 68),(R u68 (R u65 Z116 65) 68)⟩,⟨Z1129,Z6034,Z1129,Z1129⟩,⟨(R u110 Z2163 110),Z7004,(R u110 Z2163 110),(R u110 Z2163 110)⟩,⟨(R Z3180 u64 64),(R Z7738 u47 47),(R Z3180 u64 64),(R Z3180 u64 64)⟩⟩,⟨⟨(R u4 Z346 4),(R Z5214 u91 91),(R u4 Z346 4),(R u4 Z346 4)⟩,⟨Z1326,Z6316,Z1326,Z1326⟩,⟨Z2444,Z7196,Z2444,Z2444⟩,Z3548⟩,⟨⟨(R u68 Z589 68),(R (R (R Z5438 u32 32) u91 91) u96 96),(R u68 Z589 68),(R u68 Z589 68)⟩,⟨(R u15 Z1572 15),(R Z6568 u64 64),(R u15 Z1572 15),(R u15 Z1572 15)⟩,⟨(R u117 Z2748 117),(R Z7364 u77 77),(R u117 Z2748 117),(R u117 Z2748 117)⟩,Z3799⟩,⟨⟨(R Z968 u91 91),(R (R Z5623 u32 32) u96 96),(R Z968 u91 91),(R Z968 u91 91)⟩,⟨(R u53 Z1885 53),Z6823,(R u53 Z1885 53),(R u53 Z1885 53)⟩,⟨(R u121 Z2935 121),(R Z7530 u64 64),(R u121 Z2935 121),(R u121 Z2935 121)⟩,(R Z4338 u91 91)⟩⟩,⟨⟨⟨(R u68 Z162 68),Z4616,(R u68 Z162 68),(R u68 Z162 68)⟩,⟨Z1169,Z6130,Z1169,Z1169⟩,⟨Z2216,Z7039,Z2216,Z2216⟩,⟨Z3258,(R Z7790 u64 64),Z3258,Z3258⟩⟩,⟨⟨(R u1 Z389 1),(R (R (R Z5314 u32 32) u91 91) u96 96),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨Z1367,Z6378,Z1367,Z1367⟩,⟨(R u121 (R u117 Z2550 117) 121),(R Z7237 u64 64),(R u121 (R u117 Z2550 117) 121),(R u121 (R u117 Z2550 117) 121)⟩,Z3620⟩,⟨⟨(R u15 Z706 15),(R (R Z5510 u32 32) u96 96),(R u15 Z706 15),(R u15 Z706 15)⟩,⟨Z1706,(R Z6622 u116 116),Z1706,Z1706⟩,⟨(R u117 Z2786 117),Z7399,(R u117 Z2786 117),(R u117 Z2786 117)⟩,Z3873⟩,⟨⟨(R u68 Z1008 68),(R Z5657 u102 102),(R u68 Z1008 68),(R u68 Z1008 68)⟩,⟨Z2005,(R Z6898 u47 47),Z2005,Z2005⟩,⟨(R u57 Z2955 57),Z7588,(R u57 Z2955 57),(R u57 Z2955 57)⟩,Z4419⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R (R (R Z4443 u32 32) u96 96) u112 112),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z1087,(R Z5822 u112 112),Z1087,Z1087⟩,⟨(R Z2055 u56 56),(R Z6926 u77 77),(R Z2055 u56 56),(R Z2055 u56 56)⟩,⟨(R u124 (R u121 Z3028 121) 124),Z7647,(R u124 (R u121 Z3028 121) 124),(R u124 (R u121 Z3028 121) 124)⟩⟩,⟨⟨(R u65 Z214 65),Z4708,(R u65 Z214 65),(R u65 Z214 65)⟩,⟨(R u120 Z1224 120),Z6202,(R u120 Z1224 120),(R u120 Z1224 120)⟩,⟨Z2264,Z7128,Z2264,Z2264⟩,⟨Z3375,(R (R Z7846 u47 47) u116 116),Z3375,Z3375⟩⟩,⟨⟨(R u78 Z479 78),(R Z5354 u102 102),(R u78 Z479 78),(R u78 Z479 78)⟩,⟨Z1495,(R Z6442 u116 116),Z1495,Z1495⟩,⟨(R Z2663 u116 116),(R Z7284 u47 47),(R Z2663 u116 116),(R Z2663 u116 116)⟩,Z3712⟩,⟨⟨(R u65 Z854 65),Z5575,(R u65 Z854 65),(R u65 Z854 65)⟩,⟨Z1802,(R (R Z6702 u47 47) u116 116),Z1802,Z1802⟩,⟨(R u120 Z2894 120),Z7456,(R u120 Z2894 120),(R u120 Z2894 120)⟩,Z4166⟩⟩,⟨⟨⟨(R u4 (R u1 Z38 1) 4),(R (R Z4468 u32 32) u96 96),(R u4 (R u1 Z38 1) 4),(R u4 (R u1 Z38 1) 4)⟩,⟨Z1116,Z5986,Z1116,Z1116⟩,⟨(R u121 Z2126 121),Z6962,(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨(R u124 (R Z3104 u116 116) 124),(R Z7694 u47 47),(R u124 (R Z3104 u116 116) 124),(R u124 (R Z3104 u116 116) 124)⟩⟩,⟨⟨Z323,(R (R Z5121 u32 32) u96 96),Z323,Z323⟩,⟨Z1296,(R Z6274 u77 77),Z1296,Z1296⟩,⟨(R u110 Z2322 110),(R Z7179 u77 77),(R u110 Z2322 110),(R u110 Z2322 110)⟩,Z3471⟩,⟨⟨(R u4 Z560 4),(R Z5421 u91 91),(R u4 Z560 4),(R u4 Z560 4)⟩,⟨(R u78 Z1545 78),(R Z6522 u47 47),(R u78 Z1545 78),(R u78 Z1545 78)⟩,⟨(R u53 Z2735 53),(R Z7315 u77 77),(R u53 Z2735 53),(R u53 Z2735 53)⟩,Z3758⟩,⟨⟨Z914,(R (R Z5606 u32 32) u96 96),Z914,Z914⟩,⟨(R u4 Z1837 4),(R (R Z6776 u47 47) u77 77),(R u4 Z1837 4),(R u4 Z1837 4)⟩,⟨(R u57 Z2920 57),(R Z7499 u116 116),(R u57 Z2920 57),(R u57 Z2920 57)⟩,Z4290⟩⟩,⟨⟨⟨(R u4 Z145 4),(R Z4564 u112 112),(R u4 Z145 4),(R u4 Z145 4)⟩,⟨Z1146,Z6062,Z1146,Z1146⟩,⟨(R u110 Z2173 110),(R Z7015 u64 64),(R u110 Z2173 110),(R u110 Z2173 110)⟩,⟨(R (R Z3184 u46 46) u64 64),(R Z7753 u64 64),(R (R Z3184 u46 46) u64 64),(R (R Z3184 u46 46) u64 64)⟩⟩,⟨⟨(R u4 Z353 4),(R (R (R Z5235 u32 32) u96 96) u102 102),(R u4 Z353 4),(R u4 Z353 4)⟩,⟨Z1331,Z6330,Z1331,Z1331⟩,⟨(R (R Z2451 u79 79) u112 112),(R Z7201 u64 64),(R (R Z2451 u79 79) u112 112),(R (R Z2451 u79 79) u112 112)⟩,Z3574⟩,⟨⟨(R Z624 u14 14),(R Z5455 u91 91),(R Z624 u14 14),(R Z624 u14 14)⟩,⟨(R (R Z1601 u91 91) u96 96),Z6580,(R (R Z1601 u91 91) u96 96),(R (R Z1601 u91 91) u96 96)⟩,⟨(R u117 Z2752 117),(R (R Z7369 u64 64) u77 77),(R u117 Z2752 117),(R u117 Z2752 117)⟩,Z3808⟩,⟨⟨(R u4 Z976 4),(R (R Z5627 u32 32) u96 96),(R u4 Z976 4),(R u4 Z976 4)⟩,⟨(R u117 Z1914 117),(R Z6845 u47 47),(R u117 Z1914 117),(R u117 Z1914 117)⟩,⟨(R u121 Z2939 121),(R Z7549 u47 47),(R u121 Z2939 121),(R u121 Z2939 121)⟩,(R Z4362 u91 91)⟩⟩,⟨⟨⟨(R u68 Z166 68),Z4628,(R u68 Z166 68),(R u68 Z166 68)⟩,⟨Z1177,Z6142,Z1177,Z1177⟩,⟨Z2224,(R Z7050 u47 47),Z2224,Z2224⟩,⟨(R u124 Z3291 124),Z7803,(R u124 Z3291 124),(R u124 Z3291 124)⟩⟩,⟨⟨(R u1 Z398 1),(R (R Z5327 u32 32) u96 96),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R (R Z1419 u32 32) u60 60),(R Z6394 u116 116),(R (R Z1419 u32 32) u60 60),(R (R Z1419 u32 32) u60 60)⟩,⟨Z2581,(R Z7254 u47 47),Z2581,Z2581⟩,Z3642⟩,⟨⟨(R u15 Z711 15),(R (R (R Z5514 u32 32) u96 96) u112 112),(R u15 Z711 15),(R u15 Z711 15)⟩,⟨Z1736,Z6634,Z1736,Z1736⟩,⟨(R u53 Z2818 53),(R Z7409 u116 116),(R u53 Z2818 53),(R u53 Z2818 53)⟩,Z3877⟩,⟨⟨(R u53 Z1027 53),(R Z5681 u102 102),(R u53 Z1027 53),(R u53 Z1027 53)⟩,⟨Z2012,Z6904,Z2012,Z2012⟩,⟨(R u124 (R u121 Z2975 121) 124),(R Z7602 u47 47),(R u124 (R u121 Z2975 121) 124),(R u124 (R u121 Z2975 121) 124)⟩,(R (R (R Z4424 u32 32) u96 96) u102 102)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R (R Z4447 u32 32) u96 96),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z1097,Z5856,Z1097,Z1097⟩,⟨(R (R Z2078 u102 102) u112 112),Z6932,(R (R Z2078 u102 102) u112 112),(R (R Z2078 u102 102) u112 112)⟩,⟨(R u124 Z3084 124),(R Z7657 u47 47),(R u124 Z3084 124),(R u124 Z3084 124)⟩⟩,⟨⟨(R Z249 u14 14),(R Z5076 u102 102),(R Z249 u14 14),(R Z249 u14 14)⟩,⟨(R u57 Z1242 57),Z6214,(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨(R u124 Z2271 124),(R Z7142 u47 47),(R u124 Z2271 124),(R u124 Z2271 124)⟩,Z3412⟩,⟨⟨Z517,Z5371,Z517,Z517⟩,⟨(R Z1499 u77 77),Z6456,(R Z1499 u77 77),(R Z1499 u77 77)⟩,⟨(R Z2690 u60 60),(R (R Z7291 u47 47) u64 64),(R Z2690 u60 60),(R Z2690 u60 60)⟩,Z3722⟩,⟨⟨Z885,(R (R (R Z5588 u32 32) u96 96) u102 102),Z885,Z885⟩,⟨Z1815,(R (R Z6712 u64 64) u116 116),Z1815,Z1815⟩,⟨(R u120 Z2901 120),(R Z7471 u47 47),(R u120 Z2901 120),(R u120 Z2901 120)⟩,(R (R Z4203 u32 32) u96 96)⟩⟩,⟨⟨⟨(R u68 (R u65 Z64 65) 68),(R (R Z4488 u102 102) u112 112),(R u68 (R u65 Z64 65) 68),(R u68 (R u65 Z64 65) 68)⟩,⟨Z1120,Z6002,Z1120,Z1120⟩,⟨Z2145,Z6973,Z2145,Z2145⟩,⟨(R u57 (R u53 Z3122 53) 57),(R Z7720 u47 47),(R u57 (R u53 Z3122 53) 57),(R u57 (R u53 Z3122 53) 57)⟩⟩,⟨⟨(R Z332 u79 79),Z5142,(R Z332 u79 79),(R Z332 u79 79)⟩,⟨Z1305,(R (R Z6290 u64 64) u77 77),Z1305,Z1305⟩,⟨(R u110 Z2380 110),(R (R Z7185 u47 47) u77 77),(R u110 Z2380 110),(R u110 Z2380 110)⟩,Z3495⟩,⟨⟨(R u4 Z566 4),(R Z5429 u91 91),(R u4 Z566 4),(R u4 Z566 4)⟩,⟨Z1564,Z6538,Z1564,Z1564⟩,⟨(R u117 Z2739 117),(R Z7334 u77 77),(R u117 Z2739 117),(R u117 Z2739 117)⟩,Z3775⟩,⟨⟨Z926,(R (R (R Z5610 u32 32) u96 96) u112 112),Z926,Z926⟩,⟨(R u68 Z1853 68),Z6787,(R u68 Z1853 68),(R u68 Z1853 68)⟩,⟨(R u57 Z2927 57),Z7503,(R u57 Z2927 57),(R u57 Z2927 57)⟩,Z4309⟩⟩,⟨⟨⟨(R u4 Z153 4),Z4584,(R u4 Z153 4),(R u4 Z153 4)⟩,⟨Z1157,(R Z6098 u64 64),Z1157,Z1157⟩,⟨Z2177,(R Z7026 u64 64),Z2177,Z2177⟩,⟨Z3211,(R (R Z7767 u47 47) u64 64),Z3211,Z3211⟩⟩,⟨⟨(R u68 Z367 68),(R (R (R Z5240 u32 32) u96 96) u112 112),(R u68 Z367 68),(R u68 Z367 68)⟩,⟨Z1338,(R Z6346 u64 64),Z1338,Z1338⟩,⟨(R (R (R Z2477 u46 46) u47 47) u64 64),Z7210,(R (R (R Z2477 u46 46) u47 47) u64 64),(R (R (R Z2477 u46 46) u47 47) u64 64)⟩,Z3586⟩,⟨⟨(R u78 Z692 78),(R Z5473 u91 91),(R u78 Z692 78),(R u78 Z692 78)⟩,⟨Z1659,(R Z6590 u47 47),Z1659,Z1659⟩,⟨(R u53 Z2760 53),(R (R Z7386 u77 77) u116 116),(R u53 Z2760 53),(R u53 Z2760 53)⟩,Z3835⟩,⟨⟨(R u4 Z984 4),(R (R (R Z5633 u32 32) u96 96) u112 112),(R u4 Z984 4),(R u4 Z984 4)⟩,⟨Z1937,(R Z6853 u47 47),Z1937,Z1937⟩,⟨(R u121 Z2943 121),Z7568,(R u121 Z2943 121),(R u121 Z2943 121)⟩,(R (R Z4371 u32 32) u96 96)⟩⟩,⟨⟨⟨(R u68 Z170 68),Z4648,(R u68 Z170 68),(R u68 Z170 68)⟩,⟨Z1181,(R Z6160 u47 47),Z1181,Z1181⟩,⟨Z2234,(R (R Z7065 u47 47) u77 77),Z2234,Z2234⟩,⟨Z3321,(R Z7810 u116 116),Z3321,Z3321⟩⟩,⟨⟨(R u65 Z427 65),Z5339,(R u65 Z427 65),(R u65 Z427 65)⟩,⟨(R (R Z1441 u91 91) u96 96),Z6406,(R (R Z1441 u91 91) u96 96),(R (R Z1441 u91 91) u96 96)⟩,⟨(R Z2607 u116 116),Z7260,(R Z2607 u116 116),(R Z2607 u116 116)⟩,Z3671⟩,⟨⟨(R u15 Z719 15),(R (R Z5520 u32 32) u96 96),(R u15 Z719 15),(R u15 Z719 15)⟩,⟨(R Z1761 u102 102),(R Z6650 u64 64),(R Z1761 u102 102),(R Z1761 u102 102)⟩,⟨(R u53 Z2822 53),Z7424,(R u53 Z2822 53),(R u53 Z2822 53)⟩,Z3881⟩,⟨⟨(R u117 Z1056 117),Z5719,(R u117 Z1056 117),(R u117 Z1056 117)⟩,⟨Z2021,Z6908,Z2021,Z2021⟩,⟨(R u121 Z2980 121),(R Z7611 u64 64),(R u121 Z2980 121),(R u121 Z2980 121)⟩,(R (R Z4429 u32 32) u96 96)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z10 1),(R (R Z4434 u32 32) u96 96),(R u1 Z10 1),(R u1 Z10 1)⟩,⟨(R u117 Z1065 117),Z5766,(R u117 Z1065 117),(R u117 Z1065 117)⟩,⟨Z2026,(R Z6916 u64 64),Z2026,Z2026⟩,⟨(R u57 Z3011 57),(R Z7640 u47 47),(R u57 Z3011 57),(R u57 Z3011 57)⟩⟩,⟨⟨Z175,(R Z4668 u112 112),Z175,Z175⟩,⟨(R (R Z1208 u32 32) u56 56),Z6178,(R (R Z1208 u32 32) u56 56),(R (R Z1208 u32 32) u56 56)⟩,⟨Z2239,(R Z7080 u116 116),Z2239,Z2239⟩,⟨Z3351,(R Z7822 u64 64),Z3351,Z3351⟩⟩,⟨⟨(R Z462 u14 14),(R (R Z5344 u32 32) u96 96),(R Z462 u14 14),(R Z462 u14 14)⟩,⟨Z1471,Z6418,Z1471,Z1471⟩,⟨Z2623,(R Z7269 u47 47),Z2623,Z2623⟩,Z3684⟩,⟨⟨(R (R (R Z809 u79 79) u96 96) u112 112),Z5542,(R (R (R Z809 u79 79) u96 96) u112 112),(R (R (R Z809 u79 79) u96 96) u112 112)⟩,⟨Z1782,(R Z6666 u116 116),Z1782,Z1782⟩,⟨(R u117 Z2843 117),(R Z7441 u47 47),(R u117 Z2843 117),(R u117 Z2843 117)⟩,Z3886⟩⟩,⟨⟨⟨(R u65 Z30 65),(R (R Z4461 u32 32) u96 96),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z1104,Z5958,Z1104,Z1104⟩,⟨(R u121 Z2112 121),Z6938,(R u121 Z2112 121),(R u121 Z2112 121)⟩,⟨(R u124 Z3094 124),(R Z7675 u47 47),(R u124 Z3094 124),(R u124 Z3094 124)⟩⟩,⟨⟨(R u78 Z268 78),Z5104,(R u78 Z268 78),(R u78 Z268 78)⟩,⟨(R u121 Z1271 121),(R Z6238 u77 77),(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨(R Z2290 u112 112),(R Z7166 u64 64),(R Z2290 u112 112),(R Z2290 u112 112)⟩,Z3420⟩,⟨⟨(R (R Z545 u79 79) u91 91),Z5384,(R (R Z545 u79 79) u91 91),(R (R Z545 u79 79) u91 91)⟩,⟨Z1518,(R Z6482 u47 47),Z1518,Z1518⟩,⟨(R u53 Z2724 53),(R Z7299 u77 77),(R u53 Z2724 53),(R u53 Z2724 53)⟩,Z3733⟩,⟨⟨Z895,(R (R (R Z5596 u32 32) u96 96) u102 102),Z895,Z895⟩,⟨(R u4 Z1825 4),(R Z6747 u64 64),(R u4 Z1825 4),(R u4 Z1825 4)⟩,⟨(R u120 Z2909 120),(R Z7480 u47 47),(R u120 Z2909 120),(R u120 Z2909 120)⟩,(R Z4255 u91 91)⟩⟩,⟨⟨⟨(R u4 (R u1 Z91 1) 4),(R Z4512 u102 102),(R u4 (R u1 Z91 1) 4),(R u4 (R u1 Z91 1) 4)⟩,⟨Z1126,(R Z6022 u116 116),Z1126,Z1126⟩,⟨(R Z2158 u46 46),(R Z6998 u47 47),(R Z2158 u46 46),(R Z2158 u46 46)⟩,⟨(R u121 (R u117 Z3149 117) 121),Z7734,(R u121 (R u117 Z3149 117) 121),(R u121 (R u117 Z3149 117) 121)⟩⟩,⟨⟨(R u4 Z340 4),(R (R Z5195 u32 32) u96 96),(R u4 Z340 4),(R u4 Z340 4)⟩,⟨Z1317,Z6310,Z1317,Z1317⟩,⟨Z2438,Z7192,Z2438,Z2438⟩,Z3543⟩,⟨⟨(R u68 Z583 68),(R (R (R Z5435 u32 32) u91 91) u96 96),(R u68 Z583 68),(R u68 Z583 68)⟩,⟨(R u15 Z1569 15),(R Z6562 u116 116),(R u15 Z1569 15),(R u15 Z1569 15)⟩,⟨(R u117 Z2744 117),(R (R Z7359 u47 47) u77 77),(R u117 Z2744 117),(R u117 Z2744 117)⟩,Z3787⟩,⟨⟨(R Z964 u91 91),(R (R Z5617 u32 32) u96 96),(R Z964 u91 91),(R Z964 u91 91)⟩,⟨Z1871,(R Z6815 u47 47),Z1871,Z1871⟩,⟨(R u121 Z2932 121),(R Z7520 u116 116),(R u121 Z2932 121),(R u121 Z2932 121)⟩,(R (R (R Z4320 u32 32) u91 91) u96 96)⟩⟩,⟨⟨⟨(R u68 Z159 68),Z4600,(R u68 Z159 68),(R u68 Z159 68)⟩,⟨Z1164,Z6118,Z1164,Z1164⟩,⟨(R Z2210 u47 47),(R (R Z7036 u64 64) u116 116),(R Z2210 u47 47),(R Z2210 u47 47)⟩,⟨(R Z3237 u47 47),(R Z7784 u47 47),(R Z3237 u47 47),(R Z3237 u47 47)⟩⟩,⟨⟨(R u68 Z378 68),Z5263,(R u68 Z378 68),(R u68 Z378 68)⟩,⟨Z1349,Z6366,Z1349,Z1349⟩,⟨(R u57 (R u53 Z2525 53) 57),Z7228,(R u57 (R u53 Z2525 53) 57),(R u57 (R u53 Z2525 53) 57)⟩,Z3595⟩,⟨⟨(R u110 (R u78 Z697 78) 110),(R Z5498 u91 91),(R u110 (R u78 Z697 78) 110),(R u110 (R u78 Z697 78) 110)⟩,⟨(R u65 Z1698 65),Z6606,(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨(R u120 (R u117 Z2781 117) 120),(R (R (R Z7395 u47 47) u77 77) u116 116),(R u120 (R u117 Z2781 117) 120),(R u120 (R u117 Z2781 117) 120)⟩,Z3861⟩,⟨⟨(R u68 Z999 68),(R (R Z5645 u32 32) u96 96),(R u68 Z999 68),(R u68 Z999 68)⟩,⟨Z1984,Z6884,Z1984,Z1984⟩,⟨(R u57 Z2952 57),(R Z7585 u47 47),(R u57 Z2952 57),(R u57 Z2952 57)⟩,Z4390⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),(R (R Z4440 u32 32) u96 96),(R u1 Z16 1),(R u1 Z16 1)⟩,⟨Z1076,Z5790,Z1076,Z1076⟩,⟨Z2030,(R Z6922 u77 77),Z2030,Z2030⟩,⟨(R u57 Z3015 57),Z7644,(R u57 Z3015 57),(R u57 Z3015 57)⟩⟩,⟨⟨(R u65 Z207 65),Z4690,(R u65 Z207 65),(R u65 Z207 65)⟩,⟨(R u120 Z1215 120),Z6194,(R u120 Z1215 120),(R u120 Z1215 120)⟩,⟨Z2243,(R Z7104 u47 47),Z2243,Z2243⟩,⟨Z3357,(R Z7835 u116 116),Z3357,Z3357⟩⟩,⟨⟨(R u78 Z473 78),(R (R Z5350 u32 32) u96 96),(R u78 Z473 78),(R u78 Z473 78)⟩,⟨Z1475,(R Z6437 u47 47),Z1475,Z1475⟩,⟨Z2659,(R Z7280 u47 47),Z2659,Z2659⟩,Z3691⟩,⟨⟨(R u65 Z845 65),(R Z5566 u112 112),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨Z1790,(R Z6682 u116 116),Z1790,Z1790⟩,⟨(R u117 Z2847 117),(R Z7452 u64 64),(R u117 Z2847 117),(R u117 Z2847 117)⟩,(R (R Z4140 u32 32) u96 96)⟩⟩,⟨⟨⟨(R u65 Z34 65),(R (R Z4465 u32 32) u96 96),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z1113,Z5974,Z1113,Z1113⟩,⟨(R u121 Z2121 121),(R Z6945 u64 64),(R u121 Z2121 121),(R u121 Z2121 121)⟩,⟨(R u124 Z3101 124),(R (R Z7686 u47 47) u64 64),(R u124 Z3101 124),(R u124 Z3101 124)⟩⟩,⟨⟨(R u15 Z301 15),(R (R Z5118 u32 32) u96 96),(R u15 Z301 15),(R u15 Z301 15)⟩,⟨Z1288,(R Z6262 u77 77),Z1288,Z1288⟩,⟨(R (R Z2319 u46 46) u47 47),(R Z7176 u77 77),(R (R Z2319 u46 46) u47 47),(R (R Z2319 u46 46) u47 47)⟩,Z3441⟩,⟨⟨(R u4 Z554 4),Z5417,(R u4 Z554 4),(R u4 Z554 4)⟩,⟨(R u78 Z1534 78),Z6498,(R u78 Z1534 78),(R u78 Z1534 78)⟩,⟨(R u53 Z2729 53),(R (R Z7305 u77 77) u116 116),(R u53 Z2729 53),(R u53 Z2729 53)⟩,Z3739⟩,⟨⟨Z908,(R (R (R Z5601 u32 32) u96 96) u112 112),Z908,Z908⟩,⟨(R u4 Z1833 4),(R Z6761 u47 47),(R u4 Z1833 4),(R u4 Z1833 4)⟩,⟨(R u57 Z2916 57),(R (R Z7487 u47 47) u64 64),(R u57 Z2916 57),(R u57 Z2916 57)⟩,Z4274⟩⟩,⟨⟨⟨(R u68 (R u65 Z117 65) 68),Z4552,(R u68 (R u65 Z117 65) 68),(R u68 (R u65 Z117 65) 68)⟩,⟨Z1134,(R Z6038 u77 77),Z1134,Z1134⟩,⟨Z2164,(R Z7006 u47 47),Z2164,Z2164⟩,⟨(R (R Z3181 u46 46) u64 64),(R Z7739 u116 116),(R (R Z3181 u46 46) u64 64),(R (R Z3181 u46 46) u64 64)⟩⟩,⟨⟨(R u4 Z347 4),(R Z5220 u91 91),(R u4 Z347 4),(R u4 Z347 4)⟩,⟨Z1328,Z6318,Z1328,Z1328⟩,⟨(R Z2448 u112 112),Z7197,(R Z2448 u112 112),(R Z2448 u112 112)⟩,Z3550⟩,⟨⟨(R u68 Z590 68),(R (R (R Z5441 u32 32) u91 91) u96 96),(R u68 Z590 68),(R u68 Z590 68)⟩,⟨(R u15 Z1573 15),Z6570,(R u15 Z1573 15),(R u15 Z1573 15)⟩,⟨(R u117 Z2749 117),(R Z7365 u77 77),(R u117 Z2749 117),(R u117 Z2749 117)⟩,Z3801⟩,⟨⟨(R Z969 u91 91),(R (R Z5624 u32 32) u96 96),(R Z969 u91 91),(R Z969 u91 91)⟩,⟨(R u117 Z1909 117),(R Z6826 u47 47),(R u117 Z1909 117),(R u117 Z1909 117)⟩,⟨(R u121 Z2936 121),(R Z7536 u47 47),(R u121 Z2936 121),(R u121 Z2936 121)⟩,(R Z4340 u91 91)⟩⟩,⟨⟨⟨(R u68 Z163 68),Z4620,(R u68 Z163 68),(R u68 Z163 68)⟩,⟨Z1172,Z6134,Z1172,Z1172⟩,⟨Z2220,Z7043,Z2220,Z2220⟩,⟨Z3259,(R (R Z7795 u47 47) u64 64),Z3259,Z3259⟩⟩,⟨⟨(R u1 Z392 1),(R Z5317 u91 91),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨Z1394,Z6382,Z1394,Z1394⟩,⟨(R u121 (R u117 Z2551 117) 121),(R Z7245 u47 47),(R u121 (R u117 Z2551 117) 121),(R u121 (R u117 Z2551 117) 121)⟩,Z3635⟩,⟨⟨(R u15 Z707 15),(R (R Z5511 u32 32) u96 96),(R u15 Z707 15),(R u15 Z707 15)⟩,⟨Z1712,(R Z6626 u64 64),Z1712,Z1712⟩,⟨(R u117 Z2788 117),Z7402,(R u117 Z2788 117),(R u117 Z2788 117)⟩,Z3874⟩,⟨⟨(R u68 Z1010 68),(R Z5661 u102 102),(R u68 Z1010 68),(R u68 Z1010 68)⟩,⟨Z2007,(R Z6900 u64 64),Z2007,Z2007⟩,⟨(R u57 Z2956 57),(R Z7594 u47 47),(R u57 Z2956 57),(R u57 Z2956 57)⟩,(R (R (R Z4421 u32 32) u96 96) u102 102)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R (R (R Z4444 u32 32) u96 96) u112 112),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z1088,Z5837,Z1088,Z1088⟩,⟨(R Z2056 u56 56),(R Z6927 u77 77),(R Z2056 u56 56),(R Z2056 u56 56)⟩,⟨(R u121 Z3036 121),(R Z7649 u47 47),(R u121 Z3036 121),(R u121 Z3036 121)⟩⟩,⟨⟨(R Z225 u77 77),Z4732,(R Z225 u77 77),(R Z225 u77 77)⟩,⟨(R Z1229 u96 96),Z6206,(R Z1229 u96 96),(R Z1229 u96 96)⟩,⟨(R Z2266 u60 60),Z7132,(R Z2266 u60 60),(R Z2266 u60 60)⟩,⟨Z3376,(R (R Z7847 u47 47) u64 64),Z3376,Z3376⟩⟩,⟨⟨(R u78 Z485 78),(R Z5357 u102 102),(R u78 Z485 78),(R u78 Z485 78)⟩,⟨(R Z1496 u77 77),(R Z6446 u64 64),(R Z1496 u77 77),(R Z1496 u77 77)⟩,⟨Z2665,(R Z7285 u116 116),Z2665,Z2665⟩,Z3713⟩,⟨⟨Z859,Z5576,Z859,Z859⟩,⟨Z1808,(R (R Z6704 u47 47) u116 116),Z1808,Z1808⟩,⟨(R u120 Z2895 120),(R Z7458 u47 47),(R u120 Z2895 120),(R u120 Z2895 120)⟩,Z4167⟩⟩,⟨⟨⟨(R u4 (R u1 Z39 1) 4),(R Z4476 u102 102),(R u4 (R u1 Z39 1) 4),(R u4 (R u1 Z39 1) 4)⟩,⟨Z1117,Z5990,Z1117,Z1117⟩,⟨(R u121 Z2128 121),(R Z6968 u47 47),(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨Z3105,(R Z7696 u64 64),Z3105,Z3105⟩⟩,⟨⟨(R Z328 u79 79),(R (R Z5125 u32 32) u96 96),(R Z328 u79 79),(R Z328 u79 79)⟩,⟨Z1299,(R (R Z6282 u47 47) u77 77),Z1299,Z1299⟩,⟨(R u110 Z2323 110),(R Z7180 u77 77),(R u110 Z2323 110),(R u110 Z2323 110)⟩,Z3489⟩,⟨⟨(R u4 Z561 4),(R Z5423 u91 91),(R u4 Z561 4),(R u4 Z561 4)⟩,⟨(R u78 Z1546 78),(R Z6524 u47 47),(R u78 Z1546 78),(R u78 Z1546 78)⟩,⟨(R u53 Z2736 53),(R (R Z7317 u47 47) u77 77),(R u53 Z2736 53),(R u53 Z2736 53)⟩,Z3759⟩,⟨⟨Z915,(R (R Z5607 u32 32) u96 96),Z915,Z915⟩,⟨(R u4 Z1838 4),Z6781,(R u4 Z1838 4),(R u4 Z1838 4)⟩,⟨(R u57 Z2921 57),(R Z7500 u64 64),(R u57 Z2921 57),(R u57 Z2921 57)⟩,Z4291⟩⟩,⟨⟨⟨(R u4 Z146 4),Z4566,(R u4 Z146 4),(R u4 Z146 4)⟩,⟨Z1151,Z6070,Z1151,Z1151⟩,⟨(R u110 Z2174 110),(R Z7019 u47 47),(R u110 Z2174 110),(R u110 Z2174 110)⟩,⟨(R u110 Z3200 110),(R Z7758 u64 64),(R u110 Z3200 110),(R u110 Z3200 110)⟩⟩,⟨⟨(R u68 Z361 68),(R (R Z5236 u32 32) u96 96),(R u68 Z361 68),(R u68 Z361 68)⟩,⟨Z1335,(R Z6338 u47 47),Z1335,Z1335⟩,⟨(R (R Z2452 u79 79) u112 112),Z7202,(R (R Z2452 u79 79) u112 112),(R (R Z2452 u79 79) u112 112)⟩,Z3575⟩,⟨⟨(R u78 Z689 78),(R Z5462 u91 91),(R u78 Z689 78),(R u78 Z689 78)⟩,⟨(R (R (R Z1602 u79 79) u91 91) u96 96),Z6581,(R (R (R Z1602 u79 79) u91 91) u96 96),(R (R (R Z1602 u79 79) u91 91) u96 96)⟩,⟨Z2753,(R (R Z7375 u77 77) u116 116),Z2753,Z2753⟩,Z3823⟩,⟨⟨(R u4 Z978 4),(R (R Z5630 u32 32) u96 96),(R u4 Z978 4),(R u4 Z978 4)⟩,⟨(R u117 Z1917 117),(R Z6847 u64 64),(R u117 Z1917 117),(R u117 Z1917 117)⟩,⟨(R u121 Z2940 121),(R Z7558 u47 47),(R u121 Z2940 121),(R u121 Z2940 121)⟩,(R Z4364 u91 91)⟩⟩,⟨⟨⟨(R u68 Z167 68),Z4632,(R u68 Z167 68),(R u68 Z167 68)⟩,⟨Z1178,Z6146,Z1178,Z1178⟩,⟨Z2225,(R Z7051 u116 116),Z2225,Z2225⟩,⟨(R u120 Z3292 120),(R Z7805 u47 47),(R u120 Z3292 120),(R u120 Z3292 120)⟩⟩,⟨⟨(R u65 Z415 65),Z5329,(R u65 Z415 65),(R u65 Z415 65)⟩,⟨(R (R Z1420 u32 32) u60 60),(R Z6398 u64 64),(R (R Z1420 u32 32) u60 60),(R (R Z1420 u32 32) u60 60)⟩,⟨Z2582,(R Z7256 u64 64),Z2582,Z2582⟩,Z3647⟩,⟨⟨(R u15 Z713 15),(R (R Z5515 u32 32) u96 96),(R u15 Z713 15),(R u15 Z713 15)⟩,⟨Z1746,(R Z6642 u47 47),Z1746,Z1746⟩,⟨(R u53 Z2819 53),Z7414,(R u53 Z2819 53),(R u53 Z2819 53)⟩,Z3878⟩,⟨⟨(R u53 Z1032 53),(R (R Z5687 u102 102) u112 112),(R u53 Z1032 53),(R u53 Z1032 53)⟩,⟨Z2013,Z6905,Z2013,Z2013⟩,⟨(R u124 (R u121 Z2976 121) 124),(R Z7603 u116 116),(R u124 (R u121 Z2976 121) 124),(R u124 (R u121 Z2976 121) 124)⟩,(R (R Z4425 u32 32) u96 96)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R (R Z4448 u32 32) u96 96),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z1098,Z5862,Z1098,Z1098⟩,⟨Z2083,Z6934,Z2083,Z2083⟩,⟨(R u124 Z3085 124),(R Z7659 u64 64),(R u124 Z3085 124),(R u124 Z3085 124)⟩⟩,⟨⟨(R Z250 u14 14),Z5077,(R Z250 u14 14),(R Z250 u14 14)⟩,⟨(R u57 Z1248 57),(R Z6222 u47 47),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨(R u124 Z2276 124),(R Z7149 u47 47),(R u124 Z2276 124),(R u124 Z2276 124)⟩,Z3413⟩,⟨⟨(R (R Z540 u79 79) u91 91),Z5372,(R (R Z540 u79 79) u91 91),(R (R Z540 u79 79) u91 91)⟩,⟨Z1500,Z6462,Z1500,Z1500⟩,⟨(R (R Z2691 u56 56) u60 60),(R Z7293 u77 77),(R (R Z2691 u56 56) u60 60),(R (R Z2691 u56 56) u60 60)⟩,Z3726⟩,⟨⟨Z887,(R (R (R Z5589 u32 32) u96 96) u102 102),Z887,Z887⟩,⟨Z1816,Z6713,Z1816,Z1816⟩,⟨(R u120 Z2905 120),Z7474,(R u120 Z2905 120),(R u120 Z2905 120)⟩,(R (R Z4204 u32 32) u96 96)⟩⟩,⟨⟨⟨(R u68 (R u65 Z65 65) 68),(R Z4491 u102 102),(R u68 (R u65 Z65 65) 68),(R u68 (R u65 Z65 65) 68)⟩,⟨Z1121,Z6006,Z1121,Z1121⟩,⟨Z2150,Z6976,Z2150,Z2150⟩,⟨(R u57 (R u53 Z3123 53) 57),(R Z7724 u47 47),(R u57 (R u53 Z3123 53) 57),(R u57 (R u53 Z3123 53) 57)⟩⟩,⟨⟨(R Z333 u79 79),Z5146,(R Z333 u79 79),(R Z333 u79 79)⟩,⟨Z1310,Z6294,Z1310,Z1310⟩,⟨(R u110 (R u78 Z2381 78) 110),(R (R Z7186 u77 77) u116 116),(R u110 (R u78 Z2381 78) 110),(R u110 (R u78 Z2381 78) 110)⟩,Z3505⟩,⟨⟨(R u68 Z574 68),(R (R (R (R Z5431 u32 32) u91 91) u96 96) u102 102),(R u68 Z574 68),(R u68 Z574 68)⟩,⟨(R u15 Z1565 15),Z6542,(R u15 Z1565 15),(R u15 Z1565 15)⟩,⟨(R u117 Z2740 117),(R (R Z7340 u47 47) u77 77),(R u117 Z2740 117),(R u117 Z2740 117)⟩,Z3778⟩,⟨⟨Z935,(R (R Z5611 u32 32) u96 96),Z935,Z935⟩,⟨(R u68 Z1857 68),(R Z6790 u47 47),(R u68 Z1857 68),(R u68 Z1857 68)⟩,⟨(R u57 Z2928 57),(R Z7509 u47 47),(R u57 Z2928 57),(R u57 Z2928 57)⟩,Z4311⟩⟩,⟨⟨⟨(R u4 Z154 4),Z4586,(R u4 Z154 4),(R u4 Z154 4)⟩,⟨Z1158,(R Z6100 u64 64),Z1158,Z1158⟩,⟨(R u110 Z2180 110),(R Z7028 u47 47),(R u110 Z2180 110),(R u110 Z2180 110)⟩,⟨(R (R Z3232 u47 47) u64 64),(R (R Z7768 u64 64) u116 116),(R (R Z3232 u47 47) u64 64),(R (R Z3232 u47 47) u64 64)⟩⟩,⟨⟨(R u68 Z371 68),(R (R Z5241 u32 32) u96 96),(R u68 Z371 68),(R u68 Z371 68)⟩,⟨Z1339,Z6350,Z1339,Z1339⟩,⟨(R (R (R Z2478 u46 46) u47 47) u64 64),(R Z7212 u47 47),(R (R (R Z2478 u46 46) u47 47) u64 64),(R (R (R Z2478 u46 46) u47 47) u64 64)⟩,Z3589⟩,⟨⟨(R u110 (R u78 Z693 78) 110),(R Z5476 u91 91),(R u110 (R u78 Z693 78) 110),(R u110 (R u78 Z693 78) 110)⟩,⟨(R u1 Z1663 1),(R Z6592 u47 47),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R u53 Z2761 53),(R (R Z7387 u64 64) u77 77),(R u53 Z2761 53),(R u53 Z2761 53)⟩,Z3837⟩,⟨⟨(R u4 Z986 4),(R (R (R Z5636 u32 32) u96 96) u112 112),(R u4 Z986 4),(R u4 Z986 4)⟩,⟨(R Z1945 u46 46),(R Z6855 u64 64),(R Z1945 u46 46),(R Z1945 u46 46)⟩,⟨(R u121 Z2944 121),(R Z7575 u47 47),(R u121 Z2944 121),(R u121 Z2944 121)⟩,(R (R Z4372 u32 32) u96 96)⟩⟩,⟨⟨⟨(R u68 Z171 68),(R Z4652 u112 112),(R u68 Z171 68),(R u68 Z171 68)⟩,⟨Z1182,(R Z6162 u116 116),Z1182,Z1182⟩,⟨Z2235,(R (R Z7066 u77 77) u116 116),Z2235,Z2235⟩,⟨Z3331,(R (R Z7817 u64 64) u116 116),Z3331,Z3331⟩⟩,⟨⟨(R u65 Z428 65),(R (R (R Z5340 u32 32) u96 96) u102 102),(R u65 Z428 65),(R u65 Z428 65)⟩,⟨Z1447,Z6410,Z1447,Z1447⟩,⟨(R Z2608 u116 116),(R Z7262 u47 47),(R Z2608 u116 116),(R Z2608 u116 116)⟩,Z3675⟩,⟨⟨(R u15 Z722 15),(R Z5531 u102 102),(R u15 Z722 15),(R u15 Z722 15)⟩,⟨Z1762,(R Z6652 u64 64),Z1762,Z1762⟩,⟨(R u120 (R u117 Z2833 117) 120),Z7425,(R u120 (R u117 Z2833 117) 120),(R u120 (R u117 Z2833 117) 120)⟩,Z3882⟩,⟨⟨(R u117 Z1058 117),(R Z5737 u112 112),(R u117 Z1058 117),(R u117 Z1058 117)⟩,⟨Z2022,Z6909,Z2022,Z2022⟩,⟨(R u121 Z2981 121),(R Z7615 u47 47),(R u121 Z2981 121),(R u121 Z2981 121)⟩,(R (R Z4430 u32 32) u96 96)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p26114 ok26114)
