import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H3_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1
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
private def s24739 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 3457381) (lf 90117) (lf 90117)) (node (lf 11342766245) (lf 94566053740588) (lf 11342766245) (lf 11342766245)) (node (lf 100344827939107644646129676) (lf 1022420480244023328) (lf 100344827939107644646129676) (lf 100344827939107644646129676)) (node (lf 909387) (lf 8560280124589605617686) (lf 909387) (lf 909387))) (node (node (lf 1138699) (lf 1089656) (lf 1138699) (lf 1138699)) (node (lf 12550824099) (lf 9298086854736732602422) (lf 12550824099) (lf 12550824099)) (node (lf 51133264076869) (lf 1044942873944719428) (lf 51133264076869) (lf 51133264076869)) (node (lf 2056419) (lf 8560118003799113007142) (lf 2056419) (lf 2056419))) (node (node (lf 14161240211) (lf 112161729380396) (lf 14161240211) (lf 14161240211)) (node (lf 9224227824150619963546) (lf 1026938369496236116) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 68725718605909) (lf 7969687072256372719630) (lf 68725718605909) (lf 68725718605909)) (lf 1040509)) (node (node (lf 4228128783) (lf 125358016593996) (lf 4228128783) (lf 4228128783)) (node (lf 918844288368394372) (lf 1044959917515800588) (lf 918844288368394372) (lf 918844288368394372)) (node (lf 6510223393) (lf 7010609506107596963860) (lf 6510223393) (lf 6510223393)) (lf 3522869))) (node (node (node (lf 1204359) (lf 3482023) (lf 1204359) (lf 1204359)) (node (lf 12550774955) (lf 112158239719470) (lf 12550774955) (lf 12550774955)) (node (lf 1695823) (lf 1022438072698765348) (lf 1695823) (lf 1695823)) (node (lf 2056395) (lf 6936804518712649908250) (lf 2056395) (lf 2056395))) (node (node (lf 9887797121270329483268) (lf 8926461998) (lf 9887797121270329483268) (lf 9887797121270329483268)) (node (lf 846777897163571364) (lf 1035927977907241014) (lf 846777897163571364) (lf 846777897163571364)) (node (lf 122610110881943) (lf 1044959923018727518) (lf 122610110881943) (lf 122610110881943)) (node (lf 8523817079) (lf 7010609525898806263864) (lf 8523817079) (lf 8523817079))) (node (node (lf 5838921751) (lf 14362001454) (lf 5838921751) (lf 5838921751)) (node (lf 16980091053) (lf 138546787582036) (lf 16980091053) (lf 16980091053)) (node (lf 69825498701915) (lf 8560027918612425900046) (lf 69825498701915) (lf 69825498701915)) (lf 3211529)) (node (node (lf 15100813465) (lf 15033172052) (lf 15100813465) (lf 15100813465)) (node (lf 8486466154191170060422) (lf 1022435872199081998) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 1013430876934635680) (lf 7969687076654419230742) (lf 1013430876934635680) (lf 1013430876934635680)) (lf 3309885))) (node (node (node (lf 1613957) (lf 3441021) (lf 1613957) (lf 1613957)) (node (lf 103915728511117) (lf 1135030259721961518) (lf 103915728511117) (lf 103915728511117)) (node (lf 8781650092566125297806) (lf 1022431476434206768) (lf 8781650092566125297806) (lf 8781650092566125297806)) (node (lf 16980484269) (lf 7674638256163890004000) (lf 16980484269) (lf 16980484269))) (node (node (lf 3288473615) (lf 963882479503720524) (lf 3288473615) (lf 3288473615)) (node (lf 105015777091735) (lf 8265069198701746569292) (lf 105015777091735) (lf 105015777091735)) (node (lf 103972048106303450790821912) (lf 8117360102938608271372) (lf 103972048106303450790821912) (lf 103972048106303450790821912)) (node (lf 8120901689) (lf 7969930293024530235454) (lf 8120901689) (lf 8120901689))) (node (node (lf 5972893717) (lf 125356405981236) (lf 5972893717) (lf 5972893717)) (node (lf 17114325175) (lf 1035947769116541018) (lf 17114325175) (lf 17114325175)) (node (lf 123710025195727) (lf 8191201123528620867598) (lf 123710025195727) (lf 123710025195727)) (lf 3162391)) (node (node (lf 88255274414894044227608580) (lf 14630715482) (lf 88255274414894044227608580) (lf 88255274414894044227608580)) (node (lf 14564270279) (lf 1022435872601735188) (lf 14564270279) (lf 14564270279)) (node (lf 128108474179749) (lf 7010510428015306260502) (lf 128108474179749) (lf 128108474179749)) (lf 3490125))) (node (node (node (lf 79791760605869320014184452) (lf 12214919222) (lf 79791760605869320014184452) (lf 79791760605869320014184452)) (node (lf 3288719405) (lf 8265105214304626065460) (lf 3288719405) (lf 3288719405)) (node (lf 941365585509941392) (lf 1022431477239513148) (lf 941365585509941392) (lf 941365585509941392)) (node (lf 7449944145) (lf 8560289137286418513952) (lf 7449944145) (lf 7449944145))) (node (node (lf 14027071633) (lf 1035953267547095140) (lf 14027071633) (lf 14027071633)) (node (lf 12416622761) (lf 1144026463994839116) (lf 12416622761) (lf 12416622761)) (node (lf 104576584825608357357961242) (lf 6789077437138304417806) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (lf 139104127525053)) (node (node (lf 50031738707987) (lf 139650191573046) (lf 50031738707987) (lf 50031738707987)) (node (lf 103366442483872) (lf 1022398488668962828) (lf 103366442483872) (lf 103366442483872)) (node (lf 6510338141) (lf 5903633724897170210836) (lf 6510338141) (lf 6510338141)) (lf 3309863)) (node (node (lf 819747502366670982) (lf 17046683768) (lf 819747502366670982) (lf 819747502366670982)) (node (lf 13758980291) (lf 1044959918186889238) (lf 13758980291) (lf 13758980291)) (node (lf 7047274597) (lf 7010609507207108591638) (lf 7047274597) (lf 7047274597)) (lf 3211609)))) (node (node (node (node (lf 548871) (lf 3408231) (lf 548871) (lf 548871)) (node (lf 11879653541) (lf 9371954890327439704108) (lf 11879653541) (lf 11879653541)) (node (lf 114912724033677) (lf 1022435873407041568) (lf 114912724033677) (lf 114912724033677)) (node (lf 614443) (lf 7010483408616565243930) (lf 614443) (lf 614443))) (node (node (lf 9597722763) (lf 17046683655) (lf 9597722763) (lf 9597722763)) (node (lf 29140480991253) (lf 1144014369366638646) (lf 29140480991253) (lf 29140480991253)) (node (lf 102762974726248130400632900) (lf 1022439174492110918) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 1728691) (lf 8117423167627042734118) (lf 1728691) (lf 1728691))) (node (node (lf 46732801155093) (lf 119858310889516) (lf 46732801155093) (lf 46732801155093)) (node (lf 33539064504365) (lf 1008926169741606996) (lf 33539064504365) (lf 33539064504365)) (node (lf 68725987057741) (lf 6493974567954688507918) (lf 68725987057741) (lf 68725987057741)) (lf 1040481)) (node (node (lf 4228079639) (lf 139651667968076) (lf 4228079639) (lf 4228079639)) (node (lf 1026932878649892996) (lf 1022401787338113038) (lf 1026932878649892996) (lf 1026932878649892996)) (node (lf 123710025179345) (lf 8117414150532183326740) (lf 123710025179345) (lf 123710025179345)) (lf 3522871))) (node (node (node (lf 1597579) (lf 3473779) (lf 1597579) (lf 1597579)) (node (lf 24741897609229) (lf 1135020364117164078) (lf 24741897609229) (lf 24741897609229)) (node (lf 52232104501263) (lf 1022420480646676518) (lf 52232104501263) (lf 52232104501263)) (node (lf 893029) (lf 7010609509406131847194) (lf 893029) (lf 893029))) (node (node (lf 918828891447050372) (lf 963869285229969460) (lf 918828891447050372) (lf 918828891447050372)) (node (lf 846777897163456660) (lf 1144014369366933558) (lf 846777897163456660) (lf 846777897163456660)) (node (lf 999917878962176198) (lf 7674485122781442850828) (lf 999917878962176198) (lf 999917878962176198)) (node (lf 8523800679) (lf 7674701319752812838968) (lf 8523800679) (lf 8523800679))) (node (node (lf 118209782145171) (lf 15435874350) (lf 118209782145171) (lf 118209782145171)) (node (lf 34638576148527) (lf 9298140915524447191126) (lf 34638576148527) (lf 34638576148527)) (node (lf 8523620447) (lf 7674593210272011567118) (lf 8523620447) (lf 8523620447)) (lf 3178765)) (node (node (lf 87650737709102135901454371) (lf 16912449620) (lf 87650737709102135901454371) (lf 87650737709102135901454371)) (node (lf 4899528773) (lf 1022399588717477908) (lf 4899528773) (lf 4899528773)) (node (lf 811075) (lf 6493974572352735019030) (lf 811075) (lf 811075)) (lf 3195205))) (node (node (node (lf 581639) (lf 3408255) (lf 581639) (lf 581639)) (node (lf 8707655931444491223180) (lf 1135033558256893998) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 53331750412365) (lf 1044959919931719728) (lf 53331750412365) (lf 53331750412365)) (node (lf 1040495) (lf 8191183119025716002848) (lf 1040495) (lf 1040495))) (node (node (lf 5435957261) (lf 1144026463994478599) (lf 5435957261) (lf 5435957261)) (node (lf 828762948696850582) (lf 1008918473160163404) (lf 828762948696850582) (lf 828762948696850582)) (node (lf 123709622509721) (lf 8560226075896518934540) (lf 123709622509721) (lf 123709622509721)) (node (lf 1040507) (lf 8560226106682844512324) (lf 1040507) (lf 1040507))) (node (node (lf 10268893333) (lf 139650057355316) (lf 10268893333) (lf 10268893333)) (node (lf 12819341489) (lf 9371972933313251541088) (lf 12819341489) (lf 12819341489)) (node (lf 140202833862863) (lf 8560145012202737745934) (lf 140202833862863) (lf 140202833862863)) (lf 3490079)) (node (node (lf 6641602578041397330052) (lf 126458870415456) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 15638012101) (lf 1022401787874983958) (lf 15638012101) (lf 15638012101)) (node (lf 1062975421309026468) (lf 7010555464011580047382) (lf 1062975421309026468) (lf 1062975421309026468)) (lf 3244369))) (node (node (node (lf 1646727) (lf 13825515598) (lf 1646727) (lf 1646727)) (node (lf 97318323159184) (lf 8486529193584326639668) (lf 97318323159184) (lf 97318323159184)) (node (lf 1728595) (lf 1044959920737026108) (lf 1728595) (lf 1728595)) (node (lf 663601) (lf 7010591500505180471332) (lf 663601) (lf 663601))) (node (node (lf 1812111379) (lf 126452897874022) (lf 1812111379) (lf 1812111379)) (node (lf 34638710399003) (lf 8486466157483194499150) (lf 34638710399003) (lf 34638710399003)) (node (lf 122610379350171) (lf 7305586271203111387150) (lf 122610379350171) (lf 122610379350171)) (lf 1139548160517701820)) (node (node (lf 102264984453258) (lf 117660227125306) (lf 102264984453258) (lf 102264984453258)) (node (lf 13624713411) (lf 1022407284762116108) (lf 13624713411) (lf 13624713411)) (node (lf 6510338129) (lf 7674521155976508391444) (lf 6510338129) (lf 6510338129)) (lf 3457325)) (node (node (lf 1035927981061849222) (lf 1144008871808188460) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 14698537163) (lf 1022413882771505178) (lf 14698537163) (lf 14698537163)) (node (lf 8121032805) (lf 7969849206241004863510) (lf 8121032805) (lf 8121032805)) (lf 3342681)))) (node (node (node (node (lf 286739) (lf 3539303) (lf 286739) (lf 286739)) (node (lf 15637815465) (lf 837768490630152238) (lf 15637815465) (lf 15637815465)) (node (lf 130305886822541) (lf 1022408385884373028) (lf 130305886822541) (lf 130305886822541)) (node (lf 1941707) (lf 8117288053041151606810) (lf 1941707) (lf 1941707))) (node (node (lf 10403045515) (lf 1135001673023848492) (lf 10403045515) (lf 10403045515)) (node (lf 33538661720085) (lf 981884782378696758) (lf 33538661720085) (lf 33538661720085)) (node (lf 65427317923927) (lf 999913473130086480) (lf 65427317923927) (lf 65427317923927)) (node (lf 8121131093) (lf 7674728336952530599984) (lf 8121131093) (lf 8121131093))) (node (node (lf 10182981059645284720644) (lf 138550008840236) (lf 10182981059645284720644) (lf 10182981059645284720644)) (node (lf 1423171021246464044) (lf 1035951066443415636) (lf 1423171021246464044) (lf 1423171021246464044)) (node (lf 139103053766861) (lf 7231844330904412749838) (lf 139103053766861) (lf 139103053766861)) (lf 1729451534465302624)) (node (node (lf 4228046863) (lf 123159127523406) (lf 4228046863) (lf 4228046863)) (node (lf 56630687948871) (lf 1022413881966198798) (lf 56630687948871) (lf 56630687948871)) (node (lf 123709890961569) (lf 8560226080294565445652) (lf 123709890961569) (lf 123709890961569)) (lf 3277113))) (node (node (node (lf 7158066364012550996100) (lf 3375481) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 33538124849165) (lf 138546787287086) (lf 33538124849165) (lf 33538124849165)) (node (lf 100949364644899552838074382) (lf 1022431475763118118) (lf 100949364644899552838074382) (lf 100949364644899552838074382)) (node (lf 8389501029) (lf 8117423161029972967450) (lf 8389501029) (lf 8389501029))) (node (node (lf 5301985295) (lf 100064484589622) (lf 5301985295) (lf 5301985295)) (node (lf 65425170178103) (lf 9298086856935755857978) (lf 65425170178103) (lf 65425170178103)) (node (lf 999917328870719638) (lf 8559964867118130970636) (lf 999917328870719638) (lf 999917328870719638)) (node (lf 7986798647) (lf 8191291218610912624696) (lf 7986798647) (lf 7986798647))) (node (node (lf 963870385950048390) (lf 100067638165556) (lf 963870385950048390) (lf 963870385950048390)) (node (lf 69823216705583) (lf 1026938370838528086) (lf 69823216705583) (lf 69823216705583)) (node (lf 69825364451407) (lf 8191147080333092323342) (lf 69825364451407) (lf 69825364451407)) (lf 3293453)) (node (node (lf 12013854883) (lf 125358687682646) (lf 12013854883) (lf 12013854883)) (node (lf 5973286981) (lf 1022408384810631188) (lf 5973286981) (lf 5973286981)) (node (lf 1859779) (lf 7231844335302459260950) (lf 1859779) (lf 1859779)) (lf 3162439))) (node (node (node (lf 1630343) (lf 3539327) (lf 1630343) (lf 1630343)) (node (lf 26941189316623) (lf 819754093865517108) (lf 26941189316623) (lf 26941189316623)) (node (lf 101553310987325458780586000) (lf 1022425979412856888) (lf 101553310987325458780586000) (lf 101553310987325458780586000)) (node (lf 7449927759) (lf 8560145022098342395936) (lf 7449927759) (lf 7449927759))) (node (node (lf 9731956877) (lf 981902375437156438) (lf 9731956877) (lf 9731956877)) (node (lf 66524279136309) (lf 8265123241897275113548) (lf 66524279136309) (lf 66524279136309)) (node (lf 119311374549144) (lf 7010429358823966933006) (lf 119311374549144) (lf 119311374549144)) (node (lf 2089211) (lf 8191327260602071187536) (lf 2089211) (lf 2089211))) (node (node (lf 10805780629) (lf 12214501430) (lf 10805780629) (lf 10805780629)) (node (lf 12819243169) (lf 9371981942711529554020) (lf 12819243169) (lf 12819243169)) (node (lf 140202699579599) (lf 8191246159524894654478) (lf 140202699579599) (lf 140202699579599)) (lf 3277089)) (node (node (lf 1368103) (lf 126459138850916) (lf 1368103) (lf 1368103)) (node (lf 8560262142083443769540) (lf 1022413882503069718) (lf 8560262142083443769540) (lf 8560262142083443769540)) (node (lf 108203214782563847118798918) (lf 8191147084731138834454) (lf 108203214782563847118798918) (lf 108203214782563847118798918)) (lf 3473749))) (node (node (node (lf 1646725) (lf 14362402902) (lf 1646725) (lf 1646725)) (node (lf 3557187619) (lf 9372080995515052818484) (lf 3557187619) (lf 3557187619)) (node (lf 14698602707) (lf 1022435875420307518) (lf 14698602707) (lf 14698602707)) (node (lf 974947) (lf 7674692301558441803812) (lf 974947) (lf 974947))) (node (node (lf 10134659219) (lf 138547525812344) (lf 10134659219) (lf 10134659219)) (node (lf 94905178115550791936065562) (lf 981897976518230094) (lf 94905178115550791936065562) (lf 94905178115550791936065562)) (node (lf 9224371956933029609626) (lf 8191029986742780477454) (lf 9224371956933029609626) (lf 9224371956933029609626)) (lf 69826975227999)) (node (node (lf 981886983751221386) (lf 12483231802) (lf 981886983751221386) (lf 981886983751221386)) (node (lf 55531042021443) (lf 1022420478901846028) (lf 55531042021443) (lf 55531042021443)) (node (lf 6510321753) (lf 7010501419716539875348) (lf 6510321753) (lf 6510321753)) (lf 3506479)) (node (node (lf 3825541159) (lf 8264952087519248678956) (lf 3825541159) (lf 3825541159)) (node (lf 1679437) (lf 1022431474957811738) (lf 1679437) (lf 1679437)) (node (lf 128108541542600) (lf 8191246163922941165590) (lf 128108541542600) (lf 128108541542600)) (lf 3473755)))) (node (node (node (node (lf 1204357) (lf 3441003) (lf 1204357) (lf 1204357)) (node (lf 3959791659) (lf 1144014369366392878) (lf 3959791659) (lf 3959791659)) (node (lf 8707800064226900869260) (lf 1022424878559035428) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 1958091) (lf 7674638252865355120666) (lf 1958091) (lf 1958091))) (node (node (lf 1155085) (lf 9060384814) (lf 1155085) (lf 1155085)) (node (lf 93091568025196665124454420) (lf 9371954895824997842998) (lf 93091568025196665124454420) (lf 93091568025196665124454420)) (node (lf 103367511432038939215151174) (lf 1022439175700070488) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 8389566517) (lf 8191291214212866113584) (lf 8389566517) (lf 8389566517))) (node (node (lf 810731505810817156) (lf 12482723886) (lf 810731505810817156) (lf 810731505810817156)) (node (lf 139100906021045) (lf 1144039658134208596) (lf 139100906021045) (lf 139100906021045)) (node (lf 138553297944780) (lf 8191075022739054264334) (lf 138553297944780) (lf 138553297944780)) (lf 3514795)) (node (node (lf 10551960982613844475918) (lf 138552290541646) (lf 10551960982613844475918) (lf 10551960982613844475918)) (node (lf 98531217821735768226848774) (lf 1022425976594284558) (lf 98531217821735768226848774) (lf 98531217821735768226848774)) (node (lf 8302034753247350751392) (lf 7010456384819777716246) (lf 8302034753247350751392) (lf 8302034753247350751392)) (lf 3440955))) (node (node (node (lf 565253) (lf 3219847) (lf 565253) (lf 565253)) (node (lf 97318390292621) (lf 1008926169741606958) (lf 97318390292621) (lf 97318390292621)) (node (lf 122609439662223) (lf 1022418282294476848) (lf 122609439662223) (lf 122609439662223)) (node (lf 16980484325) (lf 8117504225823265783834) (lf 16980484325) (lf 16980484325))) (node (node (lf 113259295359110) (lf 102263507845178) (lf 113259295359110) (lf 113259295359110)) (node (lf 93696104730989123407855654) (lf 9298140900131284402234) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 66526963769431) (lf 8560009903114404757516) (lf 66526963769431) (lf 66526963769431)) (node (lf 66528440164409) (lf 7969876248729490063420) (lf 66528440164409) (lf 66528440164409))) (node (node (lf 3825410071) (lf 12080283700) (lf 3825410071) (lf 3825410071)) (node (lf 8523341879) (lf 8412724223781565628506) (lf 8523341879) (lf 8523341879)) (node (lf 6376054863) (lf 8191183109130111352846) (lf 6376054863) (lf 6376054863)) (lf 3227925)) (node (node (lf 55528894341157) (lf 139652339056726) (lf 55528894341157) (lf 55528894341157)) (node (lf 7047159881) (lf 1022421578950361108) (lf 7047159881) (lf 7047159881)) (node (lf 57731139018789) (lf 8191075027137100775446) (lf 57731139018789) (lf 57731139018789)) (lf 3342663))) (node (node (node (lf 598033) (lf 12080685108) (lf 598033) (lf 598033)) (node (lf 91277957943850287122169870) (lf 9298086853637220974644) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 123709085556937) (lf 1022438074040942648) (lf 123709085556937) (lf 123709085556937)) (node (lf 7449731119) (lf 8560226086891635212320) (lf 7449731119) (lf 7449731119))) (node (node (lf 10805715085) (lf 1135024762768031830) (lf 10805715085) (lf 10805715085)) (node (lf 11511308765289616048152) (lf 9371954907919625748556) (lf 11511308765289616048152) (lf 11511308765289616048152)) (node (lf 52233044189211) (lf 5682272792713718054926) (lf 52233044189211) (lf 52233044189211)) (node (lf 8389566557) (lf 8560280160873489334360) (lf 8389566557) (lf 8389566557))) (node (node (lf 14563942553) (lf 125356540198966) (lf 14563942553) (lf 14563942553)) (node (lf 12416589985) (lf 1144040757646000230) (lf 12416589985) (lf 12416589985)) (node (lf 1144036915530088654) (lf 8191327224318187470862) (lf 1144036915530088654) (lf 1144036915530088654)) (lf 3309861)) (node (node (lf 88859811084653856798556166) (lf 15436021862) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 6107553867) (lf 1022431474689376278) (lf 6107553867) (lf 6107553867)) (node (lf 1071984270166999238) (lf 7674674279463350894614) (lf 1071984270166999238) (lf 1071984270166999238)) (lf 3473751))) (node (node (node (lf 1384601) (lf 15301910628) (lf 1384601) (lf 1384601)) (node (lf 12148170915) (lf 8265060179407863906358) (lf 12148170915) (lf 12148170915)) (node (lf 14698569875) (lf 1022435875822960708) (lf 14698569875) (lf 14698569875)) (node (lf 811091) (lf 6936804525309719674918) (lf 811091) (lf 811091))) (node (node (lf 10403111059) (lf 11543101484) (lf 10403111059) (lf 10403111059)) (node (lf 105015911211163) (lf 1035941172046774350) (lf 105015911211163) (lf 105015911211163)) (node (lf 53332555817045) (lf 6936669404126758780942) (lf 53332555817045) (lf 53332555817045)) (lf 140204511707326)) (node (node (lf 6375612443) (lf 13690896460) (lf 6375612443) (lf 6375612443)) (node (lf 97926681079912863791333380) (lf 1022431474018287628) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 6510321697) (lf 7674638249566820237332) (lf 6510321697) (lf 6510321697)) (lf 3309873)) (node (node (lf 7046766629) (lf 9371765739143089799212) (lf 7046766629) (lf 7046766629)) (node (lf 51132727140365) (lf 1022407286104293408) (lf 51132727140365) (lf 51132727140365)) (node (lf 128108541313192) (lf 8560226081394077073430) (lf 128108541313192) (lf 128108541313192)) (lf 3514795))))) (node (node (node (node (node (lf 286725) (lf 3506533) (lf 286725) (lf 286725)) (node (lf 11879653543) (lf 1144008871808499756) (lf 11879653543) (lf 11879653543)) (node (lf 114912724082829) (lf 1022424878290599968) (lf 114912724082829) (lf 114912724082829)) (node (lf 909355) (lf 8560289131788860375062) (lf 909355) (lf 909355))) (node (node (lf 1006739467) (lf 1106040) (lf 1006739467) (lf 1006739467)) (node (lf 12550824083) (lf 1026920777310175286) (lf 12550824083) (lf 12550824083)) (node (lf 51133264076821) (lf 1022431477910601798) (lf 51133264076821) (lf 51133264076821)) (node (lf 2056403) (lf 7010609516003201613862) (lf 2056403) (lf 2056403))) (node (node (lf 7748434236364146507923) (lf 113261241024556) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 9224218816401005428890) (lf 1035945568885194836) (lf 9224218816401005428890) (lf 9224218816401005428890)) (node (lf 68725718605901) (lf 8117261024846317568014) (lf 68725718605901) (lf 68725718605901)) (lf 8523849825)) (node (node (lf 6375612431) (lf 126457528238156) (lf 6375612431) (lf 6375612431)) (node (lf 8412634141899923931268) (lf 1022398488803180558) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 123710025212121) (lf 7231970434992514236436) (lf 123710025212121) (lf 123710025212121)) (lf 3408183))) (node (node (node (lf 1335431) (lf 3359091) (lf 1335431) (lf 1335431)) (node (lf 12550758563) (lf 1144026463994478638) (lf 12550758563) (lf 12550758563)) (node (lf 52232238784583) (lf 1044959919126413348) (lf 52232238784583) (lf 52232238784583)) (node (lf 2056363) (lf 7010591495007622332442) (lf 2056363) (lf 2056363))) (node (node (lf 112711552835723) (lf 9060679726) (lf 112711552835723) (lf 112711552835723)) (node (lf 846777897163571348) (lf 9298194941127789690934) (lf 846777897163571348) (lf 846777897163571348)) (node (lf 119311441649815) (lf 5534662810227242549260) (lf 119311441649815) (lf 119311441649815)) (node (lf 8121147495) (lf 7674692312553558081592) (lf 8121147495) (lf 8121147495))) (node (node (lf 84023517546404981246148614) (lf 14630469678) (lf 84023517546404981246148614) (lf 84023517546404981246148614)) (node (lf 139100905971885) (lf 139646433427540) (lf 139100905971885) (lf 139100905971885)) (node (lf 6510338139) (lf 6936723447322287325198) (lf 6510338139) (lf 6510338139)) (lf 3227913)) (node (node (lf 15100813457) (lf 15301640276) (lf 15100813457) (lf 15100813457)) (node (lf 8486466157489772093574) (lf 1022438071222370318) (lf 8486466157489772093574) (lf 8486466157489772093574)) (node (lf 1859683) (lf 8117261029244364079126) (lf 1859683) (lf 1859683)) (lf 3350935))) (node (node (node (lf 122887) (lf 3506557) (lf 122887) (lf 122887)) (node (lf 130304007577741) (lf 1144037459110920238) (lf 130304007577741) (lf 130304007577741)) (node (lf 8781650092566125265038) (lf 1022435874480783408) (lf 8781650092566125265038) (lf 8781650092566125265038)) (node (lf 15906480301) (lf 8117360113933724549152) (lf 15906480301) (lf 15906480301))) (node (node (lf 5435957263) (lf 1026932874152804428) (lf 5435957263) (lf 5435957263)) (node (lf 101717107859607) (lf 927853681478058060) (lf 101717107859607) (lf 101717107859607)) (node (lf 103972048137830297584074776) (lf 8560081960708442816524) (lf 103972048137830297584074776) (lf 103972048137830297584074776)) (node (lf 66527500640313) (lf 8560226103384309628990) (lf 66527500640313) (lf 66527500640313))) (node (node (lf 3825475609) (lf 126455917625396) (lf 3825475609) (lf 3825475609)) (node (lf 140200551866551) (lf 9298194960918998990938) (lf 140200551866551) (lf 140200551866551)) (node (lf 140202833862875) (lf 8560136005003482988558) (lf 140202833862875) (lf 140202833862875)) (lf 3211543)) (node (node (lf 125905692565667) (lf 138553095848026) (lf 125905692565667) (lf 125905692565667)) (node (lf 15638012103) (lf 1022438071625023508) (lf 15638012103) (lf 15638012103)) (node (lf 1062977070778040516) (lf 7674593214670058078230) (lf 1062977070778040516) (lf 1062977070778040516)) (lf 3408207))) (node (node (node (lf 1187975) (lf 12483338298) (lf 1187975) (lf 1187975)) (node (lf 11215841098488869093392) (lf 963869284357554228) (lf 11215841098488869093392) (lf 11215841098488869093392)) (node (lf 1008921229322190992) (lf 1022435875286089788) (lf 1008921229322190992) (lf 1008921229322190992)) (node (lf 860241) (lf 7010510435711887654948) (lf 860241) (lf 860241))) (node (node (lf 14027202705) (lf 1035953267681312868) (lf 14027202705) (lf 14027202705)) (node (lf 12416622745) (lf 113257751412814) (lf 12416622745) (lf 12416622745)) (node (lf 104576584825608357357895706) (lf 6936651389728249266190) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (lf 139105000063196)) (node (node (lf 50031738707979) (lf 112162668904506) (lf 50031738707979) (lf 50031738707979)) (node (lf 4765294659) (lf 1022399588180606988) (lf 4765294659) (lf 4765294659)) (node (lf 53332690018385) (lf 6124994653782087483412) (lf 53332690018385) (lf 53332690018385)) (lf 3162411)) (node (node (lf 1035920284480454790) (lf 139654889193596) (lf 1035920284480454790) (lf 1035920284480454790)) (node (lf 14698520779) (lf 1022405086678351898) (lf 14698520779) (lf 14698520779)) (node (lf 66527500755045) (lf 7674692293861860409366) (lf 66527500755045) (lf 66527500755045)) (lf 3227993)))) (node (node (node (node (lf 155659) (lf 3424615) (lf 155659) (lf 155659)) (node (lf 12416524453) (lf 9371981911925203976236) (lf 12416524453) (lf 12416524453)) (node (lf 121510062301325) (lf 1022438072430329888) (lf 121510062301325) (lf 121510062301325)) (node (lf 109412288176133264657432618) (lf 7231844337501482516506) (lf 109412288176133264657432618) (lf 109412288176133264657432618))) (node (node (lf 10403029131) (lf 17046757502) (lf 10403029131) (lf 10403029131)) (node (lf 33538930286629) (lf 8265105215404137693238) (lf 33538930286629) (lf 33538930286629)) (node (lf 102762974726246480931749908) (lf 1044959921408114758) (lf 102762974726246480931749908) (lf 102762974726246480931749908)) (node (lf 137454121795762) (lf 8560145025396877279270) (lf 137454121795762) (lf 137454121795762))) (node (node (lf 10182836929063844724740) (lf 123156845821996) (lf 10182836929063844724740) (lf 10182836929063844724740)) (node (lf 68723570860085) (lf 1035947767908483156) (lf 68723570860085) (lf 68723570860085)) (node (lf 68725718556749) (lf 6789122473134578204686) (lf 68725718556749) (lf 68725718556749)) (lf 1024121)) (node (node (lf 6375563287) (lf 13825114190) (lf 6375563287) (lf 6375563287)) (node (lf 1630279) (lf 1022405085873045518) (lf 1630279) (lf 1630279)) (node (lf 123710025179297) (lf 7969849205141493235732) (lf 123710025179297) (lf 123710025179297)) (lf 3178809))) (node (node (node (lf 1335443) (lf 3506547) (lf 1335443) (lf 1335443)) (node (lf 33538393350181) (lf 119852807913518) (lf 33538393350181) (lf 33538393350181)) (node (lf 100949364644900102929465414) (lf 1022421580158320678) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (node (lf 1024109) (lf 7969840201240773361690) (lf 1024109) (lf 1024109))) (node (node (lf 918828891648401540) (lf 1026919680013271092) (lf 918828891648401540) (lf 918828891648401540)) (node (lf 1499191) (lf 9372080996614564446262) (lf 1499191) (lf 1499191)) (node (lf 999917878962176150) (lf 7010438364923710062604) (lf 999917878962176150) (lf 999917878962176150)) (node (lf 8523800663) (lf 7969849224932702535736) (lf 8523800663) (lf 8523800663))) (node (node (lf 819738705199775878) (lf 983086) (lf 819738705199775878) (lf 819738705199775878)) (node (lf 4228341815) (lf 9371927891819419615318) (lf 4228341815) (lf 4228341815)) (node (lf 52232909938767) (lf 8117315068041846112270) (lf 52232909938767) (lf 52232909938767)) (lf 3195149)) (node (node (lf 11208532131) (lf 17046683732) (lf 11208532131) (lf 11208532131)) (node (lf 5436416071) (lf 1022401787740766228) (lf 5436416071) (lf 5436416071)) (node (lf 811043) (lf 6789122477532624715798) (lf 811043) (lf 811043)) (lf 3260741))) (node (node (node (lf 1171591) (lf 3441023) (lf 1171591) (lf 1171591)) (node (lf 8707709976289488486540) (lf 138546787581998) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 5436465229) (lf 1022420481854636088) (lf 5436465229) (lf 5436465229)) (node (lf 909391) (lf 8191201133424225517600) (lf 909391) (lf 909391))) (node (node (lf 3288604689) (lf 117656804573268) (lf 3288604689) (lf 3288604689)) (node (lf 855785096552431766) (lf 1135019264605585484) (lf 855785096552431766) (lf 855785096552431766)) (node (lf 123159866687688) (lf 5534689832924518449166) (lf 123159866687688) (lf 123159866687688)) (node (lf 1007707) (lf 8560262135479863541828) (lf 1007707) (lf 1007707))) (node (node (lf 10805780631) (lf 102266795671606) (lf 10805780631) (lf 10805780631)) (node (lf 12819341473) (lf 9298194964217533874272) (lf 12819341473) (lf 12819341473)) (node (lf 122610245099727) (lf 7674728318260832927758) (lf 122610245099727) (lf 122610245099727)) (lf 3522847)) (node (node (lf 8412490009117514285188) (lf 15033368672) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 14564335817) (lf 1022405086409916438) (lf 14564335817) (lf 14564335817)) (node (lf 1892455) (lf 7674638250666331865110) (lf 1892455) (lf 1892455)) (lf 3342673))) (node (node (node (lf 1187973) (lf 13825531982) (lf 1187973) (lf 1187973)) (node (lf 1466419) (lf 9371972909123995729972) (lf 1466419) (lf 1466419)) (node (lf 5839167571) (lf 1022424880303865918) (lf 5839167571) (lf 5839167571)) (node (lf 974965) (lf 7674674287159932289060) (lf 974965) (lf 974965))) (node (node (lf 3422724115) (lf 1135033558995271782) (lf 3422724115) (lf 3422724115)) (node (lf 94905178124558541550665770) (lf 963883578008715342) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (node (lf 121510733439131) (lf 7674521152677973508110) (lf 121510733439131) (lf 121510733439131)) (lf 2089087)) (node (node (lf 119857170497674) (lf 119859250413626) (lf 119857170497674) (lf 119857170497674)) (node (lf 13624729795) (lf 1022408384273760268) (lf 13624729795) (lf 13624729795)) (node (lf 53332689952801) (lf 5903651739295679725588) (lf 53332689952801) (lf 53332689952801)) (lf 3408175)) (node (node (lf 1384489) (lf 6715425585324827770924) (lf 1384489) (lf 1384489)) (node (lf 13893197963) (lf 1022418280818081818) (lf 13893197963) (lf 13893197963)) (node (lf 7047258185) (lf 8117423158830949711894) (lf 7047258185) (lf 7047258185)) (lf 3359067)))) (node (node (node (node (lf 548899) (lf 3309929) (lf 548899) (lf 548899)) (node (lf 15637881001) (lf 1008906378532012078) (lf 15637881001) (lf 15637881001)) (node (lf 130306960629901) (lf 1022418281489170468) (lf 130306960629901) (lf 130306960629901)) (node (lf 1941675) (lf 8191075029336124031002) (lf 1941675) (lf 1941675))) (node (node (lf 11476787339) (lf 100064484048942) (lf 11476787339) (lf 11476787339)) (node (lf 64324987297813) (lf 9298140897932261146678) (lf 64324987297813) (lf 64324987297813)) (node (lf 52232775720983) (lf 1022439175163199568) (lf 52232775720983) (lf 52232775720983)) (node (lf 8121131061) (lf 8117450194722365145136) (lf 8121131061) (lf 8121131061))) (node (node (lf 99516071190675) (lf 139649520484396) (lf 99516071190675) (lf 99516071190675)) (node (lf 12685107381) (lf 1135030259721961556) (lf 12685107381) (lf 12685107381)) (node (lf 139103322218701) (lf 7674566188674247294990) (lf 139103322218701) (lf 139103322218701)) (lf 3162371)) (node (node (lf 6375530511) (lf 125358150811726) (lf 6375530511) (lf 6375530511)) (node (lf 98530627489893313900199942) (lf 1022418280012775438) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 123709890896033) (lf 5903651740395191353366) (lf 123709890896033) (lf 123709890896033)) (lf 3309881))) (node (node (node (lf 106501) (lf 3408249) (lf 106501) (lf 106501)) (node (lf 90673421238059478307651620) (lf 139646433132590) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (node (lf 122609573945543) (lf 1022435873809694758) (lf 122609573945543) (lf 122609573945543)) (node (lf 7315693645) (lf 8560145018799807512602) (lf 7315693645) (lf 7315693645))) (node (node (lf 79174434898054) (lf 1135007170581987382) (lf 79174434898054) (lf 79174434898054)) (node (lf 31339772698647) (lf 963872582892437562) (lf 31339772698647) (lf 31339772698647)) (node (lf 1777753) (lf 7674539165976971395084) (lf 1777753) (lf 1777753)) (node (lf 7986667575) (lf 8191327247407931654200) (lf 7986667575) (lf 7986667575))) (node (node (lf 1253401) (lf 102266661453876) (lf 1253401) (lf 1253401)) (node (lf 8523341883) (lf 1035945570093285462) (lf 8523341883) (lf 8523341883)) (node (lf 6376087631) (lf 8560081961807954444302) (lf 6376087631) (lf 6376087631)) (lf 3326221)) (node (node (lf 1351717) (lf 126458199326806) (lf 1351717) (lf 1351717)) (node (lf 7047028805) (lf 1022413882368851988) (lf 7047028805) (lf 7047028805)) (node (lf 1859747) (lf 7674566193072293806102) (lf 1859747) (lf 1859747)) (lf 3211591))) (node (node (node (lf 335877) (lf 3309953) (lf 335877) (lf 335877)) (node (lf 25841409253391) (lf 9371765743541136310324) (lf 25841409253391) (lf 25841409253391)) (node (lf 123709085573325) (lf 1022431476971077688) (lf 123709085573325) (lf 123709085573325)) (node (lf 7449927727) (lf 7969930276531855818784) (lf 7449927727) (lf 7449927727))) (node (node (lf 10805715087) (lf 1008923973201428566) (lf 10805715087) (lf 10805715087)) (node (lf 11511025036863824265240) (lf 8412697194487219961932) (lf 11511025036863824265240) (lf 11511025036863824265240)) (node (lf 1008925627905540248) (lf 7674512145478718750734) (lf 1008925627905540248) (lf 1008925627905540248)) (node (lf 2056411) (lf 8560280156475442823248) (lf 2056411) (lf 2056411))) (node (node (lf 12416393365) (lf 117659958689846) (lf 12416393365) (lf 12416393365)) (node (lf 12685090993) (lf 1135032458745413732) (lf 12685090993) (lf 12685090993)) (node (lf 1008928926708973774) (lf 7969930266636251168782) (lf 1008928926708973774) (lf 1008928926708973774)) (lf 3359011)) (node (node (lf 56628003282983) (lf 15301804132) (lf 56628003282983) (lf 56628003282983)) (node (lf 1663051) (lf 1022418280549646358) (lf 1663051) (lf 1663051)) (node (lf 108203214782563847118798886) (lf 8560081966206000955414) (lf 108203214782563847118798886) (lf 108203214782563847118798886)) (lf 3490133))) (node (node (node (lf 1253521) (lf 15033475168) (lf 1253521) (lf 1253521)) (node (lf 3959873587) (lf 837769594302578742) (lf 3959873587) (lf 3959873587)) (node (lf 14430134467) (lf 1044959920871243838) (lf 14430134467) (lf 14430134467)) (node (lf 974931) (lf 8560172045895129923620) (lf 974931) (lf 974931))) (node (node (lf 10403094675) (lf 139647037456504) (lf 10403094675) (lf 10403094675)) (node (lf 94905178124557991190806554) (lf 9298140911126400680014) (lf 94905178124557991190806554) (lf 94905178124557991190806554)) (node (lf 9224362949183415074970) (lf 8559964868217642598414) (lf 9224362949183415074970) (lf 9224362949183415074970)) (lf 115457101795695841518534718)) (node (node (lf 2214813719) (lf 138550948364346) (lf 2214813719) (lf 2214813719)) (node (lf 55531042054213) (lf 1022421578413490188) (lf 55531042054213) (lf 55531042054213)) (node (lf 53332555800609) (lf 7674584206371291693076) (lf 53332555800609) (lf 53332555800609)) (lf 3522863)) (node (node (lf 7046766631) (lf 810742498980167724) (lf 7046766631) (lf 7046766631)) (node (lf 44535388921869) (lf 1022435873004388378) (lf 44535388921869) (lf 44535388921869)) (node (lf 128108541542568) (lf 7969930271034297679894) (lf 128108541542568) (lf 128108541542568)) (lf 3490139)))) (node (node (node (node (lf 1335429) (lf 3457387) (lf 1335429) (lf 1335429)) (node (lf 3959808043) (lf 102262634922030) (lf 3959808043) (lf 3959808043)) (node (lf 8707854109071898132620) (lf 1022425978070679588) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 1958059) (lf 8117360110635189665818) (lf 1958059) (lf 1958059))) (node (node (lf 42334217707533) (lf 117656670355502) (lf 42334217707533) (lf 42334217707533)) (node (lf 103916265447589) (lf 8486529194683838267446) (lf 103916265447589) (lf 103916265447589)) (node (lf 103367511432038939215151126) (lf 1044959922616074328) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 7852564565) (lf 8560262124484747264048) (lf 7852564565) (lf 7852564565))) (node (node (lf 98966046916740) (lf 13690830894) (lf 98966046916740) (lf 98966046916740)) (node (lf 139100906021037) (lf 126451891093588) (lf 139100906021037) (lf 139100906021037)) (node (lf 138553499295948) (lf 8560009904213916385294) (lf 138553499295948) (lf 138553499295948)) (lf 3547567)) (node (node (lf 10551960982613441822734) (lf 139651802185806) (lf 10551960982613441822734) (lf 10551960982613441822734)) (node (lf 127008023109831) (lf 936826794463068174) (lf 127008023109831) (lf 127008023109831)) (node (lf 1013431976714764448) (lf 7231817313704694988822) (lf 1013431976714764448) (lf 1013431976714764448)) (lf 3473723))) (node (node (node (lf 1155205) (lf 3375485) (lf 1155205) (lf 1155205)) (node (lf 103915728511141) (lf 119854821228590) (lf 103915728511141) (lf 103915728511141)) (node (lf 8781650092566125297862) (lf 1022420481317765168) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 15906676941) (lf 8560226083593100328986) (lf 15906676941) (lf 15906676941))) (node (node (lf 1187857) (lf 1135009369605242938) (lf 1187857) (lf 1187857)) (node (lf 93696104730989123407855638) (lf 1135009369001230394) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 66526963769429) (lf 7010510422517748121612) (lf 66526963769429) (lf 66526963769429)) (node (lf 8121131097) (lf 8117450201319434911804) (lf 8121131097) (lf 8121131097))) (node (node (lf 5972893719) (lf 117659824472116) (lf 5972893719) (lf 5972893719)) (node (lf 8523341871) (lf 8486511200076538052698) (lf 8523341871) (lf 8523341871)) (node (lf 8523604055) (lf 8560117990604973473806) (lf 8523604055) (lf 8523604055)) (lf 3277077)) (node (node (lf 88253503491431971867082756) (lf 123159932829786) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 99135754527527676485877828) (lf 1022424877485293588) (lf 99135754527527676485877828) (lf 99135754527527676485877828)) (node (lf 107598678076773038304280644) (lf 8560009908611962896406) (lf 107598678076773038304280644) (lf 107598678076773038304280644)) (lf 3375433))) (node (node (node (lf 335897) (lf 12080021511) (lf 335897) (lf 335897)) (node (lf 91277957943850287122137102) (lf 98964100251700) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (node (lf 123709085556881) (lf 1044959920468590648) (lf 123709085556881) (lf 123709085556881)) (node (lf 17114718439) (lf 8117540257918819696672) (lf 17114718439) (lf 17114718439))) (node (node (lf 11879456909) (lf 1008926172224684122) (lf 11879456909) (lf 11879456909)) (node (lf 12416639157) (lf 1026932873280389196) (lf 12416639157) (lf 12416639157)) (node (lf 51133398278171) (lf 5903633721598635327502) (lf 51133398278171) (lf 51133398278171)) (node (lf 8389566525) (lf 8560289168072744091736) (lf 8389566525) (lf 8389566525))) (node (node (lf 14564139161) (lf 126456051843126) (lf 14564139161) (lf 14564139161)) (node (lf 104466222612640) (lf 1144052852273938552) (lf 104466222612640) (lf 104466222612640)) (node (lf 1843297) (lf 8191345238716696985614) (lf 1843297) (lf 1843297)) (lf 3162407)) (node (node (lf 88859811120682653817520134) (lf 138553901154406) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 6107521091) (lf 1022435872735952918) (lf 6107521091) (lf 6107521091)) (node (lf 1071984270166999206) (lf 8117396137233185439766) (lf 1071984270166999206) (lf 1071984270166999206)) (lf 3490135))) (node (node (node (lf 1646745) (lf 15301927012) (lf 1646745) (lf 1646745)) (node (lf 12148170899) (lf 918834387595395126) (lf 12148170899) (lf 12148170899)) (node (lf 981902380672499858) (lf 1022438074846249028) (lf 981902380672499858) (lf 981902380672499858)) (node (lf 811059) (lf 7010591501604692099110) (lf 811059) (lf 811059))) (node (node (lf 12013723795) (lf 98967589650476) (lf 12013723795) (lf 12013723795)) (node (lf 102816351084699) (lf 9298194954321929224270) (lf 102816351084699) (lf 102816351084699)) (node (lf 53332555817037) (lf 7010456380421731205134) (lf 53332555817037) (lf 53332555817037)) (lf 140204511576254)) (node (node (lf 2214780943) (lf 117661435084876) (lf 2214780943) (lf 2214780943)) (node (lf 97926681115941660810297348) (lf 1022435872064864268) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 6510288977) (lf 8560081965106489327636) (lf 6510288977) (lf 6510288977)) (lf 3375413)) (node (node (lf 3825606697) (lf 9371783753541599313964) (lf 3825606697) (lf 3825606697)) (node (lf 51132458639373) (lf 1022408385615937568) (lf 51132458639373) (lf 51132458639373)) (node (lf 128108407095464) (lf 8191327228716233981974) (lf 128108407095464) (lf 128108407095464)) (lf 3375461))))) (node (node (node (node (node (lf 90119) (lf 3539301) (lf 90119) (lf 90119)) (node (lf 12416524455) (lf 8265105209906579554348) (lf 12416524455) (lf 12416524455)) (node (lf 112713566560397) (lf 1022425977802244128) (lf 112713566560397) (lf 112713566560397)) (node (lf 811083) (lf 6493974574551758274586) (lf 811083) (lf 811083))) (node (node (lf 1812045835) (lf 16912539772) (lf 1812045835) (lf 1812045835)) (node (lf 1482805) (lf 1035927976699134006) (lf 1482805) (lf 1482805)) (node (lf 48933972254741) (lf 1022435875957178438) (lf 48933972254741) (lf 48933972254741)) (node (lf 1859795) (lf 7674701309857208188966) (lf 1859795) (lf 1859795))) (node (node (lf 1220629) (lf 11543412780) (lf 1220629) (lf 1220629)) (node (lf 9224227823600260169882) (lf 117655797940308) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 53332555767885) (lf 8191048001141289992206) (lf 53332555767885) (lf 53332555767885)) (lf 1040505)) (node (node (lf 6375858209) (lf 13691191372) (lf 6375858209) (lf 6375858209)) (node (lf 1026930679425286276) (lf 675618016075104270) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 123710025212113) (lf 7674692292762348781588) (lf 123710025212113) (lf 123710025212113)) (lf 3424567))) (node (node (node (lf 1204363) (lf 3391859) (lf 1204363) (lf 1204363)) (node (lf 12550758539) (lf 1035941170838618158) (lf 12550758539) (lf 12550758539)) (node (lf 44535523106831) (lf 1022413883576811558) (lf 44535523106831) (lf 44535523106831)) (node (lf 1663147) (lf 8191183115727181119514) (lf 1663147) (lf 1663147))) (node (node (lf 774698310208405636) (lf 138547391594542) (lf 774698310208405636) (lf 774698310208405636)) (node (lf 828761849185206420) (lf 9371981917422762115126) (lf 828761849185206420) (lf 828761849185206420)) (node (lf 122609976631447) (lf 5682236762817187397644) (lf 122609976631447) (lf 122609976631447)) (node (lf 8121147479) (lf 7969840217733447778360) (lf 8121147479) (lf 8121147479))) (node (node (lf 118207768879251) (lf 15033172014) (lf 118207768879251) (lf 118207768879251)) (node (lf 1135011022429913260) (lf 1144052852273938516) (lf 1135011022429913260) (lf 1135011022429913260)) (node (lf 6510338135) (lf 7010510423617259749390) (lf 6510338135) (lf 6510338135)) (lf 3260681)) (node (node (lf 123156108083344) (lf 15435874388) (lf 123156108083344) (lf 123156108083344)) (node (lf 8486466157489704943750) (lf 1022439170734014478) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 827491) (lf 8191048005539336503318) (lf 827491) (lf 827491)) (lf 3547567))) (node (node (node (lf 188423) (lf 3539325) (lf 188423) (lf 188423)) (node (lf 103915460010125) (lf 1144039658134208558) (lf 103915460010125) (lf 103915460010125)) (node (lf 8781650092016033906830) (lf 1022438073504071728) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 1957999) (lf 8191147090228696973344) (lf 1957999) (lf 1957999))) (node (node (lf 2214731789) (lf 1035940073407561804) (lf 2214731789) (lf 2214731789)) (node (lf 855785096552530086) (lf 963882476215369804) (lf 855785096552530086) (lf 855785096552530086)) (node (lf 103972048137830297449857048) (lf 7010591487311040937996) (lf 103972048137830297449857048) (lf 103972048137830297449857048)) (node (lf 113643491687329514818043960) (lf 8560262132181328658494) (lf 113643491687329514818043960) (lf 113643491687329514818043960))) (node (node (lf 5972959257) (lf 12080578612) (lf 5972959257) (lf 5972959257)) (node (lf 139650796044470) (lf 1135026961187274842) (lf 139650796044470) (lf 139650796044470)) (node (lf 123710025162959) (lf 7969849201842958352398) (lf 123710025162959) (lf 123710025162959)) (lf 3326231)) (node (node (lf 99517413531813) (lf 139652607492186) (lf 99517413531813) (lf 99517413531813)) (node (lf 14027399365) (lf 1022439171136667668) (lf 14027399365) (lf 14027399365)) (node (lf 1062977070778040484) (lf 8117315072439892623382) (lf 1062977070778040484) (lf 1062977070778040484)) (lf 3457359))) (node (node (node (lf 1253511) (lf 12483354682) (lf 1253511) (lf 1253511)) (node (lf 11879686313) (lf 9371927873127721943092) (lf 11879686313) (lf 11879686313)) (node (lf 1008921229322158224) (lf 1022438074309378108) (lf 1008921229322158224) (lf 1008921229322158224)) (node (lf 860209) (lf 6789194542823244169252) (lf 860209) (lf 860209))) (node (node (lf 1204243) (lf 125353386246244) (lf 1204243) (lf 1204243)) (node (lf 833265998702641304) (lf 1135020364117213262) (lf 833265998702641304) (lf 833265998702641304)) (node (lf 104576584816600607743361050) (lf 7010438366023221690382) (lf 104576584816600607743361050) (lf 104576584816600607743361050)) (lf 139105000063164)) (node (node (lf 120409073868947) (lf 113262180548666) (lf 120409073868947) (lf 120409073868947)) (node (lf 97322144410151951708749891) (lf 1022401787203895308) (lf 97322144410151951708749891) (lf 97322144410151951708749891)) (node (lf 6510338137) (lf 6789077440436839301140) (lf 6510338137) (lf 6510338137)) (lf 3375405)) (node (node (lf 8486322021408760414342) (lf 837764092583591980) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 13758980235) (lf 1022407285701640218) (lf 13758980235) (lf 13758980235)) (node (lf 57731273498697) (lf 8191201127926667378710) (lf 57731273498697) (lf 57731273498697)) (lf 3277145)))) (node (node (node (node (lf 286731) (lf 3457383) (lf 286731) (lf 286731)) (node (lf 15637749925) (lf 1144008871808794668) (lf 15637749925) (lf 15637749925)) (node (lf 130306155323533) (lf 1022439171941974048) (lf 130306155323533) (lf 130306155323533)) (node (lf 1958125) (lf 7674566195271317061658) (lf 1958125) (lf 1958125))) (node (node (lf 11476770955) (lf 810742494416699399) (lf 11476770955) (lf 11476770955)) (node (lf 33538930286613) (lf 963870383869182006) (lf 33538930286613) (lf 33538930286613)) (node (lf 1761367) (lf 1022435876628267088) (lf 1761367) (lf 1761367)) (node (lf 8389599349) (lf 8560172046994641551398) (lf 8389599349) (lf 8389599349))) (node (node (lf 10182981044251920580612) (lf 125355869110316) (lf 10182981044251920580612) (lf 10182981044251920580612)) (node (lf 68723570860077) (lf 119854821228628) (lf 68723570860077) (lf 68723570860077)) (node (lf 123709890977997) (lf 6936696425724523053070) (lf 123709890977997) (lf 123709890977997)) (lf 1024097)) (node (node (lf 4228079631) (lf 117661569302606) (lf 4228079631) (lf 4228079631)) (node (lf 56629748359235) (lf 1022407284896333838) (lf 56629748359235) (lf 56629748359235)) (node (lf 123710025113761) (lf 8560145015501272629268) (lf 123710025113761) (lf 123710025113761)) (lf 3211577))) (node (node (node (lf 1597587) (lf 3539315) (lf 1597587) (lf 1597587)) (node (lf 26941055082509) (lf 123151745450030) (lf 26941055082509) (lf 26941055082509)) (node (lf 100949364644900102929465358) (lf 1022424878693253158) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 893005) (lf 8191201130125690634266) (lf 893005) (lf 893005))) (node (node (lf 1171471) (lf 1135006071070359604) (lf 1171471) (lf 1171471)) (node (lf 34638441930791) (lf 9371864826031473524794) (lf 34638441930791) (lf 34638441930791)) (node (lf 972895731106496662) (lf 7674521151578461880332) (lf 972895731106496662) (lf 972895731106496662)) (node (lf 8523800631) (lf 8117423177522647384120) (lf 8523800631) (lf 8523800631))) (node (node (lf 963853893275631750) (lf 16912449582) (lf 963853893275631750) (lf 963853893275631750)) (node (lf 69823216705591) (lf 9371954913417183887446) (lf 69823216705591) (lf 69823216705591)) (node (lf 69825364451415) (lf 8560036925811680657422) (lf 69825364451415) (lf 69825364451415)) (lf 3244301)) (node (node (lf 12013838499) (lf 119861129461846) (lf 12013838499) (lf 12013838499)) (node (lf 7047028807) (lf 1022405086275698708) (lf 7047028807) (lf 7047028807)) (node (lf 1876195) (lf 6936696430122569564182) (lf 1876195) (lf 1876195)) (lf 3293509))) (node (node (node (lf 1237127) (lf 3473791) (lf 1237127) (lf 1237127)) (node (lf 8707709974640019669132) (lf 139646433427502) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 6510223439) (lf 1022421581366280248) (lf 6510223439) (lf 6510223439)) (node (lf 909359) (lf 7674701306558673305632) (lf 909359) (lf 909359))) (node (node (lf 5436088337) (lf 126452897726548) (lf 5436088337) (lf 5436088337)) (node (lf 855784546461073558) (lf 8486466156383682871372) (lf 855784546461073558) (lf 855784546461073558)) (node (lf 1008925627905540248) (lf 5682263785514463297550) (lf 1008925627905540248) (lf 1008925627905540248)) (node (lf 1007675) (lf 7969930297422576746566) (lf 1007675) (lf 1007675))) (node (node (lf 12416393367) (lf 112162400469046) (lf 12416393367) (lf 12416393367)) (node (lf 12819308721) (lf 1035953266674679908) (lf 12819308721) (lf 12819308721)) (node (lf 140202699612375) (lf 8191237152325639897102) (lf 140202699612375) (lf 140202699612375)) (lf 3211553)) (node (node (lf 8412526037914533249156) (lf 138553498501216) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 15638077641) (lf 1022407285433204758) (lf 15638077641) (lf 15638077641)) (node (lf 65427989127207) (lf 7969786155846221561878) (lf 65427989127207) (lf 65427989127207)) (lf 3375445))) (node (node (node (lf 1253509) (lf 1089620) (lf 1253509) (lf 1253509)) (node (lf 3691421747) (lf 1135006070466347060) (lf 3691421747) (lf 3691421747)) (node (lf 6107603027) (lf 1022431477373730878) (lf 6107603027) (lf 6107603027)) (node (lf 958563) (lf 8560118002699601379364) (lf 958563) (lf 958563))) (node (node (lf 5570207763) (lf 1144040758250029158) (lf 5570207763) (lf 5570207763)) (node (lf 94905178124558541550665754) (lf 9298122896727891165262) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 9224371956933029675210) (lf 7969669057857863204878) (lf 9224371956933029675210) (lf 9224371956933029675210)) (lf 8523800671)) (node (node (lf 119859250946194) (lf 123157785346106) (lf 119859250946194) (lf 119859250946194)) (node (lf 14161600707) (lf 1022413881831981068) (lf 14161600707) (lf 14161600707)) (node (lf 6510338081) (lf 6789122476433113088020) (lf 6510338081) (lf 6510338081)) (lf 3440943)) (node (node (lf 2751782949) (lf 6862999537914772619308) (lf 2751782949) (lf 2751782949)) (node (lf 14698504387) (lf 1022424877887946778) (lf 14698504387) (lf 14698504387)) (node (lf 66527500738633) (lf 8560145016600784257046) (lf 66527500738633) (lf 66527500738633)) (lf 3391835)))) (node (node (node (node (lf 77978150488493595035746308) (lf 3359083) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 1400875) (lf 100063611633710) (lf 1400875) (lf 1400875)) (node (lf 8707854109071898132676) (lf 1022420480512458788) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 1958115) (lf 8560009910810986151962) (lf 1958115) (lf 1958115))) (node (node (lf 13624270987) (lf 102263507337262) (lf 13624270987) (lf 13624270987)) (node (lf 93091568025198314593337380) (lf 8486511180285328752694) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 48934106488855) (lf 1044959922079203408) (lf 48934106488855) (lf 48934106488855)) (node (lf 8389566565) (lf 8560172052492199690288) (lf 8389566565) (lf 8389566565))) (node (node (lf 810731505810817156) (lf 12080021550) (lf 810731505810817156) (lf 810731505810817156)) (node (lf 12685107373) (lf 1144037459110920276) (lf 12685107373) (lf 12685107373)) (node (lf 123160135155916) (lf 7969714093854136991758) (lf 123160135155916) (lf 123160135155916)) (lf 3227907)) (node (node (lf 10551960982613844508694) (lf 126457662455886) (lf 10551960982613844508694) (lf 10551960982613844508694)) (node (lf 98531217785703672605851654) (lf 1022420479036063758) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 123709622460577) (lf 6493947550754970746902) (lf 123709622460577) (lf 123709622460577)) (lf 3359035))) (node (node (node (lf 172037) (lf 3449251) (lf 172037) (lf 172037)) (node (lf 90673421238057828838834188) (lf 117655797940270) (lf 90673421238057828838834188) (lf 90673421238057828838834188)) (node (lf 114912858267791) (lf 1022438072832983078) (lf 114912858267791) (lf 114912858267791)) (node (lf 7315693613) (lf 8191246166121964421146) (lf 7315693613) (lf 7315693613))) (node (node (lf 927820697673220230) (lf 1144014369970962486) (lf 927820697673220230) (lf 927820697673220230)) (node (lf 34638307581975) (lf 9298122885732774887482) (lf 34638307581975) (lf 34638307581975)) (node (lf 53332287348821) (lf 6493974566855176880140) (lf 53332287348821) (lf 53332287348821)) (node (lf 8121147481) (lf 8560289150480558047288) (lf 8121147481) (lf 8121147481))) (node (node (lf 1677910037) (lf 112162266251316) (lf 1677910037) (lf 1677910037)) (node (lf 4228309039) (lf 9298194958719975735382) (lf 4228309039) (lf 4228309039)) (node (lf 8523604059) (lf 7010591488410552565774) (lf 8523604059) (lf 8523604059)) (lf 3178773)) (node (node (lf 55528357404707) (lf 14362280022) (lf 55528357404707) (lf 55528357404707)) (node (lf 5973352521) (lf 1022418280415428628) (lf 5973352521) (lf 5973352521)) (node (lf 1876069) (lf 7969714098252183502870) (lf 1876069) (lf 1876069)) (lf 3227975))) (node (node (node (lf 204817) (lf 1089582) (lf 204817) (lf 204817)) (node (lf 34637770711055) (lf 8264979113515059462196) (lf 34637770711055) (lf 34637770711055)) (node (lf 123709085573321) (lf 972878681226281016) (lf 123709085573321) (lf 123709085573321)) (node (lf 8523735119) (lf 8117504229121800667168) (lf 8523735119) (lf 8523735119))) (node (node (lf 11879456911) (lf 1026938371845161046) (lf 11879456911) (lf 11879456911)) (node (lf 94300641405253634983526424) (lf 9298140910026889052236) (lf 94300641405253634983526424) (lf 94300641405253634983526424)) (node (lf 123159866572952) (lf 8191020979543525720078) (lf 123159866572952) (lf 123159866572952)) (node (lf 2056379) (lf 8560289163674697580624) (lf 2056379) (lf 2056379))) (node (node (lf 14563877013) (lf 119858981978166) (lf 14563877013) (lf 14563877013)) (node (lf 12685090977) (lf 1144039658134372452) (lf 12685090977) (lf 12685090977)) (node (lf 1144037465621479638) (lf 8191291195521168441358) (lf 1144037465621479638) (lf 1144037465621479638)) (lf 3195173)) (node (node (lf 56628540203047) (lf 138553766936676) (lf 56628540203047) (lf 56628540203047)) (node (lf 5302231115) (lf 1022424877619511318) (lf 5302231115) (lf 5302231115)) (node (lf 108203214782563297027211302) (lf 6936804516513626652694) (lf 108203214782563297027211302) (lf 108203214782563297027211302)) (lf 3408215))) (node (node (node (lf 1384593) (lf 15033171975) (lf 1384593) (lf 1384593)) (node (lf 12282405043) (lf 9297996782744185028662) (lf 12282405043) (lf 12282405043)) (node (lf 14430134419) (lf 1022425980218163268) (lf 14430134419) (lf 14430134419)) (node (lf 974899) (lf 6789194543922755797030) (lf 974899) (lf 974899))) (node (node (lf 12013707411) (lf 1144052852743716988) (lf 12013707411) (lf 12013707411)) (node (lf 105016045559963) (lf 9371927887421373104206) (lf 105016045559963) (lf 105016045559963)) (node (lf 9224371956382669815962) (lf 5903651735997144842254) (lf 9224371956382669815962) (lf 9224371956382669815962)) (lf 140203773386943)) (node (node (lf 2214813711) (lf 139650460008506) (lf 2214813711) (lf 2214813711)) (node (lf 55531042086981) (lf 1022424876948422668) (lf 55531042086981) (lf 55531042086981)) (node (lf 6510321745) (lf 6789149498030877360148) (lf 6510321745) (lf 6510321745)) (lf 3244337)) (node (node (lf 3288670245) (lf 9371756731943835041836) (lf 3288670245) (lf 3288670245)) (node (lf 51132727140421) (lf 1022438072027676698) (lf 51132727140421) (lf 51132727140421)) (node (lf 1049465172316979368) (lf 8117504223624242528278) (lf 1049465172316979368) (lf 1049465172316979368)) (lf 3539291)))) (node (node (node (node (lf 1597573) (lf 3539307) (lf 1597573) (lf 1597573)) (node (lf 90067113590792198824411146) (lf 1135009369000722478) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 8707854107422429315212) (lf 1022431475628900388) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 1859787) (lf 8191147086930162090010) (lf 1859787) (lf 1859787))) (node (node (lf 9887652990688889487364) (lf 119855693643822) (lf 9887652990688889487364) (lf 9887652990688889487364)) (node (lf 103916265447573) (lf 1026920778652483638) (lf 103916265447573) (lf 103916265447573)) (node (lf 103367511432038389123694614) (lf 1022439175968505948) (lf 103367511432038389123694614) (lf 103367511432038389123694614)) (node (lf 7852564533) (lf 8560280138883256778800) (lf 7852564533) (lf 7852564533))) (node (node (lf 98966248267908) (lf 13825065006) (lf 98966248267908) (lf 98966248267908)) (node (lf 12685058221) (lf 1135033558256894036) (lf 12685058221) (lf 12685058221)) (node (lf 1826911) (lf 7010501416418004992014) (lf 1826911) (lf 1826911)) (lf 3383707)) (node (node (lf 1318945) (lf 14362001492) (lf 1318945) (lf 1318945)) (node (lf 7896134315035445444742) (lf 1022431474152505358) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 1013431976714698912) (lf 7305604289999667413014) (lf 1013431976714698912) (lf 1013431976714698912)) (lf 3506491))) (node (node (node (lf 1220741) (lf 3391869) (lf 1220741) (lf 1220741)) (node (lf 97318390243469) (lf 1135026961187029038) (lf 97318390243469) (lf 97318390243469)) (node (lf 8191291231262545068174) (lf 1022424879364341808) (lf 8191291231262545068174) (lf 8191291231262545068174)) (node (lf 15906676909) (lf 8191327230915257237530) (lf 15906676909) (lf 15906676909))) (node (node (lf 1140973581) (lf 927853682350473292) (lf 1140973581) (lf 1140973581)) (node (lf 93696104730988573316399126) (lf 1144016568390189114) (lf 93696104730988573316399126) (lf 93696104730988573316399126)) (node (lf 66526963769417) (lf 7231916387398939181068) (lf 66526963769417) (lf 66526963769417)) (node (lf 8121032793) (lf 8117540273311982485564) (lf 8121032793) (lf 8121032793))) (node (node (lf 2214797333) (lf 119858847760436) (lf 2214797333) (lf 2214797333)) (node (lf 12819325111) (lf 9298167939321234718810) (lf 12819325111) (lf 12819325111)) (node (lf 8523604047) (lf 7010609502809062080526) (lf 8523604047) (lf 8523604047)) (lf 3293461)) (node (node (lf 88255274378863047984037892) (lf 125358956118106) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 13490512069) (lf 1022425976996937748) (lf 13490512069) (lf 13490512069)) (node (lf 107598678076773038304280612) (lf 7010501420816051503126) (lf 107598678076773038304280612) (lf 107598678076773038304280612)) (lf 3375437))) (node (node (node (lf 598041) (lf 12080701492) (lf 598041) (lf 598041)) (node (lf 91277957943849737030778894) (lf 1135006070466052148) (lf 91277957943849737030778894) (lf 91277957943849737030778894)) (node (lf 1008921229322191048) (lf 1022421581634715708) (lf 1008921229322191048) (lf 1008921229322191048)) (node (lf 16040911055) (lf 8191327234213792120864) (lf 16040911055) (lf 16040911055))) (node (node (lf 14026940557) (lf 1026940570734198874) (lf 14026940557) (lf 14026940557)) (node (lf 12416639145) (lf 1035940072535146572) (lf 12416639145) (lf 12416639145)) (node (lf 52232909840411) (lf 6051207674188580175886) (lf 52232909840411) (lf 52232909840411)) (lf 8389369917)) (node (node (lf 1269787) (lf 12214796342) (lf 1269787) (lf 1269787)) (node (lf 104466222547104) (lf 124807724097604) (lf 104466222547104) (lf 104466222547104)) (node (lf 53332690051161) (lf 8560289127390813863950) (lf 53332690051161) (lf 53332690051161)) (lf 3211559)) (node (node (lf 88859811120685952419553286) (lf 139653412798566) (lf 88859811120685952419553286) (lf 88859811120685952419553286)) (node (lf 6107521035) (lf 1022438071759241238) (lf 6107521035) (lf 6107521035)) (node (lf 1071983720075411622) (lf 8191183113528157863958) (lf 1071983720075411622) (lf 1071983720075411622)) (lf 3539287))) (node (node (node (lf 1646761) (lf 15436128358) (lf 1646761) (lf 1646761)) (node (lf 12550856883) (lf 8265069186607118663734) (lf 12550856883) (lf 12550856883)) (node (lf 48933972369429) (lf 1022439174357893188) (lf 48933972369429) (lf 48933972369429)) (node (lf 679987) (lf 7674674288259443916838) (lf 679987) (lf 679987))) (node (node (lf 14161207443) (lf 100067101294636) (lf 14161207443) (lf 14161207443)) (node (lf 9224227824150620029098) (lf 1135020364117508174) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 68725987057755) (lf 7231817309306648477710) (lf 68725987057755) (lf 68725987057755)) (lf 1148555359906676926)) (node (node (lf 4228128791) (lf 119860458373196) (lf 4228128791) (lf 4228128791)) (node (lf 112713432342723) (lf 1022438071088152588) (lf 112713432342723) (lf 112713432342723)) (node (lf 53332287299617) (lf 7010591491709087449108) (lf 53332287299617) (lf 53332287299617)) (lf 3424565)) (node (node (lf 7046832169) (lf 918828890037256236) (lf 7046832169) (lf 7046832169)) (node (lf 59928551661581) (lf 1022413883174158368) (lf 59928551661581) (lf 59928551661581)) (node (lf 893003) (lf 8560262110191096102934) (lf 893003) (lf 893003)) (lf 3391845))))) (node (node (node (node (node (lf 155655) (lf 3359079) (lf 155655) (lf 155655)) (node (lf 15637749927) (lf 9371927868729675431980) (lf 15637749927) (lf 15637749927)) (node (lf 121510062301381) (lf 1022431475360464928) (lf 121510062301381) (lf 121510062301381)) (node (lf 811051) (lf 6936696432321592819738) (lf 811051) (lf 811051))) (node (node (lf 2885787659) (lf 17046741118) (lf 2885787659) (lf 2885787659)) (node (lf 33538661834773) (lf 100063611879478) (lf 33538661834773) (lf 33538661834773)) (node (lf 51132995510293) (lf 1022438074980466758) (lf 51132995510293) (lf 51132995510293)) (node (lf 1859763) (lf 7969849215037097885734) (lf 1859763) (lf 1859763))) (node (node (lf 46732801122323) (lf 117659287601196) (lf 46732801122323) (lf 46732801122323)) (node (lf 1548349) (lf 1135024762163740756) (lf 1548349) (lf 1548349)) (node (lf 68725987057749) (lf 6125039686479826386958) (lf 68725987057749) (lf 68725987057749)) (lf 8523817057)) (node (node (lf 1812127759) (lf 138552156323916) (lf 1812127759) (lf 1812127759)) (node (lf 1026932878448541828) (lf 1022399588314824718) (lf 1026932878448541828) (lf 1026932878448541828)) (node (lf 123710025212065) (lf 7969840197942238478356) (lf 123710025212065) (lf 123710025212065)) (lf 3473719))) (node (node (node (lf 1335435) (lf 3424627) (lf 1335435) (lf 1335435)) (node (lf 1417261) (lf 113257751363630) (lf 1417261) (lf 1417261)) (node (lf 52232238784527) (lf 1022418281623388198) (lf 52232238784527) (lf 52232238784527)) (node (lf 9224444023323630321834) (lf 8560117997202043240474) (lf 9224444023323630321834) (lf 9224444023323630321834))) (node (node (lf 918813498284261508) (lf 139647037456430) (lf 918813498284261508) (lf 918813498284261508)) (node (lf 846776247694688404) (lf 1135007169977974838) (lf 846776247694688404) (lf 846776247694688404)) (node (lf 122609976533143) (lf 5903597691702104670220) (lf 122609976533143) (lf 122609976533143)) (node (lf 8121147447) (lf 8560136028093227171896) (lf 8121147447) (lf 8121147447))) (node (node (lf 118209782161559) (lf 15301640238) (lf 118209782161559) (lf 118209782161559)) (node (lf 1564735) (lf 8265123247394833252438) (lf 1564735) (lf 1564735)) (node (lf 6510338127) (lf 7305658328797149446158) (lf 6510338127) (lf 6510338127)) (lf 3326217)) (node (node (lf 2617548835) (lf 983124) (lf 2617548835) (lf 2617548835)) (node (lf 1646665) (lf 1044959917650018318) (lf 1646665) (lf 1646665)) (node (lf 843875) (lf 8559982887014198624278) (lf 843875) (lf 843875)) (lf 3359043))) (node (node (node (lf 319495) (lf 3383707) (lf 319495) (lf 319495)) (node (lf 8707709976289488486564) (lf 126451891093550) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 1712209) (lf 1022439173015715888) (lf 1712209) (lf 1712209)) (node (lf 909415) (lf 8560081971703559094304) (lf 909415) (lf 909415))) (node (node (lf 3288473613) (lf 1144026463994478597) (lf 3288473613) (lf 3288473613)) (node (lf 855785096552530070) (lf 981896874993287244) (lf 855785096552530070) (lf 855785096552530070)) (node (lf 123709622509769) (lf 8560172032700990390284) (lf 123709622509769) (lf 123709622509769)) (node (lf 1024123) (lf 8191291225207982391364) (lf 1024123) (lf 1024123))) (node (node (lf 5973155865) (lf 138550545711156) (lf 5973155865) (lf 5973155865)) (node (lf 12819341497) (lf 8486529217773582450784) (lf 12819341497) (lf 12819341497)) (node (lf 140202833862871) (lf 8117423154432903200782) (lf 140202833862871) (lf 140202833862871)) (lf 3408159)) (node (node (lf 125906229502117) (lf 125359358771296) (lf 125906229502117) (lf 125906229502117)) (node (lf 14564270277) (lf 1044959918052671508) (lf 14564270277) (lf 14564270277)) (node (lf 8707908163813707907236) (lf 6789194535126662774806) (lf 8707908163813707907236) (lf 8707908163813707907236)) (lf 3490127))) (node (node (node (lf 1384583) (lf 13691297868) (lf 1384583) (lf 1384583)) (node (lf 11879686289) (lf 9371954894725486215220) (lf 11879686289) (lf 11879686289)) (node (lf 1008921229187940496) (lf 1022439173821022268) (lf 1008921229187940496) (lf 1008921229187940496)) (node (lf 7047094321) (lf 8560081973902582349860) (lf 7047094321) (lf 7047094321))) (node (node (lf 1543675923) (lf 126452763656294) (lf 1543675923) (lf 1543675923)) (node (lf 1531963) (lf 8412679181188222074958) (lf 1531963) (lf 1531963)) (node (lf 104576584825607806998102042) (lf 7231799294908138962958) (lf 104576584825607806998102042) (lf 104576584825607806998102042)) (lf 139104999932092)) (node (node (lf 120409073868939) (lf 12482936890) (lf 120409073868939) (lf 120409073868939)) (node (lf 13356277955) (lf 1022405085738827788) (lf 13356277955) (lf 13356277955)) (node (lf 53332690018337) (lf 7010438369321756573716) (lf 53332690018337) (lf 53332690018337)) (lf 3440941)) (node (node (lf 1035927981128999046) (lf 94566053429292) (lf 1035927981128999046) (lf 1035927981128999046)) (node (lf 13893198019) (lf 1022408385213284378) (lf 13893198019) (lf 13893198019)) (node (lf 8121032807) (lf 7674701301061115166742) (lf 8121032807) (lf 8121032807)) (lf 3293529)))) (node (node (node (node (lf 548875) (lf 3506535) (lf 548875) (lf 548875)) (node (lf 12416589993) (lf 9372080991117006307372) (lf 12416589993) (lf 12416589993)) (node (lf 121509793800333) (lf 1044959918857977888) (lf 121509793800333) (lf 121509793800333)) (node (lf 1941731) (lf 7969714100451206758426) (lf 1941731) (lf 1941731))) (node (node (lf 13624254603) (lf 94566926450732) (lf 13624254603) (lf 13624254603)) (node (lf 31339638464533) (lf 9298122883533751631926) (lf 31339638464533) (lf 31339638464533)) (node (lf 52232775721031) (lf 1022438075651555408) (lf 52232775721031) (lf 52232775721031)) (node (lf 8121131109) (lf 8560118009296671146032) (lf 8121131109) (lf 8121131109))) (node (node (lf 83418980840614172431630340) (lf 11543707692) (lf 83418980840614172431630340) (lf 83418980840614172431630340)) (node (lf 68723570810925) (lf 1135026961187029076) (lf 68723570810925) (lf 68723570810925)) (node (lf 139103322218715) (lf 7010483402019495477262) (lf 139103322218715) (lf 139103322218715)) (lf 991329)) (node (node (lf 6375563279) (lf 119860592590926) (lf 6375563279) (lf 6375563279)) (node (lf 56630687899719) (lf 1022408384407977998) (lf 56630687899719) (lf 56630687899719)) (node (lf 123709890961617) (lf 8560172037099036901396) (lf 123709890961617) (lf 123709890961617)) (lf 3227961))) (node (node (node (lf 1597603) (lf 3252619) (lf 1597603) (lf 1597603)) (node (lf 33538393350157) (lf 8053751854) (lf 33538393350157) (lf 33538393350157)) (node (lf 100949364644900102929432590) (lf 1022425978204897318) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 892973) (lf 7969849208440028119066) (lf 892973) (lf 892973))) (node (node (lf 3154255887) (lf 1008906381015384118) (lf 3154255887) (lf 3154255887)) (node (lf 34638441930775) (lf 927843785873408058) (lf 34638441930775) (lf 34638441930775)) (node (lf 999917878962077846) (lf 8191029985643268849676) (lf 999917878962077846) (lf 999917878962077846)) (node (lf 7986798679) (lf 8560145035292481929272) (lf 7986798679) (lf 7986798679))) (node (node (lf 963870386017198214) (lf 17046683694) (lf 963870386017198214) (lf 963870386017198214)) (node (lf 4228341807) (lf 8486529212276024311894) (lf 4228341807) (lf 4228341807)) (node (lf 6376087639) (lf 7674638246268285353998) (lf 6376087639) (lf 6376087639)) (lf 3260685)) (node (node (lf 11476983971) (lf 123159664394326) (lf 11476983971) (lf 11476983971)) (node (lf 5436416069) (lf 1022407285298987028) (lf 5436416069) (lf 5436416069)) (node (lf 1892579) (lf 7010483406417541988374) (lf 1892579) (lf 1892579)) (lf 3342661))) (node (node (node (lf 1368199) (lf 3506559) (lf 1368199) (lf 1368199)) (node (lf 34637904994343) (lf 1144052852273938478) (lf 34637904994343) (lf 34637904994343)) (node (lf 6510223437) (lf 1022424879901212728) (lf 6510223437) (lf 6510223437)) (node (lf 8523735143) (lf 7969849211738563002400) (lf 8523735143) (lf 8523735143))) (node (node (lf 5436219409) (lf 138547391594580) (lf 5436219409) (lf 5436219409)) (node (lf 1515577) (lf 963882478497087564) (lf 1515577) (lf 1515577)) (node (lf 123159866687640) (lf 5903624714399380570126) (lf 123159866687640) (lf 123159866687640)) (node (lf 2072827) (lf 8117540284307098763344) (lf 2072827) (lf 2072827))) (node (node (lf 14563877015) (lf 113261912113206) (lf 14563877015) (lf 14563877015)) (node (lf 12819308705) (lf 9298194966416557129828) (lf 12819308705) (lf 12819308705)) (node (lf 140202699612367) (lf 8560172033800502018062) (lf 140202699612367) (lf 140202699612367)) (lf 3244321)) (node (node (lf 8412526040113556504708) (lf 139653010145376) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 15638143177) (lf 1022408384944848918) (lf 15638143177) (lf 15638143177)) (node (lf 57731273252903) (lf 8117360108436166410262) (lf 57731273252903) (lf 57731273252903)) (lf 3424597))) (node (node (node (lf 1384581) (lf 14362386518) (lf 1384581) (lf 1384581)) (node (lf 3959857203) (lf 1144013269855305780) (lf 3959857203) (lf 3959857203)) (node (lf 6107619411) (lf 972881979761164350) (lf 6107619411) (lf 6107619411)) (node (lf 958547) (lf 7010609514903689986084) (lf 958547) (lf 958547))) (node (node (lf 1812127763) (lf 138547391594616) (lf 1812127763) (lf 1812127763)) (node (lf 94905178124558541550600218) (lf 9371909873022863589454) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 9224371956933029675162) (lf 8117243010447808053262) (lf 9224371956933029675162) (lf 9224371956933029675162)) (lf 8523604031)) (node (node (lf 119859250946186) (lf 126456320278586) (lf 119859250946186) (lf 119859250946186)) (node (lf 1613893) (lf 1022418279878557708) (lf 1613893) (lf 1613893)) (node (lf 53332555800657) (lf 7674566191972782178324) (lf 53332555800657) (lf 53332555800657)) (lf 3457327)) (node (node (lf 3288670247) (lf 810742496564248620) (lf 3288670247) (lf 3288670247)) (node (lf 14698504331) (lf 1022425977399590938) (lf 14698504331) (lf 14698504331)) (node (lf 108807751456828358694338600) (lf 7674728322658879438870) (lf 108807751456828358694338600) (lf 108807751456828358694338600)) (lf 3440987)))) (node (node (node (node (lf 1138821) (lf 3391851) (lf 1138821) (lf 1138821)) (node (lf 3154485291) (lf 1135007169977434158) (lf 3154485291) (lf 3154485291)) (node (lf 8117504253868195217548) (lf 1022421580024102948) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 2056431) (lf 7010555466210603302938) (lf 2056431) (lf 2056431))) (node (node (lf 7453250302387237781643) (lf 112159112134702) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 93091568025198314593337364) (lf 9298167919530025418806) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 52232641372183) (lf 1022438076188426328) (lf 52232641372183) (lf 52232641372183)) (node (lf 8389566549) (lf 8117504237917893689392) (lf 8389566549) (lf 8389566549))) (node (node (lf 83572884127876) (lf 12214255662) (lf 83572884127876) (lf 83572884127876)) (node (lf 16980091067) (lf 125352379449428) (lf 16980091067) (lf 16980091067)) (node (lf 138553499295962) (lf 8117288046444081840142) (lf 138553499295962) (lf 138553499295962)) (lf 3416479)) (node (node (lf 10551960982613844508686) (lf 13825409102) (lf 10551960982613844508686) (lf 10551960982613844508686)) (node (lf 98531217821732469624815622) (lf 1022424877082640398) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 1013431976714764496) (lf 6936669408524805292054) (lf 1013431976714764496) (lf 1013431976714764496)) (lf 3391803))) (node (node (node (lf 303109) (lf 3187075) (lf 303109) (lf 303109)) (node (lf 97318390292645) (lf 1135024762163740718) (lf 97318390292645) (lf 97318390292645)) (node (lf 122609573945487) (lf 1044959919260631078) (lf 122609573945487) (lf 122609573945487)) (node (lf 8389500973) (lf 7969930273233320935450) (lf 8389500973) (lf 8389500973))) (node (node (lf 113259362508934) (lf 1008908580038639674) (lf 113259362508934) (lf 113259362508934)) (node (lf 65425170161703) (lf 981886981401952314) (lf 65425170161703) (lf 65425170161703)) (node (lf 66526426882133) (lf 7674566187574735667212) (lf 66526426882133) (lf 66526426882133)) (node (lf 66528440295481) (lf 8560145037491505184828) (lf 66528440295481) (lf 66528440295481))) (node (node (lf 2214797335) (lf 113261777895476) (lf 2214797335) (lf 2214797335)) (node (lf 69823216672815) (lf 1135024762164019286) (lf 69823216672815) (lf 69823216672815)) (node (lf 69825364418639) (lf 7674674275065304383502) (lf 69825364418639) (lf 69825364418639)) (lf 3195157)) (node (node (lf 55528894308389) (lf 138552827412566) (lf 55528894308389) (lf 55528894308389)) (node (lf 7047094345) (lf 1022420479438716948) (lf 7047094345) (lf 7047094345)) (node (lf 59930430971941) (lf 8117288050842128351254) (lf 59930430971941) (lf 59930430971941)) (lf 3293511))) (node (node (node (lf 335889) (lf 1105966) (lf 335889) (lf 335889)) (node (lf 91277957943850287122169894) (lf 9297996781644673400884) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (node (lf 123709085573265) (lf 1022435875017654328) (lf 123709085573265) (lf 123709085573265)) (node (lf 8523735087) (lf 8191291205416773091360) (lf 8523735087) (lf 8523735087))) (node (node (lf 14026940559) (lf 1035945571099918422) (lf 14026940559) (lf 14026940559)) (node (lf 11511308765289750265880) (lf 9298167931624653324364) (lf 11511308765289750265880) (lf 11511308765289750265880)) (node (lf 1794139) (lf 8559955861018387841038) (lf 1794139) (lf 1794139)) (node (lf 2072701) (lf 8191345279398627213400) (lf 2072701) (lf 2072701))) (node (node (lf 12416458905) (lf 123157516910646) (lf 12416458905) (lf 12416458905)) (node (lf 12685025441) (lf 1135033558257041510) (lf 12685025441) (lf 12685025441)) (node (lf 1144037465621479630) (lf 8560226076996030562318) (lf 1144037465621479630) (lf 1144037465621479630)) (lf 3260709)) (node (node (lf 88858040197222780681601030) (lf 139653278580836) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 6107537483) (lf 1022425977131155478) (lf 6107537483) (lf 6107537483)) (node (lf 128108608413863) (lf 7010591492808599076886) (lf 128108608413863) (lf 128108608413863)) (lf 3424599))) (node (node (node (lf 1646737) (lf 15033491552) (lf 1646737) (lf 1646737)) (node (lf 12550840499) (lf 9371783759039157452854) (lf 12550840499) (lf 12550840499)) (node (lf 14698569923) (lf 1022431477776384068) (lf 14698569923) (lf 14698569923)) (node (lf 1007667) (lf 8560081975002093977638) (lf 1007667) (lf 1007667))) (node (node (lf 14161191059) (lf 1144052852877934716) (lf 14161191059) (lf 14161191059)) (node (lf 105015911276699) (lf 8486511193479468286030) (lf 105015911276699) (lf 105015911276699)) (node (lf 1810525) (lf 6493947546356924235790) (lf 1810525) (lf 1810525)) (lf 140204511707358)) (node (node (lf 4228128795) (lf 113263388508236) (lf 4228128795) (lf 4228128795)) (node (lf 97926090784102505085681668) (lf 1022425976460066828) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 53332555735073) (lf 7010510426915794632724) (lf 53332555735073) (lf 53332555735073)) (lf 3260721)) (node (node (lf 3825541157) (lf 819749698234925100) (lf 3825541157) (lf 3825541157)) (node (lf 44535388872717) (lf 1044959918455324698) (lf 44535388872717) (lf 44535388872717)) (node (lf 1049465172316979368) (lf 8191291199919214952470) (lf 1049465172316979368) (lf 1049465172316979368)) (lf 3318163)))) (node (node (node (node (lf 1138823) (lf 3285391) (lf 1138823) (lf 1138823)) (node (lf 11611234467) (lf 1144016568389681198) (lf 11611234467) (lf 11611234467)) (node (lf 8707854109071898083468) (lf 1022435873675477028) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 1859755) (lf 8560081968405024210970) (lf 1859755) (lf 1859755))) (node (node (lf 9887797105876965343236) (lf 123154228576302) (lf 9887797105876965343236) (lf 9887797105876965343236)) (node (lf 101716973625493) (lf 9371972910223507357750) (lf 101716973625493) (lf 101716973625493)) (node (lf 122610110881991) (lf 1044959922884509788) (lf 122610110881991) (lf 122610110881991)) (node (lf 7852433461) (lf 8560289146082511536176) (lf 7852433461) (lf 7852433461))) (node (node (lf 1237015) (lf 688174) (lf 1237015) (lf 1237015)) (node (lf 16980091061) (lf 1144040757645852756) (lf 16980091061) (lf 16980091061)) (node (lf 53332690034775) (lf 7674584203072756809742) (lf 53332690034775) (lf 53332690034775)) (lf 3178761)) (node (node (lf 1297089471455625232) (lf 14630469716) (lf 1297089471455625232) (lf 1297089471455625232)) (node (lf 8486430125394151096454) (lf 936826796073680910) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 1013431976446263456) (lf 7674539171474529533974) (lf 1013431976446263456) (lf 1013431976446263456)) (lf 3522875))) (node (node (node (lf 1351813) (lf 3416479) (lf 1351813) (lf 1351813)) (node (lf 130304007577765) (lf 1144034160575987758) (lf 130304007577765) (lf 130304007577765)) (node (lf 8781587041621250719886) (lf 1022425978875985968) (lf 8781587041621250719886) (lf 8781587041621250719886)) (node (lf 16980484301) (lf 8560289133987883630618) (lf 16980484301) (lf 16980484301))) (node (node (lf 2214731791) (lf 927853682484691020) (lf 2214731791) (lf 2214731791)) (node (lf 105015777091751) (lf 9372080998813587701818) (lf 105015777091751) (lf 105015777091751)) (node (lf 103971162662587912732344344) (lf 7674638245168773726220) (lf 103971162662587912732344344) (lf 103971162662587912732344344)) (node (lf 8121032761) (lf 8560262131081817030716) (lf 8121032761) (lf 8121032761))) (node (node (lf 3825410069) (lf 123157382692916) (lf 3825410069) (lf 3825410069)) (node (lf 17114325179) (lf 9371954915616207143002) (lf 17114325179) (lf 17114325179)) (node (lf 123710025195735) (lf 7674692289463813898254) (lf 123710025195735) (lf 123710025195735)) (lf 3326229)) (node (node (lf 88255274414891845003001860) (lf 126458467762266) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 14027399367) (lf 1022431474555158548) (lf 14027399367) (lf 14027399367)) (node (lf 107598678076771388835266596) (lf 6936723451720333836310) (lf 107598678076771388835266596) (lf 107598678076771388835266596)) (lf 3457357))) (node (node (node (lf 598057) (lf 12214902838) (lf 598057) (lf 598057)) (node (lf 1450033) (lf 1144013269855010868) (lf 1450033) (lf 1450033)) (node (lf 8265082710607389065360) (lf 1022424880169648188) (lf 8265082710607389065360) (lf 8265082710607389065360)) (node (lf 17114718415) (lf 8191345248612301635616) (lf 17114718415) (lf 17114718415))) (node (node (lf 11879587985) (lf 1135026961791287386) (lf 11879587985) (lf 11879587985)) (node (lf 12416639129) (lf 1135019264605880396) (lf 12416639129) (lf 12416639129)) (node (lf 104576584825608357357961290) (lf 6493929531958414721038) (lf 104576584825608357357961290) (lf 104576584825608357357961290)) (lf 114852565098911132447113276)) (node (node (lf 6107389979) (lf 138550679928886) (lf 6107389979) (lf 6107389979)) (node (lf 104465954111648) (lf 1022395190134030348) (lf 104465954111648) (lf 104465954111648)) (node (lf 53332690051153) (lf 5682272796012252938260) (lf 53332690051153) (lf 53332690051153)) (lf 3227943)) (node (node (lf 127005875298467) (lf 16912449656) (lf 127005875298467) (lf 127005875298467)) (node (lf 13893214411) (lf 1022439171270885398) (lf 13893214411) (lf 13893214411)) (node (lf 1908841) (lf 8560117995003019984918) (lf 1908841) (lf 1908841)) (lf 3178841))) (node (node (node (lf 7379454317793767374980) (lf 15436144742) (lf 7379454317793767374980) (lf 7379454317793767374980)) (node (lf 12282388627) (lf 927841586850152502) (lf 12282388627) (lf 12282388627)) (node (lf 51132995624981) (lf 1044959921273897028) (lf 51132995624981) (lf 51132995624981)) (node (lf 111830139851395718072385586) (lf 8117396146029278461990) (lf 111830139851395718072385586) (lf 111830139851395718072385586))) (node (node (lf 12013756563) (lf 102266124582956) (lf 12013756563) (lf 12013756563)) (node (lf 9224227824150620029082) (lf 981902372551442516) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 51133398294605) (lf 7674539167076483022862) (lf 51133398294605) (lf 51133398294605)) (lf 8523849849)) (node (node (lf 6375612439) (lf 123158993305676) (lf 6375612439) (lf 6375612439)) (node (lf 125907840344261) (lf 1022439170599796748) (lf 125907840344261) (lf 125907840344261)) (node (lf 6510288929) (lf 7674674278363839266836) (lf 6510288929) (lf 6510288929)) (lf 3473717)) (node (node (lf 7046897705) (lf 9371864818334892130348) (lf 7046897705) (lf 7046897705)) (node (lf 100344827939109294114947140) (lf 1022418281220735008) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 892971) (lf 8191345243114743496726) (lf 892971) (lf 892971)) (lf 3424613))))))
set_option maxRecDepth 524288 in
private def p24739 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x79a0e5c03f039513c636984f0860b1b5418244f58da613d2276c6d309d913ce36984f28dcf1b3c37340a9807602a2053c03b014d046e01e811a822f00f408b40b9809602e22eec5af0bb93bee01e8efa825b01340964131809a04c2097c04d025d02de02580b68167012c05940b5809602d2055c03b0155046601e811882570134095411d807a04722edc5af0bb517662d785d8839300fc0e441cd807e07320e7c03f039d0e0e0208382870301041c0438780820e1a1c2c04107090e26020838885fb1b5417e42ff8daa0bfa180c6d506010c0e36a83028b8f16b42e345c98b5a1722374c6cf0dd11b9636786e48dc71b3c3714023807e008a7b8c6d31ee11fce02787f28e271c4c00a4fc19e92097204ac0b3012602543134fbf8a8605b27dec4e902d90db61d085b106da1a2a7ddc68b02063eda7dcc61f044a088c345847388e611d40184fb78c3e3eda262c141007213127dbc61d012e3d3a7dac635037208ca7d9c051095d3ec62d9861f039a09227d7c3d5089210b27d5cfab130d382e6d8802b01f2078c166402380ce008c0e64db1809a013c1664d119a2236c40c38e0a9c2338446db81871a2d3eb600f802102d53eae4d484ff13853ea62d386530d6207542e94f2b827e3caa7d3cf4704ad3e963bf876990421da27d1c1d51cf53b9e10d8ee69f43097c12b4f9f88de14b427047c590421f12262c48509893e76366821b06520baa400c295100220843bf4f9b84663e663ff88350ecd3d263b7879a9dfb3bf433f425b8ca61ac40ea8f4904b53e5e0f68c36967b018459e80a09f2b2084400464f8c9e1742391c82f0e460182420c7ff106a21023a0c8370e81209641f88250cfd1316262810d0fc31f8439bc8390e6d13161d884c4967b1cac3904b138e9e067a584c4fd16252b46584850b15a12c4e281850115912b5656a8ad7967a2b5c27f8b12967b13e427d8aca95ab2cf456a8505161d1e1641a87849f271a74413c835104e19fa3f1c82f0fc53e1e7c98f8716513e4e296853715e53e46406879a9f1f1abc24c8f3d0ba11cae41c872a9f1b056406f807e9f17038403f472580c21c943f24f8981ae01fa0b7c15b00fd05b60b7802502d93e1e2988aec9f0b0b3416280f9029a04b27c1c6d30cbe1bf21f0c28305020f827c0c6cb04e6057c77784e10f3f1e7c3d287f49eff1b4432d86f89edf1acc7b747d7906a1f5a40bc64b0896182c40b842a8f8f1fe43e34f7d81c601fa7bdc7a50f3d3de63c3880d9042203279cc6cd065a3ce27bbc6cd02be148c2714f759e9e189a79fc5a71e7d3dce06a80b49ee3187434284f29edf048415e4f6d872217427b5c4f71ed13d561ef84149dbb0f2403f49e78daa279c1818edd05020a0c7aa4f698daa1b9a7b3c72500c1279e36a8625044608944f3478f905e1e3a7b2c20d0bf1205e40b883f0f851e4e3fb87929ec711bc24d4f6186a60b1240dc81b0c153d4e28786e6907b1b54344828105063d4c27a47178e2e20f23f5c8470fd53d7e03b8f5d80f606927adc0f90261133e25a849a8997132c03d84ce9eb31b5419f86fa87cf0fac1f380308bab169c2ea48158b5e19741cd85dc8b8b081c10085c48fe716bc2d981e285bf068416f835a8e3b1c7440a860a8e331c643f94f57907e1fb27aac3ef1ea70fb401843e187ca0f84018446388c61fb27a8c02d02d53d3e2d885b300611efe41087be9de3144c7784f4d88da13fc26f4f4b8b5a18e42e24773815a10fa38dc71b0ee53d262e98f478eda202e41a880a9e8b086c12b4f43842e098412b4edf9dbe182a7a0c3211e093cfe1c885d49e7b203441087d89e5f1bcc79782569e77182c3f8882110353ce613982ea9e6f086c13982f29e6b053c0954f338fd6211c3de4e9f8cd2198c74f4f318fd6211c41d476f90421dba797c76f10422132796c0b9016e0094039812c83c3013c0f04f2b85ae01843c88725903e1c92794c367073d3c9e01f820103560732792c04f04060782052c03b04820292277c47109dd03d607b80f50d15014e02b8053010a0272791c27705f93c8613a82c6822b00f413a827f02293c7e01e815300fd3c760d582a303913c6e0d581ca9e3308342fb436b80a20dac1ef839c9e2f080c10082469e2b0ef41df84149e27013c102807e9e2303cc08a4f0f877e10cc2324f0d80a20f0c03f4e598cca19a472c4f0b8b5e1b443454f09848a19da783c677014e190c12347b185ea05a233bc03b014919d633d86770cea182c2e98817107e20223aac8390ea9003e100804f03560792002c04f0406079a000c00f000a000403083930e3e1e5e41b87b08f2b116403f419b85e6066c3cb883f0e8d19be36387950f3a1c7438c883b0fe61384271866f0bfa1b7a0cbc32f0162065a782c6cf0c721b92781c6c90d5a0ce43794f01879a01fa77fc67f05d63bf641388350f313bee078811a9df301cc2664ef7908e1e52231c7171091117622e807708c511de23b84f49deb1b54110831506013b962d2869d0c6a3b92779c277054d170e2d685c29de318fc3744eef82be0bca776c6d308e2152c1f484ec9dd71b4c238854b07d213d2774c83f0f2d3b9e13782ea9dcb06e42df4ee382be086c270867d05e53b8630588491dbf20fc40b42ef8d96057c1774edd89e61a2418149e789e611de23b8479006117ce10d821913cd17c62f8807d0be5) (q (ReplayFast.packedGroup 6 0x13f458550958a0e140459d509388e212aa848c46f08d62c3a418c7271061423e0f781dca11b0ed464a508b990a30cc2e78c9aa1130b0409750878926324a842c4730955420e10d8258a103069c0dd507f847a072a83ecbc70522308a82cc6d520b141ee0aa811ca0f305642668077034941de06c80aaa0eb052c097507381a602da838c65d20df077c2ee506d8676195c3794d0f830e343a18cc31904ee1b943098302a0d707e47b35069862e09f419e82fea05b11ac816505b84fa0d0c82d905ca06f18cc81b4fe58d961a9c7f2506787ae1002832c64106361b92831c0f90259418613f81e3004e05aa82fc217204541761a186f8a0b7186c182505984fa1a2a82bc57b07fd41560398116a0a7190419086e4a0a309bc10c903a9073195c41c504f84fa0cf417e504d8cba0e6c2ec504b879e17ea824c1b90d3a16f2823c30b1035411613a82a2a0870c548005041867e0c5c7ba86e4a07f0c7c372503d865e086c40e503b82be0bc281cc46d09c140de1ba85bea06b0f6432c84309eef0f5c7bb503383aa3dba818c7890cfd409e05883d504ba182e38d860a9ff719747fd46378d3218dc813502f811200c2816c121205712dc24d502982420e4424e4f79829204aa15ccf790571409e18786de908f19644235025844a0c02811c0b10cb209627f2c15f04e63f92810c17302ee37a280fc2731edd407603e807909a93ebe05886591f5d406e09086b3099f11ac2674f6382423d8a7f2c82d09c2181c7f2501987b202c432c842ca02f09cc1765015829e04ba809c0d908314046237821b1059403e10281e6a01b01d403c81a49eeb183437c42f983aa3a0a0b2c16702ca0be47ba500b80e6119a804c27705450bd617a816c9bf737ec0bd8d58a00f052c09550058c7a1722801c63b0709400611082fc9fff09dc3454f2384423c8a7fec08d0ced3d4e1f18f529ff70e6c21d4f2386263c8a7fcc65b0ded3fde7ca85ba835b06b40e44ff586ce0e727f9c37509120ffc7f8c7bf0fa11f6e3ed87629fa7144c7e94fef8cb60f041e785d89fdb081c0f04feb8c721b8a7f4c80f10413f9e04a843e9fcb1c643b14fe38c72170a78ec3751e393f8604880b29fbf02c46a84fdd842617d27edc2130bf1203e1ec846f1012203c7ab87c70fb6139c21881870939126624c87d70fdd3f6604880b89dcf178c76dc6331dcd3ad636086bd1d693ace76d8eb29e3b13fc78e87fc9faf21247ab87fc9e633cc436f4fd582461d0438a4fd38c7e1b8a7e8c0911ee53f3e04880b49f9b114c1ef843a9f9709bc1794fc98b763f1e24487d310053ec631f85110dc53e7e18b8f049f1f0fa428784ec9f0b035c05b4f818f8a1fc276dc6bf1db53db631f86e89ea714342764f4d8cbe152437b4f43842217d279bc46d1e5f0f6426f4f2d84ce099403f4f1d89121f3c3f74f0781f204aa777c53f08e213b2773c3750b753b8e06f81a49c17086c1794db1842217e259ec65f0ded214e06a80b6908f085c3fb443d8c3210f23fec3d70ff920fe0198b3c902f0f5440b48398d923cba0cdc6cd033520de1978ee2812b012c04a48358b5a3ec213fc27f1c1520be2d38f8e905b0cac7c0482b9b623e1223bc6d308ed20a601f8f1c904700ec783425b8b4e096a410c6af1ed9207e3698f52903b1b34777481b8d9a3b9a327c5a70c9d20663648f9e902719347a14807809a3cb23ffc3291e6d1ff63658f4c8f63022c3d845bb8b4a16ea085c035021517462d385d0837b00dc0de41bf806e06fa0ddc03703750de601c837886ef00e41bb437b80720dea04ec0330139027e019809e814300cc0504123808a048a087c035021d076602381d883b7011c0ed41d7808e075a088c0350221070601b81c083bb011c0ee410d806a04321cac04907290e5e0248396872701241c9439980920e622e9c5a70ba51fe641f87fc8e4f211c3934365908e0d920d4c84703511ed642388068f57207c3d54757903e1d5a397c81f0e5d1dde40f8776802b20bc00a475f905e1d7a39cc82f0e711e9641787b48f131e943c447818f4a1e023a5c7a50e951f6e3fc87da8fa71fe43e947c18ff21f023a4c7f90e911fde410881a8efb20d43be47cf906a1f3a3d7c8350ffd1e8e3d187ae8fd31e8c3f447cb8f461f2a3dcc7a30f711eee3fb88128f431fdc3d047798fee1de23b0c7f70ec11d663fb87588f531fdc42947a790721ea210ec83704391c4e41b87128eb720dc3ad467f905a19fa3b1c82b0cfd1d4e414867e8e4f208c33f460b903a182a390c8190c150eee3dd83ba86cb1e9c1b2421d8ec608720d4c7530351018639380608e3f1c8403047158e3e018200ac71500293f161ba86330d36100404c824d036616fa3f6c83f0fda139a175c6cd05d50bce36682f285db1b3417642f18d9a0bc236fc6c70dbd1bce36486f289c71b2c27144e78d96139a26fc6cb09bd138636584e089cb1b2c27245bd8b4a16f22dfc5a50b7d3cd60268f349ee7012c7b94f838a9e3e0a7e1c20103c1029606d80a48b8b16b42e24f2980a23ca27adc04d1eb53bc63678ef089df1b4c2774f238daa3c8a78dc2011e353c4601e8f109e13022c78441e3809e078a0f2c04f03c907a602781e8874301441d043a580a20e921cfc051073d0e76028839c874701441d146fb8da21bea37cc6d10df11bde36886f68dfb1b4437e41e7809e) (ReplayFast.packedGroup 6 0x45fe04480b2a2fb3d9c361879105b145ee0629179810a027284ac5ad0b6642528bbc15509a945d606780c1173945ce1e38384a15f16b42d790af166145c60a480f1022d45be1598a50a2db45b45db828b175d45b6146828f182945ae614828d176145a603c81c50239459e20580a6a2cb07e40f98c10a2c700e401b8c18a2c30edc1d98c76a2bf03140668b78a14b1cdc852515d9306178c4c0515b881e0e1a580cb011609456601a803917750a7e14f910ea2af32542be8c9a90bb217462481ef186d21760fe81f3184915ae1e0885c8acf15ac6468567192515ae2be856b193145565e0857d177d2ea65de84951751131607484c4a2a71fdc3cd82f0a2a309445d3514f8b5a16bc59785e91665446e2d685af22352f162428bc4a29b164c371514b97721214635514982a2047258bc5ad0b5e2c5c2f08b1aa28f03cc08d511ba23645162f385e913a1450e05e8f669e233c440329108a21f16b42d9910e968f179c2f48b46a2833bdc3bd513f804a029a89ecbeb17ca0a3c5d5513b886a0e7a89cc5b9180544de024804517ad2c0e4d285e313452c062d685af1606178c58051358d0a16bc2d884ad095610cc1cf5133a2661af435f8c56a267316c3608c9aa247448c2be8577192d448e64785731919216642c9122a2631824272512f8b5a16cc10681cc9f9318cc1ba8fc8a25344a4601512d98061214604512b886e426228fc51f08de1382894c58118ed449e2c08c94a24b16b42d88384906b01ac03a80dd01c620d2891cc070af6302242ec5af0b62127c1d048598afe1604646485790b2217403f485590aa215c03f5121880e0f141c1511f85662f2a884c03d221144766118bc7051e316a88dc5ad0b5e44664e985e113b1445e0a9811ca22b16b42d789a50bc2268a886d10d1271444e60985b9189d444664a86691891443e10581cca21b2ffc5fc828f17592f7e6448c99092a2f7a885c20303c54426079808b1e9d0bb63fa8f7b05d9441e07184648e4b1c9425f51059e4e43fc31e85c2a2070d9c1c247ab8f561f92880c20503c943fe0d581c8a1fb036c33b50f78502088c17e4fed8bba3fb42ec50f58b9208342e150ef8c8609320b3c1672049431e34790c6a027038480950ed81a63f82344c3e30a1a13c21f7c68907dd08963128223044a11da86dc37521b5433619f8f7e9043169c410491d923a43bc4914fe9829604b248ed0ed125e247428e8f58923b43d4866868908d243b449790f70c36191432f865b067e0c1448e89290df605741ec854709ce24843f886af07221f147f490fb8cc610aa87cc70b12553fa62d3851d0a9224741c88fe8a19b43bc49190ed125e43341ec891d0cbe43da866d0cd21ef43b449790f3867e1be2866d0ef124643cc490846f0d9643b449790cd0c8a185432f865b123a24a429590f904d643da87cc6d50d1543de1c886af0b4e20943e188090856198c41050f3a1da24bc879854721eb2494386892d21da410449750f3a1da3d6449750f1829a04ba877d0ed125e410419f892d0e1a249441ec5430df50fbe27a83ef107943b6384892509be1c0449650eb88e212a2874c39b09512c4e3918b12a09f0c5c82750e7863a0a82862c53f09dd3f960f182c4924f43142de49158a7e3d4a47cc4df125920c613e82fc8c9f20c436244df9256439c7e9891b219a18b447c8f050dca1b9c493860d0c2213dc28785e9123e248c1ba846d07ae16ec3fd88030fd61ed43e087d309be0ffc244851d088e112c25b891d124210ec59e8ffb071624bc327892891f33f4c48d862d1256439c86683071fca184432086390dc223e449385e9062e246410c831f122a09bc0dc90e90b7a11a43fd8ef705e20574279903b124543a636685a504de06e43a98f950b79439e35189290d4a1a84490892f21cb151c7fc50e18fee1d4a7f2cfd312361b8c287892307ae247c23686cb09ee24ac8668fe50fe2137c28e8705125e3fe449485a70d461d4c18f8317122a09bc48c4fe59fa6246c371850f12460f5c36584f721c224a448f846d1256433418b89190e0a24bc7fc8f7f0a3a0d047f28916a1c715247fc50e18c5a169c32387f7064223e410c83171231437e1a386faa1bb3e543f850db8b760ffc86cc7c11005435e2a186f6a1a709b439350cda19a434a86ac31f0dcd433686a892d0c72433286ac697123d434e493869b123d4336866903f1229434610c82eaa19f18fc81f50cd8d3e247a7aac4531ea9432613b90c8a19704843a48194a1933bcc1508153022d431e2f485baa18b1fe441950c382aa1332842cfa903aa20443c482bc824b00ac01281252109430607a87b8a17f09540eb50bd81fa03ec34550bb8112034405950b981a602ca20fc60d0c32106220bc41f0c22105a85bc10b05a61e4c39e50b187520d8c08690b106ed1ee60a8811683b3173c0ec47458c26189420d4467879a119a221c7b90e8910f621e8442a16b0f0c1d150b38c1a186420d50b18f461cfa857c5e1166542b61d687228807100c2068626a15705040738495024542a64068752a14f03fc34545c181ce043202fc5c10bf5017602e805900be06ec3ac873d0e624296085800b0139428e0798116a14303a4086509f8866129c1ce509d8116029a84dc2b3034e076a84cc08901a202d284bc6870591425610481cc9dbb082c0e54b1180823b72585d0951622))) (q (ReplayFast.packedGroup 6 0x10462f48b56880b10142088626a46f1a6c1ba9237247711b491d4fc59f2a1efc7e2523b87ae1392918c4ff246148e639387faa46f43742df523581b602aa919c60d0c321052918c69b0c5217a4236837507ae16ec86e84e49ea300a47a84e4382e6390a917c20503c548b679d84e4a1eb03748f44fe78c36187c3128fe696a3179c5a84f2188da13922e1c2a322e23c821b3c3670b860f0c87a522b8502460418250f5a1ea17e42e145d58ca20e4440785d4a4531b2c23688248393172487a81c8a44f20342ea5225a0a60c648c090c984ee43240798ef31dba0a8a864c2772192072c03c820b022e0a8a3cac76f0f0d024e7ec80b901260c0a22dc45b0f29182e1ec860b20453e9e0ea8fa7216d454e3669152a447084c2fd505da0ba186c90c42b983aa0ae48fec5e31f5120c61108830a3470f0c1ce491588e224528c0c027005605aa868cf750dd142de2f08fa8a0c309bc18490d08b7b1a743cd87991f2a1df42de86bf0529079e83081e6a04f196481341658daa05921bbc3b106ed421609f90b6901f14cc4074fb98daa3ee21b6c05106d9205e3168816906f1b3441b425583e60952092c06d024940b635890849e3b1acc8164eb58d363c72759ceb51d6520a610088289fdb196c7f640ef827603ba7d7c13f23f91eae02687aa8b5704fc8d1440d881610321cac3b3072907b60f6918083b307cc0ec45a98a4e3eba1b2c5a906c906a62d581a8a4430f1c26845d78786175a90fc3cd1b6146de0ac91b6a37305248dc51ab8b1246aa02fc20d00bd42060f69080906b183c41a50c78c52431a8c4c60f231120863288820a13f0efc84f507f841241fa844c14d21113e3e2a08f8e8fff1b343ff4919923a246256ac08915a9440e0a890a2877b0ef4881521d878e44927fac3bd1fe93f0e0d58fc29e530ef47944f1b807e3c6a90dc17b02fe34e290cc343106104360a0810ca03314cc80c52178f3e0bc290ac4630de5484e1e784d482df083c0b7521184120722907c3cd241b08442fd46038ade180a905c0dd015548261e584d0a40f0efc21983a281df12540778122837b07cc2dc81a70379481611f82688baf175c1cf520381ae10dc7e7520181b647a28ffc0d51fc147f61478110a3f703840d251f981ba102c84e51f782b206928fac4371f09338e0c18ce2a3e71f944dd899f0a0e270a780c2111e013ffe071821104d13e2e21b80d708bd1eae0a58f8a8c070ebc24083f506ef1eac1bb45d18daa3ffa215c6090c061f14406842b0cc617428f8c3d507fd2cae2d885af0d0a12a457ac3bf073d2bbe57a8aef0a662caa57ac5390a5e2bd212cc64d04b1479e2d386470e39400e5408549152d1036369840d01163dc40474ec1a3ce105207ec0fd1d82272a7aec27d067a410a23cc47909d93b0607e8e378e1627326f9c6ff139d354e801841a81fb47c428380fd0e12278a3a5c5b10b5a01ec1c240fd89ee47c428387e5138614144c383e3033a47bc83c89b7096a14943a58f8313323d742268ed11d8203f46f981910312354c71b80d31f9d03f60a580fd20c613ca3a5d1ef136e14941938341067e257c4b9892d0d66048436684cf0faa1f74774874b0ffe06640ae80b109e2153c4cc51f18e1a26a28f7c4710a9a13b28f6c2db1e4103de0a88117214603dc27951eb81b247a604586769ebb03847ae84648fcb1f9427c84fd1351479e3218677082d20be1c885e3105d1f964e685011341170609a85c087033d9c3f284c286d30e041b383690875298e361828f14c547962f182d8a14f13644d641018202429a8f1c3f923bb020c8f1425584aa47728f1c0bd013d100e20180a68033008400c8155079601fa8f0c4212131477e2c681a4a2cf03748b351dd8b9e077224fc3c102b2127c2c584cca3b716440d251d9879a18f42fd51d7851e0b628eac0250165110e0918443072d474e21080b4a3a3067c852874ca39f009433b47ab8f5612fa8e6c3c90709472e1e183a0a393103c05351c7879e13428e2c0d9014d470e1cb848d025d470606c867686cf0d9c1de8380a37f0fe404f51bd810a027a8ddd0bd0259034604480d1014d46e6078812ca36f0f2c2ca84d2a33703cc8cd50ad809242b28dac019004201fa8d9c017003e01fa07ac0f5022d108e1d5842308a1429639590a4a3630fec04f51af80e601dc26a51ad8cba176a850c13d2141023e046808f0c4d469e25091a6a3570f2c8d4c14f0942133287fc20121fd0e561b185cf0729469e0a7906295ab034433b4ad187520d8c1c983770f4e1eca563c65f0df915462a88b3c8a13469c56a8ad10a0e142456351a796122b527d5cfab234e46a4285897ca353267c8d3c5010a0625e28d2c0e9090e42c28d1c0e9051e042a8c1c1f12305017e1e4805ea343161c0d2519f829e128409647e18ec2076a252c0e90282120c086c10d0fc212fa07ec4a501fa04b28cec0f91e69466e0aa81169df301dc77c519983da069c0df519788723f3a780c0e31e01465624a8be08ff31fe44044f179e2e078a8c9c0c5014146460488f4ea31f2fcc2be8bf0a313187c8c4518d809a013c84b516d8afa315a625d16d1826312c1488bb4a31702fc5ce5189849a42541255187890a44528c2c28d027e042a8c1c2ad05a52c5e2d785e9162e0dd48b2c5e115b945868b08c7f075e32527cbd1651f2e308a8c0c2912101) (q (ReplayFast.packedGroup 6 0x1d403982e498ab4924958423f8b3648242ce4237846e08fc3134b398b4e42a47d44a61901a3ea23b1c5a506ea1d8a417c26120bd206e15c92ac8fb74a2493b45bd8d22169453042b98b7a1c1476682b90d4e16f41938691105e206c31c86e309ee1f6a417c6910d4e0ae44b689bb138e2494366827324fe40f240dc2b90b7a1a4419386a723e61f6e4b689bb08da2d2215cc2b91c6e3e7c15c8e370c7216f44178f83207e3c147d88307068e0d9c26586a70b7a0c9c348896d124a24fc4d786cd04e6206c168846b096e1e6462a882686cf153423892771ff218641b39285253a43aa15cc7050b7a3b3415c8e370c7e18347c192770d4e1a444b689c7250e26bc36682730b4a431c235923885731c142de8ecd1c6e1c1435385bd064e1a444b689cf138e1b3413985a5124a40fc49f82d10572272432d8ff924ee14744d78b3908d61f6a766c33f139d1fe68fe87f91dcd31be35384b70a5e3d8a5a4c2730d96057c43b924d22612cfe43b9240967714bc76645bd8b7a3e0c8208e3696733c744d74b2d866a169c8134b27841e3c7a56cc07304d10df61be84148c9f055c0d245bda55a3e0c2de896d0d4e1a4456c45bd9c6e25b42de8f830c7240fc5938f7f04e61a9c3668691135e272449f846b096e169c2f382d10c9d2c9e93d89ba95b31bec502c51d1d9916f62de846d12da09cc95445bd92da09cc35387050d9a1a4463784cb0b7a2cfc59c92ab164e3dfc2d285e9104a12dc2f8880910663b1459d82ad0d8916f64e38e370b7a144427b8c6f12da1c142f48a051efe0cac2f884cb1d8a12dc4d74a05965a2b6423589f1896e49c22dec9c71c6e2d2418f8321060e31bc4b687050c5217a44e78f7f0be20cac26582730d4e27c476284b70b7a28125a4cc6f12da09cc35387050d9a38dc34890d116922cb42d2846b1ed931be4dd870524f6273a530d23924a527c626586cd0d2229844f8846b096e086463752ab88da11ac5934eeb88e2152c9558eeaa44f489c3ec4df39be62732959c5e71f231ffc7c88fa8a5631e643ff52af8436409e0ea9026a55b20bc4ab5131a2620bca773c6911dcd4aae1cd90e9253b46742584fb99e8e09727b5c1d50ba53b3619582730d9a11b40af887709ce181630486051dfa207243bc32b04e6057c91d482f9d9a20bc71b896d208241a44e7815d124a1a8443b89af0a5a3dac94e881890ef09f4827887710e63ee27b5c3171ed53b36766882f08da1a4449f826f25560c9c1a08925139e14d4350924aa5573b3449f826f105e11b4954c6911f061bec7bf89250a3a272419786a324953b3676683411f071c144e74eff82a20692766ce37063e09d416d85c2905f1c1477f92a91d9a26ec4e789af1f061bec7bf846b096e1be44c8851d1392191441752a98e0a26ec95289cea54f18a413090491f333e647da52a5868249ea8e2c08b238920a619e88289d9b271c3828e370c7226ec4e7834124f23ec493d8f7f132211744bf84cb135e27241b3844b072212dc76652a3863e3c128a0c26f043206e4178914105314a863fd8ef7253f0ccc830505988e2416294ec719109e41b294dc6410dd14a6631a85bd84de0c2483081b90b793db639387fb24a63db456c529785e24a5677b87faa52709d416d82c4a497057c366903d24761e6492584e69dff0d044e74c6f98de3bfa92fc3d924bd4a4637c86fb0cbe154a2fec6df0bfa3c82932c26b24c920a67ae827d06260b6c8f682c522e220a28f7c3e323dd4a3e31487f6a51b3bdc81d528b81be080c1344b3b8ba62cea191c64106461b92944c61925094a1e4bf8375138d4a16238854d09e94a0e8f7861924ed4a0601f803d054d49fe23685a51df949f62888f6c9e6f14c479b52698d9a3ba4934446388c63cba93dc54d0df549e62a78b3ca4ef153437b5269a4d220923cfc79f207149d60af92368c4b189420e50d38d4e434a2ecc65b0bb10e261e38388a4e7010401f85c8a4e31a441ba8fc724a549be06980949d6b11b475a445988d611621c2c41b070a1072936c61d0d1549ae1dc8380a4d3181c33d82eaa4cf057c4e25265823e074416643798b720de2790c5011e41498e28089c4a2970dd48f84c71a29631c2930c3b10701497e32c87f6a4bb013c02885dca4b714cc79b5259816234d2409c1d51025174e32385e70d46174a92bc0350072122a920c15f248149262d39248a4ab112c8f8466186ea1a6c2d283d709fe18b47ca87bf0fee3b6c33083fea1b34364833476389121f4c3b1482990520aa2833c4ff20cd494e1ba90c6a4a3009408b524f80f601e42fd5217a42e48da926c79909ca492e3028826a4931abc41347af8f5e1c826f2c46d0c9a086c366862d246e3794338867b2475491e32d85daa4771b343f787f5104e3dec30382f2a46f13fc91d480f8722203c4104de589fe0f5c6f2521b8a922b1a730ce611a36064c6dd46258c221894126502b82be270a344c5430d113cee014802d02d11166352902a870b11641c24e4b805a05c2724c4ff246d379679d923a9bbb408c9208f570ed536de6da81931a2936b66868dad0326392a68bcd171b6e064c72f4ce39a82338c6f24d4182fe05ec6a04d0b9bba39246d581931a15377690d8ddd03063382922c1532145490e4ef85e713b549062368533247f0f64273523d8a661ff21f7c18319bd089611283ef0605) (ReplayFast.packedGroup 6 0x1c2c59152ed9766121461e52eb840e1fca1e1c5af0b620f0a5a8c5af16a22d562f485e116b12d462d685af16a22d52974c61f0c1e16bc2d992e8847716b42d9823b249308240e54799a4921e62974cf17212d4b9e137869d043206e47da8fa505294b9661085b918f54b8e30e85ad0c1e16c41e292e188360e1a96fc421016d464607c9190a2a3454461b52dda35e4b6e1e58464962b2c544e552d986864af2953c217254d4b561e685f69d9f4b542c0857f1d9d4b5e387870d1bee2d5a96ace5b0af63952969c9e10e16278a968ca710e1629ba967c705164137ce9658df3259b1c244e54df38e0e37ca965d2cb0e1e2c52965c9cb0e1a2d6a58ac81b16293e261e58f88a5930efc03f52c79036272a290c52120710da61e48368a58b196c92e52c380ca01a426852c187820f2c21d51f1862e207a7bcc04d00a212c275ec0f11ef13aee13b91f088d3141423447959ede1e5412e419b84e6066a6c4cebb1b12121475e42578ca6095a300c6ab0c014afe1908ef09fbf14e47ef52bd8a8e1bea80fc32b203d3e061ec87f91f0210c2812c0b31fc24092381c703139548fe237923ea4db0efc1d04f3f8d5e3cfa369c6d324da13d2947c3070dcd138e29984e29e93169494742ef8436408c7a482ee8bef16bc2d685f69f3b3dfc0f14f1b86820c8c18f82db25260a847828f1a8d2b18cc34a85030dbd095e1948f9d03aa3d2412b529b841a072a79fc6511e7d3e8e19a8fa2a4bf022c01850fb86424a6a390c6510722169c3908edf10161f0c87d8820a3db00fc01e82a49d730d048f64d879b0e121c75c4ddd8a8640da55ac21b02be3772547c2b912e517b654782b9156916ee366925e86e70dcc2f685ba8c4b190c31252bb88de057c273525f8a66057c1ec925f0f361fc43a3d2bd2079149e293832f02be0f643a3879b0fe24aea95ec67d09cd1d1e36685a50c52497a0cbc15f07b2065c3a38f571dd24aee273867d1c154ae615c830d13f1279e058925b0a66279a1e1c3c3073d4ade1f1850d08292afe3b78f44852f2afc14b8aaaa56b0d3417e52b186823dfa57fc5350a762bfa956c235018e08ca955c4bb10354aa618e8246a53b1ab44ae529182da4274110824aa51313d42c384f2a50f28541968a1a845318241145243a486269a942cecd07363fec838812907cd497e10d925ea47748ec2734b3b8d662cea913c46b244d49ee236837509fe122a913c4b5091143661ba90d90f013ce6913849c9dfb1b241398efd1e7149a625a8b36a4ab197c37c523d8e1a272a0cdc1210335203e357880ea093412491e525381c61182921c50b130948ae37d833f155d4856285864510821b7a4f3c7f10f8a40d2112c9e70b0e08928f8c31305fd431e28089bca0af128426550499f02406240cc52d242a206281bc3410df537de2f385e116a510066788f8510a637dc3348dd0845308a42004eb58ffa1fc43df83d706ea18cc82b8eb49fef1ff486e87809f1f0f041d04edb86824a42502c545237124b610181af835e0782491c4711f1d246e3e28430900b090490048018c8a0dd486c47f988de14ac79747f787ae1fda1bcc3b306f1088e111922a824b019409247818d3640da322c69b1db516f631a904888ff01d42fd43678c6a41240dc880085731c2c1b382b9052e16f434886a704e61b344db870f08d6206c2a18ff913b6490c93d436788fe0a5c2de8645055649dc306836688ff191415c82970b7a261c4ea870f1036150c7fc89db0ff224b2234c63323e10ae62de829710660ae214bc2b90e0a278c2de850f21aa246c2de850f1fd6191434887050d4e09cc366898913ae25247fb862d06ea494c1688469100620147c787c10f02266c14b847f24a9246e2de8307103d20ce28786e30c1a435a2dec70b1236270c322897d24d21a9c13986cd0e1e206c49189ad08d612dc2de89bd1e0a3fac1838321063e13dc484893d05a20cac419491b88da1a44353928524d211b434886a7140a191434886a704e61b347fc8983218e246a934c705138a1a44353846d24d24a1627f905ea4d3191438289889fc73c144eb4fb98e361f723e3c7c70f3931563488c549dcf0f2c22f48338d2249a483088330f321b143e785df09120dbc7f14c558b4a1d8c1ba86331dcd2cfe38289488d13086487046458c8a0ae638782b88c8b1c2c3488fd3250a2cfc32282730d9a26dc4e1846b0d12150c0ae8ff913b631544964645922a151c2a886f71ff219141958fb8967f1a4435392870d221a9c2a88b3f13314a1e59d89b6a50b3f4c93fc70513c5181e3f787f5104e3dec30382f0a4f72ce44964f6b80f63daa7f8cff1080149ce139832b02e60bca926c63924e547be28891eea4833ba43ff51f186ea47c28fec31f0dd147c622491f09ed701cc23049238a8e154437d86f71ff2248c4c783270c8a3dac4df51318cb6176c2ec81d10716097421787718f8e1dc27dccb4315e628f47b5c0b11ed6086c0ea8fb8a1d742f409550c78bce2ce282fc32b16913e761398f9c85d7086c1754b3f88da2cfa813c913064625227fbc9d70b7a26227ebc4b9160d0fa61f4854109e93e0e30c841c9edb1b3410c862f0fed3d8e7eb86f288c7195429884628c033dec428879d0e3211bc29686f30c02139a78fc5e710413b9e3a986bd1fed3b361cd84b08cab195429886f2847f08fc0ad859a9c6f)))) (q (q (ReplayFast.packedGroup 6 0x4252519cbbb027e07c460c81a7051e075c3ad878b05a51c560f890951832069c0eb875b0f161c546018a2314662eec09f82d29467425460c87151806288c0f881a703ae1d6c3c58efb17aa04e450582d48e2b31dc06681431832069c8b181f1008e075c3ad878b0e2a458450f82d694470a1484a8c1905160d5c62f4a0b9416287e92483cf0d8231e250ccc7703e2011c16a878b0f221d6c0eb8003034e3d9c60c9161075600fc1048f0d18e9283e04490fc94171afc63f49fb811202924fcc23121011bf663e86fd0dde05924f4c0bf01962e42497c7010e0a2d4a453c20725a90716453817302ea2e1a0b2c92f02ca0cd40e248f5856a2f4a0b2c8f50b5a2a7c4fd905313f218d44f4816504be183c372903f060e0c5c5078a5314ee16f410c8f9a93f723d44fd49e991ea16bc55285ad153e178c554416591ea16bc55285ad153e2aa42f181c5064e05941af85f10e1e444489985951531071647a81c50c1e282c47a81c5155227a450c8aaa941f23d42d68a0f153d286647a85ad038a2a7c829831f062e27e4529929914ed283e829831f13f206e45294a0b8dca27ee55589e991ea1c2c55448b58b5e16cc10181e4845f08bc5ff48a79796061c5c54345807a16cc2d8809101e600c2171c5af0b66081c0f241c5838a24ba170cbcf17c2173c5eb429797ce2f241598bea845f447c5fd41c58b5e16cc47a81e902ca071414b8345114e0d84343861f060630a46128165184e183c117824b05c20b8a117d1eb122608bc5b548a78b5a16cc1898315039e4ba4608434583aa16bc4ee42978b5e0a5c0ea89dc852f16bc2d988f503d2059461388a713c1071614b85af0b6623d40f481c5068a30aa453c6bf0d8230dc9538c32868b23d41a242e38d0e187c181816512924024445910885c30a14788916a852f16bc47a8297114e0ae454442978b5e16cc47a81e905ce0d1461541c592de075450f4165916a4bbc5a88165069a1a1c30f82fd11ea432461b860f0dca23d42d788a70e160a5c5924165916a4bbc5a88c690c1e1b940b28c4913d20b8496582e30c1e187c123815b0d0a444497a83cb0b1e16240e28f79047d0b8e2d685b30396308c11582e293d34bbc5a88c49116a31a447a90c9186e183c30f85af221e308c123822b141627e40ea89e8916b2d440b2921d11ea43241a3835506a64bbc34285ad186e31246078c7318fe093c50c8a4514660ad4888837517c2288c8d58ca10ada290c2c78fd31ea6327c5278501147d229e5ac8aa903aa2932171ca0d0e16283a0b2c9fb16a2183c52f82e30dca059496542e38b5a0c1c1898315062e299c9684165a5de23d48648c370c3e1a1c30785af18d20bf418188a7069a31240b2910f1c6e308c1238fe1045645444f441658d0e187c17e834d0606185430e860f05c64a0417088b502ca116c12580dd2521297e9778b510c3e1a1c52f92b5222127ee9778b5111ea183c4fd8c7f224a01ec03e82e5207e4b4a52fd2ef16a20d4c88849fba5de2d4464d860f13f6443c14f903f178e12145918b2493f74bbc5a88c9b0c3e183c9758c6914be054c4fd8247069a428c6398bf705d225d24fdc9fb25d74bbc5a888f5219230dc1a98347189231cc1278a190656287a4fdd2ef16a223d430786e518d24bac4fd8a0ea5f715fc63c52f98b5a16c47e98386a25b4be4641508da25a30121dbd08d07720edc646508da11a326a890c5ad0b62448297ccc950b9e30c2896cbfb0b9e303a880c3b3077231e2864c5af0b66440260dcc750b72306a5d7cc1f090a2eba476cb7516f612145b048b58c3e1a1c2d685b321920c0a453c8b511da07544534a5f98d21a1c153907d178e121452f5117a25a2eb214ec29d222d4bb62428bc693eb27d460746318d3618c258fd2ed18852a2658f81d515114bc62d685af25730f347ee49fb941a27ec95c8a02a5df16bc2d685f0a5d725d418689e2a52b16f494a9060a5d34be44a452a7879e492610885f6a42b16b42d99248a31b2dd41fc8c7696e32dc462f83f718c118c6318921497f32d9c5fe822d17f12e265e48b8902f62f8a89cc3cf0bed305e10187f297730d441624b5b982e31341478bb889c70f6427141c5807e187c307824b038a037403f440988120e0a251c5af0b62128c1d04a71982216e46164a6f8b5e16cc885909693eb44e45fc48f596a227d42d685b311ea0a1453792d320a6073c9774a6f91ea0a144fa92f125d644bc5378efb189529be18385ad13c6414c533c91313ae4a9c49748f591ea25244fa868725d6299c8b882a294cf4bac34385ad0b660c7494d8a6691eb23d4537831f129129be47a92f114e20c745078a6f13ea1a1c1a4823b058e299e8b882a491eb27d48c692f10d0e299c47a8a7105460a8497d81c525fa4ba4133814900fe46e45ad92cb098e44ca97ed2f10c3e23d44fa918d0d0e183c2d785b31892092c0f18a4f0592454407880891e9d4bee4fa868705424bc42d685b3141e072c1048a6f989209845274a678c1e1b924fad2f10b5a183c2d782db0be22d4497d8a7114de1b9482989f5221e308c1a9911118921c3c1168a6717023f4c90552fb96a216bc2d685f105b64bc497d905313c54bee8878c230b5a4be648981b913ad4bde1478c1ea5eb0d642ca9110a5e70c740e552eba5d6425a978c70b13c14bbe88e8efb023a425c03c87f29647) (q (ReplayFast.packedGroup 6 0x1d343aa8737027e00d40fb828f1f5e042c16c82d3000e004407680eb0d4e1a4439181bb037e1c9c31a87fb06e503be88d8c7e815f03bc97880af040906160c2818118fa480c5cb420598fe199461e40af840a02bc39b85ad0b66082c5ba803b011641fc4028c1918be0a441ac8c03027a042c07280e71e9e01345ea420b815e1cac109820b172e020c04e8227242a0a6c60c420b8426082c057825518320d64601813d214a0a6e118829a842703143ad420b850a443c60c8291053508161098c03015e1cac5f6820b16ea08141ac8c3c840b031c102917884272fb41058b75015e1cac09e917b071e08141748c5e84172fb41608359187a082c109838f81d202bc39b810b050a0a448878c188417055c07780dd007602bc3aa8141026a31e45ea83cb1e261eac616820b18320d5462f822b03d90ba61a98c3c8583300c5f682c102ea2e5a160cc0317da03bc895814d82f231f2050c3f9014103be077814d1879084e1aa8c5e840b16b42d98227045a3b7460c40ef8eb603bc5cb8181042503be057875501de30b40ec87370096095460c8359180604f4102803b01123d3c07289fb18be0a44085420581de30b4057875503b2095460c8b75040a0a6e1a98c5e84ab012c10780af0e5616b42d9803f221e072c83f8285044e2dd48529179026a2fb48c88bd4840b08c40f641d998ee16b42d980cf0186032461e8b9716ea27ec83f8a0f18be306411381ec815f02bc077c2050fe502be01a8c2d008e03bc5ea81350f16095438f80af058231da057c1d9185a03bc5ea81350f1600d402382550e3e0a6c05d87b307960efc1e68c7918ea31fc24a85cf015e0e6496f8b9683b330b40778bd5026a1e2c01a804704aa1c7c16081d918ed0b0606780cd0eb630f20ecc0ef04aa2f54616875d0f660a6c1e583bf079a31e463a8c7f092a07642e78013072d0a6e61680ef17aa04d43c58035008e1d0c12a871f0d0e1a042d782c118f244d41b68c75053642aa160cc2d01de2f5409a878b006a011c3a182550e3e056c160848d143231f42c484cc8583039c09a812305370ad4635834d053630f212acbd50b5e16c41d3825525e231fc1d68c75073e10cc21a8c7d03262e5a12ac5ad0b5e0952077c0ef18d60b041a68c3c858303bc63582c10537032c14d42c1985a07bc0778c6b008e00d417482c10e3d0ba62d685af074e28ca160c13d05370d3c60142559fba4582109c34d18d503be19380ef03ae0cec0b241d78c2a1be2077c1d7187a03bc0a6c66918ed03be6168615064e053407785ad0b5e1be40b286ef18fa084c95c8c7e8427294c3ae87b30b62427c63a85cf03b2004c8e141d7864e18540eb86f902c9075e1938c2d0eba1d3430f86870b5e16c43778c7d06b20d4c60182fd027a1e2c10992f1213e075c63f421398ee033438a41d798ea173c0ee832d12dd03be6168615071e0b0463586fd058231ac155875d0b5a16bc077813d0282300c63c849f233e31d401281d718fe0f3c7ee41d784aa42e45cb40ef858231ac155875d006a16b42d98a230f1603bc63f8a531416075c0d38c19007e443c10581cb05363c8c62f8213172e030405e8a42842701342d785b123222fb4174896f0b9e31d421c84a70749075e85f81db172e173c05b843918e903be51182c118d6053402682ab008e1d741098a451832069c85f81d7172e093c0598c3d002e02248d98b75074e03bc38f4a45842616b42d9803f00fe4b541d38c770e3e03240678a4396ea41fc61e478b80ae07bc0f98c3d18fe4bc43c54a238b5a16bc03b8a4303e6288a521c0bb00ee011c2d685af0e3e28ce5298a239fba31fa1c7c2ab185a011c3ae8743006a1a1c34085af17aa0b3409a80e7024612341a68c3d03de286463e8a2300ee02ec519836d0e3e2e5c63a8251071e423a511ca23069e2e5c0bd8c0294671a1c34085af00ee02ec06b836d15121c7a511c34f1806032c0b9871f17da480c63b919714ed286624685af0b62124c24b8c791f1e31d2505c04703e61c7a3c5c74d0e2a1d6e1ac8c028e2b0674894819e80072eec15588b5185a1a1c2d782cf000628fc0ea8c19054a0a3c4a142d79486282c16781d10d0e4bbc5dc8c7f0b5a16bc55081498bc22a72077c0c9017a31dc5cb804b1e01000e0f880470b5a16cc519803d148a28645058a9905ae300c06f81511446052438a82d517aa1e2c3c887410eb6075c00181a71ece3064104907f16ea02f45cb804b068a3e2403f8bed18f20efc0778c7485af28cc50c8a99141629140f880470b5a16cc16b878b0f221d6c0eb8003034e3d9c60c80c520fe2dd20a4ca330292013450c8a99141600f40f880df14461c5416a8f010f1631fc3ad81d703ba069c2e78c1918ea08249644a99828604e46018bd501e21ee250cca3305560acc75e8bd48e2b31dc16786870b5a16cc38a8285143203240618b75172e41fc4fd82a0948b0b3c0e885ad0b5e282c5228bd5212e0acc54c8c7f153a17945504a99874e4922522c3a714a6492463f4a33859e16b42d78a3f14660acc5ea8a45074e294c7a18c7e951331dc53bc3ab18e929161678a3f148a300c53b8bbb18320a3c09f915903e2011c7b3879114160b6253bc0bf018a2e5c5ba8a67811202ec0594a5f8bc631fa529c3a722020eb4527c4a318e929161678a3f1466290e156835118d528fe343823b0546) (ReplayFast.packedGroup 6 0x31e20c2c04b0689048e246848f022302bc63a40ed8306300a057c5af0b6249b2007c00f18fa000c5dd868522e22f542558a19135d003e0018bbb0d0a1a1c8cd86d3001e300c048d1490a2e433c28a400f80062eec8cd8bed02e6003a02ec151007a01340788fb701a60692011c61d0c1e1ee428b8515004a414c20c90130ced003e8b88bd4801b0c5c7de4007a01a1fca001c003015e313c08281fb03ee30f451f8c188007003463b80af189e04fc0018bd501ce003c5ba802302161cec0038757019e076461e8c2d14de22d2011c0af189e16b42d98285051e0a3460c8c5f048a073a007c00317aa039c0068c77015e313c09f81050192001c0858285051e03b460c400781ce011463b80af189e04fc01a85af0b621cd439d87411ece0e9c8b083ab18ea0e84246812305560acc1718c2c8007003463b80af189e04fc08280350d0e16bc0268023001e1e4439d805d000e2e5c021871f0eaa024460c82a5051e16ac0858bed01ca00440dd81bf01de2dd41168c3d1286000c16a8a1f14bd03be2d985b10076497a048c00d18ee017401a8023015e313c09f8007172e010c38f872b001e1cec02681050b5a16cc2d8803f147e30f407782850216039400580e900622fb40458b75013a089c94d809081df02bc08280ed947e30f489780918cce31fa003c00d18ee0174007873b004601340578c4f027e00d42d685b301da30f40038c19007e46445f680e902160a141468f27225e073c62f8c2d18fe089c1228a0b16ea1cac0484007801e1cec0768c3d001a31dc02e8023009a02bc627813f006a0a3c2d5810b17da001c00891910e3e00ec3aa8b75045a06ea076c0af189e041451f8c190b5647fc5f6405d8176030c0648b9722fe2dd2007c00d18ee1d5c00780cf03b230f460b8c2c801f00d40068c77004602bc627813f1ece011c6168007015e313c2d6800f1e4e3064147885a801f041434385af050a0a9484282ab001d008e1d383b50756293c63c400d801a2fb407480af189e04fc011828502161cf43c981050d0e0a94151805d0b5e4214155800f185a460c63580ed0696300a076c00d17da03a40578c4f00460a1402e9085020a1a1c15285af0556003c61682b317aa011c09f810b0e7a1e4c16c87370e9a28fc61e873b006a032c0cf8f670ab605e41d384bd18fa46a463c4023801a2fb40118c0302f205d463e91f5172d008e0068bed01d202bc627813f0046042c39e879300ba03b416b8c2d116a0aac16940ed81da30640068bed01d202bc627813f0046042c39d872f187a03bc5ba822d012103be61e80ed183203840068bed01d202bc627813f0046042c39e87930e761cd402e8447006a18542d685af022223ec42d89431282482c56a867701de06d42058b97010210343898c7b018224f41ed89391ece136c241838d06ca0eea088c0ed183200345f680e9015e313c09f802302161cf43c9873b0eae01742d7822703824204616894301de229c63f40ef815e313c09f91e481db00345f680e9015e313c09f802302161cf43c9805d225e31fc075c6bf05b1024604280c70139008e0068bed015e313c02e813f020a00d434286870d0216b42d785b30b620a3c1468c1918be00fc51f81cd225e008c0e78f27048a30f403e8c7f044e30b45ba80c7008e45e43968723215a294c63a913b1f7500360578c4f001a0a141478c19225e03ba006c0af020a1a1c0758b7501223064152800d18be462411888fa801b02bc082868701220a94075800d18060d5c60c8b750c3e183c61e8249045a23ea048c00d180603ac5ba80ed015e313c02e813f006a16b42d785b3012244bc0e78f2718fe089c61690a5008e1c7c4a185e5128102460488b97015e1a1c08282a3001a300c30e818502222f520c2c0e1029603e40d28fe90626164c777816c822306441a58c6a812302bc3438105054600fc627813f0096480c04891911e9e31f45ea80e51432042c39a8741040a048a075c00d1806038405781050d0e03ac1528f09054503b605e90ed172d03ae0068c0301c247e463d91e91272414c241894718f2141c2ca893e801b003406280bf16ea2e5c01d804b2406464463e817f17a900360578c4f00ba16b42d9800d050a0a3c1468c1918be07340e7824500ea089c5ba80eb013a020c10940eb8e5a1cc43bc80ec80bb16b42d781eb03fe31fc1e685f4801b02bc627813f01d60614635819f02221cb43ba820b001a47fc5cb818302f631f45ea91a725f5003605781050d0e0a9460c8c4f027e30f412a800d21ea2dd2006c035045a0274852888d001a017438f42558c3e183c829824923f231ec49c8507128d082e05781050b5a16cc51f8c3d0416073c7938227106a30b4131825104273f845cb420b815e0414627813f006a1a1c2d685b30546081416990850f220394003800b01ce3d9c3d88bd514a62dd463f809d044e4a6a102c5ad0b5e16cc155800f185a0acc5ea80f9025601e49794111815e313c09f878f0e720b4c16c810b02220aac25d80e718f246745ea40eb815e313c09f8105006a2d742d185ad0b5e1d343a787510e6e1e3c3bb80eb183228fc61e81fb01da0a1408582d9000e1afc3918c7f074e3c62076c0af189e041451f8c3d03f604fc01a85ad0b5e16cc2d8912f039e3c9c0e68c7f044e30b403e90ad04c631d4128839f086a2e5a075c74f0f1e))) (q (q (ReplayFast.packedGroup 6 0xfc41c340d381c2000c06982d70221034e00182d50006117c069921d0c2a187434285ad0b624be42c386f702ca05341c383bd1ea612a421d841a81a716b42d880d3239a0f12069c0d322fe108a253c6632221108e307861d0845084e10989ca893f052c0d2445f85ae000a213c701166d106e2d685af125e1c047c38c9919421af42f08b56878b2e9c3318b9c81c303840019125078a16bc2108f290b6216b48e6911b07550f2630a83510df10eae64a8425191508162c6820481c3038400182d7000616b42d891cd015a185430e8409087e322c2d685af0755038605680030c2a18742d685af071603840a682d7087e32541d5c9950bc2264a1c1c5ad0b62120c1c38c8f07e2103c8ee8b7885d30b0c86440e1888e18741c58615015a10fc07080030b5a16c48e685af132a16b44c985e1181d0386070861d071618540568447087e000c17480d907061d2c1d583c9034a43cc2a1816d12ca263c0af8bf48793059430786e30e0226621d5d21d193a0e2c3428c970952123c4c6438381b2185420789770156414c4cc83830b0e1bdc0b286ff132d0e0e227899085d3000c070861d071618540568447087e0eac1c1921d05d2161c2748fbd21e6155a174c68509520ba41a2898c870716bc4ca85ad1326187430785b108360e0c1e485e1193d108e20d838c8757000c1c5861d0c2a02b4223843f10d601047db83ab015a1a14435868700821a047dd814b224a48744c5807725c64684254898d084612dc4cb442397e6063c64c43ab87161a1490e80f1095a26341a284230493325c24a8bdc81c30e2c1d5800301c2117c27b861d071618540568447087e000c2d6860f0b5e16c44c989950492106c1c1897707920fe42f08b808493000c27b861d071618540568447087e1a1412484f3131e109c24f8990884f13dc27e8426893f13dc342861d09e6263c2d685b1070e262c2808fd31331092630e838b0c2a02b421f80030d0a47ac17190531332127c0a684ad1316263428383451322092424a911b1935127e90e800288bf187430a80ad088e10fc5f1845f10d6442490e8bad1812120c4c5445f89ee030c223861d0b5a183c2d8841b16ce0e0c04183f9013e0f1c3998c090f9615bc22840e189ee1a1430e815d09e60e2c30a80ad088e10fc30f8687031a0384183830312ca057c4c740e18c3a18540568447087e117c22385ad0b5e127c25385f101c1129e30a834b0df21c040b2449f980231741a886691875117e27b84278c1e1b8c4cc44238b0e0b52204c5ad0779026634284ad190e026464b43db82b204921ddc003071f16b42d8915a871b16b42d8838686e716b42d883c50811003e0078c93084a32221a2cbdf068a123c2498bd6868b321424b8bda85d3052c83142e3809a03e407742d7878a449216acf5f224909262d685b10b0e44948e6806925c603bc07c81bf97c2198c5ec414d8b5a16c48e64111a24a0f24070cc0f0cc6301a04ccc9f17ba1af424a90ae801f109c2148c82800704440078bed0006466c5dd400f81c22e5c088800f0132162c0ba8c0281330264070c111001e03845ea814d18fa162c16b414d849231ec025800317760d145f684d90c1e18740a684150d0a13cc068918d12f903860a68c770096000c5dd8111049231ec007855b007a03c40708f4f18fa02040448b75231a032404f87330f96108c63a83c109450536025800317760d145f68111001e16542c4814d1805044663c82490d0a000c5dd917117aa0b54088861d05c603cc2798bed18f6003c0df8c030b1a31f425590a68223123424a811085c7000c5dd917117aa1ee416bc1bf18050b5612482d50b42003a16ac2490c1e187420a8c7b00062eec07b86e31f5509260018bbb22e20b545f6800f0492300c2c38c7d03162f5216ac2491806000c8818bba85a71a14026805109590a6e5858b4b163a13e45a1405d809640ba011c3cb0999003e0018bbb0492300c0a8800f00460a6c2748bed034a0364069805d172e061c5ea42c181b2069214dc0031776092460180230c3a03da124c003177645c412442638816146a12ac96f15660e44557424997aa06fe0018bbb02e605ec5f68185172d008e011824900062eec3078205180606fc4e5857f18f240fc83d420582a247ea048c57b1395008e048824900062eec30786e3004644a44e5409181221874307851718f6105410242498e1e4bbc1098c7e84630f2c8bb42138b5a16bc5a3420b81e23d3a0dfc1bf012213dc07687e4840b2c2456b41d98b5a16bc8ae41c1a4a219da0dfc51718f506ee307829d0dc90386078919e8123024463d85170c1e1b94829831f01c106d6205920a8247036433b80250f71024604891f281db183c37140e1921216b44de85b3127a073c0dc8c188123183c27b86e2801f18743428c7d001e31ec276809117da13642b089ba813331f40c78b9681231874342800f09da000c5dd809116ea3eb4884409180062eec0c2809901221874307800f083a2e5c63d8c7d0c2a31dc220918d0abe109c560409180062eec0c28b9718fa024407080ec8123000c5dd809107961874307800f013210740c28b9718fa185422f84450946064c5ea4091801e31ec63e800317761a1463c81230aba45c425589ae801f31f40018bbb001e02448cd81b481231a1c34286d3001e31f40018bbb012215b460141b58aca) (ReplayFast.packedGroup 6 0x2fc5af915f16ca47d40bc8b7e81c3038453384cc81c316cc00185af221602fc533810d174203845cc80010006016c5d385b30b5a41fc5c685b90b5e2e3c2e78b4d00b61af45d3414d8d862d32086c0bf14ce03845cc80010006016c5d385b30b5a41fc5c685b9007602ec2d783cb029a2e1c0868b8f0b9e238c0b78a6f17260acc54d414d8796053400080bf14ce03845cc83630006016c5d385b30b5a41fc5c685b9007602ec026814f02de01fc5c98203171e173c0a987ad06f20fc42304153834e016402b87610eb21eec0ed919905a217ba0a6c0bf14ce038400185b30b5a41fc5c6803b0c2a1874222814d235600ec53385b3000616b483f80bf171a03840a682e308422e64000805b174e16e430f86870b5e054c1748353171e2e5418183950b9e1ecc4b7875523320c240de4153817e299c5d080010006016c5d385b30b5a41fc5c685b917261b0c4e9414d884202fc5cc80010006016c5d385b90d0a16b45c3814d07962e8425684951361053605f8b8700020d8c001805b174e16e402c80bb0b5a16bc0a68ba1226a12541c98b2f11aa1ecc2e787a7171e0dec45a8203090a29bc03f81531705053605f8b87000216e40018057017616b42d7810d171e0e542e787b711c61d840b7909b1725043602788b502de29ba070c0bf14ce020421980e1017e000c533805b077e128c5d08ba7000244542429171170503865d2817f170d034e21a8080814b00041b78c1b0b9e29c2040c5af0b622bd202dc3cd2491000e06589e90ade0334620800302fe426421b8c4680072f44171912b17d205e462340018006487400185ad0b6247342d785b3000207ac02d8c9b03e6078c619405b800602942d685b122b6016a030c5ad0b66217483f8f9680b7000404081f300c2043400180a52242034c0708c310afa016a070c00103d61fca02dc05b10ba2f3c0b98be702f647fc5c7405b80b6015c0f585ad0b660ba45d88b6b1f2e443c0e58285044e4742040c0610002016c02b81eb021a000c052912101a616b42d99157178e020488781cb050a089c1c191d1170102060698f9721920afc1618c7302fa2f82030c001021a034c14f81531f2e428c86482c3097a0a7c7cb90c9058607e45e6817317c9000600180a52242000464686631935000600180a52242034c0ce8859000616b42d880e10006029489080d3071e02940019121076e0434040838d00020ef40698145059e01841dd814d070e1c7c39591bd05ae2ef49228bee85af448420481530cc60b5a204c421177e2eac212866717063f445d94061814a000c89083b7021a0e341de80d3028a00d4391874f00c10e1e00191210cc62de2030c19f01a500061de80d3028a0b3c0019121008216b42d89125070e01a4207915f029a1c7c030872b0f9611446418b79237a2fc404f91dd00022e7424a919117b1053601a8037006605345b043bd8aae0ba489b438f817613348af80892391020600185ad077a034c00180a5224232540669157028a0edc2d685b1191601241c18b8100661c7c030872b0f9644941c3807707e2027c8ee84510102474c5d3438380060e3c052410d800602942d685b10706043488d915b17010e0e30f85ad0c1e16bc2d981eb070607f40ff81f903e630e46098c27039608ec78b438383d616bc2d98c5b03f607c40fb8c49186e308c0f28a3f22e229ba086c10d01a6136c00180a522420edc88d80d3018a00cc00185ad077a322c0248b1285af2efc8518bf0821b034c26d8003014a44841db85ad22ae04348aa82d718ae0e0c1de8c84870707fc06980c50066000c02490ad0e5a00cc38f87370b5a16cc2d89125070e01f41f8809f107e002c113810b03964bda16bc0d3000602948909157021a45542b3855b018a00cc26d83b700821a142d7857d18a61b0c0ff82d709d20e346418049215a1c7c030872d0e6e1fa420484b5070644945ce806900fa46443f984ad225a2cca204c6150c3a17042608bd9091a01348c8843f0aa50e36204800285af034c00180a5224203148c782d70812320a16bc085006616b42d890ad0e5a038404f410d81a6031401984db0006029489085ad0b6244941c383bd00f60fc4851918f010a027c396810d215a32142be8c82821b04340ff916c814b000c16b80a486e707f40fa81fb18460a7c62d414d96d20a7c5b740a5800616b42d8860f014a1874970410d83fe07e4629829f1839029606980030d0e16b42d98373021a033406584cd191e3234620808920fe029460e8c61029a0e345df82a709060a4449c438d86e62b548298c17191e187434285ad0b5e061427983bd225a1c92086c0d300060dcc89185ad0b5e168c1db85e5071a0fc489283bd00d2446c64d8c9f192a322c5e38483134a043422f839105c611445fb87c90e724282086c483021a129407280ef17ed1c964ed89a50a0226fa37ec9a3218e27522f2c5e521461bf238ac5ad0b5e17a42f388e28417013410546fd8006168c06980410b6616c437e911b009a03c45fb8031011205d45d346fda23612f406945e58e96000a2d1c14d000515be06580c516d9157e0a2813717b5157624a87248aaf01240238c2e8a2b092464344db828a13660a18c56899b03348c544bd97ee05cc5f0445f993646546454423984e23d462643c5a15e179c8a742d58b5a16cc80681cc822326dc28089ac81c3)) (q (ReplayFast.packedGroup 6 0x16c0528011055622d41ac8bcb1812423460284951365004660b80a50292016c0868153015e000c02a805900ae00040a6835918122fec8468c0506c612541cb84430f6e00443f0414d814a000c1ac8bca814b052402d810d02a602bc0708003017629bc45a814d014a076c5ff40a594de22d402d8153015e069c89985ad0b5e2a745508a8d014a117a0edc5af1812303c84686c31541069e51f8a6f00b6054c0579133151a069c1a2414d94de22d402d8153015e08bc171814d242a44cc4e581db05660abc1a88c2a83b7414c2d685af25ae2f820a6c5ad0b5e0ba45ed8be105c2076c0a642e985ae0afa171ca6f116a0d4421142d780020dbc2d682b3185e30dc53884950d862cc20a9c68502a612b2167c0010b5a2ebc24292ab178e2ea42dc8b30857f315c1598c32840b00042d685af059e2ebc15f908b040a326a167c687054a16b42d78a83150a2944052911c857f000424292ab17522a320a4c10d01c2008c06380c90006301c5ec8c41182e30c41ac8c5314de0acc6298c8d0c1e0d5c1e486e502ca1b043818aa6821b008c06380c9000604346038c4106b20b3c1e08023019204340638c41182e30c45ec85ad18a629bc1599249192a0afc35f8148859f008c064810d0006301c0638c4106b24a9c01180c70192310460b912d057f008c06480c71882305c6188bd90b5e314c53782b312b508162dc8a9a821b038405d91f70219076e000836f0b7229c488982b3179904361e58023018e02f400180bb00020dbc2d685af17162ff402580d300b6305c5fd908d021a05bc01f89f511c104366078bcb0b5e2ffc53782b30d7e2a82070c023018e02f4064800300020dbc30e860f0b5e038408681db0b2a02bc2c7858917962ff46028c0b181a016c60b849707f6423420e8acc83b7031c06480030c2a301c620858b19261bdc0b286ef06a231b2086c00106de187430781db083204320edc6850b2a16245c580d30961043626380010c2a16b43078c071882162c2c892490dee1b8c64a820502c9038601180c9000600041b7861d0d0a16b430780e1095a12ac2a3854502ca02041e18419180e32542c386e30409038601180c700060004070810d059e0b5c15f8bcb0b1a164c1a281db17b90b5e00085af1812310c2c6859300b6305c1a28c9721160fec56642cf80020dbc30a861d0c1e107422985130b2616142868bfd0dee016c161c41b02c90afe2ad80c7017a000c02a8059000216b42d782bf17fa301402d8c1706c612548468397159a2cbc3cb83750fbe12fa15fc0010c2a1874342858d0b260d1437b84ed02ca076c64e8ba300022bfc15f8485030a2f0a15fc00103162bfc2408bf4821b038401180bd0192000c000836f0c2a18743078419180e2f646418b9d191a125415f8587192610ec08642bf991a000464781db87f61204562410d8176062c7e78bf081c3008c05e80c9000216bc2d880af23960e945ec8b9d191a325421c8c930926062c5f88185177e1214580402380062d9c0118b7701c2072c5bc80c3021a2d7a0e5c595039504365b1802316ee0384086800316ce00041b786150c3a16b430780d308322de40678b6d03b60f042c886f70dc605949248b81040b2c5c49741db80020dbc5bf8b630d0a16bc2d88b7b0956124c8e58b8103162d940c288ed160104360018b67017616345bc80c316be465c0868b64839702bc0a9c3bf226903860118b770b5e16c40708b7f039602bc0a983a48397008c5bb80e116fe15ac0018b670b5e16c47af839f226a054e21c8b7901862d7a086c0bb030e2d7c21c80b681c3008c5bb800316ce02ec342851d01c247dc25540e18d0e1a042d78f5f06d9008e5b1802301c204340c98b5e821b000c8768b6681c3062c5b2402381c200041b18b6300062d9c02a836f16fe008c5bc80cf16da305c5b58153021a156c2c3858b16fa23b45bd83f5092a0dda0a9cb6116c600041b7868702ae056451f8b6f14de23b45b482a5051e45ba086c00316ce02ec0d2402396fe000c5b3802316be038402a80bb0b1a04341f891f716c62d84073800106de23b4858410d8b1a3d7c7c5402396fe03845b0800106c62d8c0018b6700b2030c0608b7916da016c5c0802302a604345be81cb0b722da41ac8a3e83970004243837b0f461cfc2e0415380b62e045b0868700f6055c0ac9135147e2dbc1528b7b14c62da2086c00316ce02ec8d0402381862de45bf800316ce1634246849516f6056401140e196c6000c5b3815101c2123424b849516fe2dec2c5810d16be030c0118b78821b12340018b6701761874342818502a62de408680cf09e62db41e4855481c300041b18b6306de187430780e108322de40618b5f030a2d940e5818b16fd072e0678b6d182e2dac0018b6716c6015405d8001021a2df430183f516f6162c1ac8b6f14de15d41598a78821b05448d040e180062d9c0868b5f01822db4070805b17022d7c1c586150c3a1a142d685af0a3a10a4258844515ce1784574410d80062d9c0868b62834f05448ef410d830a2d940c580e1840a2dfa001c0c5017e03848af8b5f00062d8c086817316c9054e0698b77091a125c24a8b7f16f616241e590c2821b480c0bf8b7e80070314070800322be016c5c080bf16be305c5b580d316ee173c0a9804b232204320a9c0010b5a16bc01f88e10b722da2086c0c501c2) (ReplayFast.packedGroup 6 0x9260358253064601bc1348071249a17ec7e9883300da010412884d1051209241b188d084a301ac00b801b008201bc2a88547016a3fe40f185e91d1a3a541288d4e851311b4433886f09fe27c2129d24d069e0dd431983f100d600ec00b801b008201bc03885fb051215442a380b508c23fe40f185e90c8a32046638d4f1d923a343fd887d07e6094c8f3428980de01c42fd837500da134414b85e906ea00f401f80411d96363c7398c8108fa120c35a828918a90a5e020829711520d8e25b8eca869f219c31f80410076144c20e86190df241041a088630572217a17ecff90a8e0e72176c70511010ba61fc8e9085c701bc036806b00e2215a170c03d007e0c4c77942c986ea142c16442d788da118a16ad2950cca1e6c3b48fb4859f00fc0209004859318dc4208ee485871ab477e42bf8d821afc76c42978bd222aa131c0451fa909262f488dc848b16947c9422f831e061c6dc42139a32062c66d42058b061bda0edce091a1e36ba0e5c2ed09c106fe45982b91175069e45988ad05a223ba0d2c69b1f91055e1cf84b0829b16f41848f9882930dd4772411984ea0b6c8f6410d8066010c8a140fd84060d4416540c1a58e268205dcf1d12cd02963588b3881031c2c4b8405786824af200cc63321b50046387896c800f4bbc00c80070022015c5ec80c3170e2b548298be100b316b42d792d70425015e00c8003000e2f2c0088057081641dc829851a80af001c5ee801900062f2c02ac60f00a9006600180071796004405d861d0d0a00649778be100ae072c2c685930b2a054c1a284ed17ba04445804057800e4bbc0df401980020dbc30e860f20a6453405585130829001e30e86850c1e006402b8059000e072c2c6914d0b261654276834525de1a142569133160a044404c40558dc603f2003c01100ae001c905840b15aa015404080bb0cee185420680a38c1e1b8c8f940558022015c003920b08160fc405d8677004a47a402c801900aa00042d685b320fe016c53788b523ee054c3dc80af040a0ba414b8c5118b246945da4007803202ec8fb80a320a6016402b801900221a1c2d685b302a602bc00380fd192e321c12480a520fe016c1508c9f22920b3c58040a58032001c02c80bb0c1e187c12386871dfe0a8c16a400780ae054c05780a30002414c02c801900220904122800723e6311464b8c87018209245d180d107e202942428bc302a203ce18e811c814b00048f08ad0800f054c057861d0d0e03dc0038f5f201a0b242fb834b0149028e829805704c6004202cc0590032055c02b8011007602ec30f860f014603cc14f8117053a091c0108025041e116c05340f38032015c02c80a30b1a1a142ca81cb068a12b430a858d0dee05942ca9053069e034c3808b06814702ec327405980ae0044905840b01da004402b920b08162b5400c805906b203f4040cc4501822e8a02cc01100ae482c05d86770c2a103400c8685039616342ca8453095a1bdc97782c280af006400880bb00ae028c02c808100020dbc342861f0d0e183c01180d10206193c1a78355256e038617e816c814702ec000836f0c3a1a14307841520ee034484e905309e63eac64780c31745016600c801101761874342805920ee4274829851b2512146202cc0570032004430a86870b5a16cc02c907f054a028c28985910b0e1bdc0b28357189603841a880d281c3296c37f8a5c81a7185437b816500020dbc63886ef178a3262051c0190176028c0d240a5840a0afc16b8422814701640088057003202ec03c826902b2019403d868700761a1434085af20a6028c28b8f4f020613a41ed836d07920d1497781652266109a02cc011017645fc02c40578032004405d868700ae029401286772292439c008801900ae029405d80250c1e1874000836f014e10540a886850b5a16bc2d9907f034a16442c384ab0be244cc4da84a7210e3232052c1510d0e16b42d980230232016483f83570541015e00c801100ae008c040c35900b345d45c880c31881015e14f8019002202ec30f802506aa0d6441140198022000c02c80030022006402b80810176009436b80a517fa03040598b8a814b1a1430e802522ce13cc605800106de16b42d9907f00b627d437e408180062f8c00880230389015e008800300020dbc2d685af0b66015c603808101de008c0278051171603045fe907f00b627d484688e28103000c02b8c07002216b42d980f3014a2e2c0608bfd20fe0202052c0010006004402b8c0723f2302c0798bad090e039405d909d07e2015406990b11809020600091f918162eb4243836f0b5a016c4fa89a280af00440018056803300440018059002202ec00c91e920a6000c00091f9181602040798bad090e26a2040c0030b5e03bc0118069009e01444758b8b211a03049248bfc803300440018019004607145f1405d8866020200cc05d0006004405d800106de1a1430f86870c1e0094081867722ce414c605801901c241ec1e580a513ea492495440e1800230240a98481015e2c1c24a8c048033000c0129167181602ec33b9053000245a400c8c09090226a2052c5ad13a90176001801100b3301c02bc0c314ce2e2a011c03b0b6616c402e40118046031c070810d0292054c0578011187e2f440638c43092a000c5fe80bb1dfe031c000836f163e2672008c149021a054c05780030b5e))))) (q (q (q (ReplayFast.packedGroup 6 0x16661398219103915f603b807d04d115be2b786690cca38ea2b7ce190cc6387a2b3c6651d31158e1c884088abb1c2416845179b4a05ec68245038676279226ec33b142113361958960894339bc750828f1b0102e60ea8653066a086c1398fc1103901d605c80b7004e01d40f043958d2e17f20cdc15f03350cb619f92bc863317842de42d1a0820b444a4831906f10b4618b8f0520ca0c6482089c505a241044eb42d189ba18d40dc83950d961334236832d0a064aac16886a70bd21282288c46d07ae0dd43c08ff709c2200c2b187c107fd140e82089e0865b410422889e10372169419687fb0f0226221cad041072a11b44d54395899a41041ca896089c30dd47e38780872b1374820846920d205741ca89d7162a13dc4f0852309c21fc47ca84f38bd216f21cad04108a2275c0dc8395131113768208912894b1b2c9164469862e3da218cc3170dce41044d5831920820c5c7f143198a2241044c483750a1e273c18c869f09ee059483289131dca1fec40187b50f821f4c2349227133626e425289dd20b217844b08fa91239136e28790d4863341040b2894906324352266d04113550c6618c84eb0ba1130618b927c897f01ec80544b5a4ba23a2122c26f048912b625182a104f20782201c0e72309023e0478402894f169c1c88816894b11c42a581291dd5128e13a82a088cf13e481c4465921e25148308970850f16941488287247216fa228c3171de10fae130814c83bf197492e8815073641340ef820702521a0c22883eb1ff611141e680d7012a119c31d85fa8253413440a820703be0e6c32e925d08ca12a47668129029e0f9c239844489431a3c49386c481571b2c3fb40a9815202ac0129054892f022c0b444959ed61662249c3911fbd11de019803909fe0f5c3168ff108ed11f606d826888ef11b492b420b85323e9411a4017802e082a239c0171f11119600b9284844b005c112416f802e05ba22dc0171e01114600b84728887005c7dd4439802e3cb221ac0171f190f8600b83e087cf005c1f34431802e11da216c0171e1900c600b803080ff005c03f4429827615721f9c65707e50ba621482e91d2e0fdc74942e987f60ba2214ccc1197e0fd465e4337a50e0cdc1988a72884f196c0f14425802e0f2c7be419b8656066a1bcd2a306f1108e19a903281d707fc075441f8e024b3a204c52b1f010bbe19782ee832f0cbc0cb43fd8c66452a1fcc143033d08a62ff822887e71aac40c43db89f23ad21e4d26313c50dde31183768787461c000403b809200ea0a6c21902990ef618492e68777111c25343b78d3649ea1d6c651101d0e763198800872f18cc86c434f86120d3a1cac6331c910b8e09a82e281d303a48c243938a9a424a1c7c2751e350e36365860a870f1a6c3b14383865e492a1bdc2750b850de618f922486ef184c7f343678c8e3e9a1b1c69d06cd0d3e34e9140865b1a4c86942fd8d961982179cb1700010bb600b83cf04223e32171c0e702150b8611e9200859f11bc24e903505271f143ec425382ea33ba119c181032236ca116c7fd21ba19120e4c4a1202906fe0008b7307ee31b20d3c0b10c9a10c421786090cd2408a01dc3ad0075046623686ad0c920cb4914867f21c221247bd86f309ba0bca07ac9df130a140c4e04071875e00e406681430e3d01be03b80750bf101ae06291bc8083055407a403f8c5e085c1308232807b00a4725403b806e41aa00ec6970a023cc47904017803a005c08c885f10da0ae4440401d90c60b8400b401b82f6329200bc22d04a6007400d803f007a005c01d8896807f00fc0208f750b8d005e00d806b002d006e129801d1efe006c020806f00e217d416786f90c1a0722035c03b045a069c05888bc807b094c00e8f7f045a00f401dc01d0076094a01ec8c50bc2230a00bc01d002e01ac0d380b51a92006c0378253003a3dfc0f1801700d6069c05a82e3007a00fc6968d2119ae093c148828f1a66350c1a98d3a80db02c41978d48803b094c0368341067e007447781bf119d0076129833f003a1c2c45c401d85260bb41938253034e0b8c17e870d0e16272c00e88e6852701b414942fd8616411c12b879b0cca2982176c253068201b4459870b116100ee0d3806b0076010403886fb0df2183430c841f083a1614232422d834e21a4036822d0527229438588a0845b01b4149822d11221c2c447422d80d601bc149826900e2069c1f88461002e02d422580b1007600fc6548d1f045a34ba149c65907aa01ac03881a707e2118400b80b505c601b401e803b007e010422580b1173e352c6548d1f19a62e6c17683fd05220a3c1498d3f1a6e0bf428e842d0f861c5c76f86df04360c5445d42fda1be094a176c03b0082352c1fd8ca8834f094c92a832705c6069c34c865f1e9a0bb438685510dee49e4469851d11b611bc1a0833f115e22dc13686b324950bb67a68327113e0d0419f855124f2224c44a889b113a1acc27e846f16910a5e0c081911b51069e32f82970df201b41a081a6852f01b4452865f05c6154446c86f9064e0d0419f88b3117609b4359812105761e0c7749279207a237a00ec01b003a01c495882fd1fd90a261a086f884af086c12b406d80da2204387887284a70bb4443425183aa3cfa124c44b209101b6926887900da01ac037807110aa220443682ed110e3f4c124837510cd) (q (ReplayFast.packedGroup 6 0x55426984cb0ab6162c2c191c72372055426883c700d603cc054406b8f1615bc061806b0e561d340cf87df068e032a035c0c5010a21748d8806b05d2218c3328ec8818b0314332874087130e242c184ca8bfb1c3c39f43898bfa132c2a4885309a6132c2c585fd084e21bc4368feb20960e24435875d029e134487d857c8ebb1d8c3e586fd0eba32cc3db8175195121b626585490a8617f47d5885310d7132c2c5842703f6467c0a79015005603ec2688fef03c60d247b047618692076a2fec4d30996150c2c585fd1fd6134c213904b0ade132c2c5878b0a9221240ba886b233e47543b0886890d702dc31147618cd221b22fec849084e3eac42e83cf0ec2053c2fe47df8fbe1e2a269c3cb0b1212fc26947799efe3f6c1af47398ef2199439c47df8fbe199441a48678eea277c38789cc90c719a4174485f88de1acc1c1485d90ce218a3e5cd110f9605d40b98ce68ebb121c1fa89788c47188c435885d10be1d72437c241246921b62b781750f55219e33488668bfb17f442ac8551ca921ae334862290d334bc3328d5690cf198c74e48639d2e1994769485f82ea05cc3348cea90bb19a412946238c4621740ba817319bd217668481871b5117f63348dcf1c86386a129cdb31a26061c70641fb83f617f41298e10877744441dd866518811e2e72c878a90ab38e40b98df4906b20d471981731bd91d663ac885519e5216e71a817f1b39215e90e841487cb105c01483e51aa51056307861d08291076307861d083921560bf8d5c884f01f4213484980ee01cc2684841879e17e4213c07909a107ee2fe8da283f337bc76381931a9506ae0d58426826f04dc0fd8e6503f23a3a172c15b05c920660a78818907f277c4b8830b128920d60bb817d1b4d208e2b5843e903b183c30f824c848708e412186268497183c30f824a90331b448dd478f9d82029a09cc78f02710f068a2911887470f041d148178432454a3d8ce190f6234ba407cdd51d420ad473c48019a76377c0c38e268fc3179c2f48a688f7744f40bb8b5a82e31eec0b88d85051e39c23ddc171051a0a2c6b944119bee10445a741719cd635fc1488ea2804f009c0b840cf879e3d92061c0c3019d04e63dd8d61027235b23efc7df02ee05cc6e447df9c2e05f46ca466787ce10ea065c0cb0fc104de0fd87de819704dc0a18dc70cce377a061c0cb0185033e06180cf018e32da0bcc80102e605e470148019b4e05fc71f47f993ea2fe448647f79a82378a3f4cd1b0fd236ea3f9cdf902fa3b0a3f4c1911ca11f963f28ea91bce0acc74247e58fca37641568dc28fcb0abc15a8e7c8e2f0abc15a8e7e83b71c5c0ed4171805605c23d1c7a31a251f8609b81431bb11f2e67e817b1b351c0e0c18cd8819b00e406687ca83b7076c3818cf50322364a3c7c13d0f1d07ee0fe81f503f607bc73647df8fbe07be0f5910503dd1f7e0fb81ff1ccd1f2e1d78b12845708ac486401b82e6006a3e4cd3502fa33823e1c46f20bd16062b685808f671dd4525870f14811d8e3d987628e9707fc3a547c19b4205f471747bb827e04f409a8daa8f6f32dc3318cb88f671ecc0ba817319951ece6b08187199d1c5e3818717030205f466c47b1830e372a3d6c209041e0aa23d5cd2f0cc634ca062ccc30cc632fa061c0c3018a033465f40c3996a032472040bf817e030c3d542338466344a061c0c90186329a3d5ccb7017a344a05fc0c5019a02fc65447a79c2a198c70647a39b66064c72b4233846639323cfc18102f637ac65591e31bcd1e5e0bd817f1a611e56675817f1aa91e3e0a181371ac91e2e72086631c8d1de66bd86631af11d3e6518ceb237e33ba3a1c74f0e86332a01dccdd19e600ec67447779a1236a40c98e44852f0a5c0bd8dc88ed31da4478870511ed1dd6385923c8ed31c0438588f28ec733346b5817b1abd1d862fc92c500fd1d7667f875b82f6367a050ccb101423802214c04508511d660c1817b1c05020e041818302f632ba3a7c17b0302359a3a5c3b922f91d0e0be8cd080e31cdc03847418cd2332239fc9cb0e1a2a9a39cc6691b211cd61ac82a120fe08f401391c083e7183c30e841883df1cd40f981fd03de3a020f9c7351cea07cc747473583e207fc0fd8e768e670a341488e688e6307dc8eb472194022a1c517881316351c5e6cc8e0902f633ea381c703031a05dc0c48cda8e07076c0ba817319c908be109822f02e605e467842138e0608bc109470399ea364c0c98e128dfb121c1fd89788de70ae44c545e589f21792362c4fb1eed020613b808112da1c3c4b8408184ee02044b98fd312c61b144ba8f4d106625944b5844b123241244b346c584ee1c144b8408184ee0202327c1d50a720e4432746c38e0a25d233fc70f125519de38789c08ca309d43288661865e0cac48b465184ea09dc4a583351231126623784990ff1193e05886591ede1e543c38609123511ce0258472887f187430a843e8c7f42f47f4422f82ea08ba31bc07915b1188e67b8e0502f63652305cd691ade05ec669460383724a843c045ff88d61acc814442b88561c822fec11f1c2205cc0bd8d028beb086c25345ef82be485a2f2c52302be1e7c81d45e1809e081c03f45d18f0226aa08cc2730231171e326864b0c8e28922e1c0d71fc1170622b845500fd168e29a853d131d14b62968531131916062c0857f1da1) (ReplayFast.packedGroup 6 0x5dc71781751a8905de0bb81811a010d7e1af8d88870701e4831435f9b0e12042418d82847308e44f1435d92e6251c184891086730ce4199894a868f01dc23f4337828e1d2a18ac30d061e24ca17bd27f13bd0ba6174833309ba0c3c28142e986660cec50e42e38afe325a16ec5a50d9a09bc91c8ee4848b1b34122429785ba3b3a147c28f052e15942b68e5a85bb15d42bc85711ca50a3e2b0828e852f3b5c2bf8e5e851f15c42bc8e5c84a7094c4f04281934e13e44e04279a52a25c2129c9ab12ea0ae44b0423f80020fec1fa8b7882d706340c88da2804300041d983a91915007e010801f009601340b581c4847326ac489894913120b244eb422f897a303a09ccd17027237fc0bd8d5a8427272c40d8ac8836706cc109851702fe1c0a100c0c103f71c3c0fcc70913c1035e21b80d683df07bc4e78535137507be2918529138907a66718dac8117403c04541b382ba08ba0d6c13f0e6106ae195859881fb0b7407e41978d5e175206cc533032d006e06c801a833f208c0804193840206aa0bec659226105c632c838c827305fc0c18cee826f05b40fd40cf819e28b451884fd1455045e30b86210889045623681a4821746bc96e878e81af035c96d41018c3a185422040eb83de04da072c2af055a3712067c0cf09f2141c51e40cf9472140452040c59d3e159c76a40c3866e030c55e83291551030e19b8a4c814f2bbc296898f0a6e26b201dd15d0075023687f81ad0589022e7e181e904f20a8201ac0351e55020e314862f1219010608a82c6807f06cc01f403ba2ca2b6a00dd13f0f71002e00d800b0dee185436880408037006c00580c48037002c7fc803b0106029c205808b082642ec207801b0df60d241a6833f0272342c061810b0466480424b823d01ca198c3d1860b0fee05c404691848187036c1e782111e8609a411e85c8814f002c59e803b0106022c06d909d0036002c7fc8853014e042c054c3cf1b61023639e879301d5022e0058b3d00761bdc30a86fb0da2020c053808d0116040424b816b05ee13ac34540a7881605e2046c00b167a00ec84c801b0c45020e00586f70c3218347fc8b3d074600ec84c86fb00361b8c19f808309e207ec117821300be0d1c392839110b5020e045816d08f205a200dc01b0016045a00dc01b0076002c83c85910106022c7ac816d02d20f8c23c408380163fe442091b7010600ea00dc00b1ff200ec06c80a720ee023405480cf0be218f400d8246815300ec06c909d001646dc041d0bb0151017e4c589990a02263a01dc00b010600ec0a786f7167a13441e3817c8077020c0058ff90996212401d80b70166197c0618fcc8077017c265858f0b22156c424842700163fe4420803b02e5017e0058ff901062104265805f047e16740c98453074608cc68586bf136a27644cb84931255017e0ac91b700bd064e2ce84531f09020e0058083018b40dc80a408380162cf404140bf8d7e2512041c0c503f2132c2ad81930016214c7fc84271092210401dc269044e02fc11986630f46182c01d813d033e1d34395809d01061e520fcc00b018a045e1a886fa818b002c7fc8849108202dc0b9800b109202dc2658ff91082109c9618159236e164403f80c50e7221741e386fd022e07e20b9c1730cca08ce3ac8e6083270f2c92940a98ade045c054886882fb186430682530832163c0be417382e61dda0becef925b505e62c7845c82e71e5c1f78dd0822f198c3348e9f1ba6064c699410b842605cc331817880370d2c37d400b8016466c00d400b8016006c085884923d1042e265858b0a86006c005808b02da05ac07f810b100a0cfc800410b867e0c541ae403b995a05ec654400b8996006c2a18f510b12002c2c1841722e6132c00d85430b12002c2c1841706de00041e390b302da1d147d681170da218ec268862702b60f8419f8849084e0d7c82182688017002c00d8fbf0995002e265858b067e00ec2a48f7f0746160c2a1855b09a6006c8d391811fb2002a01dcf7f079e36c43bc400b817e0cfc1198743050204f411c819f0e9a1d4439587370f3e00ec82e835b041e0b9414282e30216002c3a7403b827a0c4c18a835324221f2401d817d05c60a3c68e42818cd219943f9423984660a5c3d542338fd2198c1194031850200c2050c3350c9d01ae53e80b11425006e03584cb0b12160c00d86d110ae010202fd221082d006e2658549003642642c185890b1601ac36884271092028437a8341202a188c1a482691de208e402f81fb0ec61f2c24381d7934e02d638589a8814301ac26585490b1616242c1801b1092109c84c81db233e053c8da83c705d1017e90e84048037132c2c185890b1615242ad806b07e21d1420b83c707ca212426880b5029e056c05f81db02e6188c31b8349044e43bc02f86631002075c1fc874d0e5602848c9801a868f04444ce42e9a4661be20e2c1c51711094e3068f8282e7094c0b981750eb505ce67f817319d502a605487b083af346c70a81871b75032e3ba85fd152d02a633281871bf101ae03584cb0b061b9c26585830b1215242a1811700d63eac42480a90682405405b81fa81533dfc1ad8841019602a43318854822f162c83c40f388de0e0a065c8192112075a061c0291f1d01ae1c4815500d6132c2a4858b2372045c0128f730ec102a641a8e511b7606243d3406b8712))) (q (ReplayFast.packedGroup 6 0x446c64d8bc7090a025e38289a6808f1c042d785ad0be2000420f84110701003e0238615001e08140b285ad0c1e16bc29692a7012e1b9406180d38e021042061c1f3000232545c083f7016f1c0421540978c2a4a9c102858302ca0d2488d8ca10dde31ca023c615001e160c2c8861d0d0e16b42d98047012e466c8b8907b0a5a41fc06d82a1164e4b041a6909903b5025e007860f008e1b9430a820502ca1a1c2d685b30a5a41fc153809718961c041fc4097801e185410280470a5a16b42d9907f0d0e0a9c95380db0b061874107834d02de0b9426392c10b5e025c13f80ee812f1a1434386d32236029c6504047801e160c34285af0b62011c0aa917120f60c7456a81c1020201dc0ab8848808f187c343852d047621bc402824106920d4c15285130719008e1ba892e802f000401c80031625003e307800f002e008c3724017801e183c00b8047207e451a023d1710a5a183c372831f023a01ec92480e4802f003c2878513002e183c372831702d9005e30786e50a5a08ec18f835306920c943dd84f0801f003c8b88096801f005c04b9103002e161c00780970046185437b81650c3e1a1c18180470a5a48541a88359054202dc382883e816f185437b80b702c9011e30f80230d0e0c0c30a86f70b5a16bc125881d053e29bc1a885f12266030c639866318d9003e00b86870b5a011c00780971df61cd42964097802e161c04b40b798ce1bbc62e40978c2a1bdc0b2852d06a2034c20f400f808e005c30f8687001e471428680e106a214b2007c0170b0e1a14255800f02460544000836f0b5a16bc2d885f10a5a10e41e890bb02020e92023c01700470d5c296400f8d0a12ac30a86f702ca1a1c2d785b10206008c08083a5068a003c1f78aec802f02dc023809702763af400b8efb0a5a485425140178b3e02dc04b804702763af412580171eba3ef209dc59f03e6187c343852d0a32150c274853f02ca0c0c09d921503120f0c192883f18960ba437f9089037e261a09dc68723120a8c16d90f0816f011c0f9859f016e16b42d785f101cb446c11740d58e021c144ef4047812e03542d685b3008e3bec75e852d20fe128a023c0d5012e0ebc2ad86870d0216b42d785b3000e04ec296907f060a29bc15088b5008e4bbc899811d01ca01ec11381bd091a0db488d845e860b0354884852d25de16b42d9907f00020dbc30a85af069a1be40b28701125e104441a89f481ab025c06a86870b5a16cc2cf84e90a5a41fc15392ef060a312c8998944860b4804343834d208605b206ac0970c3e1a1c18186870b5a16cc296907f054e4bbc1d8911b107e41f43858946812f167c18281f3012e02de2748518812f0c142cf847d03e6131428c40178c3a187c00b809701aa281405b44c58b5e16b42f881f30a8605948b8822f05e624ba23ec1f30b3e156c00085190a8613a40b292ef2236326c5e38bf70e0a1312182c3050a5a090406d81c100f211f2182c5ad0b5e0c144028528860b187c343852d047609041a982a5060914b62d685af0a5317c41dd4429890210a2281c50300010c9600085ad128224e41ba89348457187c307824700020dbc2d68c65188a327c61092e504550c1619283490609145e60b855689e31a1c15284f12219142664f85731935141e4ce911508bd0b8e1718c090ae2302a171c57905c5031e0018bfd018e2d9a281c481090e2f0226cc0ed0a110e069768c9a837b000401c8f970e3e0e043aa8c1f186606f464d4419800216b446088cb06ea23521d4c3a900010f0e40e800106de187430784190b5a2dc460a8981126a06e448043b198c631a41e18bb68277157c09d4147828e136460443af80020ebc1d88c8c89fb11fc7b88faa89e300041b79116833f2c3c5728b1d075a2c1a068c0d1033d051e0a3814517fd003e007853d174904ee604813b1795011e0238045179d13ae5a389ca89bb173c46b44a385b6128a269c2410369019e03480670bed0b3606f8268858f0b3416344d1897a1b0475344bd8d7e1af475244bb8d7a1b0475743a987520ec464244999a7a37840c38e2881231b04048439f9e2a0e7a096c12d025e00ac07d8fe4892f08847fe44938e0a4b3208dc11b101e37841598e828237203c15782ad1b7d039608e811b00e6473a06ec71701ca376a047c0dd011d0ad66b28d75056a35f223fc00117862fd42628c9688f327b44f789f3057227aa0efc5af03bd0a2e3998d71051635f2231ca31142e0ae450e4125823a046c83d812485970b2c16381b11f39110638282d0886f1704333442b8e0a2b7a209c3910855103e10b83d90d96103c33986791dc21952207c3d90d963cbc23187f10ce2211a052c2170cea02921fdc66d07f5102e59b85ed160d10163f184c287f719e4338867b07c213921fcc70514d90fbe37f8aea87cb11bc352852b07223cbc24c87f1101a1af4410419383260a92166d22f05990f863668606879f1af435f8eaa878f11ac854438d860a0c920c7cd0d031e381a0f9c00106de07ca0c8c191097649a20c8cfd7164106263439215054d05ae0b58d471bd6061c718416b82d6340c0c48cee830306047078e4f031236d20c6c191031a37a40c38d44831b06240c68cec87130e342c08388871b160472e85691ca505de0bb8e4f02ee383c0c68d148323340471781911b410e262bd85651cad060681087c082ef) (q (ReplayFast.packedGroup 6 0x3dc8e281650b1a140c11f86ff1595005e001800d00020dbc30e860f0b5e16c49778c9f0042005c20a8f550b1a0e7c03140218006003430a858b0dee03b402340178002000c006801716fa017c3dc910301e22fd45ee803b07ee323c2c6818b1939005e001801b00bd000e001806500d2005c26a8040803f407489c4003803e003401080170006028c00684cb00020dbc20a841d0c2a187434284ed081a152c0854021802e000c01085ad0b5e13ac01d850522290086001801f002e003426591af203a44e46078021192a3b9c77684d8804300041fa85770425000e0068c0b0006007c00b800106de132c8d7901d091a0084021807f0796105400b85af0b5a003480e9139193e13ac6478001004607641ba844907ee264c0688b7c808700040069139193e0ecc01c85af0b6604cc0aa815b029e2f0c62c8bdd01ce07fc13182ab0566079461a4023800216b44c2837513a5008600f89a7002e003480e9139193e16b42d78b02803f003400b85af0b5a007c17184ea803f4bbc0068017181e142406040178d0a005c00f80210b123de496140218ab6008c006806700a2013c026800106de1854021841d00c2008488a87150902422c25a40218042001c000803919362f842148c8a80470b4c0338051009e013400685af193e30d4643851509b9007e00b800d00020dbc20a804d0096022400f803b07ea301c5ec817b1739007e0258051087e0034000836f082a019c64a8ba707ea0eac45f4017801a03b49778071003e030c006800106de187430785af0b62008c7aa839f0b12185437b816500021a1420f8487018e055400b9208818f16b42d780d3178d008e30a85890dee059400085ad083e008c05b40c38c2a007c03885890dee011e0238164807716bc2d6803a80e300342ce92ef003e0224006800106de10540618071192a0fd405b81650a8e002a061c01f25de0224006800106de105430e85431ee23bbc0b2884900924274061823f03b1022600692ef193e198c64740718b5a16bc208911505e6142c2808ad280c7003464e85af0b5a17c464f8c970d0a12a4643848f0789017e2d785ad0be201760068001192e327c8c38bc280b716bc2d685f10002011c20f848101a6326a023c5af0b5a17c400680d3193d007e006859b0b42017430a80470a8e435c00f917100e1007e006859b0b42011c30a86f91e9a435c2a3801f00ba187c02f816d24323d6c038404780ba0594023917102a6016c2d785ad0be200348b880991f56018c9228f70803f00342cd8615003e151c86b8f4d0df20bd402f9171001a166c2d0805d00e1017e006855b0c3a16b430785af0b6217c4044838521320714844913308fe140c02f8b0d222a2c141d68b1a811300347d584fd192e1af464f4071801a16b42d785f12236141c04c845f0221007e006859b0b42017400f829d22e2054c02d8063801a16b42d785f1013244cc024405b801a00041b7861d0b5a183c2d883851eaa44247b885588093490c4ef401f808e0592006c00d00c6019400f91db0091010e026805100ce0b4c20c845f0b5a010a00fc00d00ca01a400f84d500930034020c2d300ce014402685ad0b5e21c4441887b10fe178c22f401f801a0104287801e80871c5417988e480830034025804d0c2a1da486b8fad0389005e8b884b0801f403496a400d801a003c30a860f0dee005c3728df2802f183c30a92ef001e003437b81651be6414c81f83172236005c3778ca0802f16b400b8707138e242c49f929912d9005e2d689d3121e09e44a2400d801a183c37280da801b005c1ab80170476003c024800106de16b42d7800d06a6010411891331396274c4fa857f0782326a020c01706a608ec00780490002446c6078c951846316c893814303ee0102006c0db001a0124021801709a6003c34286870d02022406b90570885010e0078049002e000488d8043181e32545c0912703e60fdc4bf4043800227ec402823b22360d4c5e38c0f192a2fdc6118ba718b616ac02181f700e1012600b800f24923d7c00b805b254e003c42c80c0802f036c063800f0c1e4bbc00b86e4808321d406640178c1e446c00b8c0f02a20d2c6398355207e316c83d8efb22662f8402082af12b9005e88d8c4906e60eec118805d19360ea464581450afe012400b40c78c1e036c06386e50c2a0d2c37c816520a616b430785af0b6617c488d8355207e073c88e87051289031e06d860f0dca036c00780c720a615ac2d6860f0b5e16cc2f8911b00422f1c6248c0f191604f40248317207e073c61181f5002e449c06b8fbd174e05d45fb40db801e219a063c00f25de022600080c12236326c5e384850e1e269a007c00f0c1e031c37280db0112016c30a85850dee05942c780e0818f036c007808900b616142c785930ab608ec1a98147226645c402d8001007216bc003815314de02bc45a8517068a3e5c59992612115022600780db0b26163c2c28089018e16bc2d685f10ab6000401c836f0c1e16cc0729053037640fc8b88147024a073c07580af0ff20ea489b8b1281cb163c30a85850dee16bc2d685f102ca0386070850d08a62cac20d40e18b1e161430a861d0d0a45c428c815309ea02bc0c290a3088a3daa044c61f0c1e06d40448247053e0d82044c1b522ce02248fc831d1df606ca06dc00f0b1e18542c286f702ca16bc2d685f10002) (ReplayFast.packedGroup 6 0x135c197815f0a46044487d83231db613dc031851f08de1fd44168f7b1f9624c2088c52302be042c17384d702da19042ad855502221c1c4dc84b9099638f2088c15f065e086c4da89e10c020fcc7e584f723fa2512085c321021607e42a88f05132e149c4e9410b8642086c085855121f60c8c78284f702221fd47bd832f02be3f2c49b8527128104460af852309c640e44c5410b8ab6135c0f7870724ce0cbc085879d0e32119c4d5410b844e086c7e590268207040433f8924820343e447c40f79f8612b2020c04113721a944f0405f80be0d7207ac183031d03c6933897481cb035c072903701df160c00340d7800e035c2c18f5901cb1b5c02140d7800e1c04005825280730ce401c40d19d7a43c415140b986ea008a057c0b10ede1f1480c866904b101be32e8ffb21d20e6c837847507cd00760af869704de0c2c36f801d1076182494640478d660342003c007008e01bc04cc5130a1e02644b5897d133e1b344e082b912aa3d3481b92b100ae263c26f851d137e17d44d640998a2613dc04c896312f2261415c894d1e9a4ac402b897709be260c057897a813313dc05c80d724ea1fd47bd87f10c5a026426f40d79e9a259412484de81730f5c4b3862d02be02e449c826f20a6241418483fb102e191c32589a521c6262a05cc323071e4a8c4828951134606ac2d2879b1eda193426f40998c9a0092037c0072082011e00385130a1e011c037809900de02e429a80d6808f144c28782d11f3e026416880d705a214d402340b98172035e38289c081731c143248971134e0ccc0af8f630cd6379426f406f931227844e289ab12ea057c93a92310fea275c7bd8f0525460c1c190894920a2244a023c2d1008e1ff404b404785a219243f88719109e1c144d389d31e060bf44ae8215209d009610d903d0cf602aa003c0e5008e010c003858509ee40dc06b802500de14343ed8f6b025d01be2c284f7206e035c0128f851ff245c428c8407016602e403780ed016214cc6ac8d051a9a33540af848512cd03b64a786f312c902e648f89190572245a059c92b132e02c405c40259ff2115432f84570aa22b1c93c9089025e04c403c802d004a17e41d080b301da0f4c22240ed81de3acc037852f01d903be4ef89d912e224ac4da89c10c5619342d3815f043611bc25240ed8e1626da075c70b12e502e64ec895d12e224ac05c89c081af3d3406b406f8e16270a031c9b512a6267415c8968808f03940b6850d000e1614021816d206e170c0238f5b1e0e15447b54047a06e3fe41c9804700de49e423083cd04661af44da899713b225744b880631255039600380430b0a3d62070ca7f15f20754513406f81c601bc0b940299e7600a206dc0470d82342a06bcf850365023e71e86c11c490006000808e81ab000493740d38002090a066c0010c7d031e0008236816f0004875409580024302034c001217901960008094805f0004313400780ca143401789c3133e01a42cf85490a8e26b4003896b02da02dc4aa8341018e12dc4e040b785722702003c59f0a8e26b42a4898f067e02dc7bf8955137e24740038f3d04a101a62868701138900be032850d008600bc4d484f70b3e14742a48547133226dc92d87ef0fae01a40b689df096e31bc22c895f023e0d040c040698b3e151c4db854913320cfc05b8f7f12be001c4ed402f8086167c2a3854900ca143427b80d501ca1a5c0b680cd01ca1a5c01792b101a624ac49083e5125100be06d865913ce02c41c580690cb63fb42ee802f005606c423d8f0a80d3038403489690572254a066c98d132e035c25b80cc81cb262c4ce89a712ce11bc352868d07ca417c4d292b112a103861c8896f1676256a06dc91912422cec48b40d792ca263459d894e81ab167c2a3854909ee0cfc7bf891d01a71c2c2e38997016201a2068c5a72062108a066c341018f05dc40381808187001c79e882080cf019c05040b78686088c13e834325b2416c7bf882b058e0e0c0f140af8722279a032c0650085028e385899681331c144c240898d424a72014c029005e0fb4218407186264022034c9b50ac62762033c1d5001d01962cf85430a31003e33e800e80c709cc050405580aa2d12030cd351a4a0acc672405f862a23fc18588fa80bb12ec1e78ec480b712f42688ebe80b31c2c4e0405595762cdc5539011149501463578412809301244dc852f1389012629a853b1359011e0238db7030605fc67640479bf63972022c971066224aa021c0d525a5010635086ab136900ee16d9044807313344ba40238d3a0b7200dc4f900350086292901a803f1a74143401b8d36144200bc52b059d003e3578f38801b14041ca40078a7217fa001c69b09c100060068001002e01540014001801a000464f801701da0162000c017003e003464b80170006000401c836f0c3a1a1c2d6860f00361074809800f193e017c3dc9149022645c40e08285000e2f7418e8045066e1cd4115829f18b1003e000836f001a1054007800280370034001800125de327c02e917100362df401d83f7191e054c0578098802f005c001800d00020dbc30a860f082a16542c6914d0dee016c0b24017802e000c00680010c2a187434285ad0b5e00842c5859525de13b437b80ed01ea059405b83f5192a1bfc2084021801a03b400680170006185430e868500923eac7b890d709da)))) (q (q (ReplayFast.packedGroup 6 0x217c57540fb944e48fc51a40f382be1dd42a888530a8e3fe407181e90992131c783843901e61c8207ac00100960d241a0833f06a21b44185830d0dba03d42a888530eea151c07d80e30b3a04e426484c7084a3af421c87ad08f103ee1a8800700d205b40d940f586820d4407a80d70ee903d6000806b0dae0d241a0833f06a203d442980c710cd03d618586dd0db603d407bc6b30f8503d609b808f127503ce7038e2119f203d4360817b1c5a38ac0e48d9681cb14bc079406b81ca1b5c1a080cb01ca0d04035800106a2097c19380c701ed01a60348f3481db086c0af80ec81ef1c2c50a8a9114fe2ad454340ed88de03b2035c0fb1ff2039436b804b069a0d0419f8351021649e403587db019600a6238835101c6131c8ce802902ad01ae7fc804f10a62a5450989cb151629f403585391a721b0407b410b81ca156c3ba40fb81ca1b5c1a08543019503de21080b10722214c6ac83a31aa103b681183d90fda1daa072c0110682257a069c54301c503460af853307b21d1a063c5510a92013a000c341067e00044a5404f8016038a000c04f06920d0419f8351064e0004002896f018e1dd406980d101c7001c2cd40d18e16075412f800b0aa2214c55780b101a2348c2c786dd1a55034e3858a1a818f0cfc0008341000a0d4402780c701da1dd402740c7a3ea1dd42a38549240e1c2c4b78a1b04aa2abc0ea80b11a4d00061a88349009e3fe400085d9248e080c06980f7077e031a069c26901c603da000c351009e042c1088351009e3fe400091d901ed00061a883410692013c07d865b0da20f3490780c71fda070c10f80010499031e133865b1ff21b442198f0f24a6151c072836b1fea034c063862482173ffc07dcff901ef1dd4076c54701ca002c2d040d9840603da027c011009d03460ea825b0cc634a2027c33f12e5012e19f8865069a0d241a08351064e2184962804f0096228c15c8898809f23a415c88cc8097086c13986b103aa194c068876d0ed61e1477482bd1c16013c0259273030e341a068c35b06c20c9c7d0404d809a3eca05dc4ff07ae0bf410a8fc4814b3ccc1fe40999d720d04144929304ea0b6c8dc8192811f04c407d80d080db0864088403f865e0cec4ba402589b60de2008c06d0016023c4198025002201b401f81030cb60a24820809921aa43ec7f5865904363dfc1938ff90a3a018c05880a50226177c923817d03a2111c12e85a10eda06743c280d9203e2552052c95d03362702047c025084201b401f81031ff2147432d82892082154c0608fb100c61c3c4c2895d134e16a409086b30526133a012c03f0cb60a24820802521c603b44cb4025804a050c4cb4025802249e406080250ced004601f904112e2023c4b290e30021023e820905311fe00fc03689690cb60a244a5897102063dfc1938ff90a3a20bc3b687d7017501b601f81031efe0c9c7fc90410aa2151c036808f12ca25b4829844d11fe40643b8882e811f00fc7fc85470cb649dc2a8808f00da057c01f810304363fe42a38f7f064e196c144802512ae1ffc057879a80db00fc7fc85470cb649dc4e0870f137500fe052803f00da047c4df92a50215047e036803f014a00944e48057021501b601f80a500da265432f8289021501b601f800b13b201b44df89b30e1e272408f89d10a560f6423786a5014a410404c815f21aa139c4a182450fdd047e01f80a51fd6001c0858587206d01b6419870f139100fe01f80a5023e086409985a70d9a191c317806d0aa2040c09e894f0cc216ec41789550ed647bc76f83d5129904f608185510b4e015c952808f0e1e16ec4dd408f932200944c7406d807e179c08f8133014a01b4047838f0512197c081893704c205344c98feb027a050e3878990827b410404c408f801641044a789530e1e255c419921b0a9205b44aa810302be14bc130808f069a3872036c11f0c5e191c01f80a5043204cc2d386cd00da254c78f88091dbe0f640a2406d823e40dc28e800b007e029410c86cd00da267425389790e1e3f4c060406d823e040c13082890c1a40dc1c78341007e179c05290410e1e030404c8feb0dd217c403685a106ae45246bd8e9b09063a72036c10323ea01b201fc0a5023e04cc2d386cd12ba18bc1c78289128a197c081826f0612265c0a189b50d5e269c34f846b027a209c2ef83c10ece00fc7a541438512197c4cb81470205047e08f8142828f4a942dd89c0827b169c35783c71041047e09980a5208204f408f90fa828b25544198122827b1b3447e838f206e0a2447d865f0d2609bc481813d120e015c2a6890b004a242209ec6a30b4e3c7c404882508d62412099c1030266029409e8143a0a6243a09ec32903aa086c32982732566174c2f3813b902240b438d818704b904ce0528103065204ec0ea813282770ca410c826104ae0d9c1838f0513a504ce2e98f47102504962f383ac814b41044b880a502471c3c06040a5a08225bc091894b12e2259c348905311fe18bc2f3864710663f4c4b589630d9611b41eb810303aa0292091d04112e20a2430686e3023f1c3c04c80c08227044c4ac82b91345044e08982b912624a5447e411392724a54482410b93b2256c15c89a4804b042c081870f0c9a086c487862f004a261486789a7128a044613783090bc9009636287f10fea3dec012410b8206042c10d82e70ab6) (q (ReplayFast.packedGroup 6 0x25d200fc6cb08da0e7411684ff034a1a741eb80190192113c1da86450ff61fac91b88030fa60edc03e801f09861f9c3d48710803f0dd431482c90e1618c48bc801f0e5a1244202407d88da13fc1ba83b70282122203dc46d043209bc1a782f10f361e747ca87191dca121c272407785a2025c7cf844113a611042ae92c720a627042d28f9f01060b44324807709fe0dd429a87fd1fee1fc438c87bf0156213c10a82291e06413c4fb407788da1a6c18b8ef113fa288413082d1062e3bc429a89fd0b4a3e7c0418a210676085c0b88ac3022601fc03b807b00fa115408a810b018a1aac2a28ace822b0b44510833b0c921b242f8842d0cba0ddc8278a7b1e0621343b78f4904b20f4c3b9407f8b4a3e7c18b8ef105a21b2403f906d0216213442585df244617ec7ca88270b7a083413582a1128901fe35686a90d5629ec56e8acf067a0b7c03f4113862e3bc451089fd1f3e0b4431b857d241a042c35486ab15ba01fc567410b842e0b4419d83171de241b441c884d03a23e5440691ad15ba42dc18c8a7b10522512080c121129503fe27d84ff134103ce95f8493257e2c5438789e081330bf43e883b680df1f844a2406587b61594037404d80ae0262014c39b0a8a00a402684ae808b0114012832d0085009602283170dce01147cf802508a20b4403284b309ee143c8298705128a243c4e98985138206e42368002808b019407990e5005203fc0809053008a27844ba899b1226042c2878513138a09244c4410ba1aa3fac4a489d70bd20faa022c0ff20a603cc01480650e0a19240808997008a243c317810b09ee143c08989c10dda103a089c4f70a1e0b5c4e0410b92e2086486a8feb251e251423282d513a503fe07990e5008500a62a2802881e703cc07f89151fa6010c059c0570aa202ca07fc0f312e21b344ec86470b4e01944c2862d01fe042c27b84ff1fd643ec4e089d30782243c29f847109da191410c83d30f5d042e03284b30216251434f826f13b200444f086a90c8e169c08989c11246143c4cb8feb07aa112c4e983c10031044e366846d07ae0e1c3a98f6d13a604467a0890e8217435426d92a309ee27044e983c1022903fe4c2862d12e21b342d389df01fe257438089e10a8e1bec2a88103064e4abc4cb40ff80ae010a079c70b01e6276c008870513b903ce032870b01e6169c35180ff122a0ae436686910e0a03e40088513219e27147f590fb129211b44eb891304de48e427940ff8c8e169c032870b01e60ae4259870501ee03e4316801101fe271426d853f08e2143c27784ed1292207c87d815d07a609bc1838817122503fe008862d0c8e1a8c2d386cd0d2211b427f83d724e2275c951894920a609bc344891281f3257c02b89e281ef261c07ac011131103ce4b980110d8501964d380971356004405a4029873600a2018c06500610086032802081df019417640ed80ca089206dc06508b5035e0328b1081a7019421c40cf80ca10d205bc4970e8901ce2d384130ea501be31980ce80d32144836406580ca221400888830e0a222a032c70b110500c607f803102d100a6069865d209a205410380291d9a053c037806508e6045c03440658876188405b4029a09a484c341865d00de01cc014843b087a184403240298d06413492784bf07be18ec01440d380de413440a82070cba49747e684c92096170421d83690c223f0c2e4406fa09a2054103865d24ba41c409481df08ea132421b404da09a2054103804d024e170403740cf88da0f5c7f940c782be11bc139832b01ee1b6c0e540a98b0e03ba03fc815209a0d1c2f0406b9c46375c0c38d3480b303e4803405582963af4095827b054500be2d189c50a66266a014c65d102a00bc2e281ae8043068c0d0807e801b1ff43f787cf1fee0a441db400180220034193833f068200040358021005201542318a4a80ab097c2a8805504e6086c81e879b0ede408c57e82b915c901561398a3d15e6086c811876b1dd240ac7054029802200a4010800d00d600041a0833f08161acc090909100b213dc7a680c10322149424d80550faa0ae42318f571dd220dc587405980520d440638011004200341a0833f0816424403581210d6600a432f800104e60d4419380c109960644292828f052e126c21987dd0f12407c15d81d10bba487c02c80cf08460a6a02cc2bf00a900a60148341202a214c010800d00d6000419f835104be0c9c0b681b30a3a004402c402980220cfc010802906821474006806b0002097c193805993be0ae4587840b08c603b4572404b8816118c57280a1163900a61a8833f0682008401480e3018100a6429855b0aa605b40d9812f202a01ec883838880430044000806b001a00a4025854d0a9e03041a0833f04be0c9c20580a915fa292c59080b10cb200847dc9082809700a4060804b005249e41a08349000201ac00680d308ba3fe41a683510712035c02c801113bd035e80a919d0fb5034e93e89df01530ae44d4404ba4f2214a014c3510682012c2a180e31ff20cfc063802900150036006835101521dd40258341067e0d442a180c701ae3fe4014c0290fb502a6941800b01a61dd202ccd0b01b61afc0548232801b0164000806b04e6012c1a6834906820d4412f832702be03d480b879b0f3a3dec3b78719108a003407987750e16002c06380e30a3a19bc36c80fb05de) (ReplayFast.packedGroup 6 0x12601f8049007e0d4403292bd20ea00e402d806280cb0d5c01c80a90dce010a02dc03901520d5c373803902da150c02140398342002408e803f06ae0d641a8803900ca01a41328209040601ec02d406986a21bec166803921f6010a018d0011dea059c018406581de036c2cb403986ae0d4401c8f0500c900e6044807b00d216440d08009023a00fc1ab835906a200e40218f7f009202144a2806f09763b1201cc1a1023a00e202dc05b007301f401c80868113037c104920506ae0d443728064810347c403b407b86a21bec03d91f1008501ee1a886fb00ee010a034c21100d20d440324069a0a60b3202fc2ff0506401a02dc05f00d24af483a811b0016016c4a28a1514e60cbc04240698072021475080bf1d6d00fe0348081001206841ab835906a2047403d8103007e021e041808585161282041cb3f128901a60d0835906a21b4495e8069019a03f2040c35706b20d44418827d25160b1203ec6fb0152434203dc1a100120d641a88209011a414c0218069a57a3dfc09682ca80130d5c1ac835106f60022032c6fb008500261ab80090d9e0c8c16680950f590026021835100121bea01bcfab02d500261ac835700aa068408180090a3a057485182a3201209ac040865102da382c2a1853f1ef6094c020806880130d5c05486e706a2097c75d804900c6012408180a90a3a067412982f7011241b432b8037109a213c05690730ede1d242a2908303320404004406386ae02a4373858b06b20d4490d885302d61264035818d0dba1b044ef4037806e1b740b540498206198419a894a806f00e424c40358236016c4ae40338c9a191c524402f9d1203746f582b31d59007610480ce8037084406b40198032010c00c83f1005e146c0548ff90036276438589da8037006c00c802f07e2146c05481d70dd600cc4ef801d01f20cb45474033803200bc1f8851b00361c2c36380a90c5a40dc4ae8103165a086c7ac8970805f00bc4d380330e1a00bc4e580352506439419680b2806b142c00d89b50a7200d40819073049202c46ad8543138100d600d800b0b36150c4e08249020500ce017801913bd00be00d8019005e02d4081870b0492270a017c019016a0064433801b00321c2c2a19283003b26dc7fc903713b6257c2f380c280330044003c0070036007400c89e109261b9c4f084f70a1e27044d38f051e6e02944e94019800e006c00e870507aa3c144eb89ab0d1e17a400c84f70dcd007e00881fa800f006c325801d0c5a0fc400f84f70dc2001c017850f015200cc4e089a7002227842988f3719221fc40558317064217cc4b8402f800e0096060801103f1001e091801f0dc20fc428780a9006600940038011003a0d540178eb10d823b42012c01d003e1b8428780a900220fc40198321004a029c42484270e0a244c081826904c23a62019c179229a001a00fc01b07aa192c008831706420c7c7f5801f0d860f54325862d0e0a1b34489894913ae08642d287af09e5007e4b8890f128a27844e986cd04323d243cd929e8037265c00d80a30022266200ec44b0146112c4cb844b13321c14008899a80371c144cd4009803e26dc00e8009020626e47a6898d003626dc00fc011001226e200dc9690e0226e43158015135a006c00ec70d135d006e2a1903700c5005619783d90a66057c2dd86790cda19c433d923a80131c144da40038086000c26b807712e9000e4d58003002a2524489863500da00247e989ce802b26ac00189490c5203cc004c4d713c60f2400e4003935600544ba898909fe0dd41eb846d0006252434e822100121fc43f787191f2a1f3c421878109160a4434a801f13c500264c4800900361ff200fc31b0c823f1200dc5df09ae00bc024904d16a900564c480150f9a1ef4004801b0b7225240db85b7006e09bc00182270d3a0f5c4d5846d09fe419c1db807d09120ffc06482910772222438f872b22f202740439216803700543fd85d1131100564c487eb24ea26aa001c00912921a742d286cb003e26ac23680031192231c4ff8aad0c6a06e41378309043217ac01a8fb5255a08d40fe80330036027c084872d05320d3c3af877f0ef605847ca8ef70e4e16fc8308371002a06a415b824f00f500d6184826f037211b434e87670efa091414a86b715c100ce10c830904de06e431a846d0d3a1c8c396803300ca08d43b387650efa091477b829520c21adc158803480f717340ee40658036027a019c219061209bc0dc86350d3a0d3c1058163013d006e184808507ba01ea001c01f135600244a4801b0ab601940198889000500ce0fe81ff077a25d2001c14910061f4c34e807d09fe11b40dc8003072e026c0198ff70bd214bc9354065801217a4506401b8d3a019431981b900362c52032c0ff14062824032856907b5007e2da84d700ee08e2004c0091311004e29792ba801326ac116852f0d9625244d5846d073a13fc0d2869d07ae006406483b50c8a1fec3f5923710061f4c1db807d06ea041c04287b5089611dc314801f010645e439687290f4a49d404b800900260d94391839923ce174c0e9821c812f025c13888890e25025e34e85a50d6a1c9a041c9490b6a089c041830900fe08e2041c9ab09fe11b44a48645034a007c955869d07ae0064259822d0a3a1fec36584d701061a742d283630d721c9a041c44704de165c28c807f85a2))) (q (q (ReplayFast.packedGroup 6 0x3e29c8121168628f40ea8391001e0282014c035257a26dc4af8f7f257a486c81b8543001a25bc0148ab0801b3dfc006403586820cfc53a400d84fa416c111882b001a0b1a018c125152500a60928ab8804b09dc189808f01263392011c0b10801007e1ec846f0c561b1c1c880510fb2127200ec6b30d8e031c36c80108037006c3cd87f101a1006e10d80ae803302c4326842f034e198c3b6880b1041004e009853f08e2011425540138a7e2454238801b0a1e004c1f487db003200c43808988803714fc48a8eed218a01648ce84951e0d004e02c919d01c50046139832b08de1814009846f10ed0036831807903cd001e090852f1b49000e1688003002200344ba80351356001c4dc804108d6414c00d89130c7202e44eb401b8022007c06089ab05a225d4006803504de000c82986e50dc6244c183850f043227140789216800f004400f80c113560b4412989750012003401a826f0d261b340018007124600a44e289dd07ae11b42d386a30c8e414c3a98f6d1225003600e831f050a004400182d109b63c148138253138a25d44d589d70432008a001c01101ea000c00685131fd6275a006c00313ae000c03f8f41001a006c95180c11356244c036803480370304006890d219e2c640368a6a801b3ec44e240038006004403f400380221b5c07b8fb1001a433c001400d801203cc50390cf14ca499c13784f304320c2494b4009801200347788024801b0034004801b219e25141838321002225c44e089e102be243c4b8821904de27044d382f10f3a1c647e989cb05021482006cfb100130024012808112e100260068009121e270487d850f0049003600480111382003426d8200801b00444f089a7130a2514006860313a5003600889e1001227047f5850f25990026004800d130a0864951894504de3c1418385ef134d00360888009934e002423686cd002226144e9890f13c2169434d8321064619044a2826f01761fc43a986ed0ff900264d3846d00120864008898513a627842d2869b058625740068945063e008e01d8105013100362d2837507ae18cc10c846d0d9a05240dc80230ff63fdc378871c8013274c4d383070b4a1a6c0068219061218d44a28011130a2784004809912ba041401d400d801a2514191890e801b00444c289e10a6a003201bc0eb12e100d60418011128e1c2c4a240318032261a017c5dd2346176a010c2730436194c0ea8fa902763e4200dc4c100ed00263658118800b002406f849f06a200240028021005e0d6400d402f8022032a010c0090401006e07e82ca800b00140a88020800b0d5c1a8800521ee0aac792800506ae0d441ac8009003600bc0388039006a0c04155803721ee037c08d8031007e021410481cd1e0a40943d98df300c23e8c0588f7f0df2197c57d870d15ed00fe1a88357055600dc1ac811b0062375c73d800901be251401f91f700b900fe4a280e7026a0d5c1a890f705ce00241ac80ef1d564aac087873b0e7a1d5c3d0803f044e0c4201fd21123d639a44fc8cc480630a344a286bf0d8200c41598de901de37b201ac2ab006e43dc36a86130c36088417d892d01aa4844042806b128a046c35f8031056600d46f6403986a200140049043201a0b3201bc05900bd00160048005003b00441004005820600bc155835906a2007401c8f7f000a39ec0ea83511efe0d6401b870d0df2197c429925915f500de004877516950076081802f00120d5c1ac835104be007401b827305d61e6c3b7803f03a219347a2403f81be127c08d4037855637cc7bf800505f225ba00ec103005e006c155800906ae0d641a8801d007e036402a82a9006e37040ea896f1efe37ca01fc28d14aa1c3452b401d8012037c24f82ab003a00141a88f7f007300246f9401d8206007400d828d027e00bc06f835104be00e4159803108061cec39e872f0f260b640d681eb1cc619347a2876b1dd21ffc1348227047a014c65d4039851a370401a80bf1bd900d60f8828d027e03bc6f486c105b21e3439b875501d236648768ce5006a36f40f689f9044e47ac655403584220b34113823d195602f4852401d84e600bc00d82ab00120d5c1ac835101b2015415480371b8207c400e8ded01de37a404880351bcd0076146813f033a1afc16c878d0f221cdc0748e0b1b321e74876874919ca00e46f48159003a0b041d3810d195500e64e58565032900de146813f01ce0acc01880371d1607fc16c878d0e6e461201bc0ef1d0e02443f28035a41e071c7ff40318d7e1b0474580ef1d0d006e00d814b00430024771401b85560d641a8801b004200be19a810280430d5c1ac83511afa00847e18085128a1afc3608d8d01de362a010c35706b2036200dc2b5003635dc1598d6680370abc1568d6280130d441ac80df06ae00fc01c8049204a02a423490f71e4a163401b80590012006c4af870b12b9006e06e802e8013040c1a8835901be0d5c0d08009007e00e42c58049204a02a423490f71e4a163401b805900360474018833500c202c436e8947133202142a0820905c207347d5802106fe105a018c35106b2037c1ab81a1001200fc01c858b00924094054846921ee3c942c6803700b2006c4af895112620c3c285850111fa25344aa80d30062190c1f1837c803702a408e811b12a20d7c00d8034806f11a417f830101da0a0c05b9007006d) (ReplayFast.packedGroup 5 0x5407d8a470d5e0f8200ac26f0d3211bc3638015065e411c3cc8af8801b003c00087750006002c02689450d324ac41a08011091a001426b800d000e11bc297862b0d8e2abc4b783d90d5e007c0cb926500e5002e0038011000a003c31580030002285453f864d01620054539833f1efe2a841c884090a022a1a003c00f0eea3d340014005801e1dd40018001000a001c7a68af11bba29fa003c0050016004400787750006000400c854324f2289c91583350c8e001a00cc0050016191c008800f0eea000c0008a3b15e20cd490d833f000e2ada005c00f0eea000c000800b1682438c578400b801e1dd400180010a863fe493c8af8800b0044246800f0eea000c00084210a72001400582ab024200642a180291ff241d40118a46803300044e0400b8016150c54892b11681002e81b8ff91541001600885390842000c246800b001e1dd400085cb0722006c00c8543206e038c50a800520e602c46988d510cca42d46ae4019803600441c88539091a003c3ba8003000228ec5488341001a013455b8945065e411c3e38018803700441c885cb0a72192c210848d001e1dd400180010556048400d80671475006e2a18029000a41d46e88df10cca42d47014013954200744b74011801e1dd400180110042006c1a0801321ca00040594021800226d200dc00f0eea000c00092bd1369004600787750006000419689b4801f000400489de800f09cc211802103aa1e1c3328abe80070004004804280031c14000800300850006091870500061c2c00780010aa2015c87292bd00260c9c01d85e7000e0084549801b1501001e02b82e708c50006091800f0e0a000c38580070a861524018803900763dfc000902b0556196c015870b006a04841738011004d00ae097813100f200b401581e1005d009e32d800b1b42373401e80270cca00bc7f685d71bf90046090832b04e61a9c36686c10d760aec0088783248228f201cc0070246003c01882b90a92150c38280030e16172c2f3819e806315242a1870500061c2c3878035007200c401d40398a863dfc9588327142e400c00d8a928063172c0184035946e2bb401c8b28806315242a18031009a00d201dcb4314922bec01cc32f003500d64e186a5024a28a452c869304de0392018caa30062400a003c70500061c2c81b895f206e048c00580e320ea06747fc800f05ce1c14001870b057209cc00392790095001e173902b02da00d451b8007147900d619582732566382c5a18b350f3a14bc865400f8e0a000c0078033867e00da014c0130a86013a007c70b0e0a000c0918029107a1c14001870b257a26dc7bf921b133200cc007812513b5)) (q (ReplayFast.packedGroup 3 0x142978007003a0484359846f091a1dd400180010016003408180b1066a004c00b838b13b20aac3638ff90cb61774054802b03a201d415e8b8519de1e0c36c882480270004003826d128a0014001800f002214bc00e800b001a0484155848d066a02c400a8013067e009200ac001000e003c00880050a5e007400180090cb643cc01b400d955e433457c400b801e0044002852f000e007409086b30556123400180010b96007c5138aaf01c20cd419f800b04da2514189808b011e3702005c46f0d8e011c34b8ae2800f0044002846f0a5e123400787750c56000c000800700164ac402689450d3200340af830b04de) (ReplayFast.packedGroup 0 0x4400787750006000400480050a5e001c00e800b0066486a005c00f0022))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok24739 : (runProg 6 (evenMask 217) (s24739,get4 s24739 0) p24739).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit112466.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H3_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1.H1 := by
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
  have Z6 := (m.upC 0 0 [1, 16] (by decide))
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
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
  have Z150 := (m.upC 3 0 [1, 19] (by decide))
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
  have Z202 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z206 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z207 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z208 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z212 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z213 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z214 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z225 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z228 := (m.sepC 5 (by decide))
  have Z244 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z249 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z250 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z254 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z264 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z275 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z276 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z279 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z280 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z281 := (m.sepC 6 (by decide))
  have Z289 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z301 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z328 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z329 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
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
  have Z450 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z464 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z466 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z469 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z512 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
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
  have Z599 := (m.sepC 12 (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z618 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z619 := (m.upC 12 0 [4, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z648 := (m.lowC 12 1 [13, 14, 8, 28, 44] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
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
  have Z722 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z723 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z728 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z729 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z730 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z731 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z784 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z803 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z833 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z851 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z871 := (m.upC 17 0 [16, 21, 49] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z890 := (m.lowC 17 0 [19, 21, 25, 1, 49] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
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
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1090 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1093 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1116 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1118 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1134 := (m.upC 22 0 [23, 18, 30] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1294 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1300 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1308 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1346 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1347 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1348 := (m.upC 26 0 [27, 30, 58] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1359 := (m.upC 26 0 [30, 18, 58] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1419 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
  have Z1420 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1450 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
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
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1537 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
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
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1633 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1680 := (m.lowC 32 0 [33, 34, 36, 40, 48] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1700 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1720 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1739 := (m.upC 33 1 [32, 35, 37] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1768 := (m.upC 34 0 [35, 32, 50] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1816 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1833 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1836 := (m.upC 35 0 [39, 43, 3] (by decide))
  have Z1837 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1838 := (m.upC 35 0 [43, 51, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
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
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1874 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1888 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1891 := (m.upC 36 0 [44, 52, 4] (by decide))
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
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1935 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1939 := (m.upC 37 0 [39, 45, 5] (by decide))
  have Z1942 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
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
  have Z1982 := (m.upC 38 0 [39, 34, 46] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1986 := (m.upC 38 0 [39, 46, 6] (by decide))
  have Z1995 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2003 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2008 := (m.upC 38 1 [39, 34, 46] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2012 := (m.upC 38 1 [39, 46, 6] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2026 := (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2033 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2065 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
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
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2123 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2140 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2143 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2147 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2149 := (m.upC 41 0 [43, 45, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2154 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2195 := (m.upC 42 0 [43, 46, 58] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2228 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2299 := (m.upC 44 0 [45, 46, 12] (by decide))
  have Z2302 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2325 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2328 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2349 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2350 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2351 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2353 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2354 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2356 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2359 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2360 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2362 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2365 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2376 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2377 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2382 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2388 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2396 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2397 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2399 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2400 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2405 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2408 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2410 := (m.upC 46 0 [47, 38, 14] (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2412 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2414 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2415 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2416 := (m.upC 46 0 [44, 38, 14] (by decide))
  have Z2417 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2418 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2419 := (m.upC 46 0 [42, 38, 14] (by decide))
  have Z2420 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2421 := (m.upC 46 0 [38, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2430 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2432 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2433 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2435 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2438 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2439 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2441 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2444 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2450 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2455 := (m.upC 47 0 [46, 45, 43] (by decide))
  have Z2456 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2457 := (m.upC 47 0 [46, 45, 63] (by decide))
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2460 := (m.upC 47 0 [46, 43, 63] (by decide))
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2462 := (m.upC 47 0 [46, 39, 63] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2464 := (m.upC 47 0 [46, 63, 15] (by decide))
  have Z2465 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2466 := (m.upC 47 0 [45, 43, 63] (by decide))
  have Z2467 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2468 := (m.upC 47 0 [45, 39, 63] (by decide))
  have Z2469 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2470 := (m.upC 47 0 [45, 63, 15] (by decide))
  have Z2471 := (m.upC 47 0 [43, 39, 63] (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2473 := (m.upC 47 0 [43, 63, 15] (by decide))
  have Z2474 := (m.upC 47 0 [39, 63, 15] (by decide))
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
  have Z2573 := (m.upC 49 0 [51, 53, 17] (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2609 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2622 := (m.upC 50 0 [51, 58, 18] (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2639 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2667 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2668 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2669 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2671 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2677 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2678 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2680 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2690 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2713 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2714 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2715 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2716 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2717 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2718 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2719 := (m.pinC 52 0 (by decide))
  have Z2720 := (m.pinC 52 1 (by decide))
  have Z2724 := (m.upC 52 0 [53, 36] (by decide))
  have Z2725 := (m.upC 52 0 [53, 20] (by decide))
  have Z2728 := (m.upC 52 0 [54, 36] (by decide))
  have Z2729 := (m.upC 52 0 [54, 20] (by decide))
  have Z2731 := (m.upC 52 0 [48, 36] (by decide))
  have Z2732 := (m.upC 52 0 [48, 20] (by decide))
  have Z2735 := (m.upC 52 0 [36, 20] (by decide))
  have Z2736 := (m.lowC 52 0 [53, 54, 48, 60, 36, 20] (by decide))
  have Z2737 := (m.upC 52 1 [53, 54] (by decide))
  have Z2738 := (m.upC 52 1 [53, 48] (by decide))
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
  have Z2754 := (m.upC 53 0 [52, 55, 49] (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2756 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2759 := (m.upC 53 0 [52, 49, 37] (by decide))
  have Z2760 := (m.upC 53 0 [52, 49, 21] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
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
  have Z2844 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2846 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2865 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2876 := (m.upC 55 0 [51, 63, 39] (by decide))
  have Z2877 := (m.upC 55 0 [51, 63, 23] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2879 := (m.upC 55 0 [63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2914 := (m.upC 56 0 [57, 58] (by decide))
  have Z2916 := (m.upC 56 0 [57, 48] (by decide))
  have Z2917 := (m.upC 56 0 [57, 40] (by decide))
  have Z2920 := (m.upC 56 0 [58, 48] (by decide))
  have Z2921 := (m.upC 56 0 [58, 40] (by decide))
  have Z2922 := (m.upC 56 0 [58, 24] (by decide))
  have Z2925 := (m.upC 56 0 [60, 24] (by decide))
  have Z2926 := (m.upC 56 0 [48, 40] (by decide))
  have Z2927 := (m.upC 56 0 [48, 24] (by decide))
  have Z2928 := (m.upC 56 0 [40, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2939 := (m.upC 56 1 [60, 48] (by decide))
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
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
  have Z3058 := (m.upC 59 0 [58, 63, 43] (by decide))
  have Z3061 := (m.upC 59 0 [58, 51, 27] (by decide))
  have Z3062 := (m.upC 59 0 [58, 43, 27] (by decide))
  have Z3064 := (m.upC 59 0 [57, 63, 43] (by decide))
  have Z3069 := (m.upC 59 0 [63, 51, 43] (by decide))
  have Z3070 := (m.upC 59 0 [63, 51, 27] (by decide))
  have Z3071 := (m.upC 59 0 [63, 43, 27] (by decide))
  have Z3072 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3110 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3116 := (m.upC 60 0 [62, 56, 52] (by decide))
  have Z3122 := (m.upC 60 0 [56, 52, 44] (by decide))
  have Z3123 := (m.upC 60 0 [56, 52, 28] (by decide))
  have Z3136 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3142 := (m.upC 60 1 [62, 56, 52] (by decide))
  have Z3148 := (m.upC 60 1 [56, 52, 44] (by decide))
  have Z3149 := (m.upC 60 1 [56, 52, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3170 := (m.upC 61 0 [63, 57, 45] (by decide))
  have Z3171 := (m.upC 61 0 [63, 57, 29] (by decide))
  have Z3174 := (m.upC 61 0 [63, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3217 := (m.upC 62 0 [63, 58, 46] (by decide))
  have Z3221 := (m.upC 62 0 [63, 46, 30] (by decide))
  have Z3228 := (m.upC 62 0 [58, 54, 46] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3269 := (m.upC 63 0 [62, 59, 55] (by decide))
  have Z3270 := (m.upC 63 0 [62, 59, 47] (by decide))
  have Z3272 := (m.upC 63 0 [62, 55, 47] (by decide))
  have Z3275 := (m.upC 63 0 [61, 59, 55] (by decide))
  have Z3278 := (m.upC 63 0 [61, 55, 47] (by decide))
  have Z3281 := (m.upC 63 0 [59, 55, 47] (by decide))
  have Z3287 := (m.lowC 63 0 [62, 61, 59, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3477 := (m.bitC 16 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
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
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3621 := (m.bitC 32 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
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
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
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
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3891 := (m.bitC 63 4 (by decide))
  have Z3982 := (m.poolC true [13, 22] [1] 1 0 (by decide))
  have Z3984 := (m.poolC true [13, 22] [2] 0 1 (by decide))
  have Z3986 := (m.poolC true [13, 25] [1] 1 0 (by decide))
  have Z3987 := (m.poolC true [13, 25] [2] 0 0 (by decide))
  have Z3988 := (m.poolC true [13, 25] [2] 0 1 (by decide))
  have Z3990 := (m.poolC true [13, 26] [1] 1 0 (by decide))
  have Z3992 := (m.poolC true [13, 26] [2] 0 1 (by decide))
  have Z3994 := (m.poolC true [13, 28] [1] 1 0 (by decide))
  have Z3996 := (m.poolC true [13, 28] [2] 0 1 (by decide))
  have Z4002 := (m.poolC true [13, 37] [1] 1 0 (by decide))
  have Z4006 := (m.poolC true [13, 38] [1] 1 0 (by decide))
  have Z4008 := (m.poolC true [13, 38] [2] 0 1 (by decide))
  have Z4010 := (m.poolC true [13, 41] [1] 1 0 (by decide))
  have Z4014 := (m.poolC true [13, 42] [1] 1 0 (by decide))
  have Z4016 := (m.poolC true [13, 42] [2] 0 1 (by decide))
  have Z4022 := (m.poolC true [13, 47] [1] 1 0 (by decide))
  have Z4023 := (m.poolC true [13, 47] [2] 0 0 (by decide))
  have Z4024 := (m.poolC true [13, 47] [2] 0 1 (by decide))
  have Z4026 := (m.poolC true [13, 49] [1] 1 0 (by decide))
  have Z4028 := (m.poolC true [13, 49] [2] 0 1 (by decide))
  have Z4030 := (m.poolC true [13, 50] [1] 1 0 (by decide))
  have Z4032 := (m.poolC true [13, 50] [2] 0 1 (by decide))
  have Z4038 := (m.poolC true [13, 59] [1] 1 0 (by decide))
  have Z4040 := (m.poolC true [13, 59] [2] 0 1 (by decide))
  have Z4044 := (m.poolC true [13, 61] [2] 0 1 (by decide))
  have Z4046 := (m.poolC true [13, 62] [1] 1 0 (by decide))
  have Z4047 := (m.poolC true [13, 62] [2] 0 0 (by decide))
  have Z4048 := (m.poolC true [13, 62] [2] 0 1 (by decide))
  have Z4127 := (m.poolC true [21, 25] [2] 0 0 (by decide))
  have Z4178 := (m.poolC true [21, 59] [1] 1 0 (by decide))
  have Z4182 := (m.poolC true [21, 61] [1] 1 0 (by decide))
  have Z4194 := (m.poolC true [22, 26] [1] 1 0 (by decide))
  have Z4198 := (m.poolC true [22, 28] [1] 1 0 (by decide))
  have Z4206 := (m.poolC true [22, 37] [1] 1 0 (by decide))
  have Z4216 := (m.poolC true [22, 41] [2] 0 1 (by decide))
  have Z4218 := (m.poolC true [22, 42] [1] 1 0 (by decide))
  have Z4222 := (m.poolC true [22, 44] [1] 1 0 (by decide))
  have Z4226 := (m.poolC true [22, 47] [1] 1 0 (by decide))
  have Z4242 := (m.poolC true [22, 59] [1] 1 0 (by decide))
  have Z4244 := (m.poolC true [22, 59] [2] 0 1 (by decide))
  have Z4246 := (m.poolC true [22, 61] [1] 1 0 (by decide))
  have Z4252 := (m.poolC true [22, 62] [2] 0 1 (by decide))
  have Z4278 := (m.poolC true [25, 42] [1] 1 0 (by decide))
  have Z4290 := (m.poolC true [25, 49] [1] 1 0 (by decide))
  have Z4306 := (m.poolC true [25, 61] [1] 1 0 (by decide))
  have Z4342 := (m.poolC true [26, 47] [1] 1 0 (by decide))
  have Z4358 := (m.poolC true [26, 59] [1] 1 0 (by decide))
  have Z4362 := (m.poolC true [26, 61] [1] 1 0 (by decide))
  have Z4368 := (m.poolC true [26, 62] [2] 0 1 (by decide))
  have Z4394 := (m.poolC true [28, 47] [1] 1 0 (by decide))
  have Z4410 := (m.poolC true [28, 59] [1] 1 0 (by decide))
  have Z4414 := (m.poolC true [28, 61] [1] 1 0 (by decide))
  have Z4470 := (m.poolC true [37, 38] [1] 1 0 (by decide))
  have Z4472 := (m.poolC true [37, 38] [2] 0 1 (by decide))
  have Z4480 := (m.poolC true [37, 42] [2] 0 1 (by decide))
  have Z4490 := (m.poolC true [37, 49] [1] 1 0 (by decide))
  have Z4494 := (m.poolC true [37, 50] [1] 1 0 (by decide))
  have Z4509 := (m.poolC true [37, 62] [1] 0 0 (by decide))
  have Z4511 := (m.poolC true [37, 62] [2] 0 0 (by decide))
  have Z4556 := (m.poolC true [41, 42] [2] 0 1 (by decide))
  have Z4572 := (m.poolC true [41, 50] [2] 0 1 (by decide))
  have Z4582 := (m.poolC true [41, 61] [1] 1 0 (by decide))
  have Z4590 := (m.poolC true [42, 44] [1] 1 0 (by decide))
  have Z4594 := (m.poolC true [42, 47] [1] 1 0 (by decide))
  have Z4600 := (m.poolC true [42, 49] [2] 0 1 (by decide))
  have Z4604 := (m.poolC true [42, 50] [2] 0 1 (by decide))
  have Z4614 := (m.poolC true [42, 61] [1] 1 0 (by decide))
  have Z4622 := (m.poolC true [44, 47] [1] 1 0 (by decide))
  have Z4626 := (m.poolC true [44, 49] [1] 1 0 (by decide))
  have Z4642 := (m.poolC true [44, 61] [1] 1 0 (by decide))
  have Z4674 := (m.poolC true [49, 50] [1] 1 0 (by decide))
  have Z4676 := (m.poolC true [49, 50] [2] 0 1 (by decide))
  have Z4684 := (m.poolC true [49, 59] [2] 0 1 (by decide))
  have Z4698 := (m.poolC true [50, 59] [1] 1 0 (by decide))
  have Z4700 := (m.poolC true [50, 59] [2] 0 1 (by decide))
  have Z4704 := (m.poolC true [50, 61] [2] 0 1 (by decide))
  have Z4708 := (m.poolC true [50, 62] [2] 0 1 (by decide))
  have Z4722 := (m.poolC true [59, 61] [1] 1 0 (by decide))
  have Z4724 := (m.poolC true [59, 61] [2] 0 1 (by decide))
  have Z4728 := (m.poolC true [59, 62] [2] 0 1 (by decide))
  have Z4730 := (m.poolC true [61, 62] [1] 1 0 (by decide))
  have Z4732 := (m.poolC true [61, 62] [2] 0 1 (by decide))
  have Z4751 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [13, 21, 38] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [13, 22, 25] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [13, 22, 26] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [13, 22, 28] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [13, 22, 38] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [13, 22, 42] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [13, 22, 44] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [13, 22, 49] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [13, 22, 50] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [13, 22, 59] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [13, 22, 62] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [13, 25, 38] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [13, 26, 38] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [13, 26, 49] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [13, 26, 50] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [13, 26, 61] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [13, 28, 38] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [13, 28, 42] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [13, 28, 50] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [13, 37, 49] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [13, 37, 50] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [13, 38, 41] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [13, 38, 42] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [13, 38, 44] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [13, 38, 49] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [13, 38, 50] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [13, 38, 59] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [13, 38, 61] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [13, 38, 62] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [13, 42, 49] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [13, 42, 50] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [13, 42, 61] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [13, 44, 49] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [13, 44, 50] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [13, 49, 61] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [13, 50, 61] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [13, 50, 62] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [21, 22, 28] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [21, 22, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [21, 50, 62] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [22, 25, 28] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [22, 28, 59] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [22, 28, 62] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [22, 37, 59] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [22, 37, 62] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [22, 38, 50] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [22, 41, 44] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [22, 41, 59] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [22, 41, 62] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [22, 42, 59] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [22, 42, 61] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [22, 44, 47] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [22, 44, 59] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [22, 44, 61] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [22, 44, 62] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [22, 49, 62] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [22, 50, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [22, 50, 61] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [22, 59, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 38, 61] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [25, 49, 50] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [25, 59, 61] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 61] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [26, 38, 47] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [26, 38, 59] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 38, 61] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [26, 41, 50] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 61] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 61] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [26, 47, 50] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 61] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [28, 38, 59] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 38, 61] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 61] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 61] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 61, 62] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [37, 38, 59] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [37, 42, 50] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [37, 44, 49] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [37, 44, 61] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [38, 41, 59] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [38, 41, 61] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [38, 42, 49] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [38, 42, 50] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [38, 42, 59] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [38, 42, 62] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [38, 44, 59] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [38, 44, 61] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [38, 44, 62] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [38, 47, 50] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [38, 50, 59] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [38, 50, 61] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [38, 59, 61] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [41, 42, 50] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 61] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [41, 44, 50] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 61] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [41, 49, 62] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 61] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [41, 50, 62] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 59, 61] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 61] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 61] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 59, 61] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 61] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [44, 50, 59] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 61] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [44, 59, 61] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 61] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 61] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 59, 61] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 59, 61] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5923 := (m.poolC false [33] [48, 60] 1 0 (by decide))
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
  have Z6030 := (m.poolC false [6, 9] [48] 1 0 (by decide))
  have Z6033 := (m.poolC false [6, 10] [48] 0 0 (by decide))
  have Z6034 := (m.poolC false [6, 10] [48] 1 0 (by decide))
  have Z6038 := (m.poolC false [6, 12] [48] 1 0 (by decide))
  have Z6042 := (m.poolC false [6, 15] [48] 1 0 (by decide))
  have Z6046 := (m.poolC false [6, 17] [48] 1 0 (by decide))
  have Z6050 := (m.poolC false [6, 18] [48] 1 0 (by decide))
  have Z6054 := (m.poolC false [6, 23] [48] 1 0 (by decide))
  have Z6058 := (m.poolC false [6, 27] [48] 1 0 (by decide))
  have Z6062 := (m.poolC false [6, 29] [48] 1 0 (by decide))
  have Z6070 := (m.poolC false [6, 33] [48] 1 0 (by decide))
  have Z6074 := (m.poolC false [6, 34] [48] 1 0 (by decide))
  have Z6077 := (m.poolC false [6, 39] [48] 0 0 (by decide))
  have Z6078 := (m.poolC false [6, 39] [48] 1 0 (by decide))
  have Z6079 := (m.poolC false [6, 39] [60] 0 0 (by decide))
  have Z6082 := (m.poolC false [6, 43] [48] 1 0 (by decide))
  have Z6086 := (m.poolC false [6, 45] [48] 1 0 (by decide))
  have Z6090 := (m.poolC false [6, 46] [48] 1 0 (by decide))
  have Z6094 := (m.poolC false [6, 51] [48] 1 0 (by decide))
  have Z6102 := (m.poolC false [9, 10] [48] 1 0 (by decide))
  have Z6106 := (m.poolC false [9, 12] [48] 1 0 (by decide))
  have Z6110 := (m.poolC false [9, 15] [48] 1 0 (by decide))
  have Z6114 := (m.poolC false [9, 17] [48] 1 0 (by decide))
  have Z6118 := (m.poolC false [9, 18] [48] 1 0 (by decide))
  have Z6122 := (m.poolC false [9, 23] [48] 1 0 (by decide))
  have Z6126 := (m.poolC false [9, 27] [48] 1 0 (by decide))
  have Z6130 := (m.poolC false [9, 29] [48] 1 0 (by decide))
  have Z6134 := (m.poolC false [9, 30] [48] 1 0 (by decide))
  have Z6138 := (m.poolC false [9, 33] [48] 1 0 (by decide))
  have Z6142 := (m.poolC false [9, 34] [48] 1 0 (by decide))
  have Z6146 := (m.poolC false [9, 39] [48] 1 0 (by decide))
  have Z6150 := (m.poolC false [9, 43] [48] 1 0 (by decide))
  have Z6154 := (m.poolC false [9, 45] [48] 1 0 (by decide))
  have Z6158 := (m.poolC false [9, 46] [48] 1 0 (by decide))
  have Z6162 := (m.poolC false [9, 51] [48] 1 0 (by decide))
  have Z6170 := (m.poolC false [10, 12] [48] 1 0 (by decide))
  have Z6174 := (m.poolC false [10, 15] [48] 1 0 (by decide))
  have Z6178 := (m.poolC false [10, 17] [48] 1 0 (by decide))
  have Z6182 := (m.poolC false [10, 18] [48] 1 0 (by decide))
  have Z6186 := (m.poolC false [10, 23] [48] 1 0 (by decide))
  have Z6190 := (m.poolC false [10, 27] [48] 1 0 (by decide))
  have Z6202 := (m.poolC false [10, 33] [48] 1 0 (by decide))
  have Z6206 := (m.poolC false [10, 34] [48] 1 0 (by decide))
  have Z6210 := (m.poolC false [10, 39] [48] 1 0 (by decide))
  have Z6214 := (m.poolC false [10, 43] [48] 1 0 (by decide))
  have Z6218 := (m.poolC false [10, 45] [48] 1 0 (by decide))
  have Z6222 := (m.poolC false [10, 46] [48] 1 0 (by decide))
  have Z6226 := (m.poolC false [10, 51] [48] 1 0 (by decide))
  have Z6234 := (m.poolC false [12, 15] [48] 1 0 (by decide))
  have Z6238 := (m.poolC false [12, 17] [48] 1 0 (by decide))
  have Z6242 := (m.poolC false [12, 18] [48] 1 0 (by decide))
  have Z6246 := (m.poolC false [12, 23] [48] 1 0 (by decide))
  have Z6250 := (m.poolC false [12, 27] [48] 1 0 (by decide))
  have Z6262 := (m.poolC false [12, 33] [48] 1 0 (by decide))
  have Z6266 := (m.poolC false [12, 34] [48] 1 0 (by decide))
  have Z6270 := (m.poolC false [12, 39] [48] 1 0 (by decide))
  have Z6274 := (m.poolC false [12, 43] [48] 1 0 (by decide))
  have Z6278 := (m.poolC false [12, 45] [48] 1 0 (by decide))
  have Z6286 := (m.poolC false [12, 51] [48] 1 0 (by decide))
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
  have Z6350 := (m.poolC false [17, 18] [48] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 27] [48] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 29] [48] 1 0 (by decide))
  have Z6366 := (m.poolC false [17, 30] [48] 1 0 (by decide))
  have Z6370 := (m.poolC false [17, 33] [48] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 34] [48] 1 0 (by decide))
  have Z6378 := (m.poolC false [17, 39] [48] 1 0 (by decide))
  have Z6382 := (m.poolC false [17, 43] [48] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 45] [48] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 51] [48] 1 0 (by decide))
  have Z6402 := (m.poolC false [18, 23] [48] 1 0 (by decide))
  have Z6406 := (m.poolC false [18, 27] [48] 1 0 (by decide))
  have Z6410 := (m.poolC false [18, 29] [48] 1 0 (by decide))
  have Z6414 := (m.poolC false [18, 30] [48] 1 0 (by decide))
  have Z6418 := (m.poolC false [18, 33] [48] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 34] [48] 1 0 (by decide))
  have Z6426 := (m.poolC false [18, 39] [48] 1 0 (by decide))
  have Z6430 := (m.poolC false [18, 43] [48] 1 0 (by decide))
  have Z6434 := (m.poolC false [18, 45] [48] 1 0 (by decide))
  have Z6442 := (m.poolC false [18, 51] [48] 1 0 (by decide))
  have Z6450 := (m.poolC false [23, 27] [48] 1 0 (by decide))
  have Z6454 := (m.poolC false [23, 29] [48] 1 0 (by decide))
  have Z6462 := (m.poolC false [23, 33] [48] 1 0 (by decide))
  have Z6466 := (m.poolC false [23, 34] [48] 1 0 (by decide))
  have Z6470 := (m.poolC false [23, 39] [48] 1 0 (by decide))
  have Z6474 := (m.poolC false [23, 43] [48] 1 0 (by decide))
  have Z6478 := (m.poolC false [23, 45] [48] 1 0 (by decide))
  have Z6482 := (m.poolC false [23, 46] [48] 1 0 (by decide))
  have Z6486 := (m.poolC false [23, 51] [48] 1 0 (by decide))
  have Z6494 := (m.poolC false [27, 29] [48] 1 0 (by decide))
  have Z6498 := (m.poolC false [27, 30] [48] 1 0 (by decide))
  have Z6502 := (m.poolC false [27, 33] [48] 1 0 (by decide))
  have Z6506 := (m.poolC false [27, 34] [48] 1 0 (by decide))
  have Z6510 := (m.poolC false [27, 39] [48] 1 0 (by decide))
  have Z6513 := (m.poolC false [27, 43] [48] 0 0 (by decide))
  have Z6514 := (m.poolC false [27, 43] [48] 1 0 (by decide))
  have Z6518 := (m.poolC false [27, 45] [48] 1 0 (by decide))
  have Z6526 := (m.poolC false [27, 51] [48] 1 0 (by decide))
  have Z6534 := (m.poolC false [29, 30] [48] 1 0 (by decide))
  have Z6538 := (m.poolC false [29, 33] [48] 1 0 (by decide))
  have Z6546 := (m.poolC false [29, 39] [48] 1 0 (by decide))
  have Z6550 := (m.poolC false [29, 43] [48] 1 0 (by decide))
  have Z6554 := (m.poolC false [29, 45] [48] 1 0 (by decide))
  have Z6558 := (m.poolC false [29, 46] [48] 1 0 (by decide))
  have Z6562 := (m.poolC false [29, 51] [48] 1 0 (by decide))
  have Z6570 := (m.poolC false [30, 33] [48] 1 0 (by decide))
  have Z6578 := (m.poolC false [30, 39] [48] 1 0 (by decide))
  have Z6581 := (m.poolC false [30, 43] [48] 0 0 (by decide))
  have Z6582 := (m.poolC false [30, 43] [48] 1 0 (by decide))
  have Z6594 := (m.poolC false [30, 51] [48] 1 0 (by decide))
  have Z6602 := (m.poolC false [33, 34] [48] 1 0 (by decide))
  have Z6606 := (m.poolC false [33, 39] [48] 1 0 (by decide))
  have Z6610 := (m.poolC false [33, 43] [48] 1 0 (by decide))
  have Z6614 := (m.poolC false [33, 45] [48] 1 0 (by decide))
  have Z6618 := (m.poolC false [33, 46] [48] 1 0 (by decide))
  have Z6622 := (m.poolC false [33, 51] [48] 1 0 (by decide))
  have Z6623 := (m.poolC false [33, 51] [60] 0 0 (by decide))
  have Z6630 := (m.poolC false [34, 39] [48] 1 0 (by decide))
  have Z6634 := (m.poolC false [34, 43] [48] 1 0 (by decide))
  have Z6638 := (m.poolC false [34, 45] [48] 1 0 (by decide))
  have Z6642 := (m.poolC false [34, 46] [48] 1 0 (by decide))
  have Z6646 := (m.poolC false [34, 51] [48] 1 0 (by decide))
  have Z6654 := (m.poolC false [39, 43] [48] 1 0 (by decide))
  have Z6658 := (m.poolC false [39, 45] [48] 1 0 (by decide))
  have Z6661 := (m.poolC false [39, 46] [48] 0 0 (by decide))
  have Z6662 := (m.poolC false [39, 46] [48] 1 0 (by decide))
  have Z6666 := (m.poolC false [39, 51] [48] 1 0 (by decide))
  have Z6674 := (m.poolC false [43, 45] [48] 1 0 (by decide))
  have Z6678 := (m.poolC false [43, 46] [48] 1 0 (by decide))
  have Z6682 := (m.poolC false [43, 51] [48] 1 0 (by decide))
  have Z6690 := (m.poolC false [45, 46] [48] 1 0 (by decide))
  have Z6694 := (m.poolC false [45, 51] [48] 1 0 (by decide))
  have Z6702 := (m.poolC false [46, 51] [48] 1 0 (by decide))
  have Z6714 := (m.poolC false [5, 6, 10] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [5, 6, 12] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [5, 10, 30] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [5, 10, 46] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [5, 10, 51] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [5, 18, 30] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [5, 27, 30] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [6, 9, 10] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [6, 9, 12] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [6, 9, 15] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [6, 9, 30] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [6, 9, 39] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [6, 9, 46] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [6, 9, 51] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [6, 10, 12] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [6, 10, 15] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [6, 10, 17] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [6, 10, 23] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [6, 10, 27] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [6, 10, 29] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [6, 10, 30] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [6, 10, 33] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [6, 10, 34] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [6, 10, 39] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [6, 10, 43] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [6, 10, 45] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [6, 10, 46] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [6, 10, 51] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [6, 12, 15] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [6, 12, 23] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [6, 12, 29] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [6, 12, 30] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [6, 12, 33] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [6, 12, 39] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [6, 12, 43] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [6, 12, 45] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [6, 12, 46] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [6, 15, 18] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [6, 15, 27] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [6, 15, 29] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [6, 15, 30] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [6, 15, 33] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [6, 15, 43] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [6, 15, 45] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [6, 15, 46] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [6, 15, 51] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [6, 17, 30] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [6, 18, 29] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [6, 18, 30] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [6, 18, 34] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [6, 18, 39] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [6, 18, 45] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [6, 18, 51] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [6, 23, 46] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [6, 23, 51] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [6, 27, 30] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [6, 27, 39] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [6, 27, 46] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [6, 27, 51] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [6, 29, 30] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [6, 29, 39] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [6, 29, 46] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [6, 29, 51] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [6, 30, 43] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [6, 30, 45] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [6, 30, 51] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [6, 33, 39] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [6, 33, 46] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [6, 33, 51] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [6, 34, 46] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [6, 39, 43] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [6, 39, 46] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [6, 39, 51] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [6, 43, 46] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [6, 45, 46] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [6, 46, 51] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 10, 12] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 10, 18] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 10, 30] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [9, 12, 15] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [9, 17, 30] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [9, 18, 30] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 29, 30] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 29, 43] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [9, 30, 43] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [9, 30, 51] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [10, 12, 15] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [10, 12, 23] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [10, 12, 29] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [10, 12, 33] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [10, 12, 34] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [10, 12, 39] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [10, 12, 43] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [10, 12, 45] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [10, 12, 46] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [10, 12, 51] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 29] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [10, 15, 30] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [10, 15, 33] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 45] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [10, 15, 46] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [10, 17, 30] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 29] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [10, 18, 30] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [10, 18, 39] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [10, 18, 45] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [10, 23, 30] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [10, 23, 45] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [10, 23, 46] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [10, 23, 51] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [10, 27, 29] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [10, 27, 30] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 27, 45] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 29, 30] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [10, 29, 39] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 29, 46] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [10, 30, 39] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 45] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [10, 30, 51] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [10, 39, 45] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [10, 39, 46] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [10, 43, 46] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 45, 46] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [10, 45, 51] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [10, 46, 51] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 23] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 29] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [12, 15, 33] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 45] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [12, 15, 46] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [12, 15, 51] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [12, 23, 30] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 23, 39] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [12, 23, 45] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [12, 23, 46] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [12, 23, 51] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [12, 27, 29] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [12, 27, 30] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [12, 27, 46] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [12, 27, 51] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [12, 29, 30] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 29, 43] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [12, 29, 46] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [12, 30, 43] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [12, 30, 45] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [12, 30, 51] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [12, 34, 46] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [12, 39, 43] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [12, 39, 45] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [12, 39, 51] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [12, 43, 46] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [12, 46, 51] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [15, 23, 45] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [15, 23, 46] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 29, 46] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 30, 43] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 30, 51] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 39, 45] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 39, 46] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 43, 45] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [15, 43, 46] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 45, 46] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 46, 51] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 30] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 29, 30] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 27, 45] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 29, 30] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 30, 39] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [18, 30, 43] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 30, 45] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 30, 51] [] 0 0 (by decide))
  have Z7610 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 33, 45] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 39, 45] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 39, 46] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [23, 45, 51] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [23, 46, 51] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [27, 29, 30] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [27, 29, 39] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [27, 29, 43] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [27, 30, 45] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [27, 39, 46] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [27, 46, 51] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [29, 30, 51] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [29, 33, 43] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [29, 43, 45] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [29, 43, 51] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [30, 39, 43] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [30, 39, 51] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [30, 43, 51] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [39, 43, 45] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [39, 43, 46] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [39, 45, 51] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [39, 46, 51] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [43, 45, 46] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [43, 45, 51] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [43, 46, 51] [] 0 0 (by decide))
  intro h14 h15 h56 h64 h78 h79 h87 h96 h106 h120 h122 h123 h124
  have u14 := negOk (f:=f) (i:=14) (fun eq => h14 ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mp eq))
  have u15 := posOk (f:=f) (i:=15) ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mpr h15)
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u64 := posOk (f:=f) (i:=64) ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mpr h64)
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u87 := negOk (f:=f) (i:=87) (fun eq => h87 ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u4 := Z141
  have u68 := Z142
  have u32 := (R u96 Z1606 96)
  have u53 := Z2719
  have u117 := Z2720
  have u57 := Z2912
  have u121 := Z2913
  have u128 := (R u64 Z3264 64)
  have good : Claims4 f s24739 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z3780,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R u68 Z999 68),(R (R Z5154 u106 106) u124 124),(R u68 Z999 68),(R u68 Z999 68)⟩,⟨Z1949,Z6310,Z1949,Z1949⟩,⟨(R u53 Z2728 53),Z7288,(R u53 Z2728 53),(R u53 Z2728 53)⟩⟩,⟨⟨Z175,(R (R (R Z4038 u14 14) u78 78) u124 124),Z175,Z175⟩,⟨(R u121 Z1279 121),Z5462,(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨Z2147,Z6623,Z2147,Z2147⟩,⟨(R u121 Z2939 121),Z7586,(R u121 Z2939 121),(R u121 Z2939 121)⟩⟩,⟨⟨(R u65 Z431 65),(R (R Z4756 u14 14) u78 78),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨Z1497,(R Z5755 u106 106),Z1497,Z1497⟩,⟨Z2354,Z6927,Z2354,Z2354⟩,(R u64 (R u56 Z3266 56) 64)⟩,⟨⟨(R u15 Z713 15),(R (R Z4843 u14 14) u78 78),(R u15 Z713 15),(R u15 Z713 15)⟩,⟨(R Z1760 u106 106),Z6022,(R Z1760 u106 106),(R Z1760 u106 106)⟩,⟨(R u64 Z2474 64),Z7128,(R u64 Z2474 64),(R u64 Z2474 64)⟩,Z3570⟩⟩,⟨⟨⟨(R u65 Z25 65),Z3830,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u117 Z1058 117),(R (R Z5255 u87 87) u124 124),(R u117 Z1058 117),(R u117 Z1058 117)⟩,⟨Z1977,Z6386,Z1977,Z1977⟩,⟨(R u117 Z2749 117),Z7343,(R u117 Z2749 117),(R u117 Z2749 117)⟩⟩,⟨⟨(R Z254 u14 14),(R (R Z4242 u87 87) u124 124),(R Z254 u14 14),(R Z254 u14 14)⟩,⟨(R Z1336 u122 122),(R Z5500 u124 124),(R Z1336 u122 122),(R Z1336 u122 122)⟩,⟨Z2222,Z6702,Z2222,Z2222⟩,⟨(R u57 Z3000 57),Z7688,(R u57 Z3000 57),(R u57 Z3000 57)⟩⟩,⟨⟨(R u15 Z512 15),(R (R (R Z4775 u14 14) u78 78) u87 87),(R u15 Z512 15),(R u15 Z512 15)⟩,⟨(R u96 Z1541 96),(R (R Z5786 u106 106) u124 124),(R u96 Z1541 96),(R u96 Z1541 96)⟩,⟨Z2404,Z6957,Z2404,Z2404⟩,Z3352⟩,⟨⟨(R u96 Z803 96),(R (R (R Z4861 u14 14) u78 78) u106 106),(R u96 Z803 96),(R u96 Z803 96)⟩,⟨Z1815,Z6082,Z1815,Z1815⟩,⟨(R Z2506 u128 128),Z7183,(R Z2506 u128 128),(R Z2506 u128 128)⟩,Z3603⟩⟩,⟨⟨⟨(R u68 (R u65 Z65 65) 68),Z3876,(R u68 (R u65 Z65 65) 68),(R u68 (R u65 Z65 65) 68)⟩,⟨Z1116,(R Z5296 u87 87),Z1116,Z1116⟩,⟨Z2027,Z6470,Z2027,Z2027⟩,⟨(R u117 Z2788 117),Z7428,(R u117 Z2788 117),(R u117 Z2788 117)⟩⟩,⟨⟨(R u4 Z340 4),Z4480,(R u4 Z340 4),(R u4 Z340 4)⟩,⟨Z1373,Z5656,Z1373,Z1373⟩,⟨Z2266,Z6825,Z2266,Z2266⟩,⟨(R u64 Z3071 64),Z7782,(R u64 Z3071 64),(R u64 Z3071 64)⟩⟩,⟨⟨(R u4 Z561 4),(R (R Z4793 u14 14) u78 78),(R u4 Z561 4),(R u4 Z561 4)⟩,⟨(R u96 Z1586 96),(R Z5829 u124 124),(R u96 Z1586 96),(R u96 Z1586 96)⟩,⟨Z2429,Z6998,Z2429,Z2429⟩,Z3422⟩,⟨⟨Z890,(R (R (R Z4880 u14 14) u78 78) u124 124),Z890,Z890⟩,⟨(R u68 Z1853 68),Z6150,(R u68 Z1853 68),(R u68 Z1853 68)⟩,⟨Z2602,Z7218,Z2602,Z2602⟩,Z3677⟩⟩,⟨⟨⟨(R u4 Z158 4),(R (R Z3992 u14 14) u78 78),(R u4 Z158 4),(R u4 Z158 4)⟩,⟨(R u56 Z1186 56),Z5383,(R u56 Z1186 56),(R u56 Z1186 56)⟩,⟨(R Z2079 u120 120),Z6546,(R Z2079 u120 120),(R Z2079 u120 120)⟩,⟨(R u56 Z2865 56),Z7486,(R u56 Z2865 56),(R u56 Z2865 56)⟩⟩,⟨⟨(R u68 Z378 68),Z4674,(R u68 Z378 68),(R u68 Z378 68)⟩,⟨(R u96 Z1431 96),(R Z5706 u124 124),(R u96 Z1431 96),(R u96 Z1431 96)⟩,⟨Z2318,Z6906,Z2318,Z2318⟩,Z3204⟩,⟨⟨Z618,(R (R Z4812 u14 14) u78 78),Z618,Z618⟩,⟨(R (R u96 Z1658 96) u128 128),Z5958,(R (R u96 Z1658 96) u128 128),(R (R u96 Z1658 96) u128 128)⟩,⟨(R u64 Z2457 64),Z7038,(R u64 Z2457 64),(R u64 Z2457 64)⟩,Z3505⟩,⟨⟨(R Z964 u87 87),(R (R (R Z4902 u14 14) u78 78) u124 124),(R Z964 u87 87),(R Z964 u87 87)⟩,⟨(R u117 Z1903 117),Z6226,(R u117 Z1903 117),(R u117 Z1903 117)⟩,⟨(R u56 Z2667 56),Z7248,(R u56 Z2667 56),(R u56 Z2667 56)⟩,Z3726⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z3786,(R u1 Z11 1),(R u1 Z11 1)⟩,⟨(R u68 Z1008 68),Z5177,(R u68 Z1008 68),(R u68 Z1008 68)⟩,⟨Z1963,Z6330,Z1963,Z1963⟩,⟨(R u53 Z2735 53),Z7298,(R u53 Z2735 53),(R u53 Z2735 53)⟩⟩,⟨⟨(R u65 Z202 65),(R (R Z4047 u14 14) u78 78),(R u65 Z202 65),(R u65 Z202 65)⟩,⟨Z1296,(R Z5472 u106 106),Z1296,Z1296⟩,⟨Z2157,Z6642,Z2157,Z2157⟩,⟨(R u121 Z2944 121),Z7601,(R u121 Z2944 121),(R u121 Z2944 121)⟩⟩,⟨⟨Z456,(R (R Z4760 u14 14) u78 78),Z456,Z456⟩,⟨Z1505,(R Z5761 u106 106),Z1505,Z1505⟩,⟨Z2362,Z6934,Z2362,Z2362⟩,(R u64 (R u56 Z3272 56) 64)⟩,⟨⟨(R u15 Z717 15),(R (R Z4848 u14 14) u78 78),(R u15 Z717 15),(R u15 Z717 15)⟩,⟨(R Z1764 u106 106),Z6038,(R Z1764 u106 106),(R Z1764 u106 106)⟩,⟨Z2485,Z7133,Z2485,Z2485⟩,Z3579⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3839,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z1082,(R Z5266 u87 87),Z1082,Z1082⟩,⟨Z1995,Z6410,Z1995,Z1995⟩,⟨(R u56 (R u53 Z2754 53) 56),Z7353,(R u56 (R u53 Z2754 53) 56),(R u56 (R u53 Z2754 53) 56)⟩⟩,⟨⟨(R Z279 u78 78),Z4278,(R Z279 u78 78),(R Z279 u78 78)⟩,⟨(R Z1340 u122 122),(R Z5507 u124 124),(R Z1340 u122 122),(R Z1340 u122 122)⟩,⟨(R Z2236 u123 123),Z6725,(R Z2236 u123 123),(R Z2236 u123 123)⟩,⟨(R u57 Z3010 57),Z7699,(R u57 Z3010 57),(R u57 Z3010 57)⟩⟩,⟨⟨Z535,(R (R (R Z4779 u14 14) u78 78) u87 87),Z535,Z535⟩,⟨Z1564,Z5794,Z1564,Z1564⟩,⟨(R u15 Z2411 15),Z6965,(R u15 Z2411 15),(R u15 Z2411 15)⟩,Z3372⟩,⟨⟨Z833,(R (R (R Z4866 u14 14) u78 78) u106 106),Z833,Z833⟩,⟨(R u4 Z1822 4),Z6102,(R u4 Z1822 4),(R u4 Z1822 4)⟩,⟨(R u57 (R u53 Z2524 53) 57),Z7190,(R u57 (R u53 Z2524 53) 57),(R u57 (R u53 Z2524 53) 57)⟩,Z3633⟩⟩,⟨⟨⟨(R u4 (R u1 Z92 1) 4),Z3882,(R u4 (R u1 Z92 1) 4),(R u4 (R u1 Z92 1) 4)⟩,⟨Z1125,(R Z5305 u87 87),Z1125,Z1125⟩,⟨Z2032,Z6486,Z2032,Z2032⟩,⟨(R u56 (R u53 Z2808 53) 56),Z7441,(R u56 (R u53 Z2808 53) 56),(R u56 (R u53 Z2808 53) 56)⟩⟩,⟨⟨(R u4 Z347 4),Z4511,(R u4 Z347 4),(R u4 Z347 4)⟩,⟨(R Z1391 u123 123),(R Z5665 u106 106),(R Z1391 u123 123),(R Z1391 u123 123)⟩,⟨Z2275,Z6872,Z2275,Z2275⟩,⟨(R u57 (R u53 Z3116 53) 57),Z7806,(R u57 (R u53 Z3116 53) 57),(R u57 (R u53 Z3116 53) 57)⟩⟩,⟨⟨(R u68 Z574 68),(R (R Z4798 u14 14) u78 78),(R u68 Z574 68),(R u68 Z574 68)⟩,⟨(R u96 Z1634 96),Z5842,(R u96 Z1634 96),(R u96 Z1634 96)⟩,⟨Z2435,Z7007,Z2435,Z2435⟩,Z3465⟩,⟨⟨Z911,(R (R Z4884 u14 14) u78 78),Z911,Z911⟩,⟨(R u68 Z1860 68),Z6170,(R u68 Z1860 68),(R u68 Z1860 68)⟩,⟨(R Z2611 u122 122),Z7229,(R Z2611 u122 122),(R Z2611 u122 122)⟩,Z3691⟩⟩,⟨⟨⟨(R u68 Z163 68),(R (R Z4006 u14 14) u78 78),(R u68 Z163 68),(R u68 Z163 68)⟩,⟨(R (R Z1231 u87 87) u120 120),Z5403,(R (R Z1231 u87 87) u120 120),(R (R Z1231 u87 87) u120 120)⟩,⟨Z2083,Z6562,Z2083,Z2083⟩,⟨(R u64 (R u56 Z2879 56) 64),Z7513,(R u64 (R u56 Z2879 56) 64),(R u64 (R u56 Z2879 56) 64)⟩⟩,⟨⟨(R u1 Z392 1),(R Z4700 u124 124),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨Z1450,Z5720,Z1450,Z1450⟩,⟨Z2325,Z6910,Z2325,Z2325⟩,(R Z3208 u128 128)⟩,⟨⟨(R (R Z646 u78 78) u79 79),(R (R Z4817 u14 14) u78 78),(R (R Z646 u78 78) u79 79),(R (R Z646 u78 78) u79 79)⟩,⟨(R u65 Z1692 65),Z5974,(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R u64 Z2462 64),Z7047,(R u64 Z2462 64),(R u64 Z2462 64)⟩,Z3531⟩,⟨⟨(R Z969 u87 87),(R Z5072 u87 87),(R Z969 u87 87),(R Z969 u87 87)⟩,⟨(R u117 Z1911 117),Z6246,(R u117 Z1911 117),(R u117 Z1911 117)⟩,⟨(R u56 Z2677 56),Z7260,(R u56 Z2677 56),(R u56 Z2677 56)⟩,Z3732⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3792,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R u68 Z1015 68),(R Z5194 u87 87),(R u68 Z1015 68),(R u68 Z1015 68)⟩,⟨Z1969,Z6350,Z1969,Z1969⟩,⟨(R u117 Z2740 117),Z7303,(R u117 Z2740 117),(R u117 Z2740 117)⟩⟩,⟨⟨(R u65 Z212 65),Z4182,(R u65 Z212 65),(R u65 Z212 65)⟩,⟨Z1305,(R Z5485 u124 124),Z1305,Z1305⟩,⟨Z2195,Z6661,Z2195,Z2195⟩,⟨(R u57 Z2949 57),Z7661,(R u57 Z2949 57),(R u57 Z2949 57)⟩⟩,⟨⟨(R Z466 u14 14),(R (R Z4766 u14 14) u78 78),(R Z466 u14 14),(R Z466 u14 14)⟩,⟨(R (R Z1521 u14 14) u32 32),(R Z5769 u106 106),(R (R Z1521 u14 14) u32 32),(R (R Z1521 u14 14) u32 32)⟩,⟨Z2382,Z6938,Z2382,Z2382⟩,(R u64 (R Z3287 u32 32) 64)⟩,⟨⟨(R u15 Z722 15),(R (R Z4852 u14 14) u78 78),(R u15 Z722 15),(R u15 Z722 15)⟩,⟨Z1782,Z6054,Z1782,Z1782⟩,⟨Z2493,Z7161,Z2493,Z2493⟩,Z3585⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3858,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z1093,(R (R Z5275 u87 87) u106 106),Z1093,Z1093⟩,⟨Z2003,Z6426,Z2003,Z2003⟩,⟨(R u53 Z2758 53),Z7366,(R u53 Z2758 53),(R u53 Z2758 53)⟩⟩,⟨⟨(R u15 Z301 15),(R Z4358 u124 124),(R u15 Z301 15),(R u15 Z301 15)⟩,⟨Z1348,Z5540,Z1348,Z1348⟩,⟨(R Z2241 u123 123),Z6762,(R Z2241 u123 123),(R Z2241 u123 123)⟩,⟨(R u57 Z3014 57),Z7720,(R u57 Z3014 57),(R u57 Z3014 57)⟩⟩,⟨⟨(R Z545 u79 79),(R (R Z4784 u14 14) u78 78),(R Z545 u79 79),(R Z545 u79 79)⟩,⟨Z1568,(R Z5804 u124 124),Z1568,Z1568⟩,⟨Z2415,Z6979,Z2415,Z2415⟩,Z3378⟩,⟨⟨(R u65 Z851 65),(R (R Z4870 u14 14) u78 78),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨(R u4 Z1833 4),Z6118,(R u4 Z1833 4),(R u4 Z1833 4)⟩,⟨(R u121 (R u117 Z2550 117) 121),Z7194,(R u121 (R u117 Z2550 117) 121),(R u121 (R u117 Z2550 117) 121)⟩,Z3642⟩⟩,⟨⟨⟨(R u68 (R u65 Z118 65) 68),Z3886,(R u68 (R u65 Z118 65) 68),(R u68 (R u65 Z118 65) 68)⟩,⟨Z1135,(R Z5317 u106 106),Z1135,Z1135⟩,⟨Z2052,Z6506,Z2052,Z2052⟩,⟨(R u53 Z2818 53),Z7459,(R u53 Z2818 53),(R u53 Z2818 53)⟩⟩,⟨⟨(R u68 Z361 68),Z4590,(R u68 Z361 68),(R u68 Z361 68)⟩,⟨Z1398,Z5680,Z1398,Z1398⟩,⟨(R (R Z2292 u106 106) u124 124),Z6892,(R (R Z2292 u106 106) u124 124),(R (R Z2292 u106 106) u124 124)⟩,⟨(R u121 (R u117 Z3142 117) 121),Z7834,(R u121 (R u117 Z3142 117) 121),(R u121 (R u117 Z3142 117) 121)⟩⟩,⟨⟨(R u68 Z583 68),(R (R (R Z4803 u14 14) u78 78) u106 106),(R u68 Z583 68),(R u68 Z583 68)⟩,⟨(R u96 Z1640 96),Z5856,(R u96 Z1640 96),(R u96 Z1640 96)⟩,⟨Z2444,Z7019,Z2444,Z2444⟩,Z3472⟩,⟨⟨Z917,(R (R Z4889 u14 14) u78 78),Z917,Z917⟩,⟨Z1865,Z6186,Z1865,Z1865⟩,⟨Z2634,Z7235,Z2634,Z2634⟩,Z3712⟩⟩,⟨⟨⟨(R u68 Z167 68),(R (R Z4016 u14 14) u78 78),(R u68 Z167 68),(R u68 Z167 68)⟩,⟨(R u57 Z1244 57),Z5417,(R u57 Z1244 57),(R u57 Z1244 57)⟩,⟨(R u121 Z2121 121),Z6582,(R u121 Z2121 121),(R u121 Z2121 121)⟩,⟨(R u57 Z2920 57),Z7525,(R u57 Z2920 57),(R u57 Z2920 57)⟩⟩,⟨⟨(R u65 Z415 65),(R Z4724 u124 124),(R u65 Z415 65),(R u65 Z415 65)⟩,⟨Z1472,(R Z5729 u124 124),Z1472,Z1472⟩,⟨Z2345,Z6914,Z2345,Z2345⟩,Z3228⟩,⟨⟨(R Z651 u79 79),(R (R (R Z4823 u14 14) u78 78) u124 124),(R Z651 u79 79),(R Z651 u79 79)⟩,⟨Z1720,Z5990,Z1720,Z1720⟩,⟨(R u64 Z2466 64),Z7086,(R u64 Z2466 64),(R u64 Z2466 64)⟩,Z3542⟩,⟨⟨(R u4 Z978 4),Z5081,(R u4 Z978 4),(R u4 Z978 4)⟩,⟨Z1924,Z6270,Z1924,Z1924⟩,⟨(R (R Z2713 u120 120) u124 124),Z7275,(R (R Z2713 u120 120) u124 124),(R (R Z2713 u120 120) u124 124)⟩,Z3738⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3805,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u53 Z1032 53),(R Z5221 u87 87),(R u53 Z1032 53),(R u53 Z1032 53)⟩,⟨Z1973,Z6370,Z1973,Z1973⟩,⟨(R u117 Z2744 117),Z7337,(R u117 Z2744 117),(R u117 Z2744 117)⟩⟩,⟨⟨Z228,(R (R Z4216 u87 87) u106 106),Z228,Z228⟩,⟨Z1313,Z5493,Z1313,Z1313⟩,⟨Z2210,Z6678,Z2210,Z2210⟩,⟨(R u57 Z2953 57),Z7675,(R u57 Z2953 57),(R u57 Z2953 57)⟩⟩,⟨⟨(R Z490 u106 106),(R (R (R Z4770 u14 14) u78 78) u87 87),(R Z490 u106 106),(R Z490 u106 106)⟩,⟨Z1533,(R Z5778 u106 106),Z1533,Z1533⟩,⟨(R (R Z2399 u78 78) u106 106),Z6943,(R (R Z2399 u78 78) u106 106),(R (R Z2399 u78 78) u106 106)⟩,Z3337⟩,⟨⟨(R u15 Z730 15),(R (R Z4857 u14 14) u78 78),(R u15 Z730 15),(R u15 Z730 15)⟩,⟨Z1790,Z6074,Z1790,Z1790⟩,⟨Z2502,Z7179,Z2502,Z2502⟩,Z3593⟩⟩,⟨⟨⟨(R u4 (R u1 Z39 1) 4),Z3868,(R u4 (R u1 Z39 1) 4),(R u4 (R u1 Z39 1) 4)⟩,⟨Z1105,(R Z5285 u87 87),Z1105,Z1105⟩,⟨Z2021,Z6450,Z2021,Z2021⟩,⟨(R u117 Z2784 117),Z7384,(R u117 Z2784 117),(R u117 Z2784 117)⟩⟩,⟨⟨(R (R Z333 u79 79) u87 87),(R Z4410 u124 124),(R (R Z333 u79 79) u87 87),(R (R Z333 u79 79) u87 87)⟩,⟨Z1363,Z5564,Z1363,Z1363⟩,⟨Z2248,Z6791,Z2248,Z2248⟩,⟨Z3062,Z7743,Z3062,Z3062⟩⟩,⟨⟨(R u4 Z554 4),(R (R (R Z4789 u14 14) u78 78) u106 106),(R u4 Z554 4),(R u4 Z554 4)⟩,⟨(R u15 Z1572 15),Z5817,(R u15 Z1572 15),(R u15 Z1572 15)⟩,⟨(R u15 Z2419 15),Z6989,(R u15 Z2419 15),(R u15 Z2419 15)⟩,Z3415⟩,⟨⟨Z882,(R (R Z4875 u14 14) u78 78),Z882,Z882⟩,⟨(R u4 Z1838 4),Z6134,(R u4 Z1838 4),(R u4 Z1838 4)⟩,⟨Z2576,Z7199,Z2576,Z2576⟩,Z3651⟩⟩,⟨⟨⟨(R u4 Z154 4),(R (R Z3986 u14 14) u78 78),(R u4 Z154 4),(R u4 Z154 4)⟩,⟨Z1153,Z5371,Z1153,Z1153⟩,⟨Z2067,Z6518,Z2067,Z2067⟩,⟨(R u53 Z2822 53),Z7477,(R u53 Z2822 53),(R u53 Z2822 53)⟩⟩,⟨⟨(R u68 Z371 68),Z4614,(R u68 Z371 68),(R u68 Z371 68)⟩,⟨(R Z1420 u32 32),Z5692,(R Z1420 u32 32),(R Z1420 u32 32)⟩,⟨Z2299,Z6901,Z2299,Z2299⟩,⟨(R u64 Z3170 64),Z7844,(R u64 Z3170 64),(R u64 Z3170 64)⟩⟩,⟨⟨(R u68 Z590 68),(R (R Z4807 u14 14) u78 78),(R u68 Z590 68),(R u68 Z590 68)⟩,⟨(R u96 Z1649 96),(R Z5867 u124 124),(R u96 Z1649 96),(R u96 Z1649 96)⟩,⟨(R Z2453 u79 79),Z7028,(R Z2453 u79 79),(R Z2453 u79 79)⟩,Z3495⟩,⟨⟨Z940,(R (R (R Z4895 u14 14) u78 78) u124 124),Z940,Z940⟩,⟨(R u53 Z1885 53),Z6210,(R u53 Z1885 53),(R u53 Z1885 53)⟩,⟨(R Z2660 u123 123),Z7242,(R Z2660 u123 123),(R Z2660 u123 123)⟩,Z3721⟩⟩,⟨⟨⟨(R u68 Z171 68),(R (R Z4026 u14 14) u78 78),(R u68 Z171 68),(R u68 Z171 68)⟩,⟨(R u121 Z1270 121),Z5447,(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨(R u121 Z2128 121),Z6610,(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨(R u57 Z2926 57),Z7578,(R u57 Z2926 57),(R u57 Z2926 57)⟩⟩,⟨⟨(R u65 Z424 65),(R (R (R Z4751 u14 14) u78 78) u87 87),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨Z1487,(R Z5744 u124 124),Z1487,Z1487⟩,⟨Z2349,Z6922,Z2349,Z2349⟩,(R (R Z3259 u123 123) u128 128)⟩,⟨⟨(R u15 Z709 15),(R (R (R Z4839 u14 14) u78 78) u106 106),(R u15 Z709 15),(R u15 Z709 15)⟩,⟨Z1735,Z6006,Z1735,Z1735⟩,⟨(R u64 Z2470 64),Z7112,(R u64 Z2470 64),(R u64 Z2470 64)⟩,Z3550⟩,⟨⟨(R u4 Z986 4),Z5101,(R u4 Z986 4),(R u4 Z986 4)⟩,⟨Z1939,Z6294,Z1939,Z1939⟩,⟨(R (R Z2717 u120 120) u124 124),Z7281,(R (R Z2717 u120 120) u124 124),(R (R Z2717 u120 120) u124 124)⟩,Z3763⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3782,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R u68 Z1002 68),(R Z5156 u106 106),(R u68 Z1002 68),(R u68 Z1002 68)⟩,⟨Z1954,Z6318,Z1954,Z1954⟩,⟨(R u53 Z2729 53),Z7290,(R u53 Z2729 53),(R u53 Z2729 53)⟩⟩,⟨⟨(R u1 Z176 1),(R (R (R Z4040 u14 14) u78 78) u124 124),(R u1 Z176 1),(R u1 Z176 1)⟩,⟨(R u121 Z1280 121),(R Z5467 u106 106),(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨Z2149,Z6630,Z2149,Z2149⟩,⟨(R u121 Z2940 121),Z7588,(R u121 Z2940 121),(R u121 Z2940 121)⟩⟩,⟨⟨Z436,(R (R Z4757 u14 14) u78 78),Z436,Z436⟩,⟨Z1498,(R Z5756 u106 106),Z1498,Z1498⟩,⟨Z2356,Z6928,Z2356,Z2356⟩,(R u64 Z3267 64)⟩,⟨⟨(R u15 Z714 15),(R (R Z4844 u14 14) u78 78),(R u15 Z714 15),(R u15 Z714 15)⟩,⟨Z1761,Z6030,Z1761,Z1761⟩,⟨Z2481,Z7129,Z2481,Z2481⟩,Z3574⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3833,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R u117 Z1067 117),(R Z5257 u87 87),(R u117 Z1067 117),(R u117 Z1067 117)⟩,⟨Z1982,Z6394,Z1982,Z1982⟩,⟨(R u117 Z2750 117),Z7344,(R u117 Z2750 117),(R u117 Z2750 117)⟩⟩,⟨⟨Z264,(R (R Z4244 u87 87) u124 124),Z264,Z264⟩,⟨(R Z1337 u122 122),Z5501,(R Z1337 u122 122),(R Z1337 u122 122)⟩,⟨Z2224,Z6714,Z2224,Z2224⟩,⟨(R u57 Z3001 57),Z7691,(R u57 Z3001 57),(R u57 Z3001 57)⟩⟩,⟨⟨Z517,(R (R (R Z4776 u14 14) u78 78) u87 87),Z517,Z517⟩,⟨Z1544,(R (R Z5787 u106 106) u124 124),Z1544,Z1544⟩,⟨(R u15 Z2405 15),Z6961,(R u15 Z2405 15),(R u15 Z2405 15)⟩,Z3353⟩,⟨⟨(R u96 Z804 96),(R (R (R Z4862 u14 14) u78 78) u106 106),(R u96 Z804 96),(R u96 Z804 96)⟩,⟨Z1816,Z6086,Z1816,Z1816⟩,⟨Z2507,Z7184,Z2507,Z2507⟩,Z3613⟩⟩,⟨⟨⟨(R u4 (R u1 Z89 1) 4),Z3878,(R u4 (R u1 Z89 1) 4),(R u4 (R u1 Z89 1) 4)⟩,⟨Z1118,(R Z5297 u87 87),Z1118,Z1118⟩,⟨Z2028,Z6474,Z2028,Z2028⟩,⟨(R u117 Z2789 117),Z7430,(R u117 Z2789 117),(R u117 Z2789 117)⟩⟩,⟨⟨(R u4 Z341 4),Z4490,(R u4 Z341 4),(R u4 Z341 4)⟩,⟨Z1375,(R Z5660 u124 124),Z1375,Z1375⟩,⟨Z2267,Z6827,Z2267,Z2267⟩,⟨Z3072,Z7785,Z3072,Z3072⟩⟩,⟨⟨(R u4 Z563 4),(R (R Z4794 u14 14) u78 78),(R u4 Z563 4),(R u4 Z563 4)⟩,⟨Z1592,Z5830,Z1592,Z1592⟩,⟨Z2430,Z6999,Z2430,Z2430⟩,Z3424⟩,⟨⟨Z897,(R (R Z4881 u14 14) u78 78),Z897,Z897⟩,⟨(R u68 Z1854 68),Z6154,(R u68 Z1854 68),(R u68 Z1854 68)⟩,⟨(R Z2607 u122 122),Z7221,(R Z2607 u122 122),(R Z2607 u122 122)⟩,Z3682⟩⟩,⟨⟨⟨(R u68 Z160 68),(R (R Z3994 u14 14) u78 78),(R u68 Z160 68),(R u68 Z160 68)⟩,⟨(R Z1203 u32 32),(R Z5387 u124 124),(R Z1203 u32 32),(R Z1203 u32 32)⟩,⟨(R Z2080 u120 120),Z6550,(R Z2080 u120 120),(R Z2080 u120 120)⟩,⟨(R u64 (R u56 Z2876 56) 64),Z7492,(R u64 (R u56 Z2876 56) 64),(R u64 (R u56 Z2876 56) 64)⟩⟩,⟨⟨(R u68 Z379 68),Z4676,(R u68 Z379 68),(R u68 Z379 68)⟩,⟨(R u96 Z1432 96),(R (R Z5714 u106 106) u124 124),(R u96 Z1432 96),(R u96 Z1432 96)⟩,⟨Z2319,Z6907,Z2319,Z2319⟩,(R (R Z3205 u122 122) u128 128)⟩,⟨⟨Z619,(R (R Z4814 u14 14) u78 78),Z619,Z619⟩,⟨(R u1 Z1663 1),Z5962,(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨Z2459,Z7040,Z2459,Z2459⟩,Z3517⟩,⟨⟨(R Z966 u87 87),(R (R Z4903 u14 14) u78 78),(R Z966 u87 87),(R Z966 u87 87)⟩,⟨(R u117 Z1905 117),Z6234,(R u117 Z1905 117),(R u117 Z1905 117)⟩,⟨Z2668,Z7251,Z2668,Z2668⟩,Z3727⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3787,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R u68 Z1010 68),Z5186,(R u68 Z1010 68),(R u68 Z1010 68)⟩,⟨Z1965,Z6334,Z1965,Z1965⟩,⟨(R u53 Z2736 53),Z7299,(R u53 Z2736 53),(R u53 Z2736 53)⟩⟩,⟨⟨(R u65 Z206 65),(R (R Z4048 u14 14) u78 78),(R u65 Z206 65),(R u65 Z206 65)⟩,⟨Z1299,Z5474,Z1299,Z1299⟩,⟨Z2161,Z6646,Z2161,Z2161⟩,⟨(R (R (R u121 Z2945 121) u122 122) u123 123),Z7603,(R (R (R u121 Z2945 121) u122 122) u123 123),(R (R (R u121 Z2945 121) u122 122) u123 123)⟩⟩,⟨⟨(R Z461 u14 14),(R (R Z4761 u14 14) u78 78),(R Z461 u14 14),(R Z461 u14 14)⟩,⟨Z1507,(R Z5763 u106 106),Z1507,Z1507⟩,⟨Z2365,Z6935,Z2365,Z2365⟩,(R u64 (R u56 Z3275 56) 64)⟩,⟨⟨(R u15 Z718 15),(R (R (R Z4849 u14 14) u78 78) u106 106),(R u15 Z718 15),(R u15 Z718 15)⟩,⟨Z1765,Z6042,Z1765,Z1765⟩,⟨Z2487,Z7140,Z2487,Z2487⟩,Z3581⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3840,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z1087,(R (R Z5269 u87 87) u106 106),Z1087,Z1087⟩,⟨Z1998,Z6414,Z1998,Z1998⟩,⟨(R u56 (R u53 Z2755 53) 56),Z7357,(R u56 (R u53 Z2755 53) 56),(R u56 (R u53 Z2755 53) 56)⟩⟩,⟨⟨(R Z280 u78 78),Z4290,(R Z280 u78 78),(R Z280 u78 78)⟩,⟨Z1341,Z5508,Z1341,Z1341⟩,⟨(R Z2238 u123 123),Z6755,(R Z2238 u123 123),(R Z2238 u123 123)⟩,⟨(R u57 Z3011 57),Z7700,(R u57 Z3011 57),(R u57 Z3011 57)⟩⟩,⟨⟨(R Z540 u79 79),(R (R (R (R Z4781 u14 14) u78 78) u87 87) u124 124),(R Z540 u79 79),(R Z540 u79 79)⟩,⟨(R u15 Z1565 15),Z5795,(R u15 Z1565 15),(R u15 Z1565 15)⟩,⟨Z2412,Z6967,Z2412,Z2412⟩,Z3373⟩,⟨⟨(R u65 Z840 65),(R (R (R Z4867 u14 14) u78 78) u106 106),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R u4 Z1825 4),Z6106,(R u4 Z1825 4),(R u4 Z1825 4)⟩,⟨(R u57 (R u53 Z2525 53) 57),Z7191,(R u57 (R u53 Z2525 53) 57),(R u57 (R u53 Z2525 53) 57)⟩,Z3637⟩⟩,⟨⟨⟨(R u68 (R u65 Z115 65) 68),Z3883,(R u68 (R u65 Z115 65) 68),(R u68 (R u65 Z115 65) 68)⟩,⟨Z1126,(R (R Z5310 u87 87) u124 124),Z1126,Z1126⟩,⟨(R u56 Z2033 56),Z6494,(R u56 Z2033 56),(R u56 Z2033 56)⟩,⟨(R u56 (R u53 Z2809 53) 56),Z7450,(R u56 (R u53 Z2809 53) 56),(R u56 (R u53 Z2809 53) 56)⟩⟩,⟨⟨(R u4 Z351 4),(R Z4556 u106 106),(R u4 Z351 4),(R u4 Z351 4)⟩,⟨(R Z1392 u123 123),(R Z5670 u106 106),(R Z1392 u123 123),(R Z1392 u123 123)⟩,⟨(R (R Z2289 u106 106) u124 124),Z6884,(R (R Z2289 u106 106) u124 124),(R (R Z2289 u106 106) u124 124)⟩,⟨(R u57 (R u53 Z3122 53) 57),Z7810,(R u57 (R u53 Z3122 53) 57),(R u57 (R u53 Z3122 53) 57)⟩⟩,⟨⟨(R u68 Z577 68),(R (R Z4799 u14 14) u78 78),(R u68 Z577 68),(R u68 Z577 68)⟩,⟨(R u96 Z1635 96),Z5845,(R u96 Z1635 96),(R u96 Z1635 96)⟩,⟨Z2438,Z7010,Z2438,Z2438⟩,Z3467⟩,⟨⟨Z913,(R (R (R Z4886 u14 14) u78 78) u124 124),Z913,Z913⟩,⟨(R u68 Z1862 68),Z6174,(R u68 Z1862 68),(R u68 Z1862 68)⟩,⟨Z2613,Z7232,Z2613,Z2613⟩,Z3696⟩⟩,⟨⟨⟨(R u68 Z164 68),(R (R Z4008 u14 14) u78 78),(R u68 Z164 68),(R u68 Z164 68)⟩,⟨Z1235,Z5407,Z1235,Z1235⟩,⟨(R u57 Z2086 57),Z6570,(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨(R u57 Z2914 57),Z7516,(R u57 Z2914 57),(R u57 Z2914 57)⟩⟩,⟨⟨(R u1 Z395 1),Z4704,(R u1 Z395 1),(R u1 Z395 1)⟩,⟨Z1469,(R Z5722 u124 124),Z1469,Z1469⟩,⟨Z2328,Z6911,Z2328,Z2328⟩,Z3211⟩,⟨⟨(R (R Z647 u78 78) u79 79),(R (R Z4818 u14 14) u78 78),(R (R Z647 u78 78) u79 79),(R (R Z647 u78 78) u79 79)⟩,⟨(R u65 Z1698 65),Z5978,(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨Z2463,Z7053,Z2463,Z2463⟩,Z3538⟩,⟨⟨Z970,Z5073,Z970,Z970⟩,⟨(R u117 Z1913 117),Z6250,(R u117 Z1913 117),(R u117 Z1913 117)⟩,⟨(R u56 Z2678 56),Z7261,(R u56 Z2678 56),(R u56 Z2678 56)⟩,Z3733⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3799,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨(R u68 Z1016 68),(R Z5215 u87 87),(R u68 Z1016 68),(R u68 Z1016 68)⟩,⟨Z1970,Z6358,Z1970,Z1970⟩,⟨(R u117 Z2741 117),Z7304,(R u117 Z2741 117),(R u117 Z2741 117)⟩⟩,⟨⟨(R u65 Z213 65),(R Z4194 u87 87),(R u65 Z213 65),(R u65 Z213 65)⟩,⟨Z1308,Z5486,Z1308,Z1308⟩,⟨Z2196,Z6662,Z2196,Z2196⟩,⟨(R u57 Z2950 57),Z7663,(R u57 Z2950 57),(R u57 Z2950 57)⟩⟩,⟨⟨Z469,(R (R Z4767 u14 14) u78 78),Z469,Z469⟩,⟨(R u96 Z1527 96),(R Z5772 u106 106),(R u96 Z1527 96),(R u96 Z1527 96)⟩,⟨Z2388,Z6940,Z2388,Z2388⟩,Z3317⟩,⟨⟨(R u15 Z723 15),(R (R Z4853 u14 14) u78 78),(R u15 Z723 15),(R u15 Z723 15)⟩,⟨Z1787,Z6058,Z1787,Z1787⟩,⟨Z2495,Z7173,Z2495,Z2495⟩,Z3586⟩⟩,⟨⟨⟨(R u4 (R u1 Z36 1) 4),Z3859,(R u4 (R u1 Z36 1) 4),(R u4 (R u1 Z36 1) 4)⟩,⟨Z1098,(R (R Z5276 u87 87) u106 106),Z1098,Z1098⟩,⟨Z2008,Z6430,Z2008,Z2008⟩,⟨(R u53 Z2759 53),Z7368,(R u53 Z2759 53),(R u53 Z2759 53)⟩⟩,⟨⟨(R (R Z328 u79 79) u87 87),Z4362,(R (R Z328 u79 79) u87 87),(R (R Z328 u79 79) u87 87)⟩,⟨Z1349,(R Z5556 u124 124),Z1349,Z1349⟩,⟨Z2242,Z6773,Z2242,Z2242⟩,⟨(R u57 Z3015 57),Z7724,(R u57 Z3015 57),(R u57 Z3015 57)⟩⟩,⟨⟨Z546,(R (R Z4785 u14 14) u78 78),Z546,Z546⟩,⟨(R u15 Z1569 15),(R Z5808 u124 124),(R u15 Z1569 15),(R u15 Z1569 15)⟩,⟨(R u15 Z2416 15),Z6980,(R u15 Z2416 15),(R u15 Z2416 15)⟩,Z3380⟩,⟨⟨Z864,(R (R Z4871 u14 14) u78 78),Z864,Z864⟩,⟨(R u4 Z1834 4),Z6122,(R u4 Z1834 4),(R u4 Z1834 4)⟩,⟨(R u121 (R u117 Z2551 117) 121),Z7196,(R u121 (R u117 Z2551 117) 121),(R u121 (R u117 Z2551 117) 121)⟩,Z3644⟩⟩,⟨⟨⟨(R u4 Z150 4),Z3891,(R u4 Z150 4),(R u4 Z150 4)⟩,⟨Z1141,Z5326,Z1141,Z1141⟩,⟨Z2058,Z6510,Z2058,Z2058⟩,⟨(R u53 Z2819 53),Z7474,(R u53 Z2819 53),(R u53 Z2819 53)⟩⟩,⟨⟨(R u68 Z365 68),Z4594,(R u68 Z365 68),(R u68 Z365 68)⟩,⟨(R Z1415 u32 32),Z5681,(R Z1415 u32 32),(R Z1415 u32 32)⟩,⟨(R Z2293 u124 124),Z6895,(R Z2293 u124 124),(R Z2293 u124 124)⟩,⟨(R u121 (R u117 Z3148 117) 121),Z7838,(R u121 (R u117 Z3148 117) 121),(R u121 (R u117 Z3148 117) 121)⟩⟩,⟨⟨(R u68 Z586 68),(R (R Z4804 u14 14) u78 78),(R u68 Z586 68),(R u68 Z586 68)⟩,⟨(R u96 Z1643 96),(R Z5860 u124 124),(R u96 Z1643 96),(R u96 Z1643 96)⟩,⟨(R Z2449 u79 79),Z7022,(R Z2449 u79 79),(R Z2449 u79 79)⟩,Z3477⟩,⟨⟨Z924,(R (R (R Z4891 u14 14) u78 78) u124 124),Z924,Z924⟩,⟨Z1871,Z6190,Z1871,Z1871⟩,⟨Z2635,Z7236,Z2635,Z2635⟩,Z3713⟩⟩,⟨⟨⟨(R u68 Z168 68),(R (R Z4022 u14 14) u78 78),(R u68 Z168 68),(R u68 Z168 68)⟩,⟨(R u57 Z1248 57),(R Z5428 u124 124),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨(R u121 Z2123 121),Z6594,(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨(R u57 Z2921 57),Z7544,(R u57 Z2921 57),(R u57 Z2921 57)⟩⟩,⟨⟨(R u65 Z418 65),(R Z4728 u124 124),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨Z1473,Z5730,Z1473,Z1473⟩,⟨Z2346,Z6915,Z2346,Z2346⟩,Z3237⟩,⟨⟨(R u15 Z706 15),(R (R Z4824 u14 14) u78 78),(R u15 Z706 15),(R u15 Z706 15)⟩,⟨Z1726,Z5994,Z1726,Z1726⟩,⟨Z2467,Z7089,Z2467,Z2467⟩,Z3543⟩,⟨⟨(R u4 Z980 4),(R Z5085 u124 124),(R u4 Z980 4),(R u4 Z980 4)⟩,⟨Z1928,Z6274,Z1928,Z1928⟩,⟨(R (R Z2714 u120 120) u124 124),Z7278,(R (R Z2714 u120 120) u124 124),(R (R Z2714 u120 120) u124 124)⟩,Z3739⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3806,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u53 Z1038 53),(R (R Z5232 u87 87) u124 124),(R u53 Z1038 53),(R u53 Z1038 53)⟩,⟨Z1974,Z6374,Z1974,Z1974⟩,⟨(R u117 Z2745 117),Z7339,(R u117 Z2745 117),(R u117 Z2745 117)⟩⟩,⟨⟨Z244,(R Z4218 u87 87),Z244,Z244⟩,⟨Z1325,Z5494,Z1325,Z1325⟩,⟨Z2212,Z6682,Z2212,Z2212⟩,⟨(R u57 Z2954 57),Z7680,(R u57 Z2954 57),(R u57 Z2954 57)⟩⟩,⟨⟨(R (R Z491 u78 78) u106 106),(R (R (R Z4772 u14 14) u78 78) u87 87),(R (R Z491 u78 78) u106 106),(R (R Z491 u78 78) u106 106)⟩,⟨Z1535,(R (R Z5780 u106 106) u124 124),Z1535,Z1535⟩,⟨(R (R Z2400 u78 78) u106 106),Z6944,(R (R Z2400 u78 78) u106 106),(R (R Z2400 u78 78) u106 106)⟩,Z3339⟩,⟨⟨(R u15 Z731 15),(R (R Z4858 u14 14) u78 78),(R u15 Z731 15),(R u15 Z731 15)⟩,⟨Z1808,Z6077,Z1808,Z1808⟩,⟨(R Z2503 u128 128),Z7180,(R Z2503 u128 128),(R Z2503 u128 128)⟩,Z3594⟩⟩,⟨⟨⟨(R u68 (R u65 Z62 65) 68),Z3873,(R u68 (R u65 Z62 65) 68),(R u68 (R u65 Z62 65) 68)⟩,⟨Z1113,(R (R Z5289 u87 87) u124 124),Z1113,Z1113⟩,⟨Z2024,Z6454,Z2024,Z2024⟩,⟨(R u117 Z2785 117),Z7386,(R u117 Z2785 117),(R u117 Z2785 117)⟩⟩,⟨⟨Z334,Z4414,Z334,Z334⟩,⟨Z1364,(R Z5584 u124 124),Z1364,Z1364⟩,⟨Z2254,Z6809,Z2254,Z2254⟩,⟨(R u64 Z3064 64),Z7744,(R u64 Z3064 64),(R u64 Z3064 64)⟩⟩,⟨⟨(R u4 Z555 4),(R (R Z4790 u14 14) u78 78),(R u4 Z555 4),(R u4 Z555 4)⟩,⟨(R u15 Z1573 15),Z5818,(R u15 Z1573 15),(R u15 Z1573 15)⟩,⟨(R u15 Z2420 15),Z6990,(R u15 Z2420 15),(R u15 Z2420 15)⟩,Z3417⟩,⟨⟨Z885,(R (R Z4876 u14 14) u78 78),Z885,Z885⟩,⟨Z1839,Z6138,Z1839,Z1839⟩,⟨Z2581,Z7200,Z2581,Z2581⟩,Z3652⟩⟩,⟨⟨⟨(R u4 Z155 4),(R (R Z3987 u14 14) u78 78),(R u4 Z155 4),(R u4 Z155 4)⟩,⟨Z1154,(R (R Z5379 u106 106) u124 124),Z1154,Z1154⟩,⟨Z2071,Z6526,Z2071,Z2071⟩,⟨(R u117 Z2843 117),Z7479,(R u117 Z2843 117),(R u117 Z2843 117)⟩⟩,⟨⟨(R u68 Z372 68),Z4622,(R u68 Z372 68),(R u68 Z372 68)⟩,⟨(R u96 Z1421 96),(R Z5695 u124 124),(R u96 Z1421 96),(R u96 Z1421 96)⟩,⟨Z2302,Z6902,Z2302,Z2302⟩,⟨(R u64 Z3171 64),Z7846,(R u64 Z3171 64),(R u64 Z3171 64)⟩⟩,⟨⟨(R u68 Z592 68),(R (R Z4808 u14 14) u78 78),(R u68 Z592 68),(R u68 Z592 68)⟩,⟨(R (R u96 Z1655 96) u128 128),(R Z5872 u124 124),(R (R u96 Z1655 96) u128 128),(R (R u96 Z1655 96) u128 128)⟩,⟨Z2454,Z7031,Z2454,Z2454⟩,Z3498⟩,⟨⟨Z941,(R (R Z4896 u14 14) u78 78),Z941,Z941⟩,⟨(R u53 Z1888 53),Z6214,(R u53 Z1888 53),(R u53 Z1888 53)⟩,⟨(R Z2661 u123 123),Z7244,(R Z2661 u123 123),(R Z2661 u123 123)⟩,Z3722⟩⟩,⟨⟨⟨(R u68 Z172 68),(R (R Z4028 u14 14) u78 78),(R u68 Z172 68),(R u68 Z172 68)⟩,⟨(R u121 Z1271 121),(R Z5451 u124 124),(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨(R Z2131 u106 106),Z6614,(R Z2131 u106 106),(R Z2131 u106 106)⟩,⟨(R u57 Z2927 57),Z7579,(R u57 Z2927 57),(R u57 Z2927 57)⟩⟩,⟨⟨(R u65 Z427 65),(R (R Z4752 u14 14) u78 78),(R u65 Z427 65),(R u65 Z427 65)⟩,⟨Z1490,Z5745,Z1490,Z1490⟩,⟨Z2350,Z6923,Z2350,Z2350⟩,(R (R Z3260 u123 123) u128 128)⟩,⟨⟨(R u15 Z710 15),(R (R Z4840 u14 14) u78 78),(R u15 Z710 15),(R u15 Z710 15)⟩,⟨Z1736,Z6010,Z1736,Z1736⟩,⟨(R u64 Z2471 64),Z7116,(R u64 Z2471 64),(R u64 Z2471 64)⟩,Z3563⟩,⟨⟨(R u4 Z987 4),Z5114,(R u4 Z987 4),(R u4 Z987 4)⟩,⟨Z1942,Z6298,Z1942,Z1942⟩,⟨(R (R Z2718 u120 120) u124 124),Z7284,(R (R Z2718 u120 120) u124 124),(R (R Z2718 u120 120) u124 124)⟩,Z3775⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3783,(R u1 Z8 1),(R u1 Z8 1)⟩,⟨(R u68 Z1004 68),Z5158,(R u68 Z1004 68),(R u68 Z1004 68)⟩,⟨Z1957,Z6322,Z1957,Z1957⟩,⟨(R u53 Z2731 53),Z7295,(R u53 Z2731 53),(R u53 Z2731 53)⟩⟩,⟨⟨(R u1 Z180 1),(R (R Z4044 u14 14) u78 78),(R u1 Z180 1),(R u1 Z180 1)⟩,⟨Z1288,(R Z5468 u106 106),Z1288,Z1288⟩,⟨Z2151,Z6634,Z2151,Z2151⟩,⟨(R u121 Z2942 121),Z7599,(R u121 Z2942 121),(R u121 Z2942 121)⟩⟩,⟨⟨Z440,(R (R (R Z4758 u14 14) u78 78) u106 106),Z440,Z440⟩,⟨Z1499,(R (R Z5758 u106 106) u124 124),Z1499,Z1499⟩,⟨Z2359,Z6929,Z2359,Z2359⟩,(R u64 (R u56 Z3269 56) 64)⟩,⟨⟨(R u15 Z715 15),(R (R (R Z4846 u14 14) u78 78) u124 124),(R u15 Z715 15),(R u15 Z715 15)⟩,⟨(R Z1762 u106 106),Z6033,(R Z1762 u106 106),(R Z1762 u106 106)⟩,⟨Z2482,Z7131,Z2482,Z2482⟩,Z3575⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3835,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u117 Z1069 117),(R Z5263 u87 87),(R u117 Z1069 117),(R u117 Z1069 117)⟩,⟨Z1984,Z6402,Z1984,Z1984⟩,⟨(R u117 Z2751 117),Z7350,(R u117 Z2751 117),(R u117 Z2751 117)⟩⟩,⟨⟨(R Z275 u78 78),(R Z4246 u87 87),(R Z275 u78 78),(R Z275 u78 78)⟩,⟨(R Z1338 u122 122),Z5502,(R Z1338 u122 122),(R Z1338 u122 122)⟩,⟨Z2228,Z6715,Z2228,Z2228⟩,⟨(R u57 Z3002 57),Z7692,(R u57 Z3002 57),(R u57 Z3002 57)⟩⟩,⟨⟨Z523,(R (R (R Z4777 u14 14) u78 78) u87 87),Z523,Z523⟩,⟨(R Z1551 u78 78),(R Z5788 u106 106),(R Z1551 u78 78),(R Z1551 u78 78)⟩,⟨(R u15 Z2408 15),Z6962,(R u15 Z2408 15),(R u15 Z2408 15)⟩,Z3355⟩,⟨⟨(R (R Z806 u78 78) u79 79),(R (R (R Z4863 u14 14) u78 78) u106 106),(R (R Z806 u78 78) u79 79),(R (R Z806 u78 78) u79 79)⟩,⟨Z1817,Z6090,Z1817,Z1817⟩,⟨(R u57 (R u53 Z2512 53) 57),Z7185,(R u57 (R u53 Z2512 53) 57),(R u57 (R u53 Z2512 53) 57)⟩,Z3620⟩⟩,⟨⟨⟨(R u4 (R u1 Z90 1) 4),Z3879,(R u4 (R u1 Z90 1) 4),(R u4 (R u1 Z90 1) 4)⟩,⟨Z1119,(R Z5302 u87 87),Z1119,Z1119⟩,⟨Z2029,Z6478,Z2029,Z2029⟩,⟨Z2806,Z7431,Z2806,Z2806⟩⟩,⟨⟨(R u4 Z345 4),Z4494,(R u4 Z345 4),(R u4 Z345 4)⟩,⟨(R Z1389 u123 123),(R Z5663 u106 106),(R Z1389 u123 123),(R Z1389 u123 123)⟩,⟨Z2268,Z6830,Z2268,Z2268⟩,⟨Z3076,Z7789,Z3076,Z3076⟩⟩,⟨⟨(R u4 Z564 4),(R (R (R Z4796 u14 14) u78 78) u124 124),(R u4 Z564 4),(R u4 Z564 4)⟩,⟨(R (R Z1605 u79 79) u87 87),(R Z5835 u124 124),(R (R Z1605 u79 79) u87 87),(R (R Z1605 u79 79) u87 87)⟩,⟨Z2432,Z7004,Z2432,Z2432⟩,Z3430⟩,⟨⟨Z901,(R (R Z4882 u14 14) u78 78),Z901,Z901⟩,⟨(R u68 Z1857 68),Z6158,(R u68 Z1857 68),(R u68 Z1857 68)⟩,⟨(R Z2608 u122 122),Z7223,(R Z2608 u122 122),(R Z2608 u122 122)⟩,Z3684⟩⟩,⟨⟨⟨(R u68 Z161 68),(R (R Z3996 u14 14) u78 78),(R u68 Z161 68),(R u68 Z161 68)⟩,⟨(R u96 Z1219 96),Z5396,(R u96 Z1219 96),(R u96 Z1219 96)⟩,⟨(R Z2081 u120 120),Z6554,(R Z2081 u120 120),(R Z2081 u120 120)⟩,⟨(R u64 (R u56 Z2877 56) 64),Z7501,(R u64 (R u56 Z2877 56) 64),(R u64 (R u56 Z2877 56) 64)⟩⟩,⟨⟨Z387,(R Z4684 u124 124),Z387,Z387⟩,⟨(R Z1444 u124 124),(R Z5715 u106 106),(R Z1444 u124 124),(R Z1444 u124 124)⟩,⟨Z2320,Z6908,Z2320,Z2320⟩,(R (R Z3206 u122 122) u128 128)⟩,⟨⟨Z644,(R (R Z4815 u14 14) u78 78),Z644,Z644⟩,⟨Z1680,Z5966,Z1680,Z1680⟩,⟨(R u64 Z2460 64),Z7042,(R u64 Z2460 64),(R u64 Z2460 64)⟩,Z3527⟩,⟨⟨Z967,(R Z5059 u87 87),Z967,Z967⟩,⟨(R u117 Z1907 117),Z6238,(R u117 Z1907 117),(R u117 Z1907 117)⟩,⟨Z2669,Z7254,Z2669,Z2669⟩,Z3729⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3789,(R u1 Z13 1),(R u1 Z13 1)⟩,⟨(R u68 Z1012 68),(R Z5191 u124 124),(R u68 Z1012 68),(R u68 Z1012 68)⟩,⟨Z1966,Z6338,Z1966,Z1966⟩,⟨(R u117 Z2737 117),Z7301,(R u117 Z2737 117),(R u117 Z2737 117)⟩⟩,⟨⟨(R u65 Z207 65),Z4127,(R u65 Z207 65),(R u65 Z207 65)⟩,⟨Z1300,(R Z5478 u124 124),Z1300,Z1300⟩,⟨Z2189,Z6654,Z2189,Z2189⟩,⟨(R u57 Z2947 57),Z7610,(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨(R Z462 u14 14),(R (R Z4762 u14 14) u78 78),(R Z462 u14 14),(R Z462 u14 14)⟩,⟨Z1509,(R (R Z5765 u106 106) u124 124),Z1509,Z1509⟩,⟨Z2376,Z6936,Z2376,Z2376⟩,(R u64 (R u56 Z3278 56) 64)⟩,⟨⟨(R u15 Z719 15),(R (R Z4850 u14 14) u78 78),(R u15 Z719 15),(R u15 Z719 15)⟩,⟨Z1768,Z6046,Z1768,Z1768⟩,⟨Z2489,Z7143,Z2489,Z2489⟩,Z3582⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3841,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z1088,(R (R Z5270 u87 87) u106 106),Z1088,Z1088⟩,⟨Z2001,Z6418,Z2001,Z2001⟩,⟨(R u56 (R u53 Z2756 53) 56),Z7359,(R u56 (R u53 Z2756 53) 56),(R u56 (R u53 Z2756 53) 56)⟩⟩,⟨⟨Z281,Z4306,Z281,Z281⟩,⟨Z1346,Z5531,Z1346,Z1346⟩,⟨(R Z2239 u123 123),Z6758,(R Z2239 u123 123),(R Z2239 u123 123)⟩,⟨(R u57 Z3012 57),Z7701,(R u57 Z3012 57),(R u57 Z3012 57)⟩⟩,⟨⟨(R Z541 u79 79),(R (R (R Z4782 u14 14) u78 78) u87 87),(R Z541 u79 79),(R Z541 u79 79)⟩,⟨Z1566,Z5801,Z1566,Z1566⟩,⟨Z2413,Z6969,Z2413,Z2413⟩,Z3375⟩,⟨⟨(R u65 Z845 65),(R (R Z4868 u14 14) u78 78),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨(R u4 Z1828 4),Z6110,(R u4 Z1828 4),(R u4 Z1828 4)⟩,⟨(R u121 (R u117 Z2538 117) 121),Z7192,(R u121 (R u117 Z2538 117) 121),(R u121 (R u117 Z2538 117) 121)⟩,Z3639⟩⟩,⟨⟨⟨(R u68 (R u65 Z116 65) 68),Z3884,(R u68 (R u65 Z116 65) 68),(R u68 (R u65 Z116 65) 68)⟩,⟨Z1127,(R (R Z5311 u87 87) u124 124),Z1127,Z1127⟩,⟨(R u56 Z2038 56),Z6498,(R u56 Z2038 56),(R u56 Z2038 56)⟩,⟨(R u56 (R u53 Z2810 53) 56),Z7455,(R u56 (R u53 Z2810 53) 56),(R u56 (R u53 Z2810 53) 56)⟩⟩,⟨⟨(R u4 Z352 4),(R Z4572 u106 106),(R u4 Z352 4),(R u4 Z352 4)⟩,⟨(R Z1393 u123 123),Z5675,(R Z1393 u123 123),(R Z1393 u123 123)⟩,⟨(R Z2290 u106 106),Z6885,(R Z2290 u106 106),(R Z2290 u106 106)⟩,⟨(R u57 (R u53 Z3123 53) 57),Z7818,(R u57 (R u53 Z3123 53) 57),(R u57 (R u53 Z3123 53) 57)⟩⟩,⟨⟨(R u68 Z580 68),(R (R Z4801 u14 14) u78 78),(R u68 Z580 68),(R u68 Z580 68)⟩,⟨(R u96 Z1637 96),(R Z5854 u124 124),(R u96 Z1637 96),(R u96 Z1637 96)⟩,⟨Z2439,Z7013,Z2439,Z2439⟩,Z3470⟩,⟨⟨Z914,(R (R Z4887 u14 14) u78 78),Z914,Z914⟩,⟨(R u68 Z1863 68),Z6178,(R u68 Z1863 68),(R u68 Z1863 68)⟩,⟨Z2622,Z7233,Z2622,Z2622⟩,Z3707⟩⟩,⟨⟨⟨(R u68 Z165 68),(R (R (R Z4010 u14 14) u78 78) u106 106),(R u68 Z165 68),(R u68 Z165 68)⟩,⟨(R u57 Z1239 57),(R Z5415 u124 124),(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨(R u57 Z2089 57),Z6578,(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨(R u57 Z2916 57),Z7520,(R u57 Z2916 57),(R u57 Z2916 57)⟩⟩,⟨⟨(R u1 Z396 1),Z4708,(R u1 Z396 1),(R u1 Z396 1)⟩,⟨Z1470,Z5723,Z1470,Z1470⟩,⟨Z2342,Z6912,Z2342,Z2342⟩,(R u64 Z3217 64)⟩,⟨⟨(R (R Z648 u78 78) u79 79),(R (R Z4819 u14 14) u78 78),(R (R Z648 u78 78) u79 79),(R (R Z648 u78 78) u79 79)⟩,⟨(R u65 Z1700 65),Z5982,(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨(R u64 Z2464 64),Z7071,(R u64 Z2464 64),(R u64 Z2464 64)⟩,Z3539⟩,⟨⟨(R u4 Z973 4),Z5074,(R u4 Z973 4),(R u4 Z973 4)⟩,⟨(R u117 Z1914 117),Z6262,(R u117 Z1914 117),(R u117 Z1914 117)⟩,⟨Z2680,Z7263,Z2680,Z2680⟩,Z3735⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3801,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z1023,(R (R Z5219 u87 87) u124 124),Z1023,Z1023⟩,⟨Z1971,Z6362,Z1971,Z1971⟩,⟨(R u117 Z2742 117),Z7305,(R u117 Z2742 117),(R u117 Z2742 117)⟩⟩,⟨⟨(R u65 Z214 65),(R Z4198 u87 87),(R u65 Z214 65),(R u65 Z214 65)⟩,⟨Z1310,Z5489,Z1310,Z1310⟩,⟨Z2198,Z6666,Z2198,Z2198⟩,⟨(R u57 Z2951 57),Z7665,(R u57 Z2951 57),(R u57 Z2951 57)⟩⟩,⟨⟨(R Z487 u78 78),(R (R (R Z4768 u14 14) u78 78) u87 87),(R Z487 u78 78),(R Z487 u78 78)⟩,⟨(R u96 Z1528 96),(R Z5773 u106 106),(R u96 Z1528 96),(R u96 Z1528 96)⟩,⟨(R (R Z2396 u78 78) u106 106),Z6941,(R (R Z2396 u78 78) u106 106),(R (R Z2396 u78 78) u106 106)⟩,Z3321⟩,⟨⟨(R u15 Z728 15),(R (R Z4854 u14 14) u78 78),(R u15 Z728 15),(R u15 Z728 15)⟩,⟨Z1788,Z6062,Z1788,Z1788⟩,⟨Z2498,Z7176,Z2498,Z2498⟩,Z3589⟩⟩,⟨⟨⟨(R u4 (R u1 Z37 1) 4),Z3861,(R u4 (R u1 Z37 1) 4),(R u4 (R u1 Z37 1) 4)⟩,⟨Z1101,(R (R Z5282 u87 87) u124 124),Z1101,Z1101⟩,⟨Z2010,Z6434,Z2010,Z2010⟩,⟨(R u53 Z2760 53),Z7380,(R u53 Z2760 53),(R u53 Z2760 53)⟩⟩,⟨⟨(R Z329 u79 79),Z4368,(R Z329 u79 79),(R Z329 u79 79)⟩,⟨Z1358,Z5557,Z1358,Z1358⟩,⟨Z2243,Z6781,Z2243,Z2243⟩,⟨(R u64 Z3058 64),Z7730,(R u64 Z3058 64),(R u64 Z3058 64)⟩⟩,⟨⟨(R u4 Z548 4),(R (R Z4787 u14 14) u78 78),(R u4 Z548 4),(R u4 Z548 4)⟩,⟨(R u15 Z1570 15),Z5809,(R u15 Z1570 15),(R u15 Z1570 15)⟩,⟨(R u15 Z2417 15),Z6983,(R u15 Z2417 15),(R u15 Z2417 15)⟩,Z3412⟩,⟨⟨Z871,(R (R (R Z4873 u14 14) u78 78) u124 124),Z871,Z871⟩,⟨(R u4 Z1836 4),Z6126,(R u4 Z1836 4),(R u4 Z1836 4)⟩,⟨Z2560,Z7197,Z2560,Z2560⟩,Z3645⟩⟩,⟨⟨⟨(R u4 Z152 4),(R (R (R Z3982 u14 14) u78 78) u87 87),(R u4 Z152 4),(R u4 Z152 4)⟩,⟨Z1146,Z5333,Z1146,Z1146⟩,⟨Z2061,Z6513,Z2061,Z2061⟩,⟨(R u53 Z2820 53),Z7475,(R u53 Z2820 53),(R u53 Z2820 53)⟩⟩,⟨⟨(R u68 Z366 68),Z4600,(R u68 Z366 68),(R u68 Z366 68)⟩,⟨Z1418,Z5685,Z1418,Z1418⟩,⟨(R (R Z2294 u106 106) u124 124),Z6898,(R (R Z2294 u106 106) u124 124),(R (R Z2294 u106 106) u124 124)⟩,⟨(R u121 (R u117 Z3149 117) 121),Z7840,(R u121 (R u117 Z3149 117) 121),(R u121 (R u117 Z3149 117) 121)⟩⟩,⟨⟨(R u68 Z587 68),(R (R Z4805 u14 14) u78 78),(R u68 Z587 68),(R u68 Z587 68)⟩,⟨(R u96 Z1644 96),(R Z5861 u124 124),(R u96 Z1644 96),(R u96 Z1644 96)⟩,⟨(R Z2450 u79 79),Z7024,(R Z2450 u79 79),(R Z2450 u79 79)⟩,Z3489⟩,⟨⟨Z935,(R (R Z4892 u14 14) u78 78),Z935,Z935⟩,⟨(R u53 Z1874 53),Z6202,(R u53 Z1874 53),(R u53 Z1874 53)⟩,⟨Z2639,Z7238,Z2639,Z2639⟩,Z3718⟩⟩,⟨⟨⟨(R u68 Z169 68),(R (R Z4023 u14 14) u78 78),(R u68 Z169 68),(R u68 Z169 68)⟩,⟨(R u121 Z1265 121),Z5429,(R u121 Z1265 121),(R u121 Z1265 121)⟩,⟨(R u121 Z2125 121),Z6602,(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨(R u57 Z2922 57),Z7567,(R u57 Z2922 57),(R u57 Z2922 57)⟩⟩,⟨⟨(R u65 Z421 65),Z4730,(R u65 Z421 65),(R u65 Z421 65)⟩,⟨Z1476,Z5731,Z1476,Z1476⟩,⟨Z2347,Z6917,Z2347,Z2347⟩,Z3257⟩,⟨⟨(R u15 Z707 15),(R (R Z4825 u14 14) u78 78),(R u15 Z707 15),(R u15 Z707 15)⟩,⟨Z1729,Z5998,Z1729,Z1729⟩,⟨(R u64 Z2468 64),Z7096,(R u64 Z2468 64),(R u64 Z2468 64)⟩,Z3547⟩,⟨⟨(R u4 Z982 4),Z5087,(R u4 Z982 4),(R u4 Z982 4)⟩,⟨Z1935,Z6278,Z1935,Z1935⟩,⟨(R Z2715 u120 120),Z7279,(R Z2715 u120 120),(R Z2715 u120 120)⟩,Z3741⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3809,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z1044,(R Z5233 u87 87),Z1044,Z1044⟩,⟨Z1975,Z6378,Z1975,Z1975⟩,⟨(R u117 Z2747 117),Z7340,(R u117 Z2747 117),(R u117 Z2747 117)⟩⟩,⟨⟨(R Z249 u14 14),(R Z4222 u87 87),(R Z249 u14 14),(R Z249 u14 14)⟩,⟨Z1326,(R Z5496 u124 124),Z1326,Z1326⟩,⟨Z2215,Z6690,Z2215,Z2215⟩,⟨(R u57 Z2955 57),Z7683,(R u57 Z2955 57),(R u57 Z2955 57)⟩⟩,⟨⟨(R (R Z492 u78 78) u106 106),(R (R (R Z4773 u14 14) u78 78) u87 87),(R (R Z492 u78 78) u106 106),(R (R Z492 u78 78) u106 106)⟩,⟨(R u96 Z1537 96),(R Z5781 u106 106),(R u96 Z1537 96),(R u96 Z1537 96)⟩,⟨Z2401,Z6950,Z2401,Z2401⟩,Z3341⟩,⟨⟨Z758,(R (R (R Z4859 u14 14) u78 78) u106 106),Z758,Z758⟩,⟨Z1813,Z6078,Z1813,Z1813⟩,⟨(R Z2504 u128 128),Z7181,(R Z2504 u128 128),(R Z2504 u128 128)⟩,Z3595⟩⟩,⟨⟨⟨(R u68 (R u65 Z63 65) 68),Z3874,(R u68 (R u65 Z63 65) 68),(R u68 (R u65 Z63 65) 68)⟩,⟨Z1114,(R Z5290 u87 87),Z1114,Z1114⟩,⟨Z2025,Z6462,Z2025,Z2025⟩,⟨(R u117 Z2786 117),Z7389,(R u117 Z2786 117),(R u117 Z2786 117)⟩⟩,⟨⟨(R u4 Z335 4),Z4470,(R u4 Z335 4),(R u4 Z335 4)⟩,⟨Z1367,(R Z5585 u124 124),Z1367,Z1367⟩,⟨Z2259,Z6821,Z2259,Z2259⟩,⟨(R u64 Z3069 64),Z7759,(R u64 Z3069 64),(R u64 Z3069 64)⟩⟩,⟨⟨(R u4 Z557 4),(R (R Z4791 u14 14) u78 78),(R u4 Z557 4),(R u4 Z557 4)⟩,⟨(R u96 Z1580 96),Z5821,(R u96 Z1580 96),(R u96 Z1580 96)⟩,⟨(R u15 Z2421 15),Z6992,(R u15 Z2421 15),(R u15 Z2421 15)⟩,Z3418⟩,⟨⟨Z887,(R (R Z4877 u14 14) u78 78),Z887,Z887⟩,⟨(R u68 Z1848 68),Z6142,(R u68 Z1848 68),(R u68 Z1848 68)⟩,⟨Z2582,Z7206,Z2582,Z2582⟩,Z3671⟩⟩,⟨⟨⟨(R u4 Z156 4),(R (R Z3988 u14 14) u78 78),(R u4 Z156 4),(R u4 Z156 4)⟩,⟨Z1155,(R Z5380 u106 106),Z1155,Z1155⟩,⟨(R Z2077 u120 120),Z6534,(R Z2077 u120 120),(R Z2077 u120 120)⟩,⟨(R u117 Z2844 117),Z7480,(R u117 Z2844 117),(R u117 Z2844 117)⟩⟩,⟨⟨(R u68 Z373 68),Z4626,(R u68 Z373 68),(R u68 Z373 68)⟩,⟨(R u96 Z1425 96),(R Z5699 u124 124),(R u96 Z1425 96),(R u96 Z1425 96)⟩,⟨Z2310,Z6903,Z2310,Z2310⟩,(R u64 Z3174 64)⟩,⟨⟨Z599,(R (R (R Z4810 u14 14) u78 78) u124 124),Z599,Z599⟩,⟨(R (R u96 Z1656 96) u128 128),Z5923,(R (R u96 Z1656 96) u128 128),(R (R u96 Z1656 96) u128 128)⟩,⟨Z2455,Z7034,Z2455,Z2455⟩,Z3500⟩,⟨⟨Z942,(R (R Z4897 u14 14) u78 78),Z942,Z942⟩,⟨(R u53 Z1891 53),Z6218,(R u53 Z1891 53),(R u53 Z1891 53)⟩,⟨(R Z2665 u123 123),Z7245,(R Z2665 u123 123),(R Z2665 u123 123)⟩,Z3724⟩⟩,⟨⟨⟨(R u68 Z173 68),(R (R Z4030 u14 14) u78 78),(R u68 Z173 68),(R u68 Z173 68)⟩,⟨(R u121 Z1274 121),Z5457,(R u121 Z1274 121),(R u121 Z1274 121)⟩,⟨Z2140,Z6618,Z2140,Z2140⟩,⟨(R u57 Z2928 57),Z7582,(R u57 Z2928 57),(R u57 Z2928 57)⟩⟩,⟨⟨(R u65 Z428 65),(R (R Z4753 u14 14) u78 78),(R u65 Z428 65),(R u65 Z428 65)⟩,⟨Z1495,(R Z5750 u124 124),Z1495,Z1495⟩,⟨Z2351,Z6924,Z2351,Z2351⟩,(R Z3263 u123 123)⟩,⟨⟨(R u15 Z711 15),(R (R Z4841 u14 14) u78 78),(R u15 Z711 15),(R u15 Z711 15)⟩,⟨Z1739,Z6014,Z1739,Z1739⟩,⟨Z2472,Z7119,Z2472,Z2472⟩,Z3566⟩,⟨⟨(R u4 Z989 4),(R Z5135 u124 124),(R u4 Z989 4),(R u4 Z989 4)⟩,⟨Z1943,Z6302,Z1943,Z1943⟩,⟨(R u53 Z2724 53),Z7285,(R u53 Z2724 53),(R u53 Z2724 53)⟩,Z3776⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3784,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨(R u68 Z1006 68),Z5171,(R u68 Z1006 68),(R u68 Z1006 68)⟩,⟨Z1961,Z6326,Z1961,Z1961⟩,⟨(R u53 Z2732 53),Z7297,(R u53 Z2732 53),(R u53 Z2732 53)⟩⟩,⟨⟨(R u1 Z181 1),(R (R Z4046 u14 14) u78 78),(R u1 Z181 1),(R u1 Z181 1)⟩,⟨Z1294,(R (R Z5470 u106 106) u124 124),Z1294,Z1294⟩,⟨Z2154,Z6638,Z2154,Z2154⟩,⟨(R u121 Z2943 121),Z7600,(R u121 Z2943 121),(R u121 Z2943 121)⟩⟩,⟨⟨Z450,(R (R Z4759 u14 14) u78 78),Z450,Z450⟩,⟨Z1500,(R Z5759 u106 106),Z1500,Z1500⟩,⟨Z2360,Z6933,Z2360,Z2360⟩,(R u64 Z3270 64)⟩,⟨⟨(R u15 Z716 15),(R (R Z4847 u14 14) u78 78),(R u15 Z716 15),(R u15 Z716 15)⟩,⟨(R Z1763 u106 106),Z6034,(R Z1763 u106 106),(R Z1763 u106 106)⟩,⟨Z2484,Z7132,Z2484,Z2484⟩,Z3577⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3837,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z1076,(R (R Z5265 u87 87) u124 124),Z1076,Z1076⟩,⟨Z1986,Z6406,Z1986,Z1986⟩,⟨(R u117 Z2752 117),Z7351,(R u117 Z2752 117),(R u117 Z2752 117)⟩⟩,⟨⟨(R Z276 u78 78),(R Z4252 u87 87),(R Z276 u78 78),(R Z276 u78 78)⟩,⟨(R Z1339 u122 122),(R Z5506 u124 124),(R Z1339 u122 122),(R Z1339 u122 122)⟩,⟨Z2233,Z6716,Z2233,Z2233⟩,⟨(R u57 Z3003 57),Z7695,(R u57 Z3003 57),(R u57 Z3003 57)⟩⟩,⟨⟨Z529,(R (R (R Z4778 u14 14) u78 78) u87 87),Z529,Z529⟩,⟨Z1553,Z5789,Z1553,Z1553⟩,⟨(R u15 Z2410 15),Z6964,(R u15 Z2410 15),(R u15 Z2410 15)⟩,Z3359⟩,⟨⟨(R u1 Z814 1),(R (R (R (R Z4865 u14 14) u78 78) u106 106) u124 124),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z1818,Z6094,Z1818,Z1818⟩,⟨(R u57 (R u53 Z2518 53) 57),Z7186,(R u57 (R u53 Z2518 53) 57),(R u57 (R u53 Z2518 53) 57)⟩,Z3621⟩⟩,⟨⟨⟨(R u4 (R u1 Z91 1) 4),Z3881,(R u4 (R u1 Z91 1) 4),(R u4 (R u1 Z91 1) 4)⟩,⟨Z1124,(R (R Z5304 u87 87) u124 124),Z1124,Z1124⟩,⟨Z2030,Z6482,Z2030,Z2030⟩,⟨(R u56 (R u53 Z2807 53) 56),Z7432,(R u56 (R u53 Z2807 53) 56),(R u56 (R u53 Z2807 53) 56)⟩⟩,⟨⟨(R u4 Z346 4),Z4509,(R u4 Z346 4),(R u4 Z346 4)⟩,⟨(R Z1390 u123 123),(R Z5664 u106 106),(R Z1390 u123 123),(R Z1390 u123 123)⟩,⟨Z2273,Z6861,Z2273,Z2273⟩,⟨(R u57 (R u53 Z3110 53) 57),Z7805,(R u57 (R u53 Z3110 53) 57),(R u57 (R u53 Z3110 53) 57)⟩⟩,⟨⟨(R u4 Z566 4),(R (R Z4797 u14 14) u78 78),(R u4 Z566 4),(R u4 Z566 4)⟩,⟨(R u96 Z1633 96),Z5838,(R u96 Z1633 96),(R u96 Z1633 96)⟩,⟨Z2433,Z7005,Z2433,Z2433⟩,Z3462⟩,⟨⟨Z908,(R (R Z4883 u14 14) u78 78),Z908,Z908⟩,⟨(R u68 Z1859 68),Z6162,(R u68 Z1859 68),(R u68 Z1859 68)⟩,⟨Z2609,Z7227,Z2609,Z2609⟩,Z3686⟩⟩,⟨⟨⟨(R u68 Z162 68),(R (R Z4002 u14 14) u78 78),(R u68 Z162 68),(R u68 Z162 68)⟩,⟨(R u96 Z1222 96),Z5402,(R u96 Z1222 96),(R u96 Z1222 96)⟩,⟨(R Z2082 u120 120),Z6558,(R Z2082 u120 120),(R Z2082 u120 120)⟩,⟨(R u56 Z2878 56),Z7510,(R u56 Z2878 56),(R u56 Z2878 56)⟩⟩,⟨⟨(R u1 Z389 1),(R Z4698 u124 124),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨Z1447,Z5719,Z1447,Z1447⟩,⟨Z2321,Z6909,Z2321,Z2321⟩,(R (R Z3207 u122 122) u128 128)⟩,⟨⟨Z645,(R (R (R Z4816 u14 14) u78 78) u106 106),Z645,Z645⟩,⟨(R u65 Z1689 65),Z5970,(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨Z2461,Z7044,Z2461,Z2461⟩,Z3530⟩,⟨⟨(R Z968 u87 87),(R (R Z5070 u87 87) u124 124),(R Z968 u87 87),(R Z968 u87 87)⟩,⟨(R u117 Z1909 117),Z6242,(R u117 Z1909 117),(R u117 Z1909 117)⟩,⟨(R u56 Z2671 56),Z7259,(R u56 Z2671 56),(R u56 Z2671 56)⟩,Z3730⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3791,(R u1 Z14 1),(R u1 Z14 1)⟩,⟨(R u68 Z1013 68),Z5192,(R u68 Z1013 68),(R u68 Z1013 68)⟩,⟨Z1968,Z6342,Z1968,Z1968⟩,⟨(R u117 Z2738 117),Z7302,(R u117 Z2738 117),(R u117 Z2738 117)⟩⟩,⟨⟨(R u65 Z208 65),(R Z4178 u124 124),(R u65 Z208 65),(R u65 Z208 65)⟩,⟨Z1302,Z5479,Z1302,Z1302⟩,⟨Z2194,Z6658,Z2194,Z2194⟩,⟨(R u57 Z2948 57),Z7641,(R u57 Z2948 57),(R u57 Z2948 57)⟩⟩,⟨⟨Z464,(R (R (R Z4765 u14 14) u78 78) u124 124),Z464,Z464⟩,⟨Z1518,(R Z5766 u106 106),Z1518,Z1518⟩,⟨Z2377,Z6937,Z2377,Z2377⟩,(R u64 (R u56 Z3281 56) 64)⟩,⟨⟨(R u15 Z720 15),(R (R Z4851 u14 14) u78 78),(R u15 Z720 15),(R u15 Z720 15)⟩,⟨Z1773,Z6050,Z1773,Z1773⟩,⟨Z2491,Z7150,Z2491,Z2491⟩,Z3583⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3854,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z1090,(R (R (R Z5274 u87 87) u106 106) u124 124),Z1090,Z1090⟩,⟨Z2002,Z6422,Z2002,Z2002⟩,⟨(R u56 (R u53 Z2757 53) 56),Z7365,(R u56 (R u53 Z2757 53) 56),(R u56 (R u53 Z2757 53) 56)⟩⟩,⟨⟨(R u15 Z289 15),Z4342,(R u15 Z289 15),(R u15 Z289 15)⟩,⟨Z1347,(R Z5539 u124 124),Z1347,Z1347⟩,⟨(R Z2240 u123 123),Z6761,(R Z2240 u123 123),(R Z2240 u123 123)⟩,⟨(R u57 Z3013 57),Z7703,(R u57 Z3013 57),(R u57 Z3013 57)⟩⟩,⟨⟨(R Z544 u79 79),(R (R (R Z4783 u14 14) u78 78) u87 87),(R Z544 u79 79),(R Z544 u79 79)⟩,⟨(R u15 Z1567 15),Z5802,(R u15 Z1567 15),(R u15 Z1567 15)⟩,⟨(R u15 Z2414 15),Z6976,(R u15 Z2414 15),(R u15 Z2414 15)⟩,Z3376⟩,⟨⟨(R u65 Z849 65),(R (R Z4869 u14 14) u78 78),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R u4 Z1831 4),Z6114,(R u4 Z1831 4),(R u4 Z1831 4)⟩,⟨(R u121 (R u117 Z2544 117) 121),Z7193,(R u121 (R u117 Z2544 117) 121),(R u121 (R u117 Z2544 117) 121)⟩,Z3641⟩⟩,⟨⟨⟨(R u68 (R u65 Z117 65) 68),Z3885,(R u68 (R u65 Z117 65) 68),(R u68 (R u65 Z117 65) 68)⟩,⟨Z1134,(R Z5312 u87 87),Z1134,Z1134⟩,⟨(R u56 Z2044 56),Z6502,(R u56 Z2044 56),(R u56 Z2044 56)⟩,⟨(R u53 Z2817 53),Z7456,(R u53 Z2817 53),(R u53 Z2817 53)⟩⟩,⟨⟨(R u4 Z353 4),(R Z4582 u106 106),(R u4 Z353 4),(R u4 Z353 4)⟩,⟨Z1394,(R Z5677 u124 124),Z1394,Z1394⟩,⟨(R (R Z2291 u106 106) u124 124),Z6886,(R (R Z2291 u106 106) u124 124),(R (R Z2291 u106 106) u124 124)⟩,⟨(R u121 (R u117 Z3136 117) 121),Z7833,(R u121 (R u117 Z3136 117) 121),(R u121 (R u117 Z3136 117) 121)⟩⟩,⟨⟨(R u68 Z581 68),(R (R Z4802 u14 14) u78 78),(R u68 Z581 68),(R u68 Z581 68)⟩,⟨(R u96 Z1638 96),Z5855,(R u96 Z1638 96),(R u96 Z1638 96)⟩,⟨Z2441,Z7014,Z2441,Z2441⟩,Z3471⟩,⟨⟨Z915,(R (R Z4888 u14 14) u78 78),Z915,Z915⟩,⟨(R u68 Z1864 68),Z6182,(R u68 Z1864 68),(R u68 Z1864 68)⟩,⟨Z2623,Z7234,Z2623,Z2623⟩,Z3710⟩⟩,⟨⟨⟨(R u68 Z166 68),(R (R Z4014 u14 14) u78 78),(R u68 Z166 68),(R u68 Z166 68)⟩,⟨(R u57 Z1242 57),(R Z5416 u124 124),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨(R u57 Z2095 57),Z6581,(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨(R u57 Z2917 57),Z7522,(R u57 Z2917 57),(R u57 Z2917 57)⟩⟩,⟨⟨(R u1 Z398 1),(R Z4722 u124 124),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨Z1471,Z5724,Z1471,Z1471⟩,⟨Z2344,Z6913,Z2344,Z2344⟩,(R u64 Z3221 64)⟩,⟨⟨(R (R Z649 u78 78) u79 79),(R (R Z4821 u14 14) u78 78),(R (R Z649 u78 78) u79 79),(R (R Z649 u78 78) u79 79)⟩,⟨Z1712,Z5986,Z1712,Z1712⟩,⟨Z2465,Z7076,Z2465,Z2465⟩,Z3540⟩,⟨⟨(R u4 Z976 4),(R Z5078 u106 106),(R u4 Z976 4),(R u4 Z976 4)⟩,⟨(R u117 Z1917 117),Z6266,(R u117 Z1917 117),(R u117 Z1917 117)⟩,⟨Z2690,Z7266,Z2690,Z2690⟩,Z3737⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3803,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R u53 Z1027 53),(R Z5220 u87 87),(R u53 Z1027 53),(R u53 Z1027 53)⟩,⟨Z1972,Z6366,Z1972,Z1972⟩,⟨(R u117 Z2743 117),Z7334,(R u117 Z2743 117),(R u117 Z2743 117)⟩⟩,⟨⟨Z225,(R Z4206 u87 87),Z225,Z225⟩,⟨Z1311,Z5492,Z1311,Z1311⟩,⟨Z2207,Z6674,Z2207,Z2207⟩,⟨(R u57 Z2952 57),Z7674,(R u57 Z2952 57),(R u57 Z2952 57)⟩⟩,⟨⟨(R (R Z488 u78 78) u106 106),(R (R (R Z4769 u14 14) u78 78) u87 87),(R (R Z488 u78 78) u106 106),(R (R Z488 u78 78) u106 106)⟩,⟨(R u96 Z1530 96),(R (R Z5776 u106 106) u124 124),(R u96 Z1530 96),(R u96 Z1530 96)⟩,⟨(R (R Z2397 u78 78) u106 106),Z6942,(R (R Z2397 u78 78) u106 106),(R (R Z2397 u78 78) u106 106)⟩,Z3331⟩,⟨⟨(R u15 Z729 15),(R (R (R Z4856 u14 14) u78 78) u124 124),(R u15 Z729 15),(R u15 Z729 15)⟩,⟨Z1789,Z6070,Z1789,Z1789⟩,⟨(R Z2501 u128 128),Z7178,(R Z2501 u128 128),(R Z2501 u128 128)⟩,Z3591⟩⟩,⟨⟨⟨(R u4 (R u1 Z38 1) 4),Z3866,(R u4 (R u1 Z38 1) 4),(R u4 (R u1 Z38 1) 4)⟩,⟨Z1103,(R Z5283 u87 87),Z1103,Z1103⟩,⟨Z2012,Z6442,Z2012,Z2012⟩,⟨(R u53 Z2762 53),Z7383,(R u53 Z2762 53),(R u53 Z2762 53)⟩⟩,⟨⟨(R (R Z332 u79 79) u87 87),Z4394,(R (R Z332 u79 79) u87 87),(R (R Z332 u79 79) u87 87)⟩,⟨Z1359,(R Z5563 u124 124),Z1359,Z1359⟩,⟨Z2245,Z6787,Z2245,Z2245⟩,⟨Z3061,Z7739,Z3061,Z3061⟩⟩,⟨⟨(R u4 Z551 4),(R (R Z4788 u14 14) u78 78),(R u4 Z551 4),(R u4 Z551 4)⟩,⟨Z1571,(R Z5814 u124 124),Z1571,Z1571⟩,⟨Z2418,Z6986,Z2418,Z2418⟩,Z3413⟩,⟨⟨Z879,(R (R Z4874 u14 14) u78 78),Z879,Z879⟩,⟨(R u4 Z1837 4),Z6130,(R u4 Z1837 4),(R u4 Z1837 4)⟩,⟨Z2573,Z7198,Z2573,Z2573⟩,Z3649⟩⟩,⟨⟨⟨(R u4 Z153 4),(R (R (R Z3984 u14 14) u78 78) u87 87),(R u4 Z153 4),(R u4 Z153 4)⟩,⟨Z1151,Z5338,Z1151,Z1151⟩,⟨Z2065,Z6514,Z2065,Z2065⟩,⟨(R u53 Z2821 53),Z7476,(R u53 Z2821 53),(R u53 Z2821 53)⟩⟩,⟨⟨(R u68 Z367 68),Z4604,(R u68 Z367 68),(R u68 Z367 68)⟩,⟨(R Z1419 u32 32),Z5691,(R Z1419 u32 32),(R Z1419 u32 32)⟩,⟨Z2295,Z6899,Z2295,Z2295⟩,⟨Z3158,Z7843,Z3158,Z3158⟩⟩,⟨⟨(R u68 Z589 68),(R (R Z4806 u14 14) u78 78),(R u68 Z589 68),(R u68 Z589 68)⟩,⟨(R u96 Z1646 96),(R Z5866 u124 124),(R u96 Z1646 96),(R u96 Z1646 96)⟩,⟨(R Z2451 u79 79),Z7025,(R Z2451 u79 79),(R Z2451 u79 79)⟩,Z3493⟩,⟨⟨Z938,(R (R Z4893 u14 14) u78 78),Z938,Z938⟩,⟨(R u53 Z1879 53),Z6206,(R u53 Z1879 53),(R u53 Z1879 53)⟩,⟨Z2649,Z7239,Z2649,Z2649⟩,Z3719⟩⟩,⟨⟨⟨(R u68 Z170 68),(R (R Z4024 u14 14) u78 78),(R u68 Z170 68),(R u68 Z170 68)⟩,⟨(R u121 Z1268 121),Z5430,(R u121 Z1268 121),(R u121 Z1268 121)⟩,⟨(R u121 Z2126 121),Z6606,(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨(R u57 Z2925 57),Z7576,(R u57 Z2925 57),(R u57 Z2925 57)⟩⟩,⟨⟨(R u65 Z422 65),Z4732,(R u65 Z422 65),(R u65 Z422 65)⟩,⟨Z1485,Z5733,Z1485,Z1485⟩,⟨Z2348,Z6920,Z2348,Z2348⟩,(R (R Z3258 u123 123) u128 128)⟩,⟨⟨(R u15 Z708 15),(R (R Z4838 u14 14) u78 78),(R u15 Z708 15),(R u15 Z708 15)⟩,⟨Z1734,Z6002,Z1734,Z1734⟩,⟨Z2469,Z7098,Z2469,Z2469⟩,Z3548⟩,⟨⟨(R u4 Z984 4),(R Z5099 u124 124),(R u4 Z984 4),(R u4 Z984 4)⟩,⟨Z1937,Z6286,Z1937,Z1937⟩,⟨(R Z2716 u124 124),Z7280,(R Z2716 u124 124),(R Z2716 u124 124)⟩,Z3756⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3823,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R u117 Z1056 117),(R Z5234 u87 87),(R u117 Z1056 117),(R u117 Z1056 117)⟩,⟨Z1976,Z6382,Z1976,Z1976⟩,⟨(R u117 Z2748 117),Z7341,(R u117 Z2748 117),(R u117 Z2748 117)⟩⟩,⟨⟨(R Z250 u14 14),(R Z4226 u87 87),(R Z250 u14 14),(R Z250 u14 14)⟩,⟨Z1328,Z5498,Z1328,Z1328⟩,⟨Z2220,Z6694,Z2220,Z2220⟩,⟨(R u57 Z2956 57),Z7685,(R u57 Z2956 57),(R u57 Z2956 57)⟩⟩,⟨⟨Z493,(R (R (R (R Z4774 u14 14) u78 78) u87 87) u106 106),Z493,Z493⟩,⟨(R u96 Z1539 96),(R Z5782 u106 106),(R u96 Z1539 96),(R u96 Z1539 96)⟩,⟨Z2402,Z6953,Z2402,Z2402⟩,Z3351⟩,⟨⟨(R (R Z784 u14 14) u32 32),(R (R (R Z4860 u14 14) u78 78) u106 106),(R (R Z784 u14 14) u32 32),(R (R Z784 u14 14) u32 32)⟩,⟨Z1814,Z6079,Z1814,Z1814⟩,⟨(R Z2505 u128 128),Z7182,(R Z2505 u128 128),(R Z2505 u128 128)⟩,Z3596⟩⟩,⟨⟨⟨(R u68 (R u65 Z64 65) 68),Z3875,(R u68 (R u65 Z64 65) 68),(R u68 (R u65 Z64 65) 68)⟩,⟨Z1115,(R Z5291 u87 87),Z1115,Z1115⟩,⟨Z2026,Z6466,Z2026,Z2026⟩,⟨(R u117 Z2787 117),Z7395,(R u117 Z2787 117),(R u117 Z2787 117)⟩⟩,⟨⟨(R u4 Z339 4),Z4472,(R u4 Z339 4),(R u4 Z339 4)⟩,⟨Z1372,Z5586,Z1372,Z1372⟩,⟨Z2264,Z6823,Z2264,Z2264⟩,⟨(R u64 Z3070 64),Z7761,(R u64 Z3070 64),(R u64 Z3070 64)⟩⟩,⟨⟨(R u4 Z560 4),(R (R Z4792 u14 14) u78 78),(R u4 Z560 4),(R u4 Z560 4)⟩,⟨(R u96 Z1583 96),Z5822,(R u96 Z1583 96),(R u96 Z1583 96)⟩,⟨Z2428,Z6995,Z2428,Z2428⟩,Z3420⟩,⟨⟨Z888,(R (R Z4878 u14 14) u78 78),Z888,Z888⟩,⟨(R u68 Z1851 68),Z6146,(R u68 Z1851 68),(R u68 Z1851 68)⟩,⟨Z2585,Z7217,Z2585,Z2585⟩,Z3675⟩⟩,⟨⟨⟨(R u4 Z157 4),(R (R Z3990 u14 14) u78 78),(R u4 Z157 4),(R u4 Z157 4)⟩,⟨Z1182,(R Z5381 u106 106),Z1182,Z1182⟩,⟨Z2078,Z6538,Z2078,Z2078⟩,⟨(R u117 Z2846 117),Z7483,(R u117 Z2846 117),(R u117 Z2846 117)⟩⟩,⟨⟨(R u68 Z377 68),Z4642,(R u68 Z377 68),(R u68 Z377 68)⟩,⟨(R u96 Z1426 96),(R Z5705 u124 124),(R u96 Z1426 96),(R u96 Z1426 96)⟩,⟨Z2316,Z6905,Z2316,Z2316⟩,Z3183⟩,⟨⟨(R u15 Z615 15),(R (R Z4811 u14 14) u78 78),(R u15 Z615 15),(R u15 Z615 15)⟩,⟨(R (R u96 Z1657 96) u128 128),Z5954,(R (R u96 Z1657 96) u128 128),(R (R u96 Z1657 96) u128 128)⟩,⟨Z2456,Z7037,Z2456,Z2456⟩,Z3501⟩,⟨⟨Z958,(R (R (R Z4901 u14 14) u78 78) u124 124),Z958,Z958⟩,⟨(R u117 Z1900 117),Z6222,(R u117 Z1900 117),(R u117 Z1900 117)⟩,⟨Z2666,Z7246,Z2666,Z2666⟩,Z3725⟩⟩,⟨⟨⟨(R u68 Z174 68),(R (R Z4032 u14 14) u78 78),(R u68 Z174 68),(R u68 Z174 68)⟩,⟨(R u121 Z1277 121),(R Z5461 u124 124),(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨Z2143,Z6622,Z2143,Z2143⟩,⟨(R u57 Z2929 57),Z7584,(R u57 Z2929 57),(R u57 Z2929 57)⟩⟩,⟨⟨(R u65 Z430 65),(R (R Z4754 u14 14) u78 78),(R u65 Z430 65),(R u65 Z430 65)⟩,⟨Z1496,(R Z5753 u106 106),Z1496,Z1496⟩,⟨Z2353,Z6926,Z2353,Z2353⟩,(R u64 Z3265 64)⟩,⟨⟨(R u15 Z712 15),(R (R Z4842 u14 14) u78 78),(R u15 Z712 15),(R u15 Z712 15)⟩,⟨Z1750,Z6018,Z1750,Z1750⟩,⟨(R u64 Z2473 64),Z7122,(R u64 Z2473 64),(R u64 Z2473 64)⟩,Z3568⟩,⟨⟨(R u4 Z990 4),Z5137,(R u4 Z990 4),(R u4 Z990 4)⟩,⟨Z1945,Z6306,Z1945,Z1945⟩,⟨(R u53 Z2725 53),Z7287,(R u53 Z2725 53),(R u53 Z2725 53)⟩,Z3778⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p24739 ok24739)
