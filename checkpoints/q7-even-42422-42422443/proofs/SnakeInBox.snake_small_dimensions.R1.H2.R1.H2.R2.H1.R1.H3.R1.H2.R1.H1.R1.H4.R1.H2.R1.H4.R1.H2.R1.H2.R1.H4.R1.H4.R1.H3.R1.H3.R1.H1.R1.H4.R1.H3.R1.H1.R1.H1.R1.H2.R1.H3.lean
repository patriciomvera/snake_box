import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H1_R1_H4_R1_H3_R1_H1_R1_H1_R1_H2_R1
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
private def s14795 : Store4 := (node (node (node (node (node (node (lf 286739) (lf 999883789738131478) (lf 286739) (lf 286739)) (lf 103916399648923) (lf 3260681) (lf 1144040757645852700)) (node (node (lf 1187857) (lf 14899707964) (lf 1187857) (lf 1187857)) (lf 44535523106831) (lf 3408231) (lf 7527109347266800336942)) (node (lf 18144022454295) (lf 108203214782563297027211302) (lf 95666437799982) (lf 1035930175722487866)) (node (lf 90673421238059478307651620) (lf 17114718439) (lf 112155286667292) (lf 1022405086678351898))) (node (node (node (lf 565253) (lf 103364428267546) (lf 565253) (lf 565253)) (lf 68723570810909) (lf 3178785) (lf 918833285130780716)) (node (lf 14027071633) (lf 132505178595533) (lf 3195253) (lf 9372026949020989390894)) (node (lf 999887088878043286) (lf 811051) (lf 918836587625283642) (lf 8412643151291691417676)) (node (lf 62125695688749) (lf 958547) (lf 1035923578652311580) (lf 2056414))) (node (node (node (lf 1187973) (lf 96768029491236) (lf 1187973) (lf 1187973)) (lf 12617908384) (lf 3473723) (lf 927853678659469356)) (node (lf 98966046916740) (lf 14832672917) (lf 3473791) (lf 9298086853637220974644)) (node (lf 810740302977712260) (lf 1663147) (lf 126452763508822) (lf 1144027563506188366)) (node (lf 12550824099) (lf 1675407238955302964) (lf 102260353220636) (lf 122055186432012))) (node (node (node (lf 42334217805837) (lf 107763951239216) (lf 42334217805837) (lf 42334217805837)) (lf 1663051) (lf 3473755) (lf 131948912312364)) (node (lf 102815008776331) (lf 23623114832) (lf 95666437472300) (lf 918836585008037946)) (node (lf 1450153) (lf 16980484325) (lf 1144046255673950320) (lf 1135039055815114848)) (node (lf 1458342) (lf 139104999932092) (lf 1144027563506122780) (lf 84672327663636)))) (node (node (node (node (lf 1597573) (lf 103364159832086) (lf 1597573) (lf 1597573)) (lf 1126003273486385306) (lf 3162383) (lf 810734797835304990)) (node (node (lf 2214731789) (lf 1802302) (lf 2214731789) (lf 2214731789)) (lf 122609439662223) (lf 3391851) (lf 9371783754641110941742)) (node (lf 17044242358287) (lf 1892581) (lf 1144009971790233646) (lf 8486529196882861523002)) (node (lf 34637904994343) (lf 17114718383) (lf 125351036813340) (lf 16845668388))) (node (node (node (lf 1613957) (lf 14765211674) (lf 1613957) (lf 1613957)) (lf 16980091061) (lf 3375405) (lf 1026919677798285356)) (node (lf 1812127763) (lf 131955422773392) (lf 3219847) (lf 837768493180338228)) (node (lf 1318945) (lf 1941731) (lf 112159112216652) (lf 1026932871938097228)) (node (lf 16174686383) (lf 811091) (lf 837768490630152220) (lf 81373255860236))) (node (node (node (lf 1006739467) (lf 122056797044772) (lf 1006739467) (lf 1006739467)) (lf 1613893) (lf 3547567) (lf 1035940071326973996)) (node (lf 86871553228934) (lf 12618104419007622332438) (lf 95666437472284) (lf 1135006070466068532)) (node (lf 11745435815) (lf 8389533805) (lf 138547525812310) (lf 131948912312406)) (node (lf 31339638464533) (lf 2072827) (lf 1080966172666970140) (lf 14899314700))) (node (node (node (lf 918813498284261508) (lf 14899609648) (lf 918813498284261508) (lf 918813498284261508)) (lf 1679437) (lf 3375457) (lf 1080989262411497516)) (node (lf 102264984453258) (lf 843875) (lf 112159246352428) (lf 9298077849736501100602)) (node (lf 3959808043) (lf 7584211047) (lf 810734797835190300) (lf 9372081021903331885156)) (node (lf 11946737814) (lf 1720444884563640382) (lf 131948912230428) (lf 7231862348601457147924)))) (node (node (node (node (lf 1335435) (lf 990879889286758426) (lf 1335435) (lf 1335435)) (lf 33539064504365) (lf 3178773) (lf 837756398552432670)) (node (node (lf 9731956877) (lf 114362497499206) (lf 9731956877) (lf 9731956877)) (lf 8781650092016033906830) (lf 3285391) (lf 8486430111093989425198)) (node (lf 88521357615255) (lf 1974441) (lf 98964972683316) (lf 8855473085556978401338)) (node (lf 91277957880799342247591950) (lf 13577312605488510795824) (lf 139646432804892) (lf 15235530814))) (node (node (node (lf 1237127) (lf 96767761055776) (lf 1237127) (lf 1237127)) (lf 69823216705567) (lf 3457327) (lf 918836583665713196)) (node (lf 14161191059) (lf 1728659) (lf 3441021) (lf 918833285802065972)) (node (lf 10805821584) (lf 1958115) (lf 1135019265209892940) (lf 1144026463994642508)) (node (lf 1466419) (lf 2056371) (lf 98962489376796) (lf 87970325725196))) (node (node (node (lf 10403029131) (lf 999913477492047908) (lf 10403029131) (lf 10403029131)) (lf 1630279) (lf 3440975) (lf 1026933971449659436)) (node (lf 2214797333) (lf 190221015138330) (lf 102263507337244) (lf 1144013269855109172)) (node (lf 8486285992611741450374) (lf 7315693645) (lf 1035953267547095140) (lf 1135032458745249878)) (node (lf 103915996995733) (lf 208915598835820) (lf 112156629106716) (lf 999895883829346318))) (node (node (node (lf 43433863667727) (lf 122059749982264) (lf 43433863667727) (lf 43433863667727)) (lf 121510062301325) (lf 3514795) (lf 1144040757645852716)) (node (lf 15944730714125) (lf 1859747) (lf 125353386082348) (lf 9298086856935755857978)) (node (lf 12550758563) (lf 8523735143) (lf 1026907583170199580) (lf 1022398488668962828)) (node (lf 1405154423310975000) (lf 17114808558) (lf 131948912312348) (lf 9932570644)))) (node (node (node (node (lf 7158066364012550996100) (lf 90170288537626) (lf 7158066364012550996100) (lf 7158066364012550996100)) (lf 68723570860077) (lf 3162391) (lf 918829986595848236)) (node (lf 10805715085) (lf 53331750395977) (lf 3482023) (lf 1080959575597514798)) (node (lf 122606352326807) (lf 892971) (lf 1080962875541815348) (lf 9372026955618059157562)) (node (lf 1071953480082866318) (lf 16174948529) (lf 927837185984806940) (lf 16846143708))) (node (node (node (lf 598057) (lf 122056528609312) (lf 598057) (lf 598057)) (lf 1540272) (lf 3277113) (lf 1035930175722176556)) (node (lf 14161240211) (lf 14832787605) (lf 3359103) (lf 927840485056823348)) (node (lf 1351717) (lf 1859787) (lf 1135020364721520718) (lf 9298239989218691383372)) (node (lf 12148170915) (lf 137454121795762) (lf 1135006070465789980) (lf 96766418878476))) (node (node (node (lf 11476885643) (lf 999895885439959078) (lf 11476885643) (lf 11476885643)) (lf 126457193447558) (lf 3490135) (lf 131948912230444)) (node (lf 2080612379) (lf 140202699514015) (lf 126452763508764) (lf 9372026952319524274228)) (node (lf 11879653543) (lf 7315497005) (lf 1144039658738401380) (lf 1135039055815114838)) (node (lf 99517749035156) (lf 1711436585663037500) (lf 113255469662236) (lf 114358739402766))) (node (node (node (lf 113810124972175) (lf 107764756545596) (lf 113810124972175) (lf 113810124972175)) (lf 8707854109071898132620) (lf 3457381) (lf 7527082325669036064814)) (node (lf 33537319477269) (lf 130307497435301) (lf 139646903238700) (lf 1080966172667199546)) (node (lf 26941055082509) (lf 7449731119) (lf 1144001175226662940) (lf 16845471756)) (node (lf 11584834534455804051482) (lf 3514795) (lf 1135032458745249820) (lf 9932619796))))) (node (node (node (node (node (lf 1138821) (lf 999889287296352278) (lf 1138821) (lf 1138821)) (lf 103916399583387) (lf 3195149) (lf 1135039055815114780)) (node (node (lf 1140973581) (lf 122058944577598) (lf 1140973581) (lf 1140973581)) (lf 12322920481182758551622) (lf 3424615) (lf 837765193974366254)) (node (lf 34636831121435) (lf 16040911015) (lf 1026916381478387758) (lf 1080966172667281466)) (node (lf 90673421238059478307651596) (lf 16040911055) (lf 113254932512796) (lf 124809334964250))) (node (node (node (lf 1155205) (lf 122056125956122) (lf 1155205) (lf 1155205)) (lf 68723570745373) (lf 3211553) (lf 927840484519739436)) (node (lf 14027202705) (lf 114912858316945) (lf 3252619) (lf 9372080992216517935150)) (node (lf 999887088878043278) (lf 614443) (lf 1026922978548154426) (lf 8855365009061525962828)) (node (lf 62125695672361) (lf 958515) (lf 1080959575597105180) (lf 78074720927756))) (node (node (node (lf 1384581) (lf 122056796995620) (lf 1384581) (lf 1384581)) (lf 13356277955) (lf 3506491) (lf 112155958018092)) (node (lf 1237015) (lf 120960373522580) (lf 3506559) (lf 9371873829932193398836)) (node (lf 1026913085091496068) (lf 9224444023323630321834) (lf 131950321729622) (lf 8855464089352839921742)) (node (lf 1482805) (lf 8523800679) (lf 102261024309276) (lf 9395748876))) (node (node (node (lf 80999653353768227677749252) (lf 108863462883376) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (lf 630859) (lf 3490139) (lf 138546787385388)) (node (lf 86871821664394) (lf 23623114784) (lf 98964972404780) (lf 8412634134196832010298)) (node (lf 1400875) (lf 15906676941) (lf 1144052852743716988) (lf 1144046255204073568)) (node (lf 1458326) (lf 1139548160517701820) (lf 6443155484) (lf 990879888884105236)))) (node (node (node (node (lf 1138823) (lf 122055857520662) (lf 1138823) (lf 1138823)) (lf 9224218816401005428890) (lf 3211535) (lf 1026907583170314270)) (node (node (lf 3288473613) (lf 1818686) (lf 3288473613) (lf 3288473613)) (lf 131406606491791) (lf 3457387) (lf 7600977388355065577518)) (node (lf 34636696870935) (lf 1974503) (lf 837768495663366196) (lf 8855464078357723643962)) (node (lf 34637904994319) (lf 16040714415) (lf 126450682658844) (lf 11811971120))) (node (node (node (lf 122887) (lf 14899429402) (lf 122887) (lf 122887)) (lf 138551150198964) (lf 3440941) (lf 1080962874132037676)) (node (lf 10134659219) (lf 131955422757008) (lf 3375485) (lf 8855274923874838855732)) (node (lf 53328528793629) (lf 2056429) (lf 1026932874152804428) (lf 1080976068271849548)) (node (lf 16174686377) (lf 679987) (lf 918833285130780700) (lf 990876589812301836))) (node (node (node (lf 1812045835) (lf 11006361636) (lf 1812045835) (lf 1812045835)) (lf 55530505183301) (lf 3375437) (lf 1080976068271767596)) (node (lf 1677910037) (lf 23220338762) (lf 95666571690012) (lf 1144013269855027252)) (node (lf 127005338427555) (lf 7584194637) (lf 139646903238742) (lf 138546787385430)) (node (lf 33538661720085) (lf 2089211) (lf 1135009369000722460) (lf 999883789201260558))) (node (node (node (lf 112159649513604) (lf 12616958008) (lf 112159649513604) (lf 112159649513604)) (lf 42336231399437) (lf 3408225) (lf 1135032458745249836)) (node (lf 18143888236565) (lf 1876195) (lf 113258623778860) (lf 9371864826031473524794)) (node (lf 11745452195) (lf 8523751535) (lf 837756396002066460) (lf 9298240003512342544486)) (node (lf 1405154423310975000) (lf 210015244697662) (lf 138546787303452) (lf 999889287162134548)))) (node (node (node (node (lf 1597579) (lf 999887088541499418) (lf 1597579) (lf 1597579)) (lf 33539064504349) (lf 3195157) (lf 8486340030305348829214)) (node (node (lf 10805715087) (lf 122060556337232) (lf 10805715087) (lf 10805715087)) (lf 1712209) (lf 3375473) (lf 1035923578652639278)) (node (lf 88521357615247) (lf 131956832239784) (lf 98964972765236) (lf 9298194943326812946490)) (node (lf 792729753094504590) (lf 13577312605488510795824) (lf 810743593928343580) (lf 15235317828))) (node (node (node (lf 1368199) (lf 122056528560160) (lf 1368199) (lf 1368199)) (lf 69823216607263) (lf 3473717) (lf 102260353220652)) (node (lf 10403111059) (lf 1810643) (lf 3473789) (lf 8855355988668131672116)) (node (lf 11208532131) (lf 2056431) (lf 1144026464464650316) (lf 8855464088253328293964)) (node (lf 3959857203) (lf 1859795) (lf 1026919677798285340) (lf 6936714439023520940044))) (node (node (node (lf 11476770955) (lf 122060555976740) (lf 11476770955) (lf 11476770955)) (lf 56630687948871) (lf 3457359) (lf 1080977167783411756)) (node (lf 3825410069) (lf 190221015138330) (lf 8926183452) (lf 9371972909123995729972)) (node (lf 3825541157) (lf 7315693613) (lf 1080989263820882020) (lf 1144039658134208598)) (node (lf 99517816152213) (lf 1711436585663037500) (lf 1026932871938015260) (lf 96766553096206))) (node (node (node (lf 81604190059559036492267526) (lf 14899970104) (lf 81604190059559036492267526) (lf 81604190059559036492267526)) (lf 8707854109071898132676) (lf 3375461) (lf 1135039055815114796)) (node (lf 33537051025429) (lf 1876069) (lf 126452763508780) (lf 9371873833230728282170)) (node (lf 12550758539) (lf 7449927759) (lf 1035914782559158300) (lf 1022401787203895308)) (node (lf 1531963) (lf 17114808542) (lf 138546787385372) (lf 990895282047123476)))) (node (node (node (node (lf 106501) (lf 96767358402586) (lf 106501) (lf 106501)) (lf 68723570860061) (lf 3211543) (lf 95663283355692)) (node (lf 11879456909) (lf 62128917192781) (lf 3391859) (lf 1144009971320225838)) (node (lf 122606218076311) (lf 909387) (lf 1135006071070359604) (lf 9372080998813587701818)) (node (lf 1071953480082833550) (lf 1085498367919390896) (lf 95663283355676) (lf 1859804))) (node (node (node (lf 79791760605869320014184452) (lf 122060555943968) (lf 79791760605869320014184452) (lf 79791760605869320014184452)) (lf 1540256) (lf 3309881) (lf 1080966172666970156)) (node (lf 83417800140907063963435012) (lf 1810629) (lf 3383707) (lf 8412643138097551884340)) (node (lf 55528894341157) (lf 1859755) (lf 1144027563976278094) (lf 9372026965513663807564)) (node (lf 1532083) (lf 8389566565) (lf 1144013269854748700) (lf 122055186382860))) (node (node (node (lf 13624369291) (lf 11811618864) (lf 13624369291) (lf 13624369291)) (lf 126457663250566) (lf 3359067) (lf 138546787303468)) (node (lf 3959660571) (lf 17047478478) (lf 138547391594524) (lf 9372080995515052818484)) (node (lf 1384615) (lf 16175177957) (lf 1080990363332509798) (lf 1144046255204073558)) (node (lf 846776247694688404) (lf 139104127525053) (lf 1026933971449659420) (lf 14899331086))) (node (node (node (lf 113811198828687) (lf 114361826410556) (lf 113811198828687) (lf 113811198828687)) (lf 8707854107422429315212) (lf 3506533) (lf 8412526041208705155118)) (node (lf 33537319477261) (lf 1062975421309026468) (lf 810743599364210734) (lf 1135009369000951866)) (node (lf 33538393350157) (lf 17114734831) (lf 95660598984732) (lf 15234875406)) (node (lf 11584834534455803985946) (lf 3383707) (lf 1144039658134208540) (lf 122060555845652))))) (node (node (node (node (node (lf 1204357) (lf 999895884366217238) (lf 1204357) (lf 1204357)) (lf 1126003273486450858) (lf 3244301) (lf 1144046255204073500)) (node (node (lf 2214731791) (lf 936857579513495614) (lf 2214731791) (lf 2214731791)) (lf 12322920481182758551566) (lf 3457383) (lf 8486340039101441851438)) (node (lf 18144022421519) (lf 15503777959) (lf 1080959577006932014) (lf 1135009369001033786)) (node (lf 90673421238057828838834188) (lf 16040911023) (lf 5771722780) (lf 124809335013408))) (node (node (node (lf 1220741) (lf 999906879751094298) (lf 1220741) (lf 1220741)) (lf 12685107381) (lf 3244321) (lf 98961818288172)) (node (lf 1543675923) (lf 132505178595473) (lf 3449251) (lf 7527109350565335220276)) (node (lf 999887088878010510) (lf 13355938164704931299370) (lf 1080966174076698682) (lf 9371873843126332932172)) (node (lf 11879702697) (lf 974931) (lf 1135002771930857500) (lf 990873291277369356))) (node (node (node (lf 1384593) (lf 11006312484) (lf 1384593) (lf 1384593)) (lf 13624713411) (lf 3522875) (lf 112156629106732)) (node (lf 10256524826167014998022) (lf 1540295949585891398) (lf 3539327) (lf 1035926877187522612)) (node (lf 1026919682362613892) (lf 1941613) (lf 131950455947350) (lf 9371981930616901648462)) (node (lf 33538930286629) (lf 8523800663) (lf 1026922976333217820) (lf 122060555780108))) (node (node (node (lf 81000833945388945089052676) (lf 114361021104176) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (lf 647243) (lf 3539291) (lf 139646433230892)) (node (lf 102265185853586) (lf 193520556703776) (lf 102263507337260) (lf 8486421110491804434490)) (node (lf 3154485291) (lf 16980484301) (lf 86864371630108) (lf 1144052852273938528)) (node (lf 11946737814) (lf 2089087) (lf 125351037157404) (lf 999887088138846228)))) (node (node (node (node (lf 1597575) (lf 999906879482658838) (lf 1597575) (lf 1597575)) (lf 1126002723126591642) (lf 3244303) (lf 8855247890182446678046)) (node (node (lf 5435957261) (lf 122060556238916) (lf 5435957261) (lf 5435957261)) (lf 8781650092566125297862) (lf 3506539) (lf 918829987267182638)) (node (lf 34636696870927) (lf 1974501) (lf 918833288956182580) (lf 9298185936127558189114)) (node (lf 34637770711055) (lf 1657386792662171728) (lf 131948911886364) (lf 16845766704))) (node (node (node (lf 188423) (lf 999889287967440928) (lf 188423) (lf 188423)) (lf 34638576082975) (lf 3457325) (lf 1135006070465789996)) (node (lf 10403094675) (lf 712787) (lf 3391869) (lf 9297996781644673400884)) (node (lf 10625473221738958618640) (lf 1941707) (lf 1035940073407561804) (lf 1135019264605601868)) (node (lf 16174686353) (lf 13651122103079349665842) (lf 927840484519739420) (lf 84671790792716))) (node (node (node (lf 1812062219) (lf 107763145932836) (lf 1812062219) (lf 1812062219)) (lf 15369609413) (lf 3457357) (lf 1135019264605519916)) (node (lf 2214797335) (lf 23220338714) (lf 98964972404764) (lf 1026919677798645812)) (node (lf 15503515811) (lf 7584194605) (lf 139646903238752) (lf 139646433230934)) (node (lf 93091568025198314593337380) (lf 2056379) (lf 1144016568389681180) (lf 999889286759481358))) (node (node (node (lf 112159850864772) (lf 14898675768) (lf 112159850864772) (lf 112159850864772)) (lf 44535388872717) (lf 3473761) (lf 1144039658134208556)) (node (lf 18143888236557) (lf 1892579) (lf 8926183468) (lf 927843783591706682)) (node (lf 12550791339) (lf 7584211023) (lf 927828389891653660) (lf 9372026979807314968678)) (node (lf 1405154423310975000) (lf 210015244632126) (lf 139646433148956) (lf 90169885884436)))) (node (node (node (node (lf 1335443) (lf 87971265249306) (lf 1335443) (lf 1335443)) (lf 68723570860085) (lf 3277077) (lf 9371783745845017919518)) (node (node (lf 11879456911) (lf 14765654096) (lf 11879456911) (lf 11879456911)) (lf 53331750412365) (lf 3408241) (lf 1135002771931185198)) (node (lf 122606352326811) (lf 909421) (lf 1026919680013271092) (lf 9371981919621785370682)) (node (lf 1071953480082866342) (lf 132507191877809) (lf 837765192095219740) (lf 16845930564))) (node (node (node (lf 1630343) (lf 990895282852429856) (lf 1630343) (lf 1630343)) (lf 1432179320012783646) (lf 3211577) (lf 102261024309292)) (node (lf 12013723795) (lf 1728709) (lf 3506557) (lf 9298077846437966217268)) (node (lf 11476967587) (lf 1958091) (lf 1035941172919189582) (lf 9371972922318135263308)) (node (lf 1482931) (lf 1859763) (lf 1035926877187244060) (lf 999889286625263628))) (node (node (node (lf 13624254603) (lf 14765293604) (lf 13624254603) (lf 13624254603)) (lf 127007486173379) (lf 3424599) (lf 6443155500)) (node (lf 1269787) (lf 16980353229) (lf 9060483100) (lf 8855473082258443518004)) (node (lf 3825606697) (lf 8389501005) (lf 1135032459349426276) (lf 1080990361923141718)) (node (lf 103366241173668) (lf 208915598835772) (lf 1080976068271767580) (lf 103363622961166))) (node (node (node (lf 81605370651179753903570950) (lf 1818680) (lf 81605370651179753903570950) (lf 81605370651179753903570950)) (lf 8117504253868195217548) (lf 3391845) (lf 1144046255204073516)) (node (lf 33537051025421) (lf 13134604257418382426148) (lf 131950321729580) (lf 102261024538682)) (node (lf 837765199679471754) (lf 8523735119) (lf 1080950779503951900) (lf 1022405085738827788)) (node (lf 34638710399003) (lf 140204511707358) (lf 139646433230876) (lf 103364025614356)))) (node (node (node (node (lf 172037) (lf 122056125906970) (lf 172037) (lf 172037)) (lf 33538661785629) (lf 3227927) (lf 1144009971319816236)) (node (lf 14026940557) (lf 53331750395921) (lf 3424627) (lf 8855473078959908634670)) (node (lf 122606218076303) (lf 909355) (lf 1144013270325116980) (lf 927853679196356684)) (node (lf 1071952929991475342) (lf 974965) (lf 95663954444316) (lf 2056412))) (node (node (node (lf 1106053) (lf 14765260832) (lf 1106053) (lf 1106053)) (lf 12617908384) (lf 3359035) (lf 1135009369000722476)) (node (lf 10182728842672787832836) (lf 1810581) (lf 3408255) (lf 8486430114392524308532)) (node (lf 88255274414891845003001860) (lf 2056395) (lf 8926265430) (lf 9372081008709192351820)) (node (lf 1466531) (lf 8389566517) (lf 918836583665713180) (lf 990895281510252556))) (node (node (node (lf 7453250302387237781643) (lf 103365904662576) (lf 7453250302387237781643) (lf 7453250302387237781643)) (lf 5436416071) (lf 3391835) (lf 139646433148972)) (node (lf 3959676955) (lf 14966964382) (lf 139646903238684) (lf 7600977394952135344186)) (node (lf 11879653541) (lf 16980517101) (lf 1135033558861054054) (lf 1144052852273938518)) (node (lf 103366241058964) (lf 139105000063196) (lf 1080977167783411740) (lf 990876590349172756))) (node (node (node (lf 6420178585566483398790) (lf 122060556173372) (lf 6420178585566483398790) (lf 6420178585566483398790)) (lf 8707854109071898083468) (lf 3539301) (lf 9297969756748374245422)) (node (lf 33537050976269) (lf 13208400242012121219142) (lf 837765197128482862) (lf 1144016568389910586)) (node (lf 59926672416781) (lf 16175194319) (lf 98959536521244) (lf 1022401787740766228)) (node (lf 11584825526706189451290) (lf 3178761) (lf 1080990361923141660) (lf 14765162516))))) (node (node (node (node (node (lf 1335429) (lf 96767089967126) (lf 1335429) (lf 1335429)) (lf 1126003273486450842) (lf 3260685) (lf 1144052852273938460)) (node (node (lf 3288473615) (lf 122059749982270) (lf 3288473615) (lf 3288473615)) (lf 122609573945487) (lf 3359083) (lf 9297996778346138517550)) (node (lf 34636831121431) (lf 1071983720075411622) (lf 1135002772535476270) (lf 1144016568389992506)) (node (lf 26941189349391) (lf 17114718415) (lf 6442811420) (lf 15235055652))) (node (node (node (lf 1351813) (lf 122060555894810) (lf 1351813) (lf 1351813)) (lf 16980091067) (lf 3195173) (lf 98962489376812)) (node (lf 1812111379) (lf 131955422773452) (lf 3187075) (lf 837768492509249588)) (node (lf 999886538786652302) (lf 1958125) (lf 1135009369605242938) (lf 112156629188684)) (node (lf 11879702673) (lf 974899) (lf 1144009971319816220) (lf 999880490532110348))) (node (node (node (lf 92368641507460) (lf 103365099356196) (lf 92368641507460) (lf 92368641507460)) (lf 14161600707) (lf 3277119) (lf 1026932871938015276)) (node (lf 10671546515) (lf 1540295949585891350) (lf 8925839388) (lf 1080962874132316212)) (node (lf 1368103) (lf 7584194661) (lf 138547391594582) (lf 125351037239382)) (node (lf 33538930286613) (lf 7986798679) (lf 1035930175722176540) (lf 14765096972))) (node (node (node (lf 79174300680324) (lf 14765391920) (lf 79174300680324) (lf 79174300680324)) (lf 13893214411) (lf 3318163) (lf 1035953265466703916)) (node (lf 102265185853578) (lf 827491) (lf 112159112134700) (lf 8855355991966666555450)) (node (lf 3959791659) (lf 1957999) (lf 783713199668314140) (lf 9372026978707803340900)) (node (lf 1360022) (lf 210015244697710) (lf 126450683002908) (lf 87970862596116)))) (node (node (node (node (lf 1204363) (lf 14899396630) (lf 1204363) (lf 1204363)) (lf 1548349) (lf 3260687) (lf 9371756724247253647390)) (node (node (lf 5436088337) (lf 14765555780) (lf 5436088337) (lf 5436088337)) (lf 8781587041621250719886) (lf 3539307) (lf 9371864819434403758126)) (node (lf 34636696838159) (lf 1876137) (lf 927840488210939956) (lf 9371972912422530613306)) (node (lf 91277957943850287122169894) (lf 1657386792662171696) (lf 138546786959388) (lf 16845865020))) (node (node (node (lf 1171591) (lf 90170691190816) (lf 1171591) (lf 1171591)) (lf 69823216705583) (lf 3522861) (lf 1144013269854748716)) (node (lf 12013707411) (lf 1728707) (lf 3416479) (lf 9371783757939645825076)) (node (lf 10805829777) (lf 1941675) (lf 1080976069681348684) (lf 1144026463994560588)) (node (lf 1080961229026295952) (lf 2056403) (lf 98961818288156) (lf 990879888347234316))) (node (node (node (lf 9597722763) (lf 999907979933827108) (lf 9597722763) (lf 9597722763)) (lf 1026932878448541828) (lf 3408207) (lf 1144026463994478636)) (node (lf 3825410071) (lf 23220273178) (lf 98965106622492) (lf 1080962874132398132)) (node (lf 15503581351) (lf 8389501029) (lf 139647037456480) (lf 1080989262411497558)) (node (lf 93091568025196665124454420) (lf 2072701) (lf 112155958018076) (lf 999890386271125518))) (node (node (node (lf 1171471) (lf 507960) (lf 1171471) (lf 1171471)) (lf 12249124497688531386380) (lf 3490145) (lf 1080990361923141676)) (node (lf 33537319477275) (lf 1859779) (lf 125353251864620) (lf 8486430117691059191866)) (node (lf 11745452171) (lf 7584210991) (lf 86867861291036) (lf 9372081028500401651824)) (node (lf 171527639466008) (lf 1720444884563640382) (lf 125351037239324) (lf 96766955749396)))) (node (node (node (node (lf 1597587) (lf 999889287564787738) (lf 1597587) (lf 1597587)) (lf 33539064438813) (lf 3293461) (lf 837765192095219756)) (node (node (lf 14026940559) (lf 1818844) (lf 14026940559) (lf 14026940559)) (lf 62128917192783) (lf 3457393) (lf 1144009971320143918)) (node (lf 88521357582479) (lf 893003) (lf 1035926879268028468) (lf 9298239979323086733370)) (node (lf 8781442908838841073806) (lf 132507057660081) (lf 918829986595848220) (lf 16846028880))) (node (node (node (lf 598041) (lf 103364830920736) (lf 598041) (lf 598041)) (lf 12685025441) (lf 3227961) (lf 1026922976333217836)) (node (lf 14161207443) (lf 1728661) (lf 3539325) (lf 9371864822732938641460)) (node (lf 12013838499) (lf 1958059) (lf 1035941173053407310) (lf 8855473095452583051340)) (node (lf 12550840499) (lf 1728691) (lf 1080962874132037660) (lf 90169349013516))) (node (node (node (lf 10403045515) (lf 14899511332) (lf 10403045515) (lf 10403045515)) (lf 113263053914246) (lf 3473751) (lf 125351037157420)) (node (lf 32437673631771) (lf 16913244364) (lf 125353251864604) (lf 9298239976024551850036)) (node (lf 11342766245) (lf 8389500973) (lf 1144039658604183652) (lf 1135033558256894038)) (node (lf 103366241173652) (lf 208915598770236) (lf 1144026463994478620) (lf 122055320649742))) (node (node (node (lf 81605370723245044590043142) (lf 12616974396) (lf 81605370723245044590043142) (lf 81605370723245044590043142)) (lf 8707800064226900869260) (lf 3424613) (lf 1144052852273938476)) (node (lf 18143888187405) (lf 15369543845) (lf 138547391594540) (lf 1035930175722405946)) (node (lf 33538393350181) (lf 8523735087) (lf 1134993975837704220) (lf 124809334849548)) (node (lf 11584834534455804051498) (lf 3416479) (lf 1080989262411497500) (lf 122055723302932)))) (node (node (node (node (lf 303109) (lf 990895282449776666) (lf 303109) (lf 303109)) (lf 68723570810925) (lf 3277079) (lf 837768490630152236)) (node (lf 11879587985) (lf 62128917192721) (lf 3506547) (lf 9298239972726016966702)) (node (lf 720663361889681550) (lf 811083) (lf 918836587491065914) (lf 927853679867445324)) (node (lf 1450033) (lf 958563) (lf 1026916379263352860) (lf 1859806))) (node (node (node (lf 1187975) (lf 14899478560) (lf 1187975) (lf 1187975)) (lf 1441952) (lf 3391803) (lf 1144016568389681196)) (node (lf 10182836929063844724740) (lf 1613973) (lf 3441023) (lf 8855364995867386429492)) (node (lf 125906229436579) (lf 2056363) (lf 125353251864662) (lf 1135020364117229646)) (node (lf 1466515) (lf 7852564533) (lf 927843783054671900) (lf 103363488743436))) (node (node (node (lf 1155085) (lf 11811668016) (lf 1155085) (lf 1155085)) (lf 5436416069) (lf 3440987) (lf 125351037239340)) (node (lf 102815008776339) (lf 17047478430) (lf 810734803271188510) (lf 918836584336949306)) (node (lf 1384613) (lf 16175177933) (lf 1135039056419192944) (lf 1144039658134208608)) (node (lf 12013854871) (lf 139105000063164) (lf 1135020364117164060) (lf 999883789603913748))) (node (node (node (lf 7600770206283894702214) (lf 14765490236) (lf 7600770206283894702214) (lf 7600770206283894702214)) (lf 1695823) (lf 3359079) (lf 9371756733043346669614)) (node (lf 1302559) (lf 13208400242012121219110) (lf 918829990421299246) (lf 1026922976333529146)) (node (lf 33538124849165) (lf 16175194287) (lf 102258474057756) (lf 1022405086275698708)) (node (lf 11584834533905444192282) (lf 3227913) (lf 1135033558256893980) (lf 14899380244))))))
set_option maxRecDepth 524288 in
private def p14795 : Prog := (q (q (q (ReplayFast.packedGroup 6 0x51c0ca816302da149c0d982110915120e1bd8507008600f4185800702a2120c186855505ce0efc0f081b10376149c0b484f706a6084417a847308ee11e425d84a5093210f42158433091707f40c281cf01e2136a241c30d0aaa07840da851b027613da240c1a9047d07360e6846788f21264219444f82760dea1f7c477094a10aa1bdc51b067b009401381d9836a0762199c16d03390a161bd83f0832f120c252845080df2524185876d07960cfc19983cd067a0a4c1cc848b054201bc0cb877909f1065e1a78779120613aa037c2e70ac6149c2ae84f70a72059c1e1837106a6099423384af089e120425e828505fe0fbc037818d028e065c283448b87320c2c17383cb079a1e541a887970ac6149c2ae84f704c6059c1b88325091612642308263125a151a3cbc3cb07761de427c84f309da098c1e188a712591de601180270ef11e2624c84788ef31e343c481790ef11e56299852d0a3e14c427383c306e20864158433d92920094011802700520c2c3b683cb07620cf419983cd073609dc45081d90f2a14cc296851f09ce0f0c1b8894505611e5601180290f2e1e54136877891430b9c2b185270aba14c41e1837103520d4413184f70a0e059c11788a085fb0dc417e43ff89460ffc01d44a788ee12942584419894e106224dc4af09360eb2209c4a908252526188833312920e6c4a68047129f028411f494d876207924a5c3bf093b129424e83ac8813129c2044457878e0b1422b82fc880712a42014949876207943374947813e011a0f2c031006607924a2c219042a138a4a1c0a1008d1db61868333128a0e6c4a1831107960cf419987a105b606b4023876d005e0a3a4a2c79d07961e8416d82a105ad250e3cb833d0052008c13b87950ef209b429545598aae156402340e7823208fa072c0e7001e0392452c377078a2292337c1ad0356011a169c1fb05a61116222844908c90e061e5838107e1116e337845a88ab129422a49418146011a3b5c0db0ed524fe2248444890b1264242493d8352066249dc32b064e0fc249cc265125912e625c843d126f0fa449ac3a703ed24ce34e84aa92630e3c497c19f032924b615682ca925703741674929895e11aa180c2e90601242e1e1837107cd23ee0b688f688df11bc47d43df86ba0f7a244c2a1051d119e22e848912151006200803a886f128c21b443b88ce10ea493c2ad058d24961b5890692470fec1f3492186d60f9a48fc37f07352476245832491bb01843e443f787ee12b21fdc4b9097a0fec1fb84ab08ba237418b83d69237035445148ed84c60d54476491987f612ac1e94209879a05b41044917849a09ca483c46f11f6116c1f383fb073a241a48ac4bb08b523ee16782cd063623ea237c4b9097a0fec1fb84ab08ba24521fcc3f908dd22b61e688ac922b0b3c166831707420f42489c17301c223da475c227116d228e1e688a285630d5c47542af855e0ac400c491186ae0f5a487c3c306e20fa2486c35d12190bc617682f102a124361e6822707bd242e16583a90649121e1fd84870649242619284ab0976121a231c3f908c5241e25583d0920b06ec06a820d879a0832481c90107a2232625583fb08b612e4464490184ca0dd41ce83a107ce23fe2fe82ca91fb12bc22e45fd8bfa117247dc3a507cd23e617782f1003123de1e681bb041923d61e283e6889b126422648f3871e23c625684af092923be13188ed897a0fdc22e84b907f612ac1e883a1059523ae1eb88e98956238e1fd88e291cf01ec0b6819891cb06841c948e389720f9a470c8d30971063e0b281a1031d227e44f83248603094c1804457890a126422b48a582d208bc06d88a507dd237e06d88a891bb0b2c1d083d4830f0c641918393030e0a1246dc2cb04de236622d84bb0895235e1eb88d588b6234e25d84aa88631264218443983de00ec21c840189221002468c4130952108a058c089025902be05880af0771233e0da81e2918300940da81bf018122fe0998142916702b4060489b82aa07aa3b6c035008d019e0118066884f12a4213438987960e221ecc43d08860fec1fc84ab08c60b3416783a1062e0f621c4c38907e11dae0fe83ab05a11cde1e4836107bd1a7625d843c8cdf12ec23445fd87ee12f21f0c76d0e6e1c442fe869d07f612ac337889b07c21daa455c359116522a6117837702d20fb4452c8b903f51cde3b685fd0d3a0fec25586d5117e1daa36ac1bb079a089c45583de87c317f406d873708c60fe422188c1114a0f240d881b30daa08a41f082bd03ad229645481fc8e6f0f241678263114a1cda34ec4b908b6233c1f3831b0d3a0b3c06d8710919f0f143aa48cd836e076a465c2ad118d23261ba826507ce0e9416548c787ce231618d82ca918706ec1dc4205836e0812460c2170cdd22fe44d866e917b0bac12682fa91770ef41ab821f07a522de1e681bb0409035e06b88b707f612ac1ea839d07460fac0fc88b9897a10fe257843e916f10f425c88b583f20e9c1f548b380c20612458c1b303ed22be1e483de915b06ec0b6820491570cbc10248a982ce19ba453c45b08ba0fec1fb84ab097a0f4418a83e68d3b0f341f381bb06360ddc167869d01aa05b410648a586ca0b541ee48a38376081a450c3e9064a12f444fc4af09110fd61e583f4913b12ec25c489b86ae0f5c11185fc91330bb41c2814f060d) (q (ReplayFast.packedGroup 6 0x6ec0f1439782be0bea02bc09300ad0e561cb839506852356018802f024d229e1e282ad114d116e22d84a4918725541f345a387a2235424f45a185260e322cfc29704ca0a0a2cec3cd11850f8e16a83e28b33121c214457b8f12118222bc15f028902d605a859c8893235c24f40b5816a169c1d0838107e216841b383870b32166c1298456816b02d41ce84490b3e15ec2d1829b12420dac1a8867b898212341c6457b8892167c1df85930af616941ae867a889302d41ce83a10946118c2618921089126861b5834b05360e3233dc57b12e216922cac16703ed15ee1dd859f016a0e7413d8448816b02d425e85950b4a0eec2bd45958b2a164c2cb836512e1165605a84bd077e15ee2cf83091216168205ac0b50b2d11d60b3857a816b0fdc05a84af0b4902d61dd80b50b3e112618685a2882f0d241eb430f8892125205ac0b511a60e7413dc36b08ea0f9a105c36304e609ec04e830f008d081e10d83d6816b081c1a483d7016a086c1118616840f0d241b5820707ae083c1e883bb077a19ec33c824d06c60c3c17d890701aa082c0a0420786920f5c10781b706920dac10380d5120d0a461a483d083db0ef410a83d2816f0d241de83d0816b165410c857a80730a9c1558097052100de01b803903da105c05f4091816e02d41dc404f809e0244033443b870a065213ec0a5017d09d613e832d04e9082e0e08171041502ee05d81eb082f10ec20b499f814e03ac05e499d81460aaa4c7c349131d10060da81e0803f054c00f802d019e100215ac2b50771266e0da83b883a7074c060499983be0ee24cbc0a701e202f2205c05100d1038e02c80e28807012403a80650806102a4cac1bf0031107620e840c926f227434e893693270fa44c8c8b903ed263e47983d0931b00a402347e9809a01d220ec41d0189008600e8021003e1fa24c5c2231221262647083d6930f0264036441b8826106a4c2c05101c5260e1bb83e892f706ec4bd83f093030f141f541e9829e07a2059c0b3019123161d288c492ff0e741e8497d870e0fc24bdc337041907fe2328463127e130c0ff497982760efc17a41ff84620fb41f5831d074e07fa4bac23312e925de10a848292eb0ddc1f64973836a075a4b8c229115d25be0de815092db03740fe496b84020ee24b4c3bd11a50c7e18f82ca92cf0d5c1e84949877a252222dc35508b508160b6820492cb08841de83d492c7258c36b82130e2d258e110821b0d5525864b08221043a19ca4b0c6d7044618aa4afc38b0685035e11880d692bb06dc1dc495b82ce07f24acc34f07760f42474c17102e60aba102c2250409229e45382cb062e0c6c47483d0918f2274463495788c60b324aac8e107a5254e09b814092a3090c12b494d82020b1a4a4c22107a524a61b083dc8937126c25e491d88c60eb202bc05700f9246622d82ce922f04ec24b48ef815e030222dc8d507a504ae09580d908b5239e1b1891680ff015c03f41a7834e0694023445b859a116c17148d386aa0f42416c8d507a91de61aa84a50ed723541e844af86ca0b541ee44a9814204c2252c2ad0947098c16544a182c20c4a24fc265059511462288455058912661218258892f0efc3bc418786f2061a22bc2e908ad1246131876a88eb0d2447740d78436035a238c2e910590bf617482fc831f06ec0f0413d86de063a05dc01d0175018e00f813c8037006c031406580360192062c02d018902fe00e80be80e700ac0394075805601d203bc02b00ed02f600e80bc889312bc23a44078922101a207c491081d1076251841c885f1124217445988e21162247c4991239123624c849688ef129423b43c1895212841e043ad893e0eb2192c48f06490ff6246832480770ff401d48cd86d20bfe17482fe88bb08c406e81f9075607ec19183a7063a0fa425e84af08ba0b4217ac2e705e90a161e5828486ff0d7c1bf406f879201ba1efc3c907bd22fe04d806691670e2c47348b186ea23d2102c3cd040922860ab88be90d70094459483380a2019a0a8c03302a1096601a825884af00d412b425b806a096a1f9c3cb07e50fc61e583f08287009c0a1406b804601aa060c02501810c1e1768306819300c4064407d805e01f203fc02f00fd01a6011806880db008c0364141804e05020a2c0270289093e014824e840f0f34103420b879a082a17dc2eb05f50f8e1e483e287bb0f241ee42f180660bc20bdc17b02ee1eda416c37105fd1f961a9813b03011e5e1e183c50ead1e5607580f70f551e063fd80f70f8912ee41687e5039220ca1bfc37d05420e6a152c37d054a0e6a01ec33d008200f40d48795035205b40dd88f703c608fc0888130807b0cf4037837f007a0c343c08285097613ec28a850b0a3a0d3c1dd81690a7308bc29c44bb86fe00f43c084ba8f2b08ac11c44bb845612ea256c92909591e064a2850b043e139229cc377089d10e60698438807b00f402180070a711de6173847305e91db61dd834f07a514e60dd81e106160542216c499085912ee0128027108e1fd40e4886a897303c43c0448b804a009c466448382d222c223fc7e70f6203c440a44798276211a229c2ad0599113e1e988d3097110f624c84528867246421e437f86161574186855509060dfc27b81a90712158c227837b06e20f0c1a982e7077e0bd4239847708f212ec2528499087a11fc215843305fe) (ReplayFast.packedGroup 6 0xab416449b585d60bb4463c15b0625119e0b2846690ab0d24481419181060642417c0250046009c3f687b701ee20ba244c21f0446133a213c023004e21544f3886683e30c44023403586fa00d40178267091102fe11088c680c7005c12b400181a607c421a8413084e02fc000806291c7238c2254991837625b60a781e092b7130449ec789107524d622483a91399038e1128973114622dc05680e2921308640b3822f11bb0ddc1d1444f81aa17f2180c3c7060110ce173834f12121db21f4c43303f90e8e22783e9074626421f4c3e9073a113a465c39d1241231e1a483d28ed708641ab8167088612d406d83d3074607f238ac0db12b507061d183d28287057c0a14171838205c4106471388c20b2a0eac1bb044a0752388c809020a1f52168c89d122a0ab416888f486030dcc180470982b6079a380c35512911bde09d88aa8ddf03744b686e587560b32342c113136918e648a88c68c2701843e345c781b611ba234c3ed07d60c7449a42d986d60fb20c3c355074a0e743b584a28257171c38081870c261bdc156812a830f061c38042c584c623fa0cdc35900c2066a0c3c6f70dca1c4c377870906fa061c16c8715078a0ab4252826311fe117c48a837708aa11a4342807b058a0b84128829312be0d0449e41878e261bbc384837d030e0d7437282690c72171c4ec88dc8e131c4c37786f70e22232c384846891971c44372829b05c11c4e37286f7052a129448a846905c11c2644e89e307ea1c52372c6e5095e061e38981870e2a1bdc1e287090e220d2449084bd07ee0f5c31c82230b8d1c2638988cb0956256438448cb830e1c5437b83c5122a22744654709861a1c220c3c1870e250ff614b834905c212b41e841878e021bdc1c483f3050a0fc434282d90e220d9c377829706920ab413289390b461184231839f087a12340c383fc93ab09941ba88fe802b067c11f40118022005407448d980c20b3c46c89c892bf0a34147807b05bd247625282ad123925760b6895e894f257425389589353036c4d442d384620b4a4e7c3c91335270e07b89c28faf0f143eb497986be27524b8c33b139d20ee1a989788f030d744b841cd86a625e409d81cc88eb1e0441d446582d211d2190c45f08ca127449f832103f927d61b0841c93e70db414b838c93e305a40fb42438486093a4f7c36b071927b61a5864c88bb117431582130b19117610882170b6d0b4e22e88b905a50b4618d82d093d7036c2dc49e981b616324e0c0db13811f5e1ba83e880e301c43eb49e782f21f1a4f2c031005e047a18fc4b10956127448a831e829705ac0a545fd88a617f447a49e386d623d202cc05901d1119e1a381a112f20fbe1f787e4839f04ec4bc8467039d247e0d4891e932708bc1bb8169132527860d0838e939b09944e649df87e20fcc1c382dc8a7308640b383570a71277625a896493b70b9c2308347091d07b611681ec932b06f44ca49d9812e26fc1cd41db804e00940ed405180d601440b988f6926301ec0c941ff81ba07fc16642a1854224c413c49d7907a1ff407b87c684f30d7c150827893ab0a844e9c26704ed274606182c688db1234236441d8052009c17d43af875e0ecc20e49cf837623dc07081e501be23e2498c04f051d052e0a58930939b0de424749cb806600d418349c984c609ba099c13302a10b261e382e904ca094c16483fc861f0c3c1c6427984ce09e24e3c20f11592716030835903051fce3f987bd01ee20d24e1c0fd1069270613182d0937f026c03649bd86de0e3a4ddc053117d10ee0a7843a824b00c401781249373056c0a842c988b20b22248c2fb072e0502192c263064a123c49f8461092123fe47a82ad11fd0146028806a82ef1e2424682f502ee0e3a498c385126102ae05580c892bb0d3c1dd82f4928705943f2494186a20b9c09d8165043a121c21488aa85a703741f683eb063a0c6c1d282d29233098c48c4599834205942cc81828f67018410e87b29267087c0b281a111761f9425bc42f096d07b60f6893312ed16560d982110b29236e17683b88177034c05d419b84c6236a084c109033511c6018894288070bac4cd4289822a04c2041c0830805047608e828887c70f0c23842fd87860bf2195c36507c501be195806e9143009c45048f1871601ec0ce428781b60b3a04ec44503f9025e04e806c80ff025c143811d00fd20ce04d883288170274138840a8733105405f405b82c2250202cc05b00b20d0a051c0a302c20e640d7441d86fa099c1af834288370f344ae41d791e20e4a0cdc41b015210720c9c19b066e064a0dbc1b7044a075a4dbc2190b8526d6049807e8fb30a5c03887d884e70d7c0b08399131a09ca05ec0a5017922f61b188bc9363046409841eb839207aa05ec0cb017a26c203ac11101650126024808300e9002e001800b008d268e08d80b2933f02440644245848a093a02ac0d1133d014e029805506851fa60ab89a2883704243f441eb82a607aa144c28900fd02f620d80bc80e7013403945678af215ac11785669367032c4d8c0a5018926be2468460818303040964069801600fc03440c188421064062400f801e03024d6c0db08a50bbe17682ef04b1133e26684cf008d132e26484cb008d26ae1da81e283f3119449f81f89353099416743f5870e0b641fa49a7815603024d2c2251145268e099814092ab))) (q (ReplayFast.packedGroup 6 0x142c117884a83b7009c423822713ea0cac1bb800509ae13441178937092d00161138023004e1edc01287ed000a000c07880e91031071e011802702f505d60ba81db0396009401381c5038e1fb20e5c025004e21140e587f083b705d410781db072a142c107832b06ee228c06a85fd0a210e560ba820f03b6122c0208043042e133a0bac03d02ea0e5423bc35b0aa910ae0d98992872b00f40ba833d0a360cac24581650fca10ac23b883a82eb0f7c195833d13ea00f411381750a2a149c0d98993078615420bac32b06ee122c0b2833d044e008c013802906a605d426482610276121c3db826b10990986195816506ee1334285849d138905d60bb80070006122c195837702ca0cf41ae822702ea0f2413084cd11be142a130c3530046009c014813b090e21043c38261072a09da264c32b02ca0ddc286851f0fca127611789370851122e01e848b07be13da245c03d09ee1e04107832b09c6089c27281b313260f0c18584f286570cac0bb803d0a0e08a40ed832b82ee13ec01e850713ea140c195813b09c10cae0bb803d0a0e13840bb8023004e122c19584ff0f661322245c1770082001400180270086089c27e84cb01d2036c40c4433845e136201ec03d0866122c255889d093a278c294449d893a122c255889d007a13ac490449d891612ac44e803d13c6127419e8511126613b224ec027117a122c255889d093a00f2245c433007a0d241b58027052225641eb83bd041e1404260848d0a0a22f428a84d70916081c291450582ee13fc4f084e68a0300f4244c8cb052110ce219803d06d612244f1829b069205dc280833d0a220ef414884b3091a0e4c0d084ec89130a6c1a4867a886700f41b582c50a7900f6219833d0a320ef40bb850506ee00f429788d288670d6c19e81770a820cf429a803d0866138c509845b09d910ce19e8535007a0d542198525043e12241e2853e89130ddc46144338082010c244803d02ca0ddc13184328a8313ec27084b90a0514e649e84b28a6b0eec1de852489d705dc1e28500807b00f429a84e7004600a44bc84eb06b625a229ac03d09e913660b488dc807b0cf401e43a384320e8a01ec03d07760ef426c852586b6145201ec177007a141429283770a5f12ac47a8542807b0f3c0bb8007008600f41af84ff0a720c2c28f8151031d14b611789768a4b05dc28280270a7222ec29281d50a3114ae470829089b3154c504852e88d31a7444e823108d1134e1b5838e894f0d741ee44a38776116a1d6c025004e252a17fc57b094905de25383ad02ee151c1e282ff094613dc2608789067a20ec28d44a382ee129c0148547078a0bfc260848d090a009c2aa8a1905f60c241b58327065e0d142ae838f09a60f8a17fc4a712160f9c2ae836b0616157a0bbc4d902ee285c1a4817705fe0cf425183d689b305dc19e82ff0eda128e10788ad128a139217fc4a70956227448584f305fe278c27642ff861613d20bbc029067a129c011817705fe242c2a085171162278c1de85350ab625e43bc852c85ff00a40bb8357067a129c01384c1097a121424683f71176144428b83c506e2128c28a830d05f61464193832f05fe0e3c269c147125d128e1ab833d07761db44e38a1082ef0d5c19e84a706160c2425184c1097a0fdc45d85190a2a0dac1dd81770ed9128e25184b90a32278c28844a38aa612764f1853e875b14ac173833d094e12bc1d685290a1a0efc24e890b13c614b4185852e893b0ab425383c5067a143425f84bd093a23f40d9851f11f6035422943ad867a0eb42888023004e13b409d84d300c21eda1d6c4a7078a0b9c19e82ad04c6128c47f863908c60c741b583710852136428c855b077e26441d681b30a49136619e835d061622bc28b84f309b2083c37b452b93ea129c257853f0a56098c47f836b06e2154c2a8c30b0aa128662aa830d0abd285e277830d09e928561dd88d2942708842634a1191760f4c10c850a941f0dac16248f5913a23d2506c1a91165282e1ba88c292d3282c481435b804e00a41ad82fa894f0e242a5804100860cf428e84a70a66129423184b5141a15644fa89690ac528361c484a70a66152c25284610f120cf428e883b09f1129e1c48027117a155c2578563067a1474253813b09f1252e11481dc92570b9c4a54449855a1122377c92b06461bba48cc355123107e60fc82cc8a4f148c4fa852694170d3c1ab84ee890f0b9c24384290fc928261b1841c940f053c0f343ef907608441f741db836a076a182c15b060a0c4a502c1791005030608080cd0181280e15b83b89403240c2df43b387661e4a353c0db0d4d0ece12483b305851e4e3c982bb0f35073e1df81ce93ff08641e949fd8776229a4fdc0990261109608a84a884e309c404b41eb884a10dc06981ea93f30efc1de866a93570bac17684a08ecf0d241a7876691f3037406d857881c3038411082130e35038630382150b99037e06f80e111f11dfe3bf86770b22086c31f477f8efe1c6c11185cc8eff086410b8606835727ec1948331076a06ac1cd823f03c202844d589f88017026c005806685e30bc43bec0f701da1df225cc83b08ee12c445d42f189721dfa0d5c3b5035606a417881e0935726ac09840bb839202ea4fdc3b5136a07824fcc15b05e127de17582ed13cf011418949cd853619924d5c331067626ac08b81988593) (q (ReplayFast.packedGroup 6 0x35c335439383ce281c463438389e200f433683670cd20dac0ea86370b12036c2fe865686cf0abc1a5c1eb047d0abe09781f083ab13c4157834b13f218a420088a103a90d2e27882af007a19b41c1866a8603100445081d885970c8c16541b984c60d2c14d81b9059d039e01e866d0726162201ec3f106620fcc1e5803d028e079c0ba899f02c2039a01ec3f1070e19441b383810cce0a14334865f0cae0a5c129830104ca00f20fdc169045e07ea1c9c0db095e191c13182cf08c6050a172c2e5095a0f5a1c1c8a70cad0dee3af86d50e0e19940b381b304220d4c09d883b039a11cc23e869d085e07f40c280f10be90abe0d58227055d0d9636886d905361b4c1a882630c1e16ec06c88d886b717d4302829b0bad0d5633a89cd0c9d0d061ad823885db0d5446b84a4851314ac4f142558c7212aa0f4c1b3125500660a780188177022407680c0814f029c05d411d812604720dcc2e501da27220cec36d052e0cf2067c39d074a033a063c14307d60fb423188c480330e0c183825500f606740b7816b0512006406381e882af089c1b24143911206e4261890f05b20f941a0815707c211ec0a1822704520c241b241438682130c48782d907ca055c1f082ed028622bc1978737037211ec475836486e70f1448e43658d5618ec41d870a82871cdc1e482b3057a050c1dc435b82fe08ea0dcc4c3121e0b641f2834102ae0f841b9835b0e6e0f2422e82b3057a236c0a1c1dd0372050a1adc4c305b20d040ab890f07ca0f84176844306b6036c1b282b3139d0dce221820f04520d6c06d836593d216542db435b8986110c45a41578986243c22183df0f02083c113830b0256055c45a434189860b6425a834106b60fac1f6839d062a0f44185875886b7130c4c043418986260426183ed098612d418a834112fe0faa1a0c4c3121e1d5a146c2290b6d055e09580db0b6a16542c5413382ae04ca01cc03905190cf6170846d0719027625280db01390cce03083590eb61d3437e829b01b606cc0b389c903fa1a74225432b825e011a164c1a113790abe2ce8233116d0aa61a4898913c50a861de845a85070eac0fe40df878e094c1b98265055a114414140038006037a0f8c00303e10a26001899484c3000c4b84257800611c2119c00311d1082e001820a834f000c0d341eb800619ba0edc003055d00660018018808f000c02341798f7e05e442340cf905a0b32062c0cf0189073e1b982c8838b0dbc0e240c1815203020e6c353039d065e1be819683970f344ae41c782ce0fba089c35713fd02fe1de80be805b00b440740578226015a0a4c1a50292064a0e2c34d0b3106be1e2894c832f099c1504181877e0732038c23300e105fe0018161128d05de111821f0b7503a64608a0281630c9c196828e80b7034c07b81eb0161010e4ef82de807b065c141402983ce25bc0f1402780f60e2c1994023869a05940d08180802f1fd407b87be8013004c00b80e8800f000c0b08046800b016c001c33d00060e040028003000e00a449d8490800b008c02183128007009c0018023007a00142b185610a760ef42a68297007a00142b1834902ee14241b7829109661234004839280fb0d0413b40418342250a013c005004625f42b08003004e13e401e80050ac60d240bb850906de23cc45d4027800a05dc2848009834213e2001c0230a32001428e80410012144c288800307ea0e04154850f04ae145c14b82531121000e002851d12fa137c0018177008201f428980230a3213ec15487d90a1d008e013817f041e00f4002804100860a140d7856309f213740b2835b0ab204ec01185330e0212dc4554023800a13e40b2803d0ac60d5c01e80050ac6008c01489790a7622ec49a84b2835f00140bb82850a11009e0bf8285000a0104021802706b61562013c027000a13e401e8563043e11e20bfc005050a14720bec85d0f7205fc420403d807a27d40218175850a0e04189403d800a00f41d6851c807b001425785330a961294230842d13ea155c0bb850909ba13e40b2813b043a22aa012c35d0735001619e803d02ea0cac0be81af038e13d40028025044e13941178288804b01040118029115e1efc43c836509ce09b4155887a800b00141958175067a05f40d781c5039500160e380250046009c3f687b7000a211c07e84c6800b00f40e38005098d071e1958175067a05f40d7803d06f605941a9813b038e076a0d7c5190342138a0bec175007a0cf40208177008606bc011802702fa138c42087b902fe217411382610a1a0b54213417d808205d40bb8043035e0094013817c86f701040bb8043035e27d401280270aa613bc28a81a102fb21043f781c910b500f601e817d02ea05dc0208027008606bc4204289890624fc26282d8807b00f40ba855f05120caa0bec03d02ea157c195828902f909ae078881a82fb00f41bd803d09ee00f40ba855f06560ddc0bb8041004600a40218165069a04ec0d7855510c21ee43c5817d14121254298826b113d0a260d084f682fb10741a2838e82eb00f42458175067a146c0be8175007a136c02080250046009c3f687b7105e03c440c828910ad05f609d847682eb05d4245832b007a008c3c081c702fa05e43df8227090e04ec1ca8526890f0cac011850b072b08bc3e1417d891605d40e387810656059401180270f6e211c0be822703b6) (ReplayFast.packedGroup 6 0x69c11f8117032501de1ae819d0452089c107802500e201dc33c86a5114a1ac2038c73b0d1e193c35b84670e6901660df83b502b6077c1898047060604bc02c8078801b00941e480c30566003400ac1e1136a0ee2006c19d045200542578253044e083c01281b1037a04dc0388145001a066c01e863f0cea19741aa82e706a20efc0ea809d123a12540b1831d02d20f1c1c8861d0ce2067c21d419b8666066c1a0870e83370a9c0abc915094905160ce822904a606f409b81b1002a089c01281570b2218142e685fb06b2051209bc19d045200941c483f3070204dc4f389b9047e06164d881e682af06741148253044e00942be85bb0b660a342d485af02ce098c496838907020fd40d189da818706741148009002a12bc12982d1006200941e483dd064e0ca419683f111de0b0c1db81e1060a056c189804712da0bac09780a3047e0a3c4df82db08ea0d9c2dd4015833a08a4113820f004a094c00a80c30caa1614319865901ce12544d040c3878a00f40ce8229044e009415680c3094a118422f8789091a26840ab81e90c55030e3138635018606cc495845e802b0674114820f004a04840b08167002a1b3c2f8819b0e9100561318167030a0a1c073846108d610b417189c5025200520c2c5b70bee17a40d983bf05ce0dca0b0c35906d605840b381850bde1b343a3819b836602720c2c36b06b20b9c19881850b61058614d833c82430674114822704c6048435486f50dfe0ab449e8712824306741148227004a048414d815705fe1be2090c359046a17240e386f8823f047c090807b05b504de0b089ab0349049e14d819a818727042c3407186f61b4201cc6b70d4a08bc33c400d839a0a6c36c4009833a089c2578137049e002417b80390452009415d83dd057e093c009806b001a090c06181e70726056c4c682eb014602c416d8353024e0d9c2b485bb0b5a01c42c942f7857624ec1ee4079824e047c03c82da8493073c415403984921e4c1e48039133d073e06e856f01b6184206ec0dd01b2170a01cc2490f2612bc01283c90072046409b8243047e0aec15a84a107ba077c1938306826f0aec494400182a6072400040c385ee115a01cc03912a2067411489a7018609243c984af044e00941e482bb056a04dc1ee81df05a2093c193832f068a004c004830700d612840ca835306ce16a42da85af0b5a11940e7436790a621cc0e487fa86c31e9c3dd81c90f690d760ce82290b5601dc2eb43538f8a209c07887fa807309243c984af033a08a401282bb026e0f741218245064e00e21a0c16701390cc60d9814485d7024c04a823e8147028c4a74031806200cc0f3412791aa049c0908093008d0b460ce822908ad096e019815b008d095e3ff80eb107d08d61b5833c83df039c25e890a839b18bc2dd86cb038f0ab40cd41a386de0db41b4869081bf06cc06f419d847222bc1938737004a058418989cb0681061610b825680ef01dc06fc1c301be0094129818506a60d343994185830a1ccc2ea872b0276125c06d82d0830b0dac0a285d30e52060606d85fc828b059c108813b038e125c41d81cd0302068c34e847d01a607f421781ef030a10d4209899680ef070c06f802500ee051410782270dce119c12d41458daa14841a0407780ee1b54340407781fe070c0fc80df046a111c207814501fe009411386e70a421b841a6836b033a0cf436e829f003201ec03b81490ef6069609b8312828b070c06f88af0e6e0c9c19781450daa1b8c09d8847043a16f20a2c7e9028a06940ca40df86ba009432586450b02037c327836b01b617f432140df87020fc432483870c820a5c06f864283f300940fc84bd087e0bac2ca864b09d213043c48331007a0d1c1df82f5068200942ca81b30386083c4f886190726269c3fc81c910dd0cc60e1825285d70bac1ae42fb82520b8a175c1f909821e240e186d51076096e371825385d604da0fcc25b04a60bec0d981f885f71b544be86ea83f30cc412d825312fa084439785d701b60ab40fc413792520d841e482b305760ee4248813705f5096e198825b0b2a1a741f2802505b2243c1f083090e660a9e1a9891684b7009436a82d90dcd094e19882530e3e1b5437085950886118c49c872684a70094153833104a608442ca84410d3a10b412d8723069a0d9c39283890d16245c011872102720d8449482bb05f50d9e012872313c61c7212dc331004a0a9c12985950886118c12d82d906cd096e2ca844308c6096c1b3c0251352175212dc5950886118c12d89a90bad096e2ca829706da110c231838904b626a42cb425b869a1654220848d11c9094e012836707061b5437386eb052e1b7c1c0825b0256094c4424383804a1f5c16c872a86cf1b5436e433186620d7636a8630866306cc19882130b010cc6012864b066219041ae82d90c9d0d761c4861913e2110c23189a90b010cc616c897d0c9d0c960a98438862321b406987f68507210c06987ea820b03744098801020a1f2a02dc8491072202c411886d0f82040402d425782ce0d64192402586ba0c2c1e4831104ae00a4018836703e207ac11f80a1004a0cc44cf4257923e1204050825703ce00cc0f841d591fa0a1c073826304261882073c43f11fa036c14382cd06460a0a06bc213085500f60ea8637007a19b41c1860b0462039c01e866d03aa18dc1c1860b0b12)))) (q (q (ReplayFast.packedGroup 6 0x69c498807b03320cfc19d816b02de076c4cc41f18002091209ac13503e2025426a834a83e304d42f185f103e217d20bec1d103f205f209ac001000a0b6c0fd89a3012a095c4aa813484af0b5c0ee883306fd04d6467886b045604d411e41fb800203540fd87490ec2114c23182570446198212bc4c3096a1d843b18749078a0f9c121c31507ad07ee06a81fb0e9a1d9415682cd08c612d43328223082d082e107823c83f703540be81f181aa07e20d2c24d041505f61b5874b0692241a034c09b03e200d40344125856e266a091c2bd112d028e12b882a805f260c45c81fa8023090c43f4007857a21fa002c095024a09ac0f5826b13560254135802f0246049400381a7000a08ec00883cd0376069407480a3056a0acc0be84750ba10046000822b080200444dc830906020af43cc806484d7025411f41d18be21d240e8876284bf000c0bd418d8316063442c420d82f60cec0bd83b50419094e0ed859c812b04bc12d818f0129074638188a50d31025609781d100ea02520e8c12f04b6074446a817f000208e4200822a849f0b5c43f424b81b61c1a0e8c12f0232025205dc259093202ea0bdc17b0b3901360e8883e8097012c02687a2848f222c083880e848b09141238223043618d2123c663042e1c12122c5f3136e161a047c08f0181006e3f4801b11e108462e585b90422163a07dc83d01f61f1a121c83d01f21ff211ac349069a163a012c0250b09038607086af04361b6a114c9630b6e180c10a85c8815302a421041d386ae074a113c3e712160dd41bb8690843f088c30f42018432087c2d441f986d617f20f3c901114d000e19d83b50006083207bc7ff0f9203dc41f41dd85ae0aec4bc40f190561f2407887fe83b31c5c36b842b0d3d075e1e1849b1215075648088c907a9074e1a7803c808b0c644a4402f805e01120e8c1031115073e1a48924828b0d240eb841680b301643f7412d828a1fba066c0cd025907361a682c8838f0d244f941c1819609f2076c0ed0eed06f60de80e4837f046443441bd879a25aa0d2c3cd0402000c1dc41a384b607820cec3b1076a01920cdc66503421a6a0c2c30f05e905f644987c504da223209ac833026905ee11988f682030d1c1a6803c811b20f43e380ed1051002e00583f28117022c0468864802f005c41b409d88fe027408087e082f303ec07c87a882eb1c4441b416984860914147415b900e041c42f4029817a1fba005c00b13460e043848028828b03dc3dc413f906608fa09bc0eb01f22082090c0f101e61efa080c0f70f59025612d81e68017002c11d800b0472027c080818480bb051409b8834800f026c0034029871200a2005c00b057a002c1e5879b00c9011604a80068017002c4ef403f82b620f2005c00b04b604844f28007047d002e175803f008a0f2c1f88175066e0cd4097897b000208fc115800b0806076409f805c824304640f340a382420acc15d80a3077104861d9812082c7106c477416184ce239a03ec32f00f905160a287bd01da207a0a2c0ef028905763f4895303c1056e3ca87dd01da1e920aac2f10eea1df43b880eb0ee5051607d87aa826f1ebc07a881080cb019447740af815e074c5014135826e04d43f141378fe603ec07c87a4826b270c3d74121856a09d202ac0eb00a90426054841080ab030c4688054820b0d241a689ec820300cc0ac804681bf05740ee405d80ba076a068c3851395030e068812c8177091c16140ad820202f2054c4191365028e194833904ed01960e88a028077023401d83ff08121014024829500c9027607680eb0f51020644a87c704da223a03cc7d30502218a03bc15302aa2102038c17d00b705ec0bc405984d61ee201cc35702ca09941bc8039091e1184259849f0742259a01cc3a9073e168a01bc21902ce0d5c0e081f6805b059c1d1402586ae2422010c0ad1309006e09a8140802b0e2c4af400d81b607f42228452801323e430a4001801a12bc0ce8229044e00941e4800904a603941688059057a00844ef82df002a04c404089f7012602844cf802d03ce0e4c182801b006e00043ff40378506214442787cd102e200c1408108800321d401681c900020c9401c824b006e2034054882480370084424886d11061fdc443825f06490056006819d0452277c16f8059057a12bc12982d1044e03941e48015047e1fdc3c889bf133e016a00ac01b001a067411489df05be089c07284af04a6083c01283c9006208fc4d581a7000e267c01c8095002a0d9409081610462183200dc00d033a08a44ef82df00b20af4257825305a2089c07284bb00e2006c0818031047e26fc0d383610ffe03dc2b3401b801a067411489df00b20af4257825305a2089c01283c903f2083c16f84bb06221ffc07282df00e2073c0758055082a104c203842300f201dc04b82ab133a0d8404089f7009602ec00d899f140a201203cc29d05360d6c09682d30b9101de42881c910e101c640e87df0392205a02cc19d0452002400683c907ba0ca4477899f05860edc0f140158c12041430f400d895e06741148227041e00941e480310012094c006801507ba0c9c194832d07e223bc16183b703c20c140ad8313008e25b4175812f014601c4147823f05b626fc23a85bd01be16aa00ac00d033a08a425782530062089c01283c907b60acc00a81b1037a04dc02c81e700ee) (q (ReplayFast.packedGroup 6 0x6e00083c5005e006c4b082ad0c7212ac06786d7004e00fc38b401b805e00041b589e30982123400d818111fe0c5c02880330d590146459819f09a5006e4f184bd07ee13043c4836b005e000405f81f90302035447d863d10761c341b1824d117a0e5c00d402f80020f140178961055a18e42558051019e1b5a028c3c5055a18e4255800112c225940ec869f06ee05dc2fe402f80020f14073805101da00cc356867d13d600ba076c9e3097a0fdc260848d06d602fc0c0863d039a1a1a073c17703f101ae2d0816080a718cc0e6868280a32584030806900670d24019400f8046014c007800105ae01ec028822b10fd0146506805100d61a34309861a80d701441bb806b0c861cb41ab8907112e0354046811912a901ae1bb807b04c601ac32d830d0d9225043a8406b830e248a007c00100460b5c035822b001e01a443f400f81ce261c007801081cf0f1444b87c7055a18e425580cf01f603d408a8828819f090c491403f836600fa03dc16b02c901a603080ed0d59018610e8213044218f2029c00100460014035805300d201840b58417096612ac25a844d122a0fe403d406984521d6439586f90d8e036c034407b8b8e06e436f405380d6008c03d8229019e014c33987390e2e06cc1a0407b93c612f447e80e700f6129435a40e793c612f41fb88fd06d625940be821d094a039c3744061820a0dac32d872d04c60184093829b04de0e9447140cf8dae0bb4359407b86d60aa416282230c4101ae16b81bb1226255402f811f00d6269c08d84748067278c25e83f70552081c10f40238002008c0b780330eba1b2c32e817b09661e24186883b0ea500ce020807b0066066400688bb077a12ac22d8915135a1baa03dc0410db61adc22d83bb061a1b4a019c0330cee1cf425284610f120c3441d8768806705ec0c184aa8047000402081630066008c3ae86cb0cba1d6c45d84b30956123434e81cd0d2e22b437e81b30e29008e000802300f61abc36d80cf0c5d01ee0008041001a01ec38c8675019f1dac06d846308a5003638d86770366059c006407b800201041de8349129202c4259863f0f1212340e680cf00f605240ae883b117a1c3a011c00100461dbc09c86d88047000402081a500461b6c48884ab122a066a011c8ad004504e609c84630337246c2294033800208ac019875d0d9619743ad88bb096612340e680270d2d00ce000822b00661dbc0cd86d88067000411581c5004f22cc0138033034d0716000822b034a0d3402081c50db619fc0d0836f11e624420e2c0010456008e0d280010082066c35180230852060e48a8182834b000433b862f033704e4231818388a605de06a805e82c700040b18041049d058e002800102ee058c11541778eba1b2c32e875b0e5e0d240bd8061053612cc22689c8808301040bb82210c5d058e00082d7030622cc4df823702c5060e10780050002060c32786b70d1e1cec39e81a106de0ef44c74183855a12940cd81a508c218bc33f81830db10696156819b00c218ba0cdc199094a049c23181390edd066633b82a10c9d065e06d82ad0642114a067c0e10d121a8c33f86a1082e036c15680cf03660ef418f404587b2118c0fe84b50089003e007806a830710b40aa417d8cb60b14326417b91761c04327416b8442088c3124139896a22ec4a483490ce9010636d821d0ced008e0118041027222f43b441658d92087432d416393ae21ac0464155869a06840b28182826b2744467412585d2075a08fc11103c503b610982170c5903460a384008033034400c4097855a025c24f40b187a612ac48a80db059e0b3419183ab07d100be117802e812f118c4ee406d86be0f341be803504ce000c1a182af040608ea034c3bd1231017e0dd826103ca05ea029c3bd114d00fe06d800d063a17f2009c14f080100160058001000a04d40098052800b001409a8013007e17cc2f1824505b613540f5837f061a174425185ee807f178c01f85f080a7135412f403f8b0e17cc2fa89e3097a0fdc45d84170b6226941224013800200fc3b2874d000a01a402f86650446004c186875f07760b6c13c806c802700fc332805f03561d3400282db00a60df41e6801306be26ec1bf406d88b61cc202fc069007e1d943a68135000a02543b1866504460b6c029808d012e0ab433283490a9e017c0368267034a1d7c3b684b3095610b448a82cb0305025e0cf88b3033501b602f86650e6226fc22d826311660e7c0e2869a80a71d94156805280d300fc33282b30eca1d34156805300bb06ac2ce40538e0e092c4ab876a807f000401f83cd023e0014034805d06be0b6c1be837f04f2065c45f82ef00a50176034811f026a001404a808d0027013c04b806d137e01ac16d82a50026017405840bb879a058a034c03f023e04d400280bb05b60774034837e81770af4159809500a205542ce403f8002001408f82db02fa00fc1bf803504f2099c04d827280bb0c2c12c403f812a04d408f800505b605f401f816b00b900fe08f8095026a001416d817d00de08ac05d803f01da049205dc06f06fa025c4ec804f065202c41858065017503b63c280ed0f0505f616b816f86fe00d40f540eb8fea20dc075882082d726fc120411f826a025408f89e504bd047e00282db000204d404a81f1023e07440b586f505521c120b5c0db02f9047e4f2811f0716) (ReplayFast.packedGroup 6 0x161403484bd07ee22ec2d7802d01c61702016c231005901a6007836b00a60b644ba823101b226442e0406784ce0242017c68300ce03640058689078a00bc4c5861680cf00043434063855a049202dc2b90161012e099818e808f25541e68047009604bc04b404b84b6063a023c18f047e05644aa81bb079a019c0258047061205440b889a30566225a023c23f12aa0f3403480c91226063c0ac8047062601660a68058801f002c2bc80010aee018c259848d00ea15d42b2835709a6067c0e680d906d601b42b9814f1322064c200814b009e08ac007805a80eb01b4185857280db00042bb806309562274005890b0af1018e005857900c615d41a4836b082e0a4410783a1073a241c31c80d50926159410c81cd0ad6082406c406392b20c342b8403180620caa02cc031017d015e018820c80ab00c40bf4051806208ca025c031034d011e01881ea802f00c40234011802e0042024c3e513c6035a014c357086602d2002c5e3001617d425785d1000a243450785f0800b001400582df01ca0922010c48d0399007e002856e803b0084418801d100e012400f881b0216217a00fc86910ce0084418801d100e012400f807f0095007e0108831003a201c15e87ef019600a4072805110c6219412e8055009e1a1402b87b9051608140b6885b0116065400f87e9108101560108831003a201c025804880a301240108831003a201c08e804b8fa6043c42f4049804220c400e88070052219c42d8131012602643e987b9057a1fbc05280c5083e103c024805910d10086433804b0042201a025c05101cd008615e87ef00aa1ee4044802101d2012a02ac12900aa090202cc02904fe0b7202ac051103600a44c280b9015d0086028881b10ce0af4010812c80a30154044808500a1015643382bd0fde03a402a405180a21ee2010c029130a008405c87ef01f202bc42e404b8152030a014c029047d00ae07f80bc8053007440380ff0f1a233c03680030051007600e8865014200aa00ec01d005726c4434401d81d61fbc42d80d310be01d440d8293003a024c04c812f00c61f4c02587b900b20434041856f0ada09a4136829b053221842ba802b054a0df403b82f902d1018e13f807900c60322075c1bf015503a60ad885f0206039e40d89a310d1014602787d2803f029400f81c90731008e011805081c3173c000872d01ce038436f864304360f640b3876b03fa118c37240e180020b5c2e780e100061cb44d282250c86088c43e811b119d039e2e780e10006035406d89a50dbd03864ef800105ae0b7c44b40d792160f82047c46307f2116422982e305c2023c49340b58016169c05a80d681b3002c2d380b50002169406bc8a70b35033e1ab83d280a30144108400991f200242e6404d809a20aa00bc017006902ee0d580ba817f06ac12940b7835603a2058c1ab133501960d58064815f06ac0de40a7835602ba04bc1ab133d02460d581ca80f706ac501406d835623ba034c1ab0121019e0d583b880c3164445d85ba80bf03441f1405387ce242c1e285e680a308042bf82150af9002606c8008807723b40c38920805700ac01d402d86ae00b2022c153014d0106095858b043217fa01fc8cf000500d6075803f006a1f9a00bc40b002d00fe09b80f31029005e00b81790f6203f43f3403581de1f82013c7fd105203cc43f402380d20184011400f82be0502006c1090381000e000800b001a000c00786b90d96009c36383750d9201ec31282b107860c2c3624027801a000c00786b90d962154364400f801a003c00186c113aa1b6a007c00d0006003c0f38003001a003c317804100370d5c224400f8d86003c35f801b09562274485830b0d79006e4ac830d0d75003e15482230c450036013800d001e006c2a486fb007e0c2c3cb80d7006a1a5201fc21300061cfc002803f03de1d5a01fc3750eb20a5c184865b02021d4409d83bf0309006e007800d004e00144b284ab096a227434e83f912160114296801b06161a4c17d84808037000c002800d12ca009c00784ab113a006c110803f12160dd43aa8349052e0b940a28129033e08ac11e403f800600140068965004e003c00d84b3061200fc3a785390cb10116001800512ca12ac44e801b121604ac022830b0df101164b284b3007f12340e3401b8dda259425589150b8d003e00680270006006c4ea800f0de1006e1de828912ca0f14255889d121622c400d830b044e14dc01ac2af0901006e1f083090ca614e43a1400d804e000c070800d0eba1bf43a081b301b601144d4400d804e03840068003004e03841de8035012e1bcc3a283c7003500d618583bd01c20c243b383d30956245449c89ad0de5009e00182db0f3e009a001c3f5000500ce067802f855a0952011c21b043d006e0d98196801f084c01f4003801e006c0018035000208ac157823a80070f341af803506fa099c001837f00da0d0c0d682af02e6019c4bc82790582027200dc0230036000403d802f0cb21b1c3ac8911077a0d5c25580b1122a1be423780d50a8a097a017c0010036008c03d836b005e01441a4890700661a9a028c6fb01b607bc454875700321a52019c0b706920ef41fd84b30162242c246812b0032014a017c01b000200bc2a48003004d00be011836b069205dc483401b801e006c011402792aa017c2ce89a700ea046c159813f08e9))) (q (ReplayFast.packedGroup 6 0x244400f84ab02ae175a00ac02b000a002c02b858d0b220d244f180150536008a006c021004e16f400684ab04c62454496802c801b014c01385bd001a285418685c4804f00ec01c802680770f14016400d80a617241a48a0100a600ec09583c3007209ec006403b80760c242e2403b8076014a01cc04100a5009e02985bf06ea0f9c25e83f71202259c2bf401980962564259848d0b22181400c81cd01b1007e002804b0c0a0d2401383d109661234302804b000a071c00f85e0804f012c1d0801f0bc2127c4d781c6801b16f4070803d00161bac01982230c61001e15e800d0132028415f8275013e009c040879d00ca029c00380710b0218c410d8038801b005c0988011033a078a000c0010019015e000858e80a700042e54051800217fa027c0010c05012e0008606808b0004115403d80021ba201cc0010c9900de00085f8805f0acc0584015802a1602011c4c1091a27ba00ec247107d0026000800880370af404e400980120b5a008c011022e01540c981190046006c06c80030222269401780db1055004600e89a70006044408c87e90021007608c87a102220464011811700aa03fc0e1801d0fb6062c0ef88750fb620ac0438073081a10dc44d80d300f61ffa01ac25b0801008e08c888a803706343e781890fa1005600a800b0b21005600d858d095e163c11a8015003e240c2c14015807a12bc00a401b80360c3401e401b8012129c00ac58f0776229c2c240098012005402e82b9036d0056004801505aa002c01b84ab122a17b401a845280130b5400480150016181a004c009002a0b54016800b0efe164400d85e08043002c2e64009802a00244be859080130054004897d0b99002600a801f00420eec10c81130956245434e86ef001e0fd429c8031036a00242f6402192fa17ea00ac0150042008c01c80450612012c45e404583a6240c2ec89fd0bb500e602e805101b20ddc011801f03a624144834021802a036401180210afe00e402240158046008400a857f06ae240c022c5bf0083007c2e2803b8776229c0164015804605b4002805d115a083c00a81d5006617a41d785d8806b035402b402385aa00842e580050056180c00ac36b00ae113c00a4021800a0b54011858f02ce07cc01d8035018e050c25e843f03ee0e9c0478020806b0b5401181f3008200d42ef4041845e036416a802300760b4c00781f30032008400f80610f2e17fc15685f9121612fc0f4803100b60c0201dc2d5004607cc01d822f046207d406c800f004227542fe85df06e20064020403b83e600140a18021078a023a011c1f305aa00ec1078023057a25ca01dc1f3005a00ce1e28032806b27540164031806216b400585bb04ca0dd447f85ae806300c42d485af001616ec01d803501b201142dc82d50b56098c47f8371132216d2022c0310b52002c2dd85af055a00ec1e2863909560f3c4ac82d700b216ca01ac0310b52002c2dd85af055a00ec1e2863909560ddc47f85fd062e098c06a85ab05aa16e41eb820f114500c600585bb0b5e0ab41e286390956124c0ff800f006a16ac02285b912b216cc186824d06c616dc1cb836b06920e3c20b8031033e082a022c0350b560b5401d4035801616ec2d782ad03fe003c13188ff06ee0dc401a403b807600042dc403b801616ec01585b706d60d2401d85ab00be123402283bb00d616ca022c00b0b76229c2d7403580a616d2015c06f061a011c0008017045602dc180400d84560032013c2b70175005e11c80550475004641587ff10ea011442b400d8046001e4408011002e001c08a89fb10fe039436a82d7057601f445b400780ce202441b802b00ea010c0338809000e1fd400181c30019005e0338809000e1fd44108017004e20da00bc821000e1fd401a80750242026400b403580ce01b4404402b820e21da013c03501590046008802700ce202400387f5009e20dc050802b0261013e0088821004e019c404804f0181009e41080070fea01a40134017802e01e40984011800e01dc00880a10952005c03cc00301be08e203bc88100fe019c212817500eb001c3fa8067017a2022036c10b10ed013e044804f0f7d019e033888080d309c409040678f1e08ec08c8096809f021402787d480c301841d881a280c3007c03789e6803f09341b18397003e005c4e98099013608fa01bc0610c0d007e1518016800b002c00280370be217d40e7801f008e037201bc037050a17d201bc037008e170a01bc01f046200142f183c507d612f421f83f7006e161a02fc4b30982122202cc36300cd001600285f2801309fc2e681670eda12ac34e8915096610c421684a5125a114c377831b001207840a38059078e180418580190c0a03640d0819102a9016625882ad08aa04d2016c0210059009600c800e804300042f580210bd2170402c85e50776009406c85850432033c259848503520c2c11c85e700be08aa02cc021061a17a2029c01901b1009601285c0805b002c2f640218bc6005601684c10042005406c4021805a0084260402d85b201a406c822f0b8200b4489836b00a601640c74069805a0dac0298001003217ac42a85d8802b01a42f3848d090a0dac1f289a105fa03841288585069a01b41c685d90526099c00a406d869a27ca034c43d005a0dac00c88990bb209442cf402d800200b2010c0210b0900b6007836b0bd6) (q (ReplayFast.packedGroup 4 0x408d809b00360232003c00b05be000e0018007016602ac02a804d0011001e02a8003000e048c00e80098146003a003c12300aa0074001800f00aa20cc07b40038f42225c004802f000500160028001079a02540034005800a004401f4005808600141e68007812e2552002c0e50262026400380f0800300b40058005009600ac02789e3098212142188789002a0034000803712b6009401880510802004c0a380d9045e04f2000c0050016012c015804f00020c2402880190362018a00cc30900a2002c02589e3098212140f0814707c50016000801500560014005800d00420864176801f0bad0016005800d0056005400080210bf6181410c80cf096612142188789000a0094300801901b2004c25c803080330d5c0f6822d004604f2002c5fb0c0a001400783fd0bc200643008025878e009200cc0190bf5009641d88cd0047034401840218432033c255889d06ae0f140148a0b08d2278c02480250bb9000600a802b00160034000802104320eec2fb82a90bf50086005804b0056013c00289e309860e7404740018056002c010804b009e0dac2fe800500160084025802b009e00044f184bf08aa0e741d082c703860bcc1d083c10846278c26183f9097e115417182e1035e0a7c0664021801a005410c8033001a005410c802b0016) (ReplayFast.packedGroup 0 0x28017047e001c0238045008e000c02a88cf006a)))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok14795 : (runProg 6 (evenMask 217) (s14795,get4 s14795 0) p14795).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit112466.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H1_R1_H4_R1_H3_R1_H1_R1_H1_R1_H2_R1.H3 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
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
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z141 := (m.pinC 3 0 (by decide))
  have Z142 := (m.pinC 3 1 (by decide))
  have Z156 := (m.upC 3 0 [11, 35] (by decide))
  have Z157 := (m.upC 3 0 [19, 35] (by decide))
  have Z158 := (m.lowC 3 0 [2, 1, 7, 11, 19, 35] (by decide))
  have Z159 := (m.upC 3 1 [2, 1] (by decide))
  have Z160 := (m.upC 3 1 [2, 7] (by decide))
  have Z164 := (m.upC 3 1 [1, 7] (by decide))
  have Z166 := (m.upC 3 1 [1, 19] (by decide))
  have Z169 := (m.upC 3 1 [7, 19] (by decide))
  have Z174 := (m.lowC 3 1 [2, 1, 7, 11, 19, 35] (by decide))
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
  have Z228 := (m.sepC 5 (by decide))
  have Z248 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z249 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z250 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z275 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z277 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z279 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z280 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z281 := (m.sepC 6 (by decide))
  have Z301 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z302 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z303 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z306 := (m.lowC 6 0 [7, 2, 14, 22, 38] (by decide))
  have Z316 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z327 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z328 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z329 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z334 := (m.sepC 7 (by decide))
  have Z335 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z339 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z345 := (m.upC 7 0 [5, 3, 15] (by decide))
  have Z346 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z347 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z352 := (m.upC 7 0 [3, 15, 39] (by decide))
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
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z464 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z531 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z551 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z554 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z557 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z560 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z602 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z603 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z637 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z639 := (m.upC 12 1 [14, 4, 28] (by decide))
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
  have Z705 := (m.sepC 14 (by decide))
  have Z706 := (m.upC 14 0 [15, 12, 10] (by decide))
  have Z708 := (m.upC 14 0 [15, 12, 30] (by decide))
  have Z710 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z711 := (m.upC 14 0 [15, 10, 30] (by decide))
  have Z716 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z717 := (m.upC 14 0 [12, 10, 30] (by decide))
  have Z719 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z722 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z732 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z733 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z735 := (m.upC 14 1 [15, 12, 46] (by decide))
  have Z736 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z738 := (m.upC 14 1 [15, 10, 46] (by decide))
  have Z744 := (m.upC 14 1 [12, 10, 46] (by decide))
  have Z746 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z752 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z754 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z755 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z756 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z757 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z762 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z792 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z956 := (m.upC 18 1 [16, 22, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z984 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z987 := (m.upC 19 0 [23, 27, 3] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1002 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1006 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1015 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1062 := (m.upC 20 1 [22, 16, 52] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1090 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1092 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1093 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1134 := (m.upC 22 0 [23, 18, 30] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1152 := (m.lowC 22 0 [23, 20, 18, 6, 54] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1178 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1300 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1320 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1419 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
  have Z1420 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1450 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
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
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1567 := (m.upC 30 0 [28, 22, 14] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1700 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1803 := (m.upC 34 1 [32, 38, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1816 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2012 := (m.upC 38 1 [39, 46, 6] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2023 := (m.upC 38 1 [46, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2026 := (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2045 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2060 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2066 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2163 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2169 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2173 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2284 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2391 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2398 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2447 := (m.upC 46 1 [38, 62, 14] (by decide))
  have Z2448 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2450 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2538 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2544 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2550 := (m.upC 48 1 [52, 56, 32] (by decide))
  have Z2551 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2605 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2639 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2697 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2703 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2707 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2710 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2715 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2719 := (m.pinC 52 0 (by decide))
  have Z2720 := (m.pinC 52 1 (by decide))
  have Z2721 := (m.upC 52 0 [53, 54] (by decide))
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
  have Z2780 := (m.upC 53 1 [52, 55, 49] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2784 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2785 := (m.upC 53 1 [52, 49, 37] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2807 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2809 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2810 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2818 := (m.upC 54 0 [52, 50, 38] (by decide))
  have Z2820 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2822 := (m.upC 54 0 [52, 38, 22] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2835 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2836 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2844 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2845 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2846 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2848 := (m.upC 54 1 [52, 38, 22] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2914 := (m.upC 56 0 [57, 58] (by decide))
  have Z2916 := (m.upC 56 0 [57, 48] (by decide))
  have Z2917 := (m.upC 56 0 [57, 40] (by decide))
  have Z2918 := (m.upC 56 0 [57, 24] (by decide))
  have Z2921 := (m.upC 56 0 [58, 40] (by decide))
  have Z2922 := (m.upC 56 0 [58, 24] (by decide))
  have Z2926 := (m.upC 56 0 [48, 40] (by decide))
  have Z2928 := (m.upC 56 0 [40, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
  have Z2941 := (m.upC 56 1 [60, 24] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2951 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2955 := (m.upC 57 0 [56, 49, 25] (by decide))
  have Z2972 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z3010 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3013 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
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
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3583 := (m.bitC 27 2 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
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
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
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
  have Z3978 := (m.poolC true [13, 21] [1] 1 0 (by decide))
  have Z3982 := (m.poolC true [13, 22] [1] 1 0 (by decide))
  have Z3984 := (m.poolC true [13, 22] [2] 0 1 (by decide))
  have Z3986 := (m.poolC true [13, 25] [1] 1 0 (by decide))
  have Z3988 := (m.poolC true [13, 25] [2] 0 1 (by decide))
  have Z3994 := (m.poolC true [13, 28] [1] 1 0 (by decide))
  have Z4014 := (m.poolC true [13, 42] [1] 1 0 (by decide))
  have Z4024 := (m.poolC true [13, 47] [2] 0 1 (by decide))
  have Z4026 := (m.poolC true [13, 49] [1] 1 0 (by decide))
  have Z4030 := (m.poolC true [13, 50] [1] 1 0 (by decide))
  have Z4042 := (m.poolC true [13, 61] [1] 1 0 (by decide))
  have Z4046 := (m.poolC true [13, 62] [1] 1 0 (by decide))
  have Z4058 := (m.poolC true [14, 25] [1] 1 0 (by decide))
  have Z4122 := (m.poolC true [21, 22] [1] 1 0 (by decide))
  have Z4126 := (m.poolC true [21, 25] [1] 1 0 (by decide))
  have Z4134 := (m.poolC true [21, 28] [1] 1 0 (by decide))
  have Z4142 := (m.poolC true [21, 37] [1] 1 0 (by decide))
  have Z4144 := (m.poolC true [21, 37] [2] 0 1 (by decide))
  have Z4146 := (m.poolC true [21, 38] [1] 1 0 (by decide))
  have Z4154 := (m.poolC true [21, 42] [1] 1 0 (by decide))
  have Z4166 := (m.poolC true [21, 49] [1] 1 0 (by decide))
  have Z4168 := (m.poolC true [21, 49] [2] 0 1 (by decide))
  have Z4170 := (m.poolC true [21, 50] [1] 1 0 (by decide))
  have Z4174 := (m.poolC true [21, 55] [1] 1 0 (by decide))
  have Z4182 := (m.poolC true [21, 61] [1] 1 0 (by decide))
  have Z4186 := (m.poolC true [21, 62] [1] 1 0 (by decide))
  have Z4190 := (m.poolC true [22, 25] [1] 1 0 (by decide))
  have Z4198 := (m.poolC true [22, 28] [1] 1 0 (by decide))
  have Z4206 := (m.poolC true [22, 37] [1] 1 0 (by decide))
  have Z4218 := (m.poolC true [22, 42] [1] 1 0 (by decide))
  have Z4230 := (m.poolC true [22, 49] [1] 1 0 (by decide))
  have Z4238 := (m.poolC true [22, 55] [1] 1 0 (by decide))
  have Z4246 := (m.poolC true [22, 61] [1] 1 0 (by decide))
  have Z4250 := (m.poolC true [22, 62] [1] 1 0 (by decide))
  have Z4258 := (m.poolC true [25, 28] [1] 1 0 (by decide))
  have Z4266 := (m.poolC true [25, 37] [1] 1 0 (by decide))
  have Z4270 := (m.poolC true [25, 38] [1] 1 0 (by decide))
  have Z4278 := (m.poolC true [25, 42] [1] 1 0 (by decide))
  have Z4286 := (m.poolC true [25, 47] [1] 1 0 (by decide))
  have Z4290 := (m.poolC true [25, 49] [1] 1 0 (by decide))
  have Z4294 := (m.poolC true [25, 50] [1] 1 0 (by decide))
  have Z4298 := (m.poolC true [25, 55] [1] 1 0 (by decide))
  have Z4306 := (m.poolC true [25, 61] [1] 1 0 (by decide))
  have Z4310 := (m.poolC true [25, 62] [1] 1 0 (by decide))
  have Z4374 := (m.poolC true [28, 37] [1] 1 0 (by decide))
  have Z4376 := (m.poolC true [28, 37] [2] 0 1 (by decide))
  have Z4398 := (m.poolC true [28, 49] [1] 1 0 (by decide))
  have Z4406 := (m.poolC true [28, 55] [1] 1 0 (by decide))
  have Z4414 := (m.poolC true [28, 61] [1] 1 0 (by decide))
  have Z4478 := (m.poolC true [37, 42] [1] 1 0 (by decide))
  have Z4490 := (m.poolC true [37, 49] [1] 1 0 (by decide))
  have Z4494 := (m.poolC true [37, 50] [1] 1 0 (by decide))
  have Z4498 := (m.poolC true [37, 55] [1] 1 0 (by decide))
  have Z4506 := (m.poolC true [37, 61] [1] 1 0 (by decide))
  have Z4510 := (m.poolC true [37, 62] [1] 1 0 (by decide))
  have Z4534 := (m.poolC true [38, 50] [1] 1 0 (by decide))
  have Z4536 := (m.poolC true [38, 50] [2] 0 1 (by decide))
  have Z4546 := (m.poolC true [38, 61] [1] 1 0 (by decide))
  have Z4550 := (m.poolC true [38, 62] [1] 1 0 (by decide))
  have Z4594 := (m.poolC true [42, 47] [1] 1 0 (by decide))
  have Z4598 := (m.poolC true [42, 49] [1] 1 0 (by decide))
  have Z4602 := (m.poolC true [42, 50] [1] 1 0 (by decide))
  have Z4606 := (m.poolC true [42, 55] [1] 1 0 (by decide))
  have Z4608 := (m.poolC true [42, 55] [2] 0 1 (by decide))
  have Z4614 := (m.poolC true [42, 61] [1] 1 0 (by decide))
  have Z4616 := (m.poolC true [42, 61] [2] 0 1 (by decide))
  have Z4618 := (m.poolC true [42, 62] [1] 1 0 (by decide))
  have Z4670 := (m.poolC true [47, 62] [1] 1 0 (by decide))
  have Z4672 := (m.poolC true [47, 62] [2] 0 1 (by decide))
  have Z4674 := (m.poolC true [49, 50] [1] 1 0 (by decide))
  have Z4678 := (m.poolC true [49, 55] [1] 1 0 (by decide))
  have Z4686 := (m.poolC true [49, 61] [1] 1 0 (by decide))
  have Z4690 := (m.poolC true [49, 62] [1] 1 0 (by decide))
  have Z4692 := (m.poolC true [49, 62] [2] 0 1 (by decide))
  have Z4694 := (m.poolC true [50, 55] [1] 1 0 (by decide))
  have Z4702 := (m.poolC true [50, 61] [1] 1 0 (by decide))
  have Z4714 := (m.poolC true [55, 61] [1] 1 0 (by decide))
  have Z4718 := (m.poolC true [55, 62] [1] 1 0 (by decide))
  have Z4730 := (m.poolC true [61, 62] [1] 1 0 (by decide))
  have Z4733 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [13, 14, 22] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [13, 14, 25] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [13, 14, 28] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [13, 14, 38] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [13, 14, 49] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [13, 14, 50] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [13, 14, 55] [] 0 0 (by decide))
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
  have Z4764 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [13, 22, 25] [] 0 0 (by decide))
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
  have Z4814 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [13, 28, 38] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [13, 28, 42] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [13, 28, 50] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [13, 37, 49] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [13, 38, 42] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [13, 38, 49] [] 0 0 (by decide))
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
  have Z4885 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [13, 49, 61] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [13, 50, 55] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [13, 50, 61] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [13, 50, 62] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [14, 21, 25] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [14, 21, 49] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [14, 25, 55] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [14, 25, 62] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [14, 28, 47] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [14, 28, 50] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [14, 28, 62] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [21, 22, 28] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [21, 22, 42] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [21, 25, 38] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [21, 28, 42] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [21, 28, 50] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [21, 37, 50] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [21, 38, 49] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [21, 42, 49] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [21, 49, 50] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [21, 49, 61] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [21, 50, 55] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [21, 50, 62] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [22, 25, 37] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [22, 25, 49] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [22, 25, 62] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [22, 28, 37] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [22, 28, 42] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [22, 28, 50] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [22, 28, 62] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [22, 37, 38] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [22, 37, 42] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [22, 37, 62] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [22, 38, 50] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [22, 42, 50] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [22, 42, 61] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [22, 42, 62] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [22, 50, 55] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [25, 28, 42] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [25, 38, 42] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [25, 38, 49] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [25, 38, 50] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [25, 38, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 38, 61] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [25, 38, 62] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [25, 42, 50] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 61] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [25, 50, 55] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [28, 37, 38] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [28, 37, 42] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [28, 37, 49] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [28, 37, 50] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [28, 38, 42] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [28, 38, 50] [] 0 0 (by decide))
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
  have Z5656 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [37, 38, 49] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [37, 38, 62] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [37, 42, 49] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [37, 42, 61] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [37, 49, 55] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [37, 49, 62] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [37, 50, 55] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [38, 42, 62] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [38, 49, 55] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [38, 50, 62] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [42, 49, 55] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 61] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [42, 49, 62] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [42, 50, 55] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 61] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 55, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 61, 62] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 55, 61] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [50, 55, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5958 := (m.poolC false [5, 9] [48] 1 0 (by decide))
  have Z5966 := (m.poolC false [5, 12] [48] 1 0 (by decide))
  have Z5970 := (m.poolC false [5, 15] [48] 1 0 (by decide))
  have Z6014 := (m.poolC false [5, 45] [48] 1 0 (by decide))
  have Z6028 := (m.poolC false [5, 63] [60] 0 1 (by decide))
  have Z6098 := (m.poolC false [6, 63] [48] 1 0 (by decide))
  have Z6106 := (m.poolC false [9, 12] [48] 1 0 (by decide))
  have Z6110 := (m.poolC false [9, 15] [48] 1 0 (by decide))
  have Z6234 := (m.poolC false [12, 15] [48] 1 0 (by decide))
  have Z6278 := (m.poolC false [12, 45] [48] 1 0 (by decide))
  have Z6334 := (m.poolC false [15, 45] [48] 1 0 (by decide))
  have Z6398 := (m.poolC false [17, 63] [48] 1 0 (by decide))
  have Z6400 := (m.poolC false [17, 63] [60] 0 1 (by decide))
  have Z6489 := (m.poolC false [23, 63] [48] 0 0 (by decide))
  have Z6492 := (m.poolC false [23, 63] [60] 0 1 (by decide))
  have Z6568 := (m.poolC false [29, 63] [60] 0 1 (by decide))
  have Z6590 := (m.poolC false [30, 46] [48] 1 0 (by decide))
  have Z6626 := (m.poolC false [33, 63] [48] 1 0 (by decide))
  have Z6628 := (m.poolC false [33, 63] [60] 0 1 (by decide))
  have Z6672 := (m.poolC false [39, 63] [60] 0 1 (by decide))
  have Z6692 := (m.poolC false [45, 46] [60] 0 1 (by decide))
  have Z6698 := (m.poolC false [45, 63] [48] 1 0 (by decide))
  have Z6700 := (m.poolC false [45, 63] [60] 0 1 (by decide))
  have Z6706 := (m.poolC false [46, 63] [48] 1 0 (by decide))
  have Z6708 := (m.poolC false [46, 63] [60] 0 1 (by decide))
  have Z6730 := (m.poolC false [5, 6, 63] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [5, 9, 45] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [5, 9, 63] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [5, 12, 45] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [5, 12, 63] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [5, 15, 45] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [5, 17, 46] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [5, 27, 46] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [5, 29, 63] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [5, 30, 46] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [5, 30, 63] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [5, 45, 46] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [5, 45, 63] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [5, 46, 63] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [6, 12, 46] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [6, 17, 46] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [6, 18, 46] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [6, 23, 46] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [6, 29, 63] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [6, 30, 46] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [6, 46, 63] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 45] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [9, 12, 46] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 12, 63] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 45] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 15, 46] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [9, 17, 46] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [9, 17, 63] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 27, 63] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 29, 63] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [9, 30, 46] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 30, 63] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 45, 46] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 45, 63] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 46, 63] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [10, 12, 46] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [10, 17, 46] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [10, 23, 46] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [10, 23, 63] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 29, 63] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [10, 33, 46] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [10, 46, 63] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 45] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [12, 15, 46] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [12, 15, 63] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [12, 17, 46] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [12, 17, 63] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [12, 23, 63] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [12, 27, 46] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 29, 45] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [12, 29, 63] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 30, 46] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [12, 33, 46] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [12, 45, 46] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [12, 45, 63] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [12, 46, 63] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [15, 17, 46] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [15, 23, 63] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 29, 45] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 29, 63] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 30, 46] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 45, 46] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 45, 63] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [15, 46, 63] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [17, 27, 46] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 29, 63] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 30, 46] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 30, 63] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 33, 63] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [17, 34, 46] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [17, 39, 46] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [17, 45, 46] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 45, 63] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [17, 46, 63] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [18, 23, 46] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 29, 63] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 30, 63] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 34, 63] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 45, 63] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 46, 63] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [27, 29, 63] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [27, 30, 46] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [27, 30, 63] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [27, 39, 46] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [27, 45, 46] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [27, 46, 63] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [29, 30, 63] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [29, 33, 63] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [29, 39, 63] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [29, 45, 46] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [29, 45, 63] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [29, 46, 63] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [30, 33, 46] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [30, 34, 39] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [30, 39, 46] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [30, 45, 63] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [30, 46, 63] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [33, 45, 46] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [33, 45, 63] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [39, 45, 46] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [39, 45, 63] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [45, 46, 63] [] 0 0 (by decide))
  intro h45 h46 h47 h64 h78 h86 h91 h95 h96 h106 h109 h124 h128
  have u45 := posOk (f:=f) (i:=45) ((cell (p:=z) (x:=44) (s:=0) (by decide) (by decide)).mpr h45)
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u47 := negOk (f:=f) (i:=47) (fun eq => h47 ((cell (p:=z) (x:=46) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u86 := negOk (f:=f) (i:=86) (fun eq => h86 ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mp eq))
  have u91 := posOk (f:=f) (i:=91) ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mpr h91)
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u109 := negOk (f:=f) (i:=109) (fun eq => h109 ((cell (p:=z) (x:=44) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u4 := Z141
  have u68 := Z142
  have u27 := (R u91 Z1341 91)
  have u92 := (R u124 (R u96 (R u91 Z1427 91) 96) 124)
  have u32 := (R u96 Z1606 96)
  have u42 := (R u106 Z2136 106)
  have u53 := Z2719
  have u117 := Z2720
  have u57 := Z2912
  have u121 := Z2913
  have u122 := (R u124 (R u121 (R u106 Z2975 106) 121) 124)
  have u123 := (R u124 (R u121 (R u91 Z3029 91) 121) 124)
  have u60 := (R u124 Z3052 124)
  have u116 := (R (R u124 (R (R (R Z3100 u92 92) u122 122) u123 123) 124) u128 128)
  have u108 := (R (R u124 (R (R (R Z3101 u92 92) u122 122) u123 123) 124) u128 128)
  have u61 := (R u57 (R u53 (R u45 Z3122 45) 53) 57)
  have u100 := (R u116 (R u108 (R u68 Z1864 68) 108) 116)
  have u44 := (R u108 Z2242 108)
  have u107 := (R u124 (R u108 (R u106 Z2271 106) 108) 124)
  have u112 := (R u124 (R u108 (R u106 Z2280 106) 108) 124)
  have u76 := (R u124 (R u108 (R u106 Z2284 106) 108) 124)
  have u52 := (R u116 Z2666 116)
  have good : Claims4 f s14795 := ⟨⟨⟨⟨⟨⟨(R u1 Z15 1),(R Z7185 u47 47),(R u1 Z15 1),(R u1 Z15 1)⟩,Z1479,Z3355,(R Z4897 u78 78)⟩,⟨⟨Z334,(R (R (R Z7767 u47 47) u64 64) u128 128),Z334,Z334⟩,Z1984,Z3786,Z5223⟩,⟨Z706,Z2639,(R Z4218 u107 107),(R Z5567 u112 112)⟩,⟨Z1098,(R u117 Z2843 117),(R (R Z4756 u78 78) u86 86),Z6234⟩⟩,⟨⟨⟨(R u4 (R u1 Z39 1) 4),(R (R Z7361 u64 64) u128 128),(R u4 (R u1 Z39 1) 4),(R u4 (R u1 Z39 1) 4)⟩,Z1519,Z3469,(R Z5076 u86 86)⟩,⟨(R u68 Z378 68),Z2059,Z3843,Z5309⟩,⟨(R Z754 u95 95),(R u53 Z2732 53),Z4376,Z5657⟩,⟨Z1186,(R u57 Z2917 57),(R Z4779 u78 78),(R (R (R Z6708 u47 47) u64 64) u128 128)⟩⟩,⟨⟨⟨(R u68 Z164 68),(R (R Z7511 u64 64) u128 128),(R u68 Z164 68),(R u68 Z164 68)⟩,(R (R u96 (R Z1658 u92 92) 96) u128 128),Z3594,(R Z5127 u86 86)⟩,⟨(R (R Z487 u76 76) u78 78),(R u106 Z2180 106),Z3884,Z5371⟩,⟨(R Z911 u86 86),(R u117 Z2751 117),(R Z4602 u107 107),(R Z5724 u107 107)⟩,⟨(R u121 Z1279 121),(R (R Z2972 u42 42) u60 60),(R (R Z4817 u78 78) u107 107),(R (R Z6853 u47 47) u95 95)⟩⟩,⟨⟨⟨Z248,(R (R Z7666 u64 64) u128 128),Z248,Z248⟩,Z1871,Z3738,(R (R Z5174 u86 86) u112 112)⟩,⟨Z639,(R (R (R (R Z2475 u44 44) u46 46) u47 47) u64 64),(R Z4122 u86 86),(R Z5525 u112 112)⟩,⟨(R u116 (R u68 Z1015 68) 116),(R u117 Z2784 117),Z4718,(R Z5848 u112 112)⟩,⟨(R (R (R (R u91 Z1389 91) u92 92) u95 95) u123 123),(R (R Z3207 u122 122) u128 128),(R Z4858 u78 78),(R (R Z7067 u64 64) u128 128)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R (R Z7256 u64 64) u128 128),(R u65 Z23 65),(R u65 Z23 65)⟩,(R Z1497 u95 95),Z3382,(R Z4905 u86 86)⟩,⟨⟨(R u4 Z345 4),(R (R (R (R Z7793 u46 46) u64 64) u95 95) u128 128),(R u4 Z345 4),(R u4 Z345 4)⟩,Z2021,Z3803,Z5234⟩,⟨Z716,(R u124 (R u116 Z2694 116) 124),Z4250,Z5572⟩,⟨Z1134,(R u117 Z2847 117),(R (R Z4762 u78 78) u86 86),(R (R Z6400 u64 64) u128 128)⟩⟩,⟨⟨⟨(R u68 (R u65 Z65 65) 68),(R (R (R Z7394 u46 46) u64 64) u128 128),(R u68 (R u65 Z65 65) 68),(R u68 (R u65 Z65 65) 68)⟩,(R u96 Z1539 96),Z3527,(R Z5082 u86 86)⟩,⟨(R u1 Z398 1),(R (R Z2081 u100 100) u112 112),Z3868,(R Z5333 u112 112)⟩,⟨Z758,(R u117 Z2738 117),(R Z4478 u107 107),(R Z5674 u107 107)⟩,⟨(R u96 Z1217 96),(R u57 Z2926 57),(R Z4785 u78 78),(R (R Z6747 u64 64) u128 128)⟩⟩,⟨⟨⟨(R u1 Z176 1),(R (R Z7536 u47 47) u95 95),(R u1 Z176 1),(R u1 Z176 1)⟩,Z1712,Z3620,(R Z5133 u86 86)⟩,⟨(R (R Z541 u76 76) u107 107),(R Z2215 u47 47),(R Z3982 u78 78),(R Z5388 u107 107)⟩,⟨(R u91 Z948 91),(R u53 Z2755 53),(R Z4616 u107 107),(R (R Z5798 u107 107) u112 112)⟩,⟨Z1302,(R u121 (R u117 Z3136 117) 121),(R Z4822 u78 78),(R (R (R Z6882 u47 47) u64 64) u128 128)⟩⟩,⟨⟨⟨(R Z277 u86 86),(R (R (R Z7686 u47 47) u64 64) u128 128),(R Z277 u86 86),(R Z277 u86 86)⟩,Z1924,Z3758,(R Z5179 u86 86)⟩,⟨(R (R Z650 u78 78) u109 109),(R u57 (R u53 Z2518 53) 57),(R Z4144 u86 86),Z5530⟩,⟨(R u53 Z1038 53),(R u53 Z2807 53),(R Z4735 u78 78),Z5862⟩,⟨(R (R (R u91 Z1393 91) u95 95) u123 123),(R (R Z3233 u61 61) u64 64),(R (R Z4872 u78 78) u107 107),Z7087⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),(R Z7303 u46 46),(R u65 Z29 65),(R u65 Z29 65)⟩,Z1505,Z3412,(R Z4972 u112 112)⟩,⟨⟨(R u68 Z361 68),(R (R Z7822 u64 64) u128 128),(R u68 Z361 68),(R u68 Z361 68)⟩,Z2029,Z3823,Z5263⟩,⟨Z732,(R u124 (R u116 Z2710 116) 124),(R Z4278 u107 107),Z5577⟩,⟨Z1152,(R Z2882 u52 52),(R (R Z4767 u78 78) u86 86),(R (R Z6590 u47 47) u95 95)⟩⟩,⟨⟨⟨(R u68 (R u65 Z116 65) 68),(R (R Z7433 u64 64) u128 128),(R u68 (R u65 Z116 65) 68),(R u68 (R u65 Z116 65) 68)⟩,Z1569,Z3540,(R Z5103 u86 86)⟩,⟨(R u65 Z422 65),(R u121 (R u106 Z2119 106) 121),Z3876,(R Z5354 u107 107)⟩,⟨(R (R (R Z806 u76 76) u78 78) u112 112),(R u117 Z2742 117),Z4506,(R Z5692 u112 112)⟩,⟨Z1235,(R u121 Z2941 121),(R (R Z4792 u78 78) u112 112),(R (R Z6792 u64 64) u128 128)⟩⟩,⟨⟨⟨(R u65 Z206 65),(R Z7554 u47 47),(R u65 Z206 65),(R u65 Z206 65)⟩,Z1765,Z3683,(R Z5142 u86 86)⟩,⟨(R u4 Z557 4),(R (R (R u45 Z2320 45) u46 46) u61 61),(R Z3994 u78 78),(R Z5402 u112 112)⟩,⟨Z966,(R u53 Z2759 53),Z4674,(R Z5805 u107 107)⟩,⟨Z1320,(R (R (R Z3179 u46 46) u61 61) u64 64),(R (R Z4842 u78 78) u112 112),(R Z6979 u47 47)⟩⟩,⟨⟨⟨Z301,(R (R Z7720 u47 47) u92 92),Z301,Z301⟩,Z1965,Z3763,(R Z5186 u86 86)⟩,⟨Z657,(R u121 (R u117 Z2551 117) 121),(R Z4168 u86 86),Z5540⟩,⟨(R u117 Z1067 117),(R u53 Z2817 53),(R Z4745 u78 78),Z5958⟩,⟨(R (R Z1420 u32 32) u60 60),(R (R (R Z3259 u95 95) u123 123) u128 128),(R (R Z4885 u78 78) u112 112),(R (R (R Z7127 u64 64) u92 92) u128 128)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z34 65),(R (R Z7319 u64 64) u128 128),(R u65 Z34 65),(R u65 Z34 65)⟩,Z1509,Z3422,(R Z5061 u86 86)⟩,⟨(R u68 Z371 68),Z2041,Z3830,(R Z5294 u112 112)⟩,⟨Z738,(R u53 Z2725 53),Z4298,Z5583⟩,⟨(R Z1179 u95 95),(R u116 Z2904 116),(R Z4773 u78 78),(R (R Z6692 u46 46) u47 47)⟩⟩,⟨⟨⟨(R u4 Z157 4),(R (R Z7458 u47 47) u95 95),(R u4 Z157 4),(R u4 Z157 4)⟩,(R (R u96 (R (R Z1654 u92 92) u95 95) 96) u128 128),Z3585,(R Z5110 u86 86)⟩,⟨(R u65 Z431 65),(R u106 Z2169 106),Z3880,(R Z5364 u107 107)⟩,⟨Z864,(R u117 Z2747 117),Z4546,Z5703⟩,⟨(R u121 Z1270 121),(R (R (R u121 Z2945 121) u122 122) u123 123),(R Z4797 u78 78),(R (R Z6828 u64 64) u128 128)⟩⟩,⟨⟨⟨(R u65 Z218 65),(R Z7575 u47 47),(R u65 Z218 65),(R u65 Z218 65)⟩,(R (R Z1815 u100 100) u107 107),Z3722,(R (R Z5161 u86 86) u107 107)⟩,⟨(R u45 Z603 45),Z2447,(R Z4030 u78 78),Z5414⟩,⟨(R u68 Z1002 68),(R u53 Z2763 53),Z4692,(R Z5812 u107 107)⟩,⟨(R (R Z1338 u92 92) u122 122),(R (R Z3183 u46 46) u61 61),(R (R Z4850 u78 78) u107 107),(R (R Z7026 u64 64) u128 128)⟩⟩,⟨⟨⟨Z316,(R (R Z7747 u64 64) u128 128),Z316,Z316⟩,Z1974,Z3780,Z5196⟩,⟨Z664,Z2605,(R Z4186 u86 86),(R Z5555 u107 107)⟩,⟨Z1088,(R u53 Z2822 53),(R Z4750 u78 78),(R (R Z6028 u64 64) u128 128)⟩,⟨(R Z1470 u61 61),Z3337,(R Z4892 u78 78),(R (R (R Z7144 u64 64) u95 95) u128 128)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z20 65),(R Z7212 u47 47),(R u65 Z20 65),(R u65 Z20 65)⟩,Z1481,Z3373,(R Z4899 u78 78)⟩,⟨⟨(R u4 Z335 4),(R (R Z7773 u47 47) u95 95),(R u4 Z335 4),(R u4 Z335 4)⟩,(R Z1998 u47 47),Z3787,(R Z5226 u107 107)⟩,⟨Z708,(R u116 Z2646 116),Z4230,(R Z5568 u112 112)⟩,⟨Z1100,(R u117 Z2844 117),(R (R Z4757 u78 78) u86 86),(R Z6278 u46 46)⟩⟩,⟨⟨⟨(R u68 (R u65 Z62 65) 68),(R (R Z7367 u47 47) u95 95),(R u68 (R u65 Z62 65) 68),(R u68 (R u65 Z62 65) 68)⟩,Z1520,Z3470,(R Z5077 u86 86)⟩,⟨(R u68 Z379 68),Z2060,Z3854,Z5312⟩,⟨(R Z755 u95 95),(R u53 Z2735 53),Z4398,Z5659⟩,⟨Z1195,(R u57 Z2918 57),(R Z4780 u78 78),(R (R Z6730 u64 64) u128 128)⟩⟩,⟨⟨⟨(R u68 Z166 68),(R (R Z7519 u47 47) u92 92),(R u68 Z166 68),(R u68 Z166 68)⟩,(R u65 Z1689 65),Z3595,(R (R Z5129 u86 86) u107 107)⟩,⟨Z493,(R (R u106 Z2187 106) u122 122),Z3885,Z5372⟩,⟨(R Z913 u86 86),(R u117 Z2752 117),(R Z4606 u107 107),Z5739⟩,⟨Z1288,(R u57 Z3010 57),(R (R Z4819 u78 78) u112 112),(R (R (R Z6855 u64 64) u95 95) u128 128)⟩⟩,⟨⟨⟨Z249,(R (R Z7672 u64 64) u128 128),Z249,Z249⟩,(R u53 (R u45 Z1879 45) 53),Z3739,(R (R Z5176 u86 86) u112 112)⟩,⟨(R (R Z647 u78 78) u109 109),(R (R (R (R Z2477 u44 44) u46 46) u47 47) u64 64),(R Z4126 u86 86),Z5526⟩,⟨Z1023,(R u117 Z2785 117),Z4730,(R Z5849 u112 112)⟩,⟨(R (R (R (R u91 Z1390 91) u92 92) u95 95) u123 123),(R Z3208 u128 128),(R (R (R Z4869 u78 78) u107 107) u112 112),(R Z7078 u46 46)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R (R Z7262 u47 47) u95 95),(R u65 Z24 65),(R u65 Z24 65)⟩,Z1498,Z3384,(R Z4915 u86 86)⟩,⟨⟨(R u4 Z346 4),(R (R (R (R Z7795 u47 47) u64 64) u95 95) u128 128),(R u4 Z346 4),(R u4 Z346 4)⟩,Z2023,Z3806,Z5247⟩,⟨Z717,(R u124 (R u116 Z2697 116) 124),Z4258,Z5573⟩,⟨Z1137,(R u117 Z2848 117),(R (R Z4763 u78 78) u86 86),(R (R Z6489 u64 64) u128 128)⟩⟩,⟨⟨⟨(R u4 (R u1 Z89 1) 4),(R (R (R Z7396 u47 47) u64 64) u128 128),(R u4 (R u1 Z89 1) 4),(R u4 (R u1 Z89 1) 4)⟩,(R (R Z1551 u78 78) u86 86),Z3530,(R Z5084 u86 86)⟩,⟨(R u65 Z415 65),(R (R Z2082 u100 100) u112 112),Z3873,Z5336⟩,⟨Z762,(R u117 Z2739 117),Z4490,(R Z5676 u107 107)⟩,⟨(R u96 Z1226 96),(R u57 Z2928 57),(R Z4787 u78 78),(R Z6775 u46 46)⟩⟩,⟨⟨⟨(R u1 Z180 1),(R (R (R Z7538 u64 64) u95 95) u128 128),(R u1 Z180 1),(R u1 Z180 1)⟩,Z1724,Z3671,(R Z5134 u86 86)⟩,⟨(R u4 Z548 4),(R (R (R (R u45 Z2316 45) u46 46) u47 47) u61 61),(R Z3984 u78 78),(R Z5389 u107 107)⟩,⟨Z956,(R u53 Z2756 53),(R Z4618 u107 107),(R (R Z5800 u107 107) u112 112)⟩,⟨Z1305,(R u121 (R u117 Z3142 117) 121),(R Z4824 u78 78),(R Z6929 u47 47)⟩⟩,⟨⟨⟨(R (R Z279 u78 78) u86 86),(R (R (R Z7696 u64 64) u92 92) u128 128),(R (R Z279 u78 78) u86 86),(R (R Z279 u78 78) u86 86)⟩,Z1931,Z3759,(R Z5181 u86 86)⟩,⟨Z653,(R u121 (R u117 Z2538 117) 121),(R Z4146 u86 86),Z5531⟩,⟨(R u117 Z1062 117),(R u53 Z2808 53),(R Z4737 u78 78),Z5864⟩,⟨(R (R Z1415 u27 27) u32 32),(R (R (R Z3234 u47 47) u61 61) u64 64),(R (R Z4874 u78 78) u107 107),(R Z7092 u47 47)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),(R Z7304 u47 47),(R u65 Z30 65),(R u65 Z30 65)⟩,Z1506,Z3413,Z4974⟩,⟨⟨(R u68 Z365 68),(R (R Z7837 u46 46) u47 47),(R u68 Z365 68),(R u68 Z365 68)⟩,Z2030,Z3826,(R Z5280 u107 107)⟩,⟨Z733,(R u116 (R Z2715 u100 100) 116),(R Z4286 u112 112),Z5579⟩,⟨(R Z1176 u95 95),(R Z2883 u64 64),(R Z4768 u78 78),(R (R Z6626 u64 64) u128 128)⟩⟩,⟨⟨⟨(R u68 (R u65 Z117 65) 68),(R (R Z7441 u47 47) u92 92),(R u68 (R u65 Z117 65) 68),(R u68 (R u65 Z117 65) 68)⟩,Z1573,Z3568,(R (R Z5106 u86 86) u107 107)⟩,⟨(R u65 Z424 65),(R u108 (R u106 Z2163 106) 108),Z3877,Z5359⟩,⟨(R u65 Z840 65),(R u117 Z2743 117),Z4510,Z5694⟩,⟨(R u57 Z1242 57),(R u121 Z2942 121),(R Z4793 u78 78),Z6796⟩⟩,⟨⟨⟨(R u65 Z207 65),(R (R Z7561 u46 46) u47 47),(R u65 Z207 65),(R u65 Z207 65)⟩,Z1782,Z3684,(R Z5144 u86 86)⟩,⟨(R u4 Z560 4),(R (R (R u45 Z2321 45) u47 47) u61 61),(R (R Z4014 u78 78) u107 107),Z5407⟩,⟨(R u4 Z984 4),(R u53 Z2760 53),Z4678,(R Z5806 u107 107)⟩,⟨Z1322,(R (R Z3180 u61 61) u64 64),(R Z4843 u78 78),(R (R Z6981 u64 64) u128 128)⟩⟩,⟨⟨⟨Z302,(R (R (R Z7727 u46 46) u47 47) u92 92),Z302,Z302⟩,Z1971,Z3775,(R Z5188 u86 86)⟩,⟨Z658,Z2560,(R Z4170 u86 86),Z5541⟩,⟨(R u117 Z1069 117),(R u53 Z2818 53),(R Z4746 u78 78),Z5966⟩,⟨Z1447,(R (R (R Z3260 u95 95) u123 123) u128 128),(R (R Z4887 u78 78) u112 112),(R Z7133 u46 46)⟩⟩⟩,⟨⟨⟨⟨(R u4 (R u1 Z36 1) 4),(R (R Z7342 u64 64) u128 128),(R u4 (R u1 Z36 1) 4),(R u4 (R u1 Z36 1) 4)⟩,Z1510,Z3424,(R (R Z5064 u86 86) u107 107)⟩,⟨(R u68 Z372 68),Z2044,Z3835,(R Z5297 u112 112)⟩,⟨Z744,(R u53 Z2728 53),Z4306,Z5586⟩,⟨(R Z1180 u95 95),(R Z2909 u128 128),(R (R Z4775 u78 78) u107 107),(R (R (R Z6698 u46 46) u64 64) u128 128)⟩⟩,⟨⟨⟨(R u4 Z158 4),(R (R Z7483 u46 46) u47 47),(R u4 Z158 4),(R u4 Z158 4)⟩,(R (R u96 (R (R Z1655 u92 92) u95 95) 96) u128 128),Z3586,(R Z5111 u86 86)⟩,⟨Z461,(R u108 (R u106 Z2173 106) 108),Z3881,Z5367⟩,⟨Z882,(R u117 Z2748 117),Z4550,Z5704⟩,⟨(R u121 (R u91 Z1274 91) 121),(R u57 Z2951 57),(R Z4798 u78 78),(R (R Z6836 u47 47) u92 92)⟩⟩,⟨⟨⟨(R u65 Z219 65),(R (R (R Z7642 u64 64) u92 92) u128 128),(R u65 Z219 65),(R u65 Z219 65)⟩,(R (R Z1816 u100 100) u107 107),Z3733,(R (R Z5163 u86 86) u107 107)⟩,⟨(R u45 Z609 45),(R (R (R Z2448 u107 107) u109 109) u112 112),(R Z4042 u78 78),Z5417⟩,⟨(R u116 (R u68 Z1006 68) 116),(R u117 Z2780 117),Z4694,(R Z5813 u107 107)⟩,⟨(R Z1339 u122 122),Z3204,(R Z4853 u78 78),(R (R (R Z7035 u47 47) u64 64) u128 128)⟩⟩,⟨⟨⟨Z327,(R (R Z7758 u64 64) u128 128),Z327,Z327⟩,Z1975,Z3782,Z5202⟩,⟨Z666,(R Z2611 u122 122),Z4190,(R Z5557 u107 107)⟩,⟨Z1090,(R u117 Z2834 117),(R (R Z4751 u78 78) u86 86),(R (R Z6098 u64 64) u128 128)⟩,⟨(R Z1471 u61 61),Z3341,(R Z4893 u78 78),(R (R Z7167 u46 46) u47 47)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z21 65),(R Z7235 u47 47),(R u65 Z21 65),(R u65 Z21 65)⟩,(R Z1495 u95 95),Z3375,(R Z4900 u78 78)⟩,⟨⟨(R u4 Z339 4),(R Z7776 u95 95),(R u4 Z339 4),(R u4 Z339 4)⟩,(R Z2001 u47 47),Z3789,Z5230⟩,⟨Z710,(R u116 Z2649 116),Z4238,(R Z5570 u112 112)⟩,⟨Z1101,(R u117 Z2845 117),(R (R (R Z4759 u78 78) u86 86) u107 107),(R Z6334 u46 46)⟩⟩,⟨⟨⟨(R u68 (R u65 Z63 65) 68),(R Z7374 u47 47),(R u68 (R u65 Z63 65) 68),(R u68 (R u65 Z63 65) 68)⟩,(R u96 Z1527 96),Z3471,(R (R Z5079 u86 86) u107 107)⟩,⟨(R u1 Z389 1),Z2066,Z3861,Z5328⟩,⟨(R Z756 u95 95),(R (R u53 Z2736 53) u61 61),Z4406,Z5662⟩,⟨(R u96 Z1213 96),(R u57 Z2921 57),(R Z4782 u78 78),(R Z6744 u46 46)⟩⟩,⟨⟨⟨(R u68 Z169 68),(R (R (R Z7521 u64 64) u92 92) u128 128),(R u68 Z169 68),(R u68 Z169 68)⟩,(R u65 Z1692 65),Z3596,(R (R Z5131 u86 86) u112 112)⟩,⟨(R Z514 u27 27),(R (R Z2210 u44 44) u47 47),Z3886,(R Z5385 u107 107)⟩,⟨(R Z916 u86 86),Z2753,(R Z4608 u107 107),Z5746⟩,⟨Z1299,(R u57 Z3011 57),(R Z4820 u78 78),(R (R Z6878 u46 46) u47 47)⟩⟩,⟨⟨⟨Z250,(R (R Z7677 u64 64) u128 128),Z250,Z250⟩,(R u53 (R u45 Z1885 45) 53),Z3741,(R (R Z5177 u86 86) u112 112)⟩,⟨(R (R Z648 u78 78) u109 109),(R (R (R Z2478 u46 46) u47 47) u64 64),(R Z4134 u86 86),Z5527⟩,⟨(R u53 Z1027 53),(R u117 Z2787 117),(R (R Z4733 u78 78) u86 86),(R Z5852 u112 112)⟩,⟨(R (R (R u91 Z1391 91) u92 92) u123 123),Z3211,(R (R Z4870 u78 78) u107 107),(R Z7079 u47 47)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R Z7269 u47 47),(R u65 Z27 65),(R u65 Z27 65)⟩,(R Z1499 u95 95),Z3385,Z4948⟩,⟨⟨(R u4 Z347 4),(R (R Z7812 u46 46) u47 47),(R u4 Z347 4),(R u4 Z347 4)⟩,Z2024,Z3808,(R Z5249 u107 107)⟩,⟨Z719,(R u124 (R u116 Z2703 116) 124),Z4266,Z5575⟩,⟨Z1146,(R (R Z2880 u52 52) u64 64),(R (R Z4764 u78 78) u86 86),(R (R Z6492 u64 64) u128 128)⟩⟩,⟨⟨⟨(R u4 (R u1 Z90 1) 4),(R Z7408 u47 47),(R u4 (R u1 Z90 1) 4),(R u4 (R u1 Z90 1) 4)⟩,Z1567,Z3531,(R Z5086 u86 86)⟩,⟨(R u65 Z418 65),(R u57 (R u45 Z2095 45) 57),Z3874,Z5338⟩,⟨(R Z779 u32 32),(R u117 Z2740 117),Z4494,(R Z5678 u107 107)⟩,⟨(R u96 Z1228 96),(R (R u57 Z2929 57) u61 61),(R Z4788 u78 78),(R (R Z6778 u64 64) u128 128)⟩⟩,⟨⟨⟨(R u1 Z186 1),(R (R Z7545 u64 64) u128 128),(R u1 Z186 1),(R u1 Z186 1)⟩,(R u106 Z1755 106),Z3675,(R Z5136 u86 86)⟩,⟨(R u4 Z551 4),(R (R (R (R u45 Z2318 45) u46 46) u47 47) u61 61),(R Z3986 u78 78),(R Z5397 u112 112)⟩,⟨(R u91 Z958 91),(R u53 Z2757 53),(R Z4670 u112 112),(R (R Z5801 u107 107) u112 112)⟩,⟨Z1310,(R u121 (R u117 Z3149 117) 121),(R Z4825 u78 78),(R Z6956 u47 47)⟩⟩,⟨⟨⟨(R (R Z280 u78 78) u86 86),(R (R (R Z7702 u47 47) u92 92) u95 95),(R (R Z280 u78 78) u86 86),(R (R Z280 u78 78) u86 86)⟩,Z1937,Z3761,(R Z5182 u86 86)⟩,⟨Z654,(R u121 (R u117 Z2544 117) 121),(R (R Z4154 u86 86) u107 107),(R Z5533 u107 107)⟩,⟨(R u117 Z1064 117),(R u53 Z2809 53),(R Z4740 u78 78),Z5865⟩,⟨(R (R Z1418 u27 27) u60 60),(R (R (R Z3235 u47 47) u61 61) u64 64),(R (R Z4875 u78 78) u107 107),(R (R Z7094 u64 64) u128 128)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),(R (R Z7306 u64 64) u128 128),(R u65 Z31 65),(R u65 Z31 65)⟩,Z1507,Z3417,Z4978⟩,⟨⟨(R u68 Z366 68),(R (R (R Z7839 u46 46) u64 64) u128 128),(R u68 Z366 68),(R u68 Z366 68)⟩,Z2032,Z3827,(R Z5283 u107 107)⟩,⟨Z735,(R u53 Z2721 53),Z4290,Z5580⟩,⟨(R Z1177 u95 95),Z2895,(R Z4770 u78 78),(R (R Z6628 u64 64) u128 128)⟩⟩,⟨⟨⟨(R u68 (R u65 Z118 65) 68),(R Z7449 u46 46),(R u68 (R u65 Z118 65) 68),(R u68 (R u65 Z118 65) 68)⟩,(R (R Z1574 u27 27) u32 32),Z3582,(R (R Z5108 u86 86) u112 112)⟩,⟨(R u65 Z427 65),(R u108 (R u106 Z2164 106) 108),Z3878,Z5361⟩,⟨(R u65 Z843 65),(R u117 Z2744 117),Z4534,Z5697⟩,⟨(R u121 (R u91 Z1265 91) 121),(R u121 Z2943 121),(R Z4794 u78 78),(R Z6803 u47 47)⟩⟩,⟨⟨⟨(R u65 Z208 65),(R (R (R Z7563 u46 46) u64 64) u128 128),(R u65 Z208 65),(R u65 Z208 65)⟩,Z1803,Z3719,(R (R (R Z5158 u86 86) u107 107) u112 112)⟩,⟨Z599,(R u106 Z2391 106),(R (R Z4024 u78 78) u112 112),Z5408⟩,⟨(R u4 Z987 4),(R u53 Z2761 53),Z4686,(R Z5807 u107 107)⟩,⟨(R (R Z1336 u92 92) u122 122),(R (R (R Z3181 u46 46) u61 61) u64 64),(R Z4845 u78 78),(R (R Z7000 u64 64) u128 128)⟩⟩,⟨⟨⟨Z303,(R (R (R (R Z7731 u47 47) u64 64) u92 92) u128 128),Z303,Z303⟩,Z1972,Z3776,(R Z5189 u86 86)⟩,⟨Z660,(R Z2582 u52 52),(R Z4174 u86 86),(R (R Z5552 u107 107) u112 112)⟩,⟨(R Z1070 u86 86),(R u53 Z2820 53),(R Z4747 u78 78),Z5970⟩,⟨Z1450,(R (R Z3261 u95 95) u128 128),(R (R Z4888 u78 78) u112 112),(R (R Z7136 u64 64) u128 128)⟩⟩⟩,⟨⟨⟨⟨(R u4 (R u1 Z37 1) 4),(R (R Z7350 u47 47) u92 92),(R u4 (R u1 Z37 1) 4),(R u4 (R u1 Z37 1) 4)⟩,Z1517,Z3425,(R Z5072 u86 86)⟩,⟨(R u68 Z373 68),Z2045,Z3837,Z5303⟩,⟨Z746,(R u53 Z2729 53),Z4310,(R Z5654 u107 107)⟩,⟨(R Z1181 u95 95),(R u57 Z2914 57),(R (R Z4777 u78 78) u112 112),(R (R (R Z6700 u46 46) u64 64) u128 128)⟩⟩,⟨⟨⟨(R u68 Z159 68),(R (R (R Z7485 u46 46) u64 64) u128 128),(R u68 Z159 68),(R u68 Z159 68)⟩,(R (R u96 (R Z1656 u95 95) 96) u128 128),Z3589,(R Z5113 u86 86)⟩,⟨(R Z462 u42 42),(R u108 (R u106 Z2175 106) 108),Z3882,Z5368⟩,⟨Z888,(R u117 Z2749 117),(R (R Z4594 u107 107) u112 112),Z5707⟩,⟨(R u121 (R u91 Z1276 91) 121),(R u57 Z2953 57),(R Z4814 u78 78),(R Z6844 u46 46)⟩⟩,⟨⟨⟨Z225,(R (R Z7651 u64 64) u128 128),Z225,Z225⟩,(R u4 Z1825 4),Z3735,(R (R Z5164 u86 86) u107 107)⟩,⟨(R u45 Z615 45),(R (R (R Z2449 u107 107) u109 109) u112 112),(R Z4046 u78 78),Z5521⟩,⟨(R u68 Z1008 68),(R u117 Z2781 117),Z4702,(R Z5816 u107 107)⟩,⟨(R (R Z1340 u92 92) u122 122),(R (R Z3205 u122 122) u128 128),(R Z4855 u78 78),(R Z7064 u46 46)⟩⟩,⟨⟨⟨Z328,(R (R Z7763 u46 46) u47 47),Z328,Z328⟩,Z1976,Z3783,Z5206⟩,⟨Z669,(R Z2634 u52 52),Z4198,(R Z5558 u107 107)⟩,⟨Z1092,(R u117 Z2835 117),(R (R Z4752 u78 78) u86 86),Z6106⟩,⟨(R Z1472 u61 61),Z3351,(R Z4894 u78 78),(R (R (R Z7169 u46 46) u64 64) u128 128)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z22 65),(R (R Z7237 u64 64) u128 128),(R u65 Z22 65),(R u65 Z22 65)⟩,(R Z1496 u95 95),Z3376,(R Z4903 u78 78)⟩,⟨⟨(R u4 Z340 4),(R (R Z7784 u47 47) u95 95),(R u4 Z340 4),(R u4 Z340 4)⟩,Z2012,Z3801,Z5233⟩,⟨Z711,(R Z2665 u123 123),Z4246,(R Z5571 u112 112)⟩,⟨Z1132,(R u117 Z2846 117),(R (R (R Z4761 u78 78) u86 86) u112 112),(R (R Z6398 u64 64) u128 128)⟩⟩,⟨⟨⟨(R u68 (R u65 Z64 65) 68),(R (R Z7392 u46 46) u47 47),(R u68 (R u65 Z64 65) 68),(R u68 (R u65 Z64 65) 68)⟩,(R u96 Z1530 96),Z3489,(R (R Z5081 u86 86) u112 112)⟩,⟨(R u1 Z392 1),(R (R Z2077 u100 100) u112 112),Z3866,(R Z5331 u107 107)⟩,⟨(R Z757 u95 95),(R u117 Z2737 117),Z4414,(R (R Z5673 u107 107) u112 112)⟩,⟨(R u96 Z1216 96),(R u57 Z2922 57),(R Z4783 u78 78),(R Z6745 u47 47)⟩⟩,⟨⟨⟨(R (R (R u68 Z174 68) u76 76) u100 100),(R (R Z7530 u64 64) u128 128),(R (R (R u68 Z174 68) u76 76) u100 100),(R (R (R u68 Z174 68) u76 76) u100 100)⟩,(R u65 Z1700 65),Z3610,(R Z5132 u86 86)⟩,⟨(R u91 Z531 91),(R (R Z2212 u44 44) u47 47),(R (R Z3978 u78 78) u86 86),(R Z5386 u107 107)⟩,⟨Z917,(R u53 Z2754 53),(R Z4614 u107 107),(R (R Z5796 u107 107) u112 112)⟩,⟨Z1300,(R u57 Z3013 57),(R Z4821 u78 78),(R (R (R Z6880 u46 46) u64 64) u128 128)⟩⟩,⟨⟨⟨(R (R Z275 u78 78) u86 86),(R (R (R Z7684 u46 46) u64 64) u128 128),(R (R Z275 u78 78) u86 86),(R (R Z275 u78 78) u86 86)⟩,(R u117 Z1900 117),Z3756,(R Z5178 u86 86)⟩,⟨(R (R Z649 u78 78) u109 109),(R u57 (R u53 Z2512 53) 57),(R Z4142 u86 86),Z5528⟩,⟨(R u53 Z1032 53),Z2806,(R Z4734 u78 78),Z5859⟩,⟨(R (R (R (R u91 Z1392 91) u92 92) u95 95) u123 123),(R (R (R Z3232 u47 47) u61 61) u64 64),(R (R Z4871 u78 78) u107 107),(R (R Z7081 u64 64) u128 128)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R (R (R Z7291 u47 47) u64 64) u128 128),(R u65 Z28 65),(R u65 Z28 65)⟩,Z1500,Z3386,Z4951⟩,⟨⟨(R u4 Z352 4),(R (R (R Z7814 u46 46) u64 64) u128 128),(R u4 Z352 4),(R u4 Z352 4)⟩,Z2026,Z3809,Z5257⟩,⟨Z722,(R u124 (R u116 Z2707 116) 124),Z4270,Z5576⟩,⟨Z1151,(R (R Z2881 u52 52) u64 64),(R (R Z4766 u78 78) u86 86),(R (R Z6568 u64 64) u128 128)⟩⟩,⟨⟨⟨(R u68 (R u65 Z115 65) 68),(R (R Z7410 u64 64) u128 128),(R u68 (R u65 Z115 65) 68),(R u68 (R u65 Z115 65) 68)⟩,Z1568,Z3534,(R Z5087 u86 86)⟩,⟨(R u65 Z421 65),(R u121 (R u106 Z2117 106) 121),Z3875,Z5339⟩,⟨(R u96 Z792 96),(R u117 Z2741 117),Z4498,(R Z5679 u107 107)⟩,⟨(R Z1231 u86 86),(R u121 Z2940 121),(R (R Z4790 u78 78) u107 107),(R Z6789 u46 46)⟩⟩,⟨⟨⟨(R u65 Z202 65),(R Z7549 u47 47),(R u65 Z202 65),(R u65 Z202 65)⟩,(R Z1761 u100 100),Z3682,(R Z5137 u86 86)⟩,⟨(R u4 Z554 4),(R (R (R (R u45 Z2319 45) u46 46) u47 47) u61 61),(R Z3988 u78 78),(R Z5399 u112 112)⟩,⟨(R u91 Z961 91),(R u53 Z2758 53),(R Z4672 u112 112),(R Z5803 u107 107)⟩,⟨Z1313,Z3158,(R (R Z4840 u78 78) u107 107),(R Z6968 u47 47)⟩⟩,⟨⟨⟨Z281,(R (R (R (R Z7704 u64 64) u92 92) u95 95) u128 128),Z281,Z281⟩,(R Z1948 u46 46),Z3762,(R Z5183 u86 86)⟩,⟨Z655,(R u121 (R u117 Z2550 117) 121),(R Z4166 u86 86),Z5537⟩,⟨(R u117 Z1065 117),(R u53 Z2810 53),(R (R Z4744 u78 78) u112 112),Z5871⟩,⟨(R (R (R Z1419 u27 27) u32 32) u60 60),(R (R Z3237 u47 47) u61 61),(R (R Z4883 u78 78) u112 112),(R (R Z7117 u64 64) u128 128)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),(R Z7317 u47 47),(R u65 Z32 65),(R u65 Z32 65)⟩,Z1508,Z3418,(R Z5059 u86 86)⟩,⟨⟨(R u68 Z367 68),(R (R (R (R Z7850 u46 46) u47 47) u64 64) u128 128),(R u68 Z367 68),(R u68 Z367 68)⟩,Z2038,Z3829,(R Z5284 u107 107)⟩,⟨Z736,(R u53 Z2724 53),Z4294,Z5582⟩,⟨Z1178,Z2901,(R Z4772 u78 78),(R (R Z6672 u64 64) u128 128)⟩⟩,⟨⟨⟨(R u4 Z156 4),(R (R Z7452 u64 64) u128 128),(R u4 Z156 4),(R u4 Z156 4)⟩,(R u96 Z1646 96),Z3583,(R Z5109 u86 86)⟩,⟨(R u65 Z428 65),(R u108 (R u106 Z2166 106) 108),Z3879,Z5362⟩,⟨(R u65 Z845 65),(R u117 Z2745 117),Z4536,Z5698⟩,⟨(R u121 Z1268 121),(R u121 Z2944 121),(R Z4795 u78 78),(R (R Z6805 u64 64) u128 128)⟩⟩,⟨⟨⟨(R u65 Z212 65),(R (R (R Z7565 u47 47) u64 64) u128 128),(R u65 Z212 65),(R u65 Z212 65)⟩,(R (R Z1813 u100 100) u107 107),Z3721,(R (R Z5159 u86 86) u107 107)⟩,⟨Z602,(R (R (R Z2398 u78 78) u109 109) u112 112),(R Z4026 u78 78),Z5413⟩,⟨(R u68 Z999 68),(R u53 Z2762 53),Z4690,(R Z5809 u107 107)⟩,⟨(R (R Z1337 u92 92) u122 122),(R (R (R Z3182 u46 46) u61 61) u64 64),(R Z4848 u78 78),(R (R Z7006 u47 47) u95 95)⟩⟩,⟨⟨⟨Z306,(R (R (R Z7740 u64 64) u95 95) u128 128),Z306,Z306⟩,Z1973,Z3778,(R Z5192 u86 86)⟩,⟨Z663,(R u116 Z2602 116),(R Z4182 u86 86),(R Z5554 u107 107)⟩,⟨Z1087,(R u53 Z2821 53),(R Z4749 u78 78),(R Z6014 u46 46)⟩,⟨(R Z1469 u61 61),Z3331,(R Z4890 u78 78),(R (R Z7142 u47 47) u95 95)⟩⟩⟩,⟨⟨⟨⟨(R u4 (R u1 Z38 1) 4),(R Z7358 u46 46),(R u4 (R u1 Z38 1) 4),(R u4 (R u1 Z38 1) 4)⟩,Z1518,Z3427,(R Z5074 u86 86)⟩,⟨(R u68 Z377 68),Z2050,Z3840,Z5308⟩,⟨(R Z752 u95 95),(R u53 Z2731 53),Z4374,(R Z5656 u112 112)⟩,⟨Z1182,(R u57 Z2916 57),(R Z4778 u78 78),(R (R (R Z6706 u47 47) u64 64) u128 128)⟩⟩,⟨⟨⟨(R u68 Z160 68),(R (R (R Z7487 u47 47) u64 64) u128 128),(R u68 Z160 68),(R u68 Z160 68)⟩,(R (R u96 (R (R Z1657 u92 92) u95 95) 96) u128 128),Z3591,(R Z5114 u86 86)⟩,⟨(R Z464 u42 42),(R u108 (R u106 Z2177 106) 108),Z3883,Z5369⟩,⟨Z899,(R u117 Z2750 117),(R Z4598 u107 107),(R Z5723 u107 107)⟩,⟨(R u121 (R u91 Z1277 91) 121),(R u57 Z2955 57),(R Z4815 u78 78),(R (R Z6847 u64 64) u128 128)⟩⟩,⟨⟨⟨Z228,(R (R (R Z7659 u64 64) u95 95) u128 128),Z228,Z228⟩,(R u4 Z1831 4),Z3737,(R (R Z5172 u86 86) u112 112)⟩,⟨Z637,(R (R (R Z2450 u107 107) u109 109) u112 112),Z4058,(R Z5523 u107 107)⟩,⟨(R u116 (R u68 Z1012 68) 116),(R u117 Z2782 117),Z4714,(R Z5842 u112 112)⟩,⟨(R u91 Z1381 91),(R (R Z3206 u122 122) u128 128),(R Z4857 u78 78),(R Z7065 u47 47)⟩⟩,⟨⟨⟨Z329,(R (R (R Z7765 u46 46) u64 64) u128 128),Z329,Z329⟩,Z1977,Z3784,Z5207⟩,⟨Z705,(R Z2635 u52 52),Z4206,(R Z5566 u112 112)⟩,⟨Z1093,(R u117 Z2836 117),(R (R Z4754 u78 78) u86 86),Z6110⟩,⟨(R Z1473 u61 61),Z3353,(R Z4896 u78 78),(R (R (R Z7171 u47 47) u64 64) u128 128)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p14795 ok14795)
