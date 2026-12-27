import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H1_R1_H1_R1_H4_R1_H1_R1_H1_R1_H3_R1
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
private def s25453 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 131951999639664) (lf 90117) (lf 90117)) (node (lf 26941189349391) (lf 918828887621337132) (lf 26941189349391) (lf 26941189349391)) (node (lf 7583965257) (lf 8117360107336654782484) (lf 7583965257) (lf 7583965257)) (lf 16980549861)) (node (node (lf 11476770955) (lf 131950321729620) (lf 11476770955) (lf 11476770955)) (node (lf 9002857884217955877012) (lf 1135009369000935482) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 1810525) (lf 8560118009296671146032) (lf 1810525) (lf 1810525)) (lf 17249059068)) (node (node (lf 118208171548823) (lf 126455514972206) (lf 118208171548823) (lf 118208171548823)) (node (lf 140200551866527) (lf 9372026979807314968678) (lf 140200551866527) (lf 140200551866527)) (node (lf 108807751488355205353373736) (lf 1153040264614051902) (lf 108807751488355205353373736) (lf 108807751488355205353373736)) (lf 3440955)) (node (node (lf 1035923583015338118) (lf 138554572243056) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 15638143177) (lf 17181728956) (lf 15638143177) (lf 15638143177)) (lf 7449731119) (lf 3408249))) (node (node (node (lf 1335435) (lf 837765197128482862) (lf 1335435) (lf 1335435)) (node (lf 8781442908838841073806) (lf 1080958476622889004) (lf 8781442908838841073806) (lf 8781442908838841073806)) (node (lf 14430134467) (lf 1153018271696814102) (lf 14430134467) (lf 14430134467)) (lf 17114783959)) (node (node (lf 7527046280383705464964) (lf 125353252028516) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 8120639541) (lf 9371873843126332932172) (lf 8120639541) (lf 8120639541)) (node (lf 761945) (lf 990888681353740336) (lf 761945) (lf 761945)) (lf 3244301)) (node (node (lf 102815008776339) (lf 112162668904506) (lf 102815008776339) (lf 102815008776339)) (node (lf 8338874188302428700867) (lf 1022435872601735188) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 892971) (lf 972891875030270032) (lf 892971) (lf 892971)) (lf 3260743)) (node (node (lf 11879653541) (lf 1080966175754420282) (lf 11879653541) (lf 11879653541)) (node (lf 51132727140365) (lf 140751447810128) (lf 51132727140365) (lf 51132727140365)) (lf 13577312605488242360368) (lf 3408255))) (node (node (node (lf 188423) (lf 98964972666932) (lf 188423) (lf 188423)) (node (lf 1080961229026328720) (lf 1026916379263664174) (lf 1080961229026328720) (lf 1080961229026328720)) (node (lf 52232775720983) (lf 6789149506826970382372) (lf 52232775720983) (lf 52232775720983)) (lf 1711436586065690716)) (node (node (lf 9731956877) (lf 11678236718) (lf 9731956877) (lf 9731956877)) (node (lf 103916399583387) (lf 1035941172046774350) (lf 103916399583387) (lf 103916399583387)) (node (lf 128108474179749) (lf 8117450199120411656248) (lf 128108474179749) (lf 128108474179749)) (lf 3277079)) (node (node (lf 1335331) (lf 139651667968076) (lf 1335331) (lf 1335331)) (node (lf 98530627489893313900199942) (lf 1044959919126413348) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (lf 1071986468854513834) (lf 3473761)) (node (node (lf 11745452195) (lf 117658348077140) (lf 11745452195) (lf 11745452195)) (node (lf 8707854109071898132676) (lf 1153018271025725452) (lf 8707854109071898132676) (lf 8707854109071898132676)) (lf 974965) (lf 12482723847))) (node (node (node (lf 1384581) (lf 1144016568860000314) (lf 1384581) (lf 1384581)) (node (lf 31339638464533) (lf 8855401024664405458996) (lf 31339638464533) (lf 31339638464533)) (node (lf 8120901719) (lf 1153018272770555942) (lf 8120901719) (lf 8120901719)) (lf 2089087)) (node (node (lf 12013723795) (lf 113261241024556) (lf 12013723795) (lf 12013723795)) (node (lf 138551150198956) (lf 1135033558256894036) (lf 138551150198956) (lf 138551150198956)) (node (lf 9076870068535266394310) (lf 140750240579646) (lf 9076870068535266394310) (lf 9076870068535266394310)) (lf 3408175)) (node (node (lf 125906229436579) (lf 125358687682646) (lf 125906229436579) (lf 125906229436579)) (node (lf 7047028807) (lf 124807187726392) (lf 7047028807) (lf 7047028807)) (lf 16980484325) (lf 3391851)) (node (node (lf 103915460059277) (lf 1144040759793533030) (lf 103915460059277) (lf 103915460059277)) (node (lf 131405666967751) (lf 1153002877996924942) (lf 131405666967751) (lf 131405666967751)) (lf 2023603) (lf 16107217008)))) (node (node (node (node (lf 155659) (lf 810742499852582956) (lf 155659) (lf 155659)) (node (lf 91277957943850287122169870) (lf 8855364991469339918380) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 132505178595529) (lf 7231952420594004721684) (lf 132505178595529) (lf 132505178595529)) (lf 2023543)) (node (node (lf 13624270987) (lf 138547525812308) (lf 13624270987) (lf 13624270987)) (node (lf 3825524759) (lf 963872582892437562) (lf 3825524759) (lf 3825524759)) (node (lf 68725718556749) (lf 972880885416919088) (lf 68725718556749) (lf 68725718556749)) (lf 3416479)) (node (node (lf 963853893275631750) (lf 139649654702126) (lf 963853893275631750) (lf 963853893275631750)) (node (lf 139650796044446) (lf 1022424876948422668) (lf 139650796044446) (lf 139650796044446)) (node (lf 132506789388489) (lf 1153035866970128452) (lf 132506789388489) (lf 132506789388489)) (lf 3375425)) (node (node (lf 3825541159) (lf 139654889193596) (lf 3825541159) (lf 3825541159)) (node (lf 13758980291) (lf 1022435875822960708) (lf 13758980291) (lf 13758980291)) (lf 16175194287) (lf 3539321))) (node (node (node (lf 1597603) (lf 95666437783598) (lf 1597603) (lf 1597603)) (node (lf 1450033) (lf 7896044228741662457902) (lf 1450033) (lf 1450033)) (node (lf 48933972369477) (lf 140750106050582) (lf 48933972369477) (lf 48933972369477)) (lf 13872496543863466164312)) (node (node (lf 1215997189164187654) (lf 1080990363332509798) (lf 1215997189164187654) (lf 1215997189164187654)) (node (lf 101716906541208) (lf 1144026463994544204) (lf 101716906541208) (lf 101716906541208)) (node (lf 827491) (lf 855787295641944120) (lf 827491) (lf 827491)) (lf 3211535)) (node (node (lf 12550660251) (lf 125356808634426) (lf 12550660251) (lf 12550660251)) (node (lf 97926681079912863791333380) (lf 1022424877619511318) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 614443) (lf 1044949469739335760) (lf 614443) (lf 614443)) (lf 3490125)) (node (node (lf 15637815465) (lf 112160789921868) (lf 15637815465) (lf 15637815465)) (node (lf 100344827939109294114947084) (lf 118753900347480) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (lf 132507191877809) (lf 3539327))) (node (node (node (lf 1237127) (lf 1080962875541815348) (lf 1237127) (lf 1237127)) (node (lf 434227) (lf 8855401021365870575662) (lf 434227) (lf 434227)) (node (lf 119311441748167) (lf 846777896021721124) (lf 119311441748167) (lf 119311441748167)) (lf 141304224719037)) (node (node (lf 14026940557) (lf 13825720398) (lf 14026940557) (lf 14026940557)) (node (lf 855787295844221098) (lf 9372026966613175435342) (lf 855787295844221098) (lf 855787295844221098)) (node (lf 8707908163813707907236) (lf 936849883871707192) (lf 8707908163813707907236) (lf 8707908163813707907236)) (lf 3277083)) (node (node (lf 11476967587) (lf 126457662455886) (lf 11476967587) (lf 11476967587)) (node (lf 118211393151171) (lf 1022431475763118118) (lf 118211393151171) (lf 118211393151171)) (lf 7584194637) (lf 3391845)) (node (node (lf 12550758539) (lf 10604183636) (lf 12550758539) (lf 12550758539)) (node (lf 8707854107422429315212) (lf 7969822179145682452492) (lf 8707854107422429315212) (lf 8707854107422429315212)) (lf 974931) (lf 688133))) (node (node (node (lf 1646737) (lf 1135019265209892940) (lf 1646737) (lf 1646737)) (node (lf 103915996995749) (lf 918836584202731578) (lf 103915996995749) (lf 103915996995749)) (node (lf 119311374549144) (lf 7969822193439333613606) (lf 119311374549144) (lf 119311374549144)) (lf 14093884496544365527102)) (node (node (lf 7748434236364146507923) (lf 126455380754476) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 516155) (lf 1144046255204073556) (lf 516155) (lf 516155)) (node (lf 1908841) (lf 990910677894529112) (lf 1908841) (lf 1908841)) (lf 3375413)) (node (node (lf 8412526037914533249156) (lf 138552827412566) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 5973352521) (lf 1022435875017654328) (lf 5973352521) (lf 5973352521)) (lf 16980484269) (lf 3408241)) (node (node (lf 130304812916909) (lf 139648580960376) (lf 130304812916909) (lf 130304812916909)) (node (lf 131405532684431) (lf 8117360104038119899150) (lf 131405532684431) (lf 131405532684431)) (lf 1108019663920054450) (lf 1106040)))) (node (node (node (node (lf 1204357) (lf 94566926155820) (lf 1204357) (lf 1204357)) (node (lf 97318524510351) (lf 1080958476085788716) (lf 97318524510351) (lf 97318524510351)) (node (lf 1080978823360118984) (lf 140750106034196) (lf 1080978823360118984) (lf 1080978823360118984)) (lf 991351)) (node (node (lf 1155085) (lf 1035945571099918422) (lf 1155085) (lf 1155085)) (node (lf 11437512784544570589206) (lf 9298194943326812946490) (lf 11437512784544570589206) (lf 11437512784544570589206)) (node (lf 8523604055) (lf 1153025970023153712) (lf 8523604055) (lf 8523604055)) (lf 3178761)) (node (node (lf 12416393367) (lf 12080283700) (lf 12416393367) (lf 12416393367)) (node (lf 516145) (lf 124807187382286) (lf 516145) (lf 516145)) (node (lf 8855486620552901755048) (lf 1153049061109858372) (lf 8855486620552901755048) (lf 8855486620552901755048)) (lf 3522881)) (node (node (lf 7046766629) (lf 94568604172332) (lf 7046766629) (lf 7046766629)) (node (lf 1695947) (lf 140752723673156) (lf 1695947) (lf 1695947)) (lf 17114718415) (lf 3391869))) (node (node (node (lf 172037) (lf 1035923578652311559) (lf 172037) (lf 172037)) (node (lf 7583703085) (lf 918829987132964910) (lf 7583703085) (lf 7583703085)) (node (lf 51133264076821) (lf 1153040261929697302) (lf 51133264076821) (lf 51133264076821)) (lf 13872496542763149099064)) (node (node (lf 113810124972175) (lf 131950456012912) (lf 113810124972175) (lf 113810124972175)) (node (lf 11585104751532957909034) (lf 1080976068808933452) (lf 11585104751532957909034) (lf 11585104751532957909034)) (node (lf 1859779) (lf 103366441812024) (lf 1859779) (lf 1859779)) (lf 3178773)) (node (node (lf 87421577519247) (lf 138550948364346) (lf 87421577519247) (lf 87421577519247)) (node (lf 918844288368394372) (lf 140752723296278) (lf 918844288368394372) (lf 918844288368394372)) (node (lf 1941707) (lf 8560280160873489334360) (lf 1941707) (lf 1941707)) (lf 3375445)) (node (node (lf 3959791659) (lf 1135019266887614540) (lf 3959791659) (lf 3959791659)) (node (lf 112713566560397) (lf 1044959922884509788) (lf 112713566560397) (lf 112713566560397)) (lf 141303419314385) (lf 11678031918))) (node (node (node (lf 1188989886728814596) (lf 918836587491065914) (lf 1188989886728814596) (lf 1188989886728814596)) (node (lf 12550840499) (lf 1026916380605972526) (lf 12550840499) (lf 12550840499)) (node (lf 972895731106496662) (lf 8117396144929766834212) (lf 972895731106496662) (lf 972895731106496662)) (lf 139104664527069)) (node (node (lf 1812111379) (lf 15436333158) (lf 1812111379) (lf 1812111379)) (node (lf 855786745484361882) (lf 1080981565829988436) (lf 855786745484361882) (lf 855786745484361882)) (node (lf 108203214782563847118798918) (lf 8560262128882793775160) (lf 108203214782563847118798918) (lf 108203214782563847118798918)) (lf 3260709)) (node (node (lf 8338730055520019054755) (lf 139651802185806) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 7896134315035445444742) (lf 1022424879364341808) (lf 7896134315035445444742) (lf 7896134315035445444742)) (lf 7315693613) (lf 3359079)) (node (node (lf 24741897609229) (lf 117658348355670) (lf 24741897609229) (lf 24741897609229)) (node (lf 52232238784583) (lf 140750105968652) (lf 52232238784583) (lf 52232238784583)) (lf 679987) (lf 14362001415))) (node (node (node (lf 7379454317793767374980) (lf 1080977169192976462) (lf 7379454317793767374980) (lf 7379454317793767374980)) (node (lf 134702591025317) (lf 927843783457488954) (lf 134702591025317) (lf 134702591025317)) (node (lf 14564262040) (lf 7674701309857208188966) (lf 14564262040) (lf 14564262040)) (lf 140754603131118)) (node (node (lf 1243039680132456452) (lf 139649520484396) (lf 1243039680132456452) (lf 1243039680132456452)) (node (lf 1040447) (lf 9371981935014948159574) (lf 1040447) (lf 1040447)) (node (lf 66528037642343) (lf 120958896291932) (lf 66528037642343) (lf 66528037642343)) (lf 3522869)) (node (node (lf 6912598055) (lf 15301804132) (lf 6912598055) (lf 6912598055)) (node (lf 14027399367) (lf 140749837197368) (lf 14027399367) (lf 14027399367)) (lf 8523751535) (lf 3506545)) (node (node (lf 130303739076749) (lf 783720901215895596) (lf 130303739076749) (lf 130303739076749)) (node (lf 1071971074416656526) (lf 1153029266276384782) (lf 1071971074416656526) (lf 1071971074416656526)) (lf 8121131093) (lf 17046741118)))) (node (node (node (node (lf 1204359) (lf 1080958477495304236) (lf 1204359) (lf 1204359)) (node (lf 131403519221903) (lf 963864886311043116) (lf 131403519221903) (lf 131403519221903)) (node (lf 1080978823225868432) (lf 1153049057888632852) (lf 1080978823225868432) (lf 1080978823225868432)) (lf 7986798679)) (node (node (lf 1207006484530044932) (lf 117655797940231) (lf 1207006484530044932) (lf 1207006484530044932)) (node (lf 3825639465) (lf 8412643151291691417676) (lf 3825639465) (lf 3825639465)) (node (lf 778333) (lf 8117540266714912718896) (lf 778333) (lf 778333)) (lf 3293449)) (node (node (lf 14564139161) (lf 131953475846196) (lf 14564139161) (lf 14564139161)) (node (lf 13356277955) (lf 1022418280415428628) (lf 13356277955) (lf 13356277955)) (node (lf 909421) (lf 1153040265150922822) (lf 909421) (lf 909421)) (lf 3342661)) (node (node (lf 11342766245) (lf 1080962877219536948) (lf 11342766245) (lf 11342766245)) (node (lf 1679437) (lf 1022435876628267088) (lf 1679437) (lf 1679437)) (lf 62129454063665) (lf 3506557))) (node (node (node (lf 1220741) (lf 1144009971790233646) (lf 1220741) (lf 1220741)) (node (lf 132503030833321) (lf 8855364992568851546158) (lf 132503030833321) (lf 132503030833321)) (node (lf 1761367) (lf 7010591495007622332442) (lf 1761367) (lf 1761367)) (lf 2072701)) (node (node (lf 6420178585566483398790) (lf 138547391594616) (lf 6420178585566483398790) (lf 6420178585566483398790)) (node (lf 105016045559987) (lf 113257751412814) (lf 105016045559987) (lf 105016045559987)) (node (lf 107598678076773038304280644) (lf 8117423177522647384120) (lf 107598678076773038304280644) (lf 107598678076773038304280644)) (lf 3293461)) (node (node (lf 87421510402190) (lf 117661435084876) (lf 87421510402190) (lf 87421510402190)) (node (lf 1026932878649892996) (lf 1022418281489170468) (lf 1026932878649892996) (lf 1026932878649892996)) (node (lf 1958059) (lf 140752253075548) (lf 1958059) (lf 1958059)) (lf 3424599)) (node (node (lf 11745468587) (lf 1035941174596911182) (lf 11745468587) (lf 11745468587)) (node (lf 121510062301325) (lf 1152999579327774732) (lf 121510062301325) (lf 121510062301325)) (lf 9445818464107210014928) (lf 12080021511))) (node (node (node (lf 1384583) (lf 1026922978548154426) (lf 1384583) (lf 1384583)) (node (lf 12550824083) (lf 9298239972726016966702) (lf 12550824083) (lf 12550824083)) (node (lf 1108003719927611542) (lf 1153040262869221412) (lf 1108003719927611542) (lf 1108003719927611542)) (lf 1153060609204256956)) (node (node (lf 10403094675) (lf 17046945918) (lf 10403094675) (lf 10403094675)) (node (lf 139100905971885) (lf 125352379449428) (lf 139100905971885) (lf 139100905971885)) (node (lf 135805324288167) (lf 882809993186279486) (lf 135805324288167) (lf 135805324288167)) (lf 3244331)) (node (node (lf 88253503491431971867082756) (lf 16107044948) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 1646665) (lf 96763667791920) (lf 1646665) (lf 1646665)) (lf 16175177957) (lf 3539303)) (node (node (lf 103915728511147) (lf 125354929750116) (lf 103915728511147) (lf 103915728511147)) (node (lf 100949364644900102929465414) (lf 1153040261258608652) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (lf 2007251) (lf 15301927012))) (node (node (node (lf 2885787659) (lf 1135020364855738446) (lf 2885787659) (lf 2885787659)) (node (lf 6936804533563976614036) (lf 963872580610719802) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 14765670554) (lf 140748629196838) (lf 14765670554) (lf 14765670554)) (lf 140204243271870)) (node (node (lf 98966248267908) (lf 113261375242286) (lf 98966248267908) (lf 98966248267908)) (node (lf 69823216705583) (lf 1135024762164019286) (lf 69823216705583) (lf 69823216705583)) (node (lf 66528037642341) (lf 7969930293024530235454) (lf 66528037642341) (lf 66528037642341)) (lf 3473719)) (node (node (lf 783718705347707014) (lf 15436021862) (lf 783718705347707014) (lf 783718705347707014)) (node (lf 14564270277) (lf 124807724630084) (lf 14564270277) (lf 14564270277)) (lf 7449927759) (lf 3506547)) (node (node (lf 8707709976289488486540) (lf 7896044227642150830124) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 5436465229) (lf 1153042460416114702) (lf 5436465229) (lf 5436465229)) (lf 8389566517) (lf 10603888645))))) (node (node (node (node (node (lf 90119) (lf 10604290168) (lf 90119) (lf 90119)) (node (lf 34637904994343) (lf 918828890037256236) (lf 34637904994343) (lf 34637904994343)) (node (lf 12396716465226540220488) (lf 1153018271562596372) (lf 12396716465226540220488) (lf 12396716465226540220488)) (lf 16980549813)) (node (node (lf 13624254603) (lf 8926462036) (lf 13624254603) (lf 13624254603)) (node (lf 9002857885867424645268) (lf 1144016568389894202) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 6241820749) (lf 1153022671488221232) (lf 6241820749) (lf 6241820749)) (lf 141304291885296)) (node (node (lf 118208171532435) (lf 131953073193006) (lf 118208171532435) (lf 118208171532435)) (node (lf 140200551768223) (lf 1135033558257041510) (lf 140200551768223) (lf 140200551768223)) (node (lf 132506789404901) (lf 990896377935134782) (lf 132506789404901) (lf 132506789404901)) (lf 3473723)) (node (node (lf 1384489) (lf 139654083887216) (lf 1384489) (lf 1384489)) (node (lf 1663051) (lf 1022424880303865918) (lf 1663051) (lf 1663051)) (lf 16175194343) (lf 3424633))) (node (node (node (lf 1597579) (lf 918829990421299246) (lf 1597579) (lf 1597579)) (node (lf 8781505959783715651726) (lf 1135001672419835948) (lf 8781505959783715651726) (lf 8781505959783715651726)) (node (lf 14430134419) (lf 7674674279463350894614) (lf 14430134419) (lf 14430134419)) (lf 16577781975)) (node (node (lf 918828891447050372) (lf 1135032459349426276) (lf 918828891447050372) (lf 918828891447050372)) (node (lf 101716906541208) (lf 1080976068271833164) (lf 101716906541208) (lf 101716906541208)) (node (lf 761937) (lf 1153042462697816112) (lf 761937) (lf 761937)) (lf 3260685)) (node (node (lf 10671579283) (lf 113262180548666) (lf 10671579283) (lf 10671579283)) (node (lf 1613893) (lf 1044959918052671508) (lf 1613893) (lf 1613893)) (node (lf 909411) (lf 1153040265822011472) (lf 909411) (lf 909411)) (lf 3342663)) (node (node (lf 12416524453) (lf 102265185566778) (lf 12416524453) (lf 12416524453)) (node (lf 51132458639373) (lf 140752723771472) (lf 51132458639373) (lf 51132458639373)) (lf 13577312604388730732592) (lf 3441023))) (node (node (node (lf 319495) (lf 963869285229969460) (lf 319495) (lf 319495)) (node (lf 1080961229026295952) (lf 1080959575597416494) (lf 1080961229026295952) (lf 1080961229026295952)) (node (lf 48934106488855) (lf 6789194542823244169252) (lf 48934106488855) (lf 48934106488855)) (lf 14020088513050675347548)) (node (node (lf 11879456911) (lf 12080889908) (lf 11879456911) (lf 11879456911)) (node (lf 105015911276715) (lf 9371981930616901648462) (lf 105015911276715) (lf 105015911276715)) (node (lf 134705543946405) (lf 1153029269094957112) (lf 134705543946405) (lf 134705543946405)) (lf 3293463)) (node (node (lf 2617548835) (lf 13825114190) (lf 2617548835) (lf 2617548835)) (node (lf 98531217821732469624815622) (lf 140752723410980) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (lf 1941613) (lf 3490145)) (node (node (lf 12550791339) (lf 125354929586260) (lf 12550791339) (lf 12550791339)) (node (lf 8117504253868195217548) (lf 7231952416195958210572) (lf 8117504253868195217548) (lf 8117504253868195217548)) (lf 958563) (lf 12483354682))) (node (node (node (lf 1646725) (lf 112159112200268) (lf 1646725) (lf 1646725)) (node (lf 11363716797751741530148) (lf 1080962874669400116) (lf 11363716797751741530148) (lf 11363716797751741530148)) (node (lf 8120901717) (lf 7010591501604692099110) (lf 8120901717) (lf 8120901717)) (lf 14093884496544902529118)) (node (node (lf 14161207443) (lf 11543412780) (lf 14161207443) (lf 14161207443)) (node (lf 1135011022429913260) (lf 1144040757645852756) (lf 1135011022429913260) (lf 1135011022429913260)) (node (lf 9076870068535266394278) (lf 972891881338503248) (lf 9076870068535266394278) (lf 9076870068535266394278)) (lf 3457327)) (node (node (lf 125906229502117) (lf 126458199326806) (lf 125906229502117) (lf 125906229502117)) (node (lf 5436416069) (lf 1022424879901212728) (lf 5436416069) (lf 5436416069)) (lf 15906676941) (lf 3457387)) (node (node (lf 103915728511141) (lf 131951999516784) (lf 103915728511141) (lf 103915728511141)) (node (lf 114912858267791) (lf 1153003977508569102) (lf 114912858267791) (lf 114912858267791)) (lf 1859795) (lf 16107233392)))) (node (node (node (node (lf 548875) (lf 837764097616855084) (lf 548875) (lf 548875)) (node (lf 91277957943850287122137102) (lf 9298086849239174463532) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (node (lf 132505178595473) (lf 7969822183543728963604) (lf 132505178595473) (lf 132505178595473)) (lf 8523817079)) (node (node (lf 11476885643) (lf 139646903238740) (lf 11476885643) (lf 11476885643)) (node (lf 4228177943) (lf 9298122885732774887482) (lf 4228177943) (lf 4228177943)) (node (lf 16980353229) (lf 103365904941104) (lf 16980353229) (lf 16980353229)) (lf 3514795)) (node (node (lf 963857191877664902) (lf 102266661453876) (lf 963857191877664902) (lf 963857191877664902)) (node (lf 139650795946142) (lf 1022431474018287628) (lf 139650795946142) (lf 139650795946142)) (node (lf 132506789388457) (lf 8560262135479863541828) (lf 132506789388457) (lf 132506789388457)) (lf 3408193)) (node (node (lf 7046766631) (lf 783720903766032428) (lf 7046766631) (lf 7046766631)) (node (lf 1679563) (lf 1022438074846249028) (lf 1679563) (lf 1679563)) (lf 17114718439) (lf 3187075))) (node (node (node (lf 7158066364012550996100) (lf 95663149137927) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 3288719405) (lf 8855274920576303972398) (lf 3288719405) (lf 3288719405)) (node (lf 48933972369429) (lf 7674701301061115166742) (lf 48933972369429) (lf 48933972369429)) (lf 13872496543863466164280)) (node (node (lf 1216014781350232070) (lf 126452763656294) (lf 1216014781350232070) (lf 1216014781350232070)) (node (lf 12416516248) (lf 9298122895628379537484) (lf 12416516248) (lf 12416516248)) (node (lf 843875) (lf 882808893406216248) (lf 843875) (lf 843875)) (lf 3244303)) (node (node (lf 12550627475) (lf 126456320278586) (lf 12550627475) (lf 12550627475)) (node (lf 125907571876035) (lf 1022425977131155478) (lf 125907571876035) (lf 125907571876035)) (node (lf 109412288176133264657432618) (lf 140751447769168) (lf 109412288176133264657432618) (lf 109412288176133264657432618)) (lf 3440975)) (node (node (lf 15637881001) (lf 1035940075085283404) (lf 15637881001) (lf 15637881001)) (node (lf 100344827939107644646129676) (lf 124809066037336) (lf 100344827939107644646129676) (lf 100344827939107644646129676)) (lf 132507057856721) (lf 1294471))) (node (node (node (lf 1368199) (lf 98964972961844) (lf 1368199) (lf 1368199)) (node (lf 3959857203) (lf 963865985822670894) (lf 3959857203) (lf 3959857203)) (node (lf 135804250415303) (lf 7010591500505180471332) (lf 135804250415303) (lf 135804250415303)) (lf 141304224653533)) (node (node (lf 14027202705) (lf 1294420) (lf 14027202705) (lf 14027202705)) (node (lf 855787295844221082) (lf 1135020364117508174) (lf 855787295844221082) (lf 855787295844221082)) (node (lf 9003074083391570215076) (lf 8560226100085774745656) (lf 9003074083391570215076) (lf 9003074083391570215076)) (lf 3178789)) (node (node (lf 12013838499) (lf 131955220676686) (lf 12013838499) (lf 12013838499)) (node (lf 127007486173379) (lf 1022435873809694758) (lf 127007486173379) (lf 127007486173379)) (lf 7584194605) (lf 3424613)) (node (node (lf 6862972516324592599178) (lf 138549069316180) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 8707854109071898083468) (lf 8560117989505461846028) (lf 8707854109071898083468) (lf 8707854109071898083468)) (lf 974899) (lf 1089620))) (node (node (node (lf 1384601) (lf 1144026464464650316) (lf 1384601) (lf 1384601)) (node (lf 103916265447589) (lf 8855355991966666555450) (lf 103916265447589) (lf 103916265447589)) (node (lf 14564376728) (lf 8117396146029278461990) (lf 14564376728) (lf 14564376728)) (lf 115457101795695841518534718)) (node (node (lf 1220629) (lf 131952938975276) (lf 1220629) (lf 1220629)) (node (lf 4228341807) (lf 138546787582036) (lf 4228341807) (lf 4228341807)) (node (lf 62129454243941) (lf 118759873036376) (lf 62129454243941) (lf 62129454243941)) (lf 3391797)) (node (node (lf 8412526040113556504708) (lf 139652339056726) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 7047094345) (lf 972878682836893752) (lf 7047094345) (lf 7047094345)) (lf 15906480301) (lf 3441009)) (node (node (lf 130304007577741) (lf 783720898799976492) (lf 130304007577741) (lf 130304007577741)) (node (lf 1071971074416656582) (lf 1153018271159943182) (lf 1071971074416656582) (lf 1071971074416656582)) (lf 2007157) (lf 16912523388)))) (node (node (node (node (lf 1335429) (lf 963864887183458348) (lf 1335429) (lf 1335429)) (node (lf 105015240155303) (lf 94566053740588) (lf 105015240155303) (lf 105015240155303)) (node (lf 941365585509941392) (lf 7674701299961603538964) (lf 941365585509941392) (lf 941365585509941392)) (lf 8523800679)) (node (node (lf 1206988890263601156) (lf 1080981567239487574) (lf 1206988890263601156) (lf 1206988890263601156)) (node (lf 11437512784544167936022) (lf 1080966173204283450) (lf 11437512784544167936022) (lf 11437512784544167936022)) (node (lf 8523604047) (lf 1153029268558086192) (lf 8523604047) (lf 8523604047)) (lf 3211529)) (node (node (lf 14563877015) (lf 117659824472116) (lf 14563877015) (lf 14563877015)) (node (lf 466993) (lf 1022424877082640398) (lf 466993) (lf 466993)) (node (lf 1049465172316979368) (lf 936857580453101638) (lf 1049465172316979368) (lf 1049465172316979368)) (lf 3547567)) (node (node (lf 3825606697) (lf 95668115505198) (lf 3825606697) (lf 3825606697)) (node (lf 13893197963) (lf 1022435875957178438) (lf 13893197963) (lf 13893197963)) (lf 17114718383) (lf 3416479))) (node (node (node (lf 303109) (lf 1080959577006932014) (lf 303109) (lf 303109)) (node (lf 7583703081) (lf 918829989548884014) (lf 7583703081) (lf 7583703081)) (node (lf 48933972254741) (lf 140747555454998) (lf 48933972254741) (lf 48933972254741)) (lf 1024123)) (node (node (lf 113810124955787) (lf 1135039055815114757) (lf 113810124955787) (lf 113810124955787)) (node (lf 11585104751532957909018) (lf 9372026965513663807564) (lf 11585104751532957909018) (lf 11585104751532957909018)) (node (lf 1859747) (lf 140750106329144) (lf 1859747) (lf 1859747)) (lf 3195157)) (node (node (lf 105014032031895) (lf 139650460008506) (lf 105014032031895) (lf 105014032031895)) (node (lf 8412634141899923931268) (lf 124807187480602) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 1941675) (lf 1153042465382170712) (lf 1941675) (lf 1941675)) (lf 3391829)) (node (node (lf 3959808043) (lf 1144026466142371916) (lf 3959808043) (lf 3959808043)) (node (lf 121509793849485) (lf 127558583386206) (lf 121509793849485) (lf 121509793849485)) (lf 141303419314353) (lf 11678048302))) (node (node (node (lf 1106053) (lf 927843786745823290) (lf 1106053) (lf 1106053)) (node (lf 12148170915) (lf 8855473078959908634670) (lf 12148170915) (lf 12148170915)) (node (lf 1108004270019068054) (lf 1153022670682914852) (lf 1108004270019068054) (lf 1108004270019068054)) (lf 139104664395965)) (node (node (lf 1812127763) (lf 16107421808) (lf 1812127763) (lf 1812127763)) (node (lf 103916399665325) (lf 117655797940308) (lf 103916399665325) (lf 103916399665325)) (node (lf 108203214782563847118798886) (lf 1153040264211398712) (lf 108203214782563847118798886) (lf 108203214782563847118798886)) (lf 3309861)) (node (node (lf 1351717) (lf 14362001492) (lf 1351717) (lf 1351717)) (node (lf 8486430125394151096454) (lf 936845486160740400) (lf 8486430125394151096454) (lf 8486430125394151096454)) (lf 8389501005) (lf 3408231)) (node (node (lf 26941055082509) (lf 1135024764445753430) (lf 26941055082509) (lf 26941055082509)) (node (lf 44535523106831) (lf 1153029266142167052) (lf 44535523106831) (lf 44535523106831)) (lf 111830139851395718072385586) (lf 14362402902))) (node (node (node (lf 1138699) (lf 1080977169327194190) (lf 1138699) (lf 1138699)) (node (lf 134702591025301) (lf 8855364999165921312826) (lf 134702591025301) (lf 134702591025301)) (node (lf 14832787611) (lf 8117423167627042734118) (lf 14832787611) (lf 14832787611)) (lf 1153061708850118846)) (node (node (lf 99516071190675) (lf 98967723868206) (lf 99516071190675) (lf 99516071190675)) (node (lf 8523341871) (lf 1080981566367072342) (lf 8523341871) (lf 8523341871)) (node (lf 62129454243913) (lf 140752253845596) (lf 62129454243913) (lf 62129454243913)) (lf 3359031)) (node (node (lf 88859811084653856798556166) (lf 138553766936676) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 14564270279) (lf 140752723574840) (lf 14564270279) (lf 14564270279)) (lf 7584211023) (lf 3359091)) (node (node (lf 6936768500368374268044) (lf 9297942734051098345516) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 1071971074416623758) (lf 1153030365788028942) (lf 1071971074416623758) (lf 1071971074416623758)) (lf 8121131061) (lf 17046683655)))) (node (node (node (node (lf 1335431) (lf 94566926450732) (lf 1335431) (lf 1335431)) (node (lf 105015105904783) (lf 9298122878036193493036) (lf 105015105904783) (lf 105015105904783)) (node (lf 1728595) (lf 7674593214670058078230) (lf 1728595) (lf 1728595)) (lf 974951)) (node (node (lf 112711552835723) (lf 117656804851798) (lf 112711552835723) (lf 112711552835723)) (node (lf 8120639541) (lf 8855365009061525962828) (lf 8120639541) (lf 8120639541)) (node (lf 6376071249) (lf 972874282844225584) (lf 6376071249) (lf 6376071249)) (lf 3326217)) (node (node (lf 1269787) (lf 12080578612) (lf 1269787) (lf 1269787)) (node (lf 13624713411) (lf 124807187431444) (lf 13624713411) (lf 13624713411)) (node (lf 893027) (lf 140750776680518) (lf 893027) (lf 893027)) (lf 3162439)) (node (node (lf 11879653543) (lf 927843788423544890) (lf 11879653543) (lf 11879653543)) (node (lf 44535388921869) (lf 1022438075651555408) (lf 44535388921869) (lf 44535388921869)) (lf 13577312605488510992464) (lf 3539325))) (node (node (node (lf 1351813) (lf 837768495663366196) (lf 1351813) (lf 1351813)) (node (lf 132503030833297) (lf 927837188803641390) (lf 132503030833297) (lf 132503030833297)) (node (lf 52232775721043) (lf 1153022670011826202) (lf 52232775721043) (lf 52232775721043)) (lf 14020088513050675347548)) (node (node (lf 7600770206283894702214) (lf 139646903238776) (lf 7600770206283894702214) (lf 7600770206283894702214)) (node (lf 105016045559979) (lf 1135020364117213262) (lf 105016045559979) (lf 105016045559979)) (node (lf 107598678076773038304280612) (lf 8560145035292481929272) (lf 107598678076773038304280612) (lf 107598678076773038304280612)) (lf 3162391)) (node (node (lf 104464276209806) (lf 131955086458956) (lf 104464276209806) (lf 104464276209806)) (node (lf 1630279) (lf 124807187562532) (lf 1630279) (lf 1630279)) (node (lf 1859787) (lf 1153049062720471132) (lf 1859787) (lf 1859787)) (lf 3318163)) (node (node (lf 11611234467) (lf 1080977170870698062) (lf 11611234467) (lf 11611234467)) (node (lf 130306155323533) (lf 7231790286609372577804) (lf 130306155323533) (lf 130306155323533)) (lf 9445818464107210014896) (lf 12080701492))) (node (node (node (lf 1646727) (lf 1080966174076698682) (lf 1646727) (lf 1646727)) (node (lf 837768498751226002) (lf 1135002771931463726) (lf 837768498751226002) (lf 837768498751226002)) (node (lf 1777753) (lf 1153042461892509732) (lf 1777753) (lf 1777753)) (lf 1153060609204125884)) (node (node (lf 12013707411) (lf 95669054717996) (lf 12013707411) (lf 12013707411)) (node (lf 103916332548268) (lf 1144039658134208596) (lf 103916332548268) (lf 103916332548268)) (node (lf 128108608413863) (lf 972881985733853246) (lf 128108608413863) (lf 128108608413863)) (lf 3375405)) (node (node (lf 88255274378863047984037892) (lf 983124) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 4899528773) (lf 1044959919931719728) (lf 4899528773) (lf 4899528773)) (lf 16980517101) (lf 3309929)) (node (node (lf 97318390292621) (lf 1080990365010231398) (lf 97318390292621) (lf 97318390292621)) (node (lf 100949364644900102929465358) (lf 1153042460281896972) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (lf 2007219) (lf 15436128358))) (node (node (node (lf 1812062219) (lf 125353251864660) (lf 1812062219) (lf 1812062219)) (node (lf 9002857885867424759972) (lf 1026922976333430842) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 14765605018) (lf 1153049059096592422) (lf 14765605018) (lf 14765605018)) (lf 141304359002353)) (node (node (lf 1237015) (lf 11677630510) (lf 1237015) (lf 1237015)) (node (lf 8523341871) (lf 1080989262948466788) (lf 8523341871) (lf 8523341871)) (node (lf 62129454227529) (lf 1153035866567475262) (lf 62129454227529) (lf 62129454227529)) (lf 3522871)) (node (node (lf 8486285992611741450374) (lf 138553901154406) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 15638012101) (lf 124808529936464) (lf 15638012101) (lf 15638012101)) (lf 7449927727) (lf 3539315)) (node (node (lf 8707709974640019669132) (lf 8855274919476792344620) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 62127843434573) (lf 140747018584078) (lf 62127843434573) (lf 62127843434573)) (lf 7852564565) (lf 10604290132))))) (node (node (node (node (node (lf 155655) (lf 10604306552) (lf 155655) (lf 155655)) (node (lf 26941189316623) (lf 9298077842039919706156) (lf 26941189316623) (lf 26941189316623)) (node (lf 132505178595533) (lf 846777894947979284) (lf 132505178595533) (lf 132505178595533)) (lf 16443547829)) (node (node (lf 10403045515) (lf 8053751815) (lf 10403045515) (lf 10403045515)) (node (lf 4228325415) (lf 8412679170193105797178) (lf 4228325415) (lf 4228325415)) (node (lf 8389369941) (lf 855787295105073200) (lf 8389369941) (lf 8389369941)) (lf 17249059056)) (node (node (lf 711652314142883974) (lf 11677925422) (lf 711652314142883974) (lf 711652314142883974)) (node (lf 105015844126878) (lf 1135039055815180400) (lf 105015844126878) (lf 105015844126878)) (node (lf 132506789404873) (lf 140750239809598) (lf 132506789404873) (lf 132506789404873)) (lf 3522875)) (node (node (lf 2751782949) (lf 16912449656) (lf 2751782949) (lf 2751782949)) (node (lf 5302231115) (lf 1022425980218163268) (lf 5302231115) (lf 5302231115)) (lf 17114734831) (lf 3449251))) (node (node (node (lf 1335443) (lf 927837189676056622) (lf 1335443) (lf 1335443)) (node (lf 8781505959783715618958) (lf 7600896323561772761134) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 1728707) (lf 8117396137233185439766) (lf 1728707) (lf 1728707)) (lf 139654554501334)) (node (node (lf 918828891648401540) (lf 1144039658604183652) (lf 918828891648401540) (lf 918828891648401540)) (node (lf 12416614568) (lf 112158239785036) (lf 12416614568) (lf 12416614568)) (node (lf 729169) (lf 140749300285488) (lf 729169) (lf 729169)) (lf 3293453)) (node (node (lf 102815008776331) (lf 12482936890) (lf 102815008776331) (lf 102815008776331)) (node (lf 46734412161093) (lf 140752723279892) (lf 46734412161093) (lf 46734412161093)) (node (lf 909355) (lf 990906273539784784) (lf 909355) (lf 909355)) (lf 3375437)) (node (node (lf 15637749925) (lf 1135009371282964538) (lf 15637749925) (lf 15637749925)) (node (lf 100344827939109294114947140) (lf 140751448006736) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (lf 132507192074449) (lf 3473791))) (node (node (node (lf 581639) (lf 1026919680013271092) (lf 581639) (lf 581639)) (node (lf 1080961228892078224) (lf 95665565368366) (lf 1080961228892078224) (lf 1080961228892078224)) (node (lf 52232641372183) (lf 846773497975144484) (lf 52232641372183) (lf 52232641372183)) (lf 1711436585663037532)) (node (node (lf 14026940559) (lf 12483543098) (lf 14026940559) (lf 14026940559)) (node (lf 105015911276699) (lf 1080977168320561230) (lf 105015911276699) (lf 105015911276699)) (node (lf 9003074085041039229124) (lf 7969885253729721565240) (lf 9003074085041039229124) (lf 9003074085041039229124)) (lf 3162395)) (node (node (lf 2885984291) (lf 117661569302606) (lf 2885984291) (lf 2885984291)) (node (lf 118211393167559) (lf 124807187578918) (lf 118211393167559) (lf 118211393167559)) (lf 7584194661) (lf 3514795)) (node (node (lf 11745452171) (lf 126454441230420) (lf 11745452171) (lf 11745452171)) (node (lf 8707800064226900869260) (lf 7305739392490930634764) (lf 8707800064226900869260) (lf 8707800064226900869260)) (lf 958515) (lf 13691297868))) (node (node (node (lf 1253521) (lf 1080976069681348684) (lf 1253521) (lf 1253521)) (node (lf 11363716797751741530132) (lf 1135006070466347060) (lf 11363716797751741530132) (lf 11363716797751741530132)) (node (lf 8120901705) (lf 7231952430489609371686) (lf 8120901705) (lf 8120901705)) (lf 14093884496544902529086)) (node (node (lf 12013756563) (lf 117659287601196) (lf 12013756563) (lf 12013756563)) (node (lf 138551150149804) (lf 131949449314388) (lf 138551150149804) (lf 138551150149804)) (node (lf 8781695141208057757862) (lf 114361826525264) (lf 8781695141208057757862) (lf 8781695141208057757862)) (lf 3260721)) (node (node (lf 6641602578041397330052) (lf 131955757547606) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 5973286981) (lf 1022431476971077688) (lf 5973286981) (lf 5973286981)) (lf 15906676909) (lf 3285391)) (node (node (lf 97318390243469) (lf 1135039058096914544) (lf 97318390243469) (lf 97318390243469)) (node (lf 131405666967695) (lf 1153011674090078222) (lf 131405666967695) (lf 131405666967695)) (lf 1859763) (lf 1089656)))) (node (node (node (node (lf 286739) (lf 918828890909671468) (lf 286739) (lf 286739)) (node (lf 97318524510375) (lf 963864884029325356) (lf 97318524510375) (lf 97318524510375)) (node (lf 132505178579145) (lf 8117396136133673811988) (lf 132505178579145) (lf 132505178579145)) (lf 8121147495)) (node (node (lf 13624369291) (lf 1026938371710943318) (lf 13624369291) (lf 13624369291)) (node (lf 11437512784544570687526) (lf 1026922977675739194) (lf 11437512784544570687526) (lf 11437512784544570687526)) (node (lf 16913244364) (lf 1044938479454978096) (lf 16913244364) (lf 16913244364)) (lf 3547567)) (node (node (lf 963857191810515078) (lf 112162266251316) (lf 963857191810515078) (lf 963857191810515078)) (node (lf 4228325425) (lf 1022435872064864268) (lf 4228325425) (lf 4228325425)) (node (lf 1080992019110461640) (lf 1153040265016705092) (lf 1080992019110461640) (lf 1080992019110461640)) (lf 3440961)) (node (node (lf 3288670245) (lf 94568603877420) (lf 3288670245) (lf 3288670245)) (node (lf 13758980235) (lf 124807723860036) (lf 13758980235) (lf 13758980235)) (lf 16040911055) (lf 3219847))) (node (node (node (lf 1089541) (lf 1026916381478387758) (lf 1089541) (lf 1089541)) (node (lf 62125695688749) (lf 837765196256067630) (lf 62125695688749) (lf 62125695688749)) (node (lf 46734814781461) (lf 8117423158830949711894) (lf 46734814781461) (lf 46734814781461)) (lf 13872496543863466033208)) (node (node (lf 9961593105863866925062) (lf 1144040758115811430) (lf 9961593105863866925062) (lf 9961593105863866925062)) (node (lf 101716906541208) (lf 9298194953222417596492) (lf 101716906541208) (lf 101716906541208)) (node (lf 1876195) (lf 936852088934760504) (lf 1876195) (lf 1876195)) (lf 3260687)) (node (node (lf 12550627467) (lf 131953878499386) (lf 12550627467) (lf 12550627467)) (node (lf 125907840311491) (lf 1022435872735952918) (lf 125907840311491) (lf 125907840311491)) (node (lf 1958125) (lf 1153049061915164752) (lf 1958125) (lf 1958125)) (lf 3457359)) (node (node (lf 1400875) (lf 1080976071359070284) (lf 1400875) (lf 1400875)) (node (lf 121510062301387) (lf 1044959922616074328) (lf 121510062301387) (lf 121510062301387)) (lf 141303419347153) (lf 11543814188))) (node (node (node (lf 1630343) (lf 98964099989511) (lf 1630343) (lf 1630343)) (node (lf 483379) (lf 8486529190285791756334) (lf 483379) (lf 483379)) (node (lf 119311441649815) (lf 7231952429390097743908) (lf 119311441649815) (lf 119311441649815)) (lf 141304224653501)) (node (node (lf 1204243) (lf 14362591318) (lf 1204243) (lf 1204243)) (node (lf 855787295844155546) (lf 1026938369496236116) (lf 855787295844155546) (lf 855787295844155546)) (node (lf 1892455) (lf 1153035866164822072) (lf 1892455) (lf 1892455)) (lf 3195173)) (node (node (lf 11476983971) (lf 13825409102) (lf 11476983971) (lf 11476983971)) (node (lf 127008023044291) (lf 1022418282294476848) (lf 127008023044291) (lf 127008023044291)) (lf 8389501029) (lf 3457381)) (node (node (lf 1417261) (lf 1035945572643422294) (lf 1417261) (lf 1417261)) (node (lf 1695823) (lf 1153022669072302092) (lf 1695823) (lf 1695823)) (lf 811091) (lf 688135))) (node (node (node (lf 1646745) (lf 1144026464598868044) (lf 1646745) (lf 1646745)) (node (lf 103916265447573) (lf 9298077849736501100602) (lf 103916265447573) (lf 103916265447573)) (node (lf 119311374549144) (lf 8560118003799113007142) (lf 119311374549144) (lf 119311374549144)) (lf 141304358953151)) (node (node (lf 1243022085866012676) (lf 11543707692) (lf 1243022085866012676) (lf 1243022085866012676)) (node (lf 8523341883) (lf 1144052852273938516) (lf 8523341883) (lf 8523341883)) (node (lf 66527500755045) (lf 1044953873423073368) (lf 66527500755045) (lf 66527500755045)) (lf 3424565)) (node (node (lf 1368103) (lf 126459138850916) (lf 1368103) (lf 1368103)) (node (lf 7047159881) (lf 1022438074040942648) (lf 7047159881) (lf 7047159881)) (lf 1957999) (lf 3457393)) (node (node (lf 103915460010125) (lf 7895990184446622285868) (lf 103915460010125) (lf 103915460010125)) (node (lf 936862535504150670) (lf 1153022669206519822) (lf 936862535504150670) (lf 936862535504150670)) (lf 8389599349) (lf 16912539772)))) (node (node (node (node (lf 1597573) (lf 1026915281966759980) (lf 1597573) (lf 1597573)) (node (lf 105015240155279) (lf 1135001672419541036) (lf 105015240155279) (lf 105015240155279)) (node (lf 1080978823360118928) (lf 1153035863748902932) (lf 1080978823360118928) (lf 1080978823360118928)) (lf 8523800663)) (node (node (lf 1207006482449645572) (lf 1080981567373705302) (lf 1207006482449645572) (lf 1207006482449645572)) (node (lf 1515577) (lf 9298239979323086733370) (lf 1515577) (lf 1515577)) (node (lf 69825364418639) (lf 1153030368069730352) (lf 69825364418639) (lf 69825364418639)) (lf 3227913)) (node (node (lf 12416393365) (lf 125356405981236) (lf 12416393365) (lf 12416393365)) (node (lf 175926021652528) (lf 140752723230734) (lf 175926021652528) (lf 175926021652528)) (node (lf 1080992019110232232) (lf 1153035867104346182) (lf 1080992019110232232) (lf 1080992019110232232)) (lf 3195205)) (node (node (lf 7046832169) (lf 1080959578684653614) (lf 7046832169) (lf 7046832169)) (node (lf 1663171) (lf 124807858077766) (lf 1663171) (lf 1663171)) (lf 16040714415) (lf 3441021))) (node (node (node (lf 565253) (lf 95666438078510) (lf 565253) (lf 565253)) (node (lf 11216124826914795126824) (lf 9371864819434403758126) (lf 11216124826914795126824) (lf 11216124826914795126824)) (node (lf 51132995510293) (lf 1153049058022850582) (lf 51132995510293) (lf 51132995510293)) (lf 1040507)) (node (node (lf 113811198697611) (lf 1135039056419192944) (lf 113811198697611) (lf 113811198697611)) (node (lf 11585104751532957843482) (lf 9372081008709192351820) (lf 11585104751532957843482) (lf 11585104751532957843482)) (node (lf 1876069) (lf 7674701319752812838968) (lf 1876069) (lf 1876069)) (lf 3227925)) (node (node (lf 105014032031887) (lf 113263388508236) (lf 105014032031887) (lf 105014032031887)) (node (lf 1026930679425286276) (lf 1022424877887946778) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 1958115) (lf 140751984640088) (lf 1958115) (lf 1958115)) (lf 3424597)) (node (node (lf 3959775243) (lf 113260301549646) (lf 3959775243) (lf 3959775243)) (node (lf 121510062301381) (lf 17181728862) (lf 121510062301381) (lf 121510062301381)) (lf 132506789224625) (lf 12080021509))) (node (node (node (lf 1187975) (lf 102263507550266) (lf 1187975) (lf 1187975)) (node (lf 12148170899) (lf 1035923579860729902) (lf 12148170899) (lf 12148170899)) (node (lf 9076770979996205891734) (lf 855787294299766820) (lf 9076770979996205891734) (lf 9076770979996205891734)) (lf 139104127525053)) (node (node (lf 5570224147) (lf 1294456) (lf 5570224147) (lf 5570224147)) (node (lf 139100906021045) (lf 1035953265466703956) (lf 139100906021045) (lf 139100906021045)) (node (lf 108203214782563297027211302) (lf 140749837156408) (lf 108203214782563297027211302) (lf 108203214782563297027211302)) (lf 3162407)) (node (node (lf 55528894308389) (lf 15301640276) (lf 55528894308389) (lf 55528894308389)) (node (lf 8486466154191170060422) (lf 1022431476434206768) (lf 8486466154191170060422) (lf 8486466154191170060422)) (lf 8389500973) (lf 3424615)) (node (node (lf 11068532859376786292772) (lf 1035953269224816740) (lf 11068532859376786292772) (lf 11068532859376786292772)) (node (lf 52232238784527) (lf 1153030365653811212) (lf 52232238784527) (lf 52232238784527)) (lf 2023669) (lf 15301910628))) (node (node (node (lf 1006739467) (lf 113258624122958) (lf 1006739467) (lf 1006739467)) (node (lf 103915996881045) (lf 927843785873408058) (lf 103915996881045) (lf 103915996881045)) (node (lf 14832722075) (lf 1153035864956862502) (lf 14832722075) (lf 14832722075)) (lf 140754603131070)) (node (node (lf 83572884127876) (lf 102266258800686) (lf 83572884127876) (lf 83572884127876)) (node (lf 4228341807) (lf 9298239994716249522262) (lf 4228341807) (lf 4228341807)) (node (lf 66527500755017) (lf 17181409374) (lf 66527500755017) (lf 66527500755017)) (lf 3408183)) (node (node (lf 96218610196643) (lf 139653278580836) (lf 96218610196643) (lf 96218610196643)) (node (lf 15638012103) (lf 140749837393976) (lf 15638012103) (lf 15638012103)) (lf 7584210991) (lf 3391859)) (node (node (lf 8707709976289488486564) (lf 7527109346167288709164) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 1071970524325265550) (lf 1153035863346249742) (lf 1071970524325265550) (lf 1071970524325265550)) (lf 8389566565) (lf 17046757502)))) (node (node (node (node (lf 1597575) (lf 1135001673023848492) (lf 1597575) (lf 1597575)) (node (lf 7010555477762724118670) (lf 1035922480349102124) (lf 7010555477762724118670) (lf 7010555477762724118670)) (node (lf 5839167571) (lf 8117315072439892623382) (lf 5839167571) (lf 5839167571)) (lf 974935)) (node (node (lf 774698310208405636) (lf 1035953267547095140) (lf 774698310208405636) (lf 774698310208405636)) (node (lf 466985) (lf 927853681478058060) (lf 466985) (lf 466985)) (node (lf 778329) (lf 8560262124484747264048) (lf 778329) (lf 778329)) (lf 3178765)) (node (node (lf 1270046982567772170) (lf 138550545711156) (lf 1270046982567772170) (lf 1270046982567772170)) (node (lf 14161584323) (lf 1022424877485293588) (lf 14161584323) (lf 14161584323)) (node (lf 1007725) (lf 1153049061244076102) (lf 1007725) (lf 1007725)) (lf 3211591)) (node (node (lf 12416524455) (lf 102265185271866) (lf 12416524455) (lf 12416524455)) (node (lf 51132727140421) (lf 124808529166416) (lf 51132727140421) (lf 51132727140421)) (lf 13577312605488510992432) (lf 3359103))) (node (node (node (lf 1613957) (lf 918833288956182580) (lf 1613957) (lf 1613957)) (node (lf 797232803100295312) (lf 9298086850338686091310) (lf 797232803100295312) (lf 797232803100295312)) (node (lf 48934106587159) (lf 1153035864151556122) (lf 48934106587159) (lf 48934106587159)) (lf 1711436586065756268)) (node (node (lf 7600842263877932630150) (lf 1144052852743716988) (lf 7600842263877932630150) (lf 7600842263877932630150)) (node (lf 105016045559963) (lf 9298122896727891165262) (lf 105016045559963) (lf 105016045559963)) (node (lf 107598678076771388835266596) (lf 1153025970560024632) (lf 107598678076771388835266596) (lf 107598678076771388835266596)) (lf 3211543)) (node (node (lf 104464276177038) (lf 13691191372) (lf 104464276177038) (lf 104464276177038)) (node (lf 56630687899719) (lf 1022424878559035428) (lf 56630687899719) (lf 56630687899719)) (node (lf 1859755) (lf 140753058463838) (lf 1859755) (lf 1859755)) (lf 3375457)) (node (node (lf 12550774955) (lf 113260301844558) (lf 12550774955) (lf 12550774955)) (node (lf 121509793800333) (lf 6789140486433576091660) (lf 121509793800333) (lf 121509793800333)) (lf 8892402629997261095088) (lf 12482723845))) (node (node (node (lf 1187973) (lf 102263507845178) (lf 1187973) (lf 1187973)) (node (lf 1482805) (lf 1026919677798547508) (lf 1482805) (lf 1482805)) (node (lf 5973401685) (lf 140748494979108) (lf 5973401685) (lf 5973401685)) (lf 1153060608667254972)) (node (node (lf 14161191059) (lf 102266124582956) (lf 14161191059) (lf 14161191059)) (node (lf 1135011022429913260) (lf 1080990361923141716) (lf 1135011022429913260) (lf 1135011022429913260)) (node (lf 131407143297191) (lf 104466221875262) (lf 131407143297191) (lf 131407143297191)) (lf 3440941)) (node (node (lf 99517413499043) (lf 16912449620) (lf 99517413499043) (lf 99517413499043)) (node (lf 5436416071) (lf 140752723509296) (lf 5436416071) (lf 5436416071)) (lf 16175177933) (lf 3342697)) (node (node (lf 103915460059301) (lf 126454441377894) (lf 103915460059301) (lf 103915460059301)) (node (lf 114912858300615) (lf 140746884366348) (lf 114912858300615) (lf 114912858300615)) (lf 2023651) (lf 15435874311))) (node (node (node (lf 9597722763) (lf 125351037140999) (lf 9597722763) (lf 9597722763)) (node (lf 9002857885867424759956) (lf 1080966172667183162) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 120960373571738) (lf 846777896827027504) (lf 120960373571738) (lf 120960373571738)) (lf 141304291885296)) (node (node (lf 1252047976952643590) (lf 117659421818926) (lf 1252047976952643590) (lf 1252047976952643590)) (node (lf 105015911243935) (lf 1080990362460094566) (lf 105015911243935) (lf 105015911243935)) (node (lf 66527500738601) (lf 8117540274411494113342) (lf 66527500738601) (lf 66527500738601)) (lf 3359035)) (node (node (lf 1035920284480454790) (lf 139653412798566) (lf 1035920284480454790) (lf 1035920284480454790)) (node (lf 14564335817) (lf 124809066807384) (lf 14564335817) (lf 14564335817)) (lf 8523735119) (lf 3252619)) (node (node (lf 8707709976289488437388) (lf 837764096744439852) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 7583965263) (lf 1153049057485979662) (lf 7583965263) (lf 7583965263)) (lf 7852564533) (lf 125354929856612))))) (node (node (node (node (node (lf 548871) (lf 783720902088310828) (lf 548871) (lf 548871)) (node (lf 91277957943850287122169894) (lf 9371864818334892130348) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (node (lf 114912858316945) (lf 7010591491709087449108) (lf 114912858316945) (lf 114912858316945)) (lf 138554908639412)) (node (node (lf 11476787339) (lf 138547391594580) (lf 11476787339) (lf 11476787339)) (node (lf 4228325399) (lf 8855401027962940342330) (lf 4228325399) (lf 4228325399)) (node (lf 8389369933) (lf 936852088397889584) (lf 8389369933) (lf 8389369933)) (lf 17249042672)) (node (node (lf 7895918115861830975622) (lf 138550143057966) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 139650796044462) (lf 124807187365900) (lf 139650796044462) (lf 139650796044462)) (node (lf 132506789404841) (lf 1153030369411907652) (lf 132506789404841) (lf 132506789404841)) (lf 3350935)) (node (node (lf 3288670247) (lf 17046683768) (lf 3288670247) (lf 3288670247)) (node (lf 13893214411) (lf 1022431477776384068) (lf 13893214411) (lf 13893214411)) (lf 16175194319) (lf 3473785))) (node (node (node (lf 1597587) (lf 95663149137925) (lf 1597587) (lf 1597587)) (node (lf 8781505959233624260750) (lf 837765193840148526) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 1728659) (lf 1153022669743390742) (lf 1728659) (lf 1728659)) (lf 66527500640313)) (node (node (lf 1171471) (lf 1144039658738401380) (lf 1171471) (lf 1171471)) (node (lf 12416614552) (lf 1135019264605585484) (lf 12416614552) (lf 12416614552)) (node (lf 1585318752055656528) (lf 1153049059767681072) (lf 1585318752055656528) (lf 1585318752055656528)) (lf 3162383)) (node (node (lf 10671579275) (lf 117660227125306) (lf 10671579275) (lf 10671579275)) (node (lf 55531042086981) (lf 124807187447830) (lf 55531042086981) (lf 55531042086981)) (node (lf 811051) (lf 1153042464845299792) (lf 811051) (lf 811051)) (lf 3457357)) (node (node (lf 12416589993) (lf 927853684028194892) (lf 12416589993) (lf 12416589993)) (node (lf 100344827885064449117683724) (lf 1022438076188426328) (lf 100344827885064449117683724) (lf 100344827885064449117683724)) (lf 141303419363537) (lf 3506559))) (node (node (node (lf 1171591) (lf 1035926879268028468) (lf 1171591) (lf 1171591)) (node (lf 1466419) (lf 1135002771931168814) (lf 1466419) (lf 1466419)) (node (lf 103367511432038939215151174) (lf 1153018272636338212) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (lf 141304224719069)) (node (node (lf 11879456909) (lf 13691502668) (lf 11879456909) (lf 11879456909)) (node (lf 105015911211163) (lf 9298239990318203011150) (lf 105015911211163) (lf 105015911211163)) (node (lf 9003074085041039229092) (lf 1153030368606601272) (lf 9003074085041039229092) (lf 9003074085041039229092)) (lf 3244315)) (node (node (lf 11208532131) (lf 125358150811726) (lf 11208532131) (lf 11208532131)) (node (lf 127008023060679) (lf 1022424878693253158) (lf 127008023060679) (lf 127008023060679)) (lf 8389533805) (lf 3375461)) (node (node (lf 12550758563) (lf 131951999451220) (lf 12550758563) (lf 12550758563)) (node (lf 8707854109071898132620) (lf 7674674273965792755724) (lf 8707854109071898132620) (lf 8707854109071898132620)) (lf 974947) (lf 13825064967))) (node (node (node (lf 1384593) (lf 112159112495180) (lf 1384593) (lf 1384593)) (node (lf 101716973740197) (lf 7600977394952135344186) (lf 101716973740197) (lf 101716973740197)) (node (lf 14564376776) (lf 7674674288259443916838) (lf 14564376776) (lf 14564376776)) (lf 14093884496544902398014)) (node (node (lf 14161240211) (lf 125355869110316) (lf 14161240211) (lf 14161240211)) (node (lf 1564735) (lf 1135039055815114836) (lf 1564735) (lf 1564735)) (node (lf 9076870067985174806694) (lf 140751448539216) (lf 9076870067985174806694) (lf 9076870067985174806694)) (lf 3309873)) (node (node (lf 8412490009117514285188) (lf 14362280022) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 7047028805) (lf 972878681226281016) (lf 7047028805) (lf 7047028805)) (lf 16980484301) (lf 3375473)) (node (node (lf 103915728511117) (lf 138549069316216) (lf 103915728511117) (lf 103915728511117)) (node (lf 113813078204559) (lf 1153012773601722382) (lf 113813078204559) (lf 113813078204559)) (lf 1728691) (lf 983047)))) (node (node (node (node (lf 1138821) (lf 927836090164428844) (lf 1138821) (lf 1138821)) (node (lf 105015240155307) (lf 1026915279752036396) (lf 105015240155307) (lf 105015240155307)) (node (lf 132505178579089) (lf 1153022669609173012) (lf 132505178579089) (lf 132505178579089)) (lf 8121147479)) (node (node (lf 7453250302387237781643) (lf 1026938371845161046) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 11437512784544570687510) (lf 1035930176930496570) (lf 11437512784544570687510) (lf 11437512784544570687510)) (node (lf 6376054863) (lf 140750106263600) (lf 6376054863) (lf 6376054863)) (lf 3383707)) (node (node (lf 10268893333) (lf 113261777895476) (lf 10268893333) (lf 10268893333)) (node (lf 516153) (lf 140752723214348) (lf 516153) (lf 516153)) (node (lf 1080992019110461608) (lf 1153042464039993412) (lf 1080992019110461608) (lf 1080992019110461608)) (lf 3473729)) (node (node (lf 3825541157) (lf 1080958479173025836) (lf 3825541157) (lf 3825541157)) (node (lf 13893198019) (lf 1044959921273897028) (lf 13893198019) (lf 13893198019)) (lf 16040911023) (lf 3375485))) (node (node (node (lf 106501) (lf 1035923580733145134) (lf 106501) (lf 106501)) (node (lf 7583703087) (lf 9297996778346138517550) (lf 7583703087) (lf 7583703087)) (node (lf 51133264076869) (lf 1153035863883120662) (lf 51133264076869) (lf 51133264076869)) (lf 13872496543862660726840)) (node (node (lf 96217938927759) (lf 131950321795184) (lf 96217938927759) (lf 96217938927759)) (node (lf 1531963) (lf 9371981929517390020684) (lf 1531963) (lf 1531963)) (node (lf 1892579) (lf 972880885953790008) (lf 1892579) (lf 1892579)) (lf 3326223)) (node (node (lf 837756402512576650) (lf 12483231802) (lf 837756402512576650) (lf 837756402512576650)) (node (lf 125907840344261) (lf 124804636852246) (lf 125907840344261) (lf 125907840344261)) (node (lf 1941731) (lf 990910671586295896) (lf 1941731) (lf 1941731)) (lf 3244369)) (node (node (lf 3154485291) (lf 112160790216780) (lf 3154485291) (lf 3154485291)) (node (lf 114912724082829) (lf 140752723837016) (lf 114912724082829) (lf 114912724082829)) (lf 132507057660081) (lf 11543830572))) (node (node (node (lf 598057) (lf 1135006071070359604) (lf 598057) (lf 598057)) (node (lf 417827) (lf 8855464071760653877294) (lf 417827) (lf 417827)) (node (lf 1108004270019068102) (lf 7969822192339821985828) (lf 1108004270019068102) (lf 1108004270019068102)) (lf 141304224522429)) (node (node (lf 1543675923) (lf 15302115428) (lf 1543675923) (lf 1543675923)) (node (lf 846779546229620890) (lf 1035945568885194836) (lf 846779546229620890) (lf 846779546229620890)) (node (lf 57731273252903) (lf 8117540271112959230008) (lf 57731273252903) (lf 57731273252903)) (lf 3227941)) (node (node (lf 12013887651) (lf 138552290541646) (lf 12013887651) (lf 12013887651)) (node (lf 127008023109831) (lf 124807187660848) (lf 127008023109831) (lf 127008023109831)) (lf 7315693645) (lf 3506533)) (node (node (lf 26941055131661) (lf 1080981568917209174) (lf 26941055131661) (lf 26941055131661)) (node (lf 44535523139599) (lf 855787292689154060) (lf 44535523139599) (lf 44535523139599)) (lf 811059) (lf 1106004))) (node (node (node (lf 1646761) (lf 113258623828046) (lf 1646761) (lf 1646761)) (node (lf 101716973625493) (lf 9371864826031473524794) (lf 101716973625493) (lf 101716973625493)) (node (lf 119311374549144) (lf 1153022670817132582) (lf 119311374549144) (lf 119311374549144)) (lf 141304358887615)) (node (node (lf 1243039678052057092) (lf 138550008840236) (lf 1243039678052057092) (lf 1243039678052057092)) (node (lf 516143) (lf 8855473100950141190230) (lf 516143) (lf 516143)) (node (lf 57731273498665) (lf 140751985410136) (lf 57731273498665) (lf 57731273498665)) (lf 3473717)) (node (node (lf 3154452519) (lf 131956697071716) (lf 3154452519) (lf 3154452519)) (node (lf 13490512069) (lf 1044959920468590648) (lf 13490512069) (lf 13490512069)) (lf 7584211047) (lf 3482023)) (node (node (lf 130304812884133) (lf 8855220876281263800364) (lf 130304812884133) (lf 130304812884133)) (node (lf 8781587041621250719886) (lf 140750105985038) (lf 8781587041621250719886) (lf 8781587041621250719886)) (lf 8121131109) (lf 17046683653)))) (node (node (node (node (lf 1138823) (lf 1035922481221517356) (lf 1138823) (lf 1138823)) (node (lf 131404458762415) (lf 8855401020266358947884) (lf 131404458762415) (lf 131404458762415)) (node (lf 1080978823360086160) (lf 8560262109091584475156) (lf 1080978823360086160) (lf 1080978823360086160)) (lf 1040503)) (node (node (lf 9887797121270128132100) (lf 117656670634070) (lf 9887797121270128132100) (lf 9887797121270128132100)) (node (lf 466997) (lf 1135009369001230394) (lf 466997) (lf 466997)) (node (lf 6376104025) (lf 1153035865627951152) (lf 6376104025) (lf 6376104025)) (lf 3260681)) (node (node (lf 14563877013) (lf 126455917625396) (lf 14563877013) (lf 14563877013)) (node (lf 4765294659) (lf 1022413882368851988) (lf 4765294659) (lf 4765294659)) (node (lf 1080992018976014504) (lf 972886377472131142) (lf 1080992018976014504) (lf 1080992018976014504)) (lf 3227973)) (node (node (lf 7046897705) (lf 95668115800110) (lf 7046897705) (lf 7046897705)) (node (lf 1663115) (lf 140752723689542) (lf 1663115) (lf 1663115)) (lf 1974385) (lf 3473789))) (node (node (node (lf 1155205) (lf 1135002772535476270) (lf 1155205) (lf 1155205)) (node (lf 132503030849709) (lf 927837186387722286) (lf 132503030849709) (lf 132503030849709)) (node (lf 102762974726248130400632900) (lf 1153018271965249562) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (lf 1007675)) (node (node (lf 113811198828687) (lf 1135039055815114759) (lf 113811198828687) (lf 113811198828687)) (node (lf 94905178124557991190806554) (lf 1080977167783460942) (lf 94905178124557991190806554) (lf 94905178124557991190806554)) (node (lf 57731139018789) (lf 7969849224932702535736) (lf 57731139018789) (lf 57731139018789)) (lf 3277077)) (node (node (lf 105014031999119) (lf 13690896460) (lf 105014031999119) (lf 105014031999119)) (node (lf 1026932878448541828) (lf 1022413883442593828) (lf 1026932878448541828) (lf 1026932878448541828)) (node (lf 1958091) (lf 1153049062452035672) (lf 1958091) (lf 1958091)) (lf 3490133)) (node (node (lf 90067113590792198824411146) (lf 963883580558852174) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 130306960662733) (lf 140753059471464) (lf 130306960662733) (lf 130306960662733)) (lf 141303419117745) (lf 12080685108))) (node (node (node (lf 1253511) (lf 963872583764852794) (lf 1253511) (lf 1253511)) (node (lf 12550824099) (lf 1080959576134516782) (lf 12550824099) (lf 12550824099)) (node (lf 1108004270018969750) (lf 1153035864822644772) (lf 1108004270018969750) (lf 1108004270018969750)) (lf 1153060609204256988)) (node (node (lf 10134659219) (lf 16912728188) (lf 10134659219) (lf 10134659219)) (node (lf 139100906021037) (lf 1080989262411497556) (lf 139100906021037) (lf 139100906021037)) (node (lf 131407277777095) (lf 1153049060304551992) (lf 131407277777095) (lf 131407277777095)) (lf 3309863)) (node (node (lf 55528894341157) (lf 15435874388) (lf 55528894341157) (lf 55528894341157)) (node (lf 8486466157489772093574) (lf 1022438073504071728) (lf 8486466157489772093574) (lf 8486466157489772093574)) (lf 7315497005) (lf 3457383)) (node (node (lf 11068532859376786292748) (lf 1080989265498603620) (lf 11068532859376786292748) (lf 11068532859376786292748)) (node (lf 52232104501263) (lf 1153035863212032012) (lf 52232104501263) (lf 52232104501263)) (lf 2007267) (lf 15301640199))) (node (node (node (lf 1812045835) (lf 1135020364721520718) (lf 1812045835) (lf 1812045835)) (node (lf 134702859460773) (lf 9298086856935755857978) (lf 134702859460773) (lf 134702859460773)) (node (lf 14765670602) (lf 1153040263003439142) (lf 14765670602) (lf 14765670602)) (lf 140754603065534)) (node (node (lf 98966046916740) (lf 112161863598126) (lf 98966046916740) (lf 98966046916740)) (node (lf 8523341883) (lf 9372026971011221946454) (lf 8523341883) (lf 8523341883)) (node (lf 66527500754985) (lf 7674728344649111994430) (lf 66527500754985) (lf 66527500754985)) (lf 3424567)) (node (node (lf 127005338427555) (lf 131956831289446) (lf 127005338427555) (lf 127005338427555)) (node (lf 14027399365) (lf 124807321976894) (lf 14027399365) (lf 14027399365)) (lf 8523735143) (lf 3424627)) (node (node (lf 8707655931444491223180) (lf 837764094328520748) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 1712209) (lf 1153040261392826382) (lf 1712209) (lf 1712209)) (lf 8389566549) (lf 102265185673274)))) (node (node (node (node (lf 1204363) (lf 1144008872278605868) (lf 1204363) (lf 1204363)) (node (lf 8781505959783715651750) (lf 9298194935630231552044) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 1761491) (lf 8117360108436166410262) (lf 1761491) (lf 1761491)) (lf 17114783975)) (node (node (lf 918813498284261508) (lf 1080989263820882020) (lf 918813498284261508) (lf 918813498284261508)) (node (lf 991289) (lf 9298086866831360507980) (lf 991289) (lf 991289)) (node (lf 778321) (lf 1153040263674527792) (lf 778321) (lf 778321)) (lf 3195149)) (node (node (lf 155032951603210) (lf 139650057355316) (lf 155032951603210) (lf 155032951603210)) (node (lf 14161600707) (lf 1022431474555158548) (lf 14161600707) (lf 14161600707)) (node (lf 893003) (lf 8117540284307098763344) (lf 893003) (lf 893003)) (lf 3227975)) (node (node (lf 15637749927) (lf 1026922980225876026) (lf 15637749927) (lf 15637749927)) (node (lf 44535388872717) (lf 1044959922079203408) (lf 44535388872717) (lf 44535388872717)) (lf 13577312605488510795824) (lf 3383707))) (node (node (node (lf 122887) (lf 927840488210939956) (lf 122887) (lf 122887)) (node (lf 1080961229026328744) (lf 963865983540953134) (lf 1080961229026328744) (lf 1080961229026328744)) (node (lf 52232775721031) (lf 1153049058291286042) (lf 52232775721031) (lf 52232775721031)) (lf 1711436586065756252)) (node (node (lf 7600842271574581174406) (lf 11544018988) (lf 7600842271574581174406) (lf 7600842271574581174406)) (node (lf 103916399648923) (lf 1026933972792016974) (lf 103916399648923) (lf 103916399648923)) (node (lf 134705812644037) (lf 7969876246530466807864) (lf 134705812644037) (lf 134705812644037)) (lf 3227927)) (node (node (lf 855771350710796430) (lf 138552156323916) (lf 855771350710796430) (lf 855771350710796430)) (node (lf 56630687948871) (lf 1022435873675477028) (lf 56630687948871) (lf 56630687948871)) (lf 1663147) (lf 3408225)) (node (node (lf 11611234443) (lf 1135020366399242318) (lf 11611234443) (lf 11611234443)) (node (lf 130306960629901) (lf 8117360102938608271372) (lf 130306960629901) (lf 130306960629901)) (lf 9445818464107209818288) (lf 12483338298))) (node (node (node (lf 1253509) (lf 1135009369605242938) (lf 1253509) (lf 1253509)) (node (lf 29140480991253) (lf 1080962874132299828) (lf 29140480991253) (lf 29140480991253)) (node (lf 66526426882133) (lf 7010555472807673069606) (lf 66526426882133) (lf 66526426882133)) (lf 1139544861982818492)) (node (node (lf 10403111059) (lf 112161729380396) (lf 10403111059) (lf 10403111059)) (node (lf 138551150198964) (lf 126451891093588) (lf 138551150198964) (lf 138551150198964)) (node (lf 135805189808295) (lf 1044939579771912254) (lf 135805189808295) (lf 135805189808295)) (lf 3457325)) (node (node (lf 125905692565667) (lf 17046683732) (lf 125905692565667) (lf 125905692565667)) (node (lf 5973286983) (lf 103366441852984) (lf 5973286983) (lf 5973286983)) (lf 16175177901) (lf 3359083)) (node (node (lf 95119232770189) (lf 1135033560538775654) (lf 95119232770189) (lf 95119232770189)) (node (lf 114912858300559) (lf 1153049057351761932) (lf 114912858300559) (lf 114912858300559)) (lf 2023635) (lf 15436144742))) (node (node (node (lf 10403029131) (lf 126452763508820) (lf 10403029131) (lf 10403029131)) (node (lf 9002839869819446395028) (lf 102262635135034) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 14094516378) (lf 7231952435987167510576) (lf 14094516378) (lf 14094516378)) (lf 141304291885296)) (node (node (lf 118207768879251) (lf 125356003328046) (lf 118207768879251) (lf 118207768879251)) (node (lf 140200551866543) (lf 9298240003512342544486) (lf 140200551866543) (lf 140200551866543)) (node (lf 108807456308923179341512744) (lf 972881979425620030) (lf 108807456308923179341512744) (lf 108807456308923179341512744)) (lf 3391803)) (node (node (lf 1035923583082487942) (lf 16107110512) (lf 1035923583082487942) (lf 1035923583082487942)) (node (lf 15638077641) (lf 127558584074344) (lf 15638077641) (lf 15638077641)) (lf 8523735087) (lf 3375481)) (node (node (lf 1433647) (lf 9297996777246626889772) (lf 1433647) (lf 1433647)) (node (lf 7583965261) (lf 6789140490831622602772) (lf 7583965261) (lf 7583965261)) (lf 7852433461) (lf 131951999623280))))))
set_option maxRecDepth 524288 in
private def p25453 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x5a274bc587080a16fa74ac587081616fa748c4ab0af6186c7484e3d8bea06cc37ec2f90df91e4671e87909d2713a42dd4e9182e2134a37ec57f0c7b18cc31e468f8d1e1bf2620c5f50a9a37023acc1bd03ed1b7e3b786de8df70bbc1248297095215ec30d817118820a3427486fb09a61c4c3ac4dbd8366391231fc6330c7d358e0d98d6299bf07642a0479d8b0616ea31ec63d1b7a1e7266cccd919bd1cb63b7872c9d1f0bcc176882099b312dc66c4e8d8f361a3418a4dfd8c6637f431e4e8b889217a23a6c1570e991b760ab86dc9d13393c741474d8aa212a42fe8249052e12ec377c2630e9a1dbc3774e8783623912742c037007608dc0dc81f68dbb17f42548551045606bc25d81d50e961e1436e4e7b845639ea741c249052e0a326c4cd890ba539be737805098db0144737809898cb00dc01d85bb0a7207da620c03b007a310463684b718c93a062c184e29cff35fc3844e7d890635d273dc1af040d1d562468d6e8e571d543c2872a9cf31dbc3a64e778aee134234ac77d0d2a0142397c72f00a139860288e6102b139d63a587850f2939ce109817a9ce3113409e46bb8f161aea3bac7930eea174a359c78d0d6539be34f86929cdb033c07e4e6b8226041237bc7850ded1dde3c287770ba51bae3c986ea8d4f1e2c3534e698eae1c0a34fc78d0d3d399e34f878d0d79399619184369cc701440ad8e618d9a1a4a397c6950efa1cba72fc047044d1b3e3be86ce914f229445380709cbb03140384d4d9a9a0c5272dc11900e1396611b8589044506360c681589caf16441c886791cab177c23b4e53837600aa320c5550c81394612c82571be1359e31b82f71acd1ce63c287388e0b1c4c3824e4f8df21d5e3b787569c9b117469a4d478c6e0bdc6a34e4b8c6e351a3cec79d0dfa199631a86650b960ac2724cd7f0f1d391e23f85df0cf1391631b82e91a8d390e06584191c8301bc1224e3f9bd215026ebc54b1bad38f63c9873e9b8f12ac6e34e3b8c2615dc3314e398c6a359a71bc0c3017538d629d85e308f938ce19f84d09c63069c1564e2f880a0fba716c55b0d091b163c586c48d2f1a5c0284d458a7e071c0e48d449c570e040384e2985fe19da347c68f0db5389e2ae85b88ec715c4331452b8ec614aa712c5850ce1388e2af83911c0138862ec84769c3f18843384e1d8bce386e12b82591be737cc23f46898d121e4270cc3fb0b3d385e0e185409c2b0e1c709c0b707e138460e182ff0b260b242f086788cd318d43344e0f8afa19a2706c5850ced1d0e3c887930e151a2e34587429c17164c33c4e0985a2179c23c446b8ae23792233c46700da11aa120c3010cf108fe1208067047d381e31986409c0b029c1f8445785e218ea228c4570bbe1142701c57f0c6a185c17d86649c03161c2a04dff87260e3c015463b8c6a18ec6fecdcd1bf718d430985770cc9135625584d49bf312bc2c6834f0c46139a6fbc3871bb919162fb86448ec3067c0cc84c68ebf1a3c3af852a8dc314ac10387610f261b826f9c3971be537d6046812b1be70e540154df1871a0e240154def85ae15a40fa4ded846216726f5c4eb09a5372e6e587a29bd312c4259802a9bcf185424a86628e4f1dbc3934de58c2e198a6f1c59d1bc31e443c987689bbf352c3b34ddd8ad636b26edc5711bb318d43324dd78462167a6eac4ad0c0215842634dd38c6a0bc43324dd1845a167a6e7c1291ab137366de879c8cd718d40d7866a9b971e143aa4dc9835e08b41034dc7867e13526ddc3f70b3d19ae179822b0cd636ec1034dc58366093415b4dc38a8e3706319863c9b7f107422346638c6a198a6dec79f0f1d1b8e3b786e29b771b8c3b787a48d2f1d9434b4db986320d4a141c03b0332051c0b4427984f2176c1414db78096066c1098178813b00dc0f3809c81bb107c23c40db81ba036c2f44db584a20b226d9c5e10bce113a6d8c039022a01c226dc4db06ea369226ec4af09ba15026d7c14702cd36b60de85409b4b012c6d24dab860a164c1844da9837215ac6d3c38b0a8136960be802906a9368e2d884189b4312bc30f85e89b3f07b46cc4d9d84d60a8a6cdcd99013e15ac0fa4d99806e0272366c78d0d99364e0258d929b2f0664025814702f936561098d909b2705f400980709b23012c0cd817e8003002c001800100a20d04348871b8f161c6a6c7c5610c0219626c6c51b0c86362e3c7868f0dfa1dcc15885270ba5146e28d85210ba60ac46c4c7770f0a1c026c3c06508d1361620e845d088d360e2ca83f49b03048c093802a9aff1e7c37e4d7d8c6a093430b82b71aca199220acd71094d10462088069082935ee0e381c91a87350c23f4d79869200aa6bbc251050135d622e84a6898b12b42624d73871611f2388c1b105691a3634687109ae3352c39e4d6f883e35b61c884769ad70e4423f4d698bf2155431e4d678c2e199a6afc2b30b8a357a6b2c7a10dff1e4c37f4d6384960ac26b0c3f9094d357e15a85210c7935760948d5b8722356620f847e854f18d42bf81af0cca14ac3d087930ec10a96153806b0549355e2f685530c793556230860f1aa717cc6a8c2a10c59353e115857f05e60c543328d4d8e12352e3cf879c9a93107c23b4d47849a0ac26a2c47d1a871094213802a9a83123c1c2833f07b134fe032806b0489143e0d981b113e11436286806f0a1d) (q (ReplayFast.packedGroup 6 0x45c07c4f7f8bb60b3a7becdcd1c0d3dee6e6863e9ef31acc35e4f778b1a15027bac60305aa094432c8533059d3dce2f6863e9ee3153c25e46a38d461ada7b7c06504853db630586669ed73dac568846315e53dae230845d15c93da62b482d70cb1082e0b6820a9ecf154c7034a7381be041a535ca7307f229aa7b2c5690cb13d8e0a984ba9ec316347afc623069e13827aec1570bfa12ea7adc57f0cd13d6630186589eaf06e40fc4f55837215027a9c59305fe19e225ec32709793d460b182809e9f0a7c3164f4d9bfe1502766c6051d993d2e75782ce9e93188c2f44f078b1a3c1a7a3c5631e8b18142624f438c36184457e4aef8c3618745774f41821e041279fc163098d3cf60b882069e77372c7484f398c3605c47488e4f9c9e0a326bec5811af93cde27484e29e6b17e431f4f338e9618b2798c6950d553cbe037806b08e10ace12682b29e5b06740bf4e3f825a04ac1638e3e9e5708ac18a4f2980ca1062793c25104f93c96310867883df07bc2a04f2382c615942654f2180ca11c278fc56306693c7616a865e9e3716542a04f198e961c0278bc41d086d3c560de82c89e2709442f44f1183860c2a397c36b032e100e39784029e1f1e8434486429e1b15342fa86429e1706f46da4f0981023662783c34f07d53c1618e83309e07187c2c586708e7f15546e0473d8e7e1cf43448d4b1e03190c77fc5190cc53bf6274833b09c13bee2748ef988b618a277bcdcd1b813bd60a581648f331cdc3cc4ef386320d42736c4871d620fe473687989de3370472482b29ddf067c0bc4eed8ac2180432b4eeb8f0a18a4774c7210efd0cbe2b1832f09893b9e14a827a9d9315847644ee5810a02e2771c6890f013b8606f811102093b7e08c846e9dbb04642384edb8356144276cc5ef09da18aa76bc1ab0a293b561118225038205f2769c1c305913b467508ca49d9f13b46e2c54f1b893b360b1827a9d9715543214ec98c021312763c5670cad38de0428e369d8b021405d4ec3870e0faa760c5931c3d3afe2c986769d7b12e475dc4370e6e1d3a758c4871d53154c3214ea58ace122c32b477d87f21df273bc0c5017d39ce2c88e1e9cdb1a2c2534d75890a35d2719c1a90a2137262f884630c51371619384b89b3b11843144d9b835214526c6c0c3017d35f60d7852a87db14dc1f64cc598ee133c68c4c6998d2133c6624d6386320d526afc5910ce1353e22f862898db00bc6364d418c6636323cfc0471d611e4e2568ea48a3b00dc6cd451b8a3a146a3c6c6331abd1e2e31a8d4e8f0b1864719466b8afe19aa3c1c2f71af91df62bc8d408ef712ac75447798c6e358a3b9c0411cd91dbe2558e768edb012c73947118c6e1c420c6c0330319190631986408ecb15d46e4475185ea37123a4c1a31b390ad631b82b4897312a425c40ed806203b2268c4ab09a1056e019815a82b300cc0ac4329806a0ca204bc02f012d024e0178092812b00bc04a4099805e026207ec04101f902a601f80a8815b00fc05640ab807e02aa0b9c04302e503c601880f081df00c40774343808a0d0a1a0c0450681199e31a866689a712ac26947338f261cca3a2c7930e911a6e3cf869a8e431e7c3a846f38f3e1bca368c7650da11a8e3b286a28dcb1d9437246ad8eca1ab238fc7650e411c5e3be87168d7f1df435f46b58efa1ad2389c77d0e3d1bc638986f08e6f1d1439b47298e8a1ca2295c76f0a551d763b7876c8e971e143c146ed8f0a1bb239ac7850e691c663c2874a8e0f1c1c38c475b8e0e1d72391c7070e451cee39d875a8dcf1cec37346d78e761b5a369c73b0da51c563c687148dab1e2c36a45d38ef6174a36cc7790ba51a6e3b985d2836f1b640db40518d36014234cc69900a11a4e34980508d231a440284eb9864e153c2fd83ab012207ec0a984bc9bd715bc2558dea9c1f18d470742b18c6e0ac215bc637056d0ace31b82b28c8718cc3214d578c66355a25dc4a9097512f625484bc8477157c11d4e6b809239aa71bc0471c6d3a062578e809d3b101474e4e978aba3a5a72cc1b91cb138a62c98e28813b031c04e4761895a1d826dcc04d1b7137be0de8dee9bcf15f46f34daf833236ba26dc19f09b53ade03f8d9e82f3012c0bc417b809605ea0bec04b02f90606025818086ab01341aa4353809a0d4a1a8c04d06a10d5e026835682ff012c0bf41678076059a051c0370145027e01b809e82a312cc0a8432189620c8207bc03901ed03d601c80f4817b011c05e44e7895e139a083c049020d04260248108821b0124086410b8092042a05fc047017d02e602380b88177011c05d40a1806e0282052c03701490416024810481f300e407c44c7895a131a272c4af09c9138e25784e289c312bc2704165807605920b4c03b02d105ae01d816a866700f41994331807a0cc219bc03d066d0cd601e8334867300f419c4d698c6635a2264c4ad0991132e25684ca9d4f011c7534e9980763a62742c55f1d093ad62308d349d6714546534eb18172021c044854098f731ec2cc8c74863f0d54258831f0bd13ab62f480e91d593abe29e81c9038e17a4211c421084600aa756c53d0a76023c6f44eab99660c4c6474ea98aee134a753c0c507be022405d4ea5896614f40b481f69d470e141fc83da847708ec74a4ea18626335274fc11905453a762c38e9b870e0fc274cc0590036) (ReplayFast.packedGroup 6 0x6ac0d18c7b1cc63fbe6958fed8b3234f2731c043093e34b462b8143120213ce01984f309d6398a418c007012e08bc7608e730e923fb44188d2a9fdb127c24e8d231fd704641554bb985561d22418c3fd11f11d261898ccd093e3a82003ce730b2e1aa40034717883e113a354c06f00ce105a003c097062639cc2cb8411046208cc11782291c3e14e42968ec1000e105c1b8837d08a23e74750816f893a334a003cf030b2e0194064800702de01d45e68bd111b61d240fb40078192031403483990b2e2fec5dc849901322fe435083b50e2e2fc428a8bfd06ce31b400388310d3b13ac194416f819201a41cc803f01521aac354869f01322f7424c8bdb076a2f4c01a869506ce14545ef40979d8239cc7818597012e10447ef8399194a127464f837d082e019c06280c917d62f0403a80950d3a1a9c05580a907ae32541a9802902f605ba04bcec11ce63c0c04b4fe981be39aa7f3c29702b13f9606b80f49bc7151c6f14097812e3f8e6528eb3893e325a04bc597047e073404b824300de01ac0c181a90342066c200849f1a5a315c63a80330086339c0f38eb317ae02f4011807306a6024c68a86a11fc30d8434a4401839a34ac63c83ff0802010c6368cf503ce2f7204bc06900ca031c0618eb31a562f745fd83fd07fe01d404b80aa9d6710e424f849d17ae2fd4691807501261a8434e86bf0d4e02ac1eb8d1506a611340138c2f0ee603d460a416f845e165c20883991fbe3184021816f093a327c1be841700ce03140648beb1782126403a802f012a328c35083b50d2a324c1b38eb29fbf032c20b8fdd80de090a7edc5470bf237027ecc5310a7e07d27ebc5690c06197a1d7c3af077615027eac38b078d3f4e36a817281cb03942f44fd1819e03ba352c14b02d1013e02781590da61ae43528fcf81da00240494fcd81b203d27e5c0d101dd025e7e180969f930d4c28184169f8f01fc04f4fc580ea02ac04a8fc38d3e1aa27e0c0ed1ef203f2056c07501593efe069811f01fa1afc3634fbd80ee024c08f86c50d393eee03e80c1017519966a58d7f0cc93ee638587090dfe352c3324fb78c6e3ed429587030f4a19927dac5c70b9e3ece6ec8faf9aca0ac27cdc1a102d1378e6f186429f2737fc7bb4f838346059a757c249052e098a6dbc5f71523121431f4a8f868a034c35586bf01f90a8e20285870aba36dc2de81ab1f3a0e1c1f58375009a0fc41518f4b0a82021c10d8f930a263abc5488a8f078e0f040608d631f5e3e62547c587080a0e1c1f8855d0546150410d83eb1b6e16f40d583751f26144c7578a91151e3e6c1524733886e1ccc3c04a918cda0c1a547c4810b0e10142ae838707d60fc46db85bd03560a8c2a080871f3a01347a58f990376161c202855d070e0fac1f88db70b7a06ac1ba82a30a823e4c2898eaf043606b42748f83060e19ec14a8a91151e2c0c50e86411f6339247434a91952217b431f87950e963e8e308862a95232a445708e450c2217c47d14f958e9618aa757c04d070e3d2c16182a51f2a18143368eaf063d3e4e2c38405070e0fc42ae82a30a82086c04383eb1b6e16f41ba804d1e960d2c2818f93018202e409a8d431f5f06ec6cc4fa39e3218aa7c7cceb093e338a788c5191bb13b0e2e582b09b6f161c202838707e20fac151855d0b66069c0618f850a8206ec7c78db70cda138c788434580f602aa151c387080a161c25784ad054606ac289837507d50a8e2ee84af0966175c202855d070e3d2c2c385bd068a3a7402380c3042a02cc09b83eb1f323e8c1514345870e3b0c1a283f09f5b04541404fab895a12c41e2836f06690d162ee84af070e030c10a83450172358c03e83c49f0710141c385871f060faa7d4cb931696133c5d64fa7818608543cf473b8da61a62280c6990e7614027d2c06d00de0aaa7c4c0671f113e8e2ae84050b0e19b41528f9b1e2216f27cdcd63009a06ac1ba85130c0a3e927c1c04d099a157420285871f0616f40d583750a263e6c33682a50c0a3e8c6b18fa5863e099c2654fa39f3a3e8620f84529f3f18342f6862b0f0e1e043ab868909a214646e04f9d82220aaa7cdc4050b0e15747c185bd099a0dd40d58f950a253e6621184529f2f184c6fd8dcb0edd3e561c383f1095a01347a582a5055618140328111022a3e541a48f970bc2179c2294f979f2e177c2a0808704361e7c1838135038e03a40154f978a82086c75783069f2b0a943028d6306aa0f14265802302c636627c1c1a71f063e2603282aa9f0716cc266855d080a161c7c18f11834e0e1c33683f1042a3e141a28d63078a076c03e854101723c447c3c06d0555358e1b78d62868b069c02683871e960d241a280710222114c2ec85e70bc63e1c7c48f93866a0f127c1c1a7080a15741c3858707e208547c28f831bba0c1a7c1c4cd1f053e463a587a29f0717742eb8f829f1f150410783071b5a08f27c6c14302b13e2e0f281669f1315041f881db1f093e1e02684ad098e15042f4814907e2021c2114f85842a030c11e4f838546085474d4f4b807a00dc1e242a3834e01341c3830706160a8c78885411bba0b0c15d82c7047a0c7c02e8f4a9e2312c42f1835507e204dc22942a3834e0134031806900da0dbc11e82a3078a36b40de82d304a2026c0f28de90502036416742cb84a20b3c78882ca9eff06f47bf8f689f03))) (q (q (ReplayFast.packedGroup 6 0x404e17890119dee3762807c34f0c46113a806c38507b1402e6e781290a7e0b427ffcef70cc53dd627c862891b7185c46d89049bbf159c5eec48b0cbd236e2b88d5d0cc61e843448bdd120e1e8c3a587a50eba19842cb8f2d0d0a377c16b82d511b623cc118854b0542167c252862c9bbf363c47f84f90c163cb46ef86289abb12446ae88fc9ebf24241788d5d120a0a7c7af8d0519aa0c2c15281291ee9357624988f91aba23027afc9051212185c3428f5f0f461d2c6ef8ffea0131c143d48dd8a00f0e2c6ac5005825235aa801c39107d5400633d86589fff3cb43164f5f9bb237ec333856d0afa240424888f911fa3ffc2d88f5e9fff37ec3338901092223f41c88f069ffb095406d82809ff7376429282b09fef1bb43a5877704ca10ac3164ff58c563fbe3a5876a83ab08c40ea4ded8a9637b27f3c5851c3d3f4e7c88dd88e9f1d3c1d54f9989720e943a7c7290e9d3e56124869a9edf0bb40d88fb29ec70cfc6f384950f4a1cb41ec4f3f853e0ba47438e7f9cfe0c52796c9050be223ea773c5710a920ffc2cd4ea183620ac2715c4e9045216726efc46311f536963d287a31cf21d2c25d862b02a63b9a5eccbd90f4936461288d7704f634f608a80f49a33151c7034c7982c615940fa47458e8a1da263bcf950f4531d61c5847698bb13e425d8c310c5530ce27c84b898631d143c04bf99cf23d8a5eec5470c8a23ea5ecc75d0b392ee630b8dd8961f04a418549b79bbe198a4d5c41f0bd11d262b28f3e8e7712046b74645890a1912373c411083203141fa40ff804a007c07f8f988d970424071c0e301c217a2357c07d0182366404f8fbb01721a661c3859518c10f2e39186ae820f044c2268106878714b429b83c4877f0f2c29883c287670efc1d985408b57095c0e382ce89e706ac27945a58222067415444fb89160b8a279c01b00260464715440186fe10642d585a50a810fce30284ca87db0fb41f942138b1619e20b7c69902831b9c11a400782de0504036806f000e32941558ea082ff129469a4007828201bc036806902de001c2cb82430b26398c1558677021633541098c33051231e20a0c16f000e3c0c2cb81411a56129469a817f08de34f47f7806b00ca04646528243048a33542c981970cee084c200414182de2ed40038f030b2e05046528bef0196366c1cc84171a7a16441c386771b2a31e427d806b034211bc62e8d3509420db469c83b709e615040e6820f047d13ce0c58043176a165c27981ff18da2fe45ee44fb8486318412244f3808600cc0a184f302e61b54365869109f6056a0a0c16f000e3c0c2cb822f046608c47508ed719ea34f4152825d04d63174019874918f206746d2817d1a36050402283610e7606323a4c043028606342798fd30d9505fe7b7851482df001c4d589b7093e12740bf8499062608c41198f030b2e2c3c20b841902de16446af83871cc6177463088be82ff1d2476f8d2282df2c3c2cb841902fe01ac237816f1e5a3b5c5dc417f8b2e05fc28a846717730e6469b8c771a66010c1dc83b517b234341b38c6c961f019c032846f055605ba4dbc9ab00da01bc5dc806f00da26ac1be82ab062605ba4d5c0071e06165c4d5848f07fa26dc036806f1862398c4e882ab139a0a7c2788ccd06fe335a4dbc9ab079a001c781859706ae26dc20b80cb018a32541eb8bea936f26ac1fe83cd000e165c64b8d15093a12641eb8bf501863fdc05e8243047e3fd403981830342066c0d381cd17ae024c62b8c75199a3f9c35049ab800e165c4d5839907fe26dc6188b0f192e12746918bd108dd2c3e5f78b0e986301a40378243192e12741be8c9e936f26ac1ff80071cc63fec036810b136e0df41bf83711862331624e8c9e9863164c33b8e631e06084c24e8d37186234646628d90936f12744db8d229ff726ac1ff8399000e165c5878bef093a119c6914bef81961062587cc97093a10646c38c9e9357001c2cb8b0f093e127424c8ff50b2619c433b85dd13563ff423780651ff601941078d3f03ce2fbc6734ffd993e348c063820f17dd26ae2c986710bba19dc7318f03136e327c6918213041e0ebc1bf83711356331469b49b79cc601b4085859306fa0dcc64b8d15185e3fdc22283f3136d3fd67fa8ffd00d201bc1be8243192d3ff6237806b00ca090c7fdcca3192e3fe61dc84189feb327c6918baf17f13fce0378f6f80d611ba6c8c44513992fe6063823f04863f7c0ed806f0b222fbe1d78418961f2c3c7f94bd180d63dba587cd91000e165c24f849d09322c3c7e28b1517ea2fdc5fc8ff517dd2c3e5878bd717b22f6c5e88ff581960df420c8417075a0edc2c8854108de076469f4d918b2e3fdc11f8d91161e127c5e88bd703d207647ef83df0b2215027f3c6cf02863f9a6c8c0c30b2e3fdc121806f000e3c0c24f849d1b223fd27fbc593042a19da7facd9b082e0d5c6918d2d1a2a11bc0228361023234fc66681cd032e31b26c8c02f01863c0c2cb85910cee08546c8823f04860734037806b030606a40d0809908de31643508c771a6e050c367804302b613ec34a4ff3800e12742338c9e9fe3062c6364fbd86ea0d5a74dc5911d35398e2c983030ced31ee2478d34941b31ec2318461141931ee509845d143131862b58f5490630a24630409781a23ef2003c097046208cc1178ec11e06001c4188749033a) (ReplayFast.packedGroup 6 0x1b0407e4b1995be2eda58bc06d00de0ab256fc4ad095e2c5a56ccad909d62b7a58bd037209a4142567c4ad095e06ac289806d055923fe25684b31e59114e6bf86e8847312b425788ff04720df4567845286a70f8c1a94901922e13b448a445391fe08e41be903905b212b4259856908e23e04035811902d2114c3278bb7095a413c5b98b25168640f4313c2611229114e16c84ad096623fc11c837d207211c4035816902323e0425883350bae15a432b862708a62ce45b18b1916da10d44aa462796462e3c5a086271761114e25884ad066a14ec22983c903ce2974150890116ad29761898b509203189c1898b168c4f10d44884453a08e14f420c85b703ee027c03f8e34847323fc81c82d9095a12cc11c806d00de0dfc1bb82ad02d2240407c864f14ba2da43138b54847323fc81c84ad095e12c419a845308c62e2411c8acf8a1a16c481f85128473118c16c84ad09662eb4827823902d22b3c2db8bae959f2eb459f84b70a6a14f425685690b7607dc3278ba7086a1f645f18b2084730b6429a856900d608e407c85bb1642193c21a8ba688a70b6481c8453159e2e6c5b4862705b214d42b4904f047216ec32782a516a92da65b4864f176d2e6e47f84ad095e2e6a567c8ff207212b42578acf175a2e6e28685b1207d2b3e25684af12ae13b44aa4453896212b419a84af096605a4289845317122cfc5d684b712a9114e25784ad0a2611845cd864f12020ab40888453159e2eda5cdc461095e12b42898b690c4e2d5456782ad0222114a567c4ad095e2b3c2768acc96d312845d84b5589422db252eca5d1759114e2ee85e308a529762568b89167e2da45908ba7096e098421a8a5c92032edc5d7862716e523fe81c8569173623fc48084af095a14348278bb6920314d425684af0b7216fc11c83810a2523fe5cd903905ae0b6429a84ad095e15a43278b552082413c33d85bd046e08a447f897d122e24ac48082ed0afe0a840d98fb90629413e827905091ff13b4306891512ea24a447f857705da37646b28778a0a312b4257896f92ee13b44b7504f895a12bc826c4f109f225b2820cbb109462e7a5b2c0b107e12d5625684af0a1a16cc1c0851303562d545b684a316c92d56820831316a941062518b56973741043278b9b094a128c5d34b9b973612845cc504b895a12cc0d281689d7b153c1938ebca09312b42588334a08f017403380c901961e4a76dc4ad095e3b6c7198b2ea08b08140b74e898c360bbc74881711d111eee3db87bb00e1410e3d887b300e140e65f0864f095a15a44b89039095a12bc81e903f0a260e041bf9041975e12945d1503f847206ac597503d8a6a12b425885b90b762edc0f18b43096e2e4481dc3b506ee0cca81cc4ad095e143481b8bb697c714ec2f1847d16df00e45f14b4196822c8c1308b6ea06f12b4257903592e225fc2758978a067045407c4b5b96de0c4c5ad4b39967212dc5b14b5796da0c4c5ab4ff981923fe2818c0c9082540be36a869097ef049c5fb4f2d834605a25fbc1231bd12e5608d847e965f2dcc1898b5c88872e545d58443165d2f9e09a83f497cb14ec2f1847e97c7036403f8de897c314ec2f18476962b1c0c3718f3c91330e0480a48858cf6389243ec0cb082d2136300865e8e9315c43058dd88b4b18143a440e38082038c5f1452d8a5a14cc11144df8aca131226dc113089a137a071c04517e6038c2268f2c89870c6419a40e380862f9c0228bf309b62ff458a8bf701c601b4037836f02122fc406b8be10866221431382ab17d9038e58a8bf7008a2fcc0218be709b62ff4071810902222fb4313888508ba2262071c0e3004e035c5f084c30c0a0cd45f88433110a21f431384b717da09c45f244c381c6010c5f385a517da189c442884d086609845f88be509860cd258ac04517e6044c26fc37308d9038e0218be7008a2fcc58a8f2d022611341b98109004e038c26f8354a0430e441f84f2d9e5a2fda7cccbeb06262fb2799c19d02f93cb624e8bfa828f051c0b24eef84ae071c1644d7b89ce3bbc2704d5d899606942624c758ad607ea619c5ef186516be06380cb078916a62d785a90a8104fe0248047027d241e0948e1d11f123f647b82ce9183230448248f982520b4447bc53f1af5230646089091aba23e447e86151e5a118446dc2f11c720a7c79987a2918323e447e88db12063cb42c2861d1182090418085df1c1a241433d8461053e241c31687810d123ac447b8c750c7d3d7e1938f9891f323e447d4c75890231d247ccf5f120e36dc81089091aba3cb43ca878f0e96352c71d8901120a182c23186630c5215f42748f6111f1408631088db120616148104f5f91b6240c7af8909205b19ec7f34f5f8cc23d7a80ac11308e1386e2ad82d51eb11e16255878491b7236c4848e1b0602230270dce1b0bbe179c46d89090cf214e480a82d0a057164412050298d123f6a813c6431dc618a270dce1b0c222412812cfef0b35386e4828e1b11f20e4480a847ea0470cec1fb83ea9c37386c47e846111b624247968eeb1202187c2c5902184822302775c573095613c4775501f8222042a80ecee30c591c86390878e9c37386c46d89090c42165c80a847f0a7e14dc29d82cf0ce217a480dc6490d0d40663cb875d0b35405e0b68e829c371ec43d98e1b202b04a446042c58c4216446ad82c50cf1)) (q (ReplayFast.packedGroup 6 0x15f47b14fb58a463ed23c9c52f0f2542561269094a127162c8494bb98ae22ee282bc48b20ad3b663068ed8898306942604f8d830a3e32619c54518651e162bc87849eff0b5c7bf4f8b83423e2a3bdc6130ef54266309876e8edb066c3b647518c6e1d4247ac8c111e93e6e03e8f9a81c700fc07144c386de130a5abc0c116ad41261bc90488427187c1094f238c0a3c8a779c36f1de536e61b78db89b5f00ec6d750978b2a02dc113500985ee40246a3509583620bdc15850938c3e35ea848c22f210d423e1178e8d1fb53c3e7878bb8a0db0954836508d9dee2ee2845c22f1761422614f862a876331841d881f6a10f0bac73f87789eaf08dc7ab432f8a120cba842c5d511093d6616c8f58a1070a7c3c550818a3214847d9507f8716352272dc1a71cb541f60d4851684e70454139507b81920292260c37b098109ce13980da9d8b04c476285951dc93b160988ec49e8b05947a2816689b3067c26c8512a0f3157c2de5077818e414a83ac0c31dc941ce29c853f07e941c606483b91f8d41be06280bc811b02340458540a0db094c015506b818a104a834c587070e419e2ae854088a7092c3bc845304c941966a19063825600aa339c593060619ca830c25304aa37fa3cfc55d070e3a7410880c30f3d3c5e2448f16a0bf0e141d2505d84621cfc82dcde10b3d0896117859c843b089429c821ca0b315d410450578716159c23b85d90cbd21362b0884ca0ab1ea43344f1f9e3e0f1a829c07f1b3123e62f388f8a0a306cc3c150478b061382622cd4b1bcd0d460ab8c4483330cc4820831b07d5039e1a8819906a9039607380e4812b01d404a41df83be15021d7c3af013d0d8e01a83630d2d3eb603d8fac8d8b01dc01780410d221b1408f426fa08e03b20fec0c904dd07ce0f9853303f9413e1c08470a08f097415244c18982144a822c16509be05a2820c31906de0cc281fc077012940f63108d86a0730d741a0503780ea02aa7f8c0df02113f9603e80c1013d3f862c886769faf0df4237451d80fe14725cfc0d9173d3f3e0228fe084e3052c12d40db81b603d2133c27104ce17a25d3c69f174d368e1bf8da29f7306ac28941998b1a138a040c081010615020a3c199028d3eb61e980aa9f5704d47724fa983d208fa539c11314e53e6e0608d989f0f0f7c1f285409cc30df420c4d878b2219e23bcc2eb0ef12f9e2f68dc097670bb40d886649763185c17882971a9a37625d6c2d91fad0fa62c88be70ced0f9e1f383e90a81084610882190a812eae068826101d92e7e08b80f496fb01a46c34b7780f602a2139c27320652d86301860102d12d160fa81fb018e027a599cbad093a2eca593c0851bd12c365868b60962313c456a496d86fa11c211cc96d171e0d8c5cf40f18b661432039c23901e201cc5cd41e5818201f405c4073847203c45bb82390a7a15a403981e503f606840fc41e58ad208e4039806b00ce175c32f8bb11f8e0ee42388b5480e715a42eb82390cbe03c4039805503ca122c7e341e580ae00642b485d7047214f42f284ad096607ec5a4816880e712b42b485d7047203c429e85e509662ccc0398065018e3982039c569047203c45998bb1175614f4796807103ca15a411c80f1096212b42eb8bb1066a2eac29e8f2d0bca12bc25981fb02d209f406c810f022e37a4039808516c22dfc5bc8b7d16222c9c1b68197006a00fc34886a7015207fc144817b16893cb601d803703f52ec65d580f10ad2175c11c853d0bca12b4259805b00da01bc5d88b3303ca39860fd81691f9a09f20f2c1e516de17942eb827b12032dfc5b08b0d12012cce29e85e5095a12cc2eb81f903ea2dbc5994bb1847203c45d88b7796c2179429e8239059e2eac2b485d70cb22dfc56f867b046e0c3c1838b7697c701dc0494bb1847203c45cd4bab81e215a42eb82390cb212b4257850d0b662e6e5b08313169d2da625684b31f352d2e08b8470969303d413e4b3384fa05a2590c10f1fc92c7e181867896370a245944b0d9636098459d40f181e21f7625784ad03563e1c289426f8772027a078c0f10ad2175c11c86590cbe2e6c29a85e50fba09bc2de81a703ca2c2a480c4ad095e240448d4b0b854a3eb41554033806a00cc59e496d86d60d9c5c347e782863982137c53d0b6e0ee40fa88ff04de0974064809f00fa3f1c58d8b4f16662c44018819501a200fc07686b10d6e1a9c34b834506b20f3481847dd84722dfa3ebc1151f9913be7c88dfa81e315a42eb82390cb214f45cd84af096607340fd81f9034623fc13785b7046e09740bd80f1055604645b48b1f06d612945c48b4b161a010c0c5839f18d903c62598569047214f40fd81a3095e175c32c8b9b03f208dc0bd88ff04ba16dc137853b095a12c40e684ef07323eac19a835906f203c45bf87d7094a118c5858b490fce3fc23ebc4af1f522d2c58687dd1fe113be25684b1066d03c65bf8b21006203c435b86b3095a12bc27789710fae25b427b869689df2eac4bc87e709de1a5a5d5c4ed09fa1f743494b1f973a2c7c5c38b0b16920d9c021818b0d2a1a4c3508ba78d663f3a5cec031006a2c725cdc23917332b7c5bf4b7b84de23fa5b6c1a705552da65cf84a517592d5e03e80bc96ab2dec2528b7c968316648224b3f967e2e6424e8b9c967f129424f8baa96432c842528b1e967304641b984709647) (ReplayFast.packedGroup 6 0xde42385181811a44628bfc78121b945f631086749fbb01a47ee517b8b2636a28bcc4310f29423e150908e9c8f0c040948e46a2ef17c48bac74b1e9d2fe62028bf8a14f06cc8535149a2921dd28b9c5030b7945c63108240a23b1094213911d0a8138562c284051c291cce2f887331e9d45be2028387078945b61968f22a2d723148b4c3031b0d36d616a8db4a2cb459439b5167876607e278ac2d71e29459678c8f4ea2c708ac8434f959f2a3d3a25dc2a109751bbe82783810ddd3e567ca877ea2c30bfc7694f958c223e528afc58b09c13d562b480731ea9438e11790e299c7338c3278d1ea2bb0de419c515b8c422c7a8abc22f22ad3aee24184630be230cc27c8ebb1cf217243c38628a2b30a8484851578aea167a87ac03d0076132a867d0cf21e936d617f8db4a2ab18842274ebb8be20c9c75d8c329ccb39841be8f20963f164c58f44c58be21cd43a586310c5a13a42e48e6509893d3e3088f4e962f2c5c76e5153883a45328a8c4891281453e22f8d4f227e10da795c2ef1e550c2e2c4830aa29b18cc174824d0c3a146c6c58dc0a29714ec2f45137849a17dc89b4df384a637ca8a4c5270b9e0ac289bc41d226d451e757831502a608a40fb42cd85a20b3412882e4865312dc194514586d61a528a1c32720bd45062ca83f0a27f13a419184c4961f2c3c877513d86163c2a89dc1c305fa0b3289cc2511b212c3e5878f0a8dcb0e142954235846a1b9436050a7a14e18fa890d121068944de30e8d40a26b012c02684e6a26714fc0fb5131931e08ac4ca512f8c220924218512d8c0a3c4a3b2c1710ec9134e2b784f10c1a134a895c565099140be2c98f24849f0a3c148824f008640bc0b951298ac61312893c0d101d9082e2c5861f0426138c173820aa24b13c4306862aa2470bbc18a512186d63cc288fc39108f544760e281c10055446e1fd905ea233039409751178722384a6c4c637049a3a1c30e8d88a22b0e5c1ca906d0056057413d432f8c0a0cba39bc2e905651b6621b87370db1353e2f88d4ea1bb17c486e51138ae6442a888c59507221502619c3271865443e2ca83ea9a9f183c6a746ef80d6145a25dc54b02ae13e462e84bb0b961bba886c54509f2166a885c3fb0b351d162b984f90a8a0c9c1fd8c330e8a166a884c1ad1c892d160b190f700462d12881c5750dc61d743b291031bd9441e07d8458a20b1b8c3ae82070b3a440e0b68f36a20306cc1178e7f056142c627485a49fef094c8584c0d8b16187c27144318be23fda217c431085e3032872ce7f1c8942c60dd90b0863b0c7487b43b1837243942b581b9095a3c8c0b183b0a1cb12b42b28f2321ca43da87fc2311e7d05460e0817702a143f601d803703e543ee2c584e2a1f305b4271439b8736167a87ac3f321ea131a87bcf230b4a43d61bd83309ea318147a850f38ed61d2c3184da78aba369a878c6231d01439e14f83149c7f01ac032823c9beb439c0ae8df51c7d302e0d3823c886330342188435197d10be604842f1815405e3089016a1df06f412882d3059d3c2e1698f0a9c3315cc70c50cd82e24332532c29f052e2992875c8f721d531f61508c7c9c8f0b4429c853f1c8d43b62ef847ea1d738741674c5d8a8a3172874c081013d439e5a2807f03f5439618d8540814b031c052433786360cda871c5750b39433e0b0802a9abb35748678330a1c30c6c19850df85fa36d286ec60f08be18b286dc4e902a6131a86cc04d069a00aa86bc06f08d943562f085e70cf214dc23f4d17867e345a869c3f7077d333e0d48244998301a47204c0d999e30342198cc0a1a30124023813c9cd7032c1224e099c1214fc23d4db39b6639ac22c50cf9aba01bc1bd8165098d4336306856f09e2134c774862aa1971d2c84441d78a96075a7f7cfef2111431e2b784f1218e4222864c2ab04fd431e7f78dec9abb132c6ae816495a7182c30a8ad2a03f15742c383871d3a0fac7cd84c30789384e2ca8e1297730bc45dc4d9183860bf41684bf9870e157474e8f9b078d028e03f80a28ebf1d7c3b34b4989f217bc2a28bd90e9208a43d28bf903e903661288b4901b235dc7c1827c969309446c8816700d6068c5a446f9851a081c37186f895070ba41788a829b6b070c6da48fd845e2f62058c0b107d9043e09488fc8217407c085810f04f943162fa90c51fde42fa862c4f90449430e30b8d4b1afe37642928e449de30e2c2ae8e3e856b31043c78d7f1a9617d42a68ef1056a172c2928dd8a18315342fa84baa17f13e48444df38bce09546f942258aea089285ec47908f6109c85dc397005542e6212839508ed42263089088a16f0e2c6ee50b58076018401c805f055609e2585cb0b04f542ce015804d212542c60ae8150a15f151427c8e790eba30cc1ce859aa15b13e463b874897b315c42a2874909f22f62855c57104622ec2654c29705d232a2854c1b31882429e7248e449c9f05c472790a589da3a42851cdc10f1e35fc17686171c8a149480850a18372157c2a04ff59fea167284fc02103762d1284ec5510bfa13e47d18c311eb9426e7c887489d43092c7504b1189f22c427d1c29b1f453e4e2578f929e1f151c78748db8c16236a775c6191dd53f261b88fc8863f013418f50098c2e402278bc5f71e2d41762a3905c844b151c11246c581a61b1207fc05f01fd3d0606b8f409ec7)))) (q (q (ReplayFast.packedGroup 6 0x10141f551fb8232435c1544ec78c063b1a8fcc14d0301453e39a874b229d43d62b090f4a3ef13e48dc51f5864e479a8f9c50309913b3e0328412986313b47678c311b91098e2c682629e4301a479051f1816e360a8f3c3f920bd3d2630282531e9140962b784f12049471e7248dbca37315cc1fe859aa2eb15bc2cd51678ab616240398bad046e06e416c9166a2cb13a48a4c74b1b914296786872121493ba630884f123723ba46e4510d864613a47645025a04a37227e0d0850cb13d660678fc09c3306cc1584d478a923862147c57307fa44320dac24d0c220ba414f91ef0efe1bcc14787810dfe118c2f88d4722ca0ac40da8fbe9a8f17c48a44acd8c46479a2b6c237044108d68ba8acd0c220bdc11a8dd91ace15b46fd895704c612444a94acd846a0bdc3088dd90afa250a131cacd238d08d63d1874b23de1e8437f8e8711c6098c11a85ef0be217cc14f89111a8e255221dc39123b108d68f8843b0ad208d47ac51f1853e098c1528cb3046b073433086850b2e08d28efc16d23c110ee21d87a10dfe3a1c47787a30e961bdc17b824d0c220a7c146816d23be0a7c4b9895d0bde42fc76c90dd211226044bd896921e313a487851df853e47c41318d478f521a343d086ff05ee351c8ef8314a3e3098c33082a5053e1a04659433386320cca8f7c5f123d547b624989be87df161c1f751e9891a447a6e8c3fd1ba147361fe859ea3870ffc2a4859ea2ff15c42cd5173895e163c6d4500d87f2403289fc58322e53c463c0877f0d12352c7884f4d8b0e3d32715c04300820a4a1d3c59b227e0e9a63cc5a51c5631e2372c5530dc93e8e2f98fa2a13f057484f4f758bde3dd254cc3fd07fe2a627dac5691eb1098e21d826322ea25720adc14302b53a4e23084a6959b0d3c8e146d7853e0a3a369c1b90b1208dc10f443b8c2217b48bf426384c60b648e6917511c5098e13185f323d108d630882f7049a174c7da874b0dee3ecc14f90c31e9e4224147828d0e1211840c580d5062a08d407e426385ee09343088fb50e961bdc3768fb323de0a6c7d1826504c618b4147828d0316050c2308acd08761dcc361815b8dae1b4c0b98ed902b52b368ba91ef05360bdc12686111f6a1bb4131874b1f4613a431684610dee0a340b681530ab64694566836d0316099412e85d308360abc16d91f10a4a3a4c32791eca3e3165c12682f71f6a1bdc14780311f6601040b78bb09d27156c8f7825d054a3a4a566c1b102ae4024566857721e22b5221dc61105ee09342e9841b1f6a1d2c8ba81b1212a402438285710aee15f43d48add156e359c7a7843b08b6403c56851efa39a45d48f482d911c547a68ba8910a39b45d40d8909520121c142b685770f52359c8f4860309221f3c3e5895312ae473446551eda01215f48ba84770722250a8f4c1cd23d147ae2318f4e9ac3124c6b051758be20bdc308824d08c645d2749c2f70cc20abc14f90c3197a1dfc18390890b1208dc74951e9855e0b6a8f3c34f08b145fe12682f722fd47960dc8220a3c73f9411051e18c46163c27144e58b0613921a3c34709c11b6625483270db1477e0d6822918f141462bf9050a29f17c48a751dd825243aa867c5590c0a433a8edc4d708b147368e68f7ea3b316547aa4f7f895e3d226d6cf7f08ea36b2710c48b1c42195a876c5830c46140c270410d872243b46af40e181c204328ebc16d051943ee274816d21f543e62c5861f21f147563768262a3a7040423851d18a8e190a8e7c34906412e561c18b94a39b470c1298df3069a36027a4c41f1e91472e0d89008a39305c438086f705193bf61c2859b1dfa0f62057c067015e3b528e3c41f1fd2356a8e2c41f08fe044406e51c38c46107c22c844f09c24706080904e9cd31d447348e9082230e2c2464109822204228dfc5711e1d46f60dc8c78a3770e2c2458d48a16342c47484ecf8be23b3a7f4c623069e403c7f48458a37305c4269500b8252387480551b78c161d8a80fc405203d46d6257850d176d453e20e914e88fb0e2c245847c9f670be42bf81b31f6546ce046812ea36302dc2ca8e130a7e088a8d7cd7f0e8d46b679285371a913c467888642a3570cb419050bba17242ec23b4efb9ec23bec80751a98aee135237ec1b10aaa1bf26a7c60f08be107439c874b088e3bf46a751a789123aa28bec6210ce645f28d2c601098d468e09480dca34318842f4517da2fa36ac70f51198c42352406e853b072e446236dcbb30db5467e150860b0f1546760d885572329466e01e8039085d433e87a90cea31f0ddc1f546758cea463c33c4f3d835e08ac79e5199a0f640828bad1751f69465e01d8039050146562be83851f6d464e2aa90a2a3231d0c795518f8b0a1a1a7d8cfb10e7d38b6179911c9bdf15fc808474f8ad237bc2d984c68dc312ac2bd81710dc1196e32d8e2d0cbd12f605b821c8123153c193855b0b1208dc7aa81b907063f640fc815301221d3c25e518d88ce334a8c5c1291b212f762b3860305aa2f728c4c587080a16f22e9c6350ba545fe84090a2a29310748bf86370dfe452288ec57f1bb138d671a911d08f9461e2b8854720213fee2c48da88a4f0bb430586350542092c29384311f6b1c047da45d38a4e174c3bb87051f6b1e8c7fd45278a4e3ed27bdc57f05e63dec6ec4e178b12385a8c2c555202142862c490a0a307) (q (ReplayFast.packedGroup 6 0xbcc4cb45258cd2199c2928ec28b0327a433e89c30baa16044e48b1f215229122c0c67d090a270c4f48c410f1e35fc30185d50b022c7c1748737226e046c8e289d08b0319f44f489c30b0242a405886030bb2175451d89971322361a2c0c9c30cfa27a42428c410f1e35fc3cb8727016216142a685d90bae47d42c08a332212369a2c0cc410f1e35fc3cb854d0c6612a42c081b30ea22e5429549e9925e02c42c285d5048223524c8cd6b15b604d474e467d8c062612339ccd918a9115e2ec85d508b10a4e6b58131044b3a7456d420385260cec88340b1844a02c457285710406185c4e1860315d615342f5901084070bc411240b193d208942f585d9158219f41c5847708fe120422b80b1137a04a44c88a748163089422b8571138627a433985d90cfa0e2c23b84811e1a1e5c3ae87570a9a17ac24880b113a2098c4ee84eb0c2618ec6f58de30b36426410183f70676443c4cb40b18ce6089424889670bb219f41c5847f0252089422b8571138627a423b84811e1a1e5c2a685eb04c602c45878f0e816313ac05844578ce6176433e838b08ee120456089c313d2153411285eb158a12444f18af32382115a33ecac10ce6089430184910cfa2bcc3aa8ac48cfb27a411286610c0619f42428ac1135e2a7420883ff091a349a63bc4eb13b92c3e17b892a88af115c57e4af9a2de2b563c78acb9a962ee2560c6730926089215ac2ed056927a633989c30c062c142a282250bb2124424989e715f22b2c6b5826313d20e440948b03152e02c43d282f71bf502c62b885d90baa1d5c3ae90990b360cec1fb83eb08b20fb40588ec48ce7180c4c289c30ce6151432282250ce615c43c78d4b1bc919ce4e18603160a153411286450f1e352c560867315892b0611286610c062c144e1854d0c8a1e3c6a58e3b12ee19f413184671c9a2bca4f4c4e909d63d84581499185ee46fa339c2f11c1d089611289e90c0617543438d5f000e2b12112c9c31582153411289e90ce617ac2eb89c913c615cc1fe84851e1a1e5c3ae859f045e41744cb917b13212b063018ac0844b180c1128ac18ce6279a558c6871abd0896339822513912a469188ea8844b08943018686935f180c338c5d915b508961128489127908964f485d51abe2ac44e186730bd619c42c98225135e1534193911b0e4e1e5c32142258baa3c0c4e18a91158228ec38c84eb0ed60892558c9c30a9a2ac42448ad50f2e1c9c55889c30c0617648fa8ac515b712346b64ad589123c344e14a919abe3c0c5488ac109d63712548cd5f153927a633989e894f712246e28e750c85290627591748ce719cc4c34a0f8d123102339c9c30c06175434386730d0e283c00388af1162295c8d490a91525283e34380071609270e302897118ee18142f585d5152249245208611053e0bbc5878adb138629ec126920b23921bd43c08ad5051a43ec84449c38c0a2a442f58c772492290414f9191141e2c3c56d8f0b0602270a8c8d1910e7d2c3e5488605249229041778c770c2217ac33082350afe29ec8c28b0f141d49263028a910bb6492456d823514f6462c4e15249952218142ea85930cf20c0c4e152478c1648e277dc5eb0bb23bea922c5470c89490e1c5847e9e0f3d842d88f06a3833d8480791c1159937d61638df4a483011402191a6a47f0d2422c523d836a24a291dc4671a0148e624291ef05e23c42548d2190bd62a4463b47218c1a151c278902689a7151c26987210c8531de302860312e52c463058c77236d2b665888ad8a46f17642ea84770a6e19e20e8c1d1075548d62338d34a4670c1481e4d47845e351a918cde122ad48be15085f30c5548b61c891f0a457193c67552298462351a73ec3f9091e39f2913c4910c2a1d8a3c8c3fd0a8e129c3c88642a44b1a2478652238c16198a910c1c12221487e17d90108eeb09242ff8774a43b0df41f6521b9b9a38b28f3cd4b1c59477630b8dd29efb3df45dc50db8f1e352c7015077816e0e446c083491b0508360cd814d041a05e23f3c1850fcd3cae03a80a89ca3079c83b447388e617a25bacc9f180610cc64947f18be61bb43a58eaf21b63e8a3a6c31119791bc62ae86810b750c6e48f8b7523ba17c4908831b09d224cc16b86f11d5e23c40a981571baa25d2378c6f10f1247ba18dc5f121121e043758eaf02a60a7c3c4868d0f0e1c9c908893305ae23c4795874d11ea25d40e184ad0ac2180426384cb06460c6c7768481091644444a089510aae479a18dc37b095a1fc43fa921112661a1470b831b11b20cc40948e5096eb2dd448f52198f2a44be3a591ee96eb1a04152829f16ea2dc489787951b6e26228eed21112661fc43fa91dd11b1485e1a586249ca315746c885e51ca2385a8ead1d50f29389e20285871c4d3c6e0e18f1aa42b193c66a4e6f9cde2f8a8f1c589037208dc8f181f8a4271d743815211846a06d44af520f89d23e8a906c5ed1e9e1e04905c6ff0d1239142908dc0a36b12b48da51a98602241a194c367065123f617988fc81ff015c07f513f8ab244fa896c4ad22593dc62fd8f70a34f184c8d4516f8bee469a7aec55d22dd37162fd8dc48aa315447ae4da58bde3692904c0670831481e0338516a40b153c8fa51c9849a47246de43b18b1208dc1d85203891244da900c37d0825457e30f915e9c430e2c2b38e20a3ff3e6c6b1916ea3fb) (ReplayFast.packedGroup 6 0xe413f4407880e2d9213bc0b100c200ec01c805f219109ce058827b04e60a020dbc0b104a2465c13b41458462262a058c1b70162270c1d581448ff31a1c7814145816206dc0da81448c070e1c8fe4145828a180c2ea87f9104e0c0433a48278c0624c23fcc60311ad11960da8a94889f010c3f341b7836e249422789c321521fe4058844f10d605142f585d5163e0934308882710560ba47d8920b053e483437a870b051a119418a818702dd1fe6058844f10d6270c2f5887721521fe243bc1b712491fe6126861105d23ec4905829f241a1bd43858315051a119471581870ff205ba436c687000d21ae4e1844f0a9a02c45f387950e9617ac85f444f8c0625720dbc603036e051444488872352235a149c2c711ed06de05881b7028a17ac2eb8293053e46443e787cb11c625642af81bd05a616146d3827784ee43ba149c1450baa3d4c46041b78baa180c0a28f530162270c27c85450bd60a4c0db8a46852702c44e185eb052631020dbcfef21c5051622781450c062bb40db80b1138617ac3cccc4121961e52378c60f1b390ad62b982b48dcb160c6bd46cf8abe3d5a2e4cdc51cf21e1c23184831b92172475e46058292072a227c0b108c6113c4e1854d0c8a06dc2f587950e96184431444fd8c223722112c9931b8906de05889c309f205140db844f09fa2acc2768b0115d213a45408af71ec2089456441b789fa270c227854d016213b40a28603036e2abc571848908c619143cc879715e21c9c8fa8755158509de6fa8f0a836f180c340844f09fa06dc24386050baa160c27484e10986270c301848d1a1e12dc62d827719e519ae2dc85bb0196104a27ec9c3016213b40a2897d0162270c27c81450baa13a427e84e10b06260a27ec0b1138613e40a289830c0613a42c185d51d020e2c2ae84dd041a1bc223cc48f12a1113e0a286031311089624489c30a9a3c343cb872723e906de0a28225155202c40db81b514dd08960db89c3044a113c53489a904260c0c8548a30889f270c11280b1075748644f4429395e61e52112c1b70162180c55381b514d906de30181b70baa051455a858b048226c20dbc1450baa06dc112858b226a051411284810162270c2f58485052648da112d151155106de1d58145136606dc0a283ab10d621b405889c30bd60bf451a90c5053e2acc8c88583044a281a0dbc145036e0eae4e180b10756486478643ab8baa162c89a80b1138617ac109829390c60bfc518829f218a46445518a01044b0b4c2af8df521dd07462c6834f159a04c41fa41b790da21ac48389b2828b051417881b6828b051427e86030cd617640e88a830922274a0e8c4fd0c0605148f6866a836f13f40a280b1044a19ac4e1860313be113c4e64145828a124c33541458c0617640a283ab09fa11e409481b715562a7c5368a8305da113c55641b7828a198430186810d9e0bc405882250bb2118c4e18603036e0a4c57a844f03a10a4e05882250bb2118c3018293132248ea367c0b10252180c58744799ad611fc1c58a9e822311fc088847889fb17ac058924704490eae05882250bd6491c0a28ac105e2270c2a780b10c1612a430185db075621dc43c8a77157a043c8c58dcf05a628f41c182a714150eae1cc89ae83a32bd45638a8315fd06de30589c4828b124433540798e4e39e42a684a9064e0e143728dc51ee20eac0a281d109fa01e40ac86cf036d2a0e7b0900f11322b324e6c60b139a13b46fd91490f45273624889cc889f02c44e184ed0c1617ac2ec85d5089d2a0622f879893970bb48084799864e45bc3cc8f16938b426c7ba44ef85e213bc84449c18a9a13e4620830d8ae2182c3cb87950f1e1d743a58d4b0b3a18ac1868748936b30cc4c9ce7522dd0ad627c910a844b02c4335860b138617ac2ec84930922272c2a6822513262a046b68d6b0902046c0948f0d0f1e352c71682b4932726d44c989c11c5a35bc3d08481244908964e189cb0a9a19ac24884930162182c2f5822505e226d44e08d6f09023c4431d8efb1389089633584930bb6462c1128ac114e108962ed918b139619ac24880b10cc2270c30185d90bae2b6c1c882251ada35ac88b869923e212041db82e1009a3c34888878f0382352c85a8a8320ee1d2456849cb8cd6124c30180b10bb2272c55d8d6b02522b9215ac2b5144d113e7cb8dfb06761e8c227874b1df12a0651b89978afe487a335c0b10c16270c4cb80b10bd619ac23188da93930e2c6c08d5885270e2c6ac81270246157430286030bb2175c2ea8293080a41a42c39021203e11647a580471391263614f91908cd702c411a898d0c16270c30185eb0bb6175454082f1053e3db485687a315ce1d2c8448ed909d22b84740816d231604a452390ef0cd6285249fc483127d2c3e11a8a7695e71d2c85f4aeb8c162baa4cbc99715d70bc43334ae5846a2a02562c60b236e3e447ba498d958202c430589c30c0617ac2eb829f05e2236c8568e3908c6271c3d187a1139626743a586891db2355c39f89c5135226342c190b6958308d405849c98692394a33ec78f1a9616061788e38816323542ed86030cfa16044e18c410f1e27248c5892f1a9602c42ec8225129a124c6b34225816e0892507c2f31eb5272633e89c30b0231043c78d4b139116062c0898693d3153432241d18a5207424e4ce031209265e50787a08e6f))) (q (q (ReplayFast.packedGroup 6 0x28c15e83c10c9e0b82054c4ad096607340e98f831679027604e8b1301522c2403a817315922d1c02184cf170e1a7c0188afb167a02540c286950d560fe405540a9813a2c4c0d38ac9168e010c2678031095a12cc7c580c7167a06145bc81e71ca208f459a81ff00f61a5435580a8813b02745648b4702e61a7c29d852f16120f140c481cd00e60264559848d171506260d38f8517060a2c0c48b28813b02745bc44cf86b2133a0b9cac9168e1b540b9803100861af43498b29095e12c41ac84cf14c22e3c1b08b8506aa10e43b944cf895a12bc26746d58daa06245a846d5968e061c5a38043006212b4257869306b22b347dc8b8e899f3ee411c4189834e3e720bec4ad095e165c2cc850d171d05ce0c3818b16a22c145c741378086062c34940d7963a05f45a385e5095e175c14a8033161e05c459e827f04c2245a019c4cf02e600e40c480430a7614f425684b305120a145948b830092035c7a08de9026e04cc0478b13166a3e2c5bb80331e61133e5c88b01163505ce14a8b0f05122ca458e8b3d04c2050c5ce818900862e4458086910fce1b540e6817315362e3c2678b85164e0dc41b98b87094a2e22593caa9171212745c64b01895a12bc1ac8acd16022e3a566c359159a0d8458acaa917092c3e2f285d7150609f45b44b05895a12bc0788b90813b01f404e4b01835216cc2884afd96f623fc58e825d01d92bee5418b7895ef29745b14af389da13ac4bf4af196de2f9254dc5b3153505f625784b3033605f2092c125009614d429e82fd1cbe04962f2812495db0af416f4ae5826e03a254dca9b199d2b8e25784b3033f067c0be4ae1930e2b6e908893295a312b4258903a959b0d9c1b68b88959312bc2598f32958f0464155806f08e104960928d9084db09b48194ac3976e2e4425b8b42824b04840928de895832ebc24e8bb4957b15448d78ea0956f0e0455b4abb8a6a14bc2dd85bf165e29860d58a60956f06a44604ab5895a12cc53d4ab396120e845c34aaf8542421a0b3c16704d607e2556c06100ba08f2555c06900ce2302554c4af096211341aa4aa79d1a3102551c56f0ae62b0a54fcb4316e609845924a9b895a12bc03480670a212a4e2cc8b5c950712b425981e314f706840b34a77961239bc59a4a6f8a9a1a5434b8c6d0d421adc53d8093001203ba536c0df164d29a6790850586fa105a1a3c505068d29861bf88c094af14cc29c85ba947b0df472e4a358aaa2f9a50bcd27093e34e2504cd33094a349a503c4a30942348a1bdc22b046220ca0ccc37b033127968f3877e8efb118c316472b8efa1cac3c249e397ea0f5c68a49db8bda1c824ebcd2b1a360f4c5fd49cf80ae016c23749bb8c42107c4cc49ad8b220e1c1fa49958b0e013402383871c5d263e2be922292ef162c30f9134912b384c4c991f09127161c801430d8a8e17b41868be690e742e46c090bc892b185c1788e828863278c4968431092a260c439849115e921ce43988930252273a449c49111262254875487385ae0b544e784910252224c44a8a1714c238748c58a49100315fc1158bb0892b12544c146e18c1a30c224ac4950722356c6b78dcf025604b44e388010ffe27946f4848b135a1b84304862312ee25fc2318c3113ae15848bb87a31c0626540e191108dc30e446e78d6f091626b46ad812b0ffe04b44008de9138e107c4bf8a830c1625dc61889d70c02263c2f444958c6a12542498dcf070604a480391a3083e10e44388ac710e62a6c70e90eb140e402c8c582d70c460b9c51a8a0912ee155c3704495892626ea218c92d13c612542188a3c933301240268458931f28c40268a568863107c4c184931376356c2188fe913b510c64c18613092626ec6b7848112fe17b4218899914c61e843448ecb1e1a263c3eb89d6886325fc25586331e6a092414d87950862271a531c2f11bf5295e12b8d79146128f64f184951306273e24889ce947313b47cf4a318bc236ca24ac9e3130624b40948a31027e241c24a88931ab6124c438449582523824240813f120e10e430a84951ad6179c440918b0bee3dec4194a31925a0bf40948a390f421a245184a398922124c7018a359492356c51c4a31825212442498db715a2356c55b44959126125443842038c2605c470182fb0f4a1e8c3ab86f70406469a510c6390d0d282e8f7897e93c7278c46983011259281e8758e1d0ca6262a4f1c9e311a52806327868693c724b44efc12921aa391a3a9c31119c115e60b885790ea61bfc6de49d38ad2197a4e6c6851a55271624192048db317ec24186d893670e2c245847a915f0f3424783f90822348217ac9e31cc63c0c52b8afd1e8622bc17a81710af61c0c38087050dc61d5c37b879b1cf63a447418a2109d2298c7da85a513662c124e1c57f0c7922c61158c90915f22c445791a91526398c6de8a569367310457d49b1870e45024d7c493137926a628191a493270dc41aa48798af621e22bcc6190af126463438e629317452c23f45d3883a18542e945cf8c3647222e6c39301660fd22e3c5cd0b86171c2e78d40918312bc2568512911317d4851463d8c7a22242e28fae911337642e0863c90f30bd458a8dbc90ef06940b342d184ae071c16846e1835e08ac37045798af2371a3ebc2d321de09447a887d71d9921ae3ae8c78905701fc01541b785a606da413c0b10076) (ReplayFast.packedGroup 6 0x15a479643478096011c29f8537044d0cce1b783328243048412c8d9084073e0405880da83a3110c4918353124e35bc1a386710886248c1e0893307220d4c49385d9118a356c0e8892b080624b4058890b0baa101488b88f50492080a25dc6811c4d100e1e08933125e02c448585eb097624ac2788403125e12ec49584f1078224cc2b88353124e110c49185eb1ade12041a389310a8e1c84321849b203112ee1a989270886248c2ec91c11189100e14d8b1086a70d4c230892e86a70f0449986150922110c49185eb06a624b491387a30e9624bc5628629125213c4495858d09750d4e4978597078224cc30a849108861ef43e085eb06a624ac71d87a30f421e9c3a586890d1618a427684f709ea24a43008931124a3ac42018d7486a70f0449984431246161c058890b0bd612ec49484a906a6249225dc3c11266185424885d50c0224c44928d4f0f2a1e8c77f86448887110c497444f83b63c22221c443078224cc24980b1121617ac305898f0f461d2c6a84443925e118c49243c1924a0f04221893087830f04842892c888736dc3ca874b23de24ba1e0c3c1125d11067b0892a8783165c2ea83c11246249422089290c022ac2220c4630162242c15085eb0bae151427c84bb0b9218c446e89210f0e1a643ae90e311e90f0649280b112160a842cb85eb08c60f04494860110d90f062a284f921e647da1a9c635083a117c7ca4347868e0f04497892508c6191c30089290162175469b84ed09f224ac49685831d02138414184c318b212dc686434787821944323892f124a180449485eb0baa119c1a984ed09f224ac4968f610b060d1c245866a87831804274892f124a24a42f5835286d3153c7af43538b92122c4904239a4861232098c37f0261064618b834082cf060c0ca81970322059c5a6404f895a12bc027420586ba1a5a0c6c3610d2d002600490490319059e29e84ad0a5e12cc59b816711fd064e349869f207d06360048be115a22cfa0c4c95312ae0cfc4a1417d8b6e1a1a0b9c235124d05a60d58db082b308d448541438f8608d43f441378a6a14ec1f84131895a12bc2da8e32820b2edc5498ba281d7110c075843f08822caa075cb93088a2cb206bcfc3012503361b98aa881530df45a540a38772123204ec1171fad01fe4958a89067e29d2027c5b10a19010e1dc907a80132e340048b1d17ca2e7c0be4033895e12c44c9400d8bba178c2f285d7173e262a004c009013a2d8c0758193031e2d445878b3c8013002459480cf006602745b184ad001a03b412e8261167a0a0c1448b46801b010404e8b6300621adc34b823905122b8c5a3400980662e1c04e8b6301d600c4024804f00861adc0518b13007e1a4c3668009167a09845d580ed166a0334006815900fe2c240e980d716a101fe25984b1006e20aa004c033170e00c4027809d01462c4c01f86930d3e010c35b804901d614d429e84ad0a5e12cc258803b161e2d44054825d01da033400480d100562cd403f8b090126073443b8daf171e16f45a382210b32081448140a9813a03ac5878b51007e00c425684b30506412c0b58b47171e07345a040a380662e1c02186b7009e012401884ad0966028c59e803b14da2cd406880ed04ba0a0c825816b16f22d1c5c781cd03da04dc584869f17c5028e02186b701462d440198b87009e012404e8b63006209845d580ed166a00140068a6d0d2600dc3668b0903a60562051c049013a2d8c0758b0f167a09845d580ed166a03340828a6c808700c40198b87009e1a5c0218b47013a2d8c25680a305062cf413087b8814703ac2f284af0bae365c13f404f86b20da41ae8b15171100ce04e80eb0bca175c019827f161e2bda019c09d16c629740198b3501a202745b1804f01da1adc36880eb161e2cf40548b1300f6028a054c4af09660c3c5c88b830b6e1db410a823f168e07347c640a380662cd4068804f01da1ac43538b7703fe02ac1e68b910b6e3f7a027c033166a02745b180a301d600c42ee85e30bca12b425784b30962175c1308b3d16f200ec0b4904b1d3205ac14181ed00de2e3c0e68b471612010c5f186a10d2a3f3c5668b8506a63ab2019c09d16c600c425784b3061e0c4c5c88b7917062d442db8a831ca21db459e8b09168e09840a1803303fe08fc0e6804f089d028e25684af0306065c0c98b8f16a216d41bf8510813b05cc34f809d02622d440c480a30d9a1acc1888b8316f20af405490531d6e07340398b3d05be09740c6800d01d902a6051813116a22de41888b83057a05cc359869f0a7a14bc58480a901262e9c004825d15fa09be0fb82da831303240628b09162602a40b7c075012504c60518131161239445bc4131813a05cc34f8131162601d40b780928263062405181730d66011c04280ed019a033c6f48b29020b017c0988104831309745c68e31023205f624e8b8882df07340d380cb048a16dc5c840a3966a03440b986b304dd027607580310bc6179425984b115922d1c021809d16a2061c1888b83014607fc1028b13008e05bc0be8037018201f40158ae5017105f60b78ac9168e02745a881870086133c0188b09015229da0b7c09d16a22b245a380310086061c5c383111706028c1028b1303fe3eac0348065094a11c45c440a3970e05f426786950d5614ec297816f039a02a45c88b7916123e6c5898b77166a)) (q (ReplayFast.packedGroup 6 0xec01e8563099508962b8859c82b717d4758407982b60aa41a985ed00f20894193823510aa19ac4208d6902ae0a6c12491d4864f0d4c14f8353044a0aa40ad8c410f2a1d2c31a860b00f212a419384b50bda18e476c862d21ba0db43bb82470852209c30388471efe210a214c05f00c20aaa1b6c05f007200f4030842b08520aac60443279ad20a6c124917884bf21ec0da8858849f1564264422582b60aa41a980790bda1cfc3cd868d0f2a1d2c37b85550c1607fc0168523053e0bc48448f4f0b6a37f41b6819509fe093c3ad804100a101e615483530bda056c01d803d085e097c03c89c1061a205427484c90ac6203424482f1237d01e612f815b05520d4c2f6803b007a206403c8225102a1324274850309de205a112c2a90a9a12a412f842f02b60d4c2f6860b0c6a06d414f880b0cd6202412491791b8101e612f8819085e056c15483530c6a07fc2ac855d085a2034244916f150208943cb8795102613a427686f7102e3d848f0861d02da06d42be849500f1097e217815b05520d4c31c866100be00f40308e850cfe148c12f856b0aca2194216832705560a7c661425f9d0a148c0ad8661055218e433f81b9085e0d4c2f6860b0c6a00dc01d81f70452097c2168c410f361a342da425f80be00e401d803d00c2132479184e9055a21241508c0f0c562dc46618c5304be13d2291c15b05520d4c2f6860b0ae2151c809442f86a60aa40ad803b007a20447428881061a13a427c912b10f510b6217881486a7056c15488830bee0d4c40d873f0f361a343ca86ed0aaa18d402f80610556185c85182f110ba461433585231096087c1248265062a1ddc114842d0b910d4e15488830bee3a144bf85471b823a144bf8ad502b50aa615486b90db20aa429386b90d9a0d4c40684e10d711b3636687be8d73149c154815b006e00ec01e88b910d220740dc8e8518ea15ac0fb88b504521ae44278f2305a6228c42f86d185da2f6235cc15b0a4e2074742803703720aa4434856b007607dc45a857104522ec2293c15b0da222e444381cd0d72217c293846d109d1ae636886b90cd6213a35cc6d11172221c0e6805f00c2097415682e5054217c40ad8635007200f435c46d185521ac436c806100be1b4412e82ad02ae00ec39082a118911c8601c803b007a0a846298c4d17fe193c62884350f951b4636886d990ce13862b38037007a1382368c6d1216a2104390883c8da3056c368883d05aa08d442846d18d9a1b4436c872182b617bc3058037007a0a7c17890ad10923d7441f857d1bb244bc3d146d985aa1efa36acd4b09f91b4642082d510a91b3611a815a8d732d7c6558c05086610b47ca46b186de1f52270c38b09160f22154c4e106de1f5415487e48b9300dc01d803d189a2f0c0e98c7e85530aa4193806100be0aac01e8063053e11c42318cbe85530dbc0ad805f006e00ec01e80610c2e220c43d85ef046a2154335884105520a6c17890ad11023a144088157177a31346248c530746193c62844e1910e22e41cc805f00c2172433582a909c2017c0318471091a466a34dc84509f22122338c4fd1b9a355a335c25104ed19466b08d71131d18764388e85101d16d617890e689fb124c4c744f7892615f47ff44cf89e22272236c2e1216910be742889e843f0a7c14b884a82b7087c0ad84ce87830a846594227854210ba0adc21f02b613dc1e08855044e21bc441805f00ba0184031829f055611b4443867b06de220420b887b0a2e0ff427c8cca88db220c31c85ed1f621a1c7428810844f0044007812f0b26017c02e801500c2018c18180b7042611b46c9853f044d11b68ad8303042622521e0c3c1043e017c03181b50c3a1fdc21c846d08be0c0c21c805f00ba005403080630426364c495835509fa214c2478d1689fb02dc83990968783087c0ad84f700ba0054031885d09fa16d4401915b060602dc1098355135a0f02321c6211f4118760da885722b61fda27bc011001e398c097415b82b613dc73187fa89ef017c031847109ee118c02f806105560a7c66944f79cc6200a0adc21f02b613dc42e85b509fa164c343861d1ab6225a30ec36f114217ec254824d0c6e107430e845d0db23624433881b070e3d522dac87509fa017c02e806308e2105c27e897f07fa0ba42da8303100516d601c803d19ee33e42198c1289fb3a1433d881b117217dc7d8433f867e36fa27bc21f02b613dc742867b0b9212140da880b23de3b8c32044f7843e056c27b81b510b513de10f815b00c2018c27e8795248a16d428b84b509ed16d610f815b09fa1e54922805f00c611c42318039007a13dc27c8c171a1610d42da8d308b9306d442f45b58d0e193c67644fd82b61d2c27e84f9144213de0da818590b20dbc42f415b82b60c0c3fd415b90aa07fc441805f007200ec0308611053e093417482ab1896301c61c84f7110e17b49058fb10dea1e047e5828d0d7206140ad44f791060184031867b06de220443d851709f232ea10fc4430b260bfc0e1805f00ba01840318ebf1ea6384410985e11b2609dc10f84f705ca3a1434344f780ba018433d82d704890d4e16b835289eb1dfc216869a89c3213c14d88b88887222c45d84430635133e44588bb036a2182261c07501ae3caa221c8bb04ee4844128886088073b8c31843c1816e165420c902086df180487a43538372) (ReplayFast.packedGroup 6 0x5411482ef154d00b60c2800f117a22ec15085f9006e229427f802c806f061400788bd0bf21e62016c00f030a22ec45e8039007a22b4306888b0c561a043c08cc3181e1a2421a863e802b00dc01d8758800b00ec01e824e800700ec01e8005049e018402f82ad044e000c00282951156004c03c817b106a1bec450400580c2017c1568227000613a400a88a1043e001200ac079106a13fc74488aa800b01e40018835006e00ec0308063096a07cc289881b0abe31043c78d7f0ef221740de81f70b663c0a001c5f900c2018c1508015096a153462087970f2a39e4376874b06a213a4289862b0aa2430425c86310b9605541b2826508663c0c2d8802d000600dc2528bc6800729bc001800501261a8c07743518542005462087950e963b6414a87da802b00ec01e8351049e0d44150858500f2017c009801500c2018c3fe829502f62274306835306aa11bc446846118d233421a9c079105a45c442c82eb23910d4615084e90bf201e41a888290bf20a84274835110f613fc744887e86a3118c2018db6852b187c03c801300c205e47404227830a1faa0f9c079007607341158157155a310a0c2c07900ba01840f982430ab6061421682271f8107ce03c81f3052a0dec1138185191d0a56113842d06de0184031829506d907ce0c28037007607cc113805f00c242d440d82ad07822022113c185085a0dbc31c807900be017401b803b00c2018c33d90b50a2e090c15681f3044e206c1a9880710122064150822f09f23202113c36f085a19ec0c290b5007601e402e806104860dec11388a106a2212a113c18500c210b4031836f0cf6145c03c805d048642d41bd8c8d00be0ab463e869a830b10b41b7805f00c6061416c82270cf611c403080630a2e01e455687e50f621f543d687e10f9613e4115846319390bd617485ce844f061416a842d04ee1784712800705e90616216836f00f2004c030806302f2061430f8c0d110a145a0c2c44300c2017c156842d06de18e40318513044e156c33d85850b7608a410f84e1099e061442e883b125613b474444cf843e133a270c06306de01842898079105a20d441784ed19ad133e1748e7f1b790fce0d98878844f110c030805f055a10b411382f5043e0fca17ac85b05ea12a60da888087e7018c1b780610a2612a41f98cd6895301e441a885d2122212a1f9c3f3099d089e03c80610886017c15680630c9e11c4113821f233620a4441884122b22202221c06100be0ab4216836f00f2004c03182d7095219ec327851708e205e4606821f0886466c56c88808953018402f82ad00f20b5c556806306de12a4289821f19ae00dc01d84e10f5a2f340e98c5289c300ec01e8c7f188612dc3ea44a99e0610b2221c079043e466c414887b10821b74408442d801e110a1f9c4f909da22a21b6c55b0b0a16ea14acf030a25003e00787e1052a1f9447e86b107e5003e14a800f0fca182c841400f852a003c1b6842d0ab642d425484ef21fa3cb411481bd09c113be1b68295216a202440d860b1c5a1e8c3a58d5308c62042254c36d052a42d425488091036092c3058fb289530db487e90b5095208d442544a984520a541b690b5043e421a216c81d117243f42af82291e5a42d40de884f155e217a1b6c36d07e7003c3f5436d80be018c1f987ad05ae0db43278471044e12a43db422780c2017c1568039007a217441d822710a90db616b829506da08a421684e190ba20ec30582a105e6353488e442d852a0aa62bf82a886db156c1b782950afe00dc01d81f718ca06b4274842d05f219943a384a9108a13841b6884089530a541258fb30c161f92216c295001e21740c2883b0c1617bc15089e50c550fce14a857f05b20b5440582a98366402214ac07900a7017c02e806100c6410a007c0790f62014c154800f045e0a52154c5eb0bee17d4154887a852b014c00785470ae200dc01e8e0305f61e948df875d0902434c2cf405380a60bcc3e58295001e15c478784890f890a562f685f71105014e007807910462be4414401185f21562007c52307e6154c2548079001e13bc44188290c16265a007c42d07e60e6403c800f052a00442ce8806802310b41f98399001e0a542a9857f0022205442c81af0b91004686d8c40801f014c008800f002a433a14ac0790f621f541798251104e0a542548aa704562042216c039007610b405884f505a635da27ac42d007a3c8c1f9855300f213d441088590afe0bcc2fa908c89eb00f479183f30aa601e47478559111220b2216c4a909de10b42bf82f107e6154c84644ef8bf22102216c4a900f220a21f9c4a90a4e0fcc291842d00f20bcc414442d885a01e401d803d09ea1534414887b099213bc274887f1e7637ea27ac8410bf2187477b84f48c3b182c44143f38a4e12a4291803b007a10b41f98811216a0b4c30e85210a32153480488588c3b01e4414887b1c7a21522acc1b31385149e25485590a4d172617c863c8b3b20b441085f5232515660588863055221ec2fa8079105208ac17986fd154e215414a8251104d149e25480791052200442045238952220227fc55909dd13d603c8037007a44746ec88230afa3d7441244ef807600f48f944a98c2e17dc91c87e4885f05c424a442d8aba157c406442b8ec610a66e691d086db371441e4353903a0dbc40a432785e208c46a68bb88553))))) (q (q (q (ReplayFast.packedGroup 6 0x4914492400f86da160418188f504a2179c12a82530f0a11bc33787c30c361794123892f0bda0a7c00785cd0f2a23747588f0d0abe248449484a91e461504196876c8f0b09442f087659c4a001c496420b8bce094412a825306da11bc2c887c30a9a186c2f28247041624b449785ed053e173446e90a10abe23d42a081bf0056003c3ca8ea91e1a24848b68928801f0a7c30886f70e960a34844816d02e2003a2e6d1910b99082e2f3825104aa094c23785910c36178410588dd0c821e5c37188c522d223d488187651255082e128820b0efb17dc492476d837e149a105c5e704a20954129836d08de1f0c2a6820b0b9b23d418188c488df1f0c24085cc841708bc2ba85470b22378c8e884e90f2e169437187570eba24a4237915712560fdc702820a860b07fc182436d8bc2382c47a82510bc21f0c12982550bce084c33c85cd125616142408171125a0db44974737a2b624cc3e184931246181c6b5461b84a20ba430d85e105de0bc447a8b1f1265199e1bb84188c370ba42c0c2511189159623082948a87049478d43a58a921d7439383a5221a166a268c1b9095a15942a0446f8ade186c275859b20461342095c67b1f6900de3d1803713460bb46fd89dd0256274430a84910ccd04ae13189af1acd00de3d187950b0212444d789d10722356c20f82631ade04ac09689dd1bf60b9c39b880508de120478d80370a86195470389e68b031e8c2c04003808e000a0b2c14902c9022e042808b04451d8e1de8fc68eb702c478e4759836a25fa315cf630b3218aa19cc025003e072a198c45d244e124420a40af9daa02bc03784188297096c6ae833102950cce199918f067105fe0bf8d2a8ea30ffc1fc894a8e9f12dc473474d94d61d1e1ff83fd14cd1cbe61b8c3d0b3230fa390c49f093a348a37ec6170519052e0a584ca8df7065c362425b804e00a412d46f984363a9c2a046ed90ee09ea36ec14f0a811b6e20f91a08db305b437c46d781620b5432d4203890e080a2ffc5f10ef90e6e2b881b104620bb45d981d71f6e1d9c1cd420385e2185c126820321021e3c70345d38bfe092c2e946cd80da3ca20d5c1a5035602fa35cc54907fe45d2214c429244d0ebe04083ae8ca3124c32846298c5a1cbc31446b186e20f8c83541d7836215c411886db03ad1a8e2e28dc28d37160c2ad85408817102c5b240a1810202822e3c37f0831062e2e381b30c66151c2ba822f1c0e1e5c3c786e30eba14ac6bf9059040e455c8718751079e062c890467f87120c8220bc3fb082d19ae17591008ccb0c04706462b8f0a372c6f34003800628f2092c0030249187600188728c1b000c4e4429380060a4a303c00320ed17d60018f4c8bd7000c87545cf800636022e6c0032175172e001900a8b93000c71a45b3800644522cec00321b1156600189068aa7000c6f9455180063bc22a7c0032165043e001810e8a9b000c8304527800641b2291c00320c9145e0018e5a8a0f000c47c44ff800623da27ac00317ed13be0018e1c89c3000c7c944238006108a269c0030f25133e0018eac8973000c6a244b5800637fa254c0031be111be0018de888db000c6a1402b800600aa038c00300e10c2e2c2830a88872df473044338afa185424786631ae239f2216cb610cb110861cc88ae882f154c5484205808a0812209c54f22850ad62a282b4880f184436b44038abe478a13bc07304ed040e0458102878300fc1b1437b870e101a1b7c485127d0db62f684d2844f18041134079818a01e20c8c35b0321004e1c9801286cb19ec1b643538842473a1a8c0b11e4d0b260588f1284f702c413d428181620a0213ec0b104f90ab60588606853702c46d240918bf6024214ac5f31f29036605880d884ff183481242778ad236b2132c5651689097e30d8e4e821702c4085424f8b0e1e7a113c74f1ed107562a581d4843f17bc62e420385e2430a0f9c0b11ff9064e2598f4881db033c076400b819e11140058b22830b188c89a417b8d0a3bb20aad2451b9a489a081c003038e418a05fc0b104fd02ee283879c810f3a9c05f80bb082e104c043858920cd02d6017819280171ab438f80ab00160d0204dc02f0d2101e61f180ba806f000c0e18eef059200dc01583191461018e00185950c460d3c27391f10b9a05dc6ff842302061162030c1170405017e30784611ee901762b9875d0e5a0fec77e40538e961bdc308829b1f460a3427490f8807b121c4c4403b86261d3201cc56b037e026c0fb403780063bbc76982591bfe000c2f085e71332473c015402d82663b82009c1c5016a023a002cdbd1c92355a001c07900a6000c00287be800700141138003007a0bac0098f23005a09dc1238e190e0a1e6c620825e805b004c01e80031e462284854822680270014001818508d900163358003885a01e400180131069000e002822f0005005618089de80271edc2f98003000a061403c801300c208bc15088371fb61e543a59125105e05e49078c0c8007000c3ff800312fe1edc150806100be0ab400a802d060212a442d402d80c201e400981791066318c109817111510056001807905de20ca007c92b09d23032002c06100be0ab403c805d0006090c0c2821f0d0e320a001c7b7030a003c03c805f00ba018403182ad000620e445e88bb054200b42748005114e07cc620881f0f1e157c6bf877910c2) (q (ReplayFast.packedGroup 6 0x8ce83f82331e423f1a119cd6f20fe35243ce826f0466165c20887e482030404226921d08e108ce137859714d20cd4119844d04cd08ce2cb8a6904de0cd41df8b9f08720adc119875f0969099e15b82671006325c13485cc846708cc187c499194900ee01d830f192109c60628504826f0fb409b8e8a84df352429d853f0a6242e483f91a3024e048c2cb8f211f8e406c34286db1376149c138826e84672efc60f8be918020254733877281331dcc01886bd0d821a7c11982310626026430d42879a220f1c6494285850e0a1460e48039f320c4c7e28bcc8fff34ac7f68ca4866b3bb41bc833522b9050e0a187f48fab24848ac890c83cb3eec0f28fe51f360e1c8ec427991aa230c8ac88c4806f09e401b827c87770eec3ea47fd936e167a3fdc3811b351fde3fb826784ce278c4eb47f7937e26f44ed89b88fd7357c2ef8d6c86c30d9c1b08d068fcf069c74f46dd8dba17a23f2c7e5056e0dbc49b47e58ebe349a3f0c8d5119606d446243c78b32342219ac3bf0ace3bb41e3838906691f6e0a681788fab02046cc430f861e320a269c4d305c91f2e61a8c210b3230ba3e2c297210d1f0610a8d8c8f7f2f045ef859917ad1ef66018c190b3230523dbc1dd1de91ec66938ca30b3234ea164c1e7014906ae2cb82e505c244b41648251095e06aa288c4b5192d06ae08281ab0a210b3616682e0871b0efc011838d1e3d023e1c6808e8f5b15bc2b989488f4f0af4170479f84fa09e42f281de8f3b0de4870479984a602fa3c9c11921ae3faa3c2c1bb08d91dbe0f48cde8edb165c50040398bd2077401c852689a70b7c2698ddc83b7076c0f585408ecb0c0409e46318b2e18c23afc5970ea20ff449a4631a09a40d20f7c37306ad07760ee81ee8c5f18bc2e086308eb33fc409e45578462155a0f8c5711545077e0f881de840314c489941cf839e0804261474f82263fc239bc54720323f6a352c031006a00bc5dd468ba08a1a9434546a98d5239aa38cc71913b213c44ea428b851632d4615828918e10a2e1458c23050a306a145c2870516319a390c287051631aa38cc4f918ed051611781448e2f1644353c3f107da0e3c1aa468f8426164c76a42b98cda026e15c85e8812701d4017869501361a8411680928d1712cc2f440ad8626321a04dc09b0d4e02b20bfc72102fd070629981c103723d12333c34b2125186e5e5818d178917365f58fc5178116ce1ff83fd134d168e181813c8b4306840d380be8a33168c28c85a08b03094c12a85270b3a0c822abc22f13e112d61898ccc8953074c473446f83a61d3a06bc0d7206d1156259852f0bca3d1405f418d808a06321e9c0c50ccd0f463b98f791fa10e8e297853b07890e861e98fad079606421cfc1972289066e0cd8178873b25fc1ff83fd1539002e1eb800a856f0adc1cf8bdb073a2f4a1cfc39f0742343a15bcd0917ae0e8c693426997d60f4c64a426793ae0f541e88bf282c702fc16d406380c6058c4ac420b846a260a0b1c00f0eb2018e00780631f6a2eb430d825304aa09442f082470cf6082c90881430c2e256c0b1894d0b0e12d47aa8fb31209058e240857d0926383c3d287a709161cb4345893d1cfa3584806896708b60cec38b4153836a250a031c00f00c625fc0da895880c7003c2f08063110a082a031c00f04a2091c33081432422185c47681b1212a1c148048fb30f5215dc2be89051ace25e44a6849111aa018c4b34037801e00dc0b18153046a25fa0a9c00f02c608d4133815308de23b2133c163006e3ed43308684843f18dc0d9826882c700dc0a9800f043e261c4bf846f11da058c0078153006e25fc23788ed175a25c4254800f02a600dc4bf846f11da099c3f4861b048e115438182b70236154a134c5750ebe455a133c7e90bc217942f3826704d2003c12a85db036624142c985b31ea912a6245893c88ab39e40a9845488df06c4743868f03a9087e01b800f036a18440a9895921fe0a7c471821f02c6255201bc269001e176c2ad86590cf600dc105d211130d00de13485db0ab6197c24582690bb6156c32c867b001e484401b871902a624f410588ed02c625c422acf7112b5082e1288143001e186c0d885571d0e40248ca87050aee25343d489790a9a359c2488f0712cd00de30b82510286003c30d82530f46359c88e8491092600dc482855312ce181c4a6400f84a2003c498846f125a17841058455126619ec3b2420b84a224bc007893108de24b42ad861b04a6179c2ed82690cb219ec499820b06da1e8a22ac251125e003c498846f125a0a7c308861b04a6179c2f0824704161e943d187570dee1d2c203828d01f605b4254845b08c2249c22a833b0b0224a42f78ed9211243c449545818ab626a46ea892b09d21dba254c29f0c223d3c31785ef09d23754494446f84a224bc00789310c361784237892107fe1524308892523de3aec3c384a912521d7446e915705b209940dc88f489530ffc2a487870efe1d746a5922922ae376c49188f522d624ca237c251125e0a7c00789310c36122c5d688dd04620c54386836d8e9647bc4924327853e0c9a007c5e704a2094c30d800f1266082c3d086890f461d2c12a846f0c823c3446e89290b4a13a449785ed2111082e30b911d1c7223d424888c50e6e249a007c25106da082c4918581060623d4007892d0a8e0ff48ab87690d12) (ReplayFast.packedGroup 6 0x27c01680010b2e04040ca844c820300042cb8101013e065605b81628203027c016826f15da0af4058809f005a0fb41a4844b009a0404137413781621a0c337813683270af46d58e1f0611026e04d82de813f165c343802d013200040b3838b013e1dba0b3c0010b2e030a04fd07f0902471404f80011c6e3944016845b0786059c2c78db90fed059e1bc80010b2e2f4423840c39a7e3c847208470813f00b4000859701860b240b3915b0d06027a0b3c0010b2e058e5e88fdd08e103761ff83fd1541030e01680010b2e037406182190716373c0b140c381863f745ab80bd010a0efc1c640dd81ba41fa0b1cda905c103760168001077e0e2c6e78e5105c207a41e280dd027a0416089918281bb00042cb8093019b2f448c1409f891a1f943ce8d4881331234041ca1709461264695402d8b2e00041be887d17de0e1c016808312d9024e10782170a81020e69f91d917a100b6041859700020df443e809917de0e1c01683e508e2165c3b78d3e805b165c1be887d207a2fbc1c3809f005a0fdc1148d6f0902024c46b409f869e16341fa40838b2e00041be887d0132020c5f78387027a0f9405b876f047d02662cb800106fa21f46ad859700020df45f7887d0f4e25b434c8bd08127151c82d8d1881070df480a4039842a360a016c5710ade2782000c59701ba280406e8001005a04141be8b4b0b2e3fe40048035087200e45db8b31164a059c1b380410d221aec3b94039800200b408280dd0b2e0df47fc8009006a412429a853b087203343738399176e2e5c0b38361012500b6000859707023b6a000c0dd0b2e280406e85970002020c01683811e42413c3778fc70ec63adc829806b0226158c26581e10a2a17542ec91db076500b606e808300020e042cb904f00d6044c28a8623013200e424686530caa107c016845909ae023201cc0dd0b2e00041c0904f00d6145408980570dde3c845a5848b0ac6188c04f841f0716098c26b834d1f920f1426981ab097e00e204cc59700020e04827806b0a2a188c08980570dde03740418099091a194c32a841f08ea049c7bf845904ce160426b87b7099502662cb80010702413c035851502261bbc06e80830252158c311809f0716048c09384d70b3a15040c981bb09f5020e06e85971402020c04c412f92a2253411a892281073c84803808281330004827812f02320262097c8990001040616f89ab04a6173a071c0c51cc1026621c809901c630845e08287186d038e1198313179a0a1c61d40998872026424f8ed081332f5c6178c97078e30f2016c0e5025e0afc4d5400181c60374016837d0b2e3c8453484710832015c08983b7076a0d4c0b18099020204f415e81952376165c1be8ff914d23c8420c83b506a60edc2388057070e0f345a58439055a000420f860d08960f8436e41959d923d1c26482e302be183204cc02d01c6165c53480dd06fa3c8420c83b5073211c408981191ec22d2c7fc843907c6115c89486310131058e06e802d0b2e0df4790841908e2044c08c806b14d2038c5a58ff902c60ed41db8399070e3d841e681951e8e132489485d5013e0f842a081dd02c9065638c834282c70df420c83b5076e0e1c6ad82711dca17847c386991e3607040b14099994e30d404c8c18805b065406e8f210796020c13484db0ffe1efc017802c84d303741e58268805b127c64b802d1a590f2e327848c832b038c1e58b210f7a00c4089918309b60e6421c847106b21ffc24f8c971a5a342468a819501250f2e07187cb079603741de80e3073210e43ff8041093e325c6968d09032a0d9c01a80930d2e345436083730ee62d2c3de43cb81c609a63ff87bf0f9610e41348b9f0f7a3d6424f825d192e2c5c25a40e38eda037204fc41f08b1024e022869300a21c54391809e8003024c0008bc1192a324c0718bea81272f7c68e8d1101c62ff2000c6a506c20654000809281c7064403a83cb01550006071869500021a44355871b015606445f8409381c62f540498bf286872f7c7e28bfc813f0c5c34e834281073f1c04f80831ab100b60ca85991a2a3f3c3508231062212d45f18cfb005a1cba138c3b704e20f940428f8700f20b0422c85d923010a1e1e3859701a603f435e869f207e0e647308411018a0f3414343c781a603f435e869f04622f8a134c4390e5e09a43e580d301fa1af434f83c717c509a63e580d301fa0ffc134451181a603f2226ce7107d910d611783f2877f401c2464335883e35ca143ca8f17d5037606e83bf0d36045c136904f066903761df80dd0d3641fc143844d209e04642888d6f0b650a1e83f83bf0d363bb406e859722ba1bbc14387b10f7a10d4465444d889a1ec234dc69b0a76352234dc0dd0b2e0ae620f86852036446415c91ac8c37235446c82351189181e3038d5a8817161c205439b8a920e6a301c54723711736257869a87130e248d5438f8b0e180a030c5df00c10d4e1c78352874f15241d3454d8aea4412282c925090a24c2226c8d7090a232a1e3c231192d04de1f6813707e201342a640dd958e03721dfc5971ade41fc20842338626309a080c1010271037611980dc866b1ec42518510856f23b411a88dc84df0fb4226813884d3399c81f42679e0a410422c42338466099c83f8fe484cf08cc13785971ade09c483f8d491ade1e743f28eed0b2e1bbc3d884990ffd))) (q (q (ReplayFast.packedGroup 6 0x2cfa28ec607155617742f1853d0bca175c28e898a8c0f145c327804f0c4619ac25684b30c0d19ae2f287dd017e177428b864f0d0219d42f185e50bae1686576898a8a2f199c33544cf976a127c5d1426b8a5e175c1354455895a12bc48e891b122a245c8528b99046e23ca135c07304d61962065c0cb06fa145a166c009064614f42f282e5059a168426784548c3316f4343416b8bca12b4259861902d519ae29a852f0b762c62321c0730c862e6a333c4af095a2aec286465b9f9a11fa321c5e5095a12cc43b8281159d133e0d385dd0bc617942eb8f9d1f0a133a30cc61904f918b65b6827a8c5706d448d46279ca22f92311c3a3091911be2378b4e84d7069c2db8e6a8347002419185dd0bc612b42eb81a304d61a2a237c009095a2c1c59d846f16fd186600483230a5e12cc0d18f448c1b2dec5cd460783da21da258c5e5095a12cc039864f0dd9028e0518073008504b629d84b3096204b4291460380b6015420c45cb8ab640022d9c463078d16b602d8059118105160a29130894b17b425240cd8b0a157406685408b3b18143cc81ca8a6714cc2ce40178042005c00f81bf0be9169e1dc90308b3b053405d4599895e0e447bb45958002119a2abc60b1fa618b21d0c2bd05b505e60bc8c96868b27f44f883f3143905e664a8beb19260e8461b40bb817605e20c0c3d7068902ee05d8180818f031c1d990e8875f156c1d742858e420a1461243af8b4e032606483ae82cf059c910860685f33e3c24e82f88847155c4bf43e78056108c91f40bd817a072c1f345818376108a1f8c591207a356c1c88133026a0fc4321868723763992227ca47036a28ba07fca2b036a290a07cc4f109f2293207bc0f901ee3e0407f43b3818e113c1d945638d0e349a0bbc391200a161c09f81770bc60a4c2a04121825204821cbc567072d156609489b2867f186419f455399c6348a2a1c48f07fa3a4a232c46514e1129627891d11bc2180a17cc4a519c904de17c81371c3114a62b98dd08a2b25dc2c883910a8206fc0dd846d0cce173a27fc3012056178478a44fb816e396227ac12909fd05de023804d02ed0d1e278829f05de0d1a26bc29f2245134e17988b089a300a41aa44c98bda263225fc2ef0af63cf225bc6411ee63d9c501410f825213bc08744b58f4a2ee2254c1b1036627ba24bd21322ad0cde2e7846c86670cdc1994465846a2ae222bc98f1b9a3dca226c46515cd10f62f6824d241a0ba48a6920b087a1bd42034201846e396436990a11fca365c10043479e72171486642d1849a0a7c335418b9eba358c1c740538492014a092c2eb03150486092812105fa385c1688346872f0e1c2a1439585fa04fa1a3c397072a0d1c015413f825204fc2ac444b8a5218aa02ec54900b911262ae8e9d23fe0e3a20fc6871fc10c7e312831e87db0eb40c943e385ae274a1e5c5e30bba0f2a09dc75902750f2e2f284f513150b0e1618c84862732c41898c8a869b0f2c20842df85be125c1a643a380120c8c1d143e18bca2ad414043cb8d5245ec7ef43c794fe118453c42c38ce631542548bce81d316ac16181c901d200aa1e1c5310a6e16f21a6c34d1941028685080a0877f1d4c64743bb87221e140f340d780ea035a1cec55304f90a6e27c829a871b118c22e896686c30d844ad436788c60d862308952869f03241dd907a869b128464d4165828e059484b42df9942127464c41958ebe0652143c2df050d0d262b38fd482e705cc4b3434387160e4420843318b2a1342184c069240d0b8e278892a85bf127424c8cfc85930b24231845d14950b265228461147d0afe30281cb029e09ea119c4331299085610a8232857302c432d42ad87fe120c19842678906118c328420f841e099a143ccff0942340a10cca0714110846108821884e3365c0a4821d039508ce119849d093e347a10ac499042909be207840d00e109a60368ece8143169c050426799d2127467842339a4a129469742199a66127469c420f8932083a108c4990421085625084a31a4102862d680c9014108462508d34841f1284675420b919e235427688d08327169c0c941e78abe38020f1c2fd0b9507767cd919883b325fc105892c83831f0473b85be83570a0c8768d96832b1d4449d4087818a021a0c9c5ad0a8105de2c383f482eb08742c4817702ea3b520b3c53b09ea356209bc70520a90406023804d07d9037609e82bd027103361d685be818715748c4409985d63862016c349071d00062cb8001005a026406680730185033629a85970d0e387a04cc5970d0a2b7c8da402d805a35bc01680990002165c32a80c302c60764888409f870e08444d8409b85d624ca016c02d0002165c04d8163013e3b048ad82b8813f165c34280828137026400085970c9e058c76080990b2e000406182d9162e3e040f182d70c9e1954329802d0452026c04f8dd522ba03346848c15199a315c69684b70c4d03362cb839d01ba1d1c3688a98813f0e0482787fb20fa044c31182670995026e04c864f0ca63a9204ac0951f863caa04cc0cd013e026c81e85970d060004080802d1ab641d42ca80990ede059a04cc3870131033604f8597000200b40b381e903ce1d541c389b1019a0f1204dc101013e00b4000859703261a0c33781950d06188480d813707da112404d4193813e04040c98d5a832b3e9c10a8fa88203) (ReplayFast.packedGroup 6 0x30dc1ad8b9f18063aac08c847106b20dcc0058c9481af035c21c80ef186e0d6c1878b9f1806029c65280dd184204f43b98f590d7a097434f849f0742325c0e6907102de2f0206ec35b01de30dc1a081331fd600ea06bc35b01de30dc06b874f1841035e65280fb01de30dc1ad830f173e300c053849f01ba325c8388bc100de0f341eb848f092632544b58f0303dd01be81b80d70d56073435a82db04ba03b201fc03f040a01bc1e085e881df029c08d813916420d7c6108c0301a2329424f849d192e327c077901486bf300c068807b06ba047e363811e86bb300c35a86bf1f96449c288845d04ba0a5c21c8c9f23f6320a0f6c1cd03da2f8c5e0417986fa0de41b9817886b7327c0c6c49d194901be1dc83bd192e0d8c6494045808a060c033806f031a1a5c653835f06b60d7464f8c93192e4574285841886ef460c6494341994a12747978c9e81df300c1ac837d06ee0dc464f8c9316ea325418b83d7087e0d0438e86b301dd17a664a904119250c3e1878ca28b4f242c828891e83fb0adc478404383fa010c7fc85a70bcb157c004454d979a035c5f6417f88ce05fa116c1af045a153216fc55b05bd0a0e14191e4876716dc11f40c789e213ac54640a5818e0ecc05243eb86e2457a1e9cf19245d0e6e1fa83d307d50dae84285ca816b0e6c05a41d7940a280c21e89f483ab08c446f418f8d0a363a05ac5710a9606c40eb82310e22075418a859f031e0dac05a416582ca051c0d084bc8bc717b4305918685370a6c3a445dd85f6185c6f745d78dfe1a2435180988b87170c0da89548b8706d44888abd11c516f64bc81b512ad145e28b89048b5b185c4b5860f130d03e607c8af314a613e452a40f994a203e45274355842640f41aa45a98bda409a04dc2f1013624222d0c2e9126515e62c386a68a8302c4585453d9c7e29ec31642a78b860a9a29cc1ad0a7214fc70290588a7724b449783471255110627484f1088114d609689208a6725fc47690ab123514be07889868a3b25e4497894d0af2259a0a9c1531245145e47d81b511e914564b38953036a249a267c34711a912ce7f7859a83d70af416081eb0075005e3ae814a8013002400b40c980120322066c00901990fb600483ec817b002405e43b380120eca063c009018d0ebe00483ae8963002428a4201801208021ddc0090775028600480a0869b00241a644af801248820edc00903b50d3e004834e832700240c944ad8012388a0f3c00903cd11fe00491b2813f002404f4473801243a2237c0090edd115600491808803002436541df8012077a1f0c0090df10f2e00486da810f0024043406180120182139c00904e50e8e0048472869300242fa430b801237da16fc0091c2d0b360048ffa811b00240464275801245ea135c0090d31093e0049110846b00246d3420d80124282105c009216d07e6004906883ef00241274081801202020f9c0091f0d039600480e481b7002406d41eb801216a20f4c00903e506de00486ae834f002463041a3801210020cdc0091bb905f6004854082d700242f4414b8a8e45fa07bc0f712b504de5128a3b036a28da098c6631c7618544b1412d846a24f208ac55f1e160c2c0db410b9f4a3b5a07bc235124903c618d895e812700240f4809281d717dc2f6895a814b07ac05240bb833602ea070c4911d69032e2bf8136817f116c16f407385de3cf2027c0e1021500e610685328067122c1a4400d8bb6052a004c53b0bc611dc00485ad009a01242ee85e3095a12bc4cc89cf01d6226c447889109da2cca004c00d009e00242ee85350a76179405f80f100e62ad4065826b0b6e09ec07b8033047e1a1435480390cf103c605f804f02fa032a006c04f001a032c078864f158103c60be8ac0814701bc904404f809e02fc32780730196010c05180f081972cfc006c00d0011028e004804f0a5e175c0658659025a12c408a80a2825b2b3c5cd40cb809e12bc256850d0c9e2aea051c0090a76178c32d404f8146032c02780f18012183429e852f03f211ba065c0090a6a02fc2ee85e30bca175c3408679019609d42d040cb8bba14d433c80a30a5e178c29e85e50bae07dc28e40bf8012133c0548ac0809f028c333804f0c45028e5788009814602fc00480cb00e62ad41f0890100e60f8413587e7167d032e05180f100122e040be86228013028c00480f1017e032c32784ad095e175c1e5820b176d032e05f82cd025a0b8205fcab702622cfa004c0a31506179406580bf00e603c40048323095a05ac0d1817d15862a7c48a41a380e6177429a853b0bc614bc0d185b90d0211fc57686748197028c03981a702fa032c56041a780e603c4311416b8262188a078c0a3095a12cc7c5816b01e2179414084af0746010c0d38b0d122a245c48d84ed16fd069e0d38e9f16a90e8e05184ad09663e2c0b580f10bca0a042408073054a2c3422a41a38d0e133a078c4ad095e03c45c0416b8c4e028e29e852f0746068c05181f902d611ba051c1a30746145c29a852f0b7a05ac03980a30c3116f60d183a30a6a14f429781f5008616f45cc451d8f4e262a0d1c3a30a3a068c25684af0bae0f2c1058b5a8a3b145c327852f0a6a0e8c34385bd014614f40fb85dd0bc617942eb868105c219d415e898a8747181c28b804f0a3a0e8c321848c8a3b145c02784ad095e14740d285130702)) (q (ReplayFast.packedGroup 6 0x3d3a013c30300460054013822b089e296a013c023002a27fc51181b51429008e05c82290b2219ec2ad83650b7e3a54062401d803a008c0138029039600d2062c5910cee0c041bf8e631ce63c0c1c8810d024e068c1f484d1039502e6114800d01460054057c97f01fe08ac4fd81b51421028e18180b70d1e028c8d84095845623aa033c22f0a2d00362cb8087001a119c10a8095001a165c0428f0308ce193c17c400d8b2e025406e80af018a165c04280dd012a3c0c0578f8900d21b3410983010606187c03383090c02100409c80ef0c9e15842c8808d0c02187c1d18599001a036c05c40ef8b2e021406e8095015e019c18485610c3e1b34300840102723e2432f8591011a084c180830301de166205fc0bf1932126464d40678b2e021406e80951e0602bc03382130606187c233859109c6457c3ed83dd09ba192c07640af8832171c1f5409581ba165c2c88095060602dc06f8e43015d037e05b83032362330438b40958722037c04a8e5681df0ce416d80f50b3902562c8859701ba037c3f580e3012a119c336821501de05f48fc84772172187423d85d9029204d426583f50a1a0dc407340ef8b2e021406f87eb08ce03b6326820e81bf165c04280df0baa191c6af40df8722165c2c8808508ce037c1208d5f0c9e145c2cb80ed0b2e14ec87f834711d103b611f84230169037e06e8597010a164407180df0c96001a071cd630735037e2c8817d0bbe03740ee8597010a08fc00a8d6b024e181426585970a1a119c003866d0c9e037c17782c281bf143407c82c919d903762cb808509160e1c72a8d8705ce165c04291690b22090406e85170ace0e1c0be8347045e15d414f81ad05a20c54495870f0dc61d7429c820707ee05b479b851881bb23b407191691b0e0b9c2c880dd12f2037c2a58e870e0608b448240e381ba187c4bc40dd8b2e02142c8837b0ace0e1c0be8f09099a037400380e313e2456c18180b7072e360c23389fd1ac60ba41e4864f141a336a071c4cd0b2e07fc11782ef02e208fc8fc83450602317a06ec0dd01bf165c0428559125d03762a585910b2e02142b3838702fa15bc0d682311c8a10d438189050eba02dc6dd89b081730d442ce407d8172149c139807d0c09035e74e83870b22389c33b8e971ce606a47c281db0315034e1e9877881830c74791408b816e39641c8911723d216dc0c982e1011609c413d40858b2202143fc841f060621b400a80c114b22a5422688b711662bd457f8ae715de10740b8857b0956093431b8dbd05ea1c0c380829d0eae1ddc74884d50bf60cf428040c1883e0c0c43680150182034c0678a49238e36da069cadd148642a46de82f507e62b5c381829704561d5c52f90b11421033e2fb915281832a1c53e843108ba1a1c91a4081870e020205cc0b10a4e05aa05acc8b093a3222055c56b037605f204ac047009a04044d68602810f1644042c3f11c3d02062b5817c80fb15ac0be81bf0b01014e7ed80530f2901e648b8d5512c501de2a483ff092e1de203ac585046901c62af8009077501be2b9838507f60f6a028c7030f4a1492022c533130d010e8ab8516808309e4469403f91aa0a8446140138102004a01dc23f000500d62ad834880630b54165402f8d0e38a2005c57105da02d46f640039fc6323c0c68c9f06fa11c4187802f0006002c61b88c7076e063464f837d00622f04032811900760af401a8beb010a021c1f283e1017100be0c68c9f001630dc5cf8c0306fa00c45e0802f00060e6401f8beb008e021406280b900f23a9c071820d194a32540778c21019e111407e8f590d820974022807102323aac0f582da807f00c45e0800b186e063464f8003007e308453980df0226041c6528439192a0f5c81b86ab0e2606441bb403f80622f0403a8399031a327c0058c37173e300c067803f087203f436086ad01560f347909200807f0df42348edf04d20f34755803b057a01ba01ac305012900c6187800b186e41c47f1400b8236063464f800300ee002c08c80ef1842034c233847123062ce421c837d192632540bc80fd192e0c5c7dd86c1079a1c7c81c400b801603bc610400b990601dc0c68c9f008200c41ac837d06f20e041b98c971926329c64a8035032e0e7c18b80510d563aac3838fad00162faa018cc8300ee035c0c68c9f00062d2c60181b700862fac64b803100ee035c14b829d224e00fc35b4077831a327c0018bc100ee045c7a08c2100fa320c238818d193e0d641c086fb194d01f603b826d191d01de5e0818d193e03bc610807701820d6403e86c48183063476e8c9e80ef03bc6108c0301a203746498bc100ee00bc0608c8301da40fc192811f00821ad434a8299224d03be0c68c9f022611c41be8fe281bb2f040c68c9f01ba041461040dd831a327c233843901b903b635086b5052e449a06ec0771f7d035e060811b031a327c0018ca30906231c19a84668183000c465407d83060a747f58c8280070d6c0018fe2801701f40608fe51b3e0e641948c468007002c5f583410006045c08c8c830076300c06b8c2100162fac09a8c37194a126465180dd0d620e641dc8bc1207e0d7435040dd81ae308464a84450ee63d6435e825d04c21a7c6478c4703da051c41840d7994a33140058beb194a0d0408980031d65002e0778c3701ae002c6108133077d002e65280d701de) (ReplayFast.packedGroup 6 0x1243f6805700aa013400d805900b601f400c85690102011c6c78f651f6a10b432e8eab0fb217543f487bb0142028c12485170486097c37287de808f006402487ed0096011c036867b028606f404585890ad9022e02487ed00da1fa414f867b0fea185c28b8e030f461d2c2ff87ce80db1f8c3f4806d0a2e0d1c3ef89770d0901b603c806d0116050a051c1b903ea07ec10b80a48103015c02c82aa803302043fa87af00f2015c02a805900b61fa40a180190f76467c3d9808b85fa1eaa00cc05900ae01243f6807d0556006407a8036810301243f689770fbe1fa4040867b00da1f8c28b8ee90f9d020602c805705561fa44bb87df00fa01e417380490fda01547558d8f047a09143ec82ff0b9613b43e180b10b8501f63d5807d0f8601243f6805700aa016402d808b0f5e0b643dd8297010201e44bb83030fbe0bd428b408b8f5601f43e180791d0e1c0c371808112ee0c0c3ef84bf0a2d02063d5814300fb01e402487ed00ae015402c805b06020bf416b82d50fea145c3d787bb233e1fa203cd0d10f55012602487e300f21fd45dc87a10d1249143e740498f5601e43fa8047009201f409c90d10fbe046c17386130aee37643d086ff0d121e3409487c280fb01e43fa804d009613942c184e709d2050c3f481850bc217b43e986f10efe462c6a58e030a2d01e63d589bb0fa6011c02487650fd210f43e1406d8f56011c02485a280d73d3c15989a2807315cc8e64029800a0c0c27d400d800a19ec27f812b1e06398c28b80a1001a25e417a892e801b1644002867b06d613fc0958f031ce6398c4428609001a145c05080090abe08ec239867705ce0a940e6802904523654637831502e21c343a5807880530f342df83df0a99003628b80a1054a079c237803914ae13a40068c6f02e2245c069892a801b246c744897880130e3c4ca8591070e0014055855f001200a4006838f132a00141c38591033602ac040826b0abe00240ef81e100da01ac6b183190c4201f2035c0050abe00241358591070e02ac1c7800d03be02040f0806d03b6030c1ba8f231f72144c13d879f00d6095407a406d8c3e0d2c0f4854e801b00142c88081014201b40f0800c80db0e3c4ca8005070e1644055855f001200a67ae8319066d008e2818c0c801b1014152806c800b1644002837b001a385474e84050aba07e41c780b3011619ec00a80bd029e00a401182dd00da028614f8297123501b6658849f195900a6002800d1c2a3a74059859106f60e3c2ae808b002a02f40148c0b1f4a01b4061408b801a001478180d680db0d5427982a280471814170827a801b00140428559001a25fc14f8611004640f48ad82e701fe02bc18a870d0e161d2c37f85ff1b7a29f2011c085004601b4327800d01160c0c72b408b88ce08fc05780be80db00347398e631ed6119c11f80af193d008e002905701090016002806d004645a4731861f0cf6028c72180de800b0014045800d002a24b2002c08b004600142c8867b1e0619dc180892f053e24ac0018d951c7e2db463781710a2d022e002808b0c3e02841748005053e0c5438586ff1b7a145a045c2e900460014006888512fe12a414f90e480db008c739867b07e1008e036915b00460ba400a80050116031406e87051afe1e6c3848315053e02e41a240dd9d0e36f406e40c584c601b2045c06d22b6008c002826301163cfc52d83f31605028628b83f312f1022e4f983f3143d01b6036802305d2093400a800501420a7c79f80c501160c544f9870b0dfe0262050c06d0046143c72287050f3602844c280b99b6e19042438aa48143008c00a806d0a1e3914382879b018a288c2438f6680db02142c891690606398c30f80b7027601b403585790b6e3b52045c3150e86355a011c015004624ba013c015125d008e3aa8023002a009c2f6829f010a00544fc919114520c0c73191170b6e0402013c5ed08c23d3c3c08689146a355c0624023802a24c2002c0270172084c81e8023002a08a4002808b13fe288c50d8a1f05d20a7c23080a105ea27ca050c213207a02dc25e868f02ea3ccc7f98cb68117001405c80271fc2084c81e8023002a08a42c8822b01162a2c5178a9708c202dc11184bd0d1e46c414f81750a7e07141388f331fe6028462781d31791022e6c386090bc23f8410980150b22093474382e90e021bdc045829f051a05b425e85168117296c05b821d02ea05b4799828d01162992002c027000a03bc74387050f3619042408e5681df00141158027002a08a40778101842624ac6c385d5207a16445148a89016e088c296821d0d1e0a7c8398761067628e454240efa07a00d451680b70d1e01ac09d40358bda00d451a4005804e40f40118015018a00144fe810113f103160eb8938800b0ba412680271b0e182481e8229018a0a7c00285ed087a482c4f686f5016e475c10e40c585d2009c81e8a192406284a013c023002a0b9c1818027018a03bc0eb8105049a10f428782b10e0a1e6c24384b6820b27f4080c5ed01f300d46ab40ef818a009c00a80ef13fa27d46ab87950e9647bc4fb40ef818a009c18180ef1272286400289ec81df0314013830301ba36f4382879b0e7612da06ec9f1036a27aa062c027060600542aa822b018a3a1c382879b17ce28cc2438640818b28b4308829f146a1e543a585ff144d00d63ca874b08c2)))) (q (q (q (ReplayFast.packedGroup 6 0xc40358930806300d433d805508620ffc4978031018a00d433d8055086215241818213125615bc278859b0ed61d2c14f85b30c5d015606280350cf601ac1cc80550e9a104403f861f163e268c06085b31a410306062846680ff19ec49580d301822a2453a807f0e56344c27480c71de63b22069c92b01a62a1c14f84f11992042c69440d388c2119c690405580aa10ec0024055806a19ec4d0839123b20152062c0350b26456c31080c5019b356c6b786470c961152062c0c5073200d433d874d22b610c44d1899b133a47bc1c285730e8a120c3c383a5133d031601a867b0c42456c2c989a11346266c066829f0c221e1c2ff899c818325fc33d8a9680d701ac8ad89a31aae1e543a5915b134647bc4ce406b80d62a246ab87950e9617b48f783c71e9d01ae31c806b124600a4011406b818224ba01ace6300d600d44d2406b80d6398c4d1406b9d7e0b9c73185ed01a611846ab80c50f2a1e3c086874b1afe046c03540c18bda118406040d3a2fa249a066c5490eba01741719112818b17b4230899b0183123c73640bd8bda407439f403b8b2e08c401d40bb871a0d8205cc1bf072605f2057c6211e4643dc0609041065611648e9915480d302c416c86851ec9014e2a381250bae1da42519156805300a4042403f8b8a17047b74037930e260c4da8974805f0b9c02940238062235c01188d9006e19f40174037806e234401888d7005e1e3c6a5802311b200fc464857d11aa182c6e9403f804623641318491119900de01888d7005e1e3c6a5802314c62362018c02311b200c401a8517006e232424982fb1c1e1e8c3a588d5007e182c2ff88ca80cb092c065403791aa008c46c80350a2e15fc03282fb0cd21e8c3a580311186182c9178d5509d223347b0803680cb008c46c8491119a098c01bc02311b2234401a85170062230c17d8dfb0f461bdc21740358fc2008c01a88bf05ae00dc6c7868505ae363c0e1858905be08dc3678227075e07940af83c3227e067c8f24037806a22fc16b8031119e00dc469858905be08dc3678fd903ca0a0a01bc035117e0b5c01188d905e215a40e18b4911a900d60e180311186008c46c8037119e17f40ab90ab1d5e234c374855b1a9647742be8034806f23542b086010062230c01188d903861fc43d184fd006b093c4644031806222fc16c8fb50ad202c401a80af22ce06e436782370b12100c1d78473237a41e403480651f12136406d8036815f00c445f8023227a186a01ac031117e0b64058802311b2234c2b880350a2e08bc5dc87a50eba470c6ef88c6806b008c46c88d317721e943938e79006222fc0dc8bad09020b642b4848b049e232c13288c71192233c1c28eb88063008c46c8035118e00c446985710462470c020cacb0ecd00c6011861b0046236430b855b0eb600c446a829f0f1611d416f8516806b008c5ee861a805f36dc4654023805e235c01188bf006a010417388d5146a1e3c6bf80af0a2e3d4c46281b11c9502be01188bf005e235c26488d4806b008c45f802f11ae188446a8035119901066c388cb119200bc46b8023117e15546db87970eba19e42c2859311a614a428b4023805e235c3f0804104a20b4c3eb9161119e145c01188d3218a2352011c023015d010646a88c3005e235c2fc87e1037a01043ca874b23d6232a020c02f11ae355c6e188c700ea234a017c02f11a619ec020862111aa2334230829f08ce1f846698e1b05490106017888511a500be46588d508c623542f88055005e23241fe8573017223442c58041118e120c75d8385119e0e943c38f4e817323541fe85f11dd609fc46685492376231a020c597091609d41058bad0081015646a88bf00aa43fc4624055817223541578055118602c40078db51b42145c1a388d080ab08c42a580b911aa17cc84e88cf0c02158486387f111a21c343b58da109ae00e412b82590a2e23240e180548083010428b40b9817223542f385d90796233423383671196145c1178597005e23241fe848f1a423f7c64d40b98bbe3d4c3f0407188ce0852017c7e1000e165c03885171c220bfc017864f1cad01c62c88575045e0bbc26788d10c3e23548f787870eba440c8e188bf0616231a00cc01900e102be00c8114815700641ce40a58032059a051c01907cd027600c84f4811f006419b408b8032043a040c01903c501f600c861c80f300642f5406d8032173a02dc0190b91016600c850680af0064277405580321382027c0190971013600c846c8047008c2c286790057006414982348047161411a801900461884233802b0cda3c2c30f85df0cf6071c10a844904720b0408180d9065e0d5c1c4402b8046187c31085df080a10341ab802b00320ed41d683ed064207240e385228057177c03a853f08ed008e011838b0099008e011825101620f2c70680190b0a3a5c2ae85bb0b7e0dfc207825122c202c4180804f038201546d08fbd00ae00ac0b48fb90712084406682c701d100ae00c837f04a2157413e827b034a130413785131e4619fc079816100560d3c04681c9011d015e3c9809d04f901562ef8e248047006412891610b0a157402a85ab21de0b3c05d8e3f0a7a14fc5b6802304f6068411e826f0b5e13042dc4055803238342c28550809b16142ae817d05763832025c45b08a101262b887fc808f1054331401b8be2155a00cc07905ce) (ReplayFast.packedGroup 6 0x23448f80331222244c248846708c648ac0704033812a0e4404c89190b0e023448f8d6f1226124448d84611222119c6978483121a10140198bf88133023448f80951ade244c248891b08c2165c562817b12290256487808d123e246c27e87a30e9647bc488408d922218ac48580151185021e73985910c4219ec04380cc8067069c28b860b006638b40ed87a322ca41e203fc0b10cae156c2988ec71a9201fa041c23f0006019e28b8067012901fe1088443010501de212832080d312c40024013811a004a02cc59710d9015e0da8920808b01141428c72808b0a1461682891971010e0f98b56806f00dc677849d19e900de01b8ce7093e33d201bc46708720df40218c11006e30a4238811919660a5c7ac404399ea127c24e8ce7015233ba01bccf5006e12746774037822633d424f896d19cd00be2be849307b500060008039006e26244c2802f008a15244ae874512e6010c19388ee808726245dc8989130a15cc3d287a30eba1bdc3a5859b09d2169448e859b09e225ec274859f0c16354c117845f0a2e25a48ef8494806f00bc02280370086015c5dc87a50f421d7434482b5029645bc27489550b4a0174488405797721e84344916f064e238a021c03715f2256a01bc03912be00e44c385ed0b2e00bc2b980450a920e6401b915122de1e5c393905f064641744788f230635010600a8022807300041cc848d007200044c28001005e010424380230f9a1f242cb8991002a145c0928924808312242fb8597082e008c4c88516807301140178001007215cc1cc804112ba255485c85ed20ba238c87b89111fb61cdc3ca84e909e21bdc4ab8213181a0b9c80b4041800201141cc8597008210442b1404187320dba01cc0390ae61d14857895d0f2e355a01cc4f90bde0e141b4895d1e1a378415a4001805e01141cc85970002001c01c8411008217bc27c8fef051d010602089550046005491e4041870a15cc2cb86010ac2213424083a50e061d042a1804100fe008c8ad851708c6165c6a3876b098a02b40b182f88083254c1e580230116091c8ad89250132145a01cc007000200bc1c28573008a15241cc8597082200e44b8884d09020e943a08023002a256c4978e7d12ce456c28b822f00ee087c5a9891b015e08fa01cc0390e4e27144ad40398e82256c2a48e7d138a259c39480230c421dc458f8042800f00bc2b980450a92001c4c3803b12b601044b889c50e4a1ca46a587710cd20c4401c404192b6120c1c28573074a1e9423540078002165c0c7802f000e25541338974800f3aec147895f0daa1d9a000c3990b2e000432486530822165410c40018002015c3278481005e01141cc85970822001c4c3863517420102000c0570c9e120401780450732165c2088ba51742016403480010aa6118c0638f6915b601065dc849300821e92063c95f00e7002c471406989020d9c233855280b3193c00340578732165c2088595042901061c285730a921c9c396875d0a560ea475181cf007100be4a6805712a2010402b802f129e25443058597177201a43d1890f0e960a842ff894280af008c00a8152805f15244a6805712a200bc2ba87ad0a2e187c58f8022805f253402c84f9005e251a02cc045129a17b42a484b2805f01144a685ed20ba23842a4805712a213a427885a51292243c017821280af17b42b8860b061a002c5dc805d139613e447087a5121e248c4a382d3037a21aa024c12900ad01161cc875e80830c9c470403b89262532005c00b0ae201046eb91dd0f421a2425186408017011403992270f421bfc3d2875d0dbe152c1188615092201241fe83f7018e008c01d851700160bf488b812900b21d7c23e894e8017008c88b87c70016248a01dc1cd0b2e19840ff86850075031e565870880e70c9c4b340458046034c06384e9064e01144a68f6112f101162b88bb90f4a1d743d4868d0f421bfc3ab86e30dbe0c9c0e685970cc24904005892f008a01cc128918b0a2d034e0e685710b2e18d40698517047e0bcc25a81af0a9608c4371875d0412375c1e783d516b235f2069c02301020c9c2b891cb125d031e2a5823100820892062c2ed2339016e02d87d712c2151478582e705a6094433089670b5a0a6a02dc05b12d2249c17685e312cd016e4938571177212d43d0875d00b61bfc28b8e87045e23948e18bad091624e2060c91317721e9402e896900b6145c037c571211501765dc90290f41016e037805b00ba24e2037c75d0eae008c4b1806f21320cec06288e5018248b44a240c58eae258c3bd816d0eba3b9c49c872d004615c4135894507fa124c8dc85190262148428f82290f420f6c37f80a7043a0bf4722892680df258c30984ab004618d427484eb12c23b246ea805d177224e43d087a9065a1bfc346895300de23942d2815f12261dd420d848b00da35ca060c57107fa375a02dc5670ae2163c1c5848b02fa016c0d681c302361e0c493406f8eba1b7c3e8800b2156249c48982d521bd01763ae857107fe375c4728569037201bc2c78023049e2514249805d0bc2462c0b9406f91ca15a43ae8ee709d20ffc2a4872d0e4e07fc011857112c629044b0860109be358c916894509260e1403784c3074d01fe011807f0c3e162c120851480ff258c4b2896707fa152413f895280d70ba414b914680ab243446f919f127900d61a992168063)) (q (ReplayFast.packedGroup 6 0xabc330812f055e031415b401ba376006400e82ed055e156c006809505b60104125893d12b600ec4a680cb090601442be83f9070a145c393872d005e0f642098589041a08dc0dc80a7067625c411086010356008200cc01b0032005c02080230ab6048428b801d001a00ec50787a30e72009400b8041003a003401d80232346022c05082a52429009600c80170082256c006894d003a00ec01181290176259c219833f127a25e4245838b009e173200dc01d001a006c4918921125e099c492401ba3760074006892302e624bc2be84610036249200ec01d15c2006400e852e8043131c265850921c1007600e8023002a00340108e211cc63c0c20882690a2e40b47eb851d0a2a02ec63d8152804300740118015001a19ec208834314d20d34245905708ee02fc2ef8b1f0a2e019c11782d9125a25fc0228094803b00740118015001a008407780250082118c00b80b1004e252c031893b079614542338420804f005401c8056804b00944bf4021891646ec038401d8cf640b40bf401980de008a009c96501ca25aa006c023001a004c013801700320b6403b81fd15c2002c0ec40138066006432a8027002e02c400683910b2e161c00e80a5095e004c06d804d0c4a018c1d1401d8722102c0138033002e006416c864f00ee003404d83071a0a145c0fe8ae1093a134c6808f2f0479006601b80270066005c058800d0722192c34285970b0e018c0be8019003a445c91680a501b6102418f401d80ee009c00b8339003a00840a482bf1a7a0a0200ec077067200741c88027002e02a40368d59027204240554019872200cc325800d0d0a161c01380170b2e018c20580b10916427c00c8069006a01b203bc027002e01be16a808a806b0e8c199803500ed01a679185a51b460662006c0330916009c1c880870b22008c00b800d000a00542b491d905b202e406f8069009a038c08d8f230a2e026429d8e690b7900ce011803300de35bc0138391002e35b488f807d217201fc2ef80830ab6161c20584af02fa119c0a68215081216c407390731f56026c143408380de009c00b868500fd00ce03780270dae00ca037cd6f004e1fac6b68e5708ce19ec2ec808300de085417f83e30766051405f4083802e2eb4002406f9ada109c3f58d6f08ce0e4423d859101da11fa013c023004e01044bf806f0a2e01042ad800d02ee020c497824b0c2e3eca041c041130d01be12e839123b20e5416d8005008203a406c85150176119c4c3849119d5009e12e83910b2e009c011806f23b20e5416d80e90106415c06c823103aa02cc28a4083a22e48b41b8839123b20b6c074905701b21b347218469016901be01380230b2e145c117808300de1f1449940838722022c09482d708f6193c04140b391e20ab44714027808202cc0138022816709741c88023000a476405090910a2d01e60599139016d01ae16683030426080202ac2f7212a359471c40418046015400a825d00821454230804508ce0a841528b6716d60a5420e892480830104022825d004624b415080550be6456c28b822f0aea01ac49184410a76092430882ef1fea37e429086d880d7456c28b83cd237603ca020c0410542097402a846100d5010602a867b1fce14540208054808b09740118055055e01140e682a122c60b6c28b915b08ce0a9405d8cae80d719ec7f382a5231901160da82a10496015412e80230be6238c2b480f10c1e35543c0877f0f121bfc37586f30d1a1de428b83030b2606e415282e900f23a0c0358ca9197a03ec0b680c90c9e0112078c2a104960abc02a80230be614548ad851705d6114c3bc83d10e021bdc203407985d2101a02ac25d01ea03c4011812904ba03fc6e791bb0102468c6ad85370a2e01e43278277233e0154471826711c103fe305802306ce354c3bf8d4b1c5a0e5428b40f58be62b6c07a851506ce124446d40f595b6182c15080232376484449289210bfe099c3bf89231a962ee4716892d0a2e156c0524087810e35bc7398647079503ce01280010fa903be4ac8001126d039600588e4804b000449e401f804a007c072804c81d30b6c01b401b85e20a7c00d405780ae24f2070c5ed0c6e146c6c58be681bf094c7fb815d04f606742a0406180c2044206ec47f058e11d40be40db8b1a0e44257922d00260d2c0474007800e252a06ccd6f0c960292055cb210155035e248847881a7022c01140cd8d0200da063c2e1006d02de17885a081670bbc28b4087858a021a057c7950f463c02056c7310e6a352c3ca8f00815302dc05981ca813318c44b7897e808b0a2c2518044811b14d44a04017811a025448d80990c7217b400b8919015235bc48980ad0f461e843a586890de2355c27484bb121902b6046891f012a02a46b789130922005c48c891b0c160e447b68e3b0cc60b9c48b857f0a2e08340118d6d00fa05942f381508153005c48d80990bda023448f860b012a0f343da87b9090202a4489846109221cf42538aeb0bda02b2054c0a9004502b63d187a10e961a246ab86288153023448f809512360e446e78158802f246c04c85ed011a247c3058095015235bc1318481122e10ac8e889db09e21e5c24d801681530264046891f122605544884099923a00ce046891b012a0e44019848b1222243404c8d5b04c6046c48b86e1122a15840118dcf014a169c28b40999236) (ReplayFast.packedGroup 6 0x333201ec013054a00540508045187500ee04483df20dd00ce011802f0062004c15280a1002a0abc0228c3b181e2fb4068807b023a1b243568bed187604e424e818119a6136c66340318026013c069402f804600bc00a8044805f004c15280a119a900b602e80388057261c8478020803715dc14f87a30e961bdc3d2875705e2185c37e829109aa171407d833b00963d3a008c01b002100a63328010804b064c008401f8b2e010200ec55f0021006e0948587027e00ac02a4009801200d2008c011004a25fc2f6801d1ed6271c00d82af002a10c446d8ae88037004400d8024803b234c00e81d90252011a00ec8d3004a004400a801b803629f2008c025090a17dc31f87950e96282a007c49f19a9003600c805a800b008c00a80008007006401b4001800200bc01c4001800a000c00e898700020aa428b40018006007400289870002007c00682cd040624f2001c023001a000400f806b0002003c00f400180ae151c00680050022145c001800105da178c7be8487127900064a0803d00023d9c1c883310f2a25d43a5806112fa098c28a805f130d000e00280110a2e00a400140118a8e00443f787f300a500a61c585471a9212047be8ae0800700140068597007e09ac28a800301ae02dc6824003a2e607c41c58597007e00dc2a382e70126000c03181550c7a255c2258942803f001400dc01b12fd00769088004801f001428b82eb0366165c00d8e4b0e0a1e6c6db895a801b00ec02d800d008200142cb800f0a2e36f4382879b1b6e256c00dc29f087a01a2007c00f0606008a007c023205e145401d80050052003c66e848f004e10f44a6400f85d20012004c48511c500164978023000a007c496801b001e00744998033001203e44904005803a24cc0078515000a0074499800f003e24b4919903d0062248420281f904363a6a00fc01d00ae24ca00dc77d0065003e4978033001e24846ab836d0f29003e3088923003a24cc0e8838b003e123c011851500a20f2c007802d003601d2016c01d126600cc496804d094a24aa00fc01f0a2a11840198633124a0144233841d17520eac2b2829f0e6624a400b80bd06463c8c46e401f871600cc2f6801d1266074431083cb1a92401c00f800f090224942318791125a16142ae80751e4a037400dc14f00350076019892500a217dc30b801d0a2a1244214841d08ba1cf40568d75015e24b421b83f70e720c8c6c2833b00b224842ae838b005a0f1446e8f9b1d960fbc3c78c4512450166492801d0a2a124430b80330bee014405787391b0a0cec39e8d7507ee10a44968e7d1126248a00ec92f006624942fb8051003a248c33884fd12421e8401686891d96237200ec059124a00cc2fb80510cc2098c6b7892b003a1574016840511ba1554037863b013e026a02cc61700a22494019892d0a8e0164497892308c611042d4402d925e00cc305892500a200b4231892d0a8e055403685a90a2a1104491402d8c1600cc49282cd0a2e00b4494921b13d100b63058033124a01442b581d100e2248c0fc85e5037600b43ca8db6805b0e2c3a5914f1b92145427480c3005a023c0fb40718926115a037c92508c6014430580330c8a16a43c784e91a96030c27e8922805f00cc0da802e80db182c02c892480d3483430885ed05d209349058fb101c21bd43858407051a0c5406a80fd0942061c36190a70281019e39f822b1d190196169801680c70084067895e80c313ac35c8de102b501662fb8493090a10aa002c62100b200142f284ad1ab640f40dd81230266028a003cb9f000d002e0058034800f001c030405b800e0332014c00700510166003808480af001c02c4055800e47a2028c0070a09013e0038aec807b001c01e404d800e1fe2023c0072389011600386808083001c343403f800e1a0a01dc00705c100e60038984806b001c4774033800e24c2017c00712b9009e003894e804b001c4c04021800e262200ec0070919006e6ac8dcf04b601b200cc00705c9004e16980d2801b031c003c0210036006400e8661000e030402d8012800f007401080190cc200348dd84110ebe001c24989cc8043006c00c801d0cc20034010849312ca46ec20881951399008600c800d1295001e00c801d0cc2003400389348037006400e86610d0a124421c8467017634d200cc019003a19849088025003a008400d8019055e00340138bad091624f41198172804f007400c800d00760154476402592b6006c05d801d0042006c00c82af004e05cc5d6802511c5009e013801d0902122c3288936804b006400e82ed004e124c70787a10dfe1e8c3a587390afa006c569800d0362031401f82b10e2224dc37885d10236122c27484471ae60cec0128188804f00344a140218036006400e8021001a0254020895a804300840208016804b177c823402185da0abc48d85d302e5006e00c801d055e00348dd801b00420254020893d0076253403280c50a2e0adc11b82a50625008600c82af003a00340128465003a198400c801b001a46ec0968021004a484400e86610572120400c82af001a185c1268fb3026e0ec40488abe804b003400e80192376198400d82b9090204b401082ed055e165c249857d07f2383c3d2806301ee185c393872d04ce011c4e2900d08b625c419d845116423d4200dd1bb00320abc00e8661001a006c16c808d0043))) (q (q (ReplayFast.packedGroup 3 0x3601180150002002c014800d0bda261a006c001001600a4006801311e20944094918b00f2145c033829f130d00360008007000a0032005c01d000a0084005801f800e000200ec547000a00744af86450f2a1d2c8f78986803b00042a3801f17721e84344864500e6017403280368007000c0004015800a0112001c0070005003e2ed80b1059e0064003c023027e008c009802f002a003c15280a1008a12740038cd2801f0b9c00980a1005e005c0188023002a0bf428b8033001e00ac2ba802d0be612742ab400f807a004c15280a1037a073400e800f008600ec0128c0f012e2f32007c01500260a940508045001e) (ReplayFast.packedGroup 2 0x4422b88e080071554075800d001e12440008661008a000c12886172316145c2bf8ffe801f00340078001000e185c005896711ca17b42aa84f700222512007c013004600040068129010202740248517001e3dfc701800711d223b40b8801a8027003430b82f10aaa008c0008dcf01020e0c28b82a70bb9)) (q (ReplayFast.packedGroup 1 0x283c3d4868d045616d401c4007803e006400b80070a2e04a489d400780060014010801f100200d2001c023000200340058007001e1244001800911da) (ReplayFast.packedGroup 0 0x11800100060014010800704a2462c28b800b0022007c01a80270926))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok25453 : (runProg 6 (evenMask 217) (s25453,get4 s25453 0) p25453).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit112466.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H1_R1_H1_R1_H4_R1_H1_R1_H1_R1_H3_R1.H4 := by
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
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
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
  have Z249 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z250 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z251 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z254 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z264 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z275 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z276 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z277 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z279 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z280 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z281 := (m.sepC 6 (by decide))
  have Z302 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z303 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z304 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z315 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z316 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z322 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z323 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z327 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z328 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z329 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z330 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z332 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z361 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z367 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z372 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z373 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z379 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z402 := (m.upC 8 0 [10, 0, 40] (by decide))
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
  have Z466 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z469 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z526 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z532 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z543 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z580 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z581 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z586 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z587 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z592 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z637 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z638 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z639 := (m.upC 12 1 [14, 4, 28] (by decide))
  have Z640 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z641 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z742 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z743 := (m.upC 14 1 [12, 10, 30] (by decide))
  have Z745 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z748 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z753 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z755 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z756 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z757 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z778 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z854 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z944 := (m.upC 18 1 [19, 16, 22] (by decide))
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
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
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
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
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
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1134 := (m.upC 22 0 [23, 18, 30] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1157 := (m.upC 22 1 [23, 20, 30] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1160 := (m.upC 22 1 [23, 18, 30] (by decide))
  have Z1163 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1164 := (m.upC 22 1 [23, 30, 54] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1178 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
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
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1330 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1332 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1346 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1347 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1396 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1474 := (m.upC 28 1 [29, 30, 24] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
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
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1593 := (m.upC 30 1 [28, 22, 14] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1611 := (m.upC 31 0 [30, 27, 23] (by decide))
  have Z1612 := (m.upC 31 0 [30, 27, 15] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1694 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1700 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1741 := (m.upC 33 1 [32, 35, 49] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1802 := (m.upC 34 1 [32, 38, 42] (by decide))
  have Z1803 := (m.upC 34 1 [32, 38, 50] (by decide))
  have Z1805 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1816 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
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
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1947 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1952 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1964 := (m.upC 37 1 [39, 45, 53] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1970 := (m.upC 37 1 [45, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1981 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1982 := (m.upC 38 0 [39, 34, 46] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1986 := (m.upC 38 0 [39, 46, 6] (by decide))
  have Z1995 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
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
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2060 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2062 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2066 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2123 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2138 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2140 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2147 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2149 := (m.upC 41 0 [43, 45, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2154 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2190 := (m.upC 42 0 [43, 40, 46] (by decide))
  have Z2193 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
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
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2328 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2359 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2360 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2362 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2365 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2382 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2400 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2406 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2409 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2418 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2455 := (m.upC 47 0 [46, 45, 43] (by decide))
  have Z2458 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2467 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2469 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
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
  have Z2600 := (m.upC 49 1 [51, 57, 33] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2606 := (m.upC 49 1 [57, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2609 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2639 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2648 := (m.upC 50 1 [51, 58, 18] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2659 := (m.upC 50 1 [58, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2662 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2667 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2668 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2670 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2671 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2672 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2674 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2675 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2677 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2678 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2681 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2689 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2692 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2698 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2699 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2704 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2705 := (m.upC 51 1 [49, 55, 19] (by decide))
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
  have Z2723 := (m.upC 52 0 [53, 60] (by decide))
  have Z2724 := (m.upC 52 0 [53, 36] (by decide))
  have Z2725 := (m.upC 52 0 [53, 20] (by decide))
  have Z2726 := (m.upC 52 0 [54, 48] (by decide))
  have Z2729 := (m.upC 52 0 [54, 20] (by decide))
  have Z2732 := (m.upC 52 0 [48, 20] (by decide))
  have Z2735 := (m.upC 52 0 [36, 20] (by decide))
  have Z2736 := (m.lowC 52 0 [53, 54, 48, 60, 36, 20] (by decide))
  have Z2737 := (m.upC 52 1 [53, 54] (by decide))
  have Z2738 := (m.upC 52 1 [53, 48] (by decide))
  have Z2740 := (m.upC 52 1 [53, 36] (by decide))
  have Z2741 := (m.upC 52 1 [53, 20] (by decide))
  have Z2742 := (m.upC 52 1 [54, 48] (by decide))
  have Z2744 := (m.upC 52 1 [54, 36] (by decide))
  have Z2745 := (m.upC 52 1 [54, 20] (by decide))
  have Z2747 := (m.upC 52 1 [48, 36] (by decide))
  have Z2748 := (m.upC 52 1 [48, 20] (by decide))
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
  have Z2835 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2836 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2844 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2845 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2846 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2848 := (m.upC 54 1 [52, 38, 22] (by decide))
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
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2902 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2905 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2914 := (m.upC 56 0 [57, 58] (by decide))
  have Z2916 := (m.upC 56 0 [57, 48] (by decide))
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
  have Z2936 := (m.upC 56 1 [58, 48] (by decide))
  have Z2937 := (m.upC 56 1 [58, 40] (by decide))
  have Z2938 := (m.upC 56 1 [58, 24] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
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
  have Z3036 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3072 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3110 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3116 := (m.upC 60 0 [62, 56, 52] (by decide))
  have Z3123 := (m.upC 60 0 [56, 52, 28] (by decide))
  have Z3148 := (m.upC 60 1 [56, 52, 44] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3196 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3197 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3201 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3203 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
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
  have Z3244 := (m.upC 62 1 [63, 58, 30] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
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
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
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
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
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
  have Z3976 := (m.poolC true [13, 14] [2] 0 1 (by decide))
  have Z3978 := (m.poolC true [13, 21] [1] 1 0 (by decide))
  have Z3980 := (m.poolC true [13, 21] [2] 0 1 (by decide))
  have Z3982 := (m.poolC true [13, 22] [1] 1 0 (by decide))
  have Z3984 := (m.poolC true [13, 22] [2] 0 1 (by decide))
  have Z3985 := (m.poolC true [13, 25] [1] 0 0 (by decide))
  have Z3986 := (m.poolC true [13, 25] [1] 1 0 (by decide))
  have Z3987 := (m.poolC true [13, 25] [2] 0 0 (by decide))
  have Z3988 := (m.poolC true [13, 25] [2] 0 1 (by decide))
  have Z3993 := (m.poolC true [13, 28] [1] 0 0 (by decide))
  have Z3994 := (m.poolC true [13, 28] [1] 1 0 (by decide))
  have Z3995 := (m.poolC true [13, 28] [2] 0 0 (by decide))
  have Z3996 := (m.poolC true [13, 28] [2] 0 1 (by decide))
  have Z4002 := (m.poolC true [13, 37] [1] 1 0 (by decide))
  have Z4007 := (m.poolC true [13, 38] [2] 0 0 (by decide))
  have Z4009 := (m.poolC true [13, 41] [1] 0 0 (by decide))
  have Z4010 := (m.poolC true [13, 41] [1] 1 0 (by decide))
  have Z4011 := (m.poolC true [13, 41] [2] 0 0 (by decide))
  have Z4012 := (m.poolC true [13, 41] [2] 0 1 (by decide))
  have Z4015 := (m.poolC true [13, 42] [2] 0 0 (by decide))
  have Z4016 := (m.poolC true [13, 42] [2] 0 1 (by decide))
  have Z4026 := (m.poolC true [13, 49] [1] 1 0 (by decide))
  have Z4027 := (m.poolC true [13, 49] [2] 0 0 (by decide))
  have Z4028 := (m.poolC true [13, 49] [2] 0 1 (by decide))
  have Z4030 := (m.poolC true [13, 50] [1] 1 0 (by decide))
  have Z4031 := (m.poolC true [13, 50] [2] 0 0 (by decide))
  have Z4032 := (m.poolC true [13, 50] [2] 0 1 (by decide))
  have Z4034 := (m.poolC true [13, 55] [1] 1 0 (by decide))
  have Z4036 := (m.poolC true [13, 55] [2] 0 1 (by decide))
  have Z4038 := (m.poolC true [13, 59] [1] 1 0 (by decide))
  have Z4039 := (m.poolC true [13, 59] [2] 0 0 (by decide))
  have Z4040 := (m.poolC true [13, 59] [2] 0 1 (by decide))
  have Z4042 := (m.poolC true [13, 61] [1] 1 0 (by decide))
  have Z4044 := (m.poolC true [13, 61] [2] 0 1 (by decide))
  have Z4045 := (m.poolC true [13, 62] [1] 0 0 (by decide))
  have Z4046 := (m.poolC true [13, 62] [1] 1 0 (by decide))
  have Z4047 := (m.poolC true [13, 62] [2] 0 0 (by decide))
  have Z4048 := (m.poolC true [13, 62] [2] 0 1 (by decide))
  have Z4066 := (m.poolC true [14, 28] [1] 1 0 (by decide))
  have Z4081 := (m.poolC true [14, 41] [1] 0 0 (by decide))
  have Z4082 := (m.poolC true [14, 41] [1] 1 0 (by decide))
  have Z4098 := (m.poolC true [14, 49] [1] 1 0 (by decide))
  have Z4106 := (m.poolC true [14, 55] [1] 1 0 (by decide))
  have Z4108 := (m.poolC true [14, 55] [2] 0 1 (by decide))
  have Z4110 := (m.poolC true [14, 59] [1] 1 0 (by decide))
  have Z4112 := (m.poolC true [14, 59] [2] 0 1 (by decide))
  have Z4122 := (m.poolC true [21, 22] [1] 1 0 (by decide))
  have Z4126 := (m.poolC true [21, 25] [1] 1 0 (by decide))
  have Z4134 := (m.poolC true [21, 28] [1] 1 0 (by decide))
  have Z4142 := (m.poolC true [21, 37] [1] 1 0 (by decide))
  have Z4146 := (m.poolC true [21, 38] [1] 1 0 (by decide))
  have Z4150 := (m.poolC true [21, 41] [1] 1 0 (by decide))
  have Z4154 := (m.poolC true [21, 42] [1] 1 0 (by decide))
  have Z4166 := (m.poolC true [21, 49] [1] 1 0 (by decide))
  have Z4170 := (m.poolC true [21, 50] [1] 1 0 (by decide))
  have Z4174 := (m.poolC true [21, 55] [1] 1 0 (by decide))
  have Z4178 := (m.poolC true [21, 59] [1] 1 0 (by decide))
  have Z4182 := (m.poolC true [21, 61] [1] 1 0 (by decide))
  have Z4186 := (m.poolC true [21, 62] [1] 1 0 (by decide))
  have Z4198 := (m.poolC true [22, 28] [1] 1 0 (by decide))
  have Z4206 := (m.poolC true [22, 37] [1] 1 0 (by decide))
  have Z4210 := (m.poolC true [22, 38] [1] 1 0 (by decide))
  have Z4213 := (m.poolC true [22, 41] [1] 0 0 (by decide))
  have Z4214 := (m.poolC true [22, 41] [1] 1 0 (by decide))
  have Z4215 := (m.poolC true [22, 41] [2] 0 0 (by decide))
  have Z4230 := (m.poolC true [22, 49] [1] 1 0 (by decide))
  have Z4234 := (m.poolC true [22, 50] [1] 1 0 (by decide))
  have Z4235 := (m.poolC true [22, 50] [2] 0 0 (by decide))
  have Z4238 := (m.poolC true [22, 55] [1] 1 0 (by decide))
  have Z4242 := (m.poolC true [22, 59] [1] 1 0 (by decide))
  have Z4246 := (m.poolC true [22, 61] [1] 1 0 (by decide))
  have Z4250 := (m.poolC true [22, 62] [1] 1 0 (by decide))
  have Z4258 := (m.poolC true [25, 28] [1] 1 0 (by decide))
  have Z4266 := (m.poolC true [25, 37] [1] 1 0 (by decide))
  have Z4270 := (m.poolC true [25, 38] [1] 1 0 (by decide))
  have Z4274 := (m.poolC true [25, 41] [1] 1 0 (by decide))
  have Z4278 := (m.poolC true [25, 42] [1] 1 0 (by decide))
  have Z4290 := (m.poolC true [25, 49] [1] 1 0 (by decide))
  have Z4294 := (m.poolC true [25, 50] [1] 1 0 (by decide))
  have Z4298 := (m.poolC true [25, 55] [1] 1 0 (by decide))
  have Z4302 := (m.poolC true [25, 59] [1] 1 0 (by decide))
  have Z4303 := (m.poolC true [25, 59] [2] 0 0 (by decide))
  have Z4306 := (m.poolC true [25, 61] [1] 1 0 (by decide))
  have Z4374 := (m.poolC true [28, 37] [1] 1 0 (by decide))
  have Z4378 := (m.poolC true [28, 38] [1] 1 0 (by decide))
  have Z4382 := (m.poolC true [28, 41] [1] 1 0 (by decide))
  have Z4386 := (m.poolC true [28, 42] [1] 1 0 (by decide))
  have Z4398 := (m.poolC true [28, 49] [1] 1 0 (by decide))
  have Z4406 := (m.poolC true [28, 55] [1] 1 0 (by decide))
  have Z4410 := (m.poolC true [28, 59] [1] 1 0 (by decide))
  have Z4414 := (m.poolC true [28, 61] [1] 1 0 (by decide))
  have Z4418 := (m.poolC true [28, 62] [1] 1 0 (by decide))
  have Z4474 := (m.poolC true [37, 41] [1] 1 0 (by decide))
  have Z4498 := (m.poolC true [37, 55] [1] 1 0 (by decide))
  have Z4502 := (m.poolC true [37, 59] [1] 1 0 (by decide))
  have Z4506 := (m.poolC true [37, 61] [1] 1 0 (by decide))
  have Z4510 := (m.poolC true [37, 62] [1] 1 0 (by decide))
  have Z4512 := (m.poolC true [37, 62] [2] 0 1 (by decide))
  have Z4514 := (m.poolC true [38, 41] [1] 1 0 (by decide))
  have Z4538 := (m.poolC true [38, 55] [1] 1 0 (by decide))
  have Z4540 := (m.poolC true [38, 55] [2] 0 1 (by decide))
  have Z4542 := (m.poolC true [38, 59] [1] 1 0 (by decide))
  have Z4546 := (m.poolC true [38, 61] [1] 1 0 (by decide))
  have Z4548 := (m.poolC true [38, 61] [2] 0 1 (by decide))
  have Z4566 := (m.poolC true [41, 49] [1] 1 0 (by decide))
  have Z4567 := (m.poolC true [41, 49] [2] 0 0 (by decide))
  have Z4570 := (m.poolC true [41, 50] [1] 1 0 (by decide))
  have Z4574 := (m.poolC true [41, 55] [1] 1 0 (by decide))
  have Z4578 := (m.poolC true [41, 59] [1] 1 0 (by decide))
  have Z4579 := (m.poolC true [41, 59] [2] 0 0 (by decide))
  have Z4582 := (m.poolC true [41, 61] [1] 1 0 (by decide))
  have Z4584 := (m.poolC true [41, 61] [2] 0 1 (by decide))
  have Z4586 := (m.poolC true [41, 62] [1] 1 0 (by decide))
  have Z4598 := (m.poolC true [42, 49] [1] 1 0 (by decide))
  have Z4600 := (m.poolC true [42, 49] [2] 0 1 (by decide))
  have Z4604 := (m.poolC true [42, 50] [2] 0 1 (by decide))
  have Z4606 := (m.poolC true [42, 55] [1] 1 0 (by decide))
  have Z4608 := (m.poolC true [42, 55] [2] 0 1 (by decide))
  have Z4610 := (m.poolC true [42, 59] [1] 1 0 (by decide))
  have Z4611 := (m.poolC true [42, 59] [2] 0 0 (by decide))
  have Z4612 := (m.poolC true [42, 59] [2] 0 1 (by decide))
  have Z4674 := (m.poolC true [49, 50] [1] 1 0 (by decide))
  have Z4678 := (m.poolC true [49, 55] [1] 1 0 (by decide))
  have Z4682 := (m.poolC true [49, 59] [1] 1 0 (by decide))
  have Z4686 := (m.poolC true [49, 61] [1] 1 0 (by decide))
  have Z4690 := (m.poolC true [49, 62] [1] 1 0 (by decide))
  have Z4692 := (m.poolC true [49, 62] [2] 0 1 (by decide))
  have Z4694 := (m.poolC true [50, 55] [1] 1 0 (by decide))
  have Z4698 := (m.poolC true [50, 59] [1] 1 0 (by decide))
  have Z4706 := (m.poolC true [50, 62] [1] 1 0 (by decide))
  have Z4710 := (m.poolC true [55, 59] [1] 1 0 (by decide))
  have Z4712 := (m.poolC true [55, 59] [2] 0 1 (by decide))
  have Z4713 := (m.poolC true [55, 61] [1] 0 0 (by decide))
  have Z4714 := (m.poolC true [55, 61] [1] 1 0 (by decide))
  have Z4715 := (m.poolC true [55, 61] [2] 0 0 (by decide))
  have Z4722 := (m.poolC true [59, 61] [1] 1 0 (by decide))
  have Z4726 := (m.poolC true [59, 62] [1] 1 0 (by decide))
  have Z4730 := (m.poolC true [61, 62] [1] 1 0 (by decide))
  have Z4733 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [13, 14, 22] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [13, 14, 25] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [13, 14, 28] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [13, 14, 37] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [13, 14, 38] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [13, 14, 41] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [13, 14, 49] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [13, 14, 50] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [13, 14, 55] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [13, 14, 59] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [13, 21, 38] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [13, 21, 50] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [13, 22, 25] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [13, 22, 28] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [13, 22, 38] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [13, 22, 42] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [13, 22, 49] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [13, 22, 50] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [13, 22, 59] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [13, 22, 62] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [13, 25, 38] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [13, 28, 38] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [13, 28, 42] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [13, 28, 50] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [13, 38, 41] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [13, 38, 42] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [13, 38, 49] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [13, 38, 50] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [13, 38, 55] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [13, 38, 59] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [13, 38, 61] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [13, 38, 62] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [13, 42, 49] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [13, 42, 50] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [13, 42, 61] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [13, 49, 61] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [13, 50, 55] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [13, 50, 61] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [13, 50, 62] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [14, 21, 41] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [14, 21, 59] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [14, 22, 41] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [14, 22, 59] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [14, 25, 55] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [14, 28, 38] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [14, 28, 41] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [14, 28, 49] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [14, 28, 55] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [14, 28, 59] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [14, 28, 61] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [14, 37, 38] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [14, 37, 41] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [14, 37, 50] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [14, 37, 55] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [14, 37, 59] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [14, 38, 41] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [14, 38, 42] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [14, 38, 50] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [14, 38, 55] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [14, 38, 59] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [14, 38, 61] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [14, 41, 42] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [14, 41, 49] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [14, 41, 50] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [14, 41, 55] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [14, 41, 59] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [14, 42, 50] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [14, 42, 55] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [14, 42, 59] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [14, 42, 61] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [14, 49, 50] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [14, 49, 55] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [14, 49, 59] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [14, 50, 55] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [14, 50, 59] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [14, 50, 61] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [14, 50, 62] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [14, 55, 59] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [14, 59, 61] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [14, 59, 62] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [21, 22, 42] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [21, 22, 59] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [21, 28, 42] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [21, 38, 61] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [21, 50, 61] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [22, 28, 38] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [22, 28, 41] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [22, 28, 42] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [22, 28, 55] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [22, 28, 59] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [22, 37, 41] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [22, 37, 59] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [22, 37, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [22, 38, 41] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [22, 38, 55] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [22, 41, 42] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [22, 41, 49] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [22, 41, 59] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [22, 42, 59] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [22, 49, 50] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [22, 49, 55] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [22, 49, 59] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [22, 50, 55] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [22, 50, 59] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [25, 59, 61] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [28, 37, 38] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [28, 38, 41] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 38, 55] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [28, 38, 59] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 38, 61] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [28, 41, 42] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 61] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [28, 42, 49] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [28, 42, 55] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 61] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 61] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [37, 38, 49] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [37, 38, 59] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [37, 38, 62] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [37, 42, 61] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [37, 50, 61] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [37, 50, 62] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [38, 41, 59] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [38, 41, 61] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [38, 49, 59] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [38, 50, 59] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [38, 50, 62] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [38, 55, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [38, 59, 61] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [41, 42, 50] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [41, 49, 50] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [41, 49, 55] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [41, 49, 62] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [41, 50, 55] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 61] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [41, 50, 62] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 59, 61] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [42, 50, 55] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [42, 50, 62] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 59, 61] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 55, 61] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [50, 55, 62] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 59, 61] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5990 := (m.poolC false [5, 29] [48] 1 0 (by decide))
  have Z5998 := (m.poolC false [5, 33] [48] 1 0 (by decide))
  have Z6006 := (m.poolC false [5, 39] [48] 1 0 (by decide))
  have Z6010 := (m.poolC false [5, 43] [48] 1 0 (by decide))
  have Z6026 := (m.poolC false [5, 63] [48] 1 0 (by decide))
  have Z6062 := (m.poolC false [6, 29] [48] 1 0 (by decide))
  have Z6070 := (m.poolC false [6, 33] [48] 1 0 (by decide))
  have Z6098 := (m.poolC false [6, 63] [48] 1 0 (by decide))
  have Z6122 := (m.poolC false [9, 23] [48] 1 0 (by decide))
  have Z6126 := (m.poolC false [9, 27] [48] 1 0 (by decide))
  have Z6130 := (m.poolC false [9, 29] [48] 1 0 (by decide))
  have Z6138 := (m.poolC false [9, 33] [48] 1 0 (by decide))
  have Z6146 := (m.poolC false [9, 39] [48] 1 0 (by decide))
  have Z6150 := (m.poolC false [9, 43] [48] 1 0 (by decide))
  have Z6162 := (m.poolC false [9, 51] [48] 1 0 (by decide))
  have Z6166 := (m.poolC false [9, 63] [48] 1 0 (by decide))
  have Z6194 := (m.poolC false [10, 29] [48] 1 0 (by decide))
  have Z6202 := (m.poolC false [10, 33] [48] 1 0 (by decide))
  have Z6206 := (m.poolC false [10, 34] [48] 1 0 (by decide))
  have Z6214 := (m.poolC false [10, 43] [48] 1 0 (by decide))
  have Z6222 := (m.poolC false [10, 46] [48] 1 0 (by decide))
  have Z6230 := (m.poolC false [10, 63] [48] 1 0 (by decide))
  have Z6254 := (m.poolC false [12, 29] [48] 1 0 (by decide))
  have Z6262 := (m.poolC false [12, 33] [48] 1 0 (by decide))
  have Z6354 := (m.poolC false [17, 23] [48] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 27] [48] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 29] [48] 1 0 (by decide))
  have Z6370 := (m.poolC false [17, 33] [48] 1 0 (by decide))
  have Z6382 := (m.poolC false [17, 43] [48] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 51] [48] 1 0 (by decide))
  have Z6398 := (m.poolC false [17, 63] [48] 1 0 (by decide))
  have Z6410 := (m.poolC false [18, 29] [48] 1 0 (by decide))
  have Z6418 := (m.poolC false [18, 33] [48] 1 0 (by decide))
  have Z6426 := (m.poolC false [18, 39] [48] 1 0 (by decide))
  have Z6430 := (m.poolC false [18, 43] [48] 1 0 (by decide))
  have Z6450 := (m.poolC false [23, 27] [48] 1 0 (by decide))
  have Z6454 := (m.poolC false [23, 29] [48] 1 0 (by decide))
  have Z6462 := (m.poolC false [23, 33] [48] 1 0 (by decide))
  have Z6469 := (m.poolC false [23, 39] [48] 0 0 (by decide))
  have Z6470 := (m.poolC false [23, 39] [48] 1 0 (by decide))
  have Z6478 := (m.poolC false [23, 45] [48] 1 0 (by decide))
  have Z6481 := (m.poolC false [23, 46] [48] 0 0 (by decide))
  have Z6486 := (m.poolC false [23, 51] [48] 1 0 (by decide))
  have Z6490 := (m.poolC false [23, 63] [48] 1 0 (by decide))
  have Z6493 := (m.poolC false [27, 29] [48] 0 0 (by decide))
  have Z6494 := (m.poolC false [27, 29] [48] 1 0 (by decide))
  have Z6502 := (m.poolC false [27, 33] [48] 1 0 (by decide))
  have Z6510 := (m.poolC false [27, 39] [48] 1 0 (by decide))
  have Z6513 := (m.poolC false [27, 43] [48] 0 0 (by decide))
  have Z6514 := (m.poolC false [27, 43] [48] 1 0 (by decide))
  have Z6515 := (m.poolC false [27, 43] [60] 0 0 (by decide))
  have Z6518 := (m.poolC false [27, 45] [48] 1 0 (by decide))
  have Z6526 := (m.poolC false [27, 51] [48] 1 0 (by decide))
  have Z6529 := (m.poolC false [27, 63] [48] 0 0 (by decide))
  have Z6530 := (m.poolC false [27, 63] [48] 1 0 (by decide))
  have Z6531 := (m.poolC false [27, 63] [60] 0 0 (by decide))
  have Z6534 := (m.poolC false [29, 30] [48] 1 0 (by decide))
  have Z6538 := (m.poolC false [29, 33] [48] 1 0 (by decide))
  have Z6546 := (m.poolC false [29, 39] [48] 1 0 (by decide))
  have Z6550 := (m.poolC false [29, 43] [48] 1 0 (by decide))
  have Z6562 := (m.poolC false [29, 51] [48] 1 0 (by decide))
  have Z6566 := (m.poolC false [29, 63] [48] 1 0 (by decide))
  have Z6570 := (m.poolC false [30, 33] [48] 1 0 (by decide))
  have Z6602 := (m.poolC false [33, 34] [48] 1 0 (by decide))
  have Z6606 := (m.poolC false [33, 39] [48] 1 0 (by decide))
  have Z6610 := (m.poolC false [33, 43] [48] 1 0 (by decide))
  have Z6614 := (m.poolC false [33, 45] [48] 1 0 (by decide))
  have Z6618 := (m.poolC false [33, 46] [48] 1 0 (by decide))
  have Z6622 := (m.poolC false [33, 51] [48] 1 0 (by decide))
  have Z6626 := (m.poolC false [33, 63] [48] 1 0 (by decide))
  have Z6634 := (m.poolC false [34, 43] [48] 1 0 (by decide))
  have Z6642 := (m.poolC false [34, 46] [48] 1 0 (by decide))
  have Z6650 := (m.poolC false [34, 63] [48] 1 0 (by decide))
  have Z6654 := (m.poolC false [39, 43] [48] 1 0 (by decide))
  have Z6658 := (m.poolC false [39, 45] [48] 1 0 (by decide))
  have Z6662 := (m.poolC false [39, 46] [48] 1 0 (by decide))
  have Z6666 := (m.poolC false [39, 51] [48] 1 0 (by decide))
  have Z6669 := (m.poolC false [39, 63] [48] 0 0 (by decide))
  have Z6670 := (m.poolC false [39, 63] [48] 1 0 (by decide))
  have Z6671 := (m.poolC false [39, 63] [60] 0 0 (by decide))
  have Z6674 := (m.poolC false [43, 45] [48] 1 0 (by decide))
  have Z6677 := (m.poolC false [43, 46] [48] 0 0 (by decide))
  have Z6678 := (m.poolC false [43, 46] [48] 1 0 (by decide))
  have Z6682 := (m.poolC false [43, 51] [48] 1 0 (by decide))
  have Z6686 := (m.poolC false [43, 63] [48] 1 0 (by decide))
  have Z6694 := (m.poolC false [45, 51] [48] 1 0 (by decide))
  have Z6702 := (m.poolC false [46, 51] [48] 1 0 (by decide))
  have Z6706 := (m.poolC false [46, 63] [48] 1 0 (by decide))
  have Z6710 := (m.poolC false [51, 63] [48] 1 0 (by decide))
  have Z6730 := (m.poolC false [5, 6, 63] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [5, 27, 63] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [5, 29, 30] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [5, 29, 63] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [5, 34, 63] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [5, 43, 63] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [5, 45, 63] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [5, 46, 63] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [6, 9, 63] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [6, 10, 63] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [6, 18, 63] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [6, 23, 45] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [6, 27, 63] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [6, 29, 63] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [6, 33, 63] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [6, 34, 63] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [6, 43, 63] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [6, 45, 63] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [6, 46, 63] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [6, 51, 63] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 23, 45] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 27, 45] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 27, 63] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 29, 63] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [9, 30, 39] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 51, 63] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [10, 18, 39] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [10, 18, 45] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [10, 23, 45] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [10, 23, 63] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 27, 45] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [10, 27, 63] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 29, 63] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [10, 30, 39] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 45] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [10, 39, 63] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [10, 43, 63] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [10, 46, 63] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [10, 51, 63] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [12, 23, 63] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [12, 27, 30] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [12, 27, 63] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [12, 39, 63] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [12, 51, 63] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 27, 45] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 29, 30] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [17, 43, 63] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 45, 63] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [17, 46, 63] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [18, 23, 30] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 27, 45] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 30, 39] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 30, 45] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 39, 63] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [18, 43, 63] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 46, 63] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [18, 51, 63] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 27, 29] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 29, 30] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 29, 39] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 29, 43] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [23, 29, 46] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [23, 29, 51] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 29, 63] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 30, 63] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 34, 63] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 43, 45] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [23, 43, 46] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 43, 63] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [23, 45, 46] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 45, 63] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 46, 63] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [27, 29, 30] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [27, 29, 33] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [27, 29, 39] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [27, 29, 43] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [27, 29, 46] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [27, 29, 63] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [27, 30, 45] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [27, 30, 63] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [27, 33, 45] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [27, 33, 63] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [27, 34, 63] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [27, 39, 46] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [27, 43, 45] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [27, 43, 63] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [27, 46, 63] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [27, 51, 63] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [29, 30, 33] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [29, 30, 43] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [29, 30, 46] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [29, 30, 51] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [29, 30, 63] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [29, 39, 43] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [29, 39, 46] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [29, 39, 63] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [29, 43, 45] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [29, 43, 46] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [29, 43, 51] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [29, 43, 63] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [29, 45, 46] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [29, 45, 63] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [29, 46, 63] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [30, 33, 39] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [30, 39, 43] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [30, 39, 63] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 43, 45] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [30, 43, 46] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [30, 43, 63] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [30, 45, 46] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [30, 46, 63] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [33, 34, 63] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [33, 43, 63] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [33, 45, 63] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [34, 43, 63] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [34, 46, 63] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [34, 51, 63] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [39, 43, 45] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [39, 43, 46] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [39, 43, 63] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [39, 45, 46] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [39, 45, 63] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [39, 46, 51] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [39, 46, 63] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [43, 45, 46] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [43, 45, 51] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [43, 45, 63] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [43, 46, 63] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [43, 51, 63] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [45, 46, 63] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [45, 51, 63] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [46, 51, 63] [] 0 0 (by decide))
  intro h16 h27 h30 h32 h48 h64 h78 h91 h96 h106 h109 h111 h112 h124
  have u16 := posOk (f:=f) (i:=16) ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mpr h16)
  have u27 := posOk (f:=f) (i:=27) ((cell (p:=z) (x:=26) (s:=0) (by decide) (by decide)).mpr h27)
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u48 := posOk (f:=f) (i:=48) ((cell (p:=z) (x:=47) (s:=0) (by decide) (by decide)).mpr h48)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u109 := posOk (f:=f) (i:=109) ((cell (p:=z) (x:=44) (s:=1) (by decide) (by decide)).mpr h109)
  have u111 := negOk (f:=f) (i:=111) (fun eq => h111 ((cell (p:=z) (x:=46) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u4 := Z141
  have u68 := Z142
  have u80 := (R u16 Z758 16)
  have u15 := (R u48 (R u32 (R u16 Z768 16) 32) 48)
  have u14 := (R u48 (R u32 (R u16 Z774 16) 32) 48)
  have u12 := (R u48 (R u32 (R u16 Z777 16) 32) 48)
  have u8 := (R u48 (R u32 (R u16 Z778 16) 32) 48)
  have u45 := (R u109 Z2295 109)
  have u53 := Z2719
  have u117 := Z2720
  have u57 := Z2912
  have u121 := Z2913
  have u125 := (R u121 (R u117 (R u109 Z3148 109) 117) 121)
  have good : Claims4 f s25453 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),(R Z4108 u15 15),(R u1 Z4 1),(R u1 Z4 1)⟩,⟨Z1132,(R Z5128 u106 106),Z1132,Z1132⟩,⟨(R u48 Z2047 48),Z7114,(R u48 Z2047 48),(R u48 Z2047 48)⟩,(R u121 Z2977 121)⟩,⟨⟨(R u65 Z207 65),(R Z4574 u106 106),(R u65 Z207 65),(R u65 Z207 65)⟩,⟨Z1339,(R Z5549 u106 106),Z1339,Z1339⟩,⟨Z2348,Z7641,Z2348,Z2348⟩,(R (R (R Z3313 u96 96) u112 112) u124 124)⟩,⟨⟨Z526,(R (R Z4779 u14 14) u78 78),Z526,Z526⟩,⟨Z1595,Z5865,Z1595,Z1595⟩,⟨Z2692,(R Z7790 u64 64),Z2692,Z2692⟩,Z3593⟩,⟨⟨(R Z969 u91 91),(R (R Z4899 u14 14) u78 78),(R Z969 u91 91),(R Z969 u91 91)⟩,⟨(R u68 Z1864 68),(R (R Z6566 u30 30) u64 64),(R u68 Z1864 68),(R u68 Z1864 68)⟩,(R u53 Z2822 53),Z3859⟩⟩,⟨⟨⟨(R u65 Z29 65),Z4198,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z1178,(R Z5187 u124 124),Z1178,Z1178⟩,⟨(R u121 Z2123 121),(R Z7237 u64 64),(R u121 Z2123 121),(R u121 Z2123 121)⟩,(R u121 Z3037 121)⟩,⟨⟨Z277,(R Z4682 u124 124),Z277,Z277⟩,⟨(R u32 Z1407 32),Z5662,(R u32 Z1407 32),(R u32 Z1407 32)⟩,⟨(R u48 (R u16 Z2467 16) 48),(R Z7682 u111 111),(R u48 (R u16 Z2467 16) 48),(R u48 (R u16 Z2467 16) 48)⟩,Z3375⟩,⟨⟨Z637,(R (R Z4814 u14 14) u78 78),Z637,Z637⟩,⟨Z1706,Z6150,Z1706,Z1706⟩,⟨(R u53 Z2725 53),(R Z7834 u111 111),(R u53 Z2725 53),(R u53 Z2725 53)⟩,Z3647⟩,⟨⟨(R u68 Z1008 68),(R Z4975 u15 15),(R u68 Z1008 68),(R u68 Z1008 68)⟩,⟨Z1939,(R Z6669 u64 64),Z1939,Z1939⟩,(R Z2884 u64 64),Z3882⟩⟩,⟨⟨⟨(R u4 (R u1 Z90 1) 4),(R Z4274 u106 106),(R u4 (R u1 Z90 1) 4),(R u4 (R u1 Z90 1) 4)⟩,⟨(R Z1232 u96 96),(R Z5271 u106 106),(R Z1232 u96 96),(R Z1232 u96 96)⟩,⟨Z2196,Z7490,Z2196,Z2196⟩,(R (R Z3182 u30 30) u64 64)⟩,⟨⟨(R u68 Z361 68),(R (R (R Z4734 u14 14) u15 15) u78 78),(R u68 Z361 68),(R u68 Z361 68)⟩,⟨Z1481,(R Z5744 u124 124),Z1481,Z1481⟩,⟨Z2602,Z7708,Z2602,Z2602⟩,Z3427⟩,⟨⟨Z811,(R (R Z4848 u14 14) u78 78),Z811,Z811⟩,⟨Z1787,Z6394,Z1787,Z1787⟩,(R (R u117 Z2752 117) u125 125),Z3761⟩,⟨⟨(R u117 Z1062 117),(R (R Z5012 u15 15) u106 106),(R u117 Z1062 117),(R u117 Z1062 117)⟩,⟨Z1971,(R Z6828 u64 64),Z1971,Z1971⟩,(R u57 Z2914 57),(R (R Z3995 u14 14) u78 78)⟩⟩,⟨⟨⟨(R u68 Z166 68),Z4418,(R u68 Z166 68),(R u68 Z166 68)⟩,⟨Z1302,Z5386,Z1302,Z1302⟩,⟨(R u48 Z2248 48),(R Z7577 u64 64),(R u48 Z2248 48),(R u48 Z2248 48)⟩,Z3211⟩,⟨⟨(R u65 Z427 65),(R (R Z4757 u14 14) u78 78),(R u65 Z427 65),(R u65 Z427 65)⟩,⟨(R (R Z1550 u78 78) u96 96),(R Z5781 u106 106),(R (R Z1550 u78 78) u96 96),(R (R Z1550 u78 78) u96 96)⟩,⟨Z2660,(R (R Z7740 u30 30) u64 64),Z2660,Z2660⟩,Z3538⟩,⟨⟨Z899,(R (R Z4870 u14 14) u78 78),Z899,Z899⟩,⟨(R u4 Z1828 4),(R Z6494 u30 30),(R u4 Z1828 4),(R u4 Z1828 4)⟩,(R u117 Z2784 117),Z3803⟩,⟨⟨Z1110,(R Z5050 u15 15),Z1110,Z1110⟩,⟨Z2009,(R Z6900 u64 64),Z2009,Z2009⟩,(R u121 Z2938 121),(R (R Z4034 u14 14) u78 78)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z4126,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨Z1153,Z5144,Z1153,Z1153⟩,⟨Z2062,Z7120,Z2062,Z2062⟩,Z2999⟩,⟨⟨(R u65 Z214 65),(R Z4584 u106 106),(R u65 Z214 65),(R u65 Z214 65)⟩,⟨(R u27 Z1349 27),(R Z5556 u124 124),(R u27 Z1349 27),(R u27 Z1349 27)⟩,⟨Z2365,(R Z7647 u30 30),Z2365,Z2365⟩,Z3331⟩,⟨⟨(R Z543 u91 91),(R (R Z4783 u14 14) u78 78),(R Z543 u91 91),(R Z543 u91 91)⟩,⟨(R (R Z1602 u91 91) u96 96),Z5998,(R (R Z1602 u91 91) u96 96),(R (R Z1602 u91 91) u96 96)⟩,⟨Z2704,(R Z7807 u64 64),Z2704,Z2704⟩,Z3614⟩,⟨⟨(R u4 Z978 4),(R (R Z4903 u14 14) u78 78),(R u4 Z978 4),(R u4 Z978 4)⟩,⟨(R u117 Z1903 117),Z6610,(R u117 Z1903 117),(R u117 Z1903 117)⟩,(R u117 Z2836 117),Z3864⟩⟩,⟨⟨⟨(R u65 Z33 65),(R Z4214 u106 106),(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z1182,Z5226,Z1182,Z1182⟩,⟨Z2138,(R (R Z7256 u30 30) u64 64),Z2138,Z2138⟩,(R Z3073 u64 64)⟩,⟨⟨(R (R Z302 u8 8) u15 15),Z4694,(R (R Z302 u8 8) u15 15),(R (R Z302 u8 8) u15 15)⟩,⟨(R (R Z1444 u91 91) u124 124),(R Z5671 u106 106),(R (R Z1444 u91 91) u124 124),(R (R Z1444 u91 91) u124 124)⟩,⟨(R u57 (R u53 Z2512 53) 57),(R Z7688 u30 30),(R u57 (R u53 Z2512 53) 57),(R u57 (R u53 Z2512 53) 57)⟩,Z3384⟩,⟨⟨(R u109 Z641 109),(R (R Z4820 u14 14) u78 78),(R u109 Z641 109),(R u109 Z641 109)⟩,⟨Z1735,Z6202,Z1735,Z1735⟩,⟨(R u53 Z2735 53),(R Z7840 u111 111),(R u53 Z2735 53),(R u53 Z2735 53)⟩,Z3677⟩,⟨⟨(R u68 Z1015 68),(R (R Z4992 u15 15) u106 106),(R u68 Z1015 68),(R u68 Z1015 68)⟩,⟨Z1948,(R Z6677 u111 111),Z1948,Z1948⟩,Z2895,Z3886⟩⟩,⟨⟨⟨(R u68 (R u65 Z116 65) 68),Z4298,(R u68 (R u65 Z116 65) 68),(R u68 (R u65 Z116 65) 68)⟩,⟨(R u57 (R u27 Z1239 27) 57),Z5281,(R u57 (R u27 Z1239 27) 57),(R u57 (R u27 Z1239 27) 57)⟩,⟨Z2217,(R Z7512 u30 30),Z2217,Z2217⟩,Z3197⟩,⟨⟨(R u68 Z373 68),(R (R (R Z4740 u14 14) u15 15) u78 78),(R u68 Z373 68),(R u68 Z373 68)⟩,⟨(R Z1495 u125 125),Z5749,(R Z1495 u125 125),(R Z1495 u125 125)⟩,⟨Z2609,(R Z7720 u111 111),Z2609,Z2609⟩,Z3446⟩,⟨⟨(R u65 Z843 65),(R (R Z4854 u14 14) u78 78),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z1802,Z6426,Z1802,Z1802⟩,(R u53 Z2756 53),Z3776⟩,⟨⟨(R u117 Z1069 117),(R (R (R Z5018 u15 15) u106 106) u124 124),(R u117 Z1069 117),(R u117 Z1069 117)⟩,⟨Z1975,Z6834,Z1975,Z1975⟩,(R u57 Z2921 57),(R (R (R Z4009 u14 14) u78 78) u106 106)⟩⟩,⟨⟨⟨(R u68 Z170 68),Z4506,(R u68 Z170 68),(R u68 Z170 68)⟩,⟨Z1319,(R Z5522 u106 106),Z1319,Z1319⟩,⟨(R (R Z2290 u106 106) u112 112),Z7583,(R (R Z2290 u106 106) u112 112),(R (R Z2290 u106 106) u112 112)⟩,(R Z3235 u64 64)⟩,⟨⟨Z436,(R (R Z4763 u14 14) u78 78),Z436,Z436⟩,⟨(R u32 (R u27 Z1554 27) 32),(R Z5785 u106 106),(R u32 (R u27 Z1554 27) 32),(R u32 (R u27 Z1554 27) 32)⟩,⟨Z2666,(R Z7759 u30 30),Z2666,Z2666⟩,Z3563⟩,⟨⟨Z914,(R (R Z4874 u14 14) u78 78),Z914,Z914⟩,⟨(R u4 Z1836 4),Z6514,(R u4 Z1836 4),(R u4 Z1836 4)⟩,(R u117 Z2788 117),Z3827⟩,⟨⟨Z1117,(R (R Z5055 u15 15) u124 124),Z1117,Z1117⟩,⟨Z2022,Z6978,Z2022,Z2022⟩,(R (R u121 Z2945 121) u125 125),(R (R (R Z4040 u14 14) u78 78) u124 124)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R Z4150 u106 106),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z1158,(R Z5153 u106 106),Z1158,Z1158⟩,⟨(R Z2077 u112 112),(R (R Z7136 u30 30) u64 64),(R Z2077 u112 112),(R Z2077 u112 112)⟩,(R u57 (R u27 Z3003 27) 57)⟩,⟨⟨Z228,Z4604,Z228,Z228⟩,⟨(R u27 Z1366 27),Z5579,(R u27 Z1366 27),(R u27 Z1366 27)⟩,⟨(R u48 Z2407 48),(R Z7659 u64 64),(R u48 Z2407 48),(R u48 Z2407 48)⟩,Z3351⟩,⟨⟨(R u68 Z580 68),(R (R (R Z4789 u14 14) u78 78) u106 106),(R u68 Z580 68),(R u68 Z580 68)⟩,⟨(R u32 (R u16 Z1614 16) 32),(R Z6062 u30 30),(R u32 (R u16 Z1614 16) 32),(R u32 (R u16 Z1614 16) 32)⟩,⟨Z2715,(R Z7817 u64 64),Z2715,Z2715⟩,Z3619⟩,⟨⟨(R u4 Z986 4),(R (R Z4918 u15 15) u124 124),(R u4 Z986 4),(R u4 Z986 4)⟩,⟨(R u117 (R u109 Z1911 109) 117),(R Z6626 u64 64),(R u117 (R u109 Z1911 109) 117),(R u117 (R u109 Z1911 109) 117)⟩,(R u117 Z2846 117),Z3874⟩⟩,⟨⟨⟨(R u4 (R u1 Z37 1) 4),Z4235,(R u4 (R u1 Z37 1) 4),(R u4 (R u1 Z37 1) 4)⟩,⟨(R u32 Z1197 32),(R Z5248 u106 106),(R u32 Z1197 32),(R u32 Z1197 32)⟩,⟨Z2149,(R Z7286 u64 64),Z2149,Z2149⟩,(R Z3078 u64 64)⟩,⟨⟨Z316,(R Z4712 u124 124),Z316,Z316⟩,⟨(R Z1469 u30 30),(R Z5702 u124 124),(R Z1469 u30 30),(R Z1469 u30 30)⟩,⟨(R u121 (R u117 Z2550 117) 121),(R (R Z7694 u30 30) u111 111),(R u121 (R u117 Z2550 117) 121),(R u121 (R u117 Z2550 117) 121)⟩,Z3412⟩,⟨⟨Z742,(R (R Z4824 u14 14) u78 78),Z742,Z742⟩,⟨(R Z1760 u106 106),(R Z6230 u64 64),(R Z1760 u106 106),(R Z1760 u106 106)⟩,⟨(R u117 Z2740 117),Z7844,(R u117 Z2740 117),(R u117 Z2740 117)⟩,Z3707⟩,⟨⟨(R u53 Z1032 53),(R Z5000 u15 15),(R u53 Z1032 53),(R u53 Z1032 53)⟩,⟨Z1957,Z6694,Z1957,Z1957⟩,Z2902,(R (R Z3982 u14 14) u78 78)⟩⟩,⟨⟨⟨(R (R (R u4 Z158 4) u8 8) u12 12),Z4374,(R (R (R u4 Z158 4) u8 8) u12 12),(R (R (R u4 Z158 4) u8 8) u12 12)⟩,⟨(R u121 Z1268 121),(R Z5300 u124 124),(R u121 Z1268 121),(R u121 Z1268 121)⟩,⟨(R Z2237 u111 111),Z7518,(R Z2237 u111 111),(R Z2237 u111 111)⟩,Z3201⟩,⟨⟨(R u1 Z392 1),(R (R (R Z4746 u14 14) u15 15) u78 78),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨(R Z1499 u125 125),(R Z5757 u106 106),(R Z1499 u125 125),(R Z1499 u125 125)⟩,⟨Z2634,Z7725,Z2634,Z2634⟩,Z3493⟩,⟨⟨Z859,(R (R Z4858 u14 14) u78 78),Z859,Z859⟩,⟨Z1813,Z6462,Z1813,Z1813⟩,(R u53 Z2760 53),Z3784⟩,⟨⟨Z1082,(R (R Z5026 u15 15) u124 124),Z1082,Z1082⟩,⟨Z1982,(R (R Z6847 u30 30) u64 64),Z1982,Z1982⟩,(R u57 Z2928 57),(R (R Z4015 u14 14) u78 78)⟩⟩,⟨⟨⟨(R u68 Z174 68),Z4538,(R u68 Z174 68),(R u68 Z174 68)⟩,⟨Z1329,(R Z5532 u106 106),Z1329,Z1329⟩,⟨(R (R (R Z2294 u106 106) u112 112) u124 124),Z7599,(R (R (R Z2294 u106 106) u112 112) u124 124),(R (R (R Z2294 u106 106) u112 112) u124 124)⟩,(R (R Z3258 u111 111) u125 125)⟩,⟨⟨(R (R Z466 u12 12) u14 14),(R (R Z4767 u14 14) u78 78),(R (R Z466 u12 12) u14 14),(R (R Z466 u12 12) u14 14)⟩,⟨(R u32 (R u27 Z1560 27) 32),Z5810,(R u32 (R u27 Z1560 27) 32),(R u32 (R u27 Z1560 27) 32)⟩,⟨Z2671,(R (R Z7763 u30 30) u111 111),Z2671,Z2671⟩,Z3570⟩,⟨⟨(R u27 Z935 27),(R (R (R Z4891 u14 14) u78 78) u124 124),(R u27 Z935 27),(R u27 Z935 27)⟩,⟨(R u68 Z1851 68),(R Z6529 u64 64),(R u68 Z1851 68),(R u68 Z1851 68)⟩,(R u53 Z2808 53),Z3831⟩,⟨⟨Z1121,(R Z5070 u124 124),Z1121,Z1121⟩,⟨(R Z2027 u111 111),(R Z7015 u64 64),(R Z2027 u111 111),(R Z2027 u111 111)⟩,(R u57 Z2949 57),(R (R Z4046 u14 14) u78 78)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z4174,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z1165,(R Z5162 u124 124),Z1165,Z1165⟩,⟨(R Z2082 u112 112),(R Z7172 u64 64),(R Z2082 u112 112),(R Z2082 u112 112)⟩,(R u57 Z3013 57)⟩,⟨⟨(R (R Z254 u8 8) u14 14),(R Z4611 u124 124),(R (R Z254 u8 8) u14 14),(R (R Z254 u8 8) u14 14)⟩,⟨(R u27 Z1396 27),Z5657,(R u27 Z1396 27),(R u27 Z1396 27)⟩,⟨(R u48 (R u16 Z2458 16) 48),Z7678,(R u48 (R u16 Z2458 16) 48),(R u48 (R u16 Z2458 16) 48)⟩,Z3357⟩,⟨⟨(R u68 Z592 68),(R (R Z4795 u14 14) u78 78),(R u68 Z592 68),(R u68 Z592 68)⟩,⟨(R u65 Z1689 65),Z6126,(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨(R u53 Z2721 53),(R Z7826 u64 64),(R u53 Z2721 53),(R u53 Z2721 53)⟩,Z3641⟩,⟨⟨(R u68 Z999 68),(R Z4948 u15 15),(R u68 Z999 68),(R u68 Z999 68)⟩,⟨Z1924,Z6654,Z1924,Z1924⟩,Z2878,Z3878⟩⟩,⟨⟨⟨(R u68 (R u65 Z63 65) 68),Z4250,(R u68 (R u65 Z63 65) 68),(R u68 (R u65 Z63 65) 68)⟩,⟨Z1221,Z5264,Z1221,Z1221⟩,⟨Z2189,Z7344,Z2189,Z2189⟩,Z3158⟩,⟨⟨Z328,(R Z4722 u124 124),Z328,Z328⟩,⟨Z1474,(R (R Z5714 u106 106) u124 124),Z1474,Z1474⟩,⟨Z2581,Z7701,Z2581,Z2581⟩,Z3418⟩,⟨⟨(R (R Z753 u80 80) u111 111),(R (R Z4840 u14 14) u78 78),(R (R Z753 u80 80) u111 111),(R (R Z753 u80 80) u111 111)⟩,⟨(R Z1764 u106 106),Z6358,(R Z1764 u106 106),(R Z1764 u106 106)⟩,⟨(R u117 Z2745 117),(R (R Z7850 u64 64) u111 111),(R u117 Z2745 117),(R u117 Z2745 117)⟩,Z3719⟩,⟨⟨(R u117 Z1053 117),(R Z5007 u15 15),(R u117 Z1053 117),(R u117 Z1053 117)⟩,⟨Z1965,(R Z6730 u64 64),Z1965,Z1965⟩,Z2906,(R (R Z3987 u14 14) u78 78)⟩⟩,⟨⟨⟨(R u68 Z162 68),Z4398,(R u68 Z162 68),(R u68 Z162 68)⟩,⟨(R u121 Z1280 121),Z5308,(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨(R Z2241 u111 111),(R Z7560 u64 64),(R Z2241 u111 111),(R Z2241 u111 111)⟩,(R Z3206 u125 125)⟩,⟨⟨(R u65 Z418 65),(R (R (R Z4750 u14 14) u15 15) u78 78),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨Z1544,(R (R Z5776 u106 106) u124 124),Z1544,Z1544⟩,⟨Z2648,(R Z7733 u30 30),Z2648,Z2648⟩,Z3521⟩,⟨⟨Z885,(R (R (R Z4864 u14 14) u78 78) u106 106),Z885,Z885⟩,⟨Z1818,(R Z6481 u111 111),Z1818,Z1818⟩,(R u117 Z2780 117),Z3792⟩,⟨⟨Z1104,(R (R Z5044 u15 15) u124 124),Z1104,Z1104⟩,⟨Z1998,(R Z6877 u64 64),Z1998,Z1998⟩,(R u121 Z2933 121),(R (R Z4028 u14 14) u78 78)⟩⟩,⟨⟨⟨(R u1 Z181 1),Z4548,(R u1 Z181 1),(R u1 Z181 1)⟩,⟨Z1335,(R Z5542 u106 106),Z1335,Z1335⟩,⟨(R (R (R u109 Z2344 109) u111 111) u125 125),(R (R Z7631 u64 64) u111 111),(R (R (R u109 Z2344 109) u111 111) u125 125),(R (R (R u109 Z2344 109) u111 111) u125 125)⟩,(R (R Z3263 u111 111) u125 125)⟩,⟨⟨(R (R Z492 u78 78) u106 106),(R (R Z4773 u14 14) u78 78),(R (R Z492 u78 78) u106 106),(R (R Z492 u78 78) u106 106)⟩,⟨Z1568,(R Z5814 u124 124),Z1568,Z1568⟩,⟨Z2677,Z7782,Z2677,Z2677⟩,Z3577⟩,⟨⟨(R Z964 u91 91),(R (R (R Z4895 u14 14) u78 78) u124 124),(R Z964 u91 91),(R Z964 u91 91)⟩,⟨(R u68 Z1859 68),(R Z6538 u30 30),(R u68 Z1859 68),(R u68 Z1859 68)⟩,(R u53 Z2818 53),Z3840⟩,⟨⟨Z1126,Z5106,Z1126,Z1126⟩,⟨(R u48 Z2032 48),(R Z7033 u64 64),(R u48 Z2032 48),(R u48 Z2032 48)⟩,(R u57 Z2953 57),(R (R Z4081 u15 15) u106 106)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),(R (R Z4110 u15 15) u124 124),(R u1 Z8 1),(R u1 Z8 1)⟩,⟨Z1134,(R Z5135 u124 124),Z1134,Z1134⟩,⟨(R Z2053 u8 8),(R Z7117 u64 64),(R Z2053 u8 8),(R Z2053 u8 8)⟩,(R u121 Z2979 121)⟩,⟨⟨(R u65 Z208 65),(R (R Z4578 u106 106) u124 124),(R u65 Z208 65),(R u65 Z208 65)⟩,⟨Z1340,(R Z5550 u106 106),Z1340,Z1340⟩,⟨(R u48 Z2359 48),(R Z7642 u64 64),(R u48 Z2359 48),(R u48 Z2359 48)⟩,(R (R Z3314 u96 96) u112 112)⟩,⟨⟨Z532,(R (R Z4780 u14 14) u78 78),Z532,Z532⟩,⟨Z1599,(R Z5866 u124 124),Z1599,Z1599⟩,⟨Z2693,(R Z7791 u111 111),Z2693,Z2693⟩,Z3594⟩,⟨⟨Z970,(R (R Z4900 u14 14) u78 78),Z970,Z970⟩,⟨Z1871,Z6570,Z1871,Z1871⟩,(R u117 Z2833 117),Z3860⟩⟩,⟨⟨⟨(R u65 Z30 65),Z4206,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z1179,(R Z5190 u124 124),Z1179,Z1179⟩,⟨(R u121 Z2125 121),Z7242,(R u121 Z2125 121),(R u121 Z2125 121)⟩,(R u121 Z3039 121)⟩,⟨⟨(R Z279 u78 78),Z4686,(R Z279 u78 78),(R Z279 u78 78)⟩,⟨(R (R Z1441 u91 91) u96 96),(R Z5668 u106 106),(R (R Z1441 u91 91) u96 96),(R (R Z1441 u91 91) u96 96)⟩,⟨(R u48 (R u16 Z2469 16) 48),(R Z7684 u64 64),(R u48 (R u16 Z2469 16) 48),(R u48 (R u16 Z2469 16) 48)⟩,Z3376⟩,⟨⟨(R u109 Z638 109),(R (R Z4815 u14 14) u78 78),(R u109 Z638 109),(R u109 Z638 109)⟩,⟨Z1712,Z6162,Z1712,Z1712⟩,⟨(R u53 Z2726 53),(R Z7836 u64 64),(R u53 Z2726 53),(R u53 Z2726 53)⟩,Z3651⟩,⟨⟨(R u68 Z1010 68),(R (R Z4976 u15 15) u124 124),(R u68 Z1010 68),(R u68 Z1010 68)⟩,⟨Z1942,(R Z6670 u64 64),Z1942,Z1942⟩,(R Z2885 u64 64),Z3883⟩⟩,⟨⟨⟨(R u4 (R u1 Z91 1) 4),Z4278,(R u4 (R u1 Z91 1) 4),(R u4 (R u1 Z91 1) 4)⟩,⟨(R Z1233 u96 96),(R Z5273 u106 106),(R Z1233 u96 96),(R Z1233 u96 96)⟩,⟨Z2198,Z7501,Z2198,Z2198⟩,(R Z3183 u30 30)⟩,⟨⟨(R u68 Z366 68),(R (R (R Z4735 u14 14) u15 15) u78 78),(R u68 Z366 68),(R u68 Z366 68)⟩,⟨Z1484,Z5746,Z1484,Z1484⟩,⟨Z2606,(R Z7711 u64 64),Z2606,Z2606⟩,Z3428⟩,⟨⟨(R u1 Z814 1),(R (R (R Z4849 u14 14) u78 78) u106 106),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z1789,(R Z6398 u64 64),Z1789,Z1789⟩,Z2753,Z3762⟩,⟨⟨(R u117 Z1064 117),(R (R Z5015 u15 15) u106 106),(R u117 Z1064 117),(R u117 Z1064 117)⟩,⟨Z1972,Z6831,Z1972,Z1972⟩,(R u57 Z2916 57),(R (R Z3996 u14 14) u78 78)⟩⟩,⟨⟨⟨(R u68 Z167 68),(R Z4474 u106 106),(R u68 Z167 68),(R u68 Z167 68)⟩,⟨(R Z1310 u30 30),(R Z5412 u124 124),(R Z1310 u30 30),(R Z1310 u30 30)⟩,⟨(R u48 Z2254 48),Z7579,(R u48 Z2254 48),(R u48 Z2254 48)⟩,(R Z3232 u64 64)⟩,⟨⟨(R u65 Z428 65),(R (R (R Z4758 u14 14) u78 78) u106 106),(R u65 Z428 65),(R u65 Z428 65)⟩,⟨(R Z1551 u78 78),(R Z5782 u106 106),(R Z1551 u78 78),(R Z1551 u78 78)⟩,⟨Z2661,(R Z7754 u30 30),Z2661,Z2661⟩,Z3540⟩,⟨⟨Z908,(R (R Z4871 u14 14) u78 78),Z908,Z908⟩,⟨(R u4 Z1831 4),Z6502,(R u4 Z1831 4),(R u4 Z1831 4)⟩,(R u117 Z2785 117),Z3806⟩,⟨⟨Z1113,(R (R Z5051 u15 15) u124 124),Z1113,Z1113⟩,⟨Z2010,(R Z6916 u64 64),Z2010,Z2010⟩,(R u121 Z2942 121),(R (R Z4036 u14 14) u78 78)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z4134,(R u1 Z14 1),(R u1 Z14 1)⟩,⟨Z1154,Z5146,Z1154,Z1154⟩,⟨Z2066,Z7123,Z2066,Z2066⟩,(R u57 Z3000 57)⟩,⟨⟨(R u65 Z218 65),(R Z4586 u106 106),(R u65 Z218 65),(R u65 Z218 65)⟩,⟨(R u27 Z1358 27),Z5557,(R u27 Z1358 27),(R u27 Z1358 27)⟩,⟨(R u109 Z2382 109),(R (R Z7649 u30 30) u111 111),(R u109 Z2382 109),(R u109 Z2382 109)⟩,Z3337⟩,⟨⟨(R Z544 u91 91),(R (R Z4785 u14 14) u78 78),(R Z544 u91 91),(R Z544 u91 91)⟩,⟨(R (R Z1604 u91 91) u96 96),Z6006,(R (R Z1604 u91 91) u96 96),(R (R Z1604 u91 91) u96 96)⟩,⟨Z2705,Z7810,Z2705,Z2705⟩,Z3615⟩,⟨⟨(R u4 Z980 4),(R Z4904 u15 15),(R u4 Z980 4),(R u4 Z980 4)⟩,⟨(R u117 (R u109 Z1905 109) 117),Z6614,(R u117 (R u109 Z1905 109) 117),(R u117 (R u109 Z1905 109) 117)⟩,(R u117 Z2843 117),Z3866⟩⟩,⟨⟨⟨(R u65 Z34 65),(R Z4215 u106 106),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R u32 Z1184 32),Z5231,(R u32 Z1184 32),(R u32 Z1184 32)⟩,⟨Z2140,Z7259,Z2140,Z2140⟩,(R Z3074 u64 64)⟩,⟨⟨(R (R Z303 u8 8) u15 15),(R Z4698 u124 124),(R (R Z303 u8 8) u15 15),(R (R Z303 u8 8) u15 15)⟩,⟨(R (R (R Z1445 u91 91) u96 96) u124 124),Z5678,(R (R (R Z1445 u91 91) u96 96) u124 124),(R (R (R Z1445 u91 91) u96 96) u124 124)⟩,⟨(R u57 (R u53 Z2518 53) 57),(R Z7689 u30 30),(R u57 (R u53 Z2518 53) 57),(R u57 (R u53 Z2518 53) 57)⟩,Z3385⟩,⟨⟨(R u109 Z644 109),(R (R Z4821 u14 14) u78 78),(R u109 Z644 109),(R u109 Z644 109)⟩,⟨Z1741,Z6206,Z1741,Z1741⟩,⟨(R u53 Z2736 53),(R (R Z7841 u64 64) u111 111),(R u53 Z2736 53),(R u53 Z2736 53)⟩,Z3683⟩,⟨⟨(R u68 Z1016 68),(R Z4997 u15 15),(R u68 Z1016 68),(R u68 Z1016 68)⟩,⟨Z1949,(R Z6678 u111 111),Z1949,Z1949⟩,Z2897,(R (R (R Z3976 u14 14) u15 15) u78 78)⟩⟩,⟨⟨⟨(R u68 (R u65 Z117 65) 68),(R Z4302 u124 124),(R u68 (R u65 Z117 65) 68),(R u68 (R u65 Z117 65) 68)⟩,⟨(R u57 Z1242 57),(R Z5282 u124 124),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨Z2223,Z7513,Z2223,Z2223⟩,Z3198⟩,⟨⟨(R u68 Z379 68),(R (R (R (R Z4741 u14 14) u15 15) u78 78) u106 106),(R u68 Z379 68),(R u68 Z379 68)⟩,⟨(R Z1496 u125 125),(R Z5750 u124 124),(R Z1496 u125 125),(R Z1496 u125 125)⟩,⟨Z2611,Z7721,Z2611,Z2611⟩,Z3488⟩,⟨⟨(R u65 Z845 65),(R (R Z4855 u14 14) u78 78),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨Z1803,Z6430,Z1803,Z1803⟩,(R u53 Z2757 53),Z3778⟩,⟨⟨Z1070,(R (R Z5019 u15 15) u106 106),Z1070,Z1070⟩,⟨Z1976,Z6837,Z1976,Z1976⟩,(R u57 Z2922 57),(R (R (R Z4010 u14 14) u78 78) u106 106)⟩⟩,⟨⟨⟨(R u68 Z171 68),Z4510,(R u68 Z171 68),(R u68 Z171 68)⟩,⟨Z1325,Z5528,Z1325,Z1325⟩,⟨(R (R (R Z2291 u106 106) u112 112) u124 124),Z7584,(R (R (R Z2291 u106 106) u112 112) u124 124),(R (R (R Z2291 u106 106) u112 112) u124 124)⟩,Z3237⟩,⟨⟨Z440,(R (R Z4764 u14 14) u78 78),Z440,Z440⟩,⟨(R u32 Z1555 32),(R (R Z5786 u106 106) u124 124),(R u32 Z1555 32),(R u32 Z1555 32)⟩,⟨Z2667,(R (R Z7760 u30 30) u111 111),Z2667,Z2667⟩,Z3564⟩,⟨⟨Z915,(R (R Z4875 u14 14) u78 78),Z915,Z915⟩,⟨(R u4 Z1837 4),Z6515,(R u4 Z1837 4),(R u4 Z1837 4)⟩,(R u117 Z2789 117),Z3828⟩,⟨⟨Z1118,(R Z5063 u106 106),Z1118,Z1118⟩,⟨(R Z2024 u111 111),(R Z6981 u64 64),(R Z2024 u111 111),(R Z2024 u111 111)⟩,Z2946,(R (R Z4042 u14 14) u78 78)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z4154,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z1160,(R (R Z5154 u106 106) u124 124),Z1160,Z1160⟩,⟨(R Z2078 u112 112),Z7139,(R Z2078 u112 112),(R Z2078 u112 112)⟩,(R u57 Z3010 57)⟩,⟨⟨(R (R Z249 u8 8) u14 14),Z4606,(R (R Z249 u8 8) u14 14),(R (R Z249 u8 8) u14 14)⟩,⟨(R u27 Z1367 27),(R Z5581 u124 124),(R u27 Z1367 27),(R u27 Z1367 27)⟩,⟨(R u48 Z2409 48),(R Z7666 u64 64),(R u48 Z2409 48),(R u48 Z2409 48)⟩,Z3352⟩,⟨⟨(R u68 Z581 68),(R (R Z4790 u14 14) u78 78),(R u68 Z581 68),(R u68 Z581 68)⟩,⟨(R u32 (R u16 Z1623 16) 32),Z6070,(R u32 (R u16 Z1623 16) 32),(R u32 (R u16 Z1623 16) 32)⟩,⟨(R Z2716 u124 124),(R Z7820 u111 111),(R Z2716 u124 124),(R Z2716 u124 124)⟩,Z3620⟩,⟨⟨(R u4 Z987 4),(R (R Z4927 u15 15) u106 106),(R u4 Z987 4),(R u4 Z987 4)⟩,⟨(R u117 Z1913 117),Z6634,(R u117 Z1913 117),(R u117 Z1913 117)⟩,(R u117 Z2847 117),Z3875⟩⟩,⟨⟨⟨(R u4 (R u1 Z38 1) 4),Z4238,(R u4 (R u1 Z38 1) 4),(R u4 (R u1 Z38 1) 4)⟩,⟨(R u32 Z1200 32),(R Z5255 u124 124),(R u32 Z1200 32),(R u32 Z1200 32)⟩,⟨Z2151,(R (R Z7291 u64 64) u111 111),Z2151,Z2151⟩,(R u57 (R u53 Z3110 53) 57)⟩,⟨⟨Z322,Z4713,Z322,Z322⟩,⟨(R Z1470 u30 30),Z5704,(R Z1470 u30 30),(R Z1470 u30 30)⟩,⟨(R u121 (R u117 Z2551 117) 121),(R (R Z7696 u30 30) u64 64),(R u121 (R u117 Z2551 117) 121),(R u121 (R u117 Z2551 117) 121)⟩,Z3413⟩,⟨⟨Z743,(R (R Z4825 u14 14) u78 78),Z743,Z743⟩,⟨Z1761,(R Z6254 u30 30),Z1761,Z1761⟩,⟨(R u117 Z2741 117),(R Z7845 u64 64),(R u117 Z2741 117),(R u117 Z2741 117)⟩,Z3708⟩,⟨⟨(R u53 Z1038 53),(R Z5001 u15 15),(R u53 Z1038 53),(R u53 Z1038 53)⟩,⟨Z1959,(R Z6702 u111 111),Z1959,Z1959⟩,Z2903,(R (R Z3984 u14 14) u78 78)⟩⟩,⟨⟨⟨(R u68 Z159 68),Z4378,(R u68 Z159 68),(R u68 Z159 68)⟩,⟨(R u121 Z1270 121),Z5303,(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨(R Z2238 u111 111),(R Z7521 u64 64),(R Z2238 u111 111),(R Z2238 u111 111)⟩,Z3203⟩,⟨⟨(R u1 Z398 1),(R (R (R Z4747 u14 14) u15 15) u78 78),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨Z1531,(R (R Z5758 u106 106) u124 124),Z1531,Z1531⟩,⟨Z2635,(R Z7726 u64 64),Z2635,Z2635⟩,Z3495⟩,⟨⟨Z864,(R (R (R Z4859 u14 14) u78 78) u106 106),Z864,Z864⟩,⟨Z1814,Z6469,Z1814,Z1814⟩,(R u53 Z2761 53),Z3786⟩,⟨⟨Z1088,(R Z5027 u15 15),Z1088,Z1088⟩,⟨Z1984,(R Z6862 u64 64),Z1984,Z1984⟩,(R u57 Z2929 57),(R (R Z4016 u14 14) u78 78)⟩⟩,⟨⟨⟨Z175,Z4540,Z175,Z175⟩,⟨Z1330,Z5538,Z1330,Z1330⟩,⟨(R u109 Z2328 109),Z7601,(R u109 Z2328 109),(R u109 Z2328 109)⟩,(R Z3259 u125 125)⟩,⟨⟨Z469,(R (R Z4768 u14 14) u78 78),Z469,Z469⟩,⟨(R u32 Z1562 32),(R Z5811 u124 124),(R u32 Z1562 32),(R u32 Z1562 32)⟩,⟨Z2672,(R (R Z7765 u30 30) u64 64),Z2672,Z2672⟩,Z3572⟩,⟨⟨Z940,(R (R Z4892 u14 14) u78 78),Z940,Z940⟩,⟨(R u68 Z1853 68),(R Z6530 u64 64),(R u68 Z1853 68),(R u68 Z1853 68)⟩,(R u53 Z2809 53),Z3833⟩,⟨⟨Z1123,Z5071,Z1123,Z1123⟩,⟨(R Z2028 u111 111),(R Z7021 u64 64),(R Z2028 u111 111),(R Z2028 u111 111)⟩,(R u57 Z2950 57),(R (R Z4047 u14 14) u78 78)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R Z4178 u124 124),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z1169,Z5163,Z1169,Z1169⟩,⟨Z2083,Z7221,Z2083,Z2083⟩,(R u57 (R u27 Z3014 27) 57)⟩,⟨⟨Z264,(R Z4612 u124 124),Z264,Z264⟩,⟨(R u27 Z1398 27),Z5659,(R u27 Z1398 27),(R u27 Z1398 27)⟩,⟨(R u48 Z2459 48),(R Z7679 u111 111),(R u48 Z2459 48),(R u48 Z2459 48)⟩,Z3359⟩,⟨⟨Z599,(R (R (R Z4796 u14 14) u78 78) u124 124),Z599,Z599⟩,⟨(R u65 Z1692 65),(R Z6130 u30 30),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R u53 Z2722 53),(R (R Z7831 u64 64) u111 111),(R u53 Z2722 53),(R u53 Z2722 53)⟩,Z3642⟩,⟨⟨(R u68 Z1002 68),(R Z4968 u15 15),(R u68 Z1002 68),(R u68 Z1002 68)⟩,⟨Z1928,Z6658,Z1928,Z1928⟩,(R Z2880 u64 64),Z3879⟩⟩,⟨⟨⟨(R u68 (R u65 Z64 65) 68),Z4258,(R u68 (R u65 Z64 65) 68),(R u68 (R u65 Z64 65) 68)⟩,⟨Z1224,(R Z5265 u124 124),Z1224,Z1224⟩,⟨Z2190,(R Z7352 u64 64),Z2190,Z2190⟩,(R Z3179 u64 64)⟩,⟨⟨Z329,(R Z4726 u124 124),Z329,Z329⟩,⟨Z1475,(R Z5715 u106 106),Z1475,Z1475⟩,⟨Z2582,Z7703,Z2582,Z2582⟩,Z3422⟩,⟨⟨(R (R Z755 u80 80) u111 111),(R (R Z4845 u14 14) u78 78),(R (R Z755 u80 80) u111 111),(R (R Z755 u80 80) u111 111)⟩,⟨Z1765,(R Z6362 u30 30),Z1765,Z1765⟩,⟨(R u117 Z2747 117),(R Z7851 u64 64),(R u117 Z2747 117),(R u117 Z2747 117)⟩,Z3756⟩,⟨⟨(R u117 Z1056 117),(R Z5008 u15 15),(R u117 Z1056 117),(R u117 Z1056 117)⟩,⟨Z1966,Z6740,Z1966,Z1966⟩,Z2907,(R (R Z3988 u14 14) u78 78)⟩⟩,⟨⟨⟨(R u68 Z163 68),Z4406,(R u68 Z163 68),(R u68 Z163 68)⟩,⟨(R Z1282 u91 91),(R Z5310 u124 124),(R Z1282 u91 91),(R Z1282 u91 91)⟩,⟨Z2242,(R Z7563 u64 64),Z2242,Z2242⟩,(R Z3207 u125 125)⟩,⟨⟨(R u65 Z421 65),(R (R Z4751 u14 14) u78 78),(R u65 Z421 65),(R u65 Z421 65)⟩,⟨(R (R Z1547 u78 78) u96 96),(R Z5778 u106 106),(R (R Z1547 u78 78) u96 96),(R (R Z1547 u78 78) u96 96)⟩,⟨Z2649,(R Z7736 u30 30),Z2649,Z2649⟩,Z3527⟩,⟨⟨Z887,(R (R (R (R Z4865 u14 14) u78 78) u106 106) u124 124),Z887,Z887⟩,⟨(R u4 Z1822 4),Z6486,(R u4 Z1822 4),(R u4 Z1822 4)⟩,(R u117 Z2781 117),Z3799⟩,⟨⟨Z1105,(R Z5047 u15 15),Z1105,Z1105⟩,⟨Z2001,(R Z6880 u64 64),Z2001,Z2001⟩,(R u121 Z2934 121),(R (R Z4030 u14 14) u78 78)⟩⟩,⟨⟨⟨(R u1 Z186 1),(R Z4566 u106 106),(R u1 Z186 1),(R u1 Z186 1)⟩,⟨Z1336,(R Z5545 u106 106),Z1336,Z1336⟩,⟨(R (R (R u109 Z2345 109) u111 111) u125 125),(R Z7632 u64 64),(R (R (R u109 Z2345 109) u111 111) u125 125),(R (R (R u109 Z2345 109) u111 111) u125 125)⟩,Z3292⟩,⟨⟨Z493,(R (R (R Z4774 u14 14) u78 78) u106 106),Z493,Z493⟩,⟨(R u27 Z1571 27),(R Z5857 u124 124),(R u27 Z1571 27),(R u27 Z1571 27)⟩,⟨Z2678,(R Z7786 u64 64),Z2678,Z2678⟩,Z3579⟩,⟨⟨Z966,(R (R Z4896 u14 14) u78 78),Z966,Z966⟩,⟨(R u68 Z1860 68),(R Z6546 u30 30),(R u68 Z1860 68),(R u68 Z1860 68)⟩,(R u53 Z2819 53),Z3841⟩,⟨⟨Z1127,Z5111,Z1127,Z1127⟩,⟨Z2033,(R (R Z7035 u64 64) u111 111),Z2033,Z2033⟩,(R u57 Z2954 57),(R (R Z4082 u15 15) u106 106)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),(R (R Z4112 u15 15) u124 124),(R u1 Z9 1),(R u1 Z9 1)⟩,⟨Z1135,Z5136,Z1135,Z1135⟩,⟨Z2059,(R Z7118 u30 30),Z2059,Z2059⟩,(R u121 Z2981 121)⟩,⟨⟨(R u65 Z212 65),(R (R Z4579 u106 106) u124 124),(R u65 Z212 65),(R u65 Z212 65)⟩,⟨(R u27 Z1346 27),Z5553,(R u27 Z1346 27),(R u27 Z1346 27)⟩,⟨(R u48 Z2360 48),(R Z7643 u30 30),(R u48 Z2360 48),(R u48 Z2360 48)⟩,(R (R (R Z3315 u96 96) u112 112) u124 124)⟩,⟨⟨(R Z540 u91 91),(R (R (R Z4781 u14 14) u78 78) u124 124),(R Z540 u91 91),(R Z540 u91 91)⟩,⟨(R (R Z1600 u91 91) u96 96),(R Z5869 u124 124),(R (R Z1600 u91 91) u96 96),(R (R Z1600 u91 91) u96 96)⟩,⟨Z2698,(R (R Z7795 u64 64) u111 111),Z2698,Z2698⟩,Z3596⟩,⟨⟨(R u4 Z973 4),(R (R (R Z4901 u14 14) u78 78) u124 124),(R u4 Z973 4),(R u4 Z973 4)⟩,⟨(R u53 Z1874 53),Z6602,(R u53 Z1874 53),(R u53 Z1874 53)⟩,(R u117 Z2834 117),Z3861⟩⟩,⟨⟨⟨(R u65 Z31 65),Z4210,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z1180,Z5224,Z1180,Z1180⟩,⟨(R u121 (R u109 Z2126 109) 121),Z7244,(R u121 (R u109 Z2126 109) 121),(R u121 (R u109 Z2126 109) 121)⟩,(R (R Z3050 u91 91) u124 124)⟩,⟨⟨(R Z280 u78 78),Z4690,(R Z280 u78 78),(R Z280 u78 78)⟩,⟨(R (R (R Z1442 u91 91) u96 96) u124 124),(R (R Z5669 u106 106) u124 124),(R (R (R Z1442 u91 91) u96 96) u124 124),(R (R (R Z1442 u91 91) u96 96) u124 124)⟩,⟨(R u48 (R u16 Z2472 16) 48),(R (R Z7686 u64 64) u111 111),(R u48 (R u16 Z2472 16) 48),(R u48 (R u16 Z2472 16) 48)⟩,Z3378⟩,⟨⟨Z639,(R (R (R Z4816 u14 14) u78 78) u106 106),Z639,Z639⟩,⟨Z1723,(R Z6166 u64 64),Z1723,Z1723⟩,⟨(R u53 Z2729 53),(R Z7837 u111 111),(R u53 Z2729 53),(R u53 Z2729 53)⟩,Z3671⟩,⟨⟨(R u68 Z1012 68),(R Z4977 u15 15),(R u68 Z1012 68),(R u68 Z1012 68)⟩,⟨Z1945,(R Z6671 u64 64),Z1945,Z1945⟩,Z2891,Z3884⟩⟩,⟨⟨⟨(R u4 (R u1 Z92 1) 4),Z4290,(R u4 (R u1 Z92 1) 4),(R u4 (R u1 Z92 1) 4)⟩,⟨(R Z1234 u96 96),(R (R Z5274 u106 106) u124 124),(R Z1234 u96 96),(R Z1234 u96 96)⟩,⟨Z2207,(R Z7502 u30 30),Z2207,Z2207⟩,(R (R Z3184 u30 30) u64 64)⟩,⟨⟨(R u68 Z367 68),(R (R (R Z4737 u14 14) u15 15) u78 78),(R u68 Z367 68),(R u68 Z367 68)⟩,⟨Z1485,(R Z5747 u124 124),Z1485,Z1485⟩,⟨Z2607,Z7713,Z2607,Z2607⟩,Z3441⟩,⟨⟨(R u1 Z817 1),(R (R Z4850 u14 14) u78 78),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨Z1796,(R Z6410 u30 30),Z1796,Z1796⟩,(R u53 Z2754 53),Z3763⟩,⟨⟨(R u117 Z1065 117),(R (R Z5016 u15 15) u106 106),(R u117 Z1065 117),(R u117 Z1065 117)⟩,⟨Z1973,Z6832,Z1973,Z1973⟩,(R u57 Z2918 57),(R (R Z4002 u14 14) u78 78)⟩⟩,⟨⟨⟨(R u68 Z168 68),Z4498,(R u68 Z168 68),(R u68 Z168 68)⟩,⟨(R Z1311 u30 30),(R Z5415 u124 124),(R Z1311 u30 30),(R Z1311 u30 30)⟩,⟨(R u48 Z2259 48),Z7580,(R u48 Z2259 48),(R u48 Z2259 48)⟩,(R Z3233 u64 64)⟩,⟨⟨(R u65 Z430 65),(R (R Z4759 u14 14) u78 78),(R u65 Z430 65),(R u65 Z430 65)⟩,⟨(R (R Z1552 u78 78) u96 96),(R (R Z5783 u106 106) u124 124),(R (R Z1552 u78 78) u96 96),(R (R Z1552 u78 78) u96 96)⟩,⟨Z2662,(R (R Z7756 u30 30) u111 111),Z2662,Z2662⟩,Z3548⟩,⟨⟨Z911,(R (R Z4872 u14 14) u78 78),Z911,Z911⟩,⟨(R u4 Z1833 4),Z6510,(R u4 Z1833 4),(R u4 Z1833 4)⟩,(R u117 Z2786 117),Z3823⟩,⟨⟨Z1114,(R Z5052 u15 15),Z1114,Z1114⟩,⟨Z2013,(R Z6958 u64 64),Z2013,Z2013⟩,(R u121 Z2943 121),(R (R (R Z4038 u14 14) u78 78) u124 124)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z4142,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z1156,(R Z5148 u106 106),Z1156,Z1156⟩,⟨Z2068,Z7124,Z2068,Z2068⟩,(R u57 Z3001 57)⟩,⟨⟨(R u65 Z219 65),Z4598,(R u65 Z219 65),(R u65 Z219 65)⟩,⟨(R u27 Z1363 27),(R Z5574 u124 124),(R u27 Z1363 27),(R u27 Z1363 27)⟩,⟨(R (R (R Z2400 u78 78) u106 106) u112 112),(R Z7650 u30 30),(R (R (R Z2400 u78 78) u106 106) u112 112),(R (R (R Z2400 u78 78) u106 106) u112 112)⟩,Z3339⟩,⟨⟨(R Z545 u91 91),(R (R Z4787 u14 14) u78 78),(R Z545 u91 91),(R Z545 u91 91)⟩,⟨(R u32 Z1611 32),Z6010,(R u32 Z1611 32),(R u32 Z1611 32)⟩,⟨(R Z2713 u124 124),(R Z7811 u64 64),(R Z2713 u124 124),(R Z2713 u124 124)⟩,Z3616⟩,⟨⟨(R u4 Z982 4),(R (R Z4911 u15 15) u106 106),(R u4 Z982 4),(R u4 Z982 4)⟩,⟨(R u117 Z1907 117),(R Z6618 u111 111),(R u117 Z1907 117),(R u117 Z1907 117)⟩,(R u117 Z2844 117),Z3868⟩⟩,⟨⟨⟨Z35,Z4230,Z35,Z35⟩,⟨Z1186,(R Z5232 u124 124),Z1186,Z1186⟩,⟨Z2145,Z7261,Z2145,Z2145⟩,(R Z3075 u64 64)⟩,⟨⟨(R Z304 u8 8),Z4706,(R Z304 u8 8),(R Z304 u8 8)⟩,⟨(R (R Z1446 u96 96) u124 124),Z5700,(R (R Z1446 u96 96) u124 124),(R (R Z1446 u96 96) u124 124)⟩,⟨(R u121 (R u117 Z2538 117) 121),(R Z7691 u30 30),(R u121 (R u117 Z2538 117) 121),(R u121 (R u117 Z2538 117) 121)⟩,Z3386⟩,⟨⟨(R u109 Z645 109),(R (R Z4822 u14 14) u78 78),(R u109 Z645 109),(R u109 Z645 109)⟩,⟨Z1744,Z6214,Z1744,Z1744⟩,⟨(R u117 Z2737 117),(R Z7842 u64 64),(R u117 Z2737 117),(R u117 Z2737 117)⟩,Z3684⟩,⟨⟨Z1023,(R Z4998 u15 15),Z1023,Z1023⟩,⟨Z1952,Z6682,Z1952,Z1952⟩,Z2899,(R (R Z3978 u14 14) u78 78)⟩⟩,⟨⟨⟨(R u68 (R u65 Z118 65) 68),(R Z4303 u124 124),(R u68 (R u65 Z118 65) 68),(R u68 (R u65 Z118 65) 68)⟩,⟨(R u57 (R u27 Z1248 27) 57),Z5298,(R u57 (R u27 Z1248 27) 57),(R u57 (R u27 Z1248 27) 57)⟩,⟨Z2224,Z7514,Z2224,Z2224⟩,Z3199⟩,⟨⟨Z387,(R (R (R Z4742 u14 14) u15 15) u78 78),Z387,Z387⟩,⟨(R Z1497 u125 125),(R Z5755 u106 106),(R Z1497 u125 125),(R Z1497 u125 125)⟩,⟨Z2613,(R Z7722 u64 64),Z2613,Z2613⟩,Z3489⟩,⟨⟨(R u65 Z849 65),(R (R (R Z4856 u14 14) u78 78) u124 124),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1805,Z6450,Z1805,Z1805⟩,(R u53 Z2758 53),Z3780⟩,⟨⟨Z1076,(R Z5024 u15 15),Z1076,Z1076⟩,⟨Z1977,(R Z6838 u64 64),Z1977,Z1977⟩,(R u57 Z2926 57),(R (R (R Z4011 u14 14) u78 78) u106 106)⟩⟩,⟨⟨⟨(R u68 Z172 68),Z4512,(R u68 Z172 68),(R u68 Z172 68)⟩,⟨Z1326,Z5530,Z1326,Z1326⟩,⟨(R (R Z2292 u106 106) u124 124),Z7586,(R (R Z2292 u106 106) u124 124),(R (R Z2292 u106 106) u124 124)⟩,Z3244⟩,⟨⟨(R (R Z461 u12 12) u14 14),(R (R (R Z4765 u14 14) u78 78) u124 124),(R (R Z461 u12 12) u14 14),(R (R Z461 u12 12) u14 14)⟩,⟨(R u32 Z1557 32),(R Z5788 u106 106),(R u32 Z1557 32),(R u32 Z1557 32)⟩,⟨Z2668,(R Z7761 u30 30),Z2668,Z2668⟩,Z3566⟩,⟨⟨Z917,(R (R Z4889 u14 14) u78 78),Z917,Z917⟩,⟨(R u4 Z1838 4),Z6518,(R u4 Z1838 4),(R u4 Z1838 4)⟩,Z2806,Z3829⟩,⟨⟨Z1119,Z5064,Z1119,Z1119⟩,⟨(R Z2025 u111 111),(R Z6991 u64 64),(R Z2025 u111 111),(R Z2025 u111 111)⟩,(R u57 Z2947 57),(R (R Z4044 u14 14) u78 78)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z4166,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z1163,(R Z5155 u106 106),Z1163,Z1163⟩,⟨(R Z2080 u112 112),(R Z7162 u64 64),(R Z2080 u112 112),(R Z2080 u112 112)⟩,(R u57 Z3011 57)⟩,⟨⟨(R (R Z250 u8 8) u14 14),Z4608,(R (R Z250 u8 8) u14 14),(R (R Z250 u8 8) u14 14)⟩,⟨Z1394,Z5582,Z1394,Z1394⟩,⟨Z2418,(R Z7672 u64 64),Z2418,Z2418⟩,Z3353⟩,⟨⟨(R u68 Z586 68),(R (R Z4793 u14 14) u78 78),(R u68 Z586 68),(R u68 Z586 68)⟩,⟨(R (R u32 (R Z1628 u30 30) 32) u64 64),(R Z6098 u64 64),(R (R u32 (R Z1628 u30 30) 32) u64 64),(R (R u32 (R Z1628 u30 30) 32) u64 64)⟩,⟨(R Z2717 u124 124),(R Z7822 u64 64),(R Z2717 u124 124),(R Z2717 u124 124)⟩,Z3633⟩,⟨⟨(R u4 Z989 4),(R Z4933 u15 15),(R u4 Z989 4),(R u4 Z989 4)⟩,⟨(R u117 (R u109 Z1914 109) 117),(R Z6642 u111 111),(R u117 (R u109 Z1914 109) 117),(R u117 (R u109 Z1914 109) 117)⟩,(R u117 Z2848 117),Z3876⟩⟩,⟨⟨⟨(R u4 (R u1 Z39 1) 4),(R Z4242 u124 124),(R u4 (R u1 Z39 1) 4),(R u4 (R u1 Z39 1) 4)⟩,⟨(R Z1205 u8 8),Z5257,(R Z1205 u8 8),(R Z1205 u8 8)⟩,⟨Z2154,(R Z7292 u64 64),Z2154,Z2154⟩,(R u57 (R u53 Z3116 53) 57)⟩,⟨⟨Z323,Z4714,Z323,Z323⟩,⟨(R Z1471 u30 30),Z5707,(R Z1471 u30 30),(R Z1471 u30 30)⟩,⟨Z2560,Z7699,Z2560,Z2560⟩,Z3415⟩,⟨⟨Z745,(R (R Z4838 u14 14) u78 78),Z745,Z745⟩,⟨(R Z1762 u106 106),Z6262,(R Z1762 u106 106),(R Z1762 u106 106)⟩,⟨(R u117 Z2742 117),(R (R Z7847 u64 64) u111 111),(R u117 Z2742 117),(R u117 Z2742 117)⟩,Z3710⟩,⟨⟨(R u53 Z1043 53),(R (R Z5002 u15 15) u106 106),(R u53 Z1043 53),(R u53 Z1043 53)⟩,⟨Z1961,(R (R Z6706 u64 64) u111 111),Z1961,Z1961⟩,Z2904,(R (R Z3985 u14 14) u78 78)⟩⟩,⟨⟨⟨(R u68 Z160 68),(R Z4382 u106 106),(R u68 Z160 68),(R u68 Z160 68)⟩,⟨(R u121 Z1271 121),(R Z5304 u124 124),(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨Z2239,(R Z7522 u30 30),Z2239,Z2239⟩,Z3204⟩,⟨⟨(R u1 Z402 1),(R (R (R (R Z4748 u14 14) u15 15) u78 78) u124 124),(R u1 Z402 1),(R u1 Z402 1)⟩,⟨Z1533,(R Z5774 u106 106),Z1533,Z1533⟩,⟨Z2639,(R (R Z7731 u64 64) u111 111),Z2639,Z2639⟩,Z3498⟩,⟨⟨Z879,(R (R (R Z4862 u14 14) u78 78) u106 106),Z879,Z879⟩,⟨Z1815,Z6470,Z1815,Z1815⟩,(R u53 Z2762 53),Z3787⟩,⟨⟨(R Z1098 u30 30),(R Z5042 u15 15),(R Z1098 u30 30),(R Z1098 u30 30)⟩,⟨Z1986,(R Z6868 u64 64),Z1986,Z1986⟩,(R u121 Z2930 121),(R (R Z4026 u14 14) u78 78)⟩⟩,⟨⟨⟨(R u1 Z176 1),(R Z4542 u124 124),(R u1 Z176 1),(R u1 Z176 1)⟩,⟨Z1331,(R Z5539 u124 124),Z1331,Z1331⟩,⟨(R u109 Z2330 109),(R Z7622 u64 64),(R u109 Z2330 109),(R u109 Z2330 109)⟩,(R (R Z3260 u111 111) u125 125)⟩,⟨⟨(R (R Z488 u78 78) u106 106),(R (R Z4770 u14 14) u78 78),(R (R Z488 u78 78) u106 106),(R (R Z488 u78 78) u106 106)⟩,⟨(R u27 Z1564 27),Z5812,(R u27 Z1564 27),(R u27 Z1564 27)⟩,⟨Z2674,(R (R (R Z7767 u30 30) u64 64) u111 111),Z2674,Z2674⟩,Z3574⟩,⟨⟨Z944,(R (R Z4893 u14 14) u78 78),Z944,Z944⟩,⟨(R u68 Z1854 68),(R Z6531 u64 64),(R u68 Z1854 68),(R u68 Z1854 68)⟩,(R u53 Z2810 53),Z3835⟩,⟨⟨Z1124,Z5103,Z1124,Z1124⟩,⟨(R Z2029 u111 111),(R Z7026 u64 64),(R Z2029 u111 111),(R Z2029 u111 111)⟩,(R u57 Z2951 57),(R (R Z4048 u14 14) u78 78)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z4182,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z1176,(R Z5184 u124 124),Z1176,Z1176⟩,⟨(R u57 Z2086 57),Z7223,(R u57 Z2086 57),(R u57 Z2086 57)⟩,(R u57 (R u27 Z3015 27) 57)⟩,⟨⟨(R Z275 u78 78),Z4674,(R Z275 u78 78),(R Z275 u78 78)⟩,⟨(R u32 (R u27 Z1399 27) 32),(R Z5660 u124 124),(R u32 (R u27 Z1399 27) 32),(R u32 (R u27 Z1399 27) 32)⟩,⟨(R u48 (R u16 Z2461 16) 48),Z7680,(R u48 (R u16 Z2461 16) 48),(R u48 (R u16 Z2461 16) 48)⟩,Z3372⟩,⟨⟨(R (R Z620 u14 14) u15 15),(R (R Z4797 u14 14) u78 78),(R (R Z620 u14 14) u15 15),(R (R Z620 u14 14) u15 15)⟩,⟨(R u65 Z1694 65),Z6138,(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨(R u53 Z2723 53),(R Z7832 u64 64),(R u53 Z2723 53),(R u53 Z2723 53)⟩,Z3644⟩,⟨⟨(R u68 Z1004 68),(R (R Z4969 u15 15) u106 106),(R u68 Z1004 68),(R u68 Z1004 68)⟩,⟨Z1935,(R Z6662 u111 111),Z1935,Z1935⟩,(R Z2881 u64 64),Z3880⟩⟩,⟨⟨⟨(R u68 (R u65 Z65 65) 68),Z4266,(R u68 (R u65 Z65 65) 68),(R u68 (R u65 Z65 65) 68)⟩,⟨(R Z1229 u96 96),Z5266,(R Z1229 u96 96),(R Z1229 u96 96)⟩,⟨Z2193,(R Z7387 u64 64),Z2193,Z2193⟩,(R (R Z3180 u30 30) u64 64)⟩,⟨⟨Z330,Z4730,Z330,Z330⟩,⟨Z1476,Z5723,Z1476,Z1476⟩,⟨Z2585,(R Z7704 u64 64),Z2585,Z2585⟩,Z3424⟩,⟨⟨(R (R Z756 u80 80) u111 111),(R (R (R Z4846 u14 14) u78 78) u124 124),(R (R Z756 u80 80) u111 111),(R (R Z756 u80 80) u111 111)⟩,⟨Z1773,Z6370,Z1773,Z1773⟩,⟨(R u117 Z2748 117),(R (R Z7852 u64 64) u111 111),(R u117 Z2748 117),(R u117 Z2748 117)⟩,Z3758⟩,⟨⟨(R u117 Z1058 117),(R (R Z5009 u15 15) u124 124),(R u117 Z1058 117),(R u117 Z1058 117)⟩,⟨Z1968,Z6795,Z1968,Z1968⟩,Z2908,(R (R Z3993 u14 14) u78 78)⟩⟩,⟨⟨⟨(R u68 Z164 68),(R Z4410 u124 124),(R u68 Z164 68),(R u68 Z164 68)⟩,⟨Z1288,(R Z5376 u106 106),Z1288,Z1288⟩,⟨(R u48 Z2243 48),(R (R Z7565 u64 64) u111 111),(R u48 Z2243 48),(R u48 Z2243 48)⟩,(R Z3208 u125 125)⟩,⟨⟨(R u65 Z422 65),(R (R Z4754 u14 14) u78 78),(R u65 Z422 65),(R u65 Z422 65)⟩,⟨(R Z1548 u96 96),(R Z5779 u106 106),(R Z1548 u96 96),(R Z1548 u96 96)⟩,⟨Z2658,(R (R Z7738 u30 30) u111 111),Z2658,Z2658⟩,Z3530⟩,⟨⟨Z895,(R (R (R Z4866 u14 14) u78 78) u106 106),Z895,Z895⟩,⟨(R u4 Z1825 4),(R Z6490 u64 64),(R u4 Z1825 4),(R u4 Z1825 4)⟩,(R u117 Z2782 117),Z3800⟩,⟨⟨Z1107,(R (R Z5048 u15 15) u124 124),Z1107,Z1107⟩,⟨Z2004,(R (R Z6882 u64 64) u111 111),Z2004,Z2004⟩,(R u121 Z2936 121),(R (R Z4031 u14 14) u78 78)⟩⟩,⟨⟨⟨(R u65 Z202 65),(R Z4567 u106 106),(R u65 Z202 65),(R u65 Z202 65)⟩,⟨Z1337,(R Z5547 u106 106),Z1337,Z1337⟩,⟨(R (R u109 Z2346 109) u125 125),(R Z7633 u30 30),(R (R u109 Z2346 109) u125 125),(R (R u109 Z2346 109) u125 125)⟩,(R (R Z3311 u112 112) u124 124)⟩,⟨⟨(R (R Z515 u12 12) u15 15),(R (R Z4775 u14 14) u78 78),(R (R Z515 u12 12) u15 15),(R (R Z515 u12 12) u15 15)⟩,⟨Z1593,(R Z5863 u124 124),Z1593,Z1593⟩,⟨Z2681,Z7787,Z2681,Z2681⟩,Z3589⟩,⟨⟨(R Z967 u91 91),(R (R Z4897 u14 14) u78 78),(R Z967 u91 91),(R Z967 u91 91)⟩,⟨(R u68 Z1862 68),(R Z6550 u30 30),(R u68 Z1862 68),(R u68 Z1862 68)⟩,(R u53 Z2820 53),Z3854⟩,⟨⟨Z1128,(R Z5112 u124 124),Z1128,Z1128⟩,⟨(R u48 Z2038 48),(R Z7036 u64 64),(R u48 Z2038 48),(R u48 Z2038 48)⟩,(R u57 Z2955 57),(R Z4098 u15 15)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z11 1),Z4122,(R u1 Z11 1),(R u1 Z11 1)⟩,⟨Z1151,Z5137,Z1151,Z1151⟩,⟨Z2060,Z7119,Z2060,Z2060⟩,(R (R Z2998 u106 106) u124 124)⟩,⟨⟨(R u65 Z213 65),(R Z4582 u106 106),(R u65 Z213 65),(R u65 Z213 65)⟩,⟨(R u27 Z1347 27),Z5555,(R u27 Z1347 27),(R u27 Z1347 27)⟩,⟨(R u48 Z2362 48),(R Z7646 u30 30),(R u48 Z2362 48),(R u48 Z2362 48)⟩,(R (R (R Z3316 u96 96) u112 112) u124 124)⟩,⟨⟨Z541,(R (R Z4782 u14 14) u78 78),Z541,Z541⟩,⟨(R (R Z1601 u91 91) u96 96),(R Z5990 u30 30),(R (R Z1601 u91 91) u96 96),(R (R Z1601 u91 91) u96 96)⟩,⟨Z2699,(R Z7802 u64 64),Z2699,Z2699⟩,Z3613⟩,⟨⟨(R u4 Z976 4),(R (R (R Z4902 u14 14) u78 78) u124 124),(R u4 Z976 4),(R u4 Z976 4)⟩,⟨(R u117 Z1900 117),Z6606,(R u117 Z1900 117),(R u117 Z1900 117)⟩,(R u117 Z2835 117),Z3862⟩⟩,⟨⟨⟨(R u65 Z32 65),(R Z4213 u106 106),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z1181,(R Z5225 u106 106),Z1181,Z1181⟩,⟨(R u121 (R u109 Z2128 109) 121),(R Z7247 u64 64),(R u121 (R u109 Z2128 109) 121),(R u121 (R u109 Z2128 109) 121)⟩,Z3072⟩,⟨⟨Z281,Z4692,Z281,Z281⟩,⟨(R (R (R Z1443 u91 91) u96 96) u124 124),(R Z5670 u106 106),(R (R (R Z1443 u91 91) u96 96) u124 124),(R (R (R Z1443 u91 91) u96 96) u124 124)⟩,⟨(R (R u48 Z2475 48) u64 64),(R Z7687 u64 64),(R (R u48 Z2475 48) u64 64),(R (R u48 Z2475 48) u64 64)⟩,Z3382⟩,⟨⟨(R u109 Z640 109),(R (R Z4817 u14 14) u78 78),(R u109 Z640 109),(R u109 Z640 109)⟩,⟨Z1729,(R Z6194 u30 30),Z1729,Z1729⟩,⟨(R u53 Z2732 53),(R Z7839 u64 64),(R u53 Z2732 53),(R u53 Z2732 53)⟩,Z3675⟩,⟨⟨(R u68 Z1013 68),(R Z4991 u15 15),(R u68 Z1013 68),(R u68 Z1013 68)⟩,⟨Z1947,Z6674,Z1947,Z1947⟩,Z2893,Z3885⟩⟩,⟨⟨⟨(R u68 (R u65 Z115 65) 68),Z4294,(R u68 (R u65 Z115 65) 68),(R u68 (R u65 Z115 65) 68)⟩,⟨Z1235,(R Z5275 u106 106),Z1235,Z1235⟩,⟨Z2210,(R Z7511 u64 64),Z2210,Z2210⟩,Z3196⟩,⟨⟨(R u68 Z372 68),(R (R (R Z4739 u14 14) u15 15) u78 78),(R u68 Z372 68),(R u68 Z372 68)⟩,⟨Z1487,Z5748,Z1487,Z1487⟩,⟨Z2608,(R Z7717 u64 64),Z2608,Z2608⟩,Z3445⟩,⟨⟨(R u65 Z840 65),(R (R Z4853 u14 14) u78 78),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z1799,Z6418,Z1799,Z1799⟩,(R u53 Z2755 53),Z3775⟩,⟨⟨(R u117 Z1067 117),(R (R Z5017 u15 15) u106 106),(R u117 Z1067 117),(R u117 Z1067 117)⟩,⟨Z1974,Z6833,Z1974,Z1974⟩,(R u57 Z2920 57),(R (R Z4007 u14 14) u78 78)⟩⟩,⟨⟨⟨(R u68 Z169 68),(R Z4502 u124 124),(R u68 Z169 68),(R u68 Z169 68)⟩,⟨Z1316,Z5521,Z1316,Z1316⟩,⟨(R (R (R Z2289 u106 106) u112 112) u124 124),Z7582,(R (R (R Z2289 u106 106) u112 112) u124 124),(R (R (R Z2289 u106 106) u112 112) u124 124)⟩,(R Z3234 u64 64)⟩,⟨⟨(R u65 Z431 65),(R (R Z4762 u14 14) u78 78),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨Z1553,(R Z5784 u106 106),Z1553,Z1553⟩,⟨Z2665,(R (R Z7758 u30 30) u64 64),Z2665,Z2665⟩,Z3550⟩,⟨⟨Z913,(R (R (R Z4873 u14 14) u78 78) u124 124),Z913,Z913⟩,⟨(R u4 Z1834 4),Z6513,(R u4 Z1834 4),(R u4 Z1834 4)⟩,(R u117 Z2787 117),Z3826⟩,⟨⟨Z1116,(R (R Z5054 u15 15) u124 124),Z1116,Z1116⟩,⟨Z2016,(R Z6970 u64 64),Z2016,Z2016⟩,(R u121 Z2944 121),(R (R (R Z4039 u14 14) u78 78) u124 124)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z4146,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z1157,(R Z5151 u106 106),Z1157,Z1157⟩,⟨Z2072,(R Z7127 u64 64),Z2072,Z2072⟩,(R u57 Z3002 57)⟩,⟨⟨Z225,Z4600,Z225,Z225⟩,⟨(R u27 Z1364 27),(R Z5578 u124 124),(R u27 Z1364 27),(R u27 Z1364 27)⟩,⟨(R u48 Z2406 48),(R (R Z7651 u30 30) u64 64),(R u48 Z2406 48),(R u48 Z2406 48)⟩,Z3341⟩,⟨⟨(R u68 Z574 68),(R (R Z4788 u14 14) u78 78),(R u68 Z574 68),(R u68 Z574 68)⟩,⟨(R u32 (R u16 Z1612 16) 32),(R Z6026 u64 64),(R u32 (R u16 Z1612 16) 32),(R u32 (R u16 Z1612 16) 32)⟩,⟨(R Z2714 u124 124),(R Z7814 u64 64),(R Z2714 u124 124),(R Z2714 u124 124)⟩,Z3617⟩,⟨⟨(R u4 Z984 4),(R Z4917 u15 15),(R u4 Z984 4),(R u4 Z984 4)⟩,⟨(R u117 Z1909 117),Z6622,(R u117 Z1909 117),(R u117 Z1909 117)⟩,(R u117 Z2845 117),Z3873⟩⟩,⟨⟨⟨(R u4 (R u1 Z36 1) 4),Z4234,(R u4 (R u1 Z36 1) 4),(R u4 (R u1 Z36 1) 4)⟩,⟨(R u32 Z1191 32),Z5233,(R u32 Z1191 32),(R u32 Z1191 32)⟩,⟨Z2147,(R Z7282 u64 64),Z2147,Z2147⟩,(R Z3077 u64 64)⟩,⟨⟨Z315,(R Z4710 u124 124),Z315,Z315⟩,⟨Z1447,Z5701,Z1447,Z1447⟩,⟨(R u121 (R u117 Z2544 117) 121),(R Z7692 u30 30),(R u121 (R u117 Z2544 117) 121),(R u121 (R u117 Z2544 117) 121)⟩,Z3390⟩,⟨⟨(R Z646 u78 78),(R (R (R Z4823 u14 14) u78 78) u124 124),(R Z646 u78 78),(R Z646 u78 78)⟩,⟨Z1750,(R Z6222 u111 111),Z1750,Z1750⟩,⟨(R u117 Z2738 117),(R Z7843 u111 111),(R u117 Z2738 117),(R u117 Z2738 117)⟩,Z3691⟩,⟨⟨(R u53 Z1027 53),(R (R Z4999 u15 15) u124 124),(R u53 Z1027 53),(R u53 Z1027 53)⟩,⟨Z1954,(R Z6686 u64 64),Z1954,Z1954⟩,Z2901,(R (R Z3980 u14 14) u78 78)⟩⟩,⟨⟨⟨(R u4 Z157 4),Z4306,(R u4 Z157 4),(R u4 Z157 4)⟩,⟨(R u57 (R u27 Z1250 27) 57),Z5299,(R u57 (R u27 Z1250 27) 57),(R u57 (R u27 Z1250 27) 57)⟩,⟨(R Z2236 u111 111),Z7517,(R Z2236 u111 111),(R Z2236 u111 111)⟩,Z3200⟩,⟨⟨(R u1 Z389 1),(R (R (R Z4745 u14 14) u15 15) u78 78),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R Z1498 u125 125),(R Z5756 u106 106),(R Z1498 u125 125),(R Z1498 u125 125)⟩,⟨Z2623,Z7723,Z2623,Z2623⟩,Z3491⟩,⟨⟨(R u65 Z854 65),(R (R Z4857 u14 14) u78 78),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨Z1808,(R Z6454 u30 30),Z1808,Z1808⟩,(R u53 Z2759 53),Z3782⟩,⟨⟨Z1079,(R Z5025 u15 15),Z1079,Z1079⟩,⟨Z1981,(R Z6839 u30 30),Z1981,Z1981⟩,(R u57 Z2927 57),(R (R (R Z4012 u14 14) u78 78) u106 106)⟩⟩,⟨⟨⟨(R u68 Z173 68),(R Z4514 u106 106),(R u68 Z173 68),(R u68 Z173 68)⟩,⟨Z1328,Z5531,Z1328,Z1328⟩,⟨(R (R Z2293 u112 112) u124 124),(R Z7587 u64 64),(R (R Z2293 u112 112) u124 124),(R (R Z2293 u112 112) u124 124)⟩,Z3246⟩,⟨⟨(R (R Z462 u12 12) u14 14),(R (R Z4766 u14 14) u78 78),(R (R Z462 u12 12) u14 14),(R (R Z462 u12 12) u14 14)⟩,⟨(R u32 (R u27 Z1558 27) 32),Z5807,(R u32 (R u27 Z1558 27) 32),(R u32 (R u27 Z1558 27) 32)⟩,⟨Z2670,(R (R Z7762 u30 30) u64 64),Z2670,Z2670⟩,Z3568⟩,⟨⟨(R u27 Z922 27),(R (R Z4890 u14 14) u78 78),(R u27 Z922 27),(R u27 Z922 27)⟩,⟨(R u68 Z1848 68),Z6526,(R u68 Z1848 68),(R u68 Z1848 68)⟩,(R u53 Z2807 53),Z3830⟩,⟨⟨Z1120,Z5069,Z1120,Z1120⟩,⟨Z2026,(R (R Z7000 u30 30) u64 64),Z2026,Z2026⟩,(R u57 Z2948 57),(R (R Z4045 u14 14) u78 78)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z4170,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z1164,Z5161,Z1164,Z1164⟩,⟨(R Z2081 u112 112),Z7165,(R Z2081 u112 112),(R Z2081 u112 112)⟩,(R u57 (R u27 Z3012 27) 57)⟩,⟨⟨(R Z251 u8 8),(R Z4610 u124 124),(R Z251 u8 8),(R Z251 u8 8)⟩,⟨(R u32 (R u27 Z1395 27) 32),(R Z5584 u124 124),(R u32 (R u27 Z1395 27) 32),(R u32 (R u27 Z1395 27) 32)⟩,⟨(R u48 Z2455 48),(R Z7677 u64 64),(R u48 Z2455 48),(R u48 Z2455 48)⟩,Z3355⟩,⟨⟨(R u68 Z587 68),(R (R Z4794 u14 14) u78 78),(R u68 Z587 68),(R u68 Z587 68)⟩,⟨(R u1 Z1663 1),Z6122,(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R Z2718 u124 124),(R Z7824 u111 111),(R Z2718 u124 124),(R Z2718 u124 124)⟩,Z3635⟩,⟨⟨(R u4 Z990 4),(R (R Z4934 u15 15) u124 124),(R u4 Z990 4),(R u4 Z990 4)⟩,⟨(R u117 (R u109 Z1917 109) 117),(R Z6650 u64 64),(R u117 (R u109 Z1917 109) 117),(R u117 (R u109 Z1917 109) 117)⟩,Z2859,Z3877⟩⟩,⟨⟨⟨(R u68 (R u65 Z62 65) 68),Z4246,(R u68 (R u65 Z62 65) 68),(R u68 (R u65 Z62 65) 68)⟩,⟨Z1212,(R Z5258 u106 106),Z1212,Z1212⟩,⟨Z2157,(R Z7342 u64 64),Z2157,Z2157⟩,(R u57 (R u53 Z3123 53) 57)⟩,⟨⟨Z327,Z4715,Z327,Z327⟩,⟨Z1473,(R Z5713 u106 106),Z1473,Z1473⟩,⟨Z2576,Z7700,Z2576,Z2576⟩,Z3417⟩,⟨⟨Z748,(R (R (R Z4839 u14 14) u78 78) u106 106),Z748,Z748⟩,⟨(R Z1763 u106 106),Z6354,(R Z1763 u106 106),(R Z1763 u106 106)⟩,⟨(R u117 Z2744 117),(R Z7848 u64 64),(R u117 Z2744 117),(R u117 Z2744 117)⟩,Z3713⟩,⟨⟨Z1044,(R Z5003 u15 15),Z1044,Z1044⟩,⟨Z1964,(R Z6710 u64 64),Z1964,Z1964⟩,Z2905,(R (R Z3986 u14 14) u78 78)⟩⟩,⟨⟨⟨(R u68 Z161 68),Z4386,(R u68 Z161 68),(R u68 Z161 68)⟩,⟨(R u121 Z1279 121),(R Z5307 u124 124),(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨(R Z2240 u111 111),(R Z7556 u64 64),(R Z2240 u111 111),(R Z2240 u111 111)⟩,(R Z3205 u125 125)⟩,⟨⟨(R u65 Z415 65),(R (R (R Z4749 u14 14) u15 15) u78 78),(R u65 Z415 65),(R u65 Z415 65)⟩,⟨Z1535,(R Z5775 u106 106),Z1535,Z1535⟩,⟨Z2645,(R Z7732 u64 64),Z2645,Z2645⟩,Z3505⟩,⟨⟨Z882,(R (R (R Z4863 u14 14) u78 78) u106 106),Z882,Z882⟩,⟨Z1816,Z6478,Z1816,Z1816⟩,(R u53 Z2763 53),Z3789⟩,⟨⟨(R Z1100 u30 30),(R Z5043 u15 15),(R Z1100 u30 30),(R Z1100 u30 30)⟩,⟨Z1995,(R Z6873 u64 64),Z1995,Z1995⟩,(R u121 Z2932 121),(R (R Z4027 u14 14) u78 78)⟩⟩,⟨⟨⟨(R u1 Z180 1),Z4546,(R u1 Z180 1),(R u1 Z180 1)⟩,⟨Z1332,Z5540,Z1332,Z1332⟩,⟨(R (R (R u109 Z2342 109) u111 111) u125 125),(R Z7626 u64 64),(R (R (R u109 Z2342 109) u111 111) u125 125),(R (R (R u109 Z2342 109) u111 111) u125 125)⟩,(R (R Z3261 u111 111) u125 125)⟩,⟨⟨(R (R Z491 u78 78) u106 106),(R (R Z4772 u14 14) u78 78),(R (R Z491 u78 78) u106 106),(R (R Z491 u78 78) u106 106)⟩,⟨(R u27 Z1566 27),Z5813,(R u27 Z1566 27),(R u27 Z1566 27)⟩,⟨Z2675,Z7770,Z2675,Z2675⟩,Z3575⟩,⟨⟨Z956,(R (R Z4894 u14 14) u78 78),Z956,Z956⟩,⟨(R u68 Z1857 68),(R Z6534 u30 30),(R u68 Z1857 68),(R u68 Z1857 68)⟩,(R u53 Z2817 53),Z3837⟩,⟨⟨Z1125,(R Z5105 u106 106),Z1125,Z1125⟩,⟨Z2030,(R Z7030 u64 64),Z2030,Z2030⟩,(R u57 Z2952 57),(R Z4066 u15 15)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z4186,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z1177,Z5185,Z1177,Z1177⟩,⟨(R u121 (R u109 Z2121 109) 121),Z7234,(R u121 (R u109 Z2121 109) 121),(R u121 (R u109 Z2121 109) 121)⟩,(R u121 Z3036 121)⟩,⟨⟨(R Z276 u78 78),Z4678,(R Z276 u78 78),(R Z276 u78 78)⟩,⟨(R u32 (R u27 Z1401 27) 32),Z5661,(R u32 (R u27 Z1401 27) 32),(R u32 (R u27 Z1401 27) 32)⟩,⟨(R u48 (R u16 Z2463 16) 48),(R Z7681 u64 64),(R u48 (R u16 Z2463 16) 48),(R u48 (R u16 Z2463 16) 48)⟩,Z3373⟩,⟨⟨(R (R (R Z621 u14 14) u15 15) u45 45),(R (R Z4798 u14 14) u78 78),(R (R (R Z621 u14 14) u15 15) u45 45),(R (R (R Z621 u14 14) u15 15) u45 45)⟩,⟨(R u65 Z1700 65),Z6146,(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨(R u53 Z2724 53),Z7833,(R u53 Z2724 53),(R u53 Z2724 53)⟩,Z3645⟩,⟨⟨(R u68 Z1006 68),(R Z4973 u15 15),(R u68 Z1006 68),(R u68 Z1006 68)⟩,⟨Z1937,Z6666,Z1937,Z1937⟩,(R Z2883 u64 64),Z3881⟩⟩,⟨⟨⟨(R u4 (R u1 Z89 1) 4),Z4270,(R u4 (R u1 Z89 1) 4),(R u4 (R u1 Z89 1) 4)⟩,⟨(R Z1230 u96 96),(R Z5268 u106 106),(R Z1230 u96 96),(R Z1230 u96 96)⟩,⟨Z2194,(R Z7397 u64 64),Z2194,Z2194⟩,(R (R Z3181 u30 30) u64 64)⟩,⟨⟨Z332,(R (R (R Z4733 u14 14) u15 15) u78 78),Z332,Z332⟩,⟨Z1479,(R Z5740 u124 124),Z1479,Z1479⟩,⟨Z2600,Z7707,Z2600,Z2600⟩,Z3425⟩,⟨⟨(R Z757 u111 111),(R (R Z4847 u14 14) u78 78),(R Z757 u111 111),(R Z757 u111 111)⟩,⟨Z1782,Z6382,Z1782,Z1782⟩,(R u117 Z2751 117),Z3759⟩,⟨⟨(R u117 Z1059 117),(R Z5010 u15 15),(R u117 Z1059 117),(R u117 Z1059 117)⟩,⟨Z1970,Z6825,Z1970,Z1970⟩,Z2909,(R (R Z3994 u14 14) u78 78)⟩⟩,⟨⟨⟨(R u68 Z165 68),Z4414,(R u68 Z165 68),(R u68 Z165 68)⟩,⟨Z1296,(R Z5378 u106 106),Z1296,Z1296⟩,⟨Z2245,Z7569,Z2245,Z2245⟩,(R Z3209 u125 125)⟩,⟨⟨(R u65 Z424 65),(R (R Z4756 u14 14) u78 78),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R (R Z1549 u78 78) u96 96),(R (R Z5780 u106 106) u124 124),(R (R Z1549 u78 78) u96 96),(R (R Z1549 u78 78) u96 96)⟩,⟨Z2659,(R Z7739 u30 30),Z2659,Z2659⟩,Z3531⟩,⟨⟨Z897,(R (R (R Z4867 u14 14) u78 78) u106 106),Z897,Z897⟩,⟨(R u4 Z1827 4),(R Z6493 u30 30),(R u4 Z1827 4),(R u4 Z1827 4)⟩,(R u117 Z2783 117),Z3801⟩,⟨⟨Z1108,(R Z5049 u15 15),Z1108,Z1108⟩,⟨Z2007,(R Z6883 u64 64),Z2007,Z2007⟩,(R u121 Z2937 121),(R (R Z4032 u14 14) u78 78)⟩⟩,⟨⟨⟨(R u65 Z206 65),(R Z4570 u106 106),(R u65 Z206 65),(R u65 Z206 65)⟩,⟨Z1338,(R (R Z5548 u106 106) u124 124),Z1338,Z1338⟩,⟨(R (R (R u109 Z2347 109) u111 111) u125 125),Z7635,(R (R (R u109 Z2347 109) u111 111) u125 125),(R (R (R u109 Z2347 109) u111 111) u125 125)⟩,(R (R Z3312 u96 96) u124 124)⟩,⟨⟨Z523,(R (R Z4778 u14 14) u78 78),Z523,Z523⟩,⟨Z1594,Z5864,Z1594,Z1594⟩,⟨Z2689,(R Z7788 u111 111),Z2689,Z2689⟩,Z3591⟩,⟨⟨(R Z968 u91 91),(R (R (R Z4898 u14 14) u78 78) u124 124),(R Z968 u91 91),(R Z968 u91 91)⟩,⟨(R u68 Z1863 68),(R Z6562 u30 30),(R u68 Z1863 68),(R u68 Z1863 68)⟩,(R u53 Z2821 53),Z3858⟩,⟨⟨Z1129,Z5113,Z1129,Z1129⟩,⟨(R u48 Z2044 48),Z7084,(R u48 Z2044 48),(R u48 Z2044 48)⟩,(R u57 Z2956 57),(R Z4106 u15 15)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p25453 ok25453)
