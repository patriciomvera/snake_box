import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H1_R1_H4_R1_H3_R1_H4_R1_H1_R1_H1_R1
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
private def s31647 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 3506477) (lf 8560136003903971360780) (lf 90117)) (node (lf 53328528793625) (lf 8926396516) (lf 1044956066809086014) (lf 53328528793625)) (node (lf 1548465) (lf 9371756733043346669614) (lf 1548465) (lf 1548465)) (node (lf 1892455) (lf 1022420478901846028) (lf 1892455) (lf 1892455))) (node (node (lf 1646761) (lf 3514795) (lf 936833390257324052) (lf 1646761)) (node (lf 12416589993) (lf 1135006070465789980) (lf 12416589993) (lf 12416589993)) (node (lf 6107537483) (lf 98962758172724) (lf 6107537483) (lf 6107537483)) (node (lf 8389501005) (lf 1130517865746268182) (lf 8389501005) (lf 8389501005))) (node (node (lf 11879456911) (lf 9060483100) (lf 6051252716781923729434) (lf 11879456911)) (node (lf 792729753094504590) (lf 1144052852273938460) (lf 792729753094504590) (lf 792729753094504590)) (node (lf 101553901350691461298454544) (lf 112156629221452) (lf 101553901350691461298454544) (lf 101553901350691461298454544)) (node (lf 16712114357) (lf 1022424878693253158) (lf 16712114357) (lf 16712114357))) (node (node (lf 85232590957989897477251082) (lf 98964972896308) (lf 6789194542823244169252) (lf 85232590957989897477251082)) (node (lf 135251876954262) (lf 1134993975838277662) (lf 135251876954262) (lf 135251876954262)) (node (lf 16711884953) (lf 1117010363386036310) (lf 16711884953) (lf 16711884953)) (node (lf 2089213) (lf 990906273875329104) (lf 2089213) (lf 2089213)))) (node (node (node (lf 1204359) (lf 3440955) (lf 5903633721598635327502) (lf 1204359)) (node (lf 11476967587) (lf 139646433361925) (lf 11476967587) (lf 11476967587)) (node (lf 11953940561512800755716) (lf 9150548926545760272430) (lf 11953940561512800755716) (lf 11953940561512800755716)) (node (lf 57731273498665) (lf 1022407284896333838) (lf 57731273498665) (lf 57731273498665))) (node (node (lf 13624369291) (lf 3285391) (lf 936838887815544852) (lf 13624369291)) (node (lf 12550758563) (lf 1035940071326973980) (lf 12550758563) (lf 12550758563)) (node (lf 121510062301387) (lf 9372062981116543303732) (lf 121510062301387) (lf 121510062301387)) (node (lf 17114718439) (lf 1022425977399590938) (lf 17114718439) (lf 17114718439))) (node (node (lf 12013756563) (lf 927828389891653639) (lf 8117360110635189665818) (lf 12013756563)) (node (lf 11216124826914660876304) (lf 6862999530218191224862) (lf 11216124826914660876304) (lf 11216124826914660876304)) (node (lf 14430134419) (lf 963883575995449422) (lf 14430134419) (lf 14430134419)) (node (lf 17114783959) (lf 1022435874480783408) (lf 17114783959) (lf 17114783959))) (node (node (lf 33537051025421) (lf 963883579015348302) (lf 7674737337554715590692) (lf 33537051025421)) (node (lf 1531963) (lf 810742496966901804) (lf 1531963) (lf 1531963)) (node (lf 68725718491165) (lf 136347495825498) (lf 68725718491165) (lf 68725718491165)) (node (lf 3293449) (lf 693631310173995020) (lf 3293449) (lf 3293449)))) (node (node (node (lf 1105927) (lf 3162439) (lf 8117288046444081840142) (lf 1105927)) (node (lf 810742502202318980) (lf 86868935032860) (lf 810742502202318980) (lf 810742502202318980)) (node (lf 127007486189767) (lf 1144009971320356910) (lf 127007486189767) (lf 127007486189767)) (node (lf 1117020816129196200) (lf 124804904730644) (lf 1117020816129196200) (lf 1117020816129196200))) (node (node (lf 1171471) (lf 3473785) (lf 990895278289027092) (lf 1171471)) (node (lf 103915460059277) (lf 117654455762972) (lf 103915460059277) (lf 103915460059277)) (node (lf 8707854107422429315212) (lf 9371909862027747311674) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 958515) (lf 124805307678752) (lf 958515) (lf 958515))) (node (node (lf 10671546515) (lf 918828890909671468) (lf 6936714450018637217824) (lf 10671546515)) (node (lf 1466531) (lf 918821192113684510) (lf 1466531) (lf 1466531)) (node (lf 5973401623) (lf 1117005965339394126) (lf 5973401623) (lf 5973401623)) (node (lf 16712114393) (lf 1130511271226540092) (lf 16712114393) (lf 16712114393))) (node (node (lf 18144022454295) (lf 117656670437462) (lf 990888681219276848) (lf 18144022454295)) (node (lf 1548349) (lf 927836087949836332) (lf 1548349) (lf 1548349)) (node (lf 8523571279) (lf 1135043453861691488) (lf 8523571279) (lf 8523571279)) (node (lf 3227925) (lf 6936669403027247153164) (lf 3227925) (lf 3227925)))) (node (node (node (lf 598041) (lf 3424599) (lf 8117414147233648443406) (lf 598041)) (node (lf 3288670247) (lf 918829986595848220) (lf 3288670247) (lf 3288670247)) (node (lf 7047028805) (lf 9298086853637220974644) (lf 7047028805) (lf 7047028805)) (node (lf 2056431) (lf 124809065988116) (lf 2056431) (lf 2056431))) (node (node (lf 7600842263877932630150) (lf 3539327) (lf 693636810148102166) (lf 7600842263877932630150)) (node (lf 1433647) (lf 136347495694364) (lf 1433647) (lf 1433647)) (node (lf 1071971074416656582) (lf 9298194943326812946490) (lf 1071971074416656582) (lf 1071971074416656582)) (node (lf 2023603) (lf 1022413883442593828) (lf 2023603) (lf 2023603))) (node (node (lf 10805780631) (lf 95666437881902) (lf 846764695037116448) (lf 10805780631)) (node (lf 846777897163571364) (lf 9371909846634584522782) (lf 846777897163571364) (lf 846777897163571364)) (node (lf 1108004270018969750) (lf 117654455795798) (lf 1108004270018969750) (lf 1108004270018969750)) (node (lf 14020088513050675347516) (lf 124809334456382) (lf 14020088513050675347516) (lf 14020088513050675347516))) (node (node (lf 34636696838159) (lf 139646433181701) (lf 882808885621538876) (lf 34636696838159)) (node (lf 139100906021037) (lf 1144008871808598060) (lf 139100906021037) (lf 139100906021037)) (node (lf 53332555735073) (lf 1135043453861691504) (lf 53332555735073) (lf 53332555735073)) (node (lf 3277089) (lf 738667308863750156) (lf 3277089) (lf 3277089))))) (node (node (node (node (lf 286727) (lf 3211569) (lf 8117504218126684389388) (lf 286727)) (node (lf 10625473221738958618640) (lf 138547391594596) (lf 8117540284307098763344) (lf 10625473221738958618640)) (node (lf 1515681) (lf 918829987938271278) (lf 1515681) (lf 1515681)) (node (lf 108202919607636519910162470) (lf 1022425976460066828) (lf 108202919607636519910162470) (lf 108202919607636519910162470))) (node (node (lf 1812045835) (lf 3457381) (lf 738678302235164692) (lf 1812045835)) (node (lf 1400875) (lf 102260621656092) (lf 1400875) (lf 1400875)) (node (lf 99739700883462732043010058) (lf 1135006070466150452) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 16980484269) (lf 1044959918186889238) (lf 16980484269) (lf 16980484269))) (node (node (lf 14026940557) (lf 9060614172) (lf 6936696432321592819738) (lf 14026940557)) (node (lf 1071953480082833550) (lf 774706003366477854) (lf 1071953480082833550) (lf 1071953480082833550)) (node (lf 114912791199944) (lf 1117004865827766348) (lf 114912791199944) (lf 114912791199944)) (node (lf 2023543) (lf 1044959919260631078) (lf 2023543) (lf 2023543))) (node (node (lf 86871821664394) (lf 102263507599418) (lf 8560081973902582349860) (lf 86871821664394)) (node (lf 1405189058262892568) (lf 9371981904228622581790) (lf 1405189058262892568) (lf 1405189058262892568)) (node (lf 50033349713947) (lf 9372081014206750490710) (lf 50033349713947) (lf 50033349713947)) (node (lf 3162371) (lf 1130531063778312272) (lf 3162371) (lf 3162371)))) (node (node (node (lf 1597579) (lf 3195197) (lf 6125012664882062114830) (lf 1597579)) (node (lf 1351717) (lf 1135043454465704056) (lf 1351717) (lf 1351717)) (node (lf 918844288368394372) (lf 1116988373153300526) (lf 918844288368394372) (lf 918844288368394372)) (node (lf 66528037642341) (lf 1022420479036063758) (lf 66528037642341) (lf 66528037642341))) (node (node (lf 42334217805837) (lf 3457393) (lf 828759092217905172) (lf 42334217805837)) (node (lf 33538393350181) (lf 1144026463994478620) (lf 33538393350181) (lf 33538393350181)) (node (lf 114912724033677) (lf 918836585008037946) (lf 114912724033677) (lf 114912724033677)) (node (lf 17114718383) (lf 1130522264061280282) (lf 17114718383) (lf 17114718383))) (node (node (lf 83417800140907063963435012) (lf 86867861291013) (lf 7674692296060883664922) (lf 83417800140907063963435012)) (node (lf 11879686313) (lf 9150395795362336374814) (lf 11879686313) (lf 11879686313)) (node (lf 16443482329) (lf 963883577471844430) (lf 16443482329) (lf 16443482329)) (node (lf 2023639) (lf 1022420481854636088) (lf 2023639) (lf 2023639))) (node (node (lf 33537319477269) (lf 113256409186309) (lf 6936768496512700645414) (lf 33537319477269)) (node (lf 94905178124558541550665770) (lf 9371756731943835041836) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (node (lf 6510305359) (lf 1144052852273938522) (lf 6510305359) (lf 6510305359)) (node (lf 3244301) (lf 828739301008375820) (lf 3244301) (lf 3244301)))) (node (node (node (lf 581639) (lf 3293511) (lf 6936723447322287325198) (lf 581639)) (node (lf 10847144904496058220550) (lf 810742494416699420) (lf 10847144904496058220550) (lf 10847144904496058220550)) (node (lf 127008023109831) (lf 837768493180338228) (lf 127008023109831) (lf 127008023109831)) (node (lf 909387) (lf 124805575901204) (lf 909387) (lf 909387))) (node (node (lf 81605370723237347941498886) (lf 3391869) (lf 127550328651796) (lf 81605370723237347941498886)) (node (lf 103915728511117) (lf 1135024762163740700) (lf 103915728511117) (lf 103915728511117)) (node (lf 5436465227) (lf 1135009369000984634) (lf 5436465227) (lf 5436465227)) (node (lf 811091) (lf 1022425977802244128) (lf 811091) (lf 811091))) (node (node (lf 7895918115861830975622) (lf 94566926286892) (lf 8117315077937450762272) (lf 7895918115861830975622)) (node (lf 1482805) (lf 927828391100006430) (lf 1482805) (lf 1482805)) (node (lf 5839052823) (lf 1144027563506303054) (lf 5839052823) (lf 5839052823)) (node (lf 16711884985) (lf 1022431477239513148) (lf 16711884985) (lf 16711884985))) (node (node (lf 18144022421519) (lf 117656670568534) (lf 7969930285327948841008) (lf 18144022421519)) (node (lf 33539064438813) (lf 963864884700430380) (lf 33539064438813) (lf 33539064438813)) (node (lf 5839118367) (lf 1135033558256894052) (lf 5839118367) (lf 5839118367)) (node (lf 3162391) (lf 8117261023746805940236) (lf 3162391) (lf 3162391)))) (node (node (node (lf 1253511) (lf 3342681) (lf 7674728318260832927758) (lf 1253511)) (node (lf 3825541157) (lf 95663954444316) (lf 3825541157) (lf 3825541157)) (node (lf 13490512069) (lf 8486466143189543338036) (lf 13490512069) (lf 13490512069)) (node (lf 1859755) (lf 138003473989652) (lf 1859755) (lf 1859755))) (node (node (lf 1140973581) (lf 94567060045852) (lf 6789122477532624715798) (lf 1140973581)) (node (lf 26941189316623) (lf 7517011996) (lf 26941189316623) (lf 26941189316623)) (node (lf 1071971074416623758) (lf 9298276008120105762874) (lf 1071971074416623758) (lf 1071971074416623758)) (node (lf 1859795) (lf 1022424878559035428) (lf 1859795) (lf 1859795))) (node (node (lf 14563942553) (lf 95666438012974) (lf 8117414157129253093408) (lf 14563942553)) (node (lf 1098981675319574692) (lf 86868935524382) (lf 1098981675319574692) (lf 1098981675319574692)) (node (lf 66526963769431) (lf 1135024762163773526) (lf 66526963769431) (lf 66526963769431)) (node (lf 16980549853) (lf 1022431477776384068) (lf 16980549853) (lf 16980549853))) (node (node (lf 88521357615255) (lf 6711672837) (lf 7674728343549600366652) (lf 88521357615255)) (node (lf 1135011022429913260) (lf 1135001672419672108) (lf 1135011022429913260) (lf 1135011022429913260)) (node (lf 827491) (lf 127558583541864) (lf 827491) (lf 827491)) (node (lf 3227941) (lf 747674508118507532) (lf 3227941) (lf 3227941))))) (node (node (node (node (lf 286739) (lf 3424565) (lf 720654007852498958) (lf 286739)) (node (lf 10625756950164884619280) (lf 126451354222599) (lf 10625756950164884619280) (lf 10625756950164884619280)) (node (lf 5033746499) (lf 927837187193028654) (lf 5033746499) (lf 5033746499)) (node (lf 131407143297191) (lf 1022438071088152588) (lf 131407143297191) (lf 131407143297191))) (node (node (lf 9597722763) (lf 3424615) (lf 87965091233812) (lf 9597722763)) (node (lf 3959775267) (lf 1116994970222805020) (lf 3959775267) (lf 3959775267)) (node (lf 13893198019) (lf 1116991671688265780) (lf 13893198019) (lf 13893198019)) (node (lf 8523751535) (lf 1022408385213284378) (lf 8523751535) (lf 8523751535))) (node (node (lf 7674638256168252850316) (lf 138547525812252) (lf 7674566195271317061658) (lf 7674638256168252850316)) (node (lf 62125695688745) (lf 9371720695450234617886) (lf 62125695688745) (lf 62125695688745)) (node (lf 114912656949392) (lf 112157703045196) (lf 114912656949392) (lf 114912656949392)) (node (lf 8523800679) (lf 96763667529776) (lf 8523800679) (lf 8523800679))) (node (node (lf 837756402512576650) (lf 1144016568860000314) (lf 8560118002699601379364) (lf 837756402512576650)) (node (lf 16711622837) (lf 9372062969021915398174) (lf 16711622837) (lf 16711622837)) (node (lf 68725987057755) (lf 136347495694426) (lf 68725987057755) (lf 68725987057755)) (node (lf 3326211) (lf 5903597691702104670220) (lf 3326211) (lf 3326211)))) (node (node (node (lf 7158066364012550996100) (lf 3309887) (lf 8117261024846317568014) (lf 7158066364012550996100)) (node (lf 88255274378863047984037892) (lf 810734797835190300) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 56630687899719) (lf 1035923578652721198) (lf 56630687899719) (lf 56630687899719)) (node (lf 66528037642281) (lf 936826794463068174) (lf 66528037642281) (lf 66528037642281))) (node (node (lf 81000834017453136398098436) (lf 3391859) (lf 1044931877552914452) (lf 81000834017453136398098436)) (node (lf 90673421238059478307651620) (lf 113256409186332) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (node (lf 130306960629957) (lf 927843784262795322) (lf 130306960629957) (lf 130306960629957)) (node (lf 62129454063665) (lf 1130531060154433562) (lf 62129454063665) (lf 62129454063665))) (node (node (lf 1237015) (lf 86870344990750) (lf 936833390257618970) (lf 1237015)) (node (lf 3959857203) (lf 837756398149779486) (lf 3959857203) (lf 3959857203)) (node (lf 120960776290500) (lf 113256140849230) (lf 120960776290500) (lf 120960776290500)) (node (lf 13872496543863466164312) (lf 1130517868027969592) (lf 13872496543863466164312) (lf 13872496543863466164312))) (node (node (lf 51131384602653) (lf 113257214492679) (lf 990883183661137958) (lf 51131384602653)) (node (lf 94905178124557991190806554) (lf 837764095133827116) (lf 94905178124557991190806554) (lf 94905178124557991190806554)) (node (lf 8523620439) (lf 139646433263712) (lf 8523620439) (lf 8523620439)) (node (lf 3162383) (lf 972854491231715340) (lf 3162383) (lf 3162383)))) (node (node (node (lf 1630343) (lf 3457357) (lf 792711603903922190) (lf 1630343)) (node (lf 127005338443943) (lf 94564040146972) (lf 127005338443943) (lf 127005338443943)) (node (lf 8486466157489772093574) (lf 9371783757939645825076) (lf 8486466157489772093574) (lf 8486466157489772093574)) (node (lf 614443) (lf 103360737280020) (lf 614443) (lf 614443))) (node (node (lf 113810124972175) (lf 3506557) (lf 1044943972181000212) (lf 113810124972175)) (node (lf 130303739076749) (lf 126450683035676) (lf 130303739076749) (lf 130303739076749)) (node (lf 5302181903) (lf 102262098362426) (lf 5302181903) (lf 5302181903)) (node (lf 2023669) (lf 1022435873407041568) (lf 2023669) (lf 2023669))) (node (node (lf 3825410071) (lf 1135001673023848492) (lf 7674638256163890004000) (lf 3825410071)) (node (lf 31339638464533) (lf 9150512888952648220702) (lf 31339638464533) (lf 31339638464533)) (node (lf 119311441748119) (lf 9371981930616901648462) (lf 119311441748119) (lf 119311441748119)) (node (lf 1040507) (lf 1022438074309378108) (lf 1040507) (lf 1040507))) (node (node (lf 2214846479) (lf 1144031962157006934) (lf 8560280138883256778800) (lf 2214846479)) (node (lf 68723570810925) (lf 94564711612460) (lf 68723570810925) (lf 68723570810925)) (node (lf 6510321753) (lf 1135043453861691492) (lf 6510321753) (lf 6510321753)) (node (lf 3293463) (lf 6936696424625011425292) (lf 3293463) (lf 3293463)))) (node (node (node (lf 1253509) (lf 3473755) (lf 8560280120191559106574) (lf 1253509)) (node (lf 7046897705) (lf 927840484519739420) (lf 7046897705) (lf 7046897705)) (node (lf 14027399365) (lf 9371909858729212428340) (lf 14027399365) (lf 14027399365)) (node (lf 9224444023323630321834) (lf 1130491477466808342) (lf 9224444023323630321834) (lf 9224444023323630321834))) (node (node (lf 2214731789) (lf 98959536390151) (lf 8560009908611962896406) (lf 2214731789)) (node (lf 91276186993368266130636814) (lf 126451354222620) (lf 91276186993368266130636814) (lf 91276186993368266130636814)) (node (lf 62127843434573) (lf 927853680135880780) (lf 62127843434573) (lf 62127843434573)) (node (lf 2007157) (lf 936838890701586468) (lf 2007157) (lf 2007157))) (node (node (lf 32437673631771) (lf 837768495663366196) (lf 990879885126254624) (lf 32437673631771)) (node (lf 12416508055) (lf 86868130267166) (lf 12416508055) (lf 12416508055)) (node (lf 12691792317210438467608) (lf 117655261151318) (lf 12691792317210438467608) (lf 12691792317210438467608)) (node (lf 16980353213) (lf 1044959921273897028) (lf 16980353213) (lf 16980353213))) (node (node (lf 720663361889681550) (lf 136348368306272) (lf 8560181066288524214332) (lf 720663361889681550)) (node (lf 69823216607263) (lf 9371981911925203976236) (lf 69823216607263) (lf 69823216607263)) (node (lf 1892579) (lf 1022401787203895308) (lf 1892579) (lf 1892579)) (node (lf 3211559) (lf 8560081960708442816524) (lf 3211559) (lf 3211559))))) (node (node (node (node (lf 1204357) (lf 3277113) (lf 936826793187508238) (lf 1204357)) (node (lf 88521290481808) (lf 1144040758115811430) (lf 88521290481808) (lf 88521290481808)) (node (lf 8338874188302428700867) (lf 9371873826633658515502) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 1908841) (lf 1022401787338113038) (lf 1908841) (lf 1908841))) (node (node (lf 10403045515) (lf 3391851) (lf 1044923081459761172) (lf 10403045515)) (node (lf 11611234443) (lf 963882476215304220) (lf 11611234443) (lf 11611234443)) (node (lf 44535388872717) (lf 9371981916323250487348) (lf 44535388872717) (lf 44535388872717)) (node (lf 7449927759) (lf 1130506870898262042) (lf 7449927759) (lf 7449927759))) (node (node (lf 1812127763) (lf 139647037456412) (lf 747682204699901978) (lf 1812127763)) (node (lf 11215841098488869093392) (lf 783713203023888414) (lf 11215841098488869093392) (lf 11215841098488869093392)) (node (lf 1761491) (lf 9150621000632472748108) (lf 1761491) (lf 1761491)) (node (lf 16712130791) (lf 936845486160740400) (lf 16712130791) (lf 16712130791))) (node (node (lf 51129505521691) (lf 1117004866700378188) (lf 8560136017098110894116) (lf 51129505521691)) (node (lf 16711622825) (lf 9371729710346070769708) (lf 16711622825) (lf 16711622825)) (node (lf 68725718605853) (lf 7517012058) (lf 68725718605853) (lf 68725718605853)) (node (lf 3178761) (lf 639588117061419020) (lf 3178761) (lf 3178761)))) (node (node (node (lf 565253) (lf 3195205) (lf 6936696425724523053070) (lf 565253)) (node (lf 6641602578041397330052) (lf 86867458637852) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 98531217821732469624815622) (lf 1144009971320225838) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 136355080093896) (lf 1022438071222370318) (lf 136355080093896) (lf 136355080093896))) (node (node (lf 774698310208405636) (lf 3375481) (lf 1044936275599491092) (lf 774698310208405636)) (node (lf 97318390292645) (lf 1135020364117164060) (lf 97318390292645) (lf 97318390292645)) (node (lf 8707854109071898132676) (lf 963872580879171642) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 13577312604388730732592) (lf 1022413883174158368) (lf 13577312604388730732592) (lf 13577312604388730732592))) (node (node (lf 118207768879251) (lf 1144001175831429150) (lf 8560226083593100328986) (lf 118207768879251)) (node (lf 12550840499) (lf 9371783745845017919518) (lf 12550840499) (lf 12550840499)) (node (lf 134155184308420) (lf 1135020364117262414) (lf 134155184308420) (lf 134155184308420)) (node (lf 16712130793) (lf 1044959920468590648) (lf 16712130793) (lf 16712130793))) (node (node (lf 51131384569869) (lf 1144027564110495822) (lf 7305757426680649449520) (lf 51131384569869)) (node (lf 1126003273486450842) (lf 9371783753541599313964) (lf 1126003273486450842) (lf 1126003273486450842)) (node (lf 8523620383) (lf 1144040757645852768) (lf 8523620383) (lf 8523620383)) (node (lf 3293455) (lf 6051207673089068548108) (lf 3293455) (lf 3293455)))) (node (node (node (lf 204817) (lf 3244369) (lf 7674674275065304383502) (lf 204817)) (node (lf 15503581351) (lf 94565516541980) (lf 15503581351) (lf 15503581351)) (node (lf 5973286983) (lf 927840485325258804) (lf 5973286983) (lf 5973286983)) (node (lf 2056429) (lf 124807857881108) (lf 2056429) (lf 2056429))) (node (node (lf 113811198697611) (lf 3408255) (lf 1044956066809085972) (lf 113811198697611)) (node (lf 8707655931444491223180) (lf 139646433181724) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 114912858267791) (lf 1035930175722520634) (lf 114912858267791) (lf 114912858267791)) (node (lf 2007219) (lf 1130524463487221792) (lf 2007219) (lf 2007219))) (node (node (lf 5972893717) (lf 918829990421299246) (lf 6936804522011184791584) (lf 5972893717)) (node (lf 93091568025198314593337364) (lf 963857188119035934) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 1108004270019068102) (lf 9298276019115222040654) (lf 1108004270019068102) (lf 1108004270019068102)) (node (lf 2089211) (lf 114355853721662) (lf 2089211) (lf 2089211))) (node (node (lf 2080595991) (lf 126452763508826) (lf 8560136028093227171896) (lf 2080595991)) (node (lf 12685107381) (lf 94564711661612) (lf 12685107381) (lf 12685107381)) (node (lf 6510288929) (lf 1144040757645934694) (lf 6510288929) (lf 6510288929)) (node (lf 3490077) (lf 8117288045344570212364) (lf 3490077) (lf 3490077)))) (node (node (node (lf 1384593) (lf 3318163) (lf 792718200033984532) (lf 1384593)) (node (lf 15637749927) (lf 98962757812252) (lf 15637749927) (lf 15637749927)) (node (lf 15638077641) (lf 98963563429940) (lf 15638077641) (lf 15638077641)) (node (lf 7584194605) (lf 1022420479572934678) (lf 7584194605) (lf 7584194605))) (node (node (lf 5436088337) (lf 113258757996572) (lf 7674692293861860409366) (lf 5436088337)) (node (lf 97318524510351) (lf 138546787516444) (lf 97318524510351) (lf 97318524510351)) (node (lf 62127843418129) (lf 963882476483821644) (lf 62127843418129) (lf 62127843418129)) (node (lf 8389566565) (lf 1044959919126413348) (lf 8389566565) (lf 8389566565))) (node (node (lf 50031738707987) (lf 98964972716084) (lf 8117504229121800667168) (lf 50031738707987)) (node (lf 135252279705766) (lf 1134993975838244894) (lf 135252279705766) (lf 135252279705766)) (node (lf 14564384921) (lf 1035945568885309526) (lf 14564384921) (lf 14564384921)) (node (lf 8523735103) (lf 1022438074980466758) (lf 8523735103) (lf 8523735103))) (node (node (lf 87971601760398) (lf 139646903238752) (lf 8117540273311982485564) (lf 87971601760398)) (node (lf 12685090993) (lf 7600869301964008489006) (lf 12685090993) (lf 12685090993)) (node (lf 64328208785445) (lf 1022408384273760268) (lf 64328208785445) (lf 64328208785445)) (node (lf 3375405) (lf 846753699920838668) (lf 3375405) (lf 3375405)))))) (node (node (node (node (node (lf 548869) (lf 3522861) (lf 936825693676224524) (lf 548869)) (node (lf 53328528793617) (lf 7517011975) (lf 7674737355146901635140) (lf 53328528793617)) (node (lf 1548449) (lf 837765194645454894) (lf 1548449) (lf 1548449)) (node (lf 57731273252903) (lf 1130506869958737932) (lf 57731273252903) (lf 57731273252903))) (node (node (lf 7379454317793767374980) (lf 3375461) (lf 972862187813158932) (lf 7379454317793767374980)) (node (lf 15637815465) (lf 1144013269854748700) (lf 15637815465) (lf 15637815465)) (node (lf 6107553867) (lf 1035926877187604532) (lf 6107553867) (lf 6107553867)) (node (lf 8389500973) (lf 1022435872735952918) (lf 8389500973) (lf 8389500973))) (node (node (lf 14026940559) (lf 8926298140) (lf 6125039693076896153626) (lf 14026940559)) (node (lf 1071953480082866342) (lf 6641602572536254922782) (lf 1071953480082866342) (lf 1071953480082866342)) (node (lf 101553901350691461164236816) (lf 1135019264605634636) (lf 101553901350691461164236816) (lf 101553901350691461164236816)) (node (lf 2072821) (lf 1022425978204897318) (lf 2072821) (lf 2072821))) (node (node (lf 102815008776339) (lf 1116991672560844852) (lf 6936768495413189017636) (lf 102815008776339)) (node (lf 1515577) (lf 1144001175227236382) (lf 1515577) (lf 1515577)) (node (lf 1117012018962432152) (lf 1135024762163953750) (lf 1117012018962432152) (lf 1117012018962432152)) (node (lf 2089209) (lf 1022438075651555408) (lf 2089209) (lf 2089209)))) (node (node (node (lf 1335431) (lf 3473723) (lf 675618013592076302) (lf 1335431)) (node (lf 12013838499) (lf 139646903238768) (lf 12013838499) (lf 12013838499)) (node (lf 13490495683) (lf 9371909855430677545006) (lf 13490495683) (lf 13490495683)) (node (lf 66528037642343) (lf 1022408384407977998) (lf 66528037642343) (lf 66528037642343))) (node (node (lf 7453250302387237781643) (lf 3375473) (lf 990882084149297172) (lf 7453250302387237781643)) (node (lf 12550758539) (lf 112157702848540) (lf 12550758539) (lf 12550758539)) (node (lf 112713566560397) (lf 9372080995515052818484) (lf 112713566560397) (lf 112713566560397)) (node (lf 16040911055) (lf 1022431474957811738) (lf 16040911055) (lf 16040911055))) (node (node (lf 14161240211) (lf 927828393717252126) (lf 8560081968405024210970) (lf 14161240211)) (node (lf 11879702701) (lf 7600869293167915466782) (lf 11879702701) (lf 11879702701)) (node (lf 14832836819) (lf 963883576398102606) (lf 14832836819) (lf 14832836819)) (node (lf 2089207) (lf 1022438073504071728) (lf 2089207) (lf 2089207))) (node (node (lf 51129237069837) (lf 113258623877198) (lf 8117504231320823922724) (lf 51129237069837)) (node (lf 34638710399027) (lf 810742497369554988) (lf 34638710399027) (lf 34638710399027)) (node (lf 16980353229) (lf 138546787516506) (lf 16980353229) (lf 16980353229)) (node (lf 3326217) (lf 720652908340871180) (lf 3326217) (lf 3326217)))) (node (node (node (lf 122887) (lf 3211591) (lf 8560009904213916385294) (lf 122887)) (node (lf 1368103) (lf 1116979577059786780) (lf 1368103) (lf 1368103)) (node (lf 118211393151171) (lf 9372080992216517935150) (lf 118211393151171) (lf 118211393151171)) (node (lf 136355079848104) (lf 137999044263956) (lf 136355079848104) (lf 136355079848104))) (node (node (lf 43433863667727) (lf 3187075) (lf 1044938474622779412) (lf 43433863667727)) (node (lf 103915728511141) (lf 1035945568885194780) (lf 103915728511141) (lf 103915728511141)) (node (lf 8707854109071898083468) (lf 102261024571450) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 974947) (lf 137999447212064) (lf 974947) (lf 974947))) (node (node (lf 118208171532435) (lf 963864887183458348) (lf 7674584212968361459744) (lf 118208171532435)) (node (lf 1466515) (lf 9371864810638310735902) (lf 1466515) (lf 1466515)) (node (lf 65426915254343) (lf 1135020364117311566) (lf 65426915254343) (lf 65426915254343)) (node (lf 16712114361) (lf 1022425979681292348) (lf 16712114361) (lf 16712114361))) (node (node (lf 18144022454287) (lf 117654187327495) (lf 1044931877553029168) (lf 18144022454287)) (node (lf 33539064504365) (lf 9150512896649229615148) (lf 33539064504365) (lf 33539064504365)) (node (lf 6107553823) (lf 1144050653250650208) (lf 6107553823) (lf 6107553823)) (node (lf 3277077) (lf 693631312589963276) (lf 3277077) (lf 3277077)))) (node (node (node (lf 598057) (lf 3178841) (lf 990869989521604622) (lf 598057)) (node (lf 3825541159) (lf 927837185984806940) (lf 3825541159) (lf 3825541159)) (node (lf 5973352521) (lf 9371873829932193398836) (lf 5973352521) (lf 5973352521)) (node (lf 1958091) (lf 138003205521428) (lf 1958091) (lf 1958091))) (node (node (lf 7600842271574581174406) (lf 9060515845) (lf 7674539171474529533974) (lf 7600842271574581174406)) (node (lf 26941189349415) (lf 138546787385372) (lf 26941189349415) (lf 26941189349415)) (node (lf 936862535504150670) (lf 9371981919621785370682) (lf 936862535504150670) (lf 936862535504150670)) (node (lf 2056419) (lf 1022418281489170468) (lf 2056419) (lf 2056419))) (node (node (lf 12416393367) (lf 95666437914670) (lf 7231970441589584003104) (lf 12416393367)) (node (lf 9002857885867424759972) (lf 86867861782558) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 1108003719927611542) (lf 1035945568885227606) (lf 1108003719927611542) (lf 1108003719927611542)) (node (lf 14020088513050675216444) (lf 138003473989694) (lf 14020088513050675216444) (lf 14020088513050675216444))) (node (node (lf 2080563215) (lf 139646903238746) (lf 936852081955291196) (lf 2080563215)) (node (lf 12685058221) (lf 1035922479141126188) (lf 12685058221) (lf 12685058221)) (node (lf 53332287299617) (lf 1144050653250650224) (lf 53332287299617) (lf 53332287299617)) (node (lf 3326241) (lf 7305649320498383061004) (lf 3326241) (lf 3326241))))) (node (node (node (node (lf 548871) (lf 3260721) (lf 8560226075896518934540) (lf 548871)) (node (lf 87046200935750735069642768) (lf 139646903238756) (lf 8560280156475442823248) (lf 87046200935750735069642768)) (node (lf 1450145) (lf 9150503890549486485550) (lf 1450145) (lf 1450145)) (node (lf 108203214782563297027211302) (lf 1022431474018287628) (lf 108203214782563297027211302) (lf 108203214782563297027211302))) (node (node (lf 1812062219) (lf 3506533) (lf 792721498568917012) (lf 1812062219)) (node (lf 3154485291) (lf 102261024309276) (lf 3154485291) (lf 3154485291)) (node (lf 13893214411) (lf 1144013269855109172) (lf 13893214411) (lf 13893214411)) (node (lf 15906480301) (lf 1022405086678351898) (lf 15906480301) (lf 15906480301))) (node (node (lf 11879587985) (lf 136348368306204) (lf 720660606935629850) (lf 11879587985)) (node (lf 1071952929991475342) (lf 774706003769131038) (lf 1071952929991475342) (lf 1071952929991475342)) (node (lf 941365585509941392) (lf 1135019264605683788) (lf 941365585509941392) (lf 941365585509941392)) (node (lf 8523817079) (lf 1022418282294476848) (lf 8523817079) (lf 8523817079))) (node (node (lf 102265185853586) (lf 102263507681338) (lf 828752495550857252) (lf 102265185853586)) (node (lf 11511308765289616048152) (lf 1134993975838375966) (lf 11511308765289616048152) (lf 11511308765289616048152)) (node (lf 104576584816600607743361050) (lf 6711672922) (lf 104576584816600607743361050) (lf 104576584816600607743361050)) (node (lf 3195139) (lf 1044959922616074328) (lf 3195139) (lf 3195139)))) (node (node (node (lf 1335443) (lf 3277117) (lf 6493947546356924235790) (lf 1335443)) (node (lf 55528894308389) (lf 1144050653720461432) (lf 55528894308389) (lf 55528894308389)) (node (lf 1630279) (lf 1135002771931217966) (lf 1630279) (lf 1630279)) (node (lf 62129454227529) (lf 124804099719182) (lf 62129454227529) (lf 62129454227529))) (node (node (lf 80999653353768227677749252) (lf 3482023) (lf 846773490995822612) (lf 80999653353768227677749252)) (node (lf 26941055082509) (lf 963883575726948380) (lf 26941055082509) (lf 26941055082509)) (node (lf 130306960662733) (lf 918836586081779770) (lf 130306960662733) (lf 130306960662733)) (node (lf 16040714415) (lf 1022438072027676698) (lf 16040714415) (lf 16040714415))) (node (node (lf 10182728842672787832836) (lf 86870344859678) (lf 7969840201240773361690) (lf 10182728842672787832836)) (node (lf 11879686289) (lf 9297969747952281223198) (lf 11879686289) (lf 11879686289)) (node (lf 16443449541) (lf 9150548944137946316878) (lf 16443449541) (lf 16443449541)) (node (lf 2039929) (lf 1022424879901212728) (lf 2039929) (lf 2039929))) (node (node (lf 51129505521685) (lf 113258623959118) (lf 8117360117232259432486) (lf 51129505521685)) (node (lf 94905178124558541550665754) (lf 7527109346167288709164) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 8523620443) (lf 126450683117664) (lf 8523620443) (lf 8523620443)) (node (lf 3260685) (lf 846753699786293260) (lf 3260685) (lf 3260685)))) (node (node (node (lf 1171591) (lf 3342663) (lf 7674593210272011567118) (lf 1171591)) (node (lf 10847144907794660253702) (lf 837764092583575580) (lf 10847144907794660253702) (lf 10847144907794660253702)) (node (lf 7896134315035445444742) (lf 837768494254080052) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 909355) (lf 124805710135316) (lf 909355) (lf 909355))) (node (node (lf 81605370723245044590043142) (lf 3416479) (lf 936856480001851412) (lf 81605370723245044590043142)) (node (lf 130304007577741) (lf 1144031961552699420) (lf 130304007577741) (lf 130304007577741)) (node (lf 5436465223) (lf 1144016568389943354) (lf 5436465223) (lf 5436465223)) (node (lf 811059) (lf 1130512368859136032) (lf 811059) (lf 811059))) (node (node (lf 1253401) (lf 94566926385196) (lf 6789194540624220913696) (lf 1253401)) (node (lf 33538930286643) (lf 927828391368441886) (lf 33538930286643) (lf 33538930286643)) (node (lf 7986667543) (lf 1035941171509903438) (lf 7986667543) (lf 7986667543)) (node (lf 136904835801273) (lf 1130517868296405052) (lf 136904835801273) (lf 136904835801273))) (node (node (lf 34636831121431) (lf 1144031961552699397) (lf 8117504237917893689392) (lf 34636831121431)) (node (lf 68723570860077) (lf 963864884968865836) (lf 68723570860077) (lf 68723570860077)) (node (lf 8523538463) (lf 1144040757645852772) (lf 8523538463) (lf 8523538463)) (node (lf 3211543) (lf 8559982881516640485388) (lf 3211543) (lf 3211543)))) (node (node (node (lf 1384583) (lf 3359067) (lf 7969930266636251168782) (lf 1384583)) (node (lf 7046766629) (lf 95665028186140) (lf 7046766629) (lf 7046766629)) (node (lf 14027399367) (lf 963869283820683316) (lf 14027399367) (lf 14027399367)) (node (lf 2056395) (lf 127558583386132) (lf 2056395) (lf 2056395))) (node (node (lf 2214731791) (lf 95666437472284) (lf 720658407912374294) (lf 2214731791)) (node (lf 34637904994319) (lf 136347495727132) (lf 34637904994319) (lf 34637904994319)) (node (lf 1071970524325265550) (lf 9372062984415078187066) (lf 1071970524325265550) (lf 1071970524325265550)) (node (lf 1859763) (lf 1022425978070679588) (lf 1859763) (lf 1859763))) (node (node (lf 14564139161) (lf 1116988374025961518) (lf 8560136014899087638560) (lf 14564139161)) (node (lf 1098981675520925860) (lf 1116979577060278302) (lf 1098981675520925860) (lf 1098981675520925860)) (node (lf 66526426882121) (lf 1144031961552732246) (lf 66526426882121) (lf 66526426882121)) (node (lf 16980549821) (lf 1130517868833275972) (lf 16980549821) (lf 16980549821))) (node (node (lf 88521357615247) (lf 8926298208) (lf 8560172059089269456956) (lf 88521357615247)) (node (lf 34638576082975) (lf 1144008871808630828) (lf 34638576082975) (lf 34638576082975)) (node (lf 843875) (lf 1022395190134030348) (lf 843875) (lf 843875)) (node (lf 3260709) (lf 6936768482219049484300) (lf 3260709) (lf 3260709))))) (node (node (node (node (lf 548883) (lf 3473717) (lf 747675606019375118) (lf 548883)) (node (lf 10625756950164750401552) (lf 1117019159478976517) (lf 10625756950164750401552) (lf 10625756950164750401552)) (node (lf 13356277955) (lf 8486430111093989425198) (lf 13356277955) (lf 13356277955)) (node (lf 9076870068535266394310) (lf 1044959917515800588) (lf 9076870068535266394310) (lf 9076870068535266394310))) (node (node (lf 10403029131) (lf 3457383) (lf 936836688792256532) (lf 10403029131)) (node (lf 11745468587) (lf 1135009369000722460) (lf 11745468587) (lf 11745468587)) (node (lf 13893197963) (lf 1144013269855141940) (lf 13893197963) (lf 13893197963)) (node (lf 7584211023) (lf 1022413882771505178) (lf 7584211023) (lf 7584211023))) (node (node (lf 1204243) (lf 139646432673797) (lf 7969714100451206758426) (lf 1204243)) (node (lf 62125695688721) (lf 6862972508620426952734) (lf 62125695688721) (lf 62125695688721)) (node (lf 1728595) (lf 1135019264605716556) (lf 1728595) (lf 1728595)) (node (lf 8523800663) (lf 124806381420592) (lf 8523800663) (lf 8523800663))) (node (node (lf 18143888236565) (lf 927853682350473292) (lf 846766894060372004) (lf 18143888236565)) (node (lf 1515689) (lf 9372080983420424912926) (lf 1515689) (lf 1515689)) (node (lf 53332555816989) (lf 138546787385434) (lf 53332555816989) (lf 53332555816989)) (node (lf 3416479) (lf 6051171644292049518604) (lf 3416479) (lf 3416479)))) (node (node (node (lf 106501) (lf 3350935) (lf 8559982882616152113166) (lf 106501)) (node (lf 88255274414891845003001860) (lf 837756396002066460) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 56630687948871) (lf 95665028595758) (lf 56630687948871) (lf 56630687948871)) (node (lf 108807751488355205487591464) (lf 1022431474152505358) (lf 108807751488355205487591464) (lf 108807751488355205487591464))) (node (node (lf 95117487743115) (lf 3424627) (lf 101159230963732) (lf 95117487743115)) (node (lf 90673421184014633310388236) (lf 1035941170838618140) (lf 90673421184014633310388236) (lf 90673421184014633310388236)) (node (lf 121509793800333) (lf 8486430117691059191866) (lf 121509793800333) (lf 121509793800333)) (node (lf 13577312605488510992464) (lf 1022407286104293408) (lf 13577312605488510992464) (lf 13577312605488510992464))) (node (node (lf 10256524826167014998022) (lf 86870479208478) (lf 990876586591371290) (lf 10256524826167014998022)) (node (lf 3959840803) (lf 837756398552432670) (lf 3959840803) (lf 3959840803)) (node (lf 134155184308434) (lf 113256409284686) (lf 134155184308434) (lf 134155184308434)) (node (lf 13872496543863466164280) (lf 1022435875017654328) (lf 13872496543863466164280) (lf 13872496543863466164280))) (node (node (lf 33537050976269) (lf 1117005966212005966) (lf 6936804530807277813808) (lf 33537050976269)) (node (lf 103916399648923) (lf 837764096207568940) (lf 103916399648923) (lf 103916399648923)) (node (lf 6510272543) (lf 126451354222688) (lf 6510272543) (lf 6510272543)) (node (lf 3211535) (lf 990868890009632780) (lf 3211535) (lf 3211535)))) (node (node (node (lf 57349) (lf 3490125) (lf 7674638246268285353998) (lf 57349)) (node (lf 15503532199) (lf 94564442800156) (lf 15503532199) (lf 15503532199)) (node (lf 1646665) (lf 7600977391653600460852) (lf 1646665) (lf 1646665)) (node (lf 109412288176133264657432618) (lf 124807186710548) (lf 109412288176133264657432618) (lf 109412288176133264657432618))) (node (node (lf 113811198713999) (lf 3539325) (lf 990906273405468692) (lf 113811198713999)) (node (lf 130304812884109) (lf 7516930076) (lf 130304812884109) (lf 130304812884109)) (node (lf 100949364581849158054887438) (lf 1116994970223116346) (lf 100949364581849158054887438) (lf 100949364581849158054887438)) (node (lf 2056437) (lf 1130522264463933472) (lf 2056437) (lf 2056437))) (node (node (lf 5972893719) (lf 1144008872278605868) (lf 7969786161343779700768) (lf 5972893719)) (node (lf 33538661720085) (lf 9298086841542593069086) (lf 33538661720085) (lf 33538661720085)) (node (lf 119311441649815) (lf 1117005965339525198) (lf 119311441649815) (lf 119311441649815)) (node (lf 1007707) (lf 1130524465366270012) (lf 1007707) (lf 1007707))) (node (node (lf 4228128799) (lf 8926265434) (lf 846777889176649784) (lf 4228128799)) (node (lf 68723570810909) (lf 94565516918828) (lf 68723570810909) (lf 68723570810909)) (node (lf 6510321745) (lf 1144050653250650212) (lf 6510321745) (lf 6510321745)) (node (lf 3326231) (lf 720652910354235404) (lf 3326231) (lf 3326231)))) (node (node (node (lf 1384581) (lf 3490139) (lf 720658405899026452) (lf 1384581)) (node (lf 11342766245) (lf 963869282075574300) (lf 11342766245) (lf 11342766245)) (node (lf 14564270277) (lf 98962489688116) (lf 14564270277) (lf 14564270277)) (node (lf 7584194661) (lf 1022407285433204758) (lf 7584194661) (lf 7584194661))) (node (node (lf 3288473613) (lf 98965106622492) (lf 6936768487716607623190) (lf 3288473613)) (node (lf 91277957943850287122169894) (lf 1117019159478976540) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (node (lf 62128917192783) (lf 9150512914241415659596) (lf 62128917192783) (lf 62128917192783)) (node (lf 8389599349) (lf 1130517866685792292) (lf 8389599349) (lf 8389599349))) (node (node (lf 50029859676187) (lf 927840488210939956) (lf 1044923081460006944) (lf 50029859676187)) (node (lf 16577405079) (lf 1035914782559698974) (lf 16577405079) (lf 16577405079)) (node (lf 12691900407449987383320) (lf 1117010363385905238) (lf 12691900407449987383320) (lf 12691900407449987383320)) (node (lf 9335178535360133824700) (lf 1022431477910601798) (lf 9335178535360133824700) (lf 9335178535360133824700))) (node (node (lf 720663361889681550) (lf 136347495694343) (lf 7969930291925018607676) (lf 720663361889681550)) (node (lf 1432179320012783646) (lf 1144008871808729132) (lf 1432179320012783646) (lf 1432179320012783646)) (node (lf 1859779) (lf 1130488178260787212) (lf 1859779) (lf 1859779)) (node (lf 3227943) (lf 6936804511016068513804) (lf 3227943) (lf 3227943))))) (node (node (node (node (lf 1335429) (lf 3309881) (lf 990869989521260558) (lf 1335429)) (node (lf 2617548835) (lf 1144040757645852679) (lf 2617548835) (lf 2617548835)) (node (lf 1613893) (lf 963865983809404974) (lf 1613893) (lf 1613893)) (node (lf 62129454243941) (lf 1130488178395004942) (lf 62129454243941) (lf 62129454243941))) (node (node (lf 11476787339) (lf 3441003) (lf 792723697592205332) (lf 11476787339)) (node (lf 11745452195) (lf 112156226453532) (lf 11745452195) (lf 11745452195)) (node (lf 51132727140365) (lf 1116991671688364084) (lf 51132727140365) (lf 51132727140365)) (node (lf 7449927727) (lf 124804905025562) (lf 7449927727) (lf 7449927727))) (node (node (lf 10403111059) (lf 774706006252159006) (lf 8560036932408750424090) (lf 10403111059)) (node (lf 91882494582086001678942224) (lf 8486285987109820284958) (lf 91882494582086001678942224) (lf 91882494582086001678942224)) (node (lf 1728707) (lf 1135019264605814860) (lf 1728707) (lf 1728707)) (node (lf 16712130775) (lf 1022431476434206768) (lf 16712130775) (lf 16712130775))) (node (node (lf 15944730714125) (lf 1135019265209892940) (lf 936838887815757860) (lf 15944730714125)) (node (lf 16711622837) (lf 6862999537914772619308) (lf 16711622837) (lf 16711622837)) (node (lf 68725987057741) (lf 139646433263706) (lf 68725987057741) (lf 68725987057741)) (node (lf 3211529) (lf 7305550241306580729868) (lf 3211529) (lf 3211529)))) (node (node (node (lf 1155205) (lf 3260741) (lf 720654009865863182) (lf 1155205)) (node (lf 774711505958748292) (lf 86867861291036) (lf 774711505958748292) (lf 774711505958748292)) (node (lf 98531217821735768226848774) (lf 1035923578652753966) (lf 98531217821735768226848774) (lf 98531217821735768226848774)) (node (lf 136355080093864) (lf 1130524462279262222) (lf 136355080093864) (lf 136355080093864))) (node (node (lf 918813498284261508) (lf 3408249) (lf 103358254252052) (lf 918813498284261508)) (node (lf 97318390292621) (lf 1144027563506122780) (lf 97318390292621) (lf 97318390292621)) (node (lf 8117504253868195217548) (lf 963872581281824826) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 974965) (lf 1022418281220735008) (lf 974965) (lf 974965))) (node (node (lf 10671562903) (lf 783720902088310828) (lf 8560280126788628873242) (lf 10671562903)) (node (lf 12148170915) (lf 7600977379558972555294) (lf 12148170915) (lf 12148170915)) (node (lf 1761367) (lf 1144027563506221134) (lf 1761367) (lf 1761367)) (node (lf 16712130777) (lf 138001326260284) (lf 16712130777) (lf 16712130777))) (node (node (lf 85837127663781805736280076) (lf 117656670388310) (lf 7674692308155511570480) (lf 85837127663781805736280076)) (node (lf 1126003273486385306) (lf 918828888426643500) (lf 1126003273486385306) (lf 1126003273486385306)) (node (lf 6107619407) (lf 136347495825504) (lf 6107619407) (lf 6107619407)) (node (lf 3326223) (lf 5903651734897633214476) (lf 3326223) (lf 3326223)))) (node (node (node (lf 335889) (lf 3293521) (lf 8560117990604973473806) (lf 335889)) (node (lf 8486285992611741450374) (lf 1116987273641295900) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 7047028807) (lf 927840485727911988) (lf 7047028807) (lf 7047028807)) (node (lf 1941707) (lf 114355853721620) (lf 1941707) (lf 1941707))) (node (node (lf 113811198828687) (lf 3441023) (lf 5903651740395191353366) (lf 113811198828687)) (node (lf 8707709976289488486540) (lf 6711672860) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 131405666967695) (lf 1144016568390025274) (lf 131405666967695) (lf 131405666967695)) (node (lf 2056439) (lf 1044959918857977888) (lf 2056439) (lf 2056439))) (node (node (lf 3825475609) (lf 927837189676056622) (lf 7674674284960909033504) (lf 3825475609)) (node (lf 93091568025196665124454420) (lf 963857189192777758) (lf 93091568025196665124454420) (lf 93091568025196665124454420)) (node (lf 972895731106496662) (lf 9372062995410194464846) (lf 972895731106496662) (lf 972895731106496662)) (node (lf 2056379) (lf 124808529051710) (lf 2056379) (lf 2056379))) (node (node (lf 34636696870927) (lf 8926396506) (lf 1044936275599540280) (lf 34636696870927)) (node (lf 12685107373) (lf 94565516967980) (lf 12685107373) (lf 12685107373)) (node (lf 6510223393) (lf 9298276032309361573990) (lf 6510223393) (lf 6510223393)) (node (lf 3178785) (lf 8560009903114404757516) (lf 3178785) (lf 3178785)))) (node (node (node (lf 1646737) (lf 3408225) (lf 828746997589819412) (lf 1646737)) (node (lf 11879653541) (lf 1035926877187244060) (lf 11879653541) (lf 11879653541)) (node (lf 15638143177) (lf 1116991671688183860) (lf 15638143177) (lf 15638143177)) (node (lf 8389501029) (lf 1022424877619511318) (lf 8389501029) (lf 8389501029))) (node (node (lf 5436219409) (lf 9060433948) (lf 8560136009401529499670) (lf 5436219409)) (node (lf 97318524477583) (lf 139646433361948) (lf 97318524477583) (lf 97318524477583)) (node (lf 62128917192777) (lf 963882476886474828) (lf 62128917192777) (lf 62128917192777)) (node (lf 8389566517) (lf 1022413883576811558) (lf 8389566517) (lf 8389566517))) (node (node (lf 50031738707979) (lf 98964972765236) (lf 8560226086891635212320) (lf 50031738707979)) (node (lf 135252279705750) (lf 1144001175227203614) (lf 135252279705750) (lf 135252279705750)) (node (lf 136903762043081) (lf 1117010363385938006) (lf 136903762043081) (lf 136903762043081)) (node (lf 14093884496544902529086) (lf 1044959921408114758) (lf 14093884496544902529086) (lf 14093884496544902529086))) (node (node (lf 87421510402190) (lf 139646433230855) (lf 8560280145480326545468) (lf 87421510402190)) (node (lf 12685090977) (lf 7896017207143898185774) (lf 12685090977) (lf 12685090977)) (node (lf 107598678076773038304280644) (lf 1022413881831981068) (lf 107598678076773038304280644) (lf 107598678076773038304280644)) (node (lf 3391789) (lf 7674692288364302270476) (lf 3391789) (lf 3391789)))))) (node (node (node (node (node (lf 90119) (lf 3457327) (lf 990868890009976844) (lf 90119)) (node (lf 53328528777241) (lf 136347495727109) (lf 8560226106682844512324) (lf 53328528777241)) (node (lf 12416589985) (lf 8486340039101441851438) (lf 12416589985) (lf 12416589985)) (node (lf 108203214782563847118798918) (lf 124803965501452) (lf 108203214782563847118798918) (lf 108203214782563847118798918))) (node (node (lf 1138699) (lf 3391845) (lf 990876586591076372) (lf 1138699)) (node (lf 15637881001) (lf 927843783054671900) (lf 15637881001) (lf 15637881001)) (node (lf 6107521091) (lf 98963563479092) (lf 6107521091) (lf 6107521091)) (node (lf 7315497005) (lf 1022438071759241238) (lf 7315497005) (lf 7315497005))) (node (node (lf 10805715085) (lf 126452897726492) (lf 6493974574551758274586) (lf 10805715085)) (node (lf 8781442908838841073806) (lf 6862963501421172195358) (lf 8781442908838841073806) (lf 8781442908838841073806)) (node (lf 114912858317001) (lf 1144026463994593356) (lf 114912858317001) (lf 114912858317001)) (node (lf 16980549813) (lf 1022431475763118118) (lf 16980549813) (lf 16980549813))) (node (node (lf 102815008776331) (lf 1144013270325116980) (lf 792723698531827748) (lf 102815008776331)) (node (lf 66524279119897) (lf 1035914783230836766) (lf 66524279119897) (lf 66524279119897)) (node (lf 6241869851) (lf 1144031961552912470) (lf 6241869851) (lf 6241869851)) (node (lf 2072825) (lf 1130524466708447312) (lf 2072825) (lf 2072825)))) (node (node (node (lf 1204363) (lf 3506491) (lf 7305586271203111387150) (lf 1204363)) (node (lf 11476983971) (lf 139646433361927) (lf 11476983971) (lf 11476983971)) (node (lf 13758931139) (lf 95663954804782) (lf 13758931139) (lf 13758931139)) (node (lf 62129454243881) (lf 1022413881966198798) (lf 62129454243881) (lf 62129454243881))) (node (node (lf 1155085) (lf 3408241) (lf 1044925280483049492) (lf 1155085)) (node (lf 6862972516324592599178) (lf 1117004865827602460) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 121509793849485) (lf 7600977394952135344186) (lf 121509793849485) (lf 121509793849485)) (node (lf 16040911023) (lf 1130517866014703642) (lf 16040911023) (lf 16040911023))) (node (node (lf 945853788618670227) (lf 963857190736281630) (lf 8117396139432208695322) (lf 945853788618670227)) (node (lf 11879702697) (lf 810734800385507358) (lf 11879702697) (lf 11879702697)) (node (lf 14564352197) (lf 963883576666538062) (lf 14564352197) (lf 14564352197)) (node (lf 16577781975) (lf 1130524464560963632) (lf 16577781975) (lf 16577781975))) (node (node (lf 51131384569883) (lf 113258623926350) (lf 8560226089090658467876) (lf 51131384569883)) (node (lf 34638710399003) (lf 810742498443296812) (lf 34638710399003) (lf 34638710399003)) (node (lf 16913244364) (lf 139646433362010) (lf 16913244364) (lf 16913244364)) (node (lf 3178765) (lf 738667307118788620) (lf 3178765) (lf 3178765)))) (node (node (node (lf 188423) (lf 3227975) (lf 6936714440123032567822) (lf 188423)) (node (lf 10846892702916925472774) (lf 1134993975837704220) (lf 10846892702916925472774) (lf 10846892702916925472774)) (node (lf 127007486173379) (lf 7600896326860307644468) (lf 127007486173379) (lf 127007486173379)) (node (lf 909421) (lf 124805307432980) (lf 909421) (lf 909421))) (node (node (lf 81604190059559036492267526) (lf 3219847) (lf 114354578505748) (lf 81604190059559036492267526)) (node (lf 97318390243469) (lf 117655261069340) (lf 97318390243469) (lf 97318390243469)) (node (lf 1695823) (lf 1035930175722438714) (lf 1695823) (lf 1695823)) (node (lf 974931) (lf 1022424878290599968) (lf 974931) (lf 974931))) (node (node (lf 14429642899) (lf 94566926204972) (lf 8117306070738196004896) (lf 14429642899)) (node (lf 12550824099) (lf 7896134291938117009438) (lf 12550824099) (lf 12550824099)) (node (lf 48934106488855) (lf 1144027563506270286) (lf 48934106488855) (lf 48934106488855)) (node (lf 16712016089) (lf 1130512370738184252) (lf 16712016089) (lf 16712016089))) (node (node (lf 34636831121435) (lf 117656804655190) (lf 7674728336952530599984) (lf 34636831121435)) (node (lf 33539064504349) (lf 9371873825534146887724) (lf 33539064504349) (lf 33539064504349)) (node (lf 8523571231) (lf 1144052852273938528) (lf 8523571231) (lf 8523571231)) (node (lf 3293461) (lf 7674539165976971395084) (lf 3293461) (lf 3293461)))) (node (node (node (lf 79791760605869320014184452) (lf 3227993) (lf 1044913185855356942) (lf 79791760605869320014184452)) (node (lf 7046766631) (lf 963865983540641820) (lf 7046766631) (lf 7046766631)) (node (lf 7047094345) (lf 963869282344288308) (lf 7047094345) (lf 7047094345)) (node (lf 1958059) (lf 120952923586580) (lf 1958059) (lf 1958059))) (node (node (lf 7600842271574514024582) (lf 126452897726469) (lf 8559982887014198624278) (lf 7600842271574514024582)) (node (lf 26941189349391) (lf 139646433230876) (lf 26941189349391) (lf 26941189349391)) (node (lf 8781587041621250719886) (lf 1135009369001164858) (lf 8781587041621250719886) (lf 8781587041621250719886)) (node (lf 2056403) (lf 1022420480512458788) (lf 2056403) (lf 2056403))) (node (node (lf 14563877015) (lf 1035923580733145134) (lf 7674692299359418548256) (lf 14563877015)) (node (lf 1098981675520925874) (lf 86868130218014) (lf 1098981675520925874) (lf 1098981675520925874)) (node (lf 1777753) (lf 117655261102166) (lf 1777753) (lf 1777753)) (node (lf 14020088513050138345532) (lf 127558583386174) (lf 14020088513050138345532) (lf 14020088513050138345532))) (node (node (lf 4228112407) (lf 139646433181703) (lf 990895278289043516) (lf 4228112407)) (node (lf 16980091061) (lf 94565517000748) (lf 16980091061) (lf 16980091061)) (node (lf 12986944727638820388896) (lf 1144052852273938544) (lf 12986944727638820388896) (lf 12986944727638820388896)) (node (lf 3178789) (lf 7674584201973245181964) (lf 3178789) (lf 3178789))))) (node (node (node (node (lf 155659) (lf 3309873) (lf 8117540246923703418892) (lf 155659)) (node (lf 10625756950164884652056) (lf 139647037456484) (lf 10625756950164884652056) (lf 10625756950164884652056)) (node (lf 103366442483872) (lf 9371864819434403758126) (lf 103366442483872) (lf 103366442483872)) (node (lf 131407277777063) (lf 1022435872064864268) (lf 131407277777063) (lf 131407277777063))) (node (node (lf 2885902347) (lf 3359079) (lf 828750296124751892) (lf 2885902347)) (node (lf 3959791659) (lf 102261292744732) (lf 3959791659) (lf 3959791659)) (node (lf 13758980291) (lf 1035926877187637300) (lf 13758980291) (lf 13758980291)) (node (lf 1957999) (lf 1130491477735243802) (lf 1957999) (lf 1957999))) (node (node (lf 14027071633) (lf 136348502523932) (lf 7231844337501482516506) (lf 14027071633)) (node (lf 1450033) (lf 774706004842872862) (lf 1450033) (lf 1450033)) (node (lf 114912791199888) (lf 1144026463994642508) (lf 114912791199888) (lf 114912791199888)) (node (lf 8121147495) (lf 846773493613166640) (lf 8121147495) (lf 8121147495))) (node (node (lf 102265185853578) (lf 102263507779642) (lf 7674674287159932289060) (lf 102265185853578)) (node (lf 1405189058262794264) (lf 1144001175227334686) (lf 1405189058262794264) (lf 1405189058262794264)) (node (lf 1810525) (lf 126450683084890) (lf 1810525) (lf 1810525)) (node (lf 3227907) (lf 1044959922884509788) (lf 3227907) (lf 3227907)))) (node (node (node (lf 1597587) (lf 3162431) (lf 6936669404126758780942) (lf 1597587)) (node (lf 55528894341157) (lf 1144052852743716988) (lf 55528894341157) (lf 55528894341157)) (node (lf 56629748359235) (lf 1144009971320176686) (lf 56629748359235) (lf 56629748359235)) (node (lf 62129454227497) (lf 1022424877082640398) (lf 62129454227497) (lf 62129454227497))) (node (node (lf 81000833945388945089052676) (lf 3539313) (lf 936845484885409812) (lf 81000833945388945089052676)) (node (lf 33538393350157) (lf 113255738097692) (lf 33538393350157) (lf 33538393350157)) (node (lf 121510062301325) (lf 9371864826031473524794) (lf 121510062301325) (lf 121510062301325)) (node (lf 62129856913457) (lf 1130524463084568602) (lf 62129856913457) (lf 62129856913457))) (node (node (lf 10182836929063844724740) (lf 86867861291015) (lf 8117414153830718210074) (lf 10182836929063844724740)) (node (lf 797232803100295312) (lf 9371756724247253647390) (lf 797232803100295312) (lf 797232803100295312)) (node (lf 16443482309) (lf 9298122896727891165262) (lf 16443482309) (lf 16443482309)) (node (lf 66528306077785) (lf 1022425979412856888) (lf 66528306077785) (lf 66528306077785))) (node (node (lf 33537319477261) (lf 1035941170838618119) (lf 8560081975002093977638) (lf 33537319477261)) (node (lf 94905178124558541550600218) (lf 7600896322462261133356) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 6510305311) (lf 7517012064) (lf 6510305311) (lf 6510305311)) (node (lf 3293453) (lf 76969974857740) (lf 3293453) (lf 3293453)))) (node (node (node (lf 1237127) (lf 3342667) (lf 8117315068041846112270) (lf 1237127)) (node (lf 11342766243) (lf 918828887084204060) (lf 11342766243) (lf 11342766243)) (node (lf 8486430125394151096454) (lf 9150422829054728552500) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 811083) (lf 124806381305876) (lf 811083) (lf 811083))) (node (node (lf 96216999387275) (lf 3441021) (lf 1044942872669356052) (lf 96216999387275)) (node (lf 103915460010125) (lf 6443188252) (lf 103915460010125) (lf 103915460010125)) (node (lf 44535523106831) (lf 102261293056058) (lf 44535523106831) (lf 44535523106831)) (node (lf 679987) (lf 1022431475360464928) (lf 679987) (lf 679987))) (node (node (lf 1677910037) (lf 94565516541959) (lf 6936768493214165762080) (lf 1677910037)) (node (lf 33538930286629) (lf 8486430102297896402974) (lf 33538930286629) (lf 33538930286629)) (node (lf 103367511405016791359471638) (lf 9150621001731984375886) (lf 103367511405016791359471638) (lf 103367511405016791359471638)) (node (lf 9187586568371679461560) (lf 972880880249536572) (lf 9187586568371679461560) (lf 9187586568371679461560))) (node (node (lf 2214846487) (lf 1144031962022789206) (lf 8560226095687728234544) (lf 2214846487)) (node (lf 68723570860061) (lf 9371909854331165917228) (lf 68723570860061) (lf 68723570860061)) (node (lf 8523472927) (lf 138546787516516) (lf 8523472927) (lf 8523472927)) (node (lf 3227927) (lf 6493974566855176880140) (lf 3227927) (lf 3227927)))) (node (node (node (lf 1646727) (lf 3391835) (lf 8117504219226196017166) (lf 1646727)) (node (lf 3825606697) (lf 1144009971319816220) (lf 3825606697) (lf 3825606697)) (node (lf 14564270279) (lf 9150548929844295155764) (lf 14564270279) (lf 14564270279)) (node (lf 2056363) (lf 1022401787874983958) (lf 2056363) (lf 2056363))) (node (node (lf 3288473615) (lf 95666571690012) (lf 7674566193072293806102) (lf 3288473615)) (node (lf 34637770743823) (lf 138546787418140) (lf 34637770743823) (lf 34637770743823)) (node (lf 1712209) (lf 9372080998813587701818) (lf 1712209) (lf 1712209)) (node (lf 1728691) (lf 936838889090973732) (lf 1728691) (lf 1728691))) (node (node (lf 972878685320454294) (lf 1135002772535476270) (lf 936836688792502304) (lf 972878685320454294)) (node (lf 12416606375) (lf 1134993975838195742) (lf 12416606375) (lf 12416606375)) (node (lf 66526963769417) (lf 117654455844950) (lf 66526963769417) (lf 66526963769417)) (node (lf 16980484317) (lf 1022435875822960708) (lf 16980484317) (lf 16980484317))) (node (node (lf 88521357582479) (lf 8926396512) (lf 7674737350748855124028) (lf 88521357582479)) (node (lf 69823216705583) (lf 1035922479812231212) (lf 69823216705583) (lf 69823216705583)) (node (lf 811075) (lf 124803965157388) (lf 811075) (lf 811075)) (node (lf 3309861) (lf 7674638245168773726220) (lf 3309861) (lf 3309861))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3178809) (lf 846754799297921038) (lf 77978150488493595035746308)) (node (lf 10805829785) (lf 1117019160351539302) (lf 10805829785) (lf 10805829785)) (node (lf 13624729795) (lf 9150512897748741242926) (lf 13624729795) (lf 13624729795)) (node (lf 9076870068535266394278) (lf 124804099375118) (lf 9076870068535266394278) (lf 9076870068535266394278))) (node (node (lf 11476770955) (lf 3309929) (lf 972865486348091412) (lf 11476770955)) (node (lf 11611234467) (lf 1144016568389681180) (lf 11611234467) (lf 11611234467)) (node (lf 1679437) (lf 1035926877858742324) (lf 1679437) (lf 1679437)) (node (lf 7584210991) (lf 1022418280818081818) (lf 7584210991) (lf 7584210991))) (node (node (lf 1543675923) (lf 139646903238684) (lf 8117288053041151606810) (lf 1543675923)) (node (lf 62125695672361) (lf 7600842271570151194654) (lf 62125695672361) (lf 62125695672361)) (node (lf 6107619411) (lf 1144026463994675276) (lf 6107619411) (lf 6107619411)) (node (lf 7986798679) (lf 1022424879364341808) (lf 7986798679) (lf 7986798679))) (node (node (lf 18143888236557) (lf 112159112298572) (lf 7674692301558441803812) (lf 18143888236557)) (node (lf 1515673) (lf 783720899202629676) (lf 1515673) (lf 1515673)) (node (lf 68725718605901) (lf 139646433230938) (lf 68725718605901) (lf 68725718605901)) (node (lf 3514795) (lf 6124958620587021942796) (lf 3514795) (lf 3514795)))) (node (node (node (lf 172037) (lf 3547567) (lf 6493974567954688507918) (lf 172037)) (node (lf 99517413499043) (lf 927828389891653660) (lf 99517413499043) (lf 99517413499043)) (node (lf 98530627489893313900199942) (lf 1116988373153349678) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 136904835915977) (lf 1130517865209397262) (lf 136904835915977) (lf 136904835915977))) (node (node (lf 112711552835723) (lf 3473779) (lf 936849882931986452) (lf 112711552835723)) (node (lf 90673421238059478307651596) (lf 113257214492700) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 130305886822541) (lf 927843785336537146) (lf 130305886822541) (lf 130305886822541)) (node (lf 13577312605488510992432) (lf 1130493677161185312) (lf 13577312605488510992432) (lf 13577312605488510992432))) (node (node (lf 84023517438318590189256710) (lf 1144001175697211422) (lf 1044919782925123610) (lf 84023517438318590189256710)) (node (lf 3959840787) (lf 837756399626174494) (lf 3959840787) (lf 3959840787)) (node (lf 134154915823812) (lf 113257214591054) (lf 134154915823812) (lf 134154915823812)) (node (lf 13872496543863466033208) (lf 1130522266074546232) (lf 13872496543863466033208) (lf 13872496543863466033208))) (node (node (lf 51129237020685) (lf 1135020364721520718) (lf 8560118009296671146032) (lf 51129237020685)) (node (lf 103916399583387) (lf 9150422824656682041388) (lf 103916399583387) (lf 103916399583387)) (node (lf 8523620431) (lf 1117019159478976608) (lf 8523620431) (lf 8523620431)) (node (lf 3244303) (lf 1044912086343385100) (lf 3244303) (lf 3244303)))) (node (node (node (lf 139271) (lf 3457359) (lf 8117360104038119899150) (lf 139271)) (node (lf 11745419427) (lf 94564711235612) (lf 11745419427) (lf 11745419427)) (node (lf 4899528773) (lf 918833286473154612) (lf 4899528773) (lf 4899528773)) (node (lf 1958125) (lf 138001326243860) (lf 1958125) (lf 1958125))) (node (node (lf 96217938911371) (lf 3359103) (lf 1044949469739221012) (lf 96217938911371)) (node (lf 6936768500368374268044) (lf 136347495645212) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 114912858300615) (lf 1135009369001033786) (lf 114912858300615) (lf 114912858300615)) (node (lf 2007267) (lf 990879885596262432) (lf 2007267) (lf 2007267))) (node (node (lf 2214797333) (lf 810743599364210734) (lf 8117360113933724549152) (lf 2214797333)) (node (lf 64324987297813) (lf 9371873817837565493278) (lf 64324987297813) (lf 64324987297813)) (node (lf 135804250415255) (lf 1135020364117442638) (lf 135804250415255) (lf 135804250415255)) (node (lf 1007675) (lf 1044959920737026108) (lf 1007675) (lf 1007675))) (node (node (lf 17044242358287) (lf 9060483162) (lf 7674692312553558081592) (lf 17044242358287)) (node (lf 68723570745373) (lf 1116987273641672748) (lf 68723570745373) (lf 68723570745373)) (node (lf 6510321697) (lf 1144052852273938532) (lf 6510321697) (lf 6510321697)) (node (lf 3162395) (lf 7674566187574735667212) (lf 3162395) (lf 3162395)))) (node (node (node (lf 1646725) (lf 3539291) (lf 1044917583901540372) (lf 1646725)) (node (lf 11879653543) (lf 98962086723612) (lf 11879653543) (lf 11879653543)) (node (lf 15638012101) (lf 98962758123572) (lf 15638012101) (lf 15638012101)) (node (lf 8389533805) (lf 1022408384944848918) (lf 8389533805) (lf 8389533805))) (node (node (lf 5435957261) (lf 102263507337244) (lf 7674674279463350894614) (lf 5435957261)) (node (lf 91277957880799342247591950) (lf 1144040757645852700) (lf 91277957880799342247591950) (lf 91277957880799342247591950)) (node (lf 62127843434513) (lf 9298086866831360507980) (lf 62127843434513) (lf 62127843434513)) (node (lf 8121131109) (lf 1022435873675477028) (lf 8121131109) (lf 8121131109))) (node (node (lf 50031738724379) (lf 927840488345157684) (lf 8117459193125526880288) (lf 50031738724379)) (node (lf 12013854871) (lf 86868935573534) (lf 12013854871) (lf 12013854871)) (node (lf 14564384969) (lf 1135024762163822678) (lf 14564384969) (lf 14564384969)) (node (lf 2089087) (lf 1130517868967493702) (lf 2089087) (lf 2089087))) (node (node (lf 87971601793174) (lf 136348502524000) (lf 8117504244514963456060) (lf 87971601793174)) (node (lf 1432213954964701214) (lf 9298276000423524368428) (lf 1432213954964701214) (lf 1432213954964701214)) (node (lf 1859747) (lf 1022405085738827788) (lf 1859747) (lf 1859747)) (node (lf 3260711) (lf 7674674273965792755724) (lf 3260711) (lf 3260711))))) (node (node (node (node (lf 1597573) (lf 3359035) (lf 1044913185855012878) (lf 1597573)) (node (lf 2886000675) (lf 1144040758250029158) (lf 2886000675) (lf 2886000675)) (node (lf 11953832472922519257092) (lf 963865984212058158) (lf 11953832472922519257092) (lf 11953832472922519257092)) (node (lf 66527500755045) (lf 1022405085873045518) (lf 66527500755045) (lf 66527500755045))) (node (node (lf 13624270987) (lf 3457387) (lf 90164114522132) (lf 13624270987)) (node (lf 12550791339) (lf 112156629106716) (lf 12550791339) (lf 12550791339)) (node (lf 51132458639373) (lf 1135006070466281524) (lf 51132458639373) (lf 51132458639373)) (node (lf 8523735087) (lf 137999044558874) (lf 8523735087) (lf 8523735087))) (node (node (lf 12013723795) (lf 810734803271188510) (lf 6936768489915630878746) (lf 12013723795)) (node (lf 11216124826914795126800) (lf 783713204097630238) (lf 11216124826914795126800) (lf 11216124826914795126800)) (node (lf 1728659) (lf 1144026463994773580) (lf 1728659) (lf 1728659)) (node (lf 2040055) (lf 936845487771353136) (lf 2040055) (lf 2040055))) (node (node (lf 33537051025429) (lf 1144026464464650316) (lf 1044925280483262500) (lf 33537051025429)) (node (lf 16711622825) (lf 7527082324569524437036) (lf 16711622825) (lf 16711622825)) (node (lf 53332555702301) (lf 126451354222682) (lf 53332555702301) (lf 53332555702301)) (node (lf 3227913) (lf 7674485122781442850828) (lf 3227913) (lf 3227913)))) (node (node (node (lf 1351813) (lf 3293509) (lf 7674566188674247294990) (lf 1351813)) (node (lf 810740302977712260) (lf 86868129726492) (lf 810740302977712260) (lf 810740302977712260)) (node (lf 118210990497987) (lf 1144009971320258606) (lf 118210990497987) (lf 118210990497987)) (node (lf 128108541313192) (lf 1044959917650018318) (lf 128108541313192) (lf 128108541313192))) (node (node (lf 918828891447050372) (lf 3424633) (lf 936852081955274772) (lf 918828891447050372)) (node (lf 103915460059301) (lf 117653784674332) (lf 103915460059301) (lf 103915460059301)) (node (lf 8707800064226900869260) (lf 8486466146488078221370) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 958563) (lf 1022420480244023328) (lf 958563) (lf 958563))) (node (node (lf 118208171548823) (lf 810742499852582956) (lf 6493992592248802672672) (lf 118208171548823)) (node (lf 12148170899) (lf 918821191442595870) (lf 12148170899) (lf 12148170899)) (node (lf 48934106587207) (lf 1035941170838765646) (lf 48934106587207) (lf 48934106587207)) (node (lf 16712130745) (lf 882808887701962812) (lf 16712130745) (lf 16712130745))) (node (node (lf 85837127663781805736230924) (lf 117656804606038) (lf 8117414165925346115632) (lf 85837127663781805736230924)) (node (lf 9224218816401005428890) (lf 9371864818334892130348) (lf 9224218816401005428890) (lf 9224218816401005428890)) (node (lf 8523571287) (lf 138546787516512) (lf 8523571287) (lf 8523571287)) (node (lf 3178773) (lf 6493947545257412608012) (lf 3178773) (lf 3178773)))) (node (node (node (lf 598033) (lf 3342673) (lf 846754799432466446) (lf 598033)) (node (lf 1384489) (lf 1135001672419213340) (lf 1384489) (lf 1384489)) (node (lf 5436416069) (lf 8486430114392524308532) (lf 5436416069) (lf 5436416069)) (node (lf 1941675) (lf 124808529051668) (lf 1941675) (lf 1941675))) (node (node (lf 6420178585566483398790) (lf 3473791) (lf 6493947550754970746902) (lf 6420178585566483398790)) (node (lf 8707709974640019669132) (lf 126450683084828) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 113813078204559) (lf 1035930176393625658) (lf 113813078204559) (lf 113813078204559)) (node (lf 2023651) (lf 1130531060557086752) (lf 2023651) (lf 2023651))) (node (node (lf 5972959257) (lf 963865986695086126) (lf 8117396142730743578656) (lf 5972959257)) (node (lf 101716973740197) (lf 9150548917749667250206) (lf 101716973740197) (lf 101716973740197)) (node (lf 1108004270019068054) (lf 9372081009808703979598) (lf 1108004270019068054) (lf 1108004270019068054)) (node (lf 2072701) (lf 138002668585022) (lf 2072701) (lf 2072701))) (node (node (lf 2080595983) (lf 136348368306266) (lf 8117504242315940200504) (lf 2080595983)) (node (lf 16980091067) (lf 1116987273641721900) (lf 16980091067) (lf 16980091067)) (node (lf 53332555800657) (lf 9372063008604333998182) (lf 53332555800657) (lf 53332555800657)) (node (lf 3211553) (lf 6493992581253686394892) (lf 3211553) (lf 3211553)))) (node (node (node (lf 1384601) (lf 3440993) (lf 846761396367736852) (lf 1384601)) (node (lf 12416524453) (lf 98963563118620) (lf 12416524453) (lf 12416524453)) (node (lf 1663051) (lf 1135006070466101300) (lf 1663051) (lf 1663051)) (node (lf 7315693645) (lf 1022425977131155478) (lf 7315693645) (lf 7315693645))) (node (node (lf 9731956877) (lf 6442680325) (lf 8117459187627968741398) (lf 9731956877)) (node (lf 131403519221903) (lf 1135043453861691420) (lf 131403519221903) (lf 131403519221903)) (node (lf 62128917192721) (lf 9150548943038434689100) (lf 62128917192721) (lf 62128917192721)) (node (lf 7852564533) (lf 1022420480646676518) (lf 7852564533) (lf 7852564533))) (node (node (lf 85232590831888008332066826) (lf 98964972798004) (lf 8117540257918819696672) (lf 85232590831888008332066826)) (node (lf 1107986675349635222) (lf 1035914782559731742) (lf 1107986675349635222) (lf 1107986675349635222)) (node (lf 136903762043033) (lf 1144031961552814166) (lf 136903762043033) (lf 136903762043033)) (node (lf 17114783983) (lf 1022435876628267088) (lf 17114783983) (lf 17114783983))) (node (node (lf 1318945) (lf 126452763508836) (lf 972891874627551294) (lf 1318945)) (node (lf 1548473) (lf 810743596478529582) (lf 1548473) (lf 1548473)) (node (lf 107598678076773038304280612) (lf 1022418279878557708) (lf 107598678076773038304280612) (lf 107598678076773038304280612)) (node (lf 3440941) (lf 7969840193544191967244) (lf 3440941) (lf 3440941)))))) (node (node (node (node (node (lf 155655) (lf 3178801) (lf 7674737324360576057356) (lf 155655)) (node (lf 53328528777233) (lf 136348368306276) (lf 8560226107782356140102) (lf 53328528777233)) (node (lf 1515697) (lf 7600977388355065577518) (lf 1515697) (lf 1515697)) (node (lf 108203214782563847118798886) (lf 1022424876948422668) (lf 108203214782563847118798886) (lf 108203214782563847118798886))) (node (node (lf 1006739467) (lf 3424613) (lf 1044919782924828692) (lf 1006739467)) (node (lf 8560118009301034123428) (lf 963872580610506780) (lf 8560118009301034123428) (lf 8560118009301034123428)) (node (lf 6107521035) (lf 1116991671688233012) (lf 6107521035) (lf 6107521035)) (node (lf 16980484301) (lf 1130524462816133142) (lf 16980484301) (lf 16980484301))) (node (node (lf 11879456909) (lf 8926396444) (lf 6789122479731647971354) (lf 11879456909)) (node (lf 1071953480082866318) (lf 7600833264370896437278) (lf 1071953480082866318) (lf 1071953480082866318)) (node (lf 114912858316945) (lf 112156897706060) (lf 114912858316945) (lf 114912858316945)) (node (lf 2007221) (lf 1022438072832983078) (lf 2007221) (lf 2007221))) (node (node (lf 837756402512576650) (lf 918836587491065914) (lf 7674638258362913259556) (lf 837756402512576650)) (node (lf 1405154423310975000) (lf 9150620975343705309214) (lf 1405154423310975000) (lf 1405154423310975000)) (node (lf 6107521051) (lf 9372062999808240975958) (lf 6107521051) (lf 6107521051)) (node (lf 17047716088) (lf 1044959922079203408) (lf 17047716088) (lf 17047716088)))) (node (node (node (lf 1335435) (lf 3522875) (lf 5903651735997144842254) (lf 1335435)) (node (lf 12013854883) (lf 139647037456496) (lf 12013854883) (lf 12013854883)) (node (lf 13758963909) (lf 95665028546606) (lf 13758963909) (lf 13758963909)) (node (lf 66527500754985) (lf 1022418280012775438) (lf 66527500754985) (lf 66527500754985))) (node (node (lf 24740957921293) (lf 3441009) (lf 91263626166292) (lf 24740957921293)) (node (lf 1417261) (lf 1135019264605519900) (lf 1417261) (lf 1417261)) (node (lf 121510062301381) (lf 918836584605384762) (lf 121510062301381) (lf 121510062301381)) (node (lf 17114718415) (lf 1022435873004388378) (lf 17114718415) (lf 17114718415))) (node (node (lf 29139004497941) (lf 86870344810526) (lf 846761396502233114) (lf 29139004497941)) (node (lf 11879702673) (lf 810734800788160542) (lf 11879702673) (lf 11879702673)) (node (lf 14832836805) (lf 8486466157483194499150) (lf 14832836805) (lf 14832836805)) (node (lf 2023655) (lf 1044959919931719728) (lf 2023655) (lf 2023655))) (node (node (lf 18143888187405) (lf 113258758144078) (lf 6789194543922755797030) (lf 18143888187405)) (node (lf 34638576115739) (lf 9297969755648862617644) (lf 34638576115739) (lf 34638576115739)) (node (lf 6510305367) (lf 1144050653250650202) (lf 6510305367) (lf 6510305367)) (node (lf 3195149) (lf 792710503452540940) (lf 3195149) (lf 3195149)))) (node (node (node (lf 319495) (lf 3260743) (lf 7674584203072756809742) (lf 319495)) (node (lf 88859811084653856798556166) (lf 1144001175226662940) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 127008023044291) (lf 837768492777685044) (lf 127008023044291) (lf 127008023044291)) (node (lf 892971) (lf 137999446966292) (lf 892971) (lf 892971))) (node (node (lf 81605370651179753903570950) (lf 3375485) (lf 120952453578772) (lf 81605370651179753903570950)) (node (lf 130304007577765) (lf 1117010363385823260) (lf 130304007577765) (lf 130304007577765)) (node (lf 44535523139655) (lf 102262098313274) (lf 44535523139655) (lf 44535523139655)) (node (lf 974899) (lf 1130511269347491872) (lf 974899) (lf 974899))) (node (node (lf 14429708439) (lf 94566926254124) (lf 8560027928508030550048) (lf 14429708439)) (node (lf 12550824083) (lf 927828390697353246) (lf 12550824083) (lf 12550824083)) (node (lf 5839151175) (lf 1117005965339426894) (lf 5839151175) (lf 5839151175)) (node (lf 16712016057) (lf 936852083230507068) (lf 16712016057) (lf 16712016057))) (node (node (lf 2214846491) (lf 117656670470230) (lf 7674737344151785357360) (lf 2214846491)) (node (lf 68723570860085) (lf 963864884297777196) (lf 68723570860085) (lf 68723570860085)) (node (lf 8523538511) (lf 1117019159478976612) (lf 8523538511) (lf 8523538511)) (node (lf 3326229) (lf 7969687071156861091852) (lf 3326229) (lf 3326229)))) (node (node (node (lf 1187975) (lf 3277145) (lf 7305793436785970806798) (lf 1187975)) (node (lf 3288670245) (lf 95663551791132) (lf 3288670245) (lf 3288670245)) (node (lf 7047159881) (lf 963869282746941492) (lf 7047159881) (lf 7047159881)) (node (lf 1859787) (lf 124809334456340) (lf 1859787) (lf 1859787))) (node (node (lf 1187857) (lf 86870478536732) (lf 6493974572352735019030) (lf 1187857)) (node (lf 34637904994343) (lf 126450683117596) (lf 34637904994343) (lf 34637904994343)) (node (lf 1071971074416656526) (lf 1144016568390123578) (lf 1071971074416656526) (lf 1071971074416656526)) (node (lf 2056371) (lf 124805576114212) (lf 2056371) (lf 2056371))) (node (node (lf 12416458905) (lf 1035923580867362862) (lf 7969840204539308245024) (lf 12416458905)) (node (lf 1098979476296319140) (lf 1035914782559649822) (lf 1098979476296319140) (lf 1098979476296319140)) (node (lf 53332287348809) (lf 1117010363385856086) (lf 53332287348809) (lf 53332287348809)) (node (lf 114852565098911132447113276) (lf 1022425980218163268) (lf 114852565098911132447113276) (lf 114852565098911132447113276))) (node (node (lf 4228112399) (lf 139647037456474) (lf 1044938474622795836) (lf 4228112399)) (node (lf 16980091053) (lf 1116987273641754668) (lf 16980091053) (lf 16980091053)) (node (lf 1859683) (lf 9372081032898448162936) (lf 1859683) (lf 1859683)) (node (lf 3195173) (lf 7969732107153134878732) (lf 3195173) (lf 3195173))))) (node (node (node (node (lf 286731) (lf 3375413) (lf 8560280119092047478796) (lf 286731)) (node (lf 10625756950164884652048) (lf 126452763590758) (lf 10625756950164884652048) (lf 10625756950164884652048)) (node (lf 4765294659) (lf 927837186790375470) (lf 4765294659) (lf 4765294659)) (node (lf 128108608413863) (lf 990868890479984652) (lf 128108608413863) (lf 128108608413863))) (node (node (lf 5033385995) (lf 3408231) (lf 846764694902669332) (lf 5033385995)) (node (lf 3959808043) (lf 102262098051100) (lf 3959808043) (lf 3959808043)) (node (lf 13758980235) (lf 98963563511860) (lf 13758980235) (lf 13758980235)) (node (lf 7584211047) (lf 1022407285701640218) (lf 7584211047) (lf 7584211047))) (node (node (lf 14027202705) (lf 138547391594524) (lf 7305631313796454940698) (lf 14027202705)) (node (lf 62125695688749) (lf 9297933719155262193694) (lf 62125695688749) (lf 62125695688749)) (node (lf 114912791167120) (lf 1035940071327170636) (lf 114912791167120) (lf 114912791167120)) (node (lf 8121147479) (lf 1022420481317765168) (lf 8121147479) (lf 8121147479))) (node (node (lf 102264984453258) (lf 1116994971095728186) (lf 8117396144929766834212) (lf 102264984453258)) (node (lf 1515701) (lf 9298275992726942973982) (lf 1515701) (lf 1515701)) (node (lf 53332555817037) (lf 7516979290) (lf 53332555817037) (lf 53332555817037)) (node (lf 3260675) (lf 639588114242846732) (lf 3260675) (lf 3260675)))) (node (node (node (lf 1597603) (lf 3277119) (lf 693632412101591054) (lf 1597603)) (node (lf 88253503491431971867082756) (lf 774706000279355420) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 56630151028807) (lf 95664223289390) (lf 56630151028807) (lf 56630151028807)) (node (lf 66527500738601) (lf 1022425976594284558) (lf 66527500738601) (lf 66527500738601))) (node (node (lf 81000834017453136196747268) (lf 3359091) (lf 990888681219162132) (lf 81000834017453136196747268)) (node (lf 33538124849165) (lf 113256140750876) (lf 33538124849165) (lf 33538124849165)) (node (lf 130306155323533) (lf 927843783860142138) (lf 130306155323533) (lf 130306155323533)) (node (lf 62129856716849) (lf 1044959918455324698) (lf 62129856716849) (lf 62129856716849))) (node (node (lf 10182836931263069331460) (lf 86870479077406) (lf 8560136011600552755226) (lf 10182836931263069331460)) (node (lf 1466419) (lf 7600896314765679738910) (lf 1466419) (lf 1466419)) (node (lf 1098999269854691524) (lf 9371909873022863589454) (lf 1098999269854691524) (lf 1098999269854691524)) (node (lf 66527500640313) (lf 1022431476971077688) (lf 66527500640313) (lf 66527500640313))) (node (node (lf 51129505521677) (lf 113258624057422) (lf 8560118003799113007142) (lf 51129505521677)) (node (lf 94905178115550791936065562) (lf 837764094731173932) (lf 94905178115550791936065562) (lf 94905178115550791936065562)) (node (lf 6510272591) (lf 136347495727200) (lf 6510272591) (lf 6510272591)) (node (lf 3326221) (lf 936825693675880460) (lf 3326221) (lf 3326221)))) (node (node (node (lf 1368199) (lf 3391821) (lf 6936768483318561112078) (lf 1368199)) (node (lf 11745435815) (lf 927836086473162780) (lf 11745435815) (lf 11745435815)) (node (lf 8486466154191170060422) (lf 9297996781644673400884) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 811051) (lf 124806918242324) (lf 811051) (lf 811051))) (node (node (lf 96217938927759) (lf 3473789) (lf 936857579513495572) (lf 96217938927759)) (node (lf 130304812884133) (lf 6711623708) (lf 130304812884133) (lf 130304812884133)) (node (lf 5436465167) (lf 1035930175722487866) (lf 5436465167) (lf 5436465167)) (node (lf 111830139851395718072385586) (lf 1130517866417356832) (lf 111830139851395718072385586) (lf 111830139851395718072385586))) (node (node (lf 2214797335) (lf 1116987274514333740) (lf 792721499508572192) (lf 2214797335)) (node (lf 33538930286613) (lf 927828392173748254) (lf 33538930286613) (lf 33538930286613)) (node (lf 119311441748167) (lf 9298194954321929224270) (lf 119311441748167) (lf 119311441748167)) (node (lf 1024123) (lf 1130522266342981692) (lf 1024123) (lf 1024123))) (node (node (lf 34636831121423) (lf 1144031961552699399) (lf 8117540266714912718896) (lf 34636831121423)) (node (lf 33538661785629) (lf 94564443177004) (lf 33538661785629) (lf 33538661785629)) (node (lf 12913288357932333383710) (lf 139646433362020) (lf 12913288357932333383710) (lf 12913288357932333383710)) (node (lf 3277079) (lf 6789122472035066576908) (lf 3277079) (lf 3277079)))) (node (node (node (lf 1187973) (lf 3440987) (lf 8560226076996030562318) (lf 1187973)) (node (lf 7046832169) (lf 837768490630152220) (lf 7046832169) (lf 7046832169)) (node (lf 15638012103) (lf 9298122882434240004148) (lf 15638012103) (lf 15638012103)) (node (lf 1663147) (lf 1022405086409916438) (lf 1663147) (lf 1663147))) (node (node (lf 5435957263) (lf 98964972404764) (lf 8117288050842128351254) (lf 5435957263)) (node (lf 34637770711055) (lf 139646433263644) (lf 34637770711055) (lf 34637770711055)) (node (lf 53331750412365) (lf 7896134317226884448332) (lf 53331750412365) (lf 53331750412365)) (node (lf 9224480056518695862450) (lf 1022431475628900388) (lf 9224480056518695862450) (lf 9224480056518695862450))) (node (node (lf 1269787) (lf 1144009971790233646) (lf 972865486348337184) (lf 1269787)) (node (lf 12416606359) (lf 1144001175227154462) (lf 12416606359) (lf 12416606359)) (node (lf 66526963769369) (lf 1035945568885276758) (lf 66526963769369) (lf 66526963769369)) (node (lf 16980484285) (lf 1022438074846249028) (lf 16980484285) (lf 16980484285))) (node (node (lf 87421577519247) (lf 136347495694341) (lf 7969885255928744820796) (lf 87421577519247)) (node (lf 69823216705567) (lf 9150620983040286703660) (lf 69823216705567) (lf 69823216705567)) (node (lf 811043) (lf 1022399588180606988) (lf 811043) (lf 811043)) (node (lf 3162407) (lf 8117360102938608271372) (lf 3162407) (lf 3162407))))) (node (node (node (node (lf 1138821) (lf 3227961) (lf 78069486485518) (lf 1138821)) (node (lf 10805829777) (lf 1144040757645852677) (lf 10805829777) (lf 10805829777)) (node (lf 14161600707) (lf 9298086850338686091310) (lf 14161600707) (lf 14161600707)) (node (lf 9076870067985174806694) (lf 1022399588314824718) (lf 9076870067985174806694) (lf 9076870067985174806694))) (node (node (lf 13624254603) (lf 3359083) (lf 990879885126008852) (lf 13624254603)) (node (lf 12550774955) (lf 927853678659469340) (lf 12550774955) (lf 12550774955)) (node (lf 42336231399437) (lf 9150620987438333214772) (lf 42336231399437) (lf 42336231399437)) (node (lf 8523735143) (lf 1022420479841370138) (lf 8523735143) (lf 8523735143))) (node (node (lf 1812111379) (lf 139646432673799) (lf 8560009910810986151962) (lf 1812111379)) (node (lf 62125695672337) (lf 783713202621235230) (lf 62125695672337) (lf 62125695672337)) (node (lf 12470404365078690807826) (lf 1035940071998275660) (lf 12470404365078690807826) (lf 12470404365078690807826)) (node (lf 17114800375) (lf 1022425978875985968) (lf 17114800375) (lf 17114800375))) (node (node (lf 33537319477275) (lf 112159112429644) (lf 8117414159328276348964) (lf 33537319477275)) (node (lf 2039993) (lf 9150368781461153497132) (lf 2039993) (lf 2039993)) (node (lf 51133398229021) (lf 126450683117658) (lf 51133398229021) (lf 51133398229021)) (node (lf 3383707) (lf 6936615359831718608908) (lf 3383707) (lf 3383707)))) (node (node (node (lf 303109) (lf 3178821) (lf 6789122473134578204686) (lf 303109)) (node (lf 99517413531813) (lf 963857187447488540) (lf 99517413531813) (lf 99517413531813)) (node (lf 98531217785703672605851654) (lf 1135002771931267118) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 136904835915945) (lf 1022435872199081998) (lf 136904835915945) (lf 136904835915945))) (node (node (lf 112711552868493) (lf 3252619) (lf 990893079265738772) (lf 112711552868493)) (node (lf 90673421238057828838834188) (lf 1117005965339246620) (lf 90673421238057828838834188) (lf 90673421238057828838834188)) (node (lf 130306960629901) (lf 9371873833230728282170) (lf 130306960629901) (lf 130306960629901)) (node (lf 13577312605488510795824) (lf 1022408385615937568) (lf 13577312605488510795824) (lf 13577312605488510795824))) (node (node (lf 10256777027746147745798) (lf 1144001175226662919) (lf 8117504225823265783834) (lf 10256777027746147745798)) (node (lf 1482931) (lf 9297996769550045495326) (lf 1482931) (lf 1482931)) (node (lf 134155184259268) (lf 1117005965339344974) (lf 134155184259268) (lf 134155184259268)) (node (lf 113643491687329514818043960) (lf 1022438074040942648) (lf 113643491687329514818043960) (lf 113643491687329514818043960))) (node (node (lf 51131384569877) (lf 1144027563976278094) (lf 846773491130138672) (lf 51131384569877)) (node (lf 1126003273486450858) (lf 9297996777246626889772) (lf 1126003273486450858) (lf 1126003273486450858)) (node (lf 6510207007) (lf 1135033558256894048) (lf 6510207007) (lf 6510207007)) (node (lf 3260687) (lf 5903633720499123699724) (lf 3260687) (lf 3260687)))) (node (node (node (lf 204807) (lf 3178833) (lf 8560081961807954444302) (lf 204807)) (node (lf 15503515811) (lf 1035922479140667420) (lf 15503515811) (lf 15503515811)) (node (lf 5436416071) (lf 7896134304032744914996) (lf 5436416071) (lf 5436416071)) (node (lf 1941731) (lf 124807723646996) (lf 1941731) (lf 1941731))) (node (node (lf 113810124955787) (lf 3383707) (lf 990910671452045332) (lf 113810124955787)) (node (lf 8707709976289488486564) (lf 138546787336220) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 114912858300559) (lf 1144016568389992506) (lf 114912858300559) (lf 114912858300559)) (node (lf 2007251) (lf 1022438072430329888) (lf 2007251) (lf 2007251))) (node (node (lf 3825410069) (lf 837765197128482862) (lf 8560081971703559094304) (lf 3825410069)) (node (lf 93091568025198314593337380) (lf 963857187716382750) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 118211661586583) (lf 1144027563506401358) (lf 118211661586583) (lf 118211661586583)) (node (lf 2072827) (lf 124807723647038) (lf 2072827) (lf 2072827))) (node (node (lf 34636696870935) (lf 8926298202) (lf 8117414170323392626744) (lf 34636696870935)) (node (lf 11658900734476825231388) (lf 1144008871808548908) (lf 11658900734476825231388) (lf 11658900734476825231388)) (node (lf 6510288977) (lf 1135033558256975974) (lf 6510288977) (lf 6510288977)) (node (lf 3277083) (lf 7969714092754625363980) (lf 3277083) (lf 3277083)))) (node (node (node (lf 1253521) (lf 3277151) (lf 720660604922314772) (lf 1253521)) (node (lf 12416524455) (lf 98962489376796) (lf 12416524455) (lf 12416524455)) (node (lf 14564335817) (lf 1035926877187555380) (lf 14564335817) (lf 14564335817)) (node (lf 7584194637) (lf 1022418280549646358) (lf 7584194637) (lf 7584194637))) (node (node (lf 3288604689) (lf 102263641554972) (lf 846759197478977558) (lf 3288604689)) (node (lf 91277957943850287122137102) (lf 136347495825436) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (node (lf 62128917192781) (lf 9371873843126332932172) (lf 62128917192781) (lf 62128917192781)) (node (lf 8121131061) (lf 1022438072698765348) (lf 8121131061) (lf 8121131061))) (node (node (lf 50031738740763) (lf 963869285229969460) (lf 7969930276531855818784) (lf 50031738740763)) (node (lf 101167016493206) (lf 1116979577060327454) (lf 101167016493206) (lf 101167016493206)) (node (lf 16711885015) (lf 1144031961552781398) (lf 16711885015) (lf 16711885015)) (node (lf 8523800639) (lf 1022435875957178438) (lf 8523800639) (lf 8523800639))) (node (node (lf 87971601793166) (lf 138546787385351) (lf 8560226102284798001212) (lf 87971601793166)) (node (lf 1432213954964602910) (lf 9372080991117006307372) (lf 1432213954964602910) (lf 1432213954964602910)) (node (lf 57731139018789) (lf 1022407284762116108) (lf 57731139018789) (lf 57731139018789)) (node (lf 3309863) (lf 8117396131735627300876) (lf 3309863) (lf 3309863))))) (node (node (node (node (lf 1138823) (lf 3391803) (lf 5682272792713718054926) (lf 1138823)) (node (lf 11208532131) (lf 138547391594608) (lf 11208532131) (lf 11208532131)) (node (lf 11953940559313576148996) (lf 963865985285799982) (lf 11953940559313576148996) (lf 11953940559313576148996)) (node (lf 57731273498697) (lf 1130491476929937422) (lf 57731273498697) (lf 57731273498697))) (node (node (lf 11476885643) (lf 3539307) (lf 882795691481792532) (lf 11476885643)) (node (lf 11745452171) (lf 112156897542172) (lf 11745452171) (lf 11745452171)) (node (lf 100344827939109294114947084) (lf 1144013269855240244) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 7449731119) (lf 1022424877887946778) (lf 7449731119) (lf 7449731119))) (node (node (lf 14161207443) (lf 927828389891653637) (lf 792718200973688858) (lf 14161207443)) (node (lf 11216124826914795094032) (lf 9371729702649489375262) (lf 11216124826914795094032) (lf 11216124826914795094032)) (node (lf 14430134467) (lf 9372062994310682837068) (lf 14430134467) (lf 14430134467)) (node (lf 17114783975) (lf 1130517867491098672) (lf 17114783975) (lf 17114783975))) (node (node (lf 51129237069845) (lf 1144026463994478599) (lf 7674728330355460833316) (lf 51129237069845)) (node (lf 16711622809) (lf 7600869300864496861228) (lf 16711622809) (lf 16711622809)) (node (lf 68725987057693) (lf 1144040757645852762) (lf 68725987057693) (lf 68725987057693)) (node (lf 3260681) (lf 8117206980551277395980) (lf 3260681) (lf 3260681)))) (node (node (node (lf 1613957) (lf 3342661) (lf 7969714093854136991758) (lf 1613957)) (node (lf 810742502000967812) (lf 1035914782559158300) (lf 810742502000967812) (lf 810742502000967812)) (node (lf 118211393167559) (lf 9371981913024715604014) (lf 118211393167559) (lf 118211393167559)) (node (lf 1117020816129196200) (lf 124804636262420) (lf 1117020816129196200) (lf 1117020816129196200))) (node (node (lf 918828891648401540) (lf 3449251) (lf 972880879511109652) (lf 918828891648401540)) (node (lf 95119232770189) (lf 117654187327516) (lf 95119232770189) (lf 95119232770189)) (node (lf 8707854109071898132620) (lf 963872582355566650) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 958547) (lf 1130506871300915232) (lf 958547) (lf 958547))) (node (node (lf 14429659287) (lf 837764097616855084) (lf 6789140497428692369440) (lf 14429659287)) (node (lf 1532083) (lf 918821191845249054) (lf 1532083) (lf 1532083)) (node (lf 5973401671) (lf 113257214640206) (lf 5973401671) (lf 5973401671)) (node (lf 16712114409) (lf 1022424880169648188) (lf 16712114409) (lf 16712114409))) (node (node (lf 1302559) (lf 117654187327493) (lf 8560136023695180660784) (lf 1302559)) (node (lf 1126002723126591642) (lf 927836087681400876) (lf 1126002723126591642) (lf 1126002723126591642)) (node (lf 6107619359) (lf 139646433362016) (lf 6107619359) (lf 6107619359)) (node (lf 3195157) (lf 6789095450437302304780) (lf 3195157) (lf 3195157)))) (node (node (node (lf 335897) (lf 3162451) (lf 7674692289463813898254) (lf 335897)) (node (lf 2751782949) (lf 1144008871808172060) (lf 2751782949) (lf 2751782949)) (node (lf 5973286981) (lf 9150512901047276126260) (lf 5973286981) (lf 5973286981)) (node (lf 1958115) (lf 138002668584980) (lf 1958115) (lf 1958115))) (node (node (lf 7600770206283894702214) (lf 3506559) (lf 6936669408524805292054) (lf 7600770206283894702214)) (node (lf 8707709976289488437388) (lf 7516979228) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 131405532684431) (lf 9150620990736868098106) (lf 131405532684431) (lf 131405532684431)) (node (lf 2023635) (lf 1022408385884373028) (lf 2023635) (lf 2023635))) (node (node (lf 5973155865) (lf 95666437832750) (lf 8560118000500578123808) (lf 5973155865)) (node (lf 103916265447589) (lf 9298122870339612098590) (lf 103916265447589) (lf 103916265447589)) (node (lf 9076770979996205891734) (lf 117654187360342) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 14020088513050675347548) (lf 124809065988158) (lf 14020088513050675347548) (lf 14020088513050675347548))) (node (node (lf 4228112411) (lf 138547391594586) (lf 8560226100085774745656) (lf 4228112411)) (node (lf 139100906021045) (lf 1135001672419639340) (lf 139100906021045) (lf 139100906021045)) (node (lf 53332555800609) (lf 9372081023002843512934) (lf 53332555800609) (lf 53332555800609)) (node (lf 3244321) (lf 6936714439023520940044) (lf 3244321) (lf 3244321)))) (node (node (node (lf 1646745) (lf 3490145) (lf 84666556301332) (lf 1646745)) (node (lf 15637749925) (lf 1116991671687872540) (lf 15637749925) (lf 15637749925)) (node (lf 5302231115) (lf 1144013269855060020) (lf 5302231115) (lf 5302231115)) (node (lf 7315693613) (lf 1022431474689376278) (lf 7315693613) (lf 7315693613))) (node (node (lf 10805715087) (lf 6442680327) (lf 8560226081394077073430) (lf 10805715087)) (node (lf 96218744414351) (lf 1144050653250650140) (lf 96218744414351) (lf 96218744414351)) (node (lf 101553310987325458780586000) (lf 9371909871923351961676) (lf 101553310987325458780586000) (lf 101553310987325458780586000)) (node (lf 2040053) (lf 124805710331942) (lf 2040053) (lf 2040053))) (node (node (lf 85232590957989897477251090) (lf 1035926879402246196) (lf 8560280130087163756576) (lf 85232590957989897477251090)) (node (lf 135252279607446) (lf 1116979577060360222) (lf 135252279607446) (lf 135252279607446)) (node (lf 16711885001) (lf 9371981935014948159574) (lf 16711885001) (lf 16711885001)) (node (lf 140204511772910) (lf 1130522267685158992) (lf 140204511772910) (lf 140204511772910))) (node (node (lf 53328528793629) (lf 126452897726564) (lf 1044949469739221054) (lf 53328528793629)) (node (lf 12685025441) (lf 810743596881182766) (lf 12685025441) (lf 12685025441)) (node (lf 107598678076771388835266596) (lf 846753702403866636) (lf 107598678076771388835266596) (lf 107598678076771388835266596)) (node (lf 3457325) (lf 8117414146134136815628) (lf 3457325) (lf 3457325)))))))
set_option maxRecDepth 524288 in
private def p31647 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x4dc42da85b11a594dc66a185c71ae94d9e09f9366a64b00a42499324a6df1c6c2ad855d082e11329b6c5190a69401680290c7034e45c29b5c46d08e610629b4c193034e3f229b3c57d0ab54d96991802b0236096c1c0402380d6008c11e53639fa642440da917091c3007c0108188904f209c41a88e08f2f1d3c3cb52ef8e3a4d5a464c5e525de232246ac74f11a94d8637c867b0ec31d3c3b047ff91561ffa9afc19b1d1549ee882908b03363f323b1c74f0ec5486e147921a91ab1d8493d88d4a3c347848f34855915621528f0c5f723c14d7640e8fd10336442240ec193034e3f023cbc7971039238647092b491130d5c409c8891156204a3fec887117e1ff29a6c701007a0cdc9a6535b845a3b9299cc25f1e110efe99c806485f30be41df535980ca4ce40585357872e0de29aac66505b14d4e19f8378a6a315dc2ac534f915622229a6c39706cd4d2e02180c707e203229a4c3ed1eb94d1e34b86048f3b22dc3ce8064a68b217410588330fc54d0e2809307a60e0192986c065261a08ba9a0c6f90cf617a41b3836504520f042fe8761267f221c45f88cca67b154c0fc533b90c61f2646187c8a62b059c98a48b1919622c4367531ba6361f323dfc8c50f7d4ce698c879a90cb219445b93378fbe084a99ac15b24e94cce08a8134a65f1d649978d2fa666169c2d485ab1a5d4cce9998d450b7635da999c5bd0b82348a997c759265e3654998cd310b8e357a997c7591a424cb66b585af1a7534862d885b51a414cae3ac93299b8a1e9e6c985bd1ae906060c087a6a64f115493a5325889e13aa991c04d009e0e02990c6fd116722fc45986cea63f22dc432531d8fb61ec646187b0a63722dc3ef5319918a1e9a98bc169262b042c0415313809a013c1be5311821a020a987c5ab1ac14c363f3879aa61715cc3cfc0650f3e219a983d3070f394c264329307916e21623f4c8b70fd128365058a0d01054c160818082a60705ac041418d8aee15720c5c18d004a062a980c38106f2046c0b181488a73099c11745318a621b5c29c52ff882e104c2975295868e0d149524861917e218244bc6530d664a5444b52fd821e020a1cfc75502ea165c1cf52fb906a209a97cc32306054bde1918306912722ac44948d591aa20743bdc7510ef61b1c1d452f5a47a231a979c6b5061a0c0a978c6590caa18ea977c8cb10f54a062f59280a5db040406f52eb853a4a72974c4330c094b9e14e92218eb60f74910527d867e49f2972c47501051f5646187d4a5c71f84970c79f00c94b7e3ef8817916e205a40dc87910354b76307863ea5b704ec041489d913a194a3c9c79311914b6627886b6a5af0cfc94447978f2e231c3b052d5853a19c2969d2a50ce14b4606d84e6a59f1b643768532a59b1d6c14e86a9076e1b843bf486b91ae21aa965c07b00fe0862917c449241921fe3ad922e8f2b1e5443f52198eb64862964c2a3030a4a72963c7030a6548563ad9214a58b146c28e8030a5871d6c1df52c1828e07d295fc665257b1d6c31d52bb8eb61dfa95cc729028e0e022b0c1470ab7158436f855aa56f124c2488030a56b1d4438886970ef54ace141863e8c1717ac30552b18be21a8c22487250c2d4abe2f885f504b54ab63cb88970ca54aae3b392a98ca6231c46b889690e71e54439486d919621b2953c29724454a96247848d00614a8e0168188a543186c303529f8be617d4018529d8eb60cfc1df48519156214294dc6b52533232446588a4a52f4844451529591ae228a949c68b24a94a46348928f8ea21dea946c0db25170a7418352898e52051c1bd5287a4f62352942c37b25071bb42b14891917e224244cc8990ca54a06219860aa4ff194c43888ab113949f63328661076d49ee46b88c6900b22ac402527981ca038c0128077029149de38e83970e9949d61c6806510321e7e450879ea4e70d0c377811f06f549c6209844c86d700f4139821f04790d861b086d906d502e601d82c9017149be0aa811702520834936c7bf030323143ee417f830200340bf526b81e20822934c339076d499e3948148a4cb0cdc1bd520d8e4e4832931c46708c645ea930c5f10c2219c292fc21f047549763838364a4b7013c149829504b549662f98428a4af09d413982d6854b3b2422b8ecc844b089415252558eb60a5c33852538d46122c338525184de09ac89e524f809e09dc041480984da0e1a000c267001e0004154822f10120c62926c05108de020a925c2cd2489492692280bb0d160b5a923c4790e8e1902922c03b0171202640487e7918a1f9a921c00f000208bc33f82329083230c420439f875e1b342c5439d873a0e7c041524188f2020a91fc6ab09d548f646b881ca46b48d46ce424d86820e4c12683788a1b085409d81f88a13142403d850ca477051c0fd5239a3c23fe424c91e2a46f1d6c14b83db077548d62d58dd8a43b1a1490e52338d120f9c16d45ff8bd21bf433f85fea4630ce41b4522f87720eec36c865d0ee548b63e688b70f6948ae39486eea4530e6c1b25227867e1bba912c6fb0d060f443b052238eb6488619f83b6a43f236440fc8cb103d487605482b6a4370cc41d45219867e0a741db45ff845a17fa90bc7b11186215a90ac33f0771484e32988d91133232c44c521191ae2352907c7030ee548362f886a504b2185a31dc7230efd18e631c80810c75) (ReplayFast.packedGroup 6 0x1c741bc544d8b2a166454e52e5807e4b92a25c8690e6551262d58c1aa88f47cc2ed9166a88b16c42de8d8aa8874cfc2fd54418bae3d2aa1fc08b018d50f63938616a877118c7c3543984360922a1bc5411d0150d68aa91cf0bc6472aa19d3950ec550c69bf855ca85f1bb42ae524988d24922a16c21b045d50ae162823aa85339ac1a98ef8a61f35f49878d6ca84f1a0c3b254258eb60cfc9155423852e0eeaa10c105017d507e07f80e2a83b1a8c12b8616a8371efc3e5541981260622a0bc0990311505607e80be86b320441ac5413867e0deaa08c3dd2429503e3798762a81b1eac3e1540b8d3a30caa04c2590701501e08d8148996b22fc12d8027031132ae65a84ef1955501638386eea8071a8c39284490c25500623d8642a7ff08b437e85fca7fb0e3c9fdc33724b94fe61e388a0a7ef1cfc30953f587b64ef29f9c70d11654fc61a0825aa7df0cdc1c88362a7db0a4c16d53eb85260c1a9f4c2930ce14f9e204837aa7cb19ec3418be4a7c70ecc37753e1879a2bea9d6c6a327594f6e37d868327b54f7e354877ea7bb1a0c3af539f8df64e7a9edc3d10ecd49be34f926ea7b30a8c1dd53d78c3218529eac29d27554f4e1e986fb0ec51e8e3d188c6a5c74b8c10452298e0248a2672c66f05b532769e98c9d078a33929e9c3d3079a312a9e8c07900fa08629e7c07b08514f362148530a797146429953c9884a14ba9e3c0770a214f1619c8364a71f4e3c3bf53c3859e19c29e0c7bf0f314efe19883aea77b0a5c1db53bb86721bba9dcc28d075d4ede33d86f90ebd039604d80e4a76b0a5c9d553b385420a8c96253b1812a49129d7c23505ad4eb622484e0a7570f649345287a50e1d829d4c22304714e9e0818306a74b104c22553a38d421c7c236847b0c254e86350871f0c2e184c13c8642819b0a7c0668306a73f0f4c3b3539d883a20fc032539b8e6222e642388b8a7330a741855397813203729cac79311754e4e142863ca7231bd430e8732a71f19941dd538d901a1e6a9c5c29d076d4e1e19883aaa6f7026407253698f36203418f53658f921e42193c327064a020a9acc59b26af1a043af53478206038a9a0c10d04314aae3a7828f079a4aaa999c26d24e94cae141863ca64b0cac1948082a62b1e6c4068320a60319ec3b352e98ad21cc293cc10101c549be145888689c7198c27152498826113a90dc61d0e61235e019935891971d3c9a048c580964e1a461c01f264922fe1a19364873f12041cf48bda6464c0245bc19324dd22d601d9248915f1c5497448ab8bd64dea454c1ab26d10be63ad82f8903b06a440e48a18eaa486a44fc045266522762f5934691370a0498a4895867e4d5a446c757265514e601b8538910b013493c46098bd618221d6c755075917ee2f485fa825300d409446058bd61812118c037046108ce01b8232845f00dc117441d8072107220fc039083d02be01980ae815700cc05540ad806602b2058c033016104de0228136826b011409a4133808a04ca096c0350259031602180c48193010c06440c78086031a065c0430195091e02382468493011c1244245808e0912097c035025d108601c84208497011c125412b806a04aa21bc049086d10e60248438886b012421a443b809210ea303c5eb0c0d1fee46587fa909f232c4274881919622123d1c8d70f45211e46b888c8f1f22843c7483b914220ea3fac8a10fe91fae45087ea8f5722843d5480b9142202a3dbc8a10f6d211645088468f1b22dc3c647f3916e1fca3e6c8b70f991f0645b87c0906b22dc4224803906a200a429c88110a51f6644087d8910f22ac44e4879915622a2434c8bf1179204645f8810906722fc44344899066122241fc833107d217e419886890bb20cc42e484b9066212a426c879112920c643c8830901b21e440647f790f21fda3f6c8790fd91e2e462878a9073231441c4829918a20a228bc8c30a2d1e264618788905b230c41647ef91861fba367c8b50d9d1e8e45786ce8ca7227c32947a19136194a28bc85f0a2d1226426848880cb1e8c032479b8f4201923ccc79b00c91e463cc8064802b1e4400a478f8f1e00523c6c78d00291e2e3c58014a5431a3c2f592a087531d541d443b18eaa0ec21d5c75507550ebe3aa83ae8ebf1d3c3af47678e9e1d9a3b2c74f0ec9162e3a9858a8bfb17a42fe536b8be64daa976c04b25d9499e02692668173041c05c520f8eae483a938c05124e14a36355928ca4d31d6c934525f84e6497a923c285248d096e027825a889f0144227444d80a21132225c0510895114602884508eff1d643bf463b8eb218ea11dc03d047502f601d80bc817700ec05d44198be61062070c04b01c1039602580e48c2f17c430b4149809a0522071c04b01c5037602580dc81bf012c06f40bf807602fa30ac5f10c29184e2f88612847300f411c4241807a090211ec03d047908fe01e823e885300fc21443b78eb60eda1dcc75b07710eee3ad83ba877b1d6c1de52258e9e48923b9c7570ee5008e01e8022a55f013c9575259807e49623c4c78900294e260a89274a70f037404d809d0ce14e1622785f3082e1bba9c1c6ef024a4df29c0c66905460a84377937f8a3e1484018537d8cd2199c051929ea6f71a5c30353798cfe08b41585377867e4ae29bad3750b7216ac5b653759b2617145bc536fa6de4dce028855aa6e3)) (q (ReplayFast.packedGroup 6 0x567e36a86e90a6953a619194e8aadf17c431c8ebb1db6326e2f8872f2add325e64d8c96ab3b5674729834d1c9156761a783511dc9566e08180912b3312b405d55618be2558453f559784d6099476f559588ca11847b4530d84364c32ac9d5930352065c72055939ca6064c74b55918b46518aac7c0f101f2382aac6d56915c151be3ce87990f522a963df946e954317c475e8edb1bea39147668ec5036612645528aa10c3a2a7aac1d5831c02069c72955838352560aac5cf870bc63e2aac4c6890cd20f9c20382d72b0f0e3cab5558581220382ac1c1ad1bd90c6e358831aab03560479382611e11560613782651df555feabe8ed10bae3b32abec5db0bb23df2abdce610bc63972abccec503263a7aabbcecd03263a8aabac88710460ebaab9c6b11e4555c60d58e84a52f19cc94b4af38be22bcaaabc1e906f54cee09a933b0ae12bce579955715cf188c3148ae6aadf325c6488c9b8c36326aab6c7b1018955ae2fa952caad317c456e861d15b536ce6d68dab0c5236ca6d6c61d0c4636b2407d23d101d559e25c80250175559674a8e8f06a23902ab1c4d90899558653d861d14f1557e2fb8ec4aabb053c09a483b90761f3aaadc049008a39f2aacc6dd0dd21572aabc5f115d32bc430e8ae8aaab034427348f38bea09fc11e484d909a1e6a18dc2e9063523be47788f30105554e47588ed0105554625384710851553e13c8378aa9b05841bd53138dba1bac989554b8dba1bac1bd4af79df239ac1a88f3895e717c4575caeb15ee186c579554988ee524428755478be229f453d861b14f15516238810909521442aa1c8d9103e0eaaaa0c3ed104e2282a92d5251db554fea9f8e11034e399aa9fc1ab035e37b2a9ec1ed06f554ee77185f71e5554e656e861b15bd523e084948ea8d71e74a35538da71a0c62a9ac16b01060a04a9a553786d60c0aa9ac27d05b154ce23584eaaa63171c5a4552f8b9a348aa96c27d047954ae0aa826529354cc63ba8d2f266154a675d8eb306a23912a93c27504b554967c681ab1cd5548e2f8807f00fa18f2a90c10f0a1d547e348870b251d54762de85ab1975546e65c85b11985545e23795168f3f1e7c2b8551987b24852a8bc27925b951ae3ef8210a4cf499ca355515843e08e2a89c107248946a617791a8aa230d1415083b6980f13dc2798c06a98b1a2c16e53f78dea53123a1c71927ee1bba39ec73d0e861bbaa87c04d009607eaa86c5192849542e29a84b30a65501628c9404a9771c741bd48af8bd622ba95dc6a7257529b65338a6d14cb52ec53255098e1e16442b495078ebe4e5439854bb8b4e29a2536d4bb14da299c390877f0d4e298c2d48a68aa0b1814398842b0aca1562a81c42b09da1382a80c6a70c7553fe42388c6a9fb233c43c86b2a9f71acc94c875ea97752ec53454f988921c942ac53378f3a4cdaa7bc71d244d53d63148730a9e7168c3b954f181260eeaa77c2570061494e2f89252a44f1d6c91354ed852e0f6c91154eb87c60d8aa74c25b06f1539e3d480aaa987530c39854e58b46483aa71c73129c322e430254df8e66537643488a6a9b7221c367488b90a6222aa6cc4750851535e3ac872328e95356348867709ee1acaa69c28d0751534639386eea99f1c8c1bc52978d221c2c3149297251d533616b82dd065602eaa65c425083152f6a5e88dc91032204452544ba896236aa64c6290bfa530c39954c78a32160aa62c6290bf5530e44088ba915b200c45654c185be0b6c11a8299006152fe30d85faa97b21e435a54bb8b56299aa5cc6df0e9952de38e839124c952d637d83c70ec14a5e94b86b2a96748d46d954b18a12144408184ea827300ac0128139286152be07581c30411047e1a8822e823b047c08e86eea95b024407e92450176037c06e94ab89161aaca4554a98d4a0c0aa53d49d0f21130e32a8663097912ee261865b0975529625b84a50ce14d1607c934509fd528e09494a1870e206c3e247c788aa103c09587c70839091e3018246a93f03e43ef8859041613fc0df84c501bd52763e487ef026609140df82e101b9526e0788033008a04543cc87bf292d52660d380b0a92f069c0954865822e064c095406380c6017c02d88650ae11f4e3a5847b0c7d13a642587d289c7138c274483f8d421dfa18dc79b101a0c6a3d7c41d107e1ebaa4ac641292701f42c1549180ee160aa47c4ad0a21523632a8663097d522e34593e88f8f20fc3e3548982d2160aa43c08100f2143aa42c74b0c814a6e33a929aa907116c3ce5481866e513a941c729028e4a0c95c47058e4e1a9412c861486ff1c143b9437786fe1b841bb547f82b204542a281368fdb086c02c805b0fee206c3f6824907161874119547d8a4a14ac37741218242024c1d9818ea8f71f3409b547982421bbaa3bc115025551d619b86eea8e7088c11e547184fe190a3d6c06100ba018c11787ed0f8a1eb4a37c129001a02aaa34c06100ba003c0089468a8db01e431e436f86e60dbc377546b86ea1bbaa34c0ab281a04aaa33c117033604aaa32c413085121de3db8876a8c7024c05d5461813e0622a2fc2490fde1f92a2ec087018e02b498c87b2a8b704a4a0d8134a4230d0c018424b8fee092a06fc09101fa037a3bdd211247a1deaa2cd28f28af487c1d45455812a042405d545384f608f294dd29b0ebd514613e823aa89f) (ReplayFast.packedGroup 6 0xd72ae8c27f2ba150b612f942ca7ef19cc9fb55618cae5582a40c391290122be34c88aea83b1c9ca0e542b84f650aa9f2c67527c922ae38888aa913f053444f489d8e22227244ac71d112955b6076831f100f55b440355e181225782ac2c0fd2b0920fe38f883ea9cb1a1ca7253a588d24e92938c46924e1497e01e925eaccf1aac06d830aa42717ac90992b4ac8f0cf4b235665a5f6234c3b14647a47a0ea2322c6450c8e5162981c2812605598e13d82388f23118c07d8790acc3042405f565f88ea18faa77c04f29dd597632d84e6acb7057c3978572acb3041cb1a539782024e5a90bd21709fd51a6332866f09d51eb6a3487acacaf0d4409741818302084ab2ac109095a518ab29c49d28b9594632a866505ad593e08180e0a4830a0c920564d8142027c338564b821e0a0c1965649821a1442b0ec1092c39591e19d8030a623058498853bb8eb64eeab22c1011189590e94c86b6a9d70cdca75549188d61132184c07b29210c0618486650601590635386a90d42304ab1fc5eb0d1e4ab2914c33907b248a2b16d62d097158f61e58a8aac670cfcb1954bf8ce652fab1dc38f24c958e636c837a87570f141d55637820a58d60499244ac670e5c1bd56318cea52d2b17c0b50532028a9b8d3711b8958b63459245097555be08a956ea8ef0534a3b424b84962122b15c44b2be6113aa3cc12328f158a624d81b52c4f021c07480ac857f0afc338562584360912b11c03908ba4b82b10c46d0105587e04595ea9b5b36b4a59561d895202eaaccc1092b31586e3a0873b023958660c981c1041551fe1a895cc85bf11ecb0b42d585aa197416f44e989d210e241dc40f28fe20ec20f561782d25772a68c02b04b60d0ca685615896602eab09c105017521de094926d0411173e07784cf0ba6161406388770b9d584604480acac1f05540e695c0ac1b1c84aec55c590361f42ab7c14d2b8a55bab05c65b09d558260f49406ac0f021c07480c6ac0b05ac927560388da112ab00c7dd0425570608a95c0abff0244aff4a9988ba12640d38a9b268a16ec54c55ff81fa02eaafec1ef2bc924e62078549086924d649c8935010557ee23b8582abf30124a4140198032008404155f7802e007c0414aa5a6322a923d7c013001a12743d780aca73b0124207939cabeb11e4288435d86ba08f2aaec1cd2ab957ce351861490cb055443255f18246063aaf7c095012e19c2af6c03504261f743ef87bf0f3a001c095551584e65452af5c4cd018d07560ea943e905300d441455e983da52b2576ca8d14f20f1c57655e7881e180c21b55e582ca501aaf1ca351472170452355e181fa4912aefc5190ac5577601d81050105135e15d84d709b619c2aedc4770a21107622a840f086a107441c8842abb31a9c3bf55d789ba137c33855d5822e0d4409452dd80fa01fc96e55d384c60e1aae8c4750c85573e40d838684931fdc12455cd84d20e1aae5c25f043608caae4c5190aee571e37f8534ab8b506c09555c3908a4b840018434a8d703dca3555c1835656fe105926d025549060879240ab7b0bec12d802701c156ee04580c4903b20747d081971f5556e62a28e88a93303c4a4c55b581324a7aa9cd53915b556ce75385e31d4555863349560ab3b56747718f2906a6393aad8c0eb1c650f5e3c283d6aac30b74ab082daab5f1ac476655a9872255aaacbc6e90daa106c29a55958c063172ac8c34f02ae04a2ac4c14d2adf04540994c918be232346488623191d52beaca8f7108ba3e1a99cd59726723be2550c353285920ae0ae81551cc120a697087c302550f5e1f382a70eba562455092592b2256bcad495b12ade056cad98af31e4e3abc13680f72b6a0f5c415882910161f7418c94af04120b8471e81bf2b6f03f404880dcab6b0d3c73555b395e63d52ad8c3e72b2556a61f395911542564cac4959124b255bc19495a8ab5f562434486d507ce19a437582dd05b6568e1b29560ab230f9c33486892b46564416e827b05b5564634483e72b4601e436a95910ee5568e34486d507ce562433486eb0bea56acad781072b4556be34483e70daa1dccac8868907ce562436a86690dd617d4ad155ad807a00ec16e55a3ab460b72ad5c6690dd617d436a95aaab530f9c92c8aa12b120a9c3ae8af30dd619a41de85f51eaa3abcad4823d1df20d3453783a51ec956a67aa86eb0bea1b541a4836307ae50ac4158e130f5603c4ad3c089015555be5798f38a4b317c431c4aa18be22a8492c92b32b121a2436a83e70ee6496433486eb06ca558416e810708163b6c2d195a6aac317d4a2952598d121b541f3925915421bacac483650cd217d416d82d711e608f403c807d0b065394a31956125120862ab0c6eb0daa0d9475d8ebd1db63a2c722819d069e5582550c5f30d121b541f3877324b255bcac486690dd617d404095a9154256aead182d6954311dc23d808100f617d42058edb2b4e50ac55055a79d7a3aec33486eb0daa0b741b18eb328c60d347458e45033a5582ab7c4732b4949662f986890daa0f9c3b9959f2b4a0204ac492590cd21bac2fa8365047a0b74ab795a6ab531a2436a83e729e5569e2058ebaab4b168c21455a386ca08f2ab7c6eb07ce1a2436a87732b12567c92c82c506c65674205956f1da1496633486eb0bea1b5416d82d7096649641b280810479568637586dd06f1))) (q (q (ReplayFast.packedGroup 6 0x523632a948ca5ef1aa497b577f8cea1d7aa46d48d098211c4287577d80ee0cb2bbdc44308315d66026804b03e10d661ac88cc841f5d64a8f413d827a0854b93420d841a016410754c3851e5d5a9fbc62929864fdab58c47f2d615de63118604aeef59340c756b787920a3433c96b6a43f487ca8f57758ce60c3c9ff97738ffa4de2b82c7272e09584e0499612902708b49ff881306b55dc69bf855e901f0cc4146822d075e203c1ad576f878a0f245d1576d86621c2ca2cc3ed0d3a0a3ca2c554382e20fbcaa1928e977719e433b8bbaaed7036c3559769a5a219bc183568f861e1a54314968f0d695d9e1d79765a47a220abb1c33119155d8619b838f06f15d7e14f830aaebb5ba4b62d6c52dc95d6e0e8905caeb3236440f94d2aeaf1a7c23f92acaeab036c0fc57538cca0b6aba8c25506f15d3e30e93feae9b1a5c305574b8b7a2d62ba4d2192a22096aba3c39306f55d161ec967eae870a3c1d74dab8c5236aab32c3c72cc91e8e19887a3296952a6149832329515d063398886ab7b09d4ade573f87d64fe2b9ec27506595cee9f2875eae731b5492f8362ae6f5cdc62a521186824842b9bcc8509e2316ab9ac7210ddd5cce01e8368a4271a5c9095731817a59ec151929cae5f4b0c370877e866b036c1804333866a0ccc3c487e5045d5cb62e58d5eae571a74947553184e6096aa97d52f0b9654c2a97d52f16b15c8eb919729ae5217342e28d30ae5336542e18d44ae4f07e40fa972581320382b32d665114149be241926eae472dec5b185c116915b7e2f584832dbd5c8624584bca39317848e4571f89e61a4c892571daa02293a9b2d36502695c6eb2696ceae3306cc7dd46138d42184a9f4c68907ae4fa2b8bc72127bd5c563908558ae2703fc4625711828e07e28b1cfd122ca12648b1570f8bd61a642418886ae1b05142908124a7e717ac9f9570b8dba0cfc94e81852646060c94f53818e524e02b84d5ef01795adeb5b83aeae0f30b412c8d9eae0b1a8c30957038c321c02b80c7890f495bfe0bb817115b11c0638e870107221d32a5cc6d729715bf6232879cadf7066c7ec56f98db21b843a656f788fe221ab7ac04f00a2185ab79c66f05b11fd612287f50f9d5ab634796acade3020412d56ef8902127ab76d24909c15bae10f825aadd31a3c311870d0c0d5b9e063931d04155b8eb71858aadcb188c3868732adc705bc95fc33f257d4fbe38093eea5b707dc0fa80cf25b55b862f58699110d5b7e34c92acadbb1a4c6a456db8d265b22b6cd63f0ff15b5e049818eadab09641bc56798e0a59e490656d38d561382b68c8ad0d6d5b3ea3c818ead9b01fc03e8642ad3746f4b4d8ffead9719cc31486b2ad9313c435956c7a7ee220644086b28c9b162c32688b2a7af05d45b742f3900a21e417986b504864f5ab62c24307060de2a4fc79d293d5b0e32d866f05b95b0601e803b05a95afe41f8638ad7b1aa431d56bb82e205dc56b419180520642828c1d120a1344e33b86731a255ae624584be832300b40c856b78d96221ab5ac0a90d0a0ad2b59d0c11ffe069c8b456b18d0a221ab57c1b3036a45a296cc69325b15ab631186b4ad570a741dd4de18d4e4af26ebcde11b9b373430e8dd69bb718a46ed52bfa57e4b0a25ac4a3096a19c2892c8790d6d3fde892915d032a3fdaa64c67329915aa60d481ad1f695a9e240858aad4b57bc05d54cda99a024c16e56a387c24a9ab50c6730c524fdc44086b4ad37041c05f5363a43230b2890d1212d3606ac9b1569f8d2a1ad2b4ec7190c294a8e01492a2a6c75a6c0cf9104a00b40149b181ab035e3eb2b4dd0790332422a890d155215e064c890569980a2111c018569784ee096ab4ac6a9257949fe93f858aad270424b1a54e1a9c21ccab48c61b1bbd5a3e44093fead1b211c451568b82ca0522a54c259295150263939408ad13188c6e5568785b657fc180568585b657fc9f55683809a012c0fc568186064bb4185567fa446199431d48b98e1a1a3c311860711721ccab3ec67905694b4635592d08ca71204329888725f621c41cf567b812602f2b3cc28508de190a9d7c295275d59de0b18148aceb0a74934567381a2138ab38c67b0df217f2b37c68b098159b6314944ba896547aabac7552ae952f634886732a3e18a4a5e545385164de290ec67d0bd208b414583cf255a1fe490e52f38d4a1c1412c861925e5191e463864b0c8d1b3634594c528a60b6a1d8c7510d3a0a3c1f68887104621c41d886cd0b15537ea6f86b4acd702a41e78fdea9e302f404a94f090070f44145830f244a4de440188d2a50f4a1c94753f9a96a4bd49fc54d386620f0ca6955ed82aa57b2909c7512425594e1418642ab8309a4ae755bf82aa56fa9cec14f2b81115622a939c8e8717c43a155ab8cae56aaae1c0492b85528e0ab94a2a7031d6c9c0538580a24e12b0cc0e92ca5173e04585cea9a34abca68483b88b220eab07c5d52c1d54760a79618aa375474a8d413980e204e2a4dc14f29351f4e14287d2a92b11eca4a48b7806a22dab2dc4672cb5595e0ab9656a623013498854eb871e53aaaeac1572ba9587e077961eabd703bcaf555e788c2579a550c25f154156f608095bca92f0554a4b545d81d25172123c265048d047e134811ea90b0a14a42544d8b2251329c8c70d272159a60b495faac5f123cb17435d84fa) (ReplayFast.packedGroup 6 0x27d44f885bd1ae6042cc0343a395c21e046e18dbb11be4a4495a87131b6a35cc1d18c87066e3644be885c516ed0e8e1d18825243a334c1e294d32f522f74a548c348747487466997fb07461b1c6e1974d243a334cbf197fbb0161b0446897fb0ec23702bfdd7fb0f02370abfdd809243a334c1988c87065e0fbcbfd8b76b01736ec3398daeb0131b1c6e188d11b761b04b71974d8f023702b71c6750ec11b1e3638dbb11be4a429dcd3611b5d4be60ba93b8a4df0a4c97c521da4de487490a567d84fe08ea973c34505424b0a90ec3d9190e0f746e094ed17ba489446787ff15c20f04937921d2dc630d420084031b760a2c187967d25ce447ab71d26f25d54b9e0ca914ea5770cfc383838f07b20d8a937cd912e9a370c0b794ed17ba1d6c3c08dc115c21664b7183b307b2321c97393db119e231c435926f0da21b7cc04526f8f0237042cc94ed17ba1a0c3a9926f2576162c2418d40b0131c8c37756e38f023704ba296e2ae9b27d44f885c50b7a2ddc6b98183030a4a7cba697ff8e065432ba6c7750f0d5b8e6d79511243a53b45ee8c87047e0f441169192a5cf321c90e94ed17ba17d411f8daf045a3b9a940c3dd29c91a6634c9280a43b487464383391b224eac38389f513e25d149c0974d1b85487690e8b7725ce370c2e28d90a5cf48743918b772ffe364290ecd9115c253b45ee921d1b821a0c3a7859927b6233c463886b25ce370ca80926f1a82120cb7152e7a5ce601e2e08d40a5cf53b45ee93db119e224c973974d8b7a35ca973c1470e524ddc28c856304860b1c215974d1b6949be28a8d730d925c5cb068c3524de350290ec3dd0f02370c3a892e7186a1a741f88b77300e321ca7294ed2439601e19f87811b865feebe897faa43b3644684848117ba2b8490e8daeb00b08b47ef58038b421a049cf52f98d524be2c00c5bb2a023502bffc5c32bb23502bfec09300615fee6b985bd1b215fe61818327027e0e541bb4647828a0e02322c6452f0e191c3b057f783ea02640fc55558e0e00f41b354718a0e5552996cd2f2659185e30b94710c29517e19b97d0a5eb1c1c31d865f29ad47f62ed91fc8f1b4bd4bd440578f821e3402b8128a85b086ca2f942cad875b0c25e56c9816e12f2a61c5e92986228cb6457f58e1e10cc34c94e2a5571a7c2cc848325554ba638792e8a7230e0c9c856c98d265b22bf9c46f0899530e3aa94c2aa0b1c34a8257f187b2062abf7c28925395fb62db8d3aafd705842ae54e38c3a538ab64c6292d915fa61f694bcafcf0adc07982b0ab9f573c3e857e58886138296fd2df070d5f8e1e68ae0a83b112416393ad283a051495b44dd8cde137418551e1a3c2464a5c3c61b170d5f8630d97aa90ef045c0aa8876a5430b9c95057df828e0b1aa38c46f28e15b5636c86d12da95f762218562afb7224c30257d9a75619943bf57d784865d82a83c70d0cea188ca8357d38cea5ba4a7f875eafa30e3c9444dd18d261a5460c484d8c46186c6e84633909a18cabb4c4e119c711b42274ce18e361d3266ed2cb2c91333e20d852e997b5034a3b4cb38e3a1d3244dcccf2fa2333c44d8cbd2a0216bc6594c0582760e541bd489b913630146714cc58b224eda44dccc50b56333a085c1470e521aac06d923b03f2042c66e8255049e337ca1885610aba027c21f86ed060e226c1bd4cdf82d2020c236847709c5337694192b92cce110c14f92108217036c355810d02165da2602ccdd180a19d43c08ce0980b333c3c08c0519c1336629384c2980b1c84aec8cb309e61e0c66f8c050de65f4c46788790d6618a466c57d38ebe1644662418d8a320632602c68d2fa6301434e863b19c55f56013802b031d5f4e66797172fa3338c2d58cc48e2f1c5c3bf530d84be4c32be7c08701895f361649658af9711cc01f804b02024c0aa8ec1c901d6547498e95baaf930f84bdd57c7820e12eabe2c6232f5959c6b38933f276d06ee2ce81752f7a176c0dd526da4da04babe1c11510515f062408886ae9f19fcba757398dd65ce2b6fc7532dbd5abe0d396ae8b9f07742e7413980d204e2ba6c7112e995c2e334970a9a2719d468953ff8cfe4ffa1aec22306b9529e02394a69533176c54c579386465e4abdfc0790c855ef6240858f093d222633f93ff045a2222bddc689241d5ee6b93810103f15ede1e283c91751184e38f8612af6b0f8c893464f90de21d445992fb0c9e0eba647c6230c3a323abd9c68706fd5ec631497acaf5f036c91f437f87ca0dfabd6c69309e61acabd5c68f0d6550ce3148aee8e6b50cc39a545b822a516abd4c28f07514b6633b92d8ad971a4c27996ca858f1c9416357a7a67e1d7a088c0d102215e9627986b6a6771a443594d1b89e6346a0a9c15326755e8e3838532875705d41d556f78d025bda260c6630981162636485892f431d541468679110d5e7e0b88b68a9eb1bd4a7a4cf189e613dc6784c5389ee314a9f4c75727d15e761e48a78af3711cc29b579985265a12bcbc6f50cfa17f2bcad795174a0f1452c579587860f2453e579385260b5abc8c0db06464fae35593eaaf1f49c429a48af8c4622babc6c1752d4f165cb53464d82ea1932163c4490ac50ae615c82c70ce15e2e6ce94031a6904f603b813caf13188c44e57878c8a4a1a9f4c6ab27d15e160ba8b62af070f24b5a578182ea31cab63c6292d8d)) (q (ReplayFast.packedGroup 6 0x4d6e07e808286af0cc41e38356a64f55cc7c64f2984f24aba6eec5f11ba701eca364c4189ee2f82513c5f10be65fca512c6f925351cde2f887369443169c6cd47378e6e18a430d8ddc8e6f17c4b448dd28d371b7437582fb06f10b0e2fa82c30c1309ec11d456b8cbe19a4aa581ed060d0d6676d95af1d710c8637486d505e311cc299422b801a525a066cdcf0be2376433486570bea4f84066922319ce08ac178832107260e3c1ac823d2c410c866e78a21144a17c46ec83211e523af47878f5504e2056c07b861d0c3e49d2190c321193e0f0c1e38bf307ae3792190cdcf0be23764190861d17ba1e14b4c432186923b6c79c8f2702b609b407b88091032202c19083c915f50bc61788669019a488c6738dcf0be2376437585f50daa0c94191823b17e60d641b18c9f07864d6a178c669019a488c6738dcf0be2376436e86eb0bea0bc45f9835908bf549c1bc435987060e5c1c78bdd193e1bd430e83c306622222178c22b0cd203349118ce71b9e17c46ec86dd0dd60f5c1948de5255e0de4bb08397193e2f741e3861d1ea908ae06693e10dba1bac2f88639072e4fbc1bc840d04f2034e19192ae819b17c40668639072e4f8436e86eb06f209e43a2863d1b7e11e4abf40cd87824f846e78a21144a17c46ec86eb019a0e0c1cb838f2cba0fe45ee956b193e1c3437a861d1df208ac793822d01ee2fcc9fa83d719ce2bec6f283312a4a19ec2c6876706b2233c4668127269e21a498a85fb08be1cda066c2f1019a0204236847708e615ac5c693e11b9e289c51185f11bb21b74375837b0afe2f7430e8edb01a63d922b5cdcf144e288c2f88dd90dba197c33386690dd64a24aa583791b0a0504957929f01aa0c1c27283231aae497c2198eeb1ef617dc7b342f1a7c2373c5108a27144a288c2f88dd90dba1bac36a874d17ba187479c8edb1f1610040ad837b1eca3c9c13680d3171a4a246c2856b0ad251aa069c1cf038a38f475780cf823656d2066ca2714461b7432f86690dd617d42f982f12b424abc1bd816501060c9c06683070062033c0698145171a355c2e48d8487eb154c27042f1878209742b293e11b9e288451285f11bb21b7437583790486093c139827518821a6c9cd8bdd0f0a36fc6f2867b0df24d84467934f100a224c304861f07ea0bc4a9d85271e6e16446d243f58dd61b541b39529193d0bc60ad9275071a080c07580f7102a0bc417a882d051e0fd2304cf391db63c9c2fd860902b603dc993539b8e1a1bd430e939b0c0d4f8620193e0ada303fc18353e183fa59746e786690dd61b5491196d119ce2f74b77861927de0f5c6f2867b0df25d041b182290bfa20cc46693e126c15d06334865711e6102c16b53ef8bea59f49f7959d193d5bbe0fe965d2da22f74334922319ce373c51386dd0dd61b543a68785081637941bc96e717e6497cb9c83cb1dca08b464f56e782d219a432b82db24ae15fcaee56d18cd2488c6738dcf0be2376436e86eb0e56187431c8f552d320f5c5f983c306f25ce464f5699a7c23792b2ecdcf0be237643348657072e0e3c31c8bdd2ad6327c30e8ef91db608b41fd84052c430b5c5f95197869e0d448cb560b88ee143aa86c28b2ee9541e23c863ea6ef2bfc577861d15e94b5e3118b88a5934b2419f92d726ee0ff41dc5377a7725c2c9bb950d04ae1ca419f932326fe50940a392d70306541cb4c80310a56106433783fd2445158621f85750ac14c1623b9304aa1b4b5c9bb827707fa5d22a83c72904ae5a64bb85457805e095c22653bf8caa59726b9c5191ae54ee636b921907fa4b5a36bd2d7072e006c9bb827704b6051c39493b90dae4efca8b8562a77f500c03784092e4d4ee69bb92d704ee4abca8652ab8a324b1a1acc3590ecd48ae908922aa5531a04379862329fa4d5a947c6552c15487637995069b431ca46d0521b8d4e122c2754da18a3236826f1c70d24351c7e350871f2de9370e236847709c1370696888252f5d36ee1e996e29b5f36bc2d88db58b7a363a6d7cd710b5635926d0c04d00a2158a6c8c72906821bba6c0c5d722d935ce37f94249aa7069c04396e69a830144b104d0989161094bbd4cd399a62dac2dc8da699a716ac2d68b90990f1a243b94bdd9b422f741d185a91aa658342d38d8087570cc41d54bdd874616ac6f142f787b24ff2178c2f70c960bc2570c3cb051a0fb44f9c69d0d7527c62ca935693df1b7c3768c0491ab069c7fc48738cee1a5418796d12d692096235844e87470e8c6c846998e2a1a62407c25728790e8e6dd921d19a620946e083a307ce2f7414683c115c205d41f28c8706620ebc410881110461ffc9a789f313de19e46d786fd045a4ffc40783572fce09c4315812724e90e8e4128dc113e2370ca728d091b761a4433b8ae1090227c46e1921d19a61d541d1887302ea5e342cb88d50d922f7414683c90ca530d624980d709d52dde1e28175277d27d62f4974093e32094ba648df8bd219ec95493608f2f1e5c1d748d5874621cc90e8cd30b16170436485c51a820ec45bb9791186920963638ae11b5e487466985e90cf61be4a8098011a8235cc9559717186918fe2f8863e8d831a042ca96ee8d77235435d86c128ad1aee94786bb11a91b1e3ae87868747487466983a31b825f8c1d18dc111a24ee21d1cd91243a334c3c08dc307460fbc5bb83ed186a) (q (ReplayFast.packedGroup 6 0x589c12f879d0fbe1ed4b7781cf1ead5bbe06384ef041556d61fc85f528563ba409b8f01295e1f9c3df8f3f06a62a84153951301263a7c08b819d02520554acfc4051d895216a5787e7026e3c0451387bf0096541c77484051d8a0554a42803b01224a7c08995af1e7e0d4c0d48128a90b04dc78094af0fce289ca838ee91c0e5214ac3c3f91e7d541e0258281295e4c642fa803d2ad608eca15835f06920a9c7038f3f03662a94ad3814d1d3e033c73d5485855e2a82513cf690bea03ec07780f51e2a38b470395af285656d479f8ee9054e2a8209bc1e11ed209dc957813701f603bc78a82fb1c5907862299484826f04dc1b88e7b029a3d5cb44803525c21f3cac481cb08123b1209bc277255e0b847ab83711cf617d409b87cf0f6e541c78a82fb1c5a0784be780cb1c0e1314266942b1ece3ba4513826b1ee1541e2f8826704de3ba47b895a90c7152be3e59587026f0dc409b474b9cf617c42f98453290a52bc1428f7108b63d9c226844f09b214ec71681e3113d0a16142874b2a0d52be22986dd0dd61b8c2f886d51eda1164aac959ea90b17c47b48463295e52147b656e78be21ac4b738f70ab0f3c043f896ef1ee20994b7f82450436561c77456ff9eae0b9c2038f14addf17c4b73c7470c7104de73d814d022a04dcb4cc53b0be217cc2a085491eda338c7b35691808e09943cc5689808e011478083711cf5597e2058ec4acbb18747b84edf88a63b7c22d96238d323d9aad1c6eb0daa0b0cad156218e56496231fc4530c7e52baadac0912a2556be04880b8ab570b0c3048f3f054e06b4055559fa70a3d9a712c0eb01ee3892ab9c61d0c362f72aafc1c91c3155460e081c31c2d553e35a92992dc5373e33a867b1b9d4f5eb7f93d7148d54ee0d38df6aa4f54946518c51079a2a0aa92d52507a60f14676552596020f1c54a55239cea3a243018e7ca9d3186cb38543b9b62186c6df53e1a6663dca989d3131d914e6e262927088cf4e6c23384651ef94e6ea1d8f8aa6bf17ccaa853339f0e180c78253139d6e180c76d4edf88c2119c7b64ddd9ece17dc77540cd819a3b6a667c183030a4a7a621d3ff2eca534a465c8cb034e0654720463f850618fa304c5f50c11300675c82a91d79286e2f882852cbd2866a858428942f37d475c82ab1d6524de11d835f05b5244e13c825a91974d7c722482f895210a239bcf790bc23dca34cc5f10be6154c22740d39dbe17dc78040cdaabe3aca062c5f1019a031406987370f0a18aeb488dd481a718ac34c80d306921b74375954e8d3318ac36e86eb06f218ac6ee95230be218e498986e90daa09e43a292e50a69034e31586dd0dd61a6441788cb050610041bc80d32e71232e3158ddd2a4617c431c80c50dba1bac1bc8279255e1e143a2863d1b8a11e4abf856b8ad60862417c5f10c7203143c28ca28d3318ac98986dd0dd61a6441783e51506232c1ff953a919717d441783d70d320f9411f8ef91752033432f86691e4e0c3c1558c011c265784183482f8d320314066865f0cd2328c1f18bf708023c9c1878c4306060c1c92f95e11df20aac70946998c56031436e86eb0be217d436a869919460d8c417823729d218acad5482f8c561bac36e882e8d333d5433492230c561b7437583d70d3220beb9c83788d330f5c62897b7150518ae06280cd0be20e5c1c7956b0c721cdc77c862b19460f5c5d483fd1eaa0aa42038f268c570ff42f883970c72033439b838f2ad650a47aa438d86a2528a101c7150c0d03169cd95250d8e18ac34c80c50e8a3ccc30c86eb0daa232c73088f319160d4477a40c58c561b1c3a280cd0d325494315954b1bba548c30c86c70e564c4c9cd86750be23ccc06282191da2056c1c68af5122e244c523868f0406333c35986b509f64cca1c6c2191da21be433a85f10b3e07fc9db8b89119e1a3c9a78879253617ec136838c818b1bac2f881bf25de05047af8279255e18f4170807508f20fdc94f8f7d105e021406a84fd0f6e031471b438d8be20864768820503fe081c1c689371712206434796230d651a66a92862b2a963774a9186c72736033433a85f11b962bbc9f0868f1b62167c3b288cf11261a645c1821903fe1d14768462baa4a1b74375837b019a549436395272ae61b5493b939b0cea197c33385f10c56372c9f08db10d1e167c3b288cf11a2224c3ca8699170607fc2f284ed09e616cc6a484e10aa635f234cc5f11b96282c989865f0dd64a2497781411afa090c94f87150d32182c6a4842b186918ae06695250d8e549cab986d524ee1cac989939b0be2186c315862d142e286c6dc8a190b3e4edc46887952b3e2e240a0929f2b5e081410392751c9e064c0d38e95012637f2ad7c65f0cce17c42f284ed09e6354406b84e6ab3f197c33385f103fe179427684f30b6635441fa8d7eaae717c457a861b15dd549e36a86dd0dd6549c57788cb1506553e57b836b06f1549e98986dd0dd6549ca9dcedb06f639ac2fa85f30326069c7578e130126046c01d8030aa4f1b5493b93130dba19a437584030816488c7aa837907aa0f34b738bb8aa4b1d74a36539b8eba4e6ca36c3970f0d51aebd385faa7374e6c2b286c726261b7437586d524ee548c6ee954f25c94fbe3958786a7c319a41e083cd2446336a9cdc5652b3d333e4528793114e20cc37486d50df24edc2fd858d199d) (ReplayFast.packedGroup 6 0x15642fd85411a4a349c69189a70c3634a24d3c0110a4e1ba436e85f124e21564692935f0b1a17cc4d384752b4a34b4310c6f90c41269e7c385d71f15188633d946a8a83188429f85411cf918867bb85491d0517ee0b09608854b010c06080110dba197c33386e90be2391401a8e7b09ce3b3493880ef099e3b2415289a70b1a149c768957f0ab2056429f8d251a4e29ac6fa81b31d7a1dc4696867b0df24edc467934f0bf6186c310934294d717cc04984b3279e58524d3c5f124e2391473d8ecd1dae06d42e989a71be9289e0268a6a934f1b743748a27134e158c535c11b14d539ee2f9847126be10a476b84a9036a37d272bc169043138b62f8932a9c0f1d1431c4db38dd217cc36a84751431342e3b885a49a0707a410c4a278dba197c99888258efe031240cc4cf09a23dca40bc5f11b652056a2688150b26165c6854815a89a2b8c2c78aa68fcf1b7437593e68f9b12b4b30461f95ae166c54d456b8b3a167c68143ff9abe2af42cf8d6887171a6429740118022395a18dc0bf07ae1692119c5f10be6209209bcbc9015233ea011c0ff0431004609b8f2b02ae08cc008831b1e2a15ac703802307163b14abc80f703563dbcb2a8f690bb63d5c0e992df04210e2e18d81370dba1bac1ff93d107160de21ffcf570ad6381c011831b1e2a04dc79581570dba1bac0df837906f620241ff81ed102a3a7c71687b101da0bacadd456b826e08cc008831b03363a7c0d38ec52b420ffe36e86eb0716555c9e8438b8cbe19a495796d10dba1bacaa6856a863708cc008831b1c0e069c0d98ec507fe3cfa18dc40b04660044762957903525f3479f4233826e3cac13682691e2a568c7744011826e0044aa54023826e3cac2fa834906a20d3c7748f3f059a08fa008c0231ed204dc7958157006a1bac2f886d50f9a187c40c87c3102e289c71680430f321f9c18d8ee906ce0d440948011046629ec1c596212cb929ae2fa85f300765ff218dc0231ed2205c01a87cd026e3cac0ab8a271c5a010c3cc93190c3e1f0c026865f0cd217d42f9803d2b463c5418d83490252044c006811700623a7c0498e0701560a9cb3e925f1ee23c0418286b105d229aa18dc1372b463c540218f2b02ae00d42fa836b11e608fc7808f71054e0c6a513c0231ed2205c30f87c30f9a013409b8f2b02ae00d42fa8a271e2a39ec774803d019e3a7c08b812906920d3c1b588f3047e3cfc7808f71054e0b34b488e0726321d2a73dc61f0f86289c78a80231ed2205c3e6804d026e3cac0ab803506a257540948e9f000e0044067879900761f9c70382ab045d289e09b8f2b2b463ba4aea8e9f03de1a6c9cb481781f603e4b2f8f148c3f008c7b487eb0c3e03ec0778a271e2a38b4780880b84ea1f8617d92ae8c3f00d40118f690f9a04dc795815725c2011c7808007026e3cac30f836b1dd20d4447847cd88a6118c22b96231ed9187e1a494a28047187c74f8117026e3cac01183490f9a528a011c61f1d3e045c09b8f2b02ae008c09487c510361f341c3474b811203cc05540238c3e3a7c09b8f2b0f9a055c01a86dd0dd21bac37185f10bea17cc36a8351069e3ba479f803d2b4608f44798023047e0dac1668f1501023dc41538f011c0e03cc02395a70f521e74afc8edf1ece558c9c1461f826e3cac3a58ec50c3e0d3c2018f3e8c3f04dc37586d50fc2381c30f8ee906ce202c79f9561055e2922405c1370dd61b5430f83670fc21d2c76283ff1dd2381c33486571e2a0b641558a488c3f1d2c76287e11c0e202c09b8f2b0f9a055c01a85f10bea205c479823f06d63dc41538f01154a011c3cc8a7b0c3e29e240bc74b1d8a04dc36e86eb2aae04dc37586d52fe20d92405c0f308163c523f0c6e90daa1f823a5c1371e56055c3a580f701e203ac78a8e071c5a568c01d97cd0096033cace8e7b2d320734a2d47cd8be209741388f7108f218f23a5c1371e56055c3a587cc8fc3595429b474b826e3cac3ef87e110160fec774881706921d2a40bc1371e56568c78a826d02ae00d42f885f50be623cc11f836b047a3dc41538f01010257e418c8f6705d2113426c8e2c8e9704dc79583fb1dd2568c78a826d0fbe205c0ab838687f71f7c40b815728fd04de2f88137290a3c542048ec502aa0feca8387df0e96491c7b8550781ee1f3610481d31ead1d2ea428f1504de102476280f702aa5a2401a87cd0f3a3b7c3a554af84de57e2a42d4852b3e0fee1fd8137034e06ac70396551edd52161fd94af0f7e17d4a428e070076024ca1597cd1dd23cfc1a984051d8a05540948113022a4a7c0268e7aa90b52bc98c95ab290a38b404380ab054e1824ac38ee8a90b56aca4294af2a0e3ba42028ec502aa2a94ac3c2af2b0d56ae078959ea90b0d24ab58ee906a6561a1fdd4851d8a52bc98c8e9f07f6381c0cd95ab080a3c52ad5c0f32b56569a1fdce9f2dce101478a83fb2b6a045ca5787bf033a04a41a483532ad63ba21fdc167026e042401d94af0fce05640a68f6d1cf611dc92793111e0209f477483fb1e7e0aa455056e79d8a521674f94af03c31efc4324137a95e1f9c01a8f6903c204dc7808a27290a3c542048ec502aa3d5c130804705ce5b9c9b455b587f63cfaad5c5f5054e0aaca288ee8a90b567ca428e2d2b6a381c04394af0fce04dc7808a27008e07847b49319006a0554ad581a71dd2))))) (q (q (q (ReplayFast.packedGroup 6 0x55cc50142cd836e57841668ebc8c6711cc7668eb901f60d6476d8465007e17c453185770b0249240418ec904e601249898632988b3aec76d86dd0daa1594397874d14c52bc676d87e11d7602bc36e86d50a4e3b443a6872f2b46298e1ac8bdc8fc33b6c0578ecd0bea09f4ab5823b06920d7c722811f1da2056469287e111af12ccaff47e1806a3af415384650cd2195c6fa82db01ea06cc55296910fc23ada08fc04b007e199c32b85f308e6149c0b5842926b612fa057c04b007e1ba4238935f020602bc13e956b010605acbd140af8be22094764845b064237d401985f51d7602bc1538609047e497c75c83491d6e03cc7228e7b02ae04bc3df9690815f3aec13885f1104a3b2422d80490be611c42148495064237d472295a31cf6055c75c80f311ad003e72285f3085212546fa803f14c61f0c3d587eb016202bc079800f1d72047cbe58eba94c7391402586690cae17c4a3b96571cde3aec34c81652a6a493c9898a5691f30c842388e2d105e37d475c80f30be610a424a82851c8a3aec73d815701621ea43e0812f069223cca94482f8bea0a9cb3e8a16829712547668edb08ca17c407d850310b21f0409594770296055c73780831d761a6413b931315e120662fa85f30096024440c482589b249c240cc0310dd21bac0f681eb02491ee62f88c9719211ece40b83a2827303fc36e86e90be249242ae81ed0197058410c408b8022022c09c80ca863719ccb6341398be200442629271103204e400841d58dba1bac1c0413988e20434262850e820b13142da9722819717c4262927109a23b22045c1050022022c0658ec91d2617cc7648469085212541908df528ba079c76040cb802217cc065847126be04341908429092a04e47048e9728b904e62f98471085217c49389249092a0c84086935f01823a7c09c81bf03d25174aac85770c722bcc70940cb8182004432f86670be20c6c333865f0182139400880cb03aa0a9600884750be218f20eac0c10cbe19a414182791e2e3c0c18282e914c5032e060865f0cce20bc2728f7b0be20752045c1050182004432f86670be210ac4128c450196022c2728f8703ab2acc558861b1569022e04585f308e210a424a945d037e3b7a045c3210086384c22d840b1bf603b4137808b03aa05840868d0283ab0c846f78ded01930534be1408b81da11c4190803f1be2022c6f781d50f6a1f04630408b9be2022c13780ed08b6043402180c1009a4c440b0937d022637b441481571bfa493c13e8df91bee0ba410d80c9048e1fdc3dc40cb885611d406580e901da0a941908e2d1bf5032e2f984750852125421587b30f521ed4b1382a526be04341908e2d1bf623e40658e97837e3a7a47cc2e105d23ca46fc42a58be611d421480c10cbe199c15247b38be611d421484950856030432f86670f6606fca2e8ec5054b139470584b30a7223e4aee828304f20a9478d82e91e093186a3b8dec8f6710ac0608c611d2e1ecc04382a51dbf4d7c0868e9e8f6703042158e9718c217cc23a8429092a03243d99319015a0a94762c3210f8211d42f8863d272609fc6fe8df72cae37b274fc53904310a962f984750852197c333866909ca382c25988f90a72298c15295dc9d2f11d47164c6188ea38b463082e11e523bec1758efe98c30ba417784750be24cac7894c458be217cc7668471064210a46fa84950066021c07480ad0f521e943d880c905c231147948eb705d24cac75c4c458f82010c76d845b1c8a51dc7378c451d76055c138879c988b0dc475b82ef1d812e7e2b28532904b199c215865f018213b427281050dba197c5568aaf0b5620923f4c3cb0ecd0bc66228c6107962e7a164c6e90be61b541788428854b09e4182410580220a940828e8b0fd20b2476b819f1c893a4e060882f8cbe199c2f8831a85930c8476680ef008617cc29384b31da236cc722842924c6056476d8035033a01ec75e80bf054e0b341648eb924a20d6498a47e9919637d2082c2a5020a1fa4201882f033a066c700482f9bda068472947e99be239040d984031d2d054e2a281528a7305a469241398cce00fc36e86e90dd61b8c32b85f10be61b54028846924924df421484bf0a0e04e410c8143270504e60b48138820b0304008865f0cce17c419081050637139c9384105854a0412093c1271a6216646a141278b3e164c69c410580220c844178105008617cc18d8d2508e610a424a8e9f1d423a8c7208eab01de174c22b81b709fe3a5c42c885710ba1fa43d881272bd6079c74d4127806a0214007924501720a9c1668e931d1e099c29c812700c93a7e74f8e67033a100c7a84e9f83ba067c72e8e5901de174c22b92172c3d349636a86e90a650c6e008810509660c6a417c321105e3a8c2018f49033a3972417c5f1098a49c42668ea11cb206742018f42864317cc238882e854b0a9436e8321144e004432f86670182024cb0e84e7104a1dd469080108a833de42a48e848643030400886dd0cbe199c37486570be217cc36a8541064210a429984bf02d2043410c8d03037e1dfc0628d21098a13ac924853b1a4a3a7c6f681b90806394a74fc1b5036e100c7004d259cce3d847088e85113e021c07487cf0f6e4d2a690c0c50dba1ba42f892710ac634bc4d3cd212661150606080110cbe199c2f8935f09ce49c440c80110a4e17c493886e90dba) (ReplayFast.packedGroup 6 0x69c1094627832a584221dc035006637b221bc7b906e2556a001c00f02ba00449af803f0876218c46b84ff10b221743e0931f0ae6189c0018e59006a21940328ea10086556c0678e2e800720d4afc8003086e18744f448d780224d7c29f8f7290cf064c531486380224d7c007885f81ce0d94ac780912c2910ee0ae857110c6210442f80f901ee0d947b98f1b0876202c999485f8ae2219c40c95c31ee518ce0088d2526be003c2f885f324e211a492484c5085214ec24a84b31406563c0ae85711032217c7058e5d0066069c47f806482c7003c0ae80111a4a4d7c2f885f31f0e562c07c816324e211a492484c5085214ec24a881882c7003c0ae80111a4a4d7cac586331c2628447c380f908ce3dec02480330f3a1f7c10581bf0f321efc0f0879f1cd614ec057949702c6044c0a446339ef6012400780111a4a4d7c7c380f92b1605742338e6b006a235a0f0c0111a4a4d7c233800f0be618cc5098a0503c23e2c7c38e132b1603e42598e6b085200d42348f7b0092235e3cf8799015e1efc51388651d5d07860088d2514262814007863326be119c2f981e11e663cbc6fe8e4f0bc603e42598035085211a479680490f3e1e642a287bf1cee21945138e9483c30044692935f11f2284c50286dd0daa1d34007863308ce0784021894d1436178c70588d71c650786692801126be003c5788f7d1cc2383407c8a6b14321e640f095b295e33494008935f001e07f439783a30bc655ec70584b314d657fcabb95b306ca298e08b882891f31b7436a874d0be200d4730872f11f125360088d251426281436e86d50e9a010c4a68a1b9c1a235c71b4a199a4a003c008879900ca1efc42f965b1cc238344328a6b1d4d284e509826f04e209ac78595a31dc5284e79c826d04d23c9cad18ef8940b280c00780f1002234949af8467140a2844af68e6a9423003c0d38e6a940b003c5028a11034e393a508ca030dba1b543a6958c940b280c36e86d50e9a28144a68e60940b280c00786dd0daa1d340d3958c9407003c0088d2526be55f24a6c72f074523e65099573140923962f8953891c7073c7af48cb8cbe19a42f885f504ee096c927810f274d0b360e182cc905f20bc75581931ccd20be0cc81ab1c8118be7c181ab1cb9189e020862f0c3a189c47180648c5f01042f889ff11ca18bc03248138dfa204a40cc46309fe4c242b847e78386587a3f0c0f701e237ea3dcc049008e3c0a3a3c49b2c4d18ce0ae815b1e6514e612e92af26710d9607c95b086b3385472c8e5d059b13349a242a5806a00dc724422f8cbe199c2709584815f3e2cadc8f7a811717c468b8d190c52343a007c00f011602bc29c80ff043207b43f340af801e022c05780110806102420586dd0a4e1b543a6803f0dd61b541b282a52b3a052c1178e6a854b19a432b85f5047a08fc9e8881905b508be7aa8f270cd2195c16b8ef92bc20aa470981b31491052e2f88c910f7255cc3148c94811702bc007808b0022052c2938e371c2a38f436e86eb0daa100c2048e2906ca389c3a6834f1935052e70a86eb0cae1b5471c84091c4e100c714877306ca06dc1a78a8114ee04e62c88a74815f004405784751c5a052c36e865f0cd21bac1838f2906f102be00884751c5a17cc214800f007e197c33386690cae012c07f80af0272149c0b484bf25ca206404882790606037209cc011001e02bc36e865f0cce0a949e881ed0efe04e42708d20815f004437485f10daa4d7c31c87450a65003e04580110dd21b5470e800f08ea38b40a580af26be23e4299414b8e8e286a057c0110116387400784750be218f475d8ecd1c8a055c2f984750852012c01f86670cae17d413c827f1d6e3acca9480af1da2149c25f80910062044c09695c10f8902be0238eb901f6391401a856508c636cc417930c801f02bc0a5800f1db64d7c37486eb0daa39142998e7b2f9654a41b39546801f11c4081832126be02bc75986e90daa285c72285331cf6003a0a5cedb1d9a1194722814b1bea03d411782cd02ae056475d97cb1da10b360578eb310163adc10d80471db609ac01b803f0f321efc16694671d150b364058eb70202012c2fa85f30132033c0188e6f0226529a117cecd029637d407a8e451db611940578eb304d600dc025803f0cd2195c75c8359142e0b644a6822f019e39bc0a69314845f37d44658a5882973914766804b007e17d42f980fd012200c4089822f02ae05340ac8ebb1cde3b4406784730a4e5f2c74584291dae3ae41ac87e10ba6052a117c04b0be617d401f80910062044c07e8e451d9a3b6c0578eb304d61ba436a82cd01f63ae44058eb7043618cc17081d5019e3a2c3f08a0302521ef43e187ef0fd6091c1178ec9054e11a434c950b2829280e20395288fc3067cb0a8ed683ab202c0ea46339016012c2f985f5007e024401880fd0dba1bacac280dd0702197c33385f102865bb2166d5ff1db602bc759826b006e3b3423282cd0f3a21643cc87bf009617cc2fa803f012200c40898e450be212542598ed71a4a20a409695292bc21d24be583d714c60d646e6859f0a050b3637485f30daa01240228ec91cde11a434c8a18815f3b6c025803f0cce195c2f885f50be602bc76684650fc23aec1388af11dae3914ad182c9006a055c75c8359097e03ec07e80910062044c6228ed10c661cac16688291422)) (q (ReplayFast.packedGroup 6 0x3c1ca958e8482a71754007410781e202be432940d0c4d022e00880030a4e003c2ea8e6680c3018400785db001e004419080610006149c2ea8f8280c3022cbe681070bea50ac0088321000611cc007803f0dd21bac03080f906ca39747778ea30096024440597cb10ca4a7c7828f2f0f8a04941a8816501060a0c3f68f8680c3022cbe680110642018c00185270592125400780af1cba39040a98e15038607843dd87b110ba1f6c105806109fe3a4c2668e5883c3003c0e180110be21f9ca1f939b1cb1054e2fa942b0022000c0578e490642397404597cd054a018c29382c9092a11cc007803f0dd21bac025809110165f2c94f8e4b1c9e0494023825f02b61a6472c8457293d02be083801100c6000c007803f015e012c04897cb253e044cadf81bf0d360372057c08b2f9a041c2fa942b00220c84031800308e6003c01f80af2606054c0f0822b1cda17d4a1580110006041c01f84732606022cbe6956506423a8c37586d506ce197c33385f102ca1a6404184e5050609d47488ea11d5e1334aca422b822e070cadf41e1801e0554008800308e6389c70c8e331c42385c13486991c5e012422b886682a7003c0988152815f003c0aa804d00a208ac0578153822a56fcaa8955e815f00440018527059212540078e7d1c2e39b422b82cc8117041c2fa942b00220c84031800308e6003c01f865f0cce1bac36a83690116054cbe5930306ca013402884e503c208ac0578e7d1c2e39cc73c84cd06a625d2057c00f02aa02bca3b422b801e0d9400880030a4e3e0c7198e7f03924e720f0c6670cbe0144272804f00820134007836502aa004400186d50dd60da429385f10e6e07847778f491c6639fc1a981c928b625fc219897483c300440018527001e178422b8ef71d0a3c1c12f80c882a7003c0a985db001e022c0aa85f528560044ace8063025e1f1440d83211e5e573477741538022022c031800f02aa17d4a15959d025e1f1440d832102a6016c07c83871e5d054e0458063001e05542fa942b2b3a04bc057c7bf2c01022e00880030bea50ac15281070642018c2938473001e00fc7338e5d0bc203e4045804d02ca1a6498180831cb2393c12e804908ae056c99b408b9c7e552c007814f0022000c1908e5d0a4e399c2f0810700c60b2424a8473007e5f2c9818e1500a2072472c845706b1018e00880030a4e003ca9f80132f9a018c73381b11ca5018e00880030a4e003c0d581a91ea1004e00880030a4e20bc00740038022000c23a85f127265684008800308ea17c413c863c8007003c2fa81e10006018c7c5801304de09ac790942b087602ba031c00304ba07840088d2526be119c007865f0cd2195c2f885f50be6018c135808b096610a4234822b04b60dc40a9956b047650ac1af968482a739247778ee71ce63bac2f181150396054a115c5f52b0250ac99c408b8006018c13281e1002234949af800f04563c142f1808a8457003c001806304d6078412e826f086e10ec02d8371045510eeac182c32a76392221bc6690cae17d477089372ad508ae2f885f504b60b84007880b015e39246fb8ee71ce638840e597cf245a5622057d5a915e5022e045805f00b609742fa8e4b1bf24ce473a81a72ad608ec1a482a7154a1f7410581cb1dfd022e02f805b04ba17d41b88e4b1bf24ce4ab5823b06920a9c0d380ae80c7000c02f805b04ba07840088d2526be003c2fa958b1cd6022cab5823b06920d7c1538f550352018c70980af954a5802031ce6b001e34940f0800300224d7cac5808b2ad60d7c7aa81a90bea17cc259942b08525604234806306e202ba045c05b001e004499c85391df20b8413383711eca3c9c74481cb1016562471e87cf2a3a1edc75797cf14d6384a009cf8b04d63bd2001c0031cc2003c41581e1002610dc0088d2526be3df407c846710ce3a9c0458a6b1c19022e001800f002234949af8467105639847be80f903c2004c21b88671d4e00d47c58f772bf21f7c501803f034e526c1058e83009a033c4718e368027280c00780111a4a4d7c0018f7d01f2119c2f885f324e211a42628429092a12cc4158e6109fe383421d81a710b223fc3ce4003802234949af800f10be003c00185e303c20044692935f08ce18cc21b815d0be6022c01a879900ca4c643df884b045610a403d88d710ce56cc00994631c15004e7b994972936004c73f843906e24f82115c0111a4a4d7c00785e3092a12cc70581a702c708ac056408b801e000c0088d2526be55ea001c1e1002234949af84670c6610dc0b1800f02ba000c24a808b0a0210ec3cf85430a7e39622a1c43702ba10ec985879f2ad2069c29f8e088a033494008935f08ce078431985f30006125404587b9085201fc03d843702c6003c0ae83830cbe199c53595ff0176139401280850a0200d4433879d0f3e3a8470c87b50a761514af58e6d037e0522280c15d1cb2390470a84cd0fce1ed43dd931f0f3a21742b88573006e26a428085430e5a53223dcc437001e0574008935f11ae397401a879e811700449af800f06ca57fcac74003802234949af800f10be3494008935f08ce058c3198003011639649af84cb1cb9022e692801126be119c0f081630c6610dc007815d006a01943ce885d0fbe1ee441a84b30f3e4c2c46b872b0a06188c045483580224d7c70585030d62101c6fd47b9801e) (ReplayFast.packedGroup 6 0x34405805900b6039c77b8f071d56086c0e0801101c20b843fa8132802304c402c805d0006131426c85411ef204d420787cf108a10d2006c0f70fc2389407c800d1e35003e001841b0dd21b5429b400d8006106c37486d52b3614da001c011001e003400187e106420182001c00f0082055400880030a4e017c009953f0412022c00880030a4e003c16484950082004c70881071d5600fc0318e85009a033c0e88e3880c70734007401380220c84009800f0006149c031808b82a6004a02fc013001e010400880030a4e1f7402f953f03560c84031c5db1f05017e00880030082003c3df88650026149c164849500be51dc03183210116289c73f85e11d09022e00980110006149c0078ea30bc23aaa031c0130022000c293800f0baa3842009c00f0082055401a800d0022000c29382c9092a004c19087e12a7e018c04580ad0fba1f7c02f8dfb295e3822056c00f0022000c2938013064254fc00687e100820554109408b80c6004400185f1249215dc3d94063801e0044001852700260c84a9f800d0fc201040aa808b00c6580400780110006149ca9f800d0fc201040aa82c9092a1efc02f812f1bfa0d241a888f31bed018e00780110006149c00983212a7e00343f0804102aa0b2424a80628117003c00880030a4e004c190953f001a1f8402081550592125414280639c26580402fd3190f7e058a009c00d0022000c29382c90cce195c25f8061011602bc0098f871e4e02b41368f38802702bc006805f002609c41378f0a80bf00442f8846508b6018c7b987df00a2017c93840138026018402095ed001d004e04580610cae004400185270592199c25f800f0082055401a800d092a004c31781ab144e119479193271d0a09bc2818045260d02be32b808b00c2004400185270592199c25f80af0162047c3d980ad808200440018527001e3e3405681ab0092115c060411f801a000c008865f0cd217c42fa825d2b02047c183825a8183003c020815510ce03247578a271d1102b602080110006149c239800f1f1a3dec34c80ac816302bc001808b0022149c007862f15e63e1a057c7490005022e00185f11c0d018e030800f0082055400880030a4e18bc1094061801a003c07c80f71e35017e3e086570022000c29382c90cce12fc007804102aa11cc01f865f0be2492434c853b09ce024494f8113025655c4007804102aa51ea020c011000617c402092490aee18e400880030be201049248577001e149c73385d50746205c7354041801e004400186570a4e0b243338e59008212fc02f8013144e38fc0a78093092a003472680f71cba115c73385e100c2140c42e87e310b6203410881bf0392385407e80dd2bc20b84153831c80bf0044001852705921254007800d1c9a03dc72c80411cba115c73385e100c2140c42e87e310b6203432b8667097e0834109805f029e0c7c71f82e1144e39040e1822f1c29018600680031c9a17c43588e071cd50106007800d0022000c72680f70a4e0b2424a85f5064254fc6f680411cd60a14727815b0116084c3ee931901620a9c155967d1c9101060088003064237b4019800f0a4e54fc024800d1c9a03dc164849508e600fc32f86690be209bc22d80611c9e05ac46580411c96040c30183051c2a589c17487a90f4a30c43ce87b104025f3a030c45b001a00440018e4d04de0c846f68033001e149ca9f804901ee399c0ad85d5266d01060068011000639341908ded001e149ca9f8473007e19a432b85f102d6493c72586030082385402593052a6a09f472482ab14ad0106008800308e605ac01f924f1c96180c6f6800f0a4e54fc0068e4d0592125432f86690be20304b1382e9060a1ea44b387f30106091c13e821b1c91003600880030a4e0b24239803f0cce195c03084bf021e38b40068e6b00c63964020827104ca393cb028e4a80c701840088003001a37b432b85270592199c25f8063092a003c2f89271104a07842628e1503925172020c00f001a004400180411c9e056c0308ded01e200cc2398e2d1cd602bc031804908b64cda020c00f00c20044001800d1bda03c401984730cae149c1648667097e38b4735810f00c6125401f97cb26063854026804100a2589c71f8e590f52053ca41400d815e004400184730cae149c164866700c212fc716800f0dd617c436a800d01e203ac7098deb104a202cbe58e091bf2568c1b38dfd0c0637dc1a88c82801b018c006800f02aa02bc0c041e1815e004400184731c5a17c492486990aee1ecc744400d815e018c472800d0022000c2398527059201847168063092a003c01f8e13020e589c7578e3d0096033c056d60f1d110036008800308e6149c16480611c5a018c24a800f1cce38447c6820b02aa03c47bc804908b60784b1380ad293238e400682a7101620a4304933883c30044001852700c2003c70880f11cce05540578063030102be03080110006149c1648495001e022c0a98e1101e2082c7bc81e1015e3aaa105c0110006149c0308e110cae0b2433384bf00c6125423985f124e2209434c84c51c723a140f1945c83c3003c00880030a4e01840a98e1101e211cc1648e2d1f1a022c0aa803500c6125422d81e11c72589c3d493190f8257e4b48947704e23c1c74283711e6d078600880030a4e11cc0308e2d02a63e34708808b001e00fc025880b019e))) (q (q (ReplayFast.packedGroup 6 0x16b44fc4055ad7a278c49385cb0b9a26ec4d1808b0162249c1f78055017202b44bc40b9866e0e3caaa40ad928a48bc4ec882729a501561f3805481175af44f1922f13b21a5c388892713be02e44ee86f3015a26241f7808d256a25e446d83370116555205cc03f2b9102c64c480ad83124baa046c3ef06620f1cbc3408b90d24e444eb40578e0e0cdcb99405585261a24ad64053ad7a012c028805500a626e402b923e80a75af402a804f00960134029808b1269015e027804b0cde198c1854055809e012c02680551b42015c045c30106ee10140fc405780ae24942e3892280af172c2e689a080ab0144027804b0d5651a418540538b86279a005c1012e79002613c846f0c1e18f2003c46928c90016029800b0012001c002805506a606cc02b94e680c70204220825a80bf038401480270136027493096f10899017698d8208802b2a2c00a8a9500b716ac54440598b222a22020c351218500565448a8f15161bc437f8703151a2a44549867b0c521644a8493b7150e233c43c97b12c1a2a12009c4d1099e480a008c77f0f0d003602e80f101d60034008958f1bd6004c4058e131bf201047048603002a37bc00180411c12103c6f681cd0a9213a444f401581e20044006958f0026384c0758deb101637e40208e090c06016402580cf0029016600185f1007a27f42fb8df6802b03c40088df1001a03ac6f5880b1bf2563c0098e1300823824301804b000617c402c82c31bee17dc00a89fd253e38140e2814116f9005600880f1001a03ac6f5880b1bf237dc10d80032b1e004c7098ded022e064c0208e090c06103c02a805d0072021470281c5002a1e3c42587d72bce10e42dd817c80b337c46f68193101637e40098e130cd21bac70083bd00b238142f883a5038a226c519860301ae022c7044059901637e40098e13009617c470283a5038a23d444d8a33253e180c0a182331c11004600680f900b2000c2f885f5007650ac00883652b5e3bbc025809110163d2494f8f050226017c2fb8f8700b602b4751808d00c639747ad87c506a6071440d88b72ba63cbc3e9957c815b17d4a158eef1cba2a841539658811b004400681d506c9016e07c80110bea0034a158eef06ca202c782821b009600ec048929f022656bc02c805b01ce1f943f587c300c6527473f4063811a3d2202fc0f90bea0034a1580111dde0d944058f050436012c01d8091253e044cad78f4900b2017c3f287eb0f86018c73f808d944e564c72e83530251018e02c805b01ce527202fc21b00b608c41539512802317d4006942b01d6000c36e86d50026004471e8e210bee018c71780ad00be38dc0588e2b0172289c1b88e190e9a389c04681c50e5e351c5bf8433028e35ea05cce371c5e000c70b883b1c2902c6075801100be018c7178003001a004c71e85f5285638842fb8e230c06101c046ce371c7a1b742f886d50e9a389c3978dc680bf03ac00880631c5e000c00680131c7a17d4a158e210bee00ec07385f108ee02c40468e230c0627fc02f40b188ee000c075801100c638bc207800d002638f42fa942b1c4217dc01d805d01ce01340b2808304ea388c30180b1107a107a058c21b00b60922056c00301d600440318e2f081e00340098e3d0bea50ac71085f70076017407384c5015a0134057847702ca020c20f8275106e388c42095e6815f565c00140ad898a03ac7178003001a004c71e85f70dba1ba470b80ad08ee38dc2af85451ada081c56040ad81d6385c001840f001a004c71e85f700ba02b471b8545086a210c41c841e815b03ac001800d00b6039c0468e232bce180c42487f728710236027805e80c70034073823308d6523c028800308361ba436a838b00761b74374855d00bf4c0caa5404189b2022a008c0110daa5954001841b0dd214da008c04b0076024494f800d1016004c2fa942b00aa039c375801100be4bb407082e105f2018c04581410226000c2f88e6d1ce639d473e95230436103c123889b00821fc2045c5f10be65242031c00d0122039c02f80e105c2012c01d929f0226202c00985f52856016402d8f091d5e3be4735819300c604a43de87ef2c49017e025803b01224a7c089800d1016004c2fa942b00aa016402e805b000600e436e865f0bce131426c805f1ef63c247578ef91bd2103c0e3821b1cd61dfc7b28193018a1ddc3bc806302521ef43e188410faa1e243f58435011e023492195cb0a8e16f444385f902fe0e9c36740639cd617d4a158ef906a62bdc1fc8f5480bf17d4006942b098a136403181c700bd018e40580030dba197c33486eb0be23a447478ea12bce086c30188490efe4b0c74d889b0fee03141f6824680bf17d4006942b0122131426c86dd1016016c07380030836197c3bf805f018a0374170806101a63774af38603049501865b285ab16e1017e048804b00764a7c0fe814103e9010600180390be2086c2fb878b02f6365a009c4791c5900460e6800d0122012c01d929f0bea50ac08995990022039c00980e1098a13640898059026601743e787c9108a1f6c02081990baa0832020c00312723a82009c5f5001a50ac048804b00764a7c405805b05c201043e880130fee3a44b128e8e8083044c02c81328027003417080910172202c2fa942b00b61f4441887f70082004c77396251dfd010677e96251dc9004e1d283f28023) (ReplayFast.packedGroup 6 0x21e435b830d061e254c18fc68b063d0e2e1879452863b1becbbf426b815a014ca80896f063a26441478057145a0bcc1e38331144619d448a826b29690c7605695011446015c516867505e61bec029896f0d2a0be44fc838b12a60c744ce935909ee590a1c5c057015a28b4029896f1006282a17cc0ad00a625bc186830f12a600ec01e82f886cb19d4b9f435986a244f2179c97b05e624741ac85b712e50d66179891d015a26144bd960d0b6625da179c0ad130a5404056898500a6006c00e807300ea25cc1798977107e096c226928285e716bc4bd42cd8a2a162a161c72326a509ae463923d075e05d44f1422f834e064c7de42018ce6530a0f0c1e10401083e19f8380838b18a4a8640578f021e1402b87710ed6071202bc0ad14161e1451586f5144618a4339805312de1a5403980750c86015c4c2820f12a60d6418684070d6a229c41985fd008301048ec83532171083e029806f007a01cc153830f045a0cb48c44013802641a42659066841b1c1ca6b41e18c52187450741d58ea6194a060c67f019d02b610680c10f0a02b405c898307ce1a24ad68297131e07541e2890a83ab075410680c10f0a02b41f386892b5a0a5c4c783ed140e2f74339866505125b0418680b913061a7416488a10e121c4441182f314290306056820d03c20754060820d015a0c3c3c28bdc8183083405c80ad01821e144c140c1815a083406081e18f0a253a060c20d015a0304037805300e60cb401e822d0f0a0784117918283c3083401e878500763f7484d83c107ba100c16681a7227903063c28a06815b083410783dd015a1a2416140ad815a083410783dd00e601d439586430e1602e40ea869d00a601bc01e832d04d603044a4897d03c2460c1e7890283c3083c10681d50d3a02e4385807300ea1cac32183dd015a01bc029832d04d60304910866912fa25241b291bf2ffe27ac0f085a7138d0d9601d82af06a63e9a060c03b007a1bd433986292312537c7f891bf069a0302135c06f00a601cc19680b903aa00f45008981129608b4135918507e224c2056c20d041e0f7403980750e56190c05c81d5007600f401f830d06b202b45008981129608b4135893107e247841568fe0815b08341868359041e0f7403980750e56190c05c81d500a60c3c4a4893d06ca0fc448d86d701590d9631486f50e1600f401f966d23c20d348ce420f80e601d4106872b0c861c2c05c81d5007a0d94107830d061e0d644a4893f127a1bd431483ed0592512c1a68387869e42921b2c70b03aa26344c082c9078a241a107c20d0e1602e40ea820f07ce0d944c5897d05920f14481436580e601d439586430e16075434e86f50ce618a4a5e86b529be0fb44538971106601042fe420f83aa014c0378073065a083c4a497e9127d083e03980750e56190c0ea8365131625f41f6820e86cb00f431494bd23120fb4116897086bf0d4c1a88ff2859b075447a976d12150b26198945883ab075402982cd12da0f9402b81d580a625a40298955059a25b44b1875100e201bc03980750d2219cc0ea822d12761a24aa982c907ce014c037807500e601c4aa9868912be258c2f494e52b5a256414482970ca6255a164c05307820f14ad6829712ad075616482cd00a625b4037803b007a00fc03a81d5078253944ac835f1f4a427c24c851121410d7e029895f12c61bf401f834f299225acae4895d0b4e25820eac2cd00a625b44b1806f007a01cc03a81d5065a1e141f3896b0c8618a48cc41d580a60b344b686910ea2075449d835987ce5b020eac053007600f40ea94e512b259ac47541d580a6257c4b186730bd201c4037807300ea0f744ab9553051a194c4ac878503a901061a6804086430f1c152431fade612f218ec03b007a0a5c1ed94c4854b0fb415242f987b60b52166c75d041b1dd401f820d2b921e1a164c053007e1c2c389896b2b922572161c2972b590a9614789f2850b0f2c35d426b93b64ee42de89c88497261ca7689408493051c1bb42478d221ad2118d3db267e17fa064c04501910836118820d138108c62d885bd13a508be1e7890a84371dc47e04213853a4bac19f922f04b21c9cb3388bc841b16ac4dd420b89ee53f2100c62313f907864ed862913ad0716038803f00ea07120eac071007e01d438185a3038b14c4a63853680a701c4037807300ea014a0e0c5e926410606116966a82ff42547eb819b222505f633a876482f707648104163a27e0d4c8ac41538dda14da09ac6d10dbe14da08fc6ed0a69044e84b96fb2229041e7d5908f032a41f2069c0db28d2599a060c2af127902c6379950880ab1bd4a714053abee0064029808300aa030406d80b101a65af44e689e30b4e27e2056c0ad1285039e06d86ab060e0c0433782591b8102c6029808300aa030407380db003a02c412c844f1b82138c2458510819f17a495687f926f102c606d801d2d7a599c18082890cde0a4c14e830d1b82546c38296530c324d340678107011602c44a14107a88a271a073c0550182036c02980832bee0064069c0d32475030602980830182014c04196bd136e27e42d489e2818303044e985b51345034e9dc818e819f26144bd85ab12f103062d585c1134902c64a980ad8b62251a045d3ff07865dca02ad6bd00a6020c00c95f700aa022c49a85ab1255022eb5e805301060064afb80550b8a)) (q (ReplayFast.packedGroup 6 0xde01980371fc63f9c2a28fb88fbf21a4974413383ae054409995c510111f7640a856b1b25004e00993048fb7004c66747d7802635023eac01324551f4600997f88f9f004ca0e47c18026337a3ddc01324211ee600993808f6f004cb8547b580264b6a3d9c01329dd1e9600996468f3b004c9204799802653023c7c01327651e2e00994308f13004c9bf432780260c9a3bcc01326491cde00993168e5f004c95b472d80264a92384c01325891b5e009924e8d3f004c9264031802600c2041c01301050e76009839c8d371d6c0c54699855a0aa47c94681855a0aa47f246538df24c02320c7592e69042e009810a8c670c24aed462f8d521a8412d4627802611dc97e413382a204ca301c7212fb10cce01b8332873305a41cc45f98e9e237a2f3c6f52fe9172e33f88128457064c115408b851a022a2c2c1611a0515ce34187e88ad7164c2b541058eea04122b8c5f51b21152637d8dba84bf097ca164543891651c226ec6ab09b9103e37997d28253053409442fb822e103a029c49300a500f6383803c80170bec0054005855e00122a0c7232c7514e628f977a8a17147c68445038d223742280c3432e1913a638393c489a71c1c9dd44cd8e0e53aa1b1c70706c50da63838368864b0c9412783008937055454c433386620cca23fc7552d6d11d6149968688cf198ca4644578dfa222222ac6f527ed113e37d966488771c2ca2544398072115221bc29325ed04a608a8128886b0f541e88a8288671c8c0a3818c85cb14642bb82e4883f013c025804d06ee101c18042cf859e0af4aeb440f833a56421b3c70706cd1016009921125710fee009927325a50e9e19b83a687f3131408297230b522dba1f9c5850346126c54d43bd902a2b321d3c72928090e669658582845703ac115435b82ae069c1fd926a86af0e64a2743558a321c6c9a8431f8e52156217cc07b00f21902179c37727e20dea176c0db0d564e62172c6ff0a650ac601a80331f4509ae387856929e9092e04c88c283c303ec3cf40c385d60ba48d840b9a0aa41341739062815b19e4145830f056101d61e1828d066208b437e867f119e2334463934f0ffe204491e85ff05625f9c15b835706b60ebc230826d0336055c531407380261b9c94a92d480e300a4016818e80df1a2c14c80b505b1015e383833d06d1014e14f80d9014500fe27b84f1196100f61ef923080770a7418140138172004a00ec6550cca0b7200dc0c307d64192009c06f00ea09ac038850f007e00ec009801b002e265a00dc01b00de01d413580710a1e1e0c00982f300ae014c01d803d007e1a4c00e8a2912d60e8c4cc86fb0cea13cc25d858d0ebe233c43c8a070d6e200c186831f129d00760388073003a20fc0f0407380ae19cc33a8a08803b006c00982f300ae00744cd89952f5a22943c992252c62092a00ec06f00ea09ac038850f007600fc00b401b80de01d413580710a1e004c01d803f1326005e261863a802701c413582f300ae014c00989b512b626bc37d86810d2a1e0c4d289b309ee4d6446788790d6618a44d5401380e220fc02980ad12d213c434982f300de01d413584950a16005c070801b003a00fc039825b089a259400982ed09a2014c056896909e21a4c02b896d0d020bcc37d806f00ea09ac24a850b002e038401e904720320b9482583530ece180ca7e42ed80ae014c4b686810df600ec01e9007219e468424e83530ece233c43c86b30bee258a056c0ad05da13c427789ec85db01bc029807305da0cb403a826b092a142c00b80e100760d5418783a705560be47ce43558d0a0a2c037805300e60bb4196869f08fe01d413584950a160bcc02b803d1e3a42b48c38f1906aa0d4c44c96b1114a233c35b8761143d02b61768057129602b44a842f980763fb4175900285db0bb4267806f00ea09ac24a850b00e2005c02980e10076007401f883f089a004c24c84cb1f350bb617c82f300de01d413584950a16005c02980e1074e0bb480c835306a2417c1fe905885db0be41d38057143e1a0417986fb0e9e01bc03a826b092a142c1de82eb05da0fccbab88c713e2276a1f9c2f31cb63c641a984011e8d0ef602b8a1f0d0201bc03a826b092a142c17993f9131a241c1e983db23c50e9e02b8a1f05e61bec3a7869f00de01d413584950a16005c02980e1007600f401f8eed233e411c7f2849d26ae233cb7b82ed23350be6037807504d61254285801700a6038401e84f1015a0be47768ef1208e466c33b82eb05da4b64bab88a285f3005c037805304d60384179803b007a0be480c83a705aa42f4203834d21690e9e20090c505d642b217cc2f306a60d4417c91d500763fd402b8403121e069c8ad42f9807600f41fe840705a902b6278867700de01d413584950a160bcc01e803f0e9e1bec05687610ebe0be424e919f06a6432a17cc03b007a3ebc1a98fe485cb00ec01f9069093a3e72056c4f10cee1a7c23f806f00ea09ac24a850b00e2005c02980e1003601cc46788c710aa21e435b86b30c3202b42698e3108565d5c30982e304b6412a056c4f10cee0bac1728f592ead01c613582f300ae02b4029807100de01cc03a896f145a288c4db86950e9e1bec33a89f90a1e13cc1d3899d08fe4d6446788790d6e0be44c8828f13ea28321d3c057015a28b433a805312de1a5401d803d007e12ec2c6977f119e) (q (ReplayFast.packedGroup 6 0x170455547cf8f9e3f4c8b081b321211f3e40981a90f9d13c661984f11821212e27b84ef1569212656f8a9d09e22aba422c80707865e72421c2af108317dc403483d89e629c241dc07b01020cb20c6c71b031920de01f8cab19a100fe01f8ca909e6329241ad19505563fea34cc699208a0aac7cb482587922092418c8310b7216cc2d68d6a906320c45b785a716c120c62d885ab16ad20be0458d0683771f640dd482baa5e16e42da85b11689209e6978826820b04142d585b9168d0066afb8019031d209e4d3932d1b2906ee054868503752096146868503a9205e1e282c8901f464c8e983512175201e403880f17d5204e46a90ba8feb520492f87f490230cec11d480f901e2f42403cbd90f022fa43c18be70de6201cb9d88cf10f24f945f28811179658345e097ad0c4620fc5f148118b4e2f42403c781100e2fa2407c5ab17b10eb614783ed0759201e2cf8a548feb0cdc1c883668fdb186c9ff453d8e1e224443493f30c0a14f439844e9879e2ee20e2c3dd038a0e3c27447338b4e2f320e2c781038a31fc06297ff19160ee62d38c70868f0d1c0c183b886c71bd441988690bfa1ccc114838306c51f9e5f98c4117791f3e84881ad1f591ae633b84f70d7107163c281c48847108c2bf8534838b53b40e2467d8d120a5c1ee94e5299a48da0e2c78107ba19f40e28d9b1b4e2b641e787cf1b4907163c080c5038a5ffc6d887dd8b4e35f23a5c88b093d07163ee85a307ba486433e8781038a19f4116834924420a8411f83dd243219f43c094f12cd61d2a33ec7dd0f022fac2f48bd70b1a0f74910941124320a240b78b990fda168c5de867d09021f9c34a8bf28fdb031428a97ff17991f9e3a9927e8fbb0f74910865d241d1f3e314950d26c51d2e52f8aef15f62bfc536867f2d1d07165548d151a3a347c60683cf0389190e89288dc84271a9414e825925d6084cb4080990615185603f93c68bdf19dc27b97aa8b430cc40e045618b6216f46c9417984b205e2281c33118e51376bcd8532863315dc1d14001855203b413382eb063200044034281850209f416a438d822e0e321dec8151a0212541de85a10fb90a0e388828325922d9c38885ab16e50a0e38987111ac616ac6b741798d4650f422280db06160a7c14d87bb00620504a044089811220fc04485a90b5a169c39187830fda57643c08d4d1a4e352c5a68d4f28be19d496485910de61d7c62e889b118e0cc41e3828f247a0ebc0ba8ab2811316a42d685ab0b4e13740448d7f143a2e246a8814702f20a0c1c983950ac2020a141c2e12592226c1478dcb28be326419881470e52287494482f306ee1bb413a856308861eec06b81fb02de027c0498af50b260f141d7882325f61ffc46986531bbe48cc5f89379061e37620bcc0d1042e07e2067c2732dd5022626e80890b5616a469785ad16aa1c9c6ab92c9196e05e4a2f828f019e33dc28182830cea19e46ae8bc50bdb0f9ca72450398c60f1455d4283a59232dca2f8c63066203141d792fb11a652d46ae828308065392141c757028e4b24bfb87cf03e905e60ba8aba819f0b84281945f18c64b2465b828f0ea6120433b8179178a0c3c1e180cf1a9105e624a85090cee13dc240858f0ea605e41f387851ab60a0c43885ed1132229435986291a9117b63648f59101e3d1a141c9f51a9105e624a85090cee13dc2c78d5d296a233c3f385a51f01022639384dd0b5616b42d386a309262d843218441088a361434a828319fe163c27b86770fea2f34a768cc1051e02246c481790c2a5d8430c8c710d664a64a5a4179a9da330439386a32dea202c3bc8cff04ae094c04180d1042e07e40a083710062103405983c1159616940ea8ed51c1e069c73240898b4e16ac5e694ed19821c9c35196f50b5a2d84222880b08821de467f867709ee12042c789cb139e0f9c3c28d871022022445286b30c524c3a044c4810b1e1d4c436884f11325ef436485ed0bde162cbc680890e9605e4b8048118ea61adc452886d11321b247888f0d101f0e942c547f589261a54187867709ee169c2d586b7114a213c3fa97bc850713742d584930b4e16b46c28b610c86111422086a30a861c9cb7a880b01060e4c12986152ec20de430c828304fe31c43dd833f00de35f46608bcd101b0c3c045480b980a143406b87ba90135fdc3dd47f581522b2a3f8d1d10ee246fa3e7c7032d9d190eb8286a3287a09e461a87272dea190c245854309c211e4041813b180a08543dd833f00e207d2321c2e10926361434a86432e0a1a8ca1e82790c32203c39396f519fe163c27b86770f9e1fc433594d10e5d1fc6270847929611f3e6c286f10e0653ec6c446438d4630d440787272dea1c22249c7270d465bd495884492806095c13c82c70f12124c9d684eb08f2040c04193670c850b1ea0192b104f2095c22487270d465bd43e78559058e05140b2872f002613aa26ec5a90b5a16ac2d387f10e4e1fcc35196f509ba308c58f92b10892051c12b8c350f12158a26ec7270d465bd4382920d04b248bc2228b6101ce036cb3384dd09ce0a7c3ce87bb18091fce2d485ad0b5634bc5aa89b9183203560a3920d04b21a94a0484470f760354baf47f1987e35fc50e8b89021635423f6d6410c751fae10b821501051fa6187969e8fcf1d4cbe047e58e1210623f1d4f70f1e488a3f0c093030d) (ReplayFast.packedGroup 6 0x55c3d441518e8e1194022815104e20efa094c035206e40f4810904302ae0114094827108ca4f024a3c5d50bb6472a471c93b11c525163118daa928325043148cf084130554936820891d723ac8e491ce91d7178c2ef91ca8457455c85890570456448a45bc47b0b05219633a86f32a9d21769b086f92885210685a8ff520b2021c87a48398d4a5bd2278cc0709e23022234c05108d2020a40dd0d52416583c87f47cb81ee03ec8bd414f81ee41d485290cd21a2053c13384388f8b010c81247bf8556210232cd3a50896105e20b853681574f7c0704087810e02aa22ec39b0f0d10862fa86eb04760d9a1c4d61b029109de17382eb202505362ea90d282670424288412fa91e551423b853482330464099412d82ae528409740638eae1d6c335875900c609dc767894b0ba63b642d28527092a391c763845d071239c40a681150f8a19642d585ad113e1f2c3df8839025604b4210881b2a4a1bf49978859116e36249688175066219ec611828f0f2d19663e2806304ee3b3c2e98ed912961d5c72383891ce204540a685271d8e11742d284950eb219ac3ad86590b72227c3e587bf107204ac096842110364cbc42c8d6919724b441e9867b054a306a40dc7590eae1f262bb87868cb31d6437386db0eb61d5c56c865919951f1613b806307121d5c3ac86e70db61d6c29d85b10b4e1d2445b86599b520f3475f83f587fa0dea1c4c06304ee3b3c2e98ed912961d5c2938ec70b4a19ac32c84bd0eb219843ad838907ea14ec2d885a7265e216445b8da909c2139c2a183cd0dae024475f874524963b746cd85f71d690fd61c4806304ee3b3c2e98ed912961d5c2938ec70b4a12543ac866b0cc21d6c1fa85ab0b5210747658553265e22dc27381752bfa3a321fac06304ee3b3c4a587590cd619841fa8d6b0aa6138476584cb1a750fd603182771d9e174c76c894b0eae149c76385a5092a1d64335875b0b6a10747658553265e216465c92d118360fb4761438980c609dc767894b0eb219ac330874907122b6455e85b50aa6138455643898eb2018c13b87491d9e252c33586610b5616a455d83f5159509de3ac87570f8a05542ec85db07123dfc2d28527092a3dac13b8ea50326045c43287c70f7a3dd43e4874911d63a042a98abd0b562b2a3a4c5b10b4e2b6213bc5db071217647bf87570a4e16943358659097a1f14031875b0316024c0df818f02363a043a48f3104ee55bc0d48f4b03f2251407e835124963bca3a4c7590eae1d243c347c58bb6397a3d4c9470f510ee642e83b88e6f160c29d889f283651da36bc46d0aa605942c143898bb617547c242778eb21d5c1388f890e8a1e1a031c40900c61d6437386db0cd6198442c88272a7a139a0b3c6e70db60dea031c38904ee14ec03187570806059ca208f4f0aa63d1426585a5092a149c20e8f40871309dc1c481e90d350e2603187590eae10243c385d7071215dc75443898e561b5c1c485771cc51b5e2bb8f3487130d3c17d81570f8a206c1c442778db61b9c9f341678ba63d4a031c66b0cc2018c2d885ab04ee059c0a381050fe6139a13bc7590cd61d6c42c88272a364b449a48c1a82cf018c37386e50db619ac33085630aba059c273810508124a220b3c1690dce1b6c07f97470fad018e7ae87590dce1b6c33586610e6e138427380ff129e4b440f6837b0702059c13b86d70fae1a7c0318469087e3dfc7c4821f1ed650dc77985f71af9253e33586610e6e139c07f84e10eb21b9c36d8831087e1fcc1bd838102ce1b5a3f9c0ff01951cde3ac87370fe625362d697ec8fe71d644a64737a65e1b6c37393230eb21b9433686612512051c95c81670ac6157413b846d0fae1cdca2b80ff1e3e0c1c12d8e3505d618043f99706929b0fe45aa494b8bae3b4a132c94b04ca09bc13091ae84cb252c8d382652369252e131827104da46b24a4c34f06a6462a4a3c2712df925160a695cf2b11250e9ec80308f73488419f87b8903b041c0d6881c92832f7427b84f319e524fe3148c42927b06740d08fa2820f4d7408341c9a1c2442c0e4902e9277071c0bdc93b03ba05ea49dd02703c6436a055ccbd015524e603c82f2926f1cbc9f449318b562af2495c4250061249e5328a66923b11c4288491b81d6417a48ac8f707962442487c6232a09242e38385f10e4e51d2483c72d2525240e311853c80e71bac03948f98b32165454f4285851a0a1203ac8cf269e01d49ff42398d062b82009c04b00250886110823891eb00d4a3748f3823659da475c1152ab91e8e3a787a291cb01f4bbe48e3a05644140e490dc91bf41fc88581a71f8523768b890c7032644ca46dc1751669235e9eb8b3891ab1dd4399885f90be2f3a465cabf0b7a2b32461cc1d0b7a3092439c28b09ee21ca399c7330b5616c45e347338e662f5a45ecda50b4e361245bccc11143169c665489983360654848488bafee063a43ac17114765e14599417182e22a2c0b98cc282e305c40bb8acc90b320c442c8b7b1aee16fc6ca487189161a8c27246af809a013c1bb447f90e221d442887ff25f6127cb5a86af08fd222602782790105219e1cb9288906b051c17946818d0220d2431c6950d261a3c609485f8b7a2f2242ec85b0b5616c4632485b98e616f463343b999160ee463f485990b25cb45b148598b8a5d2a42ad5e30b8a173455648138b7a)))))) (q (q (q (q (ReplayFast.packedGroup 6 0xac0f9c1f305b2238c3e185cf12c628ea015c583010225dc0fb802a815703243bf4087907e021c2c1807d02d605941918200810f5254043840b0612582c00d8473026a02ac048881b097611542a583f32016435489c8963038e03c44a240ab80360c24203847302a604d42289495010e102cb05899b05961b7c1bd4087907e102c18683092c16003c00d82a7292a1144055841b08e614ac2c1816b02ca0aec04380992b7a49bc07042bb8eb2024c15d9463096a1df435494792e4e0622043c81b0f521154043896307462b6c56e868f2d4102ae09a899d13360264055499d81262654331877e9337206c3d484bb0a9611548bd900b21aa481c837896302aa07442688d5293331d640a4872302392656b1680ba8947003c3ac95ff012256143be81350946522a4bbd6510c7525be85e81932251179e51f8a3d146e28d42f38a4287e7445c7ed917b07e645fa015c14900561474106823c909321244b781a9036243624b7d1fb0356430a4aad14d0d624592431c11b2446063a424d16b213206dc8bf48418cb63392064c6552ea5021e40d897701924594420834f010d206e431881b10923e8c0dc909690c7218c0d681a903623eca431d6b3035606bc7d54849836e5abc7ec481b9fa25abc84747cba2d642640d98fda8b9f173c3e5913b032643623e5c1ab0332421a2e7c62d222e067c8bf454b9092212c2798a9689bb42647ed819b222d11565738aea88a311b422842bd857a4f0a21bc1ff03950c6e0cd8fd485b305ec3e1911722f645fc2e7904280370f9c00d422bad7a5c9a00dc3c106120f8c201840107b60b6416982c109ba0c24b058759001e1b7c0fa94ad107e10dc431895103ea52542b2801b083625ec4b4895506361154339885d12c6257c2a58b5e8037254421b81f5107e1dd409a877f12f6198c11584b90f96006c40d896e8dbf0c240b285830c6211cc09a80910efe07dc3319567029113763ac809328c6062c0c7811b001e5c9c35493df096a04d216cc40107fa0f8c26e86df05b113761f183fd0802265426e858300fa05944cbc723107e4f7c17949958da20b663bf86550cca0b641b5815106ed264e04995f0932351f425c44bf8d1612fa4c7c1ab035e3ed24c6c1a703563e7a4c5c65526a926260da8fcc930f06d47ed43fb86820fea4c2c5e90bd6372a4c1c37b0f7610940a94837a30646cc1a890aa85a32ff45fc85bb17f50afe16882be839f5af4100403f991e18a4646401b9a2600fc0e78747106e13c400d973f1a8613dc67a4981960a0f1c587497fa38a472c8e390531fda1344b0c497d806a05549714973899e4072000c62d22ae451c4b6916b20860d4c00047e58fca00c24b5c1cf09e2476c8da82eb20b50e368d290d523be47341c6913892b3072c31486231af2169c6cb48b7874613cc6ac8bc3182a317c4018d4684471d1445b415182ca160c040836b047a088ca67414d82a24224846834d211d04b64be896b217a0d448ca4129abfa57940df812923be469486a8269025904a609481cb029a424c096915a9053477c8d2835121a908ae8e6822b12b10d660ab88288413422c1ac914a829b25cc0758209029925f64b5834f069a42821c3c3870396213427983c707a22eb21c3c041070e46424bac67529fa25e218dc9690ce60c6c4ba484d909a376c6e449798df65b8a4b5d18d216a0d4c8ea47ab847a51cc3d5436d86da1bbc334896a929f253c4bc47c580921f121c6c26d071925ee0f989510f851d1eb9b84f318a509963148bee81df18e413240c9819203ba132c265025246d41328746929f03dc4a74979929e03ec0798fd492ef03bc849445592d219cc22a897590ba2e3a4b9c5d520d9258e2ed85d5241524ee0e381cd21c9238e49d88e312c6255e358895692e3033450b88069087000c16a8dfb1e1e3c9c4218ee092df00fc3e1917a92db45cc358916c829f053c85847c38f862dfc3118b7c92d70c1c957496996e22e045bf8b6516fa164490e4951839205ea3e1c629170d054e36c8152807300d401c90ca8c6311dc08487c30a1d0efe31c83bf0252457a100c72305e500fe01f84f112a218c41d18b3f04022d224b3c639039e00fc8619087074a43224b2c83b11ca160a4b1c1d1206525863919501012303f404880aa92af071c4ab495fa1ce1ac4878495da2aa1ac48bf495b844e00c24acd105206a173c8aa4957839a438a48dc0f9123518b6316909292ab0e8c5ac870f074611545b84953838e43724a3d60d0e4220fc9388562928b045cadf4941871a445a3e1d60d0b050996137826704da09948c8474784ca1d1a3d5c5f50ddd09961b582648e8f09a413891888c632d0427b8b708c5b422c35890988457251c11543bf84d209c48a34163809e09d4041415182c60d3c1a8914081df03bc84b82b1202241cc7d1908d02a24262077c0ef01f24042064c4ed0f520efca3b87c30f5618b4064915d1f9e1d1c81b462da2fe410c3a38fda877f13b43d483bf2041189689191bf074a470a0e7c941039725141d141298c6218b43128dc6810f424c7ea8129010e43b20e4c93b0392073c0e5901e8193119413880c8929f253c07880f91fd9253e7e680f522a1252e397923e8f531ea44a7894a92a313dc2798b3a929f03d40778f9092973f54074903c8f5303c407c80eb1f390efe02180351f6e43c487790e92c52) (ReplayFast.packedGroup 6 0x2fcaa480292c0602ac0e484b7012a2594012803f2d160b2c2938027092a58d404095e10aca212411d817b0bce1f0c00040958eb21aa49ef86dd2bdd00064a88001029e064c0d4912e807f005c00d8783061202fc0e485270b1a552492280292c0602aca728095003e009c24a9635010257842b281f703fa102416f840b107e0eecb5e881101de08ec01f8455071a03ec1c38814807f00fc07d812910520b448e6906f05d647fa094c129070e32241e68c4881f747dc8df91eb218647c48ec80fb02ae10e201fc959007e22dc3e341c98f06005c00d8309017e552492280292c0602ac24780252c6a0204af087750aca5004309820d05965a2c16c856b0392179a106c1f7291211cc97884b88157006c18480bf2c6a0204af0840303ee02ac29485230b4612dc1fe820d00360c249228403012a02fc247963507d2258c32f972e8157100c040800f2802184c3c082bb08021c1c49e80aa8577006c95f83e8835b06b432c8fff032a44b20dcc1a503723eea0d6c197036206b2106c421041907ce4c790d9034e403a0b5c1cb0b3e21320a8c1f312aa06bc0d58fa6829b06143844017802e4ff400b83fd0f060204391877f2ec20cdc3138366805f100c9fe40178f06006c01783092c16054415d82f1002e05340b285832d7a20ec206401782d6005a0a6c45307320534233c18b020d114e0409400829b0e640c583092c1602042b28241107e179c22a893b02990e66966896508190bc601787830f02006c1f483092c160bc426192bc85e3149c23392bc85771e0c184960b005e0aec0b28017802e160a15dc1510f060c2436f863a829b45ec0a68814845f253c3e54045808a43f2104c7af0412421a115c8c9045e06547d34209834e3f2a0a8c7830612582c0179489002f11cc00b4129870e13cc178403f909a0f4c01f402f825200bc3c18633107e2124228815102d6101c2c1878108a611cc2d282ba82a304a4017878300361034b5e8964825300bc3c18081061218cc00d816929120e64204840b04461f5c23993a3037e1e04094858503da054490a96bd0b4a08242a5892712fe04b41878a488413254c1de874712d6465c4b34129a9124e8c04081ce805f342c3c18403010218cc00d878107fa10041f4883f109200bc4cb95e5257d00be41f8309037e4afc11581ef02a25af4104802f08aa20a4094402f877a00bc1ae435b8326069c7e2402f877a00bc31790d306b64022104c54b0e8e13c480283bd041225541758957931a406a4aacfef034e42ba104c20905d64102408c81124b9250e4aa916a8b9f448435885ce92571cb449587e4907b54441a38942902b20f453b481190220d8230fc8150c3e2b324a9c3bd226e47d40d09008928b0bbc8d54941833a4452471c19f2221218e3d2925c903b43c40ec91168f8b20dc1a9834f23011eae02287c48dbf1aa43539726894b24ec4ab84a48c5f42d40d38ff482f7238c0bd4627843e18ba252c1cd12a50d764ae917885a722a484281951f65006e4bb801b0f060c24313835d28c61294345809305a614a436f84090f561df443146df80361e0c184862706ba518c252868b01260b4c29385230a521d6431d86650efa1a8435389890dde11440c781890832544436f87e52ca2102cb4147ab8a521d64391881c86bb25dc4a0868b05a6006c29185290eb218ec332877d0dde1eac203835d05ad1eae00d86271282129429185270c761a84353845108321df404887590a521bbc3548783016a0b4c04086df2ca2102c4a246df81020b143d5840d0f4a01b4a4442d380361e0c18485290c4e0b0416983db0dbe024ca3184a5031e25dc4c4c75928f21df433846df80361e0c1fe84030a52189c16982c10dbe12944b189778cbe1b743bf496381021d64338877d0d521a843538091128b07dc179893d82ca2662431c75928f220740c486650d521a9c4319726903b4954b8d4627907e189a083c81d020e24f4b8c9076919308bc83c47a99f7e069c83d46278036149c3d487830612232420389410c4e4974370877f2bb2582c261462792821a2c464840700361e0c04087a90a4e2514026816502a2189cb6149458f0602044648323080e080201fc84d007e25124a7d6a92002069c8614945879a31324a0c01b0f021692464c7a9019218ea424c7452929020604094928f5310043d447c7909a072c33a88c90ec91ebe0c981951f691ea61f1801b0a52148c3c187af0b0602043d447af803614a4291807d0f531c8c3ac877f0f56262a36fcd0b003510de21b87c28cb306bc0cc8fc08ad721243e181cb03fe05ea0d6c1ad1f910ef62b583bc8a573f640d091148037540400d44a394ee2b8c1e38a8a893b2bf454883c714fd030e06180b8882b122cb3743f3a4d208f21dfcfaf035e434a165c7830731006e3c1801a83e745544c4908a826b1be43cb40878cae19a416e402fa142450c0d38fe4805742641df91471282457a00dc3092c16006c043802b27464e842c18659274a112c03e8707005200bc20a823d132a0b52015c087003600ac0b58169081902ae3ba81f28057021c00d858308e604d401584a301550aee25d881b129e11542a5917b201643549059207240a05543d7849d0f8d00ae2c18473026a054c04383092c16006c055899d00560e64204925d03f61dfc0a8965080570c242c18473026a2674a4a800f0eea)) (q (ReplayFast.packedGroup 6 0x5ae2b280170aee100c3b887872c1a1c841c3809103f2577c41f858d06b61d642a7852905b225ec0b58421099e45ec0c991388843410c0c99032870f005c3b887870e4233643bf435d966216a4597419f916e3a340ef8ec281c3371466a8c892a8236da061c227115102e608d9418802f003c00b402b8f760dea00bc02b0aee038420180b90eb21c84061819f03160eccb5f83db06ba20fcb3d8093295a58d400b8189251601e445f419f817215dc061840300565afc25f40c38172030cb06819f155e170c566403f894a00fa0cfc5ad0b6e2ab205cc0c301c2100c01585770f0e14ac1ee83fd03160e1c2ba85190af214dc05c819f12a21b5c2719729020a16b42798d3a870f030c113c227057b2b942e28acc844f16b42dc8ad8818715dc06196bf018611ec0708403005615dc3c3852b0eae1dbc1f383dd07fa062c28c85790a6e0fe445480ef033e18e4351844910e25c22061c0e1080600ac2bb856501860ff43c0883f02d60d7425f8093031606240bdc11b0c4d05ae5218a4512622512061c403005615dc3c383dd01c2062c25f88a8805715dc070802b02d65afc31c87250af2146420187870a561d5c40880c32562250408e926682d700ac2bb80e12d7e18e43928519080614ac408893b1151030ea4386668057038420184ed0aee0f042b285190af200ac0618781107e18c40f9816b086e1f1a061c4030f0e14ac49e402b8af203842bb802b0eb21c84b0686312c1620a4284806702f61b64061877e82f71c843ac85190c8220440a984250f8500ae1fe876b01c2100c2bb87870a560f9c1f283dd03161e1c3ab87af280600ac2aa8455070d00aea0185190a6e15e423b947d1282013436b811d24ce15c411f8455050e00ac0418013038e141c113817b057a10824a0c95109b2577a3e1c77f00371f54332801a8ed7038420185770af225044a687c312821dac4a6c565148622a43c0883f148a251690e8a3e928315e4201893112821f0e3c3883f0c621f0c0f9494192621dae28c84030ed624f61ee818b127714dcaa280ee87f30fe449cd723020a2d52498ca391476164452287811151249e379929a80ab1c3402a45838e06160a3a9c7532e1d217633d885c8847146c21147e98cf21fa2471c6752f59089604d82248c4f1c8ca09453984e6189a248c4910a71023637d808c91931a3c95448b7838e074c74e425f9cd2097c76c48a99472291c2d58a3a85b31bbca3c82d8902320440c54881ae4604144a642d3abde0b4a424d051229d03861fe80e0907707e4b41811b006101261f380be808b0124022481d8cc219ac27540e181c2207241bc7810f5d207620192c081c320740f7809901c215dc40e852b0f0e0f7400785770f0e1d5c28c8099009601c43ea48298206582a070c7212bb24f7c41f893901c120762019710902b158c226c46d0899204e090928890231d6c9f141b59f2206d480847af8f5e1f2e3e58abb0b562ab23e5c5a90b6a2b623d7cae5155e170456647a985d23fa2169c2d324891df65f0830f187117f644085fc8e8f23543998be08dbf01440188709082614da333c7452801089617f82248cb319644098aad0b8e2af232ccacb15b216ec55d462fa61e51145108db08c5b037cadb95ff2bc2122c9f4461f8be617c4333865f2ed1184e6868d010b7a33ea0cfc41b000603bc25f95e101fa52b4ae88639054e2224300819e8bcf195432e8302833f067c12f8e690332390a12fc1ab03263ab20cfce470bce067c8ae914904be45122f3d1072202440c12fc35104bd123e5718675091d173e2cf85931855089e35594691296089c18241b7836e163e57285858e922b2a0dbc8cb0e9224c204ac585036e025484b81972109025604a81a520ed06de2c281b7035225022c2c585211e02548604585836e45a40c9912c8b07539464394148363160c0cb81b11d59160e7a981991d3109ee13d82408ad7430485b834d214514ae3b584f18e821e1a15eca6114d2163c53340ef81de0af42788fbb036a41da278c1a3033e3e8a260c78f25390efe027822712550d760a881f30d620d741df81a7035640221aec15103e61ac41ae862d036a3f5225fc5cf017112de02895f3088a256a24cc6730cf2201a247cae514d22b8c545832114ed0906408824088a748dc9d883ba884341c490081db22750e6623d92b2871b33541e28c888187197ca3e8529018507ce0f9917f130e42621c3c93b10390d6e5a98b51243a2d3218dd1eb09324002178c7a9032a064c7d442ef85de42041ad911085df0bbc1ad81951f5d0bbe18d909285bf1e142d242cb859620da16cc0930766061a0dbc1b7012a067c88442d38d160b0433842d196562c0c1e58b20845708ac93d42cb8f8a42a41a6909a857b22a40778199035e3e8215dc68b097e149c25e420d8336067c0ce8ffe82f740cc0bd913483931a2c16d416b82d611520bdc2ef2235030e32a84c0817302e4061414f835a14ac8b4412980da01a42c14113877a03ba07dc2bd275102e605c88e3212502e605c80c281df0b4c08940c3a26e434c0c99178817306ac0cc90808157030c05c89452381028e1de861e800354040004095835606c40cc907c807f00fc8b690ed03ae444201fc95f007e1ac44b681d7222d00fe8a781d72209006e24780a2802f1d6432a86630efa2642000c83f0f06006c00b8309248a) (ReplayFast.packedGroup 6 0x4e141ba92490dda0cdc1438537097e08a42c6862f2ce219ec08c82a5118526360f694b706ee0d6c1dc8273025a0b2c02081190d6236ba020c04123cd262e330866b09cd26262fd84d6930f171c6584237871a251411b84cc9303449c85d819b1ff125fe39787e4908b21146664119a87636e2020d12f23b246fc87d9199008204620e5c3a3039636b24bdcd9502ea335a20bcce32492105a4bbc0f12216079486d40778e46576403b496b8d5e00aa17dc03527820bea4b4cb6d16620f1c59244c18dfe1304a7b488988de4b7444449658e124b1a4afc95f236d09f613e837692bf3fe48e9923921760d448c9407f8dd618241b4407780fe01dc287435f9f560d7c7ef495da1a647741a791f485a30a4ca9b40c7818e0b424acc377001232ca45bc71d1261218e1bb871d2976222436c874c8f3b12b403194a484eb043cafa40f183b2077c87540c793020f0c1e88b36812f349406381b729ca483c32a97bb104e025c40d40c7818e544441380f1242a21640c1872f036e4ca43ce94ed2446486443187470cba0f547ff80a90c265ae43c388bf12b209d2431d4ed24fa5784b4984e68f3b031c42c80a3030a14c4212895c8b072de42cc8b6287371c249e480308423160c4b2879c818f03c40638859104e202499481b7079a07dc06d896d042244b40ba8d9507da4792108c809036e4ca41e6896b12bd03ae4b48ae4818f03c4038818b037e209c4049329036e13141e68977077203ac10891f922d2057406388b684234ca43a38683036e0f3441380a31022122c15288c302f23702075c977077203c440481b726520f3441384c5031606fc038896b23f245a40ae87870736218c063c0850126026483080eb018e4c74108497781e220240db9329079a05bc19886fb12ee1c943a3497781e2202419881b726520f34413818b02de5e444b5896d051e0ebc97d88d3273e19d44b9cdaf1b7d25b64618c3892d7209cbc88809036e4ca41e68811118611246d747a7a44a1e9a4b4cabf0b8e2aba415c82b1aee2dec2e48d4492cf0fac61c49658b060f4c1ea8ba2928b2514251c4a307aa0f345d844a397be0f2466a438d89460e3425183cd07a631224afd5e1035a257a4b1c3cd089120464088dc4915322a4206495f9fa2068c8844235871e08d41b0494595c658f452948bfa8da1032425c70f1aed1e7653b83d114a5160e5ef8ae3079e322226bc71d2c65123e2478ade858b0b1420644af8df60cc43cb40f192be17442c180f088e35394bdd80be81e312bc2e880f10f0e135c41840f181e220c42e881f7081a040c29884711151135e37f813b0f3a49da257c0f103ea20c2078c0f10ba2257c08d80932d2653b40c744a9a8c2488a078c95f0952174442589452d2612bc0db88bf1062209c2ec81f901e23b6426b44a98ba2028c29884a912bf206c0db48bf917e45f24aed511068e00c2110d5150442599a078c40d12b21e1a075c0f101d63e7a4adca9315020f0c52e47a98a961ea24acc5070a0a0e724abc6d12c7123aebca8bb3079e312a2eec8eb286a17748a84955960210d452f4275821e592c19696f904ea0d5a4a9d52518a20f3465145dd8bba454a39cc73f0e721bba4a6cc9d14fa2be41e38a8e928b0424a31494180f65efa49ecbb307a2312a49dc25906ed24c63839474917f06a486b48b7871e218a20cc47108d61062454c3950726020a414c3d5173517861e583d114dd17462e885e08b07483ca7285090cb619542c195330265151687791750a8a45f22d0c7550b41177e2ef88289097212c8fc85d922d120a68fc91690bc647d22f0c5e10bb2176c90445e1a2fa175c8bc45df9052177c2f091f290e30a54018436f86de32ca2e8c5d10baa174c8bb484b8ba217548b34829a2ce17748b248119b2a16645724809aa36335a3edc6690dd61f6c96147c780de24aa04bd5e1017a598404b84e6839f18ec0a386a1039d1f0e4ab90408f53212c551476f9a1a165c6ca476b9a1a02a45f042e985d21dac17382eb1f291dae3d48f9885d309dc0cd82e905ce0bac81442e9a05e0ba488c427784ee429c174901686a30d441558b9c8e4b1a0c14687968daf0974179444f87d6113a333c24f06ed08e66de8bdb19a208e461944a58b721292318c04b00a2138a2aac80906f5153e2a785ad0b6e34d22a7cb690b522d3a267c59f27a512fe0708c36894b16ac5b444a1828e5ee215dc48b057511ee335971a85fb0bf493c44498cea0a9221bc5750af257da210c6752c8605f200bc401002d0de636c8378870f077481d401b838e3aba00bc01b002e1dc436e865f0efe1f221adc25306ed006e2bb80170ee21e1cb5f801a85b31cbcb69403f807e3a340ee8e1e807f071c0e88e1a803715dc00b803f08ee523c276858d0ee21e1c201960d107e142428788290942129c294851900ce5c443c3960d0e421d641e0856510220b6436b877f0832006a16cc95112f60d6c4b486930ce61acc452879302fa2de42d48b6c807f005c01f8d0a82d75784b1a81fa807f15dc00b87710f0e1c8401f85510dae1dfc3318527098610642a8804d0e421d6429486ef067e0e9c3ea80b507d100fe2bb80170ee21e1cb0687210eb2100c1c3809103f2577c2a7852905b200fc2bb80170ee21e1c41f960d0e420e1c04884032bbe153c0fc87590a520b644bd858d0aca0d6c0b5897321a9))) (q (q (ReplayFast.packedGroup 6 0x30720d6c15100160e5c38c86ff0e9a18640f9897312da06b4117c695093208e4117880884731df46e28db110222892117c2a5265107ce1e093fd071906b64b9896d101206b44bd8175089106b61478695054e07cc4fd8dc51b62365440886750df217e4b38929b0f2e121424381ac83e71c4c1f697b5006506e611c8dbe835b099c19941838cea0a94bb1879682a31c6400583970dfe1d3431a86370d5e209c03886a31016020c2a185a52799053e2dd8d4480771aa401d40e985e203a2094cd930b76350a090c3370701002e236800a810335c46c785bb2a0234fa024c70b109500f63d185151b2900ce16483b88017002c4658ae480170ed4024803d00160f7443f400b807a012400583b5061200cc129877108a500f6019800b06120ed4024814f02520f0404081c52a22048442f83cf077208ec01e414faf9258d41ee881a8253002c18483b50b46518c2938049030a060c01987712a2204a40188633104e184c4bf844522c652540e5894e82434fd433e93b528e5012600583b5061200cc0a883c129ca07cc0908049029e06b40dc4121876a07cc019812083e70ed4005830902a20f04a72946300660f0404083a312e650043178629045d05460a881f28093012423841f380160ed401981f329ca0f9c0fb95e104a507ce1848121012a012412941218ee204840834151876a002c1848081074600cc1c5815129ca0f9cb1a8973280218bc31481f282a30e2c005830928c618cc1da803312e6209c40d83e708021d1cbb58151061e25b21c5c0712faa0ed40058309006606fc29385a30ee218cca318973104e20243099163082a0e2c33b8695051e07546ca83ed0f9d10567288f3d1e8e126c6ff43b580161e1a1c5c96d25a2036c050883a864f0c34946877c859f564c75e42878e261c446b7425381de1dc408342518d22502a119cd5f0b3235d20b1c3970d5d002e3c1800a826b4afc66841218b4657fc0fb40eb91be22647e981931f5903a68468fcf0336441a073d58312e103860759371079a0382005c7450015038665d898719ad002e0198827072e1c7407080e72d061e140058477021e1de41938163112a5204af9894501d1002e0738033024207dc09a92370016225209ac827006604840fb80db01ce0e5c38e80e12d0604043c2857f0ef2058c20095e12902041c2474121904e187c01980e72d06048437f84010fc50386b41807d01c1048638e8397104e00ccb4186ff02d104262c0857f064d039e3a2839700661e1409a882701a20484084850701461694073928d0465039e01981f700e2039c119c1b712da088e802815105d61f0a090c1350066209c06881f700f61cec206852b022259cc9df847b02421d6c1ed83b5270a494cb3d413580661cecb41822308ee576cb05813503ea07dc0b284d901ae020c0a6c141049a24aa09ac033081a14ac39d82232bb6582c23b96830f0a1604041824d026a1f6c0a64135891611dc0198071049607bc119813484975a0c2aa413580e2039c4b9803303de20ec04981350cc21b9c1258253289d04d60b781350a46149420a87f507d104d61e086ef116e0cbc1ba95f3097e19d44b688090c5e0a3c09a40e182ca5d5407042238066088c0fb968303ea209c06b976b028225cc2c0857f01061cec12680310f0a10341e0852b104e1cbc30f84c1036e25b440482510cc222342708675088a0a9408c897b1d61094639787090b0215fc04186ef116e0dd41f48287059e492c3f2892b0a4e044a111c58100665a0c2bf80830e76103429588270c3e09340b4814d829a53da0b4c07108f607bc04c802a81c3059440582f3088a5c1205dcd711b7e52cc6688c33190a1c5416440338812102c05d803301c22624b3440e992e625b43a383b90c5e54341c581190ffe233c3d340e1acd2543c3ed84c0806702ec23b810d0a1e5924245816901c207ac038825108ee04342879649091608cc03885fb2cd21bfc3c287830e5605a420182230e7600cc3eb835b19c500ce2459469251e13ac40e925328f21b5c0c7809301922514019897312da0c3c3a340338f5643cc8df8feb2366413c8dc845b006603a49c44251866a48fc6e082510fad038605d847702d20434a8780830a1e59242459669080611cc0fd832501c208ce32f823309d503863c18809036e088c31789730ce625b434a84210e761bfc3c2847701c21842210c28f111a0f342fc82a51d32161c6ca40e181c20ba612995f281c31a542769249270a0dd419b8153071a03842c6948f05d21082308c78312e62024111873b09161e14275881d0d46586c126892b2c5e25143a3830f0c4a46dc1f6811888e702ecb34873b02d2043423b950f0106143cb2486ff03da035c26c861102ce11ca308c5f312d511ce1269273125502ee0b4846d044602ea236d501000208de69f8d710b76363a05dc217104e18c405d82372912020423684730f8207ac06b92e712fe100c1a34237880602ec4c492148177209c3188217046e02043e080d7080620244b981b7291211cc1d1840b0f0e539405d86130c5e18a418d83c90e8e03244208dc286370c6c8fb4237880608da224c4491b2508de413873b0e8208dc0f5847b89c611b430f80712c56338c30884e70cb611ea11bc7410e76102c3c288270c62085c0b4857f0106202411b824d131a07ec271832502821cbc27386610d46) (ReplayFast.packedGroup 6 0x367c0a88c7e826f0f3409b8ca11b4e231c1988175247a5d0a053c6f30e1e166419880a727a508863858816843f090ca404179907205e205dc6c90d861b2c05d858a83ab53fc45741c18bd61d3c33a86f30c461c34b718865119e2334449887910d25ba430286b32dca1cc4130842f09ea131c0af879b110e1fdc14782910489053e467887911261c4430284cb267504de650897917b904a63148d9a814f231c43588cd0e9e14542cc864c81030f34623400b801654040248abf155e16ec566404980921e0400540498016020402480a7001501260a781290746002c02486750de65404391833f026e5dfc3b0859907820f549538bce826f1bcc46788cd112621a4bae8136829f20fc0054119a7561e3c269404980160124053d501014d012609480490016053c1e68118829f0e8c37980810cea1d8446788930e465404bb082432dd220fc09bc1d51ade16ec69e41199976330c2dd9501196101260058129071a0124b5e800a80930e8ca808081014e01240a781370231053e6338c730b76316a09bc6f32dc6231c91e88cf11260cc4ba18175107e0752094c7830015046611c8cba814f04a46ba4049983a30942dd8c10807b109c25c400b836e012400581c500160704a8c800b009235dc09b803d102205bc6ca8dc517c20f543418495037e36fc0be814f0b76233c463848b064e1ffc402887910d60b343288649056a1adc35a80a709da119427f861925a2215c61c87b11b620464b0386290d460bd41d182432d390706024803d1aee002c6458d950b76351410f97ef0381087e4088d951b8a2f84341939f118e21ac2dd8d4502de0b3432881c19b7e37145f0868310224e7c46787ff07aa0c9c9bc8db0826f012400581c50092002c6bb8d950ede1694a768dc517c20f543b58d0d1b7e19dc3b2814f119e0c9c42887ff056a5a6c360828b080213b4bb58c38815b0f849114049848e02b4005804903820f7cb3a9519030a53941ef9269051254443a88bbb10be087c2de89c5183a33ec09b8709061e12043ad92bb121608a46b796d90565087e5dd83df24d20a243c283a313aa30946808709061e02a43ad92bb121608a46c682b3115a5ab20e0c1c100160124b518c6717920f3c1ee951129ca53c46b6823f026e60120e0c0ad0092002c1ee951129ca53c411f885f0b7a07020f9c62927fd07066398d010302362a056c0492d46002a024c00b007a01240e08d711aea2f241ea823302fa233c3ff80ad27aa3072056cd7517920f546b880ad04524aea0e0cdaf001601243db81c10f6e1c1c1e0838f0d5e1f8c3c341c1a6521c4c383875b07b20e3c9d586af0f1e1f8c48583a30306087a024c03d001601246b88d751abe319c5e485c11a46070460e81ad243107064018d6c8093012400592190016209c0d6c401251901266d7803d118615841dc88d51006511201ed4ed0017202412883a3009200f40058d771b7e25ec6ca8515035a322c1f294e51a1a5a9c4378677066e0f946d8862906c506b63aa83c506621bdc05d978d1a1a53941f38be1051a0ebc41081c11b6102ee3aa864e8017002c01e803387ca4ff2005c251074600f405d81b92ede07cc0dc976f0092002c0198221035a5394200841f104e036c3558335060e095414f896483ab357c6c688af1a6106b6024976f0066088442f828d035a321462a8c7319061a445dd85eb03a906b602483310dee209c0d682479b6a35c20d6c7551776091c0ba83af10462084449887910d216f40d642478d22357c6c685eb0c4614f445387a1267611f427692d084435dbc1238bfe83e700f4381800b044207ca123c2c911850886393920d0e0a20e40bc846f25fe112a0dcc3e72f7502ee0dc976f048e00f42d1825107461d5c3b6877110be02ec41380db0d560c9411081cb0c7246647aa9709200202a4155882f18a9091e39381f3107205e441341f383e6091a0dcc26303720f1442d41b984a20e8c05d9791104d02ee02480bb118606e4164978084c700f42d1825107460124a5488c307da5cac46c886d048e0f146338c5518e6096628a978c848f09441d1804912e6091c1dc42518f0a00f2123d29111b2207c16483ab184908e665885bb198508be39382592ec1087e2de8d8c83e70fb446141e18c4621920c1c6f32dc6233c466889310d2060a0dcc3ed243e0eb20d6c9bf138635bc31196e52dd25ab444e933b0e62098c0af845903c1060e311889d0a7e1cc20a8c331120500f601e878681c31bec3d1403d872e0544005871d007a0f04251838d046a1c04bb089132f22038201ec03d03061abc38e963b02825d8412a824f00161c040a8863d001211e416c8826807b060c0a88973001600f46ba82391b8a171c6a180db0a1a0c946e9863d0d3e11e4271403d8cea06b46bb8cd7191636e437d85eb0e2a00f20d6c1b90c3219d40d696e3119e21e4123933b061a13b4bb588268373002c11c41838e3a054400581830e025d8430c8913043e13340dc822f12d9060e0a8800b017612fc0f98cd71872322c14786fb12f6060a0f9c0bb04a207cc11cc6ff24ed07ce30c82870cea06b4b719287119e23344498879048e07cc6668c032542226a0f9c287054a30746178c3117fe22742a385a0835b1bec37c8c8082a30e5c3578151035a24ec382920d027618d431b869f042e1ed20d6c1ad1ae235d46bb8cbb12c6)) (q (ReplayFast.packedGroup 6 0x1bdc1e2833102ea120433b828f0d2a02ecaba40ad815a169c63f40b78b1a5eea056c0ad0b4e3412056c3e70d121d5c38181b9117a228405986f70ad20cc41e28755018a13dc33b85a7185a0a3c34a80ad0d4602dc31983090a4e3d1cb5291e9217a3fec24b819b2ae902de37b870f018a47cc07080b6815b169c3aa8d9f02a2188c05640b78d461c9c338971b016e44aa070cf4d08fa1354a6d854723dd02dea2a8ffd033642fa059c5a71b4d02b645385ee81570a5c056803d8f0e00d601a8daf0f0a00f401a800b015616ac5e38c6507fe35a4059831d119e4d3c0bc8d630fda3582059cbc718ca35a41748c1a815736bc3c2800b2f2201f62d58c651ad2306c33a832129da32e2037c3250a1a150c2358082808b01041288c4e80830f3c1e283d3176d00f600585b1006b00d43c280410016068c01e806f008a36246388d6b179a36149ed88c7247a01f4611921919820cc497c40458f0a01142d381a3199636a45eb8c7f13ca4f6c03a8d9a808b1e142d38347034636a45eb8c7f1b4a4f6c467934f008a366c61693ff0fda5aac176938b0c32367c0c286e1096e0efa037c78507d201bc6c48c71179a361403e81ad184501f64018d7c80df002c2d3878507d236a45eb8c7f1b4a01140d68c2c808b200c6cd403d806a1e14020800b03461694022803d0b4e3694682806f09ee3ffcb3091f480df0cd45eb403d801600d43c28045007a0fa2022c1a31b1231c46b58bcd1b0a33fc33a8327015213dc46788512f79010617a843507a62ea201ec1ad001600d41e085a7185a2f5c6d288731a0900d63c294ed12a65e4401a8037998236246388d6b18463614147867506621bec0ba8796806b53b401b8041006a122c34580450a0a00f2022c00b2f220eb41cb86af0e3a068c4a9804523ca02dc03c8329115246f403e82eb03da4182022c00b2f220eb41cb86af0e3a068c2008403008a093437f807d028201bc20b892b0f8e035c1b580aa80df1bfc93b839b04fe01ba03ec6af06ee09cc0378982806b010401b94ed00165e444a983970e3a068c39583ad016601f48eb80b700f209741948511022246f48fa90c1062613ec27b803502ae267c93a40b78d5e0bcc3f5813b0ef222fa059c6ff0afe108c93b94d90a6101f6a76840300161004bc881a3075a010401b83970e3a1bfc02280790a2217443a281130d5e05a2022c6af05e604ec04180d10156096cbea88dd22420bac80d9041032640c2020c03729da002c1cb86af018a169437f848b0d1602cc08880410a0a15fc21384bd24ee02d4a8586190dca1bb438492ef052a090c338868d016e05b2020c00b0b4a122cbc883970d5e1c740d18953008a0ca412688bf00fa12b405a84b300561c24ae385650e8a044402096510452169c3178da929d2367a020c1fd00160e2c05281a3018a059c15f80410c5605f446887950fb217940de86b10f8a0ee203ec00b065222fc0fe871d049a1bfc1cb86af03460b54366836b04fe0a641bb874d00fa04c40a6856509da10ac2f2887d10f621843c982d90e2a153435f85150ec636a2059d4ed00161694345848b0dfe00dc06280b300f614142bf842724ee5c844c286192a16144c37286ed05a64bbc3468243016e0b640b6871519ce379464f8dcf01c105b60d1895302fa04ce2d38da8816f233c44982030b4e367a059c00b080253b44a985a5006e5e441cb871d034602cc0b7802b0126027c03782290d161bfc357871d018a01141b5827f06ae1d34373832f05760fec276868d016e04462d38da4816f02dc6518dd50c561bf407dc6730bf902de6e7839e8167100c00585a507561bfc1cb86af0e3a5e440628045049a02cc03e80b70cc249cc49584df03ed02de2d282c1018a1e72059c1f5029a13640fb407d80fa01e434583970d5e1c74b9082bb2492053443140458d16122c37f86af0e3a0bcc31e813b0e9a020c29385072d9100de1cb86af048e08e43f58037117e1de409d858102d900de11c82470d460e5c35780c50802044401b848b0d1603ec0418507016e5ae2015c0710d5e063c0a0802a806f002c06294ed2f221004088824703460eb401b807108521bfc11c83970d5e091c3f58045003214dc06889930445011637f89ef0b0214ba01bc6ff001608e41cb86af048e1fac0d18045010600dc45e40458d4603440f880ab0282095c077872f026602cc36f84e4806f1bfc1cb871d0e561854602858102761774a3981f112b20c4418995ff008a15140cc8037266a159c27d9208822308e41cb86af048e1fac35185a50916044407dc6ff072e1abc38e8c050b0204ec3738343068203ec4ac87c6875b169c61641138b4a07dcaff81128757035cb1741118106141c05b8110873f1d94463923d073e59c430d889b2e8630fa1cfccdb2e8630f216cc2d92469068e2cf85931b5106667fb81a3035e06647df41a3a20e068c7e7438b83da139a19ac0a91a090cce37986fb18d90c9e9ed980317790bd665183cf17ed0bc60f98d7c85d3200c6b042d9993215246ef42b5851a5ad43fc886b247a0e7a12cc679051a05d412c8597090202a423f4287890220941e48286856718a466d429182ea12042cb83b1050f1af405d4263909a375a128c3c507922e9a123c4410c6a5c1211cc7190c6e0ba2119c6f30e6105e6393817881a71a3c31196e90c0a090c21580d282a3) (q (ReplayFast.packedGroup 6 0x3cc6fa41a58bea51420d1c00f0f0a02bc2bb86dd0cbe1d140d180490efe169424a85f10be6338c00180c50c5e16c42da85ab083a35946b1861b1ef5068e38b8858833716c42da89a083330b3cac98e8b033a39120cbc3c90569065603680670a21064e08d87e0830b06c476c8e8d034a3afa0c0d26506c20ddc393953082ff0e3c1b040a78de6029a0b7cbdd0ad22d6a0b5d5831bea3af40d98e4481771f0c05d81b4825304a481c416987a60f34590414d84e60dda0a0c017000104ee2c185930b3e2db2059c83d030a00c2056c0b3015904de28c95df0fae157202ac1470e524b24bea80548227081c1029364822342f47fd81a722c90216042817e81cf2f541878c2881c3082426e40ab81561dba05dc1af03563e3a059c2e7029902c60899446806b176c2eb817e8057010c1759368800f00d401582e5000d0286237855e80fb00c43c497dc80ab156c028878a800f015401580bb006a1e1c204840325121b643b9868725121bb43948147000e158a038cfff00fa44b202ac02b00aa206c02a802b017600d405085770f0e0ff41ee80ef00e202ca050c02b006a0b9401580bb006a4aac3c340558056028404a80a1006a01541f395e102d1028601a80a100560b92050c02b01761e1c05097bb01761e1c05080b0816702cc01a40a1806a0ff4409404582060442015c02b006a01540508045080e094c0cc80710167051c394824a808b028402a802b04a6066405080550ed21dc43ab802b032e00d403897d52d06011429381470e525fdc3c484050faa158c1b5951707ae039a022d683028e1ca402240a180aa1da43ab802b006a4b2405095e1028e0f5c0fa96d70e5251e2058d4e52cf502860fc81f702865b5a04fd3bd065902160428fb1032a420a042c1a703263f1a02fc13b02d50116bfb81808083011402080b080ab065c05d8786805702ec01a8403032e1e1c01594e52bfe584c91d402b806a4b240cb80bb0f0e1da42018217006a00ac28c94e52bb6247429a402b80be065c05d87870ed21db43ab8403081600d401583d701921ca4b8d402b806a02ec0cb8215042e10243c3876900be07ac0f4805508165dac394802b02820c9421b405580be5f540cb80bb0f0e1db40cd8527047e15940f481eb0eae100c2058409042e163401a81bf0e524a2401583772bbe1bac042809f0142593421b888929ca10ac930868d04ba02cc47580e107462114bb780551135038609b816f01c104de09683cf078a13dc5d540b38f0e257c05981cb20020c6c8cc87f123b20d4486140b3816603842d580891926015465040b3825a0b2c1af80b30d320aac05482eb2ada466409b8c0a81671f9c2d587770165066e204816d006905be0b7819a82db1ca40b6405f806a051c02f419b8b563142088c4d90221017e01a8197042a085c204840b080602ec3c387570eda017c0fd416f878a0f240b7405f8e524b24944837702da577c37587d706d6093c16a805f044a575a0cbc197006906669648034832f051c0c64181afaa1e2c0a1818e82fb15f42bd808282df2ea45d185ab174105b60a3942f251105ae4b791648283146418f81410a6905a60a381f082a3252484e834d216505361759048828349c41ad8468827704ec0cb81a9210104ee888819d212504de3118629187504ce28c978f2e2904c6231879e825340540c9902c822717642eb9164822311ac28740e198ee31d402a8c7a800f001c0a940bb806a02ec069d5010f0218ec33292f1028e085c2048403039e4a241bb94870db21bb492b894702d614dc26185a481775a0c0a397f703ea20fc96497170e425f54038802b2d2e1012056d1a9209d01f60cd90c080df08b433f82b6807b359c2d48d2a806b00f43c08035001600f4037807d18ae31bc2cf883f18d21e0c636833318d6029e311977f2532238a03ec00b0b5e00d4005806f0b4e3162037c035007a01f4053800b00de00f401a807d014e002c05685a91aca0f4c34984f312ea359c311883f1ac502b63c1803c814f002c69687831a5234ac1e9859f107e349c311868f243a175c4ba407d801616bc01a807d0016169c69c407d807a00d4005807d099e233443487830b4e34dc1358d3280fb169c69a406f8b5235a201ec035104d00de2778d1a806b540401b8035015a00f41dc800b014e01f4940806e80fb029c00580bb016e16ac3858d6500fa33e40bc8d630c465354453889101a502ee39983dd2e62544411f85ab0c5e060467c40a7979a361c0e28d85014e3304198828d1ad605d41d78823269e0bc2037c48b0b5626f403e80db0d565ebc03792d0816f16ac6b340b3975e205c5ca40ad801616c405640b1879a20a2056c037006a0ee400585a7001602cc6d28bd70dee04a497488c1269e07cc6cd40ab8b3a164c68240a7af6e13a201bc0ab0bda00da03eccb9183608846b34037806e00d400594ed2f2216c403e80ac806f02ac2f694ed006a002c4a99791006e0eb40588de517ba369464f80a719cd02c61dc81a3016202dc09986f727a6029c46681290fbd02de09b8de68163332c6758ced0cea0acc05840ab806a002c05580b72f2216c405d80ad97ba31ac38580ac8177546c1dc83c501761c2c40b94488177359c67e8c210cee0a4205bd6a30f0d02b665f8817183d02ae01a800b015600f41f39791016e02b46c38c711ad6361467f8cc11846) (ReplayFast.packedGroup 6 0x6d601d8781044d060e28c92f4825344240e8812881e31e343b0403b80762ccc51d82e916f20f345ba867501e22c641528b7b030620fc5b9418396ea03c458c869514760ba45bc803b16660f3433a892d12520a945bd87830e460e8caec81c1169103c61748b7900762ccc5ba867501e22c2c1468183164e21d403f4183830608bc5b9418385d22de4b5e8b7b01e22c2c51d803b16660f340c182e70276509c2bb81b483075af45bd871116ea0ba45bc803b166628ec1e683a3030604ec5ac840f0e525f5a078c0f107c64ff2078c21305d22de459386fb147600ec59983cd16ea19d45b1887502761d9c46788c7112621ac91e8b770ca20b342c58b590a261ca400b96bd295215642ae8b7b2e462dcc21580f12f120e8a109ca3b05d22de401d8b33079a084c34d88751d31084e1748323125e5af4a5488bf25964f4416881f12c2e57749f5816110564dbc3c3403ba9da0ba45bc8b7514762c2c1ea821316f61e0c41f83a316e604ec34781e1081e0c34187824300762c62109c2e916f22c2c17683a304262c649148b2716ea200c5b8421396ea0ba45bc8a3b16164f545938549119e4d3c5ba8b710fda084a176c2e90eea4fba174c92f0e061e045bd82e916c616f43dc8b5885d31e141d1878116f61c2c3818757147624bc59982e916c6062c2de8b590a3209442b88b270a02205c58c89372e450ba65998b750f0a0e8c51d8b0b051a0ba42d18b632f662c9c5bb8823269e07cc5b842e996662c2c5ba878116f61a4451d8b3f16c606a62cb81a88427084c5b942e796b216f45b142df801628ea16dc8552bc62b642e18aba80bb017444f42d9800e29b2168c2d501920b4216bc11b282d0b4e09f87290af21572167c88107f1068e35586a524e1010602081a2847f01349b940f1800e03c40de818a81e3146426282e52b921cac18c853b0dfe001c0f58875059e12542d1950b094e0e340788ea91c8637cc752815901e903c637f851903d61cac18c94f906aa5724209841b009a08fc07880530c3212fc42e8db116e217146c542cf85be0b92160d2c900150afe34781e0857733e467d85ab0b5233fca808cee857308a40bf42b587d60fc454a42b38bd218a444b41a78eae09420c0c38f030106760d3819c855f1a0c3b042ada44a0aae99f81f285331b4c3728532852f0a6443841a38346256a0add3d7152a056c66540af90062b3a008c0af00210a4639797e500610a1e2808030850b05cc46d40998132593a13fc5192e2909a60b98175166d000600097128233000408c426780021ce2132c00112610976000873c84b70004b8442598002241a12bc0010711094e000977684a300041d3424d800212d2125c0010571091e0008640847f00043ea423980025ffa11ac0012c990896000964484470004a5542218002134a10fc0012bdd082600095e8840f0004a3c42058002575a101c00128090476000811c83f3000491341f1800252b20f5c001284907a600088c4839b000493941cb80021bba0dec0011ae506ee52f93db150506b637981ac836b233c4499703043e22aa0d7d45f000d06b6b62840e835720fcb068132835305d414341a7879a0f545da41a582e65aec6644129820e57fc09441a38bc2292c1e38a488167544405940f581ea20620cecce907922fd20ccc33706f904c60f98ace808f1bccbbf88cd10d2233c43c8675243a103c46496ad2dca011c13084f9026105ae386814a8263057c098415b82e6235a0a5c68f2ef1038696b8b90818b041c17780e108020312078c00106dd033622387b2818b1ac41154011802225dc0e690e0815f074c4bb4087810e077c0e981e7204d021e04383872215021e0e381d1205d01fe1e384ae80370f2412c400d87920032008c1c701e1003e1f18234801b214c0dd40058bce11d2001c6830509000600780030816000c0e5801107ae00040d781a5108606a405786eb07ae06941b4801b000e10243c0959d018a2e8c2dc8b0280030f5c00086eb0bea58dc204925d047e56740d7814b1e4e3d5477c8e6b1d5e0aa40ce801a8007001400181af001a05ac04383d70c1201fc203959d000217c453c8a7b14fe29240d1861d0379021e001800d02d600140d7858d00021bac2f880cd2b464974ace808714f229ec53f8a491502068c30e81b52ce103362038004800700142fa942b001a06bc37583690002000c20d85f1019a59643e681990c7e101cace8a7914f629fc478861d02b503361eb8010801b1004002c6690cae06bc0e5800d05b605ac0d381a5019a210c0d480af035a02bc77c8e6b1c2650a4133800502aa1eb447a401b900e00042f88a4914b6295c30e9428801b072c20681cb0dba197c00681a52ad60f5c3bf845c801b072c0d780010dd603341b4800d035606645798f551cd63abc00d942910ed06ae51380930355072e3b8801180021b7432f801082b73d5476d8f391df239ac757800d02b609a417d41bd9df206d61578e12835f000492c41ad800217c4403957304ca2fb2066c6690cae0b5c001841b0199069637585f5047e069492e41ab8dba197c37486690dd61b8c32b86d52ad60b5c45a95e100f20db41c041a380063b942fb8f54815f0aa41568df6800302bc2bb81a3036e068c0008adf158a169c569415b82aa056c72740cd9d66033460088068353000c7008ee50f7e3d520d3c00d1d72))))) (q (q (q (ReplayFast.packedGroup 6 0x2a2c56f833311fa23fc9ef8a6d07d61a5401d82df2a0220fc2198aaf15ba07041d1414b95be0ccca768a53029629b417b8a7710062b6a056c0ad157d052eb5e8339036d02b62df8acc808f1a4c3ae8047015a2554541943312e902b6023865928be0b6a023c14b015a1a4c37986750eba1acc45287932efe5b8c2c8894502321c84023414b8d261bcc33a875d015a1acc45287932efe5b8c2c88210815b18a42d48ada809f17042da8acc800b1ebc3c18004808f052c55f4005907e02b441b8005008e0e8c2d48ad4808f14ec24a804f066623f456e80a3008d013e28c8677009e15941a186230e1a5b6c453886904661cc437886f7048e0cdc540404f84fe10ac02783438b522b42027c70d009d02b60028343015a2afa1a1c5af0297172416f404f8cee188c0a5968d2db500161ad8ab906a20d5c1b18abb06da2a14002835f14d900160278a4f06c62aec1ad8ab906ae19dc24a835d2676229c44883e7064652a41b48004809f0d8c1b68a8515761d441a183570cee0a340278a6d06ba4cec55688a3090258fc55982db00321962027c3ed061e013a1b6c35b003e2ae21b4c2432dd22aca1b1c35b0f022ae21a1c35b15721a441a1435b86b62adc1ab8aaf0b3623245598363107e2aea1b1c7750f5d0d7e1f6929715610d7630c86230e0a2aca1adc7830f5d0d5e24a854a86a31e1455b43438f022aea19cc0c302161eba19ac10b155d0cce0b68ae2865b14ec0db4283957e08e45659501155616a455e40b3868e02ca11cc775036d000e1f78002815b1e0c56284f3158e1e0441f8ac9015a2b0a116cb2d045a2c420bcc7050e4e59e449d922f02f25b34b6a81cd0291066e3148864803f1e0411c88590472066c1ee94e5038a1e140df96a30506002c19683330932007c15dc5b11acd007e00585b105762af46b08007067218a400f94d4866716c46b2432d84720cb4005432f83f20a062528d8e83f316ac140419b87ba1c0c9118727033607e2189c31310b10cb62d581c4864f0d742d685b7195d02ee80281e7017507861e29386816b02d40f0432589262162159c6ab06465e62140c5c5007509f634a828f056509ce139827c829b0a040a682d485bb496c06782dc84cb1ca413243219b5e22f218dc5d7207d0c4e00381b68623094415d430bae3e233a184c7232ec10bb655387811551081e10382ec83d3099c237873f0c1e155c9c241038cca197408181e884af15dc0b28256860b1a249f6862d0609035601d80d5148e16ac51c40d581aa0f043c08a45061253b49fe8a2f07a228c2184c781148a03541e08a33078e4ff451840d58f0229143c18a41148600ec33a86f30ec2233c43c87232bb220fc51a97c5147d006600c80d4852f006414b428780320a1a148c019052102ce00c80b282fb00640be407d803201f2084c0190211046600c8118812f006404b4301803224aa174c0191295096600c825880e7006403942e38032585a122c0190fa1042e00c810a847f00643dd421f80321e9210ec0192bb9078600c8798833700643c7419980321e220cac0190ef1063e00c872e810700643964031803200c2036c019010501ae00c839c80d317648fe4067846a0622028c6f30cea1d7c4668869119e21e444985eb0d1e188c207921d0e1a5ab4b728051043e1acc0af847d0f22221c3f782e3043a0912028c68f0c46052ca8186b280431c8caec96bd0e46012c5a98b15107e2d34010804d8f062d42010c69500961bcc33a803b0b3e48743af8569119e23345a2889310d20082025c007107e1c8cb5e8049866e0e3cbb080cf06cd008628c890e803f0d8c453401980321e0400f8da103c2063c0244019803e36840f0804900420064026801e8033368402580510032138c0f089250b5e248a010cda103c2007c034806700d601b40108007124a16c449a418f8096014400c84e31b4207840c789d10b5e26e2010c0210f0d0136026800682c71d6c128401980d2019c035806d0a1e058c10c950f033600620b1c163032a1a1c0cc870303c25a0c11f8933002e53ca0ccc1e103322494034806b00ce01b41748935003e16c4024419982c6007c00381952f6606640b142e980ce01b4174850e82c7019c036850f2a02058c3c3419b803e01a40338051009608640039469275506662d18194831f007c0cd8049809200ea090c6732fc1013e321951e809b013c0268723024102b62cd88c88043013c026871d0722066200fc021003e02b4184818f009601344a8975911cd02b60568911060207120f0c04b009a06fc18581e112a10c2e034806704310c2620486ae815b02b448c8301920216ac47d41e1837e2382056c9090f06243438f89050d1e1d74027804b015a23b493786a906020c2c474830d053a24540f040ad80d601b418488f70cea01a4033804f009601342a086af11de101c1fe83c7015a4fe2184c33f0e464c8a17dc683054a29b217ac6932f490bc65b48b6b0c522d92176c88b03e90ba602580510c62486c0ca42e7866e080a166c3a318f629fc00385ad16510b060ef81d921ed09c6355928a843f09b413886b483a316b466541b5843e014a0b6c837036a002c3c08ae503a20b045368a8b051e0fb40b694e5153a146456684812fbe2b74909867715bd0b0641b81b50016240408542138a321ca40e541d1858206d20b6c1b500160ff456f801702d9) (ReplayFast.packedGroup 6 0x30654883cb15f9013e0278ad701821e0456c404f81822b643ac804f15aa2b4c52880c5157a1c840c488cf269e0b9c0988138831348941738138818b03140cd81b314d9060e0c494dd0305066e5288ad3009e2b540608ad903360f2c1e881a51511066e187819b159d06ce5288ad3009e2b540d993d502720f444bc82ab159d06ce0278ad515a61bcc528867915120f2c3b088cd10d2060c00140c595a6030456c869506850306027804701822af42d8800281832b54385877501822b5ca72801f2f660f04544813905920ce453640c18eea1b1a027c0c1008e000c2d882e51579011e0238a510b462b5c00180c515aa163437993dd119a21a44678879009e2b645698183157a0624b068aac83135b2c567418384d62b3a062c04f008e03063c18ad8808f013c06280470182000c3ad82510b0903060629745008f013c00180470182169c56540c1809e011c2c68003031204e452f85a30182060c57f8aef0462106cae44183919e4d3c577974f0111011e0c48139009e000c2c68783008e4f6c467934f036616a40c181f30b4e2ac4b068ac08307060c55b960d158d06ce00185a7158a58340d8c5a91569011e52c8a5b2a02293c2798046834b5d1409c41898006168c0278b012a0216a455c40c58b4603140278b010312540455c40c5818a1ebc0d881a5018a000c2c681b3036a169c14141b5879614640da85a9156d06d639086f3281e233c46688930b5221a431d868d0d422acc4878ab48367031400185a9149d06c63c180c5009e000c2d48aba834b03140c48a8483431e0c54841898b52000a062c0c5009e0616a808a94818b163402781850312000c1e5950115fe503c3a488cf15964d3c28c82c7018a4ddc57793ff04a204e20c4d50114bd061602781850f06297a0c2c04f030a1e0c54a41858b1a000c02781850df215cc2d680d52a02245c03a813907220cdc944858e830b1e0c577404f809e000c3ba85ab151216e406a92c9036d013e00185a3009e16ac56b404f809e05fc001877514a22ab41e582fb0b72035408581b68307169c001417f8b56000a09cc1391506000c2d58a748273060c53987810f062a040018a7d059a15a409c921d02fd04e6001878102722a020c1c7810f0629d454082cd14fa000cb068a710b22029c0bfc83f14f505b60038b09164a2cc45b282f101520a349ff87fd00dd05a6128800a81e3178c078415d864a0b3a0acc6f51bc5054611a81b4829f1234a65408d811a002a081c66d0205044e28c82d281db07fc089402b81da00aa035c06b10c501b62bf858100d904d6a198afe823f1b6408f40fd82a2203a06dc6d106f1032e160912703ca437a038c00f1d5a01c40c28e3b00e23b640e1866d0cc21d6c2008f63060e3c941758b1302ea2c5a038c75b1c7619b4330840b08063d8c79283071ea6076c17583a51625003e03880cb03e2003c201825e819701c4af0800f07c6001a007c0712bc2003c0fe81b103e2053c003400f80e257840658ead222a07c4104800712c2517c00780da819701c4af09423019603f4003945f001e150406dc18101b6209a07ec1f10c5a1b6c7b18e871ea658ec09a81d702d1032e03880fd02b207c4065818482b3578400381ed029f05fc1c782c4826b069409a414b850a5e7c663413584d22db2038c0ef026a100c038820d03423eca09ad0851f9206cc038840301dd03e63b892aa81eb002c01d40f182ba03e440c40e3800e119a062c0e3018a03c426287570eb60fa40208f4f0eb21b943698495062614eca8585351caa380c253815900c603d47a540f18532038e3ac87570f921d6418980c58eb21d5c3fa8786818306ec58040ad815a07740ec9022815b40bc0f190e08127023400187830f0220fc01d80ad05c2024cb0680c12b6e4d1c071941f05f203ac06283eb02690306390877f0cca02340018781007602b417080930a32021c201840b27a24b2c1dd81710182087417197ea818319941dd8003019225144c0902d05d64472049d60d0e424a8c9bd883f0126146440a855c8127062c08d818901260cfc390851903161dfc33186650caa20fc951960d076e091c20180bb0b4a14a4296827f292212f2056c08d00761c849ef8c250b865834608408d8006060c003400380320234390875905ce000a046c0ad05bd006615e80030076517c16f400382962a2c1998adf0cea05b41c6800314da00641528ae48033052c545800314da29dc19883330df605b41c68adf0cea006416f8721038203c200cc14b1516000c0608a6c800729dc1998adf029605b41c6808d12f2233c43c88930032192c0018a53052619d43c1926f0746090cb7492f315b9023600c864b0006294c1998a77029605b41c68a8b15be19d4572897929522b74388808d00760b7c19a9539029d00660018a53066629dc0a5816d071a2a2c56f867500322b9434889790d76233c1f794a900760b7c56e83350ea62b3200cc14b151629dc198816d071a0ccc56f8979118e48f410883a88007000c572801906875af45364019803203540a58a8b018329dc199836515bd00660018ae502962a2c146816d071a29dc56f83330e9e002ca809717155e29b4349830f159a120c0608ada8007052c545828d066629dc0b6838d15be19d4348922500060bec463803b05be006419a8acd2dbe2b72108c14b02da0e3439181c18296)) (q (ReplayFast.packedGroup 6 0x34037803300ae001c25280d3001a01bc019805729ca022c1e283310e16205c381800703161e143ab86912a862cf458b85b116ae146408985710a0202840dc816c8143146438180070eae1db40508151020902860039341025e038a045c0070b722c9203ec15d16cd01be019806f00ae363c0e0800c80df0034069870b0d22015c019800700fa01bc1e281f918e501f60fc8cc280df001c01d85c50a06550a02bc703003e00343ba80c3001a1dd43c2875700ae0c4c03e8729028e081c0504057801a1dd4a2f81b68037000c2d58ad2801b07140068781152a1d54069801b0272015c0a687af0cee1e143ab8aef00de297c1f3868915b2000c24084f704fa29b4149979306465e44355836b060901be57785e9026a0cc437b8755122e0f0c49f81f30116035c037880d0b96115c4418315062e29b408b8385108e0d6409587bd02f220b457a83f70e1a05ac21681770d9e10c428b4057801a1e0457d401b8f0200340018ad90eae169c007c2510505003600687811b7e00343c08d95038a335c0a6800f17c206a400d868f0d2635dc6dc84931a89003e0e28057001a062c3c0815b0076335c007814d092a1d5c1f38129078a21641288c8a80af00343ab8169000d003e3c281c5001a015c0c5800e80af01f4005400f801a1e040e284030f0a25ec6ca8dbf19ae102c0a6849500764b2cb2485c31a8a003c02b86890566259a02bc13102ba18e2007c0ab19ae2f84a10876b07920382006c14d0b3a1e040e28757014a1a14054800f19ce0f2414680bd0eda1dc405f8da501c200340ba81a9000e20047e0868d056e094c1148056817f07143c08ce7029a0a9c24a875704b61a340d48da4817b02940e28781001e339c1e482a7029a167424a80bd2bfe5084b3d80bf225a05d46d240bf8f020f940038087171902f605281c50f02003c67383c9029a02a42ce8fff07ca100c0038fd903fe2e32007c14d014a02a4153859d0f021254069878509ee003c0f680fb017a1854b3080bf2bf640342b48d7c817f0294153814d092a167405484f7001e03ec05e9661038a065c3c081c51f9206bc0ad40bda012468c05f80bd00f2009c11d40fb838a069407d8197835e062a07dc1a50a32065c0a684950f0203ec28480d3014a071416381a70c461ab46cf81a91135069e28c814d092a1e0428482c7014a0a9c3e680a9038a1e140d3815b0c723f2a0d3c78501410696052814d01a6167427b80a9001e07b43c081fa832f029407d814d092a1e0428480d30b3a13dc054800f03da07140d386190c46065ca0181fa832f367c0cb889a81f71dc43b680d3029a167427b80a50152003c0f682a70f0212540e2875701f6096c3468cdb0352366a07dc14d09ee02940548781038a3fec1e483cf199631442d385ad034903860ad818b04363f22007c1c5029a1e0405280d301c2069c27b80a9054e167424a878501f60f943b88403000e062c0f2800f010e08b207dc2a9054e03ec05f9661128247da0d3c4f701521a142ce86b9114a213c3fd97bd093e332c328978281f708a4154868120022504afa40e18c3218a43118dcb1b36336c0fd94032dba06a2052c14d0b3a1e0406981e301c20f940e88689034e07ec15c86290dea13dc0f680fb2f2e029434a8833269e229c46086b904d60c349f68c2283f71f746cd41ed8cee1bd431480fb2f2e19243a541e59b3616b45c141d18f0203843ab8bd70b4e09445e640e183c61e0400380e1162216b45eb40e187ce001c3c0814d038a1e140ad818b01c2074459c40e1800e13dc24a80e116de31fc0ff83c52212337489440e1800e13dc24a85a70b5a2cb45b083c50a3244a428482c701c244bc17c95f483c71e045f98da503c6001c2d68b8c83c70f9c9fe41a59982517c59c414d8f021d740a682ed034a001c5a18d050b5a34320d2c14d1a0a05343ab8d0d0b4e0c420a6c14d034a369457d800703b72e340e6c5ad1b7d053634387030b4653941bf8313002e4f2a06bc33103e60a341e1976680df1ffc9a785e9051a0f0c2ff93ff26f201bc35684972f41034e3c0878501a62bfc3c283a30b561e1456a80d3829a035c3c280d3059a1d5c0e68b6b0b7a09445ae41cd8f0a05341d185ab029a1e1406982cd0746517c15d405f820e12b402f41a58b465eca0a6c7810f0a369c06b8b9101a60b341d1945f0b4e361a098d13522621ac488f40d78f021e141d181bf19a5034e3c283a30f020d240038cd2814301f4960406b80fa1c6c20481d9042a085c37f85770e9a1c6c433806b0dda0282067c7a9000501f6069840300fa53943c3407d81a6517c0038003036a102420181d90816085410b80d709260924394895706f6059c0e6813105e6033c1a08a6d01fa0b2c03e82eb03f6584c0a6869914a216ac52f4131834a04c433387d681af517c06980070f5d01f606b807c83b30764003838f03b2001c20193fa83b3000c0ec8147036d0766a8081d9028e0a0a0ecc5af0b4e2ab20ebc6ff04ba1c74133874c8387035453692230569070600381f88377167c06a41b5800e04e20a8c6ab02a20a420d9c3412ea102b605681e503ce077c80f41a58e5250bc1bd419ba32e463c1a991d6831311545748bdc821b043472b406980d236048b7417f82fe34d42d38d2882ff16bc2d48d6482631ca494240c5818a297c02780030b525c72062c17f009d) (ReplayFast.packedGroup 6 0x23c04a81c3100623e2036c01f012d0026194832b00de01b420386ff254e49dc00785190492002418f41678a3210f40a741238236048c0b3837712ae53420b7c1d32eb505b620c952082d301ac007415b852e07220acc107001d02ae39180aa82a707bc9bd413583de0b5a096c7291069045e19781db1b490406067812c8143036405040218042040203ac3cb0e49008601d80d501c6045c2d4802080cb24e43c180d5009a2d1401d8b4f02de2d440b4859f243a01d2026c04d02c62c8c5a7804d02d206f4a768b5116960ab4583404d82d224e403286f30099019649c8b4f007605a40e888cd10d201945a2878316a24ba43118075907e2d32032c8c7247a2cbc0328b15051e24e43ac825102a62c8a032c16912722d3c33a8759165e00ec490891f05c21e0c5a886f303a2233c46688c710f221a409a92e9168a09445a38b230b220cc41e38075169a1a3c90e82bf081e0194359856d0ade098427e938c826b24e43c18b51169e1864311813480eb2cbc490816929522c1c91280751695054e5a38b7701a904d63828b4c801f003c14140b58d164ebc05a80308047035409a85ad0005003e1968003004654040958ab50f0619d455b86f3001e1d84466886904d62ac2095c5af0005016e02d800281cf4d849ca815880b7039c02d818481cf016c54a81a1150a2a24095859100b62a540958a8f107e029c44d400f8006003c5568759002a04e438383370426060c141400f802a04e400186f30b225dfc2d488cd10d21d64558826b001d01661059358802b01641e38015113620fc0ba8a890b56006202cc023033900b60ad80fc804704d400195010b5204a200ac623002a039c0ba802307060d341a796bd026a000c3008a6d03da00b40a385a7025d00b609580d503160fac0b6907e8047005409583310eaa1c34311868f0bd61bdca7088b92dca090c45d88b1085604d400185150b5a0a0c94180d4802b1bdc33a83c700060054b7288bb0f2601643af4015878e06740018759002a1d3c38686230d1e18041a480410dee0f041c1834d069e0d2c3918197061a103401182430396103c1bd81ed0b1a166c14986a905a2054c126802c804749bc1bb8a6d02c207640118276832f19d4311868f0d6a249c453858d032d072e2f5824306ea181c0e5888f0a2622c20f6c20106ee09cc13c90a4833b1cac03741978e9e1c3431186f710d24fcc1198513173d056e09785bd0269039e395877500dd025652881310b2a025205bd4ed009301bc1d1800d2a022f0c2d480e6801b01bc00687230746576460a85a91851003639182a7061e012405b8119033a003205bc2cd07860f440ad4049907e01240cb830f074619e4166815b100602dc4bc415b82b6057c00381c7257e3784b3f840308024dec04541978746012416681ed03e6071c1f594d3104621e40cb87e883e7001c0af41ed861e19e4b188803016f233c43c950105ea351a024c723009100f61d180b72a0200f20f2c28f07da1a743bd40b7816e361a0f1c33d0676087c209830083a300ec0dd977e838f02945ee41c5879a03520e1cad3023a1654551416f8ad202940b741a7834e028a0e0c0e526f64b0a016c02d195a329c2d58ca883734edc31088cf083a5f6a092c33d024900b66539501194a16a46544025805a00940a2896a836f153c01d8d8f0b8634fa0d4c17f046d039614e80e4834f000c2c8804e8183542c05e4035806a0bba006c00d018100860068020834b0034278419d801a0672020c00d008104ee006813a806f003401b419b801a254a0cbc00d04c506260068968818f0034063417d801a173a051c00d014505e6006838c82ef00341de4127801a049a0bac00d2a4905b600696ba82d700349ba4169801a2d4a0afc00d15f9056e0068ce882a300346de414d801a27da09ac00d15ad04c60068a5c825f0034564412b801a2a4a094c00d157104760068af8822f00345b64113801a3322082c00d1b8904060068b9281fb003458040fb801a335207cc00d186d038e0068b8a81c3003460b40df801a360a06ec00d1aa9036e0068da881af00346d140d3801a0fa2062c00d18f9027606293fd0139031606281d303be4422062d161038e449a04ec19f010e06fc0f8809d001a1c8c31d967f2bb20bf40648040813b48540068041033e021c0df81f1013a19743328293052a0894206952d05a9027600695270082067c04381bf03e2004408380c5129a034c0808323065203740e1809d01ae195435184db05ba101c06d878700321c74034817d0155035e006830d008204e41258aed01fa52f41cb849c81a70034020894d2a4e04e420682d105aa03241c1839706e60dc40e18617093a062437b843a818b06fc04380df020e0b6a05fc3990fa6103205ec00d0b49023e0cd856a80e31a6c038406590d221e44498683051a1e5c3a7868f0e1a188c15f963f27e605acb7287310bde0c5418b8411011e162422c815f09120192055c11d2d1502560628a4c80bf017c04a40a98b3e1d92052c3a301a603540528b91004216a45b540a587461dd466940a1892200c2019c5db0065022e42481e703a640d2037c00d0f0d015e2a8826480671764835401f801a011c2d2400d803e00cc00687750626022c02b801701f1015e0198057000e0034252806e8117003403785ab0066015c003800d00de022c2dc8b308117))) (q (q (ReplayFast.packedGroup 6 0xc8c14980470ec6233c46688931166144c16788310d564fac394830301b2090c12782550c1610ac2ac856302ca05140098290807307e45b340378eea0b3c01080330076035426788cf269e53b43ba81f9161200dc2498b67037a334cba78b64806f1dd41894033807616ac592402b8cca0a8c0818290804305ac010400da57e5a540158a6d1bc200cc00587830e465d1441f967f07820f6c1d98039006e00345cb4037907e1dfc3ba8037004216dc07040378cea167c01b80a92c82233443481ac807303e4608809317fe0e8c60e8c3103aa25e201bc0a70b6e2c6a019d69500561c8c08c82d8804f29b40be80f9004e3092015c0330056100490a40338056100401984a90056101c0bd403380125d14003402b806e002c015830f05c21c8c01c95d90efe20fc332804329da0cfc1db92c3038205041fe8049280e01dc01980f5179217245df4049858620fc39195d905c2024c0199487196900ce03482eb00660c6c81e4039807254441a2872307e9010e170800b00561e0c05b9745061e001ca76808d012a04c452780a714ad00e6391820f05c220fcb4b8626805700ac1708037037e0cfc6f081c1011500de201967e805700ac01b800b01aa00ec2cf86750e461e0c05286f32bb21d7c1858064806f5d140469501001619d434a8007036a1bec3c194ed034e0c7494d88cf10f20bd455b8623107e2aca015c775004254049649745000e04a4095812e80531d64055402580d65c4200fc7290049007628e8124803703340a4400b803a007c005801b0399009e2c8859900050076005801f0b7e16b40df81b72c1a35c200dc00b0b8a007a005c01f0016009c00d9501003a00a4ba280070362024a014c06b0eb200a4128802b00310076013801b001600741e0806b0031006e005802728be009c0038afb000e006a013c03b0016045cb06854e8017007c005803b0b4e2d6a005c0270642002a00ec06b0039007e00f8519005200e46d28037198e06f4964816303d653b45ee8d9916d231e43788bd307a20abc467934f27fe5d3c2e686192f1500de6d283a1006e0944a2f869b16d22b4c1f7814b1d3900de6d2802918f20f1c1408d8f006e231c0f28c27021616d469a403995a600a400f851925ea31e437d878317ba363c39484cf0c76233c466883f0d1a224c4348d9d2a0a55cc6cc401f9aca363c00f817e806f00a49b08d98805724f41e383cb17490066b8b960d028e5c440fa9727013201e400c83fd039d00a601580e3005206bc08e402b81ae16b40a8402981ae05442d380de804f54040d4401f8a7654041904019803a1c843bf86a92c1a006441f8775004e00ac9bd801f004200ec3a780b10f0602fc0e386f3005213cc5c28b1d161a0a2c34182af119e1324b704029816214ec8b2905f23ee246c02184d123da154c938844d217a43e48f480390052055408a805d08c20444076951304de46ea015c0270e421dfc354960d003206fc04980b1005642f43c1813d006e054c048972521f2044403d8736806f417c99e84d123d900ae3c180930162009c00c971109e62f742b287210efe1aa4b068153012213bc27987210efe20fc28c8947098600dc68b80e71a21009e390877f0d52583400c802b004e024a015d37b003e0132013d60d0e421dfc35484a12c1a02c441f8783017e15942068383004e176c4a185d317ba352c06e870d0de61cd2013c7210efe1aa4b06801d037e02c441f8783017e46ec8fb916523c603dc13785d523ea149c85e803923d205542308027136200ac4be905f01220442013c26f01ee06fc024804b0c4626b4971401f82de45840f39038803b009c00c960d003a1c84048801f107e59fcb88819303222052013c019003a1c8400f855d023659fc390960d01225c443f0401f8dda14849de96d6803b1c843bf960d107e032400e801f004e0ca4041823d0e0e04ca00fc7210efe03241948407003a1aa43328019107e007c04785190aba046c0c3951107e5023e390877f0192020e2bc85750329007e06483290259006600c81f5028e00640fb801f12c2056200cc63b00321a9c0db401f8e464e3a00cc09d0eea008431d86a700320274032883f003e1dd4010803b00db19d446788792f5a188c2d48b66808f04ec06a401980321bcc00fc783038d00663ba81d10041002600495010032544405983470052011c03680bd003e020c180851b084a4fd412c816d0db21a842618451018101b600c834701665444004950100da020c047810f290e05b4376938b013d023e00c9511068e01b404180b300521094be3962c80db006400495010146142406787232a22046409c91f521a625741a9952d2345011e00c80b32a220024046950108165c5c31d86030a3e04f42038663027205b402385d126d60654b31808f0201011e05e801f02ce065200cc0092a02102c0079717094100262058407001201b40078519012e011c03780190dfe15dc670852f084e4caca7c95210bbe517c020409780da003c203840b00de006437f857719c202f413a85d080db0024059806d011e02f4172806e811f00a4a8980470a1610940b39521097501b600480b30052146c1a3951100da023c023814f034a1b7a047c06d011e29b4084806e811f0024059806d005a146c203806f003e1cec110827b011d01b6004840b00d9023e09c808f14a202bc569408f8272) (ReplayFast.packedGroup 6 0x5c0ec80030302001a00bc40324464854204800927a2048ca30400587b20012007c45f0819002e479940711ca1032004c00d00de4bac90c80090802003426b813504e20b3a004d3d5000b001c001c00b000a003c17b8002800b000ca2f8003000a0bdc02d400587420042001c01529da0054006806f0006008400a4003800629b409c801d002a003452f880315dd000e00a800d0006030c94684010011000e00a800d002e000c0028abb155216a40274017802a007c00b8021837a08e200bcad50b7a171400b803c803f0054006819c803b007400a800d01fa000c2dc8016803b0054006802c802f4b2400940118316000600b80130002021c01080bd004a008c00e80150e0e004442c82cf0a324db410185590962078c04d820480030094011801d002a1c1c00b800127be007c0d595d9110900860138011002e004c01080ee804f0074008800f04a20052012c7290e462162011c01d002a1c1c000801100ae00a442c401d801a216400b8013003a0cfc94e85010542021c01581c0803b146400b800100260a74961808700461b642a98535259e068c05e84b100e5005e00b84032429005e017801480231d6c3728015004a0044009803f0eb20b3c01284d9004a13b43ac86e50db6004c11388590ab20074005801700bd00963ac866b0cc21d6c0008063000621d47528859059e14ec262898b09c2154c75487f31d1a03c424a801d817a028c03840118e0e043429a8533094e02f2000c0250022102c9e88001002a00740098409015a03fc72b925d06c24b3c08f80bd084a02d4120402588060042000c75b00264a74975865d0cca004400080ac80470cfc96186650cde039414e810309c100661f183db0029004600881f50025005600a818b002a004c0128019033e00860f88086803300640128015003f021c00940198032009408380d3054e03bc01180150026100405e822b07fa03a4075826d03be074c7dd9077003e0ac4079815702d6009c177803100160504042803508c600840a683eb271900c608285ad01b5009e24a84a7221a10e4022910e804b100c0118015002600940ee81e7224d00960118015002600940b080ca804b008c012902d01fe005410c40258046006400a801303be032c82e8f3b04122602011c179002a004c00c85ad00460204062402387a60f140894021804203ea00fc021002a004c00f8023004a16e46654025802616cc193960d1971008e00a80190042062c011801303fe449c201910a8047008400f801500260fac2db80232d7a540460740238042005400980190b72062c2cf801f0e9e20c44f289e1185a0b3c0ae86ab1b3e008c6d380510015008e28c8729072e1bfc1aa82e50aee06cc22180c100a60a1a010c01f18e600840498179003e005400986fb1986365419883ef0c8a1c440ae8d8c8043008400f80150026330c6398313089e5af46124021803e006400a801302ee330c0b88c731abe0c4c19886fb0b921d6403a8127179e088c01383650015007e00c80150026166400f8021012616fc6338cbb089e5af460e4021802a16b4009401f802a004c2e2801500321664009800b0cea00842d68c8b0df64e7c2df88cf119a231c6bb889310d248f428c801f07462ddc325815d0e52243c6dc401f802a004c00c81730b32002c01085ad191619d42df8d770a324e7c463886b119e224c395801f07d630e438e831900fe0b3c0ae82890c9619442ac8db9008e1b142c540218b5a335a00fc015002600640cd859902e6078497d88d30ca636c200cc00b003204e402d800f002a004c1b28a6d000616e42d6971715b100660118015800e003c00a8169028e07d4bfb8055002e002a00ac015000e002400c8002802b002c003800f008206d4004805b078e00540af8519031a0d5417285770dfe57240a180bd0182104c0ad4019800e003c00f800702d2006200fc00702d2003c01281470e5210341ca8393003e034409b401f800e1f2a009c013003e2e0c00f801316de0084009801f00662e24018803b198a233c43c85a716c2094403184ed0242002a019c01f00262dbc3008089007500c6009801f006205745c44031801600ec009801f16de169c00f801316c200ec0108b2d16de1644018801f002600ec01086fb16de164418e88cf17224d3c00f80132b92106ca5f8b82806300ec010801f00262cb434786750df61c34053921d0c4615a402c81b91705007e010800b0f060294379803b2a02019441f806d03a1004e01882f7002607e4598401380760084009801f0b562c5c01982a4803f0714010401380420714018838f00761dd401b803910621ca400f97610366004a01cc02126c2018201bc031045e00e2009c8cf1126090c3ba86970e22182c21582cf05d2063c17f80d90332004a018c77503f200c4300807c806719d40054031807600840dd803b0072008401986fb006e010c06387630b6a01944678893269e233438886970bd607e43ba874f16622c24418833128b21a0c14688b3162e221c289847d00260a6c14f80490e5210ac221860b047e00c4121864680931a5c388801305361ca40fc803328d2158c0a280a1083617fc5b240138d561ca4023855909d6158c27081651b86004c1278244808f1aac215843f0c16090c122404380721c4434b85eb03f200dc01080330df600ec3ba874f03122cc41989459162e)) (q (ReplayFast.packedGroup 2 0x6c3a1400d80060bdc003400180020016006806e8003000400284d7017222543ad800509ae000408d871d0026000c19f80170012003400f827903d2008405d8023003a183465a402389c60b3a010c13509ad007e3ad800509ae095c1cb833f2972075a00ec0bd0956019a000c0050001005e20195110012) (q (ReplayFast.packedGroup 1 0xc2429c83668013001c00c87f4800b0054000c75b0012005ca76833f0002544490a922324fa0a8c006800509ae225438e83970236002c007813f0332) (ReplayFast.packedGroup 0 0x1800127fa0012000c00700020042003c00907fa001c19b806f0c76)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok31647 : (runProg 6 (evenMask 217) (s31647,get4 s31647 0) p31647).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit112466.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H1_R1_H4_R1_H3_R1_H4_R1_H1_R1_H1_R1.H1 := by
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
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z13 := (m.upC 0 0 [4, 16] (by decide))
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
  have Z143 := (m.upC 3 0 [2, 1] (by decide))
  have Z144 := (m.upC 3 0 [2, 7] (by decide))
  have Z145 := (m.upC 3 0 [2, 11] (by decide))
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
  have Z186 := (m.upC 4 0 [6, 0, 12] (by decide))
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
  have Z242 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z248 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z249 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z250 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z253 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z254 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z257 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z264 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z270 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z275 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z276 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z279 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z280 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z281 := (m.sepC 6 (by decide))
  have Z301 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z302 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z303 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z304 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z306 := (m.lowC 6 0 [7, 2, 14, 22, 38] (by decide))
  have Z310 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z315 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z316 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z317 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z321 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z322 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z323 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z327 := (m.upC 6 1 [14, 22, 38] (by decide))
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
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z427 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z428 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z430 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z464 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z466 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z526 := (m.upC 10 1 [11, 14, 42] (by decide))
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
  have Z577 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z580 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z581 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z589 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z590 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z592 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z602 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z603 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z618 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z619 := (m.upC 12 0 [4, 28, 44] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z622 := (m.lowC 12 0 [13, 14, 8, 28, 44] (by decide))
  have Z623 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z637 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z639 := (m.upC 12 1 [14, 4, 28] (by decide))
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
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z705 := (m.sepC 14 (by decide))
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
  have Z732 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z733 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z736 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z742 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z752 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z753 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z754 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z755 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z756 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z757 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z762 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z765 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z767 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z773 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z781 := (m.lowC 15 0 [14, 13, 11, 31, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z784 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z792 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z851 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z954 := (m.upC 18 1 [16, 22, 26] (by decide))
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
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1041 := (m.upC 20 0 [16, 28, 52] (by decide))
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
  have Z1099 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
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
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1134 := (m.upC 22 0 [23, 18, 30] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1143 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1150 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1152 := (m.lowC 22 0 [23, 20, 18, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1178 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1208 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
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
  have Z1289 := (m.upC 25 0 [24, 27, 29] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1300 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1308 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1377 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1410 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1417 := (m.lowC 27 0 [26, 25, 31, 11, 59] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1419 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1448 := (m.upC 28 0 [29, 30, 24] (by decide))
  have Z1450 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1459 := (m.upC 28 0 [30, 24, 12] (by decide))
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
  have Z1526 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1537 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1567 := (m.upC 30 0 [28, 22, 14] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1576 := (m.lowC 30 0 [31, 28, 26, 14, 62] (by decide))
  have Z1578 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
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
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1700 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1738 := (m.lowC 33 0 [35, 37, 41, 49, 1] (by decide))
  have Z1740 := (m.upC 33 1 [32, 35, 41] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1768 := (m.upC 34 0 [35, 32, 50] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1793 := (m.upC 34 1 [35, 32, 42] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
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
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1888 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1891 := (m.upC 36 0 [44, 52, 4] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1907 := (m.upC 36 1 [37, 52, 4] (by decide))
  have Z1909 := (m.upC 36 1 [38, 32, 52] (by decide))
  have Z1913 := (m.upC 36 1 [38, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1939 := (m.upC 37 0 [39, 45, 5] (by decide))
  have Z1942 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1952 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1964 := (m.upC 37 1 [39, 45, 53] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1967 := (m.upC 37 1 [33, 45, 53] (by decide))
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
  have Z1978 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1979 := (m.upC 38 0 [39, 36, 46] (by decide))
  have Z1982 := (m.upC 38 0 [39, 34, 46] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1986 := (m.upC 38 0 [39, 46, 6] (by decide))
  have Z1995 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z2000 := (m.lowC 38 0 [39, 36, 34, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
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
  have Z2040 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2046 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2060 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2105 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2123 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2163 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2173 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2174 := (m.upC 41 1 [43, 45, 57] (by decide))
  have Z2176 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2179 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2197 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2200 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2208 := (m.upC 42 0 [46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2282 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2284 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2299 := (m.upC 44 0 [45, 46, 12] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2350 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2351 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2352 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2356 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2357 := (m.upC 45 0 [44, 37, 13] (by decide))
  have Z2358 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2362 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2363 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2364 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2368 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2391 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2398 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2403 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2405 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2406 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2408 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2409 := (m.upC 46 0 [47, 38, 62] (by decide))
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
  have Z2425 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2455 := (m.upC 47 0 [46, 45, 43] (by decide))
  have Z2456 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2458 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2465 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2467 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2469 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2524 := (m.upC 48 0 [52, 56, 32] (by decide))
  have Z2525 := (m.upC 48 0 [52, 56, 16] (by decide))
  have Z2544 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2550 := (m.upC 48 1 [52, 56, 32] (by decide))
  have Z2551 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2580 := (m.upC 49 0 [57, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2636 := (m.lowC 50 0 [51, 48, 54, 34, 18] (by decide))
  have Z2639 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2667 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2668 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2669 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2670 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2671 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2673 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2675 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2677 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2678 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2679 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2681 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2684 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2691 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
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
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2822 := (m.upC 54 0 [52, 38, 22] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2844 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2845 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2846 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2848 := (m.upC 54 1 [52, 38, 22] (by decide))
  have Z2866 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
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
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3000 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3001 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3002 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3010 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3013 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3026 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3027 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3036 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3066 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3072 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3083 := (m.upC 59 1 [58, 63, 51] (by decide))
  have Z3084 := (m.upC 59 1 [58, 63, 43] (by decide))
  have Z3085 := (m.upC 59 1 [58, 63, 27] (by decide))
  have Z3089 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3090 := (m.upC 59 1 [57, 63, 43] (by decide))
  have Z3091 := (m.upC 59 1 [57, 63, 27] (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3110 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3116 := (m.upC 60 0 [62, 56, 52] (by decide))
  have Z3122 := (m.upC 60 0 [56, 52, 44] (by decide))
  have Z3123 := (m.upC 60 0 [56, 52, 28] (by decide))
  have Z3136 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3142 := (m.upC 60 1 [62, 56, 52] (by decide))
  have Z3149 := (m.upC 60 1 [56, 52, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3196 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3197 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3230 := (m.upC 62 0 [58, 46, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3242 := (m.upC 62 1 [63, 58, 54] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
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
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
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
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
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
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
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
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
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
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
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
  have Z3839 := (m.bitC 56 3 (by decide))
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
  have Z3950 := (m.poolC true [49] [1, 2] 0 1 (by decide))
  have Z3954 := (m.poolC true [50] [1, 2] 0 1 (by decide))
  have Z3976 := (m.poolC true [13, 14] [2] 0 1 (by decide))
  have Z3980 := (m.poolC true [13, 21] [2] 0 1 (by decide))
  have Z3982 := (m.poolC true [13, 22] [1] 1 0 (by decide))
  have Z3984 := (m.poolC true [13, 22] [2] 0 1 (by decide))
  have Z3986 := (m.poolC true [13, 25] [1] 1 0 (by decide))
  have Z3987 := (m.poolC true [13, 25] [2] 0 0 (by decide))
  have Z3988 := (m.poolC true [13, 25] [2] 0 1 (by decide))
  have Z3994 := (m.poolC true [13, 28] [1] 1 0 (by decide))
  have Z3996 := (m.poolC true [13, 28] [2] 0 1 (by decide))
  have Z4008 := (m.poolC true [13, 38] [2] 0 1 (by decide))
  have Z4020 := (m.poolC true [13, 44] [2] 0 1 (by decide))
  have Z4021 := (m.poolC true [13, 47] [1] 0 0 (by decide))
  have Z4023 := (m.poolC true [13, 47] [2] 0 0 (by decide))
  have Z4024 := (m.poolC true [13, 47] [2] 0 1 (by decide))
  have Z4026 := (m.poolC true [13, 49] [1] 1 0 (by decide))
  have Z4032 := (m.poolC true [13, 50] [2] 0 1 (by decide))
  have Z4034 := (m.poolC true [13, 55] [1] 1 0 (by decide))
  have Z4036 := (m.poolC true [13, 55] [2] 0 1 (by decide))
  have Z4038 := (m.poolC true [13, 59] [1] 1 0 (by decide))
  have Z4040 := (m.poolC true [13, 59] [2] 0 1 (by decide))
  have Z4042 := (m.poolC true [13, 61] [1] 1 0 (by decide))
  have Z4044 := (m.poolC true [13, 61] [2] 0 1 (by decide))
  have Z4045 := (m.poolC true [13, 62] [1] 0 0 (by decide))
  have Z4046 := (m.poolC true [13, 62] [1] 1 0 (by decide))
  have Z4047 := (m.poolC true [13, 62] [2] 0 0 (by decide))
  have Z4048 := (m.poolC true [13, 62] [2] 0 1 (by decide))
  have Z4050 := (m.poolC true [14, 21] [1] 1 0 (by decide))
  have Z4058 := (m.poolC true [14, 25] [1] 1 0 (by decide))
  have Z4077 := (m.poolC true [14, 38] [1] 0 0 (by decide))
  have Z4079 := (m.poolC true [14, 38] [2] 0 0 (by decide))
  have Z4080 := (m.poolC true [14, 38] [2] 0 1 (by decide))
  have Z4088 := (m.poolC true [14, 42] [2] 0 1 (by decide))
  have Z4090 := (m.poolC true [14, 44] [1] 1 0 (by decide))
  have Z4093 := (m.poolC true [14, 47] [1] 0 0 (by decide))
  have Z4094 := (m.poolC true [14, 47] [1] 1 0 (by decide))
  have Z4095 := (m.poolC true [14, 47] [2] 0 0 (by decide))
  have Z4096 := (m.poolC true [14, 47] [2] 0 1 (by decide))
  have Z4106 := (m.poolC true [14, 55] [1] 1 0 (by decide))
  have Z4108 := (m.poolC true [14, 55] [2] 0 1 (by decide))
  have Z4118 := (m.poolC true [14, 62] [1] 1 0 (by decide))
  have Z4119 := (m.poolC true [14, 62] [2] 0 0 (by decide))
  have Z4120 := (m.poolC true [14, 62] [2] 0 1 (by decide))
  have Z4122 := (m.poolC true [21, 22] [1] 1 0 (by decide))
  have Z4126 := (m.poolC true [21, 25] [1] 1 0 (by decide))
  have Z4134 := (m.poolC true [21, 28] [1] 1 0 (by decide))
  have Z4142 := (m.poolC true [21, 37] [1] 1 0 (by decide))
  have Z4154 := (m.poolC true [21, 42] [1] 1 0 (by decide))
  have Z4158 := (m.poolC true [21, 44] [1] 1 0 (by decide))
  have Z4162 := (m.poolC true [21, 47] [1] 1 0 (by decide))
  have Z4166 := (m.poolC true [21, 49] [1] 1 0 (by decide))
  have Z4174 := (m.poolC true [21, 55] [1] 1 0 (by decide))
  have Z4175 := (m.poolC true [21, 55] [2] 0 0 (by decide))
  have Z4178 := (m.poolC true [21, 59] [1] 1 0 (by decide))
  have Z4182 := (m.poolC true [21, 61] [1] 1 0 (by decide))
  have Z4186 := (m.poolC true [21, 62] [1] 1 0 (by decide))
  have Z4190 := (m.poolC true [22, 25] [1] 1 0 (by decide))
  have Z4198 := (m.poolC true [22, 28] [1] 1 0 (by decide))
  have Z4206 := (m.poolC true [22, 37] [1] 1 0 (by decide))
  have Z4210 := (m.poolC true [22, 38] [1] 1 0 (by decide))
  have Z4218 := (m.poolC true [22, 42] [1] 1 0 (by decide))
  have Z4222 := (m.poolC true [22, 44] [1] 1 0 (by decide))
  have Z4226 := (m.poolC true [22, 47] [1] 1 0 (by decide))
  have Z4230 := (m.poolC true [22, 49] [1] 1 0 (by decide))
  have Z4234 := (m.poolC true [22, 50] [1] 1 0 (by decide))
  have Z4236 := (m.poolC true [22, 50] [2] 0 1 (by decide))
  have Z4238 := (m.poolC true [22, 55] [1] 1 0 (by decide))
  have Z4242 := (m.poolC true [22, 59] [1] 1 0 (by decide))
  have Z4246 := (m.poolC true [22, 61] [1] 1 0 (by decide))
  have Z4250 := (m.poolC true [22, 62] [1] 1 0 (by decide))
  have Z4258 := (m.poolC true [25, 28] [1] 1 0 (by decide))
  have Z4270 := (m.poolC true [25, 38] [1] 1 0 (by decide))
  have Z4272 := (m.poolC true [25, 38] [2] 0 1 (by decide))
  have Z4278 := (m.poolC true [25, 42] [1] 1 0 (by decide))
  have Z4282 := (m.poolC true [25, 44] [1] 1 0 (by decide))
  have Z4286 := (m.poolC true [25, 47] [1] 1 0 (by decide))
  have Z4290 := (m.poolC true [25, 49] [1] 1 0 (by decide))
  have Z4296 := (m.poolC true [25, 50] [2] 0 1 (by decide))
  have Z4298 := (m.poolC true [25, 55] [1] 1 0 (by decide))
  have Z4302 := (m.poolC true [25, 59] [1] 1 0 (by decide))
  have Z4310 := (m.poolC true [25, 62] [1] 1 0 (by decide))
  have Z4374 := (m.poolC true [28, 37] [1] 1 0 (by decide))
  have Z4390 := (m.poolC true [28, 44] [1] 1 0 (by decide))
  have Z4398 := (m.poolC true [28, 49] [1] 1 0 (by decide))
  have Z4406 := (m.poolC true [28, 55] [1] 1 0 (by decide))
  have Z4410 := (m.poolC true [28, 59] [1] 1 0 (by decide))
  have Z4418 := (m.poolC true [28, 62] [1] 1 0 (by decide))
  have Z4470 := (m.poolC true [37, 38] [1] 1 0 (by decide))
  have Z4486 := (m.poolC true [37, 47] [1] 1 0 (by decide))
  have Z4498 := (m.poolC true [37, 55] [1] 1 0 (by decide))
  have Z4502 := (m.poolC true [37, 59] [1] 1 0 (by decide))
  have Z4506 := (m.poolC true [37, 61] [1] 1 0 (by decide))
  have Z4510 := (m.poolC true [37, 62] [1] 1 0 (by decide))
  have Z4511 := (m.poolC true [37, 62] [2] 0 0 (by decide))
  have Z4520 := (m.poolC true [38, 42] [2] 0 1 (by decide))
  have Z4522 := (m.poolC true [38, 44] [1] 1 0 (by decide))
  have Z4526 := (m.poolC true [38, 47] [1] 1 0 (by decide))
  have Z4528 := (m.poolC true [38, 47] [2] 0 1 (by decide))
  have Z4529 := (m.poolC true [38, 49] [1] 0 0 (by decide))
  have Z4530 := (m.poolC true [38, 49] [1] 1 0 (by decide))
  have Z4535 := (m.poolC true [38, 50] [2] 0 0 (by decide))
  have Z4538 := (m.poolC true [38, 55] [1] 1 0 (by decide))
  have Z4539 := (m.poolC true [38, 55] [2] 0 0 (by decide))
  have Z4542 := (m.poolC true [38, 59] [1] 1 0 (by decide))
  have Z4546 := (m.poolC true [38, 61] [1] 1 0 (by decide))
  have Z4550 := (m.poolC true [38, 62] [1] 1 0 (by decide))
  have Z4552 := (m.poolC true [38, 62] [2] 0 1 (by decide))
  have Z4590 := (m.poolC true [42, 44] [1] 1 0 (by decide))
  have Z4592 := (m.poolC true [42, 44] [2] 0 1 (by decide))
  have Z4593 := (m.poolC true [42, 47] [1] 0 0 (by decide))
  have Z4594 := (m.poolC true [42, 47] [1] 1 0 (by decide))
  have Z4595 := (m.poolC true [42, 47] [2] 0 0 (by decide))
  have Z4596 := (m.poolC true [42, 47] [2] 0 1 (by decide))
  have Z4598 := (m.poolC true [42, 49] [1] 1 0 (by decide))
  have Z4606 := (m.poolC true [42, 55] [1] 1 0 (by decide))
  have Z4617 := (m.poolC true [42, 62] [1] 0 0 (by decide))
  have Z4618 := (m.poolC true [42, 62] [1] 1 0 (by decide))
  have Z4619 := (m.poolC true [42, 62] [2] 0 0 (by decide))
  have Z4620 := (m.poolC true [42, 62] [2] 0 1 (by decide))
  have Z4622 := (m.poolC true [44, 47] [1] 1 0 (by decide))
  have Z4624 := (m.poolC true [44, 47] [2] 0 1 (by decide))
  have Z4626 := (m.poolC true [44, 49] [1] 1 0 (by decide))
  have Z4630 := (m.poolC true [44, 50] [1] 1 0 (by decide))
  have Z4634 := (m.poolC true [44, 55] [1] 1 0 (by decide))
  have Z4638 := (m.poolC true [44, 59] [1] 1 0 (by decide))
  have Z4642 := (m.poolC true [44, 61] [1] 1 0 (by decide))
  have Z4645 := (m.poolC true [44, 62] [1] 0 0 (by decide))
  have Z4646 := (m.poolC true [44, 62] [1] 1 0 (by decide))
  have Z4647 := (m.poolC true [44, 62] [2] 0 0 (by decide))
  have Z4648 := (m.poolC true [44, 62] [2] 0 1 (by decide))
  have Z4649 := (m.poolC true [47, 49] [1] 0 0 (by decide))
  have Z4650 := (m.poolC true [47, 49] [1] 1 0 (by decide))
  have Z4658 := (m.poolC true [47, 55] [1] 1 0 (by decide))
  have Z4661 := (m.poolC true [47, 59] [1] 0 0 (by decide))
  have Z4662 := (m.poolC true [47, 59] [1] 1 0 (by decide))
  have Z4663 := (m.poolC true [47, 59] [2] 0 0 (by decide))
  have Z4664 := (m.poolC true [47, 59] [2] 0 1 (by decide))
  have Z4667 := (m.poolC true [47, 61] [2] 0 0 (by decide))
  have Z4670 := (m.poolC true [47, 62] [1] 1 0 (by decide))
  have Z4671 := (m.poolC true [47, 62] [2] 0 0 (by decide))
  have Z4674 := (m.poolC true [49, 50] [1] 1 0 (by decide))
  have Z4676 := (m.poolC true [49, 50] [2] 0 1 (by decide))
  have Z4678 := (m.poolC true [49, 55] [1] 1 0 (by decide))
  have Z4679 := (m.poolC true [49, 55] [2] 0 0 (by decide))
  have Z4681 := (m.poolC true [49, 59] [1] 0 0 (by decide))
  have Z4682 := (m.poolC true [49, 59] [1] 1 0 (by decide))
  have Z4686 := (m.poolC true [49, 61] [1] 1 0 (by decide))
  have Z4690 := (m.poolC true [49, 62] [1] 1 0 (by decide))
  have Z4692 := (m.poolC true [49, 62] [2] 0 1 (by decide))
  have Z4694 := (m.poolC true [50, 55] [1] 1 0 (by decide))
  have Z4695 := (m.poolC true [50, 55] [2] 0 0 (by decide))
  have Z4697 := (m.poolC true [50, 59] [1] 0 0 (by decide))
  have Z4698 := (m.poolC true [50, 59] [1] 1 0 (by decide))
  have Z4705 := (m.poolC true [50, 62] [1] 0 0 (by decide))
  have Z4706 := (m.poolC true [50, 62] [1] 1 0 (by decide))
  have Z4707 := (m.poolC true [50, 62] [2] 0 0 (by decide))
  have Z4708 := (m.poolC true [50, 62] [2] 0 1 (by decide))
  have Z4714 := (m.poolC true [55, 61] [1] 1 0 (by decide))
  have Z4717 := (m.poolC true [55, 62] [1] 0 0 (by decide))
  have Z4718 := (m.poolC true [55, 62] [1] 1 0 (by decide))
  have Z4719 := (m.poolC true [55, 62] [2] 0 0 (by decide))
  have Z4720 := (m.poolC true [55, 62] [2] 0 1 (by decide))
  have Z4722 := (m.poolC true [59, 61] [1] 1 0 (by decide))
  have Z4726 := (m.poolC true [59, 62] [1] 1 0 (by decide))
  have Z4730 := (m.poolC true [61, 62] [1] 1 0 (by decide))
  have Z4733 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [13, 14, 25] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [13, 14, 28] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [13, 14, 38] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [13, 14, 44] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [13, 14, 49] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [13, 14, 50] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [13, 14, 55] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [13, 14, 59] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [13, 21, 38] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [13, 21, 50] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [13, 22, 38] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [13, 22, 42] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [13, 22, 44] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [13, 22, 62] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [13, 25, 38] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [13, 28, 38] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [13, 28, 42] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [13, 37, 49] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [13, 37, 50] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [13, 38, 42] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [13, 38, 44] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [13, 38, 49] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [13, 38, 50] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [13, 38, 55] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [13, 38, 59] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [13, 38, 61] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [13, 38, 62] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [13, 42, 49] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [13, 42, 50] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [13, 42, 61] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [13, 44, 49] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [13, 44, 50] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [13, 49, 61] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [13, 50, 55] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [13, 50, 62] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [14, 21, 25] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [14, 21, 28] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [14, 21, 38] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [14, 21, 44] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [14, 22, 28] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [14, 22, 38] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [14, 22, 44] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [14, 22, 50] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [14, 25, 28] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [14, 25, 38] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [14, 25, 44] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [14, 25, 59] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [14, 25, 61] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [14, 25, 62] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [14, 28, 38] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [14, 28, 44] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [14, 28, 47] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [14, 28, 55] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [14, 28, 61] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [14, 28, 62] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [14, 37, 38] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [14, 37, 44] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [14, 37, 47] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [14, 37, 49] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [14, 38, 42] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [14, 38, 44] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [14, 38, 47] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [14, 38, 49] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [14, 38, 50] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [14, 38, 55] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [14, 38, 59] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [14, 38, 61] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [14, 38, 62] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [14, 42, 44] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [14, 42, 47] [] 0 0 (by decide))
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
  have Z5044 := (m.poolC true [14, 49, 59] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [14, 49, 61] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [14, 49, 62] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [14, 50, 55] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [14, 50, 59] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [14, 50, 62] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [14, 59, 61] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [14, 59, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [21, 22, 44] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [21, 22, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [21, 25, 38] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [21, 28, 38] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [21, 38, 49] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [21, 38, 59] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [21, 38, 62] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [21, 42, 49] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [21, 44, 49] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [21, 49, 50] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [21, 49, 61] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [21, 50, 55] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [21, 50, 62] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [22, 25, 38] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [22, 25, 42] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [22, 25, 44] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [22, 25, 62] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [22, 28, 47] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [22, 28, 50] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [22, 37, 38] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [22, 37, 59] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [22, 37, 62] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [22, 38, 44] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [22, 38, 50] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [22, 38, 62] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [22, 42, 44] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [22, 42, 59] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [22, 42, 62] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [22, 44, 47] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [22, 44, 55] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [22, 44, 59] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [22, 44, 61] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [22, 44, 62] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [22, 47, 49] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [22, 47, 50] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [22, 49, 50] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [22, 49, 62] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [22, 50, 62] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [25, 28, 38] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [25, 37, 38] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [25, 38, 42] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [25, 38, 44] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [25, 38, 50] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [25, 38, 59] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 38, 61] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [25, 38, 62] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [25, 42, 50] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 61] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [25, 44, 49] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [25, 44, 50] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 61] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [25, 47, 50] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [25, 49, 50] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [25, 49, 55] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [25, 50, 55] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [28, 37, 38] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [28, 38, 44] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [28, 38, 47] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [28, 38, 50] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 38, 55] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [28, 38, 62] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [28, 42, 50] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [28, 42, 55] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [28, 44, 50] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 61] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [28, 47, 50] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [28, 49, 50] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [28, 50, 55] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 61] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [28, 50, 62] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 61, 62] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [37, 38, 42] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [37, 38, 49] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [37, 38, 59] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [37, 38, 62] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [37, 42, 44] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [37, 44, 61] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [37, 49, 55] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [37, 49, 61] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [37, 49, 62] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [37, 50, 55] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [38, 42, 44] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [38, 42, 49] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [38, 42, 50] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [38, 42, 55] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [38, 42, 59] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [38, 42, 62] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [38, 44, 47] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [38, 44, 49] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [38, 44, 55] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [38, 44, 59] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [38, 44, 61] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [38, 44, 62] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [38, 47, 50] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [38, 47, 62] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [38, 49, 59] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [38, 49, 62] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [38, 50, 55] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [38, 50, 59] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [38, 50, 61] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [38, 50, 62] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [38, 55, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [38, 59, 61] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [38, 59, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [42, 44, 50] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 61] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [42, 47, 50] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [42, 49, 62] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [42, 50, 62] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 61] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [44, 49, 50] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [44, 49, 55] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [44, 50, 55] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 55, 61] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 61, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 61] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 61] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 55, 61] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 55, 62] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 59, 61] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 61, 62] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 55, 61] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [50, 55, 62] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 59, 61] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 61, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5947 := (m.poolC false [51] [48, 60] 1 0 (by decide))
  have Z5954 := (m.poolC false [5, 6] [48] 1 0 (by decide))
  have Z5958 := (m.poolC false [5, 9] [48] 1 0 (by decide))
  have Z5962 := (m.poolC false [5, 10] [48] 1 0 (by decide))
  have Z5966 := (m.poolC false [5, 12] [48] 1 0 (by decide))
  have Z5968 := (m.poolC false [5, 12] [60] 0 1 (by decide))
  have Z5970 := (m.poolC false [5, 15] [48] 1 0 (by decide))
  have Z5974 := (m.poolC false [5, 17] [48] 1 0 (by decide))
  have Z5978 := (m.poolC false [5, 18] [48] 1 0 (by decide))
  have Z5982 := (m.poolC false [5, 23] [48] 1 0 (by decide))
  have Z5986 := (m.poolC false [5, 27] [48] 1 0 (by decide))
  have Z5989 := (m.poolC false [5, 29] [48] 0 0 (by decide))
  have Z5990 := (m.poolC false [5, 29] [48] 1 0 (by decide))
  have Z5992 := (m.poolC false [5, 29] [60] 0 1 (by decide))
  have Z5994 := (m.poolC false [5, 30] [48] 1 0 (by decide))
  have Z5998 := (m.poolC false [5, 33] [48] 1 0 (by decide))
  have Z6002 := (m.poolC false [5, 34] [48] 1 0 (by decide))
  have Z6006 := (m.poolC false [5, 39] [48] 1 0 (by decide))
  have Z6010 := (m.poolC false [5, 43] [48] 1 0 (by decide))
  have Z6013 := (m.poolC false [5, 45] [48] 0 0 (by decide))
  have Z6014 := (m.poolC false [5, 45] [48] 1 0 (by decide))
  have Z6022 := (m.poolC false [5, 51] [48] 1 0 (by decide))
  have Z6030 := (m.poolC false [6, 9] [48] 1 0 (by decide))
  have Z6034 := (m.poolC false [6, 10] [48] 1 0 (by decide))
  have Z6038 := (m.poolC false [6, 12] [48] 1 0 (by decide))
  have Z6040 := (m.poolC false [6, 12] [60] 0 1 (by decide))
  have Z6042 := (m.poolC false [6, 15] [48] 1 0 (by decide))
  have Z6044 := (m.poolC false [6, 15] [60] 0 1 (by decide))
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
  have Z6080 := (m.poolC false [6, 39] [60] 0 1 (by decide))
  have Z6082 := (m.poolC false [6, 43] [48] 1 0 (by decide))
  have Z6086 := (m.poolC false [6, 45] [48] 1 0 (by decide))
  have Z6088 := (m.poolC false [6, 45] [60] 0 1 (by decide))
  have Z6094 := (m.poolC false [6, 51] [48] 1 0 (by decide))
  have Z6102 := (m.poolC false [9, 10] [48] 1 0 (by decide))
  have Z6106 := (m.poolC false [9, 12] [48] 1 0 (by decide))
  have Z6108 := (m.poolC false [9, 12] [60] 0 1 (by decide))
  have Z6110 := (m.poolC false [9, 15] [48] 1 0 (by decide))
  have Z6112 := (m.poolC false [9, 15] [60] 0 1 (by decide))
  have Z6114 := (m.poolC false [9, 17] [48] 1 0 (by decide))
  have Z6118 := (m.poolC false [9, 18] [48] 1 0 (by decide))
  have Z6122 := (m.poolC false [9, 23] [48] 1 0 (by decide))
  have Z6126 := (m.poolC false [9, 27] [48] 1 0 (by decide))
  have Z6129 := (m.poolC false [9, 29] [48] 0 0 (by decide))
  have Z6130 := (m.poolC false [9, 29] [48] 1 0 (by decide))
  have Z6132 := (m.poolC false [9, 29] [60] 0 1 (by decide))
  have Z6138 := (m.poolC false [9, 33] [48] 1 0 (by decide))
  have Z6142 := (m.poolC false [9, 34] [48] 1 0 (by decide))
  have Z6145 := (m.poolC false [9, 39] [48] 0 0 (by decide))
  have Z6146 := (m.poolC false [9, 39] [48] 1 0 (by decide))
  have Z6148 := (m.poolC false [9, 39] [60] 0 1 (by decide))
  have Z6150 := (m.poolC false [9, 43] [48] 1 0 (by decide))
  have Z6152 := (m.poolC false [9, 43] [60] 0 1 (by decide))
  have Z6153 := (m.poolC false [9, 45] [48] 0 0 (by decide))
  have Z6154 := (m.poolC false [9, 45] [48] 1 0 (by decide))
  have Z6156 := (m.poolC false [9, 45] [60] 0 1 (by decide))
  have Z6162 := (m.poolC false [9, 51] [48] 1 0 (by decide))
  have Z6170 := (m.poolC false [10, 12] [48] 1 0 (by decide))
  have Z6174 := (m.poolC false [10, 15] [48] 1 0 (by decide))
  have Z6176 := (m.poolC false [10, 15] [60] 0 1 (by decide))
  have Z6178 := (m.poolC false [10, 17] [48] 1 0 (by decide))
  have Z6182 := (m.poolC false [10, 18] [48] 1 0 (by decide))
  have Z6190 := (m.poolC false [10, 27] [48] 1 0 (by decide))
  have Z6194 := (m.poolC false [10, 29] [48] 1 0 (by decide))
  have Z6202 := (m.poolC false [10, 33] [48] 1 0 (by decide))
  have Z6206 := (m.poolC false [10, 34] [48] 1 0 (by decide))
  have Z6210 := (m.poolC false [10, 39] [48] 1 0 (by decide))
  have Z6212 := (m.poolC false [10, 39] [60] 0 1 (by decide))
  have Z6214 := (m.poolC false [10, 43] [48] 1 0 (by decide))
  have Z6218 := (m.poolC false [10, 45] [48] 1 0 (by decide))
  have Z6220 := (m.poolC false [10, 45] [60] 0 1 (by decide))
  have Z6226 := (m.poolC false [10, 51] [48] 1 0 (by decide))
  have Z6234 := (m.poolC false [12, 15] [48] 1 0 (by decide))
  have Z6236 := (m.poolC false [12, 15] [60] 0 1 (by decide))
  have Z6238 := (m.poolC false [12, 17] [48] 1 0 (by decide))
  have Z6242 := (m.poolC false [12, 18] [48] 1 0 (by decide))
  have Z6246 := (m.poolC false [12, 23] [48] 1 0 (by decide))
  have Z6250 := (m.poolC false [12, 27] [48] 1 0 (by decide))
  have Z6254 := (m.poolC false [12, 29] [48] 1 0 (by decide))
  have Z6256 := (m.poolC false [12, 29] [60] 0 1 (by decide))
  have Z6258 := (m.poolC false [12, 30] [48] 1 0 (by decide))
  have Z6260 := (m.poolC false [12, 30] [60] 0 1 (by decide))
  have Z6262 := (m.poolC false [12, 33] [48] 1 0 (by decide))
  have Z6266 := (m.poolC false [12, 34] [48] 1 0 (by decide))
  have Z6270 := (m.poolC false [12, 39] [48] 1 0 (by decide))
  have Z6272 := (m.poolC false [12, 39] [60] 0 1 (by decide))
  have Z6274 := (m.poolC false [12, 43] [48] 1 0 (by decide))
  have Z6276 := (m.poolC false [12, 43] [60] 0 1 (by decide))
  have Z6278 := (m.poolC false [12, 45] [48] 1 0 (by decide))
  have Z6280 := (m.poolC false [12, 45] [60] 0 1 (by decide))
  have Z6286 := (m.poolC false [12, 51] [48] 1 0 (by decide))
  have Z6288 := (m.poolC false [12, 51] [60] 0 1 (by decide))
  have Z6294 := (m.poolC false [15, 17] [48] 1 0 (by decide))
  have Z6296 := (m.poolC false [15, 17] [60] 0 1 (by decide))
  have Z6298 := (m.poolC false [15, 18] [48] 1 0 (by decide))
  have Z6302 := (m.poolC false [15, 23] [48] 1 0 (by decide))
  have Z6306 := (m.poolC false [15, 27] [48] 1 0 (by decide))
  have Z6310 := (m.poolC false [15, 29] [48] 1 0 (by decide))
  have Z6312 := (m.poolC false [15, 29] [60] 0 1 (by decide))
  have Z6314 := (m.poolC false [15, 30] [48] 1 0 (by decide))
  have Z6316 := (m.poolC false [15, 30] [60] 0 1 (by decide))
  have Z6318 := (m.poolC false [15, 33] [48] 1 0 (by decide))
  have Z6320 := (m.poolC false [15, 33] [60] 0 1 (by decide))
  have Z6322 := (m.poolC false [15, 34] [48] 1 0 (by decide))
  have Z6324 := (m.poolC false [15, 34] [60] 0 1 (by decide))
  have Z6326 := (m.poolC false [15, 39] [48] 1 0 (by decide))
  have Z6328 := (m.poolC false [15, 39] [60] 0 1 (by decide))
  have Z6330 := (m.poolC false [15, 43] [48] 1 0 (by decide))
  have Z6332 := (m.poolC false [15, 43] [60] 0 1 (by decide))
  have Z6333 := (m.poolC false [15, 45] [48] 0 0 (by decide))
  have Z6334 := (m.poolC false [15, 45] [48] 1 0 (by decide))
  have Z6336 := (m.poolC false [15, 45] [60] 0 1 (by decide))
  have Z6342 := (m.poolC false [15, 51] [48] 1 0 (by decide))
  have Z6344 := (m.poolC false [15, 51] [60] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [48] 1 0 (by decide))
  have Z6354 := (m.poolC false [17, 23] [48] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 27] [48] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 29] [48] 1 0 (by decide))
  have Z6366 := (m.poolC false [17, 30] [48] 1 0 (by decide))
  have Z6370 := (m.poolC false [17, 33] [48] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 34] [48] 1 0 (by decide))
  have Z6377 := (m.poolC false [17, 39] [48] 0 0 (by decide))
  have Z6378 := (m.poolC false [17, 39] [48] 1 0 (by decide))
  have Z6379 := (m.poolC false [17, 39] [60] 0 0 (by decide))
  have Z6380 := (m.poolC false [17, 39] [60] 0 1 (by decide))
  have Z6382 := (m.poolC false [17, 43] [48] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 45] [48] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 51] [48] 1 0 (by decide))
  have Z6402 := (m.poolC false [18, 23] [48] 1 0 (by decide))
  have Z6410 := (m.poolC false [18, 29] [48] 1 0 (by decide))
  have Z6414 := (m.poolC false [18, 30] [48] 1 0 (by decide))
  have Z6418 := (m.poolC false [18, 33] [48] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 34] [48] 1 0 (by decide))
  have Z6426 := (m.poolC false [18, 39] [48] 1 0 (by decide))
  have Z6434 := (m.poolC false [18, 45] [48] 1 0 (by decide))
  have Z6442 := (m.poolC false [18, 51] [48] 1 0 (by decide))
  have Z6450 := (m.poolC false [23, 27] [48] 1 0 (by decide))
  have Z6453 := (m.poolC false [23, 29] [48] 0 0 (by decide))
  have Z6454 := (m.poolC false [23, 29] [48] 1 0 (by decide))
  have Z6457 := (m.poolC false [23, 30] [48] 0 0 (by decide))
  have Z6458 := (m.poolC false [23, 30] [48] 1 0 (by decide))
  have Z6462 := (m.poolC false [23, 33] [48] 1 0 (by decide))
  have Z6466 := (m.poolC false [23, 34] [48] 1 0 (by decide))
  have Z6469 := (m.poolC false [23, 39] [48] 0 0 (by decide))
  have Z6470 := (m.poolC false [23, 39] [48] 1 0 (by decide))
  have Z6471 := (m.poolC false [23, 39] [60] 0 0 (by decide))
  have Z6472 := (m.poolC false [23, 39] [60] 0 1 (by decide))
  have Z6474 := (m.poolC false [23, 43] [48] 1 0 (by decide))
  have Z6478 := (m.poolC false [23, 45] [48] 1 0 (by decide))
  have Z6480 := (m.poolC false [23, 45] [60] 0 1 (by decide))
  have Z6486 := (m.poolC false [23, 51] [48] 1 0 (by decide))
  have Z6494 := (m.poolC false [27, 29] [48] 1 0 (by decide))
  have Z6502 := (m.poolC false [27, 33] [48] 1 0 (by decide))
  have Z6506 := (m.poolC false [27, 34] [48] 1 0 (by decide))
  have Z6510 := (m.poolC false [27, 39] [48] 1 0 (by decide))
  have Z6512 := (m.poolC false [27, 39] [60] 0 1 (by decide))
  have Z6514 := (m.poolC false [27, 43] [48] 1 0 (by decide))
  have Z6516 := (m.poolC false [27, 43] [60] 0 1 (by decide))
  have Z6518 := (m.poolC false [27, 45] [48] 1 0 (by decide))
  have Z6526 := (m.poolC false [27, 51] [48] 1 0 (by decide))
  have Z6536 := (m.poolC false [29, 30] [60] 0 1 (by decide))
  have Z6537 := (m.poolC false [29, 33] [48] 0 0 (by decide))
  have Z6538 := (m.poolC false [29, 33] [48] 1 0 (by decide))
  have Z6540 := (m.poolC false [29, 33] [60] 0 1 (by decide))
  have Z6542 := (m.poolC false [29, 34] [48] 1 0 (by decide))
  have Z6544 := (m.poolC false [29, 34] [60] 0 1 (by decide))
  have Z6545 := (m.poolC false [29, 39] [48] 0 0 (by decide))
  have Z6546 := (m.poolC false [29, 39] [48] 1 0 (by decide))
  have Z6548 := (m.poolC false [29, 39] [60] 0 1 (by decide))
  have Z6549 := (m.poolC false [29, 43] [48] 0 0 (by decide))
  have Z6552 := (m.poolC false [29, 43] [60] 0 1 (by decide))
  have Z6554 := (m.poolC false [29, 45] [48] 1 0 (by decide))
  have Z6556 := (m.poolC false [29, 45] [60] 0 1 (by decide))
  have Z6562 := (m.poolC false [29, 51] [48] 1 0 (by decide))
  have Z6570 := (m.poolC false [30, 33] [48] 1 0 (by decide))
  have Z6577 := (m.poolC false [30, 39] [48] 0 0 (by decide))
  have Z6578 := (m.poolC false [30, 39] [48] 1 0 (by decide))
  have Z6580 := (m.poolC false [30, 39] [60] 0 1 (by decide))
  have Z6582 := (m.poolC false [30, 43] [48] 1 0 (by decide))
  have Z6586 := (m.poolC false [30, 45] [48] 1 0 (by decide))
  have Z6588 := (m.poolC false [30, 45] [60] 0 1 (by decide))
  have Z6594 := (m.poolC false [30, 51] [48] 1 0 (by decide))
  have Z6602 := (m.poolC false [33, 34] [48] 1 0 (by decide))
  have Z6606 := (m.poolC false [33, 39] [48] 1 0 (by decide))
  have Z6608 := (m.poolC false [33, 39] [60] 0 1 (by decide))
  have Z6610 := (m.poolC false [33, 43] [48] 1 0 (by decide))
  have Z6614 := (m.poolC false [33, 45] [48] 1 0 (by decide))
  have Z6622 := (m.poolC false [33, 51] [48] 1 0 (by decide))
  have Z6630 := (m.poolC false [34, 39] [48] 1 0 (by decide))
  have Z6632 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6634 := (m.poolC false [34, 43] [48] 1 0 (by decide))
  have Z6638 := (m.poolC false [34, 45] [48] 1 0 (by decide))
  have Z6646 := (m.poolC false [34, 51] [48] 1 0 (by decide))
  have Z6654 := (m.poolC false [39, 43] [48] 1 0 (by decide))
  have Z6656 := (m.poolC false [39, 43] [60] 0 1 (by decide))
  have Z6657 := (m.poolC false [39, 45] [48] 0 0 (by decide))
  have Z6658 := (m.poolC false [39, 45] [48] 1 0 (by decide))
  have Z6660 := (m.poolC false [39, 45] [60] 0 1 (by decide))
  have Z6666 := (m.poolC false [39, 51] [48] 1 0 (by decide))
  have Z6668 := (m.poolC false [39, 51] [60] 0 1 (by decide))
  have Z6682 := (m.poolC false [43, 51] [48] 1 0 (by decide))
  have Z6694 := (m.poolC false [45, 51] [48] 1 0 (by decide))
  have Z6713 := (m.poolC false [5, 6, 9] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [5, 6, 18] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [5, 6, 29] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [5, 6, 30] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [5, 6, 34] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [5, 6, 45] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [5, 9, 30] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [5, 9, 45] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [5, 10, 15] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [5, 12, 15] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [5, 12, 23] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [5, 12, 29] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [5, 12, 45] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [5, 12, 51] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [5, 15, 29] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [5, 15, 45] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [5, 17, 30] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [5, 18, 30] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [5, 27, 45] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [5, 29, 30] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [5, 29, 43] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [5, 30, 39] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [5, 30, 45] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [5, 39, 45] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [5, 43, 45] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [5, 45, 51] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [6, 9, 15] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [6, 9, 18] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [6, 9, 29] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [6, 9, 30] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [6, 9, 39] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [6, 9, 45] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [6, 9, 51] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [6, 10, 12] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [6, 10, 15] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [6, 10, 30] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [6, 10, 34] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [6, 12, 15] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [6, 12, 18] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [6, 12, 23] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [6, 12, 29] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [6, 12, 30] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [6, 12, 45] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [6, 12, 51] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [6, 15, 27] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [6, 15, 29] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [6, 15, 30] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [6, 15, 43] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [6, 15, 45] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [6, 15, 51] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [6, 17, 29] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [6, 18, 29] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [6, 18, 39] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [6, 18, 45] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [6, 23, 29] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [6, 23, 30] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [6, 23, 45] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [6, 23, 51] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [6, 27, 39] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [6, 27, 51] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [6, 29, 30] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [6, 29, 39] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [6, 29, 45] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [6, 30, 45] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [6, 30, 51] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [6, 33, 34] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [6, 33, 39] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [6, 39, 43] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [6, 39, 45] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [6, 39, 51] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [6, 45, 51] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [9, 12, 15] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 12, 23] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 29] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [9, 12, 30] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 12, 39] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [9, 12, 43] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 45] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [9, 12, 51] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 29] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 45] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [9, 17, 30] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 17, 45] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [9, 18, 30] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 23, 45] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 27, 45] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 29, 30] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 29, 43] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [9, 30, 39] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 30, 45] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [9, 30, 51] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 39, 45] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 43, 45] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 45, 51] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [10, 12, 15] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [10, 12, 23] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [10, 12, 29] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [10, 12, 39] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [10, 12, 51] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [10, 15, 30] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 45] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [10, 23, 29] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 29, 30] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [10, 29, 39] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [10, 29, 51] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 45] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [12, 15, 17] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [12, 15, 18] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 23] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 29] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [12, 15, 33] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 45] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [12, 15, 51] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [12, 18, 30] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [12, 18, 51] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 23, 29] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [12, 23, 30] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [12, 23, 45] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [12, 23, 51] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [12, 27, 45] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [12, 29, 30] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 29, 39] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 29, 43] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 29, 45] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [12, 29, 51] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [12, 30, 39] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [12, 30, 45] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [12, 30, 51] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [12, 39, 45] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [12, 39, 51] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [12, 45, 51] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 29] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 45] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 18, 45] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 23, 29] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [15, 23, 30] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [15, 23, 45] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 27, 29] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 27, 45] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 29, 30] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 29, 33] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 29, 39] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 29, 43] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 29, 45] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 29, 51] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 30, 43] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 45] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 30, 51] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 34, 45] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 39, 45] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 43, 45] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 45, 51] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 27, 45] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 29, 30] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 29, 45] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 30, 39] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 30, 51] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [17, 39, 45] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 23, 29] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [18, 23, 45] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 30, 45] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 27, 29] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 29, 30] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [23, 29, 34] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 29, 39] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 29, 45] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [23, 29, 51] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 30, 45] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [23, 30, 51] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 39, 45] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 43, 45] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [23, 45, 51] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [27, 29, 30] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [27, 29, 39] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [27, 29, 45] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [27, 39, 45] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [29, 30, 33] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [29, 30, 39] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [29, 30, 45] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [29, 30, 51] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [29, 33, 39] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [29, 34, 39] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [29, 34, 43] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [29, 34, 51] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [29, 39, 43] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [29, 39, 45] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [29, 39, 51] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [29, 43, 45] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [29, 45, 51] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [30, 39, 43] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [30, 39, 51] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [30, 45, 51] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [39, 43, 45] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [39, 45, 51] [] 0 0 (by decide))
  intro h47 h64 h74 h78 h91 h95 h96 h106 h109 h112 h114 h120 h128
  have u47 := posOk (f:=f) (i:=47) ((cell (p:=z) (x:=46) (s:=0) (by decide) (by decide)).mpr h47)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u74 := negOk (f:=f) (i:=74) (fun eq => h74 ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u91 := posOk (f:=f) (i:=91) ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mpr h91)
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u109 := negOk (f:=f) (i:=109) (fun eq => h109 ((cell (p:=z) (x:=44) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u114 := negOk (f:=f) (i:=114) (fun eq => h114 ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := posOk (f:=f) (i:=128) ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mpr h128)
  have u1 := Z1
  have u65 := Z2
  have u4 := Z141
  have u68 := Z142
  have u27 := (R u91 Z1341 91)
  have u32 := (R u96 Z1606 96)
  have u42 := (R u106 Z2136 106)
  have u111 := (R u47 Z2401 47)
  have u53 := Z2719
  have u117 := Z2720
  have u57 := Z2912
  have u121 := Z2913
  have good : Claims4 f s31647 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z3533,Z6846,(R u1 Z4 1)⟩,⟨Z765,(R (R Z4678 u114 114) u120 120),(R Z7792 u95 95),Z765⟩,⟨(R u128 (R u96 Z1647 96) 128),Z5207,(R u128 (R u96 Z1647 96) 128),(R u128 (R u96 Z1647 96) 128)⟩,⟨Z2613,Z5990,Z2613,Z2613⟩⟩,⟨⟨(R u68 Z173 68),Z3763,(R Z7062 u74 74),(R u68 Z173 68)⟩,⟨(R u68 Z1013 68),(R Z4797 u78 78),(R u68 Z1013 68),(R u68 Z1013 68)⟩,⟨(R u53 Z1879 53),(R (R Z5397 u112 112) u114 114),(R u53 Z1879 53),(R u53 Z1879 53)⟩,⟨(R u53 Z2761 53),Z6212,(R u53 Z2761 53),(R u53 Z2761 53)⟩⟩,⟨⟨(R u68 Z366 68),(R (R Z4024 u78 78) u112 112),Z7293,(R u68 Z366 68)⟩,⟨(R Z1176 u95 95),(R Z4903 u78 78),(R Z1176 u95 95),(R Z1176 u95 95)⟩,⟨Z2055,(R (R Z5680 u109 109) u112 112),Z2055,Z2055⟩,⟨(R u121 Z2976 121),Z6418,(R u121 Z2976 121),(R u121 Z2976 121)⟩⟩,⟨⟨Z623,(R Z4298 u120 120),Z7501,Z623⟩,⟨(R (R u91 Z1393 91) u95 95),(R Z5045 u114 114),(R (R u91 Z1393 91) u95 95),(R (R u91 Z1393 91) u95 95)⟩,⟨(R u106 Z2284 106),(R Z5811 u120 120),(R u106 Z2284 106),(R u106 Z2284 106)⟩,⟨(R u128 (R u96 Z3294 96) 128),Z6657,(R u128 (R u96 Z3294 96) 128),(R u128 (R u96 Z3294 96) 128)⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),Z3593,Z6902,(R u65 Z25 65)⟩,⟨(R u65 Z843 65),(R Z4717 u120 120),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R Z1738 u42 42),Z5282,(R Z1738 u42 42),(R Z1738 u42 42)⟩,⟨Z2670,Z6046,Z2670,Z2670⟩⟩,⟨⟨(R u65 Z219 65),Z3823,(R Z7089 u74 74),(R u65 Z219 65)⟩,⟨(R u117 Z1067 117),(R Z4844 u78 78),(R u117 Z1067 117),(R u117 Z1067 117)⟩,⟨Z1952,Z5416,Z1952,Z1952⟩,⟨(R u117 Z2843 117),Z6266,(R u117 Z2843 117),(R u117 Z2843 117)⟩⟩,⟨⟨(R u65 Z430 65),Z4079,Z7339,(R u65 Z430 65)⟩,⟨(R Z1208 u32 32),Z4938,(R Z1208 u32 32),(R Z1208 u32 32)⟩,⟨(R u121 Z2125 121),(R Z5717 u109 109),(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨(R u121 Z3037 121),Z6474,(R u121 Z3037 121),(R u121 Z3037 121)⟩⟩,⟨⟨Z660,Z4520,Z7546,Z660⟩,⟨Z1447,(R Z5080 u109 109),Z1447,Z1447⟩,⟨Z2368,(R (R Z5832 u109 109) u120 120),Z2368,Z2368⟩,⟨Z3357,(R Z6732 u74 74),Z3357,Z3357⟩⟩⟩,⟨⟨⟨Z88,Z3642,Z6942,Z88⟩,⟨(R Z916 u114 114),(R (R Z4747 u78 78) u120 120),(R Z916 u114 114),(R Z916 u114 114)⟩,⟨Z1797,(R Z5309 u120 120),Z1797,Z1797⟩,⟨(R Z2717 u120 120),(R Z6106 u74 74),(R Z2717 u120 120),(R Z2717 u120 120)⟩⟩,⟨⟨Z281,Z3862,(R Z7133 u74 74),Z281⟩,⟨Z1110,(R (R Z4870 u78 78) u114 114),Z1110,Z1110⟩,⟨Z1975,Z5558,Z1975,Z1975⟩,⟨(R u57 Z2918 57),(R Z6314 u95 95),(R u57 Z2918 57),(R u57 Z2918 57)⟩⟩,⟨⟨(R u91 Z531 91),Z4142,Z7401,(R u91 Z531 91)⟩,⟨(R u121 (R u91 Z1276 91) 121),(R Z4996 u114 114),(R u121 (R u91 Z1276 91) 121),(R u121 (R u91 Z1276 91) 121)⟩,⟨(R u47 Z2196 47),(R Z5735 u112 112),(R u47 Z2196 47),(R u47 Z2196 47)⟩,⟨(R u128 Z3090 128),Z6540,(R u128 Z3090 128),(R u128 Z3090 128)⟩⟩,⟨⟨Z706,(R Z4594 u112 112),(R Z7656 u95 95),Z706⟩,⟨Z1500,(R Z5142 u114 114),Z1500,Z1500⟩,⟨(R u47 Z2415 47),(R Z5850 u112 112),(R u47 Z2415 47),(R u47 Z2415 47)⟩,⟨Z3415,Z6769,Z3415,Z3415⟩⟩⟩,⟨⟨⟨(R u4 Z156 4),Z3719,Z6997,(R u4 Z156 4)⟩,⟨(R u4 Z976 4),(R Z4772 u78 78),(R u4 Z976 4),(R u4 Z976 4)⟩,⟨(R u4 Z1834 4),Z5371,(R u4 Z1834 4),(R u4 Z1834 4)⟩,⟨(R u117 Z2743 117),(R Z6150 u74 74),(R u117 Z2743 117),(R u117 Z2743 117)⟩⟩,⟨⟨Z330,Z3886,(R Z7179 u95 95),Z330⟩,⟨Z1129,(R (R Z4886 u78 78) u112 112),Z1129,Z1129⟩,⟨(R Z2024 u111 111),Z5579,(R Z2024 u111 111),(R Z2024 u111 111)⟩,⟨(R u121 Z2938 121),Z6354,(R u121 Z2938 121),(R u121 Z2938 121)⟩⟩,⟨⟨(R u68 Z577 68),(R Z4226 u112 112),(R Z7444 u95 95),(R u68 Z577 68)⟩,⟨(R Z1335 u74 74),Z5028,(R Z1335 u74 74),(R Z1335 u74 74)⟩,⟨(R Z2240 u111 111),(R (R Z5790 u109 109) u114 114),(R Z2240 u111 111),(R Z2240 u111 111)⟩,⟨(R Z3180 u64 64),(R Z6586 u95 95),(R Z3180 u64 64),(R Z3180 u64 64)⟩⟩,⟨⟨Z722,(R Z4645 u109 109),(R Z7733 u95 95),Z722⟩,⟨Z1535,(R Z5177 u112 112),Z1535,Z1535⟩,⟨Z2469,(R Z5869 u120 120),Z2469,Z2469⟩,⟨Z3472,(R Z6797 u95 95),Z3472,Z3472⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z10 1),Z3546,Z6870,(R u1 Z10 1)⟩,⟨(R Z779 u32 32),(R Z4686 u114 114),Z7833,(R Z779 u32 32)⟩,⟨(R u128 (R u96 Z1651 96) 128),(R Z5251 u112 112),(R u128 (R u96 Z1651 96) 128),(R u128 (R u96 Z1651 96) 128)⟩,⟨Z2636,Z6002,Z2636,Z2636⟩⟩,⟨⟨(R u1 Z180 1),Z3780,(R Z7068 u74 74),(R u1 Z180 1)⟩,⟨Z1023,(R (R Z4818 u78 78) u109 109),Z1023,Z1023⟩,⟨Z1893,(R Z5401 u112 112),Z1893,Z1893⟩,⟨(R u117 Z2788 117),Z6226,(R u117 Z2788 117),(R u117 Z2788 117)⟩⟩,⟨⟨(R u68 Z373 68),(R (R Z4036 u78 78) u120 120),Z7297,(R u68 Z373 68)⟩,⟨(R Z1180 u95 95),(R Z4913 u109 109),(R Z1180 u95 95),(R Z1180 u95 95)⟩,⟨(R (R Z2077 u112 112) u120 120),(R Z5690 u112 112),(R (R Z2077 u112 112) u120 120),(R (R Z2077 u112 112) u120 120)⟩,⟨Z2999,Z6442,Z2999,Z2999⟩⟩,⟨⟨(R (R Z647 u78 78) u109 109),(R Z4390 u109 109),Z7510,(R (R Z647 u78 78) u109 109)⟩,⟨(R (R Z1417 u27 27) u32 32),Z5050,(R (R Z1417 u27 27) u32 32),(R (R Z1417 u27 27) u32 32)⟩,⟨Z2313,Z5816,Z2313,Z2313⟩,⟨Z3317,Z6668,Z3317,Z3317⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3599,Z6919,(R u65 Z30 65)⟩,⟨Z864,Z4722,Z864,Z864⟩,⟨(R Z1761 u114 114),(R Z5289 u109 109),(R Z1761 u114 114),(R Z1761 u114 114)⟩,⟨Z2677,Z6062,Z2677,Z2677⟩⟩,⟨⟨Z248,Z3829,(R Z7107 u74 74),Z248⟩,⟨Z1087,(R Z4848 u78 78),Z1087,Z1087⟩,⟨Z1963,(R Z5525 u112 112),Z1963,Z1963⟩,⟨(R u117 Z2847 117),Z6276,(R u117 Z2847 117),(R u117 Z2847 117)⟩⟩,⟨⟨Z461,(R Z4093 u112 112),Z7356,Z461⟩,⟨(R u96 Z1219 96),Z4949,(R u96 Z1219 96),(R u96 Z1219 96)⟩,⟨(R u106 Z2174 106),(R Z5721 u120 120),(R u106 Z2174 106),(R u106 Z2174 106)⟩,⟨(R u121 (R u91 Z3041 91) 121),Z6494,(R u121 (R u91 Z3041 91) 121),(R u121 (R u91 Z3041 91) 121)⟩⟩,⟨⟨Z664,(R Z4529 u114 114),Z7568,Z664⟩,⟨Z1469,Z5087,Z1469,Z1469⟩,⟨(R u47 Z2403 47),(R Z5837 u109 109),(R u47 Z2403 47),(R u47 Z2403 47)⟩,⟨Z3375,(R Z6737 u74 74),Z3375,Z3375⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z92 1) 4),Z3649,Z6961,(R u4 (R u1 Z92 1) 4)⟩,⟨(R Z941 u27 27),(R Z4752 u78 78),(R Z941 u27 27),(R Z941 u27 27)⟩,⟨Z1808,(R Z5333 u112 112),Z1808,Z1808⟩,⟨(R u53 Z2728 53),(R Z6114 u74 74),(R u53 Z2728 53),(R u53 Z2728 53)⟩⟩,⟨⟨Z304,Z3874,(R (R Z7143 u74 74) u95 95),Z304⟩,⟨Z1116,(R Z4874 u78 78),Z1116,Z1116⟩,⟨(R u47 Z1979 47),(R Z5564 u109 109),(R u47 Z1979 47),(R u47 Z1979 47)⟩,⟨(R u57 Z2926 57),Z6322,(R u57 Z2926 57),(R u57 Z2926 57)⟩⟩,⟨⟨Z541,(R Z4166 u114 114),Z7419,Z541⟩,⟨Z1288,(R Z5005 u112 112),Z1288,Z1288⟩,⟨(R u47 Z2207 47),(R Z5742 u114 114),(R u47 Z2207 47),(R u47 Z2207 47)⟩,⟨(R u128 Z3097 128),Z6546,(R u128 Z3097 128),(R u128 Z3097 128)⟩⟩,⟨⟨Z710,(R Z4606 u120 120),Z7673,Z710⟩,⟨Z1508,(R Z5158 u112 112),Z1508,Z1508⟩,⟨(R u47 Z2419 47),(R Z5855 u114 114),(R u47 Z2419 47),(R u47 Z2419 47)⟩,⟨Z3422,Z6775,Z3422,Z3422⟩⟩⟩,⟨⟨⟨(R u68 Z161 68),Z3732,Z7010,(R u68 Z161 68)⟩,⟨(R u4 Z984 4),(R (R Z4777 u78 78) u112 112),(R u4 Z984 4),(R u4 Z984 4)⟩,⟨(R u68 Z1848 68),Z5385,(R u68 Z1848 68),(R u68 Z1848 68)⟩,⟨(R u117 Z2748 117),(R Z6156 u74 74),(R u117 Z2748 117),(R u117 Z2748 117)⟩⟩,⟨⟨(R u4 Z335 4),(R Z3980 u78 78),Z7191,(R u4 Z335 4)⟩,⟨Z1135,(R (R (R Z4890 u78 78) u114 114) u120 120),Z1135,Z1135⟩,⟨(R Z2028 u111 111),Z5584,(R Z2028 u111 111),(R Z2028 u111 111)⟩,⟨(R u121 Z2942 121),Z6370,(R u121 Z2942 121),(R u121 Z2942 121)⟩⟩,⟨⟨(R u68 Z590 68),(R Z4238 u120 120),Z7449,(R u68 Z590 68)⟩,⟨(R Z1339 u74 74),(R (R Z5032 u109 109) u120 120),(R Z1339 u74 74),(R Z1339 u74 74)⟩,⟨Z2248,(R Z5794 u109 109),Z2248,Z2248⟩,⟨(R u128 Z3196 128),Z6606,(R u128 Z3196 128),(R u128 Z3196 128)⟩⟩,⟨⟨Z732,(R (R Z4649 u112 112) u114 114),Z7742,Z732⟩,⟨(R Z1551 u78 78),(R Z5181 u114 114),(R Z1551 u78 78),(R Z1551 u78 78)⟩,⟨(R u57 (R u53 Z2512 53) 57),Z5947,(R u57 (R u53 Z2512 53) 57),(R u57 (R u53 Z2512 53) 57)⟩,⟨Z3491,(R Z6809 u95 95),Z3491,Z3491⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3566,(R Z6886 u74 74),(R u1 Z15 1)⟩,⟨(R Z783 u32 32),(R Z4695 u120 120),(R Z783 u32 32),(R Z783 u32 32)⟩,⟨(R u1 Z1672 1),(R Z5261 u112 112),(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨Z2658,Z6014,Z2658,Z2658⟩⟩,⟨⟨(R u65 Z202 65),Z3787,(R (R Z7073 u74 74) u95 95),(R u65 Z202 65)⟩,⟨(R u53 Z1041 53),(R Z4823 u78 78),(R u53 Z1041 53),(R u53 Z1041 53)⟩,⟨(R u117 Z1909 117),(R Z5405 u114 114),(R u117 Z1909 117),(R u117 Z1909 117)⟩,⟨(R u53 Z2808 53),Z6242,(R u53 Z2808 53),(R u53 Z2808 53)⟩⟩,⟨⟨Z384,(R Z4044 u78 78),Z7301,Z384⟩,⟨Z1189,Z4920,Z1189,Z1189⟩,⟨(R (R Z2082 u112 112) u120 120),(R (R Z5694 u114 114) u120 120),(R (R Z2082 u112 112) u120 120),(R (R Z2082 u112 112) u120 120)⟩,⟨(R u57 Z3010 57),(R Z6457 u95 95),(R u57 Z3010 57),(R u57 Z3010 57)⟩⟩,⟨⟨(R Z651 u109 109),Z4418,Z7520,(R Z651 u109 109)⟩,⟨(R u91 Z1424 91),Z5055,(R u91 Z1424 91),(R u91 Z1424 91)⟩,⟨Z2351,(R (R Z5820 u109 109) u112 112),Z2351,Z2351⟩,⟨Z3327,Z6716,Z3327,Z3327⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3611,Z6928,(R u65 Z34 65)⟩,⟨Z887,(R Z4735 u78 78),Z887,Z887⟩,⟨Z1773,(R Z5293 u112 112),Z1773,Z1773⟩,⟨Z2684,Z6077,Z2684,Z2684⟩⟩,⟨⟨Z254,Z3835,(R Z7116 u74 74),Z254⟩,⟨Z1098,(R (R Z4853 u78 78) u114 114),Z1098,Z1098⟩,⟨Z1967,(R Z5535 u112 112),Z1967,Z1967⟩,⟨Z2878,Z6288,Z2878,Z2878⟩⟩,⟨⟨Z493,(R Z4106 u120 120),(R Z7364 u95 95),Z493⟩,⟨(R u57 Z1242 57),(R Z4971 u109 109),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨(R u106 (R Z2184 u74 74) 106),(R (R Z5725 u109 109) u112 112),(R u106 (R Z2184 u74 74) 106),(R u106 (R Z2184 u74 74) 106)⟩,⟨(R Z3073 u64 64),Z6512,(R Z3073 u64 64),(R Z3073 u64 64)⟩⟩,⟨⟨Z668,(R Z4539 u120 120),(R Z7601 u95 95),Z668⟩,⟨Z1473,(R Z5108 u112 112),Z1473,Z1473⟩,⟨(R u47 Z2407 47),(R (R Z5842 u112 112) u114 114),(R u47 Z2407 47),(R u47 Z2407 47)⟩,⟨Z3382,(R Z6743 u74 74),Z3382,Z3382⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z118 65) 68),Z3675,(R Z6973 u95 95),(R u68 (R u65 Z118 65) 68)⟩,⟨Z950,(R (R Z4760 u78 78) u109 109),Z950,Z950⟩,⟨Z1816,Z5339,Z1816,Z1816⟩,⟨(R u53 Z2735 53),(R Z6129 u74 74),(R u53 Z2735 53),(R u53 Z2735 53)⟩⟩,⟨⟨Z316,Z3878,(R Z7156 u74 74),Z316⟩,⟨Z1121,(R (R Z4878 u78 78) u109 109),Z1121,Z1121⟩,⟨(R u47 Z1995 47),(R (R Z5568 u112 112) u120 120),(R u47 Z1995 47),(R u47 Z1995 47)⟩,⟨(R u121 Z2930 121),Z6330,(R u121 Z2930 121),(R u121 Z2930 121)⟩⟩,⟨⟨(R u4 Z554 4),Z4182,Z7428,(R u4 Z554 4)⟩,⟨Z1302,Z5009,Z1302,Z1302⟩,⟨Z2219,Z5746,Z2219,Z2219⟩,⟨(R u57 (R u53 Z3116 53) 57),Z6554,(R u57 (R u53 Z3116 53) 57),(R u57 (R u53 Z3116 53) 57)⟩⟩,⟨⟨(R u47 Z714 47),Z4620,Z7683,(R u47 Z714 47)⟩,⟨Z1518,(R (R Z5166 u109 109) u114 114),Z1518,Z1518⟩,⟨(R u47 Z2455 47),(R Z5860 u114 114),(R u47 Z2455 47),(R u47 Z2455 47)⟩,⟨Z3428,Z6783,Z3428,Z3428⟩⟩⟩,⟨⟨⟨(R u68 Z165 68),Z3738,Z7032,(R u68 Z165 68)⟩,⟨(R u4 Z990 4),(R Z4788 u78 78),(R u4 Z990 4),(R u4 Z990 4)⟩,⟨(R u68 Z1857 68),Z5389,(R u68 Z1857 68),(R u68 Z1857 68)⟩,⟨(R u117 Z2752 117),Z6176,(R u117 Z2752 117),(R u117 Z2752 117)⟩⟩,⟨⟨(R u4 Z345 4),(R Z3987 u78 78),Z7200,(R u4 Z345 4)⟩,⟨Z1150,(R (R Z4894 u78 78) u120 120),Z1150,Z1150⟩,⟨Z2033,(R Z5657 u114 114),Z2033,Z2033⟩,⟨Z2946,Z6379,Z2946,Z2946⟩⟩,⟨⟨Z602,Z4258,(R Z7457 u95 95),Z602⟩,⟨(R u91 Z1375 91),(R (R Z5036 u112 112) u114 114),(R u91 Z1375 91),(R u91 Z1375 91)⟩,⟨(R Z2264 u42 42),(R (R Z5798 u112 112) u120 120),(R Z2264 u42 42),(R Z2264 u42 42)⟩,⟨(R u128 Z3200 128),Z6622,(R u128 Z3200 128),(R u128 Z3200 128)⟩⟩,⟨⟨(R Z752 u95 95),(R Z4662 u112 112),Z7752,(R Z752 u95 95)⟩,⟨Z1573,Z5186,Z1573,Z1573⟩,⟨(R u121 (R u117 Z2544 117) 121),Z5966,(R u121 (R u117 Z2544 117) 121),(R u121 (R u117 Z2544 117) 121)⟩,⟨Z3500,Z6827,Z3500,Z3500⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3585,(R Z6895 u74 74),(R u65 Z21 65)⟩,⟨(R (R Z806 u78 78) u112 112),Z4706,(R (R Z806 u78 78) u112 112),(R (R Z806 u78 78) u112 112)⟩,⟨Z1706,Z5267,Z1706,Z1706⟩,⟨Z2666,Z6038,Z2666,Z2666⟩⟩,⟨⟨(R u65 Z212 65),Z3803,(R Z7080 u74 74),(R u65 Z212 65)⟩,⟨(R u117 Z1059 117),(R Z4840 u78 78),(R u117 Z1059 117),(R u117 Z1059 117)⟩,⟨Z1937,Z5411,Z1937,Z1937⟩,⟨(R u53 Z2818 53),Z6256,(R u53 Z2818 53),(R u53 Z2818 53)⟩⟩,⟨⟨(R u1 Z398 1),(R Z4048 u78 78),(R Z7323 u95 95),(R u1 Z398 1)⟩,⟨(R Z1203 u32 32),(R Z4930 u112 112),(R Z1203 u32 32),(R Z1203 u32 32)⟩,⟨(R u121 (R u106 Z2112 106) 121),Z5699,(R u121 (R u106 Z2112 106) 121),(R u121 (R u106 Z2112 106) 121)⟩,⟨(R u121 Z3027 121),Z6469,(R u121 Z3027 121),(R u121 Z3027 121)⟩⟩,⟨⟨Z656,Z4502,Z7529,Z656⟩,⟨(R u91 Z1429 91),Z5072,(R u91 Z1429 91),(R u91 Z1429 91)⟩,⟨Z2358,(R (R (R Z5824 u109 109) u114 114) u120 120),Z2358,Z2358⟩,⟨Z3351,(R Z6722 u95 95),Z3351,Z3351⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z39 1) 4),Z3633,Z6936,(R u4 (R u1 Z39 1) 4)⟩,⟨Z911,(R (R Z4743 u78 78) u109 109),Z911,Z911⟩,⟨Z1789,(R Z5297 u112 112),Z1789,Z1789⟩,⟨(R (R Z2713 u114 114) u120 120),Z6086,(R (R Z2713 u114 114) u120 120),(R (R Z2713 u114 114) u120 120)⟩⟩,⟨⟨(R Z275 u78 78),Z3858,(R Z7126 u74 74),(R Z275 u78 78)⟩,⟨Z1103,(R Z4857 u78 78),Z1103,Z1103⟩,⟨Z1971,(R Z5551 u109 109),Z1971,Z1971⟩,⟨(R Z2885 u64 64),Z6302,(R Z2885 u64 64),(R Z2885 u64 64)⟩⟩,⟨⟨Z523,Z4120,Z7386,Z523⟩,⟨(R u121 Z1268 121),Z4978,(R u121 Z1268 121),(R u121 Z1268 121)⟩,⟨(R u106 (R Z2188 u74 74) 106),(R Z5730 u109 109),(R u106 (R Z2188 u74 74) 106),(R u106 (R Z2188 u74 74) 106)⟩,⟨(R u128 Z3083 128),Z6526,(R u128 Z3083 128),(R u128 Z3083 128)⟩⟩,⟨⟨Z672,Z4552,Z7645,Z672⟩,⟨(R Z1496 u95 95),Z5114,(R Z1496 u95 95),(R Z1496 u95 95)⟩,⟨(R u47 Z2411 47),(R Z5846 u112 112),(R u47 Z2411 47),(R u47 Z2411 47)⟩,⟨Z3388,Z6750,Z3388,Z3388⟩⟩⟩,⟨⟨⟨(R u4 Z152 4),Z3691,Z6986,(R u4 Z152 4)⟩,⟨(R u91 Z961 91),(R (R Z4764 u78 78) u120 120),(R u91 Z961 91),(R u91 Z961 91)⟩,⟨(R u4 Z1827 4),(R Z5365 u109 109),(R u4 Z1827 4),(R u4 Z1827 4)⟩,⟨(R u117 Z2739 117),(R Z6142 u74 74),(R u117 Z2739 117),(R u117 Z2739 117)⟩⟩,⟨⟨Z323,Z3882,(R Z7168 u74 74),Z323⟩,⟨Z1125,(R (R Z4882 u78 78) u109 109),Z1125,Z1125⟩,⟨Z2010,(R Z5572 u114 114),Z2010,Z2010⟩,⟨(R u121 Z2934 121),Z6336,(R u121 Z2934 121),(R u121 Z2934 121)⟩⟩,⟨⟨(R u4 Z561 4),Z4206,Z7434,(R u4 Z561 4)⟩,⟨Z1311,(R Z5022 u112 112),Z1311,Z1311⟩,⟨(R Z2236 u111 111),Z5750,(R Z2236 u111 111),(R Z2236 u111 111)⟩,⟨(R u121 (R u117 Z3142 117) 121),(R Z6577 u95 95),(R u121 (R u117 Z3142 117) 121),(R u121 (R u117 Z3142 117) 121)⟩⟩,⟨⟨(R u47 Z718 47),(R Z4630 u109 109),Z7695,(R u47 Z718 47)⟩,⟨(R u96 Z1527 96),(R (R Z5172 u112 112) u114 114),(R u96 Z1527 96),(R u96 Z1527 96)⟩,⟨(R u47 Z2461 47),(R Z5865 u120 120),(R u47 Z2461 47),(R u47 Z2461 47)⟩,⟨Z3456,Z6789,Z3456,Z3456⟩⟩⟩,⟨⟨⟨(R u68 Z169 68),Z3756,(R Z7056 u74 74),(R u68 Z169 68)⟩,⟨(R u68 Z1006 68),(R (R Z4793 u78 78) u114 114),(R u68 Z1006 68),(R u68 Z1006 68)⟩,⟨(R u68 Z1863 68),(R (R Z5393 u109 109) u120 120),(R u68 Z1863 68),(R u68 Z1863 68)⟩,⟨(R u53 Z2757 53),Z6194,(R u53 Z2757 53),(R u53 Z2757 53)⟩⟩,⟨⟨(R u4 Z352 4),(R Z4008 u78 78),Z7251,(R u4 Z352 4)⟩,⟨Z1158,(R (R Z4899 u78 78) u120 120),Z1158,Z1158⟩,⟨Z2046,(R Z5672 u109 109),Z2046,Z2046⟩,⟨(R u57 Z2951 57),Z6394,(R u57 Z2951 57),(R u57 Z2951 57)⟩⟩,⟨⟨Z618,(R Z4282 u109 109),Z7475,Z618⟩,⟨(R (R u91 Z1389 91) u95 95),(R Z5040 u112 112),(R (R u91 Z1389 91) u95 95),(R (R u91 Z1389 91) u95 95)⟩,⟨(R u106 Z2272 106),(R Z5802 u114 114),(R u106 Z2272 106),(R u106 Z2272 106)⟩,⟨(R u47 Z3231 47),Z6638,(R u47 Z3231 47),(R u47 Z3231 47)⟩⟩,⟨⟨(R (R Z756 u95 95) u111 111),(R Z4670 u112 112),Z7759,(R (R Z756 u95 95) u111 111)⟩,⟨(R u96 Z1643 96),Z5197,(R u96 Z1643 96),(R u96 Z1643 96)⟩,⟨Z2580,Z5978,Z2580,Z2580⟩,⟨Z3527,(R Z6839 u95 95),Z3527,Z3527⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3534,(R Z6850 u95 95),(R u1 Z7 1)⟩,⟨Z767,(R (R Z4679 u114 114) u120 120),Z7797,Z767⟩,⟨(R u128 (R u96 Z1648 96) 128),(R Z5228 u112 112),(R u128 (R u96 Z1648 96) 128),(R u128 (R u96 Z1648 96) 128)⟩,⟨Z2623,Z5992,Z2623,Z2623⟩⟩,⟨⟨(R u68 Z174 68),Z3775,(R Z7063 u74 74),(R u68 Z174 68)⟩,⟨(R u68 Z1015 68),(R Z4798 u78 78),(R u68 Z1015 68),(R u68 Z1015 68)⟩,⟨(R u53 Z1885 53),(R Z5398 u112 112),(R u53 Z1885 53),(R u53 Z1885 53)⟩,⟨(R u53 Z2762 53),Z6214,(R u53 Z2762 53),(R u53 Z2762 53)⟩⟩,⟨⟨(R u68 Z367 68),(R (R Z4026 u78 78) u114 114),Z7294,(R u68 Z367 68)⟩,⟨(R Z1177 u95 95),Z4905,(R Z1177 u95 95),(R Z1177 u95 95)⟩,⟨Z2056,(R Z5685 u109 109),Z2056,Z2056⟩,⟨(R u121 (R u106 Z2978 106) 121),Z6422,(R u121 (R u106 Z2978 106) 121),(R u121 (R u106 Z2978 106) 121)⟩⟩,⟨⟨Z637,Z4302,Z7502,Z637⟩,⟨Z1394,(R Z5046 u114 114),Z1394,Z1394⟩,⟨(R Z2293 u112 112),(R Z5812 u120 120),(R Z2293 u112 112),(R Z2293 u112 112)⟩,⟨(R u128 (R u96 Z3297 96) 128),Z6658,(R u128 (R u96 Z3297 96) 128),(R u128 (R u96 Z3297 96) 128)⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3594,(R Z6908 u95 95),(R u65 Z26 65)⟩,⟨(R u65 Z845 65),(R Z4718 u120 120),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨(R u106 Z1740 106),Z5284,(R u106 Z1740 106),(R u106 Z1740 106)⟩,⟨Z2671,Z6050,Z2671,Z2671⟩⟩,⟨⟨Z225,Z3826,(R Z7091 u74 74),Z225⟩,⟨(R u117 Z1069 117),(R (R Z4845 u78 78) u120 120),(R u117 Z1069 117),(R u117 Z1069 117)⟩,⟨Z1957,Z5417,Z1957,Z1957⟩,⟨(R u117 Z2844 117),Z6270,(R u117 Z2844 117),(R u117 Z2844 117)⟩⟩,⟨⟨(R u65 Z431 65),Z4080,Z7341,(R u65 Z431 65)⟩,⟨(R u96 Z1210 96),Z4941,(R u96 Z1210 96),(R u96 Z1210 96)⟩,⟨(R u106 Z2163 106),(R Z5718 u112 112),(R u106 Z2163 106),(R u106 Z2163 106)⟩,⟨(R u121 (R u91 Z3038 91) 121),Z6478,(R u121 (R u91 Z3038 91) 121),(R u121 (R u91 Z3038 91) 121)⟩⟩,⟨⟨Z661,(R Z4522 u109 109),Z7553,Z661⟩,⟨Z1448,(R Z5081 u112 112),Z1448,Z1448⟩,⟨(R u106 Z2391 106),(R (R Z5833 u109 109) u120 120),(R u106 Z2391 106),(R u106 Z2391 106)⟩,⟨Z3359,(R Z6733 u74 74),Z3359,Z3359⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z89 1) 4),Z3644,Z6944,(R u4 (R u1 Z89 1) 4)⟩,⟨Z917,(R Z4748 u78 78),Z917,Z917⟩,⟨Z1802,Z5312,Z1802,Z1802⟩,⟨(R (R Z2718 u114 114) u120 120),(R Z6108 u74 74),(R (R Z2718 u114 114) u120 120),(R (R Z2718 u114 114) u120 120)⟩⟩,⟨⟨Z301,Z3866,(R Z7135 u74 74),Z301⟩,⟨Z1113,(R Z4871 u78 78),Z1113,Z1113⟩,⟨Z1976,(R (R Z5559 u109 109) u112 112),Z1976,Z1976⟩,⟨(R u57 Z2920 57),(R Z6316 u95 95),(R u57 Z2920 57),(R u57 Z2920 57)⟩⟩,⟨⟨Z532,Z4154,Z7405,Z532⟩,⟨(R u121 (R u91 Z1277 91) 121),Z5001,(R u121 (R u91 Z1277 91) 121),(R u121 (R u91 Z1277 91) 121)⟩,⟨Z2197,(R Z5736 u112 112),Z2197,Z2197⟩,⟨(R u128 Z3091 128),Z6542,(R u128 Z3091 128),(R u128 Z3091 128)⟩⟩,⟨⟨Z707,(R Z4595 u112 112),(R Z7658 u95 95),Z707⟩,⟨Z1505,Z5145,Z1505,Z1505⟩,⟨(R u47 Z2416 47),(R Z5851 u112 112),(R u47 Z2416 47),(R u47 Z2416 47)⟩,⟨Z3417,(R Z6770 u95 95),Z3417,Z3417⟩⟩⟩,⟨⟨⟨(R u4 Z157 4),Z3725,(R Z7005 u95 95),(R u4 Z157 4)⟩,⟨(R u4 Z978 4),(R Z4773 u78 78),(R u4 Z978 4),(R u4 Z978 4)⟩,⟨(R u4 Z1836 4),Z5372,(R u4 Z1836 4),(R u4 Z1836 4)⟩,⟨(R u117 Z2744 117),(R Z6152 u74 74),(R u117 Z2744 117),(R u117 Z2744 117)⟩⟩,⟨⟨Z332,(R Z3950 u114 114),Z7182,Z332⟩,⟨Z1130,(R (R Z4887 u78 78) u112 112),Z1130,Z1130⟩,⟨(R Z2025 u111 111),Z5580,(R Z2025 u111 111),(R Z2025 u111 111)⟩,⟨(R u121 Z2939 121),Z6358,(R u121 Z2939 121),(R u121 Z2939 121)⟩⟩,⟨⟨(R u68 Z580 68),(R Z4230 u114 114),Z7445,(R u68 Z580 68)⟩,⟨Z1336,(R (R Z5029 u109 109) u112 112),Z1336,Z1336⟩,⟨(R Z2241 u111 111),(R Z5791 u109 109),(R Z2241 u111 111),(R Z2241 u111 111)⟩,⟨(R Z3181 u64 64),(R Z6588 u95 95),(R Z3181 u64 64),(R Z3181 u64 64)⟩⟩,⟨⟨(R u47 Z723 47),(R Z4646 u109 109),(R Z7735 u95 95),(R u47 Z723 47)⟩,⟨(R u96 Z1537 96),(R Z5178 u114 114),(R u96 Z1537 96),(R u96 Z1537 96)⟩,⟨Z2472,(R Z5870 u120 120),Z2472,Z2472⟩,⟨Z3475,Z6799,Z3475,Z3475⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z3548,Z6872,(R u1 Z11 1)⟩,⟨Z780,(R Z4690 u114 114),Z7838,Z780⟩,⟨(R u128 (R u96 Z1652 96) 128),Z5255,(R u128 (R u96 Z1652 96) 128),(R u128 (R u96 Z1652 96) 128)⟩,⟨Z2639,Z6006,Z2639,Z2639⟩⟩,⟨⟨(R u1 Z186 1),Z3782,(R Z7070 u74 74),(R u1 Z186 1)⟩,⟨(R u53 Z1027 53),(R (R Z4819 u78 78) u112 112),(R u53 Z1027 53),(R u53 Z1027 53)⟩,⟨(R u117 Z1900 117),(R Z5402 u112 112),(R u117 Z1900 117),(R u117 Z1900 117)⟩,⟨(R u117 Z2789 117),Z6234,(R u117 Z2789 117),(R u117 Z2789 117)⟩⟩,⟨⟨(R u68 Z377 68),(R Z4038 u78 78),(R Z7298 u95 95),(R u68 Z377 68)⟩,⟨(R Z1181 u95 95),(R Z4914 u112 112),(R Z1181 u95 95),(R Z1181 u95 95)⟩,⟨(R Z2079 u120 120),(R Z5691 u112 112),(R Z2079 u120 120),(R Z2079 u120 120)⟩,⟨(R u57 Z3000 57),Z6450,(R u57 Z3000 57),(R u57 Z3000 57)⟩⟩,⟨⟨(R (R Z648 u78 78) u109 109),(R Z4398 u114 114),(R Z7513 u95 95),(R (R Z648 u78 78) u109 109)⟩,⟨(R Z1418 u27 27),(R Z5052 u120 120),(R Z1418 u27 27),(R Z1418 u27 27)⟩,⟨Z2320,(R (R (R Z5817 u109 109) u112 112) u114 114),Z2320,Z2320⟩,⟨Z3319,Z6682,Z3319,Z3319⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3602,Z6920,(R u65 Z31 65)⟩,⟨Z879,Z4726,Z879,Z879⟩,⟨Z1765,(R Z5290 u109 109),Z1765,Z1765⟩,⟨Z2678,(R Z6066 u95 95),Z2678,Z2678⟩⟩,⟨⟨Z249,Z3830,(R Z7108 u74 74),Z249⟩,⟨Z1088,(R Z4850 u78 78),Z1088,Z1088⟩,⟨Z1964,(R Z5528 u120 120),Z1964,Z1964⟩,⟨(R u117 Z2848 117),Z6278,(R u117 Z2848 117),(R u117 Z2848 117)⟩⟩,⟨⟨(R Z462 u42 42),(R Z4094 u112 112),Z7357,(R Z462 u42 42)⟩,⟨(R u96 Z1222 96),Z4950,(R u96 Z1222 96),(R u96 Z1222 96)⟩,⟨(R u106 Z2176 106),Z5722,(R u106 Z2176 106),(R u106 Z2176 106)⟩,⟨Z3052,Z6502,Z3052,Z3052⟩⟩,⟨⟨Z665,(R Z4530 u114 114),Z7574,Z665⟩,⟨Z1470,Z5103,Z1470,Z1470⟩,⟨(R u47 Z2404 47),(R (R Z5838 u112 112) u114 114),(R u47 Z2404 47),(R u47 Z2404 47)⟩,⟨Z3376,(R Z6738 u74 74),Z3376,Z3376⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z115 65) 68),Z3651,Z6965,(R u68 (R u65 Z115 65) 68)⟩,⟨(R Z942 u27 27),(R Z4754 u78 78),(R Z942 u27 27),(R Z942 u27 27)⟩,⟨Z1813,(R Z5336 u120 120),Z1813,Z1813⟩,⟨(R u53 Z2729 53),(R Z6118 u74 74),(R u53 Z2729 53),(R u53 Z2729 53)⟩⟩,⟨⟨Z306,Z3875,(R Z7146 u74 74),Z306⟩,⟨Z1118,(R Z4875 u78 78),Z1118,Z1118⟩,⟨(R u47 Z1982 47),(R Z5565 u109 109),(R u47 Z1982 47),(R u47 Z1982 47)⟩,⟨(R u57 Z2927 57),Z6324,(R u57 Z2927 57),(R u57 Z2927 57)⟩⟩,⟨⟨Z546,(R Z4174 u120 120),Z7423,Z546⟩,⟨Z1289,(R Z5006 u114 114),Z1289,Z1289⟩,⟨(R u47 Z2208 47),(R Z5743 u120 120),(R u47 Z2208 47),(R u47 Z2208 47)⟩,⟨Z3098,Z6548,Z3098,Z3098⟩⟩,⟨⟨Z711,Z4617,Z7674,Z711⟩,⟨Z1509,(R Z5159 u114 114),Z1509,Z1509⟩,⟨(R u47 Z2420 47),(R Z5856 u114 114),(R u47 Z2420 47),(R u47 Z2420 47)⟩,⟨Z3424,Z6777,Z3424,Z3424⟩⟩⟩,⟨⟨⟨(R u68 Z162 68),Z3733,Z7022,(R u68 Z162 68)⟩,⟨(R u4 Z986 4),(R (R Z4780 u78 78) u120 120),(R u4 Z986 4),(R u4 Z986 4)⟩,⟨(R u68 Z1851 68),(R Z5386 u120 120),(R u68 Z1851 68),(R u68 Z1851 68)⟩,⟨(R u117 Z2749 117),(R Z6162 u74 74),(R u117 Z2749 117),(R u117 Z2749 117)⟩⟩,⟨⟨(R u4 Z339 4),(R Z3982 u78 78),(R Z7193 u95 95),(R u4 Z339 4)⟩,⟨Z1137,(R (R Z4891 u78 78) u114 114),Z1137,Z1137⟩,⟨(R Z2029 u111 111),Z5585,(R Z2029 u111 111),(R Z2029 u111 111)⟩,⟨(R u121 Z2943 121),Z6374,(R u121 Z2943 121),(R u121 Z2943 121)⟩⟩,⟨⟨(R u68 Z592 68),Z4242,Z7451,(R u68 Z592 68)⟩,⟨(R Z1340 u74 74),(R Z5033 u109 109),(R Z1340 u74 74),(R Z1340 u74 74)⟩,⟨Z2250,(R Z5795 u109 109),Z2250,Z2250⟩,⟨(R u128 Z3197 128),Z6608,(R u128 Z3197 128),(R u128 Z3197 128)⟩⟩,⟨⟨Z733,(R (R Z4650 u112 112) u114 114),Z7746,Z733⟩,⟨Z1567,(R Z5182 u114 114),Z1567,Z1567⟩,⟨(R u57 (R u53 Z2518 53) 57),Z5954,(R u57 (R u53 Z2518 53) 57),(R u57 (R u53 Z2518 53) 57)⟩,⟨Z3493,Z6819,Z3493,Z3493⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3568,(R Z6888 u74 74),(R u1 Z16 1)⟩,⟨(R Z784 u32 32),Z4697,(R Z784 u32 32),(R Z784 u32 32)⟩,⟨(R u65 Z1689 65),Z5263,(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨Z2660,Z6022,Z2660,Z2660⟩⟩,⟨⟨(R u65 Z206 65),Z3789,(R Z7076 u74 74),(R u65 Z206 65)⟩,⟨(R u117 Z1053 117),(R Z4824 u78 78),(R u117 Z1053 117),(R u117 Z1053 117)⟩,⟨(R u117 Z1913 117),(R Z5407 u114 114),(R u117 Z1913 117),(R u117 Z1913 117)⟩,⟨(R u53 Z2809 53),Z6246,(R u53 Z2809 53),(R u53 Z2809 53)⟩⟩,⟨⟨Z387,(R Z4045 u78 78),Z7302,Z387⟩,⟨Z1192,Z4923,Z1192,Z1192⟩,⟨Z2083,(R Z5696 u114 114),Z2083,Z2083⟩,⟨(R u57 Z3011 57),(R Z6458 u95 95),(R u57 Z3011 57),(R u57 Z3011 57)⟩⟩,⟨⟨Z653,Z4470,(R Z7522 u95 95),Z653⟩,⟨(R u96 (R u91 Z1425 91) 96),Z5056,(R u96 (R u91 Z1425 91) 96),(R u96 (R u91 Z1425 91) 96)⟩,⟨Z2352,(R (R Z5821 u109 109) u112 112),Z2352,Z2352⟩,⟨Z3331,Z6717,Z3331,Z3331⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z36 1) 4),Z3613,Z6930,(R u4 (R u1 Z36 1) 4)⟩,⟨Z888,(R Z4737 u78 78),Z888,Z888⟩,⟨Z1782,(R (R Z5294 u112 112) u120 120),Z1782,Z1782⟩,⟨Z2691,Z6078,Z2691,Z2691⟩⟩,⟨⟨Z257,Z3837,(R (R Z7119 u74 74) u95 95),Z257⟩,⟨Z1099,(R Z4854 u78 78),Z1099,Z1099⟩,⟨Z1968,Z5537,Z1968,Z1968⟩,⟨(R Z2880 u64 64),Z6294,(R Z2880 u64 64),(R Z2880 u64 64)⟩⟩,⟨⟨(R Z514 u27 27),(R Z4108 u120 120),(R Z7366 u95 95),(R Z514 u27 27)⟩,⟨(R u57 Z1253 57),(R Z4972 u112 112),(R u57 Z1253 57),(R u57 Z1253 57)⟩,⟨(R u106 (R Z2185 u74 74) 106),(R (R Z5726 u109 109) u114 114),(R u106 (R Z2185 u74 74) 106),(R u106 (R Z2185 u74 74) 106)⟩,⟨(R Z3074 u64 64),Z6514,(R Z3074 u64 64),(R Z3074 u64 64)⟩⟩,⟨⟨Z669,Z4542,Z7633,Z669⟩,⟨Z1479,(R Z5111 u120 120),Z1479,Z1479⟩,⟨(R u47 Z2408 47),(R (R Z5843 u112 112) u120 120),(R u47 Z2408 47),(R u47 Z2408 47)⟩,⟨Z3384,(R Z6744 u74 74),Z3384,Z3384⟩⟩⟩,⟨⟨⟨(R u4 Z143 4),Z3677,Z6976,(R u4 Z143 4)⟩,⟨(R u91 Z952 91),(R (R Z4761 u78 78) u112 112),(R u91 Z952 91),(R u91 Z952 91)⟩,⟨Z1818,Z5352,Z1818,Z1818⟩,⟨(R u53 Z2736 53),(R Z6130 u74 74),(R u53 Z2736 53),(R u53 Z2736 53)⟩⟩,⟨⟨Z317,Z3879,(R Z7159 u74 74),Z317⟩,⟨Z1122,(R (R (R Z4879 u78 78) u109 109) u120 120),Z1122,Z1122⟩,⟨Z2000,(R Z5569 u112 112),Z2000,Z2000⟩,⟨(R u121 Z2931 121),Z6332,(R u121 Z2931 121),(R u121 Z2931 121)⟩⟩,⟨⟨(R u4 Z555 4),Z4186,Z7429,(R u4 Z555 4)⟩,⟨Z1305,Z5010,Z1305,Z1305⟩,⟨Z2224,(R Z5747 u120 120),Z2224,Z2224⟩,⟨(R u57 (R u53 Z3122 53) 57),Z6556,(R u57 (R u53 Z3122 53) 57),(R u57 (R u53 Z3122 53) 57)⟩⟩,⟨⟨(R u47 Z715 47),(R (R Z4622 u109 109) u112 112),(R Z7688 u95 95),(R u47 Z715 47)⟩,⟨Z1519,(R (R Z5168 u109 109) u120 120),Z1519,Z1519⟩,⟨(R u47 Z2456 47),(R Z5861 u114 114),(R u47 Z2456 47),(R u47 Z2456 47)⟩,⟨Z3430,(R Z6784 u95 95),Z3430,Z3430⟩⟩⟩,⟨⟨⟨(R u68 Z166 68),Z3739,(R Z7038 u74 74),(R u68 Z166 68)⟩,⟨(R u68 Z999 68),(R Z4790 u78 78),(R u68 Z999 68),(R u68 Z999 68)⟩,⟨(R u68 Z1859 68),(R (R Z5390 u109 109) u112 112),(R u68 Z1859 68),(R u68 Z1859 68)⟩,⟨(R u53 Z2754 53),Z6178,(R u53 Z2754 53),(R u53 Z2754 53)⟩⟩,⟨⟨(R u4 Z346 4),(R Z3988 u78 78),Z7228,(R u4 Z346 4)⟩,⟨Z1151,(R Z4895 u78 78),Z1151,Z1151⟩,⟨Z2038,Z5660,Z2038,Z2038⟩,⟨(R u57 Z2947 57),Z6380,(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨Z603,Z4270,(R Z7459 u95 95),Z603⟩,⟨(R u91 Z1377 91),(R Z5037 u112 112),(R u91 Z1377 91),(R u91 Z1377 91)⟩,⟨(R Z2268 u42 42),(R Z5799 u112 112),(R Z2268 u42 42),(R Z2268 u42 42)⟩,⟨Z3209,Z6630,Z3209,Z3209⟩⟩,⟨⟨(R Z753 u111 111),(R Z4663 u112 112),Z7754,(R Z753 u111 111)⟩,⟨(R (R Z1574 u27 27) u32 32),(R Z5189 u120 120),(R (R Z1574 u27 27) u32 32),(R (R Z1574 u27 27) u32 32)⟩,⟨(R u121 (R u117 Z2550 117) 121),Z5968,(R u121 (R u117 Z2550 117) 121),(R u121 (R u117 Z2550 117) 121)⟩,⟨Z3501,Z6829,Z3501,Z3501⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3586,(R Z6897 u74 74),(R u65 Z22 65)⟩,⟨(R u1 Z814 1),Z4707,(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z1712,(R Z5277 u109 109),Z1712,Z1712⟩,⟨Z2667,Z6040,Z2667,Z2667⟩⟩,⟨⟨(R u65 Z213 65),Z3805,(R Z7083 u74 74),(R u65 Z213 65)⟩,⟨(R u117 Z1062 117),(R (R Z4841 u78 78) u109 109),(R u117 Z1062 117),(R u117 Z1062 117)⟩,⟨Z1939,(R Z5412 u120 120),Z1939,Z1939⟩,⟨(R u53 Z2819 53),(R Z6258 u95 95),(R u53 Z2819 53),(R u53 Z2819 53)⟩⟩,⟨⟨(R u65 Z424 65),Z4050,Z7330,(R u65 Z424 65)⟩,⟨Z1205,Z4932,Z1205,Z1205⟩,⟨(R u121 (R u106 Z2117 106) 121),(R Z5703 u120 120),(R u121 (R u106 Z2117 106) 121),(R u121 (R u106 Z2117 106) 121)⟩,⟨(R u121 Z3028 121),Z6470,(R u121 Z3028 121),(R u121 Z3028 121)⟩⟩,⟨⟨Z657,Z4506,(R Z7533 u95 95),Z657⟩,⟨(R u96 Z1433 96),Z5074,(R u96 Z1433 96),(R u96 Z1433 96)⟩,⟨Z2362,(R (R Z5827 u109 109) u114 114),Z2362,Z2362⟩,⟨Z3352,Z6724,Z3352,Z3352⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z62 65) 68),Z3637,(R Z6937 u95 95),(R u68 (R u65 Z62 65) 68)⟩,⟨(R Z913 u114 114),(R (R Z4744 u78 78) u112 112),(R Z913 u114 114),(R Z913 u114 114)⟩,⟨Z1790,(R Z5298 u114 114),Z1790,Z1790⟩,⟨(R (R Z2714 u114 114) u120 120),Z6088,(R (R Z2714 u114 114) u120 120),(R (R Z2714 u114 114) u120 120)⟩⟩,⟨⟨(R Z276 u78 78),Z3859,(R (R Z7128 u74 74) u95 95),(R Z276 u78 78)⟩,⟨Z1105,(R Z4858 u78 78),Z1105,Z1105⟩,⟨Z1972,(R Z5552 u112 112),Z1972,Z1972⟩,⟨(R u57 Z2914 57),Z6306,(R u57 Z2914 57),(R u57 Z2914 57)⟩⟩,⟨⟨(R u91 Z525 91),Z4122,Z7393,(R u91 Z525 91)⟩,⟨(R u121 Z1270 121),Z4991,(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨Z2189,(R Z5731 u109 109),Z2189,Z2189⟩,⟨(R u128 Z3084 128),(R Z6536 u95 95),(R u128 Z3084 128),(R u128 Z3084 128)⟩⟩,⟨⟨Z676,(R Z4590 u109 109),Z7646,Z676⟩,⟨(R Z1497 u95 95),(R Z5131 u112 112),(R Z1497 u95 95),(R Z1497 u95 95)⟩,⟨(R u47 Z2412 47),(R (R Z5847 u112 112) u120 120),(R u47 Z2412 47),(R u47 Z2412 47)⟩,⟨Z3390,Z6764,Z3390,Z3390⟩⟩⟩,⟨⟨⟨(R u4 Z153 4),Z3694,Z6990,(R u4 Z153 4)⟩,⟨Z966,(R Z4765 u78 78),Z966,Z966⟩,⟨(R u4 Z1828 4),(R Z5366 u112 112),(R u4 Z1828 4),(R u4 Z1828 4)⟩,⟨(R u117 Z2740 117),(R Z6145 u74 74),(R u117 Z2740 117),(R u117 Z2740 117)⟩⟩,⟨⟨Z327,Z3883,Z7173,Z327⟩,⟨Z1126,(R (R (R Z4883 u78 78) u112 112) u114 114),Z1126,Z1126⟩,⟨Z2013,(R Z5576 u114 114),Z2013,Z2013⟩,⟨(R u121 Z2935 121),Z6342,(R u121 Z2935 121),(R u121 Z2935 121)⟩⟩,⟨⟨(R u4 Z563 4),Z4210,Z7438,(R u4 Z563 4)⟩,⟨Z1313,(R Z5025 u120 120),Z1313,Z1313⟩,⟨(R Z2237 u111 111),Z5751,(R Z2237 u111 111),(R Z2237 u111 111)⟩,⟨(R u121 (R u117 Z3149 117) 121),(R Z6578 u95 95),(R u121 (R u117 Z3149 117) 121),(R u121 (R u117 Z3149 117) 121)⟩⟩,⟨⟨Z719,(R (R Z4634 u109 109) u120 120),(R Z7703 u95 95),Z719⟩,⟨(R u96 Z1528 96),(R (R Z5174 u112 112) u120 120),(R u96 Z1528 96),(R u96 Z1528 96)⟩,⟨(R u47 Z2463 47),Z5866,(R u47 Z2463 47),(R u47 Z2463 47)⟩,⟨Z3469,Z6791,Z3469,Z3469⟩⟩⟩,⟨⟨⟨(R u68 Z170 68),Z3759,(R Z7057 u74 74),(R u68 Z170 68)⟩,⟨(R u68 Z1008 68),(R Z4794 u78 78),(R u68 Z1008 68),(R u68 Z1008 68)⟩,⟨(R u68 Z1864 68),(R Z5394 u109 109),(R u68 Z1864 68),(R u68 Z1864 68)⟩,⟨(R u53 Z2758 53),Z6202,(R u53 Z2758 53),(R u53 Z2758 53)⟩⟩,⟨⟨(R u4 Z353 4),(R (R Z4020 u78 78) u109 109),Z7255,(R u4 Z353 4)⟩,⟨Z1161,(R (R Z4900 u78 78) u120 120),Z1161,Z1161⟩,⟨Z2047,(R Z5673 u112 112),Z2047,Z2047⟩,⟨(R u57 Z2953 57),Z6402,(R u57 Z2953 57),(R u57 Z2953 57)⟩⟩,⟨⟨Z619,(R Z4286 u112 112),Z7477,Z619⟩,⟨(R (R u91 Z1390 91) u95 95),(R Z5041 u112 112),(R (R u91 Z1390 91) u95 95),(R (R u91 Z1390 91) u95 95)⟩,⟨Z2276,(R Z5804 u114 114),Z2276,Z2276⟩,⟨(R Z3233 u64 64),Z6646,(R Z3233 u64 64),(R Z3233 u64 64)⟩⟩,⟨⟨(R (R Z757 u95 95) u111 111),(R Z4671 u112 112),Z7764,(R (R Z757 u95 95) u111 111)⟩,⟨(R u96 Z1644 96),Z5199,(R u96 Z1644 96),(R u96 Z1644 96)⟩,⟨Z2581,Z5982,Z2581,Z2581⟩,⟨Z3528,Z6842,Z3528,Z3528⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3540,(R Z6852 u95 95),(R u1 Z8 1)⟩,⟨Z771,(R Z4681 u114 114),Z7806,Z771⟩,⟨(R u96 Z1649 96),Z5230,(R u96 Z1649 96),(R u96 Z1649 96)⟩,⟨Z2634,(R Z5994 u95 95),Z2634,Z2634⟩⟩,⟨⟨Z175,Z3776,(R Z7064 u74 74),Z175⟩,⟨(R u68 Z1016 68),(R Z4815 u78 78),(R u68 Z1016 68),(R u68 Z1016 68)⟩,⟨(R u53 Z1888 53),(R (R Z5399 u112 112) u120 120),(R u53 Z1888 53),(R u53 Z1888 53)⟩,⟨(R u53 Z2763 53),Z6218,(R u53 Z2763 53),(R u53 Z2763 53)⟩⟩,⟨⟨(R u68 Z371 68),(R Z4032 u78 78),Z7295,(R u68 Z371 68)⟩,⟨Z1178,Z4907,Z1178,Z1178⟩,⟨Z2057,(R Z5686 u109 109),Z2057,Z2057⟩,⟨(R u121 Z2979 121),Z6426,(R u121 Z2979 121),(R u121 Z2979 121)⟩⟩,⟨⟨Z639,Z4310,(R Z7503 u95 95),Z639⟩,⟨Z1410,(R Z5047 u120 120),Z1410,Z1410⟩,⟨(R u47 Z2299 47),(R Z5813 u120 120),(R u47 Z2299 47),(R u47 Z2299 47)⟩,⟨(R u128 (R u96 Z3303 96) 128),Z6660,(R u128 (R u96 Z3303 96) 128),(R u128 (R u96 Z3303 96) 128)⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3595,Z6910,(R u65 Z28 65)⟩,⟨(R u65 Z849 65),(R Z4719 u120 120),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R u106 Z1743 106),(R (R Z5285 u109 109) u112 112),(R u106 Z1743 106),(R u106 Z1743 106)⟩,⟨Z2673,Z6054,Z2673,Z2673⟩⟩,⟨⟨Z228,Z3827,(R Z7093 u74 74),Z228⟩,⟨Z1070,(R Z4846 u78 78),Z1070,Z1070⟩,⟨Z1959,Z5521,Z1959,Z1959⟩,⟨(R u117 Z2845 117),Z6272,(R u117 Z2845 117),(R u117 Z2845 117)⟩⟩,⟨⟨(R Z436 u74 74),Z4088,Z7349,(R Z436 u74 74)⟩,⟨(R u96 Z1213 96),(R Z4944 u109 109),(R u96 Z1213 96),(R u96 Z1213 96)⟩,⟨(R u106 Z2164 106),(R Z5719 u114 114),(R u106 Z2164 106),(R u106 Z2164 106)⟩,⟨(R u121 Z3039 121),Z6480,(R u121 Z3039 121),(R u121 Z3039 121)⟩⟩,⟨⟨Z662,(R Z4526 u112 112),Z7555,Z662⟩,⟨Z1450,(R Z5084 u120 120),Z1450,Z1450⟩,⟨(R (R (R Z2398 u78 78) u109 109) u112 112),(R (R Z5834 u109 109) u120 120),(R (R (R Z2398 u78 78) u109 109) u112 112),(R (R (R Z2398 u78 78) u109 109) u112 112)⟩,⟨Z3372,(R Z6734 u74 74),Z3372,Z3372⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z90 1) 4),Z3645,Z6949,(R u4 (R u1 Z90 1) 4)⟩,⟨(R Z938 u27 27),(R Z4749 u78 78),(R Z938 u27 27),(R Z938 u27 27)⟩,⟨Z1803,Z5329,Z1803,Z1803⟩,⟨(R u53 Z2721 53),(R Z6110 u74 74),(R u53 Z2721 53),(R u53 Z2721 53)⟩⟩,⟨⟨Z302,Z3868,(R (R Z7139 u74 74) u95 95),Z302⟩,⟨Z1114,(R (R Z4872 u78 78) u120 120),Z1114,Z1114⟩,⟨Z1977,(R Z5561 u109 109),Z1977,Z1977⟩,⟨(R u57 Z2921 57),Z6318,(R u57 Z2921 57),(R u57 Z2921 57)⟩⟩,⟨⟨(R u91 Z535 91),(R Z4158 u109 109),Z7407,(R u91 Z535 91)⟩,⟨(R u121 Z1279 121),Z5003,(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨Z2198,(R Z5737 u112 112),Z2198,Z2198⟩,⟨(R u128 Z3095 128),Z6544,(R u128 Z3095 128),(R u128 Z3095 128)⟩⟩,⟨⟨Z708,(R Z4596 u112 112),Z7661,Z708⟩,⟨Z1506,Z5147,Z1506,Z1506⟩,⟨(R u47 Z2417 47),(R Z5852 u112 112),(R u47 Z2417 47),(R u47 Z2417 47)⟩,⟨Z3418,Z6773,Z3418,Z3418⟩⟩⟩,⟨⟨⟨(R u4 Z158 4),Z3727,(R Z7007 u95 95),(R u4 Z158 4)⟩,⟨(R u4 Z980 4),(R Z4775 u78 78),(R u4 Z980 4),(R u4 Z980 4)⟩,⟨(R u4 Z1837 4),(R Z5382 u109 109),(R u4 Z1837 4),(R u4 Z1837 4)⟩,⟨(R u117 Z2745 117),(R Z6153 u74 74),(R u117 Z2745 117),(R u117 Z2745 117)⟩⟩,⟨⟨Z333,Z3954,Z7186,Z333⟩,⟨Z1132,(R (R Z4888 u78 78) u112 112),Z1132,Z1132⟩,⟨Z2026,(R Z5582 u120 120),Z2026,Z2026⟩,⟨(R u121 Z2940 121),Z6362,(R u121 Z2940 121),(R u121 Z2940 121)⟩⟩,⟨⟨(R u68 Z581 68),Z4234,Z7447,(R u68 Z581 68)⟩,⟨(R Z1337 u74 74),(R (R Z5030 u109 109) u114 114),(R Z1337 u74 74),(R Z1337 u74 74)⟩,⟨Z2242,(R (R Z5792 u109 109) u120 120),Z2242,Z2242⟩,⟨(R Z3182 u64 64),(R Z6594 u95 95),(R Z3182 u64 64),(R Z3182 u64 64)⟩⟩,⟨⟨(R u47 Z724 47),(R Z4647 u109 109),(R Z7737 u95 95),(R u47 Z724 47)⟩,⟨(R u96 Z1539 96),(R (R Z5179 u114 114) u120 120),(R u96 Z1539 96),(R u96 Z1539 96)⟩,⟨(R Z2480 u64 64),(R Z5871 u120 120),(R Z2480 u64 64),(R Z2480 u64 64)⟩,⟨Z3488,Z6800,Z3488,Z3488⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3550,Z6874,(R u1 Z12 1)⟩,⟨(R Z781 u32 32),(R Z4692 u114 114),(R Z781 u32 32),(R Z781 u32 32)⟩,⟨(R u96 (R Z1653 u95 95) 96),Z5257,(R u96 (R Z1653 u95 95) 96),(R u96 (R Z1653 u95 95) 96)⟩,⟨Z2646,Z6010,Z2646,Z2646⟩⟩,⟨⟨(R u1 Z192 1),Z3784,(R Z7071 u74 74),(R u1 Z192 1)⟩,⟨(R u53 Z1032 53),(R (R Z4820 u78 78) u114 114),(R u53 Z1032 53),(R u53 Z1032 53)⟩,⟨(R u117 Z1903 117),(R Z5403 u114 114),(R u117 Z1903 117),(R u117 Z1903 117)⟩,⟨Z2806,Z6236,Z2806,Z2806⟩⟩,⟨⟨(R u68 Z378 68),(R Z4040 u78 78),Z7299,(R u68 Z378 68)⟩,⟨Z1182,(R Z4917 u120 120),Z1182,Z1182⟩,⟨(R (R Z2080 u112 112) u120 120),(R Z5692 u112 112),(R (R Z2080 u112 112) u120 120),(R (R Z2080 u112 112) u120 120)⟩,⟨(R u57 Z3001 57),Z6453,(R u57 Z3001 57),(R u57 Z3001 57)⟩⟩,⟨⟨(R (R Z649 u78 78) u109 109),(R Z4406 u120 120),Z7516,(R (R Z649 u78 78) u109 109)⟩,⟨(R (R Z1419 u27 27) u32 32),(R Z5053 u120 120),(R (R Z1419 u27 27) u32 32),(R (R Z1419 u27 27) u32 32)⟩,⟨Z2348,(R (R Z5818 u109 109) u112 112),Z2348,Z2348⟩,⟨Z3321,Z6694,Z3321,Z3321⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3606,Z6922,(R u65 Z32 65)⟩,⟨Z882,Z4730,Z882,Z882⟩,⟨Z1768,(R Z5291 u109 109),Z1768,Z1768⟩,⟨Z2679,Z6070,Z2679,Z2679⟩⟩,⟨⟨Z250,Z3832,(R Z7112 u74 74),Z250⟩,⟨Z1090,(R (R Z4851 u78 78) u109 109),Z1090,Z1090⟩,⟨Z1965,Z5531,Z1965,Z1965⟩,⟨Z2866,Z6280,Z2866,Z2866⟩⟩,⟨⟨(R Z464 u42 42),(R Z4095 u112 112),Z7358,(R Z464 u42 42)⟩,⟨(R Z1231 u120 120),Z4951,(R Z1231 u120 120),(R Z1231 u120 120)⟩,⟨(R u106 Z2179 106),Z5723,(R u106 Z2179 106),(R u106 Z2179 106)⟩,⟨Z3066,Z6506,Z3066,Z3066⟩⟩,⟨⟨Z666,Z4535,Z7576,Z666⟩,⟨Z1471,Z5104,Z1471,Z1471⟩,⟨(R u47 Z2405 47),(R (R (R Z5839 u112 112) u114 114) u120 120),(R u47 Z2405 47),(R u47 Z2405 47)⟩,⟨Z3378,(R (R Z6739 u74 74) u95 95),Z3378,Z3378⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z116 65) 68),Z3670,Z6967,(R u68 (R u65 Z116 65) 68)⟩,⟨(R u91 Z945 91),(R Z4756 u78 78),(R u91 Z945 91),(R u91 Z945 91)⟩,⟨Z1814,Z5337,Z1814,Z1814⟩,⟨(R u53 Z2731 53),(R Z6122 u74 74),(R u53 Z2731 53),(R u53 Z2731 53)⟩⟩,⟨⟨Z310,Z3876,(R Z7150 u74 74),Z310⟩,⟨Z1119,(R (R (R Z4876 u78 78) u109 109) u112 112),Z1119,Z1119⟩,⟨Z1984,(R (R Z5566 u112 112) u114 114),Z1984,Z1984⟩,⟨(R u57 Z2928 57),Z6326,(R u57 Z2928 57),(R u57 Z2928 57)⟩⟩,⟨⟨(R u4 Z548 4),(R Z4175 u120 120),Z7424,(R u4 Z548 4)⟩,⟨Z1299,Z5007,Z1299,Z1299⟩,⟨Z2213,Z5744,Z2213,Z2213⟩,⟨Z3102,Z6549,Z3102,Z3102⟩⟩,⟨⟨(R u47 Z712 47),Z4618,Z7676,(R u47 Z712 47)⟩,⟨Z1510,Z5164,Z1510,Z1510⟩,⟨(R u47 Z2421 47),(R (R Z5858 u114 114) u120 120),(R u47 Z2421 47),(R u47 Z2421 47)⟩,⟨Z3425,Z6781,Z3425,Z3425⟩⟩⟩,⟨⟨⟨(R u68 Z163 68),Z3735,Z7023,(R u68 Z163 68)⟩,⟨(R u4 Z987 4),(R Z4783 u78 78),(R u4 Z987 4),(R u4 Z987 4)⟩,⟨(R u68 Z1853 68),Z5387,(R u68 Z1853 68),(R u68 Z1853 68)⟩,⟨(R u117 Z2750 117),Z6170,(R u117 Z2750 117),(R u117 Z2750 117)⟩⟩,⟨⟨(R u4 Z340 4),(R Z3984 u78 78),Z7196,(R u4 Z340 4)⟩,⟨Z1143,(R (R Z4892 u78 78) u114 114),Z1143,Z1143⟩,⟨Z2030,Z5586,Z2030,Z2030⟩,⟨(R u121 Z2944 121),Z6377,(R u121 Z2944 121),(R u121 Z2944 121)⟩⟩,⟨⟨(R Z595 u74 74),Z4246,(R Z7455 u95 95),(R Z595 u74 74)⟩,⟨(R u91 Z1369 91),(R Z5034 u109 109),(R u91 Z1369 91),(R u91 Z1369 91)⟩,⟨Z2259,(R (R Z5796 u112 112) u114 114),Z2259,Z2259⟩,⟨(R u128 Z3198 128),Z6610,(R u128 Z3198 128),(R u128 Z3198 128)⟩⟩,⟨⟨Z736,(R (R Z4658 u112 112) u120 120),Z7748,Z736⟩,⟨Z1568,(R Z5183 u120 120),Z1568,Z1568⟩,⟨(R u57 (R u53 Z2524 53) 57),(R Z5958 u74 74),(R u57 (R u53 Z2524 53) 57),(R u57 (R u53 Z2524 53) 57)⟩,⟨Z3495,Z6823,Z3495,Z3495⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3581,(R Z6891 u74 74),(R u1 Z18 1)⟩,⟨(R u96 Z790 96),Z4698,(R u96 Z790 96),(R u96 Z790 96)⟩,⟨(R u65 Z1698 65),Z5265,(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨Z2661,(R Z6030 u74 74),Z2661,Z2661⟩⟩,⟨⟨(R u65 Z207 65),Z3799,(R Z7077 u74 74),(R u65 Z207 65)⟩,⟨(R u117 Z1056 117),(R Z4825 u78 78),(R u117 Z1056 117),(R u117 Z1056 117)⟩,⟨Z1924,(R Z5408 u120 120),Z1924,Z1924⟩,⟨(R u53 Z2810 53),Z6250,(R u53 Z2810 53),(R u53 Z2810 53)⟩⟩,⟨⟨(R u1 Z389 1),(R Z4046 u78 78),Z7303,(R u1 Z389 1)⟩,⟨Z1195,Z4926,Z1195,Z1195⟩,⟨(R u57 Z2095 57),(R Z5697 u114 114),(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨(R u57 Z3013 57),Z6462,(R u57 Z3013 57),(R u57 Z3013 57)⟩⟩,⟨⟨Z654,(R Z4486 u112 112),Z7525,Z654⟩,⟨(R u96 (R u91 Z1426 91) 96),(R Z5065 u109 109),(R u96 (R u91 Z1426 91) 96),(R u96 (R u91 Z1426 91) 96)⟩,⟨Z2356,(R (R Z5822 u109 109) u112 112),Z2356,Z2356⟩,⟨Z3337,Z6718,Z3337,Z3337⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z37 1) 4),Z3620,Z6934,(R u4 (R u1 Z37 1) 4)⟩,⟨Z895,(R Z4740 u78 78),Z895,Z895⟩,⟨Z1787,(R Z5295 u112 112),Z1787,Z1787⟩,⟨Z2700,Z6080,Z2700,Z2700⟩⟩,⟨⟨Z264,Z3839,(R Z7122 u74 74),Z264⟩,⟨Z1100,(R (R Z4855 u78 78) u120 120),Z1100,Z1100⟩,⟨Z1969,(R Z5538 u120 120),Z1969,Z1969⟩,⟨(R Z2881 u64 64),Z6296,(R Z2881 u64 64),(R Z2881 u64 64)⟩⟩,⟨⟨Z515,Z4118,(R Z7368 u95 95),Z515⟩,⟨(R u57 Z1254 57),(R Z4975 u120 120),(R u57 Z1254 57),(R u57 Z1254 57)⟩,⟨(R u106 (R Z2186 u74 74) 106),(R (R Z5728 u109 109) u120 120),(R u106 (R Z2186 u74 74) 106),(R u106 (R Z2186 u74 74) 106)⟩,⟨(R Z3075 u64 64),Z6516,(R Z3075 u64 64),(R Z3075 u64 64)⟩⟩,⟨⟨Z670,Z4546,Z7641,Z670⟩,⟨Z1481,Z5112,Z1481,Z1481⟩,⟨(R u47 Z2409 47),(R Z5844 u112 112),(R u47 Z2409 47),(R u47 Z2409 47)⟩,⟨Z3385,(R Z6746 u74 74),Z3385,Z3385⟩⟩⟩,⟨⟨⟨(R u4 Z144 4),Z3684,Z6978,(R u4 Z144 4)⟩,⟨(R u91 Z954 91),(R (R Z4762 u78 78) u114 114),(R u91 Z954 91),(R u91 Z954 91)⟩,⟨(R u4 Z1822 4),(R Z5356 u112 112),(R u4 Z1822 4),(R u4 Z1822 4)⟩,⟨(R u117 Z2737 117),(R Z6132 u74 74),(R u117 Z2737 117),(R u117 Z2737 117)⟩⟩,⟨⟨Z321,Z3880,(R Z7161 u74 74),Z321⟩,⟨Z1123,(R (R Z4880 u78 78) u109 109),Z1123,Z1123⟩,⟨Z2004,(R Z5570 u112 112),Z2004,Z2004⟩,⟨(R u121 Z2932 121),Z6333,(R u121 Z2932 121),(R u121 Z2932 121)⟩⟩,⟨⟨(R u4 Z557 4),Z4190,Z7430,(R u4 Z557 4)⟩,⟨Z1308,Z5011,Z1308,Z1308⟩,⟨Z2225,(R Z5748 u120 120),Z2225,Z2225⟩,⟨(R u57 (R u53 Z3123 53) 57),Z6562,(R u57 (R u53 Z3123 53) 57),(R u57 (R u53 Z3123 53) 57)⟩⟩,⟨⟨Z716,(R (R Z4624 u109 109) u112 112),Z7691,Z716⟩,⟨Z1520,(R Z5169 u109 109),Z1520,Z1520⟩,⟨(R u47 Z2458 47),(R Z5862 u114 114),(R u47 Z2458 47),(R u47 Z2458 47)⟩,⟨Z3441,Z6787,Z3441,Z3441⟩⟩⟩,⟨⟨⟨(R u68 Z167 68),Z3741,(R Z7051 u74 74),(R u68 Z167 68)⟩,⟨(R u68 Z1002 68),(R (R Z4791 u78 78) u109 109),(R u68 Z1002 68),(R u68 Z1002 68)⟩,⟨(R u68 Z1860 68),(R (R Z5391 u109 109) u114 114),(R u68 Z1860 68),(R u68 Z1860 68)⟩,⟨(R u53 Z2755 53),Z6182,(R u53 Z2755 53),(R u53 Z2755 53)⟩⟩,⟨⟨(R u4 Z347 4),(R Z3994 u78 78),Z7242,(R u4 Z347 4)⟩,⟨Z1152,(R Z4897 u78 78),Z1152,Z1152⟩,⟨Z2040,Z5661,Z2040,Z2040⟩,⟨(R u57 Z2948 57),Z6382,(R u57 Z2948 57),(R u57 Z2948 57)⟩⟩,⟨⟨Z609,Z4272,Z7470,Z609⟩,⟨(R u91 Z1381 91),(R (R Z5038 u112 112) u120 120),(R u91 Z1381 91),(R u91 Z1381 91)⟩,⟨(R u106 Z2270 106),(R Z5800 u112 112),(R u106 Z2270 106),(R u106 Z2270 106)⟩,⟨Z3211,Z6632,Z3211,Z3211⟩⟩,⟨⟨(R (R Z754 u95 95) u111 111),(R Z4664 u112 112),Z7755,(R (R Z754 u95 95) u111 111)⟩,⟨(R (R Z1576 u27 27) u32 32),Z5190,(R (R Z1576 u27 27) u32 32),(R (R Z1576 u27 27) u32 32)⟩,⟨(R u121 (R u117 Z2551 117) 121),Z5970,(R u121 (R u117 Z2551 117) 121),(R u121 (R u117 Z2551 117) 121)⟩,⟨Z3503,Z6833,Z3503,Z3503⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3589,(R Z6899 u74 74),(R u65 Z23 65)⟩,⟨(R u1 Z823 1),Z4708,(R u1 Z823 1),(R u1 Z823 1)⟩,⟨(R Z1734 u42 42),(R Z5278 u112 112),(R Z1734 u42 42),(R Z1734 u42 42)⟩,⟨Z2668,Z6042,Z2668,Z2668⟩⟩,⟨⟨(R u65 Z214 65),Z3806,(R (R Z7086 u74 74) u95 95),(R u65 Z214 65)⟩,⟨(R u117 Z1064 117),(R (R Z4842 u78 78) u112 112),(R u117 Z1064 117),(R u117 Z1064 117)⟩,⟨Z1942,(R Z5413 u120 120),Z1942,Z1942⟩,⟨(R u53 Z2821 53),(R Z6260 u95 95),(R u53 Z2821 53),(R u53 Z2821 53)⟩⟩,⟨⟨(R u65 Z427 65),Z4058,Z7333,(R u65 Z427 65)⟩,⟨(R Z1206 u32 32),(R Z4933 u120 120),(R Z1206 u32 32),(R Z1206 u32 32)⟩,⟨(R u121 (R u106 Z2119 106) 121),(R Z5704 u120 120),(R u121 (R u106 Z2119 106) 121),(R u121 (R u106 Z2119 106) 121)⟩,⟨(R u121 (R u91 Z3029 91) 121),Z6471,(R u121 (R u91 Z3029 91) 121),(R u121 (R u91 Z3029 91) 121)⟩⟩,⟨⟨Z658,Z4510,(R Z7537 u95 95),Z658⟩,⟨(R u96 Z1438 96),Z5076,(R u96 Z1438 96),(R u96 Z1438 96)⟩,⟨Z2363,(R (R Z5828 u109 109) u120 120),Z2363,Z2363⟩,⟨Z3353,Z6725,Z3353,Z3353⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z64 65) 68),Z3639,Z6940,(R u68 (R u65 Z64 65) 68)⟩,⟨(R Z914 u114 114),(R (R Z4745 u78 78) u114 114),(R Z914 u114 114),(R Z914 u114 114)⟩,⟨Z1793,(R Z5302 u114 114),Z1793,Z1793⟩,⟨(R (R Z2715 u114 114) u120 120),Z6094,(R (R Z2715 u114 114) u120 120),(R (R Z2715 u114 114) u120 120)⟩⟩,⟨⟨(R Z279 u78 78),Z3860,(R Z7131 u74 74),(R Z279 u78 78)⟩,⟨Z1107,(R (R Z4868 u78 78) u109 109),Z1107,Z1107⟩,⟨Z1973,Z5554,Z1973,Z1973⟩,⟨(R u57 Z2916 57),Z6310,(R u57 Z2916 57),(R u57 Z2916 57)⟩⟩,⟨⟨Z526,Z4126,Z7399,Z526⟩,⟨(R u121 Z1271 121),(R Z4994 u109 109),(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨Z2191,(R Z5733 u112 112),Z2191,Z2191⟩,⟨(R u128 Z3085 128),Z6537,(R u128 Z3085 128),(R u128 Z3085 128)⟩⟩,⟨⟨Z678,(R Z4592 u109 109),Z7648,Z678⟩,⟨Z1498,Z5137,Z1498,Z1498⟩,⟨(R u47 Z2413 47),(R (R Z5848 u112 112) u120 120),(R u47 Z2413 47),(R u47 Z2413 47)⟩,⟨Z3412,Z6767,Z3412,Z3412⟩⟩⟩,⟨⟨⟨(R u4 Z154 4),Z3696,(R Z6992 u95 95),(R u4 Z154 4)⟩,⟨Z970,(R Z4766 u78 78),Z970,Z970⟩,⟨(R u4 Z1831 4),Z5368,(R u4 Z1831 4),(R u4 Z1831 4)⟩,⟨(R u117 Z2741 117),(R Z6146 u74 74),(R u117 Z2741 117),(R u117 Z2741 117)⟩⟩,⟨⟨Z328,Z3884,Z7176,Z328⟩,⟨Z1127,(R (R Z4884 u78 78) u112 112),Z1127,Z1127⟩,⟨Z2016,(R Z5577 u120 120),Z2016,Z2016⟩,⟨(R u121 Z2936 121),Z6344,(R u121 Z2936 121),(R u121 Z2936 121)⟩⟩,⟨⟨(R u4 Z564 4),Z4218,Z7440,(R u4 Z564 4)⟩,⟨Z1316,Z5026,Z1316,Z1316⟩,⟨(R Z2238 u111 111),Z5752,(R Z2238 u111 111),(R Z2238 u111 111)⟩,⟨Z3158,(R Z6580 u95 95),Z3158,Z3158⟩⟩,⟨⟨(R u47 Z720 47),(R Z4638 u109 109),Z7719,(R u47 Z720 47)⟩,⟨(R u96 Z1530 96),(R Z5175 u112 112),(R u96 Z1530 96),(R u96 Z1530 96)⟩,⟨Z2465,Z5867,Z2465,Z2465⟩,⟨Z3470,Z6794,Z3470,Z3470⟩⟩⟩,⟨⟨⟨(R u68 Z171 68),Z3760,(R Z7058 u74 74),(R u68 Z171 68)⟩,⟨(R u68 Z1010 68),(R (R Z4795 u78 78) u120 120),(R u68 Z1010 68),(R u68 Z1010 68)⟩,⟨Z1871,(R Z5395 u109 109),Z1871,Z1871⟩,⟨(R u53 Z2759 53),Z6206,(R u53 Z2759 53),(R u53 Z2759 53)⟩⟩,⟨⟨(R u68 Z361 68),(R (R Z4021 u78 78) u112 112),Z7274,(R u68 Z361 68)⟩,⟨Z1165,(R Z4901 u78 78),Z1165,Z1165⟩,⟨Z2050,Z5677,Z2050,Z2050⟩,⟨(R u57 Z2955 57),Z6410,(R u57 Z2955 57),(R u57 Z2955 57)⟩⟩,⟨⟨Z621,(R Z4290 u114 114),Z7479,Z621⟩,⟨(R u91 Z1391 91),(R Z5042 u114 114),(R u91 Z1391 91),(R u91 Z1391 91)⟩,⟨Z2278,(R Z5806 u114 114),Z2278,Z2278⟩,⟨(R u128 Z3242 128),Z6654,(R u128 Z3242 128),(R u128 Z3242 128)⟩⟩,⟨⟨Z758,(R Z4674 u114 114),(R Z7782 u95 95),Z758⟩,⟨(R u128 (R u96 Z1645 96) 128),(R Z5200 u109 109),(R u128 (R u96 Z1645 96) 128),(R u128 (R u96 Z1645 96) 128)⟩,⟨Z2582,Z5986,Z2582,Z2582⟩,⟨Z3530,Z6843,Z3530,Z3530⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3545,Z6863,(R u1 Z9 1)⟩,⟨Z773,(R Z4682 u114 114),Z7821,Z773⟩,⟨(R u128 (R u96 Z1650 96) 128),Z5247,(R u128 (R u96 Z1650 96) 128),(R u128 (R u96 Z1650 96) 128)⟩,⟨Z2635,Z5998,Z2635,Z2635⟩⟩,⟨⟨(R u1 Z176 1),Z3778,(R Z7066 u74 74),(R u1 Z176 1)⟩,⟨Z1018,(R Z4817 u78 78),Z1018,Z1018⟩,⟨(R u53 Z1891 53),(R Z5400 u112 112),(R u53 Z1891 53),(R u53 Z1891 53)⟩,⟨(R u117 Z2787 117),Z6220,(R u117 Z2787 117),(R u117 Z2787 117)⟩⟩,⟨⟨(R u68 Z372 68),(R (R Z4034 u78 78) u120 120),Z7296,(R u68 Z372 68)⟩,⟨(R Z1179 u95 95),Z4910,(R Z1179 u95 95),(R Z1179 u95 95)⟩,⟨Z2060,(R (R Z5687 u112 112) u114 114),Z2060,Z2060⟩,⟨(R u121 (R u106 Z2982 106) 121),Z6434,(R u121 (R u106 Z2982 106) 121),(R u121 (R u106 Z2982 106) 121)⟩⟩,⟨⟨(R Z646 u78 78),Z4374,Z7506,(R Z646 u78 78)⟩,⟨(R (R Z1415 u27 27) u32 32),Z5048,(R (R Z1415 u27 27) u32 32),(R (R Z1415 u27 27) u32 32)⟩,⟨(R u47 Z2310 47),Z5815,(R u47 Z2310 47),(R u47 Z2310 47)⟩,⟨(R u128 (R (R Z3311 u112 112) u120 120) 128),Z6666,(R u128 (R (R Z3311 u112 112) u120 120) 128),(R u128 (R (R Z3311 u112 112) u120 120) 128)⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3596,Z6917,(R u65 Z29 65)⟩,⟨(R u65 Z851 65),(R Z4720 u120 120),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨(R u106 Z1749 106),(R (R Z5288 u109 109) u120 120),(R u106 Z1749 106),(R u106 Z1749 106)⟩,⟨Z2675,Z6058,Z2675,Z2675⟩⟩,⟨⟨Z242,Z3828,(R (R Z7098 u74 74) u95 95),Z242⟩,⟨Z1076,(R Z4847 u78 78),Z1076,Z1076⟩,⟨Z1961,(R Z5524 u109 109),Z1961,Z1961⟩,⟨(R u117 Z2846 117),Z6274,(R u117 Z2846 117),(R u117 Z2846 117)⟩⟩,⟨⟨Z452,(R Z4090 u109 109),(R Z7353 u95 95),Z452⟩,⟨(R u96 Z1216 96),(R Z4945 u112 112),(R u96 Z1216 96),(R u96 Z1216 96)⟩,⟨(R u106 Z2173 106),Z5720,(R u106 Z2173 106),(R u106 Z2173 106)⟩,⟨(R u121 (R u91 Z3040 91) 121),Z6486,(R u121 (R u91 Z3040 91) 121),(R u121 (R u91 Z3040 91) 121)⟩⟩,⟨⟨Z663,(R Z4528 u112 112),Z7567,Z663⟩,⟨Z1459,Z5086,Z1459,Z1459⟩,⟨(R u47 Z2402 47),(R Z5836 u109 109),(R u47 Z2402 47),(R u47 Z2402 47)⟩,⟨Z3373,(R Z6736 u74 74),Z3373,Z3373⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z91 1) 4),Z3647,Z6953,(R u4 (R u1 Z91 1) 4)⟩,⟨Z940,(R Z4750 u78 78),Z940,Z940⟩,⟨Z1805,(R Z5332 u109 109),Z1805,Z1805⟩,⟨(R u53 Z2725 53),(R Z6112 u74 74),(R u53 Z2725 53),(R u53 Z2725 53)⟩⟩,⟨⟨Z303,Z3873,(R (R Z7141 u74 74) u95 95),Z303⟩,⟨Z1115,(R Z4873 u78 78),Z1115,Z1115⟩,⟨Z1978,(R (R Z5562 u109 109) u120 120),Z1978,Z1978⟩,⟨(R u57 Z2922 57),Z6320,(R u57 Z2922 57),(R u57 Z2922 57)⟩⟩,⟨⟨(R u91 Z538 91),(R Z4162 u112 112),Z7409,(R u91 Z538 91)⟩,⟨(R u121 Z1280 121),(R Z5004 u109 109),(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨(R u47 Z2200 47),(R Z5740 u114 114),(R u47 Z2200 47),(R u47 Z2200 47)⟩,⟨(R u128 Z3096 128),Z6545,(R u128 Z3096 128),(R u128 Z3096 128)⟩⟩,⟨⟨(R u47 Z709 47),(R Z4598 u114 114),Z7667,(R u47 Z709 47)⟩,⟨Z1507,(R Z5157 u109 109),Z1507,Z1507⟩,⟨(R u47 Z2418 47),(R Z5854 u114 114),(R u47 Z2418 47),(R u47 Z2418 47)⟩,⟨Z3420,Z6774,Z3420,Z3420⟩⟩⟩,⟨⟨⟨(R u68 Z160 68),Z3729,Z7009,(R u68 Z160 68)⟩,⟨(R u4 Z982 4),(R (R Z4776 u78 78) u109 109),(R u4 Z982 4),(R u4 Z982 4)⟩,⟨(R u4 Z1838 4),(R Z5383 u112 112),(R u4 Z1838 4),(R u4 Z1838 4)⟩,⟨(R u117 Z2747 117),(R Z6154 u74 74),(R u117 Z2747 117),(R u117 Z2747 117)⟩⟩,⟨⟨Z334,(R Z3976 u78 78),Z7190,Z334⟩,⟨Z1134,(R (R Z4889 u78 78) u114 114),Z1134,Z1134⟩,⟨(R Z2027 u111 111),(R Z5583 u120 120),(R Z2027 u111 111),(R Z2027 u111 111)⟩,⟨(R u121 Z2941 121),(R Z6366 u95 95),(R u121 Z2941 121),(R u121 Z2941 121)⟩⟩,⟨⟨(R u68 Z589 68),Z4236,Z7448,(R u68 Z589 68)⟩,⟨(R Z1338 u74 74),(R Z5031 u109 109),(R Z1338 u74 74),(R Z1338 u74 74)⟩,⟨Z2247,(R Z5793 u109 109),Z2247,Z2247⟩,⟨Z3183,Z6602,Z3183,Z3183⟩⟩,⟨⟨(R u47 Z725 47),(R Z4648 u109 109),(R Z7739 u95 95),(R u47 Z725 47)⟩,⟨(R u96 Z1541 96),(R Z5180 u114 114),(R u96 Z1541 96),(R u96 Z1541 96)⟩,⟨Z2507,Z5872,Z2507,Z2507⟩,⟨Z3489,Z6801,Z3489,Z3489⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3563,Z6879,(R u1 Z13 1)⟩,⟨(R Z782 u32 32),(R Z4694 u120 120),(R Z782 u32 32),(R Z782 u32 32)⟩,⟨(R u1 Z1663 1),(R Z5260 u109 109),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨Z2649,Z6013,Z2649,Z2649⟩⟩,⟨⟨(R u1 Z193 1),Z3786,(R Z7072 u74 74),(R u1 Z193 1)⟩,⟨(R u53 Z1038 53),(R (R Z4822 u78 78) u120 120),(R u53 Z1038 53),(R u53 Z1038 53)⟩,⟨(R u117 Z1907 117),(R (R Z5404 u114 114) u120 120),(R u117 Z1907 117),(R u117 Z1907 117)⟩,⟨(R u53 Z2807 53),Z6238,(R u53 Z2807 53),(R u53 Z2807 53)⟩⟩,⟨⟨(R u68 Z379 68),(R Z4042 u78 78),Z7300,(R u68 Z379 68)⟩,⟨Z1186,Z4919,Z1186,Z1186⟩,⟨(R (R Z2081 u112 112) u120 120),(R Z5693 u114 114),(R (R Z2081 u112 112) u120 120),(R (R Z2081 u112 112) u120 120)⟩,⟨(R u57 Z3002 57),Z6454,(R u57 Z3002 57),(R u57 Z3002 57)⟩⟩,⟨⟨(R (R Z650 u78 78) u109 109),Z4410,Z7518,(R (R Z650 u78 78) u109 109)⟩,⟨(R u96 (R u91 Z1421 91) 96),Z5054,(R u96 (R u91 Z1421 91) 96),(R u96 (R u91 Z1421 91) 96)⟩,⟨Z2350,(R (R (R Z5819 u109 109) u112 112) u120 120),Z2350,Z2350⟩,⟨Z3323,(R Z6713 u74 74),Z3323,Z3323⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3610,(R Z6923 u95 95),(R u65 Z33 65)⟩,⟨Z885,(R Z4733 u78 78),Z885,Z885⟩,⟨Z1771,(R (R Z5292 u112 112) u114 114),Z1771,Z1771⟩,⟨Z2681,Z6074,Z2681,Z2681⟩⟩,⟨⟨Z253,Z3833,(R Z7114 u74 74),Z253⟩,⟨Z1093,(R (R Z4852 u78 78) u112 112),Z1093,Z1093⟩,⟨Z1966,(R Z5534 u109 109),Z1966,Z1966⟩,⟨Z2869,Z6286,Z2869,Z2869⟩⟩,⟨⟨(R Z466 u42 42),(R Z4096 u112 112),Z7360,(R Z466 u42 42)⟩,⟨Z1235,Z4968,Z1235,Z1235⟩,⟨(R u106 Z2183 106),Z5724,(R u106 Z2183 106),(R u106 Z2183 106)⟩,⟨Z3072,Z6510,Z3072,Z3072⟩⟩,⟨⟨Z667,(R Z4538 u120 120),Z7586,Z667⟩,⟨Z1472,(R Z5107 u109 109),Z1472,Z1472⟩,⟨(R u47 Z2406 47),(R (R Z5840 u112 112) u114 114),(R u47 Z2406 47),(R u47 Z2406 47)⟩,⟨Z3380,(R Z6742 u74 74),Z3380,Z3380⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z117 65) 68),Z3672,Z6972,(R u68 (R u65 Z117 65) 68)⟩,⟨(R u91 Z948 91),(R Z4757 u78 78),(R u91 Z948 91),(R u91 Z948 91)⟩,⟨Z1815,Z5338,Z1815,Z1815⟩,⟨(R u53 Z2732 53),(R Z6126 u74 74),(R u53 Z2732 53),(R u53 Z2732 53)⟩⟩,⟨⟨Z315,Z3877,(R Z7152 u74 74),Z315⟩,⟨Z1120,(R (R (R Z4877 u78 78) u109 109) u114 114),Z1120,Z1120⟩,⟨(R u47 Z1986 47),(R Z5567 u112 112),(R u47 Z1986 47),(R u47 Z1986 47)⟩,⟨(R u57 Z2929 57),Z6328,(R u57 Z2929 57),(R u57 Z2929 57)⟩⟩,⟨⟨(R u4 Z551 4),Z4178,(R Z7425 u95 95),(R u4 Z551 4)⟩,⟨Z1300,(R Z5008 u120 120),Z1300,Z1300⟩,⟨Z2217,Z5745,Z2217,Z2217⟩,⟨(R u57 (R u53 Z3110 53) 57),Z6552,(R u57 (R u53 Z3110 53) 57),(R u57 (R u53 Z3110 53) 57)⟩⟩,⟨⟨Z713,Z4619,Z7678,Z713⟩,⟨Z1517,(R (R Z5165 u109 109) u112 112),Z1517,Z1517⟩,⟨(R u47 Z2425 47),(R (R Z5859 u114 114) u120 120),(R u47 Z2425 47),(R u47 Z2425 47)⟩,⟨Z3427,Z6782,Z3427,Z3427⟩⟩⟩,⟨⟨⟨(R u68 Z164 68),Z3737,Z7025,(R u68 Z164 68)⟩,⟨(R u4 Z989 4),(R Z4785 u78 78),(R u4 Z989 4),(R u4 Z989 4)⟩,⟨(R u68 Z1854 68),Z5388,(R u68 Z1854 68),(R u68 Z1854 68)⟩,⟨(R u117 Z2751 117),Z6174,(R u117 Z2751 117),(R u117 Z2751 117)⟩⟩,⟨⟨(R u4 Z341 4),(R Z3986 u78 78),Z7198,(R u4 Z341 4)⟩,⟨Z1146,(R (R Z4893 u78 78) u114 114),Z1146,Z1146⟩,⟨Z2032,Z5654,Z2032,Z2032⟩,⟨(R u121 Z2945 121),Z6378,(R u121 Z2945 121),(R u121 Z2945 121)⟩⟩,⟨⟨Z599,Z4250,(R Z7456 u95 95),Z599⟩,⟨(R u91 Z1370 91),(R Z5035 u109 109),(R u91 Z1370 91),(R u91 Z1370 91)⟩,⟨Z2261,(R Z5797 u112 112),Z2261,Z2261⟩,⟨(R u128 Z3199 128),Z6614,(R u128 Z3199 128),(R u128 Z3199 128)⟩⟩,⟨⟨Z742,(R Z4661 u112 112),Z7749,Z742⟩,⟨Z1569,Z5184,Z1569,Z1569⟩,⟨(R u57 (R u53 Z2525 53) 57),Z5962,(R u57 (R u53 Z2525 53) 57),(R u57 (R u53 Z2525 53) 57)⟩,⟨Z3498,Z6825,Z3498,Z3498⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3583,(R (R Z6892 u74 74) u95 95),(R u65 Z20 65)⟩,⟨(R u96 Z792 96),Z4705,(R u96 Z792 96),(R u96 Z792 96)⟩,⟨(R u65 Z1700 65),Z5266,(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨Z2665,Z6034,Z2665,Z2665⟩⟩,⟨⟨(R u65 Z208 65),Z3801,(R Z7078 u74 74),(R u65 Z208 65)⟩,⟨(R u117 Z1058 117),(R Z4838 u78 78),(R u117 Z1058 117),(R u117 Z1058 117)⟩,⟨Z1931,Z5409,Z1931,Z1931⟩,⟨(R u53 Z2817 53),Z6254,(R u53 Z2817 53),(R u53 Z2817 53)⟩⟩,⟨⟨(R u1 Z392 1),(R Z4047 u78 78),Z7305,(R u1 Z392 1)⟩,⟨Z1198,(R Z4929 u109 109),Z1198,Z1198⟩,⟨(R Z2105 u42 42),(R Z5698 u120 120),(R Z2105 u42 42),(R Z2105 u42 42)⟩,⟨(R u121 Z3026 121),Z6466,(R u121 Z3026 121),(R u121 Z3026 121)⟩⟩,⟨⟨Z655,(R Z4498 u120 120),Z7527,Z655⟩,⟨(R u96 (R u91 Z1427 91) 96),Z5070,(R u96 (R u91 Z1427 91) 96),(R u96 (R u91 Z1427 91) 96)⟩,⟨Z2357,(R (R Z5823 u109 109) u114 114),Z2357,Z2357⟩,⟨Z3341,Z6721,Z3341,Z3341⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z38 1) 4),Z3632,Z6935,(R u4 (R u1 Z38 1) 4)⟩,⟨Z901,(R Z4742 u78 78),Z901,Z901⟩,⟨Z1788,(R Z5296 u112 112),Z1788,Z1788⟩,⟨Z2701,Z6082,Z2701,Z2701⟩⟩,⟨⟨Z270,Z3854,(R Z7124 u74 74),Z270⟩,⟨Z1101,(R Z4856 u78 78),Z1101,Z1101⟩,⟨Z1970,Z5541,Z1970,Z1970⟩,⟨(R Z2883 u64 64),Z6298,(R Z2883 u64 64),(R Z2883 u64 64)⟩⟩,⟨⟨(R Z517 u27 27),Z4119,Z7384,(R Z517 u27 27)⟩,⟨(R u121 (R u91 Z1265 91) 121),Z4977,(R u121 (R u91 Z1265 91) 121),(R u121 (R u91 Z1265 91) 121)⟩,⟨(R u106 (R Z2187 u74 74) 106),(R Z5729 u109 109),(R u106 (R Z2187 u74 74) 106),(R u106 (R Z2187 u74 74) 106)⟩,⟨Z3076,Z6518,Z3076,Z3076⟩⟩,⟨⟨Z671,Z4550,(R Z7643 u95 95),Z671⟩,⟨(R Z1495 u95 95),Z5113,(R Z1495 u95 95),(R Z1495 u95 95)⟩,⟨(R u47 Z2410 47),(R Z5845 u112 112),(R u47 Z2410 47),(R u47 Z2410 47)⟩,⟨Z3386,Z6749,Z3386,Z3386⟩⟩⟩,⟨⟨⟨(R u4 Z145 4),Z3689,Z6980,(R u4 Z145 4)⟩,⟨(R u91 Z958 91),(R Z4763 u78 78),(R u91 Z958 91),(R u91 Z958 91)⟩,⟨(R u4 Z1825 4),Z5364,(R u4 Z1825 4),(R u4 Z1825 4)⟩,⟨(R u117 Z2738 117),(R Z6138 u74 74),(R u117 Z2738 117),(R u117 Z2738 117)⟩⟩,⟨⟨Z322,Z3881,(R Z7163 u74 74),Z322⟩,⟨Z1124,(R (R Z4881 u78 78) u109 109),Z1124,Z1124⟩,⟨Z2007,(R Z5571 u112 112),Z2007,Z2007⟩,⟨(R u121 Z2933 121),Z6334,(R u121 Z2933 121),(R u121 Z2933 121)⟩⟩,⟨⟨(R u4 Z560 4),Z4198,Z7432,(R u4 Z560 4)⟩,⟨Z1310,(R Z5021 u109 109),Z1310,Z1310⟩,⟨Z2230,(R Z5749 u120 120),Z2230,Z2230⟩,⟨(R u121 (R u117 Z3136 117) 121),(R Z6570 u95 95),(R u121 (R u117 Z3136 117) 121),(R u121 (R u117 Z3136 117) 121)⟩⟩,⟨⟨Z717,(R (R Z4626 u109 109) u114 114),Z7693,Z717⟩,⟨(R Z1526 u32 32),(R Z5171 u109 109),(R Z1526 u32 32),(R Z1526 u32 32)⟩,⟨(R u47 Z2459 47),(R Z5864 u120 120),(R u47 Z2459 47),(R u47 Z2459 47)⟩,⟨Z3446,Z6788,Z3446,Z3446⟩⟩⟩,⟨⟨⟨(R u68 Z168 68),Z3754,(R Z7053 u74 74),(R u68 Z168 68)⟩,⟨(R u68 Z1004 68),(R (R Z4792 u78 78) u112 112),(R u68 Z1004 68),(R u68 Z1004 68)⟩,⟨(R u68 Z1862 68),(R Z5392 u109 109),(R u68 Z1862 68),(R u68 Z1862 68)⟩,⟨(R u53 Z2756 53),Z6190,(R u53 Z2756 53),(R u53 Z2756 53)⟩⟩,⟨⟨(R u4 Z351 4),(R Z3996 u78 78),(R Z7248 u95 95),(R u4 Z351 4)⟩,⟨Z1154,(R (R Z4898 u78 78) u120 120),Z1154,Z1154⟩,⟨Z2044,Z5662,Z2044,Z2044⟩,⟨(R u57 Z2950 57),Z6386,(R u57 Z2950 57),(R u57 Z2950 57)⟩⟩,⟨⟨Z615,Z4278,Z7474,Z615⟩,⟨(R (R u91 Z1388 91) u95 95),(R Z5039 u112 112),(R (R u91 Z1388 91) u95 95),(R (R u91 Z1388 91) u95 95)⟩,⟨(R u106 Z2271 106),(R Z5801 u112 112),(R u106 Z2271 106),(R u106 Z2271 106)⟩,⟨(R u47 Z3230 47),Z6634,(R u47 Z3230 47),(R u47 Z3230 47)⟩⟩,⟨⟨(R (R Z755 u95 95) u111 111),(R Z4667 u112 112),Z7757,(R (R Z755 u95 95) u111 111)⟩,⟨(R (R Z1578 u27 27) u32 32),Z5192,(R (R Z1578 u27 27) u32 32),(R (R Z1578 u27 27) u32 32)⟩,⟨Z2576,Z5974,Z2576,Z2576⟩,⟨Z3505,Z6835,Z3505,Z3505⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3591,Z6901,(R u65 Z24 65)⟩,⟨(R u65 Z840 65),(R Z4714 u120 120),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R Z1736 u42 42),(R Z5281 u120 120),(R Z1736 u42 42),(R Z1736 u42 42)⟩,⟨Z2669,Z6044,Z2669,Z2669⟩⟩,⟨⟨(R u65 Z218 65),Z3809,(R Z7087 u74 74),(R u65 Z218 65)⟩,⟨(R u117 Z1065 117),(R (R Z4843 u78 78) u114 114),(R u117 Z1065 117),(R u117 Z1065 117)⟩,⟨Z1948,(R Z5414 u120 120),Z1948,Z1948⟩,⟨(R u53 Z2822 53),Z6262,(R u53 Z2822 53),(R u53 Z2822 53)⟩⟩,⟨⟨(R u65 Z428 65),Z4077,(R Z7334 u95 95),(R u65 Z428 65)⟩,⟨(R Z1207 u32 32),Z4936,(R Z1207 u32 32),(R Z1207 u32 32)⟩,⟨(R u121 Z2123 121),Z5706,(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨(R u121 Z3036 121),Z6472,(R u121 Z3036 121),(R u121 Z3036 121)⟩⟩,⟨⟨Z659,Z4511,Z7540,Z659⟩,⟨(R u96 Z1439 96),Z5077,(R u96 Z1439 96),(R u96 Z1439 96)⟩,⟨Z2364,(R Z5831 u109 109),Z2364,Z2364⟩,⟨Z3355,Z6727,Z3355,Z3355⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z65 65) 68),Z3641,Z6941,(R u68 (R u65 Z65 65) 68)⟩,⟨(R Z915 u114 114),(R Z4746 u78 78),(R Z915 u114 114),(R Z915 u114 114)⟩,⟨Z1796,Z5306,Z1796,Z1796⟩,⟨(R Z2716 u114 114),(R Z6102 u74 74),(R Z2716 u114 114),(R Z2716 u114 114)⟩⟩,⟨⟨(R Z280 u78 78),Z3861,(R Z7132 u74 74),(R Z280 u78 78)⟩,⟨Z1108,(R (R Z4869 u78 78) u112 112),Z1108,Z1108⟩,⟨Z1974,(R Z5555 u120 120),Z1974,Z1974⟩,⟨(R u57 Z2917 57),Z6312,(R u57 Z2917 57),(R u57 Z2917 57)⟩⟩,⟨⟨(R u91 Z529 91),Z4134,Z7400,(R u91 Z529 91)⟩,⟨(R u121 (R u91 Z1274 91) 121),(R Z4995 u112 112),(R u121 (R u91 Z1274 91) 121),(R u121 (R u91 Z1274 91) 121)⟩,⟨(R u47 Z2194 47),(R (R Z5734 u112 112) u120 120),(R u47 Z2194 47),(R u47 Z2194 47)⟩,⟨(R u128 Z3089 128),Z6538,(R u128 Z3089 128),(R u128 Z3089 128)⟩⟩,⟨⟨Z705,(R Z4593 u112 112),Z7650,Z705⟩,⟨(R Z1499 u95 95),(R Z5141 u112 112),(R Z1499 u95 95),(R Z1499 u95 95)⟩,⟨(R u47 Z2414 47),(R (R Z5849 u112 112) u120 120),(R u47 Z2414 47),(R u47 Z2414 47)⟩,⟨Z3413,Z6768,Z3413,Z3413⟩⟩⟩,⟨⟨⟨(R u4 Z155 4),Z3697,Z6995,(R u4 Z155 4)⟩,⟨(R u4 Z973 4),(R Z4767 u78 78),(R u4 Z973 4),(R u4 Z973 4)⟩,⟨(R u4 Z1833 4),Z5370,(R u4 Z1833 4),(R u4 Z1833 4)⟩,⟨(R u117 Z2742 117),(R Z6148 u74 74),(R u117 Z2742 117),(R u117 Z2742 117)⟩⟩,⟨⟨Z329,Z3885,Z7178,Z329⟩,⟨Z1128,(R (R (R Z4885 u78 78) u112 112) u120 120),Z1128,Z1128⟩,⟨Z2022,Z5578,Z2022,Z2022⟩,⟨(R u121 Z2937 121),Z6350,(R u121 Z2937 121),(R u121 Z2937 121)⟩⟩,⟨⟨(R u4 Z566 4),(R Z4222 u109 109),Z7442,(R u4 Z566 4)⟩,⟨Z1325,Z5027,Z1325,Z1325⟩,⟨Z2239,(R (R Z5789 u109 109) u112 112),Z2239,Z2239⟩,⟨(R Z3179 u64 64),(R Z6582 u95 95),(R Z3179 u64 64),(R Z3179 u64 64)⟩⟩,⟨⟨(R u47 Z721 47),(R Z4642 u109 109),Z7721,(R u47 Z721 47)⟩,⟨Z1533,(R Z5176 u112 112),Z1533,Z1533⟩,⟨Z2467,Z5868,Z2467,Z2467⟩,⟨Z3471,Z6796,Z3471,Z3471⟩⟩⟩,⟨⟨⟨(R u68 Z172 68),Z3762,(R (R Z7059 u74 74) u95 95),(R u68 Z172 68)⟩,⟨(R u68 Z1012 68),(R Z4796 u78 78),(R u68 Z1012 68),(R u68 Z1012 68)⟩,⟨(R u53 Z1874 53),(R Z5396 u109 109),(R u53 Z1874 53),(R u53 Z1874 53)⟩,⟨(R u53 Z2760 53),Z6210,(R u53 Z2760 53),(R u53 Z2760 53)⟩⟩,⟨⟨(R u68 Z365 68),(R (R Z4023 u78 78) u112 112),Z7281,(R u68 Z365 68)⟩,⟨Z1167,(R Z4902 u78 78),Z1167,Z1167⟩,⟨Z2052,Z5679,Z2052,Z2052⟩,⟨(R u121 (R u106 Z2975 106) 121),(R Z6414 u95 95),(R u121 (R u106 Z2975 106) 121),(R u121 (R u106 Z2975 106) 121)⟩⟩,⟨⟨Z622,Z4296,Z7484,Z622⟩,⟨(R (R u91 Z1392 91) u95 95),(R Z5044 u114 114),(R (R u91 Z1392 91) u95 95),(R (R u91 Z1392 91) u95 95)⟩,⟨(R u106 Z2282 106),Z5810,(R u106 Z2282 106),(R u106 Z2282 106)⟩,⟨(R (R Z3263 u95 95) u111 111),Z6656,(R (R Z3263 u95 95) u111 111),(R (R Z3263 u95 95) u111 111)⟩⟩,⟨⟨Z762,(R Z4676 u114 114),(R Z7785 u95 95),Z762⟩,⟨(R u96 Z1646 96),(R Z5201 u112 112),(R u96 Z1646 96),(R u96 Z1646 96)⟩,⟨Z2585,Z5989,Z2585,Z2585⟩,⟨Z3531,Z6844,Z3531,Z3531⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p31647 ok31647)
