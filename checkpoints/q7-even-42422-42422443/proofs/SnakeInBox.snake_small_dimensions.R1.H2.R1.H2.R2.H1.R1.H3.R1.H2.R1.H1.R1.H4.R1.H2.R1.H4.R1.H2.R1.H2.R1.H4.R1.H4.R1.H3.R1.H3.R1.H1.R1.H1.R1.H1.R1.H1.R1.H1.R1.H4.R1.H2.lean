import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H4_R1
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
private def s38644 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 3162391) (lf 6493974571253223391252) (lf 90117)) (node (lf 10625473221738958618640) (lf 139647037456474) (lf 10625473221738958618640) (lf 10625473221738958618640)) (node (lf 1564735) (lf 963883575726948406) (lf 1564735) (lf 1564735)) (node (lf 9003056068993060733092) (lf 1022421578950361108) (lf 9003056068993060733092) (lf 9003056068993060733092))) (node (node (lf 1646761) (lf 3293511) (lf 14765178902) (lf 1646761)) (node (lf 12416524453) (lf 113255335444508) (lf 12416524453) (lf 12416524453)) (node (lf 7047028807) (lf 123158993305676) (lf 7047028807) (lf 7047028807)) (node (lf 1859787) (lf 15235055652) (lf 1859787) (lf 1859787))) (node (node (lf 1450129) (lf 3187075) (lf 103365099356196) (lf 1450129)) (node (lf 97318524510375) (lf 9150512888952648220702) (lf 97318524510375) (lf 97318524510375)) (node (lf 15101173961) (lf 9371873843126332932172) (lf 15101173961) (lf 15101173961)) (node (lf 1007667) (lf 16845946950) (lf 1007667) (lf 1007667))) (node (node (lf 50031738724379) (lf 126452763508790) (lf 15571058792) (lf 50031738724379)) (node (lf 16443220133) (lf 927837185984872494) (lf 16443220133) (lf 16443220133)) (node (lf 136904298930329) (lf 1035953265466703962) (lf 136904298930329) (lf 136904298930329)) (node (lf 1121531563521802424) (lf 990895281510252556) (lf 1121531563521802424) (lf 1121531563521802424)))) (node (node (node (lf 1204359) (lf 3277089) (lf 990888684977258516) (lf 1204359)) (node (lf 3422855203) (lf 837756396002066460) (lf 3422855203) (lf 3422855203)) (node (lf 139650796044462) (lf 131948912263222) (lf 139650796044462) (lf 139650796044462)) (node (lf 1908841) (lf 1130507970141470742) (lf 1908841) (lf 1908841))) (node (node (lf 1155085) (lf 3342681) (lf 990893083426488346) (lf 1155085)) (node (lf 11745452171) (lf 1135024762163740700) (lf 11745452171) (lf 11745452171)) (node (lf 6107537483) (lf 139651802185806) (lf 6107537483) (lf 6107537483)) (node (lf 7315497005) (lf 15235072038) (lf 7315497005) (lf 7315497005))) (node (node (lf 1220629) (lf 8925921287) (lf 108862791794726) (lf 1220629)) (node (lf 8781442908838841073806) (lf 1116979577060278302) (lf 8781442908838841073806) (lf 8781442908838841073806)) (node (lf 6107619411) (lf 8265105228598277226574) (lf 6107619411) (lf 6107619411)) (node (lf 2056371) (lf 6936615359831718608908) (lf 2056371) (lf 2056371))) (node (node (lf 15944730714125) (lf 1106004) (lf 15944730714125) (lf 15944730714125)) (node (lf 34638307581975) (lf 123156980039726) (lf 34638307581975) (lf 34638307581975)) (node (lf 16913244364) (lf 9372063007504822370404) (lf 16913244364) (lf 16913244364)) (node (lf 1711436586065690684) (lf 81373390077966) (lf 1711436586065690684) (lf 1711436586065690684)))) (node (node (node (lf 1613957) (lf 3408175) (lf 990910675210141716) (lf 1613957)) (node (lf 15369347237) (lf 94564040146972) (lf 15369347237) (lf 15369347237)) (node (lf 55530505183301) (lf 125356808634426) (lf 55530505183301) (lf 55530505183301)) (node (lf 136905372803301) (lf 1022420479841370138) (lf 136905372803301) (lf 136905372803301))) (node (node (lf 43433863667727) (lf 3359079) (lf 7010555469509138186272) (lf 43433863667727)) (node (lf 95119232770189) (lf 7895981169550786134046) (lf 95119232770189) (lf 95119232770189)) (node (lf 13758980237) (lf 138552827412566) (lf 13758980237) (lf 13758980237)) (node (lf 8523735143) (lf 11812167728) (lf 8523735143) (lf 8523735143))) (node (node (lf 711652314142883974) (lf 1080950781048127518) (lf 118759067680816) (lf 711652314142883974)) (node (lf 132503030849709) (lf 9150368781461153497132) (lf 132503030849709) (lf 132503030849709)) (node (lf 103367511405016791359471638) (lf 1008923970718318676) (lf 103367511405016791359471638) (lf 103367511405016791359471638)) (node (lf 2072821) (lf 82472767504396) (lf 2072821) (lf 2072821))) (node (node (lf 2214846487) (lf 16912523388) (lf 2214846487) (lf 2214846487)) (node (lf 34638710399003) (lf 1116988373153251374) (lf 34638710399003) (lf 34638710399003)) (node (lf 6107553823) (lf 1022420478901846028) (lf 6107553823) (lf 6107553823)) (node (lf 140204511707326) (lf 87970459942926) (lf 140204511707326) (lf 140204511707326)))) (node (node (node (lf 598057) (lf 3309881) (lf 990882088041611286) (lf 598057)) (node (lf 1384489) (lf 102260621656092) (lf 1384489) (lf 1384489)) (node (lf 98531217821732469624815622) (lf 8855401027962940342330) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 909411) (lf 1022424878290599968) (lf 909411) (lf 909411))) (node (node (lf 1187857) (lf 3441009) (lf 7305793446681575456800) (lf 1187857)) (node (lf 8707709974640019669132) (lf 10603888670) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 13893197967) (lf 131956697071716) (lf 13893197967) (lf 13893197967)) (node (lf 9372026984762097385646) (lf 1130531062436134972) (lf 9372026984762097385646) (lf 9372026984762097385646))) (node (node (lf 10268893333) (lf 11678048302) (lf 1044956072446328892) (lf 10268893333)) (node (lf 1466531) (lf 138550008840236) (lf 1466531) (lf 1466531)) (node (lf 66526426882133) (lf 1144052852273938516) (lf 66526426882133) (lf 66526426882133)) (node (lf 17114783975) (lf 87970325725196) (lf 17114783975) (lf 17114783975))) (node (node (lf 105014166282395) (lf 126452763508820) (lf 105014166282395) (lf 105014166282395)) (node (lf 105015911211163) (lf 688182) (lf 105015911211163) (lf 105015911211163)) (node (lf 811043) (lf 1022418280012775438) (lf 811043) (lf 811043)) (node (lf 3293449) (lf 990900779202691086) (lf 3293449) (lf 3293449))))) (node (node (node (node (lf 155659) (lf 3293463) (lf 7969714097152671875092) (lf 155659)) (node (lf 10625756950164884619280) (lf 1117018060839911524) (lf 10625756950164884619280) (lf 10625756950164884619280)) (node (lf 34638576082975) (lf 1144027563506122806) (lf 34638576082975) (lf 34638576082975)) (node (lf 108203214782563847118798918) (lf 15234924564) (lf 108203214782563847118798918) (lf 108203214782563847118798918))) (node (node (lf 1812045835) (lf 3457357) (lf 7010483408616565243930) (lf 1812045835)) (node (lf 15637881001) (lf 1080977167783411740) (lf 15637881001) (lf 15637881001)) (node (lf 13490512069) (lf 136353133035596) (lf 13490512069) (lf 13490512069)) (node (lf 1663147) (lf 1022420480646676518) (lf 1663147) (lf 1663147))) (node (node (lf 3422724115) (lf 3416479) (lf 14765293604) (lf 3422724115)) (node (lf 131403519221927) (lf 1116979577060229150) (lf 131403519221927) (lf 131403519221927)) (node (lf 16174915729) (lf 9298122895628379537484) (lf 16174915729) (lf 16174915729)) (node (lf 111830139851395718072385586) (lf 14496325720) (lf 111830139851395718072385586) (lf 111830139851395718072385586))) (node (node (lf 85232590957989897410068490) (lf 139647037456438) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 1098981675520901268) (lf 1080959575597170734) (lf 1098981675520901268) (lf 1098981675520901268)) (node (lf 1117012018962432152) (lf 1135043453861691482) (lf 1117012018962432152) (lf 1117012018962432152)) (node (lf 2056315) (lf 990896381021896716) (lf 2056315) (lf 2056315)))) (node (node (node (lf 1335443) (lf 3260709) (lf 101165002326036) (lf 1335443)) (node (lf 12013854883) (lf 963857187447488540) (lf 12013854883) (lf 12013854883)) (node (lf 1597507) (lf 1035953265466703926) (lf 1597507) (lf 1597507)) (node (lf 66528037642341) (lf 1022435872735952918) (lf 66528037642341) (lf 66528037642341))) (node (node (lf 81000833945388945089052676) (lf 3473755) (lf 990896381961420826) (lf 81000833945388945089052676)) (node (lf 1417261) (lf 131948912263196) (lf 1417261) (lf 1417261)) (node (lf 13758980291) (lf 15301640276) (lf 13758980291) (lf 13758980291)) (node (lf 16175177901) (lf 1022420481317765168) (lf 16175177901) (lf 16175177901))) (node (node (lf 10182981044251920580612) (lf 1089564) (lf 990893084902883376) (lf 10182981044251920580612)) (node (lf 1450033) (lf 9150593953745941037086) (lf 1450033) (lf 1450033)) (node (lf 48933972369477) (lf 9150548944137946316878) (lf 48933972369477) (lf 48933972369477)) (node (lf 9224480056518695862450) (lf 5903624713299868942348) (lf 9224480056518695862450) (lf 9224480056518695862450))) (node (node (lf 33537319477269) (lf 1106010) (lf 33537319477269) (lf 33537319477269)) (node (lf 1515577) (lf 136351119769646) (lf 1515577) (lf 1515577)) (node (lf 8523620443) (lf 9372063008604333998182) (lf 8523620443) (lf 8523620443)) (node (lf 139104127525053) (lf 7010438366023221690382) (lf 139104127525053) (lf 139104127525053)))) (node (node (node (lf 581639) (lf 3178801) (lf 127553281785876) (lf 581639)) (node (lf 56628540203047) (lf 1026916379263352860) (lf 56628540203047) (lf 56628540203047)) (node (lf 97926681079912863791333380) (lf 138550948364346) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 136905372803273) (lf 972862188551864346) (lf 136905372803273) (lf 136905372803273))) (node (node (lf 81605370723245044590043142) (lf 3539303) (lf 96767761055776) (lf 81605370723245044590043142)) (node (lf 130304007577765) (lf 10603642910) (lf 130304007577765) (lf 130304007577765)) (node (lf 15906480325) (lf 15435874394) (lf 15906480325) (lf 15906480325)) (node (lf 8523735087) (lf 1130507972423172152) (lf 8523735087) (lf 8523735087))) (node (node (lf 963857191810515078) (lf 94566925910060) (lf 990895284463042616) (lf 963857191810515078)) (node (lf 132503030833297) (lf 1035922479140749356) (lf 132503030833297) (lf 132503030833297)) (node (lf 119311441649815) (lf 139646433181780) (lf 119311441649815) (lf 119311441649815)) (node (lf 8121147495) (lf 7010456379322219577356) (lf 8121147495) (lf 8121147495))) (node (node (lf 17044242358287) (lf 927853682350473292) (lf 17044242358287) (lf 17044242358287)) (node (lf 32439015923739) (lf 8855401021365870575662) (lf 32439015923739) (lf 32439015923739)) (node (lf 8523538463) (lf 124809334849548) (lf 8523538463) (lf 8523538463)) (node (lf 3260675) (lf 990883187016384526) (lf 3260675) (lf 3260675)))) (node (node (node (lf 1253511) (lf 3473723) (lf 96767089967126) (lf 1253511)) (node (lf 7046766631) (lf 13690830876) (lf 7046766631) (lf 7046766631)) (node (lf 118211393151171) (lf 1026922976333479994) (lf 118211393151171) (lf 118211393151171)) (node (lf 811051) (lf 138003474546720) (lf 811051) (lf 811051))) (node (node (lf 2214731789) (lf 3391859) (lf 108862389141536) (lf 2214731789)) (node (lf 26941189349391) (lf 125354929586206) (lf 26941189349391) (lf 26941189349391)) (node (lf 113813078204559) (lf 131956831289446) (lf 113813078204559) (lf 113813078204559)) (node (lf 1657386792662171696) (lf 124809335259198) (lf 1657386792662171696) (lf 1657386792662171696))) (node (node (lf 10805780629) (lf 1144009971790233646) (lf 990910678028714046) (lf 10805780629)) (node (lf 12685090995) (lf 7896134299634698403884) (lf 12685090995) (lf 12685090995)) (node (lf 66526963769429) (lf 1135024762163773526) (lf 66526963769429) (lf 66526963769429)) (node (lf 66527500640313) (lf 990883186882166796) (lf 66527500640313) (lf 66527500640313))) (node (node (lf 87421577519247) (lf 117656804606038) (lf 87421577519247) (lf 87421577519247)) (node (lf 9224218816401005428890) (lf 15301640246) (lf 9224218816401005428890) (lf 9224218816401005428890)) (node (lf 1859747) (lf 120955809325070) (lf 1859747) (lf 1859747)) (node (lf 3260685) (lf 127552879132686) (lf 3260685) (lf 3260685))))) (node (node (node (node (lf 548883) (lf 3244315) (lf 7010501419716539875348) (lf 548883)) (node (lf 88521290481808) (lf 1080990363332509798) (lf 88521290481808) (lf 88521290481808)) (node (lf 69823216672815) (lf 138546787287094) (lf 69823216672815) (lf 69823216672815)) (node (lf 131407277777063) (lf 1022405086409916438) (lf 131407277777063) (lf 131407277777063))) (node (node (lf 11476770955) (lf 3473749) (lf 8560009910810986151962) (lf 11476770955)) (node (lf 3959791659) (lf 6040485916) (lf 3959791659) (lf 3959791659)) (node (lf 1646789) (lf 117661569302606) (lf 1646789) (lf 1646789)) (node (lf 8389533805) (lf 1022424878693253158) (lf 8389533805) (lf 8389533805))) (node (node (lf 12013707411) (lf 3539325) (lf 990893084231794726) (lf 12013707411)) (node (lf 96218744414351) (lf 8486466131094915432478) (lf 96218744414351) (lf 96218744414351)) (node (lf 1008919579920498832) (lf 9298194953222417596492) (lf 1008919579920498832) (lf 1008919579920498832)) (node (lf 2007251) (lf 1802339) (lf 2007251) (lf 2007251))) (node (node (lf 86871821664394) (lf 102263507550266) (lf 86871821664394) (lf 86871821664394)) (node (lf 34638441930803) (lf 837765193840148526) (lf 34638441930803) (lf 34638441930803)) (node (lf 6107586587) (lf 8855464099248444571744) (lf 6107586587) (lf 6107586587)) (node (lf 1007675) (lf 107761535320076) (lf 1007675) (lf 1007675)))) (node (node (node (lf 1089541) (lf 3227943) (lf 103364025614356) (lf 1089541)) (node (lf 10773096719422698307588) (lf 1035914782559158300) (lf 10773096719422698307588) (lf 10773096719422698307588)) (node (lf 14161584323) (lf 1135043453861691446) (lf 14161584323) (lf 14161584323)) (node (lf 108807751456828358694338600) (lf 15234940950) (lf 108807751456828358694338600) (lf 108807751456828358694338600))) (node (node (lf 112711552868493) (lf 3440993) (lf 118757591285786) (lf 112711552868493)) (node (lf 33538393350157) (lf 1035953265466703900) (lf 33538393350157) (lf 33538393350157)) (node (lf 1679437) (lf 16912449620) (lf 1679437) (lf 1679437)) (node (lf 16980484301) (lf 1022425978875985968) (lf 16980484301) (lf 16980484301))) (node (node (lf 47832447049751) (lf 126452897726492) (lf 7969849220534656024624) (lf 47832447049751)) (node (lf 62125695672361) (lf 9150611968144450551838) (lf 62125695672361) (lf 62125695672361)) (node (lf 12544308436063486623764) (lf 1080977167783510094) (lf 12544308436063486623764) (lf 12544308436063486623764)) (node (lf 8121131093) (lf 7231790286609372577804) (lf 8121131093) (lf 8121131093))) (node (node (lf 10478020867438799912972) (lf 15301927012) (lf 10478020867438799912972) (lf 10478020867438799912972)) (node (lf 11511308765289750265880) (lf 9371864819434403758126) (lf 11511308765289750265880) (lf 11511308765289750265880)) (node (lf 6510272543) (lf 1022398488668962828) (lf 6510272543) (lf 6510272543)) (node (lf 1139548160517701820) (lf 5903651735997144842254) (lf 1139548160517701820) (lf 1139548160517701820)))) (node (node (node (lf 1630343) (lf 3309873) (lf 8559982887014198624278) (lf 1630343)) (node (lf 88859811120685952419553286) (lf 442396) (lf 88859811120685952419553286) (lf 88859811120685952419553286)) (node (lf 8412634141899923931268) (lf 7896134307331279798330) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 8855486620552901755048) (lf 16845586458) (lf 8855486620552901755048) (lf 8855486620552901755048))) (node (node (lf 96217938911371) (lf 3391851) (lf 7010609512704666730528) (lf 96217938911371)) (node (lf 103915460010125) (lf 86867458834462) (lf 103915460010125) (lf 103915460010125)) (node (lf 15906480269) (lf 17046683738) (lf 15906480269) (lf 15906480269)) (node (lf 16175194319) (lf 1044959920468590648) (lf 16175194319) (lf 16175194319))) (node (node (lf 3825410071) (lf 927836090164428844) (lf 108863999754296) (lf 3825410071)) (node (lf 1080961229026328720) (lf 11543412780) (lf 1080961229026328720) (lf 1080961229026328720)) (node (lf 1108004270019068102) (lf 1035953265466703956) (lf 1108004270019068102) (lf 1108004270019068102)) (node (lf 8523800663) (lf 84671790792716) (lf 8523800663) (lf 8523800663))) (node (node (lf 2080595983) (lf 1144026464464650316) (lf 2080595983) (lf 2080595983)) (node (lf 94905178115550791936065562) (lf 9371972905825460846638) (lf 94905178115550791936065562) (lf 94905178115550791936065562)) (node (lf 193520556769312) (lf 16845471756) (lf 193520556769312) (lf 193520556769312)) (node (lf 3482023) (lf 96766553096206) (lf 3482023) (lf 3482023)))) (node (node (node (lf 1253509) (lf 3547567) (lf 990895282181341206) (lf 1253509)) (node (lf 3825606697) (lf 737308) (lf 3825606697) (lf 3825606697)) (node (lf 7896134315035445444742) (lf 1144016568389943354) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 1941731) (lf 1022408385884373028) (lf 1941731) (lf 1941731))) (node (node (lf 10805715087) (lf 3539315) (lf 127554087092256) (lf 10805715087)) (node (lf 34637904994319) (lf 138549069316126) (lf 34637904994319) (lf 34637904994319)) (node (lf 15101190349) (lf 136355548954736) (lf 15101190349) (lf 15101190349)) (node (lf 16175177905) (lf 15235268670) (lf 16175177905) (lf 16175177905))) (node (node (lf 14563942553) (lf 1105974) (lf 108864805060676) (lf 14563942553)) (node (lf 12685041813) (lf 9371873825534146887724) (lf 12685041813) (lf 12685041813)) (node (lf 103971162662587912732344344) (lf 9371954913417183887446) (lf 103971162662587912732344344) (lf 103971162662587912732344344)) (node (lf 136905775456473) (lf 7231916387398939181068) (lf 136905775456473) (lf 136905775456473))) (node (node (lf 7010483411371519295630) (lf 1035945570965700694) (lf 7010483411371519295630) (lf 7010483411371519295630)) (node (lf 68723570860077) (lf 16912449590) (lf 68723570860077) (lf 68723570860077)) (node (lf 107598678076773038304280612) (lf 15234875406) (lf 107598678076773038304280612) (lf 107598678076773038304280612)) (node (lf 3260687) (lf 5903651739295679725588) (lf 3260687) (lf 3260687))))) (node (node (node (node (lf 1204357) (lf 3522845) (lf 91269397528596) (lf 1204357)) (node (lf 1008894837821472912) (lf 1144050653250650119) (lf 1008894837821472912) (lf 1008894837821472912)) (node (lf 140200551866543) (lf 1080981565829988406) (lf 140200551866543) (lf 140200551866543)) (node (lf 9076870068535266394310) (lf 1022413882503069718) (lf 9076870068535266394310) (lf 9076870068535266394310))) (node (node (lf 13624270987) (lf 3178841) (lf 990883187821690906) (lf 13624270987)) (node (lf 12550774955) (lf 117653784674332) (lf 12550774955) (lf 12550774955)) (node (lf 1908937) (lf 126457662455886) (lf 1908937) (lf 1908937)) (node (lf 7315693645) (lf 124809335062566) (lf 7315693645) (lf 7315693645))) (node (node (lf 14161207443) (lf 3441023) (lf 7231979452087373643814) (lf 14161207443)) (node (lf 131403384938639) (lf 1008893184392773662) (lf 131403384938639) (lf 131403384938639)) (node (lf 1080987069563076752) (lf 1035941170838667342) (lf 1080987069563076752) (lf 1080987069563076752)) (node (lf 2023635) (lf 16846225512) (lf 2023635) (lf 2023635))) (node (node (lf 837756402512576650) (lf 1116994971095728186) (lf 837756402512576650) (lf 837756402512576650)) (node (lf 31339772698647) (lf 113261375242286) (lf 31339772698647) (lf 31339772698647)) (node (lf 138553499295948) (lf 9150666047623862812768) (lf 138553499295948) (lf 138553499295948)) (node (lf 2072701) (lf 14765096972) (lf 2072701) (lf 2072701)))) (node (node (node (lf 565253) (lf 3375405) (lf 104463537258516) (lf 565253)) (node (lf 11611185315) (lf 1144001175226662940) (lf 11611185315) (lf 11611185315)) (node (lf 8338874188302428700867) (lf 12482936890) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 136905372803303) (lf 1022407285701640218) (lf 136905372803303) (lf 136905372803303))) (node (node (lf 918828891447050372) (lf 3391845) (lf 90170691190816) (lf 918828891447050372)) (node (lf 97318390292645) (lf 1117019159478976540) (lf 97318390292645) (lf 97318390292645)) (node (lf 12249124496039062568972) (lf 125358687682646) (lf 12249124496039062568972) (lf 12249124496039062568972)) (node (lf 7584211047) (lf 138003474677808) (lf 7584211047) (lf 7584211047))) (node (node (lf 84023517546408279848181766) (lf 10604290078) (lf 8560172052492199690288) (lf 84023517546408279848181766)) (node (lf 11216124826914795094032) (lf 9372080983420424912926) (lf 11216124826914795094032) (lf 11216124826914795094032)) (node (lf 5973401671) (lf 8855446074954330406990) (lf 5973401671) (lf 5973401671)) (node (lf 16980582645) (lf 81373255860236) (lf 16980582645) (lf 16980582645))) (node (node (lf 34636831121435) (lf 16107233392) (lf 34636831121435) (lf 34636831121435)) (node (lf 16711622809) (lf 8486430111093989425198) (lf 16711622809) (lf 16711622809)) (node (lf 6107619407) (lf 1022407284762116108) (lf 6107619407) (lf 6107619407)) (node (lf 140204310388927) (lf 6493974567954688507918) (lf 140204310388927) (lf 140204310388927)))) (node (node (node (lf 598023) (lf 3522871) (lf 7969714098252183502870) (lf 598023)) (node (lf 8486285992611741450374) (lf 139646432886812) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 1630279) (lf 9298086856935755857978) (lf 1630279) (lf 1630279)) (node (lf 909421) (lf 1022418281220735008) (lf 909421) (lf 909421))) (node (node (lf 7600770206283894702214) (lf 3539307) (lf 7231979448788838760480) (lf 7600770206283894702214)) (node (lf 6936768500368374268044) (lf 8412553054010376405022) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 1695823) (lf 136354475212896) (lf 1695823) (lf 1695823)) (node (lf 16040911023) (lf 1130512370738184252) (lf 16040911023) (lf 16040911023))) (node (node (lf 5972893717) (lf 1144008872278605868) (lf 104466221613116) (lf 5972893717)) (node (lf 3959873587) (lf 125355869110316) (lf 3959873587) (lf 3959873587)) (node (lf 1108004270018969750) (lf 1144040757645852756) (lf 1108004270018969750) (lf 1108004270018969750)) (node (lf 7986667575) (lf 7010483400919983849484) (lf 7986667575) (lf 7986667575))) (node (node (lf 4228112407) (lf 117656804573268) (lf 4228112407) (lf 4228112407)) (node (lf 105016045559963) (lf 12482723894) (lf 105016045559963) (lf 105016045559963)) (node (lf 15101272225) (lf 1022405085873045518) (lf 15101272225) (lf 15101272225)) (node (lf 3178761) (lf 103363622961166) (lf 3178761) (lf 3178761)))) (node (node (node (lf 1384593) (lf 3162439) (lf 990899680227917846) (lf 1384593)) (node (lf 11879653543) (lf 16107044892) (lf 11879653543) (lf 11879653543)) (node (lf 8486466157489704943750) (lf 113263388508236) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 1958115) (lf 1022421580024102948) (lf 1958115) (lf 1958115))) (node (node (lf 11879456909) (lf 3424633) (lf 990888686051000356) (lf 11879456909)) (node (lf 91276186993368266130636814) (lf 927828390697353246) (lf 91276186993368266130636814) (lf 91276186993368266130636814)) (node (lf 16174932169) (lf 139654620758136) (lf 16174932169) (lf 16174932169)) (node (lf 958563) (lf 16845930564) (lf 958563) (lf 958563))) (node (node (lf 32437673631771) (lf 117653515976709) (lf 14765572166) (lf 32437673631771)) (node (lf 12416491669) (lf 1080958476085837868) (lf 12416491669) (lf 12416491669)) (node (lf 123709622509721) (lf 9298276023513268551766) (lf 123709622509721) (lf 123709622509721)) (node (lf 136905641107641) (lf 96766418878476) (lf 136905641107641) (lf 136905641107641))) (node (node (lf 855771900802154638) (lf 1144031962157006934) (lf 855771900802154638) (lf 855771900802154638)) (node (lf 16980091067) (lf 1026932871938015286) (lf 16980091067) (lf 16980091067)) (node (lf 130307497435301) (lf 1022405086275698708) (lf 130307497435301) (lf 130307497435301)) (node (lf 3195157) (lf 7305604288900155785236) (lf 3195157) (lf 3195157)))))) (node (node (node (node (node (lf 90119) (lf 3211543) (lf 6789122476433113088020) (lf 90119)) (node (lf 87046200935750735069642768) (lf 1135030260326170720) (lf 87046200935750735069642768) (lf 87046200935750735069642768)) (node (lf 34638576148527) (lf 113255738097718) (lf 34638576148527) (lf 34638576148527)) (node (lf 9003074083391570215076) (lf 1022425976996937748) (lf 9003074083391570215076) (lf 9003074083391570215076))) (node (node (lf 7379454317793767374980) (lf 3342663) (lf 127553416003606) (lf 7379454317793767374980)) (node (lf 15637749925) (lf 963883575726948380) (lf 15637749925) (lf 15637749925)) (node (lf 5973286981) (lf 125358016593996) (lf 5973286981) (lf 5973286981)) (node (lf 1859755) (lf 16845668388) (lf 1859755) (lf 1859755))) (node (node (lf 1204243) (lf 3219847) (lf 990896382632509476) (lf 1204243)) (node (lf 97318524510351) (lf 9371873817837565493278) (lf 97318524510351) (lf 97318524510351)) (node (lf 16174915785) (lf 1117004865827668044) (lf 16174915785) (lf 16174915785)) (node (lf 811091) (lf 124809335472216) (lf 811091) (lf 811091))) (node (node (lf 50031738740763) (lf 131950321729590) (lf 50031738740763) (lf 50031738740763)) (node (lf 16443023509) (lf 95663149203502) (lf 16443023509) (lf 16443023509)) (node (lf 1117015867454570696) (lf 1080989262411497562) (lf 1117015867454570696) (lf 1117015867454570696)) (node (lf 9187586568371679461560) (lf 8560136003903971360780) (lf 9187586568371679461560) (lf 9187586568371679461560)))) (node (node (node (lf 1204363) (lf 3178789) (lf 96766955749396) (lf 1204363)) (node (lf 11208532131) (lf 10603446300) (lf 11208532131) (lf 11208532131)) (node (lf 139650796044446) (lf 136347495645238) (lf 139650796044446) (lf 139650796044446)) (node (lf 62129454243941) (lf 1022425977131155478) (lf 62129454243941) (lf 62129454243941))) (node (node (lf 42333143965709) (lf 3359067) (lf 101165404979226) (lf 42333143965709)) (node (lf 12550758563) (lf 1144031961552699420) (lf 12550758563) (lf 12550758563)) (node (lf 6107553867) (lf 14362001492) (lf 6107553867) (lf 6107553867)) (node (lf 16175177957) (lf 11141079078) (lf 16175177957) (lf 16175177957))) (node (node (lf 46731190542357) (lf 136348368306183) (lf 118758396592166) (lf 46731190542357)) (node (lf 8781505959783715651726) (lf 1134993975838195742) (lf 8781505959783715651726) (lf 8781505959783715651726)) (node (lf 14430134467) (lf 8412679181188222074958) (lf 14430134467) (lf 14430134467)) (node (lf 1859795) (lf 990869992742436876) (lf 1859795) (lf 1859795))) (node (node (lf 33537051025429) (lf 14362386518) (lf 33537051025429) (lf 33537051025429)) (node (lf 65425170161687) (lf 125356003328046) (lf 65425170161687) (lf 65425170161687)) (node (lf 138553499295948) (lf 9150666050922397696102) (lf 138553499295948) (lf 138553499295948)) (node (lf 14020088513050675347516) (lf 5903633721598635327502) (lf 14020088513050675347516) (lf 14020088513050675347516)))) (node (node (node (lf 122887) (lf 3440943) (lf 118757188632596) (lf 122887)) (node (lf 8412490009117514285188) (lf 95661135872028) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 55531042054213) (lf 126456320278586) (lf 55531042054213) (lf 55531042054213)) (node (lf 132506789388457) (lf 1022421579353014298) (lf 132506789388457) (lf 132506789388457))) (node (node (lf 81604190059559036492267526) (lf 3408231) (lf 7231916398394055458848) (lf 81604190059559036492267526)) (node (lf 103915460059277) (lf 8412490003615593103390) (lf 103915460059277) (lf 103915460059277)) (node (lf 121509793849541) (lf 139652339056726) (lf 121509793849541) (lf 121509793849541)) (node (lf 7449927759) (lf 16845766704) (lf 7449927759) (lf 7449927759))) (node (node (lf 7895918115861830975622) (lf 1134993976576671774) (lf 1044956071641022512) (lf 7895918115861830975622)) (node (lf 132503030849705) (lf 11543167020) (lf 132503030849705) (lf 132503030849705)) (node (lf 119311441748167) (lf 1117010363385823316) (lf 119311441748167) (lf 119311441748167)) (node (lf 2007269) (lf 5903651734897633214476) (lf 2007269) (lf 2007269))) (node (node (lf 34636831121423) (lf 16912539772) (lf 34636831121423) (lf 34636831121423)) (node (lf 33539064487963) (lf 1144009971320127534) (lf 33539064487963) (lf 33539064487963)) (node (lf 8523571231) (lf 1022421578413490188) (lf 8523571231) (lf 8523571231)) (node (lf 1148555360443678910) (lf 990882087504740366) (lf 1148555360443678910) (lf 1148555360443678910)))) (node (node (node (lf 79791760605869320014184452) (lf 3359035) (lf 990883187553255446) (lf 79791760605869320014184452)) (node (lf 2751782949) (lf 1008908577555300380) (lf 2751782949) (lf 2751782949)) (node (lf 98531217821735768226848774) (lf 9298122885732774887482) (lf 98531217821735768226848774) (lf 98531217821735768226848774)) (node (lf 909387) (lf 1022425977802244128) (lf 909387) (lf 909387))) (node (node (lf 1140973581) (lf 3457393) (lf 8560172043696106668064) (lf 1140973581)) (node (lf 8707709976289488437388) (lf 117658348077086) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 16040714439) (lf 136354743648356) (lf 16040714439) (lf 16040714439)) (node (lf 1974385) (lf 15235252284) (lf 1974385) (lf 1974385))) (node (node (lf 10805780631) (lf 927837189810274350) (lf 14765490236) (lf 10805780631)) (node (lf 1466515) (lf 139649520484396) (lf 1466515) (lf 1466515)) (node (lf 48934106603545) (lf 1008923970718351446) (lf 48934106603545) (lf 48934106603545)) (node (lf 17114783959) (lf 7010501415318493364236) (lf 17114783959) (lf 17114783959))) (node (node (lf 88521357582479) (lf 136348368306260) (lf 88521357582479) (lf 88521357582479)) (node (lf 9224227824150620029098) (lf 14362001462) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 1876195) (lf 1022420479036063758) (lf 1876195) (lf 1876195)) (node (lf 3326217) (lf 108861181181966) (lf 3326217) (lf 3326217))))) (node (node (node (node (lf 286731) (lf 3326231) (lf 990879888884105236) (lf 286731)) (node (lf 10625756950164750401552) (lf 1117018059967332359) (lf 10625756950164750401552) (lf 10625756950164750401552)) (node (lf 69823216705583) (lf 123151745450038) (lf 69823216705583) (lf 69823216705583)) (node (lf 108203214782563847118798886) (lf 16845537300) (lf 108203214782563847118798886) (lf 108203214782563847118798886))) (node (node (lf 1812062219) (lf 3490125) (lf 7305631313796454940698) (lf 1812062219)) (node (lf 8560118009301034123428) (lf 1117005965339246620) (lf 8560118009301034123428) (lf 8560118009301034123428)) (node (lf 1646791) (lf 138552156323916) (lf 1646791) (lf 1646791)) (node (lf 9224444023323630321834) (lf 1130506871703568422) (lf 9224444023323630321834) (lf 9224444023323630321834))) (node (node (lf 1812127763) (lf 3441021) (lf 6936768496512700645414) (lf 1812127763)) (node (lf 105015240155279) (lf 963857187716382750) (lf 105015240155279) (lf 105015240155279)) (node (lf 16175079625) (lf 1035940071327088716) (lf 16175079625) (lf 16175079625)) (node (lf 2023669) (lf 15235481688) (lf 2023669) (lf 2023669))) (node (node (lf 102815008776339) (lf 12483338298) (lf 102815008776339) (lf 102815008776339)) (node (lf 1098979476094877844) (lf 1135002771930923054) (lf 1098979476094877844) (lf 1098979476094877844)) (node (lf 9150593986187843141784) (lf 1144050653250650202) (lf 9150593986187843141784) (lf 9150593986187843141784)) (node (lf 1024123) (lf 8560145011103226118156) (lf 1024123) (lf 1024123)))) (node (node (node (lf 1597587) (lf 3309861) (lf 7010609506107596963860) (lf 1597587)) (node (lf 12013887651) (lf 86867458637852) (lf 12013887651) (lf 12013887651)) (node (lf 4765294659) (lf 1144039658134208566) (lf 4765294659) (lf 4765294659)) (node (lf 62129454227529) (lf 124809334931478) (lf 62129454227529) (lf 62129454227529))) (node (node (lf 81000834017446539126980612) (lf 3490139) (lf 104463939911706) (lf 81000834017446539126980612)) (node (lf 26941055131661) (lf 136347495645212) (lf 26941055131661) (lf 26941055131661)) (node (lf 13758980235) (lf 15435874388) (lf 13758980235) (lf 13758980235)) (node (lf 16980484325) (lf 1022421580829409328) (lf 16980484325) (lf 16980484325))) (node (node (lf 10268876947) (lf 229383) (lf 101166881374256) (lf 10268876947)) (node (lf 62125695688749) (lf 9298167906335885885470) (lf 62125695688749) (lf 62125695688749)) (node (lf 48933972369429) (lf 9298122896727891165262) (lf 48933972369429) (lf 48933972369429)) (node (lf 2007157) (lf 6493920523659648335884) (lf 2007157) (lf 2007157))) (node (node (lf 33537319477261) (lf 15033171975) (lf 33537319477261) (lf 33537319477261)) (node (lf 66524279136297) (lf 138550143057966) (lf 66524279136297) (lf 66524279136297)) (node (lf 6510305311) (lf 9298276037806919712880) (lf 6510305311) (lf 6510305311)) (node (lf 1139548161054703836) (lf 7969669057857863204878) (lf 1139548161054703836) (lf 1139548161054703836)))) (node (node (node (lf 1171591) (lf 3211569) (lf 5903651740395191353366) (lf 1171591)) (node (lf 88858040197222780681601030) (lf 1035923578652311580) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 125907840311491) (lf 139650460008506) (lf 125907840311491) (lf 125907840311491)) (node (lf 136905372803241) (lf 124809334964250) (lf 136905372803241) (lf 136905372803241))) (node (node (lf 81605370723245044522893318) (lf 3211625) (lf 7969822190140798730272) (lf 81605370723245044522893318)) (node (lf 103915728511117) (lf 918821190502891550) (lf 103915728511117) (lf 103915728511117)) (node (lf 13758931085) (lf 16107044954) (lf 13758931085) (lf 13758931085)) (node (lf 7449731119) (lf 1022424879901212728) (lf 7449731119) (lf 7449731119))) (node (node (lf 1253401) (lf 837764097616855084) (lf 103366441533496) (lf 1253401)) (node (lf 797232803100295312) (lf 102266124582956) (lf 797232803100295312) (lf 797232803100295312)) (node (lf 135804250415255) (lf 1026943867054456916) (lf 135804250415255) (lf 135804250415255)) (node (lf 8121147479) (lf 7305604284502109274124) (lf 8121147479) (lf 8121147479))) (node (node (lf 34636696870935) (lf 112159112200268) (lf 34636696870935) (lf 34636696870935)) (node (lf 94905178124558541550665770) (lf 9150548926545760272430) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (node (lf 8523472927) (lf 138003474382860) (lf 8523472927) (lf 8523472927)) (node (lf 3326211) (lf 91268994875406) (lf 3326211) (lf 3326211)))) (node (node (node (lf 1384583) (lf 3506491) (lf 7969822184643240591382) (lf 1384583)) (node (lf 3288670245) (lf 13825064988) (lf 3288670245) (lf 3288670245)) (node (lf 127007486173379) (lf 1080966172667232314) (lf 127007486173379) (lf 127007486173379)) (node (lf 614443) (lf 1044959918857977888) (lf 614443) (lf 614443))) (node (node (lf 3288473613) (lf 3424627) (lf 118757993938976) (lf 3288473613)) (node (lf 34637904994343) (lf 126454441230366) (lf 34637904994343) (lf 34637904994343)) (node (lf 131405532684431) (lf 136354877866086) (lf 131405532684431) (lf 131405532684431)) (node (lf 16175194345) (lf 138003474792510) (lf 16175194345) (lf 16175194345))) (node (node (lf 12416393365) (lf 1144009971924451374) (lf 118760007204926) (lf 12416393365)) (node (lf 12416606373) (lf 927836087278747692) (lf 12416606373) (lf 12416606373)) (node (lf 66526426865737) (lf 1144031961552732246) (lf 66526426865737) (lf 66526426865737)) (node (lf 13872496543863466164312) (lf 91268860657676) (lf 13872496543863466164312) (lf 13872496543863466164312))) (node (node (lf 105014032031895) (lf 1008923973335646294) (lf 105014032031895) (lf 105014032031895)) (node (lf 9224227823600260169882) (lf 15435874358) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 1876069) (lf 124809334865934) (lf 1876069) (lf 1876069)) (node (lf 3162383) (lf 5903633724897170210836) (lf 3162383) (lf 3162383))))) (node (node (node (node (lf 548899) (lf 3277083) (lf 90169885884436) (lf 548899)) (node (lf 1008894837821472912) (lf 1135033558995271782) (lf 1008894837821472912) (lf 1008894837821472912)) (node (lf 69823216672799) (lf 139646433132598) (lf 69823216672799) (lf 69823216672799)) (node (lf 135805324288167) (lf 1022407285433204758) (lf 135805324288167) (lf 135805324288167))) (node (node (lf 13624254603) (lf 3490133) (lf 87971265249306) (lf 13624254603)) (node (lf 3959808043) (lf 123151745450012) (lf 3959808043) (lf 3959808043)) (node (lf 14564270277) (lf 13825163342) (lf 14564270277) (lf 14564270277)) (node (lf 7584194637) (lf 1022425978204897318) (lf 7584194637) (lf 7584194637))) (node (node (lf 14161191059) (lf 3359103) (lf 101166210285606) (lf 14161191059)) (node (lf 105015105904783) (lf 8855401012569777553438) (lf 105015105904783) (lf 105015105904783)) (node (lf 1080977173958426768) (lf 9298276018015710412876) (lf 1080977173958426768) (lf 1080977173958426768)) (node (lf 2007219) (lf 1859804) (lf 2007219) (lf 2007219))) (node (node (lf 102265185853586) (lf 102263507599418) (lf 102265185853586) (lf 102265185853586)) (node (lf 31339772796967) (lf 9297996778346138517550) (lf 31339772796967) (lf 31339772796967)) (node (lf 6107521051) (lf 9371972933313251541088) (lf 6107521051) (lf 6107521051)) (node (lf 2072827) (lf 108861046964236) (lf 2072827) (lf 2072827)))) (node (node (node (lf 106501) (lf 3260711) (lf 7231979442191768993812) (lf 106501)) (node (lf 88255274378863047984037892) (lf 1080950779503951900) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 13624729795) (lf 1144052852273938486) (lf 13624729795) (lf 13624729795)) (node (lf 108807751488355205353373736) (lf 16845553686) (lf 108807751488355205353373736) (lf 108807751488355205353373736))) (node (node (lf 774698310208405636) (lf 3490145) (lf 14765211674) (lf 774698310208405636)) (node (lf 33538124849165) (lf 1080989262411497500) (lf 33538124849165) (lf 33538124849165)) (node (lf 1495254455082893380) (lf 17046683732) (lf 1495254455082893380) (lf 1495254455082893380)) (node (lf 16980484269) (lf 1130512369932877872) (lf 16980484269) (lf 16980484269))) (node (node (lf 84022336846697872777953286) (lf 783713205641134110) (lf 990896383437815856) (lf 84022336846697872777953286)) (node (lf 62125695672337) (lf 9371972897029367824414) (lf 62125695672337) (lf 62125695672337)) (node (lf 12544308434414017740820) (lf 1117005965339344974) (lf 12544308434414017740820) (lf 12544308434414017740820)) (node (lf 8389566565) (lf 7969660049559096819724) (lf 8389566565) (lf 8389566565))) (node (node (lf 1302559) (lf 15436128358) (lf 1302559) (lf 1302559)) (node (lf 11511308765289750265880) (lf 927837186387722286) (lf 11511308765289750265880) (lf 11511308765289750265880)) (node (lf 8523620431) (lf 1022399588180606988) (lf 8523620431) (lf 8523620431)) (node (lf 9335178535360133824700) (lf 7010456380421731205134) (lf 9335178535360133824700) (lf 9335178535360133824700)))) (node (node (node (lf 139271) (lf 3195187) (lf 84672461881366) (lf 139271)) (node (lf 127004935774371) (lf 113254932594716) (lf 127004935774371) (lf 127004935774371)) (node (lf 1026930679425286276) (lf 927843783860142138) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 9150634525732254580904) (lf 1022407286104293408) (lf 9150634525732254580904) (lf 9150634525732254580904))) (node (node (lf 113810124955787) (lf 3441003) (lf 990895282852429856) (lf 113810124955787)) (node (lf 130304812884133) (lf 1026907583170396190) (lf 130304812884133) (lf 130304812884133)) (node (lf 121509793800333) (lf 125359358771296) (lf 121509793800333) (lf 121509793800333)) (node (lf 16175194287) (lf 15235219512) (lf 16175194287) (lf 16175194287))) (node (node (lf 5972893719) (lf 94566926155820) (lf 118759604551736) (lf 5972893719)) (node (lf 1080961229026295952) (lf 117659287601196) (lf 1080961229026295952) (lf 1080961229026295952)) (node (lf 972895731106496662) (lf 1117018059967332436) (lf 972895731106496662) (lf 972895731106496662)) (node (lf 8523800631) (lf 6125039685380314759180) (lf 8523800631) (lf 8523800631))) (node (node (lf 4228112411) (lf 963883579015348302) (lf 4228112411) (lf 4228112411)) (node (lf 94905178124557991190806554) (lf 8855473078959908634670) (lf 94905178124557991190806554) (lf 94905178124557991190806554)) (node (lf 15101305049) (lf 1022399588314824718) (lf 15101305049) (lf 15101305049)) (node (lf 3514795) (lf 990893082621181966) (lf 3514795) (lf 3514795)))) (node (node (node (lf 1384581) (lf 3195205) (lf 103364159832086) (lf 1384581)) (node (lf 7046832169) (lf 15033171996) (lf 7046832169) (lf 7046832169)) (node (lf 8486430125394151096454) (lf 9371972912422530613306) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 2056429) (lf 1022413883442593828) (lf 2056429) (lf 2056429))) (node (node (lf 11879456911) (lf 3252619) (lf 7010510435711887654948) (lf 11879456911)) (node (lf 61027123601455) (lf 139648580960286) (lf 61027123601455) (lf 61027123601455)) (node (lf 16174932173) (lf 138554572243056) (lf 16174932173) (lf 16174932173)) (node (lf 16175145137) (lf 1022425980218163268) (lf 16175145137) (lf 16175145137))) (node (node (lf 14564139161) (lf 112159112134710) (lf 14765555780) (lf 14564139161)) (node (lf 12013838485) (lf 963864884297777196) (lf 12013838485) (lf 12013838485)) (node (lf 103972048137830297584074776) (lf 8486529212276024311894) (lf 103972048137830297584074776) (lf 103972048137830297584074776)) (node (lf 136905775456441) (lf 7305703363693911605260) (lf 136905775456441) (lf 136905775456441))) (node (node (lf 720663361889681550) (lf 1035945571099918422) (lf 720663361889681550) (lf 720663361889681550)) (node (lf 68723570860061) (lf 17046683702) (lf 68723570860061) (lf 68723570860061)) (node (lf 107598678076771388835266596) (lf 9530466318) (lf 107598678076771388835266596) (lf 107598678076771388835266596)) (node (lf 3293455) (lf 6493947549655459119124) (lf 3293455) (lf 3293455))))) (node (node (node (node (lf 1335429) (lf 3178785) (lf 6789194534027151147028) (lf 1335429)) (node (lf 123156108083344) (lf 1144052852743716988) (lf 123156108083344) (lf 123156108083344)) (node (lf 140200551866527) (lf 1117010363385823286) (lf 140200551866527) (lf 140200551866527)) (node (lf 9076870068535266394278) (lf 1130500273559961622) (lf 9076870068535266394278) (lf 9076870068535266394278))) (node (node (lf 11476885643) (lf 3211609) (lf 91269800181786) (lf 11476885643)) (node (lf 11611234443) (lf 1008923970718318620) (lf 11611234443) (lf 11611234443)) (node (lf 15638143177) (lf 131955220676686) (lf 15638143177) (lf 15638143177)) (node (lf 7315693613) (lf 138003474595878) (lf 7315693613) (lf 7315693613))) (node (node (lf 12013756563) (lf 3473791) (lf 7969849215037097885734) (lf 12013756563)) (node (lf 131404458745999) (lf 1026907583170691102) (lf 131404458745999) (lf 131404458745999)) (node (lf 1728595) (lf 1117005965339295822) (lf 1728595) (lf 1728595)) (node (lf 2023603) (lf 5903597691702104670220) (lf 2023603) (lf 2023603))) (node (node (lf 18143888236565) (lf 13691297868) (lf 18143888236565) (lf 18143888236565)) (node (lf 34638307680295) (lf 11677630510) (lf 34638307680295) (lf 34638307680295)) (node (lf 15034196172) (lf 9372081019704308629600) (lf 15034196172) (lf 15034196172)) (node (lf 1711436586065756268) (lf 127552744914956) (lf 1711436586065756268) (lf 1711436586065756268)))) (node (node (node (lf 1155205) (lf 3440941) (lf 990899680093700116) (lf 1155205)) (node (lf 15369281699) (lf 11543085084) (lf 15369281699) (lf 15369281699)) (node (lf 1613893) (lf 117660227125306) (lf 1613893) (lf 1613893)) (node (lf 132506789404873) (lf 1022408385213284378) (lf 132506789404873) (lf 132506789404873))) (node (node (lf 918828891648401540) (lf 3424613) (lf 990883188224344096) (lf 918828891648401540)) (node (lf 103915728511147) (lf 1117024657037197340) (lf 103915728511147) (lf 103915728511147)) (node (lf 1495254455082844172) (lf 126458199326806) (lf 1495254455082844172) (lf 1495254455082844172)) (node (lf 8523751535) (lf 1044959919931719728) (lf 8523751535) (lf 8523751535))) (node (node (lf 118207768879251) (lf 10603446279) (lf 107763951239216) (lf 118207768879251)) (node (lf 11216124826914660876304) (lf 783720896786710572) (lf 11216124826914660876304) (lf 11216124826914660876304)) (node (lf 5973401623) (lf 9150593980134220103758) (lf 5973401623) (lf 5973401623)) (node (lf 16712114405) (lf 5903633720499123699724) (lf 16712114405) (lf 16712114405))) (node (node (lf 2214846491) (lf 16644087928) (lf 2214846491) (lf 2214846491)) (node (lf 136351858360472) (lf 9298086850338686091310) (lf 136351858360472) (lf 136351858360472)) (node (lf 8523571287) (lf 1022408384273760268) (lf 8523571287) (lf 8523571287)) (node (lf 140204511772910) (lf 7010483402019495477262) (lf 140204511772910) (lf 140204511772910)))) (node (node (node (lf 204817) (lf 3178809) (lf 990879889018322966) (lf 204817)) (node (lf 1035920284480454790) (lf 12482723868) (lf 1035920284480454790) (lf 1035920284480454790)) (node (lf 56630687948871) (lf 1008908577555513402) (lf 56630687948871) (lf 56630687948871)) (node (lf 893027) (lf 1022420480244023328) (lf 893027) (lf 893027))) (node (node (lf 7600842263877932630150) (lf 3285391) (lf 990896382364074016) (lf 7600842263877932630150)) (node (lf 8707709976289488486564) (lf 9150422816960100646942) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 43435743043599) (lf 138553498501216) (lf 43435743043599) (lf 43435743043599)) (node (lf 17114718415) (lf 1022435875286089788) (lf 17114718415) (lf 17114718415))) (node (node (lf 3825475609) (lf 95666571755566) (lf 107764756545596) (lf 3825475609)) (node (lf 3691405347) (lf 126455380754476) (lf 3691405347) (lf 3691405347)) (node (lf 1108003719927611542) (lf 1117024657037197396) (lf 1108003719927611542) (lf 1108003719927611542)) (node (lf 17114800375) (lf 7969714092754625363980) (lf 17114800375) (lf 17114800375))) (node (node (lf 4228112399) (lf 8926216276) (lf 4228112399) (lf 4228112399)) (node (lf 103916399648923) (lf 102260219002934) (lf 103916399648923) (lf 103916399648923)) (node (lf 123709823844512) (lf 1130491476929937422) (lf 123709823844512) (lf 123709823844512)) (node (lf 3211529) (lf 990896381156114446) (lf 3211529) (lf 3211529)))) (node (node (node (lf 1646737) (lf 3211591) (lf 107762206408726) (lf 1646737)) (node (lf 12416524455) (lf 16643981340) (lf 12416524455) (lf 12416524455)) (node (lf 1646665) (lf 13690896460) (lf 1646665) (lf 1646665)) (node (lf 2056431) (lf 1022425978070679588) (lf 2056431) (lf 2056431))) (node (node (lf 1187981) (lf 3449251) (lf 96768029491236) (lf 1187981)) (node (lf 91277957943850287122169894) (lf 8265069173412979130398) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (node (lf 16175079631) (lf 139654889193596) (lf 16175079631) (lf 16175079631)) (node (lf 958515) (lf 1022435875957178438) (lf 958515) (lf 958515))) (node (node (lf 50029859676187) (lf 117656670355510) (lf 127556637229126) (lf 50029859676187)) (node (lf 16443187365) (lf 9371954890327439704108) (lf 16443187365) (lf 16443187365)) (node (lf 136903762043081) (lf 1080987063388209242) (lf 136903762043081) (lf 136903762043081)) (node (lf 136904835801273) (lf 990893082486964236) (lf 136904835801273) (lf 136904835801273))) (node (node (lf 855771350710796430) (lf 126452763508826) (lf 855771350710796430) (lf 855771350710796430)) (node (lf 139100906021037) (lf 1117004865827602486) (lf 139100906021037) (lf 139100906021037)) (node (lf 9003074085041039229124) (lf 1022408384810631188) (lf 9003074085041039229124) (lf 9003074085041039229124)) (node (lf 3227925) (lf 7969687075554907602964) (lf 3227925) (lf 3227925)))))) (node (node (node (node (node (lf 155655) (lf 3227927) (lf 6936696429023057936404) (lf 155655)) (node (lf 10625756950164884652056) (lf 1035953267547095140) (lf 10625756950164884652056) (lf 10625756950164884652056)) (node (lf 34638576148511) (lf 1035941170838618166) (lf 34638576148511) (lf 34638576148511)) (node (lf 1892455) (lf 124809334915092) (lf 1892455) (lf 1892455))) (node (node (lf 1138699) (lf 3375437) (lf 6493974574551758274586) (lf 1138699)) (node (lf 12416589993) (lf 113255738097692) (lf 12416589993) (lf 12416589993)) (node (lf 7047028805) (lf 126457528238156) (lf 7047028805) (lf 7047028805)) (node (lf 2056395) (lf 1022413883576811558) (lf 2056395) (lf 2056395))) (node (node (lf 1543675923) (lf 3375485) (lf 104464611000356) (lf 1543675923)) (node (lf 105015240155303) (lf 963857187447930910) (lf 105015240155303) (lf 105015240155303)) (node (lf 16175079629) (lf 963882476483821644) (lf 16175079629) (lf 16175079629)) (node (lf 811059) (lf 138003475005528) (lf 811059) (lf 811059))) (node (node (lf 50031738707979) (lf 136348368306230) (lf 50031738707979) (lf 50031738707979)) (node (lf 846777896962130068) (lf 963865983540707374) (lf 846777896962130068) (lf 846777896962130068)) (node (lf 1008925627905540248) (lf 1144039658134208602) (lf 1008925627905540248) (lf 1008925627905540248)) (node (lf 1121531562716496056) (lf 103363488743436) (lf 1121531562716496056) (lf 1121531562716496056)))) (node (node (node (lf 1335435) (lf 3195173) (lf 7231952420594004721684) (lf 1335435)) (node (lf 11476967587) (lf 927828389891653660) (lf 11476967587) (lf 11476967587)) (node (lf 1144019321196232862) (lf 138546787336246) (lf 1144019321196232862) (lf 1144019321196232862)) (node (lf 66527500755045) (lf 1130512368188047382) (lf 66527500755045) (lf 66527500755045))) (node (node (lf 42334217805837) (lf 3391835) (lf 990895282449776666) (lf 42334217805837)) (node (lf 12550758539) (lf 123151745499164) (lf 12550758539) (lf 12550758539)) (node (lf 5302214667) (lf 737364) (lf 5302214667) (lf 5302214667)) (node (lf 16980517101) (lf 16845684774) (lf 16980517101) (lf 16980517101))) (node (node (lf 10182728842672787832836) (lf 102263507337244) (lf 14765309990) (lf 10182728842672787832836)) (node (lf 8781505959783715618958) (lf 1144001175227154462) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 14430134419) (lf 8486466157483194499150) (lf 14430134419) (lf 14430134419)) (node (lf 1859763) (lf 78074720927756) (lf 1859763) (lf 1859763))) (node (node (lf 33537051025421) (lf 14362402902) (lf 33537051025421) (lf 33537051025421)) (node (lf 93696104730989123407855654) (lf 126455514972206) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 6510305367) (lf 9372026979807314968678) (lf 6510305367) (lf 6510305367)) (node (lf 1711436585663037500) (lf 6124994650483552600078) (lf 1711436585663037500) (lf 1711436585663037500)))) (node (node (node (lf 188423) (lf 3457327) (lf 1044956069761974292) (lf 188423)) (node (lf 1368103) (lf 11677319196) (lf 1368103) (lf 1368103)) (node (lf 55531042086981) (lf 131953878499386) (lf 55531042086981) (lf 55531042086981)) (node (lf 136904835899593) (lf 1130507970409906202) (lf 136904835899593) (lf 136904835899593))) (node (node (lf 81605370651179753903570950) (lf 3424615) (lf 7305703374689027883040) (lf 81605370651179753903570950)) (node (lf 103915728511141) (lf 95668115193886) (lf 103915728511141) (lf 103915728511141)) (node (lf 121509793849485) (lf 15033172058) (lf 121509793849485) (lf 121509793849485)) (node (lf 7449927727) (lf 1022420481854636088) (lf 7449927727) (lf 7449927727))) (node (node (lf 963853893275631750) (lf 1144001175697211422) (lf 14765391920) (lf 963853893275631750)) (node (lf 132503030849681) (lf 94563637575724) (lf 132503030849681) (lf 132503030849681)) (node (lf 119311441748119) (lf 1144031961552699476) (lf 119311441748119) (lf 119311441748119)) (node (lf 2023543) (lf 6493947545257412608012) (lf 2023543) (lf 2023543))) (node (node (lf 2214846479) (lf 17046741118) (lf 2214846479) (lf 2214846479)) (node (lf 33539064422427) (lf 963865983809404974) (lf 33539064422427) (lf 33539064422427)) (node (lf 8523538511) (lf 1022425976460066828) (lf 8523538511) (lf 8523538511)) (node (lf 3195139) (lf 90169483231246) (lf 3195139) (lf 3195139)))) (node (node (node (lf 1106053) (lf 3391803) (lf 91269531746326) (lf 1106053)) (node (lf 3288670247) (lf 1026922976333217820) (lf 3288670247) (lf 3288670247)) (node (lf 127007486189767) (lf 9371909862027747311674) (lf 127007486189767) (lf 127007486189767)) (node (lf 909355) (lf 1022435873407041568) (lf 909355) (lf 909355))) (node (node (lf 2214731791) (lf 3482023) (lf 107762877497376) (lf 2214731791)) (node (lf 1433647) (lf 10603937822) (lf 1433647) (lf 1433647)) (node (lf 13893165199) (lf 138553766936676) (lf 13893165199) (lf 13893165199)) (node (lf 1657386792662171752) (lf 16845865020) (lf 1657386792662171752) (lf 1657386792662171752))) (node (node (lf 12416393367) (lf 963865986829303854) (lf 127555966140476) (lf 12416393367)) (node (lf 12550824099) (lf 8412634126500250615852) (lf 12550824099) (lf 12550824099)) (node (lf 66526963769431) (lf 1080981565830021206) (lf 66526963769431) (lf 66526963769431)) (node (lf 16577781975) (lf 7231862344203410636812) (lf 16577781975) (lf 16577781975))) (node (node (lf 105014166282391) (lf 136347495596039) (lf 105014166282391) (lf 105014166282391)) (node (lf 9224227824150620029082) (lf 737334) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 1892579) (lf 1130507969604599822) (lf 1892579) (lf 1892579)) (node (lf 3195149) (lf 118756785979406) (lf 3195149) (lf 3195149))))) (node (node (node (node (lf 548875) (lf 3162395) (lf 8560009907512451268628) (lf 548875)) (node (lf 123705863954585) (lf 1144039658604183652) (lf 123705863954585) (lf 123705863954585)) (node (lf 69823216705567) (lf 131948912214070) (lf 69823216705567) (lf 69823216705567)) (node (lf 108203214782563297027211302) (lf 1022401787874983958) (lf 108203214782563297027211302) (lf 108203214782563297027211302))) (node (node (lf 9597722763) (lf 3375445) (lf 7969714100451206758426) (lf 9597722763)) (node (lf 1400875) (lf 1144027563506122780) (lf 1400875) (lf 1400875)) (node (lf 14564270279) (lf 139651667968076) (lf 14564270279) (lf 14564270279)) (node (lf 1941613) (lf 1022421580158320678) (lf 1941613) (lf 1941613))) (node (node (lf 10134659219) (lf 3473789) (lf 990888686185218086) (lf 10134659219)) (node (lf 131403519221903) (lf 8265105202209998159902) (lf 131403519221903) (lf 131403519221903)) (node (lf 16175079569) (lf 1080976068271882316) (lf 16175079569) (lf 16175079569)) (node (lf 2056437) (lf 16846094424) (lf 2056437) (lf 2056437))) (node (node (lf 102815008776331) (lf 12483354682) (lf 102815008776331) (lf 102815008776331)) (node (lf 1098981675118133396) (lf 1144009971319881774) (lf 1098981675118133396) (lf 1098981675118133396)) (node (lf 1117015867454455960) (lf 1144052852273938522) (lf 1117015867454455960) (lf 1117015867454455960)) (node (lf 1040507) (lf 104463000387596) (lf 1040507) (lf 1040507)))) (node (node (node (lf 1597603) (lf 3162407) (lf 990895282047123476) (lf 1597603)) (node (lf 8338730055520019054755) (lf 1008893184392282140) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 13356277955) (lf 1117024657037197366) (lf 13356277955) (lf 13356277955)) (node (lf 62129454227497) (lf 138003474464790) (lf 62129454227497) (lf 62129454227497))) (node (node (lf 81000834017453136398098436) (lf 3539291) (lf 990899680496353306) (lf 81000834017453136398098436)) (node (lf 24741897609229) (lf 139646433181724) (lf 24741897609229) (lf 24741897609229)) (node (lf 13893198019) (lf 16107044948) (lf 13893198019) (lf 13893198019)) (node (lf 15906676941) (lf 1130507971886301232) (lf 15906676941) (lf 15906676941))) (node (node (lf 83572884127876) (lf 1105948) (lf 990895283926171696) (lf 83572884127876)) (node (lf 62125695688745) (lf 9371954882630858309662) (lf 62125695688745) (lf 62125695688745)) (node (lf 48933972254741) (lf 9371909873022863589454) (lf 48933972254741) (lf 48933972254741)) (node (lf 8389599349) (lf 6936642381429482881036) (lf 8389599349) (lf 8389599349))) (node (node (lf 33537050976269) (lf 15033491552) (lf 33537050976269) (lf 33537050976269)) (node (lf 66524279136281) (lf 139649654702126) (lf 66524279136281) (lf 66524279136281)) (node (lf 6510272591) (lf 9372081032898448162936) (lf 6510272591) (lf 6510272591)) (node (lf 1139548161054703804) (lf 990874390923231246) (lf 1139548161054703804) (lf 1139548161054703804)))) (node (node (node (lf 1237127) (lf 3244337) (lf 7010456384819777716246) (lf 1237127)) (node (lf 88859811084653856798556166) (lf 1080959575597105180) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 125907840344261) (lf 8412634134196832010298) (lf 125907840344261) (lf 125907840344261)) (node (lf 9150666052579048063176) (lf 138003474497562) (lf 9150666052579048063176) (lf 9150666052579048063176))) (node (node (lf 96216999387275) (lf 3228009) (lf 990893083829141536) (lf 96216999387275)) (node (lf 130304812916909) (lf 927828389891850270) (lf 130304812916909) (lf 130304812916909)) (node (lf 15906611405) (lf 16643981402) (lf 15906611405) (lf 15906611405)) (node (lf 16175194343) (lf 1130512370469748792) (lf 16175194343) (lf 16175194343))) (node (node (lf 1677910037) (lf 11543814188) (lf 990896383974686776) (lf 1677910037)) (node (lf 1080961229026328744) (lf 112161729380396) (lf 1080961229026328744) (lf 1080961229026328744)) (node (lf 118211661586583) (lf 1117015860944044116) (lf 118211661586583) (lf 118211661586583)) (node (lf 8121147447) (lf 7969687071156861091852) (lf 8121147447) (lf 8121147447))) (node (node (lf 2080595991) (lf 112159112249420) (lf 2080595991) (lf 2080595991)) (node (lf 94905178124558541550665754) (lf 9298122879135705120814) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 1843297) (lf 1044959917515800588) (lf 1843297) (lf 1843297)) (node (lf 3416479) (lf 6936768483318561112078) (lf 3416479) (lf 3416479)))) (node (node (node (lf 1646727) (lf 3522875) (lf 990893083158052886) (lf 1646727)) (node (lf 3825541157) (lf 688156) (lf 3825541157) (lf 3825541157)) (node (lf 127008023044291) (lf 1116994970223067194) (lf 127008023044291) (lf 127008023044291)) (node (lf 109412288176133264657432618) (lf 15235022880) (lf 109412288176133264657432618) (lf 109412288176133264657432618))) (node (node (lf 3288604689) (lf 3473779) (lf 1044956070567280672) (lf 3288604689)) (node (lf 26941189316623) (lf 131951999451166) (lf 26941189316623) (lf 26941189316623)) (node (lf 1071970524325265550) (lf 138553901154406) (lf 1071970524325265550) (lf 1071970524325265550)) (node (lf 16175194289) (lf 1044959920871243838) (lf 16175194289) (lf 16175194289))) (node (node (lf 14563877013) (lf 102263507337270) (lf 14765506622) (lf 14563877013)) (node (lf 12416606357) (lf 8412643133699505373228) (lf 12416606357) (lf 12416606357)) (node (lf 66526426865689) (lf 8855446079352376918102) (lf 66526426865689) (lf 66526426865689)) (node (lf 13872496543863466164280) (lf 6936768482219049484300) (lf 13872496543863466164280) (lf 13872496543863466164280))) (node (node (lf 105014032031887) (lf 1026938369496236039) (lf 105014032031887) (lf 105014032031887)) (node (lf 1548349) (lf 16107044918) (lf 1548349) (lf 1548349)) (node (lf 57731139018789) (lf 1044959917650018318) (lf 57731139018789) (lf 57731139018789)) (node (lf 3211535) (lf 6789077440436839301140) (lf 3211535) (lf 3211535))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3375389) (lf 6494001592850987663380) (lf 77978150488493595035746308)) (node (lf 123156108132504) (lf 1144040758250029158) (lf 123156108132504) (lf 123156108132504)) (node (lf 69823216607263) (lf 117653784674358) (lf 69823216607263) (lf 69823216607263)) (node (lf 128108608413863) (lf 1022408384944848918) (lf 128108608413863) (lf 128108608413863))) (node (node (lf 10403045515) (lf 3408215) (lf 990882088310046746) (lf 10403045515)) (node (lf 11745468587) (lf 136347495596060) (lf 11745468587) (lf 11745468587)) (node (lf 15638012101) (lf 123159127523406) (lf 15638012101) (lf 15638012101)) (node (lf 7584194605) (lf 1130512369261789222) (lf 7584194605) (lf 7584194605))) (node (node (lf 10403111059) (lf 3383707) (lf 990895283255083046) (lf 10403111059)) (node (lf 105015105872015) (lf 9150548917749667250206) (lf 105015105872015) (lf 105015105872015)) (node (lf 1080987069697327248) (lf 963883575726997582) (lf 1080987069697327248) (lf 1080987069697327248)) (node (lf 2056439) (lf 2056412) (lf 2056439) (lf 2056439))) (node (node (lf 102265185853578) (lf 1026922978548154426) (lf 102265185853578) (lf 102265185853578)) (node (lf 34638441930791) (lf 9371783754641110941742) (lf 34638441930791) (lf 34638441930791)) (node (lf 12765696388194831515674) (lf 8855473106447699329120) (lf 12765696388194831515674) (lf 12765696388194831515674)) (node (lf 2089211) (lf 990910674673270796) (lf 2089211) (lf 2089211)))) (node (node (node (lf 172037) (lf 3309863) (lf 990896381558767636) (lf 172037)) (node (lf 10773348921001831055364) (lf 1116979577059786780) (lf 10773348921001831055364) (lf 10773348921001831055364)) (node (lf 14161600707) (lf 112162668904506) (lf 14161600707) (lf 14161600707)) (node (lf 132506789404901) (lf 1022405086678351898) (lf 132506789404901) (lf 132506789404901))) (node (node (lf 918813498284261508) (lf 3514795) (lf 127553684439066) (lf 918813498284261508)) (node (lf 90673421238059478307651596) (lf 1117018059967332380) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 1495237412451287052) (lf 14362034262) (lf 1495237412451287052) (lf 1495237412451287052)) (node (lf 15906480301) (lf 1022435874480783408) (lf 15906480301) (lf 15906480301))) (node (node (lf 84023517438318590189256710) (lf 837756401169678366) (lf 104465416306736) (lf 84023517438318590189256710)) (node (lf 11215841098488869093392) (lf 9150620975343705309214) (lf 11215841098488869093392) (lf 11215841098488869093392)) (node (lf 1761367) (lf 1135020364117262414) (lf 1761367) (lf 1761367)) (node (lf 8389566549) (lf 990873291277369356) (lf 8389566549) (lf 8389566549))) (node (node (lf 18144022454295) (lf 15436144742) (lf 18144022454295) (lf 18144022454295)) (node (lf 1405189058262794264) (lf 7896134300734210031662) (lf 1405189058262794264) (lf 1405189058262794264)) (node (lf 6510207007) (lf 1022401787203895308) (lf 6510207007) (lf 6510207007)) (node (lf 2089087) (lf 990876589946519566) (lf 2089087) (lf 2089087)))) (node (node (node (lf 204807) (lf 3424567) (lf 6789122477532624715798) (lf 204807)) (node (lf 127005338427555) (lf 117653515976732) (lf 127005338427555) (lf 127005338427555)) (node (lf 1026932878448541828) (lf 8412643141396086767674) (lf 1026932878448541828) (lf 1026932878448541828)) (node (lf 9150666052579047833768) (lf 1022408385615937568) (lf 9150666052579047833768) (lf 9150666052579047833768))) (node (node (lf 113811198828687) (lf 3457387) (lf 8560136014899087638560) (lf 113811198828687)) (node (lf 130303739076749) (lf 102265185058846) (lf 130303739076749) (lf 130303739076749)) (node (lf 130306960629901) (lf 126458870415456) (lf 130306960629901) (lf 130306960629901)) (node (lf 17114718439) (lf 16845832248) (lf 17114718439) (lf 17114718439))) (node (node (lf 2214797333) (lf 94566926204972) (lf 14765457464) (lf 2214797333)) (node (lf 1080961228892078224) (lf 11543461932) (lf 1080961228892078224) (lf 1080961228892078224)) (node (lf 1108004270019068054) (lf 1144039658134208596) (lf 1108004270019068054) (lf 1108004270019068054)) (node (lf 7986798679) (lf 6493974566855176880140) (lf 7986798679) (lf 7986798679))) (node (node (lf 34636696838159) (lf 1117005965339246599) (lf 34636696838159) (lf 34636696838159)) (node (lf 105016045559987) (lf 9298276001523035996206) (lf 105016045559987) (lf 105016045559987)) (node (lf 123709890961569) (lf 1130485979371716622) (lf 123709890961569) (lf 123709890961569)) (node (lf 3547567) (lf 101164599672846) (lf 3547567) (lf 3547567)))) (node (node (node (lf 1646725) (lf 3227973) (lf 990896381692985366) (lf 1646725)) (node (lf 7046897705) (lf 15301640220) (lf 7046897705) (lf 7046897705)) (node (lf 8486466154191170060422) (lf 9372026955618059157562) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 1941707) (lf 1022418281489170468) (lf 1941707) (lf 1941707))) (node (node (lf 1187983) (lf 3375481) (lf 990883188492779556) (lf 1187983)) (node (lf 61026184060943) (lf 9371864810638310735902) (lf 61026184060943) (lf 61026184060943)) (node (lf 13893214353) (lf 139654083887216) (lf 13893214353) (lf 13893214353)) (node (lf 1085498367919587504) (lf 124809335308356) (lf 1085498367919587504) (lf 1085498367919587504))) (node (node (lf 7969822190145161576596) (lf 113258623778870) (lf 127556503011396) (lf 7969822190145161576596)) (node (lf 12685090981) (lf 9298122878036193493036) (lf 12685090981) (lf 12685090981)) (node (lf 123709622509769) (lf 9298194958719975735382) (lf 123709622509769) (lf 123709622509769)) (node (lf 136905775325369) (lf 7969786150348663422988) (lf 136905775325369) (lf 136905775325369))) (node (node (lf 855771900802187414) (lf 1080981567373705302) (lf 855771900802187414) (lf 855771900802187414)) (node (lf 68723570745373) (lf 963882476215304246) (lf 68723570745373) (lf 68723570745373)) (node (lf 130307766132933) (lf 16845488142) (lf 130307766132933) (lf 130307766132933)) (node (lf 3326223) (lf 6936669407425293664276) (lf 3326223) (lf 3326223))))) (node (node (node (node (lf 1597573) (lf 3211553) (lf 6936768486617095995412) (lf 1597573)) (node (lf 1335331) (lf 774706000279355420) (lf 1335331) (lf 1335331)) (node (lf 140200551768223) (lf 1135024762163740726) (lf 140200551768223) (lf 140200551768223)) (node (lf 9076843046387410583718) (lf 1022418280549646358) (lf 9076843046387410583718) (lf 9076843046387410583718))) (node (node (lf 13624369291) (lf 3227993) (lf 990888685379911706) (lf 13624369291)) (node (lf 11745452195) (lf 1035945568885194780) (lf 11745452195) (lf 11745452195)) (node (lf 1663051) (lf 136353267253326) (lf 1663051) (lf 1663051)) (node (lf 8389501005) (lf 1044959919260631078) (lf 8389501005) (lf 8389501005))) (node (node (lf 14161240211) (lf 3506559) (lf 990896382766727206) (lf 14161240211)) (node (lf 7010555477762724118670) (lf 1035914782559649822) (lf 7010555477762724118670) (lf 7010555477762724118670)) (node (lf 5839167571) (lf 1144027563506171982) (lf 5839167571) (lf 5839167571)) (node (lf 2056419) (lf 6124958620587021942796) (lf 2056419) (lf 2056419))) (node (node (lf 18143888236557) (lf 13825515598) (lf 18143888236557) (lf 18143888236557)) (node (lf 34638307680279) (lf 117659421818926) (lf 34638307680279) (lf 34638307680279)) (node (lf 16913268957) (lf 9371981942711529554020) (lf 16913268957) (lf 16913268957)) (node (lf 14020088513050675347516) (lf 6493920524759159963662) (lf 14020088513050675347516) (lf 14020088513050675347516)))) (node (node (node (lf 1220741) (lf 3457325) (lf 107762072190996) (lf 1220741)) (node (lf 11611218085) (lf 927836086473162780) (lf 11611218085) (lf 11611218085)) (node (lf 46734412128323) (lf 12482986042) (lf 46734412128323) (lf 46734412128323)) (node (lf 136904835915977) (lf 1022413882771505178) (lf 136904835915977) (lf 136904835915977))) (node (node (lf 1171471) (lf 3457381) (lf 91270202834976) (lf 1171471)) (node (lf 97318390292621) (lf 1144050653250650140) (lf 97318390292621) (lf 97318390292621)) (node (lf 13758980293) (lf 131955757547606) (lf 13758980293) (lf 13758980293)) (node (lf 7584211023) (lf 11811971120) (lf 7584211023) (lf 7584211023))) (node (node (lf 118208171548823) (lf 10604306462) (lf 8560181059691454447664) (lf 118208171548823)) (node (lf 97318524526761) (lf 95669054717996) (lf 97318524526761) (lf 97318524526761)) (node (lf 48934106488855) (lf 9371954909019137376334) (lf 48934106488855) (lf 48934106488855)) (node (lf 2040053) (lf 6124994649384040972300) (lf 2040053) (lf 2040053))) (node (node (lf 18144022421519) (lf 16643981319) (lf 18144022421519) (lf 18144022421519)) (node (lf 1531963) (lf 9371873826633658515502) (lf 1531963) (lf 1531963)) (node (lf 6107619359) (lf 1022413881831981068) (lf 6107619359) (lf 6107619359)) (node (lf 1148555360443678910) (lf 7969714093854136991758) (lf 1148555360443678910) (lf 1148555360443678910)))) (node (node (node (lf 335889) (lf 3227961) (lf 8560009908611962896406) (lf 335889)) (node (lf 1035923583082487942) (lf 927843783054671900) (lf 1035923583082487942) (lf 1035923583082487942)) (node (lf 98530627489893313900199942) (lf 963872580879171642) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 893003) (lf 1022421579755667488) (lf 893003) (lf 893003))) (node (node (lf 7600842271574581174406) (lf 3375473) (lf 8560145022098342395936) (lf 7600842271574581174406)) (node (lf 8707655931444491223180) (lf 112160789856286) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 5302181903) (lf 139653010145376) (lf 5302181903) (lf 5302181903)) (node (lf 17114718383) (lf 124809335242812) (lf 17114718383) (lf 17114718383))) (node (node (lf 5972959257) (lf 837765197128482862) (lf 108864268189756) (lf 5972959257)) (node (lf 11289668611578869858322) (lf 131952938975276) (lf 11289668611578869858322) (lf 11289668611578869858322)) (node (lf 1777753) (lf 1135043453861691476) (lf 1777753) (lf 1777753)) (node (lf 16712130791) (lf 990879888347234316) (lf 16712130791) (lf 16712130791))) (node (node (lf 88521357615255) (lf 125353251864660) (lf 88521357615255) (lf 88521357615255)) (node (lf 103916399583387) (lf 13690830902) (lf 103916399583387) (lf 103916399583387)) (node (lf 827491) (lf 1130494775464869902) (lf 827491) (lf 827491)) (node (lf 3227913) (lf 104463134605326) (lf 3227913) (lf 3227913)))) (node (node (node (lf 1384601) (lf 3227975) (lf 108861718052886) (lf 1384601)) (node (lf 15637749927) (lf 16912449564) (lf 15637749927) (lf 15637749927)) (node (lf 4899528773) (lf 117661435084876) (lf 4899528773) (lf 4899528773)) (node (lf 1958091) (lf 124809335046180) (lf 1958091) (lf 1958091))) (node (node (lf 11879587985) (lf 3473785) (lf 990893084097576996) (lf 11879587985)) (node (lf 91277957943850287122137102) (lf 8486430102297896402974) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (node (lf 15101190289) (lf 927853679464792140) (lf 15101190289) (lf 15101190289)) (node (lf 974947) (lf 124809335324742) (lf 974947) (lf 974947))) (node (node (lf 50029725442067) (lf 8926216246) (lf 14765719640) (lf 50029725442067)) (node (lf 16443187349) (lf 8855464070661142249516) (lf 16443187349) (lf 16443187349)) (node (lf 136903762043033) (lf 1135030259721961562) (lf 136903762043033) (lf 136903762043033)) (node (lf 1121531563521933528) (lf 101164465455116) (lf 1121531563521933528) (lf 1121531563521933528))) (node (node (lf 1318945) (lf 136348368306266) (lf 1318945) (lf 1318945)) (node (lf 16980091053) (lf 1144026463994478646) (lf 16980091053) (lf 16980091053)) (node (lf 9003074085041039229092) (lf 1022413882368851988) (lf 9003074085041039229092) (lf 9003074085041039229092)) (node (lf 3277077) (lf 990876590349172756) (lf 3277077) (lf 3277077)))))) (node (node (node (node (node (lf 548871) (lf 3277079) (lf 7010483405318030360596) (lf 548871)) (node (lf 10625756950164884652048) (lf 1035953267681312868) (lf 10625756950164884652048) (lf 10625756950164884652048)) (node (lf 69823216705591) (lf 1135020364117164086) (lf 69823216705591) (lf 69823216705591)) (node (lf 57731273252903) (lf 138003474448404) (lf 57731273252903) (lf 57731273252903))) (node (node (lf 1006739467) (lf 3440973) (lf 6936696432321592819738) (lf 1006739467)) (node (lf 15637815465) (lf 1035941170838618140) (lf 15637815465) (lf 15637815465)) (node (lf 7047159881) (lf 131955086458956) (lf 7047159881) (lf 7047159881)) (node (lf 2056363) (lf 1022418281623388198) (lf 2056363) (lf 2056363))) (node (node (lf 1812111379) (lf 3391869) (lf 118758262374436) (lf 1812111379)) (node (lf 97318524477583) (lf 86867459080222) (lf 97318524477583) (lf 97318524477583)) (node (lf 15101173905) (lf 8486466156383682871372) (lf 15101173905) (lf 15101173905)) (node (lf 679987) (lf 1044959922616074328) (lf 679987) (lf 679987))) (node (node (lf 85232590831888008332066826) (lf 139646903238710) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 1098981675520901284) (lf 1035923578652377134) (lf 1098981675520901284) (lf 1098981675520901284)) (node (lf 1117015867454570648) (lf 1144046255204073562) (lf 1117015867454570648) (lf 1117015867454570648)) (node (lf 1121530463204868280) (lf 7231979437793722482700) (lf 1121530463204868280) (lf 1121530463204868280)))) (node (node (node (lf 1597579) (lf 3227941) (lf 990893083023835156) (lf 1597579)) (node (lf 11476983971) (lf 86867055984668) (lf 11476983971) (lf 11476983971)) (node (lf 139650795946142) (lf 1117015860944044086) (lf 139650795946142) (lf 139650795946142)) (node (lf 66528037642343) (lf 972859989528608790) (lf 66528037642343) (lf 66528037642343))) (node (node (lf 80999653353768227677749252) (lf 3440987) (lf 103364428267546) (lf 80999653353768227677749252)) (node (lf 6862972516324592599178) (lf 125351037190172) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 13893214411) (lf 15033172052) (lf 13893214411) (lf 13893214411)) (node (lf 16175177933) (lf 1022418282294476848) (lf 16175177933) (lf 16175177933))) (node (node (lf 83418980732527781374738436) (lf 229381) (lf 127554489745446) (lf 83418980732527781374738436)) (node (lf 8781505959233624260750) (lf 8412724190796216795166) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 117661905731730) (lf 8855401038958056620110) (lf 117661905731730) (lf 117661905731730)) (node (lf 1728691) (lf 5682263784414951669772) (lf 1728691) (lf 1728691))) (node (node (lf 18143888187405) (lf 1089626) (lf 18143888187405) (lf 18143888187405)) (node (lf 93696104730988573316399126) (lf 131953073193006) (lf 93696104730988573316399126) (lf 93696104730988573316399126)) (node (lf 6510305359) (lf 9298276032309361573990) (lf 6510305359) (lf 6510305359)) (node (lf 139104664395965) (lf 6936651389728249266190) (lf 139104664395965) (lf 139104664395965)))) (node (node (node (lf 319495) (lf 3522863) (lf 14765162516) (lf 319495)) (node (lf 56628003282983) (lf 963865983540641820) (lf 56628003282983) (lf 56628003282983)) (node (lf 97926090784102505085681668) (lf 136351925076026) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 136904835899561) (lf 1022425977399590938) (lf 136904835899561) (lf 136904835899561))) (node (node (lf 81605370723237347941498886) (lf 3457383) (lf 990888685782564896) (lf 81605370723237347941498886)) (node (lf 97318390243469) (lf 8486285987109820284958) (lf 97318390243469) (lf 97318390243469)) (node (lf 14832738501) (lf 15301640282) (lf 14832738501) (lf 14832738501)) (node (lf 8523735119) (lf 1022421581366280248) (lf 8523735119) (lf 8523735119))) (node (node (lf 963857191877664902) (lf 1144001175831429150) (lf 127555160834096) (lf 963857191877664902)) (node (lf 132503030833321) (lf 963864884029079596) (lf 132503030833321) (lf 132503030833321)) (node (lf 135804250415303) (lf 136347495645268) (lf 135804250415303) (lf 135804250415303)) (node (lf 8523817079) (lf 6936669403027247153164) (lf 8523817079) (lf 8523817079))) (node (node (lf 4228128799) (lf 17046757502) (lf 4228128799) (lf 4228128799)) (node (lf 34638576115739) (lf 8486466139891008454702) (lf 34638576115739) (lf 34638576115739)) (node (lf 5839118367) (lf 120955675107340) (lf 5839118367) (lf 5839118367)) (node (lf 3227907) (lf 6936723447322287325198) (lf 3227907) (lf 3227907)))) (node (node (node (lf 1187975) (lf 3440955) (lf 990888685111476246) (lf 1187975)) (node (lf 3825541159) (lf 1144016568389681180) (lf 3825541159) (lf 3825541159)) (node (lf 127008023060679) (lf 1008908577555562554) (lf 127008023060679) (lf 127008023060679)) (node (lf 811083) (lf 124809335013408) (lf 811083) (lf 811083))) (node (node (lf 3288473615) (lf 3359091) (lf 8560181050895361425440) (lf 3288473615)) (node (lf 26941189349415) (lf 123155906297886) (lf 26941189349415) (lf 26941189349415)) (node (lf 16040714383) (lf 139653278580836) (lf 16040714383) (lf 16040714383)) (node (lf 13577312605488510992432) (lf 120959030550590) (lf 13577312605488510992432) (lf 13577312605488510992432))) (node (node (lf 14563877015) (lf 1080959577141149742) (lf 108864402407486) (lf 14563877015)) (node (lf 12550824083) (lf 9150503889449974857772) (lf 12550824083) (lf 12550824083)) (node (lf 53332287332425) (lf 1117010363385856086) (lf 53332287332425) (lf 53332287332425)) (node (lf 2039929) (lf 6494001588452941152268) (lf 2039929) (lf 2039929))) (node (node (lf 105014166282383) (lf 139646903238740) (lf 105014166282383) (lf 105014166282383)) (node (lf 9224227824150619963546) (lf 15033172022) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 1859779) (lf 1130512367651176462) (lf 1859779) (lf 1859779)) (node (lf 3244301) (lf 14765113358) (lf 3244301) (lf 3244301))))) (node (node (node (node (lf 286739) (lf 3195163) (lf 87970862596116) (lf 286739)) (node (lf 123705863954577) (lf 1144039658738401380) (lf 123705863954577) (lf 123705863954577)) (node (lf 34638307647519) (lf 136347495596086) (lf 34638307647519) (lf 34638307647519)) (node (lf 131407277777095) (lf 1130488178931875862) (lf 131407277777095) (lf 131407277777095))) (node (node (lf 10403029131) (lf 3424597) (lf 990879889286758426) (lf 10403029131)) (node (lf 3154485291) (lf 117653516222492) (lf 3154485291) (lf 3154485291)) (node (lf 15638012103) (lf 13825114190) (lf 15638012103) (lf 15638012103)) (node (lf 7584194661) (lf 1130507971215212582) (lf 7584194661) (lf 7584194661))) (node (node (lf 10403094675) (lf 3506557) (lf 96768163708966) (lf 10403094675)) (node (lf 105015105904807) (lf 8412679154799943008286) (lf 105015105904807) (lf 105015105904807)) (node (lf 1080987069697327304) (lf 9371954907919625748556) (lf 1080987069697327304) (lf 1080987069697327304)) (node (lf 2007267) (lf 127558584336488) (lf 2007267) (lf 2007267))) (node (node (lf 837756402512576650) (lf 918836587491065914) (lf 837756402512576650) (lf 837756402512576650)) (node (lf 1098981675520786580) (lf 102266258800686) (lf 1098981675520786580) (lf 1098981675520786580)) (node (lf 6107586635) (lf 8486529217773582450784) (lf 6107586635) (lf 6107586635)) (node (lf 1007707) (lf 990899679556829196) (lf 1007707) (lf 1007707)))) (node (node (node (lf 7158066364012550996100) (lf 3211559) (lf 8560136008302017871892) (lf 7158066364012550996100)) (node (lf 1351717) (lf 1026907583170199580) (lf 1351717) (lf 1351717)) (node (lf 13624713411) (lf 1144046255204073526) (lf 13624713411) (lf 13624713411)) (node (lf 66527500738633) (lf 1044959918186889238) (lf 66527500738633) (lf 66527500738633))) (node (node (lf 112711552835723) (lf 3318163) (lf 990910675612794906) (lf 112711552835723)) (node (lf 26941055082509) (lf 1144037459110920220) (lf 26941055082509) (lf 26941055082509)) (node (lf 13893197963) (lf 16643981396) (lf 13893197963) (lf 13893197963)) (node (lf 15906676909) (lf 1022424879364341808) (lf 15906676909) (lf 15906676909))) (node (node (lf 1237015) (lf 117656804573212) (lf 103365904662576) (lf 1237015)) (node (lf 62125695688721) (lf 8486529181489698734110) (lf 62125695688721) (lf 62125695688721)) (node (lf 12544308436063486623812) (lf 1008919572671840334) (lf 12544308436063486623812) (lf 12544308436063486623812)) (node (lf 8121131109) (lf 7010429357724455305228) (lf 8121131109) (lf 8121131109))) (node (node (lf 10478020865789331144716) (lf 15301910628) (lf 10478020865789331144716) (lf 10478020865789331144716)) (node (lf 1405154423445192728) (lf 9298077843139431333934) (lf 1405154423445192728) (lf 1405154423445192728)) (node (lf 8523620439) (lf 1022395190134030348) (lf 8523620439) (lf 8523620439)) (node (lf 1139548161054572732) (lf 82472901722126) (lf 1139548161054572732) (lf 1139548161054572732)))) (node (node (node (lf 1368199) (lf 3260721) (lf 990876590483390486) (lf 1368199)) (node (lf 88859811120682653817520134) (lf 1135002771930857500) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 918844288368394372) (lf 9298077849736501100602) (lf 918844288368394372) (lf 918844288368394372)) (node (lf 9150666052579048063144) (lf 15234973722) (lf 9150666052579048063144) (lf 9150666052579048063144))) (node (node (lf 96217938927759) (lf 3359083) (lf 101165807632416) (lf 96217938927759)) (node (lf 130304007577741) (lf 963857187447685150) (lf 130304007577741) (lf 130304007577741)) (node (lf 14832738445) (lf 16912449626) (lf 14832738445) (lf 14832738445)) (node (lf 17114734831) (lf 138003474743352) (lf 17114734831) (lf 17114734831))) (node (node (lf 2214797335) (lf 11543830572) (lf 104465953177656) (lf 2214797335)) (node (lf 8855234388183685070992) (lf 113261241024556) (lf 8855234388183685070992) (lf 8855234388183685070992)) (node (lf 135804116066455) (lf 1144037459110920276) (lf 135804116066455) (lf 135804116066455)) (node (lf 8523800679) (lf 990876589812301836) (lf 8523800679) (lf 8523800679))) (node (node (lf 34636696870927) (lf 1008918475643289676) (lf 34636696870927) (lf 34636696870927)) (node (lf 94905178124558541550600218) (lf 1144009971320176686) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 6510288929) (lf 15234859020) (lf 6510288929) (lf 6510288929)) (node (lf 3449251) (lf 990888684574605326) (lf 3449251) (lf 3449251)))) (node (node (node (lf 1187973) (lf 3350935) (lf 101165136543766) (lf 1187973)) (node (lf 7046766629) (lf 14362001436) (lf 7046766629) (lf 7046766629)) (node (lf 127008023109831) (lf 1135009369000984634) (lf 127008023109831) (lf 127008023109831)) (node (lf 1958125) (lf 16845635616) (lf 1958125) (lf 1958125))) (node (node (lf 9731956877) (lf 3506547) (lf 14765260832) (lf 9731956877)) (node (lf 61026184060967) (lf 136350046027806) (lf 61026184060967) (lf 61026184060967)) (node (lf 13893214409) (lf 139653412798566) (lf 13893214409) (lf 13893214409)) (node (lf 16175177961) (lf 12751495230) (lf 16175177961) (lf 16175177961))) (node (node (lf 12416458905) (lf 1089590) (lf 127556100358206) (lf 12416458905)) (node (lf 12685041829) (lf 9298086849239174463532) (lf 12685041829) (lf 12685041829)) (node (lf 66526963769417) (lf 9150593984532266614870) (lf 66526963769417) (lf 66526963769417)) (node (lf 13872496543863466033208) (lf 7010555458514021908492) (lf 13872496543863466033208) (lf 13872496543863466033208))) (node (node (lf 105014031999119) (lf 1026938371845161046) (lf 105014031999119) (lf 105014031999119)) (node (lf 33539064438813) (lf 16643981366) (lf 33539064438813) (lf 33539064438813)) (node (lf 107598678076773038304280644) (lf 9530269710) (lf 107598678076773038304280644) (lf 107598678076773038304280644)) (node (lf 3244303) (lf 82473304375316) (lf 3244303) (lf 3244303))))) (node (node (node (node (lf 1138821) (lf 3440925) (lf 990883187419037716) (lf 1138821)) (node (lf 123156108132496) (lf 1144050653720461432) (lf 123156108132496) (lf 123156108132496)) (node (lf 105015911243935) (lf 1035945568885194806) (lf 105015911243935) (lf 105015911243935)) (node (lf 135805189808295) (lf 1130494776001740822) (lf 135805189808295) (lf 135805189808295))) (node (node (lf 11476787339) (lf 3424599) (lf 90170288537626) (lf 11476787339)) (node (lf 11611234467) (lf 139646433132572) (lf 11611234467) (lf 11611234467)) (node (lf 1777865) (lf 125358150811726) (lf 1777865) (lf 1777865)) (node (lf 8389501029) (lf 1022435873809694758) (lf 8389501029) (lf 8389501029))) (node (node (lf 12013723795) (lf 3408255) (lf 103365233573926) (lf 12013723795)) (node (lf 131404458746023) (lf 9371909846634584522782) (lf 131404458746023) (lf 131404458746023)) (node (lf 1080987069697294480) (lf 113255738146894) (lf 1080987069697294480) (lf 1080987069697294480)) (node (lf 2023651) (lf 15571116136) (lf 2023651) (lf 2023651))) (node (node (lf 102264984453258) (lf 1080966174076698682) (lf 102264984453258) (lf 102264984453258)) (node (lf 34638441930775) (lf 112161863598126) (lf 34638441930775) (lf 34638441930775)) (node (lf 139103322218701) (lf 9150621011627589025888) (lf 139103322218701) (lf 139103322218701)) (node (lf 2056379) (lf 118756651761676) (lf 2056379) (lf 2056379)))) (node (node (node (lf 303109) (lf 3326247) (lf 8560145015501272629268) (lf 303109)) (node (lf 10773348923201055662084) (lf 1134993975837704220) (lf 10773348923201055662084) (lf 10773348923201055662084)) (node (lf 14161633475) (lf 113262180548666) (lf 14161633475) (lf 14161633475)) (node (lf 136904835916005) (lf 1130491477735243802) (lf 136904835916005) (lf 136904835916005))) (node (node (lf 7527046280383705464964) (lf 3375461) (lf 7010501426313609642016) (lf 7527046280383705464964)) (node (lf 90673421238057828838834188) (lf 1080990361923141660) (lf 90673421238057828838834188) (lf 90673421238057828838834188)) (node (lf 1495254455082893324) (lf 123159664394326) (lf 1495254455082893324) (lf 1495254455082893324)) (node (lf 1957999) (lf 124809335144496) (lf 1957999) (lf 1957999))) (node (node (lf 84023517546404981246148614) (lf 10603446277) (lf 7305793455477668479024) (lf 84023517546404981246148614)) (node (lf 91882494582086001678942224) (lf 9371981904228622581790) (lf 91882494582086001678942224) (lf 91882494582086001678942224)) (node (lf 48934106587207) (lf 1144027563506221134) (lf 48934106587207) (lf 48934106587207)) (node (lf 7852564565) (lf 8559955859918876213260) (lf 7852564565) (lf 7852564565))) (node (node (lf 18144022454287) (lf 16107217008) (lf 18144022454287) (lf 18144022454287)) (node (lf 16711622825) (lf 8265069182209072152622) (lf 16711622825) (lf 16711622825)) (node (lf 8523620383) (lf 1022405085738827788) (lf 8523620383) (lf 8523620383)) (node (lf 14093884496544902529086) (lf 84671925010446) (lf 14093884496544902529086) (lf 14093884496544902529086)))) (node (node (node (lf 335879) (lf 3473719) (lf 7010483406417541988374) (lf 335879)) (node (lf 783718705347707014) (lf 6040240156) (lf 783718705347707014) (lf 783718705347707014)) (node (lf 1026932878649892996) (lf 9150512904345811009594) (lf 1026932878649892996) (lf 1026932878649892996)) (node (lf 9150666052578913616040) (lf 1022413883174158368) (lf 9150666052578913616040) (lf 9150666052578913616040))) (node (node (lf 6420178585566483398790) (lf 3506539) (lf 103364830920736) (lf 6420178585566483398790)) (node (lf 130304812884109) (lf 837756398149779486) (lf 130304812884109) (lf 130304812884109)) (node (lf 8707854107422429315212) (lf 131956428636256) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 16040911055) (lf 1022421581634715708) (lf 16040911055) (lf 16040911055))) (node (node (lf 3825410069) (lf 1026915281966759980) (lf 990896384243122236) (lf 3825410069)) (node (lf 1466419) (lf 123156845821996) (lf 1466419) (lf 1466419)) (node (lf 9076770979996205891734) (lf 1117019159478976596) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 7986798647) (lf 6936696424625011425292) (lf 7986798647) (lf 7986798647))) (node (node (lf 2080563215) (lf 1135020364721520718) (lf 2080563215) (lf 2080563215)) (node (lf 105016045559979) (lf 9372080992216517935150) (lf 105016045559979) (lf 105016045559979)) (node (lf 15101304993) (lf 1130488178395004942) (lf 15101304993) (lf 15101304993)) (node (lf 3383707) (lf 990895281644470286) (lf 3383707) (lf 3383707)))) (node (node (node (lf 1253521) (lf 3260741) (lf 104463671476246) (lf 1253521)) (node (lf 11342766245) (lf 15435874332) (lf 11342766245) (lf 11342766245)) (node (lf 8486466157489772093574) (lf 9372080998813587701818) (lf 8486466157489772093574) (lf 8486466157489772093574)) (node (lf 1941675) (lf 1022420480512458788) (lf 1941675) (lf 1941675))) (node (node (lf 10805715085) (lf 3408249) (lf 7010555471708161441828) (lf 10805715085)) (node (lf 34637770711055) (lf 7896134291938117009438) (lf 34637770711055) (lf 34637770711055)) (node (lf 15101190345) (lf 138555109113976) (lf 15101190345) (lf 15101190345)) (node (lf 974965) (lf 15235317828) (lf 974965) (lf 974965))) (node (node (lf 1269787) (lf 8926167094) (lf 118760544075846) (lf 1269787)) (node (lf 12685090965) (lf 1026915279752085548) (lf 12685090965) (lf 12685090965)) (node (lf 136904298930391) (lf 9372026971011221946454) (lf 136904298930391) (lf 136904298930391)) (node (lf 136905641238745) (lf 990888684440387596) (lf 136905641238745) (lf 136905641238745))) (node (node (lf 855771900802187406) (lf 1117010364392734806) (lf 855771900802187406) (lf 855771900802187406)) (node (lf 12685107373) (lf 112156226453558) (lf 12685107373) (lf 12685107373)) (node (lf 128108474179749) (lf 1022401787740766228) (lf 128108474179749) (lf 128108474179749)) (node (lf 3178773) (lf 7010456383720266088468) (lf 3178773) (lf 3178773))))) (node (node (node (node (lf 1138823) (lf 3244321) (lf 7010555462912068419604) (lf 1138823)) (node (lf 2617548835) (lf 86865042718748) (lf 2617548835) (lf 2617548835)) (node (lf 105015844126878) (lf 126450683035702) (lf 105015844126878) (lf 105015844126878)) (node (lf 9076870067985174806694) (lf 1022420479572934678) (lf 9076870067985174806694) (lf 9076870067985174806694))) (node (node (lf 7453250302387237781643) (lf 3277145) (lf 96767358402586) (lf 7453250302387237781643)) (node (lf 12550791339) (lf 1117010363385823260) (lf 12550791339) (lf 12550791339)) (node (lf 5302231115) (lf 138552290541646) (lf 5302231115) (lf 5302231115)) (node (lf 8389500973) (lf 11140882470) (lf 8389500973) (lf 8389500973))) (node (node (lf 7748434236364146507923) (lf 3539327) (lf 104464745218086) (lf 7748434236364146507923)) (node (lf 8781505959783715651750) (lf 1080950779504443422) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 6107603027) (lf 963883575995449422) (lf 6107603027) (lf 6107603027)) (node (lf 2056403) (lf 6493893502061884063756) (lf 2056403) (lf 2056403))) (node (node (lf 33537319477275) (lf 1089620) (lf 33537319477275) (lf 33537319477275)) (node (lf 30239992635415) (lf 11677679662) (lf 30239992635415) (lf 30239992635415)) (node (lf 138553499295948) (lf 9372026978707803340900) (lf 138553499295948) (lf 138553499295948)) (node (lf 1711436586065756220) (lf 990873291411587086) (lf 1711436586065756220) (lf 1711436586065756220)))) (node (node (node (lf 1351813) (lf 3359023) (lf 108861583835156) (lf 1351813)) (node (lf 15369314469) (lf 94563637493788) (lf 15369314469) (lf 15369314469)) (node (lf 46734412161093) (lf 123157785346106) (lf 46734412161093) (lf 46734412161093)) (node (lf 136904835915945) (lf 1022418280818081818) (lf 136904835915945) (lf 136904835915945))) (node (node (lf 43433863553039) (lf 3506533) (lf 6936768493214165762080) (lf 43433863553039)) (node (lf 103915460059301) (lf 94568603549726) (lf 103915460059301) (lf 103915460059301)) (node (lf 14832738507) (lf 136353804124246) (lf 14832738507) (lf 14832738507)) (node (lf 7584210991) (lf 15235153968) (lf 7584210991) (lf 7584210991))) (node (node (lf 118208171532435) (lf 963857190736281630) (lf 108863462883376) (lf 118208171532435)) (node (lf 97318524526737) (lf 7895990184446622285868) (lf 97318524526737) (lf 97318524526737)) (node (lf 5839052823) (lf 117653784674388) (lf 5839052823) (lf 5839052823)) (node (lf 16980549861) (lf 990874390789013516) (lf 16980549861) (lf 16980549861))) (node (node (lf 34636831121431) (lf 16644104312) (lf 34636831121431) (lf 34636831121431)) (node (lf 34638710399027) (lf 963865983540953134) (lf 34638710399027) (lf 34638710399027)) (node (lf 8523571279) (lf 1022418279878557708) (lf 8523571279) (lf 8523571279)) (node (lf 140204511772862) (lf 990879888481452046) (lf 140204511772862) (lf 140204511772862)))) (node (node (node (lf 598033) (lf 3277113) (lf 87970996813846) (lf 598033)) (node (lf 1035923583015338118) (lf 963872580610506780) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 98531217785703672605851654) (lf 8265105217603160948794) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 892971) (lf 1130507970812559392) (lf 892971) (lf 892971))) (node (node (lf 7600842271574514024582) (lf 3408241) (lf 104464342564896) (lf 7600842271574514024582)) (node (lf 8707709976289488486540) (lf 113260301500446) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 13893198023) (lf 126459138850916) (lf 13893198023) (lf 13893198023)) (node (lf 16040714415) (lf 138003474776124) (lf 16040714415) (lf 16040714415))) (node (node (lf 5973155865) (lf 11678031918) (lf 118759872987196) (lf 5973155865)) (node (lf 1532083) (lf 136350985551916) (lf 1532083) (lf 1532083)) (node (lf 53332287348821) (lf 1144050653250650196) (lf 53332287348821) (lf 53332287348821)) (node (lf 16712130775) (lf 8560009903114404757516) (lf 16712130775) (lf 16712130775))) (node (node (lf 88521357615247) (lf 125351037140999) (lf 88521357615247) (lf 88521357615247)) (node (lf 105015911276715) (lf 13825065014) (lf 105015911276715) (lf 105015911276715)) (node (lf 843875) (lf 1022413881966198798) (lf 843875) (lf 843875)) (node (lf 3260681) (lf 107761669537806) (lf 3260681) (lf 3260681)))) (node (node (node (lf 1646745) (lf 3260743) (lf 1044956069896192022) (lf 1646745)) (node (lf 11879653541) (lf 17046683676) (lf 11879653541) (lf 11879653541)) (node (lf 5973286983) (lf 13690945612) (lf 5973286983) (lf 5973286983)) (node (lf 1958059) (lf 138003474579492) (lf 1958059) (lf 1958059))) (node (node (lf 1319057) (lf 3506553) (lf 990895283120865316) (lf 1319057)) (node (lf 91277957943849737030778894) (lf 8855364983772758523934) (lf 91277957943849737030778894) (lf 91277957943849737030778894)) (node (lf 16174932113) (lf 9298086866831360507980) (lf 16174932113) (lf 16174932113)) (node (lf 974899) (lf 15235334214) (lf 974899) (lf 974899))) (node (node (lf 50029725442059) (lf 125353251864630) (lf 127557845188696) (lf 50029725442059)) (node (lf 12684927125) (lf 11677384750) (lf 12684927125) (lf 12684927125)) (node (lf 136904298930377) (lf 1144037459110920282) (lf 136904298930377) (lf 136904298930377)) (node (lf 1121531563521933496) (lf 7010609501709550452748) (lf 1121531563521933496) (lf 1121531563521933496))) (node (node (lf 53328528793629) (lf 138547391594586) (lf 53328528793629) (lf 53328528793629)) (node (lf 138551150198956) (lf 113255335444534) (lf 138551150198956) (lf 138551150198956)) (node (lf 8707908163813707907236) (lf 1022420479438716948) (lf 8707908163813707907236) (lf 8707908163813707907236)) (node (lf 3326229) (lf 84672327663636) (lf 3326229) (lf 3326229)))))))
set_option maxRecDepth 524288 in
private def p38644 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x284a2c7c58f1d1700fc0208f191d0617b477c458f8e661a5c080870d0e2a1dfc94e85dd0b1d235678c8ea50c0e3c022c7c67b0e3a1c548ef861b050a020c3ca87890f2e271c4c689a9136a1b043a78e8b0682253c14883f112e20d64906886910ce239447d88d511d619b42c787089d171e544e38797131a2584205842112e209247474825a5521c7438a867b0f2e1c3441292a12546190437a85fb0efe17f414281010082020c8ef80510c36270c4c689b51d160fc4120894e9d173b8474586071db14aa638a870d0c924a9e24b877ca54b03fc04152a3904a3b94951879718814a8e67283f314e94a8641287210e2a1c341dc878102da0e2294ec7150e1a1df40b9877e904b1c3438a8825253a1e0294fc7e51206200a94ecf150ba6167294dc5991e29348e2dd85bf1a454a3e4468530919747143ed4825904a1dec324928f11954a662eb821a91973c346548f1506ee382c2968ef90082131c22b47df80c61f7c44f48258e2a19ec38686e30ece1bd43be82850202125c0b98f1925320aa416582c51ba23a0c019826f253618cc4658903104a08da94dc481090a3c0477c80510082020a94cc79707fd4a5e0258326941f1fbc413c8f3104d28365068a0f01054a5607a8082832b05cc0414193832a008c0c952938b7e34aa948cce50d3e2d62947c71d0e2a1cf4320877f06ea17f2946c29107e20f3a945c34125131b4c191528784d608c2920c7950dba4902436c86d10e222b2942c7950ec21b543de421981fa086244bc8fb112d4a0e0b982852503040404147078f220604383527f90e221b293ec85724f72394463520f8cda483c434520d8f22101c90649138f220d6420283ca8f6f11bc30c46ff9226218c3c687b70dfe0f2a93cc515120949de080851924eb02041aa52738f2e1eb438983e2a427177c909527185663dba937c0f301b149b622d8608a4d7029422284b8a4d31254041480d92022032933c82124cb1f7c031485d91e62172430c8af10c1498e3cb84190f81498630a86528faf1f5c41c525f91aa19b292ec6cf0f75241e3b187ba8f9b1f34483525b853e1a2a92cc797053e106436e87c30e360faa92bc797053e106436e925587c61c6c3e15253922a228a459c6cf0f811f4e3e988b2a3f7018c8fd83b48b0f04540a445838b0601fc2c352518f2e106c3e14351850e0d2a1a6c35100f20d322acc4112495154e2ac87190aa5493e364878d0ea610443db524d895e12b4017524b8f1a1e6c3e892498f1a1d3c36087b6a48f177c30652458bca1b5c23787650c3d490e25392208f4b1a7439a87a4a48310643de523f84fa09dc2fe42598bca17a412c48cf8fae233c33648d18cda0bec4688909108148f63d1923b8cda241448a88ce91571f4c45548a59212229291cc4ab095200ba91bc02b032110de04e8437023a00ba91ac3fb0d660b6a919c30506a548c6311860aa45f231448c522d8bce17a4017488991ca2222915c695093e48a605284b6a44f1b9c912c9071212237a911c21711b920fe34a92150dce20fc48a88dca4431ad48f1521f8d7648763c687b6a437437c81c81a71f194866114825e908f035414f841706451f46902891289b7177c43288690f9a1f4442088c311aa0bfc30684db0cd91f563ea88469087210c462c8fb1189485e14982faa42b0a3c19582faa3134624336521388b61832908c66d1152483e47288d4a41b0d641e5520b85260d641e95209896e228c48a8884a40f228c902c9151209480e4728844a403095c36c825aa3ff013c12b86d9238147f61d9806323f7217c3efc8db0fbd47e62168472871f013c308830904b10e161c28713071d47de07e821aa3eb013c13c830504ad02ce01d82cb016547ce3fc91f1920620728f7c0e90401044608981110e5147b61af83e2a3d71b4c05d80b30d4e024c150868aa3d300fc14a822506aa190412151e78e361c9c2a851e5807a05ac04151d98c2a123c8ec50e78446090a871c27904ee0b6a870d0e121ce11f487150e18902121487051e38f2e0a6434551e18dae129c34551d9809e47628efc04f04f6020a8eec41f0dba108a8edc271075d476612d802d08e9475e0b78210a3ab01442478082a3a70b2c1aa51d18f2e108a8e7c5e50f2a1d8439451cd85a247228e5d1c9016a1ad416d51c9807602ca380c7050e021bfc8e3c66d0c16234448488c2a38b240c41251bd809e46f28e0c2772381470e0b78218a383013c111825aa37f0c148dd51bd84b6006c04151bb809e09e412e4001801a000c000806308ba1f6443cc90110f146e62808082a36f1f5c48287a28e0f0f443838594a36b1e4c355873f0f5946ce24c8082a36346c43d189050fae218c47383cb0cd21c228d8c65b0cbe1c241e591af91d623ec43347cf888a1cdc05285dd0be622ec3e7883b110e46b68c8866b097146ae03b858491af222c33687d311ad46a636f84ec8a2b2454431450f8a1e01ec28a51a7893e12da8d2c469005d46463509190a3471ac42cd51a186be0e328cfc1f5061607ca8cec5e30bf5466e40288f30fdd4666249877ca32f060c1e95195922e464e4848864a323029415b518f892a19528c6c5690edd462e33689172313242446851878e5a1a743ce518586b20f428c1c42d09121cec2294217922a244a10ac21500ee085a23cc43308f1193e03b807d06a9193632680810c9d) (ReplayFast.packedGroup 6 0x43763418681013e48b286cc6c10c1542b607a84e12159137e26f843308e542de38787170ef942b604c80d8a10f012c02783209afb1e3c3c88c6e96571cec320877c96472cac2db85a916452cae6be85c316551ede3af86d10bca18e43db47878f0e40ee0288552a06f3f74176911e8bf71cec8cc85faa067427c0ce8f78a0231d7c2aa87110f013d8e09e857d1ec53e3e01384af25551e1e3af85530f0e15527b1c75f0aa615542458787886a11ca3c2c7850e161e1a7abcf89206a069c86d4dd582e2086a4b1c57f12c5286e0cd81a71e9d279e2be855293c3423c82d81c91f7d276e00f80210321274681d90ad03423e3a4e6caf119b607fc53e48c78f162782451c217116d21962ef86c50eae2192431c6970e660a4c205886290cb092430548638d92215e3c58dd48faf1f5c43148438e2215143c047bd90860bea3cec7330d2e18363c5879c80cb17947ab401d93821e2c02087890b1e18344e489af129a1a5c399896f003a262c14883f100ca1e8c4e289e124191e8e3ad87bc80cb0d644e4894d07e20a440208789135e1ccc34b878b0802279a00ec96f0e7a01043c489af0e661a5c369878b00e201bc032801d00e601d414f886506be3e2c4e283ed0f46241448a88a310ae0fac4e684131272269c2dd89a30ebe231c2f28723237a0c9c0f480d508e6156a4e6c29f06be0fac494803f0e7a00f41c5807100de01cc03a89db118e1d743b991bd13a2286c4e648c782ee231c4d349db80e201bc03980750bca276c8de89d090af219442b89c4918f1a2c394849d0a361652432c75b2481215e20b8e01127120f6472883c8c1b27043c580410f1200f401f860d0e1e17943928857135e257c4c589b30d2e1ccc1c6838b12de0fb41d4840306b209243ab87a3074a2154485485780ca01cc30682590bca01bc01d803f12be26cc7c583f712de0d2c4a682491d0a36ec1578e70908b068471a460d938201043c4803d00ca006c01f80730b1e3d8c3da860d135e257c4c585dd0d920a4c205825712de10847ab875306b226cc124911921e617b430588c3118e2424472886510ae48341d283ed07520e12306cf630f1601043c4806f00ca006c03989af12be177434b87330d923e2c12b896f07da0fdc7ab875308220d2c4a689b3051e09243d1890d11ca211446382ff0c1a182c26e8621133a1b4437a4f8b807a00fc39e91a09f0f421480081a11ea91e7e3c5879e9ec727143ad925c9eaf18e43ae89509e8f0aec3454ee19d06091419482fa9dab403c766cf610342424a741c6390d9a1bd24e6c03d007600fc4e64e018b86269a6eac79d0dff481437f4a1b807a00ec50d85ed206e3e2c0d390dc943700f401d8041206643640d38f86940727fc7ab81a1210d27fe0cd81a71e8d279e1e589e1a36e218a4edc03d0076275e7008dc3034e39724e8c06f007a00fc14f835f064e0e2c1f581df23ad273e3c8829308060f2a4e6d011216e069c7b149cb8eb6108a4e4c03b007e0d0414a82dc92b7480c4344959a35e1c224aacdd500c5254e181830b07d51ef636787bc92a31b3430d48258ebe15dc3be47898bc61cec32085fa8b1f256c01d803f0b1e20943ca86870de60b743c484f312a2272c4ac4951939625442df89548f1318e43ca89c90f1227fc50d895309f616fc4eb49538b52280a3c4c6990c4217743ca87890f2e1ccc7668952939700ec01f89ca917b239445e49cb9d863a0c1578dd0939327444e685a9139e13ec2df89c892a726444a989cb13ce27844ed83f105221b04250923c9d9b1ccc34b803d007e17743c487210e1a11142f788bb11f6242c3d183ed07193ace3ca879706161092752cad508262f6274ac6c10c111f7647987dd00c5232e03188cb046138ce39986970bba0e2c1c4822f07da17c43ce8e25917623ec4854e1b82ca020a70bc2091dc215ca6f3c8991003240440049638b02020a46ac16f11a923a648488e90e11256e2c792a912c61c54386895b0f021bcc3258de70772020a6b4cd691009379e7868ec30e3e1c54343867b009a012c02780511c6637d475283211e02155c176853d12c9377644d87f992061fe26eace8b0fb527a640f820a92b7256c4b1c50d25591fce42888af0fe5256e3bd86f30c961a1c33d8ed50b0213ec2bb92a323aa0134025804f064237744ad8e1b1baa389417684dd12c5256e025895b13d2379a4adcddd12b627a629f89e892b7013c33d868700960c84759895b1d9927a63ca89d313f216fc4f44ddd809e012c0268ddd1c2e3a5429f84dd13a53b5694d84f3257219ec0258687009e0c840268ed51d8638cc6fa8ea512b70e64176895aa577041409a52b9810615f495ac795256a348669085a50b4e16a46964d219a4234f42dc8d709a4316ec2df8d20a56b1e5495a8d7f256f34bc2e28d62a56b1e5495892b39ad616b469b52b18b5e16cc68f52af99ba33142dd8cb6a55b142494d51d18f2a47428f8c16702811f968f887e4a55711d427652a38b024a862868082a53b1c7467d485591f62152475c8fb11d61c2244ec8f311394a4e40d87eb92021faa77cc2031dc322746b4c8f3103d34d669a92931ad134d62dd85c51a691c7638e8c489db349ec4344e8b92061f92509c17111ab03f4041471d880e2fc22c7c82525521c7438a867b0e1a1bd43bf929d050a04042c78e8b0106477c028861b11aa)) (q (ReplayFast.packedGroup 6 0x4d561ec8192a6a71d8c3e142d385a61a2a9a8c16302814d3e3fc87d8a69b09049a5c6af0c054d2632e879aa68f0a441e753458dbe1a2a9a1c51d0a5d4d061ec8422a67f0a641f1533d86be1ca299dc29f084d4ce648b93378f9a1e6a99ac69726671ccc3cd5331812e037a997c29923d94cb604891c8a65708e416d532982de020a989c75d26254c9e31b877ca64b10c422753238ec24c8636a87baa63f085486f531d8c421df2989c63726254c6e0608fdca627186430e866f0db248d49898256a63318842ae876aa62f1f4430653159126243a989c2230bf94c462168470a61f165c96640cd85420334191530d8282008c06f530b84fa095a984c22904ad4c1e355873f0f554c16481876b260722d447a45fb8c8a17ea226c6ad089a4672980c29f064d4bfe1d48386a59f1aac96752fd812a035a97dc7392546126c3c052f98f9a23da97bc28107754bd624f923ca5e70454978c16502814bbe92a92ed805611ca975c2890ca14ba639786250ed94b9e1448654a5cb0c8c192829d04b54b8e14f83e2a5c3025406f52df8c4a482e34c920aa5bb09041c352dba40e183296cc69f0c194b5e222855f0a3a1cdc29752d58d564672969c13725a320043e552cf8e7e467290ac75f00fa15f43c292150f014b3635887aaa597025406c52c98dba4b1e3ad87baa58b1b7448352c38dba1f02960c5ef0a5e224c45f52bf8b361eaa95ec69d0f354aee07a80dca5731ac43d652ad8db6241a955c0ff042548f63c5829307e648f2954cfc1037e3eba951c7390efd4a6e1438650a51b223c453528788e600ac0a0526d822a050292fc7310ad21daa92ac5530aa214940a052158e761942905c4450bdd47f61438654a3d71d6c8f4c6db0f75474e07980dca3970a3c46c51b7885a11d28d8d1891185465e0ad91fca30b15843b544db8d96136a719c78b1c6543663c591b09f1f012c8db4f6380d23d8a74ac01f1f1d27fe28592a28e0f1284383483f865620fa4a9c03b23d5245613f91e8921300ec8e545fb8bc617ea481c75524d924063ca92548f9f1a843e748fb8f22465a47cc5df21b1210e38c884291e71e5c4a948f1835227fa477c045257523b62ef8e9491ab0a1446a48e78f224a32472c037250d238e35f921491b7100c90548cd81f2474a1e7c791079d17be2ee85ee824b00d409246098bbe1822119c037046508d601b8234846300dc118444980721122223c039088d02ae01980aa814f00cc05340a9806602a2056c033015904de0228136826b011409a4139808a04e2099c045026504a601a81288187010c06140c78086031a062c0430189032e02180ca8193010c064424d808e0932127c047049d092e023824a846f00dc11b4251808e0942093c035024d23063c8918488bf012422f44618092118222ec04908b9118e02484628c17177c30548b9921222e23f1c9150fc522d648a88c08f93236c3e4487791b621da419c8db106520a646d88288fd3236c3f4484f91b6213a3f8c8db0fe121fe46d887e8f8f23cc3e3487d91e6233243ac8f310e920c64798830900b23cc40247fb91e61fea438c8f310f921664388858903321c440c4893916a224a445c8b511152366472925e9177239447148af91f623e2447c8fb111d228647d88ba90df21bc450488390de220a428c8af10a120d64578834905722bc415435d92060d723e2c9030f8921ce4818872901f240c407482d920220b2384c8f10e11234e477870890a723b438447e391ce1c22336c8d90cd91f86469866c86bb214c1ae40638fc6018a3edc7e100c51f663ed80628f971f6403140158f9600523e4c7c900291f1e3e380148f8b1f1400a528b888a1a6439b84b901420b8411785f2a4631ae42ef923087971e441e543d38f220f4a1e6c79107990f463c883d08f371e2c3cd47a18f161e828c3c78b230d16563c785948be317742f845f38bba17ca26fc05109bd47c602691f08f471e543d1526f809649ba4a8c5e512a1163e3c9858ea4c70a5494548b38f2a22ca92ec79524b948fe36e9262920f1e544835219809e48621c7c279071d47fe13b91fea403013c90040b381f202ca91ac5e3247d47e602891f8a40b0a6491a48478dbe211a2c3c04d0b0d47b63cb91eca1cf09dc87351d984fa47628dec08f2399095e027825684b7013c12d425f809e097a23ac05108e911ce028847288e30144238447780a211da23cc05108f11efe3ca87be8f831e543e047bb8f2a1eea3e1c7950f850976027825c848700fc12143eb8f2e0faa3d7c7930f5d02e601d80b8816b00ec05a422d8bd208b221cc5e7087104b601e812c81b7012c06d40df8096037a30fc5e50c3d050e0268142828b01340a24149809a05220a3c04d028d037602580dc81af012c06b40d98096036205bc03b016d02ee01d80ba828301340a045fd8bc617f2300c5e30c0118762f2861c8c37179430d46198bca1862228c04108a1113e020844e88ab010422a44538082114a22bc04108ad0f8e3cb83e287cb1e5c1f243e78f2e0f9a1f4c79707d117fe2f185fe8c07178c30147b38f261eca3d8c7930f611eb63c987ac8f571e4c3d550ad809642b26bec78b1af91e26351878893931aa44e44259809e09628c1c041230546de06b809701321a2a8d7ccf317560cac5b04f3b9e763fac0d0904aa2331a0c15282a30e5243ce2918525005d) (q (ReplayFast.packedGroup 6 0x3f8c029805500b2015ca828fd50ed227940a2814900fe05840d98fa1041214b440f8fdf10fa10b431885eb08a554160b2949693db3f940238fcb00923f8c8db8fdf2a0a47048ec8fc50c023fa42f689df13da15845055505a3b254140b28784aa0b05148ec80290f0a540e13d825aaa0304340b08144a9ff185430b877ca9fb0bdc88554fb84f20a1c30e54f986ca0a8c1f1530b8c3e4c2c30c54f78c060a0c8ce54f58d6a0b82a5ac72f296953ce07892fca9e31bc4376868aa9df013402581faa9db03f46ea54eb8ea64872a74c7392771539e3f88812a9cb1a94a71c3f92755240e2ef8902a9c3481c2ca54df8db64942a6ec79b29b74be43b554c5a98a1b92982c6bd0bbe189c98254d982ca051aa6bc8b51209535648688bb0dc9534e23787650aa127a63ee89e8a9a31abc16f54cf8c521daa8f0c5e523c1533693f891f2439532e13f834a909703ac19a80a71d16212aa64c76b26061822a63d21d0cca0f2aa62c8af11c1530e3b28618a9831b3c48354bf8ed214ba467c8cf107152f6992844f085a1542a5dc8bd1151520e2f784b31117222c45f519988ae12548cc5333892a1142911c6bb0e8e18a4911921c97231a449998b90a5ff246c48c88bd115e17c43b6822f25fd2e4634894830f421e6c1f98735172152e638d8386a9071a44a4183ed0f4152de1af91a1070e05ac09654838d221e843cd83f50e561bdc59e86910d760a648f68401243a246c45d94830c421b9c1948ba304821abc16d5483a90609045d15483a9062e8aa01d403123152d631485eea96705c495554b1842e4872a57c3f30f4152b638c8782a9570fcc522537f8d5e4dfa9cec7972739488e91186e4a9531cd43cd54a790ca09244648859074d529631f93090c3d528e325801d01055286287851901ea13b2a4fc0ff0bb2084aa4ec7770ee21ca2a4dc029004604ec9f954998222521aa4bc1450233046408b8728a92b023407791c9016a504c06b9493894e1b7ca2f549188ba1fd644187f4a91f095436c831ea91b03c40ef8210a91714b49c2c1050251135632893850cad131626a84c50d1552261b282a307d1521e0b4812ca90b181c12654838d5e17f241bc607049a118c44188368beb17d42648450a90300a40128196a8ff126428c86ef0dd61a2aa3ec1a7024d51ee083819b024d51e63a186029017220c40548518fb6214419b547780fa162aa3ac499092e020403f83bb0e7a1df2a39d13f09ba3f42a38c1010a3151be2678518a8db03ec28b53c380fa4f0aa35c133001e092aa34c16f043551563719454a8cf123c23b546583c21efaa2ec17128ba518e03d821aa8c31b7420e87c0a8bf1ad49d1545d82e2162aa2dc08100f2145aa2cc6230891515e08a91f0a8ab03f41a9945380fa086aa28c0f71ba9513e096858d289b1cf408852278d22489aa25c4810fb951260408352a88f1acc3d8544589821344345544384da00dc022815124c9510627280daa87f132c07d8027016950f608d808f07b6065aa1dd27b10a550e63fd87eea86f046c3945435820a049aa19c5d30b0950c613b8256a85f15240a2542d8a6a1612a15c10f025950a62fb8452a84f131c2275425811e02d2a11c7650aa920b61278823905a208aa10c42d236e18dc229541f810e0314054941d9d161fb2a0dc12527a604d2a0cc82b1011505e23784f30ca9031e04380c6a82b042c0c38135100a2042a09c08d01de0362a08c6fd0e0a503e90e9195a32a0f2aa06c091281703ec05a51a5a1e64fcc2a8813f2349489e913879aa7a349349e854098502090aa03c1bd029e4fec08587ef100a04d2934c04124d1501621080d50845500e457876c978b16a45e254018cb248729ffc7e311e94ff61ac90d8a7f7022c06253f982d60e329fbc07f01020eea9f6c07927d94fd60b283baa7e743cc2aa53f18e361c9c2aa53ef823e00ba9f6c07707754fae03f83baa36f12248db53e9915e24629f3c21f04614f961638242a7c70fa499d83e4a7c30fd49efc69f0f410f9e14c83e6a7bb147429853db81ee02ea9ecc163028d4f5e07880dca7ab04949e9c7f910054f4636b868aa79f023c0c853cd81de02ea9e5c74107f20d7c3d6867707d14f26396879ea78f0fd49e2c73525b14e8634c93a0a78701dc1a9435d86ba1f629e0c4a1097120569298814a77f05dc1f453bd823a149c0138190a7771ce43be53b98d660fec3d653b78d3a1e829dac11502854ece33f83eaa7631acc3d653af8dae1d942378618a75b1cd43cf53ab8e821eb29d4c7390f014e9e3a488eaa74b0a5416f53a3852a1a2a5bec6970d3e2df29d0c4450be54e7e120838ca73b0d7c88c91eca7370f6c394539983fe29e29cbd24d0d154e56426885d07694b763a192dca72744641f4535f8f7e1f0438d935ea7231ab49c7c74323394c4e39d9312a71b1884432538b8eb61efa9c4c08d005d4e1e34f879aa70b1d7430f4bd38d922f4a9c1c16102814e061af83e8a6ff09042fe522fa45e21929bec7650c354dee3ab93798492219493ed27d07494dde2ef875711d54dd61af83e4a3971b2c8e55373854a0f9a9b8c6210c354dbe39687351ab54db63f18904a4cf499c100536b8e5a4af29b4c68905bd4d9e1ac83cca6cb059c0a3536384f609729b0c07900fa084a9afc67f07c54d760b783baa6b701dc28c535982f20f329abc35f0711) (ReplayFast.packedGroup 6 0x574e2658510aba3022405455cf8ec655faae6c2890105572e4308808ab9319d427653b583ba4ed2ae3c08701c60312ae2c6412b871a8c37a55c1822a0512adfc08d01de02d2adec10d03de050aaddd413082e54da4a3c28323a925164a38945010556e636d87c0ab6f125c2ec858a9213023c48455b5821e55c2a25c049289556ce00c8021010556c600b801f01055136a26812cab5f044409655ad80ee56ae03d858cab53125c07f8510ab4f10bc22855a5801202a2ad1c75f0eba11d2ad0c2890ca5567e1b6837d0e5156760e0951eab371b5c30d559989e2160aa3dc15528f5024e04880930d1550a624a9428ab2f0bdc061559583920bb4061559383924feaac8c1e32929563e215860708bd56360f692fcab170b341a6558982ce4ed2ac3ca25145616fc51c558581de4722ac1c03b01ee020a270c4e109ce1a2aac0c47d08561174223887310f555fe36d87c2aafb05941dd827b050a0c92a23c41d04ad2866396860c89d70ff4a2344e98db628643e0430d89d213ac345430386060c34345557b8a7a04d2abcc2af015555de03e807f0c2a1952aaec2672ab955d63ed8861075d55ce41a824e9bbb049c6ee8570aae305b409651ab80f646aaab7c263043e08d2ab6c289050217f28d9c101236555ae01c848324c9509e24894269e4f022c06148f191e23c9c0cf8f2caad31acc38783fd0f59554eaa981ab033e36d2ab3c2db05c203e405a55658be222e645c88c29e0f173c7835563812a48b2a03c0e5280d3a967528c4b17e610145794ea59d4a101c2068ac89aa3189c6a8556182ae0492aafc14d020a04caaaec395075d556e2f185e519c63384aacc62719bd555e24b858caaab03bc04680d6aaa739040ce8dc0aaa300fc01d82e0876b49943b4885f0769553e0b6858caa9b04b41c4546380fe518aaa5c49308a555260b0810d0259551e07e954582d2086aaa1c41d0f854fae2f285e305124fac3295541899e02d29fcd3f90775232e10f88ca9bff37fc0d4819f1bed37fe6ff819b1c8154fe0b5942aaa7b134c22a5535aa6a37040d38dfeaa6b06a4a9a553b803e019c05a5539850a0eeaa9bc08d01b554d60d58db0aa67201c09a55318de64baa75dc8d910d20f42559cab31e2d37b674e8ebb05da37b2911c68f244554be2eb87aaaa5b058c0f282109aaf188c6784d539aa6188c6ab4ab98c4633aa558c6270c522ac2559cab3157154ae5348a6d088a29d2a94c7eb0185549e3f282029b2b206c40081329b231244a884d8f9b22363c3148d949b2318943138d90aa4b189478b55238932194aa90c0230169498661f926119b939862f68e6095671794559862714ed547e0a78134aa3b1c5c3918554aa373c5c78587691da52ade24d86529567178c2f28ab70c4a2aca9ccd39915d954662f285e904b5545e3358594aa2b29bc2d28a70a5831a6422292c0aa273bdc2968f0aaa23178c2f38452aa1f3a2c053550d868e542e14486f4aa1316a46665507873238424f6c03d13d92ae62f185e5156b2ad455d8623157151be24880fb09961462a17d19307994dfe2f185e500da01ac32852b79b92069c7024ecb9cea17b476552a781f651ba930c5e519aa2e845f3840b04923a327e2c0fb0a2137d638b870f09324a9a62fc7b51a424ada50cc1ed09d9282e1a086f493db043c047922c93cb178c2f289df80fe01f432849bd80f2086a43bc4990de621be08085168fff1cfc3d947df8d761d1c90e46178e864dfa1c1c5bb0b52317a1bdcc5d0b5e319a002c045000a3eba02cc7df0ae1015e3ed886123b5015633786770645001e0b3942e800b015c0248fe30c2e00147ef8743124500161c18fa100923f8c1bd85491fca015c2968535000e001402a80590e8204a43fe87ff10ee21bc2238571096217342d18fe68707185c0248fe306f615247f28057008e3f2c1c1837d0e7a1d0c7e28fd512463f7c4de8fe904fa49824dec7690bda282a491c42d08a5185e024848b1fc50dee02b80471f9601247f191d91fd2185c7f2837b00fe020424481451fbe04347d0873d0a5a27943b483bb1fa90dee30b8fe500923f8c0238fcb23b23fa41bd814502c205947d08fd50f0a1da44f2852d1fbe3f9c216942686f7015c015810d1f421cf43a184531fbe14b44f289df0ed217b47ea837b1f89185e0248fe300ae059c246873d0b11015e0238fcb00923f8c6fa8df100ae059c2a4848d028a00ac08c861708e9015e0238fcb00ae09ec13e87851faa3f944de8fe880af37c46fa80491fc6011c7e580571f82058c4918fd513da051401481190c2e096a4f6c0471f96058c0248fe31bea37c44ea822904b653fc1dd492380ae3f0407f80571f82058c0238fcb00923f8c6fa8df11246096c014822913aa0512491cfe5008e3f2c0248fe3009a37d46f886150c2e53fc7f481190ed205144918467010527562a6854f0e51015e7f280471f9601247f18df51be2015c2a6854f0e5208a44ea825b04fa09ec7f4877d1faa26f63b489bc93ab01247f18df11bea153c08c854d0e5214d47f285cf008e3f2c002805300aa11bc30a94ff26463fa44ea87691faa05940a0836906da06cc7ec8fa1041206a440e87f902492756029805500b228642b989d5113a172c31840579fca011c7e580491fc627b430286150c2e53fc02b8fe88c63207c10440579be237d408c85cf0092)))) (q (q (ReplayFast.packedGroup 6 0x7147d356e985320d7c1fb83e8a65f0fdc99756e78c4e1b9ab72d1d700f24d72b71d021213a06847bb45f38e6e11142f996e18a3e5b6ab6fc75f0aa95b769e196bc9e6f06a40d58f36adb712842ca56d9812602d2b6bd567011e0b82a5dc7e3116d17cea5d85f2885f10bc34556d581f202eab69c7370d1e18a428f8445094217bca5d8594ac2f585c1f456d18d7e1b9ab67c6372d9b1d7430d56cb9fae434c0de9070a46f009c91b56c9882e5a72b63c5fd0c02122421686ad089d5b1603d807f04215b0e3a585610edd431e863902103364272b60d027214206847bd446d80a211b401756bf81f6583a46ec8b511b95af607e8210ad770a1c1aa4d9d8c4e3672b5cd43703215ade03d9274ad6b147c2ca56b3809a012c0fc56b1891e53dab57c10106a95ab68f8855aa9ef53dc32a919cad571e3c28f88e8ad531abc16285fd0c0612548fe56a787760e2ab52c07d04f604b41c556a381e60d52982c73126095a8614f841707d519b6250866d11b249fc4548706accb023c05c554d8b2e5992a04c35f2a9a043c8d09409071155361af94b7048601f4140954ca9731c2ca5c532b852e4caab4fc6210dcd5a7614f91ec828704340a1569ba9b2051c0b08388ad330d640c1852112b24d9ab4bc6d306821aa437a82db0c4208bc2f856958cca4872b49c7470ea6303a2f8c6970e6617c2b48d3f9070d5a3e11c822ca373141c8dc49138c1a49e4489568d8d525a2e14c82daad035a04a4454038c52500c3ef56898e5e1ccc6ae47bd84921ef4b3e4ebb85261b143c88ebaad0f1d6c3e156858c4a2192770cee100c95a0e14a86a90d155a0601280290321233e195828f119e0ad2b3fc025052e559a939c6b3053249caab2c68f0c465594b3e53e9a7d21f7a98bd31724394a8628592a0a4fb1d5c124927d2cfb188c4324d518c523542930c42124c1528e32494a2a7a317949e853938f2e4e4a8c5c78d23154ce63489338ace71a44b39443f82aa10fab03c1512c0d20de2408836a94b1c6ca525417891e505a88cc797223153363a994ccacb301dca155595890e59629a1c73526850e0e045959486f70e0c1bd549b80e2526a9c1c10d2705529e3ab94a6a8231984a08521580fe485241fc6bf107d59d61ac9674a9d71aeca7552a5809a4a92abcc0eb2af1563e242958eaaf7054cabd550d8d525432a0fc0e3283d527e0b4949ea917054ca45548584d25212a10c49528414ba63a492e8ac03059cb0055e585065792b2fc48f2cbd17d624c85f4ac7b123cb1e44c989221322b0cc3f92c3156de0b895b6ac1b12acb0655bb81de56eaadec1612b79578e13e95e2ab531764ad455298ec649029f3c26327cd52d634794b492071b0c48140c781c6031a9f2c27f27c92df63488b7c91f31d3c47c48ef829a23ba476c74f11d9236e3c888da919b0a14466433981ce0ce4a948848ab0b0234ac2567b82d250aa002c0430009248e2448922aa6f03bca9b5679892654429a6c74326994c46244931089bf122c26f458f8ce6163a8ffc22323fd47e624491f8a1cf00fc87356778dbe035419354cd880e533490656758522101c1e5518b8bbe462c9245339a67253aa2fcc3630bf159ce98b94ea9bbb05646ee567186824e92b37c75b24b959b61fe93aaa81f21b41e8465f8cb2197ca07566b893616320cac285032958062a5814486fb05ac1be95ae88a7113cb008452acd303ec05d5667892e1622b32c6b10f65579624a95e4acc701140a987dca71f4e3c12156618e7617f2b2fc61508e559762bb8552acb70a149e183baacb309d40af87dcacaf04b401195b3047a4722b2ac0f92c1d594e33f868909d9594607f821aac9f03ec2679424ac9b2074100564b8cde19fc16d5649885e113a427c84f1041591e07f8dd4ac8b03d406d51b3850e46cab21c09d01361a2ab20c4b12ba958fe07f8518ac7b183c27184728bf30d8401744c9899217e42285431844650c2b1dc42d284d58e607a8510ac6f1b4425396358d4e1a2ab19c69d094212ca952c16325494cf63cb933caa871b74aa15631860658be0798f8eac5b127c259562ba44a1ba2b14c739261d589e38887190f0158962a9875f10861542b11c5e70bca1c8c38b85512c43122c2394d2d9a5a2c5c58185b9164934b6b108d2d0b8235aab10c5c70b7a34dab0fc7950dba1eec38b868aac3b05a410843258fd62004062800902650c76192867f0639586e36d86dd0daa2ee23ffc6ab0ffd58668f687412c2f19dc3d95615922e464c9b3561381e24b2ab08c0f72c1f023c8e453058eaa1584982560d815e0a6c04f5435829a50d2b05d265113e15cab04c6a30bf9581e1d895cb026550de08e9436ac07021cb01560581c63db24dec07d1379580e07180a8ac031ab42fe55ff85821a2a119c013046557f603e8079042157ee2429264abf3087c12555f7a88a02d2afac021003205b424b8082aa4f549c05455f3891a020aaf8c1b3042157be9328821040557b6371850eaa8303ecaa055e789321abc3778656a8fb17540b8858c85c7126caf342d985b219dc171443f810e069c02f8e8b0ff202a421f947cabd704dcaf4c80b08c1579e0b89582abcb17dc32955e38c2a096aaf0c1730775577e0d095d0abbb125422955db82e61dec24d85889b2b365410055d981ee02d28f9c12523e60802aebc0f7239157562168489089d) (q (ReplayFast.packedGroup 6 0x4ce2b77c18111d65c2c43394b4aa2f0604a5ad51707a54d263988629296934be697934929770fe48f6867729c53bbe24f96ee9a5f331461f8be72e2a337420383590e9a1cc47778cd71a5e1f7a777d71519ba16ec65b85bf192a4d2461f851f17ce0d643c8874d0e621a947778cd509e64ebc64086210c6a334c2ee94bb24153bbe1ac879126ee219c3a0966d0f5a2d5c1f696749a5f3bbc69752df8e624b7abf5d3672f630fb49d55715987e5ec4b8a9795196d5c569428cd50bbe2f9c1ac87910e9a1cc428e885324f65c52bd8cae7198a16f42e08cb72b9e3252bd3c27d04b95c56459946119ae2e84abec2492e914d26bf58cdb2e2a33743b3878b17ce1d343988cc50a3e16fc2e18c9515ce5e9c2088ba10dbe03542ce8f112ff605dcabe88eb114e242c9a4557d8b3a0e741c890812afa5ec2bfdc29f2ec55fae66d971519ba2f9c3a68731187e0d642038eef198a147ca0043c5878a2362a00c78b11d223ac48b890b28015c5666d8be70e621d9cbca8583196e1584bfd8c3f198a16e43df9285192a1c5c66a86db14e65facb8a890b257a4f1c640924316ad5c56457971507225b0abfdcbe706b25e5465b851d19b61e2c398928519aa4ddc48597d914e55fe63a083f927395fdeb218196afeb4ab464a56f987de0a4434a96f8aef71cc428e977aaed717943268f16aed31474bb555d9811e576247ac7e3111a23d4bb457f3882a4872947c7310a3a15843f1928eafe30a445ab57ef8c5217743a3878d0e62246c48c88bd115e52d44755211a4225c1abf6c6350de9239e1f888e727895fae2ce9168afd319fc16f57e78d464672bf2c6a905b95006a00879aafc711b4bf0c44b087123e631288f8afbf4ebc98c94d2afbb1aa416f52478d82491a586c5bb16195f6e45287cd26934d24b5a405784e2015abecc3f30f3d5f5e1f893c4afab1a3c46c4ebb8bbe3aea5becb7d0f355f4e3b195432f915f4614a9566af9f02d416c57cd814a3de2be5c7630e515f26bca91dd120d5f1e35287aa91cf49e4473436f86de1ca2be2c03f007a0e320a1c16102855f0e23787650dae4c2a8c5c6c123155f0638d87c2af7f1f3495e570d8eca4e4a468c5df0d8a092446853bf8a3e1e3c485890511d6494c1ab93bf2dc14a2e44488bd0bba1a64b86928a91471f7c451972aaf7b18d49d757bb81aa0c726b1c5c91ac55ee62229716af6f411c8be852d22e55ed607b9468af67147c38457b18b3a4552384c78d0e115ebe364921caf5b1aec3489316a96352c448257ab8f9a1e7aa08c8672f551c26a08870911d649fcbd5c919298d50463349410af5302f417f4d2fad56245a57dcafb2f52172c2e18d2eaf5335fc2e08d3caf4f16748b657a583f207d404a80daaf473f640e290d695f72cb458c85bf15f5496e369925aaf43457c8ad852d20615e7e04380e301555a0e3699682af3b123c2a9579b8aaa154c2918472af3309e41a557978f2a1b7492d5737ac865cdabcac7630f7d512603d9448af2743bc82381a71f315e4620d87c0af1f3f640eb9072af1b1d8c928578b83065b829eac105029a4f52bc4c41d2afd5e1eb219722af0b06b47a15783a7da51a2ad5cdd502e256aabc0c3fb267d2056b35849b10295dfe20c92e2aefb1b5430c577b8e964ffc8c253a38d6655a49d157798926115a46bc8d72c595dde3b19542aeeb1cfc3558602aee7010401f8602aee31d8c2a8576f8c424ebab87c51d2e1d5db62ef86c309462362a5fd20b088a52fa9d3c5df274d5dae2b09769a30a5d7ebaf852eaecf1b4c2135765812602e2b8bc90524a65b8428f890b111e2434444971727815d4e1ac87352ea55be6b7c83d0ae2b1cd43c5851d2e295d4e28e9752aec70d7c1f557618bda1122a56c71129595d7e310843b23395d76213932eaeb70d7cb5057598eba1862babc7130e361e0abaac49f11b14bd634e86cb25e95d4e3ac90d8aea30604b8354b58ed614a4a5a572d8a2a494c28f81812e595d3e0cd8530ae9b013c028861e90671a2416e424b849620cc40356e78d725b9a9fec74d27f95d2e12488e2ae931ae431387490c155d1e35785feae8b03a437497438cc612daba0d2930405549e04480e9033a549ab9fc6ad23395cf60838124a7ab4f54099573b806a00e429957398c4e1d243b657158bbe5c52b9bd437031d5cd622284a10d262224259469b8d3617bab99c88b27815cc6297889311a55cbe2ef86c311b121b643683cea30b1cc48c2572d8b2a19ac1e756c38e625b0ab95c44529695ca60478196ae4f0604b70572583c208428c2c74b23095c8ea1b8196ae4301fc40ac07d0cad06beb708815035d5c7ea0796e0ae3b066c850571b90ce165433388eaaacf0904b7e80272acd5c66aa481f4ae2f068429957158eaa23aab89d20311760bec3739371848a4dc2b47c3612d1d5c4636a87610c355c3e2b08530ae1b0a3446c570b8f22229c45688eb24fe19a41e957098926113ab83c51f09461652b47c2972d1d5c1621896fc885f178c357934d085e5bf2b81c29d2e03095411656ff807e00ec16c56fb88625beab7ed34d0c2e5bee24a844ea73f1d0c9cf56f98e0a2362b7bc76512a10ad605286a105695bd603e807706955bce80381a11eb15bc68168f81034e434ab77c6a111b15bb6142834a9f7b41640eb8fbcadd706b4869505b9f7e075c82d4fa78382) (ReplayFast.packedGroup 6 0x4d62a07c6bd0dc9199e35c86e48cc3197c668851f0e62197c3a683590f2229fc0c0866719f61984a078d2f2ebe229cb8397272fa332842798c8caebf1cc4baf88eb0bba339aa07c6a50e820604a07966d0f5a32345b183ed05225c7a333c1810a3e1e44bec890b120a199c47546618cbe33d453f874d0e620d640c0981711ee545c2018bad0a3e1d0433086b1281e34bc92f966d0f5a5fc45b183ed2ebe0a4443383d08cc31e4453f81810a3e1cc464684a12dc25b4c45488a7115a339c475927f0d5619a433096f907a22d8c1f697d0a81f1d040c0859709e255342758ca107da2d8cba88291281d612699a94d72d094c0e3a686272afa4c0c92f575f8d561cfc2b48731111e22bcbaf54c5a98a497ac23c731263218a464358458c4e18ea4e7c359139d610e3f188f7111a5d7ebaf925ea7ff17749ff94ceafe3339c3148cf4a8370414a0d56ab85260f2aab3c55309165e6a32fd7f10cbe13ecb559567080e1d343ef83591996545c53c57f1ad56101c3a69567243a1b1c1ac8c932a2e29aabf5c7652fd5197ebf898430d4a197c9d55843ad5634bc2d484072ace1f7c66556ab880e559c3ef96ab307a13ec656583f99ae16a4665583dafde329ab55c4070e9a559c90e86c7191d59fe64985a91929559eab3891723265aac398967ead57559cbf883590e9a101c48b91930cbe60fcc20980f14e25aac8da983cb08328eca8b8b54b07f559c48b91932cff29b4c078b50aacf59b4bf8518f8ece090430b934d2ace463cb3f86212baa19fc14a876d26160ea4a5c583d8bba29d2c1dc02b02595fc6c1d97f107e61cb4203874d06b229b4c128a70b077101c3a6835914fa32c4a8b8cceb0730a5c12b4a0b8d521b4c50558378d261ba2c1ac6bb0dc93bbe3638eeeaeab213c10053978da24e5aa00c69d2ea90f4e95e94010b22241410b851507a560ce33e84d6b0631e44364829311b10eb63a087ae87570eb41d59266aa2f0604a8b54cf8e5e533ac17c0ed24cd4e8e3c993a2aa2f1e44398851f2a2d60b621081f6b053013409e92a0acdb1accb3656758dbe59d298fc9cd263d609e14a86d306820c7abfac45911d9504605286a1096d197e32f941107da32c4bf8c74d2fe14d3e9a78128afe31cb4b8d57cf8c4e240ab3ac0d50641197e1f6874d080e0d6432f94112f9e0a44a6686630e825fbc653930f18f659d453657ef8b523292be7d41107fa2d42b3ad67510d2222491457b383025b6aa08d41107da1cc4bd9874d06b2101c384851f199d5046a08873107da101c3a683590e12147c66583fd0d7660345aa541187da0ff4be78731080e1d341ac84fb1a5e15a438494110a3e14744578b55196a1dac1488621299a4ebc3608cc8af9f0ff439883ed080e1d341ac87090a3e324cbe78b54afd711bc2ad57e38b8a32d2be7c2910d8e5332b98c2912e615ece3a6971b86b2101c32f860d2e36609abb4c29506415cc635d94ccad2b19d433e86f4a98756fc19042c98eca1b6430d42b985720b24345543b834a3d821e9d69507a518ee2ef943b10c9119e31d87650d9a119c30c53198bba1114b9845e1a9864c642a8435b8bc20d6c3f154d1a1e648e4bf1802ea77f0a64a6853499a5e2f9a8d1c7312ed1389e147832b05690f0e3e697db07861e7a697cd2f1c4e0fe46978e270e82538c8d187ae9a5f4efc9a483ed19b6389c3a68d2f0e6233143cf85c3120a2b9c10b84172f9e2e82b77c29906954d269a493bf99ba33146978e2708362b9c2de85c12fea32da9a4ccdb1c4e1d3469784010e624d2464092bd120a085cbe7921d1742198414f93bf19894d266978731198a10042df9715192a13cc66b4e2794e64d241f697b3187e0d643c88d2f0802389c20e8ba126460a4c66a83cb0bbe21a4947927b196e55f4a608cd6a6935fbc61f83590f221d3469784010e6246d466985dd14e6331428f96ee9c4f5fbcbd98c3f06b234bc2008ae72f9205e471388672fd60f4c35997f09c9322bc39885dd2691389e57383590f221d3439887670b0632dc28e8561026223ac71385871c915fbe66d8c3f1a5e10043988a7307e64ff428f8cc4af6730fc1ac874d1a5e10043988cdd2fde0fb4bd98cc4afdf60a466e83591a5e10048da8cd32fde335cc15c6a5275560a666e83590e9a34bc200873119b6609466258278cbe4c5ac12c51f28015c6e48286650a2a4832b85c627049220faa8bd70b2e36545a307c60f0ab5608e14988c6a7471b7c9d15349a69223aaa61c6d9298560863e89334a51f0a4c1ac874d0e621474475886711b60f2c0d1928e822f045c0a457ed8d521bd2463c8c7079552c636697eca803500432d866129621e6ab39c6bb2ce5607e3a188f4b03b11b430f570f8e625c3ac0dc6910f35199e33392532d6960661af838d021e52dac0bc8a50a3e165433396aab02b17749b69334b02711a421c58118b1a155abe7c4112f5d23d62b0873111e9463e9a696fd0c2e09048c7802700f20a1cbe7580f87de59d2bf7d7ef0fbd603614894cc90ab092443388550749602e313874d118a22bcba483950ed9081e0b3966a819f033c9724205840a016c10357ff8bbe5ffac04c90d121649ec4579802b00f04640a4580587221db2c01d739072a5d22c00c13d2cd55ffe313977aaffb189cbfdc8db1db22192ba9c3f32ea54cde99b88f6afdb1a8cbf657158d76))) (q (ReplayFast.packedGroup 6 0x29fc396968918961e5c3b385fd19ea1a44335869b16c60a6435a879b0f9e2434650927b23c233bc313957d27fe524c5d647cf8e5a17f467a86910f3632cc48292530d362d8cb448c4b2dd205dcb838cd08d3717f467a86910e5a5a2462583f50c1a2434482925319660d7c3e78ca10d3633423e7c5fd19ea1a4439683f50c1a242c457888f0cd61f3c3568cb30e86468c66185e3121a49ecb448c4b0f2e129c41f8bad1c930a7c9a2483f8e5a1afcabe832b19de5dbc913469b855233d4348878b0d36128c5d6834d06563af48e547cfad12312c2fe8cf50d221cb41fa860d121632cc1af890524a622bc48688bd0cd61e2c3a68ce72fe239243b6925f07260e4466e883f175a33442788ca10d37128cbb0466b8bfa33d43968c8d257a242c457890d117a5a24625874d19665cac673835f0cd62d8c1fb86af231d19ae646872d257a243445e8cb32e56339c3a1890b115e223c45d883d11121a441fa80a50cd65d0c372466ba456328405286210c4e33bc9d78cc32d865c3c1d48121071608bc8c8866b096d17f6396968918965d3c646869d0d3633bc9e88b6307ea183448688bd111220f43e785fd19ce482c65945fd814a1a8c3a186350bf91f3e05286210f9e339c35187430bfb46742fe843b045e46b23e7c0a50f9e17b425d47cf8f9e32ca9e8cc8d0d3a0fdcb7486a9053205dcb6b822f0482339c66885f319651a6eba796891896181434d8b6307ee5ba435482992dae08bc12091c119ce530c31285f1175a22dc45a96848d374f4434d84fb19411a6eba78c8d07ea32cc396869d0c1a243424f878b0bbe472c5d6890524a65a24625835f2ec23342305c8af0e5a1e2c3a6862525d21dac34d860b0a520e4c9d3576ba78e32cabb0d6b50b8205dcb508af2ae9f14149e8573b8be2389499a56f78b4e32829e8d68918964f4464684f319425a5e66e85a719a14f463cc93d116c60294258859f2cd23e629e8d36b121a22f42588797138e27141fb932f2dd21aa414c96d7045e090411c8ce72d2e17c421394310c4218940c58cef19a24f44b7b8d20add70d0416e56898cbe0eac65954c38da60a541a094c305bd545eb85860ca937128446c53ff8bc65daa92dc79724b54ff639a97d8a7431214bb05319834e5baa1c1c0e707054bfe034949aa5ab1cdc9d052478e9e491a947c7352579482e39b920aa4e71cdcb44520f87f649ca8eec72f25fd441e35386f49fcb18946cf4f1185222cf2784c9cf1db255f242ac35910aa273a697c3ef19f62f1eb368b62962319bc48349518526483c4e749138e164972334c7612ef90f4645388ad11d649fc33483d091ef092426d48f585060e12474c741259922c63dd91dd0f7d225603f98408cc350c4b63465b844e097a1d5d5170756147428f8cb487571d341ac83ab2a2e1d9c32d8d2f0b0615a478488948cb70eaca8b874d06b2225433485df0cb63c4433085610ba63c22330c73107561e6c48285150cc2545c45883f327fa244c4e78401250a2c44a308bc691634c8c54e48958e621e44c0a88eb12165f643cd868d14de607c53a483b834e507a1d5c3ab0cc2545c3b38359107634bc2c185691e1120ee2ef86690bba3c449918a7719da337c2cb91b5199232141f681812e3d0eae33087310e9a0d643c888eb11d2219c47b98590ede1dac3108951075620ec69788950c4e22c4c2185a5198d22563c8874d06b21cc43f1888d0a5e10ec47a928e90770eac4a883590e621e443a687e3111a1984475886730b214bc21d88e911ee1dac310883b112a22c4367850530ae1d04b3686a525aa2d6437a8a7519060a441f78329056922561d5895106b21cc43c8874d0fc6223433088eb10ce6164297843b11d223dc3b586212ffe23d444a8ce491eb1d0496a932319bd22c66798ce10e8223d244ad77b19d90eae330879106b21cc43a688eb10ce1f8cc2c88e911ee1dac446852f0bda1d9ca8b876f27fe4c642c191070c4225443128d2f251e22542d885eb30aa1214b9d88b12f321d04b3686cf0d4a439c37a87ad2246040413f83ed072a0d2c1e685d122d60c2cba783ab01ca3f9298cc6250e624c64c23850526463212c23ccf3308e616e3a0930ea51f1e443a683590e6223a444a85b114fa33b457887612efa11642a09285072e10749478baaaf331694665495186b21cc43c8874d0fc6223433088eb10ce6164297843b11d223dc3b586212a2e33043a092d519724ffc98c8625197a31f465d86cf0d4a1d8494289510dea59b428483052f316166a8b856114de3304b368b5307de4d644e78ae328c22e72ba2c0ed2e89610e3519842b0af3394351981eaef71d0c33087610daa1cc43a683590f2223a43f1977b112a2234310852f2efa186c21d84590c02150411d823f02624a14a238af0b0871d0c2b4873111d2610a47ac6ab11e9615602480450a81614e3559772b0a301cc01f803d00e20eec1c2584f888a58b2c26c90d111258b2c25c0770a21611606a91a891af127c46b584180ee144ac0bc1ff21bd5d7e0528f88a98b1ae431394c4aa2f1984a609516ae1749e44e75517aa2e332ca8b86612e164b145cf570b94e21cc41ac840305265c2c66783f30d22231ab85c4030e9a0d649918cc92e1659b4c2055178cc25304330851f0ec61cc43a683590f224b1499187bf0802545c53c8a45308a29da9acc359080a) (q (ReplayFast.packedGroup 6 0x30b6222869727825c5c30681a5035a5b849468b28984f05dc24e96b4981f111446b4bfba66a243444484452c652dde39e8c9c966b244c1e24b298a3e11142994abb8e221c2c2ad485f9052217a4acc7110e165ab42a848678f1a0d644ac920c878b0f14429c73d19991f8e3118b348dd312ec07586e88b271a3c22284a5b09a4a3a1e2c4a50e7a0f142c985a91b31164e252873d078a2fe41e186970f1a1cac38885c30b5216fc2dd8b291a7635346b7851f25224cd46cb890d0e9e492c93d981524620e6c61343d38ea62fba1e2c73d195e1cf45f78bf90e561d0439e83c3094a481c1e2871307a6104c2088aef09e2311c5d48c892e5a5a821e9c4a517f21cac39e971519e10f163c685dd078a0f4c6ae8c310a3e1d4c1ac87e3116e16ec6bc84f1275e4d1468943d387a6356c616851f0ea6101c1ac90d907e62aea1e2c5dd1b4e1a5c1e9878d1ab630b46d1851f0ea6101c1ac86c111d6214c86c8867114e52d42c983c487a72ddc6079693080e0d641e984f11a052dde99a8b77261613c45fd4da78f1a17746ae8dab1862369c28f875306b2188c3f188b7241613c4689530b880e5c52903c4a50e7a47ce2df8c9c894b129439e8c9d16da462638591e8894b129439e8aef0e7a31362e08ccc97f31cf43a08cf696fb04042894b77ae6a24325b6c73d19f1129639e84a519f1136e4869334894b06cc1e185dd0e7a1d04395870b2a8647a4b6b87bf26461eec20086b7195e33c467b8ba9193a311c6758bef0d1e1e2c149862306b21d5cb3e824926f218eca5388c309b6147c28e81512312236c4e784a507e650525b2c10714cb05548f94a4988d64c2a1e1c73d0e860f0c67146ff8ea65c6a1e1c3c30e8632a21e1c3c326925fc490343c38786242c45792070e8e1bfc3a18cc70b7e16ec64b8cb90cb31cac38897de87870f0c3a197330e56481c5b28b77278e2a9a1e1cbf9240e1d1cb9987430e5619646268a6514922a9c364840b0786609232cd7330e861cac99796e9080205dc3cd8659243a245cbed8cc696cb4a3c2df938716fa2db42798b6497f31d0cb99920730865dec66385c32efa05dc62a8bf8aefb1c4cb508ae8aef71d0c90397d92e9f16fc64b572d82ee315297cc48f0506195a971c69129514a469d794d330025faa903d20726461bfa903c7432ffd3156b7088d3a40e4a3a37fd85511a63154b9987430e821cac387870d0dfe3104971928f0f36320c348929119c20a64b1b9847192d4b8e4828217249e2fa237fc6c90526102c1f986ff27f9315662a874319cd496e36286910c4e53543cd43c387864872634c749304a49241e1c3c3122d315646997330e861cac3888cdf0e921b1462a86cf0db6338464b8627260a32e463497710aba5dba634c69108b25d3c3044c558e161eea56cd2f9251d234e3a188d317452b0e353925a91a72b0c46987432ffe1c2c36e87c295871d0c46998410832339a469d81f11a61004b99874315865dec62a8c4327fa0fcc48282172e5a2b6262ad249122e1f34626d3fd18812b0e3a1841715d2170c66348d3b03e5cccbbe93490e861cac38988d31586313463492e307da1e7c48282172492337a626d7330e862b0c56c89170f9a4ff45534ad9a4923602561c7472e661d0c395982515860eac1e18917249230a2561d7330b861d0c3958c4d165e2b64925932f0d3e2b0a626d7330b7e1d0c39587132f32492492589170d3a5f6c0bb96a1189a13c462a48d38e86234c66f58558e8629d2bbdd77b14c9234e3a188d3308f16fc66358438e866106bbd8c4091a7234c3a18c9691a7607cbbe93490e86331cb9987430e561c4c469829f25c60fac1f681770f3e241492996e117f313c464148d38e8631043a397330a3e177c3c587430e56234c4858905274e494c1e396e109e22fe2469c51f0f161e6c3cf865d077e0f0446988ab2d69607e3a18ba2aefb5df43a197ff0b52331abffc53118555fc62d497d98e86331abccc74319bd5df63a1870b17462fa41d5924118815dee1d58be8aedf1d24348862729b95d8634897492e9f535c3cd574390be0ebab99c7430e823392b6bc41b0f7d2fe662683ab17f1354e6668629198d35466a88d5294af0eac52b55cd8e765732156c2ad09715736367875b1655530e2468474a5071d7c3c14b2b8d461904ae28b2b0bf64a0c3bf546b81fa0d529ffc2b11f31066604a8198a7a31264ae6534f88ea13b29a2c621241548ae3e687a0860309e4113830104ad232e3988691266e4612418c26311952016402883128d5472e04380c2a35b0b2cb2a5191828e05043af8118a31b1ce43d548ff8ef2151439448fda282408c296913a91234394875852d201d22360ac8107269d20fe07c83548bfb482c22297328a6320fc2fe8cfb075a20fc65985fd19f65a24625874d0a6204841af8741071a0e2411783a9236a339c44692d52321223645b88bd11fa4632298ccd1107e17f467d968918961d34298888d112623fc448918da4a63344659918d191a5b848d1c177279546363a087312a9a463466e4891907e17f467d968918960ea41af8741070e08bc4489191991a463e35894e29123224445e8cb325aa463a298ccb30a3e20fc39885fd19f614c4299856919ba165c6468445231f46d4673483f8bfa33ecb4483f918951f3e05c9665054a0fa234dc24919dd19ae21391ec8bfb) (ReplayFast.packedGroup 6 0x128c9084919a27617b487d48f9add2309c91048ed98ee0eac61948b783be584a1c0c381055a225e2988bf28e870eac5ee454198f615041568bdd075630d22a0c7410a82322a32cc6290d7e0cac91345418702323463d82ad07864a1420d874318fa2b745ee81310a3a1d2c2b09335121a242c45e8897115e19642a0862108b219a23a1c6d5120d198e2098bf08cb3482c8c28c7c877f102c6ae439b921a242c93d88af11f20e549744381855a0f0c3a083bf0b860e0432c839b199d0e061df85c30e820e046674659877e170c5cf4381855a0efc2e18b3518b616dc9a485cb0b920e043a386590cc61b0465a8c9312b23322331d21d122e1f349478c7e8cb30efc2e585c319260ab462d83bf0b6e13c49a4460b9806197c62943bf87020efc57243c78ac2195a1dfc381055a0f0c3a083bf0d922b242088d5b15e10efe1c08ac9055a316c2d493490b7616fc28f83810e8e1e341e187410e562bc45628adf15c64cd44ac98151216241457588af042e1894331439b8e8e6084637438187360ab41c0865f17c90e6e1df82ad07360e0432f85bf17be0ab43a38c5b07864cd448588af0e561e3428f98150b524d2432f865909e2182c1e38c5517b9182e32f8c6917d50efe15683810cbe0efc30587430b7e30023a1c2ad0702197c1df8c150c170ab41c0865f0b76171460143bf855a0e6c1c0865f18b60f0c1df84f30c1615842dd8bf70caf111494793152685182e26c82ad07360f0c34b83810cbe316c395860b17ea305494797b914a9182e15683810cbe316c9a485a918290efe15683810cbe316c1df93490b5216bc60a43bf855a0e6c62d83c309e20efc63e8d7919790efe27882ad07360e0462d874707861cac2b085bb077e332c9f494ce877f1e343a3860b0a3a0efc3ce890d121622f445d888f115e365cb6194bf1a19182e28e98148bc31894a64439b8e820ab469d83818e820e0466783811232316c15687410b5216fc9a4860b0bc20e6c32b8c31175d195e1568c5b0b524d242dd85bf0e861cf43a087110cae13c464f4657882e0a7c67f8d091a22211cb3b93af29a609e424d86f30cad0e6e1c085bf0e82327c45b8c5b0bc20e0428f83c30e820e6c67648b7870216ec45ac7411981178648c83810c160ab462d85a9269216ec1e187410c4a17845e68d352d9213c41fb8d0916ea2a8434c80a50bf917862df8c5b0a3e1d0464f85e1055a316c2d493490e8213c464546638e8e601492445e187860ab43128c5b0e561c4438585e08c170ab462d85a9269216ec2df851f07861d0439587110e16316463184f1189e0e6c62186250bc34b7c96088b70aba22d4bfa855087371cac38893af29a618842ae92c08703316c15687470f1a0f0c39583810bc216a428f85bf0b764d24c0a9335121622bc1cd8c43186e196461d439b855a0f0c99a890b115e243493d88bd0d2e316c3a3872b0e221c2c312924b25be23b447c876b08b20e6c2ae855117e9178661e8381855a246462d874707861cac3898663185a5b24b50829f07da0e041fb818b031a269c3ce8b55121a242c45e927b111e22bc6cc8cb50bc22f943058cc88bc31cac38987110e165c0423685e09b3316bc2e2851d2d864d2464994bf09e231fa616c919173e198e1e18c5b0e564cd448688890cc636646168a449b3316fc3318b99055a0f0c99a8663121a22ec6cb8d99174d182e360860a9b33198c2798b969b2f1a5c35d86290dc9198e15683c318b64cd4482821724a6242c457890d11761d1c395878d0a3e60542d493490b7e1a5c389870f2d4205dcb5a8c55093a198c90e8d970c521b9c3b683290722211c5ef4d979b2e13c45618c9a9b2f321c27d8c7897eb30042788bf49af35cac6b7ce25251d246648c83c31af216ec6b74d79855a246462d874707861cac6bc8d970b7e4cd4486890b117a22bc5ef8be30cb22fac92d92df17da13cc5ee4d97923235bc1e14d79855a24641e186c90822356a6b7cd6f266924663a08bf90b7e16ec64f8cc117e20ab43a383c30e82493c48d891924f622bcb42865919d935be4828217249e2f926aec41117b1356e3a398212439353610b924e9a271a7c20883f5262d316ebf78be118b6214c1e19821249d316e62d8b9a98df1b24bf94c5b994e0ab463787410e26316c2008ca5187216fc14f932f191e0fac5a88a6d09e231ec2d096651a25316e3a08713194a30e42df85c3191e2b8427888472d925a8420b8c7b235a0fdc5a885a12ebe29b2605cc5b0cbe302a637c65f17c1256636f87430e7a1c44385974d29a611bc9d785750af2187c4ac827d00324a8432b4b0598de2c1c2dd8b0498df170c2e48d3e984b31bc32f8c249a77197c5f84d13814a3e62681c569269130c62788bba97f31d046674b3588262f92429c74119610ab61568b350b52214a5b6c59d21dd2cd659a8b6c9117222cc274b778abe4f721e2c409079d0ab639e8b3519f20f1415644db87e25c6a1e2c4db078a1cf42798c9c89b716fc42944b9a25a3f5c1769114855b1cf466c873d195e0f0c5fc84db0e7a32245fc83c507861cf41568c31117a4b54117844511121a5c3c585dd193a2d7c363849f0d52500425c8b77051a0284b758ba896ef1b242ee8d0325150ab661883c317f21a5c22288bd25aa17743c582ad16ed340e1fb9831188d30c627d83c4855b222424f82ad1ddd))))) (q (q (q (ReplayFast.packedGroup 6 0xa2412d86210bc625a4750849925d6531c6158989130e304c04184ff0a1230244458bfc976303fca344969a7d60ee45e1896b12d2178c5e882890c42179424c92eb010613fc2848bbd11162ec2a6dd41517855326a0a8c12a98f179434d4845908a37de0d3819d1bed52fe2f185e9259952d60ff8af293db271c341872513da0fa459a8c4aa82b544c70454019b6e395c1578e52a7d3090c1ba82dea7bb38e471e82af1b6921164228df8a78301cc037834a9ceb07741084dbf9d4e39d41578dbea73f21e422e539d8e2e1c3c3c0538785ba0ffa9bcc5e50bce152423a53719ce217b4748534782c608426afcd590c4a357a730c1ff14fd251e7308e5289ab0a0c4a3849b09a94d160ac8058a68756141904eaf9bfa14b475753379d023afc1578dcea643178c2f2931580f601e43284bf58bca179c5fa4d498bca3522985c27906a94be62f185e519ce188c6774da9975a0cac5b14d9d8b4a33426a4cd490c52188c6d44d498bc617946ce8da09a8b351468e85b91a91437608690dca5d3178c2f482c5259b09fc1214d9f8bc6367c2f28da50e2e1c3c9664ef59cfa17b477a52d58f02126c94d52d1822a558a966c77f2a4a33c2960c5e30bca01e427f8650a56756b494ac4970a2d353e6a78cd8a5231264634528d8aee4eea945c6770cfe1bd292dc2ad24935f149ce523d81d205540d382009a9f4d246a749598bbe1b0c4ac5213892e4a842c65211892e4a5285cd0b91ec20abc864520da6923362903cb9f06562d5262acdcf1c12069c736499f933e270462a899aa32b121496851898d3a1cb431394d525794456324864b0105438e87781a7033a411ca1590b2a1b32d2c0528a5a9eff1c2c3888d5a9c4b144c2e997c69b5719bcae44da78e5a5dba6d1c6db1b33129c2764d9780d201b4b37858c9adf1ce49664d5d9a1261124a3c03f128d11c624680070a9200ac2384d5b809a01442ad4d3b8e7634ea6a6d6cf0d5e18dca1896609a7718dc1e149a1933e26840414d35816a02ec35480929a230144af9466583d6515a17ec3ef268d0be617e866505f10bee36282fa8def1b2437b4d0d8d3e0fd43064d0b834e3dfa684c48b08e930ce194831c8eab1d546194cff8a3a1d4438448558eae215263bc4af01a613b2637c5dd2fa912ee38186f90dfa1c1486c43c585260f1225ac4bb0cba12d2634c5e50bc6194a631cd4d1209215e9478e2525a91bde42b86f70df6465237bd21d0dee215a630c40729d5316e348860c92b71d4ca6342fb8806273c124895b05f53166156943104ae09ec1c34c538506090a627c2ad071a0e24140935c98671b0c9094bf987ee5ba41af939f2a7e4b72471c08f005d232e0fa809503f1214e156803f007a0e2a3a0cd2125651cae1568073007e00f403896a68cd32b541d58ac88cc30ab41c3837d071915b630f92f90c35150613b96a487871d8436a86690cc2186a1c0c6bf0d221e6c48692030656238c9b89226855b1c2c1e18381055a15b442988cb0e9615842a0872b266a242c45794cf0b7a4974576472b8a8215b446587410b7a2bc22a0cc4f0c0a0f0c15688530ada15845fc86570a8230cc64986970e961cac99b94cf09e6332a627c7411992333c1e186970e560ab42b6874b10a6158431294dc986715b42e383c3055a214c2b685610e56178446583810e164c8458e4c2d8b5a324a465c3c3055a214c2b68c2d07021c2c92e8c330836306431488ca98670ab42b6874b10a615841c083c30e564a1461894db266930b63858741055a0e044298c330ada15841e1872b185a242436a92509867537c4844c2d99da178464f4bf798860eac5f548b5875630da2a0c5411a1520c68f48ade8cb3438c12e456d8ada0e0445a94c11062214c15683c30e82306448486bf0c521a3ca6a93348adb30b439583c3055a214c34b9335121a22f42218381116a5304418870b0f764c8c35b8c310be208bc6198659244e0ca4197856d17ee2d6a2b6c0372ec25dbc2b6862e98672fb4c248ce8986318a43128ce8985b0e0438596d70e820e0445a92ad11f3333c64f85c115e122d6385838124ba22d44298bc9055922d645a883110a60e0415683c30e561c3c65e8d79185a31f465a933524b6241465d92530daa23e2616ccbd0cb22d4a60ccc2d17d92fde1fb964a97932fdc61d483187021c2c92e883110a60e04156870b18622f2460c924107563182618cba707021c2c92097d2985b0eac6224bf787562f8a56bcad707562b425c0c1ff14e120c64298381055a1d044188bab121254a4660490998920eac5f8483190620ab442983810e162f945cf83ab248230f2418c3c30d1e0ab43149335121a22eca0783810e160ab442991e907864cd4485851f0e561eec457878b0dba586c5c093a72ec20e4c974482d843e20b49f3462f808e20c2221c4430c5e17ba429cc2d0786214c34b89090bba1cac61c8ca518622e6c5fb8a6c9863329438583812a862b842e08c2d991e46241c04c27a4f21e722f0c74b08b61b0c2f0490992120e04385925d195924263a08cb1184e0ab435f83c30c521cf439593350cb2489c4868329117a2d442f882992dd20fdc11782d912124fb4b2c8384984f2e6c1c0870b24812fde36584a324792fd6247847291171a64445920a979b1aa4b384baf844a0a9a5bacd6f24152cd61f98a7e95431bd4080851092b3) (q (ReplayFast.packedGroup 6 0x19e484381ef1bc633440c08a7e93ff31cc7658da10e4a114442986830cf2421c2f88e9707b22bcc1fb8a7f16c6387c4ff8e3f0cf21a0c39285e30bd21c3c4458c5326422794190838b042256149c18ec527b9387e2f88a7f18e61a0c33c90870e4a11444298e9715e63b2c6d083d919ba08540ff8e1f1c6927fe4b584510e2e1c3c71f87810c9627fa74bc7251d2d3b2e3108e3e81a31144392870f01a20e2a762d401036a06746d94eab81e25872742ce1103923762068c6830cf2421c39187250bca17a42f391c106fe0c8418f842301a207bc0f693ee9c7f114438b86790ce21c3c3bf86f51b49387e5798a7f02f633426f1cdbf1c860c5471f4dbf807a17a42f38095021e00ba6d0c6790d060c7c4458eec9b3f114438b870f0efe25aa6a4c291118d31ce34d8bac985717c4ab483f918e630ac2108da9069a3aaa615c96b18e630ac2f883f92ad20fb422887170bc617946778ce716c629fc6258cf50eae0a441ac83cb10d249ec9188245073235245e792a29a93114433c8683063e0c84211958503da07bc0f38db31c7e06747084c738be20fe4ab484510e2e1c942f185e90e1e25ac3bf92fb0f02192c629888b071605b4ab895b317fa10847784c2b8be20fe422887170cf2178c3388ec71856352476886f525464ba46c88ecb18e65a246d04d498e1e0fe4210956908a21c5c39285e30bd2314c445838b17fa25ac97d87810c9605b4ad99570985717c41fc84511d8e108461584511a92222c6df4d4988a21c5c7688d9f254635226dfd5690e2e19e434185e30bca17a4629864d25f64a6c9a18dbe979f4c84b5d4a1582e217548fb49ed8ce21c3c3d5488b8bca17a413e825a8be31a6c2f88ed7142a1144392868307d23b144f685e50e1e214c1c38389166a47044454a1588a23b144f686790d061c942f2870f142a387c4298387071247049c1810d036607ac0f281ef245a390472d8de31d0a02140ad80e50642030c5ca8bcf0fd6060474ec81b04013a1639285e30bd21c3c429838707124f9486e4a1588a23b1439285e50e1e0e6474491c1070d27b6026804f142917c6779869b08a21a0c39285e30ce217a43878387071208bc5d68ce71d0a1884629956919f61a5c4f685f105be2f34450832919ea2384746c6b90dcd3a1622887250e1e0e2453f871712d61144387878302da1a0c3928e85189650ac1f44e85877a0fbc61589f89c5f385471786071c4538fe71d8e0d073238fa6b0d5071ca9222e9c18a148d3717942f482e504be1a6c210888b1d191a6e17286830e4a3a146b083e90bca17a412f84510e2e178c3878ce7138e27144b5869b1c7629fc74e8e5501fa5ba4b7a834d222a1dfa74ed2e90bc6179c0ce8e991b7654f407c82cb26e25bd41a691151d393a162f285e905ca097c4e389c50d362cd42138e8c9ac30b942f2888b138a271c2f285e905ca097c7468e85084e35841ec84510e2e19e439285e30ce2179c387896b298e00bcb748b631b521bd43c0849b18a6192c73882af1b760e2c07d816d2b61531e2f285e905ca097c74684271ac20f644b585e50bc617a4172825f1d0a114438b87250e1e1dfc3c096e916c636a4629864b1ce20abc1c58dbb01f657d26b0c6830e4a17a42f383e9031a062c4e389c5005d285670f83991d1123b64768d6088a31144a638a149b4b369478b54c78e2e1c3cb3c95110efa4fda6d4cda919e93f9603c94689d273a4c7314da59a92178c2f28cf11fca3692779c5e519dd3abe0b791f69d2739543038e6a9aab3abc78b4a15942a0ddc6aa4e918bca17a4a814d55942a3a4474984510e2e19e42f186710bca17a437a9475050a0404974825b1aaa05cc506937119de181c6af89c51a2135562288e91282a35526afcef30bda39ea6aac7170e1e1df46aa4a159d223a4c22887170cf219c43878a150dea1df4a9c816b282a35562f185e51abe35528e1c3bb0102163250ac1731d223a4c22887170cf219c42f285e90bce1c3c37a87ad28ea0a14080953904b656ccad8801d005e344450a8eaf9d42181c77f4e97966a5a82749ce9125f233d2748c4511e2d356614296ae985755a45b14bf59e2e3bdc2f68e8097a3251c7354b3583160634916496b912e33e2445c69b17591146228896b06f2222a4fccc4b166a33ea445c70f0ce21eb477186830ce233ec4f68a7f05c20fd45b1445188a24dfc990828913ca49a49f583770ef6222a4c4ceaf1d6911465e8845092d7178c9f5877b0bce5774445d41519651a6e34d8bf288a34fac324888b0ef617942f4828904b6178c2f3850509f614342288bf5185625ac8f2898913f2356412494c89ab3178c2f393eb0c92222c2828451051214342f285e904b61dec27d8bf5185625ac8f294151ab127e62f185e727d61924445850508a20a2428685e50bd2096c3bd84fb17ea30ac4b591e529b5262674b8e911bf614b4659496b8bca01344c48a1512d6547412489f91d2e385429e8e929857222c33c82890d06421c61589c5254130ae1dc93ea97fb19e4341834501ea0c82445c88b19b92f462f185e517f9222e44585e50bd20a2412d86790d06178c5e8831f17fb1264a984bd191161a0c33c85e50bd20a2412d8bd10de60c8407a8bfd27d61dec609cf0b0b9e39b25fec1e723852f462f287170bc62ef6a3a92ea92d3312c2018bf291174fac1dc85e50bd2) (ReplayFast.packedGroup 6 0x36bc12c8dbb1b72087c6c8929b1b9a36c4083819b02763714303842b00a6017c01c8023010a1ff46e181b9002a1f2444188132b1e11842dc81868ffb1c9438781ef25e20e2a128cdb51b62066c12c8dbb2536373434187250e1e37041f4825100461ff46e181ef25e2374c1c347fd8bca0f040dc8c431442181c06982351b89094612c8dbb2536373402585e52a32370c1e081b9124a310c510922d0c0e04fc6848dc4830b016c02f8dbc824b03946f881250277139411a4125979e0494b27804b11c600ec046922d02064a6c09d8e2b03823a9a09dc7170e46238c2ad8bcf011a0964070926f01b6550c068813b1d323c3c3038efc827717a45e785e327ca364421d813b1dea3c3a09dc5e30bca35cc2dd8d80824b012c01d808d245a2f3c12c929b0bd2178c9f2805301c21c5c39285e51cfa04ec93780db05ca0c2c4798251046a061409295431ce239ec73c80d10c0e310c2038bea830b040c6c885e51c1a384c70a8e231c5e087c21594851886061441742358bca179cb1041259b2209442f6808d01c204ec06d8bcf24de012c01d922d04b21c5c2f185e51d0e04fcaa18d0901a208d40928dfb0ffa380a092c08d24de1c5c07080db2a8603446c885ed0366012c01d922d0206096409247fd9a46181c6c04235816637fa092c05b00ba178c09287f70ffa2034414956f046a38ec0058d23030d09465e7929b1e2d04ee5e7929b1e2e17a45e785e327ca023473e84d909ca038412881bb0275094612c8d910e2e19e434187250bca38ec71c8e0d1c8e563c10f95190c0e22043e183eb1c86310c41a80d10816521209dc5e9179e178c9f2808d1cfa136427287250e2e096402e80e11b2210ec33c86830bca4f74a8c87c307d62e1c06880d705ca04ec9b885ed1abe563c73c86071102310c41a840704a104ee272804b0076023491687170e46178c58d85bb0b522c3c5938551027613c4908833d279954660f7830b01ad4f76aa08e2a970f035426c84e50e4a1c5c33c86830f860fac0688eff009600ec046922d02062f3c12c85e90bc64f940298ea11b2210ac2f286072b1e310c43d81851cf2102c2038b86830b364401c85e30bca087c2f687c5030a360294dc499253539f65e7808d009600ec91685e90bc64f9408195411cf936f66de81349dd310ac22e4e7d979e096402d805d01c239f474c8e4b043e06d475380db05ca0c2c77483a10497092c0994ea7825e016c02f8d9109b213949ee8efd026a10ac6dec80710fe11725e7c0ed179e36f404695411d6d0816a3d87f9103a0812739c26104e609d41378e731d4d082e076820aa7d312049324e738d06178c33885e927d239caa89d19b2abd39660798e58aa231f647459507833a5742a73d39d18d13bce725819b1c093b1e725819f1db93a1e0268ef2909f213c19a4dbd81da03a46de4c2b9d0e30ac7634ef7851247926c7cd8f19b136466c88ef69097099415882ed1095537620380d0a8370534a0d54db810e0ce2a64c4d90b662bea62fc4d90b66317aa63cd5513e5528e07f8210a9071c5c2f185e50e1e14142ec864d25d61e0294dc5e30bca1bcc94d541d9e0614f471545338a3a14caa00c6e30ca14fbe034821aa7bb3bf429f8e2aa5631764b234efba562317a714ce290a7214ec7114e299df614fc71453b582c64ed2471c04d022a238a9c4c1dd04254de6a0e80a6a6c3539c0c35343891a4de22abc7170e4601340288556a5f7042c09a52f980964e2296ad45b0ca14a5e1788338a463125caa75225899e168a86ec16d092e162a6c7c5e30bca363a779c10d24593bc626796689ddb05a4b284ed780fa50aa6dfc04b1b7d34262f285e71a113b46267859a9d9715c468185729d8b0e545bf4e978cf21a0c2f285e92a324d840f081df0646097a471c5e90bce00ec471425984f20c1c12c4e8d811203ac0534e858d32520a72cc30b2b1938fe07b8e1f82de5c9270ed6630fdd217e0b796bc84630ec442f82309bc720143f74dd38e4a1c3c97483889b4b0b44ac24da183ce08626abc407171d2ff6076975506692f3e07280ed1bbd27fe13e9290911718946ab469b9d0a06d40db8dd288a3012c027832681a32fcc068840108a21a0c39288530d36100c2078af31896271c59a83ea8d372eb406884010cf21a0c2f2869b23820c7ca5f83411b411a6e34d870f08a21c941c383ed1116178c67d8ce70d2e1ccc4ff8329068233d46d2922518b527fe06884010cf21a0c4ff831e8d371144392870f07160e1c44580d1080219e4341869b009e367c1918dbf07d60ffa34dc4510e4a1c3c1c583871116034420086790d060c7c193804b0d35222e5f980d10802114438b86790d061c942f185e90e1e55a46f18c4b0806214c4e3896b175a1dfc4458c53063e0c9c1c58bcf01e62ff26f1c0d1080252ea615c3a11c392ff638b870f0efe1e040b691148d3736fc47983fe81a303445f945f183ce0842068c96b0d362eb40688c2b0be2271c5fe4da58bca33bc97c8e8c97fb36843388d9f17fa1c5c38784510efe1e049748725294605b41c54da188a2178c2f28da10c9a36926d0c7170bc6179438792d50efd367e2f285e904f2096a639ce97009e31ca6b0cd611cb131ce33c8683082e4a5c74b40d198e619e434180d1064227fe4458d9e81a317c463989ff0e4a114442980d118963b2c6d084230d06))) (q (ReplayFast.packedGroup 6 0x27023b6c5310d8227ea2ffc03f00821ab430145298d2e1cd4bdc44438d4a46321e3c99d0b7e269a199c6a124d5015e3ae86390ef900c629889bb006225dc32f8d07132100c619988670bfe1a7c29889bb0e5a1d1c01885291242341c4b682912fae243448588bd115e110c1e3897310a6260c35d8629299e1db4913815f00ad0f1e45e85dd0f1a0f1c5ba92df1dde25ec3108981275e25d2429c4f312fa16fc4ba45298a52341c43385ff07ea26ec298865f124914a6298878d10ce26ec3a383330bba197c396879d121614a442988eb0a3e341c4c9485387520d5c429452993760ccc43385310f3a242c457878d0e8e1774396876f0a5223ac1ab872a8a5701c403983ba8a5301c401e804100e614ac29483bb20490cce4f1890b115e243445d88670bfe1a7c29889bb0e5a1d1c01f8041055a341c4ee94790c021a8c310876d0ed60cccc1a89968667057c018865f12ee24844c1856b0d761b9c02bc33300ad27764ee897f075626524f1c8670bfe1a7c4dd872d0c1a0fb4c2845ff929a27244db82950a62219c4dd872d007600fc02086bb0d22278c16e955106520fb462d890d11761b9c31086290bfe26ba4f1c98710ce26ec35a86af135e35e44cd486793762704433853130a20fe41fe8cdf1295219e4e08d230bba14c46a489e30e6e61441fc83ed13320a444fe851f130a1d4c4334d49b0a235241fc898a9a9314c432f896e9a47213c4d74d09808a4b4a683c35f0e55337e32f8948940b189c5024c5f8d3a48aa615d0091eb606848464c298d221e825e8c1cd1f4514c629892c913892f3e3ad9542970f1cec9a54b278d6a0b72587c3f91f152b667969005033a3fd2569c0d52ca659da50bc45b22ed14c64dd8531130e262c1d5896e93431d24313925e930f01c4037807300ea2682298d23f0a61255e34b869f12ad14c64c38531142d2a761fb8f8a95271a7c6a449f1810e038c9bc91ca931311cc2ad494795b24612479cd032edd2206348924a909f1cfcc29482f852a1accaa84813809e012c344867d064d202e2158063110650b422e42338bda08cc9d047fd84fa123c30a86508f8b213c104475783160d9cb50469b839e3c9a31dcbad04b310345c74213855a56ba092c1b5029e365205fcd690401028e9068a9280b71d5c31d40539c62014c3fe805b017e03848e480230146014c2f185e9290e086c03e8243105102fe02980e11baa014c05f80a30e4a1c3c7768388817f547468480bf1b22014c02d82cb1d6e3c0c77e80e7283a37acadf84b1024a14b47768e04824b36446a08d3f0b4e560205fd569244a016a051c05301c23c4c042c5d728d1017e2ea821a80bb364421d941480a702140928e350216016c05180851c6a016c01d80e11b2210ec2f185e900be376434d80e70116395c9f2929b1ca62f446cf805300a23424245951d03e606546b08ad280a736440428e63085639ac029805d00723954749821f002a1f14441882f2b1e02fc1264125810a016cb278e668147008caa08e6680bf00ec2f485e725f1016e6e780eb1016204ca8e8d0900b63ac470c80eb1d6a14f46c8842b01c6377c0428e5701c21c5c33c805f1b7e05a471e8213021606cc0f381250309017e07580e31bbe021472b80e11b2210ec6fe8989151e06840518e3d2b02077c26c92ca80b7204ca8e8d091b9e038c04280e11b2210ec2f185e5253623cc02d8d9f161e38446ec8e651cd639547498e63074214f472e8d730616251cac68379108a2a7202dc8f31016373c071808501c2016c12c94691bb1016e479929b10265474684808500b6017c02e8d9113e22c3c7328e551d26398c215853d08c257ac440800f2ae52c3e94d816f216e54e24f8d29b1026547468485e51c5e38a460b48f39026202c6e780e3010a23cc38b929b0e1e1e0ca8e8d092a3638a460d48f39b3e358447989f11c620e6475049f19b3e37846d08c2a91e705a46e988298e4a1c3c1c5481381c2202c6ea8dcf01d6038c0428dd91cae04ec042929b04b23a4c7358e630096384424b80e11b2210ec38b87230bc617942ad853f1ae627c44a3819504fe374c0b692109017021440585d90ba6399a405c7170e4615546e780851a12204c414880b1c22175c71548299cca175c78148139b2210ec340867109ae175c736480b8b9a03ac071808500b6017c6c885e30bca1ff46ec8e571cc64a6c12c842b0a7a3a4c2308d071ae621e422288990ae11ff62eb8f128f9305a410941258f86317c068408580be364407480e5179e04946d7929b04b237346dd813b1b8a10ac30380851b661f246da810b036a1ff4230880b2a3d1ff609d853f1b891f266c8813b1b8a10ac6df8db1038214fc128d5e911dd02160748125179e4a6c6e680e51b5e09646dd813b1b8a181c128804b25a20212128cd910bc6179401f87c91409021609280e9179e03946d782591b764a6c6e6813b1b8a181c0258d910e2e1c8c34187250bc617946da8085007a05841288dc107d2310c1e08dc303de56f42a89211037609fc59787c98bda36e2128c12501d22f3c0728daf04b236ec94d8dcd027637143038d910bc617949748db90bda337a042c0e9024a36d45e780e51b5e09646dd929b1b9a04ec6e2860701c2364438b86790d061c942f185e504a24ba46dc85ed010a54646e183eb18861f0ca6e8c28810b04940748bcf01ca) (q (ReplayFast.packedGroup 6 0xab4c0c49bb8e8e500a4dbc2ad296d20de134883693671a4cb1649af802e126c1438a1292ef075c0a681050a7e25dca9949a7934e2bc24d1c9a321be076c7e049a795aa0fc455f49a3838e07147ee499f8b6a32824cec5b70b662b7a4cdcc6325790f160bc83c4933342047f381bd21dd265e84081c91fcd265639c806900a20134036870b0e2260423ffc3f90ffd264eb448aee9323005c36991c10eba18e450590e7055a2caa4c7c16d2a9e263c3af8584931f05b4a27498b87fe0f6c1c5c2ad0715261e77c8eca930b42b406e80d90a2e144404b86d32c69260e26c94c915f6169c5924981802e4f424bfc0332a2125ee0da813492ef1fc443f80c5001a11724bac157075d093e10f956f0c4a093a4b9c1c5040525be01980e30f9525b627280d892bf137ca7842cfacd202d4167809292bb01ec03c865492af005c38c877d2c4e0a24994494d802e46cc379864e9297035436f84172601095600b86df0eca11bc30f984518ee095492690f3027e156a49cc72d0e6a351a494c0e92a0d249e01a80331e51084e0b68212924b2b2456a83ab15c1237e07f961c8767099c1cc83b32b9604e2427c2f105da4472417cfcf1f920bac7ed47b7a062069c7c2472b804e00ac0cb46e7855a0fdc1c3465d833a06dc8f745ff81ea51021c1d3e7141e0e0a298c0e701d63c8a057c6b5053602bc16e452b8352558206bc16501ad136e9fa80d7855a464203ac1eb25e501ce493926680df054c09a404190d649fc45589110b2a19743d0403d802e00f201fc017020200f68d981950efd00ee35186412cc100c600b804d1c35006e1cb955e80331cd496d96b4802f005c018895f131600f4295801909b600c400d803b138a257c4b78359080600fc1d4927d264626ca01fc01b0062257c01ec96f109e006401e803f070a0fb461389ce8077136c4e2966f136d006e00b898a8033005c156803100de00ec00d803f008201cc00c895d132a51e42ff8601269a1a8c12b896d131e252c1a78997065601d44cc8637124a310c05282491ecd01d600b8031003225740208995269a252c01f94790d46265c19586bf055a1804310884f00e31cb49134019808200649a689ae803300fc020801928f226ba00cc019129900764e79279230d006600e884f07e2035c42783f10a6200c400d807304ae1cac46f807100ea100c4e7927f122218343968019141101d64bf86a3130501c615684db00e201bc03980750dc61afc19586e7105e18845068a092e221eda395c84f23261f344e7860d0e5a261206bc017055a00fc02089af0c021a8c31b8977136d0076427803f00821a34a3c8956803300fc02082ad0c021884a3c86a3109e1bec39696ab19e221a431b927b13062194508401789b62714156803d007e46841fb835f00621cac4ba801708361e8c4af89731299005e4ba80710032050403782ad007a00fc8d08211002e00c406b835f0e5601cc00d825707ee00ec4af894d125225bc49c832b136e019400e89b3014a092478e8f53037a3cf24bac35f0e5600c4156803d007e46841fb93c100e201bc00b897501ae08448f5895f125224e44ce80c11f7200f401d8f1f034e3e724bad6d706be1d6c39547d7851e0fbc15a87d7139d25ce19589b6909f213c4e0401d909e00744cd484f909e00c4037807312ea1ce449087ad0d660d3c4af894d136e0cac4b94975909e61424b9c84f007600fc8978f79056643ea427c973264625ec4b9884f00e601d44ba865292f700c41fe93c112e61db44db897307fa25ec1fc83ed12ef00c44af894d065625da4bec1a703363d124bdc031003601cc12b971092ef00c44af89b3131625bc17dc29305f51ede3db8a0492eb59bc328497389b62712433c2490ea91ede3148625142119b63c7866c8edb1a9436786f48e13407c7b781a72181136e29887090a62136c433876d136e00c4037807306a61b243da803b007e1edc4a6832b161e262c4b78421301a49c487b47b78a62136c433803100de01cc1a986c9007600fc35996ff240a0b741f6898b051a53344b7476d93761db448d88bb09b6219c42785310d9226dc4d7868f0c521b9c19587b712991db63b685309293068484f482f807e0104bb986010d1a5a7a26dc82f07da136a417c531105e1b24433982b07f2262cc06896e905f20bc26dc4db30562702490c6a5117b1ce43d6482f89b620bc4e0486789b62702429c4bf154120be1f685310d920ff41fc894b052653344a447b7806201bc03983fd06a65bfa3c6c7352e291bde20586f68edb493c4b74709882225ba37bc2930ded136e4c384db12dd14c6018895e89b7136c15687530e6a00c401e803f12be262c20897af2342245c1f697aa89b70d6420387530e6a60944d343c78d76104c99c401d8d4e0072018c70900620f1c54e89c9052a261c298896f136e262c4e08c610fa2136a384c3c707fa20ba26dc78d007600fc62d928f07da53d44cd43c7930e14c44a6896f0f1a1c244e084db13160d7c1e38e0112725a844d38177133e16fc279899c878f00c4298894d12de261c3c687091382136c4c58f8b07da01bc03989b706aa59cc2098939108e0f1a26dc75309b51c264a68031161e262c38483ef12511c26018896f161e262c1ac8531080e261c3c68753129a1c24c068cff0a3e1aec36389a30eda26dc3db899c8f1b1cdc39a89af109e) (ReplayFast.packedGroup 6 0x25da0c1ca5b1446060c5384bd19f6207445e84fb19f62075c82543b382a20eca8eed1ab1ba947560f393d6a3975bec39451a18eb61ce48d087bb0cde54ba8d0cbb1234146e61168daea367519410a51a584da09c487d51a18e721d6cb238780929325247bc4a8187562a028cdc5ab14e1461e2d48a98a30b1a943d65177849231da639c35f18e6296a88cca510806291288aca7b21ef0eac5364c7398e61c6c87b8a510806550c52250f794a2101c53f50f38922146286dc14503e131ce6398a23080a2942639c35f14b510566398414a1a3312446d8bf09ccb1d7473250c19b2a488285bc5db213705bc07f8980a11b0a542f186af0d15256e28a821706b2101c4ad436f855a0dba815d22f249d21d608793ce802f012c00b445f885621c443a945908bd4096571900995e6401e2dd8ae48137025404d8322892b134ca12438f81f61244ae942b984460e3c02784950bee439c15c8d952b4d4016082959c9fef05c42c24ff59fee42240d38f48896b111444284b49ae3436c81a819b215131c6114825a98cf100c52c49e1825e27840da81bd1f692a6e54d85bb1549305e3a9874f0ea2305a632cc650b4a31c258bc0f301050496814900f1ffe3ce480c8fef033a0492531cb1714c605ec6334b1782f2060c5524b0d962e2c345968d710b7a35fa7d1c0a50d2a128490497269f17222425b4f67809e09f40414b19963240427b2c7af1eb74ae42cd4bb98d7e1af435c8bb89eb313f427b80829ac719d4337804b00a213b258cc75f0aa63cbc3be846f25d52c365868d6316312c362e18b0c9ea70cac3eb4ee9ab0e170c2e58a84950716ec2df8a829a17342c7ac90d1035a401a685cd0b03523ba247dc359052223ea79ec41114890ace15985ed16b13c9e1f78f26962f2c5c2db85b10b5635aa58bcf3d164a169458b4f3d8b5e16a45854f2f8ebe5e743be44518cee19bc2284d21807200dc0198f648e8334843a04f2dab6256cc0cb4efb810201f42c247419df61d046bf4f2785221a843364f1d862642b43454efd855a0d7c1fc96169a17342c8154ef986c2090a77ac2e50c0a09249b18fcb25c2037c06e909b004601dc0788141217a06d48324eefac2a318229bc74b118a22bc9d386090a6e1daa1f2c36703160f92774d00703563cba75bc66d0e0a5c7a75ac07f26b52136873884d23812f4e14182890715199e3498666909b18d4bf348498b4a362a413c6c10d762f4a005c0e7109a212441387eb11ca002c0614eb1852a60e2753c28505020b6274cd309070d3a36265844e858303ec1608de7812657da6abc03301d64992594c1530ae6379c037489391262e7a45fc5a9173d224e5cd8893174216a46ab8bac912717ac449985b172d224e5d18b9b0c525b4c90585fd117e224c59481a11489355e2d285ab0b4e2e745628b992b9e106c5bf83ab171d0efe1df8d5716fd3a1e643832b172d3a0e2f1873b0e5127ee45488ad100b49fc4fd424b84ca20143f780c30012002c1254e7d88364d7a73dc0e32e822a7273cc1f5280a07ca738c27f070d39ae24584e52c71399639c86391d065d34951877d092e05cc01f42fd83020bf2731c9210b3921b643697069cbb19bc3dd4e578d7e535272ac15f2ae9394e25094e1257939268cd95c69c8f126428c46138c264702721c32b2da138f63c7949a9c7712a421c41258732049271cc75b0f0138ce32086169c5f124407d85129c47106c4594e1b841a083c04143c587e60f1270cc1cb02a20e5c09995cb23b538561cc93d492ab03ac13289551d19384e12e825f010200b42394017802e4842708c01725a131ce00b8c72966b005c59a4e0d802e484a701c0172229344600b8d109c03005cae64dfd802e4e5a6fdc01729a137ae00b98289bc3005cc0e4ddf802e5c326ecc0172ff111b600b846c9b9b005c8dc4dc5802e4a826e1c017254917e600b85f8832b005c0ca4dbd802e46ca6ddc017234936e600b93929b67005c9f94daf802e43ca6d0c017223110de00b843692c7005c4b14a13802e284a46ac01711a9367e00b924c9b2b005c91c4d81802e48b26b9c01723bd290600b91d4805f005c0174083802e020a51ec7970325272eb3d89ca943b28f452085c11439272e07f966f03c2272c2118e1f1421272e15681e123ae0f6410a82110b02272c3c0433b82a24e5419d4d6988fa202a34bc6cf2ecd0e6e34b872f266a0e6c9254d618f2a5f2a6afc7230e321c7c38898069a93005c24b92809a8f4aa40ea81c320bd04ce0a8813291ff1d7c47f49918d265d12467c6bf119d19764c8943084df056c32e412582160492119c26f046534be1af925a8c5f00dc31747418b9a1d022f0c72f0bc1302e9a48c0a9a470fcc69749dd8e6627722a0c2ad0a81341e38f8212882b1e5c7244259882a096267fc49929cd337e0b19388905b1264a41426384c620b2594c737165117f634c85fc98ef1cb4bb04855880621522f9c6990be526ee39789ba92db03d44b64c6388fa3ba2373c35f0dcd309e13195f896571d6cb6b4b0f80f64b02550c52330252a7607191ca94230ab49ab4a0f855a4cf21c3c2ad070d0e36156838c87130ab41c44a0d83be53ca504c16b02da1e12502c7912d3127f615691dc93f71e44b7c49e3855a5022467c695119d1d263a494c493bb1e2cc0a47bd8d721ef24e4c2ad2d3527161568e329383)))) (q (q (ReplayFast.packedGroup 6 0x45c6242848122e156f60aa815b205156ce2d0884f298a4aec4f055a9a3d656a2ad8c1c120a5539e2c0857f29cd55d6859904703423e62ab9d1eb2bd9558e1f783f316c13e9e7d390d6aac317e41c652dfa5be43c2aafcf9b21e2069c824555981ca03a47925551a6aa46d2762cec5217b069c7bc424ba1923f04510905f049642f2510d0cf20be0e6485e4a1f946a289c50f83ab144151dea3b8ecd9d9a411aa9ec22704ad54ce40d881d0fd63a2c9fd89291e4954a60cd81a9214d3e1e35a82c30d1525f64be8f86958f1ae435f8ac69e3703b478d4ecda1de066c8594125824a54a476655318342068c7c2552f8d6a0b7aa94c125033654960d38f50aa3319bcc19551181ce092aa87c3a10732453aa83d07720ca0e5483754f5858e5d1aa79d41f1f31539e01e806b06a5538639c87aea9bb3f3c83381c92139265e4cb90b2a9a30c2c8e94f5fa1de458c0cf90b29ebb3d7c7ae90d2a99f01b4034858aa9933ad42c554c5944a28ac2dc8a28a96f053c7cc91391fcd529615683770efd526e789821297a30b2cb6a41bd97a206ec7db81bd20a5246648c9146a90b125c28c54838e52500e1b4877e9d3b3edc7a8913920a5280e0438e9c81e703cc01e484f940643ba417c84f105e500c8995479aec60ffa85fd0230336427a80ec3111f1d3db693c94ae9e5742fc7b68f2b0356407285fd0bf1eaa06b48005477946228a45138a25260a28d28fdc15112553db60d381a91ed938568108e1520cd02de04780b6813f12ac04f4ff386be1f3a7afcf5f1f0206748524f5f833e47ea638d1c118e20e2a6fbcdf71ebd25f67f9897d033a3caaa32ca6b0b8e29baa27c2a501b54f969f28f9ea88319c434084d69df33be41c45435a01a50b65388a6b0b7229ba909d4f907ca484a77ccef9070950761ec83fea81328ec1958a44a8070bdc8864909921232c29fac795286e5e1c20d81909b031c943918d80a7e7068c84750918bf20e2282ed05d039a42425fbcbf719554da6a8081f49c2b44a470a910c85ab0e241c2872505a940be53d8a7d1b4e29da495c399049501ce49580729e6b020479a4ff186c20e2a7d8c07b00ee16227a3c49b0caa3cd603e858893c33ec44f0904e95b351249e1858894370b347a34a0394363ff40ce8f3491e323c45018ad92f0a3fc27f9c97d1fe53e0e5118f3795aa0fcc5784df79e6e3e0c0d3902e9b6b0204a3b4db18cde19fc33c836f05b921164228db71bee36c40cd8db4a3f706ac7a74f5d9eba0694847484f909e20ba8b0caeb0c462ba2876c37f05b941160ad91fa85c319c434182e0945f50dc1ec97f68bc341145188a2f145228942f08a34a08b43b48b081a920894c6633a9368a1ab19bcbf4500da1aa403480550d5ade206ac0d48f34a01b4c647ae4fed883607e27afd0d5201a06b47af4ab18dc62ac27f5cfed1fd52ad63ca8167292d2ac65588ab485a7123423b42bf857e0b4a9f4c62715d54f960d38f22a7bb57040fc53d7a7ae2d7a449c89317454f5e5a1968916954cf699e8b5e85ab0b54aff48338cea20ca347c6910d1e33929e8cc430c4631029e0d3a106562d7a9d3cb9906562d3a9d0c32b16862d6c7848b4aa6e7311c6758bef1752100ca53507f9972325c2dc8cc6a0f30554933505182ce5702801c7e72c053cc601a803900663cc27f5d3731fd605448014ab9957255646714b31958a0cac55f4b2f8376070482847e38fc62cc43138b2ea0c341e483f85ed20c14e5e1cb83a122211f8e31487e29b03047c6c04ab98c522ae2979c0ef011a4bcca094fa5808a3e9289ec30306993fb60aa8feca273021c0de91ef245e2074195950e818f021c01987dd018e1f9c19580a6a26f44dc89c847d227944de2428481226d4e560708518818f25bc3f580c69f4b011c0218fa4a727013c13c8082a713010c7d64d479a8e3f7486f81bd20ed4de633b829d052a4e3a1dac27507694dce0ab8155029a41529b8cec31d7e1ca258bc04b162d4d7e0278082a4d7042c935535b9fa2507c7bc535784fe0a141c2501f9b3e46a278fcf1f1f72038c7aa4fed82b6053c7f6501b883a07e280ac24307153e7613f828507153c7e07480e51e3d3b1680a901b203e3e74762534b95de18a45744a058eb228127ced01505ee3e7299ec32b1751253e4b0832b129d4ce6138939506694ca63b291c0a61305541004f1b81ce03ac78d5301820a04da97cc2f113e14bceaa180daa5b703b496d52dfa10606f47f44e9d818a1fac74e52db81ce3f02969c04927d14b465ab832b17414b0607a90f2876b121c1da52bd81f61462954c1eb0b0d38660858e18a54b0efc5d646af8d5e467639d919ca54316bc2d28aaca503011401a87cb24fb20042c2853511dd49c647793d3286949be246854902ce162a935c3972c0d496e38f871502c605c42aa524d8b4e16cc66850fd83d64e0a317c15f0c5d0dce15683730e5143e687c912904d643f287cc26d04e243e291cd11304ca44aa8fac22323e948be1009293018548b6183827904ad48ae2158184a44f05341cb801b2443572c1d75213a6e600ba39fc73f0d565ac496748f1940606ac47852119a322ffc68d957d17653ca617396e695b3068c0d28f289407280c56c520da3be5bca902c43900ce0dbc2fc8603013e4c5433f82a12949092e176824aa3bf06740cd8f389f6306ec5e8497789ba) (q (ReplayFast.packedGroup 6 0x56d4371857b28da4a5407f850f2f2654843bb84b100ce1d7c0d983ed1cba210c94f91df249a4fca72ec6e30a1e12c494a80ff01c215eca3695b50a6a06cc72e5533a0d25496a0d90229cbb5e4c72e8fce9c27185470955218ebe51daa7ac0f5252953ce2a581f8a9cf31cc394539b8f2e4e6a94fc79707b62cd439448338d6a20cc26b5021a49a53127e7cf7720ce3f3c8109603253e23baa68d4d111dd4b4637192d11b5216a490354dd91de200440d9308a9a3200c4038e8b0fe25e7c1958a9ca99329fc53585b314e55316b3f8ca0a96f28bc36c8420849743247e080e7049551de156877ea86b0e5c1ca9062a5f33f047b092f921bd3a7674e953304013fbe81e903f1fde14fc631541f9f82507c7b043fb8f2650dc047960f07f6065a9c3c37f0426283c3398687270d50b67c391c8a7e753cc7f34a83a7e62a0c54285c515314fce5518aad0b722a32950c19b1c99461e53f8a7121a716ec537433fac0207ca19ec33f067a020a114c6df2ca6407c114832095372a6c55792a115452a6e54d92a1230d3ff686993f32016067c7fe53f3a1a606a49f950d3a05a434c0cd90a4a7673b7c0cf8e4ca5bf50c412f8361070d47fe0aa9026a3fb069c6e551df99ba2d5c61f973117cd44e67cf8f2303423ed27a3cb7d2126073482f4e5da96e43ba70ac0f525f92df60dd95b0965f43bc7cc819d216508fe0878196823b08fc08e816d2ccd1ec6a9094868f5f1ebc3d8870b1cb92b661f882fa8bc305b4a2642cf829e44e211fd2c7023a19e43ad87950425047608e81672cce04740b387950eb64b1c0a28679055a046208ec23f023a133c16744e9893647f208ec11d059e5664371811d26460b3c7a385e1047e385456c84e9165e132c4f092df01f24c8cb0794f515710b3e11f8e1501f21e541678b7c8bc304742f09599047e385407c87950bc20b3e8f487170db60b3a2f0c11d047e385456c84e92646157437191ff1e8e477c26591ad01f2583ca7a87e30bc1477e2748ad9023a477a8ffce1516fb1b8c5be4f35838a07047d74e159e6a08fc37191ff099e38528ffcf35047e4c8c07d849723fe0b4c27184e51d2a566405a51ff847e03ec27493230f2a125c8ff91e90db61c5ca4a8da31d2a02d28ffc497047e3cd456c80fb09d24c8c37194130a263d1ca6251dfa64651da79ad1eb047e1b8c08e84cf2b91360685f90c8823b08fc6c092c70cf21d6c274808f0322064c08e8a0e9b032b648f58ecd28592b6611f80f702e20844274c6e328c250d46c08ad909d136060b994351e6a0eea274cd81299247fc11f93b323be534499184a709d21caca6154d18dc647fc99194351e8e4ecca30823f05a654dc26794c4a99308fc9d9946103e654dc8f4871b0711360611f91ff286a3604a1e93b323be1b8c9918f4728c2512439585832986165c2789537298b132c4bb544987fe0b441c551dfa8c2106c8ef8fec9b034ecc8ff9461047e1e540f9804b2a6e02346c086db094e3e1cac25435847e47ac9d994612a6e07cc9c5841b286925de823918121de45147f3908122f245c40768976a86b08fc04792c70cf21d6c3ca8197055a50da9d9d5b7047e1b8c8f584970bb251b28ffc23f2b7e08fc9d980fb23fd4ecead495b6a3ff50940f951dfab7254da1c1c38322112ad607480a8847f08fc8ff8ab509e250b211fd1df047e160c2e99792a3a742cc84081b521dd355e2408d569f63417c0eb8fc096fb125c5be4b2fa9a24b0c8e94ab5956a4d94371823f1c2a477c55a93230aba3ec47a38b2ea05f369c5fb4b2fa3d21c2cadc932327664d54766902f260e2cba82ecf1d1f1d2cbe5588a23165e41729d9c7af27654f0687794b722894ece806902ea5ef125ca644fb18dc608fc24b8fb10a2547fe11f8582a2870a2c3df4ab5956a08fc8ef86e31f62160c991855d092e174c289900d23d240bc38587ae956b0fb411f86e328c22b649918f471f62160c2ae84970ba6144cadc841b156a40bc9838a452cda2ac49e09142956b08fc8f495b908361c2c8ef86e326463b343959709298613a433a94f71569477e11f95b68f6f1edc86b4f1f9e3e05cc1c44f1f87123b5697b838c9c2b125c2e994c8956b1b8c3268ab9230117de76a857fa3be54947ff443188365b5c145c7c10e364eca11fc28b076e05cc963823f23d61b8c21895d31e3e124c2c284c71b9a40344964431847e47ac37195a908610a2e8f5823f258e0ab41c286e30eb61dfc991849b050619442fb8f1f27162844964841f048219e455a91ff051610c6ae49434851706cc371834d1fee078410785d512c6253caba8e14847f1b8c8f592c70eb619e42bf8f1f25924c8ca24834d298a1604b1483ff141e0d7c21885272a9600a4010825f1b9a2f4c1db823f0515531637191eb2ba1512637191eb258e1d6c156857f1e3e124c33f866f26464b248ea93c30b0a141ca734a1d9e82069c7f7457fa3d64b243719449258e19fc33791eb0eb64c8c3718a1d2ae615fc8ea83ff2b9246328eac2ad05ba0dd411e82410ca21dfa50ed1eb25924e2c1ec83f908360fdc9b295732b664e2c20d936523d64b248ea85d52aea2914a628a1d06565372aeec1ed25c13c7ea8c85d32ba13c6e78d8f1eaba71764ae8d1ab252957362508018ab9706ac0d48f38a89351245be55c98ba6143aa5bd4b7210157060aa814f1fdd) (ReplayFast.packedGroup 6 0x44c3af94a50dc615ec953857f0a6a4f3c7d884b128fd3ec67d891cd029e5276100949b903620744008e8b2b4a04d2a3fd48501ea07caa36c14f04014f3e2bf8a22a39b414cae091cc9f633d047d88f50a39b24a482dce8b2c993ec60a7810b017e04d24bdc10b12f5397e82d8e3703a6397a591cb231671044e78981129e6b3cd47d84335954a0cd257dc115279d099666c9349194d044e132811302ce555a4bbd0ef03824202089c265092e553c1328113092e085437195ad2566163428c84a700fa473478a946f292a13447c386d709c619544bb4aafa2da42040ea8fe6954b267455785c3154926762d585b71559260e4c18afb133a2c0a4b9c0e512e54b7e9b192dea46709e4919542d8f1e5db247dc40511f54fce04e81969ccb1a947324e438d2a390a32ec04f0cb925ee0a7897a92df010c4b7497584da25d29c2c14d27091ec607b87b0a60305349804e8d89223a32946c4a92fc1341e38c8d069c231d7c9464aa180963842256c4ad15414f0635f97129c4b125c01f488da61e3892374c035111909a634986e8849f09a4127497f81d225fa479c73111e508c6136823092b31e3c4ac51898d7246226f0c7651bc1425e7a882af212d4e1e73781bb1ca14a8687781bb216506de7f390ef036e42ca82dc1bb038e39127e7ce07254239a26e4d05b038e070483a42659e2a3c4c13286e31b921deca3781130afa4aac3af853504264be48779047228a460484091732b8200d41398485200a200407680450f95372678986e31b924ab428782650f2a1de43bd875f0af6520c29189072a320dd42294dc984ca0ddc78a8dc9022615f495582650ef615ec97c97931f3243bc8239145230203a40aa827321023f3c0e0928109ca12048bc52f98ef228e26e4c1130afa4aac13283770fe50996789875f04ca3c541094a2d833a3722515c1c51f69267e5128a2b0b4e28b2137cafb133a267a132c2ad0ebe15f42bd81130dc61dfc13780fb28de4af4260946d09a23d9c55084d91e2645cc89291451e2a00e413294951f0e58f49e0426f822615f495586e3239a09bc28751cda55a5e4c53f91c3944646462e18a7084df044c3af857d2556473437194f5232212c4137939b0a8a4be28c8c4b1032609ba31dc5a715c9096631d82590812312a7c3c093285935be3c98a398afa464219aca2b145a16a451c411382260ddc19a4543a1d256048724335822605cc8e18335022605cc1db8016866b4ac408981730dc6125c2c687750ef20cd407d946f257a1304a368d7315424ab42a196bf011e50f48de82c3045a59d441981f92d660454017483387b210822a1c1f703e615142a4813f07aa489a19ac6e3022605cc24b858d0a861de43bd8775066a20cc0f585452f2645b478a8f1329cd20ce0d986e30a6a07e41ec941d06ea1cac22988330a1e13645fe45438ef21dec3ba879313da1eac6b7866f0cea143c276854329050cd60b984970b1a3c54789833491ff0da447f433586d223fc0f94113866a044c3718497257a13047c3946c866b4e1c19a84970b1a05c45015387822651449c353c1a7e6411c8aa91451fce45e49e09172a70f1d7c2bd81130dc64e1c8f4946ca8e7337464a85bf19894e1e2bd81130dc64af4260946d270e3e1e27395851e2a3c4c7c353878dc615ec089946d257a1d7c19a81f703e615142a49386a7e701240218fe0a783055c0738d68a70f13042768679308a283c2104a03940607ca913c04d03de08a427686790e51475678a949a8fcb1e4c10941138fca0cd43718497022658fca4280f50d0b55240f943d58cf61a14276422987aa08a4c1641138fca475424b816d0b1a1d7c8e6816d025a044c9c351d5892e1e4c0b6858d0ebe084c8e6d67928811f9619a92b10fca4ab442791b994e629c42d48a7e8fcb1b8c8dc94f50a1e12c4137cf1b216643bc8238fe722aa3e64aef87e504dd46e624b8d4f81fe145a605c4e107ae108219ac1b3066a07b40f495b5208e45548a2908122da09c491347f3af26532219ac6e32b6a0cd43b19795120e47a41ec866f0fe650f4a24918d25651fce19a876323d21b8c9598335120e19fc33797950ec64c8c371857b231a4754a0e4335ab6a0cd4ad687f3011e583c8e682c32b5a583c154942522aa451488482711baa3c548238f1303661b8c29a90ef18164acca3794451406138c4bb4c0bacd620540b385eb210208dc08294192a3d280e09e9556908733646058d4e8fe756d40d985350fe6136442181dd17f9210e50187f3866a1b8c9594335a782514442140c981ce03243f983349087210c9e081dd09b256d40d9853517f90f6e3cb818d07ba0f6c59a91b929392ff67cc90471fce2ff484053c18dc6210c9e095b527e650f4a249145108e0fdc96853f39086280eada8a02a7831d7c3c992a3260e46346b7866f0ce219d433b84ed28fe11bc98a4a039e3613640d9979321de3f9c7cc95bd14054be6bc98fcf9e364f025fece4911dd210e2bd95b503661b8c94a850f28da038407f84b12f26210c1548fcf03d6152494f92f92b7a08045fe881d1d1602b479282f11f194a7ea39935a9f9f210c15486e30a1e12c494a80ff01c215eca3695b5036614d40fc83d91f9e0b942104fcf9fd65e4c7e78bfd1f8227c47b04bfd84022ff440d82710fd63df454e8fd49f9f5e4c7e74e5da26a41a41cb912a9087))) (q (ReplayFast.packedGroup 6 0x5c273879305060f6cbc340ab81560802198d02907664062196d0bd2045093608980030dc616743c987a9015d048e3af86e30f264812057c1f503e653d495680d5181502ae40d881d10023a2c055960329363eba055cf3911de3d02001c07300021ddc3bd857d0ebe126c08986e301564a9c266832d0006194400b80af147a031cb2186110db2515c2ce93550326483c09240af822600043bb81231e8e000405580030dc6126c2be8651015e4c8c4c140afa48a13d47b3400382261d7c0008777065a1334371849b254e1dec141945b000628f40638095015e590c36f945704fa4d54092cfeb1e6a288c1258b311d89000e08986e328b6000426c827d00f201ac3af8777065a126c95384b10ef616743c98a39049a3c6c7f5812500050cb63f2859c8417082c71b81d11bb5082e0dd81c51bad02ae05584cf022502ae0008777022602ac091cd6f0b3902ae00086470afa005c79a80010c8e15f400b8f1b0d5a1ddc08984c70c06126c31b80ab02461dec4cf820b0b3a55449c589828417470409241238ebe55c4683802b1311031e51e96b881570004323857d0936005c27a808300233cd449e4009a192403c7b0905f29a23f02001c1bd024500060018113092e553c37192a70a6a56b4959947d0b1a146426c8167099a131c00481b30156280c78d81f907b200442ce87930f4e00042a384e32f0d02ae00180090dc64acc0d98113092e56b428c84c7099a16340b393af09b251f4aa792a70a6a139c2728abb2e7e031c105859d0f2613841ee97f70206004450e80ab2a3e201c43f8fef18c6069c7c840118022417a105c57f00223cea063cab1018d002608986e3092e000cad68519098e12c42c6816702e601a403e92b3275e1364a3e954f254e0024196859d259e4d546a3820a865b1b8c24b8113254e000ca3e954f2b5a4acc2c6807d00d205cc0b380090a32131c25893af09b2167496781bd04171f8c10590f08013125c28c84c7099a09340048a3d25fa1c6c27093790715093627384c7095a13342ce879309c23e3c04b829d1b5e00bc1b1811e82473c6c9ad8e9d283d031e8a3908321e2412407694dc815b200440d923c80e7166c089400f8b3a044a001d2b10afa1d7c2bd81130dc614d400185450a92003c06394a50dc64a9c25884c700e63c6c87089271ec2403c87890c921d243947e0827309ba018c2a1845f0246400a039c01704c21b8ca7a84d921c2249c7b0900f21e2432487490e50a8603ac22f80730fce055c09190cf015a0a0485c40c7a90a143c07a83d51e8a168a031c0490fb2018c4398883049901ce0248d68801f1b8c2bd8113254e000c2a4875f294a14d400794850a1e038407a84d907aa01cc00081b325f24a8c2d14001818e00047bc913f22760cb47e840c79f3645ec8ba832d1fd10006798917104e6031c00081551e7240f47d0832d98c6021c3fa80c4800300143ee80010f961fbc43c80c518c63f7a063c005207e3e4c0558fe302aa031a105cf9b209220ec7f440738a920f542a2875f2ef21ceca018e82801f1b8c2bd8113254e000c2a4875f294a14d425884cd098e003c0d9832d066211241058ec3038a071c7e88073226911260d98f19038a071c7f4807322dd082e8b8820a86630554ade8e0b25f1082e13980ed00923cc4a2587cb0fb2207c3f3887910e609347c8903d034e082c05485b500010cb60d98f01038a071c7f1916700e753d407a84e720b9003e371857b02264a9c3af94a5098e3cc425880030a9215f400790231ef244fc89d913702aa069c0748049253e53d400b84d904c2202a007c75f294a131c79885490afa003c7cd904922f645d40aa81a7009211f4c178261065a0cc400b89f11fd1003e07684c70ebe529479884b10a9214d48b8827300e6003c05580490f961f6443c8873049a3e440d3903c849b10aca2c8460815740fc0d38f9280e70554ade8e0b11fd003e13980ed00e5000e089875f294a15ec371853516fa000c82f92a70b36131c0078011924e01147b0900f21e24324872814d11de09cc075919480072df43af81130dc6166c001800f83663cd4004ca3d099a53d4273809509c225b41ee855b0e225cda001c1130dc6166c2bd92a70ebe529429a80030012408c7bc81a72a65002626684c7233a15ec3af94a50afa14d4076814f09621b8c95380091f3641240d3949c801303b40a780450dc64a9c2638f31096209cc3f48f731e7240f424287db0fb21f2c41a8e8b10e6200409a8009001e0044055957908920aa419590130c46439c12690189ee7053c02288ef034e201cafd8f908fd303b40a786e3254e12c426387e9293a3ce23f4c27301da053c47792811002121440d91ef1f21000ea5295c11e8241a407494a50dc6420c50e8273000620848f7400380661fc4969907d0006143c73584d92b8e3eba001c7e9006612c426380a920f6000cafd4f458e72520a5bec1130ebe52942be857b0a6a2df482f8f470dc64a9c7a28f55210a40044778803100e3a2c3f8887f1ee6038478d9395252a131c26c84e52186318c8624f73abbe12c4a42850f01ea1364ac98fb89e8b424c7b080eb124e3d8480790f111de05341398803100e4a049698e8b090a43a4aef964121c92df65be86e30af6044c95385351f62038407480ed1e364a5428c8f411e8a136427284c702163dcc9158f709f63) (q (ReplayFast.packedGroup 6 0x3e659836f2d2e003c22184490b35003eb4b83db06de0fdc3af857b07da283c22493250f1229fc67d8cd1191a339c294800e89ab07e41ec81f288c3343c34e860d1216223c297843b088a1e246c94439876e020a1edc36f07b6118426a84430b363314279843889ab0dbc1ed84430b3613cc81043db88c20dbc1f683ff1c660f6c6588c3919521ccc37f8be087b70dbc1ff8e3307da0f6c66d8a73198a334c3ce852928e613cc64043db87b611861b7846108bd125636884ff1c061bd2230c44319ba33442cd84f32ded117e1f683ff19f638cc673879d196633ec66e8a7f19a214a42d397d0889313cc65044398b7e32521fdc04d03e50f6e1f685a9199e30f439a86ff17c90ece000983e86df0004c1f800119e90d4e88385091c0500f617894da801f4f1c3ce8b588003000401e92e92536364421d86e31e2e2fd4aad929b0bc61794387800f066201446aa8a0686170a4c33642cd96221eaa079c04b01e5093630d8988843305c410c42298c9e56b493a858c82271a4437b40638b3a1fca01ec0010dc6125ca38886f094e00f43c986b100c6139c50d913c80c71b8c000849710de51c4253803d00c60404089849702760cc42c6411380d601448d4835280c7193c9d193c2807b00f4a5986e30002125c4378229022651c4253810107da018c02584e509ce2aec185833109d21634371864f059a478c50d96a903263c649c387e280c71b8c24b886f2b9e52cc6a39471094e093403143318ebe15f4712430b8eca4914a7d830706a5018e031832903922bc2126c46f0dae13b201ec6e30002125c43782290226093406a93c3007a1632126d2b103f108a695886e30002125c43781012466491408983290616093495683ed1e6a08a2185c6e30002125c43792b1022651c4253830b0b3a07cc8cf84e7069a3c5450d430b8dc6000424b947110de129c1ec941d2b6a0b14185817327860e2c390949286170ab495684970b1a1d7c712842100a26112126c30b1d66139cac5962e8453018c59181c98d2258ac614403d8ebe040424b804b007904ee39c858c822700040b3804d0a9636f40808497032a51dc2c6403d89ca2aec01e40638d761ae459b405383a23eea007c7170e1e3a443bf40018226000438b800f092e04ec37192a71b224ac40318f171b9e39b473984851c62011470480531b2200e4ae081a70382499a09dd4a52a9d018e000800f02264ac43718497254e364401c96790cf21a0429a93432a9252842588ebf1e2e39b47048eff01da39cc8b8815500c5003e00087250dc627949bf93210936020c00795b517a5003e00780010dc6126c99089e51ece19e40e4821b0e2e1c8c34189070ab603441fc813b037a0c840f98ae5040f16a493041c98002003cab4849b0dc627949908f670bc619e426a86832a92241c10d81c92b0a0c849688ebe83932114092d3371475034e81b82eb05e23f2a063c1d903b63eba000d2b1000102be81c8f8d034242aa055c949204501ce00180730396073c7d740739f6e075482940039fba41dc0e490aa800301cc001800102261b8c055849b2b5a59ac40a9425092a46f4b07807d02ce1ab430182c30caa1c2c38687110c1e1312055c1130b3601cc08980ab147a1b8c0008003093659ac03e86550eca059c0b988152a9e1ab42ce87a7018e4d540c980952c86483c36c8611024902ae089859b00061b8c000849b2cd601f432a93230eca059c03488152b5a044c03986ad0b3a1e4c3d3943701561ab446581971bf60f748f0948f2f4902ae3b283d9296d01ce37180010006126cb35807d0caa1d940b388152b5a01cc9599485282e491436b86ad0156156c38f901d23c102ae00186e3256656b4a428001093659ac03e86550dae505c6cc407380e6000c37180010156205408986ad0b3a1e4c05740ab8002000c1034009877e25a495240038dc6000424d8113254e044c2cd80010006002405581eb0ebe1ddc2a28113027e152406990c92f2a08a2069c0010006002405581eb2f2a044c09f85490a8a1ddc3af80d304534e6c9f983ed099a16743c997871b62477c92692d1308a5312069c4b10156000c00481e90a9255240d9832d253d02ae05586e301a6048e07a948481a702ac0018009027e15240898545009a00043bb86e303ee57243af92ad07aa08a439440ab8006034c0fb80090a92044c2a280010eee126c3af86e3099a12fc263859d0156180c09192ad26464b52091c75f0f261ca409f86e3244e048c28b40d38002000c004813f0a92044c2a2804d0eee1d7c371859d0f261ea439484bf098e53d4270843901a608ac01740ab8f260dba004c1130012093400080030eee1d7c05581f907b2023c2ce87932e4502ae0898009049a00043bb875f01de0fec2ce40098226166c37181130002000c1268331096256d40d9853501560022198c3b329e902ae08980010ef60934ada8feb00061ddc3af87670dc614d40558a1d07b653d40fc83d90dc6516ca7a95b5065a13340d9859d0f2650dc5178197004a0cc4a2383170c221b82198c0ed06610f6e26687770ebe4ab41d981f907b216743c98a2f0dbe1082198c331034e3df47b5892b1e4902ae25880010ef6044c12695b51fd6000c0d986e30a6a0f6ca7a8f1b01550f6e25895b5036614d426c83b326b603b405543b3893615f427a8f67099a1ddc3af804b0b3a) (ReplayFast.packedGroup 6 0x38ce6558caf1bf71cb4be794d718b5376e64c8c9d191e36c62b08da69b5b0fcc3b092852a8610046cd97531ad332bc6b48b9a9b371d84aa1869117de2dfc3968c5b1cae0ab4310862907862fa26cccc9b0b72332a6bfd38b080235fc2dc8be52ea632926bfcc8f2ea62f7a68fc5bb192531765f68cad080e5d4a628cd7f198633046288d650b7e349a628cd1f18ba16fc6284d1f9a3e16fc69f8c15080e1e326b7c65f1829347e1f98c011a3e101c3a981811add256e482895b17c535fe6bf8ca10b7233426c9c5bb199d363664f85b9199d362661b85b9187935fe2dd85c5192535be34886bb243e4c5c48b86fb285d231e34e88c69ad31a4439695169723245c3e68b909a97352c13248dd91ba5b9a6a5d2af23d6352a6acd66f04c914deabe88dd1c850e4eb9c83930a6d352e65b8cc50b72325269ec6d72d9934e638d87809a1f5d2c66a4415894e1052669d15f0a7641ca640c9cf17cd1d5676c875487a31e441e84c758a425eca632d27b2719317e3c587350a3a4db49fe4c318e6a1ccc6a54c2f89764bd2612c29f2ddd30667798e66981737fc72d4bcba062435c0cd90a6979340cc8644bc18e36525a5d7c5b91a712df69068ff496f70ffc1b0823907152db621097a4925724ac8b14b39a7ba07da59bc2a306ca08b2599c0e723f5033690080cc965b0ab41c48b258e361dfa591c7110e321dfa58bd16d210245548a28e1921652c46500908903b2412a425c08710952c0e1338271221d2bd6aac80e31f812b0e24795771ecd2ae655c8ce1186233c255ec07f00ee145a558d6af1ab20a1c3c14a9786f20b62533c70f0e2e1e0a52cc4912c9128f6a4483df054a047c01746f1a15a1bc437696309473173c8494a1d8542027a50ad3c30dbe285212cc259077e2bca50dc4f30da2570c22a4a1580fa04041aa93c328be3ad2503d16327fe4512501c1010de6391a500c1cd03a6415a0e7d0931f82073c86f4133872e04ca4fec08f047d15ce29c847f0ae527c631489fc93db4a4c9fd49e58e665c524cfc153133d261607d89852cd1267e0af90549327056c0a7906a931331cc1c44985a65a511229ed17d210214f48bc496986f631924a4d0ef03563e62495d0ef0352411a493c6df211923fe07d9424876b057c1da456982a24162153c2a70ad2157c5e542a7978215945df422b975e0a9c115838691db09eca9e48cb8cee0c82437c5af1b39205640a8ca30ad232fa436c5a51879218e98a8e46907732fc5e48ca2902b15942af8cae9017101c52843c9879223aa21cc3b908711fd63fa956316960fd462447f594b628ec1f88a7c8fe70ee41db85028fd31c4438c877c8fcf380c3be45038a12140c04147e580fe612a3f1cb8f29562eaa3d3d33519711e2614b802e8cc308e433046ffa55e1b86877866d8b9e45f2323ccdb16ae0fd453943b387662af21a9c35319e1186e6788c752d1230ba308c0f5097e2b0c06d457f988a06046654543a7ca3efa22fcac913262b521fdc96b187a2f9432f8ccc87672a5c53383ab14b10d4e60c8cac843303d44c240f39f5e0bb483240638da213b201fcd89184a363201dc8ed1b59003e3af800f0e46356c01d800f13da15ec00786790e1e15f43af859b00c600fc1a94063801e19e448383b301a100ee007859d1e25003e00783f90075003e0318ca700c626b4007857b0afa03cc1ed966f00c633142ae806301e60fec2a183ed165a35fc6cd85c116f6147c39a8d3d278a242c447852f08761e246c9844509e6343a079c57f00c700ec1fc80632cde003c01d806307f6186c2ce875f0afa15ec10c861109e62f4426c87970ebe084c2be857b0a6a0ab4079845f17f9186e2ce803b0ebe0fec007857d0af608644c18611855a03cc4cc845f8f2e28e21fdc03b0f2e003c3af821329da15f43af857b141e0d7c7ce8545162e1352198c6cf2f19018e01d83f9001e018c10c800127322db2031c03b0a5200ec1fb803b001e018c198894b04f25aba031c00f00761e5c3af8331053e105c10994ed28f246b40314331869a003a01dc03b2cde0cc21b7c18110d90cc601d800f0af64ab4437403b87f6003c1b7803b088628540c987391ade15f43af857b01e606f449e833087f7003c1b7803b088628542be875f0af61ce407986a50f26117c3698343068a5e1c1fd808288bf003c2218a150afa1d7c2bd873901e61a943c9842103ee1bb4bc3403b86de003c2be857b07da117c1ff83410075183e1a18345010500ee16283db0076270c4c6896110c626c21edc3470692020a007c00f2cde0f6c2bfc00119ad14a620d9794892b0d4c2cd44619996169c64d43db801e0004b378ccb0b4e4ab464d400f8afa0dbc00783db08c214a466244618afa0dbc00783db0b52150a1edccb307da0f6c35284430b3613cc66e8461164a16d424a44618b56169c58143db99a2157428f83db1b362cb439a85c11a7a13cc23043db8b56147c2ae8b390e6a4eb4485888f0a5e169c1ed45438b862b9a294c5b715c913a62e18ade892b280424a8d3688bf117c1b743db88762c0c3c484f316662fec57a400f801e0f6cc1e444998be245a1edc3db07f2003c1ed836f089213a42948be7192a320466d88470e6a266c5d0452986de0f6c007844909d259fc42385290e6a16a463f8be513362e7a294c5a9199d13a6279967e8893136400785b328e5)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x1f343d34041a65e105c0204b89a65e105c2008bf917ca2e7c6658cc729d6246c020927b2cfa332230fc41701aa211c4a5932f08d7193c13c946b1671010636b875d2e9a5ba40c5818d0082187cb47846a80830fdc36b875d2e9a0d7ca188c590dce01041dc8f58900b1d44402446b88d600ba5b8c5bb19792dbe5f6924f174d2dae5f1924f17392d9e00e85951656106c9428b67265e51844598cc119e633dc6768ccf0b72189c5dd8b6f1c862384462957d180d2d9e2ca94610b2a007420d928516562d9c4598b7117122dac5d9c5b919392dc65b88cbc971316e464d4b71997e3244396981b121a22ec3488b9d197631dc794942c96d716e4348872d0f36243493d8b99193255f45ef4b67996a106c9428b2b192639f445983ed199633343968c5b121a49ec62f4b49850200c25a3c72d30352cee34e8b4c90734f7c9e493b716cd1c063108e428a4302e405d9585004601dc86d42fd99fa02945b5401d9a96007422482fd079a30ecb36946109f61b6c3dd870b261e4c8c62191eb188e311461e8bd9169630d45c78c390e62189c34986b90f1e148412484a100b70a3c380805a879b0bf462582fd18760f3417ecd4b0892007441c91eb05fa20ea47bcc151a7e0eac6b342fd8db61eec385930f0f821004991946123d659b427d88f703020bf41f78b5d16be2cf45a197fd16b50bf60c08b3b168e31d4456927f05fa4d9c5a14b47990e2f745cb8f0919092cee5af8c8915a633c247bd1eb11272f945b88ca4907311246a584fb11ee224c661470785220ad441c92530a2a1c1a449c8f71a96007422488932cda616c67a8b63191a2b4e34a8c750942029490448f79a96112427d8d4b003a1124449966d11ed27eeb448be091ef23dc2788181197a31f45a986bb12b7128479383ef07a1251e3018ba691ef16ec449c4fb1996334435d966d16aa0fbcc068be48df30cac5ce460391262ea2224c449187a30dc2dc8c3a889300746a5844928c2180c37c88f7128e0604ba888ad24fe256c1a986a524ba22cc38584010f5a0bf41f6836f26ce0a4cb368b3a92b75d44456927f030259bc9c592c7080219bc45e83ed06de4d9c1498b88928f332cb378b7117c91be63018c8f128e59bc64d4603a6465184371811d1772180c37c895b15a60604ba884a3115a27ec93f8b470756236c5d44b47aea222a493d8bef2cda2d24be78b4695a72b4c5b8c3ab19992b4e6118c1f260a30524adcca503022f84655895b2ffa16e45df495b8b72350a37cc6e30c064c8ca3086f9128f2f7c1d58c9c8eab0eac60146f99766345c68d8bff1b5a3462301d3230f261ce43ad92c72c5238e43be866f0cf251d445e92eb06d20dd48e58602889300746a5875512d61d5422496292cda348c37c8947196633440c08cf516c632343698e6505221a844ac8cee928f34dc68e8d0116e206041488c0906b25c7a37cd66d128e1af46a28cd103025d4425186f8928f34dc68e8d011f462dc245cc5bf07f51d56b3687551172171465a9751115a49fc5a9980f17c523de47b8ca28e870a443a148f78b723292463c6fb1911197e32f8c20900b1d1c3a98c1a88931124381985b052632843658d23191a20143508bc6917317142df8d3e900b334465981811d6d1d662dd8b528eab347c64847438bba303a37cc8a9115a20145b14449973e2e642dc8b9c87a31be41e8401d88921d548f5801c8e0b435c7c2819d214d182615686088c7f55242fb463d9f32458c0d6904688cb4f0c6de401d803a3142224c01d0891116636b84650c7a5d62224ccfb048b364c66040418eba18fc129959a803b352c3aa804109f613c400e91eb048a00748f58c45187611246238c351872310c6bc89471882188415683c2848b1074aa192850e8a310c6228c47186a091439688f6803b13c4a3083f323d600748f5845907e60d4c6b4835317c2366c2b0902e8df71d0c63d4459995e2ea45f784032ea5007665f8be3173a007463e40418eaa352c27d8041189601043aa84591a95182621c878088b327e42788c8d276e24149298cb32e4e3342020c041188a317465e40418eaa352c382804107e6256c34894ae80831d442dd84f10dfa0102224cc3b188e36c461c43cd8b7630f2122c6b90c4e5d24304824508b22b4a020c3f30892334464685210302394c02086fb079911261f985bb199631fc224921e8eab352c3ac85952cde3144459840124ba1d1499194612cde1d5461d850507e632445ce88c7185e31f23aac8b308024c8ca30966f0eaa36242dc850511711d5661e83f319262e7c5f28755199123debdf88c28eab09243aa89ce918f1e2c5f78c890d3a23da45cc3f317322f7c64e8c7905260d6439688c68e0b30f42dd8c3a8b2b1c0c2ca8cd10e071c0c2dd85bf19211c0ebf18c928dfb101c5f245959172330a1e8c7030dfa1c141e88594917316e465045ef917217ba5eaca0b0c423a125c5cb8b0cbe2f526c6c3ab171930be39683f3185d1d663ac8d8c9b5b0604bfe4d8d9b1a3302628c90919ed1d666288759187651849918cbd07e61a4465a8cbb19222e745f1818109460d6475d47598eb236226bfc73b0ef9317ebe78cc88eb331446bf83531afe36b46fd8dad06b21d641f98c5f075638cc6ed4c5f99d6177c62f8cae9ad30eac6b448f7993a2ea46758293080623dc4e74dfb87e62f7c5f58dfb17dd) (q (ReplayFast.packedGroup 6 0x17b409680232b6a55242bb85cd0cf2502cb1492c70082474c81245ed948220b46fc8c192d7e55a42bb85810b9a364438b86790bc61c3c963804111fe276c2788dcd1bfe1dfc78782811d0217b483f4233a38a21cc1194dff8e4a2f4a6fcc5d9105929062e9882d94821c5c3878df92bb220b43be4df98bb6593c5204db78e4a178c2f48c53071529062e687170cf21c8c38792c70efa1e041448db701ee05bc7ef8a410aa201048eb4db79b6e03ec2678fdf0b41302e6058dff1c6a068c6fc4fdfac5255a405d4db78e2e178c2f2870f0efa1e0424c828901f64bac282953b23ca3062680d5531a0236dc0d28e34945b28b4733470787de1c1a7e3c06d00ce14627e0c02100d204b27ddd3b31cd12fd65fa933716b1392e036806b18d1069e7368e090336069c72791ad1b9d28b65168e4a9f731b4c9724257a8623fc412b4337805204b2005c00b066d3ec61ff947906be5a84a274fa182f605e461e4f9b95de340c57048b5916a32727c9d3d327093b16a8383971d893e463ca86cf1f1b1a9c25f868a97830ab45e04d9d9b3a43aa7bdc4c70b452f1e7ca8bc7215d36d60b98db507752c0e55c955e82371c8408d97f6839f2c0c91c41b9839e070c0dc8fb69ee71b3ca224f679b9e39b40ce8e4e9ea3178c2f2864d15723c5a0d6d5351b6e396c0d68df89e9b25248b14f4ba56e399a7a2c025003e008c14d8dfc9e7706045724f398d521b3c07d96d89c7b060456d4e0ba23e543c83b4bcb979638f4705900e9837157c60d4851890621424cfc4cf1f89264e5578dac8ad3267c4c9856921953ab67568ada9e67000408e4f2f9f3643c40ce90b48e0b3afc3824ec9932e36b2756c18116413a3e7568de51d923a3c5998e209e531d7c2a98d1f0aaa014479789569e4f36841f54c1fa426063401742eb85d6307a78cc5750aa50f4e1e9896a9e03002490d4eff806a00e481e4ef38ebe15dc9d448b9917225aa76cc75f0e7222f400787809d8b0e848894ebf9d7e50ec8494ebf833e06ac7a84ebba19e428c0ce8f7c9d6f105c759c29f25113a7627885a09d0b175c8b14e6589e6167a72bc59d1255394e28285a09c8f0c740044deb8c9637aa45cc8b91a31390eb278e369c7b54a40d190929c6f1edc719d5cb1ec206b48074e17834e410a705c19f1ffd37ee82390b30346458a617c151185d346e7a58ff9034e422a615cd1b185537de77886e09bcf3bc47664ddb9c1639440cd8e6e886723fcbc9409385ae024c6a28433005d36ce0699135221e0bdc7e8460b8b6616a43054db18bb61b844214dada10244948aa914516663f9a6ced0b1033a3e5a6cdd397286a41b26c9d149225a3f5c7c0803d84e200f25ebcbd702b647fa5ebd0cd02ae402a413c82717ad362607d8de69a3b34748504cefa29242840d28f7a8f8b03b43e242eb85d633ba6b4c31d304e56126a2c2c305ae1a2a6a1d33d19e10d9e2928367023d34fe2a980511b65347e38587110aa9303e7c08c0f214934768278fb5213a2ccc84c43d38e8e0f4a617c3971a112b0e07a8c2e92bb2b0c30a895c9a37346c799819d1ff5346e0d3819b1e99267e0ae899e985f13946174d19986e3274b448bde8af715f42bd80829a2f4084a394d1397ca2f7c2df8bf29a0b54dcc164d01aaa6396a67ec15d1c2d33be1788fc6984355a46104c5f852e36ba62ecab91bed30be2458516891f154c3c38555091e52b2611c41b0f45308614c86b321aa4c643454c1fa9fa3f3260bc4911a9d303e0d0902c981310c400e4c0782e61612601c7e52ca12ffe03393ee978f06848204bbfadea47da20ac6b108292eee75a965096e72dcc0528d0497731b3473249fb995e27ec61c4b938b4a2f925c5c41b29be1c6cbc04b8987e6273c93c93c896d714dc00e465f8cbe31aa322c64519852d9e63d80a516a1251e0528f96919f481c665482797162e4a185c6bf061510462088be48a4359949ed852081930bb406446458b5232d2226c73b0c8a1132402c19b1f3d1f3e025805100c516566ce8cc28a4f149c2ca47a786562e6a3acd0cd2e3a409a293c7a7003a352c15683f906be5394aa696c9100a1f3c46794bb2796538c8da81ed031619c46d589e309ee00b42938475141e1d741a688270eb2251a467c3f9100a0344a5d93cb29c646d40f6818b13c636ac01684f70a4e11d4507875d12d5201615693b88eb32dc43ac8804904f0d346658b5518fe481cbe648058b7631f23acc75906565f323acc75916c51e9e00e8b67008214de20d95b8848b189c29b4041808209140208cfa8f1b029425088ce8c3f13ccb34446b8bbe1b1471e40419a962d9c020861f09f600745b387a708d62dac3c647a7900a00749978bf90802105c4138b890f4e5eba413cccb198e488c666461f92d601066a58b67008213ec30f479b8056521a30fcb67003a187c5b3801d1a96209c3cd878c8083352c5b384fb003a187c6a5804119ea2eb45b183f5177220f4486976a9773389c2788c8c8083352c00e83f717f25ba40208bf319ea2eb46738cef0e66559411789c096d72dac5c4c5bb17392dae40286c90b7632fc5a98be30e5a344a235c41701aa211c235894a8f372dc43488b6b122e1f343d0879b07ea1cd45a84b6b8b762daa3c6cbe5173e332c208878d19492dbe90f8b6e904f4cbc5fc8401082e010460b8827171248743d3c9170b76) (ReplayFast.packedGroup 6 0x1c3e55f83f515e11c0e3548295068243b45e646238c46409237cc7031a590cce48688890665197e32f8d868d074fdc97343938e5a606c48588af0f161ae4313839318ed1a061e38c148cf317340208b2b003919c63388aa30b7a2ab2338c5c30b922a62311c5c30b9232d22f6cfbd038a07047d545e98756294205dcc613016310a05cc0bb2daa01e405c45e78f4e2d422f2c6f916a512362468b11038241322f1c0390ee60df2066d81b0e6a1cb454a40b9ab7e02e405d831d004a03320dcc1c71621014e0dc85e300a642222f1c1bb038a3eca2d9ca7b14da160652883ab14b5156e511841314a1155e3898d388a5b066c5b244bd822e272224acef31db111963798464891b06ec50043bf81422bd2170c5d324610ace2ec94b2840f12f452c41ad9a3e2c620d3c15d130d049633a885281a3039491740a38e22255a02fc497111901762028a0480733c4c01c80690146019c02f805d0071028e01c83bf01a101762ab805d1c960144027804d0bca028a068c05d1c960144027804d0e2e1c8c2f185e51ab6533c71489f713d627bc4f986251e0e3a4a051ce29298d00e60518039077e551c0d680d1024a00e41df805d0d0212540d341ad814600e41df954700720ddc0688125077e01740d3d51b18263362068d29b014700e405183bf1dd9028e06880a2824b00e41df805d0e2e1c8c2c1954f091a55242ad40d1835a19c438787ad035a017433c85e50bc619344ff8039077e160438b925d01a255a42f48c530d0604941fc8f671b7e0c8410383fa814700e41df805d0cf219c437a8e6d24623c5c78585cf1b1d00e61df80a3007206b4ab494bf0e4a3abc1c54039807206b40d387252ad20b841c641ad877e167201cc0a3077e1a040d3805d1b2200e438b86790e461c94338870f0f76188c37a85e701a24dc47048f171b9e3b4c2428e731b1e03ac0d081570b6e16cc2d78e4f1d2e3a8402387dd24ca1fbc40395c711de37c45508e30834f028c1df805d0bd9028e1df852d0d02069c0d6929b014606546e982b28147017405141a78a5a4ba4392838b077e14b402e8195034e028e60980a2846708cc3ec452d8a5a0efc4ec8c550c451a061df89d88a5b017494882830a5a55a47788c55024914b61df805d27d614b20cac101092e0652170c72505c1188e02e86790ce21bd455945eda8c626f4634452d80ba4a4414186830ce2489416e8db6892b0de415943bf8ba60efc27d96230cf21c5c3dd882c877f01747a842e18d020e2211ac1e32705017602e92b1046902161f88a9280bb02142ab8051009a017424a4085846a4ac4042823501fe51a49ce4085810a1c5c38785ec810b08d4958808514ce33fc03e823501fe4a62042c23501fe021211ac3bf0e2e1c3c11a929b0efd0ace17082b2846b0efc2f485e52a060a1411a877b02e6017438b870f0202389468885e51aaa24c2159cd910bc63b8c78b8dcf05663a021dfc3bf046a364421d87250f9e14b4a20849701f6188c1c4838702da595a311c7cf1b2210ec296944101f608d424b86790d06178c33885e502e61dec74886f5076e10e44dc89b1136a005c84386231bda2582296c3bf0a5a1a0c33887cf099e0b7c38b87250bc617a4387877f18a60e1a296c3bf0d0619c43e784cf05be08d43bd86810a5920a677d8354877f3c4c11a800f0e2e1c3c1df816d06ee20a42e98234801f15dc00748298b0a126c3bf43bf8e2e1c3c1df877f0c42017439285e30bd220a46298a752ad2271453e4829877e20a22f3c3750a5b1a0c33882dd1b2210ec2f18bf4877f08d42e9800f092e301a11ad39d077e05aca158f13077e3a441bc87170e1e1df494d805d046a27641bb852d0ce21eb417086830e4a179a296cd9100723b6c720852d1b8239dc7548e8909060abc02389548f9f017442243bf9e2619c438787cf0f5a55a411a89d900ba1c5c38783750efa4a6c1df48459b22178ca9547cf846a1672340cd91087619c42f48281271d179e1f487f48a5b396c0ae8eda892b38a449743bf9b2210eca0a9337147d017624a92b1092a0efc2f3852d0bce0efc24a805d13b256d43e745e7892a0efc0b6849700ba003c2c243bf877e06b4605964f1dba399c0d48e04877f125402e8497001e0efc6038f4b01f61c9460c91bd07150efe4e988450bca179c24a805d001e530c33c8681258e03443a08b0d09da611402581ed166a0efc4eb49d38bca125402e800f092e19e4aa0899f011a3a52296d5b51a01125602e84951dda14b2471c283070d14b638b870f0f021254a9f87170e1e1e04471849500ba14b42ce48e3892a0ddc3e7cec71ccd14b6338870f06ee1eb224ac725092a299c5e98cfe892b125407f805d28d1125602e8d910e2e1c8c51684951e963c0c47185551c0a399c715852d0b9e14ec6a044958e2e19e438792c70efa1e046fa8289092a5474b118b0f006112562f185e525d64a6c068805d0d02352c1dc85b3092a16bc3e789d2892b017433c8494945b017442289d91831276e296812893b348942c0d5691de1017611a85d900ba08d4ada85810ba628b2416c70301a117b63be90b70f0108d602e87170bc61794387877d0f0237d4144816b25d63f046e2405d9e26174c38b85e30bca1c3c3be87811bea0a2497584fb0a1a588c11a80311c521c5c3878781087201744ec4581905a1764520882d0b02))) (q (ReplayFast.packedGroup 6 0x3d2405c8b9e92632f647d18b42916329fc2cb8c8d15e632cc6688c4b1a465e2c456927f26b22fca314c3f92d0213a22fec6290bf91acea158a108c7f00641fc968109d21acc9d544e9a36a13a2280c4a102f65b84454888928222d8a274c9e32795045e0bd8e3c81b3390c5e540cd978636345ca40198b9a13a4991801928c2036408b94c109f6141400e8a4514fa1e2c5288a6b14b629dc53480cd14dd045e274801928c24c8c2808ac7022d140627493230032036445885cd003a1d8cbca85a10a02133cbcd81eb0c7d22c6a3085cd23d64ab45b58a7b0a0e22c232ac0952c890366a3093231656106c29484312dae56e4459964f031a1c2cb228fed1672540403f807d112a1954263973f01b2045e2838a4481b301fc03e8655160500667298018819b177c36182930d3a127c8d888668033036400c84e92646025c08b8a37146228cc51a86b90d22189ca6a80cc822f025c49897c914de045c2e388f892634ab44aa48f994a62a0452e48b1949e29345238a4b0726290a06cc01909d24c8c06c850b298259bc27d847728ca289c5188a29146a28942b08a1681b30064274923f148a4c8c06c8506822f2aac2e08a8a81b313a400c80d92646288c7a387950eb647ac08b85a10a0222c492a81652c4922c62398a3f00564bc23b4ca9f14aa2a3c1d58a5e81b3064c00c84e9247e385406c94c10b0e1a0679a8a2281b313a400c923f148a4c8c06c850794fa294453b8a7922ee29ea06cc019144613a400c875b01b22a6403f80770c11036691f8e15264613ec27891eb255a161c79a8a37146228cc51a89b91451025e3ad88b08033006474e88f880333a742749323158e1a040c985a1098e141c25f8505099a133c04b89311e6e03646788b0116422c2456d86910946060400c40d9927236743828ebb07fe1da49a6864d1e5d025e95d80d9012e587a446c70307fd1a065638e9d09d24c8c91f92bb0b42131c25f85010a0a1334267868112622a9c9918b13111924c631f81bc8d0348fc9918b152f2a27644468931159616e43404b15a64648dc239879526aa0f8434587b9162a4ef45074b15a6465e6c92a97712a9201f4388865529ee3172589cadf0b722b8a565cb010b722c52563c4e90eb6168428385010c112aa65758ac904922b1208bcd5f29b2051c08b87851d06277a553c7630c7e5e6a4dcd18907262b2a340cb130e5a1a44563981b121a22ec9f486e489d313a43408cce92af4bf479a49398bee0ddc38246bd984a2a82340ce5309d21a042d084c71a0e1af45548aad15561a44066890d117660d4310862927222a9a35ec4e90d02168468384c709e224e435e8957121a22ec6658691306a18849c88d5292af606c4dc865e8d7b361c69b8d8b0d221af4c0d890d11761b94310862912ad341e283850114b12a664eb926d1e691a0627485cd0b4213c43408a99155a1714542468180821a0466849d781ea4b2a274c4e90b4213c45008a7e89d3168427884e913ae33ea01cc0391e89340601c8d88823700e408d4cff80723e32661c0391f21328601c8f7298d300e479c4bc180722f02049c0390125318601c8d4498ab00e4a824a1580722852378c0390de10dce01c83728cc300e4330498580722612308c0390c2130ae01c8f86983f00e4b6c4c198072417260ac0392ec9304e01c93f4945f00e451742bf80720afa605c0392f0d2fd601c90c096f300e48e54b6580723c7215cc03905712d3e01c97f6858300e416040d78072035a26dc03909b5257e01c895e8bc300e42f042198072086259ac0391ac12c7e01c8d06931f00e44c742138072084a58cc0391a692c4601c8dfc961f00e49214b058072590a57fc0392f2d2bf601c949295ef00e4b41437d80720df257ac0392c6d283e01c8a0e89c300e4270430380720c0a56bc0392b212b4601c9436959b00e4ad7430d80720c32559c0392b3d2a8e01c944c954300e4a7849d58072275208cc03902312a5601c9494952700e4a4c4a678072517a262c0390989290601c944493d700e47c74111807204424a9c03912a526d601c91e28d1700e4345472980721ca24a5c4171296211c997930a89d317342d084f10a0e140452089b509d2010452c89d2936b29042d084cf0a0a140428384f1098e1734274804114b226d41f683f51d7e38ccb64818d2a9250ac06d81f9278616fc1f0952f169d26d62df89eb121a22ec4da85bf055a1a44c1a86212e7e47cc3148c9689d316fc2744a418b42140428384f10b9a2904020896b14b31d7c3044a41994217045794a3fa42a4a1a516c3f3188d2816b108552940316fc53549ff9e7a29424fbc893187927ce56b8b2093df092488d49eb8f3e30a49b7493192622bfa4ecc1b30b0e4b846a349d78b7e327a4e9c5bf1a3127262df8ade938b325c5fc8b4e8e1f2fe4387465f8cbe33c24dcd81b266a34346c18bf916f126d62788c9a93630ab41af8f26930f0fcc61e4957a7223612340c95719962b9458285c90e6a1a024adc5c315d9255e2e185bb15c51016202975292ab29bc53885bd144524c657e8b0115ee0e4c566488d96162b4458e8b1f07262c82429cf9d2d4521160c0895a882310445cf46238366188c66885bd198520b66c385bd1aed104e20994ea8fb33e843e7cf3b15a91e9e53d8a5b2d122942392c4871c391c8ea7c8c1e8e2f1584b8781211855) (q (ReplayFast.packedGroup 6 0x1e2234cc1f303ea107406d467583724c3402946238c46409232ac69f167518fe4e48ae48be7433c0e0906e8bdf255c7a345e994fe280453845c98b9220b22f1c5bd0b8e34c22e4c5c30b923592246d0df038241da0dcc1b90919165e33c8a828a03174c00c44e9855a5a4225bcbf719d5116e35489b48883155c1c444318dfa30f21e9cbe5173e2194664436f971e2dfc1d58ba882f754041c440318ebe36bc50740198032165c0bd803100aa29c499194610f261734156966d035e59a400e94c10ec65e54956834d112a0dbc56688cf12f901560188a7102f6006402a80310b9a53941e6844107f501560188a71006201541fd8055006200642cb83f9297646d42008cd118fe332c6528cc71146333202ac17b006200642cb85cd2cda01541e68ef30ebe0ee41db94751eb252f461e8ca507661e446688c7f1996331c6498b550d261aec3a143b3a36a0dd4bba4055acda538c1fc94bb27963fcc337867509d25b240f6802d069a015444a942b119e3caa02ac4fd09ee13b4ad18608806305ec00c805500620ecca60966f116613ec20d84310ed10ece2cb83d3076616ca218ca7b0b7223e21e9d3230b2e1e4c39c875b1c724b1c3be94750cde4bac45e837513725dd21d9d461083614a421895b90316195444a81451fd9026604c868a806300640bd805507a600c422d83b309f61104541403187a601543d384b707a601540bd80190b2e434c779875f28ea52f45008ef30ebe51d470882890f2613f47ac84ad0062279c97f81ad1cf258f43558b4e896f015453f445b89f62802220cbb91c22142c27d8deb0f0d0f4e02a80190b2e0fe49e591b502ee27041178a6914da17cc53a405582f600642cb87930b9a0ab402a966d264659a40d7801d29821d8cbca92ad112a2b342fb836f8e5607ac50241af87f239f202ac0192cda015205dc8c71869015600c859702f6015405d85cd079a31ec6468c35169a0fbc1488bdd0df6101c644836f1de6384463c83b909fa260205dc17b00320fe4b6485971fe6539402a94bb279646d4200834d191a321c5a68c830b763a1c9118c7d1e563224a9f8ef280ab05ec2e681af079a0154286850b09f629644e9896a80ab0064b368055088205ec0d780190b2e17341e684a12cd2116c9eb896b06a60f4c26480a51f4624c425b8c470b7e22d444388850e62095410b80bb243d132634986a116b9116e9eb834d00120d4c21080a51f463dbc1958b8e80ab05ec0d785cd079a00647088ef3093210e42e683cd01ea1d7c2cb8e11093252f43c98ef30bc60ab4558966909920154280893880ab1ea402a840108b5140615687930f5a302c1ba86d92eea4c52264c4211e01110622081af13f511060bd85cd035e0f3400c8e111de659b414483b91b8a110222dc5cd079a384424c8ef3055a22f48da88f11a1619bc33b92eb03d61084b2e94ff0641110661c8cb3195a2d4435d8844835f00640d7844129ca0fe4a5d93cb236a10040bb89c112d65b8411788ab0be6247467187df19c111061fc84a129d222f49e591b50d1a05dc4e096e1045e22a42f9888924522d620d7c17b003206bc1fc96c929ca0d7c1568caf19662e6c65685bb19462f84927891b122e49ec452957d19561d946ef8a0f02ee146cb6d41af82f600641fc96c929ca06cc2cb85cd0ece53a445e94bb279646d4274834d1fe607b44e0802d1e3613241a68cb317362d445b38cad195216ec1958f551ee23dd42208cfc82f718fc280845b14c22a442f48019035e18fcb37817a88b7140400c859718fe140400c81af0c7e05ec22d8b0713e65304585873917721d6c8f58e010efa2c7457c8b1b0c42240c39b8699088a17ba22dc501003206bc31f86b702f21e4c2cb817b13b2064c44994c10f261ce45dc875b23d61df471c85e3196a3324a33845b19251ade31f8c3d0a0300640d7863f02f614044aa966f143d140600c81af0c7e140435b445b88b6346a35bc59715ba165c61a86b70b2e231a35bd1eb0b8231e2280c0190f26165c0d7863f02f62764a6081930d6e1404b9388a7111e23ec57187172cde2bba47dc019035e18fc0bd86b70a025c9c453888f0f26165c4ec94c1032659bc41d88fb0e2e2fba4eccc692cd123eeb9388ad24fe23ec50b450195c2530428046b795aa530435b45e994ae2aaa0bdc17b187a025c449417b82f629b452d80970bd229ea4dcc75b0efa38e41b48b7882f7165c0bd46b78b7a30ea0bdc17b2f921adc56e417bacda05ec55f8ae115da3e8c56a417b93722764962817b2dc222a444484a12822285eb3685bd16a527664dc966d13b224c45f649d982f626e4b7088a911121284a08817b2dc222b493f966d1696236c59e49b993b24b144dc8c3919462b4c65649d9acda27645a28bdb181a2e0c35f884493b326e461c8b9b1ea632b24dcd66d16a12556a6085bd14dd1ade2de8c7c8a0316f4651440da64629da0d7c019081a25540d78a71003210344aa81af1446170c53f41af835e2b940d78cd10b9613ec64941af8b2e1404b36819315ba1a94bd88ae10f262b5455f8181014a21140d786b7024230542fb45018b8659b42cb8c8d0a0232ca4aac40d29ca0062458c4fb15bd103600c863f1162470c4588597081a2b545728aed15c22b747d1966d157d10362cb85c3199630f42068fa1187a31fc0c9966d16aa108c5f280a51ea6) (ReplayFast.packedGroup 6 0x44acb278a36808702ac864814f228a02f484f80e500860c3c19295b52282593c7bc81ab225e0dfc87d91a52e86510cab5847f227658ec89f4325817a427c05590c9228a0c5eb27832c861f0ea409780ab2192451405b892f1d860e6472e910f064a0cb412b830f062e1314b32966d0b3d0c9605590c9125e3b0cada91410b9e352c4438cd91a06329a05ec0bd015605dc0f995490649114e1b88728864b05dc05590c901ca06cc8118d81064a1fe421fc81d26110c9681180ab219205540bb8d812e7906160d99308815702ac9589140815728c483481b3125e14ec055909f03be07847e8818502d205bc81188ef100e1fc419289571ef10c96811913520d202dc0d9808701c62a7447a82e504ae443a0c2c0ab030a427a055ca3120d214ec0d98a3120d205dc49794631dda02aca924185acf6078489a81df1fa228c4834853b0aba02dc811810501fe276c041935f105a443c18e82f712c902de497807900fa086c192909f087e43248a280b708a6408c01a914102be06141308079036624bc2e789ab0c6607a47e880e50412207c41095952ad6451c89d842d098e4ccc32190f28c6710fc8a090c90b9e18cc05b83a9125e39745f3463388a6408c05b843f2282057c192909f036607840f581ed219241a48a28fd10a76173c07290051002593c40d832d0405114e1928ed7213d10fe03e8079125e086c8648325213e10fc83480b7228a56d4811815b00fa02040d9892f2c9e3de419689d323dd10fe192909f030a04540034325887e0c942679144888f02342608ac315ee17fa21fc325096205dc05b81b31ef225548648bc902b624a4745881d23dd0c960bb8185016e098403c8081036624bc761843f000a3f444aa90c902b60394288844709b23de45e495c7006627b43f787ed0b9e1f748a29141131e0c92223d2bd1f8a138c58c443f830a24bc7354325ac76408c89d8107087d06168a28185125e166a0c2d145016e114c8648a3120d205442678f79006612c489f83a904c202040d9892f098e44ec23e842b064a427c085863301c63f440f391350a7e04cc0c2880309b221cc6a7844710e24504681926a90e301f40408efb0b1a2aec325875f0efd18ce23e804904c224bc93288072af604d48a085351df50c9605b8a3120d205441d482610366077c0f08fd11cba038c4b784dd0649114e2678f79006612c489f8049016e098403e81b302b603a4263913b08fa25fc84f942b20460cb483c40b788a6020449780b7133e451205bd12b08a60e3c040892f0366255486480b7254e451205bc4d905020a2448c913b143643ec01b8079010201f46b9910f008e451c130892f0dc613cc368950d016e27ec9e6909f1fa24fec3f7887110fa1f74ac78633029e057489f876720d249bc8a0438f925e0e3ca3786d11301286e8a3892f090a120489d913f071e51bc2168a1a88a744ac4aa8453146f3de4864832d03560ddc8974453a25625548648f7901d20a0487d803700f2020403e8d73221e011c144914704c206cc51b9141147e1214240913b227e10b44978289050201f4040858d0ef2114a51fc1b304c244ac03c808100fa35cc8878047050243ec01b895521923de407492672192053c0aa8a0520d128de0ae84870b9e57ba51ac53b0271255649789bc815724bc76189550155276e811847b092e12442459141227644fc0ac842b09ba14e422e887b0ff2276a519c00f0b1928c649781632ca128a6258859a944f24bc10a4a258822334250fc54b0a8a2aca4f6c0e513da25ca50bd36101892816aa49022925f24bc8a24a0184ea4b4a4fdc0e901ca3de49e68fd0925f24bc2e9914093b30074a5d8040925f24bc834804d0aba175c00c493f822a07749a8492f8b9a04bc4ec90c9228a26e42e991410a7624bc00c804b003e20b4aa0893f1ef200740d584d5225d24be4ec91450ba6450429d8019105a24ba4f9cad12e5127662eb9144863756fc5339584862707d40f9953706260c6c52049d3a4fa206a4e0c0e5002e3f424c1d601130526e64dc81c120d126e60d981c50376071c7e8909f226a4e0c08a92f1012a063c1ec8a10936b053c0aa90692706408a4c1c5450e51260676180fb09962c624bed555215a2bdc9e6495780fe3b0c4aad14512a3550477892a7133e00e6354803884df09bc4c149399ec2173c7cb491392264612412c6d7248a1a2c91a953c8c9327841ec96ca81af035c156882481af254432489390c7253042bb858f12aa110c06b805492ab14142d0857709f6192432586390bb6370c3c340d789f6035a4a8c9390c9618e427d8f631b8924e62bb882c81af1e1c06b816302824bb4b1249318816319a48ec00f2505240e2e685d50aa623ee00e8c09279601020e1cc09079903460e182f101a123d60ea83a12a26565a46ec49b01060a2447a48c79f960e647d74119823247c20a3cabd028d22f62bb811c916b00642ed46fd84f21bf2454c8dd2af922961cc911691473e4c47748878ebe0df480848858e5a3432416c04d2075052608c8148896712c421d95d5096612743efd2c109d91e2620d8d4b0ec637623b4c6db2f1a352a3a3c79112a11d0e8da93b116b10f361e680408e6f1cb43a397ac8e631d1c38bc9f10fbd037e0f096e881334cc404c80de80b7092402d46fda8623a621e6cefd07991bee5b5804086df0dbc5cd46b78536)))) (q (q (ReplayFast.packedGroup 6 0x1a2c3b0865b0ec60474385930f07fa1da461f830f19a90ff637182e5069a0ff440a913087fb0b942f2832b0aca27bc5ad41afa3d62d7c371843f23d60ff4bc48d432afe100436d9251035e1ac43ca84a70d160a3405f869519d6311c5d493c110d2273c1f78a7a87fb06bc8f5876119d506be30286e3087e1ac48f584f1070206bc1f6845914f60fbc15683fd188d11668f58b5e87fb1ecca6f841b07ca1c8c22c84c70e321cfc94641af8dc610fc8f586db0d621e54253868b0c0a02fc0d78c4728c20fe41a6865b1752350c124910a835f1b8c8f580bf28c22ea46a182fa817f133426283fd087e47ac5f78bdd17c21a4c05f9323035e1d245fb44cd87fa2fb2262d2ad09e2352c5c98be288b32e2c20d94f913c64dd21fec4f309f659bc92e876308b2244c2c18be717ba20541fe96691686251c5284493ae0a4d32234cbd907e6294222ccbe1087e59bc95684fb0b061164732917c88b3340c60d8cd888975c2c3cf443f808e0e4e29b91eb06a50e3e15685f90e51094ebe1924508de1164129935f027a279a1c0c04b00a2368c7e34047a3d6011a196c46f2625091e35a868b0536317a023c0470db6091c53d89070df5091e36d8907065a091c1d5804716d629b2196c047017f4ab45b58a50808f56e420e9323255a02fc5f88b7f17de011c5f540bfa55a047499195b9083a02fc5d58cf7198233b412486270aca448cbd3917e817f4ab4adc841d0802091c29b835926460cb46758ba5017e141a196c32d197e45dc5ce432d86b2047499183931752092414b832d157219349b9853b22fd0cb630b934d0c425e9c8db93730a7e448214bcd430335091e29b824726464ab46248bd9188e310c1c98c3a848f56e420e84010a6e1d6c6248b8f048e2d2c14b8c410d222e3c5ec8c391a7652a4621890d24065d2a14bc32b051e14dc5ec8c490db61ccc3de83811885091e29b82472b72107436d8795065a30d425386b50d160a5c1c797c3187a169461d438f8a6e2e3c6248bd918860e3c62087332cfa230c3e6981a871f1b6c35a8795094e1a2c14b829b09ea14dc4c6875b089a1cec9a684390482112c01785f902220e2a196c537048e56e420e8b8f0d7e31243488bd9065a310c1c786e50c42185c9e8438f91c22314b3e8865065f31043108616865b2e3c35f86910db635346209335121a242c45d888f0dca18849d78c3b25ae30e218bc75b275e04743c14247a3d6091c29b8c390a6e311c18b8c430ec2550c5c7928508021cb461f86db14b61becbe184f1070200b461a8b4b2dfa35e462043178a6e296c29b8bd90df65ddc63b8249171d091e29b8c4880e31ab4a7b40478c4e1afc3968c77303601c46d38047048e242c19785650ade22bc4bc8e552e710c3e1ac840305261afcbfe86272afa09240bb94a7119204bc3ea97a903f508ce0878b4e84032e740e7c5a5173d06768c88a7e83370d3400d418581aa105c3ab94f90e4611a480f41198232152c9b240bf8d221cb41f99822817b1a74ae640b7821a287c0a240aba35e006a03dc26707323422021cee92b0e2ab42e08a8c8037010c864801b144d010e055807b213e010c8a091452b6a0c5a03dc0432282006c4da81fd125e3b0c0bb80b70156067c5e490bf152a44bcab8800506fe0ddc4c7802321f644ac03d847b0926126c05a91c9006e09b489d914709620aa411940b78086450400d892f1d8603a40728f791fa2125c8a284cf12fa4a9a055c9b90036288a053d49127f5010e4dc801b125e173c573401b925e3b0c0d980ab2192010c7e880a720d201140a7801b228202f47bc803301d202dc84f8095228a173c29d80bf1cd62b0c2ff84cd097e131c369913b0d16120c18881a71d9628dc44f81cf24c902fe00d9141014e02ac86485cf125e154c6a540b780863f4405590c9017a3de407480b71d16006c8a080a720d2053c0d9892f0216067449484b11cd644fc05f957a817b010c05e8fd0816f010c7e880bd1006207400d9141015643240539069029e06cc7bc80e9016e44ac0c28bc9061e28d20c2c0ab2192029c834814f0366080205bc0ab21923de4074881d014e41a40a781b3146e080200dc0ab2192029c83480431fa202dc0d9801702da05cc811912b020a061489a8e5d00362024401880110c21fe440d89750a5648f487d912f1b4a3de20c2d02300863f4405590c9036624bc0f6909f1b0245140c28e6b0962133c7bc80e912523a2c21f4185814e41a40d9913f0a7e506a05ec08d2a824512053ca05015643244978121014e03a47bc838f017a450447e85cf194d02f605590c9016e059c4e040a7814e010c7e881e9213e02ac864819b0309029e05590c902aa04840218fd103d2427c0d9892f103a207c3fc889d28f6029c8a088fd0b9e340c8a28573227e575425884d32a4e3de2053c0431fa202dc0b38016808702ac86481b3125e039405e909f0086029c8a295b520460cb483481eb261229cc40d87eb2c9e3de4ae384d90b5a5324bca8a6e865b02f484f80a72b6a408c08280430156432407281b314c90c96263859a814f02ac8648043228205742e78973103e227440e8e8b10361fac05e909f228a03940d9892f1d823af4b278f79010e02a40538e7b2b8e1a8414786cb11ae120c76585351a95010e05e909f008641a405590c9228a552418b40438156451405e909f0086) (q (ReplayFast.packedGroup 6 0x19c035806d065a012c4a08f2d009d012e033804b031e01a40e4c21b2d65013e0c794ee80970044033806d0a2e0cb41c0818f085624b4034804f009601ac4a18945126a1a4435d83f30dee07246198932870300441c0432d80ce00440c7804f009601ac9978355063a006c069894f12cd063e034806700d601b41c984af031e3cb41ec832d08b1036606c892a88b324b47e08e56865b019c0358011031e01b428b839300d23cb46b194e2831f115c2e684af07260044496806900ce01ac03682ad1e5a11641ec818f0a265534020882d0ba63f04495418f925a0ab42e68051009a358c19685d30f5a063a196c01f125a019c27880b5065912be1c9806900ce5c921c9c92d00d2019c028804d072612bc2e685d90bae154c0e18210895f2ffc1c94451925a007caa0845088af24f4215c45700d2019caf8418f8aa60102008c42b00d2019c10884af0b9a10ac008818f0f3224b4028804d00824ac42a944af97fe10aa252c213071110ae21584a50b5226a2252c9ad00ce01a40358393125a01b4796801f004206440c787990096013428284d5016a168419644578096013479a442b8022271a1c9c04b009a10ac22b432d9f824032008c92d009601341c985cd298213ec4598449002224b41c985cd298213ec459832d0893106c224439380d2019c10d839288b301a40338021003e012c026806b00da06447f68f2c87270e4c49e892d031e59bc025804d20363fb44df898d12e22e244b04393809659bc6cb882d009a17b44df89ad0aca26920c7c9c30042539400f8393031e019c03482110096013422bc1bd127911467e085f687270ab41c997c68857013402581f28727012c033806900d653940368f2d009a07cc496806900ce014402689030435017e2ed806708560e4c3d58d6300bd0f5620c83d48897445c1cc914a872701a403683928857019c0368443231a58a46b1851287fb0144026853c80f7054403d43f1826203ca1eac81308a22bfa1e9c28f08d50e4e7bf8588865f55bc4118c26865b01a4033821086231a7425242fb8eb64ea215ac75b2775094615a82512fd6059c9d7966b0eca1b5cba693af0936491413e82512fd6059c04186390eee0cb427a8017233252841ea84ad095e0e3a128d3af0936491413e87650dae5d34128966b01060cb43bd800f0e4e040400b80fb1b56594c16f90e7070d09462a293af093605b40b889e70e224ebc30282fb09e65ef437784570a6a4afc2cc904722e645e44bb908108fa10ac12842fb8e3e1c449d792450dae5c8475a84a70d5a13b4345831110490ad69d7924504fa1d9436b974d0af23d62100c34d1b52006a05fd461056a14dcb3781af017e1b6c10081cf188e2ea467582fb139e0ca44348c652fd9080605f966f056a14dca3086db0f761c6c95684f3035e0f4c5b58393121208049e4890d24f61cb42258c4310ca5a14197439387da0e4c96e87e307e2310c620984918910fc61d583f319610f4e05f853708290e4ea86935d2bc213ec6a5836f8b3e1b8215ad66d035d091652d885514ed073e53d8a2d19ed06be12284f3035e073c36d82b52f2230d215ad461017e1b6c29b8b4b187a2e3c350878f09420a3c99187c11886100446841afa55a518415a81cf035e02fc1c9836f16aa2e7c3eb8a708727321c5cb891326460fb417d8c8486df06bc05f836f174e2d743eb8a7886df02fc36d891309f64c8c3e083ed08020dbc43588ab072631d41e5c5a514e50e4e65d82fb17390dbe1ac89cf1e220f2a15ac2b5039e2d846458ccf0e0e29f215ac0bf06de0d6415a872d07560e4cabf8401010a2d421c9d461017e0dbc15a872d07260d643cc86550a6e1d8c10084030fea608a15ac1cf06de1e6421f966f19122d7c1f882911072243441e82b514f50e4e1b78799087e59bc0e780bf07a649743b0946107250f4e1b7872d017e0d6436d87c1255a10045b5808514750e4e5af8ceb15b22ea21b7c5370f3230d41ff87f52cd243647c241cfab72073c29b87f5083a14dc122966f06de073c29b82452cde02fc1e9839308b220e4482851507f911662d28cce87270f4c29a81cf0a6e091405f8b6b08b213141c98a7c898b59bc53d4459921a241428a89cf189230d45a58c3d0caa0a3c991846b18850f4e0e78537048a02fc1e984590726241428a89cf298230ea22cd66f24ba1d8c65f43d3a98233021c9c6551431073e1228329017e1b6c48984fb0eda4c8c3e092ad28c20fb4310841b1a960e4c0e78b9d197632d461d81812ff5073e0e78459118616941e94459a3260ff64e7886c8727291453b8a3b14b629c453485df0d8a1a842508746848b0e4c0d7d2ad2646518412281af023a1b8c21f91eb017e1b6c3e087af08360fb41fe8b6b148a296c53d8f0914ed0ff62e68bbb0dc109161fe8244882b43dc52d43fda3d602fc36d85cd16d61f04536841b14b60eac53d430fa36e1f7a122c59b035f1b8c21f91eb0d6247a438587630ec24c3c0d78245098e13bca7b860309de129c20e80d5082a357439581f703f626f46e14245835e5184371843f23d6180c3ff836e835f02fc371843f035e47a43b1870b261e1d841fe830f080611643b48245197616946644245848a4c0c5a844599696091462143fd8dc60b941a687610d62106c00d97b127410c3e05f86e3087e47ac36d81af23d20b943588795094e) (ReplayFast.packedGroup 6 0x40c2009cfd9036603fc8ae812126ae006c0738013090217e48b24013806a3f6404582610092031405387ef00261f740ab914b05120a1413d916505d620dc88b410382c605149b293b5214e1ecc7c28089021a40c4a9881030366078c7ec80e30f7911c626c84dd08e245723deca7314de16b42d28a168f6703dc0b1821a8f5f061c53985a514dd0ae68a5826d05724402378d54917951bbe2639779236a168a28cc0ff0a3256fc7c2803309ca457429f84e7008a3b9408581cd026a201c3d7914b0f7a1bc400d87b301d6456450086330dde45923dec4d909ca457429f810b039a04d4403887f18c6456c0f391590f66280c8b2848108ba10a43cf47b39c32006a3d7c503009e459400d82731aad069e2e7847f0a72069a15ecee501da03948978fd92b7e561435a84c1057a13841819536837f435c8a5815b006a1f7440f807702ce41cc4f4946d0b9a06fc7d3858322b256343b38315114a465a15cd14b1dca099c1388275222e44bc15c91648f3f1244227479980a20a0414182770036452c8b29117090a01ec07584cf1f090f5623283d514062bf443b479186c60e1a3c4c47f09064574216915a8eef173c73444f5893213d4010476d898e0064a38427f8ed217640b88a3280a309fc0284769892e17647fb4757a87e3a323a1c5d700310ae6a14802b057118c63188eca8ceb175c7764227885a58f42fa95e30c2a089c26f868a8c63227431845ed892e50ca053c4dd014d07167ce8354800708549c1800315ce07140e090de838b415c573810f038a3ea428bc0950321000e5738a730a2e08540018b7c8a2f08545738517152a014a28bc7970a2d000e9c181b90f9203c4001451794c63912264c0770ce90f4695683cf15ce33142e08c94879f0f3c6ac8cd6879f5ddc5d08763079e30fc2f6841b29be336c9978517250a32546628691194e2d5c0bb8cd5051e25621e7ca73079e0f441f7966d16ad0f46640886924062f9c201966d2646343c5ab43cf99b629cc34883f3079e49fc48887a0879f29cc1f98c8085e71d2417983ef16ba2cf41de82ad0fea0fb43ab874285e71d24185884505e61afc7d18b9a85e71d2418588450522029425084c903022e9c17983cf1f1621a2185c4a103020f442648b5d06162cf23abc2930d7e12840c0879118de21a446d8b428e93502453c42db867a0a5435a952f05b602c411e80208e8f176c44a94a2859b29ac3a38a710b720b34537474794fe16fc538473f9016296a391c8bd00311bee16588cd2dda1b4c4c246f782c639d237ac6db161d15be1f2856e80ab175c02a46e586820a54bf246d784a2534a365c1fb03ea03c406d45e78dc60d342f3801a8c5352ec20d86288d8b13fc21c44cd8a0e01fc26646ada8c21ab235bd17f0a76420a356c6ad15aa16f461e46ada58a30ea350c0090e6d1a562db8be68d2716a4573465585862902329c6d7149113be4ad8cca813f13bc04f464382c64aaa319c0f51831066e281928a80cf233c0cd404d8da65a741af82ad053e1e5c354845b06822f34b45932b009a019cadd872926520c82128c46f04a1183e33f867701ea27aa304c3f92369180e1ac9822871f012c533401180220e3a123c011048d17e600888dc830b00440c245ed80221e222c4c011116915ee00886b68063004401840558022015200cc0110031140600885008adf0044391419580220652295c01114b1145e00889b08a0f004430445038022426a049c011012513be008857a88cb004423244ed8022386a26ac0111479134e00887f2899b00443f34439802210e2262c0110a0512be008860e87b700441ed433d80220cf222cc0112121115e008956088a3004485b443780223d62051c011014510ae0088d4884ab004412a43fd802226ba1eac01112990e4e0088e0c87030044701434f80222c421a4c0111b990d1e0088dc4865b00442fc42e38022560a0e4c01105c5063e0088dbc825700446974125802249a204fc0111b75020e0088db880db0044924406b802236ba034c0111b41019e008843680bf00444b140518022284a027c01111a901360088d9e809700446ca402f802200ba010c0110105007e35386cf0f2a007c2828021258e22cca6083d70d1612fc2c18040804314147118214803f007ca6088b300221b3c28284f30d4e1bd424c85092cde0d7cbbf82ad0f2a106c25e92bb0042473ca33804b009a0a249ae8ef72b424a3413286e119860f8451e404d802212641af86a707120e1c14195e50a06194c9a68e3b025608ec0178985160a0a9404f404b9b6a43741c440218e32497200fd66f00220d7cbbf80212dd2007a010c8b3055a1a9c3678795160a00843b08c12804300443ca86cf0d4e0f8434584a915ea2c141af977f25be00845fc968f17ea0d1c1a4810f21224fdcaf08e1f0ca622d409280418dc20992010c011003f5bd4a9c838704fe140a008c06900ce013c10d80410022013c7e386b10096063c4ca842b0042007cb59882d1282000402687b2809f012c020804f00be174c416404f80961764416404d83221142025c42b127a01040c7892d00d2019c0e485cd29760072020c457009e012c2e6818f002224b4034806700a20134035806d2d6653bc2ec85531e5a010499783d5069e253c00d404f802210ac4a0804b031e014402696b30bb2175c2a983fd13e9012e215801100d2))) (q (ReplayFast.packedGroup 6 0x1394273915d0aa60164231845d18c61814214915b0922131c03d830f08aa14643e586a3214e2004056806e80b3003483980a7206204140a6805910f502a60539031001a41cc45b9413214e54c40e6927080c300dc8af804901ea173c86b800d19a641cc0539031020a053401a8045036601bc40188070ff20184932807b2916456a03dc49100f5018601b915f001a41cc0539031020a05342b38061024d01ee13082b902de0082024c037001a334c054803722be003483980a7206204140a68061009215c444d80598ff204a2024c0590152018401b915f001a41cc0539031020a458c0248b290e86340a024c00d036601ec0248fa680f70034839978f039a076407890a71c3e456202cc0a900c200dc8af800d20e6029c8188105029a00d4022914b00f6445c05b80592c161f2c6178d03100245648b1806f00325e3c0e680f1062a563485340b7806e457c0069073014e40c40a682b922b65e842b8889b0ff2522a030c03722be003483980a7206204140a680610906121c23f915b22ca457406c8503229602dc09b8809100621843fc93850ad60ec205bc00d20e63b941cc8227222d02a601b80b7015200342a98a6e816f00dc05380a9016e458cb1d97a0816f00dc8af800d20e6029c8188105029a3b946ee812724e2120c243847f0f121fdc0d9915b22ca45742fa88012c7a4c04113911707420e648ac914b0c66140c7d340a9806e00346694037820600da024c0a71dca2a543db4037806e4ac486b4037892e00dc05b8141214e003483981b51dca458c4a88f850112029c818814d009214d48d5858320b602a425885a31242521205bd0a7014e40c477281451bf500de05380372562036201bc0b7006e456c7bd9162815b06cc00690731dca22dc50684e716ca07648ac4037816e00dc2d19162806f00dc29a80ad092e03fc0b88021001a41cc0539031020a00d48b187991fca0e12056c0370a6a003483980a7206204140a680ad026a200440d90d7018a48f47c240c5ac9e458a05bc0370a6a125c0069073014e40c4082814d016e1ce4a7089212572593cae4963f02463e1426c80ad1fb2392409a40b7806e14d424b80a720620034839858d02e2506c056d0d7001a07048394037814e00dcb2380d8806f591c8b1964f1f0a003483990d7015a07048ae963b22b6593c7c290d701d2125c0539031001a41cc2f68c07016e459401b93d4816f452c0539031001a41cc022848504ea06fa056d0d7001a41cc0e080a72062041429f80ad2b39029e009867522c501264bd88031d1628a44944013a1ae3b9400985cd0b9e457c24b898e802701240098ee5194e4d2466c8d4b0ebe084a024c103002500de00690732bb6476422540138b120034669915f20e6435c0e0814f1dca352c2a99163091658ec4a8915b1f0a120c0748630801b004c00680b7006e16246a54037816e00dc006801321ae0124053950120a240c410290a6816f004c86b85cf22be125c00685cd018900de006801321ae00dc2e7916322be059c2f64037801a00dc8af8167016e125c2c240b7806e040c8af40a7801a004c86b81b3037656248534049801a004c82886f0806f004c2ae85890026435c0ae855d001a029c9a482652a025e848b1803722ba11fc29c8573113221e422e8429284d00de98891b723065084a7f8d3c801b004c86b8ee501ca00dc8af85cf001a45742a7854d009202dc9a497a119b20ab45598780816f004c86b803722be173c0728ca68093004c86b803722be173c07280490996131c7a68a7280930034aea915c801b004c86b803722be05742e780e50a6a029c23f8ecb1132226c43c8e8b18c611748ad8429001a124422790d70962132c2638f851e9a2ad201bc54922ba15142a5816701ca004c86b803722c6125c2c6813b0282012423e86ef22b501263b3804902ce004c86b80b722ca1dec0c7914b003609c482240b7836601240b3801321ae3b940aa914b016e065481880d9003609cc83c41558c420ea4a3b414181d20af47c2413b81ca059c24b91631dca046409d859c806f3b9401a803720620dcc88041038ba6458a053c0a701cb004c2809162814f029c6a580a70026435c2e7915f092e03160b38584814f136400990d7014e03148af85cf15ce5e8c0e381bb0b96456485395dd258a3372062c0a709b23b942a4915d09ba3f6424b8218814f136400990d7027a029c2e7916322be125c238858d1fb2398ca7a40a7827a06cc00990d72a9240c40aa803509b2329c9a48cd9018a1524238915d1fb207a45e580a701ea005ca7a820304c20e0441092d322c903163af84d92f42458c062892323f2460c99340c58aa2148ca1340a79dca03b407480e5225e3e147ec95bf2a6e1304268830280270314009915f01fe3a140a090a722c6061c0f1813f290e40c40318159020e329c08181270ff6029c7688f84830f3a14321415789ca4572053c1b303c6029c7ec414592a254c20a0ce8501fe337a062d3d9276a429c00981e31fb2540481891631d0a03fc03180c5020754c42678ef1055a4ec42d140c5a062041c8af8159011606cc09387f7101a1eba031d7a1040e124426390f30a22575403140a781161fbc40895c70b4e061a009c0130baa458a009c1630206004c09f92aa8027125c6e1893f214e040c2a4853502c605040f181e51fb245642388013290e) (q (ReplayFast.packedGroup 6 0x101c77740e587ae039209fc4f30c2104ee003913882731f640c140a98e2202a209bcb6b089104d638f824682671e5c6104121879e352a08bc6870c1d01562e98054808f1b8c02341118e422f02081c5d30e8503be143838106a903b60d98ef481d31e3c3c640e587c2135206acc2b183d02b607582ce8143318416a409385822612046c16509b5018e4638fd480b33b14705403f8aae1c4c38d83fd0efd00ee6cd80e880533ab408b817918d9004677c812d00524b343c8400781ca001c54a81331dd639340e987970f9d001e072958502220b2c6d28133055206cc997803b00c200fc00387951f9e39a473f8eb906ee03b41358ecf02b6002417280d526721f143058896800f039401d9585022204cc99782ad01de552400380630022561403084eb28922f040b386e080231734030816518aa00449fb858b0dc100463ba86e0800f0394ac28111007601840999549265e13ac1618da5011a56fc09e813f000e0164008872700d60e2cb4780ad076e024c18c8a40812703bca9b825304b901663b1875f1b6100460728111007604fcadf808d007e5524003958500c20b2c86382ad03660b0c6d282a90d6a1ca42a8801106d20d84049830d21f22f5c3ac80592a6e4bcc22382e51a2617343e283952175001eadf808d0a8a001c2a58011099638ea02cc02d063248643299536807f00ec03081332a9235c201dc0e52b0a044409980ef2b7e07d409c80d5007642a4775803f00c617343a086dd0ca900fe6d291031dd6561404695bf2eee00fca2884470aa500fe29a82cb226609ac83a810b1dd63b9c0fe932f09d635f415681b307da0aa4050820d02aa016439487450ebe1d94056810302420ddc0d8914d102e20640a88911026a202441588e5046e0884939879d11d6164401f4103a89240d4a8188ef223a202441593e6815b00a4b47812d0a820eeca2440598a6a3bac054806b206a0874477941911c900ee09c80d5026607d407295bf2b0a044499784eb05960b0c6d283ed05520234077814f0b9a0834031977702aa00ec1bb80ad020635cc2ba85550a3608346b984eb1afa4fdc06b965d089a01642448d13253a04dc2ee90610f3a1ccc1ce83a326d904de673974f0861040e156968f063e01ac33d8728815b0b943af83bb17a609ec6b491252302442484083a104c6222c197403b81ca03bc046813303ea0444ac282cb09d64cbc09c80d5029e173403181552eee14d40fe82ad036636941f680a10716048405681b100d6206448881410e521d7c01d896b0276413c8508137020504ee218813b03024f2462b403b8e3a00ea0a0ce4d02823ae20aac71b0e4e17642aa414fa8a2086ca34816928922dec38d95431a7e1d0209cc13303ea0394ac28111265e13ac0779537029e04e410d946902d2512438d957f001104e62e6813900c5053e099916c828b0cb4008866100d505067168e191d9d0446072958502660f9c0888a950fb23932088c0e52b0a04cc1f381450222053c0a0879500123baa0a7c0e5028a0444a9b958502660f9c36d814d801245b20a0d5bf2a6e129cac280ef09e2086ca34816905a904460a780e52b7e5614275813307ce03bc03081110f2a39347758edf029a0f044fc820d24b60dea088c0612b0a56fc35a8141052a13ac156808d01de0c6c1c784a906c605540b4811104360b6c2e6808100c61d943af825b09d20b1c18f415586c6115c1c4811f047a05bca3483bb0a4a19e20a7c0e52b0a04ccadf80ef0cf6051456b814d02d237ea0a6c21b05b617342458f1900c5051609997191ff9050699583072d1d04e6ae7800882670394ac295bf011a03bc0a081e703de13acb748139084204cc07295bf0282079c0f780d5062504ce07295bf01de02340a081e72b0a13ac0f781392dd206cc7dd8fcf1cd238b416583771d723b3c099839908420c5474d4141a3a22a5209cc69909e610fa099c14f01da09c41d7885b10ba200440f813910de0822081c3a902a204e4404886123b60ebcaae909d0266040c84c413b8b7e10c209bd04f02d20e5c1d090a1213235cc9fb85751e51039607290b2826709b41bf909481cb2cbc072957501e205a42f841278e2a1c7c2aa4103860e1bf2074d11d1b3641d41cc914c81cb45b4aba8b2f1f320694053837f06ee44248aa823521020e5c8aa826d01e204bc08581cb0266581c58b8809106a20ac056922d224a309c9f3824f05ca0aa41a89180818b1d7c0078780816f15dc79440ad8052521a054c719159901ee79f81a520e101be7b481a1202d018e03193750039018e00e83cd2c325ba45b58fb080c303c40f1934680b318544ae87fd23f22e1a024c4e12a6d00de7ad859c801b0124006814121ad0036024805901c200dc0069073014e40c4669978f22c6175c030405980b256fc267916280b300dc0069073014e40c46698e8500b206cc0ef90a72a62458c93883252f41016674282148093016402485cd006e457c0069073014e40c4669978f0b9e435c8b180ff00c3018c45140598092173401b915f1dca018402c847b08fe055c10c405980c200dc8af804901ea458c2e790d7001a334c2e69073014e40c40a68035008a3b9402c97a10922131ca13807b0432575421487cb09b24e7c8ae4059806e457c0248061215a03d48b185cf21ae003466985cd20e6029c8188105029a00d402280a909b2) (ReplayFast.packedGroup 6 0x1cd43c5923f158a2aa42828aed0d22098c3ad88bd0b122b94b62851f09460ab4283877d0c42072402d8bf9157d098e5788c7715dd04ce1298af315c247ac5778ac907562b54279825315e648fc37a8aed069a04ca129cae509e22722127d32315d5082650a8abc840b1b8c55e4203855a1e0c3ae8c70839359bc9919314835b19bc46541339662006a091d6e90193004c9978e3f0159029e14181c8802704cc05381ad0192004c2bb86790406461a064c013014e06b410182992fba0814a9782d90f2e0aa4064836b0eea1de41bc83e90e5218f411c818d00d62a6a064c01b036645541388d1709b2211ca1891250192048c7f34205853254bc099859e835b0a64099952f0406004c05381ad0b320acc7a68334835b15dc31140adacf62842053c013014e1e1416c8299015a03fc1b581ba815b029c009878505b24efc14c952f2fba080c00980ad06d60fa41f180750bb6143c0d686fe815b0a64a97813304c5029e009820305325f74a978133263243549df82d905061264328875d014e02b428794a108de0862056c2d905325f7400993bf05061264328875d0b12029e28182ad0f01004e10182090532029c38d83e307d2081400984010e8a0b7c34697dd277e02b4127896b243e170c12942638032168a129cccd13e2331a127c4ef19e902b65798ae915da1c5c577401394220a64bee82d903665b240f581e103da091c009801b049e02b4792806303562942127d05f02a2092a056c23f1ed641940d580ad14f108fe59982ed1e8206ac52242058412284414c80a70e360fa41f182d9040a07840f682470026433c7ea911300363df40d5884a840b08245088299014e1c6c1f1840104065f749df938311be17cc4b58ae915da26ec57740a785b2029c11f820905320b7ca9781332dd208f41af8797094a093c1024247ad9250c2102c59f2bce4602053c23f04120a64bee952f026643549df82d90f2e1884123856d0c32088c156932f2dd20d7c5078ad1086a00bc0c684a521fa029c12782150b3e2524102424facf61622123d3bf05325f7455c423f8412284211ac5890433168c37f42099d4e4d7414c952f2fba0862102c797055a2b4451185171e69080e14c97dd2a5e4c6486a82050836082438d87630ec20fa41019257141a0854b6282b3020648dc9a78746844f1704665420385325f74104875b0e360fa4a9782191422080c10ed5b50b11086675395e10776162475a4209a1aa1eea102d7c1267d080e16c925728620a64bee90d5277e240473e9323258e1eec48382150c9a1c6c1f492a9157243c4841912703822aa2008d7e7002107be0f78d310b4a349a0f7c5ad0b4e359201ec03d1f6906fe27d81be8363035c2e68679036224820dfc7430a1a06fa0e5c06f213106fe2c4816f042259bc22180d70b2d01160229388837747b470f83e8836b035c2e6966f1ca6248427d86f9150606c61fc801c830f303caeb8ffc81d349040bc40bf88de09442a940bba3d21d8405f40b994e61b84262859e81570d34055409b95ca2f940988cb480bb02ec05c809b055a1eac352866f075a0fb41fc88e909d64c1c6438ce1199631145ae8707108a0bcc02e8cf50d821b1c6748c9b16e209449d7876506a611443c0405d8bba4b1c962946119e22fb465e8aed0e5e017205dc0b9055a1eac33783ad07da0fe447484eb260e06c405d81871696310461e8c4b0bba1ab40748b8e830f13ac47483ad07f20ab43d5866f0d4a02e40d880bb030e32945a88cb30e0e2b4c17992c51945061e27588e9075a0fe41f682ad0f5619bc35280b9036202ec0da8b55014a4c1c66384b50a2a0a444498be5030e1f6446041b59f465c9c5b1830b115a518493f8b4326b22afa05dcc8d258e02ea0d8c0b9075a0fb41fc88e909d61ed40da8187037606c45a641bba60e13ac1d683f9017206d40c381bb1872310486c8c3d0bfa311a0ddc6bb017213ac0dd8ca5108a2d420ddd30709d60eb41fc80b9036a061c35d87b507f621140c08b592da62d7a0dac1930fb242ca0d8c96b0d7630d4c068bdc830f02e404d85cd075a0fe4156801d0aee384422880c48173061c1d682ad059a13ac1f683f91476296c14880b914fe1aeca668a5081731ed48f580b8830f0ab43d586a514f102e61d683ed07f213ac156930714ea29fc52d8a7b059a177439792ad035e29c45378a5100ba288a04dc09b055a1eac35288e909d62eec75a96690171026e04d82ad0f5619bc96382ad0f561a9453c83ad07f20fb42758a7f14762944b988a5a81370ab43d586a5075a0fe4474809b177606c40c38d4a8363210c37080010c36060e2d4865e8137026c15687ab0d4a19bc47484eb2646241c1328187042a26f49ae946b03ce07940d9946104ba36b20bcc34d0e92006a04dc4eb055a1eac352809b0c9e06c48fb83ad11d22f4405ccb2f28565e4a04dc179075a0fe40a681b1055a1eac33b866f075a0fe447484eb01720c8c0c1809b28c603c46a58dd50a56099204dcb2f2f26026c11f4183855a1eac35288e90306048c37041b1855a1eac35286770cde23a42758a7303061b840d8801b0e92048c19141b189d623a415687ab0d4a49da0c3d2f70dc1060e15687ab0d4a23a45dd4179855a1eac33787c082cf077c10a415b82b6039cb02415b9f9a03ac79041578e262c920aac2ad0999053e2f28cbc8283))))) (q (q (q (ReplayFast.packedGroup 6 0x55c42b4824b03563df47a08f6b16663c920e0c35f070e091c508841b03661e5c33b867f07c2024c38280ff2a5a079c77680551b59018e1af8387082e07241238a1108365524031817987d252240bc4063803606cc00696bf03c228ec52882b11442018c7be823f1ed505e60bc835f070e0724945862118a652c453f8a51205629da0dac00d0fea06d4b648a112a9207020e4c1012995070600687f506be0e1ca18805914a106d600687f514220d7c51188df270607040da91ed2d3a045c6a341c187d206f414f8116836b00343fa8a112706237c51196bf036a396479a41b587b2003400d8a3b056228447b090fd03823d020bfc0f7183d017e0848401265e31cc0b780cb2d3a0ddc0bf80fd1f3a07141dd805f037d05fe00d8a7f13fe29fc2ad8329108e17a20bec3ff0019042639f8a7e819727fc53f40bd8b56021602d80bd002a2b942d4966f15e5016e0da8af100b62b74570817d019602f45708015010a157c571875f0aba1cec99340cb817a2b8400a80850abe2b8c3af855d036a2bc457692e3121a22ec02d8add15d6199c3108d7f22c1021600a80cb002a021431d8ade810b2b840da8af1002a2bb4971890f0fa6016c2e68add010a4a1436a85d1121a222434e84b3021205f65748bfb15c9042620086d500b62b7400a81b515c22bc4971890d111222ec4c8890b111e02f439a873b0c6e5b3c3578601275e0c5c55f8ae306ea0dac5bb94312efe14b44738ad4810b02f43ad8ae1036a2bc400a8aed25c6243445d88890b9a016c56e869d0e6a2bac33386b90c424584c1b810915be1b6cabf84b308021abc55f8b3108320212084c05b15ba2b840da8af125c6243445d8aeb0d7260dc33391610c42222405e869d0f160c4424f91a72e5e10ec15586af157d02f600a8ae1036a2bc402d8add15de4dac48588af021202f457689a1049d02f602d8add002a06d45788aef26d62b8405e844515d210ec48588af02fa497c31082ad2fcd05f6577874d1591042600a80cb95e616a457240bd80b62b7400a81b515e22bbc9b5890b111e17347cd8ae10e6a14bc28f8ae4802b005457480bd15de032c310862515d60424579900915c64ebc31f4109802a2ba405e8aef0196189412740cb836a2bc400a8ae915c2016c5ba8adc817b2b9c05e88b115ce02f406b8ae30196171457940cbacde02f602d8add15c2005457481b515e22bb405e859315bd02f605e8ac515da1afc02d8add15c200545748445036a2bc439a893b126e47ac579928f13362dd442b890d12162414310862b0c5a458444488bb111e085c9d7826915c614743a886570a66277490f856304420424205835c817b016c56e8ae1002a2ba422281b515e21cd405e8adf093e032c5ea8abf14460ccc68640cb80b62b74570801515d206d4578859315d902f600a8ae915c206d4578805b15ba47ac57980bd15da2dd43109161275e401c57140bd89f62b9a00acae500b62b740da8af115c24a3c05e801500b62b74486888901961b6c3678adf15da26cc21d934c8197032c56280bd002a1e5402d8bf9085e0a3420f817e819700540da8af100b62b74570928f120a494c06592c915dd02f600a8abf017a0a441478ad5158a10640be40bd802a016c56e81b515e22b8405e840102fa2b14947817f80b62b740da8af10d3a2434235928515d505f60da8af100b62b7457086dd2d0e2bbc46980cb80b62b742508ae12d6a05dc92c8668817b005402d8add094206d45788ae1017a032c947890524a65ad40bb925881972afc02d8add15c206d457882ad251e2b1400a805b15ba06d4578869d121a22ec2358aeb0ec249741e1870115d902f655f81b515e22b8439a808595aa02141ac8ac8802b016c56e84a1036a2bc434e878b15c22bcc00a8ac50d9202f456a82590526032c55f89a7278a12ec91d40cb80b62b840da8af1017a2b5400a8ac515ba096457985bb15c60a4c25087350926032c57688810c7e1b5c57540cb8c2e2bcc02d8add036a2bc434e863523162baa05ecaf3002a2b14364805b15ba12840da8a230b421c3c2df8adf17f2016c56e81b515e22b843d2890d107a288c34e878b157e02941478e2711b22bb430f8dc6802b2bcc02d81b505ca288c2d081c90f2e2b24387875315c2147c02d8add036a2bc434e87350f1624ec49b85bb017a1e942df8ae302ee05fc0be890d12162414b8b8adf000e49ec1ad843d0f8e00543f788830196318c6f48fe111d611bc1ab8aeb055a2754923839f1f5907260da8f8315c206d45788af300b62b7434e85bf15be1e94485890d0e6a16ec57180bd0942147c3c58ad503922bac237931308bd07262ef86c10e9e0f2446c41b580b62b7457081c915ce06d412988a104c62ba490586211c224d2c57694c100aa0172131c6090d5606d40e48ae700b624945778ef30aee1d7c2fd94bd0765094e4538a2300b62b745708ae50a3e5eccb6d91a315a906d60da8ae515c6188c2dc8830836b06d45778ae10e16188c56483ab15aa4ee431441b583922b9c02e81b50032468431141b583922b9c02e81b50baa2bb439186228393016c2e681338b36017204bc3d90019016e02d8133012e07249568ade83932b9402d85a715cd04ce572805b15ce1694571409795ca1a4c579405b8266094c579985b15c22b2402d8ad5012e0eac577405ba6462bac56f86c315e2) (q (ReplayFast.packedGroup 6 0x50346804263801210848b585cf21bd04262bd932c8197032cbad810884b3100c1ac82930faa216417f9217074a0e9c07382710675094e2d485a719f206bc64e424f8b56332a125c5a714d508d6081805c8103020403c8512844b1b8c1a69409003508862e180848433132c717417d8fea05f20e3c48d03b2071c82f41c9ad1e34fa0a7c14f003506f61b0968f04720e1c13d84e8837706e404241b586ea4d8c116419586be313a0b9c0071456423a08bc41b010904360868116827f0ab4229411793065402088c8cf0b5236a2075cd031c2e2242072cdf70bed02e6000858281270894345403384e600cc0758725153901a6035855080c704440bd404d8b5a16945424021a1523e240d29156802f2eb45bf875316de48743638b99117e13ec5d04011a9ca0134008801706be018c034802123da0fa40f085890b3e13cc3a0402180d2018ca72804d0022008400b835f0f2e19fc152829901260064132800d130a02e43828e3307c254042cf813f03f102e64b585af14dd024e2eb8eed189d01a6031804d0022005c1af809301720fa40f080688173024c03187970cfe0a6407283e1130a02e40cd823481733d745038a3a8127018c02680110042005c1af91ed01ca01a494584990336313c1c38eed050613b2031c085009a539400b806300220d7c9f184bd1e6a02e44eb40698bb61bfa031c0ff23ae237c508404d9cfa01341af977f003e0ab48c28011002e12f40318e150b12167c370899915cd018e00884bd009a0d7cbbf801f055a461400b83e9022e16240de836f15cd0136010835f1cfa237c6274011a98200441af806307d201a43cb804d15425a34bee823d01f61314a12404d80222fe41af806307d247b40348021002e19f404e817314220e1c087823d009a109c0f58093047250c46f0952282e754341dd401180d200841af819502e600441c384e92a720a24b4a4011832a05cc00b835f00c60fa4034926d037647b4213869706be00841568207109a0c840c7823f2a7200420b9c79700c62a841af83e923da01a401080170d2e109c936868b037606b4125817309d10656a72835f00c60fa48f68021002e0862031c063053e109c034819500420eec0da419580c657f49ba806900c649b414f8117049d018e034806307ca06541a381b5050226da0dac6b326e9065603496510cfe1e5c14c8063130a0d7c034802129ca03949458253098a0eec2cf8f4d036903961af8101047e3092031c29900c619fc33b8069004254e4a8583ba80d300841af82ad00fa01dc0ca82a505460a7c034806b0eca088409e81c907c213a4612928b2bca08d40b5816f01ca12b4b2281f2846b0a6403141c9827a0d7c15680690eca0a7c14c8077004215bc12c8a11070e05a40e4823484b304f43b2807700fa0ab40b793f92dda08d694595e5095a5e92110c195046a05ac0b78165053e045c1104235846a065414f8117142205840b4824f9a8e021211ad33b032b0d7c1f491ed29ca008400b8195043307842c481c18b3a01020cac66b06be0fa403e8021002e1e5c36996c909d205cc0ca821902c2070210cc1950da60e240b281c183760c844af8552837702544b68552832b1b4c92282c913ae1bcc190417386be0fa48f682ad0f2e0c1411191c129621d941218ad10099024ea18937d012504ae3cb834f054a00ba049c4df0aa5008600b82ad004201fc03b83b91c7214ac00b8021077228440b48921012602e627984fb0431024e01083b914220d7c1c3801701722824354802107720d7c1c387970dd61bcc0498012817305a403e879714121bac3208243044a16243f28cff0dfd008600b8021076e192c3c2408390de1912036c5af17890086490801706be0ab4262834700da1d7c041812b139616640b9838900ea0d1c49085530916008407d900d017105ce3af8797154501b61a384c51242005c1af966f00da040461291ed07d2272c10c406d80da59bc1a384c51242005c1af817307024a2c0dd823480db59bc1a384c51242005c036817381fe0862036c01707021e1200bc35f00da07041c4838d02e606541408017049e1dec945865d23da1a5c19092c7084d093e1af81c11e3d088606c868083830d7c0b6822103820e4c1af816d0442093c94582538512238a127c24f06be05b411081c105c201b48f683e9293e199470a8253003e23fc7a6868084a701b4335824f86be092c0b68221038201b424b86d3053e5dfc19093e313ae13ec2c6424b84f609dc1c34221847e10aa0e0c22106be1dd41c3865d0ebe1dc43ad81c102da01b424b928b07d21a5c213832113ae13ec2c242218f2e084a0e0c35f0f2e4cbc8f6969d04261dd43b8838703924a2a036c1c10ade01b40b6983a80db07048f6867f29f24cbc24b835f055a0e241c68173032a0a040108347002e090c07f95c50b1653cc03641c1892e0d7c20d81c1256208841c4817927da03ec27f85091242167c80694c8844356d40e0849706be1e5cb7483e9291219fc4c7849707120e340bc81950502090cae293ec83830d7c24b850d02f213ec2ec96c90f2e084c11081c0847f0a147384221854a0f84b22833f021a07ca0e0c35f092e14340bc95b507d105e61c4838d050210e4af0406386be105c20d81c1148a018c0f6817883830d7c1c384170392006c1238a11036600340e083e92d7e043c87e81e103da) (ReplayFast.packedGroup 6 0xa44c54279805227e213ac029263d09b601489cc84a700a4672424580520ffa121c02917e108d60148c1c846700a45d5422d805234aa114c02914f9078e0148cec838b00a462441b98052327a0d7c0291ae906a60148cc0833b00a467d4129805233ca083c02918210376014859e81970ab472f805303662a540dc938311e2032c06e84bd02322a9407a84e509ee479c1c68b49071103760658e5f00a606cc54a81b9270623c402140cb80a606ccadc87c10dba132406e40b38052168202fd54922da05dc065805f0bb2078c107952d02ee45f47f390472aea041c0ac80b30eae006cbdb80e705e204a4a1c869a80bf05dc6fd820f2a5a017c9c587bf0e36313a02fc05f131102ce01480b305960244a3c418380521fd20bec02919b505560148cf6828305042ec9323255a1d8cb6281552f3601dc977935082ab5b14a96979a8283176499192ad0ec60794ab34133817e49149d7813d04fa10da088c5ef144503e67df8111032603e46e48649035206ac7cf88751e4503e69c180f882233efc4f08fb52706201207ccafb0a8503ae1f680ea81df00a466740eb929221d449540e987ee004205dc0290b3a1b841e840b9805205f2055c02918760fcc6604093805202ec21f405d80521672017c0ab005304cc8c78029046a00bcb369463042a353c0d780b904ca020c11a82ad00522eecb3694631a9e017426380ff28d2129c35889bd1b863bb49588793017e4fc42a980710716138c0498242817308d401780ff042a59b401494631a9e06bc958852b006f020c6a5402f855a00a4b3682350f2600bc0c980b901d201743ad81af0a1e1ac42638c0b0daa00dc17d82b507662ef201bc03701dd03a602e80f9046a166c01780e9021e55c405c83770f0a0ab43c0875d06fe00a4a1589df098e5dd2074c0e9010603aa077c029046a2af42f640e981d602e4074802f055a00a4b3682350f261d7c4f980ef01f21ea4605877d0f020a242cd8ab1098e51d41d986510db2002421081110e1103e615692b9050d03be01b80b881d700bc0a08192806f01741568235001e00da05cc0f902aa00a411a80f901d603bc05c81830052186a0aac235108503ae11a826501de00a407c805d0f5200bc0c9966d051a03ac0ce86df058216a403340eb846a03a4132966d00ba3bc449c859b098e055407582531999055611a8265194a16a465940f981d208d40178193005259b413281af00ba51840aa8ef10a1e131c55e942b01f224e414b80eb0bcd055611a80ef1e6603e6014835281df0ab411a8f6481cb023cb0793ed08b100be07c802f01ca00a4b36864f055a1e4c566871b047e5aba072c02901d259b44789357107d00be02e80f901ca09b40aa8235005e003c6a5402f81de1ea4b368029046a0d34156879304e607144298d4b0ebe0314148877d06ea166c2928523143a00bcb81829d262a08b41d9830909861a2a0aac0f901ca09b4014966d046a193c1b881551a95039601480f92cda08d40748233048a08a40724245846603e407480ef0bed08ce1bb837f005203e415e966d046a0d34074879300ba263c3d492772d5e3bc41ea876d097e09e475d89391b3a3cbc69083032a923e941df83b482ab1e4c054829081f3006c02e966d1de20acc0aa802901d259b407c857f04662d7207cc0f901d259b411a8245030208cc5ab827516c63ccc15c4275846a59b42d48b56848b03e407485f707da00a4b36806716aa09d41228cd0856708d4b368b4b02aa00a4622832b171e03a42fb8c3d187e09d42d48c4a84eb5ddc20e9368848b5cc45f24141805203a4b36823502422d5c61f8cd7198a33741f7818102822f9a0aac2352cda03a40aa808503fe2d5c09c823381d217dc382837f212d055609c909281f31c1407440ef8e7200a4b3687930c9e5b5407c80ef0d624ae437d8785092a09d2014d4e5046600a43b38155298208d413282450b4e1694648424580521d9c0aa94c1046a09946168cb4846700a43b3823501d20554132966d035e08540c984f30c3e02143ec81ff1e8600a43b380e902aa530411a82652cda16c42d58b72833b1e4c119415582aa00a43b3823504ca16a4c1583f907f5055644b802982aa067467c824502aa5304a72805d2cda3bc401481af046a33641598d330b4a34a2014c23519b203a410a819300520ae651c8d9c848b08d40aa94c10b0505563c980e92cda0ae412286cf130a46843ad81551242178415686a50f4628bc2fb4245846a248415c8245058f1d7c0078154848b09143a042b980ee01e42218235098a166a0cec7b5046a345c0ce8245846a110c279859a833b08d4a848cd881d329b40ce80e90e7204cc35882b90f5a0fb4537849507f20ea452882c72eee4c8c1228a44858f03a409986b10e721eb415c8a6f092a0ee4007875f0efa0a2427a8235299106765388a23046a16ac53940e9857229bc1638a23033a04cc53d80e90b010b1e1638a7b02661ac4b3694e311f206bc3d342c7846a29cc2d38a7081d31d8cb36801f01d10b06b368200829f0d340a74133846a04ca15ed66d2d6d09d6b36823504e90ae65388235079506ee0fa81ba856716b42d38d66856300e457a84ff01690aae20d933e85231e4c39c875f0e510a3611a8d16828b5ba40c68030805b00b40128144850f08d42cd4275a35620a2139c3690aad09b611a826484d3))) (q (ReplayFast.packedGroup 6 0x2e4b3786a90552296c06b8a4505261d9c371893114a229fc3a9924f0d92246c48f920304b23b841248a7681af035c2c786d301721aa41a08295034e34045e68375055a031432e976909c259bc3a040d789f629ac06b8a6f24ba171453f4113882a11a2088c1112286020c4ec4111a286461a052ca7b0133044405280992eba026400f80a5010a47a46268c9c81332ea40528155188e1a4404c8084809b107c02640a5975205540898111014a1a440e78c4717de100c1ac98230e6a32ba089c11102262fe4997840117de25ac0aa89e519c5044e62381cf19f2044c0aa41198552044208bc2ad02310446371829681a7106c02940999eda0f12029d2c3009b5e5402687bf00a622cc04c85cd003a29e2064c28926b90266bca811d0b9a01349c587bf00a600745378a5b14f644648b5856114d901360429795020656e40d992bb009a161c55740738282162200fc0730f2a014c3dc801f0a0a143458c841b083203242c485d30ec64d940888b2f07b20042039c763003e014c0648589023a106c04c807301090326064805308361d8c9ec801f01321d84b6285d909f6175c23b853c8193045c029841901a628341ec841b0ec64f6404c8761001a57f4b6e825d00360324017874907ea2cf41f88b4281a7034c08bc11700a5034e0298419013216f4b74806680e716f46654053a47e1d8c14580730b0e0214adc92e11a8e014c1d48761116657f4b6e825d003601640698b7e80e756e404c8e23265e019c1a6801b0b724e9c64d40538516007cadc80990ec21d6c3b1870b247e014c71187c100e6162408e8d9880e7014c10786f700e641bc29d853f22a60b4c8a840738cde4d74341956d1572176435b40538b0e4b840428d472dca453c7ea81d520dd013602993d900e5007e3ad8265003e026405281c2803f02640d785650eb61d8c00f804d0386106c29b852101ba160c7ca85ad0b4a0bf2026c099027a14dc026401f8132007c91f85a500cd070e2d88084835f02643ad81af0a6e2ecc66641af8eb602642d88aee829f584431e413d8b62288a052c41b265d026605280990ec632da04cd23f0ec62e743b1813d0836053c3ca87b90ec2070c5a981ef0d52026422d8479046e08d424e822d035d08d67e5912109ba3242116c22d08ca32ec1248acf01823f8c3038fe8845b34941248c00835f1d843b1874500361414bf68c7d0c4208b417782ed05ce37cc6f7826b046a09240d7426b8d3a1f844628be310ca32ea116cea31f96448474f82e905ea13741168d250d3a471a11bd7a723765a520f7c7630eb61d840e18b5303de06a45f18cbb197e32f4348811d1152162419483f7024507be3b18b9c829f1d8c5ce87630ec21d6c27d81a917c632ec65f9177197904f60e187630e3656e40a781ef027a4cbc59f8ac126362da20a7c7631c464cbc0a741ef95c62e742078be2827b04f497083ea83871d8c154923f029e1d843b18cbb247e2e740d4869f14de1d6c65f801f18fa221448683d3196902963b180a5247e2e72052c1c30ec607bc5a9869f0eb632fc396876119762f8c38582e5051e053c11b83ed25b2243441e927b10ca5a143108cb92c1208bc15b801f18fa029453742378ec607bc0e18b53001a0fd453741ef83861d8c3ad8cbf0ec232ec5f1871b053248fc5ce824922ee32f435483f705564cfc1f480852552196483285ab0135070e3b181a8834f1b4c35482951a021b92016c79707ee00b20c7c72d30366024b8a415d8eee3c1206fc0df265d034600780d0806b1d0408e966f006902d607f80b482b319cc34382dd048902d62ec9544806b07bc6bd8baf1ad90016aba8ecd01ee02d401395bf000a37ec9ed82d105522f4400d90b3208e3f9c884803501ce09ac0ae818f22fa056437487db2f6e20ac22a85eb046d063e76681712aea03dc0d3818f0435057623d844f22e6120c0ae41a7aaea3b3407b80b5004e37ec9ed82d117a2006cadf90b31fce4424073826b034e45f40e1847b0906113c8b941c3a08e45f4adf80050dd21d5cbdb41a78ed23b320c7c53502863b3407b80b5004e37ec9ed82d117a2006cadf80050b9a1e7c77f9173208e3f9c88480e704d6063c8be97b709064d120c7c5d91d99057613f917c828756fc0a185352a921ec48408f1521663f9c87785db0426501c2a384dd22f1050e2e681c3028656fc4cb808482a7414c0eb8fb6827b0a7c99840e182a65442068c66d01a243bc2818075025e4042068c075025e1d7c68f877c80eb0bec17882df0ebe420409e81b3055a1df48be90ef02ba0bac0c780fb01c203d400d8f991fce01d48598b2f0dc239ec4f681a705ca0bb426c91791c26449203ad08105be0bec3af82ad0f020bac07a8fe701f63e64043877d027a063c00d90ef22fa057403a916d21c6034217dc2f1210204f4b2842f38f02140c3be42f1a102176c02fc1dd03ca5e5402f42eb855a141ca3a878085bf420416f82eb22da07942ed826485d70b7c200826505c35e542ed81dd00bf017c85942df827a1734b2886e0816f083c05b42db89f21b120e0c1b90466090c43381a8805300a40e042d5805210fa023c029008d0b3e014888c859b00a433141cf8052073a165c0290cf10b260148826858300a462842bd8052191a15cc02928910ad60149478856700a4347429d80522422148c02928390a3601490d0850f) (q (ReplayFast.packedGroup 6 0x105c05c402f86420214017841703890c861de80b885af019c05c42699ffa213c32a82d704d10056611801480cf1b8c033417b8dc605ea065c0cb00290c7e711801485b70b6c00a40d781ae0052017c6e3005d0ac61588014858f0b1c00a42198dc60862040c6e30101066e0cd8014836306c400a412b825600520dfc1bf00290046008801486373ee400a4319afca005218bc6e500290c4e22d801484031b8c10040718dc601c2167c2cf0029016e02d801486231c0c00a403980720052187ccff0029093e1278014861b3acc00a430b9d6e0052184c6e317750c1ebee8014860b1b8c6a7405780ae0052104c6e304110c0e371886285ff134c00a42fd89fe005217dc4af00290be61ed801485eb0cc400a42f1909a0052177c95f00290bae4e5801485d31b8c3fe42e788ce005216ac38100290b4e5058014856f2bdc00a42ab868e005214bd66f00290a4e57a8014851f1b8cb2d428bab8a0052144c6e328dd0a0e37193c284ff1e8c00a427da9820052032c065002909ae931801484bb254c00a42598c720052124c345002908ee3798014837b1bb400a418f8da600520b2c6d1002905263678014828f1b3400a41338d520052098c6a700290466325801481f31b8c1a640f386820052076c505002903a6279801481a713ec00a40c186860052036c50b0029007e033801f24b9005e060806d0136308c5d680d3120a085c00b85a91449034e1198a4527c24cd459e8bf917450306522809b00da06c45d0409b813607545d6409b80da1ed404d80c1144a16fc27d8b988183026c13285a90821026e04d8a4504661ed45d48b3d0e5a34343e88016813703a4036c067148a2eb404d806d0a4d026e0338bad173e16fc2d48b991742026c0998ba481370304119801500ce2eb45bf835f031e026c06940c180ce005420080c1148a08cc5c880168137181400a94f9265e03b404d802f031e2dfa076c2a306ca03b4bd38b3704760a0c24c865081db0ab40da891c81a703b41f5818d265e034a076c299054a034e018809a8183019c5d6409b82322d02033d23f01f20304076809b00ce021204dc0d30241019e033801f0b8216f45db8bb50136014a076c067173d03060338b9f00ce169c5cc409b8282097403940678136019c00a88bd003e162415682f280cf0b9404d938b00ce106c04291eb01e5019e04d938b083602148f58401002a0f440a4816501da09240a3967d0262030464b8bf900cd04c600a82f9026221020b2c0850b6a2f7a0a4c085264616d464c40ed86564e2c20d8085003e47ac0a388652cfa188407680c1138903b604291eb01da1dfc2da873b192d051e46181318f9a16d40dc92e3191d019e172834d002a019c00d85c1274d026e0ea80f901360964172808501e7007c3df80f3042a051c7a340f38b0e57740b2409b84b21e5c0ea801f055a052413591e905ca4aec13e801b01e61704060809b1f5d03ce00a835f05ca32449d38bdf07ee06f40988c5901e509f600a811d03aa5b742c4426b83aa021212cc2e5003e4ab4294825900a60504039808504bb09747a395dd1e6909762a28a0e84b309641e88529042a017487781ff010909661e88529255a288c2da8a6a84a317344b4424f8f2a3282113c5d905e501ce039805283fb06cc45140a98e3e02a209bc1370a4d04f60818324826b040c768412989e60b52080c4011c8d027e3af809e80b7040435e404d8ebe123a00accad1996013467a85a90029013600a804d00b60b54230404d849e005602681350b920052026c13d026a35940fe804d027a00540948bed080a31aa0fec01501f2178a09ec0150b7a32f409ac015026a332c2e18cf4826b005495682271935005666b801514f204d467a8053083604dc0d38352826b332c09a85bf193504d666b801514f21ed4665851f0a4e04a439a878b17da1d4c0fa8cf106a604d42ae825119d20e6c6708bf916ba1a7c9e3924b121622bc9bb83910edd04d65f681f506a604a439a858909fa04d40fe894b16ba04f45d3869f0ab233a20fac5770ebe0ab4179823682f71ad460b84d682cb085479a40cb819607d43d186cf26a61f0ca80871b02f6059476a417b8d9e1f0c38d80cb03ea4d4c0bd40cb8196021211bc5770b1108d68fa8a20845b0d7c1c34223a2ae40d40d190a880d34704111876508da01a20f7cc612b09075600f96d6838701645c685af170905060a08052829f053c6fd41738bb22ec20aac2c5071505163969714827b4ebc922846f04fa094408184370aa6058c877413581be1622089ca0f0489018e0b1806281f3007c8f4402d828a1d7c016404b8a4a012c09a40bb809a29ba049c2ad03661e5c1af821500ba03e404991d3133a007c0a48215166a151405d40938366085404940f980ba06cc5398093800e03e40e88172809b013429a9186809b024c0898a73009a294436e8a5b258e4452089c13d0127024c3ad87bf14b629441ac84010a6a055453c811d01261d6caa18a45055a38e43be83a90c424dec206409382aa08a452d80930802107453c8a7b14a22914348872d0226180a049c1550126014c53981c30b5a2a220e1c05314e6024c0e185ad1515070e114869100a629cc94280930e5a1d2c2b281130c1a242c457876b0c4e16b4543415582aa16ca03fc07f00ee15f429541af86ea2c9a0d3c0530aee01ca0aac75b01af) (ReplayFast.packedGroup 6 0x3e61568691263a503a078c5951a9503be66e80a580ce064a049c00301260f6499780a4816b02141668274814b000c1bb95b50126589c089875f1a96019c0414093ab6a000c1bb8767055a0dfc12282a9014a024c41980092a921e043c2916b229e44143ae815f2f4e016488f821f0461024e05280b5008e024a05ac10f010a4e0c10a8199083e351a052c00306ee0ab4ada80c50f021e140e2875d2cf609146a586e106fe0f5414a964f027a2c9c9a6830281270814a154003814a000c05a953f01264dd205ac00d000602940e680b50356067c00180a506da05ac39e827901de02a43948e5113fa3742077c75f1a9616bc05540b58306000c05280b501de1d6c3af875d0ee609e4055861721e203c41f993d081e316bc0be40ef9cde0df2001c003016a00b602e90ee800703c4006800304f202940cf802d0b7602ac03f942b01f100b64c380ee8007000c0d980a501e25524b64822d2862069c02c802f005a00da0d3c0f1001a000c12183f5168600b45f18bf30b762f92001c0a501e2552400680b50ece021400181a720be433c0d681d114420e5c86f8427062a3cd20e8c0850b6e2fca0d6c2bd05524cbc373842717ce0b94867905f02a208d4510801b062a4b6c99c41a7810a09b40ff82bd19ba2f9c5fc8c31078d000e0428ea50846605c00140f1814a0ab43ad8795042638e205ac0a5034e074405a80a502d2086c0789463137a0b8c10a81b323ee55240e9802f064a037c0d6842083a7016418e8db316fd074605a80a502d2086c0789463137a0b8c10a81b323ee0de416c800d005e060c6d9831d002d02d6a3180a502d226f41718215036647dc05a837905b200bc006818323da5b2447641cd8f2a1d6c1be40b5814a1cf405a85570f021e143098386834f1cf43ca875b1525053e02e8ffc814b029402e892a814b017405281a703c2053c31e932f01ee023c395946908b1069e02e8dfa814b085405280430f2e38dc57d832a822f02142c48117038d061600090dc82735ed415c40d78b0600a2049d6e9012606cc01740938126021205ec0b7030502eebad82ce816f0adc21040b3855a09cc394401d94e200742d480b2803b29cc00e80b30b7e034c53540b3803a02cc06b85b2816729fc00e801f14e6545400e8a7f14e2007c53982f50179007600e80bb00ce461a00ec13914e202ccbbb8a7f039a07d400e40b382a602cc00e80b70aee1d7c11b95fd2d8a089c6e18d1e816f02cc042806714e6085402e90ef1cc207345c040b3803a04e40c28067016e017405984f10bd102de00780d100ea29cc09780b70bb506160338184827300740fa8139237229c400e92ad034e092c0904139948a007404281d114b6064c2048a71027216ac8558a73034e10920e8d1c303a5007600e8a7103a2088200ec01d03a7019c53f41d1803a019c4b5801d036629c40098229005e0894b4e83ed14f61cb439b8c5b0b7e2434485927b115e2944535980304aa29da0e6c5a914e500763d38a5b255a00720c2c1850bd106ee15580c1061506de16896be828b10e415c414181720a4400840c7810a031c7ee81d720ed02960c98144803b050400e80a5036e02142e388f6836f047403388f70b5a06da052c0a5003a1d54652401d814a050408e80670376073400e808503a216f468a41d1875616f460041cd84ca07341d585a5180107362d28d148377050408e80670b8202142d381b784ca00762e6801d03a616220a0c795039a06cc0dd92c50282162408b81b6837707340dd85ab04c907360dd80a5010a4c8cbbb81cd04ca07442d38b47121a49ec90883ab11e630120e8c0670581073699180a500ce01cc2ae82c11b4e12da0ddc0a5194a0eac5f241b783663cd49708f46814b02940338152814b33340db9777014906de0238c9d0b7232fa00fc01f063e09f42e68053026e02ea00fc01f02a7064c021403da14200f484e4123a2da06ec0218123016e0172091c1bb22da048c2eb826482471734030c05d22d9010e0218145010a01840e681d12946058c7d74061828a57f4b628dc30086054c04240438246040c0a28eab036e2a54091804303b655d40e9404382460514078821102e23aac03081b7152a05042a984e52aea010a0edc085000e19c20e9c01f028202ea0dbd1d1028a02140db81d303a2073471080611bc906de0a280851c8a07640ed8e0f00c2375a0a2c123010a040c950412380ba082c0a28123042a4e0c042884f152a06da105ca7323360212100c2450711051610a808504161e5413784e50f2a1c7c38a8085154a2c342a8814501d2000402e8fba828b037478a4123842a3d1c042408d81ba213a009c3f70026037c046885f2d7a05a4508408d87ee048c009c3f7002208fc5fc829923da5ba43cb8145082e004c0428a951e6a0804046423f87ee00441af829923da5ba411f8e59011a105c141828f0d6502360428f350f2e023487e8a10828b019c200835f014a25ac159873117d20514129432b810a38dc54a8f34865301dc03c832909ea5752194c42d23f258f4b2f96cf12450c9600993a508410386840917d224a03847f343239cde173c786432181ba36c216bc9f70b4a20ea100c07d24d9071638687150f0103e602e90b281af02ec3af80d6805f021416b802f038a108400b80f90d221004100801b06562d0ca7589170f9a52a42f341c5810a)))) (q (q (ReplayFast.packedGroup 6 0x11e2988001003e2d0c5b180471f923eb41cc8fd2808f022c176911120c6054408592fb1006201c40787f1031216fc9fd403587ae196c41740338366000415480df06220c6421080090cb6440c7ed9133105e039c005402f8f2e0562015c4210012048a00dc5cd0a4e04dc02940039b66005a000c02b0006006c042800102a6237c021893f020618f484083d903b245b2015c01b000600040a996c501fe010c49f80670bb25844aec801309e2028cb6f86f88037000c00081530f2e010c081811701d6025a001c0010b9a000c2c4801b023a149a00dc0010006162400d8497055a040c2bc802b006656d4bc9892b036e023cb5f88ff287a00bc009968f09e20d2439589f32e5201ac5e9867b022a0932019d1d51d9900be24b95b52f2624aca1e803280570004001858902061d8c2a5802b005d00ce07d8d73071500be00381f28057000400185890036040cada97932d7e23fc00984f11171006e2bb82ca80070ab400085d900060bcc3af82ca800700042ec85cd00064c8c293802b0036078449f81df27e2154cb3d848b189e13b41f68f9d063a36cc04c809b05921a84066401b800600042e693230a4e00ac92287650bb2083c106810300361c7c39385230a4a02a462780052aea0d2410c84c109a203540848bd32f6e1b64024861d0bce58342a681c880371734293801b0aa900ae00180010b9a4c8c29385d90206006c2ec942327e2154c292848b0a8213b2001c0030002173449f88fb0206017a00dc1e505c1000e00085d9041e08340d981030b9a000c9ae80c927ee54e46b98281003600bc02985270aa600ac27297bb1b66026404d8b8f2d120382015c0010b9a014c2938553055a11cc8fc96c7005604b4bdb8d51230100be000820d2a72006c9ae8281041e4fdc6b985d90366040c2e681e103ce04dc01782a921663f9c16f83832249000e00085d90366173400181e103ce04dc0178073024e4fc42a996e90842122c26f84ed047a0e2c019879b08e500ce000820d09160cf400d829505ca17640d9810309e2249cb3a814305d23f9c16f917d1f3200cc8c040038002176408185cd00a6149c9f88553091613b4130800309b213c427281fb2bb200d48e0804e806b06cc02c916d1fce0b7c7cc9155224a571c0a882f71bc5000e00085d90b9a014c2938553091613b49f8820d055a040c040847323f200ac038812d0a820e2cbdb8059045e35445f4973b020d00060018001008e0852001c0030069010618e8db30385000e020800100ea077c0f081dd01fe000ca298eed06125e0ca3192b104360c149f88553024e02fc2538c4f0716138c6388209057e0c746d98017017100d602e8003000256dc0208075006a077c0ee81b3210245f43a0853b09b23bb45fe4035ab6e0774b27967b210245f401a904680eb01040018001012609940598ed1051242cc03a95b704a2029c052917c80eb14d477692b12f6e411c0fe807481670004776805d2ae902960c08565014a35aa053ccbf0b5e2122052c5a91add027606e800481270104001800100265d6ca2a92d10035013eb3d838a8083085400040358a7632fc68181fc80030174000402d80121084b27921a800300d40018041005a160c000892b2d7e043c00997288083000c13286e100063d3400090dd2f2500d60018040805b3d7c766800304ca06143704003806a00b4001809301ba013c1bb8bb1099e17da027c02d006a013c3938b232c4e126c58f838b1fee03bc2fb40938e4e024c5919627163e3b34aba80a70715024e1bb8ecd2f6a55d2027c03501260ab4001800100ba031403f87e906ee0edc04e403581660ab401a875f0e521a1c5078003014a037405a9463022602c4062804f035d02d605982ad006a1d7c394802d000603141bb8dda814b02cc15680350ebe3c543944035816a3bb402e80a50006024c0d980b52a0200b4068802f07ee07cc6a59405006a1b82068c00703e102d605a80d1005a17da068d2b101a20ee4b2840d181660e2c15687850f022f4c3ae80d10482518ca0040d1812606cc017802d0006044412240b58166024c0d9802d000602d407b97b501a103be04981b3005a000c1688da5005e07da05ac135016903461c582d1005e4cb415a40b5805a3b32059c00306e21c6c390802d0166017476694512ae9029604980a5008f518c0238304816326f4a3182e302d204e2052c05d0126000c0908f330dc1024e021802d80060fb401687b5012602149a080b51852241410b84130d29024e0498003014a017406891dd2f26125cb5f88ff07ee02c2068c0d100ba02943708d4a81a30c244de946302ce07840ee805d055a024c179830501fe1c543ae84a728d2086c6388209132502c6122943d01620512052c2ad0126000c3af800100fe03143be83b700ba027629a81b30ece0344823807522fa329c0828b292f6e11fc092832922f100b600180ef0ebe0004016806707a20914052804700ba57b43ca8067055a2b440cb809d13e6011c0bd86e0814b0294016c0f1042a3374a5a802c81e3000c0778cdd00ba0342077c0f1033a03c407c80ef01f202142d881a881f31d6c03382ad00063ccc0bb8047179e06e4119828d10d249ec45d81c10efa078c31086370566503a078c0f10006019c799938b0802064c3ad80670d220fb43d089050a2a243445d8177008e03e45ef9367186d) (q (ReplayFast.packedGroup 6 0x400c80b9002a0014016964f062e0b4c11e8241156e095468b4019801600346da90dd01b2001400c943d05710066006805d2f25002e000801f00ba00040a48795000a002c0878b4f026602e2005c00102920ab43ca80050e56002c0998c0b0ec6007c16b8264802b00540c98004802b0004002801507b2004200ac005010a268c0e38095022a0642006c055000a0874002800101da10ca005c005048a03948064007871239a470382b923f900160038001001603b40818004800f017401e8021001a005410a80df000e0064000824f08420532010c00b0139001e010800d00020adc00a800b042a518c4de80df000e12ac254832d00460b8c058816f0711008e00a82150042003400082b7000e12ac254832d031e006414980f30266002c16e80230472086c1c78163023e1c6402595430e81001e00a80190002063c00680f328c6008415b8133001605fc18382dd06ea0904ad380231baa086c0a5816301ba5b040058f31001a000407982e50552001c5e389d12dc614c4022827110a1008e07f80148043005400587970e42008406e8e4d1c0e068c0d08edf0272372a010c015000203a44de94632562370c09392b4802b017400a800b1f9d00560058023011a00340118001026600646808021001a5ba4000818f01ba0052011c021001a010cb74801900020a4c011818f1a0a00aa011c01900160174520884e804300043ca814900ba00340058268802b002c00484211ae1003600580210bee010c0068019056a0ab4000802f0362518c0f28015001e0b1c02b82fd0f0d0056000802f008606c46a5800d048a00540414021808600bc006800b000206c4010829727b603dcaeb97b50262009c0128023048a26f410d835f2d4204ac12b80651ec61d02010c021005e00040d8805c805f003400c800b000200cc12282b50f2e0d7c017958527b603dcaeb898504ba54b40248025028e097c77880352f6a3b2201ac00101d900be01a800d048a00bc1af8019056a00cc00580430366006cb5081e503ce083c1b380170092015400596e302760bb402385410395011e005935d04ae01bc68e403580ba00f2019c00b0bee002c6f3402f83aa010a010c00b1d99003600c93810019006600c867f0d0e2614010802e8057002c210800916f9008601080198d12000400c80430d0e0adc14b867f0626002421081b100c100860008019008606c4005802b00420912015c00b0032010c00081b100563abc5df80fd29da0e241c289152ead00ae000819b25621102010c67f00020a8c14f835f137a2efc145819b20290066344867f0d0e002c0008019004200ac0198013056e002400f9783137a4d4c0508eb1006a018c02e8c0f0076073c234829c806b1a2433f8687057e5f041c54033805600cc01a803d801655d201ac035048a0a7c152802b003200f4081804680933e741a540478002010c10d80dd02c603a4365403d81fe00aa01ac01926ea00360c1800c806703dc996402b805619fc3438985005f002c2fb402b80320084344867f0d0e002c000801305360adc004801f008607dc3df80cb03de1c6c15f884f071603749f6812901b500660058019005e00ac0a7800b05860174427402b805e0064021802b083a04840d986890cfe1a1c00581e503ce5e0c4de80a11d6200cc15f82bb07160174ad5800b27e22f1cb71813b1a3a0a9c176806e80671a1c344800b0032010c33f802f2f0602840f2802b03aa0484627805d181e073cad593f1015615945e3402f803200ac02181d5083a002c1228183005e0174607402f848a4cb404893ed045500ae005802b005e2f2c0ca80b88033002c000801f005600bc01983df142206549fb93ed1ffa05e400c40338002007c01586890d0e002c21080bd0542040c0c3402f8d121a1c0008013016d00ae1eb8421052a0912010c02122da002c06e84cf015d0086021800b0206088c6b886890cfe1a1c33b820f01aa55d2005c00b02060174005c00b004205a407b821b0016008400080ed0f61008601080428017010c0058021800e1a12005c007036600040b48eed0362007c00d820f0a6a00bc01a80330056056c7c08fd7225a00841bc93f7077635cc87f826109720abc0054021a14a3e040448fd702b606cc0008cef1b2600840f2807b02a24bec40387f101860b940088420805705a40d98001008e3d3c7da909d010e0124677803d04e2008419c81e505ca347401594310459012684e836d27ee2a5c6b9818300924262023c1a51eee3c8c045804706da4fdc54b8d7303063da4024d6a105da005a023c1b3000233bc13892970672008417282ed08423da4123822c806b3b7c72681a51b9500ce0b480011dda06c4a9c802f0036007c01982ab0022030416f812f005500ce156857500a252e4549402fa562001c77681690036083c0178033006a0ab4000801f06fe0dc41bb80470f2e02a4507804903ca0f5c3b282ef0aa50126aa481fa808f00041228421001200ac15482f91dd63f6c8a68f89223a440c086847b01c618bc8b44035800202ea019c00106024e4c17391bf237609ac15a402f86ee0dc41bf81691dda006c05485350002007c00381b321f200bc09f8765006609141de96a1002e00d415a81e5008e0cdc12f4047a1f234740239067221a44a40a892fb07324882023c04700920abc79182ed1ed101267e182ed21e9) (ReplayFast.packedGroup 5 0x6d40c78249019d002e004800703aa020c2934009802a000e0038005000607841ec80190159000e0028007000203fc001816f003251a4a4682ab0376075402a828504f620bc00b400381fe4ac400480070f2e00140008003047606f43c280130036059c4de8bbf0016016c61282ad050e081c17883268037001c9588001000608ec3c28013000a03fc004893f00da034c45b80c7000e0004106835f05f60122001d2b10012001449f80070002000c00f805501a622dc18680210026031c0c6818b0016006c00b828700d220ba010c00103622abc04240038012001c002800102ce08544de830d04ae000a00cc17300020854afe81bf26b9002e003800100210026b3d8004800f0014004810f000e04b2004c0090042009400c800b000a000416d82ff11fe300c06c8001048a0dd418b40098042009400c800b000a0004004842105b60bfc47f8c0301ba3d5a00cc00b0032008c2ab80270401008e00580010032001c01180f505aa1e12011c023003200ac016802f000a001c9ee402f806600140f6802e8067002c0008033023209dcbab838a8067002c0008c7104b2080a017c0010842063cbb480b8805b002c156875f0f0100ae00396508033002c00c800f006d008e10a80148033017400c92b1201900661c483632e520012003c0b900160ee40108007003200340b4803f004d0066000800704760084003800b07720064bab802702d20584011402787160b141c44019800e002c1dc816d02ae05545964007800204cc010800b07720ab40028025003209640a3875d0f0605c40b6805d0236001c60540258002002c00281b1032500860058001052d006600c800b0afa00da00cc019002a000403e80050042352c01181e903d60c6c1314023800204cc0108d4b00160ee403b800502ea043c011805d02ba2d3a011c0150002063c0b28b6c804301fc005401980160ee403b807d000a000449f82eb02e205a40b3821504fe31c40d981011d1e5a3c00c804d0072027a00cc00b0772000413f80411a95002e0028001001624fc00c801f2366059c10a9463137a5e0c39594810e361d8c3b081e128ba11d412d802102d20e2c6278245058a09ac02e803b105e14f45c240218016000400c801f2ca1006600592b1000a002cb3d8005001624fc00080190b9a054c29381e103be4fc4627824504d6002402a916c80330014005893f0002059c10a89bd2f0602e40d981e104d6002412b903922d6453c83b8059223e14ec08281fd04ce340cb03400b8002002c006826501720064370832304c6063c14a830f0641006600295b50016000405c80d900323c54bc982c3056222e200cc00b001a))) (q (ReplayFast.packedGroup 2 0xc00380010012050400881f9001e1514a798112801f001c004800300160754007401380260014b2a8007000600240ea800d001600a40018005002b0174ada97928027001c00481d5108e000c0068d16801f0034014400b800e0014004818d06be0ab4000801107ba0f640058031058e0314007807900ae) (q (ReplayFast.packedGroup 1 0xfdc00840038006001c00481d5001a002c06b8007000a00240c68013001e07a400a85ff0aa500560079585000a0024003800303aa003400a400f800a) (ReplayFast.packedGroup 0 0x7400380010006)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok38644 : (runProg 6 (evenMask 217) (s38644,get4 s38644 0) p38644).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit112466.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H4_R1.H2 := by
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
  have Z13 := (m.upC 0 0 [4, 16] (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
  have Z17 := (m.upC 0 0 [16, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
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
  have Z152 := (m.upC 3 0 [7, 11] (by decide))
  have Z153 := (m.upC 3 0 [7, 19] (by decide))
  have Z154 := (m.upC 3 0 [7, 35] (by decide))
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
  have Z243 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z248 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z249 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z250 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z251 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z254 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z264 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z270 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z275 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z276 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z277 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z279 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z280 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z281 := (m.sepC 6 (by decide))
  have Z291 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z301 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z302 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z303 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z304 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z306 := (m.lowC 6 0 [7, 2, 14, 22, 38] (by decide))
  have Z307 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z310 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z315 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z321 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z322 := (m.upC 6 1 [4, 14, 38] (by decide))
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
  have Z345 := (m.upC 7 0 [5, 3, 15] (by decide))
  have Z346 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z351 := (m.upC 7 0 [3, 15, 23] (by decide))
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
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z464 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z469 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z512 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z526 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z532 := (m.upC 10 1 [8, 14, 42] (by decide))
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
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z602 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z603 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z606 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z608 := (m.upC 12 0 [13, 4, 44] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z619 := (m.upC 12 0 [4, 28, 44] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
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
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z658 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z660 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z664 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z666 := (m.upC 13 0 [15, 5, 29] (by decide))
  have Z669 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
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
  have Z734 := (m.upC 14 1 [15, 12, 30] (by decide))
  have Z736 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z737 := (m.upC 14 1 [15, 10, 30] (by decide))
  have Z739 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z742 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z743 := (m.upC 14 1 [12, 10, 30] (by decide))
  have Z745 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z748 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z752 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z753 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z754 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z755 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z756 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z757 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z762 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z781 := (m.lowC 15 0 [14, 13, 11, 31, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z784 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z793 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z805 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z807 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z819 := (m.upC 16 0 [17, 24, 0] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z851 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z854 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z890 := (m.lowC 17 0 [19, 21, 25, 1, 49] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z905 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z947 := (m.upC 18 1 [19, 16, 50] (by decide))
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
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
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
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1090 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1093 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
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
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1134 := (m.upC 22 0 [23, 18, 30] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1136 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1138 := (m.upC 22 0 [23, 30, 54] (by decide))
  have Z1139 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1150 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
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
  have Z1166 := (m.upC 22 1 [20, 18, 30] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1172 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1173 := (m.upC 22 1 [18, 30, 54] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [30, 6, 54] (by decide))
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
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1250 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1315 := (m.upC 25 1 [24, 27, 29] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1320 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1330 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1332 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1334 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1342 := (m.upC 26 0 [27, 24, 30] (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1346 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1347 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1352 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1353 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1360 := (m.upC 26 0 [30, 10, 58] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1419 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
  have Z1420 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1448 := (m.upC 28 0 [29, 30, 24] (by decide))
  have Z1450 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1453 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1459 := (m.upC 28 0 [30, 24, 12] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1474 := (m.upC 28 1 [29, 30, 24] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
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
  have Z1593 := (m.upC 30 1 [28, 22, 14] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [22, 14, 62] (by decide))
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
  have Z1717 := (m.upC 33 0 [32, 37, 41] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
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
  have Z1827 := (m.upC 35 0 [34, 43, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1833 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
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
  have Z1887 := (m.upC 36 0 [38, 52, 4] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1907 := (m.upC 36 1 [37, 52, 4] (by decide))
  have Z1909 := (m.upC 36 1 [38, 32, 52] (by decide))
  have Z1913 := (m.upC 36 1 [38, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1952 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1964 := (m.upC 37 1 [39, 45, 53] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1970 := (m.upC 37 1 [45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1995 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2057 := (m.upC 39 1 [38, 37, 35] (by decide))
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
  have Z2123 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2138 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2140 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2256 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2258 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2306 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2308 := (m.upC 44 0 [46, 40, 12] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2388 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2395 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2396 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2397 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2398 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2399 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2400 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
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
  have Z2454 := (m.sepC 47 (by decide))
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2491 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2493 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2495 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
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
  have Z2598 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2605 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2609 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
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
  have Z2668 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2671 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2677 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2678 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2679 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2680 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2690 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2692 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2697 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2698 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2700 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2701 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2703 := (m.upC 51 1 [49, 55, 59] (by decide))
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
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2914 := (m.upC 56 0 [57, 58] (by decide))
  have Z2916 := (m.upC 56 0 [57, 48] (by decide))
  have Z2918 := (m.upC 56 0 [57, 24] (by decide))
  have Z2920 := (m.upC 56 0 [58, 48] (by decide))
  have Z2922 := (m.upC 56 0 [58, 24] (by decide))
  have Z2925 := (m.upC 56 0 [60, 24] (by decide))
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
  have Z2949 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2951 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2954 := (m.upC 57 0 [56, 49, 41] (by decide))
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2974 := (m.upC 57 1 [56, 59, 49] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2977 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2981 := (m.upC 57 1 [56, 49, 25] (by decide))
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
  have Z3052 := (m.sepC 59 (by decide))
  have Z3072 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3086 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3088 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3092 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3094 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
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
  have Z3149 := (m.upC 60 1 [56, 52, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3203 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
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
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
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
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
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
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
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
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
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
  have Z3915 := (m.poolC true [26] [1, 2] 1 0 (by decide))
  have Z3963 := (m.poolC true [59] [1, 2] 1 0 (by decide))
  have Z3994 := (m.poolC true [13, 28] [1] 1 0 (by decide))
  have Z3997 := (m.poolC true [13, 31] [1] 0 0 (by decide))
  have Z3998 := (m.poolC true [13, 31] [1] 1 0 (by decide))
  have Z3999 := (m.poolC true [13, 31] [2] 0 0 (by decide))
  have Z4000 := (m.poolC true [13, 31] [2] 0 1 (by decide))
  have Z4016 := (m.poolC true [13, 42] [2] 0 1 (by decide))
  have Z4032 := (m.poolC true [13, 50] [2] 0 1 (by decide))
  have Z4056 := (m.poolC true [14, 22] [2] 0 1 (by decide))
  have Z4068 := (m.poolC true [14, 28] [2] 0 1 (by decide))
  have Z4069 := (m.poolC true [14, 31] [1] 0 0 (by decide))
  have Z4070 := (m.poolC true [14, 31] [1] 1 0 (by decide))
  have Z4071 := (m.poolC true [14, 31] [2] 0 0 (by decide))
  have Z4072 := (m.poolC true [14, 31] [2] 0 1 (by decide))
  have Z4088 := (m.poolC true [14, 42] [2] 0 1 (by decide))
  have Z4108 := (m.poolC true [14, 55] [2] 0 1 (by decide))
  have Z4116 := (m.poolC true [14, 61] [2] 0 1 (by decide))
  have Z4118 := (m.poolC true [14, 62] [1] 1 0 (by decide))
  have Z4120 := (m.poolC true [14, 62] [2] 0 1 (by decide))
  have Z4130 := (m.poolC true [21, 26] [1] 1 0 (by decide))
  have Z4134 := (m.poolC true [21, 28] [1] 1 0 (by decide))
  have Z4138 := (m.poolC true [21, 31] [1] 1 0 (by decide))
  have Z4140 := (m.poolC true [21, 31] [2] 0 1 (by decide))
  have Z4146 := (m.poolC true [21, 38] [1] 1 0 (by decide))
  have Z4150 := (m.poolC true [21, 41] [1] 1 0 (by decide))
  have Z4158 := (m.poolC true [21, 44] [1] 1 0 (by decide))
  have Z4166 := (m.poolC true [21, 49] [1] 1 0 (by decide))
  have Z4186 := (m.poolC true [21, 62] [1] 1 0 (by decide))
  have Z4196 := (m.poolC true [22, 26] [2] 0 1 (by decide))
  have Z4198 := (m.poolC true [22, 28] [1] 1 0 (by decide))
  have Z4202 := (m.poolC true [22, 31] [1] 1 0 (by decide))
  have Z4204 := (m.poolC true [22, 31] [2] 0 1 (by decide))
  have Z4212 := (m.poolC true [22, 38] [2] 0 1 (by decide))
  have Z4220 := (m.poolC true [22, 42] [2] 0 1 (by decide))
  have Z4240 := (m.poolC true [22, 55] [2] 0 1 (by decide))
  have Z4250 := (m.poolC true [22, 62] [1] 1 0 (by decide))
  have Z4252 := (m.poolC true [22, 62] [2] 0 1 (by decide))
  have Z4314 := (m.poolC true [26, 28] [1] 1 0 (by decide))
  have Z4318 := (m.poolC true [26, 31] [1] 1 0 (by decide))
  have Z4320 := (m.poolC true [26, 31] [2] 0 1 (by decide))
  have Z4322 := (m.poolC true [26, 37] [1] 1 0 (by decide))
  have Z4326 := (m.poolC true [26, 38] [1] 1 0 (by decide))
  have Z4330 := (m.poolC true [26, 41] [1] 1 0 (by decide))
  have Z4333 := (m.poolC true [26, 42] [1] 0 0 (by decide))
  have Z4334 := (m.poolC true [26, 42] [1] 1 0 (by decide))
  have Z4338 := (m.poolC true [26, 44] [1] 1 0 (by decide))
  have Z4346 := (m.poolC true [26, 49] [1] 1 0 (by decide))
  have Z4350 := (m.poolC true [26, 50] [1] 1 0 (by decide))
  have Z4354 := (m.poolC true [26, 55] [1] 1 0 (by decide))
  have Z4358 := (m.poolC true [26, 59] [1] 1 0 (by decide))
  have Z4366 := (m.poolC true [26, 62] [1] 1 0 (by decide))
  have Z4368 := (m.poolC true [26, 62] [2] 0 1 (by decide))
  have Z4370 := (m.poolC true [28, 31] [1] 1 0 (by decide))
  have Z4372 := (m.poolC true [28, 31] [2] 0 1 (by decide))
  have Z4374 := (m.poolC true [28, 37] [1] 1 0 (by decide))
  have Z4382 := (m.poolC true [28, 41] [1] 1 0 (by decide))
  have Z4390 := (m.poolC true [28, 44] [1] 1 0 (by decide))
  have Z4398 := (m.poolC true [28, 49] [1] 1 0 (by decide))
  have Z4406 := (m.poolC true [28, 55] [1] 1 0 (by decide))
  have Z4410 := (m.poolC true [28, 59] [1] 1 0 (by decide))
  have Z4422 := (m.poolC true [31, 37] [1] 1 0 (by decide))
  have Z4426 := (m.poolC true [31, 38] [1] 1 0 (by decide))
  have Z4430 := (m.poolC true [31, 41] [1] 1 0 (by decide))
  have Z4432 := (m.poolC true [31, 41] [2] 0 1 (by decide))
  have Z4434 := (m.poolC true [31, 42] [1] 1 0 (by decide))
  have Z4436 := (m.poolC true [31, 42] [2] 0 1 (by decide))
  have Z4438 := (m.poolC true [31, 44] [1] 1 0 (by decide))
  have Z4440 := (m.poolC true [31, 44] [2] 0 1 (by decide))
  have Z4443 := (m.poolC true [31, 47] [2] 0 0 (by decide))
  have Z4444 := (m.poolC true [31, 47] [2] 0 1 (by decide))
  have Z4446 := (m.poolC true [31, 49] [1] 1 0 (by decide))
  have Z4448 := (m.poolC true [31, 49] [2] 0 1 (by decide))
  have Z4450 := (m.poolC true [31, 50] [1] 1 0 (by decide))
  have Z4452 := (m.poolC true [31, 50] [2] 0 1 (by decide))
  have Z4454 := (m.poolC true [31, 55] [1] 1 0 (by decide))
  have Z4456 := (m.poolC true [31, 55] [2] 0 1 (by decide))
  have Z4458 := (m.poolC true [31, 59] [1] 1 0 (by decide))
  have Z4459 := (m.poolC true [31, 59] [2] 0 0 (by decide))
  have Z4460 := (m.poolC true [31, 59] [2] 0 1 (by decide))
  have Z4462 := (m.poolC true [31, 61] [1] 1 0 (by decide))
  have Z4464 := (m.poolC true [31, 61] [2] 0 1 (by decide))
  have Z4466 := (m.poolC true [31, 62] [1] 1 0 (by decide))
  have Z4468 := (m.poolC true [31, 62] [2] 0 1 (by decide))
  have Z4470 := (m.poolC true [37, 38] [1] 1 0 (by decide))
  have Z4474 := (m.poolC true [37, 41] [1] 1 0 (by decide))
  have Z4482 := (m.poolC true [37, 44] [1] 1 0 (by decide))
  have Z4486 := (m.poolC true [37, 47] [1] 1 0 (by decide))
  have Z4510 := (m.poolC true [37, 62] [1] 1 0 (by decide))
  have Z4520 := (m.poolC true [38, 42] [2] 0 1 (by decide))
  have Z4543 := (m.poolC true [38, 59] [2] 0 0 (by decide))
  have Z4546 := (m.poolC true [38, 61] [1] 1 0 (by decide))
  have Z4556 := (m.poolC true [41, 42] [2] 0 1 (by decide))
  have Z4558 := (m.poolC true [41, 44] [1] 1 0 (by decide))
  have Z4566 := (m.poolC true [41, 49] [1] 1 0 (by decide))
  have Z4567 := (m.poolC true [41, 49] [2] 0 0 (by decide))
  have Z4570 := (m.poolC true [41, 50] [1] 1 0 (by decide))
  have Z4578 := (m.poolC true [41, 59] [1] 1 0 (by decide))
  have Z4579 := (m.poolC true [41, 59] [2] 0 0 (by decide))
  have Z4586 := (m.poolC true [41, 62] [1] 1 0 (by decide))
  have Z4592 := (m.poolC true [42, 44] [2] 0 1 (by decide))
  have Z4596 := (m.poolC true [42, 47] [2] 0 1 (by decide))
  have Z4599 := (m.poolC true [42, 49] [2] 0 0 (by decide))
  have Z4600 := (m.poolC true [42, 49] [2] 0 1 (by decide))
  have Z4602 := (m.poolC true [42, 50] [1] 1 0 (by decide))
  have Z4604 := (m.poolC true [42, 50] [2] 0 1 (by decide))
  have Z4608 := (m.poolC true [42, 55] [2] 0 1 (by decide))
  have Z4612 := (m.poolC true [42, 59] [2] 0 1 (by decide))
  have Z4620 := (m.poolC true [42, 62] [2] 0 1 (by decide))
  have Z4630 := (m.poolC true [44, 50] [1] 1 0 (by decide))
  have Z4638 := (m.poolC true [44, 59] [1] 1 0 (by decide))
  have Z4642 := (m.poolC true [44, 61] [1] 1 0 (by decide))
  have Z4648 := (m.poolC true [44, 62] [2] 0 1 (by decide))
  have Z4666 := (m.poolC true [47, 61] [1] 1 0 (by decide))
  have Z4674 := (m.poolC true [49, 50] [1] 1 0 (by decide))
  have Z4676 := (m.poolC true [49, 50] [2] 0 1 (by decide))
  have Z4682 := (m.poolC true [49, 59] [1] 1 0 (by decide))
  have Z4683 := (m.poolC true [49, 59] [2] 0 0 (by decide))
  have Z4690 := (m.poolC true [49, 62] [1] 1 0 (by decide))
  have Z4692 := (m.poolC true [49, 62] [2] 0 1 (by decide))
  have Z4694 := (m.poolC true [50, 55] [1] 1 0 (by decide))
  have Z4704 := (m.poolC true [50, 61] [2] 0 1 (by decide))
  have Z4708 := (m.poolC true [50, 62] [2] 0 1 (by decide))
  have Z4726 := (m.poolC true [59, 62] [1] 1 0 (by decide))
  have Z4727 := (m.poolC true [59, 62] [2] 0 0 (by decide))
  have Z4730 := (m.poolC true [61, 62] [1] 1 0 (by decide))
  have Z4733 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [13, 14, 26] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [13, 14, 28] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [13, 14, 31] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [13, 14, 38] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [13, 14, 41] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [13, 14, 44] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [13, 14, 49] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [13, 14, 50] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [13, 14, 55] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [13, 14, 59] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [13, 21, 38] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [13, 22, 26] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [13, 22, 42] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [13, 22, 49] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [13, 22, 50] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [13, 26, 38] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [13, 28, 38] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [13, 28, 42] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [13, 31, 38] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z4830 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [13, 31, 50] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [13, 38, 41] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [13, 38, 42] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [13, 38, 44] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [13, 38, 50] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [13, 38, 55] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [13, 38, 59] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [13, 38, 62] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [13, 42, 50] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [13, 42, 61] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [13, 44, 49] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [13, 50, 55] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [14, 21, 42] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [14, 21, 49] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [14, 22, 31] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [14, 22, 50] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [14, 26, 37] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [14, 26, 38] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [14, 26, 42] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [14, 26, 44] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [14, 26, 49] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [14, 28, 31] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [14, 28, 44] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [14, 28, 49] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [14, 28, 59] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [14, 31, 38] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [14, 31, 42] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [14, 31, 44] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [14, 31, 49] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [14, 31, 50] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [14, 31, 55] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [14, 31, 59] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [14, 31, 61] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [14, 31, 62] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [14, 38, 42] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [14, 38, 44] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [14, 38, 47] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [14, 38, 50] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [14, 38, 55] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [14, 38, 59] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [14, 38, 62] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [14, 41, 42] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [14, 41, 44] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [14, 41, 59] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [14, 42, 44] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [14, 42, 47] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [14, 42, 49] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [14, 42, 50] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [14, 42, 55] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [14, 42, 59] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [14, 42, 62] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [14, 44, 47] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [14, 44, 49] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [14, 44, 50] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [14, 44, 55] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [14, 44, 59] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [14, 44, 61] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [14, 44, 62] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [14, 47, 49] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [14, 47, 59] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [14, 49, 50] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [14, 49, 59] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [14, 49, 62] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [14, 50, 59] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [14, 50, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [21, 22, 42] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [21, 22, 59] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [21, 26, 50] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [21, 31, 38] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [21, 31, 50] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [21, 38, 42] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [21, 38, 44] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [21, 38, 49] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [21, 38, 61] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [21, 38, 62] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [21, 44, 49] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [22, 26, 38] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [22, 26, 50] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [22, 28, 31] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [22, 28, 41] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [22, 28, 62] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [22, 31, 38] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [22, 31, 44] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [22, 31, 49] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [22, 31, 50] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [22, 31, 62] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [22, 37, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [22, 38, 41] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [22, 38, 42] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [22, 38, 50] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [22, 38, 62] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [22, 41, 42] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [22, 41, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [22, 41, 62] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [22, 42, 44] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [22, 42, 50] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [22, 42, 59] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [22, 42, 61] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [22, 44, 62] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [22, 49, 62] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [22, 50, 55] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [26, 31, 38] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [26, 31, 50] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [26, 37, 44] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [26, 37, 49] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [26, 38, 41] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [26, 38, 42] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [26, 38, 44] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [26, 38, 50] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 38, 61] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [26, 38, 62] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 61] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 61] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [26, 44, 50] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [26, 44, 55] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 61] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [28, 31, 38] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [28, 31, 42] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [28, 31, 49] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [28, 31, 50] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [28, 37, 49] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [28, 38, 42] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [28, 38, 44] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [28, 38, 49] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [28, 38, 59] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 38, 61] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [28, 42, 55] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 61] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [28, 44, 49] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 61] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 61, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [31, 37, 49] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [31, 37, 50] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [31, 38, 42] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [31, 38, 44] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [31, 38, 49] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [31, 38, 50] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [31, 38, 59] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [31, 38, 62] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [31, 41, 49] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [31, 41, 50] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [31, 42, 49] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [31, 42, 50] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [31, 42, 61] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [31, 44, 50] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [31, 44, 55] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 61] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [31, 44, 62] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [31, 47, 50] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [31, 49, 50] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [31, 49, 55] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [31, 49, 59] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [31, 49, 61] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [31, 49, 62] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [31, 50, 55] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [31, 50, 59] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [31, 50, 61] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [31, 50, 62] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [31, 61, 62] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [37, 38, 44] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [37, 38, 62] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [37, 42, 44] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [37, 42, 50] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [37, 42, 61] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [37, 44, 50] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [37, 50, 61] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [38, 41, 42] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [38, 41, 44] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [38, 41, 50] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [38, 41, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [38, 41, 62] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [38, 42, 44] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [38, 42, 49] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [38, 42, 50] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [38, 42, 55] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [38, 42, 59] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [38, 42, 62] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [38, 44, 47] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [38, 44, 55] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [38, 44, 59] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [38, 44, 61] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [38, 44, 62] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [38, 47, 62] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [41, 44, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [41, 49, 50] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [41, 49, 62] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [41, 50, 62] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 59, 61] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 61] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 61] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 59, 61] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 61] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [44, 49, 50] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [44, 49, 55] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [44, 59, 61] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 61, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 55, 62] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [50, 55, 62] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 59, 61] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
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
  have Z6002 := (m.poolC false [5, 34] [48] 1 0 (by decide))
  have Z6013 := (m.poolC false [5, 45] [48] 0 0 (by decide))
  have Z6014 := (m.poolC false [5, 45] [48] 1 0 (by decide))
  have Z6016 := (m.poolC false [5, 45] [60] 0 1 (by decide))
  have Z6022 := (m.poolC false [5, 51] [48] 1 0 (by decide))
  have Z6026 := (m.poolC false [5, 63] [48] 1 0 (by decide))
  have Z6028 := (m.poolC false [5, 63] [60] 0 1 (by decide))
  have Z6034 := (m.poolC false [6, 10] [48] 1 0 (by decide))
  have Z6036 := (m.poolC false [6, 10] [60] 0 1 (by decide))
  have Z6040 := (m.poolC false [6, 12] [60] 0 1 (by decide))
  have Z6042 := (m.poolC false [6, 15] [48] 1 0 (by decide))
  have Z6044 := (m.poolC false [6, 15] [60] 0 1 (by decide))
  have Z6052 := (m.poolC false [6, 18] [60] 0 1 (by decide))
  have Z6054 := (m.poolC false [6, 23] [48] 1 0 (by decide))
  have Z6058 := (m.poolC false [6, 27] [48] 1 0 (by decide))
  have Z6062 := (m.poolC false [6, 29] [48] 1 0 (by decide))
  have Z6068 := (m.poolC false [6, 30] [60] 0 1 (by decide))
  have Z6076 := (m.poolC false [6, 34] [60] 0 1 (by decide))
  have Z6085 := (m.poolC false [6, 45] [48] 0 0 (by decide))
  have Z6086 := (m.poolC false [6, 45] [48] 1 0 (by decide))
  have Z6094 := (m.poolC false [6, 51] [48] 1 0 (by decide))
  have Z6097 := (m.poolC false [6, 63] [48] 0 0 (by decide))
  have Z6098 := (m.poolC false [6, 63] [48] 1 0 (by decide))
  have Z6099 := (m.poolC false [6, 63] [60] 0 0 (by decide))
  have Z6100 := (m.poolC false [6, 63] [60] 0 1 (by decide))
  have Z6106 := (m.poolC false [9, 12] [48] 1 0 (by decide))
  have Z6110 := (m.poolC false [9, 15] [48] 1 0 (by decide))
  have Z6118 := (m.poolC false [9, 18] [48] 1 0 (by decide))
  have Z6122 := (m.poolC false [9, 23] [48] 1 0 (by decide))
  have Z6130 := (m.poolC false [9, 29] [48] 1 0 (by decide))
  have Z6134 := (m.poolC false [9, 30] [48] 1 0 (by decide))
  have Z6142 := (m.poolC false [9, 34] [48] 1 0 (by decide))
  have Z6154 := (m.poolC false [9, 45] [48] 1 0 (by decide))
  have Z6156 := (m.poolC false [9, 45] [60] 0 1 (by decide))
  have Z6166 := (m.poolC false [9, 63] [48] 1 0 (by decide))
  have Z6168 := (m.poolC false [9, 63] [60] 0 1 (by decide))
  have Z6170 := (m.poolC false [10, 12] [48] 1 0 (by decide))
  have Z6172 := (m.poolC false [10, 12] [60] 0 1 (by decide))
  have Z6174 := (m.poolC false [10, 15] [48] 1 0 (by decide))
  have Z6178 := (m.poolC false [10, 17] [48] 1 0 (by decide))
  have Z6182 := (m.poolC false [10, 18] [48] 1 0 (by decide))
  have Z6184 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6186 := (m.poolC false [10, 23] [48] 1 0 (by decide))
  have Z6188 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6190 := (m.poolC false [10, 27] [48] 1 0 (by decide))
  have Z6194 := (m.poolC false [10, 29] [48] 1 0 (by decide))
  have Z6200 := (m.poolC false [10, 30] [60] 0 1 (by decide))
  have Z6206 := (m.poolC false [10, 34] [48] 1 0 (by decide))
  have Z6208 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6213 := (m.poolC false [10, 43] [48] 0 0 (by decide))
  have Z6214 := (m.poolC false [10, 43] [48] 1 0 (by decide))
  have Z6218 := (m.poolC false [10, 45] [48] 1 0 (by decide))
  have Z6220 := (m.poolC false [10, 45] [60] 0 1 (by decide))
  have Z6226 := (m.poolC false [10, 51] [48] 1 0 (by decide))
  have Z6230 := (m.poolC false [10, 63] [48] 1 0 (by decide))
  have Z6232 := (m.poolC false [10, 63] [60] 0 1 (by decide))
  have Z6234 := (m.poolC false [12, 15] [48] 1 0 (by decide))
  have Z6236 := (m.poolC false [12, 15] [60] 0 1 (by decide))
  have Z6238 := (m.poolC false [12, 17] [48] 1 0 (by decide))
  have Z6242 := (m.poolC false [12, 18] [48] 1 0 (by decide))
  have Z6246 := (m.poolC false [12, 23] [48] 1 0 (by decide))
  have Z6250 := (m.poolC false [12, 27] [48] 1 0 (by decide))
  have Z6254 := (m.poolC false [12, 29] [48] 1 0 (by decide))
  have Z6258 := (m.poolC false [12, 30] [48] 1 0 (by decide))
  have Z6260 := (m.poolC false [12, 30] [60] 0 1 (by decide))
  have Z6266 := (m.poolC false [12, 34] [48] 1 0 (by decide))
  have Z6273 := (m.poolC false [12, 43] [48] 0 0 (by decide))
  have Z6278 := (m.poolC false [12, 45] [48] 1 0 (by decide))
  have Z6280 := (m.poolC false [12, 45] [60] 0 1 (by decide))
  have Z6290 := (m.poolC false [12, 63] [48] 1 0 (by decide))
  have Z6292 := (m.poolC false [12, 63] [60] 0 1 (by decide))
  have Z6294 := (m.poolC false [15, 17] [48] 1 0 (by decide))
  have Z6298 := (m.poolC false [15, 18] [48] 1 0 (by decide))
  have Z6302 := (m.poolC false [15, 23] [48] 1 0 (by decide))
  have Z6306 := (m.poolC false [15, 27] [48] 1 0 (by decide))
  have Z6310 := (m.poolC false [15, 29] [48] 1 0 (by decide))
  have Z6314 := (m.poolC false [15, 30] [48] 1 0 (by decide))
  have Z6316 := (m.poolC false [15, 30] [60] 0 1 (by decide))
  have Z6318 := (m.poolC false [15, 33] [48] 1 0 (by decide))
  have Z6322 := (m.poolC false [15, 34] [48] 1 0 (by decide))
  have Z6330 := (m.poolC false [15, 43] [48] 1 0 (by decide))
  have Z6334 := (m.poolC false [15, 45] [48] 1 0 (by decide))
  have Z6336 := (m.poolC false [15, 45] [60] 0 1 (by decide))
  have Z6342 := (m.poolC false [15, 51] [48] 1 0 (by decide))
  have Z6346 := (m.poolC false [15, 63] [48] 1 0 (by decide))
  have Z6348 := (m.poolC false [15, 63] [60] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [48] 1 0 (by decide))
  have Z6354 := (m.poolC false [17, 23] [48] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 27] [48] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 29] [48] 1 0 (by decide))
  have Z6366 := (m.poolC false [17, 30] [48] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 34] [48] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 45] [48] 1 0 (by decide))
  have Z6388 := (m.poolC false [17, 45] [60] 0 1 (by decide))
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
  have Z6424 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6430 := (m.poolC false [18, 43] [48] 1 0 (by decide))
  have Z6434 := (m.poolC false [18, 45] [48] 1 0 (by decide))
  have Z6436 := (m.poolC false [18, 45] [60] 0 1 (by decide))
  have Z6442 := (m.poolC false [18, 51] [48] 1 0 (by decide))
  have Z6445 := (m.poolC false [18, 63] [48] 0 0 (by decide))
  have Z6446 := (m.poolC false [18, 63] [48] 1 0 (by decide))
  have Z6447 := (m.poolC false [18, 63] [60] 0 0 (by decide))
  have Z6448 := (m.poolC false [18, 63] [60] 0 1 (by decide))
  have Z6450 := (m.poolC false [23, 27] [48] 1 0 (by decide))
  have Z6454 := (m.poolC false [23, 29] [48] 1 0 (by decide))
  have Z6458 := (m.poolC false [23, 30] [48] 1 0 (by decide))
  have Z6460 := (m.poolC false [23, 30] [60] 0 1 (by decide))
  have Z6462 := (m.poolC false [23, 33] [48] 1 0 (by decide))
  have Z6466 := (m.poolC false [23, 34] [48] 1 0 (by decide))
  have Z6468 := (m.poolC false [23, 34] [60] 0 1 (by decide))
  have Z6474 := (m.poolC false [23, 43] [48] 1 0 (by decide))
  have Z6478 := (m.poolC false [23, 45] [48] 1 0 (by decide))
  have Z6480 := (m.poolC false [23, 45] [60] 0 1 (by decide))
  have Z6486 := (m.poolC false [23, 51] [48] 1 0 (by decide))
  have Z6489 := (m.poolC false [23, 63] [48] 0 0 (by decide))
  have Z6490 := (m.poolC false [23, 63] [48] 1 0 (by decide))
  have Z6491 := (m.poolC false [23, 63] [60] 0 0 (by decide))
  have Z6492 := (m.poolC false [23, 63] [60] 0 1 (by decide))
  have Z6494 := (m.poolC false [27, 29] [48] 1 0 (by decide))
  have Z6498 := (m.poolC false [27, 30] [48] 1 0 (by decide))
  have Z6500 := (m.poolC false [27, 30] [60] 0 1 (by decide))
  have Z6502 := (m.poolC false [27, 33] [48] 1 0 (by decide))
  have Z6508 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6520 := (m.poolC false [27, 45] [60] 0 1 (by decide))
  have Z6526 := (m.poolC false [27, 51] [48] 1 0 (by decide))
  have Z6530 := (m.poolC false [27, 63] [48] 1 0 (by decide))
  have Z6532 := (m.poolC false [27, 63] [60] 0 1 (by decide))
  have Z6534 := (m.poolC false [29, 30] [48] 1 0 (by decide))
  have Z6544 := (m.poolC false [29, 34] [60] 0 1 (by decide))
  have Z6550 := (m.poolC false [29, 43] [48] 1 0 (by decide))
  have Z6554 := (m.poolC false [29, 45] [48] 1 0 (by decide))
  have Z6556 := (m.poolC false [29, 45] [60] 0 1 (by decide))
  have Z6564 := (m.poolC false [29, 51] [60] 0 1 (by decide))
  have Z6566 := (m.poolC false [29, 63] [48] 1 0 (by decide))
  have Z6568 := (m.poolC false [29, 63] [60] 0 1 (by decide))
  have Z6585 := (m.poolC false [30, 45] [48] 0 0 (by decide))
  have Z6586 := (m.poolC false [30, 45] [48] 1 0 (by decide))
  have Z6588 := (m.poolC false [30, 45] [60] 0 1 (by decide))
  have Z6594 := (m.poolC false [30, 51] [48] 1 0 (by decide))
  have Z6597 := (m.poolC false [30, 63] [48] 0 0 (by decide))
  have Z6598 := (m.poolC false [30, 63] [48] 1 0 (by decide))
  have Z6602 := (m.poolC false [33, 34] [48] 1 0 (by decide))
  have Z6614 := (m.poolC false [33, 45] [48] 1 0 (by decide))
  have Z6626 := (m.poolC false [33, 63] [48] 1 0 (by decide))
  have Z6628 := (m.poolC false [33, 63] [60] 0 1 (by decide))
  have Z6634 := (m.poolC false [34, 43] [48] 1 0 (by decide))
  have Z6638 := (m.poolC false [34, 45] [48] 1 0 (by decide))
  have Z6650 := (m.poolC false [34, 63] [48] 1 0 (by decide))
  have Z6652 := (m.poolC false [34, 63] [60] 0 1 (by decide))
  have Z6674 := (m.poolC false [43, 45] [48] 1 0 (by decide))
  have Z6676 := (m.poolC false [43, 45] [60] 0 1 (by decide))
  have Z6682 := (m.poolC false [43, 51] [48] 1 0 (by decide))
  have Z6685 := (m.poolC false [43, 63] [48] 0 0 (by decide))
  have Z6686 := (m.poolC false [43, 63] [48] 1 0 (by decide))
  have Z6688 := (m.poolC false [43, 63] [60] 0 1 (by decide))
  have Z6694 := (m.poolC false [45, 51] [48] 1 0 (by decide))
  have Z6697 := (m.poolC false [45, 63] [48] 0 0 (by decide))
  have Z6698 := (m.poolC false [45, 63] [48] 1 0 (by decide))
  have Z6700 := (m.poolC false [45, 63] [60] 0 1 (by decide))
  have Z6710 := (m.poolC false [51, 63] [48] 1 0 (by decide))
  have Z6712 := (m.poolC false [51, 63] [60] 0 1 (by decide))
  have Z6716 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [5, 6, 18] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [5, 6, 29] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [5, 6, 45] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [5, 6, 63] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [5, 9, 30] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [5, 9, 45] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [5, 9, 63] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [5, 10, 15] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [5, 10, 18] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [5, 10, 45] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [5, 10, 63] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [5, 12, 15] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [5, 12, 23] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [5, 12, 29] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [5, 12, 45] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [5, 12, 63] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [5, 15, 29] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [5, 15, 45] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [5, 17, 30] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [5, 18, 23] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [5, 18, 45] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [5, 18, 63] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [5, 23, 30] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [5, 27, 45] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [5, 27, 63] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [5, 29, 30] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [5, 29, 63] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [5, 30, 33] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [5, 30, 45] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [5, 30, 51] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [5, 30, 63] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [5, 34, 63] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [5, 43, 45] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [5, 43, 63] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [5, 45, 63] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [6, 9, 23] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [6, 9, 45] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [6, 9, 63] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [6, 10, 15] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [6, 10, 18] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [6, 10, 29] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [6, 10, 30] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [6, 10, 43] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [6, 10, 45] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [6, 10, 63] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [6, 12, 15] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [6, 12, 30] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [6, 12, 45] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [6, 12, 63] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [6, 15, 30] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [6, 15, 43] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [6, 15, 45] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [6, 17, 45] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [6, 18, 29] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [6, 18, 45] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [6, 18, 63] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [6, 23, 29] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [6, 23, 45] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [6, 27, 45] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [6, 27, 63] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [6, 29, 45] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [6, 29, 63] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [6, 30, 45] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [6, 30, 63] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [6, 33, 63] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [6, 34, 45] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [6, 34, 63] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [6, 43, 63] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [6, 45, 63] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [6, 51, 63] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 10, 63] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [9, 12, 15] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 12, 23] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 29] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [9, 12, 30] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [9, 12, 43] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 45] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 12, 63] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 29] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 45] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [9, 17, 30] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [9, 17, 63] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [9, 18, 45] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [9, 18, 63] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [9, 23, 30] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 23, 45] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 27, 45] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 27, 63] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 29, 30] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 29, 63] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [9, 30, 33] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 30, 45] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [9, 30, 51] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 30, 63] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [9, 33, 63] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [9, 34, 63] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 43, 45] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 43, 63] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 45, 51] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 45, 63] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 51, 63] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [10, 12, 15] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [10, 12, 45] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [10, 12, 51] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [10, 12, 63] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [10, 15, 30] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 45] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [10, 15, 63] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [10, 17, 45] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [10, 18, 45] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [10, 18, 63] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [10, 23, 45] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [10, 23, 63] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 27, 45] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [10, 27, 63] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 29, 45] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 29, 63] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 45] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [10, 30, 63] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [10, 33, 45] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [10, 33, 63] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [10, 34, 63] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [10, 45, 51] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [10, 45, 63] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [10, 51, 63] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 23] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 29] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 45] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [12, 15, 51] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [12, 15, 63] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [12, 17, 45] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [12, 17, 63] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [12, 18, 45] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [12, 18, 63] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [12, 23, 45] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [12, 23, 63] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [12, 27, 45] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [12, 27, 63] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 29, 45] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [12, 29, 63] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [12, 30, 45] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [12, 30, 63] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [12, 33, 45] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [12, 43, 45] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [12, 43, 63] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [12, 45, 63] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [12, 51, 63] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [15, 17, 30] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 18, 45] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [15, 18, 63] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 23, 29] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [15, 23, 30] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [15, 23, 45] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [15, 23, 63] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 27, 45] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 27, 63] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 29, 30] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 29, 45] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 29, 51] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 29, 63] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [15, 30, 33] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 45] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 30, 51] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [15, 30, 63] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [15, 33, 63] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [15, 34, 63] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 43, 63] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 45, 51] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 45, 63] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 51, 63] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 30] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 45] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 23, 45] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 27, 45] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 29, 45] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 29, 63] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 30, 45] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 30, 63] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [17, 43, 63] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 45, 63] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 23, 29] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [18, 23, 45] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 27, 45] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 29, 45] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 29, 63] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [18, 30, 33] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [18, 30, 43] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 30, 45] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 30, 63] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 34, 63] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [18, 43, 63] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 45, 63] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [18, 51, 63] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [23, 27, 45] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 29, 45] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 29, 63] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 30, 43] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 30, 45] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 30, 63] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 34, 63] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 43, 63] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [23, 45, 51] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 45, 63] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [27, 29, 45] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [27, 29, 63] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [27, 30, 45] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [27, 30, 63] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [27, 34, 63] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [27, 43, 63] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [27, 45, 63] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [29, 30, 45] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [29, 30, 63] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [29, 33, 63] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [29, 34, 63] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [29, 43, 63] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [29, 45, 51] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [29, 45, 63] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [29, 51, 63] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [30, 34, 63] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 43, 45] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [30, 43, 63] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [30, 45, 63] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [30, 51, 63] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [33, 34, 63] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [33, 45, 63] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [34, 43, 63] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [34, 45, 63] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [34, 51, 63] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [43, 45, 63] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [43, 51, 63] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [45, 51, 63] [] 0 0 (by decide))
  intro h32 h46 h47 h64 h78 h90 h91 h96 h104 h106 h109 h111 h128
  have u32 := negOk (f:=f) (i:=32) (fun eq => h32 ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mp eq))
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u47 := posOk (f:=f) (i:=47) ((cell (p:=z) (x:=46) (s:=0) (by decide) (by decide)).mpr h47)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := posOk (f:=f) (i:=90) ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mpr h90)
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := posOk (f:=f) (i:=104) ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mpr h104)
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u109 := negOk (f:=f) (i:=109) (fun eq => h109 ((cell (p:=z) (x:=44) (s:=1) (by decide) (by decide)).mp eq))
  have u111 := negOk (f:=f) (i:=111) (fun eq => h111 ((cell (p:=z) (x:=46) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u4 := Z141
  have u68 := Z142
  have u26 := (R u90 Z1288 90)
  have u40 := (R u104 Z2030 104)
  have u53 := Z2719
  have u117 := Z2720
  have u57 := Z2912
  have u121 := Z2913
  have good : Claims4 f s38644 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z3422,Z7070,(R u1 Z4 1)⟩,⟨(R Z779 u32 32),(R Z4648 u109 109),(R Z779 u32 32),(R Z779 u32 32)⟩,⟨Z1553,(R Z5455 u91 91),Z1553,Z1553⟩,⟨Z2610,Z6134,Z2610,Z2610⟩⟩,⟨⟨(R u68 Z173 68),Z3649,(R (R (R Z7289 u46 46) u64 64) u128 128),(R u68 Z173 68)⟩,⟨(R u68 Z1010 68),(R (R Z4849 u78 78) u106 106),(R u68 Z1010 68),(R u68 Z1010 68)⟩,⟨(R u4 Z1828 4),(R (R Z5591 u32 32) u96 96),(R u4 Z1828 4),(R u4 Z1828 4)⟩,⟨(R u117 Z2747 117),(R (R Z6398 u64 64) u128 128),(R u117 Z2747 117),(R u117 Z2747 117)⟩⟩,⟨⟨(R u104 (R u68 Z379 68) 104),Z3866,(R (R Z7530 u64 64) u128 128),(R u104 (R u68 Z379 68) 104)⟩,⟨Z1156,Z5009,Z1156,Z1156⟩,⟨(R u104 Z2067 104),Z5662,(R u104 Z2067 104),(R u104 Z2067 104)⟩,⟨(R u57 Z2925 57),(R (R Z6652 u64 64) u128 128),(R u57 Z2925 57),(R u57 Z2925 57)⟩⟩,⟨⟨Z609,(R Z4350 u91 91),(R (R (R Z7851 u46 46) u64 64) u128 128),Z609⟩,⟨(R u90 Z1332 90),(R Z5211 u91 91),(R u90 Z1332 90),(R u90 Z1332 90)⟩,⟨Z2287,(R Z5823 u109 109),Z2287,Z2287⟩,⟨(R Z3101 u128 128),(R Z6844 u46 46),(R Z3101 u128 128),(R Z3101 u128 128)⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),Z3472,(R Z7114 u46 46),(R u65 Z25 65)⟩,⟨(R u1 Z819 1),(R Z4737 u78 78),(R u1 Z819 1),(R u1 Z819 1)⟩,⟨(R (R Z1601 u91 91) u96 96),(R (R Z5484 u91 91) u109 109),(R (R Z1601 u91 91) u96 96),(R (R Z1601 u91 91) u96 96)⟩,⟨Z2666,Z6200,Z2666,Z2666⟩⟩,⟨⟨Z228,Z3732,(R Z7349 u46 46),Z228⟩,⟨(R u117 Z1065 117),(R Z4874 u78 78),(R u117 Z1065 117),(R u117 Z1065 117)⟩,⟨(R u53 Z1879 53),(R (R Z5607 u32 32) u96 96),(R u53 Z1879 53),(R u53 Z1879 53)⟩,⟨(R u53 Z2763 53),(R (R Z6446 u64 64) u128 128),(R u53 Z2763 53),(R u53 Z2763 53)⟩⟩,⟨⟨Z440,(R Z3915 u91 91),(R (R Z7617 u64 64) u128 128),Z440⟩,⟨Z1178,(R Z5033 u109 109),Z1178,Z1178⟩,⟨(R u57 Z2095 57),Z5718,(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨(R u121 Z2941 121),Z6721,(R u121 Z2941 121),(R u121 Z2941 121)⟩⟩,⟨⟨Z657,(R (R (R Z4432 u32 32) u96 96) u106 106),Z657,Z657⟩,⟨Z1358,(R (R Z5240 u32 32) u96 96),Z1358,Z1358⟩,⟨(R (R (R Z2399 u78 78) u106 106) u109 109),Z5861,(R (R (R Z2399 u78 78) u106 106) u109 109),(R (R (R Z2399 u78 78) u106 106) u109 109)⟩,⟨(R (R Z3182 u46 46) u64 64),(R (R Z6900 u64 64) u128 128),(R (R Z3182 u46 46) u64 64),(R (R Z3182 u46 46) u64 64)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z65 65) 68),Z3538,(R Z7163 u46 46),(R u68 (R u65 Z65 65) 68)⟩,⟨(R u90 Z908 90),(R (R Z4760 u78 78) u109 109),(R u90 Z908 90),(R u90 Z908 90)⟩,⟨Z1724,(R (R Z5515 u32 32) u96 96),Z1724,Z1724⟩,⟨Z2703,Z6254,Z2703,Z2703⟩⟩,⟨⟨Z301,Z3784,Z7425,Z301⟩,⟨Z1108,Z4912,Z1108,Z1108⟩,⟨(R u104 Z1954 104),(R (R Z5623 u32 32) u96 96),(R u104 Z1954 104),(R u104 Z1954 104)⟩,⟨(R u53 Z2817 53),(R (R Z6491 u64 64) u128 128),(R u53 Z2817 53),(R u53 Z2817 53)⟩⟩,⟨⟨(R Z540 u91 91),Z4108,(R (R Z7681 u64 64) u128 128),(R Z540 u91 91)⟩,⟨Z1212,Z5070,Z1212,Z1212⟩,⟨Z2213,(R Z5754 u106 106),Z2213,Z2213⟩,⟨(R u121 (R u90 Z2979 90) 121),(R (R Z6763 u64 64) u128 128),(R u121 (R u90 Z2979 90) 121),(R u121 (R u90 Z2979 90) 121)⟩⟩,⟨⟨(R u47 Z712 47),(R (R Z4462 u32 32) u96 96),(R u47 Z712 47),(R u47 Z712 47)⟩,⟨Z1450,(R Z5274 u106 106),Z1450,Z1450⟩,⟨(R u47 Z2416 47),Z5990,(R u47 Z2416 47),(R u47 Z2416 47)⟩,⟨(R (R Z3261 u111 111) u128 128),(R (R Z6945 u64 64) u128 128),(R (R Z3261 u111 111) u128 128),(R (R Z3261 u111 111) u128 128)⟩⟩⟩,⟨⟨⟨(R u4 Z157 4),Z3586,(R Z7211 u46 46),(R u4 Z157 4)⟩,⟨Z970,(R (R Z4818 u78 78) u109 109),Z970,Z970⟩,⟨Z1789,Z5555,Z1789,Z1789⟩,⟨(R u53 Z2726 53),Z6318,(R u53 Z2726 53),(R u53 Z2726 53)⟩⟩,⟨⟨Z334,Z3828,Z7461,Z334⟩,⟨Z1127,(R (R (R Z4981 u32 32) u96 96) u106 106),Z1127,Z1127⟩,⟨(R u104 Z2007 104),(R (R Z5639 u32 32) u96 96),(R u104 Z2007 104),(R u104 Z2007 104)⟩,⟨Z2857,Z6564,Z2857,Z2857⟩⟩,⟨⟨(R u68 Z574 68),(R (R Z4204 u32 32) u96 96),(R Z7764 u46 46),(R u68 Z574 68)⟩,⟨(R u121 (R u90 Z1270 90) 121),(R (R Z5125 u32 32) u96 96),(R u121 (R u90 Z1270 90) 121),(R u121 (R u90 Z1270 90) 121)⟩,⟨Z2245,(R Z5788 u106 106),Z2245,Z2245⟩,⟨(R u121 Z3036 121),(R (R Z6792 u64 64) u128 128),(R u121 Z3036 121),(R u121 Z3036 121)⟩⟩,⟨⟨Z734,(R Z4570 u106 106),Z734,Z734⟩,⟨Z1487,(R (R (R (R Z5433 u32 32) u91 91) u96 96) u106 106),Z1487,Z1487⟩,⟨(R u57 (R u53 Z2525 53) 57),Z6058,(R u57 (R u53 Z2525 53) 57),(R u57 (R u53 Z2525 53) 57)⟩,⟨Z3357,(R Z7018 u46 46),Z3357,Z3357⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3428,Z7077,(R u1 Z12 1)⟩,⟨(R Z783 u32 32),Z4682,(R Z783 u32 32),(R Z783 u32 32)⟩,⟨Z1567,(R Z5463 u91 91),Z1567,Z1567⟩,⟨Z2634,(R (R Z6166 u64 64) u128 128),Z2634,Z2634⟩⟩,⟨⟨(R u1 Z180 1),Z3675,Z7298,(R u1 Z180 1)⟩,⟨(R u68 Z1016 68),(R Z4855 u78 78),(R u68 Z1016 68),(R u68 Z1016 68)⟩,⟨(R u68 Z1848 68),(R (R Z5595 u32 32) u96 96),(R u68 Z1848 68),(R u68 Z1848 68)⟩,⟨(R u117 Z2751 117),Z6410,(R u117 Z2751 117),(R u117 Z2751 117)⟩⟩,⟨⟨(R u1 Z395 1),Z3875,(R (R (R Z7563 u46 46) u64 64) u128 128),(R u1 Z395 1)⟩,⟨Z1162,(R Z5018 u106 106),Z1162,Z1162⟩,⟨(R u104 Z2072 104),Z5678,(R u104 Z2072 104),(R u104 Z2072 104)⟩,⟨(R u57 Z2929 57),(R (R Z6685 u64 64) u128 128),(R u57 Z2929 57),(R u57 Z2929 57)⟩⟩,⟨⟨Z625,(R Z4368 u91 91),Z625,Z625⟩,⟨(R u90 Z1337 90),(R Z5218 u91 91),(R u90 Z1337 90),(R u90 Z1337 90)⟩,⟨(R Z2292 u106 106),(R Z5835 u109 109),(R Z2292 u106 106),(R Z2292 u106 106)⟩,⟨Z3105,(R Z6852 u46 46),Z3105,Z3105⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3493,(R (R Z7127 u64 64) u128 128),(R u65 Z31 65)⟩,⟨(R u65 Z851 65),(R Z4742 u78 78),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨Z1659,(R Z5494 u91 91),Z1659,Z1659⟩,⟨Z2677,Z6214,Z2677,Z2677⟩⟩,⟨⟨Z250,Z3738,(R Z7366 u46 46),Z250⟩,⟨Z1076,(R (R Z4879 u78 78) u109 109),Z1076,Z1076⟩,⟨(R u117 Z1903 117),(R (R (R Z5611 u32 32) u96 96) u106 106),(R u117 Z1903 117),(R u117 Z1903 117)⟩,⟨(R u117 Z2783 117),Z6454,(R u117 Z2783 117),(R u117 Z2783 117)⟩⟩,⟨⟨(R Z464 u26 26),(R (R (R Z3998 u32 32) u78 78) u96 96),(R Z7639 u46 46),(R Z464 u26 26)⟩,⟨Z1182,Z5039,Z1182,Z1182⟩,⟨Z2138,Z5722,Z2138,Z2138⟩,⟨(R u121 Z2945 121),Z6733,(R u121 Z2945 121),(R u121 Z2945 121)⟩⟩,⟨⟨Z664,(R (R (R Z4440 u32 32) u96 96) u109 109),Z664,Z664⟩,⟨Z1394,(R (R Z5244 u32 32) u96 96),Z1394,Z1394⟩,⟨(R u47 Z2404 47),Z5867,(R u47 Z2404 47),(R u47 Z2404 47)⟩,⟨Z3204,Z6908,Z3204,Z3204⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z92 1) 4),Z3545,(R (R Z7172 u64 64) u128 128),(R u4 (R u1 Z92 1) 4)⟩,⟨Z935,(R Z4778 u78 78),Z935,Z935⟩,⟨Z1735,(R (R Z5519 u32 32) u96 96),Z1735,Z1735⟩,⟨Z2709,Z6273,Z2709,Z2709⟩⟩,⟨⟨Z306,Z3792,(R (R Z7433 u64 64) u128 128),Z306⟩,⟨Z1115,(R (R (R Z4953 u32 32) u91 91) u96 96),Z1115,Z1115⟩,⟨(R u104 Z1962 104),(R (R (R Z5627 u32 32) u96 96) u109 109),(R u104 Z1962 104),(R u104 Z1962 104)⟩,⟨(R u53 Z2821 53),Z6500,(R u53 Z2821 53),(R u53 Z2821 53)⟩⟩,⟨⟨(R Z545 u91 91),(R Z4130 u91 91),(R Z7693 u46 46),(R Z545 u91 91)⟩,⟨Z1224,(R Z5097 u91 91),Z1224,Z1224⟩,⟨Z2224,(R (R Z5767 u106 106) u109 109),Z2224,Z2224⟩,⟨(R u57 Z3001 57),Z6770,(R u57 Z3001 57),(R u57 Z3001 57)⟩⟩,⟨⟨Z716,Z4470,Z716,Z716⟩,⟨Z1464,Z5281,Z1464,Z1464⟩,⟨(R u47 Z2420 47),(R Z6014 u46 46),(R u47 Z2420 47),(R u47 Z2420 47)⟩,⟨Z3323,(R Z6967 u46 46),Z3323,Z3323⟩⟩⟩,⟨⟨⟨(R u68 Z161 68),Z3594,(R (R Z7237 u64 64) u128 128),(R u68 Z161 68)⟩,⟨(R u4 Z980 4),(R (R (R Z4826 u32 32) u78 78) u96 96),(R u4 Z980 4),(R u4 Z980 4)⟩,⟨Z1802,(R Z5560 u109 109),Z1802,Z1802⟩,⟨(R u53 Z2732 53),(R Z6336 u46 46),(R u53 Z2732 53),(R u53 Z2732 53)⟩⟩,⟨⟨(R u4 Z345 4),Z3835,(R (R Z7473 u64 64) u128 128),(R u4 Z345 4)⟩,⟨Z1132,(R (R Z4985 u32 32) u96 96),Z1132,Z1132⟩,⟨Z2016,(R (R Z5643 u32 32) u96 96),Z2016,Z2016⟩,⟨(R (R Z2883 u40 40) u64 64),(R Z6586 u46 46),(R (R Z2883 u40 40) u64 64),(R (R Z2883 u40 40) u64 64)⟩⟩,⟨⟨(R u68 Z583 68),Z4250,(R Z7787 u46 46),(R u68 Z583 68)⟩,⟨(R u90 Z1315 90),Z5139,(R u90 Z1315 90),(R u90 Z1315 90)⟩,⟨Z2254,(R Z5794 u109 109),Z2254,Z2254⟩,⟨Z3072,(R Z6814 u46 46),Z3072,Z3072⟩⟩,⟨⟨Z742,(R Z4592 u109 109),Z742,Z742⟩,⟨Z1498,(R (R (R Z5437 u32 32) u91 91) u96 96),Z1498,Z1498⟩,⟨(R u121 (R u117 Z2551 117) 121),(R Z6085 u46 46),(R u121 (R u117 Z2551 117) 121),(R u121 (R u117 Z2551 117) 121)⟩,⟨Z3376,(R (R Z7036 u64 64) u128 128),Z3376,Z3376⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3445,Z7086,(R u1 Z16 1)⟩,⟨(R (R Z805 u78 78) u96 96),Z4694,(R (R Z805 u78 78) u96 96),(R (R Z805 u78 78) u96 96)⟩,⟨Z1571,(R (R Z5471 u91 91) u106 106),Z1571,Z1571⟩,⟨Z2646,Z6174,Z2646,Z2646⟩⟩,⟨⟨(R u65 Z207 65),Z3712,Z7305,(R u65 Z207 65)⟩,⟨(R u53 Z1032 53),(R (R (R Z4860 u78 78) u106 106) u109 109),(R u53 Z1032 53),(R u53 Z1032 53)⟩,⟨(R u104 (R u68 Z1857 68) 104),(R (R Z5599 u32 32) u96 96),(R u104 (R u68 Z1857 68) 104),(R u104 (R u68 Z1857 68) 104)⟩,⟨(R u53 Z2755 53),Z6418,(R u53 Z2755 53),(R u53 Z2755 53)⟩⟩,⟨⟨(R u65 Z421 65),Z3879,(R Z7584 u46 46),(R u65 Z421 65)⟩,⟨Z1167,Z5024,Z1167,Z1167⟩,⟨(R u104 Z2078 104),Z5700,(R u104 Z2078 104),(R u104 Z2078 104)⟩,⟨(R u121 Z2933 121),(R (R (R Z6697 u46 46) u64 64) u128 128),(R u121 Z2933 121),(R u121 Z2933 121)⟩⟩,⟨⟨(R (R Z647 u78 78) u109 109),(R Z4382 u106 106),(R (R Z647 u78 78) u109 109),(R (R Z647 u78 78) u109 109)⟩,⟨Z1342,(R Z5225 u106 106),Z1342,Z1342⟩,⟨(R u47 Z2308 47),Z5839,(R u47 Z2308 47),(R u47 Z2308 47)⟩,⟨(R u57 (R u53 Z3123 53) 57),(R (R Z6862 u64 64) u128 128),(R u57 (R u53 Z3123 53) 57),(R u57 (R u53 Z3123 53) 57)⟩⟩⟩,⟨⟨⟨Z35,Z3501,(R (R Z7136 u64 64) u128 128),Z35⟩,⟨(R Z885 u26 26),(R Z4746 u78 78),(R Z885 u26 26),(R Z885 u26 26)⟩,⟨(R u65 Z1694 65),(R Z5506 u91 91),(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨Z2690,(R (R Z6230 u64 64) u128 128),Z2690,Z2690⟩⟩,⟨⟨Z270,Z3760,(R (R Z7391 u64 64) u128 128),Z270⟩,⟨Z1090,(R Z4889 u78 78),Z1090,Z1090⟩,⟨Z1924,(R (R (R Z5615 u32 32) u96 96) u106 106),Z1924,Z1924⟩,⟨(R u117 Z2787 117),Z6466,(R u117 Z2787 117),(R u117 Z2787 117)⟩⟩,⟨⟨Z512,(R Z4032 u78 78),Z7655,Z512⟩,⟨Z1195,Z5044,Z1195,Z1195⟩,⟨(R Z2159 u46 46),(R Z5728 u109 109),(R Z2159 u46 46),(R Z2159 u46 46)⟩,⟨(R u57 Z2949 57),Z6740,(R u57 Z2949 57),(R u57 Z2949 57)⟩⟩,⟨⟨(R Z678 u46 46),(R (R Z4448 u32 32) u96 96),(R Z678 u46 46),(R Z678 u46 46)⟩,⟨(R Z1418 u26 26),Z5257,(R Z1418 u26 26),(R Z1418 u26 26)⟩,⟨(R u47 Z2408 47),Z5958,(R u47 Z2408 47),(R u47 Z2408 47)⟩,⟨(R Z3208 u128 128),Z6917,(R Z3208 u128 128),(R Z3208 u128 128)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z118 65) 68),Z3550,Z7186,(R u68 (R u65 Z118 65) 68)⟩,⟨Z942,(R (R (R (R Z4800 u32 32) u78 78) u91 91) u96 96),Z942,Z942⟩,⟨Z1761,Z5533,Z1761,Z1761⟩,⟨Z2715,(R (R Z6292 u64 64) u128 128),Z2715,Z2715⟩⟩,⟨⟨Z321,Z3803,Z7444,Z321⟩,⟨Z1119,(R (R Z4958 u91 91) u109 109),Z1119,Z1119⟩,⟨(R u104 Z1966 104),(R (R (R Z5631 u32 32) u96 96) u109 109),(R u104 Z1966 104),(R u104 Z1966 104)⟩,⟨(R u117 Z2835 117),Z6526,(R u117 Z2835 117),(R u117 Z2835 117)⟩⟩,⟨⟨(R u4 Z554 4),Z4146,(R (R Z7717 u64 64) u128 128),(R u4 Z554 4)⟩,⟨(R Z1232 u96 96),(R (R (R Z5117 u32 32) u96 96) u106 106),(R Z1232 u96 96),(R Z1232 u96 96)⟩,⟨(R Z2236 u111 111),(R Z5774 u106 106),(R Z2236 u111 111),(R Z2236 u111 111)⟩,⟨(R u57 Z3011 57),(R (R Z6778 u64 64) u128 128),(R u57 Z3011 57),(R u57 Z3011 57)⟩⟩,⟨⟨(R u47 Z720 47),Z4510,(R u47 Z720 47),(R u47 Z720 47)⟩,⟨Z1472,Z5302,Z1472,Z1472⟩,⟨(R (R (R Z2480 u40 40) u46 46) u64 64),(R (R Z6028 u64 64) u128 128),(R (R (R Z2480 u40 40) u46 46) u64 64),(R (R (R Z2480 u40 40) u46 46) u64 64)⟩,⟨Z3335,(R (R Z6981 u64 64) u128 128),Z3335,Z3335⟩⟩⟩,⟨⟨⟨(R u68 Z165 68),Z3620,(R Z7253 u46 46),(R u68 Z165 68)⟩,⟨(R u4 Z987 4),(R (R (R (R Z4830 u32 32) u78 78) u96 96) u109 109),(R u4 Z987 4),(R u4 Z987 4)⟩,⟨Z1813,(R Z5565 u109 109),Z1813,Z1813⟩,⟨(R u117 Z2738 117),Z6350,(R u117 Z2738 117),(R u117 Z2738 117)⟩⟩,⟨⟨(R u68 Z365 68),Z3841,(R (R Z7488 u64 64) u128 128),(R u68 Z365 68)⟩,⟨Z1137,(R (R Z4989 u32 32) u96 96),Z1137,Z1137⟩,⟨(R u104 Z2058 104),(R (R Z5647 u32 32) u96 96),(R u104 Z2058 104),(R u104 Z2058 104)⟩,⟨(R u104 Z2901 104),(R (R Z6598 u64 64) u128 128),(R u104 Z2901 104),(R u104 Z2901 104)⟩⟩,⟨⟨(R u68 Z590 68),(R (R (R Z4320 u32 32) u91 91) u96 96),(R (R Z7802 u64 64) u128 128),(R u68 Z590 68)⟩,⟨(R u90 Z1320 90),Z5147,(R u90 Z1320 90),(R u90 Z1320 90)⟩,⟨Z2264,Z5801,Z2264,Z2264⟩,⟨Z3086,Z6821,Z3086,Z3086⟩⟩,⟨⟨Z752,Z4602,Z752,Z752⟩,⟨Z1509,(R (R (R Z5441 u32 32) u91 91) u96 96),Z1509,Z1509⟩,⟨Z2582,(R (R Z6098 u64 64) u128 128),Z2582,Z2582⟩,⟨Z3386,Z7053,Z3386,Z3386⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3458,(R (R Z7106 u64 64) u128 128),(R u65 Z21 65)⟩,⟨(R Z809 u96 96),Z4727,(R Z809 u96 96),(R Z809 u96 96)⟩,⟨Z1594,(R Z5477 u91 91),Z1594,Z1594⟩,⟨Z2660,Z6186,Z2660,Z2660⟩⟩,⟨⟨(R u65 Z214 65),Z3725,(R Z7328 u46 46),(R u65 Z214 65)⟩,⟨(R u117 Z1058 117),(R (R Z4868 u78 78) u109 109),(R u117 Z1058 117),(R u117 Z1058 117)⟩,⟨(R u104 (R u68 Z1863 68) 104),(R (R Z5603 u32 32) u96 96),(R u104 (R u68 Z1863 68) 104),(R u104 (R u68 Z1863 68) 104)⟩,⟨(R u53 Z2759 53),(R Z6434 u46 46),(R u53 Z2759 53),(R u53 Z2759 53)⟩⟩,⟨⟨(R u65 Z428 65),Z3883,Z7597,(R u65 Z428 65)⟩,⟨Z1174,(R Z5029 u109 109),Z1174,Z1174⟩,⟨(R u104 Z2082 104),(R Z5712 u106 106),(R u104 Z2082 104),(R u104 Z2082 104)⟩,⟨(R u121 Z2937 121),(R (R Z6712 u64 64) u128 128),(R u121 Z2937 121),(R u121 Z2937 121)⟩⟩,⟨⟨(R Z651 u109 109),Z4410,(R Z651 u109 109),(R Z651 u109 109)⟩,⟨Z1349,(R (R Z5236 u32 32) u96 96),Z1349,Z1349⟩,⟨(R (R Z2395 u106 106) u109 109),Z5847,(R (R Z2395 u106 106) u109 109),(R (R Z2395 u106 106) u109 109)⟩,⟨Z3158,(R (R (R Z6880 u46 46) u64 64) u128 128),Z3158,Z3158⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z39 1) 4),Z3527,(R (R Z7144 u64 64) u128 128),(R u4 (R u1 Z39 1) 4)⟩,⟨(R u90 Z895 90),(R Z4750 u78 78),(R u90 Z895 90),(R u90 Z895 90)⟩,⟨Z1706,(R (R (R Z5511 u32 32) u96 96) u106 106),Z1706,Z1706⟩,⟨Z2697,Z6238,Z2697,Z2697⟩⟩,⟨⟨(R Z279 u78 78),Z3776,(R (R Z7410 u64 64) u128 128),(R Z279 u78 78)⟩,⟨Z1103,(R Z4895 u78 78),Z1103,Z1103⟩,⟨(R Z1949 u46 46),(R (R Z5619 u32 32) u96 96),(R Z1949 u46 46),(R Z1949 u46 46)⟩,⟨(R u53 Z2807 53),(R Z6480 u46 46),(R u53 Z2807 53),(R u53 Z2807 53)⟩⟩,⟨⟨Z518,(R (R Z4070 u32 32) u96 96),Z7665,Z518⟩,⟨(R Z1207 u32 32),Z5056,(R Z1207 u32 32),(R Z1207 u32 32)⟩,⟨(R u47 Z2194 47),Z5734,(R u47 Z2194 47),(R u47 Z2194 47)⟩,⟨(R u121 Z2973 121),(R (R Z6747 u64 64) u128 128),(R u121 Z2973 121),(R u121 Z2973 121)⟩⟩,⟨⟨Z708,(R (R Z4456 u32 32) u96 96),Z708,Z708⟩,⟨(R u90 Z1436 90),Z5263,(R u90 Z1436 90),(R u90 Z1436 90)⟩,⟨(R u47 Z2412 47),Z5974,(R u47 Z2412 47),(R u47 Z2412 47)⟩,⟨Z3255,Z6934,Z3255,Z3255⟩⟩⟩,⟨⟨⟨(R u4 Z147 4),Z3579,Z7197,(R u4 Z147 4)⟩,⟨Z966,(R (R Z4812 u78 78) u91 91),Z966,Z966⟩,⟨Z1765,Z5540,Z1765,Z1765⟩,⟨(R u53 Z2721 53),Z6306,(R u53 Z2721 53),(R u53 Z2721 53)⟩⟩,⟨⟨Z329,Z3809,Z7453,Z329⟩,⟨Z1123,Z4973,Z1123,Z1123⟩,⟨Z1977,(R (R Z5635 u32 32) u96 96),Z1977,Z1977⟩,⟨(R u117 Z2845 117),Z6544,(R u117 Z2845 117),(R u117 Z2845 117)⟩⟩,⟨⟨(R u4 Z561 4),Z4186,(R (R Z7740 u64 64) u128 128),(R u4 Z561 4)⟩,⟨(R u57 Z1248 57),(R (R Z5121 u32 32) u96 96),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨(R Z2240 u111 111),(R Z5782 u106 106),(R Z2240 u111 111),(R Z2240 u111 111)⟩,⟨(R u57 Z3015 57),Z6784,(R u57 Z3015 57),(R u57 Z3015 57)⟩⟩,⟨⟨(R u47 Z724 47),(R Z4556 u106 106),(R u47 Z724 47),(R u47 Z724 47)⟩,⟨Z1476,(R (R (R Z5418 u32 32) u91 91) u96 96),Z1476,Z1476⟩,⟨(R u104 Z2498 104),Z6042,(R u104 Z2498 104),(R u104 Z2498 104)⟩,⟨Z3351,(R (R Z7000 u64 64) u128 128),Z3351,Z3351⟩⟩⟩,⟨⟨⟨(R u68 Z169 68),Z3642,(R Z7268 u46 46),(R u68 Z169 68)⟩,⟨(R u68 Z1002 68),(R (R (R Z4834 u32 32) u78 78) u96 96),(R u68 Z1002 68),(R u68 Z1002 68)⟩,⟨Z1817,(R (R Z5587 u32 32) u96 96),Z1817,Z1817⟩,⟨(R u117 Z2742 117),Z6366,(R u117 Z2742 117),(R u117 Z2742 117)⟩⟩,⟨⟨(R u68 Z372 68),Z3860,(R Z7508 u46 46),(R u68 Z372 68)⟩,⟨Z1150,(R Z5004 u109 109),Z1150,Z1150⟩,⟨(R u104 Z2062 104),(R (R Z5651 u32 32) u96 96),(R u104 Z2062 104),(R u104 Z2062 104)⟩,⟨(R u57 Z2916 57),(R (R Z6628 u64 64) u128 128),(R u57 Z2916 57),(R u57 Z2916 57)⟩⟩,⟨⟨Z602,(R Z4333 u91 91),(R (R (R Z7829 u46 46) u64 64) u128 128),Z602⟩,⟨(R u90 Z1328 90),(R Z5168 u109 109),(R u90 Z1328 90),(R u90 Z1328 90)⟩,⟨Z2275,Z5814,Z2275,Z2275⟩,⟨Z3094,(R (R Z6828 u64 64) u128 128),Z3094,Z3094⟩⟩,⟨⟨(R Z756 u111 111),Z4620,(R Z756 u111 111),(R Z756 u111 111)⟩,⟨(R u90 Z1533 90),(R Z5448 u91 91),(R u90 Z1533 90),(R u90 Z1533 90)⟩,⟨Z2605,Z6110,Z2605,Z2605⟩,⟨Z3413,Z7061,Z3413,Z3413⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3424,Z7071,(R u1 Z8 1)⟩,⟨Z780,Z4666,Z780,Z780⟩,⟨Z1564,(R (R Z5456 u91 91) u109 109),Z1564,Z1564⟩,⟨Z2611,Z6142,Z2611,Z2611⟩⟩,⟨⟨(R u68 Z174 68),Z3651,(R (R Z7292 u64 64) u128 128),(R u68 Z174 68)⟩,⟨(R u68 Z1012 68),(R Z4850 u78 78),(R u68 Z1012 68),(R u68 Z1012 68)⟩,⟨(R u4 Z1833 4),(R (R Z5592 u32 32) u96 96),(R u4 Z1833 4),(R u4 Z1833 4)⟩,⟨(R u117 Z2748 117),(R (R Z6400 u64 64) u128 128),(R u117 Z2748 117),(R u117 Z2748 117)⟩⟩,⟨⟨Z387,Z3868,(R Z7535 u46 46),Z387⟩,⟨Z1158,Z5011,Z1158,Z1158⟩,⟨(R u104 Z2068 104),(R Z5669 u106 106),(R u104 Z2068 104),(R u104 Z2068 104)⟩,⟨(R u57 Z2926 57),(R Z6674 u46 46),(R u57 Z2926 57),(R u57 Z2926 57)⟩⟩,⟨⟨Z615,(R Z4354 u91 91),Z615,Z615⟩,⟨(R u90 Z1334 90),(R (R Z5212 u91 91) u106 106),(R u90 Z1334 90),(R u90 Z1334 90)⟩,⟨(R Z2289 u106 106),(R Z5824 u109 109),(R Z2289 u106 106),(R Z2289 u106 106)⟩,⟨Z3102,Z6846,Z3102,Z3102⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3488,(R (R Z7117 u64 64) u128 128),(R u65 Z28 65)⟩,⟨(R u65 Z840 65),(R (R (R Z4738 u32 32) u78 78) u96 96),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R (R Z1602 u91 91) u96 96),(R (R Z5485 u91 91) u109 109),(R (R Z1602 u91 91) u96 96),(R (R Z1602 u91 91) u96 96)⟩,⟨Z2667,Z6206,Z2667,Z2667⟩⟩,⟨⟨Z243,Z3733,(R (R Z7352 u64 64) u128 128),Z243⟩,⟨(R u117 Z1067 117),(R Z4875 u78 78),(R u117 Z1067 117),(R u117 Z1067 117)⟩,⟨(R u53 Z1885 53),(R (R (R Z5608 u32 32) u96 96) u106 106),(R u53 Z1885 53),(R u53 Z1885 53)⟩,⟨(R u117 Z2780 117),(R (R Z6447 u64 64) u128 128),(R u117 Z2780 117),(R u117 Z2780 117)⟩⟩,⟨⟨Z453,Z3963,(R (R Z7626 u64 64) u128 128),Z453⟩,⟨Z1179,(R Z5034 u109 109),Z1179,Z1179⟩,⟨(R u121 Z2123 121),Z5719,(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨(R u121 Z2942 121),(R Z6727 u46 46),(R u121 Z2942 121),(R u121 Z2942 121)⟩⟩,⟨⟨Z658,(R (R Z4434 u32 32) u96 96),Z658,Z658⟩,⟨Z1360,(R (R Z5241 u32 32) u96 96),Z1360,Z1360⟩,⟨(R (R Z2400 u78 78) u106 106),Z5863,(R (R Z2400 u78 78) u106 106),(R (R Z2400 u78 78) u106 106)⟩,⟨(R Z3183 u46 46),Z6902,(R Z3183 u46 46),(R Z3183 u46 46)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z89 1) 4),Z3539,(R (R Z7166 u64 64) u128 128),(R u4 (R u1 Z89 1) 4)⟩,⟨Z913,(R (R Z4769 u78 78) u91 91),Z913,Z913⟩,⟨Z1726,(R (R Z5516 u32 32) u96 96),Z1726,Z1726⟩,⟨Z2705,Z6258,Z2705,Z2705⟩⟩,⟨⟨Z302,Z3786,Z7426,Z302⟩,⟨Z1110,Z4915,Z1110,Z1110⟩,⟨Z1955,(R (R Z5624 u32 32) u96 96),Z1955,Z1955⟩,⟨(R u53 Z2818 53),(R (R Z6492 u64 64) u128 128),(R u53 Z2818 53),(R u53 Z2818 53)⟩⟩,⟨⟨Z541,Z4116,(R Z7683 u46 46),Z541⟩,⟨Z1215,(R (R (R Z5089 u32 32) u91 91) u96 96),Z1215,Z1215⟩,⟨Z2217,(R Z5758 u106 106),Z2217,Z2217⟩,⟨(R u121 (R u90 Z2981 90) 121),Z6764,(R u121 (R u90 Z2981 90) 121),(R u121 (R u90 Z2981 90) 121)⟩⟩,⟨⟨Z713,(R (R Z4464 u32 32) u96 96),Z713,Z713⟩,⟨Z1453,(R Z5276 u106 106),Z1453,Z1453⟩,⟨(R u47 Z2417 47),Z5994,(R u47 Z2417 47),(R u47 Z2417 47)⟩,⟨(R Z3263 u111 111),(R Z6955 u46 46),(R Z3263 u111 111),(R Z3263 u111 111)⟩⟩⟩,⟨⟨⟨(R u4 Z158 4),Z3589,(R Z7223 u46 46),(R u4 Z158 4)⟩,⟨(R u4 Z973 4),(R Z4819 u78 78),(R u4 Z973 4),(R u4 Z973 4)⟩,⟨Z1790,Z5557,Z1790,Z1790⟩,⟨(R u53 Z2728 53),Z6322,(R u53 Z2728 53),(R u53 Z2728 53)⟩⟩,⟨⟨(R u4 Z335 4),Z3829,Z7466,(R u4 Z335 4)⟩,⟨Z1128,(R (R Z4982 u32 32) u96 96),Z1128,Z1128⟩,⟨(R u104 Z2009 104),(R (R Z5640 u32 32) u96 96),(R u104 Z2009 104),(R u104 Z2009 104)⟩,⟨Z2859,(R (R Z6566 u64 64) u128 128),Z2859,Z2859⟩⟩,⟨⟨(R u68 Z577 68),Z4212,(R (R (R Z7765 u46 46) u64 64) u128 128),(R u68 Z577 68)⟩,⟨(R u121 (R u90 Z1271 90) 121),(R (R Z5126 u32 32) u96 96),(R u121 (R u90 Z1271 90) 121),(R u121 (R u90 Z1271 90) 121)⟩,⟨Z2246,(R Z5789 u109 109),Z2246,Z2246⟩,⟨(R u121 Z3037 121),Z6797,(R u121 Z3037 121),(R u121 Z3037 121)⟩⟩,⟨⟨Z736,(R Z4578 u106 106),Z736,Z736⟩,⟨Z1495,(R (R (R Z5434 u32 32) u91 91) u96 96),Z1495,Z1495⟩,⟨(R u121 (R u117 Z2538 117) 121),Z6062,(R u121 (R u117 Z2538 117) 121),(R u121 (R u117 Z2538 117) 121)⟩,⟨Z3359,(R (R Z7021 u64 64) u128 128),Z3359,Z3359⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3430,(R Z7078 u46 46),(R u1 Z13 1)⟩,⟨(R Z784 u32 32),Z4683,(R Z784 u32 32),(R Z784 u32 32)⟩,⟨Z1568,(R (R Z5466 u91 91) u106 106),Z1568,Z1568⟩,⟨Z2635,(R (R Z6168 u64 64) u128 128),Z2635,Z2635⟩⟩,⟨⟨(R u1 Z186 1),Z3677,Z7300,(R u1 Z186 1)⟩,⟨Z1018,(R Z4856 u78 78),Z1018,Z1018⟩,⟨(R u104 (R u68 Z1851 68) 104),(R (R Z5596 u32 32) u96 96),(R u104 (R u68 Z1851 68) 104),(R u104 (R u68 Z1851 68) 104)⟩,⟨(R u117 Z2752 117),Z6412,(R u117 Z2752 117),(R u117 Z2752 117)⟩⟩,⟨⟨(R u1 Z398 1),Z3876,Z7568,(R u1 Z398 1)⟩,⟨Z1163,(R Z5021 u109 109),Z1163,Z1163⟩,⟨(R u104 Z2073 104),(R Z5682 u109 109),(R u104 Z2073 104),(R u104 Z2073 104)⟩,⟨(R u121 Z2930 121),(R (R Z6686 u64 64) u128 128),(R u121 Z2930 121),(R u121 Z2930 121)⟩⟩,⟨⟨Z637,(R (R Z4370 u32 32) u96 96),Z637,Z637⟩,⟨(R u90 Z1338 90),(R Z5220 u91 91),(R u90 Z1338 90),(R u90 Z1338 90)⟩,⟨Z2293,(R Z5836 u109 109),Z2293,Z2293⟩,⟨(R u57 (R u53 Z3110 53) 57),Z6854,(R u57 (R u53 Z3110 53) 57),(R u57 (R u53 Z3110 53) 57)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3495,Z7128,(R u65 Z32 65)⟩,⟨(R u65 Z854 65),(R (R Z4743 u78 78) u109 109),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨(R u1 Z1663 1),(R Z5498 u91 91),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨Z2678,(R Z6218 u46 46),Z2678,Z2678⟩⟩,⟨⟨Z251,Z3739,(R (R Z7369 u64 64) u128 128),Z251⟩,⟨Z1079,(R (R Z4880 u78 78) u109 109),Z1079,Z1079⟩,⟨(R u117 Z1907 117),(R (R (R Z5612 u32 32) u96 96) u106 106),(R u117 Z1907 117),(R u117 Z1907 117)⟩,⟨(R u117 Z2784 117),Z6458,(R u117 Z2784 117),(R u117 Z2784 117)⟩⟩,⟨⟨(R u90 Z469 90),(R (R (R Z3999 u32 32) u78 78) u96 96),(R (R Z7642 u64 64) u128 128),(R u90 Z469 90)⟩,⟨Z1186,Z5040,Z1186,Z1186⟩,⟨Z2140,Z5723,Z2140,Z2140⟩,⟨Z2946,Z6736,Z2946,Z2946⟩⟩,⟨⟨Z666,(R (R Z4443 u32 32) u96 96),Z666,Z666⟩,⟨Z1403,(R (R Z5245 u32 32) u96 96),Z1403,Z1403⟩,⟨(R u47 Z2405 47),Z5869,(R u47 Z2405 47),(R u47 Z2405 47)⟩,⟨(R Z3205 u128 128),Z6912,(R Z3205 u128 128),(R Z3205 u128 128)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z115 65) 68),Z3546,Z7173,(R u68 (R u65 Z115 65) 68)⟩,⟨Z938,(R Z4779 u78 78),Z938,Z938⟩,⟨Z1744,(R (R Z5520 u32 32) u96 96),Z1744,Z1744⟩,⟨Z2710,(R Z6278 u46 46),Z2710,Z2710⟩⟩,⟨⟨Z307,Z3794,Z7439,Z307⟩,⟨Z1116,(R Z4954 u91 91),Z1116,Z1116⟩,⟨(R u104 Z1963 104),(R (R (R Z5628 u32 32) u96 96) u109 109),(R u104 Z1963 104),(R u104 Z1963 104)⟩,⟨(R u53 Z2822 53),Z6502,(R u53 Z2822 53),(R u53 Z2822 53)⟩⟩,⟨⟨Z546,Z4134,(R (R Z7696 u64 64) u128 128),Z546⟩,⟨(R Z1229 u96 96),(R (R Z5102 u32 32) u96 96),(R Z1229 u96 96),(R Z1229 u96 96)⟩,⟨Z2225,(R Z5768 u106 106),Z2225,Z2225⟩,⟨(R u57 Z3002 57),Z6772,(R u57 Z3002 57),(R u57 Z3002 57)⟩⟩,⟨⟨Z717,(R Z4474 u106 106),Z717,Z717⟩,⟨Z1469,Z5282,Z1469,Z1469⟩,⟨(R u47 Z2421 47),(R Z6016 u46 46),(R u47 Z2421 47),(R u47 Z2421 47)⟩,⟨Z3327,(R (R Z6970 u64 64) u128 128),Z3327,Z3327⟩⟩⟩,⟨⟨⟨(R u68 Z162 68),Z3595,Z7243,(R u68 Z162 68)⟩,⟨(R u4 Z982 4),(R (R (R Z4827 u32 32) u78 78) u96 96),(R u4 Z982 4),(R u4 Z982 4)⟩,⟨Z1803,(R Z5562 u109 109),Z1803,Z1803⟩,⟨(R u53 Z2735 53),Z6342,(R u53 Z2735 53),(R u53 Z2735 53)⟩⟩,⟨⟨(R u4 Z346 4),Z3837,(R (R Z7482 u64 64) u128 128),(R u4 Z346 4)⟩,⟨Z1134,(R (R Z4986 u32 32) u96 96),Z1134,Z1134⟩,⟨Z2022,(R (R Z5644 u32 32) u96 96),Z2022,Z2022⟩,⟨(R u104 Z2891 104),(R Z6588 u46 46),(R u104 Z2891 104),(R u104 Z2891 104)⟩⟩,⟨⟨(R u68 Z586 68),Z4252,(R (R Z7790 u64 64) u128 128),(R u68 Z586 68)⟩,⟨(R u90 Z1316 90),(R Z5140 u109 109),(R u90 Z1316 90),(R u90 Z1316 90)⟩,⟨Z2256,(R Z5795 u109 109),Z2256,Z2256⟩,⟨(R Z3073 u64 64),(R (R Z6817 u64 64) u128 128),(R Z3073 u64 64),(R Z3073 u64 64)⟩⟩,⟨⟨Z743,Z4596,Z743,Z743⟩,⟨Z1499,(R (R (R Z5438 u32 32) u91 91) u96 96),Z1499,Z1499⟩,⟨Z2560,(R Z6086 u46 46),Z2560,Z2560⟩,⟨Z3382,Z7038,Z3382,Z3382⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3446,(R (R Z7094 u64 64) u128 128),(R u1 Z17 1)⟩,⟨(R Z806 u78 78),Z4704,(R Z806 u78 78),(R Z806 u78 78)⟩,⟨Z1572,(R (R Z5472 u91 91) u106 106),Z1572,Z1572⟩,⟨Z2648,Z6178,Z2648,Z2648⟩⟩,⟨⟨(R u65 Z208 65),Z3713,(R (R Z7306 u64 64) u128 128),(R u65 Z208 65)⟩,⟨(R u53 Z1038 53),(R (R Z4861 u78 78) u106 106),(R u53 Z1038 53),(R u53 Z1038 53)⟩,⟨(R u68 Z1859 68),(R (R (R Z5600 u32 32) u96 96) u109 109),(R u68 Z1859 68),(R u68 Z1859 68)⟩,⟨(R u53 Z2756 53),Z6422,(R u53 Z2756 53),(R u53 Z2756 53)⟩⟩,⟨⟨(R u65 Z422 65),Z3880,(R (R Z7587 u64 64) u128 128),(R u65 Z422 65)⟩,⟨Z1169,Z5025,Z1169,Z1169⟩,⟨(R u104 Z2079 104),Z5705,(R u104 Z2079 104),(R u104 Z2079 104)⟩,⟨(R u121 Z2934 121),(R (R (R Z6698 u46 46) u64 64) u128 128),(R u121 Z2934 121),(R u121 Z2934 121)⟩⟩,⟨⟨(R (R Z648 u78 78) u109 109),(R Z4390 u109 109),(R (R Z648 u78 78) u109 109),(R (R Z648 u78 78) u109 109)⟩,⟨Z1343,Z5233,Z1343,Z1343⟩,⟨(R u47 Z2310 47),Z5842,(R u47 Z2310 47),(R u47 Z2310 47)⟩,⟨(R u121 (R u117 Z3136 117) 121),(R (R Z6868 u64 64) u128 128),(R u121 (R u117 Z3136 117) 121),(R u121 (R u117 Z3136 117) 121)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z36 1) 4),Z3503,Z7137,(R u4 (R u1 Z36 1) 4)⟩,⟨Z887,(R Z4747 u78 78),Z887,Z887⟩,⟨(R u65 Z1698 65),(R Z5508 u91 91),(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨Z2692,(R (R Z6232 u64 64) u128 128),Z2692,Z2692⟩⟩,⟨⟨(R Z275 u78 78),Z3762,(R (R (R Z7394 u46 46) u64 64) u128 128),(R Z275 u78 78)⟩,⟨Z1093,(R Z4890 u78 78),Z1093,Z1093⟩,⟨(R (R Z1945 u40 40) u46 46),(R (R (R Z5616 u32 32) u96 96) u106 106),(R (R Z1945 u40 40) u46 46),(R (R Z1945 u40 40) u46 46)⟩,⟨(R u117 Z2788 117),Z6468,(R u117 Z2788 117),(R u117 Z2788 117)⟩⟩,⟨⟨Z514,Z4056,(R Z7656 u46 46),Z514⟩,⟨Z1198,Z5046,Z1198,Z1198⟩,⟨(R Z2161 u46 46),(R Z5729 u109 109),(R Z2161 u46 46),(R Z2161 u46 46)⟩,⟨(R u57 Z2951 57),Z6743,(R u57 Z2951 57),(R u57 Z2951 57)⟩⟩,⟨⟨Z705,(R (R Z4450 u32 32) u96 96),Z705,Z705⟩,⟨(R Z1419 u32 32),(R Z5258 u106 106),(R Z1419 u32 32),(R Z1419 u32 32)⟩,⟨(R u47 Z2409 47),Z5962,(R u47 Z2409 47),(R u47 Z2409 47)⟩,⟨Z3209,Z6923,Z3209,Z3209⟩⟩⟩,⟨⟨⟨(R u4 Z144 4),Z3555,(R (R Z7187 u64 64) u128 128),(R u4 Z144 4)⟩,⟨Z947,(R (R Z4802 u78 78) u91 91),Z947,Z947⟩,⟨(R Z1762 u106 106),(R Z5534 u109 109),(R Z1762 u106 106),(R Z1762 u106 106)⟩,⟨Z2716,Z6294,Z2716,Z2716⟩⟩,⟨⟨Z322,Z3805,(R Z7449 u46 46),Z322⟩,⟨Z1120,(R Z4960 u91 91),Z1120,Z1120⟩,⟨Z1968,(R (R Z5632 u32 32) u96 96),Z1968,Z1968⟩,⟨(R u117 Z2836 117),(R (R Z6530 u64 64) u128 128),(R u117 Z2836 117),(R u117 Z2836 117)⟩⟩,⟨⟨(R u4 Z555 4),(R Z4150 u106 106),(R (R Z7726 u64 64) u128 128),(R u4 Z555 4)⟩,⟨(R Z1233 u96 96),(R (R Z5118 u32 32) u96 96),(R Z1233 u96 96),(R Z1233 u96 96)⟩,⟨(R Z2237 u111 111),(R Z5776 u106 106),(R Z2237 u111 111),(R Z2237 u111 111)⟩,⟨(R u57 Z3012 57),Z6780,(R u57 Z3012 57),(R u57 Z3012 57)⟩⟩,⟨⟨(R u47 Z721 47),Z4520,(R u47 Z721 47),(R u47 Z721 47)⟩,⟨Z1473,Z5303,Z1473,Z1473⟩,⟨(R u104 Z2491 104),Z6034,(R u104 Z2491 104),(R u104 Z2491 104)⟩,⟨Z3337,(R Z6988 u46 46),Z3337,Z3337⟩⟩⟩,⟨⟨⟨(R u68 Z166 68),Z3633,(R (R Z7256 u64 64) u128 128),(R u68 Z166 68)⟩,⟨(R u4 Z989 4),(R (R (R Z4831 u32 32) u78 78) u96 96),(R u4 Z989 4),(R u4 Z989 4)⟩,⟨Z1814,Z5576,Z1814,Z1814⟩,⟨(R u117 Z2739 117),Z6354,(R u117 Z2739 117),(R u117 Z2739 117)⟩⟩,⟨⟨(R u68 Z366 68),Z3854,Z7492,(R u68 Z366 68)⟩,⟨Z1138,(R (R Z4990 u32 32) u96 96),Z1138,Z1138⟩,⟨(R u104 Z2059 104),(R (R Z5648 u32 32) u96 96),(R u104 Z2059 104),(R u104 Z2059 104)⟩,⟨(R u104 Z2904 104),Z6602,(R u104 Z2904 104),(R u104 Z2904 104)⟩⟩,⟨⟨(R u68 Z592 68),(R Z4322 u91 91),(R (R (R Z7814 u46 46) u64 64) u128 128),(R u68 Z592 68)⟩,⟨(R u90 Z1322 90),(R Z5157 u109 109),(R u90 Z1322 90),(R u90 Z1322 90)⟩,⟨Z2267,Z5802,Z2267,Z2267⟩,⟨Z3087,Z6822,Z3087,Z3087⟩⟩,⟨⟨(R Z753 u111 111),Z4604,(R Z753 u111 111),(R Z753 u111 111)⟩,⟨Z1510,(R (R (R Z5442 u32 32) u91 91) u96 96),Z1510,Z1510⟩,⟨Z2585,(R (R Z6099 u64 64) u128 128),Z2585,Z2585⟩,⟨Z3388,Z7056,Z3388,Z3388⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3469,Z7107,(R u65 Z22 65)⟩,⟨(R (R Z810 u78 78) u96 96),Z4730,(R (R Z810 u78 78) u96 96),(R (R Z810 u78 78) u96 96)⟩,⟨Z1595,(R Z5478 u91 91),Z1595,Z1595⟩,⟨Z2661,Z6188,Z2661,Z2661⟩⟩,⟨⟨(R u65 Z218 65),Z3726,(R (R Z7331 u64 64) u128 128),(R u65 Z218 65)⟩,⟨(R u117 Z1059 117),(R Z4869 u78 78),(R u117 Z1059 117),(R u117 Z1059 117)⟩,⟨(R u68 Z1864 68),(R (R Z5604 u32 32) u96 96),(R u68 Z1864 68),(R u68 Z1864 68)⟩,⟨(R u53 Z2760 53),(R Z6436 u46 46),(R u53 Z2760 53),(R u53 Z2760 53)⟩⟩,⟨⟨(R u65 Z430 65),Z3884,Z7600,(R u65 Z430 65)⟩,⟨Z1175,(R Z5030 u109 109),Z1175,Z1175⟩,⟨Z2083,(R Z5714 u106 106),Z2083,Z2083⟩,⟨(R u121 Z2938 121),Z6716,(R u121 Z2938 121),(R u121 Z2938 121)⟩⟩,⟨⟨Z653,(R (R Z4422 u32 32) u96 96),Z653,Z653⟩,⟨Z1352,(R (R (R Z5237 u32 32) u96 96) u106 106),Z1352,Z1352⟩,⟨(R (R (R Z2396 u78 78) u106 106) u109 109),Z5852,(R (R (R Z2396 u78 78) u106 106) u109 109),(R (R (R Z2396 u78 78) u106 106) u109 109)⟩,⟨(R (R Z3179 u46 46) u64 64),(R (R Z6883 u64 64) u128 128),(R (R Z3179 u46 46) u64 64),(R (R Z3179 u46 46) u64 64)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z62 65) 68),Z3530,(R Z7148 u46 46),(R u68 (R u65 Z62 65) 68)⟩,⟨(R u90 Z899 90),(R (R (R Z4755 u32 32) u78 78) u96 96),(R u90 Z899 90),(R u90 Z899 90)⟩,⟨Z1712,(R (R Z5512 u32 32) u96 96),Z1712,Z1712⟩,⟨Z2698,Z6242,Z2698,Z2698⟩⟩,⟨⟨(R Z280 u78 78),Z3778,(R Z7419 u46 46),(R Z280 u78 78)⟩,⟨Z1104,(R Z4898 u78 78),Z1104,Z1104⟩,⟨(R (R Z1950 u40 40) u46 46),(R (R Z5620 u32 32) u96 96),(R (R Z1950 u40 40) u46 46),(R (R Z1950 u40 40) u46 46)⟩,⟨(R u53 Z2808 53),Z6486,(R u53 Z2808 53),(R u53 Z2808 53)⟩⟩,⟨⟨Z523,(R (R Z4071 u32 32) u96 96),(R (R Z7666 u64 64) u128 128),Z523⟩,⟨(R Z1208 u32 32),(R Z5058 u91 91),(R Z1208 u32 32),(R Z1208 u32 32)⟩,⟨(R u47 Z2196 47),Z5735,(R u47 Z2196 47),(R u47 Z2196 47)⟩,⟨(R u121 Z2974 121),Z6749,(R u121 Z2974 121),(R u121 Z2974 121)⟩⟩,⟨⟨(R u47 Z709 47),(R (R Z4458 u32 32) u96 96),(R u47 Z709 47),(R u47 Z709 47)⟩,⟨(R (R Z1445 u91 91) u96 96),Z5266,(R (R Z1445 u91 91) u96 96),(R (R Z1445 u91 91) u96 96)⟩,⟨(R u47 Z2413 47),Z5978,(R u47 Z2413 47),(R u47 Z2413 47)⟩,⟨(R (R Z3258 u111 111) u128 128),Z6937,(R (R Z3258 u111 111) u128 128),(R (R Z3258 u111 111) u128 128)⟩⟩⟩,⟨⟨⟨(R u4 Z152 4),Z3581,(R Z7198 u46 46),(R u4 Z152 4)⟩,⟨(R Z967 u91 91),(R (R (R Z4813 u32 32) u78 78) u96 96),(R Z967 u91 91),(R Z967 u91 91)⟩,⟨Z1782,(R Z5544 u106 106),Z1782,Z1782⟩,⟨(R u53 Z2722 53),Z6310,(R u53 Z2722 53),(R u53 Z2722 53)⟩⟩,⟨⟨Z330,Z3823,(R Z7457 u46 46),Z330⟩,⟨Z1124,Z4976,Z1124,Z1124⟩,⟨Z1990,(R (R Z5636 u32 32) u96 96),Z1990,Z1990⟩,⟨(R u117 Z2846 117),Z6550,(R u117 Z2846 117),(R u117 Z2846 117)⟩⟩,⟨⟨(R u4 Z563 4),(R Z4196 u91 91),(R (R Z7747 u64 64) u128 128),(R u4 Z563 4)⟩,⟨(R u57 Z1250 57),(R (R Z5122 u32 32) u96 96),(R u57 Z1250 57),(R u57 Z1250 57)⟩,⟨(R Z2241 u111 111),(R Z5783 u106 106),(R Z2241 u111 111),(R Z2241 u111 111)⟩,⟨(R u121 Z3026 121),Z6788,(R u121 Z3026 121),(R u121 Z3026 121)⟩⟩,⟨⟨(R u47 Z725 47),(R (R Z4558 u106 106) u109 109),(R u47 Z725 47),(R u47 Z725 47)⟩,⟨Z1479,(R (R Z5421 u91 91) u106 106),Z1479,Z1479⟩,⟨(R (R Z2503 u111 111) u128 128),Z6044,(R (R Z2503 u111 111) u128 128),(R (R Z2503 u111 111) u128 128)⟩,⟨Z3352,(R Z7005 u46 46),Z3352,Z3352⟩⟩⟩,⟨⟨⟨(R u68 Z170 68),Z3644,(R (R Z7271 u64 64) u128 128),(R u68 Z170 68)⟩,⟨(R u68 Z1004 68),(R (R (R Z4835 u32 32) u78 78) u96 96),(R u68 Z1004 68),(R u68 Z1004 68)⟩,⟨Z1818,(R (R (R Z5588 u32 32) u96 96) u106 106),Z1818,Z1818⟩,⟨(R u117 Z2743 117),Z6374,(R u117 Z2743 117),(R u117 Z2743 117)⟩⟩,⟨⟨(R u104 (R u68 Z373 68) 104),Z3861,(R (R Z7511 u64 64) u128 128),(R u104 (R u68 Z373 68) 104)⟩,⟨Z1151,Z5005,Z1151,Z1151⟩,⟨(R u104 Z2064 104),(R (R Z5652 u32 32) u96 96),(R u104 Z2064 104),(R u104 Z2064 104)⟩,⟨(R u57 Z2918 57),Z6634,(R u57 Z2918 57),(R u57 Z2918 57)⟩⟩,⟨⟨Z603,(R Z4334 u91 91),(R (R Z7832 u64 64) u128 128),Z603⟩,⟨(R u90 Z1329 90),Z5177,(R u90 Z1329 90),(R u90 Z1329 90)⟩,⟨Z2276,(R Z5819 u109 109),Z2276,Z2276⟩,⟨Z3098,(R Z6835 u46 46),Z3098,Z3098⟩⟩,⟨⟨(R Z757 u111 111),(R Z4630 u109 109),(R Z757 u111 111),(R Z757 u111 111)⟩,⟨Z1535,(R Z5451 u91 91),Z1535,Z1535⟩,⟨Z2607,Z6118,Z2607,Z2607⟩,⟨Z3415,Z7063,Z3415,Z3415⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3425,Z7072,(R u1 Z9 1)⟩,⟨(R Z781 u32 32),Z4674,(R Z781 u32 32),(R Z781 u32 32)⟩,⟨Z1565,(R Z5459 u91 91),Z1565,Z1565⟩,⟨Z2613,(R Z6154 u46 46),Z2613,Z2613⟩⟩,⟨⟨Z175,Z3671,Z7295,Z175⟩,⟨(R u68 Z1013 68),(R (R Z4851 u78 78) u109 109),(R u68 Z1013 68),(R u68 Z1013 68)⟩,⟨(R u4 Z1834 4),(R (R Z5593 u32 32) u96 96),(R u4 Z1834 4),(R u4 Z1834 4)⟩,⟨(R u117 Z2749 117),Z6402,(R u117 Z2749 117),(R u117 Z2749 117)⟩⟩,⟨⟨(R u1 Z389 1),Z3873,(R (R Z7538 u64 64) u128 128),(R u1 Z389 1)⟩,⟨Z1160,(R Z5012 u106 106),Z1160,Z1160⟩,⟨(R u104 Z2070 104),(R Z5672 u109 109),(R u104 Z2070 104),(R u104 Z2070 104)⟩,⟨(R u57 Z2927 57),(R Z6676 u46 46),(R u57 Z2927 57),(R u57 Z2927 57)⟩⟩,⟨⟨Z619,(R Z4358 u91 91),Z619,Z619⟩,⟨(R u90 Z1335 90),(R Z5213 u91 91),(R u90 Z1335 90),(R u90 Z1335 90)⟩,⟨(R Z2290 u106 106),(R Z5827 u109 109),(R Z2290 u106 106),(R Z2290 u106 106)⟩,⟨(R Z3103 u128 128),(R (R Z6847 u64 64) u128 128),(R Z3103 u128 128),(R Z3103 u128 128)⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3489,Z7120,(R u65 Z29 65)⟩,⟨(R u65 Z843 65),(R Z4740 u78 78),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R Z1603 u96 96),(R (R Z5486 u91 91) u109 109),(R Z1603 u96 96),(R Z1603 u96 96)⟩,⟨Z2668,Z6208,Z2668,Z2668⟩⟩,⟨⟨Z248,Z3735,(R Z7358 u46 46),Z248⟩,⟨(R u117 Z1069 117),(R (R Z4876 u78 78) u109 109),(R u117 Z1069 117),(R u117 Z1069 117)⟩,⟨(R u53 Z1887 53),(R (R (R (R Z5609 u32 32) u96 96) u106 106) u109 109),(R u53 Z1887 53),(R u53 Z1887 53)⟩,⟨(R u117 Z2781 117),(R (R Z6448 u64 64) u128 128),(R u117 Z2781 117),(R u117 Z2781 117)⟩⟩,⟨⟨(R Z461 u26 26),(R Z3994 u78 78),(R (R (R Z7629 u46 46) u64 64) u128 128),(R Z461 u26 26)⟩,⟨Z1180,(R Z5035 u109 109),Z1180,Z1180⟩,⟨(R u121 Z2125 121),Z5720,(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨(R u121 Z2943 121),(R (R Z6730 u64 64) u128 128),(R u121 Z2943 121),(R u121 Z2943 121)⟩⟩,⟨⟨Z660,(R (R Z4436 u32 32) u96 96),Z660,Z660⟩,⟨Z1363,(R (R Z5242 u32 32) u96 96),Z1363,Z1363⟩,⟨(R u47 Z2402 47),Z5865,(R u47 Z2402 47),(R u47 Z2402 47)⟩,⟨(R (R Z3184 u46 46) u64 64),Z6904,(R (R Z3184 u46 46) u64 64),(R (R Z3184 u46 46) u64 64)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z90 1) 4),Z3540,(R Z7168 u46 46),(R u4 (R u1 Z90 1) 4)⟩,⟨Z917,(R (R (R Z4771 u32 32) u78 78) u96 96),Z917,Z917⟩,⟨Z1729,(R (R Z5517 u32 32) u96 96),Z1729,Z1729⟩,⟨Z2706,Z6260,Z2706,Z2706⟩⟩,⟨⟨Z303,Z3787,Z7427,Z303⟩,⟨Z1113,(R (R Z4924 u32 32) u96 96),Z1113,Z1113⟩,⟨Z1959,(R (R (R Z5625 u32 32) u96 96) u109 109),Z1959,Z1959⟩,⟨(R u53 Z2819 53),Z6494,(R u53 Z2819 53),(R u53 Z2819 53)⟩⟩,⟨⟨(R Z543 u91 91),Z4118,(R (R (R Z7684 u46 46) u64 64) u128 128),(R Z543 u91 91)⟩,⟨Z1218,(R (R Z5092 u91 91) u106 106),Z1218,Z1218⟩,⟨Z2219,(R Z5760 u106 106),Z2219,Z2219⟩,⟨Z2999,Z6767,Z2999,Z2999⟩⟩,⟨⟨(R u47 Z714 47),(R (R Z4466 u32 32) u96 96),(R u47 Z714 47),(R u47 Z714 47)⟩,⟨Z1455,(R Z5277 u109 109),Z1455,Z1455⟩,⟨(R u47 Z2418 47),Z6002,(R u47 Z2418 47),(R u47 Z2418 47)⟩,⟨Z3319,(R (R Z6958 u64 64) u128 128),Z3319,Z3319⟩⟩⟩,⟨⟨⟨(R u68 Z159 68),Z3591,(R (R Z7226 u64 64) u128 128),(R u68 Z159 68)⟩,⟨(R u4 Z976 4),(R Z4820 u78 78),(R u4 Z976 4),(R u4 Z976 4)⟩,⟨Z1797,Z5558,Z1797,Z1797⟩,⟨(R u53 Z2729 53),Z6330,(R u53 Z2729 53),(R u53 Z2729 53)⟩⟩,⟨⟨(R u4 Z339 4),Z3830,(R (R Z7467 u64 64) u128 128),(R u4 Z339 4)⟩,⟨Z1129,(R (R (R Z4983 u32 32) u96 96) u109 109),Z1129,Z1129⟩,⟨(R u104 Z2010 104),(R (R Z5641 u32 32) u96 96),(R u104 Z2010 104),(R u104 Z2010 104)⟩,⟨(R (R Z2880 u40 40) u64 64),(R (R Z6568 u64 64) u128 128),(R (R Z2880 u40 40) u64 64),(R (R Z2880 u40 40) u64 64)⟩⟩,⟨⟨(R u68 Z580 68),Z4220,(R (R Z7768 u64 64) u128 128),(R u68 Z580 68)⟩,⟨(R u121 Z1279 121),Z5132,(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨Z2248,(R Z5792 u109 109),Z2248,Z2248⟩,⟨(R u121 Z3039 121),Z6798,(R u121 Z3039 121),(R u121 Z3039 121)⟩⟩,⟨⟨Z737,(R Z4579 u106 106),Z737,Z737⟩,⟨Z1496,(R (R (R (R Z5435 u32 32) u91 91) u96 96) u109 109),Z1496,Z1496⟩,⟨(R u121 (R u117 Z2544 117) 121),Z6068,(R u121 (R u117 Z2544 117) 121),(R u121 (R u117 Z2544 117) 121)⟩,⟨Z3373,(R (R Z7030 u64 64) u128 128),Z3373,Z3373⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3441,Z7080,(R u1 Z14 1)⟩,⟨Z791,Z4690,Z791,Z791⟩,⟨Z1569,(R (R Z5469 u91 91) u106 106),Z1569,Z1569⟩,⟨Z2639,Z6170,Z2639,Z2639⟩⟩,⟨⟨(R u65 Z202 65),Z3707,Z7302,(R u65 Z202 65)⟩,⟨Z1023,(R Z4858 u78 78),Z1023,Z1023⟩,⟨(R u68 Z1853 68),(R (R Z5597 u32 32) u96 96),(R u68 Z1853 68),(R u68 Z1853 68)⟩,⟨Z2753,Z6414,Z2753,Z2753⟩⟩,⟨⟨(R u65 Z415 65),Z3877,(R Z7574 u46 46),(R u65 Z415 65)⟩,⟨Z1165,Z5022,Z1165,Z1165⟩,⟨(R u104 Z2076 104),(R Z5683 u109 109),(R u104 Z2076 104),(R u104 Z2076 104)⟩,⟨(R u121 Z2931 121),(R (R Z6688 u64 64) u128 128),(R u121 Z2931 121),(R u121 Z2931 121)⟩⟩,⟨⟨Z639,(R (R Z4372 u32 32) u96 96),Z639,Z639⟩,⟨(R u90 Z1339 90),(R Z5221 u91 91),(R u90 Z1339 90),(R u90 Z1339 90)⟩,⟨(R Z2294 u106 106),(R Z5837 u109 109),(R Z2294 u106 106),(R Z2294 u106 106)⟩,⟨(R u57 (R u53 Z3116 53) 57),(R (R Z6855 u64 64) u128 128),(R u57 (R u53 Z3116 53) 57),(R u57 (R u53 Z3116 53) 57)⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3498,(R Z7133 u46 46),(R u65 Z33 65)⟩,⟨Z859,(R Z4744 u78 78),Z859,Z859⟩,⟨(R u65 Z1689 65),(R Z5503 u91 91),(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨Z2679,(R Z6220 u46 46),Z2679,Z2679⟩⟩,⟨⟨Z254,Z3741,(R Z7373 u46 46),Z254⟩,⟨Z1082,(R (R Z4882 u78 78) u109 109),Z1082,Z1082⟩,⟨(R u117 Z1909 117),(R (R (R Z5613 u32 32) u96 96) u106 106),(R u117 Z1909 117),(R u117 Z1909 117)⟩,⟨(R u117 Z2785 117),Z6460,(R u117 Z2785 117),(R u117 Z2785 117)⟩⟩,⟨⟨(R (R Z488 u78 78) u106 106),(R (R (R Z4000 u32 32) u78 78) u96 96),(R Z7648 u46 46),(R (R Z488 u78 78) u106 106)⟩,⟨Z1189,Z5041,Z1189,Z1189⟩,⟨Z2151,Z5724,Z2151,Z2151⟩,⟨(R u57 Z2947 57),Z6738,(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨Z669,(R (R Z4444 u32 32) u96 96),Z669,Z669⟩,⟨Z1404,(R (R Z5246 u32 32) u96 96),Z1404,Z1404⟩,⟨(R u47 Z2406 47),Z5872,(R u47 Z2406 47),(R u47 Z2406 47)⟩,⟨(R Z3206 u128 128),(R Z6913 u46 46),(R Z3206 u128 128),(R Z3206 u128 128)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z116 65) 68),Z3547,Z7179,(R u68 (R u65 Z116 65) 68)⟩,⟨Z940,(R Z4780 u78 78),Z940,Z940⟩,⟨Z1750,Z5526,Z1750,Z1750⟩,⟨Z2713,(R Z6280 u46 46),Z2713,Z2713⟩⟩,⟨⟨Z310,Z3795,(R Z7440 u46 46),Z310⟩,⟨Z1117,(R Z4955 u91 91),Z1117,Z1117⟩,⟨(R u104 Z1964 104),(R (R (R Z5629 u32 32) u96 96) u109 109),(R u104 Z1964 104),(R u104 Z1964 104)⟩,⟨(R u117 Z2833 117),Z6508,(R u117 Z2833 117),(R u117 Z2833 117)⟩⟩,⟨⟨(R u4 Z548 4),(R (R Z4138 u32 32) u96 96),(R Z7701 u46 46),(R u4 Z548 4)⟩,⟨(R Z1230 u96 96),(R (R Z5115 u32 32) u96 96),(R Z1230 u96 96),(R Z1230 u96 96)⟩,⟨Z2230,(R Z5771 u106 106),Z2230,Z2230⟩,⟨(R u57 Z3003 57),Z6774,(R u57 Z3003 57),(R u57 Z3003 57)⟩⟩,⟨⟨(R u47 Z718 47),(R Z4482 u109 109),(R u47 Z718 47),(R u47 Z718 47)⟩,⟨Z1470,Z5283,Z1470,Z1470⟩,⟨Z2454,Z6022,Z2454,Z2454⟩,⟨Z3331,Z6972,Z3331,Z3331⟩⟩⟩,⟨⟨⟨(R u68 Z163 68),Z3596,(R Z7244 u46 46),(R u68 Z163 68)⟩,⟨(R u4 Z984 4),(R (R (R (R Z4828 u32 32) u78 78) u96 96) u106 106),(R u4 Z984 4),(R u4 Z984 4)⟩,⟨Z1805,(R Z5563 u109 109),Z1805,Z1805⟩,⟨(R u53 Z2736 53),(R (R Z6346 u64 64) u128 128),(R u53 Z2736 53),(R u53 Z2736 53)⟩⟩,⟨⟨(R u4 Z351 4),Z3839,(R Z7484 u46 46),(R u4 Z351 4)⟩,⟨Z1135,(R (R Z4987 u32 32) u96 96),Z1135,Z1135⟩,⟨(R Z2029 u111 111),(R (R Z5645 u32 32) u96 96),(R Z2029 u111 111),(R Z2029 u111 111)⟩,⟨(R u104 Z2895 104),Z6594,(R u104 Z2895 104),(R u104 Z2895 104)⟩⟩,⟨⟨(R u68 Z587 68),(R Z4314 u91 91),(R (R (R Z7793 u46 46) u64 64) u128 128),(R u68 Z587 68)⟩,⟨(R u90 Z1317 90),Z5142,(R u90 Z1317 90),(R u90 Z1317 90)⟩,⟨Z2258,Z5798,Z2258,Z2258⟩,⟨(R Z3074 u64 64),Z6819,(R Z3074 u64 64),(R Z3074 u64 64)⟩⟩,⟨⟨Z745,Z4599,Z745,Z745⟩,⟨Z1500,(R (R (R Z5439 u32 32) u91 91) u96 96),Z1500,Z1500⟩,⟨Z2576,Z6094,Z2576,Z2576⟩,⟨Z3384,Z7042,Z3384,Z3384⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3451,Z7095,(R u1 Z18 1)⟩,⟨(R (R Z807 u78 78) u96 96),Z4708,(R (R Z807 u78 78) u96 96),(R (R Z807 u78 78) u96 96)⟩,⟨Z1573,(R (R Z5473 u91 91) u109 109),Z1573,Z1573⟩,⟨Z2649,Z6182,Z2649,Z2649⟩⟩,⟨⟨(R u65 Z212 65),Z3718,(R Z7316 u46 46),(R u65 Z212 65)⟩,⟨(R u117 Z1053 117),(R (R Z4865 u78 78) u106 106),(R u117 Z1053 117),(R u117 Z1053 117)⟩,⟨(R u68 Z1860 68),(R (R Z5601 u32 32) u96 96),(R u68 Z1860 68),(R u68 Z1860 68)⟩,⟨(R u53 Z2757 53),Z6424,(R u53 Z2757 53),(R u53 Z2757 53)⟩⟩,⟨⟨(R u65 Z424 65),Z3881,(R Z7593 u46 46),(R u65 Z424 65)⟩,⟨Z1172,Z5026,Z1172,Z1172⟩,⟨(R u104 Z2080 104),(R Z5708 u106 106),(R u104 Z2080 104),(R u104 Z2080 104)⟩,⟨(R u121 Z2935 121),(R (R (R Z6700 u46 46) u64 64) u128 128),(R u121 Z2935 121),(R u121 Z2935 121)⟩⟩,⟨⟨(R (R Z649 u78 78) u109 109),Z4398,(R (R Z649 u78 78) u109 109),(R (R Z649 u78 78) u109 109)⟩,⟨Z1346,Z5234,Z1346,Z1346⟩,⟨(R Z2320 u46 46),Z5843,(R Z2320 u46 46),(R Z2320 u46 46)⟩,⟨(R u121 (R u117 Z3142 117) 121),(R Z6874 u46 46),(R u121 (R u117 Z3142 117) 121),(R u121 (R u117 Z3142 117) 121)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z37 1) 4),Z3505,(R Z7141 u46 46),(R u4 (R u1 Z37 1) 4)⟩,⟨(R Z888 u26 26),(R Z4748 u78 78),(R Z888 u26 26),(R Z888 u26 26)⟩,⟨(R u65 Z1700 65),(R (R Z5509 u32 32) u96 96),(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨Z2693,Z6234,Z2693,Z2693⟩⟩,⟨⟨(R Z276 u78 78),Z3763,(R (R Z7397 u64 64) u128 128),(R Z276 u78 78)⟩,⟨Z1100,(R Z4891 u78 78),Z1100,Z1100⟩,⟨(R (R Z1946 u40 40) u46 46),(R (R (R Z5617 u32 32) u96 96) u109 109),(R (R Z1946 u40 40) u46 46),(R (R Z1946 u40 40) u46 46)⟩,⟨(R u117 Z2789 117),Z6474,(R u117 Z2789 117),(R u117 Z2789 117)⟩⟩,⟨⟨Z515,Z4068,(R (R Z7659 u64 64) u128 128),Z515⟩,⟨(R Z1203 u32 32),Z5048,(R Z1203 u32 32),(R Z1203 u32 32)⟩,⟨Z2189,(R Z5730 u109 109),Z2189,Z2189⟩,⟨(R u57 Z2952 57),(R Z6744 u46 46),(R u57 Z2952 57),(R u57 Z2952 57)⟩⟩,⟨⟨Z706,(R (R Z4452 u32 32) u96 96),Z706,Z706⟩,⟨(R (R Z1420 u26 26) u32 32),Z5259,(R (R Z1420 u26 26) u32 32),(R (R Z1420 u26 26) u32 32)⟩,⟨(R u47 Z2410 47),Z5966,(R u47 Z2410 47),(R u47 Z2410 47)⟩,⟨Z3211,(R Z6928 u46 46),Z3211,Z3211⟩⟩⟩,⟨⟨⟨(R u4 Z145 4),Z3575,Z7191,(R u4 Z145 4)⟩,⟨Z956,(R (R Z4804 u78 78) u91 91),Z956,Z956⟩,⟨(R Z1763 u106 106),Z5536,(R Z1763 u106 106),(R Z1763 u106 106)⟩,⟨Z2717,Z6298,Z2717,Z2717⟩⟩,⟨⟨Z327,Z3806,Z7451,Z327⟩,⟨Z1121,(R (R Z4966 u32 32) u96 96),Z1121,Z1121⟩,⟨Z1970,(R (R Z5633 u32 32) u96 96),Z1970,Z1970⟩,⟨(R u117 Z2843 117),(R (R Z6532 u64 64) u128 128),(R u117 Z2843 117),(R u117 Z2843 117)⟩⟩,⟨⟨(R u4 Z557 4),(R Z4158 u109 109),(R (R (R Z7729 u46 46) u64 64) u128 128),(R u4 Z557 4)⟩,⟨(R Z1234 u96 96),(R (R (R Z5119 u32 32) u96 96) u109 109),(R Z1234 u96 96),(R Z1234 u96 96)⟩,⟨(R Z2238 u111 111),(R Z5778 u106 106),(R Z2238 u111 111),(R Z2238 u111 111)⟩,⟨(R u57 Z3013 57),Z6781,(R u57 Z3013 57),(R u57 Z3013 57)⟩⟩,⟨⟨Z722,Z4543,Z722,Z722⟩,⟨Z1474,Z5310,Z1474,Z1474⟩,⟨Z2493,Z6036,Z2493,Z2493⟩,⟨Z3339,(R (R Z6991 u64 64) u128 128),Z3339,Z3339⟩⟩⟩,⟨⟨⟨(R u68 Z167 68),Z3635,(R Z7261 u46 46),(R u68 Z167 68)⟩,⟨(R u4 Z990 4),(R (R (R Z4832 u32 32) u78 78) u96 96),(R u4 Z990 4),(R u4 Z990 4)⟩,⟨Z1815,Z5583,Z1815,Z1815⟩,⟨(R u117 Z2740 117),Z6358,(R u117 Z2740 117),(R u117 Z2740 117)⟩⟩,⟨⟨(R u104 (R u68 Z367 68) 104),Z3858,(R Z7497 u46 46),(R u104 (R u68 Z367 68) 104)⟩,⟨Z1139,Z5001,Z1139,Z1139⟩,⟨(R u104 Z2060 104),(R (R Z5649 u32 32) u96 96),(R u104 Z2060 104),(R u104 Z2060 104)⟩,⟨(R Z2907 u128 128),(R Z6614 u46 46),(R Z2907 u128 128),(R Z2907 u128 128)⟩⟩,⟨⟨Z595,(R Z4326 u91 91),(R (R Z7817 u64 64) u128 128),Z595⟩,⟨(R u90 Z1325 90),Z5163,(R u90 Z1325 90),(R u90 Z1325 90)⟩,⟨Z2273,Z5809,Z2273,Z2273⟩,⟨Z3088,Z6824,Z3088,Z3088⟩⟩,⟨⟨(R Z754 u111 111),Z4608,(R Z754 u111 111),(R Z754 u111 111)⟩,⟨Z1520,(R Z5445 u91 91),Z1520,Z1520⟩,⟨Z2598,(R (R Z6100 u64 64) u128 128),Z2598,Z2598⟩,⟨Z3390,Z7058,Z3390,Z3390⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3470,Z7108,(R u65 Z23 65)⟩,⟨Z811,(R Z4733 u78 78),Z811,Z811⟩,⟨Z1599,(R Z5479 u91 91),Z1599,Z1599⟩,⟨Z2663,Z6190,Z2663,Z2663⟩⟩,⟨⟨(R u65 Z219 65),Z3727,(R Z7339 u46 46),(R u65 Z219 65)⟩,⟨(R u117 Z1062 117),(R Z4871 u78 78),(R u117 Z1062 117),(R u117 Z1062 117)⟩,⟨Z1871,(R (R Z5605 u32 32) u96 96),Z1871,Z1871⟩,⟨(R u53 Z2761 53),Z6442,(R u53 Z2761 53),(R u53 Z2761 53)⟩⟩,⟨⟨(R u65 Z431 65),Z3885,(R Z7601 u46 46),(R u65 Z431 65)⟩,⟨Z1176,(R Z5031 u109 109),Z1176,Z1176⟩,⟨(R u57 Z2086 57),(R Z5716 u106 106),(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨(R u121 Z2939 121),Z6718,(R u121 Z2939 121),(R u121 Z2939 121)⟩⟩,⟨⟨Z654,(R (R Z4426 u32 32) u96 96),Z654,Z654⟩,⟨Z1353,(R (R Z5238 u32 32) u96 96),Z1353,Z1353⟩,⟨(R (R (R Z2397 u78 78) u106 106) u109 109),Z5856,(R (R (R Z2397 u78 78) u106 106) u109 109),(R (R (R Z2397 u78 78) u106 106) u109 109)⟩,⟨(R Z3180 u64 64),Z6889,(R Z3180 u64 64),(R Z3180 u64 64)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z63 65) 68),Z3531,(R (R Z7151 u64 64) u128 128),(R u68 (R u65 Z63 65) 68)⟩,⟨(R u90 Z901 90),(R Z4757 u78 78),(R u90 Z901 90),(R u90 Z901 90)⟩,⟨Z1717,(R (R (R Z5513 u32 32) u96 96) u109 109),Z1717,Z1717⟩,⟨Z2700,Z6246,Z2700,Z2700⟩⟩,⟨⟨Z281,Z3780,(R (R Z7422 u64 64) u128 128),Z281⟩,⟨Z1105,(R Z4902 u78 78),Z1105,Z1105⟩,⟨(R u104 Z1951 104),(R (R Z5621 u32 32) u96 96),(R u104 Z1951 104),(R u104 Z1951 104)⟩,⟨(R u53 Z2809 53),(R (R Z6489 u64 64) u128 128),(R u53 Z2809 53),(R u53 Z2809 53)⟩⟩,⟨⟨Z526,(R (R Z4072 u32 32) u96 96),Z7671,Z526⟩,⟨Z1209,(R (R Z5060 u32 32) u96 96),Z1209,Z1209⟩,⟨Z2198,Z5737,Z2198,Z2198⟩,⟨(R u121 (R u90 Z2976 90) 121),Z6751,(R u121 (R u90 Z2976 90) 121),(R u121 (R u90 Z2976 90) 121)⟩⟩,⟨⟨Z710,(R (R Z4459 u32 32) u96 96),Z710,Z710⟩,⟨Z1447,Z5267,Z1447,Z1447⟩,⟨(R u47 Z2414 47),Z5982,(R u47 Z2414 47),(R u47 Z2414 47)⟩,⟨(R Z3259 u128 128),Z6941,(R Z3259 u128 128),(R Z3259 u128 128)⟩⟩⟩,⟨⟨⟨(R u4 Z153 4),Z3583,Z7200,(R u4 Z153 4)⟩,⟨(R Z968 u91 91),(R Z4815 u78 78),(R Z968 u91 91),(R Z968 u91 91)⟩,⟨Z1787,(R Z5551 u109 109),Z1787,Z1787⟩,⟨(R u53 Z2724 53),Z6314,(R u53 Z2724 53),(R u53 Z2724 53)⟩⟩,⟨⟨Z332,Z3826,Z7459,Z332⟩,⟨Z1125,(R (R Z4979 u32 32) u96 96),Z1125,Z1125⟩,⟨(R u47 Z1995 47),(R (R Z5637 u32 32) u96 96),(R u47 Z1995 47),(R u47 Z1995 47)⟩,⟨(R u117 Z2847 117),(R Z6554 u46 46),(R u117 Z2847 117),(R u117 Z2847 117)⟩⟩,⟨⟨(R u4 Z564 4),Z4198,(R (R Z7753 u64 64) u128 128),(R u4 Z564 4)⟩,⟨(R Z1256 u26 26),(R (R Z5123 u32 32) u96 96),(R Z1256 u26 26),(R Z1256 u26 26)⟩,⟨Z2242,(R Z5786 u106 106),Z2242,Z2242⟩,⟨(R u121 Z3027 121),(R Z6789 u46 46),(R u121 Z3027 121),(R u121 Z3027 121)⟩⟩,⟨⟨Z732,(R Z4566 u106 106),Z732,Z732⟩,⟨Z1481,(R (R (R Z5431 u32 32) u91 91) u96 96),Z1481,Z1481⟩,⟨(R u57 (R u53 Z2512 53) 57),Z6052,(R u57 (R u53 Z2512 53) 57),(R u57 (R u53 Z2512 53) 57)⟩,⟨Z3353,(R (R Z7008 u64 64) u128 128),Z3353,Z3353⟩⟩⟩,⟨⟨⟨(R u68 Z171 68),Z3645,(R (R Z7277 u64 64) u128 128),(R u68 Z171 68)⟩,⟨(R u68 Z1006 68),(R (R (R Z4836 u32 32) u78 78) u96 96),(R u68 Z1006 68),(R u68 Z1006 68)⟩,⟨(R u4 Z1822 4),(R (R Z5589 u32 32) u96 96),(R u4 Z1822 4),(R u4 Z1822 4)⟩,⟨(R u117 Z2744 117),(R Z6386 u46 46),(R u117 Z2744 117),(R u117 Z2744 117)⟩⟩,⟨⟨(R u68 Z377 68),Z3862,(R Z7518 u46 46),(R u68 Z377 68)⟩,⟨Z1154,Z5007,Z1154,Z1154⟩,⟨(R u104 Z2065 104),(R Z5655 u109 109),(R u104 Z2065 104),(R u104 Z2065 104)⟩,⟨(R u57 Z2920 57),(R Z6638 u46 46),(R u57 Z2920 57),(R u57 Z2920 57)⟩⟩,⟨⟨Z606,(R (R Z4338 u91 91) u109 109),(R (R (R Z7845 u46 46) u64 64) u128 128),Z606⟩,⟨(R u90 Z1330 90),Z5179,(R u90 Z1330 90),(R u90 Z1330 90)⟩,⟨Z2278,(R Z5821 u109 109),Z2278,Z2278⟩,⟨(R Z3099 u128 128),(R (R Z6838 u64 64) u128 128),(R Z3099 u128 128),(R Z3099 u128 128)⟩⟩,⟨⟨Z758,(R Z4638 u109 109),Z758,Z758⟩,⟨(R u90 Z1544 90),(R Z5453 u91 91),(R u90 Z1544 90),(R u90 Z1544 90)⟩,⟨Z2608,Z6122,Z2608,Z2608⟩,⟨Z3417,(R Z7064 u46 46),Z3417,Z3417⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z11 1),Z3427,Z7073,(R u1 Z11 1)⟩,⟨(R Z782 u32 32),Z4676,(R Z782 u32 32),(R Z782 u32 32)⟩,⟨Z1566,(R Z5462 u91 91),Z1566,Z1566⟩,⟨Z2623,(R Z6156 u46 46),Z2623,Z2623⟩⟩,⟨⟨(R u1 Z176 1),Z3674,Z7297,(R u1 Z176 1)⟩,⟨(R u68 Z1015 68),(R Z4854 u78 78),(R u68 Z1015 68),(R u68 Z1015 68)⟩,⟨(R u4 Z1838 4),(R (R Z5594 u32 32) u96 96),(R u4 Z1838 4),(R u4 Z1838 4)⟩,⟨(R u117 Z2750 117),Z6406,(R u117 Z2750 117),(R u117 Z2750 117)⟩⟩,⟨⟨(R u1 Z392 1),Z3874,(R (R Z7560 u64 64) u128 128),(R u1 Z392 1)⟩,⟨Z1161,(R (R Z5013 u106 106) u109 109),Z1161,Z1161⟩,⟨(R u104 Z2071 104),Z5675,(R u104 Z2071 104),(R u104 Z2071 104)⟩,⟨(R u57 Z2928 57),Z6682,(R u57 Z2928 57),(R u57 Z2928 57)⟩⟩,⟨⟨Z621,(R Z4366 u91 91),Z621,Z621⟩,⟨(R u90 Z1336 90),(R Z5217 u91 91),(R u90 Z1336 90),(R u90 Z1336 90)⟩,⟨(R Z2291 u106 106),(R Z5834 u109 109),(R Z2291 u106 106),(R Z2291 u106 106)⟩,⟨(R Z3104 u128 128),Z6848,(R Z3104 u128 128),(R Z3104 u128 128)⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3491,(R Z7124 u46 46),(R u65 Z30 65)⟩,⟨(R u65 Z849 65),(R (R Z4741 u78 78) u106 106),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R (R Z1604 u91 91) u96 96),(R Z5491 u91 91),(R (R Z1604 u91 91) u96 96),(R (R Z1604 u91 91) u96 96)⟩,⟨Z2671,Z6213,Z2671,Z2671⟩⟩,⟨⟨Z249,Z3737,(R (R Z7361 u64 64) u128 128),Z249⟩,⟨Z1070,(R (R Z4877 u78 78) u109 109),Z1070,Z1070⟩,⟨(R u117 Z1900 117),(R (R (R Z5610 u32 32) u96 96) u106 106),(R u117 Z1900 117),(R u117 Z1900 117)⟩,⟨(R u117 Z2782 117),Z6450,(R u117 Z2782 117),(R u117 Z2782 117)⟩⟩,⟨⟨Z462,(R (R (R Z3997 u32 32) u78 78) u96 96),(R (R Z7632 u64 64) u128 128),Z462⟩,⟨Z1181,Z5036,Z1181,Z1181⟩,⟨(R (R Z2131 u106 106) u109 109),Z5721,(R (R Z2131 u106 106) u109 109),(R (R Z2131 u106 106) u109 109)⟩,⟨(R u121 Z2944 121),Z6732,(R u121 Z2944 121),(R u121 Z2944 121)⟩⟩,⟨⟨Z663,(R (R (R Z4438 u32 32) u96 96) u109 109),Z663,Z663⟩,⟨Z1367,(R (R Z5243 u32 32) u96 96),Z1367,Z1367⟩,⟨(R u47 Z2403 47),Z5866,(R u47 Z2403 47),(R u47 Z2403 47)⟩,⟨Z3203,Z6907,Z3203,Z3203⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z91 1) 4),Z3543,(R (R (R Z7169 u46 46) u64 64) u128 128),(R u4 (R u1 Z91 1) 4)⟩,⟨Z924,(R Z4775 u78 78),Z924,Z924⟩,⟨Z1734,(R (R Z5518 u32 32) u96 96),Z1734,Z1734⟩,⟨Z2707,Z6266,Z2707,Z2707⟩⟩,⟨⟨Z304,Z3789,(R Z7430 u46 46),Z304⟩,⟨Z1114,Z4932,Z1114,Z1114⟩,⟨(R u104 Z1961 104),(R (R (R Z5626 u32 32) u96 96) u109 109),(R u104 Z1961 104),(R u104 Z1961 104)⟩,⟨(R u53 Z2820 53),Z6498,(R u53 Z2820 53),(R u53 Z2820 53)⟩⟩,⟨⟨(R Z544 u91 91),Z4120,(R (R Z7687 u64 64) u128 128),(R Z544 u91 91)⟩,⟨Z1221,(R Z5093 u91 91),Z1221,Z1221⟩,⟨Z2223,(R (R Z5765 u106 106) u109 109),Z2223,Z2223⟩,⟨(R u57 Z3000 57),Z6769,(R u57 Z3000 57),(R u57 Z3000 57)⟩⟩,⟨⟨(R u47 Z715 47),(R (R Z4468 u32 32) u96 96),(R u47 Z715 47),(R u47 Z715 47)⟩,⟨Z1459,Z5280,Z1459,Z1459⟩,⟨(R u47 Z2419 47),(R Z6013 u46 46),(R u47 Z2419 47),(R u47 Z2419 47)⟩,⟨Z3321,Z6961,Z3321,Z3321⟩⟩⟩,⟨⟨⟨(R u68 Z160 68),Z3593,(R Z7234 u46 46),(R u68 Z160 68)⟩,⟨(R u4 Z978 4),(R Z4825 u78 78),(R u4 Z978 4),(R u4 Z978 4)⟩,⟨Z1799,(R Z5559 u109 109),Z1799,Z1799⟩,⟨(R u53 Z2731 53),(R Z6334 u46 46),(R u53 Z2731 53),(R u53 Z2731 53)⟩⟩,⟨⟨(R u4 Z340 4),Z3833,Z7472,(R u4 Z340 4)⟩,⟨Z1130,(R (R Z4984 u32 32) u96 96),Z1130,Z1130⟩,⟨(R u104 Z2013 104),(R (R Z5642 u32 32) u96 96),(R u104 Z2013 104),(R u104 Z2013 104)⟩,⟨(R Z2881 u64 64),(R Z6585 u46 46),(R Z2881 u64 64),(R Z2881 u64 64)⟩⟩,⟨⟨(R u68 Z581 68),Z4240,(R (R Z7781 u64 64) u128 128),(R u68 Z581 68)⟩,⟨(R u121 Z1280 121),Z5135,(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨Z2253,(R Z5793 u109 109),Z2253,Z2253⟩,⟨Z3052,Z6806,Z3052,Z3052⟩⟩,⟨⟨Z739,(R Z4586 u106 106),Z739,Z739⟩,⟨Z1497,(R (R (R Z5436 u32 32) u91 91) u96 96),Z1497,Z1497⟩,⟨(R u121 (R u117 Z2550 117) 121),Z6076,(R u121 (R u117 Z2550 117) 121),(R u121 (R u117 Z2550 117) 121)⟩,⟨Z3375,(R (R (R Z7033 u46 46) u64 64) u128 128),Z3375,Z3375⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3443,(R (R Z7081 u64 64) u128 128),(R u1 Z15 1)⟩,⟨Z793,Z4692,Z793,Z793⟩,⟨Z1570,(R (R Z5470 u91 91) u106 106),Z1570,Z1570⟩,⟨Z2645,Z6172,Z2645,Z2645⟩⟩,⟨⟨(R u65 Z206 65),Z3710,(R Z7303 u46 46),(R u65 Z206 65)⟩,⟨(R u53 Z1027 53),(R (R Z4859 u78 78) u106 106),(R u53 Z1027 53),(R u53 Z1027 53)⟩,⟨(R u68 Z1854 68),(R (R (R Z5598 u32 32) u96 96) u106 106),(R u68 Z1854 68),(R u68 Z1854 68)⟩,⟨(R u53 Z2754 53),Z6416,(R u53 Z2754 53),(R u53 Z2754 53)⟩⟩,⟨⟨(R u65 Z418 65),Z3878,(R (R Z7577 u64 64) u128 128),(R u65 Z418 65)⟩,⟨Z1166,Z5023,Z1166,Z1166⟩,⟨(R u104 Z2077 104),Z5692,(R u104 Z2077 104),(R u104 Z2077 104)⟩,⟨(R u121 Z2932 121),(R Z6694 u46 46),(R u121 Z2932 121),(R u121 Z2932 121)⟩⟩,⟨⟨(R Z646 u78 78),Z4374,(R Z646 u78 78),(R Z646 u78 78)⟩,⟨(R u90 Z1340 90),(R (R Z5222 u32 32) u96 96),(R u90 Z1340 90),(R u90 Z1340 90)⟩,⟨(R u47 Z2306 47),Z5838,(R u47 Z2306 47),(R u47 Z2306 47)⟩,⟨(R u57 (R u53 Z3122 53) 57),(R Z6859 u46 46),(R u57 (R u53 Z3122 53) 57),(R u57 (R u53 Z3122 53) 57)⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3500,Z7135,(R u65 Z34 65)⟩,⟨Z864,(R Z4745 u78 78),Z864,Z864⟩,⟨(R u65 Z1692 65),(R Z5505 u91 91),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨Z2680,Z6226,Z2680,Z2680⟩⟩,⟨⟨Z264,Z3756,(R Z7388 u46 46),Z264⟩,⟨Z1088,(R Z4888 u78 78),Z1088,Z1088⟩,⟨(R u117 Z1913 117),(R (R (R Z5614 u32 32) u96 96) u106 106),(R u117 Z1913 117),(R u117 Z1913 117)⟩,⟨(R u117 Z2786 117),Z6462,(R u117 Z2786 117),(R u117 Z2786 117)⟩⟩,⟨⟨Z493,(R Z4016 u78 78),(R (R Z7651 u64 64) u128 128),Z493⟩,⟨Z1192,Z5042,Z1192,Z1192⟩,⟨(R Z2157 u46 46),(R Z5725 u109 109),(R Z2157 u46 46),(R Z2157 u46 46)⟩,⟨(R u57 Z2948 57),Z6739,(R u57 Z2948 57),(R u57 Z2948 57)⟩⟩,⟨⟨(R Z677 u46 46),(R (R Z4446 u32 32) u96 96),(R Z677 u46 46),(R Z677 u46 46)⟩,⟨(R (R Z1415 u26 26) u32 32),Z5256,(R (R Z1415 u26 26) u32 32),(R (R Z1415 u26 26) u32 32)⟩,⟨(R u47 Z2407 47),Z5954,(R u47 Z2407 47),(R u47 Z2407 47)⟩,⟨(R Z3207 u128 128),(R (R Z6916 u64 64) u128 128),(R Z3207 u128 128),(R Z3207 u128 128)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z117 65) 68),Z3548,(R Z7184 u46 46),(R u68 (R u65 Z117 65) 68)⟩,⟨Z941,(R Z4782 u78 78),Z941,Z941⟩,⟨(R Z1760 u106 106),Z5530,(R Z1760 u106 106),(R Z1760 u106 106)⟩,⟨Z2714,(R (R Z6290 u64 64) u128 128),Z2714,Z2714⟩⟩,⟨⟨Z315,Z3801,(R (R Z7443 u64 64) u128 128),Z315⟩,⟨Z1118,(R Z4957 u91 91),Z1118,Z1118⟩,⟨(R u104 Z1965 104),(R (R (R Z5630 u32 32) u96 96) u109 109),(R u104 Z1965 104),(R u104 Z1965 104)⟩,⟨(R u117 Z2834 117),(R Z6520 u46 46),(R u117 Z2834 117),(R u117 Z2834 117)⟩⟩,⟨⟨(R u4 Z551 4),(R (R Z4140 u32 32) u96 96),(R (R Z7704 u64 64) u128 128),(R u4 Z551 4)⟩,⟨Z1231,(R (R Z5116 u32 32) u96 96),Z1231,Z1231⟩,⟨Z2235,(R Z5773 u106 106),Z2235,Z2235⟩,⟨(R u57 Z3010 57),(R Z6775 u46 46),(R u57 Z3010 57),(R u57 Z3010 57)⟩⟩,⟨⟨Z719,Z4486,Z719,Z719⟩,⟨Z1471,(R Z5291 u109 109),Z1471,Z1471⟩,⟨(R u47 Z2461 47),(R (R Z6026 u64 64) u128 128),(R u47 Z2461 47),(R u47 Z2461 47)⟩,⟨Z3333,(R Z6978 u46 46),Z3333,Z3333⟩⟩⟩,⟨⟨⟨(R u68 Z164 68),Z3613,(R (R Z7247 u64 64) u128 128),(R u68 Z164 68)⟩,⟨(R u4 Z986 4),(R (R (R Z4829 u32 32) u78 78) u96 96),(R u4 Z986 4),(R u4 Z986 4)⟩,⟨Z1808,(R Z5564 u109 109),Z1808,Z1808⟩,⟨(R u117 Z2737 117),(R (R Z6348 u64 64) u128 128),(R u117 Z2737 117),(R u117 Z2737 117)⟩⟩,⟨⟨(R u68 Z361 68),Z3840,(R (R (R Z7485 u46 46) u64 64) u128 128),(R u68 Z361 68)⟩,⟨Z1136,(R (R Z4988 u32 32) u96 96),Z1136,Z1136⟩,⟨(R u104 Z2057 104),(R (R Z5646 u32 32) u96 96),(R u104 Z2057 104),(R u104 Z2057 104)⟩,⟨(R u104 Z2897 104),(R (R Z6597 u64 64) u128 128),(R u104 Z2897 104),(R u104 Z2897 104)⟩⟩,⟨⟨(R u68 Z589 68),(R (R (R Z4318 u32 32) u91 91) u96 96),(R (R Z7796 u64 64) u128 128),(R u68 Z589 68)⟩,⟨(R u90 Z1319 90),Z5146,(R u90 Z1319 90),(R u90 Z1319 90)⟩,⟨Z2259,Z5799,Z2259,Z2259⟩,⟨(R Z3075 u64 64),Z6820,(R Z3075 u64 64),(R Z3075 u64 64)⟩⟩,⟨⟨Z748,Z4600,Z748,Z748⟩,⟨Z1508,(R (R (R Z5440 u32 32) u91 91) u96 96),Z1508,Z1508⟩,⟨Z2581,(R (R Z6097 u64 64) u128 128),Z2581,Z2581⟩,⟨Z3385,(R (R Z7052 u64 64) u128 128),Z3385,Z3385⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3454,(R Z7103 u46 46),(R u65 Z20 65)⟩,⟨(R (R Z808 u78 78) u96 96),Z4726,(R (R Z808 u78 78) u96 96),(R (R Z808 u78 78) u96 96)⟩,⟨Z1593,(R Z5476 u91 91),Z1593,Z1593⟩,⟨Z2659,Z6184,Z2659,Z2659⟩⟩,⟨⟨(R u65 Z213 65),Z3719,(R (R Z7319 u64 64) u128 128),(R u65 Z213 65)⟩,⟨(R u117 Z1056 117),(R (R Z4867 u78 78) u106 106),(R u117 Z1056 117),(R u117 Z1056 117)⟩,⟨(R u104 (R u68 Z1862 68) 104),(R (R Z5602 u32 32) u96 96),(R u104 (R u68 Z1862 68) 104),(R u104 (R u68 Z1862 68) 104)⟩,⟨(R u53 Z2758 53),Z6430,(R u53 Z2758 53),(R u53 Z2758 53)⟩⟩,⟨⟨(R u65 Z427 65),Z3882,(R (R Z7596 u64 64) u128 128),(R u65 Z427 65)⟩,⟨Z1173,Z5028,Z1173,Z1173⟩,⟨(R u104 Z2081 104),(R (R Z5709 u106 106) u109 109),(R u104 Z2081 104),(R u104 Z2081 104)⟩,⟨(R u121 Z2936 121),(R (R Z6710 u64 64) u128 128),(R u121 Z2936 121),(R u121 Z2936 121)⟩⟩,⟨⟨(R (R Z650 u78 78) u109 109),Z4406,(R (R Z650 u78 78) u109 109),(R (R Z650 u78 78) u109 109)⟩,⟨Z1347,(R (R Z5235 u32 32) u96 96),Z1347,Z1347⟩,⟨Z2388,Z5844,Z2388,Z2388⟩,⟨(R u121 (R u117 Z3149 117) 121),(R (R Z6877 u64 64) u128 128),(R u121 (R u117 Z3149 117) 121),(R u121 (R u117 Z3149 117) 121)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z38 1) 4),Z3506,Z7143,(R u4 (R u1 Z38 1) 4)⟩,⟨(R Z890 u26 26),(R Z4749 u78 78),(R Z890 u26 26),(R Z890 u26 26)⟩,⟨(R u65 Z1703 65),(R (R Z5510 u32 32) u96 96),(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨Z2694,Z6236,Z2694,Z2694⟩⟩,⟨⟨Z277,Z3775,Z7402,Z277⟩,⟨Z1101,(R Z4894 u78 78),Z1101,Z1101⟩,⟨(R (R Z1948 u40 40) u46 46),(R (R Z5618 u32 32) u96 96),(R (R Z1948 u40 40) u46 46),(R (R Z1948 u40 40) u46 46)⟩,⟨Z2806,(R Z6478 u46 46),Z2806,Z2806⟩⟩,⟨⟨Z517,(R (R Z4069 u32 32) u96 96),Z7660,Z517⟩,⟨Z1205,Z5050,Z1205,Z1205⟩,⟨Z2191,(R Z5731 u109 109),Z2191,Z2191⟩,⟨(R u57 Z2954 57),Z6746,(R u57 Z2954 57),(R u57 Z2954 57)⟩⟩,⟨⟨Z707,(R (R Z4454 u32 32) u96 96),Z707,Z707⟩,⟨(R u90 Z1435 90),Z5261,(R u90 Z1435 90),(R u90 Z1435 90)⟩,⟨(R u47 Z2411 47),Z5970,(R u47 Z2411 47),(R u47 Z2411 47)⟩,⟨(R Z3233 u64 64),(R (R Z6931 u64 64) u128 128),(R Z3233 u64 64),(R Z3233 u64 64)⟩⟩⟩,⟨⟨⟨(R u4 Z146 4),Z3577,Z7193,(R u4 Z146 4)⟩,⟨(R Z964 u91 91),(R (R (R Z4805 u78 78) u91 91) u109 109),(R Z964 u91 91),(R Z964 u91 91)⟩,⟨(R Z1764 u106 106),Z5539,(R Z1764 u106 106),(R Z1764 u106 106)⟩,⟨Z2718,Z6302,Z2718,Z2718⟩⟩,⟨⟨Z328,Z3808,(R (R Z7452 u64 64) u128 128),Z328⟩,⟨Z1122,(R Z4971 u109 109),Z1122,Z1122⟩,⟨Z1975,(R (R Z5634 u32 32) u96 96),Z1975,Z1975⟩,⟨(R u117 Z2844 117),Z6534,(R u117 Z2844 117),(R u117 Z2844 117)⟩⟩,⟨⟨(R u4 Z560 4),Z4166,(R Z7737 u46 46),(R u4 Z560 4)⟩,⟨Z1235,(R (R Z5120 u32 32) u96 96),Z1235,Z1235⟩,⟨Z2239,(R Z5780 u106 106),Z2239,Z2239⟩,⟨(R u57 Z3014 57),Z6783,(R u57 Z3014 57),(R u57 Z3014 57)⟩⟩,⟨⟨(R u47 Z723 47),Z4546,(R u47 Z723 47),(R u47 Z723 47)⟩,⟨Z1475,Z5312,Z1475,Z1475⟩,⟨(R u104 Z2495 104),Z6040,(R u104 Z2495 104),(R u104 Z2495 104)⟩,⟨Z3341,(R Z6997 u46 46),Z3341,Z3341⟩⟩⟩,⟨⟨⟨(R u68 Z168 68),Z3637,(R (R Z7264 u64 64) u128 128),(R u68 Z168 68)⟩,⟨(R u68 Z999 68),(R (R (R Z4833 u32 32) u78 78) u96 96),(R u68 Z999 68),(R u68 Z999 68)⟩,⟨Z1816,Z5586,Z1816,Z1816⟩,⟨(R u117 Z2741 117),Z6362,(R u117 Z2741 117),(R u117 Z2741 117)⟩⟩,⟨⟨(R u68 Z371 68),Z3859,Z7503,(R u68 Z371 68)⟩,⟨Z1146,Z5003,Z1146,Z1146⟩,⟨(R u104 Z2061 104),(R (R Z5650 u32 32) u96 96),(R u104 Z2061 104),(R u104 Z2061 104)⟩,⟨(R u57 Z2914 57),(R (R Z6626 u64 64) u128 128),(R u57 Z2914 57),(R u57 Z2914 57)⟩⟩,⟨⟨Z599,(R (R Z4330 u91 91) u106 106),(R (R Z7826 u64 64) u128 128),Z599⟩,⟨(R u90 Z1326 90),(R Z5166 u109 109),(R u90 Z1326 90),(R u90 Z1326 90)⟩,⟨Z2274,Z5813,Z2274,Z2274⟩,⟨Z3092,(R Z6825 u46 46),Z3092,Z3092⟩⟩,⟨⟨(R Z755 u111 111),Z4612,(R Z755 u111 111),(R Z755 u111 111)⟩,⟨(R u90 Z1531 90),(R (R Z5446 u91 91) u109 109),(R u90 Z1531 90),(R u90 Z1531 90)⟩,⟨Z2602,Z6106,Z2602,Z2602⟩,⟨Z3412,Z7059,Z3412,Z3412⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3471,Z7109,(R u65 Z24 65)⟩,⟨(R u1 Z814 1),(R (R Z4736 u78 78) u91 91),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R (R Z1600 u91 91) u96 96),(R (R Z5483 u91 91) u109 109),(R (R Z1600 u91 91) u96 96),(R (R Z1600 u91 91) u96 96)⟩,⟨Z2665,Z6194,Z2665,Z2665⟩⟩,⟨⟨Z225,Z3729,(R (R Z7342 u64 64) u128 128),Z225⟩,⟨(R u117 Z1064 117),(R Z4873 u78 78),(R u117 Z1064 117),(R u117 Z1064 117)⟩,⟨(R u53 Z1874 53),(R (R Z5606 u32 32) u96 96),(R u53 Z1874 53),(R u53 Z1874 53)⟩,⟨(R u53 Z2762 53),(R (R Z6445 u64 64) u128 128),(R u53 Z2762 53),(R u53 Z2762 53)⟩⟩,⟨⟨Z436,Z3886,(R (R Z7604 u64 64) u128 128),Z436⟩,⟨Z1177,(R Z5032 u109 109),Z1177,Z1177⟩,⟨(R u57 Z2089 57),(R Z5717 u109 109),(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨(R u121 Z2940 121),Z6719,(R u121 Z2940 121),(R u121 Z2940 121)⟩⟩,⟨⟨Z655,(R (R (R Z4430 u32 32) u96 96) u106 106),Z655,Z655⟩,⟨Z1355,(R (R (R Z5239 u32 32) u96 96) u109 109),Z1355,Z1355⟩,⟨(R (R Z2398 u78 78) u109 109),Z5859,(R (R Z2398 u78 78) u109 109),(R (R Z2398 u78 78) u109 109)⟩,⟨(R (R Z3181 u46 46) u64 64),(R Z6897 u46 46),(R (R Z3181 u46 46) u64 64),(R (R Z3181 u46 46) u64 64)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z64 65) 68),Z3536,(R (R Z7157 u64 64) u128 128),(R u68 (R u65 Z64 65) 68)⟩,⟨(R u90 Z905 90),(R (R Z4758 u78 78) u106 106),(R u90 Z905 90),(R u90 Z905 90)⟩,⟨Z1723,(R (R Z5514 u32 32) u96 96),Z1723,Z1723⟩,⟨Z2701,Z6250,Z2701,Z2701⟩⟩,⟨⟨Z291,Z3782,Z7424,Z291⟩,⟨Z1107,(R (R Z4908 u32 32) u96 96),Z1107,Z1107⟩,⟨(R u104 Z1952 104),(R (R Z5622 u32 32) u96 96),(R u104 Z1952 104),(R u104 Z1952 104)⟩,⟨(R u53 Z2810 53),(R (R Z6490 u64 64) u128 128),(R u53 Z2810 53),(R u53 Z2810 53)⟩⟩,⟨⟨Z532,Z4088,(R (R Z7672 u64 64) u128 128),Z532⟩,⟨Z1211,Z5064,Z1211,Z1211⟩,⟨(R u47 Z2207 47),(R (R Z5753 u106 106) u109 109),(R u47 Z2207 47),(R u47 Z2207 47)⟩,⟨(R u121 Z2977 121),(R Z6760 u46 46),(R u121 Z2977 121),(R u121 Z2977 121)⟩⟩,⟨⟨Z711,(R (R Z4460 u32 32) u96 96),Z711,Z711⟩,⟨Z1448,(R Z5268 u106 106),Z1448,Z1448⟩,⟨(R u47 Z2415 47),Z5986,(R u47 Z2415 47),(R u47 Z2415 47)⟩,⟨(R (R Z3260 u111 111) u128 128),(R Z6942 u46 46),(R (R Z3260 u111 111) u128 128),(R (R Z3260 u111 111) u128 128)⟩⟩⟩,⟨⟨⟨(R u4 Z154 4),Z3585,(R (R Z7201 u64 64) u128 128),(R u4 Z154 4)⟩,⟨(R Z969 u91 91),(R Z4817 u78 78),(R Z969 u91 91),(R Z969 u91 91)⟩,⟨Z1788,Z5552,Z1788,Z1788⟩,⟨(R u53 Z2725 53),Z6316,(R u53 Z2725 53),(R u53 Z2725 53)⟩⟩,⟨⟨Z333,Z3827,(R (R Z7460 u64 64) u128 128),Z333⟩,⟨Z1126,(R (R Z4980 u32 32) u96 96),Z1126,Z1126⟩,⟨(R u104 Z2004 104),(R (R Z5638 u32 32) u96 96),(R u104 Z2004 104),(R u104 Z2004 104)⟩,⟨(R u117 Z2848 117),(R Z6556 u46 46),(R u117 Z2848 117),(R u117 Z2848 117)⟩⟩,⟨⟨(R u4 Z566 4),(R (R Z4202 u32 32) u96 96),(R (R Z7762 u64 64) u128 128),(R u4 Z566 4)⟩,⟨(R u121 (R u90 Z1268 90) 121),(R (R Z5124 u32 32) u96 96),(R u121 (R u90 Z1268 90) 121),(R u121 (R u90 Z1268 90) 121)⟩,⟨Z2243,(R Z5787 u106 106),Z2243,Z2243⟩,⟨(R u121 Z3028 121),Z6791,(R u121 Z3028 121),(R u121 Z3028 121)⟩⟩,⟨⟨Z733,(R Z4567 u106 106),Z733,Z733⟩,⟨Z1484,(R (R (R Z5432 u32 32) u91 91) u96 96),Z1484,Z1484⟩,⟨(R u57 (R u53 Z2518 53) 57),Z6054,(R u57 (R u53 Z2518 53) 57),(R u57 (R u53 Z2518 53) 57)⟩,⟨Z3355,(R (R Z7015 u64 64) u128 128),Z3355,Z3355⟩⟩⟩,⟨⟨⟨(R u68 Z172 68),Z3647,(R Z7288 u46 46),(R u68 Z172 68)⟩,⟨(R u68 Z1008 68),(R (R (R Z4837 u32 32) u78 78) u96 96),(R u68 Z1008 68),(R u68 Z1008 68)⟩,⟨(R u4 Z1827 4),(R (R (R Z5590 u32 32) u96 96) u109 109),(R u4 Z1827 4),(R u4 Z1827 4)⟩,⟨(R u117 Z2745 117),(R Z6388 u46 46),(R u117 Z2745 117),(R u117 Z2745 117)⟩⟩,⟨⟨(R u104 (R u68 Z378 68) 104),Z3863,(R Z7527 u46 46),(R u104 (R u68 Z378 68) 104)⟩,⟨Z1155,Z5008,Z1155,Z1155⟩,⟨(R u104 Z2066 104),Z5661,(R u104 Z2066 104),(R u104 Z2066 104)⟩,⟨(R u57 Z2922 57),(R (R Z6650 u64 64) u128 128),(R u57 Z2922 57),(R u57 Z2922 57)⟩⟩,⟨⟨Z608,(R Z4346 u91 91),(R (R Z7848 u64 64) u128 128),Z608⟩,⟨(R u90 Z1331 90),(R (R (R Z5209 u32 32) u91 91) u96 96),(R u90 Z1331 90),(R u90 Z1331 90)⟩,⟨Z2285,(R Z5822 u109 109),Z2285,Z2285⟩,⟨(R Z3100 u128 128),Z6839,(R Z3100 u128 128),(R Z3100 u128 128)⟩⟩,⟨⟨Z762,(R Z4642 u109 109),Z762,Z762⟩,⟨(R (R Z1550 u78 78) u96 96),(R (R Z5454 u91 91) u106 106),(R (R Z1550 u78 78) u96 96),(R (R Z1550 u78 78) u96 96)⟩,⟨Z2609,Z6130,Z2609,Z2609⟩,⟨Z3420,(R (R Z7067 u64 64) u128 128),Z3420,Z3420⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p38644 ok38644)
