import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H1_R1_H4_R1_H3_R1_H3_R1_H3_R1_H1_R1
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
private def s29305 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 3359067) (lf 6936804522011184791584) (lf 90117)) (node (lf 10625756950164884619280) (lf 810734801056595998) (lf 10625756950164884619280) (lf 10625756950164884619280)) (node (lf 1613893) (lf 9371981930616901648462) (lf 1613893) (lf 1613893)) (node (lf 62129454243941) (lf 5903624713299868942348) (lf 62129454243941) (lf 62129454243941))) (node (node (lf 1006739467) (lf 810734803405406238) (lf 1044957171689521208) (lf 1006739467)) (node (lf 11745468587) (lf 9371783753541599313964) (lf 11745468587) (lf 11745468587)) (node (lf 5436448781) (lf 1144040757645852772) (lf 5436448781) (lf 5436448781)) (node (lf 7449927727) (lf 5903633721598635327502) (lf 7449927727) (lf 7449927727))) (node (node (lf 1204243) (lf 102260621656071) (lf 1204243) (lf 1204243)) (node (lf 62125695688721) (lf 1035923578652753966) (lf 62125695688721) (lf 62125695688721)) (node (lf 1008921229187940496) (lf 1022420479438716948) (lf 1008921229187940496) (lf 1008921229187940496)) (node (lf 66528440295481) (lf 7674539170375017906196) (lf 66528440295481) (lf 66528440295481))) (node (node (lf 102815008776339) (lf 8053800967) (lf 102815008776339) (lf 102815008776339)) (node (lf 1515701) (lf 1035930175722438714) (lf 1515701) (lf 1515701)) (node (lf 12765696388194831515674) (lf 1022408385884373028) (lf 12765696388194831515674) (lf 12765696388194831515674)) (node (lf 3244321) (lf 999900282412793878) (lf 3244321) (lf 3244321)))) (node (node (node (lf 1597575) (lf 3457383) (lf 122056528609312) (lf 1597575)) (node (lf 88255274378863047984037892) (lf 918821192113684510) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 127008023060679) (lf 9298167937122211463254) (lf 127008023060679) (lf 127008023060679)) (node (lf 128108541313192) (lf 6493947545257412608012) (lf 128108541313192) (lf 128108541313192))) (node (node (lf 95117487743115) (lf 1134993975837704199) (lf 999913479773749318) (lf 95117487743115)) (node (lf 90673421238059478307651596) (lf 1135001672419590188) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 44535523139655) (lf 1022399588180606988) (lf 44535523139655) (lf 44535523139655)) (node (lf 958563) (lf 999883789201260558) (lf 958563) (lf 958563))) (node (node (lf 10268876947) (lf 1008918475643289676) (lf 10268876947) (lf 10268876947)) (node (lf 3557187603) (lf 8265060178308352278580) (lf 3557187603) (lf 3557187603)) (node (lf 16443449493) (lf 1022431474689376278) (lf 16443449493) (lf 16443449493)) (node (lf 1139548161054703804) (lf 6936714443421567451156) (lf 1139548161054703804) (lf 1139548161054703804))) (node (node (lf 221197) (lf 1144037459580928096) (lf 221197) (lf 221197)) (node (lf 1126003273486385306) (lf 1135009369001230394) (lf 1126003273486385306) (lf 1126003273486385306)) (node (lf 140202833862815) (lf 1022424879364341808) (lf 140202833862815) (lf 140202833862815)) (node (lf 3260721) (lf 6493974574551758274586) (lf 3260721) (lf 3260721)))) (node (node (node (lf 1105927) (lf 3252619) (lf 999895885305741348) (lf 1105927)) (node (lf 127005338427555) (lf 8486511167091189219358) (lf 127005338427555) (lf 127005338427555)) (node (lf 5973286981) (lf 123153356161114) (lf 5973286981) (lf 5973286981)) (node (lf 1941675) (lf 7969714092754625363980) (lf 1941675) (lf 1941675))) (node (node (lf 96216999387275) (lf 1135001673023848492) (lf 96216999387275) (lf 96216999387275)) (node (lf 130303739076749) (lf 8264952088618760306734) (lf 130303739076749) (lf 130303739076749)) (node (lf 122609439694991) (lf 1044959917515800588) (lf 122609439694991) (lf 122609439694991)) (node (lf 2023651) (lf 7674593210272011567118) (lf 2023651) (lf 2023651))) (node (node (lf 14429642899) (lf 113258624057422) (lf 14429642899) (lf 14429642899)) (node (lf 31339638464533) (lf 98964100300852) (lf 31339638464533) (lf 31339638464533)) (node (lf 122610110881991) (lf 1022425977399590938) (lf 122610110881991) (lf 122610110881991)) (node (lf 3195139) (lf 936830091722735636) (lf 3195139) (lf 3195139))) (node (node (lf 18144022421519) (lf 1135033558861054054) (lf 18144022421519) (lf 18144022421519)) (node (lf 16980091067) (lf 1008918473428697164) (lf 16980091067) (lf 16980091067)) (node (lf 15101321433) (lf 124809469460540) (lf 15101321433) (lf 15101321433)) (node (lf 3244351) (lf 828746997992718362) (lf 3244351) (lf 3244351)))) (node (node (node (lf 1187975) (lf 3383707) (lf 828759092620623920) (lf 1187975)) (node (lf 11879653543) (lf 783720901215895596) (lf 11879653543) (lf 11879653543)) (node (lf 5302231115) (lf 139646433427546) (lf 5302231115) (lf 5302231115)) (node (lf 8389501029) (lf 7674692288364302270476) (lf 8389501029) (lf 8389501029))) (node (node (lf 2214731789) (lf 1135002772535476270) (lf 2214731789) (lf 2214731789)) (node (lf 34637770711055) (lf 963865983809404974) (lf 34637770711055) (lf 34637770711055)) (node (lf 62128917192781) (lf 1022424877082640398) (lf 62128917192781) (lf 62128917192781)) (node (lf 2072821) (lf 7305793436785970806798) (lf 2072821) (lf 2072821))) (node (node (lf 12416393367) (lf 117656804851798) (lf 12416393367) (lf 12416393367)) (node (lf 9002857884217955877012) (lf 918836584605384762) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 1777753) (lf 1130504672277626912) (lf 1777753) (lf 1777753)) (node (lf 3162383) (lf 6789122477532624715798) (lf 3162383) (lf 3162383))) (node (node (lf 87421577519247) (lf 6641602572536254922782) (lf 87421577519247) (lf 87421577519247)) (node (lf 12685025441) (lf 9372081008709192351820) (lf 12685025441) (lf 12685025441)) (node (lf 107598678076773038304280644) (lf 1022435875957178438) (lf 107598678076773038304280644) (lf 107598678076773038304280644)) (node (lf 3440975) (lf 6493992592248802672672) (lf 3440975) (lf 3440975))))) (node (node (node (node (lf 286727) (lf 3490139) (lf 999900283083882528) (lf 286727)) (node (lf 15100813465) (lf 9297969747952281223198) (lf 15100813465) (lf 15100813465)) (node (lf 112713432342723) (lf 1144027563506466894) (lf 112713432342723) (lf 112713432342723)) (node (lf 62129454243881) (lf 6936642381429482881036) (lf 62129454243881) (lf 62129454243881))) (node (node (lf 11476770955) (lf 963857190736281630) (lf 8560181066288524214332) (lf 11476770955)) (node (lf 11745452195) (lf 927836087278747692) (lf 11745452195) (lf 11745452195)) (node (lf 112713566560397) (lf 139646433427556) (lf 112713566560397) (lf 112713566560397)) (node (lf 17114718439) (lf 7305586271203111387150) (lf 17114718439) (lf 17114718439))) (node (node (lf 10403094675) (lf 102263507681338) (lf 10403094675) (lf 10403094675)) (node (lf 11216124826914795126800) (lf 1135002771931398190) (lf 11216124826914795126800) (lf 11216124826914795126800)) (node (lf 6107586627) (lf 1022435872601735188) (lf 6107586627) (lf 6107586627)) (node (lf 13872496543863466033208) (lf 6051252713483388846100) (lf 13872496543863466033208) (lf 13872496543863466033208))) (node (node (lf 102265185853586) (lf 139646903238746) (lf 102265185853586) (lf 102265185853586)) (node (lf 12416622761) (lf 1144016568389943354) (lf 12416622761) (lf 12416622761)) (node (lf 8389353549) (lf 936838889090973732) (lf 8389353549) (lf 8389353549)) (node (lf 3162407) (lf 8560136009401529499670) (lf 3162407) (lf 3162407)))) (node (node (node (lf 1335443) (lf 3457387) (lf 8560172043696106668064) (lf 1335443)) (node (lf 774711505958748292) (lf 9298086841542593069086) (lf 774711505958748292) (lf 774711505958748292)) (node (lf 127008023109831) (lf 1144031961552814166) (lf 127008023109831) (lf 127008023109831)) (node (lf 893003) (lf 7674539165976971395084) (lf 893003) (lf 893003))) (node (node (lf 918813498284261508) (lf 810742499852582956) (lf 8560262142076933308496) (lf 918813498284261508)) (node (lf 97318390292621) (lf 1008900882584829996) (lf 97318390292621) (lf 97318390292621)) (node (lf 12322920481182758551566) (lf 1130491476795719692) (lf 12322920481182758551566) (lf 12322920481182758551566)) (node (lf 974931) (lf 6789122473134578204686) (lf 974931) (lf 974931))) (node (node (lf 1237015) (lf 1035940073407561804) (lf 1237015) (lf 1237015)) (node (lf 12550840499) (lf 927840486801653812) (lf 12550840499) (lf 12550840499)) (node (lf 134154915823764) (lf 1044959918186889238) (lf 134154915823764) (lf 134154915823764)) (node (lf 1720444884832141374) (lf 792714902438805524) (lf 1720444884832141374) (lf 1720444884832141374))) (node (node (lf 270357) (lf 8926396516) (lf 270357) (lf 270357)) (node (lf 33539064504365) (lf 927853680135880780) (lf 33539064504365) (lf 33539064504365)) (node (lf 140202699514015) (lf 936845487771353136) (lf 140202699514015) (lf 140202699514015)) (node (lf 3473717) (lf 7305631313796454940698) (lf 3473717) (lf 3473717)))) (node (node (node (lf 581639) (lf 3449251) (lf 846766894060372004) (lf 581639)) (node (lf 1384489) (lf 1035914782559731742) (lf 1384489) (lf 1384489)) (node (lf 7047159881) (lf 7517012058) (lf 7047159881) (lf 7047159881)) (node (lf 1958059) (lf 6936714439023520940044) (lf 1958059) (lf 1958059))) (node (node (lf 113810124955787) (lf 927837189810274350) (lf 113810124955787) (lf 113810124955787)) (node (lf 8707655931444491223180) (lf 8264979110216524578862) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 8781650092566125297862) (lf 1022401787338113038) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 2056403) (lf 999895883829346318) (lf 2056403) (lf 2056403))) (node (node (lf 1677910037) (lf 1135020364117164037) (lf 1677910037) (lf 1677910037)) (node (lf 93091568025196665124454420) (lf 8486511179185817124916) (lf 93091568025196665124454420) (lf 93091568025196665124454420)) (node (lf 135804250415255) (lf 1022435873004388378) (lf 135804250415255) (lf 135804250415255)) (node (lf 3326211) (lf 7969930269934786052116) (lf 3326211) (lf 3326211))) (node (node (lf 34636696870935) (lf 138546787516423) (lf 34636696870935) (lf 34636696870935)) (node (lf 16980091061) (lf 9298167931624653324364) (lf 16980091061) (lf 16980091061)) (node (lf 15101321377) (lf 114355853721662) (lf 15101321377) (lf 15101321377)) (node (lf 3547567) (lf 7969840201240773361690) (lf 3547567) (lf 3547567)))) (node (node (node (lf 1187973) (lf 3506559) (lf 999902483180912688) (lf 1187973)) (node (lf 12416524453) (lf 7896017206044386557996) (lf 12416524453) (lf 12416524453)) (node (lf 6107521091) (lf 123153356193888) (lf 6107521091) (lf 6107521091)) (node (lf 8389500973) (lf 936825693676224524) (lf 8389500973) (lf 8389500973))) (node (node (lf 5436088337) (lf 837768495663366196) (lf 5436088337) (lf 5436088337)) (node (lf 97318524510351) (lf 9298122879135705120814) (lf 97318524510351) (lf 97318524510351)) (node (lf 101553901350691461164236816) (lf 1022431474152505358) (lf 101553901350691461164236816) (lf 101553901350691461164236816)) (node (lf 8523817079) (lf 999917874062229518) (lf 8523817079) (lf 8523817079))) (node (node (lf 14563877013) (lf 1144031962022789206) (lf 14563877013) (lf 14563877013)) (node (lf 101167016493206) (lf 927843783860142138) (lf 101167016493206) (lf 101167016493206)) (node (lf 66526426882121) (lf 124805307678752) (lf 66526426882121) (lf 66526426882121)) (node (lf 3326223) (lf 7674566193072293806102) (lf 3326223) (lf 3326223))) (node (node (lf 720663361889681550) (lf 774706003366477854) (lf 720663361889681550) (lf 720663361889681550)) (node (lf 1515697) (lf 113256409284686) (lf 1515697) (lf 1515697)) (node (lf 1892455) (lf 124809469624400) (lf 1892455) (lf 1892455)) (node (lf 3244369) (lf 7674584212968361459744) (lf 3244369) (lf 3244369))))) (node (node (node (node (lf 548883) (lf 3375461) (lf 7674692299359418548256) (lf 548883)) (node (lf 11208532131) (lf 837756398820868126) (lf 11208532131) (lf 11208532131)) (node (lf 1630279) (lf 1035945568885227606) (lf 1630279) (lf 1630279)) (node (lf 62129454227529) (lf 7969660049559096819724) (lf 62129454227529) (lf 62129454227529))) (node (node (lf 13624270987) (lf 1008893187010068510) (lf 8560262131081817030716) (lf 13624270987)) (node (lf 12550758539) (lf 963864884297777196) (lf 12550758539) (lf 12550758539)) (node (lf 130305886822541) (lf 1135033558257041510) (lf 130305886822541) (lf 130305886822541)) (node (lf 17114718383) (lf 8559964868217642598414) (lf 17114718383) (lf 17114718383))) (node (node (lf 12013723795) (lf 1135009369605242938) (lf 12013723795) (lf 12013723795)) (node (lf 11879702697) (lf 9372080992216517935150) (lf 11879702697) (lf 11879702697)) (node (lf 1728659) (lf 1130488178931875862) (lf 1728659) (lf 1728659)) (node (lf 1007675) (lf 720657308400746516) (lf 1007675) (lf 1007675))) (node (node (lf 2214813717) (lf 1035951068658057312) (lf 2214813717) (lf 2214813717)) (node (lf 94905178124558541550665754) (lf 1008908579166224442) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 794701) (lf 1022413883576811558) (lf 794701) (lf 794701)) (node (lf 3391789) (lf 999906879482658838) (lf 3391789) (lf 3391789)))) (node (node (node (lf 106501) (lf 3441009) (lf 999913477223612448) (lf 106501)) (node (lf 1368103) (lf 9298122870339612098590) (lf 1368103) (lf 1368103)) (node (lf 8486466157489772093574) (lf 1135024762163953750) (lf 8486466157489772093574) (lf 8486466157489772093574)) (node (lf 811083) (lf 6051252709085342334988) (lf 811083) (lf 811083))) (node (node (lf 1171471) (lf 94566926204972) (lf 1171471) (lf 1171471)) (node (lf 103915728511141) (lf 1035922480349102124) (lf 103915728511141) (lf 103915728511141)) (node (lf 114912858300559) (lf 1022418279878557708) (lf 114912858300559) (lf 114912858300559)) (node (lf 679987) (lf 7674566188674247294990) (lf 679987) (lf 679987))) (node (node (lf 84023517438318590189256710) (lf 112159112495180) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (node (lf 1466531) (lf 963869283820683316) (lf 1466531) (lf 1466531)) (node (lf 1761367) (lf 1022408385213284378) (lf 1761367) (lf 1761367)) (node (lf 17114783967) (lf 7674674278363839266836) (lf 17114783967) (lf 17114783967))) (node (node (lf 4093812749) (lf 8053882887) (lf 4093812749) (lf 4093812749)) (node (lf 68723570860077) (lf 8265105227498765598796) (lf 68723570860077) (lf 68723570860077)) (node (lf 1144037465621381278) (lf 1022420481854636088) (lf 1144037465621381278) (lf 1144037465621381278)) (node (lf 3309881) (lf 8560009910810986151962) (lf 3309881) (lf 3309881)))) (node (node (node (lf 1630343) (lf 3219847) (lf 1044925280483262500) (lf 1630343)) (node (lf 7046766631) (lf 9298194927933650157598) (lf 7046766631) (lf 7046766631)) (node (lf 15638012103) (lf 126451354222682) (lf 15638012103) (lf 15638012103)) (node (lf 2056363) (lf 8560027917512914272268) (lf 2056363) (lf 2056363))) (node (node (lf 7600842263877932630150) (lf 95666572050478) (lf 7600842263877932630150) (lf 7600842263877932630150)) (node (lf 1433647) (lf 7600977388355065577518) (lf 1433647) (lf 1433647)) (node (lf 8781650092566125265038) (lf 1022407284896333838) (lf 8781650092566125265038) (lf 8781650092566125265038)) (node (lf 9224480056518695862450) (lf 999900281875922958) (lf 9224480056518695862450) (lf 9224480056518695862450))) (node (node (lf 2214797333) (lf 1144027563506122759) (lf 2214797333) (lf 2214797333)) (node (lf 99517816152213) (lf 9371954894725486215220) (lf 99517816152213) (lf 99517816152213)) (node (lf 122609976533143) (lf 1044959918455324698) (lf 122609976533143) (lf 122609976533143)) (node (lf 3178761) (lf 6493947550754970746902) (lf 3178761) (lf 3178761))) (node (node (lf 10551816850933027127310) (lf 139646433361927) (lf 10551816850933027127310) (lf 10551816850933027127310)) (node (lf 34638576082975) (lf 112158239916108) (lf 34638576082975) (lf 34638576082975)) (node (lf 15101206689) (lf 16846143550) (lf 15101206689) (lf 15101206689)) (node (lf 3260741) (lf 972862187813453850) (lf 3260741) (lf 3260741)))) (node (node (node (lf 1253521) (lf 113258757996549) (lf 999917876343930928) (lf 1253521)) (node (lf 15637881001) (lf 9297969755648862617644) (lf 15637881001) (lf 15637881001)) (node (lf 13758980235) (lf 9298194964217533874272) (lf 13758980235) (lf 13758980235)) (node (lf 15906480301) (lf 1044957168736731148) (lf 15906480301) (lf 15906480301))) (node (node (lf 11879456911) (lf 98964972896308) (lf 11879456911) (lf 11879456911)) (node (lf 792729753094504590) (lf 95665028546606) (lf 792729753094504590) (lf 792729753094504590)) (node (lf 123709085573265) (lf 138003608616974) (lf 123709085573265) (lf 123709085573265)) (node (lf 8523800663) (lf 7969669061156398088212) (lf 8523800663) (lf 8523800663))) (node (node (lf 7969822190145161576596) (lf 8926298202) (lf 7969822190145161576596) (lf 7969822190145161576596)) (node (lf 135252279607446) (lf 963872580879171642) (lf 135252279607446) (lf 135252279607446)) (node (lf 12691900407449987383320) (lf 1130512368859136032) (lf 12691900407449987383320) (lf 12691900407449987383320)) (node (lf 3162391) (lf 999889287296352278) (lf 3162391) (lf 3162391))) (node (node (lf 999887088878010510) (lf 8264925058224903012382) (lf 999887088878010510) (lf 999887088878010510)) (node (lf 4765294659) (lf 1135020364117262414) (lf 4765294659) (lf 4765294659)) (node (lf 108203214782563297027211302) (lf 138003609223256) (lf 108203214782563297027211302) (lf 108203214782563297027211302)) (node (lf 3424599) (lf 6494001599448057430048) (lf 3424599) (lf 3424599))))) (node (node (node (node (lf 1335429) (lf 3539301) (lf 882793492458749984) (lf 1335429)) (node (lf 12013854883) (lf 9371783745845017919518) (lf 12013854883) (lf 12013854883)) (node (lf 98530627489893313900199942) (lf 1144031961552732246) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 66528037642281) (lf 5903633720499123699724) (lf 66528037642281) (lf 66528037642281))) (node (node (lf 1155085) (lf 86870479208478) (lf 122059749982270) (lf 1155085)) (node (lf 33538393350181) (lf 1008900880974168108) (lf 33538393350181) (lf 33538393350181)) (node (lf 1062963875027697804) (lf 1144052852273938544) (lf 1062963875027697804) (lf 1062963875027697804)) (node (lf 13577312605488510992464) (lf 6936669404126758780942) (lf 13577312605488510992464) (lf 13577312605488510992464))) (node (node (lf 7748434236364146507923) (lf 927853682484691020) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 797232803100295312) (lf 837768494254080052) (lf 797232803100295312) (lf 797232803100295312)) (node (lf 14564352149) (lf 1022408384944848918) (lf 14564352149) (lf 14564352149)) (node (lf 2072701) (lf 999887088138846228) (lf 2072701) (lf 2072701))) (node (node (lf 1812111373) (lf 123153356161029) (lf 1812111373) (lf 1812111373)) (node (lf 103916399648923) (lf 1135009369001066554) (lf 103916399648923) (lf 103916399648923)) (node (lf 140202833862871) (lf 124809469280294) (lf 140202833862871) (lf 140202833862871)) (node (lf 3457327) (lf 999917874599100438) (lf 3457327) (lf 3457327)))) (node (node (node (lf 1155205) (lf 3359091) (lf 1044957170078908448) (lf 1155205)) (node (lf 11745435815) (lf 86869472395294) (lf 11745435815) (lf 11745435815)) (node (lf 5436416071) (lf 9372081014206750490710) (lf 5436416071) (lf 5436416071)) (node (lf 1958125) (lf 720652910354235404) (lf 1958125) (lf 1958125))) (node (node (lf 81604190059559036492267526) (lf 94566926385196) (lf 81604190059559036492267526) (lf 81604190059559036492267526)) (node (lf 130304812916909) (lf 1144008871808794668) (lf 130304812916909) (lf 130304812916909)) (node (lf 122609573945487) (lf 1022425976460066828) (lf 122609573945487) (lf 122609573945487)) (node (lf 2007267) (lf 7305649321597894688782) (lf 2007267) (lf 2007267))) (node (node (lf 10671562903) (lf 963883579015348302) (lf 10671562903) (lf 10671562903)) (node (lf 1482805) (lf 1008905279020679220) (lf 1482805) (lf 1482805)) (node (lf 12618104419557713788950) (lf 1022420479841370138) (lf 12618104419557713788950) (lf 12618104419557713788950)) (node (lf 2089185) (lf 7674692292762348781588) (lf 2089185) (lf 2089185))) (node (node (lf 1302559) (lf 139647037456484) (lf 1302559) (lf 1302559)) (node (lf 8389107765) (lf 112157702963276) (lf 8389107765) (lf 8389107765)) (node (lf 6510288929) (lf 1044959920468590648) (lf 6510288929) (lf 6510288929)) (node (lf 3440955) (lf 792718200973688858) (lf 3440955) (lf 3440955)))) (node (node (node (lf 204817) (lf 3441021) (lf 8560081975002093977638) (lf 204817)) (node (lf 3825606697) (lf 9372080983420424912926) (lf 3825606697) (lf 3825606697)) (node (lf 14564335817) (lf 8053981274) (lf 14564335817) (lf 14564335817)) (node (lf 7584194661) (lf 8560081960708442816524) (lf 7584194661) (lf 7584194661))) (node (node (lf 1140973581) (lf 1008901983103090734) (lf 1140973581) (lf 1140973581)) (node (lf 34637904994343) (lf 927837186790375470) (lf 34637904994343) (lf 34637904994343)) (node (lf 62127843434573) (lf 1130500273023090702) (lf 62127843434573) (lf 62127843434573)) (node (lf 8121131061) (lf 936826793187852302) (lf 8121131061) (lf 8121131061))) (node (node (lf 5972959257) (lf 117656804687958) (lf 5972959257) (lf 5972959257)) (node (lf 6936804533563976614036) (lf 1135006070466347060) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 9076798002144061571222) (lf 792721501991600160) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 3293449) (lf 7674539171474529533974) (lf 3293449) (lf 3293449))) (node (node (lf 122606352326811) (lf 138547525812344) (lf 122606352326811) (lf 122606352326811)) (node (lf 1432179320012783646) (lf 1035940072535146572) (lf 1432179320012783646) (lf 1432179320012783646)) (node (lf 1892579) (lf 124809469526084) (lf 1892579) (lf 1892579)) (node (lf 3211591) (lf 999913476820959258) (lf 3211591) (lf 3211591)))) (node (node (node (lf 1646745) (lf 8926396423) (lf 936849882932035640) (lf 1646745)) (node (lf 3959791659) (lf 8264979109117012951084) (lf 3959791659) (lf 3959791659)) (node (lf 1679437) (lf 1135030259722158176) (lf 1679437) (lf 1679437)) (node (lf 7584211023) (lf 7674512145478718750734) (lf 7584211023) (lf 7584211023))) (node (node (lf 14026940557) (lf 918836587491065914) (lf 14026940557) (lf 14026940557)) (node (lf 1071952929991475342) (lf 1008901980754280494) (lf 1071952929991475342) (lf 1071952929991475342)) (node (lf 8265082710607389065360) (lf 1130488178797658132) (lf 8265082710607389065360) (lf 8265082710607389065360)) (node (lf 2089207) (lf 6789095454835348815892) (lf 2089207) (lf 2089207))) (node (node (lf 3959644171) (lf 8926396506) (lf 3959644171) (lf 3959644171)) (node (lf 66524279119897) (lf 9298122885732774887482) (lf 66524279119897) (lf 66524279119897)) (node (lf 123709622509721) (lf 1130522264463933472) (lf 123709622509721) (lf 123709622509721)) (node (lf 3293463) (lf 999895884366217238) (lf 3293463) (lf 3293463))) (node (node (lf 2214846481) (lf 7600869293167915466782) (lf 2214846481) (lf 2214846481)) (node (lf 14161584323) (lf 9371954909019137376334) (lf 14161584323) (lf 14161584323)) (node (lf 9076870068535266394310) (lf 5903597691702104670220) (lf 9076870068535266394310) (lf 9076870068535266394310)) (node (lf 3227993) (lf 792721499508572192) (lf 3227993) (lf 3227993)))))) (node (node (node (node (node (lf 155653) (lf 3391835) (lf 828750296527601696) (lf 155653)) (node (lf 10805829785) (lf 8486313008707584557086) (lf 10805829785) (lf 10805829785)) (node (lf 11953832472922519257092) (lf 1135020364117442638) (lf 11953832472922519257092) (lf 11953832472922519257092)) (node (lf 66527500755045) (lf 6051198665889813790732) (lf 66527500755045) (lf 66527500755045))) (node (node (lf 1812062219) (lf 837756401169678366) (lf 882808885621538876) (lf 1812062219)) (node (lf 11611234467) (lf 918828888023990316) (lf 11611234467) (lf 11611234467)) (node (lf 5167947789) (lf 138546787516516) (lf 5167947789) (lf 5167947789)) (node (lf 8523735119) (lf 6493929531958414721038) (lf 8523735119) (lf 8523735119))) (node (node (lf 1543675923) (lf 102263641817146) (lf 1543675923) (lf 1543675923)) (node (lf 62125695672361) (lf 1135002771931299886) (lf 62125695672361) (lf 62125695672361)) (node (lf 1728595) (lf 1022424877485293588) (lf 1728595) (lf 1728595)) (node (lf 66527500640313) (lf 7969687075554907602964) (lf 66527500640313) (lf 66527500640313))) (node (node (lf 102815008776331) (lf 9060679770) (lf 102815008776331) (lf 102815008776331)) (node (lf 12416622761) (lf 102262098313274) (lf 12416622761) (lf 12416622761)) (node (lf 6510305357) (lf 1022420480512458788) (lf 6510305357) (lf 6510305357)) (node (lf 3326241) (lf 8560117995003019984918) (lf 3326241) (lf 3326241)))) (node (node (node (lf 1204363) (lf 3506535) (lf 1044923081460006944) (lf 1204363)) (node (lf 99517413499043) (lf 9298077834343338311710) (lf 99517413499043) (lf 99517413499043)) (node (lf 118211393151171) (lf 9371954913417183887446) (lf 118211393151171) (lf 118211393151171)) (node (lf 128108541313192) (lf 6789095450437302304780) (lf 128108541313192) (lf 128108541313192))) (node (node (lf 112711552835723) (lf 1134993976576671774) (lf 999917877820325958) (lf 112711552835723)) (node (lf 90673421238057828838834188) (lf 1144008871808548908) (lf 90673421238057828838834188) (lf 90673421238057828838834188)) (node (lf 44535523106831) (lf 1022401787203895308) (lf 44535523106831) (lf 44535523106831)) (node (lf 958547) (lf 8559982882616152113166) (lf 958547) (lf 958547))) (node (node (lf 12147925139) (lf 1008918475777507404) (lf 12147925139) (lf 12147925139)) (node (lf 3959840803) (lf 918833287546896436) (lf 3959840803) (lf 3959840803)) (node (lf 16443285653) (lf 1022435872735952918) (lf 16443285653) (lf 16443285653)) (node (lf 2089087) (lf 7674584206371291693076) (lf 2089087) (lf 2089087))) (node (node (lf 499739) (lf 1144037459715145824) (lf 499739) (lf 499739)) (node (lf 9224218816401005428890) (lf 1144016568390189114) (lf 9224218816401005428890) (lf 9224218816401005428890)) (node (lf 140202699579599) (lf 1022425978875985968) (lf 140202699579599) (lf 140202699579599)) (node (lf 3309873) (lf 6789122479731647971354) (lf 3309873) (lf 3309873)))) (node (node (node (lf 122887) (lf 3375481) (lf 8560081973902582349860) (lf 122887)) (node (lf 15503515811) (lf 1008893185466564638) (lf 15503515811) (lf 15503515811)) (node (lf 7047028805) (lf 1135030259721961562) (lf 7047028805) (lf 7047028805)) (node (lf 1958115) (lf 999887087601975308) (lf 1958115) (lf 1958115))) (node (node (lf 113810124972175) (lf 1144008872278605868) (lf 113810124972175) (lf 113810124972175)) (node (lf 130304812884109) (lf 9297969756748374245422) (lf 130304812884109) (lf 130304812884109)) (node (lf 122609439662223) (lf 1022398488803180558) (lf 122609439662223) (lf 122609439662223)) (node (lf 2023635) (lf 999890386271125518) (lf 2023635) (lf 2023635))) (node (node (lf 14429708439) (lf 113257214492679) (lf 14429708439) (lf 14429708439)) (node (lf 33538661720085) (lf 1135006070466101300) (lf 33538661720085) (lf 33538661720085)) (node (lf 135804653084887) (lf 1130512368456482842) (lf 135804653084887) (lf 135804653084887)) (node (lf 3227907) (lf 122055723302932) (lf 3227907) (lf 3227907))) (node (node (lf 34636831121431) (lf 1135033558995271782) (lf 34636831121431) (lf 34636831121431)) (node (lf 139100906021045) (lf 8486511192379956658252) (lf 139100906021045) (lf 139100906021045)) (node (lf 123710025179297) (lf 138003608993852) (lf 123710025179297) (lf 123710025179297)) (node (lf 3277119) (lf 999900282681229338) (lf 3277119) (lf 3277119)))) (node (node (node (lf 1253511) (lf 3408255) (lf 999900284157624368) (lf 1253511)) (node (lf 12416524455) (lf 9297942734051098345516) (lf 12416524455) (lf 12416524455)) (node (lf 6107537483) (lf 1144052852273938522) (lf 6107537483) (lf 6107537483)) (node (lf 7315693645) (lf 7969840193544191967244) (lf 7315693645) (lf 7315693645))) (node (node (lf 3288473613) (lf 1135002772669693998) (lf 3288473613) (lf 3288473613)) (node (lf 91277957943850287122169894) (lf 8265105211006091182126) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (node (lf 101553310987325458780586000) (lf 1022425976594284558) (lf 101553310987325458780586000) (lf 101553310987325458780586000)) (node (lf 16980549813) (lf 7969885230639977381902) (lf 16980549813) (lf 16980549813))) (node (node (lf 14563877015) (lf 1135024762163740677) (lf 14563877015) (lf 14563877015)) (node (lf 9002857885867424645268) (lf 8265060181606887161914) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 53332287348809) (lf 846764697520144416) (lf 53332287348809) (lf 53332287348809)) (node (lf 3244303) (lf 6936696430122569564182) (lf 3244303) (lf 3244303))) (node (node (lf 122606218076311) (lf 6862963501421172195358) (lf 122606218076311) (lf 122606218076311)) (node (lf 1548465) (lf 963883575995449422) (lf 1548465) (lf 1548465)) (node (lf 107598678076773038304280612) (lf 124809469542470) (lf 107598678076773038304280612) (lf 107598678076773038304280612)) (node (lf 3457359) (lf 6789140497428692369440) (lf 3457359) (lf 3457359))))) (node (node (node (node (lf 548871) (lf 3539291) (lf 8560118000500578123808) (lf 548871)) (node (lf 15100813457) (lf 7896044219945569435678) (lf 15100813457) (lf 15100813457)) (node (lf 13758931139) (lf 9372081009808703979598) (lf 13758931139) (lf 13758931139)) (node (lf 66527500755017) (lf 666609714825691148) (lf 66527500755017) (lf 66527500755017))) (node (node (lf 13624254603) (lf 86870344810526) (lf 7969930291925018607676) (lf 13624254603)) (node (lf 12550791339) (lf 927836088755142700) (lf 12550791339) (lf 12550791339)) (node (lf 130306155323589) (lf 1144052852273938532) (lf 130306155323589) (lf 130306155323589)) (node (lf 16040911055) (lf 7674521152677973508110) (lf 16040911055) (lf 16040911055))) (node (node (lf 12013707411) (lf 102263507779642) (lf 12013707411) (lf 12013707411)) (node (lf 11216124826914795094032) (lf 1144009971320356910) (lf 11216124826914795094032) (lf 11216124826914795094032)) (node (lf 6107586579) (lf 124809469132820) (lf 6107586579) (lf 6107586579)) (node (lf 1024123) (lf 6493974571253223391252) (lf 1024123) (lf 1024123))) (node (node (lf 102265185853578) (lf 139647037456474) (lf 102265185853578) (lf 102265185853578)) (node (lf 1531963) (lf 1008908577824047162) (lf 1531963) (lf 1531963)) (node (lf 745549) (lf 936838890701586468) (lf 745549) (lf 745549)) (node (lf 3211559) (lf 936831191234363414) (lf 3211559) (lf 3211559)))) (node (node (node (lf 1597587) (lf 3285391) (lf 999907979665391648) (lf 1597587)) (node (lf 810740302977712260) (lf 8265105202209998159902) (lf 810740302977712260) (lf 810740302977712260)) (node (lf 7896134315035445444742) (lf 1035945570093285462) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 892971) (lf 7969687071156861091852) (lf 892971) (lf 892971))) (node (node (lf 7527046280383705464964) (lf 837764097616855084) (lf 1044957173300133968) (lf 7527046280383705464964)) (node (lf 103915460059301) (lf 9298167914032467279916) (lf 103915460059301) (lf 103915460059301)) (node (lf 12322920481182758518798) (lf 1022407284762116108) (lf 12322920481182758518798) (lf 12322920481182758518798)) (node (lf 974899) (lf 6936696425724523053070) (lf 974899) (lf 974899))) (node (node (lf 47830836387863) (lf 1035940073541779532) (lf 47830836387863) (lf 47830836387863)) (node (lf 12148170915) (lf 9298086853637220974644) (lf 12148170915) (lf 12148170915)) (node (lf 1098997070428668052) (lf 1022405086678351898) (lf 1098997070428668052) (lf 1098997070428668052)) (node (lf 1720444884832075838) (lf 7674638249566820237332) (lf 1720444884832075838) (lf 1720444884832075838))) (node (node (lf 4093911053) (lf 7517011975) (lf 4093911053) (lf 4093911053)) (node (lf 4094124085) (lf 927853681478058060) (lf 4094124085) (lf 4094124085)) (node (lf 1144037465621446862) (lf 124809469362224) (lf 1144037465621446862) (lf 1144037465621446862)) (node (lf 3178809) (lf 7674566195271317061658) (lf 3178809) (lf 3178809)))) (node (node (node (lf 1171591) (lf 3473785) (lf 7674692301558441803812) (lf 1171591)) (node (lf 2751782949) (lf 86869472477214) (lf 2751782949) (lf 2751782949)) (node (lf 13490512069) (lf 8053882970) (lf 13490512069) (lf 13490512069)) (node (lf 1859787) (lf 7231862344203410636812) (lf 1859787) (lf 1859787))) (node (node (lf 113811198828687) (lf 963865983540641797) (lf 113811198828687) (lf 113811198828687)) (node (lf 8707709976289488486540) (lf 837765195719196718) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 8191291231262545068174) (lf 1130488178395004942) (lf 8191291231262545068174) (lf 8191291231262545068174)) (node (lf 1859795) (lf 828740400922951694) (lf 1859795) (lf 1859795))) (node (node (lf 2214797335) (lf 1135020364721520718) (lf 2214797335) (lf 2214797335)) (node (lf 101716973740181) (lf 1008905280094470196) (lf 101716973740181) (lf 101716973740181)) (node (lf 122609976631495) (lf 1130522264061280282) (lf 122609976631495) (lf 122609976631495)) (node (lf 3416479) (lf 8560226080294565445652) (lf 3416479) (lf 3416479))) (node (node (lf 34636696870927) (lf 138547525812336) (lf 34636696870927) (lf 34636696870927)) (node (lf 16980091053) (lf 9371954907919625748556) (lf 16980091053) (lf 16980091053)) (node (lf 15101272273) (lf 124808529051710) (lf 15101272273) (lf 15101272273)) (node (lf 3178821) (lf 999902481704517658) (lf 3178821) (lf 3178821)))) (node (node (node (lf 1253509) (lf 3539327) (lf 8560136023695180660784) (lf 1253509)) (node (lf 15637749925) (lf 810742496966901804) (lf 15637749925) (lf 15637749925)) (node (lf 6107521035) (lf 1135030259721994336) (lf 6107521035) (lf 6107521035)) (node (lf 7315497005) (lf 122055186432012) (lf 7315497005) (lf 7315497005))) (node (node (lf 5436219409) (lf 98964972716084) (lf 5436219409) (lf 5436219409)) (node (lf 97318524477583) (lf 9371909855430677545006) (lf 97318524477583) (lf 97318524477583)) (node (lf 123709085573325) (lf 1130517865209397262) (lf 123709085573325) (lf 123709085573325)) (node (lf 8121147495) (lf 5903633724897170210836) (lf 8121147495) (lf 8121147495))) (node (node (lf 12416458905) (lf 123154228576346) (lf 12416458905) (lf 12416458905)) (node (lf 135252279705766) (lf 8265069188806141919290) (lf 135252279705766) (lf 135252279705766)) (node (lf 66526426882073) (lf 137999447212064) (lf 66526426882073) (lf 66526426882073)) (node (lf 3195157) (lf 7969714098252183502870) (lf 3195157) (lf 3195157))) (node (node (lf 8191075032088930599054) (lf 8264916051025648255006) (lf 8191075032088930599054) (lf 8191075032088930599054)) (node (lf 1515681) (lf 1035941170838716494) (lf 1515681) (lf 1515681)) (node (lf 57731273252903) (lf 138003609157712) (lf 57731273252903) (lf 57731273252903)) (node (lf 3293521) (lf 7969732118148251156512) (lf 3293521) (lf 3293521))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3391845) (lf 7969840204539308245024) (lf 77978150488493595035746308)) (node (lf 11476967587) (lf 837756399626174494) (lf 11476967587) (lf 11476967587)) (node (lf 56630151028807) (lf 117655261102166) (lf 56630151028807) (lf 56630151028807)) (node (lf 66527500738633) (lf 999880490532110348) (lf 66527500738633) (lf 66527500738633))) (node (node (lf 11476885643) (lf 86870479110174) (lf 122058944577598) (lf 11476885643)) (node (lf 6862972516324592599178) (lf 8265105209906579554348) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 1062963875027697860) (lf 1144040757646000230) (lf 1062963875027697860) (lf 1062963875027697860)) (node (lf 16040714415) (lf 5903651735997144842254) (lf 16040714415) (lf 16040714415))) (node (node (lf 14161207443) (lf 1135009369739460666) (lf 14161207443) (lf 14161207443)) (node (lf 11879702673) (lf 7896044232040197341236) (lf 11879702673) (lf 11879702673)) (node (lf 14430134467) (lf 1022405086409916438) (lf 14430134467) (lf 14430134467)) (node (lf 2072827) (lf 7305631310497920057364) (lf 2072827) (lf 2072827))) (node (node (lf 2214813709) (lf 123154228707424) (lf 2214813709) (lf 2214813709)) (node (lf 94905178124558541550600218) (lf 9298167921729048674362) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 1024097) (lf 1022420480646676518) (lf 1024097) (lf 1024097)) (node (lf 3440941) (lf 999907978994302998) (lf 3440941) (lf 3440941)))) (node (node (node (lf 172037) (lf 3457393) (lf 8560226086891635212320) (lf 172037)) (node (lf 10846892702916925472774) (lf 1008893184392773662) (lf 10846892702916925472774) (lf 10846892702916925472774)) (node (lf 8486466157489704943750) (lf 1144031961552912470) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 811051) (lf 6493974566855176880140) (lf 811051) (lf 811051))) (node (node (lf 43433863553039) (lf 94566926286892) (lf 43433863553039) (lf 43433863553039)) (node (lf 97318390243469) (lf 1135001672419770412) (lf 97318390243469) (lf 97318390243469)) (node (lf 122609573945543) (lf 1022420478901846028) (lf 122609573945543) (lf 122609573945543)) (node (lf 111830139851395718072385586) (lf 7969714093854136991758) (lf 111830139851395718072385586) (lf 111830139851395718072385586))) (node (node (lf 10256777027746147745798) (lf 112159246712908) (lf 10256777027746147745798) (lf 10256777027746147745798)) (node (lf 1466515) (lf 963869284357554228) (lf 1466515) (lf 1466515)) (node (lf 48934106587207) (lf 1022413882771505178) (lf 48934106587207) (lf 48934106587207)) (node (lf 17114718431) (lf 7969822183543728963604) (lf 17114718431) (lf 17114718431))) (node (node (lf 172045) (lf 138547391594596) (lf 172045) (lf 172045)) (node (lf 8389107771) (lf 9298122895628379537484) (lf 8389107771) (lf 8389107771)) (node (lf 1144036915261587614) (lf 1022435875017654328) (lf 1144036915261587614) (lf 1144036915261587614)) (node (lf 3326265) (lf 738675005445144602) (lf 3326265) (lf 3326265)))) (node (node (node (lf 139271) (lf 3375485) (lf 7674728330355460833316) (lf 139271)) (node (lf 3288670245) (lf 1134993975838375966) (lf 3288670245) (lf 3288670245)) (node (lf 14027399365) (lf 126451891093594) (lf 14027399365) (lf 14027399365)) (node (lf 1663147) (lf 6936768482219049484300) (lf 1663147) (lf 1663147))) (node (node (lf 7600842271574581174406) (lf 1008901980485435397) (lf 7600842271574581174406) (lf 7600842271574581174406)) (node (lf 26941189349415) (lf 918829987535618094) (lf 26941189349415) (lf 26941189349415)) (node (lf 8781650092016033906830) (lf 1130493675953225742) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 2007157) (lf 846754799432466446) (lf 2007157) (lf 2007157))) (node (node (lf 3825410069) (lf 1008923970718318597) (lf 3825410069) (lf 3825410069)) (node (lf 103916265447573) (lf 9298194940028278063156) (lf 103916265447573) (lf 103916265447573)) (node (lf 135804653068439) (lf 1022407286104293408) (lf 135804653068439) (lf 135804653068439)) (node (lf 3211529) (lf 6789095455934860443670) (lf 3211529) (lf 3211529))) (node (node (lf 10551816850382935736334) (lf 139647037456496) (lf 10551816850382935736334) (lf 10551816850382935736334)) (node (lf 69823216705583) (lf 1135019264605716556) (lf 69823216705583) (lf 69823216705583)) (node (lf 1013431976446263456) (lf 127558583386174) (lf 1013431976446263456) (lf 1013431976446263456)) (node (lf 3293509) (lf 122056125956122) (lf 3293509) (lf 3293509)))) (node (node (node (lf 1384593) (lf 9060515845) (lf 1044957171152650288) (lf 1384593)) (node (lf 8560118009301034123428) (lf 9371756731943835041836) (lf 8560118009301034123428) (lf 8560118009301034123428)) (node (lf 13893198019) (lf 123153356292192) (lf 13893198019) (lf 13893198019)) (node (lf 138554371571884) (lf 5682263785514463297550) (lf 138554371571884) (lf 138554371571884))) (node (node (lf 14026940559) (lf 98964972961844) (lf 14026940559) (lf 14026940559)) (node (lf 1071953480082866342) (lf 95665565417518) (lf 1071953480082866342) (lf 1071953480082866342)) (node (lf 123709085556937) (lf 1044959917650018318) (lf 123709085556937) (lf 123709085556937)) (node (lf 7986798679) (lf 999881590580625428) (lf 7986798679) (lf 7986798679))) (node (node (lf 1269787) (lf 9060515930) (lf 1269787) (lf 1269787)) (node (lf 135251876954262) (lf 8265105217603160948794) (lf 135251876954262) (lf 135251876954262)) (node (lf 15101272279) (lf 1022431475360464928) (lf 15101272279) (lf 15101272279)) (node (lf 3211543) (lf 999890386807996438) (lf 3211543) (lf 3211543))) (node (node (lf 999886538786652302) (lf 783713204097630238) (lf 999886538786652302) (lf 999886538786652302)) (node (lf 5033730115) (lf 1144027563506221134) (lf 5033730115) (lf 5033730115)) (node (lf 128108608413863) (lf 1044959922616074328) (lf 128108608413863) (lf 128108608413863)) (node (lf 3473751) (lf 6789149504627947126816) (lf 3473751) (lf 3473751))))) (node (node (node (node (lf 1138823) (lf 3359079) (lf 891800691847708704) (lf 1138823)) (node (lf 1351717) (lf 7600977379558972555294) (lf 1351717) (lf 1351717)) (node (lf 98531217785703672605851654) (lf 1008923970986836054) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 15638249672) (lf 999881590043754508) (lf 15638249672) (lf 15638249672))) (node (node (lf 3020038157) (lf 86870479274014) (lf 122060286918718) (lf 3020038157)) (node (lf 26941055082509) (lf 94564711612460) (lf 26941055082509) (lf 26941055082509)) (node (lf 1062962225558880396) (lf 1144052852273938552) (lf 1062962225558880396) (lf 1062962225558880396)) (node (lf 13577312605488510992432) (lf 693632412101591054) (lf 13577312605488510992432) (lf 13577312605488510992432))) (node (node (lf 1220629) (lf 963882479369502796) (lf 1220629) (lf 1220629)) (node (lf 1466419) (lf 9297996781644673400884) (lf 1466419) (lf 1466419)) (node (lf 14161584277) (lf 1022413882503069718) (lf 14161584277) (lf 14161584277)) (node (lf 14020088513050675347516) (lf 8560009907512451268628) (lf 14020088513050675347516) (lf 14020088513050675347516))) (node (node (lf 4093861909) (lf 123153356161031) (lf 4093861909) (lf 4093861909)) (node (lf 103916399583387) (lf 9298194943326812946490) (lf 103916399583387) (lf 103916399583387)) (node (lf 123710025162911) (lf 1044959919260631078) (lf 123710025162911) (lf 123710025162911)) (node (lf 3178801) (lf 1044957169407819798) (lf 3178801) (lf 3178801)))) (node (node (node (lf 1220741) (lf 3424627) (lf 6789194542823244169252) (lf 1220741)) (node (lf 127005338443943) (lf 1134993975838195742) (lf 127005338443943) (lf 127005338443943)) (node (lf 5973286983) (lf 123152013983834) (lf 5973286983) (lf 5973286983)) (node (lf 1941731) (lf 7231844329804901122060) (lf 1941731) (lf 1941731))) (node (node (lf 81605370651179753903570950) (lf 94565516541959) (lf 81605370651179753903570950) (lf 81605370651179753903570950)) (node (lf 130304007577741) (lf 9372080991117006307372) (lf 130304007577741) (lf 130304007577741)) (node (lf 131405666967695) (lf 1022431474018287628) (lf 131405666967695) (lf 131405666967695)) (node (lf 2007251) (lf 7674584203072756809742) (lf 2007251) (lf 2007251))) (node (node (lf 118208171548823) (lf 1008919575154917454) (lf 118208171548823) (lf 118208171548823)) (node (lf 31339638579237) (lf 98962758123572) (lf 31339638579237) (lf 31339638579237)) (node (lf 12618104419557713690646) (lf 1130506870898262042) (lf 12618104419557713690646) (lf 12618104419557713690646)) (node (lf 2072801) (lf 7969840197942238478356) (lf 2072801) (lf 2072801))) (node (node (lf 18144022454295) (lf 126451354222599) (lf 18144022454295) (lf 18144022454295)) (node (lf 8389107757) (lf 112158239834188) (lf 8389107757) (lf 8389107757)) (node (lf 6510223393) (lf 1022424880169648188) (lf 6510223393) (lf 6510223393)) (node (lf 3473723) (lf 7674638252865355120666) (lf 3473723) (lf 3473723)))) (node (node (node (lf 335889) (lf 3473789) (lf 8560118003799113007142) (lf 335889)) (node (lf 7046832169) (lf 6641611587432091074604) (lf 7046832169) (lf 7046832169)) (node (lf 15638077641) (lf 138546787516506) (lf 15638077641) (lf 15638077641)) (node (lf 8389533805) (lf 6936804511016068513804) (lf 8389533805) (lf 8389533805))) (node (node (lf 2214731791) (lf 95666438012974) (lf 2214731791) (lf 2214731791)) (node (lf 26941189316623) (lf 8265069182209072152622) (lf 26941189316623) (lf 26941189316623)) (node (lf 62127843434569) (lf 1022418280012775438) (lf 62127843434569) (lf 62127843434569)) (node (lf 8389566565) (lf 972855590743687182) (lf 8389566565) (lf 8389566565))) (node (node (lf 5973155865) (lf 1035945571099918422) (lf 5973155865) (lf 5973155865)) (node (lf 9002857885867424759972) (lf 1144013269855305780) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 9076770979996205891734) (lf 1022413883174158368) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 3326217) (lf 999883789738131478) (lf 3326217) (lf 3326217))) (node (node (lf 88521357582479) (lf 139646903238776) (lf 88521357582479) (lf 88521357582479)) (node (lf 1432213954964602910) (lf 9298194953222417596492) (lf 1432213954964602910) (lf 1432213954964602910)) (node (lf 1859779) (lf 1044959921273897028) (lf 1859779) (lf 1859779)) (node (lf 3260743) (lf 8560226083593100328986) (lf 3260743) (lf 3260743)))) (node (node (node (lf 1646761) (lf 139646903238663) (lf 122058139222072) (lf 1646761)) (node (lf 3959808043) (lf 837764096207568940) (lf 3959808043) (lf 3959808043)) (node (lf 42336231399437) (lf 9372081019704308629600) (lf 42336231399437) (lf 42336231399437)) (node (lf 7584210991) (lf 999880490666328078) (lf 7584210991) (lf 7584210991))) (node (node (lf 14027071633) (lf 927843786880041018) (lf 14027071633) (lf 14027071633)) (node (lf 1450033) (lf 8486511175887282241582) (lf 1450033) (lf 1450033)) (node (lf 941365585509941392) (lf 1022405086275698708) (lf 941365585509941392) (lf 941365585509941392)) (node (lf 16577781975) (lf 6936669407425293664276) (lf 16577781975) (lf 16577781975))) (node (node (lf 6107389979) (lf 9060614234) (lf 6107389979) (lf 6107389979)) (node (lf 1405154423310975000) (lf 9371909862027747311674) (lf 1405154423310975000) (lf 1405154423310975000)) (node (lf 15101272265) (lf 124809469231136) (lf 15101272265) (lf 15101272265)) (node (lf 3326231) (lf 828744798969462806) (lf 3326231) (lf 3326231))) (node (node (lf 6509830175) (lf 7896017198347805163550) (lf 6509830175) (lf 6509830175)) (node (lf 13624729795) (lf 113257751543886) (lf 13624729795) (lf 13624729795)) (node (lf 9076870068535266394278) (lf 6493893502061884063756) (lf 9076870068535266394278) (lf 9076870068535266394278)) (node (lf 3277145) (lf 7674638256163890004000) (lf 3277145) (lf 3277145)))))) (node (node (node (node (node (lf 548869) (lf 3440987) (lf 7674674284960909033504) (lf 548869)) (node (lf 10805829777) (lf 810734801861902366) (lf 10805829777) (lf 10805829777)) (node (lf 11953940559313576148996) (lf 1144027563506401358) (lf 11953940559313576148996) (lf 11953940559313576148996)) (node (lf 57731273498697) (lf 6493920523659648335884) (lf 57731273498697) (lf 57731273498697))) (node (node (lf 9597722763) (lf 918821194462494750) (lf 122058407657532) (lf 9597722763)) (node (lf 12550774955) (lf 8265060173910305767468) (lf 12550774955) (lf 12550774955)) (node (lf 114912724082885) (lf 139646433362020) (lf 114912724082885) (lf 114912724082885)) (node (lf 8523735087) (lf 6936651389728249266190) (lf 8523735087) (lf 8523735087))) (node (node (lf 1812127763) (lf 1008908580038639674) (lf 1812127763) (lf 1812127763)) (node (lf 62125695672337) (lf 1035923579323858990) (lf 62125695672337) (lf 62125695672337)) (node (lf 6107619411) (lf 1022425976996937748) (lf 6107619411) (lf 6107619411)) (node (lf 13872496543863466164312) (lf 999883789603913748) (lf 13872496543863466164312) (lf 13872496543863466164312))) (node (node (lf 837756402512576650) (lf 138547391594586) (lf 837756402512576650) (lf 837756402512576650)) (node (lf 1515689) (lf 102262635184186) (lf 1515689) (lf 1515689)) (node (lf 8389402715) (lf 124805576114212) (lf 8389402715) (lf 8389402715)) (node (lf 3178789) (lf 846759197478977558) (lf 3178789) (lf 3178789)))) (node (node (node (lf 1335435) (lf 3359083) (lf 7674728328156437577760) (lf 1335435)) (node (lf 99517413531813) (lf 927828390697353246) (lf 99517413531813) (lf 99517413531813)) (node (lf 127007486173379) (lf 117655798054998) (lf 127007486173379) (lf 127007486173379)) (node (lf 15638003880) (lf 6936669403027247153164) (lf 15638003880) (lf 15638003880))) (node (node (lf 112711552868493) (lf 1144001175697211422) (lf 1044957172629045318) (lf 112711552868493)) (node (lf 97318390292645) (lf 1008900881242652716) (lf 97318390292645) (lf 97318390292645)) (node (lf 12322920481182758551622) (lf 1130488178260787212) (lf 12322920481182758551622) (lf 12322920481182758551622)) (node (lf 958515) (lf 6125039686479826386958) (lf 958515) (lf 958515))) (node (node (lf 12147957909) (lf 112159112331340) (lf 12147957909) (lf 12147957909)) (node (lf 3959840787) (lf 9298077846437966217268) (lf 3959840787) (lf 3959840787)) (node (lf 134154915823812) (lf 124809469149206) (lf 134154915823812) (lf 134154915823812)) (node (lf 1720444884832141422) (lf 8560027921910960783380) (lf 1720444884832141422) (lf 1720444884832141422))) (node (node (lf 2214764557) (lf 126452763508836) (lf 2214764557) (lf 2214764557)) (node (lf 1126002723126591642) (lf 9372080998813587701818) (lf 1126002723126591642) (lf 1126002723126591642)) (node (lf 122609976598687) (lf 936845486160740400) (lf 122609976598687) (lf 122609976598687)) (node (lf 3375413) (lf 6936696432321592819738) (lf 3375413) (lf 3375413)))) (node (node (node (lf 188423) (lf 3408249) (lf 7674674287159932289060) (lf 188423)) (node (lf 15503581351) (lf 9298167906335885885470) (lf 15503581351) (lf 15503581351)) (node (lf 5973352521) (lf 1144037459110920282) (lf 5973352521) (lf 5973352521)) (node (lf 2056431) (lf 8560009903114404757516) (lf 2056431) (lf 2056431))) (node (node (lf 113811198713999) (lf 1144008871808172039) (lf 113811198713999) (lf 113811198713999)) (node (lf 6936768500368374268044) (lf 9371756733043346669614) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 131405532684431) (lf 1022399588314824718) (lf 131405532684431) (lf 131405532684431)) (node (lf 2023603) (lf 792711603903922190) (lf 2023603) (lf 2023603))) (node (node (lf 7895918115861830975622) (lf 113258758275150) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 64324987297813) (lf 1144013269855060020) (lf 64324987297813) (lf 64324987297813)) (node (lf 122610110881943) (lf 1022431474957811738) (lf 122610110881943) (lf 122610110881943)) (node (lf 3260675) (lf 1044916484390240276) (lf 3260675) (lf 3260675))) (node (node (lf 34636831121423) (lf 138546787516421) (lf 34636831121423) (lf 34636831121423)) (node (lf 139100906021037) (lf 1008918474234003532) (lf 139100906021037) (lf 139100906021037)) (node (lf 15101321425) (lf 1044959920737026108) (lf 15101321425) (lf 15101321425)) (node (lf 3309887) (lf 846761396502233114) (lf 3309887) (lf 3309887)))) (node (node (node (lf 1384583) (lf 3441023) (lf 8560118009296671146032) (lf 1384583)) (node (lf 15637749927) (lf 6862999537914772619308) (lf 15637749927) (lf 15637749927)) (node (lf 6107553867) (lf 1035951066443448416) (lf 6107553867) (lf 6107553867)) (node (lf 7315693613) (lf 999902480764993548) (lf 7315693613) (lf 7315693613))) (node (node (lf 5435957261) (lf 1144009971319816197) (lf 5435957261) (lf 5435957261)) (node (lf 91277957943850287122169870) (lf 963865985285799982) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 101553901283135817486237712) (lf 1130512367651176462) (lf 101553901283135817486237712) (lf 101553901283135817486237712)) (node (lf 2007221) (lf 8560181040999756775438) (lf 2007221) (lf 2007221))) (node (node (lf 10805780629) (lf 1135024762768031830) (lf 10805780629) (lf 10805780629)) (node (lf 12416508055) (lf 918836586081779770) (lf 12416508055) (lf 12416508055)) (node (lf 66526963769431) (lf 1022420480244023328) (lf 66526963769431) (lf 66526963769431)) (node (lf 3260687) (lf 720658407912374294) (lf 3260687) (lf 3260687))) (node (node (lf 122606218076303) (lf 7600833264370896437278) (lf 122606218076303) (lf 122606218076303)) (node (lf 1548449) (lf 9298122896727891165262) (lf 1548449) (lf 1548449)) (node (lf 107598678058756990325784612) (lf 1044959921408114758) (lf 107598678058756990325784612) (lf 107598678058756990325784612)) (node (lf 3490127) (lf 6936714450018637217824) (lf 3490127) (lf 3490127))))) (node (node (node (node (lf 286731) (lf 3318163) (lf 846764695037116448) (lf 286731)) (node (lf 1008894837821472912) (lf 837756398149779486) (lf 1008894837821472912) (lf 1008894837821472912)) (node (lf 13758963909) (lf 1008923970718351446) (lf 13758963909) (lf 13758963909)) (node (lf 66527500754985) (lf 7305577262904345001996) (lf 66527500754985) (lf 66527500754985))) (node (node (lf 10403045515) (lf 86870479028254) (lf 8560226102284798001212) (lf 10403045515)) (node (lf 11745452171) (lf 9298086849239174463532) (lf 11745452171) (lf 11745452171)) (node (lf 114912724033677) (lf 1135033558256975974) (lf 114912724033677) (lf 114912724033677)) (node (lf 16040911023) (lf 7969669057857863204878) (lf 16040911023) (lf 16040911023))) (node (node (lf 14161191059) (lf 102262098051079) (lf 14161191059) (lf 14161191059)) (node (lf 11216124826914660876304) (lf 1135002771931463726) (lf 11216124826914660876304) (lf 11216124826914660876304)) (node (lf 1761491) (lf 1044959918052671508) (lf 1761491) (lf 1761491)) (node (lf 1040507) (lf 6789122476433113088020) (lf 1040507) (lf 1040507))) (node (node (lf 102264984453258) (lf 123154228609120) (lf 102264984453258) (lf 102264984453258)) (node (lf 34638710399003) (lf 8486511182484352008250) (lf 34638710399003) (lf 34638710399003)) (node (lf 1024091) (lf 124809469263908) (lf 1024091) (lf 1024091)) (node (lf 3309863) (lf 122055857520662) (lf 3309863) (lf 3309863)))) (node (node (node (lf 1597603) (lf 3375473) (lf 8560181050895361425440) (lf 1597603)) (node (lf 810742502000967812) (lf 963857188387471390) (lf 810742502000967812) (lf 810742502000967812)) (node (lf 8486430125394151096454) (lf 9298194958719975735382) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 909387) (lf 999883789067042828) (lf 909387) (lf 909387))) (node (node (lf 918828891447050372) (lf 918828890909671468) (lf 918828891447050372) (lf 918828891447050372)) (node (lf 95119232770189) (lf 9371954890327439704108) (lf 95119232770189) (lf 95119232770189)) (node (lf 12322920480632667160590) (lf 1022408384273760268) (lf 12322920480632667160590) (lf 12322920480632667160590)) (node (lf 811091) (lf 720654009865863182) (lf 811091) (lf 811091))) (node (node (lf 47830836371475) (lf 112159112429644) (lf 47830836371475) (lf 47830836371475)) (node (lf 12148170899) (lf 963869282344288308) (lf 12148170899) (lf 12148170899)) (node (lf 134154513055892) (lf 1130491477735243802) (lf 134154513055892) (lf 134154513055892)) (node (lf 14093884496544902529086) (lf 999895884231999508) (lf 14093884496544902529086) (lf 14093884496544902529086))) (node (node (lf 270349) (lf 8053882885) (lf 270349) (lf 270349)) (node (lf 68723570860085) (lf 9298086866831360507980) (lf 68723570860085) (lf 68723570860085)) (node (lf 1008928926440472734) (lf 138003608895536) (lf 1008928926440472734) (lf 1008928926440472734)) (node (lf 3227961) (lf 7969714100451206758426) (lf 3227961) (lf 3227961)))) (node (node (node (lf 1237127) (lf 3506553) (lf 8560136017098110894116) (lf 1237127)) (node (lf 3288670247) (lf 1134993975838277662) (lf 3288670247) (lf 3288670247)) (node (lf 14027399367) (lf 138546787418202) (lf 14027399367) (lf 14027399367)) (node (lf 1859755) (lf 7674584201973245181964) (lf 1859755) (lf 1859755))) (node (node (lf 6420178585566483398790) (lf 963865983540641799) (lf 6420178585566483398790) (lf 6420178585566483398790)) (node (lf 8707709974640019669132) (lf 837765196256067630) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 8781587041621250719886) (lf 1022405085873045518) (lf 8781587041621250719886) (lf 8781587041621250719886)) (node (lf 1859763) (lf 7305739393590442262542) (lf 1859763) (lf 1859763))) (node (node (lf 3825410071) (lf 1135020364117164039) (lf 3825410071) (lf 3825410071)) (node (lf 103915996995749) (lf 1008905280631341108) (lf 103915996995749) (lf 103915996995749)) (node (lf 122609976631447) (lf 124809469181978) (lf 122609976631447) (lf 122609976631447)) (node (lf 3514795) (lf 999917874464882708) (lf 3514795) (lf 3514795))) (node (node (lf 34636696838159) (lf 139646433361925) (lf 34636696838159) (lf 34636696838159)) (node (lf 139100905971885) (lf 1035940071327170636) (lf 139100905971885) (lf 139100905971885)) (node (lf 123709622460577) (lf 124809065988158) (lf 123709622460577) (lf 123709622460577)) (node (lf 3195205) (lf 8560136011600552755226) (lf 3195205) (lf 3195205)))) (node (node (node (lf 1384581) (lf 86870478536709) (lf 122057602351152) (lf 1384581)) (node (lf 12416589993) (lf 8264952087519248678956) (lf 12416589993) (lf 12416589993)) (node (lf 13893214411) (lf 1144037459110953056) (lf 13893214411) (lf 13893214411)) (node (lf 16980484301) (lf 1044912086343729164) (lf 16980484301) (lf 16980484301))) (node (node (lf 9731956877) (lf 1008905281503756340) (lf 9731956877) (lf 9731956877)) (node (lf 96218744414351) (lf 1008901980485795886) (lf 96218744414351) (lf 96218744414351)) (node (lf 114912858316945) (lf 1022435872199081998) (lf 114912858316945) (lf 114912858316945)) (node (lf 8121147479) (lf 6789077440436839301140) (lf 8121147479) (lf 8121147479))) (node (node (lf 14563942553) (lf 123151745499143) (lf 14563942553) (lf 14563942553)) (node (lf 135252279705750) (lf 927843785336537146) (lf 135252279705750) (lf 135252279705750)) (node (lf 12691792317210438467608) (lf 1022424878290599968) (lf 12691792317210438467608) (lf 12691792317210438467608)) (node (lf 3227925) (lf 999887088273063958) (lf 3227925) (lf 3227925))) (node (node (lf 999887088878043286) (lf 774706004842872862) (lf 999887088878043286) (lf 999887088878043286)) (node (lf 1450145) (lf 113257214591054) (lf 1450145) (lf 1450145)) (node (lf 108203214782563847118798918) (lf 1044959922079203408) (lf 108203214782563847118798918) (lf 108203214782563847118798918)) (node (lf 3342673) (lf 999889287967440928) (lf 3342673) (lf 3342673))))) (node (node (node (node (lf 1138821) (lf 3424613) (lf 999902482107170848) (lf 1138821)) (node (lf 12013838499) (lf 837756400163045406) (lf 12013838499) (lf 12013838499)) (node (lf 56630687899719) (lf 117655797973078) (lf 56630687899719) (lf 56630687899719)) (node (lf 66527500738601) (lf 8559955859918876213260) (lf 66527500738601) (lf 66527500738601))) (node (node (lf 13624369291) (lf 1035914784774340638) (lf 122059078811710) (lf 13624369291)) (node (lf 1417261) (lf 9298122878036193493036) (lf 1417261) (lf 1417261)) (node (lf 936861435992506508) (lf 9372081023002843512934) (lf 936861435992506508) (lf 936861435992506508)) (node (lf 62129722695761) (lf 6493947546356924235790) (lf 62129722695761) (lf 62129722695761))) (node (node (lf 12013756563) (lf 1144016568860000314) (lf 12013756563) (lf 12013756563)) (node (lf 11879686313) (lf 837768492777685044) (lf 11879686313) (lf 11879686313)) (node (lf 14430134419) (lf 1130491477466808342) (lf 14430134419) (lf 14430134419)) (node (lf 2089211) (lf 7674566191972782178324) (lf 2089211) (lf 2089211))) (node (node (lf 4093911067) (lf 123152819290119) (lf 4093911067) (lf 4093911067)) (node (lf 94905178115550791936065562) (lf 9371954898024021098554) (lf 94905178115550791936065562) (lf 94905178115550791936065562)) (node (lf 1024077) (lf 124805710331942) (lf 1024077) (lf 1024077)) (node (lf 3457325) (lf 999913476552523798) (lf 3457325) (lf 3457325)))) (node (node (node (lf 303109) (lf 3482023) (lf 999917875270189088) (lf 303109)) (node (lf 88859811084653856798556166) (lf 86868130218014) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 1646665) (lf 1135024762164019286) (lf 1646665) (lf 1646665)) (node (lf 614443) (lf 6789122472035066576908) (lf 614443) (lf 614443))) (node (node (lf 25840603750411) (lf 94564711235591) (lf 25840603750411) (lf 25840603750411)) (node (lf 130304007577765) (lf 1144008871808729132) (lf 130304007577765) (lf 130304007577765)) (node (lf 114912858267791) (lf 124803965501452) (lf 114912858267791) (lf 114912858267791)) (node (lf 2023669) (lf 999887087736193038) (lf 2023669) (lf 2023669))) (node (node (lf 10256777031044749778950) (lf 1135019265209892940) (lf 10256777031044749778950) (lf 10256777031044749778950)) (node (lf 12550824099) (lf 9298122882434240004148) (lf 12550824099) (lf 12550824099)) (node (lf 48934106488855) (lf 1130500273828397082) (lf 48934106488855) (lf 48934106488855)) (node (lf 1148555360443678942) (lf 8560117993903508357140) (lf 1148555360443678942) (lf 1148555360443678942))) (node (node (lf 499733) (lf 138547525812324) (lf 499733) (lf 499733)) (node (lf 4094074925) (lf 1008918473160212556) (lf 4094074925) (lf 4094074925)) (node (lf 1843297) (lf 124809469427768) (lf 1843297) (lf 1843297)) (node (lf 3359035) (lf 999890387076431898) (lf 3359035) (lf 3359035)))) (node (node (node (lf 204807) (lf 3391869) (lf 6789194543922755797030) (lf 204807)) (node (lf 3825541157) (lf 1144001175227334686) (lf 3825541157) (lf 3825541157)) (node (lf 14564270277) (lf 1135033558256894042) (lf 14564270277) (lf 14564270277)) (node (lf 9224444023323630321834) (lf 792710504392294412) (lf 9224444023323630321834) (lf 9224444023323630321834))) (node (node (lf 7600842271574514024582) (lf 1008901982968873006) (lf 7600842271574514024582) (lf 7600842271574514024582)) (node (lf 34637904994347) (lf 8265060175009817395246) (lf 34637904994347) (lf 34637904994347)) (node (lf 1712209) (lf 1022408384407977998) (lf 1712209) (lf 1712209)) (node (lf 8389599349) (lf 999902480899211278) (lf 8389599349) (lf 8389599349))) (node (node (lf 5972893717) (lf 1008923970718318599) (lf 5972893717) (lf 5972893717)) (node (lf 101716973625493) (lf 1135006070466281524) (lf 101716973625493) (lf 101716973625493)) (node (lf 9076798002144061571270) (lf 1130493677161185312) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 3227913) (lf 6936669408524805292054) (lf 3227913) (lf 3227913))) (node (node (lf 88521357615255) (lf 138546787581957) (lf 88521357615255) (lf 88521357615255)) (node (lf 69823216705567) (lf 1144026463994675276) (lf 69823216705567) (lf 69823216705567)) (node (lf 827491) (lf 1022425980218163268) (lf 827491) (lf 827491)) (node (lf 3342661) (lf 1044919782925123610) (lf 3342661) (lf 3342661)))) (node (node (node (lf 1646737) (lf 126452897726469) (lf 7674692312553558081592) (lf 1646737)) (node (lf 1400875) (lf 7600896322462261133356) (lf 1400875) (lf 1400875)) (node (lf 13893197963) (lf 1135030259722092640) (lf 13893197963) (lf 13893197963)) (node (lf 7584211047) (lf 5903624714399380570126) (lf 7584211047) (lf 7584211047))) (node (node (lf 10805715085) (lf 1135006071070359604) (lf 10805715085) (lf 10805715085)) (node (lf 1071953480082866318) (lf 1135002771931217966) (lf 1071953480082866318) (lf 1071953480082866318)) (node (lf 123709085556881) (lf 1022399588717477908) (lf 123709085556881) (lf 123709085556881)) (node (lf 17114783975) (lf 5903651739295679725588) (lf 17114783975) (lf 17114783975))) (node (node (lf 3959676955) (lf 126452763508826) (lf 3959676955) (lf 3959676955)) (node (lf 1515577) (lf 963872581550260282) (lf 1515577) (lf 1515577)) (node (lf 14564384969) (lf 1130517866417356832) (lf 14564384969) (lf 14564384969)) (node (lf 3227927) (lf 6789194535126662774806) (lf 3227927) (lf 3227927))) (node (node (lf 1318945) (lf 9297942726354516951070) (lf 1318945) (lf 1318945)) (node (lf 13356277955) (lf 1008919573745631310) (lf 13356277955) (lf 13356277955)) (node (lf 131407143297191) (lf 127558584352872) (lf 131407143297191) (lf 131407143297191)) (node (lf 3490135) (lf 8560036935707285307424) (lf 3490135) (lf 3490135))))) (node (node (node (node (lf 1204359) (lf 3408231) (lf 936836688792502304) (lf 1204359)) (node (lf 55528894341157) (lf 918821191442595870) (lf 55528894341157) (lf 55528894341157)) (node (lf 98531217821732469624815622) (lf 8486511197877514797142) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 15638249640) (lf 8559964867118130970636) (lf 15638249640) (lf 15638249640))) (node (node (lf 5167751181) (lf 1134993975837704197) (lf 127558247841854) (lf 5167751181)) (node (lf 33538124849165) (lf 94565516918828) (lf 33538124849165) (lf 33538124849165)) (node (lf 1062963875027648652) (lf 1022395190134030348) (lf 1062963875027648652) (lf 1062963875027648652)) (node (lf 13577312605488510795824) (lf 7674539167076483022862) (lf 13577312605488510795824) (lf 13577312605488510795824))) (node (node (lf 3556974613) (lf 112159112249420) (lf 3556974613) (lf 3556974613)) (node (lf 3959857203) (lf 7600977391653600460852) (lf 3959857203) (lf 3959857203)) (node (lf 16443449541) (lf 1130500273559961622) (lf 16443449541) (lf 16443449541)) (node (lf 16980549821) (lf 6493992585651732906004) (lf 16980549821) (lf 16980549821))) (node (node (lf 221205) (lf 1135030260326170720) (lf 221205) (lf 221205)) (node (lf 1126003273486450858) (lf 1135009369001164858) (lf 1126003273486450858) (lf 1126003273486450858)) (node (lf 140202833862863) (lf 846773493613166640) (lf 140202833862863) (lf 140202833862863)) (node (lf 3211569) (lf 6051252716781923729434) (lf 3211569) (lf 3211569)))) (node (node (node (lf 1351813) (lf 3473779) (lf 6936768495413189017636) (lf 1351813)) (node (lf 15503532199) (lf 1144001175227154462) (lf 15503532199) (lf 15503532199)) (node (lf 7047028807) (lf 1035951066443415642) (lf 7047028807) (lf 7047028807)) (node (lf 2056429) (lf 7305631306099873546252) (lf 2056429) (lf 2056429))) (node (node (lf 81605370723237347941498886) (lf 94566926450732) (lf 81605370723237347941498886) (lf 81605370723237347941498886)) (node (lf 103915460010125) (lf 7896017207143898185774) (lf 103915460010125) (lf 103915460010125)) (node (lf 122609439695047) (lf 1022435872064864268) (lf 122609439695047) (lf 122609439695047)) (node (lf 2007219) (lf 999889286759481358) (lf 2007219) (lf 2007219))) (node (node (lf 10671546515) (lf 1008919575289135182) (lf 10671546515) (lf 10671546515)) (node (lf 33538930286629) (lf 1035926877187555380) (lf 33538930286629) (lf 33538930286629)) (node (lf 12618104419007622332438) (lf 137999044558874) (lf 12618104419007622332438) (lf 12618104419007622332438)) (node (lf 17047716064) (lf 999902481301864468) (lf 17047716064) (lf 17047716064))) (node (node (lf 18144022454287) (lf 126451891093509) (lf 18144022454287) (lf 18144022454287)) (node (lf 12685107381) (lf 1135019264605634636) (lf 12685107381) (lf 12685107381)) (node (lf 53332287299617) (lf 1022425979681292348) (lf 53332287299617) (lf 53332287299617)) (node (lf 3506491) (lf 999895884634652698) (lf 3506491) (lf 3506491)))) (node (node (node (lf 598033) (lf 3539325) (lf 999902482509824038) (lf 598033)) (node (lf 7046897705) (lf 783720899202629676) (lf 7046897705) (lf 7046897705)) (node (lf 15638143177) (lf 139646433362010) (lf 15638143177) (lf 15638143177)) (node (lf 7584194637) (lf 7674674273965792755724) (lf 7584194637) (lf 7584194637))) (node (node (lf 3288473615) (lf 95665028186119) (lf 3288473615) (lf 3288473615)) (node (lf 34637904994319) (lf 9298086850338686091310) (lf 34637904994319) (lf 34637904994319)) (node (lf 62128917192783) (lf 1022420479036063758) (lf 62128917192783) (lf 62128917192783)) (node (lf 8389566517) (lf 122055320649742) (lf 8389566517) (lf 8389566517))) (node (node (lf 10268893333) (lf 117656670568534) (lf 10268893333) (lf 10268893333)) (node (lf 9002857885867424759956) (lf 9372080995515052818484) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 9076798002144061472918) (lf 1130500274231050272) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 3195149) (lf 8559982887014198624278) (lf 3195149) (lf 3195149))) (node (node (lf 122606352326807) (lf 1144052852273938437) (lf 122606352326807) (lf 122606352326807)) (node (lf 12685090977) (lf 1135019264605814860) (lf 12685090977) (lf 12685090977)) (node (lf 1859747) (lf 1022431477910601798) (lf 1859747) (lf 1859747)) (node (lf 3293511) (lf 999917874867535898) (lf 3293511) (lf 3293511)))) (node (node (node (lf 7379454317793767374980) (lf 774706006252159006) (lf 1044936275599540280) (lf 7379454317793767374980)) (node (lf 3959775267) (lf 837764096744439852) (lf 3959775267) (lf 3959775267)) (node (lf 5436448837) (lf 126451891093604) (lf 5436448837) (lf 5436448837)) (node (lf 8523735143) (lf 8559955861018387841038) (lf 8523735143) (lf 8523735143))) (node (node (lf 14027202705) (lf 102260621656069) (lf 14027202705) (lf 14027202705)) (node (lf 62125695688749) (lf 1008901981559586862) (lf 62125695688749) (lf 62125695688749)) (node (lf 1008921229322190992) (lf 1130491477332590612) (lf 1008921229322190992) (lf 1008921229322190992)) (node (lf 2023655) (lf 693635710636474388) (lf 2023655) (lf 2023655))) (node (node (lf 50031738740763) (lf 8053800965) (lf 50031738740763) (lf 50031738740763)) (node (lf 11511308765289616048152) (lf 1008908577555562554) (lf 11511308765289616048152) (lf 11511308765289616048152)) (node (lf 15101272217) (lf 138003608764448) (lf 15101272217) (lf 15101272217)) (node (lf 3408159) (lf 7674674279463350894614) (lf 3408159) (lf 3408159))) (node (node (lf 6509830169) (lf 810734800385507358) (lf 6509830169) (lf 6509830169)) (node (lf 14161600707) (lf 1135020364117344334) (lf 14161600707) (lf 14161600707)) (node (lf 9076870067985174806694) (lf 7674485122781442850828) (lf 9076870067985174806694) (lf 9076870067985174806694)) (node (lf 3293529) (lf 7969786161343779700768) (lf 3293529) (lf 3293529)))))) (node (node (node (node (node (lf 90119) (lf 3473755) (lf 7969822190140798730272) (lf 90119)) (node (lf 15100813471) (lf 810734802398773278) (lf 15100813471) (lf 15100813471)) (node (lf 11953940561512800755716) (lf 1135020364117508174) (lf 11953940561512800755716) (lf 11953940561512800755716)) (node (lf 66528037642343) (lf 6789068428839538032652) (lf 66528037642343) (lf 66528037642343))) (node (node (lf 10403029131) (lf 927828393717252126) (lf 1044938474622795836) (lf 10403029131)) (node (lf 11611234443) (lf 9298077842039919706156) (lf 11611234443) (lf 11611234443)) (node (lf 114912724082829) (lf 138546787582052) (lf 114912724082829) (lf 114912724082829)) (node (lf 7449731119) (lf 675618013592076302) (lf 7449731119) (lf 7449731119))) (node (node (lf 10134659219) (lf 1008908580172857402) (lf 10134659219) (lf 10134659219)) (node (lf 11215841098488869093392) (lf 9298194936729743179822) (lf 11215841098488869093392) (lf 11215841098488869093392)) (node (lf 5839151171) (lf 1022431474555158548) (lf 5839151171) (lf 5839151171)) (node (lf 13872496543863466164280) (lf 8559982885914686996500) (lf 13872496543863466164280) (lf 13872496543863466164280))) (node (node (lf 86871821664394) (lf 138547525812314) (lf 86871821664394) (lf 86871821664394)) (node (lf 1515673) (lf 1135009369000984634) (lf 1515673) (lf 1515673)) (node (lf 794715) (lf 1022425978070679588) (lf 794715) (lf 794715)) (node (lf 3227941) (lf 999902481436082198) (lf 3227941) (lf 3227941)))) (node (node (node (lf 1597579) (lf 3391851) (lf 7969876233336327274528) (lf 1597579)) (node (lf 6641602578041397330052) (lf 8265069173412979130398) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 127008023044291) (lf 1135024762163855446) (lf 127008023044291) (lf 127008023044291)) (node (lf 909421) (lf 693631312589963276) (lf 909421) (lf 909421))) (node (node (lf 774698310208405636) (lf 1144001175831429150) (lf 999917878491414608) (lf 774698310208405636)) (node (lf 103915728511147) (lf 1008900882047959084) (lf 103915728511147) (lf 103915728511147)) (node (lf 100949364581849158054887438) (lf 1022405085738827788) (lf 100949364581849158054887438) (lf 100949364581849158054887438)) (node (lf 974947) (lf 6493974567954688507918) (lf 974947) (lf 974947))) (node (node (lf 810731505810817156) (lf 112159246549068) (lf 810731505810817156) (lf 810731505810817156)) (node (lf 1482931) (lf 8265069185507607035956) (lf 1482931) (lf 1482931)) (node (lf 118761350267028) (lf 138003608682518) (lf 118761350267028) (lf 118761350267028)) (node (lf 14093884496544902529086) (lf 6936768486617095995412) (lf 14093884496544902529086) (lf 14093884496544902529086))) (node (node (lf 4093911061) (lf 126452897726564) (lf 4093911061) (lf 4093911061)) (node (lf 1548349) (lf 927853679464792140) (lf 1548349) (lf 1548349)) (node (lf 140202699579551) (lf 1022431476434206768) (lf 140202699579551) (lf 140202699579551)) (node (lf 3424565) (lf 720660606935629850) (lf 3424565) (lf 3424565)))) (node (node (node (lf 319495) (lf 3424633) (lf 8560118002699601379364) (lf 319495)) (node (lf 8486285992611741450374) (lf 9371954882630858309662) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 7047094345) (lf 126450683117658) (lf 7047094345) (lf 7047094345)) (node (lf 1958091) (lf 6493992581253686394892) (lf 1958091) (lf 1958091))) (node (node (lf 96217938911371) (lf 918829990421299246) (lf 96217938911371) (lf 96217938911371)) (node (lf 8707709976289488486564) (lf 837765194242801710) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 131406606491791) (lf 1130485979371716622) (lf 131406606491791) (lf 131406606491791)) (node (lf 2056419) (lf 7674638246268285353998) (lf 2056419) (lf 2056419))) (node (node (lf 1253401) (lf 113258758340686) (lf 1253401) (lf 1253401)) (node (lf 93091568025198314593337380) (lf 1008905279289163828) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 119311441649815) (lf 1130517866014703642) (lf 119311441649815) (lf 119311441649815)) (node (lf 3293443) (lf 7674728321559367811092) (lf 3293443) (lf 3293443))) (node (node (lf 17044242358287) (lf 138547391594608) (lf 17044242358287) (lf 17044242358287)) (node (lf 12685058221) (lf 1008918474770874444) (lf 12685058221) (lf 12685058221)) (node (lf 123710025113761) (lf 124807723647038) (lf 123710025113761) (lf 123710025113761)) (node (lf 3350935) (lf 7674692296060883664922) (lf 3350935) (lf 3350935)))) (node (node (node (lf 1646727) (lf 3473791) (lf 7231970450385677025328) (lf 1646727)) (node (lf 11879653541) (lf 7600869300864496861228) (lf 11879653541) (lf 11879653541)) (node (lf 5302214667) (lf 123152819322976) (lf 5302214667) (lf 5302214667)) (node (lf 8389501005) (lf 8560136003903971360780) (lf 8389501005) (lf 8389501005))) (node (node (lf 3288604689) (lf 1144009971790233646) (lf 3288604689) (lf 3288604689)) (node (lf 91277957943849737030778894) (lf 963865985822670894) (lf 91277957943849737030778894) (lf 91277957943849737030778894)) (node (lf 101553901350691461298454544) (lf 936826794463068174) (lf 101553901350691461298454544) (lf 101553901350691461298454544)) (node (lf 2023543) (lf 999913476015652878) (lf 2023543) (lf 2023543))) (node (node (lf 12416393365) (lf 1135024762163740679) (lf 12416393365) (lf 12416393365)) (node (lf 16577257623) (lf 9298077849736501100602) (lf 16577257623) (lf 16577257623)) (node (lf 53332287348761) (lf 1130506871300915232) (lf 53332287348761) (lf 53332287348761)) (node (lf 3293455) (lf 7305631311597431685142) (lf 3293455) (lf 3293455))) (node (node (lf 122606218043535) (lf 7895981169550786134046) (lf 122606218043535) (lf 122606218043535)) (node (lf 12416589985) (lf 1008919572671840334) (lf 12416589985) (lf 12416589985)) (node (lf 107598678076771388835266596) (lf 1022435876628267088) (lf 107598678076771388835266596) (lf 107598678076771388835266596)) (node (lf 3178833) (lf 738678303980027936) (lf 3178833) (lf 3178833))))) (node (node (node (node (lf 286739) (lf 3514795) (lf 7305757417884556427296) (lf 286739)) (node (lf 2617548835) (lf 8264979101420431556638) (lf 2617548835) (lf 2617548835)) (node (lf 918844288368394372) (lf 117654455795798) (lf 918844288368394372) (lf 918844288368394372)) (node (lf 66528037642341) (lf 7674512144379207122956) (lf 66528037642341) (lf 66528037642341))) (node (node (lf 11476787339) (lf 1008893186875850782) (lf 999917877149237308) (lf 11476787339)) (node (lf 12550758563) (lf 9371873825534146887724) (lf 12550758563) (lf 12550758563)) (node (lf 130306155323533) (lf 1144040757645934694) (lf 130306155323533) (lf 130306155323533)) (node (lf 17114718415) (lf 999881590177972238) (lf 17114718415) (lf 17114718415))) (node (node (lf 10403111059) (lf 102263507845178) (lf 10403111059) (lf 10403111059)) (node (lf 11879702701) (lf 1144009971320422446) (lf 11879702701) (lf 11879702701)) (node (lf 1728707) (lf 1022401787874983958) (lf 1728707) (lf 1728707)) (node (lf 1007707) (lf 6936696429023057936404) (lf 1007707) (lf 1007707))) (node (node (lf 837756402512576650) (lf 123154362826848) (lf 837756402512576650) (lf 837756402512576650)) (node (lf 94905178124558541550665770) (lf 1008908578629353530) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (node (lf 8389402701) (lf 1044959919126413348) (lf 8389402701) (lf 8389402701)) (node (lf 3375405) (lf 1044917583901868054) (lf 3375405) (lf 3375405)))) (node (node (node (lf 7158066364012550996100) (lf 3408241) (lf 7969930276531855818784) (lf 7158066364012550996100)) (node (lf 810742502202318980) (lf 963857189729648670) (lf 810742502202318980) (lf 810742502202318980)) (node (lf 8486466154191170060422) (lf 117655798153302) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 909355) (lf 8559982881516640485388) (lf 909355) (lf 909355))) (node (node (lf 918828891648401540) (lf 963864887183458348) (lf 918828891648401540) (lf 918828891648401540)) (node (lf 103915460059277) (lf 1135001672419672108) (lf 103915460059277) (lf 103915460059277)) (node (lf 122609573945547) (lf 1022413881831981068) (lf 122609573945547) (lf 122609573945547)) (node (lf 811059) (lf 7305631307199385174030) (lf 811059) (lf 811059))) (node (node (lf 10256524826167014998022) (lf 112157702848519) (lf 10256524826167014998022) (lf 10256524826167014998022)) (node (lf 1532083) (lf 8265105214304626065460) (lf 1532083) (lf 1532083)) (node (lf 134154915709076) (lf 1022407285701640218) (lf 134154915709076) (lf 134154915709076)) (node (lf 17114783983) (lf 6936804515414115024916) (lf 17114783983) (lf 17114783983))) (node (node (lf 499745) (lf 8926462052) (lf 499745) (lf 499745)) (node (lf 4094124077) (lf 963882476483821644) (lf 4094124077) (lf 4094124077)) (node (lf 1144037465621446814) (lf 1044959919931719728) (lf 1144037465621446814) (lf 1144037465621446814)) (node (lf 3277113) (lf 999887088541499418) (lf 3277113) (lf 3277113)))) (node (node (node (lf 1368199) (lf 3187075) (lf 936838887815757860) (lf 1368199)) (node (lf 3825541159) (lf 1035914783767707678) (lf 3825541159) (lf 3825541159)) (node (lf 14564270279) (lf 139646433263706) (lf 14564270279) (lf 14564270279)) (node (lf 2056395) (lf 999889286625263628) (lf 2056395) (lf 2056395))) (node (node (lf 7600770206283894702214) (lf 95666437832750) (lf 7600770206283894702214) (lf 7600770206283894702214)) (node (lf 8707709976289488437388) (lf 9297996778346138517550) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 8781650092566125297806) (lf 1130491476929937422) (lf 8781650092566125297806) (lf 8781650092566125297806)) (node (lf 1728691) (lf 7674674275065304383502) (lf 1728691) (lf 1728691))) (node (node (lf 5972893719) (lf 1144027563506122757) (lf 5972893719) (lf 5972893719)) (node (lf 103915996995733) (lf 9298167918430513791028) (lf 103915996995733) (lf 103915996995733)) (node (lf 135804653068487) (lf 138003608715290) (lf 135804653068487) (lf 135804653068487)) (node (lf 3383707) (lf 5903651740395191353366) (lf 3383707) (lf 3383707))) (node (node (lf 10551816850933027127318) (lf 139646903238768) (lf 10551816850933027127318) (lf 10551816850933027127318)) (node (lf 1135011022429913260) (lf 112157703045196) (lf 1135011022429913260) (lf 1135011022429913260)) (node (lf 15101272225) (lf 15235530814) (lf 15101272225) (lf 15101272225)) (node (lf 3227973) (lf 936833390257618970) (lf 3227973) (lf 3227973)))) (node (node (node (lf 1646725) (lf 98964972404743) (lf 7969930285327948841008) (lf 1646725)) (node (lf 15637815465) (lf 810742498443296812) (lf 15637815465) (lf 15637815465)) (node (lf 13758980291) (lf 1035951067114553440) (lf 13758980291) (lf 13758980291)) (node (lf 16980484269) (lf 999917873928011788) (lf 16980484269) (lf 16980484269))) (node (node (lf 10805715087) (lf 98964972798004) (lf 10805715087) (lf 10805715087)) (node (lf 131403384938639) (lf 95664223240238) (lf 131403384938639) (lf 131403384938639)) (node (lf 123709085573321) (lf 124809469083662) (lf 123709085573321) (lf 123709085573321)) (node (lf 8523800679) (lf 7674521155976508391444) (lf 8523800679) (lf 8523800679))) (node (node (lf 14564139161) (lf 123154362794074) (lf 14564139161) (lf 14564139161)) (node (lf 1107986675349635222) (lf 9298086856935755857978) (lf 1107986675349635222) (lf 1107986675349635222)) (node (lf 12691900403601495359512) (lf 1022425977802244128) (lf 12691900403601495359512) (lf 12691900403601495359512)) (node (lf 3293461) (lf 8560009908611962896406) (lf 3293461) (lf 3293461))) (node (node (lf 999887088878043278) (lf 9297933719155262193694) (lf 999887088878043278) (lf 999887088878043278)) (node (lf 103366442483872) (lf 113257751461966) (lf 103366442483872) (lf 103366442483872)) (node (lf 108203214782563847118798886) (lf 124809469689944) (lf 108203214782563847118798886) (lf 108203214782563847118798886)) (node (lf 3359063) (lf 8560027928508030550048) (lf 3359063) (lf 3359063))))) (node (node (node (node (lf 1204357) (lf 3457381) (lf 8560136014899087638560) (lf 1204357)) (node (lf 11476983971) (lf 9297996769550045495326) (lf 11476983971) (lf 11476983971)) (node (lf 56630687948871) (lf 1135024762163773526) (lf 56630687948871) (lf 56630687948871)) (node (lf 66528037642313) (lf 5682272791614206427148) (lf 66528037642313) (lf 66528037642313))) (node (node (lf 7453250302387237781643) (lf 86870344990750) (lf 972891874627551294) (lf 7453250302387237781643)) (node (lf 26941055131685) (lf 9371909854331165917228) (lf 26941055131685) (lf 26941055131685)) (node (lf 8707800064226900869260) (lf 138546787582064) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 62129454063665) (lf 6789095451536813932558) (lf 62129454063665) (lf 62129454063665))) (node (node (lf 14161240211) (lf 927853682350473292) (lf 14161240211) (lf 14161240211)) (node (lf 11879686289) (lf 8264979113515059462196) (lf 11879686289) (lf 11879686289)) (node (lf 14564352197) (lf 1022407285433204758) (lf 14564352197) (lf 14564352197)) (node (lf 2056379) (lf 7969714097152671875092) (lf 2056379) (lf 2056379))) (node (node (lf 270363) (lf 123154362925152) (lf 270363) (lf 270363)) (node (lf 94905178124557991190806554) (lf 1035930175722520634) (lf 94905178124557991190806554) (lf 94905178124557991190806554)) (node (lf 123710025162959) (lf 1022431475763118118) (lf 123710025162959) (lf 123710025162959)) (node (lf 3522861) (lf 8560226081394077073430) (lf 3522861) (lf 3522861)))) (node (node (node (lf 565253) (lf 3539313) (lf 8560262115688654241824) (lf 565253)) (node (lf 10847144904496058220550) (lf 86868935524382) (lf 10847144904496058220550) (lf 10847144904496058220550)) (node (lf 4899528773) (lf 1144031961552978006) (lf 4899528773) (lf 4899528773)) (node (lf 109412288176133264657432618) (lf 6936696424625011425292) (lf 109412288176133264657432618) (lf 109412288176133264657432618))) (node (node (lf 43433863667727) (lf 1035922479140667399) (lf 43433863667727) (lf 43433863667727)) (node (lf 103915728511117) (lf 1135001672419835948) (lf 103915728511117) (lf 103915728511117)) (node (lf 131406606508239) (lf 1022424876948422668) (lf 131406606508239) (lf 131406606508239)) (node (lf 2056437) (lf 8560009904213916385294) (lf 2056437) (lf 2056437))) (node (node (lf 118207768879251) (lf 1144026464464650316) (lf 118207768879251) (lf 118207768879251)) (node (lf 12550824083) (lf 9371909858729212428340) (lf 12550824083) (lf 12550824083)) (node (lf 12618104419557713788998) (lf 1022418280818081818) (lf 12618104419557713788998) (lf 12618104419557713788998)) (node (lf 2089213) (lf 846758097967349780) (lf 2089213) (lf 2089213))) (node (node (lf 499725) (lf 139646903238756) (lf 499725) (lf 499725)) (node (lf 68723570810925) (lf 112156897656908) (lf 68723570810925) (lf 68723570810925)) (node (lf 6510288977) (lf 138003608961080) (lf 6510288977) (lf 6510288977)) (node (lf 3391803) (lf 6936768489915630878746) (lf 3391803) (lf 3391803)))) (node (node (node (lf 335879) (lf 3416479) (lf 999895885439959078) (lf 335879)) (node (lf 7046766629) (lf 1134993975838441502) (lf 7046766629) (lf 7046766629)) (node (lf 15638012101) (lf 1144040757645852762) (lf 15638012101) (lf 15638012101)) (node (lf 1941613) (lf 7674638245168773726220) (lf 1941613) (lf 1941613))) (node (node (lf 1187857) (lf 1008901980485435399) (lf 1187857) (lf 1187857)) (node (lf 26941189349391) (lf 9298077843139431333934) (lf 26941189349391) (lf 26941189349391)) (node (lf 53331750412365) (lf 1022413881966198798) (lf 53331750412365) (lf 53331750412365)) (node (lf 8121131109) (lf 8560136005003482988558) (lf 8121131109) (lf 8121131109))) (node (node (lf 3825475609) (lf 1008923973335646294) (lf 3825475609) (lf 3825475609)) (node (lf 103915996881045) (lf 1144013269855240244) (lf 103915996881045) (lf 103915996881045)) (node (lf 8191327264458147414166) (lf 1022408385615937568) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 3260681) (lf 693636810148102166) (lf 3260681) (lf 3260681))) (node (node (lf 88521357615247) (lf 138547391594616) (lf 88521357615247) (lf 88521357615247)) (node (lf 69823216607263) (lf 1035940071998275660) (lf 69823216607263) (lf 69823216607263)) (node (lf 843875) (lf 1022431477776384068) (lf 843875) (lf 843875)) (node (lf 3162439) (lf 8560181047596826542106) (lf 3162439) (lf 3162439)))) (node (node (node (lf 1384601) (lf 9060614149) (lf 8560136028093227171896) (lf 1384601)) (node (lf 3154485291) (lf 837764094731173932) (lf 3154485291) (lf 3154485291)) (node (lf 927853687049044106) (lf 1144037459111051360) (lf 927853687049044106) (lf 927853687049044106)) (node (lf 8523751535) (lf 6936642382528994508814) (lf 8523751535) (lf 8523751535))) (node (node (lf 11879456909) (lf 1144013270325116980) (lf 11879456909) (lf 11879456909)) (node (lf 1071953480082833550) (lf 1144009971320176686) (lf 1071953480082833550) (lf 1071953480082833550)) (node (lf 1008921229322191048) (lf 1022401787740766228) (lf 1008921229322191048) (lf 1008921229322191048)) (node (lf 17114783959) (lf 6493947549655459119124) (lf 17114783959) (lf 17114783959))) (node (node (lf 6107160603) (lf 126452897726554) (lf 6107160603) (lf 6107160603)) (node (lf 66524279119913) (lf 963872582892437562) (lf 66524279119913) (lf 66524279119913)) (node (lf 14564384921) (lf 1022435873407041568) (lf 14564384921) (lf 14564384921)) (node (lf 3277079) (lf 792716001950433302) (lf 3277079) (lf 3277079))) (node (node (lf 2214846489) (lf 6862999530218191224862) (lf 2214846489) (lf 2214846489)) (node (lf 13624713411) (lf 9298167932724164952142) (lf 13624713411) (lf 13624713411)) (node (lf 135805189808295) (lf 5460875833932270125068) (lf 135805189808295) (lf 135805189808295)) (node (lf 3178841) (lf 6789194540624220913696) (lf 3178841) (lf 3178841))))) (node (node (node (node (lf 1335431) (lf 3424615) (lf 972865486348337184) (lf 1335431)) (node (lf 88253503491431971867082756) (lf 8265060166213724373022) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 127007486189767) (lf 1008923971792142422) (lf 127007486189767) (lf 127007486189767)) (node (lf 128108541313192) (lf 5903651734897633214476) (lf 128108541313192) (lf 128108541313192))) (node (node (lf 81000834017446539126980612) (lf 1134993976442454046) (lf 1044957172494827588) (lf 81000834017446539126980612)) (node (lf 90673421238059478307651620) (lf 94566053789740) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (node (lf 1695823) (lf 1022398488668962828) (lf 1695823) (lf 1695823)) (node (lf 974965) (lf 7969687072256372719630) (lf 974965) (lf 974965))) (node (node (lf 10182836929063844724740) (lf 112159246467148) (lf 10182836929063844724740) (lf 10182836929063844724740)) (node (lf 3557187619) (lf 918833286070501428) (lf 3557187619) (lf 3557187619)) (node (lf 14564237461) (lf 1022425977131155478) (lf 14564237461) (lf 14564237461)) (node (lf 16980484285) (lf 6789140490831622602772) (lf 16980484285) (lf 16980484285))) (node (node (lf 4093861901) (lf 1135030260460388448) (lf 4093861901) (lf 4093861901)) (node (lf 1126003273486450842) (lf 1144016568390123578) (lf 1126003273486450842) (lf 1126003273486450842)) (node (lf 123710025097375) (lf 1022420481317765168) (lf 123710025097375) (lf 123710025097375)) (node (lf 3244337) (lf 6125039693076896153626) (lf 3244337) (lf 3244337)))) (node (node (node (lf 1613957) (lf 3506547) (lf 7674638258362913259556) (lf 1613957)) (node (lf 11745419427) (lf 1008893184661258270) (lf 11745419427) (lf 11745419427)) (node (lf 5436416069) (lf 123152819290202) (lf 5436416069) (lf 5436416069)) (node (lf 1941707) (lf 7674566187574735667212) (lf 1941707) (lf 1941707))) (node (node (lf 81605370723245044590043142) (lf 1135001672419213317) (lf 81605370723245044590043142) (lf 81605370723245044590043142)) (node (lf 130304812884133) (lf 810743596478529582) (lf 130304812884133) (lf 130304812884133)) (node (lf 113813078204559) (lf 124809469067276) (lf 113813078204559) (lf 113813078204559)) (node (lf 2056439) (lf 7305658328797149446158) (lf 2056439) (lf 2056439))) (node (node (lf 118208171532435) (lf 113258758176846) (lf 118208171532435) (lf 118208171532435)) (node (lf 33538930286613) (lf 98963563429940) (lf 33538930286613) (lf 33538930286613)) (node (lf 122610110882003) (lf 1022424877887946778) (lf 122610110882003) (lf 122610110882003)) (node (lf 3162371) (lf 8560136008302017871892) (lf 3162371) (lf 3162371))) (node (node (lf 34636831121435) (lf 126452763656294) (lf 34636831121435) (lf 34636831121435)) (node (lf 12685107373) (lf 1144026463994593356) (lf 12685107373) (lf 12685107373)) (node (lf 123710025179345) (lf 1022431477239513148) (lf 123710025179345) (lf 123710025179345)) (node (lf 3522875) (lf 6936804518712649908250) (lf 3522875) (lf 3522875)))) (node (node (node (lf 79791760605869320014184452) (lf 3359103) (lf 122056931262502) (lf 79791760605869320014184452)) (node (lf 11342766245) (lf 8264925065921484406828) (lf 11342766245) (lf 11342766245)) (node (lf 1663051) (lf 138546787582042) (lf 1663051) (lf 1663051)) (node (lf 7584194605) (lf 846753699920838668) (lf 7584194605) (lf 7584194605))) (node (node (lf 5435957263) (lf 95665565057029) (lf 5435957263) (lf 5435957263)) (node (lf 34637770743823) (lf 9371873826633658515502) (lf 34637770743823) (lf 34637770743823)) (node (lf 62127843434513) (lf 124804099719182) (lf 62127843434513) (lf 62127843434513)) (node (lf 7852564533) (lf 1044913185855356942) (lf 7852564533) (lf 7852564533))) (node (node (lf 10805780631) (lf 117655261069319) (lf 10805780631) (lf 10805780631)) (node (lf 9002839869819446395028) (lf 7600977394952135344186) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 9076798001593970114710) (lf 1022418281220735008) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 3244301) (lf 6493974572352735019030) (lf 3244301) (lf 3244301))) (node (node (lf 122606352326799) (lf 1144052852743716988) (lf 122606352326799) (lf 122606352326799)) (node (lf 1548473) (lf 1135019264605880396) (lf 1548473) (lf 1548473)) (node (lf 57731139018789) (lf 1130517868967493702) (lf 57731139018789) (lf 57731139018789)) (node (lf 3342663) (lf 1044957169676255258) (lf 3342663) (lf 3342663)))) (node (node (node (lf 1138699) (lf 783713205641134110) (lf 8560226100085774745656) (lf 1138699)) (node (lf 3959775243) (lf 9297996777246626889772) (lf 3959775243) (lf 3959775243)) (node (lf 44535388872717) (lf 1135033558256894052) (lf 44535388872717) (lf 44535388872717)) (node (lf 7449927759) (lf 5682272792713718054926) (lf 7449927759) (lf 7449927759))) (node (node (lf 7674638256168252850316) (lf 102263507599418) (lf 7674638256168252850316) (lf 7674638256168252850316)) (node (lf 62125695688745) (lf 9298167915131978907694) (lf 62125695688745) (lf 62125695688745)) (node (lf 1008921229322158224) (lf 1022413882368851988) (lf 1008921229322158224) (lf 1008921229322158224)) (node (lf 2023639) (lf 7305604288900155785236) (lf 2023639) (lf 2023639))) (node (node (lf 50031738707979) (lf 8926462042) (lf 50031738707979) (lf 50031738707979)) (node (lf 1405189058262794264) (lf 102261293006906) (lf 1405189058262794264) (lf 1405189058262794264)) (node (lf 1008925627905540248) (lf 1044959918857977888) (lf 1008925627905540248) (lf 1008925627905540248)) (node (lf 3490079) (lf 7969822184643240591382) (lf 3490079) (lf 3490079))) (node (node (lf 6509830161) (lf 8264952079822667284510) (lf 6509830161) (lf 6509830161)) (node (lf 8338874188302428700867) (lf 9298194954321929224270) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 1908841) (lf 5682263784414951669772) (lf 1908841) (lf 1908841)) (node (lf 3342681) (lf 999895885037305888) (lf 3342681) (lf 3342681)))))))
set_option maxRecDepth 524288 in
private def p29305 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x436e2cd90daa3e31a1433e8b06a3df143429551ed889e11541ff51eba38e00a4087824706e540260d481ad1c253fb67f68f19068240228f4cf151cea128c78951e79c7206cc78850959dba42642519094a037406c75684a32039479600d801d030d1d3e385874ea3c700ec01f852ca3c342cc40851df87a61a1442fc70b10bd47760a99122a3b71b6c330871b8e161c6a8ecd1631df51e5641a8794a3af066469551d5882e378a895cfa11e16066471950c384f6430a42fc71b2256217a841d083210d1f8e41a87e2a107177c8414e6d9e8a39b40d29022a2c71ed471b81991f491ed60c881a51c491d3e3a787b4902f1c2c8b1871a8f530d1c40b88350f51474e40a88490f25474610e8d82903f092c6cd43a585d20e923f0c81f10921f828e7c32f06d5473641a88168ec3010c42787610175472e02180bb07ae02f28dbc67d0bd91d56420875500bd139e27391b700bd0dbe1b1836e9a232054424885899e315042a381f0998f34446788ccb0aa206ec6634d11838206f468885511a9d34566be8d2d199e15440e38d148fef1fdc3b8c84f0ee147262518535127147068e087748ed721443b547678f4620343b351c7809a013c1b951c58dbe20ee424883b0d65470e4278760a38321043c0475d90a21d728dfc04d009e0dba8dec0fb00f925ce4b9897100f946ee4c6898f00f946e62b8875780be1d5c3fd51b7a36e1d523fcc7f9236f21043f4478790821e1a4dcc9b7137201f28dac0f300f9062e0b7807c8313062c0118188a2631a143789130a36705340ad8538a35b0e4c8d685808a5f0dcc1b5810f02c20512293c5270d7614ba8d8c3fd07ea14928d7c337066a456a8d6c7bf0f92202a3f8c8490fe11f9640787e4a16b19dc37890b4a3571f243df51a9861e0bca8d3c30f05e9208641a882090bf217c3da87278e1a1c9c355838ea34b439c42951a38d360bec17951a18c7a18e430e51338bae44ca8cfc6ef0cfa1c928cec0f1019d466e1459152a333105c2f651978d7a0cd4292840b005d433638b83c1219946560cb81a91df9464e2a88372a32311b4249518f88ae01f28c6c75700bd1eb642087ac8ffb1ff43d8c80d0f61462e2828538a30315cc8c0512f8be61882414c6770e4918de414863690ab44bc5a0474b8e9621528c4c4d90d39461e197913c8e9f1d3c429871aa30b1c5c14583a0a307032c26751818a1a15628b7c6bd0d9e14a2897d16f0e7644ba400c86110011cae386872aa2ff01d403c820ca2fb10a4857517b8d061caa8bcc58716811c8638b8720a1831c5c8605177821e061a8bac2910306454a8b9c6e10a5145c61ba82fb07dd45be5a08587169942de38b90b6a2db143c288802ea2d71c5c1d251698e2e18728b3c7170e69157637f814306e5155e2ae86c30aad459623a8473005d458e89d870d0dde19f439345f18bae17c28b0c5d90bba091a85ad0b50e4920963a788250c6d202631b885310c220923a6c74d1011457e42b8802a2bb0a14867515b88e211bc01744fd89fa200a8acc02b030d455e89c8864a2ab176c2ee802ea2a71c5c19783a4a2a31bc4392514f90aa215c417514da16620b28a5c6712205452633b91478e1a1c9a8a2c853227f1d3c89f51438196450614582f4a27f217c392513d8dfe050c1b6513ba256217a89cc849103d44de13d82e2a26b09dc17e82e2904f209c31b5133882e17c23f9c821106a1fca893c72d224e0b8a898c70f04f60f4c0bd90dda1ba1cb2897c58d16b11c963868724a25b0354069808d01de03c47fc8f7703763ee2895c86110a51e6641a8798a2531c3413d83d305ce1cb4893c799106a219a892c0d501a6008c0388144a2470dfc02f87af0eaf20ac3ab512186661b44089836ca23f0fd42164363807a097c108822a86b30d6435e8362814f00e415b80a6821b043408586d0a23b0ca41ce511b864e0db288cc03b064e0ccc09350af8dfa42ba29fc53f0a861b4288bd117206e111c81751178892111481951158076059c03e51138bb217d432a5111842208a2887c6e506b9443602883fb08da10aa885c04f05020a0c12351099ade10e46b95107897a0fec2155105842e0a4a881c717050a1952880c68b08da195287fc109024d43f612c837aa1f704240b381268a97153c2a586d0a1f3113425984fea1ef0144228807ca1eb176438a86f50da143ce15e90eea1e343bc0548671058d43be01c80a68faf213c3eb47b789e601f23bec7b710ae1df2876c3d1016e0742875c70d07aa435c865872ca1d31a4c26950e790c21ed2872c203027207c227ec74b10c513de27b807509f9438e211802ea1c31c5c14283bf0741431633590c4a1bf0f1c1f750dda1960e4a85dc5d50dbe199485d50db82861562390c39f07421af43208720a1b31bfc36850d78e1a0f540ba83af04f20e4a86ac17d072d434e112807ca1a31b7433483b70e35433e38b90cd865e0e72863c70d219942e638690c70e9e214c85c87b70e96218c866c7290e561a7c313871aa1730e4435290b8a197218c864c8570f6d431e38687b510be0e443558728a18b027415150c3863a0e3a860c32f05160e7285fc58718a142f63898720a17708742f350b9872618ac38d50b7865e0e7a85ac63710c6209e42b8826a167218442f50b18dc21c82857c5d90d1a09142fe50ad87f610ca30ec6f90e69186e30d807b0c39) (ReplayFast.packedGroup 6 0x14da688cd110bc14b4e355838ea5a3037406d8ffaa59f020c05d52cd81d2037c75352cb8dfa17f2964c4451bd94b1e1078236a58b481c2ac52c38d9e1562861c44b21854b064068864a1db083c10f42b3856608a23bec3d104f643b43be8392a57f1c5c19790d8a57b03d405752bb81de034a95cc68b0ca94ade0438186a56b02340c352b381da02ba958c685228d3ab60e38eaca55f0cbc1b652ad84ae4632955c3c1216d4aa6145916aa54f1a1457e52a59696319c10e8aa6a5471ba439452a1848a0dca94fc10f02892db64278247004a061a172c27705c92d965b684d716c94a7637286d090c31a14430529b8782190486752998436178a94bc68b0df610a42fc529588ba1892949c21d0dbe178a948c635072d4a3e1eb8728a5130f5c944528d87020c9c887528b875a20ca944c6850e55493e1df924ea50f1bac41d52858662091a41ec3d104f620f2941c28105e94a06140865496530fac1b64b239646135c594527f88ca1a1c256527d87321b4293dc7a30fd549e6042802ea4ef1a4439a4b058d0a2c1286ac68721a949d62ff85faa4e70a2c92142e5816e1a1c17252718eb2214a937c653059512a623280b70d0e12a2936c46d0b5949ae0398077041949a693483b9076a2aca934cb55077629ba933c44b081d49962078526a4c7143429452618816149292fc425005d49760388500a4b705d41c8525986520d7292bc2bf0ca9495618e8394a4a709e41c952518d261952927c2850739493619486d0a497023c06a5249850a490a923c28f052245b2922c08921dd490e1de911ca48317fc20885f8a47f44ec38d523d8d1a17e291dc215044d48e63398654a46f0fd421552358e3646941c846b38fea1aca919c6890dea113c22e85f8a4631a2437a85fd0bf20994312522f8a1a1492060c28d01820bd2916c4030f8e017a915c851099948a638292278fde210a912c28b05f1488e1ba835aa4430234066521f8e96211290ec2710c3d1f962328505103a208c8af87e50fea160425681c70a79486e3d18752a433059c093521785160e7290ac31d0721483604680d4a407043409351eb8ea61e8c18551b784ba093c41c51ad811a033a8ccc4eb08da1322189c313062201f28cbc31d072d44d607980d2a25b03ec10651298a8215fa117c267045d0c5e18b831500f9449e3a987a3061944962b28704a1e309ec1cb50db81e2034a86ac2770c6d132e32384caa1870fd4217412d8c061c12095c12b025a1cfc3a450b5866e465a68ac7112359331e38690b490c31c348934857837244b2428c04b2419213e19991ea9093331c68a452fa38e14ba423c03921e121063799198907f1a14894483d8e22435241cc5d724051cb6386872c906b1bfc86d43a58e2e0e923dac1a70f6920ce38890c29057175c8db481b8cf644d2409c04d22490e4e38883928bc317542f045ed8bae17b2110c0350441087e01a821e880700dc2014405806e101204fc031013d04ce0228132826301140984135808a04d2097c045025d047e019811e8173010c05c40bd808602f205dc043017502fe02180be846b011c11a4237808e08da119c0470465101e01b84068837012420d441d8092107220cc04908311ca638687288bdf175c2f7479190ae1e42407c85710251d6643087588fdf218440d47db90c21fba3a2c82b0e891f4641587d08f4320ac3d0476590561d923e7c82b0fb51d0e42087428f9321043e7477590821dd23b6c8410ed91e5e3e487968feb203c3fa477f901e1dfa31bc8350c6d205641a8832901b212442347a790921e9a3eac84910291f1e3e387d48fff1f1c3ff47ed8f8e1fb23efc7c70fbd1f1640687c48f4720343d1478d901a1e323a0c8510e811f3642887cc8e7f213c39f4789909e1e22359c83f0d651d6e41e86b28eb320e4359405f8eb6017a3a9c75900bd1d463a9805e8e931d4402f40138e92004a3a2c74500251d1e3a380128e871d0c00947418e82004a86ec3d30d0a1c340bd827b21b91efe3df87c910d6451a909c3d502fa0e44358870d072618d4355862f228e4846431880390ae200c2c0517b8e1a45ea1c7c711071d0e5e388839687231c441c843958e220e522c0c70f0b01178e2ea85e28bcb17542f245e78baa179a900c051240147fe02591fea3db176c8f6519d80964672053c0f7014d42c638990b0a23f014488f51438d26450a907c68322a1447638b911ca20f0144883511184be444287dc03b21f543fe01d90fe848f013c123442f80a210ba219c051086510b6028842c88570144215443180a210c2856c05121591cd638a87348c3b1c5430e4229807a08a2056c039015902a601c80a887ff176c1ff41278076049a068c04b01a1035602580d48bfb17642fe4145809a0512069c04b01a5033602580cc819f012c06740ab807202aa057c039015d17ee2ec85fa8bf317642fc4227807a089a117c03d045d08ae01e822a845b00f4116440f807e103a1cec71707390e7e38b839e87431c5c1d043a38e2e0e8a868c70b21a147e638591f8a2c3013c8b0473f8e7e004a906c0cd011e482e0488654a4131b4408c9204a40f144c28a802ea40b1934325809722a9480e33e85eea4030fec21651ff8122033a8fec665043a0a7a8fdc32f0ab947e6387870d18c547de02885568e5b1a04377872ca3eb1774326822b059147ce37786f11859)) (q (ReplayFast.packedGroup 6 0x43baa14c03901ea01f2258c4b10976195297dc45925f5509e3478734a80b132c23684c9261a1a4ca0253018daa1c6a1e6c3cd2601509625f84c50ca9508e0f1929ea8430a6c04f541f805a1094123512f80ee01e4897541d88a217cc900541b88ae1892a0cc1630a8a0512a0bc753282b1ec41bd42378f1a08da956c035029e011422492aca82715340898144a3ff13048ff5411804e0342002c7cf231a001420c478181ce1e02174c08f05d20342a07c44b098648da3dac2eb048e009406841958f6a37fc0ca8e08a7fb4ff40d581951945373629a8d289b9737342de8dcaa81b02348aa53a9a7da4ea2a05c0db19d1502634b8d729baf0524081812e97b318045ec4d819bae376c21f8dec903f360440f8d8ea80f03b4a02c0850199500e9cb8d0ca8030f2c9ffc66f21614ff669c819319654fee35c90bca7f300f401c82cc985f193436685dd0d720b2c16393ab185d0df68c6870306f94b762ee92dca7ef03ac06e8ce8a7eb19bc35c83cb217930be1ae822a985717646178c2b18494fce187935a86fb1ebc1be4d8184ae09446c04dd7888e110c6eb53f1a7e2069c0ca8cf6a7e334040c88d38a7df03840748cbaa7db006c03080a8a7d70d549da53e99bda16f46f94d9b810a03426c8cd911b5e09346cd4d9184b609446c853d1889e4f429f3c1971a994cce32c93329a13052c0a88d23272e3422098c1310fef1fdc2b653e58ff615c29cbc15d272d4f8e8e180b8a76b17749da4c6fa7c631943078c6ea7c7180c3038c668f4b439c3d253e18926008c05453df8bbe35b29eec14b02611f463e88776a7b7008c09353d98d821b2c2ec85db0ab61564259842ca7af030c26753d58b7616e46f353d38bba09ac11553d18bb2176c2a0842ea79f114c20751bf8d821b348df53ab80764eaa9e6c6c10d9a0db29e5cd8f1a1a0d046dc53c988b24c5427f440780be1f1c20353c788a603e42468500a78b218c8648390a787176403380650c3d4f066bf819703524eb46a88d0d00c643fa9dfc1a9035a327a9dec1db06d94eee9dd8ca7032e06a46519385193d4eee0d681a1036634ac9c28cfaa75b065c9d647818eaa1e0290dd21b060d4ee61b182f2a76f113426951d58d82190c32586cb0bb2013402580511322157c269895723aa24f29dac26904554ece6af8d53068233ea9d8cde31bde14d469253af84c2091a9d6cd51035206b46868cc1275704249d4c08722a94e9e2ec807900ee187a9d2c45b01fa13fa9d1c68f0b5218729d0c6770dd2451a9c9c45127254e7e3ab856ca73b0dfc3fe856ea7371d4c3d890fca73318e432082f4a72f041c0935395877a42da9c9c265225d26c638185df13614e463e887fa8f031e04100538f8422089a96ac50525a94e3619786fd06d94e2e115836304d617ea9c4c335051e0e72568c4e109ba2b429c3c67105994e160b490fe8bc31b5c2f0538381ea12629c0c0ef24414dfe026804b03e54df62828580a27f44fc421537b8a1a4afa9bcc5d90df64a76286929ca6ef48fc39248418bae21029bac1cd1d554dce2f68705082215842aa53718d1e18729b7c7ef10a54db642d88150d31459e3479166a6d7183c3825369867a178a9b3c3c125374a6c8585365810e0e82880c5d922014d8e432880d0e094d8642990b3233d4d7e14283bf219d4d761e3835aa6b7091c1b55359864e1bfc1b65357905a42cc9a0480f901e1c12913c705244e17b29aac70726a720344185351904a1e3a3adc6370eb54d3e20b920f10ce1f8c25248358a1a20d29a6c7150df24bc29a5c279071d4d262ff934785f61a6a9a2c6fd0da14d0e37c836aa68319dc99fc6e90e494cce33b86e90c1e4ccc8a3519189d6464252ed33f23b60eec1dc83b30b1a2b1c55f924914b9488e4338865239a20342f187070436488a99bd33710cd4cfe2c68aeea67b03e487752d7a5ae2192422c50d0afd178630785e0901f203c4225299a39a4a6241bc797106d4cee16782cb04460a1c01753398c02178299bc8150d354cd636e83ad0e354cce8a68698a66342fc637532f89ee140407984d2826f00a401181372589087e1a0821ea65b044c08886d0a657021407690ef01524b8c066846d0d264c2a994c241264f1a34179449da6461d2224ac49d0c7e1252992c5eb04694c8e3b88789025e08cc0dc82d101994c86320865309311dee3ef877aa63f0fc420144d1823614aa265c4cb09a14c7602480451f254c6e3448734a633188c98bc0770afd4c56038857ea62703e427f5311890e1402987c6b50d8614a2986c6390c8e1262985c67125014c260b6857e98571804615530780f601cc27f476181061d8221ec43d0ea94c1637e868d048a17ea981c63f0ca60b1a980c66f091f1b8c85e4487890e123c32a437184aa00d4022814d23190da61b886c506d14bfe0aa81030a6a04ca97ec5170a3a1b4297dc5cb0a014be608a80870732063297bc5cb0afd4bd608a86d0a5e71a2c37e85faa5e30c9c36852ef842a08aa1a8c351024d4bb604380a8a5d7024c0c352e9846e1e243c252e7866600ba972c08101794b8e04280ed019d1c9e85990e70e4d4b868a392dfa1960e3a871d207258a155409f90e2a5bb099c11552b9a2ca4ae296dc0e901be333a8c7c03f231d00468c6805f0eee1f7c099801108314b6604290eea5af2034383484d8fea213296ac6ed0aca) (ReplayFast.packedGroup 6 0x4a0633793f52501553e37b86912a9d55462d4931aaa9f169c39a554d81de2142aa5c5d70cfe119431b55498282145408c55478dfa0daa943c5d7250d5516360832f22a6060c8e3818122a9550ea1584ccaa83022c0565503aa060e52a9fcaf7048a315aa9ec68b0bf154ee26a85d2a13b1a5c84e553984824d22a9bc14506d954d62308636aa671a1c31b5531809e01442fe552f8ca60b22a7bc67529ed54b603d8246aa57084412355298cea181c37585eeaa4f181c3758706a9db0cbca7655258cf21a6aa89c5d72a25548e3c68746aa43021c0c654c3a60a530c8574837906e1a72a8fd2f50319547603c80770c49546e32c860f0d31546626c8698aa2f18c441d551582f628f2a89c6f3107549d63cc881505c61a6c1189274aa231a2437a85faaa1f1c44402880b107646ac31983968fcb105c3f28840a9eb11b4a7a550d807a00e4162550ba636186aa84c6910c39541e32e865917a554162368498aa071abc31b5501a85607baa7fc09d0cd60a82a7ec66b0c6d53ee1fb84769ef706ec7bd54f988ca16028c4c679231153de303869aa9eb13ac26751698d1e45a2a79cc9729e3320c3018c8ca9df183c64854eda2d619248b454eb8912124432a54e9811602a21e2c3c522b9539e07b80aea9c318e43238492a8fb51f41d154dfa9be06a4a7054e58cf61a6a8acc02722b1538e02f87ed09c55386a6f819d1f41479e8f381a9035a382aa6fcef7032e3c2aa6ec051084e00baa6dc263048d536607c9472a457192432686532455535e0b18144a9ab091499352a18dfa4a82640c6071901534e04a808709315346026804b03e1533e179919d05f1533619a94b122d5532e86786490c39532624a8499007e456aa63c59f019607ba8c1c6932305531604380aca533183c36b8659266e4e8417d886725320b1aa61c27108a21892a60d1cd102a178c14c869aa97f05840a254bd848a1bf4982836b0bfe0dd438353498d1a0bcc9a485faa977041c0a247b78cc21b6c2f144f589ea1edaa5cc60f296f4b5c9d053378cee19649d0860f266d52d613b91fca3471a3498282450bfe468aa54c8530c5e52a268ac17d0e561ca4317862d0d523452a59d0af260a1144215513ba1a244ec94441d18d0a02dc0e89146a96300940148186a6a30bf413b935105414d569aa869aa95f02741da8e48a6cb02b40449364a95b4b049d05497876e09dc17e90d123fa21763cb885ca47f48fc8a35443a66a4694945525b863a0eac92d534b863a0ea49a5412b808a04aa9cec15b27394c4607c9310a573176495c4005808a0012871c5a521c542d636790b4a4cf1434933539188824e42a0ac255282910de21b9442985f18ec61748578096215a008c15b002152562249496a8bf037ca2f5345a2c24d123e8c43b0fa151b6374946c826f01ac09b534f8d064d3a98cc45d263147d631d91f4a8d71124a4a51bd809a46f29aec38126b950d606f9434a843038ca10542f888650baa20c44b288134260ac8d08a75300e49d447b581e21ed2992c2512649087e12a821ea3271bd48c946e387861b8aa26c16d2899506e238946aa7c709aca0d50ed849643b22f0c6590bc1210633f8840a5cb036497242b384ce0aca968c0df25a14b3607592cca36f1bbc8db48398dde20e2415c6ef10550c2e06e830b27c61e6aa15c0852855366e0768d9aa6371bd498d54ab8cda42c291bc44b246d447e225911ea22300f488854838d26032c17c432d865a520aa54d0e7071d189e313862b25c1464e2d3931a84db42bc1229192831709b40c554a788b652961378624a94703e405754a188ae1882099c51b0a461b42008c70306fd00160088005000604ca905c045029e1d52174c0f101a20ba4905549f8b4a155aa4ec28d05de482aa4dc0f3097207948d654998d261332a4bc25d02b61d52a4ac15b0e0615c2a49c0f728e552460789220a91f192432984d2a91b48c430d548b8c72192416354898042103aa43c09501261952a42c0fb0a01516607c9458a9070cac0175267a61e149c933855aa37b057c8de5391a722100a926c71724995206195832d22c94d76193935ca8ff113421653158a4e149437290fe85ef01d498a42f185ee192417846e3a23a1b8ca3ec641217951a6a348492a8f71bfc2ad41d1a8f6074299cc659267151ee3bf8868a8f30e0488d54778d7a0db21c8c3ab072151d607a9473810e43baa38ce6b03663d0aa37c65b266951b636a9376a8d7028c143c287012d428e77490a70946428aa34c67121de125297ac11725e90ab6156865482671ddc0995467841e08caa32c4870151518e00e801702d2116403e5461889e01f2a1ac0832869517e0e59434a8bb0774106545b8fbe017aa2cc48d01510b3e37f92c4858b0b1432082cea5ff04cc3bd841c8fa30fc497f87d10809515e0b69428a68b00a4123833326894e469c8856ca8ab03d487754538dee168ca1354518f621de2a27c44f0855229e04280ed0151229645388a500f9513622c85cd0afd10f6024843ca897005c00e807ca893005400d807ca86f078ca1b5447a65a5062a22c3f7081d510e02483f1245951061fa90c3085650fe34585faa87b0d4c90c543b822e0632a1cc35321f5022e044808b0ca950de2a2942ca71f097c9c75435894602eaa19c2db017150c60e392cea85f0fc42f5841aa85b058c94f542b81da))) (q (q (ReplayFast.packedGroup 6 0x595e3568580a5a709ec96952df8bb2188242fc85f2cae1a9496f5657a28e1a7c42f56558cb61c6a8d4c2812351594e19a828f22d53e1619786e507020ef41ad4bc7978e3102769ced3201a07047c25651a72e0db29bdc6e126f52f1e2c6858b18f22f1c1e094aaab8f42cc40085052b8e4542899c67f2265593e33b9376ac9b141441d564b843a39228d4c69123515926043802eab7b52ac2c58bc68f7f46ac43587248d531ac435483d30f7e43c2a54c5f10fc212b2313c6272b7a52a438d564783da02340f856238dca00f401d835ea7af13b49eb45fda22217ee2fe96230bf55876193961cac8b1b9430e86432699590e75981cd1ed55906601952917fd4ba610792e921d920f6388883cac7f180c42055b18a0a05f42c055198baa56c44169518907b05f4232950f0f76201c41e86b10b0158f637684170cfe489a892c6ed2249546633c9518a1ab175486a55b18e2256c2b1dc0eb29c50a5e2f182970d3558e603980cca6e71bac9b956378ca6124ab1ac15f0ab152b637494acac670f4c4fa54ada95a4daa913c603244d54663079518ac630f4c99b562f8546038c14f562d8da61af4a5e50d58cca4352b15d3032c5319c4249539b81d64e6a20dc569083614f2b13c6e926824b049b552d387a20e4a395c3d30e551ca639587290c5e4b4aa87c27b2a65420ea878580a093420c824523f876605d491f86ab2469293e3008a4eac4b180442047e58de61f9292fc68b0486133c26480c924bd588e228826b0c49588614594d4ac3f490c3248734ac3b0e0489e52d78dd24b5c9a04adf8cf219ec56f561b8c0e180464356198d1e13225c6c44f085d2e065c68b80973712dc32a4b8d9736161c5c64b9b8e762e6c2c68b80827304e41c3836cac2f032c8c190e909de10bab0ac16d00fa113c22c84ca906b15cc41a5613804a00a40c65611810202e2b07c2b72925583622a803f009603c40c5560b82ca43fab04ce3503663c32b03c0232c0b01c409356038c0e57ba928c28b24a1580608d852c800704c4001939eabff149c287840e9a2b0f5468a55838cca560aab6c6cd2ad9533614794cc80230974008545f8106517a09bc063026d17c637785f0aa8b1934aa255078cb6541a949c66525251276023849ca4471b5c91155fd80e618923d4c665252608743d4538b842a4e2aafdcae9160e105c56e55f9aabe03c40f855f787560ebc5395009a0123c640d98e42aaa71bd4aa955f5900a202c41d91ab0c660e52af9c66d091d57c606590e8891f0f2424753538c1e4dac9a995ef8cf2137434c55ed94a2181c5294389871244528c4c65d2311546e33c84dd2a3557ae1fa840ea52343248af9290abd3137434e55e78cee1a62af2c65d150d578e0b783eea6674e84432880d266616dc9b54131829e04c2af0c4df0949574e37285250a521034ae9439182f60e42a9ac5290a5a15ec2075291a5221602333c6672a69577e3e58402abbb191c24d55db82ea28daaecc5e126d610042b08524abaf06dc0d78e38a6d71b5c9b54ba989ba13845d44b1d89c22c72940c7132501530636b94c0abab115429655d3824a01f2ae8c4010a59573e36b86630bc529be1d783ab14dd573614082c6a4271a4c9414d15a426432c68a55cb840e531aae4cb43078e2a823ded1ab10d61ef43a68505228e571e3168580ab8b181c42055c398a24a5c5f655c19e2206bc79b553b8e0a1a642b0953a85cb0bf417251718cea45c209dc071027556fe1da827705fa53fa93fc0b724fd56f6313923ea5031a4c94055bb82f628caa60c60f298156e6a6e85fcab6b18e4ada51a78d22469aadbc1e5256956d6986849b08a613faad9c0710631108e21183fe97eb19dc3418bf4ab2b56549d0413b8276080caaf524188c21a6492084a4aa730a24a9c55b184f6564a407c60f101e1782a7ec46129f956be27e9150ab5b19dc8a85487a90e0632a81c3af04f2197ca8151d38cb20bf494991d323f954f637e953cab570c741a455a9a40e156a3d2c31d04f208741ca87a50691569e1d583af14d93c8610e83b51e414b861e9868504f64b829e2c17507aa4f148a355a58bc60cec383527b84b20c1c93d84e2ab47197c32e8a84ab43194c17a475b8e1a175c33e875aab3f44441b4559d872a439c408559b864e0e041b5559982fa1c4441e950f0f72545ea8b8580ab2f0a3417c559590c643249a555938d0e1184412553388ca54caac8c0cb03e1563e32482caab1b1a14a36558b8d065626334946cab0f0c3c16455858d061c9241cc6031071560e30192928be319f42f851df876209e433491deab030f4c958557fa1824e24123484f909e043c1c2836caafb1be41de9479248642dca65810f03c64baaa9bc077070a54daabdc27b072955e63078c64aaef09649cd557585021a4418782f505e64b8c11c823f04560b128b8c6072a4e45c434d5271863a49c499a557385020c3ca6a55718cb218da3dac2610f69510e1e89442aadf098418c556d8d7244441ad556baad62c82973c33125cd55ae5a584d9164d55a637b86d0869b0d343684361807a00ec1b054bb82ba52eaab3cff91eee07047625565815a53141489152aac7032c17855618cee196c91f555f83e207b404680d0aabb020406c809eaab70e6c32a55598b4e1872837c5bb20dd555e2d49426aa3f521ca8f55558362387aaa9c6890bf1) (ReplayFast.packedGroup 6 0x60c8aa4c8f991e06940c98cf69ba709bc96f4dc58bba1ea2138c5d904e252826dccca71ab60a6c6a94daf96ba16345a24d8f84ca091a647d1d719f5321622e92de985f09848b040a1807a1b3435c835d020e0282562c48d081d2ad62ec85db0a8e10ba186d16106d502868aa863b0bb64cec05090d2844b4f7c6a94125861a2ad46428781024a0ce436086cd06da0dac1b19397279504963c08c85237e1b043668225024a0f2456283e11afe0db46479402958b177409293f5044a0f241168d8f14e60c34321864d1b5e0bf414d8ac5198250ac17a4125844a049418686430c9a2d741e38abb07c636bc17e8b1105e60bd4888942b1b1e0a6c6604225990a049436086cd0bb2177435c8dd316ba0d6c6ea822527e6049432690cf174a371464291bf185e36e26eacc850d9a1b04ab6836a9ba718ec9fd4db99ba60e346a84db183ce5062647c5dd0bb606440d28d511982021c0878039005d049664291bf024a1c6418685d90c362ad439e8df30d961ae42e78d7f23c64eb2642c30d0bb2186c55a83eb1afe0f7c0d78dc4824b1c642ec8561191e3214092838507020e1c30d873d007e36c410593c09b6336c46869219289616542c6840d177d36c636586b9023614a2092c1250ac21b2c35c85290d821b34b284d9f8b1a28f2092c5610d961ae46cf8529024a321438c8561191e1cf42ec861b237e00fc36086cb0d9a1ae46d8835b275a35fc10585c9040e52ec1b5855504be112c03e4db187ca4eb46bf4d9f87024f32649c6750cf23002647cab5061932162b08c818d961ae42924c0581da01f25abc5d90c3f01d4039861e956b176455a860f0c02324a55ac5d9190232224e9c1072409273636086cb0b92173c2aa47f38bba0ac43d4c267045118166bf94091ab50c4e22a8528861b32142ec8c8f0c9a18ec2ee91fb0626433c5cf87810fe60c341c283810f5208ac8e9430d990a27344e885d9191e0c346d88d651b3e371412e815701ce180c3029122861b0c345ab83a9075a2ad49fa8c98861b32142ec8c8f061a180c136430d867235fc6dc8daf02ae096407390fd0f5e1e841d7830c8fe71fcc3268313219e2e7c64285d9191e1b342ee86b906220c3c1148ab50f520d6c5ab83a923a11fce3268313219e2e7c64285d9191e1b0436685dd0fe62ad43d493af06d51ea61ba838104da2d5c36b860307520c743d447f38f02193418990cf173e32142ec8c8f0d824fd418a8c9922c2566c5ab826d075a180c6e247818bb2186a189c5d90c3647ec64289cf0bb2323c189838104da180c9e043138f020c4c03d844f08b211546028a5523f632144e989cf0bb2323c36086cd06da09b43018d7f0fe6374a602cc8513a6273c2ec8c8f0d82190c325864d0d9a44f49e6836b186604f48b09155018e0bd4266830f180a444420b8d871bca177c6ea4781a3f632144e689d313a2273c2ec8c8f0d821b3413686031b7235fc6f983e302ae0db46e98daf04b21fcc52a913d186615a42b287808fe707140df8cf31aa214ee087940c8627274c4e785d9191e1b04321864d0d9a17742ed8561240e48a4118916106da04a40b1807d0626030417a802f018a05046028c330de61e9420b87f30a7548a636086cd06d5481e2b08c850bb2323c36086cd06d608c411c8b0b0d0209b42f7c6eb0dae180c91485eea3f70f940fa91fb04da19348678b9f190a176464786c10d9a180c30d8dc5240e4fd455a83a906d655b45ab5207876632628fdcc850bb2323c326863b0702186c13693b516ae180c6c78d7f043a0f741f391d3858e2ad270ec3b928d9375e22c84fe8f8309dc8e947758f821dd46eb8e1d034a3dba8c3d175065e461c8fd83df073d47eeb32954523f659a412186ff065e471c90392bf0286461c0c095a929ba00bc28e83ff0ca60f7c86751b588b246d2b34d18723f6098c1ef957e8be3467c8ab85f0ab531bfc12194dd2b51599e0168243085959969bd90c107be461a9bdd665230e47ec131916126f559968c3801923f6098c123883523261cf2b31c50d22e5598606881e8a1b34b9c86c565f8d6a1aeca7c565d80ce018c2bf534f88c24d3a9b1c6e926c64cfa096c6eb02594cfe341933eabe31a2437a9530ab7b113c22c84c8a307460c4cd95f0a9ff0ee4b2a4e3b9c7a447c71d54f9809a01442af4941928a250401754618ce24642948c4690b0107461eb81d0a4a716940f651dd80a25182899c46d091a0fd42664c9788da102c2114c598cde42f2136c26d18b10e4618e8390978f0ebc929426d8b0e2f1a0b0c32f048a466c950826d06d60584a114c7990ca1e9c4338795239a199413c831d07521b7c10e9293053e0d1cb1783490bce110c12d91dc98e71414a894c69877a4a3485b90cf02124baa620c46d09d613325e3cbc70239217e342885e978f2f1c39d8c96978f163462c4b91834a397a3dec1bd1db90e5e28287bd25220e5c431862f228d2d3628294f8906f197433d82fd106e53fa554d0cb0729266e226842e93331bc48a3411d823a31023d2c6f3226504766398bc71722163463c95bd07962aa413c83a702f60f245a6831d072a1ee43d387bb0f2a47344cd89990cbe31a436f821d25261e941a3962f04ba184408e9122ab7b1634ade8c78a4ab0eac0bd9254acb70bf48c455718baa55c2b2cc5a32a1120262ea86611012476a3a7c74f0729)) (q (ReplayFast.packedGroup 6 0x1d8606f80b10c86192c2ec911f2186127c26784e30aa21f9c96487609b83040c6b980b10c86192c2ed840f00ea112c05784cd1ade4fd46e04ac59a56068465345c3800a170c5624dc189462e9a562c3e5158a328c0db8d38958b068c0d08cb28ed300fc36585db00f201dc031807102da370420744ed8b0e503209bc64d0c96025c01f86c10d961b34363863b0bb217742ed86b900a2112c8619205081e126427584ed096604dc106813f21c6147c904413782da04da2e1c0b1196e190c32585d90bb603d408185c3223e112c86184cf081e165c2d293d1221208322e1c0050ed232dc32581030c8602c42668ac50c761ae46e785c32942472e6f78be70b1a2fda6e7cdcf03ba3382884c03f0d9601dc0318dc1aba637026f7c5930b0e2fc26e7c0f50d961ae429481650b9208326e0c6cb0d72103429481652896049a5d3cdc1175a16345d34dc18b1616545f84769996e35343b4819d1a151da66a681a31b82378c0818de90872037c36086cb0c96190c05884cd158a147c2aa8def0b6e44243b487ed09c611e46e7510981be4b3ca1881b9297634926e7c0f5015e4fd415b8dce958b040c5628d4503460f946df4ac58bb2127c88f84a31a82068c1f28dbc8207176c2298ac4800b02c465b86430c96176400281032212478c0439459099e447c8e591e30bb232dc321864b0162021ca2c84cf223e1b0461586cb0abe51d49fa8d0b1bc606d46e0960f1b9f36ac05886430c9a17646e782f505ba57ec2c68ad8a74b0f4c09251e39a1606cc65f51cb9bd2128c6f15109820635ea615c04d021e4fea2b7c5db08a6103c246856e8207001465b86cb0bb61ae40818453081e14a42468c2b0b7e076407d8db582da0832081c10303b2062432686cd07ca0e723b6c0f50419040e0028043196e192c31d85d90bb633ec6b980df1b6a11549e89437081e44246b78d1308f21264a6981b5094605240818d65014e356c3b687e909ca472630d86048edb00cc2ee876d0eaa047c1248253067208ac6a94db5800a35a636586b90a5130ae67d856f8366329a002c0b1196e00fc321864b0c76176c28f8109000a15bc6158d771ae635a48aa93ab29a6329c20781b70902115c2258d651afe13346b794390946357c3818baa9ad335cc6bb80b10c86192c026805127ca344c26691c91add30ae0b290ff03b231a40c4456f800a042428f80430162190c32585d90bb637bc6bd8de9099e16dc22280df223e378c2518371081e4ea422b8cbf1bea00c424081b709c637043f49439292a36d21b8c16521fe0424325863b0932534c8f192490319001628f80430bb2176c229840f08f21234002911f06e237bc65f8d7b1bc600c404080d9036e059421d8dc121fe50e41ab8db51b1a056c12a87550ebe50841f08daa86e311e402186c10d9617141c183711aee329c6b785310ab600c404080d9036e10ec9cb8d6506ae50e46a98d5f04aa056c3aa805f0ebe1ffca10856f1ab61c0c9d28d7e86e3010c1c18d77194e35bc04080d9036e35941b887fb80e213fa1b8c3832872357c0ad843b006243fca1183571a26354c29a825506e21d543fd875f0ade50843818d5b294a35fa1c1c16503b244b2002c5db08a6103c246851f016200fc24f84eb09da54542598383000a05940ec820c800b35dc6538d6f01b206dc6b294391abe00140ae93a71a2635fc29a870318550016a1c8d5f02b610ec87f942306ae344c6a9853504aa00121c1c49f0212010c36086cb27ca156c2d1915502ba51749cb812500fe51246bb8ca71ade0e0c124803101b210ec6af815b0eaa35a43b191caaa2b147c36086430c961b2c2ec8d7b09a605946ec8559218537660ea820c996f32dc64085c11bb11dc63b88134a7cb1b04365804d00a2156a4bbc977132216144e15279809649e2956d2ad27c9376e16e830a9b4305a422c857e996f17646d0861b1bb632dc9f9c5d918dd371e08391549b7716342c3858b179136c624988a7099932de2c38cb69b4332dc6b6c587023934fe0838db09a070ce49cb4ce18d821b345944cb7a7e6340ca8a8cb712de37649f98d030c86192c365864d0c761ae462185950a4a2ed40b48493093603e49d58d3f032e068c6b68dbb041a0f840ef8dc71b420bd467082dd15d932de325863b2a8a32dc04c849b2adb16442c98bbc996f4fcc68186b90d96551429281691bb2190c325864d0c7632dc2c88593130e2ef49d584931a7e03e40cb81a31ada36ec10683e103be371c6d082f519c20b7457a5545a7e6340ca8ad3f529ba35b4a8a8cb723c6065c69f5515a9ba06b46b654dd8c761ae4a50c3e5217950366068593182d48a60259228933717642ed899a97632a4c04e8bb0a81303bc106540387024e5a9fdc5dd0bb600e4b24516184c20bac8b053f382364f7e36586b90a594f2e04280a6a76b036c0738cd6a75f180c300826ca5934b240dd81bd1989346e68d810719fd453e34d914f2ca94cee321864d0d9a1ae4ab6835b1b8a0bca6e5cdcb1ad14b2668981c7199948a601d85dd0bb60234084802e93a705d4a8a435d8d9a177435c962306b60d7415989d2a40f0ee41d58ba4a3f7346469485eb1a3d478e9d5806128e5474e2cb91d1a72e46026cbcd971bb9448e8918d6ea37f46fc22484471bcd46fe9648df29b2f37b42f58d96a247355c2f58d7ea1a708946bf4dd58302) (ReplayFast.packedGroup 6 0x30ac67a814b010e11e42718cff01ce341c21c85bb0ae213a43f687830fd61e8c10081b90382330c07680cd28560b4414a83088ae3138c65b80a10a3e33fc2ec86970c363432081c005196e028428f8103277d138e65b80a10a3e00149df81312c1e138c0d78d0089c706a40024131996e028428f81310009115e2ee8d910566207a1c1c4790add028600280a1070606b422b4383800a06b436586b90a5202840028cbd02b2065c0d78ca3196648a4a1c8c9d0086036c3c08cb1197a176466084490e0609748dc89bd275e26b2006c00d046509c624f85b28143001465b8103014203a4073811f1b4e021405381af1b7d028636586b9014214a2098c197035233da050c781196e040c00286430c9604c49148c2b275601449f293ed099a11e41388cf30142205c49c427180a230ac1c191bf27aa09c427185710fda1ffc2748de71bba348429a856c8ae301042b886030c1a21cc02f4571808217644d388750c2a017a271c5d90c1e181c4d3427180a230ac1c191bf27aa09c43f687ff0ae2379c6768de10946138a138c64b0c860144266804f008230ac1c191bf0bb218146c8805f10e221dc43a82711b2d181661583830bba0accb07881f00be06bc01a8d82826332dc081878102624fac3029397000a34248df93d503ea32dc01f93c1032e17646a48d2f1a1e00d412b8045273e14c429a90c31a811816098800506a6170e0cb875084df01346e34131800a065c2e1800504de1e0465b8103237e4f546a88d491a8a34dc09881af04ba09b469c869706ae34cc69780a7006a021466480430eae51aa2e1c00504de1e0465b8103237e4f542ee93970b86181411682bd0ea306bc69c4605832e00122e1c00503ea32dc01f93c10b86065c6a48d2f255a343a2e1c197026115be22284e30ff215b224ec0e701c232ba22bc5b919790e0e0ac814b1a450dc629a939e84e31a5c66b84a31b4509be0ac81571b65047e074940a814337cc6e68de4800b32dc08f80a1000904de25c84fe814303bc36086cd0142173c2e183eb277902861f2876901de012c36086430c961b2c366863b0bb2176c35c8137041a17442e483ed07d609bc264844b2186103c2ac85290932474ca1580a106b509be325864d0c764b8c06980cf09320b2c99d8023024e049209bc1db19c104c66a48d510e0634da002c781023e001465b813119860f940da8cdc8263176428f816519da09bc09b90c319c604c429a8cef198a1724a2e413784de059428f85d904e2447c2258761020617449ec8dd9026d09c636086cb139a156ca2e8554826318ec35c94a119e6147c676844919be176c138840f06e233241c185d1026233a21c1cced19e60faca068cdb0e0635b21b8c371070633ba138c51f19da019c229840d19d204c466493ab193a12045d9858d175d04c62db8131198a52ec0ee8cee826304140e4813084df176c03a8bea823f001465b86cb0d723334302826f04e2047c2b78528823f32dc0028ccd04de181422b92df1abe33ec0a985db08ae103c025803f0c9618ec2ee826b1aa64ecc24c8085005e040408f94150edd09be2ed860508ae103c025803f0c9618ec2ee851f1aee1d446b98499088a03b4042802f0202041c09081231a26463c9e9814f049209941378d531aae356c01a820f01d61272302d0e30c091d460818dcf194d18166bf8c051aa6095c01a804b007e35cc22387510a3e35dc3f38d5b0c0a478c0758ab50f0e482c689810722aa02146dc83651aae340c8764ab581d61fa428f8d770b6e13a423c8481114e329a3f3c7511ae6012c01f85dd0bb61f9c0728ca7010a00bc08383e927991f9e6028d5322c2355c10780f10ea2147c6bb92291afe35cc2238257006a012c01f85dd0bb637046538085005e04040838d13029e12723a8cd7f1ae6111c67d8751194e03943f38ab502a605546af960d1aed2ad66028d5322c2355c1078d7f04ae00d401f91d722c2355c078804b0bba176c046853b005e344c080849c8fcf35cc3a88ca701ca33ec6bf8447180a354c12b8035009600fc326863b1ab618146dc82c911761f9c29d8d130292449a3f3cc8f194d1d4667d804b007e1d440a487e71a251d46025803f19f635cc3a880eb1ab61dac3f3c53b033a34aa3b5d1610fcd1d464538d7f180a354c12b80351ae6111c55a87550fd21d443b5804b0bb6177401f8085005e040467d85d908f235a408f93b3285658349fa91090c0a53c42c984e8956b1b2c35c8049008a35bc689844b156a14a2602c64b0c76438c6028cfb024a12640da942b057a35928f1cd5f1afe1c0c8844c05980a357c6bf90e30bba147c6bb870322120acc3f98ca7036e3592884c60504d93016871826927d635a4025803f0c9618ec2ed845502de103c6028498a1c715bc0818ca70d961ae42948dcfa45237060d08d2a8adf147c2b78cfa97d7103c325863b01f64e0a562d3f30239205e6f684a31bc91f9e36086cd06e50e0e2e383828ec3190c32585d9223e133c86185a50bb6112c20785970c764e0c2e1c76904190c4e2cc85a70419049636585db0d720c4c2074005816232dc321864b0bb200142e18d2b158a040c6b980df034606746b28cfb0a3e35dc2db84451b8211e43b084cd1ade128c2718d7b0fce470ca1a945f037205d40bb92c916d22f9c5f48beb272e52ec1e18599024a2fc433086db102d)))) (q (q (q (ReplayFast.packedGroup 6 0x355c891820f00261d043ef878b285e02cc11a418b801e028400284010bb2177411b8d7303164fec081804f00a2333406e8d5b056604948699123134d062e0028109031508de05080df01d633343b58d5a823f003c06b811f28e64fd400284010d961ae411b81090a5908de05085d927f6040c033804f00a2270c666912301ba374c6ad411f801e028400284010c76177435c823706de040c66680dd1ab60acc09290d3023e0f8c85e436f8d96003c11b80230d9a046405080d721de4fd4695800508021b0435c85250246518c20e840527d60dba202c0d7001e02a423c90ef020a028402c805d00b600142008d53080a0adc6ad80dd199a04c46b783f108061f2c86982651aae083c991441d989a161c24e8c6a880b0284184c1a31ac908de05086c10d9a04866b980df01d633346ad916106e5047e69592c903d22932081c0390bba176c93c400f823e1014081800f01c6036466b80a11ab6035c6b48165041a077c6d5400fa79a047c06c80a1001e45841f38ccc801f4f340908125020604dc4cd80a100b2017402d800506120f9c6bb8d57224635bc1f88535083a4bfc3ee800f046d0c269e680a107ce344a09bc6c10d960c242ad4121823e038c07280a11ae604846d34103823e040c07280a11ae6038c1f68da68207101406b845909fe04dc08f80e301b2040c66b413782421164202811f01b2028406b8ccd026e02846bd4405823e02841d184050b9a12762df8d7a880b039405085cf1ae50f660028401074b192c31d849a874700142008c80861311349ec41ff82ca083208fc11f03eb00140c5c40127bd047e08f8cbb01d632bc05083ed194d047e0508ca7023e327406e8caf02430f9c9e6411f8142329c06b8cbf02ca077c2e3820c8143017406b800501c2036c050811f27de32740929161198232b40988cb907e217ac0908ca10316328c08281bb03ea10743bd93dc83eb04c465c8535197e32f425c85bf1bad062ea4d8cbe8243038408f80a127de049466080db193a45846568131197217ac0c5804b0a7604820c5c0050bb200f40c589a48243047c07080a101b632748b08cad27de04946608131197217ac32686cd0bb2328c0908cb307462e041c68cb48317177c6554121824200ec137811f01c2028406d8c9d22c232b49f78125198204c465c85eb000a1fcc65585df19461b04321864d0d9a176465a916b037e2e0452481e7018e1cd49d28b008243038408f8ca30322327a08fc0a10242047c9e5808503160484050876b023d062e01c8c2b04de4fc2090c5dd01420acc06d8005024a04846798cd10bbe062c67181ff061233b41ec804f19be07d461583651992336c1d281bf0e062fec5258417028630920faccdf19da338c0fa80050d821b2c662855b0a6a1f440e18cc3145a4eac0f443d981b60484184818b19c60014050812519e617741598cd10bbe33542f583e9074b33b467985d919b61c0c63e430981b604840c58ce3000a02840928cf30bba0acc66885df0072035c2ec8459074a0c2466a85eb134e05fa1d2c459000a036c090818b19c60fc4050812519e617741598cd10bbe00e402e80d7009a058c03e826119aa17ac1d287d308090e96107805b046d07fe00280db0242062c67183f10142049467985dd056633442ef803900ba035c24f83a5009a07fc22c816300fa101413087cb19aa1f5ca1741ff807204842ee80a10566036c668818b074a013424f8ce3000a0494679805d01ae100436586b903fe0f6466a826100fa05742688cc287b300141f885df07b250ba0ffc4ef01b60484050812519e607fc56243a5893e036c67180050142049467985df0d821b2c66283a508b213bc676855b0a6a07fc60d43a581b6331400283f10142049467985df00ba0e94676853508320f663ec87cd08090e9606d80050142016c06b830919aa50bc2f587dd0f1a4b1a184c04f02fd062e06d812107b212cc677417f83164f32098c4b507b1048609086b9000a100402593ab0d9614b2090c04b007202148aa80a122c204942ee82b300a6035c36681210262467406882d1074a0c241ec813d020200142ec8d0f1a2e346468f91fb041e0fc49928b8102fe1e2a1ecc5d90bb651fa184c0a1010a048401c81251a52354413781911a1904c60258039010a455408080a1024a1774159849f097212d4098417f800a00dc2ec820f0bbe1d040bf8c4682631b34050916100a6001401b864d0bb236646c68d4d1bc637d410783f10bbe17aca178c470fb21d048b5817f172d049622d8dd2824304840dc81bb25c612e46a6412181420214025803922aa458406b812101a2127c25c84b51b32040402c812f014201743bb87cf1bc604a400283f1083250bc9d88df508b2374a090c5dd01420acc042804b007245548b0805b05a204943bc81210f1a34c4a338d2e824b040402c812e824302841688085014e45842ee82b300b61de43e2878d024a04846c294671b2904966c994671b0504861c683d88143039c24e93b5009603a46d380a1024a00e40429155000a100436586b90a5a149409088a708f236ac22c805900ba00142df93d11b460fc4201857f0f9614c43b8412583724b8c081c4b91b5502860258039010a455400284010d961ae4b008d1a800b00140d48cb70142147c08193d11a15040e0028cb70142147c31d81250c96341408184990262) (ReplayFast.packedGroup 6 0x1b3c1ef9622859f1b940dc873900d600ec00b803f00de14ac2bf86f724ee5064a3c42b9807600e48ec411f823e1ce439b899c823f06e40358069007600e400b806f0b6a083439b89d703f60ae42bf814512ca159478b8e41203e3dac81a8199039a3eb408f8eb2857307ec0358069037216d41068017002a01bcb2c894b130a061c4e384ff09ba05dc7d542a7838e3db211bcfe30686400211ac6cf0a59087e35a86c30a59062e7d38ead1ec905fe23684fe82d7382478781931df504de0ab8f3282430a74454411f802e56da078c6d7244d031633e85ee81571754412878f23f9015e187950c80ab00ec01f85730a4d014e19383812c4501060c3919a80171b54b2a897880131b941938360800f011c021931d1ee63a3c00580070012386c020805322224e4c7b88f9b00aa3de414d88bb116a047c2ef8f9509163e4202ac0f12add014e0218e8f263a014c7ca80f302fd014e02080091c36011c7b9931d22224e4c7b88f9b023e26ac49785df046a57ac7c840418012386c00580471ee64c7433893931f36010422682351f2a047c4974041801619c40218e8f263a57ac7c880411f2a03cc09b4041a63a011c7b9800b27263e6c33880091c36047c23f892e8013001c00580431d1e011c7b9931d1b3612d47ca80090ce20b047b893931f36047c06289aa8013010ca158e8e800f010c74780071c3603b40044007800e0a540218e8f008e3dcc1758f7905360482004c007052a010c96c8e8e800f05ac00580431d1e001c70d80ed010a0b0c0c580aa800f05ac0218e8f008e3dcc1758f7905a2002c004800700a6015402b83070f3e1e743d687870eba027c0208ef3034a3db41ee8f8121fa087c19c8f71057e4e3a020d31d046a11e40238f730472091411f80431d1e010401d84811f2a03cc25a807d09f210b42188579004e0b3a11ac44d08963e5423f8f9082d7011c7b98239048a010c7478f872afe06bc7b6816b1c3606c40cf8ef31eb6042404681d7030905ae0238f7300863a3c1758f7902d6229c0c5c0471ee60914a84800b009219c446285f1116d05ae0238f73052a0a64090d1111ee103162ef8f91011f112caf5400b80863a3c0238f73263a349c692800b00ea023c17682ef018a048432a408f801601cc0238f73263a05ac10b808f0bee091a0b5cf8d00863a3c00580f31f2a01cc03a80471ee64c746938d25284a599c12385f322264c6c7cd809107f6047c46e80d5085627441e991871219023e0218e8f001603c47bc8f8d01e63e540768e1b00e6011c7b9931d1a4a192432982170c3a091c2f98f9b023e23744e883d328f2243488188bb271e0a6c7b8400b80863a3c0238f73263a01046938d250016049425a84c5097e50947ca8851042e062c11a85f308523e6c11b811f011e237443c895f24be01f4378883f121a4e340c0816b03d9023e98e80431d1e349c0238f730016049411a8d25098a2144a128217046e4e8c21285f70316023c020887b00fa4b9c09c411f823e1a5c7bc4237808e3dcc11e8235a63a011c7b9800b1a4e010c74781251a4a509410b84c510a212d47ca8049048e098413293a31ef23e6c34b89bb0be227420c5c07b083e091a092c0d1004e00940478091222654b4216400b80863a3c0238f73263a349c69282ed05d60bbca4e94251ef21954067941d1f36002c98e83fb08be250c0908125296642b2098c181066e4aa2092c043008e0124210954f1376274433f94a88243507498292008017010c74780471ee64c7400580551a4e349434b8f95089a12d427d84ff08f216d42e58f9902420bb41778655221a121429893911f21048625a812101a217d4238808f0ca9047e0218e8f008e3dcc98e8d271a4a03c413082eb063204c408f910b008e3dcc13080431d1e03c417583191a4a349c98e8131023e0a9c7c3808f024a3dc402085f50bee0ba4a3c941f07d23e041b6833d10de4b9a098c0471ee6010c74782eb04c203c4098831882ff113409bc4b509f504c615d8e1b05723e1c0d583ed1ed9049615282b5023d0486079844d096a5044216411f85d650943da85f505d1040e16d8306816701cc03b93db21dd029e28c85210da1016e1a08f3e80b3183c33b86610dd220a4433946d25ae47349b4400f8142003c6708d12801f4f340078059000a1004365864d0c761ae41ee83e7058e4fac296400f80b205ac02d800f01ae001420086cb0d7243bc00d80230a5a149409384590711016e0fa8059001e016c31d864b000a100406b93e102ca1b342ee86b90206049c02e82b307c20d6a02dc059001e016c08183e700bb4fdc66b80df1b4d016e9f58059001e035c326802307ba0f9c423405981421b0436681210142003c08f818b1a56041405986cb0d9a046406b8023014e356c06e8ccd026e354c00e812502fe355c1078005026235bc1f880a908f2016402e805b2646577a092c0a1000a1004869812482ff116c1329115279904de36086cd27d60db2092c0050142003c36580a71ab60374666802301ae02a4200863b0d72164c2c68c3b0a4a46442df81ed25c5029e0118d2b014e0c22059c0a11a56003c01c80d70bba040c66680dd0106356c15981251aa608d40598051133611340bf8136846b17741598005080204948698d2b02064b24617919b03d228440bd8a34816700140508d6f07e235fc029805b006e)) (q (ReplayFast.packedGroup 6 0x16445e8059135e01a4005806d063200f410e8361007a00e4723803b1e3a0f940d28fe080b3015c02c83c1024219bc262412186de015c02c83c100da01bc31286e900a615c4342800b00d200f418c8389024222cc477829d06c30ed481e429d80b2015c2b8868500a61ba4036806f0c4a0f041b7806900160c641c4812111de22cc14e906b0e760d844c683e70b06249214ec03b00720a741a18e04824300e401e86d70cb2183c82193551cb241ac19e81208713015c1e0805307110dbe02b80590782014c17d857906de0e2647888b91352087401d8039007a0ed479081b31c910dbe02b82fb0af201641e0806d00de1894029857100160bf445988a90baa196430790cd255609d40b9836f07ae21f49bd88af1162571c6638463105a0e221b7c60f0dae1ba401e803f2972412419e905080b301b403780570c4a1ba40298571007600f41b7805905f60bf42bc88b3115622a436b860f07a616fca5b833d067e3c921b7c6e90ae2242c2c488f080b3015c37480530ae201641e5836f121223bc2c4c3ab0b7d0dbe036806f0c4a1ba42b8868500761b5c32c860f266e1a6c9aa83d3106223a43ea805b0bc501662b8800b00d201b418c8059116658c4455405980da01bc312857100b2242447783d32b29016601e860f266e410c1e9821d11d1015e1b789c70ae2002c034806d00ae0bec18c89d713660dbc99b83d326be244202bc36f138e15c402b82fd118254341df89110b12275a02bc36f138e15c434289d70dd2016441690b327424a3c1e9915100ad01662e3836f138e15c434280590d35171e1b789c70cba197c49a88c12a1a13e42c489108b7f0c7497045898dd20e9c2b8836f25c20c741e388f48ae3002c1b7857111c115e61e5950c8ae3002c467858b06c2231a02dc33d00b513e601c803d050a0efc9c344e3a1a22174adf44bf87a612fa20ec3bf05890dbe1b787190e461cf21b7c03b007200fc293836f007600fc29385610b2a107449896271249107620e84218b1225e220ec053083a24b447888b9135219842ea8420898b0a149fc44bf84f6217a20ec053097e002c46d841d04da1a148ef88530dd2242c859928f112e59948a8895c897f1b5436e88f288f723e49af88ac8843002c46d86850e1a00e401f935f0ce2242c13d83d325161eec31b845f0935107600588db007a477c868890b1f0a23c21f0c47b0c6d0f7687390b307aa1ca21c4c039007e22b445c849509aa579a184c6770d35015e4b28911230e227a00bc58511d5002e01c803d07120f7402b829500161b9400b84e3136608741848911075202741e78e488613015c005801709c60f744d9821d0d6a0f841c48039007a01b4037809d1c9e05844e086210c06394200bc5950711002e1ee800b0712162c4c2400b80ae0f841c486d50b12005c868800b11d60ec493988fe802f0c2402b801707c21ba401d803f10b621648e6880d0e0a1c1c2b083750a561b3cb1188eb252625c2184c5ff07c20c242b88970861317fc1ee83e10712162420e40599366183c4e3405787c20f7418488b100ae0f1c4b886d7002e26144bc805911d50c261ee838908420c242c489b2884316244e34309802e0f8401d803f0612589a1eec73b07b90f861c4858b12fd0e261ee803b007200fc1f0838912610f861ee842107c2249224ed0b322a110861ee803b007200fc1c486d70baa005c374853b0ac215cc210884326d624b2210c91b002e1c3485987db123a14148c5919f0eb204a4494831b25410f7600b803b007e01b40378421093a131437484bf0af217fc31083dd267e245c293806b00de13e22bcc421097e127426280170dd24c14494860307ba467a2b8c603260a25d225fc5790ae2005c262849d097e25e22bcc57112d50f7636b803b007e219440683dc8ae3127426280170b0614ec2b09627132514ee01d803f0a4d13e68be857e89c71b9437088f489a30a2c8cd832f22fa091437e94830a5d12fe33186770c1e12fa262c421023a24c4262858f13ad131637082e8893b26bc4c6849d0842005c49289a90cee197425fc4e126ae1a6224ec5ff135e26a430393051349108600b872306c21cf220ec9b30c064c144e044058d064dda1f3c9790c1e25c21eec705061315842934017802e0c241ee893687c300ec01c803f07110f761b0803b007200fc39e83898a4e0dbe2e5849485d301ac01d803f00de0ba21b0c06b007600e401f806f0dc2149c29684950a1a4bda184c0170b162622177c06b00d201b4037860f13710ba629388450a5905fe0bf849a859f17548e242b9843a52ba00bc739002d047e2b286ed0e11005e39b82b9002e01ac01d803f00de047c4458585111d0ae600b806b007600fc037889f023f553c15c4017802e047c01d803f00d616d403782b98afe149a08fc06928a6005c2da8039007e01bc27f8495002e16d408f87191b7655b200bc1b90d2201ac034803b002a00fc037873905720a2c167801725521af436783e30a560bd42bf9659019d005e0dc8017002a061a167c2b9051606e400b8015030e0e8215cc11f03721ce408e86d500d601a410687190072005c00a803d00da01bc482818502ea0ecc15c82cf11da0f3c18e8281234e561c4c980cf0cae596491a898d0c4a05143078f5d03863ec2167c06b00d206e439c820d002a005c0c2890502ea047c1d982b9059e) (ReplayFast.packedGroup 6 0x5782310c70b0ccd183636b880e8c0b1c3ca994437806e10da2fbc281234d0e3e3a590c9063a4cd4315838e82270dcc1b58113297d17ae0ba92d28a77446405340418a7601042f58591123d17ae2c3853b808225bc2c5892289af4d048f085e080830104028804b08da133434585f109261004a4c84d70a7622444cb88d913220f5c3968867239a018c030806500ce46ec2f0811c8a770104028804b08da1334345949909ae17ac29d89770dde018c030806500ce18142c2897b11a225cc2fb89828c0b238c4da89cb13b217de1eb93328bd70104236804b00a217c424c806100361b842f590bc8be318e431f84cc8bd70f2c87745cd838a07347b445838d6a1aec2ad44f98a6a428a020c5b109ae0104448896f127a4754232858309f217348bd886322be17ac028804d038217be7c984a31f2917ae4b78891003a006c025804d1d1e06ec7508581031e140c28289572cbe4afa2e6c04b009a171e0e281c31d1d160e4488051009e012c1f6909505e20f5c46c453b911a161445140418a7601044a386e9128a4ccc49f455d809e012c026836907d20bc2020c887003a006c1eb83d51192010447d453b809e013429d84f907d60da229dc04b009a16ec7738f95038213ee2c3888c89f3014402590311d6a128c81544e38b6e40c226bc9a30b0e262a253c2ab057e11ee26384c10ca90d7e372835e88c30024973855c88430c9c37f929c883b45fc2bf4017802e317c2c58bde802f165400b43e7806203643a44389a94602a415d808a86931c5c1949378868b1bfc2aa855b028616c216fc41725a90b5e3768679082e181c2f687e109490b4e1b4928506d90a6e0658693244901be37486ef18a501b601980311c0101ae32c86ed0aca4d4a034c6ed0aca4daa02bc679102a1f8c26c924080ab03ac9cf40538cbe09dc17e829e807f0ea413c831d043a1b7c332885b10b2214c3ca87a721ce0a8c1a48199072900f6013802b031900ee27084d916d500e614582f280330b1416582130455005e2c68bba8013014c00440159d4e0b847f8400b816e0f4476f400980d201bc1c480550e7213fc01f80390016002424a892c801301a4037838900aa1ce427f800b007200fc00484951261002602a8739002e0054307806900de0024035806d136646ec2c283e6802f002432c865b1365005600a80550e72002c00b8009003224d449095ef105e1d2c868946f08f50066034806f0712015439c84ff08390056034806f0712015439c84ff001600e401f8495122d002e02a83890012002c4a587390b1e24ea005c0150016002447080550e72163c46a40158032015400a84d909ae1ce44c9401580d2002c0368057063201bc1c4847909f60054068803900760b4c14d82d71bf900ee335827700d2002c036805706321a1c230806f071211e427d8017001200ec01e8da91e5640fc6d283450686209ca7e882f10b61a7438d89c68033015c00488b90032230216bc0391cae0b74734405780ae002421089c685a701a4037838908f213ec01c803d007e414c2418e4c80af01a4037838908f213ec00a800b01a200f426c80571b12362c75d904f0cba0b7416f91892b2620b202bc01500d2002c1c480d1002e00ec01c803d00ae39e416982c51e720fa419e8f3085a70f8c7a082dd1e55015e00b83430682015c83a80391cba0f940d2900480af00e401e83df07d20b1200cc4d90cba01a4037838908f213ec00b803b007a00fc38586dd00321c6c02b848320a60d0c7a34057807600e401e8e0f0686393200cc4d90cba1a1c230806900de0e2423c84fb00aa005400580d1003201b442d88530fc6205434e86990bfe015c2538ce70822564caa982d3048e3b0202bc4d90cba0b7416b8dc92b2501561c4800900ae01a403789df00aa268427f8583083b00e401f849480ab015c4e78017083a2164406805485df0bf4a5a40558012015c4ef86dd00ae00ec01f80550a4e276c4b4856105de1bb4382441d80ae273c00489df002e0f8636e94fe8713015c005853b11ce0f8448a827b0012277c00b83ad063a273c32d838926690f8602b853b139e00244ef8017083a0f844d084e3118613e42c1c58f126d138e004805713be002c4739497136d107602b800b11ce0bec17e841d11850f8602b853b007200fc1f0893709d612521f0c0570a76273c00b84e326be015c4e7800913be196c385800b11ce19ec00b8069007200fc036831911860edc13b90d11b3a419c72983e110b5138e004805713be002c47383bf09c6230a20ec039007a10722bcc65b288514ee035806f28a61ce42bf853a8ae307140e68f5e802f015c47b873911da002400b88f4898b1be48e7438990a6439c1ca817b13110dbe0d281911c410d8632c951885d30cbc1b940098e6e1cec004871d05d1002602b89b713b61b5c4e7860f0cb2002c473867b00da01bc312803b001223dc1b088c30af20bec1f4869b10621f542f1805b80b641dc1a18f3486c3002c034803d00da0a5417e821d0632410a14ec277043a0ed486241218dca4d32055c665015501667948e55034a3fe202bc0570242016402988f3079619bc9fc8285121e0eac2b88057024201641e5866f27f20a1448783d3135e09b432c864904ea543417d805311e61a142df88330dce1bbc3dd9275137d048602c88bd0ae2048402c82fd04d90486029805911e6))) (q (q (ReplayFast.packedGroup 6 0x25d64bb897492d725a44b581c5038639fa568c52d1186522403e40e195a203840748e5695a338cc0728ffa94331f5c87440d994323a9c06c8e3281b7036c56f8ad09437138426e8a1a956b2ad47584adf81ca037c6fc4ad19c7e036475840db81c203a406d8dfc958b504c0904ab58b9a4072558c1c11d912abe0ab814b1dd92a9696892cd1d8d2a6e303957890ef21dc3078ba893171d7c4c54a818b7241ba50cc0e101b637ea496c9691259284622e857e93bf196c36a914e93b72bfc17e8aaa82ff05fc28049d98c7a193c24c49d7a3b61b6c68849d18d1a54c24d9c1511365112679884491ddd2416568890515a9273e06e8eb0939b188caf8807c938f07047ac49c18ebe190c39a49bf8b7616e485449bd8c1e180455849bb80863a224dcc0dd01c637e21fed23708560ff429649b7a4ee03421b8c04506e126d60e08f9a936705540a48f6a935f052c0ac8ef0935b070c74849ab838207147c749a983b2523a4d2c5dd0d9a08a41af44499e0221c47a0437d88920df24d1c0f90a0121c6082887093431be4193836a933b0f7c1b6499b889e151c0b1857e932f00dc91649938b6a1cf24c6c5b50e2a262e389873c93130fac89e49858e2a16ba4bfc327014d25e67218faf033e4052128c97904a2096c126905a84a325e482a825120c925e6127825d04b241624bbc25104ba3fca4bacff5049e402a2aac1b9038a06f43e58d3c8357078c2aa419582d606ac0ca487784da138426e8baa8f1f485c3c7938910ed25ce7558fa5038e3d8a4b8c19b033e38020b5d16302d525ae7ab8fa703823a6a4b4c969039606fc0e48e8092d3062c0de81bb1d0d0a9e4b282a703763a3a4b2cfaf054e3ad24afc07305a52576205802e92af0d2c87d494b8dca176437e92f0928b1f4c8a549438c0e14ca01fc03f21a10d36372834c927f042495b486f809621ba49ec6bd0d9e149249dc15502b2056c78649398c96190c2664937811a024c17a48b7916e52ea49ac10f297d24c63859270854f06f4153492f80ee56ca172c79905c924b674a8fa103823d42494d25b21962662492cefd1f4e0694713492382f6284a490c9d31431247e03c8127118524760f481ed019616aa48dc19903263c4248bc9152b76283a48ac17502ee2df2488c9111c2606747164911834206cc782490f88da1a2c266490d809a013c1b4490ba6fe07cc0f680ef00f91df60ba877c9213013c132807c91d7085411644f1836206ac78c44ef89e213bc03e4837906e38e480681b11e2120de47581a7106d241657e84d915b523fe2d581df0be123ee7328f3d034a405247cc07500f60c6247bc03b16ca2e3a01dc03b16c613745af48f5806e00d40188e4a91e7408c2ef901891e35124a25818c91df3d6c0e08ea091db3d141a0907c87871b9419483c328f9239e473873b154a161c54d48eb97223cda474c3d521710cae195822891cf2a6c2c68aae91c744441af48e184f60f4c1c948dd8da2149446dc4010009236630092928a671bb489c880d250e17b4299870491ab0ed454048d1866e06041cf48cf8dae1f5440685e30e0e086c1ba835a906f3c440d58e0a89a309dc41b42f98d1a0a2c122919b09a2533c04682f8919301e492e48c7a306194c3eb823f2905231618e82ce8513091414448c3abaa14a2460c4b30b5522f633e8677160922ee37f86fd218522e60459464840308048e0812e916f10849cb426f9b762ed423c859504dd0e3e1d6838e85af136416b48b5a8a6555c0a248b38b1a3042458c807101646ac36f48af864e0d6a144c68b2596109406582f9051a0a24404802f027a4a82456c5410b5522ae0bd8bc69153056ca0b489f84be54aa44bc3e52955224609c90e501922022447d6471011031e0a190af048a1a3495084271012031cacb4771808e548c3b8488b840a080c03e446f85fa53921ffc46f07fd21f63e883fe90e71b74439487b810e061243cd1a52ca921de19b87d690eb21048ab920e8bd70ecc2f54873806a00cc1d695aa90e307240a6812f28a243f2137cdbb0f16310a004c00904dd21be00491b490bf00246ea485d80124772422c00921b1210e004925e903f0024b0a480f801256e2404c00925cd13d600484f48ff300248de47f380125202196c00906591fb600493ac8fd7002492347e780124ae23f2c00925891f8600491f48fbb0024902431780120c5a3edc009235d1f6600490b48faf00248b247d38012456a3e8c00922d91f3e00491548f9b002487b402f801200ba03ec00900f91f2e38b818886e3053c1b84477829a10da04ac09508ed1f1636595d100091d7e38a95688a6b0bdc97d44e58d221a24123412f829a04ba04fc14f0a6a128c2b74081810203643af87630fd2027c05e82fd09c91ed62cf96168f5b1994a6046bb8cf61aea20ec16d0839040e06e81028f471c2c40443978de20e5a3cfc6d72c791e76387950e8ccf1944333478f8e2e49423c5c5872ad91e1e0af945c8d531a14354424b84964ba23c1c46d27ad1dee33f87e48ee3092ca33476f8a124a423b5c6f928f1108e28984228ed3144c64b47618cee2b7a3adc0d92c211d5e19995488ea31b9492c47498dca49323a0c6e526b90d6e372835a800f0114003472d83ae4e02394c6e524451b9e1e895988dbf1c44a8146bb8cbe4d4234ec6472b6919ae377875a8ccf190491546638cf2) (ReplayFast.packedGroup 6 0xfb439c82f71bae07d40058cdd08aa14742bf816307b61c5404382a925da53ac397869125ea557c0c34cdd843e0f6c66dc087198a191c39a4cd78e2a051437c932c998b51a405449b783ea1c5445389b71b361cbc10f848926152f36a45861c960b05140148511024208aa557caaf035e06a479f4aafa02e06d478d49058c7e49ba221c6392b1d0f6e22183db036a06dc7004443835e06a40d68e0887b738dc0d98f0e8123183c3038bcc80171c5400585c10e620bdc6eb80910a42147c0b4857f00f60f1c0938023021a18ec325849301520f8c3f040918016170404882b705860abc640844307b60f2c2e082f71bae0f943e1c7750f431e840d481971e0d1e865af819d1f611dd650185931535110e919844287b707d400587330e2a024415785c105ee0b0c04580a929d650dc1a1c2350e6226720a4caaf029102461e5809085831c54a8f4095996e0d0c78d4091801617042d6800b0b820244398873307ca0f7c1f182c1012a07a491987312462503c47b4091801617042d6800b0b821cc439983e507be0f8c1608095037207a498c82f71bae03841e382950e46024416891a905020d8cac38671067a537c8f383db0f861dd43d08b05060d024617b8dd701a2009c0488cb9120902561df809485570aac92b42bf83f62a6a04ac2f703ea375c38a803d198a0aac15f8655290e025408a8cd5a5fa1252662c2f71bae21f465c803d120b23dc22a840e8583002c2e083e307be0f941e382f71bae058c4cd9437042a2844aa9887d197216b4a6f81e70bee0cf46628cd5058206a47a542c1963a241416e82c099ab06a473e4cc596be0d0e72281991f610cf65018343067a2a6a5e3cfab148b066471f49f182d2480a041c965041e40e2005c3cb074e1ce417b83c707ca0f7c1df931b263227c416182af057a33146eb800b0a3e05a409393970afe00a40f6807b089e4b8c2fb818b191e091c5ef8083136a1dc6522858d1465002e17b8dd70e2a07d466481ed26564c6c0c581ed263215840058401191e2f1c3b889b51fd9002e2fb81ed2636087c39a8c8f0c8e124c00590aa99930bdc0b1857f172e115410f89b70e6a07bc32393e10289331638a808725da06240c68109021e07d4aaf869124ee53ac10f49f18e724c6c98c83bf07ca0f1c17b8cc50a3e05a46d0812721fe4e5c24a802303da033c2fb8c8f031627c481c4cc58e720f8c1ef83c719921b0c6624cc98e720f1c1ef83e31992230c2bf807702c6334637c931b24ee0b4a664c6b5198b1cd431c864905920d8c10a83689987021ca1d4cc1a5fa124a221c7152a22554c2219112997b145c0904cb98ce2126265bc1a9035a385265ac32706bd32c634b8e2e995f06cc7194cad83663912139c27305e6084c1164c938cee324a655cc812a1523b6476955298ff55d406949e38d1e133404788f7846a0db2476c54126350b064769050855b0b04156487d8c7e54ba01dd5090f9d002ea83803b10ee2c7447b89050016510c5fb84e11759163e4f183ad13dd161643e802e86872a6c501860f0c0e1614623433d8b0a163c5dd421582c615fc03d8363045608549a14237846e3c24786833d1e1d0cfe19f83431e720d04825433f86860cfc19e8f229493196c32f95e4940f196c9b68b909407586ca778c7e8ee3083c5018a070dd6292201fc4f7007e1dc25c8c6dd2ca90d0e8228f31068641d2158c049008e010c75f4267a5ba099c158923b0da1293e11592ef172103860708a4e9947070c0e08ed89943052c0ab8f82937701244dd4c9f8a820bdc87c414982923bac0a68f0c993b32740df81bb1eed32767dc81c31ea1325e50d8a1e991f07a40c5820e963b55ac26e8b1c99031174312948d00ee04124f8c9b513e131f62008005288a48e2617c7d709912a962ec91c881c3039c0704a4f81c203ac0718e3e949700cc01a80311c0529265ef86590c1a275c52b403f8c36083c5ef89b5148a283c4f5803f13fd26d62dd90aa925b0a9c49689b50d2e2a92479c45902fd10be265844f085d1dc601d820f20650fc675b8c2f1edd083e5278a4b0c0e2922082c44f2251020e7d88ff51d6e23cc7f78f6f205240b4082808305c2083c01a83f10ee130be0e6902297bf2f7c51f4c259dd63c440e68e7497d72fac5034c0583863df25f5c9e1141228044fb860f0762405a5efca4d0b0a28d24b5d4070b52366a0c5c96b0315293e3078a4e846b1af411a4b9788b203e45cb84fe93e3047450f8a0f13e2289c1b08a3e94431904b1b47cf8df20b4a01dc03b120a286c510811d143e0d84513411982321f3a47cc8f9125e15fa4dac9b51d4526de0768085136d2a967ec81bb1f29173674585cd1f1510be34784cf099611cc217496981ce2a920c5c18b12d23a4c0e68f4e96bf2d7c78a49cf939e2a925e3c11d14561bb408e860d147d2eae0dd81c31fa52ea6a2986f726362ea2557c151155d2ea688f855e939f03ac4e74b97a8a615fa475c8eb045a2e462ee86d096cb095412e9042944328842708a3e96bf3c2c34b8f1a8bbf3fdc34b900a88870fec2154407806a177c221840687cf0f9c8e192e491e723cc7f34237846e0cfc1a08fe4960b2c1479a82571e3d2c1612a825d1e492c0627084dd123106ae0d5855a86fb09741be4137927604da43bc87715372a6c08e49779c5239a40e58dfc8293054c0a881491ec1)) (q (ReplayFast.packedGroup 6 0x23e62e593c8821b147c08648c392f21f160d787c486bb068c0db8e1e8403288c2c68a1c821b293c24a403b821a257408682f71bae125401d8401000a32f2086c03b0402146408685c12c8908560d781ad1cc1043601d8381040200ec28c96450016080410a88c307de23e4348873702d215fc033803b0a321b9438a8731021a0d6c36689e306ba446a086cdc50219230e10085190076591417b803b0e621e1c88d42158076080428c964500761b94100816906a60d3c2bf80670246146438a87310da208549e642018e720802165c2cb035a06a4702420180764a34100803b07be01ec37c87352b360c9c272835e840300ec94687310076002c1ef807b05ee1b9488d816315a21b3c080c8e32b3500fe1f2928c80771ce4513851f149e125401d834b0a3214840b48127021643d4011939721fe002c17b8a11019e16b4461810107d21cdca84892d299600fa080ca27272e14642908169024e042c87a8a110a3e293c24a803b00460bdc067834b21fe16b404180db0202062c647897f194226d47cb820120fd293e2e58da08077289c0b4939721fe293c01d85cf03d900ee5278a27272e05a487f81ed144e05a403d8a4f0a321484093810b21ea4e5c01d4a4f944e14840b4812702164e5c38a873113e22ca49dd4a4180f64a52513ca9b07b61ce4461c2f71bae29044618163149e15fa461c3df0e7201ec66883df00161cdc51383ce86df230c1b781931c092a6e39c82f71bae29049848a4f88aa12524aec5cb0b822572520c7390e6e09ba515c191034a38a2513c731255d286e31d864b09250cae195910e92bb4c3430e48eba9be1a5c3d04585845a23ac012943a86b31f4c4ae858486570cac1ac49e38e9219cc16049bba71e48ec1b541198d9a1b2c08c499b833a3eaa30bc617231925fe50d8c9709b2289a4b8c045137525ae02480451ecd24b6496896489cb0844272491f9ef206ec7de48f391e612520cac16319ad05ae0ca816b12e2555477a48c386de3bda03dc07b262d0afe15f820e8fe71fcc4f847c5835a065c7124351814e0d3c4f8400b8e72002a142caaf041e2a6c0fd896484df1e2c137400b850a4dc4005433d836638fa166cbc716bd0b1e347932f2c310a16005868f050a0b1c35c863b0c9600149e887c5080236846d842c78b520d44347871526560b1c23686710caa0abc15483ef02de04145cb84cc858f0bdc29a80a908ea022c26682c30576578c0824285801616a43988715050a11b43388cb90936116464f8da1097214742bf923103ea17dca23807702de0b4a142c00b0b521cc41a88715050a14840b4857f00f60b3416383df06790b360b481050a6a0bdc1f1830f0cce0b340668023024e52444bf93fd097b35940d18d2a859b1f0c2f8810d05990cf61f783c70fc227c2142c00b06a20a141ef83da850b002c2d482850e6e0d4425e816313362844a9e833c897b002c1a884bd07b50a168ac8189050a493c92183370d7a1b3c11a891f081d12f639b800b0b520d441df8189097a130c6559553067b0cf404a44bd801616a41df818906a20f8c29a84bd10fa1cc44f144bd83ea1a3c38a82ab097a32acaa98c8f01291f0e9e8893887fb0b6416e8ea486ab06b47074351a7460d2e2e7841c862b3cac0cd8fba859732bc78542c7858a0b2c0864215a86e34fc3ee402d804a08aa005c02d0b82002c17b8dd70e621c5410a85210a32147c0b4857f00f60c541a882c707de1e1c3b542c786aa0d2c053863b0c9a0b1a1a8c127149e008c162930319890c5601685c10b5a00b42e0800b061e0fa41f6821502d215fc03d806719020414aa9851905ee0c541a887cf06bb34fc1ae812086a3049c9cb80232cc10c560b4857f00f63204082955306a1085601685c100160c541fe923304290ff618a802d0b820bdc39983fd083a0fac984878703be01ec94187ce87fb0c5401685c11902002c17b8dd707de05bc2bf845507b608d492783fd27fe1f0a1fec07b010e330c662818d11864c0c01486e504550c56016800b07da0c3c18a896b07b50c5601685c100164ffc1f483ed19021cc418a83fd246648c44cd81e90b590ff63ba8aae862b50dc18a9233246251dc1fe479f85520aec32a4315862a0c3c1a8d4370f9d00b6005802d0a42316428c8169136e158466e873905ee3684508857f00f648cc1a8803b87d600ea1a8c3510f3e07b43b58c7e8f3f1dac87f4351960a07a4041892d041e2f7c4da811d148228ac3cf8a26859718ec32682ca821b05a40868351014d3376016851902d226dc2b083ed0e720bdc6d08a110afe48cc18795f901a62c1451fcc8f0316020c4da8a41147e28ac513879f02392c1658290fe99b7446487a4cc9999206b40d78e66999339140db9016960b07c49248188936f59149cb4215a612578c2bf402d8e720bdc6eb800b1992085491992310afe0ff491b842b00ee1b94013802d07f608ac66282c4842b3324005821502de05b41f742158e723324005857f08aa087c10a89b719b9085639c857f08aa087c11a8cc905ee375c0058cdd19b62c1420e83eb221e07cc39a821529152c1617b857f08aa087c66d931903ea2c145e6c1eb010624b410787a0960b15fc03d8bcd03de2c1266ec4430e69332698d8739199215fc03b816f02c60c3c3e74cc980161ce41f48455046a087c66e83ed07b60aec664836c99bb) (ReplayFast.packedGroup 6 0x14b407f92f913164bf207fc50d03ea14b41bf80ff087a32042868399007a15d42d3873d0e261c7c97a94870d3a103a3b9c64b0c86133a3b2c55f089e10b22c2c5a5099510f62a1854903e10dfe3b2837f19010e6638b927c86ff4c1c27b929508f2375c06b806108b24c4c0fa81b90a6250dc2d385430a8226f439e83990e2657cc1e592f50b0a0634525807f0596479c47b8971029210f41bf81350c2f38640d98eea86ff096c3bb861706fd10f612d89b5035206b421e8df70ec60b7405c47658b4a32023adcdf9036639d21bfc7790f620dfc71a875b1d510e6638b839910be14fa3aec67110fa126a3adc7730eee1d743b2955d05fa1d6a640c14303e111de12c847688db11b4a7084c88a3b14748774c7f88da51a25f5c6932b425262176c2ed22092f7e312861b00e6099499380d0936b06a44da4bd9940616540484bd1857a43cc4aec07304510246048895c979b4b8ca0388a7285611b49404bc7a29245341844b2987922c169cb81ec95a3426484e906c84971004002851f0a2e23aca1580ed26564f8c30d8295121217a412549f7944e29144fb932a947f065c0d68a3f1c512ac6404954695373e847d886971f55092e12581a9032e33e2125ccfd033a3e8c7ce8f9f0682092a2efc5df2009293e2c9858715e929165228197035a38b2522cfaf0342390a51fccb11c41199e33381a3035e3eba333d015032e3f2a1afca3f0cce0d7c0d18ef4947f199c1af8f0e945728ac7d7819d1e3128ae0cb81a91e09289e9f38d7a93ef35f40cb8d4e93c752ac62c92b2846f06bc0cb8d3a842b085411b49cf921a0c5a4e3d49307b526f638e873c93731cf41e490ff136f4e5c0f449b5835a383228bc51706aa387c0d98ef486ab06840ce8e00867b0d5419e8f14850f11d414349a5859623dc34b89a506ab06a41aa49a5859623dc34b833d16bd23ae475803a933703ec97d497f8cb2197c4734979a2320db24b4c8d1272a049a1fac19d07e925765ec8bd0925b04240c6491f97260eac5a748f7996e32b478d47f3937a239a073c7f31ffd036607380d88fe72ac47bc419383263c045158faa83271fcc51581931c1d1fce5228f148f43247c7ff478f83060cd401741a5834a4072373cfdb1d46128c7eb4667836a0d7c0ce8fa48a3b19c41578654876328244f083b113ed0dbe1b7912a8a2f06a40cb81ad1bfd039e07389b88233012c9958085023110be0d88e2887eb06cc0da8e2487cf3c1c0d88e2e869718e4aee434392d2273a195c32b037a271a195ce9d03763a2a18cc5050dcd0b1e9f6831729cd080610085950402162c51d42bf8f8a08de71f81b7202108be0cb81ad1c5d07ce2908350807700ec4cd8f14821b1164280403b8352065c780400b80164dc401d400b8e72043422c857f02de058c0f98731125a002a10cc2dd07cd002e39c8c8103e60d2c39c810d08b215fc0b1803b097212cc17b8a4f0d1e002c38a9553191e07d44ae8094821b07cc39c807b05ee00ec347821902d215fc42e9233021a56f4a02864b058d043639c821902d215fc033803b05ee01ec42e85210e6e1a3c00587150e6210bca15810d04dd086601d937103e60d2c39c82f70e6e00ec00587150e620864a398189045e0afc1978236859b070c0e28e84857f47940c482f700f607d415f816f07de0c64339878e857f01ec17b857f10ba115411a839d242e199a11bc1f519a908be0f98219031250b439883df255d086639c8c810432002c39c82f700f607cc1a5834302de0fbc18c918502c600ec39b82bf08da0cac11782cd0986062c11b835f835206bc0cb8efa846f08dc5f542cd8d1e13341758368857f0bdc4bf42198e7232041f1834302de058c03180790e6200ec39c807b05ee1cdc347800b0e2a0afc88393d1098609bc10c924529d623da10cc49509324c8428e851725fa0fd4a209399012e08649a2802e857f0f8c01d81f306961ce439b868f0016554c137846d099a50ac3d088eb057e0b321a1c731007607cc1a5873900f60bdc39b800b0e2a21741a194192826008c08890ef0fe605ac1ef83cf134a0d341af43438e7215fc22a82f700f6217401d81f306961a3c005834312f225fe057816a92f311b4aa184948fe74aa4333916a885f1f0c26687f3014d0b1ea84868f0e2a10bc42880cd0c7e009cade8b8d058d25769229310925b4abc0c448f9a03a3da40e48faa88e33fe40e48fa083e74e8c01d41a59cd206947a0419588e2025a01dc00b007650ac0ca8519125a26dc0f99475010e04240f8818683e706540b485210a32336c0ca8519125a26dc005803b285607cc47c85610c361ce40f48a3e83e7173c0f9841c925b06540b4851f001600ec47c87150b821cc417b80af143614ea323ced7094642220cac73903290a1638a86390c8e1cbc66041958076002c17b80af11f224b48778027289e0654238802328e601eca1592952aa625741a594d7050925760f7930908aa4684249419580160bdca39942b07ca07bc1f2807b03ea4a54aa9873712ba0f8c37281951799257600594ed079d24b62e0803b00160bdc05788f90b5a24b4a5590ef004e513c64095530eea2abc01d800b0b820bdc05790ef0e2a1ccc04481f529d608d439883eb0f0e0db2496c2f721de02240578471004a51cc03d942b07ca07a40b1857f08aa454c1148493046a19b41e783df06bd))))) (q (q (q (q (ReplayFast.packedGroup 6 0x22ba1e6c92f07dd0e262458b9a857f0ecc25f41718dda308a07ecaab076a2d3a05fc0bf11e61cf407e89a309c503f60db8b18817f1cf438985af0b5602fc07e817103ca131c260879f057d05c607e80bf07d216ac2d7873d02e207a4a5593ff21621b84a73863f0c8217c404b808f0a4e149449e93970d861f441ad821106d50c5ea5593ff015d05c607e895f081616bc0f180fd017e0fa42d5873d010e0c5c07b9473015231640b88c7f08120e1e35a80d081fb02fc39e94a70b5612dc25787130b0e164407e8cc9295610a45dd860f176d03f607e838884d3053c5b240bf8e7a0f3405f88c107de500c1af40bf8b5e02fc0f28773057d02fe2d781e91502257c2d5849f0b5e06e41f78387035e02fc13489ae879b1cf41f783cd280652ac293917307f24f3a243c0f9090e528a4d7c5af27fe1c84b098228879b16ac25c85af0e7a07a41f785af29561c8401e93cf135e149a14cc3cd222102fe14c85b71d6202fc7f442999d663fac05fc2dd04a60a6405f4b6582b63d825b1c15702963dfa3cfc79f28550e261c4879f090f491424349e39f5e07247b648c183c616ba3ecd2eb219d0c5e0848087031a0c5c08494c525da4924b02440b93c6085218bc5af031a4e2418b87d906b2102c1ce88c114410c5e9c488d1005d05c61f78171062d2d7e83885b91ffd2c6672185b91cdd2b7e1e990f0857f257c4f182be94f729bc53d83b516312a065408adf1ff52c2e0da81af16bd2b7e2db8ffc95ab03e49764ad380ea57f2565c24506d10a9e17682a6870f0e1c2db85b920392a1637292f0937f26fc81985b7206d29960e181c51d190df60ad837c947f05347b549f1a1621cf24f1c1af036e16dc7204387a12e16ec80f4385870e0e1403e49d78776299210bc21706d127064e08a1707ae2b3a4e0c3d52c6526e6374913f0e0d26be1c090fa935b1b5c383499596fa162c5b144e7932a139a390c7210306060485886e1295616ac0f286e3271200bc3e891b10a5217c446490fe934742c4a5584f70c7e18e43b993b71345231638888c49317023c01e818d279e03242f849658cc24dda4afc95f0b7216ec84544e392ca138c81a49658b7216ec853495fa02616dc80848f3a02a16e484748ef8baa196466348ed8b1a3112447ceb5039a3db2203c005080e10dc6c3485f8c9a1b3442f916a90df4024a398a2a90a31ba4430480f8b26161c62d47dd9532162c54247c39796162c62244298b0e16445dc42ed88520f54176478f800a120c23e8cba8ef30f543bad34b21964a8a3afc04b00a2132a21ec243005d10a650983d313e50d46447836c85db0f5c56542a7973e29541e88b0a81070f8c04142738d7a0daa12bc2a711de2592128d5ed14ad092e12b825d04a20d8c81d422f887a35f207fc10f256d020e04186c10c860f7c07f87350a8a4f3207fc1f507be1b04366873d07925942068c80906d9020e07f8cab01fe117406883e501061cf44de87130e3e0f2c1e083df031214342bb82730a5a08bc28b824b0c361a2c214890f2a8109ce1a886fb0c3508be2d88a2a81ff03441f2808301fe1c5437b83df03e6269447580870312061c0cac10f0d3903fe06883e501061cf44de87130782062447586ff06a1020e04180d11956186c37d850d07ca1cf44de871306a20bb43c7408381a20f94041850d0aee065439b945311da2e5c6eb828509ee018407f85210eea23da0cac3df07ca1cf44de87130e3e0f2c1e483c1031206543c740ff8dee1c54286875f06a20bb411a818b081603fa0cac8b7024e062c011828501e609ca07fc5450e6a21143248194810703442bb83e501061cf438a86f711da2e5c10781f311ed020e2bb850d07ca1164389871d0e6e0f2c1e483c103121de494b878f0a3e27c445b81270a86008c107933d01fe08bc07980828f1f14b49e385168ef34c4c2d88a4482271b3c08940f18dd603c23b9c6e113c50d560cb835482a306043c7413782a204da153c173054d1db6387954a8ecf19844eb446f8cbe11ba081c24d02051cbe3e187728d3b1be4957464584b22d922b8c1650ed915260a889ae81d303a456f44e584be1392211c4730845000e0a780028a8f0f5491f451d8df6203a25dcbf909b22f2a258cc0520f110f66e881bf1a9d0fc6ab385711d06070c75342ed87320622139c4bb10de12c442882ed04e50dfe1f889ab135907ae045851c81a30f7c068417f83e25344087802e821b0f2c05740d1821a03440f583e5087a1cf4348868f1b3605fa0f5c10d07ca03441e5942b02fd0436068837f021a14840f5843d0e7a1914321872f06a107ae1f287130a4207ac1a885d9154a186c51f41eb8a862ca2086c37f01a2116434e9485021a13dc03080f30b4a07ac2a481070a8e1f7429083510c8a193c269469d86fe147c1a580d1087a19b428f88f301f603cc0bf45858b0a2b542c58aec8b0b16442c38ad286ff0f941bf443daab21cf21bfc0d10a2d0c1e07d84fe82ff07a42a281ee81ff1164280866d02fd02fe06e80bf0ece0c1a068c0ff03ca078404680d101fe26f439e83c1079215dc87f81f50e7a1c4c286808d009600f4422428581e6375a068c6f72aae49dc98d895f01a103fe1f280ff02d243fc372834f0a1a05a421e89b90b4e270207fc37f19e216140fa843d06fe03fc35e89bd0e3a169c39a828504dd03fe0fa843d0a1a) (ReplayFast.packedGroup 6 0x18e4320911107da1f74acd82f3075e1bf45fa861b0b0a0f4c8434055823a1cf4a0095a707225004ad38171020a111c228886b29560f8c1f2855d047e23cc02a886716962cbc5a48b271042571211fc6e101961a4cab182f5047e0a344968b65027a04240f440558db20c740b8871111e6219c4328863104220548648055183e4cc46398c3e80ab203436c831d0e2223840bd83950c5618ccb26805491c3303461e95c517cd21aead387dd04f221ac590858b167121ae0b8831d0db21e4c38886772b4623840bd83950f761ee48d58821102a2034435915100a9238633b8c0d187a181c299886526811146ad388e11582297c13c893087231cf437081050856238408e81710e7a1c4c1c8866d08a2440413a8931167243745604931863a16fc5768ae302f62aa48a8445191e6218c8af8451088f16fc223445195da2b8c56d844f82f62d32215c6fd215e4c144e8828908a246c4215439187220f4c2c24391823a05c42278391088e1612492c60710e90e468a48863219216fc1c88aec91bb1b0446e491d8de22592461c6fd048a566a295d3050bfe58b4383852b06ea4e5c565486f8b1a2bb228cc705049a056c18e84152735139e32d86d52c9d01564a98955183a181ca93952929ee20acaf38705049e056c21d8054898f0c744a1447b8dba24c2082c47b0e6e041223dc105001629ba22ac4652421111e86e8b38862f07a425c81ec82e31ba40b842938b5621ba086c58d16f9041639e810d2556041417b873d021a0f14a3983c10dc64e141ed410d8e7a0bdc0828293074e52ac18b810d0f8a0d7218bc73d05260e9ca5582f700f60414976871307b64a549c285191992252c5fa4293888e230c39e871305ee041418b94ab0cda57cc1e584550526145a22ac2f7285643bc0f48163272e15fc0fa845908aa5384045431789ce0434263829382d216ac389871f07960f240939397277600a4011891d03d20a4c23d410d821a0c5a461c73d020a1cbe39794ab2be60f2c0f681ef272e50ac28b472f85ee139c0f788a71652230a273c35f021a145a223c73d0dc21c4c17b807b020a24942d581e5286e111ca55866d2be60f2c9c2947303ea541494a84b711ee547c37e8bf4888f0bdc03d8535088e4e140b4848f10ba17c2223c53505ee4bb406d849f2c261b84389807b067a0f6c1e583c907be0f8c38f822702920b2c525872f11ee092c223869709cd1cbe39793190d161bf4a8f49258e7a0bdc0828925295657cc1e5938510dd249639e82f7020a4bb4288900907924e1248dc0df29c523ee9dd81f291c319dc95348718b1a2ce240fcc0d0b1a3082278d5810977432c56f447fa9da2e3a0c8c925123638e40c88e0a834f069c47d4477a562432c47041a789e2390c0d38e1286a353441a8444f983e113c63b410587d60412170c2dd05c2415a082d44d02da21c45088104889f2e3c61f913115f9041608284bb0ebe0814984807b103e076c06483e508aa113c1f6873d295602a4a9e8bf5215642048528f9b213e41cc738847f01d611da25dc3e5020a158408e873d2956262c3c996270c1e12ec8554a6f98ea163461f4105a89a041247fcfc51e6e066472f410587ca05b4082887111fe27c2438c00b14dd016e7e6907720d63e24826805b10e12fe672d8f2f03323efa0f5c1f503d61b24296424b8c8a092c823825320c92fd6637811c975731140bd8b94973f45ac1e74a6f987e163439b8c7493c7278c537902097371be4a1387fa972f243406849fd8a9226cc78b425b947628341d689fc8497096c1254b658fa245ca540d5ff22e5237635c86cd0d9623721ffc90d06da034436783fe91f32d042b28b2c8ff701e43fd48db950223e224bc6712616236c24b458f8b1e071c0e48e8e968f0a049dc4b1996323aa2335c66b203e19ac7d681cb1d65163e0e581c68897499422585268763163c1d849e394de278a0e3cedd1fa6071c7c64a6594ca590a2dcc5b91fb91ef65a381bf0f792d1e7e981c51d4129be5378bab1eb52c667d181cb20052be602480431d5d2a0654081bf03763e2a540cfcf03863d62537c1bf03763e324d7c1bd03763a12335c66b1fa206f476d466b837e071474f458f8b1e0ea41db8a168ccf0e8c05fc73d017e4a6c9ff94ab0cce531433581b7035e390a496c7d124c200ba390cedd1f1a0704810466ba02a06a42888f3d010e24b2288d015035a399205fc73d017e1c842d740bf817e1cf408e85110b5e16aca5590b10dc219ac32b87c30dd21e4c9a0891f131730ec2c58bc0923f21944068867239a183c39486cf2bb11e4e61f858b178919ae9ff811d295642c432b866b172a31140bd891e8cd71e4c04c866b171e29bc26347938dd21e4c335c6e9134630ec5a38b8b11ce306c5e0850508c60ea418e86d90b7e09e43358af9051231923c9cb8f183e30fc5a58aa718ce4a9428283a904f223143c982a29183183c39445118e7a4ffc2d785ab11820fe4a5590b1135e1b3c36185111316149c90c836c935f1b848b985250212262a4d1c6d70c1e19dc9a092d710ce0dd440a934707dd247e6118b95188a2d445e58c6d0dda141423188c5100a1602479cbf50e4903f607e83b9077629b2476c8ed07760ecc53c48ed95560ebc5c9479f923e0ecc1dc8b16898f1f14204440b91da31ea204ce3703423e92111c381044622ba1fcc3812b3e)) (q (ReplayFast.packedGroup 6 0x24945d04361815611dc6498361082a483c43a88630c0e18aa20acc551922113c27e934086c31bc44a68949180e2fc45ff8607268214140bd886710ca218c41088150fe2457c2c596410bda0d842c08231082a18a41c094f72bce0da4075824d0252538c2b5918a88ef02ac23b826d0daa16345c18bed07661a0c287c91d189111de64987dd170211dc28747dd8cb61bc41d9858d28da4ddc36d8c4a8f8f1bc42738bee88ef21d430382f28157015405584770f8330e4354c58d183111de23b8c1717ca30c45bc817b08ca30d4374934110ce219443191cd101a457c2c085030d522ba4b1695d9184d11de23b87b98b1a304a23bc4770ecf16345b844778cb60ecc25f87110dfa0914103959b08ed1c462c68ae0815702ac02a46f596b62e4413644f58c1e313a179c58d17090b561f08b14815702ac17982d518162e9464c86fd2b360914588827b18c619e43888465089e201cab88c8a85ab081c38686f10dea244c5b78b9d17421a0c37e832728f2566c9a08139025208f4122886710ca218c56788150fe2457c5c3850508ca462c2c5853d072215845b3841109ea174c5cc81e70cb2183cab8901b05aa549237ac6f1040e1bd43b3920f10ce218c3cc915f089e316c37e959b048a08c41c08339040e2bd41e9827b10a2206c17d87a3ab920fba3b3cc030dfa566c1c086770462091456e83d3228e219c3cc913710360bec86f8a8c8deb301c90788630c57457c2278c5e85e702ac3158c0b174a2d7464d92070db20c743768c630a0a05ec179462b8e1a1bc43158b6f173a2c6c5d086830e4a2e1c43388650a0a47345cc86df901a1b6432c860f2b4a0b3a179c2f3089d18ae36f8c030d0618aa36fc6770c571bc4103872510ca218c8af8361089e2d0c2c4847715e90d86378870d16562fc460386d9063a14140bd9516815702ac1b0845f06c218ac333c58d18b918ae1d985e90cb6163463086fd064e566c37686d52a7e1c6c42d8859102a313c30788cf0b0b11bc1e38aa286c31bc41b0850f241e16345c28b830dca196c33b946d074e247c5bf450f8b1a2da21b0c6f107660d8413686d50b1a2fb434193770cc231221b0c3b30cb612fc2c68361241e218c3a588c314b90d864618ad8815702ac1b0845f8b1a2e221b0c0ab040e11dc1d9858d168a31745f98c4f18c22bdc3b0860f0ece09eca4b8361140e10043d18aa3177e135422f9628815702ac2c683971706143c5c240ab840e02aa205c3b3081514ae5788af30a1f196c33b946c815716340558477a9664c14ab994c31596009c01e8ad3079e4e5c877816a81570ecc37880ab0817162425f8661167502ae3788af1157e2bbc33b80aa872f0ee40b0c3b3162902ae1d986dd12c9017eae2936f2601015e61f8aed16722a643e08c3a80ab015c39b805480af29bc02b805f015631c408e80551886308428286ed27461be41978bf72b8a105c40e882322be1fd41cb853d02e604a44ce90b68157017c08e80550156015a082c3bb01fb0bf44ef40ab8cb61b549d181050e3616341d383bb22ba2a6202fc11d00aa015c98d805f188655445fb84650cf21c3c2ec86f52be2100c5a7935f02c203f45558aff05fa09dc0558c6a8807490c3f5874880bf196c36a86f526be0584abe80fd10de1c6c42d858d102a2a6423b846e80af017c02a840317260474621817b18ea267c610871527461be45fb83970cf21194403880b104246acae286df18e22aac344894b2636015c3b5959b1792079c0f1824328361f42201c05f00aa100c537865b023a1b549d186f92a121dacacd81e7048a17dc476871b020b216c41081048807017c02a840307660432201c11d0daa29bc32d886f0e36216c41086f9064e471c9d187150ed6566c082868912964c6c12181e303ce1f442c6881517ce015c5da8477283611bc54c41058b1a238202fc055023a1e7c02f8a6f0f3e01549d1840300aa4e8c3cf81050daa5954438885908162034a5990af0a1e48dc29586ed103d017e08e93a314de017c201cc2117262d3c62186ed0a0a0c7436c817b05e60e5a02fc86f10e2043436a965510a6439c42c87a710b62054410867b0cb61be418e88732af605ec606896d11c22f9c376868900ae16141bc837708ee277c34c80eb09b6017c3e38c3b0dda216c8e68859118a178428384028b0b1b54b2a8859101a1c1c23bc60f1875102e1f0885b1042207c8e5858d187a589461d422d87a611da02ac05526ce08b420543979842310c5a68bf6845b015439e86e304590ae6a6d8372845b0ae402a873d078a2cbc54983b507824e24a559365183608b45d8964a8573015415c873d078a2a9c5a583c1271252ac9b292a5045a52bc5e242b9872e1cf402a867707824e2408e94ab26ca08b43ee82b922a2219c8e6858b16422f04228c60f25250ae659c8bb5057230ea223d0c107c6450a1cbd35f00a9015e32e8056847f13649a740558e7a041402a823f17290e460cb8580847f2e3c08e934110ce1e544108995295657cc1d383cb07c60f9458b8a7907222b244838b730dc210ac11f8b812b8a2daa1c8c2ef171505c618e839680ab04740b8873d00aa308c5d58c450a0a0e445a883c92956162c5e543918e220eac18e858b179652ac1e58aad04f20e543dc82cf18d90bce38895f480ab1cf4082805507920c9c1c094ab06b62434a00848f0cce) (ReplayFast.packedGroup 6 0x312a16bd35f080a0b5c23acc630b2a2efa16bd0c1089d087e055817326be0e9c1f183df0736087c0f181e507f611d411d858d05ae11b43b0845f05a911d623a826d153a316c62e958b17d911d6524938d047d11b634682f4843f02ac1cd83e3074e4d7c0b9821f07f611b411d846d0b1a0b5c994876108be2aec5f08c0b01e303c4588446d88da10161368a9d18b631745f686ed0daa19a4202446d949208fc994844f08c72bdc5f98bbf01e22a8a227c40b14921bc433b946d26ee1b745a0421f8156015410f83fb87f60e62209c58d18610fee2c6858b17650fde2c68be515d22ecc0788a948733305c2ca8bae843f081ca68885f07c6060c0c0817326be104c227821f047716346018c990d06117a10fc7d1005e0e6c0b987170b1a0b5c993868d0476450410f86b50ce619541fb83fb247a2f7c94a80792629087e3e8802f07361c5c1cc821f0ce619541fb852485af324c22f8c9517c2302c64d846305ad117e282915108aa2e9a227c44f1772165462d444f87360e9c52494d5047f324c11f86f3072508fe6498393089e318c5f8823f1779113e227805f17e5113e27387c7047e2eea225c58d0b162f72209c207072e4d7ca62900888172a8457a8bf101e22ef21cbd39721fe01c4aaf421f8af64e1463e821e8727314c62b8b3d1c3a315214bc65f0dae183c14b88ee8543197c17e827705410e1643181a31005048e33c8c61186e2ae40bd84651162113a055c0550e7602aa078c4d909a102ae05593a3024603c402a80ab174a167c1038ba1170e2e742c58b6709d62e642e985612c4d03c605593a300aa02ac09180f0868f07c40f7813d2a410ad6a7a91990f060322152cc9b192a181c64c4289940653ca110c3ab075e29c2078c0f10b3e081cae5959129a2584c01e810f0fae0a243da40f184420a94275859f040e174c2b0857b0afa186c15a80f104472c445868b032c4e2c22078c3471936325464582230d0203c4200841108d90d1e0bd91f307a64ac42c4886510c6203486488ab15be1a941a38705140653c21a3c26d16b22adc1c089cf15a10ad66318af518be313462d83d329590a96110859f0d1646643c194f509d61d7c06442239872326c6458c990dda1832064c41f070a0322110c397068e081c00b822105aa47c48f983d302f609ec11191470702218c86488ab07260e9c2c583ef115e2f7454382a5056a4a645e9422198c6316c62a806f177a08841e9865d0c0e0ce41c08bc705f60bf43d14347868e0e5e57a858b15ad0d1e00b84a10442088c16ac58b17c1088e37485890b162c92110cc63182e2d0c3788588824702ac9d182210156015422f8123044509fe37e8412844716345c14123868e2e043b3859f040e534413f83a707760e5c2c682d50b2a29dc1c0928d04462d843a083ef024613ac33882b329910e5e3778853216620a213fc67704fe1274429434789420d1c5bb8b130dd20ee45c88859101a102c3078b74868f1284378858d170a0e5c58a827f10b220341a3840b8daa19dc383837508950d1e3078b7e84ff476c2c68b7e84430154055822100aa081c205827f0d52199c1a3865b076611d423d86d52caa216c42c8815101a163462b86070b0a45c223dc58d18c111d633d83b30e1611d436a965510b2163462b84c7168911d61d986f516b63184429831d02f6439cabd427f84fe1ee41d9865b097e1c4213fc8bd0766163413f826d0daa143a13fc65b097e09fa205c59f040e5344ae59591007a043c463427f8de2139c57942218442199c37e841304fe0d1e2c68af684ff12841d98daf0cf609ec32d868b0b3e081ca6886dd063a1d3c0b981ef03da030c225838506ca107c965422189421bf4209840b04422b941368b3104fb1ba42c4422189421bf420983b30cb619dc25f8ae7119629744668abd15c21b543748859063a05ec3d3880d0e9e18cc13c827f04fa11ec284850b0e7e1e1422583750e0e0d1c30786190441112e37e859f040e5344225847308ea0d44558813d04861f5a225c68b0b3e081ca6884c9019253d422544c98d1654f426485ff09aa281a064c0c301921bf4212841f11222ac411e807c8897128434582070b3e43940f784cf09a600f487f85cb0895128637e859f040e5344193959b28f204e4121823d0941102e37886fd0826136c2c6840b15e1136e37e84130766196c33b84bf0b1a51b457944a189de04f43eb8842882727441444361a6de5712055c0550e720d8405587c08467175c385865b0daa181c375965513be216c42c8821102a2034a9485ed0d32549c382824d0826137c250815b0ea618dc3c6827b04fa08ca055c3610156136c5f28c3116f230b48f98c1702f6119461a8607267e219c4328863239a20348af876f0b02162c35195270e0a309c0ad93910bc1136e1b080ab0ece22cc3dc83b3095b163460a84158daa4d84b2a4361815606e41b08415192a302c4ee8ba51932318c23bc4170cfe1bcc2eb850508ca113c40388050fc620843f884ad094a198c42085370a7a1a5426d860924161e743b6876304fe02e220ac3610156199c22f83b3082a11dc02fc65b0b1a017c63044778b1a315a20ac65b19261c2c6008951129e302437986d50c0e277c38d885b10b2208440a880d0a6654a42f686990a32549a1b0c47706c2300c3418b9d18b656bc227436188ee02ac1b08b6f1702))) (q (q (ReplayFast.packedGroup 6 0xcbc37e8139019217fc223935f00be2cd45618a712b5a030e8a6846e80bf111c9af80c3186a2ba454a86e900bd030e2cf820729a20cbc37e8139019217fc223935f0de256b44338865102a203404c8b0d08de2ada04cc6d90301017e36c805e80a70bf433d865f0db21bb49aa869b106220bc029951280df2d7464d86d918721bb4631850523f232642238b110cf64d7c11d8abb0cbe0bf402f82a5192a1a6c9aa85d7105e20b43ac80538f220cec029405f865e167c10394d10dfa060409c884b0192205410f402f80aa02ac00b80cb26be017c13692690daa1ba411f8859101a0604061858d005e2cfa02fc0550156005c9af80cb00be060c04c965510b220342c6935f0132060c60a8b2d0dd20604061802e80bf0154055801701964d7c378806f0b1a017c061802f09ce2d02061c59f040e534406140cb8156015400b859f040e5344197935f019609fc37e8139019217fc0788aeb186630dc04c8a970cf603f2078c0ab26be015400b806f04da49a436a86ed047a08fa065c0ab00aa167c10394d10482030e09880cb22861a4c463831121ca11cc27784ce80df005c055805501e2030a017c8bd00de45140174241815616343858c1918ba318462b8b4515ee1b5433a860707720f844ef885905fa14cc551831b249d08fe36a871b0b1a19a454e41838daa1b74599417f8b1a3052078c59f040e534409880cb0536531c120818302fe109450c40c380aa005c055935f01e21634061423d90b220340c0c59f040e5344345832f0dfa04e406485ff0e0e0dd41b5836d047a090c2f9813d09de30ba061c05f0cb61b5438d8859101a216c40a86ed0b3e081ca68868b065e1bf409c80c90bfe1c1c061837515ee0dac1b695e7048617cc09e84d5185d030e2cf820729a20cbc37e8139019217fc32d86d50e36216c40a867b08de030a064c6fd22ea54f4a1f823f083e08f40c0813d1215030e2cf820729a229ac14b915303de194c06180c909910a5e8ba865b0daa1c6c42c880d10b62054376859f040e53440c0823f0bfe54ea11fc6fd2a7a50fc212843c81e316342cf820729a21a2c5798b4107c2216c3ca935f153e56fc15a8bba802f015439c801681330ee41dd8a68805f43445c88a9c802f02ac02a820726be005c01783bd272a23440b98099248609d493983bd0b1a03c4618826d1932300c2828455267d03c68fc876101e2119411f8c35152a30e4574865f2682219c431860522be595a11fc4650a0a1604403874d2ae221a4ad68c8a81e3302c6038a8d0cbe268c5fe4099877a02640788aa118c6317c11f8c5a81e30eec54f8aa3153a196c4d188e68133490c147829124e60ef407880991542318c62f823f8cbe268c626421f8bfe11ba078c40518250266372876101e2087c04c8a91182a2b8417e89df0c1e303a10fcc6115462bdc17e84f513bd026632d920f0a56219ca368795153e260c150892d0132170428840f197de2a2456c82fd13be183c5f4402f81564d7c01780f124d216340b384650476087c175423b96ba0ed455d421f8a0a0e14ad6416796560ed454640f180aa02ac9af802f01e2163461c8c3518622cd454a934110ce47342288c2681e347e4282858d01e209b464c8b5518062acc37686d908ca483c433886510422034641963f21aa0b3c6468b09063652f2078d1f90b1a141410380f118162aec64d846502ce201c2c0839102e6068410f919b1621087e17e86bb1ab20f8c6b141679576197c33c8b5d0f2a208440a95c5192a059c10f8b1082cf0bbc64540f18a0a19dc37895ad10ce219443191cd0f2a20548af80f108ca16040b981a102ce08ec14b82a123362c0a11dca710dbe239a0b3cab716b20a8458692a906360b3c64340f19656301c36f8bfc805f00bc02f8aa1076a2d0a02fc3bb077229aa017c02f165a305c5f18c191522304c5c884ad0cb619e442d8c11102a017c10f871080bf525c607402f880a00bc6318bf318c22d14551805f0cb619e45c8839310b6205427a846f043e2bda017c677005e483c43388630f2a208440a874b01e22a8462f8b430cbe57141c9816715ea087e14591a282cf0bbc62640f18cee196c1f0946d168100be33b8bf117de5624544401781564d7c00b924324e64e5413a817307f600bc28280f102ce11942c088070e9a2054434920f0b1a326455d8b112cb62f820b3c1670776300c16b8c0a82cf2a2c16b8a8e81e308ec16b81670b1a2aec0788be082cf1634605402f805e059c10f920f072d087e4338815043e2a8457a8bbd2cb6316a10fc3bb0b2a2a0a0b3cbf107762a22017c4050ec2118c2058a490de22e9c907937728da219c35086211775005e02a80ab26be081c0179565002e46140b5896902ce0f3200bd35f2aca0e9c00b83990826466c1fb401787be0f8c1d38207043e0b54225867705ae45442c688671042162c00b8bad2b8a2f6c1aa93972719087e2028a49047e11d4b10844e805f0154055821f005e0fea175cb35076a2a52017c173005e08ec16b82d58b1a0b5216bc67708bd00be9c4935f298a060c0c0820705ae49a452483970de219dc17587250b82219c1ed881521fe43ec03183ef005e0bec497869b242e17fc35e86c5236248f45ec439798c60eec55142eb8de219dc0d38725272e43ec1cb886703e20fbc1459217102a0bac17d86c50d364d241c986070c02) (ReplayFast.packedGroup 6 0x4ffca5586e1125e1494207808f007a156c362921682d30b5c03783db070a04963e2835d081101be16b83550276005c1cc8125137a4e140b493bb0e7a049c389810b0a7e01ba02bc0570b1a276c63a412587324e5c1aa813b002e1cf41ef87130e3a1c7c1e0850d0a4a0bbc0f492530dfe25e41b4834500e204948979305223d0bbe286852511ba4e5c084818d05de591a1ccc2d706aa04ec00b8517073226f49dd873d07be1c4c38f83c1007a14342968575060a150ca8f930d081d0c1628b803d06090e661aa83978276005cb31873c85af0d5409d831105ae0d7c39e8393a9564ffc06543919f4e067478842d78622005c1c883cb28560b5a1c8c35502761cf21c2d0fb07dd0c461aa813b0e7a0c449ff835502761cf418882a2860b0c1400b4355802e166c2b985d286a30f8c1af43298352065c77f4311802e0f7c97c913c806700cc01a8f08860b050c37f8350854752aca6241f1936627f40a78eea83df07c40f7813f2a410a3e024804305463b8c75c8ee113623b92134c269205e11048124269888a10fc8134137826e24ec19441398aae014437d831103d904c609c8131051d05660ac826885ab1bfc182423f85aa08fa19dc55f044312d411043158dfe0c52188c08706210ca6803815302ae3c5a18ac087230e0c46b0987e5027e0632182c143258644f20cccfc91cc6066479d4303859e0c54224819b085d0bbe0f185a50b361bfc8c38369068a547c2fa911e85ab0eac1da82d485d750ac1878d9a85af050c0f442d594f229ec26e8a74859f3f1c79c81991cc10ad69cb835e854b42f41ed86bd010e0e740c642a38092010c76642a1888a4e7a149c57322dd08fe11f956a850710a43c94235811e08d209dc01701e303c42d393a32a9e04ec0a186f707d644f44bc86bd0d9e2ea429640f18b4e53440a1964703da464c8c3954f0dee584c01e80f129b6118213ecfcb1e7a0664732423f8b6a2c7459141838306124429341838a52022c0c19454847b0594901423b9e4e394c0cc8fb6803319c400c41838fa20a0c062cd6900d753ac2934047843a19941514017802e011c39d8054808f011c13e80170dc216d402380c500d61cdca5583cb07820f9411e858717c6304c5968a91183208ec32f934110ce10ac40a9603182101ae02380538b22161c5d7404780d6011c8bc805280d7005c39b806a808f005c39b804682473d240d4902e808f005c0c1806b04da011c9b38ba32802048a023c18300a6005c035826d09ba19e42da80c50b561b840dc86f10e4a219c2c382a129560a4c1f183cb07820f942b085630ace2d7c54f823f060a0c0c023842b18a50a862c3829b8b222eea035c05303061594149858700d50a4e02985b5018a16ac00b94ab07960f041f2823d09c640d43fd8197035216e487f8f4c847b19b42d582f70e5e375c149810929a60632035c591177201ac5db421f9c8206cc78b418383061cdc00b418380a6161c02980c503062fcc5f78bed2c4e2fa20c1c56517dd005e062823d018a087c0c180170b0e317c62d824180d63132023c2fb10421f8c20b87a5048212ac02382310ec602c416d875505e2237a120c8210fc6105c3d284a50956119ca19421f818a087a11ec181002d088622684fe843f37bc00b4183818a164c00b40c5a746087c062818300a608f40298221048209f42c38c132682219c8e68451181d09f62c38c148483161c5484221952e30dc9b38c3304822dec18e8279183205ec1ca87bb239a114461440c580a609f40628587168223e459f96271675031610f827d0536014c2c885870542159416786f1056a0a9411094ab07c609fcab190bf0462031462442cf878252ac15ac5870b2210a4b138bb685432eeca5583c104da0a84ad642a58db2159437895ad2c4e219440687050c0e2dfc623858904fe2bba150c98112fa2a7c5c28c7918950a6e13e829b00a6164c2c3880f0aca589c626429b80a60a5e2c9858718bd0a3e1d989d684fb087c029827d0b0e2d1213ec0530b0e318462e8aa30db213d4892884b239a114462742438b22161c5df4241abee235211fcb850b122bca11ec587165908ee5b88ae104fa3052110cb830b122bc210fd4010307264c02941818b6a13b209ed06320820d0479641398262088458d4131876a0eac1dc8a7e81fb08ec1dd83b914e503c601e890d031a04f406840cb815a581c05740c9819206b40cb8e2081933e840d08e32813302640d681971c45026604c8fa28187030c0d481971df1030e7d1819d1e19026eb0481a9035a381a04cc1a11c69014e02a873b00a501be0f6805fa72e145a029c02f2746005a017c055015600bc194820724860ef4927828f07023e143d483ee805f015400b80ab005e47e4037935f088e017c8f88053013209b45aa8c31156632348a88867239a560c641409981322cd45ac8ac316a629c4ad68607018502668f891f3093e02644b38963186a2ba41758a95185a1b6432f827705fa175c303830926aa20c4417837706f244e44068791104e20ac38282a108d210ec20c809b28b50266ad68867239a02645838a6311b22c0a04cc5052b5a21944338815239a47cc06486df0132239a064cab70133280c2374053982e316c62f8b4315ea315455086d90c0e0ed4237805310621ac4299405f888e017c1368b5516121ba404c8685227d017e2cf820729a2)) (q (ReplayFast.packedGroup 6 0x1e4a46409d8bf210940684089802e06242d78517010b02243e7403d802e00ac2d7804107be1cc44c2803d0096021499585db1ad24e5c068403d802e00ac2d7873700820f3c1ef87330e6226142fb809d1ad200f4936826e80530514014811126b503661618985018200f204ec3cf0586005c4c285ad0b5e4e5c04e85d92be200f4045847301a1030693694e8813b4e5c169808980ee25e2020c0170312049400b802b0b5e1ccc020942b010a03b4a038b470502211a020c01703120ad400b802b0b5e1cdc00b8189027d00ae00b804124d645fc1f683eb0056150c2a085451b6a05b404487370e6648c40308017031225e41b687cf0eae0cc4060835904dd02260208017005636d407780fb0a820f942d885f113e100ae02083eb07da005c8bf83e500561bdc39b85a30e66022404e87870aa203bc918801703124e5c07b917f060e49ac298862302a60d8c1628645026208ec47f8199059e0364222939d0e06399c76b864703e1054e8b7836a81e72d1c9c7409d8b461bdc38a809d06da1af40f2916e813b1bdc38a836d0d7a1b3c2ad911f0d9a08f48f74089802e15c407a8787011202a401392668113168c00b80f50626018c3c385710dee1c5404485d906da1af40c14089802e4b8c044926b0f9d02262fb82f5051a5152015c04107d60fb400b917f24d60f942d8849f0e7a022401587870aa615443fc80ef17d652ac0b4809d0c4a4a5a04ec01703124e5c07980f70c4626ec125809d02a608ec47f90911cce423476b80d9088a07c60218218813b2fd410780910fe6138404e897682d3110c48284cc81ef05a45fc40f3802e0a9c079402b80821cf41f5802b2cc503ce53d88fe81131c4c00b85b124d62f3407a8787041a018c44b92bd015219bc9098025004602243f380f28057005c0b2820d024e01840154041802e062407b80410a2e1cdc389822b0e3e1c740f8854311f507c600b93970a1a16c429281f1002e16c4a82808f0a1a4e5ca3d422b8082005c0c4812483e312cca3d4041802e03dc39b85b1031207c41c983df008107c6a0086e10a1a005c5e6873706be598c29683e30a82151404193c7031609b44f68a0514aa284c5f582ed0ee90106a0086e10e6e1c4c9cb8393019602cc38f80410a8615dc4bc40418ed2143429288dd091a10340208625252e03cc349808b03e100ae015802303e103de07b8017031208ac1f18124845703dc28680170312049428b83cf272e1cf438a86f728a61ccc13783d903e6156c46e823f260e1fec09392030052148c115875c847f32e424a887d223e4e2c09940f781ee0f7c00b81890e7a168c971835f046b4e5c09fc18b04410296052930321f2331207bc0f7027e020c0f7413f8e7a1ccc07b83cf28a61bdc38a82c311ba00f4045813f0a4e24f49cb899c84431dc4102c5870b2628ea07bc017031203dc2a185770aea1cf438a85a326260fbc163835f0a42147c50d920281ef005c0c4873d0dee168c1f782b501ee14342ad90f9002e4b8c0c4818b040a257c3b84205802e4b8c0c4818b0f3e161c12d4203811e1b142ad41f18dfe03420f7c80f14dd07962ec86fb0479077e54f82fd15e507660ce8e92835706747d4416982d2067c0d88ef882d3381c0cd8e2282a70f9c0cd819f1c2905461c283da8293090c3e1413f891253ea09dc3df07d60f6a09cc1ad035237da07cc0f91171045699084990fb645aa079c6ff05a503660ad81531e75026e38b955a80b715240f8403d855e0b0c32a401780b600f40b281270216262400b405b81b200f409d80170e7a080c10283eb07da0f9438994dd02861bfc8c3913d06d2243435e86cf06c642f462c86390c7e190433680af0136266c07985a5115a07640ef8097108a47b448485f90506016c19f830280b708fc43b805b11fd03ce89e86cf0dfe050c11a855e813703641cb406f81d60a82001c045000500f600b806f007a026c08a939701e607a418b828481e74e5c4db80f30442527c3fd84ff024e114c28a855b0d6a149208ac09b007a01bc09d801706be145c07c81151bae1cf42d283cb2a010456037803d0136145c9e38526813700f400b859b02722c141af403d80de04ec01e809b21fe036446494ab0e79036641a8016813700f4037813b002e0f6ca6c80f901b2045404d85a521f24c4c6eb81ab00ce144c28a81492a41026e00b813b007a01bc1ed94d901b2045456a848d01f2026c6eb842301f25364a6881492a4207bc09f8515067505260a8924e822b1ad462c873c81b3166c2e5809ba9a20c5201ec06f0276005c09c873d078200f49cb90ff02121fec0c685a52c8d00f609d81390e7a0f041e5871f0e3a1c4c00b806f007a0f7c1f181b90596026c8f3825902d2020c9dd826d060a16940f181e50a7e150c45693070292036408a923b2a3e25c40c68a4b06d2192494a807f046223dc3808ddb054a0b4423691eb0c164cc2152c2a50b0e2bc45c183d318b90a9663b8b8f107e2bf20b4c13b02721cf400b871d24c504e600b806f07be172c2cd82d4807b2b54a6c83cb077e548401e813f0e7a166c2e584eb09e6155c09c842c80df005c0b4806f054a04941af939703d2494c17542a580de0b5c9c283db02d2271c15d82a9010e0fa41aa813b002e1cf41528c590056007409f838685af05a403783550276005c18883db272e43fc39e80790a1a) (ReplayFast.packedGroup 6 0x14402686c10d961764a7c965d276225844ac895b0c0637d209fc0050802286c13741018b8612f207bc5b50b3602aa04bc06700c2140203fc2371a5a068c6b3407b83124bac88e4073806238c202ec381115d015e08e898f0c062642004c3e507c603dc02b85d90c3600641e383c9000a1004321864b0c9a176c1ef873d020206e42d481e303ce169c17a843300aa04fc039824900f64c1c6b48dcb00ba0d5c004828f00fe025c0578479028a2a946ad8ddb199904fe36086cd0619040600c83df01ee015c363813f020105160fe840727d104fe2a288dc820352ec1e386c10d9a040207bc0570d8203da088c6ff150a153488d405787ca015a02fc6f92235015e02f805681ef51e400c405f8e2a03da02bc0190792015c39e85a70b52017c02a40578032015c1e488b70ed61cf202fc1ef052e06048e585870b26090202bc0f70e2a017c00c83c900ae09bc39980c5001607ba076c32711c62682045c61b15a618943e6845b121d017e02f80190a2e078c076876b0031017e00c83bd0312145a02bc019027e0d3c1a980570222192432886412a82121ca15805f0ca6124c099808b03d2154c39885ab11761332045c6410c92194424386532a82124c28f924500c2022c00c86e503c6042410b892c827f190432486510222022c1ef813f04262f4209fccb50031044602f80f70ca6194432080190792044428b834f0e6204cc24d826e8223078c3b540f7803203b61e4873c80bf015c02f924500e200640768ac500ae006402f876b01db19043248651090e194caa08493248a0184a15808b00321b942d884cd22660cb42a585ae80bf194400c805f01da22dc3b540ed80320ef402f86490c82006437285170e620b0203ac157027d017e3288019084216ba02bc3c70033006402f86cd0c9a0e7402f807500ae1934366801922d650ac36086430d9a17642ee8c2b2c1e450407b4075877e006202fc01900be42dc03a83c10031026e1da8a0880eb01d402f90b7003101d602f805700321c5c1df873d07ca0f7c39983e3090e1a749cb809b00e601d431288eb03dd026e00c805700be0efc922915280bf006402b805f26be51d202fc05f00320f0402b82a326be006202fc057010e006400b935f065e1cf43989177133a433c00c805728e65364a4994c5065e1c5c510805f00e243fc0f78ad3155e2c2c4af80ec80af026c3668057003219348b5409b80ae006485b83e500ae00648708717013646140b5839f0d7a1b1419b920324320f3204dc01907821cf41ef809b022104fe0a6815b1ed504e609c81c903863e8a09ccf61037e3d4a098cc9d08e23d7a08cc32f0dfe2672088c0570a2d03de15c836c80af015c00c871701e6582c0fa40f3a776237205fc16707720eec533405780ae02fc00c90c1002e006407b83eb2c1645fc07994ab150103de00b80190e7a0fac867869d0127024c8bb40f587720eec4f040f3a71249aca1b80d986d24e3412340bf80ae00641ed939721fe4e14031815101b21cdc1e294ab0dc202fc497922f0a1a080c90b40ed823a07bc3078c3b0b1a31aa06cc01900ae0f6c87d873d01374e5c34e405787ca015c87d939700320f0434e873c80b3016434b8e6c80af00641e083bf0e7a0f8c1ef87330136015c0ca95b680af0b2c00c839b074e0bd48f380d105ba0cf40f78a4f0d2e015a04dc2cb0032479c39e80170736526c06882f505ba0364293801901da13dc2458485013503b600c839b0e2e12bc1c4826e81b3158406c800b13e503668f380d101b20714a1b821e81b303448f381c5039a185a06ac2dd01a304e43ad40cd82f62852060c4371b79029676f89ab2045028e7aa81c11d31017e200800500be0bda04ec15f0051022606a960701a501ae4da8f13036638f202fc54325f901060ac8b63147e401a015c02b1429002e041800a807b1434a3d402d805a38ac0d68fac805b065c0d08e40805705ec51c4019802e062401585af0b5a1cdc3988733007a0f94935841d07da0fac020805f003203bc25c802d0262066416783f50b6e245c77d402d858a2d1c01680cc8033005c0c4803d07ca0fac020802b0b5e1cdc39883ed00be006409888ff07ea088473b81cb1df5006600b926b003209ba02fc165272e25e2020c03d002e00ac20e85af0e6626142b880411ad2005c07a9245257a15c40354041802e00f42b8802b083a35a400b803d0ae200ac07a83eb07da10748bf83e50b5e1ccc39885ad0082521402f808f0a4d01062b88189130a03d43c381190b5a49b405182ad008244cc05283fe8083028c07a820d00c6034201ec03d07c6005c0c48125007a0f8c00b818906be0104a15830f280d010600b802b0b5e1cdc0c48234807b005c01585af0e661cc439b89850b5a062401e807b01120f3c02087e103e6145a020c2f7002e0b0c06c86b90c9600149e88401013a010450d88a6813b0bdc6d081eb0a69022603d82f7002e0fbc0b7857f10ba1164092805f808250ac45394070ce246a407995cc8083261426689390be2030201ec017005616bc39b818900820f7c01e805f0a2e4e5c00b85ad098616bc398808912f25474a9e4089802e16b425c84c1079e16bc3998731130a021424b826e80bf00f400b818900be005c01e81890a2e005c01585af0e6e1cc4399804107be00f41e785f7011257c40c485ad050e02741b489792726)))) (q (q (q (ReplayFast.packedGroup 6 0x60c39182708307014400e801b009a055c0c1855705da061c15441838ae6060c04b82ef00c60184028801d0036012c026806500ce09acaf889cd057606340f488991136225444688830c0e05ec37382d7031d0aee15d826b85de018c030806500ce1cf438981571136229413582cf110509ae37482ef0aba21fc2c481b31101083638b81b28307018c03081570419025e031806100ca019c183830d09fe025c10682c126fe0bdc478409786060c34183806100ce13fc00e801b012e16940c38182812f0c0c18680970cda0c1c37082ef29a209ac44c808321790c1e183830d8e760c0a183c2ef060e13ec02a43078606005c18395f3012d0c1e00b85b50dc602aa182c895110e223423b82bb11050c0e176830302a6081ca6841538b42054a181c303133e161c4c343038b2616344b742f780c60184028804b041a005c92189a927290bb617782ed11450bbe031806103720bdc10682ee85ef0bdc177c01b003a06e40c382ee85ef17240dc804d0096006c00e818705ee0c0c0e3cf5b1d4207340e3430382ee05d448142f78372006c00e818700c2018c00e801b272a438409390ef12210bd60e68f5a859f1bfc16742ef809601340c542ed8b1a223202ac05504890bae1c0890c827f56b409f42e585ca219a16bc5a30b4e221a16ac59d0ebd0b3e19791c684af1cec4e5418f809a012c02884cb110e095c00e801b0716063a163c4f921410b1632c89a28583018c03085970b4a083215dc32f0df2471a15cc6792bd10ad63428998855b2ad465185cc85571a4c8a0425d83f605d41d58faf07ca3f2a072c25904ba1a6a06fc0df01ca3a4c9718e1e85531cec0c142a783ce062a0c1c0090e6e16c4a5582a70a8215d40c1812513360aa20c1c6e1217a190431c87130ee6060a154c6e1217a18e431f84cd0aee5022153c6e129561434389922f24c6023c0f3947a83ff03bc0ff42a59ff23b140de8fb88307060c2f842a3848a03045e6871313c6079c28b422184ae079c11042458ee20a8c1e094ab04890a8ea008a0f1486047439b8a470dd219dc4f58279048a28ccaf989ff0f7e4952122ca1f0b1628ca0a0c6ff23460914857868d2a720a34213851d1012050495042978716062209ac7f702690a3e1a78166850f043c95a41d78212075c95a42858bde3a3a03ec20b041201f205cc9d3171100368e18789001a02e2141c6930d1a447a140cc750aca09b2135c04d23ed096e0d98018847708ec017424b8daa1ba4ab04247878e090e94681e70ed509061ea83ad07ba0e3c4298863218d04fe8cf933081eb03d409f423f8cd21c6a11ec679104908ee00b83c3015508de2c68ac6846b1634579422b8d6e1b242944225906a02aa00ac3fd0029088678c8e7b037a3c12089c9d302262e2210cce270386385a10bc177124503360bb80cc822305dc0bd8a16800b001408840f9800a03e2109c0052a99083e00292028407001429d41fd800a100a0fac005150907ce002954083e3001415541ef800a25120f5c0050699079e00288b683cb001425341b3800a1082053c005014d04ce0028132834b00143a44199800a4bd20c9c0052655060e0029310830300149854121800a04820b7c005257d05b6002912082d700142a54169800a19520b3c0050da1057e32d95e682b309ec8cb4157ac3a005a07ac3b3077629f204dc0f5013627ba07ac01701e9054e2da859b005d05461d985470d3e1a949e2414d877a1d420a5c17702ea2e1a0a2c3d507ae2b3209fcba1075e2ada089c1771241040600287170e92480a07dcb0f07a22e8a04ac16b032602541f180fa80b320dc0d283e300b103ee34b836e81e71ba43788a2e818303043de8faf03963ad2060c7bd204102a639c8b9a814305cc2c7409f8d86044a048c0df013d015e21d8370809f271c1af400f87aa24a2002c00529ba00141d1800f009e03eca268dd728a61cf2027c13f001f0e8c2e78005800a10042ec85dd01220284032804f00a24f0c00791231afe26444d3822504524fd42c989c2801f028402793c3000a100404880a90bb2015c07983a508ae11e4026800f028a01440d781fd00120302079c591029902a6050804d001e4f0c028804f000a10046948de5029602a423c83a508ae10da054c0a10122018400d80a902b10286002840101420e940fa93ab0202001420081f501420e949d580910012289a050c09102a607d400284010d8e055c0a8815f194e120c050858701e606dc6b28357044a2eda0afc09102ae05440acc1af035a32cc0048cbe82af054c1d1809102ae1e3c0508159194e06dc6bd80091ac905662dd81ad1975055e31d86b904de4fd485e80af05ee020c141415182a2528a0a9c1571afe0e8c642826b0bb2117490e80910d9a1b1c0a980f306b600246bd41578f021fb20a9cb57015e05469fa826e814304742ec8bc10c062f0a048c0910b960e8a048c091000a100450d80a1029a4fb43c7414d8bb224cc4958603124d02860258051127200142008a1b278637b4679847d102e2462048c3a30b960e8c2ec85db02a20e8c04885c11af502463c080050802286c2da86cb0bb61ae40a9953501420014048878f08fa4eac0cb8d44812300142008d81143637a42ec814d012237d20a9c5c10745053600285d908fa05345e78bd70fd24ebc3e4931f1bc905462b98b8c829b11f42744145a786) (ReplayFast.packedGroup 6 0x5c1e5803700c202b42c380af146d04ce5c185870159040e0568587015a52ac081859116c1040e05680832956040c00b818900320eac09981111f9504ce01b8061015a020ca55810307560c7437480170cee4f142c88a1c8207164458f40af967e1de454e40ad810602b45c780ad002e062448b8061002e290c1ea80191fa502b638980ad0792005c00c824503120f9408d40ad80c2500401b94ab216219040418017015a09140ba83d52742218c86490d703d229b2056d5a3162e2e2c53c84510c1e20443ea90b310620c24237919f05f607f4a6a8b8081070f243728c5907920174a558083015a02bc012895c81070f2402e9111251a0e041fc8183001a04941f796130f51018639d873700c211e40a440618e6e020c0308bd48107020c9b3866d020652ac39d83e5091e52ac00480170312161c15141038cda4d9c39d848f0032005c51e8189188a09745a2406180c21cdc041c73b26ce2e542c38b8880c31cdc0308bbf0e7601842c38bca80c30184af9801714aa05d400b8a5526ce0624a55873b07ca31dc00481fb1f5d01863369367006e1c4c30786e129561ceca00848f07ca0f7c0818061010604ca030caad175601845a8410382062a8a099c60f0266159454b8b3702f60182041c6ff0a1a020c0b39263272e025412d855b00e2547487c89be8267005c4e981890b5e3f745208fde8207005c5a289d300c30c7422882790752567201bc73b023a161c01b873b0536047201bc0372be6215201bc73b023a161c39d83390032005c08e9367031200dc12e8a38806f4d9c5c2400d802e00341f2805c801b076c1f6806105e200dc0ea81dd0372098c00b939503fa040c1ab800d1daa0e34750400d801a05e4099400d9f6a3ef47e5824d001904ce08a838d02f641748348af715e60934185818115dd040e01f8016814f029c16e813c814f3b4473d83411d7901861f281dd040e01841b28017115e0a6439e406186ca542498d889f115e005a01bc0170702075400b939507ca076c0ee83ed037200dc12182f103fa3b74836907b210a417c127800d81ba00341d7879b020500de00b833907ca076c0ee83ed064e097c8878061086a0d9c6e88edd20da41ec05381330086037412c909b212600dc454426385c23b0c16c8ec884bf098c12f835a84d7161c122426781ba096416e921a84b71bfc961836c80a752c4029424f84b2093c82b410ba1f64864085839e803b0074810414382864d6400b425789be505a123d33f229a546a06ad1e701aa0b2a121d05f20da0b6c76e42338e2a090a0f5c1eb04cd026e00b809a812b1af404a412d8dae04b210bc333109d021637c8084841f1f5436f408baa3a022a062c22b0189080e9c490c101b106c613689d51742324461a8c0708ee317a0a2c6b504e503ee0a280fa819b42147a181b11cd500ae01580cd02ea2e120c8cf871f960724842410d82960432088c2172bb62e0a086c1111475029e1b380a681e357040d481b520190256362834f041d013658c81bf038a3a5a025c71504b603c428686f70e2a012c0f382030ab1012e078931b048a0434168823328a6012ca03913501a64aec30f8191012a0f4423f404b8dee1cd432480f10e6e091408682330a1a03041f283ed24d645fc1d08915048e012c0269634848f19241d0844311da23fc74c82dd1f6d08cea29850d0dee1c540c49159034a006498d824703ce08ca123c50d0eca1562119c189021e061c043832f0dee14340c481a500321cd4324839d07ca4022086c2472a122bf437b8233021a1cdc57f8b9324ee49cc00c410d84661bdc286886f24ee00640d2810c84671bdc119873715fe49dc123c0f1047908ce0788233047b1c540048243003108ce98d86f724ee2bec08e86750dee49dc46b88d3076608cca298ada830b06241ea8fd28203042c0f382ad11b646b4046807102020612101c577040508ee1e8846502fa20f435686a10d4e1abc8414221844220b211bc6591181088638784650479032e52280cb145507f656381ef0b0e2b220f7c2370e762b3a0f4c3ab242903de25d80f6823727dc515811b044106668ca8390831f363c1b4418d8dfe07d20c1c3812b360da437f94ba8303196430786e9064e1ca49a04153877608fa0a0d1252582467a08ac6f92b3503de342872a818f1b9448f40978e2a091a010c0210301006e00d814080fb006c03e40678036031a031c01b0229018600d888a80ab006c0fe405380365322028c01b03dd013600d94568097006ca14402180361f4a00fc19900f5007684d85bd2131006e17781830036222400b8303061a01541e494ab00a5006e181804d0e760bbc0258051012e018426588870042007c00d801d1282005c181818300aa018c1e489470aca429ca558b0080c7060cb2e404d83060bbc026806300aa161c4bd406386061c6412b404d86061cec0c182ef00c6019c02a857f00c2025c028804b009a1374163828480c30184175801680c303dc39b818300c216ba07bc2ef1146060c17780610b260152030c06100cb005c0a986e301ed01868f28183012e0bbc031806100ca019c0c6818f113221b444488a52be20b54182418f8b6a060c2d0823a831b16d40c187230476060c04b82ef00a2012c44c88890cee1bc40c68887111a1c942c58867110a473462094e1121e100444a889326721b6c39d88a2831b)) (q (ReplayFast.packedGroup 6 0x17042e485c5000a008c2cd859704020114024844500a63d3c0a7813480a7068c01040498a6215440f3939700fe2764035808906ae0d4c971805a808b17241af803d874e0082011c1af004301842cd80050b32165c0e38a2903aa2964526933f10ce21945298815101a183c32c806f2a4900162cd85970b92008401192e3000a1d5c083818a8047001401085c50b9217042cb859b0b6a052401681070316041c01180cf233a035c01280c9020e04942988041008a053c01e8e1f1f5600c4150825907be3e8a01ec107008206840e48e38800b00842e485970b3601249718005004f014c69681a1195100162cd859700920084971814903ce0014012c197035a0862002c0210b36165c02492e30292079c2e2850d0b920494a1e80990b8200b400285310b6a0104022814f007a153c041812700f201dc03880cf23fe009c012828d085a1a340b483e30192038412c80950ce207c4047826911ea4e7a04ac061024a020c1138b9f03861af40808035054100f62e080210b36165c02492e30292079c01e4049804200142e285c90b82165c2cd85b500c2012429880b1032e07e40fb81a9012a02fc0c581e701a603547818383174d02c605880bf8aa2062a058c061009214c40588e931f523eac7d680df09462e9c23c80910ade3d3c0aa81e71de902c6024818b033a05dc0ba81e723d2466c5b440498e2e212403580b11a5a01240ba817716d102c60cb8555199502266a581971af101ae6a381971ae9016e96d8d6115f235540ad803504aa0a82029c197011101266b884a3199d01067a781a11c31008603080050b8a17242e085970b3614c42da87cb296201245d3847900d6016c0f3893f021243ec98680532b6e010401080db017e0ab42b780b1202606b473140b187c64e6202dc0610b2e14345d384790b36062414585c50b9217042cc85310b6a149c058810f02f2016c14180c5067a076c2b780d7235a03a2058c479030e56dc04380db067a076c2b7813b026d01ae93981888093166c2e485c5009206240028119218101263e5855101fe043c0f3806b067a56dc25180d0800b01842cc85970a620124058800502e6041457a858b00c22c0c58885b5161a088c58486d7267e183c96b84d710c6056c9c8915f0edd04162cb8049016217242cc858d15ee1a0c577866115e62bc4a3683a7058902c60308ad90b1a2b72002c0490b92165c2cd80b1020a001438b81ef02ea332c69692e3011306b465240058b92165c2cd81ab25c605240448353000906ae15380d2820b17242cb859b024a01fc1af92e3054d02c62e480b1031601242e285c90b36154406a81e70e2e07bc0ba8d430946351a06ac0b10076128c19481ab23d103460f380d0812b00ec1958d4703cd01262e48049012a0d442cd818907c617248ae804e812b165c2cd804921b6172404a818b0312042497583e3219d02560f387cb07c601fa024c5c50b9217042cb859b0a6216d40828551012a062406a81e7272e01fc19c835306ae074c02492e3005a032404c825902b60dec3d987ff0ada111421d8dde80930d0c335804d02b601220e9c5551ad60b746ae404999ca334c6758cd9009210e401a957681ab0664a6f814905ba4b8c06940958e2e02540f380d501fe0664a6f82dd01a707740d481d8812b1c5c97180d3241a492c092851700e202548b541058b2e172408283d7043e4a2443190c90b36074c2c685eb03d208840c5823b074e575c49f80f0847704647694221a5c648348f39395011107a60c48b83170a062c12592e32bad074e030810507ae17242cb859b03a606240868fa7031606b49718e2683a7018494488690efe218c8af88670fc60f5c2e485970b6a07a411088bf15422a345598ab702ee02dc232927f09520c0417f869703a6160402b86a326c50886030859923f2165c17e8c5b1806119486a8c82843f215c1f8410580c217242cc8597020a302c6318c9b1932322c30785d50cb208ec5d281e9157611bc13b8220820b16642c68c4f0db6041462e8139171104162cc859717e61a1c2e48c6118ba183c0828aa303d30efc92790e107de255c14941dd9cea065c73940d181fe03420edc21f035206b470841d580c2166c52b41c78b32165c2cd858d147228f451286e90daa1a0c4b28a3480df018437488a1113a14c42da8a4d0cb24dac4d695e702b6096403740618e7601820e1cf9d034238c20dfc01929d9063e28286ed0bae1acc16f417da99a063a01bc17d023a00dc2c98a5682fb05f439d8a5682fb163451c417187aa05f40b841bd87ae0b9415a41838db20c7418c4181ab6213f44cc41798ba614a42c185b282cf3b9c2de8ee8829324442e48516827b0c7436c883a82730ecc43c85ea814302840e341338d224502026cb19009a3f040de8eca8207177c08184b10d2e41f40e18f8282073dd40e19060819704e47e08f7b200502ce0e281bf1d2902be8368ec9038a3ffa028d4b100a102b6a5d928c8117018439e40838dca0a3a030d3670106006400b87130312018408d83e50205018601b8061015a020c08183cb015e022c37480171052219c8e6897f027a1b5c30782470bc6279410e89f88117040c0418017031202bc00c83cb015a00dc03083e5148a27dc51580cb016625fc0458133027b161c51a41338dd220a443388150c1e589c81c85bd2bcd02be09980830206) (ReplayFast.packedGroup 6 0x4b41d3819300420492096c193036e075c0d18e2c8257078414340db820a036a093c5b5044904160ed8739048903ce37c8735272a0062063c23d0c3900de0638037009301242c58100806f031c06d81690de206840d480f70cf203cc19c8037267e219c4328815101a008c32c860f2c4e26b4af3856b0ad2039412b40f3818e036c07b805b08f205a4378870d035200dc36c933f10ce21948e688150046196430784d72c4e083caf383090bc611042b5850709be094c4cb40c781ee19e40828d9f018e03ccad6886710c61d2c01b83e10cb651b41d38815239a280430784d70f5a1edc0af83090802278410d84d505f658aa079c65b13f603cc36e83b926ed031e6cf80f7018e03ee42990b3268200da063c65b01f61bc4907858d146a476c1d380c7006d03ee51686db23b6054c1d980fa820b16342ca8a1c81f7282c9af89e681ef058c2c68a24814725cc4d780a280e7461c0174035806a01ca07acd1d1a6a06ec6ae40d18dae180c0a040cfa3b6487c096409790422054a9494f7046200e617d803880c3034407a803700c24d7c06780970df2215439c811d003207eca138593024e05141d5877c819f018407a80d126be00dc07d80cf01ee2e8c64486db027103de07a803701a201849af80fb028e033c15f82f2819f022c01b814726be0c0417f867b019e049c0ba815110aa1d040a4821b020a067409d899901ee219c35291cd0bc607640d7812a833b049c0ba800303123f4a0a8c3ab0209051e32d8659029104ae10d814904f61c340ce867b0dfa051c95881d110ce218c4348145239a1e64ab890c90efe1a2c87885fb0d4a0c8c11885e30bce0b9c2ff861107e602d494b813b0256073a0a3c6ab01ed034607a806126be034432d803703fa051c0a88b0e828f034439c8593023903d607a8061002e0bec1e3800d87021dac00683ee81eb07ac045406180aa051c2c681de80ab0154030847b019d01860308055052a197c0de80f5040212fc04585b503ea00dc082cd15020908060de82f3024d07d60ab802e837b0154045806100aa05b442a83b5002e00dc1eb81bd02760bf4001906d07c642120dec017006e0f5c42a827705fa197c0de86f122762f1c43081450bfe08c497981d882db0834634815d805e16d4045405580aa018611a80d080ab1be414a82fd00c2057402a80f482bb21541d483b702d9018639c806102ba006498d415da6361a2437c82950bfa002402e40618df20574acd8061113e3e120aec15d05fa1ce408e865f10aa05b4a4b8b9110b6205415c86f90e722fec00c942682db1ce40938017003200dca76916929960f941f1920d015d057639c811d0716018442a815d002e00dc1e8934b0f7620540ec846e82bb0bf432f946f292e15e442d8037102a4e8c15c8bfa80c31be439c811d0e2a1b941c0947903ea566c0b6889f196a05740f3850d116a06e42c9806082ff09ec1e986850e4d04ee0bf813a83f31be4b0f41518cee05420fbc593048907c6135810083df2e0c18e8b3e81670a940598fa1054a02cc0e58ea683d307a4906916a83d716d441a802e83d30a2c925407b831201ec084814c8363010c48d406180c206c204dc06101350436030810c83bb018414040f580c203d20a5c061029503f603080fc83b70184102402f80c200ba0ecc0610511075603083b083a701844e041c980c209420e3c06104dd070e030879e835b01843c541ab80c249a20d4c06111410686030889c833b01844ea419780c227120bcc061160d05ae0308ac282d30184518416380c228a20aac06113e905260308c86828f018455b414580c2301a09dc061186904d60308a56824f01845d0410780c231d2082c06118bd04060308a3a81d301845c340df80c22d5206dc06114b1035e0308a1681ab018452840d180c22c32067c061193503160308afe817f018452940b180c230c204fc061190502760308c02812b0184584409180c23262047c061173902160308c5a81070184646406f80c22722036c061079d016e0308a0880a701845a1405180c22f72024c061144501160308a62807b01844f7402980c22aca011c0611499008604680158212061a007c0170e721be498d800f284e187438a80290182085c01e94bb253e24d403c8077028e02a47f684310c46008427289bb056225d4262809f028a0a5443d802303d601b407080af2436449c00a8058807b4c6c37c80c1042e00f4022832f133a532a022c061018218743248639002e21ec01183cf07c60f7c16484e506d100f690c80848053204c90689e28047030443d81a680434c6c37c802900f202a40b18623222d003e93583eb013a0b4a002c00514ba214c85995ad0e210016030867715d227d4561800f03fa018458680212682219c8e6800480430184298872318d22bd42c3802e800b01849af8a63158611445814003804600f403080490b3600141008479008a52c40c487cb0b8a17242e085970a6216d4010893f0212079c24a930d2b6e1004291805101b6014c8098f631d5611140488003201e09240b5822912ae3f9412a900080a701840db809b1bf2390470c8349012238ea010c0610b360014286804503121704987802122de0694927809a809301142e285c90b3600f48088215036a24fc78a40458b8a17240118049008a014c7d540498b82172401180531f59011603085b50a62))) (q (q (ReplayFast.packedGroup 6 0xe602d80db05f2055434281350e1a06a41bb837926be00f404d8023005f09dc4338795239a218c2ea8665043a0a7494990bb104e58bc30983f3132d00a606d81350dd200a406b919f0e4a035434282f902a900a601c802901b604d4374958102aa0e2c8cf802f01aa55cc0ea4039863a016c017c0db026a1ba4ac08155233e230c06a402981b604d43748029101646ac1ca862f0e4900a606d8169026a1ba4392862d26fa040200fc38b0219002e033950b0e72002c9ca81be801700bc00580390052003c39c86f9003e07e498d8051074e0f941df804b00b201545304059a6361c8c2c980db02f207ec30390388097031456d804b158204745718afb06c22e42028c6f90e7200a4a65801f8e2e007a01cc0290e721be438b868f284e03cc00fc00900321b9400f402fa1821be4348802907c60f7c099919b126e45640958b96801700bc00583e3216d00be00583e300521f6400583e9032900761bf80a48017002c1f2801d216e0fac39c8081029a006200ec00b07ca532a005c00f005e0bf439c82d10df200e402894270e6a4c6c32481f900de4d7c197839d22d607a400583df021e4e5c262938f01064a7ca9b807900e202a43119473003a29b405380588107131498d86f9284e1ce4168804b003a4c1c5b6401d803a0b740b38eb480a300a401c87390012014201cc03927120cd437c899c80df07e400b40398df20ba416880672636536c34e402f8e721be4017803900de020c1f881312b6e045c0d2801881071ce41f283eb037249ac1014081aafa582a037c039005e06e439c806f07ca49ac1f5820280df00e401781b905a21be43d080e722ce483201cc02f03720b4401c806703720cbc8b481e9015d019e399802f03721ce40634051a19e024c85b40398e2e079c39c83e507d6053400c94ca805f00bc0148138805f1c8c06d8029aafa005a007c00f0b1a00a2007c00f0a1a00a40288c5d005e2e0c106816f26be09b46248b3f0da62a7437483b7047e216c42991cd21664a4cac195850bfe570a017cc5d071600bc0d9961d0f9628dc1ea81111a7900be62e8029167e0eb40178241146d00be0178853216605fc578806700710146014873900dd003e0148c13001e01445c183b30102048439c876b04da140c61f81290dda159401788590fe214e2040c00f005201445c183b318ba02040938a37022223a2040c02900df164c61f4051aafa05b2007c029167e1b74136805126be0cbc54e8669076e003c62e802f10a642cc03785b500e628dc944919f15e20be4628406f805e214c8598859101a304c3768029027e5634a5e8af0801f2cfc39c8c3f002e003c51b4051967e304c0148b83075a0144017885321ce01bc578883307a2005c51b406f8e7230fc0148b3f0dba09b41d6802f10b2203489285ff0aca4c1462880cf189101460148b3f17060eb40f78c1304da1bb436e8c5d0b7e189c0178af107aa214c51b90b3241e2fb413f8039a33e3142017c02923b63122007c1fb00325424007402981a202140148739012200bc047800302f6055c0c280be805f1ce40488029000600e401780bf07ae025437f816d233643048e883e50232011e07f9008807300a40018739010a1bfc8c3816d017e47440bb94711fa603fc8c0402fa30e00a60588039012a020c118811f01221bc4342802f017e0f5c8a388670f32011c014809d016e20fc173808f04ea454a014c039012a047c0488685016200bc05f86f107ae451c43190c910ce47340a2810700de037c634808f21ae05d456f814900521a9402e821b013e02140c0858b0c5201442f3840128c101be0238039012a047c04880b1005e02fc37883d701060ce42c4808f26be4e3c014808502ee3ecc10e809e808f00e404a811f01221a14058802f017e1bc41eb914710c6457c43387990f2a47344328145020e1c340418231032e01bc0b98141011e4d7c6348029271e06ac13680df04ee1b6443082e7016e02d404e80850a0a162c9be876f00a218c404f84eb10760874949804706420c7c82786130e8602020a0c297005f0514017811f8e7203460a2810681070344048873901620774136811501be00e404a80850db202c43768739020e1be4387811f06360cbc041808f013a060c9d180be823f1414376837306d604a41ba8539109a047a041c739020e02c436c818f01061a24a8881412595034605886f1007202540a380d1002e037c05f8589251e023c433935f239a00a41369583013d03460a385e90072025434280b10de21c8c0ae80bf18d24a3c047886702ea43ac27891cd104200a435287410436027c0ec826d0bc6573c068963f0bca195c0288107013a10048c8414781061bf40a3959b002d051e04186fd2b36020c37e8147011e00e404a80b10de2162406f4147865e14bc1b583df216d00e60588147017e0544048814b01be02140b8808f05f243049af919b01060e9c014817304da027c0ec821d0cca560c3bd88111032027440087ef0f2e1a4c9be88390c6a08c401c829e82a3052ca8487390031052e0a3814b01221daca848739001202b20a4c3c70291052e0a38c69011e02fc1ea88c302ea076430d81891fa9052686b8028828f04ec05581458b0e02120a0c4110bfe4b544269124827749cc00b41398e7207da05ccecf1efa0704802402b82ee05d4088814b017200ac20a8b80825b) (ReplayFast.packedGroup 6 0x582c9af9475000a0f942e480cc801700441f2800a802306e407f871703ce00148f3400b8372043c3ec4005806e00f40088027000a001c396801300160f941f5935f00f60cbc1ce92eb021e00bc07e83d7006900460028027000e004c01e80150022011200ac005004e001c009810f18d2005401f8186802b001400a4029877a005a013c5b5001601ca00ac03d002e001c00983e5002a011c0224015802e001c008d407002900160328c6926be17042e2800f0b9216d401e8003000a00440139397126a013c1f74027804e042c87f80770405009e00983db280e00a40134011a6be00146348013007a0f8c1ef804d271a012c008940728e60fc430f8041003901369cb929f00f201dc03894730c4a2692025cc69007a4e34008817d1349004600990ff00f201dc03886232442040c00e801114c90016009803d00161c5cb299153216e007c320864905220f8c1ef849f000a07cc28b804983ce0364b1c818a800b454c3208c69002600f4005847900c6501c0c580b30cd601349cb893b04b200ec069844505ba06c400288e4807b43041f2919b001604ec01e801f006e4304197804907c60aac09585c1261e267201ed0c107ca43041f1919b26be04ec38b804b002a40240f3803c808f4e5c023403f8e2e021c046803e802b023400a9008809749cc00b942b01fe00f2024d273002e43048cd871703ce04240c3808d07c600f693980170026002c155801f007900fe0dc804503ce069a01bc00b01150046a3587fd002100ce0c4804a80630624003c03f0026001c0298190800f004c05080510326001c0cf819b025a384a003c051009600dc00985cf0412082c1f6803f0142064c024801b06720e041b48fbd1eb63f740038e2d1f86053c01880e306fa55dc0198fde807f015400d803f0095015602881e7251a014e1f2804a80a31c5c00d83390e2a1afc0258037002637446a7811302ee05d41eb890111fa07f4acd83810b9e0fb411c8db71be236b403e815b086a55dc07585d11bd5012e009822f00a100de025803700a3046c0094037806e00fe1f290b6806f006c01b804b03ce00fa025c717131a245c6a74037809600dc024801b00260fac05080ef03fe36d48b7910e80970f9401b40498e2e004c8a9919b0c82192401b82130141011601e87208083018434b80b90e06048a01cc3c7007100f62e3888e80730efc00d403793c607b40094027859a009a01ac03507720ed4022403594b60eec0b54033886a2422017d0851f0e073476a4029835e06d46124027a6ea3d8a00dc0170312006a011c7390011006e00b80130046009c00d822f0326030200dc01b07be009c01988a708f2005ca0382d1005e00a4011801b00da0adc39c801f0b8a01ac24f85b5052a004c2e08089088a00dc9cb80f5006a032a01bd4df018600d6075927a8067005c01780290046004c2e0818b272e08aa014c027003601b415782c3005e1ce400b802901f212dc00f4029804e005c0c9802f003601b414a82b7057a008c009818b01664e5c0cc83df0b82013409b866b01a607140198028805f002400d402d8326062a014c0430396099c2228faa804f008c28b93970046005c009818b0046009c0118a450036002400b80130046145c9cb80250b8a236c1f180c907be026412c85c100ea03840168739005e00a4261801e805f005c39c806d03ca007a014c5b50052127c00f4029888a01044b5803500ae538c2408e3c8037008c00d8017002600bc9cb8029014500be011835e8053049403f81928047008c00d83e51f96370c00b8013210a06440e593971daa064c13e40238b92006200fc5b1000616ca00dc017074e004c00d812506be01fc0c993970315006e00d81c30b0e008a00dc5c9002e006c00f81b71c59008e011816100a5008e1dc83ab01d1007e00b80131a9e06d40c98f051fa63a849cb82f48037004c0ba8177021a0ee458a4013820a006c6cf80128037006c0098a350db6008c0a991db0766007a011c0fb001d007e506935f13d1006e2c6801381b604d437480290e4a003c00980d710ce473409a935f18d200f402d84510045004e43190c901b604d4374838b003e003c009815503a62b7c116815906360e9c02d82370045004e0f8800f10ca20344338815104200a400986ff01b604d4374870d003603540e485d72a5208c4acd805b0db204f4281800326e5006e01480132ae6006c32f803c8053004c06d86850d0619f40aa80f722fa0352009c01302e6036c014868502aa466c08640298052041401b800e8053012424f816901b604d437481a9034211e401186d70e4a219c4328815101a003c9b5860f00d219642b585690e0e579c18480e52c75004e0b481350052219c43288630f3220848af802f02024df43b786350c5a18c4232846b00261b5c011401381b61c3409a86e901ae0404282813d01ee20343f881a9034220ec19283230e8e1d0c3a280130f621d8c3bb87df007217a437e804b0bfe4c14a1f815503a608c417182e701ba02ea025c7070e0a04bc20d40398202141406d81350dd203540e48707236e46cc1bd402fa6be00a4017886702d200f400780d5102a208409a95c50392197c07b846f02aa1a4c04b402f98d200a409a816910ca016c36c80db05f20554342880d0dd200e438489b90ad64d7c02d80db0d0a04d438681a9007a026c0118615005d)) (q (ReplayFast.packedGroup 4 0x16bc286818d0c7a193c24c81c6800b002c0018c690b9200c2001c0050b6a1ce40fa8c69006600142da873903ea31a40008003015a0624009812500fe00b2002c0010012004c002801b0466022a004c001002e0e0402e83ef0012022c02f811503c60844159812480130174045861d09ca0452000c00f002a008c0088013000a006c19383e307be0f9401c8019133a00242e285c1000652ec09b801b0672004c0c4801f0a2e00ec0cc80c329be127ca1592cd21fa096433580d30f561ebc222804305ba470c8c680010179006600983a70dfe1bf400485c50b82062401580192856145ca5d861b004a2a6a00cc1890d861afc00d86e50026062c0f38528802b0044009800507ca00ca008c015002200a41ef81430156005c1f28039003216d4045861d024203b428d834a803350ac1a3401580520f7c0a180ab0b6a0022008c02907be050c0d680aa8017006c00b8013000b06e4634800b000e00640059153052242dc002801507be004200ac1b90b92001a008d19b2ca606e438b80490331002e01b81b918d2002c1f590fb000a0f7c078400b801606e4634935f000a4e341b48011001e0054010801d04ca009a010c717032600848f3401d8e420fc400e85c50d2e0ab2013c61f0c4651cc03c90ff23cd00561b483e304c2080a008c1b918d2) (ReplayFast.packedGroup 1 0x2002c00183ed000a081c006808a800b002c0018001251a05946348233000a15c48968189000e))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok29305 : (runProg 6 (evenMask 217) (s29305,get4 s29305 0) p29305).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit112466.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H1_R1_H4_R1_H3_R1_H3_R1_H3_R1_H1_R1.H2 := by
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
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z13 := (m.upC 0 0 [4, 16] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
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
  have Z152 := (m.upC 3 0 [7, 11] (by decide))
  have Z153 := (m.upC 3 0 [7, 19] (by decide))
  have Z154 := (m.upC 3 0 [7, 35] (by decide))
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
  have Z248 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z251 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z257 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z264 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z270 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z275 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z276 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z277 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z279 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z280 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z281 := (m.sepC 6 (by decide))
  have Z291 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z295 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z301 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z302 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z303 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z304 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z306 := (m.lowC 6 0 [7, 2, 14, 22, 38] (by decide))
  have Z310 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z316 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z317 := (m.upC 6 1 [7, 22, 38] (by decide))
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
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z464 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z482 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z500 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z506 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z526 := (m.upC 10 1 [11, 14, 42] (by decide))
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
  have Z602 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z603 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z607 := (m.upC 12 0 [13, 4, 28] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z619 := (m.upC 12 0 [4, 28, 44] (by decide))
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
  have Z728 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z729 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z731 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z732 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z733 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z735 := (m.upC 14 1 [15, 12, 46] (by decide))
  have Z736 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z738 := (m.upC 14 1 [15, 10, 46] (by decide))
  have Z740 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z742 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z744 := (m.upC 14 1 [12, 10, 46] (by decide))
  have Z746 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z749 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z752 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z753 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z754 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z755 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z756 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z757 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z759 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z760 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z762 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z773 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z792 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z803 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z851 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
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
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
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
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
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
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1093 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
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
  have Z1131 := (m.upC 22 0 [23, 20, 30] (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1134 := (m.upC 22 0 [23, 18, 30] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1143 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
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
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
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
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1300 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1308 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1320 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1387 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1409 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1410 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1419 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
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
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1537 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1567 := (m.upC 30 0 [28, 22, 14] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1578 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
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
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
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
  have Z1739 := (m.upC 33 1 [32, 35, 37] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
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
  have Z1887 := (m.upC 36 0 [38, 52, 4] (by decide))
  have Z1888 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1891 := (m.upC 36 0 [44, 52, 4] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1907 := (m.upC 36 1 [37, 52, 4] (by decide))
  have Z1909 := (m.upC 36 1 [38, 32, 52] (by decide))
  have Z1913 := (m.upC 36 1 [38, 52, 4] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1935 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1939 := (m.upC 37 0 [39, 45, 5] (by decide))
  have Z1942 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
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
  have Z1978 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2000 := (m.lowC 38 0 [39, 36, 34, 54, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2003 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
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
  have Z2033 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2036 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2040 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2060 := (m.upC 39 1 [38, 37, 7] (by decide))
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
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2097 := (m.upC 40 0 [42, 32, 56] (by decide))
  have Z2100 := (m.upC 40 0 [44, 32, 56] (by decide))
  have Z2102 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2123 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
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
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2216 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2221 := (m.upC 42 1 [43, 46, 58] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2228 := (m.upC 42 1 [40, 46, 10] (by decide))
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
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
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
  have Z2432 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2433 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2434 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2435 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2436 := (m.upC 46 1 [47, 38, 14] (by decide))
  have Z2437 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2444 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2445 := (m.upC 46 1 [42, 38, 14] (by decide))
  have Z2446 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2447 := (m.upC 46 1 [38, 62, 14] (by decide))
  have Z2448 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2450 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2465 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2467 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2469 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2486 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2488 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2490 := (m.upC 47 1 [46, 63, 15] (by decide))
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
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2584 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2639 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2659 := (m.upC 50 1 [58, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2667 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2668 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2669 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2671 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2673 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2674 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2675 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2677 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2678 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2680 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2681 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2683 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2684 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2713 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2714 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2715 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2716 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2717 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2718 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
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
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2789 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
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
  have Z2845 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2846 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2848 := (m.upC 54 1 [52, 38, 22] (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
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
  have Z3036 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3061 := (m.upC 59 0 [58, 51, 27] (by decide))
  have Z3072 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3110 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3116 := (m.upC 60 0 [62, 56, 52] (by decide))
  have Z3122 := (m.upC 60 0 [56, 52, 44] (by decide))
  have Z3123 := (m.upC 60 0 [56, 52, 28] (by decide))
  have Z3136 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3142 := (m.upC 60 1 [62, 56, 52] (by decide))
  have Z3149 := (m.upC 60 1 [56, 52, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3197 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3242 := (m.upC 62 1 [63, 58, 54] (by decide))
  have Z3243 := (m.upC 62 1 [63, 58, 46] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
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
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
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
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3583 := (m.bitC 27 2 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
  have Z3587 := (m.bitC 27 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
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
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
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
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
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
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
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
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3898 := (m.poolC true [14] [1, 2] 0 1 (by decide))
  have Z3911 := (m.poolC true [25] [1, 2] 1 0 (by decide))
  have Z3930 := (m.poolC true [38] [1, 2] 0 1 (by decide))
  have Z3950 := (m.poolC true [49] [1, 2] 0 1 (by decide))
  have Z3954 := (m.poolC true [50] [1, 2] 0 1 (by decide))
  have Z3958 := (m.poolC true [55] [1, 2] 0 1 (by decide))
  have Z3959 := (m.poolC true [55] [1, 2] 1 0 (by decide))
  have Z3971 := (m.poolC true [62] [1, 2] 1 0 (by decide))
  have Z4050 := (m.poolC true [14, 21] [1] 1 0 (by decide))
  have Z4056 := (m.poolC true [14, 22] [2] 0 1 (by decide))
  have Z4060 := (m.poolC true [14, 25] [2] 0 1 (by decide))
  have Z4068 := (m.poolC true [14, 28] [2] 0 1 (by decide))
  have Z4076 := (m.poolC true [14, 37] [2] 0 1 (by decide))
  have Z4080 := (m.poolC true [14, 38] [2] 0 1 (by decide))
  have Z4088 := (m.poolC true [14, 42] [2] 0 1 (by decide))
  have Z4090 := (m.poolC true [14, 44] [1] 1 0 (by decide))
  have Z4092 := (m.poolC true [14, 44] [2] 0 1 (by decide))
  have Z4094 := (m.poolC true [14, 47] [1] 1 0 (by decide))
  have Z4096 := (m.poolC true [14, 47] [2] 0 1 (by decide))
  have Z4100 := (m.poolC true [14, 49] [2] 0 1 (by decide))
  have Z4104 := (m.poolC true [14, 50] [2] 0 1 (by decide))
  have Z4106 := (m.poolC true [14, 55] [1] 1 0 (by decide))
  have Z4108 := (m.poolC true [14, 55] [2] 0 1 (by decide))
  have Z4112 := (m.poolC true [14, 59] [2] 0 1 (by decide))
  have Z4113 := (m.poolC true [14, 61] [1] 0 0 (by decide))
  have Z4114 := (m.poolC true [14, 61] [1] 1 0 (by decide))
  have Z4115 := (m.poolC true [14, 61] [2] 0 0 (by decide))
  have Z4116 := (m.poolC true [14, 61] [2] 0 1 (by decide))
  have Z4118 := (m.poolC true [14, 62] [1] 1 0 (by decide))
  have Z4120 := (m.poolC true [14, 62] [2] 0 1 (by decide))
  have Z4126 := (m.poolC true [21, 25] [1] 1 0 (by decide))
  have Z4134 := (m.poolC true [21, 28] [1] 1 0 (by decide))
  have Z4142 := (m.poolC true [21, 37] [1] 1 0 (by decide))
  have Z4154 := (m.poolC true [21, 42] [1] 1 0 (by decide))
  have Z4158 := (m.poolC true [21, 44] [1] 1 0 (by decide))
  have Z4166 := (m.poolC true [21, 49] [1] 1 0 (by decide))
  have Z4167 := (m.poolC true [21, 49] [2] 0 0 (by decide))
  have Z4171 := (m.poolC true [21, 50] [2] 0 0 (by decide))
  have Z4174 := (m.poolC true [21, 55] [1] 1 0 (by decide))
  have Z4175 := (m.poolC true [21, 55] [2] 0 0 (by decide))
  have Z4178 := (m.poolC true [21, 59] [1] 1 0 (by decide))
  have Z4181 := (m.poolC true [21, 61] [1] 0 0 (by decide))
  have Z4182 := (m.poolC true [21, 61] [1] 1 0 (by decide))
  have Z4186 := (m.poolC true [21, 62] [1] 1 0 (by decide))
  have Z4187 := (m.poolC true [21, 62] [2] 0 0 (by decide))
  have Z4206 := (m.poolC true [22, 37] [1] 1 0 (by decide))
  have Z4212 := (m.poolC true [22, 38] [2] 0 1 (by decide))
  have Z4217 := (m.poolC true [22, 42] [1] 0 0 (by decide))
  have Z4219 := (m.poolC true [22, 42] [2] 0 0 (by decide))
  have Z4222 := (m.poolC true [22, 44] [1] 1 0 (by decide))
  have Z4224 := (m.poolC true [22, 44] [2] 0 1 (by decide))
  have Z4225 := (m.poolC true [22, 47] [1] 0 0 (by decide))
  have Z4226 := (m.poolC true [22, 47] [1] 1 0 (by decide))
  have Z4227 := (m.poolC true [22, 47] [2] 0 0 (by decide))
  have Z4228 := (m.poolC true [22, 47] [2] 0 1 (by decide))
  have Z4238 := (m.poolC true [22, 55] [1] 1 0 (by decide))
  have Z4239 := (m.poolC true [22, 55] [2] 0 0 (by decide))
  have Z4241 := (m.poolC true [22, 59] [1] 0 0 (by decide))
  have Z4246 := (m.poolC true [22, 61] [1] 1 0 (by decide))
  have Z4248 := (m.poolC true [22, 61] [2] 0 1 (by decide))
  have Z4249 := (m.poolC true [22, 62] [1] 0 0 (by decide))
  have Z4250 := (m.poolC true [22, 62] [1] 1 0 (by decide))
  have Z4258 := (m.poolC true [25, 28] [1] 1 0 (by decide))
  have Z4282 := (m.poolC true [25, 44] [1] 1 0 (by decide))
  have Z4286 := (m.poolC true [25, 47] [1] 1 0 (by decide))
  have Z4290 := (m.poolC true [25, 49] [1] 1 0 (by decide))
  have Z4298 := (m.poolC true [25, 55] [1] 1 0 (by decide))
  have Z4302 := (m.poolC true [25, 59] [1] 1 0 (by decide))
  have Z4306 := (m.poolC true [25, 61] [1] 1 0 (by decide))
  have Z4310 := (m.poolC true [25, 62] [1] 1 0 (by decide))
  have Z4374 := (m.poolC true [28, 37] [1] 1 0 (by decide))
  have Z4380 := (m.poolC true [28, 38] [2] 0 1 (by decide))
  have Z4389 := (m.poolC true [28, 44] [1] 0 0 (by decide))
  have Z4390 := (m.poolC true [28, 44] [1] 1 0 (by decide))
  have Z4391 := (m.poolC true [28, 44] [2] 0 0 (by decide))
  have Z4392 := (m.poolC true [28, 44] [2] 0 1 (by decide))
  have Z4394 := (m.poolC true [28, 47] [1] 1 0 (by decide))
  have Z4396 := (m.poolC true [28, 47] [2] 0 1 (by decide))
  have Z4398 := (m.poolC true [28, 49] [1] 1 0 (by decide))
  have Z4406 := (m.poolC true [28, 55] [1] 1 0 (by decide))
  have Z4407 := (m.poolC true [28, 55] [2] 0 0 (by decide))
  have Z4410 := (m.poolC true [28, 59] [1] 1 0 (by decide))
  have Z4414 := (m.poolC true [28, 61] [1] 1 0 (by decide))
  have Z4416 := (m.poolC true [28, 61] [2] 0 1 (by decide))
  have Z4418 := (m.poolC true [28, 62] [1] 1 0 (by decide))
  have Z4470 := (m.poolC true [37, 38] [1] 1 0 (by decide))
  have Z4472 := (m.poolC true [37, 38] [2] 0 1 (by decide))
  have Z4478 := (m.poolC true [37, 42] [1] 1 0 (by decide))
  have Z4482 := (m.poolC true [37, 44] [1] 1 0 (by decide))
  have Z4484 := (m.poolC true [37, 44] [2] 0 1 (by decide))
  have Z4486 := (m.poolC true [37, 47] [1] 1 0 (by decide))
  have Z4488 := (m.poolC true [37, 47] [2] 0 1 (by decide))
  have Z4490 := (m.poolC true [37, 49] [1] 1 0 (by decide))
  have Z4492 := (m.poolC true [37, 49] [2] 0 1 (by decide))
  have Z4494 := (m.poolC true [37, 50] [1] 1 0 (by decide))
  have Z4496 := (m.poolC true [37, 50] [2] 0 1 (by decide))
  have Z4498 := (m.poolC true [37, 55] [1] 1 0 (by decide))
  have Z4499 := (m.poolC true [37, 55] [2] 0 0 (by decide))
  have Z4502 := (m.poolC true [37, 59] [1] 1 0 (by decide))
  have Z4504 := (m.poolC true [37, 59] [2] 0 1 (by decide))
  have Z4506 := (m.poolC true [37, 61] [1] 1 0 (by decide))
  have Z4510 := (m.poolC true [37, 62] [1] 1 0 (by decide))
  have Z4520 := (m.poolC true [38, 42] [2] 0 1 (by decide))
  have Z4526 := (m.poolC true [38, 47] [1] 1 0 (by decide))
  have Z4528 := (m.poolC true [38, 47] [2] 0 1 (by decide))
  have Z4532 := (m.poolC true [38, 49] [2] 0 1 (by decide))
  have Z4538 := (m.poolC true [38, 55] [1] 1 0 (by decide))
  have Z4539 := (m.poolC true [38, 55] [2] 0 0 (by decide))
  have Z4540 := (m.poolC true [38, 55] [2] 0 1 (by decide))
  have Z4544 := (m.poolC true [38, 59] [2] 0 1 (by decide))
  have Z4545 := (m.poolC true [38, 61] [1] 0 0 (by decide))
  have Z4546 := (m.poolC true [38, 61] [1] 1 0 (by decide))
  have Z4547 := (m.poolC true [38, 61] [2] 0 0 (by decide))
  have Z4549 := (m.poolC true [38, 62] [1] 0 0 (by decide))
  have Z4551 := (m.poolC true [38, 62] [2] 0 0 (by decide))
  have Z4593 := (m.poolC true [42, 47] [1] 0 0 (by decide))
  have Z4595 := (m.poolC true [42, 47] [2] 0 0 (by decide))
  have Z4596 := (m.poolC true [42, 47] [2] 0 1 (by decide))
  have Z4600 := (m.poolC true [42, 49] [2] 0 1 (by decide))
  have Z4604 := (m.poolC true [42, 50] [2] 0 1 (by decide))
  have Z4606 := (m.poolC true [42, 55] [1] 1 0 (by decide))
  have Z4607 := (m.poolC true [42, 55] [2] 0 0 (by decide))
  have Z4612 := (m.poolC true [42, 59] [2] 0 1 (by decide))
  have Z4613 := (m.poolC true [42, 61] [1] 0 0 (by decide))
  have Z4614 := (m.poolC true [42, 61] [1] 1 0 (by decide))
  have Z4615 := (m.poolC true [42, 61] [2] 0 0 (by decide))
  have Z4618 := (m.poolC true [42, 62] [1] 1 0 (by decide))
  have Z4622 := (m.poolC true [44, 47] [1] 1 0 (by decide))
  have Z4623 := (m.poolC true [44, 47] [2] 0 0 (by decide))
  have Z4624 := (m.poolC true [44, 47] [2] 0 1 (by decide))
  have Z4626 := (m.poolC true [44, 49] [1] 1 0 (by decide))
  have Z4628 := (m.poolC true [44, 49] [2] 0 1 (by decide))
  have Z4630 := (m.poolC true [44, 50] [1] 1 0 (by decide))
  have Z4632 := (m.poolC true [44, 50] [2] 0 1 (by decide))
  have Z4634 := (m.poolC true [44, 55] [1] 1 0 (by decide))
  have Z4636 := (m.poolC true [44, 55] [2] 0 1 (by decide))
  have Z4637 := (m.poolC true [44, 59] [1] 0 0 (by decide))
  have Z4638 := (m.poolC true [44, 59] [1] 1 0 (by decide))
  have Z4639 := (m.poolC true [44, 59] [2] 0 0 (by decide))
  have Z4640 := (m.poolC true [44, 59] [2] 0 1 (by decide))
  have Z4642 := (m.poolC true [44, 61] [1] 1 0 (by decide))
  have Z4644 := (m.poolC true [44, 61] [2] 0 1 (by decide))
  have Z4646 := (m.poolC true [44, 62] [1] 1 0 (by decide))
  have Z4648 := (m.poolC true [44, 62] [2] 0 1 (by decide))
  have Z4650 := (m.poolC true [47, 49] [1] 1 0 (by decide))
  have Z4652 := (m.poolC true [47, 49] [2] 0 1 (by decide))
  have Z4656 := (m.poolC true [47, 50] [2] 0 1 (by decide))
  have Z4658 := (m.poolC true [47, 55] [1] 1 0 (by decide))
  have Z4659 := (m.poolC true [47, 55] [2] 0 0 (by decide))
  have Z4660 := (m.poolC true [47, 55] [2] 0 1 (by decide))
  have Z4661 := (m.poolC true [47, 59] [1] 0 0 (by decide))
  have Z4663 := (m.poolC true [47, 59] [2] 0 0 (by decide))
  have Z4666 := (m.poolC true [47, 61] [1] 1 0 (by decide))
  have Z4668 := (m.poolC true [47, 61] [2] 0 1 (by decide))
  have Z4670 := (m.poolC true [47, 62] [1] 1 0 (by decide))
  have Z4672 := (m.poolC true [47, 62] [2] 0 1 (by decide))
  have Z4674 := (m.poolC true [49, 50] [1] 1 0 (by decide))
  have Z4676 := (m.poolC true [49, 50] [2] 0 1 (by decide))
  have Z4678 := (m.poolC true [49, 55] [1] 1 0 (by decide))
  have Z4679 := (m.poolC true [49, 55] [2] 0 0 (by decide))
  have Z4681 := (m.poolC true [49, 59] [1] 0 0 (by decide))
  have Z4682 := (m.poolC true [49, 59] [1] 1 0 (by decide))
  have Z4683 := (m.poolC true [49, 59] [2] 0 0 (by decide))
  have Z4686 := (m.poolC true [49, 61] [1] 1 0 (by decide))
  have Z4688 := (m.poolC true [49, 61] [2] 0 1 (by decide))
  have Z4690 := (m.poolC true [49, 62] [1] 1 0 (by decide))
  have Z4692 := (m.poolC true [49, 62] [2] 0 1 (by decide))
  have Z4695 := (m.poolC true [50, 55] [2] 0 0 (by decide))
  have Z4697 := (m.poolC true [50, 59] [1] 0 0 (by decide))
  have Z4698 := (m.poolC true [50, 59] [1] 1 0 (by decide))
  have Z4702 := (m.poolC true [50, 61] [1] 1 0 (by decide))
  have Z4704 := (m.poolC true [50, 61] [2] 0 1 (by decide))
  have Z4713 := (m.poolC true [55, 61] [1] 0 0 (by decide))
  have Z4714 := (m.poolC true [55, 61] [1] 1 0 (by decide))
  have Z4715 := (m.poolC true [55, 61] [2] 0 0 (by decide))
  have Z4716 := (m.poolC true [55, 61] [2] 0 1 (by decide))
  have Z4717 := (m.poolC true [55, 62] [1] 0 0 (by decide))
  have Z4718 := (m.poolC true [55, 62] [1] 1 0 (by decide))
  have Z4719 := (m.poolC true [55, 62] [2] 0 0 (by decide))
  have Z4720 := (m.poolC true [55, 62] [2] 0 1 (by decide))
  have Z4721 := (m.poolC true [59, 61] [1] 0 0 (by decide))
  have Z4722 := (m.poolC true [59, 61] [1] 1 0 (by decide))
  have Z4724 := (m.poolC true [59, 61] [2] 0 1 (by decide))
  have Z4726 := (m.poolC true [59, 62] [1] 1 0 (by decide))
  have Z4729 := (m.poolC true [61, 62] [1] 0 0 (by decide))
  have Z4730 := (m.poolC true [61, 62] [1] 1 0 (by decide))
  have Z4905 := (m.poolC true [14, 21, 25] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [14, 21, 28] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [14, 21, 38] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [14, 21, 42] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [14, 21, 44] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [14, 25, 28] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [14, 25, 38] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [14, 25, 42] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [14, 25, 44] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [14, 25, 49] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [14, 25, 50] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [14, 25, 55] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [14, 25, 59] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [14, 25, 61] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [14, 28, 42] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [14, 28, 44] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [14, 28, 47] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [14, 28, 49] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [14, 28, 55] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [14, 28, 59] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [14, 28, 61] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [14, 28, 62] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [14, 37, 38] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [14, 37, 44] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [14, 37, 47] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [14, 37, 49] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [14, 38, 44] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [14, 38, 47] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [14, 38, 61] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [14, 42, 47] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [14, 42, 49] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [14, 42, 59] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [14, 42, 61] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [14, 44, 47] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [14, 44, 49] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [14, 44, 55] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [14, 44, 59] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [14, 44, 61] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [14, 44, 62] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [14, 47, 49] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [14, 47, 50] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [14, 47, 55] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [14, 49, 50] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [14, 49, 59] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [14, 49, 61] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [14, 50, 59] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [14, 50, 61] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [14, 59, 61] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [21, 22, 44] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [21, 22, 59] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [21, 25, 38] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [21, 28, 38] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [21, 38, 44] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [21, 38, 61] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [21, 38, 62] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [21, 44, 49] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [21, 44, 61] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [21, 49, 61] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [22, 25, 42] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [22, 25, 44] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [22, 25, 62] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [22, 28, 44] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [22, 28, 47] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [22, 28, 55] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [22, 28, 59] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [22, 37, 38] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [22, 37, 44] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [22, 38, 44] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [22, 38, 62] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [22, 42, 44] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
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
  have Z5294 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [22, 49, 50] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [22, 49, 61] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [22, 50, 55] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [22, 50, 61] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [22, 59, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [25, 28, 42] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [25, 37, 38] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [25, 38, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 38, 61] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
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
  have Z5410 := (m.poolC true [25, 50, 61] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [25, 59, 61] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [28, 37, 38] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [28, 38, 44] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [28, 38, 47] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 38, 55] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 38, 61] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [28, 42, 49] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 61] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [28, 44, 49] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [28, 44, 50] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 61] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [28, 47, 50] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [28, 49, 50] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 61] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 61] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 61, 62] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [37, 38, 44] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [37, 38, 49] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [37, 38, 59] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [37, 42, 44] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [37, 42, 61] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [37, 44, 49] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [37, 44, 61] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [37, 47, 50] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [37, 49, 55] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [37, 49, 61] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [37, 49, 62] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [37, 50, 55] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [37, 50, 61] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [38, 42, 44] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [38, 44, 47] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [38, 44, 49] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [38, 44, 50] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [38, 44, 55] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [38, 44, 59] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [38, 44, 61] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [38, 44, 62] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [38, 47, 62] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [38, 49, 59] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [38, 49, 61] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [38, 50, 61] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [38, 50, 62] [] 0 0 (by decide))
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
  have Z5800 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 61] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [42, 49, 62] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 61] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 59, 61] [] 0 0 (by decide))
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
  have Z5825 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 61] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [44, 50, 55] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [44, 50, 59] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 61] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 55, 61] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [44, 59, 61] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 61, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 61] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 61] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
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
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [5, 6] [48] 1 0 (by decide))
  have Z5958 := (m.poolC false [5, 9] [48] 1 0 (by decide))
  have Z5962 := (m.poolC false [5, 10] [48] 1 0 (by decide))
  have Z5966 := (m.poolC false [5, 12] [48] 1 0 (by decide))
  have Z5968 := (m.poolC false [5, 12] [60] 0 1 (by decide))
  have Z5970 := (m.poolC false [5, 15] [48] 1 0 (by decide))
  have Z5972 := (m.poolC false [5, 15] [60] 0 1 (by decide))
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
  have Z6022 := (m.poolC false [5, 51] [48] 1 0 (by decide))
  have Z6030 := (m.poolC false [6, 9] [48] 1 0 (by decide))
  have Z6034 := (m.poolC false [6, 10] [48] 1 0 (by decide))
  have Z6036 := (m.poolC false [6, 10] [60] 0 1 (by decide))
  have Z6038 := (m.poolC false [6, 12] [48] 1 0 (by decide))
  have Z6040 := (m.poolC false [6, 12] [60] 0 1 (by decide))
  have Z6042 := (m.poolC false [6, 15] [48] 1 0 (by decide))
  have Z6044 := (m.poolC false [6, 15] [60] 0 1 (by decide))
  have Z6046 := (m.poolC false [6, 17] [48] 1 0 (by decide))
  have Z6048 := (m.poolC false [6, 17] [60] 0 1 (by decide))
  have Z6050 := (m.poolC false [6, 18] [48] 1 0 (by decide))
  have Z6054 := (m.poolC false [6, 23] [48] 1 0 (by decide))
  have Z6056 := (m.poolC false [6, 23] [60] 0 1 (by decide))
  have Z6058 := (m.poolC false [6, 27] [48] 1 0 (by decide))
  have Z6062 := (m.poolC false [6, 29] [48] 1 0 (by decide))
  have Z6066 := (m.poolC false [6, 30] [48] 1 0 (by decide))
  have Z6070 := (m.poolC false [6, 33] [48] 1 0 (by decide))
  have Z6074 := (m.poolC false [6, 34] [48] 1 0 (by decide))
  have Z6076 := (m.poolC false [6, 34] [60] 0 1 (by decide))
  have Z6077 := (m.poolC false [6, 39] [48] 0 0 (by decide))
  have Z6078 := (m.poolC false [6, 39] [48] 1 0 (by decide))
  have Z6080 := (m.poolC false [6, 39] [60] 0 1 (by decide))
  have Z6082 := (m.poolC false [6, 43] [48] 1 0 (by decide))
  have Z6090 := (m.poolC false [6, 46] [48] 1 0 (by decide))
  have Z6092 := (m.poolC false [6, 46] [60] 0 1 (by decide))
  have Z6094 := (m.poolC false [6, 51] [48] 1 0 (by decide))
  have Z6102 := (m.poolC false [9, 10] [48] 1 0 (by decide))
  have Z6106 := (m.poolC false [9, 12] [48] 1 0 (by decide))
  have Z6108 := (m.poolC false [9, 12] [60] 0 1 (by decide))
  have Z6110 := (m.poolC false [9, 15] [48] 1 0 (by decide))
  have Z6112 := (m.poolC false [9, 15] [60] 0 1 (by decide))
  have Z6122 := (m.poolC false [9, 23] [48] 1 0 (by decide))
  have Z6130 := (m.poolC false [9, 29] [48] 1 0 (by decide))
  have Z6138 := (m.poolC false [9, 33] [48] 1 0 (by decide))
  have Z6142 := (m.poolC false [9, 34] [48] 1 0 (by decide))
  have Z6146 := (m.poolC false [9, 39] [48] 1 0 (by decide))
  have Z6150 := (m.poolC false [9, 43] [48] 1 0 (by decide))
  have Z6158 := (m.poolC false [9, 46] [48] 1 0 (by decide))
  have Z6162 := (m.poolC false [9, 51] [48] 1 0 (by decide))
  have Z6170 := (m.poolC false [10, 12] [48] 1 0 (by decide))
  have Z6172 := (m.poolC false [10, 12] [60] 0 1 (by decide))
  have Z6174 := (m.poolC false [10, 15] [48] 1 0 (by decide))
  have Z6176 := (m.poolC false [10, 15] [60] 0 1 (by decide))
  have Z6178 := (m.poolC false [10, 17] [48] 1 0 (by decide))
  have Z6182 := (m.poolC false [10, 18] [48] 1 0 (by decide))
  have Z6186 := (m.poolC false [10, 23] [48] 1 0 (by decide))
  have Z6188 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6206 := (m.poolC false [10, 34] [48] 1 0 (by decide))
  have Z6210 := (m.poolC false [10, 39] [48] 1 0 (by decide))
  have Z6214 := (m.poolC false [10, 43] [48] 1 0 (by decide))
  have Z6222 := (m.poolC false [10, 46] [48] 1 0 (by decide))
  have Z6224 := (m.poolC false [10, 46] [60] 0 1 (by decide))
  have Z6226 := (m.poolC false [10, 51] [48] 1 0 (by decide))
  have Z6234 := (m.poolC false [12, 15] [48] 1 0 (by decide))
  have Z6236 := (m.poolC false [12, 15] [60] 0 1 (by decide))
  have Z6238 := (m.poolC false [12, 17] [48] 1 0 (by decide))
  have Z6242 := (m.poolC false [12, 18] [48] 1 0 (by decide))
  have Z6246 := (m.poolC false [12, 23] [48] 1 0 (by decide))
  have Z6248 := (m.poolC false [12, 23] [60] 0 1 (by decide))
  have Z6250 := (m.poolC false [12, 27] [48] 1 0 (by decide))
  have Z6254 := (m.poolC false [12, 29] [48] 1 0 (by decide))
  have Z6256 := (m.poolC false [12, 29] [60] 0 1 (by decide))
  have Z6260 := (m.poolC false [12, 30] [60] 0 1 (by decide))
  have Z6262 := (m.poolC false [12, 33] [48] 1 0 (by decide))
  have Z6266 := (m.poolC false [12, 34] [48] 1 0 (by decide))
  have Z6268 := (m.poolC false [12, 34] [60] 0 1 (by decide))
  have Z6270 := (m.poolC false [12, 39] [48] 1 0 (by decide))
  have Z6272 := (m.poolC false [12, 39] [60] 0 1 (by decide))
  have Z6274 := (m.poolC false [12, 43] [48] 1 0 (by decide))
  have Z6276 := (m.poolC false [12, 43] [60] 0 1 (by decide))
  have Z6282 := (m.poolC false [12, 46] [48] 1 0 (by decide))
  have Z6284 := (m.poolC false [12, 46] [60] 0 1 (by decide))
  have Z6286 := (m.poolC false [12, 51] [48] 1 0 (by decide))
  have Z6294 := (m.poolC false [15, 17] [48] 1 0 (by decide))
  have Z6296 := (m.poolC false [15, 17] [60] 0 1 (by decide))
  have Z6298 := (m.poolC false [15, 18] [48] 1 0 (by decide))
  have Z6301 := (m.poolC false [15, 23] [48] 0 0 (by decide))
  have Z6302 := (m.poolC false [15, 23] [48] 1 0 (by decide))
  have Z6304 := (m.poolC false [15, 23] [60] 0 1 (by decide))
  have Z6306 := (m.poolC false [15, 27] [48] 1 0 (by decide))
  have Z6308 := (m.poolC false [15, 27] [60] 0 1 (by decide))
  have Z6309 := (m.poolC false [15, 29] [48] 0 0 (by decide))
  have Z6310 := (m.poolC false [15, 29] [48] 1 0 (by decide))
  have Z6312 := (m.poolC false [15, 29] [60] 0 1 (by decide))
  have Z6314 := (m.poolC false [15, 30] [48] 1 0 (by decide))
  have Z6316 := (m.poolC false [15, 30] [60] 0 1 (by decide))
  have Z6318 := (m.poolC false [15, 33] [48] 1 0 (by decide))
  have Z6322 := (m.poolC false [15, 34] [48] 1 0 (by decide))
  have Z6324 := (m.poolC false [15, 34] [60] 0 1 (by decide))
  have Z6326 := (m.poolC false [15, 39] [48] 1 0 (by decide))
  have Z6328 := (m.poolC false [15, 39] [60] 0 1 (by decide))
  have Z6330 := (m.poolC false [15, 43] [48] 1 0 (by decide))
  have Z6332 := (m.poolC false [15, 43] [60] 0 1 (by decide))
  have Z6338 := (m.poolC false [15, 46] [48] 1 0 (by decide))
  have Z6340 := (m.poolC false [15, 46] [60] 0 1 (by decide))
  have Z6342 := (m.poolC false [15, 51] [48] 1 0 (by decide))
  have Z6350 := (m.poolC false [17, 18] [48] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 29] [48] 1 0 (by decide))
  have Z6366 := (m.poolC false [17, 30] [48] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 34] [48] 1 0 (by decide))
  have Z6377 := (m.poolC false [17, 39] [48] 0 0 (by decide))
  have Z6379 := (m.poolC false [17, 39] [60] 0 0 (by decide))
  have Z6390 := (m.poolC false [17, 46] [48] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 51] [48] 1 0 (by decide))
  have Z6402 := (m.poolC false [18, 23] [48] 1 0 (by decide))
  have Z6410 := (m.poolC false [18, 29] [48] 1 0 (by decide))
  have Z6414 := (m.poolC false [18, 30] [48] 1 0 (by decide))
  have Z6426 := (m.poolC false [18, 39] [48] 1 0 (by decide))
  have Z6438 := (m.poolC false [18, 46] [48] 1 0 (by decide))
  have Z6442 := (m.poolC false [18, 51] [48] 1 0 (by decide))
  have Z6453 := (m.poolC false [23, 29] [48] 0 0 (by decide))
  have Z6454 := (m.poolC false [23, 29] [48] 1 0 (by decide))
  have Z6462 := (m.poolC false [23, 33] [48] 1 0 (by decide))
  have Z6466 := (m.poolC false [23, 34] [48] 1 0 (by decide))
  have Z6469 := (m.poolC false [23, 39] [48] 0 0 (by decide))
  have Z6470 := (m.poolC false [23, 39] [48] 1 0 (by decide))
  have Z6471 := (m.poolC false [23, 39] [60] 0 0 (by decide))
  have Z6482 := (m.poolC false [23, 46] [48] 1 0 (by decide))
  have Z6484 := (m.poolC false [23, 46] [60] 0 1 (by decide))
  have Z6486 := (m.poolC false [23, 51] [48] 1 0 (by decide))
  have Z6494 := (m.poolC false [27, 29] [48] 1 0 (by decide))
  have Z6514 := (m.poolC false [27, 43] [48] 1 0 (by decide))
  have Z6522 := (m.poolC false [27, 46] [48] 1 0 (by decide))
  have Z6524 := (m.poolC false [27, 46] [60] 0 1 (by decide))
  have Z6526 := (m.poolC false [27, 51] [48] 1 0 (by decide))
  have Z6538 := (m.poolC false [29, 33] [48] 1 0 (by decide))
  have Z6542 := (m.poolC false [29, 34] [48] 1 0 (by decide))
  have Z6546 := (m.poolC false [29, 39] [48] 1 0 (by decide))
  have Z6558 := (m.poolC false [29, 46] [48] 1 0 (by decide))
  have Z6560 := (m.poolC false [29, 46] [60] 0 1 (by decide))
  have Z6562 := (m.poolC false [29, 51] [48] 1 0 (by decide))
  have Z6570 := (m.poolC false [30, 33] [48] 1 0 (by decide))
  have Z6577 := (m.poolC false [30, 39] [48] 0 0 (by decide))
  have Z6578 := (m.poolC false [30, 39] [48] 1 0 (by decide))
  have Z6582 := (m.poolC false [30, 43] [48] 1 0 (by decide))
  have Z6590 := (m.poolC false [30, 46] [48] 1 0 (by decide))
  have Z6592 := (m.poolC false [30, 46] [60] 0 1 (by decide))
  have Z6594 := (m.poolC false [30, 51] [48] 1 0 (by decide))
  have Z6602 := (m.poolC false [33, 34] [48] 1 0 (by decide))
  have Z6606 := (m.poolC false [33, 39] [48] 1 0 (by decide))
  have Z6618 := (m.poolC false [33, 46] [48] 1 0 (by decide))
  have Z6622 := (m.poolC false [33, 51] [48] 1 0 (by decide))
  have Z6630 := (m.poolC false [34, 39] [48] 1 0 (by decide))
  have Z6632 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6634 := (m.poolC false [34, 43] [48] 1 0 (by decide))
  have Z6642 := (m.poolC false [34, 46] [48] 1 0 (by decide))
  have Z6646 := (m.poolC false [34, 51] [48] 1 0 (by decide))
  have Z6654 := (m.poolC false [39, 43] [48] 1 0 (by decide))
  have Z6662 := (m.poolC false [39, 46] [48] 1 0 (by decide))
  have Z6664 := (m.poolC false [39, 46] [60] 0 1 (by decide))
  have Z6666 := (m.poolC false [39, 51] [48] 1 0 (by decide))
  have Z6678 := (m.poolC false [43, 46] [48] 1 0 (by decide))
  have Z6680 := (m.poolC false [43, 46] [60] 0 1 (by decide))
  have Z6682 := (m.poolC false [43, 51] [48] 1 0 (by decide))
  have Z6702 := (m.poolC false [46, 51] [48] 1 0 (by decide))
  have Z6713 := (m.poolC false [5, 6, 9] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [5, 9, 30] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [5, 10, 12] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [5, 10, 15] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [5, 10, 46] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [5, 10, 51] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [5, 12, 15] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [5, 12, 23] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [5, 12, 29] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [5, 12, 46] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [5, 12, 51] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [5, 15, 29] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [5, 15, 46] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [5, 17, 46] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [5, 23, 30] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [5, 29, 30] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [5, 29, 43] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [5, 29, 46] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [5, 30, 39] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [5, 30, 46] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [5, 30, 51] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [5, 43, 46] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [5, 46, 51] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [6, 9, 12] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [6, 9, 15] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [6, 9, 29] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [6, 9, 39] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [6, 9, 46] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [6, 9, 51] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [6, 10, 12] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [6, 10, 15] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [6, 10, 23] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [6, 10, 29] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [6, 10, 30] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [6, 10, 34] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [6, 10, 39] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [6, 10, 43] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [6, 10, 46] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [6, 10, 51] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [6, 12, 15] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [6, 12, 23] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [6, 12, 27] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [6, 12, 29] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [6, 12, 30] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [6, 12, 39] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [6, 12, 43] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [6, 12, 46] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [6, 12, 51] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [6, 15, 18] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [6, 15, 27] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [6, 15, 29] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [6, 15, 30] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [6, 15, 34] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [6, 15, 43] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [6, 15, 46] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [6, 15, 51] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [6, 17, 46] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [6, 18, 34] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [6, 18, 39] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [6, 18, 46] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [6, 23, 30] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [6, 23, 46] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [6, 27, 30] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [6, 27, 34] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [6, 27, 39] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [6, 27, 46] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [6, 29, 30] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [6, 29, 46] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [6, 29, 51] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [6, 30, 39] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [6, 30, 43] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [6, 30, 46] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [6, 30, 51] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [6, 33, 34] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [6, 34, 43] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [6, 34, 51] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [6, 39, 46] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [6, 43, 46] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 10, 46] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [9, 12, 15] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 12, 23] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 29] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [9, 12, 30] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 12, 39] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [9, 12, 43] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [9, 12, 46] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [9, 12, 51] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 29] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 15, 46] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [9, 23, 30] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [9, 23, 46] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 29, 30] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 29, 43] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 29, 46] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [9, 30, 39] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [9, 30, 46] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [9, 30, 51] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [9, 43, 46] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [10, 12, 15] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [10, 12, 23] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [10, 12, 27] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [10, 12, 29] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [10, 12, 39] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [10, 12, 46] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [10, 12, 51] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 29] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [10, 15, 30] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [10, 15, 46] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [10, 17, 46] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [10, 18, 46] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [10, 23, 30] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [10, 23, 46] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [10, 27, 30] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 29, 30] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 29, 46] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [10, 29, 51] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [10, 30, 39] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [10, 30, 51] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [10, 33, 46] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [10, 39, 46] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [10, 43, 46] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [10, 46, 51] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [12, 15, 17] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [12, 15, 18] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 23] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 29] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [12, 15, 46] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [12, 15, 51] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [12, 17, 30] [] 0 0 (by decide))
  have Z7329 := (m.poolC false [12, 18, 46] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 23, 29] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [12, 23, 30] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 23, 39] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [12, 23, 46] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [12, 27, 29] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [12, 27, 30] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [12, 27, 46] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [12, 29, 30] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 29, 39] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 29, 43] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [12, 29, 46] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [12, 29, 51] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [12, 30, 39] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [12, 30, 43] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 30, 46] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [12, 30, 51] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [12, 34, 51] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [12, 39, 46] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [12, 39, 51] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [12, 43, 46] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [12, 46, 51] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 29] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [15, 17, 30] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [15, 17, 43] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [15, 17, 46] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [15, 23, 30] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [15, 23, 46] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 27, 29] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 29, 30] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 29, 34] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 29, 39] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 29, 43] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 29, 46] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 29, 51] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [15, 30, 33] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [15, 30, 34] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 30, 43] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 30, 46] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 30, 51] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [15, 34, 46] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 39, 46] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [15, 43, 46] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 46, 51] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 23, 46] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 29, 30] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 30, 39] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 30, 51] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [18, 23, 46] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 29, 46] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [18, 30, 46] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [23, 27, 46] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [23, 29, 46] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [23, 29, 51] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 30, 46] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [23, 43, 46] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [23, 46, 51] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [27, 29, 39] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [27, 30, 46] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [27, 46, 51] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [29, 30, 33] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [29, 30, 46] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [29, 30, 51] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [29, 34, 51] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [29, 39, 43] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [29, 39, 51] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [29, 43, 46] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [29, 43, 51] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [30, 33, 46] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [30, 34, 46] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [30, 39, 43] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [30, 39, 46] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [30, 43, 46] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [30, 46, 51] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [33, 46, 51] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [34, 46, 51] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [39, 43, 46] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [39, 46, 51] [] 0 0 (by decide))
  intro h14 h46 h47 h64 h78 h91 h95 h96 h106 h109 h114 h120 h124 h128
  have u14 := posOk (f:=f) (i:=14) ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mpr h14)
  have u46 := posOk (f:=f) (i:=46) ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mpr h46)
  have u47 := negOk (f:=f) (i:=47) (fun eq => h47 ((cell (p:=z) (x:=46) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u91 := posOk (f:=f) (i:=91) ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mpr h91)
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u109 := negOk (f:=f) (i:=109) (fun eq => h109 ((cell (p:=z) (x:=44) (s:=1) (by decide) (by decide)).mp eq))
  have u114 := negOk (f:=f) (i:=114) (fun eq => h114 ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := posOk (f:=f) (i:=128) ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mpr h128)
  have u1 := Z1
  have u65 := Z2
  have u4 := Z141
  have u68 := Z142
  have u27 := (R u91 Z1341 91)
  have u32 := (R u96 Z1606 96)
  have u42 := (R u106 Z2136 106)
  have u110 := (R u46 Z2348 46)
  have u53 := Z2719
  have u117 := Z2720
  have u57 := Z2912
  have u121 := Z2913
  have good : Claims4 f s29305 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z3733,Z7434,(R u1 Z4 1)⟩,⟨(R Z783 u32 32),(R Z4946 u114 114),(R Z783 u32 32),(R Z783 u32 32)⟩,⟨Z1712,Z5746,Z1712,Z1712⟩,⟨Z2667,Z6733,Z2667,Z2667⟩⟩,⟨⟨(R u1 Z176 1),Z4060,(R Z7730 u47 47),(R u1 Z176 1)⟩,⟨(R u117 Z1053 117),Z5114,(R u117 Z1053 117),(R u117 Z1053 117)⟩,⟨(R u46 Z1939 46),(R Z5856 u114 114),(R u46 Z1939 46),(R u46 Z1939 46)⟩,⟨(R u53 Z2819 53),Z6902,(R u53 Z2819 53),(R u53 Z2819 53)⟩⟩,⟨⟨Z387,(R Z4391 u109 109),Z387,Z387⟩,⟨Z1192,(R Z5298 u114 114),Z1192,Z1192⟩,⟨(R Z2082 u120 120),Z6130,(R Z2082 u120 120),(R Z2082 u120 120)⟩,⟨Z3061,Z7062,Z3061,Z3061⟩⟩,⟨⟨Z637,(R (R Z4639 u109 109) u124 124),Z637,Z637⟩,⟨(R u96 (R u91 Z1421 91) 96),(R Z5561 u109 109),(R u96 (R u91 Z1421 91) 96),(R u96 (R u91 Z1421 91) 96)⟩,⟨(R Z2321 u47 47),Z6350,(R Z2321 u47 47),(R Z2321 u47 47)⟩,⟨Z3471,(R Z7245 u47 47),Z3471,Z3471⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3789,(R (R Z7458 u47 47) u95 95),(R u65 Z27 65)⟩,⟨Z887,(R Z4996 u114 114),Z887,Z887⟩,⟨Z1799,Z5800,Z1799,Z1799⟩,⟨(R (R Z2716 u114 114) u124 124),Z6767,(R (R Z2716 u114 114) u124 124),(R (R Z2716 u114 114) u124 124)⟩⟩,⟨⟨Z257,Z4115,(R Z7820 u47 47),Z257⟩,⟨Z1100,(R Z5170 u109 109),Z1100,Z1100⟩,⟨Z1978,Z5962,Z1978,Z1978⟩,⟨(R u57 Z2916 57),(R Z6929 u47 47),(R u57 Z2916 57),(R u57 Z2916 57)⟩⟩,⟨⟨(R u106 Z470 106),Z4486,(R u106 Z470 106),(R u106 Z470 106)⟩,⟨(R u57 Z1245 57),Z5356,(R u57 Z1245 57),(R u57 Z1245 57)⟩,⟨(R u106 Z2178 106),Z6210,(R u106 Z2178 106),(R u106 Z2178 106)⟩,⟨(R Z3209 u110 110),Z7085,(R Z3209 u110 110),(R Z3209 u110 110)⟩⟩,⟨⟨(R u46 (R u14 Z661 14) 46),Z4670,(R u46 (R u14 Z661 14) 46),(R u46 (R u14 Z661 14) 46)⟩,⟨(R Z1497 u95 95),(R Z5584 u124 124),(R Z1497 u95 95),(R Z1497 u95 95)⟩,⟨Z2437,Z6462,Z2437,Z2437⟩,⟨Z3548,Z7295,Z3548,Z3548⟩⟩⟩,⟨⟨⟨Z88,Z3854,(R Z7509 u47 47),Z88⟩,⟨Z956,Z5037,Z956,Z956⟩,⟨(R u4 Z1833 4),(R (R Z5820 u109 109) u124 124),(R u4 Z1833 4),(R u4 Z1833 4)⟩,⟨(R u117 Z2741 117),Z6788,(R u117 Z2741 117),(R u117 Z2741 117)⟩⟩,⟨⟨Z310,Z4182,Z310,Z310⟩,⟨Z1121,Z5201,Z1121,Z1121⟩,⟨Z2018,Z6022,Z2018,Z2018⟩,⟨(R u121 Z2936 121),Z6965,(R u121 Z2936 121),(R u121 Z2936 121)⟩⟩,⟨⟨(R u91 Z535 91),(R Z4538 u120 120),(R u91 Z535 91),(R u91 Z535 91)⟩,⟨Z1302,(R (R Z5394 u109 109) u124 124),Z1302,Z1302⟩,⟨Z2220,Z6266,Z2220,Z2220⟩,⟨Z3319,(R Z7139 u95 95),Z3319,Z3319⟩⟩,⟨⟨Z710,Z4702,Z710,Z710⟩,⟨(R u96 Z1530 96),(R Z5687 u114 114),(R u96 Z1530 96),(R u96 Z1530 96)⟩,⟨(R u128 Z2486 128),(R Z6558 u47 47),(R u128 Z2486 128),(R u128 Z2486 128)⟩,⟨Z3609,(R Z7344 u95 95),Z3609,Z3609⟩⟩⟩,⟨⟨⟨(R u68 Z160 68),Z3881,(R Z7634 u95 95),(R u68 Z160 68)⟩,⟨(R u68 Z1002 68),(R Z5070 u124 124),(R u68 Z1002 68),(R u68 Z1002 68)⟩,⟨(R u53 Z1874 53),(R (R Z5836 u109 109) u124 124),(R u53 Z1874 53),(R u53 Z1874 53)⟩,⟨(R u53 Z2758 53),Z6842,(R u53 Z2758 53),(R u53 Z2758 53)⟩⟩,⟨⟨(R u4 Z345 4),Z4246,(R u4 Z345 4),(R u4 Z345 4)⟩,⟨Z1146,(R Z5277 u109 109),Z1146,Z1146⟩,⟨Z2044,Z6070,Z2044,Z2044⟩,⟨(R u121 (R u106 Z2978 106) 121),Z7009,(R u121 (R u106 Z2978 106) 121),(R u121 (R u106 Z2978 106) 121)⟩⟩,⟨⟨(R u68 Z580 68),(R Z4612 u124 124),(R u68 Z580 68),(R u68 Z580 68)⟩,⟨Z1339,(R Z5524 u109 109),Z1339,Z1339⟩,⟨Z2242,Z6308,Z2242,Z2242⟩,⟨Z3382,Z7191,Z3382,Z3382⟩⟩,⟨⟨Z742,Z4905,Z742,Z742⟩,⟨(R u96 Z1646 96),Z5707,(R u96 Z1646 96),(R u96 Z1646 96)⟩,⟨Z2581,Z6634,Z2581,Z2581⟩,⟨Z3683,Z7399,Z3683,Z3683⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z10 1),Z3739,(R Z7441 u47 47),(R u1 Z10 1)⟩,⟨(R u96 Z803 96),Z4950,(R u96 Z803 96),(R u96 Z803 96)⟩,⟨Z1739,(R Z5751 u124 124),Z1739,Z1739⟩,⟨Z2673,Z6738,Z2673,Z2673⟩⟩,⟨⟨(R u65 Z207 65),Z4088,Z7752,(R u65 Z207 65)⟩,⟨(R u117 Z1062 117),(R Z5140 u109 109),(R u117 Z1062 117),(R u117 Z1062 117)⟩,⟨Z1957,(R (R Z5861 u114 114) u124 124),Z1957,Z1957⟩,⟨(R u117 Z2843 117),Z6910,(R u117 Z2843 117),(R u117 Z2843 117)⟩⟩,⟨⟨(R u65 Z418 65),(R Z4398 u114 114),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R Z1206 u32 32),(R Z5308 u120 120),(R Z1206 u32 32),(R Z1206 u32 32)⟩,⟨(R u57 Z2100 57),Z6150,(R u57 Z2100 57),(R u57 Z2100 57)⟩,⟨(R Z3075 u64 64),Z7068,(R Z3075 u64 64),(R Z3075 u64 64)⟩⟩,⟨⟨(R (R Z648 u78 78) u109 109),(R Z4646 u109 109),(R (R Z648 u78 78) u109 109),(R (R Z648 u78 78) u109 109)⟩,⟨(R u96 Z1431 96),(R Z5565 u109 109),(R u96 Z1431 96),(R u96 Z1431 96)⟩,⟨(R u46 Z2356 46),Z6377,(R u46 Z2356 46),(R u46 Z2356 46)⟩,⟨Z3498,Z7255,Z3498,Z3498⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3806,Z7466,(R u65 Z31 65)⟩,⟨(R Z913 u114 114),Z5010,(R Z913 u114 114),(R Z913 u114 114)⟩,⟨Z1808,(R Z5806 u114 114),Z1808,Z1808⟩,⟨(R u53 Z2724 53),Z6773,(R u53 Z2724 53),(R u53 Z2724 53)⟩⟩,⟨⟨(R Z276 u78 78),Z4126,Z7835,(R Z276 u78 78)⟩,⟨Z1105,(R Z5175 u124 124),Z1105,Z1105⟩,⟨(R Z2001 u47 47),Z5972,(R Z2001 u47 47),(R Z2001 u47 47)⟩,⟨(R u57 Z2921 57),Z6935,(R u57 Z2921 57),(R u57 Z2921 57)⟩⟩,⟨⟨Z493,Z4494,Z493,Z493⟩,⟨(R u121 Z1268 121),(R Z5369 u120 120),(R u121 Z1268 121),(R u121 Z1268 121)⟩,⟨(R (R u106 Z2185 106) u110 110),Z6226,(R (R u106 Z2185 106) u110 110),(R (R u106 Z2185 106) u110 110)⟩,⟨(R (R Z3234 u47 47) u64 64),(R Z7109 u95 95),(R (R Z3234 u47 47) u64 64),(R (R Z3234 u47 47) u64 64)⟩⟩,⟨⟨(R u46 (R u14 Z665 14) 46),(R (R Z4678 u114 114) u120 120),(R u46 (R u14 Z665 14) 46),(R u46 (R u14 Z665 14) 46)⟩,⟨Z1505,(R Z5657 u114 114),Z1505,Z1505⟩,⟨Z2447,Z6471,Z2447,Z2447⟩,⟨Z3568,Z7300,Z3568,Z3568⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z92 1) 4),Z3861,(R Z7522 u95 95),(R u4 (R u1 Z92 1) 4)⟩,⟨Z970,(R Z5042 u114 114),Z970,Z970⟩,⟨(R u4 Z1838 4),(R (R (R Z5824 u109 109) u114 114) u120 120),(R u4 Z1838 4),(R u4 Z1838 4)⟩,⟨(R u117 Z2745 117),Z6796,(R u117 Z2745 117),(R u117 Z2745 117)⟩⟩,⟨⟨Z322,Z4212,Z322,Z322⟩,⟨Z1125,Z5228,Z1125,Z1125⟩,⟨Z2024,Z6038,Z2024,Z2024⟩,⟨(R u121 Z2940 121),(R Z6979 u47 47),(R u121 Z2940 121),(R u121 Z2940 121)⟩⟩,⟨⟨(R u4 Z548 4),Z4545,(R u4 Z548 4),(R u4 Z548 4)⟩,⟨Z1313,Z5398,Z1313,Z1313⟩,⟨Z2225,Z6274,Z2225,Z2225⟩,⟨Z3327,Z7158,Z3327,Z3327⟩⟩,⟨⟨Z717,(R Z4715 u120 120),Z717,Z717⟩,⟨(R u96 Z1539 96),Z5691,(R u96 Z1539 96),(R u96 Z1539 96)⟩,⟨(R u128 Z2490 128),(R Z6577 u95 95),(R u128 Z2490 128),(R u128 Z2490 128)⟩,⟨Z3620,Z7357,Z3620,Z3620⟩⟩⟩,⟨⟨⟨(R u68 Z164 68),Z3885,(R Z7649 u47 47),(R u68 Z164 68)⟩,⟨(R u68 Z1010 68),Z5079,(R u68 Z1010 68),(R u68 Z1010 68)⟩,⟨(R u53 Z1888 53),(R (R Z5840 u114 114) u124 124),(R u53 Z1888 53),(R u53 Z1888 53)⟩,⟨(R u53 Z2762 53),(R Z6850 u95 95),(R u53 Z2762 53),(R u53 Z2762 53)⟩⟩,⟨⟨(R u4 Z352 4),Z4258,(R u4 Z352 4),(R u4 Z352 4)⟩,⟨Z1158,Z5283,Z1158,Z1158⟩,⟨Z2056,Z6078,Z2056,Z2056⟩,⟨(R u57 Z3000 57),(R Z7028 u47 47),(R u57 Z3000 57),(R u57 Z3000 57)⟩⟩,⟨⟨(R u68 Z587 68),Z4618,(R u68 Z587 68),(R u68 Z587 68)⟩,⟨(R (R u91 Z1388 91) u95 95),(R Z5534 u109 109),(R (R u91 Z1388 91) u95 95),(R (R u91 Z1388 91) u95 95)⟩,⟨Z2250,(R Z6314 u95 95),Z2250,Z2250⟩,⟨Z3390,Z7196,Z3390,Z3390⟩⟩,⟨⟨(R Z752 u95 95),(R Z4913 u109 109),(R Z752 u95 95),(R Z752 u95 95)⟩,⟨(R u128 (R u96 Z1650 96) 128),(R (R Z5726 u109 109) u114 114),(R u128 (R u96 Z1650 96) 128),(R u128 (R u96 Z1650 96) 128)⟩,⟨Z2613,(R Z6662 u47 47),Z2613,Z2613⟩,⟨Z3691,Z7405,Z3691,Z3691⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3775,Z7447,(R u1 Z16 1)⟩,⟨(R u65 Z840 65),(R Z4973 u114 114),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z1765,(R Z5791 u109 109),Z1765,Z1765⟩,⟨Z2678,Z6743,Z2678,Z2678⟩⟩,⟨⟨(R u65 Z214 65),Z4096,Z7761,(R u65 Z214 65)⟩,⟨(R u117 Z1069 117),(R Z5157 u109 109),(R u117 Z1069 117),(R u117 Z1069 117)⟩,⟨Z1969,(R Z5866 u124 124),Z1969,Z1969⟩,⟨(R u117 Z2847 117),Z6915,(R u117 Z2847 117),(R u117 Z2847 117)⟩⟩,⟨⟨(R u65 Z427 65),Z4414,(R u65 Z427 65),(R u65 Z427 65)⟩,⟨(R u96 Z1213 96),Z5312,(R u96 Z1213 96),(R u96 Z1213 96)⟩,⟨(R u121 (R u106 Z2119 106) 121),Z6172,(R u121 (R u106 Z2119 106) 121),(R u121 (R u106 Z2119 106) 121)⟩,⟨(R u57 (R u53 Z3123 53) 57),(R Z7073 u95 95),(R u57 (R u53 Z3123 53) 57),(R u57 (R u53 Z3123 53) 57)⟩⟩,⟨⟨(R u14 Z653 14),Z4656,(R u14 Z653 14),(R u14 Z653 14)⟩,⟨Z1470,(R Z5569 u124 124),Z1470,Z1470⟩,⟨(R u46 (R u14 Z2363 14) 46),Z6402,(R u46 (R u14 Z2363 14) 46),(R u46 (R u14 Z2363 14) 46)⟩,⟨Z3528,(R Z7269 u47 47),Z3528,Z3528⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z36 1) 4),Z3828,(R Z7476 u47 47),(R u4 (R u1 Z36 1) 4)⟩,⟨Z917,Z5027,Z917,Z917⟩,⟨Z1816,(R Z5812 u120 120),Z1816,Z1816⟩,⟨(R u53 Z2731 53),Z6779,(R u53 Z2731 53),(R u53 Z2731 53)⟩⟩,⟨⟨Z281,(R Z4158 u109 109),Z281,Z281⟩,⟨Z1113,(R Z5184 u124 124),Z1113,Z1113⟩,⟨Z2007,Z5986,Z2007,Z2007⟩,⟨(R u57 Z2928 57),Z6940,(R u57 Z2928 57),(R u57 Z2928 57)⟩⟩,⟨⟨Z515,(R Z4502 u124 124),Z515,Z515⟩,⟨(R u121 (R u91 Z1276 91) 121),(R Z5386 u120 120),(R u121 (R u91 Z1276 91) 121),(R u121 (R u91 Z1276 91) 121)⟩,⟨Z2189,Z6242,Z2189,Z2189⟩,⟨(R u128 Z3243 128),Z7122,(R u128 Z3243 128),(R u128 Z3243 128)⟩⟩,⟨⟨(R u14 Z669 14),(R (R Z4683 u114 114) u124 124),(R u14 Z669 14),(R u14 Z669 14)⟩,⟨Z1509,Z5673,Z1509,Z1509⟩,⟨(R Z2451 u109 109),Z6494,(R Z2451 u109 109),(R Z2451 u109 109)⟩,⟨Z3586,Z7305,Z3586,Z3586⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z118 65) 68),Z3868,(R Z7537 u95 95),(R u68 (R u65 Z118 65) 68)⟩,⟨(R u4 Z980 4),Z5049,(R u4 Z980 4),(R u4 Z980 4)⟩,⟨(R u68 Z1854 68),(R (R Z5828 u109 109) u120 120),(R u68 Z1854 68),(R u68 Z1854 68)⟩,⟨(R u117 Z2750 117),Z6804,(R u117 Z2750 117),(R u117 Z2750 117)⟩⟩,⟨⟨Z330,(R Z4224 u109 109),Z330,Z330⟩,⟨Z1129,Z5247,Z1129,Z1129⟩,⟨Z2028,Z6046,Z2028,Z2028⟩,⟨(R u121 Z2945 121),(R Z6989 u47 47),(R u121 Z2945 121),(R u121 Z2945 121)⟩⟩,⟨⟨(R u4 Z557 4),Z4551,(R u4 Z557 4),(R u4 Z557 4)⟩,⟨Z1322,Z5402,Z1322,Z1322⟩,⟨Z2233,Z6286,Z2233,Z2233⟩,⟨Z3351,Z7176,Z3351,Z3351⟩⟩,⟨⟨(R Z729 u47 47),(R Z4719 u120 120),(R Z729 u47 47),(R Z729 u47 47)⟩,⟨Z1567,(R (R Z5695 u114 114) u124 124),Z1567,Z1567⟩,⟨(R u128 Z2500 128),(R (R Z6592 u47 47) u95 95),(R u128 Z2500 128),(R u128 Z2500 128)⟩,⟨Z3637,(R Z7365 u95 95),Z3637,Z3637⟩⟩⟩,⟨⟨⟨(R u68 Z168 68),Z3930,(R Z7679 u47 47),(R u68 Z168 68)⟩,⟨(R u68 Z1016 68),Z5086,(R u68 Z1016 68),(R u68 Z1016 68)⟩,⟨(R u117 Z1907 117),Z5845,(R u117 Z1907 117),(R u117 Z1907 117)⟩,⟨(R u117 Z2789 117),(R Z6881 u47 47),(R u117 Z2789 117),(R u117 Z2789 117)⟩⟩,⟨⟨(R u68 Z366 68),(R Z4298 u120 120),(R u68 Z366 68),(R u68 Z366 68)⟩,⟨(R Z1176 u95 95),(R (R Z5288 u109 109) u120 120),(R Z1176 u95 95),(R Z1176 u95 95)⟩,⟨Z2065,(R Z6092 u47 47),Z2065,Z2065⟩,⟨(R u57 Z3011 57),Z7048,(R u57 Z3011 57),(R u57 Z3011 57)⟩⟩,⟨⟨Z595,(R (R Z4626 u109 109) u114 114),Z595,Z595⟩,⟨(R (R u91 Z1392 91) u95 95),(R Z5551 u109 109),(R (R u91 Z1392 91) u95 95),(R (R u91 Z1392 91) u95 95)⟩,⟨(R Z2268 u42 42),Z6324,(R Z2268 u42 42),(R Z2268 u42 42)⟩,⟨Z3422,(R Z7212 u47 47),Z3422,Z3422⟩⟩,⟨⟨(R Z756 u95 95),Z4930,(R Z756 u95 95),(R Z756 u95 95)⟩,⟨(R u1 Z1663 1),(R Z5730 u109 109),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨Z2639,(R Z6680 u47 47),Z2639,Z2639⟩,⟨Z3719,Z7411,Z3719,Z3719⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3783,(R Z7453 u95 95),(R u65 Z22 65)⟩,⟨(R u65 Z851 65),Z4978,(R u65 Z851 65),(R u65 Z851 65)⟩,⟨Z1787,(R Z5795 u109 109),Z1787,Z1787⟩,⟨Z2684,Z6749,Z2684,Z2684⟩⟩,⟨⟨Z228,(R Z4108 u120 120),(R (R Z7784 u47 47) u95 95),Z228⟩,⟨Z1087,(R Z5165 u109 109),Z1087,Z1087⟩,⟨(R Z1974 u110 110),(R Z5871 u120 120),(R Z1974 u110 110),(R Z1974 u110 110)⟩,⟨(R Z2880 u64 64),Z6922,(R Z2880 u64 64),(R Z2880 u64 64)⟩⟩,⟨⟨Z436,Z4472,Z436,Z436⟩,⟨(R Z1231 u120 120),(R Z5336 u120 120),(R Z1231 u120 120),(R Z1231 u120 120)⟩,⟨(R u106 Z2166 106),Z6182,(R u106 Z2166 106),(R u106 Z2166 106)⟩,⟨Z3158,(R Z7079 u47 47),Z3158,Z3158⟩⟩,⟨⟨(R u14 Z657 14),(R Z4661 u124 124),(R u14 Z657 14),(R u14 Z657 14)⟩,⟨Z1479,(R Z5575 u114 114),Z1479,Z1479⟩,⟨Z2433,(R Z6438 u47 47),Z2433,Z2433⟩,⟨Z3540,(R Z7284 u47 47),Z3540,Z3540⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z62 65) 68),Z3833,(R Z7486 u47 47),(R u68 (R u65 Z62 65) 68)⟩,⟨(R u91 Z948 91),(R (R Z5033 u109 109) u124 124),(R u91 Z948 91),(R u91 Z948 91)⟩,⟨(R u4 Z1825 4),Z5816,(R u4 Z1825 4),(R u4 Z1825 4)⟩,⟨(R u117 Z2737 117),(R Z6784 u95 95),(R u117 Z2737 117),(R u117 Z2737 117)⟩⟩,⟨⟨Z302,(R Z4174 u120 120),Z302,Z302⟩,⟨Z1117,(R Z5191 u124 124),Z1117,Z1117⟩,⟨Z2012,Z6002,Z2012,Z2012⟩,⟨(R u121 Z2932 121),Z6952,(R u121 Z2932 121),(R u121 Z2932 121)⟩⟩,⟨⟨(R u91 Z525 91),Z4520,(R u91 Z525 91),(R u91 Z525 91)⟩,⟨Z1288,(R Z5390 u109 109),Z1288,Z1288⟩,⟨(R Z2212 u47 47),Z6254,(R Z2212 u47 47),(R Z2212 u47 47)⟩,⟨(R u128 (R u96 Z3300 96) 128),Z7131,(R u128 (R u96 Z3300 96) 128),(R u128 (R u96 Z3300 96) 128)⟩⟩,⟨⟨Z705,(R Z4692 u114 114),Z705,Z705⟩,⟨(R u14 Z1519 14),(R (R Z5683 u109 109) u120 120),(R u14 Z1519 14),(R u14 Z1519 14)⟩,⟨(R u46 Z2467 46),Z6526,(R u46 Z2467 46),(R u46 Z2467 46)⟩,⟨Z3593,(R Z7334 u95 95),Z3593,Z3593⟩⟩⟩,⟨⟨⟨(R u4 Z152 4),Z3876,Z7576,(R u4 Z152 4)⟩,⟨(R u4 Z987 4),Z5056,(R u4 Z987 4),(R u4 Z987 4)⟩,⟨(R u68 Z1862 68),(R (R (R Z5832 u109 109) u120 120) u124 124),(R u68 Z1862 68),(R u68 Z1862 68)⟩,⟨(R u53 Z2754 53),Z6827,(R u53 Z2754 53),(R u53 Z2754 53)⟩⟩,⟨⟨(R u4 Z335 4),Z4228,(R u4 Z335 4),(R u4 Z335 4)⟩,⟨Z1134,(R Z5260 u109 109),Z1134,Z1134⟩,⟨Z2033,Z6056,Z2033,Z2033⟩,⟨(R u57 Z2950 57),(R Z7003 u95 95),(R u57 Z2950 57),(R u57 Z2950 57)⟩⟩,⟨⟨(R u4 Z564 4),(R Z4600 u114 114),(R u4 Z564 4),(R u4 Z564 4)⟩,⟨Z1335,(R Z5415 u124 124),Z1335,Z1335⟩,⟨Z2238,Z6301,Z2238,Z2238⟩,⟨Z3357,Z7182,Z3357,Z3357⟩⟩,⟨⟨Z735,(R Z4724 u124 124),Z735,Z735⟩,⟨(R (R Z1574 u27 27) u32 32),(R Z5699 u124 124),(R (R Z1574 u27 27) u32 32),(R (R Z1574 u27 27) u32 32)⟩,⟨(R u121 (R u117 Z2544 117) 121),(R Z6618 u47 47),(R u121 (R u117 Z2544 117) 121),(R u121 (R u117 Z2544 117) 121)⟩,⟨Z3644,(R Z7385 u47 47),Z3644,Z3644⟩⟩⟩,⟨⟨⟨(R u68 Z172 68),(R Z3959 u120 120),(R Z7699 u95 95),(R u68 Z172 68)⟩,⟨(R u53 Z1032 53),Z5108,(R u53 Z1032 53),(R u53 Z1032 53)⟩,⟨Z1924,(R Z5850 u124 124),Z1924,Z1924⟩,⟨(R u53 Z2809 53),Z6895,(R u53 Z2809 53),(R u53 Z2809 53)⟩⟩,⟨⟨(R u68 Z373 68),Z4374,(R u68 Z373 68),(R u68 Z373 68)⟩,⟨(R Z1181 u95 95),(R Z5292 u114 114),(R Z1181 u95 95),(R Z1181 u95 95)⟩,⟨Z2078,Z6108,Z2078,Z2078⟩,⟨(R u121 (R u91 Z3038 91) 121),Z7057,(R u121 (R u91 Z3038 91) 121),(R u121 (R u91 Z3038 91) 121)⟩⟩,⟨⟨(R u14 Z607 14),(R (R Z4634 u109 109) u120 120),(R u14 Z607 14),(R u14 Z607 14)⟩,⟨Z1410,Z5557,Z1410,Z1410⟩,⟨Z2275,Z6332,Z2275,Z2275⟩,⟨Z3428,(R Z7235 u47 47),Z3428,Z3428⟩⟩,⟨⟨(R u14 Z760 14),Z4941,(R u14 Z760 14),(R u14 Z760 14)⟩,⟨(R u65 Z1694 65),Z5737,(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨Z2660,Z6716,Z2660,Z2660⟩,⟨Z3727,(R Z7425 u95 95),Z3727,Z3727⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3735,(R Z7435 u95 95),(R u1 Z5 1)⟩,⟨(R u96 Z790 96),Z4947,(R u96 Z790 96),(R u96 Z790 96)⟩,⟨(R Z1734 u42 42),(R Z5748 u120 120),(R Z1734 u42 42),(R Z1734 u42 42)⟩,⟨Z2668,Z6734,Z2668,Z2668⟩⟩,⟨⟨(R u1 Z186 1),Z4068,(R Z7733 u95 95),(R u1 Z186 1)⟩,⟨(R u117 Z1056 117),(R Z5130 u109 109),(R u117 Z1056 117),(R u117 Z1056 117)⟩,⟨(R u46 Z1942 46),(R (R Z5858 u114 114) u120 120),(R u46 Z1942 46),(R u46 Z1942 46)⟩,⟨(R u53 Z2820 53),Z6905,(R u53 Z2820 53),(R u53 Z2820 53)⟩⟩,⟨⟨(R u1 Z389 1),(R Z4392 u109 109),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨Z1195,(R Z5301 u114 114),Z1195,Z1195⟩,⟨Z2083,Z6138,Z2083,Z2083⟩,⟨Z3072,Z7063,Z3072,Z3072⟩⟩,⟨⟨Z639,(R (R Z4640 u109 109) u124 124),Z639,Z639⟩,⟨(R u91 Z1422 91),(R (R Z5562 u109 109) u120 120),(R u91 Z1422 91),(R u91 Z1422 91)⟩,⟨(R u46 Z2350 46),Z6362,(R u46 Z2350 46),(R u46 Z2350 46)⟩,⟨Z3475,Z7246,Z3475,Z3475⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3791,(R Z7459 u95 95),(R u65 Z28 65)⟩,⟨Z895,Z5000,Z895,Z895⟩,⟨Z1802,Z5801,Z1802,Z1802⟩,⟨(R (R Z2717 u120 120) u124 124),Z6768,(R (R Z2717 u120 120) u124 124),(R (R Z2717 u120 120) u124 124)⟩⟩,⟨⟨Z264,Z4116,(R Z7824 u47 47),Z264⟩,⟨Z1101,(R Z5171 u109 109),Z1101,Z1101⟩,⟨Z1984,Z5966,Z1984,Z1984⟩,⟨(R u57 Z2917 57),Z6930,(R u57 Z2917 57),(R u57 Z2917 57)⟩⟩,⟨⟨(R u106 Z476 106),Z4488,(R u106 Z476 106),(R u106 Z476 106)⟩,⟨(R u57 Z1253 57),(R Z5359 u120 120),(R u57 Z1253 57),(R u57 Z1253 57)⟩,⟨(R u106 Z2182 106),Z6214,(R u106 Z2182 106),(R u106 Z2182 106)⟩,⟨Z3211,Z7089,Z3211,Z3211⟩⟩,⟨⟨(R u46 (R u14 Z662 14) 46),Z4672,(R u46 (R u14 Z662 14) 46),(R u46 (R u14 Z662 14) 46)⟩,⟨Z1498,(R Z5585 u124 124),Z1498,Z1498⟩,⟨Z2444,Z6466,Z2444,Z2444⟩,⟨Z3550,Z7296,Z3550,Z3550⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z89 1) 4),Z3858,Z7510,(R u4 (R u1 Z89 1) 4)⟩,⟨(R u91 Z958 91),(R Z5038 u120 120),(R u91 Z958 91),(R u91 Z958 91)⟩,⟨(R u4 Z1834 4),(R Z5821 u109 109),(R u4 Z1834 4),(R u4 Z1834 4)⟩,⟨(R u117 Z2742 117),(R Z6790 u47 47),(R u117 Z2742 117),(R u117 Z2742 117)⟩⟩,⟨⟨Z316,Z4186,Z316,Z316⟩,⟨Z1122,Z5206,Z1122,Z1122⟩,⟨Z2021,Z6030,Z2021,Z2021⟩,⟨(R u121 Z2937 121),(R Z6968 u47 47),(R u121 Z2937 121),(R u121 Z2937 121)⟩⟩,⟨⟨(R u91 Z538 91),(R Z4539 u120 120),(R u91 Z538 91),(R u91 Z538 91)⟩,⟨Z1305,(R Z5395 u109 109),Z1305,Z1305⟩,⟨Z2221,Z6268,Z2221,Z2221⟩,⟨Z3321,(R (R Z7142 u47 47) u95 95),Z3321,Z3321⟩⟩,⟨⟨Z711,Z4704,Z711,Z711⟩,⟨Z1533,Z5688,Z1533,Z1533⟩,⟨Z2487,(R Z6560 u47 47),Z2487,Z2487⟩,⟨Z3610,(R Z7350 u47 47),Z3610,Z3610⟩⟩⟩,⟨⟨⟨(R u68 Z161 68),Z3882,(R Z7640 u47 47),(R u68 Z161 68)⟩,⟨(R u68 Z1004 68),Z5071,(R u68 Z1004 68),(R u68 Z1004 68)⟩,⟨(R u53 Z1879 53),(R Z5837 u109 109),(R u53 Z1879 53),(R u53 Z1879 53)⟩,⟨(R u53 Z2759 53),Z6843,(R u53 Z2759 53),(R u53 Z2759 53)⟩⟩,⟨⟨(R u4 Z346 4),Z4248,(R u4 Z346 4),(R u4 Z346 4)⟩,⟨Z1151,Z5278,Z1151,Z1151⟩,⟨Z2052,Z6074,Z2052,Z2052⟩,⟨(R u121 Z2979 121),Z7017,(R u121 Z2979 121),(R u121 Z2979 121)⟩⟩,⟨⟨(R u68 Z581 68),Z4613,(R u68 Z581 68),(R u68 Z581 68)⟩,⟨Z1340,Z5525,Z1340,Z1340⟩,⟨Z2247,Z6309,Z2247,Z2247⟩,⟨Z3385,Z7192,Z3385,Z3385⟩⟩,⟨⟨Z744,Z4907,Z744,Z744⟩,⟨(R u128 (R u96 Z1647 96) 128),(R Z5717 u109 109),(R u128 (R u96 Z1647 96) 128),(R u128 (R u96 Z1647 96) 128)⟩,⟨Z2582,(R Z6642 u47 47),Z2582,Z2582⟩,⟨Z3684,Z7400,Z3684,Z3684⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z3741,Z7442,(R u1 Z11 1)⟩,⟨(R u96 Z804 96),Z4970,(R u96 Z804 96),(R u96 Z804 96)⟩,⟨(R u106 Z1743 106),Z5752,(R u106 Z1743 106),(R u106 Z1743 106)⟩,⟨Z2674,(R Z6739 u95 95),Z2674,Z2674⟩⟩,⟨⟨(R u65 Z208 65),(R Z4090 u109 109),Z7754,(R u65 Z208 65)⟩,⟨(R u117 Z1064 117),(R Z5144 u120 120),(R u117 Z1064 117),(R u117 Z1064 117)⟩,⟨Z1962,(R Z5862 u114 114),Z1962,Z1962⟩,⟨(R u117 Z2844 117),Z6911,(R u117 Z2844 117),(R u117 Z2844 117)⟩⟩,⟨⟨(R u65 Z421 65),(R Z4406 u120 120),(R u65 Z421 65),(R u65 Z421 65)⟩,⟨(R Z1207 u32 32),(R Z5309 u120 120),(R Z1207 u32 32),(R Z1207 u32 32)⟩,⟨(R u57 Z2102 57),(R Z6158 u47 47),(R u57 Z2102 57),(R u57 Z2102 57)⟩,⟨(R u57 (R u53 Z3110 53) 57),Z7070,(R u57 (R u53 Z3110 53) 57),(R u57 (R u53 Z3110 53) 57)⟩⟩,⟨⟨(R (R Z649 u78 78) u109 109),(R Z4648 u109 109),(R (R Z649 u78 78) u109 109),(R (R Z649 u78 78) u109 109)⟩,⟨Z1447,(R Z5566 u114 114),Z1447,Z1447⟩,⟨(R u46 (R u14 Z2357 14) 46),Z6379,(R u46 (R u14 Z2357 14) 46),(R u46 (R u14 Z2357 14) 46)⟩,⟨Z3500,(R Z7259 u95 95),Z3500,Z3500⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3823,(R Z7471 u47 47),(R u65 Z32 65)⟩,⟨(R Z914 u114 114),Z5022,(R Z914 u114 114),(R Z914 u114 114)⟩,⟨Z1813,(R Z5808 u124 124),Z1813,Z1813⟩,⟨(R u53 Z2725 53),Z6774,(R u53 Z2725 53),(R u53 Z2725 53)⟩⟩,⟨⟨Z277,Z4134,(R Z7840 u47 47),Z277⟩,⟨Z1107,Z5176,Z1107,Z1107⟩,⟨(R Z2002 u47 47),Z5974,(R Z2002 u47 47),(R Z2002 u47 47)⟩,⟨(R u57 Z2922 57),Z6936,(R u57 Z2922 57),(R u57 Z2922 57)⟩⟩,⟨⟨Z500,Z4496,Z500,Z500⟩,⟨(R u121 Z1270 121),Z5371,(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨(R u106 Z2186 106),Z6234,(R u106 Z2186 106),(R u106 Z2186 106)⟩,⟨(R (R Z3235 u47 47) u64 64),Z7112,(R (R Z3235 u47 47) u64 64),(R (R Z3235 u47 47) u64 64)⟩⟩,⟨⟨(R u14 Z666 14),(R (R Z4679 u114 114) u120 120),(R u14 Z666 14),(R u14 Z666 14)⟩,⟨(R u14 Z1506 14),(R Z5660 u124 124),(R u14 Z1506 14),(R u14 Z1506 14)⟩,⟨(R Z2448 u109 109),(R Z6482 u47 47),(R Z2448 u109 109),(R Z2448 u109 109)⟩,⟨Z3581,Z7301,Z3581,Z3581⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z115 65) 68),Z3862,Z7525,(R u68 (R u65 Z115 65) 68)⟩,⟨(R u4 Z973 4),(R (R Z5044 u114 114) u124 124),(R u4 Z973 4),(R u4 Z973 4)⟩,⟨(R u68 Z1848 68),(R (R (R Z5825 u109 109) u114 114) u124 124),(R u68 Z1848 68),(R u68 Z1848 68)⟩,⟨(R u117 Z2747 117),Z6798,(R u117 Z2747 117),(R u117 Z2747 117)⟩⟩,⟨⟨Z327,Z4217,Z327,Z327⟩,⟨Z1126,(R Z5231 u120 120),Z1126,Z1126⟩,⟨Z2025,Z6040,Z2025,Z2025⟩,⟨(R u121 Z2942 121),(R Z6983 u95 95),(R u121 Z2942 121),(R u121 Z2942 121)⟩⟩,⟨⟨(R u4 Z551 4),Z4546,(R u4 Z551 4),(R u4 Z551 4)⟩,⟨Z1317,(R Z5399 u120 120),Z1317,Z1317⟩,⟨Z2226,Z6276,Z2226,Z2226⟩,⟨Z3331,Z7161,Z3331,Z3331⟩⟩,⟨⟨Z719,(R Z4716 u120 120),Z719,Z719⟩,⟨(R u96 Z1541 96),Z5692,(R u96 Z1541 96),(R u96 Z1541 96)⟩,⟨(R u128 Z2497 128),(R Z6578 u95 95),(R u128 Z2497 128),(R u128 Z2497 128)⟩,⟨Z3632,(R Z7359 u47 47),Z3632,Z3632⟩⟩⟩,⟨⟨⟨(R u68 Z165 68),Z3886,Z7650,(R u68 Z165 68)⟩,⟨(R u68 Z1012 68),(R Z5080 u109 109),(R u68 Z1012 68),(R u68 Z1012 68)⟩,⟨(R u53 Z1891 53),(R Z5841 u114 114),(R u53 Z1891 53),(R u53 Z1891 53)⟩,⟨(R u53 Z2763 53),(R (R Z6853 u47 47) u95 95),(R u53 Z2763 53),(R u53 Z2763 53)⟩⟩,⟨⟨(R u4 Z353 4),(R Z4282 u109 109),(R u4 Z353 4),(R u4 Z353 4)⟩,⟨Z1161,Z5284,Z1161,Z1161⟩,⟨Z2058,Z6080,Z2058,Z2058⟩,⟨(R u57 Z3001 57),Z7038,(R u57 Z3001 57),(R u57 Z3001 57)⟩⟩,⟨⟨(R u68 Z589 68),(R Z4622 u109 109),(R u68 Z589 68),(R u68 Z589 68)⟩,⟨(R (R u91 Z1389 91) u95 95),Z5535,(R (R u91 Z1389 91) u95 95),(R (R u91 Z1389 91) u95 95)⟩,⟨Z2252,(R Z6316 u95 95),Z2252,Z2252⟩,⟨Z3413,Z7197,Z3413,Z3413⟩⟩,⟨⟨Z753,Z4914,Z753,Z753⟩,⟨(R u128 (R u96 Z1651 96) 128),(R Z5727 u109 109),(R u128 (R u96 Z1651 96) 128),(R u128 (R u96 Z1651 96) 128)⟩,⟨Z2623,(R Z6664 u47 47),Z2623,Z2623⟩,⟨Z3694,Z7406,Z3694,Z3694⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3776,Z7448,(R u1 Z18 1)⟩,⟨(R u65 Z843 65),(R Z4975 u120 120),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z1771,(R (R Z5792 u109 109) u120 120),Z1771,Z1771⟩,⟨Z2680,(R Z6745 u47 47),Z2680,Z2680⟩⟩,⟨⟨(R u65 Z218 65),(R Z4100 u114 114),(R (R Z7773 u47 47) u95 95),(R u65 Z218 65)⟩,⟨Z1070,Z5158,Z1070,Z1070⟩,⟨(R Z1971 u110 110),(R Z5867 u124 124),(R Z1971 u110 110),(R Z1971 u110 110)⟩,⟨(R u117 Z2848 117),Z6917,(R u117 Z2848 117),(R u117 Z2848 117)⟩⟩,⟨⟨(R u65 Z428 65),Z4416,(R u65 Z428 65),(R u65 Z428 65)⟩,⟨(R u96 Z1216 96),Z5331,(R u96 Z1216 96),(R u96 Z1216 96)⟩,⟨(R u121 Z2123 121),Z6174,(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨(R u121 (R u117 Z3136 117) 121),Z7075,(R u121 (R u117 Z3136 117) 121),(R u121 (R u117 Z3136 117) 121)⟩⟩,⟨⟨(R u14 Z654 14),(R Z4658 u120 120),(R u14 Z654 14),(R u14 Z654 14)⟩,⟨Z1471,Z5570,Z1471,Z1471⟩,⟨(R u46 (R u14 Z2364 14) 46),Z6410,(R u46 (R u14 Z2364 14) 46),(R u46 (R u14 Z2364 14) 46)⟩,⟨Z3530,(R Z7275 u47 47),Z3530,Z3530⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z37 1) 4),Z3829,Z7477,(R u4 (R u1 Z37 1) 4)⟩,⟨(R Z938 u27 27),(R Z5029 u109 109),(R Z938 u27 27),(R Z938 u27 27)⟩,⟨Z1817,(R Z5813 u120 120),Z1817,Z1817⟩,⟨(R u53 Z2732 53),Z6781,(R u53 Z2732 53),(R u53 Z2732 53)⟩⟩,⟨⟨Z291,(R Z4166 u114 114),Z291,Z291⟩,⟨Z1114,(R Z5188 u120 120),Z1114,Z1114⟩,⟨Z2008,Z5990,Z2008,Z2008⟩,⟨(R u57 Z2929 57),Z6941,(R u57 Z2929 57),(R u57 Z2929 57)⟩⟩,⟨⟨(R Z517 u27 27),(R Z4504 u124 124),(R Z517 u27 27),(R Z517 u27 27)⟩,⟨(R u121 (R u91 Z1277 91) 121),(R Z5387 u124 124),(R u121 (R u91 Z1277 91) 121),(R u121 (R u91 Z1277 91) 121)⟩,⟨Z2191,Z6246,Z2191,Z2191⟩,⟨(R u128 Z3245 128),Z7123,(R u128 Z3245 128),(R u128 Z3245 128)⟩⟩,⟨⟨(R u46 (R u14 Z670 14) 46),(R Z4686 u114 114),(R u46 (R u14 Z670 14) 46),(R u46 (R u14 Z670 14) 46)⟩,⟨(R u14 Z1510 14),Z5678,(R u14 Z1510 14),(R u14 Z1510 14)⟩,⟨(R Z2453 u109 109),Z6514,(R Z2453 u109 109),(R Z2453 u109 109)⟩,⟨Z3587,(R Z7311 u95 95),Z3587,Z3587⟩⟩⟩,⟨⟨⟨(R u4 Z144 4),Z3873,Z7540,(R u4 Z144 4)⟩,⟨(R u4 Z982 4),(R Z5052 u120 120),(R u4 Z982 4),(R u4 Z982 4)⟩,⟨(R u68 Z1857 68),(R (R Z5829 u109 109) u124 124),(R u68 Z1857 68),(R u68 Z1857 68)⟩,⟨(R u117 Z2751 117),Z6819,(R u117 Z2751 117),(R u117 Z2751 117)⟩⟩,⟨⟨Z332,Z4225,Z332,Z332⟩,⟨Z1130,(R Z5250 u109 109),Z1130,Z1130⟩,⟨Z2029,Z6048,Z2029,Z2029⟩,⟨Z2946,(R Z6992 u95 95),Z2946,Z2946⟩⟩,⟨⟨(R u4 Z560 4),Z4593,(R u4 Z560 4),(R u4 Z560 4)⟩,⟨Z1326,Z5410,Z1326,Z1326⟩,⟨Z2234,Z6294,Z2234,Z2234⟩,⟨Z3352,Z7177,Z3352,Z3352⟩⟩,⟨⟨(R Z731 u47 47),(R Z4720 u120 120),(R Z731 u47 47),(R Z731 u47 47)⟩,⟨Z1568,(R Z5696 u114 114),Z1568,Z1568⟩,⟨(R Z2502 u110 110),(R Z6594 u95 95),(R Z2502 u110 110),(R Z2502 u110 110)⟩,⟨Z3639,(R (R Z7367 u47 47) u95 95),Z3639,Z3639⟩⟩⟩,⟨⟨⟨(R u68 Z169 68),(R Z3950 u114 114),(R Z7685 u47 47),(R u68 Z169 68)⟩,⟨Z1018,Z5087,Z1018,Z1018⟩,⟨(R u117 Z1909 117),(R (R Z5847 u120 120) u124 124),(R u117 Z1909 117),(R u117 Z1909 117)⟩,⟨(R (R Z2805 u114 114) u120 120),Z6885,(R (R Z2805 u114 114) u120 120),(R (R Z2805 u114 114) u120 120)⟩⟩,⟨⟨(R u68 Z367 68),(R Z4302 u124 124),(R u68 Z367 68),(R u68 Z367 68)⟩,⟨(R Z1177 u95 95),(R (R Z5289 u109 109) u124 124),(R Z1177 u95 95),(R Z1177 u95 95)⟩,⟨Z2067,Z6094,Z2067,Z2067⟩,⟨(R u57 Z3013 57),(R Z7050 u47 47),(R u57 Z3013 57),(R u57 Z3013 57)⟩⟩,⟨⟨Z599,(R (R Z4628 u109 109) u114 114),Z599,Z599⟩,⟨(R (R u91 Z1393 91) u95 95),Z5552,(R (R u91 Z1393 91) u95 95),(R (R u91 Z1393 91) u95 95)⟩,⟨(R u106 Z2269 106),Z6326,(R u106 Z2269 106),(R u106 Z2269 106)⟩,⟨Z3424,(R Z7224 u47 47),Z3424,Z3424⟩⟩,⟨⟨(R Z757 u95 95),(R Z4933 u120 120),(R Z757 u95 95),(R Z757 u95 95)⟩,⟨(R u1 Z1666 1),(R Z5731 u109 109),(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨Z2649,Z6682,Z2649,Z2649⟩,⟨Z3721,Z7412,Z3721,Z3721⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3784,(R Z7454 u95 95),(R u65 Z24 65)⟩,⟨Z864,Z4991,Z864,Z864⟩,⟨Z1788,(R Z5796 u114 114),Z1788,Z1788⟩,⟨(R (R (R Z2713 u114 114) u120 120) u124 124),(R Z6761 u47 47),(R (R (R Z2713 u114 114) u120 120) u124 124),(R (R (R Z2713 u114 114) u120 120) u124 124)⟩⟩,⟨⟨(R u14 Z242 14),(R Z4112 u124 124),(R (R Z7788 u47 47) u95 95),(R u14 Z242 14)⟩,⟨Z1088,(R (R Z5166 u109 109) u114 114),Z1088,Z1088⟩,⟨(R Z1975 u110 110),(R Z5872 u124 124),(R Z1975 u110 110),(R Z1975 u110 110)⟩,⟨(R Z2881 u64 64),(R Z6923 u95 95),(R Z2881 u64 64),(R Z2881 u64 64)⟩⟩,⟨⟨Z440,Z4478,Z440,Z440⟩,⟨Z1235,Z5338,Z1235,Z1235⟩,⟨(R u106 Z2171 106),Z6186,(R u106 Z2171 106),(R u106 Z2171 106)⟩,⟨(R Z3180 u64 64),Z7080,(R Z3180 u64 64),(R Z3180 u64 64)⟩⟩,⟨⟨(R u14 Z658 14),(R Z4663 u124 124),(R u14 Z658 14),(R u14 Z658 14)⟩,⟨Z1481,Z5579,Z1481,Z1481⟩,⟨Z2434,Z6442,Z2434,Z2434⟩,⟨Z3545,(R Z7290 u47 47),Z3545,Z3545⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z63 65) 68),Z3837,Z7501,(R u68 (R u65 Z63 65) 68)⟩,⟨Z950,(R Z5034 u109 109),Z950,Z950⟩,⟨(R u4 Z1827 4),(R (R Z5817 u109 109) u114 114),(R u4 Z1827 4),(R u4 Z1827 4)⟩,⟨(R u117 Z2738 117),Z6785,(R u117 Z2738 117),(R u117 Z2738 117)⟩⟩,⟨⟨Z303,(R Z4175 u120 120),Z303,Z303⟩,⟨Z1118,Z5192,Z1118,Z1118⟩,⟨Z2013,Z6006,Z2013,Z2013⟩,⟨(R u121 Z2933 121),Z6953,(R u121 Z2933 121),(R u121 Z2933 121)⟩⟩,⟨⟨Z526,Z4526,Z526,Z526⟩,⟨Z1290,(R (R Z5391 u109 109) u114 114),Z1290,Z1290⟩,⟨(R Z2214 u47 47),Z6256,(R Z2214 u47 47),(R Z2214 u47 47)⟩,⟨(R u128 (R u96 Z3306 96) 128),Z7132,(R u128 (R u96 Z3306 96) 128),(R u128 (R u96 Z3306 96) 128)⟩⟩,⟨⟨Z706,(R Z4695 u120 120),Z706,Z706⟩,⟨(R u14 Z1520 14),(R (R Z5684 u109 109) u124 124),(R u14 Z1520 14),(R u14 Z1520 14)⟩,⟨(R u46 Z2469 46),Z6538,(R u46 Z2469 46),(R u46 Z2469 46)⟩,⟨Z3594,Z7337,Z3594,Z3594⟩⟩⟩,⟨⟨⟨(R u4 Z153 4),Z3877,Z7586,(R u4 Z153 4)⟩,⟨(R u4 Z989 4),Z5057,(R u4 Z989 4),(R u4 Z989 4)⟩,⟨(R u68 Z1863 68),(R (R Z5833 u109 109) u120 120),(R u68 Z1863 68),(R u68 Z1863 68)⟩,⟨(R u53 Z2755 53),Z6829,(R u53 Z2755 53),(R u53 Z2755 53)⟩⟩,⟨⟨(R u4 Z339 4),(R Z4238 u120 120),(R u4 Z339 4),(R u4 Z339 4)⟩,⟨Z1135,Z5261,Z1135,Z1135⟩,⟨Z2036,Z6058,Z2036,Z2036⟩,⟨(R u57 Z2951 57),(R Z7004 u95 95),(R u57 Z2951 57),(R u57 Z2951 57)⟩⟩,⟨⟨(R u4 Z566 4),Z4604,(R u4 Z566 4),(R u4 Z566 4)⟩,⟨Z1336,(R Z5416 u124 124),Z1336,Z1336⟩,⟨Z2239,Z6302,Z2239,Z2239⟩,⟨Z3359,(R Z7185 u47 47),Z3359,Z3359⟩⟩,⟨⟨Z736,(R Z4726 u124 124),Z736,Z736⟩,⟨(R (R Z1578 u27 27) u32 32),Z5700,(R (R Z1578 u27 27) u32 32),(R (R Z1578 u27 27) u32 32)⟩,⟨(R u121 (R u117 Z2550 117) 121),Z6622,(R u121 (R u117 Z2550 117) 121),(R u121 (R u117 Z2550 117) 121)⟩,⟨Z3647,Z7386,Z3647,Z3647⟩⟩⟩,⟨⟨⟨(R u68 Z173 68),Z3971,(R (R Z7702 u47 47) u95 95),(R u68 Z173 68)⟩,⟨(R u53 Z1038 53),(R Z5111 u120 120),(R u53 Z1038 53),(R u53 Z1038 53)⟩,⟨Z1931,Z5852,Z1931,Z1931⟩,⟨(R u53 Z2810 53),(R Z6898 u47 47),(R u53 Z2810 53),(R u53 Z2810 53)⟩⟩,⟨⟨(R u68 Z378 68),Z4380,(R u68 Z378 68),(R u68 Z378 68)⟩,⟨Z1182,Z5293,Z1182,Z1182⟩,⟨(R Z2079 u120 120),Z6110,(R Z2079 u120 120),(R Z2079 u120 120)⟩,⟨(R u121 Z3039 121),Z7058,(R u121 Z3039 121),(R u121 Z3039 121)⟩⟩,⟨⟨(R u14 Z609 14),(R (R Z4636 u109 109) u120 120),(R u14 Z609 14),(R u14 Z609 14)⟩,⟨(R (R Z1415 u27 27) u32 32),Z5558,(R (R Z1415 u27 27) u32 32),(R (R Z1415 u27 27) u32 32)⟩,⟨(R u106 Z2279 106),(R Z6338 u47 47),(R u106 Z2279 106),(R u106 Z2279 106)⟩,⟨Z3430,(R Z7239 u95 95),Z3430,Z3430⟩⟩,⟨⟨(R u14 Z762 14),Z4943,(R u14 Z762 14),(R u14 Z762 14)⟩,⟨(R u65 Z1698 65),(R (R Z5740 u114 114) u124 124),(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨Z2661,Z6719,Z2661,Z2661⟩,⟨Z3729,Z7428,Z3729,Z3729⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3737,Z7438,(R u1 Z7 1)⟩,⟨(R u96 Z792 96),(R Z4948 u120 120),(R u96 Z792 96),(R u96 Z792 96)⟩,⟨(R Z1736 u42 42),(R Z5749 u120 120),(R Z1736 u42 42),(R Z1736 u42 42)⟩,⟨Z2669,Z6736,Z2669,Z2669⟩⟩,⟨⟨(R u65 Z202 65),Z4076,(R (R Z7738 u47 47) u95 95),(R u65 Z202 65)⟩,⟨(R u117 Z1058 117),Z5131,(R u117 Z1058 117),(R u117 Z1058 117)⟩,⟨Z1951,(R (R Z5859 u114 114) u120 120),Z1951,Z1951⟩,⟨(R u53 Z2821 53),Z6907,(R u53 Z2821 53),(R u53 Z2821 53)⟩⟩,⟨⟨(R u1 Z398 1),Z4394,(R u1 Z398 1),(R u1 Z398 1)⟩,⟨Z1198,(R Z5303 u120 120),Z1198,Z1198⟩,⟨(R u57 Z2095 57),Z6142,(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨(R Z3073 u64 64),(R Z7065 u47 47),(R Z3073 u64 64),(R Z3073 u64 64)⟩⟩,⟨⟨(R Z646 u78 78),(R Z4642 u109 109),(R Z646 u78 78),(R Z646 u78 78)⟩,⟨(R u96 (R u91 Z1425 91) 96),(R (R Z5563 u109 109) u124 124),(R u96 (R u91 Z1425 91) 96),(R u96 (R u91 Z1425 91) 96)⟩,⟨(R u46 Z2351 46),(R Z6366 u95 95),(R u46 Z2351 46),(R u46 Z2351 46)⟩,⟨Z3488,(R Z7248 u95 95),Z3488,Z3488⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3801,Z7462,(R u65 Z29 65)⟩,⟨Z901,(R Z5004 u109 109),Z901,Z901⟩,⟨Z1803,(R (R Z5804 u114 114) u124 124),Z1803,Z1803⟩,⟨(R (R (R Z2718 u114 114) u120 120) u124 124),Z6769,(R (R (R Z2718 u114 114) u120 120) u124 124),(R (R (R Z2718 u114 114) u120 120) u124 124)⟩⟩,⟨⟨Z270,Z4118,(R Z7830 u47 47),Z270⟩,⟨Z1103,(R Z5172 u114 114),Z1103,Z1103⟩,⟨(R Z1998 u47 47),Z5968,(R Z1998 u47 47),(R Z1998 u47 47)⟩,⟨(R u57 Z2918 57),Z6933,(R u57 Z2918 57),(R u57 Z2918 57)⟩⟩,⟨⟨(R u106 Z482 106),(R Z4490 u114 114),(R u106 Z482 106),(R u106 Z482 106)⟩,⟨(R u57 Z1254 57),Z5361,(R u57 Z1254 57),(R u57 Z1254 57)⟩,⟨(R (R u106 Z2183 106) u110 110),(R Z6222 u47 47),(R (R u106 Z2183 106) u110 110),(R (R u106 Z2183 106) u110 110)⟩,⟨(R (R Z3232 u47 47) u64 64),Z7093,(R (R Z3232 u47 47) u64 64),(R (R Z3232 u47 47) u64 64)⟩⟩,⟨⟨(R u14 Z663 14),(R Z4674 u114 114),(R u14 Z663 14),(R u14 Z663 14)⟩,⟨(R Z1499 u95 95),Z5586,(R Z1499 u95 95),(R Z1499 u95 95)⟩,⟨Z2445,Z6469,Z2445,Z2445⟩,⟨Z3563,Z7297,Z3563,Z3563⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z90 1) 4),Z3859,Z7516,(R u4 (R u1 Z90 1) 4)⟩,⟨(R u91 Z961 91),Z5040,(R u91 Z961 91),(R u91 Z961 91)⟩,⟨(R u4 Z1836 4),(R Z5822 u109 109),(R u4 Z1836 4),(R u4 Z1836 4)⟩,⟨(R u117 Z2743 117),Z6791,(R u117 Z2743 117),(R u117 Z2743 117)⟩⟩,⟨⟨Z317,Z4187,Z317,Z317⟩,⟨Z1123,Z5207,Z1123,Z1123⟩,⟨Z2022,Z6034,Z2022,Z2022⟩,⟨(R u121 Z2938 121),(R Z6973 u95 95),(R u121 Z2938 121),(R u121 Z2938 121)⟩⟩,⟨⟨Z541,(R Z4540 u120 120),Z541,Z541⟩,⟨Z1308,(R Z5396 u109 109),Z1308,Z1308⟩,⟨Z2222,Z6270,Z2222,Z2222⟩,⟨Z3323,(R Z7143 u95 95),Z3323,Z3323⟩⟩,⟨⟨Z713,(R Z4713 u120 120),Z713,Z713⟩,⟨Z1535,(R Z5689 u120 120),Z1535,Z1535⟩,⟨(R u128 Z2488 128),Z6562,(R u128 Z2488 128),(R u128 Z2488 128)⟩,⟨Z3611,(R Z7353 u95 95),Z3611,Z3611⟩⟩⟩,⟨⟨⟨(R u68 Z162 68),Z3883,Z7641,(R u68 Z162 68)⟩,⟨(R u68 Z1006 68),Z5074,(R u68 Z1006 68),(R u68 Z1006 68)⟩,⟨(R u53 Z1885 53),(R Z5838 u114 114),(R u53 Z1885 53),(R u53 Z1885 53)⟩,⟨(R u53 Z2760 53),(R Z6845 u47 47),(R u53 Z2760 53),(R u53 Z2760 53)⟩⟩,⟨⟨(R u4 Z347 4),Z4249,(R u4 Z347 4),(R u4 Z347 4)⟩,⟨Z1153,(R Z5281 u120 120),Z1153,Z1153⟩,⟨Z2053,Z6076,Z2053,Z2053⟩,⟨(R u121 (R u106 Z2982 106) 121),Z7020,(R u121 (R u106 Z2982 106) 121),(R u121 (R u106 Z2982 106) 121)⟩⟩,⟨⟨(R u68 Z583 68),Z4614,(R u68 Z583 68),(R u68 Z583 68)⟩,⟨(R u91 Z1375 91),(R Z5528 u120 120),(R u91 Z1375 91),(R u91 Z1375 91)⟩,⟨Z2248,Z6310,Z2248,Z2248⟩,⟨Z3386,(R Z7193 u95 95),Z3386,Z3386⟩⟩,⟨⟨Z746,Z4910,Z746,Z746⟩,⟨(R u128 (R u96 Z1648 96) 128),Z5723,(R u128 (R u96 Z1648 96) 128),(R u128 (R u96 Z1648 96) 128)⟩,⟨Z2584,Z6646,Z2584,Z2584⟩,⟨Z3686,Z7401,Z3686,Z3686⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3756,(R Z7444 u95 95),(R u1 Z13 1)⟩,⟨(R Z806 u78 78),(R Z4971 u109 109),(R Z806 u78 78),(R Z806 u78 78)⟩,⟨(R u106 Z1749 106),(R Z5789 u109 109),(R u106 Z1749 106),(R u106 Z1749 106)⟩,⟨Z2675,Z6741,Z2675,Z2675⟩⟩,⟨⟨(R u65 Z212 65),(R Z4092 u109 109),Z7757,(R u65 Z212 65)⟩,⟨(R u117 Z1065 117),Z5146,(R u117 Z1065 117),(R u117 Z1065 117)⟩,⟨Z1963,(R Z5864 u120 120),Z1963,Z1963⟩,⟨(R u117 Z2845 117),Z6912,(R u117 Z2845 117),(R u117 Z2845 117)⟩⟩,⟨⟨(R u65 Z422 65),(R Z4407 u120 120),(R u65 Z422 65),(R u65 Z422 65)⟩,⟨(R Z1208 u32 32),(R Z5310 u124 124),(R Z1208 u32 32),(R Z1208 u32 32)⟩,⟨(R u121 (R u106 Z2112 106) 121),Z6162,(R u121 (R u106 Z2112 106) 121),(R u121 (R u106 Z2112 106) 121)⟩,⟨(R u57 (R u53 Z3116 53) 57),Z7071,(R u57 (R u53 Z3116 53) 57),(R u57 (R u53 Z3116 53) 57)⟩⟩,⟨⟨(R (R Z650 u78 78) u109 109),(R Z4650 u114 114),(R (R Z650 u78 78) u109 109),(R (R Z650 u78 78) u109 109)⟩,⟨Z1450,Z5567,Z1450,Z1450⟩,⟨(R u46 (R u14 Z2358 14) 46),(R Z6390 u47 47),(R u46 (R u14 Z2358 14) 46),(R u46 (R u14 Z2358 14) 46)⟩,⟨Z3505,(R (R Z7262 u47 47) u95 95),Z3505,Z3505⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3826,Z7472,(R u65 Z33 65)⟩,⟨(R Z915 u114 114),(R Z5023 u114 114),(R Z915 u114 114),(R Z915 u114 114)⟩,⟨Z1814,Z5809,Z1814,Z1814⟩,⟨(R u53 Z2728 53),(R Z6776 u47 47),(R u53 Z2728 53),(R u53 Z2728 53)⟩⟩,⟨⟨(R Z279 u78 78),Z4142,(R Z279 u78 78),(R Z279 u78 78)⟩,⟨Z1108,Z5177,Z1108,Z1108⟩,⟨(R Z2003 u47 47),Z5978,(R Z2003 u47 47),(R Z2003 u47 47)⟩,⟨(R u57 Z2926 57),(R Z6937 u95 95),(R u57 Z2926 57),(R u57 Z2926 57)⟩⟩,⟨⟨Z506,(R Z4498 u120 120),Z506,Z506⟩,⟨(R u121 Z1271 121),(R Z5382 u109 109),(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨(R (R u106 Z2187 106) u110 110),Z6236,(R (R u106 Z2187 106) u110 110),(R (R u106 Z2187 106) u110 110)⟩,⟨(R Z3237 u47 47),(R Z7115 u47 47),(R Z3237 u47 47),(R Z3237 u47 47)⟩⟩,⟨⟨(R u46 (R u14 Z667 14) 46),(R (R Z4681 u114 114) u124 124),(R u46 (R u14 Z667 14) 46),(R u46 (R u14 Z667 14) 46)⟩,⟨Z1507,Z5661,Z1507,Z1507⟩,⟨(R Z2449 u109 109),(R Z6484 u47 47),(R Z2449 u109 109),(R Z2449 u109 109)⟩,⟨Z3583,Z7302,Z3583,Z3583⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z116 65) 68),Z3863,Z7529,(R u68 (R u65 Z116 65) 68)⟩,⟨(R u4 Z976 4),(R Z5045 u114 114),(R u4 Z976 4),(R u4 Z976 4)⟩,⟨(R u68 Z1851 68),(R (R Z5826 u109 109) u114 114),(R u68 Z1851 68),(R u68 Z1851 68)⟩,⟨(R u117 Z2748 117),Z6800,(R u117 Z2748 117),(R u117 Z2748 117)⟩⟩,⟨⟨Z328,Z4219,Z328,Z328⟩,⟨Z1127,(R Z5232 u124 124),Z1127,Z1127⟩,⟨Z2026,Z6042,Z2026,Z2026⟩,⟨(R u121 Z2943 121),Z6985,(R u121 Z2943 121),(R u121 Z2943 121)⟩⟩,⟨⟨(R u4 Z554 4),Z4547,(R u4 Z554 4),(R u4 Z554 4)⟩,⟨Z1319,(R Z5400 u124 124),Z1319,Z1319⟩,⟨Z2228,(R Z6282 u47 47),Z2228,Z2228⟩,⟨Z3337,(R Z7164 u47 47),Z3337,Z3337⟩⟩,⟨⟨Z722,(R Z4717 u120 120),Z722,Z722⟩,⟨Z1544,(R Z5693 u114 114),Z1544,Z1544⟩,⟨Z2498,(R Z6582 u95 95),Z2498,Z2498⟩,⟨Z3633,Z7360,Z3633,Z3633⟩⟩⟩,⟨⟨⟨(R u68 Z166 68),Z3898,(R (R Z7657 u47 47) u95 95),(R u68 Z166 68)⟩,⟨(R u68 Z1013 68),Z5081,(R u68 Z1013 68),(R u68 Z1013 68)⟩,⟨(R u117 Z1900 117),(R Z5842 u114 114),(R u117 Z1900 117),(R u117 Z1900 117)⟩,⟨(R u117 Z2787 117),(R Z6854 u95 95),(R u117 Z2787 117),(R u117 Z2787 117)⟩⟩,⟨⟨(R u68 Z361 68),Z4286,(R u68 Z361 68),(R u68 Z361 68)⟩,⟨Z1167,(R Z5285 u109 109),Z1167,Z1167⟩,⟨Z2060,Z6082,Z2060,Z2060⟩,⟨(R u57 Z3002 57),Z7042,(R u57 Z3002 57),(R u57 Z3002 57)⟩⟩,⟨⟨(R u68 Z590 68),(R Z4623 u109 109),(R u68 Z590 68),(R u68 Z590 68)⟩,⟨(R (R u91 Z1390 91) u95 95),(R Z5538 u120 120),(R (R u91 Z1390 91) u95 95),(R (R u91 Z1390 91) u95 95)⟩,⟨(R Z2264 u42 42),Z6318,(R Z2264 u42 42),(R Z2264 u42 42)⟩,⟨Z3415,(R Z7199 u47 47),Z3415,Z3415⟩⟩,⟨⟨(R Z754 u95 95),(R Z4917 u120 120),(R Z754 u95 95),(R Z754 u95 95)⟩,⟨(R u128 (R u96 Z1652 96) 128),(R (R Z5728 u109 109) u120 120),(R u128 (R u96 Z1652 96) 128),(R u128 (R u96 Z1652 96) 128)⟩,⟨Z2634,Z6666,Z2634,Z2634⟩,⟨Z3696,(R Z7408 u47 47),Z3696,Z3696⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3778,(R Z7450 u47 47),(R u65 Z20 65)⟩,⟨(R u65 Z845 65),(R Z4976 u124 124),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨Z1773,(R (R Z5793 u109 109) u124 124),Z1773,Z1773⟩,⟨Z2681,Z6746,Z2681,Z2681⟩⟩,⟨⟨(R u65 Z219 65),Z4104,(R (R Z7779 u47 47) u95 95),(R u65 Z219 65)⟩,⟨Z1076,Z5163,Z1076,Z1076⟩,⟨(R Z1972 u110 110),Z5868,(R Z1972 u110 110),(R Z1972 u110 110)⟩,⟨Z2871,Z6920,Z2871,Z2871⟩⟩,⟨⟨(R u65 Z430 65),Z4418,(R u65 Z430 65),(R u65 Z430 65)⟩,⟨(R u96 Z1219 96),(R Z5332 u109 109),(R u96 Z1219 96),(R u96 Z1219 96)⟩,⟨(R u121 Z2125 121),Z6176,(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨(R u121 (R u117 Z3142 117) 121),Z7076,(R u121 (R u117 Z3142 117) 121),(R u121 (R u117 Z3142 117) 121)⟩⟩,⟨⟨(R u14 Z655 14),(R Z4659 u120 120),(R u14 Z655 14),(R u14 Z655 14)⟩,⟨Z1472,Z5571,Z1472,Z1472⟩,⟨(R u46 (R u14 Z2368 14) 46),(R Z6414 u95 95),(R u46 (R u14 Z2368 14) 46),(R u46 (R u14 Z2368 14) 46)⟩,⟨Z3531,(R Z7280 u47 47),Z3531,Z3531⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z38 1) 4),Z3830,(R Z7480 u47 47),(R u4 (R u1 Z38 1) 4)⟩,⟨Z940,(R (R Z5030 u109 109) u114 114),Z940,Z940⟩,⟨Z1818,(R Z5814 u124 124),Z1818,Z1818⟩,⟨(R u53 Z2735 53),Z6782,(R u53 Z2735 53),(R u53 Z2735 53)⟩⟩,⟨⟨Z295,(R Z4167 u114 114),Z295,Z295⟩,⟨Z1115,(R Z5189 u120 120),Z1115,Z1115⟩,⟨Z2010,(R Z5994 u95 95),Z2010,Z2010⟩,⟨(R u121 Z2930 121),(R Z6943 u47 47),(R u121 Z2930 121),(R u121 Z2930 121)⟩⟩,⟨⟨(R Z518 u27 27),Z4506,(R Z518 u27 27),(R Z518 u27 27)⟩,⟨(R u121 Z1279 121),Z5388,(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨Z2198,Z6248,Z2198,Z2198⟩,⟨(R Z3263 u95 95),Z7126,(R Z3263 u95 95),(R Z3263 u95 95)⟩⟩,⟨⟨(R u46 (R u14 Z671 14) 46),(R Z4688 u114 114),(R u46 (R u14 Z671 14) 46),(R u46 (R u14 Z671 14) 46)⟩,⟨(R u14 Z1517 14),(R Z5680 u109 109),(R u14 Z1517 14),(R u14 Z1517 14)⟩,⟨Z2454,(R Z6522 u47 47),Z2454,Z2454⟩,⟨Z3589,(R Z7329 u47 47),Z3589,Z3589⟩⟩⟩,⟨⟨⟨(R u4 Z145 4),Z3874,Z7567,(R u4 Z145 4)⟩,⟨(R u4 Z984 4),(R Z5053 u120 120),(R u4 Z984 4),(R u4 Z984 4)⟩,⟨(R u68 Z1859 68),(R Z5830 u109 109),(R u68 Z1859 68),(R u68 Z1859 68)⟩,⟨(R u117 Z2752 117),(R Z6820 u95 95),(R u117 Z2752 117),(R u117 Z2752 117)⟩⟩,⟨⟨Z333,Z4226,Z333,Z333⟩,⟨Z1131,Z5251,Z1131,Z1131⟩,⟨Z2030,Z6050,Z2030,Z2030⟩,⟨(R u57 Z2947 57),(R Z6998 u47 47),(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨(R u4 Z561 4),Z4595,(R u4 Z561 4),(R u4 Z561 4)⟩,⟨Z1328,(R Z5413 u120 120),Z1328,Z1328⟩,⟨Z2236,Z6296,Z2236,Z2236⟩,⟨Z3353,Z7178,Z3353,Z3353⟩⟩,⟨⟨Z732,(R Z4721 u124 124),Z732,Z732⟩,⟨Z1569,(R Z5697 u114 114),Z1569,Z1569⟩,⟨(R u57 (R u53 Z2512 53) 57),Z6602,(R u57 (R u53 Z2512 53) 57),(R u57 (R u53 Z2512 53) 57)⟩,⟨Z3641,(R Z7368 u95 95),Z3641,Z3641⟩⟩⟩,⟨⟨⟨(R u68 Z170 68),Z3954,Z7691,(R u68 Z170 68)⟩,⟨Z1023,Z5104,Z1023,Z1023⟩,⟨(R u117 Z1913 117),(R Z5848 u120 120),(R u117 Z1913 117),(R u117 Z1913 117)⟩,⟨(R u53 Z2807 53),Z6886,(R u53 Z2807 53),(R u53 Z2807 53)⟩⟩,⟨⟨(R u68 Z371 68),Z4306,(R u68 Z371 68),(R u68 Z371 68)⟩,⟨(R Z1179 u95 95),(R Z5290 u109 109),(R Z1179 u95 95),(R Z1179 u95 95)⟩,⟨Z2071,Z6102,Z2071,Z2071⟩,⟨(R u121 Z3036 121),Z7053,(R u121 Z3036 121),(R u121 Z3036 121)⟩⟩,⟨⟨(R u14 Z602 14),(R Z4630 u109 109),(R u14 Z602 14),(R u14 Z602 14)⟩,⟨Z1394,(R Z5553 u114 114),Z1394,Z1394⟩,⟨(R u106 Z2270 106),Z6328,(R u106 Z2270 106),(R u106 Z2270 106)⟩,⟨Z3425,Z7227,Z3425,Z3425⟩⟩,⟨⟨Z758,Z4935,Z758,Z758⟩,⟨(R u65 Z1689 65),(R Z5734 u120 120),(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨Z2658,(R Z6702 u47 47),Z2658,Z2658⟩,⟨Z3722,Z7421,Z3722,Z3722⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3786,(R Z7455 u95 95),(R u65 Z25 65)⟩,⟨Z882,(R Z4994 u109 109),Z882,Z882⟩,⟨Z1789,Z5797,Z1789,Z1789⟩,⟨(R (R (R Z2714 u114 114) u120 120) u124 124),Z6762,(R (R (R Z2714 u114 114) u120 120) u124 124),(R (R (R Z2714 u114 114) u120 120) u124 124)⟩⟩,⟨⟨(R u14 Z248 14),Z4113,(R (R Z7794 u47 47) u95 95),(R u14 Z248 14)⟩,⟨Z1093,(R (R Z5168 u109 109) u120 120),Z1093,Z1093⟩,⟨(R Z1976 u110 110),Z5954,(R Z1976 u110 110),(R Z1976 u110 110)⟩,⟨(R Z2883 u64 64),Z6926,(R Z2883 u64 64),(R Z2883 u64 64)⟩⟩,⟨⟨(R u14 Z452 14),(R Z4482 u109 109),(R u14 Z452 14),(R u14 Z452 14)⟩,⟨(R u57 Z1242 57),Z5352,(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨(R u106 Z2176 106),Z6188,(R u106 Z2176 106),(R u106 Z2176 106)⟩,⟨(R u128 Z3197 128),Z7083,(R u128 Z3197 128),(R u128 Z3197 128)⟩⟩,⟨⟨(R u46 (R u14 Z659 14) 46),Z4666,(R u46 (R u14 Z659 14) 46),(R u46 (R u14 Z659 14) 46)⟩,⟨(R Z1495 u95 95),(R Z5582 u120 120),(R Z1495 u95 95),(R Z1495 u95 95)⟩,⟨Z2435,Z6453,Z2435,Z2435⟩,⟨Z3546,Z7293,Z3546,Z3546⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z64 65) 68),Z3839,Z7502,(R u68 (R u65 Z64 65) 68)⟩,⟨(R u91 Z952 91),(R Z5035 u109 109),(R u91 Z952 91),(R u91 Z952 91)⟩,⟨(R u4 Z1828 4),(R Z5818 u109 109),(R u4 Z1828 4),(R u4 Z1828 4)⟩,⟨(R u117 Z2739 117),Z6786,(R u117 Z2739 117),(R u117 Z2739 117)⟩⟩,⟨⟨Z304,(R Z4178 u124 124),Z304,Z304⟩,⟨Z1119,Z5199,Z1119,Z1119⟩,⟨Z2014,Z6010,Z2014,Z2014⟩,⟨(R u121 Z2934 121),(R Z6956 u47 47),(R u121 Z2934 121),(R u121 Z2934 121)⟩⟩,⟨⟨(R u91 Z531 91),Z4528,(R u91 Z531 91),(R u91 Z531 91)⟩,⟨Z1299,(R Z5392 u109 109),Z1299,Z1299⟩,⟨(R Z2215 u47 47),(R Z6260 u95 95),(R Z2215 u47 47),(R Z2215 u47 47)⟩,⟨(R u128 (R (R Z3311 u120 120) u124 124) 128),(R Z7134 u47 47),(R u128 (R (R Z3311 u120 120) u124 124) 128),(R u128 (R (R Z3311 u120 120) u124 124) 128)⟩⟩,⟨⟨Z707,(R Z4697 u124 124),Z707,Z707⟩,⟨(R u96 Z1527 96),(R Z5685 u109 109),(R u96 Z1527 96),(R u96 Z1527 96)⟩,⟨Z2472,Z6542,Z2472,Z2472⟩,⟨Z3595,(R Z7340 u47 47),Z3595,Z3595⟩⟩⟩,⟨⟨⟨(R u4 Z154 4),Z3879,(R Z7594 u47 47),(R u4 Z154 4)⟩,⟨(R u4 Z990 4),(R Z5065 u109 109),(R u4 Z990 4),(R u4 Z990 4)⟩,⟨(R u68 Z1864 68),(R (R Z5834 u109 109) u120 120),(R u68 Z1864 68),(R u68 Z1864 68)⟩,⟨(R u53 Z2756 53),Z6833,(R u53 Z2756 53),(R u53 Z2756 53)⟩⟩,⟨⟨(R u4 Z340 4),(R Z4239 u120 120),(R u4 Z340 4),(R u4 Z340 4)⟩,⟨Z1137,Z5266,Z1137,Z1137⟩,⟨Z2038,Z6062,Z2038,Z2038⟩,⟨(R u57 Z2953 57),(R (R Z7006 u47 47) u95 95),(R u57 Z2953 57),(R u57 Z2953 57)⟩⟩,⟨⟨(R u68 Z574 68),(R Z4606 u120 120),(R u68 Z574 68),(R u68 Z574 68)⟩,⟨Z1337,Z5417,Z1337,Z1337⟩,⟨Z2240,Z6304,Z2240,Z2240⟩,⟨Z3373,Z7186,Z3373,Z3373⟩⟩,⟨⟨Z738,Z4729,Z738,Z738⟩,⟨(R u96 Z1644 96),(R Z5703 u120 120),(R u96 Z1644 96),(R u96 Z1644 96)⟩,⟨(R u121 (R u117 Z2551 117) 121),Z6630,(R u121 (R u117 Z2551 117) 121),(R u121 (R u117 Z2551 117) 121)⟩,⟨Z3649,(R Z7389 u47 47),Z3649,Z3649⟩⟩⟩,⟨⟨⟨(R u68 Z174 68),Z4050,(R Z7703 u95 95),(R u68 Z174 68)⟩,⟨(R u53 Z1041 53),(R Z5112 u124 124),(R u53 Z1041 53),(R u53 Z1041 53)⟩,⟨(R u46 Z1935 46),(R (R Z5854 u114 114) u124 124),(R u46 Z1935 46),(R u46 Z1935 46)⟩,⟨(R u53 Z2817 53),Z6899,(R u53 Z2817 53),(R u53 Z2817 53)⟩⟩,⟨⟨(R u68 Z379 68),(R Z4389 u109 109),(R u68 Z379 68),(R u68 Z379 68)⟩,⟨Z1186,(R Z5294 u120 120),Z1186,Z1186⟩,⟨(R Z2080 u120 120),Z6112,(R Z2080 u120 120),(R Z2080 u120 120)⟩,⟨(R u121 (R u91 Z3040 91) 121),(R Z7059 u95 95),(R u121 (R u91 Z3040 91) 121),(R u121 (R u91 Z3040 91) 121)⟩⟩,⟨⟨Z615,(R (R Z4637 u109 109) u124 124),Z615,Z615⟩,⟨(R Z1418 u27 27),(R Z5559 u109 109),(R Z1418 u27 27),(R Z1418 u27 27)⟩,⟨(R u106 Z2281 106),(R Z6340 u47 47),(R u106 Z2281 106),(R u106 Z2281 106)⟩,⟨Z3462,Z7242,Z3462,Z3462⟩⟩,⟨⟨(R u14 Z771 14),(R Z4944 u109 109),(R u14 Z771 14),(R u14 Z771 14)⟩,⟨(R u65 Z1700 65),(R Z5741 u114 114),(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨Z2665,Z6725,Z2665,Z2665⟩,⟨Z3730,Z7429,Z3730,Z3730⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3738,Z7439,(R u1 Z8 1)⟩,⟨(R u96 Z794 96),(R Z4949 u124 124),(R u96 Z794 96),(R u96 Z794 96)⟩,⟨(R Z1738 u42 42),(R Z5750 u124 124),(R Z1738 u42 42),(R Z1738 u42 42)⟩,⟨Z2671,Z6737,Z2671,Z2671⟩⟩,⟨⟨(R u65 Z206 65),Z4080,(R Z7739 u95 95),(R u65 Z206 65)⟩,⟨(R u117 Z1059 117),Z5136,(R u117 Z1059 117),(R u117 Z1059 117)⟩,⟨Z1954,(R (R Z5860 u114 114) u124 124),Z1954,Z1954⟩,⟨(R u53 Z2822 53),(R Z6908 u95 95),(R u53 Z2822 53),(R u53 Z2822 53)⟩⟩,⟨⟨(R u65 Z415 65),Z4396,(R u65 Z415 65),(R u65 Z415 65)⟩,⟨(R Z1203 u32 32),Z5305,(R Z1203 u32 32),(R Z1203 u32 32)⟩,⟨(R u57 Z2097 57),Z6146,(R u57 Z2097 57),(R u57 Z2097 57)⟩,⟨(R Z3074 u64 64),Z7066,(R Z3074 u64 64),(R Z3074 u64 64)⟩⟩,⟨⟨(R (R Z647 u78 78) u109 109),(R Z4644 u109 109),(R (R Z647 u78 78) u109 109),(R (R Z647 u78 78) u109 109)⟩,⟨(R u96 (R u91 Z1426 91) 96),(R Z5564 u109 109),(R u96 (R u91 Z1426 91) 96),(R u96 (R u91 Z1426 91) 96)⟩,⟨(R u46 (R u14 Z2352 14) 46),Z6374,(R u46 (R u14 Z2352 14) 46),(R u46 (R u14 Z2352 14) 46)⟩,⟨Z3491,(R Z7254 u47 47),Z3491,Z3491⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3803,Z7463,(R u65 Z30 65)⟩,⟨Z911,Z5005,Z911,Z911⟩,⟨Z1805,(R Z5805 u114 114),Z1805,Z1805⟩,⟨(R u53 Z2721 53),(R Z6770 u95 95),(R u53 Z2721 53),(R u53 Z2721 53)⟩⟩,⟨⟨(R Z275 u78 78),Z4120,(R Z7834 u47 47),(R Z275 u78 78)⟩,⟨Z1104,(R Z5174 u120 120),Z1104,Z1104⟩,⟨Z2000,Z5970,Z2000,Z2000⟩,⟨(R u57 Z2920 57),Z6934,(R u57 Z2920 57),(R u57 Z2920 57)⟩⟩,⟨⟨(R Z487 u78 78),(R Z4492 u114 114),(R Z487 u78 78),(R Z487 u78 78)⟩,⟨(R u121 (R u91 Z1265 91) 121),Z5366,(R u121 (R u91 Z1265 91) 121),(R u121 (R u91 Z1265 91) 121)⟩,⟨(R (R u106 Z2184 106) u110 110),(R Z6224 u47 47),(R (R u106 Z2184 106) u110 110),(R (R u106 Z2184 106) u110 110)⟩,⟨(R Z3233 u64 64),Z7108,(R Z3233 u64 64),(R Z3233 u64 64)⟩⟩,⟨⟨(R u14 Z664 14),(R Z4676 u114 114),(R u14 Z664 14),(R u14 Z664 14)⟩,⟨Z1500,(R Z5655 u109 109),Z1500,Z1500⟩,⟨Z2446,Z6470,Z2446,Z2446⟩,⟨Z3566,(R Z7298 u95 95),Z3566,Z3566⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z91 1) 4),Z3860,Z7520,(R u4 (R u1 Z91 1) 4)⟩,⟨Z966,Z5041,Z966,Z966⟩,⟨(R u4 Z1837 4),(R (R Z5823 u109 109) u114 114),(R u4 Z1837 4),(R u4 Z1837 4)⟩,⟨(R u117 Z2744 117),Z6794,(R u117 Z2744 117),(R u117 Z2744 117)⟩⟩,⟨⟨Z321,Z4206,Z321,Z321⟩,⟨Z1124,(R Z5227 u109 109),Z1124,Z1124⟩,⟨Z2023,Z6036,Z2023,Z2023⟩,⟨(R u121 Z2939 121),Z6976,(R u121 Z2939 121),(R u121 Z2939 121)⟩⟩,⟨⟨Z546,(R Z4544 u124 124),Z546,Z546⟩,⟨Z1310,(R Z5397 u114 114),Z1310,Z1310⟩,⟨Z2224,Z6272,Z2224,Z2224⟩,⟨Z3325,Z7146,Z3325,Z3325⟩⟩,⟨⟨Z716,(R Z4714 u120 120),Z716,Z716⟩,⟨(R u96 Z1537 96),(R Z5690 u124 124),(R u96 Z1537 96),(R u96 Z1537 96)⟩,⟨Z2489,(R Z6570 u95 95),Z2489,Z2489⟩,⟨Z3613,Z7356,Z3613,Z3613⟩⟩⟩,⟨⟨⟨(R u68 Z163 68),Z3884,Z7644,(R u68 Z163 68)⟩,⟨(R u68 Z1008 68),Z5077,(R u68 Z1008 68),(R u68 Z1008 68)⟩,⟨(R u53 Z1887 53),(R (R Z5839 u114 114) u120 120),(R u53 Z1887 53),(R u53 Z1887 53)⟩,⟨(R u53 Z2761 53),Z6846,(R u53 Z2761 53),(R u53 Z2761 53)⟩⟩,⟨⟨(R u4 Z351 4),Z4250,(R u4 Z351 4),(R u4 Z351 4)⟩,⟨Z1155,(R Z5282 u124 124),Z1155,Z1155⟩,⟨Z2055,Z6077,Z2055,Z2055⟩,⟨Z2999,(R Z7024 u47 47),Z2999,Z2999⟩⟩,⟨⟨(R u68 Z586 68),Z4615,(R u68 Z586 68),(R u68 Z586 68)⟩,⟨(R u91 Z1387 91),Z5530,(R u91 Z1387 91),(R u91 Z1387 91)⟩,⟨Z2249,Z6312,Z2249,Z2249⟩,⟨Z3388,Z7195,Z3388,Z3388⟩⟩,⟨⟨Z749,Z4912,Z749,Z749⟩,⟨(R u96 Z1649 96),(R Z5725 u109 109),(R u96 Z1649 96),(R u96 Z1649 96)⟩,⟨Z2585,Z6654,Z2585,Z2585⟩,⟨Z3689,(R Z7402 u95 95),Z3689,Z3689⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3763,Z7446,(R u1 Z15 1)⟩,⟨(R u1 Z814 1),Z4972,(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R Z1761 u114 114),(R (R Z5790 u109 109) u114 114),(R Z1761 u114 114),(R Z1761 u114 114)⟩,⟨Z2677,Z6742,Z2677,Z2677⟩⟩,⟨⟨(R u65 Z213 65),Z4094,(R Z7760 u47 47),(R u65 Z213 65)⟩,⟨(R u117 Z1067 117),Z5147,(R u117 Z1067 117),(R u117 Z1067 117)⟩,⟨Z1966,(R Z5865 u120 120),Z1966,Z1966⟩,⟨(R u117 Z2846 117),(R Z6914 u47 47),(R u117 Z2846 117),(R u117 Z2846 117)⟩⟩,⟨⟨(R u65 Z424 65),(R Z4410 u124 124),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R u96 Z1210 96),(R Z5311 u124 124),(R u96 Z1210 96),(R u96 Z1210 96)⟩,⟨(R u121 (R u106 Z2117 106) 121),Z6170,(R u121 (R u106 Z2117 106) 121),(R u121 (R u106 Z2117 106) 121)⟩,⟨(R u57 (R u53 Z3122 53) 57),Z7072,(R u57 (R u53 Z3122 53) 57),(R u57 (R u53 Z3122 53) 57)⟩⟩,⟨⟨(R Z651 u109 109),(R Z4652 u114 114),(R Z651 u109 109),(R Z651 u109 109)⟩,⟨Z1469,(R Z5568 u120 120),Z1469,Z1469⟩,⟨(R u46 Z2362 46),Z6394,(R u46 Z2362 46),(R u46 Z2362 46)⟩,⟨Z3527,(R Z7263 u95 95),Z3527,Z3527⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3827,Z7474,(R u65 Z34 65)⟩,⟨(R Z916 u114 114),(R Z5026 u124 124),(R Z916 u114 114),(R Z916 u114 114)⟩,⟨Z1815,(R (R Z5811 u120 120) u124 124),Z1815,Z1815⟩,⟨(R u53 Z2729 53),Z6777,(R u53 Z2729 53),(R u53 Z2729 53)⟩⟩,⟨⟨(R Z280 u78 78),Z4154,(R Z280 u78 78),(R Z280 u78 78)⟩,⟨Z1110,(R Z5181 u114 114),Z1110,Z1110⟩,⟨Z2005,Z5982,Z2005,Z2005⟩,⟨(R u57 Z2927 57),Z6939,(R u57 Z2927 57),(R u57 Z2927 57)⟩⟩,⟨⟨(R Z514 u27 27),(R Z4499 u120 120),(R Z514 u27 27),(R Z514 u27 27)⟩,⟨(R u121 (R u91 Z1274 91) 121),Z5383,(R u121 (R u91 Z1274 91) 121),(R u121 (R u91 Z1274 91) 121)⟩,⟨(R (R u106 Z2188 106) u110 110),Z6238,(R (R u106 Z2188 106) u110 110),(R (R u106 Z2188 106) u110 110)⟩,⟨(R u128 Z3242 128),Z7118,(R u128 Z3242 128),(R u128 Z3242 128)⟩⟩,⟨⟨(R u46 (R u14 Z668 14) 46),(R (R Z4682 u114 114) u124 124),(R u46 (R u14 Z668 14) 46),(R u46 (R u14 Z668 14) 46)⟩,⟨(R u14 Z1508 14),(R Z5672 u109 109),(R u14 Z1508 14),(R u14 Z1508 14)⟩,⟨(R Z2450 u109 109),Z6486,(R Z2450 u109 109),(R Z2450 u109 109)⟩,⟨Z3585,(R Z7304 u47 47),Z3585,Z3585⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z117 65) 68),Z3866,(R Z7533 u95 95),(R u68 (R u65 Z117 65) 68)⟩,⟨(R u4 Z978 4),(R Z5048 u124 124),(R u4 Z978 4),(R u4 Z978 4)⟩,⟨(R u68 Z1853 68),(R (R Z5827 u109 109) u114 114),(R u68 Z1853 68),(R u68 Z1853 68)⟩,⟨(R u117 Z2749 117),(R Z6803 u47 47),(R u117 Z2749 117),(R u117 Z2749 117)⟩⟩,⟨⟨Z329,(R Z4222 u109 109),Z329,Z329⟩,⟨Z1128,Z5233,Z1128,Z1128⟩,⟨Z2027,Z6044,Z2027,Z2027⟩,⟨(R u121 Z2944 121),Z6986,(R u121 Z2944 121),(R u121 Z2944 121)⟩⟩,⟨⟨(R u4 Z555 4),Z4549,(R u4 Z555 4),(R u4 Z555 4)⟩,⟨Z1320,Z5401,Z1320,Z1320⟩,⟨Z2232,(R Z6284 u47 47),Z2232,Z2232⟩,⟨Z3341,Z7173,Z3341,Z3341⟩⟩,⟨⟨(R Z728 u47 47),(R Z4718 u120 120),(R Z728 u47 47),(R Z728 u47 47)⟩,⟨(R Z1551 u78 78),(R (R Z5694 u114 114) u120 120),(R Z1551 u78 78),(R Z1551 u78 78)⟩,⟨(R u128 Z2499 128),(R (R Z6590 u47 47) u95 95),(R u128 Z2499 128),(R u128 Z2499 128)⟩,⟨Z3635,(R Z7364 u95 95),Z3635,Z3635⟩⟩⟩,⟨⟨⟨(R u68 Z167 68),Z3911,Z7673,(R u68 Z167 68)⟩,⟨(R u68 Z1015 68),(R Z5084 u120 120),(R u68 Z1015 68),(R u68 Z1015 68)⟩,⟨(R u117 Z1903 117),(R Z5843 u120 120),(R u117 Z1903 117),(R u117 Z1903 117)⟩,⟨(R u117 Z2788 117),(R Z6875 u47 47),(R u117 Z2788 117),(R u117 Z2788 117)⟩⟩,⟨⟨(R u68 Z365 68),(R Z4290 u114 114),(R u68 Z365 68),(R u68 Z365 68)⟩,⟨Z1174,(R (R Z5286 u109 109) u114 114),Z1174,Z1174⟩,⟨Z2061,(R Z6090 u47 47),Z2061,Z2061⟩,⟨(R u57 Z3010 57),Z7047,(R u57 Z3010 57),(R u57 Z3010 57)⟩⟩,⟨⟨(R u68 Z592 68),(R Z4624 u109 109),(R u68 Z592 68),(R u68 Z592 68)⟩,⟨(R u91 Z1391 91),Z5540,(R u91 Z1391 91),(R u91 Z1391 91)⟩,⟨(R Z2266 u42 42),Z6322,(R Z2266 u42 42),(R Z2266 u42 42)⟩,⟨Z3418,Z7200,Z3418,Z3418⟩⟩,⟨⟨(R Z755 u95 95),Z4919,(R Z755 u95 95),(R Z755 u95 95)⟩,⟨(R u96 (R Z1653 u95 95) 96),(R (R Z5729 u109 109) u124 124),(R u96 (R Z1653 u95 95) 96),(R u96 (R Z1653 u95 95) 96)⟩,⟨Z2635,(R Z6678 u47 47),Z2635,Z2635⟩,⟨Z3716,Z7409,Z3716,Z3716⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3780,Z7451,(R u65 Z21 65)⟩,⟨(R u65 Z849 65),Z4977,(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1782,(R Z5794 u109 109),Z1782,Z1782⟩,⟨Z2683,Z6748,Z2683,Z2683⟩⟩,⟨⟨Z225,(R Z4106 u120 120),(R Z7782 u95 95),Z225⟩,⟨Z1077,Z5164,Z1077,Z1077⟩,⟨Z1973,(R (R Z5869 u120 120) u124 124),Z1973,Z1973⟩,⟨Z2878,Z6921,Z2878,Z2878⟩⟩,⟨⟨(R u65 Z431 65),Z4470,(R u65 Z431 65),(R u65 Z431 65)⟩,⟨(R u96 Z1222 96),Z5333,(R u96 Z1222 96),(R u96 Z1222 96)⟩,⟨(R u106 Z2164 106),Z6178,(R u106 Z2164 106),(R u106 Z2164 106)⟩,⟨(R u121 (R u117 Z3149 117) 121),Z7077,(R u121 (R u117 Z3149 117) 121),(R u121 (R u117 Z3149 117) 121)⟩⟩,⟨⟨(R u46 (R u14 Z656 14) 46),(R Z4660 u120 120),(R u46 (R u14 Z656 14) 46),(R u46 (R u14 Z656 14) 46)⟩,⟨Z1473,(R Z5572 u114 114),Z1473,Z1473⟩,⟨Z2432,Z6426,Z2432,Z2432⟩,⟨Z3534,Z7281,Z3534,Z3534⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z39 1) 4),Z3832,Z7481,(R u4 (R u1 Z39 1) 4)⟩,⟨(R Z941 u27 27),(R (R Z5032 u109 109) u120 120),(R Z941 u27 27),(R Z941 u27 27)⟩,⟨(R u4 Z1822 4),(R Z5815 u124 124),(R u4 Z1822 4),(R u4 Z1822 4)⟩,⟨(R u53 Z2736 53),Z6783,(R u53 Z2736 53),(R u53 Z2736 53)⟩⟩,⟨⟨Z301,Z4171,Z301,Z301⟩,⟨Z1116,(R Z5190 u124 124),Z1116,Z1116⟩,⟨Z2011,Z5998,Z2011,Z2011⟩,⟨(R u121 Z2931 121),Z6944,(R u121 Z2931 121),(R u121 Z2931 121)⟩⟩,⟨⟨Z523,Z4510,Z523,Z523⟩,⟨(R u121 Z1280 121),Z5389,(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨(R Z2210 u47 47),Z6250,(R Z2210 u47 47),(R Z2210 u47 47)⟩,⟨(R u128 (R u96 Z3294 96) 128),(R Z7128 u95 95),(R u128 (R u96 Z3294 96) 128),(R u128 (R u96 Z3294 96) 128)⟩⟩,⟨⟨(R u46 (R u14 Z672 14) 46),(R Z4690 u114 114),(R u46 (R u14 Z672 14) 46),(R u46 (R u14 Z672 14) 46)⟩,⟨Z1518,(R (R Z5681 u109 109) u114 114),Z1518,Z1518⟩,⟨(R u46 Z2465 46),(R Z6524 u47 47),(R u46 Z2465 46),(R u46 Z2465 46)⟩,⟨Z3591,Z7333,Z3591,Z3591⟩⟩⟩,⟨⟨⟨(R u4 Z146 4),Z3875,(R Z7575 u47 47),(R u4 Z146 4)⟩,⟨(R u4 Z986 4),(R Z5054 u124 124),(R u4 Z986 4),(R u4 Z986 4)⟩,⟨(R u68 Z1860 68),(R Z5831 u109 109),(R u68 Z1860 68),(R u68 Z1860 68)⟩,⟨Z2753,Z6823,Z2753,Z2753⟩⟩,⟨⟨Z334,Z4227,Z334,Z334⟩,⟨Z1132,Z5256,Z1132,Z1132⟩,⟨Z2032,Z6054,Z2032,Z2032⟩,⟨(R u57 Z2948 57),Z6999,(R u57 Z2948 57),(R u57 Z2948 57)⟩⟩,⟨⟨(R u4 Z563 4),Z4596,(R u4 Z563 4),(R u4 Z563 4)⟩,⟨Z1331,(R Z5414 u120 120),Z1331,Z1331⟩,⟨Z2237,Z6298,Z2237,Z2237⟩,⟨Z3355,(R Z7179 u95 95),Z3355,Z3355⟩⟩,⟨⟨Z733,(R Z4722 u124 124),Z733,Z733⟩,⟨Z1573,(R Z5698 u120 120),Z1573,Z1573⟩,⟨(R u57 (R u53 Z2518 53) 57),Z6606,(R u57 (R u53 Z2518 53) 57),(R u57 (R u53 Z2518 53) 57)⟩,⟨Z3642,Z7381,Z3642,Z3642⟩⟩⟩,⟨⟨⟨(R u68 Z171 68),(R Z3958 u120 120),Z7695,(R u68 Z171 68)⟩,⟨(R u53 Z1027 53),(R Z5107 u109 109),(R u53 Z1027 53),(R u53 Z1027 53)⟩,⟨(R Z1919 u109 109),(R Z5849 u120 120),(R Z1919 u109 109),(R Z1919 u109 109)⟩,⟨(R u53 Z2808 53),Z6891,(R u53 Z2808 53),(R u53 Z2808 53)⟩⟩,⟨⟨(R u68 Z372 68),Z4310,(R u68 Z372 68),(R u68 Z372 68)⟩,⟨(R Z1180 u95 95),(R Z5291 u109 109),(R Z1180 u95 95),(R Z1180 u95 95)⟩,⟨(R Z2077 u120 120),Z6106,(R Z2077 u120 120),(R Z2077 u120 120)⟩,⟨(R u121 Z3037 121),Z7056,(R u121 Z3037 121),(R u121 Z3037 121)⟩⟩,⟨⟨(R u14 Z603 14),(R Z4632 u109 109),(R u14 Z603 14),(R u14 Z603 14)⟩,⟨Z1409,(R Z5556 u124 124),Z1409,Z1409⟩,⟨(R u106 Z2272 106),Z6330,(R u106 Z2272 106),(R u106 Z2272 106)⟩,⟨Z3427,(R Z7229 u95 95),Z3427,Z3427⟩⟩,⟨⟨(R u14 Z759 14),Z4938,(R u14 Z759 14),(R u14 Z759 14)⟩,⟨(R u65 Z1692 65),Z5736,(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨Z2659,Z6713,Z2659,Z2659⟩,⟨Z3725,Z7423,Z3725,Z3725⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3787,(R Z7456 u95 95),(R u65 Z26 65)⟩,⟨Z885,Z4995,Z885,Z885⟩,⟨Z1797,(R Z5798 u120 120),Z1797,Z1797⟩,⟨(R (R Z2715 u114 114) u120 120),Z6764,(R (R Z2715 u114 114) u120 120),(R (R Z2715 u114 114) u120 120)⟩⟩,⟨⟨Z251,Z4114,(R Z7815 u47 47),Z251⟩,⟨Z1098,(R (R Z5169 u109 109) u124 124),Z1098,Z1098⟩,⟨Z1977,Z5958,Z1977,Z1977⟩,⟨(R u57 Z2914 57),Z6927,(R u57 Z2914 57),(R u57 Z2914 57)⟩⟩,⟨⟨(R Z464 u42 42),(R Z4484 u109 109),(R Z464 u42 42),(R Z464 u42 42)⟩,⟨(R u57 Z1244 57),(R Z5355 u109 109),(R u57 Z1244 57),(R u57 Z1244 57)⟩,⟨(R u106 Z2177 106),Z6206,(R u106 Z2177 106),(R u106 Z2177 106)⟩,⟨(R u128 Z3199 128),Z7084,(R u128 Z3199 128),(R u128 Z3199 128)⟩⟩,⟨⟨(R u14 Z660 14),Z4668,(R u14 Z660 14),(R u14 Z660 14)⟩,⟨(R Z1496 u95 95),(R Z5583 u120 120),(R Z1496 u95 95),(R Z1496 u95 95)⟩,⟨Z2436,Z6454,Z2436,Z2436⟩,⟨Z3547,Z7294,Z3547,Z3547⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z65 65) 68),Z3840,Z7506,(R u68 (R u65 Z65 65) 68)⟩,⟨(R u91 Z954 91),(R Z5036 u114 114),(R u91 Z954 91),(R u91 Z954 91)⟩,⟨(R u4 Z1831 4),(R (R Z5819 u109 109) u120 120),(R u4 Z1831 4),(R u4 Z1831 4)⟩,⟨(R u117 Z2740 117),Z6787,(R u117 Z2740 117),(R u117 Z2740 117)⟩⟩,⟨⟨Z306,Z4181,Z306,Z306⟩,⟨Z1120,(R Z5200 u109 109),Z1120,Z1120⟩,⟨Z2016,(R Z6018 u47 47),Z2016,Z2016⟩,⟨(R u121 Z2935 121),Z6964,(R u121 Z2935 121),(R u121 Z2935 121)⟩⟩,⟨⟨Z532,(R Z4532 u114 114),Z532,Z532⟩,⟨Z1300,(R (R Z5393 u109 109) u120 120),Z1300,Z1300⟩,⟨Z2216,Z6262,Z2216,Z2216⟩,⟨Z3317,Z7135,Z3317,Z3317⟩⟩,⟨⟨Z708,(R Z4698 u124 124),Z708,Z708⟩,⟨(R u96 Z1528 96),(R Z5686 u109 109),(R u96 Z1528 96),(R u96 Z1528 96)⟩,⟨Z2485,Z6546,Z2485,Z2485⟩,⟨Z3596,Z7343,Z3596,Z3596⟩⟩⟩,⟨⟨⟨(R u4 Z158 4),Z3880,(R (R Z7602 u47 47) u95 95),(R u4 Z158 4)⟩,⟨(R u68 Z999 68),Z5066,(R u68 Z999 68),(R u68 Z999 68)⟩,⟨Z1871,(R (R Z5835 u109 109) u124 124),Z1871,Z1871⟩,⟨(R u53 Z2757 53),(R Z6839 u95 95),(R u53 Z2757 53),(R u53 Z2757 53)⟩⟩,⟨⟨(R u4 Z341 4),(R Z4241 u124 124),(R u4 Z341 4),(R u4 Z341 4)⟩,⟨Z1143,Z5267,Z1143,Z1143⟩,⟨Z2040,(R Z6066 u95 95),Z2040,Z2040⟩,⟨(R u57 Z2955 57),(R Z7007 u95 95),(R u57 Z2955 57),(R u57 Z2955 57)⟩⟩,⟨⟨(R u68 Z577 68),(R Z4607 u120 120),(R u68 Z577 68),(R u68 Z577 68)⟩,⟨Z1338,Z5521,Z1338,Z1338⟩,⟨Z2241,Z6306,Z2241,Z2241⟩,⟨Z3375,Z7190,Z3375,Z3375⟩⟩,⟨⟨Z740,Z4730,Z740,Z740⟩,⟨(R u128 (R u96 Z1645 96) 128),(R Z5705 u124 124),(R u128 (R u96 Z1645 96) 128),(R u128 (R u96 Z1645 96) 128)⟩,⟨Z2576,Z6632,Z2576,Z2576⟩,⟨Z3651,(R Z7395 u47 47),Z3651,Z3651⟩⟩⟩,⟨⟨⟨Z175,Z4056,Z7721,Z175⟩,⟨(R u53 Z1043 53),Z5113,(R u53 Z1043 53),(R u53 Z1043 53)⟩,⟨Z1937,(R Z5855 u114 114),Z1937,Z1937⟩,⟨(R u53 Z2818 53),Z6901,(R u53 Z2818 53),(R u53 Z2818 53)⟩⟩,⟨⟨Z384,(R Z4390 u109 109),Z384,Z384⟩,⟨Z1189,Z5296,Z1189,Z1189⟩,⟨(R Z2081 u120 120),Z6122,(R Z2081 u120 120),(R Z2081 u120 120)⟩,⟨(R u121 (R u91 Z3041 91) 121),Z7061,(R u121 (R u91 Z3041 91) 121),(R u121 (R u91 Z3041 91) 121)⟩⟩,⟨⟨Z619,(R (R Z4638 u109 109) u124 124),Z619,Z619⟩,⟨(R (R Z1419 u27 27) u32 32),(R (R Z5560 u109 109) u114 114),(R (R Z1419 u27 27) u32 32),(R (R Z1419 u27 27) u32 32)⟩,⟨(R Z2293 u124 124),Z6342,(R Z2293 u124 124),(R Z2293 u124 124)⟩,⟨Z3465,Z7243,Z3465,Z3465⟩⟩,⟨⟨(R u14 Z773 14),Z4945,(R u14 Z773 14),(R u14 Z773 14)⟩,⟨Z1706,Z5745,Z1706,Z1706⟩,⟨Z2666,Z6732,Z2666,Z2666⟩,⟨Z3732,(R Z7431 u47 47),Z3732,Z3732⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p29305 ok29305)
