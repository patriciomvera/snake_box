import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H3_R1_H3_R1_H2_R1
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
private def s22867 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 8926314580) (lf 90117) (lf 90117)) (node (lf 125905692598437) (lf 1022424877082640398) (lf 125905692598437) (lf 125905692598437)) (node (lf 1663051) (lf 7231970434992514236436) (lf 1663051) (lf 1663051)) (lf 2056371)) (node (node (lf 1155211) (lf 86869874753566) (lf 1155211) (lf 1155211)) (node (lf 103915460059277) (lf 1022420481854636088) (lf 103915460059277) (lf 103915460059277)) (node (lf 14027432081) (lf 828750298675085344) (lf 14027432081) (lf 14027432081)) (lf 3244301)) (node (node (lf 1543675923) (lf 112162266251316) (lf 1543675923) (lf 1543675923)) (node (lf 134702859493557) (lf 6936696424625011425292) (lf 134702859493557) (lf 134702859493557)) (node (lf 52232641437727) (lf 7674692312553558081592) (lf 52232641437727) (lf 52232641437727)) (lf 3244369)) (node (node (lf 14698373259) (lf 14630469716) (lf 14698373259) (lf 14698373259)) (node (lf 69823216607263) (lf 7674566188674247294990) (lf 69823216607263) (lf 69823216607263)) (lf 1958059) (lf 1105948))) (node (node (node (lf 1597575) (lf 442396) (lf 1597575) (lf 1597575)) (node (lf 2751782949) (lf 124809334915092) (lf 2751782949) (lf 2751782949)) (node (lf 12249124497688531386436) (lf 7010483406417541988374) (lf 12249124497688531386436) (lf 12249124497688531386436)) (lf 16443539636)) (node (node (lf 112711552835723) (lf 963857190132301854) (lf 112711552835723) (lf 112711552835723)) (node (lf 26941189316623) (lf 1022425980218163268) (lf 26941189316623) (lf 26941189316623)) (node (lf 12544308436063486623812) (lf 936836689732173856) (lf 12544308436063486623812) (lf 12544308436063486623812)) (lf 3490077)) (node (node (lf 83418980840616371656237060) (lf 15301640246) (lf 83418980840616371656237060) (lf 83418980840616371656237060)) (node (lf 34638307581975) (lf 7010591487311040937996) (lf 34638307581975) (lf 34638307581975)) (node (lf 843875) (lf 855787289602146364) (lf 843875) (lf 843875)) (lf 3490139)) (node (node (lf 34636831121431) (lf 15301853284) (lf 34636831121431) (lf 34636831121431)) (node (lf 55531042054213) (lf 7305739393590442262542) (lf 55531042054213) (lf 55531042054213)) (lf 15906676941) (lf 11678031918))) (node (node (node (lf 122887) (lf 835612) (lf 122887) (lf 122887)) (node (lf 15637749925) (lf 1022420480244023328) (lf 15637749925) (lf 15637749925)) (node (lf 8707854109071898132676) (lf 990893083158052886) (lf 8707854109071898132676) (lf 8707854109071898132676)) (lf 1693418338862694456)) (node (node (lf 113810124972175) (lf 11543756844) (lf 113810124972175) (lf 113810124972175)) (node (lf 8781505959783715651726) (lf 124809066037336) (lf 8781505959783715651726) (lf 8781505959783715651726)) (node (lf 135804250415255) (lf 7231952430489609371686) (lf 135804250415255) (lf 135804250415255)) (lf 3244331)) (node (node (lf 7895918115861830975622) (lf 117660227125306) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 11585104751533025091626) (lf 8560172032700990390284) (lf 11585104751533025091626) (lf 11585104751533025091626)) (node (lf 8707908163813707907236) (lf 972885277960503364) (lf 8707908163813707907236) (lf 8707908163813707907236)) (lf 3359091)) (node (node (lf 10671546511) (lf 981897976920883278) (lf 10671546511) (lf 10671546511)) (node (lf 98530627489893313900199942) (lf 120955809284110) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (lf 16040730801) (lf 125353251864630))) (node (node (node (lf 1646727) (lf 1026940568519524380) (lf 1646727) (lf 1646727)) (node (lf 11745452195) (lf 1044959919126413348) (lf 11745452195) (lf 11745452195)) (node (lf 131405532684431) (lf 972859989193064470) (lf 131405532684431) (lf 131405532684431)) (lf 14093884496544902529118)) (node (node (lf 5435957261) (lf 113261375242286) (lf 5435957261) (lf 5435957261)) (node (lf 3959857203) (lf 5903624713299868942348) (lf 3959857203) (lf 3959857203)) (node (lf 12765696389844703002698) (lf 8560118009296671146032) (lf 12765696389844703002698) (lf 12765696389844703002698)) (lf 3350935)) (node (node (lf 10805780631) (lf 113263388508236) (lf 10805780631) (lf 10805780631)) (node (lf 68723570810909) (lf 666610816484802574) (lf 68723570810909) (lf 68723570810909)) (lf 893003) (lf 3416479)) (node (node (lf 2885984291) (lf 1022407284762116108) (lf 2885984291) (lf 2885984291)) (node (lf 5973286981) (lf 8560009907512451268628) (lf 5973286981) (lf 5973286981)) (lf 974931) (lf 14630469637)))) (node (node (node (node (lf 286727) (lf 86865042718748) (lf 286727) (lf 286727)) (node (lf 8412526037914533249156) (lf 1044959917650018318) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 13893214411) (lf 8560136008302017871892) (lf 13893214411) (lf 13893214411)) (lf 9224480056518695862450)) (node (node (lf 11476787339) (lf 10603888670) (lf 11476787339) (lf 11476787339)) (node (lf 130304812916909) (lf 1022435875017654328) (lf 130304812916909) (lf 130304812916909)) (node (lf 5839167571) (lf 7969840204539308245024) (lf 5839167571) (lf 5839167571)) (lf 3260687)) (node (node (lf 1220755) (lf 119858847760436) (lf 1220755) (lf 1220755)) (node (lf 6936804533563976614036) (lf 720652912501719052) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 1810649) (lf 7969849224932702535736) (lf 1810649) (lf 1810649)) (lf 3424597)) (node (node (lf 119859250970762) (lf 1032276) (lf 119859250970762) (lf 119859250970762)) (node (lf 105015844126878) (lf 8560009904213916385294) (lf 105015844126878) (lf 105015844126878)) (lf 1663147) (lf 10604306462))) (node (node (node (lf 1335443) (lf 8456159260) (lf 1335443) (lf 1335443)) (node (lf 3288670245) (lf 1022408384944848918) (lf 3288670245) (lf 3288670245)) (node (lf 12249124497688531337228) (lf 8560009908611962896406) (lf 12249124497688531337228) (lf 12249124497688531337228)) (lf 974935)) (node (node (lf 7527046280383705464964) (lf 98967589650476) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 34637770711055) (lf 124807723860036) (lf 34637770711055) (lf 34637770711055)) (node (lf 1761367) (lf 1044923081460269088) (lf 1761367) (lf 1761367)) (lf 3244321)) (node (node (lf 98966046916740) (lf 963882476215304246) (lf 98966046916740) (lf 98966046916740)) (node (lf 3825655849) (lf 990893082486964236) (lf 3825655849) (lf 3825655849)) (node (lf 1876069) (lf 936852082894962748) (lf 1876069) (lf 1876069)) (lf 3375461)) (node (node (lf 52231030448159) (lf 1026932871938080844) (lf 52231030448159) (lf 52231030448159)) (node (lf 97926681115941660810297348) (lf 7674692289463813898254) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (lf 8523735143) (lf 918833288956182580))) (node (node (node (lf 1171591) (lf 963882476215304220) (lf 1171591) (lf 1171591)) (node (lf 8560118009301034123428) (lf 1022431475360464928) (lf 8560118009301034123428) (lf 8560118009301034123428)) (node (lf 8707854107422429315212) (lf 7305757412386998288406) (lf 8707854107422429315212) (lf 8707854107422429315212)) (lf 1040507)) (node (node (lf 6420178585566483398790) (lf 837765192095285294) (lf 6420178585566483398790) (lf 6420178585566483398790)) (node (lf 11215841098488869093392) (lf 127558583386206) (lf 11215841098488869093392) (lf 11215841098488869093392)) (node (lf 972895731106496662) (lf 7674692302657953431590) (lf 972895731106496662) (lf 972895731106496662)) (lf 3260721)) (node (node (lf 1253401) (lf 12483264570) (lf 1253401) (lf 1253401)) (node (lf 12685107379) (lf 7969930265536739541004) (lf 12685107379) (lf 12685107379)) (node (lf 108203214782563847118798886) (lf 8560262136579375169606) (lf 108203214782563847118798886) (lf 108203214782563847118798886)) (lf 3506547)) (node (node (lf 855771900802154638) (lf 981902374833176662) (lf 855771900802154638) (lf 855771900802154638)) (node (lf 118211393167559) (lf 7010438369321756573716) (lf 118211393167559) (lf 118211393167559)) (lf 1941713) (lf 12483354682))) (node (node (node (lf 1646725) (lf 94568603549726) (lf 1646725) (lf 1646725)) (node (lf 1417261) (lf 1022425978204897318) (lf 1417261) (lf 1417261)) (node (lf 1071971074416656526) (lf 990883188224344096) (lf 1071971074416656526) (lf 1071971074416656526)) (lf 115457101795695841518534718)) (node (node (lf 9731956877) (lf 125356003328046) (lf 9731956877) (lf 9731956877)) (node (lf 12148170899) (lf 6936642381429482881036) (lf 12148170899) (lf 12148170899)) (node (lf 14832853203) (lf 7674692308155511570480) (lf 14832853203) (lf 14832853203)) (lf 3227973)) (node (node (lf 12416393365) (lf 125358016593996) (lf 12416393365) (lf 12416393365)) (node (lf 12685099180) (lf 6789077437138304417806) (lf 12685099180) (lf 12685099180)) (lf 909355) (lf 3359103)) (node (node (lf 8338730055520019054755) (lf 1022420478901846028) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 7047159881) (lf 7010510426915794632724) (lf 7047159881) (lf 7047159881)) (lf 111830139851395718072385586) (lf 1089638)))) (node (node (node (node (lf 286739) (lf 11543085084) (lf 286739) (lf 286739)) (node (lf 88858040197222780681601030) (lf 1022418280415428628) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 13893198019) (lf 882786897133862932) (lf 13893198019) (lf 13893198019)) (lf 958549)) (node (node (lf 1155085) (lf 10604036126) (lf 1155085) (lf 1155085)) (node (lf 8707709976289488486564) (lf 1022424880169648188) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 14430134467) (lf 7305766425083811184672) (lf 14430134467) (lf 14430134467)) (lf 3293461)) (node (node (lf 1466515) (lf 12482723894) (lf 1466515) (lf 1466515)) (node (lf 9002857884217955877012) (lf 990883186882166796) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 1810593) (lf 990899682509619256) (lf 1810593) (lf 1810593)) (lf 3178841)) (node (node (lf 33537319477269) (lf 14362312790) (lf 33537319477269) (lf 33537319477269)) (node (lf 13356277955) (lf 990883187016384526) (lf 13356277955) (lf 13356277955)) (lf 7315693645) (lf 1026907585519583262))) (node (node (node (lf 106501) (lf 1026922976333217820) (lf 106501) (lf 106501)) (node (lf 7046832169) (lf 1022435872735952918) (lf 7046832169) (lf 7046832169)) (node (lf 121509793849485) (lf 990883187553255446) (lf 121509793849485) (lf 121509793849485)) (lf 8523800631)) (node (node (lf 25840603766799) (lf 112161729380396) (lf 25840603766799) (lf 25840603766799)) (node (lf 131403519221903) (lf 124809335324742) (lf 131403519221903) (lf 131403519221903)) (node (lf 52232641372183) (lf 990893084097576996) (lf 52232641372183) (lf 52232641372183)) (lf 3195173)) (node (node (lf 84022336846697872777953286) (lf 1026933971449659446) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 12416614552) (lf 7969840193544191967244) (lf 12416614552) (lf 12416614552)) (node (lf 107598678076771388835266596) (lf 990899682912272446) (lf 107598678076771388835266596) (lf 107598678076771388835266596)) (lf 3359079)) (node (node (lf 52231030431759) (lf 963882478765523020) (lf 52231030431759) (lf 52231030431759)) (node (lf 918844288368394372) (lf 990896381156114446) (lf 918844288368394372) (lf 918844288368394372)) (lf 8523735087) (lf 102263507337270))) (node (node (node (lf 204817) (lf 981897974504865820) (lf 204817) (lf 204817)) (node (lf 3959791659) (lf 1044959918857977888) (lf 3959791659) (lf 3959791659)) (node (lf 44535523106831) (lf 846759199626461206) (lf 44535523106831) (lf 44535523106831)) (lf 2056379)) (node (node (lf 7600842271574514024582) (lf 981880382318624814) (lf 7600842271574514024582) (lf 7600842271574514024582)) (node (lf 11879702701) (lf 6493893502061884063756) (lf 11879702701) (lf 11879702701)) (node (lf 1777753) (lf 7674701309857208188966) (lf 1777753) (lf 1777753)) (lf 3424565)) (node (node (lf 5972893719) (lf 7896134307331279798330) (lf 5972893719) (lf 5972893719)) (node (lf 1548349) (lf 120955675066380) (lf 1548349) (lf 1548349)) (node (lf 57731273498665) (lf 120960238469200) (lf 57731273498665) (lf 57731273498665)) (lf 3408249)) (node (node (lf 10625473221738958618640) (lf 117656200904790) (lf 10625473221738958618640) (lf 10625473221738958618640)) (node (lf 963880284776317062) (lf 8559964871516177481748) (lf 963880284776317062) (lf 963880284776317062)) (lf 1908913) (lf 102263507550266))) (node (node (node (lf 1384601) (lf 783713202218582046) (lf 1384601) (lf 1384601)) (node (lf 90671650296583557193433100) (lf 1022418282294476848) (lf 90671650296583557193433100) (lf 90671650296583557193433100)) (node (lf 12396576851988690042896) (lf 7674638256163890004000) (lf 12396576851988690042896) (lf 12396576851988690042896)) (lf 3383707)) (node (node (lf 10805715085) (lf 7600977388355065577518) (lf 10805715085) (lf 10805715085)) (node (lf 33538930286629) (lf 990873291277369356) (lf 33538930286629) (lf 33538930286629)) (node (lf 14832845004) (lf 8560136023695180660784) (lf 14832845004) (lf 14832845004)) (lf 3211591)) (node (node (lf 14564139161) (lf 13825114190) (lf 14564139161) (lf 14564139161)) (node (lf 34638576148511) (lf 990874390923231246) (lf 34638576148511) (lf 34638576148511)) (lf 109412288176133264657432618) (lf 3473791)) (node (node (lf 88255274378863047984037892) (lf 1022431474018287628) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 15638012103) (lf 792714904586289172) (lf 15638012103) (lf 15638012103)) (lf 2007251) (lf 1032197)))) (node (node (node (node (lf 1204357) (lf 95664357097500) (lf 1204357) (lf 1204357)) (node (lf 92370185240710) (lf 1022424877485293588) (lf 92370185240710) (lf 92370185240710)) (node (lf 14698504331) (lf 120956211937300) (lf 14698504331) (lf 14698504331)) (lf 8389566517)) (node (node (lf 80999653353768227677749252) (lf 927828393113272350) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 8707709976289488437388) (lf 1022424880303865918) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 48933972369477) (lf 7674737335355692335136) (lf 48933972369477) (lf 48933972369477)) (lf 3227927)) (node (node (lf 46732801187861) (lf 13825065014) (lf 46732801187861) (lf 46732801187861)) (node (lf 34638441930791) (lf 7674638245168773726220) (lf 34638441930791) (lf 34638441930791)) (node (lf 1712289) (lf 120958627856440) (lf 1712289) (lf 1712289)) (lf 3359067)) (node (node (lf 1279055281669775372) (lf 14630748250) (lf 1279055281669775372) (lf 1279055281669775372)) (node (lf 14161600707) (lf 990888684574605326) (lf 14161600707) (lf 14161600707)) (lf 7315497005) (lf 11543814188))) (node (node (node (lf 1155205) (lf 688156) (lf 1155205) (lf 1155205)) (node (lf 12416524455) (lf 1022407286104293408) (lf 12416524455) (lf 12416524455)) (node (lf 121510062301325) (lf 990888685111476246) (lf 121510062301325) (lf 121510062301325)) (lf 2023638)) (node (node (lf 81605370651179753903570950) (lf 119858310889516) (lf 81605370651179753903570950) (lf 81605370651179753903570950)) (node (lf 131403384938639) (lf 124809335406672) (lf 131403384938639) (lf 131403384938639)) (node (lf 119311441748167) (lf 990888686185218086) (lf 119311441748167) (lf 119311441748167)) (lf 3211559)) (node (node (lf 118207768879251) (lf 125352782102582) (lf 118207768879251) (lf 118207768879251)) (node (lf 1531963) (lf 7674701295563557027852) (lf 1531963) (lf 1531963)) (node (lf 128108474179749) (lf 120959030509630) (lf 128108474179749) (lf 128108474179749)) (lf 3359083)) (node (node (lf 12819112095) (lf 963883576800755790) (lf 12819112095) (lf 12819112095)) (node (lf 1026932878649892996) (lf 8560181040999756775438) (lf 1026932878649892996) (lf 1026932878649892996)) (lf 16040714415) (lf 113258623778870))) (node (node (node (lf 79791760605869320014184452) (lf 981902372551442460) (lf 79791760605869320014184452) (lf 79791760605869320014184452)) (node (lf 11745468587) (lf 1022424878559035428) (lf 11745468587) (lf 11745468587)) (node (lf 114912858300559) (lf 891795195900248086) (lf 114912858300559) (lf 114912858300559)) (lf 1711436586065690684)) (node (node (lf 3288473615) (lf 837765193840148526) (lf 3288473615) (lf 3288473615)) (node (lf 11879686289) (lf 7305550241306580729868) (lf 11879686289) (lf 11879686289)) (node (lf 12691760790363645214744) (lf 7010591507102250238000) (lf 12691760790363645214744) (lf 12691760790363645214744)) (lf 3391803)) (node (node (lf 3825475609) (lf 963872583295090746) (lf 3825475609) (lf 3825475609)) (node (lf 68723570860077) (lf 6789068429939049660430) (lf 68723570860077) (lf 68723570860077)) (lf 15638241449) (lf 3187075)) (node (node (lf 10805829785) (lf 1022395190134030348) (lf 10805829785) (lf 10805829785)) (node (lf 5436416071) (lf 7010483405318030360596) (lf 5436416071) (lf 5436416071)) (lf 974965) (lf 688133))) (node (node (node (lf 1138699) (lf 10603642910) (lf 1138699) (lf 1138699)) (node (lf 90673421238059478307602444) (lf 1022431476434206768) (lf 90673421238059478307602444) (lf 90673421238059478307602444)) (node (lf 14027448525) (lf 7010591498306157215776) (lf 14027448525) (lf 14027448525)) (lf 3260681)) (node (node (lf 14027071633) (lf 95665833951278) (lf 14027071633) (lf 14027071633)) (node (lf 93091568025198314593337380) (lf 675616916227932172) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 69825364451407) (lf 8560226095687728234544) (lf 69825364451407) (lf 69825364451407)) (lf 3457357)) (node (node (lf 12550660235) (lf 13825261646) (lf 12550660235) (lf 12550660235)) (node (lf 69823216705567) (lf 6789122473134578204686) (lf 69823216705567) (lf 69823216705567)) (lf 1941675) (lf 98959536390151)) (node (node (lf 99517413499043) (lf 1044959917515800588) (lf 99517413499043) (lf 99517413499043)) (node (lf 14564335817) (lf 7969822183543728963604) (lf 14564335817) (lf 14564335817)) (lf 2023635) (lf 1026932871938015239))))) (node (node (node (node (node (lf 155653) (lf 1026938371845161046) (lf 155653) (lf 155653)) (node (lf 125906229502117) (lf 1022431474152505358) (lf 125906229502117) (lf 125906229502117)) (node (lf 5302231115) (lf 7969840197942238478356) (lf 5302231115) (lf 5302231115)) (lf 1859795)) (node (node (lf 11476770955) (lf 102265185058846) (lf 11476770955) (lf 11476770955)) (node (lf 103915728511141) (lf 882806688678707256) (lf 103915728511141) (lf 103915728511141)) (node (lf 1712329) (lf 7010609512704666730528) (lf 1712329) (lf 1712329)) (lf 3260685)) (node (node (lf 3422724115) (lf 113261777895476) (lf 3422724115) (lf 3422724115)) (node (lf 101716973625493) (lf 7010483400919983849484) (lf 101716973625493) (lf 101716973625493)) (node (lf 69825364418591) (lf 7969840217733447778360) (lf 69825364418591) (lf 69825364418591)) (lf 3260753)) (node (node (lf 102265185779850) (lf 15301640276) (lf 102265185779850) (lf 102265185779850)) (node (lf 105015911243935) (lf 7969714093854136991758) (lf 105015911243935) (lf 105015911243935)) (lf 1859787) (lf 6845333511))) (node (node (node (lf 1204363) (lf 112155286749212) (lf 1204363) (lf 1204363)) (node (lf 3288670247) (lf 124804502634516) (lf 3288670247) (lf 3288670247)) (node (lf 12248998395249496195084) (lf 7969714098252183502870) (lf 12248998395249496195084) (lf 12248998395249496195084)) (lf 2023543)) (node (node (lf 112711552868493) (lf 981871588507598878) (lf 112711552868493) (lf 112711552868493)) (node (lf 34637904994319) (lf 1022431477776384068) (lf 34637904994319) (lf 34637904994319)) (node (lf 12544308436063486623764) (lf 8560226086891635212320) (lf 12544308436063486623764) (lf 12544308436063486623764)) (lf 3490079)) (node (node (lf 99516071190675) (lf 835638) (lf 99516071190675) (lf 99516071190675)) (node (lf 1515577) (lf 7231952416195958210572) (lf 1515577) (lf 1515577)) (node (lf 1876195) (lf 990899682778054716) (lf 1876195) (lf 1876195)) (lf 3539291)) (node (node (lf 52229017165847) (lf 1015910) (lf 52229017165847) (lf 52229017165847)) (node (lf 55531042086981) (lf 990893082621181966) (lf 55531042086981) (lf 55531042086981)) (lf 15906676909) (lf 95664357097479))) (node (node (node (lf 188423) (lf 1015836) (lf 188423) (lf 188423)) (node (lf 12416589993) (lf 1022421579755667488) (lf 12416589993) (lf 12416589993)) (node (lf 8117504253868195217548) (lf 828744801116946454) (lf 8117504253868195217548) (lf 8117504253868195217548)) (lf 1693418338057388088)) (node (node (lf 113811198713999) (lf 963864886579478572) (lf 113811198713999) (lf 113811198713999)) (node (lf 8781505959783715618958) (lf 1044959922616074328) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 118211661586583) (lf 7674674288259443916838) (lf 118211661586583) (lf 118211661586583)) (lf 3457325)) (node (node (lf 963853893275631750) (lf 119859250413626) (lf 963853893275631750) (lf 963853893275631750)) (node (lf 11585104750433446281258) (lf 7674737324360576057356) (lf 11585104750433446281258) (lf 11585104750433446281258)) (node (lf 9003074083391570215076) (lf 8560262135479863541828) (lf 9003074083391570215076) (lf 9003074083391570215076)) (lf 3391859)) (node (node (lf 12819095703) (lf 1026938369496236116) (lf 12819095703) (lf 12819095703)) (node (lf 98531217785703672605851654) (lf 1044913185855619086) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (lf 1941737) (lf 8926314550))) (node (node (node (lf 1187973) (lf 119855223881756) (lf 1187973) (lf 1187973)) (node (lf 12550791339) (lf 1022413883576811558) (lf 12550791339) (lf 12550791339)) (node (lf 1071971074416656582) (lf 120956346155030) (lf 1071971074416656582) (lf 1071971074416656582)) (lf 14093884496544902529086)) (node (node (lf 3288604689) (lf 11677630510) (lf 3288604689) (lf 3288604689)) (node (lf 3959873587) (lf 6051198665889813790732) (lf 3959873587) (lf 3959873587)) (node (lf 1558312547588464722) (lf 7010609521500759752752) (lf 1558312547588464722) (lf 1558312547588464722)) (lf 3547567)) (node (node (lf 12416393367) (lf 13690896460) (lf 12416393367) (lf 12416393367)) (node (lf 68723570745373) (lf 5903633721598635327502) (lf 68723570745373) (lf 68723570745373)) (lf 892971) (lf 3441021)) (node (node (lf 11208532131) (lf 1022408384273760268) (lf 11208532131) (lf 11208532131)) (node (lf 7047028805) (lf 7231862348601457147924) (lf 7047028805) (lf 7047028805)) (lf 974899) (lf 14630469639)))) (node (node (node (node (lf 155659) (lf 10603446300) (lf 155659) (lf 155659)) (node (lf 8412526040113556504708) (lf 1022405086275698708) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 13758980291) (lf 7674701299961603538964) (lf 13758980291) (lf 13758980291)) (lf 2007157)) (node (node (lf 13624270987) (lf 117658348077086) (lf 13624270987) (lf 13624270987)) (node (lf 103915460010125) (lf 124809335210040) (lf 103915460010125) (lf 103915460010125)) (node (lf 6107603027) (lf 990895282852429856) (lf 6107603027) (lf 6107603027)) (lf 3178773)) (node (node (lf 1237139) (lf 12080431156) (lf 1237139) (lf 1237139)) (node (lf 9002857885867424759972) (lf 8560009903114404757516) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 14832836769) (lf 990896383974686776) (lf 14832836769) (lf 14832836769)) (lf 3490133)) (node (node (lf 119859250872458) (lf 119861129461846) (lf 119859250872458) (lf 119859250872458)) (node (lf 12819218590) (lf 6494001589552452780046) (lf 12819218590) (lf 12819218590)) (lf 9224444023323630321834) (lf 918821194462494750))) (node (node (node (lf 1597587) (lf 12482723868) (lf 1597587) (lf 1597587)) (node (lf 3825541157) (lf 1022424877619511318) (lf 3825541157) (lf 3825541157)) (node (lf 114912724082885) (lf 738672808569372694) (lf 114912724082885) (lf 114912724082885)) (lf 974903)) (node (node (lf 918828891447050372) (lf 11543167020) (lf 918828891447050372) (lf 918828891447050372)) (node (lf 97318524510351) (lf 1044959921273897028) (lf 97318524510351) (lf 97318524510351)) (node (lf 52232775721031) (lf 6789149506826970382372) (lf 52232775721031) (lf 52232775721031)) (lf 3277089)) (node (node (lf 98966248267908) (lf 112158508154934) (lf 98966248267908) (lf 98966248267908)) (node (lf 11511025036863824265240) (lf 828739303558807564) (lf 11511025036863824265240) (lf 11511025036863824265240)) (node (lf 57731139018789) (lf 990910677894496316) (lf 57731139018789) (lf 57731139018789)) (lf 3424613)) (node (node (lf 34636696838159) (lf 112157031825484) (lf 34636696838159) (lf 34636696838159)) (node (lf 97926681115943860034904068) (lf 7969840194643703595022) (lf 97926681115943860034904068) (lf 97926681115943860034904068)) (lf 7449927759) (lf 927840488210939956))) (node (node (node (lf 1237127) (lf 1026932871938015260) (lf 1237127) (lf 1237127)) (node (lf 1400875) (lf 1022435873407041568) (lf 1400875) (lf 1400875)) (node (lf 8707854109071898083468) (lf 7674692293861860409366) (lf 8707854109071898083468) (lf 8707854109071898083468)) (lf 1007707)) (node (node (lf 7600770206283894702214) (lf 11677384750) (lf 7600770206283894702214) (lf 7600770206283894702214)) (node (lf 11215841098488869093392) (lf 5460875833932270125068) (lf 11215841098488869093392) (lf 11215841098488869093392)) (node (lf 1108004270019068054) (lf 7969840207837843128358) (lf 1108004270019068054) (lf 1108004270019068054)) (lf 3309873)) (node (node (lf 1677910037) (lf 12483280954) (lf 1677910037) (lf 1677910037)) (node (lf 12685107371) (lf 936825694615896076) (lf 12685107371) (lf 12685107371)) (node (lf 108203214782563297027211302) (lf 120959567380550) (lf 108203214782563297027211302) (lf 108203214782563297027211302)) (lf 3539315)) (node (node (lf 1318945) (lf 981902374967394390) (lf 1318945) (lf 1318945)) (node (lf 118211393151171) (lf 7969669061156398088212) (lf 118211393151171) (lf 118211393151171)) (lf 1941681) (lf 918836587491065914))) (node (node (node (lf 1253521) (lf 6641611579735509680158) (lf 1253521) (lf 1253521)) (node (lf 24741897609229) (lf 1022431475763118118) (lf 24741897609229) (lf 24741897609229)) (node (lf 1071971074416623758) (lf 747685505382268960) (lf 1071971074416623758) (lf 1071971074416623758)) (lf 3227907)) (node (node (lf 10805715087) (lf 11677777966) (lf 10805715087) (lf 10805715087)) (node (lf 12550824099) (lf 7010429357724455305228) (lf 12550824099) (lf 12550824099)) (node (lf 14832853195) (lf 7969840213335401267248) (lf 14832853195) (lf 14832853195)) (lf 3260741)) (node (node (lf 14563877013) (lf 13691043916) (lf 14563877013) (lf 14563877013)) (node (lf 12685050028) (lf 6936651389728249266190) (lf 12685050028) (lf 12685050028)) (lf 811083) (lf 3383707)) (node (node (lf 1351717) (lf 1022421578413490188) (lf 1351717) (lf 1351717)) (node (lf 13490512069) (lf 990883187419037716) (lf 13490512069) (lf 13490512069)) (lf 2023669) (lf 835591)))) (node (node (node (node (lf 548899) (lf 918828887084204060) (lf 548899) (lf 548899)) (node (lf 88859811084653856798556166) (lf 846758100450377748) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 14698537163) (lf 891794096388620308) (lf 14698537163) (lf 14698537163)) (lf 958517)) (node (node (lf 24740957921293) (lf 10604216350) (lf 24740957921293) (lf 24740957921293)) (node (lf 8707655931444491223180) (lf 1022431477239513148) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 14430134419) (lf 7674701306558673305632) (lf 14430134419) (lf 14430134419)) (lf 3326229)) (node (node (lf 1728659) (lf 102260219002934) (lf 1728659) (lf 1728659)) (node (lf 9002857885867424645268) (lf 6789194529629104635916) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 1777873) (lf 990906279579484216) (lf 1777873) (lf 1777873)) (lf 3227993)) (node (node (lf 33537319477261) (lf 14362329174) (lf 33537319477261) (lf 33537319477261)) (node (lf 13624713411) (lf 747675609777618958) (lf 13624713411) (lf 13624713411)) (lf 7315693613) (lf 86870479126558))) (node (node (node (lf 172037) (lf 102262903357468) (lf 172037) (lf 172037)) (node (lf 7046897705) (lf 124809334931478) (lf 7046897705) (lf 7046897705)) (node (lf 121510062301381) (lf 747680007824130070) (lf 121510062301381) (lf 121510062301381)) (lf 7986798679)) (node (node (lf 43432789811215) (lf 113261241024556) (lf 43432789811215) (lf 43432789811215)) (node (lf 96218744414351) (lf 124807858077766) (lf 96218744414351) (lf 96218744414351)) (node (lf 103367511432038939215151174) (lf 828752497698340900) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (lf 3227941)) (node (node (lf 84023517438318590189256710) (lf 117653516222518) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (node (lf 101716906541208) (lf 990895281510252556) (lf 101716906541208) (lf 101716906541208)) (node (lf 130307766132933) (lf 990900782423916606) (lf 130307766132933) (lf 130307766132933)) (lf 3408231)) (node (node (lf 10551960982613844549646) (lf 112158508367948) (lf 10551960982613844549646) (lf 10551960982613844549646)) (node (lf 8412634141899923931268) (lf 855762000834707470) (lf 8412634141899923931268) (lf 8412634141899923931268)) (lf 7449731119) (lf 1089590))) (node (node (node (lf 335889) (lf 113258154016796) (lf 335889) (lf 335889)) (node (lf 3020251147) (lf 1022408385884373028) (lf 3020251147) (lf 3020251147)) (node (lf 52232238784527) (lf 990896381692985366) (lf 52232238784527) (lf 52232238784527)) (lf 1711436586065756268)) (node (node (lf 1187857) (lf 95665833558062) (lf 1187857) (lf 1187857)) (node (lf 11879702697) (lf 6789041407241773760524) (lf 11879702697) (lf 11879702697)) (node (lf 5973401685) (lf 990896382766727206) (lf 5973401685) (lf 5973401685)) (lf 3227961)) (node (node (lf 2214797333) (lf 927843786141843514) (lf 2214797333) (lf 2214797333)) (node (lf 33539064504349) (lf 1044956069225103372) (lf 33539064504349) (lf 33539064504349)) (node (lf 7047258185) (lf 120960775340120) (lf 7047258185) (lf 7047258185)) (lf 3424633)) (node (node (lf 10625473221738958618640) (lf 1026940568653824090) (lf 10625473221738958618640) (lf 10625473221738958618640)) (node (lf 963883583311200390) (lf 6493974571253223391252) (lf 963883583311200390) (lf 963883583311200390)) (lf 15638077617) (lf 981886982274367546))) (node (node (node (lf 1646745) (lf 783713203426541598) (lf 1646745) (lf 1646745)) (node (lf 90673421238059478307651620) (lf 1022420481317765168) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (node (lf 12396576851988690042896) (lf 990888685782564896) (lf 12396576851988690042896) (lf 12396576851988690042896)) (lf 3178761)) (node (node (lf 11879456909) (lf 918829988340924462) (lf 11879456909) (lf 11879456909)) (node (lf 33538930286613) (lf 666609716973174796) (lf 33538930286613) (lf 33538930286613)) (node (lf 52232909938767) (lf 990896383437815856) (lf 52232909938767) (lf 52232909938767)) (lf 3227975)) (node (node (lf 7969822190145161576596) (lf 117661569302606) (lf 7969822190145161576596) (lf 7969822190145161576596)) (node (lf 69823216705591) (lf 675618015739559950) (lf 69823216705591) (lf 69823216705591)) (lf 1958125) (lf 3506559)) (node (node (lf 88255274414891845003001860) (lf 1022435872064864268) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 14027399365) (lf 6936804515414115024916) (lf 14027399365) (lf 14027399365)) (lf 2007219) (lf 1089662)))) (node (node (node (node (lf 1335429) (lf 12080021532) (lf 1335429) (lf 1335429)) (node (lf 95668787273862) (lf 1022425976996937748) (lf 95668787273862) (lf 95668787273862)) (node (lf 8043708269824413548682) (lf 6493974572352735019030) (lf 8043708269824413548682) (lf 8043708269824413548682)) (lf 7852564565)) (node (node (lf 81000833945388945089052676) (lf 86869740781598) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 1433647) (lf 1022431477373730878) (lf 1433647) (lf 1433647)) (node (lf 48933972369429) (lf 7969885240535582031904) (lf 48933972369429) (lf 48933972369429)) (lf 3277079)) (node (node (lf 83417800140907063963435012) (lf 688182) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 34638441930775) (lf 990888684440387596) (lf 34638441930775) (lf 34638441930775)) (node (lf 120960776274080) (lf 7231979464182001549372) (lf 120960776274080) (lf 120960776274080)) (lf 3391835)) (node (node (lf 1279055281468375052) (lf 14630764634) (lf 1279055281468375052) (lf 1279055281468375052)) (node (lf 8338874188302428700867) (lf 792711606051405838) (lf 8338874188302428700867) (lf 8338874188302428700867)) (lf 1941733) (lf 918828887084204039))) (node (node (node (lf 1220741) (lf 14362001436) (lf 1220741) (lf 1220741)) (node (lf 15637749927) (lf 1022408385615937568) (lf 15637749927) (lf 15637749927)) (node (lf 130306155323533) (lf 792716004097916950) (lf 130306155323533) (lf 130306155323533)) (lf 7047159865)) (node (node (lf 81605370723237347941498886) (lf 125355869110316) (lf 81605370723237347941498886) (lf 81605370723237347941498886)) (node (lf 7010555477762724118670) (lf 124808529166416) (lf 7010555477762724118670) (lf 7010555477762724118670)) (node (lf 119311441748119) (lf 8560081975002093977638) (lf 119311441748119) (lf 119311441748119)) (lf 3227943)) (node (node (lf 118208171548823) (lf 112162668904506) (lf 118208171548823) (lf 118208171548823)) (node (lf 34638710399027) (lf 990896381021896716) (lf 34638710399027) (lf 34638710399027)) (node (lf 134705543946405) (lf 1044956072580546622) (lf 134705543946405) (lf 134705543946405)) (lf 3457387)) (node (node (lf 88521357582479) (lf 963883578277150798) (lf 88521357582479) (lf 88521357582479)) (node (lf 1630279) (lf 990906276760911886) (lf 1630279) (lf 1630279)) (lf 1958121) (lf 113258757996598))) (node (node (node (lf 1187975) (lf 1026938369496236060) (lf 1187975) (lf 1187975)) (node (lf 11611234467) (lf 1022431475628900388) (lf 11611234467) (lf 11611234467)) (node (lf 131405666967751) (lf 990906277297782806) (lf 131405666967751) (lf 131405666967751)) (lf 14020088513050675347516)) (node (node (lf 5435957263) (lf 837765195048108078) (lf 5435957263) (lf 5435957263)) (node (lf 797232803100295312) (lf 7969633027961332547596) (lf 797232803100295312) (lf 797232803100295312)) (node (lf 14564384969) (lf 7674674293757002055728) (lf 14564384969) (lf 14564384969)) (lf 3440955)) (node (node (lf 5972959257) (lf 8412697184591615311930) (lf 5972959257) (lf 5972959257)) (node (lf 68723570860061) (lf 7010429358823966933006) (lf 68723570860061) (lf 68723570860061)) (lf 128108407095464) (lf 3219847)) (node (node (lf 10805829777) (lf 1022398488668962828) (lf 10805829777) (lf 10805829777)) (node (lf 5973286983) (lf 7969714097152671875092) (lf 5973286983) (lf 5973286983)) (lf 958547) (lf 1089620))) (node (node (node (lf 1006739467) (lf 918821190502891550) (lf 1006739467) (lf 1006739467)) (node (lf 103915728511147) (lf 124809335144496) (lf 103915728511147) (lf 103915728511147)) (node (lf 14027448525) (lf 7674674284960909033504) (lf 14027448525) (lf 14027448525)) (lf 3293449)) (node (node (lf 14027202705) (lf 837768490630168628) (lf 14027202705) (lf 14027202705)) (node (lf 93091568025198314593337364) (lf 8559964867118130970636) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 52232909873183) (lf 120958090985520) (lf 52232909873183) (lf 52232909873183)) (lf 3490125)) (node (node (lf 14698143883) (lf 13825441870) (lf 14698143883) (lf 14698143883)) (node (lf 34638307647519) (lf 6936696425724523053070) (lf 34638307647519) (lf 34638307647519)) (lf 1958115) (lf 98965106622492)) (node (node (lf 125905692565667) (lf 1022398488803180558) (lf 125905692565667) (lf 125905692565667)) (node (lf 15638077641) (lf 990893083023835156) (lf 15638077641) (lf 15638077641)) (lf 2023603) (lf 113258758045774))))) (node (node (node (node (node (lf 90119) (lf 117656804704342) (lf 90119) (lf 90119)) (node (lf 6641602578041397330052) (lf 124809334865934) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 6107537483) (lf 990895282047123476) (lf 6107537483) (lf 6107537483)) (lf 1859763)) (node (node (lf 13624254603) (lf 112160789856286) (lf 13624254603) (lf 13624254603)) (node (lf 97318390243469) (lf 1022424879901212728) (lf 97318390243469) (lf 97318390243469)) (node (lf 1712273) (lf 7231970441589584003104) (lf 1712273) (lf 1712273)) (lf 3162383)) (node (node (lf 5570207763) (lf 12080283700) (lf 5570207763) (lf 5570207763)) (node (lf 134702591025317) (lf 7674566187574735667212) (lf 134702591025317) (lf 134702591025317)) (node (lf 69825364353055) (lf 990895284463042616) (lf 69825364353055) (lf 69825364353055)) (lf 3342673)) (node (node (lf 119857371824266) (lf 835668) (lf 119857371824266) (lf 119857371824266)) (node (lf 12819316910) (lf 990879888481452046) (lf 12819316910) (lf 12819316910)) (lf 1859755) (lf 86870478733342))) (node (node (node (lf 1335435) (lf 113254932594716) (lf 1335435) (lf 1335435)) (node (lf 3825541159) (lf 1044959918052671508) (lf 3825541159) (lf 3825541159)) (node (lf 12249124497688531386380) (lf 990879889018322966) (lf 12249124497688531386380) (lf 12249124497688531386380)) (lf 1040503)) (node (node (lf 774698310208405636) (lf 981871588641816606) (lf 774698310208405636) (lf 774698310208405636)) (node (lf 34637770743847) (lf 1022435875822960708) (lf 34637770743847) (lf 34637770743847)) (node (lf 12544308434414017740820) (lf 972865486751203360) (lf 12544308434414017740820) (lf 12544308434414017740820)) (lf 3178785)) (node (node (lf 810731505810817156) (lf 1015862) (lf 810731505810817156) (lf 810731505810817156)) (node (lf 31339772813353) (lf 7674674273965792755724) (lf 31339772813353) (lf 31339772813353)) (node (lf 1859779) (lf 882808887366418492) (lf 1859779) (lf 1859779)) (lf 3318163)) (node (node (lf 34636831121423) (lf 1032294) (lf 34636831121423) (lf 34636831121423)) (node (lf 97926090784102505085681668) (lf 828740403070435342) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (lf 15906480301) (lf 98964972421172))) (node (node (node (lf 319495) (lf 1032220) (lf 319495) (lf 319495)) (node (lf 15637815465) (lf 1022424878290599968) (lf 15637815465) (lf 15637815465)) (node (lf 8707800064226900869260) (lf 7010609507207108591638) (lf 8707800064226900869260) (lf 8707800064226900869260)) (lf 1693417238545760312)) (node (node (lf 113811198697611) (lf 810743594062610478) (lf 113811198697611) (lf 113811198697611)) (node (lf 8781505959233624260750) (lf 15235514462) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 135804116066455) (lf 990893084231794726) (lf 135804116066455) (lf 135804116066455)) (lf 3211569)) (node (node (lf 963857191877664902) (lf 125356808634426) (lf 963857191877664902) (lf 963857191877664902)) (node (lf 11585104751532957909034) (lf 7969885229540465754124) (lf 11585104751532957909034) (lf 11585104751532957909034)) (node (lf 57731273252903) (lf 120959433162820) (lf 57731273252903) (lf 57731273252903)) (lf 3424627)) (node (node (lf 12819095695) (lf 117654589980756) (lf 12819095695) (lf 12819095695)) (node (lf 98531217821732469624815622) (lf 5903633724897170210836) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (lf 15906709713) (lf 8926511158))) (node (node (node (lf 1253509) (lf 125351171489820) (lf 1253509) (lf 1253509)) (node (lf 12550758563) (lf 1022418281623388198) (lf 12550758563) (lf 12550758563)) (node (lf 936862535504150670) (lf 1044917583902130198) (lf 936862535504150670) (lf 936862535504150670)) (lf 14093884496544902398014)) (node (node (lf 5436088337) (lf 117659421818926) (lf 5436088337) (lf 5436088337)) (node (lf 12550840499) (lf 6493920523659648335884) (lf 12550840499) (lf 12550840499)) (node (lf 1558312547588464714) (lf 7231970450385677025328) (lf 1558312547588464714) (lf 1558312547588464714)) (lf 3178821)) (node (node (lf 14563877015) (lf 117661435084876) (lf 14563877015) (lf 14563877015)) (node (lf 103916399665325) (lf 6124994650483552600078) (lf 103916399665325) (lf 103916399665325)) (lf 909411) (lf 3473789)) (node (node (lf 11476967587) (lf 1022413881831981068) (lf 11476967587) (lf 11476967587)) (node (lf 5973352521) (lf 990882087907393556) (lf 5973352521) (lf 5973352521)) (lf 811059) (lf 15301910628)))) (node (node (node (node (lf 286731) (lf 86869740339228) (lf 286731) (lf 286731)) (node (lf 1368103) (lf 1022407285298987028) (lf 1368103) (lf 1368103)) (node (lf 14698520779) (lf 990896381558767636) (lf 14698520779) (lf 14698520779)) (lf 1024117)) (node (node (lf 1400971) (lf 119857371365406) (lf 1400971) (lf 1400971)) (node (lf 130303739076749) (lf 101161714303032) (lf 130303739076749) (lf 130303739076749)) (node (lf 6107619411) (lf 846764697184600096) (lf 6107619411) (lf 6107619411)) (lf 3195157)) (node (node (lf 12013723795) (lf 12080611380) (lf 12013723795) (lf 12013723795)) (node (lf 9002857885867424759956) (lf 990882087370522636) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 1810641) (lf 855785090578890808) (lf 1810641) (lf 1810641)) (lf 3359063)) (node (node (lf 981886983952547978) (lf 125358687682646) (lf 981886983952547978) (lf 981886983952547978)) (node (lf 1597507) (lf 6789149494732342476814) (lf 1597507) (lf 1597507)) (lf 1941613) (lf 927828393717252126))) (node (node (node (lf 1597603) (lf 918836583665713180) (lf 1597603) (lf 1597603)) (node (lf 7046766629) (lf 1022425977131155478) (lf 7046766629) (lf 7046766629)) (node (lf 114912724082829) (lf 6789149499130388987926) (lf 114912724082829) (lf 114912724082829)) (lf 8523800679)) (node (node (lf 918828891648401540) (lf 102266124582956) (lf 918828891648401540) (lf 918828891648401540)) (node (lf 97318524477583) (lf 1022431477910601798) (lf 97318524477583) (lf 97318524477583)) (node (lf 52232775720983) (lf 6936768495413189017636) (lf 52232775720983) (lf 52232775720983)) (lf 3326241)) (node (node (lf 1237015) (lf 113255335444534) (lf 1237015) (lf 1237015)) (node (lf 101716906541208) (lf 7010609501709550452748) (lf 101716906541208) (lf 101716906541208)) (node (lf 107598678076773038304280644) (lf 972880879913992252) (lf 107598678076773038304280644) (lf 107598678076773038304280644)) (lf 3457381)) (node (node (lf 52228882882575) (lf 112158508220492) (lf 52228882882575) (lf 52228882882575)) (node (lf 125907571876035) (lf 990895281644470286) (lf 125907571876035) (lf 125907571876035)) (lf 7449927727) (lf 98964972666932))) (node (node (node (lf 1368199) (lf 112158642372636) (lf 1368199) (lf 1368199)) (node (lf 3154485291) (lf 124809335013408) (lf 3154485291) (lf 3154485291)) (node (lf 1695823) (lf 7969840199041750106134) (lf 1695823) (lf 1695823)) (lf 1007675)) (node (node (lf 7600842263877932630150) (lf 918829986595913774) (lf 7600842263877932630150) (lf 7600842263877932630150)) (node (lf 1369121227842846736) (lf 5903597691702104670220) (lf 1369121227842846736) (lf 1369121227842846736)) (node (lf 1108004270018969750) (lf 990895283255083046) (lf 1108004270018969750) (lf 1108004270018969750)) (lf 3375413)) (node (node (lf 2214797335) (lf 8412634134196832010298) (lf 2214797335) (lf 2214797335)) (node (lf 12819325099) (lf 972854491634925580) (lf 12819325099) (lf 12819325099)) (node (lf 1908841) (lf 972891875030270032) (lf 1908841) (lf 1908841)) (lf 3252619)) (node (node (lf 18144022470681) (lf 1026938369630568534) (lf 18144022470681) (lf 18144022470681)) (node (lf 7896134315035445444742) (lf 990874391325884436) (lf 7896134315035445444742) (lf 7896134315035445444742)) (lf 15906513073) (lf 927843786745823290))) (node (node (node (lf 1384593) (lf 783713200205316126) (lf 1384593) (lf 1384593)) (node (lf 26941055082509) (lf 124809335062566) (lf 26941055082509) (lf 26941055082509)) (node (lf 1071970524325265550) (lf 6936768493214165762080) (lf 1071970524325265550) (lf 1071970524325265550)) (lf 3416479)) (node (node (lf 11879456911) (lf 11677958190) (lf 11879456911) (lf 11879456911)) (node (lf 12550824083) (lf 7231790286609372577804) (lf 12550824083) (lf 12550824083)) (node (lf 1126020867820241098) (lf 990895283926171696) (lf 1126020867820241098) (lf 1126020867820241098)) (lf 3342661)) (node (node (lf 12416458905) (lf 13691224140) (lf 12416458905) (lf 12416458905)) (node (lf 1564735) (lf 7010438366023221690382) (lf 1564735) (lf 1564735)) (lf 811051) (lf 3408255)) (node (node (lf 55528894341157) (lf 1022424876948422668) (lf 55528894341157) (lf 55528894341157)) (node (lf 14027399367) (lf 6936768486617095995412) (lf 14027399367) (lf 14027399367)) (lf 2056437) (lf 1089660)))) (node (node (node (node (lf 77978150488493595035746308) (lf 1026915279751708700) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 96218610196643) (lf 1022420479438716948) (lf 96218610196643) (lf 96218610196643)) (node (lf 13893197963) (lf 936830092662407188) (lf 13893197963) (lf 13893197963)) (lf 8389566565)) (node (node (lf 42333143965709) (lf 10604232734) (lf 42333143965709) (lf 42333143965709)) (node (lf 8707709976289488486540) (lf 1022435875286089788) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 14698569923) (lf 990896382364074016) (lf 14698569923) (lf 14698569923)) (lf 3162391)) (node (node (lf 1220629) (lf 1026922976333217846) (lf 1220629) (lf 1220629)) (node (lf 34638441930803) (lf 6936768482219049484300) (lf 34638441930803) (lf 34638441930803)) (node (lf 14564335777) (lf 990910677626060856) (lf 14564335777) (lf 14564335777)) (lf 3277145)) (node (node (lf 33537050976269) (lf 125358956118106) (lf 33537050976269) (lf 33537050976269)) (node (lf 14161584323) (lf 6936768483318561112078) (lf 14161584323) (lf 14161584323)) (lf 8389501005) (lf 86869740339205))) (node (node (node (lf 303109) (lf 13690830876) (lf 303109) (lf 303109)) (node (lf 11342766245) (lf 124804636852246) (lf 11342766245) (lf 11342766245)) (node (lf 130306155323589) (lf 8560036930209727168534) (lf 130306155323589) (lf 130306155323589)) (lf 7986798647)) (node (node (lf 43433863667727) (lf 11543412780) (lf 43433863667727) (lf 43433863667727)) (node (lf 105015105904783) (lf 1044959921408114758) (lf 105015105904783) (lf 105015105904783)) (node (lf 103367511432038939215151126) (lf 6789194543922755797030) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (lf 3260709)) (node (node (lf 84023517546404981246148614) (lf 117654589980726) (lf 84023517546404981246148614) (lf 84023517546404981246148614)) (node (lf 12416516248) (lf 846753702068322316) (lf 12416516248) (lf 12416516248)) (node (lf 134705812644037) (lf 990906279982137406) (lf 134705812644037) (lf 134705812644037)) (lf 3424615)) (node (node (lf 10805829783) (lf 963883575726997582) (lf 10805829783) (lf 10805829783)) (node (lf 1026930679425286276) (lf 7969885230639977381902) (lf 1026930679425286276) (lf 1026930679425286276)) (lf 1958095) (lf 112159112134710))) (node (node (node (lf 598033) (lf 117653516222492) (lf 598033) (lf 598033)) (node (lf 3959808043) (lf 1022418281489170468) (lf 3959808043) (lf 3959808043)) (node (lf 52232104501263) (lf 855766398881218582) (lf 52232104501263) (lf 52232104501263)) (lf 14020088513050675347516)) (node (node (lf 1140973581) (lf 102266258800686) (lf 1140973581) (lf 1140973581)) (node (lf 11879702673) (lf 7010402336126691033100) (lf 11879702673) (lf 11879702673)) (node (lf 5973385289) (lf 120957419896870) (lf 5973385289) (lf 5973385289)) (lf 3309881)) (node (node (lf 3825410069) (lf 927843786276061242) (lf 3825410069) (lf 3825410069)) (node (lf 68723570860085) (lf 5903624714399380570126) (lf 68723570860085) (lf 68723570860085)) (node (lf 7047258153) (lf 1044953867785846872) (lf 7047258153) (lf 7047258153)) (lf 3449251)) (node (node (lf 1297054836638023696) (lf 119855224160346) (lf 1297054836638023696) (lf 1297054836638023696)) (node (lf 1646665) (lf 6789122476433113088020) (lf 1646665) (lf 1646665)) (lf 1712305) (lf 1026922978548154426))) (node (node (node (lf 1646761) (lf 810734797969588254) (lf 1646761) (lf 1646761)) (node (lf 90673421238059478307651596) (lf 1130506872374657072) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 1513254010252492816) (lf 792721501656055840) (lf 1513254010252492816) (lf 1513254010252492816)) (lf 3211529)) (node (node (lf 14026940557) (lf 963865986091106350) (lf 14026940557) (lf 14026940557)) (node (lf 31339638464533) (lf 8559955859918876213260) (lf 31339638464533) (lf 31339638464533)) (node (lf 69825364451415) (lf 7674737344151785357360) (lf 69825364451415) (lf 69825364451415)) (lf 3260743)) (node (node (lf 12550660243) (lf 119860592590926) (lf 12550660243) (lf 12550660243)) (node (lf 34638576082975) (lf 8559964868217642598414) (lf 34638576082975) (lf 34638576082975)) (lf 1941731) (lf 3539327)) (node (node (lf 95119098552483) (lf 124809334849548) (lf 95119098552483) (lf 95119098552483)) (node (lf 14564270277) (lf 7231952420594004721684) (lf 14564270277) (lf 14564270277)) (lf 2056439) (lf 1032199)))) (node (node (node (node (lf 1138823) (lf 918833285130780700) (lf 1138823) (lf 1138823)) (node (lf 95668720124038) (lf 1022431474555158548) (lf 95668720124038) (lf 95668720124038)) (node (lf 1679437) (lf 6789122477532624715798) (lf 1679437) (lf 1679437)) (lf 7852564533)) (node (node (lf 81000834017446539126980612) (lf 8043744273325080887326) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 34637904994347) (lf 1022435875420307518) (lf 34637904994347) (lf 34637904994347)) (node (lf 46734814781461) (lf 891800693458386976) (lf 46734814781461) (lf 46734814781461)) (lf 3293463)) (node (node (lf 83418980732527781374738436) (lf 14362001462) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 31339772698647) (lf 792710506539778060) (lf 31339772698647) (lf 31339772698647)) (node (lf 1859683) (lf 7674701321951836094524) (lf 1859683) (lf 1859683)) (lf 3440987)) (node (node (lf 1302559) (lf 15301656676) (lf 1302559) (lf 1302559)) (node (lf 1613893) (lf 6936804512115580141582) (lf 1613893) (lf 1613893)) (lf 1941709) (lf 1026915279751708679))) (node (node (node (lf 1351813) (lf 14630469660) (lf 1351813) (lf 1351813)) (node (lf 11879653541) (lf 1022413883174158368) (lf 11879653541) (lf 11879653541)) (node (lf 121509793800333) (lf 6936804516513626652694) (lf 121509793800333) (lf 121509793800333)) (lf 1693418338862825560)) (node (node (lf 81605370723245044590043142) (lf 11543560236) (lf 81605370723245044590043142) (lf 81605370723245044590043142)) (node (lf 8781505959783715651750) (lf 1044959922079203408) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 135804250415303) (lf 6936804525309719674918) (lf 135804250415303) (lf 135804250415303)) (lf 3260711)) (node (node (lf 118208171532435) (lf 113262180548666) (lf 118208171532435) (lf 118208171532435)) (node (lf 94905178124558541550665770) (lf 855760901323079692) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (node (lf 9003074085041039229124) (lf 7969930296323065118788) (lf 9003074085041039229124) (lf 9003074085041039229124)) (lf 3285391)) (node (node (lf 105014166282391) (lf 963883578411368526) (lf 105014166282391) (lf 105014166282391)) (node (lf 47834058006599) (lf 8560226076996030562318) (lf 47834058006599) (lf 47834058006599)) (lf 1958097) (lf 8926167094))) (node (node (node (lf 1253511) (lf 117656066375708) (lf 1253511) (lf 1253511)) (node (lf 12550774955) (lf 1022435873675477028) (lf 12550774955) (lf 12550774955)) (node (lf 114912858267791) (lf 936831192174034966) (lf 114912858267791) (lf 114912858267791)) (lf 1711436585663037500)) (node (node (lf 2214731789) (lf 837765196524503086) (lf 2214731789) (lf 2214731789)) (node (lf 1466419) (lf 990869992742436876) (lf 1466419) (lf 1466419)) (node (lf 14564384921) (lf 990893084902883376) (lf 14564384921) (lf 14564384921)) (lf 3506491)) (node (node (lf 5973155865) (lf 981886981804605498) (lf 5973155865) (lf 5973155865)) (node (lf 33538661785629) (lf 7969660050658608447502) (lf 33538661785629) (lf 33538661785629)) (lf 909421) (lf 3375485)) (node (node (lf 88521290481808) (lf 1022399588180606988) (lf 88521290481808) (lf 88521290481808)) (node (lf 7047028807) (lf 990879888884105236) (lf 7047028807) (lf 7047028807)) (lf 958515) (lf 688135))) (node (node (node (lf 2885787659) (lf 86867056181278) (lf 2885787659) (lf 2885787659)) (node (lf 97318390292621) (lf 1044959919931719728) (lf 97318390292621) (lf 97318390292621)) (node (lf 1712335) (lf 7969822190140798730272) (lf 1712335) (lf 1712335)) (lf 3326217)) (node (node (lf 7674638256168252850316) (lf 12080037940) (lf 7674638256168252850316) (lf 7674638256168252850316)) (node (lf 101716973740197) (lf 6493974566855176880140) (lf 101716973740197) (lf 101716973740197)) (node (lf 69825364451359) (lf 7010609525898806263864) (lf 69825364451359) (lf 69825364451359)) (lf 3178833)) (node (node (lf 14698373279) (lf 13825458254) (lf 14698373279) (lf 14698373279)) (node (lf 69823216672815) (lf 7010483402019495477262) (lf 69823216672815) (lf 69823216672815)) (lf 2056431) (lf 102263507337244)) (node (node (lf 125906229436579) (lf 1022405085873045518) (lf 125906229436579) (lf 125906229436579)) (node (lf 15638143177) (lf 828743701605318676) (lf 15638143177) (lf 15638143177)) (lf 2056419) (lf 963883579015348302))))) (node (node (node (node (node (lf 155655) (lf 125353251881060) (lf 155655) (lf 155655)) (node (lf 8412490009117514285188) (lf 124804099981326) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 6107553867) (lf 846758100114833428) (lf 6107553867) (lf 6107553867)) (lf 1728691)) (node (node (lf 1171595) (lf 113260301500446) (lf 1171595) (lf 1171595)) (node (lf 103915728511117) (lf 1022425979412856888) (lf 103915728511117) (lf 103915728511117)) (node (lf 1728595) (lf 7674692299359418548256) (lf 1728595) (lf 1728595)) (lf 3244303)) (node (node (lf 10134659219) (lf 117659824472116) (lf 10134659219) (lf 10134659219)) (node (lf 134702859460773) (lf 990879888347234316) (lf 134702859460773) (lf 134702859460773)) (node (lf 14832836817) (lf 846777891324133432) (lf 14832836817) (lf 14832836817)) (lf 3375445)) (node (node (lf 119859250970770) (lf 1015892) (lf 119859250970770) (lf 119859250970770)) (node (lf 12819316894) (lf 720654012013346830) (lf 12819316894) (lf 12819316894)) (lf 2056363) (lf 10603446277))) (node (node (node (lf 1597579) (lf 8321941532) (lf 1597579) (lf 1597579)) (node (lf 7046766631) (lf 1022405086409916438) (lf 7046766631) (lf 7046766631)) (node (lf 12249124496039062568972) (lf 720658410059857942) (lf 12249124496039062568972) (lf 12249124496039062568972)) (lf 974951)) (node (node (lf 918813498284261508) (lf 95669054717996) (lf 918813498284261508) (lf 918813498284261508)) (node (lf 34637770743823) (lf 124809335308356) (lf 34637770743823) (lf 34637770743823)) (node (lf 12544308436063486509076) (lf 120957017243680) (lf 12544308436063486509076) (lf 12544308436063486509076)) (lf 3211553)) (node (node (lf 83572884127876) (lf 1032246) (lf 83572884127876) (lf 83572884127876)) (node (lf 3825655861) (lf 7969822179145682452492) (lf 3825655861) (lf 3825655861)) (node (lf 1859747) (lf 990906279847919676) (lf 1859747) (lf 1859747)) (lf 3514795)) (node (node (lf 52229017165839) (lf 1032316) (lf 52229017165839) (lf 52229017165839)) (node (lf 97926681079912863791333380) (lf 7010609502809062080526) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (lf 1957999) (lf 12080685108))) (node (node (node (lf 581639) (lf 112155823800348) (lf 581639) (lf 581639)) (node (lf 15637881001) (lf 1022425977802244128) (lf 15637881001) (lf 15637881001)) (node (lf 8707854109071898132620) (lf 7231970436092025864214) (lf 8707854109071898132620) (lf 8707854109071898132620)) (lf 1024123)) (node (node (lf 113811198828687) (lf 98967723868206) (lf 113811198828687) (lf 113811198828687)) (node (lf 1450033) (lf 127558584336488) (lf 1450033) (lf 1450033)) (node (lf 1108004270019068102) (lf 8560118003799113007142) (lf 1108004270019068102) (lf 1108004270019068102)) (lf 3244337)) (node (node (lf 963857191810515078) (lf 12483084346) (lf 963857191810515078) (lf 963857191810515078)) (node (lf 12819341499) (lf 891789698342109196) (lf 12819341499) (lf 12819341499)) (node (lf 108203214782563847118798918) (lf 990906280519008326) (lf 108203214782563847118798918) (lf 108203214782563847118798918)) (lf 3473779)) (node (node (lf 105014031999119) (lf 117656200593492) (lf 105014031999119) (lf 105014031999119)) (node (lf 98531217821735768226848774) (lf 6789077440436839301140) (lf 98531217821735768226848774) (lf 98531217821735768226848774)) (lf 15906709681) (lf 12483338298))) (node (node (node (lf 1384581) (lf 8456732700) (lf 1384581) (lf 1384581)) (node (lf 12550758539) (lf 1022424878693253158) (lf 12550758539) (lf 12550758539)) (node (lf 8781587041621250719886) (lf 7674593220167616217120) (lf 8781587041621250719886) (lf 8781587041621250719886)) (lf 14093884496544365527102)) (node (node (lf 5436219409) (lf 119858445107246) (lf 5436219409) (lf 5436219409)) (node (lf 12148170915) (lf 6789068428839538032652) (lf 12148170915) (lf 12148170915)) (node (lf 1558312547387064394) (lf 7305757426680649449520) (lf 1558312547387064394) (lf 1558312547387064394)) (lf 3195205)) (node (node (lf 10805780629) (lf 119860458373196) (lf 10805780629) (lf 10805780629)) (node (lf 12685099188) (lf 6493929531958414721038) (lf 12685099188) (lf 12685099188)) (lf 909387) (lf 3506557)) (node (node (lf 11476983971) (lf 1022418279878557708) (lf 11476983971) (lf 11476983971)) (node (lf 7047094345) (lf 6789149498030877360148) (lf 7047094345) (lf 7047094345)) (lf 679987) (lf 835589)))) (node (node (node (node (lf 548875) (lf 86869874556956) (lf 548875) (lf 548875)) (node (lf 56628540203047) (lf 1022408384810631188) (lf 56628540203047) (lf 56628540203047)) (node (lf 13758980235) (lf 855765299369590804) (lf 13758980235) (lf 13758980235)) (lf 958565)) (node (node (lf 1663115) (lf 125354929586206) (lf 1663115) (lf 1663115)) (node (lf 6936768500368374268044) (lf 1044959920468590648) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 14698602707) (lf 8560136014899087638560) (lf 14698602707) (lf 14698602707)) (lf 3277077)) (node (node (lf 14161207443) (lf 12080627764) (lf 14161207443) (lf 14161207443)) (node (lf 9002839869819446395028) (lf 7010510422517748121612) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 14832771233) (lf 8560145035292481929272) (lf 14832771233) (lf 14832771233)) (lf 3424599)) (node (node (lf 18143888187405) (lf 14362132566) (lf 18143888187405) (lf 18143888187405)) (node (lf 4765294659) (lf 7305658328797149446158) (lf 4765294659) (lf 4765294659)) (lf 8389501029) (lf 963857190736281630))) (node (node (node (lf 7158066364012550996100) (lf 927843783054671900) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 3825606697) (lf 1022431474689376278) (lf 3825606697) (lf 3825606697)) (node (lf 121509793849541) (lf 7969741119849947774998) (lf 121509793849541) (lf 121509793849541)) (lf 8523800663)) (node (node (lf 1171471) (lf 8412553061706957799468) (lf 1171471) (lf 1171471)) (node (lf 105015240155279) (lf 1022435875957178438) (lf 105015240155279) (lf 105015240155279)) (node (lf 48934106488855) (lf 990888686051000356) (lf 48934106488855) (lf 48934106488855)) (lf 3178789)) (node (node (lf 47832447049751) (lf 963883575726948406) (lf 47832447049751) (lf 47832447049751)) (node (lf 12416614568) (lf 7231970430594467725324) (lf 12416614568) (lf 12416614568)) (node (lf 107598678076773038304280612) (lf 120958896291900) (lf 107598678076773038304280612) (lf 107598678076773038304280612)) (lf 3506533)) (node (node (lf 52231030431767) (lf 963882477289128012) (lf 52231030431767) (lf 52231030431767)) (node (lf 125907840344261) (lf 846754801579950094) (lf 125907840344261) (lf 125907840344261)) (lf 8523735119) (lf 98964972814388))) (node (node (node (lf 1630343) (lf 963883575726948380) (lf 1630343) (lf 1630343)) (node (lf 3020251171) (lf 124805307940896) (lf 3020251171) (lf 3020251171)) (node (lf 52232238784583) (lf 990895282181341206) (lf 52232238784583) (lf 52232238784583)) (lf 2056411)) (node (node (lf 7600842271574581174406) (lf 963865983540707374) (lf 7600842271574581174406) (lf 7600842271574581174406)) (node (lf 1369121227708629008) (lf 6124958620587021942796) (lf 1369121227708629008) (lf 1369121227708629008)) (node (lf 1108003719927611542) (lf 846767995719483430) (lf 1108003719927611542) (lf 1108003719927611542)) (lf 3391797)) (node (node (lf 3825410071) (lf 918836586887086138) (lf 3825410071) (lf 3825410071)) (node (lf 9224227824150620029098) (lf 8560262104693537964044) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 7047274597) (lf 8560262142076933308496) (lf 7047274597) (lf 7047274597)) (lf 3375481)) (node (node (lf 18144022470673) (lf 117656066506838) (lf 18144022470673) (lf 18144022470673)) (node (lf 927851487757353094) (lf 675621314274443284) (lf 927851487757353094) (lf 927851487757353094)) (lf 1908945) (lf 927843786880041018))) (node (node (node (lf 1646737) (lf 95668115193886) (lf 1646737) (lf 1646737)) (node (lf 33538124849165) (lf 1044959919260631078) (lf 33538124849165) (lf 33538124849165)) (node (lf 1712209) (lf 7010555469509138186272) (lf 1712209) (lf 1712209)) (lf 3514795)) (node (node (lf 14026940559) (lf 11677974574) (lf 14026940559) (lf 14026940559)) (node (lf 1482805) (lf 7674512144379207122956) (lf 1482805) (lf 1482805)) (node (lf 14832853197) (lf 846773493277622320) (lf 14832853197) (lf 14832853197)) (lf 3162439)) (node (node (lf 14563942553) (lf 13691240524) (lf 14563942553) (lf 14563942553)) (node (lf 34638576148527) (lf 7969669057857863204878) (lf 34638576148527) (lf 34638576148527)) (lf 614443) (lf 3441023)) (node (node (lf 88253503491431971867082756) (lf 1022425976460066828) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 14564270279) (lf 990888684977258516) (lf 14564270279) (lf 14564270279)) (lf 2007267) (lf 1106044)))) (node (node (node (node (lf 1138821) (lf 11677319196) (lf 1138821) (lf 1138821)) (node (lf 783718705347707014) (lf 1022421578950361108) (lf 783718705347707014) (lf 783718705347707014)) (node (lf 14698504387) (lf 990910675210141716) (lf 14698504387) (lf 14698504387)) (lf 8389566549)) (node (node (lf 42334217805837) (lf 7896134291938117009438) (lf 42334217805837) (lf 42334217805837)) (node (lf 8707709974640019669132) (lf 1044959920737026108) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 14698569875) (lf 855771896439357472) (lf 14698569875) (lf 14698569875)) (lf 3211543)) (node (node (lf 46731190542357) (lf 13690830902) (lf 46731190542357) (lf 46731190542357)) (node (lf 31339772796967) (lf 7231916387398939181068) (lf 31339772796967) (lf 31339772796967)) (node (lf 1777825) (lf 8560262128882793775160) (lf 1777825) (lf 1777825)) (lf 3342681)) (node (node (lf 1279055281669775380) (lf 14630568026) (lf 1279055281669775380) (lf 1279055281669775380)) (node (lf 13624729795) (lf 7674638246268285353998) (lf 13624729795) (lf 13624729795)) (lf 8389500973) (lf 86869740339207))) (node (node (node (lf 565253) (lf 13825064988) (lf 565253) (lf 565253)) (node (lf 11879653543) (lf 137998776385558) (lf 11879653543) (lf 11879653543)) (node (lf 114912724033677) (lf 6936768487716607623190) (lf 114912724033677) (lf 114912724033677)) (lf 7986667575)) (node (node (lf 81604190059559036492267526) (lf 117659287601196) (lf 81604190059559036492267526) (lf 81604190059559036492267526)) (node (lf 105015105872015) (lf 1022435876628267088) (lf 105015105872015) (lf 105015105872015)) (node (lf 103367511405016791359471638) (lf 6936768496512700645414) (lf 103367511405016791359471638) (lf 103367511405016791359471638)) (lf 3162407)) (node (node (lf 84023517546408279848181766) (lf 125351171489846) (lf 84023517546408279848181766) (lf 84023517546408279848181766)) (node (lf 101716906541208) (lf 8560136003903971360780) (lf 101716906541208) (lf 101716906541208)) (node (lf 134705812644005) (lf 990910678028714046) (lf 134705812644005) (lf 134705812644005)) (lf 3457383)) (node (node (lf 10805829775) (lf 8412679181188222074958) (lf 10805829775) (lf 10805829775)) (node (lf 1026932878448541828) (lf 990900779202691086) (lf 1026932878448541828) (lf 1026932878448541828)) (lf 1958063) (lf 112159246352438))) (node (node (node (lf 335897) (lf 8322187292) (lf 335897) (lf 335897)) (node (lf 90067113590792198824411146) (lf 1022420480512458788) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 114912858300615) (lf 882787996645490710) (lf 114912858300615) (lf 114912858300615)) (lf 1711436586065756220)) (node (node (lf 2214731791) (lf 7600896323561772761134) (lf 2214731791) (lf 2214731791)) (node (lf 11879686313) (lf 7231763265011608305676) (lf 11879686313) (lf 11879686313)) (node (lf 5973385241) (lf 6936804530807277813808) (lf 5973385241) (lf 5973385241)) (lf 3359035)) (node (node (lf 5972893717) (lf 963872583160873018) (lf 5972893717) (lf 5972893717)) (node (lf 33539064438813) (lf 6124985643284297842702) (lf 33539064438813) (lf 33539064438813)) (lf 15638241481) (lf 3473785)) (node (node (lf 1297054836503805968) (lf 124807724097604) (lf 1297054836503805968) (lf 1297054836503805968)) (node (lf 4899528773) (lf 6936696429023057936404) (lf 4899528773) (lf 4899528773)) (lf 1071986469257216176) (lf 13825064965))) (node (node (node (lf 7379454317793767374980) (lf 98966650126366) (lf 7379454317793767374980) (lf 7379454317793767374980)) (node (lf 90673421238057828838834188) (lf 1022424879364341808) (lf 90673421238057828838834188) (lf 90673421238057828838834188)) (node (lf 1513254010118275088) (lf 6936804522011184791584) (lf 1513254010118275088) (lf 1513254010118275088)) (lf 3227913)) (node (node (lf 11879587985) (lf 963865986225324078) (lf 11879587985) (lf 11879587985)) (node (lf 33538661720085) (lf 990874390789013516) (lf 33538661720085) (lf 33538661720085)) (node (lf 52232909938719) (lf 936845485825196080) (lf 52232909938719) (lf 52232909938719)) (lf 3342663)) (node (node (lf 14698143891) (lf 125358150811726) (lf 14698143891) (lf 14698143891)) (node (lf 69823216705583) (lf 6493974567954688507918) (lf 69823216705583) (lf 69823216705583)) (lf 1941707) (lf 98964972404764)) (node (node (lf 99517145063587) (lf 124803965763596) (lf 99517145063587) (lf 99517145063587)) (node (lf 15638012101) (lf 7674674278363839266836) (lf 15638012101) (lf 15638012101)) (lf 2023651) (lf 1106046)))) (node (node (node (node (lf 1204359) (lf 98962892029980) (lf 1204359) (lf 1204359)) (node (lf 1384489) (lf 1022435872601735188) (lf 1384489) (lf 1384489)) (node (lf 44535388872717) (lf 6936696430122569564182) (lf 44535388872717) (lf 44535388872717)) (lf 16443547829)) (node (node (lf 81000834017453136398098436) (lf 963857189998084126) (lf 81000834017453136398098436) (lf 81000834017453136398098436)) (node (lf 34637904994343) (lf 124809335259198) (lf 34637904994343) (lf 34637904994343)) (node (lf 48933972254741) (lf 7969930276531855818784) (lf 48933972254741) (lf 48933972254741)) (lf 3326231)) (node (node (lf 83418980840614172431630340) (lf 14630469686) (lf 83418980840614172431630340) (lf 83418980840614172431630340)) (node (lf 34638307680295) (lf 6936804511016068513804) (lf 34638307680295) (lf 34638307680295)) (node (lf 827491) (lf 7969849227131725791292) (lf 827491) (lf 827491)) (lf 3473755)) (node (node (lf 18144022421519) (lf 15301836900) (lf 18144022421519) (lf 18144022421519)) (node (lf 46734412161093) (lf 7010591488410552565774) (lf 46734412161093) (lf 46734412161093)) (lf 1941677) (lf 11677319173))) (node (node (node (lf 1613957) (lf 15301640220) (lf 1613957) (lf 1613957)) (node (lf 12416524453) (lf 1022418281220735008) (lf 12416524453) (lf 12416524453)) (node (lf 130306960629901) (lf 7010591492808599076886) (lf 130306960629901) (lf 130306960629901)) (lf 1693418338862825528)) (node (node (lf 96217938927759) (lf 11543740460) (lf 96217938927759) (lf 96217938927759)) (node (lf 8781442908838841073806) (lf 124809335472216) (lf 8781442908838841073806) (lf 8781442908838841073806)) (node (lf 119311441649815) (lf 7010591501604692099110) (lf 119311441649815) (lf 119311441649815)) (lf 3309863)) (node (node (lf 711652314142883974) (lf 12482936890) (lf 711652314142883974) (lf 711652314142883974)) (node (lf 11585104751533025091634) (lf 7969876222341210996748) (lf 11585104751533025091634) (lf 11585104751533025091634)) (node (lf 9003074085041039229092) (lf 8560226106682844512324) (lf 9003074085041039229092) (lf 9003074085041039229092)) (lf 3482023)) (node (node (lf 105014166282383) (lf 981897976786665550) (lf 105014166282383) (lf 105014166282383)) (node (lf 56630687948871) (lf 972855591146553358) (lf 56630687948871) (lf 56630687948871)) (lf 1958065) (lf 119855693643830))) (node (node (node (lf 1384583) (lf 117656200593436) (lf 1384583) (lf 1384583)) (node (lf 11611234443) (lf 124809335046180) (lf 11611234443) (lf 11611234443)) (node (lf 113813078204559) (lf 990910675344359446) (lf 113813078204559) (lf 113813078204559)) (lf 69826438225983)) (node (node (lf 3288473613) (lf 112161863598126) (lf 3288473613) (lf 3288473613)) (node (lf 3691421747) (lf 639588119208902668) (lf 3691421747) (lf 3691421747)) (node (lf 119311374549144) (lf 828759094768107568) (lf 119311374549144) (lf 119311374549144)) (lf 3522875)) (node (node (lf 10268893333) (lf 1026922976467779642) (lf 10268893333) (lf 10268893333)) (node (lf 68723570810925) (lf 990873291411587086) (lf 68723570810925) (lf 68723570810925)) (lf 893027) (lf 3391869)) (node (node (lf 2617548835) (lf 1022405085738827788) (lf 2617548835) (lf 2617548835)) (node (lf 5436416069) (lf 720657310548230164) (lf 5436416069) (lf 5436416069)) (lf 974947) (lf 1106004))) (node (node (node (lf 9597722763) (lf 86868264140830) (lf 9597722763) (lf 9597722763)) (node (lf 95119232770189) (lf 846777891659677752) (lf 95119232770189) (lf 95119232770189)) (node (lf 1712333) (lf 990893083829141536) (lf 1712333) (lf 1712333)) (lf 3195149)) (node (node (lf 1204243) (lf 102266661453876) (lf 1204243) (lf 1204243)) (node (lf 103916265447589) (lf 6789122472035066576908) (lf 103916265447589) (lf 103916265447589)) (node (lf 69825364418639) (lf 7231970454783723536440) (lf 69825364418639) (lf 69825364418639)) (lf 3211601)) (node (node (lf 14698373267) (lf 14362001492) (lf 14698373267) (lf 14698373267)) (node (lf 69823216672799) (lf 7305631307199385174030) (lf 69823216672799) (lf 69823216672799)) (lf 1958091) (lf 229381)) (node (node (lf 99517413531813) (lf 1022413881966198798) (lf 99517413531813) (lf 99517413531813)) (node (lf 8560262142083443769540) (lf 7010609506107596963860) (lf 8560262142083443769540) (lf 8560262142083443769540)) (lf 2056403) (lf 125353251864660))))))
set_option maxRecDepth 524288 in
private def p22867 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x384a6fac0491be9390623d8e408e1f013c3874dfd84b237f2052c0f301491c8629187209b5f013c6d74dbd8b7236f20a3c04b028d370e2d78dc29b5719446d54da5846a36926c7c23b1b1d366607a8d98842f013410b4219809a086210ec04d04390f4602783d087a7013c1e943cf809e0f3a1e6c04f0799086e026821a840f00f41034d5d809a3572276c64f09d902ae01c80aa814f00e405341e98a4e07a21cdc525073504a601d8128824f00ec09340cd80920332068c04901a135e601d8d788283012c0a041438096050a0a2c04b0289033e02480ce8193012406440cb8092032a054c039015102b601c80ac827f012c09f412b807604aa29fc5230a7d081601e8204841300f4104420b807a082a1d9c03f07650ec601f83b0876f00fc1db43b5807e0ed21dcc03f07710d3e328834e9acb191c6b245418a4615022a1c5230a8539160248e449c57167c7154dd5809a375272bc0e707b2388a72ac0c90112394e045858a9ca3016408d868d0ce90e661e8852507321822727c491092600ba726ccb719ae0c7461b4e4b8b521522722c0ef08b23912724c4571c8f0e5c1e74e458116032a47cc5b10b5223e2721cb3b181a063c64a4e418b6a10242344e3f9832063c5a84c13982a2d842288c12992332445be8451192538f66ac87289c7714842d68635041e15226d8c6471b6138e630a858f0cab191c32a46c38e7e1b0a71bc4071ab538d62da847d08d5195e32386569c6709ec2c54e31891a13d42714db18caa198e6d886629c5f13d433044b989721822716c64d04aa0dbc19e4e2b807200f41688259052538661108a6e813f016470c809e995700f401f8cab198e14ac660472d8e7e1cb2714c88306fe2442713c5a90a8d38960ea87030e7a1aaa33bc74d0cee0162711c4751c0b381402c4e0780b2381c0f74e218e561d543b14e1f897e072270ec7110d2b1d6434a47438ec21d0c2f446c780b219dc3a686c70599386e0e98e019c021a62346c75b0d19386633f86749c2f1aa40eb4e15820204ca709c165027d384624280768e8b1d543a285e88d9f1d8436746858eb21a12700c74d0d5126fe4df8e01139126fe27a84ff137d383670689489c1f1bfc33fc75b0cfd38361b989249c1703e403b4e09873a1282703c6b10ce919e602c86790e29381670286768e271c4c702c74d0e01380e02482c48d671d34359418982e201da0c3c1890046061a700c4f9137537fe4cf8597117537f61688db78b6e0b023b4cd5b0c2e1584329470f891e0e641e646e38eaa1c3a36fc6e30dbd1cde39f87368daf19341b98db68cc71da436b86490cc6178c19e4dfb9aea1d726fccdc50b1537de31685a90cc137d607680ca9b8f176c6e34df3812e0e8c2134df188f6119a6f7c409088137b61fb80769bd71aac39dc67900b11b4e3a686d28dab1c9436a45718e7615c26efc59f0826377a6f4c5b705791d7e24a802e8cdb19b43af4de78b3e11fc2234de584c6162a6f1c0c708d137766ee870e8e331dac38c4dc78c96139427185671b8d199e2d786668ce316d46ce45f98c6219922edc6470ed21db4338866d0eba1c6c27284e30ac2176c32941478216051a266c2150589132626685f9099137862d886490c620df43314ddf8b6a162a6eec7550edd105620a8411005d376e32486531b723766324862d0b52198a2a5c5210a95375e2048dc08cbb165430b865c9bab149c10b47398ce21ce42b847219b0208ec29f466f8cde1c826e9c4f90c923744329875d0ce21c643b48d6c9ba313e420385af0c9217642ed86611ae613826e7c7610e35103e047817f082e00ba205c40f081600ba6e6c6611ae735cc38d4dcb805606126e4c7350edd371e2f086609b8b1494293802e9b8718bc27f86608df31cfc37c4dc18b4a36726dfc6490cc536f6063826307060b026ddc5230b4636726dccdb10ed11cd63aa87349b6f0b8c19e4db5891212ca330c6490cc136ce38c8db18ed61d7233cc73d0cf136be1c883ce862700f411a81e304110c2618485f30625029601c8287014936b606e81d09b570b941a74da98bf6181c2634c9b9b52326c1ec8c9e9b530f6c1f28c989b1f0fc46c74da78c3e0c326d2c1e3040d06366ce858b0c9e06326d1c237046a0a426d0ca4707b229226cfc3eb07da11026cec65104ba162a6cdc00f0002127c1d24d9980720a3421d80a89b1f01346c74d97809a08e403b4d95845e0caa6c9c2590b4a3646206858a9b1f086401683d09b1b05b40ee4d8b809e0fc403b412582120c0c0924d899b06029c2d282909b0f0d1c0c14d8581e207726c1c03901491ac63ad86b09aff01346bf4d81846a01340f182189aff086400d80769afb013411b821a800b003c002800100b20f0433986ef8eb21bba32dc6470dae1b74338866f0eba1c8427184e50bb6158432d4d7b8c9218c41bf86689af3041c0944d678c9e359a6bbc17702f600ba6bac76b0dad35ce336876c9ac316646b04d7185ca0c4229ec5230a7935be34c874d0d0d09ce0f582c704e535b632485af080e19842f084e09ad719241bc835704a20d026b4c64f091e359e20984ec9acb18642cb835f0ca9358e3b686d98ec21b626b0c09704ed0cc632487190e3619c4336875d0eda194c2ae8660865f0cc4038832e9abf18342ca86549abb0bac10c4d5b8c96122c2704d598ed61da26abc0970331) (q (ReplayFast.packedGroup 6 0xe3c08e8f4f0749084e2a282128a671a5435b81310422067414d80c888b300c4070866a886b0fdc22c858b0a6610d41d94f57897a0f427aac0dd0062010c08086730d1a3162398c731013531660c7811c8d97187c2a1469f8dee1a7a235c49f071e0e92232c46508d519d6023804318b10b2e33a86cb05953d4e098801104213d462b9857f088d3b762d28edc9e9f1b843494e138216384a21dc3dd0ced10b6216843b0b153d360ab8101095e04d27a5c11101020d240c5467d8e6e19f27a4c53704113d1e11a82169e8b046c00580989e8704240934f418a720ed279fc45d079d3cf621983b09e7702040534f0182363c040994f3987960ec205dc07b01753cde29a83b48bcb01fc07480ca8bbf177c2f28f359b7e358e6b1833c9e67020c798c0f5014d3cbe11e82089e5b077c0f985290ab537b601f8dec9e5713d47544f298aba36fa793c0d901ae31c2792c0e501b62dda791c5b508d13c861f28abc9e3f05a41884f1d80e601d419a4f1380da3c4a78dc16306693c6672784ca9d1718647454f178c5a37646e4873e9e2b17ec30384ca9e2701ac19a4f1180e60cd23b4c3eb0ed13c3e392876e9e1b077c0f74285850a081a785c2af01da0b6a784c36110213c1e1b18f058b2e1962781c16b02553c0634686969dff021c0c24efd81d202b277dc11905f53be630686569def0d8c731412f891204ba731c6171cc53bd62c885309de710142134e0f81c211dc707809c9de3159c2704eef83d60e742a14eed8c4a3b4a30ec1ed0c3a14ba2fcc37f0bf13bae16f87449dd315bc1a24ee78c2e195a772c6270e893b8e12c82949dc309641604edf8c3e182276ec2590b153b6e24584e28a630e8c2984ed984060c4276bc3490c113b5620a858a9ccf187c7334ed38ca636e43324ed18c3e14f2767c07f005d3b362cb86529d0318647404d7b8b5e35ea097c12f096b134c25a4ecb89a61282764c15f027d3b1e101853e8ed7372471d46358a4218d43a245b38b661daa762c3610c32195a6f5c67b0eb907466f581d08cb7196c19f4ec38472086a6fcc18102fe0d346fc4ec19b66139275fc16d06693af6172830c98c331840cf8bbe9d77058409f44b3891212ca75cc2030b46150a75bc5610ca53ad62dc858a9d6712242504eb1868e0e1a757c25d069d3ab617286089c0b0f9c11984739c0a11ca755c66f0ee61992754c6250c1a3a42753c76d0cda194a752c58f0c2a194a751c08901a13a8612e8daa9d3f020c6c14e9d83f20a4274dc48b0e99392e2068e4a9d331a840cc4395872a0ec2748c33109c215842b386531b7219823a6c6170e9a0cc4270876d1d213a5e37987009d2b194c2ae86609d2735642708e918ace1982747c4d10c793a366dc86549d1704641b084a50caa3a2638587669d0f0e441e64dd38b1e374a742c23b042d3a0e1dd84629d030d8432a4e7f874a1b8402c44b389a612ca233c75308cd39f631e87270e9d39ee13182c49cf3021c0644e778cda1d4273ac10b1ce7058c09f4e718c1e153c31f46bf8cea1afc1084e6f85820b0c13082189cdb098c1a74e6b810e0342734c54f1adb16446b64e6784060c2a732cdb30ca9398e2cb86548e9b373c336874c9cc31a543354e5f810e032a72ec4790812118a72dc52d09421c2c3974e598b2a194a72bcdfb0681395620284e09c9713bc2764e31880e1382713c7090e393856085813e9b3719d436582ce9b1313242638493027d361e24784ec9adb0e8c2964d5b81da033a3b5c24d0ae111962bf84648ed30e441e8475b89a618f23acc4051ab51d560238e56813f00c404f4753809239523a6c6470ed11d2e01c8d888e9313e46b647478a42392a3a0c0431c291cfe2908e268e7b192471844cd84c213322fcc6490bf11cc61f08d9a824b05a4092472b8102361a1a0c64d068114b628f852c823700cc08d45478a42151a0f8c03503e107ce01a81f283df00d40f743a7806e0e9a1d2c03707490ea601b83a8813b00c404e40998062026204dc031013504d602181348267010c0994137808604da098c0430261047e019811e816f010405b40bb808202ea05cc041017102f602080bc842701141094211808a0842090c03302410eae01b83aa823b00cc08e43c3808e0f0a1e2c04707890f0602383c0878f011c1e346658c9219922a4c5210a9119ee3b5867a8e4f1dac398470d8ed61c32375c73d0dd51af639e86bc8d6b1cf435a46838e7a1a0a364c73d0d911a2639e86888e071cf438146f58e7a1bd200ac74d00291ba63a686e88d771d3435d46998e9a1a62379c74d0de51c2e393870a8df71c9c37d46a38e4e1a8a350c7270d4115c639f85708e4b1d543a946d18eaa1b42384c7550e111bb63aa872a8dc31b8437647178dc21c5a382c6e10e091bde37086f68d971c9436546bf8e4a1afa373c75b0dcd1ade3ac86b68bd31d2c2f446c18e9217a233ec7470bd119ee3a085e884af1b0412b40598cfa016233ac67b00b119ce33a80588cd719cc02c40158cd600523b0c3a30b22186c2138091052e07ac298471b8eda1d8438d84e08ccf1924333433d8c9a0cf21a2c64d06890cfe326833e868719341a146538c8e194a32cc6470cb1357e3238d5e8cd3192433444e58c961392270c64b09c1138e32584e289cf192c273452f8a3e14ba298c51f0a61391e0278e469c93013c7244e138096) (ReplayFast.packedGroup 6 0x117c07c8b15083e33a2830c14b0606008c00c8d8b014e05b458a8f5518d9417e1f880190056034c6c5816d18da039406b8ce920b33cfc5ca4537a0ae14dc2948bed0dce339c7a08ce5093e052c02180330606008c00c82ef05d2080c225830d0d1e1bac39d83ab01a610746c580a902da2c5406e8c6ca0af1b9c673904f87e2156a373cbed005641648278ceb0166415a1d4c0e119d102ce257814b008600cc18180ff004600a41c7849f20ba112c17782090a520ea437286e70dde1a540598672a0bb12bc021830301fe008c345868f0dde1a5439d80b387823864069844d0166416e0ce9032a04304b400f80190052034c03b817102de335c7268c6d0636085c06b9020a0b30f5c7a08ce48d3f1a7c1e24f4180563d0282bcf4119c9401e0a580430606008c1fd83f719d2339422c900716290c0e1818cd7044a32dc10f905580520862829c11102261822828c16f08bd413e2848ceca09b16dc10b504b8a72156a820c1b71ebd1c5638a84d88607087c1818bed1d7e41046365049986e411e2568cee8607087c014816906660c0c8185041a08233ac0858c3700ae014c82186a50d2a042c61b80ff19de12b48075045842e32da821c1d703aa063c80e8b149c0338044e25041843e40fe0b883349c0338040ea503d87ee0ed281dc3f107a140e621e80a6a06f05c41fe84de9c17007c00c83f31c1540d607880a6a04340845ca503381962e52818c219196d40be0cf902d821630da815c49f20530ec4672502787220fac1d8502587b20f0234ec6d50d39408e0da8144817301ec06a80b8a0430adc671501f8d4e075a80eca7314ea06740cf8f5f17293f7e0858142864b0404021803318da01b480e811f05de075435286a90d2a19dc7ef83250666335a80ec68d0d4e075280dc07f01d2029a80cc2411b150c0e112822119ae0c0c656501781021d2a0b5c10902d510ee023843a860b006400f8076802f005c00e807685fb0c1417e8608a02b0f6422784709e8b19fc7a25013887a0ec273fc047071e39fa808c2470ab5403e0d189c48107020c042858aa01b114c0d380b89e830fdc7a04fed80663fb2805c03302ae0f947f65009838a39e204ec07b083e0272230c0e91b05117e01c80f100ed0ac622f84610b150aae15582b10b15401e1ea806f0dca11ac20e80a69c3312bc0994279844a3862138c2710ac609e2802c3f11c8d400e0168208a00308ac18d832a82d705ac0934fff8442077c0f94f9781c63e5a044c089055603327fec03707c21cea7fdc291052e03cc0534ff7810e3712714c5851fed0dc6714894b124e0dc444a4e299c520dcc1bc887885e30bc452a8a8105ee28427fcc0d714053fde14b8f2f05293fd6505815714953fce0a58fdf820204c270cc319065529867ef8aab07be2af2529ca531c3229827f8c2f71e193fbe0ad8153143d3fb639d868f02393fae074807f01913fa6540819313cd3f9e01e8039052d3cbe29185271e5d285629185251fb128360af8107024d0bc67f38a1505e228327f3c2f305ea295a788c523048e3c442ad49b5893e26d27f2c439014d3f8e15088169e3f0cbc78f833494a708b41138a529fc300dc01a8a589fbf0f9c1f18aa29c0f077c7034fdd82d23d0a7edc0dd01ca27c27a2c68d1e893f6621e83b69387127c4e14a7d94fa27a40c78a1494fb064453e4fd7803a016c0534fab8bee180c263857b0b06118c5058a49148e292c7d589b5149d3f561818fa09fa7090c19a4fd180fe03327e7cda3043129f60c989da94c7298c53e822314dd298e118822714c53f3608780769f9701b47e4c06b066d26d622784ab13693f1e0b08fc5837a077250bca17093e2a627e1c167025538760998e1d09b13f0608481289f7f0c9c4104fbd87b219ca7ddc3f31f513ee629182470ab601cc19b4fa18a46149c7d04fb78046029a4e2c14d0265270e29189c50a9e270a7dac5f70c06132a7d9c3fd0ab53ec62b784e69f5f148c293824104113eb612082929cb716441d18e5a9f57291424f8a4a9f53148c29283b48ef70a8416547778eee1dec03b4fa788660fcc1d94f9d80763e727d2c9f5031e28827cbc6771f2d3e8e0bd81771b893e8611f820895832acc56084af14693e7e123832c9f3b04240408dc48273187c09c46798cf213627cdc3ef09bd3e661c883b48e2b1bac38a44c5882611a2261c4c3098a18227cbc6a903a93e5611c82189f27041c0af81429f2303cc6c14f8f85d609941a74f8d8a86090429e4f8b82fa04fa7c4c5a5052d3e1e5c38c270356325a7c2c0eb1cf117062e685c10b153e0e0b683368e9b122c27c874c9f0319bc3b98dc29eff3a343304f7d9b66139a7bdc6531b6638c27bcc6531cee18f27bbc7270eb93dd624784c69c5f18bc7174e178cee385a7b9c6df0eea36fa7b8c41308c53dbe11e82da8d9f1b3c3a84f6d9b7e15a419e4f6b8da21c943a282fb09361902787c63b09411cbe7878dbe872b0e541d88391098d1bee37d872e9ed30b7c33d4f67848e0cd26f7c4791bdd3d962fd830a9ae30b946b8830b02d2049a7b1c2030b460a427b0cd591b7d3b1e1ad88168273168c763410f8052008c09c8f18821b043c08686089ebf01fc0748d83014e17940648edd881216e476e4f5d81d63d6e0db81dc9eb314cc335444b893e040408f4443889615dc221443f887e10c42c546b787ae))) (q (ReplayFast.packedGroup 6 0x40046738ce3021e0a6481082170e760a6c15b8b95205e02f41de8740853303fc08d868b0d2a31b480e8130821f3cb465b410d801e024c5f680ff0056043408e868f0dd60a6420e810f19ca0f8423583ab19ce14a482742fd82c205b4726429997da024c22b800f005604347db830301fe034c07a900b19d1043e07f802b021a0474349871708ae0c0c00f843719d2402c1f280d301ca13646f68c6d02c24122086c49f19ca33b41fb9012801f2fb40498457162a142c007810d19d6055c1d480ff023a1a3c2f5830300560bf41eb810f1fda402c7fe83db19d233946738535079a11ec1d9410f860a33ac0ab80dd01c203546368ce9172a05840b6810f0532339a1d4c30301fe0f541fd83a91fd90f5e58a850b01262fb4007810d19d617ac00f80191f9a0bf607f8157023a1a3c22b83030056034c8058ffd19d2339429a84810765043622b830301fe007c00c802b07fa3cdc672810b186e052c08e868b0d2a043403b84df01a612a47f683df19d20bf4677900f18d904360a5830302de3f246368ce707ae3d52007cbed14e629d4007814b02ae055461b8ceb19ae116c086400f962a142c0498bed01fe007c00c802b023a003c06980dd01c203546368ce9172a0fec17e807719d605840b68da7053330dc3458695006603fc0118029005629cc53a8e191e9a0a640ce8e4d071e032c064904d056610d4672410f803e0064015845d021e0f32007cb150a16024c07f8bed08ae0274656830300563fb41ea800f083a1a0c1f090288d072fb404e8cad01262c54285800f083a115c07f83031fda0f5408e868b0d2a00ac675902907aa03fc0158a7314ea0f5c1ef8ce719d23d5c17e810d18da33bc61b8d8f201e12a481b400f88ae03fc1818fed07aa047434886d50d1e1ad43418023003e00640158a7314ea026c006800f00f62e540858113022230dc3048e4f19d63d5c67386b707b2339467480ef00ee05c466b82f5200207cc6718529038a0ecc23d80ca9c9f03fc1818fed07aa0474019802b20160a646748da79e7e339a285c45717da00cc181802b0a1633ac0ab849f19ca33b41fb83b1083a10cc67480e107ca19dc372c70108ed142e049809d195a2fb4676902d029600cc07f850b18da0374372811b05de0bd466b81711f3d1b9602183fd060603fc015868b0d1e1a5439d86e51f92339c1eb83d919ca3cf467446e58a1631b426f84a9064b403c6774093813a32b45f68093022e04641928e4f162a33b40858c371b4e1b940218033060600a4015849f2056339421983b519d214a407083e50ce61ac47ff90309c9f008c00f80f1014e1b9c675849f19ca10f467646e787fa4142192c11700660c0c011802b18da063c58a8ced0216366461b80430dca404c672832519d20f7c39d86ab20850c9607a84391e661d2a08fc49f205610f46724093813a32b45f680230dce042c61b809318da063c58a8ced064a33ac6cc811f07ca0f846748ce508663cc208fc14b008600cc18180ff0e761a3c08f82ef05ea0cbc66b4d9981a6039479d843919d10c96636901d029600cc18180230056404c6728d9919ce393c053806b0649393e1eb841d087239fc0728ce89b33052c07f83251f9205c434b8cd70d1a0bd408f43258056404c672814b060a034c07a8ce907be0c92049cbed0dce042c61b809d195a33b404983051b32369e2858cea9b3303e467480d30296010c019830301fe0f9439d868f023e316617782f51f06335a049cbed013a1b9c0858c3718b22c54676814b008632b4019830301fe00a40b7816d19d6335c17a811f0d1e1ad40498f0d20610a661ed905c81270c0c049873b07ca143c674428f851e15e414c4c59829632b418180ff0046007c014845f01e2360c0b6874b04d2335c12c82f5023e1a3c35a8f0d20891b9e81686e587fa33ac0ab83f719ca0fc4673838f07f633a41ea806f01fe008c25790070dde1a548128e19089a114482d409d813a40b2370cceb0a6f142c676445b898240da22bc029008a40c21cfc49f19d6141c676409d97da00ac3738ce707e23d04672809d07be33a482c814b07c233ac00c80ff00560f7c6748cef07e20bf463685371b163f2434b8f57004600a45398a75073e2c546cc86e108ae116c2c5827f022604441028edf040d1b8600c8d8b07e200ac370439f80f60e7a29bc1a307be33a402a814b01de03d45ca8b15031e01ec1cf86a703a50e7e0c780550cfe1a3404d839f18b10bf60b780f9060902763738ce71e8233941f88bed0296010c0198303003e00a401585371eae1b9403580d30cd619dc34a868105fa363c636845f01f203ac58a8ce9172a02741348205040e0ba46d342fd8046007c00c802914e629d481b8e4f05fa0cca372c14b008600cc18180190056362c7e4869b0dca1cea7e4c16f18da05c46c7c0ff19de04b40d1900f026212a46c78e4c8dcb05bc63683f101ca035c6748b9508ba1b8626e83cc8a6f1b9c6738f4119ca0fc45f68ceb093e415c29485371f92335c82f8529093e0fc40a580ff005641841d586e50dc21a54349844b07a212a41938134a0c3008c20e80a7162a107c676850d19d1417e24f814b008600cc18180ff003e034c33580590e763fb434a86e10d1e0eac225906318da063c58a901d064e04c27e4c5290296010c019830320be016437083ab083a3f24830506380d6) (q (ReplayFast.packedGroup 6 0x175c2bb84688a7314e410446938466057433b46918b3e175a341c0f3053114de0768e78886710cc62383e1189a0f7c2898c4a8a6b0bd4090443981ea10e479d4433886631241ec8c4b07b6144c626450b87260ec227dc6c90d55116e07780cc811b023c046858a886710cc22d43ab81ea0eaa240c7210431116e62583e5189a1424627445985ce00ba219d0270866313a22bc1e31e8d10de2da84090b3a162a21ac17f005d0e9638a83a487af194475643cd8b3a102472083bd855603b43a943a9880610821cfc5250c0617dc263832d87da0f3a161c2c31142226427988a485870b0c4de84fb13950b0e28084f713810aee16185810575047e08f8440860707ec0f441b3860606ca192c0eb1cbd0c0e351877285fb009c0158182856f03c414cc0811b0506fe3068f7e823f16946c18442823b0ec4813839308c500662cd853e801f40b400c800f00ea12a4038811d09be33aa08ed0470031024e03d811c8033024c00c851918d9047606a809a812700646368ce9012605443704093812604245f6410f84fe162a086c44f2049024e0198043001e0c0c015810d0d6a043c049873b19ca0f9c678823b0482091c65b8cad19ae077c17a81f30a5240f2087c01918da29cc53a80e101b62c548208b94821b1a6c3a0819d003231b400780b380e201b40ee401980860c0c07f802b029a044c088810917da00cc0598ce901ca006439d869b064902ce0848bed029a03fc011810f0532271434b86950d1a1a9408e839f19ca003c03a802b076210dc6d68b14813b10b40534093806e0f7c39d400f8212003a00cc3d507ce0f646788ce714e629d41ef83e519ca33ac79b8f570c11003e085800f19e20434675809317da03fc61b8019013a339424f9047023a1a4c38b83e909b1027600c8c37001e33c40868ceb01262fb407f9047013a31b4059811d0d161a54087874081670fa40df811f016506fe021803306060fcc67480e51c2d047e67683e900660c0c015902b023e10742198b1519d2037421d86e4816733b41f4804300660c0c07f802b19ce0fac08f8b1501ba18ec39d8cd70d1e046c177832e813b008c04e8b1501e20ef204ec0b319ce0fac00c8c370086003c678810d19d60fa40498bed00660c0c07f802b0c76335c0b6830501a603ac3398fed172a19fc04e40b3803230dc021800f19e2043467583e901262fb418180ff004600ac05981bf1e9a1a5c34a868d023a33b481c8b1508b233a41f98433205506fe5f6800f19e2024c0868ceb186e010c00c80b307d200cc1818029079a0adc58a81bf172a0bf4674845101b60f1c37b805885fb008c1d541bf8052003c67883cd003230dc0868ceb07d2024c5f680ff20aa32dc72682fd0642338c19681bf05de179408d844d0d161bbc1e342b78052003c67883cd003230dc0868ceb01262fb41eb82170752038406a8ce9172a382c15b816d19c60c6c66b43a9808602cc1f480330606008c33586ef0d2a0f1c3a0844d033a0ea481943d7803230dc021800f19e2043467583e901262fb4019830301fe393417e8e0b065a33a417780e11ca10f362a29030875306b467740b387d200cc18180ff005601bc06980f101d610ec7f68b15172a1a0404ed02b00f6107404d4019986e010c0078cf1021a33ac1f4809317da00cc18180290032339c257809d18da02cc67283a901a603c407580f9087619ac58a8b9519d21a1c377845101760f1c14d8545208902ce0868ceb001e33c41f4809317da00cc1c780b320ba32b462c844a87530ea4674850f19d90eae21b80a68753003c678810d19d6024c5f6802307520eac58a83bda07233b21d5c00f19e20434675804307d2024c18180ff0052116434a813504320bf21d4c04307d20c0c0118ced20722c5422c86950e8206740ee409d99e233ac1f48023031e0a641de8b1519da0ffc0379038803330dc0078cf1021a33ac1f4809317da0c0c00c83ed07d633a4672849f208e010c0198a7314ea136433c871101c2036c34a809c803330dc021800f19e2043467583e901262fb40198303003e00641d484a9077a31b467783cd0d361cec06983ab00ed0f360498bed079a1d021dec033060600ac0c78b1519da366408f8678875330dc1de83a919de0f360ce810d19d6024c07f801f003212b40d181ad035e04d46368b9519c603ac73c82b705fa01da1dec02b079a010c0078cf1021a33ac1f4809317da00cc1818023003e006434d873b01a601dc1de8ce908ba2e5406a8b15014e10e467643bd81ca31b41d5c16d0c76335a1d4cc37021a33ac04980ff208e04ca086c093001e33c45f68033060603fc015853718da043467383ef0a2633a407283e70752042c0c78c37162a010c80e866b0d2a04cc25483d08753003c678851319d20f9c29b8c6d01262fb48168033060633bc072804303460742086c10d0a2633a214cc18f162a33b40b8c0f51fc9043e0d18cee821b0c0c0078cf101262fb4019853718da039421d86a90216410c61b409d962a1d045ca819d1ebd024e5f6815302ae1b84636400f97da007c007809302a6055c63686e719d5024e0078093013a32b45f6801f0032043467583fd0dce31b4087807709be034c07484a9172a40bc70d87412059043e00f86e718da0ff422b8033060603fc014816502e230dc66b82f502361a2c34786910d0a1a5435a86d51b1e) (ReplayFast.packedGroup 6 0x62a23dc47b1d3941162449044a06b020481a4a9d8cf61c1c3a78a9ca0ef0e046df4f3586ee16c412a8f34a0eb02340c150738b3614f2838c59f05253ca679486529c9f125472784eca0df16bc2828660a0db153c3a3506b8b3e0a5239cc5210e7118762a7861ca0d316a42a55067835237da75bcdcf0cda3adc78450658ece3b127f3c35b0cad398e1ac8e628a6316442984ec98b12105c20c8fe7005d32167648c84a0c700f401d83108a630c8c1d186110dda1c242988d6d03d618ec1848115094d041e0af81068eb337343ac4ee384b2167c1688ee2a0c313e471b46db841e1b6a82fc5b508f6175a2f4c6490bd141762d88dbe9ec33d843ae505b8c9e16dc6c946db9b92152a2efc6db0bbd17a62b685e90e8a1b7c2efc76f1ed915b62b685dea0b335cc76d4de58b6e379282bc4fd1d3536be2db8daea0ab14842038738a0a33dac3b14f699ed21b32827c34b0b153a3623d8e8c977f02d42808bbe9ff7167423d8ffaa09b11ec825c4090889398673081328e2b097438a4ffd879e13227b4c62b1ed13b2601f803d0a8532167648ffc8bc3184438487250c8a19042a685e11c1214f2251c48909452c065808c87083e321225ac4890969412623f859d09de103422350478ec61c9479842738c3e09ca787cd6d07463c3a772c47d1bc514fe2908ee484e7166c2eb82730a7d41162698a9d8eb62a7425050438b6e0e2a806d00d0eb940de22c8608953b15341ce853c942f285c54e4f3f88f23cfa2b8c4030ae11af62c482928423084435e869aa06701d410b50318c560b7c7b54fcd83d63f32817c1e3042d40b62d18540a05740ac288850d194140ae6a88519194d0e9e38086e9074d0ed60fd83b4a053104c6f150258b2614b2810c6270a8d1bee37d8ef28e17128438586c0a03b14842d585708e7316ac39c501389ba05ca806c7191ea91d6e308875a9e6318447984ecb89123b2a805c5b90826162a803c08103153006642818f180138a60dc81dc9aef0454252475b8c521d6a3afc4951aed139e36d84e70ad61d120bdce4b02f605dc3af472385ce38a2251c4d309451c76326871d0e461d1436f856d06893dae3088f6aa003122c20384e6971332a45c481ad185138a612d8e289ee710247b94f3d8a46168c4e58f3d1ffd3ff63658ffd0a7d12d631484b49fff272c09c8ffd87ee0ec27fdc409088d3b6630f8ed89fe3344c20f8b289fdb15dc2eb4d918b3a3642775c62b1dd53f960d38c789fa33f2c6c64fcd8c3e14fa13ac0970b3209d27e4c07100d60b6a599cc051666063c6454fb78b3215c27cccc23035a2e0a60fcb7b183e06b46464f8d832a322a1c9c39308353e265c28c25035a329a621cc4318a2069c5b54c438346067c5d747218e42320460e81ad16f11c863908c43034e2da27c1cbc517be06b45aa4ea186ca3a827b9c47908d13d9626f851a9eaf0e5c6ce4f5589163d523b0c72d0df21d8257ac19103262bd27aac40509cd3d2604180a695cf06440c98ae69e8f36b40c24f419ff6020414b4f3f8812378a79ec3930b1515ce2b9857f08813b260fe802e9d673acc76483b09b97009c6e54f378706394a799c06f00e60772798c62909a61902796c0f50531119e2c085850b12119a793c0f703b93c960478081088d3c3668a8bfb093e3442784c48b09cd3b8e14a901b1dc13b7e025804903913b4615e8df505893b26759807507ee081429f4ec18c96122c3a14eb9866a0c3a759c5431f1a0812756c2d11b793a762ce85b5081239042318461172a11126f1c5b91bc53a36204859d1c821184223471b9c5e123427a871a9d0f02040554e7f8bd63d92738c25b1d39394e1318daa820f041c0a04e51881a16746cc452f8b1e18542974e1985a23862727c419005d125624a841709d939362028ec11d49392678f830a9c5307e40f44e1b8b3a103472586030b15386612e859f1c160a540f5852f0a9a1a4423f8e11890a3cea6e3c4fd1b8d382e2cf8df984ba0a426f6c54f1c7536be12c859f0b1519c62cf84130ce106ce2d88505016a06cc3344dad891e392a6d3c025005206126d2c02504b63fea241ce8d1b7d0cfe2418e1085c30b841a9833e9b3319446fc43a587c20e921ccc04f0731226631888988e2b187c38a4d8f80d63d0a349c3e90d2535ee30b8eb2837f18940df4637820e3b222efc5650bbd04be31b812e867b0b8c19e4cf182c60cca29ac1550a69339e06d900c99cb054470c4cd784423fc2235c3db08d5112e0a8844a8427089c1094cb786be3c220b2c6271ce1050e0b281428dcb09043724cad87e20f3a29cc2410a7131661208f48989f08ec10c4c498aea38a205dc0d501750a1611e8284988f036c7934c3781ce3c925d2c5051af51d1e31687468e83052c3a0473f8c5a1cfa092c03b02491b8607486e088c301fc230416782ce3d0a5cac3eb1f3129d60748fd094e70fd47d449cb8c3e3ae24e2c3eb1d0d27061f68e48937b0fac6d748a5807a3692450c5b9018e0b1244cc3731ee61b5a19ec25106e60cf2390c19f03462e9222cc2e908b11c5e0c78bf28e2b080c75c843d1f111bde1688ee28dd713e427246e79ae619a22b1c55d0ac63cd2260c40d1b0d06261218188828713040a140ad81ea02b2372c3f720951b8603f85e50b72032236ac2051da2081a044c0ed019a022472946b788a606b405e46a38b6a)))) (q (q (ReplayFast.packedGroup 6 0x109c212839d07be1b2c29e81eb03fa15341388d611daa039c2b48253049e03fc23a85470e020e3c00a42778c1a02ac4b7859506c619543b2872d07ee26842cd827687ef39a44c44277815625bc1b180970766262430685950caa1d9437c8403084e0e7432385210b6623bc3ae87191b26252c3fb87f307463c244d0899b0a461b2c6c881fd081d02ae306847f015623042cb836304ee14fc2da85b712fa23bc4d2824d07ed14fe05588c10b2e18341b18d93129619543ae87190eca1cdc39687630ca2157c4778263134a262429f897d086e148c23d453f9b26252c131859d0b560c5c4d085231b221c2c2008f0913350c5e392860d0c8e18ac2a781650c7a40942a48499062e14fa325c48d09e638c22afc47f015623042cb860d06c60ecc32a87650e6e1b0c13989a484ef26941d9859d015623042cb83631b26252c30686550eca1b0c39b809104ee118423f86510c5609cc47782630d0616742eb82bf0a9a083411d82190a92149c2d5843712f909ce1268ded1c7626842a6827284ef16dc2dd88ef134a09346f682771f9a26821fbcf5109de19544cd864b0eb902ae1d98d9312960d942af897d04ba02ac2db85bf11de26947b183f7134102ae3f987f71d4202ac4cd825d06ca167423f86510d9a0e2c0bc81751b8a162c2058e710ba204e44d08ea50eba1c6480089888d9b0b44148907f0d2207ac4d0854d0a5e3884752455f9b26252c30685b5081236ec4d289a10b1e3a941fb876511de1cb470c40ab9ca205f4821408581561184056808508d10ece6c9894b14fe0dac487836105be0ecc197860d0c56157c6ee896e8abf19442af899b09de10340be8a8b1bce36bc7af838b050e23bc5d18d0b054633722afc2df13120d843238efb09161b34368867b0ec6157c7404a7f921e0d8416f83b3065e18343238a7f1a0a37944b784ef1312266c77d848b1ed137961b08ddd8b2a19543b186d11df626226c9c2e10686262233cc5b704b20b4484c82948007387400186788c3b164c30e464b8c9641526c8c6511bc9362e30b8fe69adb193c6c94b3b831e3e3254ec64f20151c2e3278d908db311f479146b781b61ada30dc61b1de91b5e31690688d9f185c72c456b8b3a41322b2c61b1ad9158e6c5807700921192298c0451eb1139e71f8ca687670c9c487439583ce08721a1c34305c20e542448992872b0ecc1a1861105c218ac171864d132621142698531072a243c2cd861f153a14844d243b38ac6139c2ce861105c218ac171864d108a14c448789a71bd63f9c1d989a08ac70d0c170899289cf0d0c17084d313250ece3b1861f0e121c94822430980ce00f401d8065066a0c221a1c56309ce184417082e3134e36b41ad8fe70eca1d8c3ae872d0da235d436b83b3121e23bc2b288c104a20d0a2b2c5b712de193c12c8f3d134239a44d2456385c221122aec097167514c6308862b064e1b5c367864089cf0b844cd861105c218ac1718845134e122c3268fe70ec61d742b5874487ef3a947bb8dec87670b8c716439593421c2c4b7433982023c02170c3390c220b841b9862b1b7e1574171907b05c20dcc6ec89a2867320e4777898685c30b842b18ddd06b62044170856306aa0d6c306876d0cda1dbc39283730c560b8c326881b1072159472c883d106a0e542a68139107e147c3a2848906710e563ad83399b5a20ea170c2e10eda1b643b7872506720dcc31582e30c9a210c84488bf130e18442738999072a267c28f8745091226441d98dad0a6225b21cac9870c2218ac1018139139615341fb875b0c7e18f44c8832309a236b473f839487671c94315863f0a9a04e44cf816513450b861b9890d05c2210a1c8c3910765138636c8dcf09c1030606080fc9f6f16bc7db507b8ca61d746ac8d7520f636fa76ac5b51da938760a88e1c9e6b406c23442e18eda1b641704ef185220a540fc8ee9810200ba270cee909c115c62ca85709ddf0d6c2b14ddd86b2158a5d2ceef1ac1139e32686110916139a4e4c04b02760cfa097c12f1bba2e92376c50313911b7612c85b705a20af22f4c3bb0e7d177e36f87750dba19bc24684f51de219a22b6c5b7057d0ce619c8351130e158e315860d0ac50ce61a886110e3a18ac1718f3511da16dc1b985e9091626643278489132215b448685df0dda36b44b6833904b23cf44cf909d9cd2268a19cc33906d13ca627f898a8e3b18ac2b146d78c220b8c794456385c60dcc2b186550dae1c7284dc259057d426680d82be8cfb148433e8e3a8e17147c1d1870aa12f1c248495095816a14145d950458c22411272bc35b1cae3f9a849c191094542462cd8c858c3e321238ec5630905159624585648daf1d742b48d750dad139e38e84e6a1171844845428f8406272c21e828e9ec336e47524f29864e04641a982fa89cf139c7d845659e52157c2b28f610ca50be636882f8a11f13f482c866089471844251456b8ad61c64784508d85ca0c440848d709bd7147c6f58ea4a1170c9c16f83611df540c61e5839a953b134c3088a9c8adb0c9c1b982e30c4a19342ef856d206142261ab833ca10f00a40c1412f8a0604ba842cdb91b85420e18a863ea10316bc7b0507f84b23d8a7d8cfb1068941f632682511f6f100c7db4e698c2239a283dc569068941e611d821a9e53191c3a187450eda1d8c7944e9d8e7a35cc717408d811a) (q (ReplayFast.packedGroup 6 0x3c2419d84010e1621f6772896090e324bc79f89288fb33884367455d8fb221f42d8819b08de06cc30f893310e213e42ae836d1d4a3a843b2872d1232248c734847b122d21c643e8871036524ce43e81b30b620df42ae487190e23a9243ec925036637843b887371bda268a438c75d1ab221966f0891e8fb325240d987d90fbb0df448847d98b6215763128f611b7d0ca66ac8de0860f165c1be836309050c064388de110f9066e4c3819b11c606cc7b08de1123509de7b0824f8b6241da0cdc987126621940d9858f08de17cc2ae836d0fb21f744c0891b127e13e427e8e6d1d4225c4444835106020c1c45a88391e7e38e44b184f11d0e1d943b38405012e1be43508ef303362ca4586819904ee054c194852b049d15762378981127e13e427e897111123cfc6de8f370706258c1d98365116a13c42ae883890cb06cc2c7860b10ca376c4c2486590ca24fc499c2e1123521960be88651111198678b8dd907761dbc26387251d1d17e62a78f168bdb187c2f785ed1dba11ea237c1b30bf211bc499895b0c4a19842d785b112e23cfc47149cf88121c2a4adc5f108de392c49986251d3606cc4ad8996934b389423b49698e323a4a499c5f91266257e0be8949129b0b844924933930e11bc2fc862503662664492893312f616bc6e690009267189479f893311da268c47c86691b9237b23accd730d9911be2378759124924e671e8e688cc33d843304759836611bc4ad892288df24e43ac846f0366258c7268980927311bc17085f902fa24fa3acc98708df1894237893912da26643ac85a9134524e623782e1129205f42fc493386fa23b2237c2e10bf218940d9860b126611bc0be82e1127511be2c7860b07461b3c76987650eba0df437c8d590cc2159c2d7842108de05f449e902911a924ce3128e9b0b1e0b844b386cf1da61d943ae836d0df235644a186611d42159c45c8df3107924b61708932922b0b8449645f99272245482c85f8927325342fc8939133117e64a688930bf2249249cc94d122a06cc30587710ede1cb4384893912d226942a7895e934b26cc4e7859d08fe13bc20684d3091238242204969874639a476589ce92731dc43968915129a12a40d9909d1271257e3b787250ee21cb42b2875b127125360d9894d12b73d846fb494d8366163c312860b129a3b4a404c38106fa20224a6c89106fe248a46bc5af0b62235a49cc96d1b5a2642490c4130db1209e1708826922b261c44486250366182c2c78ed310cb0dfc48d48619a7206945e0483f86ea0d022b7cced175a0a84666426b8ade09aa418c0f31e7512961d1858f1de6403432a81951eaa389c25247f384ba1fca40ac59f1b3a100478447f5893e2ffa3f9c59f06ca3d023f8ce651c6d129624583a30949178e1bb8dbf0bc63ec237dc48b1ef51b9e77b8dfb1ad506ce0d9861f13051b06814850d1acd194e1a68d991e8207e4207433b9eaa36cc36741b38df60cec36085b10c4a1b9c30f860b0bde17b433189450fe21b3c32b865312d237fc750825d06da10dc6df89770ede1d34384899502fa36b4447898d212606ca3f8c75d1ab2378449046638b6209541bb835b0cc6362a39ece770d9d1c2e2ce8d908d83187c3f8433b8c3e268449c833b06da1b9c30f870b0d821fcc4a38d8b0eba356439e47f39bb21db43368d8b12891c2e1b686e70c3e0e0c312860b0bde1c2c4ce85a91bb61654447908f0fe51c2e2cb8ddb13390cee49c86e70c3e182c2f9833b0e1620543fa8e6d06a2195c3ae8d591bb226723fac60b0bde257c6ed85950b2e25342db87f4902b1b9c30f870b0e7a1db43368e631b161b3c2f7884b10c2416c40a473d8c4a182c6ec8dbf0ad2395c432470b8dce182c3858dd91d6e1db219dc61f0676267237dc61f107d1b0637d8830867724e431286e70c3e17cc19d874d0d8239b41a8873d0c4a182c32b875d1ab241bc44746c18c3e1bec4a2433b8676187c4bb433b8b5224e4312861f0be20cec360837906fe265472589150dce187c30585f31d4239b46ff8969117620fc1a88653012e3dfc3b381a91d311b0649c861f06762654447847d20510cee31286e70c3e182c2f98e9b09fa0cec736835112b6195a19dc61f128a18943738e9b09fa148430f860b12b6122c32386530cae158419d86c10cde3c224adc47d0eba1c6478484011bc6223a49cc61f11d122be3138e7d0e8d1fd64ad8d6d115d1fce45d899520b625a23f8c01512711cf60be89948e17187c4ce46fb8686248236bc20d0dad1b9e30f899e8d9b16bc27c86608d7713d4373873c8b57101c2d5469987463502135c26b084d19e61f783d08b671b1c11782310c7d16ae2d7871a8abf1894330454984c22a7229fcdb90d9d14f626481bb08c900a60128029031514be1108e06884b1a6435d8f5287ef01ec05b43b3850e1a0a17cc3f5007e0124076818884ef10142cc8097084a0f7c77942738b3a11fc2eb42718aca0e8c37d4015934e0054422425385f21d8a127c42516a6388c2e880e7163502ae1318eb4802b269405583b31b26252c00a88c106ca167c12e8f4103d6080c6c089a10cf2153c29788ef0e521c9c6f64015815625bc2ca8d9312960ecc30687f70fe61fd43f8862b06c619543b2872d0df21b0c39b827712fa11f42da827311de00541fb89a0802b098c04b86510a46166c30f8d910802) (ReplayFast.packedGroup 6 0x21fe0b081dc90fb0bd452e487b8a46149c1418871847a081a41fca5f0a562a9a40cc5830a4615d429283f3088e0eda40ac44d019d1fce0858ff68fbf12fc23147dd87f6194a3bbc35f06c61dda3edc48d1e551f662f585f10e4d1e8e6a88bc108a2352a3c1c54d20e51d5e2da804f009210246f8455f8b5e157a39ac03d20311cce2d181fb1b491c9e025804f099d1bee2d28dee8def1f6c3ef80768dd7348c602849f1a551b664de84c88bbb16c42ee45698ad209d22efc59706c61952270c18f16590d1627a848d0bbe13841a2876d0ad219a2359c48d1c6119861f683d08ac300243278583083240da214c255107d108e21485610845194e291855a86530ca43ae45dd9b62194c2ee8d628ca736fc2ec8db0867b0d6419e461f8c623db230dc241040d182e0048311061a08fc75f45f3891a13d43178e908bdb101c375456586ca0b9476c8fdd1ccd139675584e484af0d9412b4555810e07222a9c009007a00ec187452f8012019c01e803b00ca3ae212bc00905ca418c12b44d792820d0c48e44b392920d0c49244a7808a14ba1d0c3a10aa614b2237c39d0649109e2cf86f68843163c37d43258b3a11fc20684ef08810c5e3ec856484ef0d6c42242578ca63a82106c629096506ce0db83248013002404ac015124d00262f8820d062e392c004809503370dfc48b40958012095c0d9858f08de08342f883171c96140c3058ddb0c3e26ba004c2570366163c0cd846f062e141431282ef0c160e8c36787650ec61d7439686f90e121c946ac85650c3639a42a98555006a09dc04a8dbf0ace109c21080e108ea388c38080090d6607bc6f98782812b066c23783170366095c36787650e5a39a43b386a1012a17cc1b683790352251c7508e6d06a222f46ab884084ef135c3208155094d025612b819b08de0c5c282820d0c4a025420982770d9e1d746ac824f11c109de10680950826095c0d9846f0be20c5c72585050c4a09dc478409584ae06cc2c7820d0be20c5c72586250c163a943ae8d59049e02544798ddb06fe233204ac625062e095c0d9846f0be208342768ea50eba356412787630e121d9437c872d0336163c72585050c160e8c2b2861b1cd2154c2aa80351032045c3d180950852108404b85671b7e0db41bc88db1d4222f204ac19d1c46034c0e7809501b63cec73c85111599045e26b8117094d09c66008b2e84af066c0d9825704e207844d14271862e09ae1bf892484af11bc10685f1062e392c28189b1136609c41bf892a83c324e46ec407d8df21cb42c7851f0746100c2b885650c36109c0f0826b0aaa01f40f786b304ad16462a7873e862f0c5c2c885f1041a05f4209844d033606cc72585ed1d4a1d9439687270cc2104c73488410db2198c06388ea8e4f251c734893a8cc324ec41a887d0cc6237a2f6c95f0419164618b81b308de066c10685f11c9617b430f859112f625e47528e211cd1187e0d9896d12d63a9413885e9122d16461068591134609c40be8e0c8b23066c0d983a30b2216bc324851f1d4a1d9439686f90ae239a430d826b03d622f43f9894705c2248a2f6c5ed1d4a1d94396861f09fe263c73489648c3f25cc2f189608bdb25ec27f8990894b0ddc3ee4317894a08340cd81b30be2224c44584d3062e392c44244a5841a066c0d985f30be212941b688930bda0b841be886f1122220c2f48e6d06a238e22f6c87f0c3e1b3c2f6461f8eca1cb473485ed9c9621ea2f4c7650ec61cdc392906d06320592252c89104e306cc2a786250c1617c42f58660841b11bc0d9820d09fa12942f4827113311296237820d09fa12944cc45e988de083427e88e6894b083423784fd0bda066c31284a50bd216a44cb45ed86fe247a2f4cdbf0eda19b43678966894b11bc106850509fa17b44ba420d841a129444645e389a60c5a252c20d10f2066c245820d0c4a19240d9860b11263a946f587630eba22443928d590a9e187a138c62504ed0836138820d06770b8448f427184e20834170846f09f224640cd84a505c23cfc19d8916894b06cc0cd848b1d4a1d7438c8d591aea12942aec2e1119512962d885e2862f0e8c3678e891af509c64a6820d862e26641068317134508362ae83170bd2066c23784f50366153c10688f5137e3cdc79f83651362230c42e8591012e09c2106c46f09f2066c245897b094a06cc2a7860b0e4e1ccc13183831142083445747338e4e06cc2a7819b0c4a147c305863d115e1d443a78ec11ab2376418f88d28e4f16a40d9854f0336189428f860b0be217ac26884c70776151c39987350e6e3b043b7875712da3cfc469861f8c4a420c6ec44a58366153c0cd860b0be217ac25245e9833611bc27a84f9091606cc30585f10bd623744a989571e7e253c4a3854f094b39a472d872909a21c9c2f484c6862f15740cd846f0c4a19240d9860b062e129424584f909ea37ac4a381b31d4a1d8c39287650e6e1cb42c7819b0c4a182c2f885eb0a9e376c734873f20da18f41dd831f09a2131c43888c8894b250c18bc55d033606cc252861f1e6e0d441b28e3911721d943b1872d0e6e247c18b89968c3f157447384a58366066c3058ea50eca1be4494861f094a205a30fc46f09f224a430f88e0862f16a418b461f925206cc0cd8ea50eba1c6430f85ef0b6a205423d88de925306cc0cd8ea50eba1c6423784f90bde))) (q (ReplayFast.packedGroup 6 0xcc29185270626082c53382690ef5001e025800714b200f43f9400782421a3c0118a77014a2a8c16681050096004c542815500660bd408d800700221fcc33980390d6227b413681ee8047012c0098a8502aa04544d98a5905ea046c07f80230fe50b360098a8501ce039453b826f95022912090c0a515461ad409080b181ce036c0588a771402299c11bc23704430ab46ea412180660294551810500262a140aa873b008a299c0098a850a4604841898a5905ea1de2090c1150c0a17bc6c0830e820b0f541f283d913fe2a92081c939155502966278013150a055408a80a501c6037406b8a7713da28044d98039076601243f982f1155228ac33c81a3067102960098a8502aa075c0098a8513ae147435486ab0d92029452c810505de040a082c013150a04544d98a77045e055401985230a4e14947d7820b06260824555826914ce01d421d82c915420a841e7845d1401040e0098a85022a14744eb80a514b226cc53b822f0d521b4c353868d02aa00cc08d81210656001c0808105020618ac308867714561d0c26a88d30ea218f2052c6a90da61a9c358868d02aa00cc11582f50a6a046c195800700220414081862b0c2219dc0f781f30cf6164c39483a0804701940e0813e8027004c2868aa68027029453b88cd14ce00cc02280130d6202c411181bd148a054c551802304422a6413782a114020a6c33b8701038a39ac226847484df008c36342218446011414f86c6838f03c40b68e28814b029452281bd8a222a9a052c0a5140206f44f6807b00261ac44668a6701620114011867f0066054c4af818f14b2088433b86a903a6069454c819d165e39d451541bd8766149c291828514b2233453380130d622a4466b82690d05029600986b1119a299c058868d009209bc52c81bd148a054c0e3803900fe371407f80a515220bdc0c8811a838f00cc4668a6700261ac4058826f14b208840118045037a29140a986770d52077c4f6818f038e2a44166826903de0bbc1b3834715322aa40d481d2859b296411080ed04860b6c785829b15321afc19086c5145509be02482430026148c293803d1f42081c14282ff05de09a44f68a91032a3d140a587f3145506f60db81bc838f09bc66b41bd82da3c9a058caa30a46149c07380db01c229dc50089ed014a0a144d88a9114b209a466b402387aa071a009c8cd0d2e00cc5338045004628ac0a58a5d059a19cc00983991545004e0098a67004628ac0a58a5d0066011434b82cd0ce6034c08081bd0536034c34b86f107f20fb41fd8aa515422aac67284af0a8a067405883c7102a2802009ca67004628ac0a58a5d0066011434b82cd0ce6034c1cc801315450e6607380e514ee2914109c2431d7d004e34b8023059a28ac53386b90de206f41fc83ed07f62a945508aab095e084c2a28013078906f653380231456052c52e8033008a1a5c1668673020217dc30285fd0bde06f45528fb507322a847a68ce50642067454c8b2f14ee038c5a941bd94ce008c515814b14ba00cc0228697059a19cc0de810102961d0409a832115322cbc53b80e30a2a2912166ca2b0a4a0f540e382cd15560f7455083cf07a211742548aa9140206b43a042cd848e1f720e3c52314bd06f633c8aa88047008c3628a7680470b3454c816314ce0114019857b0b0a14941638223037a0afc0e38145027e008c66687df00de030c07580ef079e29145518aa102a63ef23efc163059a2a642c2857b058e06f415f81c7028a04fc0118ccd14ce088c02280330a461f7c52281531a811f7e0b182cd153216142bd82c7037a0afc0e3813f0046032c0a28ccd14ce088c02280330bee1f7c5528d8902ae117433983e515451f7e2bd85830a2a1f7a666c5f701a6039c07180cb1546291422e85151b1106f61668a99199a034c06f80e301b227b45228a0100fe06f40644ccd94ce088c66682cd1532299c02280330a46348c6a0c67307aa234c8088aaa9a47058c0a98fc5148933360b1806d0669297e8088a608d8b090c78d42cd82c6299c166829f1fa629da166ca670d8a297c53b8223199a2a8c07382cc999b299c52f8a770446011401985cf1556234c666867301c6313a666c153189f14645224a5f8486058c53380450066174452f8aab207e089c55281570ce6313c2ea8aa2989f039407080db148a27b450081bb1b092976111822714ba29da33cc4a90a4a12b42588aa50cf22a82597cb2f1402300607682af855e40225a9cd8d14892cbe0d68aa8961b0114113867295031744555863b0a2e2a9235fc04514b23f840ef86be94ff153c5554a5f91a629762e88aaa91a70f5446983dd13ff12fc55049b38c0a17bc43d830d1e5d26c603f8f90814b01fc052495f90f621c45488269032602624adc37311a9255e06b80e313fd253e024894e92a72324026857b0b0a0e0c70188c8929f00ec2938525010e0424017494d868e0d9a49cc527189d24ce0e1813e92572a0451f81911fd23e7450849298a462e52478c8f1148d23d647a83e907ce2ada47acf21158523ce29185251f4d23c651d854514a1237620e83b691b701cc7d448d387c60fa455248cd8a4e3e52464c17502f2371213bc94b04ee269a461c2bf07150dbe4a5836f124d09161fe82450ca521c6291852710e122be4f48a91083e2a4a450c2371ba90b3e11780e3059d12fe29284bf07a1) (q (ReplayFast.packedGroup 6 0x27c08280050126089c04d809f015e015c029821f0a46149c4668a0f13c6294c7d0820705de09a40c7822c8127026c002805700a6087c04f80af0a46149c51280931f42081c17782ff04d22a5c0c8811b13f208b67a2901e8237027c00281058126148c2938285119a298a04dc005013e3f54049c8cd14a5001604f8fdd000a041455780af000e0e644798ab701ca2b0c29185251fde287c019843b0d520edc21e809313e5001600385230a4a2374003839911e602bc1168399000e23cc47a809f020a001404d811b1fba286a08dc8f31fba28742278a2281370e6400388f311ea027c0828279015e056c29185250066016433b87050d52024c7ec800711e627c44f7901513ed024e057818f03ad001613c80af02b60c8c00388f3007e148c2928fa9076e0184039843d1fb60bd433980590cfe1c142388aad13e2046c0c7809b0126001450184af0fe628ba17ac033006a00c41d089da84f3233417a422d81a608847ed807f207104164948006813f001c1cc85230a4a041404f822d1fb227e2116c0070732041404f85230a4a0edc21e89f30c76279a082c5850a4615d4293821f020a08c4119822d044e29c452a8a65040e21ec7e74105843e149c5478225043229ba04fc0af04f2001c1cc88f311ea027c08280af01ba00c40038523172a0eac55a4105815e001c0c781051449027e0578007013e0f1c0c7810514210f1e003839911e6027c05780dd006209e447a8929150e0eae0238e16813f001c04f863b020a287a08dcf431439027e0578279000e0e6447988f5125218ec5578233015e063c06e8031000e011c21d8681006219cc34685230a4e14947d483b700ea107404d809f001609a408d820710f90e660038fbb07310e864f08fd513cd0e6605781cb0a350ce61f284710e261362189c1d7059313ec16442f981c603744f242f782b6053451842f5808e0114534412982522ac213cc15b02b22a22110c0e51ff102be0038221015e03ac46d8f5a815f02bc11085111409088605780070a4614944fe903d1f76253c5288a4907ce282c13c89df01c20b34110815502ae28fc17c8a4a8443088451c82371476077c528822d006a00fc11b8a3b01da01242938525010e1fcc0178a2701fe14c419082af14850b362bd85750bad03a65218a39046e28ec0ef80ff00fe03a450585850c0a17bc5138321076614cc5208311069e1a2c35782f719ae046c1ab88fa84f3406c21e8a4c844329441108a3f14e618ec525422194a23eec52485230a4e08fc7d08fd5040e0bbc17f8a0b14e6292c0ab8a4d044210f480d42218066290413483e70b0a15d44ef829501c206547a28b0d044228ea105cabd08a22ad20f9c57b0b0611a2094cabf095e28ca090c10312e502be05780070af6160c090812903e602041d58469137a040c2fb81f3026a180c003857b0b0602bc04083ab08d226f42678a15007e082c00389bd14e607ba137cac5156212c4519420b8af6160c05784690ffa28845628ab9146606b43a088970d3606e44648689153e254435b8377012907ce00381f310323ea20f9c0af000e15ec2c188f308d226f40f9810382062aec2288ab283e7001c53989bd0c0617dc26381bd12e607be56081ef095612b451641ef955e12c451841bd82c2408a094c121008202bc00385f70af6160c3018523149e282c019812908d229244de80db08a6291c6d08a731496131c0ab84ab136e26e44dd858f0c2a3a943b2872d0a5a154471141358096042c04c412991e62932090c007020b04247d48073024d040e2298455155902961f784be800f2a9c05280070a1a2a8a003c007155102c60248ece80470a4c1b540118a4a1982003c0e5000e2864084816b154a056c01181d50d521b4c05882ef00223f7454240b1800e04a450c4023800e286401d81a3034e28ac500801380961fca008c15b0a4e004410f82250432299a008c00714320424195863b155624e4533831d063228ac54c815f1265001e0038a99037a2914553802314ee038c0098a85016227b40828155155206a40ea86a90da6142413c8aa514ce18ec08140078022001c0de8a4503222a440118a7701c6004c54280b113da0554090872b01fe042c5548a2b034619e47004121804629dc0de8a4501c6004c5428155033a070c0ea8a2b15521a9408086790d2a403a058c011000e2a9c0c780a58a222912011c011000e004c542802313da063c137402380262a145408011000e29140c883b3152100460098a85022a08bc1158a7713662962003c0a51546004c5428155000e28ac080802313da041408d868f00221ad4058410580262a14291852705de0bd41798a5915220a2c1054023800e28ac08080a51546004c5428155022a15ec2ba80e10022046c17782f514b226cc7d785d6802304040218aa300262a140aa80330a4a1a2c34786950e760f5453083d915420f442548135063a24e45334007814a2a8c0098a8502aa045401986050bde012c08281210d1e0b340038a01008219cc358802314b20c3c17a811b01fe00440f781f3013227b41368a77103e174453f40998a4e149401c8ee88047029455182cd006604140098a8502aa001c50080410ce619fc090868f009604542bd85230aea149c292803d1366008c177811b01fe002c017808113da0264134861b0bad008e0098115136629dc0208a8502aa) (ReplayFast.packedGroup 6 0x367c221851b0b4a0ada158c4791cba11943708f50855f0da41b58349055b002418742ab85562d241ed8b4285570f641f28b4484f300144f5841f1535032e0768e7901961024155426f996e206a136c03101aa19aa129c9c10b8108b606385b9070639ea110c4ff0a0a2272108c03300622b8209bc69d026d083e15182a119a500ae5cc8b91053e2ec2013c0270056062a096c1c31ce901a60408f471e75019e0a8813280cb036c22880bc80c70c6c7f9403f8c2e39947844015802a04b201ec6c30eca196200ac211002900ee2c4844480372e7c1508cbe802b1e9c0338065066e0054031801b00d21fb432386190f4200f42a686f7042e1fa43d98627007600fc16f83270cfa083c660849d17cd00f601e87e5002a1e8400d8067042e1fa43d98327044100f601e803f04d908861078caa82cb16d423e8f7080fb0ddc12a85dc80a3185c27c87f0807316646f94015802a1fb4306822d044200e43de82e10fa208443d68d6506be07b419382df04a500e611087ed045a005403e81650f62398c3b2805100721ed2028c72d1cd21f0a01cc60d007200fc2b587b900a20c943df416580fa088411687ed04221e946b287650e5a18743e1407d845a1fb4032806300ce01a403e877700fa08443f6822d06c60054170877c80fb005432487ed0c4a08b4110851f04de0b84306829b1c721d943b1872d02ca09e43a2848709160ab410887d3055e1f342d7807d1c961f2a157c039007e15ac3e58e69128d0ab63f680150c4a088428f8649045a09bc3d34279864608843f680151c721d8c38487650e5a1924312822d0a3e09bc2cb860d007200fc2f382dd062a154c24185af0f5615ac78787a882cb08843f680151c721d8c39286490c4a08b428f826f0c1a059432082790e8a0b7415685530f5d0ab60328067066909e6032803b007e019c24d8499066a2fd2137cd6506be0c9c16f905084430ab413788010f4e09e43b18725002a1fb43068625055e088432042af8fda08b41af806700ca0ab419982790ec609bc00a860d0c4a192401f87c30da20c9c16f8f6b05f6127c54142ad807a00fc10882ad0b361b2a156c7ff0f820d0c3ea42798fda08b42cb860d04f109be3f6822d0b2e183475387ed045a165c306826f04f319541a883090fda183411685970caa0194031806700d21dda137c27904de1f9213cc7630e4a1d9439b80150fda376430686250c7e1d1c18c87b284df00f401f854d04db166c2a0422d9c561e62110c3270f650846172852e83e3166c2a141df98ee341c0d18c3c82e305645fc4131877e36d2096c12d0f8e0d0c3d9412d80ca018c03380690ded005600a87c482371cf43ad410583460662074c04d009216242bf82c4818702bc3c784ff0f1902be28185050ff9026e04d859d013619d42cd80af020a31740228c3301d2026c2cd88a51856030c57c841f0f361fe4136852b1876171c6324105808a30cc074809b0b36229461580c315f219d41f685cd0b8a0e4461d8c6518ae09b4295879c81d3167c04d40c38136167c020846116e502c616481d4815f315c1f58390813701045b98045186619d451b8a35013601bc05782b30572030c723858a815f026c0368045043630ca04dc675008a30cc04d8a3700822dcc0578a35072a0ac2057c0cd004e009481983ce813701045b98045186619d451b8a3505660ab415c82b10b1640144e085d6812723bc03fc37911a90156328836680a709f474f405189f21082008c0510a3200440298005073a160c2ba844120362ae406d8a0480a71444028c0110026014402980d30a46149c03f8a4901b6039c4fe8a3d00aa253c14282af01d101fe00880130872293202ac0390a4e1494058401180fe004c00880550a2a141c526405581c2004c28b8a48802317dc30184cb00fe004c0088093013602bc02a8a270a1e28ca057ca4b0a1e2afa04dc005073a160c2ba850d0891015606f80d50026014402a80050a4614644fe8a3d148e174c11b838f095e23c41e289af139a1bbc1d1871109b1024e008807f01aa0384009857b0b06292450181b708c6034c72f401180fe035407080050a4a004481d8a2f14062adc55e8abb095a253c4e18a1c80ff004c4ef851113e9004e02a80dd01ae024c03f8fdb13b2174c11b89f913c602bc4f785450026277400280af13de0e3c4a789db13ee068c258869f0e81004e06e807f01263f6c2e989f901ae276411b89e3015e27bc2a28013000a148c01e88070a56278203fc0e50136001429380930a460a1452d807f0a56174455e407f81ca149c0498523050a026c52d8221046e29ac0ef8049007201fc6e280ff020a2a6c08d86af025a04d4517412d80a2014c06983210a65046e0ef805303e209a47c841058126026c11080d3055d026e06b809b0a1a281204dc09b015f1174057409b812610e40248135007201fc6e280ff0ba604145198ac50346026a082c5f70c0604d426780930092160c276803900fe371411b8df502ea02540828a6d158e151455841058a4e024c2918285000a0e744a38105107e2b1a082c523126e27344e983730c620b8c1a240af8a4a0cb204fc2110261026e096805100aa0014226845d04de2ac4099838f0d361bd41e0409381c603944ab82f914f201fc0b88a7a800f0f7439d4005800e29cc00385230a4a40f4002405793e2063c50e4005800a))))) (q (q (q (ReplayFast.packedGroup 6 0x30c2388c2a1161d0a061408d828e1f35445a8841f1a8914c6387853110a213fc42c470f90be218c279885289f713ec0ea46fba0361bec23046f181fa1bc210ec457043a0b9c18546f782a62fea0f3c02503ce1d2a37ac1090315115622a8d468c7f0da41b3828b055918b63168b88856b0ad43a940d581be035206bc63f01ad1016202803e88ab11545dd46f19f5a01da1abc35706b622fa377c0e101ce036c56846c582f219e6175802e8cc31bbc64942818b4a0a042c5463f81c618fa107c6790cc100ae107802b0d8a33ca089c1830226359a377cb39031e302a369c6ef0da62b940c98bec8ddf31b457e819517a51aee47f8905068623f2316c62d0d762dd2370c4951b951af60a786bc8da7063c0c88b14807715e401d46b58da631ca321c6b50c851abe3578b5e8da72c6c0c78bee888315d42c184408d930d1c1b446c5855232e2259c4b3130d1afe22c830c8d7b0c7400544b1949e28fc5238a27147623c4258831d12690fd61fa850a8d77068c5e146b980de01ac26f40b797ee063c592407b80f602da144c2891c65082e1058a088d6f202c441835b11251ad657a8b37031e3022358cfbf103519ee204901a86a72bdc0c78bcc81cb08f4072420f841e00aa08fc35306c22522050c0a10146047a14bc5750b0a0a5a14ac5750b0a0a52322c67b0c8a2f7233dcb3303260644578464596762c1a321cc8f17c2065458540ed8cf603b22ecc6430bb21912357c18f15b90c864558d9311590a3661e8cfd064232f2087c28d021d1a9e2bb86bc8b33319c65185991932151447540b7816e0a841518cd08d3f32845c0845519311a76023804500822e3a34bc033006e00c457640dd81ba1a5a076c0ed178a053c5ea421b843e086c19540dd81c6037234bc0dd01ce037c582467d98de31d40d78c1a8ce719f4339468d86360c84662427f851a09fc0fa84150b151a06021868c8cf3038c33c46618cc219e2189c0e3062519ee0a9867a8cfb1a0433e81a71875198607386608d1f09b434280ba8d1b01140208b648d172e7c0d08b688d0f01045b846818cfa2d9a0b8c5c502e1052e03d8ce681db05540a9814b1839039602480ec81ab03540708b9681bb1a0406e80e516311a0657e80e118e1035e06b8b7701aa2bf2003ccf9000e33d233ec19f03462e6a33dc159029a2f1a33ccc47186e2e5a33ac23d04860ab2339cb77183606b463a40d781ba035c568461f82a6187a330c0d9170119661ec8d4887d7013c1f580768c7f036406f8acc8c5b069c0cf8c648c4f069c0cf8bce8c43067c57c461f82ae052c611461d829a056c5e54007808e001a2fec29f05462d5a2f4c00d11dd179e2ba8583088908ae1158cdd045232c2115c22b045e32ba195c32b0bce08c41118cc68bcf0cac65a822719c10cae1128233045e32ea031c14b0636018c34e832a80170a8400545dd95ae2b2c56c8adf136a2b6a2e9c40b1b81138e24684f709c5168e12c85230b46162a2e6cd751ab20b8c1b9861e8b8f1dac6f0420584fe079410245c582ae056c0ae8bd48b8310f479d43a787be0e9c23845999702319c1508c708b2718c4316862f126903b607680768aab15540c5404d809a08ec03b42f582b20bd22b8c19503262f7a298c4f509f2213a270c4e11606320c0ca8bd889c313840c885308ac70df440b4561966a301c0c78c8c8aa73494603849f1a590e062a988c5070221d22a9c37d06fe21aa182cd7d03d1005e00b830503150ad615a8e450b1515462da84c489c313845ff4543845e385a1a0c25506ee0d0225fc417097d14d6592819318f514ce6808d1d06323322298cbd903262baa297c19515fd12961208247055910964b4875c8607096c18142dd81ea09fc04ec0830139027e07286410c7a0b74702400d894a256c465400b8446109434380b70016003404f452d88a602f221cc4131ad210e479a452b972a0ac228fce411fd63fea01ec59506c600f46b04423812e1be43618ba508451476018803716822c8c31d8b3e806b00c401a803700662f94571843d17c51456040818280d301ac034450f8436087403a802d079d005600a87f289b300544a944d5802a232225fc0150ac112be00a8562894f0054778449d802a3b5224dc0151391126600a8e4e82f700540bd4491802a1d7a19fc015067d116600a8458886b005421a4189802a0622233c0151f45117600a8f18882b005420a440f802a103a205c0150815112600a8d96805f00540174077802a01da21dc6510c9e061a1f6c5b107d9108614a825f04ba060a20dc08f08350fee2c7860f1d4a17a46ed42c184c63b4404382c4818f16d423e8de3018e162416082c51c6a0b4c16a83c91afe07641fcc13b0391045e308811687ef00d425343ed8c5e1aea1cac587072902ae32880aa80ff0e0403f43dd8c223b2a1ebc6171d6d0f362489030878f03541fb43c580123af21e0c00907ad0c2e004830a86230024188430d80120c321dfc0090c41026e021809a875706dc7c243a1801231621ccc60f1e1d0e562bc8466872316d41e6435f8c8e15c21a2c6491f6d0cde004908c86670e0484a430f8aee3b22184c6131dd50bee3278e1a85f300246b842f5845e3e5a137c26f06c60d8445442df8652396216ec15b02b21902164c1a503422dca15cc04f009232845c3845119390ace725840d1b5a271438783ed07de) (q (ReplayFast.packedGroup 6 0x17362da8e410ad6375c230437382fa239a194c37306522194468432991ce0ca477c455d8eba356448e8de111c913ce1b0890e884b0d8c45c440791da0df449243ed8eb217b21bbcea513290d066af8ee712c50bee17d855d05f6018c1a0837712fa264c325866f0ece3a944d085651e0e23021bbc2fb00c60d041bb83ed116625cc1b1842487db101c32b85af06c61c6c45b43779d420db41c1837709f2176c333437792e60fb447042fb80c60ddc03182fb02fa266a17dc06309e60bec2e6861582fa262a2e6cdc30eda19b40be88b91dee2602279c34100c605f4750836d0aca262c4ba89950c5e13fc2c786151da51096782848d0c5e13d4212434180c613cc1a0855d934e26442d5897a89e7018c1a084f306c2240c48789071ba217ca279c063068215744be890f09e6264a2aec657120618f44b9434186820ddc223c36102fa24221a0c34106ef05f44cc434182fa0bec4cd817d06ee0d021b9c76d0cda357c4b343419b86262a17dc17d12e909562ca896082f7364c48d407d8cde1dcc2af40638966025412a847d00fa018c81482b280c70acc1718625033a05940bd83bb127639643b1875d0e121b8c3928d59127e250424488d51e62134c08d84a320ba08cc03184b685670acc4a0407d84aa11f403e902906e501f603e82fb125a0d041a188ce80fb05ec03e855c86e7173417dc7db067505ee23e84650b6a13bc17d817b04b63a3203ec35b00fa198c2ca896280c7046403142e38c2e24fa159c7db1285095612a82b3134e26644c889bf12f63e0435942b384aa0acc171895d12b2255413b87e885c7250c4a085ab12790ace04a835b05c61f6c4b982b312390b8e12a833a856713e417183730cb5095625982550566252c3ba84470f4a250449e893b06da18bc30684ff0b2a3b4a3d2c5b706a23b8c1ab4447928224ec3ee893c881b13fc36f42b384aa10344a582b31281103612a894b1276250420687df0c2e1e9416f8910881b2364489860d05bd0ace2ce840d09de0acc23f844714ea24f427f87a28fbf165446b87df1279095612a89930b9b0b8448e4255812a09542e687758b6e193c2ce8e4b081a13bc23f82fb0c0636bc22382611d3e016c0bd45cd8b9a13fc1ad86de8b9b0d6c4b085951abe1d943b1875d0e5a1c242e689150eea1d7c244839902360f7400489310a9a0e748394775922a185c82386548dbf157c1bbcdb91df1095612a837711ee0b84467437793260d061ad837706821b7c3ba862520b9095612a88e111de370c3b6866d1b16238a12ac25506b602542d886631132246a3f4c64b0cde1d9c77c403d849a00f23f2ce8909451f7e27f81be88370e5c20d476985a237f436e8daf20363604353456b8ad61da420844f3891a13cc718866f20c91f768428d5e81d313640ba83830e163e3c074840a8833106420b80e9005d18f630c85f287370e6c83983bb0a9a1cfa255c62f1c72163c3b287631efe1cdc392854f0b2212ac31e47d589d6162a3abc7571fad1f4e34180f31e761d5c16c47d186ce0da417381f905591f3627d8c748ae32d2c60a818f194115862b885608f971f2c65381591a311f2e67d8d19059e329a2b8c5711612064457947c784ca0bac0f4468f80821a3a3e2cbaf1a0e31446778ccf0d7b036435e47c38f6236da3e0c64f0aee15fc2068f488f7f187430f8bda8bcf00141ce85e68f7b00cc0188ae88aaf181443883108a1715642ab807687e70fcc28547b98aee15fc2eb47b580fe003444a47b382a2055c0ae8bc6859705440ab8bc8853f01140208b9284470a7c11182ca8f6315e42c085d68f5f011c0208b7e8c4f189c5b046219612188456f47ad976631540cf8c968deb020437a442d87720edc03a9002815b03d40568e9f08591eae653819118310dee40b880906f5168e2dc85a286f7203c1bd88288efb1df441947a98c1a3bb23b5c2610ed5135e26b897e8f4f0dcc410435d820e1b121acc595037d09be1378843117e0d74486435786b20d5c456836312910d66415881106b2210a11ec23d0da91e9646a8ec711d91e8612d802e8f3b193c6ef479b82ea3d040fc849c8f332e1c0d58c268ef316f43bc44fb97e2063c58e435386a63092154ce430d5e0aa427d46af8d5e2e123c7c8791b26220a19dc0950676250a27dcb1117d6063c63442cf859e038c27d477d904e219a388c711053e0a8c56747118e222b522fec5fd17d20a845ad477b8b7a15ca3bcc5c90b151dde2da846c842b0aec2db82151cdd1dae10a82be8ebf2464193890288cb012402784648eb70b641b542d585a60b5403b42d985ae0b6403b437986f22522241c59509051d462da8fed08c51d261a381c8817f16dc05f8ee08e8f167482f43cb8796104232bcdd10cae1d7438c8d590e911c7630b871d123d009601290868e8b114c2278b7e86eb3e241ba8c63033e2f023a1c853105e0b8441245e9848e40fa1b7c00d06de17a239ece1f08c91cee30684828d8b310c60f421d9d860872296c1750d8905c60a9817081b7036c29642b389de0aca136c04104d9088627c82208c3b054c30e44118b6a397200ac04900290f3620883cc80070544001409381263e240d481a318a50dd60d181a716e1024e4308ca680ff024c03f837512950a0604182808e570d1c31f472987de0f3a389c6511dad1826328834909aa182218cc31b0632) (ReplayFast.packedGroup 6 0x1c28885091f82018c264804f042215842e780dd1b5a167420e819d065e05cc01a80c12096142c5ca4035865e12f42b583090a6a008c1f289a4804714bc63b40078002173c2dd859d083a018c218843d010236b428885091f82001c025813d0382070c09a832f200e083c7b984731b3a3e3c0118299005e01bc036838d0ab614a401a8d071a022e7467f8453074d00d624384bd0aa5001e28480631b5a10c400085bb0b3a17ac264804f0052001c01a836709aa0a0201ac063000216ec28485eb1b5a13240278029000e0a647e085110862173c2ce84a9033a008c01a40298ca217d40144035865e05cc1f880810b3a1074051810f0e6a401c013874b01fe003c12c83cf089a1bbc1088133070a025400681d51905001e21e806f00da194c003843e8047047c087826e800f08140f8855a8003144400087470b3a018c23f850904e63f043d885b7000e0f8c01a84c91b52070c14f8d810045001e20e819d087a29d4155832f1b02143c1078006806b1d1c4de4007806a086c0b8807b0cee1aa4380847703aa052a000c511000e35e43a3841d033a07040e1847f0a120cbc12483e3137a0cac0b882bb000201942cc429f869e198a124c2730af615f40318007065e142423f8dad038607046bc813b00961d1c20e843d053e0dac1458f4b014640b412483bf00ee130c1ff429f8a120aac197832b02e2083c0ce829f0c9619344d28532853f0cbc15d826f04d20a7c25e86670ad20d842e6840719b10a7e22e829f00b2366c382847719ed001e2ce80070b6e14342eb40078a1a14440318747083a06746d685091f82132410889bd07c60aac53a820f0d020724197894d0656001c31987c508ee12f43808bf3006619da003c1c906da0cbc03184c9137a17ac83983bb033a0254003866706c2268c2fc899e800f0cac108845d000e11c22fec509099117366cd80330bfa1e7a0f3c1e70f621d2c6d1902e821f19440878df881b303640738ba883cf3a1422b81e6821f3ebc08744738ca2413a1f1c59d0f721112108c61d07c501963d780d70422326c33584730d0a17346488b87193a31d415180648d27062c31d83088cd3160c3e0464d991231dc31d8c8e8c7b2704264461f888615cc37d8f72892706e40da8493099517ae2f585f1099514b60dc852d1d5d0286221840b014117b6312809481ab025431283ec80073c3462080d51a2a010c00143ed888e02541f6875e897b18f422344938c0e124c2f644b9897a12e222ac61f08a918f63af84f90129187e2278453176d17363a2869e88e3309c63a8c8118d61af45c343e38c3e1efc0a88bc4855719a431e8d4f07c634f20a5c47118f501ee02380410b9a2ed431d8bb8800f07543548677008a010c6168c350c7630ba000c32b0d3a05c406e81d50d4a1aa43558685000219dc0a582ab000e01ec3264001806600c40008acb15de339c579466f95f6063c5e8464d8c9a10cc3498bbc82970f9c1f2864d1aaa052c5a7466987ca19a22e2cd81057511c664f863b194510ce5698b59031e2de20b8c1710b8a19ba099c6a50d561a543818133086611c462546ef81ce038c64346b3927a364c48c4029810200a2337c66f18f90c1618282928cdf05540ac8bda8c9b2b6c3268b828cd30f7c1f38d428c7b0f841f48d3e8c7318f4675445d806600dc608418b8c723222014c02908ba04f40c546679206243c27c89088cc70dbc270465b808601045b5464d831e2d72325c925123e246432b89268c6734046258ce90c662ea2297c52f17a918f66818c4d17561af4665446588ca230231ccc03031e2cc2319c6bd1991186608c84868c2b1eac69745f39902063c59545ed81020d3c0c545db864e24422e6c04700822e822c9c327122d15ae63e8bf9031e2c9a2b4c04500822e32029c0f300a610fa2aec5b71dc501f603e9060826318cc098425184a2193439c417b82f624fa279c5b111c1101e20389a689b30df448f411f823e23fc1ad890c895701240278776891b13cc4d34487920a0c9c48d422d845a237a232c8ab06fa229a194c32909f213d44b940d581aa1bbc59243c197f631fc0c78b2886533ca44ba4309963e1c5c63b43079f82191217dc3471c850b1e7c78414845b25bc1be891680c7018c17d8309045a11f42328329010a0f04183817d134e264445f896d1332025c27a848d167a3954203871f0cde36f479b86c30ee60b1c1a885691c5d0c1e4d38593060d0f06042856a860f0e0c1b6899111da16c40be899909ea1234334876f0eda1b8c6e78e5512da10441dd820d130d02162da84611c820212116c0630612002417d809508fa119418384d902ea36f41168f3702fa378c2e88351080210540f1863900320f0424384ab123e0dce4cb83fb13290c1e03182fb0612025423e846506520dcc18387db11c90c1e2c985b10fb622dc48e860d060d0dce23e84650652164c1b985b102fa109448f88b906fa165c39d432989aa0ca2255cf7d1df10ca62da865104ba0d942cf8dd70f350c2619482fb00c612ac0be85db065e19244c8890d124a26644768327091a13d46f08a8d06121dba255c329134d111e4848327123d0ca617d80630bb6025419484470fb6241a223c6191d8a17cc2ae4329888e176c3068615095605f419444ab82fa173447389970a4616b425589948bb70e0c7568dbd045a0dac1698d5d1cd9))) (q (ReplayFast.packedGroup 6 0x7bc08189bb136e26e41fd892e821f039c30284f103aa18fa073c0e703ce07d4002839d0bee15ec30185230aea149409a84cb0442107427785d720223ee481d806f05de3eac087829908ee0d9438281870d5a067403181d284433c4c79d421b843608cc1138a6484372a3c1128a6e81cf004c52480e714790816424885b074621520f6c297000a0e742c18575088a148c4578a57109620740f6881283f717dc30184c71fbe07bc41d415185ee05420fac00507be0f8455b41e79fde3fd20a5c14b149507562938525030210d20c9c005073a17740c789fa8207040c1108a0682a3292c0a88a26832301140218a28829727cc0c98a94821f00145178aad156e043c50e413d82161452093c01f00ba049a09bc4450dca175a099cb55032a2b32095c06100be194a08ec6370559043e2258f4f08d502de05b8c7a81ff04dc6ca40f38c02044404640db90ee0c9c43c40d98c56189444040d794fa277c5208195141503567d28a4c818316ec2e1847281630f641e18e9708e9028615186ae81130f9c1f2865880ab16d42eb855b00de0fc41ca40538c4a1cbc32040358cde30a2014cc0f031e325a011c5931201003e1c182631b6d000e48683271249000619780630006145c0da8fc30992008c00084c102fa409c1b3811f001d000603180010006145c0da84c9009e172c2df8029006a0d9c0ba8179069213541a58473072e00bc2e5836b05a20a0c1824035800606d403180010a2e132402785cb0b7e00d408f826f09aa3d5c296403580c600040018517036a008c0148fc3099217542df8d0501aa121c7fd83c9023a1baa014c0630002000c28b8023037206dc07b86831e7609f41438e41092617ec757811f01aa3412011c5110007000c00085d500c6008c183851b129a136c26e8edf0eb5008e00180010baa018c07986831e760a1c260851b1f82136c26e87d301ad000e00085d1000614240148d79006a05f408f83670316008c31d8642806b018c014813b027a012c28480030002172c2e885d50b7e00d402a83670eb60dac141827b02f20d2426a82d11b3a0c1424e802f08160e4c1cb83fe806b00a40e181c11af2018c09e804b000600042ea85bf09c200d40638469058e0dba014c50900c6132400180010b9617442df8fc102e6014c321802902fa047c3494053809e01541b3875b06d61d2426a83c905a20222014c5091f8205cc03184c9009e000c00085d10c8600d41e482d904de1a4a001c0010b9616fc03180f31e7614242778053009604d4014800280a700040798f3b00c616fc34182d70b963f042778509050e13240278173005201dc00183c901aa24aa001c0f30005002e1f283e71a2d000e0298f488003000403180031ad2361c0be8177023e0d9c00583071f8606d428b832f099226f4007cd050dd6121a005c3670b06130474387c11fae3844187806f00da1ee4399855a8007000403184a9033a002c0078fc3036e06d4050836b06ce0d2c2cf82931b02145c28c81d903b60cbc26487350d460cac06a89bd0556000a051c68d06323102050c00f036a3f0c005800100c6026428b832f0992341406a84871ff60f2479c86ea8133047c137807b84ba41aa007c00b0002018c7e084e70c8a01541b5894d06ce0d2c2cf82931dbe05d426a832f078212f42da847d093a146c06085d703ea137426d84ae801700040318099036e06d415b90351c82145c28c84c9009e002c1b3817500f626f4016877b195a09ca005c099036a018c0db90351c82145c264804f0a320adc0dc8001001605d47c7807a8017026415b859f036a06dc81a8e410a3203c404081b91bfa079c1978fc30a2e067408f9007001e035431c8cbd01b20a345ce8c3d0f66002a04cc00100c6067405086510146036c1a8836b129a0d2c14582691dbe135404c847d086e146c80d873c81330cbc04c822b012a192c3e584bd19ba31fc68580e306fa02c206dc0630002028c05080db01af0cbc30a84bd01ad036e0ba86510b6a1d5c042847d09aa167c12e8df90a361a4424e827f09b607ec2ad40d797f631fc0c88d04814704ac781806b1e7611fc28d40a18002018c0ce811f06ce1bd4803800f027a0cbc1b3811f1a0a03b46458d2f059e12f41348084813b30640ca8b50813302640ac86f6813331fc0aa8bdc80f726f4050400781ea0272000c063000e3f040be836700f600042da8439091e144449086c1038a198a03dc063000e3f040ce800102fa05dc08f807b06ce142419785110046121c04a875f0b5e026427086631c1a1aec2ae83410c32164c2ed83210eca284c83e40998da6062c3de819d03860714264865b137a09c41f0849f05ea2f5a03dc36709d6193c7438fd71e7640d404c82691b5e01ac7e5812b014614240b8807a81470e141b78cfc80f70e1404a800d19060b3c6714065883e0ce201ac32f0ac212f4011c30915ce008a003c4f10003018c0ce841d0b3a00042dd85cf000e179c032804b027a04ec6bc81c1038606d47cf80d701fa39042858dad0a120efc0b8803500aa0dac1b38349069609a46ce85d30de2130c149842f03c60f5434e869700f612f421980a3198619841118cda814711dc22986fd0d0a036c05c8711162500d601a856080cb00042e780070bce16ec2ce806300ca0dac1b38d9d1bae142480284c880f70cbc04a862507da17cc5fe40658002) (q (ReplayFast.packedGroup 6 0x25bc3068e590eba35d409980c182a20d940b9409b806a026c44a8141017b221c449840d1115026e01a84f109d63a1c04d836906ae037406080bd0a061b7c6948d2502562cd204dc005020a39ac72f8d9100d6166c7a180dd025e0d4404d85030ac104be05e86250a0a41bc36f87710ede26444b68987133e1cb4384872509120e647984105820a026c1a880dd0a061584506810309a622d41b18986820b037405e85050dbe04ba05ec8b312c225cc4b880970a0602f206ec97d12de2624460899309a6025c2808b4c806b0014278864f082616d4490816501ba00d427889210282406c2788413010e04141b481830212062c052c0a51111050643483631125041680d85b5020904962a6811a820b001443488891126221444580970bc6134c4478b310b3611ca05ec4d3169900d600284f102ca24842da84130c9e02f401a80dd8b3e19c41de85d705fa40ea01ac087203600d41b481830212158428180c1928225fc45b86e7132100d6278901b0826193c0bf80c106a209bc17c80350a06026e45b8363132100d6002844d006a158414d80ab141a04947a185cb0b86360404d851d02920374155832b0d8e388c67b40c189e2189420980c1000a140c4bf8965116e264477380970eca1d743b386f91ab21a84127819911ca06a40558dbf0b36159c01c898c81830014278817f2036104c226864f006a02ac2c6859b018226444b68987133e134c34c40c1837e16a44c7899d12d6178c4c240bd800a05941dd84130c9e269c4b7860d1cb21d746ba80bd0ce236bc13b8172817b183472c87670d421d8c37189891182264c05e80970c52122426984b706c6041205ec989041a264a01ac0051cf214dc03580d31e86050422e8561042215c404d86c9018202f415580351c4608c427d867c82e723bc214894a82af06fc36f825482a326244b7899302a2243a097c97b1322261c097892482a304643f2865c829b274427b89d48297227c27a88a2826b0ca4161413386ba1582096c35b056504ae20f896c8253406c7518d5b20d504863138f82821f13f4376410d8e4218b431d810382063e640d381a316dd040e6308ca481cf100c12840bf817e158201ac035035e068465440d786d20d5c36240bd800a02f206ac92511da25ec4c3890d016a04641938b58817f06a40d8813316f502f63d68f5f005102c641c8821068620aa052c4d3111501fe405837f104101e64058503107500a60148b3c80b3224c1b0887680af245c46f85c712d500de23c861e802b0b4405f401388560fca008c5b7058100160088005073a004c02b84410029004e28b8012802b004c0088005157e0f8400a89f500ae2ae420f80e108ee1c0437f86e90cfe00dc3988167144100de00a801302ce00444fa8abf000a288424f8157032a00da02bc519002500de29189ab135226b4307858f0caa1d9439b80370776164404a403780222afc009800515620e3c1d284a9037a04a200ad035002700542898011000a0e7422080150a4a293455c8013006e2b1402b83ef014a0f3c519844d03e605340d1805903a6406c0b580d480b300141ef80130d561c0c23a405780222b14563800515720f7c2bd857515620e3c22785d708ea02c404a87010dfa1514379868514da043445082370a060a6c05e8a04806f00140088ab907be004c01b8523048a0ff453d90110ca60254545821f04762b140ac8a6d008a0bd42828e22802b025400885830c06005423e84ed158a0e7c19440158a360046286857b002201242c1804f08da180c2fb87270256012c291850903de200c40287fd0a9e082a008c50d0a1214440088a0d002201642f380e70af615d4293852501ae13c423381d5021600bc03c80150242175c1ab855710e207b200ac0150bce07d4002839d0af61614302826918920c3409688cd058a040c35b807f142e09e4423401180ae039c02c80110c0a04d41668871021e21c430285ef04863c7a09ac6050a46149c30d8fdd021f0c2c7e040118c0617dc2658151002207d400280370b0a15d42938525052a0a5c2e88fd51f9e064410d866b0cee1a143548109129e00bc0f9807907a612c40eb810f029618ec495405780b2179c07380d709e2119c0ea805702420b34438855704de07b2090c6050a46149c30d8357062207b202bc29500ae109c29b4103800a0e7454989e9115e383a02ccf9d026a079c07381f5000a00dc2c285230aea149c00881030ba20a144188683083a09a409082f11f9e064410d80590e0a11dc53583f714b5048630285230a4e0a14188832e8207039c2bd85750bae180c2fb84cb0c0a149481d81ef1e220c347d782f1120d039e0818a0d01cd043e55e8ac919ce2822073c6030bee132c08180e70bce14944a781f307a607bc27881d509ad040e07385e70bee1494278846703aa040c00a81f3028e3dd41e780731c29040e081836900ae0b4429b40578c0617dc26585e7000a0e74291852503e60f4c7d581ef00ae0812081c6030bee132c2bd85850aea0da41b3829303fe0bfc08185d70af6160c29185252076156c231806f1cbd040e0b986030bee132c002839d0a4a07cc1e98fab03de07ec02bc52503e60f4c02b81210325039e7ce83b3026a039c2fb857b0b06180c30285750a4a17bc265810f09de175c31f872b2076025430484630bca180c2fb84cb0a4614940f981c907a6) (ReplayFast.packedGroup 6 0x1431285ab1d3a159c2d884e511da0de44e7897a80eb01d4446898b0c1a189420e85030fc21f8c4c084d31a9a329403b87630eba1c946ac855f013d01de7528ef91d8a26541a8812d084a1c54484407581361f6c445403580c622544c989a70c1a01d43ae8719133613dc01a40758bbe3a9477c88c1134209dc2b2848c806b3b6c27189c68017002c0588035204e13c4005807500ee3dd42648da90c4605f442184f11072185c03c800509d638546c880730b360ee203cc07f102e0e2c82e876d0cda0d0472c8ecd06a23abc409407789e205f403a800b0c4a00d41ce807710ba215c40684d307ba140c65287071ab21c3433281a1096901de005807900eb002c422406d85c2208a008c1af1839002e2788011001605f4259400b8016224c008c4f1006a409c008806d0002018c2648da9141a025404b835106ae3b64060406d8022002c3c7401189e205f401a902709e2002c1ce80d9112a05940488ef90eca1d7437c87371ab221e46f088870dbe16bc6df888510de22441b685950752004422786d6807b13644734029a0ba3764439400b800a13c401a902702ca193c0ce84eb01ba002c17e83b1076e01bc0398f3b1cbe385406b8daf1ffe0e241b380be8017001401a80dd09e213ac81381650c9e06740bf80290b3e09746d7858b1cd616ec2df820f00161704037806d00d60ee41d88565005a3f2c10b869d007a0cac0b882691f16040c339862d07d2173201ec19d2085002e00280350052097427884eb0c9e167c2c585bf204e05940ce8daf1cd6083c2dd826902fe060406e842101fa0a4c1a48365068e115c216869d0606080421a83ad00ee052401e8cf1065601d404a85050ebe1f5c05b800b1c4501d634e820f0ae202242e687cc807b040c339862d07d208c42e64029800a13c4275902702ca067401485b704c636442e5859b076e0ee4016806f00ea397c10c82be8053001474384f102fe0374275902702ca0674735810509920e2c09f8e73017e01cc1578351077207ac2cd84730b4e00a404a8505033a02d44b088b3007a2382014c19d071600a404a822d06b2101a06ec4f1204e05940ce8a0d01ba3f047a184c900e601ac1dc8f3b1cbe159408240bf817e1382073c10f0299037617e8f4300e60ec205ec1a5187d00d601a84f1108a02f406ac17d016102f64218839106a185c2ca884100fe376a03cc83900f2189441a86170b2a01fc7694035806a0004278817d012a02f41ab89cb096603061ad894712220fec4a240bd806a13c40be80950966025e002864f0bda0d043b2875d1ab235d401c90290b6e1acc2d78dbf06da1da41908597012e248c48b80e71221025e002864f067a251c49d852107f60d144a2824b0b361f5201cc00d007101566ec8dbf007216bc1c180c712f100e66ec905d11d500d601a803909e20154048c0dd0281015602a89a7096613ac002835102fe0604327892506fe02447e0826f065e19c46d7812901a902464c3896d091e00244d18dd903c21dc44cf87370736424202ac35106b6025402a835705c624ec1c389110aba0b7c46a405589d600141a8817f03020d841b1864f00aa02442cf825d031a36bc82181291b56240c19988c6812322cc45888ab0a0a16541bf87a880ab00141b183cd0ce222f413788ab21220fec45d40398072224c27880391df21d746ac87650e6e1cb444a8625110a222402a88870b5e36fc4428887080616543968649112239a480e888f0f1e00142cd824b0c9e13ac2c58d910b7616fc4378e6b0a820a7415282a708ae2e2a02ac0050c4a193c20985b51242059444883bb0b5239a42a38091111d00e601a809509e201544b68039000a261c4b684130b6a10e404b89a3160209ac0f0899f0b3611cc25940398c4a261c4bd840320de1dc437c8039016a12ca01cc59f0b3622fc01c899e816b00144bd850509d6364473588ed066602d41a38bae812f001432784130b6a24840b289a3077602f43b8872d0e6e39a439f899f012315342cd83bd0bad015601a84f106821d9c350875d1aea35643b187250eca1cb404a8625049e41bc0608197033201544b5819b1bb101560028091022a193c04b8b0100aa238445984eb1b5d0156002864f082616d449083cd010e04ac1b483670b3e272c3ce8daf051211642eb84a500a904ae00285b5082619c423988b5117a166c73488ba81831894837824f0c1a073c0e680bd12d625e400286250c9e104c2da84390fce1fac4c288eb1b5e22f46b58097128e02ac2e5859b0b86267415583a30b662c5a05ed0671bb1026e27e86250c1a0cc46e3403589e200d404d80c1112a02f406ec59f0d6e0164750904304ad030604d803501820374312812b12e625fc4b2812f132104ae281862509e204ac4bd898720de134c3b79097194904ae1b080050c1a189432784eb1b5e39ac099906f0eda19b472c89630256237a099c97112c2240c2f189cb12ed04be29f906e81bb00d404d80c1025e0374282897281bb13c4002864f09d636bc06e8990825f13c4002864f09d636bc735850301ba25ec4c388ed0257134c5df40dd8dbe13cc0ab40c18b3e25f44d3896f0c1a39642018765132614040608351091a09dc4e5825d13121d844d040c192de269c3068e590eba35d427880dd000a193c2758f3b1b5e363c4c480c10aa503764d384f1000a193c2758daf1cd6)))) (q (q (ReplayFast.packedGroup 6 0x27c0408185022a04d429d80790c4634bc68c8c1905e6026c24688771212423c482419981e236040df418980f6194405580f104ba405c2e28ea1010240d4757860705da062400088171b02144401541899c960612025c04b1c9505ce0b383c4822b02cc0c440479a96329c6a98cfb008e3462025c181009613a424a406d80da213204dc11506460bcc40d83c5061a0bf4174809a819f066461f404380861a1a03ac0cf0b6a01d2050c12901421ad2095c5b702e504a617d864481b310ec06c40598002016205fc5870255026e094809a815b02fc05640b7810e02da051c0930146202c154886c8147028c0da41bfa1363a7c15f41bb8bea17fc26541b599a6028c629831d1a1501361fe804c834b03ac0dd887e81c73f2c0ee4047808e0f6c07141a180c614c20cdcd21188a06b45d341999a1a06b45cf41938fea346a0c7c7a71055063624b801c8313369c104409f8812027a04ec09d1a5d04b617d86af0362139a065c0ef019504ae2c0857901de01d2088c50d0a22142406840378a5600da00bc0170221034600b80d08253005c096400b802e002a093c01705a9048600b82d88187005c35f40c1802e0302057c017097d029e00b84908137005c2534061802e026a02fc0171909017600b849880b7005c19f404f802e1162025c0170869012600b8188805f005c22f4021802e105200fc017081d00760178017802e017402d81dd002e1e04027804b00c6145c264401780b6017402f878100c2008400b801d003e0614024804b02521d2405384f103250086010804f009216d4209846c804302bc3c0804f0092012c09080210186132409384e70332141c60982b90ae2063c5a3845115bd030e057878100c61e22010c7f70f02008403180c280431fdc057804f091e012c26781990b5e188c26484d1004201846d683b10fb21fbc0cd817d0f2606343c2859507f604ac3c18790833718343c0801f003a060c3e48edf06b60b841b684830f6d06663c687fb0f7605f41a187ce8243016c3348fd700ba01842778d8708fe3d92057c7f70092012c1ba84eb0956016c027801d009613bc0538127024217f405741218f02007c00e819d030601240258621024215840c783471f0d04a63c0805d00b60124025805f00c200040318dad024e005c3a48128832f068c5be4193824e19120c8c3e51c45063628280c31b5a1e2a088c1110cf2060a07ac4550f4502a607a80a882b3241c193891c829b047c421811f029a05620c5c25b084e16dc2f281738b3e0b4484d81e30521056608f881a81c70564071854282e3021c3624103820603620adc5950809055e0ad83e903a100f601e899a82a3042c0da8eba829b0d54415414b8002206a09fc02b102d04e61c59043057d04de2dc89bc82673a0c39f40d18016146a014cea300520342097c001102d04b612f87a0825718347bc408b8012392201ac59f006900a6045802880db01b44164129866a0f12087cf430789002e286800a820b021c22d400781de397a002c005000d03ce00280f28207001423940fd800a12e2074c0050ed1039e0028548815b001405640dd800a1de206cc00520e9035e00287128197001415a40c1800a174a046c005011902fe00282dc816f001406540b5800a094a055c0052081027e00280aa8137001424e4097800a375a048c0051b2102260028edc810b001454e4083800a36ba03ec005010501e6002905280ef00147af4075800a1d4a01ac0051b3900a6002858a8017002c014803509de20f201ac029006a210a02ac4f900f900d601480b1001600a401a88390916015441b84f91d510156002859d081216d40558dc10c2e210440885971bb600ee2b18820806b2114014c00b005200d42778998806b00a404a800b006a224c31289250076104479f89a3077623e447686db1bc100ee01d876d1b9e261c830897a807725ec49286310d9900d6014809509fa00d43b68dcf1db6261a01ac4fd1bee268a014c095001613bc01a8075001613bc04a8035005200ec31284ef12ea223448f85af000201546df876d0cda3a9477c89950aca109202ac005007a05d4385840b085e0dcc01fc00903fa07c201dc62512ea141483786df0eda0d84212866d121215941bb40358016025401480350c4a1acc32b874d06b624fa01ac09b0c1a00d4000803b0eda373c3368ea50bbe00fc27c8e37116a15944c1403f92ee1594459403b800218943668005123225c46f088e1070603a43858ea106a210044598597007d00d601a876d0cda3a947628ef9111e21dc01cc565028100d631286cd110d00a604a8035001613bc014862500ea00142da84090e16375c2128ef90eba356401c888d007a015201cc00508121c2c12788e6805300d404a800b00521db43368ea51d8a183477c835106b600e447f8357128a0a3c2e881388073001433685df0b6a375c1eb88b480531894014803b1e7e00e201dc09b0f1d00a600283cb0b6a167420486510b160994133802f02ea00141e5859d081216d4328858b04ce099401782ed1bae021401d839d0e161834312809b1c820e443a98301028221a401481371e26122c77c85971d161d8c1c087091aee0ab203ac07512861c744c0407586b6250a01ac00b09de018c01a80751332107403b889b0c4a1e5c3ca889f0296122c26986110b5625a46a68ca50e9e027a03bc0e71322) (q (ReplayFast.packedGroup 6 0x193c70880d9007e008404983471b02010c0208069027d01061bd812d007100fe73a8637007e1abc27383c1026a01a201fc6b11e1a20e200bc0171b5a00342868e110a2614646b48495014a070c0e0817d091e042c02e8071011e175424d8215007e0cbc04b8367029a33f201fc589009e07dc35381e906d2087200bc00d0a2614642868d69092a02940e181c1027605f4247810b00ba01c42bf836f099a016a006cdad091e193c00b81111b0e35a40be80a702ee01d426d84dd0a2e0fd40b5809500820004057803f028601b480d81c50c8a390c1b480e9001901b62bf81c9070a049c3b5855b0f71010641c877d00da0104312874321021b3a03ac0170222029c0be8d6901a205440ec807503723c5478e8f430fa2182c0008097029a010467e40b9800202c200bc01702a2028e70980d0802f123c00b81111acd005e00b836d1b5a0e1c1c580a301a2136c26e81270a12361c00f87b902d63ac47b383c503163a1c094880b04de1ac40ef40a39e6601d62888517092a3ff200bc0170a22005c6b484951e66145c7fe401781a2137400b903f1fa6091c28487b91b0d005e0688509002d00a661f8c790346343200bc0d10c9e05ac00b802900720dd403b80751c8601fe0d7835280532114358807f1a15005e068816b1b0e023c24a80171b5a15fc2c485771ad2193c06182ad1b023b4401480a305163a1a052c4c9065a0342045c2e70e4607e418582390115027e28d83ab0989025e00086b081270b9408e40858d16067c05e407985ca182a034c1470c6e042c70a8069025101d67e084e680bf0c6c0a780fe80b323bc6ec88ea801714642e485cf0042144c02c83c50016041c023810d0071011e3288e4501de024403a400b88fa144c02c8651004214641e28f37020a3e4c0e4834d01ba002c010851900b205f402f85d50a2611fc031841b008d017e01081a080b3008423e805902fa018c29880590a1a11f428c85d51e6e04147ee833708ae01e202cc50d08fa146473a800700ab0dd401c402180b236ac289865101ba00840e1863c8043194402c85c90baa16f41728dab0042032c02d80551185016602c82630716017a038c00b1b0d017e010805f066a043a02fc0590166008402c8e150a2600e413180bf0016024a02cc02102ea016c087823f05f1011e3bf80468043144c17286510b9e1724010816902c60c4423e808502c601c412e82650db21b52010c5c90b7a144c1728651078a0c2c0af8123015a017c02c802103ca021631e80dc804317242e785bd00e2008401a86d5204e132202fc5bd0b9e175413940598b92173c2ea807100f6132481386d5005a0cb202ac239046a0c2a028c0fb1edd01060c78844807700ec42240398072223c020854f112101064498039111e22240208317110900e63c78051001222244498617008222143c38565101621a40a085df0eca1d8c36187370e1200e4437824d1ac209d40f582290b361b2c00c842311220e742a685210b5a045c810835f0ea900e601c888d0082166c048818102fe105c02f405190ee224c020888511121b3c3b188790da2422c405403990160154028803900b1015635b80519112224c020815b1109010644a88890082223402885a10f1e0154443809f0222147a028c893008222344448617111e163c7528dd30eca221c39b840908f222446ed80510f6a16e42a7813280a322244498041111a223c2c786171ba6221c4488ddb06da0144750847a80a32224020888d00a221dc4058fc100b204640888c0480a3224c447858f06a20144443836b0b6a025a020cdad1116222444986170081019e6d6809c8083134c44a88930fb62234254808500ce13fc443809d110a396408d87630a9a1c24020409d89de16846f782b1092a0ebc1e84085911e178c75288850ec61c2423783dc80cf225431784a911261f6c446806711120f741ce8325110a0294092804189121284251839d20e60024020887680cf1c1c3848d590ec63a52021c103010a10640f18ed080830464405402f800214440ee8f33016600bc0718f27008234647e181cb000240ac28885171aa60f940ae8b5119f608bc0758bc104da1a1404e8eb11a720a8c1e381ab02a2318a020c0010a22145c0ee80f901d6034c0718f2700823f0c03381510085019e0008f2701c63ccc059802f03ba034c07580f90a2e14440208fc300ce054425480990172036c5fd8d13165233743a0869b0d122e8c22982a3017502e66208c3915ee2dc462d8c5f022608bc151811480cf00040a2804300ce02660d881af16e1019e04c8bfb1a262e8c5948d151882114c05c8101095a35bc03340998002036a021c043181a314c69b8d0b176234d41658cf3006604040d684ad07ca08bc73040418002077479980b3005e038c79380010a22145c07c80eb1e663f0c3708eb101ea01045fd8b29032a3412020c0d3022602643de8ced1a4e2eb4695822f0082064207ac44d079e03d209ac1b101b504561f284530d1d044e0ae8155182d038e00080e281e334e40d68bb08157061c0d980870225026e5f78beb05422d7a03cc61519f633547f18bc0809706240dc807b0a221b8428c8f3301e2097480b8651015640d41c581990ae601e41da804a80f3062403d80f11f8e06e40ee816f071640d432880ab04ba405c0e38167078a14440cc85190ae604dc26485a70b4a) (ReplayFast.packedGroup 6 0x2423082991e5a01ac01980391c2a0042019c06302ea072428d81430976035a010c34b07820ecc23082991b0236dc0358021005600f2010c0391c2a0082013c32f00060dac1378d048037004c00b802708fe11f4708801b0c89009e00b8027006e018c28d84db09ba00ca01bc02f06d201043224033804e048401b85b70b6a16ec1b783850e52325469a8d3b1a6633cc69c8c0d02a608c422780330ea900de090859f005e175c07985e9094a0ab41018fb2806b19d416d403189b6034200dc351003500b60968644804b01fc273401d90860094422801d0fb620ea012c0071079007600e80b1000a009442288110c1a165c01684f9106e21046ed836d018e00ea016c8450c4a3a6c41c4025908a00e431290571071008e02d82d3001d00560038efe8027001c0c3400d80063412003c111002e001c28c8007001a167472590491e4a125c15b8005030500360098007001a009401b81b3070e008a006c00702ce40d479984950762003428b8fd100060052006c013000e00340de81670366008c1a38078804700fc01c4007801a005c01180131cbe001c037806b09be0342011c0170072008c08883748047005c0a34013801a008c0098073005a0f440b240139242021c08884950025008e490816508fa04447ae8d691f36146a00bc09301a90056786801712c5004600a8010803f341c67e81af1879006e359833b012a195c2594015809e01c45b681a71841004602c87ac800b004400a805d0002006c002803a8037005402e832f000600c2002c2d10b6e0012008c01500ba0cbc001801b0ca2007c011801080630444685401180060cbc01c8011075606cc04480e88053051c085800d0309008e00d805d00060cbc00a801f034a167c02380a2803f00e400f815100463f945cf4023836206a45bc401f819e06c40d78b68802300a40d48010803b003441e4015803a071400a401d80ba253401181b9070600f400f836d00ba206c00188450b6200d400e85d5006100d642285b10b7a00c6068861300a5008e02e894d0716044416880672086018200fc11100ba000401c836d065e000c00d801f174606b4620802300d1007e02e80010029006e02e8003065e044468c4015868e194403b807a800b0174000811102fa09a4001832f000a173c00d801f0f8e41e414d8dbd001e00540e081b701a23c0c02680ed09ba14c46408cdf00860c4a00fc25d03c637a401d8d0a800b01741978003000206742cf825d0ca2175c2898519000a41c400f845700760cac5908cbf19b2343c6848c790062037c0228156803f360436e401b80ba0cbc0018001108a007401a811104ba19442e7801f20e2006c00781750182406a00dce85015200ec66c801b0cf629d200fc54d065e000c14585390886005c0748056803b00d4088859f00ba0974328906b1c1601f405686910482012c75780a71f1e157410b801d003e406c6e58001027d012e12e906b1c1619442cf80ad0d221534088806103c6012c06884d100ca01dc09c406586da01740008383007a025c422862520ba1dbc39285d880c319442cf8e0b04ba41ac05686910482017410483a100c201941c1814b038a00f40dc848101a23c0c04d406584ba41ac2cf865100ee120409c4061865e017612e865106ca01948358e0b00c201dc02e8d810ad901861b280651c1607fc030406586ca0b5c168805d00c3023c81f816b0789017612e8365071636aa02cc2c90f31002e1a3800a805f00bc05c8386807f027c04c8bc10356318a01bc1bd021600fa017c0591f8602c405c82fd030e0d9c08f8f33005e145c0a4816100ba00dc81a83b10a3211341b88d211a3e34746228b2d1a3612b40c9806480bb0d9c05880590172047c0178161007206cc1b8819a80b30d9c05c843b016200e408f8059027a01dc3624059816201641b381110c890166058811f06ce02e401c8d7902120172027c071035206c45b1402382c200ba001c003012a121c011875f001a05646e184d309fe1dbc371813100b1008e0118003812a121c00184470bda415c0304023801a025404b80230222021404389208047036c045800d02b2140c2dc84130c9e044423e81651242020c5ca80c508f6013c38780228117104c006864f013a168c08884ed092a166c2f880e71d65018604b80da80b3242c1938922807b23bc40b8001001223b4323806100b21894306817d00c6119401e83630bbe195c3b287630e6e238c47088cb1d36122c23e865f11d60fec31a88e9063e0c542cd85e10a9613441dd853d01010166030881711da229c30685df1b720162030c817000223b4328825d0b3e0d940be81750116018431288e311ce1d3447040a99d4204ba00ec2eb0039029e7c78eaf05da0302052c1b7015501c60d7807080cf0984095406581c2019201bc4ef00ce00da03dcc0100f5026e2b7809b05e62e8c66282a119b9027e0788c52811f0d9403a808e81270034031408f80160342042c47d0b6a154404f86b90191020623e80d080a71344029407583723a82038c1ad032d01b669b8d31093e303200ec2ed003901760b88182809f3bf405484c4808708bc1148cb28083020414c8f13018500fe247805c8043021460e8b79035631e200bcff11a21004e0c68d66801b003428685130a3235a424a80a5002e17540388dad002639d431b8e450216023c2bf85890aee))) (q (ReplayFast.packedGroup 4 0x59c0a88011001e00e405980050222000c003800905ca0f146d382ad0696081c2cd84811bd20eac01f400f82ce004400081b7001e00f41728111055a36040154015802205b47b38f5d0f86004c01e8111005608e475f401381663afa008c00b0a2e002c0b3800b02a200bc00481110026029403181b903b2076c2648f150c1605ec1b48dfd06de01b45ca83eb0406156400c400b8222002a001c36b065e000c137801e801700440848015002e018c0b580810a36121423f85bd0b92002c00d81c1010e03342aa84c908360242005c0010386002c0dd808c803700540088a0d039100560088109002a004431b80548023006c00280111e260a640948021007239d401240218036001401380111e260a64322834b0d923c7417280090ca2005c0318179004207040118049099202d428d402380c6008c06884dd01fa17a422487511bd20332011c1c100c611fc23e845b0b6e0af422484dd0992106c06e402180c6001478982990c8a1b24013800907f200cc7e980230061004600d8005004e0b9400483c5055e1b240108011025200a4031802d07f200cc01180510063028401e402d80c612a40ce82ef0382404c01686b50cea039402d8030805b017c1a94029803600440948039005a021c0148024805b00b401c40118036001401383c50d92) (q (ReplayFast.packedGroup 2 0x6e41a38013000a05cc0014005800a0042001c00103720044009834704de14440064001800214640044001842616fc00880f702ce000c0008075036e0b941e28035055a0d2c6c082c48007172c2e8816702a2004432880391e4e3ccc00281111f92000c00386e11ca6369c157823d076202dc01f4009802a) (ReplayFast.packedGroup 0 0x7400580110002))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok22867 : (runProg 6 (evenMask 217) (s22867,get4 s22867 0) p22867).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit112466.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H3_R1_H3_R1_H2_R1.H2 := by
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
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z13 := (m.upC 0 0 [4, 16] (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z17 := (m.upC 0 0 [16, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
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
  have Z152 := (m.upC 3 0 [7, 11] (by decide))
  have Z153 := (m.upC 3 0 [7, 19] (by decide))
  have Z154 := (m.upC 3 0 [7, 35] (by decide))
  have Z155 := (m.upC 3 0 [11, 19] (by decide))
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
  have Z181 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z202 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z206 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z207 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z208 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z212 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z213 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z214 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z218 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z219 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z228 := (m.sepC 5 (by decide))
  have Z242 := (m.upC 5 0 [7, 13, 21] (by decide))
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
  have Z289 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z290 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z301 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z302 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z303 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z304 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z306 := (m.lowC 6 0 [7, 2, 14, 22, 38] (by decide))
  have Z315 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z316 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z317 := (m.upC 6 1 [7, 22, 38] (by decide))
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
  have Z395 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z396 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z427 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z428 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z430 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z464 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z466 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z469 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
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
  have Z637 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z638 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z639 := (m.upC 12 1 [14, 4, 28] (by decide))
  have Z640 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z641 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z648 := (m.lowC 12 1 [13, 14, 8, 28, 44] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z650 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z664 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z666 := (m.upC 13 0 [15, 5, 29] (by decide))
  have Z669 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z705 := (m.sepC 14 (by decide))
  have Z710 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z711 := (m.upC 14 0 [15, 10, 30] (by decide))
  have Z712 := (m.upC 14 0 [15, 10, 46] (by decide))
  have Z713 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z714 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z715 := (m.upC 14 0 [15, 30, 46] (by decide))
  have Z722 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z723 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z724 := (m.upC 14 0 [10, 30, 46] (by decide))
  have Z725 := (m.upC 14 0 [6, 30, 46] (by decide))
  have Z729 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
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
  have Z756 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z759 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z760 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z784 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z793 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z805 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z891 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z892 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z903 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z944 := (m.upC 18 1 [19, 16, 22] (by decide))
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
  have Z1030 := (m.upC 20 0 [21, 16, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1033 := (m.upC 20 0 [21, 4, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1059 := (m.upC 20 1 [21, 4, 52] (by decide))
  have Z1062 := (m.upC 20 1 [22, 16, 52] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1093 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1116 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1117 := (m.upC 21 1 [23, 29, 53] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1131 := (m.upC 22 0 [23, 20, 30] (by decide))
  have Z1134 := (m.upC 22 0 [23, 18, 30] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1140 := (m.upC 22 0 [20, 18, 30] (by decide))
  have Z1143 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1163 := (m.upC 22 1 [23, 30, 6] (by decide))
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
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1300 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1327 := (m.upC 25 1 [27, 29, 57] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1332 := (m.upC 25 1 [29, 17, 57] (by decide))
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
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1396 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1448 := (m.upC 28 0 [29, 30, 24] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1517 := (m.upC 29 0 [25, 21, 13] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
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
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1738 := (m.lowC 33 0 [35, 37, 41, 49, 1] (by decide))
  have Z1741 := (m.upC 33 1 [32, 35, 49] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1802 := (m.upC 34 1 [32, 38, 42] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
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
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1874 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1907 := (m.upC 36 1 [37, 52, 4] (by decide))
  have Z1909 := (m.upC 36 1 [38, 32, 52] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1913 := (m.upC 36 1 [38, 52, 4] (by decide))
  have Z1914 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1917 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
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
  have Z1982 := (m.upC 38 0 [39, 34, 46] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1986 := (m.upC 38 0 [39, 46, 6] (by decide))
  have Z1995 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2026 := (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2123 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2138 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2140 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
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
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2256 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2258 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2328 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2376 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2399 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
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
  have Z2491 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2492 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2493 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2494 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2495 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2496 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2497 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2499 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2500 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2502 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2538 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2550 := (m.upC 48 1 [52, 56, 32] (by decide))
  have Z2551 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2598 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2600 := (m.upC 49 1 [51, 57, 33] (by decide))
  have Z2601 := (m.upC 49 1 [51, 57, 17] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2606 := (m.upC 49 1 [57, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2609 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2639 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2668 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2670 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2680 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2681 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2704 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2705 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2716 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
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
  have Z2740 := (m.upC 52 1 [53, 36] (by decide))
  have Z2741 := (m.upC 52 1 [53, 20] (by decide))
  have Z2742 := (m.upC 52 1 [54, 48] (by decide))
  have Z2743 := (m.upC 52 1 [54, 60] (by decide))
  have Z2744 := (m.upC 52 1 [54, 36] (by decide))
  have Z2745 := (m.upC 52 1 [54, 20] (by decide))
  have Z2747 := (m.upC 52 1 [48, 36] (by decide))
  have Z2748 := (m.upC 52 1 [48, 20] (by decide))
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
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2785 := (m.upC 53 1 [52, 49, 37] (by decide))
  have Z2786 := (m.upC 53 1 [52, 49, 21] (by decide))
  have Z2789 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2818 := (m.upC 54 0 [52, 50, 38] (by decide))
  have Z2819 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2820 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2822 := (m.upC 54 0 [52, 38, 22] (by decide))
  have Z2835 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2836 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2848 := (m.upC 54 1 [52, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2890 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2893 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2894 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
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
  have Z2950 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2951 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2954 := (m.upC 57 0 [56, 49, 41] (by decide))
  have Z2955 := (m.upC 57 0 [56, 49, 25] (by decide))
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
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3072 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3110 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3116 := (m.upC 60 0 [62, 56, 52] (by decide))
  have Z3122 := (m.upC 60 0 [56, 52, 44] (by decide))
  have Z3123 := (m.upC 60 0 [56, 52, 28] (by decide))
  have Z3148 := (m.upC 60 1 [56, 52, 44] (by decide))
  have Z3149 := (m.upC 60 1 [56, 52, 28] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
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
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3583 := (m.bitC 27 2 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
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
  have Z3756 := (m.conC 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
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
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3986 := (m.poolC true [13, 25] [1] 1 0 (by decide))
  have Z3987 := (m.poolC true [13, 25] [2] 0 0 (by decide))
  have Z3988 := (m.poolC true [13, 25] [2] 0 1 (by decide))
  have Z3994 := (m.poolC true [13, 28] [1] 1 0 (by decide))
  have Z3997 := (m.poolC true [13, 31] [1] 0 0 (by decide))
  have Z4000 := (m.poolC true [13, 31] [2] 0 1 (by decide))
  have Z4031 := (m.poolC true [13, 50] [2] 0 0 (by decide))
  have Z4064 := (m.poolC true [14, 26] [2] 0 1 (by decide))
  have Z4069 := (m.poolC true [14, 31] [1] 0 0 (by decide))
  have Z4072 := (m.poolC true [14, 31] [2] 0 1 (by decide))
  have Z4076 := (m.poolC true [14, 37] [2] 0 1 (by decide))
  have Z4080 := (m.poolC true [14, 38] [2] 0 1 (by decide))
  have Z4088 := (m.poolC true [14, 42] [2] 0 1 (by decide))
  have Z4100 := (m.poolC true [14, 49] [2] 0 1 (by decide))
  have Z4104 := (m.poolC true [14, 50] [2] 0 1 (by decide))
  have Z4113 := (m.poolC true [14, 61] [1] 0 0 (by decide))
  have Z4115 := (m.poolC true [14, 61] [2] 0 0 (by decide))
  have Z4138 := (m.poolC true [21, 31] [1] 1 0 (by decide))
  have Z4143 := (m.poolC true [21, 37] [2] 0 0 (by decide))
  have Z4167 := (m.poolC true [21, 49] [2] 0 0 (by decide))
  have Z4201 := (m.poolC true [22, 31] [1] 0 0 (by decide))
  have Z4202 := (m.poolC true [22, 31] [1] 1 0 (by decide))
  have Z4235 := (m.poolC true [22, 50] [2] 0 0 (by decide))
  have Z4254 := (m.poolC true [25, 26] [1] 1 0 (by decide))
  have Z4262 := (m.poolC true [25, 31] [1] 1 0 (by decide))
  have Z4266 := (m.poolC true [25, 37] [1] 1 0 (by decide))
  have Z4270 := (m.poolC true [25, 38] [1] 1 0 (by decide))
  have Z4274 := (m.poolC true [25, 41] [1] 1 0 (by decide))
  have Z4294 := (m.poolC true [25, 50] [1] 1 0 (by decide))
  have Z4314 := (m.poolC true [26, 28] [1] 1 0 (by decide))
  have Z4318 := (m.poolC true [26, 31] [1] 1 0 (by decide))
  have Z4322 := (m.poolC true [26, 37] [1] 1 0 (by decide))
  have Z4324 := (m.poolC true [26, 37] [2] 0 1 (by decide))
  have Z4326 := (m.poolC true [26, 38] [1] 1 0 (by decide))
  have Z4328 := (m.poolC true [26, 38] [2] 0 1 (by decide))
  have Z4330 := (m.poolC true [26, 41] [1] 1 0 (by decide))
  have Z4338 := (m.poolC true [26, 44] [1] 1 0 (by decide))
  have Z4346 := (m.poolC true [26, 49] [1] 1 0 (by decide))
  have Z4350 := (m.poolC true [26, 50] [1] 1 0 (by decide))
  have Z4366 := (m.poolC true [26, 62] [1] 1 0 (by decide))
  have Z4370 := (m.poolC true [28, 31] [1] 1 0 (by decide))
  have Z4372 := (m.poolC true [28, 31] [2] 0 1 (by decide))
  have Z4374 := (m.poolC true [28, 37] [1] 1 0 (by decide))
  have Z4378 := (m.poolC true [28, 38] [1] 1 0 (by decide))
  have Z4380 := (m.poolC true [28, 38] [2] 0 1 (by decide))
  have Z4382 := (m.poolC true [28, 41] [1] 1 0 (by decide))
  have Z4390 := (m.poolC true [28, 44] [1] 1 0 (by decide))
  have Z4398 := (m.poolC true [28, 49] [1] 1 0 (by decide))
  have Z4425 := (m.poolC true [31, 38] [1] 0 0 (by decide))
  have Z4429 := (m.poolC true [31, 41] [1] 0 0 (by decide))
  have Z4430 := (m.poolC true [31, 41] [1] 1 0 (by decide))
  have Z4431 := (m.poolC true [31, 41] [2] 0 0 (by decide))
  have Z4432 := (m.poolC true [31, 41] [2] 0 1 (by decide))
  have Z4437 := (m.poolC true [31, 44] [1] 0 0 (by decide))
  have Z4439 := (m.poolC true [31, 44] [2] 0 0 (by decide))
  have Z4446 := (m.poolC true [31, 49] [1] 1 0 (by decide))
  have Z4449 := (m.poolC true [31, 50] [1] 0 0 (by decide))
  have Z4450 := (m.poolC true [31, 50] [1] 1 0 (by decide))
  have Z4451 := (m.poolC true [31, 50] [2] 0 0 (by decide))
  have Z4462 := (m.poolC true [31, 61] [1] 1 0 (by decide))
  have Z4464 := (m.poolC true [31, 61] [2] 0 1 (by decide))
  have Z4465 := (m.poolC true [31, 62] [1] 0 0 (by decide))
  have Z4466 := (m.poolC true [31, 62] [1] 1 0 (by decide))
  have Z4467 := (m.poolC true [31, 62] [2] 0 0 (by decide))
  have Z4468 := (m.poolC true [31, 62] [2] 0 1 (by decide))
  have Z4491 := (m.poolC true [37, 49] [2] 0 0 (by decide))
  have Z4516 := (m.poolC true [38, 41] [2] 0 1 (by decide))
  have Z4520 := (m.poolC true [38, 42] [2] 0 1 (by decide))
  have Z4566 := (m.poolC true [41, 49] [1] 1 0 (by decide))
  have Z4570 := (m.poolC true [41, 50] [1] 1 0 (by decide))
  have Z4600 := (m.poolC true [42, 49] [2] 0 1 (by decide))
  have Z4604 := (m.poolC true [42, 50] [2] 0 1 (by decide))
  have Z4674 := (m.poolC true [49, 50] [1] 1 0 (by decide))
  have Z4736 := (m.poolC true [13, 14, 26] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [13, 14, 31] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [13, 22, 50] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [13, 26, 38] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [13, 26, 61] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [13, 28, 38] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [13, 31, 38] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z4830 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [13, 31, 50] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [13, 37, 49] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [13, 38, 42] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [13, 38, 44] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [13, 38, 62] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [13, 42, 49] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [13, 42, 61] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [13, 44, 49] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [14, 22, 25] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [14, 22, 26] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [14, 22, 31] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [14, 22, 41] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [14, 22, 50] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [14, 25, 26] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [14, 25, 31] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [14, 26, 37] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [14, 26, 41] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [14, 26, 50] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [14, 28, 31] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [14, 31, 38] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [14, 31, 42] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [14, 31, 44] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [14, 31, 49] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [14, 31, 50] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [14, 31, 61] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [14, 31, 62] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [14, 38, 42] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [14, 38, 62] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [14, 42, 44] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [14, 42, 61] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [14, 42, 62] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [14, 44, 61] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [14, 44, 62] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [21, 31, 38] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [21, 31, 50] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [22, 25, 26] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [22, 26, 28] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [22, 26, 37] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [22, 26, 44] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [22, 28, 31] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [22, 28, 38] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [22, 28, 41] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [22, 28, 50] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [22, 31, 38] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [22, 31, 44] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [22, 31, 49] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [22, 31, 50] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [22, 31, 62] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [22, 37, 38] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [22, 37, 50] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [22, 42, 61] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [22, 42, 62] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [22, 50, 61] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [25, 31, 38] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [25, 31, 50] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [26, 31, 38] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [26, 31, 50] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [26, 38, 41] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [26, 38, 42] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [26, 38, 49] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [28, 31, 38] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [28, 31, 42] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [28, 31, 49] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [28, 31, 50] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [28, 37, 49] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [28, 38, 42] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 38, 61] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [28, 38, 62] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 61] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [28, 44, 49] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [28, 49, 50] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [31, 37, 49] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [31, 37, 50] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [31, 38, 42] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [31, 38, 44] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [31, 38, 49] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [31, 38, 50] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [31, 38, 62] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [31, 41, 49] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [31, 41, 50] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [31, 42, 49] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [31, 42, 50] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [31, 42, 61] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [31, 44, 50] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 61] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [31, 44, 62] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [31, 49, 50] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [31, 49, 61] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [31, 49, 62] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [31, 50, 61] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [31, 50, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [31, 61, 62] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [37, 41, 49] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [37, 41, 50] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [37, 42, 50] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [37, 42, 61] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [37, 50, 61] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [38, 41, 42] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [38, 42, 49] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [38, 42, 50] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [38, 42, 62] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [38, 44, 61] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [38, 44, 62] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [41, 42, 50] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 61] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 61] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [44, 49, 50] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 61, 62] [] 0 0 (by decide))
  have Z5923 := (m.poolC false [33] [48, 60] 1 0 (by decide))
  have Z5954 := (m.poolC false [5, 6] [48] 1 0 (by decide))
  have Z5958 := (m.poolC false [5, 9] [48] 1 0 (by decide))
  have Z5962 := (m.poolC false [5, 10] [48] 1 0 (by decide))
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
  have Z6042 := (m.poolC false [6, 15] [48] 1 0 (by decide))
  have Z6054 := (m.poolC false [6, 23] [48] 1 0 (by decide))
  have Z6070 := (m.poolC false [6, 33] [48] 1 0 (by decide))
  have Z6078 := (m.poolC false [6, 39] [48] 1 0 (by decide))
  have Z6086 := (m.poolC false [6, 45] [48] 1 0 (by decide))
  have Z6090 := (m.poolC false [6, 46] [48] 1 0 (by decide))
  have Z6094 := (m.poolC false [6, 51] [48] 1 0 (by decide))
  have Z6110 := (m.poolC false [9, 15] [48] 1 0 (by decide))
  have Z6114 := (m.poolC false [9, 17] [48] 1 0 (by decide))
  have Z6118 := (m.poolC false [9, 18] [48] 1 0 (by decide))
  have Z6126 := (m.poolC false [9, 27] [48] 1 0 (by decide))
  have Z6129 := (m.poolC false [9, 29] [48] 0 0 (by decide))
  have Z6130 := (m.poolC false [9, 29] [48] 1 0 (by decide))
  have Z6134 := (m.poolC false [9, 30] [48] 1 0 (by decide))
  have Z6138 := (m.poolC false [9, 33] [48] 1 0 (by decide))
  have Z6142 := (m.poolC false [9, 34] [48] 1 0 (by decide))
  have Z6146 := (m.poolC false [9, 39] [48] 1 0 (by decide))
  have Z6150 := (m.poolC false [9, 43] [48] 1 0 (by decide))
  have Z6154 := (m.poolC false [9, 45] [48] 1 0 (by decide))
  have Z6158 := (m.poolC false [9, 46] [48] 1 0 (by decide))
  have Z6162 := (m.poolC false [9, 51] [48] 1 0 (by decide))
  have Z6174 := (m.poolC false [10, 15] [48] 1 0 (by decide))
  have Z6182 := (m.poolC false [10, 18] [48] 1 0 (by decide))
  have Z6202 := (m.poolC false [10, 33] [48] 1 0 (by decide))
  have Z6206 := (m.poolC false [10, 34] [48] 1 0 (by decide))
  have Z6210 := (m.poolC false [10, 39] [48] 1 0 (by decide))
  have Z6214 := (m.poolC false [10, 43] [48] 1 0 (by decide))
  have Z6218 := (m.poolC false [10, 45] [48] 1 0 (by decide))
  have Z6222 := (m.poolC false [10, 46] [48] 1 0 (by decide))
  have Z6224 := (m.poolC false [10, 46] [60] 0 1 (by decide))
  have Z6294 := (m.poolC false [15, 17] [48] 1 0 (by decide))
  have Z6298 := (m.poolC false [15, 18] [48] 1 0 (by decide))
  have Z6302 := (m.poolC false [15, 23] [48] 1 0 (by decide))
  have Z6306 := (m.poolC false [15, 27] [48] 1 0 (by decide))
  have Z6310 := (m.poolC false [15, 29] [48] 1 0 (by decide))
  have Z6314 := (m.poolC false [15, 30] [48] 1 0 (by decide))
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
  have Z6370 := (m.poolC false [17, 33] [48] 1 0 (by decide))
  have Z6378 := (m.poolC false [17, 39] [48] 1 0 (by decide))
  have Z6382 := (m.poolC false [17, 43] [48] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 45] [48] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 51] [48] 1 0 (by decide))
  have Z6402 := (m.poolC false [18, 23] [48] 1 0 (by decide))
  have Z6406 := (m.poolC false [18, 27] [48] 1 0 (by decide))
  have Z6418 := (m.poolC false [18, 33] [48] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 34] [48] 1 0 (by decide))
  have Z6426 := (m.poolC false [18, 39] [48] 1 0 (by decide))
  have Z6434 := (m.poolC false [18, 45] [48] 1 0 (by decide))
  have Z6442 := (m.poolC false [18, 51] [48] 1 0 (by decide))
  have Z6450 := (m.poolC false [23, 27] [48] 1 0 (by decide))
  have Z6454 := (m.poolC false [23, 29] [48] 1 0 (by decide))
  have Z6456 := (m.poolC false [23, 29] [60] 0 1 (by decide))
  have Z6462 := (m.poolC false [23, 33] [48] 1 0 (by decide))
  have Z6470 := (m.poolC false [23, 39] [48] 1 0 (by decide))
  have Z6478 := (m.poolC false [23, 45] [48] 1 0 (by decide))
  have Z6486 := (m.poolC false [23, 51] [48] 1 0 (by decide))
  have Z6493 := (m.poolC false [27, 29] [48] 0 0 (by decide))
  have Z6494 := (m.poolC false [27, 29] [48] 1 0 (by decide))
  have Z6501 := (m.poolC false [27, 33] [48] 0 0 (by decide))
  have Z6502 := (m.poolC false [27, 33] [48] 1 0 (by decide))
  have Z6506 := (m.poolC false [27, 34] [48] 1 0 (by decide))
  have Z6514 := (m.poolC false [27, 43] [48] 1 0 (by decide))
  have Z6518 := (m.poolC false [27, 45] [48] 1 0 (by decide))
  have Z6521 := (m.poolC false [27, 46] [48] 0 0 (by decide))
  have Z6526 := (m.poolC false [27, 51] [48] 1 0 (by decide))
  have Z6538 := (m.poolC false [29, 33] [48] 1 0 (by decide))
  have Z6546 := (m.poolC false [29, 39] [48] 1 0 (by decide))
  have Z6550 := (m.poolC false [29, 43] [48] 1 0 (by decide))
  have Z6562 := (m.poolC false [29, 51] [48] 1 0 (by decide))
  have Z6570 := (m.poolC false [30, 33] [48] 1 0 (by decide))
  have Z6578 := (m.poolC false [30, 39] [48] 1 0 (by decide))
  have Z6582 := (m.poolC false [30, 43] [48] 1 0 (by decide))
  have Z6586 := (m.poolC false [30, 45] [48] 1 0 (by decide))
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
  have Z6658 := (m.poolC false [39, 45] [48] 1 0 (by decide))
  have Z6662 := (m.poolC false [39, 46] [48] 1 0 (by decide))
  have Z6666 := (m.poolC false [39, 51] [48] 1 0 (by decide))
  have Z6674 := (m.poolC false [43, 45] [48] 1 0 (by decide))
  have Z6678 := (m.poolC false [43, 46] [48] 1 0 (by decide))
  have Z6682 := (m.poolC false [43, 51] [48] 1 0 (by decide))
  have Z6690 := (m.poolC false [45, 46] [48] 1 0 (by decide))
  have Z6694 := (m.poolC false [45, 51] [48] 1 0 (by decide))
  have Z6702 := (m.poolC false [46, 51] [48] 1 0 (by decide))
  have Z6713 := (m.poolC false [5, 6, 9] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [5, 6, 18] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [5, 6, 27] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [5, 6, 30] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [5, 6, 33] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [5, 6, 34] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [5, 6, 43] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [5, 6, 45] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [5, 6, 46] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [5, 9, 30] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [5, 9, 45] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [5, 10, 45] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [5, 10, 46] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [5, 10, 51] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [5, 15, 29] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [5, 15, 45] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [5, 15, 46] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [5, 17, 45] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [5, 18, 30] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [5, 18, 45] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [5, 23, 46] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [5, 27, 30] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [5, 27, 45] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [5, 27, 46] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [5, 29, 30] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [5, 29, 43] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [5, 29, 46] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [5, 30, 39] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [5, 30, 45] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [5, 30, 46] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [5, 34, 46] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [5, 39, 46] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [5, 43, 46] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [5, 45, 46] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [5, 45, 51] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [6, 9, 15] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [6, 9, 18] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [6, 9, 27] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [6, 9, 30] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [6, 9, 43] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [6, 9, 45] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [6, 9, 46] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [6, 10, 15] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [6, 10, 18] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [6, 10, 23] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [6, 10, 27] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [6, 10, 29] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [6, 10, 30] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [6, 10, 43] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [6, 10, 45] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [6, 10, 46] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [6, 10, 51] [] 0 0 (by decide))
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
  have Z6959 := (m.poolC false [6, 18, 23] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [6, 18, 27] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [6, 18, 34] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [6, 18, 45] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [6, 18, 46] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [6, 23, 29] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [6, 23, 45] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [6, 23, 46] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [6, 27, 29] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [6, 27, 30] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [6, 27, 34] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [6, 27, 45] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [6, 27, 46] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [6, 29, 30] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [6, 29, 39] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [6, 29, 43] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [6, 29, 45] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [6, 29, 46] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [6, 30, 45] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [6, 30, 46] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [6, 34, 43] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [6, 34, 45] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [6, 34, 51] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [6, 39, 45] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [6, 39, 51] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [6, 43, 46] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [6, 45, 46] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [6, 46, 51] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 10, 30] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 45] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 10, 46] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 29] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 45] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 15, 46] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 17, 45] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [9, 18, 30] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [9, 18, 45] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 23, 45] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [9, 23, 46] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 27, 45] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [9, 27, 46] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 29, 30] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 29, 43] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 29, 46] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [9, 30, 39] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 30, 45] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [9, 30, 46] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [9, 33, 46] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 34, 46] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [9, 39, 46] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 43, 45] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 45, 46] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 29] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [10, 15, 30] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 45] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [10, 15, 46] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [10, 17, 46] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [10, 18, 43] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [10, 18, 45] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [10, 18, 46] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [10, 18, 51] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [10, 23, 29] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [10, 23, 45] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [10, 23, 46] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [10, 27, 29] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [10, 27, 30] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 27, 45] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 29, 30] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [10, 29, 33] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 29, 34] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [10, 29, 39] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 29, 43] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 29, 45] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 29, 46] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 45] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [10, 33, 46] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [10, 39, 45] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [10, 39, 46] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [10, 43, 45] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [10, 43, 46] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 45, 46] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [10, 46, 51] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 18, 45] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [15, 18, 46] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 23, 29] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [15, 23, 30] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [15, 23, 45] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [15, 23, 46] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 27, 29] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 27, 45] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 29, 30] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 29, 33] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 29, 39] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 29, 43] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 29, 45] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 29, 46] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 29, 51] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [15, 30, 34] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 45] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 30, 46] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [15, 34, 46] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 39, 46] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [15, 43, 46] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 45, 46] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 46, 51] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 23, 45] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 27, 45] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [17, 27, 46] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 23, 29] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [18, 23, 45] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 27, 45] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 29, 39] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 29, 43] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 29, 45] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 29, 46] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 30, 39] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 30, 45] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 45, 46] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 27, 29] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [23, 27, 45] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [23, 27, 46] [] 0 0 (by decide))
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
  have Z7667 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 39, 46] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [23, 45, 46] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [27, 29, 30] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [27, 29, 33] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [27, 29, 39] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [27, 29, 43] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [27, 29, 45] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [27, 29, 46] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [27, 30, 45] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [27, 30, 46] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [27, 33, 45] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [27, 39, 45] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [27, 43, 45] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [27, 45, 46] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [29, 30, 33] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [29, 30, 39] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [29, 30, 43] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [29, 30, 46] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [29, 33, 46] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [29, 39, 45] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [29, 39, 46] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [29, 43, 45] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [29, 43, 46] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [29, 45, 46] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [30, 33, 45] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [30, 34, 45] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [30, 39, 45] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 43, 45] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [30, 45, 46] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [30, 45, 51] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [33, 43, 46] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [33, 45, 46] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [34, 39, 45] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 45, 46] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [39, 43, 46] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [39, 45, 46] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [43, 45, 46] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [43, 46, 51] [] 0 0 (by decide))
  intro h32 h46 h60 h64 h77 h78 h91 h96 h106 h111 h112 h115 h120 h124 h128
  have u32 := negOk (f:=f) (i:=32) (fun eq => h32 ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mp eq))
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u77 := posOk (f:=f) (i:=77) ((cell (p:=z) (x:=12) (s:=1) (by decide) (by decide)).mpr h77)
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u111 := negOk (f:=f) (i:=111) (fun eq => h111 ((cell (p:=z) (x:=46) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := posOk (f:=f) (i:=112) ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mpr h112)
  have u115 := negOk (f:=f) (i:=115) (fun eq => h115 ((cell (p:=z) (x:=50) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := posOk (f:=f) (i:=128) ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mpr h128)
  have u1 := Z1
  have u65 := Z2
  have u4 := Z141
  have u68 := Z142
  have u13 := (R u77 Z599 77)
  have u48 := (R u112 Z2454 112)
  have u53 := Z2719
  have u117 := Z2720
  have u56 := (R u120 Z2859 120)
  have u57 := Z2912
  have u121 := Z2913
  have u127 := (R u128 (R u120 (R u112 Z3298 112) 120) 128)
  have u126 := (R u128 (R u120 (R u112 Z3304 112) 120) 128)
  have good : Claims4 f s22867 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),(R (R Z4570 u106 106) u115 115),(R u1 Z4 1),(R u1 Z4 1)⟩,⟨Z903,Z6070,Z903,Z903⟩,⟨Z1871,Z7129,Z1871,Z1871⟩,(R u121 Z2941 121)⟩,⟨⟨(R u77 (R u65 Z206 65) 77),(R (R Z4965 u91 91) u127 127),(R u77 (R u65 Z206 65) 77),(R u77 (R u65 Z206 65) 77)⟩,⟨Z1110,Z6494,Z1110,Z1110⟩,⟨(R u120 Z2072 120),(R Z7441 u111 111),(R u120 Z2072 120),(R u120 Z2072 120)⟩,Z3375⟩,⟨⟨(R u1 Z389 1),(R (R Z5340 u32 32) u96 96),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨Z1327,Z6783,Z1327,Z1327⟩,⟨Z2419,Z7691,Z2419,Z2419⟩,Z3691⟩,⟨⟨(R u77 Z645 77),(R (R (R Z5609 u32 32) u96 96) u106 106),(R u77 Z645 77),(R u77 Z645 77)⟩,⟨Z1573,Z6940,Z1573,Z1573⟩,(R u117 Z2745 117),(R (R (R Z4000 u32 32) u78 78) u96 96)⟩⟩,⟨⟨⟨(R u65 Z27 65),(R (R (R (R Z4800 u32 32) u78 78) u91 91) u96 96),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R u4 Z973 4),(R Z6154 u46 46),(R u4 Z973 4),(R u4 Z973 4)⟩,⟨(R Z1945 u46 46),Z7193,(R Z1945 u46 46),(R Z1945 u46 46)⟩,(R (R (R Z2998 u106 106) u124 124) u126 126)⟩,⟨⟨Z264,(R Z5028 u127 127),Z264,Z264⟩,⟨Z1135,Z6602,Z1135,Z1135⟩,⟨(R Z2157 u46 46),(R Z7476 u111 111),(R Z2157 u46 46),(R Z2157 u46 46)⟩,Z3456⟩,⟨⟨Z466,(R (R (R Z5437 u32 32) u91 91) u96 96),Z466,Z466⟩,⟨Z1358,Z6830,Z1358,Z1358⟩,⟨(R u57 (R u53 Z2518 53) 57),(R Z7738 u111 111),(R u57 (R u53 Z2518 53) 57),(R u57 (R u53 Z2518 53) 57)⟩,Z3739⟩,⟨⟨Z711,(R (R (R Z5642 u32 32) u96 96) u127 127),Z711,Z711⟩,⟨Z1726,Z6985,Z1726,Z1726⟩,(R u117 Z2785 117),(R (R Z4202 u32 32) u96 96)⟩⟩,⟨⟨⟨(R u4 (R u1 Z89 1) 4),(R (R (R (R Z4833 u32 32) u78 78) u96 96) u115 115),(R u4 (R u1 Z89 1) 4),(R u4 (R u1 Z89 1) 4)⟩,⟨(R u68 Z1012 68),Z6310,(R u68 Z1012 68),(R u68 Z1012 68)⟩,⟨Z1971,(R Z7244 u46 46),Z1971,Z1971⟩,(R (R u60 Z3075 60) u64 64)⟩,⟨⟨Z316,(R (R (R Z5126 u32 32) u96 96) u127 127),Z316,Z316⟩,⟨Z1179,(R Z6678 u111 111),Z1179,Z1179⟩,⟨Z2225,Z7580,Z2225,Z2225⟩,Z3521⟩,⟨⟨Z541,(R (R Z5512 u32 32) u96 96),Z541,Z541⟩,⟨(R Z1471 u13 13),Z6861,(R Z1471 u13 13),(R Z1471 u13 13)⟩,⟨Z2609,(R Z7809 u111 111),Z2609,Z2609⟩,Z3833⟩,⟨⟨(R u77 Z742 77),(R Z5731 u127 127),(R u77 Z742 77),(R u77 Z742 77)⟩,⟨Z1787,(R (R Z7031 u46 46) u111 111),Z1787,Z1787⟩,(R u120 Z2895 120),(R Z4346 u91 91)⟩⟩,⟨⟨⟨(R u68 Z163 68),(R Z4877 u78 78),(R u68 Z163 68),(R u68 Z163 68)⟩,⟨(R u117 Z1062 117),Z6394,(R u117 Z1062 117),(R u117 Z1062 117)⟩,⟨Z2022,(R Z7284 u111 111),Z2022,Z2022⟩,(R Z3232 u64 64)⟩,⟨⟨(R u4 Z347 4),(R (R Z5236 u32 32) u96 96),(R u4 Z347 4),(R u4 Z347 4)⟩,⟨(R u57 Z1242 57),Z6733,(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨(R Z2316 u46 46),Z7641,(R Z2316 u46 46),(R Z2316 u46 46)⟩,Z3613⟩,⟨⟨(R u68 Z577 68),(R (R Z5587 u32 32) u96 96),(R u68 Z577 68),(R u68 Z577 68)⟩,⟨Z1519,(R Z6898 u111 111),Z1519,Z1519⟩,(R u53 Z2724 53),Z3875⟩,⟨⟨(R u1 Z817 1),Z5974,(R u1 Z817 1),(R u1 Z817 1)⟩,⟨(R u4 Z1833 4),Z7080,(R u4 Z1833 4),(R u4 Z1833 4)⟩,(R u57 Z2921 57),(R (R Z4437 u32 32) u96 96)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z10 1),(R (R Z4736 u78 78) u91 91),(R u1 Z10 1),(R u1 Z10 1)⟩,⟨Z914,Z6094,Z914,Z914⟩,⟨(R u117 Z1900 117),Z7135,(R u117 Z1900 117),(R u117 Z1900 117)⟩,(R u121 Z2945 121)⟩,⟨⟨(R u65 Z213 65),(R (R (R Z4981 u32 32) u96 96) u106 106),(R u65 Z213 65),(R u65 Z213 65)⟩,⟨Z1117,Z6514,Z1117,Z1117⟩,⟨(R u57 Z2086 57),Z7448,(R u57 Z2086 57),(R u57 Z2086 57)⟩,Z3386⟩,⟨⟨(R u77 (R u65 Z418 65) 77),(R (R Z5344 u32 32) u96 96),(R u77 (R u65 Z418 65) 77),(R u77 (R u65 Z418 65) 77)⟩,⟨Z1335,(R Z6790 u111 111),Z1335,Z1335⟩,⟨(R u128 (R u112 Z2492 112) 128),Z7700,(R u128 (R u112 Z2492 112) 128),(R u128 (R u112 Z2492 112) 128)⟩,Z3710⟩,⟨⟨(R (R u77 Z649 77) u78 78),(R (R (R (R Z5616 u32 32) u96 96) u106 106) u127 127),(R (R u77 Z649 77) u78 78),(R (R u77 Z649 77) u78 78)⟩,⟨(R (R Z1603 u96 96) u127 127),Z6944,(R (R Z1603 u96 96) u127 127),(R (R Z1603 u96 96) u127 127)⟩,(R u117 Z2751 117),(R (R Z4072 u32 32) u96 96)⟩⟩,⟨⟨⟨(R u65 Z31 65),(R (R (R Z4812 u78 78) u91 91) u127 127),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u4 Z982 4),Z6182,(R u4 Z982 4),(R u4 Z982 4)⟩,⟨(R Z1950 u46 46),Z7200,(R Z1950 u46 46),(R Z1950 u46 46)⟩,(R u60 (R u57 Z3002 57) 60)⟩,⟨⟨Z277,(R (R Z5075 u32 32) u96 96),Z277,Z277⟩,⟨Z1146,(R Z6618 u111 111),Z1146,Z1146⟩,⟨Z2189,(R Z7486 u111 111),Z2189,Z2189⟩,Z3471⟩,⟨⟨(R (R Z491 u78 78) u106 106),(R Z5445 u91 91),(R (R Z491 u78 78) u106 106),(R (R Z491 u78 78) u106 106)⟩,⟨(R u60 Z1403 60),(R Z6835 u46 46),(R u60 Z1403 60),(R u60 Z1403 60)⟩,⟨Z2560,(R Z7756 u111 111),Z2560,Z2560⟩,Z3775⟩,⟨⟨Z715,(R Z5666 u106 106),Z715,Z715⟩,⟨Z1736,Z6995,Z1736,Z1736⟩,(R u53 Z2817 53),Z4266⟩⟩,⟨⟨⟨(R u68 (R u65 Z115 65) 68),(R Z4840 u78 78),(R u68 (R u65 Z115 65) 68),(R u68 (R u65 Z115 65) 68)⟩,⟨Z1018,Z6326,Z1018,Z1018⟩,⟨Z1975,Z7250,Z1975,Z1975⟩,(R u57 (R u53 Z3116 53) 57)⟩,⟨⟨Z328,(R Z5208 u91 91),Z328,Z328⟩,⟨(R Z1203 u32 32),(R Z6702 u111 111),(R Z1203 u32 32),(R Z1203 u32 32)⟩,⟨(R Z2237 u111 111),Z7591,(R Z2237 u111 111),(R Z2237 u111 111)⟩,Z3548⟩,⟨⟨Z546,(R (R (R Z5519 u32 32) u96 96) u126 126),Z546,Z546⟩,⟨(R u77 Z1479 77),Z6869,(R u77 Z1479 77),(R u77 Z1479 77)⟩,⟨Z2635,Z7825,Z2635,Z2635⟩,Z3840⟩,⟨⟨(R Z756 u111 111),(R Z5794 u126 126),(R Z756 u111 111),(R Z756 u111 111)⟩,⟨Z1796,Z7044,Z1796,Z1796⟩,(R u128 (R u120 Z2899 120) 128),(R (R Z4372 u32 32) u96 96)⟩⟩,⟨⟨⟨(R u68 Z167 68),(R (R Z4908 u32 32) u96 96),(R u68 Z167 68),(R u68 Z167 68)⟩,⟨Z1076,Z6422,Z1076,Z1076⟩,⟨(R Z2027 u111 111),(R Z7419 u46 46),(R Z2027 u111 111),(R Z2027 u111 111)⟩,Z3237⟩,⟨⟨(R u68 Z361 68),(R (R Z5241 u32 32) u96 96),(R u68 Z361 68),(R u68 Z361 68)⟩,⟨(R u121 Z1271 121),Z6738,(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨(R u77 Z2328 77),Z7646,(R u77 Z2328 77),(R u77 Z2328 77)⟩,Z3635⟩,⟨⟨(R u68 Z586 68),(R (R Z5592 u32 32) u96 96),(R u68 Z586 68),(R u68 Z586 68)⟩,⟨(R (R (R Z1550 u78 78) u96 96) u126 126),Z6906,(R (R (R Z1550 u78 78) u96 96) u126 126),(R (R (R Z1550 u78 78) u96 96) u126 126)⟩,(R u53 Z2729 53),Z3880⟩,⟨⟨Z859,Z5990,Z859,Z859⟩,⟨(R u4 Z1838 4),Z7098,(R u4 Z1838 4),(R u4 Z1838 4)⟩,(R u57 Z2929 57),(R (R (R Z4450 u32 32) u96 96) u115 115)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),(R (R (R Z4755 u32 32) u78 78) u96 96),(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z938,Z6126,Z938,Z938⟩,⟨(R u117 Z1909 117),(R Z7149 u111 111),(R u117 Z1909 117),(R u117 Z1909 117)⟩,(R u60 (R u57 Z2949 57) 60)⟩,⟨⟨Z228,(R (R (R Z4986 u32 32) u96 96) u115 115),Z228,Z228⟩,⟨Z1124,Z6538,Z1124,Z1124⟩,⟨(R u121 Z2123 121),Z7454,(R u121 Z2123 121),(R u121 Z2123 121)⟩,Z3418⟩,⟨⟨(R u77 (R u65 Z430 65) 77),(R (R (R Z5418 u32 32) u91 91) u96 96),(R u77 (R u65 Z430 65) 77),(R u77 (R u65 Z430 65) 77)⟩,⟨Z1339,(R Z6814 u46 46),Z1339,Z1339⟩,⟨(R u128 (R u112 Z2496 112) 128),(R Z7708 u46 46),(R u128 (R u112 Z2496 112) 128),(R u128 (R u112 Z2496 112) 128)⟩,Z3725⟩,⟨⟨Z664,(R (R (R Z5623 u32 32) u96 96) u126 126),Z664,Z664⟩,⟨(R u65 Z1689 65),(R Z6967 u46 46),(R u65 Z1689 65),(R u65 Z1689 65)⟩,(R u53 Z2759 53),Z4100⟩⟩,⟨⟨⟨(R u4 (R u1 Z36 1) 4),(R Z4820 u78 78),(R u4 (R u1 Z36 1) 4),(R u4 (R u1 Z36 1) 4)⟩,⟨(R u4 Z989 4),Z6214,(R u4 Z989 4),(R u4 Z989 4)⟩,⟨Z1959,(R Z7223 u46 46),Z1959,Z1959⟩,(R u57 Z3012 57)⟩,⟨⟨Z289,(R (R Z5115 u32 32) u96 96),Z289,Z289⟩,⟨Z1165,(R Z6638 u46 46),Z1165,Z1165⟩,⟨Z2207,(R Z7518 u46 46),Z2207,Z2207⟩,Z3489⟩,⟨⟨Z514,(R Z5458 u91 91),Z514,Z514⟩,⟨(R (R (R Z1443 u91 91) u96 96) u124 124),Z6843,(R (R (R Z1443 u91 91) u96 96) u124 124),(R (R (R Z1443 u91 91) u96 96) u124 124)⟩,⟨Z2585,(R Z7772 u46 46),Z2585,Z2585⟩,Z3784⟩,⟨⟨Z725,(R Z5678 u126 126),Z725,Z725⟩,⟨(R Z1760 u106 106),(R Z7005 u46 46),(R Z1760 u106 106),(R Z1760 u106 106)⟩,(R u53 Z2821 53),(R Z4314 u91 91)⟩⟩,⟨⟨⟨(R u4 Z152 4),(R Z4851 u78 78),(R u4 Z152 4),(R u4 Z152 4)⟩,⟨(R u53 Z1032 53),Z6342,(R u53 Z1032 53),(R u53 Z1032 53)⟩,⟨Z1984,(R Z7254 u111 111),Z1984,Z1984⟩,(R u121 (R u117 Z3149 117) 121)⟩,⟨⟨Z333,(R Z5214 u91 91),Z333,Z333⟩,⟨(R u120 Z1212 120),Z6719,(R u120 Z1212 120),(R u120 Z1212 120)⟩,⟨Z2242,Z7599,Z2242,Z2242⟩,Z3566⟩,⟨⟨(R u4 Z555 4),Z5533,(R u4 Z555 4),(R u4 Z555 4)⟩,⟨Z1500,(R (R Z6878 u46 46) u111 111),Z1500,Z1500⟩,⟨Z2670,(R (R Z7837 u46 46) u111 111),Z2670,Z2670⟩,Z3859⟩,⟨⟨(R Z779 u32 32),(R (R Z5816 u126 126) u127 127),(R Z779 u32 32),(R Z779 u32 32)⟩,⟨(R Z1815 u115 115),Z7051,(R Z1815 u115 115),(R Z1815 u115 115)⟩,(R u128 (R u120 Z2903 120) 128),(R Z4382 u106 106)⟩⟩,⟨⟨⟨(R u68 Z171 68),(R Z4927 u106 106),(R u68 Z171 68),(R u68 Z171 68)⟩,⟨Z1097,Z6450,Z1097,Z1097⟩,⟨(R Z2052 u48 48),Z7428,(R Z2052 u48 48),(R Z2052 u48 48)⟩,Z3341⟩,⟨⟨(R u68 Z371 68),Z5247,(R u68 Z371 68),(R u68 Z371 68)⟩,⟨Z1299,(R Z6744 u46 46),Z1299,Z1299⟩,⟨(R (R (R Z2399 u78 78) u106 106) u126 126),Z7650,(R (R (R Z2399 u78 78) u106 106) u126 126),(R (R (R Z2399 u78 78) u106 106) u126 126)⟩,Z3644⟩,⟨⟨(R u68 Z592 68),(R (R (R Z5598 u32 32) u96 96) u106 106),(R u68 Z592 68),(R u68 Z592 68)⟩,⟨Z1565,(R Z6913 u46 46),Z1565,Z1565⟩,(R u53 Z2736 53),Z3884⟩,⟨⟨Z887,Z6006,Z887,Z887⟩,⟨(R u68 Z1854 68),(R Z7115 u111 111),(R u68 Z1854 68),(R u68 Z1854 68)⟩,(R u121 Z2933 121),(R (R (R Z4465 u32 32) u96 96) u127 127)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R (R Z4779 u78 78) u115 115),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R (R Z967 u91 91) u115 115),Z6138,(R (R Z967 u91 91) u115 115),(R (R Z967 u91 91) u115 115)⟩,⟨(R u117 Z1917 117),(R (R Z7167 u46 46) u111 111),(R u117 Z1917 117),(R u117 Z1917 117)⟩,(R u57 Z2953 57)⟩,⟨⟨Z249,(R Z5011 u127 127),Z249,Z249⟩,⟨Z1128,Z6570,Z1128,Z1128⟩,⟨Z2138,Z7468,Z2138,Z2138⟩,Z3425⟩,⟨⟨Z459,(R (R (R Z5432 u32 32) u91 91) u96 96),Z459,Z459⟩,⟨Z1346,Z6823,Z1346,Z1346⟩,⟨(R u128 (R u112 Z2500 112) 128),(R (R Z7727 u46 46) u111 111),(R u128 (R u112 Z2500 112) 128),(R u128 (R u112 Z2500 112) 128)⟩,Z3733⟩,⟨⟨(R (R Z676 u13 13) u46 46),(R (R (R Z5630 u32 32) u96 96) u126 126),(R (R Z676 u13 13) u46 46),(R (R Z676 u13 13) u46 46)⟩,⟨(R u65 Z1700 65),(R Z6978 u46 46),(R u65 Z1700 65),(R u65 Z1700 65)⟩,(R u53 Z2763 53),(R (R Z4138 u32 32) u96 96)⟩⟩,⟨⟨⟨(R u68 (R u65 Z62 65) 68),(R (R (R (R Z4828 u32 32) u78 78) u96 96) u106 106),(R u68 (R u65 Z62 65) 68),(R u68 (R u65 Z62 65) 68)⟩,⟨(R u68 Z1004 68),Z6294,(R u68 Z1004 68),(R u68 Z1004 68)⟩,⟨Z1965,(R Z7234 u46 46),Z1965,Z1965⟩,(R (R (R (R Z3050 u91 91) u115 115) u124 124) u127 127)⟩,⟨⟨Z303,(R (R Z5119 u32 32) u96 96),Z303,Z303⟩,⟨Z1174,(R Z6658 u46 46),Z1174,Z1174⟩,⟨Z2217,(R Z7574 u46 46),Z2217,Z2217⟩,Z3500⟩,⟨⟨Z523,(R (R Z5498 u91 91) u127 127),Z523,Z523⟩,⟨Z1447,Z6850,Z1447,Z1447⟩,⟨Z2602,(R (R Z7791 u46 46) u111 111),Z2602,Z2602⟩,Z3801⟩,⟨⟨(R u77 Z734 77),(R Z5720 u115 115),(R u77 Z734 77),(R u77 Z734 77)⟩,⟨(R Z1764 u106 106),Z7020,(R Z1764 u106 106),(R Z1764 u106 106)⟩,(R u117 Z2848 117),(R Z4326 u91 91)⟩⟩,⟨⟨⟨(R u4 Z158 4),(R Z4868 u78 78),(R u4 Z158 4),(R u4 Z158 4)⟩,⟨(R u117 Z1053 117),Z6370,(R u117 Z1053 117),(R u117 Z1053 117)⟩,⟨Z2007,(R Z7275 u111 111),Z2007,Z2007⟩,(R (R Z3182 u46 46) u64 64)⟩,⟨⟨(R u4 Z340 4),(R Z5225 u106 106),(R u4 Z340 4),(R u4 Z340 4)⟩,⟨(R u120 Z1224 120),Z6724,(R u120 Z1224 120),(R u120 Z1224 120)⟩,⟨(R Z2264 u48 48),Z7634,(R Z2264 u48 48),(R Z2264 u48 48)⟩,Z3591⟩,⟨⟨(R u4 Z563 4),(R Z5558 u127 127),(R u4 Z563 4),(R u4 Z563 4)⟩,⟨Z1509,Z6890,Z1509,Z1509⟩,(R u120 Z2705 120),Z3866⟩,⟨⟨(R u112 Z791 112),Z5954,(R u112 Z791 112),(R u112 Z791 112)⟩,⟨(R u4 Z1825 4),Z7073,(R u4 Z1825 4),(R u4 Z1825 4)⟩,(R u57 Z2914 57),(R (R (R Z4429 u32 32) u96 96) u106 106)⟩⟩,⟨⟨⟨Z175,(R (R (R Z4953 u32 32) u91 91) u96 96),Z175,Z175⟩,⟨Z1102,Z6470,Z1102,Z1102⟩,⟨(R u112 Z2058 112),Z7435,(R u112 Z2058 112),(R u112 Z2058 112)⟩,Z3355⟩,⟨⟨(R u68 Z378 68),(R (R Z5305 u115 115) u126 126),(R u68 Z378 68),(R u68 Z378 68)⟩,⟨Z1310,(R Z6761 u111 111),Z1310,Z1310⟩,⟨Z2415,Z7676,Z2415,Z2415⟩,Z3675⟩,⟨⟨(R u77 Z639 77),(R (R (R Z5603 u32 32) u96 96) u115 115),(R u77 Z639 77),(R u77 Z639 77)⟩,⟨Z1569,Z6935,Z1569,Z1569⟩,(R u117 Z2741 117),(R Z3987 u78 78)⟩,⟨⟨Z895,Z6022,Z895,Z895⟩,⟨(R u68 Z1862 68),Z7123,(R u68 Z1862 68),(R u68 Z1862 68)⟩,(R u121 Z2937 121),Z4491⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z4600,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z908,Z6078,Z908,Z908⟩,⟨(R u53 Z1874 53),Z7132,(R u53 Z1874 53),(R u53 Z1874 53)⟩,(R u121 Z2942 121)⟩,⟨⟨(R u65 Z207 65),(R (R Z4966 u32 32) u96 96),(R u65 Z207 65),(R u65 Z207 65)⟩,⟨Z1113,Z6501,Z1113,Z1113⟩,⟨(R u120 (R u112 Z2073 112) 120),Z7444,(R u120 (R u112 Z2073 112) 120),(R u120 (R u112 Z2073 112) 120)⟩,Z3376⟩,⟨⟨(R u1 Z395 1),(R (R Z5341 u32 32) u96 96),(R u1 Z395 1),(R u1 Z395 1)⟩,⟨Z1328,Z6784,Z1328,Z1328⟩,⟨Z2420,Z7692,Z2420,Z2420⟩,Z3692⟩,⟨⟨(R (R u77 Z646 77) u78 78),(R (R (R Z5611 u32 32) u96 96) u106 106),(R (R u77 Z646 77) u78 78),(R (R u77 Z646 77) u78 78)⟩,⟨Z1593,Z6941,Z1593,Z1593⟩,(R u117 Z2747 117),(R (R Z4031 u78 78) u115 115)⟩⟩,⟨⟨⟨(R u65 Z28 65),(R (R Z4801 u78 78) u91 91),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u4 Z976 4),(R Z6158 u111 111),(R u4 Z976 4),(R u4 Z976 4)⟩,⟨(R Z1946 u46 46),Z7197,(R Z1946 u46 46),(R Z1946 u46 46)⟩,Z2999⟩,⟨⟨Z270,(R Z5034 u126 126),Z270,Z270⟩,⟨Z1137,Z6606,Z1137,Z1137⟩,⟨(R Z2159 u46 46),Z7477,(R Z2159 u46 46),(R Z2159 u46 46)⟩,Z3465⟩,⟨⟨Z469,(R (R (R (R Z5438 u32 32) u91 91) u96 96) u115 115),Z469,Z469⟩,⟨Z1394,Z6831,Z1394,Z1394⟩,⟨(R u121 (R u117 Z2538 117) 121),(R Z7744 u46 46),(R u121 (R u117 Z2538 117) 121),(R u121 (R u117 Z2538 117) 121)⟩,Z3741⟩,⟨⟨Z712,(R (R (R (R Z5645 u32 32) u96 96) u115 115) u126 126),Z712,Z712⟩,⟨Z1729,(R Z6988 u46 46),Z1729,Z1729⟩,(R u117 Z2786 117),(R Z4235 u115 115)⟩⟩,⟨⟨⟨(R u4 (R u1 Z90 1) 4),(R (R (R (R Z4836 u32 32) u78 78) u96 96) u126 126),(R u4 (R u1 Z90 1) 4),(R u4 (R u1 Z90 1) 4)⟩,⟨(R u68 Z1013 68),Z6314,(R u68 Z1013 68),(R u68 Z1013 68)⟩,⟨Z1972,(R Z7245 u111 111),Z1972,Z1972⟩,(R (R u60 Z3077 60) u64 64)⟩,⟨⟨Z317,(R Z5163 u126 126),Z317,Z317⟩,⟨Z1180,Z6682,Z1180,Z1180⟩,⟨Z2230,Z7582,Z2230,Z2230⟩,Z3531⟩,⟨⟨(R Z543 u91 91),(R (R Z5513 u32 32) u96 96),(R Z543 u91 91),(R Z543 u91 91)⟩,⟨(R Z1472 u13 13),Z6863,(R Z1472 u13 13),(R Z1472 u13 13)⟩,⟨Z2611,Z7810,Z2611,Z2611⟩,Z3835⟩,⟨⟨(R u77 Z743 77),(R Z5755 u106 106),(R u77 Z743 77),(R u77 Z743 77)⟩,⟨Z1788,(R Z7034 u111 111),Z1788,Z1788⟩,(R u128 (R u120 Z2896 120) 128),(R (R Z4350 u91 91) u115 115)⟩⟩,⟨⟨⟨(R u68 Z164 68),(R (R Z4882 u78 78) u127 127),(R u68 Z164 68),(R u68 Z164 68)⟩,⟨(R u117 Z1064 117),Z6402,(R u117 Z1064 117),(R u117 Z1064 117)⟩,⟨(R Z2024 u111 111),(R (R Z7287 u46 46) u111 111),(R Z2024 u111 111),(R Z2024 u111 111)⟩,(R Z3233 u64 64)⟩,⟨⟨(R u4 Z351 4),(R (R (R Z5237 u32 32) u96 96) u106 106),(R u4 Z351 4),(R u4 Z351 4)⟩,⟨(R u57 Z1248 57),Z6734,(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨(R (R Z2318 u13 13) u46 46),Z7643,(R (R Z2318 u13 13) u46 46),(R (R Z2318 u13 13) u46 46)⟩,Z3620⟩,⟨⟨(R u68 Z580 68),(R (R (R Z5588 u32 32) u96 96) u106 106),(R u68 Z580 68),(R u68 Z580 68)⟩,⟨Z1520,Z6902,Z1520,Z1520⟩,(R u53 Z2725 53),Z3876⟩,⟨⟨(R u65 Z840 65),Z5978,(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R u4 Z1834 4),Z7087,(R u4 Z1834 4),(R u4 Z1834 4)⟩,(R u57 Z2922 57),(R (R Z4439 u32 32) u96 96)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),(R (R (R Z4738 u32 32) u78 78) u96 96),(R u1 Z12 1),(R u1 Z12 1)⟩,⟨Z915,Z6110,Z915,Z915⟩,⟨(R u117 Z1903 117),Z7139,(R u117 Z1903 117),(R u117 Z1903 117)⟩,Z2946⟩,⟨⟨(R u65 Z214 65),(R (R Z4982 u32 32) u96 96),(R u65 Z214 65),(R u65 Z214 65)⟩,⟨Z1119,(R Z6518 u46 46),Z1119,Z1119⟩,⟨(R u57 Z2089 57),(R Z7449 u46 46),(R u57 Z2089 57),(R u57 Z2089 57)⟩,Z3412⟩,⟨⟨(R u77 (R u65 Z424 65) 77),(R (R (R Z5347 u32 32) u96 96) u115 115),(R u77 (R u65 Z424 65) 77),(R u77 (R u65 Z424 65) 77)⟩,⟨Z1336,Z6791,Z1336,Z1336⟩,⟨(R u112 Z2493 112),(R Z7701 u46 46),(R u112 Z2493 112),(R u112 Z2493 112)⟩,Z3713⟩,⟨⟨(R (R u77 Z650 77) u78 78),(R (R Z5617 u32 32) u96 96),(R (R u77 Z650 77) u78 78),(R (R u77 Z650 77) u78 78)⟩,⟨(R (R (R Z1604 u91 91) u96 96) u127 127),Z6959,(R (R (R Z1604 u91 91) u96 96) u127 127),(R (R (R Z1604 u91 91) u96 96) u127 127)⟩,(R u117 Z2752 117),Z4076⟩⟩,⟨⟨⟨(R u65 Z32 65),(R (R (R Z4813 u32 32) u78 78) u96 96),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u4 Z984 4),Z6202,(R u4 Z984 4),(R u4 Z984 4)⟩,⟨Z1951,(R Z7212 u111 111),Z1951,Z1951⟩,(R u60 (R u57 Z3003 57) 60)⟩,⟨⟨(R Z279 u78 78),(R (R (R Z5089 u32 32) u91 91) u96 96),(R Z279 u78 78),(R Z279 u78 78)⟩,⟨Z1158,Z6622,Z1158,Z1158⟩,⟨Z2194,Z7490,Z2194,Z2194⟩,Z3472⟩,⟨⟨(R (R Z492 u78 78) u106 106),(R (R Z5452 u91 91) u126 126),(R (R Z492 u78 78) u106 106),(R (R Z492 u78 78) u106 106)⟩,⟨(R Z1415 u32 32),(R Z6836 u111 111),(R Z1415 u32 32),(R Z1415 u32 32)⟩,⟨Z2576,(R Z7759 u46 46),Z2576,Z2576⟩,Z3778⟩,⟨⟨Z722,(R (R Z5667 u106 106) u115 115),Z722,Z722⟩,⟨Z1738,Z6996,Z1738,Z1738⟩,(R u53 Z2818 53),Z4270⟩⟩,⟨⟨⟨(R u68 (R u65 Z116 65) 68),(R Z4843 u78 78),(R u68 (R u65 Z116 65) 68),(R u68 (R u65 Z116 65) 68)⟩,⟨Z1023,Z6330,Z1023,Z1023⟩,⟨Z1976,Z7251,Z1976,Z1976⟩,(R u57 (R u53 Z3122 53) 57)⟩,⟨⟨Z329,(R (R (R Z5209 u32 32) u91 91) u96 96),Z329,Z329⟩,⟨(R Z1205 u56 56),Z6713,(R Z1205 u56 56),(R Z1205 u56 56)⟩,⟨(R Z2238 u111 111),Z7592,(R Z2238 u111 111),(R Z2238 u111 111)⟩,Z3550⟩,⟨⟨(R u4 Z548 4),(R (R (R Z5520 u32 32) u96 96) u127 127),(R u4 Z548 4),(R u4 Z548 4)⟩,⟨(R u77 Z1481 77),(R Z6871 u111 111),(R u77 Z1481 77),(R u77 Z1481 77)⟩,⟨Z2639,(R (R Z7827 u46 46) u111 111),Z2639,Z2639⟩,Z3841⟩,⟨⟨Z758,(R Z5795 u127 127),Z758,Z758⟩,⟨Z1802,Z7048,Z1802,Z1802⟩,(R u128 (R u120 Z2900 120) 128),Z4374⟩⟩,⟨⟨⟨(R u68 Z168 68),Z4921,(R u68 Z168 68),(R u68 Z168 68)⟩,⟨Z1082,Z6426,Z1082,Z1082⟩,⟨(R Z2028 u111 111),(R Z7420 u111 111),(R Z2028 u111 111),(R Z2028 u111 111)⟩,Z3321⟩,⟨⟨(R u68 Z365 68),(R (R (R Z5242 u32 32) u96 96) u115 115),(R u68 Z365 68),(R u68 Z365 68)⟩,⟨(R u121 Z1279 121),Z6739,(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨(R u77 Z2330 77),Z7647,(R u77 Z2330 77),(R u77 Z2330 77)⟩,Z3637⟩,⟨⟨(R u68 Z587 68),(R (R (R Z5593 u32 32) u96 96) u115 115),(R u68 Z587 68),(R u68 Z587 68)⟩,⟨(R (R (R Z1552 u78 78) u96 96) u126 126),Z6907,(R (R (R Z1552 u78 78) u96 96) u126 126),(R (R (R Z1552 u78 78) u96 96) u126 126)⟩,(R u53 Z2731 53),Z3881⟩,⟨⟨Z864,Z5994,Z864,Z864⟩,⟨(R u68 Z1848 68),(R Z7103 u46 46),(R u68 Z1848 68),(R u68 Z1848 68)⟩,(R u121 Z2930 121),(R (R (R Z4451 u32 32) u96 96) u115 115)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),(R Z4756 u78 78),(R u1 Z17 1),(R u1 Z17 1)⟩,⟨Z940,Z6129,Z940,Z940⟩,⟨(R u117 Z1911 117),(R Z7155 u111 111),(R u117 Z1911 117),(R u117 Z1911 117)⟩,(R u60 (R u57 Z2950 57) 60)⟩,⟨⟨Z242,(R (R (R Z4989 u32 32) u96 96) u126 126),Z242,Z242⟩,⟨Z1125,Z6546,Z1125,Z1125⟩,⟨(R u121 Z2125 121),Z7455,(R u121 Z2125 121),(R u121 Z2125 121)⟩,Z3420⟩,⟨⟨(R u77 (R u65 Z431 65) 77),(R (R Z5421 u91 91) u106 106),(R u77 (R u65 Z431 65) 77),(R u77 (R u65 Z431 65) 77)⟩,⟨Z1340,Z6818,Z1340,Z1340⟩,⟨(R u128 (R u112 Z2497 112) 128),(R Z7719 u46 46),(R u128 (R u112 Z2497 112) 128),(R u128 (R u112 Z2497 112) 128)⟩,Z3727⟩,⟨⟨Z666,(R (R (R Z5624 u32 32) u96 96) u127 127),Z666,Z666⟩,⟨(R u65 Z1692 65),(R Z6968 u111 111),(R u65 Z1692 65),(R u65 Z1692 65)⟩,(R u53 Z2760 53),(R Z4104 u115 115)⟩⟩,⟨⟨⟨(R u4 (R u1 Z37 1) 4),(R (R Z4824 u78 78) u126 126),(R u4 (R u1 Z37 1) 4),(R u4 (R u1 Z37 1) 4)⟩,⟨(R u4 Z990 4),(R Z6218 u46 46),(R u4 Z990 4),(R u4 Z990 4)⟩,⟨Z1961,(R Z7224 u111 111),Z1961,Z1961⟩,(R u57 Z3013 57)⟩,⟨⟨Z290,(R (R Z5116 u32 32) u96 96),Z290,Z290⟩,⟨Z1167,(R Z6642 u111 111),Z1167,Z1167⟩,⟨Z2210,(R Z7519 u111 111),Z2210,Z2210⟩,Z3491⟩,⟨⟨Z515,(R (R Z5464 u91 91) u106 106),Z515,Z515⟩,⟨(R (R Z1444 u91 91) u124 124),(R Z6844 u46 46),(R (R Z1444 u91 91) u124 124),(R (R Z1444 u91 91) u124 124)⟩,⟨Z2598,(R Z7778 u46 46),Z2598,Z2598⟩,Z3786⟩,⟨⟨(R Z729 u13 13),(R (R Z5700 u115 115) u126 126),(R Z729 u13 13),(R Z729 u13 13)⟩,⟨Z1761,(R Z7006 u111 111),Z1761,Z1761⟩,(R u53 Z2822 53),(R (R (R Z4318 u32 32) u91 91) u96 96)⟩⟩,⟨⟨⟨(R u4 Z153 4),(R (R Z4858 u78 78) u127 127),(R u4 Z153 4),(R u4 Z153 4)⟩,⟨(R u53 Z1033 53),Z6350,(R u53 Z1033 53),(R u53 Z1033 53)⟩,⟨Z1986,(R Z7261 u46 46),Z1986,Z1986⟩,(R (R Z3179 u46 46) u64 64)⟩,⟨⟨Z334,(R (R Z5220 u91 91) u126 126),Z334,Z334⟩,⟨(R u120 Z1215 120),Z6720,(R u120 Z1215 120),(R u120 Z1215 120)⟩,⟨(R u60 Z2245 60),(R Z7601 u46 46),(R u60 Z2245 60),(R u60 Z2245 60)⟩,Z3583⟩,⟨⟨(R u4 Z557 4),(R Z5540 u126 126),(R u4 Z557 4),(R u4 Z557 4)⟩,⟨Z1506,(R Z6879 u46 46),Z1506,Z1506⟩,⟨(R u60 Z2680 60),(R (R Z7843 u46 46) u111 111),(R u60 Z2680 60),(R u60 Z2680 60)⟩,Z3860⟩,⟨⟨(R Z780 u48 48),(R Z5823 u115 115),(R Z780 u48 48),(R Z780 u48 48)⟩,⟨(R Z1817 u115 115),Z7070,(R Z1817 u115 115),(R Z1817 u115 115)⟩,(R u120 Z2904 120),Z4390⟩⟩,⟨⟨⟨(R u68 Z172 68),(R Z4932 u115 115),(R u68 Z172 68),(R u68 Z172 68)⟩,⟨Z1098,Z6454,Z1098,Z1098⟩,⟨(R Z2053 u56 56),(R Z7430 u46 46),(R Z2053 u56 56),(R Z2053 u56 56)⟩,Z3351⟩,⟨⟨(R u68 Z372 68),(R Z5253 u115 115),(R u68 Z372 68),(R u68 Z372 68)⟩,⟨Z1300,(R Z6745 u111 111),Z1300,Z1300⟩,⟨Z2412,(R Z7656 u46 46),Z2412,Z2412⟩,Z3645⟩,⟨⟨Z595,(R (R Z5599 u32 32) u96 96),Z595,Z595⟩,⟨Z1566,(R Z6914 u111 111),Z1566,Z1566⟩,(R u117 Z2737 117),Z3885⟩,⟨⟨Z888,Z6010,Z888,Z888⟩,⟨(R u68 Z1857 68),Z7118,(R u68 Z1857 68),(R u68 Z1857 68)⟩,(R u121 Z2934 121),(R (R (R Z4466 u32 32) u96 96) u127 127)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R (R (R Z4786 u32 32) u78 78) u96 96),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R (R Z968 u91 91) u115 115),Z6142,(R (R Z968 u91 91) u115 115),(R (R Z968 u91 91) u115 115)⟩,⟨Z1919,Z7190,Z1919,Z1919⟩,(R u57 Z2954 57)⟩,⟨⟨Z250,(R (R Z5019 u106 106) u126 126),Z250,Z250⟩,⟨Z1129,Z6578,Z1129,Z1129⟩,⟨Z2140,Z7469,Z2140,Z2140⟩,Z3427⟩,⟨⟨Z461,(R (R (R (R Z5433 u32 32) u91 91) u96 96) u106 106),Z461,Z461⟩,⟨Z1347,(R Z6825 u46 46),Z1347,Z1347⟩,⟨(R u112 (R Z2502 u111 111) 112),Z7733,(R u112 (R Z2502 u111 111) 112),(R u112 (R Z2502 u111 111) 112)⟩,Z3735⟩,⟨⟨(R (R Z677 u13 13) u46 46),(R (R (R Z5631 u32 32) u96 96) u127 127),(R (R Z677 u13 13) u46 46),(R (R Z677 u13 13) u46 46)⟩,⟨Z1706,(R Z6979 u111 111),Z1706,Z1706⟩,(R u120 (R u117 Z2780 117) 120),Z4143⟩⟩,⟨⟨⟨(R u68 (R u65 Z63 65) 68),(R (R (R Z4829 u32 32) u78 78) u96 96),(R u68 (R u65 Z63 65) 68),(R u68 (R u65 Z63 65) 68)⟩,⟨(R u68 Z1006 68),Z6298,(R u68 Z1006 68),(R u68 Z1006 68)⟩,⟨Z1966,(R Z7235 u111 111),Z1966,Z1966⟩,(R u60 Z3072 60)⟩,⟨⟨Z304,(R (R Z5121 u32 32) u96 96),Z304,Z304⟩,⟨Z1176,(R Z6662 u111 111),Z1176,Z1176⟩,⟨Z2219,Z7576,Z2219,Z2219⟩,Z3501⟩,⟨⟨Z526,(R (R Z5509 u32 32) u96 96),Z526,Z526⟩,⟨Z1448,(R Z6852 u46 46),Z1448,Z1448⟩,⟨Z2606,(R Z7792 u46 46),Z2606,Z2606⟩,Z3806⟩,⟨⟨Z736,(R Z5723 u126 126),Z736,Z736⟩,⟨Z1765,(R Z7023 u46 46),Z1765,Z1765⟩,(R u128 (R u120 Z2890 120) 128),(R Z4328 u91 91)⟩⟩,⟨⟨⟨(R u68 Z160 68),(R Z4870 u78 78),(R u68 Z160 68),(R u68 Z160 68)⟩,⟨(R u117 Z1056 117),Z6378,(R u117 Z1056 117),(R u117 Z1056 117)⟩,⟨Z2009,(R Z7279 u46 46),Z2009,Z2009⟩,(R Z3183 u46 46)⟩,⟨⟨(R u4 Z341 4),(R Z5230 u115 115),(R u4 Z341 4),(R u4 Z341 4)⟩,⟨(R Z1229 u96 96),Z6726,(R Z1229 u96 96),(R Z1229 u96 96)⟩,⟨(R u112 Z2273 112),Z7637,(R u112 Z2273 112),(R u112 Z2273 112)⟩,Z3593⟩,⟨⟨(R u4 Z564 4),Z5560,(R u4 Z564 4),(R u4 Z564 4)⟩,⟨Z1510,Z6892,Z1510,Z1510⟩,(R (R Z2716 u115 115) u124 124),Z3868⟩,⟨⟨(R u112 Z793 112),Z5958,(R u112 Z793 112),(R u112 Z793 112)⟩,⟨(R u4 Z1827 4),Z7077,(R u4 Z1827 4),(R u4 Z1827 4)⟩,(R u57 Z2917 57),(R (R (R Z4430 u32 32) u96 96) u106 106)⟩⟩,⟨⟨⟨(R u1 Z176 1),(R Z4954 u91 91),(R u1 Z176 1),(R u1 Z176 1)⟩,⟨Z1104,(R Z6478 u46 46),Z1104,Z1104⟩,⟨(R u120 Z2059 120),Z7438,(R u120 Z2059 120),(R u120 Z2059 120)⟩,Z3357⟩,⟨⟨(R u68 Z379 68),(R Z5313 u91 91),(R u68 Z379 68),(R u68 Z379 68)⟩,⟨Z1311,Z6762,Z1311,Z1311⟩,⟨Z2416,(R (R Z7682 u46 46) u111 111),Z2416,Z2416⟩,Z3677⟩,⟨⟨(R u77 Z640 77),(R (R (R Z5606 u32 32) u96 96) u126 126),(R u77 Z640 77),(R u77 Z640 77)⟩,⟨Z1570,Z6936,Z1570,Z1570⟩,(R u117 Z2742 117),(R Z3988 u78 78)⟩,⟨⟨Z897,Z6030,Z897,Z897⟩,⟨(R u68 Z1863 68),(R Z7124 u46 46),(R u68 Z1863 68),(R u68 Z1863 68)⟩,(R u121 Z2938 121),(R Z4516 u106 106)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),(R Z4604 u115 115),(R u1 Z8 1),(R u1 Z8 1)⟩,⟨Z911,(R Z6086 u46 46),Z911,Z911⟩,⟨(R u53 Z1879 53),(R Z7133 u46 46),(R u53 Z1879 53),(R u53 Z1879 53)⟩,(R u121 Z2943 121)⟩,⟨⟨(R u65 Z208 65),(R (R Z4979 u32 32) u96 96),(R u65 Z208 65),(R u65 Z208 65)⟩,⟨Z1114,Z6502,Z1114,Z1114⟩,⟨(R u120 (R u112 Z2076 112) 120),Z7445,(R u120 (R u112 Z2076 112) 120),(R u120 (R u112 Z2076 112) 120)⟩,Z3382⟩,⟨⟨(R u1 Z396 1),(R (R (R Z5342 u32 32) u96 96) u106 106),(R u1 Z396 1),(R u1 Z396 1)⟩,⟨Z1329,Z6787,Z1329,Z1329⟩,⟨Z2421,(R Z7693 u46 46),Z2421,Z2421⟩,Z3696⟩,⟨⟨(R (R u77 Z647 77) u78 78),(R (R (R (R Z5612 u32 32) u96 96) u106 106) u115 115),(R (R u77 Z647 77) u78 78),(R (R u77 Z647 77) u78 78)⟩,⟨(R (R (R Z1601 u91 91) u96 96) u127 127),(R Z6942 u46 46),(R (R (R Z1601 u91 91) u96 96) u127 127),(R (R (R Z1601 u91 91) u96 96) u127 127)⟩,(R u117 Z2748 117),(R Z4064 u91 91)⟩⟩,⟨⟨⟨(R u65 Z29 65),(R (R Z4802 u78 78) u91 91),(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R u4 Z978 4),Z6162,(R u4 Z978 4),(R u4 Z978 4)⟩,⟨(R Z1948 u46 46),(R Z7198 u46 46),(R Z1948 u46 46),(R Z1948 u46 46)⟩,(R u60 (R u57 Z3000 57) 60)⟩,⟨⟨(R Z275 u78 78),(R Z5035 u127 127),(R Z275 u78 78),(R Z275 u78 78)⟩,⟨Z1140,Z6610,Z1140,Z1140⟩,⟨(R Z2161 u46 46),(R Z7480 u111 111),(R Z2161 u46 46),(R Z2161 u46 46)⟩,Z3469⟩,⟨⟨(R Z487 u78 78),(R (R (R (R Z5441 u32 32) u91 91) u96 96) u126 126),(R Z487 u78 78),(R Z487 u78 78)⟩,⟨Z1396,Z6833,Z1396,Z1396⟩,⟨(R u121 (R u117 Z2550 117) 121),(R Z7745 u111 111),(R u121 (R u117 Z2550 117) 121),(R u121 (R u117 Z2550 117) 121)⟩,Z3756⟩,⟨⟨Z713,(R (R (R (R Z5646 u32 32) u96 96) u115 115) u127 127),Z713,Z713⟩,⟨Z1734,(R Z6989 u111 111),Z1734,Z1734⟩,(R u117 Z2789 117),(R Z4254 u91 91)⟩⟩,⟨⟨⟨(R u4 (R u1 Z91 1) 4),(R (R (R (R Z4837 u32 32) u78 78) u96 96) u127 127),(R u4 (R u1 Z91 1) 4),(R u4 (R u1 Z91 1) 4)⟩,⟨(R u68 Z1015 68),Z6318,(R u68 Z1015 68),(R u68 Z1015 68)⟩,⟨Z1973,Z7248,Z1973,Z1973⟩,(R (R u60 Z3078 60) u64 64)⟩,⟨⟨Z323,(R Z5193 u91 91),Z323,Z323⟩,⟨Z1181,(R (R Z6690 u46 46) u111 111),Z1181,Z1181⟩,⟨Z2235,(R Z7584 u46 46),Z2235,Z2235⟩,Z3546⟩,⟨⟨(R Z544 u91 91),(R (R Z5515 u32 32) u96 96),(R Z544 u91 91),(R Z544 u91 91)⟩,⟨(R Z1473 u13 13),Z6864,(R Z1473 u13 13),(R Z1473 u13 13)⟩,⟨Z2623,(R (R Z7812 u46 46) u111 111),Z2623,Z2623⟩,Z3837⟩,⟨⟨(R u77 Z745 77),(R (R Z5756 u106 106) u115 115),(R u77 Z745 77),(R u77 Z745 77)⟩,⟨Z1789,Z7038,Z1789,Z1789⟩,(R u120 Z2897 120),(R (R Z4366 u91 91) u127 127)⟩⟩,⟨⟨⟨(R u68 Z165 68),(R (R Z4889 u78 78) u115 115),(R u68 Z165 68),(R u68 Z165 68)⟩,⟨(R u117 Z1067 117),Z6406,(R u117 Z1067 117),(R u117 Z1067 117)⟩,⟨(R Z2025 u111 111),(R Z7290 u111 111),(R Z2025 u111 111),(R Z2025 u111 111)⟩,(R Z3234 u64 64)⟩,⟨⟨(R u4 Z352 4),(R (R Z5238 u32 32) u96 96),(R u4 Z352 4),(R u4 Z352 4)⟩,⟨(R u121 Z1268 121),Z6736,(R u121 Z1268 121),(R u121 Z1268 121)⟩,⟨(R (R Z2319 u13 13) u46 46),Z7644,(R (R Z2319 u13 13) u46 46),(R (R Z2319 u13 13) u46 46)⟩,Z3632⟩,⟨⟨(R u68 Z581 68),(R (R Z5589 u32 32) u96 96),(R u68 Z581 68),(R u68 Z581 68)⟩,⟨Z1531,Z6904,Z1531,Z1531⟩,(R u53 Z2726 53),Z3877⟩,⟨⟨(R u65 Z843 65),Z5982,(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R u4 Z1836 4),(R Z7091 u46 46),(R u4 Z1836 4),(R u4 Z1836 4)⟩,(R u57 Z2927 57),(R (R Z4446 u32 32) u96 96)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),(R (R Z4749 u78 78) u126 126),(R u1 Z13 1),(R u1 Z13 1)⟩,⟨Z917,Z6114,Z917,Z917⟩,⟨(R u117 Z1905 117),(R Z7141 u46 46),(R u117 Z1905 117),(R u117 Z1905 117)⟩,(R u60 (R u57 Z2947 57) 60)⟩,⟨⟨(R u77 (R u65 Z218 65) 77),(R (R Z4983 u32 32) u96 96),(R u77 (R u65 Z218 65) 77),(R u77 (R u65 Z218 65) 77)⟩,⟨Z1121,(R Z6521 u111 111),Z1121,Z1121⟩,⟨(R u57 Z2095 57),(R Z7450 u111 111),(R u57 Z2095 57),(R u57 Z2095 57)⟩,Z3413⟩,⟨⟨(R u65 Z427 65),(R (R (R Z5350 u32 32) u96 96) u126 126),(R u65 Z427 65),(R u65 Z427 65)⟩,⟨Z1337,(R Z6802 u46 46),Z1337,Z1337⟩,⟨(R u128 (R u112 Z2494 112) 128),(R Z7702 u111 111),(R u128 (R u112 Z2494 112) 128),(R u128 (R u112 Z2494 112) 128)⟩,Z3716⟩,⟨⟨(R u77 Z651 77),(R (R Z5619 u32 32) u96 96),(R u77 Z651 77),(R u77 Z651 77)⟩,⟨Z1659,Z6960,Z1659,Z1659⟩,Z2753,Z4080⟩⟩,⟨⟨⟨(R u65 Z33 65),(R Z4814 u78 78),(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R u4 Z986 4),Z6206,(R u4 Z986 4),(R u4 Z986 4)⟩,⟨Z1954,Z7216,Z1954,Z1954⟩,(R u57 Z3010 57)⟩,⟨⟨(R Z280 u78 78),(R (R Z5102 u32 32) u96 96),(R Z280 u78 78),(R Z280 u78 78)⟩,⟨Z1161,Z6630,Z1161,Z1161⟩,⟨Z2196,Z7502,Z2196,Z2196⟩,Z3475⟩,⟨⟨Z493,(R (R Z5454 u91 91) u106 106),Z493,Z493⟩,⟨(R (R Z1441 u91 91) u96 96),Z6839,(R (R Z1441 u91 91) u96 96),(R (R Z1441 u91 91) u96 96)⟩,⟨Z2581,(R Z7760 u111 111),Z2581,Z2581⟩,Z3780⟩,⟨⟨Z723,(R (R Z5670 u106 106) u126 126),Z723,Z723⟩,⟨Z1741,(R Z6997 u46 46),Z1741,Z1741⟩,(R u53 Z2819 53),(R Z4274 u106 106)⟩⟩,⟨⟨⟨(R u68 (R u65 Z117 65) 68),(R (R Z4848 u78 78) u127 127),(R u68 (R u65 Z117 65) 68),(R u68 (R u65 Z117 65) 68)⟩,⟨(R u53 Z1027 53),(R Z6334 u46 46),(R u53 Z1027 53),(R u53 Z1027 53)⟩,⟨Z1977,Z7252,Z1977,Z1977⟩,(R u57 (R u53 Z3123 53) 57)⟩,⟨⟨Z330,(R Z5210 u91 91),Z330,Z330⟩,⟨(R (R Z1207 u32 32) u56 56),Z6716,(R (R Z1207 u32 32) u56 56),(R (R Z1207 u32 32) u56 56)⟩,⟨(R Z2240 u111 111),(R Z7593 u46 46),(R Z2240 u111 111),(R Z2240 u111 111)⟩,Z3563⟩,⟨⟨(R u4 Z551 4),Z5526,(R u4 Z551 4),(R u4 Z551 4)⟩,⟨(R u77 Z1487 77),(R Z6875 u111 111),(R u77 Z1487 77),(R u77 Z1487 77)⟩,⟨Z2666,(R Z7834 u111 111),Z2666,Z2666⟩,Z3854⟩,⟨⟨Z759,(R Z5802 u115 115),Z759,Z759⟩,⟨Z1813,(R Z7049 u46 46),Z1813,Z1813⟩,(R u120 Z2901 120),Z4378⟩⟩,⟨⟨⟨(R u68 Z169 68),(R Z4922 u91 91),(R u68 Z169 68),(R u68 Z169 68)⟩,⟨Z1088,(R Z6434 u46 46),Z1088,Z1088⟩,⟨(R Z2029 u111 111),Z7424,(R Z2029 u111 111),(R Z2029 u111 111)⟩,Z3331⟩,⟨⟨(R u68 Z366 68),(R (R (R Z5245 u32 32) u96 96) u126 126),(R u68 Z366 68),(R u68 Z366 68)⟩,⟨(R u121 Z1280 121),Z6740,(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨(R Z2342 u111 111),(R Z7648 u46 46),(R Z2342 u111 111),(R Z2342 u111 111)⟩,Z3641⟩,⟨⟨(R u68 Z589 68),(R (R (R Z5596 u32 32) u96 96) u126 126),(R u68 Z589 68),(R u68 Z589 68)⟩,⟨Z1553,Z6908,Z1553,Z1553⟩,(R u53 Z2732 53),Z3882⟩,⟨⟨Z882,Z5998,Z882,Z882⟩,⟨(R u68 Z1851 68),Z7108,(R u68 Z1851 68),(R u68 Z1851 68)⟩,(R u121 Z2931 121),(R (R (R Z4462 u32 32) u96 96) u126 126)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R Z4762 u78 78),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z944,Z6130,Z944,Z944⟩,⟨(R u117 Z1913 117),(R Z7160 u111 111),(R u117 Z1913 117),(R u117 Z1913 117)⟩,(R u57 Z2951 57)⟩,⟨⟨Z243,(R (R (R Z4990 u32 32) u96 96) u127 127),Z243,Z243⟩,⟨Z1126,Z6550,Z1126,Z1126⟩,⟨(R u121 Z2126 121),(R Z7457 u46 46),(R u121 Z2126 121),(R u121 Z2126 121)⟩,Z3422⟩,⟨⟨Z440,(R Z5425 u91 91),Z440,Z440⟩,⟨Z1342,Z6819,Z1342,Z1342⟩,⟨(R u112 Z2498 112),(R Z7723 u46 46),(R u112 Z2498 112),(R u112 Z2498 112)⟩,Z3729⟩,⟨⟨Z669,(R (R Z5626 u32 32) u96 96),Z669,Z669⟩,⟨(R u65 Z1694 65),Z6972,(R u65 Z1694 65),(R u65 Z1694 65)⟩,(R u53 Z2761 53),(R Z4113 u126 126)⟩⟩,⟨⟨⟨(R u4 (R u1 Z38 1) 4),(R (R (R Z4826 u32 32) u78 78) u96 96),(R u4 (R u1 Z38 1) 4),(R u4 (R u1 Z38 1) 4)⟩,⟨(R u68 Z999 68),(R Z6222 u111 111),(R u68 Z999 68),(R u68 Z999 68)⟩,⟨Z1962,Z7225,Z1962,Z1962⟩,(R u57 Z3014 57)⟩,⟨⟨Z301,(R (R (R Z5117 u32 32) u96 96) u106 106),Z301,Z301⟩,⟨Z1169,Z6646,Z1169,Z1169⟩,⟨Z2212,Z7567,Z2212,Z2212⟩,Z3493⟩,⟨⟨Z517,(R (R Z5476 u91 91) u115 115),Z517,Z517⟩,⟨(R (R (R Z1445 u91 91) u96 96) u124 124),(R Z6845 u111 111),(R (R (R Z1445 u91 91) u96 96) u124 124),(R (R (R Z1445 u91 91) u96 96) u124 124)⟩,⟨Z2600,(R Z7783 u46 46),Z2600,Z2600⟩,Z3787⟩,⟨⟨(R u77 Z732 77),(R Z5708 u106 106),(R u77 Z732 77),(R u77 Z732 77)⟩,⟨(R Z1762 u106 106),Z7017,(R Z1762 u106 106),(R Z1762 u106 106)⟩,(R u120 (R u117 Z2835 117) 120),(R Z4322 u91 91)⟩⟩,⟨⟨⟨(R u4 Z154 4),(R (R Z4859 u78 78) u106 106),(R u4 Z154 4),(R u4 Z154 4)⟩,⟨(R u53 Z1038 53),Z6358,(R u53 Z1038 53),(R u53 Z1038 53)⟩,⟨Z1995,(R Z7262 u111 111),Z1995,Z1995⟩,(R Z3180 u64 64)⟩,⟨⟨(R u4 Z335 4),(R (R Z5222 u32 32) u96 96),(R u4 Z335 4),(R u4 Z335 4)⟩,⟨(R u120 Z1218 120),Z6722,(R u120 Z1218 120),(R u120 Z1218 120)⟩,⟨(R u60 Z2256 60),(R (R Z7627 u46 46) u111 111),(R u60 Z2256 60),(R u60 Z2256 60)⟩,Z3586⟩,⟨⟨(R u4 Z560 4),(R Z5541 u127 127),(R u4 Z560 4),(R u4 Z560 4)⟩,⟨Z1507,Z6886,Z1507,Z1507⟩,⟨(R u60 Z2681 60),(R Z7846 u111 111),(R u60 Z2681 60),(R u60 Z2681 60)⟩,Z3861⟩,⟨⟨(R (R Z783 u32 32) u48 48),(R (R Z5837 u126 126) u127 127),(R (R Z783 u32 32) u48 48),(R (R Z783 u32 32) u48 48)⟩,⟨Z1818,Z7071,Z1818,Z1818⟩,(R u128 (R u120 Z2905 120) 128),Z4398⟩⟩,⟨⟨⟨(R u68 Z173 68),(R Z4937 u91 91),(R u68 Z173 68),(R u68 Z173 68)⟩,⟨Z1100,Z6456,Z1100,Z1100⟩,⟨(R (R Z2055 u48 48) u56 56),(R Z7431 u111 111),(R (R Z2055 u48 48) u56 56),(R (R Z2055 u48 48) u56 56)⟩,Z3352⟩,⟨⟨(R u68 Z373 68),(R Z5283 u126 126),(R u68 Z373 68),(R u68 Z373 68)⟩,⟨Z1302,Z6746,Z1302,Z1302⟩,⟨Z2413,Z7667,Z2413,Z2413⟩,Z3647⟩,⟨⟨(R u77 Z637 77),(R (R Z5600 u32 32) u96 96),(R u77 Z637 77),(R u77 Z637 77)⟩,⟨Z1567,Z6915,Z1567,Z1567⟩,(R u117 Z2738 117),Z3886⟩,⟨⟨Z891,(R Z6014 u46 46),Z891,Z891⟩,⟨(R u68 Z1859 68),Z7120,(R u68 Z1859 68),(R u68 Z1859 68)⟩,(R u121 Z2935 121),(R (R (R Z4467 u32 32) u96 96) u127 127)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R Z4787 u78 78),(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R (R Z969 u91 91) u115 115),Z6146,(R (R Z969 u91 91) u115 115),(R (R Z969 u91 91) u115 115)⟩,⟨Z1924,Z7191,Z1924,Z1924⟩,(R u57 Z2955 57)⟩,⟨⟨Z251,Z5021,Z251,Z251⟩,⟨Z1131,Z6582,Z1131,Z1131⟩,⟨Z2145,(R Z7471 u111 111),Z2145,Z2145⟩,Z3428⟩,⟨⟨Z462,(R (R (R Z5434 u32 32) u91 91) u96 96),Z462,Z462⟩,⟨Z1349,(R Z6826 u111 111),Z1349,Z1349⟩,⟨Z2507,Z7735,Z2507,Z2507⟩,Z3737⟩,⟨⟨Z705,(R (R (R Z5638 u32 32) u96 96) u115 115),Z705,Z705⟩,⟨Z1712,Z6982,Z1712,Z1712⟩,(R u120 (R u117 Z2782 117) 120),Z4167⟩⟩,⟨⟨⟨(R u68 (R u65 Z64 65) 68),(R (R (R Z4830 u32 32) u78 78) u96 96),(R u68 (R u65 Z64 65) 68),(R u68 (R u65 Z64 65) 68)⟩,⟨(R u68 Z1008 68),Z6302,(R u68 Z1008 68),(R u68 Z1008 68)⟩,⟨Z1968,Z7238,Z1968,Z1968⟩,(R (R u60 Z3073 60) u64 64)⟩,⟨⟨Z306,(R (R (R Z5122 u32 32) u96 96) u115 115),Z306,Z306⟩,⟨Z1177,Z6666,Z1177,Z1177⟩,⟨Z2223,Z7578,Z2223,Z2223⟩,Z3503⟩,⟨⟨Z532,(R (R Z5510 u32 32) u96 96),Z532,Z532⟩,⟨Z1469,(R Z6853 u111 111),Z1469,Z1469⟩,⟨Z2607,Z7803,Z2607,Z2607⟩,Z3823⟩,⟨⟨Z737,(R Z5724 u127 127),Z737,Z737⟩,⟨Z1770,Z7025,Z1770,Z1770⟩,(R u128 (R u120 Z2893 120) 128),(R (R Z4330 u91 91) u106 106)⟩⟩,⟨⟨⟨(R u68 Z161 68),(R (R Z4874 u78 78) u126 126),(R u68 Z161 68),(R u68 Z161 68)⟩,⟨(R u117 Z1058 117),Z6382,(R u117 Z1058 117),(R u117 Z1058 117)⟩,⟨Z2010,(R Z7280 u111 111),Z2010,Z2010⟩,(R (R Z3184 u46 46) u64 64)⟩,⟨⟨(R u4 Z345 4),(R Z5233 u126 126),(R u4 Z345 4),(R u4 Z345 4)⟩,⟨Z1235,(R Z6727 u46 46),Z1235,Z1235⟩,⟨(R u112 Z2275 112),(R Z7639 u46 46),(R u112 Z2275 112),(R u112 Z2275 112)⟩,Z3595⟩,⟨⟨(R u4 Z566 4),(R Z5565 u127 127),(R u4 Z566 4),(R u4 Z566 4)⟩,⟨Z1517,Z6896,Z1517,Z1517⟩,(R u53 Z2721 53),Z3873⟩,⟨⟨(R (R Z805 u78 78) u96 96),Z5962,(R (R Z805 u78 78) u96 96),(R (R Z805 u78 78) u96 96)⟩,⟨(R u4 Z1828 4),(R Z7078 u46 46),(R u4 Z1828 4),(R u4 Z1828 4)⟩,(R u57 Z2918 57),(R (R (R Z4431 u32 32) u96 96) u106 106)⟩⟩,⟨⟨⟨(R u1 Z181 1),(R (R Z4956 u91 91) u106 106),(R u1 Z181 1),(R u1 Z181 1)⟩,⟨Z1105,Z6486,Z1105,Z1105⟩,⟨(R u120 (R u112 Z2064 112) 120),Z7439,(R u120 (R u112 Z2064 112) 120),(R u120 (R u112 Z2064 112) 120)⟩,Z3359⟩,⟨⟨Z384,(R (R (R Z5314 u32 32) u91 91) u96 96),Z384,Z384⟩,⟨Z1316,Z6781,Z1316,Z1316⟩,⟨Z2417,Z7688,Z2417,Z2417⟩,Z3689⟩,⟨⟨(R u77 Z641 77),(R (R (R Z5607 u32 32) u96 96) u127 127),(R u77 Z641 77),(R u77 Z641 77)⟩,⟨Z1571,Z6937,Z1571,Z1571⟩,(R u117 Z2743 117),(R Z3994 u78 78)⟩,⟨⟨Z899,Z6042,Z899,Z899⟩,⟨(R u68 Z1864 68),(R Z7125 u111 111),(R u68 Z1864 68),(R u68 Z1864 68)⟩,(R u121 Z2939 121),Z4520⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),(R Z4674 u115 115),(R u1 Z9 1),(R u1 Z9 1)⟩,⟨Z913,(R Z6090 u111 111),Z913,Z913⟩,⟨(R u53 Z1885 53),(R Z7134 u111 111),(R u53 Z1885 53),(R u53 Z1885 53)⟩,(R u121 Z2944 121)⟩,⟨⟨(R u77 (R u65 Z212 65) 77),(R (R Z4980 u32 32) u96 96),(R u77 (R u65 Z212 65) 77),(R u77 (R u65 Z212 65) 77)⟩,⟨Z1116,Z6506,Z1116,Z1116⟩,⟨Z2083,Z7447,Z2083,Z2083⟩,Z3385⟩,⟨⟨(R u65 Z415 65),(R (R Z5343 u32 32) u96 96),(R u65 Z415 65),(R u65 Z415 65)⟩,⟨Z1332,(R Z6789 u46 46),Z1332,Z1332⟩,⟨(R u112 Z2491 112),(R Z7694 u111 111),(R u112 Z2491 112),(R u112 Z2491 112)⟩,Z3707⟩,⟨⟨(R (R u77 Z648 77) u78 78),(R (R (R (R Z5615 u32 32) u96 96) u106 106) u126 126),(R (R u77 Z648 77) u78 78),(R (R u77 Z648 77) u78 78)⟩,⟨(R (R (R Z1602 u91 91) u96 96) u127 127),(R Z6943 u111 111),(R (R (R Z1602 u91 91) u96 96) u127 127),(R (R (R Z1602 u91 91) u96 96) u127 127)⟩,(R u117 Z2750 117),(R (R Z4069 u32 32) u96 96)⟩⟩,⟨⟨⟨(R u65 Z30 65),(R (R (R Z4811 u78 78) u91 91) u126 126),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R u4 Z980 4),Z6174,(R u4 Z980 4),(R u4 Z980 4)⟩,⟨(R Z1949 u46 46),(R Z7199 u111 111),(R Z1949 u46 46),(R Z1949 u46 46)⟩,(R u60 (R u57 Z3001 57) 60)⟩,⟨⟨(R Z276 u78 78),(R (R Z5060 u32 32) u96 96),(R Z276 u78 78),(R Z276 u78 78)⟩,⟨Z1143,(R Z6614 u46 46),Z1143,Z1143⟩,⟨(R Z2162 u46 46),(R (R Z7483 u46 46) u111 111),(R Z2162 u46 46),(R Z2162 u46 46)⟩,Z3470⟩,⟨⟨(R (R Z488 u78 78) u106 106),(R (R (R (R Z5442 u32 32) u91 91) u96 96) u127 127),(R (R Z488 u78 78) u106 106),(R (R Z488 u78 78) u106 106)⟩,⟨(R u60 Z1398 60),Z6834,(R u60 Z1398 60),(R u60 Z1398 60)⟩,⟨(R u121 (R u117 Z2551 117) 121),(R Z7755 u46 46),(R u121 (R u117 Z2551 117) 121),(R u121 (R u117 Z2551 117) 121)⟩,Z3763⟩,⟨⟨Z714,(R (R (R (R Z5652 u32 32) u96 96) u126 126) u127 127),Z714,Z714⟩,⟨Z1735,Z6992,Z1735,Z1735⟩,Z2806,(R (R Z4262 u32 32) u96 96)⟩⟩,⟨⟨⟨(R u4 (R u1 Z92 1) 4),(R (R Z4839 u78 78) u106 106),(R u4 (R u1 Z92 1) 4),(R u4 (R u1 Z92 1) 4)⟩,⟨(R u68 Z1016 68),Z6322,(R u68 Z1016 68),(R u68 Z1016 68)⟩,⟨Z1974,Z7249,Z1974,Z1974⟩,(R u57 (R u53 Z3110 53) 57)⟩,⟨⟨Z327,(R (R Z5195 u32 32) u96 96),Z327,Z327⟩,⟨Z1182,(R Z6694 u46 46),Z1182,Z1182⟩,⟨(R Z2236 u111 111),Z7586,(R Z2236 u111 111),(R Z2236 u111 111)⟩,Z3547⟩,⟨⟨(R Z545 u91 91),(R (R (R Z5516 u32 32) u96 96) u115 115),(R Z545 u91 91),(R Z545 u91 91)⟩,⟨(R u77 Z1476 77),(R Z6866 u111 111),(R u77 Z1476 77),(R u77 Z1476 77)⟩,⟨Z2634,(R Z7819 u46 46),Z2634,Z2634⟩,Z3839⟩,⟨⟨Z748,(R (R Z5760 u106 106) u127 127),Z748,Z748⟩,⟨Z1790,Z7042,Z1790,Z1790⟩,(R u120 Z2898 120),(R (R Z4370 u32 32) u96 96)⟩⟩,⟨⟨⟨(R u68 Z166 68),(R (R (R Z4903 u78 78) u126 126) u127 127),(R u68 Z166 68),(R u68 Z166 68)⟩,⟨(R u117 Z1069 117),Z6418,(R u117 Z1069 117),(R u117 Z1069 117)⟩,⟨Z2026,Z7417,Z2026,Z2026⟩,(R Z3235 u64 64)⟩,⟨⟨(R u4 Z353 4),(R (R Z5239 u32 32) u96 96),(R u4 Z353 4),(R u4 Z353 4)⟩,⟨(R u121 Z1270 121),Z6737,(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨(R (R Z2320 u13 13) u46 46),Z7645,(R (R Z2320 u13 13) u46 46),(R (R Z2320 u13 13) u46 46)⟩,Z3633⟩,⟨⟨(R u68 Z583 68),(R (R Z5590 u32 32) u96 96),(R u68 Z583 68),(R u68 Z583 68)⟩,⟨(R (R (R Z1549 u78 78) u96 96) u126 126),Z6905,(R (R (R Z1549 u78 78) u96 96) u126 126),(R (R (R Z1549 u78 78) u96 96) u126 126)⟩,(R u53 Z2728 53),Z3878⟩,⟨⟨(R u65 Z849 65),Z5986,(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R u4 Z1837 4),Z7096,(R u4 Z1837 4),(R u4 Z1837 4)⟩,(R u57 Z2928 57),(R (R (R Z4449 u32 32) u96 96) u115 115)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),(R (R Z4750 u78 78) u127 127),(R u1 Z14 1),(R u1 Z14 1)⟩,⟨Z935,Z6118,Z935,Z935⟩,⟨(R u117 Z1907 117),(R Z7142 u111 111),(R u117 Z1907 117),(R u117 Z1907 117)⟩,(R u60 (R u57 Z2948 57) 60)⟩,⟨⟨(R u77 (R u65 Z219 65) 77),(R (R Z4985 u32 32) u96 96),(R u77 (R u65 Z219 65) 77),(R u77 (R u65 Z219 65) 77)⟩,⟨Z1123,Z6526,Z1123,Z1123⟩,⟨(R u121 Z2121 121),Z7451,(R u121 Z2121 121),(R u121 Z2121 121)⟩,Z3417⟩,⟨⟨(R u65 Z428 65),(R (R (R Z5351 u32 32) u96 96) u127 127),(R u65 Z428 65),(R u65 Z428 65)⟩,⟨Z1338,Z6809,Z1338,Z1338⟩,⟨(R u112 Z2495 112),Z7703,(R u112 Z2495 112),(R u112 Z2495 112)⟩,Z3719⟩,⟨⟨Z663,(R (R (R Z5620 u32 32) u96 96) u115 115),Z663,Z663⟩,⟨(R u1 Z1663 1),Z6964,(R u1 Z1663 1),(R u1 Z1663 1)⟩,(R u53 Z2758 53),Z4088⟩⟩,⟨⟨⟨(R u65 Z34 65),(R Z4815 u78 78),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R u4 Z987 4),Z6210,(R u4 Z987 4),(R u4 Z987 4)⟩,⟨Z1955,Z7222,Z1955,Z1955⟩,(R u57 Z3011 57)⟩,⟨⟨Z281,Z5109,Z281,Z281⟩,⟨Z1163,Z6634,Z1163,Z1163⟩,⟨Z2198,(R Z7508 u46 46),Z2198,Z2198⟩,Z3488⟩,⟨⟨Z512,(R Z5455 u91 91),Z512,Z512⟩,⟨(R (R (R Z1442 u91 91) u96 96) u124 124),Z6840,(R (R (R Z1442 u91 91) u96 96) u124 124),(R (R (R Z1442 u91 91) u96 96) u124 124)⟩,⟨Z2582,(R (R Z7763 u46 46) u111 111),Z2582,Z2582⟩,Z3782⟩,⟨⟨Z724,(R Z5675 u115 115),Z724,Z724⟩,⟨Z1750,(R Z6998 u111 111),Z1750,Z1750⟩,(R u53 Z2820 53),(R Z4294 u115 115)⟩⟩,⟨⟨⟨(R u68 (R u65 Z118 65) 68),(R Z4850 u78 78),(R u68 (R u65 Z118 65) 68),(R u68 (R u65 Z118 65) 68)⟩,⟨(R u53 Z1030 53),(R Z6338 u111 111),(R u53 Z1030 53),(R u53 Z1030 53)⟩,⟨Z1982,(R Z7253 u46 46),Z1982,Z1982⟩,(R u121 (R u117 Z3148 117) 121)⟩,⟨⟨Z332,(R Z5213 u91 91),Z332,Z332⟩,⟨(R (R Z1208 u32 32) u56 56),Z6718,(R (R Z1208 u32 32) u56 56),(R (R Z1208 u32 32) u56 56)⟩,⟨(R Z2241 u111 111),(R Z7594 u111 111),(R Z2241 u111 111),(R Z2241 u111 111)⟩,Z3564⟩,⟨⟨(R u4 Z554 4),(R Z5530 u126 126),(R u4 Z554 4),(R u4 Z554 4)⟩,⟨Z1495,Z6876,Z1495,Z1495⟩,⟨(R u60 Z2668 60),Z7835,(R u60 Z2668 60),(R u60 Z2668 60)⟩,Z3858⟩,⟨⟨Z760,(R (R Z5809 u115 115) u126 126),Z760,Z760⟩,⟨(R Z1814 u115 115),(R Z7050 u111 111),(R Z1814 u115 115),(R Z1814 u115 115)⟩,(R u128 (R u120 Z2902 120) 128),Z4380⟩⟩,⟨⟨⟨(R u68 Z170 68),(R (R Z4924 u32 32) u96 96),(R u68 Z170 68),(R u68 Z170 68)⟩,⟨Z1093,Z6442,Z1093,Z1093⟩,⟨Z2030,Z7425,Z2030,Z2030⟩,Z3337⟩,⟨⟨(R u68 Z367 68),(R (R (R Z5246 u32 32) u96 96) u127 127),(R u68 Z367 68),(R u68 Z367 68)⟩,⟨Z1288,Z6742,Z1288,Z1288⟩,⟨(R u112 Z2376 112),(R Z7649 u111 111),(R u112 Z2376 112),(R u112 Z2376 112)⟩,Z3642⟩,⟨⟨(R u68 Z590 68),(R (R (R Z5597 u32 32) u96 96) u127 127),(R u68 Z590 68),(R u68 Z590 68)⟩,⟨Z1564,Z6912,Z1564,Z1564⟩,(R u53 Z2735 53),Z3883⟩,⟨⟨Z885,Z6002,Z885,Z885⟩,⟨(R u68 Z1853 68),(R Z7114 u46 46),(R u68 Z1853 68),(R u68 Z1853 68)⟩,(R u121 Z2932 121),(R (R (R Z4464 u32 32) u96 96) u126 126)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R (R (R Z4771 u32 32) u78 78) u96 96),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R Z966 u115 115),Z6134,(R Z966 u115 115),(R Z966 u115 115)⟩,⟨(R u117 Z1914 117),(R Z7163 u46 46),(R u117 Z1914 117),(R u117 Z1914 117)⟩,(R u57 Z2952 57)⟩,⟨⟨Z248,Z5003,Z248,Z248⟩,⟨Z1127,Z6562,Z1127,Z1127⟩,⟨(R u121 Z2128 121),(R Z7458 u111 111),(R u121 Z2128 121),(R u121 Z2128 121)⟩,Z3424⟩,⟨⟨Z453,(R (R (R Z5431 u32 32) u91 91) u96 96),Z453,Z453⟩,⟨Z1343,Z6821,Z1343,Z1343⟩,⟨(R u128 (R u112 Z2499 112) 128),Z7725,(R u128 (R u112 Z2499 112) 128),(R u128 (R u112 Z2499 112) 128)⟩,Z3732⟩,⟨⟨(R (R Z675 u13 13) u46 46),(R (R (R Z5627 u32 32) u96 96) u115 115),(R (R Z675 u13 13) u46 46),(R (R Z675 u13 13) u46 46)⟩,⟨(R u65 Z1698 65),Z6976,(R u65 Z1698 65),(R u65 Z1698 65)⟩,(R u53 Z2762 53),(R Z4115 u126 126)⟩⟩,⟨⟨⟨(R u4 (R u1 Z39 1) 4),(R (R (R Z4827 u32 32) u78 78) u96 96),(R u4 (R u1 Z39 1) 4),(R u4 (R u1 Z39 1) 4)⟩,⟨(R u68 Z1002 68),(R Z6224 u111 111),(R u68 Z1002 68),(R u68 Z1002 68)⟩,⟨Z1963,Z7228,Z1963,Z1963⟩,(R u57 Z3015 57)⟩,⟨⟨Z302,(R (R Z5118 u32 32) u96 96),Z302,Z302⟩,⟨Z1172,Z6654,Z1172,Z1172⟩,⟨Z2213,Z7568,Z2213,Z2213⟩,Z3498⟩,⟨⟨Z518,(R (R Z5494 u91 91) u115 115),Z518,Z518⟩,⟨(R (R Z1446 u96 96) u124 124),Z6846,(R (R Z1446 u96 96) u124 124),(R (R Z1446 u96 96) u124 124)⟩,⟨Z2601,(R Z7787 u46 46),Z2601,Z2601⟩,Z3789⟩,⟨⟨(R u77 Z733 77),Z5719,(R u77 Z733 77),(R u77 Z733 77)⟩,⟨(R Z1763 u106 106),(R Z7018 u46 46),(R Z1763 u106 106),(R Z1763 u106 106)⟩,(R u120 (R u117 Z2836 117) 120),(R Z4324 u91 91)⟩⟩,⟨⟨⟨(R u4 Z155 4),(R (R (R Z4866 u78 78) u106 106) u126 126),(R u4 Z155 4),(R u4 Z155 4)⟩,⟨Z1044,Z6362,Z1044,Z1044⟩,⟨Z2004,(R Z7269 u111 111),Z2004,Z2004⟩,(R (R Z3181 u46 46) u64 64)⟩,⟨⟨(R u4 Z339 4),Z5224,(R u4 Z339 4),(R u4 Z339 4)⟩,⟨(R u120 Z1221 120),Z6723,(R u120 Z1221 120),(R u120 Z1221 120)⟩,⟨(R u60 Z2258 60),Z7633,(R u60 Z2258 60),(R u60 Z2258 60)⟩,Z3589⟩,⟨⟨(R u4 Z561 4),(R Z5557 u126 126),(R u4 Z561 4),(R u4 Z561 4)⟩,⟨Z1508,Z6888,Z1508,Z1508⟩,(R u120 Z2704 120),Z3862⟩,⟨⟨(R (R Z784 u32 32) u48 48),Z5923,(R (R Z784 u32 32) u48 48),(R (R Z784 u32 32) u48 48)⟩,⟨(R u4 Z1822 4),Z7072,(R u4 Z1822 4),(R u4 Z1822 4)⟩,(R u120 Z2908 120),(R (R Z4425 u32 32) u96 96)⟩⟩,⟨⟨⟨(R u68 Z174 68),(R (R Z4939 u32 32) u96 96),(R u68 Z174 68),(R u68 Z174 68)⟩,⟨Z1101,Z6462,Z1101,Z1101⟩,⟨(R (R Z2056 u48 48) u56 56),Z7434,(R (R Z2056 u48 48) u56 56),(R (R Z2056 u48 48) u56 56)⟩,Z3353⟩,⟨⟨(R u68 Z377 68),(R Z5284 u127 127),(R u68 Z377 68),(R u68 Z377 68)⟩,⟨Z1305,(R Z6760 u46 46),Z1305,Z1305⟩,⟨Z2414,(R Z7675 u111 111),Z2414,Z2414⟩,Z3651⟩,⟨⟨(R u77 Z638 77),(R (R Z5602 u32 32) u96 96),(R u77 Z638 77),(R u77 Z638 77)⟩,⟨Z1568,Z6934,Z1568,Z1568⟩,(R u117 Z2740 117),(R Z3986 u78 78)⟩,⟨⟨Z892,(R Z6018 u111 111),Z892,Z892⟩,⟨(R u68 Z1860 68),Z7122,(R u68 Z1860 68),(R u68 Z1860 68)⟩,(R u121 Z2936 121),(R (R (R Z4468 u32 32) u96 96) u127 127)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R (R Z4794 u78 78) u115 115),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z970,Z6150,Z970,Z970⟩,⟨Z1937,Z7192,Z1937,Z1937⟩,(R u121 Z2981 121)⟩,⟨⟨Z254,(R Z5027 u126 126),Z254,Z254⟩,⟨Z1134,(R Z6586 u46 46),Z1134,Z1134⟩,⟨Z2151,Z7474,Z2151,Z2151⟩,Z3430⟩,⟨⟨Z464,(R (R (R Z5435 u32 32) u91 91) u96 96),Z464,Z464⟩,⟨Z1352,Z6829,Z1352,Z1352⟩,⟨(R u57 (R u53 Z2512 53) 57),Z7736,(R u57 (R u53 Z2512 53) 57),(R u57 (R u53 Z2512 53) 57)⟩,Z3738⟩,⟨⟨Z710,(R (R (R Z5641 u32 32) u96 96) u126 126),Z710,Z710⟩,⟨Z1723,Z6983,Z1723,Z1723⟩,(R u120 (R u117 Z2783 117) 120),(R (R Z4201 u32 32) u96 96)⟩⟩,⟨⟨⟨(R u68 (R u65 Z65 65) 68),(R (R (R Z4832 u32 32) u78 78) u96 96),(R u68 (R u65 Z65 65) 68),(R u68 (R u65 Z65 65) 68)⟩,⟨(R u68 Z1010 68),Z6306,(R u68 Z1010 68),(R u68 Z1010 68)⟩,⟨Z1970,Z7239,Z1970,Z1970⟩,(R (R u60 Z3074 60) u64 64)⟩,⟨⟨Z315,(R (R (R Z5125 u32 32) u96 96) u126 126),Z315,Z315⟩,⟨Z1178,(R Z6674 u46 46),Z1178,Z1178⟩,⟨Z2224,Z7579,Z2224,Z2224⟩,Z3505⟩,⟨⟨(R Z540 u91 91),(R (R (R Z5511 u32 32) u96 96) u106 106),(R Z540 u91 91),(R Z540 u91 91)⟩,⟨(R Z1470 u13 13),Z6858,(R Z1470 u13 13),(R Z1470 u13 13)⟩,⟨Z2608,Z7806,Z2608,Z2608⟩,Z3830⟩,⟨⟨Z739,(R Z5730 u126 126),Z739,Z739⟩,⟨Z1782,(R Z7028 u111 111),Z1782,Z1782⟩,(R u128 (R u120 Z2894 120) 128),(R Z4338 u91 91)⟩⟩,⟨⟨⟨(R u68 Z162 68),(R (R Z4875 u78 78) u127 127),(R u68 Z162 68),(R u68 Z162 68)⟩,⟨(R u117 Z1059 117),(R Z6386 u46 46),(R u117 Z1059 117),(R u117 Z1059 117)⟩,⟨Z2016,(R Z7283 u46 46),Z2016,Z2016⟩,Z3231⟩,⟨⟨(R u4 Z346 4),(R (R Z5235 u32 32) u96 96),(R u4 Z346 4),(R u4 Z346 4)⟩,⟨(R u57 Z1239 57),(R Z6728 u111 111),(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨(R (R Z2292 u106 106) u124 124),(R Z7640 u111 111),(R (R Z2292 u106 106) u124 124),(R (R Z2292 u106 106) u124 124)⟩,Z3596⟩,⟨⟨(R u68 Z574 68),(R Z5572 u115 115),(R u68 Z574 68),(R u68 Z574 68)⟩,⟨Z1518,(R Z6897 u46 46),Z1518,Z1518⟩,(R u53 Z2722 53),Z3874⟩,⟨⟨(R u1 Z814 1),Z5970,(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R u4 Z1831 4),(R Z7079 u111 111),(R u4 Z1831 4),(R u4 Z1831 4)⟩,(R u57 Z2920 57),(R (R (R Z4432 u32 32) u96 96) u106 106)⟩⟩,⟨⟨⟨(R u65 Z202 65),(R (R Z4961 u91 91) u115 115),(R u65 Z202 65),(R u65 Z202 65)⟩,⟨Z1108,Z6493,Z1108,Z1108⟩,⟨(R u120 (R u112 Z2070 112) 120),(R Z7440 u46 46),(R u120 (R u112 Z2070 112) 120),(R u120 (R u112 Z2070 112) 120)⟩,Z3373⟩,⟨⟨Z387,(R (R Z5327 u32 32) u96 96),Z387,Z387⟩,⟨Z1325,Z6782,Z1325,Z1325⟩,⟨Z2418,Z7689,Z2418,Z2418⟩,Z3690⟩,⟨⟨(R u77 Z644 77),(R (R (R Z5608 u32 32) u96 96) u106 106),(R u77 Z644 77),(R u77 Z644 77)⟩,⟨Z1572,Z6939,Z1572,Z1572⟩,(R u117 Z2744 117),(R (R (R Z3997 u32 32) u78 78) u96 96)⟩,⟨⟨Z901,Z6054,Z901,Z901⟩,⟨Z1865,Z7128,Z1865,Z1865⟩,(R u121 Z2940 121),(R Z4566 u106 106)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p22867 ok22867)
