import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H1_R1_H1_R1_H3_R1_H3_R1_H3_R1_H2_R1_H1_R1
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
private def s40217 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 3227973) (lf 855771900465889306) (lf 90117)) (node (lf 8412526037914533249156) (lf 954858784151683100) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 8412670170696942895236) (lf 9371900854828492554298) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 130307766132933) (lf 1022425979412856888) (lf 130307766132933) (lf 130307766132933))) (node (node (lf 1646737) (lf 3506547) (lf 1044938478381236284) (lf 1646737)) (node (lf 12684927117) (lf 963886874261880860) (lf 12684927117) (lf 12684927117)) (node (lf 130306155323589) (lf 1144027563506270286) (lf 130306155323589) (lf 130306155323589)) (node (lf 1941613) (lf 1153006176397639692) (lf 1941613) (lf 1941613))) (node (node (lf 1543675923) (lf 95665028186119) (lf 1153040263003439142) (lf 1543675923)) (node (lf 1482805) (lf 7896134300734210031662) (lf 1482805) (lf 1482805)) (node (lf 114912656949392) (lf 139646433362016) (lf 114912656949392) (lf 114912656949392)) (node (lf 8523800679) (lf 7674584203072756809742) (lf 8523800679) (lf 8523800679))) (node (node (lf 10404368996933625331722) (lf 113258758094926) (lf 1153049060572987452) (lf 10404368996933625331722)) (node (lf 8389107771) (lf 1135006070466150452) (lf 8389107771) (lf 8389107771)) (node (lf 14564368585) (lf 1022439171270885398) (lf 14564368585) (lf 14564368585)) (node (lf 3293453) (lf 7010591491709087449108) (lf 3293453) (lf 3293453)))) (node (node (node (lf 1335429) (lf 3244369) (lf 1153024869035114522) (lf 1335429)) (node (lf 1035923583015338118) (lf 98962489376796) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 127008023109831) (lf 1026922977138868282) (lf 127008023109831) (lf 127008023109831)) (node (lf 131407143297191) (lf 1022425980218163268) (lf 131407143297191) (lf 131407143297191))) (node (node (lf 13624270987) (lf 3441023) (lf 1044943975939375174) (lf 13624270987)) (node (lf 34637904994319) (lf 125351037190172) (lf 34637904994319) (lf 34637904994319)) (node (lf 43435743043599) (lf 1144030862041153620) (lf 43435743043599) (lf 43435743043599)) (node (lf 7584211023) (lf 8191093036038052151308) (lf 7584211023) (lf 7584211023))) (node (node (lf 46732801187861) (lf 1026919680147488820) (lf 7674701315354766327856) (lf 46732801187861)) (node (lf 101716973625493) (lf 1026916379263713326) (lf 101716973625493) (lf 101716973625493)) (node (lf 48933972254741) (lf 1022399588180606988) (lf 48933972254741) (lf 48933972254741)) (node (lf 1040507) (lf 1153024868229808142) (lf 1040507) (lf 1040507))) (node (node (lf 12819112091) (lf 1035945570965700694) (lf 8191291225207982391364) (lf 12819112091)) (node (lf 8523341883) (lf 112156629106742) (lf 8523341883) (lf 8523341883)) (node (lf 6107537437) (lf 124806382223408) (lf 6107537437) (lf 6107537437)) (node (lf 3227927) (lf 8560289130689348747284) (lf 3227927) (lf 3227927)))) (node (node (node (lf 565253) (lf 3277151) (lf 846768000148668454) (lf 565253)) (node (lf 11879653541) (lf 138546787041308) (lf 11879653541) (lf 11879653541)) (node (lf 7047159881) (lf 963882476886474828) (lf 7047159881) (lf 7047159881)) (node (lf 15638257865) (lf 1022439175700070488) (lf 15638257865) (lf 15638257865))) (node (node (lf 9961448974183116652550) (lf 113254932381701) (lf 7674638258362913259556) (lf 9961448974183116652550)) (node (lf 96218744414351) (lf 138546787516444) (lf 96218744414351) (lf 96218744414351)) (node (lf 122609439695047) (lf 117655261151318) (lf 122609439695047) (lf 122609439695047)) (node (lf 62129856913457) (lf 1153025967607234572) (lf 62129856913457) (lf 62129856913457))) (node (node (lf 10256777027746147745798) (lf 9060483126) (lf 1153043562209460272) (lf 10256777027746147745798)) (node (lf 3825655861) (lf 98962086740020) (lf 3825655861) (lf 3825655861)) (node (lf 52232641372183) (lf 124805308334094) (lf 52232641372183) (lf 52232641372183)) (node (lf 14093884496544902398014) (lf 720660612706942996) (lf 14093884496544902398014) (lf 14093884496544902398014))) (node (node (lf 14966841495) (lf 126452763508832) (lf 14966841495) (lf 14966841495)) (node (lf 4228325425) (lf 117655261069366) (lf 4228325425) (lf 4228325425)) (node (lf 53332690001999) (lf 1022420480512458788) (lf 53332690001999) (lf 53332690001999)) (node (lf 3309863) (lf 6936714444521079078934) (lf 3309863) (lf 3309863)))) (node (node (node (lf 335889) (lf 3211625) (lf 1044931881311469616) (lf 335889)) (node (lf 12550791339) (lf 112156226453532) (lf 12550791339) (lf 12550791339)) (node (lf 13893214411) (lf 954876376740692046) (lf 13893214411) (lf 13893214411)) (node (lf 109412288176133264657432618) (lf 6936642381429482881036) (lf 109412288176133264657432618) (lf 109412288176133264657432618))) (node (node (lf 5435957263) (lf 138547525812252) (lf 8191147093527231856678) (lf 5435957263)) (node (lf 7583703081) (lf 95663954509870) (lf 7583703081) (lf 7583703081)) (node (lf 62127843434569) (lf 1135032458745249882) (lf 62127843434569) (lf 62127843434569)) (node (lf 811059) (lf 8191029986742780477454) (lf 811059) (lf 811059))) (node (node (lf 12416393367) (lf 102263507779642) (lf 1153043562746331192) (lf 12416393367)) (node (lf 94905178124558541550600218) (lf 8412670159695316156468) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 972895731106496662) (lf 1022424877485293588) (lf 972895731106496662) (lf 972895731106496662)) (node (lf 3293443) (lf 972865490375082004) (lf 3293443) (lf 3293443))) (node (node (lf 12013887651) (lf 126451354222599) (lf 12013887651) (lf 12013887651)) (node (lf 14161633475) (lf 1144040757645852726) (lf 14161633475) (lf 14161633475)) (node (lf 53332690018385) (lf 1044959919260631078) (lf 53332690018385) (lf 53332690018385)) (node (lf 3359035) (lf 1153024868766679062) (lf 3359035) (lf 3359035))))) (node (node (node (node (lf 155655) (lf 3162439) (lf 1044923084815794202) (lf 155655)) (node (lf 88858040197222780681601030) (lf 1026916379263352860) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 56630687899719) (lf 9371909862027747311674) (lf 56630687899719) (lf 56630687899719)) (node (lf 1062977070778040484) (lf 1022424880169648188) (lf 1062977070778040484) (lf 1062977070778040484))) (node (node (lf 7379454317793767374980) (lf 3187075) (lf 972881983854805054) (lf 7379454317793767374980)) (node (lf 846773498378748044) (lf 1035944469373550620) (lf 846773498378748044) (lf 846773498378748044)) (node (lf 1062963875027697860) (lf 1144027563506401358) (lf 1062963875027697860) (lf 1062963875027697860)) (node (lf 8389501029) (lf 828750301762093068) (lf 8389501029) (lf 8389501029))) (node (node (lf 10134659219) (lf 98964972421172) (lf 7674674293757002055728) (lf 10134659219)) (node (lf 31339638464533) (lf 9298086850338686091310) (lf 31339638464533) (lf 31339638464533)) (node (lf 6107619411) (lf 9371981942711529554020) (lf 6107619411) (lf 6107619411)) (node (lf 7986798647) (lf 1153012773601722382) (lf 7986798647) (lf 7986798647))) (node (node (lf 15944730714125) (lf 113257214492679) (lf 1153030369009254462) (lf 15944730714125)) (node (lf 4094074909) (lf 9371972909123995729972) (lf 4094074909) (lf 4094074909)) (node (lf 6107586587) (lf 124805308432410) (lf 6107586587) (lf 6107586587)) (node (lf 3244303) (lf 8560117993903508357140) (lf 3244303) (lf 3244303)))) (node (node (node (lf 1335431) (lf 3178841) (lf 1153043560733065242) (lf 1335431)) (node (lf 3825541159) (lf 1135006070465789980) (lf 3825541159) (lf 3825541159)) (node (lf 8486466157489772093574) (lf 1144016568390123578) (lf 8486466157489772093574) (lf 8486466157489772093574)) (node (lf 1044962122311188646) (lf 1044959921273897028) (lf 1044962122311188646) (lf 1044962122311188646))) (node (node (lf 1155085) (lf 8926396423) (lf 140751448309840) (lf 1155085)) (node (lf 91277957943850287122169894) (lf 139646433181724) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (node (lf 100949364644900102929465358) (lf 1035944470044786772) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 7449927727) (lf 7010555458514021908492) (lf 7449927727) (lf 7449927727))) (node (node (lf 83418980840616371656237060) (lf 1135006071070359604) (lf 1153025970023153712) (lf 83418980840616371656237060)) (node (lf 828761849185206420) (lf 1144009971320176686) (lf 828761849185206420) (lf 828761849185206420)) (node (lf 117112149942421) (lf 1022408384273760268) (lf 117112149942421) (lf 117112149942421)) (node (lf 2089211) (lf 1153025967741452302) (lf 2089211) (lf 2089211))) (node (node (lf 14966595735) (lf 8926265434) (lf 1153035867104346182) (lf 14966595735)) (node (lf 34638576148527) (lf 1135019264605519926) (lf 34638576148527) (lf 34638576148527)) (node (lf 6510256157) (lf 124807724400708) (lf 6510256157) (lf 6510256157)) (node (lf 3162395) (lf 1153006177068728342) (lf 3162395) (lf 3162395)))) (node (node (node (lf 1613957) (lf 3490145) (lf 972868789715271718) (lf 1613957)) (node (lf 15637815465) (lf 954865381221548060) (lf 15637815465) (lf 15637815465)) (node (lf 15638012103) (lf 112157702963276) (lf 15638012103) (lf 15638012103)) (node (lf 1049465172316979368) (lf 140753059471464) (lf 1049465172316979368) (lf 1049465172316979368))) (node (node (lf 9961593105863866925062) (lf 116557292929052) (lf 7674674287159932289060) (lf 9961593105863866925062)) (node (lf 131403384938639) (lf 6862999539014284247086) (lf 131403384938639) (lf 131403384938639)) (node (lf 122609439662223) (lf 1026938370301657174) (lf 122609439662223) (lf 122609439662223)) (node (lf 13577312605488510992464) (lf 8191291194421656813580) (lf 13577312605488510992464) (lf 13577312605488510992464))) (node (node (lf 14429659287) (lf 138547391594550) (lf 8191201146618365050936) (lf 14429659287)) (node (lf 3825639465) (lf 837768492777685044) (lf 3825639465) (lf 3825639465)) (node (lf 103367511432038389123694614) (lf 1022420479036063758) (lf 103367511432038389123694614) (lf 103367511432038389123694614)) (node (lf 141304358887615) (lf 6936669407425293664276) (lf 141304358887615) (lf 141304358887615))) (node (node (lf 999903581619568790) (lf 7516979207) (lf 999903581619568790) (lf 999903581619568790)) (node (lf 175926021685304) (lf 125351037190198) (lf 175926021685304) (lf 175926021685304)) (node (lf 69825364451415) (lf 936838890701586468) (lf 69825364451415) (lf 69825364451415)) (node (lf 3440943) (lf 8191102048734865047574) (lf 3440943) (lf 3440943)))) (node (node (node (lf 598057) (lf 3391851) (lf 891813892027105336) (lf 598057)) (node (lf 11879669925) (lf 112157702848540) (lf 11879669925) (lf 11879669925)) (node (lf 13893197963) (lf 8486466157483194499150) (lf 13893197963) (lf 13893197963)) (node (lf 1941707) (lf 8559955859918876213260) (lf 1941707) (lf 1941707))) (node (node (lf 9731956877) (lf 95666437537838) (lf 7674674288259443916838) (lf 9731956877)) (node (lf 11879702673) (lf 1135002771930923054) (lf 11879702673) (lf 11879702673)) (node (lf 62127843418129) (lf 1144040757645852762) (lf 62127843418129) (lf 62127843418129)) (node (lf 2056403) (lf 7010456380421731205134) (lf 2056403) (lf 2056403))) (node (node (lf 14563877013) (lf 1144016568994218042) (lf 1153025970828460092) (lf 14563877013)) (node (lf 105016045559963) (lf 963869282746941492) (lf 105016045559963) (lf 105016045559963)) (node (lf 53332287348821) (lf 1022439171136667668) (lf 53332287348821) (lf 53332287348821)) (node (lf 3547567) (lf 6493992585651732906004) (lf 3547567) (lf 3547567))) (node (node (lf 55528894308389) (lf 1144040758250029158) (lf 55528894308389) (lf 55528894308389)) (node (lf 97926090784102505085681668) (lf 7600977394952135344186) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 827491) (lf 1130506872374657072) (lf 827491) (lf 827491)) (node (lf 3506491) (lf 1153025968278323222) (lf 3506491) (lf 3506491))))) (node (node (node (node (lf 286731) (lf 3293511) (lf 6789194537325686030362) (lf 286731)) (node (lf 96218610196643) (lf 1144009971319816220) (lf 96218610196643) (lf 96218610196643)) (node (lf 98531217821732469624815622) (lf 102262098313274) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 1892455) (lf 140752723607612) (lf 1892455) (lf 1892455))) (node (node (lf 1812062219) (lf 3416479) (lf 891820489096872004) (lf 1812062219)) (node (lf 1062952877562298508) (lf 117653784674332) (lf 1062952877562298508) (lf 1062952877562298508)) (node (lf 1062962225558880396) (lf 116554675732564) (lf 1062962225558880396) (lf 1062962225558880396)) (node (lf 15906676941) (lf 891800696545394700) (lf 15906676941) (lf 15906676941))) (node (node (lf 10403111059) (lf 954862085975212084) (lf 7010609521500759752752) (lf 10403111059)) (node (lf 103916265447603) (lf 954858786031042606) (lf 103916265447603) (lf 103916265447603)) (node (lf 14430134467) (lf 1135033558256975974) (lf 14430134467) (lf 14430134467)) (node (lf 17248755897) (lf 8191147080333092323342) (lf 17248755897) (lf 17248755897))) (node (node (lf 1946378253) (lf 116557158940756) (lf 1153040264614051902) (lf 1946378253)) (node (lf 12685107381) (lf 1144013269855240244) (lf 12685107381) (lf 12685107381)) (node (lf 6510305365) (lf 1022424877887946778) (lf 6510305365) (lf 6510305365)) (node (lf 3178773) (lf 1153024868632461332) (lf 3178773) (lf 3178773)))) (node (node (node (lf 1597579) (lf 3342681) (lf 846766900637040676) (lf 1597579)) (node (lf 7046766629) (lf 113254932594716) (lf 7046766629) (lf 7046766629)) (node (lf 5436416071) (lf 8412643151291691417676) (lf 5436416071) (lf 5436416071)) (node (lf 57731273498697) (lf 1022439174492110918) (lf 57731273498697) (lf 57731273498697))) (node (node (lf 9887797112474035109892) (lf 98959536390151) (lf 1044957170078908510) (lf 9887797112474035109892)) (node (lf 105015240155307) (lf 138546787385372) (lf 105015240155307) (lf 105015240155307)) (node (lf 122609573945547) (lf 9372081013107238862932) (lf 122609573945547) (lf 122609573945547)) (node (lf 17114718439) (lf 1153018271025725452) (lf 17114718439) (lf 17114718439))) (node (node (lf 810731505810817156) (lf 113258757996598) (lf 7674737344151785357360) (lf 810731505810817156)) (node (lf 34638441930775) (lf 1135002771931267118) (lf 34638441930775) (lf 34638441930775)) (node (lf 972894631594852500) (lf 1022424876948422668) (lf 972894631594852500) (lf 972894631594852500)) (node (lf 141304224653501) (lf 1153030365788028942) (lf 141304224653501) (lf 141304224653501))) (node (node (lf 10403111055) (lf 125353386082394) (lf 1153049062854688862) (lf 10403111055)) (node (lf 11732696719070832541742) (lf 1135020364117164086) (lf 11732696719070832541742) (lf 11732696719070832541742)) (node (lf 8389304397) (lf 124809469231198) (lf 8389304397) (lf 8389304397)) (node (lf 3195173) (lf 828750302433181718) (lf 3195173) (lf 3195173)))) (node (node (node (lf 319495) (lf 3424613) (lf 828759099197292592) (lf 319495)) (node (lf 3959808043) (lf 1026922976333217820) (lf 3959808043) (lf 3959808043)) (node (lf 14564335817) (lf 1035940071327137868) (lf 14564335817) (lf 14564335817)) (node (lf 893003) (lf 6493893502061884063756) (lf 893003) (lf 893003))) (node (node (lf 11745222795) (lf 6442680325) (lf 7674701308757696561188) (lf 11745222795)) (node (lf 8781442908838841073806) (lf 8412526041208705155118) (lf 8781442908838841073806) (lf 8781442908838841073806)) (node (lf 8191291231262545068174) (lf 9372081014206750490710) (lf 8191291231262545068174) (lf 8191291231262545068174)) (node (lf 13577312605488242360368) (lf 720657313769357326) (lf 13577312605488242360368) (lf 13577312605488242360368))) (node (node (lf 1677910037) (lf 918836587491065914) (lf 8191210153817619808312) (lf 1677910037)) (node (lf 12416622745) (lf 7600977391653600460852) (lf 12416622745) (lf 12416622745)) (node (lf 122610110881991) (lf 1022439170734014478) (lf 122610110881991) (lf 122610110881991)) (node (lf 1153061709118554302) (lf 1153006176934510612) (lf 1153061709118554302) (lf 1153061709118554302))) (node (node (lf 10805772432) (lf 139646903238752) (lf 10805772432) (lf 10805772432)) (node (lf 1597507) (lf 125351037239350) (lf 1597507) (lf 1597507)) (node (lf 12913288357932669026382) (lf 1022418281623388198) (lf 12913288357932669026382) (lf 12913288357932669026382)) (node (lf 3424565) (lf 7674638250666331865110) (lf 3424565) (lf 3424565)))) (node (node (node (lf 1384583) (lf 3408241) (lf 1044936279357980728) (lf 1384583)) (node (lf 11476967565) (lf 963883575726948380) (lf 11476967565) (lf 11476967565)) (node (lf 5436448837) (lf 113256140849230) (lf 5436448837) (lf 5436448837)) (node (lf 1958091) (lf 8191029985643268849676) (lf 1958091) (lf 1958091))) (node (node (lf 10805715085) (lf 927837189676056622) (lf 7674701309857208188966) (lf 10805715085)) (node (lf 3959857203) (lf 837765194645454894) (lf 3959857203) (lf 3959857203)) (node (lf 101553901283135817486237712) (lf 1035953265466703968) (lf 101553901283135817486237712) (lf 101553901283135817486237712)) (node (lf 1728691) (lf 846764700405825550) (lf 1728691) (lf 1728691))) (node (node (lf 7969822190145161576596) (lf 112159112298572) (lf 8191246184813662093372) (lf 7969822190145161576596)) (node (lf 9224227824150620029098) (lf 1026919677798596660) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 103971162662587912732344344) (lf 1022407285433204758) (lf 103971162662587912732344344) (lf 103971162662587912732344344)) (node (lf 3227913) (lf 8560027921910960783380) (lf 3227913) (lf 3227913))) (node (node (lf 10773348927599102173188) (lf 139646903238768) (lf 10773348927599102173188) (lf 10773348927599102173188)) (node (lf 117111747289283) (lf 9298077849736501100602) (lf 117111747289283) (lf 117111747289283)) (node (lf 1859779) (lf 1022431476434206768) (lf 1859779) (lf 1859779)) (node (lf 3375425) (lf 8191246163922941165590) (lf 3375425) (lf 3375425))))) (node (node (node (node (lf 548899) (lf 3440975) (lf 8191147086930162090010) (lf 548899)) (node (lf 783718705347707014) (lf 927840484519739420) (lf 783718705347707014) (lf 783718705347707014)) (node (lf 127008023060679) (lf 1035930175722487866) (lf 127008023060679) (lf 127008023060679)) (node (lf 108203214782563297027211302) (lf 1022439173955239998) (lf 108203214782563297027211302) (lf 108203214782563297027211302))) (node (node (lf 11476770955) (lf 3539325) (lf 1044942876427747396) (lf 11476770955)) (node (lf 26941189349391) (lf 117655261069340) (lf 26941189349391) (lf 26941189349391)) (node (lf 44535523139599) (lf 1026937269984690260) (lf 44535523139599) (lf 44535523139599)) (node (lf 1941709) (lf 1044923083876270092) (lf 1941709) (lf 1941709))) (node (node (lf 14161240211) (lf 98962086723591) (lf 7969840213335401267248) (lf 14161240211)) (node (lf 103915996995733) (lf 963865984212058158) (lf 103915996995733) (lf 103915996995733)) (node (lf 5704933445) (lf 124805710831654) (lf 5704933445) (lf 5704933445)) (node (lf 17181638840) (lf 8191183109130111352846) (lf 17181638840) (lf 17181638840))) (node (node (lf 4093878293) (lf 117653784674311) (lf 7674737355146901635140) (lf 4093878293)) (node (lf 138551150198964) (lf 102261024309302) (lf 138551150198964) (lf 138551150198964)) (node (lf 6107603021) (lf 140752723329050) (lf 6107603021) (lf 6107603021)) (node (lf 3293461) (lf 7674728321559367811092) (lf 3293461) (lf 3293461)))) (node (node (node (lf 7158066364012550996100) (lf 3473755) (lf 999889287967916068) (lf 7158066364012550996100)) (node (lf 11342766245) (lf 6442893340) (lf 11342766245) (lf 11342766245)) (node (lf 5973286981) (lf 954875277229064268) (lf 5973286981) (lf 5973286981)) (node (lf 13282128667113555558440) (lf 1022439175163199568) (lf 13282128667113555558440) (lf 13282128667113555558440))) (node (node (lf 13758505101) (lf 102263507337244) (lf 7674593222366639472676) (lf 13758505101)) (node (lf 131403519221927) (lf 1144039658134208540) (lf 131403519221927) (lf 131403519221927)) (node (lf 114912858267791) (lf 1135024762163773526) (lf 114912858267791) (lf 114912858267791)) (node (lf 17114718383) (lf 7674692288364302270476) (lf 17114718383) (lf 17114718383))) (node (node (lf 954862087250813060) (lf 8926216246) (lf 8560226095687728234544) (lf 954862087250813060)) (node (lf 93696104730989123407855654) (lf 1035923579323858990) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 52232775721043) (lf 1022439170599796748) (lf 52232775721043) (lf 52232775721043)) (node (lf 139105000063164) (lf 1153043559927758862) (lf 139105000063164) (lf 139105000063164))) (node (node (lf 14966546575) (lf 138547525812314) (lf 14966546575) (lf 14966546575)) (node (lf 17114325167) (lf 1144030862041055286) (lf 17114325167) (lf 17114325167)) (node (lf 1826911) (lf 17181925536) (lf 1826911) (lf 1826911)) (node (lf 3162407) (lf 972865490509299734) (lf 3162407) (lf 3162407)))) (node (node (node (lf 1368199) (lf 3424615) (lf 891809493980594224) (lf 1368199)) (node (lf 1400995) (lf 1144016568389681180) (lf 1400995) (lf 1400995)) (node (lf 5302231115) (lf 9298185946023162839116) (lf 5302231115) (lf 5302231115)) (node (lf 909355) (lf 720657313635139596) (lf 909355) (lf 909355))) (node (node (lf 7600842263877932630150) (lf 126452763508764) (lf 6789194543922755797030) (lf 7600842263877932630150)) (node (lf 1450033) (lf 837765192095285294) (lf 1450033) (lf 1450033)) (node (lf 8781650092016033906830) (lf 138546787385434) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 958547) (lf 7674512145478718750734) (lf 958547) (lf 958547))) (node (node (lf 5972893717) (lf 102261024309253) (lf 8560172056890246201400) (lf 5972893717)) (node (lf 33539064422427) (lf 927840485727911988) (lf 33539064422427) (lf 33539064422427)) (node (lf 118211661586583) (lf 1022408384810631188) (lf 118211661586583) (lf 118211661586583)) (node (lf 17249067261) (lf 828750302298963988) (lf 17249067261) (lf 17249067261))) (node (node (lf 11476967587) (lf 125351842578439) (lf 11476967587) (lf 11476967587)) (node (lf 13624713411) (lf 139646433230902) (lf 13624713411) (lf 13624713411)) (node (lf 17114587343) (lf 1022425978204897318) (lf 17114587343) (lf 17114587343)) (node (lf 3522871) (lf 7674674279463350894614) (lf 3522871) (lf 3522871)))) (node (node (node (lf 1384581) (lf 3539313) (lf 891816091050360892) (lf 1384581)) (node (lf 15906250917) (lf 1035941170838618140) (lf 15906250917) (lf 15906250917)) (node (lf 100344827885064449117683724) (lf 1026933971449806926) (lf 100344827885064449117683724) (lf 100344827885064449117683724)) (node (lf 2056395) (lf 6936669403027247153164) (lf 2056395) (lf 2056395))) (node (node (lf 14027071633) (lf 95666437881902) (lf 7674728331454972461094) (lf 14027071633)) (node (lf 12148170899) (lf 918829987535618094) (lf 12148170899) (lf 12148170899)) (node (lf 941365585509941392) (lf 126451354222688) (lf 941365585509941392) (lf 941365585509941392)) (node (lf 8389566517) (lf 972865489972428814) (lf 8389566517) (lf 8389566517))) (node (node (lf 32437539397643) (lf 1135019265209892940) (lf 1153035866433257532) (lf 32437539397643)) (node (lf 9224227823600260169882) (lf 1144013269855060020) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 119311441764553) (lf 1022424877619511318) (lf 119311441764553) (lf 119311441764553)) (node (lf 3178765) (lf 7010555462912068419604) (lf 3178765) (lf 3178765))) (node (node (lf 125906229436579) (lf 95661135872028) (lf 125906229436579) (lf 125906229436579)) (node (lf 125907840344261) (lf 9298086856935755857978) (lf 125907840344261) (lf 125907840344261)) (node (lf 64328477483045) (lf 140754334122032) (lf 64328477483045) (lf 64328477483045)) (node (lf 3522881) (lf 1153043560464629782) (lf 3522881) (lf 3522881)))))) (node (node (node (node (node (lf 155653) (lf 3260741) (lf 936836693758705690) (lf 155653)) (node (lf 1368103) (lf 963865983540641820) (lf 1368103) (lf 1368103)) (node (lf 8412670172895966150788) (lf 963872580879171642) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 130307766132901) (lf 1022439173552586808) (lf 130307766132901) (lf 130307766132901))) (node (node (lf 1384601) (lf 3539315) (lf 140750106132540) (lf 1384601)) (node (lf 15906349221) (lf 116554273030172) (lf 15906349221) (lf 15906349221)) (node (lf 114912724033677) (lf 9298194954321929224270) (lf 114912724033677) (lf 114912724033677)) (node (lf 7584194661) (lf 738678309214519308) (lf 7584194661) (lf 7584194661))) (node (node (lf 1812111379) (lf 1135002772535476270) (lf 1153043561538371622) (lf 1812111379)) (node (lf 31339638579237) (lf 927837186790375470) (lf 31339638579237) (lf 31339638579237)) (node (lf 1728595) (lf 1144052852273938528) (lf 1728595) (lf 1728595)) (node (lf 8523800663) (lf 8191093037137563779086) (lf 8523800663) (lf 8523800663))) (node (node (lf 12550627475) (lf 113258623926350) (lf 7674728344649111994430) (lf 12550627475)) (node (lf 33539064504349) (lf 1144013269855109172) (lf 33539064504349) (lf 33539064504349)) (node (lf 14564368537) (lf 1130525562327777302) (lf 14564368537) (lf 14564368537)) (node (lf 3326221) (lf 7231952420594004721684) (lf 3326221) (lf 3326221)))) (node (node (node (lf 1597573) (lf 3342673) (lf 8191291202118238208026) (lf 1597573)) (node (lf 1384489) (lf 1026919677798285340) (lf 1384489) (lf 1384489)) (node (lf 7896134315035445444742) (lf 9298185936127558189114) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 1071984270166999238) (lf 1022431477776384068) (lf 1071984270166999238) (lf 1071984270166999238))) (node (node (lf 11476885643) (lf 3473791) (lf 972891879459455056) (lf 11476885643)) (node (lf 61026184060943) (lf 126450683035676) (lf 61026184060943) (lf 61026184060943)) (node (lf 52232104501263) (lf 1026937270790029396) (lf 52232104501263) (lf 52232104501263)) (node (lf 7584210991) (lf 7010510422517748121612) (lf 7584210991) (lf 7584210991))) (node (node (lf 83417800140907063963435012) (lf 1035926879268028468) (lf 7969849220534656024624) (lf 83417800140907063963435012)) (node (lf 103915996881045) (lf 1035923578652672046) (lf 103915996881045) (lf 103915996881045)) (node (lf 5704818709) (lf 1022401787203895308) (lf 5704818709) (lf 5704818709)) (node (lf 1007707) (lf 7674701296663068655630) (lf 1007707) (lf 1007707))) (node (node (lf 14966595739) (lf 117656670568534) (lf 8560226106682844512324) (lf 14966595739)) (node (lf 4228309039) (lf 1026932871938015286) (lf 4228309039) (lf 4228309039)) (node (lf 8389353501) (lf 124806919094328) (lf 8389353501) (lf 8389353501)) (node (lf 3277079) (lf 1153043560330412052) (lf 3277079) (lf 3277079)))) (node (node (node (lf 1155205) (lf 3318163) (lf 855775199403425830) (lf 1155205)) (node (lf 12416524453) (lf 139646432886812) (lf 12416524453) (lf 12416524453)) (node (lf 13490512069) (lf 112156629221452) (lf 13490512069) (lf 13490512069)) (node (lf 15638257833) (lf 1044959923018727518) (lf 15638257833) (lf 15638257833))) (node (node (lf 9961593089371192508422) (lf 113254932381703) (lf 1153018272636338212) (lf 9961593089371192508422)) (node (lf 105015105904783) (lf 139646433361948) (lf 105015105904783) (lf 105015105904783)) (node (lf 113813078204559) (lf 1135024762163822678) (lf 113813078204559) (lf 113813078204559)) (node (lf 62129722695761) (lf 8191237151226128269324) (lf 62129722695761) (lf 62129722695761))) (node (node (lf 84023517546404981246148614) (lf 125353251864630) (lf 1153049059767681072) (lf 84023517546404981246148614)) (node (lf 31339772813353) (lf 98962489393204) (lf 31339772813353) (lf 31339772813353)) (node (lf 103367511432038939215151174) (lf 1022408384407977998) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 14093884496544365527102) (lf 6051225691885624573972) (lf 14093884496544365527102) (lf 14093884496544365527102))) (node (node (lf 14966841487) (lf 126452897726560) (lf 14966841487) (lf 14966841487)) (node (lf 4094107697) (lf 1135024762163740726) (lf 4094107697) (lf 4094107697)) (node (lf 69825498701911) (lf 1022424878559035428) (lf 69825498701911) (lf 69825498701911)) (node (lf 3326247) (lf 8191093041535610290198) (lf 3326247) (lf 3326247)))) (node (node (node (lf 598033) (lf 3309929) (lf 140749300826160) (lf 598033)) (node (lf 11745452171) (lf 112156629106716) (lf 11745452171) (lf 11745452171)) (node (lf 13758980291) (lf 963883575995449422) (lf 13758980291) (lf 13758980291)) (node (lf 1958125) (lf 7231790286609372577804) (lf 1958125) (lf 1958125))) (node (node (lf 3288473613) (lf 139646903238684) (lf 8560081975002093977638) (lf 3288473613)) (node (lf 7583703057) (lf 1026916379263418414) (lf 7583703057) (lf 7583703057)) (node (lf 62128917192783) (lf 1144039658134208602) (lf 62128917192783) (lf 62128917192783)) (node (lf 679987) (lf 720660612304289806) (lf 679987) (lf 679987))) (node (node (lf 14563877015) (lf 102262098051079) (lf 7231979464182001549372) (lf 14563877015)) (node (lf 94905178115550791936065562) (lf 954862084565925940) (lf 94905178115550791936065562) (lf 94905178115550791936065562)) (node (lf 999917878962077846) (lf 1022425976996937748) (lf 999917878962077846) (lf 999917878962077846)) (node (lf 3326211) (lf 999887088139354132) (lf 3326211) (lf 3326211))) (node (node (lf 8338730055520019054755) (lf 1135033558861054054) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 8338874188302428700867) (lf 138546787516470) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 6510288977) (lf 140752723427366) (lf 6510288977) (lf 6510288977)) (node (lf 3391803) (lf 7674701301061115166742) (lf 3391803) (lf 3391803))))) (node (node (node (node (lf 286727) (lf 3211591) (lf 140748227035162) (lf 286727)) (node (lf 88859811084653856798556166) (lf 1035923578652311580) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 56630687948871) (lf 102261024571450) (lf 56630687948871) (lf 56630687948871)) (node (lf 8707908163813707907236) (lf 1022425979681292348) (lf 8707908163813707907236) (lf 8707908163813707907236))) (node (node (lf 1138699) (lf 3219847) (lf 999903581619077182) (lf 1138699)) (node (lf 1062952877965000868) (lf 116555749425180) (lf 1062952877965000868) (lf 1062952877965000868)) (node (lf 936861435992506508) (lf 963886874530332756) (lf 936861435992506508) (lf 936861435992506508)) (node (lf 7315693645) (lf 846764700271607820) (lf 7315693645) (lf 7315693645))) (node (node (lf 10403094675) (lf 98965106638900) (lf 8191183127821809025072) (lf 10403094675)) (node (lf 33538661720085) (lf 9371873826633658515502) (lf 33538661720085) (lf 33538661720085)) (node (lf 14430150867) (lf 1135032458745348196) (lf 14430150867) (lf 14430150867)) (node (lf 7986667575) (lf 6789194530728616263694) (lf 7986667575) (lf 7986667575))) (node (node (lf 33537051025429) (lf 1135020364721520718) (lf 8191291221909447508030) (lf 33537051025429)) (node (lf 8389107765) (lf 9298194940028278063156) (lf 8389107765) (lf 8389107765)) (node (lf 6107521051) (lf 1022408385213284378) (lf 6107521051) (lf 6107521051)) (node (lf 3260687) (lf 1153022669609173012) (lf 3260687) (lf 3260687)))) (node (node (node (lf 1597575) (lf 3211609) (lf 1153049058291286042) (lf 1597575)) (node (lf 7046766631) (lf 1144013269854748700) (lf 7046766631) (lf 7046766631)) (node (lf 8486466157489704943750) (lf 9372080998813587701818) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 1071983720075411622) (lf 140752723673156) (lf 1071983720075411622) (lf 1071983720075411622))) (node (node (lf 9887580933094851559428) (lf 95666437472284) (lf 999917875270238296) (lf 9887580933094851559428)) (node (lf 91277957943850287122169870) (lf 125351037239324) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 100949364644900102929432590) (lf 9371981933915436531796) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 8523735119) (lf 7231916387398939181068) (lf 8523735119) (lf 8523735119))) (node (node (lf 117108257235091) (lf 1144013270325116980) (lf 7674728336952530599984) (lf 117108257235091)) (node (lf 846776247694688404) (lf 1026916379263762478) (lf 846776247694688404) (lf 846776247694688404)) (node (lf 119311307415701) (lf 1022413881831981068) (lf 119311307415701) (lf 119311307415701)) (node (lf 2056379) (lf 7305793436785970806798) (lf 2056379) (lf 2056379))) (node (node (lf 12819112079) (lf 6443188231) (lf 1153043563685855302) (lf 12819112079)) (node (lf 69823216705591) (lf 113255738097718) (lf 69823216705591) (lf 69823216705591)) (node (lf 8389402701) (lf 124807858618438) (lf 8389402701) (lf 8389402701)) (node (lf 3244315) (lf 738678309885607958) (lf 3244315) (lf 3244315)))) (node (node (node (lf 1105927) (lf 3514795) (lf 999890387479543846) (lf 1105927)) (node (lf 15637881001) (lf 963872580610506780) (lf 15637881001) (lf 15637881001)) (node (lf 14027399365) (lf 1135019264605634636) (lf 14027399365) (lf 14027399365)) (node (lf 909421) (lf 140754334580840) (lf 909421) (lf 909421))) (node (node (lf 11745239183) (lf 117656804573212) (lf 7010609514903689986084) (lf 11745239183)) (node (lf 131404458745999) (lf 7600869301964008489006) (lf 131404458745999) (lf 131404458745999)) (node (lf 131405532684431) (lf 9371972927815693402198) (lf 131405532684431) (lf 131405532684431)) (node (lf 13577312605488510992432) (lf 1153035863212032012) (lf 13577312605488510992432) (lf 13577312605488510992432))) (node (node (lf 14429642899) (lf 138547525812278) (lf 1153024871048380472) (lf 14429642899)) (node (lf 3825639449) (lf 837768493180338228) (lf 3825639449) (lf 3825639449)) (node (lf 122610110882003) (lf 1022424877082640398) (lf 122610110882003) (lf 122610110882003)) (node (lf 141304358756543) (lf 7674539170375017906196) (lf 141304358756543) (lf 141304358756543))) (node (node (lf 999903581619568782) (lf 9060614240) (lf 999903581619568782) (lf 999903581619568782)) (node (lf 175926021685296) (lf 126450683035702) (lf 175926021685296) (lf 175926021685296)) (node (lf 69825364451407) (lf 140752723410980) (lf 69825364451407) (lf 69825364451407)) (node (lf 3457327) (lf 1153012774138593302) (lf 3457327) (lf 3457327)))) (node (node (node (lf 79791760605869320014184452) (lf 3457387) (lf 936849888300892216) (lf 79791760605869320014184452)) (node (lf 12685025451) (lf 1135019264605519900) (lf 12685025451) (lf 12685025451)) (node (lf 927853687049044106) (lf 963883577471844430) (lf 927853687049044106) (lf 927853687049044106)) (node (lf 1941675) (lf 1153002877862707212) (lf 1941675) (lf 1941675))) (node (node (lf 10805715087) (lf 95666571755566) (lf 8560118003799113007142) (lf 10805715087)) (node (lf 97318457376912) (lf 1144009971319881774) (lf 97318457376912) (lf 97318457376912)) (node (lf 62128917192777) (lf 138546787516506) (lf 62128917192777) (lf 62128917192777)) (node (lf 2056371) (lf 747685508603494414) (lf 2056371) (lf 2056371))) (node (node (lf 12416458905) (lf 927853682350473292) (lf 8191237177614407335996) (lf 12416458905)) (node (lf 103916399648923) (lf 9298122882434240004148) (lf 103916399648923) (lf 103916399648923)) (node (lf 53332287348809) (lf 1044959918052671508) (lf 53332287348809) (lf 53332287348809)) (node (lf 3383707) (lf 7010501419716539875348) (lf 3383707) (lf 3383707))) (node (node (lf 10773132748219717271556) (lf 138546787516421) (lf 10773132748219717271556) (lf 10773132748219717271556)) (node (lf 97926681079912863791333380) (lf 918836584605384762) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 843875) (lf 1022424879364341808) (lf 843875) (lf 843875)) (node (lf 3522875) (lf 7674728322658879438870) (lf 3522875) (lf 3522875))))) (node (node (node (node (lf 548875) (lf 3342663) (lf 6936768489915630878746) (lf 548875)) (node (lf 127004935774371) (lf 98959670804508) (lf 127004935774371) (lf 127004935774371)) (node (lf 98531217821735768226848774) (lf 1135009369000984634) (lf 98531217821735768226848774) (lf 98531217821735768226848774)) (node (lf 57731273252903) (lf 140754334220348) (lf 57731273252903) (lf 57731273252903))) (node (node (lf 2885902347) (lf 3441021) (lf 936856485370658884) (lf 2885902347)) (node (lf 1062952877964951692) (lf 117654187327516) (lf 1062952877964951692) (lf 1062952877964951692)) (node (lf 1062963875027648652) (lf 116555749474388) (lf 1062963875027648652) (lf 1062963875027648652)) (node (lf 1941733) (lf 936836692819181580) (lf 1941733) (lf 1941733))) (node (node (lf 12013723795) (lf 963869285229969460) (lf 7231970450385677025328) (lf 12013723795)) (node (lf 101716973740197) (lf 9298113871936450363438) (lf 101716973740197) (lf 101716973740197)) (node (lf 14430134419) (lf 1144040757645934694) (lf 14430134419) (lf 14430134419)) (node (lf 15638143161) (lf 8560081961807954444302) (lf 15638143161) (lf 15638143161))) (node (node (lf 4093878299) (lf 1135023663256404052) (lf 8560289153779092930622) (lf 4093878299)) (node (lf 139100906021045) (lf 9372080995515052818484) (lf 139100906021045) (lf 139100906021045)) (node (lf 6510305357) (lf 1022425977399590938) (lf 6510305357) (lf 6510305357)) (node (lf 3195157) (lf 7674701299961603538964) (lf 3195157) (lf 3195157)))) (node (node (node (lf 1335443) (lf 3359067) (lf 855774099891798052) (lf 1335443)) (node (lf 3825606697) (lf 116553870131228) (lf 3825606697) (lf 3825606697)) (node (lf 5973286983) (lf 8486430127586663841868) (lf 5973286983) (lf 5973286983)) (node (lf 57731273498665) (lf 1044959921408114758) (lf 57731273498665) (lf 57731273498665))) (node (node (lf 9887797112474236461060) (lf 98965106622492) (lf 140752387833950) (lf 9887797112474236461060)) (node (lf 97318524510351) (lf 139646433230876) (lf 97318524510351) (lf 97318524510351)) (node (lf 114912858300559) (lf 117654187360342) (lf 114912858300559) (lf 114912858300559)) (node (lf 16040911055) (lf 7674674273965792755724) (lf 16040911055) (lf 16040911055))) (node (node (lf 954846693886673028) (lf 116557158711350) (lf 1153030368069730352) (lf 954846693886673028)) (node (lf 31339772698647) (lf 1144009971320225838) (lf 31339772698647) (lf 31339772698647)) (node (lf 117112082825364) (lf 1022425976460066828) (lf 117112082825364) (lf 117112082825364)) (node (lf 140754468946156) (lf 8191291195521168441358) (lf 140754468946156) (lf 140754468946156))) (node (node (lf 12819062935) (lf 126452897726554) (lf 12819062935) (lf 12819062935)) (node (lf 12819325103) (lf 116554273030198) (lf 12819325103) (lf 12819325103)) (node (lf 5704884253) (lf 138003608764510) (lf 5704884253) (lf 5704884253)) (node (lf 3227941) (lf 846764700942696470) (lf 3227941) (lf 3227941)))) (node (node (node (lf 581639) (lf 3457381) (lf 846773497706807344) (lf 581639)) (node (lf 3959775267) (lf 1035930175722176540) (lf 3959775267) (lf 3959775267)) (node (lf 15638077641) (lf 112157703012428) (lf 15638077641) (lf 15638077641)) (node (lf 892971) (lf 7010402336126691033100) (lf 892971) (lf 892971))) (node (node (lf 13892706443) (lf 8926265372) (lf 8191210142822503530532) (lf 13892706443)) (node (lf 8781505959783715651726) (lf 8486313017503677579310) (lf 8781505959783715651726) (lf 8781505959783715651726)) (node (lf 8781587041621250719886) (lf 125351037239386) (lf 8781587041621250719886) (lf 8781587041621250719886)) (node (lf 13577312604388730732592) (lf 6124985643284297842702) (lf 13577312604388730732592) (lf 13577312604388730732592))) (node (node (lf 3825410071) (lf 954865384510095418) (lf 1153025970560024632) (lf 3825410071)) (node (lf 101716906541208) (lf 918833286070501428) (lf 101716906541208) (lf 101716906541208)) (node (lf 122610110881943) (lf 140752723230734) (lf 122610110881943) (lf 122610110881943)) (node (lf 1153061709118423230) (lf 738678309751390228) (lf 1153061709118423230) (lf 1153061709118423230))) (node (node (lf 1335331) (lf 139647037456480) (lf 1335331) (lf 1335331)) (node (lf 4765294659) (lf 126450683084854) (lf 4765294659) (lf 4765294659)) (node (lf 140202699579599) (lf 1022420480646676518) (lf 140202699579599) (lf 140202699579599)) (node (lf 3408183) (lf 8191147084731138834454) (lf 3408183) (lf 3408183)))) (node (node (node (lf 1646727) (lf 3441009) (lf 140749837697080) (lf 1646727)) (node (lf 12684976269) (lf 113255738097692) (lf 12684976269) (lf 12684976269)) (node (lf 44535388872717) (lf 113257214591054) (lf 44535388872717) (lf 44535388872717)) (node (lf 1958059) (lf 720660612170072076) (lf 1958059) (lf 1958059))) (node (node (lf 11879456909) (lf 963865986829303854) (lf 7969849215037097885734) (lf 11879456909)) (node (lf 3959873587) (lf 9297996778346138517550) (lf 3959873587) (lf 3959873587)) (node (lf 101553901350691461164236816) (lf 125351842578528) (lf 101553901350691461164236816) (lf 101553901350691461164236816)) (node (lf 137454121795762) (lf 855771899660582926) (lf 137454121795762) (lf 137454121795762))) (node (node (lf 1269787) (lf 1026932874152804428) (lf 1153030368875036732) (lf 1269787)) (node (lf 9224227824150620029082) (lf 1035926877187555380) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 12691760790363645214744) (lf 1022408384944848918) (lf 12691760790363645214744) (lf 12691760790363645214744)) (node (lf 3260681) (lf 7010510426915794632724) (lf 3260681) (lf 3260681))) (node (node (lf 11342749859) (lf 139646433361927) (lf 11342749859) (lf 11342749859)) (node (lf 125907840311491) (lf 927843783860142138) (lf 125907840311491) (lf 125907840311491)) (node (lf 1859747) (lf 1022435874480783408) (lf 1859747) (lf 1859747)) (node (lf 3408193) (lf 8191291199919214952470) (lf 3408193) (lf 3408193))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3457359) (lf 1153018271965249562) (lf 77978150488493595035746308)) (node (lf 8486285992611741450374) (lf 954862082686615580) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 118211393151171) (lf 102262098362426) (lf 118211393151171) (lf 118211393151171)) (node (lf 131407277777095) (lf 1044959920871243838) (lf 131407277777095) (lf 131407277777095))) (node (node (lf 13624254603) (lf 3359103) (lf 936857584882286662) (lf 13624254603)) (node (lf 34637904994343) (lf 1135024762163740700) (lf 34637904994343) (lf 34637904994343)) (node (lf 52232238784583) (lf 1035944469373648980) (lf 52232238784583) (lf 52232238784583)) (node (lf 1957999) (lf 140748226920460) (lf 1957999) (lf 1957999))) (node (node (lf 7748434236364146507923) (lf 98965106933812) (lf 8191201142220318539824) (lf 7748434236364146507923)) (node (lf 99517816152213) (lf 963865985285799982) (lf 99517816152213) (lf 99517816152213)) (node (lf 5704933397) (lf 124807724097604) (lf 5704933397) (lf 5704933397)) (node (lf 15571026104) (lf 7231970431693979353102) (lf 15571026104) (lf 15571026104))) (node (node (lf 4093878285) (lf 117656804606038) (lf 8191246189211708604484) (lf 4093878285)) (node (lf 1564735) (lf 1135009369000722486) (lf 1564735) (lf 1564735)) (node (lf 8389353557) (lf 140754333941786) (lf 8389353557) (lf 8389353557)) (node (lf 3326229) (lf 8560172037099036901396) (lf 3326229) (lf 3326229)))) (node (node (node (lf 106501) (lf 3490139) (lf 140748495519780) (lf 106501)) (node (lf 11879653543) (lf 125351036895260) (lf 11879653543) (lf 11879653543)) (node (lf 7047028805) (lf 954875277631717452) (lf 7047028805) (lf 7047028805)) (node (lf 13282160193960348811304) (lf 1044959922079203408) (lf 13282160193960348811304) (lf 13282160193960348811304))) (node (node (lf 918813498284261508) (lf 102258473926663) (lf 6789194542823244169252) (lf 918813498284261508)) (node (lf 105015240155279) (lf 126451354222620) (lf 105015240155279) (lf 105015240155279)) (node (lf 131406606508239) (lf 1144031961552732246) (lf 131406606508239) (lf 131406606508239)) (node (lf 16040714415) (lf 8191201122429109239820) (lf 16040714415) (lf 16040714415))) (node (node (lf 1237015) (lf 6040240135) (lf 1153035865627951152) (lf 1237015)) (node (lf 93696104730989123407855638) (lf 9298194936729743179822) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 52232775721031) (lf 1044959917515800588) (lf 52232775721031) (lf 52232775721031)) (node (lf 2089087) (lf 1153049057485979662) (lf 2089087) (lf 2089087))) (node (node (lf 14966841499) (lf 139646903238746) (lf 14966841499) (lf 14966841499)) (node (lf 139650796044462) (lf 117653784674358) (lf 139650796044462) (lf 139650796044462)) (node (lf 53332690034775) (lf 1022408385884373028) (lf 53332690034775) (lf 53332690034775)) (node (lf 3211559) (lf 999887088273571862) (lf 3211559) (lf 3211559)))) (node (node (node (lf 1630343) (lf 3457383) (lf 936845490254381104) (lf 1630343)) (node (lf 1532075) (lf 927853678659469340) (lf 1532075) (lf 1532075)) (node (lf 6107537483) (lf 1135019264605814860) (lf 6107537483) (lf 6107537483)) (node (lf 811051) (lf 6051198665889813790732) (lf 811051) (lf 811051))) (node (node (lf 1187857) (lf 126452897726492) (lf 6936768496512700645414) (lf 1187857)) (node (lf 3288719401) (lf 918829986595913774) (lf 3288719401) (lf 3288719401)) (node (lf 1712209) (lf 139646433230938) (lf 1712209) (lf 1712209)) (node (lf 958515) (lf 8191020979543525720078) (lf 958515) (lf 958515))) (node (node (lf 5973155865) (lf 102261024309255) (lf 8191291218610912624696) (lf 5973155865)) (node (lf 32439015923739) (lf 9298086853637220974644) (lf 32439015923739) (lf 32439015923739)) (node (lf 122609976533143) (lf 1022413882368851988) (lf 122609976533143) (lf 122609976533143)) (node (lf 17249059068) (lf 846764700808478740) (lf 17249059068) (lf 17249059068))) (node (node (lf 12013838499) (lf 1135032459349426276) (lf 12013838499) (lf 12013838499)) (node (lf 14161584323) (lf 125351842578486) (lf 14161584323) (lf 14161584323)) (node (lf 139652943757518) (lf 936839988602601510) (lf 139652943757518) (lf 139652943757518)) (node (lf 3178809) (lf 8191183113528157863958) (lf 3178809) (lf 3178809)))) (node (node (node (lf 1646725) (lf 3359091) (lf 936852087324147772) (lf 1646725)) (node (lf 12685025421) (lf 113257214492700) (lf 12685025421) (lf 12685025421)) (node (lf 114912724082885) (lf 1035941170838765646) (lf 114912724082885) (lf 114912724082885)) (node (lf 2056363) (lf 7674539165976971395084) (lf 2056363) (lf 2056363))) (node (node (lf 14027202705) (lf 1026916381478387758) (lf 1153030367398641702) (lf 14027202705)) (node (lf 12550824099) (lf 918829987938271278) (lf 12550824099) (lf 12550824099)) (node (lf 941365585509941392) (lf 1135033558256894048) (lf 941365585509941392) (lf 941365585509941392)) (node (lf 7852564565) (lf 999887087736700942) (lf 7852564565) (lf 7852564565))) (node (node (lf 50029725442059) (lf 1144026464464650316) (lf 1153040264479834172) (lf 50029725442059)) (node (lf 1548349) (lf 1026919677798645812) (lf 1548349) (lf 1548349)) (node (lf 14564384981) (lf 1022425977131155478) (lf 14564384981) (lf 14564384981)) (node (lf 3195149) (lf 7674638249566820237332) (lf 3195149) (lf 3195149))) (node (node (lf 12148088997) (lf 837765192095219740) (lf 12148088997) (lf 12148088997)) (node (lf 125908377247941) (lf 954865381624414266) (lf 125908377247941) (lf 125908377247941)) (node (lf 57731139018789) (lf 1022420481854636088) (lf 57731139018789) (lf 57731139018789)) (node (lf 3547567) (lf 792721505682587674) (lf 3547567) (lf 3547567)))))) (node (node (node (node (node (lf 548869) (lf 3293509) (lf 972865490777735194) (lf 548869)) (node (lf 56628540153895) (lf 95663551791132) (lf 56628540153895) (lf 56628540153895)) (node (lf 8412670172896167501956) (lf 963872581281824826) (lf 8412670172896167501956) (lf 8412670172896167501956)) (node (lf 128108474179749) (lf 1044959920468590648) (lf 128108474179749) (lf 128108474179749))) (node (node (lf 1646745) (lf 3252619) (lf 891817190561988670) (lf 1646745)) (node (lf 15906152589) (lf 116554675683356) (lf 15906152589) (lf 15906152589)) (node (lf 130306155323533) (lf 9371981930616901648462) (lf 130306155323533) (lf 130306155323533)) (node (lf 8389533805) (lf 747685508469276684) (lf 8389533805) (lf 8389533805))) (node (node (lf 1812127763) (lf 1144009971790233646) (lf 6936804530807277813808) (lf 1812127763)) (node (lf 33538930286629) (lf 927837187193028654) (lf 33538930286629) (lf 33538930286629)) (node (lf 5839167571) (lf 1035953266137808996) (lf 5839167571) (lf 5839167571)) (node (lf 8523800631) (lf 7305658328797149446158) (lf 8523800631) (lf 8523800631))) (node (node (lf 12550627467) (lf 113258758144078) (lf 1153029269497610302) (lf 12550627467)) (node (lf 68723570860085) (lf 1026919678603984948) (lf 68723570860085) (lf 68723570860085)) (node (lf 977398781112287384) (lf 1044959918186889238) (lf 977398781112287384) (lf 977398781112287384)) (node (lf 3162383) (lf 7674674278363839266836) (lf 3162383) (lf 3162383)))) (node (node (node (lf 1138823) (lf 3424599) (lf 8560226083593100328986) (lf 1138823)) (node (lf 2751782949) (lf 1035926877187244060) (lf 2751782949) (lf 2751782949)) (node (lf 8486430125394151096454) (lf 9371972912422530613306) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 1071984270166999206) (lf 1022435875822960708) (lf 1071984270166999206) (lf 1071984270166999206))) (node (node (lf 13624369291) (lf 3506559) (lf 999913477223727184) (lf 13624369291)) (node (lf 34637770743823) (lf 7516930076) (lf 34637770743823) (lf 34637770743823)) (node (lf 100949364644900102929465414) (lf 9298185950421209350228) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (node (lf 8523735143) (lf 6789194529629104635916) (lf 8523735143) (lf 8523735143))) (node (node (lf 83418980732527781374738436) (lf 1035926879402246196) (lf 8191210149419573297200) (lf 83418980732527781374738436)) (node (lf 846777897163571364) (lf 95665028546606) (lf 846777897163571364) (lf 846777897163571364)) (node (lf 119311307530437) (lf 124805308317708) (lf 119311307530437) (lf 119311307530437)) (node (lf 1007675) (lf 7969849201842958352398) (lf 1007675) (lf 1007675))) (node (node (lf 10805764239) (lf 117655261069319) (lf 1153035866970128452) (lf 10805764239)) (node (lf 8523341879) (lf 1035940071326974006) (lf 8523341879) (lf 8523341879)) (node (lf 6510256205) (lf 124807187529788) (lf 6510256205) (lf 6510256205)) (node (lf 3293463) (lf 1153049057888632852) (lf 3293463) (lf 3293463)))) (node (node (node (lf 1220741) (lf 3342687) (lf 891803996422455334) (lf 1220741)) (node (lf 15637749925) (lf 918836583665713180) (lf 15637749925) (lf 15637749925)) (node (lf 14027399367) (lf 1026932871938129996) (lf 14027399367) (lf 14027399367)) (node (lf 15638241481) (lf 140754334498910) (lf 15638241481) (lf 15638241481))) (node (node (lf 81605370723237347941498886) (lf 113258757996572) (lf 6936804524210208047140) (lf 81605370723237347941498886)) (node (lf 105015105872015) (lf 1144052852273938460) (lf 105015105872015) (lf 105015105872015)) (node (lf 122609439694991) (lf 1144031961552781398) (lf 122609439694991) (lf 122609439694991)) (node (lf 62129722695729) (lf 1153029266142167052) (lf 62129722695729) (lf 62129722695729))) (node (node (lf 10256777044238889312262) (lf 8926396470) (lf 7010609525898806263864) (lf 10256777044238889312262)) (node (lf 3825655849) (lf 1135006070465806388) (lf 3825655849) (lf 3825655849)) (node (lf 103367511432038939215151126) (lf 1022413881966198798) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 115457101795695841518534718) (lf 6493947549655459119124) (lf 115457101795695841518534718) (lf 115457101795695841518534718))) (node (node (lf 855771900466610318) (lf 7516979205) (lf 855771900466610318) (lf 855771900466610318)) (node (lf 1441185969646010416) (lf 1144031961552699446) (lf 1441185969646010416) (lf 1441185969646010416)) (node (lf 69825498701903) (lf 1022425978070679588) (lf 69825498701903) (lf 69825498701903)) (node (lf 3359023) (lf 7305658333195195957270) (lf 3359023) (lf 3359023)))) (node (node (node (lf 335897) (lf 3342697) (lf 846777895753318456) (lf 335897)) (node (lf 12550758563) (lf 1026932871938015260) (lf 12550758563) (lf 12550758563)) (node (lf 13758980235) (lf 963883576398102606) (lf 13758980235) (lf 13758980235)) (node (lf 1941731) (lf 7674512144379207122956) (lf 1941731) (lf 1941731))) (node (node (lf 5435957261) (lf 139647037456412) (lf 1153018272770555942) (lf 5435957261)) (node (lf 11216124826914795094032) (lf 1035923578652377134) (lf 11216124826914795094032) (lf 11216124826914795094032)) (node (lf 62127843434513) (lf 126451354222682) (lf 62127843434513) (lf 62127843434513)) (node (lf 111830139851395718072385586) (lf 6125012664882062114830) (lf 111830139851395718072385586) (lf 111830139851395718072385586))) (node (node (lf 10805780629) (lf 1135009369605242938) (lf 7305766440476973973564) (lf 10805780629)) (node (lf 94905178124557991190806554) (lf 9298113875234985246772) (lf 94905178124557991190806554) (lf 94905178124557991190806554)) (node (lf 999917328870719638) (lf 1022431474555158548) (lf 999917328870719638) (lf 999917328870719638)) (node (lf 3416479) (lf 1044923084413141012) (lf 3416479) (lf 3416479))) (node (node (lf 1351717) (lf 1135033558995271782) (lf 1351717) (lf 1351717)) (node (lf 1613893) (lf 139646433361974) (lf 1613893) (lf 1613893)) (node (lf 1585320401457315920) (lf 1022418282294476848) (lf 1585320401457315920) (lf 1585320401457315920)) (node (lf 3440955) (lf 7969849206241004863510) (lf 3440955) (lf 3440955))))) (node (node (node (node (lf 548871) (lf 3227975) (lf 7010510430214329516058) (lf 548871)) (node (lf 88859811120682653817520134) (lf 95665028186140) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 98530627489893313900199942) (lf 1026922976333479994) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 1044961022799544484) (lf 1022439173821022268) (lf 1044961022799544484) (lf 1044961022799544484))) (node (node (lf 1006739467) (lf 3375485) (lf 1044939577892864062) (lf 1006739467)) (node (lf 1062946280492531852) (lf 1135023662652096540) (lf 1062946280492531852) (lf 1062946280492531852)) (node (lf 8707800064226900869260) (lf 963886874932985940) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 8389501005) (lf 855771899526365196) (lf 8389501005) (lf 8389501005))) (node (node (lf 12013707411) (lf 837768495663366196) (lf 8560118009296671146032) (lf 12013707411)) (node (lf 93091568025198314593337380) (lf 954858784554647598) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 14295916739) (lf 1144039658134306916) (lf 14295916739) (lf 14295916739)) (node (lf 17248887001) (lf 6936768483318561112078) (lf 17248887001) (lf 17248887001))) (node (node (lf 1946378261) (lf 116557293027412) (lf 8560226103384309628990) (lf 1946378261)) (node (lf 8389107741) (lf 9371981916323250487348) (lf 8389107741) (lf 8389107741)) (node (lf 52232909840411) (lf 1022413882771505178) (lf 52232909840411) (lf 52232909840411)) (node (lf 3293455) (lf 7010609506107596963860) (lf 3293455) (lf 3293455)))) (node (node (node (lf 1204363) (lf 3227993) (lf 792723705108496420) (lf 1204363)) (node (lf 3288670245) (lf 102258474139676) (lf 3288670245) (lf 3288670245)) (node (lf 1646665) (lf 927853679464792140) (lf 1646665) (lf 1646665)) (node (lf 1908841) (lf 1022431477910601798) (lf 1908841) (lf 1908841))) (node (node (lf 81000833945388945089052676) (lf 95666571690012) (lf 1044953871544025176) (lf 81000833945388945089052676)) (node (lf 91277957943849737030778894) (lf 126450683084828) (lf 91277957943849737030778894) (lf 91277957943849737030778894)) (node (lf 100949364644899552838074382) (lf 1135023662652325972) (lf 100949364644899552838074382) (lf 100949364644899552838074382)) (node (lf 8523735087) (lf 7674638245168773726220) (lf 8523735087) (lf 8523735087))) (node (node (lf 117110136283283) (lf 102263507337270) (lf 8560172052492199690288) (lf 117110136283283)) (node (lf 846777897163456660) (lf 1035923578652721198) (lf 846777897163456660) (lf 846777897163456660)) (node (lf 118761551708356) (lf 1022418279878557708) (lf 118761551708356) (lf 118761551708356)) (node (lf 2072701) (lf 7674728318260832927758) (lf 2072701) (lf 2072701))) (node (node (lf 14966595727) (lf 9060483162) (lf 8560262142076933308496) (lf 14966595727)) (node (lf 69823216705583) (lf 113256140750902) (lf 69823216705583) (lf 69823216705583)) (node (lf 6510190621) (lf 124808529707088) (lf 6510190621) (lf 6510190621)) (node (lf 3277083) (lf 747685509140365334) (lf 3277083) (lf 3277083)))) (node (node (node (lf 122887) (lf 3375461) (lf 1044926383753330726) (lf 122887)) (node (lf 8560118009301034123428) (lf 102260621656092) (lf 8560118009301034123428) (lf 8560118009301034123428)) (node (lf 14564270277) (lf 1144026463994593356) (lf 14564270277) (lf 14564270277)) (node (lf 893027) (lf 720654015100207116) (lf 893027) (lf 893027))) (node (node (lf 13892722831) (lf 8926216220) (lf 7674692301558441803812) (lf 13892722831)) (node (lf 7010555477762724118670) (lf 7896017207143898185774) (lf 7010555477762724118670) (lf 7010555477762724118670)) (node (lf 131406606491791) (lf 1035945569556414550) (lf 131406606491791) (lf 131406606491791)) (node (lf 111225344864161882050265136) (lf 1153043559793541132) (lf 111225344864161882050265136) (lf 111225344864161882050265136))) (node (node (lf 963853893275631750) (lf 139646903238710) (lf 7674701319752812838968) (lf 963853893275631750)) (node (lf 11511025036863824265240) (lf 8412553066105004310580) (lf 11511025036863824265240) (lf 11511025036863824265240)) (node (lf 119311441748167) (lf 936826794463068174) (lf 119311441748167) (lf 119311441748167)) (node (lf 140203773386943) (lf 8191048004439824875540) (lf 140203773386943) (lf 140203773386943))) (node (node (lf 999903581619536014) (lf 138547391594592) (lf 999903581619536014) (lf 999903581619536014)) (node (lf 175926021652528) (lf 7516930102) (lf 175926021652528) (lf 175926021652528)) (node (lf 69825364418639) (lf 792724800526483494) (lf 69825364418639) (lf 69825364418639)) (node (lf 3522863) (lf 6936768487716607623190) (lf 3522863) (lf 3522863)))) (node (node (node (lf 1187975) (lf 3285391) (lf 972878685319921720) (lf 1187975)) (node (lf 11879669901) (lf 1144026463994478620) (lf 11879669901) (lf 11879669901)) (node (lf 1679437) (lf 9298122896727891165262) (lf 1679437) (lf 1679437)) (node (lf 1958115) (lf 720658413146783756) (lf 1958115) (lf 1958115))) (node (node (lf 11879456911) (lf 837765197128482862) (lf 8191201136722760400934) (lf 11879456911)) (node (lf 1466419) (lf 7600896323561772761134) (lf 1466419) (lf 1466419)) (node (lf 62128917192721) (lf 139646433362010) (lf 62128917192721) (lf 62128917192721)) (node (lf 1859795) (lf 792721504877281294) (lf 1859795) (lf 1859795))) (node (node (lf 14563942553) (lf 927853682484691020) (lf 1153029269363392572) (lf 14563942553)) (node (lf 103916399583387) (lf 9371909858729212428340) (lf 103916399583387) (lf 103916399583387)) (node (lf 53332287348761) (lf 140754333892628) (lf 53332287348761) (lf 53332287348761)) (node (lf 3178761) (lf 7231862348601457147924) (lf 3178761) (lf 3178761))) (node (node (lf 10773348921001831055364) (lf 138547391594608) (lf 10773348921001831055364) (lf 10773348921001831055364)) (node (lf 97926681115941660810297348) (lf 918836585008037946) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 1876195) (lf 1022425978875985968) (lf 1876195) (lf 1876195)) (node (lf 3277119) (lf 8191237156723686408214) (lf 3277119) (lf 3277119))))) (node (node (node (node (lf 286739) (lf 3457357) (lf 7010555466210603302938) (lf 286739)) (node (lf 127005338443943) (lf 837768490630152220) (lf 127005338443943) (lf 127005338443943)) (node (lf 118211393167559) (lf 1144016568389943354) (lf 118211393167559) (lf 118211393167559)) (node (lf 108203214782563847118798918) (lf 1022424880303865918) (lf 108203214782563847118798918) (lf 108203214782563847118798918))) (node (node (lf 9597722763) (lf 3473789) (lf 972885282389688388) (lf 9597722763)) (node (lf 1433647) (lf 1026938369496236060) (lf 1433647) (lf 1433647)) (node (lf 1695823) (lf 1135023662652145748) (lf 1695823) (lf 1695823)) (node (lf 16980484301) (lf 972865489838211084) (lf 16980484301) (lf 16980484301))) (node (node (lf 14161207443) (lf 98962086723589) (lf 7305757426680649449520) (lf 14161207443)) (node (lf 101716973740181) (lf 9371900848231422787630) (lf 101716973740181) (lf 101716973740181)) (node (lf 963886882651390098) (lf 9372081023002843512934) (lf 963886882651390098) (lf 963886882651390098)) (node (lf 17181769944) (lf 1153018271159943182) (lf 17181769944) (lf 17181769944))) (node (node (lf 33537050976269) (lf 117653784674309) (lf 1153043563148984382) (lf 33537050976269)) (node (lf 16980091067) (lf 954865381221548086) (lf 16980091067) (lf 16980091067)) (node (lf 8389402715) (lf 1022431474957811738) (lf 8389402715) (lf 8389402715)) (node (lf 3227925) (lf 8191210134026410508308) (lf 3227925) (lf 3227925)))) (node (node (node (lf 1597587) (lf 3391835) (lf 882795697656070180) (lf 1597587)) (node (lf 7046832169) (lf 117653515976732) (lf 7046832169) (lf 7046832169)) (node (lf 7047028807) (lf 9298086866831360507980) (lf 7047028807) (lf 7047028807)) (node (lf 62129454243913) (lf 140752723689542) (lf 62129454243913) (lf 62129454243913))) (node (node (lf 9731940491) (lf 8925921308) (lf 140753058922600) (lf 9731940491)) (node (lf 105015240155303) (lf 125351842578460) (lf 105015240155303) (lf 105015240155303)) (node (lf 122609573945543) (lf 1026938369496268886) (lf 122609573945543) (lf 122609573945543)) (node (lf 16040911023) (lf 8191183108030599725068) (lf 16040911023) (lf 16040911023))) (node (node (lf 7822230218758660702340) (lf 117656670355510) (lf 7969930285327948841008) (lf 7822230218758660702340)) (node (lf 30239992635415) (lf 9298185929530488422446) (lf 30239992635415) (lf 30239992635415)) (node (lf 118761551593620) (lf 1022431474018287628) (lf 118761551593620) (lf 118761551593620)) (node (lf 1153060609606910140) (lf 1153035863346249742) (lf 1153060609606910140) (lf 1153060609606910140))) (node (node (lf 14966546583) (lf 8926396506) (lf 14966546583) (lf 14966546583)) (node (lf 140200551866543) (lf 116554675683382) (lf 140200551866543) (lf 140200551866543)) (node (lf 8389304349) (lf 127558583844968) (lf 8389304349) (lf 8389304349)) (node (lf 3260709) (lf 855771900197453846) (lf 3260709) (lf 3260709)))) (node (node (node (lf 1171591) (lf 3359079) (lf 855780696961564720) (lf 1171591)) (node (lf 3959775243) (lf 102262098051100) (lf 3959775243) (lf 3959775243)) (node (lf 15638143177) (lf 1135019264605683788) (lf 15638143177) (lf 15638143177)) (node (lf 909411) (lf 7674485122781442850828) (lf 909411) (lf 909411))) (node (node (lf 113811198697611) (lf 6442680327) (lf 1153025969217847332) (lf 113811198697611)) (node (lf 8781505959783715618958) (lf 9297969756748374245422) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 8781650092566125297806) (lf 126450683084890) (lf 8781650092566125297806) (lf 8781650092566125297806)) (node (lf 974965) (lf 6493920524759159963662) (lf 974965) (lf 974965))) (node (node (lf 5972893719) (lf 102263507599418) (lf 7674728341350577111096) (lf 5972893719)) (node (lf 1531963) (lf 918833286473154612) (lf 1531963) (lf 1531963)) (node (lf 119311441649815) (lf 124805308383252) (lf 119311441649815) (lf 119311441649815)) (node (lf 9445881521099197104318) (lf 747685509006147604) (lf 9445881521099197104318) (lf 9445881521099197104318))) (node (node (lf 2617548835) (lf 1035953267681312868) (lf 2617548835) (lf 2617548835)) (node (lf 5570601027) (lf 7516979254) (lf 5570601027) (lf 5570601027)) (node (lf 14967038159) (lf 1022421580158320678) (lf 14967038159) (lf 14967038159)) (node (lf 3424567) (lf 1153018271696814102) (lf 3424567) (lf 3424567)))) (node (node (node (lf 1187973) (lf 3457393) (lf 855787294031331388) (lf 1187973)) (node (lf 12685025445) (lf 113256140750876) (lf 12685025445) (lf 12685025445)) (node (lf 5436448781) (lf 1135020364117262414) (lf 5436448781) (lf 5436448781)) (node (lf 1859787) (lf 6493947545257412608012) (lf 1859787) (lf 1859787))) (node (node (lf 14026940557) (lf 95666437832750) (lf 8191210143922015158310) (lf 14026940557)) (node (lf 12550840499) (lf 9371783754641110941742) (lf 12550840499) (lf 12550840499)) (node (lf 114912858316945) (lf 1135032458745249888) (lf 114912858316945) (lf 114912858316945)) (node (lf 8389566565) (lf 891800696679612430) (lf 8389566565) (lf 8389566565))) (node (node (lf 32437539397651) (lf 112159112429644) (lf 8191291220809935880252) (lf 32437539397651)) (node (lf 9224227824150619963546) (lf 98963563429940) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 12691792317210438467608) (lf 1022413882503069718) (lf 12691792317210438467608) (lf 12691792317210438467608)) (node (lf 3293449) (lf 6789194534027151147028) (lf 3293449) (lf 3293449))) (node (node (lf 12148056227) (lf 1144052852743716988) (lf 12148056227) (lf 12148056227)) (node (lf 125908377182403) (lf 927843784262795322) (lf 125908377182403) (lf 125908377182403)) (node (lf 1876069) (lf 1022439173015715888) (lf 1876069) (lf 1876069)) (node (lf 3440961) (lf 1153035863883120662) (lf 3440961) (lf 3440961))))) (node (node (node (node (lf 1138821) (lf 3490127) (lf 7010591495007622332442) (lf 1138821)) (node (lf 1035920284480454790) (lf 963869282075574300) (lf 1035920284480454790) (lf 1035920284480454790)) (node (lf 127007486173379) (lf 1135009369001033786) (lf 127007486173379) (lf 127007486173379)) (node (lf 131407277777063) (lf 140752723623998) (lf 131407277777063) (lf 131407277777063))) (node (node (lf 10403045515) (lf 3383707) (lf 972886381901316166) (lf 10403045515)) (node (lf 26941189316623) (lf 1144031961552699420) (lf 26941189316623) (lf 26941189316623)) (node (lf 44535523106831) (lf 116555749523540) (lf 44535523106831) (lf 44535523106831)) (node (lf 7584211047) (lf 6789140486433576091660) (lf 7584211047) (lf 7584211047))) (node (node (lf 1220629) (lf 98964972765236) (lf 8560136023695180660784) (lf 1220629)) (node (lf 103916265447589) (lf 9298122879135705120814) (lf 103916265447589) (lf 103916265447589)) (node (lf 5973385285) (lf 1022395190134030348) (lf 5973385285) (lf 5973385285)) (node (lf 140753059381432) (lf 7674692289463813898254) (lf 140753059381432) (lf 140753059381432))) (node (node (lf 10805797015) (lf 117656670437462) (lf 8560181070686570725444) (lf 10805797015)) (node (lf 4228341815) (lf 1144016568389681206) (lf 4228341815) (lf 4228341815)) (node (lf 6107602973) (lf 124805576917028) (lf 6107602973) (lf 6107602973)) (node (lf 3162391) (lf 8191291198819703324692) (lf 3162391) (lf 3162391)))) (node (node (node (lf 172037) (lf 3539291) (lf 792724804620124198) (lf 172037)) (node (lf 12416524455) (lf 126450682740764) (lf 12416524455) (lf 12416524455)) (node (lf 5973352521) (lf 9298113888429124780108) (lf 5973352521) (lf 5973352521)) (node (lf 13282160193960214593576) (lf 140752723771472) (lf 13282160193960214593576) (lf 13282160193960214593576))) (node (node (lf 1171471) (lf 102263641554972) (lf 6936768495413189017636) (lf 1171471)) (node (lf 131404458762415) (lf 1135033558256893980) (lf 131404458762415) (lf 131404458762415)) (node (lf 122609573945487) (lf 1026938369496318038) (lf 122609573945487) (lf 122609573945487)) (node (lf 1144045712428351662) (lf 1153024868095590412) (lf 1144045712428351662) (lf 1144045712428351662))) (node (node (lf 47832447000599) (lf 9060433974) (lf 1153040263674527792) (lf 47832447000599)) (node (lf 93696104730988573316399126) (lf 1135002771931398190) (lf 93696104730988573316399126) (lf 93696104730988573316399126)) (node (lf 52232775720983) (lf 140754333827084) (lf 52232775720983) (lf 52232775720983)) (node (lf 14093884496544902529118) (lf 720658413683654676) (lf 14093884496544902529118) (lf 14093884496544902529118))) (node (node (lf 12819030159) (lf 139647037456474) (lf 12819030159) (lf 12819030159)) (node (lf 4228358201) (lf 117654187327542) (lf 4228358201) (lf 4228358201)) (node (lf 53332690034767) (lf 1022413883442593828) (lf 53332690034767) (lf 53332690034767)) (node (lf 3227943) (lf 1044923084547358742) (lf 3227943) (lf 3227943)))) (node (node (node (lf 139271) (lf 3506535) (lf 972874287273410608) (lf 139271)) (node (lf 1400971) (lf 954875276826345500) (lf 1400971) (lf 1400971)) (node (lf 6107553867) (lf 1144026463994773580) (lf 6107553867) (lf 6107553867)) (node (lf 1007659) (lf 6493920523659648335884) (lf 1007659) (lf 1007659))) (node (node (lf 1140973581) (lf 9060614172) (lf 7010555472807673069606) (lf 1140973581)) (node (lf 3288719377) (lf 927837185984872494) (lf 3288719377) (lf 3288719377)) (node (lf 53331750412365) (lf 1035953265466703962) (lf 53331750412365) (lf 53331750412365)) (node (lf 974947) (lf 720658413281001486) (lf 974947) (lf 974947))) (node (node (lf 10268893333) (lf 102263641866298) (lf 1153035866164822072) (lf 10268893333)) (node (lf 94905178124558541550665770) (lf 954862083089530932) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (node (lf 999917878962176198) (lf 1022418280415428628) (lf 999917878962176198) (lf 999917878962176198)) (node (lf 3162371) (lf 855771900063236116) (lf 3162371) (lf 3162371))) (node (node (lf 11476983971) (lf 1144039658604183652) (lf 11476983971) (lf 11476983971)) (node (lf 13624729795) (lf 1144039658134208566) (lf 13624729795) (lf 13624729795)) (node (lf 6510338137) (lf 1022431475763118118) (lf 6510338137) (lf 6510338137)) (node (lf 3277113) (lf 7674692293861860409366) (lf 3277113) (lf 3277113)))) (node (node (node (lf 1253521) (lf 3391859) (lf 972880884343177276) (lf 1253521)) (node (lf 15906349233) (lf 1135020364117164060) (lf 15906349233) (lf 15906349233)) (node (lf 114912724082829) (lf 113257214640206) (lf 114912724082829) (lf 114912724082829)) (node (lf 1663147) (lf 8191048000041778364428) (lf 1663147) (lf 1663147))) (node (node (lf 7674638256168252850316) (lf 1035923580733145134) (lf 8191291208715307974694) (lf 7674638256168252850316)) (node (lf 12550824083) (lf 9298077843139431333934) (lf 12550824083) (lf 12550824083)) (node (lf 114912791199888) (lf 1144040757645852768) (lf 114912791199888) (lf 114912791199888)) (node (lf 7852564533) (lf 1044923084010487822) (lf 7852564533) (lf 7852564533))) (node (node (lf 50031738724379) (lf 963883579015348302) (lf 8560289152679581302844) (lf 50031738724379)) (node (lf 4094124085) (lf 1035926877187604532) (lf 4094124085) (lf 4094124085)) (node (lf 14564384969) (lf 1022431474689376278) (lf 14564384969) (lf 14564384969)) (node (lf 3244301) (lf 8191147083631627206676) (lf 3244301) (lf 3244301))) (node (node (lf 15369314469) (lf 918829986595848220) (lf 15369314469) (lf 15369314469)) (node (lf 7822338331541218279556) (lf 954865382027067450) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 107598678076773038304280644) (lf 855785090914435128) (lf 107598678076773038304280644) (lf 107598678076773038304280644)) (node (lf 3178821) (lf 828750302701617178) (lf 3178821) (lf 3178821)))))) (node (node (node (node (node (lf 90119) (lf 3342661) (lf 999887088542007322) (lf 90119)) (node (lf 56628540203047) (lf 95663954444316) (lf 56628540203047) (lf 56628540203047)) (node (lf 1630279) (lf 9298122885732774887482) (lf 1630279) (lf 1630279)) (node (lf 1062977070778040516) (lf 1022421581634715708) (lf 1062977070778040516) (lf 1062977070778040516))) (node (node (lf 1646761) (lf 3449251) (lf 936853186835775550) (lf 1646761)) (node (lf 15906349197) (lf 1026937269984591900) (lf 15906349197) (lf 15906349197)) (node (lf 130305886822541) (lf 1135020364117442638) (lf 130305886822541) (lf 130305886822541)) (node (lf 7584194637) (lf 792721504743063564) (lf 7584194637) (lf 7584194637))) (node (node (lf 5570256915) (lf 1144009971924451374) (lf 7010591507102250238000) (lf 5570256915)) (node (lf 33538930286613) (lf 8486430111093989425198) (lf 33538930286613) (lf 33538930286613)) (node (lf 6107603027) (lf 9298194966416557129828) (lf 6107603027) (lf 6107603027)) (node (lf 7986798679) (lf 7674593210272011567118) (lf 7986798679) (lf 7986798679))) (node (node (lf 102264984453258) (lf 113258624057422) (lf 8191246185913173721150) (lf 102264984453258)) (node (lf 68723570860061) (lf 9298185932829023305780) (lf 68723570860061) (lf 68723570860061)) (node (lf 6376087579) (lf 140754333909014) (lf 6376087579) (lf 6376087579)) (node (lf 3211535) (lf 7969822183543728963604) (lf 3211535) (lf 3211535)))) (node (node (node (lf 1204359) (lf 3490135) (lf 1153035864151556122) (lf 1204359)) (node (lf 3288670247) (lf 98963563118620) (lf 3288670247) (lf 3288670247)) (node (lf 8486466154191170060422) (lf 1135009369001164858) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 8781695141208057757862) (lf 1022439174357893188) (lf 8781695141208057757862) (lf 8781695141208057757862))) (node (node (lf 7453250302387237781643) (lf 3539327) (lf 1044949473497514064) (lf 7453250302387237781643)) (node (lf 34637770711055) (lf 138546787336220) (lf 34637770711055) (lf 34637770711055)) (node (lf 100949364581849158054887438) (lf 9371972926716181774420) (lf 100949364581849158054887438) (lf 100949364581849158054887438)) (node (lf 7449927759) (lf 6936768482219049484300) (lf 7449927759) (lf 7449927759))) (node (node (lf 83418980840614172431630340) (lf 98964972896308) (lf 8560145030894435418160) (lf 83418980840614172431630340)) (node (lf 846777897163571348) (lf 1135002771931217966) (lf 846777897163571348) (lf 846777897163571348)) (node (lf 119311307530389) (lf 1022407284762116108) (lf 119311307530389) (lf 119311307530389)) (node (lf 2072827) (lf 8191210130727875624974) (lf 2072827) (lf 2072827))) (node (node (lf 12819112087) (lf 6443188229) (lf 8560262135479863541828) (lf 12819112087)) (node (lf 8523341871) (lf 112157702848566) (lf 8523341871) (lf 8523341871)) (node (lf 8389402709) (lf 124807321747518) (lf 8389402709) (lf 8389402709)) (node (lf 3326231) (lf 7674539171474529533974) (lf 3326231) (lf 3326231)))) (node (node (node (lf 1351813) (lf 3375457) (lf 936839992696242214) (lf 1351813)) (node (lf 12416589993) (lf 927843783054671900) (lf 12416589993) (lf 12416589993)) (node (lf 14564270279) (lf 1035940071327088716) (lf 14564270279) (lf 14564270279)) (node (lf 15638241449) (lf 140753058463843) (lf 15638241449) (lf 15638241449))) (node (node (lf 9961593105863934074886) (lf 116553869918213) (lf 7010591500505180471332) (lf 9961593105863934074886)) (node (lf 131404458746023) (lf 810743594062610478) (lf 131404458746023) (lf 131404458746023)) (node (lf 131406606491847) (lf 8486529212276024311894) (lf 131406606491847) (lf 131406606491847)) (node (lf 62129454063665) (lf 7674737324360576057356) (lf 62129454063665) (lf 62129454063665))) (node (node (lf 118207768879251) (lf 7516635143) (lf 7674692312553558081592) (lf 118207768879251)) (node (lf 3825655833) (lf 7600896326860307644468) (lf 3825655833) (lf 3825655833)) (node (lf 103367511432038939215052822) (lf 1022418280012775438) (lf 103367511432038939215052822) (lf 103367511432038939215052822)) (node (lf 141304358887647) (lf 6789095454835348815892) (lf 141304358887647) (lf 141304358887647))) (node (node (lf 999887088542466190) (lf 8926396512) (lf 999887088542466190) (lf 999887088542466190)) (node (lf 1441185969646010416) (lf 6443188278) (lf 1441185969646010416) (lf 1441185969646010416)) (node (lf 52232909938767) (lf 936838889090973732) (lf 52232909938767) (lf 52232909938767)) (node (lf 3408175) (lf 7674593214670058078230) (lf 3408175) (lf 3408175)))) (node (node (node (lf 598041) (lf 3359083) (lf 855785095008075832) (lf 598041)) (node (lf 12550758539) (lf 1035940071326973980) (lf 12550758539) (lf 12550758539)) (node (lf 13893198019) (lf 8412679181188222074958) (lf 13893198019) (lf 13893198019)) (node (lf 2056429) (lf 8191020978444014092300) (lf 2056429) (lf 2056429))) (node (node (lf 5436219409) (lf 810743599364210734) (lf 6936804525309719674918) (lf 5436219409)) (node (lf 11879702697) (lf 95665028251694) (lf 11879702697) (lf 11879702697)) (node (lf 62128917192781) (lf 1135033558256894042) (lf 62128917192781) (lf 62128917192781)) (node (lf 2056419) (lf 6493947546356924235790) (lf 2056419) (lf 2056419))) (node (node (lf 12416393365) (lf 1144016568860000314) (lf 8560145037491505184828) (lf 12416393365)) (node (lf 105016045559987) (lf 963869282344288308) (lf 105016045559987) (lf 105016045559987)) (node (lf 1777753) (lf 1022435872601735188) (lf 1777753) (lf 1777753)) (node (lf 3514795) (lf 140748226986004) (lf 3514795) (lf 3514795))) (node (node (lf 55528894275619) (lf 1144040758115811430) (lf 55528894275619) (lf 55528894275619)) (node (lf 55531042086981) (lf 1144052852273938486) (lf 55531042086981) (lf 55531042086981)) (node (lf 1859683) (lf 1022420481317765168) (lf 1859683) (lf 1859683)) (node (lf 3473723) (lf 8191210135125922136086) (lf 3473723) (lf 3473723))))) (node (node (node (node (lf 155659) (lf 3260743) (lf 1153012774407028762) (lf 155659)) (node (lf 88859811120685952419553286) (lf 1135002771930857500) (lf 88859811120685952419553286) (lf 88859811120685952419553286)) (node (lf 98531217785703672605851654) (lf 1035930175722438714) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 1062975421309026468) (lf 1044959920737026108) (lf 1062975421309026468) (lf 1062975421309026468))) (node (node (lf 1812045835) (lf 3391869) (lf 140750240350270) (lf 1812045835)) (node (lf 1062952877965000844) (lf 1144030862041055260) (lf 1062952877965000844) (lf 1062952877965000844)) (node (lf 1062963875027697804) (lf 9298122900026426048596) (lf 1062963875027697804) (lf 1062963875027697804)) (node (lf 16980484325) (lf 882793497290637324) (lf 16980484325) (lf 16980484325))) (node (node (lf 14161191059) (lf 927840488210939956) (lf 1153022671488221232) (lf 14161191059)) (node (lf 93091568025198314593337364) (lf 954858784957300782) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 14295916691) (lf 9372081021903331885156) (lf 14295916691) (lf 14295916691)) (node (lf 17248886969) (lf 7674638246268285353998) (lf 17248886969) (lf 17248886969))) (node (node (lf 33537051025421) (lf 1026937272199315540) (lf 1153035866567475262) (lf 33537051025421)) (node (lf 68723570810909) (lf 1135006070466281524) (lf 68723570810909) (lf 68723570810909)) (node (lf 104576584825607806998102042) (lf 1022418280818081818) (lf 104576584825607806998102042) (lf 104576584825607806998102042)) (node (lf 3326223) (lf 7674692292762348781588) (lf 3326223) (lf 3326223)))) (node (node (node (lf 1335435) (lf 3277145) (lf 828752502127525924) (lf 1335435)) (node (lf 3825541157) (lf 112155286749212) (lf 3825541157) (lf 3825541157)) (node (lf 4899528773) (lf 927853679867445324) (lf 4899528773) (lf 4899528773)) (node (lf 62129454243941) (lf 1022435875957178438) (lf 62129454243941) (lf 62129454243941))) (node (node (lf 9887797105876965343236) (lf 98964972404764) (lf 140751985180760) (lf 9887797105876965343236)) (node (lf 97318524510375) (lf 7516979228) (lf 97318524510375) (lf 97318524510375)) (node (lf 114912858300615) (lf 1144030862041284692) (lf 114912858300615) (lf 114912858300615)) (node (lf 7449731119) (lf 8191147079233580695564) (lf 7449731119) (lf 7449731119))) (node (node (lf 117110136316053) (lf 112159112134710) (lf 1153029268558086192) (lf 117110136316053)) (node (lf 34638441930791) (lf 95665028595758) (lf 34638441930791) (lf 34638441930791)) (node (lf 118761551708308) (lf 1022421578413490188) (lf 118761551708308) (lf 118761551708308)) (node (lf 14020088513050675347516) (lf 8191237152325639897102) (lf 14020088513050675347516) (lf 14020088513050675347516))) (node (node (lf 14966841505) (lf 125353251864666) (lf 1153043564356943952) (lf 14966841505)) (node (lf 69823216672815) (lf 113257214492726) (lf 69823216672815) (lf 69823216672815)) (node (lf 8389402653) (lf 124809066578008) (lf 8389402653) (lf 8389402653)) (node (lf 3178789) (lf 792721505414152214) (lf 3178789) (lf 3178789)))) (node (node (node (lf 188423) (lf 3391845) (lf 140748629737510) (lf 188423)) (node (lf 1400875) (lf 102261024309276) (lf 1400875) (lf 1400875)) (node (lf 15638012101) (lf 1026932871938179148) (lf 15638012101) (lf 15638012101)) (node (lf 1007725) (lf 6124958620587021942796) (lf 1007725) (lf 1007725))) (node (node (lf 113811198713999) (lf 9060433948) (lf 1153024869706203172) (lf 113811198713999)) (node (lf 8781505959783715651750) (lf 810743596478529582) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 8781650092566125297862) (lf 1135024762163953750) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 13577312605488510795824) (lf 1153049057351761932) (lf 13577312605488510795824) (lf 13577312605488510795824))) (node (node (lf 1253401) (lf 139647037456438) (lf 7969849224932702535736) (lf 1253401)) (node (lf 12416622761) (lf 9371783757939645825076) (lf 12416622761) (lf 12416622761)) (node (lf 119311441748119) (lf 1022431474152505358) (lf 119311441748119) (lf 119311441748119)) (node (lf 1153061709118554334) (lf 8559982885914686996500) (lf 1153061709118554334) (lf 1153061709118554334))) (node (node (lf 999903581216882830) (lf 138547525812320) (lf 999903581216882830) (lf 999903581216882830)) (node (lf 175925887434800) (lf 138546787336246) (lf 175925887434800) (lf 175925887434800)) (node (lf 12913153249393756520526) (lf 1022413883576811558) (lf 12913153249393756520526) (lf 12913153249393756520526)) (node (lf 3309873) (lf 7010555464011580047382) (lf 3309873) (lf 3309873)))) (node (node (node (lf 1253511) (lf 3375473) (lf 999900283084193848) (lf 1253511)) (node (lf 12684976293) (lf 954876376337989660) (lf 12684976293) (lf 12684976293)) (node (lf 44535388921869) (lf 9371909873022863589454) (lf 44535388921869) (lf 44535388921869)) (node (lf 2056431) (lf 7674521151578461880332) (lf 2056431) (lf 2056431))) (node (node (lf 14026940559) (lf 918829990421299246) (lf 1153024869840420902) (lf 14026940559)) (node (lf 3691421747) (lf 837765194242801710) (lf 3691421747) (lf 3691421747)) (node (lf 101553310987325458780586000) (lf 1144052852273938522) (lf 101553310987325458780586000) (lf 101553310987325458780586000)) (node (lf 1859763) (lf 828750301896310798) (lf 1859763) (lf 1859763))) (node (node (lf 14564139161) (lf 112159112249420) (lf 7674737350748855124028) (lf 14564139161)) (node (lf 105015911276715) (lf 98962489688116) (lf 105015911276715) (lf 105015911276715)) (node (lf 53332287332425) (lf 124805308399638) (lf 53332287332425) (lf 53332287332425)) (node (lf 3211529) (lf 7674584206371291693076) (lf 3211529) (lf 3211529))) (node (node (lf 88255274414891845003001860) (lf 138546787516423) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 97926681115943860034904068) (lf 918836586081779770) (lf 97926681115943860034904068) (lf 97926681115943860034904068)) (node (lf 1892579) (lf 936845486160740400) (lf 1892579) (lf 1892579)) (node (lf 3350935) (lf 7674737329858134196246) (lf 3350935) (lf 3350935))))) (node (node (node (node (lf 548883) (lf 3408207) (lf 7674638252865355120666) (lf 548883)) (node (lf 127005338427555) (lf 918833285130780700) (lf 127005338427555) (lf 127005338427555)) (node (lf 127007486189767) (lf 1026922976333529146) (lf 127007486189767) (lf 127007486189767)) (node (lf 108203214782563847118798886) (lf 1022431477373730878) (lf 108203214782563847118798886) (lf 108203214782563847118798886))) (node (node (lf 10403029131) (lf 3506557) (lf 999906880153960516) (lf 10403029131)) (node (lf 26941189349415) (lf 1035945568885194780) (lf 26941189349415) (lf 26941189349415)) (node (lf 52232238784587) (lf 1144030862041104468) (lf 52232238784587) (lf 52232238784587)) (node (lf 2072813) (lf 999887087602483212) (lf 2072813) (lf 2072813))) (node (node (lf 12013756563) (lf 98964972716084) (lf 7674692308155511570480) (lf 12013756563)) (node (lf 103915996995749) (lf 963865983809404974) (lf 103915996995749) (lf 103915996995749)) (node (lf 1744981) (lf 1144052852273938544) (lf 1744981) (lf 1744981)) (node (lf 17181769912) (lf 7674674275065304383502) (lf 17181769912) (lf 17181769912))) (node (node (lf 1946329101) (lf 117656670388310) (lf 1153049060707205182) (lf 1946329101)) (node (lf 16980091061) (lf 963872580610506806) (lf 16980091061) (lf 16980091061)) (node (lf 6510305309) (lf 1044959918455324698) (lf 6510305309) (lf 6510305309)) (node (lf 3277077) (lf 1153025968144105492) (lf 3277077) (lf 3277077)))) (node (node (node (lf 1597603) (lf 3440987) (lf 936838893184614436) (lf 1597603)) (node (lf 7046897705) (lf 6040240156) (lf 7046897705) (lf 7046897705)) (node (lf 5436416069) (lf 9371873843126332932172) (lf 5436416069) (lf 5436416069)) (node (lf 62129454227529) (lf 1022435876628267088) (lf 62129454227529) (lf 62129454227529))) (node (node (lf 13758472331) (lf 9060139036) (lf 6936723459416915230756) (lf 13758472331)) (node (lf 97318524477583) (lf 1135032458745249820) (lf 97318524477583) (lf 97318524477583)) (node (lf 131405666967751) (lf 117655261102166) (lf 131405666967751) (lf 131405666967751)) (node (lf 17114718415) (lf 1153022669072302092) (lf 17114718415) (lf 17114718415))) (node (node (lf 954862087049461892) (lf 6040240133) (lf 8191291214212866113584) (lf 954862087049461892)) (node (lf 34638307581975) (lf 9371972905825460846638) (lf 34638307581975) (lf 34638307581975)) (node (lf 1761367) (lf 1022435872064864268) (lf 1761367) (lf 1761367)) (node (lf 140754468946108) (lf 8560289127390813863950) (lf 140754468946108) (lf 140754468946108))) (node (node (lf 12819062927) (lf 138547391594586) (lf 12819062927) (lf 12819062927)) (node (lf 17114325179) (lf 116555749425206) (lf 17114325179) (lf 17114325179)) (node (lf 8389238813) (lf 17181728928) (lf 8389238813) (lf 8389238813)) (node (lf 3309861) (lf 936836693490270230) (lf 3309861) (lf 3309861)))) (node (node (node (lf 1237127) (lf 3408231) (lf 882802294725836848) (lf 1237127)) (node (lf 1433771) (lf 1135009369000722460) (lf 1433771) (lf 1433771)) (node (lf 1663051) (lf 1144026463994642508) (lf 1663051) (lf 1663051)) (node (lf 909387) (lf 1152999579327774732) (lf 909387) (lf 909387))) (node (node (lf 13892968591) (lf 9060483100) (lf 7674728330355460833316) (lf 13892968591)) (node (lf 8781505959233624260750) (lf 9371756733043346669614) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 8781650092566125265038) (lf 7516979290) (lf 8781650092566125265038) (lf 8781650092566125265038)) (node (lf 958563) (lf 7010429358823966933006) (lf 958563) (lf 958563))) (node (node (lf 3825410069) (lf 102263641817146) (lf 7969876246530466807864) (lf 3825410069)) (node (lf 34638710399003) (lf 927840485325258804) (lf 34638710399003) (lf 34638710399003)) (node (lf 122609976631495) (lf 1022407285298987028) (lf 122609976631495) (lf 122609976631495)) (node (lf 1148555359906676926) (lf 792721505279934484) (lf 1148555359906676926) (lf 1148555359906676926))) (node (node (lf 11208532131) (lf 125353251962980) (lf 11208532131) (lf 11208532131)) (node (lf 13356277955) (lf 138546787385398) (lf 13356277955) (lf 13356277955)) (node (lf 17114587351) (lf 1022424878693253158) (lf 17114587351) (lf 17114587351)) (node (lf 3473719) (lf 6936804516513626652694) (lf 3473719) (lf 3473719)))) (node (node (node (lf 1253509) (lf 3482023) (lf 882808891795603516) (lf 1253509)) (node (lf 11879620749) (lf 1026933971449659420) (lf 11879620749) (lf 11879620749)) (node (lf 5167947789) (lf 1144027563506221134) (lf 5167947789) (lf 5167947789)) (node (lf 1859755) (lf 6789095450437302304780) (lf 1859755) (lf 1859755))) (node (node (lf 11879587985) (lf 95666572050478) (lf 1153025969352065062) (lf 11879587985)) (node (lf 12148170915) (lf 7600977388355065577518) (lf 12148170915) (lf 12148170915)) (node (lf 114912791199944) (lf 1144039658134208608) (lf 114912791199944) (lf 114912791199944)) (node (lf 8389566549) (lf 936836692953399310) (lf 8389566549) (lf 8389566549))) (node (node (lf 50029725442067) (lf 112157702848519) (lf 8560226102284798001212) (lf 50029725442067)) (node (lf 9224218816401005428890) (lf 1135006070466101300) (lf 9224218816401005428890) (lf 9224218816401005428890)) (node (lf 12691792317210304249880) (lf 1022420479572934678) (lf 12691792317210304249880) (lf 12691792317210304249880)) (node (lf 3326217) (lf 6936768486617095995412) (lf 3326217) (lf 3326217))) (node (node (lf 15369281699) (lf 810743593928343580) (lf 15369281699) (lf 15369281699)) (node (lf 117111747322053) (lf 927843785336537146) (lf 117111747322053) (lf 117111747322053)) (node (lf 64328477483077) (lf 140752723509296) (lf 64328477483077) (lf 64328477483077)) (node (lf 3473729) (lf 8560289131788860375062) (lf 3473729) (lf 3473729))))) (node (node (node (node (lf 1204357) (lf 3178833) (lf 7231970438291049119770) (lf 1204357)) (node (lf 1035923583082487942) (lf 98962086723612) (lf 1035923583082487942) (lf 1035923583082487942)) (node (lf 127008023044291) (lf 1144016568389992506) (lf 127008023044291) (lf 127008023044291)) (node (lf 128108608413863) (lf 140754334236734) (lf 128108608413863) (lf 128108608413863))) (node (node (lf 11476787339) (lf 3408255) (lf 999907979665588294) (lf 11476787339)) (node (lf 61026184060967) (lf 6443188252) (lf 61026184060967) (lf 61026184060967)) (node (lf 52232238784527) (lf 1135023662652194900) (lf 52232238784527) (lf 52232238784527)) (node (lf 8523751535) (lf 7674584201973245181964) (lf 8523751535) (lf 8523751535))) (node (node (lf 46732801155093) (lf 1026919680013271092) (lf 1153024870511509552) (lf 46732801155093)) (node (lf 103916265447573) (lf 95663954804782) (lf 103916265447573) (lf 103916265447573)) (node (lf 5973385237) (lf 1022398488668962828) (lf 5973385237) (lf 5973385237)) (node (lf 1024123) (lf 8191201123528620867598) (lf 1024123) (lf 1024123))) (node (node (lf 10805797007) (lf 117656804655190) (lf 7969930296323065118788) (lf 10805797007)) (node (lf 4228341807) (lf 112156226453558) (lf 4228341807) (lf 4228341807)) (node (lf 8389353549) (lf 124805711134758) (lf 8389353549) (lf 8389353549)) (node (lf 3211543) (lf 1153035863748902932) (lf 3211543) (lf 3211543)))) (node (node (node (lf 303109) (lf 3244383) (lf 828753601639153702) (lf 303109)) (node (lf 15637749927) (lf 7516635164) (lf 15637749927) (lf 15637749927)) (node (lf 7047094345) (lf 963882476483821644) (lf 7047094345) (lf 7047094345)) (node (lf 15638257893) (lf 140754334384208) (lf 15638257893) (lf 15638257893))) (node (node (lf 43433863553039) (lf 112159112134684) (lf 7010555471708161441828) (lf 43433863553039)) (node (lf 131403519221903) (lf 1144040757645852700) (lf 131403519221903) (lf 131403519221903)) (node (lf 131405666967695) (lf 1035945568885276758) (lf 131405666967695) (lf 131405666967695)) (node (lf 62129856913489) (lf 7674701295563557027852) (lf 62129856913489) (lf 62129856913489))) (node (node (lf 10256632912558071889926) (lf 8926265398) (lf 8560289146082511536176) (lf 10256632912558071889926)) (node (lf 1515577) (lf 9372080992216517935150) (lf 1515577) (lf 1515577)) (node (lf 48934106488855) (lf 1022399588314824718) (lf 48934106488855) (lf 48934106488855)) (node (lf 14093884496544902529086) (lf 7674521155976508391444) (lf 14093884496544902529086) (lf 14093884496544902529086))) (node (node (lf 14966513807) (lf 125353251864672) (lf 14966513807) (lf 14966513807)) (node (lf 4228358193) (lf 1035945568885194806) (lf 4228358193) (lf 4228358193)) (node (lf 69825498701915) (lf 1022418281489170468) (lf 69825498701915) (lf 69825498701915)) (node (lf 3260711) (lf 140748227002390) (lf 3260711) (lf 3260711)))) (node (node (node (lf 204817) (lf 3539303) (lf 999895885037682736) (lf 204817)) (node (lf 11745452195) (lf 963882476215304220) (lf 11745452195) (lf 11745452195)) (node (lf 5302214667) (lf 9372081008709192351820) (lf 5302214667) (lf 5302214667)) (node (lf 614443) (lf 6789068428839538032652) (lf 614443) (lf 614443))) (node (node (lf 3288473615) (lf 138547391594524) (lf 7674638259462424887334) (lf 3288473615)) (node (lf 7583703087) (lf 95663551856686) (lf 7583703087) (lf 7583703087)) (node (lf 62127843434573) (lf 125351842578522) (lf 62127843434573) (lf 62127843434573)) (node (lf 974899) (lf 7305586271203111387150) (lf 974899) (lf 974899))) (node (node (lf 10805780631) (lf 1026922978548154426) (lf 8560289150480558047288) (lf 10805780631)) (node (lf 94905178124558541550665754) (lf 954862083492184116) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 999917878962176150) (lf 1022420479438716948) (lf 999917878962176150) (lf 999917878962176150)) (node (lf 3195139) (lf 936836693356052500) (lf 3195139) (lf 3195139))) (node (node (lf 12013854883) (lf 1144039658738401380) (lf 12013854883) (lf 12013854883)) (node (lf 14161600707) (lf 1135033558256894006) (lf 14161600707) (lf 14161600707)) (node (lf 6510338129) (lf 1022439172344627238) (lf 6510338129) (lf 6510338129)) (node (lf 3309881) (lf 8191201127926667378710) (lf 3309881) (lf 3309881)))) (node (node (node (lf 1384593) (lf 3424627) (lf 999902482107449404) (lf 1384593)) (node (lf 15906250893) (lf 1144027563506122780) (lf 15906250893) (lf 15906250893)) (node (lf 112713566560397) (lf 1135020364117311566) (lf 112713566560397) (lf 112713566560397)) (node (lf 9224444023323630321834) (lf 8559982881516640485388) (lf 9224444023323630321834) (lf 9224444023323630321834))) (node (node (lf 1204243) (lf 95666438012974) (lf 1153035864956862502) (lf 1204243)) (node (lf 837768498751226002) (lf 9371864819434403758126) (lf 837768498751226002) (lf 837768498751226002)) (node (lf 114912791167120) (lf 138546787516512) (lf 114912791167120) (lf 114912791167120)) (node (lf 7852433461) (lf 140748226936846) (lf 7852433461) (lf 7852433461))) (node (node (lf 10404224881745549475850) (lf 113258623877198) (lf 1153043563014766652) (lf 10404224881745549475850)) (node (lf 4094124061) (lf 98963563479092) (lf 4094124061) (lf 4094124061)) (node (lf 14564384921) (lf 1022435872735952918) (lf 14564384921) (lf 14564384921)) (node (lf 3260685) (lf 1153018271562596372) (lf 3260685) (lf 3260685))) (node (node (lf 15369412773) (lf 927837185984806940) (lf 15369412773) (lf 15369412773)) (node (lf 8412634141899923931268) (lf 954865383100809274) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 107598678076773038304280612) (lf 1022424879901212728) (lf 107598678076773038304280612) (lf 107598678076773038304280612)) (node (lf 3195205) (lf 846764701211131930) (lf 3195205) (lf 3195205)))))))
set_option maxRecDepth 524288 in
private def p40217 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x4c641e2531d85de0d0419c47f98ff21b943fd8882a6371f2c3f347c5913a1f12980d30100d502ce035930101654c668ee87f090b321644438818a62f15ec2ae485390ee214a98ac96f262716544b84785809a22243c280c2a6231a9430a4771910a1dc403552df80d64b7c0f5530f8dea1a242f48329064e07941bd85ff0e5e4c36428888711254c2e15a821aa61315442aa81cca60f20a43cec8890f394b8e0b592e290fb224443e86e4a60b127429f897c8f27222c3c95303887215da980c77b0edd30ee2ca859f0b3630ea97fc10102814be697c8e44a5fb3354638840b19654be639492f918df4bf42dd85bd0b7e31ba97ed2fd1902171c66252fd8b92172c63252f98e524be466d92fb98e2173465952f98e524bd497bccbb0b8231da97ac5c30b8a318a61ed2f5187a31542cc8c9e987b16442c98c3ca5eb336462585a519294bce6818cd90b92330a978c2f105e62d12977c33b11421f5644387d4a5db1bf443fc88710fe1b92416c88510594bae4448784a5d30e841d28b9aa5cf1c0435285610abe16e4203874524ea18523bdc88b0ef54b960b692e381ee022265ac0f901112d361c58381169926c62df8cb4935f26c44d78088a5c301ac0f692df8f621dba96ec16b25b703e40e852d98b362a823b9c06b0ee620ba96bc0f725ab05ac0e852d3905a221441052d180aa0b5a3d9c8850f654b3e4ee89df01114b360778088a59746dc1e352c982de02228eac6ad0e064752963cce1156e165c67a52c586c24b042c752c385fa0bec93d52c18fd61fec41e52bf8e521ac43a847438e4616fc1d08742904b221c412481d909620728dcc69f0b921c0c8dc52bd81f6022295dc7fb0fd54ae62288562a56f1f5c42dc87710b5226e44d87e10e7f1c8439f86df06b94ad68ee888ca4971c941ce924aa49f17ac92752b38e021a9439e52b188161852957c62f0d954ab622780888f5322243d452ab8ee601aa3efc8430fbd4aa6284854490d71a7c39e466190d61982447c71f0e061d023b2c765111d4a9e26f86ce8ed71dac446872ea54b098433f52a381ae1352950c3fb09114a369468824a53f1bc42974833913a20ca94ec7210e854a6e3558742a5330f2c94bc88f11221fca424c7050e811d9e3b38848a52b1a7c382873ca52714342878038a5231cac1db8756a51f1ab43908705075e1cfa946c88711414a2e234846700714a2639087010d4a1cfa30cc5eb0c314a1e2f786b3084218aa942c46124cd4a0e11f82390c114a062f785f3043546e68dc873c90cf1dac4338660a4ff1984446889d10cd20ee3b3883aa4fb224441a527b88ca118c01c44fd89fa20d293cc3950d2e0a2a93bc2b505d549d692988a0a4e717c42f98038a4e31c0c2e6873c902b21dc40a526f89b61352936c183030a00e2935c88f112221c2934d1b510dd499e34c9210a4cb1a7c931c7210e7d49862f6868f0c11497e0ef8220a4bb035c13083b305a5496e13082d2a4b317b434992108f9b491444d47698ed21f3292bc3c3067149563e49253910e2162928c251055121a64348660a49f102c30c524d81e60baa8eac72304a20eb40be91d50e89492e179835ca493094417983648e7b1c8439e524784a20b7c1545245913a22323e5c8770f95490e3e588771145490610c86b5043948fe02c82190d6a47ba3eec06b0fba1dce4368772a47b0f5c212461d80b2187415c821aa477011c11c81d7040148e607b81d0a46f016411d82b5043148d6087810d0de548ce17a8370a463111425b84faa45f1bc42ae52278a961bca84ed227213a10c4851522da45a414411b9060a45b08cc11a9070a45704642928514a45348a4856843f214548a6220843d214d489e219843d2135489602281670111481630f84492409488e2f786210cfd488602d83dd08c2108a90fc5ed0be20ffa90ec23b04720a2a90ad215213210dc8535091a12210c42179092a123426c21b9090a43736ac2188daca4334864850842f2131486621a843b2121485e26083dd0845485621f843b2125484e26091b2a4231cac12d867ea41f1acc906c4610cfd480612b92008003004c000852107d1413611382352099481602c9204a417016411e8088a413042c09852078216059c0985205843a00dc2135203888a12d427f52018d6a0b428ffc05b089202228fec63f040147ee85a86c7215147e61958352a3ef0c741a951f582160c8409851f3817647c634c828a8f63222c3d851ef847201640eb821ca3db0ad402c823b043d47ae0098007000201ac206876d1013222440451e98e4e1a3c39a51e788a602228f2c88d0ed61f8443d835d0cb61b92326c64d0ca61b941ae887f110e1f928f1c07d0b092aee55d8ce4a3c31aec26c51df8afa15728eec89d0fc1476e39082f30e0a0d948e2873e89fb1d9444f44f789ee020427e51d9883600e255dc5971575475e39083ad0d5a09443a191d5a38a0d828e9c3410791474617a832aa39f072415d81c68c0f17b430351cd8f4222143c451cb914e0f2c8e4c7690ff1211e8da8846a38f07fc8e0c5ed07f6183a3f1c72123821dac44691bd0fc61d9444f87410e861b54325872ea37b0d7c36d91bca38b227c8e1c8910fc5470639087e111360d7c36f8740a37f0bc41ae51bd86c2194c39751bb8f0a222440f51b98cc2227c434c89110d146de3f891b5913a226a8d9c3dd0855) (ReplayFast.packedGroup 6 0x96c91953bb84ca4ee61339292a76f07d414553b58842133a9d9c63f26154ec61ed83fca75f1ac43a753ad8dfe21fa9d5c62d0e294ea601782fea74f18b42038622a74b18fc31186290cc61ad49cfd283273e08629d1c7cd0e5d4e8635a8622a73f075c304539d87ae108a9cdc72f256a0d7a9ccc6b1088e115431153978a1614b29cac23f04314e4e0b38352a723077c10c538fa46a0c54098538d87d2201c035538b888e112438a43f98d220fe4303538990fa227a9c3c26105ad4e163478606a707160438c5381849619229bfc24706a54df63b787c104114dee16982d504be08729bcc16702614dde13083708d1748d409843e78d160f9a9b1c1ff06493fa67f4853f23214d863af8786a6a7050c988c79d0ec54a8634892a0a61f1ae43a7530b8d220fec30352ff85e221fa973c6950e654b8e3478732a58b092432452b181d60222924cbb72457169c5ea43e787ce17f28fec25106c947de35b874e90332064412854289a319c426851f587ae109a3aec75d0ec547ce39092e6816700ec05951db8e3e4c3a8dfc725258946e639091b8a37b090c8fe489d85d24d82448c5ed26a5193e02191f28c9b193c326488b8e3e46f2444c7072561221e1d591da910b17ac9b148838e4a46fa440c04f25fd21ee2f5931090ef01649854875848e4b8a436c3a9249121263908848800310e400048658a9648aa42ac16723e9213e12191f686c31c941b045fd8bd217f2091c03d024518562f5861483db00fc0f641ef807e07ba0f5c03f03d50fae02083ea87d301041f443ed80820fb2057c03b015d02c601d80b0815700ec05540ad807602b20a1c04f028505060278140828b013c0a2413f809e04fa093c03d024d030602680c0818b013406240c3809a030a064c04d0191031e02680c684170144105420d80a20832104c051041104a601e812887df01041f741f1807e07c2107c051041d049601e8124881f014c207441180a61042206c0530819104e02984128e831c843a046178bd6185a425c891109d1dd644e8774901f227442a480390da200a3dfc86d0f7d1ed643687b48eff21b43bf478b90da1e2a406c86d101d200644288008f7b22143de47a1910a1e823cac8850f291fee442880c8fb31fec3ec48279096209a330c8770cc1214643b88748fa3221c3e84845910e21423f7c7ef1089201e3f7880690c71fbc43248318fde20c2411c7ef1045204e3f788129087210c43147cf90861f3a3e0c8430f811ede42187b68ebf222c3af47ff91161ffa3aec8890eb91ee644487b88dcb220c372477791021b923bac87b0dc901ae3bb806a8edf1dd4035476d8ede01aa3b1c76d00d5006e3b1801a8ec31d8400d475f8ebe006a3f5c7eb0ff6229c3a24835913e224441a858ea5371c8494d435d8e4a0d721b2c72506c90d7e392835e86c71c941b147458e421d122c7c7230b1d17fe2f485fea6bb016c9ae535f80b64d7a92fc05924bd187611d861ca47f08e491f524180b24902941c5ed250548f602d923ca4f3096c93c525d8d764972938c6ab24e148ce3959232a427016c909521780b6485a903c045240d481611f9204a4130114904421980b2086210dc0590435087602c821c84430164110442780b6109a215c05b0855109602d84248847016c211442980b610a28d9c05b23651d4e39487528ea31ca43a847558e521d523a7c7290e9d1d5e3948756843f016410f43798e560de239bc7270e6d02ee02180ba83c717cc0f143e38be20f8a09bc045026d04ce02281328263011409840d980aa0362315c5ef0c55053602b814c826b011409a4139808a04e2304c5ed0c1118362f6860c8c5317bc31446278bde189a312c5ef0c49188e2f786228403011c10043ff80920ffa1fec04907f9100e0248402880301242004405809210121b8c72b06e10dce395837286eb1cac1ba43778e560dda305c5ed0c15183e2f6860e8e731c9c39c47358e4e1cd2399c7270e654d6e38f935aa6af1c7c9ab4029808e00a2940c0592501487e024921e8ebb1d7400d5375813e4dce050867ea6e3109c2f883df0de54dbe379811b26d14db633b826704ca1bcc9b5c5110a2600e29b4c6770cea029c9395367a1b644141998fcca6cb00d4016846aa6c71a9430b536184ae03bc07a82d123de0a329afc4af26bb0f74212535b8e461c9460953598bda182438b824326894d5e391872119dd4d2e9a5935580b6158a9a9c5f30cee0804146535188b21374254534f8b061c62794cf29053a43da9a6c57b0e314d2e2b1855f07be10929a4c16d03a14d1e2bf8560a68b1c5438b816f06a54d0e23084d4a68315fc2b1402980e200a4100533f9d1a065c7ae51879e4e462c24e9186a10b4214779849d210d4cf62c087148ed71c7c3b5533b8bd61aa4384933aa18b431445a533b840e185a44dc71f11354ce692a82a8a66f1bd4344872f8e3e1cba862c5b5126542de7cb81971d813f068628fc1066642da99ad0cf1f220c248a5533383123622998c40b1c614cbe022804723a146de8db83c8a48b094492551bf84a246fa8b3c26b0cfd226e39792451135458e8b19166903721dc40d532d874e0e8447651638bf6458a995c5c90e791f8674581891ffd1dae3b587e0a65322648e483c6a64f1534379532580ee4c8e03a81d0a6430bfc379531f85ea0dec17689650e4a09441d4835c878b)) (q (ReplayFast.packedGroup 6 0x53be0808126a9db198c338848c892718ac324448b892619a424554eb85ee0d4aa74c2fb04ca0dda87fc42f07a6049487f83e8a9cf059409954e58f6e2012a71c2c922b95386309820aa9bf0cdc309820ca41b10041fe8691241953763ce813ea9b700ec07287628c03180424083fea9b319ac33e848ea9af00cc0178186a9ab114c28054d3864204d20f4c1e907d9534640987a6a99f14841e983e89fe301f405d44d7823a0c24290853106522d82268c4d109ad2e76029804f1fe11f3e358875685cb1dbc3e782e496030e9c1cf83a31739022e580808b21654b86028803f03aa4b8410587b90f5e1d8c31b81ec95db0fa4403878281172bb404582df23ee4c3c7d4408b9602022c98794ce8117022c24a8aed275e10a4a6884ff01f603bc89984a31e29534604584e3160242a2045cb01011611b427390a923ee13daa67c081010e0bac831547381f61402045cb0128e6022aa3ac0f509fd51ce83180f3261e0bac12482470e2d4ae6a4d850081172c0404584ed20c63a6c85480dd1dfe51d48fb94a481172c0495c808b1d3651cc77f541b8106506aa5bc13f002a0822a39c08d28e6030a85ac77b015d022e580808b1d3540ee35b867e811703b4a3a82eb048e08ec120824904462c0485a903b209e41cca5b877d015e022c04780d920161adc0db8754a96f1ecc3de81d5296d51d635c82bb0ea94ae68318b0195da4ebc95c91f7261e1d4ca67808101b603dc07880eb08522c0427184e70bbe3ce48a08ecd05be0234a3a4b01a35e3cd489d91a905be128c5808541034e3fd2a67d34925aa1c62a66c2eb048e092438e54cb848e0baaa64c4490851531e29f8b00a6871adc9a154c181020742a5ec6630ce2123aa53c5e122754ae68fb900ea2bb1a649ff50ff900e1e6a807c0f909fe02140e84fa99f5216ec2e08b029f532c5c2de8b0095db47dc3a994bd15da03e40d384ff088a4ae2576d4bd294e0b7c16c874f0ce6198c3a9930f23ee4ebc7d491af2982069c7fa83b715da16f457791ef15be28141bf90ff22f20ccc8ae816b109d3ea6a5e94a705be0b643a786730cc61d4c98791f7275e138ca608aed873627fc1db81a1034e2bb48f78add06fe2c0c0be8fa927ba403c19994c5a3ba530e3f883c8a9830a34078934903a2069c2b1855f010a0f7c21254bda97a52e2a5fc6c723614b8601f86350c5e4b82a5ed4a705c60b7c8fb84f708da52c427f80ef01ea3bfc74d808d015e1de497580c0a977021c03f84fea963114c2288714a94f1d4c98791f729625294a53913d08a213fc07c90628f0b02443c254b1a61e52c4a5a94b9a166177c85454b783da07ac3178341041952d607b82eb2967020c0e854b1a28252be2ef913aa95b03c49a454aba46a04caa54c4350ee1529e2b3906301f2069c27f84450ac5529607d84ff27ef021c1755297a7ee4a5ca51c6850df20e2c39754a190a21fdaa4fc6690cfa0a2aa4ec6970e71526e23e84850cfd5266117803f009e054c955549782b2040429f8142a92b1494379549389720362a48c117012e0dac0c3548f8f2a1e22a46c6050801522e08b86f2a9130404092548783b60802a42c31b0261520e11c8218a90314ac099478180ce018c03481eb0f6e1e643c08123001e02aaa3fc555029951f603f8648a8f714dc2c25479821604caa3bc10303120492a3ad45b28e7519405754718f162102a37c4b909fd51b604b80baa8d70834a34c7b90f5d519e04680c3015a51963bd8786a8c71a4c33f82710c11518603e84fea8bf048ca158140a8bb01f427c545b811a03123d5c105030205043d087aa8e7f1fcc3f891c3236a1cfaa2cc7250dba19843f388a30e7d1b7636e86e128af498ca2ad1c506b9514e04c80f5017547669b5943d0aba052c8ec545184820802a27c59f0b46298a956c0492559005e955806b0f46204c0a180170819513606b83baa897170c2e48cd2a61b4c342fe46df8dbe0d72a24c0df20b5511e04880c2a88b03847764f6d807a010401f8f6ca887147c09254418ede210c31e543f84ae0eeaa1ed36b0abd50ee380928924ea21eaa1cc6f10abd50de12882aaa3eb110c8fa4ccb83aa07aa4d8cccb136232f2a1ac72b05ea0ddc33b86f2a86705a409c543184b60dd2a17c2d905a14ac695882d2a85b048ca15c7930f3d50a6359867ea84f1ab43a2542587260bd439a866b06ed508e11892aaa8430dd43398750a83f1dfc3cb541d85e20df41af541b80fa0baaa0cc26106f1505e9559412a82b1ab45975413905e15caa08c697072a1cd2a07c7030e812fde1a082ef06752fbe5fb84dd17dd50361bf8ac0970b1bfc5c28b62a8171acc2108622970b1bec5c254098cbe0d92a03c38511055016356929ca807095c147540184ae0b4a9ffc2570cfd4ff635c83b50ead4fee0ff832aa7f30bd49b69232a7ef0e2c8e953f584820baa9f9c36b0de54ed635993b4a7e3025401c53ef880e12b2666c7090e1633329f6c1ff0c114fae95b8338a7d317ac384887e84cf099c1ba53e78c5a18929f2c0bd05a54f8e3ba888ca7c31dc43c450f7840e43da9efc67d051d4f76179835ea7b703c424653d9847a087a9ebc50b0a5d4f561f8852ca7a70bd419353d1850619fa9e7c7930ed94f360ff93cb8d26183a9e4c69108014f1e35d867ea78b096c1b853c385ea1bca9e0cbcd17aa4efe2cb8a3ea77b) (q (ReplayFast.packedGroup 6 0x13fc11f8483097a367c2968d4105a20a7458a4175913e470c1af4107872a0e5c34b8d972a6605d408343d59bb20f520bac5ed0bde01ec03c80430c924c8a083c5f906f62df40ba83d50eba041a1ead58f07a91d766da8d252b2a06440cb8d89241235522ffc677051a224403f8083048a05e60e88db482eb17e45be837b050209ec08385ff1b42368c1e08b7b1b6a56540bb81751b4e362490481b302f117fe07883d5ab4e079e0e8817bab2a1c6a0bcc6ed1b4e36d4acc81bb0e1a2dbc2af8db10a5e16742e48c8c82ef0e846cc41758bde05d460c8b4b12b2256c60d8c0b0d4a50ec94486fd06960d24341817702f6228c42988510bfa17fc36486cb086e0f4c0f341758e42179c2f7817d02f205d466b89a713562dbc66a869f0d060bc437e834b06921c0494488a31142214c428887f0bfa17fc36486cb07aa10dc0f3c1e701ce1d72083c7210bce17b42f78aad1556288446888d5149e2abc38086a505e21bf41d0868324c6228c450889f114e214c428887f238647242fe85ff0d921b2c1ea941d06ba0f2421b822d03ce039c083825506961d7290fc5190bf92df62f7862d16fa1c6c1d08b7b0fea569cad2828104f617b42f88d9d1b4217ec6d4844d0802487c29584832b3236b43638b7eab5336fc2fd8dfeab4f563c9a455a59a4a06440cb8d892ac635523facaad0c5e2aba2fcc37b0e1e17e46ec8db516fa0e843fa53238cea17b42f78049138226fc4e384910c5e25c469d84771c5137666ec816b26452df62f685ef1832305c3178c1a8feb0cfc2f78d2507921fcc3f891c3236a4a2460c8b7d155a0644a0e45f9867e0dec2f7804305023764ad28db516f636741e485f90fea1fcc3f887d1238646d49448c1916fa2ab4178830f19e30634a0e4b7b8bda17bc60b8b7b155633c4944889f238650740be8cd2ab4b17b42f783a11832305c60d95a38c5e36d2ad0c16f0112091cacfc243051956763249344a66319b433a86ed0bde015c02a805b1386159426c899f26622612acdc24304014bee39d8c6f25f556666d18d9d06123552a99c6970e654bf67188e410a7e36026ecd58f25a936661d28b989b2f0e543368d97183e1d643a8874f0bde30642f985f1077217642eb8b9904422bc45fa842b180a081c2058dd89b2f1a5c6cb95331565365e6cb817d1b321d6466d4d998cda17bc2f985f11b32336c3a8874f077217642eb8bc704422c7c66a842b040e37626ccccdb0cda17bc3a785d90bae4bf26cbc66d1b2e1d643a8874f03763662acbc24b06a5365e1cb86971b2e1ccaac8c10b2b17025c9394d979b2e56442f78cfd0bda33dc680862f17061bb46da870d2b2a48246aa852f2b1556562f685ef2b2702140418648ab2327443768cdb0b3a3284ac7934903a20594297558f80fe03dc07888909b2f17bc67e85ed19ee340431786ed1b2e362466d85a10b3a1c3462b8ca10a5a14bc1fb81650c92563603f81d0ab170484650558982fa5072998c5cd2661561e229958581f613faac1c5c90b7e3012601cc030b86302a3b9c7730ae15606331866b05a555fe2b9880d105d55f60ef82feaaf748ecabcc6930c0d51fe0b1947eaaef0424098557587ae1002ab9c803105d55c62ac86f2aadf08f410e556d821205740a6556b847609243144ad18df21bd45685569840248ec1228624aacf0bec1328370a72b18ac9ca862295ef139c2718af6aacb1a64148556382d24822ab0c0f301f612329edc0f927b5557e02b8055039d557607b9348aab714242c755598e0a498aaabc38b266d1eb63c587acaa7b54f450255558a161bcaaa9c58f107622949385551a7461cf2444c5eb1111553e35b85d925211dd6177870b0ee954f6a9e8a00aa9b1d645038595141d4b8611892e0aa97416c84383c120d54cae381932aaa8b5514503554988b21292aa3c4db0c5a1b22aa2d50f141e550e1ca949ca41f17bc907554185ea0c92a9fc3a524c554f62c88a06aa770be491a832aaa73498c32c835c86b7196c1ad887c9413282450354598d3e0e84a2c55378c7e1c6aa86c40b24e21734451881b09492826504950d141d282634b8a08aa6b022c5064a0994122844a99c7590e6528265048593140953a634f868709ce1b22504ca09113e1b54506869f29d128264fe953314022824502553393fa1bdc37f8a0f13ee54c634a83970e7154be31682d90d9528268e1950f141e1a5439c837b25ce1c9c2df86db0daa22ac456952f141a27ec1d0869f0e820d74451865310a20e5c4fb86fd141217b498583fb0c5a1c3430786c90a6a07dc14084db246a49ec247552f8b2627f4a96c695072a1ce2a95c62d261554a61d289f8a9d31cf42df8a04a7731bc4a7493b906ed471e34c91c6aa4f0c8c29a5525aa1e548e2d18b1eaa430bd48e8832502ce04caa8fc6050a6154760ff86930515546e4258870aa331a4424484910c0e03d432386450111545e149828f03ea097401c55158c5e17f2a89c6f9070a1cbaa88d2690e79543e2d7950d8b2a2812a85c3fb0a654fb634993eca7f31cac9fc55098b2a2c32a83cabb19f10cf642f87d906794e4632193910c55541627b850101de1362a81c19128cd051e019802d028e50f2a80c30903d550a62138423244250a2a7fc16129fb0534a7dc11502261bcaa7cc4610d764572a7bc8130f1d53d635a82cea9e753743b154f18a42) (ReplayFast.packedGroup 6 0x87486d56438a2e14841fe9112ac830f5c22183fc89f3120c27c5471889a16122e8c0e1093e177c2c380c328e21742b1fc0e508e602b2b1ec08f0159174e2e995f2ac77092c04455d78fbe1e92ae2c1512bae5712b1cc08d01ba030ab1bc447084558d6088814cac67025407480baac631504206562f848a47fab16c10902991d5635b8754ac57025c32754a980a652a2b14c01f004e0222b13c1db05fd589600e80250111588e18986f2ac4301f403f831106a5587e1ec83feac3b21f442b8618ac37014c1e9938cac330c4c1005617826a0c54379561587ae47d421196138d661892b08c31f26f1583e08c8186ac1b0c7c90340998132026c33f560b88a2058c2a98584ac1318141ff548d889e5232b03c2a70181581624e80c2ac070a7406055c1807a5702b00ca5114460e1455b55ff87a6184c207548182165202afec08d08e602baafdc04301e20222afcc4b3097e19faafbc4510a0157d621783d3081a0fa43ff880aabe71adc3ab55f186fa0e7c44155ef87720862af6c5d323ed57ae38283a506824b2c9314c3d872e5272265cc3d1876132c2da85b114c1132e61d8a830b6e30e2261c4c3099619faaf4c2b3057e19faaf3c103031a148c87f55e5885a02043fe94cf08da02eaaf1c53f0281578608183090245577e224861f26b908363e0820ca84700fc0aa804f0882508aaeec4290856020401880d8abb7132421151e38102478a0f7c22503aa07baaecc50b0af614c2aebd42b0249001640692ab000a1032aeac09f05660362ae9c44309924e728f3c0fb23cd574604880c0820f1a5c0838738ab9f0a2c14880f3017550ee5498aad14ea102ca1d55cd86fa2912ac5c09d24e51fd63fa8aaaa8772acc5558aad0fea50ea6dfd5772b15357602a806d05ae0baa6abcd571b7e37ec1858d5cab971b1c6d655c9860e055c09155c782a25716080813eab4f569c71484371c75570e1858ccaab834aac3cb8124ab7f011c0218290ab7b023c05554518bda17cca2855bb810a5302adcc1d11b4556de0ae8109026556d607b8dc182ca07426afc1ad05ad355e6e08d5f060a355a6e0c30706123702ad9c1652b6303c40e855af810607ec09c55ad9b4636941e18da0ab57010401f8dc2ab4f10fc21d8e22ab37075496f559181da563e15d82eaaaef009403680baa6470c8464652ff812a03626ecd21d04391d76363875c9123111c4484d998f4605026cbc0752b1d33c60b28138995f050498385709957042c09b4ca782ba55da646c5ed0be6566a5c8c4b908492e162fd8da896fb200c3d14b7b80a6013c6bd4b7181762d860168130962b05844adc6ed0bde17c42b0855f096a1092468c0cd09a922ce2f785f3043922b62f685f3048a0802421c24505191dbe421876e912317bc2f88551084d1d7614e82e48bff22bc45980888bf322ac45680888bcf0ccc6b743d5808a5642083c6970cea041c024804300ea01dc24881d1009201ec2f785ed00f2192402180471b523674692847712e617ec6da410787aa041a275c1670271135e2f685ef0bce2a2a1eac697072e0e54399875907aa0dec37685ed0bde17e426b88d109d636b43ae852d089623544488db5258a17fa448cdaf0bba18b44ad871b067e2c523aec4eb1b5a145c2f685ef0be21c4438685810af6368c6da84271b56014c21a875d1b420b8c44885972b4a0a0446a8d9d1b5217ec5b883411791224611b89a70696224414088d501ea36746d48501007e17ec2368a8980d6201c1f748919a4a2244059807f08da14023aec67504f61d74a39852b092113ae2f785f109ce13b427585e31b5e1c4438685810af6368c6da8427046e1b1c6d58da100a609ecad28d25134e0d2c05948d187aa19b433a85ef0be2541c5448da711a2136c2ef85e31b6236bc2c0857b084e070c26985da95130e8452a89ab8b2e3042468c3d51b5a4a2445288a70ece47241e483cb067e0b6446885670af617942df85c3196d2346376852d0e36235431685fe89af135c2fc45e7951218bc543451b9516164455244d78e42179c2f685ef09ae1c4438694331b4636d46aa875d1b420f0446895070e024a24450889f238626ac5c285a90a36269c97f8a5493572a2c5ff8cf116c52346a198d550bda17c43638dad08a210046d4852311a22a1c5b095a505025662468c5ef0c5e17ec5448d9d050256923aec27b04ea5694acc89a689af0dec6d785e30bba36b446885970b52324c26b83a117f5135e34f8dad1b5e0dec37686ef0bda17c494e89ab11460cfc428871b0c5a5654229875d0d9204e420082810d0635546d484d71b3923466d785ef11a236d438d833f162a2954a8383a10d4a26aa58ac5ed0bde1a7c4d583a114a618bc52849aba36e4a724d3c5ed0bde289c512862f144523462f685ef0e1e565422981390c923554122851f2b32286a2fcc5ed0bde17e455f8a2b15722b0c34e86fd0c5e234454785911551234634186ed1b6a1c346d7852d0bc60f94364951b0bf917e62cb85a90bf218b4468895b0e225694140827b1b3a36844d3852b11aa56646d686c71721269e2f68da90bf6338a4adc6ed0e3636bc2f18dad0a5a14bc90388d512b336240c88d2491ab112c07a84830a0123462f685ef194e32bc3178caa8bf316a433686ed0cee17b42f78db50eba1c3413d8daf1b42178c2ee8dad1b62114c07a86490a02)))) (q (q (ReplayFast.packedGroup 6 0x4d9a0f4cea70f3213247bb80ff004e007c092966901b6018c07280dd20a6445c7868453100e022488c815f03d259ac88a41e99f9a1e6c41881e8acd7009c00f80350972108c0d68146acd33a9c3cc84c901fe3ddcb358065005a009c00f8033006a5704216966d08da59a42b38439222608141fe56699eee132475387992cda59ac07f80652b8210b488c84752cd159b607f81250f2e1dfc6f38de9015a023ca45d01302330464a4547999eee59cc2648603217a3ddc6f38de90f324d9ea7d8fcc8f33115403280ff006604ec0a887130e1a441418481230f2e1e643ef834d2cda4d9c84196652932201c88a8431222d13267bb84c920a60a4c01396712ce7147c88c567188aa3fc2264d0531eee180c264965f1f9a59c4149c1971d4d0a26144866b052559c60a890bd00ca03fc0168027006657ec078816b0c9e441412b8309024e1e5c3da8ccb2cb9597e0138111202606248298ea702be57ea264c081085a11242298455089e445488b9119222605642648fcd2ce2414a264c455223205642249115085a03fcb2f84c8ace300f4032802d0222404c0c48ea7034a02ec786846d01c2586ab35c03300a6014488a966521b5180e3019497ac963f325becde71bd21bca301cde71bd22df488a8449292e444c3018439086e4464b34d11720a6201e0b680f92c51180e6f48de716fa4454a4b911308923ddc0a8804f007a01940138603100e01f406d87710efa414cafd80f901d63a9c88b95fd1e19201e00f966b23fd180e6f48de716fa4454a4b911308923ddc88c96690bea201c30185f50a4211240a8804f007a019401680351bce37a4b3883ef0ffe20ac3b6967304e202eca1485370ae559ce753828f01ca037412b911729263c32b38c02d08da02ec753847329aa445a403c52102a2013c01e8065004e036c035880707de414c03e95fb01f23a9c2399116acd337a46f38b7d222a525c8898f7702a2013c01e80650066080418082f929e21e5c9558327003e036c8ff803306a20802a4bc02d004e007c0198035291a1814949820105f21bca5becf77005a009c00f8033006a525c5be911907da444c102948c87db054407f803307a61484b3094f1060208042fa83ed2cbe1ff2b30c0ff0f22597e3ce95e296fb525c5be80332cbe04ec019863f043a1c4c9b35497886610bc88c966122252df67bb8151009e00f40328b7d22321154b30911307a659a4b36806b100e525c2fa83ed0a2e16140b6966f8e1a420aa4bc033292e0802b36c027003e036c044966b82da414ab34c455009e019407f8027003e14dc0a187a32556036c2bf8088a92f0be47bb8b7d292e4462b31c14329a21042b30c0330c0a597e10082f9292f1c4c1934b7d82a203fc0198035292e1e7c3c98b7d2226523430285170402596e180812696fb525c3cf879302a22df4a7885f506020802264c151009e01940168453089e445c88994db2bca3a9a032cde71bd248d403291050452436c1118033099208725bec52107a6525c5be83ec89930194882822f217a08dc88e80330446132431f82009fe305b4afd44c980ca0be419340658992447411890bd0066088cb2d82010d2608ac86d821904ae0a3c032930b005a3fc41a9565b8066132488e8231217a009c00f802d00ca4a4c6f38de92c4513266f38de9246a13247bb551f8e26547c10044c98e260474013801f006600b40328205a52614ba0f4c53f0ae50196b258fcd006a132488a81e906020be4102965b1eee0caca46911300ca1c4c88c565b83d20be46f38de9021e1bca032c53f00d20194a7885212ca71e6c4188572840b1324019965283d31324111803303d24474118822b217a436c10093a5043907a626491152c963f340348223006600d46f38de90e26446429f81e90bea4e9410e90db044a42f4a46911307a648d47bb852107da1ff4404879d08220814a4b41e9ac963f341118033006a379c6f48201217a089486d821d0c2248d47bb965b07a601a429f841110161e4c3ff81e8aca7088c88e822b21b608748ded2410c45132611180330992447411590db043208c485e965f1bce37a491a91bd0402595434982570886590414780b92c5146f67bb82230066132488e822b21b6086411890bd2cbe379c6f483012c46144c08c9013237a594c88c51bd852a592c7e6806900ca01848de8443088a444c88b852129e21e443cd92eb106215dc2f09053223606b4ae88f0ca37b0194030822301fe00d4b148423092a033c78694470f121e5428f81268993592c7e6806900ca088c00f8033006a379c6f484490e26599491a911921b63ddc11290bd291a444c29084c90c7e46f4b0c830129e21e443cd92eb1062598c2b944c9a232592c034806500c200b4013801f006600d46f38de9084a109c24a853726d6157c2b986f3099220a408b8f0d25d65982b2fd65f2ccf1c3c88f56658c3e0872b2fc351044600cc6f4911d046208ac85e90db0402595410e82190d26095cb2f9640acc7592c7e68061006a379c6f485370a7a108c88d84952bb61bcc78681192cc3511c809565f851e11fc911565d8432436a0f4c06900ca53c429081e8ac7b0624b1e565ba22659662278400acaf11242135655aaf20802b29c711223d593eb278ea6aca3009c00f844b1969593e236964d81e202eab25cde71bd253eab24c46d08e6591e05d8ea6ac8b) (q (ReplayFast.packedGroup 6 0x5a961be82df2d415a8e1c582df2652528ab28c2f92ca15a861cf83c52be15a7e8ee835cad3b0e5c39a569ba22a3242b4cc257059d5a5e325865328ad5a565f18c2707522cf2964c247259155ceab98572ad2721f43e98338ad23059ca55479987fa1e6420054e5887a039c3b143ef887617ec05d846d07de5394b44568f888a12d421440178a521bca002c53f020a050a001c017000a000c3d18142ad1b00cc0a6568b809e05543b85689845617ec0f6c1d503d94dce07680d92baa4dcab43c5d50ac55a1613182c926e55a0e30f8424ad0319a426a567f8ae64c1c0a0567d8d76134ab3dc6050401510e0818159031a510ab3cc2372cef056c3b8567582b615dab39c6730cfa1362094c309025159be0b48205026559b601583fcacd7198c339828aac9f4454b27566981f24d22b33c0ef01b1479e12491e6acc30294051867eacbf03e4280565d814a11aab29c61b096e10929b3c0f526cd594617b8038ac9f2a9c54185a7153d520e0eb9482996b057c65a53c38e564f0ab25c6b907721d42b24c2f705f24a2ab23d26b0d9d591616f86caac8717c42f786ed0aba0b562228424859b0b5433982cc85571a8c15556318d1e1ce2af2c8a72539576e44f91c327b9575e34c8488ab8b07dc0f153c9a792123aac6d27307ae1bcc17d8038aa2b17c42f68400a92f1a0ca8a484790d6211c2f25115a22a16442cb85951519522e54f8c910b6a3362a44c3ab14714c0e3429512a38302dc88ec25d014d221e1288886a2330404ae25115a22a2ac488bc59b150944562d1859d193d444e21b83d3093658c286dc15129113f362c38a909d4f0d34aeb813e9bd3108cb09842696fb11d40cb879b811a1e6a003c00720a5201e34891c0800f001c401c0832b191e6e06e80ac8f331a4430445cf84e219fa00cc01903d9156e2ef85870b9d13260ea820887db526c05d4293808210dc9554205804e007c0b48451011107a6223808880cb0244b024007800e043c0868b7c801b11d4a81400780ca03fc0168027003e3ddc01e81e9223a1324102911908820a4c088901307da414c0af8007222e03e4b28808922261114290911500a6586cae0846d0312591a003cf77040a446428f82930222404c7bb818d0526414c0af83ed03d244741029119088213247bb806501fe00b4013801f2b820494029804d000e00343cb91151e1a1dfc40180eb0112110c889963f2c9e0fa21f6c0db0526009c00f879b0526201c2ad9115052607a488e8205223211047bb802d0066112c88983d30f323a9caf288091bd20fb42084de9840a4464149855b222a14ec88d81a920a51e6606e8798900f445c0708799a0a60694786455b840a44647bb851f052613247bb80ff0ab60494b2f9053034a11143cc455b81b60a4c013801f0ab6444c221879b8112057c829455ba0a61e6c41880350526156c88d80db040a4464264815f2c52111488b85e12605156e2ad8806852707a488e8205223211042648f7700ca03fc01a8fcd009e0a4c6f491130a425704a4585370a7a14fc88d9115100f201c22290db222d522e220948a9bd30a4c7e681e9223a081488c844109923ddca4b8de8a9b74aac4178574a92f013c01e806501fe00d429b853d0a7e446c88a84430846201c24a84b50ee2570488b88210ad2590c23684eea917594c09246038f3e1e4ca2143ed8c22184cb2242939f9a013c0f4911d040a446422084c91eee00f403280330c06445429f905307da444c14980db01e203ac07c94a90ec63a9c78691170f12202424e945b08260a54309965c87db081488c81e9223a11042648f7707da598485e94f106020c2488291eb82d60d4a149cf77005a47ac88b829326cf120c05d51eb83d24474102911909923ddc22080650a3e47aa301cfcd03d244741029119088213247bb8065005a180c04084450886445c88985212c9247ac29e911b26ce436e86d9052a6cf081488c8f770a42013c0f4911d0882132401e806500664aac3b687970ffe53c41f783010bea17ec10090bca3d7414c9b3911b0bc215c48f58828a6cf013c01e90db0ec647ae3ce8880a1b703840d68f0c8c07180c29b8de99f9a07a488e8205223211042648f7701fe05043d388311bd1180e7e68603006a013c0f4911d040a446422084c91eee00f403287a30f4e4aac4188807223614f46f4c51f0ae5201e21184b52bb61e6688b80e11e19180e01a8423092a3f3402781e9223a081488c844109923ddc01e806501fe00cc0a0813f0a7a446c25a95db222e3c34070876325d6511c0639013052a086486d833703764442102d053099207a488e8f77007a019410291170c0644543cc911b034606b48098f0d01c2024424e94a90f12030a3ccc603222a592c7e681e9223a081488b843f02da13247bb854109361e64226911307a6103440987a711011e6624d8541009e0194013801f2bf6022475380db01d6536c8f58f0d25d65812301d64b1f9a013c0f4911d040a445c21f816d09923ddc01e806501fe009c00f8de71bd2111cafd80891d4e036c07594db25561db478687a90f2e1deca45808d031251dc0568599030113267bb8151292d0816228880683d307a47bb82052ce6009c264420583d2009c1029119099359c4b3742058c0613242b396671eee42f40168027003e00cc882832d0612081450d41e99eee379c6f481e902a2) (ReplayFast.packedGroup 6 0x4deaba1c25f2e855f2612b951caf8f5c4499d57c5847e087abe1c4fd26555f061c993f8af7f1a7c99557bd8d765d62bddd661030d5ee604b964ca8af0eb4356825128ad5ede06b86bb2f6b4a8cbd9c67d05a55ec605e82d6af5f222467d48678d5e1164433573588ba5cd2bd6c0d703995eae339828eaf530bc432a57a787e60f8abd2c88d2a7346d48ee9538af471a9430c57a18d2608029f1c2f127c6544abcfc6830cc15e66bcc8b54af375e2cbcd8a4eaf3b0e843f1579b87022ac2bcccb7f09be2d62bcbc3170de55e563c580c0af27011c022832aaf2310843599394af1f0e9cbc0578d81ae0b32bbcd77916960e2c60e578b871a0dfc60e578981e24b52bb4d76917020e245585787840e1862bc2d1c52e3d19563908654af075a5cb5a57618e4a470cbb057818d5a498a372c2ed0e720dec1ae465b8fca196a32ac6550dca21fc95d865b914254e232ac65b0ca95dfe05e82acaefb0e9c578577b839a072404e80d8aef30e041be8b80aeef45ec8b685211f215dd604680dd015d5dce1d09771873e2cca9fbc08127ed5dbe2eb8752aed70df4bb5576d8fca57c2bb5c37f14415da61c6838b14415d962829764aecf096c1bc57658c9a28e2bb1c36d0cfd5d86370887caebf07143a581c6a85b04040a8942ca6234c440a0575d87725d6e2ec95f2aeb35984b895757832a39ca9dec3b727795d56b858490a6ef0ed49bb57538d62188a9ffc697020e4ffab71c2df2dc55d462268404ae9f1ae4ba7574d85be5d32ba7c5d72e8d5d3635186ceae970124023860eae931ae4ba3c3b90ead47960eb828c8c9b0e0438f839d05e61c2c32691e50e5d5d168ee86e18cb61b841ae51938d8e464aba0c62d2e815d0e10b96c4ae830cfc38d573f8d2212321f5c5fb07d55cf621f8770ae771aec26a57398c5a0f9430357378c5e1c2430a57358d5e19823eec7dd06995cce02c805b0c555cc633e828cae5f183447d572d84121efe3df87a2ae57021c10d572987462f32b93d1f5099d50b6a16813e8c171a4430552558bd64952a8dd235026d4c8601a803726410f9e37d86872a360f9ab92c17d2e470e7c1288360ae43032c07e571f873a4f72b8ec5eb0d4e1982b8dc65f06c15c6604b8186ae2f10042455715805a04cab89c119030d4956383887e8c2f0aa492a8616a7cf1f2c42882a90d96080c9f343c584a20b7c1e2835c8ec31edc3b057118c5a4fb2b5cc2f72d715c3e3588624a2af11341fe4f83a2ae3e0a3e2c86f0f8a50dab5cc2592d715c3626a970b8cd219f414854c5a98a4f72b84c04700860a22b83c4d508ae198262cc6870d063162b82c461091d5c0e1d183caae033de480a81891d515bfe0fa8290adfb0f6423551578a3e148c8ab4f8797c60b7c5744f839f0614747c356fb82ce51e2b7cc25b05ea0e441bb56f787224ef2b7ac45d0b1d4a9e35092a686eb0ed41308374890f11fc243867ea8330ed4a0c56f3a8ca516ab78c09901755bbeae7809705215bb612482eaadd7148c7c4551baa361b2ab74c6630ce21222b73c44d08015b961f28488a03b40740c68f80adc71a8c36556e18c7e1892b60c3b32d815b7e035882309dd5b76304860d08860f5c34883fcadb73d5c0c68ffa826b05a409a441f80b6107c01c56d9847a086ab6bc62f1a29203e407886eadab41b41e0905cada7029404b848eada3015c02a81cc87c30f8428a56cfa506086ab66c7230a0e21f2b65c28109194a8e35d92a2ad930e94aac56c784c20ecc1bc53b790ce21ba600c25105e6081c3ebc33905521f2c3eb4bb984b24eda5cacb9507420e745dc4b9598020e945ca56c58d6a0b3ca978624ad8718b436556c184c248ca99cc6a905be4ce2b5fc0cd09a15af638291b523ba498c32c924aaa1b1a8ca8656bb8d321242b5cc1f503c54ce610393392d415ade1c08251266e4ad492556b587021cbc44691dd07421c14925865927455a7e44686592d3d5ace2248422a55f0b7c95756b18d5a0b7c8e5929cad5f00bc12c95cea7474e8c9315407aa264ad4a0356a18c5e4ceab0ec5eb2c39547e125951ea57303d495c4003809e000a8ecc5d523b147ce2f591f2ac3710bcb0d4ea782a63a9ab0bc1672c2d35760388d5cacf317bc37954638bda518a9b6c72b26d94dc602d9370ac8b0df4b505583888259e2a86c6852c89174604885d0801b038400655038122580a601d5831805537e06e9502828f01dc0a346dd8456537a32ec6ab2a190d6e32e835a8cab195436e56ad8d624e52aacc69f2ab100160aa8004aceb1104b3a412982ae04a265ac057196957860ab95e080cb0384032560581c25812affc43b2bfd58562219614abc70554af155fd81c257f2ae1c2252b8536fe0218dbea8cf0374a3354cf8866533aa78c15529e1538611594e0aa0308bca80544f8b2a513ab41c4492d0559ee122967a8c03114c30056538892594a8e0c465238158661219618a90305a4a405609889e5822b32c23f2cc9332e1128cca9b2f19946cb54d382ce534a444c6a71111516e06e945aa8930384a24544581ce5112442c701110922060a8888090f71c0443d4877847621da436c72510d921961ed886490ab011442a49fbaa8a27eab55c16528f1575607695d4aaeb110caba52ff81d24bfab54c6950e714e76221939ca6bf11149af523f83ae48fa91ec44324795a9e35d80d705ad))) (q (ReplayFast.packedGroup 6 0x63666ad85211bd5635e11f9280b1ab07446d058d38bda17bca3ec08128f963462269514b19f16ec67158cd8d8e37dac65c75b0e2d572e6da95cb1b41632633a86ed0bda19942f8844b089a123c2978402b18f1c6422a92c4ab170444ac552b18cda19dc9589280b18b1c64c61c4550c91630622884fea7f35e4c9fc58bfa016064474d58bdb17a3d9a966c451259961cec3991152c9e16a464a58bd832e3a6ac5dcaa93173164455958b7874e0b7c89456818cc65a02c5ac6930c7e1822c59c57b0e294f9618f8352a6a321c440b86a1254e4d4416c93e4a3533cd425191a8b16346bc8d5849d1e7162ae35b846109b125764ab98ab12b962be22c865cb15b3b2c81381891f3d62ae2cb88bcb15318bc52958a78d625ccac52d2a331266072c51d0b10c26427aa50c2df29425d321c7c38f311158be023962ea8ff111ca3f8555006a108ac50d8a10b86172466b58a1998216fc65b589f8e0a0e9498e56af8d2607dcb57589d80ae016c2b2589b87320a429cfd6e10d2618fc9cf56dd8c7e5b7292bc5e1210d494623a849f28cd217e0aa87aa8fb3111491884fb095e19fa0f4c05b03d11da635782f3073a1c2c103924f10ae217c8e187690fb2491492b9250af63080cbd858998be608846ef433d867a1862154c6a90551226e356889aafe71c0cbf947e3870e1f8abc0c7032f01625e7dd874b1f7d0d962e485092fe650241b2889f0cb21d12b7ac5092de95cee230973ab12b1f4432d5893888a109a927c707249d624628287030ca95f3638497cca75b141c9d657ed8bde108435997ed0de618aca7d957caeff5dfc26c588f88d2034c26c571b87421724381850906fe05f42c797f32e355e7e2f4979eb0df0e7c894574581da0baa93fc7250e5e2254446974530dd1dae2f4868924fe4cda1b1c76b06c56236af8982d2dc5515637a96b49137226cc4686db28a9623693186d51135622e1d59558b1131a14397483d9076229441e92bb310f0e8436f56fb8c5618941ee96b285530ea4922820726360aa2132c2fb04ca0de2b51c3f50a65195e8da88330a12172432b932aa49f1a9c92753fb87465a8a9b1c3912df20bd49fd9363238e5beac42c09700715f8e35683a70e895866b0c885909595a7e1d096972fc65a7c3975883839202740e65813b02629641c68c2ab103011c022832891a313d446852f798de4bdac3fc3252d220caa619c4e718655b7635896dd2ea55286a5083caadbb5b7431252b5a56a6052c3ec5bb0b822eaa8f8c25b072247c2a35c1d528d6332aacdc0512b354fbe9f7862ab0f71a64baa46e38dc6163ac3cc67d091161de89785fb218561d61bd9336b0e716bcb275871874a2122a02c3a728091f363e6929c8dbf4a743a086590dbd61be1289734a2c7458c865586d8b964a6ac35c69f253961a63178888b03318bcc0c586785be0e041cf9865a5324cdac31c41d27295e0e3829782b0c3101c1019618b0bf1aac2e5873c96171a843518b0ab0bb2254428950c8edf17a49db463b8ede18eac2dc4f7215161663ac95ecb0af1adc2675855899e614e2238426b0a30b7c953584f897619fac26d41f21b558ee229963ab0971764c24c75923ed611e2ec91f6b08b170cb58c70310d530661d396b094a7294c60c57b585be0f2aa9fc0d70d7603e407b97b4981f1c14a9f4a5394a6165c607584386f65aa2c20c50b0af6157ac1fc3412d4560f606b84d2ab370894acd54b78f421ef4a5b583b811a0302c1cc44d0092015407692c8b06f44f47bf8521225d60d60b29208b0671e5c09358319d12065c7ac582f80fa04c29e3c261278d549e40383fb2a4d60b642887e6b0570404ae058298a1219321f5c43b07d5540e06f9502828f01bc0a357a38bda4f0ab0cc7012f454ffe39393fe98b31a1462c41db83b65862c13d1ff0112015426854f380a253caac6c05b2b19609658e8b3b08162c22c11d77b01da0732c10cf63032e3a5abe6c2f32f9a49122d9d8210b3216cc50f582196a6167450b56dda9065b72c0fc1dd04411a3e347974ab03b035c8f0581b8d42138c36458198d3a1b22c0bc0910f55517e080945eb02b09441ae52a78d0e4a9ac09c37f07022b12c08c67d2fdd603e1bf837d14350c361be830cb01b0dfc1be8a1ea7bb0dfc9ee580b84b20862c04c37f06fa28a2c03c3d707fd50268e1927d2811357e0d78d5eb00b138c367573989ce1a1c36755498d3e1b22a97c4dd2a9132be0be8ab08ec3055465741ef807e1d840f744798d925ce423c551da7da54bca8e57fb8a5a14bc1fb97faa81350242c7580383ae59ea430c7b110c160063388490afff1c9435682510cc130c627184e718612d462738b50afc31c9cbf057fd8776072abfdc12f01115fe619f8338afef0f94299569d8d2e5a72bf7c6bb2fdd50be35d80d7040650babfac6bb28015fce95d88a70fd220ec28485c90e8a195e32b858eafe319f416853dd82fa4f72bf7c0d705a15fb62108564afd71aac2e58744af070bcc1d59782afd3095c16857e78d6a1892bf2c26904f219fabedc33f2fb5221e3568886afc75a5c9d157e18d764ffabefc17d163d5f762da8aaeafb7080c19c57d98cc652f4248844b09fd5f5e1239224afab0bd4195810b2a415f4e20d83e2afa31a7c3558c7caf9f015c02a81c4af9b081c3f287d506714e9e22c86c9274e1292be5c07f0196) (q (ReplayFast.packedGroup 6 0x9dca288d31060200ec3ee4d8b80a2370cad581d526f935ce6b98da880cf08a42f685ef085a36146bc8333258a36146bc806700c610b471495a7086a03ec71084ff092a12e46a580c7296e1e226c2c5ed0bde10b46ac92c51c5135662168dcb086a350eb6b8e2098531bbc13a832728a108261148c291b8607545a78deb1a8636a43dc8b3f1ab208225a7c0df07822d3a6a3c1ab1c29350e3d78c291b86350c6a580dd1a8e34c26b9c3331ab30cbc6bc81a71c29351e13d8ccb060a38226a1cda90f5e30a46e181d50cee1bbc02a81071996540418083051ac238245c9839903560de2614cc291bd6038c68cc3c31a6230ae1408e08985309d413b8e091a620ef406e8b4f9b5238540d58d4a929f02a44a78b4f034236a2612d3711c412d3e07f8d91020604146b08d79008a015c9b44b3f84520ccc104494f8cda19dc4a789e785ae2e24169494f9a9638544a6808d01ba253c3c487bd002a17bc2f982211bae279c6bc810502020cdc6c88d61041208a41128dff10aa370a4f3cd4b1c2a253407f80a900ae279c6c89369020601146b049e780ae385433681b50eae05e44f383a511d1279ec7689df874225a61d28ad8929b17bc2f98295054e25324a7c5ef0be60304b038295129b08846eb489da3964a222dac66d0cee17bc8f79451059d05e60bc894d129e16d4083889d073a2d3c615838b06820e646fd494f92d205e41cd926d0b6a253444e86770bda19942f782a3129e01ec0248047008624ac1a0828d2b524b147024969929a0e8c0bc45b5929a05e41d18b3f020e05e41cd866d0cee17bc2da91ef059e1d6c68c45b5913a1bbcc408107129a05e41cd866d0cee17cc2f8832506520decb7b839d12d2277c16980d1007204b42da49df8bda30940838c2b0dea1a242f78a5305b230a4317869d0d9649acc44494f8bda2774151494d93be346433685ef02f217cc1cd8677129a2bac167821d010601fcc6a889d02f217bc336839b0cee253457582cf0be60874041807f078256e24a6c94d129e05e41cd86770dde2c04c76837882f322740bc8db713ce1c645f3d8d32691279e4f3817982f2350c0838be69a871cb43ad417993be05e468cc89d0bda17bcc638716971317bc2f989e984760872151c9e900b219b433b83b325a227a20bcc1070cda19dc1518d19171205e416881ab1a8505e62f785f3043a241c03f808302f1350e3ad8db69a33041c316875b13cd34569f095d093d31bbc4f44d09962a1c6a5c9c0450be617c404e810b00712e361b48398971319b433b82cf120e386a151c2a3167f28440838b3f0b5e2cca4f3c89d0e2d241e2f785f3047e08722f3cd731b0a184c6bd458d9b46179c6cf42a38bde17cc14a822105460eec6ea82070b1a041c68a458d8bde17cc14a822105460eec6ea85ed040e3424b5b98dc8547227433b86ef0bde0a8c2c68377120e081c55f827b2df22e341a08d8f032234b2483c5ef0be60a54110889d1ba20d0437786770b1a0ddc48383911455241e2f785f3052a08842c68d8b0dde19dc1bb82a304f634a40c48d592b6a367a2c6c5ef0be60a54110858d1baa06846cf458d852a17bc483820713ce63b2151c2950bde0a8c483820713ce63b444e86770dde0de42c68de5066635d40d38da08b1b1bbc33b837706f60de42f785ed040e342444e829f053a0a5c08396f91a2a2e3438f83411b1e351c0e18e030b1a33a2151c5ef0be60a541108dd51b9e63a41bd83690bde17cc14a82211b16346444e8dd10bda0d046cf81ab035e350c6ef82990546041cb7c8b8917262de42c6c58d0ed563be2bd9432b1d322746e883c31ba56376529820715e9300638486a9075230029f2c085010e0d4a44ec1071139384667b862f1a0137de0b583531a2f01fc96a4d139c2238b25eecdf71b552276c74889d1a2e1d6c5ee8e48913b22749f2844d31a22184c7486ef0dce17bc3ad8e490af64dc46878cfd1a2616bcc6e53e5b1d24e2e3ad87149c6b19d4332848e9c2338ec3098ddc9bef367c3098db49bc706ec16b4d0f9a1e39226b3c5231acd372e21d84411c4932c60b393e490c317bc2f9956e8b6b16d45478ac50b4e2aca2dac861194216d468148618b5e16a4658463d90c218f2687cde30c2638d24f4d8ed2d8d241e4a789e9040e241a44ec89d020e323418e85ef23de011cc7486770dde1d6c7248e111bc6604c1bb8d0f0c2638d402d98ec9a1f34541c68abe97bb17b42f78d0e966f0c7c275489d913a277e083875a913b22742f785f3048e0874c7486750bda17c47248e2b1b96378c2fd87151a122f741038613166e38d49c589df084a22449514d0d970a36d244ed8e90cda19dc2f686650bde17c47248e2b1b9637dc2fd89dd1a1a342436382df0e2a38f459b816f296222749058de305a2184c5c88e34b1db060c0c29272b1b363646f958eb83760dda936c6770dde17cc2f8890515d6241c1ce8af524da0de2c74c70f1b6e63a404092d4b1d317b42f79380b1cf34c423a8e22b1cb08fc10d58e39b3a368c1828da4a6674ccc6aa58e184764a026dec22f046636f2c6fc48307fd5b5e2f785f10aaa109a967cdbb0bf6375a58ac52b31a1277e2f689df13ba03ec12386ef0dce17bc22292cf25922c549b85329a6524cda5c2cb851b39343eb6b8d0eb1bb17b42f78abf0c5e2ae2642c69d0d423212c6dc0e90111) (ReplayFast.packedGroup 6 0x36a4332846f0012358433a8165034607446c880f101f24f6c69898e703222982237c6750cca389c2378d910b0e18c4698849103222a7c53085dd31ce3894b348da88c63389c2378d910b0e19d437680091ac2011433285ef0be617c43188055012a58cc01c8107091204246bc8d8b0fba15942228b908fbb32cc54885af197118c60048d610cda19d43ee84d509b2111431886ed2b6e5b5c29647dd9a96389c0048d610dda18c4adb852d0fba127c2518e231c421144b6b47dd9c4e11bc6c8858718e2177c6d496691c4518c623780091ac256cc0e3446f8cea1bb471380091ac219b4085806708de34c41ea809700ae016cc4e81871af213649488d8b18de266a237c0091ac2019c054846f0cea19942488d4b1c4e19b471184d531ce177c24f8c2e88df37540048d6108de05a40e88da888df00246b086ed0a5a5aac6d4429f9b5207ae0b292da80cf01545c9400b8bde17c4c4940099b52019c6f5894f1bfe07ac0048d3101e2019c6f5894f1bfe055c2f785f30342069c0d581af1b2235e46a58e270206362c0a087a303a21e2c041821d2a06375a004c00b001206246c88da90342253c0338deb1bfe07ae1e08e14836319b433b85ef0be606840cf82d30441019e4a78dff0bde17cc6d4806713d2375a005c94f1bfe0474119822f1bd630a46e140098016388c4a78dff02ae00246bc810103d634c414f81230f2e06c43da8b4e853f253c6ff8309060e30ac6e141eb801235e4080804f0016388c4a78dff02ae047401e8d1b0bda03940d8812306020c241838dc3185248ec4568deb1bae38a4ad3810706661b1c0598bdb05ca2f8c237829f052e1daa0d8c101009e388c4a78dff02ae00f42f785f10f221e5c3ce92ab085a569c2188e21084e14dc0a18333120e375a004c00b1c46253c6ff8157007a18c43ee87971b1e00246a5804d0eda1ec40d88dc30612048c00a81ea8ebb17cc2f88043310906c60058e231b1e00f4318894f1bfe055c0048d4b009a1db43bd87dd0f2e015c2f985f1008e06c4180812301fe003c08180391b22025c0558d308363253c08e8c291bd601346ff8157007a17b491d88ad1bae1d7471440098016388c6c787dd0f2e18c402b894f1bfe055c01e85ed036237ac0048dc3008e562c6c8810302460c04183923b115a38246eb8e29050235cc698877b239500263ee87970016388c6c78631129e37fc0ab803d0612048c004801525bd06c64a78dff023a30a46e195e1036236423eec00b1c461ed43ee8b4f81ce03846c28deb1a96375c458c23b056e4a023eec03d0016388c318894f1bfe055c95580511bae253c6ff85ed0fba48ec6e1830911611f7608e86ef0bde47bc1944631885a10f42188d431c49002e4a78dff02ae047401e86ef1b961f746c8810300160c04194812318521e5c6f586311a96013406f92ab1b5203e40e8816d02be3092318c94f023a1bbc0058329185237ac6ff83c11a8e36a2005cda9129e37fc00580671712375a005cdeb1a32370c3ee8d910206253c6ff81571ab2048c3cb87b50f26372c2f781f1199654046eb800b144a18c44838e288c63253c6ff8157007a18c45a7876c9a331f746c88103129e37fc0ab8d5902461e5c3bf811d185237ac68c91cb811e038c0554d598fba36444a78dff1b96055c08e803d0dda1bbc37385ed0bde17cc2f88309060e370c704804718520804456802924760a046f580871c52375c69880e300a256f43be8771295235647108b9126dd1f764a78dff0bda17cc6d480f90fba0c041848dc3296608024a6c6770cca0a323eecda9239634c4935894f1bfe055c9688d4b034238544a687dca5a3067c6d451cb929e047437791cb24db0ca41408326a4d703740cf8d4aa397047437685331436041c5148e1b8b4e28826e5c5ed0bde088c11b8e2908a619224a7cda925ba36a496a88611bae253c3d88d850ef603c40758d311a960234c7380ae9b0b388c07380e51bd634c413d82771c12570c6e1494f90c21e7c08e803d1bae01446c28d7902a2253c6e5876d1c36388c072926b1a61386e6c28d790202386c3cf8451088a472c712526b8dde039c6f58da9048e09dc13d816b23f1386e6c28d790f3e040437786e70bde386c712895b26e2472eaf18e209c3736146bc879f023a1bb40b788810a6e14cc2c24dcb9af217bc2f8842d1b9630943898e29086a38842138ddf8a6e2202612c42d0dde1b9c2f78e250866256c6124dd581f236a26e5cdcb1c45373e06e983a9b0b361470a81a71b51372e21e95a70e2638926c2cdd71b0a253414d8d4b1bd603b4123829505d536161cd866d0cee36146f582cf1b96388c7158dcf1baa1d5c0bc83a515cd37560d48da89b9f1b1c3878e289b974b746d44d858736375c028803d0cda19dc1238dcb02f21d443ab870f1b0a38a4388822b1c4a05643b680db05d606fc16b4dcb9c56091c1cd81611bae01443dd803d0bde1c3c6c28e2906a61c441158e2502b21db406d8d8f1c460bac6e596f71c42184c10783ab14a5372e33b85ef0be21114b5384249b1f03846d481a51a95253e115894f1c51362e29b85ef0be214f42a08e2530a638826b9c05104561db24a7c70f1c551f766a5894f3076523c091406780ce0cfcaae871a841305b438d406781ee019c14a96ec80cf019c0ad8da92aba3892033c2091ae6019c11480511b16))))) (q (q (q (ReplayFast.packedGroup 6 0x11342974d478cea101c33680bd09b6134c00485ed0cca17c46a3848f07fe296c22684751a6e178c53a4d478012208e69895b08c6719d433680bd09b6134c070804d0bda17bc6c4882310c235bc53b8a79118a0f543ae8d5501fe05446a3844d31a2145cae082230c6619246da4d479aaa1bb42978daf0a3e29ba411c0e109b619d42f686650be2123c69283ff011a11d4056844d0f0636bc41185e309dd30b633a84070cda02f426d84d31a8e30b42ca8a72985b19d4203866d017a136c2698c2c9ac308fc1684d478cea101c33680bd09b6134c40f8985185b041c53e49858b3e29ca40fc43101c2207a001c009000626146c4895909e236b4070818d1aaa2c546d785e3087a30b423687851b56127440fc4ef103e4bac032478581c217bc91e849509de1e1440f4c2d89e236b405e866d0cea17b42f883ff0886134c6d581071859261600489851a8d356672498cd1c79352e03781d09a8f34c4a608d46985b12746164d478cea17b433285f107fe123c07c93490dda545429786650cea17b42f883ff03d6123a698c0490dda17b42f88085010601bc03e816d2a2a34c41ff47dd8b2e1f726a1c6770cea029c02486ed0dde1b9c2f785f300b647d49b4814b23b22c549b74985817a002433686750bde13c44c2923d23ea175426a49858006002407893491309312e6a18c710b4631fa4c2c67509e219b405e84d3130a03c462581d100921bb4042808300de5454698d7fb1a61350e2d7859718e934c637683f70a5e0594b1481309897041c616cc4b186a168c6164c4b8b4216dc63a4985930a13c46ca818d2b6635924c2c5ef092a48f402680e1093a364c4c28193031a382c6b18b151c5e178c62595150a2e38bc21e816501e217b42f78d311c66350c700815b0aee20bc3248223048a4aac01f8dc49a87092cb1496109a6303c43168d19a5aa1c6a625cb15089e0fdc59b871a930b17b42f883ff010a56c2278c5ed0be2112cc6f4003817a002433686750bde000c27889851a32025c9b384d5247a2e4c68c88610bde00243368675017a025c9b384d5247a34c4625817903421d5a698c8610dda15940838d691c620664706827b034237d405e866d0cee17bc70c82d30542609468dc5a31605312e39d8c4b0011346600486750dda17b433285f1319254541ff852f2cd2123a625c1790dda17bc91e856518de30ae97a92fa97272e4c71c849d1c61309697e8c250a7614f46bd4c259c5e15046bf498589e2000c05e80090cda19d46d88d55026613546d6849f0bde48f46aa81331b5a36c40cb85df130a3492430c05710c126163768c4b130a1594430c1110eb904ce2f685f108960ffc241813289e3000c00485ed0be213c422583ff0906068c4be44f1834613c2318c5ed0bde4b12278c003009a002433a85ed0cca17c46aa8dad01c218c422698d1112206d41ff8517243636ac6b7846d091e066424e81510202369413d8da110c2208427895cb13031c346db4861807a17b42f987950ee2049c111822d060208046ce4631800602f4004866d0cea1bb42f6863109a614bcaba46319b5a36bc001863100121bb42f7923d1b5612744c0875d022215846b7853f18d230945ee88610e35309637685ed0be214bcb2c4981800625f66aa8133832e3492001c009009217b433285f1162a042c4be80030266068c318927307aa5b4c69283ff0336113c6d2960d0e3518c66d68daf017a19b433a805700b618c46b784d3260a36aa099c00302162c5402680bd0cda19d42f685ef0be239046d88e3909aa178c21e80e1247a38c424e813307fe36fc2278d391c8600ec23a819b09de3834410960d2b06380a099c1652412042c33296d3030e0684b7b4003821604cc58a85ed0bde17c422583ff0906000c91e898103d636c24c0c1a31b5e34946d580dd03363694a3081a32c1a368c0ad84330a2e48240da83231ade367429f94992825000e2f685f108960ffc2418b15017a12544c084b5034636bc6928dab0076023406e819b1b4a58340bd960d1b46056c219804d0bde17cc90481b5064635bc6ce853f045e1dc40018789066603146cf82950441260658a866d0cea1bb42f78db109b206742af91f482675454042813292fb16e408580090cda19d43768c2507aa025c02d989d26ce061c2678b93252225f44c085c902f130960048c25162a17bc68c923d1856128c0f58daa9a33112ca8a85170bda17c41ff85b9162a013405e80490cda19d437686770cca17bc26c84f500b647d429b855f02ba329c0448223033a36bc69285dd007603740cd8da52c1a0c8c6d1815b0ee611046da91e7051930ae2dc96431856312e2dc866d0bde17cc97d8c7b02f21d5cba481a1160a08845d682071b3d30ae2ee81eb1b5d30962dc867500122c5405e866d0cca17bc26a848f247a2e4c5ed85dd0bbe38da5edcc2f0b4231c25c9c49f094638b23d6d465015506063d6818091d705043d388310ae918c6376805700b61582237c33711d50a7e02a93f0801300246b0829f08de18c43ac8e2a8c6318c433a86650912277a5c8c10924e5277ea2789df0b2e168462a49dfa89e2ac42c98a6a88df05e46d4846f0012358402286770dde05940d181d1035a06bc040807f00da03dc6a58e1525620de41668deb0542277a5a7c1bf0ac127a61808ca693372a9c2d58a60929f16b42d78c4a8c63) (q (ReplayFast.packedGroup 6 0x11b423a96331a4902a626b8b150e36135c02a85f10be601246d680a901ca349404a8039021235bc58a8daf0bc622c407686ed0bde091c91284431b562f742b0853f197d02a60588d9d1162367c07684d7162a36bc0338db51b5a10fc118803f00aa01242f985f10152349404a803901fe04246b7815529e60cdc1998da71b460aeca6540a99b3e014458a8daf1b6a36b421f8d9d046200fc2f685f1129a4aac41785771b4602a420185170bc659d2054c0a91c6915de0548677048e48942218bdd0aee32c4ab2494d962a36bc0ad81551b4635bc123922508862f742bb83f72b6d15de6c485ef08ea064453344d79b6a36b421f8d5509ae3494072894d0aee055c0ac8da3307236ba2bbc0b11b3a22c46cf80511b6a08c401f80490bda17c43b6877b0f26354c6c4963d0aee51da6a9c8b11b3e01542f985f1013a562c01c8d6f01fe53cc19b81b71b4d253626b863b816225322bbc51708da100a26bcd5509ae055c0ac8da30e2236ba26bc0550be217cc0248095007203fc6aa8dad1b6a02c46ce86ed0bda15dc0738da11162367c0ea863b052a0aec416958b1b1206346a981230f221ee4a7084d71b55354e6aa8d9d061609ec6d2482d9b4e36744588d9f01fe35546b7833704f653746d287af2b8518ee4588d9f00aa17c42f98049012a00e46aa8d9d0dda1bbc97f863b1ade046c13d81b71b4a0cac6d3830b03320cdc509463b8cda19d42f781bf02965c9a2bbcdb501623674118803f1b5a10fc31d92ab105e1db43c980550be217cc0248095007203fc6aa857731a2145c09387112b3115de6aa843f1b5e178c28f85768c771bb42f68053009e36ac6b784d7888655d4b6b852e816336d402a86750cca02c426b8da3046e20b46aa8c291ac600f40ab848f01d232346d798d1089a36b46d080e72b9636d421f80490bde15ec2c191f5011236ac11c805317ba18ea646c5670e3520b668484d79b6a02c41218c8d26460c746d2882d1b5e35546da86ed0a5e147c0cc84d6905b015402486750bda19942f8844d02de0ffcc6d848e8163015402486ed0bda17c422580ef2a2a0ffc0588243191a02240b797fa8163368c11b85ef1a8e36ac21a80530bda17c422583ff08da13c469280b1162a3554614813302ae36842b9c0e3016502c62f685f108960ffc23695150a2e13c469286ed0bde36bc297844102b6019c6c48191011e02c43be882d2cea15cc2ee85371b6247d46d5853f037e35ba696c0031a5a36da6a1c24b244934b60048d2d02da4b6c6a14d47897248f26a1cb151ac6012433a8665091e17cc2f88d5300aa025401c8d318dda1bbc0d2819f023534b600487150bda113c2f793810e3104a607c84fe818b4b2438b40038012000c062812900121e363c695bb2a291e3600486750bda19942f8878d1a5a059469883ff2b62123a698cd2d162a113c0408d189a5b1bb429786750cca17b42f8844d07fe52b4247478d83d603e43c64c2d86664462411c15128bd1e3637693490a5d1e1624a85c525f518ce69984a31a7104a62f78495247a01242f685f11b5612742518dad1b62112c278951507fe349428b846d0f361df43ca882d02522c546d784330c6635bc29f81550ae518ce05e8057021206d49b441298a2e19b43768d550a5e436c6b78553036a3624a3b85db02ae07046d187110ea103160018009018a04a46d586330bda17c422183ff08da55d42f7923d00b602f433686750dda36b426a88911b5e10f471a852f07aa178c3c28d888c6717b42f88dab0886351a094c0090bda17c4094844b09e20ffc236863328ce34ca319c44b0bde48f48fa951509e202f46a1819d0af6256a094c009104617b42f88e351859031600180bd001219b433a85ed0bde101c3198d65025203142698e3b14f229dc3178a7a818b17b42f8844b07fe11b4a3384f1009a02f469d84351a6234ac06f8235018a067422595150a2e13c4690878d1a3e349e0a8982a8f1b13c4690844b080e19b433a8b151a6e256c29f8a7103461362062c0df0896545428b84f10092348c0628d21288e1e243ca87a11ad103166918091046a037c21a80f9009a02f402b8cb502be4da407f81091a3e57040ab8d2d2416090c6948d27053a075406294e10f821e32698c4f10896545428b80bd0092358469180911a62017c06187890f2a1e846b48d2100ae4da443a81091a5a055c68f4d3189e234c414a98e11a520a9c69781a71a4602446908d73035e34e26b9c5870a821eaa6b0c4f1080e19b433a86ed033a068c690856509b234e42a08a709a63112ca8a851709e202f40248d23012203243c487950f4235a4690805726d203fc08481251a3d04a6203844f0252037406f8d3109e218c469541298bda17c422783ff08da101c094877d0f121e6c69884f10c6234ac0638295053a635c6944d31889e02f433686751a6104a62f685f1089e0ffc2368407009a02f4336867528ce04a4698c4d31a6a34c446295fb049208fc6b08df1053a37726b4d0db020a347caf18d72825313c43ca85f10bda596428b844f0bde19249c08223048a34b4693803f025235a468f8d73962a34da6b0c44f0cda19d433b84d31a6a231469889ff1ac257ea6b4c4332ced35962f685f11b5a112c6a3c4f107fe34942369466985b56ec1ff4633880e10c40018009185a351c3194d638dda17b42f8840307fe) (ReplayFast.packedGroup 6 0x17403080411b3e2f740ea801b0ebe204c3dd95ff017e082a102c01500060f942f685ef040a36b4106875d0412016402d8d4101be368413b87b31a1a2f744ea420d840a36b400a810b06ae350406f8da104ee08321abc003002a08146d6810b1aaa148c1f286ed0a6603fc06d946d08da002402f88ad037236ac6d8856521fe15042d18c8a841b000c6aa852307ca1bb429985ed04f61ecc6d28d0d03322a1a102c01500be0832004c01500be00241028dad041b03840738d411b4208240338277036e20b2102c0150012041c00183e50dda1bbc2f682050216355429985230aee329454681991b4a0a046868713065256645b242058bde1d74104807300b2016c4f28d4117ba037c3188da08013005400183e5001208141048d4101be368413b87b31a1a041c3d9820d053f071c25a8820840b00246c4801500060f9437686ef0236041c14f82050aee0d5c4c08d0c8aef000c6d786330a3a002c647853f1b55081606d810700060a04ad78da5040a064c6d7851d15190a7e3768015001200b4377811b01b6041c0138d8900060f942f685170a5a04b41028357053e0a04991923b1b4a16340c98a40853f036c00a80bb08da041402f806300060f9414f827b1b42037c6a088ad1b560f4c1f487fd1a1a1c4c11f858d29b90d5e2f692c6853f114406d80430cee193c6d287b32592064c6da98e3134d00266c48105002a036c00186ed0cee1bbc6d680e101ce35046d080951162082413b827b1b3e046c0838d9d1b4a0ddc2bb829f0a2e0fbc6da80091b4e0cdc1ab8b9a8aef36744588d9f01b61bbc18083251996091c3d7894d2b1e369a14fc4eb0b1a638c5a2420d8bda17bc2f98d07038a21dc5ee4209808617cc2f8829e802b08240718577134218cc00580151bda35d40718df30a7e000c1e980dd1a8a3684336820d00ce363408281ad035618ec3c28df4841b038c06e8d451b42000c1f286ed0a62356cc6c8a810312067c6c64015934215dc319800b0412037406d800307ca17b42f787b313d200545c48bbf1ade35046d78db51b3e2f746d583370a7e369c6638b85036e4c8c9998a96802b27a410480dd01b6005445892d51a8100564f489a10f6615dc319800b00be018c03080db00062e445df8daf1b3e2f746d583d30a7e1044b318811002a08325dfc7b30e2a091c336867705d6041c6af97490eb52e464d087b30aee18cc005820901ba17bc6b78d3f0bce06b46128bbe93d326843d985770e3518ce37686330ac126862bb820901c603740728dad1a9e37c44588ddd1c6e35f433686ed0cee1bbc0d58e17035a067c19b8e390abe1d5c1bc853d172e0e840bc4577841215dc0728dad01c655746f8457781b64d242bb495b80060f942fd92cf2b520ccc6b8457788a2082407180dd01b635046d08577097a13fa2bbc8ad0f6622c45ee8db51b5601546b7845101b6000c1f286ed0bda17bc6d885650a82331c4d08b85259209046148169259908261048d331a4a15dc44881ad1a3a038469a800b0c6711144ad4577841234cc6908d250dda17bc2f886330abe15dc223842513d2347406f955d1a5527a602d8d250cda19dc37785f30be206ac0cf8d3101a6035c69783790eae00e499681788c6734e433686750dde1b9c2f785f1001610ac9b88d3509aa4a8c043844703564a0469b8d2f1a5214f42f08337177915de692816501b60742104cd210dda101c2bb8d1f020208242dc85650a8216e400183d3080e3494336863b0c6627a468e47858eae1e140bc42099a72349410481ad1a39082669280db01c2037c69a8d2b03a21ecc0b582088aef348406d800307ca19d433285770a8214fc69c8d37172234740708d3508a21244280457780060f4c69085771a6a038468e80671a4604146338d39093618ea633c0e11a3a2e460d68d248aef349400183d31a42017c0318b911a3a037c69587b31a76319c69c81a31a4604140a087a3101a1044309857698cf1ecc69d8d1d080e19b433a86ed0bda17bc2dc84a30aca13646338c690c5e31aa5c8cd2500060f4c2038d210cda1bb40338d23020a18ec0d68d390aca27a63c2817903561d5a004c24900861bb42f785f1057600240e1965723fe05a42af494d80be0cdca6e463b80be018c31d48ad89722082417c70505e60d92410c5ef0be20b523d9c4530c6118ee31d81408f1b0f4c2064761ae5a04fa31dc7a3101a10322bbcb891a5115ce8e695c689e717b42f7864889e32a1c96c8ab689af015c5c84403887a13bc9698570826711d43cd40098cda19d497f81c3099d000e004878d000502c6082876081531bb42974003801234b40018d41016217b42f880a92cb21bb4386852e816317b42f880a9089e0ffcb2c8055009219d433285f3162a36bc0588dad091e10f40748095007203fc084812b025a35bc95688ad02aa088c125823f049236746d18d9f1b4200fc19980e729e502c62f885ed0152019c6c48b151b5e113c1ff846d0bde13c46a3870f0c6234943248dab1b4636840c8822300a610cc0ad857281530154054844b01de100c05897d71a1102c605880a9080636d422595150dda1bbc6aa852f026660e4acc8329134d100e278863a815336d40588d9d046200fc2f785f31b5a10fc26b8b151b5e02a46d095cb191a039c20187b32d1635bcab78d9f13d2332a201c0e710422c546d785e309e6))) (q (ReplayFast.packedGroup 6 0x48449482570d2e1ecc2bb828d121a0dec16c83a11139048649c812106fa0e2445c412192721ff438088bf120e1bec09089ed12ca1a0c31783a105e2195432d8845243d04863fe86a50e0222fc48386fb0bd201dc021804700f20d4c090862f128a095c34b89890519048645f87fd0e420114023804902423dc47cd8f890a320d04181887f125a0e8432d4121917e01240908943068222d24a1c52322b124e648388bf00ee01e41a987b3008a01244f689490c5e0d04b759158920f241c469891e920f1ff4021804711a6275c12b869f120e276c2bb869706f60a3416c95eb1285241e3fe8977294522fe03b807500f201ec45f89070d1e26bc4aa89730b2626fa483c8bf120d24d616c925c9267167c4da4907808e012448393cb13b5241e03b807500f201ec46989bf0b2a26ba469c049008e4f2a466c04f1a4d22fe49a8933117e24fc49c8593125e25542ca8948917f012402295d9117e1ff43828981119a227c39e869f138d233602480450a661bc428187fd0e0a17a439088cd139a1bd499b887d06f60bbcbc9891c919b26a44aa89710b42234a45fc7fd0e0a1c844a9889f12fe241c4aa88bf12de16b446648bf8b26165c45f4997830e07124bfc5e9008a012437a93370b2a0dec29985030de221f4bc982ef122d254e3fe8049008a57644c0897e926724cc49a899d132e254a4cec7b30f5a264caab8910932f1ff4021804704ae264434f868328aa264c2bb8697072e0dec146891113130b64af5497fb0e21ff249ac97f0ffa24d43828049008a576444691b513121a7c4c0873c93131ff4382888d236a268c4e385c3131126064c0899d0b7e265a4c4c3a50e8126062e185c9135124d602480452bb222348da87fd126a251434f932b127125fe44691b50ffa24cc3828991074a49924bbc88d236a5b244a14963809e4d4a4aac0750086012403d89768ffb1ff44dd80750086012403d895512f6258c4fa89778d2a122c3f6c7ed0921258e3fe859513a125563fe89bb0b2627424a6c5e925d91ff635c83b92c965d74ba48759264a1ff44e68907936e165c46f47fd80ea01ec27f8947120e26a44bf8257136a138c2dc87fd122e1eb449c8955073a421a3fec4e30d42010c02394a3112a1d9442893510d9e25bc16c87fc928f1a0434486852e96275a483c07500f613fc02180490b3e122c9894901a05e0c2c83248b1808a012443b9880915b0e04c0448a98de214c243bc6f10a6520b681b90a70bf6424a408c75900351ff634c828c8fdb118427f47b3872a15da3d6c391265d1d7e04680dd0f5a60ea31dc4250ac918c695587ec8aef095c34b95be86af016402a867d0ce20b5a035c3d300d6586c409851728f6103200cc5fb00320faa14fc0ef06ad027e3188e71013e01447e48b9d0d321a4c3c28ff7053e11143af8ff30aee25da14fc09f0d261a640268ee1173a601c7f6863b1fe603bc14f463b973a01447e4809f0d261e147fb86990c6239c42bb847312ed18c631d809f009a3b840288fc9173a4bfc25c8ff30d320a143498fc30f0a3fdc2bb863113b11e1611f84490c3e19223afc44508863fcc2398fec8c773eec0268ee101d601447e482c51fce0adc7e983c125aa3f6a318c5fb1fda16d62219806858303bc2c6409f809a3b8404f80cb009a3b8404f80e901da01fc0288fc9055b0864a4181dd0519027e0268ee100a23f245ce8d831b020b0404f84c303ba0ab410c45778aee1b1c7e942ad973a01447e485b50c3e3fdc6c1804d1dc20b0404f84211b02130c12784b91fe608ec7e986c7120226944a3870b055a27ccaf981ab1f750ab60268051075e1ab415692430e8916d65ce80511f920b046c1804d1dc2027c6c0981f0985027e06c8031005e027c05092232e561092160c04d1dc201447e48b9d1b06360416082b7058a0b24b4284c31fa63f9c33f95df1fee16d45ce83dd08ae012c45489890c6218ec8d982170f9e251c01c89f30756258c3aec18305fa5b1a31dc04d00a2014c20c974f13c227cc35396188c6322a41ee804b26ba108c10a82170f9e0224a1e841f128e27cc0b683ab0392060c4b145b5809a3b845ce86c71fe61636222946e8aef01447e4804d1dc213c615b823b2e890d5e222829f897213ea102d241280208620f3c7270e560e6205fc5270de5017e2ca8a4c801300248d0849d23350026251849f2331001600480051ade036caca81d0801300146b780db269200146b780db1a31001600280db2692036c00481e7000901760138130803761cc88a948a802b0dc40c34009800a036c96a4005802a000c1f286750cca00146d680e11a821224b194005840a362408280090e5a005406d86ed0dde006c013811b00ba368406f8d41053e02fc2298d4305ba005400482051b12041400d86ed0dde046c06d802d0e5a01746d080df1a820a7c6ce80bf120e367c0ea8003115a36ac1e980bb08da017c0318da30b1a2cfca6e87c10f5e1ff43d28ccb07d200141808517286636ba05fc00307ca343405f429f915a1cb41408da503260a7c25e92ff2c9e070c09685b4853f36ac3768db10aca15047e640bf8bda02fc2d7820d8b46334a05fc5ed15421654555405d9b12000c1f286770dde17b413b87b304f634346d28377032613c409696008037362400a82091a82037c0488da104ee1ecc6ce8b89053e000c6d583d31b6a) (q (ReplayFast.packedGroup 6 0x24142508045008e012403c807b21ae3e64184915500ee0a6438792bf11a6192214cc90502420124484802100f2468c45781210042008c024807900f6086c21288fd21f2184c8cc407780921d2c8d2400982420a5c47f84df00ea01ec484846d09f6128403b8045008e012403c800921ae3e64184835322a90026482800902420a5c47f84df0d42007c481868d00ea01ec484846d09f6128401080790086225442886c90c5a22ba021c68d0df21cbc23b84a6803b048402380490c5a17ecb97400982420a5c47f84df00ea01ec484846d09f6007406c80430046012421280090d5e0a6425184771d910a66090829711fe137c03a807b121211b427d801d01b20a62357c04308ee3b1a14bc297003e24cc4f6429780ea01ec484846d09f6241400e812101b20084023807909be0a5c3578dc71b923c0443390d12bde42e4175829d2181219e34382a1054a4a9c433886e8d5f1abc0908075008a01e417582df1ef51abe250812100ea01e418486af05d60b7c88446af8d5e007c090807500f20bac16f88d32276276c38785fb22711abe0908075009201e417582df22550a5e26f868700ea01ec484846d09f61284022804700921c7c37c82970e5e129c23b90d706163e62253c0450086011c732830b1d3d0a6602180491e5a11dc72a429789be1a1c357845900ea01ec484846d09f6241400e812101b2008403c8895111a206c42886cf0d9218b414c84a71a9a101c4339753052e086c783429989be1a1c090802100f20a6414e88670432376a484c909120b17e44f8801f13ea048448284a129462254428950d0d0a5d344e8862d0bf227c400f8121120a0b7c03a807905d6011c02484e70eb625ecc3b860b13b924264868909003e048448782df1205243e2ec890d0d6e1284342875707364a5c488490d921e007c4f6812111fe128446989d70d12501c48649098942007c090807700ea01e41758909120627b41a9894906820e8c88383b72d4a2592484c4a107162424a5188992392243c1e549118d6e04842ec929111d2501c496490f87365d6a484c4a1024223fc4849645121b553c4b0490989420d044a248e7861240b2250c12111ce17e449584a1121201e401082190d6e249c16f801f1252553c486838130ce1a3c48f96e112451286493812111ce0b7c03a807905d61a8c00f89290d0a1c7c2fc892b008a0074011804900f60364487891d09fe138cba68f0f227637bc43885a71222576448984230b8244c489b84a10e9621a4152912091f30e64b84401f824201d403c82eb003e5c22471c39d2f99007e1cb801e915f0864b87468f84a20aa200fc01f115e1d64347807900f60edc95f959c803f22bc3ac807900ee0d4c38c93450042007c17f868f00f6611c32488af0eb21c9c0908021004601ec2f786b1275e4e549138422915f17e403b8075008a010c02388e303a222bc7a981971d0523667ab88b5832e3a1a457c5f9115e236449548af8bf201dc03a81d102422414022804700f227c417582df24f23d5c4b383092d491cfe103924e801300247968f2f09363caa2fcc12100ea01e417585f90d5a0e9c48b82df115e0944b84837b0e7e0f2a457c8b511b217e448b82df024201d403c82eb116a1ab4023970924f20dec47c85f9122e0b7c1d3812100ea01e4175890d115e01dc03a80450086074499f83692db5245e090807500f20bac45a8047122e49e44b049178bf21ab448b89272be24aec45389b50e86271a48bc8d91169237e34183a70d5a4abc9349288916b237c0908075008e01e445a82eb122e430a45ac8b513da0b7c2fc48df916a27b42fc82df122e22d44f685f9024201d40228047009201e417583a71efe237c494830b06120f1c46987f713b6214434198770f65237e021812100ea01e41758eb1008a3dfc2fc88b513da62dc39d8047077647441b488df1273062480d4681808e0124ba5860d0d025b0a497c4752255245e39d875a920f0bc4a2b48f9abd624b247ac17d11e92366090807500f20e5c17597088bf3048403b807500f201ec2fc88f90b2e23d2305c0470092182a45fc6990086011c02497549173048403a8043008e01e434c825b05d60a3244dc3ad113522d645a859f0b5626a245ad315009201d4021807b091613fc44ec4612d75226e128889a8ffb081cc4f45b185de25322bbc14d03990c0e45188512a91048645f87fd009204849e687ad0aee16c44a489ed13b6259438296c90bd21bec17983028b6304843d688bf0ffa1bdc4a385b112c25ad44a245b182421ff43d68257117e145c2d8888d236a5b2486245b18dee010c02398890b620dec1c0956512a115de09083970aed211602794da8a334b2c94e4121920e048434488bf0df61ff402180470092095c44e8519108a0e2c34c848b0e5e0a3426d889505b2214445a869f0d9d22d645f859b1369227609085b1117d21163fe851912ea528c44691b52d9224ba3d9c69f0d95146645f859b122d048645f807700ea01e403d81210bfe16a448e4121920e04844f68949117e1bec2f487fd0e0a0e9417792650607227cb6689b6824322fc022804902421a5c399870d0e1e3e0c1a088b50b5224fa090c72702421ad42f788bf0a2e01dc00f802100f201ec31183530e3616142a686f30f660bfa090c9070bea22fc03c807b0c92048446c85a9138104863fe8043008e) (ReplayFast.packedGroup 6 0x404ae44c8d81ea09c41f6c09907d9322e06e95bc89af277c621846d11a616dc26b48eb82aa23aa48bc3a5236e61c21c2c385122d31a604c964c95db58fc2398aec98cf17b43794c25823a14ba3b0c6930c11003e11394b70f12030400780110ec12efe0b4852b28e12e761bf924497230724a2681c6970b0eb4a13433b8e0a15ec9a6850b31660cfc316833b027647ca478cb65104e207420588f096cb16fc45287410b7e2294c35870527812cfe2a885da962b190499e49f5873e27d2585c25107021a8c16f868527ce1f9c44a9815150f1b6cc4449f5870249fa4f9d31b2be127c61e59319110527b68fa84d293d3090c1a943c5873e0f124f2c88924ea49c22a4d7f12cf904d691a8134866b0cd42a449e38d26096c1c896f903fe4d8cb77417f820a05fa4f0c3332859277610f8221010e00dc21248198e0e102c35385c708ba142440c84a489af277c4a78cd88013002426b49db80124b32151c0090545276600498ec83d300240f449d780125fea4eac009304d274600497c0883f002420f49cd801232d24e3c0092c9127060049650937f002496449bb801256324dbc00923cd26d600495a0935f0024a8b49a980124eea4d3c009277126960049518934700248ec49a1801250f24cec00926d5264e004936c932300249b7498f80124da24c5c00925c921d6004887493130024961498780124a2a4c1c00924f52606004929292ff0024939497b8012482a01cc009007102260048088925f25ec23b892e92f73ab42388eaa92f31bb4bfb800292ef1ca43794975843e4f6411f871c90fb17a437e82ef10f91f363e6988884371ae4358821a92e7002422892bc92e3054c09f44ef893e177c27791bb2c71008e21e802292df1c8c9d64019846200624b5c1692955259e17a93f88ed71c7c3b543658e060d924b2c03f2b3507be02881ee92871a0c4a148af962a22ba340c5d50d01128637484a087d3137c1f449618e564f1a279c45309e5257e3449454929f165c4a749558ce25bea1c7c6f9071d254e2f7989892a30894a3548d188c22342091c151024523e608188f88f1b10bc3c6407588d201d2264c2250991252628897d2928f1a7c585409f809e027a0f7c1d503dd251633897d892871a74957493faa2a4832186c2f1061924ce3919734925b0e8c99c492b874a5af2494c0412c35249e02c8d5c92470e749ee491f8012115412492e482470404091491d82a204042a080131b31008e2f08022922f1d948e182f12a26194c1ae4913872a58c2488c00907f6143c949927b016e1242487c7032d3d243633b837892131d6c85948ff8a1623fa482c50b0af614ba481c6630cd2134a47fc05b00ae15ec2b048fda5c61c349c248fb8bc64292266c26f0506131626684c50cfd23e60c595c891eb1244247844b01de13fa478c6ab0b8a142422e85430bc61292477c18f239523b6004963a91d3161c0c8847514c1234e4ef8a9e817f05a405f94aa80271e2c40680c30026103245fc1012bc522e6116829b099122c601d80dd0ec522be2958169089a161438992352c2e534c2888798915702ec13f809890cf142c98b48598c2a1eb642c84a48d5f035c35d83b3270d1a0600486bb084218acc0e988f042e4a2c9b5814b0ac9182e22894728bf310dc21f919c894f00f401d8e58894305a429394aa88b31a84428881b09be4e9a1f4c4590d42129214cc0090dd64b0c9524297806200d40c34263a11e0f04839412181de524a06ac43907d1031634c825d016e0a3203dc2f9065501e60aa814080eb098c06a80a68093139c26f8bf4808f002404492c904921c5a022c00901f6479c0624043a0d63bbc24e90688047056429e8575260e2202010c3312b8d007e33186730521002600481210092008c00f93cd11f5007e0108121004623b447482f30086007c1c086890dea4e6c47a88aa80870084090802311da0e744744023803e0024024804300460b7c4a293cd2d6e275a011c39f003e0e041288009128e008c99b872f0db61bdcc0a87e723ba21443f883c7067e22c44c8898f0d461a02021c12100ea01e41758021003e00240248961125a4f34b8482df0746257c1bd986480470024446889923ba47241ae83c705da0cfcc4040218f5a002200fc009003e01249e689ed003e048448182df024201d403c82eb003e17e44fa89db0d060484010807900f6010c32486b1272a18b400f89490242240c2fc89f500465b8c43891c3008a1c3cc234045803e04844818009008a011c196931f3101008e00f8075008a008c024807b1316108caec899309fe2734271912b1ef644ec290870d2269010e00f894900f204840108219120617e44fa970f13c618bc10390e28013007c090802100f2241400480430c5a0a5c4f689790c16276c31788af13c50a5e0048297121225ac4ba812111de1a1425094a3112a2144ba684e312e1010e0048043052e25d2021c0430012128400f807712f20a5e090807500f20bac00f88b911f101dec2e94a280870484004801f11de22e41cc88be803b3c4c89382a721c500264848121001223c44c386a3003e262c34684a129460b7c44a88510d9e139c4c1400982420a5c47f84df0d42007c481868d08b201d403d890908da13ec48284a10042011c03c80090b7201dc02188951036214425286c9080e18b400e9753043623f430990b880ef)))) (q (q (ReplayFast.packedGroup 6 0x4184115920a95db10dc57650df82ae05447d84e9b9dfe3a6c04691cc82473d7c749812321be3eda6d4c0551b5149e606d921f00aa022293ac059011144ae89c843b225549ce37a9828a4e35d6c3ad44ed86660d32274c43f046e2332272c4ed09d21394617526b9d0e039482d5243930e4782912ceed01ba3a1a90fd21f01ca0384726521f9d26037477b521ba2120cc4890520da92a1242905d05b20c23ebc21f88cc96fb013401e8e6d1f7a3ec45be81571b0547fe099843f009e054c11b9300a3e757dc0f498ab09fd048e01e8eef1dee3b7477e8157009e048c11b843f279d479e02a80e901113b567a28f7b1daa17447be51d9a892511478746d39efe3f547588f71011a3c52368c3312859192e369864b0da1473674d8f671ee23efa227c44f07ae16d431f8424a397027407e47ed8fda14028ddc6670cf2123a78bd3370dea4c32759cf851d663c5c86f8fd8a33b467484151a58d6a5cca8cec3c320e5466e06583b9040935d657b8d7515f5457e06f8ef6a2b3120cb04515580b6110c044513581fa022276fc04d1dbd449e46a8534a22b037c0718e4ca21b04040a1510b83c6260287fc435119943e69ce842321d70f7c29950e3ae92036286fc08d1ee1436639494fc9da70a6c1508ed2a1af03d428050d18e36160c2bd814ca1970f5c01c50c79eca23347de50c58b2a16bc5544fdb8b8616ec5544d839fb61df26bfcd831afd377e027803d119a1d8c28b879d1bbe161285cc8812856436a822c2b5077540ce0b69470a05f05b407581d0a05b1ca4393875aa0570c6405f5027893a0194a7b878c86370c6c379501180a601448224fed9fda404411a822721d540467f690d9045644327f6c229046e08cc8714feb860e0c2c8634fdb846e5cf2209c53f2bc653442094fcd856e3f2611d82189f870dcc0d1826784ce00e27cdd10b22b61b1c8af4f998316063c72c47e18fc23d6a007c29d001d3a4606d807d01023a147268e971d22129c7438e591cda3a3c028842f0946089c0a8806a9dc7023c0468ee29f1b478c9a44f8985420cdc0074ee798f62fd458288e3175939467288ed503123b9a48ec431093624727c1cea51eea06248084f71b09a02aa7a6d0172242437c0c482a70ebd3cfe759875f1e2d3cc67f78fd91e7e3fac7378fa702ae11dcaf34f2d8a4611dc0cb8a5c9c43128c7104ec59e5a11d42388ec49e5f1d6439986631e553cb68d284771d953cae3a781af0ea13c4e78a849d22653c1ec58849f09363cc2154ce3d055228fa6aed13b1d963cd48c798ad1ab90aa66b88be914f609445348a6705be0aa249cc9391d613c0618e93449dc3506c2c24ec794d23aae2c98aa49d433d5479e83331eb13a7ea4196129d0716fc5484e7d8eb25a72738c72504a21a8c9db974c9cab0bd45278a4d05ea395452b85932a622912733c3f10071395617a8a4f05ea017a724c7592c953906439981a947f28c451c8a3f146a28dc51e84e3103138f65028e3b940e164c4fe4e3788961402718c703146938be0cd8e9a9c5b06347b34d1585c63452715c5bf30e21c1443e889e92c30a8c4b04e299306499a476c16b01f223b2713c5ed0d2619fa14cc6ef053138962d1859f14c9388e35a93fe93b701544ed4e2181ba247270bc1e10de5385602d96e123ea142c2bd8c6703c2268a706c44b28e523ae082843d11d5382e378852c9c1305640ad8f5889a719d433684d29c0303d427cc44b09f137fe22984fe9be703bc02a816f11d91e0e21783d3093a57f420788130f0513ee07d845309f518760eb861d00b2113c30297e51306587a6f8c16d0b0937be38f93e2921f0bc41be86f9121d37b641e971a93e30e7c1be89f0847f520c11f8ca48cbb197436389e49bd71c2c5214ddd8d7660f26edc17d06c9363635d8d8c9b2300bc6c84dd783be08726ead09308ee3a4a6e5d18d21a217ec8c14dc99526172454f4dc79632172458f4dc3838a072406b85da93ab5afc4ea4daf8b4233526d4c0ed0111361608c8d849b3b399c75a83091d4136666cc8e67031a39f26ccc191032e3d326cac4610d66134a6c9d55f039e072407580889b2300b417f4d8f80b208fc0444d8d81ae4dea6c5c1190de636169d48186960f1a8c350869d160d360e6c185bf0b862d9a6c1cb6f0b922da26bfcb8316f216ec5b64d7d89fa5faa6bdc5c90b9629c26bcce8d20ea06547ae4d75965e137c5824a7b89ce137453d4d71955e298c26f8a7497df138c50c4be980922fbc60d404980922fb42718be89ad3406c81386c72055359606b95809ac72eb41d58c809ac33584bb88c1e9ac35df41d683ab15c13576150875e98df1c1419c4c2b98de30aa4d9d06720660c247ae493d806a00dc17f4087810e020c2c248f791ee24f447189b2985730ac97b8cda9ab710d4a204d53871257aa6a7c62d0e353536865914506123e326a3d7852d913456428881b09c6606c17084a9094a10d468a4d4585e20df41ae4d3f8de614b41f280029a77576cc454d3980fa0d4a1b9c2fd03060dca69bc6a92f0d34c65598ac309ce29b2697c219047a08fc38b4d2da5060862695c6ff05e26242694d2bf318a1c5a693d3cd19ed033e06782e92fd1348e178894c9a43170c2df8cb89a3f170c2e48cd89a3b0e8493191c52839342612c95c4998f113c1ed8400996b091c1218288994b0c9417b8218991f) (q (ReplayFast.packedGroup 6 0x904bf28da924f247b47e288cd08ca122c2319495290e2704798c8cf16b7235c2ca88e0919b436c97a961f14b623a47988e63206a3acc11b88cc80a75c2c196914514b6014c5ad8a170b3e287a999c9790b064362996d55d0eb2160c386872904ea09f4135827b25ca4a94996852b205619d433684910eae47b45ee502ba0561a2a996c979264a1d2413e955d0b064364996532f82320da4bdd532d92f21ca41dc83b726e65d640e353258eae1ae44bc955d0b061ca4a7e9822a2ef17b4295930d0c1d4096812819322ed4c860988ca7005a4c7e06c975ea62f5c3c98ac423006e08627fdc26d04fe19fa627ca5b1f8e28fa618cc3118f230c426f8c4e8ba3174496686c71ff54c4e3328677051d4c360b49235290a02fa983c0970216061a74cce9903364202804d5d7017523a680490b11d3223a48535305a10206647b253018cd24f7a72dd6292522061a566c6632f5513a64c08acc82474bec72d84e920f63acc1838122a5f74bec0cc819b1cb14bf64568a52a5f73a2c0cb8f5aa5eb1ca49b292912f754bb68ec818d20114b969cc916ea5bf1ca4bac4a5b9ae229ec2718a5aa5bb3a643af8efca57b3d9474c8189201138967128f5ea54b111c214526b84de4f427f7d0a11fde416a90dd4950915389680181891d2536b60b190d88ba340248538efd0ba242c26a0c1690d15341e3a487292ebe0ee49ba80d899bb451414b83fe97bb2f746868d071c4a33723c1c00317ba35046d68dab0f063492905c0972c1d472e139848722bd45be394970f2ea64a9491151458d32123a882c25d21e327041cc40a1891611ac05080fd2c4939fe3638e7ea1931b1cb6d50bd8e522e343a4836906525e5cb30960e916b428445a92149eef0e64bcb81fb2da2583c8e580889db358d40e648b59fda4764aa58ed90d8e22d276cd1d921e2322e0cb8e98990b417c1e0908a95a31a7c6424acdad4600e2564d0bd220a0c247bb4ac785be2b545648ac7159a2b4432648cd8ee223343be8e651e96322c76c4ad3a1922d6c34294a115972b4c5678acb10322b32864c897294243343428f04912f43247c288970ece45148a3cb1f0b3e2bea8a2cfa90bc9439e5eb84e317613f5e90d8fd0968f2d1c2718b4a92833f5c8a2833721cd24c64a084e31261173e14285cea0273dec88c8fd09fbb1604abc876103ee07f4a4a962905fd3e3e33497309dab405c78780911da93c3688d90130ba23c3276aced5202e44c47e89109226e055c6b94f1da332451a75ccf8f22de45dc7ee91751e3a3ae421a8e20a39b11ac2868532a3330b7c6ba514d8a4a45ac1ff514796a22fa44f88d749e9b3c3c7a68eaca19b0b7c4f850c1807226041f15035887610d48cc4ebf8ebe3afa7b7c041007e40d2480c9011ea63d641828f5a80a73dbc0298f8f0612433284dc1632c692dae5b58f5e91cf3d5c4739050a0d7429477b84a321353dbe0298307060a3dba5a6cb4d070262a281bcf7b22120c248604b6ba0d60c2481b4b5b96b62e2c5bb881916d543265848b1d167620645934f858df26222782ca53180e2fe440c8c1280a743247c2830b228d01460298051009a3c12731c03d008200ec731512bacaa521c95e50f1a1424732874c23d1bad437e835822f206d3b7e0298edea1b7437c79e81531eb13fbe7f790912136424c749906b1f6e0f4c23b823302a64e327f7c053009e3fba5a8d79909c62d42274c4e921b5428693580e701c63a4a7f1d21f1cb613a4853906b046e4a2a72dd0db1ebd38de01e803f0076396a272cfe3245a42842728e36a11b423436390869fc748b48ec905b24163a1a2fcc4310bf1240e303860d2256240a7eccf5f2126400c84d90df2bcd3f1e7e3914d1fc60ccc8784fc7a1d23f641978fc6a1d30cc419b90e8a08f0cc419b903e83df424c77b8fb720d6400c83d90a7206e426c8238091020a0c142fd83d303dd4b662ec92fea5a745ac21252d18cd661e208dc11b12fd45ae2f89320a03f44b490a4f1ba03e3c6c2e8916aa1c703a404a90e2a59f03a404a80d907725a627decfaf0d8e3ef281ed0511f5e40f46168f56a42b48548ec52ad83be00e27fdcffb1dda174482f5215a42a48b4956928aa59b416c83583c320f54b2e35b84d52593134423384269f8b013c7e252c79bd2134423552c38f9e4abe35c937aa3b34abc7af4fad865e3eb2896d12d23b1473685091cca2bf0f940018281050e09cc304961f0cfd43fe39483670de54286850909b1f6e3d7c87f90a6a1431b1c850512d81ce457a895d655006e075c6f450c7a25a44aa71bc0db01c638dc74950a1a18e10c4850520b89b6039490552bd8be61bca958d57b1fd944b621b843f22594abe7ab86c71ec94ab626d90c70d8e482a953d0510d8e41c2952c3dd08452a2601f85fb08762a22949c4351bbd22c645892eb28b54a2e90a88cd1f6d40ee2da83d72851383607d87291c1a13fc23d903a9f8b014c0288fc4a4f7013c93d51ff80b208ec0444fab86123eaa480c901060e0c2481850dba1b6129c7688f3d1cb23d648ff8f64a1b7038476844e989b6487c5be90db0f2e1dfc94584e91d1204cc777528b9dfa04cc74c4b7d89b6487c5be8edca50314fc411527f8eb613dc35b8e3700fe112c93885d92bde5854a82496d89ce138c4b6527b809a3b7261acd7517d2139c2718c3130ce30d28e6cf57207a) (ReplayFast.packedGroup 6 0x160c4bc80a721b2028415487490e520a140f98327065a21dc138848683e702e434c80b721c61d244bc8729092e09c4014867f090e0224231853303e6143c01c44978d321d244bc8729293e122493394950e523614baf42858e1a1c44029858121f2160c4bc80a721b2028415490e30e921ca404c832d092d02664bc828504e219fc04c961f2399125e24b85330e520edc8a64497876e482cbaf42a98a2e4c0497d90a1228a296c8ec922d09ca4a2a050c979014e1d241cd870d0b0243e4ba980530eb21c44394856706f602849a4966900fe01b407881a107720edc10f8b0707324d6cb5c82a904de0a0cbcb867f0a1e115c4c18c590c6e125c51f463798b230c40248d750bd2094443487f32f69125e07886371b310aa67c78329228a0bb462c8497055228fea508e3c892f4d6c5838d99147e30c40248d75302a09443f392bb2f3e226424b933718da31d42dd8c7e947f316431bd4a1126115de89c86370aed24c67d48b0516322cb440c8b1e8143160c4bc80a721b21d24386858121f2014c3ac87110a2e1ca4050828704e6438c8e592b9013219fc43b8533217a1434235846d203e5b6c97686c71fb10286053874912f2014c3ac85830e2216043868729126209bc141867f147e5e5c0fd81f50a1a143c29280a109fe13dc0368982947f25e486c90db21f2145c3948b8d247600a47f687c5147e52ec27f89db09ee11b406d8e631f8a3a4490c8ee3216a1db251fce63091622d2498c58312f2029c86c87490b0243e402987110e1a145c7c7893107220ca417c82f710ee28fc27f950500da03147334a3f9f1e451466e82691c4a1392498ce371f1e160c4bc90d90e92160487c87590e221c3428b8399171a43fc933852509ee22d67f7826994b65b6c36392bc814f014c3ab80a7159a52b43ab8053014e2b3487189790b0643640e640a78eae1ae4386858121f25d4c4bc80530eb2160c38887290ace029c1408269269259a403f80eb297a24c4bcb831703ea143c292821b029a313c4b68fc7116a265e16f8f8715ca2b8c31791da92630decba989790e52159c91d948704025254b468c4f126225b66188d7505be0074497862f188e165c62849318cd60b7c45ad0c70aed19ae44b8aca8aef44dc7bd8f0f1d5a44c47108fd084d3029c14087570ce2198c386858121f25d4c4bc80530eb2160c38885170e52159c13483912f2e07ec0fa850f0a4a086c731849109ee05347bb8c4f2db64af43638fee84d319c433189790e5209a4a5d84f7290e4832134c39924761ae487c89790e5209a4379948705fa01fc0a6977a84d3145c2878525029a22d2053c7570ce6198c029828d295a1d5c331867300a60a3487185830e22029c19482f90aed029e3ab86630ce6014c14689790eb2160c3948399014e1bcca4882fd029a0722053c7570cc619cc029828d21c6160c287857680a71d642c185810e1a1ca4aae9585014e014c498866b04f20904986827704d24b946d485f3112237643c1466b8e1a1d64aae80a70e961d1c02989310b06160433580f304da09fc493808905ce4bfc3a3874b0e2225b437783d5064a4c824b6c7290d1648d404c90d92dee265a335c70d0eb255740538053126207bc053870d0e221d64aae874b0e8e014c498970b0a561604ac285830e521a2c05f923521b25bdc17b89c32e1e25b433595d525be07124e1c23b23fe0ba4652496d8e8e1d2c493848b2aba159c95290c112da313c51f975f01a2270a51fc48b03720b5c4e1ce5b186201246ba839f06fe458a4b6c23b1bad24c629585812b0a160c394827504fa09ac13d902b25ca22445c4848b17b921b60da81bf131d1afe90483ee80a7029c3a3874b0b025614aae87590b061c4438687290ace25e435f805304825f9413b8269124e21b4a4a961f07b2521c466c465138121b643b853309160c9c286846b005e0802029d0f92ea61d1c3a595850e52014c4bc80f304da09fc04c91ff124e19fcae7847f10ee442c2994053a5f6014a35fc9790b02561413a827d04d609ec33f89270d7e1f16a4a961f07b2262423290f08d7f21dc299848b06521434b2e83efaece0e62053d55d0b061604386932d07de149c29580a72b0a1ca4120930d04ee36a445985f108461e0a053d62d119a1d24ac2955d0eb21c4438680a701e609fc35f86ef0cea0c945b090088d7f1d24394868b246a02649e181871a0d029e05381ef8cca19dc14840a7ae165614245839b2c5a0b6439485670d1602fc91a93c305ee0bb491b970f254a0f8c498866b10da07bc52d8c3100923a6431786bf0f8a270405380bd057635d412894370f8e470c1bf835c8f8b25b44e141ef85ee48dcb879585091631641cd82d91cb639540f780bd05762c1c71e87c50d9d21b617b92372e1e4d6c176848b18b20e6c16c817307722c1c4368a5b1aea30c40248e9904a217a431791fd0fce1f2c3309437093230cc63d486d960e122c62c86cf10e2470c72d8a3f1c7a21b472a4e5ba0f6066c74949318cfe5eecaea81c6919b55743ab86b930450fbe388955d0b0625e499290d90e92160487c932d2b0a1d6438685170e521cec46690e301e609dc136827f013247fc196867f017611fc43b853303c62604038924d1cb60ed44ae81ef126222b478d8fc11e624c141f79040919b160487c975312f256142c185170e52159c97d805304f2))) (q (ReplayFast.packedGroup 6 0x4becc55975300aa276c4e08239207a048cb0092fd0c5e0f0c83841239eb63ecc8328c2d2081029e35b87290732270402a805b014d02d62c187110b021c344bc805300121adc39480b50246084430582830b6a21dc19393712c2608ec91d8da92e190a0ec2b84d12e1609046d442118e520a2498081170b6a21dc19393712476584a08bc6b7022d048e35b87570b06160438687290d2655e43b096af03fa0fd4091860b2fca36a423492c7056a34b2091c69326020a3c12e86b724b21c343b081fd2af24fb43ab87590b061ca4af7927f1fba3854b5f40b58012014c05a4117aa0a615a05ac58312f21adc3ab90d90eb21c442c0870d003a1ca4bae954f07324fb408b80a7016a0154305827530ae271c19441178b6a21dc9b88e9f065102d635b8729014e015406680892bee07ec7c79856814f13640e38669265d02866d281931b110266986829080a7176400440519122134a00ec5d90e1a557435b85810eae4d24b34975d035603c496584d52c26520c7c740098e52159c38687110eb200242f695790ec21a4c98593ed0a564e741fa81f709ee5d4c02880530e961d1c0509349034606a403680eb01e25004b678c4f01322d4400e8fc31e390076a008d75160e0dec137867f08ae0b7c7c18e51003a0d0436190e70e3e528c44a889923920f2c15282a71b9a198204cc4f72802068c04c80a71f860b7c05a866a814f0dec05340a180a61d1c02880090bda1ca43869579292a0fd429593ed26161d642c080a114b6045c97d85d12cba518a08bd15f07320dac13440a180a61d2c028870d00124c2c27b87112a95014e028870d001255e49ce97530ec207f42f68729292a14949f6930b0eb2160c2c0856700a64d24078974901422b343ab929107363c7456980b5915a3c141c6838b142902863ac839921b243fc1b58d9280a7014438680092af24c2c3b081fd03ee17b439494950a4a14ac9f685830b02014c8719577011202d4274811729f65d7a029c70d261613dc388805325f6296c96640538e1a4c2c27b85ed0eb21c441cc90ff09c901463868009261655e4295955d0ec209dc13a84f703fa16042c192791b5217b4388851721b2048a004c7590b061c442c0870d0e52014c050874b0e8e00249a481a32cd206a403f806d01d603c402881f32056365c096898e80a35004394856712f243e4ba9821f00a2525410882892602521c8a293d3189e0a0c0248d7505530b7c1cf837f222108464bc821f0ace1f148a2821107220a0c61a84d685073f1c04c82df1f0e2b6c2d58ae08423087c627821116a230c46ba82df1f0600741a0862f21ce2e942d58bd284230dec10f8099014f0b7c3354051a802159c43b85330916140c6278051134e0c9c78e8fc70132409456382df1f0e2d3444b405180a2122c627940104de0de41cc896d1f8e265c04ccf4d1ef501460538288801302843a3874b00a61d642c187110b021c34394800900a214ac154405189ee1a642c194bb13b650042c084ff00da1ca44bc828500a211eca4a83f124ce441433f4051a1f213dc34c84ff01b601b4a3a85330922143c7c7898303ea075c1cc92b12d1a014428b80992a8a0b7c81e4099a1b6398c99f92190ee21e2446c83c105be3a246e78eee8013014c2c185810e520a0c04c852b03e6084433286770cea122414595772c660f54baf8ca7001207ec05a962484231ca40f9852b0b061a2c05f9235261a0bd486c949f2bae58ccb8c975e81330a0c050874b00a61c442c0857704224ccc31b89790e8e1ca404c87470e52527c43480b70d3202e4933915d25be4c7a434c32d12022d4231bc71100a602843a5954a813309c4243809884231c4402980a10e960a0c2bb85810e8e160c43b85330a1a143c0a693c524165f3cbaf92d923ce025496782110071174686493048aef4bec980914507df296caa5428381421d2c02987590b061ca4141852b2056199437786770cea1afc244812d06460a341048dbf029a5d7a141c0a10e8e1d2c02987590b061c442c0870d0a2e1ca44bc90f9050609cc14091cb1eda21dc194839929fa0de486d81b923b248b4896927b2432485495587a32a964a9c7de8021210a312a141c58112f202843a3874b00a61d64388870d0e520fbc29294950aee09bc14197970cfe00a43e245779f1e45141ff8031006a3e3c8a285770722061c24b4577873213961b5849784d2552a1f7c70d0b0243e4050874b00a6160c38885170a66398c245850f029a0fbc0dc88b487df436c73190a123b248b493d8fe324323fbc5be92ab267e4a9c3d18020814f0ca41f740a180a6160c2c08729014214ac15480a7269203c40f9902b0cca19dc6cb832305190aa627b94750d3207cc24886752055029e0298711014e56b439480530142029c0f990e30b0614ac38885810e1a1a2c05f9235261a0bd417b949f2bae1cecabb82a908460a5c2e842a98e76430404b85d083e70a24989930c814f160c05080530e1a1ca4ae5902a8143014c3ac85830e22160438685170e521cec2b3897921f25d4c05390d901420a140f9934901b603ac07881a107720edc98091450552296c6ba804905be0dfc78642a99d720aa475983c31da90aa675c8d9912620b7c1c6837f0aee308a142d4bb09fe13dca3a806d0d320a24980828f09220764a4a83f104020be44d741f38e1a1c44029858121f2) (q (ReplayFast.packedGroup 6 0x5bb42c185811b1e1c4c00492e704e2471c196962f048a124a138c5810e2613fc00492cd210622b45a3838904e107ce27f871729962f72057c0092f9e1d440238089015e0914b3540af89fe2f72008c5810bb201ec27f8583186a1ca4008852b147e40aa008c5810bb201ec27f8e9f0012592c2c18c3525ce16e439480af0e9a07040e183b7073207cc3898d8f09d25bb400844e9850209cc19486ef090e21da008d6b90e26471c18091c10b02145c23680090e5242845be86ef05f20044952864900e2277a0f9d2e707320dec2c185810e2e0cfc4bd834f2e1e0224175895d11ee35a40be8b5a815f592c2c185810e525f3c3a88047011219b40578245018a03645c440af8b061604be78089008e592c38b824317a6031406c407b8b061ca403d98d329fa01ec74f80af001230d475980db00da01fc2c1851703e625cc07984e90a56122a274c2831d3507ce39484e9017207ca274c0b90e26036c004851705064674369407b8b0600243948eb90e5230d400487170f023a7c0578eb300da01fcb2585830bb213a49ec9345254a01ec4b980f316fa4704b5c82f913bd1e062c1852b1c4228fc07a89fc80f701fc004964b09d24a949a2871700da160c3c091f900f653ac8e089de8f0301fc00493450e2e4c2c189878101ea2f723c0c06d0b021ca407e89910dda0a12057c583001230d43948cb131a653f43948009186a32c4c6980530e263acc06d806d00fe592c2c185810bb24b9c28b846d0b7207143a683b707321a6405c8301238e1924057897304d62df433f9221272102be15680118c22436c394895524d6625c00882e1015e1e0481f40af8452413a008cea7207e1e0416f801129de3e2a008c7910f2e1ee43bf87b50416332c00880af1d391e0685d8f751f063a940ea878112c93a9e82783331d4e254408081051e8532c675985830bb21ca46588eb983822e943a84eb380fe160c4ed81c301d23ab6a5e875099631c5c036807f2c961ca4b108cb109d2087c9a296b9238202e44c089909d3f002461a8f2b26923a6607c80f129793a4616f8e6f86825912733c3bd2251398eabe82ff03c20b42728c0f3249a01c40234e37809235d45a882df06fa447a717ce2f210538968ce90629c431a2c18a80be9c2b1cdc4cb4dd98262043435f4dcd9d623b3c3638eca9b5b3dfc7d286c71f3d34b60b487291e5619b48154d079efe148c897493192623d7a66ec6f30e2e0c449a24c6d85be0aaa62cc5ef0bda630c6ac4c519ebe3a4c7969092989f3fd47cf8f711d9530d60048c33aa66265a618c643011130b6399899697df54cc1cc4bdda3f6418a5e9c5830e521d440e28ba58cda53f25c4d4fd03892df64bc921a96c34f0c6a04b4d88c24a8249fc48b29b21184226893f07ae133a583c4610d2a123a572c15310592b8e24598d1089a0464565818695b7634451f4637a25a18da565c48b006211949e448e7a54e2b2c8ec8fbd254e239c368905495a7064c0cd8e7295970f048464ac7b106061c0e44a3f8cca19d42444a238782414a4fec6650cea12424f3d6db0d8e4bb24efc9831cce43024e1c6ef1b09099eab3837304cd266e5f78a20932f0ad44ef899b153d25b633b89e682371bbc376811a9263063480148e993820c9a45acac906160c1c85d489780e601bc2c24869864e0cb437785ce905b0ccc00747e18d720bac56647c5820e006a361c16928f119ae0278ede8c6f476490a85232132415c36390928ba30bdc19443db889a0f6c3cc45778d0633d2274d399262e5d4a10dc1d70435139637c982889af630424644d384fa459a25cd2ab0ee21e8c3be95c7015639ba213c75909950fd6bcb912a801300244084291a4225d62141c7e11f325d5c7a042718716295a08bc6630ce619b4bcb828c814f1bcc93580c51381014e05f83191a8100761248da88013029c0298009003a1adc394870d0b021c442c187590eae09c4295962d2af2045c05b84612bae0a0c2f985ef0dde19dc00598ab23ce0824033812d05220ddcad6827705760284c718210852309ec1408399049a4ff411042838d32118429585830d1602fc91a928505ee5eec0e380550972430208bc6b70e52435cb19811709aa40ac98686690cfa11a4ae7427180a6002435b87570eb2160c38885810e1a029c00e872912f20a4405b84610d3202e494294f90cfe09cc138826d04b20a0c29289812bae01c402a91f285070cb4985853309064d0c0db83f505050a4602980090d6e1d5c2c0870d014e435cb1984d5259619a433e84692c2602ec03f82912b9e075caf743f58ba24b32148c0a70012160486b86b700a658cc26a86690eae25e46d6801d0e524cbc0e340a78012029c295889d0e1a55e4029801d0b021c440b487290522045c9868d412056270c14441178be217bc33a8427022d0a4635b87570eb205a438687292e1e0a4405f930d1a8240ac144970b0c1613540db82b51caa23a43fa83f5070229ac55b84e710590fd683d85df20fd0ad64a784d6852317c433a8de9022d048e0cb8e92816b27f42738a06814f25e40298009003a1adc28b87290e1a1c442c187590eae436405a84610d324a14a7c930b092219fc1f8949504ba029c97d81232fca0cb4141c9010423284c51189f7142a5adc514412388c21ca435b86990cfe096412e8491250a4514144812300b647d44e095688247) (ReplayFast.packedGroup 6 0x3c6e35d97b32cf93c368ca916107824502783cdad032e3732782cfa3032e3b32780ce9911a13bfe0cc8f629dc72ae48eb8a509dc32aac52787f51442281c341988c9dbf436c56481971e7a3d540078ed09c8741bc1e1907e990b32148374e399c7237d43638e429af73b7c6bd8a730b9a2a4276fca9d1552171c53f49b19362512cc678cf69dab499493487b29d9f17c42f786750cda6152765cc57188617246204ec3a316464c8924eb99d723b0c2388ec89d7311d423b91a09bab42c482f86c72149319e6338dd49d67417c07390a49d0716bc2cb8b2683b7401c0c88e9681fb03f40ed4e7f85d20b9c0444e7b80ae071a73ac6bb2ce6490c0ef82d09cd31c9c732c10700a537266e48ab31fb62a726e4cdc91fb63a0a72ed55d2cd252b472e8e651cf6065c7a54e659cca065c7a286c71e9d399673f8e749cbb39740c8818d1cc939760c681911cba1b1c7344ead9e663c443638f369d4f52b46cc4e9f9fa63fcc3638ff69d3b41fc0c9900697a73a745e981931e813a765e98f5a9d373df47d086c71f393a3e88d917d0d8e45d2099d1371e2204cc7574e85a00e06347b145478e061cf494685469b2b042cab182f5030d0786b1382ff03c20a2a008cd95002139ceae88dcf1cf539b652988df14a1396672c8e73032e3d0272cc191031a3962091c1231ebd39462cb8b9f8b5a2e7a71bc05903be277a716c8d9050a1b1c09191d893cf279c49841fd83fa1d825d2c76103fa0a0489a49ed80b6584c20e92ac8f6b3f5c8094099aa221b3a018c18d0f69004623094bd13da122a004c009002247dc008800900622e9498793f702d239443a7866d0ce6198c394805301312e960188009002255b43a983b7174a438ca569307038d2e9600880090e9e00c4ab68169174a38b471b8e6d290201ea736c4f71c5938de0e394bb13b538b65d2801100121d3c3a983b70cda00c40b4872917ba11542c292350a4e1bcc08b8acc9a5b03e4c604ba5802200243a780311a5a2b32018c03102c600240088729174a1d3a694cf07235262c2645c399112f0a04194460f912e3d9a26bc1f70c1d00c600484d700224c3c01891f725fe071c3a7866d0ea60edc3948c35812e5c4a3f0c0e101ce3c5226bd4ad00610a166458f6480630044004874f0062135c61a834f050a478c3f04c358012004426b8031065a1c5c9d78455048a07fc32444d7801200448fb874f050a00c461a84d7089a19cc33193af261e3b846944e0d8d0a1a1c5354d29851a0c740fd81ff0c921c5a10dc6852c8e6222018c009002247dc0188c35050a1d3c26b844d261e3b82018c01100121d3c3398663051e002400891f70e9e0a1461a84d70436478c8fb930f0e9e198c06c80312dce383406244d78ce2198c694848c8437002400891f70e9e0a1461a84d70cc61d4c10d8733171a071a710d1152449383630293589a53478cc60421b8e52058c0a68035022a044c10d44d78ce2198c8f1903309ad2b267448e4d1cda20b47424865a9fa071a421d31b286d0a16004801123ee1d3c61a87291086160433686710ce6198c24894bd07f6383414248438e520044004874f186a210c8fb93af10ca0c4418b8717100e51f44a24865802200243a987290e9e30d4421836725ce0e62421c66d292a01ea0edc84301110046004801103b605a47108ac928f252042c088652dd206ec3a84ac983b600440b48ac928f1319e23a84711d1d2b26004801103b606ec56487130b021ca495f87510cc619cc8bb8d29258a210a564c7290e2e5834564932303dd2b2665a852702d21bcc18a8352916b22d456448978332420a10dcc672dcd076e00481db08a2086c432d84728e9086e00481db0436478cc2398c08da716ac2c98b2687c7451c598421b84361c4c0ed84510022002439485d9037613dc27f958729764afc3a88d2925ce01b4c698acd2d1e201c8e381f70232277c0c28398843700240ed845100221c5c2ec81bb09ee5614a5d87510d322b343398f010519076e71681db0e26004400487290bb206ecb2592bf0ea24a9433681190436225c043924d1a5219b433880970da659ac30281f700720f8c37893c5030d1b4ea4882810de621949e5421b8b06002400881bb0ea219b42ec92bf03b61c4c0da81a321b606e4b258e2d08aa1ca4728821b292a1b4c74d8327278a38dcaa54e9ba8da0a049e5947c843744b43a894912cd6091410d8e9a822f19cc331828d022e589a74dd0631dfe32c47df800f209d39e6083811883b7388400480110376592c716809700121d44336872903b6006ca08971283b71b4c22680970ea219b433987292616160ca4a81190e2e3944a4881db030e58ac919807f06a538b67108011001206ec7564c4f9e6a3b2c0468c4e9c43002400881bb0ea2198c6164cb1a0e63efc199904e97a706640c68ffe97134afc9574b5b89161a54971848f08c6100208dc0b702362d1e34c82730cfd2596230967c802330d400880090d321ccc00d48b5916a3dd41828f6892bb1184aeb48f79c5a402a43bc46122891ed60cb81991cf11e060c4818b1d791b4eb74875089d31a6414742718d8e465a0f9c699015f0964146407b8cc66002008c0092c96160c2c085d9186a1ca403d84ff002202bc2958a3f25a2122c98692d91ca2470432740af802201ec74f80092c96160c2c085d9186a02bc3a683b703e6)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x13442aa81ce8267033408f902d022e175449f809d0356069c268805b0a9a59044c8836702661d6c3a484d5138e0e62099c1ab09a2016c81681a713220d9c3ac88fd059e1cc4099934900fe521a167c9c725460eea099c28d1f1e19cc26a411facd2033208bc0cd205e045c0668d2d0e1a02749a480db023e06a472e81331eaa3cbc00d41339d5a3a6c7cd8ec3009a00f40ab83c10265047e066934901b6045c696870d013a073c2eb85510eb61cc472e866b06f630f41ca82cf14b60c5c3da91391e1e3dec8849131202e16cc08f8237012200f421a8fd709710c5e16f831707823cfa18bcebf1e450b3ea6c94bd051a0b4ca4189471e9e54f458090dd15c63de44f88fcf13c2441a08bc117003509a624586c52289045e0668f2f013a03340d781a70a6e1c346968e5d2692036c7aa809f1d3e3ab474d8f9b02a200f4440882302661e8c1a482df0f164aac73984e1018d0336134809d059e07240a4870d0296153c08b8055092e035c06980cd24e2502c4bf87270de615f492f8089049a0c5c1ca9626892f396405384971eca52f43ab42cf859e006a362c3d92dcd0b3e08b8269013a0b3c3ac839528990b3e72c80a70eb209be7aa870d1ba909a608b809d0bae17540e180a70aa201541bd875b205a1cc42be870d092e23d42458acb15b60f6491389c1131202f472c88f529b252f47c7862323de2b44167954b1e9e54f44cd8ae3160227cca1b4117813a181c00d8269038e39ec2a7814b0eb21c9c4c786f306ce0eec1b38727187a045c731426980361cc404e86070bae17542be870d0afe09bc13484f70bca101462845e5a70a59b45d2426f8ace39642dc857f0afa154c2a8854b04de122c24783d92dce2e9446b88c90b22233a137ce590e4e13fca5d806d13220d9c61e826f290e50fc146426f987a0d9c26d846d073619ac3938e2106f64e14304847b04de389c1dd93a523de1a6c14a8fed10de4b7436290db0bca231c5428a6f14662a3c5418a4914361c14424845d1a3a345445145e5a1b662ecc3588a3114a21443b386c9159217940598635155921be43786cf0ca621e457186e52576229cc3589dc95c728b452c95eb142921e6752875f1e1521be4378879236a4724c3583c713bb290c1a08a2a8c0f07142a981ca813b15ec04e8f4a884f44a47ea8331221d0fd630f89dc813b15ec04e40a781de630204ec0a7036e06e404e975b0eae438c331867111ea109a04ec0a70eb60274088c727072a39e2053c57b1022029c9a4870d2cd240b403f94ad034606743ad873102221bbc378836b2eb2159457186732c82181c1fa828c822359a40d181b1072e04420d8c4d11e7a4c9a088c1a1295a044416681b10de615349d097cb23de19cc14643fd8b2e16b42d48c38822352b41ca81108523165c27185a918c104460409669052e2b8cb2e83fd1b2e55e414886f30ce61af42a6828d247618a2053c0a70af61b0a053c57b0222029c81681bb1c9a13442a68f3d0de652440dd84d108363b7a79ec6750cda135276fc1bb0e1a06cc49f8e2d22ae18da726c111205a0da47269491012e322c73cce79030d3936726870d014e04441b48e2d052e296c8ab8c509c9b029c088902d06d22b6c08c9719014e0444816836915c50446053930902220fbe2ea84d08223029c2be870d1dbe015c088854f1c9a3b440c3809707dd393656d8b8d2e32393276fc0a70afa1c340e68edf07de52442658727020e489a1f7ce2d07dd3b7e2a58adb171a3934a48902d244d393656591bb2e25029e2bd80a6971b1cac9f942c79f563cf2053ce4d06d20b1c2ea84511dbe01c403f850108c23d5c20d854d096e3da43948759171a07ec05386ef06513da61b4875b0e4e1cc47a287ed2a2a5d627abc45100fe1404c558f569dbf0b1c72683690baa3b7c7b8854d1ed13dc616385d51c9a0da40d985650dd21bb42898f710d6e623c0c34f718eb61cc41b497bd07753b7e2bf845109ea11848f981e91dbd393616385d508a25b440e693090292153c386940b1c9a435c7b88ed18e563b427b8c1cd0222061cc47866f0cda045c3794f6989961c9c0838c3d1b153d5e228807f0a02118476fd1e107753b461b589d90de5393608884f508c2022426c91e10cde19b4379836b24be093418b9626858f1144a5d98c128ea13dc03e80db0e1a0b1cb0585511c9a236486d922d20c23ebc7ab929320b139360dd85510e1a3b7c7a78b0d267e0a8472681971da13d9e34c8f8f09213b7e16693a126f6490491f807b006e1e62163c70d08a251d400d8759058e3d94750d33f11b220861e09830858f13dc00d86950e4e630406d807d08a251d40d988210aca1bb49978f6711b23a8416382df161b3da42cb85a916193a8686d8edf1592065c7504f69963e16745874f67a1b648b47aa909f21623d8c9498fba90430da414b84f700361a5439388209ecb32147aacf551eca29fc2df8a729ecb16f42e28aa89eab2acc53a85cb153d20862128821265e1ad41dd4f4f85be54f2131c26320c5360e6c185910b4e2c9a6c1cb1f0b362cc249fd705297a199c49f4133a26e44fc6c181329d470a7475144cf88c25ba42674f4da8da62f27a5d53300353d1608387270232025c1ca81869e8716445004f378646014c333867b05193cd66908cee9e6346bca5f91409e3b33ec2d18cd496b74b8c2268b5b2ea1) (q (ReplayFast.packedGroup 6 0x365e69a85950b5e29341c08d749b0735a466d4d758eb6420a69ac75b1a6935a62d18ab29a6b5e6c8414c8987023222698cc0b0b46293a644c37f1561320e1c68381149d243e5498a21149e243c5594c819806307a628cf9522a20c248694a8980062a244948dc4905b3ccc89b915b21fa20b47f94189a0523b340c48fa2987302dc4ef4ba580be295a5d1c5af0b2e33aa53dca7b14d12e1662b85a119b52be62cb85ad1891137662e84dd191111de23b8af905360a847274af99d46394a23bc47703122be414d82a11dc92be6774829d201911de7698f73053a3b5a106d337041911c6001847708e234d2473cc1b0742340217fd1ab2362184c88140af85fe239c05746d38da62be42ca8afc96b71654624442f800610ec2178e3296a3358470c4b1385e62f52571d2bb2bc92b7e02a805b09a12b6e5888ca32d6e2eda066c0cd0ea12b462c885a719d52b2e1db976e813b02746564a6f98222c949228bcc93e732542d78a8293bb032ca00486f983a2cc44438bd68f330e7cc0a454b869e022228dc57b0056146c2a5448f8b52123a28dc57b0056146c247802b0af616a428d454f8b2e2dd22a5caaf080b101464e44d38682245a247c597192510162ce8cd687b347145c242e78b4e5f7204ec595192500ae04e8107013a00ac4cb800307ca28fa05ac333174500ae01580fb08a2027400183e50cca09ec3f6409d8af60b9c04e985905ce17542bf857d05ce134c01580b501ae134402d8e7e816b15fc01584d3013a1c9c173955d205629bc13d8275072a09f4399870d24c20f64a05839706f6034c08880b50776072205ace592ea2153c37982ed18a234c405a8ee11cda139ca2b8705145d0f661dd886e85cf27742eb857b13ba027439384d300560dec13e827b072e0e5413a83d90e661c34388857d0afe498420292272aba25ac2a885530a9616e42478ad114b61e64173927913e51e66a9e87990c0e05cc7718dcb15930e9c4f0c39f14b11e666d493732ad61af2247c9e107750f66973848f09161c341ec844d0f3127762bd809d005627743ac827d0e65277604e87270afe40ac2be802b2aba134c537827b13ba1cc43868397072a09d43b0840515962b24568d33f02460c5c1d0804895972b240918e5916a25d6415e8049219a35d2564ca5b1eaa3b248d08f2d1f3927765ad89dc94df15f404e84d300561a54973870d04f609d43b0899b9336123a4f9d0db1f6e42447af90df1bbd27c63cd94651b9d27868b582b11b2211aa4eecec5297262f4531497f8cf25d6231dc6250c750c5e4bf831709c630da4ddc68f1905266e23197169323127c24d8ef490df175443744d380561144a39958508c202743938991097e134a4c8c02b08a25614a3984611322027434a899b0baa26ea4cdc72713360ac615882bd0cfd26eeb3481cc932300ac22894732b0a02742a787270de611842a9855513221a541358397072a57e4b348d850c0d26464c8899b872a0eec39495ed0e92134a4c8c2bb23c125fe273831692db3ca414d82a11e1125263d08880927324e47bf49478bae4eba49fc0ef2bed10461e9842f0821239ebcb9626918f22040a081051e8122960c48d6890f3220400987a290df4c24268485995be16fc57547cd85be1a3a3dac6912e091d9e34f87cc8d8b08ec93b46478d123c5a31bc685303517960a894ee80a3014479e45b38cda25b22a6c151221907b611281ec89c3118cbd341fd8c8e07f223cc68708f1137e35193e6808b114402244cf84ae626a25cc5d52fd9125e353885887b71cac4dd43179902137c62b427184e2463a162c28103c506c626881b109aa016c4e3426f86823e6a126c3950eb504ce973859914c500ae2bd802a823f360c5879509162500ae015801b0e2254ca015c57b0055046e13995f88057006c0159532819b198c399402b805602762bd801a805715ec0998759062e027406694ad023615f42bf870d13ce047c8f3963315b609bc06683972c662b6c2be857f0e4e02742aa854d03921bcc8f3824d00562572137c26f099e093697f82811eca0b14126426f8afe15f4b19847f23ce1c9c140849707b60934bf093b524be1bca08fc11b019a52b404e870d13ce0c5c08f826e862f39a406683172c660c5c08d80cd295a1c3404e89e70afe15f42a986370bca101218bc11b019a52b43868317013a279c2a980cd0972070caa5828111cd12e62a989e70c6d0c5e393811b15b60334386857f0afa175423f8317092f479c97f828129c6093218bc09d02360334a56870d0a961c9c56d86f30afe15f4303839700570d9c14080b90f3200ac01a80892afa093208dc0cd295a15ec06688d508a2435c23e9475129217543988727013a046c02b854f0aaa052c3ac83170c0e025410480391c2e57e218bc057037a0c5c26c866d0de5046e066813308a251d42ea809d0236071a099c3972865046e2289475097e015486b847d0e4e046a066c57b0266132c0669532886b1c9c4b540cd819a10d41cb8cf0886b10d4066870d0e4e572c4b54435819a027422881332cbe57dc27b806d01de17540e381090aaa263c029866f0cf2136218bc3671cea5ff2099c57b019a04cc79b9432859f199c33c8490826763444fe40cd8af6033208fc5d509a215540e34117822e2bec2d08b1e822f16b42cb8af8819b3d2c04e80cd022e047c099902f0baa) (ReplayFast.packedGroup 6 0x20647538bbf00a63ae46a88b93185d206654f8a9314ea35c440c8aac831f30ac3ad818f27421ad4b1b83dd27fd063e9528b51031e2abc47cc37f1835063e7cd83c311f244dc80c818f1ae12d468ba8e8f22e23d3c78f490387764d248f19669034206bc0d5839b2e7630ac5a892e712052d46b3494ad1c6a4d248f1930b010240b43ad96a900a63a9c87c93a128752b9678f91491fbe446c31090ec92074c2c7988e111d150aa6b3482a8916b3c9c8a891251fce43d4310c0df15c9151e15082a721c10de62a386770e56151c377837885534d24075808118662d4415487cf25950aa6619934916a254fc767807f010255740b682a90c4222d40ce8f0d1e12371c16f842722520e9c5ec48b58e56151a310c2a918664d245a8953f2aba3c341d7cc811e12371c16f986e85534d246198b512d7e54fc76791e301d601b403f8081295a55740b6870d205a49c41548547030a1884a4e836b00a652545be8eb91cda315c5d08afb075e3b0a310d02d1e12371c16f862106d6014ca4a8b7d125e3b2a310c1192ace260437993c307b636544818d7f225622d22a3d4fd1b250aa65a893492aba40b40b6870d18665afc203953f1d9e03ac03f8081295a159c3108d9302760aa42a38e391d5f0dec0298e9b9b323d2a2a3ccc11a022cbc35685469c733b0c7cd83bd1d1d0aa66408dc91e12371c1cf82a905be014cb804b519e662d42708cec919fd2d465a88c332aba30ac7864b518eb6550c5a84de99d4e3d2a5a8d3492aba40b438680eb295a30cc5a88de918560a5cb1b8e1111ce3e6c71c80531d363abc55983a1149d3abe1e081971d5d37a69a4955d0e1a03ac61582972c6e37a46b08e119d86461c63e4de9a69203acaae8e1096a34d246198c2b00fe05b40408d93205a37a45a894fc9bd34d24075807f2aba05b416688b329f925fe60d8cd723aa2cba33ccc1d0cd3168c605462189a2111c76782971bd2614c31084d50cd225fa337c66f0cf213526b1cd63180a17345fa4d639ac65e0c2e68bbc986759a47ab870d269201fcaae8c33034606b47b480090bb24afc5c49421198231f460d8bd5165e1da467c4f699eae1c34a568c330bb61cdc7b2c877132d3d5e7998f569ebf168c67f4f579866176c38b949d24e13846ac08f0e99fb384467e4f4f893a31f2619d66918653cfe37a8cd29e6f26b44e785a311ad3a2e9ab8e8b156536b666d817d183d09c61389128914b36b44528dcc98673ccc61985db2aba06b4bfa4c33a95a30cc5df848b1e660dec2dc8f4b022e2e1460c8c52986752b4799955d034606b461993490e1a01fc2ed902d10ee49c41bd85b90e623cfc10f8f4b1e6e045c1d38b849e972acc5578c19140d3d06c2991f521d53cfeb0986b30c461304c05922298673ccc2ed94ad10ee30ca79bc11708ee5c026c7d3831b1e1c5a79ac0091e5652f47364c5399ae16846294f3380123cbc796ccff1e532abc764c5a319ad2b464c0852e813b2b4404e4ebb93520de218dd31306360a2275ac6ef0dda34fa72bc08528c125061a0894093fb000c1f289fc9b2f365c85748f99d6a3aec1e18eae8f6b44dc81191751d923e743da915a91df023c0488e568f6b23e4a0f88ee880310043da93b09e47178c8c74f17adaa422214ed11b1e3e0a748764f0f8e721d6a785c0fb29a9365e85985e12151288e6cb9075144641924b8c33112e13c26c508d009b8f371c5994ee99562445c54f4ee58e06515a417ccd9198630745eb817d105d3a2e5588a93149e28e45578a9f1556142438182f32d6217a437a93889b07360c68146939d1606447ff44d78d26135a240c481309d3b8e60b8b2b110e2f420adc15502b63ec274fce9f20ba3be48368fb915ca4122770d5830f113b7e284845d2aa53b5e29f887894f7296c53d4e7b9cf6422a769c5e31d253ab6756905a9d7f1c0c3828a349d5b178c82e4303860661aa26ec0f528d90c5e18b84dc9d4b42242f190869d47429c2f190ac9d3f417406f8ef89cf717748444e7982a63ee273ac21705a10d661ac86650e721bb437786e71a7e006a739c7030e0a2ef2736ccd718a616845574e69981616845f64e5d8d3e5f0c2c74359a93a0d62729c2f106fa5d82727c59314d9348e3928d229c9b1bdcc444e43862e34022a5c3510a953486721905e91f7348447d4e179c2e41fa70cc08528b9377e12c80389b5308d49554d979b2e0efc1de90509b2f419c1e190549aeb42bc2f190a891f723ec8554d359b5242ca690c5dd0bbe428a68fc1f530fd162ea0d937e86b335d42c58359132e347c1c5838d153e2acc5108a931b922abcb7c89e30a125ac40b98aab1146227c428927d0b1e115c22e926714ea1aec3598a0712862ab268fc75b1986340c5588d1f07122e045d290b299a3117441a97ea8b1735d41ac858b0eb636a485985af0b2a0e2c5d28a1e8b17377c2c5835919a21d6c8598aa707122e945bb4cd18b2e2b142848359132e162c3ad90b30bb64d5c230859700362e945149267097629045a68e2b156d2e96b7c81bb2ded162e690858b19a10d666cb8d3506b2304c2cb8ba49c2f177483e435986b235d26efccb90b2e2a6a6e5d07d0bc641ea6e2c6fd2f51162e2dd8f3486b3365c6e2837f154e0dfc562801b074222b41bf89971482471c1798ab706ca0d642c58ac10bd21a0c8dc4dc586fe2a6a6d4c5dd215d))) (q (ReplayFast.packedGroup 6 0x1a5443b846113fa1c341bd80fb0fda4834985805323fe0fc4176836b13620a14b0998a5190218bc67e8cbf1dca371a33dc047293a149c2c080a728e62b7c0238ecb02e616042c1837b072a39fc6408dc72ee65c8c95d88a70b4232ccbc08cda8a4f160402380a700ea30ac29381db04f63a72293cc2b2b0a05cc1d798212902122c75c8c411886315c76f8c2e875f09ec07996a928d90de62d189ac808f01d4053875b008e2424979838d210609ecc5f4047803601d4053875b0b0616041bc83af0a4e05e499880468a4f01d405383790eb6265c29398bd29022272293c75b04f6025c30795630216149c9e18186875f01d407d80f321660ebca5e88d0875f3b2cc5e94811d890de63ad83ae85630ac41dd40a786f2029c03a85670cf62acc5498a85155e372454f869f0e06166c39e8ab11142227c41292a9027607241cd90b3150a2a4c28280750e2234841cb8a212a861bfc7298a4e8cf70de4053867b2a66021c8f18075132e42cc47b8c2b177e59bc4ae467b80ea1d6c33d86751b6221946d0467b8eb61c9c1bc80a723c601d44b5867b2db63a14615846110c919eeb6d8e591d0a02ec04d886486f3029c0b9807506f219ec5598a93150a2abc38188e7149e372454f859914c61a5497387390e220da464248e78d3e3474452cc3d144119ee1bc867b014e01d436198211e8a527233dc379014e478c03a867b25ce2292432cc2b10ca3c22452c6c31e9919ee6158f090d86478c386867b0d2a118439c8f4511b2219616f97e11b8d19ee361946d2bee38b21bcc01b014f19eca9983790cf601d42b3870d10ca2acc5498dc9155e2a7c34f87032656228441292a90276071c45296a906f6029c06b8f4a814f2abc0538dd4914b2abc49f8dd490cb19ec393837900ea21943a2ce9d0e8a3a12432c3790cf61c9c03a88652d5239946158f0912f25b6c16f94f91b8d21961bc867b18561c9c2c0858300ea2194293800b0d16014ca1a956d1721002e33a866d1d9e002ca82486592f23964b1988648e8b36c4029467b80ea1d6c3a2867a90df4cdc55547458eb601d4484874521060e34979474580ea0de43ad88f71b6e36e4029437986f21d1441acab315261c0c0b98567155e1a7c6e48a9f0e7a1424450889f104a49f42a1858f080e115c22e845b14ea298cc0e96a9140e0dec60c474586f201d43ad867b9b9242ca1d7cc2b21650de61bc953306f201d41d7867b0c1e558c4cb91f110aa389233dc3af04b606141bc85810b0601d41c8836906d6558cb68867b130262f414081e3132e02e44bd8d8e8cf70da4b688ed0875f0de403a83af0c1e042c0c380a3012e13f61478699132d0ebe1cc83af02160c8c0c380c5132d0ebe1cc83790b0201d4c5e80972922061c64580270a9602e44cb43798eb6550c3ad872700ea041c34b811906f20dec0298f4511b26084bdd8c2b0d76027c16f8dc686f31a5c0838727030e5eec04b8acc86cf4994aac8703177909be4378d02831f3b640e5409f955e33046808f0912fd01d604f871100ea52b4b348f3480eb027c38987112aba59a49a4807f00ea0e6c0d781a104de30ac0c78f31155e335c9a294251ebd09be03a934901d606bcb34809f0e220eba0c7cc2b1e622abc6608d01183631f466b87031afa5c6a03ad34923c603ac036807f295a5574b34809f0e261c440c785b90346176c028807504de0aa615486f11d7509be7b2826f0e4e1cdc1bd8053114a3d2a03acf1b059a1aec03a82d30cf6097c4c086f31bae4d1466e89ed062654ea154c2a90dde2432154d3c32689063e9a480eb00fe0204aae9669013e1c4c388816d031e1cac1bc817305520d9c1d7cf012d0230b21b3cc2b1e6233046808c7d19ae2cbc381850908ba20d4bf142a9831e027c9a487130e225574b3480eb24ba496c6158e991e6239b20c7c09f0e261c44aae9669031e0ebc798826f955e33046808c1b19ae2cbc1bf91d4831f5edc6158f31155e330468088e71836335cbe887030e8a13f4b8d409f8552027c9a483b7076606840d781ab031e3c04b3496811d9e09bca08899684df4d248f194ad2cd21cacaae826f12063c3a137c72b1e12371c76582df1e1e0d9ca4a892e831f0aa40d581af0342557404f83b72cd252b49a4806d23c60ecc0d38c2b031e1ed4137490386f6014c6f447b59c0635446fa8d810c42254a137cc2b0e563abc615872b134e50d46a087b51b3235c20c7c2a9035606bcaae809f076e52b461583b3034e063c8a08ff91e72458431091031a5e520c0f9418f8552027cb3494ad1c6a0edc1d9872b031e1d6a04fd55d1e66027a0c7d349295a06840d78e992d5223441bd805318563a6a04fd34901b652b4b3482a9034e06840d781ab0776063c386809f04de5afc9519205302109be9a498d30e1a478c28b80db295a59a44cb87271c2a014c1378d71189d09be6158188813f0a54b9d8c2b013e46bc8148ff91d9a3ce48b091412ba2054c01d862104661e248818771240a10c48d5418f8e2e0aa41cd81ab035e0684b3494ad2692478c48183bb00da0204816818f1d9e5afcb4092a300ea0f7496492c7042e26044c386f3246a0be4787837b125636645578a3904de2882495cc811b923b2c6bf8b850b422f1c40cc92b0682530a0c7d669205a4d248f18081295a30ac0c788190bde4e8402990f8903352b4b348567254a) (q (ReplayFast.packedGroup 6 0x20d660d88f902fa1d9e128839f237d19eeb9188348a4f2f1c58f8cd50ed231c20bccbc719a65adc58f409f802200247964011801600440bc809f0a4e2acc54987030b722abc34f873d113e2a1428283a1187a288432bc6ff1ca505e60088ab31526027c557869f0e06002c2dc873d113e470c45087d50b02160c46b9543293a30f4527837b14420e844418d45140e093c73f85db2fde080cc4f8a38813f0044774801100162ac45498ab30b722abcb58889f0eca027c5d294a31441027e2dc8ab315262ac455796b1113e1d94527930314422a7c2cf8a63238e3a2a03ac2ed0f31004604f86570e4e05e4008800b00ea5274680867b00a6176cb6d82df166653e45c24657813e360a21ac72b16c10fc63818701197d027e04f83f1002201d40059543174a1d6ca1988f687e3195c005809f002201d439385db010e478c2dc810707e253e4175843517a65b6c1bd8767080910d6083843487e3041c34b872723c610144b583f11cb25b6cb7882df0d76045a32bc00b0bb6027c04391e3002201d432b875b08c223dcc5f8bbf2cde02dc80443d9875a0f6444149039626515a32bc75b317e23dc05d81692e29027e32b8953013e550c32b4865963e2dbc5e3884985be354a2fcc3952861027e32b800b0bb600442dc85f908c25aa403a97e10e4e027c083867b00a65b6c3b3c2df15e22c7c6f68b188bf3314c32b86970ece17e4399466b8406627a2fcc00b0b720e6cc3588a310b6070c0e085db092a160400880750e221c341dd86bb2fc212c42608623293a19ac12b81070e4e014c33d88491cb224c486d82d1225a0b8414091cb0bf21b1c1018f6d2dbe22146d748498cf65b6a3b3c01100ea5f3c32b800b0bb616042c187ed013e0ebc61e85830b02002c2ed801100ea5f3c3f681070e4e16e42b3868b0ece0a0cb1981c5027621246598c41180a2c64343845b04a25162424c7030e7a228441292a918162c7c4838b6e8ecf01d433d96db05be045a32bc00b1206002c2ed8583002201d479b8657132e212467f869f0ece0ecc5988bd705be354c5d28b808ecf1d9c2ed484988c216e43b3839b07660ebc94e890d0da91d9e395825b0d325d9c37794fd098a071232bc0750eb6420c00585b91e6e176c2c085830732265c8e38657198633646f68c1c8caf195c3f6839b0daa61ac4248bd48dab227c2d187651255195e04f86570daa1c0c3b38c05075a2c623f6c0d710c9195e04f83af0d0a168c79f9550875f1a7ca0a436d9f0a0d962d18b6e8023004454988d7001606ec0b98aaf06ca060c0c289d90bb62a7c3f68a9f0a122acc34f870311ae05cc2dc85670b061cf432b88a1113e2234412927d0a86163c203845708b6298c486836d13be2aac55898752acd0d960088a4f15662a4c0b983a1153e0d941798a3886c3168c5e3401180220d84aa1801a86c3004414b801b0e4e041c61e81190a2a362a0bac3a102ea4a72008c00b0bb600441b08cc11a020ebc1bf8389127d0ebe4e585b9075e306c4ec8c5306db1c9c1b643af9bda335a1b0c0110016176c03a8361198a336c28483af06fe0e2460f8ba517050ebe0dc81bb0b720ebc60f81790e4e2e141b6d6a90d2a11841b5836d0cfe525425d96e890cb1aec73f9400875f336c4e985810b0605cc43282d9075e39fc59997730d460944b9191bf0fce194422d88510d9e315c26d8b0690cb5fd4432436180220d844a9c37b2d520dfcaa18e6886c3004400585db0b02160c0dc81bb0b72254c4cf8361180a25741d78e7f037601d44bf8b1892bb497460c8b1886c3267c34f81730742475c94e8b19113e1aec8e18e7f06c1254e00585b9037606e42c185810bb600444a987030d3e05cc03a873d1146227c428927d12ba0b641d789a50a1216842c786510d9e136c583954317d926961d785810b0626b46058e7f03762c7c4bfcba5072a0e9cab18d7892bb16e40dc81bb12ba1684aa1872717da1a5460c8af10d760b4c33b975892bb16e4605925d18322c7a4a9c7030d3e05cc39e91d7113e49f48e188350d760d84b8d89ad1cfd0d860b982d3049e0e841b040118022384249fcc1b174a2dfa008cd8300160044481d769174a5e2a008c69f001616e40b988e70e061cf444f87651142209445188510376160c2ed89030372159c79b899708c224341068cf519b230743418509030606142a1840713be559c49f82d904f61b3c26d8010927f497460c8b3092574cdc669490d87f62692481cd830d3e0d5447387030e7a227c93e978b2e365e7466c48e79966168c661486596665dcc16f9054906b5c7c57040a78b8e31f2005c00b00122abc023ccc11c225d24597875930921d4c9d78c7d076e33e45ea87691835002e03a80a700162a4c6e48a9f008e159c4848ab30e060b64557869f2656228c45087cb104a4aa409d81c9038e473c1cd80bd140e50dc29347ed950a2acc3818aaf0b362ac44738527a93a0e5452740478016372403a88351211002e05380750016478c043804705d6473cadb83f19cb209ec5e94047a136011ca4e80470016478c053808705d601d41ca8697020e1c9c0889759057a620a005c047014e01d429383f100165aa433dc727020e19ea005c58100161c9ca4e867b84f6014c72c43f1808e029c03a83af07e2608461e956287e3029c02383af0a4e16042c1872700ea3c2433d92e72d52) (ReplayFast.packedGroup 6 0x1d741d78839106e206c1f48c54871f1c2c10383a327d6493a1b0c0cb076e5bdc06583b70d6217bc6618bd70e16336439185092a9e31fc3b389cf00162e04bb482ef06c21d741c783af875e05cc4cb82651c510e3e41c883708b231521b0cbd717020bbc1a092bf19861c2c1b08b310e1e18fc16f83a319ea37f41e386fd0ff1083602380cb076e0834187d6f72ed1083602380cb076e5bdc38f800b041a239c2d18f1d16de2f1c37c838f06820bbc44992550fa2140c612830e86cb0d049fd420d8d0a032caa783b700161ac4c5387cf0b720d943ae89970b464ecc106889510a217bc63886a108b25d0c7148c4286cb548c1b0862d00ee0d921b0c71b2ea65c3c9f2823d2629011e023801a82f31f3464d4047808e33fc60e8cd902fa032c005978b17ae0bcc491839d0fce1fa441d83af0d6e5d74598825105be0f1425e833f2a6e027e2bb84de808f19a4023978b013e05e41ce836082f3032cbae800b07721ca40bc88e7132e168c6258f1d178e102c1f885030a1a193421586f522ca549c66943f19d6a1bcc297852d06324e748b241798d721ca42f798a711ce265c2d193b3178e334c37a864d0a061bcc9ea88cd22b9027ebc58ec90b4605e458f82df013d05e64cb85a3276605e21d7c767113505de58f9245178d011e06597790016011cba4975d0b7205dc6608c1b19fe2dfc5ea84e519ad05de1f8867902ee33645eb817d12464b0444d417782ee0d82023c3af0bb257cc1cd804707e21b5460e8b311d222f5a36ac685071e22348ee86d515e260fc5cc46d5a80e562458f43f186ca2e021d7ce11075e0fc43b386d506c91d9e4838cc28dab1a1436a952287e320d460243af87e20ebc1b243f19986307466c8b3118fe05f4284845d0ecd0ebe1c7888d0cd2477441982f10f320fc20bbc39d252d032e1d7800b105e032c0bb8aaf15661a7c1d78a931442372454f87030e7a227c2848721147221f44898aaa875f05dc61e80cb15662abc34f8a930e06372439e8a21149e0e8445391c92ed6474c51c4177875e05dc005882e875f032c527817715622a4c5598dc9153e32241d0888f0b36167c44f8a8514c61d948e3886e82ef032c54981771b92234c34c8ab114421be45598703155e0ebc34297692aa1234e06588d282ef032c4878ab08197032c481952d02ee360a481c1771709226e6618cd92dea31fa432c50d27a90ebebe883af109311844b0417782ee550c0654837907220dc42d894d19ea4c2c9d9862d2f5d05de065800b02ee20beb7b96f9072206841ac436da2f63f8429e917e82ef38443ad80cb0e5605dc15183b31ce65da434f899729f230ac2ed873d232a227c1d2876506da2f5a0bbc3af02ee168c67f8bd7170221245984177875e219466b40cb82ee032c5fe859d18151b56b5297413119116634384588a73102c24b40cb82ee032c60f8c81180a302c284870318361a7c39e88a3113e216c73496a906f614e4b548c1f180a1c0c3908727020e0e5ca7c8b4b17ea1b5452993b3182e21f45cc46d5b0d22794a958c168a73307c60c8af087e32c7c58c8b0502fa5bd20bbc37f02ed0d7e5f7873682ef032c0bb835f19b61684a988c5686bf05dc5ec839d17060d046d694c482ef032c61e80cb02ee39cc1af86d50a720fc4178882f1bb6335a417c2f10cb61f5434f92651a3a227c0be91c3178e33546a28d53313e095c32f82d904061974bf78c708dab33045b48cb30d3e05f468e43f19ce614e4178865b0faa0fc432c869f1a8a335c0be97f287e339cc68e817d178e354cc4f82571c460b6410197ef12a90d7e0bb8e73075e498c44f91c307e22b84179835e8a732dbc6bf8dec86bf515cbef835e87e349144418b4286cf2c149228bac84df080c92740cb9b0619e4065839b105e3b241c380cb07361a7c3428e7306ce4e8c44f86db0df2470c3b2835f02fa006c106888b16dd032e6c186791c221b54065826f07e216e434f873d113e1d941c3836d0a72006c445d1c7132d1b5606586790016222c67f8bd5070e5e0c37a86d519e5222e00586d504de39cc2dc869f0a721cf236ac63f271514e61c386d484df2f5c1d5882e8197032c005978b0eb609bc6628c1f1a062f641ce9169232a46441cc853b0a72462432691f50dea349a137c75b2f1605dc70e91951c3e20bc1378f0906ce227c8e187650cf2222c0be85b7188653e461543638df237ba137ce7304de306c4818b2e84df1a14a92889b0cd1032e005978b0eb6243413791a50d6a24ac38a862d0c8218fc2a580cb12a60d8c6808c1b17aa257c67949539a064ba4417436386c6331460f8bd919ee0e7437a9195232214e432643638d0a39cc1b186f5182e0e8476a82d9280124aebc5800b073224aa49fc51f1f2124ae8bf87152b2e05ac0b097ad185509be3ad890d0bde002c6b091691c3e0e6418e8351069e62d438a94fd04de19040b98d92921b1d6c00587188d134e74abc43638d3e39cc34293a3311255446b1889510a21ecc36482d909b65eda137cd6104de1a2460f8d0119ee2f6434286f505e60d8c1288b328d1339cc1d78ee30d121bd49d147558bb249c43aa490799b2171c63f48359816171c5fa44bd97ae33ec3478b30813f2c7c5e3868f19a900460e284bd0391002e00585b9002200242ec809f0eb2592c5578cc118fa335c597845d0a1220d447cc3b70199)))) (q (q (ReplayFast.packedGroup 6 0x5aa45a94175b08a228c42881f902ea165c1d9869f16820e9422f925d05b25ce45a986951091117e6bf85db16ae422c271900f231507e61c4845f092e62840fc449788be0e240ba869f092e16fc615865b0d3e191232dcbbb162e24d4af5464585be57ac5dd449788be0e2426985971775117e1c485c309a639441b3d52d02e907e62698bc082eb07e40ba8b6d181232ec1c4817d092d05d60fc836702ea20e21b3c597196d05d60fc87e903f20e240ba8c0308bd05d61c4869f03f20bc4866836708c205d4bf08b1682eb16fc0be817486cf43341d082f107121a7c6158175253a05f4451889f114e26644ca8c63238647246a283c906ce0f2a24bc86f1789117e2698b9686cf194c32f834b1a2907e60fc83670b2e2de21b3c597107a35fc41b96a906f61c0c083872712322dd448d891516921a7c60c984507422b3c45188a729f247242ed8b5707960f241b384e305c62dcc42389e51dc2117a0fcc1f90ff207e424b85ad0b2e2faa24bc5c30712134c33d8b9e83f307e424b85971829125e0838727092e53e42cb8ced219a2ca224bc6450712125c676817d10de2f9224bd0cd0b2e176c97b89bd18ee2ca41b384e319d21c1c205865b1112125c92986511c81196e31688348c8b165c2d48c9683f30e2408386970e4e21f4b5481f90c8a53e44d585c30712134c60c8ad88c8b176c4d585c318326114451885b0b2e255c5f98aef06ce294c4f298690c5a4c2c60641f98a2e170c1c484d30e0611b4178867b074207e43a096972a72196c44f884d0fe2494c8e183cb079250741ae834b0692093c32c865f113653e4322920f164a2c8459182e30dfa525c31789290c29226e38185c307421d04451867b179a2eac49b893b1a2921f62e1887d0b52165c5fd487d8712134c33d83a11a562eca437c39d0682531241ec5ad0b2e2d4a41dc4e3192520e62d68597187d20de2cb85a916b90d9e08386970e4e388c35a83672eb23504753874489570b64325445f90b6206c205924f094a12ac22f9602875b0eb45719814906b4c2c3178ce28c7317ec31c482fa7ca1c6a412c5af0b2e2dda3fcc5ad0b2e31323f4c59716cd1f469859547169919161fd8807050222721fcc64507f11dbe2d7859719dd1da62848e5c8b9b17342e585c918d5173663985cd196d1b8e3718ffc8ecf3ff40c68f588dc7064474446d5afc2559c4c346298e0e1c2c5f045b18e1616c224cc4992e9912b6205881b10b612b4bd8924e8a2b1454a4183df0c511b361d28bba8d131ad4169467b86fe17246f646799d52064480a46698d560fc22e3c3a11a550fc60be845d0b960fc22bbd82d2e99097e12f8e74882f506c4db43e18d66105c3208622822b04541f045278c86084cb094215842a190c31244e584a20e7c63644bd8a961c6222cc3a712d10fc61bf883d0dc605d21ecc7e70f310e0e1bf972486c7080c68443358c7e1a249d2430f874221443e5825105be5d34bff8499055509be0ff98b483f30e0c1ec40cd8d322442065c6b513b9002e06580470016176435b80cd2522293a066c5d930922abc51c80cd155a5d6c1dc8a0705be322434740cd8d6e5d7425e8a068017011c54980cb00160edc0668aaf14ea0d8c5568ab10d0a2a7c2e3845d0a121c8c1db88d7061e166c5428a39066a1be437a8a2115560bd4bd18ebb135205cc0c2858f130220e40fc885b04de078a19ac40b0e0e1cbc44a889310b6209492a8335249d0d8e53a8a9f15622abc1db859b150a28e418783630dea2aac9d9899686c71c2c2e386850b362a1422e85090e46167c53193b3155617a4397836311262234503887f10660bb42c7817328310d8e1d182df0d0a4a64397400b808e293c53a8a93019611645568363019a002a1b1c3b909c9002e0238aaf08b2293c0238ab11526002c54286f72ec9002e0658c89008e2ac43428a7515262ab420587070bd61ca40058a9f0a12265c1b18a2114720e74c1483f10dea1434555842b2a4e4592272ca070ed228e222cc047155e293c065800b0d6211641dc8a07097a139454f8a7508ba2abc16f82510d421c949738a631ae21a1c38a862d0c7e1b343b78aaa89cb1d6406544bd871e2ac222cc0cb257e1d640238a9f149e2a4c558859b150a265c9d98a3924e62aaa1c7c39f161505de66a8bc726762c7a023c0cb008e05dc1b0c3b7019b1d640664177808e032cc25838f008e032c0058177177a30143ac87192c960dfc19f836082ef011c06584590196011c1c784bd001614243ac87192c960cfc1bf81770b8e3b9a25ecc0b0eb2592c29344598eb211621d7c8732dc50e3e02380cb075e33046028cb33096032c02387250d62319422e86a1177a248c1ce87e70f960e3c1dc8b1904a2491cbcf82032dc232f21d7c0cb008e612c1d743c5849e137a1d7c0cb008e002c1d7839b07721d649d787150b7218b431f83c50a1205dc22cd2e71cd105de1bf817d02ee1fa441d858f08ba4b9c5ed43c59816335c5e38c71163e334c39286a1173a0b7c12886830fce1f2c428979f286e126436643af8196011c1c7c759257d0d9e2f7895508ca085c4c1923515a10d866028cbf11c62c620bbc17702fa19ea106c36717e9011e00d8e11008e032c1db820d17ae0d8467d838f2dee2e021c7c0cb2a9e31fc661840b0e16336439185090ece273c1db82ef06820e3c59886b90546) (q (ReplayFast.packedGroup 6 0x25c15181110eb520d61988962904b0eec15e8e7f004e5eea408c03d007e3d4a3f4c99120d51dce3f48773235a10ec8cf47e9887a1fa20f9d401247e0b320abce0902ad03167c78699018a07cc865848c8ff303cc15e96f08ec7025c3b14157a0da055c7b047e9886e10fc8d347dd8c8218923bcd483247e496a3b9c4390882468a3b1d4d71342052c0c34029a6964f9401446dd8afe15f404446d58ac6186c38d467b88b22c0456b464f874a1c149778c0e8c83190461843f18c8a2e645ec8bd5175a2f1c34f83f08c8b0d042674631a6fe27a432743cf83060f3a2a7cfad1f6114c67f58f6b060a3e02267cb8316b22dbc5a597d107e105ee2758139286605eca8d44a7976a0e94650400f820e003a22cc3a108b10f6e12c899c862f0c5c72143cf830a0f6a151c75905450ec67a29830802b025c00a4147887a1dca09bc139026e50cc0a343758b16567c1a9436b88924b4a1afc5e120f50a8e00d80010bae142cc20857b194e14ba0c7d56729ad05d622284fe818f2be462940298ac64d2c224871a80030d7c000400f84b61a5c56693010cfd00060238825001e05d400097490cf61d64005864507121ca40148749076e0e646d280c720ca0d040c787f920a616bc7c3418f87120e646d28d411c2d031e1c483990e22385a014c1752e921ca4bad87570cc619b40638029031e07340b1941b1cae3c5c64285e12a95031ea7f977b00a701fc69c40298ce200a2007c1750cf6003c4084029a5fe23d2007c1750cf6200c0009749296a1d6432283890e5237dc0298749076e06840d581a7073200a46fd80051aee35244598de706960d040078dd280530e646fb94b504c200a2029c1750cf619143ac800b000237dc4019749296a117c394975b0eae1f3c33186730ce219b410f8053018e073c151839906d606145c6898103c63424140920d0e360d5ea3e959303a10a8e1c48ae5128261f42d78bc2818f4bfc07581d12692395c38d94ed07f6564a029c15f29f900a68e08052800305d433d875900360e240ba867b0e9600040d686450eb21d1c0d1845f005237dc1518043018d0a8e70385b31bf652d41e08de6818f1ca4130845f00524704063426182ca1a2a063c6991bee014ca5a955d04ae0b5c24384cf24764ecc8f7405388be014cb3494ad01534c048a240538d321c6c029852f130209642434053851e0a240ec89812cf614c2021c1a3286100a61cc976704ca1bbc17e8e28800305d433d875900361fa40ba867b0e961d1c2ec87590c8a1ca439d800105461d7413080290086559c0548a22808709843ae82a3052a0d5434c915d08c60d5c41a8299130606e40da82d305ae09ec13a82e9042e201c21580431bb2014cac9871a808726cc02198c116f9010e25390db24f61c6c6ff909d243e0dd402180c686eb0d041a486310761031e7ac8fb120d23bbc76b906c80531fa400082610eba05d433d874b0e8e1764322833f0e221c3c9f2937900520dd49bb818503721bc416b8531273a38da014c261054605d433d874b0e8e17642dc8759001619141c487290d3245748b78457106a05cc0dc8b8d05a6140c16c83cf0fee1fcc93e858f0b5e32e46738ceb18ea1a7425640018fd205d433d874b0e8e19141c480291b4a0dccab380011446096c054c9271c5100060ba867b0e961fa41b9838920ea36942ec864508da1ca4388870f0b1653fc9bc907d2102414c7d98f5b0fba05542208235009e00f40dc8ef10542037c3b692ab0ec61ffc3d192eb117e030483c8001273a41da014c1750cf61d2c2ec8759001602a40148dd91cae506c0b4954b0bc63c5a014c0a90fd205d433d874b018e17b437786ed2b3200a47689766818f02a43f481750cf61d6412d86450e961d1c2ec800b0e52499c41a836b037206d406394a527ee09ec13a8b7d242e2dac4d9871b0c5a153c41e834100861b522a7c4e30daa2b7403b854e8dab0d041d18fb120d2531c83640c78e523a8436a8486815305d433d874b0eb202a40b38dd8815305d433d858b27ca1fa43ac825b0bb2191434c870f22de4c2c388874b0e8e002c23687290152499ca7f8835090e06e406344878152121c29a40c7a7ca10a49ec828d04860d4c100814f1cae074c9148ba31c42129c80891d910921b743ce80c707460b7cae38fae8dbb38843bc876305c23a1cbba8eec818f4bac3dc80c71dfa3bd476e86dd1dd5031e6e780c709c63a4a424d01120aa3a34779908505be4134458483d97c6168c5e64835af9e2624bb347e982ea19ec3ac800b07120e646d2874b0e8e176432287290fd2288c3fc868b1a82395c6e547f9920209dc120828329ae5e84bac47e982ea1d641cc87470e521fa45e981670d151fa634c97588fbb0a0c96c975e8cf705d4322867b1e5e37dc795801b269e3a640e8467b8c8a0e24841867b003605d41cc83b70ea219c495f8699308e1f7438c871527ca565c9c08e57100e0fecb6547dd808e1b560048ba28cf74b9c322c64506bf05d43ac88f906bd196e1ce839f15ee2b9a322c94f0015125e16f970282eb125c0ba876f0015125e0ba800b092e20922a7d0e717c5125e0ba800b0fba0e242e184d30b5e165c5e7417582ea011a22fc06d1a950d9e0af814c82eb05d41b387f883f30e5436a417583f21fa40fc854f03f235fc0ba8597308a228c428869f159e306416f837b2e72) (ReplayFast.packedGroup 6 0x129c1e7811b07e200a42028000802b005426781a307e2481c01498bc802b133c0148015079f1c9ca0881071869005626783f1240e000428980150a36046e9eb801a802b014ca36825b0306025c0da81bb0baa559c00a863100de4d1c1e78e570235144e26781a307e2481c01483990c1d144606f8f88899f0fc46fb84a780020fc401488f7080b13ac0b3959731650fc61f88029080a000223fc73508ef146c38c44058e32100e28d873686e363ac1b844019f16065c75b419b8806066c0cc8e6a832710040c981991ea1100e75e81971f211006810818d1f210fc60148001269a006a1f6ce5702610ec65d18e1086eb054c41a42c5858a44ea052d58101490dae25b86bc86bf3f94792914f21e6188489142c792da44a487282a71e290b168998f15225e409c80d42b19ef2441c18490be8547155c1b542918b6a14b2126c1dd23c9079e30f98e483c711fcb7e41b381ea0fb209bcca7308204da0bdc4730805051e9ff92110775044683e835f20fd034e3959762814709cc143867e80530a8c051802901a61d6c78787270cca0982069c02901460594098810d000233c428581e70af634fa014c2a30eb6028c01480010baa068c0d78df72a862414069901d07e216a441b859706822eca069cb950b52167466d83a1181500a61518029109103162f08146815f158c02d89a08053000448280a30546079c28d875b08be200cadd8df70e621c6c01480af0ac6157c21086ed0a261924062811101a6073c1dd97e126be06ca088c2a32a861d6a062c0010a36028c151875b0e6237dc38d8029015e157c37685630836241416395bb08be079c08897590ec61a6c25b86bb080252d458682df01890446151824c818b5c1449783fd1742315c6a98b548053000448280a31bee146c151875b0e361cc4add845f03ce04a40f180290ac6157c2f786d52a6e187c3788513198e0444aa1817b07fa2f6c5c28c691b3203142e58645178d078eadd880308be00040a4819d034a069c0e895fb01ee550c05282ad161a11dc580867883675cec95193b109ae261a069c0d3098609644d140afab76200c22f81e7029605240d289cd03a257ec4ea8f3d01ee1564ab88395015d05ee24592d1058a046a088d6610221055e24f94468237260caeb40c5818a06440c68e5e818b39dc0cb8f46814b095c0f9828c8147000406280a3014a046c07e98ef01ea329c0ab85630b1a071a0abc0f5194e175490181568237146c6538633023603bc2c6968702af395c09885130ac1046e65381c70baa395c0f3868a814b028c0008bd30a3603140518e5901ea2f4c1518001014a01542c680952c6609cc143828108fa079c3ad81070236055cb3386f1133a538c0f14157969e1572052c0c50146396407a8bd3054600040f3875b0e6202942ea81cb02461aecbf0867508fa5bc2091d5430775029607a94751bfe20ba051c2a310920004151875b0e4e031428d80a3194e32ac319850b171a362a051c0010546146c3ad87310e4e03141ca8111020e028c05280972cc2048c0ab94d709ee251424880fb051a59ec029871a824700040da81490366608499f81232fc235841ba8b010cf60ec41a08858824713dc091894501f623620abc4b72d0d048e00094bb02e22082062c0c50546212200ac6f10a260052062c0c5054600043ad87270a3609ec0918e59194e05ecc208eb50baa1a2c0b3954302ae3a4c0c8900282af1b8c20283f082470004151851b0eb61c9c091817b0a1623fc75a84cf1a7d048e06282a30eb6000428d87310e4e055c1238171024606ec1b4855f02221bb405282b0824700040628157048e05c415189050eb609ec091933f05221754387875b0e624f9413a9261072a266c247cbe907420c5a148d883022105c60a4835282af000415180c50a361d6c39887270e36055c0dd81b306d205c42af85630dda112441241578002031413d812306f64cfc0ab85b90baa0004482848f05220b1a247c2a3094e16745b78cdb09a62f1a0abc0c50546000428d827b267e60c448288fb094e16745b78341178d0316151800102ae031497d8ca701fa558c9038cab2412142cc2093470baa14b438d844f2d521d6a07ecad30d250316000851b01fa0004247850b0a5a0f9400180c526f2079c91a40c5891e0004285852d07ca000c07e8ca70ac261042ea923d11fe055c38d9537089e190c8dd92350de6521c06244cf9da23612247c0fd03ce05ea202c5e3050b3a540c8900481fb000428d8157024623640008905058e1b1c142870f30620a8c3ad87311cb20f0416f933f161a06ec0d981b70222158c0b88257004a112407e415785462124000851b0002079c0ab8ca702f6142cc208eb50a5a15842ea868b08860f5c91e81672a6e1c6c1ff861b08fe2d1a0abc83d000224140ab870f13ce0b1e247840482af20f44988001120a055c47d85a90b2e175441d8c6082af0a8c41e875b00021c6c3b396db0e62079c1e0884d2a8609cc140810702ae015404a81c3037a157c4d085630de214440f184c32d05055e3b396db102208cc0ab82a300021c6c49880e70a6e1fa40e3927b0baa133c16388c70f461e7414992ab29ca425484e8e9f07ae5a0a3f4c2a3000207040a58e85077621bc26887e90c8a2eb2437c5592ae2398c35a86bb06d52136800818d1eb920f6151883d10931d6c34b8f0e907b))) (q (ReplayFast.packedGroup 6 0x1a2a08cc0030231130e00184c289b3000cb11448d800652aa244c0032ae111c60019554885f000ca7d4413800650a21f1c00322b90f56001949a8763000c91a43ad8006489a1abc0030cfd0cb600186f286571a7c3528d1085a31cf49598703152d097e1d39528845b4fb40ff870f065908ae4448b22802b559c00a42218006059c9c786f2842b000c39593c30d1508261d08a2c83df4994aac8e3083c7000c13f87f88363498c94487051479062ec078a4882d317243b4411b846218e208bc6ad0759019e23a8066820f02e408d40cb85d2032a020c153008100b6351802c8137026c0f140fb8e0618a2063c6b504bd02d635a821481671c8c715406b85d2466a033c0e509dd017636983e280a3045c71e404b8866104a020c22909d900b61cf924680531c1c478400581f611444df4003800a18c4b34802900060f9451f8665016900a600280292cd200b2014c02d00820014a568e350bde17c428d985300524d2440180eb116601442388a6714d2296c6894041805a17b42f798c310060012016c005005a03e468c8005005a200c279402d8dce010438d8eb5166e010438d804b0052000c1f28a3f0dce3ad4016404baf120012020c0050bda17bc1ab402d88e229740338002800b00a400180410dde18c40638107036236dc386802d00e6015c025805900b601b403780050b1a0884217805d064a09dc0b4860b08da6304059849500d634ca0b4c10703621bbc063805d064a09dc3188db70e1a00b402c805b00aa1e0a02ec029018e041c0d886311b6e1c3401680590442016c21780030082012c02b80050b1a1db43c9816900de01720b4c05b00b2015c37785ed0bde30a41948d5712162484492895b0bce38147078c8f1ad500b608381b10dde031c016832504ee199439c800307ca19d43328491132d00b6318820902d2041c016860b12e611b4111810728a218c46db870d036250cc653858d031500b608380c70c6208240b4945100060f9433a813103de00b407990088443088411b822b1ba1088670282291bc108260d88107018e00a4377866518520ca46ab873912f228a470d8a1a836318c43888db68317001400185ef0be2145c2bd892930a638cc5bd8a88820f031c3188db70e2256b2063c6310a3636dc38685ef005217b46da87f5020e031a074c703108d031e3ad8009158202862ca8aa480cf14746b34029814200a4318955d00ce4c4a050c029018e07ac0638067005218c4aae851b0cda19dc05093490e2201fc03680eb23c6000445982d100a204b44c781a3033a06843da875718550286318802901422f9c38b40c78c62146c01486332691028601486312aba146c2f785f130a617cc389956f1ab2343ca834067805252b431840298c62000c1f286750dda1b9c33280670052031c05095a50922182c18d40a1818e00a431880a107aa03a447f86c2818f000c318802900ce031cad2832307ca19d433284910cee182c14640c78c6200a40b4806708a2146c2c285170bde17c4c29800301ea031c1ea88612c1a09eca36828100b200142c6846d045a24a46d540c7805218c40b4806708a2146c2c285ef0be2614c33686e7018e1d140d8818b0e9d06c6336867518561364000812d0411031e08386311b6e019c228875b0bb251d2033c63100060f9433280670a36031a033c06700060f9433a8665091a16a42f685ef008e11c42cb8c471892568c62240c7947e02d639c899680cf019c31880c7036205a400183e5147e58ccb1681c680cf18c4063800307ca19d433b86ef0cca36dc02380e9091a02d41b880a100ce06ec0288e5b0b66158c6d340b5800218c438880c70b5217bc2f9832312b2122403381bb016903a600086311b6e1c4437780e90c4106c600183e502161922074c631000236dc074818b80121d641d840e9872e1d6a05ac5b3044202d2063c5a90c6219b437686ef0dce17bc2f985f10002031c195851b313a15f4289818b064e152c430956f01d206c431d432b92fa000431886ef0cb617bc2f8863130a600042d486ef0be61c5c1a7956f1a1e541c62c827b04ee0caa063c0010b5218c433b86ef0c8a146c2be857f0a26062c1b8832706565c64388834f04ee58a46ac80b9018d19164be80010c6219b43778645037206ec02885db0ea2196e388926c8c9328fc6df46458c62224400086ef0316191438888968c8b062c2d4800307ca17b42f785f30e2e0a0413d956f17ba343c6868d048c6725e48f145a98c62000c1f286650e1a1ccc51f8996845b08b42d446318dce3ad43e24621864a09dcad645d18a42049a014c107005116a66de8de4863b0c7414640198f621ffc00c418b9b4a36240c58d54845b08b41138dba8a931aec2a4450180e601b4280448980ae25f4084886c816b199433a800307ca12242f68da31ade343463380b51b3d16366d181531add158e32d8be88ab3520c2e8821884c709ec1314557a856179200bc0172955080656682892602496410045139a4a36940ca8d54899f03e490144a7a0ce0ccc8214405a2f6178c8bc43f19e4646421e7c4bb025100c60188e6103223d220adc15b1cf241b2019c02f006660bc05d426780fe020c5b8402b8056002208dc69909ea5c12014c979003500061f88df70001005613381850071000608d80150052000409b851b0c1d046e0148001002a04dcc5e80010052) (q (ReplayFast.packedGroup 6 0x68478a80c502ca05ac7bf888100461e7c3d1913b0ef61e2c0468eb10c061f64683408d9efe44a47ea85d1011a0374b1c8dcf0ae6125414a90e51c3211b4056855900010316add845f0462406c1b38fd50a7a055402785d102b208940e895fb2d5607ac06d8eb10a2e44ec01d80c484630d9c7ea853d046244ec213c3671faa041403c879f0f2607aca218f7e846314f42f088ea844b01a40d083671faa14f40aa8159044a109c0a287a7106207aca538574844b0564b5585b906ce21548618231044a450c872805911da44ec2f09841001505660d09129033e3c541b38fd50a7a159c2dc85d11efe0404011913b01f2056404492750cd2439416682a711e51746041807f03a2418a29dc3671faa054c4b88141225215040d79140885b156c206d1331e26126c0d6914082b33dfc21684510896111489e912f306e44cc0ac83d3094614ec206880b0f2604942e88475860200021b3c1a51e2a057c0e88367033a06a48a080f101f23ac449c925122750d9e23a8707223e0d9c88781a71ccd11d66fc819d2036057cab681a903a207ac0d28489228203c489d8f15226634a475885df08ea207a1b3cdf906ce56dc653831508e10d9e08483668303060406147e388da11d43f147f5aba64e7478a87e1092a511a3f4c1192e311f8ebdc8eb08fb3120cbdc47c587c658ca3dac5870322023c42f460382d6443c0af8fd5023a1ed4301853f099e44ca301c6030aae0664184911f0502430a3dac567228217740bc93d700151e0e0809499061260ca3b6c10b012e5bdc0c341578fc2055a3b4c0dd1df51d8e28d871a8e8b1ae43a846f38a3e15c233cd1ef03ae46f209fc105066e04fa2b9c3370ae6581a30bc6a9040e185a2abc557110119a602b93548bcf142c2f345a18eb21684b258a4f072619e43a793af155e198c51c8aad05be1cd41bd868e8caf0e7c42187988b431d64565800a89730edc00089d1008d0e4e2eb800a82f326340bc8bfd00162a14000858f193e0e4cb7c818509725f520bcc17919422ed464e96c9113e470c5428923192105e62d08b5f1cfa327c1ad8381193a2c3c0bc9867193117f61a091b73115168618087628b1f1cb400d43d9870209444fa86d70db624cc1ec4179961e2ed4b6e817886b75d3c00541778baa16842eb85b902ee195c1ad8c7d0cd22aba1adc3a10e8a2aac1d087450de60d6c37e88a486b71a0c2f497d10bfa29d41d0986b11461c9422e8661074261ac44f927d150a141c2c7876706b517f61d0986b1146214c2bd87270d0624149cb8c3d07620f949bc8d4f0bf91d163b480008de70e84c35889f0eca1d14379838131111bce3798c7e8e8b1b6436d86f5195e502232bc5b90bae17542d0817719ae334c1d0986b113e1d9432b8cd907021bd4c444657987a1d120bbd7d10cae335c1d0986b1146228444f87d50eca05dc3a2c001153d05de428885b02ee2a7a19dc3811c9905de66b83a106fe09bc66a8177072e1d6c66c9889178e006c36d833a82ef09bc66a870127da18b45e3817705e6095cb4b951c8caf195c1d087450ed305f43f18c3d0cd231fa3a2cc3d1562167c2cd8a63238e2a1232bc001155e28843a2948930d6227c3b4865715091da6393857b293a24149cb872307624de41fd844f0e35195e28386570ecf1c1451c4745874261ac44f8385156116862eb8cdb1ad2340c2d08ca10b3a2aca2d0ccdb0e8a1c9c238890515660c642d096a918ad1d8e0008a848e8b000455947319ada208c6c346f38cd22ac2373d21d0dcd1b96620883914bd1a568e18765150e1e6225cc1f50cfd01465028a071e8601444ff86791422281c4fd8595141e1c9c2df83a12a8a2834c3588a10faa1a54501850b0af61b944fb84b90baa282c2af870102762fdc4fc46e5940e165461e8a0e8d2b19e45088a070b7e27ec1d086f330d501465038595141e014434a96a906f61b92391c50b0af6241419685610e0f0c6465346e593f619e450883a1140e164450087071406142c2ca8a0f0b7e4a6c45391c9113e470c39383c9067e15ec1968a0d0e361b94271862d0ca60c0a383c9fb0cf228441d08a070b7e4a6c379c89f0b2a283c50485090e06394c61e89f68cf31c1c3798a050cf24b9c71d47078de6175ca9a8a068de7553450246efa7ee51ca345c2f70d151bb6a4e82b488b32c0422c46e7a9063292371cab30b262aa2349c6e90a5d116622c86928dab09746ef401381c21274009460382aa040430188808da7097c4f08a108d7b29641ce8a428d5b1bdc37a8ca28d4b04ec327469395d60e7457a468b83ea0c9233fc99d0a2519ee18891e88cf3283c50189fb141227e4c148a048cef2c9c16f8cea8ceb321c16f8b0883671c1c29c4003800606ca00bc003002d051e001814681a7000c069466d80064c9a051c0030145098600182608ccb000ca7f4435800610d2240c0030901196e0018d1e8c93000c7fd464580062e3231dc0032de118e6001903a8c67000ca7e45cf8006173a318c0032eb118a600192de8c43000c6a0461d800638a2305c0030c3917ce00197ba8be3000c6464135800604d2266c003099917be00188aa898b000c26245ed80065f922f3c00312ed128600184a0817f000c05f45c9800625aa2d9c0030fb116a600192848b1b000ca7c456380065a42289c003278513ce00195f889df000caf444ed8006) (ReplayFast.packedGroup 6 0x1c00481710eaa0e6c10286a304a20b7c108821f05e608c455e8a9b2dc254dc3858203067e1f5a118c2df06ce5d04600421f83a61d541028211148108162ec82310eaa0ee402d8171000e1adc394829100024e7c0fe93cd043e47d4b5c988f040a16b457e420591a20812148c75507720142118c007001508965ce9319092d05c62ec86b70eae0e6cba4805b000e074caa78729001605c4741821186fe0e6c16f83cb0fe6470c5ce8383179d05c65078a41156e094416f8e6f0bd21a0c4968211157a0f8426f87e7248a0dec55383f514d61184468869907f2152c90798630449001e0b885d30736176435b974f03a61ca402d823108c223441098291080e106c2098699058a0d5c12e86d513461034015857b2dce4bc4003837d15aa2e2c5a2833d170d001e34c8357049e0d743f3885b000e3e1c16f8b3b166a1a74b9b4007800e17b4324987a88271adc11884610e520fe2206c9c106590fe634c825906ad0a462ec86b70462118402d85d30e5262ac0de82c50ac9084ebc8928708420f84109927502924d02118c4cb0bb205c4056850b0522219a0b8c5d307365d3c2ec86b703a6553c39483f905e60f6c02d83f3081a11c44339841080e106c09d842f0daa389c4e381712c4e1a7438482310ec22b543168bf7256e185202dc05500b62b7cc558500881b1ca435b85d907e6132a0b8ccfb167605c45c543f9ae9e1adc1fc939f17bd0fe60e9974f15d2176435b8bcf0e5217ac4a58bd707e62ea434383f487e7118446883f31c4d0fd6273845b1ce10fce0fe825d04b21b744d143db88424e921e2d8630a9608921d7c69906ad0b1634c835704ba0f6a102c3f9279a152c0ff83f3007227041d8832883a7074c3aa83b90736553c35b8729040a00041d78a53314e0f841fa82df0b5e2e6c1e287f7092e0f341bd833f058a08fc943862b083a08942068bf10b26304a206c6990825089612e82250da90f1616f86a310a25ce45f8939f08c21a6461183570d060f121fad54f07e90ebe0e9820500021d541dc839b2a9e0ebc1fac5af15e50ebe2d78b9b067a308cb8883678e120b7c99d861724a6194c1d74205aa9e081452b433dad42203c4a142c5a816002438d42318e12081c19e4225876223a2102c1d32a9e017a0e9d54f1a62553c60e4177ab7623ea0b8c2df02b239bc5d441598d0e139c2bb95f082671f9c45186de81935d3402840c7818e002a061c0c32d39031e2d080c3018e05e4973850b15661c9c2bd8471269a62cc176833f0442576406485d514ea113c35585610d4a28e2064d34d3166092c39384710af64b9c285855f10ce05c433d85b4818f2a7c0618132818b0cfcb5240c3a93a0e54527837b187a1d64005817714420bc454f8ab3074204dc48281790a0e1bfc3b38654815b15ec004408da56a1cba033c3c30019019628d8bbe807f186c26394c8801b0034831402386320cb2006c3671faa00348a081a3035a06bc80d8f152252041401f90e5059a0a9c19b80230f121e843de89712b8e13248878f7f21860c84000805080470d9c7ea800d228206b40d1901b035e44a4011803f21ca019489e8f15054e0244ae880c901b61f8424a98c12275019619b8f15054e14dc0aa853f027e44cc3d287a30f821e2cae880610fc2083c89d86112d1d00fe011853706ce3f5400691410346406c08281af225206b478a804f0ba201640338b89011a00dc0e98265018e07740eb82d31b1a430c215803f226614fc89e816d1a5a0194044913b1d32123a046c5d1001a45040d781ad0409019e2e88219001a45040d181af04ca019a032c09108a2113489d912f00ca0f4c9b04067801a45040d791290ba2087c95f8458804700348a081a3203606b478a809106ce3f5408281af2252008c89e80790f461e2c033913b0fc20194b0395d1018644cc8728295092a0fd400691410346406c1b38fd5020a008c89e80790f461e2c0d68f1500ce44ec3f081af22520244b0390e52ba20a548a194232906430a033c00d2282068c80d8023084e44f2011c3671faa00348a081a3035e44a40d68f150ba205b4062802301f20232011c00d2282068c0d680c520360d9c7ea85d12276008c02d85511fe2485c7588067225e11cc8a286e480cf15443fa8bbf0f1225247bf4023801a45040d6913b0fc20d9c7ea81a3203604140d791291e2a37e489982c5081a10c405688790f463dfc4b888af221d00361b38fd50ba2008c89e816d00ce406c0068f1500aa03ac4ed81e9011244ec899844d0a8244bc88987fb107e10b2006c023227a05b41b38fd50ba2003429b8541226607a407c94af0015003605e8067004644f400680c588a2113422382c4801b019c80d8023227a17440628ff12cd23ac489d849f0019031603383671faa406c082805b00da44cc25180ad0f4614ec96a910e815b1e2c406963900ca1e34758913b11aa44ba033c023227a05b42e8819f1e2a02b489d849f018a3dfcb5594810a2e1f8c2ef912f001610dc29b857900ce57d4758913300b657ea062c19f1e2a02b489d849f0fc206848948023227a05b41b38fd50ba20544080891d2266016c22381e91fe23ac4b1c87890f2a1e840a089710a6e443c8f180530a2e596a056c1a12252067c78a8023227a05b41b38fd50ba203e4228808da4ea022487282cd054e11ba011c3671faa14f4118901b033e))))) (q (q (q (ReplayFast.packedGroup 6 0x292c61e8a9b146a16ac4af85a70dca2a548e38a808c2b228cb648a3485a30b4430c86170dc90b463938a350c2a216c54b888504062144a7486e510361a7c2c68a7109c61714c0d864b05a2194c328868305b2227c2548a95238602f4166839b0766292c9258d4506f65f2450e4615952e18b43178a950c2e1b9498586148c331c9c39d858d1c4628d46bd929511421f54b548397143a19ac4aa46178b262a4230aca810b222a422cec59d1551180e1b28a428b3b180c2ce98b90c07000454745ffa8163d522ccc599151d08161028ef8839f073c0e480eb01b117b628782fd065917ae3718a6c8ba33e8c0ca8ecc86f30004552436f86de0de2256c6a72e3a093c25645b584e653622d0c27307a90fce05b83f28b1f287c526980d1105033e35d80ce87130e24ae6425984b25bfa148c2912fc115e63ac873687fb00046e4417982f20ff452e4577987a00022bac17913e615ce5418001072e163ca4e8c948abf0e041cf82df0ab21fcc1e5455987021a52186c2f107420df4c4a830c81c7417c0718e96822f0bc41be81168a9f1634028435d85e60d722a5c21f07c50886285934d04422412206c7592a650096012840c8973009425c453d804a1b5229dc0250cfd00560128014800b009400244bd804a12f228cc02511d9141e01287dc8a0b009432041f9804a07e220bc025082d0aa601282a88a0300943f644c7804a2b42253c0251871128e012854a892f009473f448f804a23a2237c0250c39033601280cc8533009414c445f804a1a0222dc0251fe1113e012891e808b00940224437804a350a217c02513ad10b601289c0884f00944df441d804a57ea209c0252ce1102601289b6880700944da43f5804a259a1f9c025135d0f1601289a6875f00944d1438f804a26721bcc02513250d16012898a858b009443a4291804a261a10fc0251305084601289808073009401c4089804a0222102c5e31ded061e7698e9481330f5447d407380e6411c25340738a9e3ed2037c50b003501b6ba4800100da0edcb7b406d8eb2001c0398759000e01b40378099161219d44dd8bb081331d64003806d00de346c2d78c7b0f9a2eb2039c07317e901be3e783b9076e0e6c3588759000e0004137806f00e6061c0368099044a248c581418795ba0e3c5d84099a3ba1fc41e585af0ce901ce2d78bf880df31fc5fa8b05175a5adc63c406d871a0dfc5fc402580e60094037806d139d01be037802480e730f4000802480e302fc193406f8b5e0de2036c597137101661ca837680af1a7c04c40559f9643ec29f9100804f1a0cc0c402580de01b40e88025040a52744704025830e22f41bd802507360814470806f00da0164013805500ae01c403988b705e60e5c2ff813106a60d0486d821f11ca0eec108870504ae228444f87d523862fdc370835d283a196432f825502e6071c2dc88dd0a320b64bf788c50522480432e88da8523232c3d588ff12de232210fc025314e0ee446d88e300a1084645b88e52d9223720c3c205072a2382012c211004e009422f81872f9d0846102954311c1081646b8595119d05f6350980482e31d6404e8403001102763ac871880bb1d6438a405bb096001e003805d013a492404e81712e9e0174003954f02fa016c2fa859b15b62ffa0becc930b4e335a02dc09d00ba30ec0b8974f00ba047c35b85d911a2118404e954f02e24d6c2e9839b2e9e017400387290426016c1f986ad1842328c68282f304a2141c0be409d80ba001c04e8cfe82fb1aa438482072c3a4fa420387c92efd05c602e80072a9e176435b87290eaa016c1dc820507c25b740be8b3d184e2f8c6678cad19fe342c39282f30e1614142f485a50df621fc62d87e508c22344af8924507f205c45c7837b078905f602e80072a9e05f402e875507720814b6e800715b6084458d8bc12d6e3322108c05d0eaa0ee410296dd000e48ac28286ad0c9908163aa83b900ba001caa78205167a309c4f789eb17c6333c6888cad199a503428282070d5217ac1798725248a238c34787e70fca0d141a382dd10b621fc99d86190df61024a2042058eaa0ee402e80072a9e05f410882050b4e3302108c381176e32a458896b7248a238c65187e70682216cbe38b62840b1bdc282864d245505f65ff85a7183501762ec86b72e8e001c02e8cff000e01745f18b3d2a9e309c5608b9d23ba1fc41bf96950796165c33b405daa9e001c02e8c112a9e001c02e85951835017600386b70e5205f479482052d6e0844230859500ba337a108c5ab16b508160038bcd000e074e2ca8f2882fb001c50685af165d017634883fb100e173c24840078bb21adc0e980070d0a0e0402e82052eba1d5c1cd821115c22cac58f82f30dea4e6c0be8a068423176435b975d03a6001ca87820585be08120b8c461075d01760b882d90bb201741dc80d71aca4b0c941978c80bb05c416f80070bb2016c02e82df2a1d01762ec86b70e5201741f9800a840b0e0434287250d4609441cf820482e3001c0e983810d0a1c942ec86b70eae0e6c0b886a304a20816102872f0dae1b6c32b8799017a1f9c42886612e9a115c937420584a21a8c3928895111a1f2c42891dd05565d3437080bd09b65c1a0b8c1d3000e0e042ec86b70eae0e6cba483cb07021a143fb87f310a2470c3b2872f0db60d7402e811f0cb21f42003c1d30d6e) (q (ReplayFast.packedGroup 6 0x4c22889cd01f2067481081090aaa057c117917f034e161c68b916922e6452c1ad844f23fe55ac8c090ef065e184c5e54013833a4084084855522e614dc117917f22f210c424d81a51e42004c420855a8213057c0a6819d20420e0c75e808f02123e443c080ff045e45fc0d281a706e63c8406e808d013a17042dd8180870703c40af81d0845f06a48414035a29608bc01a90ce86b70f040064347ad1251a4a704345ac661a6423e826d09e613bc97f42dd843e5cfa01ad14b1c2608a4119823721de447c8c0860b006a0b7209fc1ab033e45a48108337027e1efc45c41e9888e37c42aa8fe10a6e05b41a2917f1c2610740f48ebd01f203ac8bc8f21093e58e43c487a1110217247c84345888e15446f8433d86424e4a19dc4171e161634ac342f985f20c9216ed803291a182c17c812d064d0b6e219843922e60f5c8b64015830606ec00a420d88a613d404441f984820d120eec4511be1076629b8046818f0f5cb2986012cca187c0ee935f06ad02fe3c99442813f08ec1a24075889a113cb3d8245006e076422d84e92c1101be18c84ec805b00b404680012e9e39f4a918b30805b00b403a806f183602340008bd5173a1f9c42d80bf05b60b744e289c917aa39f467f809f19f2238c38496b7267634dc1a38d5a813f39f467f8bd504de027a05fcbd50d1e33e44a3875904de33fc04fd6b719e501d6046838d06fe02fc25c8c1a805b0234000802d00ea027c1c68759017f0dec0468001277a307203ac08d000200b403a8b990972144c5eb850b08422f1a03ac5d7011a0004016809f00da1254ba783a300de01d43588e7d05be1a8c60e868504de305c37a93372652086c44a833f0092214426f86992a1a093c31686250ec61b9a037c08d000212e4037851280eb0e8c03a8a52813f251c565976f14a62e641cd807586ce0cf431693ed182d00b6046802d06fe01d48ee87f1073e0b7c1e3833f02e101d69228383178d00b60468075005a0e0c66c402d86fe0b7c1cf82510fce1f2c016820317ae1f3467d86b12dc2027a03ac00704a21c94351808d0d0a0e1c03a87e72576214444c98890dae1b6c625866105be126432b4075811a0e1c1aa974f0e52491403a84712d361bdc10689f5178d023605f80c7155e1a140fc8a4f011a0cec028800714ea0f6454f433b86b602360fc8a4f155e02fc559808d14720eac6418d3a811b28e45578ab3018e02340fc8a4f017e622c44f876507262aac19d888b2d350e4e5578ab303f2293cc4588a10e0a0bcc05f871f0bd21bd443f8589153d02360fc8a4f0726014451082f1017e1be40639779155e1a141cf808c87270d6c05f8a210df207e40639779149e2accbc18a3883f30e4c5598aaf017e07e406382f50e56002c238801a87270edc05f96f7144228e4557836500a20e4c9fe44218b365a6a1f7d6f32ee90f9e35585c509510f6e75281bb11f50d8624b82570d3213a414580b903f60222168c3fb11f907e60d88a20815702ac2368996815702ac34b87390e661d6439680bf1eaa1a840fc834b0186228c40d88512a5e6144a74840700a218b41b082d10b2662bc9d08aa286c31cb405f87270e46164c2d2857286971a5c39987590dc5095631785388157261453e80ab14fe3cbc3ac81f908da616a055c98514fa07e4343869f0186228c45088510faa5d3436480510c5a02ac53c86b50c4a28c4101989f187a2862055c98514fa52741ca8a470742261453e81f90186228c40a868710a21a7c36786c90c5a1a5cc0c8a77293a0e54523837b27da286431a82e305c2229c8e4889f2386230c4608d450cbe095423c80ab0efa1dc41a583c8842716ec53941f988da296a0d8d4a3111a1d948da81f8818707e48e196c90d3e084c51683a1253a06c402885592be2290450980c30b7e18520d8c69f2d92084c51683a124c63afc0d8836108be28c21b0d6c9042628b41d0861684275b240fc8765042601441d996f71426528caa18a4084275b241b0869f074e0b7ca0281b10b72084c51883db0d66502c21085a9147618b44338a2f07ce28ca109d4052d92172c51b41f9ad921a7c39d887104260d840fc8051074e0b7ca0281b10c9618b42ff41f9ad920fbc1b0825b042621c440b81f90e0228f434f83b308be28dc518845d0b9612942548407017a4e84344862d095507e6395869f24c61cf41cd875d146e172c518858d24ba07e416c8e0d0d9d0fbe2fe83ee8c2f61b451b45fd8bfa1f1cb6482090c2e28b4943845f040600b4028421384265b2434f8209253a28dc2df8a388c2f1a7c0d843efad9218541f796c90b9628c21f7c20930d5084eb64869f0c2a4cac51a84db2d92185442b82132f1e617c0288a3108be035c3578a3d30c20fba109d6c909b61c0451e82131462138c51c42138baa108422f96bf04251856b648a368bfb5b241b0ca352f7e28da05fc0c715610276549809d06c22a6a04ec0bf153a2a64724809d00a1169e2768534817f02fc54c451595362a4c1b0c595152102fe05f8a4b143a0e841be85fd14690b461688614818b1adc2d4409d9cfa28740048361013a031452541ef86e6005205fc5a72dee0e6c05f88a303dd02fe42885a72dee0ecc2d389e3152a1a0cb7c83912dee0bd4395873b00a25b8c46f81a1030606143168a970a26145410881f523a202fc1ac45158a261454a9045a79526) (ReplayFast.packedGroup 6 0x45fc21e908300263f847c88101007a0cfc01a8375011d00fe0098fe100763e44080815101ce00848bd80131fc2027c29f91730a6e01d403491790bc245fc21e803b1f22054401e804f1c261e5c95580c722961e0c1148233046e433c877911f2302075c30f81e7007e09e490982af06ad031e0098fe1009e00ec7c8803d02a200848bd806922f210f43cb92ab013e14fc8b9853721064b5c0068235044e05ea04fc02122f6004c7f0803b1f22040404f87910f3a01e204fc0131fc200ec7c881510202039a034c075004245ec06a908300d2133c8b9406980d200848bd80131fc200ec7c88151009e10cc29f809f023a420c07c80c722da13dc2369573299d01a6010917b00763e4428f8013004245ec7f0810922e614fc24a803b1f2201a484180f902a2013c08e80c722da55fc3c6411d807a505a084c075004245ec25a80d480d301d4010917b00763e440098fe10ad615bc03490b8816300848bd8075016203562ee917e818f112c111803502d60222058c1ad210501d603a81d90119023e0d7916880eb0234010917b00263f8401d8f91020205440348075011e088c04f857110561e4c093830123d6420a04fc02122f600ec49f408f811a01a4010917b00263f8401d8f9102a200f44224075811a01a4010917b00263f8401d8f9102a200f402794db229600848bd80131fc200ec7c88151006a45b4bbb8571105220ac3ce87930a9a0d0ca784069804245ec0098fe100763e44080815100d210f421c844108660b6c8bc916d230245cc3078519229601d40a187a50fbe023c99a834c811f45640cd407580263f847098333018e43ba010c0131fc203548bf8021204201d4047917900763e440808151210604240008125217244643c887970a824bac3ce9173088e02c48a58971066645a487781ab013e055c790410980263f8406a917f00ea023c8bc803b1f220c042f285570f221e5c29b85410f3a45ccae384470162452c38b833302a9008606a917f00ea023c8bc803b1f22004c7f09083033e0684790916901c224748b98447023a000418085e50f221e5c3ce80210211047601d8f9100263f84047917900ea03548bf9083033e3c84070891d22e6111c0d091690202054409291190f2e0cc4084c0b12295035606a9083204201d4047917900763e4408494ad0f01042681080131fc200ec7c8810102a2049488c879125d61ea40d681af1e4245a40488109075205fa084c0e12ba1039e0928475024d01d601d8f9100ea113408e40758a2e023c8bc80131fc200ec7c8810102a200f402790831be214dc0a087a50f461f7c058914b00ea0104877809f001a039c11992ab086245cc40181e88163004c7f0803b1f22054401e804f058a1c4c006918101ce10fc6d440758602004c7f0803b1f22054401e804f22964cd40fc800d01ce08cc9558293087e45b403a9180811f420c05881092042004c7f0803b1f22054409f9169035606bc790917f0122161c6b9981722e614dc047413f88a203e40b6808900263f8401d8f9102a20534002897b094627a400690ef219e144409f8f20829b004c7f0803b1f22452c368933504820d6a084c03b032502c601d8109210605348b687d91d7a1cdc058853700263f8401d8f91020205440c0846d02821e7c3bd879b033e3c820c0c53700263f8401d8f910996145c85c414d816214dc01d8f9100263f8429190b8823b148c8b640b18076042439b80b0821359a430740b1816203560d19082816345fc0098fe1016245cc2a08514816300ec841808f88a205b407c81dd011243e47a084b70a4e141c05a8d2e8077420c084808f210602c4810811d01b603dc07580f1001a3c8475e803b029a45ec21e8181092a12748b9939d22da03543cf877b2bf9035604780b12042047406d908301ee00340758f2101e23af401d814d22f610f40c08495010212748b98423006e004c7f0807f020a01e406a95d12a060a5410c90ee81ab420c08e80f11d7a023c058902101b603dc00680eb1e4200ec0a6917b087a060424a849d22e64e748b684730102108c1e888ef0f121e1c400877b01aa58fc2b480468303004c7f08105288e1e243d0968b2bc608d4113917302f746040aad20521dd053605890212106047407580f111de3af4790808109b6023c6f88bbf0a2e45b476294df0322125424e8aed22e60f44b1b411d9b82420a058d083034645fc2ef800b011f420c08e808f01625aac0a68ebd0a2e004c7f0917b02aa45b429b81a3033e45fc790810901ba178424f817a829b60d40d0876c823b4084047916d016245ec28e808f22da004c7f08105016245ec21c81550a6e59fa058c737011e420c058810983d645e2058c99709b652b4245408f9c26023c29585c8811f004c047917f22f614dc8418fe12b663af43da902130825aaa047c0b11d7a45ec29b9083029a004c7f08105011e01e43d1878b210605940d681af1e4245a406e8dcf2c0e0a84877911f01ee08ec93a9155089645ccb029178816345ec8418e130212047405885170762539a058c5372106004c7f080b1029b068c810411d880a17547004109887a23548bc4013a10608bc8bf801322f2042424f81a51e4104260ce9021002645e4117917f021214dc0d28f2101c2511c3c787ef0ab5004e0f5822f021206740098f91204245ec8bf8587023a147c9eb85748027))) (q (ReplayFast.packedGroup 6 0x37c82f804504ee0264858903909921eec3d880892d12425a044d03909921f0c40987bb0f62012c77d80df20be011413f80db008a13e424a844b090640e40258efb01be417c04c80631b660224918909f3146103c1e8860907fd0226324961f0bea07b2002c00520de038c14a804b1df6037c82f804500c2036c04486bb057a13e48459097065e083c3e18863008a026485880e7020900160258efb01be417c0228db30076012c77d80df20be038c14a8045013242c406d86bb0d7209ec072909f09f2425c00294e103aa041613b9038800b1f0c40984110a6e00141ac40e58d76036c0ba40e38132036cc518089096e05d2044c04b1df6037c82f80451b6600ea02ec32f02c241bc12380888097012c04c82c13145012e0228db300ba012c07292ff0966038c10940e580ba011404a80db1b66082c02e80451b6619f43e2404b8096038e0228db30689012e02280950406026482f80e32116039497f8121036e12540de909f200e3eec082804b215605bc4ed824320720b8c0f540e580ba011404a80db1b660b0c10540e3a0be0a6c02e8045012a080c04c80e30242189c1718b3881c70e6c101969880bb01146d986630ce600f415f86b520be0b8ca8340459d2e039485280e3013207cc02280072e925292022c7593092017472b804483e73a5c3b480e5214a038c48486970e721a5c6d9826b072e0e5427994bb000256440cd908a82c30cdc1978fbb02c241ba04cc1f31df6037c82f80991b660cea0fcc2b9007507ce04c845301b636cc0f980e304124bfc25f84b3014641fc111821903f210dc77f4223849634820fccdb303e6038c04c820925fe12fc25980a320fe173c81c80950242427c22980db23ce07ec0fc8fbb043237cc21b90ab25023d8a10cc1f301c6026410492ff097e36cc259821381463482104c0db013207cc0718257012a36cc104820b87aa02ea104c453097e51d20f9c0991b6607cc34c820909e6561a0f9cdb3013207cc104c257041107ce27d84b3097e0a7c12484531c4e124c15b8416813336cc8528eb301c2039474b820b0576422c13d907f03e63acc07082bf04f609fc13b82b3012a036c0f380352b9e0264000808c841742940728e971d66092492642098492080606d82ea83f70c2c1828f6302ce41ba0fcd07f037a058484581f3877a41ba0f5c0df1df60b6407180951d6607ac9b3909683d7412c85885fb00c6018431e968883d319cc331831d051d079e0f390a501ca3a5a0f3c1e71d66091c92640e1a14a038477d41e7a14a3acc0708efb056e412c15d908b01ca3a5c04a82b3057e36cc14a8061060242cc13b864904fe40e466581d50f5e1ee4264820b066e18447dd870f3146130c8d983dd085a1222038c71100e1077653d808c83b33c6476d83091e05075e2e08212834b28ec5e885971791067e0618ab4829b0e640a6419b8d7a0e94104419580a2097c1d18a42831b3e5c18590d483030b34163805082ff0004014417b8322063473541718d32266a057c00d08020f0485b4097aace0802007c00f2862067c078825b2c5607ccb7b80972f724f1417e800100a2559c01c846f0ef206740b880c50d621bc4a5695bb100602bc21484e1290d05c607894ad25aa02bc1fe88b5053a151c78883c31e31055e1228412801f096c00784fc82ab422492b908a82a32b1452b88871481050e0a18c730b7631aa0a1c5c10b7a32da0a0caa90b3229b2099d30b07f61a44950849108a651d2096c8071541049e43286991772049c12e853d025a131a093c69917720a2c14781fb016e02e4108842e8053287c0468155011a287c0148595145100a6513808d028202ac50b96a906f61c9c50c84e3027e28540938a2b143e172c22e86ab07421d0c5b28133113e284c40e885123861c141799245094a5a5c028840730361c8c3168a1d274200a4512413faa8604fa0a0c08d02822854aa181428283289c0938a2b143e02340a88a290186227c8e186970e720dec2c98727142e163402892451425049e50f81410eb2049a0a6c8ad002505060a09847143105060468a132c9601440a08a1d0b82289c27186a102ae28940a6845d143d055e0288a27257e0edc50a82df0abe0034514858b02e1053620587ad0e7d050e0a68a288283289c0a88a290282050c05592e7142d05562c88a1a82a302340a6c595143d050eaf681418eb204fe50f812794521654046411d8b22023208dca6b01562b02089c62b2d661892084c3a306cd03ce2308480807703cc01d4101847219e2007c72b001d039e21d811a81bb128421a402d805a002a06ac72b0bd9031e3498486817f028c434406b80fe01aa058c4430c71027e3958632812316042c18088811f56dc9a6956c80f3044cabe40758a623532034cec1032a3e5a027c42d004a11c432d838e807f142c246403d89e64bfa01ac455084d004e841803501b6384c01e8f2101c2037406f91791d7a447c009803b2b760f3a01dc5ef04da0f52009c03500c600848bd80131fc200ec7c8810102a245fc1b680790f4e20c42ee86f2807b00848bd80131fc200ec7c88101033e40840d6836d00f202fc3cf4035806a452c03a802122f600fc2b4806922f217848bf908301623c840098fe100763e4408092d7001a068c0d78079204245a43d1809105425e5201ac03b004200fcbbb807522f615a403491790bc2) (q (ReplayFast.packedGroup 6 0x18842bb808d09ce2daa043d49d072a54cc39383010c421c44206857700a22b2402c808705be0eec15840878aee52741ca80510e4e00ec2068dc904f609ac04385db019e026404d80f310ed0266028808d08da026202cc03b081a372402c40cf80a200ec2068dc9011a227404d809981323b1a04dc09b14d902660ac85931499021ea4e840d0aee0e540288ac92a661c9c18086210e2200ec6e483bb18a101e6120948680af54cc2bb869700f21ce401d82d9187a00a4386840d1b92023434b837b072a09ec13a809d0c1202642ce870310d61a7c03195eb11461a0c42880572e72136c1348a2e80f315dca9987110e4e30f4014803b23c61c342068dc900f23484642837b072a027404c8dd52bee63042c683ba80f3103401d85db2a661c9c2e4808723c61c342bb86970e72550c1bd809d013201d403c82572fc21aecbf784c10c76188c126821c80f354cc01d91e30e4e172434b840d0e72550c2bb809d06f6026403a95f70e223724046805105be01e481b814109ce026e08b8a4480f3550c34b8739081a00ec2ed8727099a0eec01d872701b2071203ac40d0076176ca9987110aee1c9c2c68051033603641dd82df038a133415840599586045c52a404b8e4e11ec72b85a6807701d406780e12a8630f4000808d00b21c9c49e80e3167e527402583bb035e070c14a803b0e361124b4182a3240209ecac2804d830e1d7c102403b80ea0384aa1804b07760a540e181af293a033c0718b3f00f2016461e893d1b221c9c4e18001011a14dc34b805327ca480c21280b51c460d4c235814f08da1ccc102870f009a27c4bf3803b1d461b1407f912d1d5a08d40c3828101363dbc3b9877126220b943c486c72ba23e9a025c0cf00ea03840718b3f2a8630f4000819b011a012c6fb805324063a92025d49d06f6033c03a80e101c62cfc03c9543187a00040cd8059127a05fc04686970e4e1c6c2249683054654dc30d8643290e0394025867d04ae14f41398051021a4f5c158957505be1244763404b81c2550c61e80010336016449e8d91019e023434b872729ea0d5c146846b08fa4bfc04d8ea506be382c13085e30b3a012c28f8f9281cb09acac28ea51abe52d2071c07900b21bc434b80e30ac101e60709543187a00040cd8075019e05fc04680590296329c0e085530352589c4d9805327ca13fc752407581c2550c61e817f000201643788697026e01e42ae856523be146c0b1814b0e6e589c0f0819b0e2201d424b83ba80f301e434b80592872038e28d873880f330f409b800101c2033c7aa9543011a05fc02c814b28fe589c49e819b01c6106403c8df7034e314203cc0e12a8630f4000819b00b201e4067808d1cf623ec1dd81bd2b0a4802071c42505aa05da067c0cf187a175409b80e12a8605fc00080590de2038c2ae85650a36052c39b96270da60eec388807481c730f407080cf0baa550c02c841501c650e42bf872713860eec5c888031b25038e20a841b019e1754070954300b230f434b872702960524b13853d13860eec26181cb100652d420e828c819f1754aa18c3d0002023402c97e11b22527428d83af245e50e40ef84af0292033c0e888fa81c361642eb8c3d0002023402c86970eb23cbc2bc847f0a36014c6cb8175245d0166206872708e230f4000817f01c215d437f8aa5187a00040bf8727065a140c5548721018628dc450889f074a0d0438282ef0faa394c4a68339149a2a8410180591a12038a070cc3d000203842ce40e3830a0e3a070cc3d0002550c0cd811d0316012a02cc25b00b1013eb7c81850a7500be01b802f009d037e188871881b729fc55f840b1539000ea29800281b3058c31940c180b62b0a04ccac314aa171c545409594b2024e7378a42811357ac51640638e4e0e5c1ca800102fe02340cf8a51113e0e848e195f1283a351402886530cbe024c12980630b1a29942c98aa080c7067c45087d51146214440d808d0d3e29dc2e284e302fa606c1f384a505c603043c481a50f7a5384c4f406184c214d202ec167269d012e0148a49103228ca022c16b0e3100f61d087eb283900eebf393a1042e107a00fc6b927ea007a00cc6b924b5001600280451d6609dc022800501c20254759809900c6036c6d9903904f658cc13f826d20fe0064837830502fe0be419282f7085a3f3410f83d1209613bc66580d90f5e12542618809213e628c2074019808a00140708eb304f641fc13696332072026485881e7048e05fc00081fb0616479c7b19207027204c4b54930b07ee043484b83770bf65802002c0450032198c6d9804b0ce600f477d80df20be0014825823b0401006602580052096011404c90b100c6018406d8db30076417c06f8efb012a58cc09080d926ce11b4242847d07f2168484f8495212e17c483f83d320720fac00c85fb100a202c3db840f03e2184418296d920dd012e002904b008a36cc12b804b1df6037c0fc905e80970b241ea9632800b022404c804500963bec06f905f04ee40e40ea90b101b6001484582a700ba1114225909f068e425a002cdb3008a012c77d80df20be09ec136827f216600141ea87491e1d00160258efb01be417c00286ee8113012c77d80df20be01140028089054e422c13d907f1b66026413b903901b6532c837830504fe09b44a88611314616cc85983d50e920daa044c04b1df6) (ReplayFast.packedGroup 6 0x2b02060c005182502ce0028d02813700145624099800a2ba204ac0051839024e0028b30811300145844087800a333a03ac0051679018e0028c5e80c3001462d4059800a2fc202bc00519c1012e0028ab6807b05ec7a881971d0100ee6cd81911a79009e0dc8de2800f001412b845f06560e84003802717be0bcc3828c0f1146228442887d50d921b3c31682d931965f6cbf74027800a095c22f832b000e1c0494488a3114221443ea80270d921b3c31682d927da5fbc0d2820305e65fe4c65401584220092002d543000900461bf8224800b30f401d8005081a1a5c1fe817f0002014402c82df0d461ce41bd801101122962008c11701250016002872700220ecc3f4803d00960e5c02993e504ae1a5c2018057051a00549bf4057809600f44278015800a00441d994d7034200ec00580150e4e046447d82911cad012e00883b3000a1a5c39386310fd20af4a014011802a00f4206803b00960e5c1ca83fd002200048598711010d012e00a803d000a00ec34b87270232012cb8c940325ae1994563404b80761034002818f007a1c9c34b873502320a44615871100160054b7b800100a637dc9f2866509fe07340aa8111077e417c85282bf08de077200ac005081a00ec2ed97e108ce015c1ca8014807b1a5c39c8295000a103401d86970e4e0e5c1ca83fd02fe000401e827b04ea015c02581b7057a17cc085806280970e5401e805704ea09ec1cb800102fe103401d83fd00960a5403082bf039a329c031cd9d0ebe0762030c005081a1a5c39385f30216066c6284057800a103401d86970e4e176c35d8630807b001412b840d00761a5c393803d0bb613140dd97f4807b00141ca839702fe103401d83fd0096321402b839b0002027414b81730d2e1c9c318832d0d361ad435d8503085603ec84f80db007a29346688a4680af0e541cb80050e4e270a025d49d072e0e54008c001002205fa019c35125ae1074a0140058aee01d4aa18005002300cc180803b081a372400595bb0e4e012c2c685db0252004453f8ac31bee290c271834122b5004601d809d060210346e4872703361c0c3a088a10022142402b811d145a28cc69181a505a20fec030404b807610346e480510096045c5168057b086134a025c40d00a22b2452c837d2be247743f891d3148500ceaa1840d00662aa452683a1002100ce01d840d0016066c7278593148a0e2440c8a2e80232aa45268a3706fa2062002c40d0076015c03a830107fa15dc046801100660e6c00285db00960254aa1809d0e061d04450889f0faa470c04c805104ae5f842348063149a2a9451b837d0d3e627ca1795ea80c71f5401d809d0e06023434b85090b2616445228a6902f228bc69184c7253e627c39c836300c50266180809b0b26163a04ac40d007600142ed80330e4e1634091404b800a15dc03a86970e72103401d85db0e4e0e54060804b00a216342f54005aa8600ec2bb809d00660e6c008808d081a01d418083fd00ae001480390ab1ec6040c2b4856d0ad604943cb877f2b7a3a5c04a87f30fe2470c8da8099281e296204cc08d081a00ec18083fd06fa621c47d9127151d0256002809506fa41fc1e48281061240e204ac8bb14aa57041708349079900ce2bb80570bf200cc043c08d1cf610340cd40338bf215dc03a8057006604ec0df840d0076176c04686970e4e021c02897e10b1a1aecbfa84b105d218ec026408780760274206830107fa2b2402c804b0e061d0408b88a10faa2fdc516404b85be103404a4033881a00ec2ed85f90aee01d418083fd0d2e1c9c0e28dc3017a1314028824f1592016416f82ab0f8e1f2c8e188a32be2501452c40118d2e1ce403a8301194e103401d86970096176c01984bb0962051c0084033881a00ec025839500ea0c046538577011a015c0198dc30da63a92019c40d0076176c04683010e4e070c04382952fc21634026846708d213040f18267006600e42a4810d021e59e410e4087881a0eea025c3950aee023402b88fb00ea0c0465381c9038e015c20683bb01ae021c72b84f7009604e203ac57700e9021e206869707760b2c0a340578aee015c03acc3d0051015e01d840d0aee37240468567293a0e5404e805700ea139c074834a80eb3aac0464057a93a0e541bd80572a661c342bb807514d24c2c067407580ea079401d8577293a0e5404e840d01c6021c36c8509155229341868341146d021e2bb803b293a0e5404e80e300ea0a0413a80572a661c342068dc9011a159c043806303fa4c2c048809b14da2984522805107422d9441397210a8a13dc09d97e109622e42043c03b013a038c2068dc9011a1c9c04380e11a465db40284087811a10345268a59016628b203ac03b0aee52741ca809d2a660dec39383010c42015c2c085830e1a10346e4808d0ace1a5c304808704ae125c1468099019e036403180e301c229142c68075017263046ea40e3881a1c0c6f54063881a018c55c40e185e21c942f486fd129a1ddc4508827308a150c53684070b1a4e8406d40d98aee54cca4e837b072a1c3434b86090132033c02b85830b02021c24b8257051a00ec04e8727060218842068dc90a0614242998a6111aa01d46ea40cf807602742068ac3154a295455a8703033614246e240998aee023475580570b0254cc2c18087092e1a5c12b828d08da435c18087110e4e)))) (q (q (ReplayFast.packedGroup 6 0x3e5a034d2390085019eada908e80870dec021806700e200040348321051101c6033804306f601c403e406780865e24847404380ce454a007c043001d01fe29e84e880c30a0c0024033826a1c62010d66902da00cc38880610a3615f40108df7058a5dbc1a784a307ea107407580a505121164a41832100d20602030c00b0e261c447c6933d058a022c04086e500fe050c019833f00c252b404e8c5d0b86245c5d3409d801a05b42b382df1b9a027457f8501062e30dc2e091af035a068c6ae409d801a1c0c2e188471e62138c36381ad07de3cea030c00d005e0efc1388060810305b4040807f0e221c4c99e82c5013a050c01992d5295a001407580a508b242da04ec7110e2600cc04e94ad10060aa432285251d8902760f7850d0a2637da045c16d01020274045807f02861c443898033267a0b14138880325aa52b4a5e80eb26f63c1c0ca409d8e221c4c04e408b8e221c4c045809d9f1a2c54a5694bd0c4648848a2408b80fe022ca568876812f03fc0a080ce8117541c3888713254a30ac2ed8e4505fe43a40a1816d295a2df4040d1e303a101fe3888f2b00661d4c0d1871302da56ec4019239295a1614154800503d20002019c03300fe1c4438980210a3652b40a192d501f203dcb1091e3035e002c0d092f902a206245be8f311d8d01fe03f8033035605b4388871307c2584c01082c512f652b442780f9035e1acc7c784d480ff00cc0d587110042146c0d792d5010203e4b1084d10cde4dc2019c71125aa37dc1bd816d01020684019872b05ea0cb41bb83c506de1612019c1af011603c407b80f906f606ac566930109aa1c4c6fb837b01ee03c41448313159a01fc04081ab077600ccbf48667020213641ef866d0845022e07880f706f62b343a7408584860cf203ec097000901c6b7b800480bf00bc009404f831a004a01cc001000900be01c838b071a0e041bd813f1caa5bdc02f837106ee068401783b70e5637241ac8071216500be017804e80bf096c01cc38d0009005634286830095001e34c8bb907e600e2002c005022e0234050805f000e0274079974f00a2033c16f805b01b603a4271845d1cde01f4014804b27da09bc316810901c1001e050800500be023402d80f3000e005438580e8800f033c29b80090e36001c0744015819e046c387801480fb17a43418e70802b036c35084e30b8214dc00487290a1211742c880e30e3618b40d980e10d624ecc02585e90d0639c4364805110e60f8c691895508c6119401482170029001e02d80db011a033c38584e30b82046c19f870f01e6142422e859101c64c2c02585e90d06095473880e100a21ac41dc805b02361a64385839d05e6033c04680db09c6170429b87290e4a012c2f4868304aa39c407080512e1e188c0658257040602c40ba9693231a17dc8c14005811a028402f8005019e022c00385d7013a002438c871501d20cfc1a782f3073a1c2c2ec964b0236036c02886990d42094416f82310fae0034070820327ee5334358826f12aa044c24983d72ac1001e0a5805e800b017c0a580a101d20284046809b00be0e8417980050e06170c3a088a10faa228c428885b019e001c03e84db09c6036c23080850c5a0324070826f00961a0cb7187b300a20b6412b80d72fde1e144b240c9821221ec02884071bb9021638b93ed067e012c63782032c26038446f862f00a2392c2c6407d85e60e8438185c30e8222843ea88a310b601f406d80850c5a1c5c9f6833f009631bc2f4868330d2080c18780e12fce0142042c5c30606279434180e104de012a03ec3a10e82228c428807d0e2a1c64316824b06a2192c10682df1c7e153a03ec567108d001e06c859301e5001604680a10136017c04e80cf0186228c428807d01d2001406c811b0292139c00380c880fb021403e857f09790016050809b00be027406780c311461f2c072871908ee15f41b0805107760b7c00284e5001a05cc05e94b50c0d0396050808d0136017c1d082f3013a033c34f8301067e193c09d882301ca0eec0958731063e0d84add8db882570884071859101e5039670f8f97062a11c42b140a1811a028402f80e502620e042ca90c500360e84061812b113d0396072801a82571d941c2812a81cb04c402f838100b61654539855f0d42138c028974f013a00240eb80e5102e1d94981812ba66e00a48e38aa081cb1ca435c83e308ca115c1dc8257094a12a4203840b017a2a8c16b80cb042e5d4c282821f0256131a02fc08d00be03920b5c3fb09ae0334296401f803e2b3204bccb5012d058e1db96f7000100be3958391005d05861c8802882b322a48ed405997d601642ca8bec82ab03dca6641519856002405341439b82050c29580f901e2122c0984143a3c63702053c14319ae029c660414f8e32146438a414da96212f203ac0750b2a2c9207dc38d06fe03ea002c00502a1052e002814c8237001408d4149800a38320a3c0050edd05060028ba2823f001408f4139800a3a0a09bc005191504c60028996824b001435f4123800a0ad2090c00524e1047600298128037001400d4117800a1d6a087c005173504360028bce821700145934105800a2cea081c005163903fe0028cfe81f7001460340f3800a2a9a074c0051481039e0028a9a81cb001452b40e3800a2a32070c0051579036e0028a7c81b3001453540cf800a) (q (ReplayFast.packedGroup 6 0x24d4028407380f201dc07380f30a120014007809b2dee00a406188a10e061c8400680db08ba27940b480e102e65d9c176833500e500d6002800f00ee026c06188a723921cac026858d00a20b7c1d38035079501de03c8005001e00bcb7b80291f0a223441981b1153a224c37c80770e3e00340268aa90a1201ec0b9976705da290c92a85b10eea2afc55c863f1c8d01ee03c8005001e2aa454e872b010501de006800500a201dcb7b8028801b00140078081001a0144b7b807a801b003403e837b010201e4002800f0e565b1c0b996f700523e140d8888d153a2aa441980838b3e29b46e4858d2ab6117453f400d800a003c02682f50c5a4d14041871726fe0034360823d010207f412d80290d0a06c4a5182df15722254028862f10a25b1455f40818c5a01e4002800f009a039c04d870301865bdc45080290faa4d1438b80e90106090c9bf83a5313e2fdc86a800d027a0b8c16f92e080fb4f14002407b805206c43014079800a013400d872b044101d60d8816100bd0136026800480e7253402540718072128c09b406f8012045a034d3012239019e3a5811680c31a6424882cf00f6019c9808259043e48e45d280611c5e0012030c1170c520ec4030406789164b6c2458ba50d3212442318465085a0b3c44e807b00ce00142ed804f001218a4001831f06461c6c2048f6680cf0eb49cb80050c621234001404d801e045a021c0ad0e310076482801a80072f4c72c85a1050e000a00cc1170025003e0078043076a04c434c80c5003a5bdc027802b001e000401680510d724ff414c97670372068c00c827b009a395cac3937f0e35010e0288139163e168c049401d801e007435c816300a100760989567278a0bf4237400f852a003c02196f900d252d49fb941b009e0edca1882652ece04c42c5802b05fa11bc38d8747003a072a021c069001e0a5412d805b02c600b4098804300ce0dc413e874701a6115c13a837b009e175c00481b9294a52d435183db040a0a94037876b00361654096406f805a0e8c0374067808606d4034874700b6013c14a800f02c602ac1db96f7030652d417d858b1f9211bc0398a2e8087003c14a805b076e52d4a0d98230086027a007c04f05be003c1db96f7005a016c027817f0df20004351859500ce138c539400f876e01a402780710e2200ac0078a2280e300b41db805b00de0e8c89190552b7604a42f1912080df03a4035c597021901a61db8036808b05b40224067805e086a02ac055024900661da801880ab1bac037403f8dd200fa029c0230635013e02781d3012d013e02980551822013c1db96f706f1013e5e68ced074a33b402a8c11009e32dc5e6809700ce2dd437c8069112622343ea91b5313e223c94782030b9a1abc592406799da01546088bcd009e32dc385806707662c94bc7889f0eca01c4005406780aa5bdc6084055809e01ac03a806b00ce0d540278cb7179a025c38f805b18e6335c053805500e2205c44a888d23ba29bc1ae83b90d72093c32986590cbe0b5c25680bd27de3392035c39d1799019e1018355009e32dc033857500f2016c6398cd700aa01f40388857111a493c8ee8ce514de02d410b806b012101f65e6804f00ce15d41aa807919ae016c639820305e632dc385809700aa01c43e98857111a0ce498e924f23ba0cfc5ba8ce514de1c6ca9b82170c5a337c03586470a0a0f94097815880f3013c03acced00162f34179804f196e1c2cbd28070809f013c03385750a16144c1bc404f9822013c04b83871549013e66b8071111a47745528c11012e0e1c027974f14dd013e60880670aea2f3404b8ced154a0e1cbc185b70dea2414624804f19bd01a60338575012e4cdc3978cdf0d1a01a202ac097005e019c2ba8765266e337c55280550b6e3122038c0670aea025c99b85ab19be01a602a8c48806713ac019406785ce025a02ac04f100e07dc066950a809f201c9858245009e041c048816a809f013c98593b32992471c02a80d50071015640381f707f6129c1f682dc80a700bc04b404f87f615ec9cb40438f9e174c021801a803f438c00f40438a16219c2bd923d0a59007e00f80ed159900debb787510d6e1d14021800d294a00dc0aa8d75001500de01b976f0012013a021c0372ede010c027c0871982165465b4043806e5dbc3a282df02062c642ca8b16806f00dc95f976f0ea21adc9528009009e00b4021874500a60154205918921f65ca410393be80ab2ebc1d190f680a75f149ec8716809f4afcbb7803700122aec0164037806e1c6401680432ede1d4435b8745257e1ca44ba866500a6013c006829b00a9013e38a958702aa35d201bc0432ede1d4435b8745257e57742158429299200dc38e96d927ee0b1a021d76f0086002402787450ea2198c3388093257e2cb435b8b052756222442b884b0ea616e4205885d103a0fa457d869b0d0a494c43986c909b6019c5958133023d019e37a96e5292d014e7f49188809f010c3a886b70e8a013c2718b030b2a0222027d76f008600243a886b70ea616e43a292bf009e014c2ca8b0280a74eac31b887324a61654115404f820a0224085845d275606ca021c74500ea2cba01ac069008600bc1bd80052ace019c7cb96f7027e4f1402783070de2090403c9153268a181402980352a3e46148c8852101c5019e033804280d3423c03481650332) (ReplayFast.packedGroup 5 0x194015817306f6004c9838008802716bc2d68e5100b2351c03140099ece2274ac2848a800f00a400380090026003c0b380dd042a00fc1ac4013800e00240b38085005200e418a802700321ca400b80130e1e1834017802d0b5e40c483b90810bf6015a017c5970059009e1bf802f012a007e2cb80c0801300a400380090032045c047801f20e6017c712837f077a043c84790451961007e0038009022e023c01480012d825504a418301022e3efc8398cb1209e054c02087db0f3a051429b800b00be01aa004c007006a1c6c014805b005a0024ac388fb003e003c0038031006a1c6c02d80092b0e00b439480290bae019c3a3956d038a18a43f486991cb6372c1bf8048803f003c01c8007006a1c6c004824900b61ca41d8802909e25d1407695d50d165d2435c80d10a96009c05d80fc8013001c01880290012010c02d90e3003e1d5c0db80fc8087070c51140358e5202b42e440318e521c6402185c8801300c4ba4802d00b6001c394800f007200a403684e3008a071c02680090e3608fc028803509ed01460ad912d022220b42e080fa809b6104361804ba8f2395c47d4045800e00a4018805b0e52003c01c83b12ada56dc0ae90d1007e219c029844928ea4b32018c0290bae002438c8067144500a60038165247256ec401800103a21074075803100521ca424680450e5205940e880eb2b76200c20e92390d162b3402982110eae068c034404583421a2c034821100a500a60148031800e059491c95bb100610740428288805356ec00381651006107408b8719028615ecb55803b0919001e003804b000e00a4394801b822e36e2003c01b000e068400080312dee048c0ce81a3308203ec00595bb0342011408b81210e521d5c09487e92979011640195bb006e011408e841d0b861742003c01b00022414add8193045a01bc94f852f0a6a0c9c286850f07fe4b5c003404b801e045c307403582320a5c3f4807e80630064007803100321ca4007974900b600e401495bb296a04a409880a9295a049c00d40318e5200e401481a3035e1bb40d68031006e470405c874725aa02fc231848e80532f4c3f492fa802b5e2409b400d81be0cb2002c04f009a0014007800d0766014400a80291486017c1b2816080530054002804d00e9005603c8005001e00341d9825b00a21cac04d80c305be228c42880350d3200a4070920f066a036c00a817d011900a6002800f0136030c45087d5001a03a41d9805111be1ff402589e3005100d6002800f0136030c4518851001a0ecc02882df0d46052406c86cf09ce0232006c005001e003403b809b0d3e030c451885100e600d40a496e30d96))) (q (ReplayFast.packedGroup 4 0x71cba48007005a016c0158729000234d447d874909ee52eca5280030d3247042d082ad2b6e008cb5c8210801700b402d80070056002400590e3050a17740ed400b801e001c016805b00561ca400081c3006e1d1c00584f701de395c2d084ff08960182005c5af0b2e3a94060839d02190026008873b022e002400380010026002c00c801d317a005c2dc801f067e0dec2d78597122e043200fc0070012004439d81170002004c0058019003a62f400b81bb04c5005ea5c845109ba0e4400b401d8342557401094ad015d0066009800b00221cec08b8009003206840d18719029e5e241f88f050b7e170c366401980221cec08b80010026002c0048d75317a03d40a64017a92202e4038401380120072008c009003a004c008814701650046009800f000e05cc1bd802d0032005c00f80110b2e042a00bc099021e0e7cb9193192f69004e2d780468013001c0048369001e1cac08b96f700aa017401940098012001cb068013002e001c01c83190012583439480310e360cb401387470c521a640914027805a016c01c80270bce04bc294850d279a535cb5996ad28fa07446ff88fa804f5aac0254017800e005c00cc6b90e52095c1dc9749037218c413e82d2802f001cb0680090027045c38c4009800e1b0c2c0851b2ac6002c1c895630646) (q (ReplayFast.packedGroup 3 0x55c194400d863e23dcbc4803c8017002c19680030036002c000832d0a26000c0048007022e004401d400b8002001c18c86eb0006002408b800d11ee52b401e4003800656ec02d81291006003c003802b0e52000400481230d3216d4005835708c6119421680250022004c7c7923925ae0594194401383ea07fc10881708023200cadd841d02ca0052005c6b9297a004c05c841d016e12f40af8749039d000e003802d00b600ac39480010012002c00885d70026005c72c8003126209cc13d80a31aea3ab43a5975f280246648e080c708c604540124017800255b418f975f0061004e3a3874d006d0046004800b0396) (ReplayFast.packedGroup 0 0x2804f0016000c0008009000e045c378800d0e2e1c6425088f7007a)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok40217 : (runProg 6 (evenMask 217) (s40217,get4 s40217 0) p40217).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit112466.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H1_R1_H1_R1_H3_R1_H3_R1_H3_R1_H2_R1_H1_R1.H2 := by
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
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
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
  have Z253 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z254 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z257 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z264 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z270 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z276 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z281 := (m.sepC 6 (by decide))
  have Z291 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z302 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z303 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z304 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z306 := (m.lowC 6 0 [7, 2, 14, 22, 38] (by decide))
  have Z307 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z315 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z316 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z317 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z321 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z322 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z323 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z327 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z330 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z334 := (m.sepC 7 (by decide))
  have Z335 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z341 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z346 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z347 := (m.upC 7 0 [5, 3, 39] (by decide))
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
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z464 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z466 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z482 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z526 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z532 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z543 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z554 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z555 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z560 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z561 := (m.upC 11 0 [9, 3, 43] (by decide))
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
  have Z605 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z606 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z607 := (m.upC 12 0 [13, 4, 28] (by decide))
  have Z608 := (m.upC 12 0 [13, 4, 44] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z637 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z639 := (m.upC 12 1 [14, 4, 28] (by decide))
  have Z650 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z658 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z659 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z660 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z661 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z662 := (m.upC 13 0 [12, 29, 45] (by decide))
  have Z669 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z670 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z671 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z672 := (m.upC 13 0 [5, 29, 45] (by decide))
  have Z705 := (m.sepC 14 (by decide))
  have Z732 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z733 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z734 := (m.upC 14 1 [15, 12, 30] (by decide))
  have Z735 := (m.upC 14 1 [15, 12, 46] (by decide))
  have Z736 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z737 := (m.upC 14 1 [15, 10, 30] (by decide))
  have Z738 := (m.upC 14 1 [15, 10, 46] (by decide))
  have Z739 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z740 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z741 := (m.upC 14 1 [15, 30, 46] (by decide))
  have Z742 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z743 := (m.upC 14 1 [12, 10, 30] (by decide))
  have Z744 := (m.upC 14 1 [12, 10, 46] (by decide))
  have Z745 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z746 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z747 := (m.upC 14 1 [12, 30, 46] (by decide))
  have Z748 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z749 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z750 := (m.upC 14 1 [10, 30, 46] (by decide))
  have Z751 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z752 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z753 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z754 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z755 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z756 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z757 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z851 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z854 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z890 := (m.lowC 17 0 [19, 21, 25, 1, 49] (by decide))
  have Z891 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z903 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z944 := (m.upC 18 1 [19, 16, 22] (by decide))
  have Z947 := (m.upC 18 1 [19, 16, 50] (by decide))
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
  have Z1006 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1010 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1013 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z1015 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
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
  have Z1076 := (m.sepC 21 (by decide))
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
  have Z1139 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1143 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1157 := (m.upC 22 1 [23, 20, 30] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1160 := (m.upC 22 1 [23, 18, 30] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1162 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1163 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1164 := (m.upC 22 1 [23, 30, 54] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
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
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1211 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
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
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1300 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1315 := (m.upC 25 1 [24, 27, 29] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1320 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1346 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1347 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1396 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1405 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1450 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1474 := (m.upC 28 1 [29, 30, 24] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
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
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1593 := (m.upC 30 1 [28, 22, 14] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1607 := (m.upC 31 0 [30, 29, 27] (by decide))
  have Z1608 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1611 := (m.upC 31 0 [30, 27, 23] (by decide))
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1668 := (m.upC 32 0 [33, 40, 0] (by decide))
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
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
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
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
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
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1907 := (m.upC 36 1 [37, 52, 4] (by decide))
  have Z1909 := (m.upC 36 1 [38, 32, 52] (by decide))
  have Z1913 := (m.upC 36 1 [38, 52, 4] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1935 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1939 := (m.upC 37 0 [39, 45, 5] (by decide))
  have Z1942 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1947 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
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
  have Z1979 := (m.upC 38 0 [39, 36, 46] (by decide))
  have Z1981 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1982 := (m.upC 38 0 [39, 34, 46] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1986 := (m.upC 38 0 [39, 46, 6] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1995 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2000 := (m.lowC 38 0 [39, 36, 34, 54, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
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
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2033 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2036 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2040 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2046 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2060 := (m.upC 39 1 [38, 37, 7] (by decide))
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
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2123 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2141 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2143 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2147 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2149 := (m.upC 41 0 [43, 45, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2154 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2190 := (m.upC 42 0 [43, 40, 46] (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2216 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2282 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2284 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2299 := (m.upC 44 0 [45, 46, 12] (by decide))
  have Z2302 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2304 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2349 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2350 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2351 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2352 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2353 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2354 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2355 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2356 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2357 := (m.upC 45 0 [44, 37, 13] (by decide))
  have Z2358 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2359 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2360 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2361 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2362 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2363 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2364 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2365 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2366 := (m.upC 45 0 [41, 37, 13] (by decide))
  have Z2367 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2368 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2403 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2406 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2409 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2412 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2415 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2418 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2425 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2444 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2445 := (m.upC 46 1 [42, 38, 14] (by decide))
  have Z2446 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2447 := (m.upC 46 1 [38, 62, 14] (by decide))
  have Z2448 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2455 := (m.upC 47 0 [46, 45, 43] (by decide))
  have Z2456 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2465 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2538 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2544 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2550 := (m.upC 48 1 [52, 56, 32] (by decide))
  have Z2551 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2574 := (m.upC 49 0 [51, 57, 33] (by decide))
  have Z2575 := (m.upC 49 0 [51, 57, 17] (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2598 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2599 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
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
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2662 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2667 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2669 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2670 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2672 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2678 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2690 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2691 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2692 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2700 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2701 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2706 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2707 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2715 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2719 := (m.pinC 52 0 (by decide))
  have Z2720 := (m.pinC 52 1 (by decide))
  have Z2721 := (m.upC 52 0 [53, 54] (by decide))
  have Z2722 := (m.upC 52 0 [53, 48] (by decide))
  have Z2723 := (m.upC 52 0 [53, 60] (by decide))
  have Z2724 := (m.upC 52 0 [53, 36] (by decide))
  have Z2725 := (m.upC 52 0 [53, 20] (by decide))
  have Z2726 := (m.upC 52 0 [54, 48] (by decide))
  have Z2728 := (m.upC 52 0 [54, 36] (by decide))
  have Z2729 := (m.upC 52 0 [54, 20] (by decide))
  have Z2732 := (m.upC 52 0 [48, 20] (by decide))
  have Z2734 := (m.upC 52 0 [60, 20] (by decide))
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
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2759 := (m.upC 53 0 [52, 49, 37] (by decide))
  have Z2761 := (m.upC 53 0 [52, 61, 37] (by decide))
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
  have Z2845 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2846 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2848 := (m.upC 54 1 [52, 38, 22] (by decide))
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2865 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2866 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2914 := (m.upC 56 0 [57, 58] (by decide))
  have Z2916 := (m.upC 56 0 [57, 48] (by decide))
  have Z2917 := (m.upC 56 0 [57, 40] (by decide))
  have Z2918 := (m.upC 56 0 [57, 24] (by decide))
  have Z2920 := (m.upC 56 0 [58, 48] (by decide))
  have Z2922 := (m.upC 56 0 [58, 24] (by decide))
  have Z2927 := (m.upC 56 0 [48, 24] (by decide))
  have Z2928 := (m.upC 56 0 [40, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2939 := (m.upC 56 1 [60, 48] (by decide))
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
  have Z2941 := (m.upC 56 1 [60, 24] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2951 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2954 := (m.upC 57 0 [56, 49, 41] (by decide))
  have Z2955 := (m.upC 57 0 [56, 49, 25] (by decide))
  have Z2956 := (m.upC 57 0 [56, 41, 25] (by decide))
  have Z3010 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3013 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3014 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3110 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3116 := (m.upC 60 0 [62, 56, 52] (by decide))
  have Z3122 := (m.upC 60 0 [56, 52, 44] (by decide))
  have Z3123 := (m.upC 60 0 [56, 52, 28] (by decide))
  have Z3136 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3142 := (m.upC 60 1 [62, 56, 52] (by decide))
  have Z3149 := (m.upC 60 1 [56, 52, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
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
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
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
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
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
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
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
  have Z3832 := (m.bitC 55 5 (by decide))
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
  have Z3959 := (m.poolC true [55] [1, 2] 1 0 (by decide))
  have Z3982 := (m.poolC true [13, 22] [1] 1 0 (by decide))
  have Z3984 := (m.poolC true [13, 22] [2] 0 1 (by decide))
  have Z3986 := (m.poolC true [13, 25] [1] 1 0 (by decide))
  have Z3987 := (m.poolC true [13, 25] [2] 0 0 (by decide))
  have Z3988 := (m.poolC true [13, 25] [2] 0 1 (by decide))
  have Z3990 := (m.poolC true [13, 26] [1] 1 0 (by decide))
  have Z3992 := (m.poolC true [13, 26] [2] 0 1 (by decide))
  have Z3994 := (m.poolC true [13, 28] [1] 1 0 (by decide))
  have Z3995 := (m.poolC true [13, 28] [2] 0 0 (by decide))
  have Z3996 := (m.poolC true [13, 28] [2] 0 1 (by decide))
  have Z4002 := (m.poolC true [13, 37] [1] 1 0 (by decide))
  have Z4005 := (m.poolC true [13, 38] [1] 0 0 (by decide))
  have Z4007 := (m.poolC true [13, 38] [2] 0 0 (by decide))
  have Z4008 := (m.poolC true [13, 38] [2] 0 1 (by decide))
  have Z4009 := (m.poolC true [13, 41] [1] 0 0 (by decide))
  have Z4012 := (m.poolC true [13, 41] [2] 0 1 (by decide))
  have Z4016 := (m.poolC true [13, 42] [2] 0 1 (by decide))
  have Z4018 := (m.poolC true [13, 44] [1] 1 0 (by decide))
  have Z4020 := (m.poolC true [13, 44] [2] 0 1 (by decide))
  have Z4021 := (m.poolC true [13, 47] [1] 0 0 (by decide))
  have Z4022 := (m.poolC true [13, 47] [1] 1 0 (by decide))
  have Z4023 := (m.poolC true [13, 47] [2] 0 0 (by decide))
  have Z4024 := (m.poolC true [13, 47] [2] 0 1 (by decide))
  have Z4030 := (m.poolC true [13, 50] [1] 1 0 (by decide))
  have Z4032 := (m.poolC true [13, 50] [2] 0 1 (by decide))
  have Z4036 := (m.poolC true [13, 55] [2] 0 1 (by decide))
  have Z4042 := (m.poolC true [13, 61] [1] 1 0 (by decide))
  have Z4044 := (m.poolC true [13, 61] [2] 0 1 (by decide))
  have Z4046 := (m.poolC true [13, 62] [1] 1 0 (by decide))
  have Z4048 := (m.poolC true [13, 62] [2] 0 1 (by decide))
  have Z4190 := (m.poolC true [22, 25] [1] 1 0 (by decide))
  have Z4194 := (m.poolC true [22, 26] [1] 1 0 (by decide))
  have Z4196 := (m.poolC true [22, 26] [2] 0 1 (by decide))
  have Z4198 := (m.poolC true [22, 28] [1] 1 0 (by decide))
  have Z4206 := (m.poolC true [22, 37] [1] 1 0 (by decide))
  have Z4210 := (m.poolC true [22, 38] [1] 1 0 (by decide))
  have Z4220 := (m.poolC true [22, 42] [2] 0 1 (by decide))
  have Z4222 := (m.poolC true [22, 44] [1] 1 0 (by decide))
  have Z4224 := (m.poolC true [22, 44] [2] 0 1 (by decide))
  have Z4226 := (m.poolC true [22, 47] [1] 1 0 (by decide))
  have Z4230 := (m.poolC true [22, 49] [1] 1 0 (by decide))
  have Z4234 := (m.poolC true [22, 50] [1] 1 0 (by decide))
  have Z4238 := (m.poolC true [22, 55] [1] 1 0 (by decide))
  have Z4239 := (m.poolC true [22, 55] [2] 0 0 (by decide))
  have Z4246 := (m.poolC true [22, 61] [1] 1 0 (by decide))
  have Z4250 := (m.poolC true [22, 62] [1] 1 0 (by decide))
  have Z4252 := (m.poolC true [22, 62] [2] 0 1 (by decide))
  have Z4254 := (m.poolC true [25, 26] [1] 1 0 (by decide))
  have Z4256 := (m.poolC true [25, 26] [2] 0 1 (by decide))
  have Z4258 := (m.poolC true [25, 28] [1] 1 0 (by decide))
  have Z4270 := (m.poolC true [25, 38] [1] 1 0 (by decide))
  have Z4274 := (m.poolC true [25, 41] [1] 1 0 (by decide))
  have Z4278 := (m.poolC true [25, 42] [1] 1 0 (by decide))
  have Z4281 := (m.poolC true [25, 44] [1] 0 0 (by decide))
  have Z4282 := (m.poolC true [25, 44] [1] 1 0 (by decide))
  have Z4283 := (m.poolC true [25, 44] [2] 0 0 (by decide))
  have Z4284 := (m.poolC true [25, 44] [2] 0 1 (by decide))
  have Z4286 := (m.poolC true [25, 47] [1] 1 0 (by decide))
  have Z4290 := (m.poolC true [25, 49] [1] 1 0 (by decide))
  have Z4292 := (m.poolC true [25, 49] [2] 0 1 (by decide))
  have Z4294 := (m.poolC true [25, 50] [1] 1 0 (by decide))
  have Z4296 := (m.poolC true [25, 50] [2] 0 1 (by decide))
  have Z4298 := (m.poolC true [25, 55] [1] 1 0 (by decide))
  have Z4306 := (m.poolC true [25, 61] [1] 1 0 (by decide))
  have Z4310 := (m.poolC true [25, 62] [1] 1 0 (by decide))
  have Z4314 := (m.poolC true [26, 28] [1] 1 0 (by decide))
  have Z4322 := (m.poolC true [26, 37] [1] 1 0 (by decide))
  have Z4328 := (m.poolC true [26, 38] [2] 0 1 (by decide))
  have Z4330 := (m.poolC true [26, 41] [1] 1 0 (by decide))
  have Z4334 := (m.poolC true [26, 42] [1] 1 0 (by decide))
  have Z4337 := (m.poolC true [26, 44] [1] 0 0 (by decide))
  have Z4338 := (m.poolC true [26, 44] [1] 1 0 (by decide))
  have Z4339 := (m.poolC true [26, 44] [2] 0 0 (by decide))
  have Z4340 := (m.poolC true [26, 44] [2] 0 1 (by decide))
  have Z4342 := (m.poolC true [26, 47] [1] 1 0 (by decide))
  have Z4344 := (m.poolC true [26, 47] [2] 0 1 (by decide))
  have Z4346 := (m.poolC true [26, 49] [1] 1 0 (by decide))
  have Z4354 := (m.poolC true [26, 55] [1] 1 0 (by decide))
  have Z4355 := (m.poolC true [26, 55] [2] 0 0 (by decide))
  have Z4362 := (m.poolC true [26, 61] [1] 1 0 (by decide))
  have Z4364 := (m.poolC true [26, 61] [2] 0 1 (by decide))
  have Z4366 := (m.poolC true [26, 62] [1] 1 0 (by decide))
  have Z4368 := (m.poolC true [26, 62] [2] 0 1 (by decide))
  have Z4374 := (m.poolC true [28, 37] [1] 1 0 (by decide))
  have Z4382 := (m.poolC true [28, 41] [1] 1 0 (by decide))
  have Z4390 := (m.poolC true [28, 44] [1] 1 0 (by decide))
  have Z4392 := (m.poolC true [28, 44] [2] 0 1 (by decide))
  have Z4393 := (m.poolC true [28, 47] [1] 0 0 (by decide))
  have Z4395 := (m.poolC true [28, 47] [2] 0 0 (by decide))
  have Z4396 := (m.poolC true [28, 47] [2] 0 1 (by decide))
  have Z4398 := (m.poolC true [28, 49] [1] 1 0 (by decide))
  have Z4406 := (m.poolC true [28, 55] [1] 1 0 (by decide))
  have Z4407 := (m.poolC true [28, 55] [2] 0 0 (by decide))
  have Z4414 := (m.poolC true [28, 61] [1] 1 0 (by decide))
  have Z4418 := (m.poolC true [28, 62] [1] 1 0 (by decide))
  have Z4420 := (m.poolC true [28, 62] [2] 0 1 (by decide))
  have Z4470 := (m.poolC true [37, 38] [1] 1 0 (by decide))
  have Z4472 := (m.poolC true [37, 38] [2] 0 1 (by decide))
  have Z4482 := (m.poolC true [37, 44] [1] 1 0 (by decide))
  have Z4486 := (m.poolC true [37, 47] [1] 1 0 (by decide))
  have Z4490 := (m.poolC true [37, 49] [1] 1 0 (by decide))
  have Z4498 := (m.poolC true [37, 55] [1] 1 0 (by decide))
  have Z4499 := (m.poolC true [37, 55] [2] 0 0 (by decide))
  have Z4506 := (m.poolC true [37, 61] [1] 1 0 (by decide))
  have Z4510 := (m.poolC true [37, 62] [1] 1 0 (by decide))
  have Z4520 := (m.poolC true [38, 42] [2] 0 1 (by decide))
  have Z4522 := (m.poolC true [38, 44] [1] 1 0 (by decide))
  have Z4524 := (m.poolC true [38, 44] [2] 0 1 (by decide))
  have Z4526 := (m.poolC true [38, 47] [1] 1 0 (by decide))
  have Z4528 := (m.poolC true [38, 47] [2] 0 1 (by decide))
  have Z4538 := (m.poolC true [38, 55] [1] 1 0 (by decide))
  have Z4539 := (m.poolC true [38, 55] [2] 0 0 (by decide))
  have Z4546 := (m.poolC true [38, 61] [1] 1 0 (by decide))
  have Z4564 := (m.poolC true [41, 47] [2] 0 1 (by decide))
  have Z4566 := (m.poolC true [41, 49] [1] 1 0 (by decide))
  have Z4574 := (m.poolC true [41, 55] [1] 1 0 (by decide))
  have Z4582 := (m.poolC true [41, 61] [1] 1 0 (by decide))
  have Z4589 := (m.poolC true [42, 44] [1] 0 0 (by decide))
  have Z4590 := (m.poolC true [42, 44] [1] 1 0 (by decide))
  have Z4591 := (m.poolC true [42, 44] [2] 0 0 (by decide))
  have Z4592 := (m.poolC true [42, 44] [2] 0 1 (by decide))
  have Z4594 := (m.poolC true [42, 47] [1] 1 0 (by decide))
  have Z4596 := (m.poolC true [42, 47] [2] 0 1 (by decide))
  have Z4602 := (m.poolC true [42, 50] [1] 1 0 (by decide))
  have Z4606 := (m.poolC true [42, 55] [1] 1 0 (by decide))
  have Z4607 := (m.poolC true [42, 55] [2] 0 0 (by decide))
  have Z4621 := (m.poolC true [44, 47] [1] 0 0 (by decide))
  have Z4622 := (m.poolC true [44, 47] [1] 1 0 (by decide))
  have Z4623 := (m.poolC true [44, 47] [2] 0 0 (by decide))
  have Z4624 := (m.poolC true [44, 47] [2] 0 1 (by decide))
  have Z4626 := (m.poolC true [44, 49] [1] 1 0 (by decide))
  have Z4628 := (m.poolC true [44, 49] [2] 0 1 (by decide))
  have Z4632 := (m.poolC true [44, 50] [2] 0 1 (by decide))
  have Z4634 := (m.poolC true [44, 55] [1] 1 0 (by decide))
  have Z4642 := (m.poolC true [44, 61] [1] 1 0 (by decide))
  have Z4644 := (m.poolC true [44, 61] [2] 0 1 (by decide))
  have Z4646 := (m.poolC true [44, 62] [1] 1 0 (by decide))
  have Z4648 := (m.poolC true [44, 62] [2] 0 1 (by decide))
  have Z4650 := (m.poolC true [47, 49] [1] 1 0 (by decide))
  have Z4654 := (m.poolC true [47, 50] [1] 1 0 (by decide))
  have Z4656 := (m.poolC true [47, 50] [2] 0 1 (by decide))
  have Z4657 := (m.poolC true [47, 55] [1] 0 0 (by decide))
  have Z4658 := (m.poolC true [47, 55] [1] 1 0 (by decide))
  have Z4659 := (m.poolC true [47, 55] [2] 0 0 (by decide))
  have Z4660 := (m.poolC true [47, 55] [2] 0 1 (by decide))
  have Z4666 := (m.poolC true [47, 61] [1] 1 0 (by decide))
  have Z4668 := (m.poolC true [47, 61] [2] 0 1 (by decide))
  have Z4670 := (m.poolC true [47, 62] [1] 1 0 (by decide))
  have Z4672 := (m.poolC true [47, 62] [2] 0 1 (by decide))
  have Z4676 := (m.poolC true [49, 50] [2] 0 1 (by decide))
  have Z4678 := (m.poolC true [49, 55] [1] 1 0 (by decide))
  have Z4679 := (m.poolC true [49, 55] [2] 0 0 (by decide))
  have Z4686 := (m.poolC true [49, 61] [1] 1 0 (by decide))
  have Z4690 := (m.poolC true [49, 62] [1] 1 0 (by decide))
  have Z4692 := (m.poolC true [49, 62] [2] 0 1 (by decide))
  have Z4695 := (m.poolC true [50, 55] [2] 0 0 (by decide))
  have Z4702 := (m.poolC true [50, 61] [1] 1 0 (by decide))
  have Z4704 := (m.poolC true [50, 61] [2] 0 1 (by decide))
  have Z4706 := (m.poolC true [50, 62] [1] 1 0 (by decide))
  have Z4708 := (m.poolC true [50, 62] [2] 0 1 (by decide))
  have Z4713 := (m.poolC true [55, 61] [1] 0 0 (by decide))
  have Z4714 := (m.poolC true [55, 61] [1] 1 0 (by decide))
  have Z4715 := (m.poolC true [55, 61] [2] 0 0 (by decide))
  have Z4718 := (m.poolC true [55, 62] [1] 1 0 (by decide))
  have Z4719 := (m.poolC true [55, 62] [2] 0 0 (by decide))
  have Z4730 := (m.poolC true [61, 62] [1] 1 0 (by decide))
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
  have Z4780 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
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
  have Z4795 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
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
  have Z4809 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [13, 26, 61] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [13, 28, 38] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [13, 28, 42] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [13, 28, 50] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [13, 37, 49] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [13, 37, 50] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [13, 38, 41] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [13, 38, 42] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [13, 38, 44] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [13, 38, 49] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [13, 38, 50] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [13, 38, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [13, 38, 61] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [13, 38, 62] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [13, 42, 49] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [13, 42, 50] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [13, 42, 61] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [13, 44, 49] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [13, 44, 50] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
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
  have Z5193 := (m.poolC true [22, 25, 26] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [22, 25, 28] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [22, 25, 38] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [22, 25, 42] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [22, 25, 44] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [22, 25, 49] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [22, 25, 50] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [22, 25, 62] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [22, 26, 28] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [22, 26, 37] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [22, 26, 38] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [22, 26, 44] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [22, 26, 49] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [22, 26, 50] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [22, 28, 38] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [22, 28, 44] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [22, 28, 47] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [22, 28, 62] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [22, 37, 38] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [22, 37, 44] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [22, 37, 62] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [22, 38, 42] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [22, 38, 44] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [22, 38, 50] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [22, 38, 62] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [22, 41, 44] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [22, 41, 62] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [22, 42, 44] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [22, 42, 61] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [22, 44, 47] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [22, 44, 49] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [22, 44, 50] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [22, 44, 55] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [22, 44, 61] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [22, 44, 62] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [22, 47, 49] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [22, 47, 50] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [22, 49, 61] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [22, 49, 62] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [22, 50, 55] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [22, 50, 61] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [25, 28, 38] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [25, 28, 49] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [25, 37, 38] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [25, 38, 44] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 38, 61] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 61] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [25, 44, 49] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [25, 44, 50] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 61] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [25, 47, 50] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [25, 49, 55] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 61] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 61] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [26, 28, 42] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 61] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [26, 37, 44] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [26, 37, 49] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [26, 37, 50] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [26, 38, 44] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [26, 38, 47] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [26, 38, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 38, 61] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [26, 41, 44] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 61] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [26, 44, 50] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [26, 44, 55] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 61] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [26, 47, 50] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [26, 49, 55] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 61] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 55, 61] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [28, 37, 38] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [28, 38, 44] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [28, 38, 47] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 38, 55] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 38, 61] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 61] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [28, 44, 49] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [28, 44, 50] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 61] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [28, 47, 50] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [28, 49, 55] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 61] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 61, 62] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [37, 38, 44] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [37, 38, 49] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [37, 38, 50] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [37, 38, 62] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [37, 42, 44] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [37, 44, 49] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [37, 44, 50] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [37, 44, 61] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [37, 47, 50] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [37, 49, 61] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [38, 41, 44] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [38, 42, 44] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [38, 42, 49] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [38, 42, 50] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [38, 42, 55] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [38, 42, 62] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [38, 44, 47] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [38, 44, 55] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [38, 44, 61] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [38, 44, 62] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [38, 47, 49] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [38, 47, 50] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [38, 47, 62] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [38, 50, 61] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [38, 50, 62] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [38, 55, 62] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 61] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 61] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [41, 44, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [41, 49, 55] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 61] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [41, 49, 62] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [41, 50, 55] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [41, 50, 62] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 61] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [42, 47, 50] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [42, 49, 55] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [42, 49, 62] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [42, 50, 55] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 61] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [44, 49, 50] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [44, 49, 55] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 61] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [44, 50, 55] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 61] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 55, 61] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 61, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 61] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 61] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 61] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 55, 61] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 55, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 61, 62] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 55, 61] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [50, 55, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 61, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5903 := (m.poolC false [18] [48, 60] 1 0 (by decide))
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
  have Z5994 := (m.poolC false [5, 30] [48] 1 0 (by decide))
  have Z5998 := (m.poolC false [5, 33] [48] 1 0 (by decide))
  have Z6002 := (m.poolC false [5, 34] [48] 1 0 (by decide))
  have Z6006 := (m.poolC false [5, 39] [48] 1 0 (by decide))
  have Z6010 := (m.poolC false [5, 43] [48] 1 0 (by decide))
  have Z6018 := (m.poolC false [5, 46] [48] 1 0 (by decide))
  have Z6022 := (m.poolC false [5, 51] [48] 1 0 (by decide))
  have Z6028 := (m.poolC false [5, 63] [60] 0 1 (by decide))
  have Z6034 := (m.poolC false [6, 10] [48] 1 0 (by decide))
  have Z6042 := (m.poolC false [6, 15] [48] 1 0 (by decide))
  have Z6050 := (m.poolC false [6, 18] [48] 1 0 (by decide))
  have Z6054 := (m.poolC false [6, 23] [48] 1 0 (by decide))
  have Z6058 := (m.poolC false [6, 27] [48] 1 0 (by decide))
  have Z6062 := (m.poolC false [6, 29] [48] 1 0 (by decide))
  have Z6070 := (m.poolC false [6, 33] [48] 1 0 (by decide))
  have Z6077 := (m.poolC false [6, 39] [48] 0 0 (by decide))
  have Z6078 := (m.poolC false [6, 39] [48] 1 0 (by decide))
  have Z6090 := (m.poolC false [6, 46] [48] 1 0 (by decide))
  have Z6098 := (m.poolC false [6, 63] [48] 1 0 (by decide))
  have Z6110 := (m.poolC false [9, 15] [48] 1 0 (by decide))
  have Z6114 := (m.poolC false [9, 17] [48] 1 0 (by decide))
  have Z6118 := (m.poolC false [9, 18] [48] 1 0 (by decide))
  have Z6122 := (m.poolC false [9, 23] [48] 1 0 (by decide))
  have Z6126 := (m.poolC false [9, 27] [48] 1 0 (by decide))
  have Z6130 := (m.poolC false [9, 29] [48] 1 0 (by decide))
  have Z6138 := (m.poolC false [9, 33] [48] 1 0 (by decide))
  have Z6142 := (m.poolC false [9, 34] [48] 1 0 (by decide))
  have Z6146 := (m.poolC false [9, 39] [48] 1 0 (by decide))
  have Z6150 := (m.poolC false [9, 43] [48] 1 0 (by decide))
  have Z6158 := (m.poolC false [9, 46] [48] 1 0 (by decide))
  have Z6162 := (m.poolC false [9, 51] [48] 1 0 (by decide))
  have Z6168 := (m.poolC false [9, 63] [60] 0 1 (by decide))
  have Z6174 := (m.poolC false [10, 15] [48] 1 0 (by decide))
  have Z6178 := (m.poolC false [10, 17] [48] 1 0 (by decide))
  have Z6182 := (m.poolC false [10, 18] [48] 1 0 (by decide))
  have Z6186 := (m.poolC false [10, 23] [48] 1 0 (by decide))
  have Z6194 := (m.poolC false [10, 29] [48] 1 0 (by decide))
  have Z6202 := (m.poolC false [10, 33] [48] 1 0 (by decide))
  have Z6206 := (m.poolC false [10, 34] [48] 1 0 (by decide))
  have Z6210 := (m.poolC false [10, 39] [48] 1 0 (by decide))
  have Z6214 := (m.poolC false [10, 43] [48] 1 0 (by decide))
  have Z6222 := (m.poolC false [10, 46] [48] 1 0 (by decide))
  have Z6224 := (m.poolC false [10, 46] [60] 0 1 (by decide))
  have Z6226 := (m.poolC false [10, 51] [48] 1 0 (by decide))
  have Z6232 := (m.poolC false [10, 63] [60] 0 1 (by decide))
  have Z6234 := (m.poolC false [12, 15] [48] 1 0 (by decide))
  have Z6242 := (m.poolC false [12, 18] [48] 1 0 (by decide))
  have Z6246 := (m.poolC false [12, 23] [48] 1 0 (by decide))
  have Z6250 := (m.poolC false [12, 27] [48] 1 0 (by decide))
  have Z6262 := (m.poolC false [12, 33] [48] 1 0 (by decide))
  have Z6266 := (m.poolC false [12, 34] [48] 1 0 (by decide))
  have Z6270 := (m.poolC false [12, 39] [48] 1 0 (by decide))
  have Z6286 := (m.poolC false [12, 51] [48] 1 0 (by decide))
  have Z6290 := (m.poolC false [12, 63] [48] 1 0 (by decide))
  have Z6292 := (m.poolC false [12, 63] [60] 0 1 (by decide))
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
  have Z6338 := (m.poolC false [15, 46] [48] 1 0 (by decide))
  have Z6340 := (m.poolC false [15, 46] [60] 0 1 (by decide))
  have Z6342 := (m.poolC false [15, 51] [48] 1 0 (by decide))
  have Z6346 := (m.poolC false [15, 63] [48] 1 0 (by decide))
  have Z6348 := (m.poolC false [15, 63] [60] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [48] 1 0 (by decide))
  have Z6354 := (m.poolC false [17, 23] [48] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 27] [48] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 29] [48] 1 0 (by decide))
  have Z6370 := (m.poolC false [17, 33] [48] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 34] [48] 1 0 (by decide))
  have Z6377 := (m.poolC false [17, 39] [48] 0 0 (by decide))
  have Z6379 := (m.poolC false [17, 39] [60] 0 0 (by decide))
  have Z6398 := (m.poolC false [17, 63] [48] 1 0 (by decide))
  have Z6401 := (m.poolC false [18, 23] [48] 0 0 (by decide))
  have Z6402 := (m.poolC false [18, 23] [48] 1 0 (by decide))
  have Z6406 := (m.poolC false [18, 27] [48] 1 0 (by decide))
  have Z6410 := (m.poolC false [18, 29] [48] 1 0 (by decide))
  have Z6414 := (m.poolC false [18, 30] [48] 1 0 (by decide))
  have Z6418 := (m.poolC false [18, 33] [48] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 34] [48] 1 0 (by decide))
  have Z6425 := (m.poolC false [18, 39] [48] 0 0 (by decide))
  have Z6426 := (m.poolC false [18, 39] [48] 1 0 (by decide))
  have Z6438 := (m.poolC false [18, 46] [48] 1 0 (by decide))
  have Z6442 := (m.poolC false [18, 51] [48] 1 0 (by decide))
  have Z6446 := (m.poolC false [18, 63] [48] 1 0 (by decide))
  have Z6450 := (m.poolC false [23, 27] [48] 1 0 (by decide))
  have Z6454 := (m.poolC false [23, 29] [48] 1 0 (by decide))
  have Z6456 := (m.poolC false [23, 29] [60] 0 1 (by decide))
  have Z6462 := (m.poolC false [23, 33] [48] 1 0 (by decide))
  have Z6466 := (m.poolC false [23, 34] [48] 1 0 (by decide))
  have Z6469 := (m.poolC false [23, 39] [48] 0 0 (by decide))
  have Z6470 := (m.poolC false [23, 39] [48] 1 0 (by decide))
  have Z6474 := (m.poolC false [23, 43] [48] 1 0 (by decide))
  have Z6482 := (m.poolC false [23, 46] [48] 1 0 (by decide))
  have Z6490 := (m.poolC false [23, 63] [48] 1 0 (by decide))
  have Z6492 := (m.poolC false [23, 63] [60] 0 1 (by decide))
  have Z6494 := (m.poolC false [27, 29] [48] 1 0 (by decide))
  have Z6497 := (m.poolC false [27, 30] [48] 0 0 (by decide))
  have Z6502 := (m.poolC false [27, 33] [48] 1 0 (by decide))
  have Z6506 := (m.poolC false [27, 34] [48] 1 0 (by decide))
  have Z6522 := (m.poolC false [27, 46] [48] 1 0 (by decide))
  have Z6526 := (m.poolC false [27, 51] [48] 1 0 (by decide))
  have Z6534 := (m.poolC false [29, 30] [48] 1 0 (by decide))
  have Z6538 := (m.poolC false [29, 33] [48] 1 0 (by decide))
  have Z6542 := (m.poolC false [29, 34] [48] 1 0 (by decide))
  have Z6558 := (m.poolC false [29, 46] [48] 1 0 (by decide))
  have Z6562 := (m.poolC false [29, 51] [48] 1 0 (by decide))
  have Z6566 := (m.poolC false [29, 63] [48] 1 0 (by decide))
  have Z6568 := (m.poolC false [29, 63] [60] 0 1 (by decide))
  have Z6570 := (m.poolC false [30, 33] [48] 1 0 (by decide))
  have Z6578 := (m.poolC false [30, 39] [48] 1 0 (by decide))
  have Z6590 := (m.poolC false [30, 46] [48] 1 0 (by decide))
  have Z6594 := (m.poolC false [30, 51] [48] 1 0 (by decide))
  have Z6598 := (m.poolC false [30, 63] [48] 1 0 (by decide))
  have Z6600 := (m.poolC false [30, 63] [60] 0 1 (by decide))
  have Z6602 := (m.poolC false [33, 34] [48] 1 0 (by decide))
  have Z6606 := (m.poolC false [33, 39] [48] 1 0 (by decide))
  have Z6610 := (m.poolC false [33, 43] [48] 1 0 (by decide))
  have Z6618 := (m.poolC false [33, 46] [48] 1 0 (by decide))
  have Z6622 := (m.poolC false [33, 51] [48] 1 0 (by decide))
  have Z6626 := (m.poolC false [33, 63] [48] 1 0 (by decide))
  have Z6630 := (m.poolC false [34, 39] [48] 1 0 (by decide))
  have Z6634 := (m.poolC false [34, 43] [48] 1 0 (by decide))
  have Z6642 := (m.poolC false [34, 46] [48] 1 0 (by decide))
  have Z6646 := (m.poolC false [34, 51] [48] 1 0 (by decide))
  have Z6650 := (m.poolC false [34, 63] [48] 1 0 (by decide))
  have Z6654 := (m.poolC false [39, 43] [48] 1 0 (by decide))
  have Z6662 := (m.poolC false [39, 46] [48] 1 0 (by decide))
  have Z6666 := (m.poolC false [39, 51] [48] 1 0 (by decide))
  have Z6670 := (m.poolC false [39, 63] [48] 1 0 (by decide))
  have Z6672 := (m.poolC false [39, 63] [60] 0 1 (by decide))
  have Z6678 := (m.poolC false [43, 46] [48] 1 0 (by decide))
  have Z6702 := (m.poolC false [46, 51] [48] 1 0 (by decide))
  have Z6708 := (m.poolC false [46, 63] [60] 0 1 (by decide))
  have Z6709 := (m.poolC false [51, 63] [48] 0 0 (by decide))
  have Z6710 := (m.poolC false [51, 63] [48] 1 0 (by decide))
  have Z6712 := (m.poolC false [51, 63] [60] 0 1 (by decide))
  have Z6716 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [5, 6, 18] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [5, 6, 30] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [5, 6, 63] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [5, 9, 63] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [5, 10, 15] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [5, 10, 46] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [5, 12, 15] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [5, 12, 23] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [5, 12, 29] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [5, 12, 46] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [5, 12, 51] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [5, 12, 63] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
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
  have Z6792 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [5, 17, 46] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [5, 18, 30] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [5, 23, 30] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [5, 23, 46] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [5, 27, 46] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [5, 27, 63] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [5, 29, 46] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [5, 29, 63] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [5, 30, 39] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [5, 30, 63] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [5, 33, 46] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [5, 39, 46] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [5, 46, 63] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [6, 9, 15] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [6, 9, 18] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [6, 9, 23] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [6, 9, 30] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [6, 9, 39] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [6, 9, 46] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [6, 10, 15] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [6, 10, 34] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [6, 10, 46] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [6, 12, 15] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [6, 12, 18] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [6, 12, 23] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [6, 12, 30] [] 0 0 (by decide))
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
  have Z6945 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [6, 17, 46] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [6, 18, 34] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [6, 18, 39] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [6, 18, 63] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [6, 23, 27] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [6, 23, 29] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [6, 23, 46] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [6, 23, 51] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [6, 27, 39] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [6, 27, 46] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [6, 29, 33] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [6, 29, 39] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [6, 29, 46] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [6, 29, 63] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [6, 30, 39] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [6, 30, 43] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [6, 30, 46] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [6, 30, 63] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [6, 33, 34] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [6, 33, 39] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [6, 33, 46] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [6, 34, 63] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [6, 39, 46] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [6, 46, 51] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [6, 46, 63] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [6, 51, 63] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [9, 12, 15] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [9, 12, 17] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 12, 23] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 29] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 12, 39] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [9, 12, 46] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [9, 12, 51] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 12, 63] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 29] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 15, 46] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [9, 17, 30] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [9, 18, 30] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [9, 23, 30] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [9, 23, 46] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 27, 63] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 29, 30] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 29, 63] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [9, 30, 39] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [9, 30, 46] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 30, 63] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [9, 39, 46] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 46, 51] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 46, 63] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 51, 63] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [10, 12, 39] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [10, 12, 63] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [10, 15, 17] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [10, 15, 18] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 29] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [10, 15, 30] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [10, 15, 46] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [10, 15, 63] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [10, 17, 29] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [10, 17, 46] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [10, 18, 39] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [10, 18, 46] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [10, 18, 63] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [10, 23, 29] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [10, 23, 30] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [10, 23, 46] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [10, 23, 63] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [10, 27, 29] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [10, 29, 39] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 29, 46] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 29, 63] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [10, 30, 39] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [10, 30, 63] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [10, 33, 46] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [10, 39, 46] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [10, 39, 63] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [10, 46, 51] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [10, 46, 63] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 23] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 29] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [12, 15, 46] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [12, 15, 51] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [12, 15, 63] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [12, 18, 30] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [12, 18, 63] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [12, 23, 27] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 23, 29] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [12, 23, 30] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 23, 39] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [12, 23, 46] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [12, 23, 63] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [12, 27, 30] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [12, 29, 33] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [12, 29, 63] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [12, 39, 46] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [12, 39, 51] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [12, 39, 63] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [12, 46, 63] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [12, 51, 63] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 29] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [15, 17, 30] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [15, 17, 33] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [15, 17, 46] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 29] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [15, 18, 30] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 18, 34] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [15, 18, 43] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [15, 18, 46] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [15, 18, 63] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 23, 29] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [15, 23, 30] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [15, 23, 46] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [15, 23, 63] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 27, 29] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 27, 63] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 29, 30] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 29, 33] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 29, 34] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 29, 39] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 29, 43] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 29, 46] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 29, 51] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 29, 63] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [15, 30, 34] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 30, 43] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 30, 46] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 30, 51] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [15, 30, 63] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [15, 33, 46] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [15, 34, 46] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 39, 46] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [15, 43, 46] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 43, 63] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 46, 51] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [15, 46, 63] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 51, 63] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 29, 30] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 29, 63] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 30, 39] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 30, 46] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 30, 63] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 23, 29] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [18, 23, 30] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [18, 23, 46] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 29, 46] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 29, 63] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 30, 39] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [18, 30, 43] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [18, 30, 46] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 30, 63] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 34, 63] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [18, 39, 46] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 39, 63] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [18, 43, 63] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 46, 63] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 27, 29] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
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
  have Z7654 := (m.poolC false [23, 30, 39] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 30, 43] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 30, 46] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [23, 30, 51] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 30, 63] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 34, 63] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 39, 46] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 43, 63] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [23, 46, 51] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 46, 63] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [27, 29, 30] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [27, 29, 39] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [27, 29, 46] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [27, 29, 63] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [27, 30, 46] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [27, 30, 63] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [27, 39, 46] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [27, 46, 51] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [27, 46, 63] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [29, 30, 33] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [29, 30, 34] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [29, 30, 51] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [29, 30, 63] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [29, 33, 46] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [29, 33, 63] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [29, 34, 39] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [29, 34, 46] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [29, 34, 63] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [29, 39, 46] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [29, 39, 51] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [29, 39, 63] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [29, 43, 63] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [29, 46, 51] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [29, 46, 63] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [29, 51, 63] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [30, 33, 39] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [30, 33, 63] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [30, 34, 46] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [30, 34, 63] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [30, 39, 46] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [30, 39, 51] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [30, 39, 63] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [30, 43, 63] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [30, 46, 51] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [30, 46, 63] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [30, 51, 63] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [33, 34, 46] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [34, 46, 63] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [39, 46, 63] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [46, 51, 63] [] 0 0 (by decide))
  intro h16 h32 h46 h64 h78 h79 h86 h91 h96 h109 h112 h120 h122 h123 h124
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u46 := posOk (f:=f) (i:=46) ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mpr h46)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u79 := posOk (f:=f) (i:=79) ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mpr h79)
  have u86 := posOk (f:=f) (i:=86) ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mpr h86)
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u109 := negOk (f:=f) (i:=109) (fun eq => h109 ((cell (p:=z) (x:=44) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
  have u1 := Z1
  have u65 := Z2
  have u4 := Z141
  have u68 := Z142
  have u15 := (R u79 Z705 79)
  have u22 := (R u86 Z1076 86)
  have u110 := (R u46 Z2348 46)
  have u53 := Z2719
  have u117 := Z2720
  have u57 := Z2912
  have u121 := Z2913
  have u60 := (R u124 Z3052 124)
  have good : Claims4 f s40217 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z3635,(R Z7298 u16 16),(R u1 Z4 1)⟩,⟨Z914,(R Z4774 u78 78),Z914,Z914⟩,⟨Z1762,Z5550,Z1762,Z1762⟩,⟨Z2598,Z6506,Z2598,Z2598⟩⟩,⟨⟨(R u68 Z170 68),Z3840,(R Z7451 u16 16),(R u68 Z170 68)⟩,⟨(R u86 Z1119 86),(R Z4859 u78 78),(R u86 Z1119 86),(R u86 Z1119 86)⟩,⟨Z1962,(R Z5737 u112 112),Z1962,Z1962⟩,⟨Z2753,(R Z6778 u64 64),Z2753,Z2753⟩⟩,⟨⟨(R u1 Z389 1),(R Z4239 u120 120),(R Z7626 u64 64),(R u1 Z389 1)⟩,⟨Z1288,Z5259,Z1288,Z1288⟩,⟨(R (R Z2082 u112 112) u120 120),(R (R Z5849 u112 112) u120 120),(R (R Z2082 u112 112) u120 120),(R (R Z2082 u112 112) u120 120)⟩,⟨(R u57 Z3010 57),Z6953,(R u57 Z3010 57),(R u57 Z3010 57)⟩⟩,⟨⟨(R Z621 u15 15),(R Z4524 u109 109),(R Z7768 u64 64),(R Z621 u15 15)⟩,⟨(R u32 Z1504 32),(R Z5401 u112 112),(R u32 Z1504 32),(R u32 Z1504 32)⟩,⟨(R u124 Z2282 124),Z6222,(R u124 Z2282 124),(R u124 Z2282 124)⟩,⟨Z3378,Z7119,Z3378,Z3378⟩⟩⟩,⟨⟨⟨(R u65 Z22 65),Z3691,(R Z7361 u64 64),(R u65 Z22 65)⟩,⟨(R Z969 u91 91),(R (R Z4792 u78 78) u112 112),(R Z969 u91 91),(R Z969 u91 91)⟩,⟨Z1808,(R Z5573 u120 120),Z1808,Z1808⟩,⟨Z2658,Z6602,Z2658,Z2658⟩⟩,⟨⟨(R u65 Z214 65),Z3883,(R Z7472 u16 16),(R u65 Z214 65)⟩,⟨Z1137,(R (R Z4877 u78 78) u109 109),Z1137,Z1137⟩,⟨Z1990,(R Z5773 u112 112),Z1990,Z1990⟩,⟨(R u53 Z2809 53),Z6803,(R u53 Z2809 53),(R u53 Z2809 53)⟩⟩,⟨⟨Z459,Z4292,Z7654,Z459⟩,⟨Z1328,(R Z5286 u109 109),Z1328,Z1328⟩,⟨Z2151,Z5962,Z2151,Z2151⟩,⟨(R u57 (R u53 Z3116 53) 57),(R Z7000 u64 64),(R u57 (R u53 Z3116 53) 57),(R u57 (R u53 Z3116 53) 57)⟩⟩,⟨⟨(R u79 Z734 79),Z4602,Z7805,(R u79 Z734 79)⟩,⟨(R u32 Z1557 32),(R (R Z5447 u91 91) u112 112),(R u32 Z1557 32),(R u32 Z1557 32)⟩,⟨(R u46 Z2357 46),(R Z6302 u16 16),(R u46 Z2357 46),(R u46 Z2357 46)⟩,⟨Z3425,Z7170,Z3425,Z3425⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z39 1) 4),Z3754,(R Z7413 u16 16),(R u4 (R u1 Z39 1) 4)⟩,⟨(R u68 Z1008 68),(R (R Z4811 u78 78) u91 91),(R u68 Z1008 68),(R u68 Z1008 68)⟩,⟨(R u4 Z1838 4),(R Z5673 u112 112),(R u4 Z1838 4),(R u4 Z1838 4)⟩,⟨(R u124 Z2700 124),Z6678,(R u124 Z2700 124),(R u124 Z2700 124)⟩⟩,⟨⟨(R Z302 u15 15),(R Z4005 u78 78),Z7506,(R Z302 u15 15)⟩,⟨Z1167,(R (R Z4899 u78 78) u120 120),Z1167,Z1167⟩,⟨Z2014,(R (R Z5798 u112 112) u120 120),Z2014,Z2014⟩,⟨Z2866,(R Z6855 u64 64),Z2866,Z2866⟩⟩,⟨⟨(R Z515 u15 15),(R (R Z4344 u91 91) u112 112),(R Z7686 u64 64),(R Z515 u15 15)⟩,⟨(R u32 Z1395 32),(R (R Z5319 u91 91) u109 109),(R u32 Z1395 32),(R u32 Z1395 32)⟩,⟨Z2207,(R Z6042 u16 16),Z2207,Z2207⟩,⟨(R Z3234 u64 64),(R Z7053 u16 16),(R Z3234 u64 64),(R Z3234 u64 64)⟩⟩,⟨⟨(R u79 Z750 79),(R Z4654 u112 112),(R u79 Z750 79),(R u79 Z750 79)⟩,⟨(R u32 Z1611 32),(R (R Z5477 u91 91) u120 120),(R u32 Z1611 32),(R u32 Z1611 32)⟩,⟨Z2406,Z6362,Z2406,Z2406⟩,⟨Z3505,Z7205,Z3505,Z3505⟩⟩⟩,⟨⟨⟨(R u4 Z153 4),Z3794,(R Z7432 u16 16),(R u4 Z153 4)⟩,⟨(R u117 Z1064 117),(R (R Z4841 u78 78) u109 109),(R u117 Z1064 117),(R u117 Z1064 117)⟩,⟨(R u117 Z1900 117),(R Z5709 u109 109),(R u117 Z1900 117),(R u117 Z1900 117)⟩,⟨(R u53 Z2736 53),Z6738,(R u53 Z2736 53),(R u53 Z2736 53)⟩⟩,⟨⟨(R u4 Z341 4),(R Z4044 u78 78),Z7575,(R u4 Z341 4)⟩,⟨(R u32 Z1200 32),(R (R Z5215 u91 91) u112 112),(R u32 Z1200 32),(R u32 Z1200 32)⟩,⟨Z2036,(R Z5826 u109 109),Z2036,Z2036⟩,⟨(R u57 Z2927 57),Z6914,(R u57 Z2927 57),(R u57 Z2927 57)⟩⟩,⟨⟨(R u68 Z580 68),(R Z4406 u120 120),(R Z7731 u64 64),(R u68 Z580 68)⟩,⟨Z1471,Z5376,Z1471,Z1471⟩,⟨(R Z2239 u123 123),Z6138,(R Z2239 u123 123),(R Z2239 u123 123)⟩,⟨Z3325,(R Z7077 u16 16),Z3325,Z3325⟩⟩,⟨⟨(R u65 Z854 65),(R Z4695 u120 120),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨(R u65 Z1703 65),(R Z5502 u91 91),(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨Z2459,Z6442,Z2459,Z2459⟩,⟨Z3589,(R Z7256 u64 64),Z3589,Z3589⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3642,(R Z7305 u16 16),(R u1 Z9 1)⟩,⟨Z938,(R Z4778 u78 78),Z938,Z938⟩,⟨Z1773,Z5558,Z1773,Z1773⟩,⟨(R Z2608 u122 122),Z6538,(R Z2608 u122 122),(R Z2608 u122 122)⟩⟩,⟨⟨(R u68 Z174 68),Z3866,(R Z7456 u16 16),(R u68 Z174 68)⟩,⟨(R u86 Z1123 86),(R Z4863 u78 78),(R u86 Z1123 86),(R u86 Z1123 86)⟩,⟨(R Z1971 u110 110),(R Z5749 u120 120),(R Z1971 u110 110),(R Z1971 u110 110)⟩,⟨(R u53 Z2758 53),(R Z6782 u16 16),(R u53 Z2758 53),(R u53 Z2758 53)⟩⟩,⟨⟨(R u65 Z415 65),(R Z4254 u91 91),Z7637,(R u65 Z415 65)⟩,⟨Z1302,Z5266,Z1302,Z1302⟩,⟨(R u57 Z2095 57),Z5856,(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨(R u57 Z3014 57),(R Z6970 u64 64),(R u57 Z3014 57),(R u57 Z3014 57)⟩⟩,⟨⟨Z657,(R Z4539 u120 120),(R Z7781 u64 64),Z657⟩,⟨(R u32 Z1512 32),Z5407,(R u32 Z1512 32),(R u32 Z1512 32)⟩,⟨(R u46 Z2302 46),(R Z6234 u16 16),(R u46 Z2302 46),(R u46 Z2302 46)⟩,⟨Z3385,Z7126,Z3385,Z3385⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3725,(R Z7396 u64 64),(R u65 Z26 65)⟩,⟨(R u4 Z978 4),(R Z4797 u78 78),(R u4 Z978 4),(R u4 Z978 4)⟩,⟨Z1816,(R Z5583 u120 120),Z1816,Z1816⟩,⟨(R Z2663 u123 123),Z6622,(R Z2663 u123 123),(R Z2663 u123 123)⟩⟩,⟨⟨Z228,(R Z3959 u120 120),(R (R Z7478 u16 16) u64 64),Z228⟩,⟨Z1151,(R (R Z4882 u78 78) u109 109),Z1151,Z1151⟩,⟨Z2001,(R Z5779 u120 120),Z2001,Z2001⟩,⟨(R u53 Z2819 53),Z6820,(R u53 Z2819 53),(R u53 Z2819 53)⟩⟩,⟨⟨Z466,Z4306,(R Z7659 u64 64),Z466⟩,⟨(R Z1338 u122 122),(R Z5291 u109 109),(R Z1338 u122 122),(R Z1338 u122 122)⟩,⟨Z2171,Z5978,Z2171,Z2171⟩,⟨(R u121 (R u117 Z3142 117) 121),(R Z7008 u64 64),(R u121 (R u117 Z3142 117) 121),(R u121 (R u117 Z3142 117) 121)⟩⟩,⟨⟨(R u79 Z738 79),(R (R Z4622 u109 109) u112 112),(R Z7822 u64 64),(R u79 Z738 79)⟩,⟨Z1564,(R Z5452 u91 91),Z1564,Z1564⟩,⟨(R u46 Z2361 46),(R Z6318 u16 16),(R u46 Z2361 46),(R u46 Z2361 46)⟩,⟨Z3441,(R Z7187 u64 64),Z3441,Z3441⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z65 65) 68),Z3762,(R Z7418 u16 16),(R u68 (R u65 Z65 65) 68)⟩,⟨(R u68 Z1015 68),(R Z4816 u78 78),(R u68 Z1015 68),(R u68 Z1015 68)⟩,⟨(R u68 Z1854 68),(R (R Z5683 u109 109) u120 120),(R u68 Z1854 68),(R u68 Z1854 68)⟩,⟨(R Z2715 u120 120),(R Z6710 u64 64),(R Z2715 u120 120),(R Z2715 u120 120)⟩⟩,⟨⟨(R Z307 u15 15),(R Z4012 u78 78),Z7516,(R Z307 u15 15)⟩,⟨Z1174,Z5194,Z1174,Z1174⟩,⟨Z2021,(R Z5803 u120 120),Z2021,Z2021⟩,⟨(R Z2880 u64 64),Z6871,(R Z2880 u64 64),(R Z2880 u64 64)⟩⟩,⟨⟨(R u79 Z526 79),(R Z4362 u91 91),Z7694,(R u79 Z526 79)⟩,⟨(R u32 Z1405 32),(R Z5332 u109 109),(R u32 Z1405 32),(R u32 Z1405 32)⟩,⟨Z2215,Z6062,Z2215,Z2215⟩,⟨Z3246,Z7058,Z3246,Z3246⟩⟩,⟨⟨(R u79 Z754 79),(R (R Z4659 u112 112) u120 120),(R u79 Z754 79),(R u79 Z754 79)⟩,⟨(R (R u32 (R Z1629 u16 16) 32) u64 64),(R (R Z5482 u91 91) u109 109),(R (R u32 (R Z1629 u16 16) 32) u64 64),(R (R u32 (R Z1629 u16 16) 32) u64 64)⟩,⟨Z2413,Z6379,Z2413,Z2413⟩,⟨Z3539,Z7224,Z3539,Z3539⟩⟩⟩,⟨⟨⟨(R u4 Z157 4),Z3803,(R Z7437 u16 16),(R u4 Z157 4)⟩,⟨(R u86 Z1103 86),(R (R Z4845 u78 78) u120 120),(R u86 Z1103 86),(R u86 Z1103 86)⟩,⟨(R u117 Z1913 117),Z5720,(R u117 Z1913 117),(R u117 Z1913 117)⟩,⟨(R u117 Z2740 117),Z6746,(R u117 Z2740 117),(R u117 Z2740 117)⟩⟩,⟨⟨(R u68 Z361 68),(R Z4194 u91 91),Z7582,(R u68 Z361 68)⟩,⟨(R u86 Z1211 86),(R Z5220 u91 91),(R u86 Z1211 86),(R u86 Z1211 86)⟩,⟨Z2046,(R Z5831 u109 109),Z2046,Z2046⟩,⟨(R u121 Z2940 121),Z6923,(R u121 Z2940 121),(R u121 Z2940 121)⟩⟩,⟨⟨(R u68 Z587 68),Z4420,(R Z7740 u64 64),(R u68 Z587 68)⟩,⟨Z1476,(R Z5383 u112 112),Z1476,Z1476⟩,⟨Z2243,Z6158,Z2243,Z2243⟩,⟨Z3339,Z7083,Z3339,Z3339⟩⟩,⟨⟨Z879,Z4708,Z879,Z879⟩,⟨Z1734,Z5521,Z1734,Z1734⟩,⟨(R u57 (R u53 Z2512 53) 57),Z6456,(R u57 (R u53 Z2512 53) 57),(R u57 (R u53 Z2512 53) 57)⟩,⟨Z3595,(R Z7264 u64 64),Z3595,Z3595⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3649,Z7332,(R u1 Z13 1)⟩,⟨Z944,(R Z4783 u78 78),Z944,Z944⟩,⟨Z1789,(R (R Z5562 u109 109) u120 120),Z1789,Z1789⟩,⟨Z2613,(R Z6566 u64 64),Z2613,Z2613⟩⟩,⟨⟨(R u1 Z186 1),Z3875,(R Z7461 u16 16),(R u1 Z186 1)⟩,⟨(R u86 Z1127 86),(R (R Z4868 u78 78) u109 109),(R u86 Z1127 86),(R u86 Z1127 86)⟩,⟨(R Z1975 u110 110),(R (R Z5761 u109 109) u112 112),(R Z1975 u110 110),(R Z1975 u110 110)⟩,⟨(R u117 Z2785 117),(R Z6786 u16 16),(R u117 Z2785 117),(R u117 Z2785 117)⟩⟩,⟨⟨(R u65 Z424 65),Z4274,Z7643,(R u65 Z424 65)⟩,⟨Z1315,(R Z5273 u120 120),Z1315,Z1315⟩,⟨(R u121 Z2123 121),(R Z5864 u120 120),(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨(R u124 Z3097 124),Z6979,(R u124 Z3097 124),(R u124 Z3097 124)⟩⟩,⟨⟨(R u46 Z661 46),(R Z4574 u120 120),(R Z7790 u64 64),(R u46 Z661 46)⟩,⟨(R u86 Z1531 86),(R Z5414 u120 120),(R u86 Z1531 86),(R u86 Z1531 86)⟩,⟨(R u46 Z2349 46),Z6262,(R u46 Z2349 46),(R u46 Z2349 46)⟩,⟨Z3412,(R Z7136 u64 64),Z3412,Z3412⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3732,(R Z7401 u16 16),(R u65 Z30 65)⟩,⟨(R u4 Z986 4),(R (R Z4802 u78 78) u91 91),(R u4 Z986 4),(R u4 Z986 4)⟩,⟨(R u4 Z1825 4),Z5657,(R u4 Z1825 4),(R u4 Z1825 4)⟩,⟨Z2669,Z6642,Z2669,Z2669⟩⟩,⟨⟨(R Z253 u22 22),(R Z3987 u78 78),(R Z7486 u16 16),(R Z253 u22 22)⟩,⟨Z1157,(R (R Z4887 u78 78) u112 112),Z1157,Z1157⟩,⟨Z2005,Z5788,Z2005,Z2005⟩,⟨(R u117 Z2843 117),(R Z6828 u64 64),(R u117 Z2843 117),(R u117 Z2843 117)⟩⟩,⟨⟨(R Z487 u78 78),(R Z4328 u91 91),Z7667,(R Z487 u78 78)⟩,⟨Z1347,(R Z5296 u112 112),Z1347,Z1347⟩,⟨(R Z2186 u122 122),Z5998,(R Z2186 u122 122),(R Z2186 u122 122)⟩,⟨Z3199,(R Z7021 u64 64),Z3199,Z3199⟩⟩,⟨⟨(R u79 Z742 79),(R Z4628 u109 109),(R Z7852 u64 64),(R u79 Z742 79)⟩,⟨(R Z1579 u15 15),(R Z5462 u91 91),(R Z1579 u15 15),(R Z1579 u15 15)⟩,⟨(R u46 Z2365 46),(R Z6338 u16 16),(R u46 Z2365 46),(R u46 Z2365 46)⟩,⟨Z3489,(R Z7191 u16 16),Z3489,Z3489⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z91 1) 4),Z3778,(R Z7423 u16 16),(R u4 (R u1 Z91 1) 4)⟩,⟨(R u53 Z1038 53),(R Z4820 u78 78),(R u53 Z1038 53),(R u53 Z1038 53)⟩,⟨(R u68 Z1862 68),(R Z5688 u112 112),(R u68 Z1862 68),(R u68 Z1862 68)⟩,⟨(R u53 Z2724 53),Z6719,(R u53 Z2724 53),(R u53 Z2724 53)⟩⟩,⟨⟨(R u79 Z321 79),(R (R Z4021 u78 78) u112 112),Z7533,(R u79 Z321 79)⟩,⟨Z1178,Z5202,Z1178,Z1178⟩,⟨Z2025,Z5816,Z2025,Z2025⟩,⟨(R Z2884 u64 64),(R Z6886 u16 16),(R Z2884 u64 64),(R Z2884 u64 64)⟩⟩,⟨⟨(R u4 Z548 4),Z4374,Z7702,(R u4 Z548 4)⟩,⟨(R u124 Z1436 124),Z5352,(R u124 Z1436 124),(R u124 Z1436 124)⟩,⟨Z2220,Z6090,Z2220,Z2220⟩,⟨(R Z3259 u123 123),(R Z7067 u64 64),(R Z3259 u123 123),(R Z3259 u123 123)⟩⟩,⟨⟨(R (R (R Z810 u78 78) u96 96) u112 112),(R Z4670 u112 112),(R (R (R Z810 u78 78) u96 96) u112 112),(R (R (R Z810 u78 78) u96 96) u112 112)⟩,⟨Z1659,(R (R Z5488 u91 91) u112 112),Z1659,Z1659⟩,⟨(R Z2425 u15 15),Z6406,(R Z2425 u15 15),(R Z2425 u15 15)⟩,⟨Z3566,Z7232,Z3566,Z3566⟩⟩⟩,⟨⟨⟨(R u68 Z162 68),Z3827,(R Z7442 u16 16),(R u68 Z162 68)⟩,⟨(R u86 Z1108 86),(R Z4850 u78 78),(R u86 Z1108 86),(R u86 Z1108 86)⟩,⟨(R u46 Z1935 46),(R (R Z5725 u109 109) u112 112),(R u46 Z1935 46),(R u46 Z1935 46)⟩,⟨(R u117 Z2744 117),Z6761,(R u117 Z2744 117),(R u117 Z2744 117)⟩⟩,⟨⟨(R u68 Z371 68),Z4210,Z7599,(R u68 Z371 68)⟩,⟨(R u57 Z1242 57),(R Z5228 u112 112),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨Z2053,(R Z5838 u112 112),Z2053,Z2053⟩,⟨(R u121 Z2944 121),(R Z6936 u16 16),(R u121 Z2944 121),(R u121 Z2944 121)⟩⟩,⟨⟨Z595,(R Z4486 u112 112),Z7751,Z595⟩,⟨Z1495,(R Z5391 u109 109),Z1495,Z1495⟩,⟨Z2264,Z6178,Z2264,Z2264⟩,⟨Z3353,Z7093,Z3353,Z3353⟩⟩,⟨⟨(R Z890 u22 22),(R Z4718 u120 120),(R Z890 u22 22),(R Z890 u22 22)⟩,⟨Z1743,Z5530,Z1743,Z1743⟩,⟨(R u121 (R u117 Z2550 117) 121),Z6470,(R u121 (R u117 Z2550 117) 121),(R u121 (R u117 Z2550 117) 121)⟩,⟨Z3614,Z7275,Z3614,Z3614⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3683,Z7340,(R u1 Z17 1)⟩,⟨(R Z964 u91 91),(R Z4788 u78 78),(R Z964 u91 91),(R Z964 u91 91)⟩,⟨Z1799,(R Z5567 u112 112),Z1799,Z1799⟩,⟨Z2639,Z6590,Z2639,Z2639⟩⟩,⟨⟨(R u65 Z207 65),Z3879,(R Z7466 u16 16),(R u65 Z207 65)⟩,⟨Z1132,(R (R Z4872 u78 78) u120 120),Z1132,Z1132⟩,⟨Z1981,(R Z5768 u112 112),Z1981,Z1981⟩,⟨(R u117 (R u86 Z2789 86) 117),(R Z6791 u16 16),(R u117 (R u86 Z2789 86) 117),(R u117 (R u86 Z2789 86) 117)⟩⟩,⟨⟨(R u65 Z431 65),(R Z4283 u109 109),Z7647,(R u65 Z431 65)⟩,⟨Z1320,(R Z5278 u112 112),Z1320,Z1320⟩,⟨(R u46 Z2141 46),Z5903,(R u46 Z2141 46),(R u46 Z2141 46)⟩,⟨(R u124 (R (R Z3101 u122 122) u123 123) 124),Z6989,(R u124 (R (R Z3101 u122 122) u123 123) 124),(R u124 (R (R Z3101 u122 122) u123 123) 124)⟩⟩,⟨⟨(R u46 Z671 46),(R Z4591 u109 109),Z7797,(R u46 Z671 46)⟩,⟨(R (R Z1549 u78 78) u96 96),(R (R Z5424 u91 91) u112 112),(R (R Z1549 u78 78) u96 96),(R (R Z1549 u78 78) u96 96)⟩,⟨(R u46 Z2353 46),(R Z6290 u64 64),(R u46 Z2353 46),(R u46 Z2353 46)⟩,⟨Z3418,Z7146,Z3418,Z3418⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3738,(R Z7408 u16 16),(R u65 Z34 65)⟩,⟨(R u68 Z999 68),(R (R (R Z4806 u78 78) u91 91) u112 112),(R u68 Z999 68),(R u68 Z999 68)⟩,⟨(R u4 Z1833 4),(R Z5664 u109 109),(R u4 Z1833 4),(R u4 Z1833 4)⟩,⟨(R Z2690 u60 60),Z6662,(R Z2690 u60 60),(R Z2690 u60 60)⟩⟩,⟨⟨(R u86 Z270 86),(R Z3994 u78 78),Z7495,(R u86 Z270 86)⟩,⟨Z1162,(R Z4893 u78 78),Z1162,Z1162⟩,⟨Z2010,(R Z5794 u109 109),Z2010,Z2010⟩,⟨(R u117 Z2847 117),Z6842,(R u117 Z2847 117),(R u117 Z2847 117)⟩⟩,⟨⟨(R Z492 u78 78),(R (R Z4338 u91 91) u109 109),Z7676,(R Z492 u78 78)⟩,⟨Z1363,(R Z5303 u120 120),Z1363,Z1363⟩,⟨Z2190,Z6018,Z2190,Z2190⟩,⟨(R (R Z3209 u110 110) u122 122),(R Z7035 u64 64),(R (R Z3209 u110 110) u122 122),(R (R Z3209 u110 110) u122 122)⟩⟩,⟨⟨(R u79 Z746 79),(R Z4644 u109 109),(R u79 Z746 79),(R u79 Z746 79)⟩,⟨(R u79 Z1599 79),(R Z5472 u91 91),(R u79 Z1599 79),(R u79 Z1599 79)⟩,⟨Z2401,(R (R Z6348 u16 16) u64 64),Z2401,Z2401⟩,⟨Z3498,(R Z7197 u16 16),Z3498,Z3498⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z117 65) 68),Z3787,(R Z7427 u16 16),(R u68 (R u65 Z117 65) 68)⟩,⟨(R u117 (R u86 Z1056 86) 117),(R Z4825 u78 78),(R u117 (R u86 Z1056 86) 117),(R u117 (R u86 Z1056 86) 117)⟩,⟨(R u53 Z1874 53),Z5696,(R u53 Z1874 53),(R u53 Z1874 53)⟩,⟨(R u53 Z2729 53),(R Z6733 u16 16),(R u53 Z2729 53),(R u53 Z2729 53)⟩⟩,⟨⟨Z330,(R Z4030 u78 78),Z7567,Z330⟩,⟨Z1182,(R Z5208 u91 91),Z1182,Z1182⟩,⟨Z2029,(R (R Z5821 u109 109) u112 112),Z2029,Z2029⟩,⟨(R u57 Z2917 57),Z6895,(R u57 Z2917 57),(R u57 Z2917 57)⟩⟩,⟨⟨(R u4 Z561 4),(R Z4393 u112 112),Z7710,(R u4 Z561 4)⟩,⟨Z1455,(R Z5366 u112 112),Z1455,Z1455⟩,⟨Z2230,Z6118,Z2230,Z2230⟩,⟨(R u124 Z3291 124),(R Z7071 u16 16),(R u124 Z3291 124),(R u124 Z3291 124)⟩⟩,⟨⟨(R u65 Z843 65),(R Z4679 u120 120),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R u65 Z1692 65),(R (R Z5493 u91 91) u112 112),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R u79 Z2447 79),Z6422,(R u79 Z2447 79),(R u79 Z2447 79)⟩,⟨Z3579,Z7242,Z3579,Z3579⟩⟩⟩,⟨⟨⟨(R u68 Z166 68),Z3832,(R Z7446 u16 16),(R u68 Z166 68)⟩,⟨(R u86 Z1115 86),(R Z4854 u78 78),(R u86 Z1115 86),(R u86 Z1115 86)⟩,⟨Z1947,(R Z5732 u112 112),Z1947,Z1947⟩,⟨(R u117 Z2749 117),Z6769,(R u117 Z2749 117),(R u117 Z2749 117)⟩⟩,⟨⟨(R u68 Z378 68),(R Z4226 u112 112),Z7606,(R u68 Z378 68)⟩,⟨(R u121 Z1271 121),(R Z5250 u109 109),(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨(R Z2078 u112 112),(R (R Z5843 u112 112) u120 120),(R Z2078 u112 112),(R Z2078 u112 112)⟩,⟨(R u57 Z2953 57),(R Z6941 u16 16),(R u57 Z2953 57),(R u57 Z2953 57)⟩⟩,⟨⟨Z607,Z4506,(R Z7758 u64 64),Z607⟩,⟨Z1499,(R Z5396 u109 109),Z1499,Z1499⟩,⟨Z2270,Z6202,Z2270,Z2270⟩,⟨Z3372,Z7109,Z3372,Z3372⟩⟩,⟨⟨Z899,(R (R Z4769 u78 78) u91 91),Z899,Z899⟩,⟨Z1750,Z5540,Z1750,Z1750⟩,⟨Z2575,(R Z6492 u64 64),Z2575,Z2575⟩,⟨Z3619,(R Z7291 u64 64),Z3619,Z3619⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3637,(R Z7301 u16 16),(R u1 Z5 1)⟩,⟨Z917,(R Z4775 u78 78),Z917,Z917⟩,⟨Z1763,(R Z5551 u109 109),Z1763,Z1763⟩,⟨Z2599,Z6522,Z2599,Z2599⟩⟩,⟨⟨(R u68 Z171 68),Z3841,(R (R Z7452 u16 16) u64 64),(R u68 Z171 68)⟩,⟨(R u86 Z1120 86),(R (R Z4860 u78 78) u109 109),(R u86 Z1120 86),(R u86 Z1120 86)⟩,⟨Z1963,Z5745,Z1963,Z1963⟩,⟨(R u53 Z2754 53),(R Z6779 u16 16),(R u53 Z2754 53),(R u53 Z2754 53)⟩⟩,⟨⟨(R u1 Z392 1),Z4246,(R Z7631 u64 64),(R u1 Z392 1)⟩,⟨Z1290,(R Z5260 u109 109),Z1290,Z1290⟩,⟨Z2083,(R Z5852 u112 112),Z2083,Z2083⟩,⟨(R u57 Z3011 57),Z6956,(R u57 Z3011 57),(R u57 Z3011 57)⟩⟩,⟨⟨(R u79 Z637 79),(R Z4526 u112 112),Z7770,(R u79 Z637 79)⟩,⟨Z1506,(R Z5402 u112 112),Z1506,Z1506⟩,⟨(R u124 Z2284 124),Z6224,(R u124 Z2284 124),(R u124 Z2284 124)⟩,⟨Z3380,Z7120,Z3380,Z3380⟩⟩⟩,⟨⟨⟨(R u65 Z23 65),Z3696,Z7385,(R u65 Z23 65)⟩,⟨Z970,(R Z4793 u78 78),Z970,Z970⟩,⟨Z1813,Z5575,Z1813,Z1813⟩,⟨(R Z2660 u123 123),Z6606,(R Z2660 u123 123),(R Z2660 u123 123)⟩⟩,⟨⟨(R u65 Z218 65),Z3884,(R Z7474 u16 16),(R u65 Z218 65)⟩,⟨Z1139,(R (R Z4878 u78 78) u109 109),Z1139,Z1139⟩,⟨Z1995,(R Z5775 u120 120),Z1995,Z1995⟩,⟨(R u53 Z2810 53),Z6809,(R u53 Z2810 53),(R u53 Z2810 53)⟩⟩,⟨⟨Z461,Z4294,Z7655,Z461⟩,⟨Z1331,(R Z5287 u109 109),Z1331,Z1331⟩,⟨(R u46 Z2154 46),Z5966,(R u46 Z2154 46),(R u46 Z2154 46)⟩,⟨(R u57 (R u53 Z3122 53) 57),Z7003,(R u57 (R u53 Z3122 53) 57),(R u57 (R u53 Z3122 53) 57)⟩⟩,⟨⟨(R u79 Z735 79),(R Z4606 u120 120),Z7806,(R u79 Z735 79)⟩,⟨(R u32 Z1558 32),(R Z5448 u91 91),(R u32 Z1558 32),(R u32 Z1558 32)⟩,⟨(R u46 Z2358 46),(R Z6306 u16 16),(R u46 Z2358 46),(R u46 Z2358 46)⟩,⟨Z3427,(R Z7171 u64 64),Z3427,Z3427⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z62 65) 68),Z3756,(R Z7414 u16 16),(R u68 (R u65 Z62 65) 68)⟩,⟨(R u68 Z1010 68),(R (R Z4812 u78 78) u91 91),(R u68 Z1010 68),(R u68 Z1010 68)⟩,⟨(R u68 Z1848 68),(R (R Z5680 u109 109) u112 112),(R u68 Z1848 68),(R u68 Z1848 68)⟩,⟨(R u124 Z2701 124),Z6702,(R u124 Z2701 124),(R u124 Z2701 124)⟩⟩,⟨⟨(R Z303 u15 15),(R Z4007 u78 78),(R Z7511 u64 64),(R Z303 u15 15)⟩,⟨Z1169,(R (R Z4900 u78 78) u120 120),Z1169,Z1169⟩,⟨Z2016,(R Z5800 u112 112),Z2016,Z2016⟩,⟨Z2871,Z6860,Z2871,Z2871⟩⟩,⟨⟨Z517,(R Z4346 u91 91),(R Z7687 u64 64),Z517⟩,⟨Z1396,(R (R Z5320 u91 91) u112 112),Z1396,Z1396⟩,⟨Z2210,Z6050,Z2210,Z2210⟩,⟨(R Z3235 u64 64),Z7054,(R Z3235 u64 64),(R Z3235 u64 64)⟩⟩,⟨⟨(R u79 Z751 79),(R Z4656 u112 112),(R u79 Z751 79),(R u79 Z751 79)⟩,⟨(R u32 Z1617 32),(R Z5479 u91 91),(R u32 Z1617 32),(R u32 Z1617 32)⟩,⟨Z2407,Z6370,Z2407,Z2407⟩,⟨Z3506,Z7212,Z3506,Z3506⟩⟩⟩,⟨⟨⟨(R u4 Z154 4),Z3799,(R (R Z7433 u16 16) u64 64),(R u4 Z154 4)⟩,⟨(R u117 Z1065 117),(R (R Z4842 u78 78) u112 112),(R u117 Z1065 117),(R u117 Z1065 117)⟩,⟨(R u117 Z1903 117),(R Z5717 u109 109),(R u117 Z1903 117),(R u117 Z1903 117)⟩,⟨(R u117 Z2737 117),Z6740,(R u117 Z2737 117),(R u117 Z2737 117)⟩⟩,⟨⟨(R u4 Z346 4),(R Z4046 u78 78),Z7576,(R u4 Z346 4)⟩,⟨(R u32 Z1202 32),(R Z5216 u91 91),(R u32 Z1202 32),(R u32 Z1202 32)⟩,⟨Z2038,(R Z5827 u109 109),Z2038,Z2038⟩,⟨(R u57 Z2928 57),(R Z6917 u16 16),(R u57 Z2928 57),(R u57 Z2928 57)⟩⟩,⟨⟨(R u68 Z581 68),(R Z4407 u120 120),Z7733,(R u68 Z581 68)⟩,⟨Z1472,(R Z5378 u120 120),Z1472,Z1472⟩,⟨(R Z2240 u123 123),Z6142,(R Z2240 u123 123),(R Z2240 u123 123)⟩,⟨Z3327,(R Z7079 u16 16),Z3327,Z3327⟩⟩,⟨⟨Z859,Z4702,Z859,Z859⟩,⟨Z1706,(R (R Z5504 u91 91) u120 120),Z1706,Z1706⟩,⟨(R u46 Z2465 46),(R Z6446 u64 64),(R u46 Z2465 46),(R u46 Z2465 46)⟩,⟨Z3591,Z7259,Z3591,Z3591⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z10 1),Z3644,(R (R Z7306 u16 16) u64 64),(R u1 Z10 1)⟩,⟨Z940,(R Z4779 u78 78),Z940,Z940⟩,⟨Z1782,(R (R Z5559 u109 109) u112 112),Z1782,Z1782⟩,⟨Z2609,Z6542,Z2609,Z2609⟩⟩,⟨⟨Z175,Z3868,(R Z7458 u16 16),Z175⟩,⟨(R u86 Z1124 86),(R (R Z4864 u78 78) u120 120),(R u86 Z1124 86),(R u86 Z1124 86)⟩,⟨(R Z1972 u110 110),(R Z5753 u109 109),(R Z1972 u110 110),(R Z1972 u110 110)⟩,⟨(R u53 Z2759 53),(R Z6783 u16 16),(R u53 Z2759 53),(R u53 Z2759 53)⟩⟩,⟨⟨(R u65 Z418 65),(R Z4256 u91 91),Z7640,(R u65 Z418 65)⟩,⟨Z1305,Z5267,Z1305,Z1305⟩,⟨(R u121 Z2112 121),(R Z5858 u120 120),(R u121 Z2112 121),(R u121 Z2112 121)⟩,⟨(R u57 Z3015 57),Z6971,(R u57 Z3015 57),(R u57 Z3015 57)⟩⟩,⟨⟨Z658,Z4546,Z7784,Z658⟩,⟨(R u32 Z1513 32),Z5410,(R u32 Z1513 32),(R u32 Z1513 32)⟩,⟨(R u46 Z2304 46),Z6242,(R u46 Z2304 46),(R u46 Z2304 46)⟩,⟨Z3386,(R Z7127 u64 64),Z3386,Z3386⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3726,(R Z7397 u64 64),(R u65 Z27 65)⟩,⟨(R u4 Z980 4),(R Z4798 u78 78),(R u4 Z980 4),(R u4 Z980 4)⟩,⟨Z1817,Z5586,Z1817,Z1817⟩,⟨(R Z2665 u123 123),(R Z6626 u64 64),(R Z2665 u123 123),(R Z2665 u123 123)⟩⟩,⟨⟨(R Z249 u22 22),(R Z3982 u78 78),(R Z7480 u16 16),(R Z249 u22 22)⟩,⟨Z1153,(R (R Z4883 u78 78) u112 112),Z1153,Z1153⟩,⟨Z2002,Z5782,Z2002,Z2002⟩,⟨(R u53 Z2820 53),Z6821,(R u53 Z2820 53),(R u53 Z2820 53)⟩⟩,⟨⟨Z470,Z4310,Z7661,Z470⟩,⟨(R Z1339 u122 122),(R Z5292 u112 112),(R Z1339 u122 122),(R Z1339 u122 122)⟩,⟨Z2177,Z5982,Z2177,Z2177⟩,⟨(R u121 (R u117 Z3149 117) 121),Z7009,(R u121 (R u117 Z3149 117) 121),(R u121 (R u117 Z3149 117) 121)⟩⟩,⟨⟨(R u79 Z739 79),(R (R Z4623 u109 109) u112 112),(R Z7831 u64 64),(R u79 Z739 79)⟩,⟨Z1566,(R (R Z5456 u91 91) u109 109),Z1566,Z1566⟩,⟨(R u46 Z2362 46),(R Z6322 u16 16),(R u46 Z2362 46),(R u46 Z2362 46)⟩,⟨Z3445,(R Z7188 u16 16),Z3445,Z3445⟩⟩⟩,⟨⟨⟨Z88,Z3763,(R Z7420 u16 16),Z88⟩,⟨(R u68 Z1016 68),(R Z4817 u78 78),(R u68 Z1016 68),(R u68 Z1016 68)⟩,⟨(R u68 Z1857 68),(R Z5685 u109 109),(R u68 Z1857 68),(R u68 Z1857 68)⟩,⟨(R u53 Z2721 53),(R Z6712 u64 64),(R u53 Z2721 53),(R u53 Z2721 53)⟩⟩,⟨⟨(R u79 Z315 79),(R Z4016 u78 78),Z7522,(R u79 Z315 79)⟩,⟨Z1175,Z5197,Z1175,Z1175⟩,⟨Z2022,Z5806,Z2022,Z2022⟩,⟨(R Z2881 u64 64),(R Z6873 u64 64),(R Z2881 u64 64),(R Z2881 u64 64)⟩⟩,⟨⟨(R u79 Z532 79),(R Z4364 u91 91),(R Z7696 u64 64),(R u79 Z532 79)⟩,⟨(R u32 Z1406 32),(R Z5333 u112 112),(R u32 Z1406 32),(R u32 Z1406 32)⟩,⟨Z2216,Z6070,Z2216,Z2216⟩,⟨Z3247,Z7062,Z3247,Z3247⟩⟩,⟨⟨(R u79 Z755 79),(R (R Z4660 u112 112) u120 120),(R u79 Z755 79),(R u79 Z755 79)⟩,⟨(R (R u32 (R Z1630 u16 16) 32) u64 64),(R (R Z5483 u91 91) u109 109),(R (R u32 (R Z1630 u16 16) 32) u64 64),(R (R u32 (R Z1630 u16 16) 32) u64 64)⟩,⟨Z2415,(R Z6398 u64 64),Z2415,Z2415⟩,⟨Z3540,(R Z7226 u64 64),Z3540,Z3540⟩⟩⟩,⟨⟨⟨(R u4 Z158 4),Z3806,(R Z7438 u16 16),(R u4 Z158 4)⟩,⟨(R u86 Z1104 86),(R Z4847 u78 78),(R u86 Z1104 86),(R u86 Z1104 86)⟩,⟨(R Z1919 u109 109),(R Z5721 u120 120),(R Z1919 u109 109),(R Z1919 u109 109)⟩,⟨(R u117 Z2741 117),(R Z6747 u64 64),(R u117 Z2741 117),(R u117 Z2741 117)⟩⟩,⟨⟨(R u68 Z365 68),(R Z4196 u91 91),Z7586,(R u68 Z365 68)⟩,⟨(R (R Z1233 u96 96) u120 120),(R Z5221 u91 91),(R (R Z1233 u96 96) u120 120),(R (R Z1233 u96 96) u120 120)⟩,⟨Z2047,(R (R Z5833 u109 109) u120 120),Z2047,Z2047⟩,⟨(R u121 Z2941 121),(R Z6933 u16 16),(R u121 Z2941 121),(R u121 Z2941 121)⟩⟩,⟨⟨(R u68 Z589 68),Z4470,Z7745,(R u68 Z589 68)⟩,⟨Z1479,Z5388,Z1479,Z1479⟩,⟨Z2247,Z6162,Z2247,Z2247⟩,⟨Z3341,Z7086,Z3341,Z3341⟩⟩,⟨⟨(R Z885 u22 22),(R Z4713 u120 120),(R Z885 u22 22),(R Z885 u22 22)⟩,⟨Z1735,(R Z5524 u109 109),Z1735,Z1735⟩,⟨(R u57 (R u53 Z2518 53) 57),Z6462,(R u57 (R u53 Z2518 53) 57),(R u57 (R u53 Z2518 53) 57)⟩,⟨Z3596,Z7266,Z3596,Z3596⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3651,Z7333,(R u1 Z14 1)⟩,⟨Z947,(R (R Z4784 u78 78) u91 91),Z947,Z947⟩,⟨Z1790,(R Z5564 u109 109),Z1790,Z1790⟩,⟨Z2623,(R Z6568 u64 64),Z2623,Z2623⟩⟩,⟨⟨(R u1 Z192 1),Z3876,(R Z7462 u16 16),(R u1 Z192 1)⟩,⟨(R u86 Z1128 86),(R (R Z4869 u78 78) u112 112),(R u86 Z1128 86),(R u86 Z1128 86)⟩,⟨(R Z1976 u110 110),(R (R Z5764 u109 109) u120 120),(R Z1976 u110 110),(R Z1976 u110 110)⟩,⟨(R u117 (R u86 Z2786 86) 117),(R Z6787 u16 16),(R u117 (R u86 Z2786 86) 117),(R u117 (R u86 Z2786 86) 117)⟩⟩,⟨⟨(R u65 Z427 65),Z4278,Z7644,(R u65 Z427 65)⟩,⟨Z1316,Z5275,Z1316,Z1316⟩,⟨(R u121 Z2125 121),(R Z5865 u120 120),(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨(R u124 Z3098 124),Z6980,(R u124 Z3098 124),(R u124 Z3098 124)⟩⟩,⟨⟨(R u46 Z662 46),Z4582,Z7794,(R u46 Z662 46)⟩,⟨Z1533,Z5417,Z1533,Z1533⟩,⟨(R u46 Z2350 46),Z6266,(R u46 Z2350 46),(R u46 Z2350 46)⟩,⟨Z3413,Z7139,Z3413,Z3413⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3733,(R Z7402 u16 16),(R u65 Z31 65)⟩,⟨(R u4 Z987 4),(R (R Z4803 u78 78) u91 91),(R u4 Z987 4),(R u4 Z987 4)⟩,⟨(R u4 Z1827 4),Z5658,(R u4 Z1827 4),(R u4 Z1827 4)⟩,⟨Z2670,Z6646,Z2670,Z2670⟩⟩,⟨⟨(R Z254 u22 22),(R Z3988 u78 78),(R (R Z7487 u16 16) u64 64),(R Z254 u22 22)⟩,⟨Z1158,(R (R Z4888 u78 78) u112 112),Z1158,Z1158⟩,⟨Z2007,(R (R Z5789 u109 109) u112 112),Z2007,Z2007⟩,⟨(R u117 Z2844 117),Z6833,(R u117 Z2844 117),(R u117 Z2844 117)⟩⟩,⟨⟨(R Z488 u78 78),(R Z4330 u91 91),(R Z7672 u64 64),(R Z488 u78 78)⟩,⟨Z1349,(R Z5297 u112 112),Z1349,Z1349⟩,⟨(R (R Z2187 u110 110) u122 122),Z6002,(R (R Z2187 u110 110) u122 122),(R (R Z2187 u110 110) u122 122)⟩,⟨(R (R Z3205 u110 110) u122 122),Z7024,(R (R Z3205 u110 110) u122 122),(R (R Z3205 u110 110) u122 122)⟩⟩,⟨⟨(R u79 Z743 79),(R Z4632 u109 109),(R u79 Z743 79),(R u79 Z743 79)⟩,⟨(R u79 Z1593 79),(R (R Z5465 u91 91) u109 109),(R u79 Z1593 79),(R u79 Z1593 79)⟩,⟨(R u46 Z2366 46),(R Z6340 u16 16),(R u46 Z2366 46),(R u46 Z2366 46)⟩,⟨Z3491,(R Z7192 u16 16),Z3491,Z3491⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z92 1) 4),Z3780,(R Z7424 u16 16),(R u4 (R u1 Z92 1) 4)⟩,⟨(R u53 Z1041 53),(R Z4821 u78 78),(R u53 Z1041 53),(R u53 Z1041 53)⟩,⟨(R u68 Z1863 68),(R (R Z5689 u112 112) u120 120),(R u68 Z1863 68),(R u68 Z1863 68)⟩,⟨(R u53 Z2725 53),Z6722,(R u53 Z2725 53),(R u53 Z2725 53)⟩⟩,⟨⟨(R u79 Z322 79),(R (R Z4022 u78 78) u112 112),Z7536,(R u79 Z322 79)⟩,⟨Z1179,Z5203,Z1179,Z1179⟩,⟨Z2026,(R (R Z5817 u109 109) u112 112),Z2026,Z2026⟩,⟨(R Z2885 u64 64),Z6888,(R Z2885 u64 64),(R Z2885 u64 64)⟩⟩,⟨⟨(R u4 Z554 4),Z4382,(R Z7704 u64 64),(R u4 Z554 4)⟩,⟨(R (R Z1441 u91 91) u96 96),(R Z5355 u109 109),(R (R Z1441 u91 91) u96 96),(R (R Z1441 u91 91) u96 96)⟩,⟨Z2222,(R Z6098 u64 64),Z2222,Z2222⟩,⟨(R Z3260 u123 123),(R Z7068 u16 16),(R Z3260 u123 123),(R Z3260 u123 123)⟩⟩,⟨⟨Z811,(R Z4672 u112 112),Z811,Z811⟩,⟨(R u1 Z1663 1),(R (R Z5489 u91 91) u112 112),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨Z2444,Z6410,Z2444,Z2444⟩,⟨Z3574,Z7235,Z3574,Z3574⟩⟩⟩,⟨⟨⟨(R u68 Z163 68),Z3828,(R (R Z7443 u16 16) u64 64),(R u68 Z163 68)⟩,⟨(R u86 Z1110 86),(R (R Z4851 u78 78) u109 109),(R u86 Z1110 86),(R u86 Z1110 86)⟩,⟨Z1937,(R (R Z5728 u109 109) u120 120),Z1937,Z1937⟩,⟨(R u117 Z2745 117),(R Z6764 u16 16),(R u117 Z2745 117),(R u117 Z2745 117)⟩⟩,⟨⟨(R u68 Z372 68),Z4220,Z7600,(R u68 Z372 68)⟩,⟨(R u57 Z1248 57),Z5233,(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨Z2056,(R (R Z5839 u112 112) u120 120),Z2056,Z2056⟩,⟨(R (R (R u121 Z2945 121) u122 122) u123 123),(R Z6937 u16 16),(R (R (R u121 Z2945 121) u122 122) u123 123),(R (R (R u121 Z2945 121) u122 122) u123 123)⟩⟩,⟨⟨Z599,Z4490,(R Z7753 u64 64),Z599⟩,⟨Z1496,(R Z5392 u109 109),Z1496,Z1496⟩,⟨(R Z2266 u60 60),Z6182,(R Z2266 u60 60),(R Z2266 u60 60)⟩,⟨Z3355,Z7098,Z3355,Z3355⟩⟩,⟨⟨(R u86 Z891 86),(R Z4719 u120 120),(R u86 Z891 86),(R u86 Z891 86)⟩,⟨Z1744,(R Z5534 u109 109),Z1744,Z1744⟩,⟨(R u121 (R u117 Z2551 117) 121),Z6474,(R u121 (R u117 Z2551 117) 121),(R u121 (R u117 Z2551 117) 121)⟩,⟨Z3615,Z7280,Z3615,Z3615⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3684,(R Z7342 u64 64),(R u1 Z18 1)⟩,⟨Z966,(R Z4789 u78 78),Z966,Z966⟩,⟨Z1802,(R (R Z5568 u112 112) u120 120),Z1802,Z1802⟩,⟨Z2645,Z6594,Z2645,Z2645⟩⟩,⟨⟨(R u65 Z208 65),Z3880,(R Z7468 u16 16),(R u65 Z208 65)⟩,⟨Z1134,(R Z4874 u78 78),Z1134,Z1134⟩,⟨Z1982,(R Z5769 u112 112),Z1982,Z1982⟩,⟨Z2806,(R (R Z6792 u16 16) u64 64),Z2806,Z2806⟩⟩,⟨⟨Z436,(R Z4284 u109 109),Z7649,Z436⟩,⟨Z1322,(R Z5281 u120 120),Z1322,Z1322⟩,⟨(R u46 Z2143 46),Z5923,(R u46 Z2143 46),(R u46 Z2143 46)⟩,⟨(R u124 (R (R Z3102 u122 122) u123 123) 124),Z6993,(R u124 (R (R Z3102 u122 122) u123 123) 124),(R u124 (R (R Z3102 u122 122) u123 123) 124)⟩⟩,⟨⟨(R u46 Z672 46),(R Z4592 u109 109),Z7800,(R u46 Z672 46)⟩,⟨Z1553,(R Z5429 u91 91),Z1553,Z1553⟩,⟨(R u46 Z2354 46),(R Z6292 u64 64),(R u46 Z2354 46),(R u46 Z2354 46)⟩,⟨Z3420,Z7150,Z3420,Z3420⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z36 1) 4),Z3739,(R (R Z7410 u16 16) u64 64),(R u4 (R u1 Z36 1) 4)⟩,⟨(R u68 Z1002 68),(R (R Z4807 u78 78) u91 91),(R u68 Z1002 68),(R u68 Z1002 68)⟩,⟨(R u4 Z1834 4),(R Z5665 u112 112),(R u4 Z1834 4),(R u4 Z1834 4)⟩,⟨(R Z2691 u60 60),Z6666,(R Z2691 u60 60),(R Z2691 u60 60)⟩⟩,⟨⟨(R Z276 u78 78),(R Z3995 u78 78),Z7501,(R Z276 u78 78)⟩,⟨Z1163,(R (R Z4894 u78 78) u120 120),Z1163,Z1163⟩,⟨Z2011,(R Z5795 u109 109),Z2011,Z2011⟩,⟨(R u117 Z2848 117),Z6845,(R u117 Z2848 117),(R u117 Z2848 117)⟩⟩,⟨⟨Z493,(R (R Z4339 u91 91) u109 109),(R Z7677 u64 64),Z493⟩,⟨Z1364,Z5305,Z1364,Z1364⟩,⟨Z2194,Z6022,Z2194,Z2194⟩,⟨Z3211,(R Z7036 u64 64),Z3211,Z3211⟩⟩,⟨⟨(R u79 Z747 79),(R Z4646 u109 109),(R u79 Z747 79),(R u79 Z747 79)⟩,⟨(R (R Z1601 u91 91) u96 96),(R (R Z5473 u91 91) u109 109),(R (R Z1601 u91 91) u96 96),(R (R Z1601 u91 91) u96 96)⟩,⟨Z2402,Z6350,Z2402,Z2402⟩,⟨Z3500,(R Z7199 u16 16),Z3500,Z3500⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z118 65) 68),Z3789,(R Z7428 u16 16),(R u68 (R u65 Z118 65) 68)⟩,⟨(R u117 (R u86 Z1058 86) 117),(R Z4838 u78 78),(R u117 (R u86 Z1058 86) 117),(R u117 (R u86 Z1058 86) 117)⟩,⟨(R u53 Z1879 53),(R Z5703 u120 120),(R u53 Z1879 53),(R u53 Z1879 53)⟩,⟨(R u53 Z2732 53),Z6734,(R u53 Z2732 53),(R u53 Z2732 53)⟩⟩,⟨⟨Z334,(R Z4032 u78 78),Z7568,Z334⟩,⟨(R u32 Z1187 32),(R Z5210 u91 91),(R u32 Z1187 32),(R u32 Z1187 32)⟩,⟨Z2030,(R (R Z5822 u109 109) u112 112),Z2030,Z2030⟩,⟨(R u57 Z2918 57),Z6898,(R u57 Z2918 57),(R u57 Z2918 57)⟩⟩,⟨⟨(R u4 Z566 4),(R Z4395 u112 112),Z7720,(R u4 Z566 4)⟩,⟨Z1464,Z5371,Z1464,Z1464⟩,⟨Z2233,Z6122,Z2233,Z2233⟩,⟨(R (R (R Z3314 u96 96) u112 112) u120 120),(R Z7072 u16 16),(R (R (R Z3314 u96 96) u112 112) u120 120),(R (R (R Z3314 u96 96) u112 112) u120 120)⟩⟩,⟨⟨(R u65 Z845 65),Z4686,(R u65 Z845 65),(R u65 Z845 65)⟩,⟨(R u65 Z1694 65),(R (R Z5495 u91 91) u120 120),(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨(R (R Z2448 u109 109) u112 112),Z6425,(R (R Z2448 u109 109) u112 112),(R (R Z2448 u109 109) u112 112)⟩,⟨Z3581,Z7245,Z3581,Z3581⟩⟩⟩,⟨⟨⟨(R u68 Z167 68),Z3833,(R Z7447 u16 16),(R u68 Z167 68)⟩,⟨(R u86 Z1116 86),(R (R Z4855 u78 78) u120 120),(R u86 Z1116 86),(R u86 Z1116 86)⟩,⟨Z1951,(R Z5733 u112 112),Z1951,Z1951⟩,⟨(R u117 Z2750 117),Z6773,(R u117 Z2750 117),(R u117 Z2750 117)⟩⟩,⟨⟨(R u68 Z379 68),Z4230,(R Z7617 u64 64),(R u68 Z379 68)⟩,⟨(R u121 Z1279 121),(R Z5251 u112 112),(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨(R Z2079 u120 120),(R Z5845 u112 112),(R Z2079 u120 120),(R Z2079 u120 120)⟩,⟨(R u57 Z2954 57),(R Z6943 u16 16),(R u57 Z2954 57),(R u57 Z2954 57)⟩⟩,⟨⟨Z608,Z4510,(R Z7762 u64 64),Z608⟩,⟨Z1500,(R Z5397 u112 112),Z1500,Z1500⟩,⟨(R u124 Z2271 124),Z6206,(R u124 Z2271 124),(R u124 Z2271 124)⟩,⟨Z3373,Z7112,Z3373,Z3373⟩⟩,⟨⟨(R u86 Z901 86),(R Z4770 u78 78),(R u86 Z901 86),(R u86 Z901 86)⟩,⟨Z1755,(R Z5543 u109 109),Z1755,Z1755⟩,⟨Z2576,Z6494,Z2576,Z2576⟩,⟨Z3620,(R Z7295 u16 16),Z3620,Z3620⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3639,(R Z7302 u16 16),(R u1 Z7 1)⟩,⟨Z926,(R (R Z4776 u78 78) u109 109),Z926,Z926⟩,⟨Z1764,(R Z5552 u112 112),Z1764,Z1764⟩,⟨Z2602,Z6526,Z2602,Z2602⟩⟩,⟨⟨(R u68 Z172 68),Z3854,(R Z7454 u16 16),(R u68 Z172 68)⟩,⟨(R u86 Z1121 86),(R (R Z4861 u78 78) u112 112),(R u86 Z1121 86),(R u86 Z1121 86)⟩,⟨Z1966,Z5746,Z1966,Z1966⟩,⟨(R u53 Z2755 53),(R Z6780 u16 16),(R u53 Z2755 53),(R u53 Z2755 53)⟩⟩,⟨⟨(R u1 Z398 1),Z4250,Z7633,(R u1 Z398 1)⟩,⟨Z1299,(R Z5261 u112 112),Z1299,Z1299⟩,⟨(R u57 Z2086 57),(R Z5853 u120 120),(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨(R u57 Z3012 57),Z6964,(R u57 Z3012 57),(R u57 Z3012 57)⟩⟩,⟨⟨(R u79 Z639 79),(R Z4528 u112 112),(R Z7775 u64 64),(R u79 Z639 79)⟩,⟨Z1507,(R Z5404 u120 120),Z1507,Z1507⟩,⟨(R Z2290 u112 112),Z6226,(R Z2290 u112 112),(R Z2290 u112 112)⟩,⟨Z3382,Z7122,Z3382,Z3382⟩⟩⟩,⟨⟨⟨(R u65 Z24 65),Z3719,Z7386,(R u65 Z24 65)⟩,⟨(R u4 Z973 4),(R Z4794 u78 78),(R u4 Z973 4),(R u4 Z973 4)⟩,⟨Z1814,Z5576,Z1814,Z1814⟩,⟨(R Z2661 u123 123),Z6610,(R Z2661 u123 123),(R Z2661 u123 123)⟩⟩,⟨⟨(R u65 Z219 65),Z3885,(R Z7476 u16 16),(R u65 Z219 65)⟩,⟨Z1143,(R (R (R Z4879 u78 78) u109 109) u120 120),Z1143,Z1143⟩,⟨Z1998,Z5777,Z1998,Z1998⟩,⟨(R u53 Z2817 53),Z6818,(R u53 Z2817 53),(R u53 Z2817 53)⟩⟩,⟨⟨Z462,Z4296,Z7657,Z462⟩,⟨(R Z1336 u122 122),(R (R Z5288 u109 109) u120 120),(R Z1336 u122 122),(R Z1336 u122 122)⟩,⟨Z2164,(R Z5970 u16 16),Z2164,Z2164⟩,⟨(R u57 (R u53 Z3123 53) 57),Z7004,(R u57 (R u53 Z3123 53) 57),(R u57 (R u53 Z3123 53) 57)⟩⟩,⟨⟨(R u79 Z736 79),(R Z4607 u120 120),(R Z7807 u64 64),(R u79 Z736 79)⟩,⟨(R u32 Z1560 32),(R Z5449 u91 91),(R u32 Z1560 32),(R u32 Z1560 32)⟩,⟨(R u46 Z2359 46),(R Z6310 u16 16),(R u46 Z2359 46),(R u46 Z2359 46)⟩,⟨Z3428,(R Z7172 u64 64),Z3428,Z3428⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z63 65) 68),Z3757,(R Z7416 u16 16),(R u68 (R u65 Z63 65) 68)⟩,⟨(R u68 Z1012 68),(R Z4814 u78 78),(R u68 Z1012 68),(R u68 Z1012 68)⟩,⟨(R u68 Z1851 68),(R Z5681 u109 109),(R u68 Z1851 68),(R u68 Z1851 68)⟩,⟨(R u124 Z2706 124),(R Z6708 u64 64),(R u124 Z2706 124),(R u124 Z2706 124)⟩⟩,⟨⟨Z304,(R Z4008 u78 78),Z7512,Z304⟩,⟨Z1172,(R Z4903 u78 78),Z1172,Z1172⟩,⟨Z2018,(R Z5801 u112 112),Z2018,Z2018⟩,⟨Z2872,(R Z6862 u64 64),Z2872,Z2872⟩⟩,⟨⟨(R Z518 u15 15),(R (R Z4354 u91 91) u120 120),Z7688,(R Z518 u15 15)⟩,⟨(R u32 Z1399 32),(R Z5325 u91 91),(R u32 Z1399 32),(R u32 Z1399 32)⟩,⟨Z2212,Z6054,Z2212,Z2212⟩,⟨Z3237,Z7056,Z3237,Z3237⟩⟩,⟨⟨(R u79 Z752 79),(R (R Z4657 u112 112) u120 120),(R u79 Z752 79),(R u79 Z752 79)⟩,⟨(R u32 (R Z1627 u16 16) 32),(R Z5480 u91 91),(R u32 (R Z1627 u16 16) 32),(R u32 (R Z1627 u16 16) 32)⟩,⟨Z2409,Z6374,Z2409,Z2409⟩,⟨Z3536,Z7220,Z3536,Z3536⟩⟩⟩,⟨⟨⟨(R u4 Z155 4),Z3800,(R Z7434 u16 16),(R u4 Z155 4)⟩,⟨(R u117 Z1067 117),(R Z4843 u78 78),(R u117 Z1067 117),(R u117 Z1067 117)⟩,⟨(R u117 Z1907 117),(R Z5718 u112 112),(R u117 Z1907 117),(R u117 Z1907 117)⟩,⟨(R u117 Z2738 117),Z6742,(R u117 Z2738 117),(R u117 Z2738 117)⟩⟩,⟨⟨(R u4 Z347 4),(R Z4048 u78 78),(R Z7577 u64 64),(R u4 Z347 4)⟩,⟨(R Z1205 u22 22),(R Z5217 u91 91),(R Z1205 u22 22),(R Z1205 u22 22)⟩,⟨Z2040,(R (R Z5828 u109 109) u120 120),Z2040,Z2040⟩,⟨(R u57 Z2929 57),Z6919,(R u57 Z2929 57),(R u57 Z2929 57)⟩⟩,⟨⟨(R u68 Z583 68),Z4414,Z7734,(R u68 Z583 68)⟩,⟨Z1473,Z5380,Z1473,Z1473⟩,⟨(R Z2241 u123 123),Z6146,(R Z2241 u123 123),(R Z2241 u123 123)⟩,⟨Z3331,(R Z7080 u16 16),Z3331,Z3331⟩⟩,⟨⟨Z864,Z4704,Z864,Z864⟩,⟨Z1712,(R (R Z5505 u91 91) u120 120),Z1712,Z1712⟩,⟨(R (R Z2479 u16 16) u64 64),Z6450,(R (R Z2479 u16 16) u64 64),(R (R Z2479 u16 16) u64 64)⟩,⟨Z3593,Z7260,Z3593,Z3593⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z3645,Z7323,(R u1 Z11 1)⟩,⟨Z941,(R (R Z4780 u78 78) u120 120),Z941,Z941⟩,⟨Z1787,(R Z5560 u109 109),Z1787,Z1787⟩,⟨(R Z2610 u122 122),Z6558,(R Z2610 u122 122),(R Z2610 u122 122)⟩⟩,⟨⟨(R u1 Z176 1),Z3873,(R Z7459 u16 16),(R u1 Z176 1)⟩,⟨(R u86 Z1125 86),(R Z4866 u78 78),(R u86 Z1125 86),(R u86 Z1125 86)⟩,⟨Z1973,(R Z5754 u112 112),Z1973,Z1973⟩,⟨(R u53 Z2761 53),(R Z6784 u16 16),(R u53 Z2761 53),(R u53 Z2761 53)⟩⟩,⟨⟨(R u65 Z421 65),Z4258,Z7641,(R u65 Z421 65)⟩,⟨Z1310,(R Z5269 u109 109),Z1310,Z1310⟩,⟨(R u121 Z2117 121),(R Z5859 u120 120),(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨(R u124 Z3095 124),Z6972,(R u124 Z3095 124),(R u124 Z3095 124)⟩⟩,⟨⟨(R u46 Z659 46),(R Z4564 u112 112),Z7785,(R u46 Z659 46)⟩,⟨(R u32 Z1516 32),Z5411,(R u32 Z1516 32),(R u32 Z1516 32)⟩,⟨Z2310,Z6246,Z2310,Z2310⟩,⟨Z3388,Z7128,Z3388,Z3388⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3727,(R Z7399 u16 16),(R u65 Z28 65)⟩,⟨(R u4 Z982 4),(R (R Z4799 u78 78) u91 91),(R u4 Z982 4),(R u4 Z982 4)⟩,⟨Z1818,(R Z5655 u109 109),Z1818,Z1818⟩,⟨Z2666,Z6630,Z2666,Z2666⟩⟩,⟨⟨Z250,(R Z3984 u78 78),(R Z7481 u16 16),Z250⟩,⟨Z1155,(R (R Z4884 u78 78) u112 112),Z1155,Z1155⟩,⟨Z2003,(R Z5784 u120 120),Z2003,Z2003⟩,⟨(R u53 Z2821 53),Z6823,(R u53 Z2821 53),(R u53 Z2821 53)⟩⟩,⟨⟨Z476,(R Z4314 u91 91),Z7665,Z476⟩,⟨(R Z1340 u122 122),(R Z5293 u112 112),(R Z1340 u122 122),(R Z1340 u122 122)⟩,⟨(R (R Z2183 u110 110) u122 122),Z5986,(R (R Z2183 u110 110) u122 122),(R (R Z2183 u110 110) u122 122)⟩,⟨Z3158,Z7010,Z3158,Z3158⟩⟩,⟨⟨(R u79 Z740 79),(R (R Z4624 u109 109) u112 112),Z7835,(R u79 Z740 79)⟩,⟨Z1568,(R (R Z5457 u91 91) u112 112),Z1568,Z1568⟩,⟨(R u46 Z2363 46),(R Z6326 u16 16),(R u46 Z2363 46),(R u46 Z2363 46)⟩,⟨Z3446,(R Z7189 u16 16),Z3446,Z3446⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z89 1) 4),Z3775,(R Z7421 u16 16),(R u4 (R u1 Z89 1) 4)⟩,⟨Z1018,(R (R Z4818 u78 78) u109 109),Z1018,Z1018⟩,⟨(R u68 Z1859 68),(R Z5686 u109 109),(R u68 Z1859 68),(R u68 Z1859 68)⟩,⟨(R u53 Z2722 53),(R Z6716 u16 16),(R u53 Z2722 53),(R u53 Z2722 53)⟩⟩,⟨⟨(R u79 Z316 79),(R (R Z4018 u78 78) u109 109),Z7525,(R u79 Z316 79)⟩,⟨Z1176,Z5199,Z1176,Z1176⟩,⟨Z2023,(R Z5807 u120 120),Z2023,Z2023⟩,⟨Z2882,(R Z6882 u64 64),Z2882,Z2882⟩⟩,⟨⟨(R Z543 u91 91),(R Z4366 u91 91),Z7699,(R Z543 u91 91)⟩,⟨(R Z1418 u60 60),Z5334,(R Z1418 u60 60),(R Z1418 u60 60)⟩,⟨Z2217,Z6077,Z2217,Z2217⟩,⟨Z3257,Z7065,Z3257,Z3257⟩⟩,⟨⟨(R u79 Z756 79),(R Z4666 u112 112),(R u79 Z756 79),(R u79 Z756 79)⟩,⟨(R (R u32 (R Z1631 u16 16) 32) u64 64),(R (R (R Z5484 u91 91) u109 109) u120 120),(R (R u32 (R Z1631 u16 16) 32) u64 64),(R (R u32 (R Z1631 u16 16) 32) u64 64)⟩,⟨Z2418,Z6401,Z2418,Z2418⟩,⟨Z3543,Z7228,Z3543,Z3543⟩⟩⟩,⟨⟨⟨(R u68 Z160 68),Z3823,(R Z7439 u16 16),(R u68 Z160 68)⟩,⟨(R u86 Z1105 86),(R Z4848 u78 78),(R u86 Z1105 86),(R u86 Z1105 86)⟩,⟨Z1924,Z5723,Z1924,Z1924⟩,⟨(R u117 Z2742 117),(R Z6749 u16 16),(R u117 Z2742 117),(R u117 Z2742 117)⟩⟩,⟨⟨(R u68 Z366 68),Z4198,Z7594,(R u68 Z366 68)⟩,⟨Z1235,Z5224,Z1235,Z1235⟩,⟨Z2050,(R (R Z5834 u109 109) u120 120),Z2050,Z2050⟩,⟨(R u121 Z2942 121),(R Z6934 u16 16),(R u121 Z2942 121),(R u121 Z2942 121)⟩⟩,⟨⟨(R u68 Z590 68),Z4472,(R Z7747 u64 64),(R u68 Z590 68)⟩,⟨Z1481,Z5389,Z1481,Z1481⟩,⟨Z2249,(R Z6168 u64 64),Z2249,Z2249⟩,⟨Z3351,Z7087,Z3351,Z3351⟩⟩,⟨⟨(R Z887 u22 22),(R Z4714 u120 120),(R Z887 u22 22),(R Z887 u22 22)⟩,⟨Z1736,(R Z5525 u112 112),Z1736,Z1736⟩,⟨(R u121 (R u117 Z2538 117) 121),Z6466,(R u121 (R u117 Z2538 117) 121),(R u121 (R u117 Z2538 117) 121)⟩,⟨Z3610,Z7269,Z3610,Z3610⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3675,Z7334,(R u1 Z15 1)⟩,⟨Z950,(R Z4785 u78 78),Z950,Z950⟩,⟨Z1796,(R Z5565 u109 109),Z1796,Z1796⟩,⟨Z2634,Z6570,Z2634,Z2634⟩⟩,⟨⟨(R u65 Z202 65),Z3877,(R Z7463 u16 16),(R u65 Z202 65)⟩,⟨Z1129,(R Z4870 u78 78),Z1129,Z1129⟩,⟨Z1977,(R Z5766 u109 109),Z1977,Z1977⟩,⟨(R u117 Z2787 117),(R Z6788 u16 16),(R u117 Z2787 117),(R u117 Z2787 117)⟩⟩,⟨⟨(R u65 Z428 65),(R Z4281 u109 109),Z7645,(R u65 Z428 65)⟩,⟨Z1317,Z5276,Z1317,Z1317⟩,⟨(R Z2131 u109 109),Z5868,(R Z2131 u109 109),(R Z2131 u109 109)⟩,⟨(R u124 (R (R Z3099 u122 122) u123 123) 124),(R Z6981 u64 64),(R u124 (R (R Z3099 u122 122) u123 123) 124),(R u124 (R (R Z3099 u122 122) u123 123) 124)⟩⟩,⟨⟨Z669,(R Z4589 u109 109),(R Z7795 u64 64),Z669⟩,⟨(R u86 Z1535 86),(R Z5421 u91 91),(R u86 Z1535 86),(R u86 Z1535 86)⟩,⟨(R u46 Z2351 46),Z6270,(R u46 Z2351 46),(R u46 Z2351 46)⟩,⟨Z3415,Z7142,Z3415,Z3415⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3735,(R Z7403 u16 16),(R u65 Z32 65)⟩,⟨(R u4 Z989 4),(R (R Z4804 u78 78) u91 91),(R u4 Z989 4),(R u4 Z989 4)⟩,⟨(R u4 Z1828 4),Z5661,(R u4 Z1828 4),(R u4 Z1828 4)⟩,⟨Z2672,(R Z6650 u64 64),Z2672,Z2672⟩⟩,⟨⟨(R u86 Z257 86),(R (R Z3990 u78 78) u91 91),(R (R Z7488 u16 16) u64 64),(R u86 Z257 86)⟩,⟨Z1160,(R (R Z4890 u78 78) u120 120),Z1160,Z1160⟩,⟨Z2008,(R Z5790 u109 109),Z2008,Z2008⟩,⟨(R u117 Z2845 117),Z6836,(R u117 Z2845 117),(R u117 Z2845 117)⟩⟩,⟨⟨Z490,(R Z4334 u91 91),Z7673,Z490⟩,⟨Z1355,Z5301,Z1355,Z1355⟩,⟨(R (R Z2188 u110 110) u122 122),Z6006,(R (R Z2188 u110 110) u122 122),(R (R Z2188 u110 110) u122 122)⟩,⟨(R Z3206 u122 122),(R Z7026 u64 64),(R Z3206 u122 122),(R Z3206 u122 122)⟩⟩,⟨⟨(R u79 Z744 79),(R (R Z4634 u109 109) u120 120),(R u79 Z744 79),(R u79 Z744 79)⟩,⟨Z1594,(R (R Z5466 u91 91) u112 112),Z1594,Z1594⟩,⟨(R u46 Z2367 46),(R Z6342 u16 16),(R u46 Z2367 46),(R u46 Z2367 46)⟩,⟨Z3493,(R Z7193 u16 16),Z3493,Z3493⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z115 65) 68),Z3784,(R Z7425 u16 16),(R u68 (R u65 Z115 65) 68)⟩,⟨(R u53 Z1043 53),(R (R Z4822 u78 78) u120 120),(R u53 Z1043 53),(R u53 Z1043 53)⟩,⟨(R u68 Z1864 68),(R Z5691 u112 112),(R u68 Z1864 68),(R u68 Z1864 68)⟩,⟨(R u53 Z2726 53),Z6725,(R u53 Z2726 53),(R u53 Z2726 53)⟩⟩,⟨⟨Z323,(R (R Z4023 u78 78) u112 112),(R Z7538 u64 64),Z323⟩,⟨Z1180,Z5206,Z1180,Z1180⟩,⟨Z2027,(R (R Z5818 u109 109) u112 112),Z2027,Z2027⟩,⟨(R u57 Z2914 57),Z6889,(R u57 Z2914 57),(R u57 Z2914 57)⟩⟩,⟨⟨(R u4 Z555 4),(R Z4390 u109 109),Z7706,(R u4 Z555 4)⟩,⟨Z1447,(R Z5356 u112 112),Z1447,Z1447⟩,⟨Z2224,(R Z6110 u16 16),Z2224,Z2224⟩,⟨Z3261,(R Z7069 u16 16),Z3261,Z3261⟩⟩,⟨⟨(R u1 Z814 1),Z4676,(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R u1 Z1668 1),(R (R (R Z5490 u91 91) u112 112) u120 120),(R u1 Z1668 1),(R u1 Z1668 1)⟩,⟨(R u79 Z2445 79),Z6414,(R u79 Z2445 79),(R u79 Z2445 79)⟩,⟨Z3575,(R Z7237 u64 64),Z3575,Z3575⟩⟩⟩,⟨⟨⟨(R u68 Z164 68),Z3829,(R Z7444 u16 16),(R u68 Z164 68)⟩,⟨(R u86 Z1113 86),(R (R Z4852 u78 78) u112 112),(R u86 Z1113 86),(R u86 Z1113 86)⟩,⟨(R u46 Z1939 46),(R Z5730 u109 109),(R u46 Z1939 46),(R u46 Z1939 46)⟩,⟨(R u117 Z2747 117),Z6767,(R u117 Z2747 117),(R u117 Z2747 117)⟩⟩,⟨⟨(R u68 Z373 68),(R Z4222 u109 109),Z7602,(R u68 Z373 68)⟩,⟨(R u121 Z1268 121),Z5234,(R u121 Z1268 121),(R u121 Z1268 121)⟩,⟨Z2060,(R Z5841 u112 112),Z2060,Z2060⟩,⟨(R u57 Z2951 57),(R Z6939 u16 16),(R u57 Z2951 57),(R u57 Z2951 57)⟩⟩,⟨⟨Z605,(R Z4498 u120 120),Z7756,Z605⟩,⟨Z1497,(R (R Z5393 u109 109) u120 120),Z1497,Z1497⟩,⟨(R Z2267 u60 60),Z6186,(R Z2267 u60 60),(R Z2267 u60 60)⟩,⟨Z3357,Z7107,Z3357,Z3357⟩⟩,⟨⟨(R u86 Z895 86),Z4730,(R u86 Z895 86),(R u86 Z895 86)⟩,⟨Z1746,(R Z5535 u112 112),Z1746,Z1746⟩,⟨Z2560,Z6482,Z2560,Z2560⟩,⟨Z3616,(R Z7282 u64 64),Z3616,Z3616⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3686,Z7344,(R u65 Z20 65)⟩,⟨(R Z967 u91 91),(R Z4790 u78 78),(R Z967 u91 91),(R Z967 u91 91)⟩,⟨Z1803,(R Z5570 u112 112),Z1803,Z1803⟩,⟨Z2646,(R Z6598 u64 64),Z2646,Z2646⟩⟩,⟨⟨(R u65 Z212 65),Z3881,(R Z7469 u16 16),(R u65 Z212 65)⟩,⟨Z1135,(R Z4875 u78 78),Z1135,Z1135⟩,⟨Z1984,(R (R Z5770 u112 112) u120 120),Z1984,Z1984⟩,⟨(R u53 Z2807 53),Z6795,(R u53 Z2807 53),(R u53 Z2807 53)⟩⟩,⟨⟨Z440,(R Z4286 u112 112),Z7650,Z440⟩,⟨Z1325,Z5283,Z1325,Z1325⟩,⟨(R u46 Z2147 46),Z5954,(R u46 Z2147 46),(R u46 Z2147 46)⟩,⟨(R u124 (R Z3103 u123 123) 124),Z6995,(R u124 (R Z3103 u123 123) 124),(R u124 (R Z3103 u123 123) 124)⟩⟩,⟨⟨(R u79 Z732 79),(R Z4594 u112 112),Z7801,(R u79 Z732 79)⟩,⟨(R u32 Z1554 32),(R Z5430 u91 91),(R u32 Z1554 32),(R u32 Z1554 32)⟩,⟨(R u46 Z2355 46),(R Z6294 u16 16),(R u46 Z2355 46),(R u46 Z2355 46)⟩,⟨Z3422,Z7160,Z3422,Z3422⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z37 1) 4),Z3741,(R Z7411 u16 16),(R u4 (R u1 Z37 1) 4)⟩,⟨(R u68 Z1004 68),(R (R Z4808 u78 78) u91 91),(R u68 Z1004 68),(R u68 Z1004 68)⟩,⟨(R u4 Z1836 4),Z5670,(R u4 Z1836 4),(R u4 Z1836 4)⟩,⟨(R Z2692 u60 60),(R Z6670 u64 64),(R Z2692 u60 60),(R Z2692 u60 60)⟩⟩,⟨⟨Z281,(R Z3996 u78 78),Z7502,Z281⟩,⟨Z1164,(R Z4896 u78 78),Z1164,Z1164⟩,⟨Z2012,(R Z5796 u112 112),Z2012,Z2012⟩,⟨(R Z2857 u120 120),(R Z6847 u64 64),(R Z2857 u120 120),(R Z2857 u120 120)⟩⟩,⟨⟨Z503,(R (R Z4340 u91 91) u109 109),(R Z7681 u64 64),Z503⟩,⟨Z1367,(R Z5308 u120 120),Z1367,Z1367⟩,⟨Z2196,(R Z6028 u64 64),Z2196,Z2196⟩,⟨(R Z3232 u64 64),(R Z7038 u16 16),(R Z3232 u64 64),(R Z3232 u64 64)⟩⟩,⟨⟨(R u79 Z748 79),(R Z4648 u109 109),(R u79 Z748 79),(R u79 Z748 79)⟩,⟨(R u32 Z1607 32),(R (R Z5474 u91 91) u112 112),(R u32 Z1607 32),(R u32 Z1607 32)⟩,⟨Z2403,Z6354,Z2403,Z2403⟩,⟨Z3501,(R Z7200 u16 16),Z3501,Z3501⟩⟩⟩,⟨⟨⟨(R u4 Z144 4),Z3791,(R Z7429 u16 16),(R u4 Z144 4)⟩,⟨(R u117 (R u86 Z1059 86) 117),(R Z4839 u78 78),(R u117 (R u86 Z1059 86) 117),(R u117 (R u86 Z1059 86) 117)⟩,⟨(R u53 Z1885 53),(R Z5704 u120 120),(R u53 Z1885 53),(R u53 Z1885 53)⟩,⟨(R u53 Z2734 53),Z6736,(R u53 Z2734 53),(R u53 Z2734 53)⟩⟩,⟨⟨(R u4 Z335 4),(R (R Z4036 u78 78) u120 120),Z7569,(R u4 Z335 4)⟩,⟨(R u32 Z1190 32),(R Z5211 u91 91),(R u32 Z1190 32),(R u32 Z1190 32)⟩,⟨Z2032,(R Z5823 u109 109),Z2032,Z2032⟩,⟨(R u57 Z2920 57),(R Z6902 u16 16),(R u57 Z2920 57),(R u57 Z2920 57)⟩⟩,⟨⟨(R u68 Z574 68),(R Z4396 u112 112),(R Z7722 u64 64),(R u68 Z574 68)⟩,⟨Z1469,(R Z5374 u109 109),Z1469,Z1469⟩,⟨(R Z2236 u123 123),Z6126,(R Z2236 u123 123),(R Z2236 u123 123)⟩,⟨Z3317,(R Z7073 u16 16),Z3317,Z3317⟩⟩,⟨⟨(R u65 Z849 65),Z4690,(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R u65 Z1698 65),(R Z5498 u91 91),(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨(R u46 Z2455 46),Z6426,(R u46 Z2455 46),(R u46 Z2455 46)⟩,⟨Z3585,Z7251,Z3585,Z3585⟩⟩⟩,⟨⟨⟨(R u68 Z168 68),Z3835,(R Z7448 u16 16),(R u68 Z168 68)⟩,⟨(R u86 Z1117 86),(R Z4857 u78 78),(R u86 Z1117 86),(R u86 Z1117 86)⟩,⟨Z1954,(R (R Z5734 u112 112) u120 120),Z1954,Z1954⟩,⟨(R u117 Z2751 117),Z6776,(R u117 Z2751 117),(R u117 Z2751 117)⟩⟩,⟨⟨Z384,Z4234,Z7620,Z384⟩,⟨(R u121 Z1280 121),Z5256,(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨(R (R Z2080 u112 112) u120 120),(R Z5846 u112 112),(R (R Z2080 u112 112) u120 120),(R (R Z2080 u112 112) u120 120)⟩,⟨(R u57 Z2955 57),(R Z6944 u16 16),(R u57 Z2955 57),(R u57 Z2955 57)⟩⟩,⟨⟨Z609,Z4520,Z7766,Z609⟩,⟨(R u32 Z1501 32),(R Z5398 u112 112),(R u32 Z1501 32),(R u32 Z1501 32)⟩,⟨(R u124 Z2276 124),Z6210,(R u124 Z2276 124),(R u124 Z2276 124)⟩,⟨Z3375,Z7115,Z3375,Z3375⟩⟩,⟨⟨(R u86 Z903 86),(R Z4772 u78 78),(R u86 Z903 86),(R u86 Z903 86)⟩,⟨Z1760,(R Z5544 u112 112),Z1760,Z1760⟩,⟨Z2581,Z6497,Z2581,Z2581⟩,⟨Z3632,(R Z7296 u16 16),Z3632,Z3632⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3641,(R Z7304 u16 16),(R u1 Z8 1)⟩,⟨Z935,(R (R Z4777 u78 78) u112 112),Z935,Z935⟩,⟨Z1765,Z5557,Z1765,Z1765⟩,⟨(R Z2607 u122 122),Z6534,(R Z2607 u122 122),(R Z2607 u122 122)⟩⟩,⟨⟨(R u68 Z173 68),Z3861,(R Z7455 u16 16),(R u68 Z173 68)⟩,⟨(R u86 Z1122 86),(R Z4862 u78 78),(R u86 Z1122 86),(R u86 Z1122 86)⟩,⟨Z1969,(R Z5748 u120 120),Z1969,Z1969⟩,⟨(R u53 Z2756 53),(R Z6781 u16 16),(R u53 Z2756 53),(R u53 Z2756 53)⟩⟩,⟨⟨(R u1 Z405 1),Z4252,Z7634,(R u1 Z405 1)⟩,⟨Z1300,Z5263,Z1300,Z1300⟩,⟨(R u57 Z2089 57),Z5855,(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨(R u57 Z3013 57),Z6965,(R u57 Z3013 57),(R u57 Z3013 57)⟩⟩,⟨⟨(R (R Z650 u78 78) u109 109),(R Z4538 u120 120),Z7779,(R (R Z650 u78 78) u109 109)⟩,⟨Z1510,Z5406,Z1510,Z1510⟩,⟨(R u46 Z2299 46),(R Z6232 u64 64),(R u46 Z2299 46),(R u46 Z2299 46)⟩,⟨Z3384,Z7123,Z3384,Z3384⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),Z3722,(R Z7387 u64 64),(R u65 Z25 65)⟩,⟨(R u4 Z976 4),(R (R Z4795 u78 78) u120 120),(R u4 Z976 4),(R u4 Z976 4)⟩,⟨Z1815,(R Z5582 u120 120),Z1815,Z1815⟩,⟨Z2662,Z6618,Z2662,Z2662⟩⟩,⟨⟨Z225,Z3886,(R Z7477 u16 16),Z225⟩,⟨Z1146,(R (R Z4881 u78 78) u109 109),Z1146,Z1146⟩,⟨Z2000,Z5778,Z2000,Z2000⟩,⟨(R u53 Z2818 53),Z6819,(R u53 Z2818 53),(R u53 Z2818 53)⟩⟩,⟨⟨Z464,(R Z4298 u120 120),Z7658,Z464⟩,⟨(R Z1337 u122 122),(R Z5290 u109 109),(R Z1337 u122 122),(R Z1337 u122 122)⟩,⟨Z2166,Z5974,Z2166,Z2166⟩,⟨(R u121 (R u117 Z3136 117) 121),Z7006,(R u121 (R u117 Z3136 117) 121),(R u121 (R u117 Z3136 117) 121)⟩⟩,⟨⟨(R u79 Z737 79),(R (R Z4621 u109 109) u112 112),Z7810,(R u79 Z737 79)⟩,⟨(R u32 Z1562 32),(R (R Z5450 u91 91) u120 120),(R u32 Z1562 32),(R u32 Z1562 32)⟩,⟨(R u46 Z2360 46),(R Z6314 u16 16),(R u46 Z2360 46),(R u46 Z2360 46)⟩,⟨Z3430,Z7182,Z3430,Z3430⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z64 65) 68),Z3758,(R Z7417 u16 16),(R u68 (R u65 Z64 65) 68)⟩,⟨(R u68 Z1013 68),(R Z4815 u78 78),(R u68 Z1013 68),(R u68 Z1013 68)⟩,⟨(R u68 Z1853 68),(R Z5682 u109 109),(R u68 Z1853 68),(R u68 Z1853 68)⟩,⟨(R u124 Z2707 124),(R Z6709 u64 64),(R u124 Z2707 124),(R u124 Z2707 124)⟩⟩,⟨⟨(R Z306 u15 15),(R Z4009 u78 78),Z7513,(R Z306 u15 15)⟩,⟨Z1173,(R Z5193 u91 91),Z1173,Z1173⟩,⟨Z2020,Z5802,Z2020,Z2020⟩,⟨Z2878,Z6863,Z2878,Z2878⟩⟩,⟨⟨Z523,(R (R Z4355 u91 91) u120 120),Z7691,Z523⟩,⟨(R u32 Z1400 32),Z5329,(R u32 Z1400 32),(R u32 Z1400 32)⟩,⟨Z2214,Z6058,Z2214,Z2214⟩,⟨Z3245,Z7057,Z3245,Z3245⟩⟩,⟨⟨(R u79 Z753 79),(R (R Z4658 u112 112) u120 120),(R u79 Z753 79),(R u79 Z753 79)⟩,⟨(R (R u32 Z1628 32) u64 64),(R (R (R Z5481 u91 91) u109 109) u112 112),(R (R u32 Z1628 32) u64 64),(R (R u32 Z1628 32) u64 64)⟩,⟨Z2412,Z6377,Z2412,Z2412⟩,⟨Z3538,Z7221,Z3538,Z3538⟩⟩⟩,⟨⟨⟨(R u4 Z156 4),Z3801,(R Z7435 u16 16),(R u4 Z156 4)⟩,⟨(R u117 Z1069 117),(R Z4844 u78 78),(R u117 Z1069 117),(R u117 Z1069 117)⟩,⟨(R u117 Z1909 117),Z5719,(R u117 Z1909 117),(R u117 Z1909 117)⟩,⟨(R u117 Z2739 117),Z6745,(R u117 Z2739 117),(R u117 Z2739 117)⟩⟩,⟨⟨(R u4 Z353 4),Z4190,Z7578,(R u4 Z353 4)⟩,⟨(R u86 Z1209 86),(R (R Z5218 u91 91) u120 120),(R u86 Z1209 86),(R u86 Z1209 86)⟩,⟨Z2044,(R Z5830 u109 109),Z2044,Z2044⟩,⟨(R u121 Z2939 121),Z6920,(R u121 Z2939 121),(R u121 Z2939 121)⟩⟩,⟨⟨(R u68 Z586 68),Z4418,Z7739,(R u68 Z586 68)⟩,⟨Z1474,(R Z5382 u109 109),Z1474,Z1474⟩,⟨Z2242,Z6150,Z2242,Z2242⟩,⟨Z3337,(R (R Z7081 u16 16) u64 64),Z3337,Z3337⟩⟩,⟨⟨Z873,Z4706,Z873,Z873⟩,⟨Z1729,(R Z5508 u91 91),Z1729,Z1729⟩,⟨Z2507,Z6454,Z2507,Z2507⟩,⟨Z3594,Z7262,Z3594,Z3594⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3647,(R Z7331 u64 64),(R u1 Z12 1)⟩,⟨Z942,(R Z4782 u78 78),Z942,Z942⟩,⟨Z1788,(R Z5561 u109 109),Z1788,Z1788⟩,⟨(R Z2611 u122 122),Z6562,(R Z2611 u122 122),(R Z2611 u122 122)⟩⟩,⟨⟨(R u1 Z180 1),Z3874,(R (R Z7460 u16 16) u64 64),(R u1 Z180 1)⟩,⟨(R u86 Z1126 86),(R Z4867 u78 78),(R u86 Z1126 86),(R u86 Z1126 86)⟩,⟨(R Z1974 u110 110),Z5759,(R Z1974 u110 110),(R Z1974 u110 110)⟩,⟨(R u117 Z2784 117),(R Z6785 u16 16),(R u117 Z2784 117),(R u117 Z2784 117)⟩⟩,⟨⟨(R u65 Z422 65),Z4270,(R Z7642 u64 64),(R u65 Z422 65)⟩,⟨Z1311,(R Z5270 u112 112),Z1311,Z1311⟩,⟨(R u121 Z2119 121),Z5862,(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨(R u124 Z3096 124),Z6976,(R u124 Z3096 124),(R u124 Z3096 124)⟩⟩,⟨⟨Z660,Z4566,(R Z7786 u64 64),Z660⟩,⟨Z1519,(R Z5413 u120 120),Z1519,Z1519⟩,⟨Z2321,Z6250,Z2321,Z2321⟩,⟨Z3390,Z7131,Z3390,Z3390⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3729,(R Z7400 u16 16),(R u65 Z29 65)⟩,⟨(R u4 Z984 4),(R (R Z4801 u78 78) u91 91),(R u4 Z984 4),(R u4 Z984 4)⟩,⟨(R u4 Z1822 4),(R Z5656 u112 112),(R u4 Z1822 4),(R u4 Z1822 4)⟩,⟨Z2667,Z6634,Z2667,Z2667⟩⟩,⟨⟨(R Z251 u22 22),(R Z3986 u78 78),(R (R Z7482 u16 16) u64 64),(R Z251 u22 22)⟩,⟨Z1156,(R (R (R Z4885 u78 78) u112 112) u120 120),Z1156,Z1156⟩,⟨Z2004,(R Z5785 u120 120),Z2004,Z2004⟩,⟨(R u53 Z2822 53),Z6826,(R u53 Z2822 53),(R u53 Z2822 53)⟩⟩,⟨⟨Z482,(R Z4322 u91 91),(R Z7666 u64 64),Z482⟩,⟨Z1346,(R (R Z5294 u112 112) u120 120),Z1346,Z1346⟩,⟨(R (R Z2185 u110 110) u122 122),Z5994,(R (R Z2185 u110 110) u122 122),(R (R Z2185 u110 110) u122 122)⟩,⟨(R Z3180 u64 64),Z7013,(R Z3180 u64 64),(R Z3180 u64 64)⟩⟩,⟨⟨(R u79 Z741 79),(R Z4626 u109 109),(R Z7841 u64 64),(R u79 Z741 79)⟩,⟨Z1571,(R (R Z5460 u91 91) u120 120),Z1571,Z1571⟩,⟨(R u46 Z2364 46),(R Z6330 u16 16),(R u46 Z2364 46),(R u46 Z2364 46)⟩,⟨Z3488,(R Z7190 u16 16),Z3488,Z3488⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z90 1) 4),Z3776,(R (R Z7422 u16 16) u64 64),(R u4 (R u1 Z90 1) 4)⟩,⟨Z1023,(R (R Z4819 u78 78) u112 112),Z1023,Z1023⟩,⟨(R u68 Z1860 68),(R Z5687 u112 112),(R u68 Z1860 68),(R u68 Z1860 68)⟩,⟨(R u53 Z2723 53),Z6718,(R u53 Z2723 53),(R u53 Z2723 53)⟩⟩,⟨⟨Z317,(R (R Z4020 u78 78) u109 109),(R Z7530 u64 64),Z317⟩,⟨Z1177,(R Z5200 u109 109),Z1177,Z1177⟩,⟨Z2024,(R Z5812 u120 120),Z2024,Z2024⟩,⟨(R Z2883 u64 64),(R Z6883 u64 64),(R Z2883 u64 64),(R Z2883 u64 64)⟩⟩,⟨⟨Z546,(R Z4368 u91 91),Z7700,Z546⟩,⟨(R u124 Z1435 124),Z5339,(R u124 Z1435 124),(R u124 Z1435 124)⟩,⟨Z2219,Z6078,Z2219,Z2219⟩,⟨(R Z3258 u123 123),Z7066,(R Z3258 u123 123),(R Z3258 u123 123)⟩⟩,⟨⟨(R u79 Z757 79),(R Z4668 u112 112),(R u79 Z757 79),(R u79 Z757 79)⟩,⟨(R (R u32 (R Z1632 u16 16) 32) u64 64),(R (R Z5486 u91 91) u109 109),(R (R u32 (R Z1632 u16 16) 32) u64 64),(R (R u32 (R Z1632 u16 16) 32) u64 64)⟩,⟨(R Z2423 u15 15),Z6402,(R Z2423 u15 15),(R Z2423 u15 15)⟩,⟨Z3550,Z7229,Z3550,Z3550⟩⟩⟩,⟨⟨⟨(R u68 Z161 68),Z3826,(R Z7441 u16 16),(R u68 Z161 68)⟩,⟨(R u86 Z1107 86),(R Z4849 u78 78),(R u86 Z1107 86),(R u86 Z1107 86)⟩,⟨Z1928,Z5724,Z1928,Z1928⟩,⟨(R u117 Z2743 117),Z6758,(R u117 Z2743 117),(R u117 Z2743 117)⟩⟩,⟨⟨(R u68 Z367 68),Z4206,(R Z7596 u64 64),(R u68 Z367 68)⟩,⟨(R u57 Z1239 57),(R Z5227 u109 109),(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨Z2052,(R Z5837 u109 109),Z2052,Z2052⟩,⟨(R u121 Z2943 121),(R Z6935 u16 16),(R u121 Z2943 121),(R u121 Z2943 121)⟩⟩,⟨⟨(R u68 Z592 68),(R Z4482 u109 109),Z7748,(R u68 Z592 68)⟩,⟨Z1484,(R (R Z5390 u109 109) u112 112),Z1484,Z1484⟩,⟨Z2253,(R Z6174 u16 16),Z2253,Z2253⟩,⟨Z3352,Z7089,Z3352,Z3352⟩⟩,⟨⟨Z888,(R Z4715 u120 120),Z888,Z888⟩,⟨Z1738,(R Z5528 u120 120),Z1738,Z1738⟩,⟨(R u121 (R u117 Z2544 117) 121),Z6469,(R u121 (R u117 Z2544 117) 121),(R u121 (R u117 Z2544 117) 121)⟩,⟨Z3613,Z7272,Z3613,Z3613⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3682,Z7337,(R u1 Z16 1)⟩,⟨Z956,(R Z4787 u78 78),Z956,Z956⟩,⟨Z1797,(R Z5566 u112 112),Z1797,Z1797⟩,⟨Z2635,Z6578,Z2635,Z2635⟩⟩,⟨⟨(R u65 Z206 65),Z3878,(R Z7465 u16 16),(R u65 Z206 65)⟩,⟨Z1130,(R Z4871 u78 78),Z1130,Z1130⟩,⟨Z1979,(R Z5767 u109 109),Z1979,Z1979⟩,⟨(R u117 (R u86 Z2788 86) 117),(R Z6790 u16 16),(R u117 (R u86 Z2788 86) 117),(R u117 (R u86 Z2788 86) 117)⟩⟩,⟨⟨(R u65 Z430 65),(R Z4282 u109 109),Z7646,(R u65 Z430 65)⟩,⟨Z1319,(R Z5277 u109 109),Z1319,Z1319⟩,⟨Z2136,(R Z5871 u120 120),Z2136,Z2136⟩,⟨(R u124 (R (R Z3100 u122 122) u123 123) 124),Z6986,(R u124 (R (R Z3100 u122 122) u123 123) 124),(R u124 (R (R Z3100 u122 122) u123 123) 124)⟩⟩,⟨⟨(R u46 Z670 46),(R Z4590 u109 109),(R Z7796 u64 64),(R u46 Z670 46)⟩,⟨(R u86 Z1544 86),(R Z5422 u91 91),(R u86 Z1544 86),(R u86 Z1544 86)⟩,⟨(R u46 Z2352 46),Z6286,(R u46 Z2352 46),(R u46 Z2352 46)⟩,⟨Z3417,(R Z7144 u64 64),Z3417,Z3417⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3737,(R Z7405 u16 16),(R u65 Z33 65)⟩,⟨(R u4 Z990 4),(R (R (R Z4805 u78 78) u91 91) u109 109),(R u4 Z990 4),(R u4 Z990 4)⟩,⟨(R u4 Z1831 4),Z5662,(R u4 Z1831 4),(R u4 Z1831 4)⟩,⟨Z2678,Z6654,Z2678,Z2678⟩⟩,⟨⟨(R u86 Z264 86),(R (R Z3992 u78 78) u91 91),Z7491,(R u86 Z264 86)⟩,⟨Z1161,(R Z4892 u78 78),Z1161,Z1161⟩,⟨Z2009,(R (R Z5792 u109 109) u120 120),Z2009,Z2009⟩,⟨(R u117 Z2846 117),(R Z6838 u64 64),(R u117 Z2846 117),(R u117 Z2846 117)⟩⟩,⟨⟨(R Z491 u78 78),(R (R Z4337 u91 91) u109 109),Z7675,(R Z491 u78 78)⟩,⟨Z1358,Z5302,Z1358,Z1358⟩,⟨Z2189,Z6010,Z2189,Z2189⟩,⟨(R (R Z3207 u110 110) u122 122),Z7034,(R (R Z3207 u110 110) u122 122),(R (R Z3207 u110 110) u122 122)⟩⟩,⟨⟨(R u79 Z745 79),(R Z4642 u109 109),(R u79 Z745 79),(R u79 Z745 79)⟩,⟨(R u79 Z1595 79),(R (R Z5469 u91 91) u120 120),(R u79 Z1595 79),(R u79 Z1595 79)⟩,⟨(R u46 Z2368 46),(R (R Z6346 u16 16) u64 64),(R u46 Z2368 46),(R u46 Z2368 46)⟩,⟨Z3495,(R Z7196 u16 16),Z3495,Z3495⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z116 65) 68),Z3786,(R Z7426 u16 16),(R u68 (R u65 Z116 65) 68)⟩,⟨(R u117 (R u86 Z1053 86) 117),(R Z4824 u78 78),(R u117 (R u86 Z1053 86) 117),(R u117 (R u86 Z1053 86) 117)⟩,⟨Z1871,(R Z5692 u112 112),Z1871,Z1871⟩,⟨(R u53 Z2728 53),(R Z6730 u64 64),(R u53 Z2728 53),(R u53 Z2728 53)⟩⟩,⟨⟨(R u79 Z327 79),(R (R Z4024 u78 78) u112 112),Z7540,(R u79 Z327 79)⟩,⟨Z1181,Z5207,Z1181,Z1181⟩,⟨Z2028,(R (R (R Z5819 u109 109) u112 112) u120 120),Z2028,Z2028⟩,⟨(R u57 Z2916 57),Z6892,(R u57 Z2916 57),(R u57 Z2916 57)⟩⟩,⟨⟨(R u4 Z560 4),(R Z4392 u109 109),Z7707,(R u4 Z560 4)⟩,⟨Z1450,(R Z5365 u109 109),Z1450,Z1450⟩,⟨Z2226,Z6114,Z2226,Z2226⟩,⟨(R Z3263 u123 123),(R Z7070 u16 16),(R Z3263 u123 123),(R Z3263 u123 123)⟩⟩,⟨⟨(R u65 Z840 65),(R Z4678 u120 120),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R u65 Z1689 65),(R (R Z5492 u91 91) u112 112),(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨(R u79 Z2446 79),Z6418,(R u79 Z2446 79),(R u79 Z2446 79)⟩,⟨Z3577,Z7238,Z3577,Z3577⟩⟩⟩,⟨⟨⟨(R u68 Z165 68),Z3830,(R Z7445 u16 16),(R u68 Z165 68)⟩,⟨(R u86 Z1114 86),(R Z4853 u78 78),(R u86 Z1114 86),(R u86 Z1114 86)⟩,⟨(R u46 Z1942 46),(R Z5731 u109 109),(R u46 Z1942 46),(R u46 Z1942 46)⟩,⟨(R u117 Z2748 117),Z6768,(R u117 Z2748 117),(R u117 Z2748 117)⟩⟩,⟨⟨(R u68 Z377 68),(R Z4224 u109 109),(R Z7604 u64 64),(R u68 Z377 68)⟩,⟨(R u121 Z1270 121),Z5247,(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨(R (R Z2077 u112 112) u120 120),(R Z5842 u112 112),(R (R Z2077 u112 112) u120 120),(R (R Z2077 u112 112) u120 120)⟩,⟨(R u57 Z2952 57),(R Z6940 u16 16),(R u57 Z2952 57),(R u57 Z2952 57)⟩⟩,⟨⟨Z606,(R Z4499 u120 120),Z7757,Z606⟩,⟨Z1498,(R Z5395 u109 109),Z1498,Z1498⟩,⟨(R Z2268 u60 60),Z6194,(R Z2268 u60 60),(R Z2268 u60 60)⟩,⟨Z3359,Z7108,Z3359,Z3359⟩⟩,⟨⟨(R u86 Z897 86),(R Z4768 u78 78),(R u86 Z897 86),(R u86 Z897 86)⟩,⟨Z1749,(R Z5538 u120 120),Z1749,Z1749⟩,⟨Z2574,(R Z6490 u64 64),Z2574,Z2574⟩,⟨Z3617,Z7290,Z3617,Z3617⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3689,Z7354,(R u65 Z21 65)⟩,⟨(R Z968 u91 91),(R (R Z4791 u78 78) u109 109),(R Z968 u91 91),(R Z968 u91 91)⟩,⟨Z1805,(R Z5571 u112 112),Z1805,Z1805⟩,⟨Z2649,(R Z6600 u64 64),Z2649,Z2649⟩⟩,⟨⟨(R u65 Z213 65),Z3882,(R Z7471 u16 16),(R u65 Z213 65)⟩,⟨Z1136,(R (R (R Z4876 u78 78) u109 109) u112 112),Z1136,Z1136⟩,⟨Z1986,(R Z5772 u112 112),Z1986,Z1986⟩,⟨(R u53 Z2808 53),Z6800,(R u53 Z2808 53),(R u53 Z2808 53)⟩⟩,⟨⟨Z456,Z4290,(R Z7651 u64 64),Z456⟩,⟨Z1326,(R (R Z5285 u109 109) u112 112),Z1326,Z1326⟩,⟨(R u46 Z2149 46),Z5958,(R u46 Z2149 46),(R u46 Z2149 46)⟩,⟨(R u57 (R u53 Z3110 53) 57),Z6998,(R u57 (R u53 Z3110 53) 57),(R u57 (R u53 Z3110 53) 57)⟩⟩,⟨⟨(R u79 Z733 79),(R Z4596 u112 112),Z7803,(R u79 Z733 79)⟩,⟨(R u32 Z1555 32),(R (R Z5446 u91 91) u109 109),(R u32 Z1555 32),(R u32 Z1555 32)⟩,⟨(R u46 Z2356 46),(R Z6298 u16 16),(R u46 Z2356 46),(R u46 Z2356 46)⟩,⟨Z3424,(R Z7162 u64 64),Z3424,Z3424⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z38 1) 4),Z3753,(R Z7412 u16 16),(R u4 (R u1 Z38 1) 4)⟩,⟨(R u68 Z1006 68),(R (R (R Z4809 u78 78) u91 91) u120 120),(R u68 Z1006 68),(R u68 Z1006 68)⟩,⟨(R u4 Z1837 4),(R Z5672 u109 109),(R u4 Z1837 4),(R u4 Z1837 4)⟩,⟨(R u124 Z2694 124),(R Z6672 u64 64),(R u124 Z2694 124),(R u124 Z2694 124)⟩⟩,⟨⟨Z291,(R Z4002 u78 78),Z7503,Z291⟩,⟨Z1165,(R Z4897 u78 78),Z1165,Z1165⟩,⟨Z2013,(R Z5797 u112 112),Z2013,Z2013⟩,⟨Z2865,Z6850,Z2865,Z2865⟩⟩,⟨⟨(R Z514 u15 15),(R (R Z4342 u91 91) u112 112),Z7685,(R Z514 u15 15)⟩,⟨Z1394,Z5312,Z1394,Z1394⟩,⟨Z2198,Z6034,Z2198,Z2198⟩,⟨(R Z3233 u64 64),Z7047,(R Z3233 u64 64),(R Z3233 u64 64)⟩⟩,⟨⟨(R u79 Z749 79),(R Z4650 u112 112),(R u79 Z749 79),(R u79 Z749 79)⟩,⟨(R u32 Z1608 32),(R Z5476 u91 91),(R u32 Z1608 32),(R u32 Z1608 32)⟩,⟨Z2404,Z6358,Z2404,Z2404⟩,⟨Z3503,(R (R Z7201 u16 16) u64 64),Z3503,Z3503⟩⟩⟩,⟨⟨⟨(R u4 Z152 4),Z3792,(R Z7431 u16 16),(R u4 Z152 4)⟩,⟨(R u117 Z1062 117),(R Z4840 u78 78),(R u117 Z1062 117),(R u117 Z1062 117)⟩,⟨(R u53 Z1887 53),Z5707,(R u53 Z1887 53),(R u53 Z1887 53)⟩,⟨(R u53 Z2735 53),Z6737,(R u53 Z2735 53),(R u53 Z2735 53)⟩⟩,⟨⟨(R u4 Z340 4),(R Z4042 u78 78),Z7572,(R u4 Z340 4)⟩,⟨(R u32 Z1191 32),(R (R Z5214 u91 91) u109 109),(R u32 Z1191 32),(R u32 Z1191 32)⟩,⟨Z2033,(R (R Z5824 u109 109) u120 120),Z2033,Z2033⟩,⟨(R u57 Z2922 57),Z6910,(R u57 Z2922 57),(R u57 Z2922 57)⟩⟩,⟨⟨(R u68 Z577 68),Z4398,Z7730,(R u68 Z577 68)⟩,⟨Z1470,(R Z5375 u112 112),Z1470,Z1470⟩,⟨(R Z2238 u123 123),Z6130,(R Z2238 u123 123),(R Z2238 u123 123)⟩,⟨Z3319,(R Z7076 u16 16),Z3319,Z3319⟩⟩,⟨⟨(R u65 Z851 65),Z4692,(R u65 Z851 65),(R u65 Z851 65)⟩,⟨(R u65 Z1700 65),(R Z5501 u91 91),(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨(R u46 Z2456 46),Z6438,(R u46 Z2456 46),(R u46 Z2456 46)⟩,⟨Z3586,Z7254,Z3586,Z3586⟩⟩⟩,⟨⟨⟨(R u68 Z169 68),Z3837,(R Z7450 u16 16),(R u68 Z169 68)⟩,⟨(R u86 Z1118 86),(R Z4858 u78 78),(R u86 Z1118 86),(R u86 Z1118 86)⟩,⟨Z1957,(R Z5736 u112 112),Z1957,Z1957⟩,⟨(R u117 Z2752 117),Z6777,(R u117 Z2752 117),(R u117 Z2752 117)⟩⟩,⟨⟨Z387,(R Z4238 u120 120),(R Z7622 u64 64),Z387⟩,⟨(R Z1282 u91 91),Z5257,(R Z1282 u91 91),(R Z1282 u91 91)⟩,⟨(R (R Z2081 u112 112) u120 120),(R (R Z5848 u112 112) u120 120),(R (R Z2081 u112 112) u120 120),(R (R Z2081 u112 112) u120 120)⟩,⟨(R u57 Z2956 57),(R (R Z6945 u16 16) u64 64),(R u57 Z2956 57),(R u57 Z2956 57)⟩⟩,⟨⟨(R Z620 u15 15),(R Z4522 u109 109),(R Z7767 u64 64),(R Z620 u15 15)⟩,⟨(R u32 Z1503 32),(R (R Z5399 u112 112) u120 120),(R u32 Z1503 32),(R u32 Z1503 32)⟩,⟨(R u124 Z2278 124),Z6214,(R u124 Z2278 124),(R u124 Z2278 124)⟩,⟨Z3376,(R Z7117 u64 64),Z3376,Z3376⟩⟩,⟨⟨(R u86 Z908 86),(R Z4773 u78 78),(R u86 Z908 86),(R u86 Z908 86)⟩,⟨Z1761,(R Z5547 u120 120),Z1761,Z1761⟩,⟨Z2582,Z6502,Z2582,Z2582⟩,⟨Z3633,(R Z7297 u16 16),Z3633,Z3633⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p40217 ok40217)
